module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristan Barkman, "From Kinetic
   Nonequilibrium to Deviatoric Stress: An Operator Formulation of the First-Order
   Chapman--Enskog Transport Map", arXiv:2511.05514, https://arxiv.org/abs/2511.05514, DOI:
   https://doi.org/10.1515/tp-2026-0121. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05514.RemainderEstimate
public import Papers.arxiv_2511_05514.TransportMap

/-!
# BGK Worked Example: Explicit Pseudoinverse, Viscosity, Heat Flux, and Closure

Section 7 BGK realization of the Chapman--Enskog framework (`arXiv:2511.05514`), standard axioms:
1. **BGK operators**: `bgkCollisionOp`, `bgkLinearCLM`, `bgkLinearPMap`, `bgkNondimLinearCLM`,
   `bgkNondimLinearPMap`.
2. **A1/A5/A6 & pseudoinverse**: self-adjointness, `N(L)`, spectral gap `τ⁻¹`/`1`,
   `bgkPseudoinverse = (-τ) • id`, `‖L_BGK⁻¹‖ = τ` (`1 ≤ d`), `spectralGapPseudoinverse`,
   and kinetic response `ℛ_BGK = -τ (I - Π)`.
3. **Stress, heat flux & pressure decomposition**: `bgkParam` (`ε_BGK = τ U / L_c`),
   `bgkViscosity` (`μ = ρ τ R T`), `bgkThermalConductivity` (`κ = ((d + 2) / 2) ρ τ R² T`),
   closed-form `τ^(1)`/`q^(1)`, and `bgk_pressure_decomposition`.
4. **Remainder & `L²_x` closure**: `bgk_conditional_remainder_estimate`,
   `bgk_chapman_enskog_closure_with_remainder`.
5. **3D (`d = 3`) realizations**: `periodicSinMode3D`, `exists_bgk_shear_euler_witness`,
   `exists_bgk_isobaric_thermal_witness`.

## Source correspondence (`Molecular_Seeds_of_Shear_final.tex`)

* `\label{eq:bgk}`,
  `\label{eq:f1-bgk}`: `bgkCollisionOp`, `bgkLinearCLM`, `bgkLinearPMap`, `bgkPseudoinverse`,
  `norm_bgkPseudoinverse_eq`, `kineticResponseCLM_bgk_eq`.
* `\label{eq:tau1-bgk}`, `\label{eq:bgk-viscosity}`:
  `bgkAdvectiveTime`, `bgkParam`, `bgkPhysicalFirstOrder`, `bgkPhysicalStressCoeff_eq`,
  `bgkViscosity`, `bgkPhysicalStress_eq`, `bgkThermalConductivity`, `bgkPhysicalHeatFlux_eq`.
* `\label{eq:remainder-bgk}`: `bgk_conditional_remainder_estimate`,
  `bgk_chapman_enskog_closure_with_remainder`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2511_05514

open Filter MeasureTheory Real Set
open scoped ENNReal InnerProductSpace LinearPMap Matrix.Norms.Frobenius

/-! ### 1. BGK Nonlinear and Linearized Collision Operators -/

section BGKOperators
/-- Nonlinear BGK collision operator `Q_BGK(f)(v) = τ⁻¹ (M[f](v) - f(v))`. -/
def bgkCollisionOp {E : Type*} (tau : ℝ) (M_fn : (E → ℝ) → E → ℝ) (f : E → ℝ) (v : E) : ℝ :=
  tau⁻¹ * (M_fn f v - f v)
/-- Defining function formula for `bgkCollisionOp`. -/
theorem bgkCollisionOp_def {E : Type*} (tau : ℝ) (M_fn : (E → ℝ) → E → ℝ) (f : E → ℝ) :
    bgkCollisionOp tau M_fn f = fun v ↦ tau⁻¹ * (M_fn f v - f v) := by rfl
/-- Pointwise evaluation of `bgkCollisionOp`. -/
@[simp, grind =] theorem bgkCollisionOp_apply {E : Type*} (tau : ℝ)
    (M_fn : (E → ℝ) → E → ℝ) (f : E → ℝ) (v : E) :
    bgkCollisionOp tau M_fn f v = tau⁻¹ * (M_fn f v - f v) := by rfl

section LinearBGK
variable {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T tau : ℝ)
/-- Dimensional linearized BGK operator `L_BGK g = -τ⁻¹ (g - Π g)` on `WeightedVelL2 R ρ u T`. -/
def bgkLinearCLM : WeightedVelL2 R ρ u T →L[ℝ] WeightedVelL2 R ρ u T :=
  (-tau⁻¹) • (ContinuousLinearMap.id ℝ (WeightedVelL2 R ρ u T) - collProj R ρ u T)
/-- Defining formula for `bgkLinearCLM`. -/
theorem bgkLinearCLM_def : bgkLinearCLM R ρ u T tau =
    (-tau⁻¹) • (ContinuousLinearMap.id ℝ (WeightedVelL2 R ρ u T) - collProj R ρ u T) := by rfl
/-- Pointwise evaluation of `bgkLinearCLM`. -/
@[simp, grind =] theorem bgkLinearCLM_apply (g : WeightedVelL2 R ρ u T) :
    bgkLinearCLM R ρ u T tau g = (-tau⁻¹) • (g - collProj R ρ u T g) := by rfl
/-- Unbounded `LinearPMap` wrapper `L_BGK` on `WeightedVelL2 R ρ u T` with full domain `⊤`. -/
def bgkLinearPMap : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T :=
  (bgkLinearCLM R ρ u T tau).toLinearMap.toPMap ⊤
/-- Defining formula for `bgkLinearPMap`. -/
theorem bgkLinearPMap_def :
    bgkLinearPMap R ρ u T tau = (bgkLinearCLM R ρ u T tau).toLinearMap.toPMap ⊤ := by rfl
/-- Domain of `bgkLinearPMap` is `⊤`. -/
@[simp] theorem bgkLinearPMap_domain : (bgkLinearPMap R ρ u T tau).domain = ⊤ := by rfl
/-- Every element of `WeightedVelL2 R ρ u T` lies in `(bgkLinearPMap R ρ u T tau).domain`. -/
theorem mem_bgkLinearPMap_domain (g : WeightedVelL2 R ρ u T) :
    g ∈ (bgkLinearPMap R ρ u T tau).domain := by
  rw [bgkLinearPMap_domain]; exact Submodule.mem_top
/-- Evaluation of `bgkLinearPMap`. -/
theorem bgkLinearPMap_apply (g : (bgkLinearPMap R ρ u T tau).domain) :
    bgkLinearPMap R ρ u T tau g = bgkLinearCLM R ρ u T tau (g : WeightedVelL2 R ρ u T) := by rfl

/-- Nondimensionalized linearized BGK operator `L̃_BGK = -(I - Π)` (`τ = 1`). -/
def bgkNondimLinearCLM : WeightedVelL2 R ρ u T →L[ℝ] WeightedVelL2 R ρ u T :=
  bgkLinearCLM R ρ u T 1
/-- Defining formula for `bgkNondimLinearCLM`. -/
theorem bgkNondimLinearCLM_def : bgkNondimLinearCLM R ρ u T = bgkLinearCLM R ρ u T 1 := by rfl
/-- Pointwise evaluation of `bgkNondimLinearCLM`. -/
@[simp, grind =] theorem bgkNondimLinearCLM_apply (g : WeightedVelL2 R ρ u T) :
    bgkNondimLinearCLM R ρ u T g = bgkLinearCLM R ρ u T 1 g := by rfl
/-- Pointwise negation formula `bgkNondimLinearCLM R ρ u T g = -(g - Π g)`. -/
theorem bgkNondimLinearCLM_eq_neg (g : WeightedVelL2 R ρ u T) :
    bgkNondimLinearCLM R ρ u T g = -(g - collProj R ρ u T g) := by
  rw [bgkNondimLinearCLM_apply, bgkLinearCLM_apply, inv_one, neg_one_smul]
/-- Nondimensionalized `LinearPMap` BGK collision operator `L̃_BGK` (`τ = 1`). -/
def bgkNondimLinearPMap : WeightedVelL2 R ρ u T →ₗ.[ℝ] WeightedVelL2 R ρ u T :=
  bgkLinearPMap R ρ u T 1
/-- Defining formula for `bgkNondimLinearPMap`. -/
theorem bgkNondimLinearPMap_def : bgkNondimLinearPMap R ρ u T = bgkLinearPMap R ρ u T 1 := by rfl
/-- Domain of `bgkNondimLinearPMap` is `⊤`. -/
@[simp] theorem bgkNondimLinearPMap_domain : (bgkNondimLinearPMap R ρ u T).domain = ⊤ := by rfl
/-- Every element of `WeightedVelL2 R ρ u T` lies in `(bgkNondimLinearPMap R ρ u T).domain`. -/
theorem mem_bgkNondimLinearPMap_domain (g : WeightedVelL2 R ρ u T) :
    g ∈ (bgkNondimLinearPMap R ρ u T).domain := by
  rw [bgkNondimLinearPMap_domain]; exact Submodule.mem_top
/-- Evaluation of `bgkNondimLinearPMap`. -/
theorem bgkNondimLinearPMap_apply (g : (bgkNondimLinearPMap R ρ u T).domain) :
    bgkNondimLinearPMap R ρ u T g = bgkNondimLinearCLM R ρ u T (g : WeightedVelL2 R ρ u T) := by
  rfl
end LinearBGK

/-- `bgkLinearCLM` annihilates collision invariants `g ∈ collisionInvariantSubspace R ρ u T`. -/
theorem bgkLinearCLM_eq_zero_of_mem {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {T tau : ℝ} {g : WeightedVelL2 R ρ u T} (hg : g ∈ collisionInvariantSubspace R ρ u T) :
    bgkLinearCLM R ρ u T tau g = 0 := by
  have hproj : collProj R ρ u T g = g := by
    rw [collProj_def]
    exact (collisionInvariantSubspace R ρ u T).topologicalClosure.starProjection_eq_self_iff.mpr
      (Submodule.le_topologicalClosure _ hg)
  rw [bgkLinearCLM_apply, hproj, sub_self, smul_zero]
/-- On `N(L)ᗮ`, `bgkLinearCLM` acts as scalar multiplication by `-τ⁻¹`. -/
theorem bgkLinearCLM_of_mem_orthog {d : ℕ} {R ρ : ℝ} {u : EuclideanSpace ℝ (Fin d)}
    {T tau : ℝ} {g : WeightedVelL2 R ρ u T}
    (hg : g ∈ (collisionInvariantSubspace R ρ u T)ᗮ) :
    bgkLinearCLM R ρ u T tau g = (-tau⁻¹) • g := by
  rw [bgkLinearCLM_apply, (collProj_eq_zero_iff R ρ u T).mpr hg, sub_zero]
/-- Scaling identity `τ • L_BGK = L̃_BGK` for `τ ≠ 0`. -/
theorem tau_smul_bgkLinearCLM {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    {tau : ℝ} (htau : tau ≠ 0) : tau • bgkLinearCLM R ρ u T tau = bgkNondimLinearCLM R ρ u T := by
  ext g
  rw [FunLike.coe_smul, Pi.smul_apply, bgkLinearCLM_apply, bgkNondimLinearCLM_apply,
    bgkLinearCLM_apply, smul_smul, inv_one, mul_neg, mul_inv_cancel₀ htau]
end BGKOperators

/-! ### 2. Verification of A1/A5/A6 and Explicit BGK Pseudoinverse -/

section BGKPseudoinverse
/-- `bgkLinearCLM` is self-adjoint on `WeightedVelL2 R ρ u T`. -/
theorem isSelfAdjoint_bgkLinearCLM {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T tau : ℝ) : IsSelfAdjoint (bgkLinearCLM R ρ u T tau) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ by
    change ⟪bgkLinearCLM R ρ u T tau x, y⟫_ℝ = ⟪x, bgkLinearCLM R ρ u T tau y⟫_ℝ
    simp only [bgkLinearCLM_apply, inner_smul_left, inner_smul_right, inner_sub_left,
      inner_sub_right, collProj_isSymmetric R ρ u T x y, conj_trivial]
/-- `bgkLinearPMap` is self-adjoint on `WeightedVelL2 R ρ u T`. -/
theorem isSelfAdjoint_bgkLinearPMap {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T tau : ℝ) : IsSelfAdjoint (bgkLinearPMap R ρ u T tau) :=
  LinearPMap.isSelfAdjoint_def.mpr <| by
    simpa only [bgkLinearPMap_def,
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_bgkLinearCLM R ρ u T tau)] using
      (bgkLinearCLM R ρ u T tau).toPMap_adjoint_eq_adjoint_toPMap_of_dense (p := ⊤) dense_univ
/-- Collision invariants lie in the kernel of `bgkLinearPMap`. -/
theorem isCollisionInvariantNullOn_bgkLinearPMap {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T tau : ℝ) :
    IsCollisionInvariantNullOn R ρ u T (bgkLinearPMap R ρ u T tau) :=
  (isCollisionInvariantNullOn_iff R ρ u T _).mpr fun φ hφ ↦
    (bgkLinearPMap R ρ u T tau).mem_ker_iff.mpr
      ⟨⟨φ, mem_bgkLinearPMap_domain R ρ u T tau φ⟩, rfl, bgkLinearCLM_eq_zero_of_mem hφ⟩
/-- Spectral-gap coercivity of `bgkLinearPMap` with gap `τ⁻¹` (`τ > 0`). -/
theorem isSpectralGapCoercive_bgkLinearPMap {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) {tau : ℝ} (htau : 0 < tau) :
    IsSpectralGapCoercive R ρ u T (bgkLinearPMap R ρ u T tau) tau⁻¹ :=
  (isSpectralGapCoercive_iff R ρ u T _ tau⁻¹).mpr ⟨inv_pos.mpr htau, fun g hg ↦ by
    rw [bgkLinearPMap_apply, bgkLinearCLM_of_mem_orthog hg, neg_smul, neg_neg,
      real_inner_smul_left, real_inner_self_eq_norm_sq]⟩
/-- Spectral-gap coercivity of `bgkNondimLinearPMap` with unit gap `1`. -/
theorem isSpectralGapCoercive_bgkNondimLinearPMap {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    IsSpectralGapCoercive R ρ u T (bgkNondimLinearPMap R ρ u T) 1 := by
  simpa only [bgkNondimLinearPMap_def, inv_one] using
    isSpectralGapCoercive_bgkLinearPMap R ρ u T one_pos
/-- Exact kernel identification `(bgkLinearPMap R ρ u T tau).ker = N(L)` for `τ > 0`. -/
theorem ker_bgkLinearPMap_eq {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) {tau : ℝ} (htau : 0 < tau) :
    (bgkLinearPMap R ρ u T tau).ker = collisionInvariantSubspace R ρ u T :=
  ker_eq_collisionInvariantSubspace_of_spectralGap
    (isCollisionInvariantNullOn_bgkLinearPMap R ρ u T tau)
    (isSpectralGapCoercive_bgkLinearPMap R ρ u T htau)

/-- Explicit BGK pseudoinverse `L_BGK⁻¹ = (-τ) • id` on `N(L)ᗮ`. -/
def bgkPseudoinverse {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T tau : ℝ) :
    ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ] ↥(collisionInvariantSubspace R ρ u T)ᗮ :=
  (-tau) • ContinuousLinearMap.id ℝ ↥(collisionInvariantSubspace R ρ u T)ᗮ
/-- Defining formula for `bgkPseudoinverse`. -/
theorem bgkPseudoinverse_def {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T tau : ℝ) :
    bgkPseudoinverse R ρ u T tau =
      (-tau) • ContinuousLinearMap.id ℝ ↥(collisionInvariantSubspace R ρ u T)ᗮ := by rfl
/-- Pointwise evaluation of `bgkPseudoinverse`. -/
@[simp, grind =] theorem bgkPseudoinverse_apply {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T tau : ℝ) (h : ↥(collisionInvariantSubspace R ρ u T)ᗮ) :
    bgkPseudoinverse R ρ u T tau h = (-tau) • h := by rfl
/-- Nondimensionalized BGK pseudoinverse `L̃_BGK⁻¹ = -id` on `N(L)ᗮ` (`τ = 1`). -/
def bgkNondimPseudoinverse {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    ↥(collisionInvariantSubspace R ρ u T)ᗮ →L[ℝ] ↥(collisionInvariantSubspace R ρ u T)ᗮ :=
  bgkPseudoinverse R ρ u T 1
/-- Defining formula for `bgkNondimPseudoinverse`. -/
theorem bgkNondimPseudoinverse_def {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) :
    bgkNondimPseudoinverse R ρ u T = bgkPseudoinverse R ρ u T 1 := by rfl
/-- Pointwise evaluation of `bgkNondimPseudoinverse`. -/
@[simp, grind =] theorem bgkNondimPseudoinverse_apply {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (h : ↥(collisionInvariantSubspace R ρ u T)ᗮ) :
    bgkNondimPseudoinverse R ρ u T h = bgkPseudoinverse R ρ u T 1 h := by rfl
/-- Pointwise negation formula `bgkNondimPseudoinverse R ρ u T h = -h`. -/
theorem bgkNondimPseudoinverse_eq_neg {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) (h : ↥(collisionInvariantSubspace R ρ u T)ᗮ) :
    bgkNondimPseudoinverse R ρ u T h = -h := by
  rw [bgkNondimPseudoinverse_apply, bgkPseudoinverse_apply, neg_one_smul]

/-- `bgkPseudoinverse` is the exact Fredholm pseudoinverse of `bgkLinearPMap` for `τ > 0`. -/
theorem isFredholmPseudoinverse_bgk {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) {tau : ℝ} (htau : 0 < tau) :
    IsFredholmPseudoinverse R ρ u T (bgkLinearPMap R ρ u T tau)
      (bgkPseudoinverse R ρ u T tau) := by
  refine (isFredholmPseudoinverse_iff R ρ u T _ _).mpr ⟨ker_bgkLinearPMap_eq R ρ u T htau,
    le_antisymm (range_le_collisionInvariantSubspace_orthogonal
      (isFormalAdjoint_of_isSelfAdjoint (isSelfAdjoint_bgkLinearPMap R ρ u T tau))
      (isCollisionInvariantNullOn_bgkLinearPMap R ρ u T tau)) ?_, ?_, ?_⟩
  · intro h hh
    refine ⟨⟨(-tau) • h, mem_bgkLinearPMap_domain R ρ u T tau _⟩, ?_⟩
    change bgkLinearPMap R ρ u T tau ⟨(-tau) • h, mem_bgkLinearPMap_domain R ρ u T tau _⟩ = h
    rw [bgkLinearPMap_apply, bgkLinearCLM_of_mem_orthog (Submodule.smul_mem _ (-tau) hh),
      smul_smul, neg_mul_neg, inv_mul_cancel₀ htau.ne', one_smul]
  · intro h
    refine ⟨mem_bgkLinearPMap_domain R ρ u T tau _, ?_⟩
    rw [bgkLinearPMap_apply, bgkPseudoinverse_apply, Submodule.coe_smul,
      bgkLinearCLM_of_mem_orthog (Submodule.smul_mem _ (-tau) h.2), smul_smul, neg_mul_neg,
      inv_mul_cancel₀ htau.ne', one_smul]
  · intro g hg hLg
    apply Subtype.ext
    change ((bgkPseudoinverse R ρ u T tau ⟨bgkLinearPMap R ρ u T tau g, hLg⟩ :
      ↥(collisionInvariantSubspace R ρ u T)ᗮ) : WeightedVelL2 R ρ u T) = g.1
    rw [bgkPseudoinverse_apply, Submodule.coe_smul, Submodule.coe_mk, bgkLinearPMap_apply,
      bgkLinearCLM_of_mem_orthog hg, smul_smul, neg_mul_neg, mul_inv_cancel₀ htau.ne', one_smul]
/-- `bgkNondimPseudoinverse` is the Fredholm pseudoinverse of `bgkNondimLinearPMap`. -/
theorem isFredholmPseudoinverse_bgkNondim {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) : IsFredholmPseudoinverse R ρ u T (bgkNondimLinearPMap R ρ u T)
      (bgkNondimPseudoinverse R ρ u T) := isFredholmPseudoinverse_bgk R ρ u T one_pos
/-- Operator norm bound `‖bgkPseudoinverse R ρ u T tau‖ ≤ τ` (`0 ≤ τ`, `\eqref{eq:Lbgk-inv}`). -/
theorem norm_bgkPseudoinverse_le {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T : ℝ)
    {tau : ℝ} (htau : 0 ≤ tau) : ‖bgkPseudoinverse R ρ u T tau‖ ≤ tau := by
  rw [bgkPseudoinverse_def]; exact (ContinuousLinearMap.opNorm_smul_le (-tau) _).trans <| by
    simpa [Real.norm_eq_abs, abs_neg, abs_of_nonneg htau] using mul_le_mul_of_nonneg_left
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ↥(collisionInvariantSubspace R ρ u T)ᗮ))
      htau
/-- Exact operator norm `‖bgkPseudoinverse R ρ u T tau‖ = τ` (`1 ≤ d`, `R, ρ, T > 0`, `τ ≥ 0`). -/
theorem norm_bgkPseudoinverse_eq {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T tau : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (htau : 0 ≤ tau) : ‖bgkPseudoinverse R ρ u T tau‖ = tau := by
  obtain ⟨w, hw_ne, hw_orth⟩ :=
    exists_nonzero_mem_collisionInvariantSubspace_orthogonal hd hR hρ hT
  let w_sub : ↥(collisionInvariantSubspace R ρ u T)ᗮ := ⟨w, hw_orth⟩
  have hw_pos : 0 < ‖w_sub‖ := norm_pos_iff.mpr fun h0 ↦ hw_ne (congrArg Subtype.val h0)
  have hact : ‖bgkPseudoinverse R ρ u T tau w_sub‖ = tau * ‖w_sub‖ := by
    rw [bgkPseudoinverse_apply, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg htau]
  exact le_antisymm (norm_bgkPseudoinverse_le R ρ u T htau) <| le_of_mul_le_mul_right
    (hact ▸ (bgkPseudoinverse R ρ u T tau).le_opNorm w_sub) hw_pos
/-- Exact unit operator norm `‖bgkNondimPseudoinverse R ρ u T‖ = 1` (`1 ≤ d`, `R, ρ, T > 0`). -/
theorem norm_bgkNondimPseudoinverse_eq {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) :
    ‖bgkNondimPseudoinverse R ρ u T‖ = 1 := norm_bgkPseudoinverse_eq hd hR hρ hT zero_le_one
/-- `spectralGapPseudoinverse` of `bgkLinearPMap` agrees identically with `bgkPseudoinverse`. -/
theorem spectralGapPseudoinverse_bgkLinearPMap_eq {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) {tau : ℝ} (htau : 0 < tau) :
    spectralGapPseudoinverse (isSelfAdjoint_bgkLinearPMap R ρ u T tau)
      (isCollisionInvariantNullOn_bgkLinearPMap R ρ u T tau)
      (isSpectralGapCoercive_bgkLinearPMap R ρ u T htau) = bgkPseudoinverse R ρ u T tau :=
  (isFredholmPseudoinverse_spectralGap (isSelfAdjoint_bgkLinearPMap R ρ u T tau)
    (isCollisionInvariantNullOn_bgkLinearPMap R ρ u T tau)
    (isSpectralGapCoercive_bgkLinearPMap R ρ u T htau)).unique
    (isFredholmPseudoinverse_bgk R ρ u T htau)
/-- Explicit kinetic response `ℛ_BGK = -τ (I - Π)` on `WeightedVelL2 R ρ u T`. -/
theorem kineticResponseCLM_bgk_eq {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T tau : ℝ) : kineticResponseCLM R ρ u T (bgkPseudoinverse R ρ u T tau) =
      (-tau) • (ContinuousLinearMap.id ℝ (WeightedVelL2 R ρ u T) - collProj R ρ u T) := by
  ext h; rw [kineticResponseCLM_apply, bgkPseudoinverse_apply, Submodule.coe_smul,
    coe_orthogCollProjCLM_apply]; rfl
/-- Nondimensional kinetic response `ℛ_{L̃_BGK} = -(I - Π)` (`\eqref{eq:f1-bgk}`). -/
theorem kineticResponseCLM_bgkNondim_eq {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T : ℝ) : kineticResponseCLM R ρ u T (bgkNondimPseudoinverse R ρ u T) =
      -(ContinuousLinearMap.id ℝ (WeightedVelL2 R ρ u T) - collProj R ρ u T) := by
  rw [bgkNondimPseudoinverse_def, kineticResponseCLM_bgk_eq, neg_one_smul]
end BGKPseudoinverse

/-! ### 3. Nondimensionalization, Newtonian Viscosity, Heat Flux, and Pressure Decomposition -/

section BGKTransportAndViscosity
/-- Advective time scale `t_c = L_c / U`. -/
def bgkAdvectiveTime (Lc U : ℝ) : ℝ := Lc / U
/-- Defining formula for `bgkAdvectiveTime`. -/
theorem bgkAdvectiveTime_def (Lc U : ℝ) : bgkAdvectiveTime Lc U = Lc / U := by rfl
/-- BGK relaxation parameter `ε_BGK = τ U / L_c`. -/
def bgkParam (tau U Lc : ℝ) : ℝ := tau * U / Lc
/-- Defining formula for `bgkParam`. -/
theorem bgkParam_def (tau U Lc : ℝ) : bgkParam tau U Lc = tau * U / Lc := by rfl
/-- BGK mean free path `λ_BGK = τ U`. -/
def bgkMeanFreePath (tau U : ℝ) : ℝ := tau * U
/-- Defining formula for `bgkMeanFreePath`. -/
theorem bgkMeanFreePath_def (tau U : ℝ) : bgkMeanFreePath tau U = tau * U := by rfl
/-- `bgkParam tau U Lc = tau / bgkAdvectiveTime Lc U`. -/
theorem bgkParam_eq_div_advectiveTime (tau U Lc : ℝ) :
    bgkParam tau U Lc = tau / bgkAdvectiveTime Lc U := by
  rw [bgkParam_def, bgkAdvectiveTime_def, div_div_eq_mul_div]
/-- `bgkParam` equals the Knudsen number `knudsenNumber (bgkMeanFreePath tau U) Lc`. -/
theorem bgkParam_eq_knudsen (tau U Lc : ℝ) :
    bgkParam tau U Lc = knudsenNumber (bgkMeanFreePath tau U) Lc := by
  rw [bgkParam_def, bgkMeanFreePath_def, knudsenNumber_def]

/-- Physical first-order BGK correction `f^{(1)}_{phys} = -(L_c / U) (I - Π) S M`. -/
def bgkPhysicalFirstOrder {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (T Lc U : ℝ)
    (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d))
    (dt_T : ℝ) (dρ dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : WeightedVelL2 R ρ u T :=
  (-(Lc / U)) • (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT -
    collProj R ρ u T (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT))
/-- Defining formula for `bgkPhysicalFirstOrder`. -/
theorem bgkPhysicalFirstOrder_def {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T Lc U : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (dt_ρ : ℝ)
    (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ) (dρ dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    bgkPhysicalFirstOrder R ρ u T Lc U hR hρ hT dt_ρ dt_u dt_T dρ dT du =
      (-(Lc / U)) • (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT -
        collProj R ρ u T (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT)) :=
  by rfl
/-- `bgkPhysicalFirstOrder` lies in `N(L)ᗮ`. -/
theorem bgkPhysicalFirstOrder_mem_orthog {d : ℕ} (R ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (T Lc U : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T) (dt_ρ : ℝ)
    (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ) (dρ dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    bgkPhysicalFirstOrder R ρ u T Lc U hR hρ hT dt_ρ dt_u dt_T dρ dT du ∈
      (collisionInvariantSubspace R ρ u T)ᗮ := by
  rw [bgkPhysicalFirstOrder_def]
  exact Submodule.smul_mem _ _ (sub_collProj_mem_orthogonal R ρ u T _)
/-- `bgkPhysicalFirstOrder` is `(L_c / U) • firstOrderCorrection ... bgkNondimPseudoinverse`. -/
theorem bgkPhysicalFirstOrder_eq_smul_firstOrderCorrection {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T Lc U : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ)
    (dρ dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    bgkPhysicalFirstOrder R ρ u T Lc U hR hρ hT dt_ρ dt_u dt_T dρ dT du =
      (Lc / U) • firstOrderCorrection R ρ u T hR hρ hT (bgkNondimPseudoinverse R ρ u T)
        dt_ρ dt_u dt_T dρ du dT := by
  rw [bgkPhysicalFirstOrder_def, firstOrderCorrection_def, kineticResponseCLM_bgkNondim_eq,
    neg_apply, sub_apply, ContinuousLinearMap.id_apply, smul_neg, neg_smul]

/-- Exact BGK stress transport evaluation `K_BGK[S f^(0)] = (-2 ρ R T τ) • S` (`1 ≤ d`). -/
theorem transportMapCLM_bgk_streaming {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (tau : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ)
    (dρ dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    transportMapCLM R ρ u T hR hρ hT (bgkPseudoinverse R ρ u T tau)
      (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT) =
      (-2 * ρ * R * T * tau) • deviatoricStrain du := by
  rw [transportMapCLM_apply_eq, kineticResponseCLM_bgk_eq, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_smul,
    deviatoricMomentCLM_sub_collProj_streamingMaxwellianLp hd hR hρ hT, smul_smul]
  congr 1; ring
/-- Nondimensional BGK stress evaluation `K_{L̃_BGK}[S f^(0)] = (-2 ρ R T) • S` (`τ = 1`). -/
theorem transportMapCLM_bgkNondim_streaming {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ)
    (dρ dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    transportMapCLM R ρ u T hR hρ hT (bgkNondimPseudoinverse R ρ u T)
      (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT) =
      (-2 * ρ * R * T) • deviatoricStrain du := by
  simpa only [bgkNondimPseudoinverse_def, mul_one] using
    transportMapCLM_bgk_streaming hd 1 hR hρ hT dt_ρ dt_u dt_T dρ dT du
/-- Dimensional BGK first-order stress coefficient `τ^(1) = (-2 ρ R T (L_c / U)) • S`
(`\eqref{eq:tau1-evaluated}`). -/
theorem bgkPhysicalStressCoeff_eq {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T Lc U : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ)
    (dρ dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    deviatoricMomentCLM R ρ u T hR hρ hT
      (bgkPhysicalFirstOrder R ρ u T Lc U hR hρ hT dt_ρ dt_u dt_T dρ dT du) =
      (-2 * ρ * R * T * (Lc / U)) • deviatoricStrain du := by
  rw [bgkPhysicalFirstOrder_def, map_smul,
    deviatoricMomentCLM_sub_collProj_streamingMaxwellianLp hd hR hρ hT, smul_smul]
  congr 1; ring
/-- BGK dynamic viscosity `μ = ρ τ R T`. -/
def bgkViscosity (ρ tau R T : ℝ) : ℝ := ρ * tau * R * T
/-- Defining formula for `bgkViscosity`. -/
theorem bgkViscosity_def (ρ tau R T : ℝ) : bgkViscosity ρ tau R T = ρ * tau * R * T := by rfl
/-- Physical BGK Newtonian stress closure `ε_BGK τ^(1) = -2 μ S` (`\eqref{eq:bgk-viscosity}`). -/
theorem bgkPhysicalStress_eq {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T tau Lc U : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (hLc : Lc ≠ 0) (hU : U ≠ 0) (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ)
    (dρ dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    bgkParam tau U Lc • deviatoricMomentCLM R ρ u T hR hρ hT
      (bgkPhysicalFirstOrder R ρ u T Lc U hR hρ hT dt_ρ dt_u dt_T dρ dT du) =
      (-2 * bgkViscosity ρ tau R T) • deviatoricStrain du := by
  rw [bgkPhysicalStressCoeff_eq hd hR hρ hT, smul_smul, bgkParam_def, bgkViscosity_def]
  congr 1; field_simp
/-- BGK Fourier thermal conductivity `κ = ((d + 2) / 2) ρ τ R² T`. -/
def bgkThermalConductivity (d : ℕ) (ρ tau R T : ℝ) : ℝ := ((d : ℝ) + 2) / 2 * ρ * tau * R ^ 2 * T
/-- Defining formula for `bgkThermalConductivity`. -/
theorem bgkThermalConductivity_def (d : ℕ) (ρ tau R T : ℝ) :
    bgkThermalConductivity d ρ tau R T = ((d : ℝ) + 2) / 2 * ρ * tau * R ^ 2 * T := by rfl
/-- Exact BGK heat-flux transport evaluation `K_{q, BGK}[S f^(0)] = -((d + 2)/2) ρ R² T τ ∇T`. -/
theorem heatFluxTransportMapCLM_bgk_streaming {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (tau : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ)
    (dρ dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    heatFluxTransportMapCLM R ρ u T hR hρ hT (bgkPseudoinverse R ρ u T tau)
      (streamingMaxwellianLp R ρ u T hR hρ hT dt_ρ dt_u dt_T dρ du dT) =
      (-((d : ℝ) + 2) / 2 * ρ * R ^ 2 * T * tau) • spatialGradVec dT := by
  rw [heatFluxTransportMapCLM_apply_eq, kineticResponseCLM_bgk_eq, smul_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_smul,
    heatFluxMomentCLM_sub_collProj_streamingMaxwellianLp hd hR hρ hT, smul_smul]
  congr 1; ring
/-- Physical BGK Fourier heat-flux closure `ε_BGK q^(1) = -κ ∇T`. -/
theorem bgkPhysicalHeatFlux_eq {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T tau Lc U : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (hLc : Lc ≠ 0) (hU : U ≠ 0) (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ)
    (dρ dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    bgkParam tau U Lc • heatFluxMomentCLM R ρ u T hR hρ hT
      (bgkPhysicalFirstOrder R ρ u T Lc U hR hρ hT dt_ρ dt_u dt_T dρ dT du) =
      (-bgkThermalConductivity d ρ tau R T) • spatialGradVec dT := by
  rw [bgkPhysicalFirstOrder_def, map_smul,
    heatFluxMomentCLM_sub_collProj_streamingMaxwellianLp hd hR hρ hT, smul_smul, smul_smul,
    bgkParam_def, bgkThermalConductivity_def]
  congr 1; field_simp
/-- Exact BGK pressure-tensor decomposition specializing `main_pressure_decomposition`:
`P[f_ε] = (ρ R T) I + ε (-2 ρ R T τ S) + P[R_ε]` with `O(ε²)` error bounds. -/
theorem bgk_pressure_decomposition {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {T : ℝ} (tau : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (hT : 0 < T)
    (dt_ρ : ℝ) (dt_u : EuclideanSpace ℝ (Fin d)) (dt_T : ℝ)
    (dρ dT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) {ε C_R : ℝ}
    (R_eps : WeightedVelL2 R ρ u T) (hRem : ‖R_eps‖ ≤ C_R * ε ^ 2) :
    let f1 := firstOrderCorrection R ρ u T hR hρ hT (bgkPseudoinverse R ρ u T tau)
      dt_ρ dt_u dt_T dρ du dT
    let f_eps := maxwellianLp R ρ u T hR hρ hT + ε • f1 + R_eps
    let tau1_bgk := (-2 * ρ * R * T * tau) • deviatoricStrain du
    pressureMomentCLM R ρ u T hR hρ hT f_eps = (ρ * R * T) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        ε • tau1_bgk + pressureMomentCLM R ρ u T hR hρ hT R_eps ∧
      ‖pressureMomentCLM R ρ u T hR hρ hT f_eps -
          ((ρ * R * T) • (1 : Matrix (Fin d) (Fin d) ℝ) + ε • tau1_bgk)‖ ≤
        √((d : ℝ) * ((d : ℝ) + 2) * ρ) * (R * T) * C_R * ε ^ 2 ∧
      ‖deviatoricMomentCLM R ρ u T hR hρ hT f_eps - ε • tau1_bgk‖ ≤
        √(((d : ℝ) - 1) * ((d : ℝ) + 2) * ρ) * (R * T) * C_R * ε ^ 2 := by
  have hmain := main_pressure_decomposition hR hρ hT hd (bgkPseudoinverse R ρ u T tau)
    dt_ρ dt_u dt_T dρ du dT R_eps hRem
  simpa only [transportMapCLM_bgk_streaming hd tau hR hρ hT dt_ρ dt_u dt_T dρ dT du] using hmain
end BGKTransportAndViscosity

/-! ### 4. BGK Remainder Estimate and End-to-End `L²_x` Closure -/

section BGKRemainderAndClosure
private lemma inner_bgkLinearPMap_one_self_eq {d : ℕ} (R ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (T : ℝ) (r : WeightedVelL2 R ρ u T) :
    ⟪bgkLinearPMap R ρ u T 1 ⟨r, mem_bgkLinearPMap_domain R ρ u T 1 r⟩, r⟫_ℝ =
      -‖remainderOrthog r‖ ^ 2 := by
  have hsub : bgkLinearPMap R ρ u T 1 ⟨r, mem_bgkLinearPMap_domain R ρ u T 1 r⟩ =
      -remainderOrthog r := by
    rw [bgkLinearPMap_apply, bgkLinearCLM_apply, inv_one, neg_one_smul, remainderOrthog_def]
  have hinner : ⟪remainderOrthog r, r⟫_ℝ = ‖remainderOrthog r‖ ^ 2 := by
    nth_rw 2 [← remainderParallel_add_remainderOrthog r]
    rw [inner_add_right, (real_inner_comm _ _).trans (inner_remainderParallel_remainderOrthog r),
      zero_add, real_inner_self_eq_norm_sq]
  rw [hsub, inner_neg_left, hinner]

/-- **BGK conditional remainder estimate**: specializes
`conditional_chapman_enskog_remainder_estimate` to `(bgkLinearPMap (R x) (ρ x) (u x) (T x) 1)`
with uniform spectral gap `λ₀ = 1` at `ε = bgkParam tau U Lc`, yielding `C_T` independent of
`x`, `C_orth`, and `ε_BGK`. -/
theorem bgk_conditional_remainder_estimate {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {R ρ : Ω → ℝ} {u : Ω → EuclideanSpace ℝ (Fin d)} {T : Ω → ℝ}
    {T_end ε₀ C₀ C_par C_orth C₂ C₃ C₄ : ℝ} (hTend : 0 ≤ T_end)
    (h_abs : 2 * C_orth * ε₀ ≤ 1) (hC_par : 0 ≤ C_par) (hC_orth : 0 ≤ C_orth) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) {tau U Lc : ℝ}
    (R_eps : ℝ → (x : Ω) → WeightedVelL2 (R x) (ρ x) (u x) (T x)) (de_par de_perp : ℝ → ℝ)
    (hε : 0 < bgkParam tau U Lc) (hε_le : bgkParam tau U Lc ≤ ε₀)
    (hint : ∀ t ∈ Icc 0 T_end, Integrable (fun x ↦ ‖remainderParallel (R_eps t x)‖ ^ 2) μ ∧
      Integrable (fun x ↦ ‖remainderOrthog (R_eps t x)‖ ^ 2) μ)
    (hderiv : ∀ t ∈ Icc 0 T_end,
      HasDerivAt (fun s ↦ ∫ x, ‖remainderParallel (R_eps s x)‖ ^ 2 ∂μ) (de_par t) t ∧
      HasDerivAt (fun s ↦ ∫ x, ‖remainderOrthog (R_eps s x)‖ ^ 2 ∂μ) (de_perp t) t)
    (hcont_dpar : ContinuousOn de_par (Icc 0 T_end))
    (hcont_dperp : ContinuousOn de_perp (Icc 0 T_end))
    (hineq_perp : ∀ t ∈ Icc 0 T_end, (1 / 2 : ℝ) * de_perp t ≤
      (bgkParam tau U Lc)⁻¹ * ∫ x, ⟪bgkLinearPMap (R x) (ρ x) (u x) (T x) 1
        ⟨R_eps t x, mem_bgkLinearPMap_domain (R x) (ρ x) (u x) (T x) 1 (R_eps t x)⟩,
          R_eps t x⟫_ℝ ∂μ +
        C_par * (∫ x, ‖remainderParallel (R_eps t x)‖ ^ 2 ∂μ) +
        C_orth * (∫ x, ‖remainderOrthog (R_eps t x)‖ ^ 2 ∂μ) + C₂ * bgkParam tau U Lc ^ 4)
    (hineq_par : ∀ t ∈ Icc 0 T_end,
      (1 / 2 : ℝ) * de_par t ≤ C₃ * (∫ x, ‖R_eps t x‖ ^ 2 ∂μ) + C₄ * bgkParam tau U Lc ^ 4)
    (hinit : ∫ x, ‖R_eps 0 x‖ ^ 2 ∂μ ≤ C₀ * bgkParam tau U Lc ^ 4) :
    let ε_BGK := bgkParam tau U Lc
    let C_T := √((C₀ + 2 * (C₂ + C₄) * T_end) * Real.exp (2 * (C_par + C₃) * T_end))
    (∀ t ∈ Icc 0 T_end, √(∫ x, ‖R_eps t x‖ ^ 2 ∂μ) ≤ C_T * ε_BGK ^ 2) ∧
      ((1 / ε_BGK) * ∫ s in 0..T_end, (∫ x, ‖remainderOrthog (R_eps s x)‖ ^ 2 ∂μ) ≤
        (C₀ + 2 * (C₂ + C₄) * T_end) *
          (1 + 2 * (C_par + C₃) * T_end * Real.exp (2 * (C_par + C₃) * T_end)) * ε_BGK ^ 4) := by
  have hdiss : ∀ t ∈ Icc 0 T_end,
      (1 / 2 : ℝ) * de_perp t + (1 / bgkParam tau U Lc) *
          (∫ x, ‖remainderOrthog (R_eps t x)‖ ^ 2 ∂μ) ≤
        C_par * (∫ x, ‖remainderParallel (R_eps t x)‖ ^ 2 ∂μ) +
          C_orth * (∫ x, ‖remainderOrthog (R_eps t x)‖ ^ 2 ∂μ) +
          C₂ * bgkParam tau U Lc ^ 4 := fun t ht ↦ by
    have hL_int : Integrable (fun x ↦ ⟪bgkLinearPMap (R x) (ρ x) (u x) (T x) 1
        ⟨R_eps t x, mem_bgkLinearPMap_domain (R x) (ρ x) (u x) (T x) 1 (R_eps t x)⟩,
        R_eps t x⟫_ℝ) μ :=
      (hint t ht).2.neg.congr (Filter.Eventually.of_forall fun x ↦
        (inner_bgkLinearPMap_one_self_eq (R x) (ρ x) (u x) (T x) (R_eps t x)).symm)
    have hcoerc := integral_remainder_dissipation_le_of_formalAdjoint hε
      (fun x ↦ isFormalAdjoint_of_isSelfAdjoint
        (isSelfAdjoint_bgkLinearPMap (R x) (ρ x) (u x) (T x) 1))
      (fun x ↦ isCollisionInvariantNullOn_bgkLinearPMap (R x) (ρ x) (u x) (T x) 1)
      (fun x ↦ isSpectralGapCoercive_bgkLinearPMap (R x) (ρ x) (u x) (T x) one_pos)
      (fun x ↦ mem_bgkLinearPMap_domain (R x) (ρ x) (u x) (T x) 1 (R_eps t x))
      hL_int (hint t ht).2
    linarith [hineq_perp t ht]
  exact conditional_chapman_enskog_remainder_estimate hTend one_pos h_abs hC_par hC_orth
    hC₂ hC₃ hC₄ R_eps de_par de_perp hε hε_le hint hderiv hcont_dpar hcont_dperp hdiss
    hineq_par hinit

/-- **End-to-end BGK `L²_x` pressure-tensor closure**: combines
`bgk_conditional_remainder_estimate` and `main_spatial_pressure_decomposition` to bound the
`L²_x` deviation from `(ρ R T) I + ε_BGK τ^(1)_BGK` by `C_P_max * C_T * ε_BGK²`. -/
theorem bgk_chapman_enskog_closure_with_remainder {d : ℕ} (hd : 1 ≤ d) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {R : ℝ} (hR : 0 < R) {ρ : Ω → ℝ}
    {u : Ω → EuclideanSpace ℝ (Fin d)} {T : Ω → ℝ} {ρ_min ρ_max U_max T_min T_max : ℝ}
    (hMac : IsUniformlyBoundedMacroscopic ρ u T ρ_min ρ_max U_max T_min T_max)
    {T_end ε₀ C₀ C_par C_orth C₂ C₃ C₄ : ℝ} (hTend : 0 ≤ T_end)
    (h_abs : 2 * C_orth * ε₀ ≤ 1) (hC_par : 0 ≤ C_par) (hC_orth : 0 ≤ C_orth) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄) {tau U Lc : ℝ}
    (dt_ρ : ℝ → Ω → ℝ) (dt_u : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (dt_T : ℝ → Ω → ℝ)
    (dρ : ℝ → Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (du : ℝ → Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (dT : ℝ → Ω → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (R_eps : ℝ → (x : Ω) → WeightedVelL2 R (ρ x) (u x) (T x)) (de_par de_perp : ℝ → ℝ)
    (hε : 0 < bgkParam tau U Lc) (hε_le : bgkParam tau U Lc ≤ ε₀)
    (hint : ∀ t ∈ Icc 0 T_end, Integrable (fun x ↦ ‖remainderParallel (R_eps t x)‖ ^ 2) μ ∧
      Integrable (fun x ↦ ‖remainderOrthog (R_eps t x)‖ ^ 2) μ)
    (hderiv : ∀ t ∈ Icc 0 T_end,
      HasDerivAt (fun s ↦ ∫ x, ‖remainderParallel (R_eps s x)‖ ^ 2 ∂μ) (de_par t) t ∧
      HasDerivAt (fun s ↦ ∫ x, ‖remainderOrthog (R_eps s x)‖ ^ 2 ∂μ) (de_perp t) t)
    (hcont_dpar : ContinuousOn de_par (Icc 0 T_end))
    (hcont_dperp : ContinuousOn de_perp (Icc 0 T_end))
    (hineq_perp : ∀ t ∈ Icc 0 T_end, (1 / 2 : ℝ) * de_perp t ≤
      (bgkParam tau U Lc)⁻¹ * ∫ x, ⟪bgkLinearPMap R (ρ x) (u x) (T x) 1
        ⟨R_eps t x, mem_bgkLinearPMap_domain R (ρ x) (u x) (T x) 1 (R_eps t x)⟩,
          R_eps t x⟫_ℝ ∂μ +
        C_par * (∫ x, ‖remainderParallel (R_eps t x)‖ ^ 2 ∂μ) +
        C_orth * (∫ x, ‖remainderOrthog (R_eps t x)‖ ^ 2 ∂μ) + C₂ * bgkParam tau U Lc ^ 4)
    (hineq_par : ∀ t ∈ Icc 0 T_end,
      (1 / 2 : ℝ) * de_par t ≤ C₃ * (∫ x, ‖R_eps t x‖ ^ 2 ∂μ) + C₄ * bgkParam tau U Lc ^ 4)
    (hinit : ∫ x, ‖R_eps 0 x‖ ^ 2 ∂μ ≤ C₀ * bgkParam tau U Lc ^ 4)
    (hP_meas : ∀ t ∈ Icc 0 T_end, AEStronglyMeasurable (fun x ↦ pressureMomentCLM R (ρ x) (u x)
      (T x) hR (hMac.rho_pos x) (hMac.temp_pos x) (R_eps t x)) μ) :
    let ε_BGK := bgkParam tau U Lc
    let C_T := √((C₀ + 2 * (C₂ + C₄) * T_end) * Real.exp (2 * (C_par + C₃) * T_end))
    let C_P_max := √((d : ℝ) * ((d : ℝ) + 2) * ρ_max) * (R * T_max)
    ∀ t ∈ Icc 0 T_end,
      let f1_bgk := fun x ↦ firstOrderCorrection R (ρ x) (u x) (T x) hR (hMac.rho_pos x)
        (hMac.temp_pos x) (bgkNondimPseudoinverse R (ρ x) (u x) (T x))
        (dt_ρ t x) (dt_u t x) (dt_T t x) (dρ t x) (du t x) (dT t x)
      let f_eps := fun x ↦ maxwellianLp R (ρ x) (u x) (T x) hR (hMac.rho_pos x)
        (hMac.temp_pos x) + ε_BGK • f1_bgk x + R_eps t x
      let tau1_bgk := fun x ↦ (-2 * ρ x * R * T x) • deviatoricStrain (du t x)
      let err := fun x ↦ pressureMomentCLM R (ρ x) (u x) (T x) hR (hMac.rho_pos x)
        (hMac.temp_pos x) (f_eps x) - ((ρ x * R * T x) • (1 : Matrix (Fin d) (Fin d) ℝ) +
          ε_BGK • tau1_bgk x)
      Integrable (fun x ↦ ‖err x‖ ^ 2) μ ∧
        √(∫ x, ‖err x‖ ^ 2 ∂μ) ≤ C_P_max * C_T * ε_BGK ^ 2 := by
  intro ε_BGK C_T C_P_max t ht f1_bgk f_eps tau1_bgk err
  have hrem := (bgk_conditional_remainder_estimate (R := fun _ ↦ R) hTend h_abs hC_par hC_orth
    hC₂ hC₃ hC₄ R_eps de_par de_perp hε hε_le hint hderiv hcont_dpar hcont_dperp hineq_perp
    hineq_par hinit).1 t ht
  have hRem_int : Integrable (fun x ↦ ‖R_eps t x‖ ^ 2) μ :=
    ((hint t ht).1.add (hint t ht).2).congr (Filter.Eventually.of_forall fun x ↦
      (norm_sq_eq_remainderParallel_add_remainderOrthog (R_eps t x)).symm)
  have hf1_orth : ∀ x, f1_bgk x ∈ (collisionInvariantSubspace R (ρ x) (u x) (T x))ᗮ := fun x ↦ by
    dsimp only [f1_bgk]; rw [firstOrderCorrection_def]
    exact kineticResponseCLM_apply_mem_orthog R (ρ x) (u x) (T x) _ _
  have htau1 (x : Ω) : deviatoricMomentCLM R (ρ x) (u x) (T x) hR (hMac.rho_pos x)
      (hMac.temp_pos x) (f1_bgk x) = tau1_bgk x := by
    dsimp [f1_bgk, tau1_bgk]; rw [firstOrderCorrection_def, ← transportMapCLM_apply_eq]
    exact transportMapCLM_bgkNondim_streaming hd hR (hMac.rho_pos x) (hMac.temp_pos x)
      (dt_ρ t x) (dt_u t x) (dt_T t x) (dρ t x) (dT t x) (du t x)
  simpa only [htau1] using main_spatial_pressure_decomposition μ hR hMac f1_bgk hf1_orth
    (R_eps t) hRem_int hrem (hP_meas t ht)
end BGKRemainderAndClosure

/-! ### 5. Non-Degenerate 3D (`d = 3`) Periodic Euler--BGK Realizations -/

section Realizations3D
/-- Explicit real 3D periodic shear mode `sin(x₁)` in
`PeriodicBox.PeriodicBoxSobolev (fun _ : Fin 3 ↦ 2 * Real.pi) 2`. -/
def periodicSinMode3D : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin 3 ↦ 2 * Real.pi) 2 :=
  PeriodicBox.single (fun _ : Fin 3 ↦ 2 * Real.pi) 2 (Pi.single 1 1) (-Complex.I / 2) +
    PeriodicBox.single (fun _ : Fin 3 ↦ 2 * Real.pi) 2 (-Pi.single 1 1) (Complex.I / 2)
/-- Defining formula for `periodicSinMode3D`. -/
theorem periodicSinMode3D_def : periodicSinMode3D =
    PeriodicBox.single (fun _ : Fin 3 ↦ 2 * Real.pi) 2 (Pi.single 1 1) (-Complex.I / 2) +
      PeriodicBox.single (fun _ : Fin 3 ↦ 2 * Real.pi) 2 (-Pi.single 1 1) (Complex.I / 2) :=
  by rfl
/-- `periodicSinMode3D` satisfies the reality condition `IsRealPeriodicSobolev`. -/
theorem isRealPeriodicSobolev_periodicSinMode3D : IsRealPeriodicSobolev periodicSinMode3D := by
  rw [isRealPeriodicSobolev_iff]; ext k
  rw [PeriodicBox.conj_coeff, periodicSinMode3D_def]
  simp only [PeriodicBox.add_coeff, PeriodicBox.single_coeff, map_add]
  have hne : (Pi.single 1 1 : Fin 3 → ℤ) ≠ -Pi.single 1 1 := fun h ↦ by
    have h1 := congrFun h 1; simp at h1
  by_cases h1 : k = Pi.single 1 1
  · subst h1; simp [neg_eq_iff_eq_neg, hne, map_ofNat]
  · by_cases h2 : k = -Pi.single 1 1
    · subst h2; simp [neg_eq_iff_eq_neg, hne, map_ofNat]
    · simp [h1, h2, neg_eq_iff_eq_neg]
/-- `periodicSinMode3D` is non-zero in `PeriodicBoxSobolev`. -/
theorem periodicSinMode3D_ne_zero : periodicSinMode3D ≠ 0 := by
  intro h0
  have hc := congrArg (fun f : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin 3 ↦ 2 * Real.pi) 2 ↦
    f.coeff (Pi.single 1 1)) h0
  have hne : (Pi.single 1 1 : Fin 3 → ℤ) ≠ -Pi.single 1 1 := fun heq ↦ by
    have h1 := congrFun heq 1; simp at h1
  rw [periodicSinMode3D_def, PeriodicBox.add_coeff, PeriodicBox.single_coeff,
    PeriodicBox.single_coeff, PeriodicBox.zero_coeff] at hc
  simp [hne] at hc
/-- Sobolev norm bound on `periodicSinMode3D`. -/
theorem norm_periodicSinMode3D_le : ‖periodicSinMode3D‖ ≤ 2 * √((2 * Real.pi) ^ 3) := by
  let L : Fin 3 → ℝ := fun _ ↦ 2 * Real.pi
  have hL_pos : ∀ j : Fin 3, 0 < L j := fun _ ↦ by positivity
  have hvol : PeriodicBox.boxVol L = (2 * Real.pi) ^ 3 := by
    rw [PeriodicBox.boxVol_eq_prod hL_pos, Finset.prod_const, Finset.card_fin]
  have hsq1 : PeriodicBox.freqSq L (Pi.single 1 1) = 1 := by
    rw [PeriodicBox.freqSq_def, Fin.sum_univ_three]; simp [L, PeriodicBox.freq_of_pos (hL_pos _)]
  have hnw (k : Fin 3 → ℤ) (hk : PeriodicBox.freqSq L k = 1) :
      PeriodicBox.normWeight L 2 k = √((2 * Real.pi) ^ 3) * 2 := by
    rw [PeriodicBox.normWeight_def, PeriodicBox.sobolevWeight_def, hk, hvol,
      div_self two_ne_zero, Real.rpow_one]; norm_num
  have h1 :
      ‖PeriodicBox.single L 2 (Pi.single 1 1) (-Complex.I / 2)‖ = √((2 * Real.pi) ^ 3) := by
    rw [PeriodicBox.norm_single, hnw _ hsq1, show ‖-Complex.I / 2‖ = 1 / 2 by norm_num]; ring
  have h2 :
      ‖PeriodicBox.single L 2 (-Pi.single 1 1) (Complex.I / 2)‖ = √((2 * Real.pi) ^ 3) := by
    rw [PeriodicBox.norm_single, hnw _ (by rw [PeriodicBox.freqSq_neg, hsq1]),
      show ‖Complex.I / 2‖ = 1 / 2 by norm_num]; ring
  rw [periodicSinMode3D_def]
  exact (norm_add_le _ _).trans (by
    rw [show (fun _ : Fin 3 ↦ 2 * Real.pi) = L from rfl, h1, h2]; linarith)

private lemma realPeriodicEval_cast_add {d : ℕ} {a b : Fin d → ℝ} {s : ℝ}
    (hs : (d : ℝ) / 2 < s) {L : Fin d → ℝ} (hL : L = fun j ↦ b j - a j)
    (u v : PeriodicBox.PeriodicBoxSobolev L s) (x : Fin d → ℝ) :
    realPeriodicEval a b (hL ▸ (u + v)) x =
      realPeriodicEval a b (hL ▸ u) x + realPeriodicEval a b (hL ▸ v) x := by
  cases hL; simp only [realPeriodicEval_apply, PeriodicBox.eval_add a b hs u v x, Complex.add_re]

private lemma realPeriodicEval_cast_single {d : ℕ} {a b : Fin d → ℝ} {s : ℝ}
    {L : Fin d → ℝ} (hL : L = fun j ↦ b j - a j) (k : Fin d → ℤ) (c : ℂ) (x : Fin d → ℝ) :
    realPeriodicEval a b (hL ▸ PeriodicBox.single L s k c) x =
      (c * PeriodicBox.boxChar a b k x).re := by
  cases hL; simp only [realPeriodicEval_apply, PeriodicBox.eval_single]

/-- Pointwise evaluation of `periodicSinMode3D` on `[0, 2π]³` equals `sin(x₁)`. -/
theorem realPeriodicEval_periodicSinMode3D (x : Fin 3 → ℝ) :
    realPeriodicEval (fun _ ↦ 0) (fun _ ↦ 2 * Real.pi)
      ((funext fun _ ↦ (sub_zero (2 * Real.pi)).symm :
        (fun _ : Fin 3 ↦ 2 * Real.pi) = fun _ ↦ 2 * Real.pi - 0) ▸ periodicSinMode3D) x =
      Real.sin (x 1) := by
  let hL : (fun _ : Fin 3 ↦ 2 * Real.pi) = fun _ ↦ 2 * Real.pi - 0 :=
    funext fun _ ↦ (sub_zero (2 * Real.pi)).symm
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hfreq (j : Fin 3) : PeriodicBox.freq (fun _ : Fin 3 ↦ 2 * Real.pi) (Pi.single 1 1) j =
      if j = 1 then 1 else 0 := by
    rw [PeriodicBox.freq_of_pos (by positivity)]; by_cases hj : j = 1 <;> simp [hj, hpi]
  have hchar1 : PeriodicBox.boxChar (fun _ : Fin 3 ↦ 0) (fun _ ↦ 2 * Real.pi)
      (Pi.single 1 1) x = Complex.exp ((x 1 : ℂ) * Complex.I) := by
    rw [PeriodicBox.boxChar_def, Fin.sum_univ_three]; simp_rw [sub_zero]
    simp only [hfreq, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, zero_add,
      add_zero, mul_comm Complex.I]
  have hchar2 : PeriodicBox.boxChar (fun _ : Fin 3 ↦ 0) (fun _ ↦ 2 * Real.pi)
      (-Pi.single 1 1) x = Complex.exp (((-x 1 : ℝ) : ℂ) * Complex.I) := by
    rw [PeriodicBox.boxChar_def, Fin.sum_univ_three]; simp_rw [sub_zero]
    simp only [PeriodicBox.freq_neg, hfreq, Fin.isValue, Fin.reduceEq, ↓reduceIte, neg_zero,
      zero_mul, one_mul, neg_mul, zero_add, add_zero, Complex.ofReal_neg, mul_comm Complex.I]
  have hre (r : ℝ) : (Complex.exp ((r : ℂ) * Complex.I)).im = Real.sin r := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [periodicSinMode3D_def, realPeriodicEval_cast_add (by norm_num) hL,
    realPeriodicEval_cast_single hL, realPeriodicEval_cast_single hL, hchar1, hchar2]
  simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, neg_zero, zero_mul, zero_div, zero_sub, neg_div]
  rw [hre (x 1), hre (-x 1), Real.sin_neg]; ring
/-- Uniform pointwise boundedness `|realPeriodicEval ... periodicSinMode3D x| ≤ 1`. -/
theorem abs_realPeriodicEval_periodicSinMode3D_le (x : Fin 3 → ℝ) :
    |realPeriodicEval (fun _ ↦ 0) (fun _ ↦ 2 * Real.pi)
      ((funext fun _ ↦ (sub_zero (2 * Real.pi)).symm :
        (fun _ : Fin 3 ↦ 2 * Real.pi) = fun _ ↦ 2 * Real.pi - 0) ▸ periodicSinMode3D) x| ≤ 1 := by
  rw [realPeriodicEval_periodicSinMode3D x]; exact Real.abs_sin_le_one (x 1)
/-- Non-constancy and non-vanishing of `periodicSinMode3D`'s evaluation on `[0, 2π]³`. -/
theorem exists_periodicSinMode3D_nonconstant :
    ∃ x y : Fin 3 → ℝ,
      realPeriodicEval (fun _ ↦ 0) (fun _ ↦ 2 * Real.pi)
        ((funext fun _ ↦ (sub_zero (2 * Real.pi)).symm :
          (fun _ : Fin 3 ↦ 2 * Real.pi) = fun _ ↦ 2 * Real.pi - 0) ▸ periodicSinMode3D) x = 0 ∧
      realPeriodicEval (fun _ ↦ 0) (fun _ ↦ 2 * Real.pi)
        ((funext fun _ ↦ (sub_zero (2 * Real.pi)).symm :
          (fun _ : Fin 3 ↦ 2 * Real.pi) = fun _ ↦ 2 * Real.pi - 0) ▸ periodicSinMode3D) y = 1 :=
  ⟨0, fun j ↦ if j = 1 then Real.pi / 2 else 0, by
    rw [realPeriodicEval_periodicSinMode3D, realPeriodicEval_periodicSinMode3D]; simp⟩

/-- **Non-degenerate 3D shear Euler--BGK witness** (`cor:necessity` & `cor:constitutive`):
explicit `(u, dt_u, du)` at `(R, ρ, T, tau, Lc, U) = (1, 1, 1, 1, 1, 1)` with `du ≠ 0`,
`∇ · u = 0`, `S ≠ 0`, `IsCompressibleEulerAt`, `S f^(0) ∈ N(L)ᗮ`, `L_BGK f^(1) = S f^(0)`,
`f^(1) ≠ 0`, and `τ^(1) = -2 μ S ≠ 0`. -/
theorem exists_bgk_shear_euler_witness :
    ∃ (u dt_u : EuclideanSpace ℝ (Fin 3))
      (du : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      du ≠ 0 ∧ velocityDivergence du = 0 ∧ deviatoricStrain du ≠ 0 ∧ dt_u = -du u ∧
      IsCompressibleEulerAt 1 1 u 1 0 dt_u 0 0 du 0 ∧
      streamingMaxwellianLp 1 1 u 1 one_pos one_pos one_pos 0 dt_u 0 0 du 0 ∈
        (collisionInvariantSubspace 1 1 u 1)ᗮ ∧
      let S := streamingMaxwellianLp 1 1 u 1 one_pos one_pos one_pos 0 dt_u 0 0 du 0
      let f1 := firstOrderCorrection 1 1 u 1 one_pos one_pos one_pos
        (bgkPseudoinverse 1 1 u 1 1) 0 dt_u 0 0 du 0
      let tau1 := firstOrderDeviatoricStress 1 1 u 1 one_pos one_pos one_pos
        (bgkPseudoinverse 1 1 u 1 1) 0 dt_u 0 0 du 0
      f1 ≠ 0 ∧
      bgkLinearPMap 1 1 u 1 1 ⟨f1, mem_bgkLinearPMap_domain 1 1 u 1 1 f1⟩ = S ∧
      bgkPhysicalFirstOrder 1 1 u 1 1 1 one_pos one_pos one_pos 0 dt_u 0 0 0 du = f1 ∧
      tau1 = (-2 * bgkViscosity 1 1 1 1) • deviatoricStrain du ∧ tau1 ≠ 0 := by
  let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let du : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight e0
  let dt_u := -du u
  have hdu_ne : du ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
      f u 0) h0
    simp [du, u, e0, EuclideanSpace.proj] at h1
  have hdiv : velocityDivergence du = 0 := by
    rw [velocityDivergence_def, Matrix.trace]
    simp [du, e0, EuclideanSpace.proj, velocityGradMatrix_apply, Fin.sum_univ_three]
  have hS_ne : deviatoricStrain du ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1
    rw [deviatoricStrain_apply, hdiv, Matrix.zero_apply] at h01
    simp [du, e0, EuclideanSpace.proj, velocityGradMatrix_apply] at h01
  have hEuler : IsCompressibleEulerAt 1 1 u 1 0 dt_u 0 0 du 0 := by
    rw [isCompressibleEulerAt_iff]
    refine ⟨by rw [eulerMassResidual_def, hdiv]; simp,
      by rw [eulerMomentumResidual_def]; ext i; simp [dt_u, spatialGradVec_apply],
      by rw [eulerTempResidual_def, hdiv]; simp⟩
  have hS_orth :=
    streamingMaxwellianLp_mem_orthog_of_euler (by omega) one_pos one_pos one_pos hEuler
  let S := streamingMaxwellianLp 1 1 u 1 one_pos one_pos one_pos 0 dt_u 0 0 du 0
  let f1 := firstOrderCorrection 1 1 u 1 one_pos one_pos one_pos
    (bgkPseudoinverse 1 1 u 1 1) 0 dt_u 0 0 du 0
  let tau1 := firstOrderDeviatoricStress 1 1 u 1 one_pos one_pos one_pos
    (bgkPseudoinverse 1 1 u 1 1) 0 dt_u 0 0 du 0
  have hwp := main_well_posed_response one_pos one_pos one_pos (by omega)
    (isFredholmPseudoinverse_bgk 1 1 u 1 one_pos) hEuler
  have hL : bgkLinearPMap 1 1 u 1 1 ⟨f1, mem_bgkLinearPMap_domain 1 1 u 1 1 f1⟩ = S := by
    simpa only using hwp.2.1.2.2
  have htau : tau1 = (-2 * bgkViscosity 1 1 1 1) • deviatoricStrain du := by
    dsimp only [tau1]; rw [firstOrderDeviatoricStress_def,
      transportMapCLM_bgk_streaming (by omega) 1 one_pos one_pos one_pos 0 dt_u 0 0 0 du,
      bgkViscosity_def]; congr 1; norm_num
  have htau_ne : tau1 ≠ 0 := by
    rw [htau]; refine smul_ne_zero (by rw [bgkViscosity_def]; norm_num) hS_ne
  have hf1_ne := (necessity_of_first_order_correction one_pos one_pos one_pos
    (bgkPseudoinverse 1 1 u 1 1) 0 dt_u 0 0 du 0).2 htau_ne
  have hphys :
      bgkPhysicalFirstOrder 1 1 u 1 1 1 one_pos one_pos one_pos 0 dt_u 0 0 0 du = f1 := by
    rw [bgkPhysicalFirstOrder_eq_smul_firstOrderCorrection, div_one, one_smul]; rfl
  exact ⟨u, dt_u, du, hdu_ne, hdiv, hS_ne, rfl, hEuler, hS_orth, hf1_ne, hL, hphys, htau, htau_ne⟩

/-- **Non-degenerate 3D isobaric thermal Euler--BGK witness** (`thm:main (v)`): explicit
isobaric state with `u = 0, du = 0`, `dT ≠ 0`, `dρ = -dT`, `dt_ρ = dt_u = dt_T = 0` at
`(R, ρ, T, tau, Lc, U) = (1, 1, 1, 1, 1, 1)` satisfying `IsCompressibleEulerAt`,
`f^(1) ≠ 0`, `τ^(1) = 0`, and `q^(1) ≠ 0`. -/
theorem exists_bgk_isobaric_thermal_witness :
    ∃ (dρ dT : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      dT ≠ 0 ∧ dρ = -dT ∧ IsCompressibleEulerAt 1 1 0 1 0 0 0 dρ 0 dT ∧
      let S := streamingMaxwellianLp 1 1 0 1 one_pos one_pos one_pos 0 0 0 dρ 0 dT
      let f1 := firstOrderCorrection 1 1 0 1 one_pos one_pos one_pos
        (bgkPseudoinverse 1 1 0 1 1) 0 0 0 dρ 0 dT
      let tau1 := firstOrderDeviatoricStress 1 1 0 1 one_pos one_pos one_pos
        (bgkPseudoinverse 1 1 0 1 1) 0 0 0 dρ 0 dT
      let q1 := firstOrderHeatFlux 1 1 0 1 one_pos one_pos one_pos
        (bgkPseudoinverse 1 1 0 1 1) 0 0 0 dρ 0 dT
      f1 ≠ 0 ∧ bgkLinearPMap 1 1 0 1 1 ⟨f1, mem_bgkLinearPMap_domain 1 1 0 1 1 f1⟩ = S ∧
      tau1 = 0 ∧ q1 = (-bgkThermalConductivity 3 1 1 1 1) • spatialGradVec dT ∧ q1 ≠ 0 := by
  let dT : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let dρ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := -dT
  have hdT_ne : dT ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦
      f (EuclideanSpace.single 0 1)) h0; simp [dT] at h1
  have hv0 : velocityGradMatrix (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] _) = 0 := by ext i j; simp
  have hgrad_neg : spatialGradVec (-dT) = -spatialGradVec dT := by ext i; simp
  have hEuler : IsCompressibleEulerAt 1 1 0 1 0 0 0 dρ 0 dT := by
    rw [isCompressibleEulerAt_iff]
    refine ⟨by rw [eulerMassResidual_def, velocityDivergence_def, hv0]; simp, ?_,
      by rw [eulerTempResidual_def, velocityDivergence_def, hv0]; simp⟩
    rw [eulerMomentumResidual_def]; simp [dρ, hgrad_neg]
  let S := streamingMaxwellianLp 1 1 0 1 one_pos one_pos one_pos 0 0 0 dρ 0 dT
  let f1 := firstOrderCorrection 1 1 0 1 one_pos one_pos one_pos
    (bgkPseudoinverse 1 1 0 1 1) 0 0 0 dρ 0 dT
  let tau1 := firstOrderDeviatoricStress 1 1 0 1 one_pos one_pos one_pos
    (bgkPseudoinverse 1 1 0 1 1) 0 0 0 dρ 0 dT
  let q1 := firstOrderHeatFlux 1 1 0 1 one_pos one_pos one_pos
    (bgkPseudoinverse 1 1 0 1 1) 0 0 0 dρ 0 dT
  have hwp := main_well_posed_response one_pos one_pos one_pos (by omega)
    (isFredholmPseudoinverse_bgk 1 1 0 1 one_pos) hEuler
  have hL : bgkLinearPMap 1 1 0 1 1 ⟨f1, mem_bgkLinearPMap_domain 1 1 0 1 1 f1⟩ = S := by
    simpa only using hwp.2.1.2.2
  have htau : tau1 = 0 := by
    dsimp only [tau1]; rw [firstOrderDeviatoricStress_def,
      transportMapCLM_bgk_streaming (by omega) 1 one_pos one_pos one_pos 0 0 0 dρ dT 0,
      show deviatoricStrain (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] _) = 0 from by
        ext i j; simp [velocityDivergence_def, hv0], smul_zero]
  have hq : q1 = (-bgkThermalConductivity 3 1 1 1 1) • spatialGradVec dT := by
    dsimp only [q1]; rw [firstOrderHeatFlux_def,
      heatFluxTransportMapCLM_bgk_streaming (by omega) 1 one_pos one_pos one_pos 0 0 0 dρ dT 0,
      bgkThermalConductivity_def]; congr 1; norm_num
  have hq_ne : q1 ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v : _ → ℝ)) h0) 0
    rw [hq, PiLp.smul_apply, smul_eq_mul, spatialGradVec_apply, PiLp.zero_apply] at h00
    norm_num [dT, bgkThermalConductivity_def] at h00
  have hf1_ne : f1 ≠ 0 := fun h0 ↦ hq_ne <| by
    change firstOrderHeatFlux 1 1 0 1 one_pos one_pos one_pos
      (bgkPseudoinverse 1 1 0 1 1) 0 0 0 dρ 0 dT = 0
    rw [firstOrderHeatFlux_eq_moment_firstOrderCorrection]
    change heatFluxMomentCLM 1 1 0 1 one_pos one_pos one_pos f1 = 0
    rw [h0, map_zero]
  exact ⟨dρ, dT, hdT_ne, rfl, hEuler, hf1_ne, hL, htau, hq, hq_ne⟩
end Realizations3D

end Papers.arxiv_2511_05514
