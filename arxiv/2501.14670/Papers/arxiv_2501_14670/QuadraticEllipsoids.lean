module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Buerger, Mark Cannon, "Safe
   adaptive NMPC using ellipsoidal tubes", arXiv:2501.14670, https://arxiv.org/abs/2501.14670.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.Order.Compact

/-!
# Quadratic Norms, Scaled Ellipsoids, and Block Schur Complements

This module develops the finite-dimensional quadratic norm `‖x‖_Q = (xᵀ Q x)^{1/2}`, scaled
ellipsoids `ℰ(V, β²) = {e | eᵀ V e ≤ β²}`, support-function characterizations of polyhedral
containment (`z +ᵥ ℰ(V, β²) ⊆ {x | H x ≤ h}`), the inscribed ellipsoidal radius
`ρ̂ = min_i (h_i / ‖H_iᵀ‖_{V⁻¹})`, the induced quadratic operator norm squared `‖M V⁻¹ᐟ²‖_W²`,
the block `2 × 2` Schur complement criterion (`posSemidef_fromBlocks_iff_schur₂₂`), and the
scalar inequalities `sq_add_le_weighted_sq` and `sqrt_sq_add_sq_le_add` used in the
terminal-cost analysis of Buerger and Cannon (`arXiv:2501.14670`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_14670

open scoped Matrix Pointwise

/-! ### 1. Quadratic Form and Quadratic Norm -/

/-- The quadratic form `xᵀ Q x` induced by a real matrix `Q`. -/
@[expose] def quadNormSq {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ Q *ᵥ x

/-- The quadratic norm `‖x‖_Q = (xᵀ Q x)^{1/2}` induced by a real matrix `Q`. -/
@[expose] noncomputable def quadNorm {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  Real.sqrt (quadNormSq Q x)

/-- Definitional unfolding of `quadNormSq`. -/
theorem quadNormSq_def {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (x : n → ℝ) :
    quadNormSq Q x = x ⬝ᵥ Q *ᵥ x :=
  rfl

/-- Definitional unfolding of `quadNorm`. -/
theorem quadNorm_def {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (x : n → ℝ) :
    quadNorm Q x = Real.sqrt (quadNormSq Q x) :=
  rfl

/-- The quadratic form evaluates to zero at the zero vector. -/
@[simp]
theorem quadNormSq_zero {n : Type*} [Fintype n] (Q : Matrix n n ℝ) :
    quadNormSq Q 0 = 0 := by
  simp [quadNormSq]

/-- The quadratic norm evaluates to zero at the zero vector. -/
@[simp]
theorem quadNorm_zero {n : Type*} [Fintype n] (Q : Matrix n n ℝ) :
    quadNorm Q 0 = 0 := by
  simp [quadNorm]

/-- The quadratic form of a positive semidefinite matrix is nonnegative. -/
theorem quadNormSq_nonneg {n : Type*} [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (x : n → ℝ) : 0 ≤ quadNormSq Q x := by
  simpa [quadNormSq] using hQ.dotProduct_mulVec_nonneg x

/-- The quadratic norm is always nonnegative. -/
theorem quadNorm_nonneg {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (x : n → ℝ) :
    0 ≤ quadNorm Q x :=
  Real.sqrt_nonneg _

/-- Squaring `quadNorm Q x` recovers `quadNormSq Q x` when `Q` is positive semidefinite. -/
theorem quadNorm_sq {n : Type*} [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (x : n → ℝ) : (quadNorm Q x) ^ 2 = quadNormSq Q x :=
  Real.sq_sqrt (quadNormSq_nonneg hQ x)

/-- For a positive definite matrix `Q`, `quadNormSq Q x = 0` holds if and only if `x = 0`. -/
theorem quadNormSq_eq_zero_iff {n : Type*} [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    (x : n → ℝ) : quadNormSq Q x = 0 ↔ x = 0 := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  simpa [quadNormSq] using hQ.posSemidef.dotProduct_mulVec_zero_iff.trans
    (hQ.mulVec_injective.eq_iff' (Matrix.mulVec_zero Q))

/-- For a positive definite matrix `Q`, `quadNorm Q x = 0` holds if and only if `x = 0`. -/
theorem quadNorm_eq_zero_iff {n : Type*} [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    (x : n → ℝ) : quadNorm Q x = 0 ↔ x = 0 := by
  rw [quadNorm, Real.sqrt_eq_zero (quadNormSq_nonneg hQ.posSemidef x), quadNormSq_eq_zero_iff hQ]

/-- Quadratic scaling of `quadNormSq`. -/
theorem quadNormSq_smul {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (c : ℝ) (x : n → ℝ) :
    quadNormSq Q (c • x) = c ^ 2 * quadNormSq Q x := by
  simp only [quadNormSq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- Absolute-value homogeneity of `quadNorm`. -/
theorem quadNorm_smul {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (c : ℝ) (x : n → ℝ) :
    quadNorm Q (c • x) = |c| * quadNorm Q x := by
  rw [quadNorm, quadNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, quadNorm]

/-- Negation invariance of `quadNorm`. -/
theorem quadNorm_neg {n : Type*} [Fintype n] (Q : Matrix n n ℝ) (x : n → ℝ) :
    quadNorm Q (-x) = quadNorm Q x := by
  have h : -x = (-1 : ℝ) • x := by simp
  rw [h, quadNorm_smul, abs_neg, abs_one, one_mul]

private theorem quadNormSq_add_smul {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.IsHermitian) (x y : n → ℝ) (t : ℝ) :
    quadNormSq Q (x + t • y) =
      quadNormSq Q x + 2 * (x ⬝ᵥ Q *ᵥ y) * t + quadNormSq Q y * t ^ 2 := by
  have hyx : y ⬝ᵥ Q *ᵥ x = x ⬝ᵥ Q *ᵥ y := by
    simpa using hQ.star_dotProduct_mulVec_comm y x
  simp only [quadNormSq, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, hyx]
  ring

private theorem dotProduct_mulVec_sq_le {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (x y : n → ℝ) :
    (x ⬝ᵥ Q *ᵥ y) ^ 2 ≤ quadNormSq Q x * quadNormSq Q y := by
  set a := quadNormSq Q x
  set b := x ⬝ᵥ Q *ᵥ y
  set c := quadNormSq Q y
  have hc : 0 ≤ c := quadNormSq_nonneg hQ y
  have hpoly : ∀ t : ℝ, 0 ≤ a + 2 * b * t + c * t ^ 2 := fun t ↦ by
    rw [← quadNormSq_add_smul hQ.isHermitian x y t]
    exact quadNormSq_nonneg hQ (x + t • y)
  rcases eq_or_lt_of_le hc with (hc0 : 0 = c) | (hcpos : 0 < c)
  · have hb : b = 0 := by
      by_contra hb0
      have h1 := hpoly (-(a + 1) / (2 * b))
      have h2 : 2 * b * (-(a + 1) / (2 * b)) = -(a + 1) := by field_simp [hb0]
      rw [← hc0] at h1
      linarith
    simp [hb, ← hc0]
  · have h1 := hpoly (-b / c)
    have h2 : a + 2 * b * (-b / c) + c * (-b / c) ^ 2 = (a * c - b ^ 2) / c := by
      field_simp [hcpos.ne']
      ring
    rw [h2] at h1
    have h4 : 0 ≤ a * c - b ^ 2 :=
      ((div_nonneg_iff.mp h1).resolve_right (fun h ↦ by linarith [h.2])).1
    linarith

private theorem dotProduct_mulVec_le_quadNorm {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) (x y : n → ℝ) :
    x ⬝ᵥ Q *ᵥ y ≤ quadNorm Q x * quadNorm Q y := by
  calc
    x ⬝ᵥ Q *ᵥ y ≤ |x ⬝ᵥ Q *ᵥ y| := le_abs_self _
    _ = Real.sqrt ((x ⬝ᵥ Q *ᵥ y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (quadNormSq Q x * quadNormSq Q y) :=
      Real.sqrt_le_sqrt (dotProduct_mulVec_sq_le hQ x y)
    _ = quadNorm Q x * quadNorm Q y := Real.sqrt_mul (quadNormSq_nonneg hQ x) _

/-- Triangle inequality for the quadratic norm induced by a positive semidefinite matrix. -/
theorem quadNorm_add_le {n : Type*} [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (x y : n → ℝ) : quadNorm Q (x + y) ≤ quadNorm Q x + quadNorm Q y := by
  have hsq : (quadNorm Q (x + y)) ^ 2 ≤ (quadNorm Q x + quadNorm Q y) ^ 2 := by
    rw [quadNorm_sq hQ]
    have h1 : quadNormSq Q (x + y) =
        quadNormSq Q x + 2 * (x ⬝ᵥ Q *ᵥ y) + quadNormSq Q y := by
      simpa using quadNormSq_add_smul hQ.isHermitian x y 1
    rw [h1, ← quadNorm_sq hQ x, ← quadNorm_sq hQ y]
    nlinarith [dotProduct_mulVec_le_quadNorm hQ x y]
  nlinarith [quadNorm_nonneg Q (x + y), quadNorm_nonneg Q x, quadNorm_nonneg Q y]

/-- Subtraction triangle inequality for the quadratic norm. -/
theorem quadNorm_sub_le {n : Type*} [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (x y : n → ℝ) : quadNorm Q (x - y) ≤ quadNorm Q x + quadNorm Q y := by
  rw [sub_eq_add_neg]
  exact (quadNorm_add_le hQ x (-y)).trans (by rw [quadNorm_neg])

/-- Convexity of `quadNormSq Q` on `ℝ` when `Q` is positive semidefinite. -/
theorem quadNormSq_convex {n : Type*} [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    ConvexOn ℝ Set.univ (quadNormSq Q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hyx : y ⬝ᵥ Q *ᵥ x = x ⬝ᵥ Q *ᵥ y := by
    simpa using hQ.isHermitian.star_dotProduct_mulVec_comm y x
  have hdiff :
      a * quadNormSq Q x + b * quadNormSq Q y - quadNormSq Q (a • x + b • y) =
        a * b * quadNormSq Q (x - y) := by
    have ha1 : a - a ^ 2 = a * b := by nlinarith
    have hb1 : b - b ^ 2 = a * b := by nlinarith
    simp only [quadNormSq, sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_neg, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      neg_dotProduct, dotProduct_neg, smul_eq_mul, hyx]
    linear_combination (x ⬝ᵥ Q *ᵥ x) * ha1 + (y ⬝ᵥ Q *ᵥ y) * hb1
  have hnonneg : 0 ≤ a * b * quadNormSq Q (x - y) :=
    mul_nonneg (mul_nonneg ha hb) (quadNormSq_nonneg hQ (x - y))
  simp only [smul_eq_mul]
  linarith

/-- Convexity of `quadNorm Q` on `ℝ` when `Q` is positive semidefinite. -/
theorem quadNorm_convex {n : Type*} [Fintype n] {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    ConvexOn ℝ Set.univ (quadNorm Q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [smul_eq_mul]
  calc
    quadNorm Q (a • x + b • y) ≤ quadNorm Q (a • x) + quadNorm Q (b • y) :=
      quadNorm_add_le hQ (a • x) (b • y)
    _ = a * quadNorm Q x + b * quadNorm Q y := by
      rw [quadNorm_smul, quadNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- Monotonicity of `quadNormSq` in the Loewner order `Q₁ ⪯ Q₂`. -/
theorem quadNormSq_mono_of_sub_posSemidef {n : Type*} [Fintype n] {Q₁ Q₂ : Matrix n n ℝ}
    (h : (Q₂ - Q₁).PosSemidef) (x : n → ℝ) : quadNormSq Q₁ x ≤ quadNormSq Q₂ x := by
  have h0 : 0 ≤ x ⬝ᵥ (Q₂ - Q₁) *ᵥ x := h.dotProduct_mulVec_nonneg x
  simp only [Matrix.sub_mulVec, dotProduct_sub] at h0
  linarith [quadNormSq_def Q₁ x, quadNormSq_def Q₂ x]

/-- Monotonicity of `quadNorm` in the Loewner order `Q₁ ⪯ Q₂`. -/
theorem quadNorm_mono_of_sub_posSemidef {n : Type*} [Fintype n] {Q₁ Q₂ : Matrix n n ℝ}
    (h : (Q₂ - Q₁).PosSemidef) (x : n → ℝ) : quadNorm Q₁ x ≤ quadNorm Q₂ x :=
  Real.sqrt_le_sqrt (quadNormSq_mono_of_sub_posSemidef h x)

/-! ### 2. Scaled Ellipsoids, Polyhedral Containment, and Inscribed Radius -/

/-- The scaled ellipsoid `ℰ(V, r²) = {e | eᵀ V e ≤ r²}`. -/
@[expose] def scaledEllipsoid {n : Type*} [Fintype n] (V : Matrix n n ℝ) (rSq : ℝ) :
    Set (n → ℝ) :=
  {e | quadNormSq V e ≤ rSq}

/-- Definitional unfolding of `scaledEllipsoid`. -/
theorem scaledEllipsoid_def {n : Type*} [Fintype n] (V : Matrix n n ℝ) (rSq : ℝ) :
    scaledEllipsoid V rSq = {e | quadNormSq V e ≤ rSq} :=
  rfl

/-- Membership characterization for `scaledEllipsoid`. -/
@[simp]
theorem mem_scaledEllipsoid_iff {n : Type*} [Fintype n] (V : Matrix n n ℝ) (rSq : ℝ)
    (e : n → ℝ) : e ∈ scaledEllipsoid V rSq ↔ quadNormSq V e ≤ rSq :=
  Iff.rfl

/-- The origin belongs to `scaledEllipsoid V rSq` whenever `0 ≤ rSq`. -/
theorem zero_mem_scaledEllipsoid {n : Type*} [Fintype n] (V : Matrix n n ℝ) {rSq : ℝ}
    (hr : 0 ≤ rSq) : (0 : n → ℝ) ∈ scaledEllipsoid V rSq := by
  simpa using hr

/-- Convexity of `scaledEllipsoid V rSq` when `V` is positive semidefinite. -/
theorem convex_scaledEllipsoid {n : Type*} [Fintype n] {V : Matrix n n ℝ} (hV : V.PosSemidef)
    (rSq : ℝ) : Convex ℝ (scaledEllipsoid V rSq) := by
  simpa [scaledEllipsoid] using (quadNormSq_convex hV).convex_le rSq

/-- Equivalence between `e ∈ scaledEllipsoid V (β ^ 2)` and `quadNorm V e ≤ β`. -/
theorem mem_scaledEllipsoid_sq_iff {n : Type*} [Fintype n] {V : Matrix n n ℝ} (hV : V.PosSemidef)
    {β : ℝ} (hβ : 0 ≤ β) (e : n → ℝ) :
    e ∈ scaledEllipsoid V (β ^ 2) ↔ quadNorm V e ≤ β := by
  rw [mem_scaledEllipsoid_iff, ← quadNorm_sq hV e]
  exact ⟨fun h ↦ by nlinarith [quadNorm_nonneg V e], fun h ↦ by nlinarith [quadNorm_nonneg V e]⟩

private theorem mulVec_inv_mulVec_self {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V.PosDef) (a : n → ℝ) :
    V *ᵥ (V⁻¹ *ᵥ a) = a := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV.det_pos.ne'.isUnit, Matrix.one_mulVec]

private theorem quadNormSq_inv_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V.PosDef) (a : n → ℝ) :
    quadNormSq V (V⁻¹ *ᵥ a) = quadNormSq V⁻¹ a := by
  rw [quadNormSq, mulVec_inv_mulVec_self hV a, dotProduct_comm]
  rfl

private theorem dotProduct_eq_quad_inner {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V.PosDef) (a e : n → ℝ) :
    a ⬝ᵥ e = (V⁻¹ *ᵥ a) ⬝ᵥ (V *ᵥ e) := by
  have hsymm : (V⁻¹ *ᵥ a) ⬝ᵥ (V *ᵥ e) = e ⬝ᵥ (V *ᵥ (V⁻¹ *ᵥ a)) := by
    simpa using hV.isHermitian.star_dotProduct_mulVec_comm (V⁻¹ *ᵥ a) e
  rw [hsymm, mulVec_inv_mulVec_self hV a, dotProduct_comm]

/-- Support-function characterization for containment of a shifted ellipsoid `z +ᵥ ℰ(V, β²)`
in a halfspace `{x | a ⬝ᵥ x ≤ b}`. -/
theorem ellipsoid_shift_subset_halfspace_iff {n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V.PosDef) {β : ℝ} (hβ : 0 ≤ β)
    (z a : n → ℝ) (b : ℝ) :
    (∀ e ∈ scaledEllipsoid V (β ^ 2), a ⬝ᵥ (z + e) ≤ b) ↔
      a ⬝ᵥ z + β * quadNorm V⁻¹ a ≤ b := by
  constructor
  · intro h
    rcases eq_or_ne a 0 with rfl | ha
    · simpa using h 0 (zero_mem_scaledEllipsoid V (sq_nonneg β))
    · set r := quadNorm V⁻¹ a
      have hr : 0 < r := by
        rw [show r = Real.sqrt (quadNormSq V⁻¹ a) from rfl, Real.sqrt_pos]
        simpa [quadNormSq] using hV.inv.dotProduct_mulVec_pos ha
      set e := (β / r) • (V⁻¹ *ᵥ a)
      have he_mem : e ∈ scaledEllipsoid V (β ^ 2) := by
        rw [mem_scaledEllipsoid_iff, quadNormSq_smul, quadNormSq_inv_mulVec hV,
          ← quadNorm_sq hV.inv.posSemidef a]
        have hcalc : (β / r) ^ 2 * r ^ 2 = β ^ 2 := by field_simp [hr.ne']
        exact hcalc.le
      have he_val : a ⬝ᵥ (z + e) = a ⬝ᵥ z + β * r := by
        have hae : a ⬝ᵥ e = (β / r) * r ^ 2 := by
          simp only [e, dotProduct_smul, smul_eq_mul, ← quadNormSq_def V⁻¹ a,
            ← quadNorm_sq hV.inv.posSemidef a, r]
        rw [dotProduct_add, hae]
        have hcalc : (β / r) * r ^ 2 = β * r := by field_simp [hr.ne']
        rw [hcalc]
      linarith [h e he_mem]
  · intro hb e he
    have he_norm : quadNorm V e ≤ β := (mem_scaledEllipsoid_sq_iff hV.posSemidef hβ e).mp he
    have hcs : a ⬝ᵥ e ≤ quadNorm V⁻¹ a * quadNorm V e := by
      rw [dotProduct_eq_quad_inner hV a e]
      have h1 := dotProduct_mulVec_le_quadNorm hV.posSemidef (V⁻¹ *ᵥ a) e
      have h2 : quadNorm V (V⁻¹ *ᵥ a) = quadNorm V⁻¹ a := by
        rw [quadNorm_def, quadNorm_def, quadNormSq_inv_mulVec hV]
      rwa [h2] at h1
    rw [dotProduct_add]
    nlinarith [quadNorm_nonneg V⁻¹ a]

/-- Support-function characterization for containment of a shifted ellipsoid `z +ᵥ ℰ(V, β²)`
in a polyhedron `{x | ∀ i, (H *ᵥ x) i ≤ h i}`. -/
theorem ellipsoid_shift_subset_polyhedron_iff {m n : Type*} [Fintype n] [DecidableEq n]
    {V : Matrix n n ℝ} (hV : V.PosDef) {β : ℝ} (hβ : 0 ≤ β)
    (z : n → ℝ) (H : Matrix m n ℝ) (h : m → ℝ) :
    z +ᵥ scaledEllipsoid V (β ^ 2) ⊆ {x | ∀ i, (H *ᵥ x) i ≤ h i} ↔
      ∀ i, (H *ᵥ z) i + β * quadNorm V⁻¹ (H i) ≤ h i := by
  simp only [Set.subset_def, Set.mem_vadd_set, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Set.mem_ofPred_eq, vadd_eq_add]
  have hcomm :
      (∀ e ∈ scaledEllipsoid V (β ^ 2), ∀ i : m, (H *ᵥ (z + e)) i ≤ h i) ↔
        ∀ i : m, ∀ e ∈ scaledEllipsoid V (β ^ 2), (H *ᵥ (z + e)) i ≤ h i :=
    ⟨fun H' i e he ↦ H' e he i, fun H' e he i ↦ H' i e he⟩
  rw [hcomm]
  exact forall_congr' fun i ↦ ellipsoid_shift_subset_halfspace_iff hV hβ z (H i) (h i)

/-- Inscribed radius `ρ̂ = min_i (h_i / ‖H_iᵀ‖_{V⁻¹})` of the largest `V`-ellipsoid contained
in the polyhedron `{x | H x ≤ h}`. -/
@[expose] noncomputable def inscribedRadius {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n] (V : Matrix n n ℝ) (H : Matrix m n ℝ) (h : m → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ h i / quadNorm V⁻¹ (H i)

/-- Definitional unfolding of `inscribedRadius`. -/
theorem inscribedRadius_def {m n : Type*} [Fintype m] [Nonempty m] [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (H : Matrix m n ℝ) (h : m → ℝ) :
    inscribedRadius V H h =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ h i / quadNorm V⁻¹ (H i) :=
  rfl

/-- Componentwise upper bound `inscribedRadius V H h ≤ h i / quadNorm V⁻¹ (H i)`. -/
theorem inscribedRadius_le_div {m n : Type*} [Fintype m] [Nonempty m] [Fintype n] [DecidableEq n]
    (V : Matrix n n ℝ) (H : Matrix m n ℝ) (h : m → ℝ) (i : m) :
    inscribedRadius V H h ≤ h i / quadNorm V⁻¹ (H i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Any vector `x` with `quadNorm V x ≤ inscribedRadius V H h` satisfies `H *ᵥ x ≤ h`. -/
theorem polyhedron_of_quadNorm_le_inscribedRadius {m n : Type*} [Fintype m] [Nonempty m]
    [Fintype n] [DecidableEq n] {V : Matrix n n ℝ} (hV : V.PosDef)
    {H : Matrix m n ℝ} {h : m → ℝ} (hH : ∀ i, 0 < quadNorm V⁻¹ (H i))
    {x : n → ℝ} (hx : quadNorm V x ≤ inscribedRadius V H h) :
    ∀ i, (H *ᵥ x) i ≤ h i := by
  intro i
  have hle : quadNorm V x ≤ h i / quadNorm V⁻¹ (H i) :=
    hx.trans (inscribedRadius_le_div V H h i)
  have hmul : quadNorm V⁻¹ (H i) * quadNorm V x ≤ h i := by
    have hmul' := mul_le_mul_of_nonneg_left hle (hH i).le
    rwa [mul_div_cancel₀ _ (hH i).ne'] at hmul'
  have hcs : (H *ᵥ x) i ≤ quadNorm V⁻¹ (H i) * quadNorm V x := by
    change H i ⬝ᵥ x ≤ _
    rw [dotProduct_eq_quad_inner hV (H i) x]
    have h1 := dotProduct_mulVec_le_quadNorm hV.posSemidef (V⁻¹ *ᵥ H i) x
    have h2 : quadNorm V (V⁻¹ *ᵥ H i) = quadNorm V⁻¹ (H i) := by
      rw [quadNorm_def, quadNorm_def, quadNormSq_inv_mulVec hV]
    rwa [h2] at h1
  exact hcs.trans hmul

/-! ### 3. Induced Quadratic Operator Norm Squared -/

/-- Squared induced quadratic operator norm
`‖M V⁻¹ᐟ²‖_W² = sup_{y ≠ 0} (yᵀ Mᵀ W M y) / (yᵀ V y)`. -/
@[expose] noncomputable def quadOpNormSq {n p : Type*} [Fintype n] [Fintype p]
    (V : Matrix n n ℝ) (W : Matrix p p ℝ) (M : Matrix p n ℝ) : ℝ :=
  sSup {c : ℝ | ∃ y : n → ℝ, y ≠ 0 ∧ c = quadNormSq W (M *ᵥ y) / quadNormSq V y}

/-- Squared induced norm `‖V⁻¹ᐟ²‖_Q² = quadOpNormSq V Q 1`. -/
@[expose] noncomputable def invQuadNormSq {n : Type*} [Fintype n] [DecidableEq n]
    (V Q : Matrix n n ℝ) : ℝ :=
  quadOpNormSq V Q 1

/-- Definitional unfolding of `quadOpNormSq`. -/
theorem quadOpNormSq_def {n p : Type*} [Fintype n] [Fintype p]
    (V : Matrix n n ℝ) (W : Matrix p p ℝ) (M : Matrix p n ℝ) :
    quadOpNormSq V W M =
      sSup {c : ℝ | ∃ y : n → ℝ, y ≠ 0 ∧ c = quadNormSq W (M *ᵥ y) / quadNormSq V y} :=
  rfl

/-- Definitional unfolding of `invQuadNormSq`. -/
theorem invQuadNormSq_def {n : Type*} [Fintype n] [DecidableEq n]
    (V Q : Matrix n n ℝ) :
    invQuadNormSq V Q = quadOpNormSq V Q 1 :=
  rfl

private theorem quadNormSq_le_sum_abs_mul_norm_sq {k : Type*} [Fintype k]
    (A : Matrix k k ℝ) (z : k → ℝ) :
    quadNormSq A z ≤ (∑ i, ∑ j, |A i j|) * ‖z‖ ^ 2 := by
  simp only [quadNormSq, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hzi : |z i| ≤ ‖z‖ := norm_le_pi_norm z i
  have hzj : |z j| ≤ ‖z‖ := norm_le_pi_norm z j
  have habs : |z i * (A i j * z j)| ≤ |A i j| * ‖z‖ ^ 2 := by
    rw [abs_mul, abs_mul]
    have h1 : |z i| * (|A i j| * |z j|) = |A i j| * (|z i| * |z j|) := by ring
    rw [h1]
    gcongr
    nlinarith [norm_nonneg z, abs_nonneg (z i), abs_nonneg (z j)]
  simpa [mul_assoc] using (le_abs_self _).trans habs

private theorem norm_mulVec_le_sum_abs_mul_norm {n p : Type*} [Fintype n] [Fintype p]
    (M : Matrix p n ℝ) (y : n → ℝ) :
    ‖M *ᵥ y‖ ≤ (∑ i, ∑ j, |M i j|) * ‖y‖ := by
  have hCM : 0 ≤ ∑ i, ∑ j, |M i j| :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hCM (norm_nonneg y))]
  intro i
  have h1 : |(M *ᵥ y) i| ≤ ∑ j, |M i j| * |y j| := by
    simpa [Matrix.mulVec, dotProduct, abs_mul] using
      Finset.abs_sum_le_sum_abs (fun j ↦ M i j * y j) Finset.univ
  have h2 : ∑ j, |M i j| * |y j| ≤ (∑ j, |M i j|) * ‖y‖ := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm y j) (abs_nonneg _)
  have h3 : (∑ j, |M i j|) * ‖y‖ ≤ (∑ i', ∑ j, |M i' j|) * ‖y‖ :=
    mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i' ↦ ∑ j, |M i' j|)
        (fun i' _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))
      (norm_nonneg y)
  exact h1.trans (h2.trans h3)

private theorem continuous_quadNormSq {n : Type*} [Fintype n] (V : Matrix n n ℝ) :
    Continuous (quadNormSq V) := by
  have h : quadNormSq V = fun x : n → ℝ ↦ ∑ i, x i * ∑ j, V i j * x j := by
    ext x
    simp [quadNormSq, dotProduct, Matrix.mulVec]
  rw [h]
  fun_prop

private theorem rayleighSet_empty_of_isEmpty {n p : Type*} [Fintype n] [Fintype p]
    [IsEmpty n] (V : Matrix n n ℝ) (W : Matrix p p ℝ) (M : Matrix p n ℝ) :
    {c : ℝ | ∃ y : n → ℝ, y ≠ 0 ∧ c = quadNormSq W (M *ᵥ y) / quadNormSq V y} = ∅ := by
  ext c
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  exact fun y hy ↦ (hy (Subsingleton.elim y 0)).elim

/-- Boundedness above of the Rayleigh quotient set defining `quadOpNormSq V W M`
when `V` is positive definite and `W` is positive semidefinite. -/
theorem quadOpNormSq_bddAbove {n p : Type*} [Fintype n] [Fintype p]
    {V : Matrix n n ℝ} (hV : V.PosDef) {W : Matrix p p ℝ} (_hW : W.PosSemidef)
    (M : Matrix p n ℝ) :
    BddAbove {c : ℝ | ∃ y : n → ℝ, y ≠ 0 ∧ c = quadNormSq W (M *ᵥ y) / quadNormSq V y} := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · rw [rayleighSet_empty_of_isEmpty]
    exact bddAbove_empty
  · have hsne : (Metric.sphere (0 : n → ℝ) 1).Nonempty := by
      refine ⟨fun _ ↦ (1 : ℝ), ?_⟩
      rw [mem_sphere_zero_iff_norm]
      obtain ⟨i₀⟩ := hne
      exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp)
        (by simpa using norm_le_pi_norm (fun _ : n ↦ (1 : ℝ)) i₀)
    obtain ⟨u₀, hu₀, hmin⟩ :=
      (isCompact_sphere (0 : n → ℝ) 1).exists_isMinOn hsne (continuous_quadNormSq V).continuousOn
    have hm_pos : 0 < quadNormSq V u₀ := by
      have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀
      simpa [quadNormSq] using hV.dotProduct_mulVec_pos hu₀_ne
    set CW : ℝ := ∑ i, ∑ j, |W i j|
    set CM : ℝ := ∑ i, ∑ j, |M i j|
    have hCW : 0 ≤ CW := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    have hCM : 0 ≤ CM := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
    refine ⟨CW * CM ^ 2 / quadNormSq V u₀, ?_⟩
    rintro c ⟨y, hy, rfl⟩
    have hr_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    set u : n → ℝ := ‖y‖⁻¹ • y
    have hu_sphere : u ∈ Metric.sphere (0 : n → ℝ) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hr_pos.ne']
    have hV_lower : ‖y‖ ^ 2 * quadNormSq V u₀ ≤ quadNormSq V y := by
      have hy_eq : y = ‖y‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hr_pos.ne']
      calc
        ‖y‖ ^ 2 * quadNormSq V u₀ ≤ ‖y‖ ^ 2 * quadNormSq V u := by
          gcongr
          exact hmin hu_sphere
        _ = quadNormSq V y := by conv_rhs => rw [hy_eq, quadNormSq_smul]
    have hW_upper : quadNormSq W (M *ᵥ y) ≤ CW * CM ^ 2 * ‖y‖ ^ 2 := by
      have h2 := norm_mulVec_le_sum_abs_mul_norm M y
      have hsq : ‖M *ᵥ y‖ ^ 2 ≤ (CM * ‖y‖) ^ 2 := by nlinarith [norm_nonneg (M *ᵥ y)]
      calc
        quadNormSq W (M *ᵥ y) ≤ CW * ‖M *ᵥ y‖ ^ 2 := quadNormSq_le_sum_abs_mul_norm_sq W _
        _ ≤ CW * (CM * ‖y‖) ^ 2 := mul_le_mul_of_nonneg_left hsq hCW
        _ = CW * CM ^ 2 * ‖y‖ ^ 2 := by ring
    have hVy_pos : 0 < quadNormSq V y := by
      simpa [quadNormSq] using hV.dotProduct_mulVec_pos hy
    calc
      quadNormSq W (M *ᵥ y) / quadNormSq V y
          ≤ (CW * CM ^ 2 * ‖y‖ ^ 2) / quadNormSq V y :=
        div_le_div_of_nonneg_right hW_upper hVy_pos.le
      _ ≤ (CW * CM ^ 2 * ‖y‖ ^ 2) / (‖y‖ ^ 2 * quadNormSq V u₀) :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hCW (sq_nonneg CM)) (sq_nonneg ‖y‖))
          (mul_pos (sq_pos_of_pos hr_pos) hm_pos) hV_lower
      _ = CW * CM ^ 2 / quadNormSq V u₀ := by field_simp [hr_pos.ne', hm_pos.ne']

/-- Quadratic operator norm bound `‖M y‖_W² ≤ ‖M V⁻¹ᐟ²‖_W² · ‖y‖_V²` for all `y`. -/
theorem quadNormSq_mulVec_le_quadOpNormSq {n p : Type*} [Fintype n] [Fintype p]
    {V : Matrix n n ℝ} (hV : V.PosDef) {W : Matrix p p ℝ} (hW : W.PosSemidef)
    (M : Matrix p n ℝ) (y : n → ℝ) :
    quadNormSq W (M *ᵥ y) ≤ quadOpNormSq V W M * quadNormSq V y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  · have hVy : 0 < quadNormSq V y := by
      simpa [quadNormSq] using hV.dotProduct_mulVec_pos hy
    exact (div_le_iff₀ hVy).mp
      (le_csSup (quadOpNormSq_bddAbove hV hW M) ⟨y, hy, rfl⟩)

/-- Upper bound criterion for `quadOpNormSq V W M`. -/
theorem quadOpNormSq_le_of_forall {n p : Type*} [Fintype n] [Fintype p]
    {V : Matrix n n ℝ} (hV : V.PosDef) (W : Matrix p p ℝ) (M : Matrix p n ℝ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ y : n → ℝ, quadNormSq W (M *ᵥ y) ≤ c * quadNormSq V y) :
    quadOpNormSq V W M ≤ c := by
  rw [quadOpNormSq]
  refine Real.sSup_le ?_ hc
  rintro r ⟨y, hy, rfl⟩
  have hVy : 0 < quadNormSq V y := by
    simpa [quadNormSq] using hV.dotProduct_mulVec_pos hy
  exact (div_le_iff₀ hVy).mpr (h y)

/-- Nonnegativity of `quadOpNormSq V W M` for `V.PosDef` and `W.PosSemidef`. -/
theorem quadOpNormSq_nonneg {n p : Type*} [Fintype n] [Fintype p]
    {V : Matrix n n ℝ} (hV : V.PosDef) {W : Matrix p p ℝ} (hW : W.PosSemidef)
    (M : Matrix p n ℝ) :
    0 ≤ quadOpNormSq V W M := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · rw [quadOpNormSq, rayleighSet_empty_of_isEmpty, Real.sSup_empty]
  · set y₀ : n → ℝ := fun _ ↦ 1
    have hy₀ : y₀ ≠ 0 := fun h ↦ by
      obtain ⟨i⟩ := hne
      simpa [y₀] using congr_fun h i
    have hVy₀ : 0 < quadNormSq V y₀ := by
      simpa [quadNormSq] using hV.dotProduct_mulVec_pos hy₀
    exact (div_nonneg (quadNormSq_nonneg hW (M *ᵥ y₀)) hVy₀.le).trans
      (le_csSup (quadOpNormSq_bddAbove hV hW M) ⟨y₀, hy₀, rfl⟩)

/-- If `Q ⪯ V`, then `‖V⁻¹ᐟ²‖_Q² ≤ 1`. -/
theorem invQuadNormSq_le_one_of_sub_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {V Q : Matrix n n ℝ} (hV : V.PosDef) (hVQ : (V - Q).PosSemidef) :
    invQuadNormSq V Q ≤ 1 := by
  refine quadOpNormSq_le_of_forall hV Q 1 zero_le_one fun y ↦ ?_
  simpa using quadNormSq_mono_of_sub_posSemidef hVQ y

/-! ### 4. Block 2 × 2 Schur Complement Criterion for Positive Semidefiniteness -/

/-- A symmetric `2 × 2` block matrix `[A, B; Bᵀ, D]` with positive definite bottom-right block `D`
is positive semidefinite if and only if its Schur complement `A - B D⁻¹ Bᵀ` is positive
semidefinite. -/
theorem posSemidef_fromBlocks_iff_schur₂₂ {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) {D : Matrix n n ℝ}
    (hD : D.PosDef) (hsymm : (Matrix.fromBlocks A B Bᵀ D).IsSymm) :
    (Matrix.fromBlocks A B Bᵀ D).PosSemidef ↔ (A - B * D⁻¹ * Bᵀ).PosSemidef := by
  have := Fintype.ofFinite m
  have : Invertible D := hD.isUnit.invertible
  have hM_herm : (Matrix.fromBlocks A B Bᵀ D).IsHermitian := hsymm
  have hS_herm : (A - B * D⁻¹ * Bᵀ).IsHermitian := by
    simpa using (Matrix.IsHermitian.fromBlocks₂₂ A B hD.isHermitian).mp hM_herm
  constructor
  · intro hM
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hS_herm fun x ↦ ?_
    set y : n → ℝ := -((D⁻¹ * Bᵀ) *ᵥ x)
    have hquad := Matrix.schur_complement_eq₂₂ A B x y hD.isHermitian
    have h0 : 0 ≤ Sum.elim x y ⬝ᵥ (Matrix.fromBlocks A B Bᵀ D) *ᵥ Sum.elim x y := by
      simpa using hM.dotProduct_mulVec_nonneg (Sum.elim x y)
    have hy0 : (D⁻¹ * Bᵀ) *ᵥ x + y = 0 := add_neg_cancel _
    have hquad' :
        Sum.elim x y ⬝ᵥ (Matrix.fromBlocks A B Bᵀ D) *ᵥ Sum.elim x y =
          x ⬝ᵥ (A - B * D⁻¹ * Bᵀ) *ᵥ x := by
      simpa [hy0, Matrix.dotProduct_mulVec] using hquad
    simpa using (hquad' ▸ h0)
  · intro hS
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun z ↦ ?_
    set x : m → ℝ := z ∘ Sum.inl
    set y : n → ℝ := z ∘ Sum.inr
    have hquad := Matrix.schur_complement_eq₂₂ A B x y hD.isHermitian
    have h1 : 0 ≤ ((D⁻¹ * Bᵀ) *ᵥ x + y) ⬝ᵥ D *ᵥ ((D⁻¹ * Bᵀ) *ᵥ x + y) := by
      simpa using hD.posSemidef.dotProduct_mulVec_nonneg ((D⁻¹ * Bᵀ) *ᵥ x + y)
    have h2 : 0 ≤ x ⬝ᵥ (A - B * D⁻¹ * Bᵀ) *ᵥ x := by
      simpa using hS.dotProduct_mulVec_nonneg x
    have hquad' :
        Sum.elim x y ⬝ᵥ (Matrix.fromBlocks A B Bᵀ D) *ᵥ Sum.elim x y =
          ((D⁻¹ * Bᵀ) *ᵥ x + y) ⬝ᵥ D *ᵥ ((D⁻¹ * Bᵀ) *ᵥ x + y) +
            x ⬝ᵥ (A - B * D⁻¹ * Bᵀ) *ᵥ x := by
      simpa [Matrix.dotProduct_mulVec] using hquad
    rw [← Sum.elim_comp_inl_inr z]
    have hsum : 0 ≤ Sum.elim x y ⬝ᵥ (Matrix.fromBlocks A B Bᵀ D) *ᵥ Sum.elim x y := by
      linarith
    exact hsum

/-! ### 5. Scalar Inequalities for Terminal-Cost Analysis -/

/-- Weighted Cauchy–Schwarz bound `(√λ a + b)² ≤ √λ a² + b² / (1 - √λ)` for `0 < λ < 1`. -/
theorem sq_add_le_weighted_sq {lam a b : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1) :
    (Real.sqrt lam * a + b) ^ 2 ≤ Real.sqrt lam * a ^ 2 + b ^ 2 / (1 - Real.sqrt lam) := by
  set s := Real.sqrt lam
  have hs₀ : 0 < s := Real.sqrt_pos.mpr hlam₀
  have hs₁ : s < 1 := by nlinarith [Real.sq_sqrt hlam₀.le]
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hdiff :
      s * a ^ 2 + b ^ 2 / (1 - s) - (s * a + b) ^ 2 =
        (s * ((1 - s) * a - b) ^ 2) / (1 - s) := by
    field_simp [h1s.ne']
    ring
  have hnonneg : 0 ≤ (s * ((1 - s) * a - b) ^ 2) / (1 - s) :=
    div_nonneg (mul_nonneg hs₀.le (sq_nonneg _)) h1s.le
  linarith

/-- Subadditivity of the Euclidean norm on `ℝ²`: `√(a² + b²) ≤ a + b` for `a, b ≥ 0`. -/
theorem sqrt_sq_add_sq_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b :=
  Real.sqrt_le_left (add_nonneg ha hb) |>.mpr (by nlinarith)

end Papers.arxiv_2501_14670

end
