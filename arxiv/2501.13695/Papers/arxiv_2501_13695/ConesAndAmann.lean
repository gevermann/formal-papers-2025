module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "Old and New on
   Strongly Subadditive/Superadditive Functions", arXiv:2501.13695,
   https://arxiv.org/abs/2501.13695. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strongly Subadditive Functions on Convex Cones and Amann's Monotonicity Criterion

Formalization of the cone definitions, difference operators, independence examples in Section 1,
and Appendix Lemma 2 and Remark 6 of
Constantin P. Niculescu, *Old and New on Strongly Subadditive/Superadditive Functions*
(`arXiv:2501.13695`).

## Main declarations

- `IsSubadditiveOn`, `IsStronglySubadditiveOn`, `IsSuperadditiveOn`, `IsStronglySuperadditiveOn`:
  subadditivity, strong subadditivity, superadditivity, and strong superadditivity of real-valued
  functions on a `ConvexCone ℝ E`.
- `diffOp`, `secondDiffOp`: first- and second-order forward difference operators on cones, with
  commutativity, linearity, and second-difference characterizations.
- `nonnegConeReal`, `posConeReal`, `inv_isSubadditiveOn_posConeReal_and_not_strongly`,
  `const_neg_one_secondDiffOp_zero_and_not_isSubadditiveOn`: standard real half-lines and
  independence examples from Section 1.
- `diffOpVec`, `secondDiffOpVec`, `IsSubadditiveOnCone`, `IsStronglySubadditiveOnCone`,
  `IsSuperadditiveOnCone`, `IsStronglySuperadditiveOnCone`: vector-valued cone subadditivity,
  superadditivity, and forward difference operators between ordered vector spaces.
- `IsMonotoneConeNorm`, `amann_monotoneOn_iff_gateaux_nonneg`,
  `amann_monotoneOn_iff_fderiv_nonneg`, `amann_monotoneOn_of_intrinsicInterior`,
  `amann_monotoneOn_iff_intrinsicInterior`, `amann_monotoneOn_iff_fderivWithin_intrinsicInterior`:
  ordered Banach space norm monotonicity `(OBS2)` and Amann's derivative monotonicity criteria on
  convex sets and their intrinsic interiors.
-/

@[expose] public section

namespace Papers.arxiv_2501_13695

open Filter Set Topology

/-! ### 1. Subadditivity, Strong Subadditivity, and Difference Operators on Convex Cones -/

section ConeDefinitions

variable {E : Type*} [AddCommGroup E]

/-- First-order forward difference operator `(Δ_x Φ)(z) = Φ(x + z) - Φ(z)`. -/
def diffOp (x : E) (Φ : E → ℝ) (z : E) : ℝ :=
  Φ (x + z) - Φ z

/-- Second-order forward difference operator `(Δ_x Δ_y Φ)(z)`. -/
def secondDiffOp (x y : E) (Φ : E → ℝ) (z : E) : ℝ :=
  diffOp x (diffOp y Φ) z

/-- Definitional expansion of `diffOp`. -/
theorem diffOp_def (x : E) (Φ : E → ℝ) (z : E) :
    diffOp x Φ z = Φ (x + z) - Φ z := rfl

/-- Expanded four-term formula for the second-order difference operator `secondDiffOp`. -/
theorem secondDiffOp_eq (x y : E) (Φ : E → ℝ) (z : E) :
    secondDiffOp x y Φ z = Φ (x + y + z) - Φ (x + z) - Φ (y + z) + Φ z := by
  simp only [secondDiffOp, diffOp, add_assoc, add_left_comm x y z]
  ring

/-- Commutativity of second-order difference operators: `Δ_x Δ_y Φ = Δ_y Δ_x Φ`. -/
theorem secondDiffOp_comm (x y : E) (Φ : E → ℝ) (z : E) :
    secondDiffOp x y Φ z = secondDiffOp y x Φ z := by
  rw [secondDiffOp_eq, secondDiffOp_eq, add_comm x y]
  ring

/-- Linearity of `diffOp` under addition of functions. -/
@[simp]
theorem diffOp_add (x : E) (Φ Ψ : E → ℝ) (z : E) :
    diffOp x (Φ + Ψ) z = diffOp x Φ z + diffOp x Ψ z := by
  simp only [diffOp, Pi.add_apply]
  ring

/-- Linearity of `diffOp` under scalar multiplication of functions. -/
@[simp]
theorem diffOp_smul (x : E) (c : ℝ) (Φ : E → ℝ) (z : E) :
    diffOp x (c • Φ) z = c * diffOp x Φ z := by
  simp only [diffOp, Pi.smul_apply, smul_eq_mul]
  ring

/-- Linearity of `secondDiffOp` under addition of functions. -/
@[simp]
theorem secondDiffOp_add (x y : E) (Φ Ψ : E → ℝ) (z : E) :
    secondDiffOp x y (Φ + Ψ) z = secondDiffOp x y Φ z + secondDiffOp x y Ψ z := by
  rw [secondDiffOp_eq, secondDiffOp_eq, secondDiffOp_eq]
  simp only [Pi.add_apply]
  ring

/-- Linearity of `secondDiffOp` under scalar multiplication of functions. -/
@[simp]
theorem secondDiffOp_smul (x y : E) (c : ℝ) (Φ : E → ℝ) (z : E) :
    secondDiffOp x y (c • Φ) z = c * secondDiffOp x y Φ z := by
  rw [secondDiffOp_eq, secondDiffOp_eq]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

variable [Module ℝ E]

/-- A real-valued function `Φ` is **subadditive** on a convex cone `C` if
`Φ (x + y) ≤ Φ x + Φ y` for all `x, y ∈ C`. -/
def IsSubadditiveOn (C : ConvexCone ℝ E) (Φ : E → ℝ) : Prop :=
  ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → Φ (x + y) ≤ Φ x + Φ y

/-- A real-valued function `Φ` is **strongly subadditive** on a convex cone `C` if it is
subadditive on `C` and satisfies `Φ (x + y + z) + Φ z ≤ Φ (x + z) + Φ (y + z)` for all
`x, y, z ∈ C`. -/
def IsStronglySubadditiveOn (C : ConvexCone ℝ E) (Φ : E → ℝ) : Prop :=
  IsSubadditiveOn C Φ ∧
    ∀ ⦃x y z : E⦄, x ∈ C → y ∈ C → z ∈ C → Φ (x + y + z) + Φ z ≤ Φ (x + z) + Φ (y + z)

/-- A real-valued function `Φ` is **superadditive** on a convex cone `C` if
`Φ x + Φ y ≤ Φ (x + y)` for all `x, y ∈ C`. -/
def IsSuperadditiveOn (C : ConvexCone ℝ E) (Φ : E → ℝ) : Prop :=
  ∀ ⦃x y : E⦄, x ∈ C → y ∈ C → Φ x + Φ y ≤ Φ (x + y)

/-- A real-valued function `Φ` is **strongly superadditive** on a convex cone `C` if it is
superadditive on `C` and satisfies `Φ (x + z) + Φ (y + z) ≤ Φ (x + y + z) + Φ z` for all
`x, y, z ∈ C`. -/
def IsStronglySuperadditiveOn (C : ConvexCone ℝ E) (Φ : E → ℝ) : Prop :=
  IsSuperadditiveOn C Φ ∧
    ∀ ⦃x y z : E⦄, x ∈ C → y ∈ C → z ∈ C → Φ (x + z) + Φ (y + z) ≤ Φ (x + y + z) + Φ z

/-- Second-order differences of any `ℝ`-linear functional vanish identically. -/
@[simp]
theorem secondDiffOp_linearMap (L : E →ₗ[ℝ] ℝ) (x y z : E) :
    secondDiffOp x y L z = 0 := by
  rw [secondDiffOp_eq, map_add, map_add, map_add, map_add]
  ring

/-- `Φ` is superadditive on `C` if and only if `-Φ` is subadditive on `C`. -/
theorem isSuperadditiveOn_iff_neg (C : ConvexCone ℝ E) (Φ : E → ℝ) :
    IsSuperadditiveOn C Φ ↔ IsSubadditiveOn C (-Φ) := by
  constructor
  · intro h x y hx hy
    simp only [Pi.neg_apply]
    linarith [h hx hy]
  · intro h x y hx hy
    have hxy := h hx hy
    simp only [Pi.neg_apply] at hxy
    linarith

/-- `Φ` is strongly superadditive on `C` if and only if `-Φ` is strongly subadditive on `C`. -/
theorem isStronglySuperadditiveOn_iff_neg (C : ConvexCone ℝ E) (Φ : E → ℝ) :
    IsStronglySuperadditiveOn C Φ ↔ IsStronglySubadditiveOn C (-Φ) := by
  rw [IsStronglySuperadditiveOn, IsStronglySubadditiveOn, isSuperadditiveOn_iff_neg]
  refine and_congr_right' ⟨fun h x y z hx hy hz ↦ ?_, fun h x y z hx hy hz ↦ ?_⟩
  · simp only [Pi.neg_apply]
    linarith [h hx hy hz]
  · have hxyz := h hx hy hz
    simp only [Pi.neg_apply] at hxyz
    linarith

/-- Strong subadditivity is equivalent to subadditivity together with nonpositive second-order
differences on `C`. -/
theorem isStronglySubadditiveOn_iff_secondDiffOp_nonpos (C : ConvexCone ℝ E) (Φ : E → ℝ) :
    IsStronglySubadditiveOn C Φ ↔
      IsSubadditiveOn C Φ ∧ ∀ ⦃x y z : E⦄, x ∈ C → y ∈ C → z ∈ C → secondDiffOp x y Φ z ≤ 0 := by
  refine and_congr_right' ⟨fun h x y z hx hy hz ↦ ?_, fun h x y z hx hy hz ↦ ?_⟩
  · rw [secondDiffOp_eq]
    linarith [h hx hy hz]
  · have hxyz := h hx hy hz
    rw [secondDiffOp_eq] at hxyz
    linarith

/-- Strong superadditivity is equivalent to superadditivity together with nonnegative second-order
differences on `C`. -/
theorem isStronglySuperadditiveOn_iff_secondDiffOp_nonneg (C : ConvexCone ℝ E) (Φ : E → ℝ) :
    IsStronglySuperadditiveOn C Φ ↔
      IsSuperadditiveOn C Φ ∧ ∀ ⦃x y z : E⦄, x ∈ C → y ∈ C → z ∈ C → 0 ≤ secondDiffOp x y Φ z := by
  refine and_congr_right' ⟨fun h x y z hx hy hz ↦ ?_, fun h x y z hx hy hz ↦ ?_⟩
  · rw [secondDiffOp_eq]
    linarith [h hx hy hz]
  · have hxyz := h hx hy hz
    rw [secondDiffOp_eq] at hxyz
    linarith

/-- If `0 ∈ C` and `Φ` is subadditive on `C`, then `0 ≤ Φ 0`. -/
theorem nonneg_zero_of_isSubadditiveOn {C : ConvexCone ℝ E} {Φ : E → ℝ}
    (h : IsSubadditiveOn C Φ) (h0 : (0 : E) ∈ C) : 0 ≤ Φ 0 := by
  have h00 := h h0 h0
  rw [add_zero] at h00
  linarith

/-- When `0 ∈ C`, `Φ` is strongly subadditive on `C` if and only if `0 ≤ Φ 0` and
`Φ (x + y + z) + Φ z ≤ Φ (x + z) + Φ (y + z)` for all `x, y, z ∈ C`. -/
theorem isStronglySubadditiveOn_iff_zero_nonneg {C : ConvexCone ℝ E} (h0 : (0 : E) ∈ C)
    (Φ : E → ℝ) :
    IsStronglySubadditiveOn C Φ ↔
      0 ≤ Φ 0 ∧
        ∀ ⦃x y z : E⦄, x ∈ C → y ∈ C → z ∈ C → Φ (x + y + z) + Φ z ≤ Φ (x + z) + Φ (y + z) := by
  refine ⟨fun h ↦ ⟨nonneg_zero_of_isSubadditiveOn h.1 h0, h.2⟩, fun ⟨hΦ0, h2⟩ ↦ ⟨?_, h2⟩⟩
  intro x y hx hy
  have hxy0 := h2 hx hy h0
  simp only [add_zero] at hxy0
  linarith

/-- When `0 ∈ C`, `Φ` is strongly superadditive on `C` if and only if `Φ 0 ≤ 0` and
`Φ (x + z) + Φ (y + z) ≤ Φ (x + y + z) + Φ z` for all `x, y, z ∈ C`. -/
theorem isStronglySuperadditiveOn_iff_zero_nonpos {C : ConvexCone ℝ E} (h0 : (0 : E) ∈ C)
    (Φ : E → ℝ) :
    IsStronglySuperadditiveOn C Φ ↔
      Φ 0 ≤ 0 ∧
        ∀ ⦃x y z : E⦄, x ∈ C → y ∈ C → z ∈ C → Φ (x + z) + Φ (y + z) ≤ Φ (x + y + z) + Φ z := by
  refine ⟨fun h ↦ ⟨?_, h.2⟩, fun ⟨hΦ0, h2⟩ ↦ ⟨?_, h2⟩⟩
  · have h00 := h.1 h0 h0
    rw [add_zero] at h00
    linarith
  · intro x y hx hy
    have hxy0 := h2 hx hy h0
    simp only [add_zero] at hxy0
    linarith

end ConeDefinitions

section RealConeExamples

/-- The nonnegative half-line `[0, ∞)` as a `ConvexCone ℝ ℝ`. -/
def nonnegConeReal : ConvexCone ℝ ℝ :=
  ConvexCone.positive ℝ ℝ

/-- The strictly positive half-line `(0, ∞)` as a `ConvexCone ℝ ℝ`. -/
def posConeReal : ConvexCone ℝ ℝ :=
  ConvexCone.strictlyPositive ℝ ℝ

@[simp]
theorem mem_nonnegConeReal {x : ℝ} : x ∈ nonnegConeReal ↔ 0 ≤ x :=
  Iff.rfl

@[simp]
theorem mem_posConeReal {x : ℝ} : x ∈ posConeReal ↔ 0 < x :=
  Iff.rfl

/-- Independence example 1 (Section 1): `x ↦ x⁻¹` is subadditive on `(0, ∞)` yet not strongly
subadditive on `(0, ∞)`. -/
theorem inv_isSubadditiveOn_posConeReal_and_not_strongly :
    IsSubadditiveOn posConeReal Inv.inv ∧ ¬ IsStronglySubadditiveOn posConeReal Inv.inv := by
  refine ⟨fun x y hx hy ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_posConeReal] at hx hy
    have hxy : 0 < x + y := add_pos hx hy
    have h1 : (x + y)⁻¹ ≤ x⁻¹ := inv_anti₀ hx (by linarith)
    have h2 : 0 ≤ y⁻¹ := inv_nonneg.mpr hy.le
    linarith
  · have h1 := h.2 (x := 1) (y := 1) (z := 1) (by simp) (by simp) (by simp)
    norm_num at h1

/-- Independence example 2 (Section 1): constant `x ↦ -1` has vanishing second-order differences
on `[0, ∞)` yet is not subadditive on `[0, ∞)`. -/
theorem const_neg_one_secondDiffOp_zero_and_not_isSubadditiveOn :
    (∀ x y z : ℝ, secondDiffOp x y (fun _ : ℝ ↦ (-1 : ℝ)) z = 0) ∧
      ¬ IsSubadditiveOn nonnegConeReal (fun _ : ℝ ↦ (-1 : ℝ)) := by
  refine ⟨fun x y z ↦ ?_, fun h ↦ ?_⟩
  · rw [secondDiffOp_eq]; ring
  · have h1 := h (show (0 : ℝ) ∈ nonnegConeReal by simp) (show (0 : ℝ) ∈ nonnegConeReal by simp)
    norm_num at h1

end RealConeExamples

/-! ### 2. Vector-Valued Cone Subadditivity, Superadditivity, and Difference Operators -/

section ConeVecDefinitions

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]

/-- Vector-valued first-order forward difference operator `(Δ_x Φ)(z) = Φ(x + z) - Φ(z)`. -/
def diffOpVec (x : E) (Φ : E → F) (z : E) : F :=
  Φ (x + z) - Φ z

/-- Vector-valued second-order forward difference operator `(Δ_x Δ_y Φ)(z)`. -/
def secondDiffOpVec (x y : E) (Φ : E → F) (z : E) : F :=
  diffOpVec x (diffOpVec y Φ) z

/-- Definitional expansion of `diffOpVec`. -/
theorem diffOpVec_def (x : E) (Φ : E → F) (z : E) :
    diffOpVec x Φ z = Φ (x + z) - Φ z := rfl

/-- Expanded four-term formula for the vector-valued second-order difference operator
`secondDiffOpVec`. -/
theorem secondDiffOpVec_eq (x y : E) (Φ : E → F) (z : E) :
    secondDiffOpVec x y Φ z = Φ (x + y + z) - Φ (x + z) - Φ (y + z) + Φ z := by
  simp only [secondDiffOpVec, diffOpVec, add_assoc, add_left_comm x y z]
  abel

/-- Grouped subtraction form of `secondDiffOpVec`. -/
theorem secondDiffOpVec_eq_sub (x y : E) (Φ : E → F) (z : E) :
    secondDiffOpVec x y Φ z = (Φ (x + y + z) + Φ z) - (Φ (x + z) + Φ (y + z)) := by
  rw [secondDiffOpVec_eq]
  abel

/-- Commutativity of vector-valued second-order difference operators:
`Δ_x Δ_y Φ = Δ_y Δ_x Φ`. -/
theorem secondDiffOpVec_comm (x y : E) (Φ : E → F) (z : E) :
    secondDiffOpVec x y Φ z = secondDiffOpVec y x Φ z := by
  rw [secondDiffOpVec_eq, secondDiffOpVec_eq, add_comm x y]
  abel

/-- Linearity of `diffOpVec` under addition of functions. -/
@[simp]
theorem diffOpVec_add (x : E) (Φ Ψ : E → F) (z : E) :
    diffOpVec x (Φ + Ψ) z = diffOpVec x Φ z + diffOpVec x Ψ z := by
  simp only [diffOpVec, Pi.add_apply]
  abel

/-- Linearity of `secondDiffOpVec` under addition of functions. -/
@[simp]
theorem secondDiffOpVec_add (x y : E) (Φ Ψ : E → F) (z : E) :
    secondDiffOpVec x y (Φ + Ψ) z = secondDiffOpVec x y Φ z + secondDiffOpVec x y Ψ z := by
  rw [secondDiffOpVec_eq, secondDiffOpVec_eq, secondDiffOpVec_eq]
  simp only [Pi.add_apply]
  abel

section ConeVecModule

variable [Module ℝ F]

/-- Linearity of `diffOpVec` under real scalar multiplication of functions. -/
@[simp]
theorem diffOpVec_smul (x : E) (c : ℝ) (Φ : E → F) (z : E) :
    diffOpVec x (c • Φ) z = c • diffOpVec x Φ z := by
  simp only [diffOpVec, Pi.smul_apply, smul_sub]

/-- Linearity of `secondDiffOpVec` under real scalar multiplication of functions. -/
@[simp]
theorem secondDiffOpVec_smul (x y : E) (c : ℝ) (Φ : E → F) (z : E) :
    secondDiffOpVec x y (c • Φ) z = c • secondDiffOpVec x y Φ z := by
  rw [secondDiffOpVec_eq, secondDiffOpVec_eq]
  simp only [Pi.smul_apply, smul_add, smul_sub]

variable [Module ℝ E]

/-- Second-order differences of any `ℝ`-linear map vanish identically. -/
@[simp]
theorem secondDiffOpVec_linearMap (L : E →ₗ[ℝ] F) (x y z : E) :
    secondDiffOpVec x y L z = 0 := by
  rw [secondDiffOpVec_eq, map_add, map_add, map_add, map_add]
  abel

/-- A vector-valued function `Φ : E → F` is **subadditive** with respect to convex cones
`CE ⊆ E` and `CF ⊆ F` if `Φ (x + y) ≤_CF Φ x + Φ y` (that is, `(Φ x + Φ y) - Φ (x + y) ∈ CF`)
for all `x, y ∈ CE`. -/
def IsSubadditiveOnCone (CE : ConvexCone ℝ E) (CF : ConvexCone ℝ F) (Φ : E → F) : Prop :=
  ∀ ⦃x y : E⦄, x ∈ CE → y ∈ CE → (Φ x + Φ y) - Φ (x + y) ∈ CF

/-- A vector-valued function `Φ : E → F` is **strongly subadditive** with respect to convex cones
`CE ⊆ E` and `CF ⊆ F` if it is cone-subadditive and satisfies
`Φ (x + y + z) + Φ z ≤_CF Φ (x + z) + Φ (y + z)` for all `x, y, z ∈ CE`. -/
def IsStronglySubadditiveOnCone (CE : ConvexCone ℝ E) (CF : ConvexCone ℝ F) (Φ : E → F) : Prop :=
  IsSubadditiveOnCone CE CF Φ ∧
    ∀ ⦃x y z : E⦄, x ∈ CE → y ∈ CE → z ∈ CE →
      (Φ (x + z) + Φ (y + z)) - (Φ (x + y + z) + Φ z) ∈ CF

/-- A vector-valued function `Φ : E → F` is **superadditive** with respect to convex cones
`CE ⊆ E` and `CF ⊆ F` if `Φ x + Φ y ≤_CF Φ (x + y)` (that is, `Φ (x + y) - (Φ x + Φ y) ∈ CF`)
for all `x, y ∈ CE`. -/
def IsSuperadditiveOnCone (CE : ConvexCone ℝ E) (CF : ConvexCone ℝ F) (Φ : E → F) : Prop :=
  ∀ ⦃x y : E⦄, x ∈ CE → y ∈ CE → Φ (x + y) - (Φ x + Φ y) ∈ CF

/-- A vector-valued function `Φ : E → F` is **strongly superadditive** with respect to convex
cones `CE ⊆ E` and `CF ⊆ F` if it is cone-superadditive and satisfies
`Φ (x + z) + Φ (y + z) ≤_CF Φ (x + y + z) + Φ z` for all `x, y, z ∈ CE`. -/
def IsStronglySuperadditiveOnCone (CE : ConvexCone ℝ E) (CF : ConvexCone ℝ F) (Φ : E → F) :
    Prop :=
  IsSuperadditiveOnCone CE CF Φ ∧
    ∀ ⦃x y z : E⦄, x ∈ CE → y ∈ CE → z ∈ CE →
      (Φ (x + y + z) + Φ z) - (Φ (x + z) + Φ (y + z)) ∈ CF

/-- `Φ` is cone-superadditive if and only if `-Φ` is cone-subadditive. -/
theorem isSuperadditiveOnCone_iff_neg (CE : ConvexCone ℝ E) (CF : ConvexCone ℝ F) (Φ : E → F) :
    IsSuperadditiveOnCone CE CF Φ ↔ IsSubadditiveOnCone CE CF (-Φ) := by
  refine ⟨fun h x y hx hy ↦ ?_, fun h x y hx hy ↦ ?_⟩
  · have hEq : ((-Φ) x + (-Φ) y) - (-Φ) (x + y) = Φ (x + y) - (Φ x + Φ y) := by
      simp only [Pi.neg_apply]; abel
    rw [hEq]
    exact h hx hy
  · have hEq : Φ (x + y) - (Φ x + Φ y) = ((-Φ) x + (-Φ) y) - (-Φ) (x + y) := by
      simp only [Pi.neg_apply]; abel
    rw [hEq]
    exact h hx hy

/-- `Φ` is cone-strongly superadditive if and only if `-Φ` is cone-strongly subadditive. -/
theorem isStronglySuperadditiveOnCone_iff_neg (CE : ConvexCone ℝ E) (CF : ConvexCone ℝ F)
    (Φ : E → F) :
    IsStronglySuperadditiveOnCone CE CF Φ ↔ IsStronglySubadditiveOnCone CE CF (-Φ) := by
  rw [IsStronglySuperadditiveOnCone, IsStronglySubadditiveOnCone, isSuperadditiveOnCone_iff_neg]
  refine and_congr_right' ⟨fun h x y z hx hy hz ↦ ?_, fun h x y z hx hy hz ↦ ?_⟩
  · have hEq : ((-Φ) (x + z) + (-Φ) (y + z)) - ((-Φ) (x + y + z) + (-Φ) z) =
        (Φ (x + y + z) + Φ z) - (Φ (x + z) + Φ (y + z)) := by
      simp only [Pi.neg_apply]; abel
    rw [hEq]
    exact h hx hy hz
  · have hEq : (Φ (x + y + z) + Φ z) - (Φ (x + z) + Φ (y + z)) =
        ((-Φ) (x + z) + (-Φ) (y + z)) - ((-Φ) (x + y + z) + (-Φ) z) := by
      simp only [Pi.neg_apply]; abel
    rw [hEq]
    exact h hx hy hz

/-- Strong cone-subadditivity is equivalent to cone-subadditivity together with
`-secondDiffOpVec x y Φ z ∈ CF` on `CE`. -/
theorem isStronglySubadditiveOnCone_iff_secondDiffOpVec_neg_mem (CE : ConvexCone ℝ E)
    (CF : ConvexCone ℝ F) (Φ : E → F) :
    IsStronglySubadditiveOnCone CE CF Φ ↔
      IsSubadditiveOnCone CE CF Φ ∧
        ∀ ⦃x y z : E⦄, x ∈ CE → y ∈ CE → z ∈ CE → -secondDiffOpVec x y Φ z ∈ CF := by
  refine and_congr_right' ⟨fun h x y z hx hy hz ↦ ?_, fun h x y z hx hy hz ↦ ?_⟩
  · rw [secondDiffOpVec_eq_sub, neg_sub]
    exact h hx hy hz
  · have hxyz := h hx hy hz
    rwa [secondDiffOpVec_eq_sub, neg_sub] at hxyz

/-- Strong cone-superadditivity is equivalent to cone-superadditivity together with
`secondDiffOpVec x y Φ z ∈ CF` on `CE`. -/
theorem isStronglySuperadditiveOnCone_iff_secondDiffOpVec_mem (CE : ConvexCone ℝ E)
    (CF : ConvexCone ℝ F) (Φ : E → F) :
    IsStronglySuperadditiveOnCone CE CF Φ ↔
      IsSuperadditiveOnCone CE CF Φ ∧
        ∀ ⦃x y z : E⦄, x ∈ CE → y ∈ CE → z ∈ CE → secondDiffOpVec x y Φ z ∈ CF := by
  refine and_congr_right' ⟨fun h x y z hx hy hz ↦ ?_, fun h x y z hx hy hz ↦ ?_⟩
  · rw [secondDiffOpVec_eq_sub]
    exact h hx hy hz
  · have hxyz := h hx hy hz
    rwa [secondDiffOpVec_eq_sub] at hxyz

/-- If `0 ∈ CE` and `Φ` is cone-subadditive, then `Φ 0 ∈ CF`. -/
theorem zero_mem_of_isSubadditiveOnCone {CE : ConvexCone ℝ E} {CF : ConvexCone ℝ F} {Φ : E → F}
    (h : IsSubadditiveOnCone CE CF Φ) (h0 : (0 : E) ∈ CE) : Φ 0 ∈ CF := by
  have h00 := h h0 h0
  rw [add_zero, add_sub_cancel_right] at h00
  exact h00

/-- If `0 ∈ CE` and `Φ` is cone-superadditive, then `-Φ 0 ∈ CF`. -/
theorem neg_zero_mem_of_isSuperadditiveOnCone {CE : ConvexCone ℝ E} {CF : ConvexCone ℝ F}
    {Φ : E → F} (h : IsSuperadditiveOnCone CE CF Φ) (h0 : (0 : E) ∈ CE) : -Φ 0 ∈ CF := by
  have h00 := h h0 h0
  have hEq : Φ (0 + 0) - (Φ 0 + Φ 0) = -Φ 0 := by rw [add_zero]; abel
  rwa [hEq] at h00

/-- When `0 ∈ CE`, `Φ` is cone-strongly subadditive if and only if `Φ 0 ∈ CF` and
`(Φ (x + z) + Φ (y + z)) - (Φ (x + y + z) + Φ z) ∈ CF` for all `x, y, z ∈ CE`. -/
theorem isStronglySubadditiveOnCone_iff_zero_mem {CE : ConvexCone ℝ E} (h0 : (0 : E) ∈ CE)
    (CF : ConvexCone ℝ F) (Φ : E → F) :
    IsStronglySubadditiveOnCone CE CF Φ ↔
      Φ 0 ∈ CF ∧
        ∀ ⦃x y z : E⦄, x ∈ CE → y ∈ CE → z ∈ CE →
          (Φ (x + z) + Φ (y + z)) - (Φ (x + y + z) + Φ z) ∈ CF := by
  refine ⟨fun h ↦ ⟨zero_mem_of_isSubadditiveOnCone h.1 h0, h.2⟩, fun ⟨hΦ0, h2⟩ ↦ ⟨?_, h2⟩⟩
  intro x y hx hy
  have hxy0 := h2 hx hy h0
  simp only [add_zero] at hxy0
  have hsum := CF.add_mem hxy0 hΦ0
  have hEq : ((Φ x + Φ y) - (Φ (x + y) + Φ 0)) + Φ 0 = (Φ x + Φ y) - Φ (x + y) := by abel
  rwa [hEq] at hsum

/-- When `0 ∈ CE`, `Φ` is cone-strongly superadditive if and only if `-Φ 0 ∈ CF` and
`(Φ (x + y + z) + Φ z) - (Φ (x + z) + Φ (y + z)) ∈ CF` for all `x, y, z ∈ CE`. -/
theorem isStronglySuperadditiveOnCone_iff_zero_neg_mem {CE : ConvexCone ℝ E} (h0 : (0 : E) ∈ CE)
    (CF : ConvexCone ℝ F) (Φ : E → F) :
    IsStronglySuperadditiveOnCone CE CF Φ ↔
      -Φ 0 ∈ CF ∧
        ∀ ⦃x y z : E⦄, x ∈ CE → y ∈ CE → z ∈ CE →
          (Φ (x + y + z) + Φ z) - (Φ (x + z) + Φ (y + z)) ∈ CF := by
  refine ⟨fun h ↦ ⟨neg_zero_mem_of_isSuperadditiveOnCone h.1 h0, h.2⟩, fun ⟨hΦ0, h2⟩ ↦ ⟨?_, h2⟩⟩
  intro x y hx hy
  have hxy0 := h2 hx hy h0
  simp only [add_zero] at hxy0
  have hsum := CF.add_mem hxy0 hΦ0
  have hEq : ((Φ (x + y) + Φ 0) - (Φ x + Φ y)) + (-Φ 0) = Φ (x + y) - (Φ x + Φ y) := by abel
  rwa [hEq] at hsum

/-- For real-valued functions with `CF = nonnegConeReal`, `IsSubadditiveOnCone` agrees with
`IsSubadditiveOn`. -/
theorem isSubadditiveOnCone_nonnegConeReal_iff (CE : ConvexCone ℝ E) (Φ : E → ℝ) :
    IsSubadditiveOnCone CE nonnegConeReal Φ ↔ IsSubadditiveOn CE Φ := by
  simp only [IsSubadditiveOnCone, IsSubadditiveOn, mem_nonnegConeReal, sub_nonneg]

/-- For real-valued functions with `CF = nonnegConeReal`, `IsStronglySubadditiveOnCone` agrees
with `IsStronglySubadditiveOn`. -/
theorem isStronglySubadditiveOnCone_nonnegConeReal_iff (CE : ConvexCone ℝ E) (Φ : E → ℝ) :
    IsStronglySubadditiveOnCone CE nonnegConeReal Φ ↔ IsStronglySubadditiveOn CE Φ := by
  simp only [IsStronglySubadditiveOnCone, IsStronglySubadditiveOn,
    isSubadditiveOnCone_nonnegConeReal_iff, mem_nonnegConeReal, sub_nonneg]

/-- For real-valued functions with `CF = nonnegConeReal`, `IsSuperadditiveOnCone` agrees with
`IsSuperadditiveOn`. -/
theorem isSuperadditiveOnCone_nonnegConeReal_iff (CE : ConvexCone ℝ E) (Φ : E → ℝ) :
    IsSuperadditiveOnCone CE nonnegConeReal Φ ↔ IsSuperadditiveOn CE Φ := by
  simp only [IsSuperadditiveOnCone, IsSuperadditiveOn, mem_nonnegConeReal, sub_nonneg]

/-- For real-valued functions with `CF = nonnegConeReal`, `IsStronglySuperadditiveOnCone` agrees
with `IsStronglySuperadditiveOn`. -/
theorem isStronglySuperadditiveOnCone_nonnegConeReal_iff (CE : ConvexCone ℝ E) (Φ : E → ℝ) :
    IsStronglySuperadditiveOnCone CE nonnegConeReal Φ ↔ IsStronglySuperadditiveOn CE Φ := by
  simp only [IsStronglySuperadditiveOnCone, IsStronglySuperadditiveOn,
    isSuperadditiveOnCone_nonnegConeReal_iff, mem_nonnegConeReal, sub_nonneg]

end ConeVecModule

end ConeVecDefinitions

/-! ### 3. Ordered Banach Spaces and Amann's Derivative Monotonicity Criterion (Appendix) -/

section AmannMonotonicity

/-- Property `(OBS2)` of an ordered Banach space: the norm is monotone on the positive cone `C`
with respect to the cone order `x ≤ y ↔ y - x ∈ C`. -/
def IsMonotoneConeNorm {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (C : ConvexCone ℝ E) : Prop :=
  ∀ ⦃x y : E⦄, x ∈ C → y - x ∈ C → ‖x‖ ≤ ‖y‖

private lemma cone_deriv_mem_of_monotoneOn {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {CE : ConvexCone ℝ E} {CF : ConvexCone ℝ F} (hCF_closed : IsClosed (CF : Set F))
    {S : Set E} {Φ : E → F}
    (hmono : ∀ ⦃x y : E⦄, x ∈ S → y ∈ S → y - x ∈ CE → Φ y - Φ x ∈ CF)
    {a w : E} {d : F} (ha : a ∈ S) (hw : w ∈ CE)
    (hev_mem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), a + t • w ∈ S)
    (hhas : HasDerivAt (fun t : ℝ ↦ Φ (a + t • w)) d 0) :
    d ∈ CF := by
  have hsl : Tendsto (fun t : ℝ ↦ t⁻¹ • (Φ (a + t • w) - Φ a)) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hhas).mono_left
      (nhdsWithin_mono 0 (fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ ne_of_gt (mem_Ioi.mp ht)))
    have hslope_eq : slope (fun t ↦ Φ (a + t • w)) 0 =
        fun t : ℝ ↦ t⁻¹ • (Φ (a + t • w) - Φ a) := by
      ext t; dsimp [slope]; simp
    rwa [hslope_eq] at hslope
  refine hCF_closed.mem_of_tendsto hsl ?_
  filter_upwards [self_mem_nhdsWithin, hev_mem] with t (ht : 0 < t) hmem
  have hw_t : (a + t • w) - a ∈ CE := by
    rw [add_sub_cancel_left]
    exact CE.smul_mem ht hw
  exact CF.smul_mem (inv_pos.mpr ht) (hmono ha hmem hw_t)

private lemma cone_sub_mem_of_segment_dir {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {CF : ConvexCone ℝ F} (hCF_closed : IsClosed (CF : Set F))
    {S : Set E} {Φ : E → F} (hΦ_cont : ContinuousOn Φ S)
    {u v : E}
    (hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, u + s • (v - u) ∈ S)
    (hγ_dir : ∀ s ∈ Icc (0 : ℝ) 1,
      ∃ d : F, d ∈ CF ∧ HasDerivAt (fun t : ℝ ↦ Φ ((u + s • (v - u)) + t • (v - u))) d 0) :
    Φ v - Φ u ∈ CF := by
  let w := v - u
  by_contra hnot
  obtain ⟨ℓ, u_sep, hsep1, hsep2⟩ :=
    geometric_hahn_banach_closed_point CF.convex hCF_closed hnot
  have h0_mem : (0 : F) ∈ CF := by
    obtain ⟨d₀, hd₀, _⟩ := hγ_dir 0 ⟨le_rfl, zero_le_one⟩
    have ht0 : Tendsto (fun s : ℝ ↦ s • d₀) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ s • d₀) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) • d₀)) :=
        (tendsto_id.smul_const d₀).mono_left nhdsWithin_le_nhds
      rwa [zero_smul] at h1
    exact hCF_closed.mem_of_tendsto ht0
      (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Ioi (0 : ℝ)) ↦
        CF.smul_mem (mem_Ioi.mp hs) hd₀)
  have h0_lt : (0 : ℝ) < u_sep := by simpa using hsep1 0 h0_mem
  have hℓ_nonpos : ∀ z ∈ CF, ℓ z ≤ 0 := by
    intro z hz
    by_contra hpos
    push Not at hpos
    let n : ℕ := Nat.ceil (u_sep / ℓ z) + 1
    have hceil : u_sep / ℓ z ≤ Nat.ceil (u_sep / ℓ z) := Nat.le_ceil _
    rw [div_le_iff₀ hpos] at hceil
    have hlt_sep : ℓ ((n + 1 : ℝ) • z) < u_sep :=
      hsep1 ((n + 1 : ℝ) • z) (CF.smul_mem (by positivity : (0 : ℝ) < n + 1) hz)
    rw [map_smul, smul_eq_mul] at hlt_sep
    have hn_eq : (n : ℝ) = (Nat.ceil (u_sep / ℓ z) : ℝ) + 1 := by simp [n]
    nlinarith
  have hscalar_anti : AntitoneOn (fun s : ℝ ↦ ℓ (Φ (u + s • w))) (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      ((ℓ.continuous.comp_continuousOn hΦ_cont).comp
        (by fun_prop : ContinuousOn (fun s : ℝ ↦ u + s • w) (Icc 0 1))
        (fun r hr ↦ hγ_mem r hr))
      ?_ ?_
    · intro s hs
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
      obtain ⟨d, _, hd⟩ := hγ_dir s hs_icc
      have hfun : (fun r : ℝ ↦ ℓ (Φ (u + r • w))) =
          fun r : ℝ ↦ ℓ (Φ ((u + s • w) + (r - s) • w)) := by
        ext r; congr 2; module
      rw [hfun]
      have hd0 : HasDerivAt (fun r : ℝ ↦ ℓ (Φ ((u + s • w) + (r - s) • w))) (ℓ d) s := by
        have hsub : HasDerivAt (fun r : ℝ ↦ r - s) 1 s := (hasDerivAt_id s).sub_const s
        convert (ℓ.hasFDerivAt.comp_hasDerivAt 0 hd).comp_of_eq s hsub (sub_self s).symm using 1
        · ext r; rfl
        · ring
      exact hd0.differentiableAt.differentiableWithinAt
    · intro s hs
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := interior_subset hs
      obtain ⟨d, hdCF, hd⟩ := hγ_dir s hs_icc
      have hfun : (fun r : ℝ ↦ ℓ (Φ (u + r • w))) =
          fun r : ℝ ↦ ℓ (Φ ((u + s • w) + (r - s) • w)) := by
        ext r; congr 2; module
      rw [hfun]
      have hd0 : HasDerivAt (fun r : ℝ ↦ ℓ (Φ ((u + s • w) + (r - s) • w))) (ℓ d) s := by
        have hsub : HasDerivAt (fun r : ℝ ↦ r - s) 1 s := (hasDerivAt_id s).sub_const s
        convert (ℓ.hasFDerivAt.comp_hasDerivAt 0 hd).comp_of_eq s hsub (sub_self s).symm using 1
        · ext r; rfl
        · ring
      rw [hd0.deriv]
      exact hℓ_nonpos d hdCF
  have h01 := hscalar_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp only at h01
  have h0 : u + (0 : ℝ) • w = u := by simp
  have h1 : u + (1 : ℝ) • w = v := by simp [w]
  rw [h0, h1] at h01
  have hsub_nonpos : ℓ (Φ v - Φ u) ≤ 0 := by rw [map_sub]; linarith
  linarith

private lemma cone_sub_mem_of_ray_approx {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {CF : ConvexCone ℝ F} (hCF_closed : IsClosed (CF : Set F))
    {S : Set E} (hS_conv : Convex ℝ S)
    {Φ : E → F} (hΦ_cont : ContinuousOn Φ S)
    {x₀ x y : E} (hx₀ : x₀ ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (hstep : ∀ t ∈ Ioo (0 : ℝ) 1,
      Φ ((1 - t) • x₀ + t • y) - Φ ((1 - t) • x₀ + t • x) ∈ CF) :
    Φ y - Φ x ∈ CF := by
  let u : ℝ → E := fun t ↦ (1 - t) • x₀ + t • x
  let v : ℝ → E := fun t ↦ (1 - t) • x₀ + t • y
  have hu_mem : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ S := fun t ht ↦
    hS_conv hx₀ hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hv_mem : ∀ t ∈ Icc (0 : ℝ) 1, v t ∈ S := fun t ht ↦
    hS_conv hx₀ hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hu_tendsto : Tendsto u (𝓝[<] (1 : ℝ)) (𝓝 x) := by
    have h1 : Tendsto u (𝓝 (1 : ℝ)) (𝓝 (u 1)) :=
      (((tendsto_const_nhds.sub tendsto_id).smul_const x₀).add (tendsto_id.smul_const x))
    have hu1 : u 1 = x := by simp [u]
    rw [hu1] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hv_tendsto : Tendsto v (𝓝[<] (1 : ℝ)) (𝓝 y) := by
    have h1 : Tendsto v (𝓝 (1 : ℝ)) (𝓝 (v 1)) :=
      (((tendsto_const_nhds.sub tendsto_id).smul_const x₀).add (tendsto_id.smul_const y))
    have hv1 : v 1 = y := by simp [v]
    rw [hv1] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hΦu_tendsto : Tendsto (Φ ∘ u) (𝓝[<] (1 : ℝ)) (𝓝 (Φ x)) :=
    (hΦ_cont.continuousWithinAt hx).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hu_tendsto, by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        exact hu_mem t (Ioo_subset_Icc_self ht)⟩)
  have hΦv_tendsto : Tendsto (Φ ∘ v) (𝓝[<] (1 : ℝ)) (𝓝 (Φ y)) :=
    (hΦ_cont.continuousWithinAt hy).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hv_tendsto, by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        exact hv_mem t (Ioo_subset_Icc_self ht)⟩)
  refine hCF_closed.mem_of_tendsto (hΦv_tendsto.sub hΦu_tendsto) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  exact hstep t ht

/-- **Amann's Gâteaux derivative monotonicity criterion**: let `E` and `F` be real normed spaces
equipped with convex cones `CE` and `CF` with `CF` closed, and let `S ⊆ E` be convex with
nonempty interior `interior S`. A function `Φ : E → F` that is continuous on `S` and directionally
(Gâteaux) differentiable along every cone direction `w ∈ CE` on `interior S` with directional
derivative `D a w` is cone-monotone on `S` if and only if `D a w ∈ CF` for all `a ∈ interior S`
and `w ∈ CE`. -/
theorem amann_monotoneOn_iff_gateaux_nonneg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {CE : ConvexCone ℝ E} {CF : ConvexCone ℝ F} (hCF_closed : IsClosed (CF : Set F))
    {S : Set E} (hS_conv : Convex ℝ S)
    (hS_int : (interior S).Nonempty)
    {Φ : E → F} (hΦ_cont : ContinuousOn Φ S)
    {D : E → E → F}
    (hΦ_dir : ∀ a ∈ interior S, ∀ w ∈ CE,
      HasDerivAt (fun t : ℝ ↦ Φ (a + t • w)) (D a w) 0) :
    (∀ ⦃x y : E⦄, x ∈ S → y ∈ S → y - x ∈ CE → Φ y - Φ x ∈ CF) ↔
      ∀ a ∈ interior S, ∀ w ∈ CE, D a w ∈ CF := by
  constructor
  · intro hmono a ha w hw
    have hnhds : S ∈ 𝓝 a := mem_nhds_iff.mpr ⟨interior S, interior_subset, isOpen_interior, ha⟩
    have hline : Tendsto (fun t : ℝ ↦ a + t • w) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
      have ht0 : Tendsto (fun t : ℝ ↦ a + t • w) (𝓝 (0 : ℝ)) (𝓝 (a + (0 : ℝ) • w)) :=
        tendsto_const_nhds.add (tendsto_id.smul_const w)
      rw [zero_smul, add_zero] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds
    exact cone_deriv_mem_of_monotoneOn hCF_closed hmono (interior_subset ha) hw
      (hline.eventually hnhds) (hΦ_dir a ha w hw)
  · intro hderiv
    have hint_mono : ∀ ⦃u v : E⦄, u ∈ interior S → v ∈ interior S → v - u ∈ CE →
        Φ v - Φ u ∈ CF := by
      intro u v hu hv huv
      have hint_conv : Convex ℝ (interior S) := hS_conv.interior
      have hγ_int : ∀ s ∈ Icc (0 : ℝ) 1, u + s • (v - u) ∈ interior S := fun s hs ↦ by
        have hcomb : u + s • (v - u) = (1 - s) • u + s • v := by module
        rw [hcomb]
        exact hint_conv hu hv (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
      exact cone_sub_mem_of_segment_dir hCF_closed hΦ_cont
        (fun s hs ↦ interior_subset (hγ_int s hs))
        (fun s hs ↦ ⟨D (u + s • (v - u)) (v - u),
          hderiv _ (hγ_int s hs) (v - u) huv,
          hΦ_dir _ (hγ_int s hs) (v - u) huv⟩)
    intro x y hx hy hxy
    obtain ⟨x₀, hx₀⟩ := hS_int
    refine cone_sub_mem_of_ray_approx hCF_closed hS_conv hΦ_cont (interior_subset hx₀) hx hy ?_
    intro t ht
    have hu_int : (1 - t) • x₀ + t • x ∈ interior S :=
      hS_conv.openSegment_interior_self_subset_interior hx₀ hx
        ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
    have hv_int : (1 - t) • x₀ + t • y ∈ interior S :=
      hS_conv.openSegment_interior_self_subset_interior hx₀ hy
        ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩
    have hdiff_cone : ((1 - t) • x₀ + t • y) - ((1 - t) • x₀ + t • x) ∈ CE := by
      have hveq : ((1 - t) • x₀ + t • y) - ((1 - t) • x₀ + t • x) = t • (y - x) := by module
      rw [hveq]
      exact CE.smul_mem ht.1 hxy
    exact hint_mono hu_int hv_int hdiff_cone

/-- **Amann's derivative monotonicity criterion** (`\label{lemAmann_conv}`, Amann 1974 Prop. 3.2):
let `E` and `F` be real Banach spaces equipped with closed convex cones `CE` and `CF`, and let
`S ⊆ E` be convex with nonempty interior `interior S`. A function `Φ : E → F` that is continuous on
`S` and Fréchet differentiable on `interior S` is cone-monotone on `S` if and only if
`fderiv ℝ Φ a w ∈ CF` for every `a ∈ interior S` and every `w ∈ CE`. -/
theorem amann_monotoneOn_iff_fderiv_nonneg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {CE : ConvexCone ℝ E} {CF : ConvexCone ℝ F} (hCF_closed : IsClosed (CF : Set F))
    {S : Set E} (hS_conv : Convex ℝ S)
    (hS_int : (interior S).Nonempty)
    {Φ : E → F} (hΦ_cont : ContinuousOn Φ S) (hΦ_diff : DifferentiableOn ℝ Φ (interior S)) :
    (∀ ⦃x y : E⦄, x ∈ S → y ∈ S → y - x ∈ CE → Φ y - Φ x ∈ CF) ↔
      ∀ a ∈ interior S, ∀ w ∈ CE, fderiv ℝ Φ a w ∈ CF := by
  refine amann_monotoneOn_iff_gateaux_nonneg hCF_closed hS_conv hS_int hΦ_cont ?_
  intro a ha w _
  have hline_deriv : HasDerivAt (fun t : ℝ ↦ a + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a
  have hdiff_at : DifferentiableAt ℝ Φ a := hΦ_diff.differentiableAt (isOpen_interior.mem_nhds ha)
  have h0 : a + (0 : ℝ) • w = a := by simp
  have hfderiv_at : HasFDerivAt Φ (fderiv ℝ Φ a) (a + (0 : ℝ) • w) := by
    simpa only [h0] using hdiff_at.hasFDerivAt
  simpa [Function.comp_def] using hfderiv_at.comp_hasDerivAt (0 : ℝ) hline_deriv

private lemma eventually_add_smul_mem_intrinsicInterior {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {a w : E}
    (ha : a ∈ intrinsicInterior ℝ S) (hw : w ∈ (affineSpan ℝ S).direction) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), a + t • w ∈ intrinsicInterior ℝ S := by
  obtain ⟨y, hy_int, rfl⟩ := mem_intrinsicInterior.mp ha
  have hmem : ∀ t : ℝ, (y : E) + t • w ∈ affineSpan ℝ S := fun t ↦ by
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hw) y.2
  let γ : ℝ → affineSpan ℝ S := fun t ↦ ⟨(y : E) + t • w, hmem t⟩
  have hγ_cont : Continuous γ :=
    Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
  have hγ0 : γ 0 = y := Subtype.ext (by simp [γ])
  have hnhds : interior ((Subtype.val : affineSpan ℝ S → E) ⁻¹' S) ∈ 𝓝 (γ 0) := by
    rw [hγ0]
    exact isOpen_interior.mem_nhds hy_int
  filter_upwards [(hγ_cont.tendsto 0).eventually hnhds] with t ht
  exact mem_intrinsicInterior.mpr ⟨γ t, ht, rfl⟩

private lemma intrinsicInterior_eventuallyEq_self {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {a : E} (ha : a ∈ intrinsicInterior ℝ S) :
    intrinsicInterior ℝ S =ᶠ[𝓝 a] S := by
  obtain ⟨y, hy_int, rfl⟩ := mem_intrinsicInterior.mp ha
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp
    (isOpen_interior (s := (Subtype.val : affineSpan ℝ S → E) ⁻¹' S))
  have hyU : (y : E) ∈ U := by
    have : y ∈ (Subtype.val : affineSpan ℝ S → E) ⁻¹' U := by rwa [hU_eq]
    exact this
  filter_upwards [hU_open.mem_nhds hyU] with x hxU
  exact ⟨fun hx ↦ intrinsicInterior_subset hx, fun hxS ↦ by
    have hx_aff : x ∈ affineSpan ℝ S := subset_affineSpan ℝ S hxS
    have hx_int : (⟨x, hx_aff⟩ : affineSpan ℝ S) ∈
        interior ((Subtype.val : affineSpan ℝ S → E) ⁻¹' S) := by
      rw [← hU_eq]
      exact hxU
    exact mem_intrinsicInterior.mpr ⟨⟨x, hx_aff⟩, hx_int, rfl⟩⟩

/-- **Finite-dimensional refinement of Amann's monotonicity criterion**:
when `E` is finite-dimensional and `S ⊆ E` is convex, `Φ : E → F` is cone-monotone on `S` if it
is continuous on `S` and directionally differentiable with `CF`-valued derivatives along all
tangent cone directions `w ∈ CE` with `w ∈ (affineSpan ℝ S).direction` at every point of
`intrinsicInterior ℝ S`. -/
theorem amann_monotoneOn_of_intrinsicInterior {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {CE : ConvexCone ℝ E} {CF : ConvexCone ℝ F} (hCF_closed : IsClosed (CF : Set F))
    {S : Set E} (hS_conv : Convex ℝ S)
    {Φ : E → F} (hΦ_cont : ContinuousOn Φ S)
    (hΦ_dir : ∀ a ∈ intrinsicInterior ℝ S, ∀ w ∈ CE, w ∈ (affineSpan ℝ S).direction →
      ∃ D : F, D ∈ CF ∧ HasDerivAt (fun t : ℝ ↦ Φ (a + t • w)) D 0) :
    ∀ ⦃x y : E⦄, x ∈ S → y ∈ S → y - x ∈ CE → Φ y - Φ x ∈ CF := by
  intro x y hx hy hxy
  have hS_ne : S.Nonempty := ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ := Set.Nonempty.intrinsicInterior hS_conv hS_ne
  have hseg_int : ∀ z ∈ S, ∀ t ∈ Ico (0 : ℝ) 1,
      (1 - t) • x₀ + t • z ∈ intrinsicInterior ℝ S := by
    intro z hz t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using hx₀
    · have hmem_open : (1 - t) • x₀ + t • z ∈ openSegment ℝ x₀ z :=
        ⟨1 - t, t, sub_pos.mpr ht.2, ht_pos, sub_add_cancel 1 t, rfl⟩
      exact hS_conv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        hx₀ (subset_intrinsicClosure hz) hmem_open
  have hxy_dir : y - x ∈ (affineSpan ℝ S).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hy) (subset_affineSpan ℝ S hx)
  refine cone_sub_mem_of_ray_approx hCF_closed hS_conv hΦ_cont (intrinsicInterior_subset hx₀) hx hy
    ?_
  intro t ht
  let u := (1 - t) • x₀ + t • x
  let v := (1 - t) • x₀ + t • y
  have hweq : v - u = t • (y - x) := by simp only [u, v]; module
  have hw : v - u ∈ CE := by
    rw [hweq]
    exact CE.smul_mem ht.1 hxy
  have hw_dir : v - u ∈ (affineSpan ℝ S).direction := by
    rw [hweq]
    exact Submodule.smul_mem _ t hxy_dir
  have hγ_int : ∀ s ∈ Icc (0 : ℝ) 1, u + s • (v - u) ∈ intrinsicInterior ℝ S := by
    intro s hs
    have hcomb : u + s • (v - u) = (1 - t) • x₀ + t • ((1 - s) • x + s • y) := by
      simp only [u, v]; module
    rw [hcomb]
    exact hseg_int _ (hS_conv hx hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s))
      t (Ioo_subset_Ico_self ht)
  exact cone_sub_mem_of_segment_dir hCF_closed hΦ_cont
    (fun s hs ↦ intrinsicInterior_subset (hγ_int s hs))
    (fun s hs ↦ hΦ_dir _ (hγ_int s hs) (v - u) hw hw_dir)

/-- **Finite-dimensional intrinsic-interior Amann monotonicity equivalence**:
when `E` is finite-dimensional and `S ⊆ E` is convex, a continuous function `Φ : E → F` with
directional derivative `D a w` along every tangent cone direction `w ∈ CE` with
`w ∈ (affineSpan ℝ S).direction` at every `a ∈ intrinsicInterior ℝ S` is cone-monotone on `S`
if and only if `D a w ∈ CF` for all `a ∈ intrinsicInterior ℝ S` and all tangent cone directions
`w ∈ CE` with `w ∈ (affineSpan ℝ S).direction`. -/
theorem amann_monotoneOn_iff_intrinsicInterior {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {CE : ConvexCone ℝ E} {CF : ConvexCone ℝ F} (hCF_closed : IsClosed (CF : Set F))
    {S : Set E} (hS_conv : Convex ℝ S)
    {Φ : E → F} (hΦ_cont : ContinuousOn Φ S)
    {D : E → E → F}
    (hΦ_dir : ∀ a ∈ intrinsicInterior ℝ S, ∀ w ∈ CE, w ∈ (affineSpan ℝ S).direction →
      HasDerivAt (fun t : ℝ ↦ Φ (a + t • w)) (D a w) 0) :
    (∀ ⦃x y : E⦄, x ∈ S → y ∈ S → y - x ∈ CE → Φ y - Φ x ∈ CF) ↔
      ∀ a ∈ intrinsicInterior ℝ S, ∀ w ∈ CE, w ∈ (affineSpan ℝ S).direction → D a w ∈ CF := by
  constructor
  · intro hmono a ha w hw hw_dir
    have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), a + t • w ∈ S :=
      ((eventually_add_smul_mem_intrinsicInterior ha hw_dir).filter_mono nhdsWithin_le_nhds).mono
        fun _ ht ↦ intrinsicInterior_subset ht
    exact cone_deriv_mem_of_monotoneOn hCF_closed hmono (intrinsicInterior_subset ha) hw hmem
      (hΦ_dir a ha w hw hw_dir)
  · intro hderiv
    exact amann_monotoneOn_of_intrinsicInterior hCF_closed hS_conv hΦ_cont
      (fun a ha w hw hw_dir ↦ ⟨D a w, hderiv a ha w hw hw_dir, hΦ_dir a ha w hw hw_dir⟩)

/-- **Fréchet-within finite-dimensional intrinsic-interior Amann monotonicity equivalence**:
when `E` is finite-dimensional and `S ⊆ E` is convex, a function `Φ : E → F`
that is continuous on `S` and differentiable within `intrinsicInterior ℝ S` is cone-monotone on
`S` if and only if `fderivWithin ℝ Φ S a w ∈ CF` for every `a ∈ intrinsicInterior ℝ S` and every
tangent cone direction `w ∈ CE` with `w ∈ (affineSpan ℝ S).direction`. -/
theorem amann_monotoneOn_iff_fderivWithin_intrinsicInterior {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {CE : ConvexCone ℝ E} {CF : ConvexCone ℝ F} (hCF_closed : IsClosed (CF : Set F))
    {S : Set E} (hS_conv : Convex ℝ S)
    {Φ : E → F} (hΦ_cont : ContinuousOn Φ S)
    (hΦ_diff : DifferentiableOn ℝ Φ (intrinsicInterior ℝ S)) :
    (∀ ⦃x y : E⦄, x ∈ S → y ∈ S → y - x ∈ CE → Φ y - Φ x ∈ CF) ↔
      ∀ a ∈ intrinsicInterior ℝ S, ∀ w ∈ CE, w ∈ (affineSpan ℝ S).direction →
        fderivWithin ℝ Φ S a w ∈ CF := by
  refine amann_monotoneOn_iff_intrinsicInterior hCF_closed hS_conv hΦ_cont ?_
  intro a ha w _ hw_dir
  have hline_deriv : HasDerivAt (fun t : ℝ ↦ a + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add a
  have hfderiv_eq : fderivWithin ℝ Φ (intrinsicInterior ℝ S) a = fderivWithin ℝ Φ S a :=
    fderivWithin_congr_set (intrinsicInterior_eventuallyEq_self ha)
  have hfderiv : HasFDerivWithinAt Φ (fderivWithin ℝ Φ S a) (intrinsicInterior ℝ S)
      (a + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero, ← hfderiv_eq]
    exact (hΦ_diff a ha).hasFDerivWithinAt
  simpa [Function.comp_def] using
    hfderiv.comp_hasDerivAt (0 : ℝ) hline_deriv
      (eventually_add_smul_mem_intrinsicInterior ha hw_dir)

end AmannMonotonicity

end Papers.arxiv_2501_13695
