module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. T. Cavalcanti, J. M. Hoff da Silva, "A
   unified approach to spinor duals via Clifford algebras and $G_Ω$ groups", arXiv:2512.00238
   (v1), https://arxiv.org/abs/2512.00238v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.RingTheory.Idempotents
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Idempotents.Primitive.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.RingTheory.MatrixAlgebra
import TauCeti.LinearAlgebra.CliffordAlgebra.BottPeriodicity

/-!
# Algebraic Spinors and Inner Products via Clifford Algebra Idempotents

Formalization of Section 2 (`\label{formulacao}`, Definitions 2.1–2.4) of Cavalcanti and
Hoff da Silva (`arXiv:2512.00238v1`).

## Main declarations

* `Papers.arxiv_2512_00238.CliffordOneThree`: the real Clifford algebra `Cl(1,3)` built on
  `TauCeti.realCliffordForm 1 3`.
* `Papers.arxiv_2512_00238.clifford_anticomm` and
  `Papers.arxiv_2512_00238.clifford_universal_polar`: defining Clifford anticommutation
  relations and polarized universal property (Definition 2.1).
* `Papers.arxiv_2512_00238.algebraicSpinorIdeal` and
  `Papers.arxiv_2512_00238.algebraicDualSpinorIdeal`: left and right ideal spinor spaces
  `A f` and `f A` associated with an idempotent `f`, paired with the canonical corner ring
  `NonUnitalRing.corner f` / `TauCeti.cornerSubmodule ℕ f f` / `hf.Corner` (Definition 2.2).
* `Papers.arxiv_2512_00238.algebraicDualPairing`: linear action of `f A` on `A f` landing in
  `NonUnitalRing.corner f` (Definition 2.3).
* `Papers.arxiv_2512_00238.IsAntiInvolution`,
  `Papers.arxiv_2512_00238.algebraicAdjointSpinor`, and
  `Papers.arxiv_2512_00238.algebraicSpinorInner`: adjoint spinors `ψ⋆ = h α(ψ)` and
  corner-valued inner products `β(ψ, φ) = h α(ψ) φ f` (Definition 2.4).
* `Papers.arxiv_2512_00238.weylPrimitiveIdempotent` and
  `Papers.arxiv_2512_00238.weylPrimitiveIdempotent_isPrimitive`: concrete primitive idempotent
  `½ (1 + e₀)` in `Cl(1,3)` fixed by Clifford reversal, with joint non-vacuity witness
  `algebraicSpinorInner_nonvacuity`.

## Source correspondence

* Definition 2.1 (`defTEMAi`): `clifford_anticomm`, `clifford_anticomm_associated`,
  `clifford_universal`, `clifford_universal_polar`.
* Definition 2.2 (`defTEMAi`): `algebraicSpinorIdeal`, `algebraicDualSpinorIdeal`,
  `NonUnitalRing.corner`, `algebraicSpinorIdeal_eq_idealSpan`, `corner_eq_cornerSubmodule`,
  `mem_corner_iff_exists_mul_mul`, `mul_corner_mem_algebraicSpinorIdeal`,
  `corner_mul_mem_algebraicDualSpinorIdeal`, `weylPrimitiveIdempotent_isPrimitive`.
* Definition 2.3 (`defTEMAi`): `algebraicDualPairing_mem_corner`, `algebraicDualPairing_add_right`,
  `algebraicDualPairing_add_left`, `algebraicDualPairing_mul_corner_right`.
* Definition 2.4 (`defTEMAi`): `algebraicAdjointSpinor`, `algebraicSpinorInner`,
  `algebraicAdjointSpinor_mem_dualIdeal`, `algebraicSpinorInner_eq_adjoint_mul`,
  `algebraicSpinorInner_mem_corner`, `algebraicSpinorInner_mul_left`,
  `antiInvolution_algebraicSpinorInner`, `algebraicSpinorInner_nonvacuity`.
-/

public section

namespace Papers.arxiv_2512_00238

open CliffordAlgebra TauCeti
open scoped Matrix Quaternion TensorProduct

/-! ### Definition 2.1: Clifford algebras of signature `(p, q)` -/

/-- The real Clifford algebra `Cl(1,3)` of Minkowski spacetime in time-first signature
`(+,-,-,-)`. -/
abbrev CliffordOneThree : Type :=
  CliffordAlgebra (realCliffordForm 1 3)

/-- The defining Clifford anticommutation relation
`γ(v) γ(u) + γ(u) γ(v) = 2 g(v, u)` for `Cl(p,q)` in polar form. -/
theorem clifford_anticomm (p q : ℕ) (v u : Fin (p + q) → ℝ) :
    ι (realCliffordForm p q) v * ι (realCliffordForm p q) u +
      ι (realCliffordForm p q) u * ι (realCliffordForm p q) v =
    algebraMap ℝ (CliffordAlgebra (realCliffordForm p q))
      (QuadraticMap.polar (realCliffordForm p q) v u) :=
  ι_mul_ι_add_swap v u

/-- The defining Clifford anticommutation relation written directly with `2 * g(v, u)` via the
associated symmetric bilinear form `g = QuadraticMap.associated (realCliffordForm p q)`. -/
theorem clifford_anticomm_associated (p q : ℕ) (v u : Fin (p + q) → ℝ) :
    ι (realCliffordForm p q) v * ι (realCliffordForm p q) u +
      ι (realCliffordForm p q) u * ι (realCliffordForm p q) v =
    algebraMap ℝ (CliffordAlgebra (realCliffordForm p q))
      (2 * QuadraticMap.associated (realCliffordForm p q) v u) := by
  rw [clifford_anticomm]
  congr 1
  simpa [QuadraticMap.polarBilin_apply_apply, two_smul, two_mul] using
    (congrArg (fun B => B v u)
      (QuadraticMap.two_nsmul_associated ℝ (realCliffordForm p q))).symm

/-- Universal property of `Cl(p,q)` (Definition 2.1(ii)): linear maps `γ' : ℝ^{p,q} → Y`
satisfying `γ'(v)² = g(v,v) · 1` correspond bijectively to `ℝ`-algebra homomorphisms
`Cl(p,q) →ₐ[ℝ] Y`. -/
noncomputable def clifford_universal (p q : ℕ) {Y : Type*} [Ring Y] [Algebra ℝ Y] :
    { f : (Fin (p + q) → ℝ) →ₗ[ℝ] Y //
        ∀ v, f v * f v = algebraMap ℝ Y (realCliffordForm p q v) } ≃
      (CliffordAlgebra (realCliffordForm p q) →ₐ[ℝ] Y) :=
  lift (realCliffordForm p q)

@[simp]
theorem clifford_universal_apply_ι (p q : ℕ) {Y : Type*} [Ring Y] [Algebra ℝ Y]
    (f : { f : (Fin (p + q) → ℝ) →ₗ[ℝ] Y //
        ∀ v, f v * f v = algebraMap ℝ Y (realCliffordForm p q v) })
    (v : Fin (p + q) → ℝ) :
    clifford_universal p q f (ι (realCliffordForm p q) v) = f.1 v :=
  lift_ι_apply _ _ v

/-- Polarized universal property of `Cl(p,q)` (Definition 2.1(ii) verbatim): linear maps
`γ' : ℝ^{p,q} → Y` satisfying `γ'(v)γ'(u) + γ'(u)γ'(v) = 2 g(v, u) · 1` correspond bijectively
to `ℝ`-algebra homomorphisms `Cl(p,q) →ₐ[ℝ] Y`. -/
noncomputable def clifford_universal_polar (p q : ℕ) {Y : Type*} [Ring Y] [Algebra ℝ Y] :
    { f : (Fin (p + q) → ℝ) →ₗ[ℝ] Y //
        ∀ v u, f v * f u + f u * f v =
          algebraMap ℝ Y (2 * QuadraticMap.associated (realCliffordForm p q) v u) } ≃
      (CliffordAlgebra (realCliffordForm p q) →ₐ[ℝ] Y) :=
  Equiv.trans
    { toFun := fun ⟨f, hf⟩ => ⟨f, fun v => by
        have hv := hf v v
        rw [QuadraticMap.associated_eq_self_apply,
          show (2 : ℝ) * realCliffordForm p q v =
            realCliffordForm p q v + realCliffordForm p q v by ring,
          map_add] at hv
        have h2 : (2 : ℝ) • (f v * f v) =
            (2 : ℝ) • algebraMap ℝ Y (realCliffordForm p q v) := by
          simpa [two_smul] using hv
        exact smul_right_injective Y (two_ne_zero : (2 : ℝ) ≠ 0) h2⟩
      invFun := fun ⟨f, hf⟩ => ⟨f, fun v u => by
        have h1 := hf (v + u)
        have h2 := hf v
        have h3 := hf u
        rw [map_add, add_mul, mul_add, mul_add, h2, h3] at h1
        have hadd : f v * f u + f u * f v =
            algebraMap ℝ Y (QuadraticMap.polar (realCliffordForm p q) v u) := by
          rw [QuadraticMap.polar, map_sub, map_sub]
          calc
            f v * f u + f u * f v
                = (algebraMap ℝ Y (realCliffordForm p q v) + f v * f u +
                    (f u * f v + algebraMap ℝ Y (realCliffordForm p q u))) -
                    algebraMap ℝ Y (realCliffordForm p q v) -
                    algebraMap ℝ Y (realCliffordForm p q u) := by abel
            _ = algebraMap ℝ Y (realCliffordForm p q (v + u)) -
                    algebraMap ℝ Y (realCliffordForm p q v) -
                    algebraMap ℝ Y (realCliffordForm p q u) := by rw [h1]
        rw [hadd]
        congr 1
        simpa [QuadraticMap.polarBilin_apply_apply, two_smul, two_mul] using
          (congrArg (fun B => B v u)
            (QuadraticMap.two_nsmul_associated ℝ (realCliffordForm p q))).symm⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
    (clifford_universal p q)

@[simp]
theorem clifford_universal_polar_apply_ι (p q : ℕ) {Y : Type*} [Ring Y] [Algebra ℝ Y]
    (f : { f : (Fin (p + q) → ℝ) →ₗ[ℝ] Y //
        ∀ v u, f v * f u + f u * f v =
          algebraMap ℝ Y (2 * QuadraticMap.associated (realCliffordForm p q) v u) })
    (v : Fin (p + q) → ℝ) :
    clifford_universal_polar p q f (ι (realCliffordForm p q) v) = f.1 v := by
  simp [clifford_universal_polar]

/-! ### Definitions 2.2–2.4: Ideal spinor spaces, anti-involutions, and adjoint inner products -/

/-- The left ideal `A f` generated by an element `f : A`, serving as the algebraic spinor
space `S_{p,q} = Cl_{p,q} f` (Definition 2.2). -/
def algebraicSpinorIdeal {A : Type*} [Ring A] (f : A) : Submodule A A :=
  LinearMap.range (LinearMap.mulRight A f)

/-- Definition of `algebraicSpinorIdeal`. -/
theorem algebraicSpinorIdeal_def {A : Type*} [Ring A] (f : A) :
    algebraicSpinorIdeal f = LinearMap.range (LinearMap.mulRight A f) := by rfl

/-- Membership in `algebraicSpinorIdeal f` is characterized by `ψ * f = ψ` when `f` is
idempotent. -/
theorem mem_algebraicSpinorIdeal_iff {A : Type*} [Ring A] {f : A} (hf : IsIdempotentElem f)
    {ψ : A} : ψ ∈ algebraicSpinorIdeal f ↔ ψ * f = ψ := by
  constructor
  · rintro ⟨x, rfl⟩
    simp [mul_assoc, hf.eq]
  · intro h
    exact ⟨ψ, h⟩

/-- `algebraicSpinorIdeal f` coincides with the principal left ideal `Ideal.span {f}` used by
`TauCeti.IsPrimitiveIdempotent`. -/
theorem algebraicSpinorIdeal_eq_idealSpan {A : Type*} [Ring A] (f : A) :
    algebraicSpinorIdeal f = (Ideal.span {f} : Ideal A) := by
  ext ψ
  simp [algebraicSpinorIdeal, Ideal.mem_span_singleton']

/-- The right ideal `f A` generated by an element `f : A`, serving as the algebraic dual
spinor space `S⋆_{p,q} = f Cl_{p,q}` (Definition 2.2). -/
def algebraicDualSpinorIdeal {A : Type*} [Ring A] (f : A) : Set A :=
  { φ : A | ∃ x : A, f * x = φ }

/-- Definition of `algebraicDualSpinorIdeal`. -/
theorem algebraicDualSpinorIdeal_def {A : Type*} [Ring A] (f : A) :
    algebraicDualSpinorIdeal f = { φ : A | ∃ x : A, f * x = φ } := by rfl

/-- Membership in `algebraicDualSpinorIdeal f` is characterized by `f * φ = φ` when `f` is
idempotent. -/
theorem mem_algebraicDualSpinorIdeal_iff {A : Type*} [Ring A] {f : A} (hf : IsIdempotentElem f)
    {φ : A} : φ ∈ algebraicDualSpinorIdeal f ↔ f * φ = φ := by
  constructor
  · rintro ⟨x, rfl⟩
    simp [← mul_assoc, hf.eq]
  · intro h
    exact ⟨φ, h⟩

/-- The canonical corner subring `NonUnitalRing.corner f` coincides as a set with
`TauCeti.cornerSubmodule ℕ f f`. -/
theorem corner_eq_cornerSubmodule {A : Type*} [Ring A] (f : A) :
    (NonUnitalRing.corner f : Set A) = TauCeti.cornerSubmodule ℕ f f :=
  IsIdempotentElem.coe_corner_eq_cornerSubmodule (R := ℕ) f

private lemma mem_nonUnitalCorner_iff {A : Type*} [Ring A] {f : A} (hf : IsIdempotentElem f)
    {k : A} : k ∈ NonUnitalRing.corner f ↔ f * k = k ∧ k * f = k :=
  Subsemigroup.mem_corner_iff hf

/-- Membership in `NonUnitalRing.corner f` for an idempotent `f` is equivalent to having the
form `f * x * f` (Definition 2.2). -/
theorem mem_corner_iff_exists_mul_mul {A : Type*} [Ring A] {f : A} (hf : IsIdempotentElem f)
    {k : A} : k ∈ NonUnitalRing.corner f ↔ ∃ x : A, f * x * f = k := by
  constructor
  · intro hk
    rw [mem_nonUnitalCorner_iff hf] at hk
    refine ⟨k, ?_⟩
    rw [hk.1, hk.2]
  · rintro ⟨x, rfl⟩
    rw [mem_nonUnitalCorner_iff hf]
    exact ⟨by simp [← mul_assoc, hf.eq], by simp [mul_assoc, hf.eq]⟩

/-- The idempotent `f` lies in `NonUnitalRing.corner f` and coincides with the identity
`(1 : hf.Corner)` of the corner ring `hf.Corner`. -/
theorem self_mem_corner {A : Type*} [Ring A] {f : A} (hf : IsIdempotentElem f) :
    f ∈ NonUnitalRing.corner f ∧ (1 : hf.Corner).1 = f :=
  ⟨(mem_nonUnitalCorner_iff hf).mpr ⟨hf.eq, hf.eq⟩, IsIdempotentElem.Corner.val_one⟩

/-- Right multiplication by `k ∈ NonUnitalRing.corner f` lands in the algebraic spinor space
`A f` (Definition 2.2 right `𝕂`-module action). -/
theorem mul_corner_mem_algebraicSpinorIdeal {A : Type*} [Ring A] {f : A}
    (hf : IsIdempotentElem f) (ψ : A) {k : A} (hk : k ∈ NonUnitalRing.corner f) :
    ψ * k ∈ algebraicSpinorIdeal f := by
  rw [mem_nonUnitalCorner_iff hf] at hk
  rw [mem_algebraicSpinorIdeal_iff hf, mul_assoc, hk.2]

/-- Left multiplication by `k ∈ NonUnitalRing.corner f` lands in the dual spinor space `f A`
(Definition 2.2). -/
theorem corner_mul_mem_algebraicDualSpinorIdeal {A : Type*} [Ring A] {f : A}
    (hf : IsIdempotentElem f) {k : A} (hk : k ∈ NonUnitalRing.corner f) (φ : A) :
    k * φ ∈ algebraicDualSpinorIdeal f := by
  rw [mem_nonUnitalCorner_iff hf] at hk
  rw [mem_algebraicDualSpinorIdeal_iff hf, ← mul_assoc, hk.1]

/-- Natural bilinear pairing `(φ, ψ) ↦ φ * ψ` of `f A` and `A f` (Definition 2.3). -/
def algebraicDualPairing {A : Type*} [Ring A] (φ ψ : A) : A :=
  φ * ψ

/-- Definition of `algebraicDualPairing`. -/
theorem algebraicDualPairing_def {A : Type*} [Ring A] (φ ψ : A) :
    algebraicDualPairing φ ψ = φ * ψ := by rfl

/-- For `φ ∈ f A` and `ψ ∈ A f`, the pairing `φ * ψ` lands in the corner ring
`NonUnitalRing.corner f` (Definition 2.3). -/
theorem algebraicDualPairing_mem_corner {A : Type*} [Ring A] {f : A} (hf : IsIdempotentElem f)
    {φ ψ : A} (hφ : φ ∈ algebraicDualSpinorIdeal f) (hψ : ψ ∈ algebraicSpinorIdeal f) :
    algebraicDualPairing φ ψ ∈ NonUnitalRing.corner f := by
  rw [mem_algebraicDualSpinorIdeal_iff hf] at hφ
  rw [mem_algebraicSpinorIdeal_iff hf] at hψ
  rw [mem_nonUnitalCorner_iff hf]
  exact ⟨by rw [algebraicDualPairing_def, ← mul_assoc, hφ],
    by rw [algebraicDualPairing_def, mul_assoc, hψ]⟩

/-- Additivity of `algebraicDualPairing` in its right spinor argument (Definition 2.3). -/
theorem algebraicDualPairing_add_right {A : Type*} [Ring A] (φ ψ₁ ψ₂ : A) :
    algebraicDualPairing φ (ψ₁ + ψ₂) =
      algebraicDualPairing φ ψ₁ + algebraicDualPairing φ ψ₂ :=
  mul_add φ ψ₁ ψ₂

/-- Additivity of `algebraicDualPairing` in its left dual spinor argument (Definition 2.3). -/
theorem algebraicDualPairing_add_left {A : Type*} [Ring A] (φ₁ φ₂ ψ : A) :
    algebraicDualPairing (φ₁ + φ₂) ψ =
      algebraicDualPairing φ₁ ψ + algebraicDualPairing φ₂ ψ :=
  add_mul φ₁ φ₂ ψ

/-- Right `𝕂`-linearity of `algebraicDualPairing` with respect to the corner ring
action `(ψ, k) ↦ ψ * k` (Definition 2.3). -/
theorem algebraicDualPairing_mul_corner_right {A : Type*} [Ring A] (φ ψ k : A) :
    algebraicDualPairing φ (ψ * k) = algebraicDualPairing φ ψ * k := by
  rw [algebraicDualPairing_def, algebraicDualPairing_def, mul_assoc]

/-- An algebra anti-involution `α : A → A` (Definition 2.4). -/
structure IsAntiInvolution {A : Type*} [Ring A] (α : A → A) : Prop where
  /-- `α` preserves `1`. -/
  map_one : α 1 = 1
  /-- `α` is additive. -/
  map_add : ∀ x y : A, α (x + y) = α x + α y
  /-- `α` reverses multiplication. -/
  map_mul : ∀ x y : A, α (x * y) = α y * α x
  /-- `α` is an involution. -/
  involutive : ∀ x : A, α (α x) = x

/-- Any `StarRing` involution `star` satisfies `IsAntiInvolution`. -/
theorem isAntiInvolution_star {A : Type*} [Ring A] [StarRing A] :
    IsAntiInvolution (star : A → A) where
  map_one := star_one A
  map_add := star_add
  map_mul := star_mul
  involutive := star_star

/-- Clifford reversal `CliffordAlgebra.reverse` is an anti-involution on `Cl(Q)`. -/
theorem isAntiInvolution_reverse {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (Q : QuadraticForm R M) : IsAntiInvolution (reverse (Q := Q)) where
  map_one := reverse.map_one
  map_add x y := map_add _ x y
  map_mul x y := reverse.map_mul x y
  involutive := reverse_reverse

/-- The adjoint (dual) spinor `ψ⋆ = h α(ψ)` associated with an anti-involution `α` and a
Hermitian-intertwining unit `h` (Definition 2.4). -/
def algebraicAdjointSpinor {A : Type*} [Ring A] (α : A → A) (h : Aˣ) (ψ : A) : A :=
  (h : A) * α ψ

/-- Definition of `algebraicAdjointSpinor`. -/
theorem algebraicAdjointSpinor_def {A : Type*} [Ring A] (α : A → A) (h : Aˣ) (ψ : A) :
    algebraicAdjointSpinor α h ψ = (h : A) * α ψ := by rfl

/-- If `α(f) = h⁻¹ f h`, then for every `ψ ∈ A f` the adjoint spinor `ψ⋆ = h α(ψ)` lies in the
dual right ideal `f A` (Definition 2.4). -/
theorem algebraicAdjointSpinor_mem_dualIdeal {A : Type*} [Ring A] {α : A → A}
    (hα : IsAntiInvolution α) {f : A} {h : Aˣ}
    (hfh : α f = (↑h⁻¹ : A) * f * (h : A)) {ψ : A} (hψ : ψ ∈ algebraicSpinorIdeal f) :
    algebraicAdjointSpinor α h ψ ∈ algebraicDualSpinorIdeal f := by
  obtain ⟨x, rfl⟩ := hψ
  refine ⟨(h : A) * α x, ?_⟩
  calc
    f * ((h : A) * α x)
        = (f * (h : A)) * α x := (mul_assoc _ _ _).symm
    _ = ((h : A) * ((↑h⁻¹ : A) * f * (h : A))) * α x := by
          simp only [← mul_assoc, Units.mul_inv, one_mul]
    _ = (h : A) * (α f * α x) := by rw [← hfh]; simp only [mul_assoc]
    _ = (h : A) * α (x * f) := by rw [← hα.map_mul]
    _ = algebraicAdjointSpinor α h (LinearMap.mulRight A f x) := by
          simp [algebraicAdjointSpinor, LinearMap.mulRight_apply]

/-- The corner-valued inner product `β(ψ, φ) = h α(ψ) φ f` on algebraic spinors
(Definition 2.4). -/
def algebraicSpinorInner {A : Type*} [Ring A] (α : A → A) (f : A) (h : Aˣ) (ψ φ : A) : A :=
  (h : A) * α ψ * φ * f

/-- Definition of `algebraicSpinorInner`. -/
theorem algebraicSpinorInner_def {A : Type*} [Ring A] (α : A → A) (f : A) (h : Aˣ) (ψ φ : A) :
    algebraicSpinorInner α f h ψ φ = (h : A) * α ψ * φ * f := by rfl

/-- For `φ ∈ A f`, `β(ψ, φ) = ψ⋆ φ` (Definitions 2.3–2.4). -/
theorem algebraicSpinorInner_eq_adjoint_mul {A : Type*} [Ring A] (α : A → A) {f : A}
    (hf : IsIdempotentElem f) (h : Aˣ) {ψ φ : A} (hφ : φ ∈ algebraicSpinorIdeal f) :
    algebraicSpinorInner α f h ψ φ = algebraicAdjointSpinor α h ψ * φ := by
  rw [mem_algebraicSpinorIdeal_iff hf] at hφ
  rw [algebraicSpinorInner_def, algebraicAdjointSpinor_def, mul_assoc, hφ]

/-- For `ψ, φ ∈ A f`, `β(ψ, φ)` lands in the corner algebra `NonUnitalRing.corner f`
(Definition 2.4). -/
theorem algebraicSpinorInner_mem_corner {A : Type*} [Ring A] {α : A → A}
    (hα : IsAntiInvolution α) {f : A} (hf : IsIdempotentElem f) {h : Aˣ}
    (hfh : α f = (↑h⁻¹ : A) * f * (h : A)) {ψ φ : A}
    (hψ : ψ ∈ algebraicSpinorIdeal f) (hφ : φ ∈ algebraicSpinorIdeal f) :
    algebraicSpinorInner α f h ψ φ ∈ NonUnitalRing.corner f := by
  rw [algebraicSpinorInner_eq_adjoint_mul α hf h hφ]
  have hadj := algebraicAdjointSpinor_mem_dualIdeal hα hfh hψ
  rw [mem_algebraicDualSpinorIdeal_iff hf] at hadj
  rw [mem_algebraicSpinorIdeal_iff hf] at hφ
  rw [mem_nonUnitalCorner_iff hf]
  exact ⟨by rw [← mul_assoc, hadj], by rw [mul_assoc, hφ]⟩

/-- Unconditional adjoint property `β(a ψ, φ) = β(ψ, α(a) φ)` for the algebraic spinor
inner product (Definition 2.4). -/
theorem algebraicSpinorInner_mul_left {A : Type*} [Ring A] {α : A → A}
    (hα : IsAntiInvolution α) (f : A) (h : Aˣ) (a ψ φ : A) :
    algebraicSpinorInner α f h (a * ψ) φ = algebraicSpinorInner α f h ψ (α a * φ) := by
  simp only [algebraicSpinorInner_def, hα.map_mul, mul_assoc]

/-- When `h` commutes with `NonUnitalRing.corner f` and `α(h) = h`, the inner product satisfies
`α(β(ψ, φ)) = β(φ, ψ)`. -/
theorem antiInvolution_algebraicSpinorInner {A : Type*} [Ring A] {α : A → A}
    (hα : IsAntiInvolution α) {f : A} (hf : IsIdempotentElem f) {h : Aˣ}
    (hh : α (h : A) = (h : A)) (hfh : α f = (↑h⁻¹ : A) * f * (h : A))
    (hcomm : ∀ k ∈ NonUnitalRing.corner f, k * (h : A) = (h : A) * k)
    {ψ φ : A} (hψ : ψ ∈ algebraicSpinorIdeal f) (hφ : φ ∈ algebraicSpinorIdeal f) :
    α (algebraicSpinorInner α f h ψ φ) = algebraicSpinorInner α f h φ ψ := by
  have hmem : (h : A) * α φ * ψ * f ∈ NonUnitalRing.corner f :=
    algebraicSpinorInner_mem_corner hα hf hfh hφ hψ
  have hadj : f * ((h : A) * α φ) = (h : A) * α φ := by
    rw [← mem_algebraicDualSpinorIdeal_iff hf]
    exact algebraicAdjointSpinor_mem_dualIdeal hα hfh hφ
  rw [mem_algebraicSpinorIdeal_iff hf] at hψ
  rw [algebraicSpinorInner_def, algebraicSpinorInner_def, hα.map_mul, hα.map_mul, hα.map_mul,
    hα.involutive, hh, hfh]
  simp only [mul_assoc]
  calc
    (↑h⁻¹ : A) * (f * ((h : A) * (α φ * (ψ * (h : A)))))
        = (↑h⁻¹ : A) * ((f * ((h : A) * α φ)) * ((ψ * f) * (h : A))) := by
            rw [hψ]
            simp only [mul_assoc]
    _ = (↑h⁻¹ : A) * (((h : A) * α φ) * ((ψ * f) * (h : A))) := by rw [hadj]
    _ = (↑h⁻¹ : A) * ((((h : A) * α φ * ψ * f) * (h : A))) := by simp only [mul_assoc]
    _ = (↑h⁻¹ : A) * ((h : A) * ((h : A) * α φ * ψ * f)) := by rw [hcomm _ hmem]
    _ = (h : A) * (α φ * (ψ * f)) := by
          simp only [← mul_assoc, Units.inv_mul, one_mul]

/-! ### Non-trivial idempotent and Definition 2.4 joint non-vacuity witness in `Cl(1,3)` -/

/-- A concrete nontrivial primitive idempotent `f = ½ (1 + e₀)` in `Cl(1,3)`. -/
noncomputable def weylPrimitiveIdempotent : CliffordOneThree :=
  (1 / 2 : ℝ) • (1 + ι (realCliffordForm 1 3) (Pi.single 0 1))

/-- Definition of `weylPrimitiveIdempotent`. -/
theorem weylPrimitiveIdempotent_def :
    weylPrimitiveIdempotent = (1 / 2 : ℝ) • (1 + ι (realCliffordForm 1 3) (Pi.single 0 1)) := by
  rfl

/-- `weylPrimitiveIdempotent` satisfies `f² = f`. -/
theorem weylPrimitiveIdempotent_mul_self :
    IsIdempotentElem weylPrimitiveIdempotent := by
  have he₀ :
      ι (realCliffordForm 1 3) (Pi.single 0 1) * ι (realCliffordForm 1 3) (Pi.single 0 1) = 1 := by
    rw [ι_sq_scalar, realCliffordForm_apply_single, realCliffordWeight_of_lt (by decide), one_pow,
      mul_one, map_one]
  rw [IsIdempotentElem]
  simp only [weylPrimitiveIdempotent, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, he₀]
  module

/-- `weylPrimitiveIdempotent` is fixed by Clifford reversal (`h = 1`). -/
theorem reverse_weylPrimitiveIdempotent :
    reverse weylPrimitiveIdempotent = weylPrimitiveIdempotent := by
  simp [weylPrimitiveIdempotent]

/-- `weylPrimitiveIdempotent` is neither `0` nor `1`. -/
theorem weylPrimitiveIdempotent_ne_zero_and_ne_one :
    weylPrimitiveIdempotent ≠ 0 ∧ weylPrimitiveIdempotent ≠ 1 := by
  have he₀_ne : ι (realCliffordForm 1 3) (Pi.single 0 1) ≠ 1 := by
    intro h
    have hinv := congrArg (involute (Q := realCliffordForm 1 3)) h
    rw [involute_ι, map_one, h] at hinv
    have h2 : (2 : ℝ) • (1 : CliffordOneThree) = 0 := by
      have : (1 : CliffordOneThree) + (-1 : CliffordOneThree) = 0 := add_neg_cancel 1
      rw [hinv] at this
      simpa [two_smul] using this
    have h1 : (1 : CliffordOneThree) = 0 := by
      have := congrArg ((1 / 2 : ℝ) • ·) h2
      simp [smul_smul] at this
    exact one_ne_zero h1
  have he₀_ne_neg : ι (realCliffordForm 1 3) (Pi.single 0 1) ≠ -1 := by
    intro h
    have hinv := congrArg (involute (Q := realCliffordForm 1 3)) h
    rw [involute_ι, map_neg, map_one, neg_inj] at hinv
    exact he₀_ne hinv
  refine ⟨?_, ?_⟩
  · intro h
    have h' : (1 : CliffordOneThree) + ι (realCliffordForm 1 3) (Pi.single 0 1) = 0 := by
      have := congrArg ((2 : ℝ) • ·) h
      simpa [weylPrimitiveIdempotent, smul_smul] using this
    exact he₀_ne_neg (eq_neg_of_add_eq_zero_right h')
  · intro h
    have h' : (1 : CliffordOneThree) + ι (realCliffordForm 1 3) (Pi.single 0 1) =
        (2 : ℝ) • (1 : CliffordOneThree) := by
      have := congrArg ((2 : ℝ) • ·) h
      simpa [weylPrimitiveIdempotent, smul_smul] using this
    apply he₀_ne
    calc ι (realCliffordForm 1 3) (Pi.single 0 1)
        = ((1 : CliffordOneThree) + ι (realCliffordForm 1 3) (Pi.single 0 1)) - 1 := by abel
      _ = (2 : ℝ) • (1 : CliffordOneThree) - 1 := by rw [h']
      _ = 1 := by simp [two_smul]

/-- `weylPrimitiveIdempotent` is a primitive idempotent of `Cl(1,3)` (Definition 2.2):
via `Cl(1,3) ≃ₐ[ℝ] M_2(ℍ)`, `½ (1 + e₀)` maps to `diag(1, 0)` over the division ring `ℍ`. -/
theorem weylPrimitiveIdempotent_isPrimitive :
    IsPrimitiveIdempotent weylPrimitiveIdempotent := by
  let equivH : CliffordOneThree ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
    (realCliffordBottEquiv 0 2).trans <|
      (Algebra.TensorProduct.congr realCliffordZeroTwoEquivQuaternion
        (AlgEquiv.refl : Matrix (Fin 2) (Fin 2) ℝ ≃ₐ[ℝ] _)).trans <|
        (matrixEquivTensor (Fin 2) ℝ ℍ[ℝ]).symm
  let E : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
    Matrix.of fun i j => if i = 0 ∧ j = 0 then (1 : ℍ[ℝ]) else 0
  have he0_img : equivH (ι (realCliffordForm 1 3) (Pi.single 0 1)) =
      Matrix.of fun i j =>
        if i = 0 ∧ j = 0 then (1 : ℍ[ℝ]) else if i = 1 ∧ j = 1 then (-1 : ℍ[ℝ]) else 0 := by
    have hsplit1 : (realBottSplitIsometry 0 2 (Pi.single 0 (1 : ℝ))).1 = 0 := by
      ext k
      have hk : k = Fin.natAdd 0 k := Fin.ext (zero_add _).symm
      rw [hk, realBottSplitIsometry_fst_neg 0 2 (Pi.single 0 1) k]
      fin_cases k <;> simp [Fin.natAdd]
    have hsplit20 : (realBottSplitIsometry 0 2 (Pi.single 0 (1 : ℝ))).2 0 = 1 := by
      rw [realBottSplitIsometry_snd_zero]
      simp
    have hsplit21 : (realBottSplitIsometry 0 2 (Pi.single 0 (1 : ℝ))).2 1 = 0 := by
      rw [realBottSplitIsometry_snd_one]
      simp
    simp only [equivH, AlgEquiv.trans_apply, realCliffordBottEquiv_ι, hsplit1, map_zero,
      TensorProduct.zero_tmul, zero_add, hsplit20, hsplit21, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, map_one]
    have hrefl : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
        ((AlgEquiv.refl : Matrix (Fin 2) (Fin 2) ℝ ≃ₐ[ℝ] _) :
          Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] _) M = M := fun _ => rfl
    rw [hrefl, matrixEquivTensor_apply_symm]
    ext1 i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
  have himg : equivH weylPrimitiveIdempotent = E := by
    rw [weylPrimitiveIdempotent_def, map_smul, map_add, map_one, he0_img]
    ext1 i j
    fin_cases i <;> fin_cases j <;> simp [E]
    module
  have hE_idem : IsIdempotentElem E := by
    rw [IsIdempotentElem]
    ext1 i j
    fin_cases i <;> fin_cases j <;> simp [E, Matrix.mul_apply]
  have hE_ne : E ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [E] at h00
  have hE_prim : IsPrimitiveIdempotent E := by
    refine isPrimitiveIdempotent_of_eq_zero_or_eq hE_idem hE_ne ?_
    intro F hF hEF hFE
    have h01 : F 0 1 = 0 := by
      have := congrFun (congrFun hFE 0) 1
      simpa [E, Matrix.mul_apply, Fin.sum_univ_two] using this.symm
    have h10 : F 1 0 = 0 := by
      have := congrFun (congrFun hEF 1) 0
      simpa [E, Matrix.mul_apply, Fin.sum_univ_two] using this.symm
    have h11 : F 1 1 = 0 := by
      have := congrFun (congrFun hEF 1) 1
      simpa [E, Matrix.mul_apply, Fin.sum_univ_two] using this.symm
    have h00_sq : F 0 0 * F 0 0 = F 0 0 := by
      have := congrFun (congrFun hF 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] using this
    have h00' : F 0 0 * (F 0 0 - 1) = 0 := by
      rw [mul_sub, mul_one, h00_sq, sub_self]
    rcases mul_eq_zero.mp h00' with h0 | h1'
    · left
      ext1 i j
      fin_cases i <;> fin_cases j <;> simp [h0, h01, h10, h11]
    · have h1 : F 0 0 = 1 := sub_eq_zero.mp h1'
      right
      ext1 i j
      fin_cases i <;> fin_cases j <;> simp [E, h1, h01, h10, h11]
  rw [← himg] at hE_prim
  exact hE_prim.of_map equivH.toRingEquiv equivH.injective

/-- Joint non-vacuity of Definition 2.4 (`antiInvolution_algebraicSpinorInner`) on `Cl(1,3)`
with primitive idempotent `f = weylPrimitiveIdempotent`, nontrivial intertwining unit `h = e₀ ≠ 1`,
`α = reverse`, and nonzero spinor `ψ = e₁ * f`. -/
theorem algebraicSpinorInner_nonvacuity :
    ∃ (f : CliffordOneThree) (h : CliffordOneThreeˣ) (ψ : CliffordOneThree),
      IsPrimitiveIdempotent f ∧ f ≠ 0 ∧ f ≠ 1 ∧ IsIdempotentElem f ∧ (h : CliffordOneThree) ≠ 1 ∧
      reverse (h : CliffordOneThree) = (h : CliffordOneThree) ∧
      reverse f = (↑h⁻¹ : CliffordOneThree) * f * (h : CliffordOneThree) ∧
      (∀ k ∈ NonUnitalRing.corner f, k * (h : CliffordOneThree) = (h : CliffordOneThree) * k) ∧
      ψ ∈ algebraicSpinorIdeal f ∧ ψ ≠ 0 ∧
      algebraicSpinorInner (reverse (Q := realCliffordForm 1 3)) f h ψ ψ ≠ 0 := by
  let e0 : CliffordOneThree := ι (realCliffordForm 1 3) (Pi.single 0 1)
  let e1 : CliffordOneThree := ι (realCliffordForm 1 3) (Pi.single 1 1)
  have he0_sq : e0 * e0 = 1 := by
    rw [ι_sq_scalar, realCliffordForm_apply_single, realCliffordWeight_of_lt (by decide), one_pow,
      mul_one, map_one]
  have he1_sq : e1 * e1 = -1 := by
    rw [ι_sq_scalar, realCliffordForm_apply_single, realCliffordWeight_of_le (by decide), one_pow,
      mul_one, map_neg, map_one]
  let h : CliffordOneThreeˣ := ⟨e0, e0, he0_sq, he0_sq⟩
  have he0_ne1 : e0 ≠ 1 := by
    intro h1
    have hinv := congrArg (involute (Q := realCliffordForm 1 3)) h1
    rw [involute_ι, map_one] at hinv
    change -e0 = 1 at hinv
    rw [h1] at hinv
    have h2 : (2 : ℝ) • (1 : CliffordOneThree) = 0 := by
      have : (1 : CliffordOneThree) + (-1 : CliffordOneThree) = 0 := add_neg_cancel 1
      rw [hinv] at this
      simpa [two_smul] using this
    have := congrArg ((1 / 2 : ℝ) • ·) h2
    simp [smul_smul] at this
  have hfe0 : weylPrimitiveIdempotent * e0 = weylPrimitiveIdempotent := by
    rw [weylPrimitiveIdempotent_def, smul_mul_assoc, add_mul, one_mul]
    change (1 / 2 : ℝ) • (e0 + e0 * e0) = (1 / 2 : ℝ) • (1 + e0)
    rw [he0_sq, add_comm e0 1]
  have he0f : e0 * weylPrimitiveIdempotent = weylPrimitiveIdempotent := by
    rw [weylPrimitiveIdempotent_def, mul_smul_comm, mul_add, mul_one]
    change (1 / 2 : ℝ) • (e0 + e0 * e0) = (1 / 2 : ℝ) • (1 + e0)
    rw [he0_sq, add_comm e0 1]
  let ψ : CliffordOneThree := e1 * weylPrimitiveIdempotent
  have hψ_mem : ψ ∈ algebraicSpinorIdeal weylPrimitiveIdempotent := ⟨e1, rfl⟩
  have hψ_ne : ψ ≠ 0 := by
    intro hz
    have := congrArg (fun x => e1 * x) hz
    simp only [ψ, ← mul_assoc, he1_sq, neg_one_mul, mul_zero, neg_eq_zero] at this
    exact weylPrimitiveIdempotent_ne_zero_and_ne_one.1 this
  have hinner_eq :
      algebraicSpinorInner (reverse (Q := realCliffordForm 1 3)) weylPrimitiveIdempotent h ψ ψ =
        -weylPrimitiveIdempotent := by
    have he1f_rev : reverse (e1 * weylPrimitiveIdempotent) =
        weylPrimitiveIdempotent * e1 := by
      rw [reverse.map_mul, reverse_weylPrimitiveIdempotent, reverse_ι]
    rw [algebraicSpinorInner_def, show (h : CliffordOneThree) = e0 from rfl, he1f_rev]
    calc
      e0 * (weylPrimitiveIdempotent * e1) * (e1 * weylPrimitiveIdempotent) *
          weylPrimitiveIdempotent
          = (e0 * weylPrimitiveIdempotent) * (e1 * e1) *
              (weylPrimitiveIdempotent * weylPrimitiveIdempotent) := by simp only [mul_assoc]
      _ = weylPrimitiveIdempotent * (-1) * weylPrimitiveIdempotent := by
            rw [he0f, he1_sq, weylPrimitiveIdempotent_mul_self.eq]
      _ = -(weylPrimitiveIdempotent * weylPrimitiveIdempotent) := by simp
      _ = -weylPrimitiveIdempotent := by rw [weylPrimitiveIdempotent_mul_self.eq]
  refine ⟨weylPrimitiveIdempotent, h, ψ,
    weylPrimitiveIdempotent_isPrimitive,
    weylPrimitiveIdempotent_ne_zero_and_ne_one.1,
    weylPrimitiveIdempotent_ne_zero_and_ne_one.2,
    weylPrimitiveIdempotent_mul_self, he0_ne1, reverse_ι _, ?_, ?_, hψ_mem, hψ_ne, ?_⟩
  · rw [reverse_weylPrimitiveIdempotent]
    change weylPrimitiveIdempotent = e0 * weylPrimitiveIdempotent * e0
    rw [mul_assoc, hfe0, he0f]
  · intro k hk
    rw [mem_nonUnitalCorner_iff weylPrimitiveIdempotent_mul_self] at hk
    calc
      k * (h : CliffordOneThree)
          = (k * weylPrimitiveIdempotent) * e0 := by rw [hk.2]
      _ = k * (weylPrimitiveIdempotent * e0) := mul_assoc _ _ _
      _ = k * weylPrimitiveIdempotent := by rw [hfe0]
      _ = k := hk.2
      _ = weylPrimitiveIdempotent * k := hk.1.symm
      _ = (e0 * weylPrimitiveIdempotent) * k := by rw [he0f]
      _ = (h : CliffordOneThree) * (weylPrimitiveIdempotent * k) := by rw [mul_assoc]
      _ = (h : CliffordOneThree) * k := by rw [hk.1]
  · rw [hinner_eq, neg_ne_zero]
    exact weylPrimitiveIdempotent_ne_zero_and_ne_one.1

end Papers.arxiv_2512_00238
