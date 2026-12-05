module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Nourou Issa, "A note on representations
   of Lie-Yamaguti algebras induced by left Leibniz algebras", arXiv:2501.16163,
   https://arxiv.org/abs/2501.16163. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16163.InducedRep

/-!
# Equivalence of Induced Representations and Examples

Formalization of the remainder of Section 2 (Definitions 2.7–2.8 and Theorem 2.9) and all of
Section 3 (Examples 3.1–3.3) of A. Nourou Issa, *A note on representations of Lie-Yamaguti
algebras induced by left Leibniz algebras* (`arXiv:2501.16163`), together with concrete
characteristic-zero non-vacuity witnesses.

Working over an arbitrary commutative ring `R` (generalizing the paper's characteristic-zero
field assumption), we prove:

1. **Equivalence preservation (Definitions 2.7–2.8, Theorem 2.9)**: morphisms and equivalences
   of left Leibniz representations `LeibnizBimodule.Hom`/`LeibnizBimodule.Equiv` induce
   morphisms and equivalences `LieYamaguti.Representation.Hom`/`Equiv` of the associated
   Lie-Yamaguti representations on the same underlying `R`-linear maps, functorially.
2. **Adjoint representation (Example 3.1)**: the induced Lie-Yamaguti representation of the
   adjoint left Leibniz representation `LeibnizBimodule.adjoint R L` is identically the adjoint
   representation `LieYamaguti.Representation.adjoint (associatedLY R L)`.
3. **Dual representation (Example 3.2)**: the induced Lie-Yamaguti representation of the
   Tang–Sheng dual representation `(V*, l*, -l* - r*)` satisfies
   `ρ(x) = 2 l*(x) + r*(x) = l*(x) - r₀*(x)` and
   `θ(x, y) = -(-l*(y) - r*(y)) ∘ₗ (-l*(x) - r*(x)) = -r₀*(y) ∘ₗ r₀*(x)` for
   `r₀(z) = -l(z) - r(z)`.
4. **Irreducible, antisymmetric, and symmetric representations (Example 3.3)**: for an
   antisymmetric representation, `ρ(x) = l(x)` and `θ(x, y) = 0`; for a symmetric
   representation, `ρ(x) = 2 l(x)` and `θ(x, y) = -(l(y) ∘ₗ l(x))`; and every irreducible
   Leibniz bimodule falls into one of these two branches.
5. **Intended-domain witnesses**: over every characteristic-zero field `K`, the 3-dimensional
   non-Lie left Leibniz algebra `LieYamaguti.ThreeDimLeibniz K` yields nontrivial witnesses for
   the adjoint induced representation, the dual induced representation, and both irreducible
   branches.

## Main declarations

- `Papers.arxiv_2501_16163.leibnizEquiv_iff_operator_intertwining`,
  `Papers.arxiv_2501_16163.lyRepEquiv_iff_operator_intertwining`: exact operator-composition
  characterizations of Definitions 2.7 and 2.8.
- `Papers.arxiv_2501_16163.inducedHom`, `Papers.arxiv_2501_16163.inducedEquiv`,
  `Papers.arxiv_2501_16163.nonempty_inducedEquiv`: functoriality and equivalence
  preservation (Theorem 2.9).
- `Papers.arxiv_2501_16163.inducedRepresentation_adjoint`: Example 3.1.
- `Papers.arxiv_2501_16163.dualAuxRightOp`, `Papers.arxiv_2501_16163.dualAuxRightOpStar`,
  `Papers.arxiv_2501_16163.inducedRepresentation_dual_rho`,
  `Papers.arxiv_2501_16163.inducedRepresentation_dual_theta`,
  `Papers.arxiv_2501_16163.inducedRepresentation_dual_rho_eq_aux`,
  `Papers.arxiv_2501_16163.inducedRepresentation_dual_theta_eq_aux`: Example 3.2.
- `Papers.arxiv_2501_16163.inducedRepresentation_rho_of_isAntisymmetric`,
  `Papers.arxiv_2501_16163.inducedRepresentation_theta_of_isAntisymmetric`,
  `Papers.arxiv_2501_16163.inducedRepresentation_rho_of_isSymmetric`,
  `Papers.arxiv_2501_16163.inducedRepresentation_theta_of_isSymmetric`,
  `Papers.arxiv_2501_16163.inducedRepresentation_of_isIrreducible`: Example 3.3.
- `Papers.arxiv_2501_16163.exists_nontrivial_induced_adjoint`,
  `Papers.arxiv_2501_16163.exists_nontrivial_induced_dual`,
  `Papers.arxiv_2501_16163.exists_nontrivial_induced_irreducible_branches`: concrete
  characteristic-zero non-vacuity witnesses.

## Source correspondence

`main.tex` (`arXiv:2501.16163`):
- Definition 2.7 (`main.tex:354-356`): `LeibnizBimodule.Equiv`,
  `leibnizEquiv_iff_operator_intertwining`.
- Definition 2.8 (`main.tex:362-364`): `LieYamaguti.Representation.Equiv`,
  `lyRepEquiv_iff_operator_intertwining`.
- Theorem 2.9 (`main.tex:370-390`): `inducedHom`, `inducedEquiv`, `nonempty_inducedEquiv`.
- Example 3.1 (`main.tex:397-404`): `inducedRepresentation_adjoint`,
  `inducedRepresentation_adjoint_rho`, `inducedRepresentation_adjoint_theta`,
  `inducedRepresentation_adjoint_derivOp`.
- Example 3.2 (`main.tex:406-410`): `dualAuxRightOp`, `dualAuxRightOpStar`,
  `dualAuxRightOpStar_eq`, `rightOp_dualRepresentation_eq_aux`,
  `inducedRepresentation_dual_rho`, `inducedRepresentation_dual_theta`,
  `inducedRepresentation_dual_rho_eq_aux`, `inducedRepresentation_dual_theta_eq_aux`,
  `inducedRepresentation_dual_derivOp`.
- Example 3.3 (`main.tex:412-423`): `inducedRepresentation_rho_of_isAntisymmetric`,
  `inducedRepresentation_theta_of_isAntisymmetric`,
  `inducedRepresentation_rho_of_isSymmetric`,
  `inducedRepresentation_theta_of_isSymmetric`,
  `inducedRepresentation_of_isIrreducible`.

## Formalization Notes

None.
-/

public section

universe u v w w₁ w₂ w₃

namespace Papers.arxiv_2501_16163

open LeftLeibnizAlgebra LeibnizBimodule LieYamaguti

/-! ### 1. Equivalent representations and functoriality (Def. 2.7–2.8, Theorem 2.9) -/

section Equivalence

variable {R : Type u} {L : Type v} {V₁ : Type w₁} {V₂ : Type w₂} {V₃ : Type w₃}
variable [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
variable [AddCommGroup V₃] [Module R V₃]
variable {B₁ : LeibnizBimodule R L V₁} {B₂ : LeibnizBimodule R L V₂}
variable {B₃ : LeibnizBimodule R L V₃}

/-- Characterization of equivalence of left Leibniz representations in operator-composition form:
a linear isomorphism `ψ : V₁ ≃ₗ[R] V₂` underlies a `LeibnizBimodule.Equiv B₁ B₂` iff
`ψ ∘ₗ l₁(x) = l₂(x) ∘ₗ ψ` and `ψ ∘ₗ r₁(x) = r₂(x) ∘ₗ ψ` for all `x ∈ L`. -/
theorem leibnizEquiv_iff_operator_intertwining (ψ : V₁ ≃ₗ[R] V₂) :
    (∃ e : LeibnizBimodule.Equiv B₁ B₂, (e : V₁ ≃ₗ[R] V₂) = ψ) ↔
      (∀ x : L, ψ.toLinearMap ∘ₗ leftOp B₁ x = leftOp B₂ x ∘ₗ ψ.toLinearMap) ∧
      (∀ x : L, ψ.toLinearMap ∘ₗ rightOp B₁ x = rightOp B₂ x ∘ₗ ψ.toLinearMap) := by
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · ext v
      simp only [LinearMap.comp_apply, leftOp_apply, LinearEquiv.coe_coe,
        LeibnizBimodule.Equiv.coe_toLinearEquiv, e.map_lact]
    · ext v
      simp only [LinearMap.comp_apply, rightOp_apply, LinearEquiv.coe_coe,
        LeibnizBimodule.Equiv.coe_toLinearEquiv, e.map_ract]
  · rintro ⟨hl, hr⟩
    refine ⟨⟨ψ, fun x v ↦ ?_, fun v x ↦ ?_⟩, rfl⟩
    · change ψ (B₁.lact x v) = B₂.lact x (ψ v)
      simpa only [LinearMap.comp_apply, leftOp_apply, LinearEquiv.coe_coe] using
        DFunLike.congr_fun (hl x) v
    · change ψ (B₁.ract v x) = B₂.ract (ψ v) x
      simpa only [LinearMap.comp_apply, rightOp_apply, LinearEquiv.coe_coe] using
        DFunLike.congr_fun (hr x) v

/-- Characterization of equivalence of Lie-Yamaguti representations in operator-composition form:
a linear isomorphism `ψ : V₁ ≃ₗ[R] V₂` underlies a `LieYamaguti.Representation.Equiv rep₁ rep₂`
iff `ψ ∘ₗ ρ₁(x) = ρ₂(x) ∘ₗ ψ` and `ψ ∘ₗ θ₁(x, y) = θ₂(x, y) ∘ₗ ψ` for all `x, y`. -/
theorem lyRepEquiv_iff_operator_intertwining {G : Type v} [AddCommGroup G] [Module R G]
    {LY : LieYamaguti.Algebra R G} {rep₁ : LieYamaguti.Representation LY V₁}
    {rep₂ : LieYamaguti.Representation LY V₂} (ψ : V₁ ≃ₗ[R] V₂) :
    (∃ e : LieYamaguti.Representation.Equiv rep₁ rep₂, (e : V₁ ≃ₗ[R] V₂) = ψ) ↔
      (∀ x : G, ψ.toLinearMap ∘ₗ rep₁.rho x = rep₂.rho x ∘ₗ ψ.toLinearMap) ∧
      (∀ x y : G, ψ.toLinearMap ∘ₗ rep₁.theta x y = rep₂.theta x y ∘ₗ ψ.toLinearMap) := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.toLinearMap_comp_rho, e.toLinearMap_comp_theta⟩
  · rintro ⟨hρ, hθ⟩
    refine ⟨⟨ψ, fun x v ↦ DFunLike.congr_fun (hρ x) v,
      fun x y v ↦ DFunLike.congr_fun (hθ x y) v⟩, rfl⟩

/-- Every morphism of left Leibniz representations induces a morphism of the associated
Lie-Yamaguti representations on the same underlying `R`-linear map. -/
def inducedHom (f : LeibnizBimodule.Hom B₁ B₂) :
    LieYamaguti.Representation.Hom (inducedRepresentation B₁) (inducedRepresentation B₂) where
  toLinearMap := f.toLinearMap
  map_rho' x v := by
    change f ((inducedRepresentation B₁).rho x v) = (inducedRepresentation B₂).rho x (f v)
    simp only [inducedRepresentation_rho_apply, LinearMap.sub_apply, leftOp_apply, rightOp_apply,
      map_sub, f.map_lact, f.map_ract]
  map_theta' x y v := by
    change f ((inducedRepresentation B₁).theta x y v) = (inducedRepresentation B₂).theta x y (f v)
    simp only [inducedRepresentation_theta_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      rightOp_apply, map_neg, f.map_ract]

/-- Evaluating `inducedHom f` at `v` yields `f v`. -/
@[simp] theorem inducedHom_apply (f : LeibnizBimodule.Hom B₁ B₂) (v : V₁) :
    inducedHom f v = f v := by rfl

/-- `inducedHom` maps `LeibnizBimodule.Hom.id` to `LieYamaguti.Representation.Hom.id`. -/
@[simp] theorem inducedHom_id :
    inducedHom (LeibnizBimodule.Hom.id : LeibnizBimodule.Hom B₁ B₁) =
      LieYamaguti.Representation.Hom.id := by
  ext v; simp [LeibnizBimodule.Hom.id_apply, LieYamaguti.Representation.Hom.id_apply]

/-- `inducedHom` preserves composition of morphisms. -/
@[simp] theorem inducedHom_comp (f : LeibnizBimodule.Hom B₂ B₃) (g : LeibnizBimodule.Hom B₁ B₂) :
    inducedHom (f.comp g) = (inducedHom f).comp (inducedHom g) := by
  ext v; simp [LeibnizBimodule.Hom.comp_apply, LieYamaguti.Representation.Hom.comp_apply]

/-- Equivalent left representations of a left Leibniz algebra `L` induce equivalent representations
of the associated Kinyon–Weinstein Lie-Yamaguti algebra `associatedLY R L`, witnessed by the same
underlying `R`-linear isomorphism. -/
def inducedEquiv (e : LeibnizBimodule.Equiv B₁ B₂) :
    LieYamaguti.Representation.Equiv (inducedRepresentation B₁) (inducedRepresentation B₂) where
  toLinearEquiv := e.toLinearEquiv
  map_rho' x v := by
    change e ((inducedRepresentation B₁).rho x v) = (inducedRepresentation B₂).rho x (e v)
    simp only [inducedRepresentation_rho_apply, LinearMap.sub_apply, leftOp_apply, rightOp_apply,
      map_sub, e.map_lact, e.map_ract]
  map_theta' x y v := by
    change e ((inducedRepresentation B₁).theta x y v) = (inducedRepresentation B₂).theta x y (e v)
    simp only [inducedRepresentation_theta_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      rightOp_apply, map_neg, e.map_ract]

/-- Evaluating `inducedEquiv e` at `v` yields `e v`. -/
@[simp] theorem inducedEquiv_apply (e : LeibnizBimodule.Equiv B₁ B₂) (v : V₁) :
    inducedEquiv e v = e v := by rfl

/-- The underlying `Representation.Hom` of `inducedEquiv e` is `inducedHom e.toHom`. -/
@[simp] theorem inducedEquiv_toHom (e : LeibnizBimodule.Equiv B₁ B₂) :
    (inducedEquiv e).toHom = inducedHom e.toHom := by
  ext v; simp [LieYamaguti.Representation.Equiv.toHom_apply, LeibnizBimodule.Equiv.toHom_apply]

/-- `inducedEquiv` sends `LeibnizBimodule.Equiv.refl` to `LieYamaguti.Representation.Equiv.refl`. -/
@[simp] theorem inducedEquiv_refl :
    inducedEquiv (LeibnizBimodule.Equiv.refl : LeibnizBimodule.Equiv B₁ B₁) =
      LieYamaguti.Representation.Equiv.refl := by
  ext v; simp

/-- `inducedEquiv` commutes with inversion. -/
@[simp] theorem inducedEquiv_symm (e : LeibnizBimodule.Equiv B₁ B₂) :
    inducedEquiv e.symm = (inducedEquiv e).symm := by
  ext v
  apply (inducedEquiv e).toLinearEquiv.injective
  change (inducedEquiv e) (inducedEquiv e.symm v) = (inducedEquiv e) ((inducedEquiv e).symm v)
  simp

/-- `inducedEquiv` preserves transitivity of equivalences. -/
@[simp] theorem inducedEquiv_trans (e₁ : LeibnizBimodule.Equiv B₁ B₂)
    (e₂ : LeibnizBimodule.Equiv B₂ B₃) :
    inducedEquiv (e₁.trans e₂) = (inducedEquiv e₁).trans (inducedEquiv e₂) := by
  ext v; simp

/-- Propositional form of equivalence preservation: if two left Leibniz representations are
equivalent, then their induced Lie-Yamaguti representations are equivalent. -/
theorem nonempty_inducedEquiv (h : Nonempty (LeibnizBimodule.Equiv B₁ B₂)) :
    Nonempty (LieYamaguti.Representation.Equiv (inducedRepresentation B₁)
      (inducedRepresentation B₂)) :=
  h.map inducedEquiv

end Equivalence

/-! ### 2. Examples of induced Lie-Yamaguti representations (Examples 3.1–3.3) -/

section Examples

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable [AddCommGroup V] [Module R V]

/-! #### Example 3.1: Adjoint representation -/

/-- The `ρ` map induced by the adjoint left Leibniz representation is `L_x - R_x`. -/
theorem inducedRepresentation_adjoint_rho (x : L) :
    (inducedRepresentation (LeibnizBimodule.adjoint R L)).rho x =
      leftOp (LeibnizBimodule.adjoint R L) x - rightOp (LeibnizBimodule.adjoint R L) x :=
  inducedRepresentation_rho_apply (LeibnizBimodule.adjoint R L) x

/-- The `θ` map induced by the adjoint left Leibniz representation is `-(R_y ∘ₗ R_x)`. -/
theorem inducedRepresentation_adjoint_theta (x y : L) :
    (inducedRepresentation (LeibnizBimodule.adjoint R L)).theta x y =
      -(rightOp (LeibnizBimodule.adjoint R L) y ∘ₗ rightOp (LeibnizBimodule.adjoint R L) x) :=
  inducedRepresentation_theta_apply (LeibnizBimodule.adjoint R L) x y

/-- The `D` map induced by the adjoint left Leibniz representation is `-L_{⁅x, y⁆}`. -/
theorem inducedRepresentation_adjoint_derivOp (x y : L) :
    (inducedRepresentation (LeibnizBimodule.adjoint R L)).derivOp x y =
      -(leftOp (LeibnizBimodule.adjoint R L) ⁅x, y⁆) :=
  inducedRepresentation_derivOp_apply (LeibnizBimodule.adjoint R L) x y

/-- The Lie-Yamaguti representation induced by the adjoint representation of a left Leibniz algebra
`L` is identically the adjoint representation of the associated Lie-Yamaguti algebra
`associatedLY R L`. -/
theorem inducedRepresentation_adjoint :
    inducedRepresentation (LeibnizBimodule.adjoint R L) =
      LieYamaguti.Representation.adjoint (associatedLY R L) := by
  apply LieYamaguti.Representation.ext
  · ext x y
    simp only [inducedRepresentation_rho_apply, LinearMap.sub_apply, leftOp_adjoint_apply,
      rightOp_adjoint_apply, LieYamaguti.Representation.adjoint_rho_apply,
      associatedLY_bracket_apply]
  · ext x y z
    simp only [inducedRepresentation_theta_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      rightOp_adjoint_apply, LieYamaguti.Representation.adjoint_theta_apply,
      associatedLY_triple_apply]

/-! #### Example 3.2: Dual representation -/

/-- Auxiliary right-operator combination `r₀(z) = -l(z) - r(z)` associated to a Leibniz bimodule
`B`, used to express the dual representation as `(V*, l*, r₀*)`. -/
def dualAuxRightOp (B : LeibnizBimodule R L V) : L →ₗ[R] Module.End R V :=
  -leftOp B - rightOp B

/-- Definitional formula for `dualAuxRightOp`. -/
theorem dualAuxRightOp_def (B : LeibnizBimodule R L V) :
    dualAuxRightOp B = -leftOp B - rightOp B := by rfl

/-- Evaluation formula `dualAuxRightOp B z v = -B.lact z v - B.ract v z`. -/
@[simp] theorem dualAuxRightOp_apply (B : LeibnizBimodule R L V) (z : L) (v : V) :
    dualAuxRightOp B z v = -B.lact z v - B.ract v z := by
  rw [dualAuxRightOp_def]
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, leftOp_apply, rightOp_apply]

/-- Dual star operator `r₀* : L →ₗ[R] Module.End R (Module.Dual R V)` sending `z` to
`-(dualAuxRightOp B z).dualMap`. -/
def dualAuxRightOpStar (B : LeibnizBimodule R L V) :
    L →ₗ[R] Module.End R (Module.Dual R V) :=
  -(Module.Dual.transpose.comp (dualAuxRightOp B))

/-- Definitional formula for `dualAuxRightOpStar`. -/
theorem dualAuxRightOpStar_def (B : LeibnizBimodule R L V) :
    dualAuxRightOpStar B = -(Module.Dual.transpose.comp (dualAuxRightOp B)) := by rfl

/-- Evaluation formula `dualAuxRightOpStar B z ξ v = ξ (B.lact z v) + ξ (B.ract v z)`. -/
@[simp] theorem dualAuxRightOpStar_apply (B : LeibnizBimodule R L V)
    (z : L) (ξ : Module.Dual R V) (v : V) :
    dualAuxRightOpStar B z ξ v = ξ (B.lact z v) + ξ (B.ract v z) := by
  rw [dualAuxRightOpStar_def]
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, Module.Dual.transpose_apply,
    dualAuxRightOp_apply, map_sub, map_neg]
  abel

/-- Identity `r₀* = -l* - r*` linking the dual star of `r₀ = -l - r` with the right operator of
the Tang–Sheng dual representation. -/
theorem dualAuxRightOpStar_eq (B : LeibnizBimodule R L V) :
    dualAuxRightOpStar B = -B.dualLeftStar - B.dualRightStar := by
  ext z ξ v
  simp only [dualAuxRightOpStar_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    dualLeftStar_apply, dualRightStar_apply]
  abel

/-- The right operator of `dualRepresentation B` coincides with `r₀* = dualAuxRightOpStar B`. -/
theorem rightOp_dualRepresentation_eq_aux (B : LeibnizBimodule R L V) :
    rightOp (dualRepresentation B) = dualAuxRightOpStar B := by
  rw [rightOp_dualRepresentation, dualAuxRightOpStar_eq]

/-- For the Tang–Sheng dual representation `(V*, l*, -l* - r*)`, the induced `ρ` map is
`ρ(x) = 2 • l*(x) + r*(x)`. -/
theorem inducedRepresentation_dual_rho (B : LeibnizBimodule R L V) (x : L) :
    (inducedRepresentation (dualRepresentation B)).rho x =
      2 • B.dualLeftStar x + B.dualRightStar x := by
  rw [inducedRepresentation_rho_apply, leftOp_dualRepresentation, rightOp_dualRepresentation]
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, two_nsmul]
  abel

/-- For the Tang–Sheng dual representation `(V*, l*, -l* - r*)`, the induced `θ` map is
`θ(x, y) = -((-l*(y) - r*(y)) ∘ₗ (-l*(x) - r*(x)))`. -/
theorem inducedRepresentation_dual_theta (B : LeibnizBimodule R L V) (x y : L) :
    (inducedRepresentation (dualRepresentation B)).theta x y =
      -((-B.dualLeftStar y - B.dualRightStar y) ∘ₗ (-B.dualLeftStar x - B.dualRightStar x)) := by
  rw [inducedRepresentation_theta_apply, rightOp_dualRepresentation]
  rfl

/-- Auxiliary-operator form of `ρ` for the dual induced representation: `ρ(x) = l*(x) - r₀*(x)`. -/
theorem inducedRepresentation_dual_rho_eq_aux (B : LeibnizBimodule R L V) (x : L) :
    (inducedRepresentation (dualRepresentation B)).rho x =
      B.dualLeftStar x - dualAuxRightOpStar B x := by
  rw [inducedRepresentation_rho_apply, leftOp_dualRepresentation,
    rightOp_dualRepresentation_eq_aux]

/-- Auxiliary-operator form of `θ` for the dual induced representation:
`θ(x, y) = -(r₀*(y) ∘ₗ r₀*(x))`. -/
theorem inducedRepresentation_dual_theta_eq_aux (B : LeibnizBimodule R L V) (x y : L) :
    (inducedRepresentation (dualRepresentation B)).theta x y =
      -(dualAuxRightOpStar B y ∘ₗ dualAuxRightOpStar B x) := by
  rw [inducedRepresentation_theta_apply, rightOp_dualRepresentation_eq_aux]

/-- Derivation operator `D(x, y) = -l*(⁅x, y⁆)` for the dual induced representation. -/
theorem inducedRepresentation_dual_derivOp (B : LeibnizBimodule R L V) (x y : L) :
    (inducedRepresentation (dualRepresentation B)).derivOp x y = -(B.dualLeftStar ⁅x, y⁆) := by
  rw [inducedRepresentation_derivOp_apply, leftOp_dualRepresentation]

/-! #### Example 3.3: Irreducible, antisymmetric, and symmetric representations -/

/-- For an antisymmetric left Leibniz representation (`r = 0`), the induced `ρ` map is
`ρ(x) = l(x)`. -/
theorem inducedRepresentation_rho_of_isAntisymmetric {B : LeibnizBimodule R L V}
    (hB : B.IsAntisymmetric) (x : L) :
    (inducedRepresentation B).rho x = leftOp B x := by
  ext v
  simp only [inducedRepresentation_rho_apply, LinearMap.sub_apply, leftOp_apply, rightOp_apply,
    hB x v, sub_zero]

/-- For an antisymmetric left Leibniz representation (`r = 0`), the induced `θ` map vanishes:
`θ(x, y) = 0`. -/
theorem inducedRepresentation_theta_of_isAntisymmetric {B : LeibnizBimodule R L V}
    (hB : B.IsAntisymmetric) (x y : L) :
    (inducedRepresentation B).theta x y = 0 := by
  ext v
  simp only [inducedRepresentation_theta_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    rightOp_apply, hB x v, map_zero, LinearMap.zero_apply, neg_zero]

/-- For a symmetric left Leibniz representation (`r = -l`), the induced `ρ` map is
`ρ(x) = 2 • l(x)`. -/
theorem inducedRepresentation_rho_of_isSymmetric {B : LeibnizBimodule R L V}
    (hB : B.IsSymmetric) (x : L) :
    (inducedRepresentation B).rho x = 2 • leftOp B x := by
  ext v
  simp only [inducedRepresentation_rho_apply, LinearMap.sub_apply, leftOp_apply, rightOp_apply,
    B.ract_eq_neg_lact_of_isSymmetric hB x v, sub_neg_eq_add, two_nsmul, LinearMap.add_apply]

/-- For a symmetric left Leibniz representation (`r = -l`), the induced `θ` map is
`θ(x, y) = -(l(y) ∘ₗ l(x))`. -/
theorem inducedRepresentation_theta_of_isSymmetric {B : LeibnizBimodule R L V}
    (hB : B.IsSymmetric) (x y : L) :
    (inducedRepresentation B).theta x y = -(leftOp B y ∘ₗ leftOp B x) := by
  ext v
  simp only [inducedRepresentation_theta_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    rightOp_apply, leftOp_apply, B.ract_eq_neg_lact_of_isSymmetric hB, map_neg, neg_neg]

/-- Irreducible dichotomy for induced Lie-Yamaguti representations: every irreducible left Leibniz
representation `B` is either antisymmetric (giving `ρ(x) = l(x)`, `θ(x, y) = 0`) or symmetric
(giving `ρ(x) = 2 • l(x)`, `θ(x, y) = -(l(y) ∘ₗ l(x))`). -/
theorem inducedRepresentation_of_isIrreducible {B : LeibnizBimodule R L V}
    (hB : B.IsIrreducible) :
    (B.IsAntisymmetric ∧
      (∀ x : L, (inducedRepresentation B).rho x = leftOp B x) ∧
      (∀ x y : L, (inducedRepresentation B).theta x y = 0)) ∨
    (B.IsSymmetric ∧
      (∀ x : L, (inducedRepresentation B).rho x = 2 • leftOp B x) ∧
      (∀ x y : L, (inducedRepresentation B).theta x y = -(leftOp B y ∘ₗ leftOp B x))) := by
  rcases hB.isSymmetric_or_isAntisymmetric with hsym | hanti
  · exact Or.inr ⟨hsym, inducedRepresentation_rho_of_isSymmetric hsym,
      inducedRepresentation_theta_of_isSymmetric hsym⟩
  · exact Or.inl ⟨hanti, inducedRepresentation_rho_of_isAntisymmetric hanti,
      inducedRepresentation_theta_of_isAntisymmetric hanti⟩

end Examples

/-! ### 3. Concrete characteristic-zero intended-domain witnesses -/

section Witnesses

private def coordFunc {K : Type u} [CommRing K] (i : Fin 3) :
    Module.Dual K (ThreeDimLeibniz K) where
  toFun x := x.coeff i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma coordFunc_apply {K : Type u} [CommRing K] (i : Fin 3) (x : ThreeDimLeibniz K) :
    coordFunc i x = x.coeff i := rfl

private lemma field_submodule_bot_or_top {K : Type u} [Field K] (W : Submodule K K) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases h : ∃ a ∈ W, a ≠ 0
  · obtain ⟨a, haW, ha0⟩ := h
    right; rw [eq_top_iff]; intro x _
    have h1 : (1 : K) ∈ W := by
      simpa [smul_eq_mul, inv_mul_cancel₀ ha0] using W.smul_mem a⁻¹ haW
    simpa [smul_eq_mul] using W.smul_mem x h1
  · left; push Not at h; exact eq_bot_iff.mpr fun x hx ↦ h x hx

private def threeDimSymBimodule (K : Type u) [CommRing K] :
    LeibnizBimodule K (ThreeDimLeibniz K) K where
  lact := (LinearMap.lsmul K K).comp (coordFunc 0)
  ract := (-(LinearMap.lsmul K K).comp (coordFunc 0)).flip
  lact_lact x y v := by
    simp only [LinearMap.comp_apply, coordFunc_apply, LinearMap.lsmul_apply, smul_eq_mul,
      ThreeDimLeibniz.lie_coeff_zero]
    ring
  lact_ract x y v := by
    simp only [LinearMap.flip_apply, LinearMap.neg_apply, LinearMap.comp_apply, coordFunc_apply,
      LinearMap.lsmul_apply, smul_eq_mul, ThreeDimLeibniz.lie_coeff_zero]
    ring
  ract_lie x y v := by
    simp only [LinearMap.flip_apply, LinearMap.neg_apply, LinearMap.comp_apply, coordFunc_apply,
      LinearMap.lsmul_apply, smul_eq_mul, ThreeDimLeibniz.lie_coeff_zero]
    ring

private def threeDimAntiBimodule (K : Type u) [CommRing K] :
    LeibnizBimodule K (ThreeDimLeibniz K) K where
  lact := (LinearMap.lsmul K K).comp (coordFunc 0)
  ract := 0
  lact_lact x y v := by
    simp only [LinearMap.comp_apply, coordFunc_apply, LinearMap.lsmul_apply, smul_eq_mul,
      ThreeDimLeibniz.lie_coeff_zero]
    ring
  lact_ract _ _ _ := by simp
  ract_lie _ _ _ := by simp

private lemma isIrreducible_of_oneDim {K : Type u} [Field K]
    (B : LeibnizBimodule K (ThreeDimLeibniz K) K) : B.IsIrreducible := by
  rw [LeibnizBimodule.isIrreducible_iff]
  refine ⟨inferInstance, fun W ↦ ?_⟩
  rcases field_submodule_bot_or_top (W : Submodule K K) with h | h
  · exact Or.inl (LeibnizBimodule.Subbimodule.toSubmodule_injective h)
  · exact Or.inr (LeibnizBimodule.Subbimodule.toSubmodule_injective h)

/-- Over any nontrivial commutative ring `R`, the non-Lie 3-dimensional left Leibniz algebra
`ThreeDimLeibniz R` has a nontrivial induced adjoint Lie-Yamaguti representation with nonzero `ρ`,
nonzero `θ`, and nonzero `D`. -/
theorem exists_nontrivial_induced_adjoint (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (L : Type u) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra R L),
      (∃ x : L, ⁅x, x⁆ ≠ 0) ∧
      (inducedRepresentation (LeibnizBimodule.adjoint R L)).rho ≠ 0 ∧
      (inducedRepresentation (LeibnizBimodule.adjoint R L)).theta ≠ 0 ∧
      (inducedRepresentation (LeibnizBimodule.adjoint R L)).derivOp ≠ 0 := by
  refine ⟨ThreeDimLeibniz R, inferInstance, inferInstance,
    ThreeDimLeibniz.exists_lie_self_ne_zero, ?_, ?_, ?_⟩
  · rw [inducedRepresentation_adjoint, LieYamaguti.Representation.adjoint_rho, associatedLY_def]
    exact ThreeDimLeibniz.toLieYamaguti_bracket_ne_zero (R := R)
  · rw [inducedRepresentation_adjoint]
    intro h
    have h0 : (LieYamaguti.Representation.adjoint (associatedLY R (ThreeDimLeibniz R))).theta
        ThreeDimLeibniz.e1 ThreeDimLeibniz.e0 ThreeDimLeibniz.e0 = 0 := by simp [h]
    rw [LieYamaguti.Representation.adjoint_theta_apply, associatedLY_def,
      ThreeDimLeibniz.toLieYamaguti_triple_e0_e1_e0] at h0
    exact ThreeDimLeibniz.e1_ne_zero h0
  · rw [inducedRepresentation_adjoint, LieYamaguti.Representation.adjoint_derivOp, associatedLY_def]
    exact ThreeDimLeibniz.toLieYamaguti_triple_ne_zero (R := R)

/-- Over any field `K` of characteristic zero, the Tang–Sheng dual of the adjoint representation of
the non-Lie 3-dimensional left Leibniz algebra `ThreeDimLeibniz K` induces a Lie-Yamaguti
representation with nonzero `ρ`, nonzero `θ`, and nonzero `D`. -/
theorem exists_nontrivial_induced_dual (K : Type u) [Field K] [CharZero K] :
    ∃ (L : Type u) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra K L)
      (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (B : LeibnizBimodule K L V),
      (∃ x : L, ⁅x, x⁆ ≠ 0) ∧
      (inducedRepresentation (dualRepresentation B)).rho ≠ 0 ∧
      (inducedRepresentation (dualRepresentation B)).theta ≠ 0 ∧
      (inducedRepresentation (dualRepresentation B)).derivOp ≠ 0 := by
  let e0 : ThreeDimLeibniz K := ThreeDimLeibniz.e0
  let e1 : ThreeDimLeibniz K := ThreeDimLeibniz.e1
  refine ⟨ThreeDimLeibniz K, inferInstance, inferInstance, ThreeDimLeibniz K, inferInstance,
    inferInstance, LeibnizBimodule.adjoint K (ThreeDimLeibniz K),
    ThreeDimLeibniz.exists_lie_self_ne_zero, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun f ↦ f e0 (coordFunc (K := K) 2) e0) h
    simp only [inducedRepresentation_dual_rho, LinearMap.zero_apply, LinearMap.add_apply,
      LinearMap.smul_apply, dualLeftStar_apply, dualRightStar_apply, adjoint_lact_apply,
      adjoint_ract_apply, coordFunc_apply, ThreeDimLeibniz.lie_coeff_two, e0,
      ThreeDimLeibniz.e0_coeff_zero, ThreeDimLeibniz.e0_coeff_two, add_zero, mul_one] at h0
    have h3 : (3 : K) = 0 := by
      have hcalc : (2 : ℕ) • (-1 : K) + (-1 : K) = -3 := by norm_num
      rw [hcalc, neg_eq_zero] at h0
      exact h0
    exact (by norm_num : (3 : K) ≠ 0) h3
  · intro h
    have h0 := congrArg (fun f ↦ f e0 e0 (coordFunc (K := K) 2) e0) h
    simp only [inducedRepresentation_dual_theta_eq_aux, LinearMap.zero_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, dualAuxRightOpStar_apply, adjoint_lact_apply, adjoint_ract_apply,
      coordFunc_apply, ThreeDimLeibniz.lie_coeff_zero, ThreeDimLeibniz.lie_coeff_two, e0,
      ThreeDimLeibniz.e0_coeff_zero, ThreeDimLeibniz.e0_coeff_two, zero_add, add_zero,
      mul_one] at h0
    have h2 : (2 : K) = 0 := by
      have hcalc : -((1 : K) + 1) = -2 := by ring
      rw [hcalc, neg_eq_zero] at h0
      exact h0
    exact (by norm_num : (2 : K) ≠ 0) h2
  · intro h
    have h0 := congrArg (fun f ↦ f e0 e1 (coordFunc (K := K) 1) e0) h
    simp only [inducedRepresentation_dual_derivOp, LinearMap.zero_apply, LinearMap.neg_apply,
      dualLeftStar_apply, adjoint_lact_apply, neg_neg, coordFunc_apply,
      ThreeDimLeibniz.lie_coeff_zero, ThreeDimLeibniz.lie_coeff_one, e0, e1,
      ThreeDimLeibniz.e0_coeff_zero, ThreeDimLeibniz.e0_coeff_one,
      ThreeDimLeibniz.e1_coeff_zero, ThreeDimLeibniz.e1_coeff_one,
      mul_zero, mul_one, zero_sub, sub_zero, neg_eq_zero] at h0
    exact one_ne_zero h0

/-- Over any field `K` of characteristic zero, the non-Lie 3-dimensional left Leibniz algebra
`ThreeDimLeibniz K` admits both a nontrivial irreducible antisymmetric representation (inducing
`ρ ≠ 0` and `θ = 0`) and a nontrivial irreducible symmetric representation (inducing `ρ ≠ 0` and
`θ ≠ 0`). -/
theorem exists_nontrivial_induced_irreducible_branches (K : Type u) [Field K] [CharZero K] :
    ∃ (L : Type u) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra K L)
      (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (Banti Bsym : LeibnizBimodule K L V),
      (∃ x : L, ⁅x, x⁆ ≠ 0) ∧
      (Banti.IsIrreducible ∧ Banti.IsAntisymmetric ∧
        (inducedRepresentation Banti).rho ≠ 0 ∧ (inducedRepresentation Banti).theta = 0) ∧
      (Bsym.IsIrreducible ∧ Bsym.IsSymmetric ∧
        (inducedRepresentation Bsym).rho ≠ 0 ∧ (inducedRepresentation Bsym).theta ≠ 0) := by
  let L := ThreeDimLeibniz K
  let Banti := threeDimAntiBimodule K
  let Bsym := threeDimSymBimodule K
  have hanti : Banti.IsAntisymmetric := fun _ _ ↦ rfl
  have hsym : Bsym.IsSymmetric := fun x v ↦ by
    change ((LinearMap.lsmul K K).comp (coordFunc 0) x) v +
      ((-(LinearMap.lsmul K K).comp (coordFunc 0)).flip v) x = 0
    simp only [LinearMap.flip_apply, LinearMap.neg_apply, LinearMap.comp_apply, coordFunc_apply,
      LinearMap.lsmul_apply, smul_eq_mul]
    ring
  refine ⟨L, inferInstance, inferInstance, K, inferInstance, inferInstance, Banti, Bsym,
    ThreeDimLeibniz.exists_lie_self_ne_zero, ?_, ?_⟩
  · refine ⟨isIrreducible_of_oneDim Banti, hanti, ?_, ?_⟩
    · intro h
      have h0 := congrArg (fun f ↦ f ThreeDimLeibniz.e0 (1 : K)) h
      rw [inducedRepresentation_rho_of_isAntisymmetric hanti, leftOp_apply] at h0
      simp only [Banti, threeDimAntiBimodule, LinearMap.comp_apply, coordFunc_apply,
        ThreeDimLeibniz.e0_coeff_zero, LinearMap.lsmul_apply, smul_eq_mul, mul_one,
        LinearMap.zero_apply] at h0
      exact one_ne_zero h0
    · ext x y
      rw [inducedRepresentation_theta_of_isAntisymmetric hanti x y]
      rfl
  · refine ⟨isIrreducible_of_oneDim Bsym, hsym, ?_, ?_⟩
    · intro h
      have h0 := congrArg (fun f ↦ f ThreeDimLeibniz.e0 (1 : K)) h
      rw [inducedRepresentation_rho_of_isSymmetric hsym] at h0
      simp only [LinearMap.smul_apply, leftOp_apply, Bsym, threeDimSymBimodule,
        LinearMap.comp_apply, coordFunc_apply, ThreeDimLeibniz.e0_coeff_zero,
        LinearMap.lsmul_apply, smul_eq_mul, mul_one, LinearMap.zero_apply] at h0
      norm_num at h0
    · intro h
      have h0 := congrArg (fun f ↦ f ThreeDimLeibniz.e0 ThreeDimLeibniz.e0 (1 : K)) h
      rw [inducedRepresentation_theta_of_isSymmetric hsym] at h0
      simp only [LinearMap.neg_apply, LinearMap.comp_apply, leftOp_apply, Bsym,
        threeDimSymBimodule, coordFunc_apply, ThreeDimLeibniz.e0_coeff_zero,
        LinearMap.lsmul_apply, smul_eq_mul, mul_one, LinearMap.zero_apply, neg_eq_zero] at h0
      exact one_ne_zero h0

end Witnesses

end Papers.arxiv_2501_16163
