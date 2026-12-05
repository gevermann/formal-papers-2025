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

public import PaperLib.Algebra.NonAssociative.Leibniz.Representation
public import PaperLib.Algebra.NonAssociative.LieYamaguti.Representation

/-!
# Induced Representations of Associated Lie-Yamaguti Algebras

Formalization of Section 2 (through Theorem 2.6) of A. Nourou Issa, *A note on representations
of Lie-Yamaguti algebras induced by left Leibniz algebras* (`arXiv:2501.16163`).

Working over an arbitrary commutative ring `R` (generalizing the paper's characteristic-zero
field setting), we connect the operator-level presentation of left representations of a left
Leibniz algebra `(l, r : L →ₗ[R] Module.End R V)` to the canonical `LeibnizBimodule R L V`
carrier, record the Tang–Sheng dual representation and the Kinyon–Weinstein associated
Lie-Yamaguti algebra `LeftLeibnizAlgebra.toLieYamaguti R L`, and prove that every left
representation `B : LeibnizBimodule R L V` induces a representation `inducedRepresentation B`
of `LeftLeibnizAlgebra.toLieYamaguti R L` on `V` via `ρ(x) = l(x) - r(x)`,
`θ(x, y) = -r(y) ∘ₗ r(x)`, and `D(x, y) = -l(⁅x, y⁆)`.

## Main declarations

- `Papers.arxiv_2501_16163.leftOp`, `Papers.arxiv_2501_16163.rightOp`,
  `Papers.arxiv_2501_16163.leftOp_bracket`, `Papers.arxiv_2501_16163.rightOp_bracket_add`,
  `Papers.arxiv_2501_16163.rightOp_bracket_comm`,
  `Papers.arxiv_2501_16163.rightOp_comp_rightOp_add_leftOp`,
  `Papers.arxiv_2501_16163.mkLeibnizBimoduleOfOps`: operator-level characterization of left
  representations of a left Leibniz algebra.
- `Papers.arxiv_2501_16163.dualRepresentation`,
  `Papers.arxiv_2501_16163.exists_naiveDual_not_representation`: Tang–Sheng dual
  representation and non-representation counterexample for the naive dual.
- `Papers.arxiv_2501_16163.associatedLY`: Kinyon–Weinstein Lie-Yamaguti algebra associated
  to a left Leibniz algebra.
- `Papers.arxiv_2501_16163.inducedRho`, `Papers.arxiv_2501_16163.inducedTheta`,
  `Papers.arxiv_2501_16163.inducedDerivOp`,
  `Papers.arxiv_2501_16163.inducedRepresentation`: the induced Lie-Yamaguti representation
  and verification of axioms (R1)–(R7).

## Source correspondence

`main.tex` (`arXiv:2501.16163`):
- Definition 2.1 (`main.tex:105-110`): `LeftLeibnizRing`, `LeftLeibnizAlgebra`.
- Definition 2.2 & Equations (2.1)–(2.4) (`main.tex:118-137`, , ,
  , ): `LeibnizBimodule`, `leftOp`, `rightOp`, `leftOp_bracket`,
  `rightOp_bracket_add`, `rightOp_bracket_comm`, `rightOp_comp_rightOp_add_leftOp`,
  `mkLeibnizBimoduleOfOps`.
- Adjoint Leibniz representation (`main.tex:141-142`): `LeibnizBimodule.adjoint`,
  `leftOp_adjoint_apply`, `rightOp_adjoint_apply`.
- Lemma 2.3 & naive-dual remark (`main.tex:144-154`): `dualRepresentation`,
  `leftOp_dualRepresentation`, `rightOp_dualRepresentation`,
  `exists_naiveDual_not_representation`.
- Definition 2.4 & Kinyon–Weinstein construction (`main.tex:158-182`): `LieYamaguti.Algebra`,
  `associatedLY`, `associatedLY_bracket_apply`, `associatedLY_triple_apply`.
- Definition 2.5 & adjoint LY representation (`main.tex:188-212`): `LieYamaguti.Representation`,
  `LieYamaguti.Representation.adjoint`, `LieYamaguti.Representation.derivOp_eq`.
- Theorem 2.6 (`main.tex:215-350`): `inducedRho`, `inducedTheta`, `inducedDerivOp`,
  `induced_r1`–`induced_r7`, `inducedRepresentation`.

## Formalization Notes

None.
-/

public section

universe u v w

namespace Papers.arxiv_2501_16163

open LeftLeibnizAlgebra LeibnizBimodule LieYamaguti

/-! ### 1. Operator-level left representations of left Leibniz algebras (Def. 2.1–2.2) -/

section LeftRepresentationOps

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable [AddCommGroup V] [Module R V]

/-- The left action operator map `l : L →ₗ[R] Module.End R V` of a Leibniz bimodule `B`. -/
def leftOp (B : LeibnizBimodule R L V) : L →ₗ[R] Module.End R V := B.lact

/-- Definitional formula for `leftOp`. -/
theorem leftOp_def (B : LeibnizBimodule R L V) : leftOp B = B.lact := by rfl

/-- Evaluating `leftOp B x v` gives `B.lact x v`. -/
@[simp] theorem leftOp_apply (B : LeibnizBimodule R L V) (x : L) (v : V) :
    leftOp B x v = B.lact x v := by rfl

/-- The right action operator map `r : L →ₗ[R] Module.End R V` of a Leibniz bimodule `B`,
sending `x` to `v ↦ B.ract v x`. -/
def rightOp (B : LeibnizBimodule R L V) : L →ₗ[R] Module.End R V := B.ract.flip

/-- Definitional formula for `rightOp`. -/
theorem rightOp_def (B : LeibnizBimodule R L V) : rightOp B = B.ract.flip := by rfl

/-- Evaluating `rightOp B x v` gives `B.ract v x`. -/
@[simp] theorem rightOp_apply (B : LeibnizBimodule R L V) (x : L) (v : V) :
    rightOp B x v = B.ract v x := by rfl

/-- First left representation axiom: `l(⁅x, y⁆) = [l(x), l(y)]`. -/
theorem leftOp_bracket (B : LeibnizBimodule R L V) (x y : L) :
    leftOp B ⁅x, y⁆ = leftOp B x ∘ₗ leftOp B y - leftOp B y ∘ₗ leftOp B x := by
  ext v
  simp only [leftOp_apply, LinearMap.sub_apply, LinearMap.comp_apply]
  have h := B.lact_lact x y v
  exact eq_sub_of_add_eq h.symm

/-- Second left representation axiom: `r(⁅x, y⁆) = r(y) ∘ₗ r(x) + l(x) ∘ₗ r(y)`. -/
theorem rightOp_bracket_add (B : LeibnizBimodule R L V) (x y : L) :
    rightOp B ⁅x, y⁆ = rightOp B y ∘ₗ rightOp B x + leftOp B x ∘ₗ rightOp B y := by
  ext v
  simp only [rightOp_apply, leftOp_apply, LinearMap.add_apply, LinearMap.comp_apply]
  exact B.ract_lie x y v

/-- Third left representation axiom: `r(⁅x, y⁆) = [l(x), r(y)]`. -/
theorem rightOp_bracket_comm (B : LeibnizBimodule R L V) (x y : L) :
    rightOp B ⁅x, y⁆ = leftOp B x ∘ₗ rightOp B y - rightOp B y ∘ₗ leftOp B x := by
  ext v
  simp only [rightOp_apply, leftOp_apply, LinearMap.sub_apply, LinearMap.comp_apply]
  have h := B.lact_ract x y v
  exact eq_sub_of_add_eq' h.symm

/-- Consequence of the second and third left representation axioms:
`r(y) ∘ₗ r(x) + r(y) ∘ₗ l(x) = 0`. -/
theorem rightOp_comp_rightOp_add_leftOp (B : LeibnizBimodule R L V) (x y : L) :
    rightOp B y ∘ₗ rightOp B x + rightOp B y ∘ₗ leftOp B x = 0 := by
  ext v
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, rightOp_apply,
    leftOp_apply]
  have h := B.ract_lact_add_ract x y v
  rw [LinearMap.map_add₂] at h
  rw [add_comm]
  exact h

/-- Negation form of the quadratic relation: `r(y) ∘ₗ l(x) = -(r(y) ∘ₗ r(x))`. -/
theorem rightOp_comp_leftOp_eq_neg (B : LeibnizBimodule R L V) (x y : L) :
    rightOp B y ∘ₗ leftOp B x = -(rightOp B y ∘ₗ rightOp B x) :=
  eq_neg_of_add_eq_zero_right (rightOp_comp_rightOp_add_leftOp B x y)

/-- Construct a `LeibnizBimodule R L V` from `R`-linear maps `l, r : L →ₗ[R] Module.End R V`
satisfying the three operator-level axioms. -/
def mkLeibnizBimoduleOfOps (l r : L →ₗ[R] Module.End R V)
    (h1 : ∀ x y : L, l ⁅x, y⁆ = l x ∘ₗ l y - l y ∘ₗ l x)
    (h2 : ∀ x y : L, r ⁅x, y⁆ = r y ∘ₗ r x + l x ∘ₗ r y)
    (h3 : ∀ x y : L, r ⁅x, y⁆ = l x ∘ₗ r y - r y ∘ₗ l x) :
    LeibnizBimodule R L V where
  lact := l
  ract := r.flip
  lact_lact x y v := by
    have h := DFunLike.congr_fun (h1 x y) v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h
    rw [h]; abel
  lact_ract x y v := by
    have h := DFunLike.congr_fun (h3 x y) v
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h
    change l x (r y v) = r y (l x v) + r ⁅x, y⁆ v
    rw [h]; abel
  ract_lie x y v := by
    have h := DFunLike.congr_fun (h2 x y) v
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at h
    exact h

/-- `leftOp` recovers `l` on `mkLeibnizBimoduleOfOps l r`. -/
@[simp] theorem leftOp_mkLeibnizBimoduleOfOps (l r : L →ₗ[R] Module.End R V)
    (h1 h2 h3) : leftOp (mkLeibnizBimoduleOfOps l r h1 h2 h3) = l := by rfl

/-- `rightOp` recovers `r` on `mkLeibnizBimoduleOfOps l r`. -/
@[simp] theorem rightOp_mkLeibnizBimoduleOfOps (l r : L →ₗ[R] Module.End R V)
    (h1 h2 h3) : rightOp (mkLeibnizBimoduleOfOps l r h1 h2 h3) = r := by rfl

/-- Left operator of the adjoint left Leibniz representation: `L_x y = ⁅x, y⁆`. -/
theorem leftOp_adjoint_apply (x y : L) :
    leftOp (LeibnizBimodule.adjoint R L) x y = ⁅x, y⁆ := by rfl

/-- Right operator of the adjoint left Leibniz representation: `R_x y = ⁅y, x⁆`. -/
theorem rightOp_adjoint_apply (x y : L) :
    rightOp (LeibnizBimodule.adjoint R L) x y = ⁅y, x⁆ := by rfl

/-- Tang–Sheng dual left representation `(V*, l*, -l* - r*)` of a left Leibniz algebra. -/
def dualRepresentation (B : LeibnizBimodule R L V) :
    LeibnizBimodule R L (Module.Dual R V) := B.dual

/-- Definitional equality for `dualRepresentation`. -/
theorem dualRepresentation_def (B : LeibnizBimodule R L V) :
    dualRepresentation B = B.dual := by rfl

/-- The left operator map of `dualRepresentation B` is `l* = B.dualLeftStar`. -/
@[simp] theorem leftOp_dualRepresentation (B : LeibnizBimodule R L V) :
    leftOp (dualRepresentation B) = B.dualLeftStar := B.dual_lact

/-- The right operator map of `dualRepresentation B` is `-l* - r*`. -/
@[simp] theorem rightOp_dualRepresentation (B : LeibnizBimodule R L V) :
    rightOp (dualRepresentation B) = -B.dualLeftStar - B.dualRightStar := B.dual_ract_flip_eq

end LeftRepresentationOps

/-- Over any nontrivial commutative ring `R`, the naive dual `(V*, l*, r*)` is not in general a
left representation of a left Leibniz algebra. -/
theorem exists_naiveDual_not_representation (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ (L : Type u) (_ : LeftLeibnizRing L) (_ : LeftLeibnizAlgebra R L)
      (V : Type u) (_ : AddCommGroup V) (_ : Module R V)
      (B : LeibnizBimodule R L V),
      ¬ ∃ B' : LeibnizBimodule R L (Module.Dual R V),
        leftOp B' = B.dualLeftStar ∧ rightOp B' = B.dualRightStar := by
  obtain ⟨L, hLR, hLA, V, hVG, hVM, B, _, hno⟩ :=
    LeibnizBimodule.exists_naiveDual_not_leibniz R
  refine ⟨L, hLR, hLA, V, hVG, hVM, B, fun ⟨B', hl, hr⟩ ↦ hno ⟨B', hl, ?_⟩⟩
  exact LinearMap.ext fun v ↦ LinearMap.ext fun x ↦ DFunLike.congr_fun (DFunLike.congr_fun hr x) v

/-! ### 2. Associated Kinyon–Weinstein Lie-Yamaguti algebra (Def. 2.4) -/

section AssociatedLY

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- The Lie-Yamaguti algebra `(L, [,], {,,})` associated to a left Leibniz algebra `L` via the
Kinyon–Weinstein construction `[x, y] = ⁅x, y⁆ - ⁅y, x⁆` and `{x, y, z} = -⁅⁅x, y⁆, z⁆`. -/
def associatedLY : LieYamaguti.Algebra R L := LeftLeibnizAlgebra.toLieYamaguti R L

/-- Definitional equality identifying `associatedLY R L` with `LeftLeibnizAlgebra.toLieYamaguti`. -/
theorem associatedLY_def : associatedLY R L = LeftLeibnizAlgebra.toLieYamaguti R L := by rfl

/-- Evaluating the binary bracket of `associatedLY R L` gives `⁅x, y⁆ - ⁅y, x⁆`. -/
@[simp] theorem associatedLY_bracket_apply (x y : L) :
    (associatedLY R L).bracket x y = ⁅x, y⁆ - ⁅y, x⁆ :=
  LeftLeibnizAlgebra.toLieYamaguti_bracket_apply x y

/-- Evaluating the ternary bracket of `associatedLY R L` gives `-⁅⁅x, y⁆, z⁆`. -/
@[simp] theorem associatedLY_triple_apply (x y z : L) :
    (associatedLY R L).triple x y z = -⁅⁅x, y⁆, z⁆ :=
  LeftLeibnizAlgebra.toLieYamaguti_triple_apply x y z

end AssociatedLY

/-! ### 3. Induced representation of the associated Lie-Yamaguti algebra (Theorem 2.6) -/

section InducedRepresentation

variable {R : Type u} {L : Type v} {V : Type w}
variable [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable [AddCommGroup V] [Module R V]

/-- The `ρ` map of the induced Lie-Yamaguti representation: `ρ(x) = l(x) - r(x)`. -/
def inducedRho (B : LeibnizBimodule R L V) : L →ₗ[R] Module.End R V :=
  leftOp B - rightOp B

/-- Definitional equality for `inducedRho`. -/
theorem inducedRho_def (B : LeibnizBimodule R L V) :
    inducedRho B = leftOp B - rightOp B := by rfl

/-- Operator-level evaluation of `inducedRho`: `ρ(x) = l(x) - r(x)`. -/
@[simp] theorem inducedRho_apply (B : LeibnizBimodule R L V) (x : L) :
    inducedRho B x = leftOp B x - rightOp B x := by rfl

/-- Vector-level evaluation of `inducedRho`: `ρ(x)(v) = B.lact x v - B.ract v x`. -/
theorem inducedRho_apply_vec (B : LeibnizBimodule R L V) (x : L) (v : V) :
    inducedRho B x v = B.lact x v - B.ract v x := by rfl

/-- The `θ` map of the induced Lie-Yamaguti representation: `θ(x, y) = -(r(y) ∘ₗ r(x))`. -/
def inducedTheta (B : LeibnizBimodule R L V) : L →ₗ[R] L →ₗ[R] Module.End R V :=
  LinearMap.mk₂ R (fun x y ↦ -(rightOp B y ∘ₗ rightOp B x))
    (fun x₁ x₂ y ↦ by ext v; simp only [map_add, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.comp_apply]; abel)
    (fun c x y ↦ by ext v; simp only [map_smul, LinearMap.smul_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, smul_neg])
    (fun x y₁ y₂ ↦ by ext v; simp only [map_add, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.comp_apply]; abel)
    (fun c x y ↦ by ext v; simp only [map_smul, LinearMap.smul_apply, LinearMap.neg_apply,
      LinearMap.comp_apply, smul_neg])

/-- Operator-level evaluation of `inducedTheta`: `θ(x, y) = -(r(y) ∘ₗ r(x))`. -/
@[simp] theorem inducedTheta_apply (B : LeibnizBimodule R L V) (x y : L) :
    inducedTheta B x y = -(rightOp B y ∘ₗ rightOp B x) := by rfl

/-- Vector-level evaluation of `inducedTheta`: `θ(x, y)(v) = -B.ract (B.ract v x) y`. -/
theorem inducedTheta_apply_vec (B : LeibnizBimodule R L V) (x y : L) (v : V) :
    inducedTheta B x y v = -B.ract (B.ract v x) y := by rfl

/-- The `D` map of the induced Lie-Yamaguti representation: `D(x, y) = -l(⁅x, y⁆)`. -/
def inducedDerivOp (B : LeibnizBimodule R L V) : L →ₗ[R] L →ₗ[R] Module.End R V :=
  LinearMap.mk₂ R (fun x y ↦ -(leftOp B ⁅x, y⁆))
    (fun x₁ x₂ y ↦ by
      change -(leftOp B (bracketBil R L (x₁ + x₂) y)) =
        -(leftOp B (bracketBil R L x₁ y)) + -(leftOp B (bracketBil R L x₂ y))
      simp only [map_add, LinearMap.add_apply, neg_add_rev]; abel)
    (fun c x y ↦ by
      change -(leftOp B (bracketBil R L (c • x) y)) = c • -(leftOp B (bracketBil R L x y))
      simp only [map_smul, LinearMap.smul_apply, smul_neg])
    (fun x y₁ y₂ ↦ by
      change -(leftOp B (bracketBil R L x (y₁ + y₂))) =
        -(leftOp B (bracketBil R L x y₁)) + -(leftOp B (bracketBil R L x y₂))
      simp only [map_add, neg_add_rev]; abel)
    (fun c x y ↦ by
      change -(leftOp B (bracketBil R L x (c • y))) = c • -(leftOp B (bracketBil R L x y))
      simp only [map_smul, smul_neg])

/-- Operator-level evaluation of `inducedDerivOp`: `D(x, y) = -l(⁅x, y⁆)`. -/
@[simp] theorem inducedDerivOp_apply (B : LeibnizBimodule R L V) (x y : L) :
    inducedDerivOp B x y = -(leftOp B ⁅x, y⁆) := by rfl

/-- Vector-level evaluation of `inducedDerivOp`: `D(x, y)(v) = -B.lact ⁅x, y⁆ v`. -/
theorem inducedDerivOp_apply_vec (B : LeibnizBimodule R L V) (x y : L) (v : V) :
    inducedDerivOp B x y v = -B.lact ⁅x, y⁆ v := by rfl

/-- Verification of axiom (R1) for `(inducedRho B, inducedTheta B, inducedDerivOp B)`. -/
theorem induced_r1 (B : LeibnizBimodule R L V) (x y : L) :
    inducedDerivOp B x y - inducedTheta B y x + inducedTheta B x y +
      inducedRho B ((associatedLY R L).bracket x y) -
        (inducedRho B x ∘ₗ inducedRho B y - inducedRho B y ∘ₗ inducedRho B x) = 0 := by
  simp only [inducedDerivOp_apply, inducedTheta_apply, inducedRho_apply,
    associatedLY_bracket_apply, map_sub, LinearMap.sub_comp, LinearMap.comp_sub]
  rw [leftOp_bracket B y x, rightOp_bracket_comm B x y, rightOp_bracket_comm B y x]
  abel

/-- Verification of axiom (R2) for `(inducedRho B, inducedTheta B, inducedDerivOp B)`. -/
theorem induced_r2 (B : LeibnizBimodule R L V) (x y z : L) :
    inducedDerivOp B ((associatedLY R L).bracket x y) z +
      inducedDerivOp B ((associatedLY R L).bracket y z) x +
      inducedDerivOp B ((associatedLY R L).bracket z x) y = 0 := by
  simp only [inducedDerivOp_apply, associatedLY_bracket_apply]
  rw [leftOp_bracket B (⁅x, y⁆ - ⁅y, x⁆) z, leftOp_bracket B (⁅y, z⁆ - ⁅z, y⁆) x,
    leftOp_bracket B (⁅z, x⁆ - ⁅x, z⁆) y]
  simp only [map_sub]
  rw [leftOp_bracket B x y, leftOp_bracket B y x, leftOp_bracket B y z, leftOp_bracket B z y,
    leftOp_bracket B z x, leftOp_bracket B x z]
  simp only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
  abel

/-- Verification of axiom (R3) for `(inducedRho B, inducedTheta B, inducedDerivOp B)`. -/
theorem induced_r3 (B : LeibnizBimodule R L V) (x y z : L) :
    inducedTheta B ((associatedLY R L).bracket x y) z =
      inducedTheta B x z ∘ₗ inducedRho B y - inducedTheta B y z ∘ₗ inducedRho B x := by
  simp only [associatedLY_bracket_apply, map_sub, LinearMap.sub_apply, inducedTheta_apply,
    inducedRho_apply, LinearMap.comp_sub, LinearMap.neg_comp]
  rw [rightOp_bracket_add B x y, rightOp_bracket_add B y x]
  simp only [LinearMap.comp_add, LinearMap.comp_assoc]
  rw [rightOp_comp_leftOp_eq_neg B y x, rightOp_comp_leftOp_eq_neg B x y]
  simp only [LinearMap.comp_neg]
  rw [← LinearMap.comp_assoc (rightOp B y) (leftOp B x) (rightOp B z),
    ← LinearMap.comp_assoc (rightOp B x) (leftOp B y) (rightOp B z),
    rightOp_comp_leftOp_eq_neg B x z, rightOp_comp_leftOp_eq_neg B y z]
  simp only [LinearMap.neg_comp, LinearMap.comp_assoc]
  abel

/-- Verification of axiom (R4) for `(inducedRho B, inducedTheta B, inducedDerivOp B)`. -/
theorem induced_r4 (B : LeibnizBimodule R L V) (x y z : L) :
    inducedDerivOp B x y ∘ₗ inducedRho B z - inducedRho B z ∘ₗ inducedDerivOp B x y =
      inducedRho B ((associatedLY R L).triple x y z) := by
  simp only [inducedDerivOp_apply, inducedRho_apply, associatedLY_triple_apply, map_neg,
    LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.comp_sub, LinearMap.sub_comp]
  rw [leftOp_bracket B ⁅x, y⁆ z, rightOp_bracket_add B ⁅x, y⁆ z,
    rightOp_comp_leftOp_eq_neg B ⁅x, y⁆ z]
  abel

/-- Verification of axiom (R5) for `(inducedRho B, inducedTheta B, inducedDerivOp B)`. -/
theorem induced_r5 (B : LeibnizBimodule R L V) (x y z : L) :
    inducedTheta B x ((associatedLY R L).bracket y z) =
      inducedRho B y ∘ₗ inducedTheta B x z - inducedRho B z ∘ₗ inducedTheta B x y := by
  simp only [inducedTheta_apply, inducedRho_apply, associatedLY_bracket_apply, map_sub,
    LinearMap.sub_comp, LinearMap.comp_neg]
  rw [rightOp_bracket_add B y z, rightOp_bracket_add B z y]
  simp only [LinearMap.add_comp, LinearMap.comp_assoc]
  abel

/-- Verification of axiom (R6) for `(inducedRho B, inducedTheta B, inducedDerivOp B)`. -/
theorem induced_r6 (B : LeibnizBimodule R L V) (u v x y : L) :
    inducedDerivOp B u v ∘ₗ inducedTheta B x y - inducedTheta B x y ∘ₗ inducedDerivOp B u v =
      inducedTheta B ((associatedLY R L).triple u v x) y +
        inducedTheta B x ((associatedLY R L).triple u v y) := by
  simp only [associatedLY_triple_apply, map_neg, LinearMap.neg_apply, inducedDerivOp_apply,
    inducedTheta_apply, LinearMap.comp_neg, LinearMap.neg_comp, neg_neg]
  rw [rightOp_bracket_add B ⁅u, v⁆ x, rightOp_bracket_add B ⁅u, v⁆ y]
  simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]
  rw [← LinearMap.comp_assoc (rightOp B x) (leftOp B ⁅u, v⁆) (rightOp B y),
    rightOp_comp_leftOp_eq_neg B ⁅u, v⁆ y, LinearMap.neg_comp, LinearMap.comp_assoc,
    rightOp_comp_leftOp_eq_neg B ⁅u, v⁆ x, LinearMap.comp_neg]
  abel

/-- Verification of axiom (R7) for `(inducedRho B, inducedTheta B, inducedDerivOp B)`. -/
theorem induced_r7 (B : LeibnizBimodule R L V) (u x y z : L) :
    inducedTheta B u ((associatedLY R L).triple x y z) =
      inducedTheta B y z ∘ₗ inducedTheta B u x - inducedTheta B x z ∘ₗ inducedTheta B u y +
        inducedDerivOp B x y ∘ₗ inducedTheta B u z := by
  simp only [inducedTheta_apply, inducedDerivOp_apply, associatedLY_triple_apply, map_neg,
    LinearMap.comp_neg, LinearMap.neg_comp, neg_neg]
  rw [rightOp_bracket_add B ⁅x, y⁆ z]
  simp only [LinearMap.add_comp, LinearMap.comp_assoc]
  have h2 : rightOp B y ∘ₗ rightOp B x = rightOp B ⁅x, y⁆ - leftOp B x ∘ₗ rightOp B y :=
    eq_sub_of_add_eq (rightOp_bracket_add B x y).symm
  have hcomp :
      rightOp B z ∘ₗ (rightOp B y ∘ₗ (rightOp B x ∘ₗ rightOp B u)) -
        rightOp B z ∘ₗ (rightOp B x ∘ₗ (rightOp B y ∘ₗ rightOp B u)) =
        rightOp B z ∘ₗ (rightOp B ⁅x, y⁆ ∘ₗ rightOp B u) := by
    rw [← LinearMap.comp_assoc (rightOp B u) (rightOp B x) (rightOp B y), h2,
      LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc (rightOp B y ∘ₗ rightOp B u) (leftOp B x) (rightOp B z),
      rightOp_comp_leftOp_eq_neg B x z, LinearMap.neg_comp, LinearMap.comp_assoc]
    abel
  rw [hcomp]

/-- Every left representation `B : LeibnizBimodule R L V` of a left Leibniz algebra `L` induces a
representation of the associated Kinyon–Weinstein Lie-Yamaguti algebra `associatedLY R L` on `V`
with `ρ(x) = l(x) - r(x)`, `θ(x, y) = -(r(y) ∘ₗ r(x))`, and `D(x, y) = -l(⁅x, y⁆)`. -/
def inducedRepresentation (B : LeibnizBimodule R L V) :
    LieYamaguti.Representation (associatedLY R L) V where
  rho := inducedRho B
  theta := inducedTheta B
  derivOp := inducedDerivOp B
  r1 := induced_r1 B
  r2 := induced_r2 B
  r3 := induced_r3 B
  r4 := induced_r4 B
  r5 := induced_r5 B
  r6 := induced_r6 B
  r7 := induced_r7 B

/-- Definitional formula for `(inducedRepresentation B).rho`. -/
theorem inducedRepresentation_rho (B : LeibnizBimodule R L V) :
    (inducedRepresentation B).rho = inducedRho B := by rfl

/-- Definitional formula for `(inducedRepresentation B).theta`. -/
theorem inducedRepresentation_theta (B : LeibnizBimodule R L V) :
    (inducedRepresentation B).theta = inducedTheta B := by rfl

/-- Definitional formula for `(inducedRepresentation B).derivOp`. -/
theorem inducedRepresentation_derivOp (B : LeibnizBimodule R L V) :
    (inducedRepresentation B).derivOp = inducedDerivOp B := by rfl

/-- Operator-level evaluation of `(inducedRepresentation B).rho x`. -/
@[simp] theorem inducedRepresentation_rho_apply (B : LeibnizBimodule R L V) (x : L) :
    (inducedRepresentation B).rho x = leftOp B x - rightOp B x := by rfl

/-- Operator-level evaluation of `(inducedRepresentation B).theta x y`. -/
@[simp] theorem inducedRepresentation_theta_apply (B : LeibnizBimodule R L V) (x y : L) :
    (inducedRepresentation B).theta x y = -(rightOp B y ∘ₗ rightOp B x) := by rfl

/-- Operator-level evaluation of `(inducedRepresentation B).derivOp x y`. -/
@[simp] theorem inducedRepresentation_derivOp_apply (B : LeibnizBimodule R L V) (x y : L) :
    (inducedRepresentation B).derivOp x y = -(leftOp B ⁅x, y⁆) := by rfl

end InducedRepresentation

end Papers.arxiv_2501_16163
