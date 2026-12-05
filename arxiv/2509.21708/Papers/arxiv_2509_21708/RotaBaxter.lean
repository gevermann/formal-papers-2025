module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengming Bai, Li Guo, Yunhe Sheng, You
   Wang, "Braided dynamical groups, the dynamical Yang-Baxter equation and related structures",
   arXiv:2509.21708 (v1), https://arxiv.org/abs/2509.21708v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21708.MatchedPairs

/-!
# Relative Rota-Baxter Operators and Matched Pairs of Dynamical Groups

This module formalizes Section 3 of Bai, Guo, Sheng, and Wang (`arXiv:2509.21708v1`): actions of
dynamical semigroups and dynamical groups on constant dynamical groups, the semidirect product
`H ⋊_Φ G`, relative Rota-Baxter operators on dynamical groups, their graph characterization and
descendant dynamical groups, the pullback dynamical group factorization theorem, and the matched
pair induced by a relative Rota-Baxter operator.

## Main declarations

- `DynSemigroupAction`, `DynGroupAction`: actions of dynamical semigroups and dynamical groups on
  constant dynamical groups, together with derived unit and inverse laws.
- `semidirectDynGroup`: the semidirect product dynamical group `H ⋊_Φ G` (Proposition 3.2).
- `IsRelRotaBaxterOp`, `RelRotaBaxterOp`, `IsRelRotaBaxterOp.map_one`,
  `isRelRotaBaxterOp_iff_graph_isDynSubgroup`: relative Rota-Baxter operators, preservation of
  units (Lemma 3.4), and characterization via graphs in `H ⋊_Φ G` (Proposition 3.5).
- `descendantDynGroup`, `RelRotaBaxterOp.toDynGroupHom`: the descendant dynamical group `H_B` and
  the canonical dynamical group homomorphism `H_B → G` (Proposition 3.6).
- `xiEquiv`, `pullbackPhi`, `pullbackMul`, `pullbackInv`, `pullbackDynGroup`,
  `pullbackIsoSemidirect`, `pullbackDynGroup_isFactorization_iff`,
  `isRelRotaBaxterOp_iff_pullback_factorization`: repaired pullback dynamical group structure on
  `H × G` and the dynamical group factorization characterization (Theorem 3.7).
- `RelRotaBaxterOp.actL`, `RelRotaBaxterOp.actR`, `RelRotaBaxterOp.isMatchedPair`,
  `RelRotaBaxterOp.toMatchedPair`: the matched pair `(G, H_B, σ)` associated to a relative
  Rota-Baxter operator (Proposition 3.8).

## Source correspondence

- `DynGpYBE-final.tex` (`arXiv:2509.21708v1`): Section 3 (lines 1156–1348, `weak-act`,
  `action-1`, `action-2`, `semi-direct-product`, `semi-direct-phi`, `rRBO`, `pro-descendant`,
  `descendant-product`, `descendant-map`, `d-group-inverse`, `rRBO-fac`, `rRBO-mp`).

## Formalization Notes

- For the pullback dynamical group construction before Theorem `rRBO-fac` (lines 1278–1296), the
  source uses `ξ^λ_B(y, b)` instead of `ξ^{φ̃_B(λ, x, a)}_B(y, b)` in the product formula, uses
  `(ξ^λ_B)⁻¹` instead of `(ξ^{φ̃_B(λ, x, a)}_B)⁻¹` in the inverse formula `d-group-inverse`, and
  leaves the unit `(e_H, B(e_H)⁻^λ)` dependent on `λ` without requiring `B(e_H) = e_G`. The
  repaired definitions `pullbackMul`, `pullbackInv`, and `pullbackDynGroup` pull back
  `semidirectDynGroup Φ` along the dynamical set isomorphism `xiEquiv`, restoring dynamical
  associativity, dynamical inversion, and Theorem `rRBO-fac`.
-/

@[expose] public section

namespace Papers.arxiv_2509_21708

open CategoryTheory

universe u w

/-! ### Actions of dynamical semigroups and dynamical groups (Definition `weak-act`) -/

/-- An action of a dynamical semigroup `G` on a constant dynamical group `H` is a family of maps
`Φ_λ : G → (H → H)` satisfying equations `action-1` and `action-2` of Definition `weak-act`. -/
@[ext]
structure DynSemigroupAction {Λ : Type w} (G : DynSemigroup.{u} Λ) (H : ConstDynGroup.{u} Λ) :
    Type (max u w) where
  /-- The action map `Φ_λ(a)(x)`. -/
  act : Λ → G.carrier → H.carrier → H.carrier
  /-- Fiberwise homomorphism condition (`action-1`):
  `Φ_λ(a)(x ·_{φ_G(λ, a)} y) = Φ_λ(a)(x) ·_λ Φ_λ(a)(y)`. -/
  act_mul : ∀ (l : Λ) (a : G.carrier) (x y : H.carrier),
    act l a (H.mul (G.phi l a) x y) = H.mul l (act l a x) (act l a y)
  /-- Dynamical action law (`action-2`):
  `Φ_λ(a ∘_λ b)(x) = Φ_λ(a)(Φ_{φ_G(λ, a)}(b)(x))`. -/
  mul_act : ∀ (l : Λ) (a b : G.carrier) (x : H.carrier),
    act l (G.mul l a b) x = act l a (act (G.phi l a) b x)

/-- An action of a dynamical group `G` on a constant dynamical group `H` is a family of maps
`Φ_λ : G → Perm(H)` satisfying equations `action-1` and `action-2` of Definition `weak-act`. -/
@[ext]
structure DynGroupAction {Λ : Type w} (G : DynGroup.{u} Λ) (H : ConstDynGroup.{u} Λ) :
    Type (max u w) where
  /-- The permutation-valued action `Φ_λ(a) ∈ Perm(H)`. -/
  act : Λ → G.carrier → Equiv.Perm H.carrier
  /-- Fiberwise homomorphism condition (`action-1`):
  `Φ_λ(a)(x ·_{φ_G(λ, a)} y) = Φ_λ(a)(x) ·_λ Φ_λ(a)(y)`. -/
  act_mul : ∀ (l : Λ) (a : G.carrier) (x y : H.carrier),
    act l a (H.mul (G.phi l a) x y) = H.mul l (act l a x) (act l a y)
  /-- Dynamical action law (`action-2`):
  `Φ_λ(a ∘_λ b)(x) = Φ_λ(a)(Φ_{φ_G(λ, a)}(b)(x))`. -/
  mul_act : ∀ (l : Λ) (a b : G.carrier) (x : H.carrier),
    act l (G.mul l a b) x = act l a (act (G.phi l a) b x)

namespace DynGroupAction

variable {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ} (Φ : DynGroupAction G H)

/-- Forget invertibility to view a dynamical group action as a dynamical semigroup action. -/
def toSemigroupAction : DynSemigroupAction G.toDynSemigroup H where
  act l a x := Φ.act l a x
  act_mul := Φ.act_mul
  mul_act := Φ.mul_act

/-- The unit of `G` acts trivially: `Φ_λ(e_G)(x) = x`. -/
@[simp]
theorem one_act (l : Λ) (x : H.carrier) : Φ.act l G.one x = x := by
  have h := Φ.mul_act l G.one G.one x
  rw [G.mul_one, G.phi_one] at h
  exact ((Φ.act l G.one).injective h).symm

/-- Every element of `G` fixes the unit of `H`: `Φ_λ(a)(e_H) = e_H`. -/
@[simp]
theorem act_one (l : Λ) (a : G.carrier) : Φ.act l a H.one = H.one := by
  have h := Φ.act_mul l a H.one H.one
  rw [H.one_mul] at h
  exact (H.left_cancel ((H.mul_one l (Φ.act l a H.one)).trans h)).symm

/-- Left inverse action identity: `Φ_{φ_G(λ, a)}(ā^λ)(Φ_λ(a)(x)) = x`. -/
@[simp]
theorem act_inv_left (l : Λ) (a : G.carrier) (x : H.carrier) :
    Φ.act (G.phi l a) (G.inv l a) (Φ.act l a x) = x := by
  have h := Φ.mul_act (G.phi l a) (G.inv l a) a x
  rw [G.inv_mul, G.phi_inv, Φ.one_act] at h
  exact h.symm

/-- Right inverse action identity: `Φ_λ(a)(Φ_{φ_G(λ, a)}(ā^λ)(x)) = x`. -/
@[simp]
theorem act_inv_right (l : Λ) (a : G.carrier) (x : H.carrier) :
    Φ.act l a (Φ.act (G.phi l a) (G.inv l a) x) = x := by
  have h := Φ.mul_act l a (G.inv l a) x
  rw [G.mul_inv, Φ.one_act] at h
  exact h.symm

/-- The permutation inverse `(Φ_λ(a))⁻¹` equals `Φ_{φ_G(λ, a)}(ā^λ)`. -/
@[simp]
theorem act_symm_eq (l : Λ) (a : G.carrier) (x : H.carrier) :
    (Φ.act l a).symm x = Φ.act (G.phi l a) (G.inv l a) x := by
  apply (Φ.act l a).injective
  rw [Equiv.apply_symm_apply, Φ.act_inv_right]

/-- Compatibility with inverses in `H`: `Φ_λ(a)(x^{φ_G(λ, a)}) = (Φ_λ(a)(x))^λ`. -/
@[simp]
theorem act_inv (l : Λ) (a : G.carrier) (x : H.carrier) :
    Φ.act l a (H.inv (G.phi l a) x) = H.inv l (Φ.act l a x) := by
  apply H.left_cancel (l := l) (a := Φ.act l a x)
  rw [← Φ.act_mul, H.mul_inv, Φ.act_one, H.mul_inv]

end DynGroupAction

/-! ### Semidirect product dynamical group `H ⋊_Φ G` (Proposition 3.2) -/

/-- The semidirect product dynamical group `H ⋊_Φ G` associated to an action `Φ` of a dynamical
group `G` on a constant dynamical group `H` (Proposition 3.2, equations `semi-direct-product` and
`semi-direct-phi`). -/
def semidirectDynGroup {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) : DynGroup.{u} Λ where
  carrier := H.carrier × G.carrier
  phi l p := G.phi l p.2
  mul l p q := (H.mul l p.1 (Φ.act l p.2 q.1), G.mul l p.2 q.2)
  phi_mul l p q := G.phi_mul l p.2 q.2
  mul_assoc l p q r := by
    apply Prod.ext
    · dsimp only
      rw [Φ.act_mul, H.mul_assoc, ← Φ.mul_act]
    · exact G.mul_assoc l p.2 q.2 r.2
  one := (H.one, G.one)
  one_mul l p := by
    apply Prod.ext <;> simp
  mul_one l p := by
    apply Prod.ext <;> simp
  phi_one l := G.phi_one l
  inv l p := (Φ.act (G.phi l p.2) (G.inv l p.2) (H.inv l p.1), G.inv l p.2)
  mul_inv l p := by
    apply Prod.ext <;> simp
  inv_mul l p := by
    apply Prod.ext
    · dsimp only
      have h := Φ.act_mul (G.phi l p.2) (G.inv l p.2) (H.inv l p.1) p.1
      rw [G.phi_inv, H.inv_mul, Φ.act_one] at h
      exact h.symm
    · exact G.inv_mul l p.2

@[simp]
lemma semidirectDynGroup_phi {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (l : Λ) (p : H.carrier × G.carrier) :
    (semidirectDynGroup Φ).phi l p = G.phi l p.2 := rfl

@[simp]
lemma semidirectDynGroup_mul {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (l : Λ) (p q : H.carrier × G.carrier) :
    (semidirectDynGroup Φ).mul l p q =
      (H.mul l p.1 (Φ.act l p.2 q.1), G.mul l p.2 q.2) := rfl

@[simp]
lemma semidirectDynGroup_one {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) :
    (semidirectDynGroup Φ).one = (H.one, G.one) := rfl

@[simp]
lemma semidirectDynGroup_inv {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (l : Λ) (p : H.carrier × G.carrier) :
    (semidirectDynGroup Φ).inv l p =
      (Φ.act (G.phi l p.2) (G.inv l p.2) (H.inv l p.1), G.inv l p.2) := rfl

/-! ### Relative Rota-Baxter operators and descendant dynamical groups -/

/-- A map `B : H → G` is a relative Rota-Baxter operator on `G` with respect to `Φ` if
`B(x) ∘_λ B(y) = B(x ·_λ Φ_λ(B(x))(y))` for all `λ ∈ Λ` and `x, y ∈ H` (Definition 3.3, `rRBO`).
-/
def IsRelRotaBaxterOp {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (B : H.carrier → G.carrier) : Prop :=
  ∀ (l : Λ) (x y : H.carrier),
    G.mul l (B x) (B y) = B (H.mul l x (Φ.act l (B x) y))

lemma isRelRotaBaxterOp_def {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (B : H.carrier → G.carrier) :
    IsRelRotaBaxterOp Φ B =
      (∀ (l : Λ) (x y : H.carrier),
        G.mul l (B x) (B y) = B (H.mul l x (Φ.act l (B x) y))) := rfl

@[simp]
lemma isRelRotaBaxterOp_iff {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (B : H.carrier → G.carrier) :
    IsRelRotaBaxterOp Φ B ↔
      ∀ (l : Λ) (x y : H.carrier),
        G.mul l (B x) (B y) = B (H.mul l x (Φ.act l (B x) y)) := Iff.rfl

/-- A bundled relative Rota-Baxter operator `B : H → G` with respect to `Φ`. -/
@[ext]
structure RelRotaBaxterOp {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) : Type u where
  /-- The underlying map `B : H → G`. -/
  toFun : H.carrier → G.carrier
  /-- The relative Rota-Baxter identity (`rRBO`). -/
  isRBO : IsRelRotaBaxterOp Φ toFun

/-- Lemma 3.4: every relative Rota-Baxter operator sends `e_H` to `e_G` (assuming `Λ` is nonempty).
-/
theorem IsRelRotaBaxterOp.map_one {Λ : Type w} [Nonempty Λ] {G : DynGroup.{u} Λ}
    {H : ConstDynGroup.{u} Λ} {Φ : DynGroupAction G H} {B : H.carrier → G.carrier}
    (hB : IsRelRotaBaxterOp Φ B) : B H.one = G.one := by
  obtain ⟨l⟩ := ‹Nonempty Λ›
  have h := hB l H.one H.one
  rw [Φ.act_one, H.one_mul] at h
  exact (G.mul_self_eq_self_iff l (B H.one)).mp h

/-- Bundled version of Lemma 3.4: `R.toFun H.one = G.one`. -/
@[simp]
theorem RelRotaBaxterOp.map_one {Λ : Type w} [Nonempty Λ] {G : DynGroup.{u} Λ}
    {H : ConstDynGroup.{u} Λ} {Φ : DynGroupAction G H} (R : RelRotaBaxterOp Φ) :
    R.toFun H.one = G.one :=
  R.isRBO.map_one

/-- Image of the descendant inverse under a relative Rota-Baxter operator sending `e_H` to `e_G`. -/
theorem IsRelRotaBaxterOp.map_inv_of_map_one {Λ : Type w} {G : DynGroup.{u} Λ}
    {H : ConstDynGroup.{u} Λ} {Φ : DynGroupAction G H} {B : H.carrier → G.carrier}
    (hB : IsRelRotaBaxterOp Φ B) (hB1 : B H.one = G.one) (l : Λ) (x : H.carrier) :
    B (Φ.act (G.phi l (B x)) (G.inv l (B x)) (H.inv l x)) = G.inv l (B x) := by
  apply G.eq_inv_of_mul_eq_one
  rw [hB, Φ.act_inv_right, H.mul_inv, hB1]

/-- Image of the descendant inverse under a relative Rota-Baxter operator (assuming `Λ` nonempty).
-/
theorem IsRelRotaBaxterOp.map_inv {Λ : Type w} [Nonempty Λ] {G : DynGroup.{u} Λ}
    {H : ConstDynGroup.{u} Λ} {Φ : DynGroupAction G H} {B : H.carrier → G.carrier}
    (hB : IsRelRotaBaxterOp Φ B) (l : Λ) (x : H.carrier) :
    B (Φ.act (G.phi l (B x)) (G.inv l (B x)) (H.inv l x)) = G.inv l (B x) :=
  hB.map_inv_of_map_one hB.map_one l x

/-- Proposition 3.5: a map `B : H → G` is a relative Rota-Baxter operator with respect to `Φ` if
and only if its graph `Gr(B) = {(x, B(x)) | x ∈ H}` is a dynamical subgroup of `H ⋊_Φ G`. -/
theorem isRelRotaBaxterOp_iff_graph_isDynSubgroup {Λ : Type w} [Nonempty Λ]
    {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ} (Φ : DynGroupAction G H)
    (B : H.carrier → G.carrier) :
    IsRelRotaBaxterOp Φ B ↔
      IsDynSubgroup (semidirectDynGroup Φ) {p | p.2 = B p.1} := by
  constructor
  · intro hB
    refine ⟨?_, ?_, ?_⟩
    · intro l p q hp hq
      change G.mul l p.2 q.2 = B (H.mul l p.1 (Φ.act l p.2 q.1))
      rw [hp, hq]
      exact hB l p.1 q.1
    · change G.one = B H.one
      exact hB.map_one.symm
    · intro l p hp
      change G.inv l p.2 = B (Φ.act (G.phi l p.2) (G.inv l p.2) (H.inv l p.1))
      rw [hp]
      exact (hB.map_inv l p.1).symm
  · rintro ⟨hmul, -, -⟩ l x y
    exact hmul l (a := (x, B x)) (b := (y, B y)) rfl rfl

/-- Proposition 3.6 (`pro-descendant`): the descendant dynamical group `H_B` of a relative
Rota-Baxter operator `B : H → G`, with structure map `φ_B(λ, x) = φ_G(λ, B(x))` and product
`x ∘^B_λ y = x ·_λ Φ_λ(B(x))(y)`. -/
def descendantDynGroup {Λ : Type w} [Nonempty Λ] {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    {Φ : DynGroupAction G H} (R : RelRotaBaxterOp Φ) : DynGroup.{u} Λ where
  carrier := H.carrier
  phi l x := G.phi l (R.toFun x)
  mul l x y := H.mul l x (Φ.act l (R.toFun x) y)
  phi_mul l x y := by
    rw [← R.isRBO l x y, G.phi_mul]
  mul_assoc l x y z := by
    rw [Φ.act_mul, H.mul_assoc, ← Φ.mul_act, R.isRBO]
  one := H.one
  one_mul l x := by
    rw [R.map_one, Φ.one_act, H.one_mul]
  mul_one l x := by
    rw [Φ.act_one, H.mul_one]
  phi_one l := by
    rw [R.map_one, G.phi_one]
  inv l x := Φ.act (G.phi l (R.toFun x)) (G.inv l (R.toFun x)) (H.inv l x)
  mul_inv l x := by
    rw [Φ.act_inv_right, H.mul_inv]
  inv_mul l x := by
    rw [R.isRBO.map_inv l x]
    have h := Φ.act_mul (G.phi l (R.toFun x)) (G.inv l (R.toFun x)) (H.inv l x) x
    rw [G.phi_inv, H.inv_mul, Φ.act_one] at h
    exact h.symm

@[simp]
lemma descendantDynGroup_phi {Λ : Type w} [Nonempty Λ] {G : DynGroup.{u} Λ}
    {H : ConstDynGroup.{u} Λ} {Φ : DynGroupAction G H} (R : RelRotaBaxterOp Φ)
    (l : Λ) (x : H.carrier) :
    (descendantDynGroup R).phi l x = G.phi l (R.toFun x) := rfl

@[simp]
lemma descendantDynGroup_mul {Λ : Type w} [Nonempty Λ] {G : DynGroup.{u} Λ}
    {H : ConstDynGroup.{u} Λ} {Φ : DynGroupAction G H} (R : RelRotaBaxterOp Φ)
    (l : Λ) (x y : H.carrier) :
    (descendantDynGroup R).mul l x y = H.mul l x (Φ.act l (R.toFun x) y) := rfl

@[simp]
lemma descendantDynGroup_one {Λ : Type w} [Nonempty Λ] {G : DynGroup.{u} Λ}
    {H : ConstDynGroup.{u} Λ} {Φ : DynGroupAction G H} (R : RelRotaBaxterOp Φ) :
    (descendantDynGroup R).one = H.one := rfl

@[simp]
lemma descendantDynGroup_inv {Λ : Type w} [Nonempty Λ] {G : DynGroup.{u} Λ}
    {H : ConstDynGroup.{u} Λ} {Φ : DynGroupAction G H} (R : RelRotaBaxterOp Φ)
    (l : Λ) (x : H.carrier) :
    (descendantDynGroup R).inv l x =
      Φ.act (G.phi l (R.toFun x)) (G.inv l (R.toFun x)) (H.inv l x) := rfl

/-- A relative Rota-Baxter operator sends `Φ_{φ_G(λ, B(x))}(B(x)⁻^λ)(x^λ)` to `B(x)⁻^λ`. -/
@[simp]
theorem RelRotaBaxterOp.map_inv {Λ : Type w} [Nonempty Λ] {G : DynGroup.{u} Λ}
    {H : ConstDynGroup.{u} Λ} {Φ : DynGroupAction G H} (R : RelRotaBaxterOp Φ)
    (l : Λ) (x : H.carrier) :
    R.toFun (Φ.act (G.phi l (R.toFun x)) (G.inv l (R.toFun x)) (H.inv l x)) =
      G.inv l (R.toFun x) :=
  R.isRBO.map_inv l x

/-- A relative Rota-Baxter operator sends descendant inverses in `H_B` to inverses in `G`. -/
theorem RelRotaBaxterOp.map_descendant_inv {Λ : Type w} [Nonempty Λ] {G : DynGroup.{u} Λ}
    {H : ConstDynGroup.{u} Λ} {Φ : DynGroupAction G H} (R : RelRotaBaxterOp Φ)
    (l : Λ) (x : H.carrier) :
    R.toFun ((descendantDynGroup R).inv l x) = G.inv l (R.toFun x) :=
  R.map_inv l x

/-- Second part of Proposition 3.6 (`pro-descendant`): the constant-in-`λ` map `B̃(λ, x) = B(x)`
is a homomorphism of dynamical groups `H_B → G`. -/
def RelRotaBaxterOp.toDynGroupHom {Λ : Type w} [Nonempty Λ] {G : DynGroup.{u} Λ}
    {H : ConstDynGroup.{u} Λ} {Φ : DynGroupAction G H} (R : RelRotaBaxterOp Φ) :
    DynGroupHom (descendantDynGroup R) G where
  toFun _ x := R.toFun x
  map_phi _ _ := rfl
  map_mul l x y := (R.isRBO l x y).symm

@[simp]
lemma RelRotaBaxterOp.toDynGroupHom_toFun {Λ : Type w} [Nonempty Λ] {G : DynGroup.{u} Λ}
    {H : ConstDynGroup.{u} Λ} {Φ : DynGroupAction G H} (R : RelRotaBaxterOp Φ)
    (l : Λ) (x : H.carrier) :
    R.toDynGroupHom.toFun l x = R.toFun x := rfl

/-! ### Pullback dynamical group and factorization theorem (Theorem `rRBO-fac`) -/

/-- The family of bijections `ξ^λ_B(x, a) = (x, B(x) ∘_λ a)` on `H × G` with explicit inverse
`(ξ^λ_B)⁻¹(x, a) = (x, B(x)⁻^λ ∘_{φ_G(λ, B(x))} a)`. -/
def xiEquiv {Λ : Type w} (G : DynGroup.{u} Λ) (H : ConstDynGroup.{u} Λ)
    (B : H.carrier → G.carrier) (l : Λ) :
    H.carrier × G.carrier ≃ H.carrier × G.carrier where
  toFun p := (p.1, G.mul l (B p.1) p.2)
  invFun p := (p.1, G.mul (G.phi l (B p.1)) (G.inv l (B p.1)) p.2)
  left_inv p := by
    apply Prod.ext <;> simp
  right_inv p := by
    apply Prod.ext <;> simp

@[simp]
lemma xiEquiv_apply {Λ : Type w} (G : DynGroup.{u} Λ) (H : ConstDynGroup.{u} Λ)
    (B : H.carrier → G.carrier) (l : Λ) (p : H.carrier × G.carrier) :
    xiEquiv G H B l p = (p.1, G.mul l (B p.1) p.2) := rfl

@[simp]
lemma xiEquiv_symm_apply {Λ : Type w} (G : DynGroup.{u} Λ) (H : ConstDynGroup.{u} Λ)
    (B : H.carrier → G.carrier) (l : Λ) (p : H.carrier × G.carrier) :
    (xiEquiv G H B l).symm p = (p.1, G.mul (G.phi l (B p.1)) (G.inv l (B p.1)) p.2) := rfl

/-- The pullback dynamical structure map `φ̃_B(λ, x, a) = φ_G(λ, B(x) ∘_λ a)` on `H × G`. -/
def pullbackPhi {Λ : Type w} (G : DynGroup.{u} Λ) (H : ConstDynGroup.{u} Λ)
    (B : H.carrier → G.carrier) (l : Λ) (p : H.carrier × G.carrier) : Λ :=
  G.phi l (G.mul l (B p.1) p.2)

@[simp]
lemma pullbackPhi_apply {Λ : Type w} (G : DynGroup.{u} Λ) (H : ConstDynGroup.{u} Λ)
    (B : H.carrier → G.carrier) (l : Λ) (p : H.carrier × G.carrier) :
    pullbackPhi G H B l p = G.phi l (G.mul l (B p.1) p.2) := rfl

/-- Repaired pullback multiplication `*^B_λ` on `H × G`, transporting `semidirectDynGroup Φ` along
the dynamical set isomorphism `xiEquiv G H B`:
`p *^B_λ q = (ξ^λ_B)⁻¹(ξ^λ_B(p) ⋊_λ ξ^{φ̃_B(λ, p)}_B(q))`.
(In `DynGpYBE-final.tex` lines 1278–1285, the second factor used `λ` rather than `φ̃_B(λ, p)`.) -/
def pullbackMul {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (B : H.carrier → G.carrier)
    (l : Λ) (p q : H.carrier × G.carrier) : H.carrier × G.carrier :=
  (xiEquiv G H B l).symm
    ((semidirectDynGroup Φ).mul l (xiEquiv G H B l p)
      (xiEquiv G H B (pullbackPhi G H B l p) q))

/-- Repaired pullback inverse on `H × G`:
`p^λ = (ξ^{φ̃_B(λ, p)}_B)⁻¹((ξ^λ_B(p))^λ)`.
(In `DynGpYBE-final.tex` line 1294, `(ξ^λ_B)⁻¹` was used instead of `(ξ^{φ̃_B(λ, p)}_B)⁻¹`.) -/
def pullbackInv {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (B : H.carrier → G.carrier)
    (l : Λ) (p : H.carrier × G.carrier) : H.carrier × G.carrier :=
  (xiEquiv G H B (pullbackPhi G H B l p)).symm
    ((semidirectDynGroup Φ).inv l (xiEquiv G H B l p))

/-- Intertwining identity `ξ^λ_B(p *^B_λ q) = ξ^λ_B(p) ⋊_λ ξ^{φ̃_B(λ, p)}_B(q)`. -/
theorem xiEquiv_pullbackMul {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (B : H.carrier → G.carrier)
    (l : Λ) (p q : H.carrier × G.carrier) :
    xiEquiv G H B l (pullbackMul Φ B l p q) =
      (semidirectDynGroup Φ).mul l (xiEquiv G H B l p)
        (xiEquiv G H B (pullbackPhi G H B l p) q) :=
  (xiEquiv G H B l).apply_symm_apply _

/-- Explicit coordinate formula for the repaired pullback multiplication `pullbackMul`. -/
theorem pullbackMul_apply {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (B : H.carrier → G.carrier)
    (l : Λ) (x y : H.carrier) (a b : G.carrier) :
    pullbackMul Φ B l (x, a) (y, b) =
      (H.mul l x (Φ.act l (G.mul l (B x) a) y),
        G.mul (G.phi l (B (H.mul l x (Φ.act l (G.mul l (B x) a) y))))
          (G.inv l (B (H.mul l x (Φ.act l (G.mul l (B x) a) y))))
          (G.mul l (G.mul l (B x) a) (G.mul (G.phi l (G.mul l (B x) a)) (B y) b))) := rfl

/-- Morphism property of `pullbackMul` with respect to `pullbackPhi`. -/
theorem pullbackPhi_mul {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (B : H.carrier → G.carrier)
    (l : Λ) (p q : H.carrier × G.carrier) :
    pullbackPhi G H B l (pullbackMul Φ B l p q) =
      pullbackPhi G H B (pullbackPhi G H B l p) q := by
  have h := congrArg Prod.snd (xiEquiv_pullbackMul Φ B l p q)
  simp only [xiEquiv_apply, semidirectDynGroup_mul] at h
  simp only [pullbackPhi_apply, h, G.phi_mul]

/-- Dynamical associativity of `pullbackMul`. -/
theorem pullbackMul_assoc {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (B : H.carrier → G.carrier)
    (l : Λ) (p q r : H.carrier × G.carrier) :
    pullbackMul Φ B l p (pullbackMul Φ B (pullbackPhi G H B l p) q r) =
      pullbackMul Φ B l (pullbackMul Φ B l p q) r := by
  apply (xiEquiv G H B l).injective
  rw [xiEquiv_pullbackMul, xiEquiv_pullbackMul, xiEquiv_pullbackMul, xiEquiv_pullbackMul,
    pullbackPhi_mul]
  exact (semidirectDynGroup Φ).mul_assoc l (xiEquiv G H B l p)
    (xiEquiv G H B (pullbackPhi G H B l p) q)
    (xiEquiv G H B (pullbackPhi G H B (pullbackPhi G H B l p) q) r)

/-- When `B(e_H) = e_G`, `ξ^λ_B` fixes `(e_H, e_G)`. -/
theorem xiEquiv_one_of_map_one {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    {B : H.carrier → G.carrier} (hB1 : B H.one = G.one) (l : Λ) :
    xiEquiv G H B l (H.one, G.one) = (H.one, G.one) := by
  simp [hB1]

/-- When `B(e_H) = e_G`, `(ξ^λ_B)⁻¹` fixes `(e_H, e_G)`. -/
theorem xiEquiv_symm_one_of_map_one {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    {B : H.carrier → G.carrier} (hB1 : B H.one = G.one) (l : Λ) :
    (xiEquiv G H B l).symm (H.one, G.one) = (H.one, G.one) := by
  simp [hB1]

/-- Repaired pullback dynamical group on `H × G` for any map `B : H → G` satisfying `B(e_H) = e_G`.
This is the transport of `semidirectDynGroup Φ` along `xiEquiv G H B` (repairing lines 1278–1296
of `DynGpYBE-final.tex`, where the `λ`-independent unit requires `B(e_H) = e_G` and the product
and inverse require parameter shifts by `pullbackPhi`). -/
def pullbackDynGroup {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (B : H.carrier → G.carrier) (hB1 : B H.one = G.one) :
    DynGroup.{u} Λ where
  carrier := H.carrier × G.carrier
  phi := pullbackPhi G H B
  mul := pullbackMul Φ B
  phi_mul := pullbackPhi_mul Φ B
  mul_assoc := pullbackMul_assoc Φ B
  one := (H.one, G.one)
  one_mul l p := by
    apply (xiEquiv G H B l).injective
    have hphi1 : pullbackPhi G H B l (H.one, G.one) = l := by simp [hB1]
    rw [xiEquiv_pullbackMul, xiEquiv_one_of_map_one hB1, hphi1]
    exact (semidirectDynGroup Φ).one_mul l (xiEquiv G H B l p)
  mul_one l p := by
    apply (xiEquiv G H B l).injective
    rw [xiEquiv_pullbackMul, xiEquiv_one_of_map_one hB1]
    exact (semidirectDynGroup Φ).mul_one l (xiEquiv G H B l p)
  phi_one l := by simp [hB1]
  inv := pullbackInv Φ B
  mul_inv l p := by
    apply (xiEquiv G H B l).injective
    rw [xiEquiv_pullbackMul, xiEquiv_one_of_map_one hB1]
    have hxi_inv :
        xiEquiv G H B (pullbackPhi G H B l p) (pullbackInv Φ B l p) =
          (semidirectDynGroup Φ).inv l (xiEquiv G H B l p) :=
      (xiEquiv G H B (pullbackPhi G H B l p)).apply_symm_apply _
    exact (congrArg ((semidirectDynGroup Φ).mul l (xiEquiv G H B l p)) hxi_inv).trans
      ((semidirectDynGroup Φ).mul_inv l (xiEquiv G H B l p))
  inv_mul l p := by
    apply (xiEquiv G H B (pullbackPhi G H B l p)).injective
    rw [xiEquiv_pullbackMul, xiEquiv_one_of_map_one hB1]
    have hxi_inv :
        xiEquiv G H B (pullbackPhi G H B l p) (pullbackInv Φ B l p) =
          (semidirectDynGroup Φ).inv l (xiEquiv G H B l p) :=
      (xiEquiv G H B (pullbackPhi G H B l p)).apply_symm_apply _
    have hphi_inv : pullbackPhi G H B (pullbackPhi G H B l p) (pullbackInv Φ B l p) = l := by
      exact (congrArg ((semidirectDynGroup Φ).phi (pullbackPhi G H B l p)) hxi_inv).trans
        ((semidirectDynGroup Φ).phi_inv l (xiEquiv G H B l p))
    rw [hphi_inv]
    exact (congrArg (fun u ↦ (semidirectDynGroup Φ).mul (pullbackPhi G H B l p) u
      (xiEquiv G H B l p)) hxi_inv).trans
      ((semidirectDynGroup Φ).inv_mul l (xiEquiv G H B l p))

@[simp]
lemma pullbackDynGroup_phi {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (B : H.carrier → G.carrier) (hB1 : B H.one = G.one)
    (l : Λ) (p : H.carrier × G.carrier) :
    (pullbackDynGroup Φ B hB1).phi l p = pullbackPhi G H B l p := rfl

@[simp]
lemma pullbackDynGroup_mul {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (B : H.carrier → G.carrier) (hB1 : B H.one = G.one)
    (l : Λ) (p q : H.carrier × G.carrier) :
    (pullbackDynGroup Φ B hB1).mul l p q = pullbackMul Φ B l p q := rfl

@[simp]
lemma pullbackDynGroup_one {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (B : H.carrier → G.carrier) (hB1 : B H.one = G.one) :
    (pullbackDynGroup Φ B hB1).one = (H.one, G.one) := rfl

@[simp]
lemma pullbackDynGroup_inv {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (B : H.carrier → G.carrier) (hB1 : B H.one = G.one)
    (l : Λ) (p : H.carrier × G.carrier) :
    (pullbackDynGroup Φ B hB1).inv l p = pullbackInv Φ B l p := rfl

/-- The family `xiEquiv G H B` yields an explicit isomorphism of dynamical groups between
`pullbackDynGroup Φ B hB1` and `semidirectDynGroup Φ`. -/
def pullbackIsoSemidirect {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) (B : H.carrier → G.carrier) (hB1 : B H.one = G.one) :
    pullbackDynGroup Φ B hB1 ≅ semidirectDynGroup Φ where
  hom :=
    { toFun := fun l p ↦ xiEquiv G H B l p
      map_phi := fun _ _ ↦ rfl
      map_mul := fun l p q ↦ xiEquiv_pullbackMul Φ B l p q }
  inv :=
    { toFun := fun l p ↦ (xiEquiv G H B l).symm p
      map_phi := fun l p ↦
        congrArg ((semidirectDynGroup Φ).phi l) ((xiEquiv G H B l).apply_symm_apply p)
      map_mul := fun l p q ↦ by
        apply (xiEquiv G H B l).injective
        have hphi :
            pullbackPhi G H B l ((xiEquiv G H B l).symm p) =
              (semidirectDynGroup Φ).phi l p :=
          congrArg ((semidirectDynGroup Φ).phi l) ((xiEquiv G H B l).apply_symm_apply p)
        have h1 :
            xiEquiv G H B l ((xiEquiv G H B l).symm ((semidirectDynGroup Φ).mul l p q)) =
              (semidirectDynGroup Φ).mul l p q :=
          (xiEquiv G H B l).apply_symm_apply _
        have h2 :
            xiEquiv G H B l (pullbackMul Φ B l ((xiEquiv G H B l).symm p)
                ((xiEquiv G H B ((semidirectDynGroup Φ).phi l p)).symm q)) =
              (semidirectDynGroup Φ).mul l p q := by
          refine (xiEquiv_pullbackMul Φ B l _ _).trans ?_
          rw [hphi]
          exact congrArg₂ ((semidirectDynGroup Φ).mul l)
            ((xiEquiv G H B l).apply_symm_apply p)
            ((xiEquiv G H B ((semidirectDynGroup Φ).phi l p)).apply_symm_apply q)
        exact h1.trans h2.symm }
  hom_inv_id := by
    ext l p
    exact (xiEquiv G H B l).symm_apply_apply p
  inv_hom_id := by
    ext l p
    exact (xiEquiv G H B l).apply_symm_apply p

/-- In `pullbackDynGroup Φ B hB1`, every element `(x, a)` factors as `(x, e_G) *^B_λ (e_H, a)`. -/
theorem pullbackMul_factor {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ}
    (Φ : DynGroupAction G H) {B : H.carrier → G.carrier} (hB1 : B H.one = G.one)
    (l : Λ) (x : H.carrier) (a : G.carrier) :
    pullbackMul Φ B l (x, G.one) (H.one, a) = (x, a) := by
  apply (xiEquiv G H B l).injective
  rw [xiEquiv_pullbackMul]
  simp [hB1]

/-- For any `B` with `B(e_H) = e_G`, `{e_H} × G` is a dynamical subgroup of
`pullbackDynGroup Φ B hB1`. -/
theorem isDynSubgroup_one_prod_pullback {Λ : Type w} {G : DynGroup.{u} Λ}
    {H : ConstDynGroup.{u} Λ} (Φ : DynGroupAction G H) {B : H.carrier → G.carrier}
    (hB1 : B H.one = G.one) :
    IsDynSubgroup (pullbackDynGroup Φ B hB1) {p | p.1 = H.one} := by
  refine ⟨?_, rfl, ?_⟩
  · intro l p q hp hq
    rcases p with ⟨x, a⟩
    rcases q with ⟨y, b⟩
    change x = H.one at hp
    change y = H.one at hq
    subst hp
    subst hq
    change (pullbackMul Φ B l (H.one, a) (H.one, b)).1 = H.one
    simp [pullbackMul]
  · intro l p hp
    rcases p with ⟨x, a⟩
    change x = H.one at hp
    subst hp
    change (pullbackInv Φ B l (H.one, a)).1 = H.one
    simp [pullbackInv]

/-- Theorem 3.7 (`rRBO-fac`, fixed-unit form): for any `B : H → G` with `B(e_H) = e_G`, the
repaired pullback dynamical group `pullbackDynGroup Φ B hB1` factors into `H × {e_G}` and
`{e_H} × G` if and only if `B` is a relative Rota-Baxter operator. -/
theorem pullbackDynGroup_isFactorization_iff {Λ : Type w} {G : DynGroup.{u} Λ}
    {H : ConstDynGroup.{u} Λ} (Φ : DynGroupAction G H) (B : H.carrier → G.carrier)
    (hB1 : B H.one = G.one) :
    (pullbackDynGroup Φ B hB1).IsFactorization {p | p.2 = G.one} {p | p.1 = H.one} ↔
      IsRelRotaBaxterOp Φ B := by
  constructor
  · rintro ⟨⟨hmul, -, -⟩, -, -, -⟩ l x y
    have hmem : (pullbackMul Φ B l (x, G.one) (y, G.one)).2 = G.one :=
      hmul l (a := (x, G.one)) (b := (y, G.one)) rfl rfl
    have hxi := xiEquiv_pullbackMul Φ B l (x, G.one) (y, G.one)
    have hfst : (pullbackMul Φ B l (x, G.one) (y, G.one)).1 =
        H.mul l x (Φ.act l (B x) y) := by
      have h1 := congrArg Prod.fst hxi
      simpa using h1
    have hsnd := congrArg Prod.snd hxi
    simpa [hfst, hmem] using hsnd.symm
  · intro hB
    refine ⟨⟨?_, rfl, ?_⟩, isDynSubgroup_one_prod_pullback Φ hB1, ?_, ?_⟩
    · intro l p q hp hq
      rcases p with ⟨x, a⟩
      rcases q with ⟨y, b⟩
      change a = G.one at hp
      change b = G.one at hq
      subst hp
      subst hq
      change (pullbackMul Φ B l (x, G.one) (y, G.one)).2 = G.one
      have hxi :
          xiEquiv G H B l (pullbackMul Φ B l (x, G.one) (y, G.one)) =
            xiEquiv G H B l (H.mul l x (Φ.act l (B x) y), G.one) := by
        rw [xiEquiv_pullbackMul]
        simp [hB l x y]
      exact congrArg Prod.snd ((xiEquiv G H B l).injective hxi)
    · intro l p hp
      rcases p with ⟨x, a⟩
      change a = G.one at hp
      subst hp
      change (pullbackInv Φ B l (x, G.one)).2 = G.one
      set x' := Φ.act (G.phi l (B x)) (G.inv l (B x)) (H.inv l x)
      have hBx' : B x' = G.inv l (B x) := hB.map_inv_of_map_one hB1 l x
      have hxi :
          xiEquiv G H B (pullbackPhi G H B l (x, G.one)) (pullbackInv Φ B l (x, G.one)) =
            xiEquiv G H B (pullbackPhi G H B l (x, G.one)) (x', G.one) := by
        refine ((xiEquiv G H B (pullbackPhi G H B l (x, G.one))).apply_symm_apply _).trans ?_
        simp [x', hBx']
      exact congrArg Prod.snd
        ((xiEquiv G H B (pullbackPhi G H B l (x, G.one))).injective hxi)
    · ext p
      rcases p with ⟨x, a⟩
      change (a = G.one ∧ x = H.one) ↔ (x, a) = (H.one, G.one)
      rw [Prod.mk.injEq, and_comm]
    · intro l p
      rcases p with ⟨x, a⟩
      exact ⟨(x, G.one), rfl, (H.one, a), rfl, pullbackMul_factor Φ hB1 l x a⟩

/-- Theorem 3.7 (`rRBO-fac`, unbundled form): assuming `Λ` is nonempty, `B : H → G` is a relative
Rota-Baxter operator if and only if `(pullbackPhi G H B, pullbackMul Φ B, (e_H, e_G))` defines a
dynamical group factoring into `H × {e_G}` and `{e_H} × G`. -/
theorem isRelRotaBaxterOp_iff_pullback_factorization {Λ : Type w} [Nonempty Λ]
    {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ} (Φ : DynGroupAction G H)
    (B : H.carrier → G.carrier) :
    IsRelRotaBaxterOp Φ B ↔
      ∃ h : IsDynGroupOps (pullbackPhi G H B) (pullbackMul Φ B) (H.one, G.one),
        (DynGroup.ofOps h).IsFactorization {p | p.2 = G.one} {p | p.1 = H.one} := by
  constructor
  · intro hB
    let P := pullbackDynGroup Φ B hB.map_one
    have hP : IsDynGroupOps (pullbackPhi G H B) (pullbackMul Φ B) (H.one, G.one) :=
      P.isDynGroupOps
    have hfacP : P.IsFactorization {p | p.2 = G.one} {p | p.1 = H.one} :=
      (pullbackDynGroup_isFactorization_iff Φ B hB.map_one).mpr hB
    refine ⟨hP, ?_⟩
    have hinv : ∀ (l : Λ) (p : H.carrier × G.carrier),
        (DynGroup.ofOps hP).inv l p = P.inv l p := fun l p ↦
      P.eq_inv_of_mul_eq_one ((DynGroup.ofOps hP).mul_inv l p)
    rcases hfacP with ⟨⟨hmul₁, hone₁, hinv₁⟩, ⟨hmul₂, hone₂, hinv₂⟩, hinter, hprod⟩
    refine ⟨⟨hmul₁, hone₁, fun l {p} hp ↦ ?_⟩, ⟨hmul₂, hone₂, fun l {p} hp ↦ ?_⟩, hinter, hprod⟩
    · exact (hinv l p).symm ▸ hinv₁ l hp
    · exact (hinv l p).symm ▸ hinv₂ l hp
  · rintro ⟨h, ⟨⟨hmul, -, -⟩, -, -, -⟩⟩ l x y
    have hmem : (pullbackMul Φ B l (x, G.one) (y, G.one)).2 = G.one :=
      hmul l (a := (x, G.one)) (b := (y, G.one)) rfl rfl
    have hxi := xiEquiv_pullbackMul Φ B l (x, G.one) (y, G.one)
    have hfst : (pullbackMul Φ B l (x, G.one) (y, G.one)).1 =
        H.mul l x (Φ.act l (B x) y) := by
      have h1 := congrArg Prod.fst hxi
      simpa using h1
    have hsnd := congrArg Prod.snd hxi
    simpa [hfst, hmem] using hsnd.symm

/-! ### Matched pair induced by a relative Rota-Baxter operator (Proposition `rRBO-mp`) -/

namespace RelRotaBaxterOp

variable {Λ : Type w} {G : DynGroup.{u} Λ} {H : ConstDynGroup.{u} Λ} {Φ : DynGroupAction G H}

/-- The left action `a ⇀^λ x = Φ_λ(a)(x)` of the matched pair `(G, H_B, σ)` (Proposition
`rRBO-mp`). -/
def actL (_R : RelRotaBaxterOp Φ) (l : Λ) (a : G.carrier) (x : H.carrier) : H.carrier :=
  Φ.act l a x

@[simp]
lemma actL_apply (R : RelRotaBaxterOp Φ) (l : Λ) (a : G.carrier) (x : H.carrier) :
    R.actL l a x = Φ.act l a x := rfl

/-- The right action
`a ↼^{φ_G(λ, a)} x = B(Φ_λ(a)(x))⁻^λ ∘_{φ_G(λ, B(Φ_λ(a)(x)))} (a ∘_λ B(x))`
of the matched pair `(G, H_B, σ)` (Proposition `rRBO-mp`). -/
def actR (R : RelRotaBaxterOp Φ) (l : Λ) (a : G.carrier) (x : H.carrier) : G.carrier :=
  G.mul (G.phi l (R.toFun (Φ.act l a x))) (G.inv l (R.toFun (Φ.act l a x)))
    (G.mul l a (R.toFun x))

@[simp]
lemma actR_apply (R : RelRotaBaxterOp Φ) (l : Λ) (a : G.carrier) (x : H.carrier) :
    R.actR l a x =
      G.mul (G.phi l (R.toFun (Φ.act l a x))) (G.inv l (R.toFun (Φ.act l a x)))
        (G.mul l a (R.toFun x)) := rfl

/-- The double structure map of `(G, H_B)` equals `pullbackPhi G H R.toFun`. -/
theorem doublePhi_eq_pullbackPhi [Nonempty Λ] (R : RelRotaBaxterOp Φ) :
    doublePhi G (descendantDynGroup R) = pullbackPhi G H R.toFun := by
  funext l p
  exact (G.phi_mul l (R.toFun p.1) p.2).symm

/-- The double multiplication of `(G, H_B, R.actL, R.actR)` equals `pullbackMul Φ R.toFun`. -/
theorem doubleMul_eq_pullbackMul [Nonempty Λ] (R : RelRotaBaxterOp Φ) :
    doubleMul G (descendantDynGroup R) R.actL R.actR = pullbackMul Φ R.toFun := by
  have hpt : ∀ (l : Λ) (x y : H.carrier) (a b : G.carrier),
      doubleMul G (descendantDynGroup R) R.actL R.actR l (x, a) (y, b) =
        pullbackMul Φ R.toFun l (x, a) (y, b) := by
    intro l x y a b
    set l₁ := G.phi l (R.toFun x)
    set y' := Φ.act l₁ a y
    set z := H.mul l x (Φ.act l (G.mul l (R.toFun x) a) y)
    have hz : H.mul l x (Φ.act l (R.toFun x) y') = z := by
      simp only [z, y', l₁]
      rw [Φ.mul_act]
    have hRz : R.toFun z = G.mul l (R.toFun x) (R.toFun y') := by
      rw [← hz, ← R.isRBO l x y']
    change
      (H.mul l x (Φ.act l (R.toFun x) y'),
        G.mul (G.phi l (R.toFun (H.mul l x (Φ.act l (R.toFun x) y'))))
          (G.mul (G.phi l₁ (R.toFun y')) (G.inv l₁ (R.toFun y'))
            (G.mul l₁ a (R.toFun y))) b) =
      (z, G.mul (G.phi l (R.toFun z)) (G.inv l (R.toFun z))
        (G.mul l (G.mul l (R.toFun x) a) (G.mul (G.phi l (G.mul l (R.toFun x) a)) (R.toFun y) b)))
    apply Prod.ext
    · exact hz
    · apply G.left_cancel (l := l) (a := R.toFun z)
      rw [hz, G.mul_inv_cancel_left, G.mul_assoc, hRz,
        ← G.mul_assoc l (R.toFun x) (R.toFun y'), G.mul_inv_cancel_left,
        G.mul_assoc, G.mul_assoc]
  funext l p q
  exact hpt l p.1 q.1 p.2 q.2

/-- Proposition 3.8 (`rRBO-mp`): `(G, H_B, R.actL, R.actR)` satisfies the matched pair axioms. -/
theorem isMatchedPair [Nonempty Λ] (R : RelRotaBaxterOp Φ) :
    IsMatchedPairDynGroup G (descendantDynGroup R) R.actL R.actR := by
  apply (isMatchedPairDynGroup_iff_double_isDynGroupOps G (descendantDynGroup R)
    R.actL R.actR).mpr
  have h : IsDynGroupOps (pullbackPhi G H R.toFun) (pullbackMul Φ R.toFun) (H.one, G.one) :=
    (pullbackDynGroup Φ R.toFun R.map_one).isDynGroupOps
  rw [R.doublePhi_eq_pullbackPhi, R.doubleMul_eq_pullbackMul]
  exact h

/-- Proposition 3.8 (`rRBO-mp`): the bundled matched pair `(G, H_B, σ)` associated to a relative
Rota-Baxter operator `R : H → G`. -/
def toMatchedPair [Nonempty Λ] (R : RelRotaBaxterOp Φ) :
    MatchedPairDynGroup G (descendantDynGroup R) where
  actL := R.actL
  actR := R.actR
  isMatchedPair := R.isMatchedPair

@[simp]
lemma toMatchedPair_actL [Nonempty Λ] (R : RelRotaBaxterOp Φ) :
    R.toMatchedPair.actL = R.actL := rfl

@[simp]
lemma toMatchedPair_actR [Nonempty Λ] (R : RelRotaBaxterOp Φ) :
    R.toMatchedPair.actR = R.actR := rfl

end RelRotaBaxterOp

end Papers.arxiv_2509_21708
