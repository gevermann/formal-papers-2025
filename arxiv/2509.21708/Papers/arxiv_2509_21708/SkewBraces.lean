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

public import Papers.arxiv_2509_21708.PostGroups
public import PaperLib.Algebra.YangBaxter.SkewBrace

/-!
# Dynamical Skew Braces and Isomorphism with Dynamical Post-Groups

This module formalizes Section 5 of Bai, Guo, Sheng, and Wang (`arXiv:2509.21708v1`): the
unit-coincidence theorem for dynamical skew braces, dynamical skew braces and dynamical braces,
their inverse identity, homomorphisms and the category `DSB`, the mutually inverse constructions
between dynamical post-groups and dynamical skew braces, the isomorphisms of categories
`DPG ≅ DSB` and `DSB ≅ BDG`, the induced solutions of the dynamical Yang-Baxter equation, and the
interoperability bridge with classical skew left braces `SkewLeftBrace`.

## Main declarations

- `dynSkewBrace_circMul_dotOne`, `dynSkewBrace_units_eq`: unit coincidence between the constant
  dynamical group and dynamical group operations under `d-skew-brace-equ` when `Λ` is nonempty.
- `DynSkewBrace`, `DynSkewBrace.toConstDynGroup`, `DynSkewBrace.toDynGroup`,
  `DynSkewBrace.ext_fields`, `DynSkewBrace.IsBrace`: dynamical skew braces and dynamical braces
  (Definition 5.1, eq. `d-skew-brace-equ`).
- `DynSkewBrace.dotInv_circMul`: inverse identity
  `(a ∘_λ b)^λ = a^λ ·_λ (a ∘_λ b^{φ_G(λ, a)}) ·_λ a^λ` (Lemma 5.3, eq. `equ-d-brace`).
- `DynSkewBraceHom`, `instCategoryDynSkewBrace`, `dynSkewBrace_hom_ext`: homomorphisms of dynamical
  skew braces and the category `DSB` (Definition 5.4, eq. `homo-d-skew-brace2`).
- `DynPostGroup.toDynSkewBrace`, `DynPostGroupHom.toDynSkewBraceHom`,
  `DynSkewBrace.toDynPostGroup`, `DynSkewBraceHom.toDynPostGroupHom`,
  `DynSkewBrace.isBrace_iff_toDynPostGroup_isPreGroup`,
  `DynPostGroup.isPreGroup_iff_toDynSkewBrace_isBrace`: mutually inverse object and morphism
  constructions between `DPG` and `DSB` (Propositions `dpg-dsb` and `dsb-dpg`).
- `functorF`, `functorG`, `toDynPostGroup_toDynSkewBrace`, `toDynSkewBrace_toDynPostGroup`,
  `functorF_comp_functorG`, `functorG_comp_functorF`, `dpgEquivDsb`,
  `functorG_comp_functorY_comp_functorP_comp_functorF`,
  `functorP_comp_functorF_comp_functorG_comp_functorY`, `dsbEquivBdg`: strict isomorphisms and
  categorical equivalences `DPG ≅ DSB` and `DSB ≅ BDG` (Theorem 5.7).
- `DynSkewBrace.RG`, `DynSkewBrace.RG_apply`, `DynSkewBrace.isLeftNondegenerateDYBE_RG`,
  `DynSkewBrace.isNondegenerateDYBE_RG_of_isConstant`: dynamical Yang-Baxter equation solutions
  associated to dynamical skew braces (Corollary `d-skew-brace-solution`).
- `DynSkewBrace.ofSkewLeftBrace`, `DynSkewBrace.ofSkewLeftBrace_RG`,
  `DynSkewBrace.fiberSkewLeftBrace`, `DynSkewBrace.fiberSkewLeftBrace_toBraidSolution`: bridge
  connecting constant dynamical skew braces to classical `SkewLeftBrace` structures and
  Guarnieri-Vendramin braid solutions.

## Source correspondence

- `DynGpYBE-final.tex` (`arXiv:2509.21708v1`): Section 5 (lines 1764–1943, `d-skew-brace-equ`,
  Lemma 5.3 `equ-d-brace`, Definition 5.4 `homo-d-skew-brace2`, Proposition `dpg-dsb`,
  Proposition `dsb-dpg`, Theorem 5.7, and Corollary `d-skew-brace-solution`).

## Formalization Notes

- In Corollary `d-skew-brace-solution` (lines 1936–1942), left non-degeneracy holds
  unconditionally for every dynamical skew brace (`DynSkewBrace.isLeftNondegenerateDYBE_RG`),
  while full non-degeneracy holds in the constant case
  (`DynSkewBrace.isNondegenerateDYBE_RG_of_isConstant`) and can fail for non-constant dynamical
  skew braces, reflecting the sharp form of Theorem `braided-solution`. Counterexamples are
  formalized in `FiniteExamplesAndErrata.lean` and documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2509_21708

open CategoryTheory

universe u w

/-! ### Unit coincidence and dynamical skew braces (Definition 5.1) -/

/-- Under the skew-brace compatibility law `d-skew-brace-equ` on a constant dynamical group `H`,
right multiplication by `H.one` under `circMul` is the identity: `a ∘_λ e_H = a`. -/
theorem dynSkewBrace_circMul_dotOne {Λ : Type w} (H : ConstDynGroup.{u} Λ)
    (phi : Λ → H.carrier → Λ) (circMul : Λ → H.carrier → H.carrier → H.carrier)
    (hcompat : ∀ (l : Λ) (a b c : H.carrier),
      circMul l a (H.mul (phi l a) b c) =
        H.mul l (H.mul l (circMul l a b) (H.inv l a)) (circMul l a c))
    (l : Λ) (a : H.carrier) : circMul l a H.one = a := by
  have h := hcompat l a H.one H.one
  rw [H.one_mul] at h
  have h1 : H.mul l H.one (circMul l a H.one) =
      H.mul l (H.mul l (circMul l a H.one) (H.inv l a)) (circMul l a H.one) := by
    rw [H.one_mul]
    exact h
  have h2 : H.one = H.mul l (circMul l a H.one) (H.inv l a) := H.right_cancel h1
  have h3 : H.mul l a (H.inv l a) = H.mul l (circMul l a H.one) (H.inv l a) := by
    rw [H.mul_inv]
    exact h2
  exact (H.right_cancel h3).symm

/-- Unit-coincidence theorem for Definition 5.1: whenever `Λ` is nonempty, any constant dynamical
group `H` and dynamical group operations `(phi, circMul, circOne)` on `H.carrier` satisfying the
compatibility law `d-skew-brace-equ` necessarily share the same unit element (`circOne = H.one`).
-/
theorem dynSkewBrace_units_eq {Λ : Type w} [Nonempty Λ] (H : ConstDynGroup.{u} Λ)
    (phi : Λ → H.carrier → Λ) (circMul : Λ → H.carrier → H.carrier → H.carrier)
    (circOne : H.carrier) (hG : IsDynGroupOps phi circMul circOne)
    (hcompat : ∀ (l : Λ) (a b c : H.carrier),
      circMul l a (H.mul (phi l a) b c) =
        H.mul l (H.mul l (circMul l a b) (H.inv l a)) (circMul l a c)) :
    circOne = H.one := by
  obtain ⟨l⟩ := ‹Nonempty Λ›
  calc
    circOne = circMul l circOne H.one :=
      (dynSkewBrace_circMul_dotOne H phi circMul hcompat l circOne).symm
    _ = H.one := hG.2.2.1 l H.one

/-- A dynamical skew brace `(G, Λ, φ_G, {·_λ}, {∘_λ})` over `Λ` (Definition 5.1, eq.
`d-skew-brace-equ`): a constant dynamical group `(G, Λ, {·_λ})` and a dynamical group
`(G, Λ, φ_G, {∘_λ})` on the same carrier (sharing the unit element `e_G`, which is forced by
`dynSkewBrace_units_eq` whenever `Λ` is nonempty) satisfying
`a ∘_λ (b ·_{φ_G(λ, a)} c) = (a ∘_λ b) ·_λ a^λ ·_λ (a ∘_λ c)`. -/
@[ext]
structure DynSkewBrace (Λ : Type w) : Type (max u w + 1) extends DynSet.{u} Λ where
  /-- The constant dynamical group multiplication `·_λ : G × G → G`. -/
  dotMul : Λ → carrier → carrier → carrier
  /-- Associativity of `·_λ` for each `λ ∈ Λ`. -/
  dotMul_assoc : ∀ (l : Λ) (a b c : carrier),
    dotMul l a (dotMul l b c) = dotMul l (dotMul l a b) c
  /-- The shared unit element `e_G` for `{·_λ}` and `{∘_λ}`. -/
  one : carrier
  /-- Left unit law for `·_λ`. -/
  one_dotMul : ∀ (l : Λ) (a : carrier), dotMul l one a = a
  /-- Right unit law for `·_λ`. -/
  dotMul_one : ∀ (l : Λ) (a : carrier), dotMul l a one = a
  /-- The family of inverses `a ↦ a^λ` for `{·_λ}`. -/
  dotInv : Λ → carrier → carrier
  /-- Right inverse law for `·_λ`. -/
  dotMul_dotInv : ∀ (l : Λ) (a : carrier), dotMul l a (dotInv l a) = one
  /-- Left inverse law for `·_λ`. -/
  dotInv_dotMul : ∀ (l : Λ) (a : carrier), dotMul l (dotInv l a) a = one
  /-- The dynamical group multiplication `∘_λ : G × G → G`. -/
  circMul : Λ → carrier → carrier → carrier
  /-- Morphism condition for `∘_λ`: `φ_G(λ, a ∘_λ b) = φ_G(φ_G(λ, a), b)`. -/
  phi_circMul : ∀ (l : Λ) (a b : carrier), phi l (circMul l a b) = phi (phi l a) b
  /-- Dynamical associativity for `∘_λ`:
  `a ∘_λ (b ∘_{φ_G(λ, a)} c) = (a ∘_λ b) ∘_λ c`. -/
  circMul_assoc : ∀ (l : Λ) (a b c : carrier),
    circMul l a (circMul (phi l a) b c) = circMul l (circMul l a b) c
  /-- Left unit law for `∘_λ`. -/
  one_circMul : ∀ (l : Λ) (a : carrier), circMul l one a = a
  /-- Right unit law for `∘_λ`. -/
  circMul_one : ∀ (l : Λ) (a : carrier), circMul l a one = a
  /-- Compatibility of `φ_G` with the unit: `φ_G(λ, e_G) = λ`. -/
  phi_one : ∀ l : Λ, phi l one = l
  /-- The dynamical inverse map `a ↦ ā^λ` for `{∘_λ}`. -/
  circInv : Λ → carrier → carrier
  /-- Right inverse law for `∘_λ`: `a ∘_λ ā^λ = e_G`. -/
  circMul_circInv : ∀ (l : Λ) (a : carrier), circMul l a (circInv l a) = one
  /-- Left inverse law for `∘_λ`: `ā^λ ∘_{φ_G(λ, a)} a = e_G`. -/
  circInv_circMul : ∀ (l : Λ) (a : carrier), circMul (phi l a) (circInv l a) a = one
  /-- Dynamical skew brace compatibility condition (`d-skew-brace-equ`):
  `a ∘_λ (b ·_{φ_G(λ, a)} c) = (a ∘_λ b) ·_λ a^λ ·_λ (a ∘_λ c)`. -/
  skew_compat : ∀ (l : Λ) (a b c : carrier),
    circMul l a (dotMul (phi l a) b c) =
      dotMul l (dotMul l (circMul l a b) (dotInv l a)) (circMul l a c)

namespace DynSkewBrace

variable {Λ : Type w} (S : DynSkewBrace.{u} Λ)

attribute [simp] one_dotMul dotMul_one dotMul_dotInv dotInv_dotMul
  one_circMul circMul_one phi_one circMul_circInv circInv_circMul

/-- The underlying constant dynamical group `(G, Λ, {·_λ})` of a dynamical skew brace. -/
def toConstDynGroup : ConstDynGroup.{u} Λ where
  carrier := S.carrier
  mul := S.dotMul
  mul_assoc := S.dotMul_assoc
  one := S.one
  one_mul := S.one_dotMul
  mul_one := S.dotMul_one
  inv := S.dotInv
  mul_inv := S.dotMul_dotInv
  inv_mul := S.dotInv_dotMul

@[simp]
lemma toConstDynGroup_mul (l : Λ) (a b : S.carrier) :
    S.toConstDynGroup.mul l a b = S.dotMul l a b := rfl

@[simp]
lemma toConstDynGroup_one : S.toConstDynGroup.one = S.one := rfl

@[simp]
lemma toConstDynGroup_inv (l : Λ) (a : S.carrier) :
    S.toConstDynGroup.inv l a = S.dotInv l a := rfl

/-- The underlying dynamical group `(G, Λ, φ_G, {∘_λ})` of a dynamical skew brace. -/
def toDynGroup : DynGroup.{u} Λ where
  toDynSet := S.toDynSet
  mul := S.circMul
  phi_mul := S.phi_circMul
  mul_assoc := S.circMul_assoc
  one := S.one
  one_mul := S.one_circMul
  mul_one := S.circMul_one
  phi_one := S.phi_one
  inv := S.circInv
  mul_inv := S.circMul_circInv
  inv_mul := S.circInv_circMul

@[simp]
lemma toDynGroup_phi (l : Λ) (a : S.carrier) : S.toDynGroup.phi l a = S.phi l a := rfl

@[simp]
lemma toDynGroup_mul (l : Λ) (a b : S.carrier) :
    S.toDynGroup.mul l a b = S.circMul l a b := rfl

@[simp]
lemma toDynGroup_one : S.toDynGroup.one = S.one := rfl

@[simp]
lemma toDynGroup_inv (l : Λ) (a : S.carrier) :
    S.toDynGroup.inv l a = S.circInv l a := rfl

/-- Extensionality for `DynSkewBrace` from equality of carriers, structure maps, units, and the two
multiplications (both inverse families are uniquely determined by the multiplications and unit). -/
theorem ext_fields {S₁ S₂ : DynSkewBrace.{u} Λ}
    (hc : S₁.carrier = S₂.carrier)
    (hphi : HEq S₁.phi S₂.phi)
    (hdotMul : HEq S₁.dotMul S₂.dotMul)
    (hone : HEq S₁.one S₂.one)
    (hcircMul : HEq S₁.circMul S₂.circMul) : S₁ = S₂ := by
  rcases S₁ with ⟨⟨c₁, p₁⟩, dm₁, dma₁, o₁, odm₁, dmo₁, di₁, dmdi₁, didm₁,
    cm₁, pcm₁, cma₁, ocm₁, cmo₁, po₁, ci₁, cmci₁, cicm₁, _⟩
  rcases S₂ with ⟨⟨c₂, p₂⟩, dm₂, _, o₂, _, _, di₂, dmdi₂, _,
    cm₂, _, _, _, _, _, ci₂, cmci₂, _, _⟩
  dsimp only at hc hphi hdotMul hone hcircMul
  subst hc
  have hphi' : p₁ = p₂ := eq_of_heq hphi
  have hdotMul' : dm₁ = dm₂ := eq_of_heq hdotMul
  have hone' : o₁ = o₂ := eq_of_heq hone
  have hcircMul' : cm₁ = cm₂ := eq_of_heq hcircMul
  subst hphi'
  subst hdotMul'
  subst hone'
  subst hcircMul'
  have hdotInv : di₁ = di₂ := by
    funext l a
    calc
      di₁ l a = dm₁ l (di₁ l a) o₁ := (dmo₁ l (di₁ l a)).symm
      _ = dm₁ l (di₁ l a) (dm₁ l a (di₂ l a)) := by rw [dmdi₂ l a]
      _ = dm₁ l (dm₁ l (di₁ l a) a) (di₂ l a) := dma₁ l (di₁ l a) a (di₂ l a)
      _ = dm₁ l o₁ (di₂ l a) := by rw [didm₁ l a]
      _ = di₂ l a := odm₁ l (di₂ l a)
  have hcircInv : ci₁ = ci₂ := by
    dsimp only at pcm₁ cma₁ po₁ cicm₁
    funext l a
    have hphi_inv : p₁ (p₁ l a) (ci₁ l a) = l := by
      rw [← pcm₁ l a (ci₁ l a), cmci₁ l a, po₁ l]
    calc
      ci₁ l a = cm₁ (p₁ l a) (ci₁ l a) o₁ := (cmo₁ (p₁ l a) (ci₁ l a)).symm
      _ = cm₁ (p₁ l a) (ci₁ l a) (cm₁ l a (ci₂ l a)) := by rw [cmci₂ l a]
      _ = cm₁ (p₁ l a) (ci₁ l a) (cm₁ (p₁ (p₁ l a) (ci₁ l a)) a (ci₂ l a)) := by rw [hphi_inv]
      _ = cm₁ (p₁ l a) (cm₁ (p₁ l a) (ci₁ l a) a) (ci₂ l a) := cma₁ (p₁ l a) (ci₁ l a) a (ci₂ l a)
      _ = cm₁ (p₁ l a) o₁ (ci₂ l a) := by rw [cicm₁ l a]
      _ = ci₂ l a := ocm₁ (p₁ l a) (ci₂ l a)
  subst hdotInv
  subst hcircInv
  rfl

/-- A dynamical skew brace is a dynamical brace if all fiber groups `(G, ·_λ)` are abelian
(Definition 5.1). -/
def IsBrace : Prop := S.toConstDynGroup.IsAbelian

lemma isBrace_def : S.IsBrace = S.toConstDynGroup.IsAbelian := rfl

@[simp]
lemma isBrace_iff :
    S.IsBrace ↔ ∀ (l : Λ) (a b : S.carrier), S.dotMul l a b = S.dotMul l b a := Iff.rfl

/-! ### Lemma 5.3 (`equ-d-brace`) -/

/-- Lemma 5.3 (`equ-d-brace`): in every dynamical skew brace,
`(a ∘_λ b)^λ = a^λ ·_λ (a ∘_λ b^{φ_G(λ, a)}) ·_λ a^λ` for all `λ ∈ Λ` and `a, b ∈ G`. -/
theorem dotInv_circMul (l : Λ) (a b : S.carrier) :
    S.dotInv l (S.circMul l a b) =
      S.dotMul l (S.dotMul l (S.dotInv l a) (S.circMul l a (S.dotInv (S.phi l a) b)))
        (S.dotInv l a) := by
  apply S.toConstDynGroup.left_cancel (l := l) (a := S.circMul l a b)
  change S.dotMul l (S.circMul l a b) (S.dotInv l (S.circMul l a b)) =
    S.dotMul l (S.circMul l a b)
      (S.dotMul l (S.dotMul l (S.dotInv l a) (S.circMul l a (S.dotInv (S.phi l a) b)))
        (S.dotInv l a))
  rw [S.dotMul_dotInv, S.dotMul_assoc, S.dotMul_assoc, ← S.skew_compat, S.dotMul_dotInv,
    S.circMul_one, S.dotMul_dotInv]

end DynSkewBrace

/-! ### Homomorphisms of dynamical skew braces and the category `DSB` (Definition 5.4) -/

/-- A homomorphism of dynamical skew braces from `S` to `T` is a morphism of dynamical sets
preserving both `·_λ` and `∘_λ` (Definition 5.4, eq. `homo-d-skew-brace2`). -/
@[ext]
structure DynSkewBraceHom {Λ : Type w} (S T : DynSkewBrace.{u} Λ) : Type (max u w)
    extends DynSetHom S.toDynSet T.toDynSet where
  /-- Compatibility with `·_λ`: `Ψ_λ(a ·_λ b) = Ψ_λ(a) ·'_λ Ψ_λ(b)`. -/
  map_dotMul : ∀ (l : Λ) (a b : S.carrier),
    toFun l (S.dotMul l a b) = T.dotMul l (toFun l a) (toFun l b)
  /-- Compatibility with `∘_λ`: `Ψ_λ(a ∘_λ b) = Ψ_λ(a) ∘'_λ Ψ_{φ_G(λ, a)}(b)`. -/
  map_circMul : ∀ (l : Λ) (a b : S.carrier),
    toFun l (S.circMul l a b) = T.circMul l (toFun l a) (toFun (S.phi l a) b)

namespace DynSkewBraceHom

variable {Λ : Type w} {S T U : DynSkewBrace.{u} Λ}

/-- The underlying homomorphism of dynamical groups `S.toDynGroup → T.toDynGroup`. -/
def toDynGroupHom (f : DynSkewBraceHom S T) : DynGroupHom S.toDynGroup T.toDynGroup where
  toDynSetHom := f.toDynSetHom
  map_mul := f.map_circMul

/-- Every homomorphism of dynamical skew braces preserves the unit element. -/
@[simp]
theorem map_one (f : DynSkewBraceHom S T) (l : Λ) : f.toFun l S.one = T.one :=
  f.toDynGroupHom.map_one l

/-- Every homomorphism of dynamical skew braces preserves inverses for `{·_λ}`. -/
@[simp]
theorem map_dotInv (f : DynSkewBraceHom S T) (l : Λ) (a : S.carrier) :
    f.toFun l (S.dotInv l a) = T.dotInv l (f.toFun l a) := by
  apply T.toConstDynGroup.left_cancel (l := l) (a := f.toFun l a)
  change T.dotMul l (f.toFun l a) (f.toFun l (S.dotInv l a)) =
    T.dotMul l (f.toFun l a) (T.dotInv l (f.toFun l a))
  rw [← f.map_dotMul, S.dotMul_dotInv, f.map_one, T.dotMul_dotInv]

/-- Every homomorphism of dynamical skew braces preserves dynamical inverses for `{∘_λ}`:
`Ψ_{φ_G(λ, a)}(ā^λ) = (Ψ_λ(a))⁻^λ`. -/
@[simp]
theorem map_circInv (f : DynSkewBraceHom S T) (l : Λ) (a : S.carrier) :
    f.toFun (S.phi l a) (S.circInv l a) = T.circInv l (f.toFun l a) :=
  f.toDynGroupHom.map_inv l a

/-- The identity homomorphism of a dynamical skew brace. -/
def id (S : DynSkewBrace.{u} Λ) : DynSkewBraceHom S S where
  toDynSetHom := DynSetHom.id S.toDynSet
  map_dotMul _ _ _ := rfl
  map_circMul _ _ _ := rfl

@[simp]
lemma id_toFun (S : DynSkewBrace.{u} Λ) (l : Λ) (a : S.carrier) :
    (id S).toFun l a = a := rfl

/-- Composition of homomorphisms of dynamical skew braces. -/
def comp (g : DynSkewBraceHom T U) (f : DynSkewBraceHom S T) : DynSkewBraceHom S U where
  toDynSetHom := DynSetHom.comp g.toDynSetHom f.toDynSetHom
  map_dotMul l a b := by
    simp only [DynSetHom.comp_toFun, f.map_dotMul, g.map_dotMul]
  map_circMul l a b := by
    simp only [DynSetHom.comp_toFun, f.map_circMul, g.map_circMul, f.map_phi]

@[simp]
lemma comp_toFun (g : DynSkewBraceHom T U) (f : DynSkewBraceHom S T) (l : Λ) (a : S.carrier) :
    (comp g f).toFun l a = g.toFun l (f.toFun l a) := rfl

end DynSkewBraceHom

/-- The category `DSB` of dynamical skew braces over `Λ` (Definition 5.4). -/
instance instCategoryDynSkewBrace (Λ : Type w) : Category.{max u w} (DynSkewBrace.{u} Λ) where
  Hom S T := DynSkewBraceHom S T
  id S := DynSkewBraceHom.id S
  comp f g := DynSkewBraceHom.comp g f
  id_comp _ := DynSkewBraceHom.ext (funext fun _ ↦ funext fun _ ↦ rfl)
  comp_id _ := DynSkewBraceHom.ext (funext fun _ ↦ funext fun _ ↦ rfl)
  assoc _ _ _ := DynSkewBraceHom.ext (funext fun _ ↦ funext fun _ ↦ rfl)

@[simp]
lemma dynSkewBrace_id_toFun {Λ : Type w} (S : DynSkewBrace.{u} Λ) (l : Λ) (a : S.carrier) :
    (𝟙 S : DynSkewBraceHom S S).toFun l a = a := rfl

@[simp]
lemma dynSkewBrace_comp_toFun {Λ : Type w} {S T U : DynSkewBrace.{u} Λ}
    (f : S ⟶ T) (g : T ⟶ U) (l : Λ) (a : S.carrier) :
    (f ≫ g).toFun l a = g.toFun l (f.toFun l a) := rfl

@[ext]
theorem dynSkewBrace_hom_ext {Λ : Type w} {S T : DynSkewBrace.{u} Λ} {f g : S ⟶ T}
    (h : ∀ (l : Λ) (x : S.carrier),
      (f : DynSkewBraceHom S T).toFun l x = (g : DynSkewBraceHom S T).toFun l x) :
    f = g :=
  DynSkewBraceHom.ext (funext fun l ↦ funext (h l))

/-! ### From dynamical post-groups to dynamical skew braces (Proposition `dpg-dsb`) -/

namespace DynPostGroup

variable {Λ : Type w} (G : DynPostGroup.{u} Λ)

/-- Proposition `dpg-dsb`: the dynamical skew brace `(G, {·_λ}, {∘_λ})` associated to a dynamical
post-group `G`, where `{∘_λ}` is the sub-adjacent dynamical group product
`a ∘_λ b = a ·_λ (a ▷_λ b)`. -/
def toDynSkewBrace : DynSkewBrace.{u} Λ where
  toDynSet := G.toDynSet
  dotMul := G.dotMul
  dotMul_assoc := G.dotMul_assoc
  one := G.one
  one_dotMul := G.one_dotMul
  dotMul_one := G.dotMul_one
  dotInv := G.dotInv
  dotMul_dotInv := G.dotMul_dotInv
  dotInv_dotMul := G.dotInv_dotMul
  circMul := G.subAdjDynGroup.mul
  phi_circMul := G.subAdjDynGroup.phi_mul
  circMul_assoc := G.subAdjDynGroup.mul_assoc
  one_circMul := G.subAdjDynGroup.one_mul
  circMul_one := G.subAdjDynGroup.mul_one
  phi_one := G.phi_one
  circInv := G.subAdjDynGroup.inv
  circMul_circInv := G.subAdjDynGroup.mul_inv
  circInv_circMul := G.subAdjDynGroup.inv_mul
  skew_compat l a b c := by
    change G.dotMul l a (G.rhdPerm l a (G.dotMul (G.phi l a) b c)) =
      G.dotMul l (G.dotMul l (G.dotMul l a (G.rhdPerm l a b)) (G.dotInv l a))
        (G.dotMul l a (G.rhdPerm l a c))
    rw [G.rhd_dotMul, G.dotMul_assoc, G.dotMul_assoc]
    have h := G.toConstDynGroup.inv_mul_cancel_right l (G.dotMul l a (G.rhdPerm l a b)) a
    change G.dotMul l (G.dotMul l (G.dotMul l a (G.rhdPerm l a b)) (G.dotInv l a)) a =
      G.dotMul l a (G.rhdPerm l a b) at h
    rw [h]

@[simp]
lemma toDynSkewBrace_phi (l : Λ) (a : G.carrier) : G.toDynSkewBrace.phi l a = G.phi l a := rfl

@[simp]
lemma toDynSkewBrace_dotMul (l : Λ) (a b : G.carrier) :
    G.toDynSkewBrace.dotMul l a b = G.dotMul l a b := rfl

@[simp]
lemma toDynSkewBrace_one : G.toDynSkewBrace.one = G.one := rfl

@[simp]
lemma toDynSkewBrace_dotInv (l : Λ) (a : G.carrier) :
    G.toDynSkewBrace.dotInv l a = G.dotInv l a := rfl

@[simp]
lemma toDynSkewBrace_circMul (l : Λ) (a b : G.carrier) :
    G.toDynSkewBrace.circMul l a b = G.dotMul l a (G.rhd l a b) := rfl

@[simp]
lemma toDynSkewBrace_circInv (l : Λ) (a : G.carrier) :
    G.toDynSkewBrace.circInv l a = (G.rhdPerm l a).symm (G.dotInv l a) := rfl

/-- A dynamical post-group is a dynamical pre-group if and only if its associated dynamical skew
brace is a dynamical brace. -/
theorem isPreGroup_iff_toDynSkewBrace_isBrace : G.IsPreGroup ↔ G.toDynSkewBrace.IsBrace := Iff.rfl

end DynPostGroup

/-- Second part of Proposition `dpg-dsb`: every homomorphism of dynamical post-groups induces a
homomorphism between their associated dynamical skew braces. -/
def DynPostGroupHom.toDynSkewBraceHom {Λ : Type w} {G H : DynPostGroup.{u} Λ}
    (f : DynPostGroupHom G H) : DynSkewBraceHom G.toDynSkewBrace H.toDynSkewBrace where
  toDynSetHom := f.toDynSetHom
  map_dotMul := f.map_dotMul
  map_circMul := f.toSubAdjHom.map_mul

@[simp]
lemma DynPostGroupHom.toDynSkewBraceHom_toFun {Λ : Type w} {G H : DynPostGroup.{u} Λ}
    (f : DynPostGroupHom G H) (l : Λ) (a : G.carrier) :
    f.toDynSkewBraceHom.toFun l a = f.toFun l a := rfl

/-! ### From dynamical skew braces to dynamical post-groups (Proposition `dsb-dpg`) -/

namespace DynSkewBrace

variable {Λ : Type w} (S : DynSkewBrace.{u} Λ)

/-- The left-multiplication permutation `b ↦ a^λ ·_λ (a ∘_λ b)` with inverse
`c ↦ ā^λ ∘_{φ_G(λ, a)} (a ·_λ c)` associated to a dynamical skew brace (Proposition `dsb-dpg`). -/
def postRhdPerm (l : Λ) (a : S.carrier) : Equiv.Perm S.carrier where
  toFun b := S.dotMul l (S.dotInv l a) (S.circMul l a b)
  invFun c := S.circMul (S.phi l a) (S.circInv l a) (S.dotMul l a c)
  left_inv b := by
    dsimp only
    have h1 := S.toConstDynGroup.mul_inv_cancel_left l a (S.circMul l a b)
    change S.dotMul l a (S.dotMul l (S.dotInv l a) (S.circMul l a b)) = S.circMul l a b at h1
    rw [h1]
    exact S.toDynGroup.inv_mul_cancel_left l a b
  right_inv c := by
    dsimp only
    have h1 := S.toDynGroup.mul_inv_cancel_left l a (S.dotMul l a c)
    change S.circMul l a (S.circMul (S.phi l a) (S.circInv l a) (S.dotMul l a c)) =
      S.dotMul l a c at h1
    rw [h1]
    exact S.toConstDynGroup.inv_mul_cancel_left l a c

@[simp]
lemma postRhdPerm_apply (l : Λ) (a b : S.carrier) :
    S.postRhdPerm l a b = S.dotMul l (S.dotInv l a) (S.circMul l a b) := rfl

@[simp]
lemma postRhdPerm_symm_apply (l : Λ) (a c : S.carrier) :
    (S.postRhdPerm l a).symm c = S.circMul (S.phi l a) (S.circInv l a) (S.dotMul l a c) := rfl

/-- Proposition `dsb-dpg`: the dynamical post-group `(G, {·_λ}, {▷_λ})` associated to a dynamical
skew brace `S`, with `a ▷_λ b = a^λ ·_λ (a ∘_λ b)`. -/
def toDynPostGroup : DynPostGroup.{u} Λ where
  toDynSet := S.toDynSet
  dotMul := S.dotMul
  dotMul_assoc := S.dotMul_assoc
  one := S.one
  one_dotMul := S.one_dotMul
  dotMul_one := S.dotMul_one
  dotInv := S.dotInv
  dotMul_dotInv := S.dotMul_dotInv
  dotInv_dotMul := S.dotInv_dotMul
  rhdPerm := S.postRhdPerm
  phi_one := S.phi_one
  phi_subAdj l a b := by
    have h1 := S.toConstDynGroup.mul_inv_cancel_left l a (S.circMul l a b)
    change S.dotMul l a (S.postRhdPerm l a b) = S.circMul l a b at h1
    rw [h1, S.phi_circMul]
  rhd_dotMul l a b c := by
    change S.dotMul l (S.dotInv l a) (S.circMul l a (S.dotMul (S.phi l a) b c)) =
      S.dotMul l (S.dotMul l (S.dotInv l a) (S.circMul l a b))
        (S.dotMul l (S.dotInv l a) (S.circMul l a c))
    rw [S.skew_compat, S.dotMul_assoc, S.dotMul_assoc, S.dotMul_assoc]
  subAdj_rhd l a b c := by
    have h1 := S.toConstDynGroup.mul_inv_cancel_left l a (S.circMul l a b)
    change S.dotMul l a (S.postRhdPerm l a b) = S.circMul l a b at h1
    rw [h1]
    change S.dotMul l (S.dotInv l (S.circMul l a b)) (S.circMul l (S.circMul l a b) c) =
      S.dotMul l (S.dotInv l a)
        (S.circMul l a (S.dotMul (S.phi l a) (S.dotInv (S.phi l a) b)
          (S.circMul (S.phi l a) b c)))
    rw [S.dotInv_circMul, ← S.circMul_assoc, S.skew_compat, S.dotMul_assoc, S.dotMul_assoc]

@[simp]
lemma toDynPostGroup_phi (l : Λ) (a : S.carrier) : S.toDynPostGroup.phi l a = S.phi l a := rfl

@[simp]
lemma toDynPostGroup_dotMul (l : Λ) (a b : S.carrier) :
    S.toDynPostGroup.dotMul l a b = S.dotMul l a b := rfl

@[simp]
lemma toDynPostGroup_one : S.toDynPostGroup.one = S.one := rfl

@[simp]
lemma toDynPostGroup_dotInv (l : Λ) (a : S.carrier) :
    S.toDynPostGroup.dotInv l a = S.dotInv l a := rfl

@[simp]
lemma toDynPostGroup_rhdPerm (l : Λ) (a : S.carrier) :
    S.toDynPostGroup.rhdPerm l a = S.postRhdPerm l a := rfl

/-- The sub-adjacent multiplication of `S.toDynPostGroup` recovers `S.circMul`. -/
theorem toDynPostGroup_subAdj_mul (l : Λ) (a b : S.carrier) :
    S.toDynPostGroup.subAdjDynGroup.mul l a b = S.circMul l a b :=
  S.toConstDynGroup.mul_inv_cancel_left l a (S.circMul l a b)

/-- The sub-adjacent inverse of `S.toDynPostGroup` recovers `S.circInv`. -/
theorem toDynPostGroup_subAdj_inv (l : Λ) (a : S.carrier) :
    S.toDynPostGroup.subAdjDynGroup.inv l a = S.circInv l a := by
  change S.circMul (S.phi l a) (S.circInv l a) (S.dotMul l a (S.dotInv l a)) = S.circInv l a
  rw [S.dotMul_dotInv, S.circMul_one]

/-- The sub-adjacent dynamical group of `S.toDynPostGroup` equals `S.toDynGroup`. -/
theorem toDynPostGroup_subAdjDynGroup : S.toDynPostGroup.subAdjDynGroup = S.toDynGroup := by
  refine DynGroup.ext rfl HEq.rfl ?_ HEq.rfl ?_
  · exact heq_of_eq (funext fun l ↦ funext fun a ↦ funext fun b ↦ S.toDynPostGroup_subAdj_mul l a b)
  · exact heq_of_eq (funext fun l ↦ funext fun a ↦ S.toDynPostGroup_subAdj_inv l a)

/-- A dynamical skew brace is a dynamical brace if and only if its associated dynamical post-group
is a dynamical pre-group. -/
theorem isBrace_iff_toDynPostGroup_isPreGroup : S.IsBrace ↔ S.toDynPostGroup.IsPreGroup := Iff.rfl

end DynSkewBrace

/-- Second part of Proposition `dsb-dpg`: every homomorphism of dynamical skew braces induces a
homomorphism between their associated dynamical post-groups. -/
def DynSkewBraceHom.toDynPostGroupHom {Λ : Type w} {S T : DynSkewBrace.{u} Λ}
    (f : DynSkewBraceHom S T) : DynPostGroupHom S.toDynPostGroup T.toDynPostGroup where
  toDynSetHom := f.toDynSetHom
  map_dotMul := f.map_dotMul
  map_rhd := fun l (a b : S.carrier) ↦ by
    change f.toFun l (S.dotMul l (S.dotInv l a) (S.circMul l a b)) =
      T.dotMul l (T.dotInv l (f.toFun l a)) (T.circMul l (f.toFun l a) (f.toFun (S.phi l a) b))
    rw [f.map_dotMul, f.map_dotInv, f.map_circMul]

@[simp]
lemma DynSkewBraceHom.toDynPostGroupHom_toFun {Λ : Type w} {S T : DynSkewBrace.{u} Λ}
    (f : DynSkewBraceHom S T) (l : Λ) (a : S.carrier) :
    f.toDynPostGroupHom.toFun l a = f.toFun l a := rfl

/-! ### Isomorphisms of categories `DPG ≅ DSB` and `DSB ≅ BDG` (Theorem 5.7) -/

/-- Theorem 5.7: the functor `F : DPG ⥤ DSB` sending a dynamical post-group to its associated
dynamical skew brace (Proposition `dpg-dsb`). -/
def functorF (Λ : Type w) : DynPostGroup.{u} Λ ⥤ DynSkewBrace.{u} Λ where
  obj G := G.toDynSkewBrace
  map f := f.toDynSkewBraceHom
  map_id _ := by ext l x; rfl
  map_comp _ _ := by ext l x; rfl

/-- Theorem 5.7: the functor `G : DSB ⥤ DPG` sending a dynamical skew brace to its associated
dynamical post-group (Proposition `dsb-dpg`). -/
def functorG (Λ : Type w) : DynSkewBrace.{u} Λ ⥤ DynPostGroup.{u} Λ where
  obj S := S.toDynPostGroup
  map f := f.toDynPostGroupHom
  map_id _ := by ext l x; rfl
  map_comp _ _ := by ext l x; rfl

/-- Strict object round-trip `G(F(P)) = P` for every dynamical post-group `P`. -/
theorem toDynPostGroup_toDynSkewBrace {Λ : Type w} (G : DynPostGroup.{u} Λ) :
    G.toDynSkewBrace.toDynPostGroup = G := by
  refine DynPostGroup.ext_fields rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_
  refine heq_of_eq (funext fun l ↦ funext fun (a : G.carrier) ↦ funext fun (b : G.carrier) ↦ ?_)
  exact G.toConstDynGroup.inv_mul_cancel_left l a (G.rhd l a b)

/-- Strict object round-trip `F(G(S)) = S` for every dynamical skew brace `S`. -/
theorem toDynSkewBrace_toDynPostGroup {Λ : Type w} (S : DynSkewBrace.{u} Λ) :
    S.toDynPostGroup.toDynSkewBrace = S := by
  refine DynSkewBrace.ext_fields rfl HEq.rfl HEq.rfl HEq.rfl ?_
  exact heq_of_eq (funext fun l ↦ funext fun a ↦ funext fun b ↦ S.toDynPostGroup_subAdj_mul l a b)

/-- Helper transferring equality of `DynSkewBraceHom` maps along object equalities via `eqToHom`.
-/
theorem dynSkewBraceHom_comp_eqToHom {Λ : Type w} {S₁ S₂ T₁ T₂ : DynSkewBrace.{u} Λ}
    (hS : S₁ = S₂) (hT : T₁ = T₂) (f₁ : S₁ ⟶ T₁) (f₂ : S₂ ⟶ T₂)
    (hf : HEq (f₁ : DynSkewBraceHom S₁ T₁).toFun (f₂ : DynSkewBraceHom S₂ T₂).toFun) :
    f₁ ≫ eqToHom hT = eqToHom hS ≫ f₂ := by
  subst hS
  subst hT
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact DynSkewBraceHom.ext (eq_of_heq hf)

/-- Helper transferring equality of `DynSkewBraceHom` maps into the `Functor.ext` form. -/
theorem dynSkewBraceHom_eq_eqToHom_comp {Λ : Type w} {S₁ S₂ T₁ T₂ : DynSkewBrace.{u} Λ}
    (hS : S₁ = S₂) (hT : T₁ = T₂) (f₁ : S₁ ⟶ T₁) (f₂ : S₂ ⟶ T₂)
    (hf : HEq (f₁ : DynSkewBraceHom S₁ T₁).toFun (f₂ : DynSkewBraceHom S₂ T₂).toFun) :
    f₁ = eqToHom hS ≫ f₂ ≫ eqToHom hT.symm := by
  subst hS
  subst hT
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact DynSkewBraceHom.ext (eq_of_heq hf)

/-- Theorem 5.7: `G ∘ F = Id_DPG` strictly on objects and morphisms. -/
theorem functorF_comp_functorG (Λ : Type w) :
    functorF.{u} Λ ⋙ functorG.{u} Λ = 𝟭 (DynPostGroup.{u} Λ) :=
  CategoryTheory.Functor.ext (fun G ↦ toDynPostGroup_toDynSkewBrace G)
    (fun G H f ↦ dynPostGroupHom_eq_eqToHom_comp
      (toDynPostGroup_toDynSkewBrace G)
      (toDynPostGroup_toDynSkewBrace H)
      ((functorF.{u} Λ ⋙ functorG.{u} Λ).map f) f HEq.rfl)

/-- Theorem 5.7: `F ∘ G = Id_DSB` strictly on objects and morphisms. -/
theorem functorG_comp_functorF (Λ : Type w) :
    functorG.{u} Λ ⋙ functorF.{u} Λ = 𝟭 (DynSkewBrace.{u} Λ) :=
  CategoryTheory.Functor.ext (fun S ↦ toDynSkewBrace_toDynPostGroup S)
    (fun S T f ↦ dynSkewBraceHom_eq_eqToHom_comp
      (toDynSkewBrace_toDynPostGroup S)
      (toDynSkewBrace_toDynPostGroup T)
      ((functorG.{u} Λ ⋙ functorF.{u} Λ).map f) f HEq.rfl)

/-- Theorem 5.7: categorical equivalence `DPG ≌ DSB` packaged from the mutually inverse functors
`functorF` and `functorG`. -/
def dpgEquivDsb (Λ : Type w) : DynPostGroup.{u} Λ ≌ DynSkewBrace.{u} Λ :=
  CategoryTheory.Equivalence.mk (functorF.{u} Λ) (functorG.{u} Λ)
    (NatIso.ofComponents
      (fun G ↦ eqToIso (toDynPostGroup_toDynSkewBrace G).symm)
      (fun {G H} f ↦
        dynPostGroupHom_comp_eqToHom
          (toDynPostGroup_toDynSkewBrace G).symm
          (toDynPostGroup_toDynSkewBrace H).symm
          f ((functorF.{u} Λ ⋙ functorG.{u} Λ).map f) HEq.rfl))
    (NatIso.ofComponents
      (fun S ↦ eqToIso (toDynSkewBrace_toDynPostGroup S))
      (fun {S T} f ↦
        dynSkewBraceHom_comp_eqToHom
          (toDynSkewBrace_toDynPostGroup S)
          (toDynSkewBrace_toDynPostGroup T)
          ((functorG.{u} Λ ⋙ functorF.{u} Λ).map f) f HEq.rfl))

/-- Strict composite inverse identity `(F ∘ P) ∘ (Y ∘ G) = Id_DSB`, establishing `DSB ≅ BDG` from
Theorems 4.15 and 5.7 (Section 5 introduction). -/
theorem functorG_comp_functorY_comp_functorP_comp_functorF (Λ : Type w) :
    (functorG.{u} Λ ⋙ functorY.{u} Λ) ⋙ (functorP.{u} Λ ⋙ functorF.{u} Λ) =
      𝟭 (DynSkewBrace.{u} Λ) := by
  calc
    (functorG.{u} Λ ⋙ functorY.{u} Λ) ⋙ (functorP.{u} Λ ⋙ functorF.{u} Λ)
      = functorG.{u} Λ ⋙ ((functorY.{u} Λ ⋙ functorP.{u} Λ) ⋙ functorF.{u} Λ) := rfl
    _ = functorG.{u} Λ ⋙ (𝟭 (DynPostGroup.{u} Λ) ⋙ functorF.{u} Λ) := by
      rw [functorY_comp_functorP]
    _ = functorG.{u} Λ ⋙ functorF.{u} Λ := rfl
    _ = 𝟭 (DynSkewBrace.{u} Λ) := functorG_comp_functorF Λ

/-- Strict composite inverse identity `(Y ∘ G) ∘ (F ∘ P) = Id_BDG`, establishing `DSB ≅ BDG` from
Theorems 4.15 and 5.7 (Section 5 introduction). -/
theorem functorP_comp_functorF_comp_functorG_comp_functorY (Λ : Type w) :
    (functorP.{u} Λ ⋙ functorF.{u} Λ) ⋙ (functorG.{u} Λ ⋙ functorY.{u} Λ) =
      𝟭 (BraidedDynGroup.{u} Λ) := by
  calc
    (functorP.{u} Λ ⋙ functorF.{u} Λ) ⋙ (functorG.{u} Λ ⋙ functorY.{u} Λ)
      = functorP.{u} Λ ⋙ ((functorF.{u} Λ ⋙ functorG.{u} Λ) ⋙ functorY.{u} Λ) := rfl
    _ = functorP.{u} Λ ⋙ (𝟭 (DynPostGroup.{u} Λ) ⋙ functorY.{u} Λ) := by
      rw [functorF_comp_functorG]
    _ = functorP.{u} Λ ⋙ functorY.{u} Λ := rfl
    _ = 𝟭 (BraidedDynGroup.{u} Λ) := functorP_comp_functorY Λ

/-- Categorical equivalence `DSB ≌ BDG` obtained by composing `(dpgEquivDsb Λ).symm` with
`dpgEquivBdg Λ` (Theorems 4.15 and 5.7). -/
def dsbEquivBdg (Λ : Type w) : DynSkewBrace.{u} Λ ≌ BraidedDynGroup.{u} Λ :=
  (dpgEquivDsb.{u} Λ).symm.trans (dpgEquivBdg.{u} Λ)

/-! ### Dynamical Yang-Baxter equation solutions (Corollary `d-skew-brace-solution`) -/

namespace DynSkewBrace

variable {Λ : Type w} (S : DynSkewBrace.{u} Λ)

/-- Corollary `d-skew-brace-solution`: the dynamical Yang-Baxter map `R_G` associated to a
dynamical skew brace `S` via its induced dynamical post-group. -/
def RG : Λ → S.carrier × S.carrier → S.carrier × S.carrier :=
  S.toDynPostGroup.RG

/-- Explicit formula for `R_G` from Corollary `d-skew-brace-solution`:
`R_G(λ, a, b) = (c, c⁻^λ ∘_{φ_G(λ, c)} (a ∘_λ b))` where `c = a^λ ·_λ (a ∘_λ b)`. -/
@[simp]
theorem RG_apply (l : Λ) (a b : S.carrier) :
    S.RG l (a, b) =
      (S.dotMul l (S.dotInv l a) (S.circMul l a b),
        S.circMul (S.phi l (S.dotMul l (S.dotInv l a) (S.circMul l a b)))
          (S.circInv l (S.dotMul l (S.dotInv l a) (S.circMul l a b)))
          (S.circMul l a b)) := by
  set c : S.carrier := S.dotMul l (S.dotInv l a) (S.circMul l a b)
  have h1 : S.toDynPostGroup.subAdjDynGroup.mul l a b = S.circMul l a b :=
    S.toDynPostGroup_subAdj_mul l a b
  have h2 : S.toDynPostGroup.subAdjDynGroup.inv l c = S.circInv l c :=
    S.toDynPostGroup_subAdj_inv l c
  have h3 : S.toDynPostGroup.subAdjDynGroup.mul (S.phi l c) (S.circInv l c) (S.circMul l a b) =
      S.circMul (S.phi l c) (S.circInv l c) (S.circMul l a b) :=
    S.toDynPostGroup_subAdj_mul (S.phi l c) (S.circInv l c) (S.circMul l a b)
  refine Prod.ext rfl ?_
  change S.toDynPostGroup.subAdjDynGroup.mul (S.phi l c)
    (S.toDynPostGroup.subAdjDynGroup.inv l c)
    (S.toDynPostGroup.subAdjDynGroup.mul l a b) = _
  rw [h1, h2, h3]

/-- Corollary `d-skew-brace-solution` (sharp general form): for every dynamical skew brace `S`,
`R_G` is a left non-degenerate isomorphism solution of the dynamical Yang-Baxter equation on
`(G, Λ, φ_G)`. Right non-degeneracy can fail for non-constant dynamical skew braces, as shown in
`FiniteExamplesAndErrata.lean` and `README.md#formalization-notes`. -/
theorem isLeftNondegenerateDYBE_RG : IsLeftNondegenerateDYBE S.toDynSet S.RG :=
  S.toDynPostGroup.isLeftNondegenerateDYBE_RG

/-- Corollary `d-skew-brace-solution` (constant case): when `(G, Λ, φ_G)` is constant, `R_G` is a
fully non-degenerate isomorphism solution of the dynamical Yang-Baxter equation on `(G, Λ, φ_G)`.
-/
theorem isNondegenerateDYBE_RG_of_isConstant (hconst : S.toDynSet.IsConstant) :
    IsNondegenerateDYBE S.toDynSet S.RG :=
  S.toDynPostGroup.isNondegenerateDYBE_RG_of_isConstant hconst

/-! ### Interoperability with classical skew left braces (`SkewLeftBrace`) -/

/-- Every classical skew left brace `A` defines a constant dynamical skew brace over any parameter
set `Λ` with `·_λ = +` and `∘_λ = *`. -/
def ofSkewLeftBrace (A : Type u) [SkewLeftBrace A] (Λ : Type w) : DynSkewBrace.{u} Λ where
  carrier := A
  phi l _ := l
  dotMul _ a b := a + b
  dotMul_assoc _ a b c := (add_assoc a b c).symm
  one := 0
  one_dotMul _ := zero_add
  dotMul_one _ := add_zero
  dotInv _ a := -a
  dotMul_dotInv _ := add_neg_cancel
  dotInv_dotMul _ := neg_add_cancel
  circMul _ a b := a * b
  phi_circMul _ _ _ := rfl
  circMul_assoc _ a b c := (mul_assoc a b c).symm
  one_circMul _ := SkewLeftBrace.zero_mul
  circMul_one _ := SkewLeftBrace.mul_zero
  phi_one _ := rfl
  circInv _ a := a⁻¹
  circMul_circInv _ a := by rw [mul_inv_cancel, SkewLeftBrace.one_eq_zero]
  circInv_circMul _ a := by rw [inv_mul_cancel, SkewLeftBrace.one_eq_zero]
  skew_compat _ a b c := by
    rw [SkewLeftBrace.mul_add, sub_eq_add_neg]

/-- The dynamical skew brace associated to a classical `SkewLeftBrace` is constant. -/
theorem ofSkewLeftBrace_isConstant (A : Type u) [SkewLeftBrace A] (Λ : Type w) :
    (ofSkewLeftBrace A Λ).toDynSet.IsConstant := fun _ _ ↦ rfl

/-- On `ofSkewLeftBrace A Λ`, the dynamical Yang-Baxter map `RG` coincides fiberwise with the
Guarnieri-Vendramin braid solution `SkewLeftBrace.toBraidSolution A`. -/
theorem ofSkewLeftBrace_RG (A : Type u) [SkewLeftBrace A] (Λ : Type w) (l : Λ) :
    (ofSkewLeftBrace A Λ).RG l = SkewLeftBrace.toBraidSolution A := by
  funext p
  obtain ⟨a, b⟩ : A × A := p
  refine ((ofSkewLeftBrace A Λ).RG_apply l a b).trans ?_
  change (-a + a * b, (-a + a * b)⁻¹ * (a * b)) = SkewLeftBrace.toBraidSolution A (a, b)
  rw [SkewLeftBrace.toBraidSolution_apply, SkewLeftBrace.rhoFun_eq_lambdaFun_inv_mul,
    SkewLeftBrace.lambdaFun_apply]

/-- At each parameter `l : Λ`, a constant dynamical skew brace `S` induces a classical
`SkewLeftBrace` structure on `S.carrier`. -/
@[instance_reducible]
def fiberSkewLeftBrace (hconst : S.toDynSet.IsConstant) (l : Λ) : SkewLeftBrace S.carrier :=
  let zeroInst : Zero S.carrier := ⟨S.one⟩
  let addInst : Add S.carrier := ⟨S.dotMul l⟩
  let negInst : Neg S.carrier := ⟨S.dotInv l⟩
  let nsmulFn := @nsmulRec S.carrier zeroInst addInst
  { toAddGroup :=
      { add := S.dotMul l
        add_assoc := fun a b c ↦ (S.dotMul_assoc l a b c).symm
        zero := S.one
        zero_add := S.one_dotMul l
        add_zero := S.dotMul_one l
        nsmul := nsmulFn
        nsmul_zero := fun _ ↦ rfl
        nsmul_succ := fun _ _ ↦ rfl
        neg := S.dotInv l
        sub := fun a b ↦ S.dotMul l a (S.dotInv l b)
        sub_eq_add_neg := fun _ _ ↦ rfl
        zsmul := @zsmulRec S.carrier zeroInst addInst negInst nsmulFn
        zsmul_zero' := fun _ ↦ rfl
        zsmul_succ' := fun _ _ ↦ rfl
        zsmul_neg' := fun _ _ ↦ rfl
        neg_add_cancel := S.dotInv_dotMul l }
    toGroup :=
      { mul := S.circMul l
        mul_assoc := fun a b c ↦ by
          have h := S.circMul_assoc l a b c
          rw [hconst l a] at h
          exact h.symm
        one := S.one
        one_mul := S.one_circMul l
        mul_one := S.circMul_one l
        inv := S.circInv l
        inv_mul_cancel := fun a ↦ by
          have h := S.circInv_circMul l a
          rwa [hconst l a] at h }
    mul_add := fun a b c ↦ by
      have h := S.skew_compat l a b c
      rw [hconst l a] at h
      exact h }

/-- For a constant dynamical skew brace `S`, the Guarnieri-Vendramin braid solution of the fiber
skew left brace at `l : Λ` coincides with `S.RG l`. -/
theorem fiberSkewLeftBrace_toBraidSolution (hconst : S.toDynSet.IsConstant) (l : Λ) :
    @SkewLeftBrace.toBraidSolution S.carrier (S.fiberSkewLeftBrace hconst l) = S.RG l := by
  let : SkewLeftBrace S.carrier := S.fiberSkewLeftBrace hconst l
  funext ⟨a, b⟩
  rw [SkewLeftBrace.toBraidSolution_apply, SkewLeftBrace.rhoFun_eq_lambdaFun_inv_mul,
    SkewLeftBrace.lambdaFun_apply, S.RG_apply, hconst l]
  rfl

end DynSkewBrace

end Papers.arxiv_2509_21708
