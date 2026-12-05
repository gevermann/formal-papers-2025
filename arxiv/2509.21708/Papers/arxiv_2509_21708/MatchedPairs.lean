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

public import Papers.arxiv_2509_21708.DynamicalSets

/-!
# Matched Pairs of Dynamical Groups and Braided Dynamical Groups

This module formalizes the second half of Section 2.2 of Bai, Guo, Sheng, and Wang
(`arXiv:2509.21708v1`): matched pairs of dynamical groups, the double dynamical group
characterization, compatible actions producing solutions of the dynamical Yang-Baxter equation,
and braided dynamical groups with their category `BDG`.

## Main declarations

- `IsDynGroupOps`: unbundled predicate characterizing when a structure map, binary operation, and
  unit form a dynamical group.
- `IsMatchedPairDynGroup`, `MatchedPairDynGroup`: matched pairs `(G, H, σ)` of dynamical groups,
  together with derived unit laws (`actL_one`, `one_actR`), left-action bijectivity, and
  bijectivity of `σ_λ`.
- `doublePhi`, `doubleMul`, `MatchedPairDynGroup.doubleDynGroup`,
  `isMatchedPairDynGroup_iff_double_isDynGroupOps`: the double dynamical group `H ⋈ G` and the
  if-and-only-if characterization of matched pairs of dynamical groups.
- `satisfiesDYBE_of_compatibleActions`, `isDYBESolution_of_compatibleActions`,
  `satisfiesDYBE_of_compatibleActions_const`: compatible actions on dynamical groups yielding
  solutions of the DYBE.
- `BraidedDynGroup`, `BraidedDynGroupHom`, `instCategoryBraidedDynGroup`: braided dynamical groups
  and the category `BDG`.
- `BraidedDynGroup.isLeftNondegenerateDYBE`, `BraidedDynGroup.isNondegenerateDYBE_of_isConstant`:
  braided dynamical groups produce left non-degenerate isomorphism solutions of the DYBE (and
  fully non-degenerate solutions in the constant case).

## Source correspondence

- `DynGpYBE-final.tex` (`arXiv:2509.21708v1`): Section 2.2 (lines 717–892, `mp-d-groups-1` through
  `mp-d-groups-7`, `mp-double`, `double-d-groups`, `com-solution`, `compatible-action-1` through
  `compatible-action-3`, `def-braid-d-group`, `braided-com`, `homo-braided-d-groups`,
  `braided-solution`).

## Formalization Notes

- For `com-solution` (lines 764–831), dynamical groups do not satisfy unconditional right
  cancellation and a morphism satisfying the three compatible-action equations need not be
  bijective; `satisfiesDYBE_of_compatibleActions` adds the source-compatibility hypothesis (which
  holds automatically for constant dynamical groups and braided dynamical groups), and
  `isDYBESolution_of_compatibleActions` adds bijectivity.
- For `braided-solution` (lines 858–891), a non-constant braided dynamical group yields a left
  non-degenerate isomorphism solution of the DYBE (`BraidedDynGroup.isLeftNondegenerateDYBE`),
  while full non-degeneracy (`ψ^λ_b` bijective) holds for constant braided dynamical groups
  (`BraidedDynGroup.isNondegenerateDYBE_of_isConstant`) and fails in general. Counterexamples are
  formalized in `FiniteExamplesAndErrata.lean` and documented in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2509_21708

open CategoryTheory

universe u w

/-! ### Unbundled dynamical group characterization -/

/-- Predicate asserting that `(X, Λ, phi, mul, one)` is a dynamical group (i.e. satisfies morphism
compatibility, dynamical associativity, unit laws, and existence of two-sided dynamical inverses).
-/
def IsDynGroupOps {Λ : Type w} {X : Type u} (phi : Λ → X → Λ) (mul : Λ → X → X → X)
    (one : X) : Prop :=
  (∀ (l : Λ) (a b : X), phi l (mul l a b) = phi (phi l a) b) ∧
  (∀ (l : Λ) (a b c : X), mul l a (mul (phi l a) b c) = mul l (mul l a b) c) ∧
  (∀ (l : Λ) (a : X), mul l one a = a) ∧
  (∀ (l : Λ) (a : X), mul l a one = a) ∧
  (∀ l : Λ, phi l one = l) ∧
  (∀ (l : Λ) (a : X), ∃ b : X, mul l a b = one ∧ mul (phi l a) b a = one)

/-- Every `DynGroup` satisfies `IsDynGroupOps`. -/
theorem DynGroup.isDynGroupOps {Λ : Type w} (G : DynGroup.{u} Λ) :
    IsDynGroupOps G.phi G.mul G.one :=
  ⟨G.phi_mul, G.mul_assoc, G.one_mul, G.mul_one, G.phi_one,
    fun l a ↦ ⟨G.inv l a, G.mul_inv l a, G.inv_mul l a⟩⟩

/-- Promote an `IsDynGroupOps` witness to a bundled `DynGroup`. -/
noncomputable def DynGroup.ofOps {Λ : Type w} {X : Type u} {phi : Λ → X → Λ}
    {mul : Λ → X → X → X} {one : X} (h : IsDynGroupOps phi mul one) : DynGroup.{u} Λ where
  carrier := X
  phi := phi
  mul := mul
  phi_mul := h.1
  mul_assoc := h.2.1
  one := one
  one_mul := h.2.2.1
  mul_one := h.2.2.2.1
  phi_one := h.2.2.2.2.1
  inv l a := (h.2.2.2.2.2 l a).choose
  mul_inv l a := (h.2.2.2.2.2 l a).choose_spec.1
  inv_mul l a := (h.2.2.2.2.2 l a).choose_spec.2

/-! ### Matched pairs of dynamical groups -/

/-- Unbundled predicate stating that `(G, H, σ)` with `σ(λ, a, x) = (actL λ a x, actR λ a x)` is
a matched pair of dynamical groups (equations `mp-d-groups-1` through `mp-d-groups-7`). -/
structure IsMatchedPairDynGroup {Λ : Type w} (G H : DynGroup.{u} Λ)
    (actL : Λ → G.carrier → H.carrier → H.carrier)
    (actR : Λ → G.carrier → H.carrier → G.carrier) : Prop where
  /-- Morphism of dynamical sets (`mp-d-groups-7`). -/
  map_phi : ∀ (l : Λ) (a : G.carrier) (x : H.carrier),
    G.phi (H.phi l (actL l a x)) (actR l a x) = H.phi (G.phi l a) x
  /-- Left unit law (`mp-d-groups-1`). -/
  one_actL : ∀ (l : Λ) (x : H.carrier), actL l G.one x = x
  /-- Left action law (`mp-d-groups-2`). -/
  mul_actL : ∀ (l : Λ) (a b : G.carrier) (x : H.carrier),
    actL l (G.mul l a b) x = actL l a (actL (G.phi l a) b x)
  /-- Left cocycle law (`mp-d-groups-3`). -/
  actL_mul : ∀ (l : Λ) (a : G.carrier) (x y : H.carrier),
    actL l a (H.mul (G.phi l a) x y) =
      H.mul l (actL l a x) (actL (H.phi l (actL l a x)) (actR l a x) y)
  /-- Right unit law (`mp-d-groups-4`). -/
  actR_one : ∀ (l : Λ) (a : G.carrier), actR l a H.one = a
  /-- Right action law (`mp-d-groups-5`). -/
  actR_mul : ∀ (l : Λ) (a : G.carrier) (x y : H.carrier),
    actR l a (H.mul (G.phi l a) x y) =
      actR (H.phi l (actL l a x)) (actR l a x) y
  /-- Right cocycle law (`mp-d-groups-6`). -/
  mul_actR : ∀ (l : Λ) (a b : G.carrier) (x : H.carrier),
    actR l (G.mul l a b) x =
      G.mul (H.phi l (actL l (G.mul l a b) x))
        (actR l a (actL (G.phi l a) b x))
        (actR (G.phi l a) b x)

/-- A bundled matched pair `(G, H, σ)` of dynamical groups over `Λ`. -/
@[ext]
structure MatchedPairDynGroup {Λ : Type w} (G H : DynGroup.{u} Λ) : Type (max u w) where
  /-- The left action component `a ⇀^λ x`. -/
  actL : Λ → G.carrier → H.carrier → H.carrier
  /-- The right action component `a ↼^{φ_G(λ, a)} x`. -/
  actR : Λ → G.carrier → H.carrier → G.carrier
  /-- Matched pair axioms. -/
  isMatchedPair : IsMatchedPairDynGroup G H actL actR

namespace IsMatchedPairDynGroup

variable {Λ : Type w} {G H : DynGroup.{u} Λ}
  {actL : Λ → G.carrier → H.carrier → H.carrier}
  {actR : Λ → G.carrier → H.carrier → G.carrier}

/-- In any matched pair of dynamical groups, `e_G ↼^{φ(λ, e_G)} x = e_G`. -/
theorem one_actR (M : IsMatchedPairDynGroup G H actL actR) (l : Λ) (x : H.carrier) :
    actR l G.one x = G.one := by
  have h := M.mul_actR l G.one G.one x
  rw [G.mul_one, G.phi_one, M.one_actL] at h
  exact (G.mul_self_eq_self_iff (H.phi l x) (actR l G.one x)).mp h.symm

/-- In any matched pair of dynamical groups, `a ⇀^λ e_H = e_H`. -/
theorem actL_one (M : IsMatchedPairDynGroup G H actL actR) (l : Λ) (a : G.carrier) :
    actL l a H.one = H.one := by
  let u := actL l a H.one
  let ν := H.phi l u
  let w := actL (G.phi l a) (G.inv l a) H.one
  have hphi_ν : G.phi ν a = G.phi l a := by
    have h := M.map_phi l a H.one
    rwa [M.actR_one, H.phi_one] at h
  have hactR_eq : actR l a w = actR ν a w := by
    have h := M.actR_mul l a H.one w
    rwa [H.one_mul, M.actR_one] at h
  have hactL_w : actL l a w = H.one := by
    have h := M.mul_actL l a (G.inv l a) H.one
    rw [G.mul_inv, M.one_actL] at h
    exact h.symm
  have hu_mul : H.mul l u (actL ν a w) = H.one := by
    have h := M.actL_mul l a H.one w
    rw [H.one_mul, M.actR_one] at h
    exact h.symm.trans hactL_w
  have hphi_nu_w : H.phi ν (actL ν a w) = l := by
    have h := congrArg (H.phi l) hu_mul
    rw [H.phi_mul, H.phi_one] at h
    exact h
  let c := G.mul ν a (G.inv l a)
  have hactL_c : actL ν c H.one = actL ν a w := by
    have h := M.mul_actL ν a (G.inv l a) H.one
    rwa [hphi_ν] at h
  have hmul_l : G.mul l (actR l a w) (G.inv l a) = G.one := by
    have h := M.mul_actR l a (G.inv l a) H.one
    simp only [G.mul_inv, M.one_actL, H.phi_one, M.actR_one] at h
    exact h.symm
  have hmul_nu : G.mul l (actR ν a w) (G.inv l a) = c := by
    have h := M.mul_actR ν a (G.inv l a) H.one
    rw [show G.mul ν a (G.inv l a) = c from rfl, hactL_c, hphi_nu_w, hphi_ν, M.actR_one,
      M.actR_one] at h
    exact h.symm
  have hc : c = G.one := by
    rw [← hmul_nu, ← hactR_eq, hmul_l]
  have hactL_nu_w : actL ν a w = H.one := by
    rw [← hactL_c, hc, M.one_actL]
  rw [hactL_nu_w, H.mul_one] at hu_mul
  exact hu_mul

/-- Left inverse of `a ⇀^λ -` is `ā^λ ⇀^{φ(λ, a)} -`. -/
theorem actL_inv_actL (M : IsMatchedPairDynGroup G H actL actR) (l : Λ) (a : G.carrier)
    (x : H.carrier) : actL (G.phi l a) (G.inv l a) (actL l a x) = x := by
  have h := M.mul_actL (G.phi l a) (G.inv l a) a x
  rw [G.phi_inv, G.inv_mul, M.one_actL] at h
  exact h.symm

/-- Right inverse of `a ⇀^λ -` is `ā^λ ⇀^{φ(λ, a)} -`. -/
theorem actL_actL_inv (M : IsMatchedPairDynGroup G H actL actR) (l : Λ) (a : G.carrier)
    (x : H.carrier) : actL l a (actL (G.phi l a) (G.inv l a) x) = x := by
  have h := M.mul_actL l a (G.inv l a) x
  rw [G.mul_inv, M.one_actL] at h
  exact h.symm

/-- For every `λ ∈ Λ` and `a ∈ G`, the left action `x ↦ a ⇀^λ x` is bijective. -/
theorem actL_bijective (M : IsMatchedPairDynGroup G H actL actR) (l : Λ) (a : G.carrier) :
    Function.Bijective (actL l a) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨actL (G.phi l a) (G.inv l a), M.actL_inv_actL l a, M.actL_actL_inv l a⟩

end IsMatchedPairDynGroup

/-! ### The double dynamical group `H ⋈ G` (Proposition `mp-double`) -/

/-- Structure map `φ_{H × G}(λ, (x, a)) = φ_G(φ_H(λ, x), a)` of the double `H ⋈ G`. -/
def doublePhi {Λ : Type w} (G H : DynGroup.{u} Λ) (l : Λ) (p : H.carrier × G.carrier) : Λ :=
  G.phi (H.phi l p.1) p.2

@[simp]
lemma doublePhi_apply {Λ : Type w} (G H : DynGroup.{u} Λ) (l : Λ)
    (x : H.carrier) (a : G.carrier) :
    doublePhi G H l (x, a) = G.phi (H.phi l x) a := rfl

/-- Multiplication `⋈_λ` of the double `H ⋈ G` associated to `(actL, actR)`. -/
def doubleMul {Λ : Type w} (G H : DynGroup.{u} Λ)
    (actL : Λ → G.carrier → H.carrier → H.carrier)
    (actR : Λ → G.carrier → H.carrier → G.carrier)
    (l : Λ) (p q : H.carrier × G.carrier) : H.carrier × G.carrier :=
  (H.mul l p.1 (actL (H.phi l p.1) p.2 q.1),
    G.mul (H.phi l (H.mul l p.1 (actL (H.phi l p.1) p.2 q.1)))
      (actR (H.phi l p.1) p.2 q.1) q.2)

@[simp]
lemma doubleMul_apply {Λ : Type w} (G H : DynGroup.{u} Λ)
    (actL : Λ → G.carrier → H.carrier → H.carrier)
    (actR : Λ → G.carrier → H.carrier → G.carrier)
    (l : Λ) (x y : H.carrier) (a b : G.carrier) :
    doubleMul G H actL actR l (x, a) (y, b) =
      (H.mul l x (actL (H.phi l x) a y),
        G.mul (H.phi l (H.mul l x (actL (H.phi l x) a y)))
          (actR (H.phi l x) a y) b) := rfl

/-- Explicit inverse formula in the double dynamical group `H ⋈ G`. -/
def doubleInv {Λ : Type w} (G H : DynGroup.{u} Λ)
    (actL : Λ → G.carrier → H.carrier → H.carrier)
    (actR : Λ → G.carrier → H.carrier → G.carrier)
    (l : Λ) (p : H.carrier × G.carrier) : H.carrier × G.carrier :=
  (actL (doublePhi G H l p) (G.inv (H.phi l p.1) p.2) (H.inv l p.1),
    actR (doublePhi G H l p) (G.inv (H.phi l p.1) p.2) (H.inv l p.1))

/-- Morphism property of `doubleMul` for a matched pair of dynamical groups. -/
theorem doublePhi_mul_of_matched {Λ : Type w} {G H : DynGroup.{u} Λ}
    {actL : Λ → G.carrier → H.carrier → H.carrier}
    {actR : Λ → G.carrier → H.carrier → G.carrier}
    (M : IsMatchedPairDynGroup G H actL actR)
    (l : Λ) (p q : H.carrier × G.carrier) :
    doublePhi G H l (doubleMul G H actL actR l p q) =
      doublePhi G H (doublePhi G H l p) q := by
  rcases p with ⟨x, a⟩
  rcases q with ⟨y, b⟩
  simp only [doublePhi_apply, doubleMul_apply, G.phi_mul, H.phi_mul, M.map_phi]

/-- Dynamical associativity of `doubleMul` for a matched pair of dynamical groups. -/
theorem doubleMul_assoc_of_matched {Λ : Type w} {G H : DynGroup.{u} Λ}
    {actL : Λ → G.carrier → H.carrier → H.carrier}
    {actR : Λ → G.carrier → H.carrier → G.carrier}
    (M : IsMatchedPairDynGroup G H actL actR)
    (l : Λ) (p q r : H.carrier × G.carrier) :
    doubleMul G H actL actR l p (doubleMul G H actL actR (doublePhi G H l p) q r) =
      doubleMul G H actL actR l (doubleMul G H actL actR l p q) r := by
  rcases p with ⟨x, a⟩
  rcases q with ⟨y, b⟩
  rcases r with ⟨z, c⟩
  simp only [doublePhi_apply, doubleMul_apply]
  set l₁ := H.phi l x
  set y' := actL l₁ a y
  set a' := actR l₁ a y
  set l₂ := H.phi l₁ y'
  set l₃ := G.phi l₁ a
  set l₄ := H.phi l₃ y
  have hl₂ : H.phi l (H.mul l x y') = l₂ := H.phi_mul l x y'
  have hl₄ : G.phi l₂ a' = l₄ := M.map_phi l₁ a y
  set z' := actL l₄ b z
  set b' := actR l₄ b z
  have hfst :
      H.mul l x (actL l₁ a (H.mul l₃ y z')) =
        H.mul l (H.mul l x y') (actL l₂ (G.mul l₂ a' b) z) := by
    rw [M.actL_mul, H.mul_assoc, M.mul_actL, hl₄]
  have hactR_yz :
      actR l₁ a (H.mul l₃ y z') = actR l₂ a' z' :=
    M.actR_mul l₁ a y z'
  have hmul_actR :
      actR l₂ (G.mul l₂ a' b) z =
        G.mul (H.phi l₂ (actL l₂ (G.mul l₂ a' b) z))
          (actR l₂ a' (actL (G.phi l₂ a') b z)) (actR (G.phi l₂ a') b z) :=
    M.mul_actR l₂ a' b z
  have hphi_mid :
      H.phi l₃ (H.mul l₃ y z') =
        G.phi (H.phi l₂ (actL l₂ (G.mul l₂ a' b) z)) (actR l₂ a' z') := by
    rw [H.phi_mul, M.mul_actL, hl₄, M.map_phi, hl₄]
  apply Prod.ext
  · rw [hl₂, hfst]
  · rw [hl₂, hfst, hactR_yz, hmul_actR, H.phi_mul, hl₂, hl₄, ← G.mul_assoc, hphi_mid]

/-- Left unit law of `doubleMul` for a matched pair of dynamical groups. -/
theorem doubleMul_one_mul_of_matched {Λ : Type w} {G H : DynGroup.{u} Λ}
    {actL : Λ → G.carrier → H.carrier → H.carrier}
    {actR : Λ → G.carrier → H.carrier → G.carrier}
    (M : IsMatchedPairDynGroup G H actL actR)
    (l : Λ) (p : H.carrier × G.carrier) :
    doubleMul G H actL actR l (H.one, G.one) p = p := by
  rcases p with ⟨x, a⟩
  simp [doubleMul_apply, M.one_actL, M.one_actR]

/-- Right unit law of `doubleMul` for a matched pair of dynamical groups. -/
theorem doubleMul_mul_one_of_matched {Λ : Type w} {G H : DynGroup.{u} Λ}
    {actL : Λ → G.carrier → H.carrier → H.carrier}
    {actR : Λ → G.carrier → H.carrier → G.carrier}
    (M : IsMatchedPairDynGroup G H actL actR)
    (l : Λ) (p : H.carrier × G.carrier) :
    doubleMul G H actL actR l p (H.one, G.one) = p := by
  rcases p with ⟨x, a⟩
  simp [doubleMul_apply, M.actL_one, M.actR_one]

/-- Right inverse law of `doubleMul` for a matched pair of dynamical groups. -/
theorem doubleMul_mul_inv_of_matched {Λ : Type w} {G H : DynGroup.{u} Λ}
    {actL : Λ → G.carrier → H.carrier → H.carrier}
    {actR : Λ → G.carrier → H.carrier → G.carrier}
    (M : IsMatchedPairDynGroup G H actL actR)
    (l : Λ) (p : H.carrier × G.carrier) :
    doubleMul G H actL actR l p (doubleInv G H actL actR l p) = (H.one, G.one) := by
  rcases p with ⟨x, a⟩
  have hfac : doubleMul G H actL actR l (x, G.one) (H.one, a) = (x, a) := by
    simp [doubleMul_apply, M.one_actL, M.one_actR]
  have hinv_fac : doubleInv G H actL actR l (x, a) =
      doubleMul G H actL actR (doublePhi G H l (x, a))
        (H.one, G.inv (H.phi l x) a) (H.inv l x, G.one) := by
    simp [doubleInv, doubleMul_apply, H.phi_one, G.mul_one]
  have hphi_x : doublePhi G H l (x, G.one) = H.phi l x := by simp
  have hphi_a : doublePhi G H (H.phi l x) (H.one, a) = doublePhi G H l (x, a) := by simp
  have ha_cancel :
      doubleMul G H actL actR (H.phi l x) (H.one, a) (H.one, G.inv (H.phi l x) a) =
        (H.one, G.one) := by
    simp [doubleMul_apply, M.actL_one, M.actR_one]
  calc
    doubleMul G H actL actR l (x, a) (doubleInv G H actL actR l (x, a))
      = doubleMul G H actL actR l (doubleMul G H actL actR l (x, G.one) (H.one, a))
          (doubleMul G H actL actR (doublePhi G H l (x, a))
            (H.one, G.inv (H.phi l x) a) (H.inv l x, G.one)) := by
          rw [hinv_fac, hfac]
    _ = doubleMul G H actL actR l (x, G.one)
          (doubleMul G H actL actR (H.phi l x) (H.one, a)
            (doubleMul G H actL actR (doublePhi G H (H.phi l x) (H.one, a))
              (H.one, G.inv (H.phi l x) a) (H.inv l x, G.one))) := by
          rw [← hphi_a, ← doubleMul_assoc_of_matched M, hphi_x]
    _ = doubleMul G H actL actR l (x, G.one)
          (doubleMul G H actL actR (H.phi l x)
            (doubleMul G H actL actR (H.phi l x) (H.one, a) (H.one, G.inv (H.phi l x) a))
            (H.inv l x, G.one)) := by
          rw [doubleMul_assoc_of_matched M]
    _ = doubleMul G H actL actR l (x, G.one) (H.inv l x, G.one) := by
          rw [ha_cancel, doubleMul_one_mul_of_matched M]
    _ = (H.one, G.one) := by
          simp [doubleMul_apply, M.one_actL, M.one_actR]

/-- Left inverse law of `doubleMul` for a matched pair of dynamical groups. -/
theorem doubleMul_inv_mul_of_matched {Λ : Type w} {G H : DynGroup.{u} Λ}
    {actL : Λ → G.carrier → H.carrier → H.carrier}
    {actR : Λ → G.carrier → H.carrier → G.carrier}
    (M : IsMatchedPairDynGroup G H actL actR)
    (l : Λ) (p : H.carrier × G.carrier) :
    doubleMul G H actL actR (doublePhi G H l p) (doubleInv G H actL actR l p) p =
      (H.one, G.one) := by
  rcases p with ⟨x, a⟩
  have hfac : (x, a) = doubleMul G H actL actR l (x, G.one) (H.one, a) := by
    simp [doubleMul_apply, M.one_actL, M.one_actR]
  have hinv_fac : doubleInv G H actL actR l (x, a) =
      doubleMul G H actL actR (doublePhi G H l (x, a))
        (H.one, G.inv (H.phi l x) a) (H.inv l x, G.one) := by
    simp [doubleInv, doubleMul_apply, H.phi_one, G.mul_one]
  have hphi_g : doublePhi G H (doublePhi G H l (x, a)) (H.one, G.inv (H.phi l x) a) =
      H.phi l x := by
    simp [doublePhi_apply]
  have hphi_h : doublePhi G H (H.phi l x) (H.inv l x, G.one) = l := by
    simp [doublePhi_apply]
  have hx_cancel :
      doubleMul G H actL actR (H.phi l x) (H.inv l x, G.one) (x, G.one) = (H.one, G.one) := by
    simp [doubleMul_apply, M.one_actL, M.one_actR]
  calc
    doubleMul G H actL actR (doublePhi G H l (x, a)) (doubleInv G H actL actR l (x, a)) (x, a)
      = doubleMul G H actL actR (doublePhi G H l (x, a))
          (doubleMul G H actL actR (doublePhi G H l (x, a))
            (H.one, G.inv (H.phi l x) a) (H.inv l x, G.one))
          (doubleMul G H actL actR l (x, G.one) (H.one, a)) := by
          rw [hinv_fac, ← hfac]
    _ = doubleMul G H actL actR (doublePhi G H l (x, a)) (H.one, G.inv (H.phi l x) a)
          (doubleMul G H actL actR (H.phi l x) (H.inv l x, G.one)
            (doubleMul G H actL actR (doublePhi G H (H.phi l x) (H.inv l x, G.one))
              (x, G.one) (H.one, a))) := by
          rw [← doubleMul_assoc_of_matched M, hphi_g, hphi_h]
    _ = doubleMul G H actL actR (doublePhi G H l (x, a)) (H.one, G.inv (H.phi l x) a)
          (doubleMul G H actL actR (H.phi l x)
            (doubleMul G H actL actR (H.phi l x) (H.inv l x, G.one) (x, G.one))
            (H.one, a)) := by
          rw [doubleMul_assoc_of_matched M]
    _ = doubleMul G H actL actR (doublePhi G H l (x, a)) (H.one, G.inv (H.phi l x) a)
          (H.one, a) := by
          rw [hx_cancel, doubleMul_one_mul_of_matched M]
    _ = (H.one, G.one) := by
          simp [doubleMul_apply, M.actL_one, M.actR_one]

/-- The double dynamical group `H ⋈ G` of a matched pair `(G, H, σ)` (Proposition `mp-double`). -/
def MatchedPairDynGroup.doubleDynGroup {Λ : Type w} {G H : DynGroup.{u} Λ}
    (M : MatchedPairDynGroup G H) : DynGroup.{u} Λ where
  carrier := H.carrier × G.carrier
  phi := doublePhi G H
  mul := doubleMul G H M.actL M.actR
  phi_mul := doublePhi_mul_of_matched M.isMatchedPair
  mul_assoc := doubleMul_assoc_of_matched M.isMatchedPair
  one := (H.one, G.one)
  one_mul := doubleMul_one_mul_of_matched M.isMatchedPair
  mul_one := doubleMul_mul_one_of_matched M.isMatchedPair
  phi_one l := by simp
  inv := doubleInv G H M.actL M.actR
  mul_inv := doubleMul_mul_inv_of_matched M.isMatchedPair
  inv_mul := doubleMul_inv_mul_of_matched M.isMatchedPair

/-- Proposition `mp-double`: `(G, H, σ)` is a matched pair of dynamical groups if and only if
`(H × G, Λ, φ_{H × G}, {⋈_λ})` is a dynamical group with unit `(e_H, e_G)`. -/
theorem isMatchedPairDynGroup_iff_double_isDynGroupOps {Λ : Type w} (G H : DynGroup.{u} Λ)
    (actL : Λ → G.carrier → H.carrier → H.carrier)
    (actR : Λ → G.carrier → H.carrier → G.carrier) :
    IsMatchedPairDynGroup G H actL actR ↔
      IsDynGroupOps (doublePhi G H) (doubleMul G H actL actR) (H.one, G.one) := by
  constructor
  · intro M
    exact (MatchedPairDynGroup.doubleDynGroup ⟨actL, actR, M⟩).isDynGroupOps
  · rintro ⟨hphi_mul, hassoc, hone_mul, hmul_one, _, _⟩
    have hone_actL : ∀ (l : Λ) (x : H.carrier), actL l G.one x = x := fun l x ↦ by
      have h := congrArg Prod.fst (hone_mul l (x, G.one))
      simpa [doubleMul_apply] using h
    have hactL_one : ∀ (l : Λ) (a : G.carrier), actL l a H.one = H.one := fun l a ↦ by
      have h := congrArg Prod.fst (hmul_one l (H.one, a))
      simpa [doubleMul_apply] using h
    have hactR_one : ∀ (l : Λ) (a : G.carrier), actR l a H.one = a := fun l a ↦ by
      have h := congrArg Prod.snd (hmul_one l (H.one, a))
      simpa [doubleMul_apply, hactL_one] using h
    have hone_actR : ∀ (l : Λ) (x : H.carrier), actR l G.one x = G.one := fun l x ↦ by
      have h := congrArg Prod.snd (hone_mul l (x, G.one))
      simpa [doubleMul_apply, hone_actL] using h
    have hmap_phi : ∀ (l : Λ) (a : G.carrier) (x : H.carrier),
        G.phi (H.phi l (actL l a x)) (actR l a x) = H.phi (G.phi l a) x := fun l a x ↦ by
      have h := hphi_mul l (H.one, a) (x, G.one)
      simpa [doublePhi_apply, doubleMul_apply] using h
    have hmul_actL_actR : ∀ (l : Λ) (a b : G.carrier) (x : H.carrier),
        actL l (G.mul l a b) x = actL l a (actL (G.phi l a) b x) ∧
        actR l (G.mul l a b) x =
          G.mul (H.phi l (actL l (G.mul l a b) x))
            (actR l a (actL (G.phi l a) b x)) (actR (G.phi l a) b x) := fun l a b x ↦ by
      have h := hassoc l (H.one, a) (H.one, b) (x, G.one)
      simp only [doublePhi_apply, doubleMul_apply, H.phi_one, H.one_mul, hactL_one,
        hactR_one, G.mul_one] at h
      have h1 : actL l (G.mul l a b) x = actL l a (actL (G.phi l a) b x) :=
        (congrArg Prod.fst h).symm
      have h2 := (congrArg Prod.snd h).symm
      refine ⟨h1, ?_⟩
      simpa only [← h1] using h2
    have hactL_actR_mul : ∀ (l : Λ) (a : G.carrier) (x y : H.carrier),
        actL l a (H.mul (G.phi l a) x y) =
          H.mul l (actL l a x) (actL (H.phi l (actL l a x)) (actR l a x) y) ∧
        actR l a (H.mul (G.phi l a) x y) =
          actR (H.phi l (actL l a x)) (actR l a x) y := fun l a x y ↦ by
      have h := hassoc l (H.one, a) (x, G.one) (y, G.one)
      simp only [doublePhi_apply, doubleMul_apply, H.phi_one, H.one_mul, hone_actL,
        hone_actR, G.mul_one] at h
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    exact
      { map_phi := hmap_phi
        one_actL := hone_actL
        mul_actL := fun l a b x ↦ (hmul_actL_actR l a b x).1
        actL_mul := fun l a x y ↦ (hactL_actR_mul l a x y).1
        actR_one := hactR_one
        actR_mul := fun l a x y ↦ (hactL_actR_mul l a x y).2
        mul_actR := fun l a b x ↦ (hmul_actL_actR l a b x).2 }

/-- The braiding map `σ(λ, (a, x)) = (a ⇀^λ x, a ↼^{φ_G(λ, a)} x)` of a matched pair. -/
def MatchedPairDynGroup.sigma {Λ : Type w} {G H : DynGroup.{u} Λ}
    (M : MatchedPairDynGroup G H) (l : Λ) (p : G.carrier × H.carrier) :
    H.carrier × G.carrier :=
  (M.actL l p.1 p.2, M.actR l p.1 p.2)

/-- Explicit inverse of `M.sigma l : G × H → H × G`. -/
def MatchedPairDynGroup.sigmaInv {Λ : Type w} {G H : DynGroup.{u} Λ}
    (M : MatchedPairDynGroup G H) (l : Λ) (q : H.carrier × G.carrier) :
    G.carrier × H.carrier :=
  let ν := doublePhi G H l q
  let x' := M.actL ν (G.inv (H.phi l q.1) q.2) (H.inv l q.1)
  let a' := M.actR ν (G.inv (H.phi l q.1) q.2) (H.inv l q.1)
  (G.inv (H.phi ν x') a', H.inv ν x')

/-- For every matched pair `(G, H, σ)` and every `λ ∈ Λ`, the map `σ_λ : G × H → H × G` is
bijective (hence `σ : G ⊗ H ⟶ H ⊗ G` is an isomorphism of dynamical sets). -/
theorem MatchedPairDynGroup.sigma_bijective {Λ : Type w} {G H : DynGroup.{u} Λ}
    (M : MatchedPairDynGroup G H) (l : Λ) : Function.Bijective (M.sigma l) := by
  have hD_inv_oneL : ∀ (μ : Λ) (x : H.carrier),
      M.doubleDynGroup.inv μ (x, G.one) = (H.inv μ x, G.one) := fun μ x ↦ by
    symm
    apply M.doubleDynGroup.eq_inv_of_mul_eq_one (l := μ) (a := (x, G.one))
    simp [MatchedPairDynGroup.doubleDynGroup, doubleMul_apply,
      M.isMatchedPair.one_actL, M.isMatchedPair.one_actR]
  have hD_inv_oneR : ∀ (μ : Λ) (a : G.carrier),
      M.doubleDynGroup.inv μ (H.one, a) = (H.one, G.inv μ a) := fun μ a ↦ by
    symm
    apply M.doubleDynGroup.eq_inv_of_mul_eq_one (l := μ) (a := (H.one, a))
    simp [MatchedPairDynGroup.doubleDynGroup, doubleMul_apply,
      M.isMatchedPair.actL_one, M.isMatchedPair.actR_one]
  refine Function.bijective_iff_has_inverse.mpr ⟨M.sigmaInv l, ?_, ?_⟩
  · rintro ⟨a, x⟩
    have hmul :
        M.doubleDynGroup.mul l (H.one, a) (x, G.one) = M.sigma l (a, x) := by
      simp [MatchedPairDynGroup.doubleDynGroup, doubleMul_apply, MatchedPairDynGroup.sigma]
    have hinv_eq :
        M.doubleDynGroup.inv l (M.sigma l (a, x)) = (H.inv (G.phi l a) x, G.inv l a) := by
      rw [← hmul]
      have hrev := M.doubleDynGroup.inv_mul_rev l (H.one, a) (x, G.one)
      have hphi1 : M.doubleDynGroup.phi l (H.one, a) = G.phi l a := by
        simp [MatchedPairDynGroup.doubleDynGroup]
      rw [hrev, hphi1, hD_inv_oneL, hD_inv_oneR]
      simp [MatchedPairDynGroup.doubleDynGroup, doubleMul_apply,
        M.isMatchedPair.one_actL, M.isMatchedPair.one_actR]
    have h1 := congrArg Prod.fst hinv_eq
    have h2 := congrArg Prod.snd hinv_eq
    have hν : doublePhi G H l (M.sigma l (a, x)) = H.phi (G.phi l a) x := by
      simp [doublePhi_apply, MatchedPairDynGroup.sigma, M.isMatchedPair.map_phi]
    change (G.inv (H.phi (doublePhi G H l (M.sigma l (a, x)))
          (M.doubleDynGroup.inv l (M.sigma l (a, x))).1)
        (M.doubleDynGroup.inv l (M.sigma l (a, x))).2,
      H.inv (doublePhi G H l (M.sigma l (a, x)))
        (M.doubleDynGroup.inv l (M.sigma l (a, x))).1) = (a, x)
    rw [h1, h2, hν, H.phi_inv, G.inv_inv, H.inv_inv]
  · rintro ⟨y, b⟩
    let ν := doublePhi G H l (y, b)
    let x' := M.actL ν (G.inv (H.phi l y) b) (H.inv l y)
    let a' := M.actR ν (G.inv (H.phi l y) b) (H.inv l y)
    have hphi_x'a' : G.phi (H.phi ν x') a' = l := by
      have h := M.isMatchedPair.map_phi ν (G.inv (H.phi l y) b) (H.inv l y)
      simpa [ν, x', a', doublePhi_apply, G.phi_inv, H.phi_inv] using h
    have hmul :
        M.doubleDynGroup.mul l (H.one, G.inv (H.phi ν x') a') (H.inv ν x', G.one) =
          M.sigma l (M.sigmaInv l (y, b)) := by
      simp [MatchedPairDynGroup.doubleDynGroup, doubleMul_apply,
        MatchedPairDynGroup.sigma, MatchedPairDynGroup.sigmaInv, ν, x', a']
    have hinv_eq : M.doubleDynGroup.inv l (M.sigma l (M.sigmaInv l (y, b))) = (x', a') := by
      rw [← hmul]
      have hrev :=
        M.doubleDynGroup.inv_mul_rev l (H.one, G.inv (H.phi ν x') a') (H.inv ν x', G.one)
      have hphi1 : M.doubleDynGroup.phi l (H.one, G.inv (H.phi ν x') a') = H.phi ν x' := by
        simpa [MatchedPairDynGroup.doubleDynGroup, doublePhi_apply, hphi_x'a'] using
          G.phi_inv (H.phi ν x') a'
      have hinv1 : G.inv l (G.inv (H.phi ν x') a') = a' := by
        simpa [hphi_x'a'] using G.inv_inv (H.phi ν x') a'
      have hinv2 : H.inv (H.phi ν x') (H.inv ν x') = x' := H.inv_inv ν x'
      rw [hrev, hphi1, hD_inv_oneL, hD_inv_oneR, hinv1, hinv2]
      simp [MatchedPairDynGroup.doubleDynGroup, doubleMul_apply,
        M.isMatchedPair.one_actL, M.isMatchedPair.one_actR]
    have hphi_sigma : M.doubleDynGroup.phi l (M.sigma l (M.sigmaInv l (y, b))) = ν := by
      have h := M.isMatchedPair.map_phi l (G.inv (H.phi ν x') a') (H.inv ν x')
      have hphi1 : G.phi l (G.inv (H.phi ν x') a') = H.phi ν x' := by
        simpa [hphi_x'a'] using G.phi_inv (H.phi ν x') a'
      change G.phi (H.phi l (M.actL l (G.inv (H.phi ν x') a') (H.inv ν x')))
        (M.actR l (G.inv (H.phi ν x') a') (H.inv ν x')) = ν
      rw [h, hphi1, H.phi_inv]
    have hDinv_yb : M.doubleDynGroup.inv l (y, b) = (x', a') := rfl
    have hfinal := congrArg (M.doubleDynGroup.inv ν) (hinv_eq.trans hDinv_yb.symm)
    have hL := M.doubleDynGroup.inv_inv l (M.sigma l (M.sigmaInv l (y, b)))
    rw [hphi_sigma] at hL
    have hR := M.doubleDynGroup.inv_inv l (y, b)
    change M.doubleDynGroup.inv ν (M.doubleDynGroup.inv l (y, b)) = (y, b) at hR
    rw [hL, hR] at hfinal
    exact hfinal

/-! ### Compatible actions and the DYBE (Proposition `com-solution`) -/

/-- Condition `compatible-action-3` automatically implies the weight-zero condition on a dynamical
group. -/
theorem weightZero_of_compatibleAction3 {Λ : Type w} (G : DynGroup.{u} Λ)
    (R : Λ → G.carrier × G.carrier → G.carrier × G.carrier)
    (h3 : ∀ (l : Λ) (a b : G.carrier),
      G.mul l (R l (a, b)).1 (R l (a, b)).2 = G.mul l a b) :
    WeightZero G.toDynSet R := by
  intro l a b
  rw [← G.phi_mul, h3 l a b, G.phi_mul]

/-- Repaired Proposition `com-solution`: if `R(λ, a, b) = (φ^λ_a(b), ψ^λ_b(a))` satisfies the
three compatible-action equations (`compatible-action-1`..`3`) together with the source
compatibility condition `hsrc`, then `R` satisfies the dynamical Yang-Baxter equation on `G`. -/
theorem satisfiesDYBE_of_compatibleActions {Λ : Type w} (G : DynGroup.{u} Λ)
    (R : Λ → G.carrier × G.carrier → G.carrier × G.carrier)
    (h1 : ∀ (l : Λ) (a b c : G.carrier),
      (R l (G.mul l a b, c)).1 = (R l (a, (R (G.phi l a) (b, c)).1)).1)
    (h2 : ∀ (l : Λ) (a b c : G.carrier),
      (R l (a, G.mul (G.phi l a) b c)).2 =
        (R (G.phi l (R l (a, b)).1) ((R l (a, b)).2, c)).2)
    (h3 : ∀ (l : Λ) (a b : G.carrier),
      G.mul l (R l (a, b)).1 (R l (a, b)).2 = G.mul l a b)
    (hsrc : ∀ (l : Λ) (a b c : G.carrier),
      G.phi l (R l (a, G.mul (G.phi l a) b c)).1 =
        G.phi (G.phi l (R l (a, b)).1) (R (G.phi l (R l (a, b)).1) ((R l (a, b)).2, c)).1) :
    SatisfiesDYBE G.toDynSet R := by
  intro l a b c
  simp only [dybeMap12_apply, dybeMap23_apply]
  set d := (R l (a, b)).1
  set e := (R l (a, b)).2
  set f := (R (G.phi l d) (e, c)).1
  set g := (R (G.phi l d) (e, c)).2
  set h := (R l (d, f)).1
  set k := (R l (d, f)).2
  set q := (R (G.phi l a) (b, c)).1
  set r := (R (G.phi l a) (b, c)).2
  set s := (R l (a, q)).1
  set t := (R l (a, q)).2
  set v := (R (G.phi l s) (t, r)).1
  set w := (R (G.phi l s) (t, r)).2
  have hde : G.mul l d e = G.mul l a b := h3 l a b
  have hfg : G.mul (G.phi l d) f g = G.mul (G.phi l d) e c := h3 (G.phi l d) e c
  have hhk : G.mul l h k = G.mul l d f := h3 l d f
  have hqr : G.mul (G.phi l a) q r = G.mul (G.phi l a) b c := h3 (G.phi l a) b c
  have hst : G.mul l s t = G.mul l a q := h3 l a q
  have hvw : G.mul (G.phi l s) v w = G.mul (G.phi l s) t r := h3 (G.phi l s) t r
  have hs_eq_h : h = s := by
    calc
      h = (R l (d, f)).1 := rfl
      _ = (R l (G.mul l d e, c)).1 := (h1 l d e c).symm
      _ = (R l (G.mul l a b, c)).1 := by rw [hde]
      _ = (R l (a, q)).1 := h1 l a b c
      _ = s := rfl
  have hg_eq_w : g = w := by
    calc
      g = (R (G.phi l d) (e, c)).2 := rfl
      _ = (R l (a, G.mul (G.phi l a) b c)).2 := (h2 l a b c).symm
      _ = (R l (a, G.mul (G.phi l a) q r)).2 := by rw [← hqr]
      _ = (R (G.phi l s) (t, r)).2 := h2 l a q r
      _ = w := rfl
  have hlhs_prod : G.mul l (G.mul l h k) g = G.mul l (G.mul l a b) c := by
    calc
      G.mul l (G.mul l h k) g = G.mul l (G.mul l d f) g := by rw [hhk]
      _ = G.mul l d (G.mul (G.phi l d) f g) := (G.mul_assoc l d f g).symm
      _ = G.mul l d (G.mul (G.phi l d) e c) := by rw [hfg]
      _ = G.mul l (G.mul l d e) c := G.mul_assoc l d e c
      _ = G.mul l (G.mul l a b) c := by rw [hde]
  have hrhs_prod : G.mul l (G.mul l s v) w = G.mul l (G.mul l a b) c := by
    calc
      G.mul l (G.mul l s v) w = G.mul l s (G.mul (G.phi l s) v w) := (G.mul_assoc l s v w).symm
      _ = G.mul l s (G.mul (G.phi l s) t r) := by rw [hvw]
      _ = G.mul l (G.mul l s t) r := G.mul_assoc l s t r
      _ = G.mul l (G.mul l a q) r := by rw [hst]
      _ = G.mul l a (G.mul (G.phi l a) q r) := (G.mul_assoc l a q r).symm
      _ = G.mul l a (G.mul (G.phi l a) b c) := by rw [hqr]
      _ = G.mul l (G.mul l a b) c := G.mul_assoc l a b c
  have hprod : G.mul l h (G.mul (G.phi l h) k g) = G.mul l h (G.mul (G.phi l h) v g) := by
    rw [G.mul_assoc, hlhs_prod, ← hrhs_prod, ← hs_eq_h, ← hg_eq_w, G.mul_assoc]
  have hkv_mul : G.mul (G.phi l h) k g = G.mul (G.phi l h) v g := G.left_cancel hprod
  have hphi_k_eq_v : G.phi (G.phi l h) k = G.phi (G.phi l h) v := by
    calc
      G.phi (G.phi l h) k = G.phi l (G.mul l h k) := (G.phi_mul l h k).symm
      _ = G.phi l (G.mul l d f) := by rw [hhk]
      _ = G.phi (G.phi l d) f := G.phi_mul l d f
      _ = G.phi l (R l (a, G.mul (G.phi l a) b c)).1 := (hsrc l a b c).symm
      _ = G.phi l (R l (a, G.mul (G.phi l a) q r)).1 := by rw [← hqr]
      _ = G.phi (G.phi l s) v := hsrc l a q r
      _ = G.phi (G.phi l h) v := by rw [hs_eq_h]
  have hk_eq_v : k = v := G.right_cancel_of_phi_eq hkv_mul hphi_k_eq_v
  exact Prod.ext hs_eq_h (Prod.ext hk_eq_v hg_eq_w)

/-- Repaired Proposition `com-solution` (isomorphism version): adding bijectivity of each `R_λ`
yields a solution of the DYBE in the sense of Definition `defi:dYBE`. -/
theorem isDYBESolution_of_compatibleActions {Λ : Type w} (G : DynGroup.{u} Λ)
    (R : Λ → G.carrier × G.carrier → G.carrier × G.carrier)
    (h1 : ∀ (l : Λ) (a b c : G.carrier),
      (R l (G.mul l a b, c)).1 = (R l (a, (R (G.phi l a) (b, c)).1)).1)
    (h2 : ∀ (l : Λ) (a b c : G.carrier),
      (R l (a, G.mul (G.phi l a) b c)).2 =
        (R (G.phi l (R l (a, b)).1) ((R l (a, b)).2, c)).2)
    (h3 : ∀ (l : Λ) (a b : G.carrier),
      G.mul l (R l (a, b)).1 (R l (a, b)).2 = G.mul l a b)
    (hsrc : ∀ (l : Λ) (a b c : G.carrier),
      G.phi l (R l (a, G.mul (G.phi l a) b c)).1 =
        G.phi (G.phi l (R l (a, b)).1) (R (G.phi l (R l (a, b)).1) ((R l (a, b)).2, c)).1)
    (hbij : ∀ l : Λ, Function.Bijective (R l)) :
    IsDYBESolution G.toDynSet R :=
  ⟨weightZero_of_compatibleAction3 G R h3, hbij,
    satisfiesDYBE_of_compatibleActions G R h1 h2 h3 hsrc⟩

/-- On a constant dynamical group, source compatibility holds automatically, so the three
compatible-action equations alone imply the DYBE. -/
theorem satisfiesDYBE_of_compatibleActions_const {Λ : Type w} (G : DynGroup.{u} Λ)
    (hconst : G.IsConstant)
    (R : Λ → G.carrier × G.carrier → G.carrier × G.carrier)
    (h1 : ∀ (l : Λ) (a b c : G.carrier),
      (R l (G.mul l a b, c)).1 = (R l (a, (R (G.phi l a) (b, c)).1)).1)
    (h2 : ∀ (l : Λ) (a b c : G.carrier),
      (R l (a, G.mul (G.phi l a) b c)).2 =
        (R (G.phi l (R l (a, b)).1) ((R l (a, b)).2, c)).2)
    (h3 : ∀ (l : Λ) (a b : G.carrier),
      G.mul l (R l (a, b)).1 (R l (a, b)).2 = G.mul l a b) :
    SatisfiesDYBE G.toDynSet R :=
  satisfiesDYBE_of_compatibleActions G R h1 h2 h3 (fun l _ _ _ ↦ by simp [hconst l])

/-! ### Braided dynamical groups and the category `BDG` -/

/-- A braided dynamical group `(G, σ)` over `Λ` is a dynamical group `G` together with a matched
pair structure `(G, G, σ)` satisfying `(a ⇀^λ b) ∘_λ (a ↼^{φ(λ, a)} b) = a ∘_λ b`. -/
@[ext]
structure BraidedDynGroup (Λ : Type w) : Type (max u w + 1) extends DynGroup.{u} Λ where
  /-- Left action component `a ⇀^λ b`. -/
  actL : Λ → carrier → carrier → carrier
  /-- Right action component `a ↼^{φ(λ, a)} b`. -/
  actR : Λ → carrier → carrier → carrier
  /-- Matched pair axioms for `(G, G, σ)`. -/
  isMatchedPair : IsMatchedPairDynGroup toDynGroup toDynGroup actL actR
  /-- Braiding compatibility `(a ⇀^λ b) ∘_λ (a ↼^{φ(λ, a)} b) = a ∘_λ b` (`braided-com`). -/
  braided_compat : ∀ (l : Λ) (a b : carrier), mul l (actL l a b) (actR l a b) = mul l a b

namespace BraidedDynGroup

variable {Λ : Type w} (G : BraidedDynGroup.{u} Λ)

/-- View a braided dynamical group as a matched pair of `G` with itself. -/
def toMatchedPair : MatchedPairDynGroup G.toDynGroup G.toDynGroup where
  actL := G.actL
  actR := G.actR
  isMatchedPair := G.isMatchedPair

/-- The braiding map `σ(λ, (a, b)) = (a ⇀^λ b, a ↼^{φ(λ, a)} b)` of a braided dynamical group. -/
def sigma (l : Λ) (p : G.carrier × G.carrier) : G.carrier × G.carrier :=
  (G.actL l p.1 p.2, G.actR l p.1 p.2)

@[simp]
lemma sigma_apply (l : Λ) (a b : G.carrier) :
    G.sigma l (a, b) = (G.actL l a b, G.actR l a b) := rfl

/-- The right action of a braided dynamical group is uniquely determined by `actL` and `mul`:
`a ↼^{φ(λ, a)} b = (a ⇀^λ b)⁻^λ ∘_{φ(λ, a ⇀^λ b)} (a ∘_λ b)`. -/
theorem actR_eq (l : Λ) (a b : G.carrier) :
    G.actR l a b =
      G.mul (G.phi l (G.actL l a b)) (G.inv l (G.actL l a b)) (G.mul l a b) := by
  apply G.left_cancel (l := l) (a := G.actL l a b)
  rw [G.braided_compat, G.mul_inv_cancel_left]

/-- Theorem `braided-solution` (sharp form): for every braided dynamical group `(G, σ)`, the
braiding `σ` is a left non-degenerate isomorphism solution of the dynamical Yang-Baxter equation
on `(G, Λ, φ_G)`. -/
theorem isLeftNondegenerateDYBE : IsLeftNondegenerateDYBE G.toDynSet G.sigma := by
  refine ⟨isDYBESolution_of_compatibleActions G.toDynGroup G.sigma ?_ ?_ ?_ ?_ ?_, ?_⟩
  · intro l a b c
    exact G.isMatchedPair.mul_actL l a b c
  · intro l a b c
    exact G.isMatchedPair.actR_mul l a b c
  · intro l a b
    exact G.braided_compat l a b
  · intro l a b c
    change G.phi l (G.actL l a (G.mul (G.phi l a) b c)) =
      G.phi (G.phi l (G.actL l a b))
        (G.actL (G.phi l (G.actL l a b)) (G.actR l a b) c)
    rw [G.isMatchedPair.actL_mul, G.phi_mul]
  · intro l
    exact G.toMatchedPair.sigma_bijective l
  · intro l a
    exact G.isMatchedPair.actL_bijective l a

/-- The braided dynamical set `(G, σ)` induced by a braided dynamical group. -/
def toBraidedDynSet : BraidedDynSet.{u} Λ where
  toDynSet := G.toDynSet
  sol := G.sigma
  isSol := G.isLeftNondegenerateDYBE.1

/-- On a constant braided dynamical group, the right component `ψ^λ_b(a) = a ↼^λ b` is also
bijective, so `σ` is a fully non-degenerate solution of the DYBE. -/
theorem isNondegenerateDYBE_of_isConstant (hconst : G.toDynGroup.IsConstant) :
    IsNondegenerateDYBE G.toDynSet G.sigma := by
  refine ⟨G.isLeftNondegenerateDYBE.1, G.isLeftNondegenerateDYBE.2, fun l b ↦ ?_⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨fun a ↦ G.actR l a (G.inv l b), ?_, ?_⟩
  · intro a
    change G.actR l (G.actR l a b) (G.inv l b) = a
    have h := G.isMatchedPair.actR_mul l a b (G.inv l b)
    simpa [hconst l, G.mul_inv, G.isMatchedPair.actR_one] using h.symm
  · intro a
    change G.actR l (G.actR l a (G.inv l b)) b = a
    have h := G.isMatchedPair.actR_mul l a (G.inv l b) b
    have hinv := G.inv_mul l b
    rw [hconst l b] at hinv
    simpa [hconst l, hinv, G.isMatchedPair.actR_one] using h.symm

end BraidedDynGroup

/-- A homomorphism of braided dynamical groups is a homomorphism of dynamical groups intertwining
the braiding maps: `(Ψ ⊗ Ψ)_λ ∘ σ_λ = σ'_λ ∘ (Ψ ⊗ Ψ)_λ` (`homo-braided-d-groups`). -/
@[ext]
structure BraidedDynGroupHom {Λ : Type w} (G H : BraidedDynGroup.{u} Λ) : Type (max u w)
    extends DynGroupHom G.toDynGroup H.toDynGroup where
  /-- Intertwining condition on `actL`. -/
  map_actL : ∀ (l : Λ) (a b : G.carrier),
    toFun l (G.actL l a b) = H.actL l (toFun l a) (toFun (G.phi l a) b)
  /-- Intertwining condition on `actR`. -/
  map_actR : ∀ (l : Λ) (a b : G.carrier),
    toFun (G.phi l (G.actL l a b)) (G.actR l a b) =
      H.actR l (toFun l a) (toFun (G.phi l a) b)

namespace BraidedDynGroupHom

variable {Λ : Type w} {G H K : BraidedDynGroup.{u} Λ}

/-- The identity homomorphism of a braided dynamical group. -/
def id (G : BraidedDynGroup.{u} Λ) : BraidedDynGroupHom G G where
  toDynGroupHom := DynGroupHom.id G.toDynGroup
  map_actL _ _ _ := rfl
  map_actR _ _ _ := rfl

/-- Composition of homomorphisms of braided dynamical groups. -/
def comp (g : BraidedDynGroupHom H K) (f : BraidedDynGroupHom G H) :
    BraidedDynGroupHom G K where
  toDynGroupHom := DynGroupHom.comp g.toDynGroupHom f.toDynGroupHom
  map_actL l a b := by
    change g.toFun l (f.toFun l (G.actL l a b)) =
      K.actL l (g.toFun l (f.toFun l a)) (g.toFun (G.phi l a) (f.toFun (G.phi l a) b))
    rw [f.map_actL, g.map_actL, f.map_phi]
  map_actR l a b := by
    change g.toFun (G.phi l (G.actL l a b)) (f.toFun (G.phi l (G.actL l a b)) (G.actR l a b)) =
      K.actR l (g.toFun l (f.toFun l a)) (g.toFun (G.phi l a) (f.toFun (G.phi l a) b))
    have h1 := f.map_actR l a b
    have h2 := g.map_actR l (f.toFun l a) (f.toFun (G.phi l a) b)
    rw [f.map_phi, ← f.map_actL, f.map_phi] at h2
    rw [h1, h2]

/-- Every homomorphism of braided dynamical groups induces a morphism of the underlying braided
dynamical sets. -/
def toBraidedDynSetHom (f : BraidedDynGroupHom G H) :
    BraidedDynSetHom G.toBraidedDynSet H.toBraidedDynSet where
  toDynSetHom := f.toDynSetHom
  map_sol l a b := Prod.ext (f.map_actL l a b) (f.map_actR l a b)

end BraidedDynGroupHom

/-- The category `BDG` of braided dynamical groups over `Λ`. -/
instance instCategoryBraidedDynGroup (Λ : Type w) :
    Category.{max u w} (BraidedDynGroup.{u} Λ) where
  Hom G H := BraidedDynGroupHom G H
  id G := BraidedDynGroupHom.id G
  comp f g := BraidedDynGroupHom.comp g f
  id_comp _ := BraidedDynGroupHom.ext (funext fun _ ↦ funext fun _ ↦ rfl)
  comp_id _ := BraidedDynGroupHom.ext (funext fun _ ↦ funext fun _ ↦ rfl)
  assoc _ _ _ := BraidedDynGroupHom.ext (funext fun _ ↦ funext fun _ ↦ rfl)

@[ext]
theorem braidedDynGroup_hom_ext {Λ : Type w} {G H : BraidedDynGroup.{u} Λ} {f g : G ⟶ H}
    (h : ∀ (l : Λ) (x : G.carrier),
      (f : BraidedDynGroupHom G H).toFun l x = (g : BraidedDynGroupHom G H).toFun l x) :
    f = g :=
  BraidedDynGroupHom.ext (funext fun l ↦ funext (h l))

end Papers.arxiv_2509_21708
