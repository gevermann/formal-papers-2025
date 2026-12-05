module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Heus, "Powers of commutators in infinite
   groups", arXiv:2505.06130 (v1), https://arxiv.org/abs/2505.06130. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PresentedGroup
public import Papers.arxiv_2505_06130.Defs
public import TauCeti.GroupTheory.TriangleGroup.Basic

import Mathlib.Algebra.Group.ULift
import Mathlib.Tactic.FinCases

/-!
# Universal Quasi-Burnside and Quasi-Honda Groups

This module formalizes the Section 2 universal presented groups of Daan Heus, *"Powers of
commutators in infinite groups"* (`arXiv:2505.06130v1`), including `B_{k,l,m}` and `H_{k,m}`,
their universal properties, the universal characterizations of `(k, l, m, r)`-quasi-Burnside and
`(k, m, r)`-quasi-Honda groups, and the isomorphism `B_{k,l,m} ≃* Δ(l, k, m)`.

## Main declarations

* `Papers.«arxiv-2505.06130».universalBurnsideRelators`,
  `Papers.«arxiv-2505.06130».UniversalBurnsideGroup`,
  `Papers.«arxiv-2505.06130».UniversalBurnsideGroup.equivTriangleGroup`: the universal
  `(k, l, m)`-Burnside group `B_{k,l,m}`, its universal property, and the isomorphism
  `B_{k,l,m} ≃* Δ(l, k, m)`.
* `Papers.«arxiv-2505.06130».universalHondaRelators`,
  `Papers.«arxiv-2505.06130».UniversalHondaGroup`: the universal `(k, m)`-Honda group `H_{k,m}`
  and its universal property.
* `Papers.«arxiv-2505.06130».forall_isParamsQuasiBurnside_iff`,
  `Papers.«arxiv-2505.06130».forall_isParamsQuasiHonda_iff`: universal characterizations of
  `(k, l, m, r)`-quasi-Burnside and `(k, m, r)`-quasi-Honda across all groups.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.06130v1`):
* `\label{Proposition: universal groups}`, `\label{Proposition: universal q-Burnside group}`,
  `\label{Proposition: universal q-Honda group}`: `UniversalBurnsideGroup`,
  `UniversalHondaGroup`, `forall_isParamsQuasiBurnside_iff`, `forall_isParamsQuasiHonda_iff`,
  `UniversalBurnsideGroup.equivTriangleGroup`.
-/

public section

namespace Papers.arxiv_2505_06130

universe u

open scoped commutatorElement

/-! ### Universal Quasi-Burnside and Quasi-Honda Groups -/

/-- The defining relator set `{a ^ k, (a⁻¹ * c) ^ l, c ^ m}` in `FreeGroup (Fin 2)` for the
universal `(k, l, m)`-Burnside group `B_{k,l,m}`. -/
@[expose] def universalBurnsideRelators (k l m : ℕ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ k, ((FreeGroup.of 0)⁻¹ * FreeGroup.of 1) ^ l, FreeGroup.of 1 ^ m}

/-- The universal `(k, l, m)`-Burnside group
`B_{k,l,m} = ⟨a, c | a ^ k = (a⁻¹ * c) ^ l = c ^ m = 1⟩`. -/
abbrev UniversalBurnsideGroup (k l m : ℕ) : Type :=
  PresentedGroup (universalBurnsideRelators k l m)

namespace UniversalBurnsideGroup

variable (k l m : ℕ)

/-- The first distinguished generator `a` of `UniversalBurnsideGroup k l m`, satisfying
`a ^ k = 1`. -/
@[expose] def a : UniversalBurnsideGroup k l m := PresentedGroup.of 0

/-- The second distinguished generator `c` of `UniversalBurnsideGroup k l m`, satisfying
`c ^ m = 1`. -/
@[expose] def c : UniversalBurnsideGroup k l m := PresentedGroup.of 1

@[simp] theorem a_pow : a k l m ^ k = 1 := by
  rw [a, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (by simp [universalBurnsideRelators])
@[simp] theorem inv_a_mul_c_pow : ((a k l m)⁻¹ * c k l m) ^ l = 1 := by
  simp only [a, c, PresentedGroup.of]; rw [← map_inv, ← map_mul, ← map_pow]
  exact PresentedGroup.one_of_mem (by simp [universalBurnsideRelators])
@[simp] theorem c_pow : c k l m ^ m = 1 := by
  rw [c, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (by simp [universalBurnsideRelators])
/-- The order of `a` divides `k`. -/
theorem orderOf_a_dvd : orderOf (a k l m) ∣ k := orderOf_dvd_of_pow_eq_one (a_pow k l m)
/-- The order of `a⁻¹ * c` divides `l`. -/
theorem orderOf_inv_a_mul_c_dvd : orderOf ((a k l m)⁻¹ * c k l m) ∣ l :=
  orderOf_dvd_of_pow_eq_one (inv_a_mul_c_pow k l m)
/-- The order of `c` divides `m`. -/
theorem orderOf_c_dvd : orderOf (c k l m) ∣ m := orderOf_dvd_of_pow_eq_one (c_pow k l m)

@[simp] theorem closure_a_c : Subgroup.closure {a k l m, c k l m} = ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ PresentedGroup.generated_by _ _ (fun j ↦ ?_) g
  fin_cases j
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

/-- A monoid homomorphism out of `UniversalBurnsideGroup k l m` is determined by its values on
`a` and `c`. -/
@[ext] theorem hom_ext {M : Type*} [Monoid M] {f g : UniversalBurnsideGroup k l m →* M}
    (ha : f (a k l m) = g (a k l m)) (hc : f (c k l m) = g (c k l m)) : f = g :=
  MonoidHom.eq_of_eqOn_dense (closure_a_c k l m) <| by rintro _ (rfl | rfl) <;> assumption

variable {k l m}

/-- Universal property of `UniversalBurnsideGroup k l m`: elements `p, q ∈ G` with `p ^ k = 1`,
`(p⁻¹ * q) ^ l = 1`, and `q ^ m = 1` induce a homomorphism sending `a ↦ p` and `c ↦ q`. -/
@[expose] def lift {G : Type*} [Group G] (p q : G) (hp : p ^ k = 1) (hpq : (p⁻¹ * q) ^ l = 1)
    (hq : q ^ m = 1) : UniversalBurnsideGroup k l m →* G :=
  PresentedGroup.toGroup (f := ![p, q]) <| by
    rintro _ (rfl | rfl | rfl) <;> simp [hp, hpq, hq]

@[simp] theorem lift_a {G : Type*} [Group G] (p q : G) (hp : p ^ k = 1)
    (hpq : (p⁻¹ * q) ^ l = 1) (hq : q ^ m = 1) : lift p q hp hpq hq (a k l m) = p :=
  PresentedGroup.toGroup.of _
@[simp] theorem lift_c {G : Type*} [Group G] (p q : G) (hp : p ^ k = 1)
    (hpq : (p⁻¹ * q) ^ l = 1) (hq : q ^ m = 1) : lift p q hp hpq hq (c k l m) = q :=
  PresentedGroup.toGroup.of _

/-- Bijection between group homomorphisms `UniversalBurnsideGroup k l m →* G` and pairs
`(p, q)` satisfying `p ^ k = 1`, `(p⁻¹ * q) ^ l = 1`, and `q ^ m = 1`. -/
@[expose] def homEquiv {G : Type*} [Group G] :
    (UniversalBurnsideGroup k l m →* G) ≃
      {g : G × G // g.1 ^ k = 1 ∧ (g.1⁻¹ * g.2) ^ l = 1 ∧ g.2 ^ m = 1} where
  toFun f := ⟨(f (a k l m), f (c k l m)), by
    simp only [← map_inv, ← map_mul, ← map_pow, a_pow, inv_a_mul_c_pow, c_pow, map_one, and_self]⟩
  invFun g := lift g.1.1 g.1.2 g.2.1 g.2.2.1 g.2.2.2
  left_inv f := by ext <;> simp
  right_inv g := by ext <;> simp

@[simp] theorem homEquiv_apply {G : Type*} [Group G] (f : UniversalBurnsideGroup k l m →* G) :
    (homEquiv f : G × G) = (f (a k l m), f (c k l m)) := rfl
@[simp] theorem homEquiv_symm_apply {G : Type*} [Group G]
    (g : {g : G × G // g.1 ^ k = 1 ∧ (g.1⁻¹ * g.2) ^ l = 1 ∧ g.2 ^ m = 1}) :
    homEquiv.symm g = lift g.1.1 g.1.2 g.2.1 g.2.2.1 g.2.2.2 := rfl

/-- Canonical isomorphism between `UniversalBurnsideGroup k l m` and
`TauCeti.TriangleGroup l k m`, identifying `x ↔ a⁻¹ * c`, `y ↔ a`, and `z ↔ c⁻¹`. -/
@[expose] def equivTriangleGroup : UniversalBurnsideGroup k l m ≃* TauCeti.TriangleGroup l k m :=
  MonoidHom.toMulEquiv
    (lift (TauCeti.TriangleGroup.y l k m) (TauCeti.TriangleGroup.z l k m)⁻¹
      (TauCeti.TriangleGroup.y_pow l k m)
      (by rw [TauCeti.TriangleGroup.z_eq, inv_inv, inv_mul_cancel_left,
        TauCeti.TriangleGroup.x_pow])
      (by rw [inv_pow, TauCeti.TriangleGroup.z_pow, inv_one]))
    (TauCeti.TriangleGroup.lift ((a k l m)⁻¹ * c k l m) (a k l m) (c k l m)⁻¹
      (inv_a_mul_c_pow k l m) (a_pow k l m) (by rw [inv_pow, c_pow, inv_one])
      (by simp [mul_assoc]))
    (by ext <;> simp) (by ext <;> simp [TauCeti.TriangleGroup.z_eq])

@[simp] theorem equivTriangleGroup_a :
    equivTriangleGroup (a k l m) = TauCeti.TriangleGroup.y l k m := by simp [equivTriangleGroup]

@[simp] theorem equivTriangleGroup_c :
    equivTriangleGroup (c k l m) = (TauCeti.TriangleGroup.z l k m)⁻¹ := by
  simp [equivTriangleGroup]

/-- Evaluating `equivTriangleGroup` on `a⁻¹ * c` yields the triangle generator `x`. -/
theorem equivTriangleGroup_inv_a_mul_c :
    equivTriangleGroup ((a k l m)⁻¹ * c k l m) = TauCeti.TriangleGroup.x l k m := by
  rw [map_mul, map_inv, equivTriangleGroup_a, equivTriangleGroup_c, TauCeti.TriangleGroup.z_eq,
    inv_inv, inv_mul_cancel_left]

@[simp] theorem equivTriangleGroup_symm_x :
    (equivTriangleGroup (k := k) (l := l) (m := m)).symm (TauCeti.TriangleGroup.x l k m) =
      (a k l m)⁻¹ * c k l m :=
  equivTriangleGroup.symm_apply_eq.2 equivTriangleGroup_inv_a_mul_c.symm
@[simp] theorem equivTriangleGroup_symm_y :
    (equivTriangleGroup (k := k) (l := l) (m := m)).symm (TauCeti.TriangleGroup.y l k m) =
      a k l m := equivTriangleGroup.symm_apply_eq.2 equivTriangleGroup_a.symm
@[simp] theorem equivTriangleGroup_symm_z :
    (equivTriangleGroup (k := k) (l := l) (m := m)).symm (TauCeti.TriangleGroup.z l k m) =
      (c k l m)⁻¹ := equivTriangleGroup.symm_apply_eq.2 (by simp)

end UniversalBurnsideGroup

/-- The defining relator set `{⁅a, b⁆ * c⁻¹, a ^ k, c ^ m}` in `FreeGroup (Fin 3)` for the
universal `(k, m)`-Honda group `H_{k,m}`. -/
@[expose] def universalHondaRelators (k m : ℕ) : Set (FreeGroup (Fin 3)) :=
  {⁅FreeGroup.of (0 : Fin 3), FreeGroup.of 1⁆ * (FreeGroup.of 2)⁻¹,
    FreeGroup.of 0 ^ k, FreeGroup.of 2 ^ m}

/-- The universal `(k, m)`-Honda group `H_{k,m} = ⟨a, b, c | [a, b] = c, a ^ k = c ^ m = 1⟩`. -/
abbrev UniversalHondaGroup (k m : ℕ) : Type := PresentedGroup (universalHondaRelators k m)

namespace UniversalHondaGroup

variable (k m : ℕ)

/-- The first distinguished generator `a` of `UniversalHondaGroup k m`, satisfying `a ^ k = 1`. -/
@[expose] def a : UniversalHondaGroup k m := PresentedGroup.of 0

/-- The second distinguished generator `b` of `UniversalHondaGroup k m`. -/
@[expose] def b : UniversalHondaGroup k m := PresentedGroup.of 1

/-- The third distinguished generator `c` of `UniversalHondaGroup k m`, equal to `⁅a, b⁆` and
satisfying `c ^ m = 1`. -/
@[expose] def c : UniversalHondaGroup k m := PresentedGroup.of 2

@[simp] theorem commutator_a_b : ⁅a k m, b k m⁆ = c k m := by
  simp only [a, b, c, PresentedGroup.of]
  apply eq_of_mul_inv_eq_one
  rw [← map_inv, ← map_commutatorElement, ← map_mul]
  exact PresentedGroup.one_of_mem (by simp [universalHondaRelators])
@[simp] theorem a_pow : a k m ^ k = 1 := by
  rw [a, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (by simp [universalHondaRelators])
@[simp] theorem c_pow : c k m ^ m = 1 := by
  rw [c, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (by simp [universalHondaRelators])
/-- The order of `a` divides `k`. -/
theorem orderOf_a_dvd : orderOf (a k m) ∣ k := orderOf_dvd_of_pow_eq_one (a_pow k m)
/-- The order of `c` divides `m`. -/
theorem orderOf_c_dvd : orderOf (c k m) ∣ m := orderOf_dvd_of_pow_eq_one (c_pow k m)

@[simp] theorem closure_a_b : Subgroup.closure {a k m, b k m} = ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ PresentedGroup.generated_by _ _ (fun j ↦ ?_) g
  have ha : a k m ∈ Subgroup.closure {a k m, b k m} := Subgroup.subset_closure (Set.mem_insert _ _)
  have hb : b k m ∈ Subgroup.closure {a k m, b k m} :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  fin_cases j
  · exact ha
  · exact hb
  · change c k m ∈ Subgroup.closure {a k m, b k m}
    rw [← commutator_a_b, commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

/-- A monoid homomorphism out of `UniversalHondaGroup k m` is determined by its values on
`a` and `b`. -/
@[ext] theorem hom_ext {M : Type*} [Monoid M] {f g : UniversalHondaGroup k m →* M}
    (ha : f (a k m) = g (a k m)) (hb : f (b k m) = g (b k m)) : f = g :=
  MonoidHom.eq_of_eqOn_dense (closure_a_b k m) <| by rintro _ (rfl | rfl) <;> assumption

variable {k m}

/-- Universal property of `UniversalHondaGroup k m`: elements `p, q, r ∈ G` with `⁅p, q⁆ = r`,
`p ^ k = 1`, and `r ^ m = 1` induce a homomorphism sending `a ↦ p`, `b ↦ q`, `c ↦ r`. -/
@[expose] def lift {G : Type*} [Group G] (p q r : G) (h : ⁅p, q⁆ = r) (hp : p ^ k = 1)
    (hr : r ^ m = 1) : UniversalHondaGroup k m →* G :=
  PresentedGroup.toGroup (f := ![p, q, r]) <| by rintro _ (rfl | rfl | rfl) <;> simp [h, hp, hr]

@[simp] theorem lift_a {G : Type*} [Group G] (p q r : G) (h : ⁅p, q⁆ = r) (hp : p ^ k = 1)
    (hr : r ^ m = 1) : lift p q r h hp hr (a k m) = p := PresentedGroup.toGroup.of _
@[simp] theorem lift_b {G : Type*} [Group G] (p q r : G) (h : ⁅p, q⁆ = r) (hp : p ^ k = 1)
    (hr : r ^ m = 1) : lift p q r h hp hr (b k m) = q := PresentedGroup.toGroup.of _
@[simp] theorem lift_c {G : Type*} [Group G] (p q r : G) (h : ⁅p, q⁆ = r) (hp : p ^ k = 1)
    (hr : r ^ m = 1) : lift p q r h hp hr (c k m) = r := PresentedGroup.toGroup.of _

/-- Bijection between group homomorphisms `UniversalHondaGroup k m →* G` and triples
`(p, q, r)` satisfying `⁅p, q⁆ = r`, `p ^ k = 1`, and `r ^ m = 1`. -/
@[expose] def homEquiv {G : Type*} [Group G] :
    (UniversalHondaGroup k m →* G) ≃
      {g : G × G × G // ⁅g.1, g.2.1⁆ = g.2.2 ∧ g.1 ^ k = 1 ∧ g.2.2 ^ m = 1} where
  toFun f := ⟨(f (a k m), f (b k m), f (c k m)), by
    simp only [← map_commutatorElement, ← map_pow, commutator_a_b, a_pow, c_pow, map_one, and_self]⟩
  invFun g := lift g.1.1 g.1.2.1 g.1.2.2 g.2.1 g.2.2.1 g.2.2.2
  left_inv f := by ext <;> simp
  right_inv g := by ext <;> simp

@[simp] theorem homEquiv_apply {G : Type*} [Group G] (f : UniversalHondaGroup k m →* G) :
    (homEquiv f : G × G × G) = (f (a k m), f (b k m), f (c k m)) := rfl
@[simp] theorem homEquiv_symm_apply {G : Type*} [Group G]
    (g : {g : G × G × G // ⁅g.1, g.2.1⁆ = g.2.2 ∧ g.1 ^ k = 1 ∧ g.2.2 ^ m = 1}) :
    homEquiv.symm g = lift g.1.1 g.1.2.1 g.1.2.2 g.2.1 g.2.2.1 g.2.2.2 := rfl

end UniversalHondaGroup

/-- Every group in universe `u` is `(k, l, m, r)`-quasi-Burnside if and only if there exist
`g, h ∈ UniversalBurnsideGroup k l m` such that
`a ^ r.val * (g * (a⁻¹ * c) ^ r.val * g⁻¹) = h * c ^ r.val * h⁻¹`. -/
theorem forall_isParamsQuasiBurnside_iff {k l m : ℕ}
    {r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ} :
    (∀ (G : Type u) [Group G], IsParamsQuasiBurnside G k l m r) ↔
      ∃ g h : UniversalBurnsideGroup k l m,
        UniversalBurnsideGroup.a k l m ^ (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val *
            (g * ((UniversalBurnsideGroup.a k l m)⁻¹ *
              UniversalBurnsideGroup.c k l m) ^
                (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val * g⁻¹) =
          h * UniversalBurnsideGroup.c k l m ^ (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val * h⁻¹ := by
  constructor
  · intro hG
    have hB : IsParamsQuasiBurnside (UniversalBurnsideGroup k l m) k l m r :=
      (isParamsQuasiBurnside_congr (MulEquiv.ulift (α := UniversalBurnsideGroup k l m))).mp
        (hG (ULift.{u} (UniversalBurnsideGroup k l m)))
    obtain ⟨x', y', z', hmul, hcx, hcy, hcz⟩ := hB (UniversalBurnsideGroup.a k l m)
      ((UniversalBurnsideGroup.a k l m)⁻¹ * UniversalBurnsideGroup.c k l m)
      (UniversalBurnsideGroup.c k l m) (by simp) (UniversalBurnsideGroup.a_pow k l m)
      (UniversalBurnsideGroup.inv_a_mul_c_pow k l m) (UniversalBurnsideGroup.c_pow k l m)
    obtain ⟨f, hf⟩ := isConj_iff.mp hcx.symm
    obtain ⟨g, hg⟩ := isConj_iff.mp hcy.symm
    obtain ⟨h, hh⟩ := isConj_iff.mp hcz.symm
    refine ⟨f⁻¹ * g, f⁻¹ * h, ?_⟩
    have hconj := congrArg (fun u ↦ f⁻¹ * u * f) hmul
    rw [← hf, ← hg, ← hh] at hconj; simpa [mul_assoc] using hconj
  · rintro ⟨g, h, hEq⟩ G _ x y z hxyz hxk hyl hzm
    let f : UniversalBurnsideGroup k l m →* G :=
      UniversalBurnsideGroup.lift x z hxk (by rw [← hxyz, inv_mul_cancel_left, hyl]) hzm
    have hfa : f (UniversalBurnsideGroup.a k l m) = x := UniversalBurnsideGroup.lift_a ..
    have hfc : f (UniversalBurnsideGroup.c k l m) = z := UniversalBurnsideGroup.lift_c ..
    have hf := congrArg f hEq
    simp only [map_mul, map_inv, map_pow, hfa, hfc] at hf
    rw [show x⁻¹ * z = y by rw [← hxyz, inv_mul_cancel_left]] at hf
    exact ⟨x ^ (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val,
      f g * y ^ (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val * (f g)⁻¹,
      f h * z ^ (r : ZMod (Nat.lcm (Nat.lcm k l) m)).val * (f h)⁻¹, hf,
      IsConj.refl _, isConj_iff.mpr ⟨(f g)⁻¹, by simp [mul_assoc]⟩,
      isConj_iff.mpr ⟨(f h)⁻¹, by simp [mul_assoc]⟩⟩

/-- Every group in universe `u` is `(k, m, r)`-quasi-Honda if and only if there exist
`d, e ∈ UniversalHondaGroup k m` such that
`⁅a ^ r.val, d⁆ = e * c ^ r.val * e⁻¹`. -/
theorem forall_isParamsQuasiHonda_iff {k m : ℕ} {r : (ZMod (Nat.lcm k m))ˣ} :
    (∀ (G : Type u) [Group G], IsParamsQuasiHonda G k m r) ↔
      ∃ d e : UniversalHondaGroup k m,
        ⁅UniversalHondaGroup.a k m ^ (r : ZMod (Nat.lcm k m)).val, d⁆ =
          e * UniversalHondaGroup.c k m ^ (r : ZMod (Nat.lcm k m)).val * e⁻¹ := by
  constructor
  · intro hG
    have hH : IsParamsQuasiHonda (UniversalHondaGroup k m) k m r :=
      (isParamsQuasiHonda_congr (MulEquiv.ulift (α := UniversalHondaGroup k m))).mp
        (hG (ULift.{u} (UniversalHondaGroup k m)))
    obtain ⟨w, hw⟩ := hH (UniversalHondaGroup.a k m) (UniversalHondaGroup.b k m)
      (UniversalHondaGroup.c k m) (UniversalHondaGroup.commutator_a_b k m)
      (UniversalHondaGroup.a_pow k m) (UniversalHondaGroup.c_pow k m)
    obtain ⟨e, he⟩ := isConj_iff.mp hw.symm
    exact ⟨w, e, he.symm⟩
  · rintro ⟨d, e, hEq⟩ G _ x u z hxz hxk hzm
    let f : UniversalHondaGroup k m →* G := UniversalHondaGroup.lift x u z hxz hxk hzm
    have hfa : f (UniversalHondaGroup.a k m) = x := UniversalHondaGroup.lift_a ..
    have hfc : f (UniversalHondaGroup.c k m) = z := UniversalHondaGroup.lift_c ..
    have hf := congrArg f hEq
    simp only [map_commutatorElement, map_mul, map_inv, map_pow, hfa, hfc] at hf
    exact ⟨f d, by rw [hf]; exact isConj_iff.mpr ⟨(f e)⁻¹, by simp [mul_assoc]⟩⟩

end Papers.arxiv_2505_06130
