module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Bonzio, Gavin St. John, "On the
   structure and theory of McCarthy algebras", arXiv:2503.10816,
   https://arxiv.org/abs/2503.10816v3, DOI: https://doi.org/10.1007/s00233-026-10641-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10816.TwoElement

/-!
# Three-Element Unital Bands and the Ten Three-Element i-Ubands

This module formalizes §3.1 (and Figure 1 of §1) of `arXiv:2503.10816` (*On the structure and
theory of McCarthy algebras*): the three 3-element unital bands (`C3Monoid`, `L3Monoid`, `R3Monoid`)
and their classification up to multiplicative isomorphism, together with the ten 3-element i-ubands
(`C3`, `L3`, `R3`, `C3s`, `L3s`, `R3s`, `WK`, `SK`, `M3`, `M3Op`), the varieties `mcCloseds`,
`mcOpCloseds`, `ibslCloseds`, `kaCloseds`, and the classification up to `iUbandLang`-isomorphism.

## Main declarations

- `C3Monoid`, `L3Monoid`, `R3Monoid`, `ThreeElemBandTag`, `ThreeElemBand`,
  `threeElemBand_not_mulEquiv_of_ne`, `existsUnique_threeElemBand_mulEquiv_of_card_eq_three`.
- `M3`, `M3Op`, `M3Op.equivMulOpposite`, `mcCloseds`, `mcOpCloseds`, `baCloseds_lt_mcCloseds`,
  `baCloseds_lt_mcOpCloseds`.
- `C3`, `L3`, `R3`, `C3s`, `L3s`, `R3s`, `WK`, `SK`, `ibslCloseds`, `kaCloseds`,
  `one_eq_zero_of_forall_mul_eq_add`.
- `ThreeElemTag`, `ThreeElemIUband`, `threeElemIUband_not_equiv_of_ne`,
  `existsUnique_threeElemTag_equiv_of_card_eq_three`.

## Source correspondence

- Specification file: `McCarthy_algebras.tex`
- `\label{fig:M3}` (ll. 217–256): `M3`, `M3.embedTwo`, `mcCloseds`, `baCloseds_lt_mcCloseds`.
- `\label{f:3elemIdM}` (ll. 422–455): `C3Monoid`, `L3Monoid`, `R3Monoid`, `ThreeElemBandTag`,
  `ThreeElemBand`, `threeElemBand_not_mulEquiv_of_ne`,
  `existsUnique_threeElemBand_mulEquiv_of_card_eq_three`.
- `\label{rem:+=*}`, `\label{f:ten-3elem}` (ll. 501–543): `L3s.mul_eq_add`,
  `R3s.mul_eq_add`, `C3s.not_forall_mul_eq_add`, `one_eq_zero_of_forall_mul_eq_add`, `C3`, `L3`,
  `R3`, `C3s`, `L3s`, `R3s`, `WK`, `SK`, `M3Op`, `ThreeElemTag`, `ThreeElemIUband`,
  `threeElemIUband_not_equiv_of_ne`, `existsUnique_threeElemTag_equiv_of_card_eq_three`.

## Source notes

- Figure 2 (`\label{f:3elemIdM}`, l. 454) writes "four idempotent monoids of cardinality 3"
  whereas the text gives the three isomorphism classes `C3Monoid`, `L3Monoid`, `R3Monoid`.
-/

@[expose] public section

namespace Papers.arxiv_2503_10816

universe u v w

open FirstOrder FirstOrder.Language
open CategoryTheory (Bundled)

/-! ### Section 3: Three-Element Unital Bands and the Ten Three-Element i-Ubands -/

/-- Commutative 3-element unital band `({e, a, b}, *_c, e)` (3-chain semilattice `e > a > b`). -/
inductive C3Monoid : Type | e | a | b deriving DecidableEq
namespace C3Monoid
instance instFintype : Fintype C3Monoid := ⟨{.e, .a, .b}, fun x ↦ by cases x <;> simp⟩
instance instNontrivial : Nontrivial C3Monoid := ⟨.e, .a, by decide⟩
instance instCommMonoid : CommMonoid C3Monoid :=
  { one := .e, mul := fun | .e, y => y | x, .e => x | .a, .a => .a | _, _ => .b,
    mul_assoc := fun x y z ↦ by cases x <;> cases y <;> cases z <;> rfl,
    one_mul := fun x ↦ by cases x <;> rfl, mul_one := fun x ↦ by cases x <;> rfl,
    mul_comm := fun x y ↦ by cases x <;> cases y <;> rfl }
instance instIsBand : IsBand C3Monoid := ⟨fun x ↦ by cases x <;> rfl⟩
instance instIsLeftRegularSemigroup : IsLeftRegularSemigroup C3Monoid :=
  ⟨fun x y ↦ by cases x <;> cases y <;> rfl⟩
instance instIsRightRegularSemigroup : IsRightRegularSemigroup C3Monoid :=
  ⟨fun x y ↦ by cases x <;> cases y <;> rfl⟩
theorem e_eq_one : C3Monoid.e = 1 := rfl
theorem natCard_eq : Nat.card C3Monoid = 3 := by rw [Nat.card_eq_fintype_card]; rfl
end C3Monoid

/-- Left-regular non-commutative three-element unital band `({e, a, b}, *_ℓ, e)`. -/
inductive L3Monoid : Type | e | a | b deriving DecidableEq
namespace L3Monoid
instance instFintype : Fintype L3Monoid := ⟨{.e, .a, .b}, fun x ↦ by cases x <;> simp⟩
instance instNontrivial : Nontrivial L3Monoid := ⟨.e, .a, by decide⟩
instance instMonoid : Monoid L3Monoid :=
  { one := .e, mul := fun | .e, y => y | .a, _ => .a | .b, _ => .b,
    mul_assoc := fun x y z ↦ by cases x <;> cases y <;> cases z <;> rfl,
    one_mul := fun x ↦ by cases x <;> rfl, mul_one := fun x ↦ by cases x <;> rfl }
instance instIsLeftRegularSemigroup : IsLeftRegularSemigroup L3Monoid :=
  ⟨fun x y ↦ by cases x <;> cases y <;> rfl⟩
theorem e_eq_one : L3Monoid.e = 1 := rfl
theorem natCard_eq : Nat.card L3Monoid = 3 := by rw [Nat.card_eq_fintype_card]; rfl
theorem not_isRightRegularSemigroup : ¬ IsRightRegularSemigroup L3Monoid :=
  fun h ↦ absurd (@IsRightRegularSemigroup.mul_mul_self_right L3Monoid _ h .a .b) (by decide)
end L3Monoid

/-- Right-regular non-commutative three-element unital band `({e, a, b}, *_r, e)`. -/
inductive R3Monoid : Type | e | a | b deriving DecidableEq
namespace R3Monoid
instance instFintype : Fintype R3Monoid := ⟨{.e, .a, .b}, fun x ↦ by cases x <;> simp⟩
instance instNontrivial : Nontrivial R3Monoid := ⟨.e, .a, by decide⟩
instance instMonoid : Monoid R3Monoid :=
  { one := .e, mul := fun | x, .e => x | _, .a => .a | _, .b => .b,
    mul_assoc := fun x y z ↦ by cases x <;> cases y <;> cases z <;> rfl,
    one_mul := fun x ↦ by cases x <;> rfl, mul_one := fun x ↦ by cases x <;> rfl }
instance instIsRightRegularSemigroup : IsRightRegularSemigroup R3Monoid :=
  ⟨fun x y ↦ by cases x <;> cases y <;> rfl⟩
theorem e_eq_one : R3Monoid.e = 1 := rfl
theorem natCard_eq : Nat.card R3Monoid = 3 := by rw [Nat.card_eq_fintype_card]; rfl
theorem not_isLeftRegularSemigroup : ¬ IsLeftRegularSemigroup R3Monoid :=
  fun h ↦ absurd (@IsLeftRegularSemigroup.mul_mul_self R3Monoid _ h .a .b) (by decide)
end R3Monoid

/-- Tag enumerating the three isomorphism classes of 3-element unital bands. -/
inductive ThreeElemBandTag : Type | c3 | l3 | r3 deriving DecidableEq
/-- Canonical representative monoid for each `ThreeElemBandTag`. -/
@[reducible] def ThreeElemBand : ThreeElemBandTag → Type
  | .c3 => C3Monoid | .l3 => L3Monoid | .r3 => R3Monoid
@[instance_reducible] instance instMonoidThreeElemBand (t : ThreeElemBandTag) :
    Monoid (ThreeElemBand t) := match t with | .c3 | .l3 | .r3 => inferInstance
instance instIsBandThreeElemBand (t : ThreeElemBandTag) : IsBand (ThreeElemBand t) :=
  match t with | .c3 | .l3 | .r3 => inferInstance
@[instance_reducible] instance instFintypeThreeElemBand (t : ThreeElemBandTag) :
    Fintype (ThreeElemBand t) := match t with | .c3 | .l3 | .r3 => inferInstance
@[instance_reducible] instance instDecidableEqThreeElemBand (t : ThreeElemBandTag) :
    DecidableEq (ThreeElemBand t) := match t with | .c3 | .l3 | .r3 => inferInstance

private lemma isLeftRegularSemigroup_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) [IsLeftRegularSemigroup S] : IsLeftRegularSemigroup T :=
  ⟨fun x y ↦ e.symm.injective <| by simp only [map_mul, IsLeftRegularSemigroup.mul_mul_self]⟩
private lemma isRightRegularSemigroup_of_mulEquiv {S T : Type*} [Semigroup S] [Semigroup T]
    (e : S ≃* T) [IsRightRegularSemigroup S] : IsRightRegularSemigroup T :=
  ⟨fun x y ↦ e.symm.injective <| by
    simp only [map_mul, IsRightRegularSemigroup.mul_mul_self_right]⟩

theorem not_nonempty_c3Monoid_mulEquiv_l3Monoid : ¬ Nonempty (C3Monoid ≃* L3Monoid) :=
  fun ⟨e⟩ ↦ L3Monoid.not_isRightRegularSemigroup (isRightRegularSemigroup_of_mulEquiv e)
theorem not_nonempty_c3Monoid_mulEquiv_r3Monoid : ¬ Nonempty (C3Monoid ≃* R3Monoid) :=
  fun ⟨e⟩ ↦ R3Monoid.not_isLeftRegularSemigroup (isLeftRegularSemigroup_of_mulEquiv e)
theorem not_nonempty_l3Monoid_mulEquiv_r3Monoid : ¬ Nonempty (L3Monoid ≃* R3Monoid) :=
  fun ⟨e⟩ ↦ R3Monoid.not_isLeftRegularSemigroup (isLeftRegularSemigroup_of_mulEquiv e)

/-- Distinct `ThreeElemBandTag`s yield non-isomorphic unital bands. -/
theorem threeElemBand_not_mulEquiv_of_ne {t₁ t₂ : ThreeElemBandTag} (h : t₁ ≠ t₂) :
    ¬ Nonempty (ThreeElemBand t₁ ≃* ThreeElemBand t₂) := by
  rintro ⟨e⟩
  cases t₁ <;> cases t₂ <;> first
    | exact h rfl
    | exact not_nonempty_c3Monoid_mulEquiv_l3Monoid ⟨e⟩
    | exact not_nonempty_c3Monoid_mulEquiv_l3Monoid ⟨e.symm⟩
    | exact not_nonempty_c3Monoid_mulEquiv_r3Monoid ⟨e⟩
    | exact not_nonempty_c3Monoid_mulEquiv_r3Monoid ⟨e.symm⟩
    | exact not_nonempty_l3Monoid_mulEquiv_r3Monoid ⟨e⟩
    | exact not_nonempty_l3Monoid_mulEquiv_r3Monoid ⟨e.symm⟩

private lemma fin3_band_mul_cases {M : Type*} [Monoid M] [IsBand M] (σ : Fin 3 ≃ M)
    (h0 : σ 0 = 1) :
    (σ 1 * σ 2 = σ 2 ∧ σ 2 * σ 1 = σ 2) ∨ (σ 1 * σ 2 = σ 1 ∧ σ 2 * σ 1 = σ 1) ∨
      (σ 1 * σ 2 = σ 1 ∧ σ 2 * σ 1 = σ 2) ∨ (σ 1 * σ 2 = σ 2 ∧ σ 2 * σ 1 = σ 1) := by
  have h1ne : σ 1 ≠ 1 := fun h ↦ by have := σ.injective (h.trans h0.symm); omega
  have hexh : ∀ x : M, x ≠ 1 → x = σ 1 ∨ x = σ 2 := fun x hx ↦ by
    have hxs := σ.apply_symm_apply x
    have hfin : σ.symm x = 0 ∨ σ.symm x = 1 ∨ σ.symm x = 2 := by omega
    rcases hfin with h | h | h
    · exact absurd (hxs.symm.trans (by rw [h, h0])) hx
    · left; rw [← hxs, h]
    · right; rw [← hxs, h]
  rcases hexh (σ 1 * σ 2) (fun h ↦ h1ne (eq_one_and_eq_one_of_mul_eq_one h).1) with h12 | h12 <;>
    rcases hexh (σ 2 * σ 1) (fun h ↦ h1ne (eq_one_and_eq_one_of_mul_eq_one h).2) with h21 | h21
  · exact Or.inr (Or.inl ⟨h12, h21⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h12, h21⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h12, h21⟩))
  · exact Or.inl ⟨h12, h21⟩

/-- Every three-element unital band `M` is multiplicatively isomorphic (`≃*`) to a unique
`ThreeElemBand t`. -/
theorem existsUnique_threeElemBand_mulEquiv_of_card_eq_three {M : Type*} [Monoid M] [IsBand M]
    (hcard : Nat.card M = 3) :
    ∃! t : ThreeElemBandTag, Nonempty (M ≃* ThreeElemBand t) := by
  have hfin : Finite M := Nat.finite_of_card_ne_zero (by omega)
  let e : M ≃ Fin 3 := Finite.equivFinOfCardEq hcard
  let σ : Fin 3 ≃ M := (Equiv.swap 0 (e 1)).trans e.symm
  have h0 : σ 0 = 1 := by simp [σ]
  have mkBand (t : ThreeElemBandTag) (τ : ThreeElemBand t ≃ Fin 3)
      (hm : ∀ x y : ThreeElemBand t, σ (τ (x * y)) = σ (τ x) * σ (τ y)) :
      Nonempty (M ≃* ThreeElemBand t) := ⟨MulEquiv.symm ⟨τ.trans σ, hm⟩⟩
  have hex : ∃ t : ThreeElemBandTag, Nonempty (M ≃* ThreeElemBand t) := by
    rcases fin3_band_mul_cases σ h0 with ⟨h12, h21⟩ | ⟨h12, h21⟩ | ⟨h12, h21⟩ | ⟨h12, h21⟩ <;>
      [exact ⟨.c3, mkBand .c3 ⟨fun | .e => 0 | .a => 1 | .b => 2, ![.e, .a, .b],
        fun x ↦ by cases x <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩ fun x y ↦ by
        cases x <;> cases y <;> simp [Equiv.coe_fn_mk, h0, one_mul, mul_one,
          IsBand.mul_self, h12, h21]⟩;
      exact ⟨.c3, mkBand .c3 ⟨fun | .e => 0 | .a => 2 | .b => 1, ![.e, .b, .a],
        fun x ↦ by cases x <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩ fun x y ↦ by
        cases x <;> cases y <;> simp [Equiv.coe_fn_mk, h0, one_mul, mul_one,
          IsBand.mul_self, h12, h21]⟩;
      exact ⟨.l3, mkBand .l3 ⟨fun | .e => 0 | .a => 1 | .b => 2, ![.e, .a, .b],
        fun x ↦ by cases x <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩ fun x y ↦ by
        cases x <;> cases y <;> simp [Equiv.coe_fn_mk, h0, one_mul, mul_one,
          IsBand.mul_self, h12, h21]⟩;
      exact ⟨.r3, mkBand .r3 ⟨fun | .e => 0 | .a => 1 | .b => 2, ![.e, .a, .b],
        fun x ↦ by cases x <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩ fun x y ↦ by
        cases x <;> cases y <;> simp [Equiv.coe_fn_mk, h0, one_mul, mul_one,
          IsBand.mul_self, h12, h21]⟩]
  obtain ⟨t, ht⟩ := hex
  exact ⟨t, ht, fun t' ⟨e'⟩ ↦ by_contra fun hne ↦
    threeElemBand_not_mulEquiv_of_ne hne ⟨e'.symm.trans (Classical.choice ht)⟩⟩

/-- Finite-type specialization of `existsUnique_threeElemBand_mulEquiv_of_card_eq_three`. -/
theorem existsUnique_threeElemBand_mulEquiv_of_fintype_card_eq_three {M : Type*} [Monoid M]
    [IsBand M] [Fintype M] (hcard : Fintype.card M = 3) :
    ∃! t : ThreeElemBandTag, Nonempty (M ≃* ThreeElemBand t) :=
  existsUnique_threeElemBand_mulEquiv_of_card_eq_three (by rw [Nat.card_eq_fintype_card, hcard])

/-! #### The 3-Element McCarthy Algebra `M3` and its Mirror `M3Op` -/

/-- Carrier of the three-element McCarthy algebra `M₃ = ({0, 1, eps}, +, *, ᶜ, 0, 1)`. -/
inductive M3 : Type | zero | one | eps deriving DecidableEq
namespace M3
instance instFintype : Fintype M3 := ⟨{.zero, .one, .eps}, fun x ↦ by cases x <;> simp⟩
instance instNontrivial : Nontrivial M3 := ⟨.zero, .one, by decide⟩
instance instMonoid : Monoid M3 :=
  { one := .one, mul := fun | .one, y => y | .zero, _ => .zero | .eps, _ => .eps,
    mul_assoc := fun x y z ↦ by cases x <;> cases y <;> cases z <;> rfl,
    one_mul := fun x ↦ by cases x <;> rfl, mul_one := fun x ↦ by cases x <;> rfl }
instance instCompl : Compl M3 where compl | .zero => .one | .one => .zero | .eps => .eps
instance instIUband : IUband M3 :=
  { zero := .zero, add := fun | .zero, y => y | .one, _ => .one | .eps, _ => .eps,
    compl_compl := fun x ↦ by cases x <;> rfl, zero_eq_compl_one := rfl,
    add_eq_compl_mul_compl := fun x y ↦ by cases x <;> cases y <;> rfl,
    mul_idem := fun x ↦ by cases x <;> rfl }
instance instIsLeftRegularSemigroup : IsLeftRegularSemigroup M3 :=
  ⟨fun x y ↦ by cases x <;> cases y <;> rfl⟩
theorem zero_eq : M3.zero = (0 : M3) := rfl
theorem one_eq : M3.one = (1 : M3) := rfl
@[simp] theorem compl_eps : M3.epsᶜ = M3.eps := rfl
@[simp] theorem zero_mul (x : M3) : (0 : M3) * x = 0 := rfl
@[simp] theorem eps_mul (x : M3) : M3.eps * x = M3.eps := rfl
@[simp] theorem one_add (x : M3) : (1 : M3) + x = 1 := rfl
@[simp] theorem eps_add (x : M3) : M3.eps + x = M3.eps := rfl
@[simp] theorem topAt_eps : topAt M3.eps = M3.eps := rfl
@[simp] theorem one_ne_zero : (1 : M3) ≠ 0 := by decide
@[simp] theorem eps_ne_one : M3.eps ≠ 1 := by decide
theorem natCard_eq : Nat.card M3 = 3 := by rw [Nat.card_eq_fintype_card]; rfl
theorem not_isRightRegularSemigroup : ¬ IsRightRegularSemigroup M3 :=
  fun h ↦ absurd (@IsRightRegularSemigroup.mul_mul_self_right M3 _ h 0 .eps) (by decide)
theorem not_forall_mul_comm : ¬ ∀ x y : M3, x * y = y * x := fun h ↦ absurd (h 0 .eps) (by decide)
/-- Canonical Boolean subalgebra embedding `Two ↪[iUbandLang] M3` mapping `0 ↦ 0` and `1 ↦ 1`. -/
def embedTwo : Two ↪[iUbandLang] M3 := Two.embedOfOneNeZero one_ne_zero
theorem embedTwo_def : embedTwo = Two.embedOfOneNeZero M3.one_ne_zero := rfl
@[simp] theorem embedTwo_zero : embedTwo 0 = 0 := rfl
@[simp] theorem embedTwo_one : embedTwo 1 = 1 := rfl
end M3

/-- Carrier of the mirror three-element McCarthy algebra `M₃^{\mathrm{op}} = ({0, 1, eps}, +, *, ᶜ,
0, 1)` with opposite multiplication `x * y := y *_m x`. -/
inductive M3Op : Type | zero | one | eps deriving DecidableEq
namespace M3Op
instance instFintype : Fintype M3Op := ⟨{.zero, .one, .eps}, fun x ↦ by cases x <;> simp⟩
instance instNontrivial : Nontrivial M3Op := ⟨.zero, .one, by decide⟩
instance instMonoid : Monoid M3Op :=
  { one := .one, mul := fun | x, .one => x | _, .zero => .zero | _, .eps => .eps,
    mul_assoc := fun x y z ↦ by cases x <;> cases y <;> cases z <;> rfl,
    one_mul := fun x ↦ by cases x <;> rfl, mul_one := fun x ↦ by cases x <;> rfl }
instance instCompl : Compl M3Op where compl | .zero => .one | .one => .zero | .eps => .eps
instance instIUband : IUband M3Op :=
  { zero := .zero, add := fun | x, .zero => x | _, .one => .one | _, .eps => .eps,
    compl_compl := fun x ↦ by cases x <;> rfl, zero_eq_compl_one := rfl,
    add_eq_compl_mul_compl := fun x y ↦ by cases x <;> cases y <;> rfl,
    mul_idem := fun x ↦ by cases x <;> rfl }
instance instIsRightRegularSemigroup : IsRightRegularSemigroup M3Op :=
  ⟨fun x y ↦ by cases x <;> cases y <;> rfl⟩
theorem zero_eq : M3Op.zero = (0 : M3Op) := rfl
theorem one_eq : M3Op.one = (1 : M3Op) := rfl
@[simp] theorem compl_eps : M3Op.epsᶜ = M3Op.eps := rfl
@[simp] theorem mul_zero (x : M3Op) : x * 0 = 0 := by cases x <;> rfl
@[simp] theorem mul_eps (x : M3Op) : x * M3Op.eps = M3Op.eps := by cases x <;> rfl
@[simp] theorem add_one (x : M3Op) : x + 1 = 1 := by cases x <;> rfl
@[simp] theorem add_eps (x : M3Op) : x + M3Op.eps = M3Op.eps := by cases x <;> rfl
@[simp] theorem topAt_eps : topAt M3Op.eps = M3Op.eps := rfl
@[simp] theorem one_ne_zero : (1 : M3Op) ≠ 0 := by decide
@[simp] theorem eps_ne_one : M3Op.eps ≠ 1 := by decide
theorem natCard_eq : Nat.card M3Op = 3 := by rw [Nat.card_eq_fintype_card]; rfl
theorem not_isLeftRegularSemigroup : ¬ IsLeftRegularSemigroup M3Op :=
  fun h ↦ absurd (@IsLeftRegularSemigroup.mul_mul_self M3Op _ h 0 .eps) (by decide)
/-- Canonical `iUbandLang`-isomorphism between `M3ᵐᵒᵖ` and `M3Op`. -/
def equivMulOpposite : M3ᵐᵒᵖ ≃[iUbandLang] M3Op :=
  IMonoid.mkEquiv
    { toFun := fun x ↦ match x.unop with | .zero => .zero | .one => .one | .eps => .eps
      invFun := fun
        | .zero => MulOpposite.op .zero
        | .one => MulOpposite.op .one
        | .eps => MulOpposite.op .eps
      left_inv := fun x ↦ by cases hx : x.unop <;> simp [← MulOpposite.unop_inj, hx]
      right_inv := fun x ↦ by cases x <;> rfl }
    (fun x y ↦ by cases hx : x.unop <;> cases hy : y.unop <;>
      simp [Equiv.coe_fn_mk, hx, hy, M3.zero_eq, M3.one_eq, zero_eq, one_eq])
    rfl (fun x ↦ by cases hx : x.unop <;>
      simp [Equiv.coe_fn_mk, MulOpposite.unop_compl, hx, M3.zero_eq, M3.one_eq, zero_eq, one_eq])
/-- Canonical Boolean subalgebra embedding `Two ↪[iUbandLang] M3Op` mapping `0 ↦ 0` and `1 ↦ 1`. -/
def embedTwo : Two ↪[iUbandLang] M3Op := Two.embedOfOneNeZero one_ne_zero
theorem embedTwo_def : embedTwo = Two.embedOfOneNeZero M3Op.one_ne_zero := rfl
@[simp] theorem embedTwo_zero : embedTwo 0 = 0 := rfl
@[simp] theorem embedTwo_one : embedTwo 1 = 1 := rfl
end M3Op

/-- The variety `MC := V(M3)` of McCarthy algebras inside
`(iUbandLang.hspClosureOperator.{0, 0, w}).Closeds`. -/
def mcCloseds : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds := iUbandVarGen M3
theorem mcCloseds_def : mcCloseds.{w} = iUbandVarGen.{0, w} M3 := rfl
/-- The mirror McCarthy variety `MC^{\mathrm{op}} := V(M3Op)` inside
`(iUbandLang.hspClosureOperator.{0, 0, w}).Closeds`. -/
def mcOpCloseds : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds := iUbandVarGen M3Op
theorem mcOpCloseds_def : mcOpCloseds.{w} = iUbandVarGen.{0, w} M3Op := rfl

/-- `BA` (`baCloseds`) is a proper subvariety of `MC` (`mcCloseds`). -/
theorem baCloseds_lt_mcCloseds : baCloseds.{w} < mcCloseds.{w} :=
  lt_of_le_of_ne (iUbandVarGen_mono_of_embedding M3.embedTwo) fun hEq ↦
    not_iUbandVarGen_le_of_not_satisfies (A := M3) (B := Two) (n := 1) (topAtTerm (.var 0)) oneTerm
      (satisfiesEquation_iff.mpr fun v ↦ by
        cases h : v 0 <;> simp [topAt_def, h, Two.zero_eq, Two.one_eq])
      (fun h ↦ M3.eps_ne_one (by simpa using satisfiesEquation_iff.mp h ![M3.eps])) hEq.symm.le

/-- `BA` (`baCloseds`) is a proper subvariety of `MC^{\mathrm{op}}` (`mcOpCloseds`). -/
theorem baCloseds_lt_mcOpCloseds : baCloseds.{w} < mcOpCloseds.{w} :=
  lt_of_le_of_ne (iUbandVarGen_mono_of_embedding M3Op.embedTwo) fun hEq ↦
    not_iUbandVarGen_le_of_not_satisfies (A := M3Op) (B := Two) (n := 1)
      (topAtTerm (.var 0)) oneTerm
      (satisfiesEquation_iff.mpr fun v ↦ by
        cases h : v 0 <;> simp [topAt_def, h, Two.zero_eq, Two.one_eq])
      (fun h ↦ M3Op.eps_ne_one (by simpa using satisfiesEquation_iff.mp h ![M3Op.eps])) hEq.symm.le

/-! #### The Remaining Eight Three-Element i-Ubands -/

/-- Three-element bounded semilattice i-uband `C₃` (`*_c`, `xᶜ = x`). -/
inductive C3 : Type | e | a | b deriving DecidableEq
namespace C3
instance instFintype : Fintype C3 := ⟨{.e, .a, .b}, fun x ↦ by cases x <;> simp⟩
instance instNontrivial : Nontrivial C3 := ⟨.e, .a, by decide⟩
instance instCommMonoid : CommMonoid C3 :=
  { one := .e, mul := fun | .e, y => y | x, .e => x | .a, .a => .a | _, _ => .b,
    mul_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl, one_mul := by rintro ⟨⟩ <;> rfl,
    mul_one := by rintro ⟨⟩ <;> rfl, mul_comm := by rintro ⟨⟩ ⟨⟩ <;> rfl }
instance instCompl : Compl C3 := ⟨id⟩
instance instIUband : IUband C3 := IUband.ofMulCompl C3 (fun _ ↦ rfl) (by rintro ⟨⟩ <;> rfl)
instance instIsLeftRegularSemigroup : IsLeftRegularSemigroup C3 := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
instance instIsRightRegularSemigroup : IsRightRegularSemigroup C3 := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
@[simp] theorem zero_eq_one : (0 : C3) = 1 := rfl
@[simp] theorem compl_self (x : C3) : xᶜ = x := rfl
end C3

/-- Three-element left-regular i-uband `L₃` (`*_ℓ`, `xᶜ = x`). -/
inductive L3 : Type | e | a | b deriving DecidableEq
namespace L3
instance instFintype : Fintype L3 := ⟨{.e, .a, .b}, fun x ↦ by cases x <;> simp⟩
instance instNontrivial : Nontrivial L3 := ⟨.e, .a, by decide⟩
instance instMonoid : Monoid L3 :=
  { one := .e, mul := fun | .e, y => y | .a, _ => .a | .b, _ => .b,
    mul_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl,
    one_mul := by rintro ⟨⟩ <;> rfl, mul_one := by rintro ⟨⟩ <;> rfl }
instance instCompl : Compl L3 := ⟨id⟩
instance instIUband : IUband L3 := IUband.ofMulCompl L3 (fun _ ↦ rfl) (by rintro ⟨⟩ <;> rfl)
instance instIsLeftRegularSemigroup : IsLeftRegularSemigroup L3 := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
@[simp] theorem zero_eq_one : (0 : L3) = 1 := rfl
@[simp] theorem compl_self (x : L3) : xᶜ = x := rfl
end L3

/-- Three-element right-regular i-uband `R₃` (`*_r`, `xᶜ = x`). -/
inductive R3 : Type | e | a | b deriving DecidableEq
namespace R3
instance instFintype : Fintype R3 := ⟨{.e, .a, .b}, fun x ↦ by cases x <;> simp⟩
instance instNontrivial : Nontrivial R3 := ⟨.e, .a, by decide⟩
instance instMonoid : Monoid R3 :=
  { one := .e, mul := fun | x, .e => x | _, .a => .a | _, .b => .b,
    mul_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl,
    one_mul := by rintro ⟨⟩ <;> rfl, mul_one := by rintro ⟨⟩ <;> rfl }
instance instCompl : Compl R3 := ⟨id⟩
instance instIUband : IUband R3 := IUband.ofMulCompl R3 (fun _ ↦ rfl) (by rintro ⟨⟩ <;> rfl)
instance instIsRightRegularSemigroup : IsRightRegularSemigroup R3 := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
@[simp] theorem zero_eq_one : (0 : R3) = 1 := rfl
@[simp] theorem compl_self (x : R3) : xᶜ = x := rfl
end R3

/-- Three-element odd Sugihara i-uband `C₃^{\mathsf{s}}` (`*_c`, `e ↦ e, a ↔ b`). -/
inductive C3s : Type | e | a | b deriving DecidableEq
namespace C3s
instance instFintype : Fintype C3s := ⟨{.e, .a, .b}, fun x ↦ by cases x <;> simp⟩
instance instNontrivial : Nontrivial C3s := ⟨.e, .a, by decide⟩
instance instCommMonoid : CommMonoid C3s :=
  { one := .e, mul := fun | .e, y => y | x, .e => x | .a, .a => .a | _, _ => .b,
    mul_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl, one_mul := by rintro ⟨⟩ <;> rfl,
    mul_one := by rintro ⟨⟩ <;> rfl, mul_comm := by rintro ⟨⟩ ⟨⟩ <;> rfl }
instance instCompl : Compl C3s where compl | .e => .e | .a => .b | .b => .a
instance instIUband : IUband C3s :=
  IUband.ofMulCompl C3s (by rintro ⟨⟩ <;> rfl) (by rintro ⟨⟩ <;> rfl)
instance instIsLeftRegularSemigroup : IsLeftRegularSemigroup C3s := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
instance instIsRightRegularSemigroup : IsRightRegularSemigroup C3s := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
@[simp] theorem zero_eq_one : (0 : C3s) = 1 := rfl
@[simp] theorem compl_a : C3s.aᶜ = .b := rfl
@[simp] theorem compl_b : C3s.bᶜ = .a := rfl
end C3s

/-- Three-element left-regular i-uband `L₃^{\mathsf{s}}` (`*_ℓ`, `e ↦ e, a ↔ b`). -/
inductive L3s : Type | e | a | b deriving DecidableEq
namespace L3s
instance instFintype : Fintype L3s := ⟨{.e, .a, .b}, fun x ↦ by cases x <;> simp⟩
instance instNontrivial : Nontrivial L3s := ⟨.e, .a, by decide⟩
instance instMonoid : Monoid L3s :=
  { one := .e, mul := fun | .e, y => y | .a, _ => .a | .b, _ => .b,
    mul_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl,
    one_mul := by rintro ⟨⟩ <;> rfl, mul_one := by rintro ⟨⟩ <;> rfl }
instance instCompl : Compl L3s where compl | .e => .e | .a => .b | .b => .a
instance instIUband : IUband L3s :=
  IUband.ofMulCompl L3s (by rintro ⟨⟩ <;> rfl) (by rintro ⟨⟩ <;> rfl)
instance instIsLeftRegularSemigroup : IsLeftRegularSemigroup L3s := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
@[simp] theorem zero_eq_one : (0 : L3s) = 1 := rfl
@[simp] theorem compl_a : L3s.aᶜ = .b := rfl
@[simp] theorem compl_b : L3s.bᶜ = .a := rfl
/-- `L3s` satisfies `x * y = x + y`. -/
theorem mul_eq_add (x y : L3s) : x * y = x + y := by cases x <;> cases y <;> rfl
end L3s

/-- Three-element right-regular i-uband `R₃^{\mathsf{s}}` (`*_r`, `e ↦ e, a ↔ b`). -/
inductive R3s : Type | e | a | b deriving DecidableEq
namespace R3s
instance instFintype : Fintype R3s := ⟨{.e, .a, .b}, fun x ↦ by cases x <;> simp⟩
instance instNontrivial : Nontrivial R3s := ⟨.e, .a, by decide⟩
instance instMonoid : Monoid R3s :=
  { one := .e, mul := fun | x, .e => x | _, .a => .a | _, .b => .b,
    mul_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl,
    one_mul := by rintro ⟨⟩ <;> rfl, mul_one := by rintro ⟨⟩ <;> rfl }
instance instCompl : Compl R3s where compl | .e => .e | .a => .b | .b => .a
instance instIUband : IUband R3s :=
  IUband.ofMulCompl R3s (by rintro ⟨⟩ <;> rfl) (by rintro ⟨⟩ <;> rfl)
instance instIsRightRegularSemigroup : IsRightRegularSemigroup R3s := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
@[simp] theorem zero_eq_one : (0 : R3s) = 1 := rfl
@[simp] theorem compl_a : R3s.aᶜ = .b := rfl
@[simp] theorem compl_b : R3s.bᶜ = .a := rfl
/-- `R3s` satisfies `x * y = x + y`. -/
theorem mul_eq_add (x y : R3s) : x * y = x + y := by cases x <;> cases y <;> rfl
end R3s

/-- The identity `x * y = x + y` fails in `C3s` (`a * b = b ≠ a = a + b`). -/
theorem C3s.not_forall_mul_eq_add : ¬ ∀ x y : C3s, x * y = x + y :=
  fun h ↦ absurd (h .a .b) (by decide)
/-- Every `IMonoid` satisfying `∀ x y, x * y = x + y` also satisfies `(1 : M) = 0`. -/
theorem one_eq_zero_of_forall_mul_eq_add {M : Type*} [IMonoid M]
    (h : ∀ x y : M, x * y = x + y) : (1 : M) = 0 :=
  (IMonoid.zero_add 1).symm.trans ((h 0 1).symm.trans (mul_one 0))

/-- Carrier of the three-element weak Kleene algebra (involutive bisemilattice) `WK`. -/
inductive WK : Type | zero | one | eps deriving DecidableEq
namespace WK
instance instFintype : Fintype WK := ⟨{.zero, .one, .eps}, fun x ↦ by cases x <;> simp⟩
instance instNontrivial : Nontrivial WK := ⟨.zero, .one, by decide⟩
instance instCommMonoid : CommMonoid WK :=
  { one := .one, mul := fun | .one, y => y | x, .one => x | .zero, .zero => .zero | _, _ => .eps,
    mul_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl, one_mul := by rintro ⟨⟩ <;> rfl,
    mul_one := by rintro ⟨⟩ <;> rfl, mul_comm := by rintro ⟨⟩ ⟨⟩ <;> rfl }
instance instCompl : Compl WK where compl | .zero => .one | .one => .zero | .eps => .eps
instance instIUband : IUband WK :=
  { zero := .zero,
    add := fun | .zero, y => y | x, .zero => x | .one, .one => .one | _, _ => .eps,
    compl_compl := by rintro ⟨⟩ <;> rfl, zero_eq_compl_one := rfl,
    add_eq_compl_mul_compl := by rintro ⟨⟩ ⟨⟩ <;> rfl, mul_idem := by rintro ⟨⟩ <;> rfl }
instance instIsLeftRegularSemigroup : IsLeftRegularSemigroup WK := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
instance instIsRightRegularSemigroup : IsRightRegularSemigroup WK := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
theorem zero_eq : WK.zero = (0 : WK) := rfl
theorem one_eq : WK.one = (1 : WK) := rfl
@[simp] theorem compl_eps : WK.epsᶜ = WK.eps := rfl
@[simp] theorem eps_mul (x : WK) : WK.eps * x = WK.eps := by cases x <;> rfl
@[simp] theorem mul_eps (x : WK) : x * WK.eps = WK.eps := by cases x <;> rfl
@[simp] theorem eps_add (x : WK) : WK.eps + x = WK.eps := by cases x <;> rfl
@[simp] theorem add_eps (x : WK) : x + WK.eps = WK.eps := by cases x <;> rfl
@[simp] theorem one_ne_zero : (1 : WK) ≠ 0 := by decide
theorem natCard_eq : Nat.card WK = 3 := by rw [Nat.card_eq_fintype_card]; rfl
end WK

/-- Carrier of the three-element strong Kleene algebra `SK`. -/
inductive SK : Type | zero | one | eps deriving DecidableEq
namespace SK
instance instFintype : Fintype SK := ⟨{.zero, .one, .eps}, fun x ↦ by cases x <;> simp⟩
instance instNontrivial : Nontrivial SK := ⟨.zero, .one, by decide⟩
instance instCommMonoid : CommMonoid SK :=
  { one := .one, mul := fun | .one, y => y | x, .one => x | .eps, .eps => .eps | _, _ => .zero,
    mul_assoc := by rintro ⟨⟩ ⟨⟩ ⟨⟩ <;> rfl, one_mul := by rintro ⟨⟩ <;> rfl,
    mul_one := by rintro ⟨⟩ <;> rfl, mul_comm := by rintro ⟨⟩ ⟨⟩ <;> rfl }
instance instCompl : Compl SK where compl | .zero => .one | .one => .zero | .eps => .eps
instance instIUband : IUband SK :=
  { zero := .zero,
    add := fun | .zero, y => y | x, .zero => x | .eps, .eps => .eps | _, _ => .one,
    compl_compl := by rintro ⟨⟩ <;> rfl, zero_eq_compl_one := rfl,
    add_eq_compl_mul_compl := by rintro ⟨⟩ ⟨⟩ <;> rfl, mul_idem := by rintro ⟨⟩ <;> rfl }
instance instIsLeftRegularSemigroup : IsLeftRegularSemigroup SK := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
instance instIsRightRegularSemigroup : IsRightRegularSemigroup SK := ⟨by rintro ⟨⟩ ⟨⟩ <;> rfl⟩
theorem zero_eq : SK.zero = (0 : SK) := rfl
theorem one_eq : SK.one = (1 : SK) := rfl
@[simp] theorem compl_eps : SK.epsᶜ = SK.eps := rfl
@[simp] theorem zero_mul (x : SK) : (0 : SK) * x = 0 := by cases x <;> rfl
@[simp] theorem mul_zero (x : SK) : x * (0 : SK) = 0 := by cases x <;> rfl
@[simp] theorem one_add (x : SK) : (1 : SK) + x = 1 := by cases x <;> rfl
@[simp] theorem add_one (x : SK) : x + (1 : SK) = 1 := by cases x <;> rfl
@[simp] theorem one_ne_zero : (1 : SK) ≠ 0 := by decide
theorem natCard_eq : Nat.card SK = 3 := by rw [Nat.card_eq_fintype_card]; rfl
end SK

/-- The variety `IBSL := V(WK)` of involutive bisemilattices inside
`(iUbandLang.hspClosureOperator.{0, 0, w}).Closeds`. -/
def ibslCloseds : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds := iUbandVarGen WK
theorem ibslCloseds_def : ibslCloseds.{w} = iUbandVarGen.{0, w} WK := rfl
/-- The variety `KA := V(SK)` of Kleene algebras inside
`(iUbandLang.hspClosureOperator.{0, 0, w}).Closeds`. -/
def kaCloseds : (iUbandLang.hspClosureOperator.{0, 0, w}).Closeds := iUbandVarGen SK
theorem kaCloseds_def : kaCloseds.{w} = iUbandVarGen.{0, w} SK := rfl

/-! #### Enumeration and Classification of the Ten Three-Element i-Ubands (Proposition 3.5) -/

/-- Tag enumerating the ten pairwise non-isomorphic three-element i-ubands. -/
inductive ThreeElemTag : Type
  | c3 | l3 | r3 | c3s | l3s | r3s | wk | sk | m3 | m3Op
  deriving DecidableEq
/-- Canonical carrier type associated to each `ThreeElemTag`. -/
@[reducible] def ThreeElemIUband : ThreeElemTag → Type
  | .c3 => C3 | .l3 => L3 | .r3 => R3 | .c3s => C3s | .l3s => L3s | .r3s => R3s
  | .wk => WK | .sk => SK | .m3 => M3 | .m3Op => M3Op
@[instance_reducible] instance instIUbandThreeElemIUband (t : ThreeElemTag) :
    IUband (ThreeElemIUband t) :=
  match t with | .c3 | .l3 | .r3 | .c3s | .l3s | .r3s | .wk | .sk | .m3 | .m3Op => inferInstance
@[instance_reducible] instance instFintypeThreeElemIUband (t : ThreeElemTag) :
    Fintype (ThreeElemIUband t) :=
  match t with | .c3 | .l3 | .r3 | .c3s | .l3s | .r3s | .wk | .sk | .m3 | .m3Op => inferInstance
@[instance_reducible] instance instDecidableEqThreeElemIUband (t : ThreeElemTag) :
    DecidableEq (ThreeElemIUband t) :=
  match t with | .c3 | .l3 | .r3 | .c3s | .l3s | .r3s | .wk | .sk | .m3 | .m3Op => inferInstance
instance instNontrivialThreeElemIUband (t : ThreeElemTag) : Nontrivial (ThreeElemIUband t) :=
  match t with | .c3 | .l3 | .r3 | .c3s | .l3s | .r3s | .wk | .sk | .m3 | .m3Op => inferInstance
@[simp] theorem card_threeElemIUband (t : ThreeElemTag) : Fintype.card (ThreeElemIUband t) = 3 := by
  cases t <;> rfl
theorem natCard_threeElemIUband (t : ThreeElemTag) : Nat.card (ThreeElemIUband t) = 3 := by
  rw [Nat.card_eq_fintype_card, card_threeElemIUband]

private def threeElemSig : ThreeElemTag → Bool × Bool × Bool × Bool × Bool
  | .c3   => (true,  true,  true,  true,  false)
  | .l3   => (true,  false, true,  true,  false)
  | .r3   => (false, true,  true,  true,  false)
  | .c3s  => (true,  true,  false, true,  false)
  | .l3s  => (true,  false, false, true,  false)
  | .r3s  => (false, true,  false, true,  false)
  | .wk   => (true,  true,  false, false, false)
  | .sk   => (true,  true,  false, false, true)
  | .m3   => (true,  false, false, false, false)
  | .m3Op => (false, true,  false, false, true)
private lemma threeElemSig_injective : Function.Injective threeElemSig := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

/-- Left-regularity across the ten three-element i-ubands. -/
theorem isLeftRegularSemigroup_threeElemIUband_iff {t : ThreeElemTag} :
    IsLeftRegularSemigroup (ThreeElemIUband t) ↔
      t = .c3 ∨ t = .l3 ∨ t = .c3s ∨ t = .l3s ∨ t = .wk ∨ t = .sk ∨ t = .m3 := by
  cases t <;> simp only [reduceCtorEq, or_true, true_or, or_self, iff_true, iff_false] <;>
    first | exact inferInstance | exact M3Op.not_isLeftRegularSemigroup |
      exact fun h ↦ absurd (@IsLeftRegularSemigroup.mul_mul_self _ _ h .a .b) (by decide)

/-- Right-regularity across the ten three-element i-ubands. -/
theorem isRightRegularSemigroup_threeElemIUband_iff {t : ThreeElemTag} :
    IsRightRegularSemigroup (ThreeElemIUband t) ↔
      t = .c3 ∨ t = .r3 ∨ t = .c3s ∨ t = .r3s ∨ t = .wk ∨ t = .sk ∨ t = .m3Op := by
  cases t <;> simp only [reduceCtorEq, or_true, true_or, or_self, iff_true, iff_false] <;>
    first | exact inferInstance | exact M3.not_isRightRegularSemigroup |
      exact fun h ↦ absurd (@IsRightRegularSemigroup.mul_mul_self_right _ _ h .a .b) (by decide)

/-- Commutativity characterization across `ThreeElemIUband`: commutative iff
`t ∈ {.c3, .c3s, .wk, .sk}`. -/
theorem forall_mul_comm_threeElemIUband_iff {t : ThreeElemTag} :
    (∀ x y : ThreeElemIUband t, x * y = y * x) ↔ t = .c3 ∨ t = .c3s ∨ t = .wk ∨ t = .sk := by
  rw [band_comm_iff_isLeftRegularSemigroup_and_isRightRegularSemigroup,
    isLeftRegularSemigroup_threeElemIUband_iff, isRightRegularSemigroup_threeElemIUband_iff]
  cases t <;> decide
/-- Strictly left-regular three-element i-ubands are `t ∈ {.l3, .l3s, .m3}`. -/
theorem strictLeftRegular_threeElemIUband_iff {t : ThreeElemTag} :
    (IsLeftRegularSemigroup (ThreeElemIUband t) ∧ ¬ IsRightRegularSemigroup (ThreeElemIUband t)) ↔
      t = .l3 ∨ t = .l3s ∨ t = .m3 := by
  rw [isLeftRegularSemigroup_threeElemIUband_iff, isRightRegularSemigroup_threeElemIUband_iff]
  cases t <;> decide
/-- Strictly right-regular three-element i-ubands are `t ∈ {.r3, .r3s, .m3Op}`. -/
theorem strictRightRegular_threeElemIUband_iff {t : ThreeElemTag} :
    (IsRightRegularSemigroup (ThreeElemIUband t) ∧ ¬ IsLeftRegularSemigroup (ThreeElemIUband t)) ↔
      t = .r3 ∨ t = .r3s ∨ t = .m3Op := by
  rw [isRightRegularSemigroup_threeElemIUband_iff, isLeftRegularSemigroup_threeElemIUband_iff]
  cases t <;> decide
/-- Three-element i-ubands with identity involution (`x = xᶜ`) are `t ∈ {.c3, .l3, .r3}`. -/
theorem forall_eq_compl_threeElemIUband_iff {t : ThreeElemTag} :
    (∀ x : ThreeElemIUband t, x = xᶜ) ↔ t = .c3 ∨ t = .l3 ∨ t = .r3 := by cases t <;> decide
/-- Three-element i-ubands with `1 ≠ 0` are `t ∈ {.wk, .sk, .m3, .m3Op}`. -/
theorem one_ne_zero_threeElemIUband_iff {t : ThreeElemTag} :
    (1 : ThreeElemIUband t) ≠ 0 ↔ t = .wk ∨ t = .sk ∨ t = .m3 ∨ t = .m3Op := by cases t <;> decide
/-- Three-element i-ubands with `1 = 0` and non-identity involution are
`t ∈ {.c3s, .l3s, .r3s}`. -/
theorem one_eq_zero_and_not_forall_eq_compl_threeElemIUband_iff {t : ThreeElemTag} :
    ((1 : ThreeElemIUband t) = 0 ∧ ¬ ∀ x : ThreeElemIUband t, x = xᶜ) ↔
      t = .c3s ∨ t = .l3s ∨ t = .r3s := by
  have h10 : ((1 : ThreeElemIUband t) = 0) ↔ ¬ ((1 : ThreeElemIUband t) ≠ 0) := not_not.symm
  rw [h10, one_ne_zero_threeElemIUband_iff, forall_eq_compl_threeElemIUband_iff]; cases t <;> decide

/-- Pairwise non-isomorphism of the ten three-element i-ubands over `iUbandLang`. -/
theorem threeElemIUband_not_equiv_of_ne {t₁ t₂ : ThreeElemTag} (hne : t₁ ≠ t₂) :
    ¬ Nonempty (ThreeElemIUband t₁ ≃[iUbandLang] ThreeElemIUband t₂) := by
  rintro ⟨e⟩
  have hlr : IsLeftRegularSemigroup (ThreeElemIUband t₁) ↔
      IsLeftRegularSemigroup (ThreeElemIUband t₂) :=
    ⟨fun _ ↦ ⟨fun x y ↦ e.symm.injective <| by simp [IsLeftRegularSemigroup.mul_mul_self]⟩,
     fun _ ↦ ⟨fun x y ↦ e.injective <| by simp [IsLeftRegularSemigroup.mul_mul_self]⟩⟩
  have hrr : IsRightRegularSemigroup (ThreeElemIUband t₁) ↔
      IsRightRegularSemigroup (ThreeElemIUband t₂) :=
    ⟨fun _ ↦ ⟨fun x y ↦ e.symm.injective <| by simp [IsRightRegularSemigroup.mul_mul_self_right]⟩,
     fun _ ↦ ⟨fun x y ↦ e.injective <| by simp [IsRightRegularSemigroup.mul_mul_self_right]⟩⟩
  have hc : (∀ x : ThreeElemIUband t₁, x = xᶜ) ↔ (∀ y : ThreeElemIUband t₂, y = yᶜ) :=
    ⟨fun h y ↦ e.symm.injective <| by rw [IMonoid.map_compl, ← h (e.symm y)],
     fun h x ↦ e.injective <| by rw [IMonoid.map_compl, ← h (e x)]⟩
  have h10 : (1 : ThreeElemIUband t₁) ≠ 0 ↔ (1 : ThreeElemIUband t₂) ≠ 0 := not_congr
    ⟨fun h ↦ by rw [← IMonoid.map_one e, h, IMonoid.map_zero],
     fun h ↦ e.injective <| by rw [IMonoid.map_one, IMonoid.map_zero, h]⟩
  have hz : (∀ x : ThreeElemIUband t₁, x * 0 = 0) ↔ (∀ y : ThreeElemIUband t₂, y * 0 = 0) :=
    ⟨fun h y ↦ e.symm.injective <| by rw [IMonoid.map_mul, IMonoid.map_zero, h (e.symm y)],
     fun h x ↦ e.injective <| by rw [IMonoid.map_mul, IMonoid.map_zero, h (e x)]⟩
  have hzt : ∀ t : ThreeElemTag, (∀ x : ThreeElemIUband t, x * 0 = 0) ↔ t = .sk ∨ t = .m3Op :=
    fun t ↦ by cases t <;> decide
  rw [isLeftRegularSemigroup_threeElemIUband_iff, isLeftRegularSemigroup_threeElemIUband_iff] at hlr
  rw [isRightRegularSemigroup_threeElemIUband_iff,
    isRightRegularSemigroup_threeElemIUband_iff] at hrr
  rw [forall_eq_compl_threeElemIUband_iff, forall_eq_compl_threeElemIUband_iff] at hc
  rw [one_ne_zero_threeElemIUband_iff, one_ne_zero_threeElemIUband_iff] at h10
  rw [hzt, hzt] at hz
  refine hne (threeElemSig_injective ?_)
  cases t₁ <;> cases t₂ <;> dsimp only [threeElemSig] <;> simp_all

private lemma fin3_involutive_cases {c : Fin 3 → Fin 3} (hc : Function.Involutive c) :
    c = ![0, 1, 2] ∨ c = ![0, 2, 1] ∨ c = ![2, 1, 0] ∨ c = ![1, 0, 2] := by
  have hdec : ∀ f : Fin 3 → Fin 3, (∀ i, f (f i) = i) →
      (∀ i, f i = ![0, 1, 2] i) ∨ (∀ i, f i = ![0, 2, 1] i) ∨
        (∀ i, f i = ![2, 1, 0] i) ∨ (∀ i, f i = ![1, 0, 2] i) := by decide
  rcases hdec c hc with h | h | h | h <;> simp [funext h]

private def fin3EquivThreeElemBand : (t : ThreeElemBandTag) → Fin 3 ≃ ThreeElemBand t
  | .c3 => ⟨![.e, .a, .b], fun | .e => 0 | .a => 1 | .b => 2,
      fun i ↦ by fin_cases i <;> rfl, by rintro ⟨⟩ <;> rfl⟩
  | .l3 => ⟨![.e, .a, .b], fun | .e => 0 | .a => 1 | .b => 2,
      fun i ↦ by fin_cases i <;> rfl, by rintro ⟨⟩ <;> rfl⟩
  | .r3 => ⟨![.e, .a, .b], fun | .e => 0 | .a => 1 | .b => 2,
      fun i ↦ by fin_cases i <;> rfl, by rintro ⟨⟩ <;> rfl⟩

private def threeElemModelEquivFin3 : (t : ThreeElemTag) → ThreeElemIUband t ≃ Fin 3
  | .c3 => ⟨fun | .e => 0 | .a => 1 | .b => 2, ![.e, .a, .b],
      by rintro ⟨⟩ <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  | .l3 => ⟨fun | .e => 0 | .a => 1 | .b => 2, ![.e, .a, .b],
      by rintro ⟨⟩ <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  | .r3 => ⟨fun | .e => 0 | .a => 1 | .b => 2, ![.e, .a, .b],
      by rintro ⟨⟩ <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  | .c3s => ⟨fun | .e => 0 | .a => 1 | .b => 2, ![.e, .a, .b],
      by rintro ⟨⟩ <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  | .l3s => ⟨fun | .e => 0 | .a => 1 | .b => 2, ![.e, .a, .b],
      by rintro ⟨⟩ <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  | .r3s => ⟨fun | .e => 0 | .a => 1 | .b => 2, ![.e, .a, .b],
      by rintro ⟨⟩ <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  | .wk => ⟨fun | .one => 0 | .zero => 1 | .eps => 2, ![.one, .zero, .eps],
      by rintro ⟨⟩ <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  | .sk => ⟨fun | .one => 0 | .eps => 1 | .zero => 2, ![.one, .eps, .zero],
      by rintro ⟨⟩ <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  | .m3 => ⟨fun | .one => 0 | .zero => 1 | .eps => 2, ![.one, .zero, .eps],
      by rintro ⟨⟩ <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  | .m3Op => ⟨fun | .one => 0 | .zero => 1 | .eps => 2, ![.one, .zero, .eps],
      by rintro ⟨⟩ <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

private lemma mk3Equiv {M : Type*} [IUband M] {tB : ThreeElemBandTag}
    (φ : ThreeElemBand tB ≃* M) {c : Fin 3 → Fin 3}
    (hc : ∀ i, (φ (fin3EquivThreeElemBand tB i))ᶜ = φ (fin3EquivThreeElemBand tB (c i)))
    (t : ThreeElemTag) (σ : Fin 3 ≃ Fin 3)
    (hm : ∀ x y : ThreeElemIUband t,
      fin3EquivThreeElemBand tB (σ (threeElemModelEquivFin3 t (x * y))) =
        fin3EquivThreeElemBand tB (σ (threeElemModelEquivFin3 t x)) *
          fin3EquivThreeElemBand tB (σ (threeElemModelEquivFin3 t y)))
    (h1 : fin3EquivThreeElemBand tB (σ (threeElemModelEquivFin3 t 1)) = 1)
    (hco : ∀ x : ThreeElemIUband t,
      σ (threeElemModelEquivFin3 t xᶜ) = c (σ (threeElemModelEquivFin3 t x))) :
    ∃ u, Nonempty (M ≃[iUbandLang] ThreeElemIUband u) :=
  ⟨t, ⟨(IMonoid.mkEquiv
    ((((threeElemModelEquivFin3 t).trans σ).trans (fin3EquivThreeElemBand tB)).trans φ.toEquiv)
    (fun x y ↦ by dsimp only [Equiv.trans_apply]; rw [hm]; exact φ.map_mul _ _)
    (by dsimp only [Equiv.trans_apply]; rw [h1]; exact φ.map_one)
    (fun x ↦ by dsimp only [Equiv.trans_apply]; rw [hco]; exact (hc _).symm)).symm⟩⟩

/-- Every three-element `IUband M` is isomorphic over `iUbandLang` to a unique
`ThreeElemIUband t`. -/
theorem existsUnique_threeElemTag_equiv_of_card_eq_three {M : Type*} [IUband M]
    (hcard : Nat.card M = 3) :
    ∃! t : ThreeElemTag, Nonempty (M ≃[iUbandLang] ThreeElemIUband t) := by
  obtain ⟨tB, ⟨φs⟩, _⟩ := existsUnique_threeElemBand_mulEquiv_of_card_eq_three (M := M) hcard
  let φ : ThreeElemBand tB ≃* M := φs.symm
  let α : Fin 3 ≃ M := (fin3EquivThreeElemBand tB).trans φ.toEquiv
  let c : Fin 3 → Fin 3 := fun i ↦ α.symm (α i)ᶜ
  have hc_inv : Function.Involutive c := fun i ↦ by
    dsimp only [c]; rw [α.apply_symm_apply, IMonoid.compl_compl, α.symm_apply_apply]
  have hc_spec : ∀ i, (φ (fin3EquivThreeElemBand tB i))ᶜ =
      φ (fin3EquivThreeElemBand tB (c i)) := fun i ↦ (α.apply_symm_apply (α i)ᶜ).symm
  have hex : ∃ t : ThreeElemTag, Nonempty (M ≃[iUbandLang] ThreeElemIUband t) := by
    rcases fin3_involutive_cases hc_inv with hc_eq | hc_eq | hc_eq | hc_eq <;>
      rw [hc_eq] at hc_spec <;> cases tB
    · exact mk3Equiv φ hc_spec .c3 (.refl _) (by rintro ⟨⟩ ⟨⟩ <;> rfl) rfl (by rintro ⟨⟩ <;> rfl)
    · exact mk3Equiv φ hc_spec .l3 (.refl _) (by rintro ⟨⟩ ⟨⟩ <;> rfl) rfl (by rintro ⟨⟩ <;> rfl)
    · exact mk3Equiv φ hc_spec .r3 (.refl _) (by rintro ⟨⟩ ⟨⟩ <;> rfl) rfl (by rintro ⟨⟩ <;> rfl)
    · exact mk3Equiv φ hc_spec .c3s (.refl _) (by rintro ⟨⟩ ⟨⟩ <;> rfl) rfl (by rintro ⟨⟩ <;> rfl)
    · exact mk3Equiv φ hc_spec .l3s (.refl _) (by rintro ⟨⟩ ⟨⟩ <;> rfl) rfl (by rintro ⟨⟩ <;> rfl)
    · exact mk3Equiv φ hc_spec .r3s (.refl _) (by rintro ⟨⟩ ⟨⟩ <;> rfl) rfl (by rintro ⟨⟩ <;> rfl)
    · exact mk3Equiv φ hc_spec .sk (.refl _) (by rintro ⟨⟩ ⟨⟩ <;> rfl) rfl (by rintro ⟨⟩ <;> rfl)
    · exact mk3Equiv φ hc_spec .m3 (.swap 1 2) (by rintro ⟨⟩ ⟨⟩ <;> rfl) rfl (by rintro ⟨⟩ <;> rfl)
    · exact mk3Equiv φ hc_spec .m3Op (.swap 1 2)
        (by rintro ⟨⟩ ⟨⟩ <;> rfl) rfl (by rintro ⟨⟩ <;> rfl)
    · exact mk3Equiv φ hc_spec .wk (.refl _) (by rintro ⟨⟩ ⟨⟩ <;> rfl) rfl (by rintro ⟨⟩ <;> rfl)
    · exact mk3Equiv φ hc_spec .m3 (.refl _) (by rintro ⟨⟩ ⟨⟩ <;> rfl) rfl (by rintro ⟨⟩ <;> rfl)
    · exact mk3Equiv φ hc_spec .m3Op (.refl _) (by rintro ⟨⟩ ⟨⟩ <;> rfl) rfl (by rintro ⟨⟩ <;> rfl)
  obtain ⟨t, ht⟩ := hex
  exact ⟨t, ht, fun t' ⟨e'⟩ ↦ by_contra fun hne ↦
    threeElemIUband_not_equiv_of_ne (Ne.symm hne) ⟨e'.comp (Classical.choice ht).symm⟩⟩

/-- Finite-type specialization of `existsUnique_threeElemTag_equiv_of_card_eq_three`. -/
theorem existsUnique_threeElemTag_equiv_of_fintype_card_eq_three {M : Type*} [IUband M]
    [Fintype M] (hcard : Fintype.card M = 3) :
    ∃! t : ThreeElemTag, Nonempty (M ≃[iUbandLang] ThreeElemIUband t) :=
  existsUnique_threeElemTag_equiv_of_card_eq_three (by rw [Nat.card_eq_fintype_card, hcard])


end Papers.arxiv_2503_10816
