module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Ayala-Rincón, Thaynara Arielly de
   Lima, Georg Ehling, Temur Kutsia, "Graded Quantitative Narrowing", arXiv:2507.19630,
   https://arxiv.org/abs/2507.19630. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.CompleteBooleanAlgebra

import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.Basic

/-!
# Lawverean Quantales, Change-of-Base Endofunctors, and Quantitative Relations

This module formalizes Section 2.1 of *Graded Quantitative Narrowing* (`arXiv:2507.19630`)
on top of Mathlib's `IsQuantale` (`Mathlib.Algebra.Order.Quantale`).

## Main definitions

* `IsIntegralQuantale`, `IsCointegralQuantale`, `IsLawvereanQuantale`: mixin classes for
  integral, cointegral, and Lawverean unital quantales (`main.tex:243-246`).
* `QRel`, `QRel.comp`, `QRel.diag`, `QRel.pow`, `QRel.transGen`, `QRel.reflTransGen`:
  quantitative ternary relations and their closures (`def:qtnr`, `main.tex:286-301`).
* `QuantaleHom`, `CBE`: quantale homomorphisms (`def:hom`, `main.tex:308-314`) and
  nonempty-join change-of-base endofunctors (including the constant map `κ★`).
* `BooleanQuantale`, `LawvereQuantale`, `StrongLawvereQuantale`: concrete Lawverean quantales
  from Table 1 (`main.tex:249-268`), plus scaling CBEs on `LawvereQuantale` (`main.tex:318-320`).

## Main results

* `mul_le_inf_of_integral`: Remark (ii) (`main.tex:275-277`), `α * β ≤ α ⊓ β` in integral
  quantales.
* `QRel.pow_add`, `QRel.reflTransGen_trans`, `QRel.pow_succ_right_iff`: algebraic properties
  of quantitative ternary relation closures.
* `constOne_not_full_sSup`, `DiamondQuantale.swapHom_mul_id_not_map_sup`: formalization note
  witnesses for empty-join preservation of `κ★` and binary-join preservation of pointwise tensor.
-/

public section

namespace Papers.arxiv_2507_19630

universe u v w

/-! ### Integral, Cointegral, and Lawverean Quantales -/

/-- A unital quantale is *integral* if its tensor unit `1` equals the top element `⊤`. -/
class IsIntegralQuantale (Ω : Type u) [Monoid Ω] [CompleteLattice Ω] [IsQuantale Ω] : Prop where
  /-- The tensor unit is the top element of the complete lattice. -/
  one_eq_top : (1 : Ω) = ⊤

/-- A quantale is *cointegral* if `a * b = ⊥` implies `a = ⊥` or `b = ⊥`. -/
class IsCointegralQuantale (Ω : Type u) [Semigroup Ω] [CompleteLattice Ω] [IsQuantale Ω] :
    Prop where
  /-- The bottom element is prime with respect to the tensor. -/
  eq_bot_or_eq_bot_of_mul_eq_bot : ∀ a b : Ω, a * b = ⊥ → a = ⊥ ∨ b = ⊥

/-- A *Lawverean quantale* (`main.tex:243-246`) is a commutative, integral, cointegral, and
nontrivial unital quantale. -/
class IsLawvereanQuantale (Ω : Type u) [CommMonoid Ω] [CompleteLattice Ω] [IsQuantale Ω] :
    Prop extends IsIntegralQuantale Ω, IsCointegralQuantale Ω where
  /-- Nontriviality: the tensor unit `1` differs from `⊥`. -/
  one_ne_bot : (1 : Ω) ≠ ⊥

section QuantaleLemmas

variable {Ω : Type u} [Monoid Ω] [CompleteLattice Ω] [IsQuantale Ω]

/-- Remark (i) (`main.tex:272`): tensor monotonicity on the right factor. -/
@[gcongr]
theorem quantale_mul_le_mul_right {a b : Ω} (h : a ≤ b) (c : Ω) : a * c ≤ b * c :=
  mul_le_mul_left h c

/-- Remark (i) (`main.tex:272`): tensor monotonicity on the left factor. -/
@[gcongr]
theorem quantale_mul_le_mul_left (c : Ω) {a b : Ω} (h : a ≤ b) : c * a ≤ c * b :=
  mul_le_mul_right h c

/-- Remark (i) (`main.tex:272`): joint monotonicity of tensor. -/
@[gcongr]
theorem quantale_mul_le_mul {a b c d : Ω} (h₁ : a ≤ b) (h₂ : c ≤ d) : a * c ≤ b * d :=
  le_trans (mul_le_mul_left h₁ c) (mul_le_mul_right h₂ b)

/-- In an integral quantale, every element is bounded above by `1`. -/
theorem le_one_of_integral [IsIntegralQuantale Ω] (a : Ω) : a ≤ 1 := by
  rw [IsIntegralQuantale.one_eq_top]
  exact le_top

/-- In an integral quantale, `a * b ≤ a`. -/
theorem mul_le_left_of_integral [IsIntegralQuantale Ω] (a b : Ω) : a * b ≤ a := by
  calc a * b ≤ a * 1 := mul_le_mul_right (le_one_of_integral b) a
    _ = a := mul_one a

/-- In an integral quantale, `a * b ≤ b`. -/
theorem mul_le_right_of_integral [IsIntegralQuantale Ω] (a b : Ω) : a * b ≤ b := by
  calc a * b ≤ 1 * b := mul_le_mul_left (le_one_of_integral a) b
    _ = b := one_mul b

/-- Remark (ii) (`main.tex:275-277`): in an integral quantale, `a * b ≤ a ⊓ b`. -/
theorem mul_le_inf_of_integral [IsIntegralQuantale Ω] (a b : Ω) : a * b ≤ a ⊓ b :=
  le_inf (mul_le_left_of_integral a b) (mul_le_right_of_integral a b)

/-- Distributivity of left multiplication over a nonempty finite supremum. -/
theorem mul_sup'_distrib {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (a : Ω) (f : ι → Ω) :
    a * s.sup' hs f = s.sup' hs (fun i ↦ a * f i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp only [Finset.sup'_singleton]
  | cons x t hx ht ih =>
    rw [Finset.sup'_cons ht, Finset.sup'_cons ht, Quantale.mul_sup_distrib, ih]

/-- Distributivity of right multiplication over a nonempty finite supremum. -/
theorem sup'_mul_distrib {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω) (a : Ω) :
    s.sup' hs f * a = s.sup' hs (fun i ↦ f i * a) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp only [Finset.sup'_singleton]
  | cons x t hx ht ih =>
    rw [Finset.sup'_cons ht, Finset.sup'_cons ht, Quantale.sup_mul_distrib, ih]

end QuantaleLemmas

/-- Finite product of nonempty finite suprema in a commutative quantale distributes as the
supremum over choice tuples. -/
theorem fin_prod_sup'_distrib {Ω : Type u} [CommMonoid Ω] [CompleteLattice Ω] [IsQuantale Ω]
    {n : ℕ} (D : Fin n → Finset Ω) (hD : ∀ i, (D i).Nonempty) :
    (∏ i : Fin n, (D i).sup' (hD i) id) =
      (Fintype.piFinset D).sup' (Fintype.piFinset_nonempty.mpr hD)
        (fun f ↦ ∏ i : Fin n, f i) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hpi : Fintype.piFinset D = {Fin.elim0} := by
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ i.elim0, fun _ i ↦ i.elim0⟩
    simp only [hpi, Finset.sup'_singleton]
  | succ m ih =>
    rw [Fin.prod_univ_succ]
    have htail : ∀ j : Fin m, (D j.succ).Nonempty := fun j ↦ hD j.succ
    rw [ih (fun j ↦ D j.succ) htail]
    rw [sup'_mul_distrib]
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro a ha
      rw [mul_sup'_distrib]
      rw [Finset.sup'_le_iff]
      intro g hg
      have hmem : Fin.cons a g ∈ Fintype.piFinset D := by
        rw [Fintype.mem_piFinset]
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa only [Fin.cons_zero] using ha
        · intro j
          simpa only [Fin.cons_succ] using (Fintype.mem_piFinset.mp hg) j
      have hval : a * ∏ j : Fin m, g j = ∏ i : Fin (m + 1), (Fin.cons a g) i := by
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
      change a * ∏ j : Fin m, g j ≤ _
      rw [hval]
      exact Finset.le_sup' (fun f : Fin (m + 1) → Ω ↦ ∏ i, f i) hmem
    · rw [Finset.sup'_le_iff]
      intro f hf
      have hf0 : f 0 ∈ D 0 := (Fintype.mem_piFinset.mp hf) 0
      have hftail : (fun j : Fin m ↦ f j.succ) ∈
          Fintype.piFinset (fun j : Fin m ↦ D j.succ) := by
        rw [Fintype.mem_piFinset]
        intro j
        exact (Fintype.mem_piFinset.mp hf) j.succ
      let tailSup := (Fintype.piFinset (fun j : Fin m ↦ D j.succ)).sup'
        (Fintype.piFinset_nonempty.mpr htail) (fun g ↦ ∏ j, g j)
      calc ∏ i : Fin (m + 1), f i
          = f 0 * ∏ j : Fin m, f j.succ := Fin.prod_univ_succ f
        _ ≤ f 0 * tailSup :=
            mul_le_mul_right (Finset.le_sup' (fun g : Fin m → Ω ↦ ∏ j, g j) hftail) (f 0)
        _ ≤ (D 0).sup' (hD 0) (fun a ↦ id a * tailSup) :=
            Finset.le_sup' (fun a ↦ id a * tailSup) hf0

/-! ### Quantitative Ternary Relations (`def:qtnr`, `main.tex:286-301`) -/

/-- A quantitative ternary relation between `A` and `B` valued in a quantale `Ω`
(`def:qtnr`, `main.tex:286-288`). -/
abbrev QRel (Ω : Type u) (A : Type v) (B : Type w) : Type (max u v w) :=
  A → Ω → B → Prop

namespace QRel

/-- Diagonal relation `Δ_{Ω, A} = {(a, 1, a) | a ∈ A}` (`def:qtnr`, `main.tex:291`). -/
def diag (Ω : Type u) [Monoid Ω] (A : Type v) : QRel Ω A A :=
  fun a ε b ↦ a = b ∧ ε = 1

section Operations

variable {Ω : Type u} [Monoid Ω] {A : Type v} {B : Type w} {C : Type*}

/-- Composition `(R ; S)` of quantitative ternary relations (`def:qtnr`, `main.tex:289`). -/
def comp (R : QRel Ω A B) (S : QRel Ω B C) : QRel Ω A C :=
  fun a γ c ↦ ∃ b ε δ, R a ε b ∧ S b δ c ∧ ε * δ = γ

/-- The `n`-th power `R^n` of a quantitative ternary relation (`def:qtnr`, `main.tex:292-297`). -/
def pow (R : QRel Ω A A) : ℕ → QRel Ω A A
  | 0 => diag Ω A
  | n + 1 => comp R (pow R n)

/-- Transitive closure `R⁺ = ⋃_{n ≥ 1} R^n` (`def:qtnr`, `main.tex:298-300`). -/
def transGen (R : QRel Ω A A) : QRel Ω A A :=
  fun a ε b ↦ ∃ n : ℕ, pow R (n + 1) a ε b

/-- Reflexive transitive closure `R* = R⁰ ∪ R⁺` (`def:qtnr`, `main.tex:298-300`). -/
def reflTransGen (R : QRel Ω A A) : QRel Ω A A :=
  fun a ε b ↦ ∃ n : ℕ, pow R n a ε b

/-- Converse (reverse) of a quantitative ternary relation. -/
def rev (R : QRel Ω A B) : QRel Ω B A :=
  fun b ε a ↦ R a ε b

/-- Union of two quantitative ternary relations. -/
def union (R S : QRel Ω A B) : QRel Ω A B :=
  fun a ε b ↦ R a ε b ∨ S a ε b

theorem comp_iff {R : QRel Ω A B} {S : QRel Ω B C} {a : A} {γ : Ω} {c : C} :
    comp R S a γ c ↔ ∃ b ε δ, R a ε b ∧ S b δ c ∧ ε * δ = γ := Iff.rfl

theorem diag_iff {a b : A} {ε : Ω} : diag Ω A a ε b ↔ a = b ∧ ε = 1 := Iff.rfl

theorem reflTransGen_iff {R : QRel Ω A A} {a b : A} {ε : Ω} :
    reflTransGen R a ε b ↔ ∃ n : ℕ, pow R n a ε b := Iff.rfl

theorem transGen_iff {R : QRel Ω A A} {a b : A} {ε : Ω} :
    transGen R a ε b ↔ ∃ n : ℕ, pow R (n + 1) a ε b := Iff.rfl

omit [Monoid Ω] in
theorem rev_iff {R : QRel Ω A B} {b : B} {ε : Ω} {a : A} :
    rev R b ε a ↔ R a ε b := Iff.rfl

omit [Monoid Ω] in
theorem union_iff {R S : QRel Ω A B} {a : A} {ε : Ω} {b : B} :
    union R S a ε b ↔ R a ε b ∨ S a ε b := Iff.rfl

theorem pow_zero_iff {R : QRel Ω A A} {a b : A} {ε : Ω} :
    pow R 0 a ε b ↔ a = b ∧ ε = 1 := by rfl

theorem pow_succ_iff {R : QRel Ω A A} {n : ℕ} {a b : A} {ε : Ω} :
    pow R (n + 1) a ε b ↔ ∃ c ε₁ ε₂, R a ε₁ c ∧ pow R n c ε₂ b ∧ ε₁ * ε₂ = ε := by rfl

theorem pow_one_iff {R : QRel Ω A A} {a b : A} {ε : Ω} :
    pow R 1 a ε b ↔ R a ε b := by
  constructor
  · rintro ⟨c, ε₁, ε₂, hR, ⟨rfl, rfl⟩, rfl⟩
    simpa only [mul_one] using hR
  · intro hR
    exact ⟨b, ε, 1, hR, ⟨rfl, rfl⟩, mul_one ε⟩

theorem pow_add {R : QRel Ω A A} {m n : ℕ} {a b c : A} {ε₁ ε₂ : Ω}
    (h₁ : pow R m a ε₁ b) (h₂ : pow R n b ε₂ c) :
    pow R (m + n) a (ε₁ * ε₂) c := by
  induction m generalizing a ε₁ with
  | zero =>
    rcases h₁ with ⟨rfl, rfl⟩
    simpa only [Nat.zero_add, one_mul] using h₂
  | succ k ih =>
    rcases h₁ with ⟨d, δ₁, δ₂, hRd, hk, rfl⟩
    rw [Nat.succ_add]
    exact ⟨d, δ₁, δ₂ * ε₂, hRd, ih hk, (mul_assoc δ₁ δ₂ ε₂).symm⟩

theorem pow_succ_right_iff {R : QRel Ω A A} {n : ℕ} {a b : A} {ε : Ω} :
    pow R (n + 1) a ε b ↔ ∃ c ε₁ ε₂, pow R n a ε₁ c ∧ R c ε₂ b ∧ ε₁ * ε₂ = ε := by
  constructor
  · intro h
    induction n generalizing a ε with
    | zero =>
      rw [pow_one_iff] at h
      exact ⟨a, 1, ε, ⟨rfl, rfl⟩, h, one_mul ε⟩
    | succ k ih =>
      rcases h with ⟨d, δ₁, δ₂, hRd, hk, rfl⟩
      rcases ih hk with ⟨c, γ₁, γ₂, hkc, hRc, rfl⟩
      exact ⟨c, δ₁ * γ₁, γ₂, ⟨d, δ₁, γ₁, hRd, hkc, rfl⟩, hRc, mul_assoc δ₁ γ₁ γ₂⟩
  · rintro ⟨c, ε₁, ε₂, h₁, h₂, rfl⟩
    exact pow_add h₁ (pow_one_iff.mpr h₂)

theorem reflTransGen_refl (R : QRel Ω A A) (a : A) : reflTransGen R a 1 a :=
  ⟨0, rfl, rfl⟩

theorem reflTransGen_single {R : QRel Ω A A} {a b : A} {ε : Ω} (h : R a ε b) :
    reflTransGen R a ε b :=
  ⟨1, pow_one_iff.mpr h⟩

theorem reflTransGen_trans {R : QRel Ω A A} {a b c : A} {ε₁ ε₂ : Ω}
    (h₁ : reflTransGen R a ε₁ b) (h₂ : reflTransGen R b ε₂ c) :
    reflTransGen R a (ε₁ * ε₂) c := by
  rcases h₁ with ⟨m, hm⟩
  rcases h₂ with ⟨n, hn⟩
  exact ⟨m + n, pow_add hm hn⟩

theorem reflTransGen_iff_diag_or_transGen {R : QRel Ω A A} {a b : A} {ε : Ω} :
    reflTransGen R a ε b ↔ diag Ω A a ε b ∨ transGen R a ε b := by
  constructor
  · rintro ⟨_ | n, hn⟩
    · exact Or.inl hn
    · exact Or.inr ⟨n, hn⟩
  · rintro (h | ⟨n, hn⟩)
    · exact ⟨0, h⟩
    · exact ⟨n + 1, hn⟩

theorem pow_mono {R S : QRel Ω A A} (hRS : ∀ a ε b, R a ε b → S a ε b) {n : ℕ}
    {a b : A} {ε : Ω} (h : pow R n a ε b) : pow S n a ε b := by
  induction n generalizing a ε with
  | zero => exact h
  | succ k ih =>
    rcases h with ⟨c, ε₁, ε₂, hR, hk, rfl⟩
    exact ⟨c, ε₁, ε₂, hRS _ _ _ hR, ih hk, rfl⟩

theorem reflTransGen_mono {R S : QRel Ω A A} (hRS : ∀ a ε b, R a ε b → S a ε b)
    {a b : A} {ε : Ω} (h : reflTransGen R a ε b) : reflTransGen S a ε b := by
  rcases h with ⟨n, hn⟩
  exact ⟨n, pow_mono hRS hn⟩

theorem pow_rev_comm {Ω : Type u} [CommMonoid Ω] {R : QRel Ω A A} {n : ℕ} {a b : A} {ε : Ω}
    (h : pow R n a ε b) : pow (rev R) n b ε a := by
  induction n generalizing a ε with
  | zero =>
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases h with ⟨c, ε₁, ε₂, hR, hk, rfl⟩
    rw [mul_comm]
    exact pow_succ_right_iff.mpr ⟨c, ε₂, ε₁, ih hk, hR, rfl⟩

theorem reflTransGen_rev_comm {Ω : Type u} [CommMonoid Ω] {R : QRel Ω A A} {a b : A} {ε : Ω}
    (h : reflTransGen R a ε b) : reflTransGen (rev R) b ε a := by
  rcases h with ⟨n, hn⟩
  exact ⟨n, pow_rev_comm hn⟩

theorem pow_symm_comm {Ω : Type u} [CommMonoid Ω] {R : QRel Ω A A}
    (hsym : ∀ a ε b, R a ε b → R b ε a) {n : ℕ} {a b : A} {ε : Ω}
    (h : pow R n a ε b) : pow R n b ε a :=
  pow_mono (fun _ _ _ hr ↦ hsym _ _ _ hr) (pow_rev_comm h)

theorem reflTransGen_symm_comm {Ω : Type u} [CommMonoid Ω] {R : QRel Ω A A}
    (hsym : ∀ a ε b, R a ε b → R b ε a) {a b : A} {ε : Ω}
    (h : reflTransGen R a ε b) : reflTransGen R b ε a := by
  rcases h with ⟨n, hn⟩
  exact ⟨n, pow_symm_comm hsym hn⟩

end Operations

end QRel

/-! ### Quantale Homomorphisms, CBEs, and Grade Maps (`def:hom`, `main.tex:308-333`) -/

/-- A quantale homomorphism (`def:hom`, `main.tex:308-314`): a map preserving the tensor unit,
tensor multiplication, and all joins (hence monotone). -/
@[ext]
structure QuantaleHom (Ω : Type u) (Θ : Type v)
    [Monoid Ω] [CompleteLattice Ω] [IsQuantale Ω]
    [Monoid Θ] [CompleteLattice Θ] [IsQuantale Θ] where
  /-- The underlying function. -/
  toFun : Ω → Θ
  /-- Preserves the tensor unit `1`. -/
  map_one' : toFun 1 = 1
  /-- Preserves the tensor multiplication `*`. -/
  map_mul' : ∀ a b : Ω, toFun (a * b) = toFun a * toFun b
  /-- Preserves arbitrary suprema. -/
  map_sSup' : ∀ s : Set Ω, toFun (sSup s) = sSup (toFun '' s)

instance {Ω : Type u} {Θ : Type v}
    [Monoid Ω] [CompleteLattice Ω] [IsQuantale Ω]
    [Monoid Θ] [CompleteLattice Θ] [IsQuantale Θ] :
    FunLike (QuantaleHom Ω Θ) Ω Θ where
  coe := QuantaleHom.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace QuantaleHom

/-- Identity quantale homomorphism. -/
def id (Ω : Type u) [Monoid Ω] [CompleteLattice Ω] [IsQuantale Ω] : QuantaleHom Ω Ω where
  toFun := _root_.id
  map_one' := rfl
  map_mul' _ _ := rfl
  map_sSup' s := by rw [Set.image_id]; rfl

section Ops

variable {Ω : Type u} {Θ : Type v} {Ξ : Type w}
variable [Monoid Ω] [CompleteLattice Ω] [IsQuantale Ω]
variable [Monoid Θ] [CompleteLattice Θ] [IsQuantale Θ]
variable [Monoid Ξ] [CompleteLattice Ξ] [IsQuantale Ξ]

@[simp]
theorem map_one (h : QuantaleHom Ω Θ) : h 1 = 1 := h.map_one'

@[simp]
theorem map_mul (h : QuantaleHom Ω Θ) (a b : Ω) : h (a * b) = h a * h b := h.map_mul' a b

theorem map_sSup (h : QuantaleHom Ω Θ) (s : Set Ω) : h (sSup s) = sSup (h '' s) := h.map_sSup' s

theorem map_sup (h : QuantaleHom Ω Θ) (a b : Ω) : h (a ⊔ b) = h a ⊔ h b := by
  have := h.map_sSup {a, b}
  simpa only [sSup_pair, Set.image_pair] using this

theorem monotone (h : QuantaleHom Ω Θ) : Monotone h := by
  intro a b hab
  have h1 : h (a ⊔ b) = h b := by rw [sup_eq_right.mpr hab]
  rw [h.map_sup] at h1
  exact le_sup_left.trans_eq h1

@[simp]
theorem map_bot (h : QuantaleHom Ω Θ) : h ⊥ = ⊥ := by
  have := h.map_sSup ∅
  simpa only [sSup_empty, Set.image_empty] using this

@[simp]
theorem id_apply (x : Ω) : QuantaleHom.id Ω x = x := by rfl

/-- Composition of quantale homomorphisms. -/
def comp (g : QuantaleHom Θ Ξ) (f : QuantaleHom Ω Θ) : QuantaleHom Ω Ξ where
  toFun x := g (f x)
  map_one' := by simp only [map_one]
  map_mul' a b := by simp only [map_mul]
  map_sSup' s := by
    rw [f.map_sSup s, g.map_sSup (f '' s), Set.image_image]

end Ops

end QuantaleHom

/-- A change-of-base endofunctor (CBE) on a quantale `Ω` (`main.tex:316-332`): an endomap
preserving `1`, `*`, and all *nonempty* suprema. Every `QuantaleHom Ω Ω` coerces to a `CBE Ω`,
and the constant map `κ★` (`CBE.constOne`) is also a `CBE Ω`. -/
@[ext]
structure CBE (Ω : Type u) [Monoid Ω] [CompleteLattice Ω] [IsQuantale Ω] where
  /-- The underlying function. -/
  toFun : Ω → Ω
  /-- Preserves the tensor unit `1`. -/
  map_one' : toFun 1 = 1
  /-- Preserves tensor multiplication `*`. -/
  map_mul' : ∀ a b : Ω, toFun (a * b) = toFun a * toFun b
  /-- Preserves all nonempty suprema. -/
  map_sSup' : ∀ s : Set Ω, s.Nonempty → toFun (sSup s) = sSup (toFun '' s)

instance {Ω : Type u} [Monoid Ω] [CompleteLattice Ω] [IsQuantale Ω] :
    FunLike (CBE Ω) Ω Ω where
  coe := CBE.toFun
  coe_injective f g h := by cases f; cases g; congr

namespace CBE

/-- The identity CBE `𝟙` (`main.tex:319`). -/
def id (Ω : Type u) [Monoid Ω] [CompleteLattice Ω] [IsQuantale Ω] : CBE Ω where
  toFun := _root_.id
  map_one' := rfl
  map_mul' _ _ := rfl
  map_sSup' s _ := by rw [Set.image_id]; rfl

/-- The constant CBE `κ★` mapping every element to `1` (`main.tex:329`). -/
def constOne (Ω : Type u) [Monoid Ω] [CompleteLattice Ω] [IsQuantale Ω] : CBE Ω where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (mul_one (1 : Ω)).symm
  map_sSup' s hs := by
    have himg : (fun _ : Ω ↦ (1 : Ω)) '' s = {1} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; rcases hs with ⟨x, hx⟩; exact ⟨x, hx, rfl⟩
    rw [himg, sSup_singleton]

section Ops

variable {Ω : Type u} [Monoid Ω] [CompleteLattice Ω] [IsQuantale Ω]

@[simp]
theorem map_one (φ : CBE Ω) : φ 1 = 1 := φ.map_one'

@[simp]
theorem map_mul (φ : CBE Ω) (a b : Ω) : φ (a * b) = φ a * φ b := φ.map_mul' a b

theorem map_sSup (φ : CBE Ω) {s : Set Ω} (hs : s.Nonempty) : φ (sSup s) = sSup (φ '' s) :=
  φ.map_sSup' s hs

theorem map_sup (φ : CBE Ω) (a b : Ω) : φ (a ⊔ b) = φ a ⊔ φ b := by
  have h := φ.map_sSup (s := {a, b}) ⟨a, Set.mem_insert a {b}⟩
  simpa only [sSup_pair, Set.image_pair] using h

theorem monotone (φ : CBE Ω) : Monotone φ := by
  intro a b hab
  have h1 : φ (a ⊔ b) = φ b := by rw [sup_eq_right.mpr hab]
  rw [φ.map_sup] at h1
  exact le_sup_left.trans_eq h1

theorem map_sup' (φ : CBE Ω) {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → Ω) :
    φ (s.sup' hs f) = s.sup' hs (fun i ↦ φ (f i)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp only [Finset.sup'_singleton]
  | cons x t hx ht ih =>
    rw [Finset.sup'_cons ht, Finset.sup'_cons ht, φ.map_sup, ih]

/-- Every full quantale endomorphism is a CBE. -/
def ofQuantaleHom (h : QuantaleHom Ω Ω) : CBE Ω where
  toFun := h
  map_one' := h.map_one
  map_mul' := h.map_mul
  map_sSup' s _ := h.map_sSup s

@[simp]
theorem ofQuantaleHom_apply (h : QuantaleHom Ω Ω) (x : Ω) : ofQuantaleHom h x = h x := by rfl

@[simp]
theorem id_apply (x : Ω) : CBE.id Ω x = x := by rfl

@[simp]
theorem constOne_apply (x : Ω) : CBE.constOne Ω x = 1 := by rfl

/-- Composition `φ ∘ ψ` of CBEs (`main.tex:316`). -/
def comp (φ ψ : CBE Ω) : CBE Ω where
  toFun x := φ (ψ x)
  map_one' := by simp only [map_one]
  map_mul' a b := by simp only [map_mul]
  map_sSup' s hs := by
    rw [ψ.map_sSup hs, φ.map_sSup (hs.image ψ), Set.image_image]

@[simp]
theorem comp_apply (φ ψ : CBE Ω) (x : Ω) : (φ.comp ψ) x = φ (ψ x) := by rfl

@[simp]
theorem id_comp (φ : CBE Ω) : (CBE.id Ω).comp φ = φ := by
  ext x; exact id_apply (φ x)

@[simp]
theorem comp_id (φ : CBE Ω) : φ.comp (CBE.id Ω) = φ := by
  ext x; exact congrArg φ (id_apply x)

theorem comp_assoc (φ ψ χ : CBE Ω) : (φ.comp ψ).comp χ = φ.comp (ψ.comp χ) := by
  ext x; rfl

/-- View a CBE as a monoid endomorphism `Ω →* Ω`. -/
def toMonoidHom (φ : CBE Ω) : Ω →* Ω where
  toFun := φ
  map_one' := φ.map_one
  map_mul' := φ.map_mul

@[simp]
theorem toMonoidHom_apply (φ : CBE Ω) (x : Ω) : φ.toMonoidHom x = φ x := by rfl

@[simp]
theorem toMonoidHom_id : (CBE.id Ω).toMonoidHom = MonoidHom.id Ω := by
  ext x; rfl

@[simp]
theorem toMonoidHom_constOne : (CBE.constOne Ω).toMonoidHom = 1 := by
  ext x; rfl

@[simp]
theorem toMonoidHom_comp (φ ψ : CBE Ω) :
    (φ.comp ψ).toMonoidHom = φ.toMonoidHom.comp ψ.toMonoidHom := by
  ext x; rfl

/-- Pointwise order on CBEs (`main.tex:324`). -/
instance instLE : LE (CBE Ω) where
  le φ ψ := ∀ x : Ω, φ x ≤ ψ x

theorem le_iff {φ ψ : CBE Ω} : φ ≤ ψ ↔ ∀ x : Ω, φ x ≤ ψ x := by rfl

end Ops

end CBE

/-- Pointwise tensor of monoid endomorphisms on a commutative quantale distributes over
composition on both sides (`main.tex:322-327`, used for variable grades `∂_x(t)`). -/
theorem monoidHom_comp_mul {Ω : Type u} [CommMonoid Ω] (f g h : Ω →* Ω) :
    f.comp (g * h) = f.comp g * f.comp h := by
  ext x
  simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, map_mul]

/-- Pointwise tensor distributes on the right of composition for monoid endomorphisms. -/
theorem monoidHom_mul_comp {Ω : Type u} [CommMonoid Ω] (f g h : Ω →* Ω) :
    (f * g).comp h = f.comp h * g.comp h := by
  ext x
  simp only [MonoidHom.comp_apply, MonoidHom.mul_apply]

/-- Pointwise tensor of a finite product of monoid endomorphisms distributes through
composition on the left. -/
theorem monoidHom_comp_finset_prod {Ω : Type u} [CommMonoid Ω] {ι : Type*}
    (s : Finset ι) (f : Ω →* Ω) (g : ι → (Ω →* Ω)) :
    f.comp (∏ i ∈ s, g i) = ∏ i ∈ s, f.comp (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp only [Finset.prod_empty, MonoidHom.comp_apply, MonoidHom.one_apply, map_one]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, monoidHom_comp_mul, ih]

/-- Pointwise tensor of a finite product of monoid endomorphisms distributes through
composition on the right. -/
theorem monoidHom_finset_prod_comp {Ω : Type u} [CommMonoid Ω] {ι : Type*}
    (s : Finset ι) (f : ι → (Ω →* Ω)) (g : Ω →* Ω) :
    (∏ i ∈ s, f i).comp g = ∏ i ∈ s, (f i).comp g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp only [Finset.prod_empty, MonoidHom.comp_apply, MonoidHom.one_apply]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, monoidHom_mul_comp, ih]

/-! ### Concrete Lawverean Quantales (`Table 1`, `main.tex:249-268`) -/

/-- The Boolean quantale `𝔹 = ({false, true}, ≤, ∧, true)` (Table 1, `main.tex:257-265`). -/
@[ext]
structure BooleanQuantale where
  /-- Underlying Boolean value. -/
  val : Bool
deriving DecidableEq

namespace BooleanQuantale

noncomputable instance instCompleteLattice : CompleteLattice BooleanQuantale where
  le a b := a.val ≤ b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  le_antisymm a b h1 h2 := BooleanQuantale.ext (le_antisymm h1 h2)
  sup a b := ⟨a.val || b.val⟩
  le_sup_left a b := by cases a.val <;> cases b.val <;> decide
  le_sup_right a b := by cases a.val <;> cases b.val <;> decide
  sup_le a b c h1 h2 := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    change a ≤ c at h1; change b ≤ c at h2; change (a || b) ≤ c
    cases a <;> cases b <;> cases c <;> simp_all
  inf a b := ⟨a.val && b.val⟩
  inf_le_left a b := by cases a.val <;> cases b.val <;> decide
  inf_le_right a b := by cases a.val <;> cases b.val <;> decide
  le_inf a b c h1 h2 := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    change a ≤ b at h1; change a ≤ c at h2; change a ≤ (b && c)
    cases a <;> cases b <;> cases c <;> simp_all
  top := ⟨true⟩
  le_top a := by cases a.val <;> decide
  bot := ⟨false⟩
  bot_le a := by cases a.val <;> decide
  sSup s := ⟨by classical exact decide (⟨true⟩ ∈ s)⟩
  isLUB_sSup s := by
    classical
    constructor
    · intro x hx
      change x.val ≤ decide (⟨true⟩ ∈ s)
      cases hxv : x.val
      · exact Bool.false_le _
      · have hmem : ⟨true⟩ ∈ s := by
          have : x = ⟨true⟩ := BooleanQuantale.ext hxv
          rwa [← this]
        simp only [hmem, decide_true, le_refl]
    · intro x hx
      change decide (⟨true⟩ ∈ s) ≤ x.val
      by_cases hmem : ⟨true⟩ ∈ s
      · simp only [hmem, decide_true]
        exact hx hmem
      · simp only [hmem, decide_false, Bool.false_le]
  sInf s := ⟨by classical exact decide (⟨false⟩ ∉ s)⟩
  isGLB_sInf s := by
    classical
    constructor
    · intro x hx
      change decide (⟨false⟩ ∉ s) ≤ x.val
      cases hxv : x.val
      · have hmem : ⟨false⟩ ∈ s := by
          have : x = ⟨false⟩ := BooleanQuantale.ext hxv
          rwa [← this]
        simp only [hmem, not_true_eq_false, decide_false, le_refl]
      · exact Bool.le_true _
    · intro x hx
      change x.val ≤ decide (⟨false⟩ ∉ s)
      by_cases hmem : ⟨false⟩ ∈ s
      · simp only [hmem, not_true_eq_false, decide_false]
        exact hx hmem
      · simp only [hmem, not_false_eq_true, decide_true, Bool.le_true]

instance instCommMonoid : CommMonoid BooleanQuantale where
  mul a b := ⟨a.val && b.val⟩
  one := ⟨true⟩
  mul_assoc a b c := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
    cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by rcases a with ⟨a⟩; cases a <;> rfl
  mul_one a := by rcases a with ⟨a⟩; cases a <;> rfl
  mul_comm a b := by rcases a with ⟨a⟩; rcases b with ⟨b⟩; cases a <;> cases b <;> rfl

instance instIsQuantale : IsQuantale BooleanQuantale where
  mul_sSup_distrib x s := by
    classical
    apply le_antisymm
    · rcases x with ⟨xv⟩
      cases xv
      · exact bot_le
      · by_cases hmem : (⟨true⟩ : BooleanQuantale) ∈ s
        · have htrue : (⟨true⟩ : BooleanQuantale) ≤ ⨆ y ∈ s, (⟨true⟩ : BooleanQuantale) * y :=
            le_iSup₂_of_le (⟨true⟩ : BooleanQuantale) hmem (le_refl _)
          exact le_trans le_top htrue
        · have hsbot : sSup s = (⟨false⟩ : BooleanQuantale) := by
            apply BooleanQuantale.ext
            change decide ((⟨true⟩ : BooleanQuantale) ∈ s) = false
            simp only [hmem, decide_false]
          rw [hsbot]
          exact bot_le
    · refine iSup₂_le fun y hy ↦ ?_
      have hy' : y.val ≤ (sSup s).val := le_sSup hy
      change (x.val && y.val) ≤ (x.val && (sSup s).val)
      cases x.val <;> cases hy1 : y.val <;> cases hs1 : (sSup s).val
      all_goals first | decide | (rw [hy1, hs1] at hy'; exact absurd hy' (by decide))
  sSup_mul_distrib s y := by
    classical
    rw [mul_comm]
    have h1 : y * sSup s = ⨆ x ∈ s, y * x := by
      apply le_antisymm
      · rcases y with ⟨yv⟩
        cases yv
        · exact bot_le
        · by_cases hmem : (⟨true⟩ : BooleanQuantale) ∈ s
          · exact le_trans le_top
              (le_iSup₂_of_le (⟨true⟩ : BooleanQuantale) hmem (le_refl _))
          · have hsbot : sSup s = (⟨false⟩ : BooleanQuantale) := by
              apply BooleanQuantale.ext
              change decide ((⟨true⟩ : BooleanQuantale) ∈ s) = false
              simp only [hmem, decide_false]
            rw [hsbot]
            exact bot_le
      · refine iSup₂_le fun x hx ↦ ?_
        have hx' : x.val ≤ (sSup s).val := le_sSup hx
        change (y.val && x.val) ≤ (y.val && (sSup s).val)
        cases y.val <;> cases hx1 : x.val <;> cases hs1 : (sSup s).val
        all_goals first | decide | (rw [hx1, hs1] at hx'; exact absurd hx' (by decide))
    rw [h1]
    congr 1; funext x; congr 1; funext _; exact mul_comm y x

instance instIsLawvereanQuantale : IsLawvereanQuantale BooleanQuantale where
  one_eq_top := rfl
  one_ne_bot := by decide
  eq_bot_or_eq_bot_of_mul_eq_bot a b h := by
    rcases a with ⟨a⟩; rcases b with ⟨b⟩
    cases a <;> cases b
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      have hv : (true && true) = false := congrArg BooleanQuantale.val h
      exact Bool.noConfusion hv

/-- The order on `BooleanQuantale` is total. -/
theorem total_le (a b : BooleanQuantale) : a ≤ b ∨ b ≤ a := by
  change a.val ≤ b.val ∨ b.val ≤ a.val
  cases a.val <;> cases b.val <;> simp

end BooleanQuantale

/-- The Lawvere quantale `𝕃 = ([0, ∞], ≥, +, 0)` (Table 1, `main.tex:257-265`), represented via
extended nonnegative reals `ENNReal` with reversed order. -/
@[ext]
structure LawvereQuantale where
  /-- Underlying distance in `[0, ∞]`. -/
  val : ENNReal

namespace LawvereQuantale

/-- Coercion constructor from `ENNReal` to `LawvereQuantale`. -/
def ofENNReal (x : ENNReal) : LawvereQuantale := ⟨x⟩

@[simp]
theorem ofENNReal_val (x : ENNReal) : (ofENNReal x).val = x := by rfl

noncomputable instance instCompleteLattice : CompleteLattice LawvereQuantale where
  le a b := b.val ≤ a.val
  le_refl a := le_refl a.val
  le_trans _ _ _ h1 h2 := le_trans h2 h1
  le_antisymm a b h1 h2 := LawvereQuantale.ext (le_antisymm h2 h1)
  sup a b := ⟨a.val ⊓ b.val⟩
  le_sup_left _ _ := inf_le_left
  le_sup_right _ _ := inf_le_right
  sup_le _ _ _ h1 h2 := le_inf h1 h2
  inf a b := ⟨a.val ⊔ b.val⟩
  inf_le_left _ _ := le_sup_left
  inf_le_right _ _ := le_sup_right
  le_inf _ _ _ h1 h2 := sup_le h1 h2
  top := ⟨0⟩
  le_top _ := zero_le
  bot := ⟨⊤⟩
  bot_le _ := le_top
  sSup s := ⟨sInf (LawvereQuantale.val '' s)⟩
  isLUB_sSup s := by
    constructor
    · intro x hx
      change sInf (LawvereQuantale.val '' s) ≤ x.val
      exact sInf_le ⟨x, hx, rfl⟩
    · intro x hx
      change x.val ≤ sInf (LawvereQuantale.val '' s)
      refine le_sInf ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hx hy
  sInf s := ⟨sSup (LawvereQuantale.val '' s)⟩
  isGLB_sInf s := by
    constructor
    · intro x hx
      change x.val ≤ sSup (LawvereQuantale.val '' s)
      exact le_sSup ⟨x, hx, rfl⟩
    · intro x hx
      change sSup (LawvereQuantale.val '' s) ≤ x.val
      refine sSup_le ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hx hy

@[simp]
theorem le_iff {a b : LawvereQuantale} : a ≤ b ↔ b.val ≤ a.val := by rfl

@[simp]
theorem top_val : (⊤ : LawvereQuantale).val = 0 := by rfl

@[simp]
theorem bot_val : (⊥ : LawvereQuantale).val = ⊤ := by rfl

@[simp]
theorem sup_val (a b : LawvereQuantale) : (a ⊔ b).val = a.val ⊓ b.val := by rfl

@[simp]
theorem inf_val (a b : LawvereQuantale) : (a ⊓ b).val = a.val ⊔ b.val := by rfl

instance instCommMonoid : CommMonoid LawvereQuantale where
  mul a b := ⟨a.val + b.val⟩
  one := ⟨0⟩
  mul_assoc a b c := LawvereQuantale.ext (add_assoc a.val b.val c.val)
  one_mul a := LawvereQuantale.ext (zero_add a.val)
  mul_one a := LawvereQuantale.ext (add_zero a.val)
  mul_comm a b := LawvereQuantale.ext (add_comm a.val b.val)

@[simp]
theorem one_val : (1 : LawvereQuantale).val = 0 := by rfl

@[simp]
theorem mul_val (a b : LawvereQuantale) : (a * b).val = a.val + b.val := by rfl

private theorem val_sSup (s : Set LawvereQuantale) :
    (sSup s).val = sInf (LawvereQuantale.val '' s) := rfl

private theorem val_iSup {ι : Sort*} (f : ι → LawvereQuantale) :
    (⨆ i, f i).val = ⨅ i, (f i).val := by
  rw [iSup, val_sSup, ← Set.range_comp, iInf]
  rfl

private theorem mul_sSup_aux (x : LawvereQuantale) (s : Set LawvereQuantale) :
    x * sSup s = ⨆ y ∈ s, x * y := by
  apply LawvereQuantale.ext
  rw [mul_val, val_sSup, val_iSup]
  simp_rw [val_iSup]
  apply le_antisymm
  · refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
    exact add_le_add_right (sInf_le (Set.mem_image_of_mem _ hy)) x.val
  · rw [← tsub_le_iff_left]
    refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [tsub_le_iff_left]
    exact iInf₂_le y hy

instance instIsQuantale : IsQuantale LawvereQuantale where
  mul_sSup_distrib := mul_sSup_aux
  sSup_mul_distrib s y := by
    rw [mul_comm, mul_sSup_aux]
    congr 1; funext x; congr 1; funext _; exact mul_comm y x

instance instIsLawvereanQuantale : IsLawvereanQuantale LawvereQuantale where
  one_eq_top := rfl
  one_ne_bot := by
    intro h
    have h0 : (0 : ENNReal) = ⊤ := congrArg LawvereQuantale.val h
    exact ENNReal.zero_ne_top h0
  eq_bot_or_eq_bot_of_mul_eq_bot a b h := by
    have hab : a.val + b.val = ⊤ := congrArg LawvereQuantale.val h
    rcases ENNReal.add_eq_top.mp hab with ha | hb
    · exact Or.inl (LawvereQuantale.ext ha)
    · exact Or.inr (LawvereQuantale.ext hb)

/-- The order on `LawvereQuantale` is total. -/
theorem total_le (a b : LawvereQuantale) : a ≤ b ∨ b ≤ a := by
  simp only [le_iff]
  exact le_total b.val a.val

/-- Multiplication by a nonnegative real constant `c : NNReal` on `LawvereQuantale` is a CBE
(`main.tex:318-320`). For `c = 0`, this is `κ★`; for `c > 0`, it also preserves `⊥`. -/
noncomputable def scaleCBE (c : NNReal) : CBE LawvereQuantale where
  toFun a := if c = 0 then 1 else ⟨(c : ENNReal) * a.val⟩
  map_one' := by
    split_ifs with hc
    · rfl
    · exact LawvereQuantale.ext (mul_zero _)
  map_mul' a b := by
    split_ifs with hc
    · exact (mul_one (1 : LawvereQuantale)).symm
    · exact LawvereQuantale.ext (mul_add _ _ _)
  map_sSup' s hs := by
    split_ifs with hc
    · exact (CBE.constOne LawvereQuantale).map_sSup hs
    · apply LawvereQuantale.ext
      rw [val_sSup, val_sSup]
      have hc0 : (c : ENNReal) ≠ 0 := by exact_mod_cast hc
      have hctop : (c : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
      let f : LawvereQuantale → LawvereQuantale := fun a ↦ ⟨(c : ENNReal) * a.val⟩
      change (c : ENNReal) * sInf (LawvereQuantale.val '' s) =
        sInf (LawvereQuantale.val '' (f '' s))
      apply le_antisymm
      · refine le_sInf ?_
        rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact mul_le_mul_right (sInf_le (Set.mem_image_of_mem _ ha)) (c : ENNReal)
      · have hle : (c : ENNReal)⁻¹ * sInf (LawvereQuantale.val '' (f '' s)) ≤
            sInf (LawvereQuantale.val '' s) := by
          refine le_sInf ?_
          rintro _ ⟨a, ha, rfl⟩
          have hfa : sInf (LawvereQuantale.val '' (f '' s)) ≤ (c : ENNReal) * a.val :=
            sInf_le ⟨f a, ⟨a, ha, rfl⟩, rfl⟩
          calc (c : ENNReal)⁻¹ * sInf (LawvereQuantale.val '' (f '' s))
              ≤ (c : ENNReal)⁻¹ * ((c : ENNReal) * a.val) := mul_le_mul_right hfa _
            _ = ((c : ENNReal)⁻¹ * (c : ENNReal)) * a.val := (mul_assoc _ _ _).symm
            _ = 1 * a.val := by rw [ENNReal.inv_mul_cancel hc0 hctop]
            _ = a.val := one_mul _
        calc sInf (LawvereQuantale.val '' (f '' s))
            = 1 * sInf (LawvereQuantale.val '' (f '' s)) := (one_mul _).symm
          _ = ((c : ENNReal) * (c : ENNReal)⁻¹) * sInf (LawvereQuantale.val '' (f '' s)) := by
              rw [ENNReal.mul_inv_cancel hc0 hctop]
          _ = (c : ENNReal) * ((c : ENNReal)⁻¹ * sInf (LawvereQuantale.val '' (f '' s))) :=
              mul_assoc _ _ _
          _ ≤ (c : ENNReal) * sInf (LawvereQuantale.val '' s) := mul_le_mul_right hle _

theorem scaleCBE_pos_apply {c : NNReal} (hc : c ≠ 0) (a : LawvereQuantale) :
    scaleCBE c a = ⟨(c : ENNReal) * a.val⟩ := by
  change (if c = 0 then (1 : LawvereQuantale) else ⟨(c : ENNReal) * a.val⟩) = _
  simp only [hc, ↓reduceIte]

end LawvereQuantale

/-- The strong Lawvere quantale `𝕃^max = ([0, ∞], ≥, max, 0)` (Table 1, `main.tex:257-265`). -/
@[ext]
structure StrongLawvereQuantale where
  /-- Underlying ultrametric distance in `[0, ∞]`. -/
  val : ENNReal

namespace StrongLawvereQuantale

noncomputable instance instCompleteLattice : CompleteLattice StrongLawvereQuantale where
  le a b := b.val ≤ a.val
  le_refl a := le_refl a.val
  le_trans _ _ _ h1 h2 := le_trans h2 h1
  le_antisymm a b h1 h2 := StrongLawvereQuantale.ext (le_antisymm h2 h1)
  sup a b := ⟨a.val ⊓ b.val⟩
  le_sup_left _ _ := inf_le_left
  le_sup_right _ _ := inf_le_right
  sup_le _ _ _ h1 h2 := le_inf h1 h2
  inf a b := ⟨a.val ⊔ b.val⟩
  inf_le_left _ _ := le_sup_left
  inf_le_right _ _ := le_sup_right
  le_inf _ _ _ h1 h2 := sup_le h1 h2
  top := ⟨0⟩
  le_top _ := zero_le
  bot := ⟨⊤⟩
  bot_le _ := le_top
  sSup s := ⟨sInf (StrongLawvereQuantale.val '' s)⟩
  isLUB_sSup s := by
    constructor
    · intro x hx
      change sInf (StrongLawvereQuantale.val '' s) ≤ x.val
      exact sInf_le ⟨x, hx, rfl⟩
    · intro x hx
      change x.val ≤ sInf (StrongLawvereQuantale.val '' s)
      refine le_sInf ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hx hy
  sInf s := ⟨sSup (StrongLawvereQuantale.val '' s)⟩
  isGLB_sInf s := by
    constructor
    · intro x hx
      change x.val ≤ sSup (StrongLawvereQuantale.val '' s)
      exact le_sSup ⟨x, hx, rfl⟩
    · intro x hx
      change sSup (StrongLawvereQuantale.val '' s) ≤ x.val
      refine sSup_le ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hx hy

instance instCommMonoid : CommMonoid StrongLawvereQuantale where
  mul a b := ⟨a.val ⊔ b.val⟩
  one := ⟨0⟩
  mul_assoc a b c := StrongLawvereQuantale.ext (sup_assoc a.val b.val c.val)
  one_mul a := StrongLawvereQuantale.ext (bot_sup_eq a.val)
  mul_one a := StrongLawvereQuantale.ext (sup_bot_eq a.val)
  mul_comm a b := StrongLawvereQuantale.ext (sup_comm a.val b.val)

private theorem val_sSup (s : Set StrongLawvereQuantale) :
    (sSup s).val = sInf (StrongLawvereQuantale.val '' s) := rfl

private theorem val_iSup {ι : Sort*} (f : ι → StrongLawvereQuantale) :
    (⨆ i, f i).val = ⨅ i, (f i).val := by
  rw [iSup, val_sSup, ← Set.range_comp, iInf]
  rfl

private theorem mul_sSup_aux (x : StrongLawvereQuantale) (s : Set StrongLawvereQuantale) :
    x * sSup s = ⨆ y ∈ s, x * y := by
  apply StrongLawvereQuantale.ext
  change x.val ⊔ sInf (StrongLawvereQuantale.val '' s) = (⨆ y ∈ s, x * y).val
  rw [val_iSup]
  simp_rw [val_iSup]
  apply le_antisymm
  · refine le_iInf fun y ↦ le_iInf fun hy ↦ ?_
    exact sup_le_sup_left (sInf_le (Set.mem_image_of_mem _ hy)) x.val
  · set m := ⨅ y ∈ s, (x * y).val
    by_cases hmx : m ≤ x.val
    · exact le_trans hmx le_sup_left
    · refine le_trans ?_ le_sup_right
      refine le_sInf ?_
      rintro _ ⟨y, hy, rfl⟩
      have hmy : m ≤ x.val ⊔ y.val := iInf₂_le y hy
      rcases le_total x.val y.val with hxy | hyx
      · rwa [sup_eq_right.mpr hxy] at hmy
      · rw [sup_eq_left.mpr hyx] at hmy
        exact absurd hmy hmx

instance instIsQuantale : IsQuantale StrongLawvereQuantale where
  mul_sSup_distrib := mul_sSup_aux
  sSup_mul_distrib s y := by
    rw [mul_comm, mul_sSup_aux]
    congr 1; funext x; congr 1; funext _; exact mul_comm y x

instance instIsLawvereanQuantale : IsLawvereanQuantale StrongLawvereQuantale where
  one_eq_top := rfl
  one_ne_bot := by
    intro h
    exact ENNReal.zero_ne_top (congrArg StrongLawvereQuantale.val h)
  eq_bot_or_eq_bot_of_mul_eq_bot a b h := by
    have hab : a.val ⊔ b.val = ⊤ := congrArg StrongLawvereQuantale.val h
    rcases le_total a.val b.val with hle | hle
    · rw [sup_eq_right.mpr hle] at hab
      exact Or.inr (StrongLawvereQuantale.ext hab)
    · rw [sup_eq_left.mpr hle] at hab
      exact Or.inl (StrongLawvereQuantale.ext hab)

end StrongLawvereQuantale

/-! ### Formalization Note Witnesses for Section 2.1 (`κ★` and Pointwise Tensor) -/

/-- Formalization note witness (`main.tex:312, 329`): in any nontrivial quantale (`1 ≠ ⊥`),
the constant map `κ★` does not preserve the empty join `sSup ∅ = ⊥`, so it is a nonempty-join
CBE rather than a full-join `QuantaleHom`. -/
theorem constOne_not_full_sSup {Ω : Type u} [CommMonoid Ω] [CompleteLattice Ω] [IsQuantale Ω]
    [IsLawvereanQuantale Ω] :
    ¬ (∃ h : QuantaleHom Ω Ω, ∀ x : Ω, h x = 1) := by
  rintro ⟨h, hconst⟩
  have h1 : h ⊥ = 1 := hconst ⊥
  rw [h.map_bot] at h1
  exact IsLawvereanQuantale.one_ne_bot h1.symm

/-- Five-element Lawverean quantale `M₂ ⊕ ⊥` (the diamond lattice `{mid, left, right, top}` with
a new cointegral bottom `bot`), demonstrating that pointwise tensor of two full-join quantale
endomorphisms need not preserve binary joins (`main.tex:321-327`). -/
inductive DiamondQuantale : Type
  | bot
  | mid
  | left
  | right
  | top
deriving DecidableEq

namespace DiamondQuantale

/-- Boolean order on `DiamondQuantale`. -/
@[expose] def ble : DiamondQuantale → DiamondQuantale → Bool
  | .bot, _ => true
  | .mid, .bot => false
  | .mid, _ => true
  | .left, .left | .left, .top => true
  | .left, _ => false
  | .right, .right | .right, .top => true
  | .right, _ => false
  | .top, .top => true
  | .top, _ => false

/-- Binary join on `DiamondQuantale`. -/
@[expose] def bsup : DiamondQuantale → DiamondQuantale → DiamondQuantale
  | .bot, x | x, .bot => x
  | .mid, x | x, .mid => x
  | .left, .left => .left
  | .right, .right => .right
  | .left, .right | .right, .left => .top
  | .top, _ | _, .top => .top

/-- Binary meet (and tensor) on `DiamondQuantale`. -/
@[expose] def binf : DiamondQuantale → DiamondQuantale → DiamondQuantale
  | .top, x | x, .top => x
  | .left, .left => .left
  | .right, .right => .right
  | .left, .right | .right, .left => .mid
  | .mid, .bot | .bot, .mid => .bot
  | .mid, _ | _, .mid => .mid
  | .bot, _ | _, .bot => .bot

/-- Supremum of a set in `DiamondQuantale`. -/
noncomputable def setSup (s : Set DiamondQuantale) : DiamondQuantale := by
  classical
  exact if DiamondQuantale.top ∈ s ∨ (DiamondQuantale.left ∈ s ∧ DiamondQuantale.right ∈ s)
    then .top
    else if DiamondQuantale.left ∈ s then .left
    else if DiamondQuantale.right ∈ s then .right
    else if DiamondQuantale.mid ∈ s then .mid
    else .bot

/-- Infimum of a set in `DiamondQuantale`. -/
noncomputable def setInf (s : Set DiamondQuantale) : DiamondQuantale := by
  classical
  exact if DiamondQuantale.bot ∈ s then .bot
    else if DiamondQuantale.mid ∈ s ∨ (DiamondQuantale.left ∈ s ∧ DiamondQuantale.right ∈ s)
    then .mid
    else if DiamondQuantale.left ∈ s then .left
    else if DiamondQuantale.right ∈ s then .right
    else .top

noncomputable instance instCompleteLattice : CompleteLattice DiamondQuantale where
  le a b := ble a b = true
  le_refl a := by cases a <;> rfl
  le_trans a b c h1 h2 := by cases a <;> cases b <;> cases c <;> simp_all [ble]
  le_antisymm a b h1 h2 := by cases a <;> cases b <;> simp_all [ble]
  sup := bsup
  le_sup_left a b := by cases a <;> cases b <;> rfl
  le_sup_right a b := by cases a <;> cases b <;> rfl
  sup_le a b c h1 h2 := by cases a <;> cases b <;> cases c <;> simp_all [ble, bsup]
  inf := binf
  inf_le_left a b := by cases a <;> cases b <;> rfl
  inf_le_right a b := by cases a <;> cases b <;> rfl
  le_inf a b c h1 h2 := by cases a <;> cases b <;> cases c <;> simp_all [ble, binf]
  top := .top
  le_top a := by cases a <;> rfl
  bot := .bot
  bot_le a := by cases a <;> rfl
  sSup := setSup
  isLUB_sSup s := by
    classical
    constructor
    · intro x hx
      change ble x (setSup s) = true
      unfold setSup
      cases x <;> split_ifs <;> simp_all [ble]
    · intro u hu
      change ble (setSup s) u = true
      unfold setSup
      split_ifs with h1 h2 h3 h4
      · rcases h1 with ht | ⟨hl, hr⟩
        · exact hu ht
        · have hlu : ble .left u = true := hu hl
          have hru : ble .right u = true := hu hr
          cases u <;> simp_all [ble]
      · exact hu h2
      · exact hu h3
      · exact hu h4
      · cases u <;> rfl
  sInf := setInf
  isGLB_sInf s := by
    classical
    constructor
    · intro x hx
      change ble (setInf s) x = true
      unfold setInf
      cases x <;> split_ifs <;> simp_all [ble]
    · intro u hu
      change ble u (setInf s) = true
      unfold setInf
      split_ifs with h1 h2 h3 h4
      · exact hu h1
      · rcases h2 with hm | ⟨hl, hr⟩
        · exact hu hm
        · have hul : ble u .left = true := hu hl
          have hur : ble u .right = true := hu hr
          cases u <;> simp_all [ble]
      · exact hu h3
      · exact hu h4
      · cases u <;> rfl

instance instCommMonoid : CommMonoid DiamondQuantale where
  mul := binf
  one := .top
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

private theorem mul_sSup_aux (x : DiamondQuantale) (s : Set DiamondQuantale) :
    x * sSup s = ⨆ y ∈ s, x * y := by
  classical
  apply le_antisymm
  · change binf x (setSup s) ≤ ⨆ y ∈ s, x * y
    unfold setSup
    split_ifs with h1 h2 h3 h4
    · rcases h1 with ht | ⟨hl, hr⟩
      · exact le_iSup₂_of_le .top ht (le_refl _)
      · have hL : binf x .left ≤ ⨆ y ∈ s, x * y := le_iSup₂_of_le .left hl (le_refl _)
        have hR : binf x .right ≤ ⨆ y ∈ s, x * y := le_iSup₂_of_le .right hr (le_refl _)
        have hsup : bsup (binf x .left) (binf x .right) = binf x .top := by cases x <;> rfl
        rw [← hsup]
        exact sup_le hL hR
    · exact le_iSup₂_of_le .left h2 (le_refl _)
    · exact le_iSup₂_of_le .right h3 (le_refl _)
    · exact le_iSup₂_of_le .mid h4 (le_refl _)
    · have hxb : binf x .bot = .bot := by cases x <;> rfl
      rw [hxb]
      exact bot_le
  · refine iSup₂_le fun y hy ↦ ?_
    have hy' : ble y (sSup s) = true := le_sSup hy
    change ble (binf x y) (binf x (sSup s)) = true
    generalize sSup s = z at *
    cases x <;> cases y <;> cases z <;> simp_all [ble, binf]

instance instIsQuantale : IsQuantale DiamondQuantale where
  mul_sSup_distrib := mul_sSup_aux
  sSup_mul_distrib s y := by
    rw [mul_comm, mul_sSup_aux]
    congr 1; funext x; congr 1; funext _; exact mul_comm y x

instance instIsLawvereanQuantale : IsLawvereanQuantale DiamondQuantale where
  one_eq_top := rfl
  one_ne_bot := by decide
  eq_bot_or_eq_bot_of_mul_eq_bot a b h := by
    cases a <;> cases b <;>
      first | exact Or.inl rfl | exact Or.inr rfl | exact absurd h (by decide)

/-- The automorphism swapping `left` and `right` in `DiamondQuantale`. -/
def swapHom : QuantaleHom DiamondQuantale DiamondQuantale where
  toFun
    | .left => .right
    | .right => .left
    | x => x
  map_one' := rfl
  map_mul' a b := by cases a <;> cases b <;> rfl
  map_sSup' s := by
    classical
    let f : DiamondQuantale → DiamondQuantale := fun
      | .left => .right
      | .right => .left
      | x => x
    have hf_inv : ∀ x, f (f x) = x := by intro x; cases x <;> rfl
    have hf_mono : ∀ x y, x ≤ y → f x ≤ f y := by
      intro x y h
      change ble x y = true at h
      change ble (f x) (f y) = true
      cases x <;> cases y <;> simp_all [f, ble]
    apply le_antisymm
    · have h1 : sSup s ≤ f (sSup (f '' s)) := by
        refine sSup_le fun x hx ↦ ?_
        have hfx : f x ≤ sSup (f '' s) := le_sSup ⟨x, hx, rfl⟩
        simpa only [hf_inv] using hf_mono _ _ hfx
      simpa only [hf_inv] using hf_mono _ _ h1
    · refine sSup_le ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hf_mono x (sSup s) (le_sSup hx)

/-- Formalization note witness (`main.tex:321-327`): on the Lawverean quantale `DiamondQuantale`,
the pointwise tensor of the full-join quantale endomorphisms `swapHom` and `QuantaleHom.id`
does not preserve binary joins (`left ⊔ right = top`). -/
theorem swapHom_mul_id_not_map_sup :
    (swapHom (DiamondQuantale.left ⊔ DiamondQuantale.right)) *
        (QuantaleHom.id DiamondQuantale (DiamondQuantale.left ⊔ DiamondQuantale.right)) ≠
      (swapHom DiamondQuantale.left * QuantaleHom.id DiamondQuantale DiamondQuantale.left) ⊔
      (swapHom DiamondQuantale.right * QuantaleHom.id DiamondQuantale DiamondQuantale.right) := by
  intro h
  have h1 : DiamondQuantale.top = DiamondQuantale.mid := h
  exact DiamondQuantale.noConfusion h1

end DiamondQuantale

end Papers.arxiv_2507_19630
