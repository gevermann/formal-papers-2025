module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Properzi, Yufei Qin, "L-algebras and
   their ideals: from simplicity to semidirect products", arXiv:2512.08579,
   https://arxiv.org/abs/2512.08579. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08579.SimpleLinearLAlg
public import Mathlib.Logic.Relation

/-!
# Tail$^+$ CKL-Algebras, Hasse Components, and Proof of Conjecture 4.16

This module formalizes Section 4.2 of Properzi and Qin (`arXiv:2512.08579v1`) and proves its
open conjecture (Conjecture 4.16) unconditionally under standard Lean axioms:

- **Definition 4.9** (`IsTail`, `HasTail`, `IsTailPlus`) and existence of a global minimum in
  Case B (`tailPlus_exists_minimum_of_caseB`).
- **Proposition 4.10** (`tailIdeal`, `tail_upset_is_ideal`): in any CKL-algebra (without
  finiteness), the upset of a tail minimal element is an ideal.
- **Examples 4.11 and 4.12** (`Ex4_11Elem`, `Ex4_12Elem`): concrete 4-element and 7-element
  CKL-algebras illustrating tail ideals and non-tail upsets.
- **Lemma 4.13** (`withoutZeroSubalgebra`, `glivenko_withoutZero_ideal_iff`,
  `isSimple_withoutZero_of_isSimple`): deleting `0` from a nontrivial Glivenko algebra yields a
  CKL-subalgebra whose ideals are ideals of the ambient algebra together with `Set.univ`.
- **Proposition 4.15** (`CompRel`, `HasseCov`, `componentUnionOne`, `componentUnionOneIdeal`,
  `componentUnionOne_is_ideal`, `hasseCov_eqvGen_iff`): for any connected component `C` of the
  Hasse diagram of `X \ {1}`, `C ∪ {1}` is an ideal of a CKL-algebra `X`.
- **Conjecture 4.16 (resolved)** (`finite_simple_ckl_linear`,
  `finite_simple_ckl_iso_simpleChainLAlg`) and **Theorem 4.14** (`hasTail_simple_ckl_linear`,
  `tailPlus_simple_ckl_linear`, `tailPlus_simple_ckl_iso_simpleChainLAlg`): every finite simple
  CKL-algebra is linear and isomorphic to `SimpleChainLAlg n` (`\mathbf{A}_n`).
- **Induction-gap counterexample** (`TailPlusWithoutZeroCounterexample`): a 6-element Glivenko
  CKL-algebra satisfying Case B of `IsTailPlus` without a tail whose `withoutZeroSubalgebra`
  fails `IsTailPlus`, demonstrating the gap in an induction via Lemma 4.13 alone.

All results are verified under standard Lean axioms (`0` sorry).
-/

public section

namespace Papers.arxiv_2512_08579

open QuantumAlgebra
open QuantumAlgebra.LAlgebra

section FinitePosetHelpers

private lemma finset_exists_maximal {X : Type*} [LAlgebra X] {S : Finset X} (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ b ∈ S, m ≤ b → b = m := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases hS with ⟨a, ha⟩
    by_cases hmax : ∀ b ∈ S, a ≤ b → b = a
    · exact ⟨a, ha, hmax⟩
    · push Not at hmax
      obtain ⟨b, hbS, hab, hne⟩ := hmax
      let T : Finset X := S.filter (fun z ↦ a ≤ z ∧ z ≠ a)
      have hbT : b ∈ T := Finset.mem_filter.mpr ⟨hbS, hab, hne⟩
      have hT_ssub : T ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ S, fun heq ↦ ?_⟩
        have haT : a ∈ T := heq ▸ ha
        exact (Finset.mem_filter.mp haT).2.2 rfl
      obtain ⟨m, hmT, hm_max⟩ := ih T hT_ssub ⟨b, hbT⟩
      have hmS : m ∈ S := (Finset.mem_filter.mp hmT).1
      have ham : a ≤ m := (Finset.mem_filter.mp hmT).2.1
      refine ⟨m, hmS, fun c hcS hmc ↦ hm_max c (Finset.mem_filter.mpr ⟨hcS,
        LAlgebra.le_trans ham hmc, fun hca ↦ (Finset.mem_filter.mp hmT).2.2
          (LAlgebra.le_antisymm (hca ▸ hmc) ham)⟩) hmc⟩

private lemma finset_exists_minimal {X : Type*} [LAlgebra X] {S : Finset X} (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ b ∈ S, b ≤ m → b = m := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases hS with ⟨a, ha⟩
    by_cases hmin : ∀ b ∈ S, b ≤ a → b = a
    · exact ⟨a, ha, hmin⟩
    · push Not at hmin
      obtain ⟨b, hbS, hba, hne⟩ := hmin
      let T : Finset X := S.filter (fun z ↦ z ≤ a ∧ z ≠ a)
      have hbT : b ∈ T := Finset.mem_filter.mpr ⟨hbS, hba, hne⟩
      have hT_ssub : T ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ S, fun heq ↦ ?_⟩
        have haT : a ∈ T := heq ▸ ha
        exact (Finset.mem_filter.mp haT).2.2 rfl
      obtain ⟨m, hmT, hm_min⟩ := ih T hT_ssub ⟨b, hbT⟩
      have hmS : m ∈ S := (Finset.mem_filter.mp hmT).1
      have hma : m ≤ a := (Finset.mem_filter.mp hmT).2.1
      refine ⟨m, hmS, fun c hcS hcm ↦ hm_min c (Finset.mem_filter.mpr ⟨hcS,
        LAlgebra.le_trans hcm hma, fun hca ↦ (Finset.mem_filter.mp hmT).2.2
          (LAlgebra.le_antisymm hma (hca ▸ hcm))⟩) hcm⟩

end FinitePosetHelpers

section TailAndTailPlus

/-- An element `z` of an L-algebra `X` defines a *tail* (`IsTail z`) if `z` is minimal in `X`
and its upset `{x : X | z ≤ x}` is linearly ordered. -/
def IsTail {X : Type*} [LAlgebra X] (z : X) : Prop :=
  (∀ y : X, y ≤ z → y = z) ∧ ∀ a b : X, z ≤ a → z ≤ b → a ≤ b ∨ b ≤ a

/-- Definitional unfolding of `IsTail`. -/
lemma isTail_def {X : Type*} [LAlgebra X] (z : X) :
    IsTail z = ((∀ y : X, y ≤ z → y = z) ∧ ∀ a b : X, z ≤ a → z ≤ b → a ≤ b ∨ b ≤ a) := by
  rfl

/-- Characterization of `IsTail`. -/
lemma isTail_iff {X : Type*} [LAlgebra X] {z : X} :
    IsTail z ↔ (∀ y : X, y ≤ z → y = z) ∧ ∀ a b : X, z ≤ a → z ≤ b → a ≤ b ∨ b ≤ a := by
  rfl

/-- An L-algebra `X` *has a tail* (`HasTail X`) if there exists `z : X` with `IsTail z`. -/
def HasTail (X : Type*) [LAlgebra X] : Prop :=
  ∃ z : X, IsTail z

/-- Definitional unfolding of `HasTail`. -/
lemma hasTail_def (X : Type*) [LAlgebra X] : HasTail X = ∃ z : X, IsTail z := by rfl

/-- Characterization of `HasTail`. -/
lemma hasTail_iff (X : Type*) [LAlgebra X] : HasTail X ↔ ∃ z : X, IsTail z := by rfl

/-- A finite L-algebra `X` is a *tail$^+$ L-algebra* (`IsTailPlus X`) if either `X` has a tail or
there exist L-subalgebras `Y ≤ Y₀` of `X` and `z₀ ∈ X` such that `Y` has a tail,
`Y₀ \ Y = {z₀}`, `z₀` is the least element of `Y₀`, and `X \ Y` is linearly ordered. -/
def IsTailPlus (X : Type*) [LAlgebra X] : Prop :=
  Finite X ∧
    (HasTail X ∨
      ∃ (Y Y₀ : LAlgebra.Subalgebra X) (z₀ : X),
        Y ≤ Y₀ ∧ HasTail Y ∧ (∀ x : X, x ∈ Y₀ ↔ x ∈ Y ∨ x = z₀) ∧ z₀ ∉ Y ∧
          (∀ x ∈ Y₀, z₀ ≤ x) ∧ (∀ a b : X, a ∉ Y → b ∉ Y → a ≤ b ∨ b ≤ a))

/-- Definitional unfolding of `IsTailPlus`. -/
lemma isTailPlus_def (X : Type*) [LAlgebra X] :
    IsTailPlus X =
      (Finite X ∧
        (HasTail X ∨
          ∃ (Y Y₀ : LAlgebra.Subalgebra X) (z₀ : X),
            Y ≤ Y₀ ∧ HasTail Y ∧ (∀ x : X, x ∈ Y₀ ↔ x ∈ Y ∨ x = z₀) ∧ z₀ ∉ Y ∧
              (∀ x ∈ Y₀, z₀ ≤ x) ∧ (∀ a b : X, a ∉ Y → b ∉ Y → a ≤ b ∨ b ≤ a))) := by
  rfl

/-- Characterization of `IsTailPlus`. -/
lemma isTailPlus_iff (X : Type*) [LAlgebra X] :
    IsTailPlus X ↔
      Finite X ∧
        (HasTail X ∨
          ∃ (Y Y₀ : LAlgebra.Subalgebra X) (z₀ : X),
            Y ≤ Y₀ ∧ HasTail Y ∧ (∀ x : X, x ∈ Y₀ ↔ x ∈ Y ∨ x = z₀) ∧ z₀ ∉ Y ∧
              (∀ x ∈ Y₀, z₀ ≤ x) ∧ (∀ a b : X, a ∉ Y → b ∉ Y → a ≤ b ∨ b ≤ a)) := by
  rfl

/-- In Case B of Definition 4.9 (`Y ≤ Y₀` with `z₀ ∉ Y` least in `Y₀` and `X \ Y` finite linear),
the minimum `m₀` of `X \ Y` is a global minimum of `X`. -/
theorem tailPlus_exists_minimum_of_caseB {X : Type*} [LAlgebra X] [Finite X]
    {Y Y₀ : LAlgebra.Subalgebra X} {z₀ : X}
    (hsub : Y ≤ Y₀) (hz₀_not : z₀ ∉ Y) (hz₀_min : ∀ x ∈ Y₀, z₀ ≤ x)
    (hlin : ∀ a b : X, a ∉ Y → b ∉ Y → a ≤ b ∨ b ≤ a) :
    ∃ m₀ : X, ∀ x : X, m₀ ≤ x := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let S : Finset X := Finset.univ.filter (fun x : X ↦ x ∉ Y)
  have hS_ne : S.Nonempty := ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀_not⟩⟩
  obtain ⟨m₀, hm₀S, hm₀_min⟩ := finset_exists_minimal hS_ne
  have hm₀_not : m₀ ∉ Y := (Finset.mem_filter.mp hm₀S).2
  have hm₀_comp : ∀ b : X, b ∉ Y → m₀ ≤ b := fun b hb ↦ by
    rcases hlin m₀ b hm₀_not hb with h | h
    · exact h
    · have hbm : b = m₀ := hm₀_min b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩) h
      exact hbm ▸ LAlgebra.le_refl m₀
  refine ⟨m₀, fun x ↦ ?_⟩
  by_cases hxY : x ∈ Y
  · exact LAlgebra.le_trans (hm₀_comp z₀ hz₀_not) (hz₀_min x (hsub hxY))
  · exact hm₀_comp x hxY

end TailAndTailPlus

section TailIdeal

private lemma tailIdeal_closed {X : Type*} [CKLAlgebra X] {z : X} (hz : IsTail z) :
    ∀ {x y : X}, x ∈ {x : X | z ≤ x} → lMul x y ∈ {x : X | z ≤ x} → y ∈ {x : X | z ≤ x} := by
  intro x y hx hxy
  have hx_le : x ≤ lMul z y := (CKLAlgebra.le_lMul_comm y x z).1 hxy
  let w := lMul z y
  have hzw : z ≤ w := LAlgebra.le_trans hx hx_le
  have hlwz : z ≤ lMul w z := KLAlgebra.le_lMul_left z w
  have hlwy : z ≤ lMul w y := by
    rw [le_iff_lMul_eq_one, CKLAlgebra.lMul_left_comm z w y]
    exact lMul_self w
  rcases hz.2 (lMul w z) (lMul w y) hlwz hlwy with h1 | h2
  · have hcyc := cycloid w z y
    rw [(le_iff_lMul_eq_one _ _).1 h1, (le_iff_lMul_eq_one _ _).1 hzw, one_lMul] at hcyc
    exact (le_iff_lMul_eq_one z y).2 hcyc.symm
  · have hcyc := cycloid w y z
    have hyw : lMul y w = 1 := (le_iff_lMul_eq_one y w).1 (KLAlgebra.le_lMul_left y z)
    rw [(le_iff_lMul_eq_one _ _).1 h2, hyw, one_lMul] at hcyc
    have hyz : y ≤ z := (le_iff_lMul_eq_one y z).2 hcyc.symm
    exact (hz.1 y hyz).symm ▸ LAlgebra.le_refl z

/-- The ideal `{x : X | z ≤ x}` determined by a tail element `z` in any CKL-algebra `X`. -/
def tailIdeal {X : Type*} [CKLAlgebra X] {z : X} (hz : IsTail z) : LAlgebra.Ideal X :=
  Ideal.ofCKL {x : X | z ≤ x} (LAlgebra.le_one z) (tailIdeal_closed hz)

@[simp]
lemma mem_tailIdeal {X : Type*} [CKLAlgebra X] {z : X} (hz : IsTail z) {x : X} :
    x ∈ tailIdeal hz ↔ z ≤ x :=
  Ideal.mem_ofCKL {x : X | z ≤ x} (LAlgebra.le_one z) (tailIdeal_closed hz) x

lemma coe_tailIdeal {X : Type*} [CKLAlgebra X] {z : X} (hz : IsTail z) :
    (tailIdeal hz : Set X) = {x : X | z ≤ x} :=
  Set.ext fun _ ↦ mem_tailIdeal hz

/-- **Proposition 4.10**: In any CKL-algebra `X` (without finiteness), if `z` defines a tail,
then its upset `{x : X | z ≤ x}` is an ideal of `X`. -/
theorem tail_upset_is_ideal {X : Type*} [CKLAlgebra X] {z : X} (hz : IsTail z) :
    ∃ I : LAlgebra.Ideal X, (I : Set X) = {x : X | z ≤ x} :=
  ⟨tailIdeal hz, coe_tailIdeal hz⟩

end TailIdeal

section Examples411And412

/-- Carrier for **Example 4.11**: the 4-element CKL-algebra `{1, x, y, z}` with `y < 1` and
`z < x < 1`. -/
inductive Ex4_11Elem : Type
  | one
  | x
  | y
  | z
  deriving DecidableEq, Repr

namespace Ex4_11Elem

instance instFintype : Fintype Ex4_11Elem where
  elems := {.one, .x, .y, .z}
  complete a := by cases a <;> simp

instance instOne : One Ex4_11Elem := ⟨.one⟩

/-- Binary operation for Example 4.11 (`L-algebra_Silvia_and_Yufei.tex:1619-1626`). -/
def mul : Ex4_11Elem → Ex4_11Elem → Ex4_11Elem
  | .x, .x => .one | .x, .y => .y | .x, .z => .x | .x, .one => .one
  | .y, .x => .x | .y, .y => .one | .y, .z => .z | .y, .one => .one
  | .z, .x => .one | .z, .y => .y | .z, .z => .one | .z, .one => .one
  | .one, a => a

instance instLE : LE Ex4_11Elem := ⟨fun a b ↦ mul a b = .one⟩
instance instLT : LT Ex4_11Elem := ⟨fun a b ↦ a ≤ b ∧ ¬ b ≤ a⟩

instance instDecidableLE : DecidableRel (· ≤ · : Ex4_11Elem → Ex4_11Elem → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (mul a b = .one))

instance instDecidableLT : DecidableRel (· < · : Ex4_11Elem → Ex4_11Elem → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

/-- Canonical `CKLAlgebra` structure on `Ex4_11Elem`. -/
instance instCKLAlgebra : CKLAlgebra Ex4_11Elem where
  toOne := instOne
  toLE := instLE
  lMul := mul
  one_lMul := by decide
  lMul_one := by decide
  lMul_self := by decide
  cycloid := by decide
  lMul_antisymm {a b} := by revert a b; decide
  le_iff_lMul_eq_one _ _ := Iff.rfl
  lMul_lMul_self := by decide
  lMul_left_comm := by decide

/-- Cardinality of `Ex4_11Elem`. -/
lemma card_eq : Fintype.card Ex4_11Elem = 4 := rfl

/-- Partial order relations in **Example 4.11**: `y < 1`, `z < x < 1`, and `y ∥ x`. -/
theorem hasse_order :
    y < (1 : Ex4_11Elem) ∧ z < x ∧ x < (1 : Ex4_11Elem) ∧ ¬ y ≤ x ∧ ¬ x ≤ y := by
  decide

/-- `z` is a tail minimal element in `Ex4_11Elem`. -/
theorem isTail_z : IsTail z := by
  rw [isTail_iff]; decide

/-- `y` is a tail minimal element in `Ex4_11Elem`. -/
theorem isTail_y : IsTail y := by
  rw [isTail_iff]; decide

/-- `x` is not a tail minimal element in `Ex4_11Elem` since `z < x`. -/
theorem not_isTail_x : ¬ IsTail x := by
  rw [isTail_iff]; decide

/-- The tail ideal generated by `z` in `Ex4_11Elem` is `{1, x, z}`. -/
theorem coe_tailIdeal_z : (tailIdeal isTail_z : Set Ex4_11Elem) = {1, x, z} := by
  ext w
  simp only [SetLike.mem_coe, mem_tailIdeal, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases w <;> decide

/-- The tail ideal generated by `y` in `Ex4_11Elem` is `{1, y}`. -/
theorem coe_tailIdeal_y : (tailIdeal isTail_y : Set Ex4_11Elem) = {1, y} := by
  ext w
  simp only [SetLike.mem_coe, mem_tailIdeal, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases w <;> decide

end Ex4_11Elem

/-- Carrier for **Example 4.12**: the 7-element CKL-algebra `{1, x1, x2, x3, x4, x5, x6}`. -/
inductive Ex4_12Elem : Type
  | one
  | x1
  | x2
  | x3
  | x4
  | x5
  | x6
  deriving DecidableEq, Repr

namespace Ex4_12Elem

instance instFintype : Fintype Ex4_12Elem where
  elems := {.one, .x1, .x2, .x3, .x4, .x5, .x6}
  complete a := by cases a <;> simp

instance instOne : One Ex4_12Elem := ⟨.one⟩

/-- Binary operation for Example 4.12 (`L-algebra_Silvia_and_Yufei.tex:1642-1652`). -/
def mul : Ex4_12Elem → Ex4_12Elem → Ex4_12Elem
  | .x1, .x1 => .one | .x1, .x2 => .x2 | .x1, .x3 => .x3 | .x1, .x4 => .x4
  | .x1, .x5 => .x5  | .x1, .x6 => .x6 | .x1, .one => .one
  | .x2, .x1 => .one | .x2, .x2 => .one | .x2, .x3 => .x3 | .x2, .x4 => .x4
  | .x2, .x5 => .x5  | .x2, .x6 => .x6 | .x2, .one => .one
  | .x3, .x1 => .one | .x3, .x2 => .x2 | .x3, .x3 => .one | .x3, .x4 => .x4
  | .x3, .x5 => .x3  | .x3, .x6 => .x4 | .x3, .one => .one
  | .x4, .x1 => .one | .x4, .x2 => .one | .x4, .x3 => .x3 | .x4, .x4 => .one
  | .x4, .x5 => .x5  | .x4, .x6 => .x3 | .x4, .one => .one
  | .x5, .x1 => .one | .x5, .x2 => .x2 | .x5, .x3 => .one | .x5, .x4 => .x4
  | .x5, .x5 => .one | .x5, .x6 => .x4 | .x5, .one => .one
  | .x6, .x1 => .one | .x6, .x2 => .one | .x6, .x3 => .one | .x6, .x4 => .one
  | .x6, .x5 => .x3  | .x6, .x6 => .one | .x6, .one => .one
  | .one, a => a

instance instLE : LE Ex4_12Elem := ⟨fun a b ↦ mul a b = .one⟩
instance instLT : LT Ex4_12Elem := ⟨fun a b ↦ a ≤ b ∧ ¬ b ≤ a⟩

instance instDecidableLE : DecidableRel (· ≤ · : Ex4_12Elem → Ex4_12Elem → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (mul a b = .one))

instance instDecidableLT : DecidableRel (· < · : Ex4_12Elem → Ex4_12Elem → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a ≤ b ∧ ¬ b ≤ a))

/-- Canonical `CKLAlgebra` structure on `Ex4_12Elem`. -/
instance instCKLAlgebra : CKLAlgebra Ex4_12Elem where
  toOne := instOne
  toLE := instLE
  lMul := mul
  one_lMul := by decide
  lMul_one := by decide
  lMul_self := by decide
  cycloid := by decide
  lMul_antisymm {a b} := by revert a b; decide
  le_iff_lMul_eq_one _ _ := Iff.rfl
  lMul_lMul_self := by decide
  lMul_left_comm := by decide

/-- Cardinality of `Ex4_12Elem`. -/
lemma card_eq : Fintype.card Ex4_12Elem = 7 := rfl

/-- Partial order relations matching the Hasse diagram in **Example 4.12**:
`x1 < 1`, `x2 < x1`, `x3 < x1`, `x4 < x2`, `x6 < x4`, `x5 < x3`, `x6 < x3`, and the
incomparable pairs `x2 ∥ x3`, `x4 ∥ x5`, `x5 ∥ x6`. -/
theorem hasse_order :
    x1 < (1 : Ex4_12Elem) ∧ x2 < x1 ∧ x3 < x1 ∧ x4 < x2 ∧ x6 < x4 ∧ x5 < x3 ∧ x6 < x3 ∧
      ¬ x2 ≤ x3 ∧ ¬ x3 ≤ x2 ∧ ¬ x4 ≤ x5 ∧ ¬ x5 ≤ x4 ∧ ¬ x5 ≤ x6 ∧ ¬ x6 ≤ x5 := by
  decide

private lemma not_x6_le_x5 : ¬ x6 ≤ x5 := by decide

/-- `x5` defines a tail in `Ex4_12Elem`. -/
theorem isTail_x5 : IsTail x5 := by
  rw [isTail_iff]; decide

/-- The tail ideal generated by `x5` in `Ex4_12Elem` is `{1, x1, x3, x5}`. -/
theorem coe_tailIdeal_x5 :
    (tailIdeal isTail_x5 : Set Ex4_12Elem) = {1, x1, x3, x5} := by
  ext w
  simp only [SetLike.mem_coe, mem_tailIdeal, Set.mem_insert_iff, Set.mem_singleton_iff]
  cases w <;> decide

/-- `x6` does not define a tail in `Ex4_12Elem`. -/
theorem not_isTail_x6 : ¬ IsTail x6 := by
  rw [isTail_iff]; decide

/-- The upset `{w | x6 ≤ w}` is not an ideal of `Ex4_12Elem` (`x3` and `x3 · x5 = x3` lie in the
upset while `x5` does not). -/
theorem upset_x6_not_ideal :
    ¬ ∃ I : LAlgebra.Ideal Ex4_12Elem, (I : Set Ex4_12Elem) = {w : Ex4_12Elem | x6 ≤ w} := by
  rintro ⟨I, hI⟩
  have hx3 : x3 ∈ I := show x3 ∈ (I : Set Ex4_12Elem) by rw [hI]; decide
  have hx35 : lMul x3 x5 ∈ I := by
    have heq : lMul x3 x5 = x3 := rfl
    exact heq ▸ hx3
  have hx5 : x5 ∈ I := I.mem_of_lMul_mem hx3 hx35
  have hx65 : x6 ≤ x5 := by change x5 ∈ (I : Set Ex4_12Elem) at hx5; rw [hI] at hx5; exact hx5
  exact not_x6_le_x5 hx65

end Ex4_12Elem

end Examples411And412

section WithoutZero

/-- **Lemma 4.13 (part 1)**: Removing `0` from a nontrivial Glivenko algebra `X` gives a
CKL-subalgebra `X \ {0}` (`LAlgebra.Subalgebra.instCKLAlgebra` furnishes its `CKLAlgebra`
instance). -/
def withoutZeroSubalgebra (X : Type*) [GlivenkoAlgebra X] [Nontrivial X] :
    LAlgebra.Subalgebra X where
  carrier := {x : X | x ≠ 0}
  one_mem' heq := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    have ha := eq_one_of_one_le (heq ▸ BoundedLAlgebra.zero_le a)
    have hb := eq_one_of_one_le (heq ▸ BoundedLAlgebra.zero_le b)
    exact hab (ha.trans hb.symm)
  lMul_mem' {x y} _ hy heq := hy (LAlgebra.le_antisymm
    (heq ▸ KLAlgebra.le_lMul_left y x) (BoundedLAlgebra.zero_le y))

@[simp]
lemma mem_withoutZeroSubalgebra {X : Type*} [GlivenkoAlgebra X] [Nontrivial X] {x : X} :
    x ∈ withoutZeroSubalgebra (X := X) ↔ x ≠ 0 := by rfl

lemma coe_withoutZeroSubalgebra {X : Type*} [GlivenkoAlgebra X] [Nontrivial X] :
    (withoutZeroSubalgebra (X := X) : Set X) = {x : X | x ≠ 0} :=
  Set.ext fun _ ↦ mem_withoutZeroSubalgebra

/-- **Lemma 4.13 (part 2)**: A subset `s` of `Y = X \ {0}` is an ideal of `Y` iff either `s` is
an ideal of `X` or `s = Set.univ`. -/
theorem glivenko_withoutZero_ideal_iff {X : Type*} [GlivenkoAlgebra X] [Nontrivial X]
    (s : Set (withoutZeroSubalgebra (X := X))) :
    (∃ J : LAlgebra.Ideal (withoutZeroSubalgebra (X := X)), (J : Set _) = s) ↔
      (∃ I : LAlgebra.Ideal X, (I : Set X) = Subtype.val '' s) ∨ s = Set.univ := by
  let Y := withoutZeroSubalgebra (X := X)
  refine ⟨?_, ?_⟩
  · rintro ⟨J, rfl⟩
    by_cases hcond : ∀ x ∈ J, ∀ y : X, lMul x.1 y ∈ Subtype.val '' (J : Set Y) →
        y ∈ Subtype.val '' (J : Set Y)
    · left
      have hI1 : ∀ {x y : X}, x ∈ Subtype.val '' (J : Set Y) →
          lMul x y ∈ Subtype.val '' (J : Set Y) → y ∈ Subtype.val '' (J : Set Y) := by
        rintro _ y ⟨x, hxJ, rfl⟩ hxy
        exact hcond x hxJ y hxy
      refine ⟨Ideal.ofCKL (Subtype.val '' (J : Set Y)) ⟨1, J.one_mem, rfl⟩ hI1,
        Set.ext fun z ↦ Ideal.mem_ofCKL (Subtype.val '' (J : Set Y)) ⟨1, J.one_mem, rfl⟩ hI1 z⟩
    · right
      push Not at hcond
      obtain ⟨x, hxJ, y, hxy_mem, hy_nmem⟩ := hcond
      have hy0 : y = 0 := by
        by_contra hy_ne
        let yY : Y := ⟨y, hy_ne⟩
        rcases hxy_mem with ⟨z, hzJ, hz_eq⟩
        have hlxz : lMul x yY = z := Subtype.ext hz_eq.symm
        exact hy_nmem ⟨yY, J.mem_of_lMul_mem hxJ (hlxz ▸ hzJ), rfl⟩
      subst hy0
      rcases hxy_mem with ⟨xStar, hxStarJ, hxStar_eq⟩
      ext w
      simp only [SetLike.mem_coe, Set.mem_univ, iff_true]
      have hl1 : lMul xStar (lMul x w) = 1 := by
        apply Subtype.ext
        rw [Subalgebra.coe_lMul, Subalgebra.coe_lMul, hxStar_eq, Subalgebra.coe_one,
          cycloid x.1 0 w.1, BoundedLAlgebra.zero_lMul, BoundedLAlgebra.zero_lMul, lMul_self]
      have hxwJ : lMul x w ∈ J := J.mem_of_lMul_mem hxStarJ (hl1 ▸ J.one_mem)
      exact J.mem_of_lMul_mem hxJ hxwJ
  · rintro (⟨I, hI⟩ | rfl)
    · refine ⟨Ideal.comap (Subalgebra.subtypeHom Y) I, ?_⟩
      ext y
      simp only [SetLike.mem_coe, Ideal.mem_comap, Subalgebra.subtypeHom_apply]
      change (y : X) ∈ (I : Set X) ↔ y ∈ s
      rw [hI]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ Subtype.ext hzy ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
    · exact ⟨⊤, rfl⟩

/-- If a nontrivial Glivenko algebra `X` is simple, then `withoutZeroSubalgebra (X := X)` is also
simple. -/
theorem isSimple_withoutZero_of_isSimple {X : Type*} [GlivenkoAlgebra X] [Nontrivial X]
    (hsimp : LAlgebra.IsSimple X) : LAlgebra.IsSimple (withoutZeroSubalgebra (X := X)) := by
  rw [isSimple_iff] at hsimp ⊢
  intro J
  rcases (glivenko_withoutZero_ideal_iff (J : Set _)).1 ⟨J, rfl⟩ with ⟨I, hI⟩ | htop
  · rcases hsimp I with rfl | rfl
    · left; ext y
      simp only [Ideal.mem_bot]
      have hy : (y : X) ∈ (⊥ : LAlgebra.Ideal X) ↔ y ∈ J := by
        change (y : X) ∈ ((⊥ : LAlgebra.Ideal X) : Set X) ↔ _
        rw [hI]
        exact ⟨fun ⟨z, hz, hzy⟩ ↦ Subtype.ext hzy ▸ hz, fun hyJ ↦ ⟨y, hyJ, rfl⟩⟩
      simpa [Subtype.ext_iff, Ideal.mem_bot] using hy.symm
    · exfalso
      have h0 : (0 : X) ∈ ((⊤ : LAlgebra.Ideal X) : Set X) := trivial
      rw [hI] at h0
      rcases h0 with ⟨y, _, hy0⟩
      exact y.2 hy0
  · right; ext y
    change y ∈ (J : Set _) ↔ _
    rw [htop]
    simp

end WithoutZero

section HasseComponents

/-- Comparability relation on `X \ {1}`. -/
def CompRel {X : Type*} [LAlgebra X] (a b : {x : X // x ≠ 1}) : Prop :=
  a.1 ≤ b.1 ∨ b.1 ≤ a.1

/-- Definitional unfolding of `CompRel`. -/
lemma compRel_def {X : Type*} [LAlgebra X] (a b : {x : X // x ≠ 1}) :
    CompRel a b = (a.1 ≤ b.1 ∨ b.1 ≤ a.1) := by rfl

/-- Characterization of `CompRel`. -/
lemma compRel_iff {X : Type*} [LAlgebra X] {a b : {x : X // x ≠ 1}} :
    CompRel a b ↔ a.1 ≤ b.1 ∨ b.1 ≤ a.1 := by rfl

/-- Connected component of `c : {x : X // x ≠ 1}` under comparability in `X \ {1}`, united
with `{1}`. -/
def componentUnionOne {X : Type*} [LAlgebra X] (c : {x : X // x ≠ 1}) : Set X :=
  {y : X | y = 1 ∨ ∃ hy : y ≠ 1, Relation.EqvGen CompRel c ⟨y, hy⟩}

/-- Definitional unfolding of `componentUnionOne`. -/
lemma componentUnionOne_def {X : Type*} [LAlgebra X] (c : {x : X // x ≠ 1}) :
    componentUnionOne c =
      {y : X | y = 1 ∨ ∃ hy : y ≠ 1, Relation.EqvGen CompRel c ⟨y, hy⟩} := by rfl

@[simp]
lemma mem_componentUnionOne {X : Type*} [LAlgebra X] (c : {x : X // x ≠ 1}) {y : X} :
    y ∈ componentUnionOne c ↔ y = 1 ∨ ∃ hy : y ≠ 1, Relation.EqvGen CompRel c ⟨y, hy⟩ := by rfl

private lemma componentUnionOne_closed {X : Type*} [CKLAlgebra X] (c : {x : X // x ≠ 1}) :
    ∀ {x y : X}, x ∈ componentUnionOne c → lMul x y ∈ componentUnionOne c →
      y ∈ componentUnionOne c := by
  intro x y hx hxy
  rcases hx with rfl | ⟨hx_ne, hx_rel⟩
  · simpa [one_lMul] using hxy
  · by_cases hy1 : y = 1
    · exact Or.inl hy1
    · refine Or.inr ⟨hy1, ?_⟩
      rcases hxy with hxy1 | ⟨hxy_ne, hxy_rel⟩
      · exact Relation.EqvGen.trans c ⟨x, hx_ne⟩ ⟨y, hy1⟩ hx_rel
          (Relation.EqvGen.rel _ _ (Or.inl ((le_iff_lMul_eq_one x y).2 hxy1)))
      · exact Relation.EqvGen.trans c ⟨lMul x y, hxy_ne⟩ ⟨y, hy1⟩ hxy_rel
          (Relation.EqvGen.rel _ _ (Or.inr (KLAlgebra.le_lMul_left y x)))

/-- **Proposition 4.15 (ideal construction)**: In any CKL-algebra `X`, `C ∪ {1}` is an ideal
for every connected component `C` of the comparability graph of `X \ {1}`. -/
def componentUnionOneIdeal {X : Type*} [CKLAlgebra X] (c : {x : X // x ≠ 1}) :
    LAlgebra.Ideal X :=
  Ideal.ofCKL (componentUnionOne c) (Or.inl rfl) (componentUnionOne_closed c)

@[simp]
lemma mem_componentUnionOneIdeal {X : Type*} [CKLAlgebra X] (c : {x : X // x ≠ 1}) {y : X} :
    y ∈ componentUnionOneIdeal c ↔ y ∈ componentUnionOne c :=
  Ideal.mem_ofCKL (componentUnionOne c) (Or.inl rfl) (componentUnionOne_closed c) y

lemma coe_componentUnionOneIdeal {X : Type*} [CKLAlgebra X] (c : {x : X // x ≠ 1}) :
    (componentUnionOneIdeal c : Set X) = componentUnionOne c :=
  Set.ext fun _ ↦ mem_componentUnionOneIdeal c

/-- **Proposition 4.15**: For any connected component `C` of `X \ {1}` in a CKL-algebra `X`,
`C ∪ {1}` is an ideal of `X`. -/
theorem componentUnionOne_is_ideal {X : Type*} [CKLAlgebra X] (c : {x : X // x ≠ 1}) :
    ∃ I : LAlgebra.Ideal X, (I : Set X) = componentUnionOne c :=
  ⟨componentUnionOneIdeal c, coe_componentUnionOneIdeal c⟩

/-- Undirected Hasse covering relation on `X \ {1}`: `a` and `b` are adjacent in the Hasse
diagram of `X \ {1}`. -/
def HasseCov {X : Type*} [LAlgebra X] (a b : {x : X // x ≠ 1}) : Prop :=
  ((a.1 ≤ b.1 ∧ ¬ b.1 ≤ a.1) ∧
      ∀ z : X, a.1 ≤ z → ¬ z ≤ a.1 → z ≤ b.1 → ¬ b.1 ≤ z → False) ∨
    ((b.1 ≤ a.1 ∧ ¬ a.1 ≤ b.1) ∧
      ∀ z : X, b.1 ≤ z → ¬ z ≤ b.1 → z ≤ a.1 → ¬ a.1 ≤ z → False)

/-- Equivalence of `HasseCov` with any compatible strict order `<`. -/
lemma hasseCov_iff_lt {X : Type*} [LAlgebra X] [LT X]
    (hlt : ∀ u v : X, u < v ↔ u ≤ v ∧ ¬ v ≤ u) (a b : {x : X // x ≠ 1}) :
    HasseCov a b ↔
      (a.1 < b.1 ∧ ∀ z : X, a.1 < z → z < b.1 → False) ∨
      (b.1 < a.1 ∧ ∀ z : X, b.1 < z → z < a.1 → False) := by
  simp only [HasseCov, hlt, and_imp]

private lemma hasseCov_eqvGen_of_le {X : Type*} [LAlgebra X] [Finite X]
    (a b : {x : X // x ≠ 1}) (hab : a.1 ≤ b.1) : Relation.EqvGen HasseCov a b := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let iv (u v : {x : X // x ≠ 1}) : Finset X := Finset.univ.filter (fun w ↦ u.1 ≤ w ∧ w ≤ v.1)
  suffices h : ∀ (k : ℕ) (u v : {x : X // x ≠ 1}), u.1 ≤ v.1 → (iv u v).card = k →
      Relation.EqvGen HasseCov u v from h (iv a b).card a b hab rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro u v huv hk
    by_cases hvu : v.1 ≤ u.1
    · have heq : u = v := Subtype.ext (LAlgebra.le_antisymm huv hvu)
      exact heq ▸ Relation.EqvGen.refl u
    · by_cases hcov : ∀ z : X, u.1 ≤ z → ¬ z ≤ u.1 → z ≤ v.1 → ¬ v.1 ≤ z → False
      · exact Relation.EqvGen.rel u v (Or.inl ⟨⟨huv, hvu⟩, hcov⟩)
      · push Not at hcov
        obtain ⟨z, huz, hzu, hzv, hvz, _⟩ := hcov
        have hz1 : z ≠ 1 := fun h1 ↦ v.2 (eq_one_of_one_le (h1 ▸ hzv))
        let w : {x : X // x ≠ 1} := ⟨z, hz1⟩
        have hlt1 : (iv u w).card < k := by
          rw [← hk]
          refine Finset.card_lt_card ⟨fun t ht ↦ ?_, fun hsub ↦ ?_⟩
          · obtain ⟨ht1, ht2⟩ := (Finset.mem_filter.mp ht).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1, LAlgebra.le_trans ht2 hzv⟩
          · have hv_mem : v.1 ∈ iv u v :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, LAlgebra.le_refl _⟩
            exact hvz (Finset.mem_filter.mp (hsub hv_mem)).2.2
        have hlt2 : (iv w v).card < k := by
          rw [← hk]
          refine Finset.card_lt_card ⟨fun t ht ↦ ?_, fun hsub ↦ ?_⟩
          · obtain ⟨ht1, ht2⟩ := (Finset.mem_filter.mp ht).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, LAlgebra.le_trans huz ht1, ht2⟩
          · have hu_mem : u.1 ∈ iv u v :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, LAlgebra.le_refl _, huv⟩
            exact hzu (Finset.mem_filter.mp (hsub hu_mem)).2.1
        exact Relation.EqvGen.trans u w v
          (ih (iv u w).card hlt1 u w huz rfl) (ih (iv w v).card hlt2 w v hzv rfl)

/-- In any finite L-algebra `X`, the equivalence closures of `HasseCov` and `CompRel` on
`X \ {1}` coincide, so `componentUnionOne` describes the connected components of the Hasse
diagram of `X \ {1}`. -/
theorem hasseCov_eqvGen_iff {X : Type*} [LAlgebra X] [Finite X]
    (a b : {x : X // x ≠ 1}) :
    Relation.EqvGen HasseCov a b ↔ Relation.EqvGen CompRel a b := by
  refine ⟨fun h ↦ Relation.EqvGen.mono (fun u v huv ↦ ?_) a b h, fun h ↦ ?_⟩
  · rcases huv with ⟨huv, _⟩ | ⟨hvu, _⟩
    · exact Or.inl huv.1
    · exact Or.inr hvu.1
  · induction h with
    | rel u v huv =>
      rcases huv with huv | hvu
      · exact hasseCov_eqvGen_of_le u v huv
      · exact (hasseCov_eqvGen_of_le v u hvu).symm
    | refl _ => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- In a simple CKL-algebra `X`, `X \ {1}` is connected under `CompRel`. -/
theorem isConnected_compRel_of_isSimple {X : Type*} [CKLAlgebra X]
    (hsimp : LAlgebra.IsSimple X) (a b : {x : X // x ≠ 1}) :
    Relation.EqvGen CompRel a b := by
  let I := componentUnionOneIdeal a
  have haI : a.1 ∈ I := (mem_componentUnionOneIdeal a).2 (Or.inr ⟨a.2, Relation.EqvGen.refl a⟩)
  have hne : I ≠ ⊥ := fun hbot ↦ a.2 ((Ideal.mem_bot).1 (hbot ▸ haI))
  have htop : I = ⊤ := ((isSimple_iff.1 hsimp) I).resolve_left hne
  have hb_mem : b.1 ∈ I := htop ▸ Ideal.mem_top b.1
  have hbI : b.1 ∈ componentUnionOne a := (mem_componentUnionOneIdeal a).1 hb_mem
  rcases hbI with hb1 | ⟨_, hrel⟩
  · exact absurd hb1 b.2
  · exact hrel

end HasseComponents

section Conjecture416AndTheorem414

/-- Principal ideal membership characterization in a CKL-algebra (from `Ideal.mem_span_singleton`).
-/
private lemma mem_spanSingleton_of_ckl {X : Type*} [CKLAlgebra X] {x y : X} :
    y ∈ LAlgebra.Ideal.spanSingleton x ↔ ∃ m : ℕ, (LAlgebra.lMul x)^[m] y = 1 :=
  Ideal.mem_span_singleton

/-- In any simple CKL-algebra `X` (without finiteness), if `x ≠ 1` and `y ≠ 1`, then
`y ≤ lMul x y` and `lMul x y ≠ y`. -/
theorem lt_lMul_of_ne_one_of_isSimple {X : Type*} [CKLAlgebra X]
    (hsimp : LAlgebra.IsSimple X) {x y : X} (hx : x ≠ 1) (hy : y ≠ 1) :
    y ≤ LAlgebra.lMul x y ∧ LAlgebra.lMul x y ≠ y := by
  refine ⟨KLAlgebra.le_lMul_left y x, fun heq ↦ hy ?_⟩
  have hspan_ne : Ideal.spanSingleton x ≠ ⊥ := fun hbot ↦
    hx ((Ideal.mem_bot).1 (hbot ▸ Ideal.mem_spanSingleton_self x))
  have hspan_top : Ideal.spanSingleton x = ⊤ :=
    ((isSimple_iff.1 hsimp) (Ideal.spanSingleton x)).resolve_left hspan_ne
  have hy_mem : y ∈ Ideal.spanSingleton x := hspan_top ▸ Ideal.mem_top y
  obtain ⟨m, hm⟩ := mem_spanSingleton_of_ckl.1 hy_mem
  have hiter : ∀ k : ℕ, (lMul x)^[k] y = y := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, heq]
  exact (hiter m).symm.trans hm

/-- Every nontrivial finite simple CKL-algebra has a unique coatom `c ≠ 1` bounding all elements
of `X \ {1}` from above. -/
theorem exists_coatom_of_finite_simple_ckl {X : Type*} [CKLAlgebra X] [Finite X] [Nontrivial X]
    (hsimp : LAlgebra.IsSimple X) : ∃ c : X, c ≠ 1 ∧ ∀ x : X, x ≠ 1 → x ≤ c := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  obtain ⟨u, v, huv⟩ := exists_pair_ne X
  have hne1 : ∃ x₀ : X, x₀ ≠ 1 := by
    by_cases hu1 : u = 1
    · exact ⟨v, fun hv1 ↦ huv (hu1.trans hv1.symm)⟩
    · exact ⟨u, hu1⟩
  let S₀ : Finset X := Finset.univ.filter (fun x : X ↦ x ≠ 1)
  have hS₀ : S₀.Nonempty :=
    let ⟨x₀, hx₀⟩ := hne1; ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  obtain ⟨c, hcS, hc_max⟩ := finset_exists_maximal hS₀
  have hc_ne : c ≠ 1 := (Finset.mem_filter.mp hcS).2
  refine ⟨c, hc_ne, fun x hx ↦ ?_⟩
  by_contra hnc
  let S : Finset X := Finset.univ.filter (fun a : X ↦ a ≠ 1 ∧ ¬ a ≤ c)
  have hS : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hnc⟩⟩
  obtain ⟨a, haS, ha_max⟩ := finset_exists_maximal hS
  obtain ⟨ha_ne, ha_nc⟩ := (Finset.mem_filter.mp haS).2
  have hstep := lt_lMul_of_ne_one_of_isSimple hsimp hc_ne ha_ne
  have hmul_nc : ¬ lMul c a ≤ c := fun hle ↦ ha_nc (LAlgebra.le_trans hstep.1 hle)
  have hmul_ne1 : lMul c a ≠ 1 := fun h1 ↦ by
    have hca : c ≤ a := (le_iff_lMul_eq_one c a).2 h1
    have hac : a = c := hc_max a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ne⟩) hca
    exact ha_nc (hac ▸ LAlgebra.le_refl c)
  have hmul_eq := ha_max (lMul c a)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmul_ne1, hmul_nc⟩) hstep.1
  exact hstep.2 hmul_eq

/-- **Conjecture 4.16 (resolved)**: Every finite simple CKL-algebra is linearly ordered, under
standard Lean axioms. -/
theorem finite_simple_ckl_linear {X : Type*} [CKLAlgebra X] [Finite X]
    (hsimp : LAlgebra.IsSimple X) : ∀ x y : X, x ≤ y ∨ y ≤ x := by
  classical
  rcases subsingleton_or_nontrivial X with hsub | hnontriv
  · intro x y; exact Or.inl ((Subsingleton.elim x y) ▸ LAlgebra.le_refl x)
  · obtain ⟨c, hc_ne, hc_max⟩ := exists_coatom_of_finite_simple_ckl hsimp
    let _ : Fintype X := Fintype.ofFinite X
    let U : Set X := {u : X | ∀ v : X, u ≤ v → ∀ x : X, v ≤ x ∨ x ≤ v}
    have h1U : (1 : X) ∈ U := fun v h1v x ↦
      (eq_one_of_one_le h1v).symm ▸ Or.inr (LAlgebra.le_one x)
    have hcU : c ∈ U := fun v hcv x ↦ by
      by_cases hv1 : v = 1
      · exact Or.inr (hv1 ▸ LAlgebra.le_one x)
      · have hvc : v = c := LAlgebra.le_antisymm (hc_max v hv1) hcv
        rw [hvc]
        by_cases hx1 : x = 1
        · exact Or.inl (hx1 ▸ LAlgebra.le_one c)
        · exact Or.inr (hc_max x hx1)
    have hU_up : ∀ {u u' : X}, u ∈ U → u ≤ u' → u' ∈ U := fun hu huu' v huv x ↦
      hu v (LAlgebra.le_trans huu' huv) x
    have hU_lin : ∀ {u₁ u₂ : X}, u₁ ∈ U → u₂ ∈ U → u₁ ≤ u₂ ∨ u₂ ≤ u₁ := fun hu₁ _ ↦
      hu₁ _ (LAlgebra.le_refl _) _
    let FU : Finset X := Finset.univ.filter (· ∈ U)
    have hFU : FU.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1U⟩⟩
    obtain ⟨uk, hukFU, huk_min⟩ := finset_exists_minimal hFU
    have hukU : uk ∈ U := (Finset.mem_filter.mp hukFU).2
    have huk_le : ∀ u ∈ U, uk ≤ u := fun u hu ↦ by
      rcases hU_lin hukU hu with h | h
      · exact h
      · exact (huk_min u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) h) ▸ LAlgebra.le_refl u
    have hnotU_le_uk : ∀ a : X, a ∉ U → a ≤ uk := fun a ha ↦ by
      rcases hukU uk (LAlgebra.le_refl uk) a with h | h
      · exact absurd (hU_up hukU h) ha
      · exact h
    by_contra hnot_lin
    let NU : Finset X := Finset.univ.filter (· ∉ U)
    have hNU : NU.Nonempty := by
      by_contra hNU_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hNU_empty
      apply hnot_lin; intro x y
      have hxU : x ∈ U := by
        by_contra hnx
        have hxNU : x ∈ NU := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnx⟩
        rw [hNU_empty] at hxNU; exact Finset.notMem_empty _ hxNU
      exact hxU x (LAlgebra.le_refl x) y
    have no_greatest : ¬ ∃ m ∈ NU, ∀ a ∈ NU, a ≤ m := by
      rintro ⟨m, hmNU, hm_max⟩
      have hm_nU : m ∉ U := (Finset.mem_filter.mp hmNU).2
      have hmU : m ∈ U := fun v hmv x ↦ by
        by_cases hvm : v ≤ m
        · have heq : v = m := LAlgebra.le_antisymm hvm hmv
          rw [heq]
          by_cases hxU : x ∈ U
          · exact Or.inl (LAlgebra.le_trans (hnotU_le_uk m hm_nU) (huk_le x hxU))
          · exact Or.inr (hm_max x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxU⟩))
        · have hvU : v ∈ U := by
            by_contra hnv
            exact hvm (hm_max v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnv⟩))
          exact hvU v (LAlgebra.le_refl v) x
      exact hm_nU hmU
    obtain ⟨a₁, ha₁NU, ha₁_max⟩ := finset_exists_maximal hNU
    have hna₁_greatest : ¬ ∀ b ∈ NU, b ≤ a₁ := fun h ↦ no_greatest ⟨a₁, ha₁NU, h⟩
    push Not at hna₁_greatest
    obtain ⟨b₀, hb₀NU, hnb₀a₁⟩ := hna₁_greatest
    let NU₂ : Finset X := NU.filter (fun b : X ↦ ¬ b ≤ a₁)
    have hNU₂ : NU₂.Nonempty := ⟨b₀, Finset.mem_filter.mpr ⟨hb₀NU, hnb₀a₁⟩⟩
    obtain ⟨a₂, ha₂NU₂, ha₂_max⟩ := finset_exists_maximal hNU₂
    have ha₂NU : a₂ ∈ NU := (Finset.mem_filter.mp ha₂NU₂).1
    have hna₂a₁ : ¬ a₂ ≤ a₁ := (Finset.mem_filter.mp ha₂NU₂).2
    have hna₁a₂ : ¬ a₁ ≤ a₂ := fun hle ↦
      hna₂a₁ ((ha₁_max a₂ ha₂NU hle) ▸ LAlgebra.le_refl a₁)
    have ha₂_max_NU : ∀ b ∈ NU, a₂ ≤ b → b = a₂ := fun b hbNU ha₂b ↦ by
      have hnb : ¬ b ≤ a₁ := fun hba₁ ↦ hna₂a₁ (LAlgebra.le_trans ha₂b hba₁)
      exact ha₂_max b (Finset.mem_filter.mpr ⟨hbNU, hnb⟩) ha₂b
    have hmul_eq_c : ∀ a ∈ NU, (∀ b ∈ NU, a ≤ b → b = a) → lMul uk a = c := fun a haNU ha_max ↦ by
      have ha_nU : a ∉ U := (Finset.mem_filter.mp haNU).2
      have ha_ne1 : a ≠ 1 := fun h1 ↦ ha_nU (h1 ▸ h1U)
      have hstep := lt_lMul_of_ne_one_of_isSimple hsimp hc_ne ha_ne1
      have hmul_U : lMul c a ∈ U := by
        by_contra hmul_nU
        exact hstep.2
          (ha_max (lMul c a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmul_nU⟩) hstep.1)
      have hle_c : c ≤ lMul uk a := (CKLAlgebra.le_lMul_comm a uk c).2 (huk_le _ hmul_U)
      have hne_1 : lMul uk a ≠ 1 := fun h1 ↦
        ha_nU (hU_up hukU ((le_iff_lMul_eq_one uk a).2 h1))
      exact LAlgebra.le_antisymm (hc_max (lMul uk a) hne_1) hle_c
    have h1_c : lMul uk a₁ = c := hmul_eq_c a₁ ha₁NU ha₁_max
    have h2_c : lMul uk a₂ = c := hmul_eq_c a₂ ha₂NU ha₂_max_NU
    have ha₁_uk : a₁ ≤ uk := hnotU_le_uk a₁ (Finset.mem_filter.mp ha₁NU).2
    have hcyc := cycloid uk a₁ a₂
    rw [h1_c, h2_c, lMul_self, (le_iff_lMul_eq_one a₁ uk).1 ha₁_uk, one_lMul] at hcyc
    exact hna₁a₂ ((le_iff_lMul_eq_one a₁ a₂).2 hcyc.symm)

/-- **Conjecture 4.16 (isomorphism corollary)**: Every finite simple CKL-algebra of cardinality
`n ≥ 1` is isomorphic to `SimpleChainLAlg n` (`\mathbf{A}_n`). -/
theorem finite_simple_ckl_iso_simpleChainLAlg {n : ℕ} [NeZero n] {X : Type*} [CKLAlgebra X]
    [Fintype X] (hcard : Fintype.card X = n) (hsimp : LAlgebra.IsSimple X) :
    Nonempty (LAlgebra.Equiv X (SimpleChainLAlg n)) :=
  simple_linear_iso_simpleChainLAlg (finite_simple_ckl_linear hsimp) hcard hsimp

/-- Case A of **Theorem 4.14** (holds without finiteness): every simple CKL-algebra with a tail
is linearly ordered. -/
theorem hasTail_simple_ckl_linear {X : Type*} [CKLAlgebra X]
    (htail : HasTail X) (hsimp : LAlgebra.IsSimple X) : ∀ x y : X, x ≤ y ∨ y ≤ x := by
  obtain ⟨z, hz⟩ := htail
  rcases (isSimple_iff.1 hsimp) (tailIdeal hz) with hbot | htop
  · have hz1 : z = 1 := (Ideal.mem_bot).1 (hbot ▸ (mem_tailIdeal hz).2 (LAlgebra.le_refl z))
    intro x y
    have hx1 : x = 1 := (hz.1 x (hz1 ▸ LAlgebra.le_one x)).trans hz1
    have hy1 : y = 1 := (hz.1 y (hz1 ▸ LAlgebra.le_one y)).trans hz1
    exact Or.inl (hx1.symm ▸ hy1.symm ▸ LAlgebra.le_refl 1)
  · intro x y
    have hx : z ≤ x := (mem_tailIdeal hz).1 (htop ▸ Ideal.mem_top x)
    have hy : z ≤ y := (mem_tailIdeal hz).1 (htop ▸ Ideal.mem_top y)
    exact hz.2 x y hx hy

/-- **Theorem 4.14**: Every simple finite tail$^+$ CKL-algebra is linearly ordered. (Case A uses
`tailIdeal`, while Case B is settled unconditionally via `finite_simple_ckl_linear`.) -/
theorem tailPlus_simple_ckl_linear {X : Type*} [CKLAlgebra X]
    (htp : IsTailPlus X) (hsimp : LAlgebra.IsSimple X) : ∀ x y : X, x ≤ y ∨ y ≤ x :=
  let _ : Finite X := htp.1
  htp.2.elim (fun htail ↦ hasTail_simple_ckl_linear htail hsimp)
    (fun _ ↦ finite_simple_ckl_linear hsimp)

/-- **Theorem 4.14 (isomorphism conclusion)**: Every simple finite tail$^+$ CKL-algebra of size
`n ≥ 1` is isomorphic to `SimpleChainLAlg n` (`\mathbf{A}_n`). -/
theorem tailPlus_simple_ckl_iso_simpleChainLAlg {n : ℕ} [NeZero n] {X : Type*}
    [CKLAlgebra X] [Fintype X] (hcard : Fintype.card X = n) (htp : IsTailPlus X)
    (hsimp : LAlgebra.IsSimple X) : Nonempty (LAlgebra.Equiv X (SimpleChainLAlg n)) :=
  simple_linear_iso_simpleChainLAlg (tailPlus_simple_ckl_linear htp hsimp) hcard hsimp

end Conjecture416AndTheorem414

section InductionGapCounterexample

/-- 6-element Glivenko CKL-algebra `0 < {1, 2} < {3, 4} < 5` with Hilbert multiplication
`a · b = if a ≤ b then 5 else b`. It satisfies Case B of `IsTailPlus`, has no tail, and its
`withoutZeroSubalgebra` fails `IsTailPlus`, exhibiting the induction gap in Lemma 4.13. -/
@[ext]
structure TailPlusWithoutZeroCounterexample : Type where
  /-- Underlying element of `Fin 6`. -/
  val : Fin 6
  deriving DecidableEq

namespace TailPlusWithoutZeroCounterexample

instance instFintype : Fintype TailPlusWithoutZeroCounterexample :=
  Fintype.ofEquiv (Fin 6) ⟨mk, val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instNontrivial : Nontrivial TailPlusWithoutZeroCounterexample :=
  ⟨⟨⟨0⟩, ⟨5⟩, by decide⟩⟩

/-- Order predicate on `Fin 6` realizing `0 < {1, 2} < {3, 4} < 5`. -/
def tpLe (a b : Fin 6) : Bool :=
  a == 0 || b == 5 || a == b || ((a == 1 || a == 2) && (b == 3 || b == 4))

/-- Hilbert multiplication on `Fin 6` associated with `tpLe`. -/
def tpMul (a b : Fin 6) : Fin 6 :=
  if tpLe a b then 5 else b

instance instOne : One TailPlusWithoutZeroCounterexample := ⟨⟨5⟩⟩
instance instZero : Zero TailPlusWithoutZeroCounterexample := ⟨⟨0⟩⟩
instance instLE : LE TailPlusWithoutZeroCounterexample := ⟨fun a b ↦ tpLe a.val b.val = true⟩
instance instLT : LT TailPlusWithoutZeroCounterexample := ⟨fun a b ↦ a ≤ b ∧ ¬ b ≤ a⟩

instance instDecidableLE :
    DecidableRel (· ≤ · : TailPlusWithoutZeroCounterexample →
      TailPlusWithoutZeroCounterexample → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (tpLe a.val b.val = true))

/-- Canonical `GlivenkoAlgebra` (bounded CKL-algebra) structure on
`TailPlusWithoutZeroCounterexample`. -/
instance instGlivenkoAlgebra : GlivenkoAlgebra TailPlusWithoutZeroCounterexample where
  toOne := instOne
  toLE := instLE
  toZero := instZero
  lMul a b := ⟨tpMul a.val b.val⟩
  one_lMul := by decide
  lMul_one := by decide
  lMul_self := by decide
  cycloid := by decide
  lMul_antisymm {a b} := by revert a b; decide
  le_iff_lMul_eq_one := by decide
  lMul_lMul_self := by decide
  lMul_left_comm := by decide
  zero_le := by decide

/-- The linear chain subalgebra `Y = {1, 3, 5}` witnessing Case B of `IsTailPlus`. -/
def subY : LAlgebra.Subalgebra TailPlusWithoutZeroCounterexample where
  carrier := {x | x.val = 1 ∨ x.val = 3 ∨ x.val = 5}
  one_mem' := Or.inr (Or.inr rfl)
  lMul_mem' {a b} _ hb := by
    change tpMul a.val b.val = 1 ∨ tpMul a.val b.val = 3 ∨ tpMul a.val b.val = 5
    dsimp only [tpMul]
    split_ifs
    · exact Or.inr (Or.inr rfl)
    · exact hb

/-- The subalgebra `Y₀ = {0, 1, 3, 5}` extending `subY` by the least element `z₀ = 0`. -/
def subY₀ : LAlgebra.Subalgebra TailPlusWithoutZeroCounterexample where
  carrier := {x | x.val = 0 ∨ x.val = 1 ∨ x.val = 3 ∨ x.val = 5}
  one_mem' := Or.inr (Or.inr (Or.inr rfl))
  lMul_mem' {a b} _ hb := by
    change tpMul a.val b.val = 0 ∨ tpMul a.val b.val = 1 ∨
      tpMul a.val b.val = 3 ∨ tpMul a.val b.val = 5
    dsimp only [tpMul]
    split_ifs
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact hb

private lemma mem_subY_iff (x : TailPlusWithoutZeroCounterexample) :
    x ∈ subY ↔ x.val = 1 ∨ x.val = 3 ∨ x.val = 5 := by rfl

private lemma mem_subY₀_iff (x : TailPlusWithoutZeroCounterexample) :
    x ∈ subY₀ ↔ x.val = 0 ∨ x.val = 1 ∨ x.val = 3 ∨ x.val = 5 := by rfl

/-- `TailPlusWithoutZeroCounterexample` satisfies `IsTailPlus` via Case B (`Y = {1, 3, 5}`,
`Y₀ = {0, 1, 3, 5}`, `z₀ = 0`). -/
theorem isTailPlus : IsTailPlus TailPlusWithoutZeroCounterexample := by
  have hY_min : ∀ x : TailPlusWithoutZeroCounterexample,
      (x.val = 1 ∨ x.val = 3 ∨ x.val = 5) → x ≤ ⟨1⟩ → x = ⟨1⟩ := by decide
  have hY_lin : ∀ a b : TailPlusWithoutZeroCounterexample,
      (a.val = 1 ∨ a.val = 3 ∨ a.val = 5) → (b.val = 1 ∨ b.val = 3 ∨ b.val = 5) →
        a ≤ b ∨ b ≤ a := by decide
  have hnY_lin : ∀ a b : TailPlusWithoutZeroCounterexample,
      ¬(a.val = 1 ∨ a.val = 3 ∨ a.val = 5) → ¬(b.val = 1 ∨ b.val = 3 ∨ b.val = 5) →
        a ≤ b ∨ b ≤ a := by decide
  refine ⟨inferInstance, Or.inr ⟨subY, subY₀, ⟨0⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    rw [mem_subY_iff] at hx; rw [mem_subY₀_iff]; exact Or.inr hx
  · refine ⟨⟨⟨1⟩, (mem_subY_iff ⟨1⟩).2 (Or.inl rfl)⟩, fun y hy ↦ ?_, fun a b _ _ ↦ ?_⟩
    · have hy_mem : y.1.val = 1 ∨ y.1.val = 3 ∨ y.1.val = 5 := (mem_subY_iff y.1).1 y.2
      exact Subtype.ext (hY_min y.1 hy_mem ((Subalgebra.coe_le_iff _).1 hy))
    · have ha_mem : a.1.val = 1 ∨ a.1.val = 3 ∨ a.1.val = 5 := (mem_subY_iff a.1).1 a.2
      have hb_mem : b.1.val = 1 ∨ b.1.val = 3 ∨ b.1.val = 5 := (mem_subY_iff b.1).1 b.2
      rw [Subalgebra.coe_le_iff, Subalgebra.coe_le_iff]
      exact hY_lin a.1 b.1 ha_mem hb_mem
  · intro x; rw [mem_subY₀_iff, mem_subY_iff]
    constructor
    · rintro (h0 | h1)
      · exact Or.inr (TailPlusWithoutZeroCounterexample.ext h0)
      · exact Or.inl h1
    · rintro (h1 | h0)
      · exact Or.inr h1
      · exact Or.inl (congrArg val h0)
  · rw [mem_subY_iff]; decide
  · intro x _; exact BoundedLAlgebra.zero_le x
  · intro a b ha hb
    rw [mem_subY_iff] at ha hb
    exact hnY_lin a b ha hb

/-- `TailPlusWithoutZeroCounterexample` does not have a tail (`¬ HasTail`), as its unique
minimal element `0` has incomparable elements `1, 2` above it. -/
theorem not_hasTail : ¬ HasTail TailPlusWithoutZeroCounterexample := by
  rintro ⟨⟨z⟩, hz_min, hz_lin⟩
  have hz0 : (⟨z⟩ : TailPlusWithoutZeroCounterexample) = ⟨0⟩ :=
    (hz_min ⟨0⟩ (BoundedLAlgebra.zero_le _)).symm
  have h12 := hz_lin ⟨1⟩ ⟨2⟩ (hz0 ▸ BoundedLAlgebra.zero_le _) (hz0 ▸ BoundedLAlgebra.zero_le _)
  exact absurd h12 (by decide)

/-- Removing `0` from `TailPlusWithoutZeroCounterexample` breaks `IsTailPlus`, proving that
Lemma 4.13 alone does not preserve `IsTailPlus` inductively. -/
theorem withoutZero_not_isTailPlus :
    ¬ IsTailPlus (withoutZeroSubalgebra (X := TailPlusWithoutZeroCounterexample)) := by
  let W := withoutZeroSubalgebra (X := TailPlusWithoutZeroCounterexample)
  let e1 : W := ⟨⟨1⟩, mem_withoutZeroSubalgebra.2 (by decide)⟩
  let e2 : W := ⟨⟨2⟩, mem_withoutZeroSubalgebra.2 (by decide)⟩
  have h1_min : ∀ y : W, y ≤ e1 → y = e1 := fun y hy ↦ by
    have hle1 : ∀ x : TailPlusWithoutZeroCounterexample, x ≠ 0 → x ≤ ⟨1⟩ → x = ⟨1⟩ := by
      decide
    exact Subtype.ext (hle1 y.1 (mem_withoutZeroSubalgebra.1 y.2) ((Subalgebra.coe_le_iff _).1 hy))
  have h2_min : ∀ y : W, y ≤ e2 → y = e2 := fun y hy ↦ by
    have hle2 : ∀ x : TailPlusWithoutZeroCounterexample, x ≠ 0 → x ≤ ⟨2⟩ → x = ⟨2⟩ := by
      decide
    exact Subtype.ext (hle2 y.1 (mem_withoutZeroSubalgebra.1 y.2) ((Subalgebra.coe_le_iff _).1 hy))
  have hno_tail : ∀ z : TailPlusWithoutZeroCounterexample, z ≠ 0 →
      (∀ y : TailPlusWithoutZeroCounterexample, y ≠ 0 → y ≤ z → y = z) →
      ¬ (∀ a b : TailPlusWithoutZeroCounterexample,
          a ≠ 0 → b ≠ 0 → z ≤ a → z ≤ b → a ≤ b ∨ b ≤ a) := by
    decide
  rintro ⟨_, htp⟩
  rcases htp with ⟨z, hz_min, hz_lin⟩ | ⟨U, U₀, w₀, _, _, hU₀, hw₀_not, hw₀_min, hlin⟩
  · refine hno_tail z.1 (mem_withoutZeroSubalgebra.1 z.2) ?_ ?_
    · intro y hy0 hyz
      have hyW : y ∈ W := mem_withoutZeroSubalgebra.2 hy0
      exact congrArg Subtype.val (hz_min ⟨y, hyW⟩ ((Subalgebra.coe_le_iff _).2 hyz))
    · intro a b ha0 hb0 hza hzb
      have haW : a ∈ W := mem_withoutZeroSubalgebra.2 ha0
      have hbW : b ∈ W := mem_withoutZeroSubalgebra.2 hb0
      rcases hz_lin ⟨a, haW⟩ ⟨b, hbW⟩ ((Subalgebra.coe_le_iff _).2 hza)
          ((Subalgebra.coe_le_iff _).2 hzb) with h | h
      · exact Or.inl ((Subalgebra.coe_le_iff _).1 h)
      · exact Or.inr ((Subalgebra.coe_le_iff _).1 h)
  · have h12 : ¬ (e1 ≤ e2 ∨ e2 ≤ e1) := by
      rw [Subalgebra.coe_le_iff, Subalgebra.coe_le_iff]; decide
    have hmem : e1 ∈ U ∨ e2 ∈ U := by
      by_contra hnone
      push Not at hnone
      exact h12 (hlin e1 e2 hnone.1 hnone.2)
    rcases hmem with h1 | h2
    · have hw1 : w₀ = e1 := h1_min w₀ (hw₀_min e1 ((hU₀ e1).2 (Or.inl h1)))
      exact hw₀_not (hw1 ▸ h1)
    · have hw2 : w₀ = e2 := h2_min w₀ (hw₀_min e2 ((hU₀ e2).2 (Or.inl h2)))
      exact hw₀_not (hw2 ▸ h2)

end TailPlusWithoutZeroCounterexample

end InductionGapCounterexample

end Papers.arxiv_2512_08579
