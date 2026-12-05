module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor H. Fernandes, Jörg Koppitz, Tiwadee
   Musunthia, "Presentations for monoids of endomorphisms of a star graph", arXiv:2501.00222,
   https://arxiv.org/abs/2501.00222v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Endomorphism
public import PaperLib.GroupTheory.Semigroup.PartialTransformation.Generation

import Mathlib.Data.Fintype.Perm

/-!
# Descriptions and Regularity of Endomorphism Monoids of a Star Graph

Explicit descriptions, structural isomorphisms, cardinalities, small-`n` specializations,
automorphism groups, strict inclusion hierarchy, and von Neumann regularity of the five
endomorphism monoids of `SimpleGraph.starGraph (⟨0, hn⟩ : Fin n)` (`1 ≤ n`), following
V. H. Fernandes, J. Koppitz, and T. Musunthia (`arXiv:2501.00222v1`).

## Main declarations

- **Zero-fixing submonoids**: `Papers.arxiv_2501_00222.starPTZero`,
  `Papers.arxiv_2501_00222.starTZero`, `Papers.arxiv_2501_00222.starSymZero`,
  `Papers.arxiv_2501_00222.starTZero_le_starPTZero`,
  `Papers.arxiv_2501_00222.starSymZero_le_starTZero`,
  `Papers.arxiv_2501_00222.starPTZero_one`, `Papers.arxiv_2501_00222.starTZero_one`,
  `Papers.arxiv_2501_00222.starSymZero_one`,
  `Papers.arxiv_2501_00222.starPTZeroMulEquiv`,
  `Papers.arxiv_2501_00222.starTZeroMulEquiv`,
  `Papers.arxiv_2501_00222.starSymZeroMulEquiv`.
- **Elementary star maps & descriptions**: `Papers.arxiv_2501_00222.starFlip`,
  `Papers.arxiv_2501_00222.starFlip_cube_eq_self`, `Papers.arxiv_2501_00222.starConst`,
  `Papers.arxiv_2501_00222.starConst_mul_starConst`, `Papers.arxiv_2501_00222.starConst_sq`,
  `Papers.arxiv_2501_00222.starGraph_strongEndMonoid_eq_endMonoid`,
  `Papers.arxiv_2501_00222.mem_starGraph_endMonoid_iff`,
  `Papers.arxiv_2501_00222.mem_starGraph_strongWeakEndMonoid_iff`,
  `Papers.arxiv_2501_00222.mem_starGraph_weakEndMonoid_iff`,
  `Papers.arxiv_2501_00222.starPTZero_le_starGraph_weakEndMonoid`.
- **Cardinalities, automorphisms, strict chain & regularity**:
  `Papers.arxiv_2501_00222.card_starPTZero`, `Papers.arxiv_2501_00222.card_starTZero`,
  `Papers.arxiv_2501_00222.card_starSymZero`,
  `Papers.arxiv_2501_00222.card_starGraph_endMonoid`,
  `Papers.arxiv_2501_00222.card_starGraph_strongEndMonoid`,
  `Papers.arxiv_2501_00222.card_starGraph_strongWeakEndMonoid`,
  `Papers.arxiv_2501_00222.card_starGraph_strongWeakEndMonoid_one`,
  `Papers.arxiv_2501_00222.card_starGraph_weakEndMonoid`,
  `Papers.arxiv_2501_00222.starGraph_autSubmonoid_eq_starSymZero`,
  `Papers.arxiv_2501_00222.card_starGraph_autSubmonoid`,
  `Papers.arxiv_2501_00222.starGraph_autSubmonoid_lt_endMonoid`,
  `Papers.arxiv_2501_00222.starGraph_endMonoid_lt_strongWeakEndMonoid`,
  `Papers.arxiv_2501_00222.starGraph_strongWeakEndMonoid_lt_weakEndMonoid`,
  `Papers.arxiv_2501_00222.isRegular_starPTZero`,
  `Papers.arxiv_2501_00222.isRegular_starTZero`,
  `Papers.arxiv_2501_00222.isRegular_starGraph_endMonoid`,
  `Papers.arxiv_2501_00222.isRegular_starGraph_strongEndMonoid`,
  `Papers.arxiv_2501_00222.isRegular_starGraph_strongWeakEndMonoid`,
  `Papers.arxiv_2501_00222.isRegular_starGraph_weakEndMonoid`.

## Source correspondence

`main.tex` (`arXiv:2501.00222v1`):
- Introduction (`\label{presection}`, lines 152–170): star graph `starGraph (⟨0, hn⟩ : Fin n)`.
- Section 2 (`\label{basics}`, lines 342–357): `starPTZero`, `starTZero`, `starSymZero`, `n = 1`
  collapses, `MulEquiv`s (`2 ≤ n`), `starFlip`, `starConst`, and carrier descriptions of `sEnd`,
  `End`, `swEnd`, `wEnd`.
- Section 2 (`\label{basics}`, lines 359–374, 415): cardinalities, `n = 1, 2` specializations,
  `starGraph_autSubmonoid_eq_starSymZero`, and strict chain for `3 ≤ n`.
- Section 2, Theorem 2.1 (`\label{basics}`, lines 381–409): `isRegular_starTZero`,
  `isRegular_starGraph_endMonoid`, `isRegular_starGraph_strongEndMonoid`,
  `isRegular_starGraph_strongWeakEndMonoid`, `isRegular_starGraph_weakEndMonoid`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2501_00222

open PaperLib SimpleGraph

/-! ### 1. Zero-Fixing Submonoids and Structural Equivalences -/

section ZeroFixingSubmonoids

private theorem finite_submonoid_endOp {X : Type*} [Finite X]
    (S : Submonoid (Function.End X)ᵐᵒᵖ) : Finite S := by
  have hfin : Finite (Function.End X) := Finite.of_equiv (X → X) (Equiv.refl _)
  have hfinOp : Finite (Function.End X)ᵐᵒᵖ := Finite.of_equiv (Function.End X) MulOpposite.opEquiv
  exact Subtype.finite

/-- The submonoid `PT⁰_{n-1}` of `(Function.End (Fin n))ᵐᵒᵖ` fixing `⟨0, hn⟩`. -/
def starPTZero (n : ℕ) (hn : 1 ≤ n) : Submonoid (Function.End (Fin n))ᵐᵒᵖ :=
  Semigroup.zeroFixSubmonoid (Fin n) ⟨0, hn⟩
/-- Definitional unfolding of `SimpleGraph.starPTZero`. -/
theorem starPTZero_def (n : ℕ) (hn : 1 ≤ n) :
    starPTZero n hn = Semigroup.zeroFixSubmonoid (Fin n) ⟨0, hn⟩ := rfl
@[simp, grind =] theorem mem_starPTZero_iff {n : ℕ} {hn : 1 ≤ n} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ starPTZero n hn ↔ α.unop ⟨0, hn⟩ = ⟨0, hn⟩ := Iff.rfl
/-- Pointwise extensionality for elements of `SimpleGraph.starPTZero`. -/
theorem starPTZero_ext {n : ℕ} {hn : 1 ≤ n} {α β : starPTZero n hn}
    (h : ∀ i : Fin n, α.1.unop i = β.1.unop i) : α = β := Subtype.ext (endOp_ext h)
/-- Finiteness of `SimpleGraph.starPTZero n hn`. -/
instance instFiniteStarPTZero (n : ℕ) (hn : 1 ≤ n) : Finite (starPTZero n hn) :=
  finite_submonoid_endOp _
/-- Classical `Fintype` instance on `SimpleGraph.starPTZero n hn`. -/
noncomputable instance instFintypeStarPTZero (n : ℕ) (hn : 1 ≤ n) : Fintype (starPTZero n hn) :=
  Fintype.ofFinite _

/-- The submonoid `T⁰_{n-1}` of `(Function.End (Fin n))ᵐᵒᵖ` fixing `⟨0, hn⟩` and preserving
`{⟨0, hn⟩}ᶜ`. -/
def starTZero (n : ℕ) (hn : 1 ≤ n) : Submonoid (Function.End (Fin n))ᵐᵒᵖ where
  carrier := {α | α.unop ⟨0, hn⟩ = ⟨0, hn⟩ ∧ ∀ i : Fin n, i ≠ ⟨0, hn⟩ → α.unop i ≠ ⟨0, hn⟩}
  one_mem' := ⟨rfl, fun _ hi ↦ hi⟩
  mul_mem' {α β} hα hβ :=
    ⟨by rw [endOp_mul_apply, hα.1, hβ.1], fun i hi ↦ hβ.2 (α.unop i) (hα.2 i hi)⟩
/-- Definitional carrier formula for `SimpleGraph.starTZero`. -/
theorem starTZero_def (n : ℕ) (hn : 1 ≤ n) :
    (starTZero n hn : Set (Function.End (Fin n))ᵐᵒᵖ) =
      {α | α.unop ⟨0, hn⟩ = ⟨0, hn⟩ ∧ ∀ i : Fin n, i ≠ ⟨0, hn⟩ → α.unop i ≠ ⟨0, hn⟩} := rfl
@[simp, grind =] theorem mem_starTZero_iff {n : ℕ} {hn : 1 ≤ n} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ starTZero n hn ↔
      α.unop ⟨0, hn⟩ = ⟨0, hn⟩ ∧ ∀ i : Fin n, i ≠ ⟨0, hn⟩ → α.unop i ≠ ⟨0, hn⟩ := Iff.rfl
/-- Pointwise extensionality for elements of `SimpleGraph.starTZero`. -/
theorem starTZero_ext {n : ℕ} {hn : 1 ≤ n} {α β : starTZero n hn}
    (h : ∀ i : Fin n, α.1.unop i = β.1.unop i) : α = β := Subtype.ext (endOp_ext h)
/-- Finiteness of `SimpleGraph.starTZero n hn`. -/
instance instFiniteStarTZero (n : ℕ) (hn : 1 ≤ n) : Finite (starTZero n hn) :=
  finite_submonoid_endOp _
/-- Classical `Fintype` instance on `SimpleGraph.starTZero n hn`. -/
noncomputable instance instFintypeStarTZero (n : ℕ) (hn : 1 ≤ n) : Fintype (starTZero n hn) :=
  Fintype.ofFinite _

/-- The submonoid `S⁰_{n-1}` of `(Function.End (Fin n))ᵐᵒᵖ` of bijective elements of
`starTZero n hn`. -/
def starSymZero (n : ℕ) (hn : 1 ≤ n) : Submonoid (Function.End (Fin n))ᵐᵒᵖ where
  carrier := {α | Function.Bijective α.unop ∧ α ∈ starTZero n hn}
  one_mem' := ⟨Function.bijective_id, (starTZero n hn).one_mem⟩
  mul_mem' hα hβ := ⟨hβ.1.comp hα.1, (starTZero n hn).mul_mem hα.2 hβ.2⟩
/-- Definitional carrier formula for `SimpleGraph.starSymZero`. -/
theorem starSymZero_def (n : ℕ) (hn : 1 ≤ n) :
    (starSymZero n hn : Set (Function.End (Fin n))ᵐᵒᵖ) =
      {α | Function.Bijective α.unop ∧ α ∈ starTZero n hn} := rfl
@[simp, grind =] theorem mem_starSymZero_iff {n : ℕ} {hn : 1 ≤ n} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ starSymZero n hn ↔ Function.Bijective α.unop ∧ α ∈ starTZero n hn := Iff.rfl
/-- Pointwise extensionality for elements of `SimpleGraph.starSymZero`. -/
theorem starSymZero_ext {n : ℕ} {hn : 1 ≤ n} {α β : starSymZero n hn}
    (h : ∀ i : Fin n, α.1.unop i = β.1.unop i) : α = β := Subtype.ext (endOp_ext h)
/-- Finiteness of `SimpleGraph.starSymZero n hn`. -/
instance instFiniteStarSymZero (n : ℕ) (hn : 1 ≤ n) : Finite (starSymZero n hn) :=
  finite_submonoid_endOp _
/-- Classical `Fintype` instance on `SimpleGraph.starSymZero n hn`. -/
noncomputable instance instFintypeStarSymZero (n : ℕ) (hn : 1 ≤ n) :
    Fintype (starSymZero n hn) := Fintype.ofFinite _

/-- Every leaf-preserving zero-fixing transformation lies in `starPTZero n hn`. -/
theorem starTZero_le_starPTZero {n : ℕ} (hn : 1 ≤ n) : starTZero n hn ≤ starPTZero n hn :=
  fun _ h ↦ h.1
/-- Every zero-fixing permutation lies in `starTZero n hn`. -/
theorem starSymZero_le_starTZero {n : ℕ} (hn : 1 ≤ n) : starSymZero n hn ≤ starTZero n hn :=
  fun _ h ↦ h.2

private lemma subsingleton_endOp_fin1 : Subsingleton (Function.End (Fin 1))ᵐᵒᵖ :=
  ⟨fun _ _ ↦ endOp_ext fun _ ↦ Subsingleton.elim _ _⟩
/-- For `n = 1`, `starSymZero 1 le_rfl = ⊤`. -/
theorem starSymZero_one : starSymZero 1 le_rfl = ⊤ := by
  have := subsingleton_endOp_fin1; rw [Submonoid.eq_top_iff']
  intro α; rw [Subsingleton.elim α 1]; exact (starSymZero 1 le_rfl).one_mem
/-- For `n = 1`, `starTZero 1 le_rfl = ⊤`. -/
theorem starTZero_one : starTZero 1 le_rfl = ⊤ :=
  eq_top_mono (starSymZero_le_starTZero le_rfl) starSymZero_one
/-- For `n = 1`, `starPTZero 1 le_rfl = ⊤`. -/
theorem starPTZero_one : starPTZero 1 le_rfl = ⊤ :=
  eq_top_mono (starTZero_le_starPTZero le_rfl) starTZero_one

/-- Bijection `Option (Fin (n - 1)) ≃ Fin n` sending `none ↦ ⟨0, hn⟩` and `some j ↦ ⟨j.1 + 1, _⟩`.
-/
def starOptionEquiv (n : ℕ) (hn : 1 ≤ n) : Option (Fin (n - 1)) ≃ Fin n where
  toFun | none => ⟨0, hn⟩ | some j => ⟨j.1 + 1, by omega⟩
  invFun i := if hi : i.1 = 0 then none else some ⟨i.1 - 1, by omega⟩
  left_inv
    | none => rfl
    | some j => by
      have hne : j.1 + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte, Option.some.injEq]; exact Fin.ext (by dsimp only; omega)
  right_inv i := by
    by_cases hi : i.1 = 0 <;> simp only [hi, ↓reduceDIte]
    · exact Fin.ext hi.symm
    · exact Fin.ext (by dsimp only; omega)

/-- Canonical monoid isomorphism identifying `starPTZero n (by omega)` for `2 ≤ n` with
`PartialTransformation (Fin (n - 1))`. -/
def starPTZeroMulEquiv (n : ℕ) (hn : 2 ≤ n) :
    starPTZero n (by omega) ≃* PartialTransformation (Fin (n - 1)) :=
  (PartialTransformation.mulEquivZeroFix.trans
    (Semigroup.zeroFixSubmonoidCongr (starOptionEquiv n (by omega)) rfl)).symm

@[simp, grind =] theorem starPTZeroMulEquiv_apply_eq_some_iff {n : ℕ} (hn : 2 ≤ n)
    (α : starPTZero n (by omega)) (j k : Fin (n - 1)) :
    starPTZeroMulEquiv n hn α j = some k ↔
      α.1.unop ⟨j.1 + 1, by omega⟩ = ⟨k.1 + 1, by omega⟩ := by
  let e := starOptionEquiv n (by omega)
  let c := Semigroup.zeroFixSubmonoidCongr e (rfl : e none = ⟨0, by omega⟩)
  let α' : Semigroup.zeroFixSubmonoid (Fin n) (e none) := α
  have h1 : starPTZeroMulEquiv n hn α j = some k ↔ (c.symm α').1.unop (some j) = some k :=
    Iff.rfl
  have happ : α.1.unop (e (some j)) = e ((c.symm α').1.unop (some j)) := by
    have hcongr := Semigroup.zeroFixSubmonoidCongr_apply_unop e rfl (c.symm α') (e (some j))
    rwa [c.apply_symm_apply, e.symm_apply_apply] at hcongr
  rw [h1, ← e.injective.eq_iff, ← happ]; rfl

@[grind =] theorem mem_dom_starPTZeroMulEquiv_iff {n : ℕ} (hn : 2 ≤ n)
    (α : starPTZero n (by omega)) (j : Fin (n - 1)) :
    j ∈ (starPTZeroMulEquiv n hn α).dom ↔ α.1.unop ⟨j.1 + 1, by omega⟩ ≠ ⟨0, by omega⟩ := by
  rw [PartialTransformation.mem_dom_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hne ↦ ?_⟩
  · rw [starPTZeroMulEquiv_apply_eq_some_iff] at hk; rw [hk]; simp
  · have hval : (α.1.unop ⟨j.1 + 1, by omega⟩).1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
    exact ⟨⟨(α.1.unop ⟨j.1 + 1, by omega⟩).1 - 1, by omega⟩,
      (starPTZeroMulEquiv_apply_eq_some_iff hn α j _).mpr (Fin.ext (by dsimp only; omega))⟩

@[simp, grind =] theorem starPTZeroMulEquiv_symm_apply_zero {n : ℕ} (hn : 2 ≤ n)
    (p : PartialTransformation (Fin (n - 1))) :
    (((starPTZeroMulEquiv n hn).symm p : starPTZero n (by omega)) :
      (Function.End (Fin n))ᵐᵒᵖ).unop ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
  mem_starPTZero_iff.mp ((starPTZeroMulEquiv n hn).symm p).2

@[simp, grind =] theorem starPTZeroMulEquiv_symm_apply_succ_eq_zero_iff {n : ℕ} (hn : 2 ≤ n)
    (p : PartialTransformation (Fin (n - 1))) (j : Fin (n - 1)) :
    (((starPTZeroMulEquiv n hn).symm p : starPTZero n (by omega)) :
      (Function.End (Fin n))ᵐᵒᵖ).unop ⟨j.1 + 1, by omega⟩ = ⟨0, by omega⟩ ↔ j ∉ p.dom := by
  have hdom := mem_dom_starPTZeroMulEquiv_iff hn ((starPTZeroMulEquiv n hn).symm p) j
  rw [MulEquiv.apply_symm_apply] at hdom
  exact ⟨fun h hj ↦ hdom.mp hj h, fun hj ↦ Decidable.byContradiction fun hne ↦ hj (hdom.mpr hne)⟩

@[simp, grind =] theorem starPTZeroMulEquiv_symm_apply_succ_eq_succ_iff {n : ℕ} (hn : 2 ≤ n)
    (p : PartialTransformation (Fin (n - 1))) (j k : Fin (n - 1)) :
    (((starPTZeroMulEquiv n hn).symm p : starPTZero n (by omega)) :
      (Function.End (Fin n))ᵐᵒᵖ).unop ⟨j.1 + 1, by omega⟩ = ⟨k.1 + 1, by omega⟩ ↔
        p j = some k := by
  have hmem := starPTZeroMulEquiv_apply_eq_some_iff hn ((starPTZeroMulEquiv n hn).symm p) j k
  rw [MulEquiv.apply_symm_apply] at hmem; exact hmem.symm

/-- Canonical monoid isomorphism identifying `starTZero n (by omega)` for `2 ≤ n` with
`(Function.End (Fin (n - 1)))ᵐᵒᵖ`. -/
def starTZeroMulEquiv (n : ℕ) (hn : 2 ≤ n) :
    starTZero n (by omega) ≃* (Function.End (Fin (n - 1)))ᵐᵒᵖ where
  toFun α := MulOpposite.op fun j : Fin (n - 1) ↦
    have hpos : 0 < (α.1.unop ⟨j.1 + 1, by omega⟩).1 :=
      Nat.pos_of_ne_zero fun h0 ↦ α.2.2 ⟨j.1 + 1, by omega⟩ (by simp) (Fin.ext h0)
    ⟨(α.1.unop ⟨j.1 + 1, by omega⟩).1 - 1, by omega⟩
  invFun f :=
    ⟨MulOpposite.op fun i : Fin n ↦
      if hi : i.1 = 0 then ⟨0, by omega⟩ else ⟨(f.unop ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩,
      ⟨rfl, fun i hi ↦ by
        have h0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
        change (if hi' : i.1 = 0 then (⟨0, by omega⟩ : Fin n)
          else ⟨(f.unop ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩) ≠ ⟨0, by omega⟩; simp [h0]⟩⟩
  left_inv α := starTZero_ext fun i ↦ by
    by_cases hi : i.1 = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi]; exact α.2.1.symm
    · have hi_ne : i ≠ ⟨0, by omega⟩ := fun h ↦ hi (congrArg Fin.val h)
      have hα_pos : 0 < (α.1.unop i).1 := Nat.pos_of_ne_zero fun h0 ↦ α.2.2 i hi_ne (Fin.ext h0)
      change (if hi' : i.1 = 0 then (⟨0, by omega⟩ : Fin n) else _) = α.1.unop i
      simp only [hi, ↓reduceDIte]
      have hidx : (⟨(⟨i.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩ : Fin n) = i :=
        Fin.ext (by dsimp only; omega)
      have hαi := congrArg (fun x ↦ (α.1.unop x).1) hidx; refine Fin.ext ?_
      change (α.1.unop ⟨(⟨i.1 - 1, by omega⟩ : Fin (n - 1)).1 + 1, by omega⟩).1 - 1 + 1 =
        (α.1.unop i).1; omega
  right_inv f := endOp_ext fun j ↦ by
    have hne : j.1 + 1 ≠ 0 := by omega
    refine Fin.ext ?_
    change ((if hi : j.1 + 1 = 0 then (⟨0, by omega⟩ : Fin n)
      else ⟨(f.unop ⟨j.1 + 1 - 1, by omega⟩).1 + 1, by omega⟩).1 - 1) = (f.unop j).1
    simp only [hne, ↓reduceDIte]
    have hj : (⟨j.1 + 1 - 1, by omega⟩ : Fin (n - 1)) = j := Fin.ext (by dsimp only; omega)
    have hfj := congrArg (fun k ↦ (f.unop k).1) hj
    change (f.unop ⟨j.1 + 1 - 1, by omega⟩).1 + 1 - 1 = (f.unop j).1; omega
  map_mul' α β := endOp_ext fun j ↦ by
    have hα_pos : 0 < (α.1.unop ⟨j.1 + 1, by omega⟩).1 :=
      Nat.pos_of_ne_zero fun h0 ↦ α.2.2 ⟨j.1 + 1, by omega⟩ (by simp) (Fin.ext h0)
    have hidx : (⟨(α.1.unop ⟨j.1 + 1, by omega⟩).1 - 1 + 1, by omega⟩ : Fin n) =
        α.1.unop ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    exact Fin.ext (congrArg (fun x ↦ (β.1.unop x).1 - 1) hidx.symm)

@[simp, grind =] theorem starTZeroMulEquiv_apply {n : ℕ} (hn : 2 ≤ n) (α : starTZero n (by omega))
    (j : Fin (n - 1)) :
    (starTZeroMulEquiv n hn α).unop j = ⟨(α.1.unop ⟨j.1 + 1, by omega⟩).1 - 1, by omega⟩ := rfl

@[simp, grind =] theorem starTZeroMulEquiv_symm_apply_zero {n : ℕ} (hn : 2 ≤ n)
    (f : (Function.End (Fin (n - 1)))ᵐᵒᵖ) :
    (((starTZeroMulEquiv n hn).symm f : starTZero n (by omega)) :
      (Function.End (Fin n))ᵐᵒᵖ).unop ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl

@[simp, grind =] theorem starTZeroMulEquiv_symm_apply_succ {n : ℕ} (hn : 2 ≤ n)
    (f : (Function.End (Fin (n - 1)))ᵐᵒᵖ) (j : Fin (n - 1)) :
    (((starTZeroMulEquiv n hn).symm f : starTZero n (by omega)) :
      (Function.End (Fin n))ᵐᵒᵖ).unop ⟨j.1 + 1, by omega⟩ = ⟨(f.unop j).1 + 1, by omega⟩ := by
  have hne : j.1 + 1 ≠ 0 := by omega
  change (if hi : j.1 + 1 = 0 then (⟨0, by omega⟩ : Fin n)
    else ⟨(f.unop ⟨j.1 + 1 - 1, by omega⟩).1 + 1, by omega⟩) = ⟨(f.unop j).1 + 1, by omega⟩
  simp only [hne, ↓reduceDIte]
  have hj : (⟨j.1 + 1 - 1, by omega⟩ : Fin (n - 1)) = j := Fin.ext (by dsimp only; omega)
  exact congrArg (fun k : Fin (n - 1) ↦ (⟨(f.unop k).1 + 1, by omega⟩ : Fin n)) hj

/-- Canonical monoid isomorphism identifying `starSymZero n (by omega)` for `2 ≤ n` with
`(Equiv.Perm (Fin (n - 1)))ᵐᵒᵖ`. -/
noncomputable def starSymZeroMulEquiv (n : ℕ) (hn : 2 ≤ n) :
    starSymZero n (by omega) ≃* (Equiv.Perm (Fin (n - 1)))ᵐᵒᵖ where
  toFun α :=
    let e : Fin n ≃ Fin n := Equiv.ofBijective α.1.unop α.2.1
    let α' : starTZero n (by omega) := ⟨α.1, α.2.2⟩
    let β' : starTZero n (by omega) :=
      ⟨MulOpposite.op (e.symm : Fin n → Fin n), e.symm_apply_eq.mpr α.2.2.1.symm,
        fun i hi h0 ↦ hi ((e.symm_apply_eq.mp h0).trans α.2.2.1)⟩
    have hαβ : starTZeroMulEquiv n hn α' * starTZeroMulEquiv n hn β' = 1 := by
      rw [← map_mul, show α' * β' = 1 from starTZero_ext e.symm_apply_apply, map_one]
    have hβα : starTZeroMulEquiv n hn β' * starTZeroMulEquiv n hn α' = 1 := by
      rw [← map_mul, show β' * α' = 1 from starTZero_ext e.apply_symm_apply, map_one]
    MulOpposite.op
      { toFun := (starTZeroMulEquiv n hn α').unop
        invFun := (starTZeroMulEquiv n hn β').unop
        left_inv := fun j ↦ congrArg (fun γ : (Function.End (Fin (n - 1)))ᵐᵒᵖ ↦ γ.unop j) hαβ
        right_inv := fun j ↦ congrArg (fun γ : (Function.End (Fin (n - 1)))ᵐᵒᵖ ↦ γ.unop j) hβα }
  invFun σ :=
    let f : (Function.End (Fin (n - 1)))ᵐᵒᵖ := MulOpposite.op ⇑σ.unop
    let g : (Function.End (Fin (n - 1)))ᵐᵒᵖ := MulOpposite.op ⇑σ.unop.symm
    let α' := (starTZeroMulEquiv n hn).symm f
    let β' := (starTZeroMulEquiv n hn).symm g
    have hαβ : α' * β' = 1 := by
      rw [← map_mul, show f * g = 1 from endOp_ext σ.unop.symm_apply_apply, map_one]
    have hβα : β' * α' = 1 := by
      rw [← map_mul, show g * f = 1 from endOp_ext σ.unop.apply_symm_apply, map_one]
    have hbij : Function.Bijective α'.1.unop :=
      Function.bijective_iff_has_inverse.mpr ⟨β'.1.unop,
        fun i ↦ congrArg (fun γ : starTZero n (by omega) ↦ γ.1.unop i) hαβ,
        fun i ↦ congrArg (fun γ : starTZero n (by omega) ↦ γ.1.unop i) hβα⟩
    ⟨α'.1, hbij, α'.2⟩
  left_inv α := starSymZero_ext fun i ↦ congrArg (fun γ : starTZero n (by omega) ↦ γ.1.unop i)
    ((starTZeroMulEquiv n hn).left_inv ⟨α.1, α.2.2⟩)
  right_inv σ := MulOpposite.unop_injective (Equiv.ext fun j ↦
    congrArg (fun γ : (Function.End (Fin (n - 1)))ᵐᵒᵖ ↦ γ.unop j)
      ((starTZeroMulEquiv n hn).right_inv (MulOpposite.op (⇑σ.unop : Function.End (Fin (n - 1))))))
  map_mul' α β := MulOpposite.unop_injective (Equiv.ext fun j ↦
    congrArg (fun γ : (Function.End (Fin (n - 1)))ᵐᵒᵖ ↦ γ.unop j)
      ((starTZeroMulEquiv n hn).map_mul ⟨α.1, α.2.2⟩ ⟨β.1, β.2.2⟩))

@[simp, grind =] theorem starSymZeroMulEquiv_apply {n : ℕ} (hn : 2 ≤ n)
    (α : starSymZero n (by omega)) (j : Fin (n - 1)) :
    (starSymZeroMulEquiv n hn α).unop j = ⟨(α.1.unop ⟨j.1 + 1, by omega⟩).1 - 1, by omega⟩ := rfl

@[simp, grind =] theorem starSymZeroMulEquiv_symm_apply_zero {n : ℕ} (hn : 2 ≤ n)
    (σ : (Equiv.Perm (Fin (n - 1)))ᵐᵒᵖ) :
    (((starSymZeroMulEquiv n hn).symm σ : starSymZero n (by omega)) :
      (Function.End (Fin n))ᵐᵒᵖ).unop ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl

@[simp, grind =] theorem starSymZeroMulEquiv_symm_apply_succ {n : ℕ} (hn : 2 ≤ n)
    (σ : (Equiv.Perm (Fin (n - 1)))ᵐᵒᵖ) (j : Fin (n - 1)) :
    (((starSymZeroMulEquiv n hn).symm σ : starSymZero n (by omega)) :
      (Function.End (Fin n))ᵐᵒᵖ).unop ⟨j.1 + 1, by omega⟩ = ⟨(σ.unop j).1 + 1, by omega⟩ :=
  starTZeroMulEquiv_symm_apply_succ hn (MulOpposite.op (⇑σ.unop : Function.End (Fin (n - 1)))) j

end ZeroFixingSubmonoids

/-! ### 2. Elementary Star Transformations -/

section ElementaryStarMaps

/-- For `i : Fin n`, the transformation `α_i` on `Fin n` sending `⟨0, hn⟩` to `i` and every
`x ≠ ⟨0, hn⟩` to `⟨0, hn⟩`, realized in `(Function.End (Fin n))ᵐᵒᵖ`. -/
def starFlip (n : ℕ) (hn : 1 ≤ n) (i : Fin n) : (Function.End (Fin n))ᵐᵒᵖ :=
  MulOpposite.op (fun x ↦ if x = ⟨0, hn⟩ then i else ⟨0, hn⟩)

/-- Definitional unfolding of `SimpleGraph.starFlip`. -/
theorem starFlip_def (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    starFlip n hn i = MulOpposite.op (fun x ↦ if x = ⟨0, hn⟩ then i else ⟨0, hn⟩) := rfl

@[simp, grind =] theorem starFlip_apply (n : ℕ) (hn : 1 ≤ n) (i x : Fin n) :
    (starFlip n hn i).unop x = if x = ⟨0, hn⟩ then i else ⟨0, hn⟩ := rfl

/-- `SimpleGraph.starFlip` sends `⟨0, hn⟩` to `i`. -/
theorem starFlip_apply_zero (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    (starFlip n hn i).unop ⟨0, hn⟩ = i := by simp

/-- `SimpleGraph.starFlip` sends every `x ≠ ⟨0, hn⟩` to `⟨0, hn⟩`. -/
theorem starFlip_apply_of_ne {n : ℕ} (hn : 1 ≤ n) (i : Fin n) {x : Fin n} (hx : x ≠ ⟨0, hn⟩) :
    (starFlip n hn i).unop x = ⟨0, hn⟩ := by simp [hx]

/-- Pointwise evaluation of `(starFlip n hn i) ^ 2` when `i ≠ ⟨0, hn⟩`. -/
theorem starFlip_sq_apply {n : ℕ} (hn : 1 ≤ n) {i : Fin n} (hi : i ≠ ⟨0, hn⟩) (x : Fin n) :
    ((starFlip n hn i) ^ 2).unop x = if x = ⟨0, hn⟩ then ⟨0, hn⟩ else i := by
  rw [sq, endOp_mul_apply]; by_cases hx : x = ⟨0, hn⟩ <;> simp [hx, hi]

/-- For `i ≠ ⟨0, hn⟩`, `starFlip n hn i ^ 2` lies in `starTZero n hn`. -/
theorem starFlip_sq_mem_starTZero {n : ℕ} (hn : 1 ≤ n) {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    starFlip n hn i ^ 2 ∈ starTZero n hn := by
  rw [mem_starTZero_iff]
  exact ⟨by rw [starFlip_sq_apply hn hi]; simp, fun x hx ↦ by
    rw [starFlip_sq_apply hn hi]; simpa [hx] using hi⟩

/-- For `i ≠ ⟨0, hn⟩`, `starFlip n hn i` satisfies the cubic identity `α_i ^ 3 = α_i`. -/
theorem starFlip_cube_eq_self {n : ℕ} (hn : 1 ≤ n) {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    starFlip n hn i ^ 3 = starFlip n hn i := by
  refine endOp_ext fun x ↦ ?_
  rw [pow_succ, endOp_mul_apply, starFlip_sq_apply hn hi]
  by_cases hx : x = ⟨0, hn⟩ <;> simp [hx, hi]

/-- The constant transformation `ε_i` on `Fin n` with value `i` in `(Function.End (Fin n))ᵐᵒᵖ`. -/
def starConst (n : ℕ) (i : Fin n) : (Function.End (Fin n))ᵐᵒᵖ := MulOpposite.op (fun _ ↦ i)

/-- Definitional unfolding of `SimpleGraph.starConst`. -/
theorem starConst_def (n : ℕ) (i : Fin n) : starConst n i = MulOpposite.op (fun _ ↦ i) := rfl

@[simp, grind =] theorem starConst_apply (n : ℕ) (i x : Fin n) : (starConst n i).unop x = i := rfl

/-- Right-zero law among constant transformations in left-to-right composition order. -/
@[simp, grind =] theorem starConst_mul_starConst (n : ℕ) (i j : Fin n) :
    starConst n i * starConst n j = starConst n j := endOp_ext fun _ ↦ rfl

/-- Every constant transformation `starConst n i` satisfies `ε_i ^ 2 = ε_i`. -/
@[simp, grind =] theorem starConst_sq (n : ℕ) (i : Fin n) : starConst n i ^ 2 = starConst n i := by
  rw [sq, starConst_mul_starConst]

end ElementaryStarMaps

/-! ### 3. Explicit Descriptions of `sEnd`, `End`, `swEnd`, and `wEnd` on `starGraph` -/

section StarGraphDescriptions

/-- Scoped finiteness of multiplicative opposite `αᵐᵒᵖ` on finite types. -/
scoped instance instFiniteMulOpposite {α : Type*} [Finite α] : Finite αᵐᵒᵖ :=
  Finite.of_equiv α MulOpposite.opEquiv

/-- Finiteness of `(starGraph r).endMonoid` on a finite vertex type. -/
scoped instance instFiniteStarGraphEndMonoid {V : Type*} [Finite V] (r : V) :
    Finite (starGraph r).endMonoid := finite_submonoid_endOp _
/-- Classical `Fintype` instance on `(starGraph r).endMonoid`. -/
noncomputable scoped instance instFintypeStarGraphEndMonoid {V : Type*} [Fintype V] (r : V) :
    Fintype (starGraph r).endMonoid := Fintype.ofFinite _
/-- Finiteness of `(starGraph r).strongEndMonoid` on a finite vertex type. -/
scoped instance instFiniteStarGraphStrongEndMonoid {V : Type*} [Finite V] (r : V) :
    Finite (starGraph r).strongEndMonoid := finite_submonoid_endOp _
/-- Classical `Fintype` instance on `(starGraph r).strongEndMonoid`. -/
noncomputable scoped instance instFintypeStarGraphStrongEndMonoid {V : Type*} [Fintype V] (r : V) :
    Fintype (starGraph r).strongEndMonoid := Fintype.ofFinite _
/-- Finiteness of `(starGraph r).strongWeakEndMonoid` on a finite vertex type. -/
scoped instance instFiniteStarGraphStrongWeakEndMonoid {V : Type*} [Finite V] (r : V) :
    Finite (starGraph r).strongWeakEndMonoid := finite_submonoid_endOp _
/-- Classical `Fintype` instance on `(starGraph r).strongWeakEndMonoid`. -/
noncomputable scoped instance instFintypeStarGraphStrongWeakEndMonoid
    {V : Type*} [Fintype V] (r : V) :
    Fintype (starGraph r).strongWeakEndMonoid := Fintype.ofFinite _
/-- Finiteness of `(starGraph r).weakEndMonoid` on a finite vertex type. -/
scoped instance instFiniteStarGraphWeakEndMonoid {V : Type*} [Finite V] (r : V) :
    Finite (starGraph r).weakEndMonoid := finite_submonoid_endOp _
/-- Classical `Fintype` instance on `(starGraph r).weakEndMonoid`. -/
noncomputable scoped instance instFintypeStarGraphWeakEndMonoid {V : Type*} [Fintype V] (r : V) :
    Fintype (starGraph r).weakEndMonoid := Fintype.ofFinite _
/-- Finiteness of `(starGraph r).autSubmonoid` on a finite vertex type. -/
scoped instance instFiniteStarGraphAutSubmonoid {V : Type*} [Finite V] (r : V) :
    Finite (starGraph r).autSubmonoid := finite_submonoid_endOp _
/-- Classical `Fintype` instance on `(starGraph r).autSubmonoid`. -/
noncomputable scoped instance instFintypeStarGraphAutSubmonoid {V : Type*} [Fintype V] (r : V) :
    Fintype (starGraph r).autSubmonoid := Fintype.ofFinite _

/-- Every transformation in `starTZero n hn` is an endomorphism of `starGraph ⟨0, hn⟩`. -/
theorem starTZero_le_starGraph_endMonoid {n : ℕ} (hn : 1 ≤ n) :
    starTZero n hn ≤ (starGraph (⟨0, hn⟩ : Fin n)).endMonoid := by
  intro α hα u v huv; rw [starGraph_adj] at huv ⊢
  rcases huv.2 with rfl | rfl
  · exact ⟨fun heq ↦ hα.2 v huv.1.symm (heq.symm.trans hα.1), Or.inl hα.1⟩
  · exact ⟨fun heq ↦ hα.2 u huv.1 (heq.trans hα.1), Or.inr hα.1⟩

/-- For every `i ≠ ⟨0, hn⟩`, `starFlip n hn i` is an endomorphism of `starGraph ⟨0, hn⟩`. -/
theorem starFlip_mem_starGraph_endMonoid {n : ℕ} (hn : 1 ≤ n) {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    starFlip n hn i ∈ (starGraph (⟨0, hn⟩ : Fin n)).endMonoid := by
  intro u v huv; rw [starGraph_adj] at huv ⊢
  rcases huv.2 with rfl | rfl
  · simp [huv.1.symm, hi]
  · simp [huv.1, hi.symm]

/-- Explicit characterization of `(starGraph ⟨0, hn⟩).endMonoid`: its elements are precisely the
elements of `starTZero n hn` together with `starFlip n hn i` for `i ≠ ⟨0, hn⟩`. -/
theorem mem_starGraph_endMonoid_iff {n : ℕ} (hn : 1 ≤ n) {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ (starGraph (⟨0, hn⟩ : Fin n)).endMonoid ↔
      α ∈ starTZero n hn ∨ ∃ i ≠ ⟨0, hn⟩, α = starFlip n hn i := by
  refine ⟨fun hα ↦ ?_, fun h ↦ h.elim (fun hT ↦ starTZero_le_starGraph_endMonoid hn hT)
    fun ⟨_, hi, heq⟩ ↦ heq ▸ starFlip_mem_starGraph_endMonoid hn hi⟩
  by_cases h0 : α.unop ⟨0, hn⟩ = ⟨0, hn⟩
  · refine Or.inl ⟨h0, fun i hi ↦ ?_⟩
    have hadj := hα ⟨0, hn⟩ i (starGraph_adj.mpr ⟨Ne.symm hi, Or.inl rfl⟩)
    rw [h0, starGraph_adj_center_iff] at hadj; exact hadj.symm
  · refine Or.inr ⟨α.unop ⟨0, hn⟩, h0, endOp_ext fun x ↦ ?_⟩
    by_cases hx : x = ⟨0, hn⟩
    · simp [hx]
    · have hadj := hα ⟨0, hn⟩ x (starGraph_adj.mpr ⟨Ne.symm hx, Or.inl rfl⟩)
      rw [starGraph_adj] at hadj; simp [hx, hadj.2.resolve_left h0]

/-- On `starGraph ⟨0, hn⟩`, `(starGraph ⟨0, hn⟩).strongEndMonoid = (starGraph ⟨0, hn⟩).endMonoid`.
-/
theorem starGraph_strongEndMonoid_eq_endMonoid {n : ℕ} (hn : 1 ≤ n) :
    (starGraph (⟨0, hn⟩ : Fin n)).strongEndMonoid = (starGraph (⟨0, hn⟩ : Fin n)).endMonoid := by
  refine le_antisymm (strongEndMonoid_le_endMonoid _) fun α hα u v ↦ ⟨hα u v, fun huv ↦ ?_⟩
  have hne : u ≠ v := fun heq ↦ huv.ne (congrArg (α.unop : Fin n → Fin n) heq)
  rw [starGraph_adj] at huv ⊢; refine ⟨hne, ?_⟩
  rcases (mem_starGraph_endMonoid_iff hn).mp hα with hT | ⟨i, _, rfl⟩
  · rcases huv.2 with hu0 | hv0
    · left; by_contra hu; exact hT.2 u hu hu0
    · right; by_contra hv; exact hT.2 v hv hv0
  · by_contra! hboth; exact huv.1 (by simp [hboth.1, hboth.2])

/-- On `starGraph ⟨0, hn⟩`, `endMonoid ≤ strongWeakEndMonoid`. -/
theorem starGraph_endMonoid_le_strongWeakEndMonoid {n : ℕ} (hn : 1 ≤ n) :
    (starGraph (⟨0, hn⟩ : Fin n)).endMonoid ≤
      (starGraph (⟨0, hn⟩ : Fin n)).strongWeakEndMonoid := by
  rw [← starGraph_strongEndMonoid_eq_endMonoid hn]; exact strongEndMonoid_le_strongWeakEndMonoid _

/-- Every constant map `starConst n i` belongs to `(starGraph ⟨0, hn⟩).strongWeakEndMonoid`. -/
theorem starConst_mem_starGraph_strongWeakEndMonoid {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    starConst n i ∈ (starGraph (⟨0, hn⟩ : Fin n)).strongWeakEndMonoid :=
  const_mem_strongWeakEndMonoid (starGraph (⟨0, hn⟩ : Fin n)) i

/-- Explicit characterization of `(starGraph ⟨0, hn⟩).strongWeakEndMonoid`: its elements are
precisely the endomorphisms of `starGraph ⟨0, hn⟩` together with `starConst n i`. -/
theorem mem_starGraph_strongWeakEndMonoid_iff {n : ℕ} (hn : 1 ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ (starGraph (⟨0, hn⟩ : Fin n)).strongWeakEndMonoid ↔
      α ∈ (starGraph (⟨0, hn⟩ : Fin n)).endMonoid ∨ ∃ i : Fin n, α = starConst n i := by
  refine ⟨fun hα ↦ ?_, fun h ↦ h.elim (fun hE ↦ starGraph_endMonoid_le_strongWeakEndMonoid hn hE)
    fun ⟨i, heq⟩ ↦ heq ▸ starConst_mem_starGraph_strongWeakEndMonoid hn i⟩
  by_cases hconst : ∀ x : Fin n, α.unop x = α.unop ⟨0, hn⟩
  · exact Or.inr ⟨α.unop ⟨0, hn⟩, endOp_ext hconst⟩
  · push Not at hconst; obtain ⟨x₀, hx₀⟩ := hconst
    have hx₀_ne : x₀ ≠ ⟨0, hn⟩ := fun heq ↦ hx₀ (congrArg (α.unop : Fin n → Fin n) heq)
    have hadj₀ : (starGraph (⟨0, hn⟩ : Fin n)).Adj (α.unop ⟨0, hn⟩) (α.unop x₀) :=
      (hα ⟨0, hn⟩ x₀).mp ⟨starGraph_adj.mpr ⟨hx₀_ne.symm, Or.inl rfl⟩, hx₀.symm⟩
    refine Or.inl ((mem_starGraph_endMonoid_iff hn).mpr ?_)
    by_cases h0 : α.unop ⟨0, hn⟩ = ⟨0, hn⟩
    · refine Or.inl ⟨h0, fun y hy hαy ↦ ?_⟩
      rw [h0] at hadj₀
      have hadj_yx₀ : (starGraph (⟨0, hn⟩ : Fin n)).Adj (α.unop y) (α.unop x₀) := by rwa [hαy]
      exact hx₀_ne ((starGraph_adj.mp (((hα y x₀).mpr hadj_yx₀).1)).2.resolve_left hy)
    · refine Or.inr ⟨α.unop ⟨0, hn⟩, h0, endOp_ext fun y ↦ ?_⟩
      by_cases hy : y = ⟨0, hn⟩
      · simp [hy]
      · simp only [starFlip_apply, hy, ↓reduceIte]
        by_cases hαy : α.unop y = α.unop ⟨0, hn⟩
        · have hadj_yx₀ : (starGraph (⟨0, hn⟩ : Fin n)).Adj (α.unop y) (α.unop x₀) := by rwa [hαy]
          exact absurd ((starGraph_adj.mp (((hα y x₀).mpr hadj_yx₀).1)).2.resolve_left hy) hx₀_ne
        · have hadj_0y :=
            (hα ⟨0, hn⟩ y).mp ⟨starGraph_adj.mpr ⟨Ne.symm hy, Or.inl rfl⟩, Ne.symm hαy⟩
          exact (starGraph_adj.mp hadj_0y).2.resolve_left h0

/-- Explicit characterization of `(starGraph ⟨0, hn⟩).weakEndMonoid`: `α` is a weak endomorphism
iff `α.unop ⟨0, hn⟩ ≠ ⟨0, hn⟩ → Set.range α.unop ⊆ {⟨0, hn⟩, α.unop ⟨0, hn⟩}`. -/
theorem mem_starGraph_weakEndMonoid_iff {n : ℕ} (hn : 1 ≤ n) {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ (starGraph (⟨0, hn⟩ : Fin n)).weakEndMonoid ↔
      (α.unop ⟨0, hn⟩ ≠ ⟨0, hn⟩ → Set.range α.unop ⊆ {⟨0, hn⟩, α.unop ⟨0, hn⟩}) := by
  refine ⟨fun hα h0 ↦ ?_, fun hrange u v huv hne ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x = ⟨0, hn⟩
    · subst hx; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · by_cases hαx : α.unop x = α.unop ⟨0, hn⟩
      · rw [hαx]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      · have hadj := hα ⟨0, hn⟩ x (starGraph_adj.mpr ⟨Ne.symm hx, Or.inl rfl⟩) (Ne.symm hαx)
        rw [(starGraph_adj.mp hadj).2.resolve_left h0]; exact Set.mem_insert _ _
  · rw [starGraph_adj] at huv ⊢; refine ⟨hne, ?_⟩
    by_cases h0 : α.unop ⟨0, hn⟩ = ⟨0, hn⟩
    · rcases huv.2 with rfl | rfl <;> simp [h0]
    · rcases huv.2 with rfl | rfl
      · rcases Set.mem_insert_iff.mp (hrange h0 ⟨v, rfl⟩) with hv0 | hv_eq
        · exact Or.inr hv0
        · exact absurd (Set.mem_singleton_iff.mp hv_eq).symm hne
      · rcases Set.mem_insert_iff.mp (hrange h0 ⟨u, rfl⟩) with hu0 | hu_eq
        · exact Or.inl hu0
        · exact absurd (Set.mem_singleton_iff.mp hu_eq) hne

/-- Every zero-fixing transformation in `starPTZero n hn` is a weak endomorphism of
`starGraph ⟨0, hn⟩`. -/
theorem starPTZero_le_starGraph_weakEndMonoid {n : ℕ} (hn : 1 ≤ n) :
    starPTZero n hn ≤ (starGraph (⟨0, hn⟩ : Fin n)).weakEndMonoid := fun _ hα ↦
  (mem_starGraph_weakEndMonoid_iff hn).mpr fun hne ↦ absurd (mem_starPTZero_iff.mp hα) hne

end StarGraphDescriptions

/-! ### 4. Cardinalities, Small-`n` Specializations, Automorphisms, and Strict Chain -/

section CardinalitiesAndHierarchy

private lemma card_ne_center {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card {i : Fin n // i ≠ ⟨0, hn⟩} = n - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]

private lemma fintype_card_eq_of_submonoid_eq {M : Type*} [Monoid M]
    {S T : Submonoid M} [Fintype S] [Fintype T] (h : S = T) : Fintype.card S = Fintype.card T := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, h]

/-- Cardinality of `starPTZero n hn`: `|PT⁰_{n-1}| = n ^ (n - 1)` for `1 ≤ n`. -/
theorem card_starPTZero {n : ℕ} (hn : 1 ≤ n) : Fintype.card (starPTZero n hn) = n ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have heq : starPTZero (m + 1) hn = Semigroup.zeroFixSubmonoid (Fin (m + 1)) 0 := rfl
  rw [fintype_card_eq_of_submonoid_eq heq, PartialTransformation.zeroFixSubmonoid_fintype_card]; rfl

/-- Cardinality of `starTZero n hn`: `|T⁰_{n-1}| = (n - 1) ^ (n - 1)` for `1 ≤ n`. -/
theorem card_starTZero {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (starTZero n hn) = (n - 1) ^ (n - 1) := by
  by_cases hn2 : 2 ≤ n
  · classical
    let eEnd : (Function.End (Fin (n - 1)))ᵐᵒᵖ ≃ (Fin (n - 1) → Fin (n - 1)) :=
      MulOpposite.opEquiv.symm
    let _ : Fintype (Function.End (Fin (n - 1)))ᵐᵒᵖ := Fintype.ofEquiv _ eEnd.symm
    rw [Fintype.card_congr (starTZeroMulEquiv n hn2).toEquiv, Fintype.card_congr eEnd,
      Fintype.card_fun, Fintype.card_fin]
  · obtain rfl : n = 1 := by omega
    let _ : Unique (starTZero 1 hn) := ⟨⟨1⟩, fun _ ↦ starTZero_ext fun _ ↦ Subsingleton.elim _ _⟩
    exact Fintype.card_unique

/-- Cardinality of `starSymZero n hn`: `|S⁰_{n-1}| = (n - 1)!` for `1 ≤ n`. -/
theorem card_starSymZero {n : ℕ} (hn : 1 ≤ n) : Fintype.card (starSymZero n hn) = (n - 1)! := by
  by_cases hn2 : 2 ≤ n
  · classical
    let ePerm : (Equiv.Perm (Fin (n - 1)))ᵐᵒᵖ ≃ Equiv.Perm (Fin (n - 1)) :=
      MulOpposite.opEquiv.symm
    let _ : Fintype (Equiv.Perm (Fin (n - 1)))ᵐᵒᵖ := Fintype.ofEquiv _ ePerm.symm
    rw [Fintype.card_congr (starSymZeroMulEquiv n hn2).toEquiv, Fintype.card_congr ePerm,
      Fintype.card_perm, Fintype.card_fin]
  · obtain rfl : n = 1 := by omega
    let _ : Unique (starSymZero 1 hn) :=
      ⟨⟨1⟩, fun _ ↦ starSymZero_ext fun _ ↦ Subsingleton.elim _ _⟩
    exact Fintype.card_unique

private def starGraphEndMonoidEquivSum {n : ℕ} (hn : 1 ≤ n) :
    (starGraph (⟨0, hn⟩ : Fin n)).endMonoid ≃ starTZero n hn ⊕ {i : Fin n // i ≠ ⟨0, hn⟩} where
  toFun α :=
    if h0 : α.1.unop ⟨0, hn⟩ = ⟨0, hn⟩ then
      Sum.inl ⟨α.1, ((mem_starGraph_endMonoid_iff hn).mp α.2).resolve_right
        fun ⟨_, hi, heq⟩ ↦ hi (by rwa [heq, starFlip_apply_zero] at h0)⟩
    else Sum.inr ⟨α.1.unop ⟨0, hn⟩, h0⟩
  invFun
    | Sum.inl β => ⟨β.1, starTZero_le_starGraph_endMonoid hn β.2⟩
    | Sum.inr ⟨i, hi⟩ => ⟨starFlip n hn i, starFlip_mem_starGraph_endMonoid hn hi⟩
  left_inv α := by
    by_cases h0 : α.1.unop ⟨0, hn⟩ = ⟨0, hn⟩
    · simp [h0]
    · simp only [h0, ↓reduceDIte]
      rcases (mem_starGraph_endMonoid_iff hn).mp α.2 with hT | ⟨i, _, heq⟩
      · exact absurd hT.1 h0
      · refine Subtype.ext ?_
        have hi_eq : α.1.unop ⟨0, hn⟩ = i := by rw [heq, starFlip_apply_zero]
        dsimp only; rw [hi_eq, heq]
  right_inv | Sum.inl β => by simp [β.2.1] | Sum.inr ⟨i, hi⟩ => by simp [hi]

/-- Cardinality of `(starGraph ⟨0, hn⟩).endMonoid`:
`|End S_n| = (n - 1) ^ (n - 1) + n - 1` for `1 ≤ n`. -/
theorem card_starGraph_endMonoid {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (starGraph (⟨0, hn⟩ : Fin n)).endMonoid = (n - 1) ^ (n - 1) + n - 1 := by
  rw [Fintype.card_congr (starGraphEndMonoidEquivSum hn), Fintype.card_sum, card_starTZero hn,
    card_ne_center hn]; omega

/-- Cardinality of `(starGraph ⟨0, hn⟩).strongEndMonoid`:
`|sEnd S_n| = (n - 1) ^ (n - 1) + n - 1` for `1 ≤ n`. -/
theorem card_starGraph_strongEndMonoid {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (starGraph (⟨0, hn⟩ : Fin n)).strongEndMonoid = (n - 1) ^ (n - 1) + n - 1 := by
  rw [fintype_card_eq_of_submonoid_eq (starGraph_strongEndMonoid_eq_endMonoid hn),
    card_starGraph_endMonoid hn]

private lemma starGraph_ne_bot_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    starGraph (⟨0, by omega⟩ : Fin n) ≠ ⊥ := fun hbot ↦ by
  have hadj : (starGraph (⟨0, by omega⟩ : Fin n)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    starGraph_adj.mpr ⟨by simp, Or.inl rfl⟩
  rw [hbot] at hadj; exact (bot_adj _ _).mp hadj

private noncomputable def starGraphStrongWeakEndMonoidEquivSum {n : ℕ} (hn : 2 ≤ n) :
    (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid ≃
      (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid ⊕ Fin n := by
  classical
  have hn1 : 1 ≤ n := by omega
  exact
    { toFun := fun α ↦
        if hend : α.1 ∈ (starGraph (⟨0, hn1⟩ : Fin n)).endMonoid then Sum.inl ⟨α.1, hend⟩
        else Sum.inr (α.1.unop ⟨0, hn1⟩)
      invFun := fun
        | Sum.inl β => ⟨β.1, starGraph_endMonoid_le_strongWeakEndMonoid hn1 β.2⟩
        | Sum.inr i => ⟨starConst n i, starConst_mem_starGraph_strongWeakEndMonoid hn1 i⟩
      left_inv := fun α ↦ by
        by_cases hend : α.1 ∈ (starGraph (⟨0, hn1⟩ : Fin n)).endMonoid
        · simp [hend]
        · simp only [hend, ↓reduceDIte]
          rcases (mem_starGraph_strongWeakEndMonoid_iff hn1).mp α.2 with hE | ⟨i, heq⟩
          · exact absurd hE hend
          · refine Subtype.ext ?_
            have hi : α.1.unop ⟨0, hn1⟩ = i := by rw [heq, starConst_apply]
            rw [hi, heq]
      right_inv := fun
        | Sum.inl β => by simp [β.2]
        | Sum.inr i => by
          have hnot : starConst n i ∉ (starGraph (⟨0, hn1⟩ : Fin n)).endMonoid :=
            mt (const_mem_endMonoid_iff (starGraph (⟨0, hn1⟩ : Fin n)) i).mp
              (starGraph_ne_bot_of_two_le hn)
          simp [hnot] }

/-- Cardinality of `(starGraph ⟨0, _⟩).strongWeakEndMonoid` for `2 ≤ n`:
`|swEnd S_n| = (n - 1) ^ (n - 1) + 2 * n - 1`. -/
theorem card_starGraph_strongWeakEndMonoid {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid =
      (n - 1) ^ (n - 1) + 2 * n - 1 := by
  rw [Fintype.card_congr (starGraphStrongWeakEndMonoidEquivSum hn), Fintype.card_sum,
    card_starGraph_endMonoid (by omega), Fintype.card_fin]; omega

private def mkWeakLeafOp {n : ℕ} (hn : 1 ≤ n) (i : Fin n)
    (b : {x : Fin n // x ≠ ⟨0, hn⟩} → Bool) : (Function.End (Fin n))ᵐᵒᵖ :=
  MulOpposite.op fun x ↦ if hx : x = ⟨0, hn⟩ then i else if b ⟨x, hx⟩ then i else ⟨0, hn⟩

@[simp] private lemma mkWeakLeafOp_apply_zero {n : ℕ} (hn : 1 ≤ n) (i : Fin n)
    (b : {x : Fin n // x ≠ ⟨0, hn⟩} → Bool) : (mkWeakLeafOp hn i b).unop ⟨0, hn⟩ = i := by
  change (if hx : (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ then i
    else if b ⟨⟨0, hn⟩, hx⟩ then i else ⟨0, hn⟩) = i; simp

@[simp] private lemma mkWeakLeafOp_apply_of_ne {n : ℕ} (hn : 1 ≤ n) (i : Fin n)
    (b : {x : Fin n // x ≠ ⟨0, hn⟩} → Bool) {x : Fin n} (hx : x ≠ ⟨0, hn⟩) :
    (mkWeakLeafOp hn i b).unop x = if b ⟨x, hx⟩ then i else ⟨0, hn⟩ := by
  change (if hx' : x = ⟨0, hn⟩ then i else if b ⟨x, hx'⟩ then i else ⟨0, hn⟩) = _; simp [hx]

private def starGraphWeakEndMonoidEquiv {n : ℕ} (hn : 1 ≤ n) :
    (starGraph (⟨0, hn⟩ : Fin n)).weakEndMonoid ≃
      starPTZero n hn ⊕ ({i : Fin n // i ≠ ⟨0, hn⟩} × ({x : Fin n // x ≠ ⟨0, hn⟩} → Bool)) where
  toFun α :=
    if h0 : α.1.unop ⟨0, hn⟩ = ⟨0, hn⟩ then Sum.inl ⟨α.1, h0⟩
    else Sum.inr (⟨α.1.unop ⟨0, hn⟩, h0⟩, fun x ↦ decide (α.1.unop x.1 = α.1.unop ⟨0, hn⟩))
  invFun
    | Sum.inl β => ⟨β.1, starPTZero_le_starGraph_weakEndMonoid hn β.2⟩
    | Sum.inr (⟨i, _⟩, b) =>
      ⟨mkWeakLeafOp hn i b, (mem_starGraph_weakEndMonoid_iff hn).mpr fun _ ↦ by
        rintro _ ⟨x, rfl⟩; rw [mkWeakLeafOp_apply_zero]
        by_cases hx : x = ⟨0, hn⟩
        · subst hx; simp
        · rw [mkWeakLeafOp_apply_of_ne hn i b hx]; cases b ⟨x, hx⟩ <;> simp⟩
  left_inv α := by
    by_cases h0 : α.1.unop ⟨0, hn⟩ = ⟨0, hn⟩
    · simp [h0]
    · simp only [h0, ↓reduceDIte]; refine weakEndMonoid_ext fun x ↦ ?_
      by_cases hx : x = ⟨0, hn⟩
      · subst hx; simp
      · rw [mkWeakLeafOp_apply_of_ne hn _ _ hx]
        rcases Set.mem_insert_iff.mp ((mem_starGraph_weakEndMonoid_iff hn).mp α.2 h0 ⟨x, rfl⟩) with
          hx0 | hxc
        · simp [hx0, Ne.symm h0]
        · simp [Set.mem_singleton_iff.mp hxc]
  right_inv
    | Sum.inl β => by simp [mem_starPTZero_iff.mp β.2]
    | Sum.inr (⟨i, hi⟩, b) => by
      simp only [mkWeakLeafOp_apply_zero, hi, ↓reduceDIte, Sum.inr.injEq, Prod.mk.injEq, true_and]
      funext x; rw [mkWeakLeafOp_apply_of_ne hn i b x.2]; cases b x <;> simp [Ne.symm hi]

/-- Cardinality of `(starGraph ⟨0, hn⟩).weakEndMonoid`:
`|wEnd S_n| = n ^ (n - 1) + (n - 1) * 2 ^ (n - 1)` for `1 ≤ n`. -/
theorem card_starGraph_weakEndMonoid {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (starGraph (⟨0, hn⟩ : Fin n)).weakEndMonoid =
      n ^ (n - 1) + (n - 1) * 2 ^ (n - 1) := by
  rw [Fintype.card_congr (starGraphWeakEndMonoidEquiv hn), Fintype.card_sum, card_starPTZero hn,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, card_ne_center hn]

/-- For `n = 1`, `(starGraph (0 : Fin 1)).autSubmonoid = ⊤`. -/
theorem starGraph_autSubmonoid_one : (starGraph (0 : Fin 1)).autSubmonoid = ⊤ := by
  have := subsingleton_endOp_fin1; rw [Submonoid.eq_top_iff']; intro α; rw [Subsingleton.elim α 1]
  exact (starGraph (0 : Fin 1)).autSubmonoid.one_mem

/-- For `n = 1`, `(starGraph (0 : Fin 1)).strongEndMonoid = ⊤`. -/
theorem starGraph_strongEndMonoid_one : (starGraph (0 : Fin 1)).strongEndMonoid = ⊤ :=
  eq_top_mono (autSubmonoid_le_strongEndMonoid _) starGraph_autSubmonoid_one

/-- For `n = 1`, `(starGraph (0 : Fin 1)).endMonoid = ⊤`. -/
theorem starGraph_endMonoid_one : (starGraph (0 : Fin 1)).endMonoid = ⊤ :=
  eq_top_mono (autSubmonoid_le_endMonoid _) starGraph_autSubmonoid_one

/-- For `n = 1`, `(starGraph (0 : Fin 1)).strongWeakEndMonoid = ⊤`. -/
theorem starGraph_strongWeakEndMonoid_one : (starGraph (0 : Fin 1)).strongWeakEndMonoid = ⊤ :=
  eq_top_mono (autSubmonoid_le_strongWeakEndMonoid _) starGraph_autSubmonoid_one

/-- For `n = 1`, `(starGraph (0 : Fin 1)).weakEndMonoid = ⊤`. -/
theorem starGraph_weakEndMonoid_one : (starGraph (0 : Fin 1)).weakEndMonoid = ⊤ :=
  eq_top_mono (autSubmonoid_le_weakEndMonoid _) starGraph_autSubmonoid_one

/-- Cardinality of `(starGraph (0 : Fin 1)).strongWeakEndMonoid` equals `1`. -/
theorem card_starGraph_strongWeakEndMonoid_one :
    Fintype.card (starGraph (0 : Fin 1)).strongWeakEndMonoid = 1 := by
  let _ : Unique (starGraph (0 : Fin 1)).strongWeakEndMonoid :=
    ⟨⟨1⟩, fun _ ↦ strongWeakEndMonoid_ext fun _ ↦ Subsingleton.elim _ _⟩
  exact Fintype.card_unique

/-- On `starGraph (0 : Fin 2)` (`S_2`), `autSubmonoid = endMonoid`. -/
theorem starGraph_autSubmonoid_two_eq_endMonoid :
    (starGraph (0 : Fin 2)).autSubmonoid = (starGraph (0 : Fin 2)).endMonoid := by
  refine le_antisymm (autSubmonoid_le_endMonoid _) fun α hα ↦ ?_
  have hne : α.unop 0 ≠ α.unop 1 := (hα 0 1 (by decide)).ne
  refine (injective_mem_endMonoid_iff_mem_autSubmonoid _ fun u v huv ↦ ?_).mp hα
  fin_cases u <;> fin_cases v
  exacts [rfl, absurd huv hne, absurd huv.symm hne, rfl]

/-- On `starGraph (0 : Fin 2)` (`S_2`), `autSubmonoid = IsUnit.submonoid (Function.End (Fin 2))ᵐᵒᵖ`.
-/
theorem starGraph_autSubmonoid_two_eq_isUnit :
    (starGraph (0 : Fin 2)).autSubmonoid = IsUnit.submonoid (Function.End (Fin 2))ᵐᵒᵖ := by
  ext α; rw [IsUnit.mem_submonoid_iff, isUnit_endOp_iff_bijective]
  refine ⟨fun h ↦ h.1, fun hbij ↦ ⟨hbij, fun u v ↦ ?_⟩⟩
  have h01_ne : α.unop 0 ≠ α.unop 1 := hbij.1.ne (by decide)
  have h01_zero : α.unop 0 = 0 ∨ α.unop 1 = 0 := by
    obtain ⟨x, hx⟩ := hbij.2 0; fin_cases x; exacts [Or.inl hx, Or.inr hx]
  fin_cases u <;> fin_cases v
  · simp
  · exact ⟨fun _ ↦ starGraph_adj.mpr ⟨h01_ne, h01_zero⟩, fun _ ↦ by decide⟩
  · exact ⟨fun _ ↦ starGraph_adj.mpr ⟨h01_ne.symm, h01_zero.symm⟩, fun _ ↦ by decide⟩
  · simp

/-- On `starGraph (0 : Fin 2)` (`S_2`), `strongWeakEndMonoid = ⊤`. -/
theorem starGraph_strongWeakEndMonoid_two :
    (starGraph (0 : Fin 2)).strongWeakEndMonoid = ⊤ := by
  rw [Submonoid.eq_top_iff']; intro α
  change α ∈ (starGraph (⟨0, by omega⟩ : Fin 2)).strongWeakEndMonoid
  rw [mem_starGraph_strongWeakEndMonoid_iff (by omega : 1 ≤ 2)]
  by_cases h01 : α.unop 0 = α.unop 1
  · refine Or.inr ⟨α.unop 0, endOp_ext fun x ↦ ?_⟩; fin_cases x; exacts [rfl, h01.symm]
  · refine Or.inl ?_; change α ∈ (starGraph (0 : Fin 2)).endMonoid
    rw [← starGraph_autSubmonoid_two_eq_endMonoid, starGraph_autSubmonoid_two_eq_isUnit,
      IsUnit.mem_submonoid_iff, isUnit_endOp_iff_bijective]
    refine Finite.injective_iff_bijective.mp fun u v huv ↦ ?_
    fin_cases u <;> fin_cases v
    exacts [rfl, absurd huv h01, absurd huv.symm h01, rfl]

/-- On `starGraph (0 : Fin 2)` (`S_2`), `weakEndMonoid = ⊤`. -/
theorem starGraph_weakEndMonoid_two : (starGraph (0 : Fin 2)).weakEndMonoid = ⊤ :=
  eq_top_mono (strongWeakEndMonoid_le_weakEndMonoid _) starGraph_strongWeakEndMonoid_two

/-- For `3 ≤ n`, `(starGraph ⟨0, _⟩).autSubmonoid = starSymZero n _`. -/
theorem starGraph_autSubmonoid_eq_starSymZero {n : ℕ} (hn : 3 ≤ n) :
    (starGraph (⟨0, by omega⟩ : Fin n)).autSubmonoid = starSymZero n (by omega) := by
  ext α; refine ⟨fun hα ↦ ?_, fun hα ↦ (bijective_mem_endMonoid_iff_mem_autSubmonoid _ hα.1).mp
    (starTZero_le_starGraph_endMonoid (by omega) hα.2)⟩
  rcases (mem_starGraph_endMonoid_iff (by omega)).mp (autSubmonoid_le_endMonoid _ hα) with
    hT | ⟨i, _, rfl⟩
  · exact ⟨hα.1, hT⟩
  · have heq : (starFlip n (by omega) i).unop ⟨1, by omega⟩ =
        (starFlip n (by omega) i).unop ⟨2, by omega⟩ := by
      rw [starFlip_apply_of_ne _ i (by simp), starFlip_apply_of_ne _ i (by simp)]
    have h12 : (⟨1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := hα.1.1 heq
    simp at h12

/-- Cardinality of `(starGraph ⟨0, _⟩).autSubmonoid` for `3 ≤ n`: `|Aut S_n| = (n - 1)!`. -/
theorem card_starGraph_autSubmonoid {n : ℕ} (hn : 3 ≤ n) :
    Fintype.card (starGraph (⟨0, by omega⟩ : Fin n)).autSubmonoid = (n - 1)! := by
  rw [fintype_card_eq_of_submonoid_eq (starGraph_autSubmonoid_eq_starSymZero hn),
    card_starSymZero (by omega)]

/-- For `3 ≤ n`, `(starGraph ⟨0, _⟩).autSubmonoid < (starGraph ⟨0, _⟩).endMonoid`. -/
theorem starGraph_autSubmonoid_lt_endMonoid {n : ℕ} (hn : 3 ≤ n) :
    (starGraph (⟨0, by omega⟩ : Fin n)).autSubmonoid <
      (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid := by
  refine lt_of_le_of_ne (autSubmonoid_le_endMonoid _) fun heq ↦ ?_
  have h1_ne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp
  have haut : starFlip n (by omega) ⟨1, by omega⟩ ∈
      (starGraph (⟨0, by omega⟩ : Fin n)).autSubmonoid :=
    heq ▸ starFlip_mem_starGraph_endMonoid (by omega) h1_ne
  rw [starGraph_autSubmonoid_eq_starSymZero hn] at haut
  have h0 := haut.2.1; rw [starFlip_apply_zero] at h0; exact h1_ne h0

/-- For `3 ≤ n`, `(starGraph ⟨0, _⟩).endMonoid < (starGraph ⟨0, _⟩).strongWeakEndMonoid`. -/
theorem starGraph_endMonoid_lt_strongWeakEndMonoid {n : ℕ} (hn : 3 ≤ n) :
    (starGraph (⟨0, by omega⟩ : Fin n)).endMonoid <
      (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid := by
  have hn1 : 1 ≤ n := by omega
  refine lt_of_le_of_ne (starGraph_endMonoid_le_strongWeakEndMonoid hn1) fun heq ↦ ?_
  have hend : starConst n ⟨0, hn1⟩ ∈ (starGraph (⟨0, hn1⟩ : Fin n)).endMonoid :=
    heq ▸ starConst_mem_starGraph_strongWeakEndMonoid hn1 ⟨0, hn1⟩
  exact starGraph_ne_bot_of_two_le (by omega)
    ((const_mem_endMonoid_iff (starGraph (⟨0, hn1⟩ : Fin n)) ⟨0, hn1⟩).mp hend)

/-- For `3 ≤ n`, `(starGraph ⟨0, _⟩).strongWeakEndMonoid < (starGraph ⟨0, _⟩).weakEndMonoid`. -/
theorem starGraph_strongWeakEndMonoid_lt_weakEndMonoid {n : ℕ} (hn : 3 ≤ n) :
    (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid <
      (starGraph (⟨0, by omega⟩ : Fin n)).weakEndMonoid := by
  refine lt_of_le_of_ne (strongWeakEndMonoid_le_weakEndMonoid _) fun heq ↦ ?_
  let α : (Function.End (Fin n))ᵐᵒᵖ :=
    MulOpposite.op (fun x : Fin n ↦ if x = ⟨2, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩)
  have hα0 : α.unop ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    change (if (⟨0, by omega⟩ : Fin n) = ⟨2, by omega⟩ then (⟨1, by omega⟩ : Fin n)
      else ⟨0, by omega⟩) = _; simp
  have hsw : α ∈ (starGraph (⟨0, by omega⟩ : Fin n)).strongWeakEndMonoid :=
    heq ▸ starPTZero_le_starGraph_weakEndMonoid (by omega) hα0
  have hadj_img : (starGraph (⟨0, by omega⟩ : Fin n)).Adj
      (α.unop ⟨1, by omega⟩) (α.unop ⟨2, by omega⟩) := by
    have hα1 : α.unop ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
      change (if (⟨1, by omega⟩ : Fin n) = ⟨2, by omega⟩ then (⟨1, by omega⟩ : Fin n)
        else ⟨0, by omega⟩) = _; simp
    have hα2 : α.unop ⟨2, by omega⟩ = ⟨1, by omega⟩ := by
      change (if (⟨2, by omega⟩ : Fin n) = ⟨2, by omega⟩ then (⟨1, by omega⟩ : Fin n)
        else ⟨0, by omega⟩) = _; simp
    rw [hα1, hα2, starGraph_adj]; exact ⟨by simp, Or.inl rfl⟩
  rcases (starGraph_adj.mp (((hsw ⟨1, by omega⟩ ⟨2, by omega⟩).mpr hadj_img).1)).2 with h10 | h20
  · simp at h10
  · simp at h20

end CardinalitiesAndHierarchy

/-! ### 5. Von Neumann Regularity of Star Endomorphism Monoids -/

section Regularity

private lemma isVonNeumannRegularElem_submonoid_mono {M : Type*} [Monoid M]
    {S T : Submonoid M} (hST : S ≤ T) {a : M} (ha : a ∈ S)
    (hreg : IsVonNeumannRegularElem (⟨a, ha⟩ : S)) :
    IsVonNeumannRegularElem (⟨a, hST ha⟩ : T) := by
  rcases isVonNeumannRegularElem_iff.mp hreg with ⟨⟨b, hb⟩, haba⟩
  have heq : (⟨a, ha⟩ : S) * ⟨b, hb⟩ * ⟨a, ha⟩ = ⟨a, ha⟩ := isInnerInverse_iff.mp haba
  exact isVonNeumannRegularElem_iff.mpr
    ⟨⟨b, hST hb⟩, isInnerInverse_iff.mpr (Subtype.ext (congrArg (Subtype.val : S → M) heq))⟩

/-- `starPTZero n hn` is von Neumann regular for all `1 ≤ n`. -/
theorem isRegular_starPTZero {n : ℕ} (hn : 1 ≤ n) : Semigroup.IsRegular (starPTZero n hn) := by
  rw [Semigroup.isRegular_iff]; intro α
  obtain ⟨β, hβ⟩ := isVonNeumannRegularElem_iff.mp (Semigroup.isRegular_endOp (Fin n) α.1)
  let β' : (Function.End (Fin n))ᵐᵒᵖ :=
    MulOpposite.op (fun y : Fin n ↦ if y = ⟨0, hn⟩ then ⟨0, hn⟩ else β.unop y)
  have hβ'_mem : β' ∈ starPTZero n hn := by
    rw [mem_starPTZero_iff]
    change (if (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ then ⟨0, hn⟩ else β.unop ⟨0, hn⟩) = ⟨0, hn⟩; simp
  refine isVonNeumannRegularElem_iff.mpr ⟨⟨β', hβ'_mem⟩, isInnerInverse_iff.mpr ?_⟩
  refine starPTZero_ext fun x ↦ ?_
  change α.1.unop (if α.1.unop x = ⟨0, hn⟩ then ⟨0, hn⟩ else β.unop (α.1.unop x)) = α.1.unop x
  by_cases hx : α.1.unop x = ⟨0, hn⟩
  · simp [hx, mem_starPTZero_iff.mp α.2]
  · simp only [hx, ↓reduceIte]
    exact congrArg (fun γ : (Function.End (Fin n))ᵐᵒᵖ ↦ γ.unop x) (isInnerInverse_iff.mp hβ)

/-- `starTZero n hn` is von Neumann regular for all `1 ≤ n`. -/
theorem isRegular_starTZero {n : ℕ} (hn : 1 ≤ n) : Semigroup.IsRegular (starTZero n hn) := by
  rw [Semigroup.isRegular_iff]; intro α
  by_cases hn2 : 2 ≤ n
  · exact (MulEquiv.isVonNeumannRegularElem_iff (starTZeroMulEquiv n hn2)).mp
      (Semigroup.isRegular_endOp (Fin (n - 1)) _)
  · obtain rfl : n = 1 := by omega
    let _ : Subsingleton (starTZero 1 hn) :=
      ⟨fun _ _ ↦ starTZero_ext fun _ ↦ Subsingleton.elim _ _⟩
    rw [Subsingleton.elim α 1]; exact isVonNeumannRegularElem_one

/-- For every `1 ≤ n`, `(starGraph ⟨0, hn⟩).endMonoid` is von Neumann regular. -/
theorem isRegular_starGraph_endMonoid {n : ℕ} (hn : 1 ≤ n) :
    Semigroup.IsRegular (starGraph (⟨0, hn⟩ : Fin n)).endMonoid := by
  rw [Semigroup.isRegular_iff]; intro α
  rcases (mem_starGraph_endMonoid_iff hn).mp α.2 with hT | ⟨i, hi, heq⟩
  · exact isVonNeumannRegularElem_submonoid_mono (starTZero_le_starGraph_endMonoid hn) hT
      (Semigroup.isRegular_iff.mp (isRegular_starTZero hn) ⟨α.1, hT⟩)
  · refine isVonNeumannRegularElem_iff.mpr ⟨α, isInnerInverse_iff.mpr (Subtype.ext ?_)⟩
    change α.1 * α.1 * α.1 = α.1
    rw [heq, ← pow_three', starFlip_cube_eq_self hn hi]

/-- For every `1 ≤ n`, `(starGraph ⟨0, hn⟩).strongEndMonoid` is von Neumann regular. -/
theorem isRegular_starGraph_strongEndMonoid {n : ℕ} (hn : 1 ≤ n) :
    Semigroup.IsRegular (starGraph (⟨0, hn⟩ : Fin n)).strongEndMonoid := by
  rw [Semigroup.isRegular_iff]; intro α
  have hEq := starGraph_strongEndMonoid_eq_endMonoid hn
  have hmem : α.1 ∈ (starGraph (⟨0, hn⟩ : Fin n)).endMonoid := hEq.le α.2
  exact isVonNeumannRegularElem_submonoid_mono hEq.symm.le hmem
    (Semigroup.isRegular_iff.mp (isRegular_starGraph_endMonoid hn) ⟨α.1, hmem⟩)

/-- For every `1 ≤ n`, `(starGraph ⟨0, hn⟩).strongWeakEndMonoid` is von Neumann regular. -/
theorem isRegular_starGraph_strongWeakEndMonoid {n : ℕ} (hn : 1 ≤ n) :
    Semigroup.IsRegular (starGraph (⟨0, hn⟩ : Fin n)).strongWeakEndMonoid := by
  rw [Semigroup.isRegular_iff]; intro α
  rcases (mem_starGraph_strongWeakEndMonoid_iff hn).mp α.2 with hE | ⟨i, heq⟩
  · exact isVonNeumannRegularElem_submonoid_mono
      (starGraph_endMonoid_le_strongWeakEndMonoid hn) hE
      (Semigroup.isRegular_iff.mp (isRegular_starGraph_endMonoid hn) ⟨α.1, hE⟩)
  · refine isVonNeumannRegularElem_iff.mpr ⟨α, isInnerInverse_iff.mpr (Subtype.ext ?_)⟩
    change α.1 * α.1 * α.1 = α.1
    rw [heq, starConst_mul_starConst, starConst_mul_starConst]

/-- For every `1 ≤ n`, `(starGraph ⟨0, hn⟩).weakEndMonoid` is von Neumann regular. -/
theorem isRegular_starGraph_weakEndMonoid {n : ℕ} (hn : 1 ≤ n) :
    Semigroup.IsRegular (starGraph (⟨0, hn⟩ : Fin n)).weakEndMonoid := by
  rw [Semigroup.isRegular_iff]; intro α
  by_cases h0 : α.1.unop ⟨0, hn⟩ = ⟨0, hn⟩
  · exact isVonNeumannRegularElem_submonoid_mono (starPTZero_le_starGraph_weakEndMonoid hn) h0
      (Semigroup.isRegular_iff.mp (isRegular_starPTZero hn) ⟨α.1, h0⟩)
  · have hrange := (mem_starGraph_weakEndMonoid_iff hn).mp α.2 h0
    by_cases hconst : ∀ x : Fin n, α.1.unop x = α.1.unop ⟨0, hn⟩
    · refine isVonNeumannRegularElem_iff.mpr ⟨α, isInnerInverse_iff.mpr ?_⟩
      exact weakEndMonoid_ext fun x ↦ by
        change α.1.unop (α.1.unop (α.1.unop x)) = α.1.unop x
        rw [hconst, hconst, ← hconst x]
    · push Not at hconst; obtain ⟨i, hi_ne⟩ := hconst
      have hi0 : α.1.unop i = ⟨0, hn⟩ :=
        (Set.mem_insert_iff.mp (hrange ⟨i, rfl⟩)).resolve_right
          fun hic ↦ hi_ne (Set.mem_singleton_iff.mp hic)
      have hi_c : i ≠ ⟨0, hn⟩ := fun heq ↦ h0 (heq ▸ hi0)
      have hflip_mem : starFlip n hn i ∈ (starGraph (⟨0, hn⟩ : Fin n)).weakEndMonoid :=
        endMonoid_le_weakEndMonoid _ (starFlip_mem_starGraph_endMonoid hn hi_c)
      refine isVonNeumannRegularElem_iff.mpr
        ⟨⟨starFlip n hn i, hflip_mem⟩, isInnerInverse_iff.mpr (weakEndMonoid_ext fun x ↦ ?_)⟩
      change α.1.unop ((starFlip n hn i).unop (α.1.unop x)) = α.1.unop x
      rcases Set.mem_insert_iff.mp (hrange ⟨x, rfl⟩) with hx0 | hxc
      · rw [hx0, starFlip_apply_zero, hi0]
      · rw [Set.mem_singleton_iff.mp hxc, starFlip_apply_of_ne hn i h0]

end Regularity

end Papers.arxiv_2501_00222
