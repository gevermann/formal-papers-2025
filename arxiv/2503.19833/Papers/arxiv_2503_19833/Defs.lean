module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franziskus Wiesnet, "Material
   Interpretation and Constructive Analysis of Maximal Ideals in $\mathbb{Z}[X]$",
   arXiv:2503.19833, https://arxiv.org/abs/2503.19833. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Maximal

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Explicit Maximal Ideals and Refutation Evidence

Core definitions and structural API for *Material Interpretation and Constructive Analysis of
Maximal Ideals in $\mathbb{Z}[X]$* (`arXiv:2503.19833`), formalizing explicit maximal ideals
`(M, ν)` on a ring `R` (`IsExplicitMaximalIdeal`), propositional and witness-carrying refutation
evidence (`HasNotExplicitMaximalEvidence`, `NotExplicitMaximalWitness`), the output type of the
constructive `MaxZX` procedure (`MaxZXWitness`), bridges to classical `Ideal.IsMaximal`, and
concrete non-degenerate witnesses on $\mathbb{Z}[X]$.

## Main declarations

- `Papers.arxiv_2503_19833.IsExplicitMaximalIdeal`: predicate asserting that `(M, ν)` is an
  explicit maximal ideal in `R` (`M : R → Bool` is an ideal with `1 ∉ M` and `a * ν a - 1 ∈ M`
  for all `a ∉ M`).
- `Papers.arxiv_2503_19833.HasNotExplicitMaximalEvidence`: five-clause disjunction stating that
  there is evidence that `(M, ν)` is not an explicit maximal ideal.
- `Papers.arxiv_2503_19833.NotExplicitMaximalWitness`: inductive witness type recording which of
  the five refutation clauses holds together with explicit elements in cases 2, 3, and 5.
- `Papers.arxiv_2503_19833.MaxZXWitness`: constructive output of the `MaxZX` algorithm over
  `ℤ[X]`, yielding either a prime number `p` in `M` or a `NotExplicitMaximalWitness`.
- `Papers.arxiv_2503_19833.IsExplicitMaximalIdeal.toIdeal`,
  `Papers.arxiv_2503_19833.IsExplicitMaximalIdeal.isMaximal`,
  `Papers.arxiv_2503_19833.exists_isExplicitMaximalIdeal_of_isMaximal`: equivalence with
  classical maximal ideals.
- `Papers.arxiv_2503_19833.sampleExplicitMaximalM`,
  `Papers.arxiv_2503_19833.sampleExplicitMaximalNu`,
  `Papers.arxiv_2503_19833.sampleExplicitMaximal_spec`: concrete explicit maximal ideal on
  `ℤ[X]` corresponding to `⟨5, X - 2⟩`.

## Source correspondence

- `Def:ExplMaxIdeal`: `IsExplicitMaximalIdeal`, `HasNotExplicitMaximalEvidence`,
  `NotExplicitMaximalWitness`.
- `Sec:ConstrCont`: `MaxZXWitness`, `sampleExplicitMaximalM`, `sampleExplicitMaximalNu`.
-/

@[expose] public section

namespace Papers.arxiv_2503_19833

open Polynomial

section RingDefs

variable {R : Type*} [Ring R]

/-- An explicit maximal ideal `(M, ν)` in a ring `R`, where `M : R → Bool` represents a decidable
subset forming a left ideal (`0 ∈ M`, closed under addition and left multiplication), `1 ∉ M`, and
`ν : R → R` witnesses modular inverses (`a * ν a - 1 ∈ M` whenever `a ∉ M`). -/
def IsExplicitMaximalIdeal (M : R → Bool) (ν : R → R) : Prop :=
  M 0 = true ∧
  (∀ a b : R, M a = true → M b = true → M (a + b) = true) ∧
  (∀ r a : R, M a = true → M (r * a) = true) ∧
  M 1 = false ∧
  (∀ a : R, M a = false → M (a * ν a - 1) = true)

/-- Unfolding lemma for `IsExplicitMaximalIdeal`. -/
theorem isExplicitMaximalIdeal_iff (M : R → Bool) (ν : R → R) :
    IsExplicitMaximalIdeal M ν ↔
      M 0 = true ∧
      (∀ a b : R, M a = true → M b = true → M (a + b) = true) ∧
      (∀ r a : R, M a = true → M (r * a) = true) ∧
      M 1 = false ∧
      (∀ a : R, M a = false → M (a * ν a - 1) = true) :=
  Iff.rfl

/-- Membership of `0` in an explicit maximal ideal. -/
theorem IsExplicitMaximalIdeal.zero_mem {M : R → Bool} {ν : R → R}
    (h : IsExplicitMaximalIdeal M ν) : M 0 = true :=
  h.1

/-- Additive closure of an explicit maximal ideal. -/
theorem IsExplicitMaximalIdeal.add_mem {M : R → Bool} {ν : R → R}
    (h : IsExplicitMaximalIdeal M ν) {a b : R} (ha : M a = true) (hb : M b = true) :
    M (a + b) = true :=
  h.2.1 a b ha hb

/-- Left multiplicative absorption of an explicit maximal ideal. -/
theorem IsExplicitMaximalIdeal.mul_mem {M : R → Bool} {ν : R → R}
    (h : IsExplicitMaximalIdeal M ν) (r : R) {a : R} (ha : M a = true) :
    M (r * a) = true :=
  h.2.2.1 r a ha

/-- Non-membership of `1` in an explicit maximal ideal. -/
theorem IsExplicitMaximalIdeal.one_notMem {M : R → Bool} {ν : R → R}
    (h : IsExplicitMaximalIdeal M ν) : M 1 = false :=
  h.2.2.2.1

/-- Explicit inverse modulo `M` for elements outside `M`. -/
theorem IsExplicitMaximalIdeal.unit_mod {M : R → Bool} {ν : R → R}
    (h : IsExplicitMaximalIdeal M ν) {a : R} (ha : M a = false) :
    M (a * ν a - 1) = true :=
  h.2.2.2.2 a ha

/-- Propositional disjunction asserting that there exists evidence that `(M, ν)` is not an
explicit maximal ideal in `R`: one of the five defining axioms fails. -/
def HasNotExplicitMaximalEvidence (M : R → Bool) (ν : R → R) : Prop :=
  M 0 = false ∨
  (∃ a b : R, M a = true ∧ M b = true ∧ M (a + b) = false) ∨
  (∃ r a : R, M a = true ∧ M (r * a) = false) ∨
  M 1 = true ∨
  (∃ a : R, M a = false ∧ M (a * ν a - 1) = false)

/-- Unfolding lemma for `HasNotExplicitMaximalEvidence`. -/
theorem hasNotExplicitMaximalEvidence_iff (M : R → Bool) (ν : R → R) :
    HasNotExplicitMaximalEvidence M ν ↔
      M 0 = false ∨
      (∃ a b : R, M a = true ∧ M b = true ∧ M (a + b) = false) ∨
      (∃ r a : R, M a = true ∧ M (r * a) = false) ∨
      M 1 = true ∨
      (∃ a : R, M a = false ∧ M (a * ν a - 1) = false) :=
  Iff.rfl

end RingDefs

/-- Constructive evidence certifying that `(M, ν)` fails to be an explicit maximal ideal in `R`,
identifying which of the five defining conditions fails and carrying explicit elements in cases 2,
3, and 5. -/
inductive NotExplicitMaximalWitness (R : Type*) [Ring R] (M : R → Bool) (ν : R → R) : Type _
  | zeroNotMem (h0 : M 0 = false) : NotExplicitMaximalWitness R M ν
  | addNotMem (a b : R) (ha : M a = true) (hb : M b = true)
      (hab : M (a + b) = false) : NotExplicitMaximalWitness R M ν
  | mulNotMem (r a : R) (ha : M a = true)
      (hra : M (r * a) = false) : NotExplicitMaximalWitness R M ν
  | oneMem (h1 : M 1 = true) : NotExplicitMaximalWitness R M ν
  | notUnitMod (a : R) (ha : M a = false)
      (hinv : M (a * ν a - 1) = false) : NotExplicitMaximalWitness R M ν

section RingDefs

variable {R : Type*} [Ring R]

/-- Extracts the propositional refutation statement from a `NotExplicitMaximalWitness`. -/
theorem NotExplicitMaximalWitness.toProp {M : R → Bool} {ν : R → R} :
    NotExplicitMaximalWitness R M ν → HasNotExplicitMaximalEvidence M ν
  | .zeroNotMem h0 => Or.inl h0
  | .addNotMem a b ha hb hab => Or.inr (Or.inl ⟨a, b, ha, hb, hab⟩)
  | .mulNotMem r a ha hra => Or.inr (Or.inr (Or.inl ⟨r, a, ha, hra⟩))
  | .oneMem h1 => Or.inr (Or.inr (Or.inr (Or.inl h1)))
  | .notUnitMod a ha hinv => Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha, hinv⟩)))

/-- Equivalence between `Nonempty (NotExplicitMaximalWitness R M ν)` and
`HasNotExplicitMaximalEvidence M ν`. -/
theorem nonempty_notExplicitMaximalWitness_iff (M : R → Bool) (ν : R → R) :
    Nonempty (NotExplicitMaximalWitness R M ν) ↔ HasNotExplicitMaximalEvidence M ν := by
  constructor
  · rintro ⟨w⟩
    exact w.toProp
  · rintro (h0 | ⟨a, b, ha, hb, hab⟩ | ⟨r, a, ha, hra⟩ | h1 | ⟨a, ha, hinv⟩)
    · exact ⟨.zeroNotMem h0⟩
    · exact ⟨.addNotMem a b ha hb hab⟩
    · exact ⟨.mulNotMem r a ha hra⟩
    · exact ⟨.oneMem h1⟩
    · exact ⟨.notUnitMod a ha hinv⟩

/-- Equivalence between `HasNotExplicitMaximalEvidence M ν` and `¬ IsExplicitMaximalIdeal M ν`. -/
theorem hasNotExplicitMaximalEvidence_iff_not_isExplicitMaximalIdeal
    (M : R → Bool) (ν : R → R) :
    HasNotExplicitMaximalEvidence M ν ↔ ¬ IsExplicitMaximalIdeal M ν := by
  rw [hasNotExplicitMaximalEvidence_iff, isExplicitMaximalIdeal_iff]
  constructor
  · rintro (h0 | ⟨a, b, ha, hb, hab⟩ | ⟨r, a, ha, hra⟩ | h1 | ⟨a, ha, hinv⟩)
      ⟨hM0, hMadd, hMmul, hM1, hMunit⟩
    · exact Bool.false_ne_true (h0.symm.trans hM0)
    · exact Bool.false_ne_true (hab.symm.trans (hMadd a b ha hb))
    · exact Bool.false_ne_true (hra.symm.trans (hMmul r a ha))
    · exact Bool.false_ne_true (hM1.symm.trans h1)
    · exact Bool.false_ne_true (hinv.symm.trans (hMunit a ha))
  · intro hnot
    by_cases h0 : M 0 = true
    · by_cases hadd : ∀ a b : R, M a = true → M b = true → M (a + b) = true
      · by_cases hmul : ∀ r a : R, M a = true → M (r * a) = true
        · by_cases h1 : M 1 = false
          · right; right; right; right
            by_contra hunit
            push Not at hunit
            apply hnot ⟨h0, hadd, hmul, h1, fun a ha ↦ ?_⟩
            exact Bool.eq_true_of_not_eq_false (hunit a ha)
          · exact Or.inr (Or.inr (Or.inr (Or.inl (Bool.eq_true_of_not_eq_false h1))))
        · push Not at hmul
          rcases hmul with ⟨r, a, ha, hra⟩
          exact Or.inr (Or.inr (Or.inl ⟨r, a, ha, Bool.eq_false_of_not_eq_true hra⟩))
      · push Not at hadd
        rcases hadd with ⟨a, b, ha, hb, hab⟩
        exact Or.inr (Or.inl ⟨a, b, ha, hb, Bool.eq_false_of_not_eq_true hab⟩)
    · exact Or.inl (Bool.eq_false_of_not_eq_true h0)

/-- An explicit maximal ideal has no refutation evidence. -/
theorem IsExplicitMaximalIdeal.not_hasEvidence {M : R → Bool} {ν : R → R}
    (h : IsExplicitMaximalIdeal M ν) : ¬ HasNotExplicitMaximalEvidence M ν :=
  fun hev ↦ (hasNotExplicitMaximalEvidence_iff_not_isExplicitMaximalIdeal M ν).mp hev h

/-- An explicit maximal ideal has an empty witness type of refutations. -/
theorem IsExplicitMaximalIdeal.isEmpty_witness {M : R → Bool} {ν : R → R}
    (h : IsExplicitMaximalIdeal M ν) : IsEmpty (NotExplicitMaximalWitness R M ν) :=
  ⟨fun w ↦ h.not_hasEvidence w.toProp⟩

/-- The underlying `Ideal R` of an explicit maximal ideal `(M, ν)`. -/
def IsExplicitMaximalIdeal.toIdeal {M : R → Bool} {ν : R → R}
    (h : IsExplicitMaximalIdeal M ν) : Ideal R where
  carrier := {x : R | M x = true}
  zero_mem' := h.zero_mem
  add_mem' ha hb := h.add_mem ha hb
  smul_mem' r _ ha := h.mul_mem r ha

@[simp]
theorem IsExplicitMaximalIdeal.mem_toIdeal {M : R → Bool} {ν : R → R}
    (h : IsExplicitMaximalIdeal M ν) (x : R) :
    x ∈ h.toIdeal ↔ M x = true :=
  Iff.rfl

end RingDefs

section CommRingBridge

/-- Every explicit maximal ideal in a commutative ring defines a maximal ideal in `R`. -/
theorem IsExplicitMaximalIdeal.isMaximal {R : Type*} [CommRing R]
    {M : R → Bool} {ν : R → R} (h : IsExplicitMaximalIdeal M ν) :
    h.toIdeal.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ Bool.false_ne_true (h.one_notMem.symm.trans h1), ?_⟩
  intro J x hIJ hxI hxJ
  have hxfalse : M x = false := Bool.eq_false_of_not_eq_true hxI
  have hunit : x * ν x - 1 ∈ J := hIJ (h.unit_mod hxfalse)
  have hmul : x * ν x ∈ J := J.mul_mem_right (ν x) hxJ
  simpa using J.sub_mem hmul hunit

/-- Classically, every maximal ideal of a commutative ring admits an explicit maximal ideal
representation `(M, ν)`. -/
theorem exists_isExplicitMaximalIdeal_of_isMaximal {R : Type*} [CommRing R]
    (I : Ideal R) (hI : I.IsMaximal) :
    ∃ (M : R → Bool) (ν : R → R),
      IsExplicitMaximalIdeal M ν ∧ ∀ x : R, M x = true ↔ x ∈ I := by
  classical
  let _ := Ideal.Quotient.field I
  let M : R → Bool := fun x ↦ decide (x ∈ I)
  have hmem : ∀ x : R, M x = true ↔ x ∈ I := fun _ ↦ decide_eq_true_iff
  have hnot : ∀ x : R, M x = false ↔ x ∉ I := fun _ ↦ decide_eq_false_iff_not
  let ν : R → R := fun a ↦ Quotient.out (Ideal.Quotient.mk I a)⁻¹
  refine ⟨M, ν, ⟨?_, ?_, ?_, ?_, ?_⟩, hmem⟩
  · exact (hmem 0).mpr I.zero_mem
  · intro a b ha hb
    exact (hmem _).mpr (I.add_mem ((hmem a).mp ha) ((hmem b).mp hb))
  · intro r a ha
    exact (hmem _).mpr (I.mul_mem_left r ((hmem a).mp ha))
  · exact (hnot 1).mpr (Ideal.Quotient.eq_zero_iff_mem.not.mp one_ne_zero)
  · intro a ha
    have ha0 : Ideal.Quotient.mk I a ≠ 0 :=
      mt Ideal.Quotient.eq_zero_iff_mem.mp ((hnot a).mp ha)
    rw [hmem, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one]
    have hnu : Ideal.Quotient.mk I (ν a) = (Ideal.Quotient.mk I a)⁻¹ :=
      Quotient.out_eq (Ideal.Quotient.mk I a)⁻¹
    rw [hnu, mul_inv_cancel₀ ha0, sub_self]

end CommRingBridge

section ZXWitnesses

/-- Constructive output of the `MaxZX` procedure for `(M, ν)` over `ℤ[X]`, producing either a
prime number `p` with `(p : ℤ[X]) ∈ M` or a `NotExplicitMaximalWitness`. -/
inductive MaxZXWitness (M : ℤ[X] → Bool) (ν : ℤ[X] → ℤ[X]) : Type
  | prime (p : ℕ) (hp : Nat.Prime p) (hpM : M (p : ℤ[X]) = true) : MaxZXWitness M ν
  | notMaximal (w : NotExplicitMaximalWitness ℤ[X] M ν) : MaxZXWitness M ν

/-- Extracts the propositional disjunction from a `MaxZXWitness`. -/
theorem MaxZXWitness.toProp {M : ℤ[X] → Bool} {ν : ℤ[X] → ℤ[X]} :
    MaxZXWitness M ν →
      (∃ p : ℕ, Nat.Prime p ∧ M (p : ℤ[X]) = true) ∨ HasNotExplicitMaximalEvidence M ν
  | .prime p hp hpM => Or.inl ⟨p, hp, hpM⟩
  | .notMaximal w => Or.inr w.toProp

/-- Ring homomorphism `ℤ[X] →+* ZMod 5` evaluating `X` at `2`, whose kernel is `⟨5, X - 2⟩`. -/
noncomputable def sampleEvalHom : ℤ[X] →+* ZMod 5 :=
  Polynomial.eval₂RingHom (Int.castRingHom (ZMod 5)) (2 : ZMod 5)

/-- Concrete decidable membership predicate for the maximal ideal `⟨5, X - 2⟩` in `ℤ[X]`. -/
noncomputable def sampleExplicitMaximalM (g : ℤ[X]) : Bool :=
  decide (sampleEvalHom g = 0)

/-- Concrete modular inverse map for the maximal ideal `⟨5, X - 2⟩` in `ℤ[X]`. -/
noncomputable def sampleExplicitMaximalNu (g : ℤ[X]) : ℤ[X] :=
  Polynomial.C ((sampleEvalHom g)⁻¹.val : ℤ)

/-- Verification that `(sampleExplicitMaximalM, sampleExplicitMaximalNu)` is an explicit maximal
ideal in `ℤ[X]` containing `5` and `X - 2`. -/
theorem sampleExplicitMaximal_spec :
    IsExplicitMaximalIdeal sampleExplicitMaximalM sampleExplicitMaximalNu ∧
      sampleExplicitMaximalM (5 : ℤ[X]) = true ∧
      sampleExplicitMaximalM (X - 2 : ℤ[X]) = true := by
  classical
  have hM : ∀ g : ℤ[X], sampleExplicitMaximalM g = true ↔ sampleEvalHom g = 0 :=
    fun _ ↦ decide_eq_true_iff
  have hnot : ∀ g : ℤ[X], sampleExplicitMaximalM g = false ↔ sampleEvalHom g ≠ 0 :=
    fun _ ↦ decide_eq_false_iff_not
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact (hM 0).mpr (map_zero sampleEvalHom)
  · intro a b ha hb
    rw [hM, map_add, (hM a).mp ha, (hM b).mp hb, add_zero]
  · intro r a ha
    rw [hM, map_mul, (hM a).mp ha, mul_zero]
  · rw [hnot, map_one]
    decide
  · intro a ha
    have hne : sampleEvalHom a ≠ 0 := (hnot a).mp ha
    rw [hM, map_sub, map_mul, map_one]
    have hnu : sampleEvalHom (sampleExplicitMaximalNu a) = (sampleEvalHom a)⁻¹ := by
      simp [sampleExplicitMaximalNu, sampleEvalHom]
    have hmul : sampleEvalHom a * (sampleEvalHom a)⁻¹ = 1 := by
      rw [ZMod.mul_inv_eq_gcd]
      have hlt : (sampleEvalHom a).val < 5 := ZMod.val_lt _
      have hpos : 0 < (sampleEvalHom a).val :=
        Nat.pos_of_ne_zero (fun hv ↦ hne ((ZMod.val_eq_zero _).mp hv))
      have hcop : Nat.Coprime (sampleEvalHom a).val 5 :=
        ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr
          (Nat.not_dvd_of_pos_of_lt hpos hlt)).symm
      simp [hcop.gcd_eq_one]
    rw [hnu, hmul, sub_self]
  · rw [hM, map_ofNat]
    rfl
  · rw [hM, map_sub, map_ofNat]
    simp [sampleEvalHom]

end ZXWitnesses

end Papers.arxiv_2503_19833
