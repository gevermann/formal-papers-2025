module

/- Source paper attribution (adapted work):
Title: Further remarks on z-ideals of semirings
Authors: Ahmed Maatallah, Amartya Goswami
Source: arXiv:2505.06360 (2025-05-09), https://arxiv.org/abs/2505.06360
Copyright: Copyright (c) 2025 Ahmed Maatallah, Amartya Goswami
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2505_06360.ZIdeals

/-!
# The $z$-Radical Operator, Characterization of $z$-Ideals, and $z$-Strong Irreducibility

This module formalizes Definition 1, Lemma 5, Theorem 6, and Proposition 7 of Ahmed Maatallah
and Amartya Goswami, *Further remarks on $z$-ideals of semirings* (`arXiv:2505.06360`,
`paper.tex`):

1. **The $z$-radical and its lattice calculus (Definition 1 & Lemma 5)**: characterizes
   `A.zRadical` via prime $z$-ideals (`Ideal.zRadical_eq_sInf_isPrime_and_isZIdeal`), proves that
   `A.zRadical` is a $z$-ideal containing `A` (`Ideal.zRadical_isZIdeal`, `Ideal.le_zRadical`),
   establishes monotonicity (`Ideal.zRadical_mono`), idempotence (`Ideal.zRadical_idem`), and the
   product/intersection equalities
   `(A * B).zRadical = (A ⊓ B).zRadical = A.zRadical ⊓ B.zRadical`
   (`Ideal.zRadical_mul_eq_zRadical_inf`, `Ideal.zRadical_inf`, `Ideal.zRadical_mul`), and packages
   `Ideal.zRadicalOperator` as a `ClosureOperator (Ideal S)`.
2. **Characterization of $z$-ideals as $z$-radical ideals (Theorem 6)**: proves
   `A.IsZIdeal ↔ A.IsZRadical` (`Ideal.isZIdeal_iff_isZRadical`) over arbitrary commutative
   semirings using Krull $z$-prime separation (`Ideal.exists_isPrime_isZIdeal_le_disjoint`) on
   `Submonoid.powers x`.
3. **Coincidence of $z$-prime and $z$-strongly irreducible ideals (Proposition 7)**: proves
   `P.IsZPrime ↔ P.IsZStronglyIrreducible` (`Ideal.isZPrime_iff_isZStronglyIrreducible`) over
   arbitrary commutative semirings, removing the bzi-semiring and explicit $z$-semiprimality
   hypotheses of earlier literature.

## Main declarations

- `Ideal.zRadical_eq_sInf_isPrime_and_isZIdeal`, `Ideal.zRadical_isZIdeal`, `Ideal.le_zRadical`,
  `Ideal.zRadical_mono`, `Ideal.zRadical_idem`, `Ideal.zRadical_mul_eq_zRadical_inf`,
  `Ideal.zRadical_inf`, `Ideal.zRadical_mul`, `Ideal.zRadical_properties`,
  `Ideal.zRadicalOperator`, `Ideal.zRadicalOperator_apply`.
- `Ideal.IsZIdeal.isZRadical`, `Ideal.IsZIdeal.zRadical_eq`, `Ideal.IsZRadical.isZIdeal`,
  `Ideal.isZIdeal_iff_isZRadical`.
- `Ideal.IsZPrime.isZStronglyIrreducible`, `Ideal.IsZStronglyIrreducible.isZPrime`,
  `Ideal.isZPrime_iff_isZStronglyIrreducible`.

## Source correspondence

Anchored to `paper.tex` (`arXiv:2505.06360`, 2025-05-09):

- `\label{radd}` (Definition 1, lines 131–138): `Ideal.zRadical`, `Ideal.IsZRadical`
  (`PaperLib.RingTheory.Ideal.ZIdeal`), `Ideal.zRadical_eq_sInf_isPrime_and_isZIdeal`.
- `\label{Lemma of z-rad}` (Lemma 5, lines 142–177): `Ideal.zRadical_isZIdeal`,
  `Ideal.le_zRadical`, `Ideal.zRadical_mono`, `Ideal.zRadical_idem`,
  `Ideal.zRadical_mul_eq_zRadical_inf`, `Ideal.zRadical_inf`, `Ideal.zRadical_mul`,
  `Ideal.zRadical_properties`, `Ideal.zRadicalOperator`, `Ideal.zRadicalOperator_apply`.
- `\label{z-radical}` (Theorem 6, lines 181–192): `Ideal.IsZIdeal.isZRadical`,
  `Ideal.IsZIdeal.zRadical_eq`, `Ideal.IsZRadical.isZIdeal`, `Ideal.isZIdeal_iff_isZRadical`.
- Proposition 7 (lines 198–214): `Ideal.IsZPrime.isZStronglyIrreducible`,
  `Ideal.IsZStronglyIrreducible.isZPrime`, `Ideal.isZPrime_iff_isZStronglyIrreducible`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Ideal

section CommSemiring

variable {S : Type*} [CommSemiring S]

/-! ### Definition 1 and Lemma 5 -/

/-- Characterization of the $z$-radical `A.zRadical` as the intersection of prime ring $z$-ideals
containing `A`. -/
theorem zRadical_eq_sInf_isPrime_and_isZIdeal (A : Ideal S) :
    A.zRadical = sInf {P : Ideal S | P.IsPrime ∧ P.IsZIdeal ∧ A ≤ P} := by
  rw [zRadical_def]
  congr 1
  ext P
  simp only [Set.mem_ofPred_eq, isZPrime_iff_isPrime_and_isZIdeal, and_assoc]

/-- The $z$-radical `A.zRadical` is a ring $z$-ideal for every ideal `A : Ideal S`. -/
theorem zRadical_isZIdeal (A : Ideal S) : A.zRadical.IsZIdeal := by
  rw [zRadical_def]
  exact IsZIdeal.sInf fun _ hP ↦ hP.1.isZIdeal

/-- Every ideal `A : Ideal S` is contained in its $z$-radical `A.zRadical`. -/
theorem le_zRadical (A : Ideal S) : A ≤ A.zRadical :=
  fun _ hx ↦ mem_zRadical_iff.mpr fun _ _ hAP ↦ hAP hx

/-- The $z$-radical operator is monotone: `A ≤ B → A.zRadical ≤ B.zRadical`. -/
theorem zRadical_mono {A B : Ideal S} (h : A ≤ B) : A.zRadical ≤ B.zRadical :=
  le_sInf fun P hP ↦ by
    rw [zRadical_def]
    exact sInf_le ⟨hP.1, h.trans hP.2⟩

/-- The $z$-radical operator is idempotent: `A.zRadical.zRadical = A.zRadical`. -/
@[simp]
theorem zRadical_idem (A : Ideal S) : A.zRadical.zRadical = A.zRadical := by
  refine le_antisymm (fun x hx ↦ ?_) (le_zRadical _)
  rw [mem_zRadical_iff] at hx ⊢
  intro P hP hAP
  exact hx hP fun _ hy ↦ mem_zRadical_iff.mp hy hP hAP

/-- Helper: `A.zRadical ⊓ B.zRadical ≤ (A * B).zRadical`. -/
private lemma zRadical_inf_zRadical_le_zRadical_mul (A B : Ideal S) :
    A.zRadical ⊓ B.zRadical ≤ (A * B).zRadical := by
  rw [zRadical_def]
  refine le_sInf fun P ⟨hPz, hABP⟩ ↦ ?_
  rcases hPz.isPrime.mul_le.mp hABP with hAP | hBP
  · exact inf_le_left.trans (sInf_le ⟨hPz, hAP⟩)
  · exact inf_le_right.trans (sInf_le ⟨hPz, hBP⟩)

/-- The $z$-radical of a product equals the $z$-radical of the intersection:
`(A * B).zRadical = (A ⊓ B).zRadical`. -/
theorem zRadical_mul_eq_zRadical_inf (A B : Ideal S) :
    (A * B).zRadical = (A ⊓ B).zRadical :=
  le_antisymm (zRadical_mono mul_le_inf)
    ((zRadical_mono inf_le_left |> fun h1 ↦ le_inf h1 (zRadical_mono inf_le_right)).trans
      (zRadical_inf_zRadical_le_zRadical_mul A B))

/-- The $z$-radical distributes over binary ideal intersection:
`(A ⊓ B).zRadical = A.zRadical ⊓ B.zRadical`. -/
theorem zRadical_inf (A B : Ideal S) :
    (A ⊓ B).zRadical = A.zRadical ⊓ B.zRadical :=
  le_antisymm (le_inf (zRadical_mono inf_le_left) (zRadical_mono inf_le_right))
    ((zRadical_inf_zRadical_le_zRadical_mul A B).trans (zRadical_mono mul_le_inf))

/-- The $z$-radical of a product equals the intersection of the $z$-radicals:
`(A * B).zRadical = A.zRadical ⊓ B.zRadical`. -/
theorem zRadical_mul (A B : Ideal S) :
    (A * B).zRadical = A.zRadical ⊓ B.zRadical :=
  (zRadical_mul_eq_zRadical_inf A B).trans (zRadical_inf A B)

/-- Bundled summary of the closure, monotonicity, idempotence, and product/intersection laws of
the $z$-radical operator for ideals `A, B : Ideal S`. -/
theorem zRadical_properties (A B : Ideal S) :
    (A.zRadical.IsZIdeal ∧ A ≤ A.zRadical) ∧
      (A ≤ B → A.zRadical ≤ B.zRadical) ∧
      A.zRadical.zRadical = A.zRadical ∧
      ((A * B).zRadical = (A ⊓ B).zRadical ∧ (A ⊓ B).zRadical = A.zRadical ⊓ B.zRadical) :=
  ⟨⟨zRadical_isZIdeal A, le_zRadical A⟩, zRadical_mono, zRadical_idem A,
    zRadical_mul_eq_zRadical_inf A B, zRadical_inf A B⟩

variable (S) in
/-- `Ideal.zRadical` packaged as a `ClosureOperator` on `Ideal S`. -/
def zRadicalOperator : ClosureOperator (Ideal S) where
  toFun := zRadical
  monotone' _ _ := zRadical_mono
  le_closure' := le_zRadical
  idempotent' := zRadical_idem

/-- Evaluating `Ideal.zRadicalOperator S` at `A` yields `A.zRadical`. -/
@[simp, grind =]
theorem zRadicalOperator_apply (A : Ideal S) : zRadicalOperator S A = A.zRadical := rfl

/-! ### Theorem 6: $z$-Ideals Coincide with $z$-Radical Ideals -/

/-- Every ring $z$-ideal coincides with its $z$-radical. -/
theorem IsZIdeal.zRadical_eq {A : Ideal S} (hA : A.IsZIdeal) : A.zRadical = A := by
  refine le_antisymm (fun x hx ↦ ?_) (le_zRadical A)
  by_contra hxA
  have hdisj : Disjoint (A : Set S) (Submonoid.powers x : Set S) :=
    ((disjoint_powers_iff_notMem x hA.isRadical).mpr hxA).symm
  obtain ⟨P, hAP, hPp, hPz, hPdisj⟩ := exists_isPrime_isZIdeal_le_disjoint hA hdisj
  have hxP : x ∉ P := Set.disjoint_right.mp hPdisj (Submonoid.mem_powers x)
  exact hxP (mem_zRadical_iff.mp hx (isZPrime_of_isPrime_and_isZIdeal hPp hPz) hAP)

/-- Every ring $z$-ideal is a $z$-radical ideal. -/
theorem IsZIdeal.isZRadical {A : Ideal S} (hA : A.IsZIdeal) : A.IsZRadical :=
  hA.zRadical_eq

/-- Every $z$-radical ideal is a ring $z$-ideal. -/
theorem IsZRadical.isZIdeal {A : Ideal S} (hA : A.IsZRadical) : A.IsZIdeal := by
  rw [← isZRadical_iff.mp hA]
  exact zRadical_isZIdeal A

/-- An ideal `A : Ideal S` is a ring $z$-ideal if and only if it is a $z$-radical ideal. -/
theorem isZIdeal_iff_isZRadical {A : Ideal S} : A.IsZIdeal ↔ A.IsZRadical :=
  ⟨IsZIdeal.isZRadical, IsZRadical.isZIdeal⟩

/-! ### Proposition 7: $z$-Prime Ideals Coincide with $z$-Strongly Irreducible Ideals -/

/-- Every $z$-prime ideal is $z$-strongly irreducible. -/
theorem IsZPrime.isZStronglyIrreducible {P : Ideal S} (hP : P.IsZPrime) :
    P.IsZStronglyIrreducible :=
  ⟨hP.isZIdeal, hP.ne_top, fun _ _ hA hB hAB ↦
    hP.mul_le hA hB (mul_le_inf.trans hAB)⟩

/-- Every $z$-strongly irreducible ideal of a commutative semiring is $z$-prime. -/
theorem IsZStronglyIrreducible.isZPrime {P : Ideal S} (hP : P.IsZStronglyIrreducible) :
    P.IsZPrime := by
  refine ⟨hP.isZIdeal, hP.ne_top, fun A B _ _ hABP ↦ ?_⟩
  have hinf_le_P : A ⊓ B ≤ P := by
    calc
      A ⊓ B ≤ (A ⊓ B).zRadical := le_zRadical _
      _ = (A * B).zRadical := (zRadical_mul_eq_zRadical_inf A B).symm
      _ ≤ P.zRadical := zRadical_mono hABP
      _ = P := hP.isZIdeal.zRadical_eq
  exact hP.isStronglyIrreducible.inf_le hinf_le_P

/-- An ideal `P : Ideal S` of a commutative semiring `S` is $z$-prime if and only if it is
$z$-strongly irreducible. -/
theorem isZPrime_iff_isZStronglyIrreducible {P : Ideal S} :
    P.IsZPrime ↔ P.IsZStronglyIrreducible :=
  ⟨IsZPrime.isZStronglyIrreducible, IsZStronglyIrreducible.isZPrime⟩

end CommSemiring

end Ideal
