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

public import PaperLib.RingTheory.Ideal.ZIdeal

/-!
# $z$-Prime Ideals, Radicality, $z$-Semiprimality, and $z$-Maximality Without BZI Assumptions

This module formalizes the first part and concluding remark of Ahmed Maatallah and Amartya
Goswami, *Further remarks on $z$-ideals of semirings* (`arXiv:2505.06360`,
`paper.tex`), establishing:

1. **Dispensing with the bzi-semiring hypothesis for $z$-prime ideals (Theorem 1 & Remark 2)**:
   over any commutative semiring `S`, an ideal `P : Ideal S` is $z$-prime if and only if it is both
   prime and a ring $z$-ideal (`Ideal.isZPrime_iff_isPrime_and_isZIdeal`), using the $z$-closure
   multiplication identity `(A.zClosure * B.zClosure).zClosure = (A * B).zClosure` instead of
   assuming `Ring.IsBZISemiring S`.
2. **Radicality of $z$-ideals via $\mathcal{M}_x = \mathcal{M}_{x^n}$ (Lemma 3)**: direct proof
   via `Ideal.maximalIdealInter_pow` that every ring $z$-ideal of `S` is radical
   (`Ideal.isRadical_of_isZIdeal_via_maximalIdealInter`, agreeing with `Ideal.IsZIdeal.isRadical`).
3. **$z$-semiprimality of $z$-ideals (Proposition 4)**: if `P` is a $z$-ideal and `A ^ 2 ≤ P` for
   an arbitrary ideal `A`, then `A ≤ P` (`Ideal.le_of_sq_le_of_isZIdeal`); in particular, every
   proper $z$-ideal is $z$-semiprime (`Ideal.IsZIdeal.isZSemiprime`).
4. **Maximal vs. $z$-maximal coincidence and $z$-closure of radicals (Remark 8)**: every ideal
   is $z$-maximal if and only if it is maximal (`Ideal.isZMaximal_iff_isMaximal`), and the
   $z$-closure of an ideal equals the $z$-closure of its radical
   (`Ideal.zClosure_eq_zClosure_radical`).

## Main declarations

- `Ideal.isZPrime_of_isPrime_and_isZIdeal`, `Ideal.IsZPrime.isPrime`,
  `Ideal.isZPrime_iff_isPrime_and_isZIdeal`.
- `Ideal.isRadical_of_isZIdeal_via_maximalIdealInter`.
- `Ideal.le_of_sq_le_of_isZIdeal`, `Ideal.IsZIdeal.isZSemiprime`.
- `Ideal.IsMaximal.isZMaximal`, `Ideal.IsZMaximal.isMaximal`, `Ideal.isZMaximal_iff_isMaximal`,
  `Ideal.zClosure_radical_eq_zClosure`, `Ideal.zClosure_eq_zClosure_radical`.

## Source correspondence

Anchored to `paper.tex` (`arXiv:2505.06360`, 2025-05-09):

- Lines 68–80: `Ideal.IsZIdeal`, `Ideal.IsZMaximal`, `Ideal.IsZSemiprime`, `Ideal.IsZPrime`,
  `Ideal.maximalIdealInter`, `Ring.IsBZISemiring`, `Ideal.zClosure`
  (`PaperLib.Topology.Separation.PSpace`, `PaperLib.RingTheory.Ideal.ZZeroIdeal`,
  `PaperLib.RingTheory.Ideal.ZIdeal`).
- `\label{wbzi}` (Theorem 1, lines 81–92) and Remark 2 (lines 94–96):
  `Ideal.isZPrime_of_isPrime_and_isZIdeal`, `Ideal.IsZPrime.isPrime`,
  `Ideal.isZPrime_iff_isPrime_and_isZIdeal` (free of `Ring.IsBZISemiring`).
- `\label{radical}` (Lemma 3, lines 102–111):
  `Ideal.isRadical_of_isZIdeal_via_maximalIdealInter` (and `Ideal.IsZIdeal.isRadical`).
- Proposition 4 (lines 98–100, 113–122): `Ideal.le_of_sq_le_of_isZIdeal`,
  `Ideal.IsZIdeal.isZSemiprime`.
- Remark 8 (lines 216–230): `Ideal.IsMaximal.isZMaximal`, `Ideal.IsZMaximal.isMaximal`,
  `Ideal.isZMaximal_iff_isMaximal`, `Ideal.zClosure_radical_eq_zClosure`,
  `Ideal.zClosure_eq_zClosure_radical`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Ideal

section CommSemiring

variable {S : Type*} [CommSemiring S]

/-! ### Theorem 1 and Remark 2: $z$-Prime Ideals Without BZI Assumptions -/

/-- Every prime ring $z$-ideal is $z$-prime. -/
theorem isZPrime_of_isPrime_and_isZIdeal {P : Ideal S} (hPp : P.IsPrime) (hPz : P.IsZIdeal) :
    P.IsZPrime :=
  ⟨hPz, hPp.ne_top, fun _ _ _ _ hAB ↦ hPp.mul_le.mp hAB⟩

/-- Every $z$-prime ideal of an arbitrary commutative semiring `S` is a prime ideal. -/
theorem IsZPrime.isPrime {P : Ideal S} (hP : P.IsZPrime) : P.IsPrime := by
  refine ⟨hP.ne_top, fun {a b} hab ↦ ?_⟩
  have hmul : span {a} * span {b} ≤ P := by
    rw [span_singleton_mul_span_singleton, span_le]
    exact Set.singleton_subset_iff.mpr hab
  have hcl : (span {a}).zClosure * (span {b}).zClosure ≤ P := by
    calc
      (span {a}).zClosure * (span {b}).zClosure ≤
          ((span {a}).zClosure * (span {b}).zClosure).zClosure := le_zClosure _
      _ = (span {a} * span {b}).zClosure := zClosure_zClosure_mul_zClosure _ _
      _ ≤ P.zClosure := zClosure_mono hmul
      _ = P := hP.isZIdeal.zClosure_eq
  rcases hP.mul_le (zClosure_isZIdeal _) (zClosure_isZIdeal _) hcl with ha | hb
  · exact Or.inl (ha (le_zClosure _ (subset_span (Set.mem_singleton a))))
  · exact Or.inr (hb (le_zClosure _ (subset_span (Set.mem_singleton b))))

/-- An ideal `P` of a commutative semiring `S` is $z$-prime if and only if it is a prime
ring $z$-ideal, without requiring `S` to be a bzi-semiring. -/
theorem isZPrime_iff_isPrime_and_isZIdeal {P : Ideal S} :
    P.IsZPrime ↔ P.IsPrime ∧ P.IsZIdeal :=
  ⟨fun h ↦ ⟨h.isPrime, h.isZIdeal⟩, fun ⟨hp, hz⟩ ↦ isZPrime_of_isPrime_and_isZIdeal hp hz⟩

/-! ### Lemma 3 and Proposition 4: Radicality and $z$-Semiprimality -/

/-- Every ring $z$-ideal of a commutative semiring `S` is radical, proved via
`Ideal.maximalIdealInter_pow` ($\mathcal{M}_x = \mathcal{M}_{x^n}$ for $n \ge 1$). -/
theorem isRadical_of_isZIdeal_via_maximalIdealInter {I : Ideal S} (hI : I.IsZIdeal) :
    I.IsRadical := by
  intro x ⟨n, hxn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero] at hxn
    exact I.eq_top_of_isUnit_mem hxn isUnit_one ▸ Submodule.mem_top
  · have hle : maximalIdealInter x ≤ I := by
      rw [← maximalIdealInter_pow hn]
      exact isZIdeal_iff_maximalIdealInter_le.mp hI (x ^ n) hxn
    exact hle (mem_maximalIdealInter_self x)

/-- If `P : Ideal S` is a ring $z$-ideal and `A : Ideal S` satisfies `A ^ 2 ≤ P`, then
`A ≤ P`. -/
theorem le_of_sq_le_of_isZIdeal {P A : Ideal S} (hP : P.IsZIdeal) (hAP : A ^ 2 ≤ P) :
    A ≤ P := by
  calc
    A ≤ A.radical := le_radical
    _ = (A ^ 2).radical := (radical_pow A two_ne_zero).symm
    _ ≤ P.radical := radical_mono hAP
    _ = P := hP.isRadical.radical

/-- Every proper ring $z$-ideal of a commutative semiring is $z$-semiprime. -/
theorem IsZIdeal.isZSemiprime {P : Ideal S} (hP : P.IsZIdeal) (hne : P ≠ ⊤) : P.IsZSemiprime :=
  ⟨hP, hne, fun _ _ hAP ↦ le_of_sq_le_of_isZIdeal hP hAP⟩

/-! ### Remark 8: $z$-Maximal Ideals and $z$-Closure of Radicals -/

/-- Every maximal ideal of a commutative semiring is $z$-maximal. -/
theorem IsMaximal.isZMaximal {M : Ideal S} (hM : M.IsMaximal) : M.IsZMaximal :=
  ⟨hM.isZIdeal, hM.ne_top, fun _ _ hJne hMJ ↦ hM.eq_of_le hJne hMJ⟩

/-- Every $z$-maximal ideal of a commutative semiring is maximal. -/
theorem IsZMaximal.isMaximal {M : Ideal S} (hM : M.IsZMaximal) : M.IsMaximal := by
  obtain ⟨R, hRmax, hMR⟩ := exists_le_maximal M hM.ne_top
  exact hM.eq_of_le hRmax.isZIdeal hRmax.ne_top hMR ▸ hRmax

/-- An ideal of a commutative semiring is $z$-maximal if and only if it is maximal. -/
theorem isZMaximal_iff_isMaximal {M : Ideal S} : M.IsZMaximal ↔ M.IsMaximal :=
  ⟨IsZMaximal.isMaximal, IsMaximal.isZMaximal⟩

/-- For any ideal `A : Ideal S`, `A.radical.zClosure = A.zClosure`. -/
@[simp]
theorem zClosure_radical_eq_zClosure (A : Ideal S) : A.radical.zClosure = A.zClosure :=
  le_antisymm
    ((zClosure_le_iff (zClosure_isZIdeal A)).mpr
      ((zClosure_isZIdeal A).isRadical.radical_le_iff.mpr (le_zClosure A)))
    (zClosure_mono le_radical)

/-- For any ideal `A : Ideal S`, `A.zClosure = A.radical.zClosure`. -/
theorem zClosure_eq_zClosure_radical (A : Ideal S) : A.zClosure = A.radical.zClosure :=
  (zClosure_radical_eq_zClosure A).symm

end CommSemiring

end Ideal
