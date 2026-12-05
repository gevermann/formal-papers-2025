/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P\'eter P. Varj\'u, Max Wenqiang Xu, "A
   random polynomial with multiplicative coefficients is almost surely irreducible",
   arXiv:2511.04240 (v2), https://arxiv.org/abs/2511.04240 (DOI:
   https://doi.org/10.1093/imrn/rnag178). Original paper copyright (c) 2025-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Transcendental.MahlerCompBound

import PaperLib.Algebra.Polynomial.LinearRecurrenceGcd

/-!
# Exceptional Polynomials, Exceptional Residues, and the Konyagin Recurrence Lemma

Complete, `sorry`-free, **Standard Lean axioms** Lean 4 formalization of the exceptional polynomial
and exceptional residue machinery from Section 3 (`lm:recurrence`, `lm:large-element`) and Section 4
(`lm:number-exceptional`) of Péter P. Varjú and Max Wenqiang Xu, *A random polynomial with
multiplicative coefficients is almost surely irreducible* (`arXiv:2511.04240`,
`Fekete_Polynomial.tex`).

## Main declarations

- **Exceptional polynomials and residues**:
  - `Papers.arxiv_2511_04240.IsExceptionalPoly`, `Papers.arxiv_2511_04240.isExceptionalPoly_def`,
    `isExceptionalPoly_iff`, `zero_not_isExceptionalPoly`: definition and API for
    $(l, q)$-exceptional integer polynomials $P \in \mathbb{Z}[X]$ with $P \ne 0$,
    $\deg P \le l$, and $M(P) \le q^{1 / (l + 1)^2}$.
  - `IsExceptionalResidue`, `isExceptionalResidue_def`,
    `isExceptionalResidue_iff`, `zero_isExceptionalResidue`,
    `one_isExceptionalResidue`: definition and basic witnesses for $l$-exceptional
    residues in $\mathbb{Z} / q\mathbb{Z}$.
- **Derivative-pair recurrence (Lemma `lm:recurrence`)**:
  - `derivPairTerm`, `derivPairRecurrence`, and their `_def`/`@[simp]` APIs.
  - `isRoot_of_derivPairRecurrence_zero_one`: if $(\xi_1, \xi_2) \ne (0, 0)$ and the
    recurrence vanishes at $j_0 = 0, 1$, then $a$ is a root of $\sum_{j=0}^l \alpha_j X^j$.
  - `Papers.arxiv_2511_04240.derivPairRecurrence_eq_zero_of_doubleRoot`: if $a$ is a double root of
    $\sum_{j=0}^l \alpha_j X^j$, then the recurrence vanishes for all $j_0$ and all $\xi_1, \xi_2$.
- **Counting exceptional polynomials and residues (Lemma `lm:number-exceptional`)**:
  - `exceptionalPolysFinset`, `mem_exceptionalPolysFinset_iff`: finite set of all
    $(l, q)$-exceptional integer polynomials.
  - `exists_card_exceptionalPolys_le`: the number of $(l, q)$-exceptional polynomials is
    at most $C(l) q^{1 / (l + 1)}$ for all $q \ge 1$.
  - `exists_card_exceptionalResidues_le`: for prime $q$, the number of $l$-exceptional
    residues in $\mathbb{Z} / q\mathbb{Z}$ is at most $C(l) q^{1 / (l + 1)}$.
  - `exists_nonExceptionalResidue_of_prime_large`: for $l \ge 1$ and all sufficiently large
    primes $q$, there exists a non-exceptional residue $a \in \mathbb{Z} / q\mathbb{Z}$.
- **Arithmetic-progression smallness implies exceptionality (Lemma `lm:large-element`, repaired)**:
  - `exists_exceptionalResidue_of_small_derivPair_ap`: repaired statement requiring
    `¬ q ∣ k` in addition to `0 < k`.
  - `not_largeElement_without_not_dvd`: compiling counterexample disproving the unrepaired
    statement without `¬ q ∣ k` via $k = q$, $j_0 = 0$, $(\xi_1, \xi_2) = (0, 1)$, and a
    non-exceptional residue $a \in \mathbb{Z} / q\mathbb{Z}$.

## Source correspondence

Corresponds to `Fekete_Polynomial.tex`:
- Section 3 (`\label{sc:equidistribution}`, lines 464–469): `IsExceptionalPoly`,
  `Papers.arxiv_2511_04240.IsExceptionalResidue`.
- Section 3 (`\label{lm:recurrence}`, lines 539–588): `Papers.arxiv_2511_04240.derivPairTerm`,
  `derivPairRecurrence`, `isRoot_of_derivPairRecurrence_zero_one`,
  `Papers.arxiv_2511_04240.derivPairRecurrence_eq_zero_of_doubleRoot`.
- Section 3 (`\label{lm:large-element}`, lines 510–521, 640–712):
  `Papers.arxiv_2511_04240.exists_exceptionalResidue_of_small_derivPair_ap`,
  `Papers.arxiv_2511_04240.not_largeElement_without_not_dvd`.
- Section 4 (`\label{lm:number-exceptional}`, lines 865–877):
  `exceptionalPolysFinset`, `mem_exceptionalPolysFinset_iff`,
  `exists_card_exceptionalPolys_le`, `exists_card_exceptionalResidues_le`.
-/

@[expose] public section

open scoped Polynomial

namespace Papers.arxiv_2511_04240

section ExceptionalDefs

/-- A polynomial `P : ℤ[X]` is `(l, q)`-exceptional if it is nonzero, has degree at most `l`,
and satisfies `M(P) ≤ q ^ (1 / (l + 1) ^ 2)`. -/
def IsExceptionalPoly (l q : ℕ) (P : ℤ[X]) : Prop :=
  P ≠ 0 ∧ P.natDegree ≤ l ∧
    (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2511_04240.IsExceptionalPoly`. -/
theorem isExceptionalPoly_def (l q : ℕ) (P : ℤ[X]) :
    IsExceptionalPoly l q P ↔
      P ≠ 0 ∧ P.natDegree ≤ l ∧
        (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2) :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2511_04240.IsExceptionalPoly` with implicit arguments. -/
theorem isExceptionalPoly_iff {l q : ℕ} {P : ℤ[X]} :
    IsExceptionalPoly l q P ↔
      P ≠ 0 ∧ P.natDegree ≤ l ∧
        (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2) :=
  Iff.rfl

/-- The zero polynomial is never `(l, q)`-exceptional. -/
@[simp]
theorem zero_not_isExceptionalPoly (l q : ℕ) : ¬ IsExceptionalPoly l q 0 :=
  fun h ↦ h.1 rfl

/-- An `(l, q)`-exceptional polynomial is nonzero. -/
theorem IsExceptionalPoly.ne_zero {l q : ℕ} {P : ℤ[X]} (h : IsExceptionalPoly l q P) : P ≠ 0 :=
  h.1

/-- An `(l, q)`-exceptional polynomial has `natDegree ≤ l`. -/
theorem IsExceptionalPoly.natDegree_le {l q : ℕ} {P : ℤ[X]} (h : IsExceptionalPoly l q P) :
    P.natDegree ≤ l :=
  h.2.1

/-- An `(l, q)`-exceptional polynomial satisfies the Mahler measure bound
`M(P) ≤ q ^ (1 / (l + 1) ^ 2)`. -/
theorem IsExceptionalPoly.mahlerMeasure_le {l q : ℕ} {P : ℤ[X]} (h : IsExceptionalPoly l q P) :
    (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2) :=
  h.2.2

/-- A residue `a : ZMod q` is `l`-exceptional if it is a root of the reduction modulo `q` of some
`(l, q)`-exceptional integer polynomial. -/
def IsExceptionalResidue (l q : ℕ) (a : ZMod q) : Prop :=
  ∃ P : ℤ[X], IsExceptionalPoly l q P ∧ Polynomial.IsRoot (P.map (Int.castRingHom (ZMod q))) a

/-- Definitional unfolding of `Papers.arxiv_2511_04240.IsExceptionalResidue`. -/
theorem isExceptionalResidue_def (l q : ℕ) (a : ZMod q) :
    IsExceptionalResidue l q a ↔
      ∃ P : ℤ[X], IsExceptionalPoly l q P ∧
        Polynomial.IsRoot (P.map (Int.castRingHom (ZMod q))) a :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2511_04240.IsExceptionalResidue` with implicit arguments. -/
theorem isExceptionalResidue_iff {l q : ℕ} {a : ZMod q} :
    IsExceptionalResidue l q a ↔
      ∃ P : ℤ[X], IsExceptionalPoly l q P ∧
        Polynomial.IsRoot (P.map (Int.castRingHom (ZMod q))) a :=
  Iff.rfl

/-- For `1 ≤ l` and `1 ≤ q`, the residue `0 : ZMod q` is `l`-exceptional (witnessed by `X`). -/
theorem zero_isExceptionalResidue {l q : ℕ} (hl : 1 ≤ l) (hq : 1 ≤ q) :
    IsExceptionalResidue l q 0 := by
  refine ⟨Polynomial.X, ⟨Polynomial.X_ne_zero, by simpa using hl, ?_⟩, ?_⟩
  · have hX : ((Polynomial.X : ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
      simpa using Polynomial.mahlerMeasure_X_sub_C (0 : ℂ)
    rw [hX]
    exact Real.one_le_rpow (by exact_mod_cast hq) (by positivity)
  · simp [Polynomial.IsRoot]

/-- For `1 ≤ l` and `1 ≤ q`, the residue `1 : ZMod q` is `l`-exceptional (witnessed by `X - 1`). -/
theorem one_isExceptionalResidue {l q : ℕ} (hl : 1 ≤ l) (hq : 1 ≤ q) :
    IsExceptionalResidue l q 1 := by
  refine ⟨Polynomial.X - 1, ⟨Polynomial.X_sub_C_ne_zero 1, ?_, ?_⟩, ?_⟩
  · have hdeg : (Polynomial.X - 1 : ℤ[X]).natDegree = 1 := by
      simpa using Polynomial.natDegree_X_sub_C (1 : ℤ)
    omega
  · have hM : ((Polynomial.X - 1 : ℤ[X]).map (Int.castRingHom ℂ)).mahlerMeasure = 1 := by
      have hm : (Polynomial.X - 1 : ℤ[X]).map (Int.castRingHom ℂ) =
          Polynomial.X - Polynomial.C (1 : ℂ) := by
        simp
      rw [hm, Polynomial.mahlerMeasure_X_sub_C]
      simp
    rw [hM]
    exact Real.one_le_rpow (by exact_mod_cast hq) (by positivity)
  · simp [Polynomial.IsRoot]

end ExceptionalDefs

section DerivPairRecurrence

/-- The `m`-th term `ξ₁ * a ^ m + ξ₂ * m * a ^ (m - 1)` in `ZMod q`, with the convention
`0 * 0⁻¹ = 0` and `0 ^ 0 = 1`. -/
def derivPairTerm {q : ℕ} (a ξ₁ ξ₂ : ZMod q) (m : ℕ) : ZMod q :=
  ξ₁ * a ^ m + ξ₂ * (m : ZMod q) * (if m = 0 then 0 else a ^ (m - 1))

/-- Definitional unfolding of `Papers.arxiv_2511_04240.derivPairTerm`. -/
theorem derivPairTerm_def {q : ℕ} (a ξ₁ ξ₂ : ZMod q) (m : ℕ) :
    derivPairTerm a ξ₁ ξ₂ m =
      ξ₁ * a ^ m + ξ₂ * (m : ZMod q) * (if m = 0 then 0 else a ^ (m - 1)) :=
  rfl

/-- Evaluation of `Papers.arxiv_2511_04240.derivPairTerm` at `m = 0`. -/
@[simp]
theorem derivPairTerm_zero {q : ℕ} (a ξ₁ ξ₂ : ZMod q) :
    derivPairTerm a ξ₁ ξ₂ 0 = ξ₁ := by
  simp [derivPairTerm]

/-- Evaluation of `Papers.arxiv_2511_04240.derivPairTerm` at `m + 1`. -/
@[simp]
theorem derivPairTerm_succ {q : ℕ} (a ξ₁ ξ₂ : ZMod q) (m : ℕ) :
    derivPairTerm a ξ₁ ξ₂ (m + 1) =
      ξ₁ * a ^ (m + 1) + ξ₂ * ((m + 1 : ℕ) : ZMod q) * a ^ m := by
  simp [derivPairTerm]

/-- The linear recurrence sum `∑ j ≤ l, α j * derivPairTerm a ξ₁ ξ₂ (j + j₀)` in `ZMod q`. -/
def derivPairRecurrence {q : ℕ} (a ξ₁ ξ₂ : ZMod q) (α : ℕ → ZMod q) (l j₀ : ℕ) : ZMod q :=
  ∑ j ∈ Finset.range (l + 1), α j * derivPairTerm a ξ₁ ξ₂ (j + j₀)

/-- Definitional unfolding of `Papers.arxiv_2511_04240.derivPairRecurrence`. -/
theorem derivPairRecurrence_def {q : ℕ} (a ξ₁ ξ₂ : ZMod q) (α : ℕ → ZMod q) (l j₀ : ℕ) :
    derivPairRecurrence a ξ₁ ξ₂ α l j₀ =
      ∑ j ∈ Finset.range (l + 1), α j * derivPairTerm a ξ₁ ξ₂ (j + j₀) :=
  rfl

private lemma derivPairTerm_succ_sub_mul {q : ℕ} (a ξ₁ ξ₂ : ZMod q) (j : ℕ) :
    derivPairTerm a ξ₁ ξ₂ (j + 1) - a * derivPairTerm a ξ₁ ξ₂ j = ξ₂ * a ^ j := by
  cases j with
  | zero =>
    simp only [zero_add, derivPairTerm_succ, pow_one, Nat.cast_one, pow_zero, mul_one,
      derivPairTerm_zero]
    ring
  | succ m =>
    simp only [derivPairTerm_succ, Nat.cast_add, Nat.cast_one]
    rw [show a ^ (m + 1 + 1) = a * a ^ (m + 1) by rw [pow_succ']]
    rw [show a ^ (m + 1) = a * a ^ m by rw [pow_succ']]
    ring

/-- **Recurrence lemma, Part 1 (`lm:recurrence`):** over a prime field `ZMod q`, if
`(ξ₁, ξ₂) ≠ (0, 0)` and `derivPairRecurrence a ξ₁ ξ₂ α l` vanishes at `j₀ = 0` and `j₀ = 1`, then
`a` is a root of `∑ j ∈ Finset.range (l + 1), C (α j) * X ^ j`. -/
theorem isRoot_of_derivPairRecurrence_zero_one {q : ℕ} [Fact (Nat.Prime q)]
    {a ξ₁ ξ₂ : ZMod q} {α : ℕ → ZMod q} {l : ℕ}
    (hξ : (ξ₁, ξ₂) ≠ (0, 0))
    (h0 : derivPairRecurrence a ξ₁ ξ₂ α l 0 = 0)
    (h1 : derivPairRecurrence a ξ₁ ξ₂ α l 1 = 0) :
    (∑ j ∈ Finset.range (l + 1), Polynomial.C (α j) * Polynomial.X ^ j).IsRoot a := by
  rw [Polynomial.IsRoot.def, ← Polynomial.coe_evalRingHom, map_sum]
  have heval :
      ∑ j ∈ Finset.range (l + 1),
          Polynomial.evalRingHom a (Polynomial.C (α j) * Polynomial.X ^ j) =
        ∑ j ∈ Finset.range (l + 1), α j * a ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  rw [heval]
  by_cases hξ₂ : ξ₂ = 0
  · have hξ₁ : ξ₁ ≠ 0 := by
      intro h
      exact hξ (Prod.ext h hξ₂)
    have hsum : ξ₁ * ∑ j ∈ Finset.range (l + 1), α j * a ^ j = 0 := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.range (l + 1), ξ₁ * (α j * a ^ j)
          = ∑ j ∈ Finset.range (l + 1), α j * derivPairTerm a ξ₁ 0 (j + 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [add_zero, derivPairTerm_def, zero_mul, add_zero]
            ring
        _ = derivPairRecurrence a ξ₁ 0 α l 0 := rfl
        _ = 0 := hξ₂ ▸ h0
    exact (mul_eq_zero.mp hsum).resolve_left hξ₁
  · have hsum : ξ₂ * ∑ j ∈ Finset.range (l + 1), α j * a ^ j = 0 := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.range (l + 1), ξ₂ * (α j * a ^ j)
          = ∑ j ∈ Finset.range (l + 1),
              α j * (derivPairTerm a ξ₁ ξ₂ (j + 1) - a * derivPairTerm a ξ₁ ξ₂ j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [derivPairTerm_succ_sub_mul]
            ring
        _ = (∑ j ∈ Finset.range (l + 1), α j * derivPairTerm a ξ₁ ξ₂ (j + 1)) -
              a * ∑ j ∈ Finset.range (l + 1), α j * derivPairTerm a ξ₁ ξ₂ (j + 0) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [add_zero]
            ring
        _ = derivPairRecurrence a ξ₁ ξ₂ α l 1 - a * derivPairRecurrence a ξ₁ ξ₂ α l 0 := rfl
        _ = 0 := by rw [h1, h0, mul_zero, sub_zero]
    exact (mul_eq_zero.mp hsum).resolve_left hξ₂

private lemma eval_derivative_X_pow {q : ℕ} (a : ZMod q) (m : ℕ) :
    Polynomial.eval a (Polynomial.derivative (Polynomial.X ^ m : (ZMod q)[X])) =
      (m : ZMod q) * (if m = 0 then 0 else a ^ (m - 1)) := by
  cases m with
  | zero => simp
  | succ k => simp

/-- **Recurrence lemma, Part 2 (`lm:recurrence`):** if `a : ZMod q` is a double root of
`P = ∑ j ∈ Finset.range (l + 1), C (α j) * X ^ j` (both `P` and `P.derivative` vanish at `a`),
then `derivPairRecurrence a ξ₁ ξ₂ α l j₀ = 0` for all `j₀ : ℕ` and all `ξ₁, ξ₂ : ZMod q`. -/
theorem derivPairRecurrence_eq_zero_of_doubleRoot {q : ℕ} {a : ZMod q} {α : ℕ → ZMod q} {l : ℕ}
    (hroot : (∑ j ∈ Finset.range (l + 1), Polynomial.C (α j) * Polynomial.X ^ j).IsRoot a)
    (hdroot :
      (Polynomial.derivative
        (∑ j ∈ Finset.range (l + 1), Polynomial.C (α j) * Polynomial.X ^ j)).IsRoot a)
    (j₀ : ℕ) (ξ₁ ξ₂ : ZMod q) :
    derivPairRecurrence a ξ₁ ξ₂ α l j₀ = 0 := by
  set P : (ZMod q)[X] := ∑ j ∈ Finset.range (l + 1), Polynomial.C (α j) * Polynomial.X ^ j
  set Q : (ZMod q)[X] := Polynomial.X ^ j₀ * P
  have hQ_eq : Q = ∑ j ∈ Finset.range (l + 1), Polynomial.C (α j) * Polynomial.X ^ (j + j₀) := by
    simp only [Q, P, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, mul_comm (Polynomial.X ^ j₀), mul_assoc, ← pow_add, add_comm j₀ j]
  have hQ_eval : Polynomial.eval a Q = 0 := by
    simp [Q, hroot.eq_zero]
  have hQ_deval : Polynomial.eval a (Polynomial.derivative Q) = 0 := by
    simp [Q, Polynomial.derivative_mul, hroot.eq_zero, hdroot.eq_zero]
  have h1 : ∑ j ∈ Finset.range (l + 1), α j * a ^ (j + j₀) = 0 := by
    rw [hQ_eq, ← Polynomial.coe_evalRingHom, map_sum] at hQ_eval
    simpa using hQ_eval
  have h2 : ∑ j ∈ Finset.range (l + 1),
      α j * (((j + j₀ : ℕ) : ZMod q) * (if j + j₀ = 0 then 0 else a ^ (j + j₀ - 1))) = 0 := by
    rw [hQ_eq, map_sum, ← Polynomial.coe_evalRingHom, map_sum] at hQ_deval
    convert hQ_deval using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.derivative_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, eval_derivative_X_pow]
  calc derivPairRecurrence a ξ₁ ξ₂ α l j₀
      = ∑ j ∈ Finset.range (l + 1),
          (ξ₁ * (α j * a ^ (j + j₀)) +
            ξ₂ * (α j * (((j + j₀ : ℕ) : ZMod q) *
              (if j + j₀ = 0 then 0 else a ^ (j + j₀ - 1))))) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [derivPairTerm_def]
        ring
    _ = ξ₁ * (∑ j ∈ Finset.range (l + 1), α j * a ^ (j + j₀)) +
          ξ₂ * (∑ j ∈ Finset.range (l + 1),
            α j * (((j + j₀ : ℕ) : ZMod q) *
              (if j + j₀ = 0 then 0 else a ^ (j + j₀ - 1)))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = 0 := by rw [h1, h2, mul_zero, mul_zero, add_zero]

end DerivPairRecurrence

section CountingExceptional

/-- Explicit coefficient-magnitude bound `⌊2 ^ l * q ^ (1 / (l + 1) ^ 2)⌋₊` satisfied by every
coefficient of an `(l, q)`-exceptional integer polynomial. -/
noncomputable def exceptionalPolyCoeffBound (l q : ℕ) : ℕ :=
  ⌊(2 : ℝ) ^ l * (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2)⌋₊

/-- Definitional unfolding of `Papers.arxiv_2511_04240.exceptionalPolyCoeffBound`. -/
theorem exceptionalPolyCoeffBound_def (l q : ℕ) :
    exceptionalPolyCoeffBound l q = ⌊(2 : ℝ) ^ l * (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2)⌋₊ :=
  rfl

/-- The finite set of all `(l, q)`-exceptional polynomials in `ℤ[X]`. -/
noncomputable def exceptionalPolysFinset (l q : ℕ) : Finset ℤ[X] := by
  classical
  let B : ℤ := exceptionalPolyCoeffBound l q
  exact ((Fintype.piFinset fun _ : Fin (l + 1) ↦ Finset.Icc (-B) B).image
    fun f ↦ ∑ i : Fin (l + 1), Polynomial.monomial (i : ℕ) (f i)).filter (IsExceptionalPoly l q)

private lemma natAbs_coeff_le_of_isExceptionalPoly {l q : ℕ} {P : ℤ[X]}
    (hP : IsExceptionalPoly l q P) (n : ℕ) :
    ((P.coeff n).natAbs : ℝ) ≤ (2 : ℝ) ^ l * (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2) := by
  have hnorm : ((P.coeff n).natAbs : ℝ) = ‖(P.map (Int.castRingHom ℂ)).coeff n‖ := by
    rw [Polynomial.coeff_map]
    simp
  rw [hnorm]
  have h1 := Polynomial.norm_coeff_le_two_pow_mul_mahlerMeasure n (P.map (Int.castRingHom ℂ))
  have hdeg : (P.map (Int.castRingHom ℂ)).natDegree = P.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℂ)) P
  rw [hdeg] at h1
  refine h1.trans ?_
  have hpow : (2 : ℝ) ^ P.natDegree ≤ (2 : ℝ) ^ l :=
    pow_le_pow_right₀ (by norm_num) hP.natDegree_le
  exact mul_le_mul hpow hP.mahlerMeasure_le (Polynomial.mahlerMeasure_nonneg _) (by positivity)

/-- Membership in `Papers.arxiv_2511_04240.exceptionalPolysFinset l q` is equivalent to
`Papers.arxiv_2511_04240.IsExceptionalPoly l q`. -/
@[simp]
theorem mem_exceptionalPolysFinset_iff {l q : ℕ} {P : ℤ[X]} :
    P ∈ exceptionalPolysFinset l q ↔ IsExceptionalPoly l q P := by
  classical
  simp only [exceptionalPolysFinset, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_Icc, and_iff_right_iff_imp]
  intro hP
  refine ⟨fun i : Fin (l + 1) ↦ P.coeff i, fun i ↦ ?_, ?_⟩
  · have hbound : (P.coeff i).natAbs ≤ exceptionalPolyCoeffBound l q :=
      Nat.le_floor (natAbs_coeff_le_of_isExceptionalPoly hP i)
    have hboundZ : |(P.coeff i : ℤ)| ≤ (exceptionalPolyCoeffBound l q : ℤ) := by
      have habs : (|(P.coeff i : ℤ)| : ℤ) = ((P.coeff i).natAbs : ℤ) := Int.abs_eq_natAbs _
      rw [habs]
      exact_mod_cast hbound
    exact abs_le.mp hboundZ
  · ext n
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hn : n < l + 1
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro i _ hi
        have hne : (i : ℕ) ≠ n := fun h ↦ hi (Fin.ext h)
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP.natDegree_le
          (by omega))).symm
      · intro i _
        have hne : (i : ℕ) ≠ n := by omega
        simp [hne]

/-- **Counting exceptional polynomials (`lm:number-exceptional`):** for every `l : ℕ`, there exists
`C > 0` such that the number of `(l, q)`-exceptional integer polynomials is at most
`C * q ^ (1 / (l + 1))` for all `q ≥ 1`. -/
theorem exists_card_exceptionalPolys_le (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
      ((exceptionalPolysFinset l q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / ((l : ℝ) + 1)) := by
  refine ⟨((2 : ℝ) ^ (l + 1) + 1) ^ (l + 1), by positivity, fun q hq ↦ ?_⟩
  classical
  let B₀ : ℕ := exceptionalPolyCoeffBound l q
  let B : ℤ := B₀
  have hcard_le : (exceptionalPolysFinset l q).card ≤ (2 * B₀ + 1) ^ (l + 1) := by
    have h1 : (exceptionalPolysFinset l q).card ≤
        ((Fintype.piFinset fun _ : Fin (l + 1) ↦ Finset.Icc (-B) B).image
          fun f ↦ ∑ i : Fin (l + 1), Polynomial.monomial (i : ℕ) (f i)).card :=
      Finset.card_filter_le _ _
    have h2 := Finset.card_image_le
      (s := Fintype.piFinset fun _ : Fin (l + 1) ↦ Finset.Icc (-B) B)
      (f := fun f ↦ ∑ i : Fin (l + 1), Polynomial.monomial (i : ℕ) (f i))
    have h3 : (Fintype.piFinset fun _ : Fin (l + 1) ↦ Finset.Icc (-B) B).card =
        (2 * B₀ + 1) ^ (l + 1) := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      rw [Int.card_Icc]
      have hsub : B + 1 - -B = ((2 * B₀ + 1 : ℕ) : ℤ) := by
        simp only [B]
        push_cast
        ring
      rw [hsub, Int.toNat_natCast]
    exact h1.trans (h2.trans h3.le)
  have hB₀ : (B₀ : ℝ) ≤ (2 : ℝ) ^ l * (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2) :=
    Nat.floor_le (by positivity)
  have hq_rpow_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2) :=
    Real.one_le_rpow (by exact_mod_cast hq) (by positivity)
  have hbase : ((2 * B₀ + 1 : ℕ) : ℝ) ≤
      ((2 : ℝ) ^ (l + 1) + 1) * (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2) := by
    push_cast
    calc 2 * (B₀ : ℝ) + 1
        ≤ 2 * ((2 : ℝ) ^ l * (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2)) +
            (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2) := by linarith
      _ = ((2 : ℝ) ^ (l + 1) + 1) * (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2) := by
            rw [pow_succ']
            ring
  have hpow : (((2 * B₀ + 1) ^ (l + 1) : ℕ) : ℝ) ≤
      ((2 : ℝ) ^ (l + 1) + 1) ^ (l + 1) * (q : ℝ) ^ (1 / ((l : ℝ) + 1)) := by
    push_cast
    calc ((2 : ℝ) * (B₀ : ℝ) + 1) ^ (l + 1)
        ≤ (((2 : ℝ) ^ (l + 1) + 1) * (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2)) ^ (l + 1) :=
          pow_le_pow_left₀ (by positivity) (by simpa using hbase) (l + 1)
      _ = ((2 : ℝ) ^ (l + 1) + 1) ^ (l + 1) *
            ((q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2)) ^ (l + 1) := mul_pow _ _ _
      _ = ((2 : ℝ) ^ (l + 1) + 1) ^ (l + 1) * (q : ℝ) ^ (1 / ((l : ℝ) + 1)) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
          congr 1
          have hl1 : ((l : ℝ) + 1) ≠ 0 := by positivity
          push_cast
          field_simp
  exact (Nat.cast_le.mpr hcard_le).trans hpow

/-- **Counting exceptional residues (`lm:number-exceptional`):** for every `l : ℕ`, there exists
`C > 0` such that for every prime `q`, the number of `l`-exceptional residues in `ZMod q` is at
most `C * q ^ (1 / (l + 1))`. -/
theorem exists_card_exceptionalResidues_le (l : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, [Fact (Nat.Prime q)] →
      ∀ [DecidablePred (IsExceptionalResidue l q)],
        ((Finset.univ.filter fun a : ZMod q ↦ IsExceptionalResidue l q a).card : ℝ) ≤
          C * (q : ℝ) ^ (1 / ((l : ℝ) + 1)) := by
  cases l with
  | zero =>
    refine ⟨1, zero_lt_one, fun q hq _ ↦ ?_⟩
    have hcard : (Finset.univ.filter fun a : ZMod q ↦ IsExceptionalResidue 0 q a).card ≤ q := by
      calc (Finset.univ.filter fun a : ZMod q ↦ IsExceptionalResidue 0 q a).card
          ≤ (Finset.univ : Finset (ZMod q)).card := Finset.card_filter_le _ _
        _ = q := by rw [Finset.card_univ, ZMod.card]
    simp only [Nat.cast_zero, zero_add, div_one, Real.rpow_one, one_mul]
    exact_mod_cast hcard
  | succ m =>
    set l : ℕ := m + 1
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_card_exceptionalPolys_le l
    set Q : ℕ := 2 ^ (2 * l) + 1
    refine ⟨max ((l : ℝ) * C₀) (Q : ℝ), lt_of_lt_of_le (by positivity) (le_max_right _ _),
      fun q hq _ ↦ ?_⟩
    have hq_prime : Nat.Prime q := hq.out
    have hq1 : 1 ≤ q := hq_prime.one_le
    by_cases hqQ : Q ≤ q
    · have h2l_lt : (2 : ℝ) ^ l * (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2) < (q : ℝ) := by
        have hq_gt : (2 : ℝ) ^ (2 * l) < (q : ℝ) := by
          have hnat : 2 ^ (2 * l) < q := by omega
          exact_mod_cast hnat
        have hpow_le : (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq1) ?_
          have hge2 : (2 : ℝ) ≤ ((l : ℝ) + 1) ^ 2 := by
            have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast (Nat.succ_pos m)
            nlinarith
          exact one_div_le_one_div_of_le (by norm_num) hge2
        have h2l_sqrt : (2 : ℝ) ^ l < (q : ℝ) ^ (1 / 2 : ℝ) := by
          have hsq : ((2 : ℝ) ^ l) ^ 2 < ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
            have hrhs : ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (q : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
              norm_num
            rw [hrhs, ← pow_mul, mul_comm l 2]
            exact hq_gt
          exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
        calc (2 : ℝ) ^ l * (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2)
            ≤ (2 : ℝ) ^ l * (q : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ < (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) :=
              mul_lt_mul_of_pos_right h2l_sqrt
                (Real.rpow_pos_of_pos (by exact_mod_cast hq_prime.pos) _)
          _ = (q : ℝ) := by
              rw [← Real.rpow_add (by exact_mod_cast hq_prime.pos)]
              norm_num
      have hsub : Finset.univ.filter (fun a : ZMod q ↦ IsExceptionalResidue l q a) ⊆
          (exceptionalPolysFinset l q).biUnion fun P ↦
            Finset.univ.filter fun a : ZMod q ↦
              (P.map (Int.castRingHom (ZMod q))).IsRoot a := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isExceptionalResidue_iff] at ha
        obtain ⟨P, hP, hroot⟩ := ha
        refine Finset.mem_biUnion.mpr ⟨P, mem_exceptionalPolysFinset_iff.mpr hP, ?_⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hroot
      have hcard_nat :
          (Finset.univ.filter fun a : ZMod q ↦ IsExceptionalResidue l q a).card ≤
            (exceptionalPolysFinset l q).card * l := by
        refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
        calc ∑ P ∈ exceptionalPolysFinset l q,
              (Finset.univ.filter fun a : ZMod q ↦
                (P.map (Int.castRingHom (ZMod q))).IsRoot a).card
            ≤ ∑ _ ∈ exceptionalPolysFinset l q, l := by
              refine Finset.sum_le_sum fun P hPmem ↦ ?_
              have hP := mem_exceptionalPolysFinset_iff.mp hPmem
              have hmap_ne : P.map (Int.castRingHom (ZMod q)) ≠ 0 := by
                intro h0
                have hlc0 : ((P.leadingCoeff : ℤ) : ZMod q) = 0 := by
                  have hcoeff := congrArg (fun f : (ZMod q)[X] ↦ f.coeff P.natDegree) h0
                  rw [Polynomial.coeff_map, Int.coe_castRingHom, Polynomial.coeff_zero] at hcoeff
                  exact hcoeff
                have hdvd : (q : ℤ) ∣ P.leadingCoeff :=
                  (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hlc0
                have hdvd_nat : q ∣ P.leadingCoeff.natAbs := Int.natCast_dvd.mp hdvd
                have hpos : 0 < P.leadingCoeff.natAbs :=
                  Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP.ne_zero)
                have hq_le : q ≤ P.leadingCoeff.natAbs := Nat.le_of_dvd hpos hdvd_nat
                have hlt : (P.leadingCoeff.natAbs : ℝ) < (q : ℝ) :=
                  (natAbs_coeff_le_of_isExceptionalPoly hP P.natDegree).trans_lt h2l_lt
                have hlt_nat : P.leadingCoeff.natAbs < q := by exact_mod_cast hlt
                omega
              have hroots_sub :
                  (Finset.univ.filter fun a : ZMod q ↦
                      (P.map (Int.castRingHom (ZMod q))).IsRoot a) ⊆
                    (P.map (Int.castRingHom (ZMod q))).roots.toFinset := by
                intro a ha
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
                exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmap_ne).mpr ha)
              calc (Finset.univ.filter fun a : ZMod q ↦
                      (P.map (Int.castRingHom (ZMod q))).IsRoot a).card
                  ≤ (P.map (Int.castRingHom (ZMod q))).roots.toFinset.card :=
                    Finset.card_le_card hroots_sub
                _ ≤ (P.map (Int.castRingHom (ZMod q))).roots.card :=
                    Multiset.toFinset_card_le _
                _ ≤ (P.map (Int.castRingHom (ZMod q))).natDegree :=
                    Polynomial.card_roots' _
                _ ≤ P.natDegree := Polynomial.natDegree_map_le
                _ ≤ l := hP.natDegree_le
          _ = (exceptionalPolysFinset l q).card * l := by
              rw [Finset.sum_const, smul_eq_mul]
      calc ((Finset.univ.filter fun a : ZMod q ↦ IsExceptionalResidue l q a).card : ℝ)
          ≤ ((exceptionalPolysFinset l q).card : ℝ) * (l : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ (C₀ * (q : ℝ) ^ (1 / ((l : ℝ) + 1))) * (l : ℝ) :=
            mul_le_mul_of_nonneg_right (hC₀ q hq1) (Nat.cast_nonneg l)
        _ = ((l : ℝ) * C₀) * (q : ℝ) ^ (1 / ((l : ℝ) + 1)) := by ring
        _ ≤ max ((l : ℝ) * C₀) (Q : ℝ) * (q : ℝ) ^ (1 / ((l : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · have hcard : (Finset.univ.filter fun a : ZMod q ↦ IsExceptionalResidue l q a).card ≤ q := by
        calc (Finset.univ.filter fun a : ZMod q ↦ IsExceptionalResidue l q a).card
            ≤ (Finset.univ : Finset (ZMod q)).card := Finset.card_filter_le _ _
          _ = q := by rw [Finset.card_univ, ZMod.card]
      have hq_le_Q : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (Nat.le_of_not_ge hqQ)
      have h1_le : (1 : ℝ) ≤ (q : ℝ) ^ (1 / ((l : ℝ) + 1)) :=
        Real.one_le_rpow (by exact_mod_cast hq1) (by positivity)
      calc ((Finset.univ.filter fun a : ZMod q ↦ IsExceptionalResidue l q a).card : ℝ)
          ≤ (q : ℝ) := by exact_mod_cast hcard
        _ ≤ (Q : ℝ) := hq_le_Q
        _ = (Q : ℝ) * 1 := (mul_one _).symm
        _ ≤ (Q : ℝ) * (q : ℝ) ^ (1 / ((l : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left h1_le (Nat.cast_nonneg Q)
        _ ≤ max ((l : ℝ) * C₀) (Q : ℝ) * (q : ℝ) ^ (1 / ((l : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- For every `l ≥ 1`, all sufficiently large primes `q` admit a residue `a : ZMod q` that is not
`l`-exceptional. -/
theorem exists_nonExceptionalResidue_of_prime_large {l : ℕ} (hl : 1 ≤ l) :
    ∃ Q : ℕ, ∀ q : ℕ, [Fact (Nat.Prime q)] → Q ≤ q →
      ∃ a : ZMod q, ¬ IsExceptionalResidue l q a := by
  obtain ⟨C, hC_pos, hC⟩ := exists_card_exceptionalResidues_le l
  refine ⟨⌊C ^ 2⌋₊ + 1, fun q hq hqQ ↦ ?_⟩
  classical
  have hq_prime : Nat.Prime q := hq.out
  have hCsq_lt : C ^ 2 < (q : ℝ) :=
    (Nat.lt_floor_add_one (C ^ 2)).trans_le (by exact_mod_cast hqQ)
  have hC_lt : C < (q : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : C ^ 2 < ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      have hrhs : ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (q : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
        norm_num
      rw [hrhs]
      exact hCsq_lt
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hrpow_le : (q : ℝ) ^ (1 / ((l : ℝ) + 1)) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq_prime.one_le) ?_
    have hge2 : (2 : ℝ) ≤ (l : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
      linarith
    exact one_div_le_one_div_of_le (by norm_num) hge2
  have hlt : ((Finset.univ.filter fun a : ZMod q ↦ IsExceptionalResidue l q a).card : ℝ) <
      (q : ℝ) := by
    calc ((Finset.univ.filter fun a : ZMod q ↦ IsExceptionalResidue l q a).card : ℝ)
        ≤ C * (q : ℝ) ^ (1 / ((l : ℝ) + 1)) := hC q
      _ ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hrpow_le hC_pos.le
      _ < (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) :=
          mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos (by exact_mod_cast hq_prime.pos) _)
      _ = (q : ℝ) := by
          rw [← Real.rpow_add (by exact_mod_cast hq_prime.pos)]
          norm_num
  have hcard_lt : (Finset.univ.filter fun a : ZMod q ↦ IsExceptionalResidue l q a).card <
      (Finset.univ : Finset (ZMod q)).card := by
    rw [Finset.card_univ, ZMod.card]
    exact_mod_cast hlt
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  exact ⟨a, by simpa using ha⟩

end CountingExceptional

section LargeElement

private lemma exists_doubleRoot_comp_X_pow {q : ℕ} [Fact (Nat.Prime q)]
    (l s : ℕ) (a : ZMod q) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧ Q.natDegree ≤ l ∧
      (∀ j : ℕ, ((Q.coeff j).natAbs : ℝ) ≤ (q : ℝ) ^ (2 / ((l : ℝ) + 1))) ∧
      ((Q.comp (Polynomial.X ^ s)).map (Int.castRingHom (ZMod q))).IsRoot a ∧
      (Polynomial.derivative
        ((Q.comp (Polynomial.X ^ s)).map (Int.castRingHom (ZMod q)))).IsRoot a := by
  have hq_prime : Nat.Prime q := Fact.out
  let M : ℕ := ⌊(q : ℝ) ^ (2 / ((l : ℝ) + 1))⌋₊
  let poly : (Fin (l + 1) → Fin (M + 1)) → ℤ[X] :=
    fun c ↦ ∑ j : Fin (l + 1), Polynomial.C (c j : ℤ) * Polynomial.X ^ (j : ℕ)
  let evalPair : (Fin (l + 1) → Fin (M + 1)) → ZMod q × ZMod q :=
    fun c ↦
      let R : (ZMod q)[X] := ((poly c).comp (Polynomial.X ^ s)).map (Int.castRingHom (ZMod q))
      (Polynomial.eval a R, Polynomial.eval a (Polynomial.derivative R))
  have hcard_lt : Fintype.card (ZMod q × ZMod q) < Fintype.card (Fin (l + 1) → Fin (M + 1)) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have hlt_real : ((q * q : ℕ) : ℝ) < (((M + 1) ^ (l + 1) : ℕ) : ℝ) := by
      have hM : (q : ℝ) ^ (2 / ((l : ℝ) + 1)) < (M : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hpow_lt : ((q : ℝ) ^ (2 / ((l : ℝ) + 1))) ^ (l + 1) < ((M : ℝ) + 1) ^ (l + 1) :=
        pow_lt_pow_left₀ hM (by positivity) (Nat.succ_ne_zero l)
      have hq_sq : ((q : ℝ) ^ (2 / ((l : ℝ) + 1))) ^ (l + 1) = (q : ℝ) * (q : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
        have hl1 : ((l : ℝ) + 1) ≠ 0 := by positivity
        have hexp : 2 / ((l : ℝ) + 1) * ((l + 1 : ℕ) : ℝ) = (2 : ℝ) := by
          push_cast
          field_simp
        rw [hexp, Real.rpow_two, sq]
      simpa [hq_sq] using hpow_lt
    exact_mod_cast hlt_real
  obtain ⟨c₁, c₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt evalPair hcard_lt
  let Q : ℤ[X] := poly c₁ - poly c₂
  have hQ_coeff : ∀ j : ℕ,
      Q.coeff j = if hj : j < l + 1 then (c₁ ⟨j, hj⟩ : ℤ) - (c₂ ⟨j, hj⟩ : ℤ) else 0 := by
    intro j
    have hpoly_coeff : ∀ c : Fin (l + 1) → Fin (M + 1),
        (poly c).coeff j = if hj : j < l + 1 then (c ⟨j, hj⟩ : ℤ) else 0 := by
      intro c
      simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      split_ifs with hj
      · rw [Finset.sum_eq_single ⟨j, hj⟩]
        · simp
        · intro i _ hi
          have hne' : j ≠ (i : ℕ) := fun h ↦ hi (Fin.ext h.symm)
          simp [hne']
        · intro h
          exact absurd (Finset.mem_univ _) h
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne' : j ≠ (i : ℕ) := by omega
        simp [hne']
    rw [Polynomial.coeff_sub, hpoly_coeff c₁, hpoly_coeff c₂]
    split_ifs <;> simp
  have hQ_ne : Q ≠ 0 := by
    intro h0
    apply hne
    funext i
    have hci := congrArg (fun f : ℤ[X] ↦ f.coeff i) h0
    simp only [hQ_coeff i, i.isLt, ↓reduceDIte, Polynomial.coeff_zero, sub_eq_zero] at hci
    exact Fin.ext (by exact_mod_cast hci)
  have hQ_deg : Q.natDegree ≤ l := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    have hnot : ¬ n < l + 1 := by omega
    simp only [hQ_coeff n, hnot, ↓reduceDIte]
  have hQ_bound : ∀ j : ℕ, ((Q.coeff j).natAbs : ℝ) ≤ (q : ℝ) ^ (2 / ((l : ℝ) + 1)) := by
    intro j
    rw [hQ_coeff j]
    split_ifs with hj
    · have h1 : (c₁ ⟨j, hj⟩ : ℕ) ≤ M := Nat.lt_succ_iff.mp (c₁ ⟨j, hj⟩).isLt
      have h2 : (c₂ ⟨j, hj⟩ : ℕ) ≤ M := Nat.lt_succ_iff.mp (c₂ ⟨j, hj⟩).isLt
      have hnatAbs : ((c₁ ⟨j, hj⟩ : ℤ) - (c₂ ⟨j, hj⟩ : ℤ)).natAbs ≤ M := by omega
      exact (Nat.cast_le.mpr hnatAbs).trans (Nat.floor_le (by positivity))
    · simp only [Int.natAbs_zero, Nat.cast_zero]
      positivity
  have hcomp_sub :
      (Q.comp (Polynomial.X ^ s)).map (Int.castRingHom (ZMod q)) =
        ((poly c₁).comp (Polynomial.X ^ s)).map (Int.castRingHom (ZMod q)) -
          ((poly c₂).comp (Polynomial.X ^ s)).map (Int.castRingHom (ZMod q)) := by
    rw [show Q = poly c₁ - poly c₂ from rfl, Polynomial.sub_comp, Polynomial.map_sub]
  have hroot : ((Q.comp (Polynomial.X ^ s)).map (Int.castRingHom (ZMod q))).IsRoot a := by
    rw [Polynomial.IsRoot.def, hcomp_sub, Polynomial.eval_sub]
    have h1 := congrArg Prod.fst heq
    dsimp [evalPair] at h1
    rw [h1, sub_self]
  have hdroot :
      (Polynomial.derivative
        ((Q.comp (Polynomial.X ^ s)).map (Int.castRingHom (ZMod q)))).IsRoot a := by
    rw [Polynomial.IsRoot.def, hcomp_sub, map_sub, Polynomial.eval_sub]
    have h2 := congrArg Prod.snd heq
    dsimp [evalPair] at h2
    rw [h2, sub_self]
  exact ⟨Q, hQ_ne, hQ_deg, hQ_bound, hroot, hdroot⟩

private lemma map_eq_sum_range_C_mul_X_pow (P : ℤ[X]) (q : ℕ) :
    P.map (Int.castRingHom (ZMod q)) =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        Polynomial.C ((P.coeff k : ℤ) : ZMod q) * Polynomial.X ^ k := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Int.coe_castRingHom]

private lemma natDegree_comp_X_pow_int {s : ℕ} (hs : 0 < s) (Q : ℤ[X]) :
    (Q.comp (Polynomial.X ^ s)).natDegree = Q.natDegree * s := by
  by_cases hQ : Q = 0
  · simp [hQ]
  · rw [← Polynomial.expand_eq_comp_X_pow]
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · rw [Polynomial.expand_eq_comp_X_pow]
      exact Polynomial.natDegree_comp_le.trans
        (Nat.mul_le_mul_left _ (Polynomial.natDegree_X_pow_le s))
    · rw [Polynomial.coeff_expand_mul hs]
      exact Polynomial.leadingCoeff_ne_zero.mpr hQ

private lemma sum_comp_X_pow_range {M : Type*} [AddCommMonoid M] {s : ℕ} (hs : 0 < s) (Q : ℤ[X])
    (g : ℕ → ℤ → M) (hg0 : ∀ k, g k 0 = 0) :
    ∑ k ∈ Finset.range ((Q.comp (Polynomial.X ^ s)).natDegree + 1),
        g k ((Q.comp (Polynomial.X ^ s)).coeff k) =
      ∑ j ∈ Finset.range (Q.natDegree + 1), g (j * s) (Q.coeff j) := by
  rw [natDegree_comp_X_pow_int hs, ← Polynomial.expand_eq_comp_X_pow]
  have hsub : Finset.image (fun j : ℕ ↦ j * s) (Finset.range (Q.natDegree + 1)) ⊆
      Finset.range (Q.natDegree * s + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj ⊢
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right s (Nat.lt_succ_iff.mp hj))
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coeff_expand_mul hs]
    · intro x _ y _ hxy
      exact Nat.eq_of_mul_eq_mul_right hs hxy
  · intro k hk hnot
    rw [Polynomial.coeff_expand hs]
    split_ifs with hdvd
    · exfalso
      apply hnot
      refine Finset.mem_image.mpr ⟨k / s, Finset.mem_range.mpr ?_, Nat.div_mul_cancel hdvd⟩
      rw [Finset.mem_range] at hk
      rcases hdvd with ⟨t, rfl⟩
      have ht : t ≤ Q.natDegree := by
        by_contra hlt
        have h1 : Q.natDegree + 1 ≤ t := Nat.lt_of_not_ge hlt
        have h2 : (Q.natDegree + 1) * s ≤ s * t := by
          rw [mul_comm s t]
          exact Nat.mul_le_mul_right s h1
        have h3 : Q.natDegree * s + s ≤ s * t := by
          rwa [Nat.add_mul, one_mul] at h2
        omega
      rw [Nat.mul_div_cancel_left t hs]
      omega
    · exact hg0 k

private lemma annihilatesSeq_comp_X_pow_of_doubleRoot {q : ℕ} [Fact (Nat.Prime q)]
    {l s N : ℕ} (hs : 0 < s) {a ξ₁ ξ₂ : ZMod q} {Q : ℤ[X]}
    (hQ_ne : Q ≠ 0) (hQ_deg : Q.natDegree ≤ l)
    (hP_deg : Q.natDegree * s ≤ N)
    (hQ_bound : ∀ j : ℕ, ((Q.coeff j).natAbs : ℝ) ≤ (q : ℝ) ^ (2 / ((l : ℝ) + 1)))
    (hroot : ((Q.comp (Polynomial.X ^ s)).map (Int.castRingHom (ZMod q))).IsRoot a)
    (hdroot :
      (Polynomial.derivative
        ((Q.comp (Polynomial.X ^ s)).map (Int.castRingHom (ZMod q)))).IsRoot a)
    (hsmall : ∀ m : ℕ, m ≤ N →
      (((derivPairTerm a ξ₁ ξ₂ m).valMinAbs).natAbs : ℝ) <
        (q : ℝ) ^ (1 - 2 / ((l : ℝ) + 1)) / ((l : ℝ) + 1)) :
    (Q.comp (Polynomial.X ^ s)).annihilatesSeq
      (fun m ↦ (derivPairTerm a ξ₁ ξ₂ m).valMinAbs) N := by
  have hq_prime : Nat.Prime q := Fact.out
  set P : ℤ[X] := Q.comp (Polynomial.X ^ s)
  set b : ℕ → ℤ := fun m ↦ (derivPairTerm a ξ₁ ξ₂ m).valMinAbs
  have hP_deg_eq : P.natDegree = Q.natDegree * s := natDegree_comp_X_pow_int hs Q
  have hP_ne : P ≠ 0 := by
    rw [show P = Q.comp (Polynomial.X ^ s) from rfl, ← Polynomial.expand_eq_comp_X_pow]
    intro h0
    exact hQ_ne (Polynomial.expand_injective hs (by simpa using h0))
  refine ⟨hP_ne, hP_deg_eq ▸ hP_deg, fun j₀ hj₀ ↦ ?_⟩
  set S : ℤ := ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * b (k + j₀)
  have hS_mod : (S : ZMod q) = 0 := by
    have hPmap_eq := map_eq_sum_range_C_mul_X_pow P q
    have hrec := derivPairRecurrence_eq_zero_of_doubleRoot
      (hPmap_eq ▸ hroot) (hPmap_eq ▸ hdroot) j₀ ξ₁ ξ₂
    rw [derivPairRecurrence_def] at hrec
    calc (S : ZMod q)
        = ∑ k ∈ Finset.range (P.natDegree + 1),
            ((P.coeff k : ℤ) : ZMod q) * ((b (k + j₀) : ℤ) : ZMod q) := by
          simp [S]
      _ = ∑ k ∈ Finset.range (P.natDegree + 1),
            ((P.coeff k : ℤ) : ZMod q) * derivPairTerm a ξ₁ ξ₂ (k + j₀) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [ZMod.coe_valMinAbs]
      _ = 0 := hrec
  have hdvd : (q : ℤ) ∣ S := (ZMod.intCast_zmod_eq_zero_iff_dvd S q).mp hS_mod
  have hS_eq : S = ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * b (j * s + j₀) :=
    sum_comp_X_pow_range hs Q (fun k c ↦ c * b (k + j₀)) (fun _ ↦ zero_mul _)
  have hS_lt : (S.natAbs : ℝ) < (q : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
    have hq_rpow_pos : (0 : ℝ) < (q : ℝ) ^ (2 / ((l : ℝ) + 1)) := Real.rpow_pos_of_pos hq_pos _
    have habs_le : (S.natAbs : ℝ) ≤
        ∑ j ∈ Finset.range (Q.natDegree + 1),
          ((Q.coeff j).natAbs : ℝ) * ((b (j * s + j₀)).natAbs : ℝ) := by
      rw [hS_eq]
      calc ((∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * b (j * s + j₀)).natAbs : ℝ)
          = |((∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * b (j * s + j₀) : ℤ) : ℝ)| := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        _ = |∑ j ∈ Finset.range (Q.natDegree + 1),
              ((Q.coeff j : ℤ) : ℝ) * ((b (j * s + j₀) : ℤ) : ℝ)| := by
            push_cast
            rfl
        _ ≤ ∑ j ∈ Finset.range (Q.natDegree + 1),
              |((Q.coeff j : ℤ) : ℝ) * ((b (j * s + j₀) : ℤ) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range (Q.natDegree + 1),
              ((Q.coeff j).natAbs : ℝ) * ((b (j * s + j₀)).natAbs : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
            norm_cast
    have hsum_lt :
        ∑ j ∈ Finset.range (Q.natDegree + 1),
            ((Q.coeff j).natAbs : ℝ) * ((b (j * s + j₀)).natAbs : ℝ) <
          ∑ _ ∈ Finset.range (Q.natDegree + 1), (q : ℝ) / ((l : ℝ) + 1) := by
      refine Finset.sum_lt_sum_of_nonempty
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun j hj ↦ ?_
      have hj_le : j ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hidx_le : j * s + j₀ ≤ N := by
        have : j * s ≤ P.natDegree := by
          rw [hP_deg_eq]
          exact Nat.mul_le_mul_right s hj_le
        omega
      calc ((Q.coeff j).natAbs : ℝ) * ((b (j * s + j₀)).natAbs : ℝ)
          ≤ (q : ℝ) ^ (2 / ((l : ℝ) + 1)) * ((b (j * s + j₀)).natAbs : ℝ) :=
            mul_le_mul_of_nonneg_right (hQ_bound j) (Nat.cast_nonneg _)
        _ < (q : ℝ) ^ (2 / ((l : ℝ) + 1)) *
              ((q : ℝ) ^ (1 - 2 / ((l : ℝ) + 1)) / ((l : ℝ) + 1)) :=
            mul_lt_mul_of_pos_left (hsmall (j * s + j₀) hidx_le) hq_rpow_pos
        _ = (q : ℝ) / ((l : ℝ) + 1) := by
            rw [← mul_div_assoc, ← Real.rpow_add hq_pos, add_sub_cancel, Real.rpow_one]
    have hconst_le :
        ∑ _ ∈ Finset.range (Q.natDegree + 1), (q : ℝ) / ((l : ℝ) + 1) ≤ (q : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hl_le : ((Q.natDegree + 1 : ℕ) : ℝ) ≤ (l : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ hQ_deg
      calc ((Q.natDegree + 1 : ℕ) : ℝ) * ((q : ℝ) / ((l : ℝ) + 1))
          ≤ ((l : ℝ) + 1) * ((q : ℝ) / ((l : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hl_le (by positivity)
        _ = (q : ℝ) := mul_div_cancel₀ (q : ℝ) (by positivity)
    exact (habs_le.trans_lt hsum_lt).trans_le hconst_le
  have hnat_lt : S.natAbs < q := by exact_mod_cast hS_lt
  have hnat_dvd : q ∣ S.natAbs := Int.natCast_dvd.mp hdvd
  by_contra hne0
  have hpos : 0 < S.natAbs := Int.natAbs_pos.mpr hne0
  have hq_le : q ≤ S.natAbs := Nat.le_of_dvd hpos hnat_dvd
  omega

private lemma derivPairTerm_ap_eq {q : ℕ} (a ξ₁ ξ₂ : ZMod q) {k : ℕ} (hk : 0 < k) (j₀ j : ℕ) :
    derivPairTerm a ξ₁ ξ₂ (j * k + j₀) =
      derivPairTerm (a ^ k) (derivPairTerm a ξ₁ ξ₂ j₀)
        (ξ₂ * (k : ZMod q) * a ^ (k + j₀ - 1)) j := by
  cases j with
  | zero =>
    simp
  | succ m =>
    have hpos : (m + 1) * k + j₀ ≠ 0 := by
      have : 0 < (m + 1) * k := Nat.mul_pos (Nat.succ_pos m) hk
      omega
    rw [derivPairTerm_succ]
    conv_lhs => rw [derivPairTerm_def]
    simp only [hpos, ↓reduceIte]
    cases j₀ with
    | zero =>
      simp only [add_zero, derivPairTerm_zero]
      have hexp1 : a ^ ((m + 1) * k) = (a ^ k) ^ (m + 1) := by
        rw [← pow_mul, mul_comm]
      have hexp2 : a ^ ((m + 1) * k - 1) = a ^ (k - 1) * (a ^ k) ^ m := by
        rw [← pow_mul, ← pow_add]
        congr 1
        have h1 : (m + 1) * k = k + k * m := by ring
        omega
      rw [hexp1, hexp2]
      push_cast
      ring
    | succ t =>
      simp only [derivPairTerm_succ]
      have hexp1 : a ^ ((m + 1) * k + (t + 1)) = a ^ (t + 1) * (a ^ k) ^ (m + 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
      have hexp2 : a ^ ((m + 1) * k + (t + 1) - 1) = a ^ t * (a ^ k) ^ (m + 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        have : (m + 1) * k + (t + 1) - 1 = t + k * (m + 1) := by
          have : (m + 1) * k = k * (m + 1) := mul_comm _ _
          omega
        exact this
      have hexp3 : a ^ (k + (t + 1) - 1) * (a ^ k) ^ m = a ^ t * (a ^ k) ^ (m + 1) := by
        rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
        congr 1
        have : k + (t + 1) - 1 + k * m = t + k * (m + 1) := by
          have : k * (m + 1) = k + k * m := by ring
          omega
        exact this
      rw [hexp1, hexp2]
      have hterm :
          ξ₂ * (k : ZMod q) * a ^ (k + (t + 1) - 1) * ((m + 1 : ℕ) : ZMod q) * (a ^ k) ^ m =
            ξ₂ * (k : ZMod q) * ((m + 1 : ℕ) : ZMod q) * (a ^ t * (a ^ k) ^ (m + 1)) := by
        calc ξ₂ * (k : ZMod q) * a ^ (k + (t + 1) - 1) * ((m + 1 : ℕ) : ZMod q) * (a ^ k) ^ m
            = ξ₂ * (k : ZMod q) * ((m + 1 : ℕ) : ZMod q) *
                (a ^ (k + (t + 1) - 1) * (a ^ k) ^ m) := by ring
          _ = ξ₂ * (k : ZMod q) * ((m + 1 : ℕ) : ZMod q) * (a ^ t * (a ^ k) ^ (m + 1)) := by
                rw [hexp3]
      rw [hterm]
      push_cast
      ring

private lemma rpow_mahler_threshold_bound {l r q : ℕ}
    (hl : 3 ≤ l) (hlr : l ^ 2 < r) (hq_pos_nat : 0 < q) (hq_ge : (l + 1) ^ ((l + 1) ^ 2) ≤ q) :
    ((l : ℝ) + 1) * (q : ℝ) ^ (2 / ((l : ℝ) + 1)) ≤
      ((q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2)) ^ r := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos_nat
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos_nat
  have hl1_le : (l : ℝ) + 1 ≤ (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2) := by
    have hpow_le : ((l : ℝ) + 1) ^ ((l + 1) ^ 2) ≤ (q : ℝ) := by exact_mod_cast hq_ge
    have hrpow_le : (((l : ℝ) + 1) ^ ((l + 1) ^ 2)) ^ (1 / ((l : ℝ) + 1) ^ 2) ≤
        (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2) :=
      Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
    have hl1_eq : (((l : ℝ) + 1) ^ ((l + 1) ^ 2)) ^ (1 / ((l : ℝ) + 1) ^ 2) = (l : ℝ) + 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hne : ((l : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      have hexp : (((l + 1) ^ 2 : ℕ) : ℝ) * (1 / ((l : ℝ) + 1) ^ 2) = 1 := by
        push_cast
        field_simp
      rw [hexp, Real.rpow_one]
    rwa [hl1_eq] at hrpow_le
  have hexp_le : 1 / ((l : ℝ) + 1) ^ 2 + 2 / ((l : ℝ) + 1) ≤ (r : ℝ) / ((l : ℝ) + 1) ^ 2 := by
    have hnum_nat : 1 + 2 * (l + 1) ≤ r := by
      have hsq : 2 * l + 3 ≤ l ^ 2 + 1 := by nlinarith
      omega
    have hnum : (1 : ℝ) + 2 * ((l : ℝ) + 1) ≤ (r : ℝ) := by exact_mod_cast hnum_nat
    have hpos : (0 : ℝ) < ((l : ℝ) + 1) ^ 2 := by positivity
    have hlhs : 1 / ((l : ℝ) + 1) ^ 2 + 2 / ((l : ℝ) + 1) =
        (1 + 2 * ((l : ℝ) + 1)) / ((l : ℝ) + 1) ^ 2 := by
      have hne : ((l : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rw [hlhs]
    exact div_le_div_of_nonneg_right hnum hpos.le
  calc ((l : ℝ) + 1) * (q : ℝ) ^ (2 / ((l : ℝ) + 1))
      ≤ (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2) * (q : ℝ) ^ (2 / ((l : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hl1_le (by positivity)
    _ = (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2 + 2 / ((l : ℝ) + 1)) :=
        (Real.rpow_add hq_pos _ _).symm
    _ ≤ (q : ℝ) ^ ((r : ℝ) / ((l : ℝ) + 1) ^ 2) :=
        Real.rpow_le_rpow_of_exponent_le hq_ge1 hexp_le
    _ = ((q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2)) ^ r := by
        conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
        congr 1
        ring

private lemma isExceptionalResidue_of_small_derivPair_unit {l r q : ℕ} [Fact (Nat.Prime q)]
    (hl : 3 ≤ l) (hr : Nat.Prime r) (hlr : l ^ 2 < r)
    (hq_ge : (l + 1) ^ ((l + 1) ^ 2) ≤ q)
    {a ξ₁ ξ₂ : ZMod q} (hξ : (ξ₁, ξ₂) ≠ (0, 0))
    (hsmall : ∀ j : ℕ, j ≤ l * (r + 1) →
      (((derivPairTerm a ξ₁ ξ₂ j).valMinAbs).natAbs : ℝ) <
        (q : ℝ) ^ (1 - 2 / ((l : ℝ) + 1)) / ((l : ℝ) + 1)) :
    IsExceptionalResidue l q a := by
  have hq_prime : Nat.Prime q := Fact.out
  set N : ℕ := l * (r + 1)
  set b : ℕ → ℤ := fun m ↦ (derivPairTerm a ξ₁ ξ₂ m).valMinAbs
  obtain ⟨Q₁, hQ₁_ne, hQ₁_deg, hQ₁_bound, hQ₁_root, hQ₁_droot⟩ :=
    exists_doubleRoot_comp_X_pow l 1 a
  obtain ⟨Q₂, hQ₂_ne, hQ₂_deg, hQ₂_bound, hQ₂_root, hQ₂_droot⟩ :=
    exists_doubleRoot_comp_X_pow l r a
  set P₁ : ℤ[X] := Q₁.comp (Polynomial.X ^ 1)
  set P₂ : ℤ[X] := Q₂.comp (Polynomial.X ^ r)
  have hP₁_deg_le : P₁.natDegree ≤ l := by
    rw [natDegree_comp_X_pow_int one_pos]
    omega
  have hP₂_deg_le : P₂.natDegree ≤ l * r := by
    rw [natDegree_comp_X_pow_int hr.pos]
    exact Nat.mul_le_mul_right r hQ₂_deg
  have hP₁_ann : P₁.annihilatesSeq b N :=
    annihilatesSeq_comp_X_pow_of_doubleRoot one_pos hQ₁_ne hQ₁_deg
      (by have : l ≤ l * (r + 1) := Nat.le_mul_of_pos_right l (Nat.succ_pos r); omega)
      hQ₁_bound hQ₁_root hQ₁_droot hsmall
  have hP₂_ann : P₂.annihilatesSeq b N :=
    annihilatesSeq_comp_X_pow_of_doubleRoot hr.pos hQ₂_ne hQ₂_deg
      (by
        have h1 : Q₂.natDegree * r ≤ l * r := Nat.mul_le_mul_right r hQ₂_deg
        have h2 : l * r ≤ l * (r + 1) := Nat.mul_le_mul_left l (Nat.le_succ r)
        omega)
      hQ₂_bound hQ₂_root hQ₂_droot hsmall
  have hdeg_sum : P₁.natDegree + P₂.natDegree ≤ N := by
    have : l + l * r = l * (r + 1) := by ring
    omega
  set G : ℤ[X] := gcd P₁ P₂
  have hG_ann : G.annihilatesSeq b N := Polynomial.Int.annihilatesSeq_gcd hP₁_ann hP₂_ann hdeg_sum
  have hG_ne : G ≠ 0 := hG_ann.ne_zero
  set P : ℤ[X] := G.primPart
  have hP_prim : P.IsPrimitive := G.isPrimitive_primPart
  have hG_eq : G = Polynomial.C G.content * P := G.eq_C_content_mul_primPart
  have hGc_ne : G.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hG_ne
  have hP_ne : P ≠ 0 := right_ne_zero_of_mul (hG_eq ▸ hG_ne)
  have hG_deg_eq : G.natDegree = P.natDegree := by
    rw [hG_eq, Polynomial.natDegree_C_mul hGc_ne]
  have hP_deg_le : P.natDegree ≤ l := by
    rw [← hG_deg_eq]
    exact (Polynomial.natDegree_le_of_dvd (gcd_dvd_left P₁ P₂) hP₁_ann.ne_zero).trans hP₁_deg_le
  have hP_ann_zero : ∀ j₀ : ℕ, j₀ ≤ N - P.natDegree →
      ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * b (j + j₀) = 0 := by
    intro j₀ hj₀
    have hmul : G.content * ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * b (j + j₀) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.range (P.natDegree + 1), G.content * (P.coeff j * b (j + j₀))
          = ∑ j ∈ Finset.range (G.natDegree + 1), G.coeff j * b (j + j₀) := by
            rw [hG_deg_eq]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hcoeff : G.coeff j = G.content * P.coeff j := by
              conv_lhs => rw [hG_eq]
              rw [Polynomial.coeff_C_mul]
            rw [hcoeff, mul_assoc]
        _ = 0 := hG_ann.sum_coeff_mul_eq_zero (by omega)
    exact (mul_eq_zero.mp hmul).resolve_left hGc_ne
  have hrec_zero : ∀ j₀ : ℕ, j₀ ≤ N - P.natDegree →
      derivPairRecurrence a ξ₁ ξ₂ (fun j ↦ ((P.coeff j : ℤ) : ZMod q)) P.natDegree j₀ = 0 := by
    intro j₀ hj₀
    rw [derivPairRecurrence_def]
    have hcast := congrArg (Int.cast (R := ZMod q)) (hP_ann_zero j₀ hj₀)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero] at hcast
    convert hcast using 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ZMod.coe_valMinAbs]
  have h1_le : 1 ≤ N - P.natDegree := by
    have : l * r ≥ 3 * 2 := Nat.mul_le_mul hl hr.two_le
    have : N = l * r + l := by simp [N, Nat.mul_add]
    omega
  have hroot_sum := isRoot_of_derivPairRecurrence_zero_one hξ
    (hrec_zero 0 (Nat.zero_le _)) (hrec_zero 1 h1_le)
  have hP_root : (P.map (Int.castRingHom (ZMod q))).IsRoot a := by
    rwa [map_eq_sum_range_C_mul_X_pow P q]
  have hP_dvd_P₂ : P ∣ P₂ :=
    dvd_trans ⟨Polynomial.C G.content, by rw [mul_comm, ← hG_eq]⟩ (gcd_dvd_right P₁ P₂)
  have hP_deg_sq : P.natDegree ^ 2 < r :=
    lt_of_le_of_lt (Nat.pow_le_pow_left hP_deg_le 2) hlr
  have hmahler_pow := Polynomial.mahlerMeasure_pow_le_of_dvd_comp_pow
    hP_ne hP_prim hP₂_ann.ne_zero hr hP_deg_sq hP_dvd_P₂ rfl
  have hP₂_mahler :
      (P₂.map (Int.castRingHom ℂ)).mahlerMeasure ≤
        ((l : ℝ) + 1) * (q : ℝ) ^ (2 / ((l : ℝ) + 1)) := by
    refine (Polynomial.mahlerMeasure_map_intCast_le_sum_natAbs P₂).trans ?_
    have hsupp_eq :
        ∑ i ∈ P₂.support, ((P₂.coeff i).natAbs : ℝ) =
          ∑ i ∈ Finset.range (P₂.natDegree + 1), ((P₂.coeff i).natAbs : ℝ) := by
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))) fun i _ hi ↦ ?_
      simp [Polynomial.notMem_support_iff.mp hi]
    rw [hsupp_eq]
    have hsum_cast :
        (∑ i ∈ Finset.range (P₂.natDegree + 1), ((P₂.coeff i).natAbs : ℝ)) =
          ∑ j ∈ Finset.range (Q₂.natDegree + 1), ((Q₂.coeff j).natAbs : ℝ) :=
      sum_comp_X_pow_range hr.pos Q₂ (fun _ c ↦ (c.natAbs : ℝ)) (fun _ ↦ by simp)
    rw [hsum_cast]
    calc ∑ j ∈ Finset.range (Q₂.natDegree + 1), ((Q₂.coeff j).natAbs : ℝ)
        ≤ ∑ _ ∈ Finset.range (Q₂.natDegree + 1), (q : ℝ) ^ (2 / ((l : ℝ) + 1)) :=
          Finset.sum_le_sum fun j _ ↦ hQ₂_bound j
      _ = ((Q₂.natDegree + 1 : ℕ) : ℝ) * (q : ℝ) ^ (2 / ((l : ℝ) + 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((l : ℝ) + 1) * (q : ℝ) ^ (2 / ((l : ℝ) + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast Nat.succ_le_succ hQ₂_deg
  have hrhs_le := rpow_mahler_threshold_bound hl hlr hq_prime.pos hq_ge
  have hP_mahler : (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ (q : ℝ) ^ (1 / ((l : ℝ) + 1) ^ 2) :=
    le_of_pow_le_pow_left₀ hr.ne_zero (by positivity)
      (hmahler_pow.trans (hP₂_mahler.trans hrhs_le))
  exact ⟨P, ⟨hP_ne, hP_deg_le, hP_mahler⟩, hP_root⟩

/-- **Arithmetic-progression smallness implies exceptionality (`lm:large-element`, repaired with
`¬ q ∣ k`):** for `l ≥ 3`, there exists a threshold `q₀ = q₀(l)` such that for every prime
`r > l ^ 2` and every prime `q ≥ q₀`, if `(ξ₁, ξ₂) ≠ (0, 0)`, `0 < k`, `¬ q ∣ k`, and
`|ξ₁ a^{jk+j₀} + ξ₂ (jk+j₀) a^{jk+j₀-1}| < q^{1 - 2/(l+1)} / (l+1)` for all `0 ≤ j ≤ l(r+1)`,
then `a ^ k` is `l`-exceptional. -/
theorem exists_exceptionalResidue_of_small_derivPair_ap
    (l : ℕ) (hl : 3 ≤ l) :
    ∃ q₀ : ℕ, 2 ≤ q₀ ∧ ∀ r : ℕ, Nat.Prime r → l ^ 2 < r →
      ∀ q : ℕ, [Fact (Nat.Prime q)] → q₀ ≤ q →
        ∀ a ξ₁ ξ₂ : ZMod q, (ξ₁, ξ₂) ≠ (0, 0) →
          ∀ k j₀ : ℕ, 0 < k → ¬ q ∣ k →
            (∀ j : ℕ, j ≤ l * (r + 1) →
              (((derivPairTerm a ξ₁ ξ₂ (j * k + j₀)).valMinAbs).natAbs : ℝ) <
                (q : ℝ) ^ (1 - 2 / ((l : ℝ) + 1)) / ((l : ℝ) + 1)) →
            IsExceptionalResidue l q (a ^ k) := by
  refine ⟨max 2 ((l + 1) ^ ((l + 1) ^ 2)), le_max_left _ _,
    fun r hr hlr q hq hq_ge a ξ₁ ξ₂ hξ k j₀ hk hqk hsmall ↦ ?_⟩
  have hq_prime : Nat.Prime q := hq.out
  by_cases ha : a = 0
  · rw [ha, zero_pow hk.ne']
    exact zero_isExceptionalResidue (by omega) hq_prime.one_le
  · let ξ₁' : ZMod q := derivPairTerm a ξ₁ ξ₂ j₀
    let ξ₂' : ZMod q := ξ₂ * (k : ZMod q) * a ^ (k + j₀ - 1)
    have hξ' : (ξ₁', ξ₂') ≠ (0, 0) := by
      intro h0
      have h1 : ξ₁' = 0 := congrArg Prod.fst h0
      have h2 : ξ₂' = 0 := congrArg Prod.snd h0
      have hk_ne : (k : ZMod q) ≠ 0 := (ZMod.natCast_eq_zero_iff k q).not.mpr hqk
      have ha_pow : a ^ (k + j₀ - 1) ≠ 0 := pow_ne_zero _ ha
      have hξ₂ : ξ₂ = 0 := by
        have h2' : (ξ₂ * (k : ZMod q)) * a ^ (k + j₀ - 1) = 0 := h2
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h2').resolve_right ha_pow)).resolve_right hk_ne
      have hξ₁ : ξ₁ = 0 := by
        have h1' : ξ₁ * a ^ j₀ = 0 := by
          simpa [ξ₁', derivPairTerm_def, hξ₂] using h1
        exact (mul_eq_zero.mp h1').resolve_right (pow_ne_zero _ ha)
      exact hξ (Prod.ext hξ₁ hξ₂)
    have hsmall' : ∀ j : ℕ, j ≤ l * (r + 1) →
        (((derivPairTerm (a ^ k) ξ₁' ξ₂' j).valMinAbs).natAbs : ℝ) <
          (q : ℝ) ^ (1 - 2 / ((l : ℝ) + 1)) / ((l : ℝ) + 1) := by
      intro j hj
      rw [← derivPairTerm_ap_eq a ξ₁ ξ₂ hk j₀ j]
      exact hsmall j hj
    exact isExceptionalResidue_of_small_derivPair_unit hl hr hlr
      ((le_max_right _ _).trans hq_ge) hξ' hsmall'

/-- **Errata disproof for `lm:large-element` without `¬ q ∣ k`:** for every `l ≥ 3` and `r : ℕ`,
there is no prime threshold `q₀` making `lm:large-element` hold without `¬ q ∣ k`. Taking `k = q`,
`j₀ = 0`, `(ξ₁, ξ₂) = (0, 1)`, and a non-exceptional residue `a : ZMod q` makes every term
`derivPairTerm a 0 1 (j * q + 0)` vanish while `a ^ q = a` is not `l`-exceptional. -/
theorem not_largeElement_without_not_dvd (l : ℕ) (hl : 3 ≤ l) (r : ℕ) :
    ¬ ∃ q₀ : ℕ, 2 ≤ q₀ ∧ ∀ q : ℕ, [Fact (Nat.Prime q)] → q₀ ≤ q →
      ∀ a ξ₁ ξ₂ : ZMod q, (ξ₁, ξ₂) ≠ (0, 0) →
        ∀ k j₀ : ℕ, 0 < k →
          (∀ j : ℕ, j ≤ l * (r + 1) →
            (((derivPairTerm a ξ₁ ξ₂ (j * k + j₀)).valMinAbs).natAbs : ℝ) <
              (q : ℝ) ^ (1 - 2 / ((l : ℝ) + 1)) / ((l : ℝ) + 1)) →
          IsExceptionalResidue l q (a ^ k) := by
  rintro ⟨q₀, -, hclaim⟩
  obtain ⟨Q, hQ⟩ := exists_nonExceptionalResidue_of_prime_large (l := l) (by omega)
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (max q₀ Q)
  have hfact : Fact (Nat.Prime q) := ⟨hq_prime⟩
  obtain ⟨a, ha_not⟩ := hQ q ((le_max_right q₀ Q).trans hq_ge)
  have hξ : ((0 : ZMod q), (1 : ZMod q)) ≠ (0, 0) := by
    intro h
    exact one_ne_zero (congrArg Prod.snd h)
  have hsmall : ∀ j : ℕ, j ≤ l * (r + 1) →
      (((derivPairTerm a 0 1 (j * q + 0)).valMinAbs).natAbs : ℝ) <
        (q : ℝ) ^ (1 - 2 / ((l : ℝ) + 1)) / ((l : ℝ) + 1) := by
    intro j _
    have hterm : derivPairTerm a 0 1 (j * q + 0) = 0 := by
      simp [derivPairTerm_def]
    rw [hterm, ZMod.valMinAbs_zero, Int.natAbs_zero, Nat.cast_zero]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_prime.pos
    exact div_pos (Real.rpow_pos_of_pos hq_pos _) (by positivity)
  have hexcep : IsExceptionalResidue l q (a ^ q) :=
    hclaim q ((le_max_left q₀ Q).trans hq_ge) a 0 1 hξ q 0 hq_prime.pos hsmall
  rw [ZMod.pow_card] at hexcep
  exact ha_not hexcep

end LargeElement

end Papers.arxiv_2511_04240
