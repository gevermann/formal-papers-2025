module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Offutt, "Automatic Bounds on
   Constant Term Sequences Modulo Primes", arXiv:2504.19031 (v1),
   https://arxiv.org/abs/2504.19031v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2504_19031.Defs

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Univariate Degree-Bound Conjecture and Explicit Counterexamples

Formalization of the univariate `p^{\deg(P)}` shortest-zero conjecture for constant term sequences
modulo primes, equivalence between its integer divisibility and finite-field formulations, a
kernel-computable three-state Cartier evaluator for symmetric degree-`≤ 2` Laurent polynomials over
`ZMod p`, the explicit counterexample over `𝔽_7` and its integer lift, and the complete
shortest-zero classification of all ten candidate degree-`2` Laurent polynomials, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_19031.UnivariateDegreeBoundConjecture`,
  `Papers.arxiv_2504_19031.ModUnivariateDegreeBoundConjecture`,
  `Papers.arxiv_2504_19031.univariateDegreeBoundConjecture_iff_mod`: integer divisibility and
  `ZMod p` formulations of the univariate `p^{\deg(P)}` shortest-zero conjecture and their logical
  equivalence.
- `Papers.arxiv_2504_19031.degTwoLaurent`, `Papers.arxiv_2504_19031.degTwoEval`,
  `Papers.arxiv_2504_19031.constantTermSeq_degTwoLaurent_eq_eval`,
  `Papers.arxiv_2504_19031.laurentDeg_degTwoLaurent`: symmetric degree-`≤ 2` Laurent polynomials
  `a₂ t² + a₁ t + a₀ + b₁ t⁻¹ + b₂ t⁻²`, fast three-coordinate base-`p` Cartier evaluator over
  `ZMod p`, and exact agreement with `constantTermSeq`.
- `Papers.arxiv_2504_19031.mainCounterexampleInt`,
  `Papers.arxiv_2504_19031.mainCounterexampleMod7`,
  `Papers.arxiv_2504_19031.leastZero_mainCounterexampleMod7`,
  `Papers.arxiv_2504_19031.not_modUnivariateDegreeBoundConjecture`,
  `Papers.arxiv_2504_19031.not_univariateDegreeBoundConjecture`: the explicit counterexample
  `4t² + 6t + 1 + 6t⁻¹ ∈ 𝔽_7[t, t⁻¹]` (modulo-`7` reduction of `32t² + 13t + 1 + 27t⁻¹ + 35t⁻²`),
  its exact least zero `n₀ = 81 > 49 = 7²`, and disproof of both conjecture formulations.
- `Papers.arxiv_2504_19031.additionalPoly1` through
  `Papers.arxiv_2504_19031.additionalPoly10`: the ten additional degree-`2` Laurent polynomials
  together with exact least zeros confirming five genuine bound violations (`P₂, P₃, P₇, P₈, P₁₀`)
  and five polynomials whose first zero lies strictly below `p²` (`P₁, P₄, P₅, P₆, P₉`).

## Source correspondence

- `main.tex`, Section 2.3, Conjecture 2.3 (`\label{conj}`,
  lines 223–225) and Section 4 (line 323): `UnivariateDegreeBoundConjecture`,
  `ModUnivariateDegreeBoundConjecture`, `univariateDegreeBoundConjecture_iff_mod`.
- `main.tex`, Section 4.1 (lines 327–340): `mainCounterexampleInt`,
  `mainCounterexampleMod7`, `map_mainCounterexampleInt`, `laurentDeg_mainCounterexampleInt`,
  `laurentDeg_mainCounterexampleMod7`, `degree_mainCounterexampleMod7`,
  `constantTermSeq_mainCounterexampleMod7_81`,
  `constantTermSeq_mainCounterexampleMod7_ne_zero_of_lt`, `leastZero_mainCounterexampleMod7`,
  `not_modUnivariateDegreeBoundConjecture`, `not_univariateDegreeBoundConjecture`.
- `main.tex`, Section 4.2 (lines 342–359): `additionalPoly1` through
  `additionalPoly10`, `leastZero_additionalPoly1` through `leastZero_additionalPoly10`,
  `violates_bound_additionalPoly2`, `violates_bound_additionalPoly3`,
  `violates_bound_additionalPoly7`, `violates_bound_additionalPoly8`,
  `violates_bound_additionalPoly10`, `satisfies_bound_additionalPoly1`,
  `satisfies_bound_additionalPoly4`, `satisfies_bound_additionalPoly5`,
  `satisfies_bound_additionalPoly6`, `satisfies_bound_additionalPoly9`.

## Formalization Notes

1. In `arXiv:2504.19031v1`, Section 4.1 (line 330), for
   `P(t) = 4t² + 6t + 1 + 6t⁻¹ + 0t⁻² ∈ 𝔽_7[t, t⁻¹]`, the text reports the first zero of
   `A_7(n) = \mathrm{ct}(P(t)^n) \bmod 7` as `n₀ = 225`. Direct evaluation shows `A_7(225) = 4 ≠ 0`
   (`constantTermSeq_mainCounterexampleMod7_225`), while the true least zero is `n₀ = 81`
   (`leastZero_mainCounterexampleMod7`). In base `7`, `81` has little-endian digits `[4, 4, 1]`,
   whose digit reversal `[1, 4, 4]` evaluates to `225` (`digits_7_81_reverse_225`). Since
   `81 > 49 = 7²`, `P(t)` still refutes Conjecture 2.3 (`not_modUnivariateDegreeBoundConjecture`).
2. In `arXiv:2504.19031v1`, Section 4.2 (lines 342–359), ten reduced degree-`2` Laurent polynomials
   `P₁, …, P₁₀` are listed as additional counterexamples to Conjecture 2.3. Five of the ten (`P₂`
   with `n₀ = 43 > 5²`, `P₃` with `n₀ = 23 > 3²`, `P₇` with `n₀ = 39 > 5²`, `P₈` with
   `n₀ = 23 > 3²`, and `P₁₀` with `n₀ = 23 > 3²`) genuinely violate `n₀ < p^{\deg(P)}`, whereas the
   other five (`P₁` with `n₀ = 28 < 11²`, `P₄` with `n₀ = 24 < 5²`, `P₅` with `n₀ = 3 < 7²`, `P₆`
   with `n₀ = 42 < 11²`, and `P₉` with `n₀ = 2 < 5²`) attain a zero strictly below `p^{\deg(P)}`
   (and for `P₅`, `n₀ = 3 < 7¹` also lies below the positive-degree bound).
-/

public section

open scoped LaurentPolynomial
open Finset

namespace Papers.arxiv_2504_19031

/-! ### Univariate Degree-Bound Conjecture and Modular Equivalence -/

/-- Integer divisibility formulation of the univariate `p^{\deg(P)}` constant-term shortest-zero
conjecture: for every integer Laurent polynomial `P : ℤ[T;T⁻¹]` and prime `p`, if `p` divides
`\mathrm{ct}[P^n]` for some `n : ℕ`, then `p` divides `\mathrm{ct}[P^{n₀}]` for some
`n₀ < p^{\deg(P)}`. -/
@[expose] def UnivariateDegreeBoundConjecture : Prop :=
  ∀ (P : ℤ[T;T⁻¹]) {p : ℕ}, p.Prime →
    (∃ n : ℕ, (p : ℤ) ∣ constantTermSeq P 1 n) →
    ∃ n₀ < p ^ laurentDeg P, (p : ℤ) ∣ constantTermSeq P 1 n₀

/-- Definitional characterization of `UnivariateDegreeBoundConjecture`. -/
theorem univariateDegreeBoundConjecture_def :
    UnivariateDegreeBoundConjecture =
      (∀ (P : ℤ[T;T⁻¹]) {p : ℕ}, p.Prime →
        (∃ n : ℕ, (p : ℤ) ∣ constantTermSeq P 1 n) →
        ∃ n₀ < p ^ laurentDeg P, (p : ℤ) ∣ constantTermSeq P 1 n₀) := rfl

/-- Finite-field formulation of the univariate `p^{\deg(P)}` constant-term shortest-zero conjecture:
for every prime `p` and univariate Laurent polynomial `P` over `ZMod p`, if `\mathrm{ct}[P^n] = 0`
for some `n : ℕ`, then `\mathrm{ct}[P^{n₀}] = 0` for some `n₀ < p^{\deg(P)}`. -/
@[expose] def ModUnivariateDegreeBoundConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (P : (ZMod p)[T;T⁻¹]),
    (∃ n : ℕ, constantTermSeq P 1 n = 0) →
    ∃ n₀ < p ^ laurentDeg P, constantTermSeq P 1 n₀ = 0

/-- Definitional characterization of `ModUnivariateDegreeBoundConjecture`. -/
theorem modUnivariateDegreeBoundConjecture_def :
    ModUnivariateDegreeBoundConjecture =
      (∀ (p : ℕ) [Fact p.Prime] (P : (ZMod p)[T;T⁻¹]),
        (∃ n : ℕ, constantTermSeq P 1 n = 0) →
        ∃ n₀ < p ^ laurentDeg P, constantTermSeq P 1 n₀ = 0) := rfl

private noncomputable def zmodLaurentLift {p : ℕ} (P : (ZMod p)[T;T⁻¹]) : ℤ[T;T⁻¹] :=
  ∑ k ∈ P.coeff.support, LaurentPolynomial.C ((P.coeff k).val : ℤ) * LaurentPolynomial.T k

private theorem coeff_zmodLaurentLift {p : ℕ} (P : (ZMod p)[T;T⁻¹]) (m : ℤ) :
    (zmodLaurentLift P).coeff m = ((P.coeff m).val : ℤ) := by
  rw [zmodLaurentLift, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  have hterm : ∀ k : ℤ,
      (LaurentPolynomial.C ((P.coeff k).val : ℤ) * LaurentPolynomial.T k).coeff m =
        if k = m then ((P.coeff k).val : ℤ) else 0 := fun k ↦ by
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp_rw [hterm]
  by_cases hm : m ∈ P.coeff.support
  · simp [hm]
  · simp [hm, Finsupp.notMem_support_iff.mp hm]

private theorem map_zmodLaurentLift {p : ℕ} [NeZero p] (P : (ZMod p)[T;T⁻¹]) :
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p)) (zmodLaurentLift P) = P := by
  ext m
  rw [AddMonoidAlgebra.coeff_mapRingHom, coeff_zmodLaurentLift, Int.coe_castRingHom]
  dsimp only
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem laurentDeg_zmodLaurentLift {p : ℕ} (P : (ZMod p)[T;T⁻¹]) :
    laurentDeg (zmodLaurentLift P) = laurentDeg P := by
  have hsupp : (zmodLaurentLift P).coeff.support = P.coeff.support := by
    ext m
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, coeff_zmodLaurentLift, ne_eq,
      Int.natCast_eq_zero, ZMod.val_eq_zero]
  rw [laurentDeg_def, laurentDeg_def, hsupp]

/-- Equivalence between the integer divisibility formulation `UnivariateDegreeBoundConjecture` and
the modular formulation `ModUnivariateDegreeBoundConjecture`. -/
theorem univariateDegreeBoundConjecture_iff_mod :
    UnivariateDegreeBoundConjecture ↔ ModUnivariateDegreeBoundConjecture := by
  rw [univariateDegreeBoundConjecture_def, modUnivariateDegreeBoundConjecture_def]
  constructor
  · intro h p hp P ⟨n, hn⟩
    have _ : NeZero p := ⟨hp.out.ne_zero⟩
    have hdvd : ∀ m : ℕ,
        (p : ℤ) ∣ constantTermSeq (zmodLaurentLift P) 1 m ↔ constantTermSeq P 1 m = 0 := by
      intro m
      rw [constantTermSeq_one, dvd_coeff_pow_zero_iff_modConstantTermSeq_eq_zero,
        modConstantTermSeq_eq_constantTermSeq_map, map_zmodLaurentLift]
    obtain ⟨n₀, hn₀_lt, hn₀_dvd⟩ := h (zmodLaurentLift P) hp.out ⟨n, (hdvd n).mpr hn⟩
    rw [laurentDeg_zmodLaurentLift] at hn₀_lt
    exact ⟨n₀, hn₀_lt, (hdvd n₀).mp hn₀_dvd⟩
  · intro h P p hp ⟨n, hn⟩
    let Pmod : (ZMod p)[T;T⁻¹] := AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod p)) P
    have hdvd : ∀ m : ℕ, (p : ℤ) ∣ constantTermSeq P 1 m ↔ constantTermSeq Pmod 1 m = 0 := by
      intro m
      rw [constantTermSeq_one, dvd_coeff_pow_zero_iff_modConstantTermSeq_eq_zero,
        modConstantTermSeq_eq_constantTermSeq_map]
    obtain ⟨n₀, hn₀_lt, hn₀_zero⟩ := @h p ⟨hp⟩ Pmod ⟨n, (hdvd n).mp hn⟩
    have hpow : p ^ laurentDeg Pmod ≤ p ^ laurentDeg P :=
      Nat.pow_le_pow_right hp.pos (laurentDeg_mapRingHom_le _ P)
    exact ⟨n₀, lt_of_lt_of_le hn₀_lt hpow, (hdvd n₀).mpr hn₀_zero⟩

/-! ### Degree-`≤ 2` Laurent Polynomials and Fast Cartier Constant-Term Evaluator -/

/-- Univariate Laurent polynomial `a₂ t² + a₁ t + a₀ + b₁ t⁻¹ + b₂ t⁻²` of symmetric degree at most
`2` over a semiring `R`. -/
@[expose] noncomputable def degTwoLaurent {R : Type*} [Semiring R] (a₂ a₁ a₀ b₁ b₂ : R) :
    R[T;T⁻¹] :=
  LaurentPolynomial.C a₂ * LaurentPolynomial.T 2 +
    LaurentPolynomial.C a₁ * LaurentPolynomial.T 1 +
    LaurentPolynomial.C a₀ +
    LaurentPolynomial.C b₁ * LaurentPolynomial.T (-1) +
    LaurentPolynomial.C b₂ * LaurentPolynomial.T (-2)

/-- Definitional characterization of `degTwoLaurent`. -/
theorem degTwoLaurent_def {R : Type*} [Semiring R] (a₂ a₁ a₀ b₁ b₂ : R) :
    degTwoLaurent a₂ a₁ a₀ b₁ b₂ =
      LaurentPolynomial.C a₂ * LaurentPolynomial.T 2 +
        LaurentPolynomial.C a₁ * LaurentPolynomial.T 1 +
        LaurentPolynomial.C a₀ +
        LaurentPolynomial.C b₁ * LaurentPolynomial.T (-1) +
        LaurentPolynomial.C b₂ * LaurentPolynomial.T (-2) := rfl

private theorem coeff_C_mul_T_apply {R : Type*} [Semiring R] (a : R) (k m : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T k).coeff m = if k = m then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

@[simp, grind =] theorem coeff_degTwoLaurent {R : Type*} [Semiring R] (a₂ a₁ a₀ b₁ b₂ : R)
    (m : ℤ) :
    (degTwoLaurent a₂ a₁ a₀ b₁ b₂).coeff m =
      if m = 2 then a₂
      else if m = 1 then a₁
      else if m = 0 then a₀
      else if m = -1 then b₁
      else if m = -2 then b₂
      else 0 := by
  rw [degTwoLaurent_def]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_C_mul_T_apply,
    LaurentPolynomial.C_apply]
  by_cases h2 : m = 2
  · subst h2; simp
  · by_cases h1 : m = 1
    · subst h1; simp
    · by_cases h0 : m = 0
      · subst h0; simp
      · by_cases hm1 : m = -1
        · subst hm1; simp
        · by_cases hm2 : m = -2
          · subst hm2; simp
          · have h2' : (2 : ℤ) ≠ m := fun h ↦ h2 h.symm
            have h1' : (1 : ℤ) ≠ m := fun h ↦ h1 h.symm
            have hm1' : (-1 : ℤ) ≠ m := fun h ↦ hm1 h.symm
            have hm2' : (-2 : ℤ) ≠ m := fun h ↦ hm2 h.symm
            simp [h2, h1, h0, hm1, hm2, h2', h1', hm1', hm2']

@[simp, grind =] theorem mapRingHom_degTwoLaurent {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (a₂ a₁ a₀ b₁ b₂ : R) :
    AddMonoidAlgebra.mapRingHom ℤ φ (degTwoLaurent a₂ a₁ a₀ b₁ b₂) =
      degTwoLaurent (φ a₂) (φ a₁) (φ a₀) (φ b₁) (φ b₂) := by
  ext m
  rw [AddMonoidAlgebra.coeff_mapRingHom, coeff_degTwoLaurent, coeff_degTwoLaurent]
  split_ifs <;> simp

/-- Every `degTwoLaurent` polynomial has symmetric Laurent degree at most `2`. -/
theorem laurentDeg_degTwoLaurent_le {R : Type*} [Semiring R] (a₂ a₁ a₀ b₁ b₂ : R) :
    laurentDeg (degTwoLaurent a₂ a₁ a₀ b₁ b₂) ≤ 2 := by
  rw [laurentDeg_le_iff]
  intro m hm
  rw [Finsupp.mem_support_iff, coeff_degTwoLaurent] at hm
  split_ifs at hm
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact (hm rfl).elim

/-- Whenever either `t²` or `t⁻²` has a nonzero coefficient, `degTwoLaurent a₂ a₁ a₀ b₁ b₂` has
exact symmetric Laurent degree `2`. -/
theorem laurentDeg_degTwoLaurent {R : Type*} [Semiring R] {a₂ a₁ a₀ b₁ b₂ : R}
    (h : a₂ ≠ 0 ∨ b₂ ≠ 0) :
    laurentDeg (degTwoLaurent a₂ a₁ a₀ b₁ b₂) = 2 := by
  rcases h with ha₂ | hb₂
  · exact laurentDeg_eq_of_le_of_coeff_ne_zero (laurentDeg_degTwoLaurent_le ..) (k := 2) rfl
      (by simpa using ha₂)
  · exact laurentDeg_eq_of_le_of_coeff_ne_zero (laurentDeg_degTwoLaurent_le ..) (k := -2) rfl
      (by simpa using hb₂)

/-- When `a₂ ≠ 0`, `degTwoLaurent a₂ a₁ a₀ b₁ b₂` has positive Laurent degree `2` in `WithBot ℤ`. -/
theorem degree_degTwoLaurent_of_ne_zero {R : Type*} [Semiring R] {a₂ : R} (ha₂ : a₂ ≠ 0)
    (a₁ a₀ b₁ b₂ : R) :
    (degTwoLaurent a₂ a₁ a₀ b₁ b₂).degree = (2 : ℤ) := by
  apply le_antisymm
  · refine Finset.max_le fun m hm ↦ WithBot.coe_le_coe.mpr ?_
    rw [Finsupp.mem_support_iff, coeff_degTwoLaurent] at hm
    split_ifs at hm
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact (hm rfl).elim
  · refine Finset.le_max (Finsupp.mem_support_iff.mpr ?_)
    simpa using ha₂

/-- When `a₂ = 0` and `a₁ ≠ 0`, `degTwoLaurent 0 a₁ a₀ b₁ b₂` has positive Laurent degree `1` in
`WithBot ℤ`. -/
theorem degree_degTwoLaurent_of_eq_zero_of_ne_zero {R : Type*} [Semiring R] {a₁ : R} (ha₁ : a₁ ≠ 0)
    (a₀ b₁ b₂ : R) :
    (degTwoLaurent 0 a₁ a₀ b₁ b₂).degree = (1 : ℤ) := by
  apply le_antisymm
  · refine Finset.max_le fun m hm ↦ WithBot.coe_le_coe.mpr ?_
    rw [Finsupp.mem_support_iff, coeff_degTwoLaurent] at hm
    split_ifs at hm
    · exact (hm rfl).elim
    · omega
    · omega
    · omega
    · omega
    · exact (hm rfl).elim
  · refine Finset.le_max (Finsupp.mem_support_iff.mpr ?_)
    simpa using ha₁

private def consNatMod (p x : ℕ) (xs : List ℕ) : List ℕ :=
  Nat.casesOn (x % p) (0 :: xs) fun n ↦ (n + 1) :: xs

@[simp] private theorem consNatMod_eq (p x : ℕ) (xs : List ℕ) :
    consNatMod p x xs = (x % p) :: xs := by
  rw [consNatMod]
  cases x % p <;> rfl

private def forceNat {α : Type*} (r : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn r (f 0) fun n ↦ f (n + 1)

@[simp] private theorem forceNat_eq {α : Type*} (r : ℕ) (f : ℕ → α) :
    forceNat r f = f r := by
  rw [forceNat]
  cases r <;> rfl

private def scaleListMod (p a : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: cs => consNatMod p (a * c) (scaleListMod p a cs)

private def addListMod (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => consNatMod p (x + y) (addListMod p xs ys)

private def stepListMod (p a₂ a₁ a₀ b₁ b₂ : ℕ) (cs : List ℕ) : List ℕ :=
  addListMod p (scaleListMod p b₂ cs)
    (0 :: addListMod p (scaleListMod p b₁ cs)
      (0 :: addListMod p (scaleListMod p a₀ cs)
        (0 :: addListMod p (scaleListMod p a₁ cs)
          (0 :: scaleListMod p a₂ cs))))

private def iterListMod (p a₂ a₁ a₀ b₁ b₂ : ℕ) : ℕ → ℕ × ℕ × ℕ → List ℕ
  | 0, s => [s.1, s.2.1, s.2.2]
  | k + 1, s => stepListMod p a₂ a₁ a₀ b₁ b₂ (iterListMod p a₂ a₁ a₀ b₁ b₂ k s)

private def listCoeffAtNat : ℤ → List ℕ → ℤ → ℕ
  | _, [], _ => 0
  | e, c :: cs, m => if e = m then c else listCoeffAtNat (e + 1) cs m

private def cartierStepNat (p a₂ a₁ a₀ b₁ b₂ k : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let cs := iterListMod p a₂ a₁ a₀ b₁ b₂ k s
  let e₀ : ℤ := -(2 * (k : ℤ) + 1)
  (listCoeffAtNat e₀ cs (-(p : ℤ)) % p,
    listCoeffAtNat e₀ cs 0 % p,
    listCoeffAtNat e₀ cs (p : ℤ) % p)

private def evalDigitsNat (p a₂ a₁ a₀ b₁ b₂ : ℕ) : List ℕ → ℕ × ℕ × ℕ → ℕ
  | [], s => s.2.1
  | k :: ds, s =>
    let s' := cartierStepNat p a₂ a₁ a₀ b₁ b₂ k s
    forceNat s'.1 fun v₁ ↦ forceNat s'.2.1 fun v₀ ↦ forceNat s'.2.2 fun v₂ ↦
      evalDigitsNat p a₂ a₁ a₀ b₁ b₂ ds (v₁, v₀, v₂)

/-- Fast kernel-computable evaluator for `\mathrm{ct}[(a₂ t² + a₁ t + a₀ + b₁ t⁻¹ + b₂ t⁻²)^n]` over
`ZMod p` via three-coordinate base-`p` Cartier state transitions. -/
def degTwoEval (p : ℕ) (a₂ a₁ a₀ b₁ b₂ : ZMod p) (n : ℕ) : ZMod p :=
  (evalDigitsNat p a₂.val a₁.val a₀.val b₁.val b₂.val (Nat.digits p n) (0, 1, 0) : ZMod p)

private noncomputable def degTwoStatePoly {R : Type*} [Semiring R] (s : R × R × R) : R[T;T⁻¹] :=
  LaurentPolynomial.C s.1 * LaurentPolynomial.T (-1) +
    LaurentPolynomial.C s.2.1 +
    LaurentPolynomial.C s.2.2 * LaurentPolynomial.T 1

private theorem coeff_degTwoStatePoly {R : Type*} [Semiring R] (s : R × R × R) (m : ℤ) :
    (degTwoStatePoly s).coeff m =
      if m = -1 then s.1 else if m = 0 then s.2.1 else if m = 1 then s.2.2 else 0 := by
  rw [degTwoStatePoly]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_C_mul_T_apply,
    LaurentPolynomial.C_apply]
  by_cases hm1 : m = -1
  · subst hm1; simp
  · by_cases h0 : m = 0
    · subst h0; simp
    · by_cases h1 : m = 1
      · subst h1; simp
      · have hm1' : (-1 : ℤ) ≠ m := fun h ↦ hm1 h.symm
        have h1' : (1 : ℤ) ≠ m := fun h ↦ h1 h.symm
        simp [hm1, h0, h1, hm1', h1']

private theorem degTwoStatePoly_init {R : Type*} [Semiring R] :
    degTwoStatePoly ((0 : R), (1 : R), (0 : R)) = 1 := by
  simp [degTwoStatePoly]

private theorem laurentDeg_degTwoStatePoly_le {R : Type*} [Semiring R] (s : R × R × R) :
    laurentDeg (degTwoStatePoly s) ≤ 1 := by
  rw [laurentDeg_le_iff]
  intro m hm
  rw [Finsupp.mem_support_iff, coeff_degTwoStatePoly] at hm
  split_ifs at hm
  · omega
  · omega
  · omega
  · exact (hm rfl).elim

private noncomputable def natListToLaurent (p : ℕ) : ℤ → List ℕ → (ZMod p)[T;T⁻¹]
  | _, [] => 0
  | e, c :: cs =>
    LaurentPolynomial.C (c : ZMod p) * LaurentPolynomial.T e + natListToLaurent p (e + 1) cs

private theorem natListToLaurent_consNatMod (p : ℕ) (e : ℤ) (x : ℕ) (xs : List ℕ) :
    natListToLaurent p e (consNatMod p x xs) =
      LaurentPolynomial.C (x : ZMod p) * LaurentPolynomial.T e + natListToLaurent p (e + 1) xs := by
  rw [consNatMod_eq, natListToLaurent, ZMod.natCast_mod]

private theorem natListToLaurent_scaleListMod (p a : ℕ) :
    ∀ (e : ℤ) (cs : List ℕ),
      natListToLaurent p e (scaleListMod p a cs) =
        LaurentPolynomial.C (a : ZMod p) * natListToLaurent p e cs
  | _, [] => by simp [scaleListMod, natListToLaurent]
  | e, c :: cs => by
    rw [scaleListMod, natListToLaurent_consNatMod, natListToLaurent_scaleListMod p a (e + 1) cs,
      natListToLaurent, mul_add, ← mul_assoc, ← map_mul, Nat.cast_mul]

private theorem natListToLaurent_addListMod (p : ℕ) :
    ∀ (xs ys : List ℕ) (e : ℤ),
      natListToLaurent p e (addListMod p xs ys) =
        natListToLaurent p e xs + natListToLaurent p e ys
  | [], ys, e => by simp [addListMod, natListToLaurent]
  | xs, [], e => by
    cases xs <;> simp [addListMod, natListToLaurent]
  | x :: xs, y :: ys, e => by
    rw [addListMod, natListToLaurent_consNatMod, natListToLaurent_addListMod p xs ys (e + 1),
      natListToLaurent, natListToLaurent, Nat.cast_add, map_add, add_mul]
    abel

private theorem natListToLaurent_zero_cons (p : ℕ) (e : ℤ) (cs : List ℕ) :
    natListToLaurent p (e - 1) (0 :: cs) = natListToLaurent p e cs := by
  simp [natListToLaurent]

private theorem T_mul_natListToLaurent (p : ℕ) (k : ℤ) :
    ∀ (e : ℤ) (cs : List ℕ),
      LaurentPolynomial.T k * natListToLaurent p e cs = natListToLaurent p (e + k) cs
  | _, [] => by simp [natListToLaurent]
  | e, c :: cs => by
    rw [natListToLaurent, natListToLaurent, mul_add, T_mul_natListToLaurent p k (e + 1) cs]
    have hterm :
        LaurentPolynomial.T k * (LaurentPolynomial.C (c : ZMod p) * LaurentPolynomial.T e) =
          LaurentPolynomial.C (c : ZMod p) * LaurentPolynomial.T (e + k) := by
      rw [← mul_assoc, LaurentPolynomial.T_mul, LaurentPolynomial.mul_T_assoc, add_comm k e]
    rw [hterm, show e + k + 1 = e + 1 + k by omega]

private theorem C_mul_T_mul_natListToLaurent (p a : ℕ) (k e : ℤ) (cs : List ℕ) :
    LaurentPolynomial.C (a : ZMod p) * LaurentPolynomial.T k * natListToLaurent p e cs =
      LaurentPolynomial.C (a : ZMod p) * natListToLaurent p (e + k) cs := by
  rw [mul_assoc, T_mul_natListToLaurent]

private theorem natListToLaurent_stepListMod (p a₂ a₁ a₀ b₁ b₂ : ℕ) (e : ℤ) (cs : List ℕ) :
    natListToLaurent p (e - 2) (stepListMod p a₂ a₁ a₀ b₁ b₂ cs) =
      degTwoLaurent (a₂ : ZMod p) (a₁ : ZMod p) (a₀ : ZMod p) (b₁ : ZMod p) (b₂ : ZMod p) *
        natListToLaurent p e cs := by
  rw [stepListMod, natListToLaurent_addListMod, natListToLaurent_scaleListMod]
  have h1 : e - 2 = (e - 1) - 1 := by omega
  rw [h1, natListToLaurent_zero_cons, natListToLaurent_addListMod, natListToLaurent_scaleListMod]
  rw [natListToLaurent_zero_cons, natListToLaurent_addListMod, natListToLaurent_scaleListMod]
  have h3 : e = (e + 1) - 1 := by omega
  conv_lhs =>
    arg 2; arg 2; arg 2
    rw [h3, natListToLaurent_zero_cons, natListToLaurent_addListMod, natListToLaurent_scaleListMod]
  have h4 : e + 1 = (e + 2) - 1 := by omega
  conv_lhs =>
    arg 2; arg 2; arg 2; arg 2
    rw [h4, natListToLaurent_zero_cons, natListToLaurent_scaleListMod]
  rw [degTwoLaurent_def]
  simp only [add_mul, C_mul_T_mul_natListToLaurent]
  have he2 : e + (-2 : ℤ) = e - 2 := by omega
  have he1 : e + (-1 : ℤ) = e - 1 := by omega
  have he2' : e - 1 - 1 = e - 2 := by omega
  rw [he2, he1, he2']
  abel

private theorem natListToLaurent_iterListMod (p a₂ a₁ a₀ b₁ b₂ : ℕ) (s : ℕ × ℕ × ℕ) :
    ∀ k : ℕ,
      natListToLaurent p (-(2 * (k : ℤ) + 1)) (iterListMod p a₂ a₁ a₀ b₁ b₂ k s) =
        degTwoLaurent (a₂ : ZMod p) (a₁ : ZMod p) (a₀ : ZMod p) (b₁ : ZMod p) (b₂ : ZMod p) ^ k *
          degTwoStatePoly ((s.1 : ZMod p), (s.2.1 : ZMod p), (s.2.2 : ZMod p))
  | 0 => by
    simp only [iterListMod, natListToLaurent, degTwoStatePoly, pow_zero, one_mul]
    have h0 : (-(2 * ((0 : ℕ) : ℤ) + 1)) = -1 := by omega
    have h1 : (-1 : ℤ) + 1 = 0 := by omega
    have h2 : (0 : ℤ) + 1 = 1 := by omega
    rw [h0, h1, h2, LaurentPolynomial.T_zero, mul_one, add_zero]
    abel
  | k + 1 => by
    have hexp : -(2 * ((k + 1 : ℕ) : ℤ) + 1) = -(2 * (k : ℤ) + 1) - 2 := by omega
    rw [iterListMod, hexp, natListToLaurent_stepListMod,
      natListToLaurent_iterListMod p a₂ a₁ a₀ b₁ b₂ s k, pow_succ', mul_assoc]

private theorem coeff_natListToLaurent_of_lt (p : ℕ) :
    ∀ (cs : List ℕ) (e m : ℤ), m < e → (natListToLaurent p e cs).coeff m = 0
  | [], _, _, _ => rfl
  | c :: cs, e, m, hlt => by
    rw [natListToLaurent, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      coeff_C_mul_T_apply]
    have hne : e ≠ m := by omega
    simp only [hne, ↓reduceIte, zero_add]
    exact coeff_natListToLaurent_of_lt p cs (e + 1) m (by omega)

private theorem coeff_natListToLaurent_eq (p : ℕ) :
    ∀ (cs : List ℕ) (e m : ℤ),
      (natListToLaurent p e cs).coeff m = (listCoeffAtNat e cs m : ZMod p)
  | [], _, _ => by simp [natListToLaurent, listCoeffAtNat]
  | c :: cs, e, m => by
    rw [natListToLaurent, listCoeffAtNat, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      coeff_C_mul_T_apply]
    by_cases hem : e = m
    · subst hem
      simp only [↓reduceIte, coeff_natListToLaurent_of_lt p cs (e + 1) e (by omega), add_zero]
    · simp only [hem, ↓reduceIte, zero_add, coeff_natListToLaurent_eq p cs (e + 1) m]

private theorem coeff_C_mul_T_mul {R : Type*} [Semiring R] (c : R) (r : ℤ) (H : R[T;T⁻¹])
    (n : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T r * H).coeff n = c * H.coeff (n - r) := by
  induction H using LaurentPolynomial.induction_on' with
  | add H₁ H₂ ih₁ ih₂ =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, ih₁, ih₂, mul_add]
  | C_mul_T s b =>
    have hmul :
        LaurentPolynomial.C c * LaurentPolynomial.T r *
            (LaurentPolynomial.C b * LaurentPolynomial.T s) =
          LaurentPolynomial.C (c * b) * LaurentPolynomial.T (r + s) := by
      rw [← mul_assoc (LaurentPolynomial.C c * LaurentPolynomial.T r),
        mul_assoc (LaurentPolynomial.C c), LaurentPolynomial.T_mul, ← mul_assoc, ← map_mul,
        LaurentPolynomial.mul_T_assoc]
    rw [hmul, coeff_C_mul_T_apply, coeff_C_mul_T_apply, mul_ite, mul_zero]
    by_cases hrs : r + s = n
    · have hsn : s = n - r := by omega
      simp [hsn]
    · have hsn : s ≠ n - r := by omega
      simp [hrs, hsn]

private theorem laurent_eq_sum_support {R : Type*} [Semiring R] (G : R[T;T⁻¹]) :
    G = ∑ m ∈ G.coeff.support, LaurentPolynomial.C (G.coeff m) * LaurentPolynomial.T m := by
  ext n
  rw [AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp_rw [coeff_C_mul_T_apply]
  by_cases hn : n ∈ G.coeff.support
  · simp [hn]
  · simp [hn, Finsupp.notMem_support_iff.mp hn]

private theorem coeff_mul_zero_eq_sum {R : Type*} [Semiring R] (G H : R[T;T⁻¹]) :
    (G * H).coeff 0 = ∑ m ∈ G.coeff.support, G.coeff m * H.coeff (-m) := by
  conv_lhs => rw [laurent_eq_sum_support G]
  rw [Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simpa using coeff_C_mul_T_mul (G.coeff m) m H 0

private theorem pow_char_laurent_zmod {p : ℕ} [Fact p.Prime] (G : (ZMod p)[T;T⁻¹]) :
    G ^ p =
      ∑ m ∈ G.coeff.support,
        LaurentPolynomial.C (G.coeff m) * LaurentPolynomial.T ((p : ℤ) * m) := by
  have _ : CharP (ZMod p)[T;T⁻¹] p :=
    ((LaurentPolynomial.C : ZMod p →+* (ZMod p)[T;T⁻¹]).charP_iff_charP p).mp (ZMod.charP p)
  conv_lhs => rw [laurent_eq_sum_support G]
  rw [sum_pow_char]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_pow, ← map_pow, ZMod.pow_card, LaurentPolynomial.T_pow]

private theorem cartier_degTwo_step {p : ℕ} [hp : Fact p.Prime]
    (P : (ZMod p)[T;T⁻¹]) (hP : laurentDeg P ≤ 2) {k : ℕ} (hk : k < p) (q : ℕ)
    (s : ZMod p × ZMod p × ZMod p) :
    (P ^ (p * q + k) * degTwoStatePoly s).coeff 0 =
      (P ^ q * degTwoStatePoly
        ((P ^ k * degTwoStatePoly s).coeff (-(p : ℤ)),
          (P ^ k * degTwoStatePoly s).coeff 0,
          (P ^ k * degTwoStatePoly s).coeff (p : ℤ))).coeff 0 := by
  let H := P ^ k * degTwoStatePoly s
  let s' : ZMod p × ZMod p × ZMod p := (H.coeff (-(p : ℤ)), H.coeff 0, H.coeff (p : ℤ))
  have hdegH : laurentDeg H < 2 * p := by
    have h1 : laurentDeg H ≤ laurentDeg (P ^ k) + laurentDeg (degTwoStatePoly s) :=
      laurentDeg_mul_le _ _
    have h2 : laurentDeg (P ^ k) ≤ k * 2 :=
      (laurentDeg_pow_le P k).trans (Nat.mul_le_mul_left k hP)
    have h3 : laurentDeg (degTwoStatePoly s) ≤ 1 := laurentDeg_degTwoStatePoly_le s
    omega
  rw [show P ^ (p * q + k) * degTwoStatePoly s = (P ^ q) ^ p * H by
    rw [Nat.mul_comm p q, pow_add, pow_mul, mul_assoc]]
  rw [pow_char_laurent_zmod (P ^ q), Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    coeff_mul_zero_eq_sum (P ^ q) (degTwoStatePoly s')]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_C_mul_T_mul, zero_sub]
  congr 1
  by_cases hm1 : m = 1
  · subst hm1
    simp [s', coeff_degTwoStatePoly]
  · by_cases hm0 : m = 0
    · subst hm0
      simp [s', coeff_degTwoStatePoly]
    · by_cases hmm1 : m = -1
      · subst hmm1
        simp [s', coeff_degTwoStatePoly]
      · have hstate0 : (degTwoStatePoly s').coeff (-m) = 0 := by
          rw [coeff_degTwoStatePoly]
          have a1 : -m ≠ -1 := by omega
          have a0 : -m ≠ 0 := by omega
          have ap1 : -m ≠ 1 := by omega
          simp [a1, a0, ap1]
        have hH0 : H.coeff (-((p : ℤ) * m)) = 0 := by
          refine coeff_eq_zero_of_laurentDeg_lt_natAbs (lt_of_lt_of_le hdegH ?_)
          have hm2 : 2 ≤ m.natAbs := by omega
          rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm 2 p]
          exact Nat.mul_le_mul_left p hm2
        rw [hH0, hstate0]

private theorem evalDigitsNat_correct {p : ℕ} [hp : Fact p.Prime]
    (a₂ a₁ a₀ b₁ b₂ : ℕ) :
    ∀ (ds : List ℕ), (∀ k ∈ ds, k < p) → ∀ (s : ℕ × ℕ × ℕ),
      (degTwoLaurent (a₂ : ZMod p) (a₁ : ZMod p) (a₀ : ZMod p) (b₁ : ZMod p) (b₂ : ZMod p) ^
          Nat.ofDigits p ds *
        degTwoStatePoly ((s.1 : ZMod p), (s.2.1 : ZMod p), (s.2.2 : ZMod p))).coeff 0 =
        (evalDigitsNat p a₂ a₁ a₀ b₁ b₂ ds s : ZMod p)
  | [], _, s => by
    simp [evalDigitsNat, coeff_degTwoStatePoly]
  | k :: ds, hds, s => by
    have hk : k < p := hds k List.mem_cons_self
    have hds' : ∀ j ∈ ds, j < p := fun j hj ↦ hds j (List.mem_cons_of_mem k hj)
    rw [evalDigitsNat, forceNat_eq, forceNat_eq, forceNat_eq,
      ← evalDigitsNat_correct a₂ a₁ a₀ b₁ b₂ ds hds', Nat.ofDigits_cons,
      Nat.add_comm k (p * Nat.ofDigits p ds),
      cartier_degTwo_step _ (laurentDeg_degTwoLaurent_le ..) hk (Nat.ofDigits p ds)]
    have hiter := natListToLaurent_iterListMod p a₂ a₁ a₀ b₁ b₂ s k
    have hc : ∀ m : ℤ,
        ((degTwoLaurent (a₂ : ZMod p) (a₁ : ZMod p) (a₀ : ZMod p) (b₁ : ZMod p) (b₂ : ZMod p) ^ k *
            degTwoStatePoly ((s.1 : ZMod p), (s.2.1 : ZMod p), (s.2.2 : ZMod p))).coeff m) =
          ((listCoeffAtNat (-(2 * (k : ℤ) + 1))
            (iterListMod p a₂ a₁ a₀ b₁ b₂ k s) m % p : ℕ) : ZMod p) := by
      intro m
      rw [← hiter, coeff_natListToLaurent_eq, ZMod.natCast_mod]
    simp only [cartierStepNat, hc]

/-- For every prime `p` and symmetric degree-`≤ 2` Laurent polynomial over `ZMod p`, the constant
term sequence `constantTermSeq (degTwoLaurent a₂ a₁ a₀ b₁ b₂) 1 n` agrees with the fast Cartier
evaluator `degTwoEval p a₂ a₁ a₀ b₁ b₂ n`. -/
theorem constantTermSeq_degTwoLaurent_eq_eval {p : ℕ} [hp : Fact p.Prime]
    (a₂ a₁ a₀ b₁ b₂ : ZMod p) (n : ℕ) :
    constantTermSeq (degTwoLaurent a₂ a₁ a₀ b₁ b₂) 1 n = degTwoEval p a₂ a₁ a₀ b₁ b₂ n := by
  have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have hdigits : ∀ k ∈ Nat.digits p n, k < p := fun k hk ↦ Nat.digits_lt_base hp.out.one_lt hk
  have heval := evalDigitsNat_correct (p := p) a₂.val a₁.val a₀.val b₁.val b₂.val
    (Nat.digits p n) hdigits (0, 1, 0)
  simp only [Nat.ofDigits_digits, ZMod.natCast_zmod_val, Nat.cast_zero, Nat.cast_one,
    degTwoStatePoly_init, mul_one] at heval
  rw [constantTermSeq_one, heval]
  rfl

/-- Decidable boolean test verifying that `n₀` is the exact least zero of
`degTwoEval p a₂ a₁ a₀ b₁ b₂`. -/
@[expose] def degTwoIsLeastZero (p : ℕ) (a₂ a₁ a₀ b₁ b₂ : ZMod p) (n₀ : ℕ) : Bool :=
  decide (degTwoEval p a₂ a₁ a₀ b₁ b₂ n₀ = 0) &&
    decide (∀ k : Fin n₀, degTwoEval p a₂ a₁ a₀ b₁ b₂ k.val ≠ 0)

/-- Definitional characterization of `degTwoIsLeastZero`. -/
theorem degTwoIsLeastZero_def (p : ℕ) (a₂ a₁ a₀ b₁ b₂ : ZMod p) (n₀ : ℕ) :
    degTwoIsLeastZero p a₂ a₁ a₀ b₁ b₂ n₀ =
      (decide (degTwoEval p a₂ a₁ a₀ b₁ b₂ n₀ = 0) &&
        decide (∀ k : Fin n₀, degTwoEval p a₂ a₁ a₀ b₁ b₂ k.val ≠ 0)) := rfl

/-- Soundness of `degTwoIsLeastZero`: if `degTwoIsLeastZero p a₂ a₁ a₀ b₁ b₂ n₀ = true`, then `n₀`
is the exact first index at which `constantTermSeq (degTwoLaurent a₂ a₁ a₀ b₁ b₂) 1` vanishes. -/
theorem leastZero_degTwoLaurent_of_decide {p : ℕ} [Fact p.Prime]
    (a₂ a₁ a₀ b₁ b₂ : ZMod p) (n₀ : ℕ)
    (h : degTwoIsLeastZero p a₂ a₁ a₀ b₁ b₂ n₀ = true) :
    constantTermSeq (degTwoLaurent a₂ a₁ a₀ b₁ b₂) 1 n₀ = 0 ∧
      ∀ n < n₀, constantTermSeq (degTwoLaurent a₂ a₁ a₀ b₁ b₂) 1 n ≠ 0 := by
  rw [degTwoIsLeastZero_def, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  refine ⟨?_, fun n hn ↦ ?_⟩
  · rw [constantTermSeq_degTwoLaurent_eq_eval]
    exact h.1
  · rw [constantTermSeq_degTwoLaurent_eq_eval]
    exact h.2 ⟨n, hn⟩

private instance fact_prime_three : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### Explicit Counterexample Over `𝔽_7` and Integer Lift -/

/-- Unreduced integer Laurent polynomial `32 t² + 13 t + 1 + 27 t⁻¹ + 35 t⁻² ∈ ℤ[T;T⁻¹]` whose
modulo-`7` constant term sequence refutes `UnivariateDegreeBoundConjecture`. -/
@[expose] noncomputable def mainCounterexampleInt : ℤ[T;T⁻¹] :=
  degTwoLaurent 32 13 1 27 35

/-- Definitional characterization of `mainCounterexampleInt`. -/
theorem mainCounterexampleInt_def : mainCounterexampleInt = degTwoLaurent 32 13 1 27 35 := rfl

/-- Reduced degree-`2` Laurent polynomial `4 t² + 6 t + 1 + 6 t⁻¹ + 0 t⁻²` over `ZMod 7` whose
constant term sequence refutes `ModUnivariateDegreeBoundConjecture`. -/
@[expose] noncomputable def mainCounterexampleMod7 : (ZMod 7)[T;T⁻¹] :=
  degTwoLaurent 4 6 1 6 0

/-- Definitional characterization of `mainCounterexampleMod7`. -/
theorem mainCounterexampleMod7_def : mainCounterexampleMod7 = degTwoLaurent 4 6 1 6 0 := rfl

/-- Reducing `mainCounterexampleInt` modulo `7` yields `mainCounterexampleMod7`. -/
theorem map_mainCounterexampleInt :
    AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod 7)) mainCounterexampleInt =
      mainCounterexampleMod7 := by
  rw [mainCounterexampleInt_def, mainCounterexampleMod7_def, mapRingHom_degTwoLaurent]
  rfl

/-- Symmetric Laurent degree `\deg(mainCounterexampleInt) = 2`. -/
@[simp, grind =] theorem laurentDeg_mainCounterexampleInt :
    laurentDeg mainCounterexampleInt = 2 := by
  rw [mainCounterexampleInt_def]
  exact laurentDeg_degTwoLaurent (Or.inl (by decide))

/-- Symmetric Laurent degree `\deg(mainCounterexampleMod7) = 2`. -/
@[simp, grind =] theorem laurentDeg_mainCounterexampleMod7 :
    laurentDeg mainCounterexampleMod7 = 2 := by
  rw [mainCounterexampleMod7_def]
  exact laurentDeg_degTwoLaurent (Or.inl (by decide))

/-- Positive Laurent degree `mainCounterexampleMod7.degree = 2` in `WithBot ℤ`. -/
theorem degree_mainCounterexampleMod7 : mainCounterexampleMod7.degree = (2 : ℤ) := by
  rw [mainCounterexampleMod7_def]
  exact degree_degTwoLaurent_of_ne_zero (by decide) 6 1 6 0

private theorem leastZero_mainCounterexampleMod7_aux :
    constantTermSeq mainCounterexampleMod7 1 81 = 0 ∧
      ∀ n < 81, constantTermSeq mainCounterexampleMod7 1 n ≠ 0 := by
  rw [mainCounterexampleMod7_def]
  exact leastZero_degTwoLaurent_of_decide 4 6 1 6 0 81 (by decide)

/-- The constant term sequence of `mainCounterexampleMod7` vanishes at `n₀ = 81`. -/
theorem constantTermSeq_mainCounterexampleMod7_81 :
    constantTermSeq mainCounterexampleMod7 1 81 = 0 :=
  leastZero_mainCounterexampleMod7_aux.1

/-- Every constant term `\mathrm{ct}[mainCounterexampleMod7^n]` for `n < 81` is nonzero in
`ZMod 7`. -/
theorem constantTermSeq_mainCounterexampleMod7_ne_zero_of_lt :
    ∀ n < 81, constantTermSeq mainCounterexampleMod7 1 n ≠ 0 :=
  leastZero_mainCounterexampleMod7_aux.2

/-- Exact least-zero bound violation for `mainCounterexampleMod7`: the first zero occurs at
`n₀ = 81 > 49 = 7^{\deg(mainCounterexampleMod7)}`. -/
theorem leastZero_mainCounterexampleMod7 :
    7 ^ laurentDeg mainCounterexampleMod7 < 81 ∧
      constantTermSeq mainCounterexampleMod7 1 81 = 0 ∧
      ∀ n < 81, constantTermSeq mainCounterexampleMod7 1 n ≠ 0 := by
  rw [laurentDeg_mainCounterexampleMod7]
  exact ⟨by decide, leastZero_mainCounterexampleMod7_aux⟩

private theorem dvd_seven_constantTermSeq_mainCounterexampleInt_iff (n : ℕ) :
    (7 : ℤ) ∣ constantTermSeq mainCounterexampleInt 1 n ↔
      constantTermSeq mainCounterexampleMod7 1 n = 0 := by
  rw [constantTermSeq_one, show (7 : ℤ) = ((7 : ℕ) : ℤ) from rfl,
    dvd_coeff_pow_zero_iff_modConstantTermSeq_eq_zero, modConstantTermSeq_eq_constantTermSeq_map,
    map_mainCounterexampleInt]

/-- `7` divides `\mathrm{ct}[mainCounterexampleInt^{81}]` in `ℤ`. -/
theorem dvd_constantTermSeq_mainCounterexampleInt_81 :
    (7 : ℤ) ∣ constantTermSeq mainCounterexampleInt 1 81 :=
  (dvd_seven_constantTermSeq_mainCounterexampleInt_iff 81).mpr
    constantTermSeq_mainCounterexampleMod7_81

/-- `7` does not divide `\mathrm{ct}[mainCounterexampleInt^n]` for any `n < 81`. -/
theorem not_dvd_constantTermSeq_mainCounterexampleInt_of_lt :
    ∀ n < 81, ¬ ((7 : ℤ) ∣ constantTermSeq mainCounterexampleInt 1 n) := by
  intro n hn
  rw [dvd_seven_constantTermSeq_mainCounterexampleInt_iff]
  exact constantTermSeq_mainCounterexampleMod7_ne_zero_of_lt n hn

/-- `7` does not divide `\mathrm{ct}[mainCounterexampleInt^n]` for any
`n < 7^{\deg(mainCounterexampleInt)} = 49`. -/
theorem not_dvd_constantTermSeq_mainCounterexampleInt_of_lt_bound :
    ∀ n < 7 ^ laurentDeg mainCounterexampleInt,
      ¬ ((7 : ℤ) ∣ constantTermSeq mainCounterexampleInt 1 n) := by
  rw [laurentDeg_mainCounterexampleInt]
  intro n hn
  exact not_dvd_constantTermSeq_mainCounterexampleInt_of_lt n (by omega)

/-- Disproof of the finite-field univariate degree-bound conjecture
`ModUnivariateDegreeBoundConjecture`, witnessed by `mainCounterexampleMod7` over `ZMod 7`. -/
theorem not_modUnivariateDegreeBoundConjecture : ¬ ModUnivariateDegreeBoundConjecture := by
  intro hconj
  obtain ⟨n₀, hn₀_lt, hn₀_zero⟩ :=
    hconj 7 mainCounterexampleMod7 ⟨81, constantTermSeq_mainCounterexampleMod7_81⟩
  rw [laurentDeg_mainCounterexampleMod7] at hn₀_lt
  exact constantTermSeq_mainCounterexampleMod7_ne_zero_of_lt n₀ (by omega) hn₀_zero

/-- Disproof of the integer divisibility univariate degree-bound conjecture
`UnivariateDegreeBoundConjecture`, witnessed by `mainCounterexampleInt` at `p = 7`. -/
theorem not_univariateDegreeBoundConjecture : ¬ UnivariateDegreeBoundConjecture :=
  univariateDegreeBoundConjecture_iff_mod.not.mpr not_modUnivariateDegreeBoundConjecture

/-- At the printed index `n = 225`, `\mathrm{ct}[mainCounterexampleMod7^{225}] = 4` in `ZMod 7`. -/
theorem constantTermSeq_mainCounterexampleMod7_225 :
    constantTermSeq mainCounterexampleMod7 1 225 = 4 := by
  rw [mainCounterexampleMod7_def, constantTermSeq_degTwoLaurent_eq_eval]
  decide

/-- In particular, `\mathrm{ct}[mainCounterexampleMod7^{225}] ≠ 0` in `ZMod 7`. -/
theorem constantTermSeq_mainCounterexampleMod7_225_ne_zero :
    constantTermSeq mainCounterexampleMod7 1 225 ≠ 0 := by
  rw [constantTermSeq_mainCounterexampleMod7_225]
  decide

/-- Correspondingly, `7` does not divide `\mathrm{ct}[mainCounterexampleInt^{225}]` in `ℤ`. -/
theorem not_dvd_constantTermSeq_mainCounterexampleInt_225 :
    ¬ ((7 : ℤ) ∣ constantTermSeq mainCounterexampleInt 1 225) := by
  rw [dvd_seven_constantTermSeq_mainCounterexampleInt_iff]
  exact constantTermSeq_mainCounterexampleMod7_225_ne_zero

/-- In base `7`, the true least zero `81` has little-endian digits `[4, 4, 1]`, whose digit reversal
`[1, 4, 4]` evaluates to `225`. -/
theorem digits_7_81_reverse_225 :
    Nat.digits 7 81 = [4, 4, 1] ∧ Nat.ofDigits 7 [4, 4, 1].reverse = 225 := by
  decide

/-! ### Complete Classification of Ten Additional Candidate Polynomials -/

private theorem violation_of_leastZero {p : ℕ} {P : (ZMod p)[T;T⁻¹]} {n₀ : ℕ}
    (hdeg : laurentDeg P = 2)
    (hleast : constantTermSeq P 1 n₀ = 0 ∧ ∀ n < n₀, constantTermSeq P 1 n ≠ 0)
    (hlt : p ^ 2 < n₀) :
    p ^ laurentDeg P < n₀ ∧ constantTermSeq P 1 n₀ = 0 ∧
      ∀ n < p ^ laurentDeg P, constantTermSeq P 1 n ≠ 0 := by
  rw [hdeg]
  exact ⟨hlt, hleast.1, fun n hn ↦ hleast.2 n (lt_trans hn hlt)⟩

private theorem satisfaction_of_leastZero {p : ℕ} {P : (ZMod p)[T;T⁻¹]} {n₀ : ℕ}
    (hdeg : laurentDeg P = 2)
    (hleast : constantTermSeq P 1 n₀ = 0 ∧ ∀ n < n₀, constantTermSeq P 1 n ≠ 0)
    (hlt : n₀ < p ^ 2) :
    n₀ < p ^ laurentDeg P ∧ constantTermSeq P 1 n₀ = 0 := by
  rw [hdeg]
  exact ⟨hlt, hleast.1⟩

/-- Additional candidate Laurent polynomial `P₁(t) = t² + 2t + 3 + 10t⁻¹ + 2t⁻²` over `ZMod 11`. -/
@[expose] noncomputable def additionalPoly1 : (ZMod 11)[T;T⁻¹] := degTwoLaurent 1 2 3 10 2

/-- Definitional characterization of `additionalPoly1`. -/
theorem additionalPoly1_def : additionalPoly1 = degTwoLaurent 1 2 3 10 2 := rfl

/-- Additional candidate Laurent polynomial `P₂(t) = 3t² + 0t + 2 + 3t⁻¹ + 3t⁻²` over `ZMod 5`. -/
@[expose] noncomputable def additionalPoly2 : (ZMod 5)[T;T⁻¹] := degTwoLaurent 3 0 2 3 3

/-- Definitional characterization of `additionalPoly2`. -/
theorem additionalPoly2_def : additionalPoly2 = degTwoLaurent 3 0 2 3 3 := rfl

/-- Additional candidate Laurent polynomial `P₃(t) = t² + t + 1 + t⁻¹ + 2t⁻²` over `ZMod 3`. -/
@[expose] noncomputable def additionalPoly3 : (ZMod 3)[T;T⁻¹] := degTwoLaurent 1 1 1 1 2

/-- Definitional characterization of `additionalPoly3`. -/
theorem additionalPoly3_def : additionalPoly3 = degTwoLaurent 1 1 1 1 2 := rfl

/-- Additional candidate Laurent polynomial `P₄(t) = 4t² + 0t + 4 + 4t⁻¹ + t⁻²` over `ZMod 5`. -/
@[expose] noncomputable def additionalPoly4 : (ZMod 5)[T;T⁻¹] := degTwoLaurent 4 0 4 4 1

/-- Definitional characterization of `additionalPoly4`. -/
theorem additionalPoly4_def : additionalPoly4 = degTwoLaurent 4 0 4 4 1 := rfl

/-- Additional candidate Laurent polynomial `P₅(t) = 0t² + 3t + 3 + 6t⁻¹ + t⁻²` over `ZMod 7`. -/
@[expose] noncomputable def additionalPoly5 : (ZMod 7)[T;T⁻¹] := degTwoLaurent 0 3 3 6 1

/-- Definitional characterization of `additionalPoly5`. -/
theorem additionalPoly5_def : additionalPoly5 = degTwoLaurent 0 3 3 6 1 := rfl

/-- Additional candidate Laurent polynomial `P₆(t) = t² + 0t + 4 + 4t⁻¹ + 9t⁻²` over `ZMod 11`. -/
@[expose] noncomputable def additionalPoly6 : (ZMod 11)[T;T⁻¹] := degTwoLaurent 1 0 4 4 9

/-- Definitional characterization of `additionalPoly6`. -/
theorem additionalPoly6_def : additionalPoly6 = degTwoLaurent 1 0 4 4 9 := rfl

/-- Additional candidate Laurent polynomial `P₇(t) = 0t² + 3t + 1 + 0t⁻¹ + 4t⁻²` over `ZMod 5`. -/
@[expose] noncomputable def additionalPoly7 : (ZMod 5)[T;T⁻¹] := degTwoLaurent 0 3 1 0 4

/-- Definitional characterization of `additionalPoly7`. -/
theorem additionalPoly7_def : additionalPoly7 = degTwoLaurent 0 3 1 0 4 := rfl

/-- Additional candidate Laurent polynomial `P₈(t) = 2t² + 2t + 1 + 2t⁻¹ + t⁻²` over `ZMod 3`. -/
@[expose] noncomputable def additionalPoly8 : (ZMod 3)[T;T⁻¹] := degTwoLaurent 2 2 1 2 1

/-- Definitional characterization of `additionalPoly8`. -/
theorem additionalPoly8_def : additionalPoly8 = degTwoLaurent 2 2 1 2 1 := rfl

/-- Additional candidate Laurent polynomial `P₉(t) = 4t² + t + 2 + 4t⁻¹ + t⁻²` over `ZMod 5`. -/
@[expose] noncomputable def additionalPoly9 : (ZMod 5)[T;T⁻¹] := degTwoLaurent 4 1 2 4 1

/-- Definitional characterization of `additionalPoly9`. -/
theorem additionalPoly9_def : additionalPoly9 = degTwoLaurent 4 1 2 4 1 := rfl

/-- Additional candidate Laurent polynomial `P₁₀(t) = t² + 2t + 1 + 2t⁻¹ + 2t⁻²` over `ZMod 3`. -/
@[expose] noncomputable def additionalPoly10 : (ZMod 3)[T;T⁻¹] := degTwoLaurent 1 2 1 2 2

/-- Definitional characterization of `additionalPoly10`. -/
theorem additionalPoly10_def : additionalPoly10 = degTwoLaurent 1 2 1 2 2 := rfl

@[simp, grind =] theorem laurentDeg_additionalPoly1 : laurentDeg additionalPoly1 = 2 :=
  additionalPoly1_def ▸ laurentDeg_degTwoLaurent (Or.inl (by decide))

@[simp, grind =] theorem laurentDeg_additionalPoly2 : laurentDeg additionalPoly2 = 2 :=
  additionalPoly2_def ▸ laurentDeg_degTwoLaurent (Or.inl (by decide))

@[simp, grind =] theorem laurentDeg_additionalPoly3 : laurentDeg additionalPoly3 = 2 :=
  additionalPoly3_def ▸ laurentDeg_degTwoLaurent (Or.inl (by decide))

@[simp, grind =] theorem laurentDeg_additionalPoly4 : laurentDeg additionalPoly4 = 2 :=
  additionalPoly4_def ▸ laurentDeg_degTwoLaurent (Or.inl (by decide))

@[simp, grind =] theorem laurentDeg_additionalPoly5 : laurentDeg additionalPoly5 = 2 :=
  additionalPoly5_def ▸ laurentDeg_degTwoLaurent (Or.inr (by decide))

@[simp, grind =] theorem laurentDeg_additionalPoly6 : laurentDeg additionalPoly6 = 2 :=
  additionalPoly6_def ▸ laurentDeg_degTwoLaurent (Or.inl (by decide))

@[simp, grind =] theorem laurentDeg_additionalPoly7 : laurentDeg additionalPoly7 = 2 :=
  additionalPoly7_def ▸ laurentDeg_degTwoLaurent (Or.inr (by decide))

@[simp, grind =] theorem laurentDeg_additionalPoly8 : laurentDeg additionalPoly8 = 2 :=
  additionalPoly8_def ▸ laurentDeg_degTwoLaurent (Or.inl (by decide))

@[simp, grind =] theorem laurentDeg_additionalPoly9 : laurentDeg additionalPoly9 = 2 :=
  additionalPoly9_def ▸ laurentDeg_degTwoLaurent (Or.inl (by decide))

@[simp, grind =] theorem laurentDeg_additionalPoly10 : laurentDeg additionalPoly10 = 2 :=
  additionalPoly10_def ▸ laurentDeg_degTwoLaurent (Or.inl (by decide))

/-- Positive Laurent degree `additionalPoly5.degree = 1` in `WithBot ℤ` (since its `t²` coefficient
vanishes). -/
theorem degree_additionalPoly5 : additionalPoly5.degree = (1 : ℤ) :=
  additionalPoly5_def ▸ degree_degTwoLaurent_of_eq_zero_of_ne_zero (by decide) 3 6 1

/-- Positive Laurent degree `additionalPoly7.degree = 1` in `WithBot ℤ` (since its `t²` coefficient
vanishes). -/
theorem degree_additionalPoly7 : additionalPoly7.degree = (1 : ℤ) :=
  additionalPoly7_def ▸ degree_degTwoLaurent_of_eq_zero_of_ne_zero (by decide) 1 0 4

/-- Exact least zero of `additionalPoly1` over `ZMod 11`: `n₀ = 28`. -/
theorem leastZero_additionalPoly1 :
    constantTermSeq additionalPoly1 1 28 = 0 ∧
      ∀ n < 28, constantTermSeq additionalPoly1 1 n ≠ 0 :=
  additionalPoly1_def ▸ leastZero_degTwoLaurent_of_decide 1 2 3 10 2 28 (by decide)

/-- Exact least zero of `additionalPoly2` over `ZMod 5`: `n₀ = 43`. -/
theorem leastZero_additionalPoly2 :
    constantTermSeq additionalPoly2 1 43 = 0 ∧
      ∀ n < 43, constantTermSeq additionalPoly2 1 n ≠ 0 :=
  additionalPoly2_def ▸ leastZero_degTwoLaurent_of_decide 3 0 2 3 3 43 (by decide)

/-- Exact least zero of `additionalPoly3` over `ZMod 3`: `n₀ = 23`. -/
theorem leastZero_additionalPoly3 :
    constantTermSeq additionalPoly3 1 23 = 0 ∧
      ∀ n < 23, constantTermSeq additionalPoly3 1 n ≠ 0 :=
  additionalPoly3_def ▸ leastZero_degTwoLaurent_of_decide 1 1 1 1 2 23 (by decide)

/-- Exact least zero of `additionalPoly4` over `ZMod 5`: `n₀ = 24`. -/
theorem leastZero_additionalPoly4 :
    constantTermSeq additionalPoly4 1 24 = 0 ∧
      ∀ n < 24, constantTermSeq additionalPoly4 1 n ≠ 0 :=
  additionalPoly4_def ▸ leastZero_degTwoLaurent_of_decide 4 0 4 4 1 24 (by decide)

/-- Exact least zero of `additionalPoly5` over `ZMod 7`: `n₀ = 3`. -/
theorem leastZero_additionalPoly5 :
    constantTermSeq additionalPoly5 1 3 = 0 ∧
      ∀ n < 3, constantTermSeq additionalPoly5 1 n ≠ 0 :=
  additionalPoly5_def ▸ leastZero_degTwoLaurent_of_decide 0 3 3 6 1 3 (by decide)

/-- Exact least zero of `additionalPoly6` over `ZMod 11`: `n₀ = 42`. -/
theorem leastZero_additionalPoly6 :
    constantTermSeq additionalPoly6 1 42 = 0 ∧
      ∀ n < 42, constantTermSeq additionalPoly6 1 n ≠ 0 :=
  additionalPoly6_def ▸ leastZero_degTwoLaurent_of_decide 1 0 4 4 9 42 (by decide)

/-- Exact least zero of `additionalPoly7` over `ZMod 5`: `n₀ = 39`. -/
theorem leastZero_additionalPoly7 :
    constantTermSeq additionalPoly7 1 39 = 0 ∧
      ∀ n < 39, constantTermSeq additionalPoly7 1 n ≠ 0 :=
  additionalPoly7_def ▸ leastZero_degTwoLaurent_of_decide 0 3 1 0 4 39 (by decide)

/-- Exact least zero of `additionalPoly8` over `ZMod 3`: `n₀ = 23`. -/
theorem leastZero_additionalPoly8 :
    constantTermSeq additionalPoly8 1 23 = 0 ∧
      ∀ n < 23, constantTermSeq additionalPoly8 1 n ≠ 0 :=
  additionalPoly8_def ▸ leastZero_degTwoLaurent_of_decide 2 2 1 2 1 23 (by decide)

/-- Exact least zero of `additionalPoly9` over `ZMod 5`: `n₀ = 2`. -/
theorem leastZero_additionalPoly9 :
    constantTermSeq additionalPoly9 1 2 = 0 ∧
      ∀ n < 2, constantTermSeq additionalPoly9 1 n ≠ 0 :=
  additionalPoly9_def ▸ leastZero_degTwoLaurent_of_decide 4 1 2 4 1 2 (by decide)

/-- Exact least zero of `additionalPoly10` over `ZMod 3`: `n₀ = 23`. -/
theorem leastZero_additionalPoly10 :
    constantTermSeq additionalPoly10 1 23 = 0 ∧
      ∀ n < 23, constantTermSeq additionalPoly10 1 n ≠ 0 :=
  additionalPoly10_def ▸ leastZero_degTwoLaurent_of_decide 1 2 1 2 2 23 (by decide)

/-! #### Five Genuine Counterexamples (`P₂, P₃, P₇, P₈, P₁₀`) -/

/-- `additionalPoly2` over `ZMod 5` violates the `p^{\deg(P)}` bound (`n₀ = 43 > 25 = 5²`). -/
theorem violates_bound_additionalPoly2 :
    5 ^ laurentDeg additionalPoly2 < 43 ∧
      constantTermSeq additionalPoly2 1 43 = 0 ∧
      ∀ n < 5 ^ laurentDeg additionalPoly2, constantTermSeq additionalPoly2 1 n ≠ 0 :=
  violation_of_leastZero laurentDeg_additionalPoly2 leastZero_additionalPoly2 (by decide)

/-- `additionalPoly3` over `ZMod 3` violates the `p^{\deg(P)}` bound (`n₀ = 23 > 9 = 3²`). -/
theorem violates_bound_additionalPoly3 :
    3 ^ laurentDeg additionalPoly3 < 23 ∧
      constantTermSeq additionalPoly3 1 23 = 0 ∧
      ∀ n < 3 ^ laurentDeg additionalPoly3, constantTermSeq additionalPoly3 1 n ≠ 0 :=
  violation_of_leastZero laurentDeg_additionalPoly3 leastZero_additionalPoly3 (by decide)

/-- `additionalPoly7` over `ZMod 5` violates the `p^{\deg(P)}` bound (`n₀ = 39 > 25 = 5²`, and in
particular also exceeds `5¹ = 5` under positive degree). -/
theorem violates_bound_additionalPoly7 :
    5 ^ laurentDeg additionalPoly7 < 39 ∧
      constantTermSeq additionalPoly7 1 39 = 0 ∧
      ∀ n < 5 ^ laurentDeg additionalPoly7, constantTermSeq additionalPoly7 1 n ≠ 0 :=
  violation_of_leastZero laurentDeg_additionalPoly7 leastZero_additionalPoly7 (by decide)

/-- `additionalPoly7` also has no zero below the positive-degree bound `5¹ = 5`. -/
theorem violates_pos_degree_bound_additionalPoly7 :
    ∀ n < 5 ^ 1, constantTermSeq additionalPoly7 1 n ≠ 0 :=
  fun n hn ↦ leastZero_additionalPoly7.2 n (by omega)

/-- `additionalPoly8` over `ZMod 3` violates the `p^{\deg(P)}` bound (`n₀ = 23 > 9 = 3²`). -/
theorem violates_bound_additionalPoly8 :
    3 ^ laurentDeg additionalPoly8 < 23 ∧
      constantTermSeq additionalPoly8 1 23 = 0 ∧
      ∀ n < 3 ^ laurentDeg additionalPoly8, constantTermSeq additionalPoly8 1 n ≠ 0 :=
  violation_of_leastZero laurentDeg_additionalPoly8 leastZero_additionalPoly8 (by decide)

/-- `additionalPoly10` over `ZMod 3` violates the `p^{\deg(P)}` bound (`n₀ = 23 > 9 = 3²`). -/
theorem violates_bound_additionalPoly10 :
    3 ^ laurentDeg additionalPoly10 < 23 ∧
      constantTermSeq additionalPoly10 1 23 = 0 ∧
      ∀ n < 3 ^ laurentDeg additionalPoly10, constantTermSeq additionalPoly10 1 n ≠ 0 :=
  violation_of_leastZero laurentDeg_additionalPoly10 leastZero_additionalPoly10 (by decide)

/-! #### Five Non-Violating Candidate Polynomials (`P₁, P₄, P₅, P₆, P₉`) -/

/-- `additionalPoly1` over `ZMod 11` satisfies the `p^{\deg(P)}` bound (`n₀ = 28 < 121 = 11²`). -/
theorem satisfies_bound_additionalPoly1 :
    28 < 11 ^ laurentDeg additionalPoly1 ∧ constantTermSeq additionalPoly1 1 28 = 0 :=
  satisfaction_of_leastZero laurentDeg_additionalPoly1 leastZero_additionalPoly1 (by decide)

/-- `additionalPoly4` over `ZMod 5` satisfies the `p^{\deg(P)}` bound (`n₀ = 24 < 25 = 5²`). -/
theorem satisfies_bound_additionalPoly4 :
    24 < 5 ^ laurentDeg additionalPoly4 ∧ constantTermSeq additionalPoly4 1 24 = 0 :=
  satisfaction_of_leastZero laurentDeg_additionalPoly4 leastZero_additionalPoly4 (by decide)

/-- `additionalPoly5` over `ZMod 7` satisfies the `p^{\deg(P)}` bound (`n₀ = 3 < 49 = 7²`), as well
as the positive-degree bound `3 < 7¹ = 7`. -/
theorem satisfies_bound_additionalPoly5 :
    3 < 7 ^ laurentDeg additionalPoly5 ∧ 3 < 7 ^ 1 ∧ constantTermSeq additionalPoly5 1 3 = 0 := by
  obtain ⟨hdeg, hzero⟩ :=
    satisfaction_of_leastZero laurentDeg_additionalPoly5 leastZero_additionalPoly5 (by decide)
  exact ⟨hdeg, by decide, hzero⟩

/-- `additionalPoly6` over `ZMod 11` satisfies the `p^{\deg(P)}` bound (`n₀ = 42 < 121 = 11²`). -/
theorem satisfies_bound_additionalPoly6 :
    42 < 11 ^ laurentDeg additionalPoly6 ∧ constantTermSeq additionalPoly6 1 42 = 0 :=
  satisfaction_of_leastZero laurentDeg_additionalPoly6 leastZero_additionalPoly6 (by decide)

/-- `additionalPoly9` over `ZMod 5` satisfies the `p^{\deg(P)}` bound (`n₀ = 2 < 25 = 5²`). -/
theorem satisfies_bound_additionalPoly9 :
    2 < 5 ^ laurentDeg additionalPoly9 ∧ constantTermSeq additionalPoly9 1 2 = 0 :=
  satisfaction_of_leastZero laurentDeg_additionalPoly9 leastZero_additionalPoly9 (by decide)

end Papers.arxiv_2504_19031
