module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pablo Serra, "On the Number of Words of Length $N$ over a Three-Letter Alphabet",
arXiv:2512.22362 (v3), https://arxiv.org/abs/2512.22362v3. Original paper copyright (c) 2026
Pablo Serra, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Multinomial.Trinomial
public import Mathlib.Algebra.Order.Antidiag.Pi

import Mathlib.Tactic.FinCases

/-!
# Integer-Indexed Trinomial Coefficients and Three-Step Pascal Expansion

This module develops the integer-indexed trinomial coefficient `intTrinomial P p₁ p₂ p₃`
(vanishing whenever any index is negative or `p₁ + p₂ + p₃ ≠ P`), proves the single-step Pascal
recurrence `\label{erct}` (line 240), and proves its $S_3$-symmetrized three-step expansion (lines
254–275 of `SERRA-three_letters_alphabet.tex`) from Section 2.1 of Pablo Serra's paper *On the
Number of Words of Length $N$ over a Three-Letter Alphabet* (`arXiv:2512.22362v3`).

## Main declarations

* `Papers.arxiv_2512_22362.intTrinomial`: integer-indexed trinomial coefficient vanishing when
  any entry is negative or `p₁ + p₂ + p₃ ≠ P`.
* `Papers.arxiv_2512_22362.intTrinomial_succ`: single-step trinomial Pascal recurrence.
* `Papers.arxiv_2512_22362.intTrinomial_add_three`,
  `Papers.arxiv_2512_22362.sum_finAntidiagonal_intTrinomial_add_three`: three-step trinomial
  expansion (lines 254–275) grouped by $S_3$ symmetry.

## Source correspondence

* Section 2.1 (`\label{erct}`, lines 238–252): `Papers.arxiv_2512_22362.intTrinomial`,
  `Papers.arxiv_2512_22362.intTrinomial_succ`.
* Section 2.1 (lines 254–275): `Papers.arxiv_2512_22362.intTrinomial_add_three`,
  `Papers.arxiv_2512_22362.sum_finAntidiagonal_intTrinomial_add_three`.
-/

namespace Papers.arxiv_2512_22362

open scoped Nat
open PaperLib

public section

/-! ### Integer-indexed trinomial coefficients and Pascal recurrence -/

/-- Integer-indexed trinomial coefficient $\binom{P}{p_1, p_2, p_3}$ over `ℤ` arguments, defined
to be `Nat.trinomial P p₁.toNat p₂.toNat` when `0 ≤ p₁`, `0 ≤ p₂`, `0 ≤ p₃`, and
`p₁ + p₂ + p₃ = (P : ℤ)`, and `0` otherwise. -/
def intTrinomial (P : ℕ) (p₁ p₂ p₃ : ℤ) : ℕ :=
  if 0 ≤ p₁ ∧ 0 ≤ p₂ ∧ 0 ≤ p₃ ∧ p₁ + p₂ + p₃ = (P : ℤ) then
    Nat.trinomial P p₁.toNat p₂.toNat
  else 0

/-- Unfolding formula for `intTrinomial`. -/
theorem intTrinomial_def (P : ℕ) (p₁ p₂ p₃ : ℤ) :
    intTrinomial P p₁ p₂ p₃ =
      if 0 ≤ p₁ ∧ 0 ≤ p₂ ∧ 0 ≤ p₃ ∧ p₁ + p₂ + p₃ = (P : ℤ) then
        Nat.trinomial P p₁.toNat p₂.toNat
      else 0 := by
  rfl

@[simp, grind =]
theorem intTrinomial_of_neg_left (P : ℕ) {p₁ p₂ p₃ : ℤ} (h : p₁ < 0) :
    intTrinomial P p₁ p₂ p₃ = 0 := by
  rw [intTrinomial_def, ite_eq_right (by omega)]

@[simp, grind =]
theorem intTrinomial_of_neg_mid (P : ℕ) {p₁ p₂ p₃ : ℤ} (h : p₂ < 0) :
    intTrinomial P p₁ p₂ p₃ = 0 := by
  rw [intTrinomial_def, ite_eq_right (by omega)]

@[simp, grind =]
theorem intTrinomial_of_neg_right (P : ℕ) {p₁ p₂ p₃ : ℤ} (h : p₃ < 0) :
    intTrinomial P p₁ p₂ p₃ = 0 := by
  rw [intTrinomial_def, ite_eq_right (by omega)]

@[simp, grind =]
theorem intTrinomial_of_sum_ne (P : ℕ) {p₁ p₂ p₃ : ℤ} (h : p₁ + p₂ + p₃ ≠ (P : ℤ)) :
    intTrinomial P p₁ p₂ p₃ = 0 := by
  rw [intTrinomial_def, ite_eq_right (by omega)]

/-- Evaluation of `intTrinomial` on nonnegative natural-number indices summing to `P`. -/
theorem intTrinomial_natCast {P a b c : ℕ} (hsum : a + b + c = P) :
    intTrinomial P (a : ℤ) (b : ℤ) (c : ℤ) = Nat.trinomial P a b := by
  rw [intTrinomial_def, ite_eq_left]
  · simp
  · exact ⟨Int.natCast_nonneg a, Int.natCast_nonneg b, Int.natCast_nonneg c, by omega⟩

/-- Symmetry of `intTrinomial` under swapping the first two lower indices. -/
theorem intTrinomial_swap_12 (P : ℕ) (p₁ p₂ p₃ : ℤ) :
    intTrinomial P p₁ p₂ p₃ = intTrinomial P p₂ p₁ p₃ := by
  rw [intTrinomial_def, intTrinomial_def]
  by_cases h : 0 ≤ p₁ ∧ 0 ≤ p₂ ∧ 0 ≤ p₃ ∧ p₁ + p₂ + p₃ = (P : ℤ)
  · have h' : 0 ≤ p₂ ∧ 0 ≤ p₁ ∧ 0 ≤ p₃ ∧ p₂ + p₁ + p₃ = (P : ℤ) := by omega
    rw [ite_eq_left h, ite_eq_left h', Nat.trinomial_comm]
  · have h' : ¬ (0 ≤ p₂ ∧ 0 ≤ p₁ ∧ 0 ≤ p₃ ∧ p₂ + p₁ + p₃ = (P : ℤ)) := by omega
    rw [ite_eq_right h, ite_eq_right h']

/-- Symmetry of `intTrinomial` under swapping the second and third lower indices. -/
theorem intTrinomial_swap_23 (P : ℕ) (p₁ p₂ p₃ : ℤ) :
    intTrinomial P p₁ p₂ p₃ = intTrinomial P p₁ p₃ p₂ := by
  rw [intTrinomial_def, intTrinomial_def]
  by_cases h : 0 ≤ p₁ ∧ 0 ≤ p₂ ∧ 0 ≤ p₃ ∧ p₁ + p₂ + p₃ = (P : ℤ)
  · have h' : 0 ≤ p₁ ∧ 0 ≤ p₃ ∧ 0 ≤ p₂ ∧ p₁ + p₃ + p₂ = (P : ℤ) := by omega
    rw [ite_eq_left h, ite_eq_left h']
    have hle : p₁.toNat + p₂.toNat ≤ P := by omega
    have hsub : P - p₁.toNat - p₂.toNat = p₃.toNat := by omega
    rw [← hsub, Nat.trinomial_symm_sub hle]
  · have h' : ¬ (0 ≤ p₁ ∧ 0 ≤ p₃ ∧ 0 ≤ p₂ ∧ p₁ + p₃ + p₂ = (P : ℤ)) := by omega
    rw [ite_eq_right h, ite_eq_right h']

/-- Symmetry of `intTrinomial` under swapping the first and third lower indices. -/
theorem intTrinomial_swap_13 (P : ℕ) (p₁ p₂ p₃ : ℤ) :
    intTrinomial P p₁ p₂ p₃ = intTrinomial P p₃ p₂ p₁ := by
  rw [intTrinomial_swap_12, intTrinomial_swap_23, intTrinomial_swap_12]

/-- Single-step Pascal recurrence for trinomial coefficients:
$\binom{P+1}{p_1, p_2, p_3} = \binom{P}{p_1-1, p_2, p_3} + \binom{P}{p_1, p_2-1, p_3} +
\binom{P}{p_1, p_2, p_3-1}$ whenever $p_1 + p_2 + p_3 = P + 1$. -/
theorem intTrinomial_succ (P : ℕ) (p₁ p₂ p₃ : ℤ) (hsum : p₁ + p₂ + p₃ = (P + 1 : ℕ)) :
    intTrinomial (P + 1) p₁ p₂ p₃ =
      intTrinomial P (p₁ - 1) p₂ p₃ +
      intTrinomial P p₁ (p₂ - 1) p₃ +
      intTrinomial P p₁ p₂ (p₃ - 1) := by
  by_cases hnn : 0 ≤ p₁ ∧ 0 ≤ p₂ ∧ 0 ≤ p₃
  · obtain ⟨hp₁, hp₂, hp₃⟩ := hnn
    lift p₁ to ℕ using hp₁
    lift p₂ to ℕ using hp₂
    lift p₃ to ℕ using hp₃
    have hnat : p₁ + p₂ + p₃ = P + 1 := by omega
    rw [intTrinomial_natCast hnat]
    have hclear :
        Nat.trinomial (P + 1) p₁ p₂ * (p₁ ! * p₂ ! * p₃ !) =
          (intTrinomial P ((p₁ : ℤ) - 1) p₂ p₃ +
            intTrinomial P p₁ ((p₂ : ℤ) - 1) p₃ +
            intTrinomial P p₁ p₂ ((p₃ : ℤ) - 1)) * (p₁ ! * p₂ ! * p₃ !) := by
      have hlhs : Nat.trinomial (P + 1) p₁ p₂ * (p₁ ! * p₂ ! * p₃ !) = (P + 1)! := by
        have hsub : P + 1 - p₁ - p₂ = p₃ := by omega
        have hmul := Nat.trinomial_mul_factorial_eq_factorial (show p₁ + p₂ ≤ P + 1 by omega)
        rw [hsub] at hmul
        calc Nat.trinomial (P + 1) p₁ p₂ * (p₁ ! * p₂ ! * p₃ !)
            = Nat.trinomial (P + 1) p₁ p₂ * p₁ ! * p₂ ! * p₃ ! := by ring
          _ = (P + 1)! := hmul
      have ht1 : intTrinomial P ((p₁ : ℤ) - 1) p₂ p₃ * (p₁ ! * p₂ ! * p₃ !) = p₁ * P ! := by
        cases p₁ with
        | zero => simp
        | succ a =>
          have ha : a + p₂ + p₃ = P := by omega
          rw [show ((a + 1 : ℕ) : ℤ) - 1 = (a : ℤ) by omega, intTrinomial_natCast ha]
          have hmul := Nat.trinomial_mul_factorial_eq_factorial (show a + p₂ ≤ P by omega)
          have hP : P - a - p₂ = p₃ := by omega
          rw [hP] at hmul
          rw [Nat.factorial_succ (n := a)]
          calc Nat.trinomial P a p₂ * ((a + 1) * a ! * p₂ ! * p₃ !)
              = (a + 1) * (Nat.trinomial P a p₂ * a ! * p₂ ! * p₃ !) := by ring
            _ = (a + 1) * P ! := by rw [hmul]
      have ht2 : intTrinomial P (p₁ : ℤ) ((p₂ : ℤ) - 1) p₃ * (p₁ ! * p₂ ! * p₃ !) = p₂ * P ! := by
        cases p₂ with
        | zero => simp
        | succ b =>
          have hb : p₁ + b + p₃ = P := by omega
          rw [show ((b + 1 : ℕ) : ℤ) - 1 = (b : ℤ) by omega, intTrinomial_natCast hb]
          have hmul := Nat.trinomial_mul_factorial_eq_factorial (show p₁ + b ≤ P by omega)
          have hP : P - p₁ - b = p₃ := by omega
          rw [hP] at hmul
          rw [Nat.factorial_succ (n := b)]
          calc Nat.trinomial P p₁ b * (p₁ ! * ((b + 1) * b !) * p₃ !)
              = (b + 1) * (Nat.trinomial P p₁ b * p₁ ! * b ! * p₃ !) := by ring
            _ = (b + 1) * P ! := by rw [hmul]
      have ht3 : intTrinomial P (p₁ : ℤ) p₂ ((p₃ : ℤ) - 1) * (p₁ ! * p₂ ! * p₃ !) = p₃ * P ! := by
        cases p₃ with
        | zero => simp
        | succ c =>
          have hc : p₁ + p₂ + c = P := by omega
          rw [show ((c + 1 : ℕ) : ℤ) - 1 = (c : ℤ) by omega, intTrinomial_natCast hc]
          have hmul := Nat.trinomial_mul_factorial_eq_factorial (show p₁ + p₂ ≤ P by omega)
          have hP : P - p₁ - p₂ = c := by omega
          rw [hP] at hmul
          rw [Nat.factorial_succ (n := c)]
          calc Nat.trinomial P p₁ p₂ * (p₁ ! * p₂ ! * ((c + 1) * c !))
              = (c + 1) * (Nat.trinomial P p₁ p₂ * p₁ ! * p₂ ! * c !) := by ring
            _ = (c + 1) * P ! := by rw [hmul]
      rw [hlhs, add_mul, add_mul, ht1, ht2, ht3, ← add_mul, ← add_mul, hnat, Nat.factorial_succ]
    have hpos : 0 < p₁ ! * p₂ ! * p₃ ! := by positivity
    exact Nat.eq_of_mul_eq_mul_right hpos hclear
  · have h1 : intTrinomial (P + 1) p₁ p₂ p₃ = 0 := by
      rw [intTrinomial_def, ite_eq_right (by omega)]
    have h2 : intTrinomial P (p₁ - 1) p₂ p₃ = 0 := by
      rw [intTrinomial_def, ite_eq_right (by omega)]
    have h3 : intTrinomial P p₁ (p₂ - 1) p₃ = 0 := by
      rw [intTrinomial_def, ite_eq_right (by omega)]
    have h4 : intTrinomial P p₁ p₂ (p₃ - 1) = 0 := by
      rw [intTrinomial_def, ite_eq_right (by omega)]
    rw [h1, h2, h3, h4]

/-- Three-step iteration of the trinomial Pascal recurrence (Section 2.1, lines 259–264):
for any `P : ℕ` and `p₁ + p₂ + p₃ = P + 3`, $\binom{P+3}{p_1, p_2, p_3}$ expands as the sum over
all 27 triples of steps in `{0, 1, 2}^3` grouped by `(3, 0, 0)`, `(2, 1, 0)` (with multiplicity 3),
and `(1, 1, 1)` (with multiplicity 6). -/
theorem intTrinomial_add_three (P : ℕ) (p₁ p₂ p₃ : ℤ) (hsum : p₁ + p₂ + p₃ = (P + 3 : ℕ)) :
    intTrinomial (P + 3) p₁ p₂ p₃ =
      (intTrinomial P (p₁ - 3) p₂ p₃ +
       intTrinomial P p₁ (p₂ - 3) p₃ +
       intTrinomial P p₁ p₂ (p₃ - 3)) +
      3 * (intTrinomial P (p₁ - 2) (p₂ - 1) p₃ +
           intTrinomial P (p₁ - 2) p₂ (p₃ - 1) +
           intTrinomial P (p₁ - 1) (p₂ - 2) p₃ +
           intTrinomial P p₁ (p₂ - 2) (p₃ - 1) +
           intTrinomial P (p₁ - 1) p₂ (p₃ - 2) +
           intTrinomial P p₁ (p₂ - 1) (p₃ - 2)) +
      6 * intTrinomial P (p₁ - 1) (p₂ - 1) (p₃ - 1) := by
  have hs3 : p₁ + p₂ + p₃ = ((P + 2) + 1 : ℕ) := by omega
  rw [intTrinomial_succ (P + 2) p₁ p₂ p₃ hs3]
  rw [intTrinomial_succ (P + 1) (p₁ - 1) p₂ p₃ (by omega)]
  rw [intTrinomial_succ (P + 1) p₁ (p₂ - 1) p₃ (by omega)]
  rw [intTrinomial_succ (P + 1) p₁ p₂ (p₃ - 1) (by omega)]
  rw [intTrinomial_succ P (p₁ - 1 - 1) p₂ p₃ (by omega)]
  rw [intTrinomial_succ P (p₁ - 1) (p₂ - 1) p₃ (by omega)]
  rw [intTrinomial_succ P (p₁ - 1) p₂ (p₃ - 1) (by omega)]
  rw [intTrinomial_succ P p₁ (p₂ - 1 - 1) p₃ (by omega)]
  rw [intTrinomial_succ P p₁ (p₂ - 1) (p₃ - 1) (by omega)]
  rw [intTrinomial_succ P p₁ p₂ (p₃ - 1 - 1) (by omega)]
  rw [show p₁ - 1 - 1 - 1 = p₁ - 3 by omega,
      show p₁ - 1 - 1 = p₁ - 2 by omega,
      show p₂ - 1 - 1 - 1 = p₂ - 3 by omega,
      show p₂ - 1 - 1 = p₂ - 2 by omega,
      show p₃ - 1 - 1 - 1 = p₃ - 3 by omega,
      show p₃ - 1 - 1 = p₃ - 2 by omega]
  ring

private lemma sum_finAntidiagonal_perm (M : ℕ) (σ : Equiv.Perm (Fin 3))
    (g : (Fin 3 → ℕ) → ℕ) :
    (∑ k ∈ Finset.finAntidiagonal 3 M, g (fun i ↦ k (σ i))) =
      ∑ k ∈ Finset.finAntidiagonal 3 M, g k := by
  refine Finset.sum_bij (fun k _ i ↦ k (σ i)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_finAntidiagonal] at hk ⊢
    rw [Equiv.sum_comp σ k, hk]
  · intro k₁ _ k₂ _ h
    ext i
    simpa using congrFun h (σ.symm i)
  · intro k hk
    rw [Finset.mem_finAntidiagonal] at hk
    refine ⟨fun i ↦ k (σ.symm i), Finset.mem_finAntidiagonal.mpr ?_, ?_⟩
    · rw [Equiv.sum_comp σ.symm k, hk]
    · ext i; simp
  · intro _ _; rfl

private lemma sum_finAntidiagonal_reindex (M : ℕ) (i0 i1 i2 : Fin 3)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) (g : ℕ → ℕ → ℕ → ℕ) :
    (∑ k ∈ Finset.finAntidiagonal 3 M, g (k i0) (k i1) (k i2)) =
      ∑ k ∈ Finset.finAntidiagonal 3 M, g (k 0) (k 1) (k 2) := by
  let σfun : Fin 3 → Fin 3 := ![i0, i1, i2]
  have hinj : Function.Injective σfun := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h01
    · exact absurd hab h02
    · exact absurd hab.symm h01
    · rfl
    · exact absurd hab h12
    · exact absurd hab.symm h02
    · exact absurd hab.symm h12
    · rfl
  let σ : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective σfun ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  have hσ0 : σ 0 = i0 := rfl
  have hσ1 : σ 1 = i1 := rfl
  have hσ2 : σ 2 = i2 := rfl
  have hrew :
      (∑ k ∈ Finset.finAntidiagonal 3 M, g (k i0) (k i1) (k i2)) =
        ∑ k ∈ Finset.finAntidiagonal 3 M, g (k (σ 0)) (k (σ 1)) (k (σ 2)) := by
    simp only [hσ0, hσ1, hσ2]
  rw [hrew]
  exact sum_finAntidiagonal_perm M σ (fun k ↦ g (k 0) (k 1) (k 2))

/-- Symmetrized three-step expansion (Section 2.1, lines 267–274): for any `M, r, P : ℕ` with
`3 * M + 3 * r = P + 3`, summing $\binom{P+3}{3k_1+r, 3k_2+r, 3k_3+r}$ over `k₁ + k₂ + k₃ = M`
combines the $S_3$-orbits into the `3`, `18`, and `6` terms of lines 269–273. -/
theorem sum_finAntidiagonal_intTrinomial_add_three (M r P : ℕ)
    (hP : 3 * M + 3 * r = P + 3) :
    (∑ k ∈ Finset.finAntidiagonal 3 M,
      intTrinomial (P + 3) (3 * k 0 + r) (3 * k 1 + r) (3 * k 2 + r)) =
    3 * (∑ k ∈ Finset.finAntidiagonal 3 M,
      intTrinomial P (3 * k 0 + r - 3) (3 * k 1 + r) (3 * k 2 + r)) +
    18 * (∑ k ∈ Finset.finAntidiagonal 3 M,
      intTrinomial P (3 * k 0 + r) (3 * k 1 + r - 1) (3 * k 2 + r - 2)) +
    6 * (∑ k ∈ Finset.finAntidiagonal 3 M,
      intTrinomial P (3 * k 0 + r - 1) (3 * k 1 + r - 1) (3 * k 2 + r - 1)) := by
  have hsum_k : ∀ k ∈ Finset.finAntidiagonal 3 M,
      (3 * (k 0 : ℤ) + r) + (3 * k 1 + r) + (3 * k 2 + r) = (P + 3 : ℕ) := by
    intro k hk
    rw [Finset.mem_finAntidiagonal, Fin.sum_univ_three] at hk
    omega
  have hadd :
      (∑ k ∈ Finset.finAntidiagonal 3 M,
        intTrinomial (P + 3) (3 * k 0 + r) (3 * k 1 + r) (3 * k 2 + r)) =
      (∑ k ∈ Finset.finAntidiagonal 3 M,
        (intTrinomial P (3 * k 0 + r - 3) (3 * k 1 + r) (3 * k 2 + r) +
         intTrinomial P (3 * k 0 + r) (3 * k 1 + r - 3) (3 * k 2 + r) +
         intTrinomial P (3 * k 0 + r) (3 * k 1 + r) (3 * k 2 + r - 3))) +
      3 * (∑ k ∈ Finset.finAntidiagonal 3 M,
        (intTrinomial P (3 * k 0 + r - 2) (3 * k 1 + r - 1) (3 * k 2 + r) +
         intTrinomial P (3 * k 0 + r - 2) (3 * k 1 + r) (3 * k 2 + r - 1) +
         intTrinomial P (3 * k 0 + r - 1) (3 * k 1 + r - 2) (3 * k 2 + r) +
         intTrinomial P (3 * k 0 + r) (3 * k 1 + r - 2) (3 * k 2 + r - 1) +
         intTrinomial P (3 * k 0 + r - 1) (3 * k 1 + r) (3 * k 2 + r - 2) +
         intTrinomial P (3 * k 0 + r) (3 * k 1 + r - 1) (3 * k 2 + r - 2))) +
      6 * (∑ k ∈ Finset.finAntidiagonal 3 M,
        intTrinomial P (3 * k 0 + r - 1) (3 * k 1 + r - 1) (3 * k 2 + r - 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact intTrinomial_add_three P (3 * k 0 + r) (3 * k 1 + r) (3 * k 2 + r) (hsum_k k hk)
  rw [hadd]
  let base3 := ∑ k ∈ Finset.finAntidiagonal 3 M,
    intTrinomial P (3 * k 0 + r - 3) (3 * k 1 + r) (3 * k 2 + r)
  let base12 := ∑ k ∈ Finset.finAntidiagonal 3 M,
    intTrinomial P (3 * k 0 + r) (3 * k 1 + r - 1) (3 * k 2 + r - 2)
  have h3_1 :
      (∑ k ∈ Finset.finAntidiagonal 3 M,
        intTrinomial P (3 * k 0 + r) (3 * k 1 + r - 3) (3 * k 2 + r)) = base3 := by
    have hsw : ∀ k : Fin 3 → ℕ,
        intTrinomial P (3 * k 0 + r) (3 * k 1 + r - 3) (3 * k 2 + r) =
          intTrinomial P (3 * k 1 + r - 3) (3 * k 0 + r) (3 * k 2 + r) :=
      fun k ↦ intTrinomial_swap_12 P _ _ _
    simp_rw [hsw]
    exact sum_finAntidiagonal_reindex M 1 0 2 (by decide) (by decide) (by decide)
      (fun a b c ↦ intTrinomial P (3 * a + r - 3) (3 * b + r) (3 * c + r))
  have h3_2 :
      (∑ k ∈ Finset.finAntidiagonal 3 M,
        intTrinomial P (3 * k 0 + r) (3 * k 1 + r) (3 * k 2 + r - 3)) = base3 := by
    have hsw : ∀ k : Fin 3 → ℕ,
        intTrinomial P (3 * k 0 + r) (3 * k 1 + r) (3 * k 2 + r - 3) =
          intTrinomial P (3 * k 2 + r - 3) (3 * k 1 + r) (3 * k 0 + r) :=
      fun k ↦ intTrinomial_swap_13 P _ _ _
    simp_rw [hsw]
    exact sum_finAntidiagonal_reindex M 2 1 0 (by decide) (by decide) (by decide)
      (fun a b c ↦ intTrinomial P (3 * a + r - 3) (3 * b + r) (3 * c + r))
  have h12_1 :
      (∑ k ∈ Finset.finAntidiagonal 3 M,
        intTrinomial P (3 * k 0 + r - 2) (3 * k 1 + r - 1) (3 * k 2 + r)) = base12 := by
    have hsw : ∀ k : Fin 3 → ℕ,
        intTrinomial P (3 * k 0 + r - 2) (3 * k 1 + r - 1) (3 * k 2 + r) =
          intTrinomial P (3 * k 2 + r) (3 * k 1 + r - 1) (3 * k 0 + r - 2) :=
      fun k ↦ intTrinomial_swap_13 P _ _ _
    simp_rw [hsw]
    exact sum_finAntidiagonal_reindex M 2 1 0 (by decide) (by decide) (by decide)
      (fun a b c ↦ intTrinomial P (3 * a + r) (3 * b + r - 1) (3 * c + r - 2))
  have h12_2 :
      (∑ k ∈ Finset.finAntidiagonal 3 M,
        intTrinomial P (3 * k 0 + r - 2) (3 * k 1 + r) (3 * k 2 + r - 1)) = base12 := by
    have hsw : ∀ k : Fin 3 → ℕ,
        intTrinomial P (3 * k 0 + r - 2) (3 * k 1 + r) (3 * k 2 + r - 1) =
          intTrinomial P (3 * k 1 + r) (3 * k 2 + r - 1) (3 * k 0 + r - 2) :=
      fun k ↦ by rw [intTrinomial_swap_12, intTrinomial_swap_23]
    simp_rw [hsw]
    exact sum_finAntidiagonal_reindex M 1 2 0 (by decide) (by decide) (by decide)
      (fun a b c ↦ intTrinomial P (3 * a + r) (3 * b + r - 1) (3 * c + r - 2))
  have h12_3 :
      (∑ k ∈ Finset.finAntidiagonal 3 M,
        intTrinomial P (3 * k 0 + r - 1) (3 * k 1 + r - 2) (3 * k 2 + r)) = base12 := by
    have hsw : ∀ k : Fin 3 → ℕ,
        intTrinomial P (3 * k 0 + r - 1) (3 * k 1 + r - 2) (3 * k 2 + r) =
          intTrinomial P (3 * k 2 + r) (3 * k 0 + r - 1) (3 * k 1 + r - 2) :=
      fun k ↦ by rw [intTrinomial_swap_13, intTrinomial_swap_23]
    simp_rw [hsw]
    exact sum_finAntidiagonal_reindex M 2 0 1 (by decide) (by decide) (by decide)
      (fun a b c ↦ intTrinomial P (3 * a + r) (3 * b + r - 1) (3 * c + r - 2))
  have h12_4 :
      (∑ k ∈ Finset.finAntidiagonal 3 M,
        intTrinomial P (3 * k 0 + r) (3 * k 1 + r - 2) (3 * k 2 + r - 1)) = base12 := by
    have hsw : ∀ k : Fin 3 → ℕ,
        intTrinomial P (3 * k 0 + r) (3 * k 1 + r - 2) (3 * k 2 + r - 1) =
          intTrinomial P (3 * k 0 + r) (3 * k 2 + r - 1) (3 * k 1 + r - 2) :=
      fun k ↦ intTrinomial_swap_23 P _ _ _
    simp_rw [hsw]
    exact sum_finAntidiagonal_reindex M 0 2 1 (by decide) (by decide) (by decide)
      (fun a b c ↦ intTrinomial P (3 * a + r) (3 * b + r - 1) (3 * c + r - 2))
  have h12_5 :
      (∑ k ∈ Finset.finAntidiagonal 3 M,
        intTrinomial P (3 * k 0 + r - 1) (3 * k 1 + r) (3 * k 2 + r - 2)) = base12 := by
    have hsw : ∀ k : Fin 3 → ℕ,
        intTrinomial P (3 * k 0 + r - 1) (3 * k 1 + r) (3 * k 2 + r - 2) =
          intTrinomial P (3 * k 1 + r) (3 * k 0 + r - 1) (3 * k 2 + r - 2) :=
      fun k ↦ intTrinomial_swap_12 P _ _ _
    simp_rw [hsw]
    exact sum_finAntidiagonal_reindex M 1 0 2 (by decide) (by decide) (by decide)
      (fun a b c ↦ intTrinomial P (3 * a + r) (3 * b + r - 1) (3 * c + r - 2))
  simp only [Finset.sum_add_distrib, h3_1, h3_2, h12_1, h12_2, h12_3, h12_4, h12_5]
  dsimp [base3, base12]
  ring

end

end Papers.arxiv_2512_22362
