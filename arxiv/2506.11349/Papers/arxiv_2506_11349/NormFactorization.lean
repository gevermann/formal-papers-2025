module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Vega, Félix Hernández, "The
   Complete Weight Distribution of a Family of Irreducible Cyclic Codes of Dimension Two",
   arXiv:2506.11349, https://arxiv.org/abs/2506.11349, DOI:
   https://doi.org/10.1109/tit.2025.3639204. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Quadratic Irreducibility Criteria and Factorization of $X^{q+1} - c$

Irreducibility criteria for monic quadratic polynomials over a finite field $\mathbb{F}_q$ and
the explicit complete factorization into monic irreducibles of $X^{q+1} - c$ for every
$c \in \mathbb{F}_q^*$:

1. Index sets `Papers.arxiv_2506_11349.evenRedSet`, `Papers.arxiv_2506_11349.evenIrredSet`,
   `Papers.arxiv_2506_11349.oddRedSetZero`, `Papers.arxiv_2506_11349.oddIrredSetZero`,
   `Papers.arxiv_2506_11349.oddRedSetOne`, and `Papers.arxiv_2506_11349.oddIrredSetOne`
   partitioning $\{0, \dots, q - 2\}$ (for $q$ even) and $\{0, \dots, (q - 3)/2\}$ (for $q$ odd),
   together with their exact cardinalities.
2. Irreducibility criteria for $X^2 \pm \alpha^i X + \alpha^v$ in terms of membership in
   `evenIrredSet`, `oddIrredSetZero`, and `oddIrredSetOne`, scaling invariance under
   $(i, v) \mapsto (i + j, 2j + v)$, and classification of all monic irreducible quadratics with
   nonzero linear term.
3. Auxiliary factor polynomials `Papers.arxiv_2506_11349.deltaOdd`,
   `Papers.arxiv_2506_11349.etaPoly`, and `Papers.arxiv_2506_11349.muPoly`, and the complete
   factorization of $X^{q+1} - c$ into monic irreducibles over $\mathbb{F}_q$ for both even and
   odd $q$.

## Main declarations

* `Papers.arxiv_2506_11349.evenRedSet`, `Papers.arxiv_2506_11349.evenIrredSet`,
  `Papers.arxiv_2506_11349.oddRedSetZero`, `Papers.arxiv_2506_11349.oddIrredSetZero`,
  `Papers.arxiv_2506_11349.oddRedSetOne`, `Papers.arxiv_2506_11349.oddIrredSetOne`.
* `Papers.arxiv_2506_11349.irreducible_quad_even_iff`,
  `Papers.arxiv_2506_11349.irreducible_quad_odd_zero_iff`,
  `Papers.arxiv_2506_11349.irreducible_quad_odd_one_iff`,
  `Papers.arxiv_2506_11349.irreducible_quad_alpha_shift_iff`.
* `Papers.arxiv_2506_11349.deltaOdd`, `Papers.arxiv_2506_11349.etaPoly`,
  `Papers.arxiv_2506_11349.muPoly`.
* `Papers.arxiv_2506_11349.factorization_X_pow_card_add_one_add_alpha_pow_even`,
  `Papers.arxiv_2506_11349.irreducible_factors_even`,
  `Papers.arxiv_2506_11349.factorization_X_pow_card_add_one_sub_alpha_pow_odd`,
  `Papers.arxiv_2506_11349.irreducible_factors_odd`.

## Source correspondence

* `GVegaIEEE25.tex`:
  - Section IV-A (`\label{seccuatro}`, lines 235–255): index sets $R, I$ for $q$ even and
    $R_0, I_0, R_1, I_1$ for $q$ odd, and quadratic irreducibility criteria.
  - Section IV-B (`\label{seccuatro}`, lines 257–315): $\delta$, $\eta_v^{(2j+v)}(x)$,
    $\mu_w^{(l)}(x)$, Theorem 2 (`\label{MiClas1}`, equations `\label{eq1Teo1}` and
    `\label{eq2Teo1}`), special cases, and
    classification of monic irreducible quadratics with nonzero linear coefficient.
-/

namespace Papers.arxiv_2506_11349

open Polynomial

public section

/-! ### Reducible and irreducible quadratic index sets -/

/-- For even `q`, the reducible quadratic exponent set `R ⊆ {0, …, q - 2}` consisting of `i` such
that `α ^ i = α ^ (k + 1) + α ^ (q - 1 - k)` for some `0 ≤ k < q / 2 - 1`. -/
@[expose]
def evenRedSet {F : Type*} [Semiring F] [DecidableEq F] (α : F) (q : ℕ) : Finset ℕ :=
  (Finset.range (q - 1)).filter fun i ↦
    ∃ k < q / 2 - 1, α ^ i = α ^ (k + 1) + α ^ (q - 1 - k)

theorem evenRedSet_def {F : Type*} [Semiring F] [DecidableEq F] (α : F) (q : ℕ) :
    evenRedSet α q = (Finset.range (q - 1)).filter fun i ↦
      ∃ k < q / 2 - 1, α ^ i = α ^ (k + 1) + α ^ (q - 1 - k) :=
  rfl

@[simp]
theorem mem_evenRedSet {F : Type*} [Semiring F] [DecidableEq F] {α : F} {q i : ℕ} :
    i ∈ evenRedSet α q ↔
      i < q - 1 ∧ ∃ k < q / 2 - 1, α ^ i = α ^ (k + 1) + α ^ (q - 1 - k) := by
  simp [evenRedSet]

/-- For even `q`, the irreducible quadratic exponent set `I = {0, …, q - 2} \ R`. -/
@[expose]
def evenIrredSet {F : Type*} [Semiring F] [DecidableEq F] (α : F) (q : ℕ) : Finset ℕ :=
  Finset.range (q - 1) \ evenRedSet α q

theorem evenIrredSet_def {F : Type*} [Semiring F] [DecidableEq F] (α : F) (q : ℕ) :
    evenIrredSet α q = Finset.range (q - 1) \ evenRedSet α q :=
  rfl

@[simp]
theorem mem_evenIrredSet {F : Type*} [Semiring F] [DecidableEq F] {α : F} {q i : ℕ} :
    i ∈ evenIrredSet α q ↔ i < q - 1 ∧ i ∉ evenRedSet α q := by
  simp [evenIrredSet]

/-- For odd `q`, the reducible quadratic exponent set `R₀ ⊆ {0, …, (q - 3) / 2}` for constant
term `1`, consisting of remainders `m % ((q - 1) / 2)` where
`α ^ m = α ^ k + α ^ (q - 1 - k)` for some `0 ≤ k < ⌈(q - 1) / 4⌉`. -/
@[expose]
def oddRedSetZero {F : Type*} [Semiring F] [DecidableEq F] (α : F) (q : ℕ) : Finset ℕ :=
  (Finset.range ((q - 1) / 2)).filter fun i ↦
    ∃ k < (q - 1 + 3) / 4, ∃ m < q - 1,
      α ^ m = α ^ k + α ^ (q - 1 - k) ∧ m % ((q - 1) / 2) = i

theorem oddRedSetZero_def {F : Type*} [Semiring F] [DecidableEq F] (α : F) (q : ℕ) :
    oddRedSetZero α q = (Finset.range ((q - 1) / 2)).filter fun i ↦
      ∃ k < (q - 1 + 3) / 4, ∃ m < q - 1,
        α ^ m = α ^ k + α ^ (q - 1 - k) ∧ m % ((q - 1) / 2) = i :=
  rfl

@[simp]
theorem mem_oddRedSetZero {F : Type*} [Semiring F] [DecidableEq F] {α : F} {q i : ℕ} :
    i ∈ oddRedSetZero α q ↔
      i < (q - 1) / 2 ∧ ∃ k < (q - 1 + 3) / 4, ∃ m < q - 1,
        α ^ m = α ^ k + α ^ (q - 1 - k) ∧ m % ((q - 1) / 2) = i := by
  simp [oddRedSetZero]

/-- For odd `q`, the irreducible quadratic exponent set `I₀ = {0, …, (q - 3) / 2} \ R₀` for
constant term `1`. -/
@[expose]
def oddIrredSetZero {F : Type*} [Semiring F] [DecidableEq F] (α : F) (q : ℕ) : Finset ℕ :=
  Finset.range ((q - 1) / 2) \ oddRedSetZero α q

theorem oddIrredSetZero_def {F : Type*} [Semiring F] [DecidableEq F] (α : F) (q : ℕ) :
    oddIrredSetZero α q = Finset.range ((q - 1) / 2) \ oddRedSetZero α q :=
  rfl

@[simp]
theorem mem_oddIrredSetZero {F : Type*} [Semiring F] [DecidableEq F] {α : F} {q i : ℕ} :
    i ∈ oddIrredSetZero α q ↔ i < (q - 1) / 2 ∧ i ∉ oddRedSetZero α q := by
  simp [oddIrredSetZero]

/-- For odd `q`, the reducible quadratic exponent set `R₁ ⊆ {0, …, (q - 3) / 2}` for constant
term `α`, consisting of remainders `m % ((q - 1) / 2)` where
`α ^ m = α ^ (k + 1) + α ^ (q - 1 - k)` for some `0 ≤ k < ⌊(q - 1) / 4⌋`. -/
@[expose]
def oddRedSetOne {F : Type*} [Semiring F] [DecidableEq F] (α : F) (q : ℕ) : Finset ℕ :=
  (Finset.range ((q - 1) / 2)).filter fun i ↦
    ∃ k < (q - 1) / 4, ∃ m < q - 1,
      α ^ m = α ^ (k + 1) + α ^ (q - 1 - k) ∧ m % ((q - 1) / 2) = i

theorem oddRedSetOne_def {F : Type*} [Semiring F] [DecidableEq F] (α : F) (q : ℕ) :
    oddRedSetOne α q = (Finset.range ((q - 1) / 2)).filter fun i ↦
      ∃ k < (q - 1) / 4, ∃ m < q - 1,
        α ^ m = α ^ (k + 1) + α ^ (q - 1 - k) ∧ m % ((q - 1) / 2) = i :=
  rfl

@[simp]
theorem mem_oddRedSetOne {F : Type*} [Semiring F] [DecidableEq F] {α : F} {q i : ℕ} :
    i ∈ oddRedSetOne α q ↔
      i < (q - 1) / 2 ∧ ∃ k < (q - 1) / 4, ∃ m < q - 1,
        α ^ m = α ^ (k + 1) + α ^ (q - 1 - k) ∧ m % ((q - 1) / 2) = i := by
  simp [oddRedSetOne]

/-- For odd `q`, the irreducible quadratic exponent set `I₁ = {0, …, (q - 3) / 2} \ R₁` for
constant term `α`. -/
@[expose]
def oddIrredSetOne {F : Type*} [Semiring F] [DecidableEq F] (α : F) (q : ℕ) : Finset ℕ :=
  Finset.range ((q - 1) / 2) \ oddRedSetOne α q

theorem oddIrredSetOne_def {F : Type*} [Semiring F] [DecidableEq F] (α : F) (q : ℕ) :
    oddIrredSetOne α q = Finset.range ((q - 1) / 2) \ oddRedSetOne α q :=
  rfl

@[simp]
theorem mem_oddIrredSetOne {F : Type*} [Semiring F] [DecidableEq F] {α : F} {q i : ℕ} :
    i ∈ oddIrredSetOne α q ↔ i < (q - 1) / 2 ∧ i ∉ oddRedSetOne α q := by
  simp [oddIrredSetOne]

/-! ### Auxiliary factor polynomials -/

/-- Parity indicator `δ ∈ {0, 1}` for odd `q`: `δ = 1` if `q ≡ 3 (mod 4)` and `0` otherwise. -/
@[expose]
def deltaOdd (q : ℕ) : ℕ :=
  if q % 4 = 3 then 1 else 0

theorem deltaOdd_def (q : ℕ) : deltaOdd q = if q % 4 = 3 then 1 else 0 :=
  rfl

@[simp]
theorem deltaOdd_of_mod_four_eq_three {q : ℕ} (hq : q % 4 = 3) : deltaOdd q = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hq h

@[simp]
theorem deltaOdd_of_mod_four_ne_three {q : ℕ} (hq : q % 4 ≠ 3) : deltaOdd q = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hq

/-- The linear-pair factor polynomial `η_v^{(2j+v)}(X)` equal to `(X + α^j)(X - α^j)` when `v = 0`
and `1` otherwise. -/
@[expose] noncomputable def etaPoly {F : Type*} [Ring F] (α : F) (v j : ℕ) : F[X] :=
  if v = 0 then (X + C (α ^ j)) * (X - C (α ^ j)) else 1

theorem etaPoly_def {F : Type*} [Ring F] (α : F) (v j : ℕ) :
    etaPoly α v j = if v = 0 then (X + C (α ^ j)) * (X - C (α ^ j)) else 1 := rfl

@[simp] theorem etaPoly_zero {F : Type*} [Ring F] (α : F) (j : ℕ) :
    etaPoly α 0 j = (X + C (α ^ j)) * (X - C (α ^ j)) := rfl

@[simp] theorem etaPoly_of_ne_zero {F : Type*} [Ring F] (α : F) {v : ℕ} (hv : v ≠ 0) (j : ℕ) :
    etaPoly α v j = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hv

/-- The pure-quadratic factor polynomial `μ_w^{(l)}(X)` equal to `X^2 + α^l` when `w = 1` and `1`
otherwise. -/
@[expose] noncomputable def muPoly {F : Type*} [Semiring F] (α : F) (w l : ℕ) : F[X] :=
  if w = 1 then X ^ 2 + C (α ^ l) else 1

theorem muPoly_def {F : Type*} [Semiring F] (α : F) (w l : ℕ) :
    muPoly α w l = if w = 1 then X ^ 2 + C (α ^ l) else 1 := rfl

@[simp] theorem muPoly_one {F : Type*} [Semiring F] (α : F) (l : ℕ) :
    muPoly α 1 l = X ^ 2 + C (α ^ l) := rfl

@[simp] theorem muPoly_of_ne_one {F : Type*} [Semiring F] (α : F) {w : ℕ} (hw : w ≠ 1) (l : ℕ) :
    muPoly α w l = 1 := ite_eq_right_iff.mpr fun h ↦ absurd h hw

/-! ### Private field, primitive-root, and polynomial helpers -/

private lemma card_sub_one_pos {F : Type*} [Field F] [Fintype F] : 0 < Fintype.card F - 1 :=
  Nat.sub_pos_of_lt Fintype.one_lt_card

private lemma neZero_card_sub_one {F : Type*} [Field F] [Fintype F] : NeZero (Fintype.card F - 1) :=
  ⟨Nat.ne_of_gt card_sub_one_pos⟩

private lemma two_mul_half_sub_one {F : Type*} [Fintype F] (hq : Odd (Fintype.card F)) :
    2 * ((Fintype.card F - 1) / 2) = Fintype.card F - 1 :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.Odd.sub_odd hq odd_one))

private lemma half_sub_one_pos {F : Type*} [Field F] [Fintype F] (hq : Odd (Fintype.card F)) :
    0 < (Fintype.card F - 1) / 2 := by
  have := two_mul_half_sub_one hq; have := card_sub_one_pos (F := F); omega

private lemma charP_two_of_even_card {F : Type*} [Field F] [Fintype F]
    (hq : Even (Fintype.card F)) : CharP F 2 := by
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hdvd : 2 ∣ ringChar F ^ (n : ℕ) := hcard ▸ even_iff_two_dvd.mp hq
  have h2 : 2 ∣ ringChar F := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
  exact ringChar.of_eq ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2).symm

private lemma two_ne_zero_of_odd_card {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) : (2 : F) ≠ 0 := by
  intro h2
  have : CharP F 2 := ⟨fun n ↦ ⟨fun hn ↦ by
    obtain ⟨k, hk⟩ := (Nat.even_or_odd n).resolve_right fun ⟨k, hk⟩ ↦ by
      rw [hk, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : F) = 0 by exact_mod_cast h2] at hn
      simp at hn
    exact ⟨k, hk.trans (two_mul k).symm⟩, fun ⟨k, hk⟩ ↦ by
    rw [hk, Nat.cast_mul, show ((2 : ℕ) : F) = 0 by exact_mod_cast h2, zero_mul]⟩⟩
  obtain ⟨n, -, hcard⟩ := FiniteField.card F 2
  exact Nat.not_even_iff_odd.mpr hq (hcard ▸ even_iff_two_dvd.mpr (dvd_pow_self 2 n.ne_zero))

private lemma alpha_ne_zero {F : Type*} [Field F] [Fintype F] {α : F}
    (hα : IsPrimitiveRoot α (Fintype.card F - 1)) : α ≠ 0 := by
  have := neZero_card_sub_one (F := F); exact hα.ne_zero (NeZero.ne _)

private lemma exists_alpha_pow_eq {F : Type*} [Field F] [Fintype F] {α : F}
    (hα : IsPrimitiveRoot α (Fintype.card F - 1)) {x : F} (hx : x ≠ 0) :
    ∃ i < Fintype.card F - 1, α ^ i = x := by
  have := neZero_card_sub_one (F := F)
  exact hα.eq_pow_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one x hx)

private lemma alpha_pow_mod {F : Type*} [Field F] [Fintype F] {α : F}
    (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (n : ℕ) :
    α ^ (n % (Fintype.card F - 1)) = α ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n (Fintype.card F - 1), pow_add, pow_mul, hα.pow_eq_one]
  simp

private lemma alpha_pow_eq_iff_mod {F : Type*} [Field F] [Fintype F] {α : F}
    (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (a b : ℕ) :
    α ^ a = α ^ b ↔ a % (Fintype.card F - 1) = b % (Fintype.card F - 1) := by
  have hpos := card_sub_one_pos (F := F)
  rw [← alpha_pow_mod hα a, ← alpha_pow_mod hα b]
  exact ⟨fun h ↦ hα.pow_inj (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) h, fun h ↦ by rw [h]⟩

private lemma alpha_pow_half_eq_neg_one {F : Type*} [Field F] [Fintype F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    α ^ ((Fintype.card F - 1) / 2) = -1 := by
  set q := Fintype.card F
  have h2 : 2 * ((q - 1) / 2) = q - 1 :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.Odd.sub_odd hq odd_one))
  have hsq : (α ^ ((q - 1) / 2)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, h2]; exact hα.pow_eq_one
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exfalso
    have hlt : (q - 1) / 2 < q - 1 := by have := card_sub_one_pos (F := F); omega
    have heq : (q - 1) / 2 = 0 := hα.pow_inj hlt card_sub_one_pos (h1.trans (pow_zero α).symm)
    have : 2 ≤ q := Fintype.one_lt_card; omega
  · exact hm1

private lemma neg_alpha_pow_eq_odd {F : Type*} [Field F] [Fintype F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (m : ℕ) :
    -(α ^ m) = α ^ (m + (Fintype.card F - 1) / 2) := by
  rw [pow_add, alpha_pow_half_eq_neg_one hq hα]; ring

private lemma mod_half_eq_iff_pow_eq_or_neg {F : Type*} [Field F] [Fintype F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1))
    {i : ℕ} (hi : i < (Fintype.card F - 1) / 2) (m : ℕ) :
    m % ((Fintype.card F - 1) / 2) = i ↔ α ^ m = α ^ i ∨ α ^ m = -(α ^ i) := by
  have h2 := two_mul_half_sub_one hq
  have hhpos := half_sub_one_pos hq
  rw [neg_alpha_pow_eq_odd hq hα i, alpha_pow_eq_iff_mod hα m i,
    alpha_pow_eq_iff_mod hα m (i + (Fintype.card F - 1) / 2)]
  generalize hq_def : Fintype.card F = q at h2 hhpos hi ⊢
  generalize hh_def : (q - 1) / 2 = h at h2 hhpos hi ⊢
  rw [Nat.mod_eq_of_lt (show i < q - 1 by omega), Nat.mod_eq_of_lt (show i + h < q - 1 by omega),
    ← Nat.mod_mod_of_dvd m (show h ∣ q - 1 from ⟨2, by omega⟩)]
  have hlt := Nat.mod_lt m (show 0 < q - 1 by omega)
  by_cases hlt_h : m % (q - 1) < h
  · rw [Nat.mod_eq_of_lt hlt_h]; omega
  · have hsub : m % (q - 1) - h < h := by omega
    rw [Nat.mod_eq_sub_mod (by omega : h ≤ m % (q - 1)), Nat.mod_eq_of_lt hsub]; omega

private lemma degree_C_mul_X_add_C_lt_two {F : Type*} [Field F] (b c : F) :
    (C b * X + C c : F[X]).degree < 2 := by
  have h1 : (C b * X : F[X]).degree < 2 :=
    lt_of_le_of_lt ((degree_mul_le _ _).trans (add_le_add degree_C_le degree_X_le)) (by decide)
  exact (degree_add_le _ _).trans_lt (max_lt h1 (lt_of_le_of_lt degree_C_le (by decide)))

private lemma monic_quad (F : Type*) [Field F] (b c : F) :
    (X ^ 2 + C b * X + C c : F[X]).Monic := by
  rw [show (X ^ 2 + C b * X + C c : F[X]) = X ^ 2 + (C b * X + C c) by ring]
  exact (monic_X_pow 2).add_of_left
    ((degree_X_pow (R := F) 2).symm ▸ degree_C_mul_X_add_C_lt_two b c)

private lemma natDegree_quad (F : Type*) [Field F] (b c : F) :
    (X ^ 2 + C b * X + C c : F[X]).natDegree = 2 := by
  have hdeg : (X ^ 2 + C b * X + C c : F[X]).degree = 2 := by
    rw [show (X ^ 2 + C b * X + C c : F[X]) = X ^ 2 + (C b * X + C c) by ring,
      degree_add_eq_left_of_degree_lt]
    · exact degree_X_pow 2
    · rw [degree_X_pow 2]; exact degree_C_mul_X_add_C_lt_two b c
  exact natDegree_eq_of_degree_eq_some hdeg

private lemma irreducible_quad_iff_not_exists_root {F : Type*} [Field F] (b c : F) :
    Irreducible (X ^ 2 + C b * X + C c : F[X]) ↔ ¬ ∃ r : F, r ^ 2 + b * r + c = 0 := by
  have hmon := monic_quad F b c
  have hdeg := natDegree_quad F b c
  rw [hmon.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  simp [mem_roots hmon.ne_zero, IsRoot]

private lemma quad_eq_mul_of_root {F : Type*} [CommRing F] {b c r : F}
    (hr : r ^ 2 + b * r + c = 0) :
    (X ^ 2 + C b * X + C c : F[X]) = (X - C r) * (X - C (-b - r)) := by
  have hid : (X - C r) * (X - C (-b - r)) =
      X ^ 2 + C b * X + C c - C (r ^ 2 + b * r + c) := by
    simp only [sub_eq_add_neg, map_add, map_neg, map_mul, map_pow]; ring
  rw [hid, hr, map_zero, sub_zero]

/-! ### Quadratic irreducibility criteria and scaling invariance -/

/-- Negating the linear coefficient preserves irreducibility of a monic quadratic polynomial. -/
theorem irreducible_quad_neg_linear_iff {F : Type*} [Field F] (b c : F) :
    Irreducible (X ^ 2 + C b * X + C c : F[X]) ↔ Irreducible (X ^ 2 - C b * X + C c : F[X]) := by
  rw [show (X ^ 2 - C b * X + C c : F[X]) = X ^ 2 + C (-b) * X + C c by simp [sub_eq_add_neg],
    irreducible_quad_iff_not_exists_root, irreducible_quad_iff_not_exists_root]
  constructor <;> intro h ⟨r, hr⟩ <;> exact h ⟨-r, by linear_combination hr⟩

/-- Scaling the variable by a nonzero element `u` preserves irreducibility of a monic quadratic
polynomial. -/
theorem irreducible_quad_shift_iff {F : Type*} [Field F] {u : F} (hu : u ≠ 0) (b c : F) :
    Irreducible (X ^ 2 + C b * X + C c : F[X]) ↔
      Irreducible (X ^ 2 + C (b * u) * X + C (c * u ^ 2) : F[X]) := by
  rw [irreducible_quad_iff_not_exists_root, irreducible_quad_iff_not_exists_root]
  constructor <;> intro h ⟨r, hr⟩ <;> apply h
  · refine ⟨r / u, ?_⟩
    have hdiv : (r / u) ^ 2 + b * (r / u) + c = (r ^ 2 + b * u * r + c * u ^ 2) / u ^ 2 := by
      field_simp [hu]
    rw [hdiv, hr, zero_div]
  · exact ⟨r * u, by linear_combination u ^ 2 * hr⟩

/-- Shift invariance of irreducibility for `X^2 + α^i X + α^v` under `(i, v) ↦ (i + j, 2j + v)`. -/
theorem irreducible_quad_alpha_shift_iff {F : Type*} [Field F] [Fintype F] {α : F}
    (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (i j v : ℕ) :
    Irreducible (X ^ 2 + C (α ^ i) * X + C (α ^ v) : F[X]) ↔
      Irreducible (X ^ 2 + C (α ^ (i + j)) * X + C (α ^ (2 * j + v)) : F[X]) := by
  rw [pow_add α i j, show α ^ (2 * j + v) = α ^ v * (α ^ j) ^ 2 by
    rw [pow_add, ← pow_mul, mul_comm 2 j, pow_mul, mul_comm]]
  exact irreducible_quad_shift_iff (pow_ne_zero j (alpha_ne_zero hα)) (α ^ i) (α ^ v)

/-- Shift invariance of irreducibility for `X^2 - α^i X + α^v` under `(i, v) ↦ (i + j, 2j + v)`. -/
theorem irreducible_quad_alpha_sub_shift_iff {F : Type*} [Field F] [Fintype F] {α : F}
    (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (i j v : ℕ) :
    Irreducible (X ^ 2 - C (α ^ i) * X + C (α ^ v) : F[X]) ↔
      Irreducible (X ^ 2 - C (α ^ (i + j)) * X + C (α ^ (2 * j + v)) : F[X]) := by
  rw [← irreducible_quad_neg_linear_iff, ← irreducible_quad_neg_linear_iff]
  exact irreducible_quad_alpha_shift_iff hα i j v

/-- For even `q` and `0 ≤ i < q - 1`, `X^2 + α^i X + α` is reducible over `𝔽_q` if and only if
`i ∈ R`. -/
theorem not_irreducible_quad_even_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Even (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1))
    {i : ℕ} (hi : i < Fintype.card F - 1) :
    ¬ Irreducible (X ^ 2 + C (α ^ i) * X + C α : F[X]) ↔
      i ∈ evenRedSet α (Fintype.card F) := by
  have hchar : CharP F 2 := charP_two_of_even_card hq
  have h2q : 2 * (Fintype.card F / 2) = Fintype.card F :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp hq)
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [irreducible_quad_iff_not_exists_root, not_not, mem_evenRedSet]
  generalize hq_def : Fintype.card F = q at hi h2q hq2 ⊢
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨hi, ?_⟩, fun ⟨_, k, hk, hik⟩ ↦ ?_⟩
  · have hr0 : r ≠ 0 := by
      rintro rfl
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, zero_add] at hr
      exact alpha_ne_zero hα hr
    obtain ⟨a, ha, rfl⟩ := exists_alpha_pow_eq hα hr0
    rw [hq_def] at ha
    by_cases ha0 : a = 0
    · subst ha0
      simp only [pow_zero, one_pow, mul_one] at hr
      have hq4 : 4 ≤ q := by
        by_contra hlt4
        have hq2' : q = 2 := by omega
        have hα1 : α = 1 := by
          have : α ^ 1 = 1 := by simpa [hq_def, hq2'] using hα.pow_eq_one
          simpa using this
        rw [hα1, one_pow] at hr
        have h10 : (1 : F) = 0 := by
          calc (1 : F) = (1 + 1) + 1 := by rw [CharTwo.add_self_eq_zero (1 : F), zero_add]
            _ = 0 := hr
        exact one_ne_zero h10
      refine ⟨0, by omega, ?_⟩
      simp only [zero_add, pow_one, Nat.sub_zero, ← hq_def, hα.pow_eq_one]
      have h11 : (1 : F) + 1 = 0 := CharTwo.add_self_eq_zero 1
      have haa : α + α = 0 := CharTwo.add_self_eq_zero α
      calc α ^ i = α ^ i + ((1 + 1) + (α + α)) := by rw [h11, haa, add_zero, add_zero]
        _ = (1 + α ^ i + α) + (α + 1) := by ring
        _ = α + 1 := by rw [hr, zero_add]
    · generalize hb_def : q - a = b
      have hprod : α ^ a * α ^ b = α := by
        rw [← pow_add, show a + b = (Fintype.card F - 1) + 1 by omega, pow_add,
          hα.pow_eq_one, one_mul, pow_one]
      have hsum : α ^ i = α ^ a + α ^ b := by
        apply mul_left_cancel₀ hr0
        have hsum0 : α ^ a * α ^ i + α ^ a * (α ^ a + α ^ b) = 0 := by
          have hring : α ^ a * α ^ i + α ^ a * (α ^ a + α ^ b) + (α + α) =
              ((α ^ a) ^ 2 + α ^ i * α ^ a + α) + (α ^ a * α ^ b + α) := by ring
          rwa [hr, hprod, CharTwo.add_self_eq_zero α, add_zero, add_zero] at hring
        calc α ^ a * α ^ i
            = (α ^ a * α ^ i + α ^ a * (α ^ a + α ^ b)) + α ^ a * (α ^ a + α ^ b) := by
              rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
          _ = α ^ a * (α ^ a + α ^ b) := by rw [hsum0, zero_add]
      have hne : a ≠ b := by
        rintro rfl
        rw [CharTwo.add_self_eq_zero] at hsum
        exact pow_ne_zero i (alpha_ne_zero hα) hsum
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨a - 1, by omega, ?_⟩
        rw [show a - 1 + 1 = a by omega, show q - 1 - (a - 1) = b by omega, hsum]
      · refine ⟨b - 1, by omega, ?_⟩
        rw [show b - 1 + 1 = b by omega, show q - 1 - (b - 1) = a by omega, hsum, add_comm]
  · refine ⟨α ^ (k + 1), ?_⟩
    have hprod : α ^ (q - 1 - k) * α ^ (k + 1) = α := by
      rw [← pow_add, show q - 1 - k + (k + 1) = (Fintype.card F - 1) + 1 by omega, pow_add,
        hα.pow_eq_one, one_mul, pow_one]
    rw [hik]
    calc (α ^ (k + 1)) ^ 2 + (α ^ (k + 1) + α ^ (q - 1 - k)) * α ^ (k + 1) + α
        = ((α ^ (k + 1)) ^ 2 + (α ^ (k + 1)) ^ 2) +
            (α ^ (q - 1 - k) * α ^ (k + 1) + α) := by ring
      _ = 0 := by rw [hprod, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]

/-- For even `q` and `0 ≤ i < q - 1`, `X^2 + α^i X + α` is irreducible over `𝔽_q` if and only if
`i ∈ I`. -/
theorem irreducible_quad_even_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Even (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1))
    {i : ℕ} (hi : i < Fintype.card F - 1) :
    Irreducible (X ^ 2 + C (α ^ i) * X + C α : F[X]) ↔
      i ∈ evenIrredSet α (Fintype.card F) := by
  rw [mem_evenIrredSet, ← not_irreducible_quad_even_iff hq hα hi]
  exact ⟨fun hirr ↦ ⟨hi, not_not.mpr hirr⟩, fun ⟨_, h⟩ ↦ not_not.mp h⟩

/-- For even `q` and any `i : ℕ`, `X^2 + α^i X + α` is irreducible over `𝔽_q` if and only if
`i % (q - 1) ∈ I`. -/
theorem irreducible_quad_even_iff_mod {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Even (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (i : ℕ) :
    Irreducible (X ^ 2 + C (α ^ i) * X + C α : F[X]) ↔
      i % (Fintype.card F - 1) ∈ evenIrredSet α (Fintype.card F) := by
  rw [← alpha_pow_mod hα i]
  exact irreducible_quad_even_iff hq hα (Nat.mod_lt i card_sub_one_pos)

/-- For odd `q` and any `i : ℕ`, `X^2 + α^i X + 1` is reducible over `𝔽_q` if and only if
`i % ((q - 1) / 2) ∈ R₀`. -/
theorem not_irreducible_quad_odd_zero_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (i : ℕ) :
    ¬ Irreducible (X ^ 2 + C (α ^ i) * X + 1 : F[X]) ↔
      i % ((Fintype.card F - 1) / 2) ∈ oddRedSetZero α (Fintype.card F) := by
  have h2 := two_mul_half_sub_one hq
  have hhpos := half_sub_one_pos hq
  rw [← map_one (C : F →+* F[X]), irreducible_quad_iff_not_exists_root, not_not, mem_oddRedSetZero]
  generalize hq_def : Fintype.card F = q at h2 hhpos ⊢
  generalize hh_def : (q - 1) / 2 = h at h2 hhpos ⊢
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨Nat.mod_lt i hhpos, ?_⟩, fun ⟨_, k, hk, m, _, hmk, hmmod⟩ ↦ ?_⟩
  · have hr0 : r ≠ 0 := by
      rintro rfl
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, zero_add] at hr
      exact one_ne_zero hr
    obtain ⟨a, ha, rfl⟩ := exists_alpha_pow_eq hα hr0
    rw [hq_def] at ha
    have hprod : α ^ a * α ^ (q - 1 - a) = 1 := by
      rw [← pow_add, show a + (q - 1 - a) = Fintype.card F - 1 by omega, hα.pow_eq_one]
    have hsum : α ^ a + α ^ (q - 1 - a) = -(α ^ i) := by
      apply mul_left_cancel₀ hr0; linear_combination hr + hprod
    obtain ⟨m, hm, hmeq⟩ :=
      exists_alpha_pow_eq hα (neg_ne_zero.mpr (pow_ne_zero i (alpha_ne_zero hα)))
    rw [hq_def] at hm
    have hm_i : m % h = i % h := by
      have hmod_m := mod_half_eq_iff_pow_eq_or_neg hq hα (Nat.mod_lt i (half_sub_one_pos hq)) m
      have hmod_i :=
        (mod_half_eq_iff_pow_eq_or_neg hq hα (Nat.mod_lt i (half_sub_one_pos hq)) i).mp rfl
      rw [hq_def, hh_def] at hmod_m hmod_i
      rw [hmod_m]
      rcases hmod_i with hi' | hi'
      · right; rw [hmeq, hi']
      · left; rw [hmeq, hi', neg_neg]
    generalize hb_def : min a (q - 1 - a) = b
    have hb_le1 : b ≤ a := hb_def ▸ Nat.min_le_left _ _
    have hb_le2 : b ≤ q - 1 - a := hb_def ▸ Nat.min_le_right _ _
    have hb_sum : α ^ b + α ^ (q - 1 - b) = α ^ m := by
      rw [hmeq, ← hsum, ← hb_def]
      rcases le_total a (q - 1 - a) with hle | hle
      · simp [Nat.min_eq_left hle]
      · simp [Nat.min_eq_right hle, show q - 1 - (q - 1 - a) = a by omega, add_comm]
    generalize hk_def : min b (h - b) = k
    have hk_le1 : k ≤ b := hk_def ▸ Nat.min_le_left _ _
    have hk_le2 : k ≤ h - b := hk_def ▸ Nat.min_le_right _ _
    have hb_ne : 2 * b ≠ h := by
      intro hbh
      have h0 : α ^ b + α ^ (q - 1 - b) = 0 := by
        rw [show q - 1 - b = b + h by omega, ← hh_def, ← hq_def, ← neg_alpha_pow_eq_odd hq hα b,
          add_neg_cancel]
      exact pow_ne_zero m (alpha_ne_zero hα) (hb_sum.symm.trans h0)
    have hk_lt : k < (q - 1 + 3) / 4 := by omega
    rcases le_total b (h - b) with hle | hle
    · refine ⟨k, hk_lt, m, hm, ?_, hm_i⟩
      rw [← hk_def, Nat.min_eq_left hle, hb_sum]
    · have hk_eq : k = h - b := by rw [← hk_def, Nat.min_eq_right hle]
      have hsym : α ^ k + α ^ (q - 1 - k) = -(α ^ m) := by
        have hp1 : α ^ k = α ^ h * α ^ (q - 1 - b) := by
          calc α ^ k = α ^ (k + (Fintype.card F - 1)) := by
                rw [pow_add α k _, hα.pow_eq_one, mul_one]
            _ = α ^ (h + (q - 1 - b)) := by congr 1; omega
            _ = α ^ h * α ^ (q - 1 - b) := pow_add _ _ _
        have hp2 : α ^ (q - 1 - k) = α ^ h * α ^ b := by
          rw [show q - 1 - k = h + b by omega, pow_add]
        rw [hp1, hp2, ← hh_def, ← hq_def, alpha_pow_half_eq_neg_one hq hα, hq_def, ← hb_sum]
        ring
      have hnegm := neg_alpha_pow_eq_odd hq hα m
      rw [hq_def, hh_def] at hnegm
      refine ⟨k, hk_lt, (m + h) % (q - 1), Nat.mod_lt _ (by omega), ?_, ?_⟩
      · rw [← hq_def, alpha_pow_mod hα, ← hnegm, hq_def, hsym]
      · rw [Nat.mod_mod_of_dvd _ ⟨2, by omega⟩, Nat.add_mod_right, hm_i]
  · have hmi_or := (mod_half_eq_iff_pow_eq_or_neg hq hα (Nat.mod_lt i (half_sub_one_pos hq)) m).mp
      (by rw [hq_def, hh_def]; exact hmmod)
    have hii_or :=
      (mod_half_eq_iff_pow_eq_or_neg hq hα (Nat.mod_lt i (half_sub_one_pos hq)) i).mp rfl
    rw [hq_def, hh_def] at hmi_or hii_or
    have hprod : α ^ k * α ^ (q - 1 - k) = 1 := by
      rw [← pow_add, show k + (q - 1 - k) = Fintype.card F - 1 by omega, hα.pow_eq_one]
    have hcases : α ^ m = α ^ i ∨ α ^ m = -(α ^ i) := by
      rcases hmi_or with h1 | h1 <;> rcases hii_or with h2 | h2 <;>
        [left; right; right; left] <;> simp [h1, h2]
    rcases hcases with hpos | hneg
    · exact ⟨-(α ^ k), by linear_combination -hprod - α ^ k * hmk + α ^ k * hpos⟩
    · exact ⟨α ^ k, by linear_combination -hprod - α ^ k * hmk + α ^ k * hneg⟩

/-- For odd `q` and any `i : ℕ`, `X^2 + α^i X + 1` is irreducible over `𝔽_q` if and only if
`i % ((q - 1) / 2) ∈ I₀`. -/
theorem irreducible_quad_odd_zero_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (i : ℕ) :
    Irreducible (X ^ 2 + C (α ^ i) * X + 1 : F[X]) ↔
      i % ((Fintype.card F - 1) / 2) ∈ oddIrredSetZero α (Fintype.card F) := by
  rw [mem_oddIrredSetZero, ← not_irreducible_quad_odd_zero_iff hq hα i]
  exact ⟨fun hirr ↦ ⟨Nat.mod_lt i (half_sub_one_pos hq), not_not.mpr hirr⟩,
    fun ⟨_, h⟩ ↦ not_not.mp h⟩

/-- For odd `q` and any `i : ℕ`, `X^2 - α^i X + 1` is irreducible over `𝔽_q` if and only if
`i % ((q - 1) / 2) ∈ I₀`. -/
theorem irreducible_quad_odd_zero_sub_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (i : ℕ) :
    Irreducible (X ^ 2 - C (α ^ i) * X + 1 : F[X]) ↔
      i % ((Fintype.card F - 1) / 2) ∈ oddIrredSetZero α (Fintype.card F) := by
  rw [← map_one (C : F →+* F[X]), ← irreducible_quad_neg_linear_iff, map_one]
  exact irreducible_quad_odd_zero_iff hq hα i

/-- For odd `q` and any `i : ℕ`, `X^2 + α^i X + α` is reducible over `𝔽_q` if and only if
`i % ((q - 1) / 2) ∈ R₁`. -/
theorem not_irreducible_quad_odd_one_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (i : ℕ) :
    ¬ Irreducible (X ^ 2 + C (α ^ i) * X + C α : F[X]) ↔
      i % ((Fintype.card F - 1) / 2) ∈ oddRedSetOne α (Fintype.card F) := by
  have h2 := two_mul_half_sub_one hq
  have hhpos := half_sub_one_pos hq
  rw [irreducible_quad_iff_not_exists_root, not_not, mem_oddRedSetOne]
  generalize hq_def : Fintype.card F = q at h2 hhpos ⊢
  generalize hh_def : (q - 1) / 2 = h at h2 hhpos ⊢
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨Nat.mod_lt i hhpos, ?_⟩, fun ⟨_, k, hk, m, _, hmk, hmmod⟩ ↦ ?_⟩
  · have hr0 : r ≠ 0 := by
      rintro rfl
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero, zero_add] at hr
      exact alpha_ne_zero hα hr
    obtain ⟨a, ha, rfl⟩ := exists_alpha_pow_eq hα hr0
    rw [hq_def] at ha
    obtain ⟨m, hm, hmeq⟩ :=
      exists_alpha_pow_eq hα (neg_ne_zero.mpr (pow_ne_zero i (alpha_ne_zero hα)))
    rw [hq_def] at hm
    have hm_i : m % h = i % h := by
      have hmod_m := mod_half_eq_iff_pow_eq_or_neg hq hα (Nat.mod_lt i (half_sub_one_pos hq)) m
      have hmod_i :=
        (mod_half_eq_iff_pow_eq_or_neg hq hα (Nat.mod_lt i (half_sub_one_pos hq)) i).mp rfl
      rw [hq_def, hh_def] at hmod_m hmod_i
      rw [hmod_m]
      rcases hmod_i with hi' | hi'
      · right; rw [hmeq, hi']
      · left; rw [hmeq, hi', neg_neg]
    have hexists_b : ∃ b ≤ h - 1, α ^ (b + 1) + α ^ (q - 1 - b) = α ^ m := by
      by_cases ha0 : a = 0
      · subst ha0
        refine ⟨0, by omega, ?_⟩
        simp only [zero_add, pow_one, Nat.sub_zero, ← hq_def, hα.pow_eq_one, hmeq]
        simp only [pow_zero, one_pow, mul_one] at hr
        linear_combination hr
      · generalize hc_def : q - a = c
        have hprod : α ^ a * α ^ c = α := by
          rw [← pow_add, show a + c = (Fintype.card F - 1) + 1 by omega, pow_add,
            hα.pow_eq_one, one_mul, pow_one]
        have hsum : α ^ a + α ^ c = α ^ m := by
          rw [hmeq]; apply mul_left_cancel₀ hr0; linear_combination hr + hprod
        generalize hd_def : min a c = d
        have hd_le1 : d ≤ a := hd_def ▸ Nat.min_le_left _ _
        have hd_le2 : d ≤ c := hd_def ▸ Nat.min_le_right _ _
        have hd1 : 1 ≤ d := by omega
        have hdh : d ≤ h := by omega
        refine ⟨d - 1, by omega, ?_⟩
        have hd_eq : α ^ (d - 1 + 1) + α ^ (q - 1 - (d - 1)) = α ^ d + α ^ (q - d) := by
          rw [show d - 1 + 1 = d by omega, show q - 1 - (d - 1) = q - d by omega]
        rw [hd_eq, ← hsum, ← hd_def]
        rcases le_total a c with hle | hle
        · simp [Nat.min_eq_left hle, hc_def]
        · simp [Nat.min_eq_right hle, show q - c = a by omega, add_comm]
    obtain ⟨b, hbh, hb_sum⟩ := hexists_b
    generalize hk_def : min b (h - 1 - b) = k
    have hk_le1 : k ≤ b := hk_def ▸ Nat.min_le_left _ _
    have hk_le2 : k ≤ h - 1 - b := hk_def ▸ Nat.min_le_right _ _
    have hb_ne : 2 * b + 1 ≠ h := by
      intro hbh1
      have h0 : α ^ (b + 1) + α ^ (q - 1 - b) = 0 := by
        rw [show q - 1 - b = b + 1 + h by omega, ← hh_def, ← hq_def,
          ← neg_alpha_pow_eq_odd hq hα (b + 1), add_neg_cancel]
      exact pow_ne_zero m (alpha_ne_zero hα) (hb_sum.symm.trans h0)
    have hk_lt : k < (q - 1) / 4 := by omega
    rcases le_total b (h - 1 - b) with hle | hle
    · refine ⟨k, hk_lt, m, hm, ?_, hm_i⟩
      rw [← hk_def, Nat.min_eq_left hle, hb_sum]
    · have hk_eq : k = h - 1 - b := by rw [← hk_def, Nat.min_eq_right hle]
      have hsym : α ^ (k + 1) + α ^ (q - 1 - k) = -(α ^ m) := by
        have hp1 : α ^ (k + 1) = α ^ h * α ^ (q - 1 - b) := by
          calc α ^ (k + 1) = α ^ (k + 1 + (Fintype.card F - 1)) := by
                rw [pow_add α (k + 1) _, hα.pow_eq_one, mul_one]
            _ = α ^ (h + (q - 1 - b)) := by congr 1; omega
            _ = α ^ h * α ^ (q - 1 - b) := pow_add _ _ _
        have hp2 : α ^ (q - 1 - k) = α ^ h * α ^ (b + 1) := by
          rw [show q - 1 - k = h + (b + 1) by omega, pow_add]
        rw [hp1, hp2, ← hh_def, ← hq_def, alpha_pow_half_eq_neg_one hq hα, hq_def, ← hb_sum]
        ring
      have hnegm := neg_alpha_pow_eq_odd hq hα m
      rw [hq_def, hh_def] at hnegm
      refine ⟨k, hk_lt, (m + h) % (q - 1), Nat.mod_lt _ (by omega), ?_, ?_⟩
      · rw [← hq_def, alpha_pow_mod hα, ← hnegm, hq_def, hsym]
      · rw [Nat.mod_mod_of_dvd _ ⟨2, by omega⟩, Nat.add_mod_right, hm_i]
  · have hmi_or := (mod_half_eq_iff_pow_eq_or_neg hq hα (Nat.mod_lt i (half_sub_one_pos hq)) m).mp
      (by rw [hq_def, hh_def]; exact hmmod)
    have hii_or :=
      (mod_half_eq_iff_pow_eq_or_neg hq hα (Nat.mod_lt i (half_sub_one_pos hq)) i).mp rfl
    rw [hq_def, hh_def] at hmi_or hii_or
    have hprod : α ^ (k + 1) * α ^ (q - 1 - k) = α := by
      rw [← pow_add, show k + 1 + (q - 1 - k) = (Fintype.card F - 1) + 1 by omega, pow_add,
        hα.pow_eq_one, one_mul, pow_one]
    have hcases : α ^ m = α ^ i ∨ α ^ m = -(α ^ i) := by
      rcases hmi_or with h1 | h1 <;> rcases hii_or with h2 | h2 <;>
        [left; right; right; left] <;> simp [h1, h2]
    rcases hcases with hpos | hneg
    · exact ⟨-(α ^ (k + 1)), by linear_combination -hprod - α ^ (k + 1) * hmk + α ^ (k + 1) * hpos⟩
    · exact ⟨α ^ (k + 1), by linear_combination -hprod - α ^ (k + 1) * hmk + α ^ (k + 1) * hneg⟩

/-- For odd `q` and any `i : ℕ`, `X^2 + α^i X + α` is irreducible over `𝔽_q` if and only if
`i % ((q - 1) / 2) ∈ I₁`. -/
theorem irreducible_quad_odd_one_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (i : ℕ) :
    Irreducible (X ^ 2 + C (α ^ i) * X + C α : F[X]) ↔
      i % ((Fintype.card F - 1) / 2) ∈ oddIrredSetOne α (Fintype.card F) := by
  rw [mem_oddIrredSetOne, ← not_irreducible_quad_odd_one_iff hq hα i]
  exact ⟨fun hirr ↦ ⟨Nat.mod_lt i (half_sub_one_pos hq), not_not.mpr hirr⟩,
    fun ⟨_, h⟩ ↦ not_not.mp h⟩

/-- For odd `q` and any `i : ℕ`, `X^2 - α^i X + α` is irreducible over `𝔽_q` if and only if
`i % ((q - 1) / 2) ∈ I₁`. -/
theorem irreducible_quad_odd_one_sub_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (i : ℕ) :
    Irreducible (X ^ 2 - C (α ^ i) * X + C α : F[X]) ↔
      i % ((Fintype.card F - 1) / 2) ∈ oddIrredSetOne α (Fintype.card F) := by
  rw [← irreducible_quad_neg_linear_iff]; exact irreducible_quad_odd_one_iff hq hα i

/-! ### Cardinalities of the reducible and irreducible index sets -/

/-- For even `q`, `|R| = q / 2 - 1`. -/
theorem card_evenRedSet {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Even (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    (evenRedSet α (Fintype.card F)).card = Fintype.card F / 2 - 1 := by
  classical
  have hchar : CharP F 2 := charP_two_of_even_card hq
  have h2q : 2 * (Fintype.card F / 2) = Fintype.card F :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp hq)
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  generalize hq_def : Fintype.card F = q at h2q hq2 ⊢
  generalize hm_def : q / 2 = m at h2q ⊢
  have hne (k : ℕ) (hk : k < m - 1) : α ^ (k + 1) + α ^ (q - 1 - k) ≠ 0 := by
    intro h0
    have heq : α ^ (k + 1) = α ^ (q - 1 - k) := CharTwo.add_eq_zero.mp h0
    by_cases hk0 : k = 0
    · subst hk0; simp only [zero_add, pow_one, Nat.sub_zero, ← hq_def, hα.pow_eq_one] at heq
      have := hα.pow_inj (by omega) (by omega) (by simpa using heq : α ^ 1 = α ^ 0); omega
    · have := hα.pow_inj (by omega) (by omega) heq; omega
  have hex (k : ℕ) (hk : k < m - 1) : ∃ i < q - 1, α ^ i = α ^ (k + 1) + α ^ (q - 1 - k) := by
    simpa [hq_def] using exists_alpha_pow_eq hα (hne k hk)
  let f : ℕ → ℕ := fun k ↦ if hk : k < m - 1 then Classical.choose (hex k hk) else 0
  have hf_spec (k : ℕ) (hk : k < m - 1) :
      f k < q - 1 ∧ α ^ (f k) = α ^ (k + 1) + α ^ (q - 1 - k) := by
    simp only [f, hk, ↓reduceDIte]; exact Classical.choose_spec (hex k hk)
  have himg : (Finset.range (m - 1)).image f = evenRedSet α q := by
    ext i
    simp only [Finset.mem_image, Finset.mem_range, mem_evenRedSet, hm_def]
    refine ⟨fun ⟨k, hk, hfi⟩ ↦ hfi ▸ ⟨(hf_spec k hk).1, k, hk, (hf_spec k hk).2⟩, ?_⟩
    rintro ⟨hi, k, hk, hik⟩
    have hfk := (hf_spec k hk).1
    exact ⟨k, hk, hα.pow_inj (by omega) (by omega) ((hf_spec k hk).2.trans hik.symm)⟩
  have hinj : Set.InjOn f (Finset.range (m - 1)) := by
    intro k₁ hk₁ k₂ hk₂ hfeq
    simp only [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
    set x₁ := α ^ (k₁ + 1); set y₁ := α ^ (q - 1 - k₁)
    set x₂ := α ^ (k₂ + 1); set y₂ := α ^ (q - 1 - k₂)
    have hsum : x₁ + y₁ = x₂ + y₂ := by
      rw [← (hf_spec k₁ hk₁).2, ← (hf_spec k₂ hk₂).2, hfeq]
    have hprod1 : x₁ * y₁ = α := by
      rw [← pow_add, show k₁ + 1 + (q - 1 - k₁) = (Fintype.card F - 1) + 1 by omega, pow_add,
        hα.pow_eq_one, one_mul, pow_one]
    have hprod2 : x₂ * y₂ = α := by
      rw [← pow_add, show k₂ + 1 + (q - 1 - k₂) = (Fintype.card F - 1) + 1 by omega, pow_add,
        hα.pow_eq_one, one_mul, pow_one]
    have hmul0 : (x₁ + x₂) * (x₁ + y₂) = 0 := by
      have hid : (x₁ + x₂) * (x₁ + y₂) =
          x₁ * ((x₁ + y₁) + (x₂ + y₂)) + (x₂ * y₂ + x₁ * y₁) := by
        have hring : (x₁ + x₂) * (x₁ + y₂) + (x₁ * y₁ + x₁ * y₁) =
            x₁ * ((x₁ + y₁) + (x₂ + y₂)) + (x₂ * y₂ + x₁ * y₁) := by ring
        rwa [CharTwo.add_self_eq_zero (x₁ * y₁), add_zero] at hring
      rw [hid, hsum, hprod1, hprod2, CharTwo.add_self_eq_zero, mul_zero, zero_add,
        CharTwo.add_self_eq_zero]
    rcases mul_eq_zero.mp hmul0 with h1 | h2
    · have := hα.pow_inj (by omega) (by omega) (CharTwo.add_eq_zero.mp h1); omega
    · exfalso
      have heq : x₁ = y₂ := CharTwo.add_eq_zero.mp h2
      by_cases hk20 : k₂ = 0
      · subst hk20; simp only [y₂, Nat.sub_zero, ← hq_def, hα.pow_eq_one] at heq
        have := hα.pow_inj (by omega) (by omega) (by simpa using heq : α ^ (k₁ + 1) = α ^ 0); omega
      · have := hα.pow_inj (by omega) (by omega) heq; omega
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- For even `q`, `|I| = q / 2`. -/
theorem card_evenIrredSet {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Even (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    (evenIrredSet α (Fintype.card F)).card = Fintype.card F / 2 := by
  have hsub : evenRedSet α (Fintype.card F) ⊆ Finset.range (Fintype.card F - 1) :=
    fun x hx ↦ Finset.mem_range.mpr (mem_evenRedSet.mp hx).1
  have h2q : 2 * (Fintype.card F / 2) = Fintype.card F :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp hq)
  rw [evenIrredSet, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
    Finset.card_range, card_evenRedSet hq hα]
  have : 2 ≤ Fintype.card F := Fintype.one_lt_card
  omega

private lemma card_oddRedSet_aux {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1))
    (δ B : ℕ) (hδ : δ ≤ 1)
    (hB : ∀ k₁ < B, ∀ k₂ < B,
      k₁ + k₂ + δ < (Fintype.card F - 1) / 2 ∧
      k₁ + k₂ + δ < 2 * ((Fintype.card F - 1) / 2)) :
    ((Finset.range ((Fintype.card F - 1) / 2)).filter fun i ↦
      ∃ k < B, ∃ m < Fintype.card F - 1,
        α ^ m = α ^ (k + δ) + α ^ (Fintype.card F - 1 - k) ∧
        m % ((Fintype.card F - 1) / 2) = i).card = B := by
  classical
  have h2 := two_mul_half_sub_one hq
  have hhpos := half_sub_one_pos hq
  generalize hq_def : Fintype.card F = q at hB h2 hhpos ⊢
  generalize hh_def : (q - 1) / 2 = h at hB h2 hhpos ⊢
  have hB_le : B ≤ h := by
    by_cases hB0 : B = 0
    · omega
    · have := (hB (B - 1) (by omega) 0 (by omega)).1; omega
  have hne (k : ℕ) (hk : k < B) : α ^ (k + δ) + α ^ (q - 1 - k) ≠ 0 := by
    intro h0
    by_cases hk0 : k = 0
    · subst hk0
      simp only [zero_add, Nat.sub_zero, ← hq_def, hα.pow_eq_one] at h0
      rcases (by omega : δ = 0 ∨ δ = 1) with rfl | rfl
      · simp only [pow_zero] at h0
        exact two_ne_zero_of_odd_card hq (by linear_combination h0)
      · simp only [pow_one] at h0
        have hsq1 : α ^ 2 = α ^ 0 := by
          calc α ^ 2 = (α + 1) * (α - 1) + 1 := by ring
            _ = α ^ 0 := by rw [h0]; ring
        have := (hB 0 hk 0 hk).1
        have := hα.pow_inj (by omega) (by omega) hsq1; omega
    · have heq : α ^ (q - 1 - k) = α ^ (k + δ + h) := by
        rw [← hh_def, ← hq_def, ← neg_alpha_pow_eq_odd hq hα (k + δ), hq_def]; linear_combination h0
      have hbnd := (hB k hk k hk).1
      have := hα.pow_inj (by omega) (by omega) heq; omega
  have hex (k : ℕ) (hk : k < B) :
      ∃ m < q - 1, α ^ m = α ^ (k + δ) + α ^ (q - 1 - k) := by
    simpa [hq_def] using exists_alpha_pow_eq hα (hne k hk)
  let f : ℕ → ℕ := fun k ↦ if hk : k < B then (Classical.choose (hex k hk)) % h else 0
  have hf_spec (k : ℕ) (hk : k < B) :
      f k < h ∧ ∃ m < q - 1, α ^ m = α ^ (k + δ) + α ^ (q - 1 - k) ∧ m % h = f k := by
    simp only [f, hk, ↓reduceDIte]
    obtain ⟨hm, hmeq⟩ := Classical.choose_spec (hex k hk)
    exact ⟨Nat.mod_lt _ hhpos, _, hm, hmeq, rfl⟩
  have himg : (Finset.range B).image f =
      (Finset.range h).filter fun i ↦
        ∃ k < B, ∃ m < q - 1, α ^ m = α ^ (k + δ) + α ^ (q - 1 - k) ∧ m % h = i := by
    ext i
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    refine ⟨fun ⟨k, hk, hfi⟩ ↦ hfi ▸ ⟨(hf_spec k hk).1, k, hk, (hf_spec k hk).2⟩, ?_⟩
    rintro ⟨_, k, hk, m, hm, hmk, hmmod⟩
    obtain ⟨_, m₀, hm₀, hm₀k, hm₀mod⟩ := hf_spec k hk
    exact ⟨k, hk, by rw [← hm₀mod, ← hmmod, hα.pow_inj (by omega) (by omega) (hm₀k.trans hmk.symm)]⟩
  have hinj : Set.InjOn f (Finset.range B) := by
    intro k₁ hk₁ k₂ hk₂ hfeq
    simp only [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
    obtain ⟨_, m₁, hm₁, hm₁k, hm₁mod⟩ := hf_spec k₁ hk₁
    obtain ⟨_, m₂, hm₂, hm₂k, hm₂mod⟩ := hf_spec k₂ hk₂
    have hor := (mod_half_eq_iff_pow_eq_or_neg hq hα (Nat.mod_lt m₂ (half_sub_one_pos hq)) m₁).mp
      (by rw [hq_def, hh_def, hm₁mod, hm₂mod, hfeq])
    have hm2_or :=
      (mod_half_eq_iff_pow_eq_or_neg hq hα (Nat.mod_lt m₂ (half_sub_one_pos hq)) m₂).mp rfl
    rw [hq_def, hh_def] at hor hm2_or
    have hcases : α ^ m₁ = α ^ m₂ ∨ α ^ m₁ = -(α ^ m₂) := by
      rcases hor with h1 | h1 <;> rcases hm2_or with h2 | h2 <;>
        [left; right; right; left] <;> simp [h1, h2]
    have hprod1 : α ^ (k₁ + δ) * α ^ (q - 1 - k₁) = α ^ δ := by
      rw [← pow_add, show k₁ + δ + (q - 1 - k₁) = (Fintype.card F - 1) + δ by omega, pow_add,
        hα.pow_eq_one, one_mul]
    have hprod2 : α ^ (k₂ + δ) * α ^ (q - 1 - k₂) = α ^ δ := by
      rw [← pow_add, show k₂ + δ + (q - 1 - k₂) = (Fintype.card F - 1) + δ by omega, pow_add,
        hα.pow_eq_one, one_mul]
    have hbnd := hB k₁ hk₁ k₂ hk₂
    rcases hcases with hpos | hneg
    · have hsum : α ^ (k₁ + δ) + α ^ (q - 1 - k₁) = α ^ (k₂ + δ) + α ^ (q - 1 - k₂) := by
        rw [← hm₁k, ← hm₂k, hpos]
      have hmul0 : (α ^ (k₁ + δ) - α ^ (k₂ + δ)) * (α ^ (k₁ + δ) - α ^ (q - 1 - k₂)) = 0 := by
        calc (α ^ (k₁ + δ) - α ^ (k₂ + δ)) * (α ^ (k₁ + δ) - α ^ (q - 1 - k₂))
            = α ^ (k₁ + δ) *
                ((α ^ (k₁ + δ) + α ^ (q - 1 - k₁)) - (α ^ (k₂ + δ) + α ^ (q - 1 - k₂))) +
                (α ^ (k₂ + δ) * α ^ (q - 1 - k₂) - α ^ (k₁ + δ) * α ^ (q - 1 - k₁)) := by ring
          _ = 0 := by rw [hsum, hprod1, hprod2]; ring
      rcases mul_eq_zero.mp hmul0 with h1 | h2
      · have := hα.pow_inj (by rw [hq_def]; omega) (by rw [hq_def]; omega) (sub_eq_zero.mp h1)
        omega
      · have heq := sub_eq_zero.mp h2
        by_cases hk20 : k₂ = 0
        · subst hk20
          simp only [Nat.sub_zero, ← hq_def, hα.pow_eq_one] at heq
          have := hα.pow_inj (by rw [hq_def]; omega) (by rw [hq_def]; omega)
            (by simpa using heq : α ^ (k₁ + δ) = α ^ 0)
          omega
        · exfalso
          have := hα.pow_inj (by rw [hq_def]; omega) (by rw [hq_def]; omega) heq
          omega
    · exfalso
      have hsum : α ^ (k₁ + δ) + α ^ (q - 1 - k₁) = -(α ^ (k₂ + δ)) + -(α ^ (q - 1 - k₂)) := by
        rw [← hm₁k, hneg, hm₂k]; ring
      have hmul0 : (α ^ (k₁ + δ) + α ^ (k₂ + δ)) * (α ^ (k₁ + δ) + α ^ (q - 1 - k₂)) = 0 := by
        calc (α ^ (k₁ + δ) + α ^ (k₂ + δ)) * (α ^ (k₁ + δ) + α ^ (q - 1 - k₂))
            = α ^ (k₁ + δ) * ((α ^ (k₁ + δ) + α ^ (q - 1 - k₁)) -
                (-(α ^ (k₂ + δ)) + -(α ^ (q - 1 - k₂)))) +
                (α ^ (k₂ + δ) * α ^ (q - 1 - k₂) - α ^ (k₁ + δ) * α ^ (q - 1 - k₁)) := by ring
          _ = 0 := by rw [hsum, hprod1, hprod2]; ring
      rcases mul_eq_zero.mp hmul0 with h1 | h2
      · have heq : α ^ (k₁ + δ) = α ^ (k₂ + δ + h) := by
          rw [← hh_def, ← hq_def, ← neg_alpha_pow_eq_odd hq hα (k₂ + δ)]; linear_combination h1
        have := hα.pow_inj (by rw [hq_def]; omega) (by rw [hq_def]; omega) heq; omega
      · have heq : α ^ (k₁ + δ) = α ^ (h - k₂) := by
          have hp : α ^ (h - k₂) = -(α ^ (q - 1 - k₂)) := by
            rw [neg_alpha_pow_eq_odd hq hα (q - 1 - k₂), hq_def, hh_def]
            apply (alpha_pow_eq_iff_mod hα _ _).mpr
            rw [show q - 1 - k₂ + h = (Fintype.card F - 1) + (h - k₂) by omega, Nat.add_mod_left]
          rw [hp]; linear_combination h2
        have := hα.pow_inj (by rw [hq_def]; omega) (by rw [hq_def]; omega) heq; omega
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- For odd `q`, `|R₀| = ⌈(q - 1) / 4⌉ = (q - 1 + 3) / 4`. -/
theorem card_oddRedSetZero {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    (oddRedSetZero α (Fintype.card F)).card = (Fintype.card F - 1 + 3) / 4 := by
  have h2 := two_mul_half_sub_one hq; have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  simpa [oddRedSetZero] using card_oddRedSet_aux hq hα 0 ((Fintype.card F - 1 + 3) / 4)
    (by decide) (fun k₁ hk₁ k₂ hk₂ ↦ by omega)

/-- For odd `q`, `|I₀| = (q - 1) / 2 - ⌈(q - 1) / 4⌉`. -/
theorem card_oddIrredSetZero {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    (oddIrredSetZero α (Fintype.card F)).card =
      (Fintype.card F - 1) / 2 - (Fintype.card F - 1 + 3) / 4 := by
  rw [oddIrredSetZero, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (fun x hx ↦ Finset.mem_range.mpr (mem_oddRedSetZero.mp hx).1),
    Finset.card_range, card_oddRedSetZero hq hα]

/-- For odd `q`, `|R₁| = ⌊(q - 1) / 4⌋ = (q - 1) / 4`. -/
theorem card_oddRedSetOne {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    (oddRedSetOne α (Fintype.card F)).card = (Fintype.card F - 1) / 4 := by
  have h2 := two_mul_half_sub_one hq; have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  simpa [oddRedSetOne] using card_oddRedSet_aux hq hα 1 ((Fintype.card F - 1) / 4)
    (by decide) (fun k₁ hk₁ k₂ hk₂ ↦ by omega)

/-- For odd `q`, `|I₁| = (q - 1) / 2 - ⌊(q - 1) / 4⌋`. -/
theorem card_oddIrredSetOne {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    (oddIrredSetOne α (Fintype.card F)).card =
      (Fintype.card F - 1) / 2 - (Fintype.card F - 1) / 4 := by
  rw [oddIrredSetOne, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (fun x hx ↦ Finset.mem_range.mpr (mem_oddRedSetOne.mp hx).1),
    Finset.card_range, card_oddRedSetOne hq hα]

/-! ### Classification of monic irreducible quadratics with nonzero linear term -/

/-- For even `q`, every monic irreducible quadratic `X^2 + b X + c` (`b ≠ 0`) has the form
`X^2 + α^{i+j} X + α^{2j+1}` for some `0 ≤ j < q - 1` and `i ∈ I`. -/
theorem exists_index_of_irreducible_quad_even {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hq : Even (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1))
    {b c : F} (hb : b ≠ 0) (hirr : Irreducible (X ^ 2 + C b * X + C c : F[X])) :
    ∃ j < Fintype.card F - 1, ∃ i ∈ evenIrredSet α (Fintype.card F),
      b = α ^ (i + j) ∧ c = α ^ (2 * j + 1) := by
  set q := Fintype.card F
  have h2q : 2 * (q / 2) = q := Nat.mul_div_cancel' (even_iff_two_dvd.mp hq)
  have hc0 : c ≠ 0 := by
    rintro rfl; exact (irreducible_quad_iff_not_exists_root b 0).mp hirr ⟨0, by simp⟩
  obtain ⟨m, hm, rfl⟩ := exists_alpha_pow_eq hα hc0
  have hexists_j : ∃ j < q - 1, α ^ m = α ^ (2 * j + 1) := by
    rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · refine ⟨t + q / 2 - 1, by omega, ?_⟩
      rw [← two_mul, show 2 * (t + q / 2 - 1) + 1 = 2 * t + (q - 1) by omega,
        pow_add, hα.pow_eq_one, mul_one]
    · exact ⟨t, by omega, rfl⟩
  obtain ⟨j, hj, hcj⟩ := hexists_j
  have hj0 : α ^ j ≠ 0 := pow_ne_zero j (alpha_ne_zero hα)
  obtain ⟨i, hi, hib⟩ := exists_alpha_pow_eq hα (div_ne_zero hb hj0)
  have hbij : b = α ^ (i + j) := by rw [pow_add, hib, div_mul_cancel₀ _ hj0]
  refine ⟨j, hj, i, ?_, hbij, hcj⟩
  rw [← irreducible_quad_even_iff hq hα hi]
  simpa using (irreducible_quad_alpha_shift_iff hα i j 1).mpr (by rwa [← hbij, ← hcj])

/-- For odd `q`, every monic irreducible quadratic `X^2 + b X + c` (`b ≠ 0`) has the form
`X^2 ± α^{i+j} X + α^{2j+v}` for some `0 ≤ j < (q - 1) / 2`, `v ∈ {0, 1}`, and `i ∈ I_v`. -/
theorem exists_index_of_irreducible_quad_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {α : F} (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1))
    {b c : F} (hb : b ≠ 0) (hirr : Irreducible (X ^ 2 + C b * X + C c : F[X])) :
    ∃ j < (Fintype.card F - 1) / 2, ∃ v < 2,
      ∃ i ∈ (if v = 0 then oddIrredSetZero α (Fintype.card F)
        else oddIrredSetOne α (Fintype.card F)),
        (b = α ^ (i + j) ∨ b = -(α ^ (i + j))) ∧ c = α ^ (2 * j + v) := by
  set q := Fintype.card F; set h := (q - 1) / 2
  have h2 : 2 * h = q - 1 := two_mul_half_sub_one hq
  have hhpos : 0 < h := half_sub_one_pos hq
  have hc0 : c ≠ 0 := by
    rintro rfl; exact (irreducible_quad_iff_not_exists_root b 0).mp hirr ⟨0, by simp⟩
  obtain ⟨m, hm, rfl⟩ := exists_alpha_pow_eq hα hc0
  set j := m / 2; set v := m % 2
  have hm_eq : m = 2 * j + v := (Nat.div_add_mod m 2).symm
  have hj0 : α ^ j ≠ 0 := pow_ne_zero j (alpha_ne_zero hα)
  obtain ⟨i₀, _, hi₀b⟩ := exists_alpha_pow_eq hα (div_ne_zero hb hj0)
  have hbi₀ : b = α ^ (i₀ + j) := by rw [pow_add, hi₀b, div_mul_cancel₀ _ hj0]
  set i := i₀ % h
  have hor := (mod_half_eq_iff_pow_eq_or_neg hq hα (Nat.mod_lt i₀ hhpos) i₀).mp rfl
  refine ⟨j, by omega, v, Nat.mod_lt m (by decide), i, ?_, ?_, by rw [hm_eq]⟩
  · have hirr_shift : Irreducible (X ^ 2 + C (α ^ i) * X + C (α ^ v) : F[X]) := by
      rcases hor with hpos | hneg
      · have hb' : b = α ^ (i + j) := by rw [hbi₀, pow_add, hpos, ← pow_add]
        exact (irreducible_quad_alpha_shift_iff hα i j v).mpr (by rwa [← hb', ← hm_eq])
      · have hb' : b = -(α ^ (i + j)) := by rw [hbi₀, pow_add, hneg]; ring
        have hirr' : Irreducible (X ^ 2 - C (α ^ (i + j)) * X + C (α ^ (2 * j + v)) : F[X]) := by
          have hsub : (X ^ 2 - C (α ^ (i + j)) * X + C (α ^ (2 * j + v)) : F[X]) =
              X ^ 2 + C (-(α ^ (i + j))) * X + C (α ^ (2 * j + v)) := by simp [sub_eq_add_neg]
          rwa [hsub, ← hb', ← hm_eq]
        rw [irreducible_quad_neg_linear_iff]
        exact (irreducible_quad_alpha_sub_shift_iff hα i j v).mpr hirr'
    have himod : i % ((Fintype.card F - 1) / 2) = i := Nat.mod_eq_of_lt (Nat.mod_lt i₀ hhpos)
    rcases (by omega : v = 0 ∨ v = 1) with hv0 | hv1
    · simp only [hv0, ite_true, pow_zero, map_one] at hirr_shift ⊢
      rw [← himod]; exact (irreducible_quad_odd_zero_iff hq hα i).mp hirr_shift
    · simp only [hv1, Nat.one_ne_zero, ite_false, pow_one] at hirr_shift ⊢
      rw [← himod]; exact (irreducible_quad_odd_one_iff hq hα i).mp hirr_shift
  · rcases hor with hpos | hneg
    · left; rw [hbi₀, pow_add, hpos, ← pow_add]
    · right; rw [hbi₀, pow_add, hneg]; ring

/-! ### Divisibility in `X^{q+1} - c` and pure-quadratic irreducibility -/

/-- Any monic irreducible quadratic `X^2 + b X + c` over `𝔽_q` divides `X^{q+1} - c`. -/
theorem irreducible_quad_dvd_X_pow_card_add_one_sub_C {F : Type*} [Field F] [Fintype F]
    (b c : F) (hirr : Irreducible (X ^ 2 + C b * X + C c : F[X])) :
    (X ^ 2 + C b * X + C c : F[X]) ∣ (X ^ (Fintype.card F + 1) - C c : F[X]) := by
  have : Fact (Irreducible (X ^ 2 + C b * X + C c : F[X])) := ⟨hirr⟩
  set P : F[X] := X ^ 2 + C b * X + C c
  set L := AdjoinRoot P
  set β : L := AdjoinRoot.root P
  have hno : ¬ ∃ t : F, t ^ 2 + b * t + c = 0 := (irreducible_quad_iff_not_exists_root b c).mp hirr
  have hβ : β ^ 2 + algebraMap F L b * β + algebraMap F L c = 0 := by
    have hβ0 : aeval β P = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa [P] using hβ0
  have hβq : β ^ Fintype.card F = -algebraMap F L b - β :=
    TauCeti.FiniteField.pow_card_eq_neg_sub_of_not_exists_root hno hβ
  have hβq1 : β ^ (Fintype.card F + 1) = algebraMap F L c := by
    calc β ^ (Fintype.card F + 1) = β * β ^ Fintype.card F := by ring
      _ = β * (-algebraMap F L b - β) := by rw [hβq]
      _ = -(β ^ 2 + algebraMap F L b * β) := by ring
      _ = algebraMap F L c := by linear_combination -hβ
  have haev : aeval β (X ^ (Fintype.card F + 1) - C c : F[X]) = 0 := by simp [hβq1]
  rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at haev; exact haev

/-- For odd `q` and `v < 2`, `X^2 + α^{2j+v}` is irreducible over `𝔽_q` if and only if
`δ ⊕ v = 1`. -/
theorem irreducible_X_sq_add_alpha_pow_iff {F : Type*} [Field F] [Fintype F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1))
    (j : ℕ) {v : ℕ} (hv : v < 2) :
    Irreducible (X ^ 2 + C (α ^ (2 * j + v)) : F[X]) ↔
      (if deltaOdd (Fintype.card F) = v then 0 else 1) = 1 := by
  have h2 := two_mul_half_sub_one hq
  generalize hq_def : Fintype.card F = q at h2 ⊢
  generalize hh_def : (q - 1) / 2 = h at h2 ⊢
  have hform : (X ^ 2 + C (α ^ (2 * j + v)) : F[X]) =
      X ^ 2 + C 0 * X + C (α ^ (2 * j + v)) := by simp
  rw [hform, irreducible_quad_iff_not_exists_root]
  have hnot_sq : (¬ ∃ r : F, r ^ 2 + 0 * r + α ^ (2 * j + v) = 0) ↔ Odd (v + h) := by
    simp only [zero_mul, add_zero]
    constructor
    · intro hno; by_contra hev; rw [Nat.not_odd_iff_even] at hev; obtain ⟨t, ht⟩ := hev
      apply hno; refine ⟨α ^ (j + t), ?_⟩
      have hsq : (α ^ (j + t)) ^ 2 = α ^ (2 * j + v + h) := by
        rw [← pow_mul, show (j + t) * 2 = 2 * j + (t + t) by ring, ← ht, ← add_assoc]
      rw [hsq, ← hh_def, ← hq_def, ← neg_alpha_pow_eq_odd hq hα (2 * j + v), neg_add_cancel]
    · rintro hodd ⟨r, hr⟩
      have hr0 : r ≠ 0 := by
        rintro rfl
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hr
        exact pow_ne_zero _ (alpha_ne_zero hα) hr
      obtain ⟨a, _, rfl⟩ := exists_alpha_pow_eq hα hr0
      have hpow : α ^ (2 * a) = α ^ (2 * j + v + h) := by
        calc α ^ (2 * a) = (α ^ a) ^ 2 := by rw [mul_comm 2 a, pow_mul]
          _ = -α ^ (2 * j + v) := by linear_combination hr
          _ = α ^ (2 * j + v + h) := by
            rw [← hh_def, ← hq_def]; exact neg_alpha_pow_eq_odd hq hα (2 * j + v)
      have hmod := (alpha_pow_eq_iff_mod hα (2 * a) (2 * j + v + h)).mp hpow
      rw [hq_def] at hmod
      have hdvd2 : 2 ∣ q - 1 := ⟨h, h2.symm⟩
      have hm2 : (2 * a) % 2 = (2 * j + v + h) % 2 := by
        rw [← Nat.mod_mod_of_dvd (2 * a) hdvd2, hmod, Nat.mod_mod_of_dvd _ hdvd2]
      have hodd' : (v + h) % 2 = 1 := Nat.odd_iff.mp hodd
      omega
  rw [hnot_sq]
  rcases (by have := Nat.odd_iff.mp hq; rw [hq_def] at this; omega : q % 4 = 1 ∨ q % 4 = 3) with
    hq1 | hq3
  · rw [deltaOdd_of_mod_four_ne_three (by omega), Nat.odd_iff]
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> (simp; omega)
  · rw [deltaOdd_of_mod_four_eq_three hq3, Nat.odd_iff]
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> (simp; omega)

private lemma monic_quad_sub (F : Type*) [Field F] (b c : F) :
    (X ^ 2 - C b * X + C c : F[X]).Monic := by
  rw [show (X ^ 2 - C b * X + C c : F[X]) = X ^ 2 + C (-b) * X + C c by simp [sub_eq_add_neg]]
  exact monic_quad F (-b) c

private lemma natDegree_quad_sub (F : Type*) [Field F] (b c : F) :
    (X ^ 2 - C b * X + C c : F[X]).natDegree = 2 := by
  rw [show (X ^ 2 - C b * X + C c : F[X]) = X ^ 2 + C (-b) * X + C c by simp [sub_eq_add_neg]]
  exact natDegree_quad F (-b) c

private lemma coeff_one_quad_add {F : Type*} [Semiring F] (b c : F) :
    (X ^ 2 + C b * X + C c : F[X]).coeff 1 = b := by simp [coeff_X_pow]

private lemma coeff_one_quad_sub {F : Type*} [Ring F] (b c : F) :
    (X ^ 2 - C b * X + C c : F[X]).coeff 1 = -b := by simp [coeff_X_pow]

private lemma coeff_one_X_sq_add_C {F : Type*} [Semiring F] (c : F) :
    (X ^ 2 + C c : F[X]).coeff 1 = 0 := by simp [coeff_X_pow]

private lemma isUnit_of_ne_zero_of_natDegree_eq_zero {F : Type*} [Field F] {u : F[X]}
    (hu0 : u ≠ 0) (hud : u.natDegree = 0) : IsUnit u := by
  have hcu := Polynomial.eq_C_of_natDegree_eq_zero hud
  rw [hcu]; exact isUnit_C.mpr (Ne.isUnit fun h0 ↦ hu0 (by rw [hcu, h0, map_zero]))

private lemma irreducible_monic_natDegree_one {F : Type*} [Field F] {p : F[X]}
    (hmon : p.Monic) (hdeg : p.natDegree = 1) : Irreducible p := by
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp [hmon.ne_zero] at hab
  have hb0 : b ≠ 0 := by rintro rfl; simp [hmon.ne_zero] at hab
  have hdab : p.natDegree = a.natDegree + b.natDegree := hab ▸ natDegree_mul ha0 hb0
  rcases (by omega : a.natDegree = 0 ∨ b.natDegree = 0) with ha | hb
  · exact Or.inl (isUnit_of_ne_zero_of_natDegree_eq_zero ha0 ha)
  · exact Or.inr (isUnit_of_ne_zero_of_natDegree_eq_zero hb0 hb)

private lemma prod_monic_irreducible_eq_of_dvd {F : Type*} [Field F]
    {P : F[X]} (hP : P.Monic) (S : Finset (F[X]))
    (hmon : ∀ f ∈ S, f.Monic) (hirr : ∀ f ∈ S, Irreducible f)
    (hdvd : ∀ f ∈ S, f ∣ P) (hdeg : ∑ f ∈ S, f.natDegree = P.natDegree) :
    P = ∏ f ∈ S, f := by
  classical
  have hcop : (S : Set (F[X])).Pairwise IsCoprime := by
    intro f hf g hg hne
    rw [(hirr f hf).coprime_iff_not_dvd]
    intro hfg
    exact hne (eq_of_monic_of_associated (hmon f hf) (hmon g hg)
      ((hirr f hf).associated_of_dvd (hirr g hg) hfg))
  have hprod_mon : (∏ f ∈ S, f).Monic := monic_prod_of_monic S id hmon
  have hprod_deg : (∏ f ∈ S, f).natDegree = P.natDegree :=
    (natDegree_prod_of_monic S id hmon).trans hdeg
  obtain ⟨Q, hQ⟩ := Finset.prod_dvd_of_coprime hcop hdvd
  have hQ0 : Q ≠ 0 := by rintro rfl; rw [mul_zero] at hQ; exact hP.ne_zero hQ
  have hQ_deg : Q.natDegree = 0 := by
    have hdeg_mul := natDegree_mul hprod_mon.ne_zero hQ0
    rw [← hQ, hprod_deg] at hdeg_mul; omega
  have hQ_mon : Q.Monic := hprod_mon.of_mul_monic_left (by rwa [← hQ])
  rw [hQ, eq_one_of_monic_natDegree_zero hQ_mon hQ_deg, mul_one]

/-! ### Explicit factorization of `X^{q+1} - c` (Theorem 2) -/

/-- **Theorem 2 (even `q`, equation `eq1Teo1`)**: for even `q` and any `j : ℕ`,
`X^{q+1} + α^{2j+1} = (X + α^{q/2+j}) ∏_{i ∈ I} (X^2 + α^{i+j} X + α^{2j+1})`. -/
theorem factorization_X_pow_card_add_one_add_alpha_pow_even {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {α : F} (hq : Even (Fintype.card F))
    (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (j : ℕ) :
    X ^ (Fintype.card F + 1) + C (α ^ (2 * j + 1)) =
      (X + C (α ^ (Fintype.card F / 2 + j))) *
        ∏ i ∈ evenIrredSet α (Fintype.card F),
          (X ^ 2 + C (α ^ (i + j)) * X + C (α ^ (2 * j + 1))) := by
  set q := Fintype.card F
  have hchar : CharP F 2 := charP_two_of_even_card hq
  have h2q : 2 * (q / 2) = q := Nat.mul_div_cancel' (even_iff_two_dvd.mp hq)
  set P : F[X] := X ^ (q + 1) + C (α ^ (2 * j + 1))
  set L : F[X] := X + C (α ^ (q / 2 + j))
  let Q : ℕ → F[X] := fun i ↦ X ^ 2 + C (α ^ (i + j)) * X + C (α ^ (2 * j + 1))
  have hP_sub : P = X ^ (q + 1) - C (α ^ (2 * j + 1)) := by
    simp [P, sub_eq_add_neg, CharTwo.neg_eq]
  have hP_mon : P.Monic := by rw [hP_sub]; exact monic_X_pow_sub_C _ (Nat.succ_ne_zero q)
  have hL_mon : L.Monic := monic_X_add_C _
  have hL_irr : Irreducible L := irreducible_monic_natDegree_one hL_mon (natDegree_X_add_C _)
  have hL_dvd : L ∣ P := by
    rw [hP_sub, show L = X - C (α ^ (q / 2 + j)) by simp [L, sub_eq_add_neg, CharTwo.neg_eq],
      dvd_iff_isRoot, IsRoot, eval_sub, eval_X_pow, eval_C, sub_eq_zero]
    have hq2 : 2 ≤ q := Fintype.one_lt_card
    have hsq : (α ^ (q / 2 + j)) ^ 2 = α ^ (2 * j + 1) := by
      rw [← pow_mul, show (q / 2 + j) * 2 = (q - 1) + (2 * j + 1) by omega,
        pow_add, hα.pow_eq_one, one_mul]
    have hexp : (2 * j + 1) * (q / 2) + (q / 2 + j) = (j + 1) * (q - 1) + (2 * j + 1) := by
      have hlin : (2 * j + 1) * (q / 2) + (q / 2 + j) = (j + 1) * (2 * (q / 2)) + j := by ring
      rw [hlin, h2q]; zify [show 1 ≤ q by omega]; ring
    calc (α ^ (q / 2 + j)) ^ (q + 1)
        = (α ^ (q / 2 + j)) ^ (2 * (q / 2) + 1) := by congr 1; omega
      _ = ((α ^ (q / 2 + j)) ^ 2) ^ (q / 2) * α ^ (q / 2 + j) := by rw [pow_add, pow_one, pow_mul]
      _ = α ^ ((2 * j + 1) * (q / 2) + (q / 2 + j)) := by rw [hsq, ← pow_mul, ← pow_add]
      _ = α ^ (2 * j + 1) := by
            rw [hexp, pow_add, mul_comm (j + 1) (q - 1), pow_mul, hα.pow_eq_one, one_pow, one_mul]
  have hQ_irr (i : ℕ) (hi : i ∈ evenIrredSet α q) : Irreducible (Q i) := by
    have hirr0 := (irreducible_quad_even_iff hq hα (mem_evenIrredSet.mp hi).1).mpr hi
    simpa [Q] using (irreducible_quad_alpha_shift_iff hα i j 1).mp (by simpa using hirr0)
  have hQ_inj : Set.InjOn Q (evenIrredSet α q) := by
    intro i₁ hi₁ i₂ hi₂ hqeq
    have hcoeff : (Q i₁).coeff 1 = (Q i₂).coeff 1 := congrArg (fun f ↦ f.coeff 1) hqeq
    simp only [Q, coeff_one_quad_add, pow_add] at hcoeff
    exact hα.pow_inj (mem_evenIrredSet.mp hi₁).1 (mem_evenIrredSet.mp hi₂).1
      (mul_right_cancel₀ (pow_ne_zero j (alpha_ne_zero hα)) hcoeff)
  have hL_not_mem : L ∉ (evenIrredSet α q).image Q := by
    simp only [Finset.mem_image]
    rintro ⟨i, -, hLi⟩
    have hdeg := congrArg natDegree hLi
    rw [natDegree_quad, natDegree_X_add_C] at hdeg; omega
  set S : Finset (F[X]) := insert L ((evenIrredSet α q).image Q)
  have hS_eq : P = ∏ f ∈ S, f := by
    refine prod_monic_irreducible_eq_of_dvd hP_mon S ?_ ?_ ?_ ?_
    · intro f hf; rcases Finset.mem_insert.mp hf with rfl | hf'
      · exact hL_mon
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf'; exact monic_quad F _ _
    · intro f hf; rcases Finset.mem_insert.mp hf with rfl | hf'
      · exact hL_irr
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf'; exact hQ_irr i hi
    · intro f hf; rcases Finset.mem_insert.mp hf with rfl | hf'
      · exact hL_dvd
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf'
        rw [hP_sub]; exact irreducible_quad_dvd_X_pow_card_add_one_sub_C _ _ (hQ_irr i hi)
    · simp only [S, Finset.sum_insert hL_not_mem, Finset.sum_image hQ_inj, hP_sub,
        natDegree_X_pow_sub_C]
      rw [natDegree_X_add_C, Finset.sum_congr rfl (fun i _ ↦ natDegree_quad F _ _),
        Finset.sum_const, smul_eq_mul, card_evenIrredSet hq hα]
      omega
  rw [hS_eq]
  simp only [S, Finset.prod_insert hL_not_mem, Finset.prod_image hQ_inj]
  rfl

/-- Every factor in the even-`q` factorization of `X^{q+1} + α^{2j+1}` is irreducible over `𝔽_q`. -/
theorem irreducible_factors_even {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Even (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (j : ℕ) :
    Irreducible (X + C (α ^ (Fintype.card F / 2 + j)) : F[X]) ∧
      ∀ i ∈ evenIrredSet α (Fintype.card F),
        Irreducible (X ^ 2 + C (α ^ (i + j)) * X + C (α ^ (2 * j + 1)) : F[X]) := by
  refine ⟨irreducible_monic_natDegree_one (monic_X_add_C _) (natDegree_X_add_C _), fun i hi ↦ ?_⟩
  have hirr0 := (irreducible_quad_even_iff hq hα (mem_evenIrredSet.mp hi).1).mpr hi
  simpa using (irreducible_quad_alpha_shift_iff hα i j 1).mp (by simpa using hirr0)

/-- Special case `j = 0`:
`X^{q+1} + α = (X + α^{q/2}) ∏_{i ∈ I} (X^2 + α^i X + α)` for even `q`. -/
theorem factorization_X_pow_card_add_one_add_alpha_even {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {α : F} (hq : Even (Fintype.card F))
    (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    X ^ (Fintype.card F + 1) + C α =
      (X + C (α ^ (Fintype.card F / 2))) *
        ∏ i ∈ evenIrredSet α (Fintype.card F), (X ^ 2 + C (α ^ i) * X + C α) := by
  simpa using factorization_X_pow_card_add_one_add_alpha_pow_even hq hα 0

/-- **Theorem 2 (odd `q`, equation `eq2Teo1`)**: for odd `q`, any `j : ℕ`, and `v < 2`,
`X^{q+1} - α^{2j+v} = η_v^{(2j+v)}(X) μ_{δ ⊕ v}^{(2j+v)}(X) ∏_{i ∈ I_v}
(X^2 + α^{i+j} X + α^{2j+v})(X^2 - α^{i+j} X + α^{2j+v})`. -/
theorem factorization_X_pow_card_add_one_sub_alpha_pow_odd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {α : F} (hq : Odd (Fintype.card F))
    (hα : IsPrimitiveRoot α (Fintype.card F - 1)) (j : ℕ) {v : ℕ} (hv : v < 2) :
    X ^ (Fintype.card F + 1) - C (α ^ (2 * j + v)) =
      etaPoly α v j * muPoly α (if deltaOdd (Fintype.card F) = v then 0 else 1) (2 * j + v) *
        ∏ i ∈ (if v = 0 then oddIrredSetZero α (Fintype.card F)
          else oddIrredSetOne α (Fintype.card F)),
          ((X ^ 2 + C (α ^ (i + j)) * X + C (α ^ (2 * j + v))) *
           (X ^ 2 - C (α ^ (i + j)) * X + C (α ^ (2 * j + v)))) := by
  set q := Fintype.card F
  set h := (q - 1) / 2
  have h2 : 2 * h = q - 1 := two_mul_half_sub_one hq
  have hhpos : 0 < h := half_sub_one_pos hq
  have h2ne0 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hq
  set I_v := if v = 0 then oddIrredSetZero α q else oddIrredSetOne α q
  set w := if deltaOdd q = v then 0 else 1
  set c := α ^ (2 * j + v)
  set P : F[X] := X ^ (q + 1) - C c
  let Qp : ℕ → F[X] := fun i ↦ X ^ 2 + C (α ^ (i + j)) * X + C c
  let Qm : ℕ → F[X] := fun i ↦ X ^ 2 - C (α ^ (i + j)) * X + C c
  have hI_lt (i : ℕ) (hi : i ∈ I_v) : i < h := by
    by_cases hv0 : v = 0
    · simp only [I_v, hv0, ↓reduceIte, mem_oddIrredSetZero] at hi; exact hi.1
    · simp only [I_v, hv0, ↓reduceIte, mem_oddIrredSetOne] at hi; exact hi.1
  have hQp_irr (i : ℕ) (hi : i ∈ I_v) : Irreducible (Qp i) := by
    by_cases hv0 : v = 0
    · simp only [I_v, hv0, ↓reduceIte] at hi
      have hirr0 := (irreducible_quad_odd_zero_iff hq hα i).mpr
        (by rwa [Nat.mod_eq_of_lt (mem_oddIrredSetZero.mp hi).1])
      simpa [Qp, c, hv0] using (irreducible_quad_alpha_shift_iff hα i j 0).mp (by simpa using hirr0)
    · have hv1 : v = 1 := by omega
      simp only [I_v, hv1, Nat.one_ne_zero, ↓reduceIte] at hi
      have hirr0 := (irreducible_quad_odd_one_iff hq hα i).mpr
        (by rwa [Nat.mod_eq_of_lt (mem_oddIrredSetOne.mp hi).1])
      simpa [Qp, c, hv1] using (irreducible_quad_alpha_shift_iff hα i j 1).mp (by simpa using hirr0)
  have hQm_irr (i : ℕ) (hi : i ∈ I_v) : Irreducible (Qm i) := by
    rw [← irreducible_quad_neg_linear_iff]
    simpa [Qp, Qm, sub_eq_add_neg] using hQp_irr i hi
  have hQp_inj : Set.InjOn Qp I_v := by
    intro i₁ hi₁ i₂ hi₂ heq
    have hcoeff : (Qp i₁).coeff 1 = (Qp i₂).coeff 1 := congrArg (fun f ↦ f.coeff 1) heq
    simp only [Qp, coeff_one_quad_add, pow_add] at hcoeff
    exact hα.pow_inj (by have := hI_lt i₁ hi₁; omega) (by have := hI_lt i₂ hi₂; omega)
      (mul_right_cancel₀ (pow_ne_zero j (alpha_ne_zero hα)) hcoeff)
  have hQm_inj : Set.InjOn Qm I_v := by
    intro i₁ hi₁ i₂ hi₂ heq
    have hcoeff : (Qm i₁).coeff 1 = (Qm i₂).coeff 1 := congrArg (fun f ↦ f.coeff 1) heq
    simp only [Qm, coeff_one_quad_sub, neg_inj, pow_add] at hcoeff
    exact hα.pow_inj (by have := hI_lt i₁ hi₁; omega) (by have := hI_lt i₂ hi₂; omega)
      (mul_right_cancel₀ (pow_ne_zero j (alpha_ne_zero hα)) hcoeff)
  have hQp_Qm_disj : Disjoint (I_v.image Qp) (I_v.image Qm) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_image]
    rintro _ ⟨i₁, hi₁, rfl⟩ ⟨i₂, hi₂, heq⟩
    have hcoeff : (Qm i₂).coeff 1 = (Qp i₁).coeff 1 := congrArg (fun f ↦ f.coeff 1) heq
    simp only [Qm, Qp, coeff_one_quad_sub, coeff_one_quad_add] at hcoeff
    have hpow : α ^ i₁ = α ^ (i₂ + h) := by
      rw [← neg_alpha_pow_eq_odd hq hα i₂]
      apply mul_right_cancel₀ (pow_ne_zero j (alpha_ne_zero hα))
      calc α ^ i₁ * α ^ j = -(α ^ (i₂ + j)) := (pow_add _ _ _).symm.trans hcoeff.symm
        _ = -(α ^ i₂) * α ^ j := by rw [pow_add]; ring
    have := hα.pow_inj (by have := hI_lt i₁ hi₁; omega) (by have := hI_lt i₂ hi₂; omega) hpow
    have := hI_lt i₁ hi₁; omega
  set S_quad : Finset (F[X]) := I_v.image Qp ∪ I_v.image Qm
  have hS_quad_prod : ∏ f ∈ S_quad, f = ∏ i ∈ I_v, (Qp i * Qm i) := by
    rw [Finset.prod_union hQp_Qm_disj, Finset.prod_image hQp_inj, Finset.prod_image hQm_inj,
      Finset.prod_mul_distrib]
  have hS_quad_deg : ∑ f ∈ S_quad, f.natDegree = 4 * I_v.card := by
    rw [Finset.sum_union hQp_Qm_disj, Finset.sum_image hQp_inj, Finset.sum_image hQm_inj,
      Finset.sum_congr rfl (fun i _ ↦ natDegree_quad F _ _),
      Finset.sum_congr rfl (fun i _ ↦ natDegree_quad_sub F _ _)]
    simp only [Finset.sum_const, smul_eq_mul]; ring
  set M₀ : F[X] := X ^ 2 + C c
  set S_mu : Finset (F[X]) := if w = 1 then {M₀} else ∅
  have hM₀_not_mem : M₀ ∉ S_quad := by
    simp only [S_quad, Finset.mem_union, Finset.mem_image]
    rintro (⟨i, _, heq⟩ | ⟨i, _, heq⟩) <;>
      (have hcoeff := congrArg (fun f ↦ f.coeff 1) heq
       simp only [Qp, Qm, M₀, coeff_one_quad_add, coeff_one_quad_sub,
         coeff_one_X_sq_add_C, neg_eq_zero] at hcoeff
       exact pow_ne_zero _ (alpha_ne_zero hα) hcoeff)
  have hS_mu_disj : Disjoint S_mu S_quad := by
    by_cases hw1 : w = 1 <;> simp [S_mu, hw1, hM₀_not_mem]
  have hS_mu_prod : ∏ f ∈ S_mu, f = muPoly α w (2 * j + v) := by
    by_cases hw1 : w = 1 <;> simp [S_mu, hw1, M₀, c]
  set L₁ : F[X] := X + C (α ^ j); set L₂ : F[X] := X - C (α ^ j)
  have hL_ne : L₁ ≠ L₂ := by
    intro heq
    have h0 := congrArg (fun f ↦ f.eval 0) heq
    simp only [L₁, L₂, eval_add, eval_sub, eval_X, eval_C, zero_add, zero_sub] at h0
    rcases mul_eq_zero.mp (by linear_combination h0 : (2 : F) * α ^ j = 0) with h2z | hjz
    · exact h2ne0 h2z
    · exact pow_ne_zero j (alpha_ne_zero hα) hjz
  have hdeg1_not_mem {L : F[X]} (hL : L.natDegree = 1) : L ∉ S_mu ∪ S_quad := by
    simp only [S_mu, S_quad, Finset.mem_union, Finset.mem_image]
    rintro (hmu | ⟨i, _, heq⟩ | ⟨i, _, heq⟩)
    · by_cases hw1 : w = 1
      · simp only [hw1, ↓reduceIte, Finset.mem_singleton] at hmu
        have hdeg := congrArg natDegree hmu
        rw [hL, show M₀ = X ^ 2 + C 0 * X + C c by simp [M₀], natDegree_quad] at hdeg; omega
      · simp [hw1] at hmu
    · have hdeg := congrArg natDegree heq; rw [natDegree_quad, hL] at hdeg; omega
    · have hdeg := congrArg natDegree heq; rw [natDegree_quad_sub, hL] at hdeg; omega
  set S_eta : Finset (F[X]) := if v = 0 then {L₁, L₂} else ∅
  have hS_eta_disj : Disjoint S_eta (S_mu ∪ S_quad) := by
    by_cases hv0 : v = 0
    · simp only [S_eta, hv0, ↓reduceIte, Finset.disjoint_insert_left,
        Finset.disjoint_singleton_left]
      exact ⟨hdeg1_not_mem (natDegree_X_add_C _), hdeg1_not_mem (natDegree_X_sub_C _)⟩
    · simp [S_eta, hv0]
  have hS_eta_prod : ∏ f ∈ S_eta, f = etaPoly α v j := by
    by_cases hv0 : v = 0
    · simp only [S_eta, hv0, ↓reduceIte, Finset.prod_pair hL_ne, L₁, L₂, etaPoly_zero]
    · simp [S_eta, hv0, etaPoly_of_ne_zero]
  set S : Finset (F[X]) := S_eta ∪ (S_mu ∪ S_quad)
  have hS_prop : ∀ f ∈ S, f.Monic ∧ Irreducible f ∧ f ∣ P := by
    intro f hf; simp only [S, Finset.mem_union] at hf
    rcases hf with hf_eta | hf_mu | hf_quad
    · by_cases hv0 : v = 0
      · simp only [S_eta, hv0, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hf_eta
        have hpow_q1 : (α ^ j) ^ (q + 1) = c := by
          calc (α ^ j) ^ (q + 1) = (α ^ (q - 1)) ^ j * (α ^ j) ^ 2 := by
                rw [show q + 1 = (q - 1) + 2 by omega, pow_add, ← pow_mul, mul_comm j, pow_mul]
            _ = c := by rw [hα.pow_eq_one, one_pow, one_mul, ← pow_mul, mul_comm j 2]; simp [c, hv0]
        rcases hf_eta with rfl | rfl
        · refine ⟨monic_X_add_C _,
            irreducible_monic_natDegree_one (monic_X_add_C _) (natDegree_X_add_C _), ?_⟩
          rw [show L₁ = X - C (-(α ^ j)) by simp [L₁, sub_eq_add_neg], dvd_iff_isRoot, IsRoot,
            eval_sub, eval_X_pow, eval_C, sub_eq_zero, (hq.add_odd odd_one).neg_pow]
          exact hpow_q1
        · refine ⟨monic_X_sub_C _,
            irreducible_monic_natDegree_one (monic_X_sub_C _) (natDegree_X_sub_C _), ?_⟩
          rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_X_pow, eval_C, sub_eq_zero]; exact hpow_q1
      · simp [S_eta, hv0] at hf_eta
    · by_cases hw1 : w = 1
      · simp only [S_mu, hw1, ↓reduceIte, Finset.mem_singleton] at hf_mu; subst hf_mu
        have hform : M₀ = X ^ 2 + C 0 * X + C (α ^ (2 * j + v)) := by simp [M₀, c]
        have hirrM : Irreducible M₀ := (irreducible_X_sq_add_alpha_pow_iff hq hα j hv).mpr hw1
        refine ⟨by rw [hform]; exact monic_quad F _ _, hirrM, ?_⟩
        rw [hform]
        exact irreducible_quad_dvd_X_pow_card_add_one_sub_C 0 _ (by simpa [hform] using hirrM)
      · simp [S_mu, hw1] at hf_mu
    · simp only [S_quad, Finset.mem_union, Finset.mem_image] at hf_quad
      rcases hf_quad with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact ⟨monic_quad F _ _, hQp_irr i hi,
          irreducible_quad_dvd_X_pow_card_add_one_sub_C _ _ (hQp_irr i hi)⟩
      · have hsub : Qm i = X ^ 2 + C (-(α ^ (i + j))) * X + C c := by simp [Qm, sub_eq_add_neg]
        refine ⟨monic_quad_sub F _ _, hQm_irr i hi, ?_⟩
        rw [hsub]
        exact irreducible_quad_dvd_X_pow_card_add_one_sub_C _ _ (by simpa [hsub] using hQm_irr i hi)
  have hS_eq : P = ∏ f ∈ S, f := by
    refine prod_monic_irreducible_eq_of_dvd (monic_X_pow_sub_C c (Nat.succ_ne_zero q)) S
      (fun f hf ↦ (hS_prop f hf).1) (fun f hf ↦ (hS_prop f hf).2.1)
      (fun f hf ↦ (hS_prop f hf).2.2) ?_
    simp only [S, Finset.sum_union hS_eta_disj, Finset.sum_union hS_mu_disj, hS_quad_deg,
      natDegree_X_pow_sub_C c]
    have hdeg_eta : ∑ f ∈ S_eta, f.natDegree = if v = 0 then 2 else 0 := by
      by_cases hv0 : v = 0
      · simp only [S_eta, hv0, ↓reduceIte, Finset.sum_pair hL_ne, L₁, L₂, natDegree_X_add_C,
          natDegree_X_sub_C]
      · simp [S_eta, hv0]
    have hdeg_mu : ∑ f ∈ S_mu, f.natDegree = if w = 1 then 2 else 0 := by
      by_cases hw1 : w = 1
      · simp only [S_mu, hw1, ↓reduceIte, Finset.sum_singleton]
        rw [show M₀ = X ^ 2 + C 0 * X + C c by simp [M₀], natDegree_quad]
      · simp [S_mu, hw1]
    have hIv_card : I_v.card = if v = 0 then h - (q - 1 + 3) / 4 else h - (q - 1) / 4 := by
      by_cases hv0 : v = 0
      · simp only [I_v, hv0, ↓reduceIte]; exact card_oddIrredSetZero hq hα
      · simp only [I_v, hv0, ↓reduceIte]; exact card_oddIrredSetOne hq hα
    rw [hdeg_eta, hdeg_mu, hIv_card]
    rcases (by have := Nat.odd_iff.mp hq; omega : q % 4 = 1 ∨ q % 4 = 3) with hq1 | hq3
    · have hd0 : deltaOdd q = 0 := deltaOdd_of_mod_four_ne_three (by omega)
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> (simp [w, hd0]; omega)
    · have hd1 : deltaOdd q = 1 := deltaOdd_of_mod_four_eq_three hq3
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> (simp [w, hd1]; omega)
  rw [hS_eq]
  simp only [S, Finset.prod_union hS_eta_disj, Finset.prod_union hS_mu_disj, hS_eta_prod,
    hS_mu_prod, hS_quad_prod, mul_assoc]
  rfl

/-- Every non-unit factor in the odd-`q` factorization of `X^{q+1} - α^{2j+v}` is irreducible over
`𝔽_q`. -/
theorem irreducible_factors_odd {F : Type*} [Field F] [Fintype F] [DecidableEq F] {α : F}
    (hq : Odd (Fintype.card F)) (hα : IsPrimitiveRoot α (Fintype.card F - 1))
    (j : ℕ) {v : ℕ} (hv : v < 2) :
    (v = 0 →
      Irreducible (X + C (α ^ j) : F[X]) ∧ Irreducible (X - C (α ^ j) : F[X])) ∧
    ((if deltaOdd (Fintype.card F) = v then 0 else 1) = 1 →
      Irreducible (X ^ 2 + C (α ^ (2 * j + v)) : F[X])) ∧
    ∀ i ∈ (if v = 0 then oddIrredSetZero α (Fintype.card F)
      else oddIrredSetOne α (Fintype.card F)),
      Irreducible (X ^ 2 + C (α ^ (i + j)) * X + C (α ^ (2 * j + v)) : F[X]) ∧
      Irreducible (X ^ 2 - C (α ^ (i + j)) * X + C (α ^ (2 * j + v)) : F[X]) := by
  refine ⟨fun _ ↦ ⟨irreducible_monic_natDegree_one (monic_X_add_C _) (natDegree_X_add_C _),
      irreducible_monic_natDegree_one (monic_X_sub_C _) (natDegree_X_sub_C _)⟩,
    fun hw ↦ (irreducible_X_sq_add_alpha_pow_iff hq hα j hv).mpr hw, fun i hi ↦ ?_⟩
  have hirr_plus : Irreducible (X ^ 2 + C (α ^ (i + j)) * X + C (α ^ (2 * j + v)) : F[X]) := by
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · simp only [↓reduceIte] at hi
      have hirr0 := (irreducible_quad_odd_zero_iff hq hα i).mpr
        (by rwa [Nat.mod_eq_of_lt (mem_oddIrredSetZero.mp hi).1])
      simpa using (irreducible_quad_alpha_shift_iff hα i j 0).mp (by simpa using hirr0)
    · simp only [Nat.one_ne_zero, ↓reduceIte] at hi
      have hirr0 := (irreducible_quad_odd_one_iff hq hα i).mpr
        (by rwa [Nat.mod_eq_of_lt (mem_oddIrredSetOne.mp hi).1])
      simpa using (irreducible_quad_alpha_shift_iff hα i j 1).mp (by simpa using hirr0)
  refine ⟨hirr_plus, ?_⟩
  rw [← irreducible_quad_neg_linear_iff]; simpa [sub_eq_add_neg] using hirr_plus

/-- Special case `j = 0, v = 0`:
`X^{q+1} - 1 = (X + 1)(X - 1) μ_δ^{(0)}(X) ∏_{i ∈ I₀} (X^2 + α^i X + 1)(X^2 - α^i X + 1)`
for odd `q`. -/
theorem factorization_X_pow_card_add_one_sub_one_odd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {α : F} (hq : Odd (Fintype.card F))
    (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    X ^ (Fintype.card F + 1) - 1 =
      (X + 1) * (X - 1) * muPoly α (deltaOdd (Fintype.card F)) 0 *
        ∏ i ∈ oddIrredSetZero α (Fintype.card F),
          ((X ^ 2 + C (α ^ i) * X + 1) * (X ^ 2 - C (α ^ i) * X + 1)) := by
  have hdelta : (if deltaOdd (Fintype.card F) = 0 then 0 else 1) = deltaOdd (Fintype.card F) := by
    by_cases hmod : Fintype.card F % 4 = 3 <;> simp [hmod]
  simpa [hdelta] using
    factorization_X_pow_card_add_one_sub_alpha_pow_odd hq hα 0 (v := 0) (by decide)

/-- Special case `j = 0, v = 1`:
`X^{q+1} - α = μ_{δ ⊕ 1}^{(1)}(X) ∏_{i ∈ I₁} (X^2 + α^i X + α)(X^2 - α^i X + α)` for odd `q`. -/
theorem factorization_X_pow_card_add_one_sub_alpha_odd {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {α : F} (hq : Odd (Fintype.card F))
    (hα : IsPrimitiveRoot α (Fintype.card F - 1)) :
    X ^ (Fintype.card F + 1) - C α =
      muPoly α (if deltaOdd (Fintype.card F) = 1 then 0 else 1) 1 *
        ∏ i ∈ oddIrredSetOne α (Fintype.card F),
          ((X ^ 2 + C (α ^ i) * X + C α) * (X ^ 2 - C (α ^ i) * X + C α)) := by
  simpa using factorization_X_pow_card_add_one_sub_alpha_pow_odd hq hα 0 (v := 1) (by decide)

end

end Papers.arxiv_2506_11349
