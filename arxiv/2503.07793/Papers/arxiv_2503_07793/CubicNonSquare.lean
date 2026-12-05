module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen Cung, Son Duong Hong, "On the
   largest prime divisor of polynomial and related problem", arXiv:2503.07793,
   https://arxiv.org/abs/2503.07793. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2503_07793.DivisibilityLemmas

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Square Discriminant Step for the Iterated Cubic Schinzel Construction

This module formalizes the non-square discriminant step of Section 3.2 (and Section 3.3, Case 1)
of Cung and Duong Hong (`arXiv:2503.07793v1`), under standard Lean axioms. Iterating the cubic
Schinzel factorization on $R$ and $S$ yields $g(x) = A x^2 - B x + 2l$ and
$h(x) = C x^2 - D x + 2l$. Tracking top terms (`HasTopTerm`) and evaluating rescaled
$k$-polynomials at $L = 3 / (16 a^2 k)$ over $\mathbb{Q}$ rules out $A(l) C(l) = E(l)^2$ via
`exists_sq_of_eventually_isSquare_eval` without expanding degree-$24$ polynomials.

## Main declarations

- `Papers.arxiv_2503_07793.cubicLeadA`, `cubicLinB`, `cubicLeadC`, `cubicLinD`.
- `Papers.arxiv_2503_07793.cubicSchinzelFactor_comp_inner_eq_mul`,
  `cubicSchinzelCofactor_comp_inner_eq_mul`.
- `Papers.arxiv_2503_07793.cubic_schinzel_iter_pos_of_ge`,
  `Papers.arxiv_2503_07793.exists_cubic_schinzel_nonSquare`.

## Source correspondence & formalization notes

- `main.tex`, Section 3.2 (lines 171–200), Section 3.3, Case 1
  (lines 228–236). Evaluating at $3 / (16 a^2 k)$ avoids the unjustified linear-factor inference at
  line 196.
-/

open scoped BigOperators Polynomial
open Polynomial Finset

namespace Papers.arxiv_2503_07793

/-! ### 1. Top-Term Tracking for High-Degree Integer Polynomials -/

private def HasTopTerm (p : ℤ[X]) (d : ℕ) (c : ℤ) : Prop := p.natDegree ≤ d ∧ p.coeff d = c

private lemma hasTopTerm_C_mul_X_pow (c : ℤ) (d : ℕ) : HasTopTerm (C c * X ^ d) d c :=
  ⟨natDegree_C_mul_X_pow_le c d, by simp⟩

private lemma hasTopTerm_C_mul_X (c : ℤ) : HasTopTerm (C c * X) 1 c := by
  rw [← pow_one (X : ℤ[X])]; exact hasTopTerm_C_mul_X_pow c 1

private lemma hasTopTerm_C (c : ℤ) : HasTopTerm (C c) 0 c := ⟨by simp, by simp⟩

private lemma hasTopTerm_add {p q : ℤ[X]} {d : ℕ} {c₁ c₂ : ℤ} (hp : HasTopTerm p d c₁)
    (hq : HasTopTerm q d c₂) : HasTopTerm (p + q) d (c₁ + c₂) :=
  ⟨le_trans (natDegree_add_le p q) (max_le hp.1 hq.1), by rw [coeff_add, hp.2, hq.2]⟩

private lemma hasTopTerm_neg {p : ℤ[X]} {d : ℕ} {c : ℤ} (hp : HasTopTerm p d c) :
    HasTopTerm (-p) d (-c) := ⟨by rw [natDegree_neg]; exact hp.1, by rw [coeff_neg, hp.2]⟩

private lemma hasTopTerm_sub {p q : ℤ[X]} {d : ℕ} {c₁ c₂ : ℤ} (hp : HasTopTerm p d c₁)
    (hq : HasTopTerm q d c₂) : HasTopTerm (p - q) d (c₁ - c₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact hasTopTerm_add hp (hasTopTerm_neg hq)

private lemma hasTopTerm_weaken {q : ℤ[X]} {d' d : ℕ} {c' : ℤ} (hq : HasTopTerm q d' c')
    (hd : d' < d) : HasTopTerm q d 0 :=
  have hlt : q.natDegree < d := lt_of_le_of_lt hq.1 hd
  ⟨hlt.le, coeff_eq_zero_of_natDegree_lt hlt⟩

private lemma hasTopTerm_sub_of_natDegree_lt {p q : ℤ[X]} {d : ℕ} {c : ℤ}
    (hp : HasTopTerm p d c) (hq : q.natDegree < d) : HasTopTerm (p - q) d c := by
  simpa using hasTopTerm_sub hp ⟨hq.le, coeff_eq_zero_of_natDegree_lt hq⟩

private lemma hasTopTerm_mul {p q : ℤ[X]} {d₁ d₂ : ℕ} {c₁ c₂ : ℤ} (hp : HasTopTerm p d₁ c₁)
    (hq : HasTopTerm q d₂ c₂) : HasTopTerm (p * q) (d₁ + d₂) (c₁ * c₂) := by
  refine ⟨le_trans natDegree_mul_le (add_le_add hp.1 hq.1), ?_⟩
  rw [coeff_mul, Finset.sum_eq_single (d₁, d₂)]
  · rw [hp.2, hq.2]
  · rintro ⟨i, j⟩ hij hne; rw [Finset.mem_antidiagonal] at hij
    have hlt : d₁ < i ∨ d₂ < j := by
      by_contra hnot; push Not at hnot; exact hne (Prod.ext (by omega) (by omega))
    rcases hlt with hi | hj
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp.1 hi), zero_mul]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq.1 hj), mul_zero]
  · intro hnot; simp at hnot

private lemma hasTopTerm_pow {p : ℤ[X]} {d : ℕ} {c : ℤ} (hp : HasTopTerm p d c) :
    ∀ n : ℕ, HasTopTerm (p ^ n) (n * d) (c ^ n)
  | 0 => ⟨by simp, by simp⟩
  | n + 1 => by rw [pow_succ, pow_succ, Nat.succ_mul]; exact hasTopTerm_mul (hasTopTerm_pow hp n) hp

private lemma hasTopTerm_deg {p : ℤ[X]} {d : ℕ} (d' : ℕ) {c : ℤ} (hp : HasTopTerm p d c)
    (hd : d = d') : HasTopTerm p d' c := hd ▸ hp

private lemma hasTopTerm_coeff {p : ℤ[X]} {d : ℕ} {c c' : ℤ} (hc : c = c')
    (hp : HasTopTerm p d c) : HasTopTerm p d c' := hc ▸ hp

private lemma exists_nat_forall_ge_eval_pos_of_hasTopTerm {p : ℤ[X]} {d : ℕ} {c : ℤ}
    (hp : HasTopTerm p d c) (hc : 0 < c) :
    p.natDegree = d ∧ 0 < p.leadingCoeff ∧ ∃ K : ℕ, ∀ k ≥ K, 0 < p.eval (k : ℤ) := by
  have hdeg : p.natDegree = d :=
    le_antisymm hp.1 (le_natDegree_of_ne_zero (by rw [hp.2]; exact hc.ne'))
  have hlead : p.leadingCoeff = c := by rw [leadingCoeff, hdeg, hp.2]
  refine ⟨hdeg, by rwa [hlead], ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, fun k _ ↦ by simpa [eval_eq_sum_range, hdeg, hp.2] using hc⟩
  · set B : ℤ := ∑ j ∈ Finset.range d, |p.coeff j|
    refine ⟨B.toNat + 1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast (by omega : 0 < k)
    have hk_gt : B < (k : ℤ) := by
      linarith [Int.self_le_toNat B, (by exact_mod_cast hk : (B.toNat : ℤ) + 1 ≤ k)]
    rw [eval_eq_sum_range, hdeg, Finset.sum_range_succ, hp.2]
    have habs : |∑ j ∈ Finset.range d, p.coeff j * (k : ℤ) ^ j| ≤ B * (k : ℤ) ^ (d - 1) :=
      calc |∑ j ∈ Finset.range d, p.coeff j * (k : ℤ) ^ j|
        _ ≤ ∑ j ∈ Finset.range d, |p.coeff j * (k : ℤ) ^ j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range d, |p.coeff j| * (k : ℤ) ^ j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (pow_nonneg hk_pos.le j)]
        _ ≤ ∑ j ∈ Finset.range d, |p.coeff j| * (k : ℤ) ^ (d - 1) :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (pow_le_pow_right₀
            (by exact_mod_cast (by omega : 1 ≤ k)) (by have := Finset.mem_range.mp hj; omega))
            (abs_nonneg _)
        _ = B * (k : ℤ) ^ (d - 1) := by rw [← Finset.sum_mul]
    have hpow_gt : B * (k : ℤ) ^ (d - 1) < (k : ℤ) ^ d := by
      conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      exact mul_lt_mul_of_pos_right hk_gt (pow_pos hk_pos (d - 1))
    nlinarith [pow_pos hk_pos d, (abs_le.mp habs).1]

/-! ### 2. Iterated Cubic Schinzel Coefficients and Composition Identities -/

public section

/-- Iterated leading coefficient $A(k, l)$ in $g(x) = A x^2 - B x + 2l$. -/
def cubicLeadA (a b c d k l : ℤ) : ℤ :=
  cubicSchinzelLeadCoeff (4 * a ^ 2 * cubicSchinzelLeadCoeff a b c d k)
    (4 * a ^ 2 * cubicSchinzelLinCoeff a b c k) (2 * a * (6 * a * k + b)) (-1) l

/-- Definitional unfolding of `cubicLeadA`. -/
theorem cubicLeadA_def (a b c d k l : ℤ) : cubicLeadA a b c d k l =
    cubicSchinzelLeadCoeff (4 * a ^ 2 * cubicSchinzelLeadCoeff a b c d k)
      (4 * a ^ 2 * cubicSchinzelLinCoeff a b c k) (2 * a * (6 * a * k + b)) (-1) l := by rfl

/-- Iterated linear coefficient $B(k, l)$ in $g(x) = A x^2 - B x + 2l$. -/
def cubicLinB (a b c d k l : ℤ) : ℤ :=
  -cubicSchinzelLinCoeff (4 * a ^ 2 * cubicSchinzelLeadCoeff a b c d k)
    (4 * a ^ 2 * cubicSchinzelLinCoeff a b c k) (2 * a * (6 * a * k + b)) l

/-- Definitional unfolding of `cubicLinB`. -/
theorem cubicLinB_def (a b c d k l : ℤ) : cubicLinB a b c d k l =
    -cubicSchinzelLinCoeff (4 * a ^ 2 * cubicSchinzelLeadCoeff a b c d k)
      (4 * a ^ 2 * cubicSchinzelLinCoeff a b c k) (2 * a * (6 * a * k + b)) l := by rfl

/-- Iterated leading coefficient $C(k, l)$ in $h(x) = C x^2 - D x + 2l$. -/
noncomputable def cubicLeadC (a b c d k l : ℤ) : ℤ :=
  cubicSchinzelLeadCoeff ((cubicSchinzelCofactor a b c d k).coeff 3)
    ((cubicSchinzelCofactor a b c d k).coeff 2) ((cubicSchinzelCofactor a b c d k).coeff 1)
    ((cubicSchinzelCofactor a b c d k).coeff 0) l

/-- Definitional unfolding of `cubicLeadC`. -/
theorem cubicLeadC_def (a b c d k l : ℤ) : cubicLeadC a b c d k l =
    cubicSchinzelLeadCoeff ((cubicSchinzelCofactor a b c d k).coeff 3)
      ((cubicSchinzelCofactor a b c d k).coeff 2) ((cubicSchinzelCofactor a b c d k).coeff 1)
      ((cubicSchinzelCofactor a b c d k).coeff 0) l := by rfl

/-- Iterated linear coefficient $D(k, l)$ in $h(x) = C x^2 - D x + 2l$. -/
noncomputable def cubicLinD (a b c d k l : ℤ) : ℤ :=
  -cubicSchinzelLinCoeff ((cubicSchinzelCofactor a b c d k).coeff 3)
    ((cubicSchinzelCofactor a b c d k).coeff 2) ((cubicSchinzelCofactor a b c d k).coeff 1) l

/-- Definitional unfolding of `cubicLinD`. -/
theorem cubicLinD_def (a b c d k l : ℤ) : cubicLinD a b c d k l =
    -cubicSchinzelLinCoeff ((cubicSchinzelCofactor a b c d k).coeff 3)
      ((cubicSchinzelCofactor a b c d k).coeff 2) ((cubicSchinzelCofactor a b c d k).coeff 1)
      l := by rfl

/-- Express `cubicLeadA` directly via the coefficients of `cubicSchinzelFactor a b c d k`. -/
theorem cubicLeadA_eq_factor_coeff (a b c d k l : ℤ) : cubicLeadA a b c d k l =
    cubicSchinzelLeadCoeff ((cubicSchinzelFactor a b c d k).coeff 3)
      ((cubicSchinzelFactor a b c d k).coeff 2) ((cubicSchinzelFactor a b c d k).coeff 1)
      ((cubicSchinzelFactor a b c d k).coeff 0) l := by simp [cubicLeadA_def]

/-- Express `cubicLinB` directly via the coefficients of `cubicSchinzelFactor a b c d k`. -/
theorem cubicLinB_eq_factor_coeff (a b c d k l : ℤ) : cubicLinB a b c d k l =
    -cubicSchinzelLinCoeff ((cubicSchinzelFactor a b c d k).coeff 3)
      ((cubicSchinzelFactor a b c d k).coeff 2) ((cubicSchinzelFactor a b c d k).coeff 1) l := by
  simp [cubicLinB_def]

/-- Iterated quadratic $g(x) = A x^2 - B x + 2l$ as `cubicSchinzelInner` on `R`. -/
theorem cubicSchinzelInner_factorCoeffs_eq (a b c d k l : ℤ) :
    cubicSchinzelInner ((cubicSchinzelFactor a b c d k).coeff 3)
        ((cubicSchinzelFactor a b c d k).coeff 2) ((cubicSchinzelFactor a b c d k).coeff 1)
        ((cubicSchinzelFactor a b c d k).coeff 0) l =
      C (cubicLeadA a b c d k l) * X ^ 2 - C (cubicLinB a b c d k l) * X + C (2 * l) := by
  rw [cubicSchinzelInner_def, ← cubicLeadA_eq_factor_coeff, cubicLinB_eq_factor_coeff]
  simp [sub_eq_add_neg]

/-- Iterated quadratic $h(x) = C x^2 - D x + 2l$ as `cubicSchinzelInner` on `S`. -/
theorem cubicSchinzelInner_cofactorCoeffs_eq (a b c d k l : ℤ) :
    cubicSchinzelInner ((cubicSchinzelCofactor a b c d k).coeff 3)
        ((cubicSchinzelCofactor a b c d k).coeff 2) ((cubicSchinzelCofactor a b c d k).coeff 1)
        ((cubicSchinzelCofactor a b c d k).coeff 0) l =
      C (cubicLeadC a b c d k l) * X ^ 2 - C (cubicLinD a b c d k l) * X + C (2 * l) := by
  rw [cubicSchinzelInner_def, ← cubicLeadC_def, cubicLinD_def]; simp [sub_eq_add_neg]

/-- Composition factorization $R(g(x)) = R_1(x) R_2(x)$ in $\mathbb{Z}[X]$. -/
theorem cubicSchinzelFactor_comp_inner_eq_mul (a b c d k l : ℤ) :
    (cubicSchinzelFactor a b c d k).comp
        (C (cubicLeadA a b c d k l) * X ^ 2 - C (cubicLinB a b c d k l) * X + C (2 * l)) =
      cubicSchinzelFactor ((cubicSchinzelFactor a b c d k).coeff 3)
          ((cubicSchinzelFactor a b c d k).coeff 2) ((cubicSchinzelFactor a b c d k).coeff 1)
          ((cubicSchinzelFactor a b c d k).coeff 0) l *
        cubicSchinzelCofactor ((cubicSchinzelFactor a b c d k).coeff 3)
          ((cubicSchinzelFactor a b c d k).coeff 2) ((cubicSchinzelFactor a b c d k).coeff 1)
          ((cubicSchinzelFactor a b c d k).coeff 0) l := by
  have hR : cubicSchinzelFactor a b c d k = C ((cubicSchinzelFactor a b c d k).coeff 3) * X ^ 3 +
      C ((cubicSchinzelFactor a b c d k).coeff 2) * X ^ 2 +
      C ((cubicSchinzelFactor a b c d k).coeff 1) * X +
      C ((cubicSchinzelFactor a b c d k).coeff 0) := by
    conv_lhs => rw [cubicSchinzelFactor_def]
    simp [sub_eq_add_neg]
  rw [← cubicSchinzelInner_factorCoeffs_eq]; conv_lhs => arg 1; rw [hR]
  exact cubic_comp_schinzel_eq_mul _ _ _ _ l

/-- Composition factorization $S(h(x)) = S_1(x) S_2(x)$ in $\mathbb{Z}[X]$. -/
theorem cubicSchinzelCofactor_comp_inner_eq_mul (a b c d k l : ℤ) :
    (cubicSchinzelCofactor a b c d k).comp
        (C (cubicLeadC a b c d k l) * X ^ 2 - C (cubicLinD a b c d k l) * X + C (2 * l)) =
      cubicSchinzelFactor ((cubicSchinzelCofactor a b c d k).coeff 3)
          ((cubicSchinzelCofactor a b c d k).coeff 2) ((cubicSchinzelCofactor a b c d k).coeff 1)
          ((cubicSchinzelCofactor a b c d k).coeff 0) l *
        cubicSchinzelCofactor ((cubicSchinzelCofactor a b c d k).coeff 3)
          ((cubicSchinzelCofactor a b c d k).coeff 2) ((cubicSchinzelCofactor a b c d k).coeff 1)
          ((cubicSchinzelCofactor a b c d k).coeff 0) l := by
  have hS : cubicSchinzelCofactor a b c d k =
      C ((cubicSchinzelCofactor a b c d k).coeff 3) * X ^ 3 +
        C ((cubicSchinzelCofactor a b c d k).coeff 2) * X ^ 2 +
        C ((cubicSchinzelCofactor a b c d k).coeff 1) * X +
        C ((cubicSchinzelCofactor a b c d k).coeff 0) := by
    conv_lhs => rw [cubicSchinzelCofactor_def]; dsimp only
    simp only [cubicSchinzelCofactor_coeff_three, cubicSchinzelCofactor_coeff_two,
      cubicSchinzelCofactor_coeff_one, cubicSchinzelCofactor_coeff_zero]
    rw [show 2 * a * (6 * a * k + b) * -(8 * a * k ^ 3 + 4 * b * k ^ 2 + 2 * c * k + d) -
          (12 * a * k ^ 2 + 4 * b * k + c) * cubicSchinzelLinCoeff a b c k =
        -(2 * a * (6 * a * k + b) * (8 * a * k ^ 3 + 4 * b * k ^ 2 + 2 * c * k + d) +
          (12 * a * k ^ 2 + 4 * b * k + c) * cubicSchinzelLinCoeff a b c k) by ring]
  rw [← cubicSchinzelInner_cofactorCoeffs_eq]; conv_lhs => arg 1; rw [hS]
  exact cubic_comp_schinzel_eq_mul _ _ _ _ l

/-- For any `aR > 0` and `aS > 0`, all sufficiently large `l : ℕ` make `cubicSchinzelLeadCoeff`
positive, `-cubicSchinzelLinCoeff` positive, and all inner/factor/cofactor polynomials for
`(aR, bR, cR, dR, l)` and `(aS, bS, cS, dS, l)` have degrees `2`/`3` and positive leading
coefficients. -/
theorem cubic_schinzel_iter_pos_of_ge {aR bR cR dR aS bS cS dS : ℤ}
    (haR : 0 < aR) (haS : 0 < aS) :
    ∃ L : ℕ, ∀ l ≥ L,
      0 < cubicSchinzelLeadCoeff aR bR cR dR (l : ℤ) ∧
      0 < -cubicSchinzelLinCoeff aR bR cR (l : ℤ) ∧
      0 < cubicSchinzelLeadCoeff aS bS cS dS (l : ℤ) ∧
      0 < -cubicSchinzelLinCoeff aS bS cS (l : ℤ) ∧
      (cubicSchinzelInner aR bR cR dR (l : ℤ)).natDegree = 2 ∧
      0 < (cubicSchinzelInner aR bR cR dR (l : ℤ)).leadingCoeff ∧
      (cubicSchinzelFactor aR bR cR dR (l : ℤ)).natDegree = 3 ∧
      0 < (cubicSchinzelFactor aR bR cR dR (l : ℤ)).leadingCoeff ∧
      (cubicSchinzelCofactor aR bR cR dR (l : ℤ)).natDegree = 3 ∧
      0 < (cubicSchinzelCofactor aR bR cR dR (l : ℤ)).leadingCoeff ∧
      (cubicSchinzelInner aS bS cS dS (l : ℤ)).natDegree = 2 ∧
      0 < (cubicSchinzelInner aS bS cS dS (l : ℤ)).leadingCoeff ∧
      (cubicSchinzelFactor aS bS cS dS (l : ℤ)).natDegree = 3 ∧
      0 < (cubicSchinzelFactor aS bS cS dS (l : ℤ)).leadingCoeff ∧
      (cubicSchinzelCofactor aS bS cS dS (l : ℤ)).natDegree = 3 ∧
      0 < (cubicSchinzelCofactor aS bS cS dS (l : ℤ)).leadingCoeff := by
  obtain ⟨L_R, hL_R⟩ := exists_nat_forall_ge_cubicSchinzel_pos (b := bR) (c := cR) (d := dR) haR
  obtain ⟨L_S, hL_S⟩ := exists_nat_forall_ge_cubicSchinzel_pos (b := bS) (c := cS) (d := dS) haS
  refine ⟨max L_R L_S, fun l hl ↦ ?_⟩
  obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8⟩ := hL_R l (le_trans (le_max_left _ _) hl)
  obtain ⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8⟩ := hL_S l (le_trans (le_max_right _ _) hl)
  exact ⟨hR1, neg_pos.mpr hR2, hS1, neg_pos.mpr hS2, hR3, hR4, hR5, hR6, hR7, hR8,
    hS3, hS4, hS5, hS6, hS7, hS8⟩

end

/-! ### 3. Polynomial Dependence on $k$ and Rational Evaluation at $3 / (16 a^2 k)$ -/

private noncomputable def schinzelLeadPoly (α β γ δ : ℤ) : ℤ[X] :=
  C (16 * α ^ 4) * X ^ 3 + C (8 * α ^ 3 * β) * X ^ 2 +
    C (16 * α ^ 3 * γ - 4 * α ^ 2 * β ^ 2) * X +
    C (-16 * α ^ 3 * δ + 8 * α ^ 2 * β * γ - 2 * α * β ^ 3)

private lemma schinzelLeadPoly_eval (α β γ δ l : ℤ) :
    (schinzelLeadPoly α β γ δ).eval l = cubicSchinzelLeadCoeff α β γ δ l := by
  simp only [schinzelLeadPoly, cubicSchinzelLeadCoeff_def, eval_add, eval_mul, eval_pow,
    eval_C, eval_X]; ring

private lemma schinzelLeadPoly_natDegree {α β γ δ : ℤ} (hα : 0 < α) :
    (schinzelLeadPoly α β γ δ).natDegree = 3 := by
  have hαne : α ≠ 0 := hα.ne'
  simp only [schinzelLeadPoly]; compute_degree!

private lemma schinzelLeadPoly_leadingCoeff_pos {α β γ δ : ℤ} (hα : 0 < α) :
    0 < (schinzelLeadPoly α β γ δ).leadingCoeff := by
  rw [leadingCoeff, schinzelLeadPoly_natDegree hα]
  simp only [schinzelLeadPoly, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num; positivity

private noncomputable def scaledLeadPoly (m α β γ δ : ℤ[X]) : ℤ[X] :=
  C 27 * (C 16 * α ^ 4) + C 9 * m * (C 8 * α ^ 3 * β) +
    C 3 * m ^ 2 * (C 16 * α ^ 3 * γ - C 4 * α ^ 2 * β ^ 2) +
    m ^ 3 * (-(C 16 * α ^ 3 * δ) + C 8 * α ^ 2 * β * γ - C 2 * α * β ^ 3)

private lemma scaledLeadPoly_eval_rat (m α β γ δ : ℤ[X]) {k : ℤ} (hm : ((m.eval k : ℤ) : ℚ) ≠ 0) :
    (((scaledLeadPoly m α β γ δ).eval k : ℤ) : ℚ) = ((m.eval k : ℤ) : ℚ) ^ 3 *
      (schinzelLeadPoly (α.eval k) (β.eval k) (γ.eval k) (δ.eval k)).eval₂
        (Int.castRingHom ℚ) (3 / ((m.eval k : ℤ) : ℚ)) := by
  simp only [scaledLeadPoly, schinzelLeadPoly, eval_add, eval_sub, eval_neg, eval_mul, eval_pow,
    eval_C, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X, Int.coe_castRingHom]
  push_cast; field_simp [hm]; ring

private lemma hasTopTerm_scaledLeadPoly {m α β γ δ : ℤ[X]} {d : ℕ} {cm cα cβ cγ cδ : ℤ}
    (hm : HasTopTerm m 1 cm) (hα : HasTopTerm α (d + 3) cα) (hβ : HasTopTerm β (d + 2) cβ)
    (hγ : HasTopTerm γ (d + 1) cγ) (hδ : HasTopTerm δ d cδ) :
    HasTopTerm (scaledLeadPoly m α β γ δ) (4 * d + 12)
      (27 * (16 * cα ^ 4) + 9 * cm * (8 * cα ^ 3 * cβ) +
        3 * cm ^ 2 * (16 * cα ^ 3 * cγ - 4 * cα ^ 2 * cβ ^ 2) +
        cm ^ 3 * (-(16 * cα ^ 3 * cδ) + 8 * cα ^ 2 * cβ * cγ - 2 * cα * cβ ^ 3)) := by
  have hα2 := hasTopTerm_deg (2 * d + 6) (hasTopTerm_pow hα 2) (by omega)
  have hα3 := hasTopTerm_deg (3 * d + 9) (hasTopTerm_pow hα 3) (by omega)
  have hβ3 := hasTopTerm_deg (3 * d + 6) (hasTopTerm_pow hβ 3) (by omega)
  have ht1 := hasTopTerm_deg (4 * d + 12) (hasTopTerm_mul (hasTopTerm_C 27) (hasTopTerm_mul
    (hasTopTerm_C 16) (hasTopTerm_deg (4 * d + 12) (hasTopTerm_pow hα 4) (by omega)))) (by omega)
  have ht2 := hasTopTerm_deg (4 * d + 12) (hasTopTerm_mul (hasTopTerm_mul (hasTopTerm_C 9) hm)
    (hasTopTerm_mul (hasTopTerm_mul (hasTopTerm_C 8) hα3) hβ)) (by omega)
  have ht3 := hasTopTerm_deg (4 * d + 12) (hasTopTerm_mul (hasTopTerm_mul (hasTopTerm_C 3)
    (hasTopTerm_pow hm 2)) (hasTopTerm_sub (hasTopTerm_deg (4 * d + 10) (hasTopTerm_mul
    (hasTopTerm_mul (hasTopTerm_C 16) hα3) hγ) (by omega)) (hasTopTerm_deg (4 * d + 10)
    (hasTopTerm_mul (hasTopTerm_mul (hasTopTerm_C 4) hα2)
      (hasTopTerm_deg (2 * d + 4) (hasTopTerm_pow hβ 2) (by omega))) (by omega)))) (by omega)
  have ht4 := hasTopTerm_deg (4 * d + 12) (hasTopTerm_mul (hasTopTerm_pow hm 3) (hasTopTerm_sub
    (hasTopTerm_add (hasTopTerm_deg (4 * d + 9) (hasTopTerm_neg (hasTopTerm_mul (hasTopTerm_mul
      (hasTopTerm_C 16) hα3) hδ)) (by omega)) (hasTopTerm_deg (4 * d + 9) (hasTopTerm_mul
      (hasTopTerm_mul (hasTopTerm_mul (hasTopTerm_C 8) hα2) hβ) hγ) (by omega)))
    (hasTopTerm_deg (4 * d + 9) (hasTopTerm_mul (hasTopTerm_mul (hasTopTerm_C 2) hα) hβ3)
      (by omega)))) (by omega)
  exact hasTopTerm_add (hasTopTerm_add (hasTopTerm_add ht1 ht2) ht3) ht4

private lemma hasTopTerm_cubic (c₃ c₂ c₁ c₀ : ℤ) :
    HasTopTerm (C c₃ * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀) 3 c₃ :=
  hasTopTerm_coeff (by ring) (hasTopTerm_add (hasTopTerm_add (hasTopTerm_add
    (hasTopTerm_C_mul_X_pow c₃ 3) (hasTopTerm_weaken (hasTopTerm_C_mul_X_pow c₂ 2) (by omega)))
    (hasTopTerm_weaken (hasTopTerm_C_mul_X c₁) (by omega)))
    (hasTopTerm_weaken (hasTopTerm_C c₀) (by omega)))

private lemma hasTopTerm_quadratic (c₂ c₁ c₀ : ℤ) :
    HasTopTerm (C c₂ * X ^ 2 + C c₁ * X + C c₀) 2 c₂ :=
  hasTopTerm_coeff (by ring) (hasTopTerm_add (hasTopTerm_add (hasTopTerm_C_mul_X_pow c₂ 2)
    (hasTopTerm_weaken (hasTopTerm_C_mul_X c₁) (by omega)))
    (hasTopTerm_weaken (hasTopTerm_C c₀) (by omega)))

private lemma hasTopTerm_linear (c₁ c₀ : ℤ) : HasTopTerm (C c₁ * X + C c₀) 1 c₁ :=
  hasTopTerm_coeff (by ring)
    (hasTopTerm_add (hasTopTerm_C_mul_X c₁) (hasTopTerm_weaken (hasTopTerm_C c₀) (by omega)))

private noncomputable def linCoeffPolyK (a b c : ℤ) : ℤ[X] :=
  -(C (12 * a ^ 2) * X ^ 2 + C (4 * a * b) * X + C (4 * a * c - b ^ 2))

private noncomputable def ar0PolyK (a b c d : ℤ) : ℤ[X] :=
  C (8 * a ^ 3) * X ^ 3 + C (4 * a ^ 2 * b) * X ^ 2 +
    C (8 * a ^ 2 * c - 2 * a * b ^ 2) * X + C (-8 * a ^ 2 * d + 4 * a * b * c - b ^ 3)

private noncomputable def s0PolyK (a b c d : ℤ) : ℤ[X] :=
  -(C (8 * a) * X ^ 3 + C (4 * b) * X ^ 2 + C (2 * c) * X + C d)

private noncomputable def aRPolyK (a b c d : ℤ) : ℤ[X] :=
  C (4 * a ^ 2) * schinzelLeadPoly a b c d

private noncomputable def bRPolyK (a b c : ℤ) : ℤ[X] := C (4 * a ^ 2) * linCoeffPolyK a b c
private noncomputable def cRPolyK (a b : ℤ) : ℤ[X] := C (12 * a ^ 2) * X + C (2 * a * b)
private noncomputable def aSPolyK (a b c d : ℤ) : ℤ[X] := C a * ar0PolyK a b c d ^ 2
private noncomputable def bSPolyK (a b c d : ℤ) : ℤ[X] := ar0PolyK a b c d * linCoeffPolyK a b c
private noncomputable def cSPolyK (a b c d : ℤ) : ℤ[X] :=
  -(cRPolyK a b * (-s0PolyK a b c d) +
      (C (12 * a) * X ^ 2 + C (4 * b) * X + C c) * linCoeffPolyK a b c)

private lemma eval_RPolyK (a b c d k : ℤ) :
    (aRPolyK a b c d).eval k = 4 * a ^ 2 * cubicSchinzelLeadCoeff a b c d k ∧
    (bRPolyK a b c).eval k = 4 * a ^ 2 * cubicSchinzelLinCoeff a b c k ∧
    (cRPolyK a b).eval k = 2 * a * (6 * a * k + b) := by
  simp only [aRPolyK, schinzelLeadPoly, bRPolyK, cRPolyK, linCoeffPolyK,
    cubicSchinzelLeadCoeff_def, cubicSchinzelLinCoeff_def, eval_mul, eval_neg, eval_add, eval_pow,
    eval_C, eval_X]
  exact ⟨by ring, by ring, by ring⟩

private lemma eval_SPolyK (a b c d k : ℤ) :
    (aSPolyK a b c d).eval k = (cubicSchinzelCofactor a b c d k).coeff 3 ∧
    (bSPolyK a b c d).eval k = (cubicSchinzelCofactor a b c d k).coeff 2 ∧
    (cSPolyK a b c d).eval k = (cubicSchinzelCofactor a b c d k).coeff 1 ∧
    (s0PolyK a b c d).eval k = (cubicSchinzelCofactor a b c d k).coeff 0 := by
  simp only [aSPolyK, bSPolyK, cSPolyK, cRPolyK, ar0PolyK, s0PolyK, linCoeffPolyK,
    cubicSchinzelCofactor_coeff_three, cubicSchinzelCofactor_coeff_two,
    cubicSchinzelCofactor_coeff_one, cubicSchinzelCofactor_coeff_zero, cubicSchinzelLinCoeff_def,
    eval_mul, eval_neg, eval_add, eval_pow, eval_C, eval_X]
  exact ⟨by ring, by ring, by ring, trivial⟩

private noncomputable def kPolyA (a b c d : ℤ) : ℤ[X] :=
  scaledLeadPoly (C (16 * a ^ 2) * X) (aRPolyK a b c d) (bRPolyK a b c) (cRPolyK a b) (C (-1))

private noncomputable def kPolyC (a b c d : ℤ) : ℤ[X] :=
  scaledLeadPoly (C (16 * a ^ 2) * X)
    (aSPolyK a b c d) (bSPolyK a b c d) (cSPolyK a b c d) (s0PolyK a b c d)

private lemma hasTopTerm_kPolyA (a b c d : ℤ) :
    HasTopTerm (kPolyA a b c d) 12 (268435456 * a ^ 24) := by
  have haR : HasTopTerm (aRPolyK a b c d) 3 (64 * a ^ 6) := hasTopTerm_coeff (by ring)
    (hasTopTerm_mul (hasTopTerm_C _) (hasTopTerm_cubic _ _ _ _))
  have hbR : HasTopTerm (bRPolyK a b c) 2 (-48 * a ^ 4) := hasTopTerm_coeff (by ring)
    (hasTopTerm_mul (hasTopTerm_C _) (hasTopTerm_neg (hasTopTerm_quadratic _ _ _)))
  exact hasTopTerm_coeff (by ring) (hasTopTerm_scaledLeadPoly (hasTopTerm_C_mul_X _) haR hbR
    (hasTopTerm_linear _ _) (hasTopTerm_C (-1)))

private lemma hasTopTerm_neg_kPolyC (a b c d : ℤ) :
    HasTopTerm (-kPolyC a b c d) 24 (268435456 * a ^ 28) := by
  have har0 : HasTopTerm (ar0PolyK a b c d) 3 (8 * a ^ 3) := hasTopTerm_cubic _ _ _ _
  have hlin : HasTopTerm (linCoeffPolyK a b c) 2 (-12 * a ^ 2) :=
    hasTopTerm_coeff (by ring) (hasTopTerm_neg (hasTopTerm_quadratic _ _ _))
  have hs0 : HasTopTerm (s0PolyK a b c d) 3 (-8 * a) :=
    hasTopTerm_coeff (by ring) (hasTopTerm_neg (hasTopTerm_cubic _ _ _ _))
  have haS : HasTopTerm (aSPolyK a b c d) 6 (64 * a ^ 7) :=
    hasTopTerm_coeff (by ring) (hasTopTerm_mul (hasTopTerm_C a) (hasTopTerm_pow har0 2))
  have hbS : HasTopTerm (bSPolyK a b c d) 5 (-96 * a ^ 5) :=
    hasTopTerm_coeff (by ring) (hasTopTerm_mul har0 hlin)
  have hcS : HasTopTerm (cSPolyK a b c d) 4 (48 * a ^ 3) :=
    hasTopTerm_coeff (by ring) (hasTopTerm_neg (hasTopTerm_add
      (hasTopTerm_mul (hasTopTerm_linear _ _) (hasTopTerm_neg hs0))
      (hasTopTerm_mul (hasTopTerm_quadratic _ _ _) hlin)))
  exact hasTopTerm_coeff (by ring)
    (hasTopTerm_neg (hasTopTerm_scaledLeadPoly (hasTopTerm_C_mul_X _) haS hbS hcS hs0))

/-! ### 4. Main Non-Square Discriminant and Existence Theorem -/

private lemma exists_nonSquare_cubicLead_of_kPoly_sign {a b c d k : ℤ} (ha : 0 < a)
    (hk_pos : 1 ≤ k) (har : 0 < cubicSchinzelLeadCoeff a b c d k)
    (has : 0 < (cubicSchinzelCofactor a b c d k).coeff 3) (hkA : 0 < (kPolyA a b c d).eval k)
    (hkC : (kPolyC a b c d).eval k < 0) (L₀ : ℕ) :
    ∃ l ≥ L₀, ¬ IsSquare (cubicLeadA a b c d k (l : ℤ) * cubicLeadC a b c d k (l : ℤ)) := by
  by_contra hnot; push Not at hnot
  set aR := 4 * a ^ 2 * cubicSchinzelLeadCoeff a b c d k
  set bR := 4 * a ^ 2 * cubicSchinzelLinCoeff a b c k; set cR := 2 * a * (6 * a * k + b)
  set aS := (cubicSchinzelCofactor a b c d k).coeff 3
  set bS := (cubicSchinzelCofactor a b c d k).coeff 2
  set cS := (cubicSchinzelCofactor a b c d k).coeff 1
  set dS := (cubicSchinzelCofactor a b c d k).coeff 0
  have haR : 0 < aR := by positivity
  set pA := schinzelLeadPoly aR bR cR (-1); set pC := schinzelLeadPoly aS bS cS dS
  set P := pA * pC
  have hpA_lead := schinzelLeadPoly_leadingCoeff_pos (β := bR) (γ := cR) (δ := -1) haR
  have hpC_lead := schinzelLeadPoly_leadingCoeff_pos (β := bS) (γ := cS) (δ := dS) has
  have hP_deg : 1 ≤ P.natDegree := by
    rw [natDegree_mul' (mul_ne_zero hpA_lead.ne' hpC_lead.ne'),
      schinzelLeadPoly_natDegree haR, schinzelLeadPoly_natDegree has]; omega
  obtain ⟨E, hE⟩ := exists_sq_of_eventually_isSquare_eval hP_deg ⟨L₀, fun n hn ↦ by
    have hev : P.eval (n : ℤ) = cubicLeadA a b c d k (n : ℤ) * cubicLeadC a b c d k (n : ℤ) := by
      simp only [P, pA, pC, eval_mul, schinzelLeadPoly_eval, cubicLeadA_def, cubicLeadC_def,
        aR, bR, cR, aS, bS, cS, dS]
    rw [hev]; exact hnot n hn⟩
  have hm_ne : (((C (16 * a ^ 2) * X : ℤ[X]).eval k : ℤ) : ℚ) ≠ 0 := by
    simp only [eval_mul, eval_C, eval_X]; push_cast; positivity
  set m₀ : ℚ := (((C (16 * a ^ 2) * X : ℤ[X]).eval k : ℤ) : ℚ); set x₀ : ℚ := 3 / m₀
  obtain ⟨evA, evB, evC⟩ := eval_RPolyK a b c d k
  obtain ⟨evSa, evSb, evSc, evSd⟩ := eval_SPolyK a b c d k
  have hA_rat : (((kPolyA a b c d).eval k : ℤ) : ℚ) = m₀ ^ 3 * pA.eval₂ (Int.castRingHom ℚ) x₀ := by
    dsimp only [m₀, x₀]
    simpa [kPolyA, pA, aR, bR, cR, evA, evB, evC] using scaledLeadPoly_eval_rat
      (C (16 * a ^ 2) * X) (aRPolyK a b c d) (bRPolyK a b c) (cRPolyK a b) (C (-1)) hm_ne
  have hC_rat : (((kPolyC a b c d).eval k : ℤ) : ℚ) = m₀ ^ 3 * pC.eval₂ (Int.castRingHom ℚ) x₀ := by
    dsimp only [m₀, x₀]
    simpa [kPolyC, pC, aS, bS, cS, dS, evSa, evSb, evSc, evSd] using scaledLeadPoly_eval_rat
      (C (16 * a ^ 2) * X) (aSPolyK a b c d) (bSPolyK a b c d) (cSPolyK a b c d) (s0PolyK a b c d)
      hm_ne
  have h1 : (((kPolyA a b c d).eval k : ℤ) : ℚ) * (((kPolyC a b c d).eval k : ℤ) : ℚ) < 0 :=
    mul_neg_of_pos_of_neg (by exact_mod_cast hkA) (by exact_mod_cast hkC)
  have h2 : (((kPolyA a b c d).eval k : ℤ) : ℚ) * (((kPolyC a b c d).eval k : ℤ) : ℚ) =
      (m₀ ^ 3 * E.eval₂ (Int.castRingHom ℚ) x₀) ^ 2 := by
    rw [hA_rat, hC_rat]
    calc _ = (m₀ ^ 3) ^ 2 * P.eval₂ (Int.castRingHom ℚ) x₀ := by simp only [P, eval₂_mul]; ring
      _ = _ := by rw [hE, eval₂_pow]; ring
  nlinarith [sq_nonneg (m₀ ^ 3 * E.eval₂ (Int.castRingHom ℚ) x₀)]

public section

/-- Existence of parameters `k ≥ K₀`, `l ≥ L₀` (`1 ≤ k, l`) for the iterated cubic Schinzel
construction on $P(x) = a x^3 + b x^2 + c x + d$ ($a > 0$), guaranteeing $A, B, C, D > 0$,
$\neg \mathrm{IsSquare}(A C)$, $Q(2l) \ge M_Q$, and degree-$2$/$3$ + positive leading coefficients
for $Q, R, S, R_1, R_2, S_1, S_2$. -/
theorem exists_cubic_schinzel_nonSquare {a b c d : ℤ} (ha : 0 < a) (K₀ L₀ : ℕ) (M_Q : ℤ) :
    ∃ k ≥ K₀, ∃ l ≥ L₀, 1 ≤ k ∧ 1 ≤ l ∧
      ¬ IsSquare (cubicLeadA a b c d (k : ℤ) (l : ℤ) * cubicLeadC a b c d (k : ℤ) (l : ℤ)) ∧
      0 < cubicLeadA a b c d (k : ℤ) (l : ℤ) ∧ 0 < cubicLinB a b c d (k : ℤ) (l : ℤ) ∧
      0 < cubicLeadC a b c d (k : ℤ) (l : ℤ) ∧ 0 < cubicLinD a b c d (k : ℤ) (l : ℤ) ∧
      M_Q ≤ (cubicSchinzelInner a b c d (k : ℤ)).eval (2 * (l : ℤ)) ∧
      (cubicSchinzelInner a b c d (k : ℤ)).natDegree = 2 ∧
      0 < (cubicSchinzelInner a b c d (k : ℤ)).leadingCoeff ∧
      (cubicSchinzelFactor a b c d (k : ℤ)).natDegree = 3 ∧
      0 < (cubicSchinzelFactor a b c d (k : ℤ)).leadingCoeff ∧
      (cubicSchinzelCofactor a b c d (k : ℤ)).natDegree = 3 ∧
      0 < (cubicSchinzelCofactor a b c d (k : ℤ)).leadingCoeff ∧
      (cubicSchinzelFactor ((cubicSchinzelFactor a b c d (k : ℤ)).coeff 3)
        ((cubicSchinzelFactor a b c d (k : ℤ)).coeff 2)
        ((cubicSchinzelFactor a b c d (k : ℤ)).coeff 1)
        ((cubicSchinzelFactor a b c d (k : ℤ)).coeff 0) (l : ℤ)).natDegree = 3 ∧
      0 < (cubicSchinzelFactor ((cubicSchinzelFactor a b c d (k : ℤ)).coeff 3)
        ((cubicSchinzelFactor a b c d (k : ℤ)).coeff 2)
        ((cubicSchinzelFactor a b c d (k : ℤ)).coeff 1)
        ((cubicSchinzelFactor a b c d (k : ℤ)).coeff 0) (l : ℤ)).leadingCoeff ∧
      (cubicSchinzelCofactor ((cubicSchinzelFactor a b c d (k : ℤ)).coeff 3)
        ((cubicSchinzelFactor a b c d (k : ℤ)).coeff 2)
        ((cubicSchinzelFactor a b c d (k : ℤ)).coeff 1)
        ((cubicSchinzelFactor a b c d (k : ℤ)).coeff 0) (l : ℤ)).natDegree = 3 ∧
      0 < (cubicSchinzelCofactor ((cubicSchinzelFactor a b c d (k : ℤ)).coeff 3)
        ((cubicSchinzelFactor a b c d (k : ℤ)).coeff 2)
        ((cubicSchinzelFactor a b c d (k : ℤ)).coeff 1)
        ((cubicSchinzelFactor a b c d (k : ℤ)).coeff 0) (l : ℤ)).leadingCoeff ∧
      (cubicSchinzelFactor ((cubicSchinzelCofactor a b c d (k : ℤ)).coeff 3)
        ((cubicSchinzelCofactor a b c d (k : ℤ)).coeff 2)
        ((cubicSchinzelCofactor a b c d (k : ℤ)).coeff 1)
        ((cubicSchinzelCofactor a b c d (k : ℤ)).coeff 0) (l : ℤ)).natDegree = 3 ∧
      0 < (cubicSchinzelFactor ((cubicSchinzelCofactor a b c d (k : ℤ)).coeff 3)
        ((cubicSchinzelCofactor a b c d (k : ℤ)).coeff 2)
        ((cubicSchinzelCofactor a b c d (k : ℤ)).coeff 1)
        ((cubicSchinzelCofactor a b c d (k : ℤ)).coeff 0) (l : ℤ)).leadingCoeff ∧
      (cubicSchinzelCofactor ((cubicSchinzelCofactor a b c d (k : ℤ)).coeff 3)
        ((cubicSchinzelCofactor a b c d (k : ℤ)).coeff 2)
        ((cubicSchinzelCofactor a b c d (k : ℤ)).coeff 1)
        ((cubicSchinzelCofactor a b c d (k : ℤ)).coeff 0) (l : ℤ)).natDegree = 3 ∧
      0 < (cubicSchinzelCofactor ((cubicSchinzelCofactor a b c d (k : ℤ)).coeff 3)
        ((cubicSchinzelCofactor a b c d (k : ℤ)).coeff 2)
        ((cubicSchinzelCofactor a b c d (k : ℤ)).coeff 1)
        ((cubicSchinzelCofactor a b c d (k : ℤ)).coeff 0) (l : ℤ)).leadingCoeff := by
  obtain ⟨K_pos, hK_pos⟩ := exists_nat_forall_ge_cubicSchinzel_pos (b := b) (c := c) (d := d) ha
  obtain ⟨_, _, K_A, hK_A⟩ :=
    exists_nat_forall_ge_eval_pos_of_hasTopTerm (hasTopTerm_kPolyA a b c d) (by positivity)
  obtain ⟨_, _, K_C, hK_C⟩ :=
    exists_nat_forall_ge_eval_pos_of_hasTopTerm (hasTopTerm_neg_kPolyC a b c d) (by positivity)
  set k : ℕ := max (max K₀ 1) (max K_pos (max K_A K_C))
  obtain ⟨har, _, hQ_deg, hQ_lead, hR_deg, hR_lead, hS_deg, hS_lead⟩ :=
    hK_pos k (le_trans (le_max_left _ _) (le_max_right _ _))
  have hkA : 0 < (kPolyA a b c d).eval (k : ℤ) :=
    hK_A k (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hkC : (kPolyC a b c d).eval (k : ℤ) < 0 := by
    have h := hK_C k (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    rw [eval_neg] at h; linarith
  have haR_pos : 0 < (cubicSchinzelFactor a b c d (k : ℤ)).coeff 3 := by
    rw [cubicSchinzelFactor_coeff_three]; positivity
  have haS_pos : 0 < (cubicSchinzelCofactor a b c d (k : ℤ)).coeff 3 := by
    rwa [← hS_deg, ← leadingCoeff]
  obtain ⟨L_iter, hL_iter⟩ := cubic_schinzel_iter_pos_of_ge
    (bR := (cubicSchinzelFactor a b c d (k : ℤ)).coeff 2)
    (cR := (cubicSchinzelFactor a b c d (k : ℤ)).coeff 1)
    (dR := (cubicSchinzelFactor a b c d (k : ℤ)).coeff 0)
    (bS := (cubicSchinzelCofactor a b c d (k : ℤ)).coeff 2)
    (cS := (cubicSchinzelCofactor a b c d (k : ℤ)).coeff 1)
    (dS := (cubicSchinzelCofactor a b c d (k : ℤ)).coeff 0) haR_pos haS_pos
  obtain ⟨_, _, L_Q, hL_Q⟩ := exists_nat_forall_ge_eval_pos_of_hasTopTerm
    (hasTopTerm_sub_of_natDegree_lt (q := C M_Q)
      ⟨hQ_deg.le, cubicSchinzelInner_coeff_two a b c d (k : ℤ)⟩ (by simp)) har
  set L₁ : ℕ := max (max L₀ 1) (max L_iter L_Q)
  obtain ⟨l, hl1, hl_nsq⟩ := exists_nonSquare_cubicLead_of_kPoly_sign ha
    (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _)) har haS_pos hkA hkC L₁
  have hl_Q : M_Q ≤ (cubicSchinzelInner a b c d (k : ℤ)).eval (2 * (l : ℤ)) := by
    have hpos := hL_Q (2 * l)
      (by have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hl1); omega)
    simp only [eval_sub, eval_C, Nat.cast_mul, Nat.cast_ofNat] at hpos; linarith
  obtain ⟨hA, hB, hC, hD, _, _, hR1d, hR1l, hR2d, hR2l, _, _, hS1d, hS1l, hS2d, hS2l⟩ :=
    hL_iter l (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hl1))
  refine ⟨k, le_trans (le_max_left _ _) (le_max_left _ _),
    l, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hl1),
    le_trans (le_max_right _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hl1),
    hl_nsq, by simpa [cubicLeadA_eq_factor_coeff] using hA,
    by simpa [cubicLinB_eq_factor_coeff] using hB, by simpa [cubicLeadC_def] using hC,
    by simpa [cubicLinD_def] using hD, hl_Q, hQ_deg, hQ_lead, hR_deg, hR_lead, hS_deg, hS_lead,
    hR1d, hR1l, hR2d, hR2l, hS1d, hS1l, hS2d, hS2l⟩

end

end Papers.arxiv_2503_07793
