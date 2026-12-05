module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bat-Od Battseren, Bayarmagnai Gombodorj, "A quadratic form of $p=3k+1$ primes", arXiv:2511.19763
(dated 2025-11-24), https://arxiv.org/abs/2511.19763. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Mathlib.GroupTheory.PGroup

import PaperLib.NumberTheory.BinaryQuadraticForm.Cornacchia.GaussReduction
import PaperLib.NumberTheory.ClassNumberOne.OrderClassification
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Preliminaries for Primes Represented by $a^2 + ab + b^2$

This module formalizes the three preliminary results from Section 1 of Bat-Od Battseren and
Bayarmagnai Gombodorj, *A quadratic form of $p = 3k + 1$ primes* (`arXiv:2511.19763`), under
standard Lean axioms:

1. **Fermat's sum-of-two-squares theorem**
   (`Papers.arxiv_2511_19763.prime_eq_sq_add_four_mul_sq_iff`): a prime $p$ is of the form
   $x^2 + 4y^2$ ($x, y \in \mathbb{Z}$) if and only if $p \equiv 1 \pmod{4}$.
2. **Prime-power group fixed-point congruence**
   (`Papers.arxiv_2511_19763.primeGroup_card_modEq_fixedPoints`): for a prime $q$ and a finite
   $q$-group $G$ acting on a finite set $S$, $|S| \equiv |S^G| \pmod{q}$.
3. **Unique representation by $x^2 + 3y^2$**
   (`Papers.arxiv_2511_19763.existsUnique_sq_add_three_mul_sq_of_prime_mod_three_eq_one`,
   `Papers.arxiv_2511_19763.prime_mod_three_eq_one_iff_existsUnique`): a prime $p$ satisfies
   $p \equiv 1 \pmod{3}$ if and only if there exists a unique pair $(x, y)$ of positive integers
   with $p = x^2 + 3y^2$, proved non-circularly from class number one for discriminant $-12$,
   Gauss reduction of binary quadratic forms, quadratic reciprocity for the odd prime discriminant
   $-3$, and Brahmagupta composition identities.

## Main declarations

- `Papers.arxiv_2511_19763.prime_eq_sq_add_four_mul_sq_iff`
- `Papers.arxiv_2511_19763.primeGroup_card_modEq_fixedPoints`
- `Papers.arxiv_2511_19763.existsUnique_sq_add_three_mul_sq_of_prime_mod_three_eq_one`
- `Papers.arxiv_2511_19763.prime_mod_three_eq_one_iff_existsUnique`

## Source correspondence

`prime_numbers_in_a_quadratic_form.tex`, Section 1:
- Theorem 1 (`lines 81–83`): `Papers.arxiv_2511_19763.prime_eq_sq_add_four_mul_sq_iff`.
- Lemma 2 (`lines 85–87`): `Papers.arxiv_2511_19763.primeGroup_card_modEq_fixedPoints`.
- Theorem 3 (`lines 95–97`):
  `Papers.arxiv_2511_19763.existsUnique_sq_add_three_mul_sq_of_prime_mod_three_eq_one`,
  `Papers.arxiv_2511_19763.prime_mod_three_eq_one_iff_existsUnique`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_19763

/-- **Fermat's theorem on primes of the form $x^2 + 4y^2$**: a prime $p \in \mathbb{N}$ can be
written as $p = x^2 + 4y^2$ for integers $x, y \in \mathbb{Z}$ if and only if
$p \equiv 1 \pmod{4}$. -/
theorem prime_eq_sq_add_four_mul_sq_iff {p : ℕ} (hp : p.Prime) :
    (∃ x y : ℤ, (p : ℤ) = x ^ 2 + 4 * y ^ 2) ↔ p % 4 = 1 := by
  constructor
  · rintro ⟨x, y, hxy⟩
    have hx_div : x = 2 * (x / 2) + x % 2 := (Int.mul_ediv_add_emod x 2).symm
    rcases Int.emod_two_eq_zero_or_one x with hx | hx
    · rw [hx, add_zero] at hx_div
      have hp4 : p % 4 = 0 := by
        have h4 : (p : ℤ) = 4 * ((x / 2) ^ 2 + y ^ 2) := by
          calc
            (p : ℤ) = x ^ 2 + 4 * y ^ 2 := hxy
            _ = (2 * (x / 2)) ^ 2 + 4 * y ^ 2 := by rw [← hx_div]
            _ = 4 * ((x / 2) ^ 2 + y ^ 2) := by ring
        omega
      rcases hp.eq_two_or_odd with rfl | hp_odd <;> omega
    · rw [hx] at hx_div
      have h1 : (p : ℤ) = 4 * ((x / 2) ^ 2 + x / 2 + y ^ 2) + 1 := by
        calc
          (p : ℤ) = x ^ 2 + 4 * y ^ 2 := hxy
          _ = (2 * (x / 2) + 1) ^ 2 + 4 * y ^ 2 := by rw [← hx_div]
          _ = 4 * ((x / 2) ^ 2 + x / 2 + y ^ 2) + 1 := by ring
      omega
  · intro hp4
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
    rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨(b : ℤ), (k : ℤ), ?_⟩
      zify [← hab, hk]
      ring
    · rcases Nat.even_or_odd b with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨(a : ℤ), (m : ℤ), ?_⟩
        zify [← hab, hm]
        ring
      · have hab2 : p = 4 * (k ^ 2 + k + m ^ 2 + m) + 2 := by
          rw [← hab, hk, hm]
          ring
        omega

/-- **Fixed-point congruence for finite $q$-group actions**: if a prime $q$ and a finite $q$-group
$G$ act on a finite type $S$, then the cardinality of $S$ is congruent modulo $q$ to the
cardinality of the fixed-point set `MulAction.fixedPoints G S`. -/
theorem primeGroup_card_modEq_fixedPoints {q : ℕ} (hq : q.Prime)
    (G : Type*) [Group G] [Finite G] (hG : IsPGroup q G)
    (S : Type*) [Finite S] [MulAction G S] :
    Nat.card S ≡ Nat.card (MulAction.fixedPoints G S) [MOD q] := by
  let : Fact q.Prime := ⟨hq⟩
  have : Fintype G := Fintype.ofFinite G
  exact hG.card_modEq_card_fixedPoints S

private lemma exists_sq_add_three_mul_sq_of_prime_mod_three_eq_one {p : ℕ}
    (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ p = x ^ 2 + 3 * y ^ 2 := by
  have hp_ne_two : p ≠ 2 := by omega
  have hp_ne_three : p ≠ 3 := by omega
  have hp_ndvd_twelve : ¬ p ∣ 12 := by
    intro hd
    have hd' : p ∣ 2 ^ 2 * 3 := by simpa using hd
    rcases hp.dvd_mul.mp hd' with h2 | h3
    · exact hp_ne_two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow h2))
    · exact hp_ne_three ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
  have hsq12 : IsSquare (-12 : ZMod (4 * p)) := by
    have : Fact p.Prime := ⟨hp⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hleg : legendreSym p (-3 : ℤ) = 1 := by
      have h3star : TauCeti.Multiquadratic.oddPrimeDiscriminant 3 = (-3 : ℤ) :=
        TauCeti.Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three (by decide)
      calc
        legendreSym p (-3 : ℤ)
            = legendreSym p (TauCeti.Multiquadratic.oddPrimeDiscriminant 3) := by rw [h3star]
        _ = legendreSym 3 (p : ℤ) :=
            TauCeti.Multiquadratic.legendreSym_oddPrimeDiscriminant_eq_legendreSym
              (by decide) hp_ne_two
        _ = legendreSym 3 ((p : ℤ) % 3) := legendreSym.mod 3 (p : ℤ)
        _ = legendreSym 3 1 := by
            have hp3z : (p : ℤ) % 3 = 1 := by omega
            rw [hp3z]
        _ = 1 := legendreSym.at_one 3
    have hne0 : ((-3 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      have hdvd : p ∣ 3 := by
        have : (p : ℤ) ∣ 3 := dvd_neg.mp h0
        exact Int.ofNat_dvd.mp this
      exact hp_ne_three ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
    obtain ⟨u, hu⟩ := (legendreSym.eq_one_iff p hne0).mp hleg
    have hu_sq : (-3 : ZMod p) = u * u := by simpa using hu
    let r : ℕ := u.val
    have hr_mod : (p : ℤ) ∣ (r : ℤ) ^ 2 + 3 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      have hru : (r : ZMod p) = u := ZMod.natCast_zmod_val u
      rw [hru, sq, ← hu_sq]
      ring
    have h4p_dvd : ((4 * p : ℕ) : ℤ) ∣ (2 * (r : ℤ)) ^ 2 + 12 := by
      have h4 : 4 * (p : ℤ) ∣ 4 * ((r : ℤ) ^ 2 + 3) := mul_dvd_mul_left 4 hr_mod
      have heq : 4 * ((r : ℤ) ^ 2 + 3) = (2 * (r : ℤ)) ^ 2 + 12 := by ring
      simpa [heq] using h4
    refine ⟨2 * (r : ZMod (4 * p)), ?_⟩
    have h0 : (((2 * (r : ℤ)) ^ 2 + 12 : ℤ) : ZMod (4 * p)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ (4 * p)).mpr h4p_dvd
    push_cast at h0
    rw [sq] at h0
    linear_combination -h0
  have hcard12 : (TauCeti.primitiveReducedForms 12).card = 1 :=
    TauCeti.card_primitiveReducedForms_eq_one_of_mem_heegnerOrderDiscriminants (by simp)
  have heval :=
    (TauCeti.BinaryQuadraticForm.exists_eval_principalForm_eq_prime_iff_of_card_eq_one
      (D := 12) (p := p) (by decide) (by decide) hcard12 hp hp_ndvd_twelve).mpr
      (by simpa using hsq12)
  obtain ⟨x, y, hxy⟩ := heval
  rw [TauCeti.BinaryQuadraticForm.eval_def, TauCeti.BinaryQuadraticForm.principalForm_a,
    TauCeti.BinaryQuadraticForm.principalForm_b, TauCeti.BinaryQuadraticForm.principalForm_c]
    at hxy
  norm_num at hxy
  have hnat : p = x.natAbs ^ 2 + 3 * y.natAbs ^ 2 := by
    zify
    rw [sq_abs, sq_abs, hxy]
  have hx0 : x.natAbs ≠ 0 := by
    intro hx
    rw [hx, zero_pow two_ne_zero, zero_add] at hnat
    have hd3 : 3 ∣ p := ⟨y.natAbs ^ 2, hnat⟩
    exact hp_ne_three ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd3).symm
  have hy0 : y.natAbs ≠ 0 := by
    intro hy
    rw [hy, zero_pow two_ne_zero, mul_zero, add_zero] at hnat
    exact hp.not_isSquare ⟨x.natAbs, by simpa [sq] using hnat⟩
  exact ⟨x.natAbs, y.natAbs, Nat.pos_of_ne_zero hx0, Nat.pos_of_ne_zero hy0, hnat⟩

private lemma eq_of_sq_add_three_mul_sq_eq_prime {p x₁ y₁ x₂ y₂ : ℕ} (hp : p.Prime)
    (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hp₁ : p = x₁ ^ 2 + 3 * y₁ ^ 2)
    (hx₂ : 0 < x₂) (hy₂ : 0 < y₂) (hp₂ : p = x₂ ^ 2 + 3 * y₂ ^ 2) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp_sq_pos : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_pos hp_pos
  have hx₁z : (0 : ℤ) < x₁ := by exact_mod_cast hx₁
  have hy₁z : (0 : ℤ) < y₁ := by exact_mod_cast hy₁
  have hx₂z : (0 : ℤ) < x₂ := by exact_mod_cast hx₂
  have hy₂z : (0 : ℤ) < y₂ := by exact_mod_cast hy₂
  have hp₁z : (p : ℤ) = (x₁ : ℤ) ^ 2 + 3 * (y₁ : ℤ) ^ 2 := by exact_mod_cast hp₁
  have hp₂z : (p : ℤ) = (x₂ : ℤ) ^ 2 + 3 * (y₂ : ℤ) ^ 2 := by exact_mod_cast hp₂
  have hid1 :
      ((x₁ : ℤ) * x₂ + 3 * y₁ * y₂) ^ 2 + 3 * ((x₁ : ℤ) * y₂ - x₂ * y₁) ^ 2 = (p : ℤ) ^ 2 := by
    calc
      ((x₁ : ℤ) * x₂ + 3 * y₁ * y₂) ^ 2 + 3 * ((x₁ : ℤ) * y₂ - x₂ * y₁) ^ 2
          = ((x₁ : ℤ) ^ 2 + 3 * (y₁ : ℤ) ^ 2) * ((x₂ : ℤ) ^ 2 + 3 * (y₂ : ℤ) ^ 2) := by ring
      _ = (p : ℤ) ^ 2 := by rw [← hp₁z, ← hp₂z, sq]
  have hid2 :
      ((x₁ : ℤ) * x₂ - 3 * y₁ * y₂) ^ 2 + 3 * ((x₁ : ℤ) * y₂ + x₂ * y₁) ^ 2 = (p : ℤ) ^ 2 := by
    calc
      ((x₁ : ℤ) * x₂ - 3 * y₁ * y₂) ^ 2 + 3 * ((x₁ : ℤ) * y₂ + x₂ * y₁) ^ 2
          = ((x₁ : ℤ) ^ 2 + 3 * (y₁ : ℤ) ^ 2) * ((x₂ : ℤ) ^ 2 + 3 * (y₂ : ℤ) ^ 2) := by ring
      _ = (p : ℤ) ^ 2 := by rw [← hp₁z, ← hp₂z, sq]
  have hid3 :
      ((x₁ : ℤ) * y₂ - x₂ * y₁) * ((x₁ : ℤ) * y₂ + x₂ * y₁) =
        (p : ℤ) * ((y₂ : ℤ) ^ 2 - (y₁ : ℤ) ^ 2) := by
    calc
      ((x₁ : ℤ) * y₂ - x₂ * y₁) * ((x₁ : ℤ) * y₂ + x₂ * y₁)
          = (x₁ : ℤ) ^ 2 * (y₂ : ℤ) ^ 2 - (x₂ : ℤ) ^ 2 * (y₁ : ℤ) ^ 2 := by ring
      _ = ((p : ℤ) - 3 * (y₁ : ℤ) ^ 2) * (y₂ : ℤ) ^ 2 -
            ((p : ℤ) - 3 * (y₂ : ℤ) ^ 2) * (y₁ : ℤ) ^ 2 := by
            rw [show (x₁ : ℤ) ^ 2 = (p : ℤ) - 3 * (y₁ : ℤ) ^ 2 by linarith,
              show (x₂ : ℤ) ^ 2 = (p : ℤ) - 3 * (y₂ : ℤ) ^ 2 by linarith]
      _ = (p : ℤ) * ((y₂ : ℤ) ^ 2 - (y₁ : ℤ) ^ 2) := by ring
  have hdvd : (p : ℤ) ∣ ((x₁ : ℤ) * y₂ - x₂ * y₁) * ((x₁ : ℤ) * y₂ + x₂ * y₁) :=
    ⟨(y₂ : ℤ) ^ 2 - (y₁ : ℤ) ^ 2, hid3⟩
  rcases hp_int.dvd_or_dvd hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk0 : k = 0 := by
      by_contra hkne
      have hk1 : 1 ≤ k ^ 2 := by
        rcases lt_trichotomy k 0 with h | rfl | h
        · nlinarith
        · exact absurd rfl hkne
        · nlinarith
      have hsq : 3 * (p : ℤ) ^ 2 * k ^ 2 ≤ (p : ℤ) ^ 2 := by
        have h0 : 0 ≤ ((x₁ : ℤ) * x₂ + 3 * y₁ * y₂) ^ 2 := sq_nonneg _
        rw [hk] at hid1
        linarith [show 3 * ((p : ℤ) * k) ^ 2 = 3 * (p : ℤ) ^ 2 * k ^ 2 by ring]
      have hmul : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ 2 * k ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hk1 hp_sq_pos.le
      linarith
    rw [hk0, mul_zero] at hk
    have hxy : (x₁ : ℤ) * y₂ = x₂ * y₁ := sub_eq_zero.mp hk
    have hy_sq : (y₁ : ℤ) ^ 2 * p = (y₂ : ℤ) ^ 2 * p := by
      calc
        (y₁ : ℤ) ^ 2 * p = (y₁ : ℤ) ^ 2 * ((x₂ : ℤ) ^ 2 + 3 * (y₂ : ℤ) ^ 2) := by rw [hp₂z]
        _ = (x₂ * y₁ : ℤ) ^ 2 + 3 * (y₁ : ℤ) ^ 2 * (y₂ : ℤ) ^ 2 := by ring
        _ = (x₁ * y₂ : ℤ) ^ 2 + 3 * (y₁ : ℤ) ^ 2 * (y₂ : ℤ) ^ 2 := by rw [← hxy]
        _ = (y₂ : ℤ) ^ 2 * ((x₁ : ℤ) ^ 2 + 3 * (y₁ : ℤ) ^ 2) := by ring
        _ = (y₂ : ℤ) ^ 2 * p := by rw [← hp₁z]
    have hy_sq_eq : (y₁ : ℤ) ^ 2 = (y₂ : ℤ) ^ 2 := mul_right_cancel₀ hp_pos.ne' hy_sq
    have hyz : (y₁ : ℤ) = y₂ := (sq_eq_sq₀ hy₁z.le hy₂z.le).mp hy_sq_eq
    have hx_sq_eq : (x₁ : ℤ) ^ 2 = (x₂ : ℤ) ^ 2 := by
      rw [hyz] at hp₁z
      linarith
    have hxz : (x₁ : ℤ) = x₂ := (sq_eq_sq₀ hx₁z.le hx₂z.le).mp hx_sq_eq
    exact ⟨by exact_mod_cast hxz, by exact_mod_cast hyz⟩
  · have hk0 : k = 0 := by
      by_contra hkne
      have hk1 : 1 ≤ k ^ 2 := by
        rcases lt_trichotomy k 0 with h | rfl | h
        · nlinarith
        · exact absurd rfl hkne
        · nlinarith
      have hsq : 3 * (p : ℤ) ^ 2 * k ^ 2 ≤ (p : ℤ) ^ 2 := by
        have h0 : 0 ≤ ((x₁ : ℤ) * x₂ - 3 * y₁ * y₂) ^ 2 := sq_nonneg _
        rw [hk] at hid2
        linarith [show 3 * ((p : ℤ) * k) ^ 2 = 3 * (p : ℤ) ^ 2 * k ^ 2 by ring]
      have hmul : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ 2 * k ^ 2 := by
        simpa using mul_le_mul_of_nonneg_left hk1 hp_sq_pos.le
      linarith
    exfalso
    have hpos : (0 : ℤ) < (x₁ : ℤ) * y₂ + x₂ * y₁ := by positivity
    rw [hk, hk0, mul_zero] at hpos
    exact lt_irrefl 0 hpos

/-- **Existence and uniqueness of positive representation by $x^2 + 3y^2$**: if $p \in \mathbb{N}$
is a prime satisfying $p \equiv 1 \pmod{3}$, then there exists a unique pair $(x, y)$ of positive
natural numbers such that $p = x^2 + 3y^2$. -/
theorem existsUnique_sq_add_three_mul_sq_of_prime_mod_three_eq_one {p : ℕ}
    (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃! xy : ℕ × ℕ, 0 < xy.1 ∧ 0 < xy.2 ∧ p = xy.1 ^ 2 + 3 * xy.2 ^ 2 := by
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_sq_add_three_mul_sq_of_prime_mod_three_eq_one hp hp3
  refine ⟨(x, y), ⟨hx, hy, hxy⟩, ?_⟩
  rintro ⟨x', y'⟩ ⟨hx', hy', hxy'⟩
  obtain ⟨hx_eq, hy_eq⟩ := eq_of_sq_add_three_mul_sq_eq_prime hp hx' hy' hxy' hx hy hxy
  exact Prod.ext hx_eq hy_eq

/-- **Characterization of primes congruent to $1$ modulo $3$ via $x^2 + 3y^2$**: a prime
$p \in \mathbb{N}$ satisfies $p \equiv 1 \pmod{3}$ if and only if there exists a unique pair
$(x, y)$ of positive natural numbers such that $p = x^2 + 3y^2$. -/
theorem prime_mod_three_eq_one_iff_existsUnique {p : ℕ} (hp : p.Prime) :
    p % 3 = 1 ↔
      ∃! xy : ℕ × ℕ, 0 < xy.1 ∧ 0 < xy.2 ∧ p = xy.1 ^ 2 + 3 * xy.2 ^ 2 := by
  refine ⟨existsUnique_sq_add_three_mul_sq_of_prime_mod_three_eq_one hp, ?_⟩
  rintro ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, -⟩
  have hp4 : 4 ≤ p := by nlinarith
  have hp_ne_three : p ≠ 3 := by omega
  set q := x / 3
  have hx_div : x = 3 * q + x % 3 := (Nat.div_add_mod x 3).symm
  have hx_mod_lt : x % 3 < 3 := Nat.mod_lt x (by decide)
  interval_cases hxm : x % 3
  · rw [add_zero] at hx_div
    have hp3 : p = 3 * (3 * q ^ 2 + y ^ 2) := by
      rw [hxy, hx_div]
      ring
    have hd3 : 3 ∣ p := ⟨3 * q ^ 2 + y ^ 2, hp3⟩
    exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd3).symm hp_ne_three
  · have hp3 : p = 3 * (3 * q ^ 2 + 2 * q + y ^ 2) + 1 := by
      rw [hxy, hx_div]
      ring
    omega
  · have hp3 : p = 3 * (3 * q ^ 2 + 4 * q + 1 + y ^ 2) + 1 := by
      rw [hxy, hx_div]
      ring
    omega

end Papers.arxiv_2511_19763
