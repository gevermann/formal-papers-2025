module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. David Christopher and M. Davamani Christober, "On asymptotic formula of the partition function
p_A(n)", arXiv:2509.17193 (v1; originally INTEGERS, Vol. 14 (2014) #A2),
https://arxiv.org/abs/2509.17193. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_17193.Basic

import PaperLib.NumberTheory.BernoulliPolynomial.DiscreteAntidifference
import Papers.arxiv_2509_17193.Errata
import Papers.arxiv_2509_17193.RecurrenceStep

/-!
# Constituent Polynomials and Quasi-Polynomiality of Restricted Partitions

Proof of the quasi-polynomial structure, exact constituent degrees, and leading coefficients of the
restricted partition function $p_A(n)$ via finite-difference recurrences and discrete
antidifferentiation:

- **Main inductive theorem and quasi-polynomiality**: simultaneous construction of constituent
  polynomials with exact degree $k - 1$ and leading coefficient
  $(\prod_{a \in A} a)^{k - 2} / (k - 1)!$ (`exists_constituent_poly_partCount`), implying
  `isPaperQuasiPolynomialOfPeriod_partCount`, `isPaperQuasiPolynomial_partCount`, and the general
  period-$\prod_{a \in A} a$ theorem `isQuasiPolynomialOfPeriod_partCount_prod` for all nonempty
  finite sets of positive integers.

The base case `k = 2`, linear congruences, and inductive difference equations live in
`Papers.«arxiv-2509.17193».RecurrenceStep`.

## Main declarations

- `Papers.«arxiv-2509.17193».exists_constituent_poly_partCount`,
  `Papers.«arxiv-2509.17193».isPaperQuasiPolynomialOfPeriod_partCount`,
  `Papers.«arxiv-2509.17193».isPaperQuasiPolynomial_partCount`,
  `Papers.«arxiv-2509.17193».isQuasiPolynomialOfPeriod_partCount_prod`.

## Source correspondence

Source paper: `arXiv:2509.17193v1` (`p_A_n_.tex`, Section 2.2):
- Statements 1 and 2 (lines 148–152, 172–194): `exists_constituent_poly_partCount`,
  `isPaperQuasiPolynomialOfPeriod_partCount`, `isPaperQuasiPolynomial_partCount`, and
  generalization `isQuasiPolynomialOfPeriod_partCount_prod` (with `2 ≤ A.card` in
  `exists_constituent_poly_partCount` for the `α > 1` quasi-period convention, `k = 1` covered
  in `isQuasiPolynomialOfPeriod_partCount_prod`, and the inductive-step summand count
  `(∏ b ∈ A.erase ak, b) / s` and coprimality `Nat.Coprime ak s`).
-/

public section

namespace Papers.arxiv_2509_17193

open scoped Finset BigOperators Polynomial

/-! ### Main inductive theorem and quasi-polynomiality -/

private lemma coprime_erase_gcd_of_gcd_eq_one {A : Finset ℕ} (hgcd : A.gcd id = 1)
    {ak : ℕ} (hak : ak ∈ A) : Nat.Coprime ak ((A.erase ak).gcd id) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd ak ((A.erase ak).gcd id)
  have hg_dvd : g ∣ A.gcd id := by
    refine Finset.dvd_gcd fun a ha ↦ ?_
    by_cases h : a = ak
    · subst h
      exact Nat.gcd_dvd_left _ _
    · exact dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd (Finset.mem_erase.mpr ⟨h, ha⟩))
  rw [hgcd] at hg_dvd
  exact Nat.dvd_one.mp hg_dvd

private lemma constituent_poly_base {A : Finset ℕ} (hcard : A.card = 2)
    (hpos : ∀ a ∈ A, 0 < a) (hgcd : A.gcd id = 1) :
    1 < ∏ a ∈ A, a ∧
      ∃ Q : Fin (∏ a ∈ A, a) → ℚ[X],
        (∀ (r : Fin (∏ a ∈ A, a)) (l : ℕ),
          (partCount (A : Set ℕ) ((∏ a ∈ A, a) * l + r.val) : ℚ) = (Q r).eval (l : ℚ)) ∧
        (∀ r : Fin (∏ a ∈ A, a), (Q r).natDegree = A.card - 1) ∧
        (∀ r : Fin (∏ a ∈ A, a), (Q r).degree = ((A.card - 1 : ℕ) : WithBot ℕ)) ∧
        (∀ r : Fin (∏ a ∈ A, a),
          (Q r).leadingCoeff =
            ((∏ a ∈ A, a : ℚ) ^ (A.card - 2)) / (((A.card - 1).factorial : ℕ) : ℚ)) := by
  obtain ⟨a₁, a₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  have ha₁ : 0 < a₁ := hpos a₁ (by simp)
  have ha₂ : 0 < a₂ := hpos a₂ (by simp)
  have hcop : Nat.Coprime a₁ a₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd : Nat.gcd a₁ a₂ ∣ ({a₁, a₂} : Finset ℕ).gcd id := by
      refine Finset.dvd_gcd fun a ha ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with h | h <;> rw [h]
      · exact Nat.gcd_dvd_left a₁ a₂
      · exact Nat.gcd_dvd_right a₁ a₂
    rw [hgcd] at hdvd
    exact Nat.dvd_one.mp hdvd
  have hM : ∏ a ∈ ({a₁, a₂} : Finset ℕ), a = a₁ * a₂ := Finset.prod_pair hne
  have h1M : 1 < ∏ a ∈ ({a₁, a₂} : Finset ℕ), a :=
    one_lt_prod_of_two_le_card hpos (by rw [hcard])
  have hcoe : (({a₁, a₂} : Finset ℕ) : Set ℕ) = ({a₁, a₂} : Set ℕ) := by simp
  refine ⟨h1M, fun r ↦ Polynomial.X + Polynomial.C (partCount ({a₁, a₂} : Set ℕ) r.val : ℚ),
    ?_, ?_, ?_, ?_⟩
  · intro r l
    have hval := partCount_pair_mul_add ha₁ ha₂ hne hcop l r.val
    rw [← hM] at hval
    rw [hcoe, hval]
    simp [Polynomial.eval_add, Polynomial.eval_X]
  · intro r
    rw [Polynomial.natDegree_X_add_C, hcard]
  · intro r
    rw [Polynomial.degree_X_add_C, hcard]
    rfl
  · intro r
    rw [(Polynomial.monic_X_add_C _).leadingCoeff, hcard]
    norm_num [Nat.factorial]

private lemma summand_poly_props {Q' : ℚ[X]} {n P' ak s : ℕ} (q : ℤ)
    (hdeg : Q'.natDegree = n + 1)
    (hlc : Q'.leadingCoeff = (P' : ℚ) ^ n / (((n + 1).factorial : ℕ) : ℚ))
    (hak : 0 < ak) (hs : 0 < s) :
    let L : ℚ[X] := Polynomial.C (((ak * s ^ (n + 1) : ℕ) : ℚ)) * (Polynomial.X + 1) +
      Polynomial.C (q : ℚ)
    let R : ℚ[X] := Q'.comp L
    R.natDegree = n + 1 ∧
      R.leadingCoeff =
        ((P' : ℚ) ^ n / (((n + 1).factorial : ℕ) : ℚ)) *
          ((ak : ℚ) * (s : ℚ) ^ (n + 1)) ^ (n + 1) := by
  intro L R
  have ha_pos : (0 : ℚ) < ((ak * s ^ (n + 1) : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos hak (pow_pos hs (n + 1))
  have ha0 : ((ak * s ^ (n + 1) : ℕ) : ℚ) ≠ 0 := ha_pos.ne'
  have hL_eq : L = Polynomial.C ((ak * s ^ (n + 1) : ℕ) : ℚ) * Polynomial.X +
      Polynomial.C (((ak * s ^ (n + 1) : ℕ) : ℚ) + (q : ℚ)) := by
    simp only [L, mul_add, mul_one, map_add]
    ring
  have hL_deg : L.natDegree = 1 := by
    rw [hL_eq, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ ha0]
  have hL_lc : L.leadingCoeff = ((ak * s ^ (n + 1) : ℕ) : ℚ) := by
    have hdeg_C : (Polynomial.C (((ak * s ^ (n + 1) : ℕ) : ℚ) + (q : ℚ))).degree <
        (Polynomial.C ((ak * s ^ (n + 1) : ℕ) : ℚ) * Polynomial.X).degree := by
      refine lt_of_le_of_lt Polynomial.degree_C_le ?_
      rw [Polynomial.degree_C_mul_X ha0]
      exact WithBot.coe_lt_coe.mpr Nat.zero_lt_one
    rw [hL_eq, add_comm, Polynomial.leadingCoeff_add_of_degree_lt hdeg_C,
      Polynomial.leadingCoeff_C_mul_X]
  have hR_deg : R.natDegree = n + 1 := by
    rw [Polynomial.natDegree_comp, hdeg, hL_deg, mul_one]
  have hR_lc : R.leadingCoeff =
      ((P' : ℚ) ^ n / (((n + 1).factorial : ℕ) : ℚ)) *
        ((ak : ℚ) * (s : ℚ) ^ (n + 1)) ^ (n + 1) := by
    rw [Polynomial.leadingCoeff_comp (by rw [hL_deg]; exact one_ne_zero), hlc, hL_lc, hdeg]
    push_cast
    rfl
  exact ⟨hR_deg, hR_lc⟩

private lemma sum_summand_poly_deg_and_lc {P ak s P' n M : ℕ} {S : Finset ℕ}
    {R : ℕ → ℚ[X]} (hs_pos : 0 < s) (hM_pos : 0 < M) (hM_eq : ak * P = M)
    (hP_eq : P = s ^ (n + 2) * P') (hs_dvd_P : s ∣ P) (hcardS : #S = P / s)
    (hR_props : ∀ i,
      (R i).natDegree = n + 1 ∧
      (R i).leadingCoeff =
        ((P' : ℚ) ^ n / (((n + 1).factorial : ℕ) : ℚ)) *
          ((ak : ℚ) * (s : ℚ) ^ (n + 1)) ^ (n + 1)) :
    (∑ i ∈ S, R i).natDegree = n + 1 ∧
      (∑ i ∈ S, R i).leadingCoeff = ((M : ℚ) ^ (n + 1)) / (((n + 1).factorial : ℕ) : ℚ) ∧
      (∑ i ∈ S, R i) ≠ 0 := by
  have hcoeff_top : (∑ i ∈ S, R i).coeff (n + 1) =
      ((M : ℚ) ^ (n + 1)) / (((n + 1).factorial : ℕ) : ℚ) := by
    rw [Polynomial.finsetSum_coeff]
    have hterm : ∀ i ∈ S, (R i).coeff (n + 1) =
        ((P' : ℚ) ^ n / (((n + 1).factorial : ℕ) : ℚ)) *
          ((ak : ℚ) * (s : ℚ) ^ (n + 1)) ^ (n + 1) := fun i _ ↦ by
      calc (R i).coeff (n + 1) = (R i).coeff (R i).natDegree := by rw [(hR_props i).1]
        _ = (R i).leadingCoeff := rfl
        _ = _ := (hR_props i).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcardS]
    have hPdiv : ((P / s : ℕ) : ℚ) = (P : ℚ) / (s : ℚ) :=
      Nat.cast_div hs_dvd_P (Nat.cast_ne_zero.mpr hs_pos.ne')
    have hP'_div : (P' : ℚ) = (P : ℚ) / (s : ℚ) ^ (n + 2) := by
      have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
      have hPZ : (P : ℚ) = (s : ℚ) ^ (n + 2) * (P' : ℚ) := by exact_mod_cast hP_eq
      rw [hPZ, mul_div_cancel_left₀ _ (pow_ne_zero _ hs0)]
    rw [hPdiv, hP'_div]
    have hrep := repaired_leading_coeff_product (P := P) (ak := ak) (s := s) (k := n + 3)
      hs_pos (by omega)
    simp only [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
      show n + 3 - 3 = n by omega] at hrep
    calc ((P : ℚ) / (s : ℚ)) *
          (((P : ℚ) / (s : ℚ) ^ (n + 2)) ^ n / (((n + 1).factorial : ℕ) : ℚ) *
            ((ak : ℚ) * (s : ℚ) ^ (n + 1)) ^ (n + 1))
        = ((P : ℚ) / (s : ℚ)) *
            (((P : ℚ) / (s : ℚ) ^ (n + 2)) ^ n *
              (((ak : ℚ) ^ (n + 1) * (s : ℚ) ^ ((n + 1) ^ 2)) /
                (((n + 1).factorial : ℕ) : ℚ))) := by
            rw [mul_pow, ← pow_mul]
            ring
      _ = ((P * ak : ℚ) ^ (n + 1)) / (((n + 1).factorial : ℕ) : ℚ) := hrep
      _ = ((M : ℚ) ^ (n + 1)) / (((n + 1).factorial : ℕ) : ℚ) := by
            have hMQ : (P : ℚ) * (ak : ℚ) = (M : ℚ) := by
              exact_mod_cast (mul_comm P ak).trans hM_eq
            rw [hMQ]
  have hcoeff_high : ∀ j : ℕ, n + 1 < j → (∑ i ∈ S, R i).coeff j = 0 := fun j hj ↦ by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(hR_props i).1]; exact hj)
  have hM0 : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM_pos
  have hcoeff_ne : (∑ i ∈ S, R i).coeff (n + 1) ≠ 0 := by
    rw [hcoeff_top]
    positivity
  have hnat : (∑ i ∈ S, R i).natDegree = n + 1 :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_high) hcoeff_ne
  have hlc : (∑ i ∈ S, R i).leadingCoeff =
      ((M : ℚ) ^ (n + 1)) / (((n + 1).factorial : ℕ) : ℚ) := by
    rw [Polynomial.leadingCoeff, hnat, hcoeff_top]
  have hne : ∑ i ∈ S, R i ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by rw [hlc]; positivity)
  exact ⟨hnat, hlc, hne⟩

private lemma step_eval_eq_sum_eval {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    {ak : ℕ} (hak : ak ∈ A) {n : ℕ} (hcard : A.card = n + 3)
    (Q' : Fin (∏ b' ∈ (A.erase ak).image (· / (A.erase ak).gcd id), b') → ℚ[X])
    (hQ'_eval : ∀ r' l',
      (partCount (((A.erase ak).image (· / (A.erase ak).gcd id) : Finset ℕ) : Set ℕ)
        ((∏ b' ∈ (A.erase ak).image (· / (A.erase ak).gcd id), b') * l' + r'.val) : ℚ) =
        (Q' r').eval (l' : ℚ))
    (hP'_pos : 0 < ∏ b' ∈ (A.erase ak).image (· / (A.erase ak).gcd id), b')
    (r : Fin (∏ a ∈ A, a)) (m : ℕ) :
    let B := A.erase ak
    let P := ∏ b ∈ B, b
    let s := B.gcd id
    let P' := ∏ b' ∈ B.image (· / s), b'
    let S := (Finset.range P).filter (fun i ↦ (s : ℤ) ∣ ((r.val : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ)))
    (partCount (A : Set ℕ) ((∏ a ∈ A, a) * (m + 1) + r.val) : ℚ) -
        (partCount (A : Set ℕ) ((∏ a ∈ A, a) * m + r.val) : ℚ) =
      (∑ i ∈ S,
        (Q' ⟨((((r.val : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ)) / (s : ℤ)) % (P' : ℤ)).toNat,
          by
            have hP'Z : (0 : ℤ) < (P' : ℤ) := Int.natCast_pos.mpr hP'_pos
            have hP'0 : (P' : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hP'_pos.ne'
            have hnn := Int.emod_nonneg (((r.val : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ)) / (s : ℤ)) hP'0
            exact Int.ofNat_lt.mp (by
              rw [Int.toNat_of_nonneg hnn]
              exact Int.emod_lt_of_pos _ hP'Z)⟩).comp
          (Polynomial.C ((ak * s ^ (n + 1) : ℕ) : ℚ) * (Polynomial.X + 1) +
            Polynomial.C ((((r.val : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ)) / (s : ℤ) / (P' : ℤ) : ℤ) :
              ℚ))).eval (m : ℚ) := by
  intro B P s P' S
  have hB_card : B.card = n + 2 := by rw [Finset.card_erase_of_mem hak, hcard]; omega
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hposB : ∀ b ∈ B, 0 < b := fun b hb ↦ hpos b (Finset.mem_of_mem_erase hb)
  have ⟨hs_pos, hP_eq, _⟩ := prod_erase_eq_pow_mul_prod_image hB_ne hposB
  have hscaled := partCount_succ_mul_add_eq_sum_scaled hpos hak hB_ne m r.val
  have hQ := congrArg (fun k : ℕ ↦ (k : ℚ)) hscaled
  rw [Nat.cast_add, Nat.cast_sum] at hQ
  rw [sub_eq_iff_eq_add]
  refine hQ.trans ?_
  rw [add_comm]
  congr 1
  rw [← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_filter, Finset.mem_range] at hi
  have hspec := ediv_emod_scaled_spec (P := P) (P' := P') (ak := ak) (s := s)
    (k := n + 2) (l := m + 1) (r := r.val) (i := i)
    (hP_eq.trans (by rw [hB_card])) (by omega) (hpos ak hak) hs_pos hP'_pos hi.1
    (Nat.succ_le_succ (Nat.zero_le m)) hi.2
  dsimp only at hspec
  rw [hB_card, show n + 2 - 1 = n + 1 by omega]
  have hQ_nn : 0 ≤ (ak : ℤ) * (s : ℤ) ^ (n + 1) * ((m : ℤ) + 1) +
      ((r.val : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ)) / (s : ℤ) / (P' : ℤ) := by
    simpa [show n + 2 - 1 = n + 1 by omega, Nat.cast_add, Nat.cast_one] using hspec.2.1
  rw [hQ'_eval ⟨((((r.val : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ)) / (s : ℤ)) % (P' : ℤ)).toNat,
    hspec.1⟩]
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
  congr 1
  rw [← Int.cast_natCast (R := ℚ), Int.toNat_of_nonneg hQ_nn]
  push_cast
  ring

private lemma constituent_poly_step {n : ℕ} {A : Finset ℕ} (hcard : A.card = n + 3)
    (hpos : ∀ a ∈ A, 0 < a) (hgcd : A.gcd id = 1)
    (ih : ∀ {B : Finset ℕ}, B.card = n + 2 → (∀ b ∈ B, 0 < b) → B.gcd id = 1 →
      1 < ∏ b ∈ B, b ∧
        ∃ Q : Fin (∏ b ∈ B, b) → ℚ[X],
          (∀ (r : Fin (∏ b ∈ B, b)) (l : ℕ),
            (partCount (B : Set ℕ) ((∏ b ∈ B, b) * l + r.val) : ℚ) = (Q r).eval (l : ℚ)) ∧
          (∀ r : Fin (∏ b ∈ B, b), (Q r).natDegree = B.card - 1) ∧
          (∀ r : Fin (∏ b ∈ B, b), (Q r).degree = ((B.card - 1 : ℕ) : WithBot ℕ)) ∧
          (∀ r : Fin (∏ b ∈ B, b),
            (Q r).leadingCoeff =
              ((∏ b ∈ B, b : ℚ) ^ (B.card - 2)) / (((B.card - 1).factorial : ℕ) : ℚ))) :
    1 < ∏ a ∈ A, a ∧
      ∃ Q : Fin (∏ a ∈ A, a) → ℚ[X],
        (∀ (r : Fin (∏ a ∈ A, a)) (l : ℕ),
          (partCount (A : Set ℕ) ((∏ a ∈ A, a) * l + r.val) : ℚ) = (Q r).eval (l : ℚ)) ∧
        (∀ r : Fin (∏ a ∈ A, a), (Q r).natDegree = A.card - 1) ∧
        (∀ r : Fin (∏ a ∈ A, a), (Q r).degree = ((A.card - 1 : ℕ) : WithBot ℕ)) ∧
        (∀ r : Fin (∏ a ∈ A, a),
          (Q r).leadingCoeff =
            ((∏ a ∈ A, a : ℚ) ^ (A.card - 2)) / (((A.card - 1).factorial : ℕ) : ℚ)) := by
  have h1M : 1 < ∏ a ∈ A, a := one_lt_prod_of_two_le_card hpos (by omega)
  obtain ⟨ak, hak⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  set B := A.erase ak
  have hB_card : B.card = n + 2 := by rw [Finset.card_erase_of_mem hak, hcard]; omega
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hposB : ∀ b ∈ B, 0 < b := fun b hb ↦ hpos b (Finset.mem_of_mem_erase hb)
  set P := ∏ b ∈ B, b
  set s := B.gcd id
  set B' := B.image (· / s)
  set P' := ∏ b' ∈ B', b'
  have ⟨hs_pos, hP_eq, hs_dvd_P⟩ := prod_erase_eq_pow_mul_prod_image hB_ne hposB
  have hcop : Nat.Coprime ak s := coprime_erase_gcd_of_gcd_eq_one hgcd hak
  have hB'_card : B'.card = n + 2 := (card_image_div_gcd B).trans hB_card
  have hposB' : ∀ b' ∈ B', 0 < b' := fun b' hb' ↦ pos_of_mem_image_div_gcd hposB hb'
  have hgcdB' : B'.gcd id = 1 := gcd_image_div_gcd_eq_one hB_ne hposB
  obtain ⟨h1P', Q', hQ'_eval, hQ'_natDeg, _, hQ'_lc⟩ := ih hB'_card hposB' hgcdB'
  have hP'_pos : 0 < P' := lt_trans Nat.zero_lt_one h1P'
  have hak_pos : 0 < ak := hpos ak hak
  have hM_eq : ak * P = ∏ a ∈ A, a := Finset.mul_prod_erase A id hak
  let S : Fin (∏ a ∈ A, a) → Finset ℕ := fun r ↦
    (Finset.range P).filter (fun i ↦ (s : ℤ) ∣ ((r.val : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ)))
  let rOf : Fin (∏ a ∈ A, a) → ℕ → ℕ := fun r i ↦
    ((((r.val : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ)) / (s : ℤ)) % (P' : ℤ)).toNat
  have hrOf_lt : ∀ r i, rOf r i < P' := fun r i ↦ by
    have hP'Z : (0 : ℤ) < (P' : ℤ) := Int.natCast_pos.mpr hP'_pos
    have hP'0 : (P' : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hP'_pos.ne'
    have hnn := Int.emod_nonneg (((r.val : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ)) / (s : ℤ)) hP'0
    exact Int.ofNat_lt.mp (by
      dsimp only [rOf]
      rw [Int.toNat_of_nonneg hnn]
      exact Int.emod_lt_of_pos _ hP'Z)
  let R : Fin (∏ a ∈ A, a) → ℕ → ℚ[X] := fun r i ↦
    (Q' ⟨rOf r i, hrOf_lt r i⟩).comp
      (Polynomial.C ((ak * s ^ (n + 1) : ℕ) : ℚ) * (Polynomial.X + 1) +
        Polynomial.C ((((r.val : ℤ) - ((i : ℕ) : ℤ) * (ak : ℤ)) / (s : ℤ) / (P' : ℤ) : ℤ) : ℚ))
  let D : Fin (∏ a ∈ A, a) → ℚ[X] := fun r ↦ ∑ i ∈ S r, R r i
  have hD_deg : ∀ r : Fin (∏ a ∈ A, a),
      (D r).natDegree = n + 1 ∧
      (D r).leadingCoeff = ((∏ a ∈ A, a : ℚ) ^ (n + 1)) / (((n + 1).factorial : ℕ) : ℚ) ∧
      D r ≠ 0 := fun r ↦ by
    have hstep := sum_summand_poly_deg_and_lc (S := S r) (R := R r) hs_pos
      (lt_trans Nat.zero_lt_one h1M) hM_eq (hP_eq.trans (by rw [hB_card])) hs_dvd_P
      (card_filter_dvd_sub_mul (r := r.val) hs_pos hs_dvd_P hcop) fun i ↦ by
        have hnd : (Q' ⟨rOf r i, hrOf_lt r i⟩).natDegree = n + 1 := by
          rw [hQ'_natDeg, hB'_card]; omega
        have hlc : (Q' ⟨rOf r i, hrOf_lt r i⟩).leadingCoeff =
            (P' : ℚ) ^ n / (((n + 1).factorial : ℕ) : ℚ) := by
          rw [hQ'_lc, hB'_card]
          push_cast [P']
          simp
        exact summand_poly_props _ hnd hlc hak_pos hs_pos
    simpa only [Nat.cast_prod] using hstep
  have hstep_eval : ∀ (r : Fin (∏ a ∈ A, a)) (m : ℕ),
      (partCount (A : Set ℕ) ((∏ a ∈ A, a) * (m + 1) + r.val) : ℚ) -
        (partCount (A : Set ℕ) ((∏ a ∈ A, a) * m + r.val) : ℚ) = (D r).eval (m : ℚ) :=
    fun r m ↦ step_eval_eq_sum_eval hpos hak hcard Q' hQ'_eval hP'_pos r m
  refine ⟨h1M, fun r ↦ Polynomial.discreteAntidiff (D r) +
      Polynomial.C (partCount (A : Set ℕ) r.val : ℚ), ?_, ?_, ?_, ?_⟩
  · intro r l
    have hsum : (partCount (A : Set ℕ) ((∏ a ∈ A, a) * l + r.val) : ℚ) =
        (partCount (A : Set ℕ) r.val : ℚ) + ∑ m ∈ Finset.range l, (D r).eval (m : ℚ) := by
      induction l with
      | zero => simp
      | succ l ih_l => rw [Finset.sum_range_succ, ← hstep_eval r l, ih_l]; ring
    rw [hsum, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.sum_range_eval_eq_eval_discreteAntidiff (D r) l, add_comm]
  · intro r
    have hne := (hD_deg r).2.2
    have hdeg_lt : (Polynomial.C (partCount (A : Set ℕ) r.val : ℚ)).degree <
        (Polynomial.discreteAntidiff (D r)).degree := by
      rw [Polynomial.degree_discreteAntidiff hne, (hD_deg r).1]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Nat.succ_pos (n + 1)))
    dsimp only
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt,
      Polynomial.natDegree_discreteAntidiff hne, (hD_deg r).1, hcard]
    simp
  · intro r
    have hne := (hD_deg r).2.2
    have hdeg_anti : (Polynomial.discreteAntidiff (D r)).degree = ((n + 2 : ℕ) : WithBot ℕ) := by
      rw [Polynomial.degree_discreteAntidiff hne, (hD_deg r).1]
    have hdeg_lt : (Polynomial.C (partCount (A : Set ℕ) r.val : ℚ)).degree <
        (Polynomial.discreteAntidiff (D r)).degree := by
      rw [hdeg_anti]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Nat.succ_pos (n + 1)))
    dsimp only
    rw [Polynomial.degree_add_eq_left_of_degree_lt hdeg_lt, hdeg_anti, hcard]
    simp
  · intro r
    have hne := (hD_deg r).2.2
    have hdeg_lt : (Polynomial.C (partCount (A : Set ℕ) r.val : ℚ)).degree <
        (Polynomial.discreteAntidiff (D r)).degree := by
      rw [Polynomial.degree_discreteAntidiff hne, (hD_deg r).1]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Nat.succ_pos (n + 1)))
    dsimp only
    rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt hdeg_lt,
      Polynomial.leadingCoeff_discreteAntidiff hne, (hD_deg r).1, (hD_deg r).2.1, hcard]
    simp only [show n + 3 - 2 = n + 1 by omega, show n + 3 - 1 = n + 2 by omega]
    have hfac : ((n + 2).factorial : ℚ) =
        ((n + 2 : ℕ) : ℚ) * (((n + 1).factorial : ℕ) : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, div_div]
    congr 1
    push_cast
    ring

private lemma exists_constituent_poly_partCount_aux :
    ∀ n : ℕ, ∀ {A : Finset ℕ}, A.card = n + 2 → (∀ a ∈ A, 0 < a) → A.gcd id = 1 →
      1 < ∏ a ∈ A, a ∧
        ∃ Q : Fin (∏ a ∈ A, a) → ℚ[X],
          (∀ (r : Fin (∏ a ∈ A, a)) (l : ℕ),
            (partCount (A : Set ℕ) ((∏ a ∈ A, a) * l + r.val) : ℚ) = (Q r).eval (l : ℚ)) ∧
          (∀ r : Fin (∏ a ∈ A, a), (Q r).natDegree = A.card - 1) ∧
          (∀ r : Fin (∏ a ∈ A, a), (Q r).degree = ((A.card - 1 : ℕ) : WithBot ℕ)) ∧
          (∀ r : Fin (∏ a ∈ A, a),
            (Q r).leadingCoeff =
              ((∏ a ∈ A, a : ℚ) ^ (A.card - 2)) / (((A.card - 1).factorial : ℕ) : ℚ))
  | 0, _, hcard, hpos, hgcd => constituent_poly_base hcard hpos hgcd
  | n + 1, _, hcard, hpos, hgcd =>
      constituent_poly_step hcard hpos hgcd (exists_constituent_poly_partCount_aux n)

/-- Main inductive theorem: for any finite set `A` of positive integers with `2 ≤ A.card` and
`A.gcd id = 1`, `M := ∏ a ∈ A, a > 1`, and there exists a family of constituent polynomials
`Q : Fin M → ℚ[X]` representing `partCount A (M * l + r)` for all `l : ℕ`, each of degree
`A.card - 1` and leading coefficient `(M : ℚ) ^ (A.card - 2) / (A.card - 1)!`. -/
theorem exists_constituent_poly_partCount {A : Finset ℕ} (hk : 2 ≤ A.card)
    (hpos : ∀ a ∈ A, 0 < a) (hgcd : A.gcd id = 1) :
    1 < ∏ a ∈ A, a ∧
      ∃ Q : Fin (∏ a ∈ A, a) → ℚ[X],
        (∀ (r : Fin (∏ a ∈ A, a)) (l : ℕ),
          (partCount (A : Set ℕ) ((∏ a ∈ A, a) * l + r.val) : ℚ) = (Q r).eval (l : ℚ)) ∧
        (∀ r : Fin (∏ a ∈ A, a), (Q r).natDegree = A.card - 1) ∧
        (∀ r : Fin (∏ a ∈ A, a), (Q r).degree = ((A.card - 1 : ℕ) : WithBot ℕ)) ∧
        (∀ r : Fin (∏ a ∈ A, a),
          (Q r).leadingCoeff =
            ((∏ a ∈ A, a : ℚ) ^ (A.card - 2)) / (((A.card - 1).factorial : ℕ) : ℚ)) := by
  have hcard : A.card = (A.card - 2) + 2 := (Nat.sub_add_cancel hk).symm
  exact exists_constituent_poly_partCount_aux (A.card - 2) hcard hpos hgcd

/-- For any finite set `A` of positive integers with `2 ≤ A.card` and `A.gcd id = 1`,
`n ↦ (partCount (A : Set ℕ) n : ℚ)` is a residue-indexed quasi-polynomial of quasi-period
`∏ a ∈ A, a`. -/
theorem isPaperQuasiPolynomialOfPeriod_partCount {A : Finset ℕ} (hk : 2 ≤ A.card)
    (hpos : ∀ a ∈ A, 0 < a) (hgcd : A.gcd id = 1) :
    IsPaperQuasiPolynomialOfPeriod ℚ (∏ a ∈ A, a)
      (fun n ↦ (partCount (A : Set ℕ) n : ℚ)) := by
  obtain ⟨hM, Q, heval, _, _, _⟩ := exists_constituent_poly_partCount hk hpos hgcd
  exact ⟨hM, Q, heval⟩

/-- For any finite set `A` of positive integers with `2 ≤ A.card` and `A.gcd id = 1`,
`n ↦ (partCount (A : Set ℕ) n : ℚ)` is a residue-indexed quasi-polynomial. -/
theorem isPaperQuasiPolynomial_partCount {A : Finset ℕ} (hk : 2 ≤ A.card)
    (hpos : ∀ a ∈ A, 0 < a) (hgcd : A.gcd id = 1) :
    IsPaperQuasiPolynomial ℚ (fun n ↦ (partCount (A : Set ℕ) n : ℚ)) :=
  ⟨∏ a ∈ A, a, isPaperQuasiPolynomialOfPeriod_partCount hk hpos hgcd⟩

private lemma isQuasiPolynomialOfPeriod_partCount_of_gcd_one {A : Finset ℕ} (hA : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a) (hgcd : A.gcd id = 1) :
    IsQuasiPolynomialOfPeriod ℚ (∏ a ∈ A, a) (fun n ↦ (partCount (A : Set ℕ) n : ℚ)) := by
  by_cases hk : 2 ≤ A.card
  · have hpaper := isPaperQuasiPolynomialOfPeriod_partCount hk hpos hgcd
    have h1M : 1 < ∏ a ∈ A, a := one_lt_prod_of_two_le_card hpos hk
    exact (isPaperQuasiPolynomialOfPeriod_iff_isQuasiPolynomialOfPeriod h1M).mp hpaper
  · have hk1 : A.card = 1 := by
      have hpos_card : 0 < A.card := Finset.card_pos.mpr hA
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hk1
    have ha : a = 1 := by simpa using hgcd
    subst ha
    have hconst : (fun n ↦ (partCount (({1} : Finset ℕ) : Set ℕ) n : ℚ)) = fun _ ↦ (1 : ℚ) := by
      ext n
      rw [Finset.coe_singleton, partCount_singleton one_pos n]
      simp
    rw [hconst]
    simpa using isQuasiPolynomialOfPeriod_const (R := ℚ) 1

/-- For any nonempty finite set `A` of positive integers (`A.card = 1` and `A.gcd id > 1`
included), `n ↦ (partCount (A : Set ℕ) n : ℚ)` is a quasi-polynomial of period `∏ a ∈ A, a`. -/
theorem isQuasiPolynomialOfPeriod_partCount_prod {A : Finset ℕ} (hA : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a) :
    IsQuasiPolynomialOfPeriod ℚ (∏ a ∈ A, a) (fun n ↦ (partCount (A : Set ℕ) n : ℚ)) := by
  set d := A.gcd id
  set A' := A.image (· / d)
  set T' := ∏ a' ∈ A', a'
  have hA'_ne : A'.Nonempty := hA.image _
  have hposA' : ∀ a' ∈ A', 0 < a' := fun a' ha' ↦ pos_of_mem_image_div_gcd hpos ha'
  have hgcdA' : A'.gcd id = 1 := gcd_image_div_gcd_eq_one hA hpos
  obtain ⟨hT'_pos, P', hP'⟩ :=
    isQuasiPolynomialOfPeriod_partCount_of_gcd_one hA'_ne hposA' hgcdA'
  have ⟨hd_pos, hprod_eq, _⟩ := prod_erase_eq_pow_mul_prod_image hA hpos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hT_pos : 0 < d * T' := Nat.mul_pos hd_pos hT'_pos
  have hq_period : IsQuasiPolynomialOfPeriod ℚ (d * T')
      (fun n ↦ (partCount (A : Set ℕ) n : ℚ)) := by
    refine ⟨hT_pos,
      fun r ↦ if d ∣ r.val then
        (P' ⟨(r.val / d) % T', Nat.mod_lt _ hT'_pos⟩).comp
          (Polynomial.C (d : ℚ)⁻¹ * Polynomial.X)
      else 0,
      fun n ↦ ?_⟩
    dsimp only
    rw [partCount_eq_div_gcd hA hpos n]
    set r : Fin (d * T') := ⟨n % (d * T'), Nat.mod_lt n hT_pos⟩
    have hdiv_r : d ∣ r.val ↔ d ∣ n := by
      dsimp only [r]
      exact Nat.dvd_mod_iff (dvd_mul_right d T')
    by_cases hdn : d ∣ n
    · have hdr : d ∣ r.val := hdiv_r.mpr hdn
      dsimp only at hP'
      rw [ite_eq_left hdn, ite_eq_left hdr, hP' (n / d)]
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have harg : (d : ℚ)⁻¹ * (n : ℚ) = ((n / d : ℕ) : ℚ) := by
        have hn : (n : ℚ) = (d : ℚ) * ((n / d : ℕ) : ℚ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdn).symm
        rw [hn, inv_mul_cancel_left₀ hd_ne]
      have hres : (⟨(n / d) % T', Nat.mod_lt _ hT'_pos⟩ : Fin T') =
          ⟨(r.val / d) % T', Nat.mod_lt _ hT'_pos⟩ := by
        refine Fin.ext ?_
        dsimp only [r]
        have h1 : n / d = T' * (n / (d * T')) + (n % (d * T')) / d := by
          have hdiv := Nat.div_add_mod n (d * T')
          have hr_dvd : d ∣ n % (d * T') := hdr
          have h2 : d * (T' * (n / (d * T')) + (n % (d * T')) / d) = n := by
            rw [mul_add, ← mul_assoc, Nat.mul_div_cancel' hr_dvd]
            exact hdiv
          exact Nat.eq_of_mul_eq_mul_left hd_pos (by rw [Nat.mul_div_cancel' hdn, h2])
        rw [h1, Nat.mul_add_mod_self_left]
      rw [harg, hres]
    · have hdr : ¬ d ∣ r.val := mt hdiv_r.mp hdn
      rw [ite_eq_right hdn, ite_eq_right hdr]
      simp
  have hdvd_prod : d * T' ∣ ∏ a ∈ A, a := by
    have hk : 1 ≤ A.card := Finset.card_pos.mpr hA
    have hd_pow : d ∣ d ^ A.card := dvd_pow_self d (Nat.ne_of_gt hk)
    rw [hprod_eq]
    exact mul_dvd_mul hd_pow (dvd_refl T')
  exact hq_period.of_dvd hdvd_prod (Finset.prod_pos hpos)

end Papers.arxiv_2509_17193

end
