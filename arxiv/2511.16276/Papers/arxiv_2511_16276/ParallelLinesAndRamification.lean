module

/- Source paper attribution (adapted work):
   Authors: Bernhard Heim and Johann Stumpenhusen.
   Title: "On the Detection of Non-Roots of D'Arcais Polynomials", arXiv:2511.16276 (v1),
   https://arxiv.org/abs/2511.16276 (DOI: https://doi.org/10.1007/s40993-026-00705-6).
   Copyright © 2025 Bernhard Heim and Johann Stumpenhusen, retained under CC BY 4.0.
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties per Section 5 (Disclaimer of Warranties and Limitation of Liability).
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the
   source preprint. No endorsement by the original authors is implied. -/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2511_16276.DArcaisPolynomials
public import Papers.arxiv_2511_16276.DedekindKummerSuborders

import Mathlib.FieldTheory.Finite.Extension

/-!
# Non-Roots of D'Arcais Polynomials on Parallel Lines and Unramified/Inert Primes

Formalization of the Dedekind--Kummer non-vanishing mechanism and main non-root theorems on
horizontal translates in cyclotomic and quadratic fields (`arXiv:2511.16276v1`), together with the
cited previous-work theorems of Section 1.2, a counterexample to Theorem 1.6(2) without $p \nmid a$,
and concrete non-vacuity witnesses inside `Papers.«arxiv-2511.16276»`.

## Main declarations
- `dArcaisPoly_aeval_ne_zero_of_splits_of_not_splits_minpoly`,
  `dArcaisPoly_aeval_ne_zero_of_splits_of_exists_inertiaDeg_ne_one`.
- `dArcaisPoly_aeval_mul_zeta_add_ne_zero_of_odd_prime_dvd`,
  `dArcaisPoly_aeval_mul_zeta_add_ne_zero_of_prime_gt_three_or_four_dvd`,
  `dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_mod_eight_eq_five`,
  `dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_mod_three_eq_two`.
- `dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_modEq_zero`,
  `dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_legendreSym_eq_neg_one`,
  `dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_exists_prime`,
  `notRamifiedCounterexampleG`, `notRamifiedThm_item2_counterexample`,
  `not_notRamifiedThm_item2_without_not_dvd`.
- `not_cyclotomic_dvd_dArcais` (for canonical `Polynomial.dArcais ℚ n`),
  `not_cyclotomic_dvd_dArcaisPoly_sigmaOneZ`, `dArcaisPoly_aeval_zeta_ne_zero_of_intValued`,
  `ZmijaLocalModFive`, `ZmijaLocalModSeven`, `ZmijaLocalModEleven`,
  `not_dvd_map_scaledDArcaisPoly_of_zmijaLocalModFive`,
  `not_dvd_map_scaledDArcaisPoly_of_zmijaLocalModSeven`,
  `not_dvd_map_scaledDArcaisPoly_of_zmijaLocalModEleven`,
  `dArcaisPoly_aeval_zeta_ne_zero_of_zmija`,
  `dArcaisPoly_aeval_zeta_add_two_mul_ne_zero`,
  `dArcaisPoly_aeval_zeta_add_three_mul_ne_zero`.
- `zmijaLocalModFive_sigmaOneZ`, `zmijaLocalModSeven_sigmaOneZ`,
  `zmijaLocalModEleven_sigmaOneZ`, `nonvacuity_thm1_2_sigmaOneZ`,
  `nonvacuity_thm1_3_item1_m5`, `nonvacuity_thm1_3_item2_m8`,
  `nonvacuity_thm1_5_item1_m5`, `nonvacuity_thm1_5_item2_m8`,
  `nonvacuity_thm1_5_item3_D5`, `nonvacuity_thm1_5_item4_D2`,
  `nonvacuity_thm1_6_item1_p5_D2`, `nonvacuity_thm1_6_item2_p5_D2`.

## Source correspondence
Source: `arXiv:2511.16276v1` (`paper.tex`).
- §1.2, Thm 1.1 (`paper.tex:110--112`): `not_cyclotomic_dvd_dArcais` (on canonical
  `Polynomial.dArcais ℚ n`) and `not_cyclotomic_dvd_dArcaisPoly_sigmaOneZ`.
- §1.2, Thm 1.2 (`\label{thm:Zmija}`, `paper.tex:116--124`):
  `dArcaisPoly_aeval_zeta_ne_zero_of_intValued`, `ZmijaLocalModFive`, `ZmijaLocalModSeven`,
  `ZmijaLocalModEleven`, `not_dvd_map_scaledDArcaisPoly_of_zmijaLocalModFive`,
  `not_dvd_map_scaledDArcaisPoly_of_zmijaLocalModSeven`,
  `not_dvd_map_scaledDArcaisPoly_of_zmijaLocalModEleven`,
  `dArcaisPoly_aeval_zeta_ne_zero_of_zmija`, with non-vacuity witnesses
  `zmijaLocalModFive_sigmaOneZ`, `zmijaLocalModSeven_sigmaOneZ`, `zmijaLocalModEleven_sigmaOneZ`,
  and `nonvacuity_thm1_2_sigmaOneZ`.
- §1.2, Thm 1.3 (`\label{thm:NoRootsAtAlgebraicIntegersThatAreCongruentToPrimitiveRootsOfUnity}`,
  `paper.tex:128--138`): `dArcaisPoly_aeval_zeta_add_two_mul_ne_zero`,
  `dArcaisPoly_aeval_zeta_add_three_mul_ne_zero`, with non-vacuity witnesses
  `nonvacuity_thm1_3_item1_m5` and `nonvacuity_thm1_3_item2_m8`.
- §1.3, Thm 1.5 (`\label{thm:NonRootsTranslatingWithRationalIntegers}`, `paper.tex:273--284`,
  `469--471`): `dArcaisPoly_aeval_mul_zeta_add_ne_zero_of_odd_prime_dvd`,
  `dArcaisPoly_aeval_mul_zeta_add_ne_zero_of_prime_gt_three_or_four_dvd`,
  `dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_mod_eight_eq_five`,
  `dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_mod_three_eq_two`.
- §1.3, Thm 1.6 (`\label{thm:NotRamifiedThm}`, `paper.tex:288--294`, `479--487`):
  `dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_modEq_zero`,
  `dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_legendreSym_eq_neg_one`,
  `dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_exists_prime`,
  and `not_notRamifiedThm_item2_without_not_dvd`.
- §§2.1, 2.3 (`\label{thm:DedekindKummer}`, `\label{lem:SplittingOfA_n^gModP}`):
  `dArcaisPoly_aeval_ne_zero_of_splits_of_not_splits_minpoly`,
  `dArcaisPoly_aeval_ne_zero_of_splits_of_exists_inertiaDeg_ne_one`.

## Formalization notes
- **Section 1.3, Theorem 1.6(2) (`arXiv:2511.16276v1`, `\label{thm:NotRamifiedThm}`,
  `paper.tex:292`, `480`)**: Item (2) omits $p \nmid a$, which line 480 of the proof explicitly uses
  ("Due to $p \nmid a$ and Lemma 3.3, we may employ the Dedekind--Kummer Theorem again"). At
  $p = 3$, $D = -1$, $a = 6$, $b = -5$, $n = 6$ with $g =$ `notRamifiedCounterexampleG`, all stated
  hypotheses hold while $a\omega_D + b = 6i - 5 \notin \mathbb{R}$ satisfies $P_6^g(6i - 5) = 0$
  (`notRamifiedThm_item2_counterexample`, refuting the unguarded statement in
  `not_notRamifiedThm_item2_without_not_dvd`). Adding $p \nmid a$ yields the true theorem
  (`dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_legendreSym_eq_neg_one`).
-/

public section

namespace Papers.arxiv_2511_16276

open Polynomial
open scoped NumberField Papers.arxiv_2511_16276

/-! ### 1. General Dedekind--Kummer and Minimal-Polynomial Non-Vanishing Mechanism -/

/-- **Minimal-polynomial local obstruction**: if $g(1) = 1$, $A_n^g(X) \pmod p$ splits into linear
factors over $\mathbb{F}_p$, and $\mathrm{minpoly}_{\mathbb{Z}}(\alpha) \pmod p$ does not split over
$\mathbb{F}_p$, then $P_n^g(\alpha) \neq 0$. -/
theorem dArcaisPoly_aeval_ne_zero_of_splits_of_not_splits_minpoly
    {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R] {g : ℕ → ℤ} (hg1 : g 1 = 1)
    {p n : ℕ} [Fact p.Prime]
    (hsplit : ((scaledDArcaisPoly g n).map (Int.castRingHom (ZMod p))).Splits) {α : R}
    (hmin : ¬ ((minpoly ℤ α).map (Int.castRingHom (ZMod p))).Splits) :
    aeval α (dArcaisPoly g n) ≠ 0 := fun h0 ↦ by
  have hα : IsIntegral ℤ α := isIntegral_of_aeval_dArcaisPoly_eq_zero hg1 h0
  have hdvd := Polynomial.map_dvd (Int.castRingHom (ZMod p))
    (minpoly_int_dvd_scaledDArcaisPoly_of_aeval_eq_zero hα h0)
  exact hmin (hsplit.of_dvd ((monic_scaledDArcaisPoly hg1 n).map _).ne_zero hdvd)

/-- **Dedekind--Kummer non-vanishing mechanism**: if $g(1) = 1$, $A_n^g(X) \pmod p$ splits over
$\mathbb{F}_p$, $p \nmid \kappa_\alpha$, and some prime ideal above $p$ in
$\mathcal{O}_{\mathbb{Q}(\alpha)}$ has inertia degree $\neq 1$, then $P_n^g(\alpha) \neq 0$. -/
theorem dArcaisPoly_aeval_ne_zero_of_splits_of_exists_inertiaDeg_ne_one
    {L : Type*} [Field L] [CharZero L] {g : ℕ → ℤ} (hg1 : g 1 = 1) {p n : ℕ} [Fact p.Prime]
    {α : L} [Fact (IsIntegral ℤ α)]
    (hsplit : ((scaledDArcaisPoly g n).map (Int.castRingHom (ZMod p))).Splits)
    (hp_idx : ¬ p ∣ algIntIndex α Fact.out)
    (hP : ∃ P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 (algIntSubfield α)),
      (P.1 : Ideal (𝓞 (algIntSubfield α))).inertiaDeg ℤ ≠ 1) :
    aeval α (dArcaisPoly g n) ≠ 0 := by
  refine dArcaisPoly_aeval_ne_zero_of_splits_of_not_splits_minpoly hg1 hsplit fun hsp ↦ ?_
  obtain ⟨P, hP_ne⟩ := hP
  exact hP_ne ((splits_map_minpoly_int_iff_forall_inertiaDeg_eq_one hp_idx).mp hsp P)

/-! ### 2. Non-Roots on Horizontal Translates in Cyclotomic and Quadratic Fields (Theorem 1.5) -/

private lemma exists_primeOver_algIntSubfield_mul_zeta_add_pow_inertiaDeg_modeq_one
    {L : Type*} [Field L] [CharZero L] {m p : ℕ} (hm : 3 ≤ m) [hp : Fact p.Prime]
    {ζ : L} (hζ : IsPrimitiveRoot ζ m) {a : ℤ} (ha : a ≠ 0) (b : ℤ)
    [Fact (IsIntegral ℤ ((a : L) * ζ + (b : L)))] :
    ∃ P : (Ideal.span {(p : ℤ)}).primesOver
        (𝓞 (algIntSubfield ((a : L) * ζ + (b : L)))),
      p ^ (P.1 : Ideal (𝓞 (algIntSubfield ((a : L) * ζ + (b : L))))).inertiaDeg ℤ ≡
        1 [MOD ordCompl[p] m] := by
  have hm0 : NeZero m := ⟨(Nat.zero_lt_of_lt hm).ne'⟩
  set α : L := (a : L) * ζ + (b : L)
  let K := algIntSubfield α
  have hK_eq : K = IntermediateField.adjoin ℚ ({ζ} : Set L) := by
    change algIntSubfield α = IntermediateField.adjoin ℚ ({ζ} : Set L)
    rw [algIntSubfield_def]
    refine le_antisymm (IntermediateField.adjoin_simple_le_iff.mpr ?_)
      (IntermediateField.adjoin_simple_le_iff.mpr ?_)
    · exact add_mem (mul_mem (IntermediateField.intCast_mem _ a)
        (IntermediateField.mem_adjoin_simple_self ℚ ζ)) (IntermediateField.intCast_mem _ b)
    · have haL : (a : L) ≠ 0 := Int.cast_ne_zero.mpr ha
      have hζ_eq : ζ = (α - (b : L)) / (a : L) := by dsimp only [α]; field_simp [haL]; ring
      rw [hζ_eq]
      exact div_mem (sub_mem (IntermediateField.mem_adjoin_simple_self ℚ α)
        (IntermediateField.intCast_mem _ b)) (IntermediateField.intCast_mem _ a)
  have hcyc : IsCyclotomicExtension {m} ℚ K :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin m ℚ L K hζ).mpr hK_eq
  have hgal : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  obtain ⟨⟨P, hP_prime, hP_over⟩⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  refine ⟨⟨P, hP_prime, hP_over⟩, ?_⟩
  have hin : P.inertiaDeg ℤ = (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 (CyclotomicField m ℚ)) := by
    rw [← Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) P Gal(K/ℚ),
      inertiaDegIn_cyclotomicField_eq_orderOf m p]
    by_cases hpm : p ∣ m
    · have hval : padicValNat p m = m.factorization p := by
        rw [Nat.padicValNat_def, Nat.factorization_def m hp.out]
      have hm_eq : m = p ^ (padicValNat p m - 1 + 1) * ordCompl[p] m := by
        rw [hval, Nat.sub_add_cancel ((hp.out.dvd_iff_one_le_factorization hm0.ne).mp hpm)]
        exact (Nat.ordProj_mul_ordCompl_eq_self m p).symm
      exact IsCyclotomicExtension.Rat.inertiaDegIn_eq m K hm_eq (Nat.not_dvd_ordCompl hp.out hm0.ne)
    · rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd m hp.out).mpr (Or.inr hpm)]
      exact IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hpm
  rw [hin]; exact pow_inertiaDegIn_cyclotomicField_modeq_one m p

private lemma not_two_modeq_one_ordCompl_of_odd_prime_dvd {m : ℕ}
    (hp : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ m) : ¬ (2 ≡ 1 [MOD ordCompl[2] m]) := by
  obtain ⟨q, hq_prime, hq_odd, hqm⟩ := hp; intro hmod
  have hdvd1 : ordCompl[2] m ∣ 1 := by
    simpa using (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp hmod.symm
  rw [← Nat.ordProj_mul_ordCompl_eq_self m 2] at hqm
  have hq2 : q ≠ 2 := fun h ↦ by subst h; exact absurd hq_odd (by decide)
  have hq_not_proj : ¬ q ∣ ordProj[2] m := fun hd ↦ hq2 ((Nat.dvd_prime Nat.prime_two).mp
    (hq_prime.dvd_of_dvd_pow hd) |>.resolve_left hq_prime.ne_one)
  exact hq_prime.not_dvd_one (((hq_prime.dvd_mul.mp hqm).resolve_left hq_not_proj).trans hdvd1)

private lemma not_three_modeq_one_ordCompl_of_prime_gt_three_or_four_dvd {m : ℕ}
    (hm_div : (∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ m) ∨ 4 ∣ m) :
    ¬ (3 ≡ 1 [MOD ordCompl[3] m]) := by
  intro hmod
  have hdvd2 : ordCompl[3] m ∣ 2 := by
    simpa using (Nat.modEq_iff_dvd' (by decide : 1 ≤ 3)).mp hmod.symm
  rcases hm_div with ⟨q, hq_prime, hq3, hqm⟩ | h4m
  · rw [← Nat.ordProj_mul_ordCompl_eq_self m 3] at hqm
    have hq_ne3 : q ≠ 3 := by lia
    have hq_not_proj : ¬ q ∣ ordProj[3] m := fun hd ↦ hq_ne3 ((Nat.dvd_prime Nat.prime_three).mp
      (hq_prime.dvd_of_dvd_pow hd) |>.resolve_left hq_prime.ne_one)
    have hq_le : q ≤ 2 := Nat.le_of_dvd (by decide)
      (((hq_prime.dvd_mul.mp hqm).resolve_left hq_not_proj).trans hdvd2)
    lia
  · rw [← Nat.ordProj_mul_ordCompl_eq_self m 3] at h4m
    have hcop : Nat.Coprime 4 (ordProj[3] m) :=
      (by decide : Nat.Coprime 4 3).pow_right (m.factorization 3)
    have h4_le : 4 ≤ 2 := Nat.le_of_dvd (by decide) ((hcop.dvd_of_dvd_mul_left h4m).trans hdvd2)
    lia

/-- If $g(1) = 1$, $m \ge 3$ is divisible by an odd prime, $\zeta \in L$ is a primitive $m$-th root
of unity, and $2 \nmid a$, then $P_n^g(a\zeta + b) \neq 0$ for all $b \in \mathbb{Z}$ and
$n \in \mathbb{N}$. -/
theorem dArcaisPoly_aeval_mul_zeta_add_ne_zero_of_odd_prime_dvd
    {L : Type*} [Field L] [CharZero L] {a b : ℤ} {n m : ℕ} {g : ℕ → ℤ} {ζ : L}
    (hg1 : g 1 = 1) (hm : 3 ≤ m) (hζ : IsPrimitiveRoot ζ m)
    (hp : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ m) (ha : ¬ (2 : ℤ) ∣ a) :
    aeval ((a : L) * ζ + (b : L)) (dArcaisPoly g n) ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ dvd_zero 2)
  have hα_int : Fact (IsIntegral ℤ ((a : L) * ζ + (b : L))) :=
    ⟨isIntegral_mul_zeta_add (Nat.zero_lt_of_lt hm) hζ a b⟩
  have hp_idx : ¬ 2 ∣ algIntIndex ((a : L) * ζ + (b : L)) Fact.out := by
    rw [algIntIndex_mul_zeta_add hm hζ ha0 b]
    exact fun hdvd ↦ ha (Int.natCast_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow hdvd))
  obtain ⟨P, hP_mod⟩ :=
    exists_primeOver_algIntSubfield_mul_zeta_add_pow_inertiaDeg_modeq_one (p := 2) hm hζ ha0 b
  refine dArcaisPoly_aeval_ne_zero_of_splits_of_exists_inertiaDeg_ne_one hg1
    (splits_map_scaledDArcaisPoly_two hg1 n) hp_idx ⟨P, fun h1 ↦ ?_⟩
  rw [h1, pow_one] at hP_mod; exact not_two_modeq_one_ordCompl_of_odd_prime_dvd hp hP_mod

/-- If $g(1) = 1$, $m \ge 3$ is divisible by a prime $p > 3$ or by $4$, $\zeta \in L$ is a
primitive $m$-th root of unity, $3 \nmid a$, and $g(3) \equiv 0, 1 \pmod 3$, then
$P_n^g(a\zeta + b) \neq 0$ for all $b \in \mathbb{Z}$ and $n \in \mathbb{N}$. -/
theorem dArcaisPoly_aeval_mul_zeta_add_ne_zero_of_prime_gt_three_or_four_dvd
    {L : Type*} [Field L] [CharZero L] {a b : ℤ} {n m : ℕ} {g : ℕ → ℤ} {ζ : L}
    (hg1 : g 1 = 1) (hm : 3 ≤ m) (hζ : IsPrimitiveRoot ζ m)
    (hm_div : (∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ m) ∨ 4 ∣ m)
    (ha : ¬ (3 : ℤ) ∣ a) (hg3 : g 3 ≡ 0 [ZMOD 3] ∨ g 3 ≡ 1 [ZMOD 3]) :
    aeval ((a : L) * ζ + (b : L)) (dArcaisPoly g n) ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ dvd_zero 3)
  have hα_int : Fact (IsIntegral ℤ ((a : L) * ζ + (b : L))) :=
    ⟨isIntegral_mul_zeta_add (Nat.zero_lt_of_lt hm) hζ a b⟩
  have hp_idx : ¬ 3 ∣ algIntIndex ((a : L) * ζ + (b : L)) Fact.out := by
    rw [algIntIndex_mul_zeta_add hm hζ ha0 b]
    exact fun hdvd ↦ ha (Int.natCast_dvd.mpr (Nat.prime_three.dvd_of_dvd_pow hdvd))
  obtain ⟨P, hP_mod⟩ :=
    exists_primeOver_algIntSubfield_mul_zeta_add_pow_inertiaDeg_modeq_one (p := 3) hm hζ ha0 b
  refine dArcaisPoly_aeval_ne_zero_of_splits_of_exists_inertiaDeg_ne_one hg1
    (splits_map_scaledDArcaisPoly_three hg1 hg3 n) hp_idx ⟨P, fun h1 ↦ ?_⟩
  rw [h1, pow_one] at hP_mod
  exact not_three_modeq_one_ordCompl_of_prime_gt_three_or_four_dvd hm_div hP_mod

private lemma degree_quadratic_translate {F : Type*} [Field F] (b u v : F) :
    ((X - C b) ^ 2 - C u * (X - C b) + C v : F[X]).degree = 2 := by
  have h_eq : ((X - C b) ^ 2 - C u * (X - C b) + C v : F[X]) =
      X ^ 2 + C (-(2 * b + u)) * X + C (b ^ 2 + u * b + v) := by
    simp only [map_add, map_neg, map_mul, map_pow, map_ofNat]; ring
  rw [h_eq]; compute_degree!

private lemma not_splits_map_minpoly_mul_quadraticOmega_add_of_not_isSquare
    {D a : ℤ} (hD0 : D ≠ 0) (hD1 : D ≠ 1) (hD_sf : Squarefree D) {p : ℕ} [Fact p.Prime]
    (ha : ¬ (p : ℤ) ∣ a) (hnsq : ¬ IsSquare (D : ZMod p)) (b : ℤ) :
    ¬ ((minpoly ℤ ((a : ℂ) * quadraticOmega D + (b : ℂ))).map
        (Int.castRingHom (ZMod p))).Splits := by
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ dvd_zero (p : ℤ))
  have ha_mod : (a : ZMod p) ≠ 0 := fun h ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  have hainv : (a : ZMod p) * (a : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ ha_mod
  by_cases hD4 : D % 4 = 1
  · rw [minpoly_int_mul_quadraticOmega_add_of_emod_four_eq_one ha0 hD0 hD1 hD_sf hD4 b]
    set c : ℤ := (1 - D) / 4
    have h4c_int : 4 * c = 1 - D := by omega
    have h4c : (4 : ZMod p) * (c : ZMod p) = 1 - (D : ZMod p) := by
      simpa using congrArg (Int.cast : ℤ → ZMod p) h4c_int
    have hmap : ((X - C b) ^ 2 - C a * (X - C b) + C (a ^ 2 * c) : ℤ[X]).map
        (Int.castRingHom (ZMod p)) =
        (X - C (b : ZMod p)) ^ 2 - C (a : ZMod p) * (X - C (b : ZMod p)) +
          C ((a : ZMod p) ^ 2 * (c : ZMod p)) := by
      simp [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
    rw [hmap]; intro hsp
    obtain ⟨x, hx⟩ := hsp.exists_eval_eq_zero (by rw [degree_quadratic_translate]; decide)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at hx
    have hsq_eq :
        (2 * (x - (b : ZMod p)) - (a : ZMod p)) ^ 2 = (a : ZMod p) ^ 2 * (D : ZMod p) := by
      linear_combination 4 * hx - (a : ZMod p) ^ 2 * h4c
    refine hnsq ⟨(2 * (x - (b : ZMod p)) - (a : ZMod p)) * (a : ZMod p)⁻¹, ?_⟩
    linear_combination -(D : ZMod p) * ((a : ZMod p) * (a : ZMod p)⁻¹ + 1) * hainv -
      ((a : ZMod p)⁻¹) ^ 2 * hsq_eq
  · rw [minpoly_int_mul_quadraticOmega_add_of_emod_four_ne_one ha0 hD0 hD1 hD_sf hD4 b]
    have hmap : ((X - C b) ^ 2 - C (a ^ 2 * D) : ℤ[X]).map (Int.castRingHom (ZMod p)) =
        (X - C (b : ZMod p)) ^ 2 - C (0 : ZMod p) * (X - C (b : ZMod p)) +
          C (-((a : ZMod p) ^ 2 * (D : ZMod p))) := by
      simp [Polynomial.map_mul, Polynomial.map_pow, sub_eq_add_neg]
    rw [hmap]; intro hsp
    obtain ⟨x, hx⟩ := hsp.exists_eval_eq_zero (by rw [degree_quadratic_translate]; decide)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, zero_mul, sub_zero] at hx
    have hsq_eq : (x - (b : ZMod p)) ^ 2 = (a : ZMod p) ^ 2 * (D : ZMod p) := by
      linear_combination hx
    refine hnsq ⟨(x - (b : ZMod p)) * (a : ZMod p)⁻¹, ?_⟩
    linear_combination -(D : ZMod p) * ((a : ZMod p) * (a : ZMod p)⁻¹ + 1) * hainv -
      ((a : ZMod p)⁻¹) ^ 2 * hsq_eq

/-- If $g(1) = 1$, $D \equiv 5 \pmod 8$ is squarefree, and $2 \nmid a$, then
$P_n^g(a\omega_D + b) \neq 0$ for all $b \in \mathbb{Z}$ and $n \in \mathbb{N}$. -/
theorem dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_mod_eight_eq_five
    {a b D : ℤ} {n : ℕ} {g : ℕ → ℤ}
    (hg1 : g 1 = 1) (hD_sf : Squarefree D) (hD_mod : D ≡ 5 [ZMOD 8]) (ha : ¬ (2 : ℤ) ∣ a) :
    aeval ((a : ℂ) * quadraticOmega D + (b : ℂ)) (dArcaisPoly g n) ≠ 0 := by
  have hy_no : ∀ y : ZMod 2, y ^ 2 - y + 1 ≠ 0 := by decide
  have hu_one : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hD8 : D % 8 = 5 := hD_mod
  have hD0 : D ≠ 0 := by omega
  have hD1 : D ≠ 1 := by omega
  have hD4 : D % 4 = 1 := by omega
  have ha0 : a ≠ 0 := fun h ↦ ha (h ▸ dvd_zero 2)
  refine dArcaisPoly_aeval_ne_zero_of_splits_of_not_splits_minpoly hg1
    (splits_map_scaledDArcaisPoly_two hg1 n) ?_
  rw [minpoly_int_mul_quadraticOmega_add_of_emod_four_eq_one ha0 hD0 hD1 hD_sf hD4 b]
  have ha_one : (a : ZMod 2) = 1 :=
    hu_one (a : ZMod 2) fun h ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp h)
  have hc_mod : ((1 - D) / 4) % (2 : ℕ) = 1 := by omega
  have hc_one : (((1 - D) / 4 : ℤ) : ZMod 2) = 1 := by
    rw [← ZMod.intCast_mod _ 2, hc_mod, Int.cast_one]
  have hmap : ((X - C b) ^ 2 - C a * (X - C b) + C (a ^ 2 * ((1 - D) / 4)) : ℤ[X]).map
      (Int.castRingHom (ZMod 2)) =
      (X - C (b : ZMod 2)) ^ 2 - C (1 : ZMod 2) * (X - C (b : ZMod 2)) + C (1 : ZMod 2) := by
    rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, Polynomial.map_C,
      eq_intCast, eq_intCast, eq_intCast, Int.cast_mul, Int.cast_pow, ha_one, hc_one, one_pow,
      one_mul]
  rw [hmap]; intro hsp
  obtain ⟨x, hx⟩ := hsp.exists_eval_eq_zero (by rw [degree_quadratic_translate]; decide)
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C, one_mul] at hx
  exact hy_no (x - (b : ZMod 2)) hx

/-- If $g(1) = 1$, $D \equiv 2 \pmod 3$ is squarefree, $3 \nmid a$, and
$g(3) \equiv 0, 1 \pmod 3$, then $P_n^g(a\omega_D + b) \neq 0$ for all $b \in \mathbb{Z}$ and
$n \in \mathbb{N}$. -/
theorem dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_mod_three_eq_two
    {a b D : ℤ} {n : ℕ} {g : ℕ → ℤ}
    (hg1 : g 1 = 1) (hD_sf : Squarefree D) (hD_mod : D ≡ 2 [ZMOD 3])
    (ha : ¬ (3 : ℤ) ∣ a) (hg3 : g 3 ≡ 0 [ZMOD 3] ∨ g 3 ≡ 1 [ZMOD 3]) :
    aeval ((a : ℂ) * quadraticOmega D + (b : ℂ)) (dArcaisPoly g n) ≠ 0 := by
  have h2_nsq : ¬ IsSquare (2 : ZMod 3) := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hD3 : D % 3 = 2 := hD_mod
  have hD0 : D ≠ 0 := by omega
  have hD1 : D ≠ 1 := by omega
  have hnsq : ¬ IsSquare (D : ZMod 3) := by
    have hDz : (D : ZMod 3) = 2 := by simpa using (ZMod.intCast_eq_intCast_iff D 2 3).mpr hD_mod
    rwa [hDz]
  exact dArcaisPoly_aeval_ne_zero_of_splits_of_not_splits_minpoly hg1
    (splits_map_scaledDArcaisPoly_three hg1 hg3 n)
    (not_splits_map_minpoly_mul_quadraticOmega_add_of_not_isSquare hD0 hD1 hD_sf ha hnsq b)

/-! ### 3. Unramified and Inert Primes in Quadratic Fields and Counterexample -/

/-- For squarefree $D \in \mathbb{Z} \setminus \{0, 1\}$, $g(1) = 1$, and prime $p$, if
$g(p) \equiv 0 \pmod p$ and $p \nmid 2 a D$, then $P_n^g(a\omega_D + b) \neq 0$ whenever
$n \equiv 0, 1 \pmod p$. -/
theorem dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_modEq_zero
    {a b D : ℤ} {g : ℕ → ℤ} {p n : ℕ}
    (hg1 : g 1 = 1) (hD0 : D ≠ 0) (hD1 : D ≠ 1) (hD_sf : Squarefree D)
    (hp : p.Prime) (hgp : g p ≡ 0 [ZMOD p]) (hp_ndvd : ¬ (p : ℤ) ∣ 2 * a * D)
    (hn : n ≡ 0 [MOD p] ∨ n ≡ 1 [MOD p]) :
    aeval ((a : ℂ) * quadraticOmega D + (b : ℂ)) (dArcaisPoly g n) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : a ≠ 0 := fun h ↦ hp_ndvd (by simp [h])
  have hprod_ne : (2 : ZMod p) * (a : ZMod p) * (D : ZMod p) ≠ 0 := fun h ↦
    hp_ndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd (2 * a * D) p).mp (by push_cast; exact h))
  have h2_ne : (2 : ZMod p) ≠ 0 := fun h ↦ hprod_ne (by simp [h])
  have ha_ne : (a : ZMod p) ≠ 0 := fun h ↦ hprod_ne (by simp [h])
  have hD_ne : (D : ZMod p) ≠ 0 := fun h ↦ hprod_ne (by simp [h])
  have hgp0 : (g p : ZMod p) = 0 := by simpa using (ZMod.intCast_eq_intCast_iff (g p) 0 p).mpr hgp
  have hAp : (scaledDArcaisPoly g p).map (Int.castRingHom (ZMod p)) = X ^ p := by
    rw [map_scaledDArcaisPoly_prime hg1 hp, hgp0, C_0, sub_zero, ← pow_succ',
      Nat.sub_add_cancel hp.one_lt.le]
  have hAn : (scaledDArcaisPoly g n).map (Int.castRingHom (ZMod p)) = X ^ n := by
    have hdiv : n = (n / p) * p + n % p := by rw [mul_comm, Nat.div_add_mod]
    conv_lhs => rw [hdiv]
    rw [map_scaledDArcaisPoly_mul_add hg1 hp, hAp, ← pow_mul, mul_comm p (n / p)]
    rcases hn with hn0 | hn1
    · have hmod0 : n % p = 0 := by rw [Nat.ModEq, Nat.zero_mod] at hn0; exact hn0
      rw [hmod0, scaledDArcaisPoly_zero, Polynomial.map_one, one_mul]
      conv_rhs => rw [hdiv, hmod0, add_zero]
    · have hmod1 : n % p = 1 := by rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hn1; exact hn1
      rw [hmod1, scaledDArcaisPoly_one_of_eq_one hg1, Polynomial.map_X, mul_comm X, ← pow_succ]
      conv_rhs => rw [hdiv, hmod1]
  intro h0
  have hdvd : (minpoly ℤ ((a : ℂ) * quadraticOmega D + (b : ℂ))).map
      (Int.castRingHom (ZMod p)) ∣ X ^ n := by
    rw [← hAn]
    exact Polynomial.map_dvd (Int.castRingHom (ZMod p))
      (minpoly_int_dvd_scaledDArcaisPoly_of_aeval_eq_zero
        (isIntegral_mul_quadraticOmega_add D a b) h0)
  set f : (ZMod p)[X] :=
    (minpoly ℤ ((a : ℂ) * quadraticOmega D + (b : ℂ))).map (Int.castRingHom (ZMod p))
  have hf_monic : f.Monic :=
    (minpoly.monic (isIntegral_mul_quadraticOmega_add D a b)).map _
  obtain ⟨k, _, hassoc⟩ := (dvd_prime_pow Polynomial.prime_X n).mp hdvd
  have hfk : f = X ^ k := eq_of_monic_of_associated hf_monic (monic_X_pow k) hassoc
  by_cases hD4 : D % 4 = 1
  · set c : ℤ := (1 - D) / 4
    have h4c_int : 4 * c = 1 - D := by omega
    have h4c : (4 : ZMod p) * (c : ZMod p) = 1 - (D : ZMod p) := by
      simpa using congrArg (Int.cast : ℤ → ZMod p) h4c_int
    have hmin' : minpoly ℤ ((a : ℂ) * quadraticOmega D + (b : ℂ)) =
        X ^ 2 + C (-(2 * b + a)) * X + C (b ^ 2 + a * b + a ^ 2 * c) := by
      rw [minpoly_int_mul_quadraticOmega_add_of_emod_four_eq_one ha0 hD0 hD1 hD_sf hD4 b]
      simp only [map_add, map_neg, map_mul, map_pow, map_ofNat]; ring
    have hf_eq : f = X ^ 2 + C ((-(2 * b + a) : ℤ) : ZMod p) * X +
        C ((b ^ 2 + a * b + a ^ 2 * c : ℤ) : ZMod p) := by
      dsimp only [f]; rw [hmin', Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, eq_intCast,
        eq_intCast]
    have hk2 : k = 2 := WithBot.coe_injective
      ((by rw [hfk, degree_X_pow] : f.degree = (k : WithBot ℕ)).symm.trans
        (by rw [hf_eq]; compute_degree!))
    rw [hk2] at hfk
    have hc1 : -(2 * (b : ZMod p) + (a : ZMod p)) = 0 := by
      have h := congrArg (fun P : (ZMod p)[X] ↦ P.coeff 1) (hf_eq.symm.trans hfk)
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h
      push_cast at h; simpa using h
    have hc0 : (b : ZMod p) ^ 2 + (a : ZMod p) * (b : ZMod p) +
        (a : ZMod p) ^ 2 * (c : ZMod p) = 0 := by
      have h := congrArg (fun P : (ZMod p)[X] ↦ P.coeff 0) (hf_eq.symm.trans hfk)
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h
      push_cast at h; simpa using h
    have haD0 : (a : ZMod p) ^ 2 * (D : ZMod p) = 0 := by
      linear_combination (2 * (b : ZMod p) + (a : ZMod p)) * (-hc1) - 4 * hc0 +
        (a : ZMod p) ^ 2 * h4c
    exact mul_ne_zero (pow_ne_zero 2 ha_ne) hD_ne haD0
  · have hmin' : minpoly ℤ ((a : ℂ) * quadraticOmega D + (b : ℂ)) =
        X ^ 2 + C (-(2 * b)) * X + C (b ^ 2 - a ^ 2 * D) := by
      rw [minpoly_int_mul_quadraticOmega_add_of_emod_four_ne_one ha0 hD0 hD1 hD_sf hD4 b]
      simp only [map_sub, map_neg, map_mul, map_pow, map_ofNat]; ring
    have hf_eq : f = X ^ 2 + C ((-(2 * b) : ℤ) : ZMod p) * X +
        C ((b ^ 2 - a ^ 2 * D : ℤ) : ZMod p) := by
      dsimp only [f]; rw [hmin', Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, eq_intCast,
        eq_intCast]
    have hk2 : k = 2 := WithBot.coe_injective
      ((by rw [hfk, degree_X_pow] : f.degree = (k : WithBot ℕ)).symm.trans
        (by rw [hf_eq]; compute_degree!))
    rw [hk2] at hfk
    have hc1 : -(2 * (b : ZMod p)) = 0 := by
      have h := congrArg (fun P : (ZMod p)[X] ↦ P.coeff 1) (hf_eq.symm.trans hfk)
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h
      push_cast at h; simpa using h
    have hb0 : (b : ZMod p) = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hc1)).resolve_left h2_ne
    have hc0 : (b : ZMod p) ^ 2 - (a : ZMod p) ^ 2 * (D : ZMod p) = 0 := by
      have h := congrArg (fun P : (ZMod p)[X] ↦ P.coeff 0) (hf_eq.symm.trans hfk)
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h
      push_cast at h; simpa using h
    rw [hb0, sq, zero_mul, zero_sub, neg_eq_zero] at hc0
    exact mul_ne_zero (pow_ne_zero 2 ha_ne) hD_ne hc0

/-- For squarefree $D \in \mathbb{Z} \setminus \{0, 1\}$, $g(1) = 1$, and prime $p$, if
$g(p) \equiv 1 \pmod p$, $\left(\frac{D}{p}\right) = -1$, and $p \nmid a$, then
$P_n^g(a\omega_D + b) \neq 0$ whenever $n \equiv 0, 1 \pmod p$. -/
theorem dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_legendreSym_eq_neg_one
    {a b D : ℤ} {g : ℕ → ℤ} {p n : ℕ} [Fact p.Prime]
    (hg1 : g 1 = 1) (hD0 : D ≠ 0) (hD1 : D ≠ 1) (hD_sf : Squarefree D)
    (hgp : g p ≡ 1 [ZMOD p]) (hleg : legendreSym p D = -1) (ha : ¬ (p : ℤ) ∣ a)
    (hn : n ≡ 0 [MOD p] ∨ n ≡ 1 [MOD p]) :
    aeval ((a : ℂ) * quadraticOmega D + (b : ℂ)) (dArcaisPoly g n) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hnsq : ¬ IsSquare (D : ZMod p) := (legendreSym.eq_neg_one_iff p).mp hleg
  have hsplit_p : ((scaledDArcaisPoly g p).map (Int.castRingHom (ZMod p))).Splits :=
    (splits_map_scaledDArcaisPoly_prime_iff hg1).mpr (Or.inr hgp)
  have hsplit_n : ((scaledDArcaisPoly g n).map (Int.castRingHom (ZMod p))).Splits := by
    rw [show n = (n / p) * p + n % p by rw [mul_comm, Nat.div_add_mod],
      map_scaledDArcaisPoly_mul_add hg1 hp]
    refine Splits.mul ?_ (hsplit_p.pow _)
    rcases hn with hn0 | hn1
    · have hmod0 : n % p = 0 := by rw [Nat.ModEq, Nat.zero_mod] at hn0; exact hn0
      rw [hmod0, scaledDArcaisPoly_zero, Polynomial.map_one]; exact Splits.one
    · have hmod1 : n % p = 1 := by rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hn1; exact hn1
      rw [hmod1, scaledDArcaisPoly_one_of_eq_one hg1, Polynomial.map_X]; exact Splits.X
  exact dArcaisPoly_aeval_ne_zero_of_splits_of_not_splits_minpoly hg1 hsplit_n
    (not_splits_map_minpoly_mul_quadraticOmega_add_of_not_isSquare hD0 hD1 hD_sf ha hnsq b)

/-- If $g(1) = 1$, $D \in \mathbb{Z} \setminus \{0, 1\}$ is squarefree, and there exists a prime
$p$ with $n \equiv 0, 1 \pmod p$ such that either $g(p) \equiv 0 \pmod p$ and $p \nmid 2 a D$, or
$g(p) \equiv 1 \pmod p$, $\left(\frac{D}{p}\right) = -1$, and $p \nmid a$, then
$P_n^g(a\omega_D + b) \neq 0$. -/
theorem dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_exists_prime
    {a b D : ℤ} {g : ℕ → ℤ} {n : ℕ}
    (hg1 : g 1 = 1) (hD0 : D ≠ 0) (hD1 : D ≠ 1) (hD_sf : Squarefree D)
    (hp : ∃ p : ℕ, ∃ hp_prime : p.Prime,
      ((g p ≡ 0 [ZMOD p] ∧ ¬ (p : ℤ) ∣ 2 * a * D) ∨
        (g p ≡ 1 [ZMOD p] ∧ @legendreSym p ⟨hp_prime⟩ D = -1 ∧ ¬ (p : ℤ) ∣ a)) ∧
      (n ≡ 0 [MOD p] ∨ n ≡ 1 [MOD p])) :
    aeval ((a : ℂ) * quadraticOmega D + (b : ℂ)) (dArcaisPoly g n) ≠ 0 := by
  obtain ⟨p, hp_prime, hbranch, hn⟩ := hp
  rcases hbranch with ⟨hgp, hp_ndvd⟩ | ⟨hgp, hleg, ha⟩
  · exact dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_modEq_zero
      hg1 hD0 hD1 hD_sf hp_prime hgp hp_ndvd hn
  · have : Fact p.Prime := ⟨hp_prime⟩
    exact dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_legendreSym_eq_neg_one
      hg1 hD0 hD1 hD_sf hgp hleg ha hn

/-- Normalized arithmetic function sending $1 \mapsto 1$, $2 \mapsto -5$, $3 \mapsto -2$,
$4 \mapsto -1$, $5 \mapsto -194$, $6 \mapsto -7076$, and $k \mapsto 0$ otherwise. -/
def notRamifiedCounterexampleG (k : ℕ) : ℤ :=
  match k with
  | 1 => 1 | 2 => -5 | 3 => -2 | 4 => -1 | 5 => -194 | 6 => -7076 | _ => 0

/-- Definitional unfolding of `notRamifiedCounterexampleG`. -/
theorem notRamifiedCounterexampleG_def (k : ℕ) :
    notRamifiedCounterexampleG k =
      match k with
      | 1 => 1 | 2 => -5 | 3 => -2 | 4 => -1 | 5 => -194 | 6 => -7076 | _ => 0 := by
  rfl
@[simp, grind =] theorem notRamifiedCounterexampleG_zero : notRamifiedCounterexampleG 0 = 0 := by
  rw [notRamifiedCounterexampleG_def]; rfl
@[simp, grind =] theorem notRamifiedCounterexampleG_one : notRamifiedCounterexampleG 1 = 1 := by
  rw [notRamifiedCounterexampleG_def]; rfl
@[simp, grind =] theorem notRamifiedCounterexampleG_two : notRamifiedCounterexampleG 2 = -5 := by
  rw [notRamifiedCounterexampleG_def]; rfl
@[simp, grind =]
theorem notRamifiedCounterexampleG_three : notRamifiedCounterexampleG 3 = -2 := by
  rw [notRamifiedCounterexampleG_def]; rfl
@[simp, grind =] theorem notRamifiedCounterexampleG_four : notRamifiedCounterexampleG 4 = -1 := by
  rw [notRamifiedCounterexampleG_def]; rfl
@[simp, grind =]
theorem notRamifiedCounterexampleG_five : notRamifiedCounterexampleG 5 = -194 := by
  rw [notRamifiedCounterexampleG_def]; rfl
@[simp, grind =]
theorem notRamifiedCounterexampleG_six : notRamifiedCounterexampleG 6 = -7076 := by
  rw [notRamifiedCounterexampleG_def]; rfl
@[simp] theorem notRamifiedCounterexampleG_of_gt_six {k : ℕ} (hk : 6 < k) :
    notRamifiedCounterexampleG k = 0 := by
  rw [notRamifiedCounterexampleG_def]; rcases k with _ | _ | _ | _ | _ | _ | _ | k <;> lia

/-- Sharpness of the condition $p \nmid a$ when $g(p) \equiv 1 \pmod p$ and
$\left(\frac{D}{p}\right) = -1$: at $p = 3$, $D = -1$, $a = 6$, $b = -5$, $n = 6$, and
$g =$ `notRamifiedCounterexampleG`, $a\omega_D + b = 6i - 5 \notin \mathbb{R}$ and
$P_6^g(6i - 5) = 0$. -/
theorem notRamifiedThm_item2_counterexample :
    notRamifiedCounterexampleG 1 = 1 ∧ (-1 : ℤ) ≠ 0 ∧ (-1 : ℤ) ≠ 1 ∧ Squarefree (-1 : ℤ) ∧
      notRamifiedCounterexampleG 3 ≡ 1 [ZMOD 3] ∧ legendreSym 3 (-1) = -1 ∧
      (6 ≡ 0 [MOD 3] ∨ 6 ≡ 1 [MOD 3]) ∧ (6 : ℤ) ≠ 0 ∧
      (((6 : ℤ) : ℂ) * quadraticOmega (-1) + ((-5 : ℤ) : ℂ)).im ≠ 0 ∧
      aeval (((6 : ℤ) : ℂ) * quadraticOmega (-1) + ((-5 : ℤ) : ℂ))
        (dArcaisPoly notRamifiedCounterexampleG 6) = 0 := by
  refine ⟨notRamifiedCounterexampleG_one, by decide, by decide, isUnit_neg_one.squarefree,
    by decide, by decide, Or.inl (by decide), by decide, ?_, ?_⟩
  · rw [quadraticOmega_neg_one]; norm_num
  · rw [quadraticOmega_neg_one,
      aeval_dArcaisPoly_eq_zero_iff_aeval_scaledDArcaisPoly_eq_zero]
    set z : ℂ := ((6 : ℤ) : ℂ) * Complex.I + ((-5 : ℤ) : ℂ)
    have hA2 : aeval z (scaledDArcaisPoly notRamifiedCounterexampleG 2) =
        14 - 90 * Complex.I := by
      rw [scaledDArcaisPoly_two]; simp [map_ofNat]; dsimp only [z]; ring_nf; simp; ring
    have hA3 : aeval z (scaledDArcaisPoly notRamifiedCounterexampleG 3) =
        600 + 1110 * Complex.I := by
      rw [scaledDArcaisPoly_succ notRamifiedCounterexampleG 2]
      simp [Finset.sum_Icc_succ_top, Nat.descFactorial, map_ofNat, hA2]; dsimp only [z]
      ring_nf; simp; ring
    have hA4 : aeval z (scaledDArcaisPoly notRamifiedCounterexampleG 4) =
        -16548 - 9276 * Complex.I := by
      rw [scaledDArcaisPoly_succ notRamifiedCounterexampleG 3]
      simp [Finset.sum_Icc_succ_top, Nat.descFactorial, map_ofNat, hA3, hA2]; dsimp only [z]
      ring_nf; simp; ring
    have hA5 : aeval z (scaledDArcaisPoly notRamifiedCounterexampleG 5) =
        343860 - 53220 * Complex.I := by
      rw [scaledDArcaisPoly_succ notRamifiedCounterexampleG 4]
      simp [Finset.sum_Icc_succ_top, Nat.descFactorial, map_ofNat, hA4, hA3, hA2]; dsimp only [z]
      ring_nf; simp; ring
    rw [scaledDArcaisPoly_succ notRamifiedCounterexampleG 5, map_mul, mul_eq_zero]
    right
    simp [Finset.sum_Icc_succ_top, Nat.descFactorial, map_ofNat, hA5, hA4, hA3, hA2]
    dsimp only [z]; ring_nf

/-- Explicit refutation of the unguarded inert-prime quadratic non-vanishing claim without
$p \nmid a$: at $p = 3$, $D = -1$, $a = 6$, $b = -5$, $n = 6$, and
$g =$ `notRamifiedCounterexampleG`, $P_6^g(6\omega_{-1} - 5) = 0$. -/
theorem not_notRamifiedThm_item2_without_not_dvd :
    ¬ (∀ (a b D : ℤ) (g : ℕ → ℤ) (p n : ℕ) [Fact p.Prime],
      g 1 = 1 → D ≠ 0 → D ≠ 1 → Squarefree D →
      g p ≡ 1 [ZMOD p] → legendreSym p D = -1 →
      (n ≡ 0 [MOD p] ∨ n ≡ 1 [MOD p]) →
      aeval ((a : ℂ) * quadraticOmega D + (b : ℂ)) (dArcaisPoly g n) ≠ 0) := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨hg1, hD0, hD1, hDsf, hgp, hleg, hn, _, _, h0⟩ := notRamifiedThm_item2_counterexample
  exact h 6 (-5) (-1) notRamifiedCounterexampleG 3 6 hg1 hD0 hD1 hDsf hgp hleg hn h0

/-! ### 4. Cyclotomic Divisibility, Integer-Valuedness, and Congruent Perturbations -/

private lemma exists_odd_prime_dvd_or_four_dvd_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    (∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ m) ∨ 4 ∣ m := by
  by_cases hodd : ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ m
  · exact Or.inl hodd
  · right
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by lia : m ≠ 1)
    rcases hp.eq_two_or_odd' with rfl | hp_odd
    · obtain ⟨k, rfl⟩ := hpm
      obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (by lia : k ≠ 1)
      rcases hq.eq_two_or_odd' with rfl | hq_odd
      · exact mul_dvd_mul_left 2 hqk
      · exact absurd ⟨q, hq, hq_odd, dvd_mul_of_dvd_right hqk 2⟩ hodd
    · exact absurd ⟨p, hp, hp_odd, hpm⟩ hodd

private lemma dArcaisPoly_aeval_zeta_ne_zero {L : Type*} [Field L] [CharZero L] {g : ℕ → ℤ}
    (hg1 : g 1 = 1) (hg3 : g 3 ≡ 0 [ZMOD 3] ∨ g 3 ≡ 1 [ZMOD 3]) {m : ℕ} (hm : 3 ≤ m)
    {ζ : L} (hζ : IsPrimitiveRoot ζ m) (n : ℕ) :
    aeval ζ (dArcaisPoly g n) ≠ 0 := by
  have hζ_eq : ((1 : ℤ) : L) * ζ + ((0 : ℤ) : L) = ζ := by simp
  rw [← hζ_eq]
  rcases exists_odd_prime_dvd_or_four_dvd_of_three_le hm with hodd | h4
  · exact dArcaisPoly_aeval_mul_zeta_add_ne_zero_of_odd_prime_dvd hg1 hm hζ hodd (by decide)
  · exact dArcaisPoly_aeval_mul_zeta_add_ne_zero_of_prime_gt_three_or_four_dvd hg1 hm hζ
      (Or.inr h4) (by decide) hg3

/-- For every $m \ge 3$ and $n \in \mathbb{N}$, the $m$-th cyclotomic polynomial
$\Phi_m(X) \in \mathbb{Q}[X]$ does not divide the $n$-th D'Arcais polynomial $P_n(X)$. -/
theorem not_cyclotomic_dvd_dArcais {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    ¬ Polynomial.cyclotomic m ℚ ∣ Polynomial.dArcais ℚ n := by
  rw [← dArcaisPoly_sigmaOneZ_eq_dArcais]
  have hm0 : NeZero m := ⟨(Nat.zero_lt_of_lt hm).ne'⟩
  have hcyc : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  let ζ := IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)
  have hζ : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  intro ⟨Q, hQ⟩
  have hroot : aeval ζ (Polynomial.cyclotomic m ℚ) = 0 := by
    rw [aeval_def, ← eval_map, Polynomial.map_cyclotomic]
    exact hζ.isRoot_cyclotomic (Nat.zero_lt_of_lt hm)
  have h0 : aeval ζ (dArcaisPoly sigmaOneZ n) = 0 := by
    rw [hQ, map_mul, hroot, zero_mul]
  exact dArcaisPoly_aeval_zeta_ne_zero sigmaOneZ_one
    (Or.inr (sigmaOneZ_prime_modEq_one Nat.prime_three)) hm hζ n h0

/-- For every $m \ge 3$ and $n \in \mathbb{N}$, the $m$-th cyclotomic polynomial
$\Phi_m(X) \in \mathbb{Q}[X]$ does not divide $P_n^\sigma(X)$. -/
theorem not_cyclotomic_dvd_dArcaisPoly_sigmaOneZ {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    ¬ Polynomial.cyclotomic m ℚ ∣ dArcaisPoly sigmaOneZ n := by
  rw [dArcaisPoly_sigmaOneZ_eq_dArcais]
  exact not_cyclotomic_dvd_dArcais hm n

/-- If $g(1) = 1$ and every $P_k^g(X)$ takes rational integer values at rational integer
arguments, then $P_n^g(\zeta) \neq 0$ for every $m \ge 3$, every primitive $m$-th root of unity
$\zeta \in L$, and every $n \in \mathbb{N}$. -/
theorem dArcaisPoly_aeval_zeta_ne_zero_of_intValued
    {L : Type*} [Field L] [CharZero L] {g : ℕ → ℤ} {m n : ℕ} {ζ : L}
    (hg1 : g 1 = 1)
    (hint : ∀ k : ℕ, ∀ x : ℤ, ∃ y : ℤ, (dArcaisPoly g k).eval (x : ℚ) = (y : ℚ))
    (hm : 3 ≤ m) (hζ : IsPrimitiveRoot ζ m) :
    aeval ζ (dArcaisPoly g n) ≠ 0 := by
  have hmap := (map_scaledDArcaisPoly_prime hg1 Nat.prime_three).symm.trans
    (map_scaledDArcaisPoly_prime_of_intValued hg1 Nat.prime_three (hint 3))
  have heval := congrArg (eval (1 : ZMod 3)) hmap
  simp only [eval_mul, eval_X, eval_sub, eval_pow, eval_C, eval_one, one_pow, one_mul,
    sub_self] at heval
  have hg3_eq : (g 3 : ZMod 3) = ((1 : ℤ) : ZMod 3) := by
    rw [Int.cast_one]; exact (sub_eq_zero.mp heval).symm
  have hg3 : g 3 ≡ 1 [ZMOD 3] := (ZMod.intCast_eq_intCast_iff (g 3) 1 3).mp hg3_eq
  exact dArcaisPoly_aeval_zeta_ne_zero hg1 (Or.inr hg3) hm hζ n

/-- Local non-divisibility condition modulo $5$: neither $A_3^g(X)$ nor $A_4^g(X)$ modulo $5$ is
divisible by a monic irreducible polynomial of degree $2$ over $\mathbb{F}_5$. -/
def ZmijaLocalModFive (g : ℕ → ℤ) : Prop :=
  ∀ r ∈ ({3, 4} : Set ℕ), ∀ q : (ZMod 5)[X], q.Monic → Irreducible q → q.degree = 2 →
    ¬ q ∣ (scaledDArcaisPoly g r).map (Int.castRingHom (ZMod 5))
/-- Definitional unfolding of `ZmijaLocalModFive`. -/
theorem zmijaLocalModFive_def (g : ℕ → ℤ) : ZmijaLocalModFive g =
    (∀ r ∈ ({3, 4} : Set ℕ), ∀ q : (ZMod 5)[X], q.Monic → Irreducible q → q.degree = 2 →
      ¬ q ∣ (scaledDArcaisPoly g r).map (Int.castRingHom (ZMod 5))) := by
  rfl
@[simp, grind =] theorem zmijaLocalModFive_iff (g : ℕ → ℤ) : ZmijaLocalModFive g ↔
    ∀ r ∈ ({3, 4} : Set ℕ), ∀ q : (ZMod 5)[X], q.Monic → Irreducible q → q.degree = 2 →
      ¬ q ∣ (scaledDArcaisPoly g r).map (Int.castRingHom (ZMod 5)) := by
  exact Iff.rfl

/-- Local non-divisibility condition modulo $7$: none of $A_r^g(X)$ for $2 \le r \le 6$ modulo $7$
is divisible by a monic irreducible polynomial of degree $4$ over $\mathbb{F}_7$. -/
def ZmijaLocalModSeven (g : ℕ → ℤ) : Prop :=
  ∀ r ∈ Set.Icc 2 6, ∀ q : (ZMod 7)[X], q.Monic → Irreducible q → q.degree = 4 →
    ¬ q ∣ (scaledDArcaisPoly g r).map (Int.castRingHom (ZMod 7))
/-- Definitional unfolding of `ZmijaLocalModSeven`. -/
theorem zmijaLocalModSeven_def (g : ℕ → ℤ) : ZmijaLocalModSeven g =
    (∀ r ∈ Set.Icc 2 6, ∀ q : (ZMod 7)[X], q.Monic → Irreducible q → q.degree = 4 →
      ¬ q ∣ (scaledDArcaisPoly g r).map (Int.castRingHom (ZMod 7))) := by
  rfl
@[simp, grind =] theorem zmijaLocalModSeven_iff (g : ℕ → ℤ) : ZmijaLocalModSeven g ↔
    ∀ r ∈ Set.Icc 2 6, ∀ q : (ZMod 7)[X], q.Monic → Irreducible q → q.degree = 4 →
      ¬ q ∣ (scaledDArcaisPoly g r).map (Int.castRingHom (ZMod 7)) := by
  exact Iff.rfl

/-- Local non-divisibility condition modulo $11$: none of $A_r^g(X)$ for $2 \le r \le 10$ modulo
$11$ is divisible by a monic irreducible polynomial over $\mathbb{F}_{11}$ dividing
$X^{11^6 - 1} - 1$ and not dividing $X^{11^d - 1} - 1$ for $1 \le d \le 10$, $d \neq 6$. -/
def ZmijaLocalModEleven (g : ℕ → ℤ) : Prop :=
  ∀ r ∈ Set.Icc 2 10, ∀ q : (ZMod 11)[X], q.Monic → Irreducible q → q ∣ X ^ (11 ^ 6 - 1) - 1 →
    (∀ d ∈ Set.Icc 1 10, d ≠ 6 → ¬ q ∣ X ^ (11 ^ d - 1) - 1) →
      ¬ q ∣ (scaledDArcaisPoly g r).map (Int.castRingHom (ZMod 11))
/-- Definitional unfolding of `ZmijaLocalModEleven`. -/
theorem zmijaLocalModEleven_def (g : ℕ → ℤ) : ZmijaLocalModEleven g =
    (∀ r ∈ Set.Icc 2 10, ∀ q : (ZMod 11)[X], q.Monic → Irreducible q → q ∣ X ^ (11 ^ 6 - 1) - 1 →
      (∀ d ∈ Set.Icc 1 10, d ≠ 6 → ¬ q ∣ X ^ (11 ^ d - 1) - 1) →
        ¬ q ∣ (scaledDArcaisPoly g r).map (Int.castRingHom (ZMod 11))) := by
  rfl
@[simp, grind =] theorem zmijaLocalModEleven_iff (g : ℕ → ℤ) : ZmijaLocalModEleven g ↔
    ∀ r ∈ Set.Icc 2 10, ∀ q : (ZMod 11)[X], q.Monic → Irreducible q → q ∣ X ^ (11 ^ 6 - 1) - 1 →
      (∀ d ∈ Set.Icc 1 10, d ≠ 6 → ¬ q ∣ X ^ (11 ^ d - 1) - 1) →
        ¬ q ∣ (scaledDArcaisPoly g r).map (Int.castRingHom (ZMod 11)) := by
  exact Iff.rfl

private lemma splits_map_scaledDArcaisPoly_le_two (p : ℕ) {g : ℕ → ℤ} (hg1 : g 1 = 1)
    {r : ℕ} (hr : r ≤ 2) : ((scaledDArcaisPoly g r).map (Int.castRingHom (ZMod p))).Splits := by
  interval_cases r
  · simp
  · rw [scaledDArcaisPoly_one_of_eq_one hg1, Polynomial.map_X]; exact Splits.X
  · rw [scaledDArcaisPoly_two, hg1, one_pow, C_1, one_mul, Polynomial.map_mul, Polynomial.map_add,
      Polynomial.map_X, Polynomial.map_C]
    exact Splits.X.mul (Splits.X_add_C _)

private lemma not_dvd_map_scaledDArcaisPoly_of_intValued_prime {g : ℕ → ℤ} (hg1 : g 1 = 1)
    {p : ℕ} [hp : Fact p.Prime]
    (hint : ∀ x : ℤ, ∃ y : ℤ, (dArcaisPoly g p).eval (x : ℚ) = (y : ℚ))
    {q : (ZMod p)[X]} (hq_irr : Irreducible q) (hq_deg : (2 : WithBot ℕ) ≤ q.degree) (n : ℕ)
    (hrem : 3 ≤ n % p → n % p < p →
      ¬ q ∣ (scaledDArcaisPoly g (n % p)).map (Int.castRingHom (ZMod p))) :
    ¬ q ∣ (scaledDArcaisPoly g n).map (Int.castRingHom (ZMod p)) := by
  have hdeg_nat : 2 ≤ q.natDegree := by
    rw [degree_eq_natDegree hq_irr.ne_zero] at hq_deg; exact WithBot.coe_le_coe.mp hq_deg
  have hmap_p := (map_scaledDArcaisPoly_prime hg1 hp.out).symm.trans
    (map_scaledDArcaisPoly_prime_of_intValued hg1 hp.out hint)
  have heval := congrArg (eval (1 : ZMod p)) hmap_p
  simp only [eval_mul, eval_X, eval_sub, eval_pow, eval_C, eval_one, one_pow, one_mul,
    sub_self] at heval
  have hgp_eq : (g p : ZMod p) = ((1 : ℤ) : ZMod p) := by
    rw [Int.cast_one]; exact (sub_eq_zero.mp heval).symm
  have hgp : g p ≡ 1 [ZMOD p] := (ZMod.intCast_eq_intCast_iff (g p) 1 p).mp hgp_eq
  have hsplit_p : ((scaledDArcaisPoly g p).map (Int.castRingHom (ZMod p))).Splits :=
    (splits_map_scaledDArcaisPoly_prime_iff hg1).mpr (Or.inr hgp)
  rw [show n = (n / p) * p + n % p by rw [mul_comm, Nat.div_add_mod],
    map_scaledDArcaisPoly_mul_add hg1 hp.out, hq_irr.prime.dvd_mul]
  rintro (hdvd_r | hdvd_pow)
  · by_cases hr2 : n % p ≤ 2
    · have h1 := ((splits_map_scaledDArcaisPoly_le_two p hg1 hr2).of_dvd
        ((monic_scaledDArcaisPoly hg1 (n % p)).map _).ne_zero
        hdvd_r).natDegree_eq_one_of_irreducible hq_irr
      lia
    · exact hrem (by lia) (Nat.mod_lt n hp.out.pos) hdvd_r
  · have hdvd_p : q ∣ (scaledDArcaisPoly g p).map (Int.castRingHom (ZMod p)) :=
      hq_irr.prime.dvd_of_dvd_pow hdvd_pow
    have h1 := (hsplit_p.of_dvd ((monic_scaledDArcaisPoly hg1 p).map _).ne_zero
      hdvd_p).natDegree_eq_one_of_irreducible hq_irr
    lia

/-- Propagation of `ZmijaLocalModFive` from $r \in \{3, 4\}$ to every $n \in \mathbb{N}$ when
$g(1) = 1$ and $P_5^g(X)$ is integer-valued on $\mathbb{Z}$. -/
theorem not_dvd_map_scaledDArcaisPoly_of_zmijaLocalModFive {g : ℕ → ℤ} (hg1 : g 1 = 1)
    (hint5 : ∀ x : ℤ, ∃ y : ℤ, (dArcaisPoly g 5).eval (x : ℚ) = (y : ℚ))
    (h5 : ZmijaLocalModFive g) (n : ℕ) {q : (ZMod 5)[X]}
    (hq_monic : q.Monic) (hq_irr : Irreducible q) (hq_deg : q.degree = 2) :
    ¬ q ∣ (scaledDArcaisPoly g n).map (Int.castRingHom (ZMod 5)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact not_dvd_map_scaledDArcaisPoly_of_intValued_prime hg1 hint5 hq_irr (by rw [hq_deg]) n
    fun hlo hhi ↦ h5 (n % 5) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega)
      q hq_monic hq_irr hq_deg

/-- Propagation of `ZmijaLocalModSeven` from $2 \le r \le 6$ to every $n \in \mathbb{N}$ when
$g(1) = 1$ and $P_7^g(X)$ is integer-valued on $\mathbb{Z}$. -/
theorem not_dvd_map_scaledDArcaisPoly_of_zmijaLocalModSeven {g : ℕ → ℤ} (hg1 : g 1 = 1)
    (hint7 : ∀ x : ℤ, ∃ y : ℤ, (dArcaisPoly g 7).eval (x : ℚ) = (y : ℚ))
    (h7 : ZmijaLocalModSeven g) (n : ℕ) {q : (ZMod 7)[X]}
    (hq_monic : q.Monic) (hq_irr : Irreducible q) (hq_deg : q.degree = 4) :
    ¬ q ∣ (scaledDArcaisPoly g n).map (Int.castRingHom (ZMod 7)) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact not_dvd_map_scaledDArcaisPoly_of_intValued_prime hg1 hint7 hq_irr
    (by rw [hq_deg]; decide) n
    fun hlo hhi ↦ h7 (n % 7) (by rw [Set.mem_Icc]; omega) q hq_monic hq_irr hq_deg

/-- Propagation of `ZmijaLocalModEleven` from $2 \le r \le 10$ to every $n \in \mathbb{N}$ when
$g(1) = 1$ and $P_{11}^g(X)$ is integer-valued on $\mathbb{Z}$. -/
theorem not_dvd_map_scaledDArcaisPoly_of_zmijaLocalModEleven {g : ℕ → ℤ} (hg1 : g 1 = 1)
    (hint11 : ∀ x : ℤ, ∃ y : ℤ, (dArcaisPoly g 11).eval (x : ℚ) = (y : ℚ))
    (h11 : ZmijaLocalModEleven g) (n : ℕ) {q : (ZMod 11)[X]}
    (hq_monic : q.Monic) (hq_irr : Irreducible q) (hdvd6 : q ∣ X ^ (11 ^ 6 - 1) - 1)
    (hndvd : ∀ d ∈ Set.Icc 1 10, d ≠ 6 → ¬ q ∣ X ^ (11 ^ d - 1) - 1) :
    ¬ q ∣ (scaledDArcaisPoly g n).map (Int.castRingHom (ZMod 11)) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hdeg_nat : 2 ≤ q.natDegree := by
    by_contra hlt
    have hdeg1 : q.natDegree = 1 := by have := hq_irr.natDegree_pos; lia
    have hdvd11 : q ∣ (X ^ (Nat.card (ZMod 11)) ^ 1 - X : (ZMod 11)[X]) :=
      hq_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (by rw [hdeg1])
    have hfac : (X ^ (Nat.card (ZMod 11)) ^ 1 - X : (ZMod 11)[X]) =
        X * (X ^ (11 ^ 1 - 1) - 1) := by rw [Nat.card_zmod]; ring
    rw [hfac, hq_irr.prime.dvd_mul] at hdvd11
    rcases hdvd11 with hqX | hq10
    · have hqXm : q ∣ (X ^ (11 ^ 6 - 1) : (ZMod 11)[X]) := dvd_pow hqX (by decide)
      exact hq_irr.not_isUnit (isUnit_of_dvd_one (by simpa using dvd_sub hqXm hdvd6))
    · exact hndvd 1 (by simp) (by decide) hq10
  have hdeg2 : (2 : WithBot ℕ) ≤ q.degree := by
    rw [degree_eq_natDegree hq_irr.ne_zero]; exact Nat.cast_le.mpr hdeg_nat
  exact not_dvd_map_scaledDArcaisPoly_of_intValued_prime hg1 hint11 hq_irr hdeg2 n
    fun hlo hhi ↦ h11 (n % 11) (by rw [Set.mem_Icc]; omega) q hq_monic hq_irr hdvd6 hndvd

/-- Żmija's cyclotomic non-root theorem (Theorem 1.2): if $g(1) = 1$, every $P_k^g(X)$ takes
rational integer values at rational integer arguments, and $g$ satisfies the local non-divisibility
conditions modulo $5$, $7$, and $11$, then $P_n^g(\zeta) \neq 0$ for every $m \ge 3$, every
primitive $m$-th root of unity $\zeta \in L$, and every $n \in \mathbb{N}$. Follows directly from
the sharper `dArcaisPoly_aeval_zeta_ne_zero_of_intValued` (which shows the three auxiliary local
conditions are redundant once $g(1) = 1$ and $P_k^g(\mathbb{Z}) \subseteq \mathbb{Z}$); joint
satisfiability of all hypotheses is witnessed in `nonvacuity_thm1_2_sigmaOneZ`. -/
theorem dArcaisPoly_aeval_zeta_ne_zero_of_zmija
    {L : Type*} [Field L] [CharZero L] {g : ℕ → ℤ} {m n : ℕ} {ζ : L}
    (hg1 : g 1 = 1)
    (hint : ∀ k : ℕ, ∀ x : ℤ, ∃ y : ℤ, (dArcaisPoly g k).eval (x : ℚ) = (y : ℚ))
    (_h5 : ZmijaLocalModFive g) (_h7 : ZmijaLocalModSeven g) (_h11 : ZmijaLocalModEleven g)
    (hm : 3 ≤ m) (hζ : IsPrimitiveRoot ζ m) :
    aeval ζ (dArcaisPoly g n) ≠ 0 :=
  dArcaisPoly_aeval_zeta_ne_zero_of_intValued hg1 hint hm hζ

private noncomputable def cyclotomicFieldToFieldAlgHom {m : ℕ} [NeZero m] {L : Type*} [Field L]
    [CharZero L] {ζ : L} (hζ : IsPrimitiveRoot ζ m) : CyclotomicField m ℚ →ₐ[ℚ] L :=
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  ((IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)).embeddingsEquivPrimitiveRoots L
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))).symm
    ⟨ζ, (mem_primitiveRoots (NeZero.pos m)).mpr hζ⟩

private lemma cyclotomicFieldToFieldAlgHom_zeta {m : ℕ} [NeZero m] {L : Type*} [Field L]
    [CharZero L] {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    cyclotomicFieldToFieldAlgHom hζ
      (@IsCyclotomicExtension.zeta m _ ℚ (CyclotomicField m ℚ) _ _ _
        (CyclotomicField.isCyclotomicExtension m ℚ)) = ζ := by
  have : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  let hζ₀ := IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  let hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)
  change (hζ₀.embeddingsEquivPrimitiveRoots L hirr (cyclotomicFieldToFieldAlgHom hζ) : L) = ζ
  rw [cyclotomicFieldToFieldAlgHom, Equiv.apply_symm_apply]

private lemma dArcaisPoly_aeval_zeta_add_mul_ne_zero {L : Type*} [Field L] [CharZero L]
    {g : ℕ → ℤ} (hg1 : g 1 = 1) {m p n : ℕ} (hm : 3 ≤ m) [Fact p.Prime]
    (hsplit : ((scaledDArcaisPoly g n).map (Int.castRingHom (ZMod p))).Splits)
    (hnot_mod : ¬ (p ≡ 1 [MOD ordCompl[p] m])) {ζ α : L} (hζ : IsPrimitiveRoot ζ m)
    (hα : α ∈ Algebra.adjoin ℤ ({ζ} : Set L)) :
    aeval (ζ + (p : L) * α) (dArcaisPoly g n) ≠ 0 := by
  have hm0 : NeZero m := ⟨(Nat.zero_lt_of_lt hm).ne'⟩
  let K := CyclotomicField m ℚ
  have hcyc : IsCyclotomicExtension {m} ℚ K := CyclotomicField.isCyclotomicExtension m ℚ
  have hnf : NumberField K := IsCyclotomicExtension.numberField {m} ℚ K
  have hgal : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  let ζ₀ : K := IsCyclotomicExtension.zeta m ℚ K
  have hζ₀ : IsPrimitiveRoot ζ₀ m := IsCyclotomicExtension.zeta_spec m ℚ K
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hα; obtain ⟨B, rfl⟩ := hα
  let α₀ : 𝓞 K := aeval hζ₀.toInteger B
  let θ : 𝓞 K := hζ₀.toInteger + (p : ℤ) • α₀
  have hexp : ¬ p ∣ NumberField.RingOfIntegers.exponent θ :=
    not_dvd_exponent_zeta_add_mul hζ₀ dvd_rfl α₀
  obtain ⟨⟨P, hP_prime, hP_over⟩⟩ := (Ideal.span {(p : ℤ)}).nonempty_primesOver (S := 𝓞 K)
  let Q := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hexp ⟨P, hP_prime, hP_over⟩
  have hmin_coe : minpoly ℤ (θ : K) = minpoly ℤ θ :=
    minpoly.algHom_eq (IsScalarTower.toAlgHom ℤ (𝓞 K) K)
      NumberField.RingOfIntegers.coe_injective θ
  have hnot_splits : ¬ ((minpoly ℤ (θ : K)).map (Int.castRingHom (ZMod p))).Splits := by
    rw [hmin_coe]; intro hsp
    have hQ_dvd : (Q : (ZMod p)[X]) ∣ (minpoly ℤ θ).map (Int.castRingHom (ZMod p)) :=
      UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp Q.2)
    have hdeg1 : (Q : (ZMod p)[X]).natDegree = 1 :=
      (hsp.of_dvd ((minpoly.monic θ.isIntegral).map _).ne_zero
        hQ_dvd).natDegree_eq_one_of_irreducible
        (NumberField.RingOfIntegers.irreducible_monicFactorsMod Q)
    have hin : P.inertiaDeg ℤ = 1 := by
      rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_apply hexp
        ⟨P, hP_prime, hP_over⟩]
      exact hdeg1
    have hmod := pow_inertiaDegIn_cyclotomicField_modeq_one m p
    rw [Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(p : ℤ)}) P Gal(K/ℚ), hin, pow_one] at hmod
    exact hnot_mod hmod
  have hne_K : aeval (θ : K) (dArcaisPoly g n) ≠ 0 :=
    dArcaisPoly_aeval_ne_zero_of_splits_of_not_splits_minpoly hg1 hsplit hnot_splits
  let φ : K →ₐ[ℚ] L := cyclotomicFieldToFieldAlgHom hζ
  have hφ_α : φ (α₀ : K) = aeval ζ B := by
    have hcoe : (α₀ : K) = aeval ζ₀ B := (aeval_algebraMap_apply K hζ₀.toInteger B).symm
    have hmap : φ (aeval ζ₀ B) = aeval (φ ζ₀) B := by
      simpa using (aeval_algHom_apply (φ.restrictScalars ℤ) ζ₀ B).symm
    rw [hcoe, hmap, cyclotomicFieldToFieldAlgHom_zeta hζ]
  have hφ_θ : φ (θ : K) = ζ + (p : L) * aeval ζ B := by
    have hθ_coe : (θ : K) = ζ₀ + (p : K) * (α₀ : K) := by
      change ((hζ₀.toInteger + (p : ℤ) • α₀ : 𝓞 K) : K) = ζ₀ + (p : K) * (α₀ : K)
      rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_add, zsmul_eq_mul, map_mul,
        map_intCast, Int.cast_natCast, ← NumberField.RingOfIntegers.coe_eq_algebraMap]
      rfl
    rw [hθ_coe, map_add, map_mul, map_natCast, hφ_α, cyclotomicFieldToFieldAlgHom_zeta hζ]
  change aeval (ζ + (p : L) * aeval ζ B) (dArcaisPoly g n) ≠ 0
  rw [← hφ_θ, aeval_algHom_apply]
  exact (map_ne_zero_iff φ φ.injective).mpr hne_K

/-- For $g(1) = 1$, $m \ge 3$ with an odd prime divisor, primitive $m$-th root of unity
$\zeta \in L$, and $\alpha \in \mathbb{Z}[\zeta]$, $P_n^g(\zeta + 2\alpha) \neq 0$ for all
$n \in \mathbb{N}$. -/
theorem dArcaisPoly_aeval_zeta_add_two_mul_ne_zero
    {L : Type*} [Field L] [CharZero L] {g : ℕ → ℤ} {m n : ℕ} {ζ α : L}
    (hg1 : g 1 = 1) (hm : 3 ≤ m) (hζ : IsPrimitiveRoot ζ m)
    (hp : ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ m) (hα : α ∈ Algebra.adjoin ℤ ({ζ} : Set L)) :
    aeval (ζ + 2 * α) (dArcaisPoly g n) ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨q, hq_prime, hq_ne2, hqm⟩ := hp
  simpa using dArcaisPoly_aeval_zeta_add_mul_ne_zero (p := 2) hg1 hm
    (splits_map_scaledDArcaisPoly_two hg1 n) (not_two_modeq_one_ordCompl_of_odd_prime_dvd
      ⟨q, hq_prime, hq_prime.eq_two_or_odd'.resolve_left hq_ne2, hqm⟩) hζ hα

/-- For $g(1) = 1$, $m \ge 3$ divisible by a prime $p > 3$ or by $4$, $g(3) \equiv 0, 1 \pmod 3$,
primitive $m$-th root of unity $\zeta \in L$, and $\alpha \in \mathbb{Z}[\zeta]$,
$P_n^g(\zeta + 3\alpha) \neq 0$ for all $n \in \mathbb{N}$. -/
theorem dArcaisPoly_aeval_zeta_add_three_mul_ne_zero
    {L : Type*} [Field L] [CharZero L] {g : ℕ → ℤ} {m n : ℕ} {ζ α : L}
    (hg1 : g 1 = 1) (hm : 3 ≤ m) (hζ : IsPrimitiveRoot ζ m)
    (hm_div : (∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ m) ∨ 4 ∣ m)
    (hg3 : g 3 ≡ 0 [ZMOD 3] ∨ g 3 ≡ 1 [ZMOD 3]) (hα : α ∈ Algebra.adjoin ℤ ({ζ} : Set L)) :
    aeval (ζ + 3 * α) (dArcaisPoly g n) ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simpa using dArcaisPoly_aeval_zeta_add_mul_ne_zero (p := 3) hg1 hm
    (splits_map_scaledDArcaisPoly_three hg1 hg3 n)
    (not_three_modeq_one_ordCompl_of_prime_gt_three_or_four_dvd hm_div) hζ hα

/-! ### 5. Concrete Intended-Domain Non-Vacuity Witnesses -/

private lemma not_dvd_of_splits_of_irreducible_natDegree_ne_one {p : ℕ} [Fact p.Prime]
    {f q : (ZMod p)[X]} (hf0 : f ≠ 0) (hf : f.Splits) (hq : Irreducible q)
    (hdeg : q.natDegree ≠ 1) : ¬ q ∣ f := fun hdvd ↦
  hdeg ((hf.of_dvd hf0 hdvd).natDegree_eq_one_of_irreducible hq)

private lemma splits_map_scaledDArcaisPoly_sigmaOneZ_three (p : ℕ) :
    ((scaledDArcaisPoly sigmaOneZ 3).map (Int.castRingHom (ZMod p))).Splits := by
  rw [scaledDArcaisPoly_sigmaOneZ_three, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_add, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
  exact (Splits.X.mul (Splits.X_add_C _)).mul (by simpa using Splits.X_add_C (1 : ZMod p))

private lemma splits_map_scaledDArcaisPoly_sigmaOneZ_four (p : ℕ) :
    ((scaledDArcaisPoly sigmaOneZ 4).map (Int.castRingHom (ZMod p))).Splits := by
  rw [scaledDArcaisPoly_sigmaOneZ_four, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_add, Polynomial.map_add, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_C, Polynomial.map_C, Polynomial.map_one]
  exact ((Splits.X.mul (Splits.X_add_C _)).mul (Splits.X_add_C _)).mul
    (by simpa using Splits.X_add_C (1 : ZMod p))

/-- Concrete non-vacuity witness for `ZmijaLocalModFive`: $g = \sigma$ satisfies the modulo-$5$
local non-divisibility condition since $A_3^\sigma(X)$ and $A_4^\sigma(X)$ split into linear
factors. -/
theorem zmijaLocalModFive_sigmaOneZ : ZmijaLocalModFive sigmaOneZ := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro r hr q _ hq_irr hq_deg
  have hdeg1 : q.natDegree ≠ 1 := by
    rw [degree_eq_natDegree hq_irr.ne_zero] at hq_deg
    intro h1; rw [h1] at hq_deg; exact absurd hq_deg (by decide)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl
  · exact not_dvd_of_splits_of_irreducible_natDegree_ne_one
      ((monic_scaledDArcaisPoly sigmaOneZ_one 3).map _).ne_zero
      (splits_map_scaledDArcaisPoly_sigmaOneZ_three 5) hq_irr hdeg1
  · exact not_dvd_of_splits_of_irreducible_natDegree_ne_one
      ((monic_scaledDArcaisPoly sigmaOneZ_one 4).map _).ne_zero
      (splits_map_scaledDArcaisPoly_sigmaOneZ_four 5) hq_irr hdeg1

private lemma natDegree_eq_of_irreducible_dvd {F : Type*} [Field F] {q p : F[X]}
    (hq : Irreducible q) (hp : Irreducible p) (hdvd : q ∣ p) : q.natDegree = p.natDegree := by
  obtain ⟨u, hu⟩ := hq.associated_of_dvd hp hdvd
  obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hu, ← hcu, natDegree_mul_C hc.ne_zero]

private lemma map_zmod_seven_quadratic_a5 :
    (X ^ 2 + C 21 * X + C 8 : ℤ[X]).map (Int.castRingHom (ZMod 7)) = X ^ 2 + 1 := by
  simp only [C_ofNat, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat]
  simp only [← C_ofNat (R := ZMod 7), show (21 : ZMod 7) = 0 from rfl,
    show (8 : ZMod 7) = 1 from rfl, C_0, zero_mul, add_zero, C_1]

private lemma map_zmod_seven_cubic_a6 :
    (X ^ 3 + C 34 * X ^ 2 + C 181 * X + C 144 : ℤ[X]).map (Int.castRingHom (ZMod 7)) =
      X ^ 3 - X ^ 2 - X + 4 := by
  have h34 : (34 : ZMod 7) = -1 := by decide
  have h181 : (181 : ZMod 7) = -1 := by decide
  have h144 : (144 : ZMod 7) = 4 := by decide
  simp only [C_ofNat, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_ofNat]
  simp only [← C_ofNat (R := ZMod 7), h34, h181, h144, map_neg, C_1]
  simp only [C_ofNat]; ring

/-- Concrete non-vacuity witness for `ZmijaLocalModSeven`: $g = \sigma$ satisfies the modulo-$7$
local non-divisibility condition since for $2 \le r \le 6$, the irreducible factors of
$A_r^\sigma(X)$ over $\mathbb{F}_7$ have degrees $1$, $2$, or $3$. -/
theorem zmijaLocalModSeven_sigmaOneZ : ZmijaLocalModSeven sigmaOneZ := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro r hr q _ hq_irr hq_deg
  have hdeg_nat : q.natDegree = 4 := by
    rw [degree_eq_natDegree hq_irr.ne_zero] at hq_deg
    exact WithBot.coe_injective hq_deg
  have hdeg1 : q.natDegree ≠ 1 := by lia
  rcases hr with ⟨hr2, hr6⟩
  interval_cases r
  · have hsp : ((scaledDArcaisPoly sigmaOneZ 2).map (Int.castRingHom (ZMod 7))).Splits := by
      rw [scaledDArcaisPoly_sigmaOneZ_two, Polynomial.map_mul, Polynomial.map_add,
        Polynomial.map_X, Polynomial.map_C]
      exact Splits.X.mul (Splits.X_add_C _)
    exact not_dvd_of_splits_of_irreducible_natDegree_ne_one
      ((monic_scaledDArcaisPoly sigmaOneZ_one 2).map _).ne_zero hsp hq_irr hdeg1
  · exact not_dvd_of_splits_of_irreducible_natDegree_ne_one
      ((monic_scaledDArcaisPoly sigmaOneZ_one 3).map _).ne_zero
      (splits_map_scaledDArcaisPoly_sigmaOneZ_three 7) hq_irr hdeg1
  · exact not_dvd_of_splits_of_irreducible_natDegree_ne_one
      ((monic_scaledDArcaisPoly sigmaOneZ_one 4).map _).ne_zero
      (splits_map_scaledDArcaisPoly_sigmaOneZ_four 7) hq_irr hdeg1
  · have hmap5 : (scaledDArcaisPoly sigmaOneZ 5).map (Int.castRingHom (ZMod 7)) =
        (X * (X + C (6 : ZMod 7)) * (X + C (3 : ZMod 7))) * (X ^ 2 + 1) := by
      rw [scaledDArcaisPoly_sigmaOneZ_five, Polynomial.map_mul, map_zmod_seven_quadratic_a5]
      simp only [C_ofNat, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_ofNat]
    have hsp_lin : (X * (X + C (6 : ZMod 7)) * (X + C (3 : ZMod 7))).Splits :=
      (Splits.X.mul (Splits.X_add_C _)).mul (Splits.X_add_C _)
    have hlin_ne : (X * (X + C (6 : ZMod 7)) * (X + C (3 : ZMod 7))) ≠ 0 :=
      ((monic_X.mul (monic_X_add_C _)).mul (monic_X_add_C _)).ne_zero
    rw [hmap5, hq_irr.prime.dvd_mul]
    rintro (hdvd | hdvd)
    · exact not_dvd_of_splits_of_irreducible_natDegree_ne_one hlin_ne hsp_lin hq_irr hdeg1 hdvd
    · have hdeg2 : (X ^ 2 + 1 : (ZMod 7)[X]).natDegree = 2 := by compute_degree!
      rw [natDegree_eq_of_irreducible_dvd hq_irr irreducible_zmod_seven_h5 hdvd, hdeg2] at hdeg_nat
      exact absurd hdeg_nat (by decide)
  · have hmap6 : (scaledDArcaisPoly sigmaOneZ 6).map (Int.castRingHom (ZMod 7)) =
        (X * (X + C (10 : ZMod 7)) * (X + 1)) * (X ^ 3 - X ^ 2 - X + 4) := by
      rw [scaledDArcaisPoly_sigmaOneZ_six, Polynomial.map_mul, map_zmod_seven_cubic_a6]
      simp only [C_ofNat, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_one, Polynomial.map_ofNat]
    have hsp_lin : (X * (X + C (10 : ZMod 7)) * (X + 1)).Splits :=
      (Splits.X.mul (Splits.X_add_C _)).mul (by simpa using Splits.X_add_C (1 : ZMod 7))
    have hlin_ne : (X * (X + C (10 : ZMod 7)) * (X + 1)) ≠ 0 :=
      ((monic_X.mul (monic_X_add_C _)).mul (by simpa using monic_X_add_C (1 : ZMod 7))).ne_zero
    rw [hmap6, hq_irr.prime.dvd_mul]
    rintro (hdvd | hdvd)
    · exact not_dvd_of_splits_of_irreducible_natDegree_ne_one hlin_ne hsp_lin hq_irr hdeg1 hdvd
    · have hdeg3 : (X ^ 3 - X ^ 2 - X + 4 : (ZMod 7)[X]).natDegree = 3 := by compute_degree!
      rw [natDegree_eq_of_irreducible_dvd hq_irr irreducible_zmod_seven_h6 hdvd, hdeg3] at hdeg_nat
      exact absurd hdeg_nat (by decide)

private lemma sigmaOneZ_eight : sigmaOneZ 8 = 15 := by rw [sigmaOneZ_def]; decide
private lemma sigmaOneZ_nine : sigmaOneZ 9 = 13 := by rw [sigmaOneZ_def]; decide
private lemma sigmaOneZ_ten : sigmaOneZ 10 = 18 := by rw [sigmaOneZ_def]; decide

private lemma map_zmod11_scaledDArcaisPoly_succ (n : ℕ) :
    (scaledDArcaisPoly sigmaOneZ (n + 1)).map (Int.castRingHom (ZMod 11)) =
      (X : ℤ[X]).map (Int.castRingHom (ZMod 11)) * ∑ k ∈ Finset.Icc 1 (n + 1),
        (((Nat.descFactorial n (k - 1) : ℤ) * sigmaOneZ k : ℤ) : ℤ[X]).map
            (Int.castRingHom (ZMod 11)) *
          (scaledDArcaisPoly sigmaOneZ (n + 1 - k)).map (Int.castRingHom (ZMod 11)) := by
  rw [scaledDArcaisPoly_succ, Polynomial.map_mul, Polynomial.map_sum]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [Polynomial.map_mul, eq_intCast]

private lemma map_zmod11_scaledDArcaisPoly_six :
    (scaledDArcaisPoly sigmaOneZ 6).map (Int.castRingHom (ZMod 11)) =
      ((X * (X - 1) * (X - 5) * (X - 10)) * (X ^ 2 + 6 * X + 2) : ℤ[X]).map
        (Int.castRingHom (ZMod 11)) := by
  rw [scaledDArcaisPoly_sigmaOneZ_six, ← sub_eq_zero, ← Polynomial.map_sub]
  conv_lhs => arg 2; simp only [C_ofNat]; ring_nf
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat,
    ← C_ofNat (R := ZMod 11)]; (repeat erw [C_0]); simp

private lemma map_zmod11_scaledDArcaisPoly_seven :
    (scaledDArcaisPoly sigmaOneZ 7).map (Int.castRingHom (ZMod 11)) =
      ((X * (X - 2) * (X - 3) * (X - 8) * (X - 9)) * (X ^ 2 + 8 * X + 6) : ℤ[X]).map
        (Int.castRingHom (ZMod 11)) := by
  rw [map_zmod11_scaledDArcaisPoly_succ 6]
  simp only [Finset.sum_Icc_succ_top (Nat.succ_pos _), Finset.Icc_self, Finset.sum_singleton,
    Nat.descFactorial_succ, Nat.descFactorial_zero]
  rw [map_zmod11_scaledDArcaisPoly_six, scaledDArcaisPoly_sigmaOneZ_five,
    scaledDArcaisPoly_sigmaOneZ_four, scaledDArcaisPoly_sigmaOneZ_three,
    scaledDArcaisPoly_sigmaOneZ_two, scaledDArcaisPoly_sigmaOneZ_one,
    scaledDArcaisPoly_sigmaOneZ_zero, sigmaOneZ_one, sigmaOneZ_two, sigmaOneZ_three,
    sigmaOneZ_four, sigmaOneZ_five, sigmaOneZ_six, sigmaOneZ_seven]
  simp only [← Polynomial.map_mul, ← Polynomial.map_add]
  rw [← sub_eq_zero, ← Polynomial.map_sub]; conv_lhs => arg 2; simp only [C_ofNat]; ring_nf
  simp only [Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_ofNat, ← C_ofNat (R := ZMod 11)]; (repeat erw [C_0]); simp

private lemma map_zmod11_scaledDArcaisPoly_eight :
    (scaledDArcaisPoly sigmaOneZ 8).map (Int.castRingHom (ZMod 11)) =
      ((X * (X - 1) * (X - 5) * (X - 8) * (X - 10)) *
          (X ^ 3 + 9 * X ^ 2 + 7 * X + 2) : ℤ[X]).map
        (Int.castRingHom (ZMod 11)) := by
  rw [map_zmod11_scaledDArcaisPoly_succ 7]
  simp only [Finset.sum_Icc_succ_top (Nat.succ_pos _), Finset.Icc_self, Finset.sum_singleton,
    Nat.descFactorial_succ, Nat.descFactorial_zero]
  rw [map_zmod11_scaledDArcaisPoly_seven, map_zmod11_scaledDArcaisPoly_six,
    scaledDArcaisPoly_sigmaOneZ_five, scaledDArcaisPoly_sigmaOneZ_four,
    scaledDArcaisPoly_sigmaOneZ_three, scaledDArcaisPoly_sigmaOneZ_two,
    scaledDArcaisPoly_sigmaOneZ_one, scaledDArcaisPoly_sigmaOneZ_zero, sigmaOneZ_one,
    sigmaOneZ_two, sigmaOneZ_three, sigmaOneZ_four, sigmaOneZ_five, sigmaOneZ_six,
    sigmaOneZ_seven, sigmaOneZ_eight]
  simp only [← Polynomial.map_mul, ← Polynomial.map_add]
  rw [← sub_eq_zero, ← Polynomial.map_sub]; conv_lhs => arg 2; simp only [C_ofNat]; ring_nf
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_ofNat, ← C_ofNat (R := ZMod 11)]; (repeat erw [C_0]); simp

private lemma map_zmod11_scaledDArcaisPoly_nine :
    (scaledDArcaisPoly sigmaOneZ 9).map (Int.castRingHom (ZMod 11)) =
      ((X * (X - 7) * (X - 8) * (X - 10)) *
          (X ^ 5 + X ^ 4 + 10 * X ^ 3 + 9 * X ^ 2 + 10) : ℤ[X]).map
        (Int.castRingHom (ZMod 11)) := by
  rw [map_zmod11_scaledDArcaisPoly_succ 8]
  simp only [Finset.sum_Icc_succ_top (Nat.succ_pos _), Finset.Icc_self, Finset.sum_singleton,
    Nat.descFactorial_succ, Nat.descFactorial_zero]
  rw [map_zmod11_scaledDArcaisPoly_eight, map_zmod11_scaledDArcaisPoly_seven,
    map_zmod11_scaledDArcaisPoly_six, scaledDArcaisPoly_sigmaOneZ_five,
    scaledDArcaisPoly_sigmaOneZ_four, scaledDArcaisPoly_sigmaOneZ_three,
    scaledDArcaisPoly_sigmaOneZ_two, scaledDArcaisPoly_sigmaOneZ_one,
    scaledDArcaisPoly_sigmaOneZ_zero, sigmaOneZ_one, sigmaOneZ_two, sigmaOneZ_three,
    sigmaOneZ_four, sigmaOneZ_five, sigmaOneZ_six, sigmaOneZ_seven, sigmaOneZ_eight,
    sigmaOneZ_nine]
  simp only [← Polynomial.map_mul, ← Polynomial.map_add]
  rw [← sub_eq_zero, ← Polynomial.map_sub]; conv_lhs => arg 2; simp only [C_ofNat]; ring_nf
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_ofNat, ← C_ofNat (R := ZMod 11)]; (repeat erw [C_0]); simp

private lemma map_zmod11_scaledDArcaisPoly_ten :
    (scaledDArcaisPoly sigmaOneZ 10).map (Int.castRingHom (ZMod 11)) =
      ((X * (X - 3) * (X - 10)) *
          (X ^ 7 + 5 * X ^ 6 + 10 * X ^ 5 + 6 * X ^ 3 + 10 * X ^ 2 + X + 5) : ℤ[X]).map
        (Int.castRingHom (ZMod 11)) := by
  rw [map_zmod11_scaledDArcaisPoly_succ 9]
  simp only [Finset.sum_Icc_succ_top (Nat.succ_pos _), Finset.Icc_self, Finset.sum_singleton,
    Nat.descFactorial_succ, Nat.descFactorial_zero]
  rw [map_zmod11_scaledDArcaisPoly_nine, map_zmod11_scaledDArcaisPoly_eight,
    map_zmod11_scaledDArcaisPoly_seven, map_zmod11_scaledDArcaisPoly_six,
    scaledDArcaisPoly_sigmaOneZ_five, scaledDArcaisPoly_sigmaOneZ_four,
    scaledDArcaisPoly_sigmaOneZ_three, scaledDArcaisPoly_sigmaOneZ_two,
    scaledDArcaisPoly_sigmaOneZ_one, scaledDArcaisPoly_sigmaOneZ_zero, sigmaOneZ_one,
    sigmaOneZ_two, sigmaOneZ_three, sigmaOneZ_four, sigmaOneZ_five, sigmaOneZ_six,
    sigmaOneZ_seven, sigmaOneZ_eight, sigmaOneZ_nine, sigmaOneZ_ten]
  simp only [← Polynomial.map_mul, ← Polynomial.map_add]
  rw [← sub_eq_zero, ← Polynomial.map_sub]; conv_lhs => arg 2; simp only [C_ofNat]; ring_nf
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_ofNat, ← C_ofNat (R := ZMod 11)]; (repeat erw [C_0]); simp

private lemma zmod11_R10_ne_zero :
    ∀ y : ZMod 11, y ^ 7 + 5 * y ^ 6 + 10 * y ^ 5 + 6 * y ^ 3 + 10 * y ^ 2 + y + 5 ≠ 0 := by
  decide

private lemma not_dvd_mul_of_splits_of_natDegree_le_five {p : ℕ} [Fact p.Prime]
    {q L R : (ZMod p)[X]} (hq : Irreducible q) (hdeg : q.natDegree = 6)
    (hL0 : L ≠ 0) (hL_split : L.Splits) (d : ℕ) (hd : 1 ≤ d) (hd5 : d ≤ 5)
    (hR_deg : R.natDegree = d) : ¬ q ∣ L * R := by
  have hR0 : R ≠ 0 := fun h ↦ by simp [h] at hR_deg; lia
  rw [hq.prime.dvd_mul]
  rintro (hdvdL | hdvdR)
  · exact not_dvd_of_splits_of_irreducible_natDegree_ne_one hL0 hL_split hq (by lia) hdvdL
  · have hle := Polynomial.natDegree_le_of_dvd hdvdR hR0
    lia

private lemma not_dvd_mul4_of_natDegree_le_five {p : ℕ} [Fact p.Prime]
    {q : (ZMod p)[X]} (hq : Irreducible q) (hdeg : q.natDegree = 6)
    (a b c : ZMod p) (R : (ZMod p)[X]) (d : ℕ) (hd : 1 ≤ d) (hd5 : d ≤ 5)
    (hR : R.natDegree = d) : ¬ q ∣ (X * (X - C a) * (X - C b) * (X - C c)) * R :=
  not_dvd_mul_of_splits_of_natDegree_le_five hq hdeg
    (((monic_X.mul (monic_X_sub_C _)).mul (monic_X_sub_C _)).mul (monic_X_sub_C _)).ne_zero
    (((Splits.X.mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)) d hd hd5 hR

private lemma not_dvd_mul5_of_natDegree_le_five {p : ℕ} [Fact p.Prime]
    {q : (ZMod p)[X]} (hq : Irreducible q) (hdeg : q.natDegree = 6)
    (a b c e : ZMod p) (R : (ZMod p)[X]) (d : ℕ) (hd : 1 ≤ d) (hd5 : d ≤ 5)
    (hR : R.natDegree = d) : ¬ q ∣ (X * (X - C a) * (X - C b) * (X - C c) * (X - C e)) * R :=
  not_dvd_mul_of_splits_of_natDegree_le_five hq hdeg
    ((((monic_X.mul (monic_X_sub_C _)).mul (monic_X_sub_C _)).mul (monic_X_sub_C _)).mul
      (monic_X_sub_C _)).ne_zero
    ((((Splits.X.mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)).mul
      (Splits.X_sub_C _)) d hd hd5 hR

/-- Concrete non-vacuity witness for `ZmijaLocalModEleven`: $g = \sigma$ satisfies the modulo-$11$
local non-divisibility condition since every irreducible divisor of $X^{11^6 - 1} - 1$ not dividing
$X^{11^d - 1} - 1$ for $1 \le d \le 10$ ($d \neq 6$) has degree $6$, while for $2 \le r \le 10$
every irreducible factor of $A_r^\sigma(X)$ over $\mathbb{F}_{11}$ has degree $\neq 6$. -/
theorem zmijaLocalModEleven_sigmaOneZ : ZmijaLocalModEleven sigmaOneZ := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  intro r hr q _ hq_irr hdvd6 hndvd
  have hqX : ¬ q ∣ X := by
    intro hdiv
    have hqXm : q ∣ (X ^ (11 ^ 6 - 1) : (ZMod 11)[X]) := dvd_pow hdiv (by decide)
    exact hq_irr.not_isUnit (isUnit_of_dvd_one (by simpa using dvd_sub hqXm hdvd6))
  have hdvd_iff : ∀ d : ℕ, 1 ≤ d → (q.natDegree ∣ d ↔ q ∣ X ^ (11 ^ d - 1) - 1) := by
    intro d hd
    rw [hq_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X, Nat.card_zmod]
    have hpow : 1 ≤ 11 ^ d := Nat.one_le_pow d 11 (by decide)
    have hfac : (X ^ 11 ^ d - X : (ZMod 11)[X]) = X * (X ^ (11 ^ d - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hpow]
    rw [hfac, hq_irr.prime.dvd_mul]
    exact or_iff_right hqX
  have hdeg6 : q.natDegree ∣ 6 := (hdvd_iff 6 (by decide)).mpr hdvd6
  have hdeg_not : ∀ d ∈ ({1, 2, 3} : Set ℕ), ¬ q.natDegree ∣ d := by
    rintro d (rfl | rfl | rfl) h <;> exact hndvd _ (by decide) (by decide)
      ((hdvd_iff _ (by decide)).mp h)
  have hdeg_pos : 0 < q.natDegree := hq_irr.natDegree_pos
  have hdeg_le : q.natDegree ≤ 6 := Nat.le_of_dvd (by decide) hdeg6
  have hdeg_eq : q.natDegree = 6 := by
    interval_cases h : q.natDegree
    · exact absurd dvd_rfl (hdeg_not 1 (by decide))
    · exact absurd dvd_rfl (hdeg_not 2 (by decide))
    · exact absurd dvd_rfl (hdeg_not 3 (by decide))
    · exact absurd hdeg6 (by decide)
    · exact absurd hdeg6 (by decide)
    · rfl
  rcases hr with ⟨hr2, hr10⟩
  by_cases hr5 : r ≤ 5
  · intro hdvd
    have hne : (scaledDArcaisPoly sigmaOneZ r).map (Int.castRingHom (ZMod 11)) ≠ 0 :=
      ((monic_scaledDArcaisPoly sigmaOneZ_one r).map _).ne_zero
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    have hnat : ((scaledDArcaisPoly sigmaOneZ r).map (Int.castRingHom (ZMod 11))).natDegree =
      r := by
      rw [(monic_scaledDArcaisPoly sigmaOneZ_one r).natDegree_map]
      exact natDegree_eq_of_degree_eq_some (degree_scaledDArcaisPoly sigmaOneZ_one r)
    lia
  · have hr6 : 6 ≤ r := by lia
    interval_cases r
    · rw [map_zmod11_scaledDArcaisPoly_six]
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
      simp only [← C_ofNat, ← C_1]
      exact not_dvd_mul4_of_natDegree_le_five hq_irr hdeg_eq 1 5 10 (X ^ 2 + C 6 * X + C 2)
        2 (by decide) (by decide) (by compute_degree!)
    · rw [map_zmod11_scaledDArcaisPoly_seven]
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_ofNat]
      simp only [← C_ofNat]
      exact not_dvd_mul5_of_natDegree_le_five hq_irr hdeg_eq 2 3 8 9 (X ^ 2 + C 8 * X + C 6)
        2 (by decide) (by decide) (by compute_degree!)
    · rw [map_zmod11_scaledDArcaisPoly_eight]
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
      simp only [← C_ofNat, ← C_1]
      exact not_dvd_mul5_of_natDegree_le_five hq_irr hdeg_eq 1 5 8 10
        (X ^ 3 + C 9 * X ^ 2 + C 7 * X + C 2) 3 (by decide) (by decide) (by compute_degree!)
    · rw [map_zmod11_scaledDArcaisPoly_nine]
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_ofNat]
      simp only [← C_ofNat]
      exact not_dvd_mul4_of_natDegree_le_five hq_irr hdeg_eq 7 8 10
        (X ^ 5 + X ^ 4 + C 10 * X ^ 3 + C 9 * X ^ 2 + C 10) 5 (by decide) (by decide)
        (by compute_degree!)
    · rw [map_zmod11_scaledDArcaisPoly_ten]
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_ofNat]
      rw [hq_irr.prime.dvd_mul]
      set R10 : (ZMod 11)[X] := X ^ 7 + 5 * X ^ 6 + 10 * X ^ 5 + 6 * X ^ 3 + 10 * X ^ 2 + X + 5
      rintro (hdvdL | hdvdR)
      · exact not_dvd_of_splits_of_irreducible_natDegree_ne_one
          ((monic_X.mul (monic_X_sub_C _)).mul (monic_X_sub_C _)).ne_zero
          ((Splits.X.mul (Splits.X_sub_C _)).mul (Splits.X_sub_C _)) hq_irr (by lia) hdvdL
      · obtain ⟨S, hS⟩ := hdvdR
        have hR10_deg : R10.natDegree = 7 := by dsimp only [R10]; compute_degree!
        have hR10_ne : R10 ≠ 0 := fun h ↦ by simp [h] at hR10_deg
        have hS_ne : S ≠ 0 := right_ne_zero_of_mul (hS ▸ hR10_ne)
        have hmul_deg := Polynomial.natDegree_mul hq_irr.ne_zero hS_ne
        rw [← hS, hR10_deg, hdeg_eq] at hmul_deg
        have hS_deg1 : S.natDegree = 1 := by lia
        obtain ⟨x, hx⟩ := (Splits.of_natDegree_eq_one hS_deg1).exists_eval_eq_zero
          (by rw [degree_eq_natDegree hS_ne, hS_deg1]; decide)
        have hRx0 : R10.eval x = 0 := by rw [hS, eval_mul, hx, mul_zero]
        exact zmod11_R10_ne_zero x (by
          simpa only [R10, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] using hRx0)

/-- Joint satisfiability and non-vanishing witness for Żmija's cyclotomic non-root theorem:
$g = \sigma$ satisfies $g(1) = 1$, integer-valuedness of $P_k^\sigma$ on $\mathbb{Z}$, and all
three local conditions modulo $5$, $7$, and $11$, with $P_n^\sigma(\zeta_3) \neq 0$ for all
$n \in \mathbb{N}$. -/
theorem nonvacuity_thm1_2_sigmaOneZ :
    sigmaOneZ 1 = 1 ∧
      (∀ k : ℕ, ∀ x : ℤ, ∃ y : ℤ, (dArcaisPoly sigmaOneZ k).eval (x : ℚ) = (y : ℚ)) ∧
      ZmijaLocalModFive sigmaOneZ ∧ ZmijaLocalModSeven sigmaOneZ ∧
      ZmijaLocalModEleven sigmaOneZ ∧ 3 ≤ 3 ∧
      IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 ∧
      ∀ n : ℕ, aeval (Complex.exp (2 * Real.pi * Complex.I / 3))
        (dArcaisPoly sigmaOneZ n) ≠ 0 := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 3)) 3 := by
    simpa using Complex.isPrimitiveRoot_exp 3 (by decide)
  exact ⟨sigmaOneZ_one, intValued_dArcaisPoly_sigmaOneZ, zmijaLocalModFive_sigmaOneZ,
    zmijaLocalModSeven_sigmaOneZ, zmijaLocalModEleven_sigmaOneZ, by decide, hζ, fun n ↦
      dArcaisPoly_aeval_zeta_ne_zero_of_zmija sigmaOneZ_one intValued_dArcaisPoly_sigmaOneZ
        zmijaLocalModFive_sigmaOneZ zmijaLocalModSeven_sigmaOneZ zmijaLocalModEleven_sigmaOneZ
        (by decide) hζ⟩

/-- Joint satisfiability and non-vanishing witness for Theorem 1.3(1) at $m = 5$,
$\alpha = \zeta_5 + 1$, and $g = \sigma$. -/
theorem nonvacuity_thm1_3_item1_m5 :
    sigmaOneZ 1 = 1 ∧ 3 ≤ 5 ∧
      IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 5)) 5 ∧
      (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ 5) ∧
      Complex.exp (2 * Real.pi * Complex.I / 5) + 1 ∈
        Algebra.adjoin ℤ ({Complex.exp (2 * Real.pi * Complex.I / 5)} : Set ℂ) ∧
      ∀ n : ℕ, aeval (Complex.exp (2 * Real.pi * Complex.I / 5) +
          2 * (Complex.exp (2 * Real.pi * Complex.I / 5) + 1))
        (dArcaisPoly sigmaOneZ n) ≠ 0 := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 5)) 5 := by
    simpa using Complex.isPrimitiveRoot_exp 5 (by decide)
  have hα : Complex.exp (2 * Real.pi * Complex.I / 5) + 1 ∈
      Algebra.adjoin ℤ ({Complex.exp (2 * Real.pi * Complex.I / 5)} : Set ℂ) :=
    add_mem (Algebra.self_mem_adjoin_singleton ℤ _) (one_mem _)
  exact ⟨sigmaOneZ_one, by decide, hζ, ⟨5, by decide, by decide, dvd_rfl⟩, hα, fun n ↦
    dArcaisPoly_aeval_zeta_add_two_mul_ne_zero sigmaOneZ_one (by decide) hζ
      ⟨5, by decide, by decide, dvd_rfl⟩ hα⟩

/-- Joint satisfiability and non-vanishing witness for Theorem 1.3(2) at $m = 8$,
$\alpha = \zeta_8 + 1$, and $g = \sigma$. -/
theorem nonvacuity_thm1_3_item2_m8 :
    sigmaOneZ 1 = 1 ∧ 3 ≤ 8 ∧
      IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 8)) 8 ∧
      ((∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ 8) ∨ 4 ∣ 8) ∧
      (sigmaOneZ 3 ≡ 0 [ZMOD 3] ∨ sigmaOneZ 3 ≡ 1 [ZMOD 3]) ∧
      Complex.exp (2 * Real.pi * Complex.I / 8) + 1 ∈
        Algebra.adjoin ℤ ({Complex.exp (2 * Real.pi * Complex.I / 8)} : Set ℂ) ∧
      ∀ n : ℕ, aeval (Complex.exp (2 * Real.pi * Complex.I / 8) +
          3 * (Complex.exp (2 * Real.pi * Complex.I / 8) + 1))
        (dArcaisPoly sigmaOneZ n) ≠ 0 := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 8)) 8 := by
    simpa using Complex.isPrimitiveRoot_exp 8 (by decide)
  have hg3 : sigmaOneZ 3 ≡ 0 [ZMOD 3] ∨ sigmaOneZ 3 ≡ 1 [ZMOD 3] :=
    Or.inr (sigmaOneZ_prime_modEq_one Nat.prime_three)
  have hα : Complex.exp (2 * Real.pi * Complex.I / 8) + 1 ∈
      Algebra.adjoin ℤ ({Complex.exp (2 * Real.pi * Complex.I / 8)} : Set ℂ) :=
    add_mem (Algebra.self_mem_adjoin_singleton ℤ _) (one_mem _)
  exact ⟨sigmaOneZ_one, by decide, hζ, Or.inr (by decide), hg3, hα, fun n ↦
    dArcaisPoly_aeval_zeta_add_three_mul_ne_zero sigmaOneZ_one (by decide) hζ
      (Or.inr (by decide)) hg3 hα⟩

/-- Joint satisfiability and non-vanishing witness for $a\zeta_m + b$ with odd-prime-divisible $m$
and odd $a$ ($m = 5$, $a = 3$, $b = -2$, $g = \sigma$). -/
theorem nonvacuity_thm1_5_item1_m5 :
    sigmaOneZ 1 = 1 ∧ 3 ≤ 5 ∧
      IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 5)) 5 ∧
      (∃ p : ℕ, p.Prime ∧ Odd p ∧ p ∣ 5) ∧ ¬ (2 : ℤ) ∣ 3 ∧
      ∀ n : ℕ, aeval (((3 : ℤ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 5) + ((-2 : ℤ) : ℂ))
        (dArcaisPoly sigmaOneZ n) ≠ 0 := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 5)) 5 := by
    simpa using Complex.isPrimitiveRoot_exp 5 (by decide)
  exact ⟨sigmaOneZ_one, by decide, hζ, ⟨5, by decide, by decide, dvd_rfl⟩,
    by decide, fun n ↦ dArcaisPoly_aeval_mul_zeta_add_ne_zero_of_odd_prime_dvd
      sigmaOneZ_one (by decide) hζ ⟨5, by decide, by decide, dvd_rfl⟩
      (by decide)⟩
/-- Joint satisfiability and non-vanishing witness for $a\zeta_m + b$ with $4 \mid m$ and
$3 \nmid a$ ($m = 8$, $a = 2$, $b = 1$, $g = \sigma$). -/
theorem nonvacuity_thm1_5_item2_m8 :
    sigmaOneZ 1 = 1 ∧ 3 ≤ 8 ∧
      IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 8)) 8 ∧
      ((∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ 8) ∨ 4 ∣ 8) ∧ ¬ (3 : ℤ) ∣ 2 ∧
      (sigmaOneZ 3 ≡ 0 [ZMOD 3] ∨
        sigmaOneZ 3 ≡ 1 [ZMOD 3]) ∧
      ∀ n : ℕ, aeval (((2 : ℤ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I / 8) + ((1 : ℤ) : ℂ))
        (dArcaisPoly sigmaOneZ n) ≠ 0 := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / 8)) 8 := by
    simpa using Complex.isPrimitiveRoot_exp 8 (by decide)
  have hg3 : sigmaOneZ 3 ≡ 0 [ZMOD 3] ∨
      sigmaOneZ 3 ≡ 1 [ZMOD 3] :=
    Or.inr (sigmaOneZ_prime_modEq_one Nat.prime_three)
  exact ⟨sigmaOneZ_one, by decide, hζ, Or.inr (by decide), by decide, hg3,
    fun n ↦ dArcaisPoly_aeval_mul_zeta_add_ne_zero_of_prime_gt_three_or_four_dvd
      sigmaOneZ_one (by decide) hζ (Or.inr (by decide)) (by decide) hg3⟩
/-- Joint satisfiability and non-vanishing witness for $a\omega_D + b$ with squarefree
$D \equiv 5 \pmod 8$ and odd $a$ ($D = 5$, $a = 3$, $b = -1$, $g = \sigma$). -/
theorem nonvacuity_thm1_5_item3_D5 :
    sigmaOneZ 1 = 1 ∧ Squarefree (5 : ℤ) ∧ (5 : ℤ) ≡ 5 [ZMOD 8] ∧
      ¬ (2 : ℤ) ∣ 3 ∧
      ∀ n : ℕ, aeval (((3 : ℤ) : ℂ) * quadraticOmega 5 + ((-1 : ℤ) : ℂ))
        (dArcaisPoly sigmaOneZ n) ≠ 0 := by
  have hsf5 := Int.squarefree_natCast.mpr (Irreducible.squarefree (by decide : Nat.Prime 5))
  exact ⟨sigmaOneZ_one, hsf5, Int.ModEq.refl 5, by decide, fun n ↦
    dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_mod_eight_eq_five
      sigmaOneZ_one hsf5 (Int.ModEq.refl 5) (by decide)⟩
/-- Joint satisfiability and non-vanishing witness for $a\omega_D + b$ with squarefree
$D \equiv 2 \pmod 3$ and $3 \nmid a$ ($D = 2$, $a = 2$, $b = -1$, $g = \sigma$). -/
theorem nonvacuity_thm1_5_item4_D2 :
    sigmaOneZ 1 = 1 ∧ Squarefree (2 : ℤ) ∧ (2 : ℤ) ≡ 2 [ZMOD 3] ∧
      ¬ (3 : ℤ) ∣ 2 ∧
      (sigmaOneZ 3 ≡ 0 [ZMOD 3] ∨
        sigmaOneZ 3 ≡ 1 [ZMOD 3]) ∧
      ∀ n : ℕ, aeval (((2 : ℤ) : ℂ) * quadraticOmega 2 + ((-1 : ℤ) : ℂ))
        (dArcaisPoly sigmaOneZ n) ≠ 0 := by
  have hsf2 := Int.squarefree_natCast.mpr (Irreducible.squarefree Nat.prime_two)
  have hg3 : sigmaOneZ 3 ≡ 0 [ZMOD 3] ∨
      sigmaOneZ 3 ≡ 1 [ZMOD 3] :=
    Or.inr (sigmaOneZ_prime_modEq_one Nat.prime_three)
  exact ⟨sigmaOneZ_one, hsf2, Int.ModEq.refl 2, by decide, hg3, fun n ↦
    dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_mod_three_eq_two
      sigmaOneZ_one hsf2 (Int.ModEq.refl 2) (by decide) hg3⟩
/-- Joint satisfiability and non-vanishing witness for $a\omega_D + b$ at an unramified prime with
$g(p) \equiv 0 \pmod p$ ($p = 5$, $D = 2$, $a = 3$, $b = 1$, $n = 6$, $g = \mathrm{id}$). -/
theorem nonvacuity_thm1_6_item1_p5_D2 :
    (Nat.cast 1 : ℤ) = 1 ∧ (2 : ℤ) ≠ 0 ∧ (2 : ℤ) ≠ 1 ∧ Squarefree (2 : ℤ) ∧ Nat.Prime 5 ∧
      (Nat.cast 5 : ℤ) ≡ 0 [ZMOD 5] ∧ ¬ (5 : ℤ) ∣ 2 * 3 * 2 ∧
      (6 ≡ 0 [MOD 5] ∨ 6 ≡ 1 [MOD 5]) ∧
      aeval (((3 : ℤ) : ℂ) * quadraticOmega 2 + ((1 : ℤ) : ℂ))
        (dArcaisPoly Nat.cast 6) ≠ 0 := by
  have hsf2 := Int.squarefree_natCast.mpr (Irreducible.squarefree Nat.prime_two)
  exact ⟨rfl, by decide, by decide, hsf2, by decide, by decide, by decide, Or.inr (by decide),
    dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_modEq_zero rfl (by decide) (by decide)
      hsf2 (by decide : Nat.Prime 5) (by decide) (by decide) (Or.inr (by decide))⟩
/-- Joint satisfiability and non-vanishing witness for $a\omega_D + b$ at an inert prime with
$g(p) \equiv 1 \pmod p$ ($p = 5$, $D = 2$, $a = 3$, $b = 1$, $n = 6$, $g = \sigma$). -/
theorem nonvacuity_thm1_6_item2_p5_D2 :
    sigmaOneZ 1 = 1 ∧ (2 : ℤ) ≠ 0 ∧ (2 : ℤ) ≠ 1 ∧ Squarefree (2 : ℤ) ∧
      sigmaOneZ 5 ≡ 1 [ZMOD 5] ∧ @legendreSym 5 ⟨by decide⟩ 2 = -1 ∧
      ¬ (5 : ℤ) ∣ 3 ∧ (6 ≡ 0 [MOD 5] ∨ 6 ≡ 1 [MOD 5]) ∧
      aeval (((3 : ℤ) : ℂ) * quadraticOmega 2 + ((1 : ℤ) : ℂ))
        (dArcaisPoly sigmaOneZ 6) ≠ 0 := by
  have hleg5 : @legendreSym 5 ⟨by decide⟩ 2 = -1 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsf2 := Int.squarefree_natCast.mpr (Irreducible.squarefree Nat.prime_two)
  have hg5 := sigmaOneZ_prime_modEq_one (by decide : Nat.Prime 5)
  exact ⟨sigmaOneZ_one, by decide, by decide, hsf2, hg5, hleg5, by decide,
    Or.inr (by decide),
    dArcaisPoly_aeval_mul_quadraticOmega_add_ne_zero_of_legendreSym_eq_neg_one
      sigmaOneZ_one (by decide) (by decide) hsf2 hg5 hleg5 (by decide)
      (Or.inr (by decide))⟩

end Papers.arxiv_2511_16276
