module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Abuhlail, A. Alfaraj, "Lower Separation
   Axioms for X-top Lattices", arXiv:2510.22355 (v1, 2025-10-25),
   https://arxiv.org/abs/2510.22355. Original paper copyright (c) 2025 J. Abuhlail, A. Alfaraj,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensor is implied.
   See README.md. -/

public import Papers.arxiv_2510_22355.Examples.AlarconAndersonDefs

/-!
# Prime Spectra and Krull Dimensions of Alarcón–Anderson Semirings

This module formalizes the maximal ideal, local semiring structure, complete prime-spectrum and
Krull-dimension classification (Theorem 24 of Alarcón and Anderson, 1994), `ω`-cardinality formulas,
and the `(n, i) = (6, 2)` composite prime-power counterexample for `AlarconAnderson n i` (`B(n, i)`)
in Section 3 of J. Abuhlail and A. Alfaraj, *"Lower Separation Axioms for X-top Lattices"*,
`arXiv:2510.22355v1`, under standard Lean axioms:

1. **Maximal ideal and local semiring structure**:
   `AlarconAnderson.maxIdeal` (`{0, 2, ..., n - 1}`), `AlarconAnderson.maxIdeal_isMaximal`, and
   `AlarconAnderson.isLocalRing` for `2 ≤ i < n`.
2. **Complete prime-spectrum and Krull-dimension classification**:
   `AlarconAnderson.isPrime_iff` and its specializations to `i = 0`, `(n, i) = (2, 1)`, `i = 1`
   (`3 ≤ n`), `i = n - 1` (`3 ≤ n`), and interior parameters `2 ≤ i ≤ n - 2` (`4 ≤ n`), together
   with `ringKrullDim` formulas across all cases.
3. **Prime-spectrum cardinalities via `ω` and `(6, 2)` counterexample**:
   `AlarconAnderson.card_primeSpectrum_of_zero`, `AlarconAnderson.card_nonzeroPrimes_of_one`,
   `AlarconAnderson.card_primeSpectrum_of_sub_one`, `AlarconAnderson.card_middlePrimes_interior`,
   `AlarconAnderson.card_nonzeroPrimes_interior`, and `AlarconAnderson.counterexample_six_two`.

## Main declarations

- `Papers.«arxiv-2510.22355».AlarconAnderson.maxIdeal`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.maxIdeal_isMaximal`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.isLocalRing`.
- `Papers.«arxiv-2510.22355».AlarconAnderson.isPrime_iff`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.ringKrullDim_eq_zero_of_zero`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.ringKrullDim_eq_zero_of_two_one`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.ringKrullDim_eq_one_of_one`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.ringKrullDim_eq_one_of_sub_one`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.ringKrullDim_eq_two`.
- `Papers.«arxiv-2510.22355».AlarconAnderson.card_nonzeroPrimes_of_one`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.card_middlePrimes_interior`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.card_nonzeroPrimes_interior`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.counterexample_six_two`.

## Source correspondence

- `AA1Paper25October2025.tex` (`arXiv:2510.22355v1`, Section 3,
  lines 2352--2382, 2405--2419):
  - Theorem 3.27 (citing Theorem 24 of Alarcón–Anderson, 1994, lines 2352--2376):
    `AlarconAnderson.maxIdeal`,
    `AlarconAnderson.isPrime_iff`, `AlarconAnderson.ringKrullDim_eq_zero_of_zero_or_two_one`,
    `AlarconAnderson.ringKrullDim_eq_one_of_one`, `AlarconAnderson.ringKrullDim_eq_one_of_sub_one`,
    `AlarconAnderson.ringKrullDim_eq_two`.
  - Cardinality formulas via `ω` and `(6, 2)` prime-power check (lines 2378--2381, 2405--2419):
    `AlarconAnderson.card_nonzeroPrimes_of_one`, `AlarconAnderson.card_nonzeroPrimes_interior`,
    `AlarconAnderson.counterexample_six_two`.

## Formalization notes

- In `arXiv:2510.22355v1` (line 2353), the hypothesis reads `1 ≤ i ≤ n - 1`, although item (1)
  explicitly includes `i = 0`; the intended range is `0 ≤ i ≤ n - 1` (`i < n`).
- In `arXiv:2510.22355v1` (lines 2415--2418), the final example asserts that whenever `n - i` is
  not prime (with `4 ≤ n` and `2 ≤ i ≤ n - 2`), `2 ≤ ω(n - i)`. When `n - i` is a composite prime
  power such as `(n, i) = (6, 2)` (`n - i = 4 = 2 ^ 2`), `n - i` is not prime yet `ω(4) = 1` and
  `Spec(B(6, 2)) \ {0}` has cardinality `2` (`AlarconAnderson.counterexample_six_two`).
-/

public section

namespace Papers.arxiv_2510_22355

open scoped ArithmeticFunction.omega

namespace AlarconAnderson

/-! ### 1. Maximal Ideal and Local Semiring Structure -/

/-- The maximal ideal `{0, 2, 3, ..., n - 1}` of `AlarconAnderson n i` for `2 ≤ i < n`. -/
def maxIdeal (n i : ℕ) [Fact (2 ≤ n)] [Fact (i < n)] :
    Ideal (AlarconAnderson n i) :=
  (IsLocalRing.maximalIdeal ℕ).map (Nat.castRingHom (AlarconAnderson n i))

theorem maxIdeal_def (n i : ℕ) [Fact (2 ≤ n)] [Fact (i < n)] :
    maxIdeal n i = (IsLocalRing.maximalIdeal ℕ).map (Nat.castRingHom (AlarconAnderson n i)) := by
  rfl

section MaxIdeal

variable (n i : ℕ) [hn : Fact (2 ≤ n)] [hi : Fact (i < n)] [hi2 : Fact (2 ≤ i)]

/-- Pulling `maxIdeal n i` back along `Nat.cast` recovers `IsLocalRing.maximalIdeal ℕ`. -/
theorem comap_maxIdeal :
    (maxIdeal n i).comap (Nat.castRingHom (AlarconAnderson n i)) =
      IsLocalRing.maximalIdeal ℕ :=
  comap_map_natCast_eq_self n i ((isSaturated_maximalIdeal_iff hi.out).mpr hi2.out)

@[simp]
theorem mem_maxIdeal_iff {x : AlarconAnderson n i} : x ∈ maxIdeal n i ↔ x ≠ 1 := by
  obtain ⟨k, rfl⟩ := natCast_surjective n i x
  have hmem : (k : AlarconAnderson n i) ∈ maxIdeal n i ↔ k ∈ IsLocalRing.maximalIdeal ℕ := by
    rw [← comap_maxIdeal n i]
    rfl
  rw [hmem, Nat.mem_maximalIdeal_iff, ne_eq, ne_eq, not_iff_not]
  refine ⟨fun hk1 ↦ by rw [hk1, Nat.cast_one], fun hk1 ↦ ?_⟩
  rcases equivB_iff.mp ((natCast_eq_natCast_iff n i).mp (hk1.trans Nat.cast_one.symm)) with
    ⟨_, _, h⟩ | ⟨hk, _, _⟩
  · exact h
  · have := hi2.out; omega

/-- Underlying carrier of `maxIdeal n i` as elements with residue different from `1`. -/
theorem maxIdeal_coe_val :
    (maxIdeal n i : Set (AlarconAnderson n i)) = {x | x.val.1 ≠ 1} := by
  ext x
  rw [SetLike.mem_coe, mem_maxIdeal_iff, Set.mem_ofPred_eq]
  refine not_congr ⟨fun hx ↦ by rw [hx, val_one], fun hx ↦ ?_⟩
  exact AlarconAnderson.ext <| Fin.ext <| by simp [hx]

/-- `maxIdeal n i` is a maximal ideal for `2 ≤ i < n`. -/
instance maxIdeal_isMaximal : (maxIdeal n i).IsMaximal := by
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective (Nat.castRingHom (AlarconAnderson n i))
      (natCastRingHom_surjective n i) (IsLocalRing.maximalIdeal.isMaximal ℕ) with htop | hmax
  · exfalso
    have h1 : (1 : AlarconAnderson n i) ∈ maxIdeal n i := by
      rw [maxIdeal_def, htop]
      exact Submodule.mem_top
    exact ((mem_maxIdeal_iff n i).mp h1) rfl
  · exact hmax

/-- `AlarconAnderson n i` is a local semiring whenever `2 ≤ i < n`. -/
instance isLocalRing : IsLocalRing (AlarconAnderson n i) :=
  IsLocalRing.of_isUnit_or_isUnit_of_isUnit_add fun a b hab ↦ by
    by_contra! hnot
    have ha : a ∈ maxIdeal n i :=
      (mem_maxIdeal_iff n i).mpr fun ha1 ↦ hnot.1 (ha1 ▸ isUnit_one)
    have hb : b ∈ maxIdeal n i :=
      (mem_maxIdeal_iff n i).mpr fun hb1 ↦ hnot.2 (hb1 ▸ isUnit_one)
    exact (maxIdeal_isMaximal n i).ne_top
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.add_mem _ ha hb) hab)

end MaxIdeal

/-! ### 2. Classification of Prime Ideals and Krull Dimension -/

section SpectrumClassification

variable (n i : ℕ) [hn : Fact (2 ≤ n)] [hi : Fact (i < n)]

/-- For a prime `p ∣ n - i`, the principal ideal `(p)` in `AlarconAnderson n i` is prime. -/
theorem span_natCast_isPrime {p : ℕ} (hp : p.Prime) (hdvd : p ∣ n - i) :
    (Ideal.span ({(p : AlarconAnderson n i)} : Set (AlarconAnderson n i))).IsPrime := by
  have hsat := (isSaturated_span_singleton_prime_iff (n := n) (i := i) hp).mpr hdvd
  have hp_prime : (Ideal.span ({p} : Set ℕ)).IsPrime :=
    (Ideal.span_singleton_prime hp.ne_zero).mpr (Nat.prime_iff.mp hp)
  simpa [Ideal.map_span] using isPrime_map_natCast n i hp_prime hsat

/-- Pulling `(p)` in `AlarconAnderson n i` back along `Nat.cast` recovers `(p)` in `ℕ` when
`p ∣ n - i`. -/
theorem comap_span_natCast {p : ℕ} (hp : p.Prime) (hdvd : p ∣ n - i) :
    (Ideal.span ({(p : AlarconAnderson n i)} : Set (AlarconAnderson n i))).comap
        (Nat.castRingHom (AlarconAnderson n i)) = Ideal.span ({p} : Set ℕ) := by
  have hsat := (isSaturated_span_singleton_prime_iff (n := n) (i := i) hp).mpr hdvd
  have hmap : (Ideal.span ({p} : Set ℕ)).map (Nat.castRingHom (AlarconAnderson n i)) =
      Ideal.span {(p : AlarconAnderson n i)} := by
    simp [Ideal.map_span]
  rw [← hmap]
  exact comap_map_natCast_eq_self n i hsat

/-- Distinct prime divisors `p, q` of `n - i` generate incomparable principal prime ideals in
`AlarconAnderson n i`. -/
theorem span_natCast_le_iff {p q : ℕ} (hp : p.Prime) (hp_dvd : p ∣ n - i)
    (hq : q.Prime) (hq_dvd : q ∣ n - i) :
    Ideal.span ({(p : AlarconAnderson n i)} : Set (AlarconAnderson n i)) ≤
      Ideal.span {(q : AlarconAnderson n i)} ↔ p = q := by
  constructor
  · intro hle
    have hcomap := Ideal.comap_mono (f := Nat.castRingHom (AlarconAnderson n i)) hle
    rw [comap_span_natCast n i hp hp_dvd, comap_span_natCast n i hq hq_dvd] at hcomap
    have hqdvd : q ∣ p := Ideal.mem_span_singleton.mp (hcomap (Ideal.subset_span rfl))
    exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqdvd).symm
  · rintro rfl
    exact le_rfl

/-- When `1 ≤ i` and `p` is a prime divisor of `n - i`, `(p) ≠ ⊥` in `AlarconAnderson n i`. -/
theorem span_natCast_ne_bot {p : ℕ} (hi1 : 1 ≤ i) (hp : p.Prime) (hdvd : p ∣ n - i) :
    Ideal.span ({(p : AlarconAnderson n i)} : Set (AlarconAnderson n i)) ≠ ⊥ := by
  intro heq
  have hcomap := congrArg (Ideal.comap (Nat.castRingHom (AlarconAnderson n i))) heq
  rw [comap_span_natCast n i hp hdvd] at hcomap
  have hbot : (⊥ : Ideal (AlarconAnderson n i)).comap (Nat.castRingHom (AlarconAnderson n i)) = ⊥ :=
    by
      rw [← Ideal.map_bot (f := Nat.castRingHom (AlarconAnderson n i))]
      exact comap_map_natCast_eq_self n i ((isSaturated_bot_iff hn.out).mpr hi1)
  rw [hbot] at hcomap
  exact hp.ne_zero (Ideal.span_singleton_eq_bot.mp hcomap)

/-- When `2 ≤ i` and `p` is a prime divisor of `n - i`, `(p) < maxIdeal n i` in
`AlarconAnderson n i`. -/
theorem span_natCast_lt_maxIdeal {p : ℕ} [Fact (2 ≤ i)]
    (hp : p.Prime) (hdvd : p ∣ n - i) :
    Ideal.span ({(p : AlarconAnderson n i)} : Set (AlarconAnderson n i)) < maxIdeal n i := by
  rw [← (Ideal.orderEmbeddingOfSurjective _ (natCastRingHom_surjective n i)).lt_iff_lt]
  change (Ideal.span {(p : AlarconAnderson n i)}).comap
      (Nat.castRingHom (AlarconAnderson n i)) <
    (maxIdeal n i).comap (Nat.castRingHom (AlarconAnderson n i))
  rw [comap_span_natCast n i hp hdvd, comap_maxIdeal n i]
  refine lt_of_le_of_ne
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Nat.mem_maximalIdeal_iff.mpr hp.ne_one))) ?_
  intro heq
  by_cases hp2 : p = 2
  · subst hp2
    have h3 : (3 : ℕ) ∈ Ideal.span ({2} : Set ℕ) :=
      heq ▸ (Nat.mem_maximalIdeal_iff.mpr (by decide))
    rw [Ideal.mem_span_singleton] at h3
    omega
  · have h2 : (2 : ℕ) ∈ Ideal.span ({p} : Set ℕ) :=
      heq ▸ (Nat.mem_maximalIdeal_iff.mpr (by decide))
    rw [Ideal.mem_span_singleton] at h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)

/-- When `3 ≤ n` and `2 ≤ i`, `⊥ < maxIdeal n i` in `AlarconAnderson n i`. -/
theorem bot_lt_maxIdeal (hn3 : 3 ≤ n) [Fact (2 ≤ i)] :
    (⊥ : Ideal (AlarconAnderson n i)) < maxIdeal n i := by
  rw [bot_lt_iff_ne_bot]
  intro hbot
  have h2val : ((2 : AlarconAnderson n i).val : ℕ) = 2 := by
    rw [← Nat.cast_ofNat, val_natCast, reduceB_of_lt (by omega)]
  have h2mem : (2 : AlarconAnderson n i) ∈ maxIdeal n i := by
    rw [mem_maxIdeal_iff]
    intro h21
    have hval := congrArg (fun x : AlarconAnderson n i ↦ (x.val : ℕ)) h21
    rw [h2val, val_one] at hval
    omega
  rw [hbot, Submodule.mem_bot] at h2mem
  have hval := congrArg (fun x : AlarconAnderson n i ↦ (x.val : ℕ)) h2mem
  rw [h2val, val_zero] at hval
  omega

/-- Complete classification of prime ideals of `AlarconAnderson n i` for `2 ≤ n` and `i < n`. -/
theorem isPrime_iff (P : Ideal (AlarconAnderson n i)) :
    P.IsPrime ↔
      (1 ≤ i ∧ P = ⊥) ∨
      (2 ≤ i ∧ P = maxIdeal n i) ∨
      (∃ p : ℕ, p.Prime ∧ p ∣ n - i ∧ P = Ideal.span {(p : AlarconAnderson n i)}) := by
  constructor
  · intro hP
    let Q := primeSpectrumOrderIso n i ⟨P, hP⟩
    have hQ : Q.1.asIdeal = P.comap (Nat.castRingHom (AlarconAnderson n i)) :=
      primeSpectrumOrderIso_apply_asIdeal n i ⟨P, hP⟩
    have hPQ : P = Q.1.asIdeal.map (Nat.castRingHom (AlarconAnderson n i)) := by
      rw [hQ]
      exact (Ideal.map_comap_of_surjective _ (natCastRingHom_surjective n i) P).symm
    rcases Ideal.isPrime_nat_iff.mp Q.1.isPrime with hbot | hmax | ⟨p, hp, hspan⟩
    · left
      refine ⟨(isSaturated_bot_iff hn.out).mp (hbot ▸ Q.2), ?_⟩
      rw [hPQ, hbot, Ideal.map_bot]
    · right; left
      have hi2 : 2 ≤ i := (isSaturated_maximalIdeal_iff hi.out).mp (hmax ▸ Q.2)
      refine ⟨hi2, ?_⟩
      rw [hPQ, hmax, ← maxIdeal_def]
    · right; right
      have hdvd : p ∣ n - i := (isSaturated_span_singleton_prime_iff hp).mp (hspan ▸ Q.2)
      refine ⟨p, hp, hdvd, ?_⟩
      rw [hPQ, hspan, Ideal.map_span, Set.image_singleton, Nat.coe_castRingHom]
  · rintro (⟨hi1, rfl⟩ | ⟨hi2, rfl⟩ | ⟨p, hp, hdvd, rfl⟩)
    · have : Fact (1 ≤ i) := ⟨hi1⟩
      exact Ideal.isPrime_bot
    · have : Fact (2 ≤ i) := ⟨hi2⟩
      exact (maxIdeal_isMaximal n i).isPrime
    · exact span_natCast_isPrime n i hp hdvd

private lemma mem_sub_primeFactors_iff {a b p : ℕ} (hab : b < a) :
    p ∈ (a - b).primeFactors ↔ p.Prime ∧ p ∣ a - b :=
  Nat.mem_primeFactors_of_ne_zero (Nat.sub_ne_zero_of_lt hab)

/-- Prime ideal characterization when `i = 0`. -/
theorem isPrime_iff_of_zero (hi0 : i = 0) (P : Ideal (AlarconAnderson n i)) :
    P.IsPrime ↔ ∃ p ∈ n.primeFactors, P = Ideal.span {(p : AlarconAnderson n i)} := by
  rw [isPrime_iff]
  subst hi0
  have hne : n ≠ 0 := by have := hn.out; omega
  simp [Nat.mem_primeFactors_of_ne_zero hne, and_assoc]

/-- Exact prime spectrum set when `i = 0`: `{p B(n, 0) | p ∈ n.primeFactors}`. -/
theorem range_asIdeal_of_zero (hi0 : i = 0) :
    Set.range (PrimeSpectrum.asIdeal : PrimeSpectrum (AlarconAnderson n i) → Ideal _) =
      {P | ∃ p ∈ n.primeFactors, P = Ideal.span {(p : AlarconAnderson n i)}} := by
  rw [PrimeSpectrum.range_asIdeal]
  ext P
  exact isPrime_iff_of_zero n i hi0 P

/-- Krull dimension of `B(n, 0)` is `0`. -/
theorem ringKrullDim_eq_zero_of_zero (hi0 : i = 0) :
    ringKrullDim (AlarconAnderson n i) = 0 := by
  subst hi0
  have hle : Ring.KrullDimLE 0 (AlarconAnderson n 0) := by
    rw [Ring.krullDimLE_iff, Nat.cast_zero, ringKrullDim,
      Order.krullDim_nonpos_iff_forall_isMax]
    intro P Q hPQ
    obtain ⟨p, hp, hPp⟩ := (isPrime_iff_of_zero n 0 rfl P.asIdeal).mp P.isPrime
    obtain ⟨q, hq, hQq⟩ := (isPrime_iff_of_zero n 0 rfl Q.asIdeal).mp Q.isPrime
    have hp' := (mem_sub_primeFactors_iff hi.out).mp (by simpa using hp)
    have hq' := (mem_sub_primeFactors_iff hi.out).mp (by simpa using hq)
    have hle' : Ideal.span {(p : AlarconAnderson n 0)} ≤
        Ideal.span {(q : AlarconAnderson n 0)} := by
      simpa [← hPp, ← hQq] using hPQ
    have hpq : p = q := (span_natCast_le_iff n 0 hp'.1 hp'.2 hq'.1 hq'.2).mp hle'
    have hPeq : P = Q := PrimeSpectrum.ext (by rw [hPp, hQq, hpq])
    exact hPeq.ge
  exact le_antisymm (by simpa using Ring.krullDimLE_iff.mp hle) ringKrullDim_nonneg_of_nontrivial

/-- Prime ideal characterization for `n = 2` and `i = 1`: `{0}` is the unique prime ideal. -/
theorem isPrime_iff_of_two_one (hn2 : n = 2) (hi1 : i = 1) (P : Ideal (AlarconAnderson n i)) :
    P.IsPrime ↔ P = ⊥ := by
  rw [isPrime_iff]
  subst hn2; subst hi1
  constructor
  · rintro (⟨_, rfl⟩ | ⟨h2, _⟩ | ⟨p, hp, hdvd, _⟩)
    · rfl
    · omega
    · exfalso
      exact hp.not_dvd_one hdvd
  · intro h
    exact Or.inl ⟨le_rfl, h⟩

/-- Exact prime spectrum set for `n = 2` and `i = 1`: `{⊥}`. -/
theorem range_asIdeal_of_two_one (hn2 : n = 2) (hi1 : i = 1) :
    Set.range (PrimeSpectrum.asIdeal : PrimeSpectrum (AlarconAnderson n i) → Ideal _) = {⊥} := by
  rw [PrimeSpectrum.range_asIdeal]
  ext P
  exact isPrime_iff_of_two_one n i hn2 hi1 P

/-- Krull dimension of `B(2, 1)` is `0`. -/
theorem ringKrullDim_eq_zero_of_two_one (hn2 : n = 2) (hi1 : i = 1) :
    ringKrullDim (AlarconAnderson n i) = 0 := by
  have : Subsingleton (PrimeSpectrum (AlarconAnderson n i)) :=
    ⟨fun P Q ↦ PrimeSpectrum.ext <| by
      rw [(isPrime_iff_of_two_one n i hn2 hi1 P.asIdeal).mp P.isPrime,
        (isPrime_iff_of_two_one n i hn2 hi1 Q.asIdeal).mp Q.isPrime]⟩
  exact Order.krullDim_eq_zero

/-- Krull dimension of `B(n, i)` is `0` when `i = 0` or `(n = 2 ∧ i = 1)`. -/
theorem ringKrullDim_eq_zero_of_zero_or_two_one (h : i = 0 ∨ n = 2 ∧ i = 1) :
    ringKrullDim (AlarconAnderson n i) = 0 := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · exact ringKrullDim_eq_zero_of_zero n 0 rfl
  · exact ringKrullDim_eq_zero_of_two_one 2 1 rfl rfl

/-- Prime ideal characterization when `i = 1`: `{0} ∪ {p B(n, 1) | p ∈ (n - 1).primeFactors}`. -/
theorem isPrime_iff_of_one (hi1 : i = 1) (P : Ideal (AlarconAnderson n i)) :
    P.IsPrime ↔ P = ⊥ ∨ ∃ p ∈ (n - 1).primeFactors, P = Ideal.span {(p : AlarconAnderson n i)} := by
  rw [isPrime_iff]
  subst hi1
  have hne : n - 1 ≠ 0 := by have := hi.out; omega
  constructor
  · rintro (⟨_, rfl⟩ | ⟨h2, _⟩ | ⟨p, hp, hdvd, rfl⟩)
    · exact Or.inl rfl
    · omega
    · exact Or.inr ⟨p, (Nat.mem_primeFactors_of_ne_zero hne).mpr ⟨hp, hdvd⟩, rfl⟩
  · rintro (rfl | ⟨p, hp, rfl⟩)
    · exact Or.inl ⟨le_rfl, rfl⟩
    · have hp' := (Nat.mem_primeFactors_of_ne_zero hne).mp hp
      exact Or.inr (Or.inr ⟨p, hp'.1, hp'.2, rfl⟩)

/-- Exact prime spectrum set when `i = 1`: `{⊥} ∪ {p B(n, 1) | p ∈ (n - 1).primeFactors}`. -/
theorem range_asIdeal_of_one (hi1 : i = 1) :
    Set.range (PrimeSpectrum.asIdeal : PrimeSpectrum (AlarconAnderson n i) → Ideal _) =
      {⊥} ∪ {P | ∃ p ∈ (n - 1).primeFactors, P = Ideal.span {(p : AlarconAnderson n i)}} := by
  rw [PrimeSpectrum.range_asIdeal]
  ext P
  exact isPrime_iff_of_one n i hi1 P

/-- Krull dimension of `B(n, 1)` is `1` for `3 ≤ n`. -/
theorem ringKrullDim_eq_one_of_one (hn3 : 3 ≤ n) (hi1 : i = 1) :
    ringKrullDim (AlarconAnderson n i) = 1 := by
  have : Fact (1 ≤ i) := ⟨by omega⟩
  have hle : ringKrullDim (AlarconAnderson n i) ≤ 1 := by
    rw [← Nat.cast_one (R := WithBot ℕ∞), ← Ring.krullDimLE_iff,
      Ring.krullDimLE_one_iff_of_noZeroDivisors]
    intro P hPne hP
    rw [isPrime_iff_of_one n i hi1] at hP
    rcases hP with rfl | ⟨p, hp, rfl⟩
    · exact absurd rfl hPne
    · rw [mem_sub_primeFactors_iff (by omega : 1 < n)] at hp
      have hp_prime := span_natCast_isPrime n i hp.1 (hi1 ▸ hp.2)
      refine ⟨⟨hp_prime.ne_top, fun Q hPQ ↦ ?_⟩⟩
      by_contra hQtop
      obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q hQtop
      rcases (isPrime_iff_of_one n i hi1 M).mp hM.isPrime with rfl | ⟨q, hq, rfl⟩
      · exact not_lt_bot (hPQ.trans_le hQM)
      · rw [mem_sub_primeFactors_iff (by omega : 1 < n)] at hq
        have hle' : Ideal.span {(p : AlarconAnderson n i)} ≤
            Ideal.span {(q : AlarconAnderson n i)} :=
          (hPQ.trans_le hQM).le
        have hpq := (span_natCast_le_iff n i hp.1 (hi1 ▸ hp.2) hq.1 (hi1 ▸ hq.2)).mp hle'
        subst hpq
        exact hPQ.not_ge hQM
  have hge : (1 : WithBot ℕ∞) ≤ ringKrullDim (AlarconAnderson n i) := by
    rw [ringKrullDim, Order.one_le_krullDim_iff]
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (show n - 1 ≠ 1 by omega)
    have hdvd' : p ∣ n - i := hi1 ▸ hdvd
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ⟨Ideal.span {(p : AlarconAnderson n i)},
      span_natCast_isPrime n i hp hdvd'⟩, ?_⟩
    exact bot_lt_iff_ne_bot.mpr (span_natCast_ne_bot n i (by omega) hp hdvd')
  exact le_antisymm hle hge

/-- Prime ideal characterization for `3 ≤ n` and `i = n - 1`: `{0, m_n}`. -/
theorem isPrime_iff_of_sub_one (hn3 : 3 ≤ n) (hin : i = n - 1) (P : Ideal (AlarconAnderson n i)) :
    P.IsPrime ↔ P = ⊥ ∨ P = maxIdeal n i := by
  rw [isPrime_iff]
  have hi2 : 2 ≤ i := by omega
  constructor
  · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨p, hp, hdvd, _⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      rw [hin, show n - (n - 1) = 1 by omega] at hdvd
      exact hp.not_dvd_one hdvd
  · rintro (rfl | rfl)
    · exact Or.inl ⟨by omega, rfl⟩
    · exact Or.inr (Or.inl ⟨hi2, rfl⟩)

/-- Exact prime spectrum set for `3 ≤ n` and `i = n - 1`: `{⊥, m_n}`. -/
theorem range_asIdeal_of_sub_one (hn3 : 3 ≤ n) (hin : i = n - 1) :
    Set.range (PrimeSpectrum.asIdeal : PrimeSpectrum (AlarconAnderson n i) → Ideal _) =
      {⊥, maxIdeal n i} := by
  rw [PrimeSpectrum.range_asIdeal]
  ext P
  exact isPrime_iff_of_sub_one n i hn3 hin P

/-- Krull dimension of `B(n, n - 1)` is `1` for `3 ≤ n`. -/
theorem ringKrullDim_eq_one_of_sub_one (hn3 : 3 ≤ n) (hin : i = n - 1) :
    ringKrullDim (AlarconAnderson n i) = 1 := by
  have : Fact (2 ≤ i) := ⟨by omega⟩
  have : Fact (1 ≤ i) := ⟨by omega⟩
  have hle : ringKrullDim (AlarconAnderson n i) ≤ 1 := by
    rw [← Nat.cast_one (R := WithBot ℕ∞), ← Ring.krullDimLE_iff,
      Ring.krullDimLE_one_iff_of_noZeroDivisors]
    intro P hPne hP
    rcases (isPrime_iff_of_sub_one n i hn3 hin P).mp hP with rfl | rfl
    · exact absurd rfl hPne
    · exact maxIdeal_isMaximal n i
  have hge : (1 : WithBot ℕ∞) ≤ ringKrullDim (AlarconAnderson n i) := by
    rw [ringKrullDim, Order.one_le_krullDim_iff]
    exact ⟨⟨⊥, Ideal.isPrime_bot⟩, ⟨maxIdeal n i, (maxIdeal_isMaximal n i).isPrime⟩,
      bot_lt_maxIdeal n i hn3⟩
  exact le_antisymm hle hge

/-- Prime ideal characterization when `2 ≤ i < n`:
`{0, m_n} ∪ {p B(n, i) | p ∈ (n - i).primeFactors}`. -/
theorem isPrime_iff_interior (hi2 : 2 ≤ i) (P : Ideal (AlarconAnderson n i)) :
    P.IsPrime ↔
      P = ⊥ ∨ P = maxIdeal n i ∨
        ∃ p ∈ (n - i).primeFactors, P = Ideal.span {(p : AlarconAnderson n i)} := by
  rw [isPrime_iff]
  have hi1 : 1 ≤ i := by omega
  simp [hi1, hi2, mem_sub_primeFactors_iff hi.out, and_assoc]

/-- Exact prime spectrum set when `2 ≤ i < n`:
`{⊥, m_n} ∪ {p B(n, i) | p ∈ (n - i).primeFactors}`. -/
theorem range_asIdeal_interior (hi2 : 2 ≤ i) :
    Set.range (PrimeSpectrum.asIdeal : PrimeSpectrum (AlarconAnderson n i) → Ideal _) =
      {⊥, maxIdeal n i} ∪
        {P | ∃ p ∈ (n - i).primeFactors, P = Ideal.span {(p : AlarconAnderson n i)}} := by
  rw [PrimeSpectrum.range_asIdeal]
  ext P
  rw [Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, isPrime_iff_interior n i hi2 P, or_assoc]

/-- Krull dimension of `B(n, i)` is `2` when `2 ≤ i ≤ n - 2` (and hence `4 ≤ n`). -/
theorem ringKrullDim_eq_two (hi2 : 2 ≤ i) (hin : i ≤ n - 2) :
    ringKrullDim (AlarconAnderson n i) = 2 := by
  have : Fact (2 ≤ i) := ⟨hi2⟩
  have : Fact (1 ≤ i) := ⟨by omega⟩
  have hle : ringKrullDim (AlarconAnderson n i) ≤ 2 :=
    (ringKrullDim_le_of_surjective _ (natCastRingHom_surjective n i)).trans_eq ringKrullDim_nat
  have hge : (2 : WithBot ℕ∞) ≤ ringKrullDim (AlarconAnderson n i) := by
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (show n - i ≠ 1 by omega)
    let P₀ : PrimeSpectrum (AlarconAnderson n i) := ⟨⊥, Ideal.isPrime_bot⟩
    let P₁ : PrimeSpectrum (AlarconAnderson n i) :=
      ⟨Ideal.span {(p : AlarconAnderson n i)}, span_natCast_isPrime n i hp hdvd⟩
    let P₂ : PrimeSpectrum (AlarconAnderson n i) :=
      ⟨maxIdeal n i, (maxIdeal_isMaximal n i).isPrime⟩
    let s : LTSeries (PrimeSpectrum (AlarconAnderson n i)) :=
      ⟨2, ![P₀, P₁, P₂], fun k ↦ by
        fin_cases k
        · exact bot_lt_iff_ne_bot.mpr (span_natCast_ne_bot n i (by omega) hp hdvd)
        · exact span_natCast_lt_maxIdeal n i hp hdvd⟩
    rw [ringKrullDim]
    simpa [s] using Order.LTSeries.length_le_krullDim s
  exact le_antisymm hle hge

end SpectrumClassification

/-! ### 3. Cardinalities of Prime Spectra via `ω` -/

private def spanPrime (n i : ℕ) [Fact (2 ≤ n)] [hi : Fact (i < n)] (p : (n - i).primeFactors) :
    PrimeSpectrum (AlarconAnderson n i) :=
  ⟨Ideal.span {(p.1 : AlarconAnderson n i)},
    span_natCast_isPrime n i
      ((Nat.mem_primeFactors_of_ne_zero (Nat.sub_ne_zero_of_lt hi.out)).mp p.2).1
      ((Nat.mem_primeFactors_of_ne_zero (Nat.sub_ne_zero_of_lt hi.out)).mp p.2).2⟩

private lemma natCard_eq_omega_of_equiv {n i : ℕ} {α : Type*} (e : α ≃ (n - i).primeFactors) :
    Nat.card α = ω (n - i) := by
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]

private lemma natCard_eq_omega_add_one_of_equiv {n i : ℕ} {α : Type*}
    (e : α ≃ Option (n - i).primeFactors) :
    Nat.card α = ω (n - i) + 1 := by
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]

section SpectrumCardinality

variable (n i : ℕ) [hn : Fact (2 ≤ n)] [hi : Fact (i < n)]

private lemma spanPrime_injective : Function.Injective (spanPrime n i) := by
  intro p q hpq
  have hne : n - i ≠ 0 := Nat.sub_ne_zero_of_lt hi.out
  have hp := (Nat.mem_primeFactors_of_ne_zero hne).mp p.2
  have hq := (Nat.mem_primeFactors_of_ne_zero hne).mp q.2
  have heq : Ideal.span {(p.1 : AlarconAnderson n i)} ≤ Ideal.span {(q.1 : AlarconAnderson n i)} :=
    le_of_eq (congrArg PrimeSpectrum.asIdeal hpq)
  exact Subtype.ext ((span_natCast_le_iff n i hp.1 hp.2 hq.1 hq.2).mp heq)

private lemma natCard_primeSpectrum_eq_add_one [Fact (1 ≤ i)] :
    Nat.card (PrimeSpectrum (AlarconAnderson n i)) =
      Nat.card {P : PrimeSpectrum (AlarconAnderson n i) // P.asIdeal ≠ ⊥} + 1 := by
  let B : PrimeSpectrum (AlarconAnderson n i) := ⟨⊥, Ideal.isPrime_bot⟩
  let e : PrimeSpectrum (AlarconAnderson n i) ≃
      {P : PrimeSpectrum (AlarconAnderson n i) // P.asIdeal ≠ ⊥} ⊕ Unit :=
    ⟨fun P ↦ if h : P.asIdeal = ⊥ then Sum.inr () else Sum.inl ⟨P, h⟩,
      fun s ↦ match s with
        | Sum.inr () => B
        | Sum.inl P => P.1,
      fun P ↦ by
        dsimp only
        split_ifs with h
        · exact PrimeSpectrum.ext h.symm
        · rfl,
      fun s ↦ by
        cases s with
        | inl P => simp [P.2]
        | inr u => cases u; simp [B]⟩
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_unique (α := Unit)]

/-- When `i = 0`, `PrimeSpectrum (B(n, 0))` has cardinality `ω n`. -/
theorem card_primeSpectrum_of_zero (hi0 : i = 0) :
    Nat.card (PrimeSpectrum (AlarconAnderson n i)) = ω n := by
  have heq : Nonempty (PrimeSpectrum (AlarconAnderson n i) ≃ (n - i).primeFactors) := by
    refine ⟨(Equiv.ofBijective (spanPrime n i) ⟨spanPrime_injective n i, fun P ↦ ?_⟩).symm⟩
    obtain ⟨p, hp, hP⟩ := (isPrime_iff_of_zero n i hi0 P.asIdeal).mp P.isPrime
    refine ⟨⟨p, by simpa [hi0] using hp⟩, PrimeSpectrum.ext hP.symm⟩
  obtain ⟨e⟩ := heq
  simpa [hi0] using natCard_eq_omega_of_equiv e

/-- When `n = 2` and `i = 1`, `PrimeSpectrum (B(2, 1))` has cardinality `1`. -/
theorem card_primeSpectrum_of_two_one (hn2 : n = 2) (hi1 : i = 1) :
    Nat.card (PrimeSpectrum (AlarconAnderson n i)) = 1 := by
  have : Subsingleton (PrimeSpectrum (AlarconAnderson n i)) :=
    ⟨fun P Q ↦ PrimeSpectrum.ext <| by
      rw [(isPrime_iff_of_two_one n i hn2 hi1 P.asIdeal).mp P.isPrime,
        (isPrime_iff_of_two_one n i hn2 hi1 Q.asIdeal).mp Q.isPrime]⟩
  exact Nat.card_unique

/-- When `i = 1`, the nonzero prime spectrum of `B(n, 1)` has cardinality `ω (n - 1)`. -/
theorem card_nonzeroPrimes_of_one (hi1 : i = 1) :
    Nat.card {P : PrimeSpectrum (AlarconAnderson n i) // P.asIdeal ≠ ⊥} = ω (n - 1) := by
  have heq : Nonempty
      ({P : PrimeSpectrum (AlarconAnderson n i) // P.asIdeal ≠ ⊥} ≃ (n - i).primeFactors) := by
    let f : (n - i).primeFactors → {P : PrimeSpectrum (AlarconAnderson n i) // P.asIdeal ≠ ⊥} :=
      fun p ↦ ⟨spanPrime n i p, by
        have hp := (Nat.mem_primeFactors_of_ne_zero (Nat.sub_ne_zero_of_lt hi.out)).mp p.2
        exact span_natCast_ne_bot n i (by omega) hp.1 hp.2⟩
    refine ⟨(Equiv.ofBijective f ⟨fun p q h ↦ spanPrime_injective n i (congrArg Subtype.val h),
      fun ⟨P, hPne⟩ ↦ ?_⟩).symm⟩
    rcases (isPrime_iff_of_one n i hi1 P.asIdeal).mp P.isPrime with hbot | ⟨p, hp, hP⟩
    · exact absurd hbot hPne
    · exact ⟨⟨p, by simpa [hi1] using hp⟩, Subtype.ext (PrimeSpectrum.ext hP.symm)⟩
  obtain ⟨e⟩ := heq
  simpa [hi1] using natCard_eq_omega_of_equiv e

/-- When `i = 1`, `PrimeSpectrum (B(n, 1))` has cardinality `ω (n - 1) + 1`. -/
theorem card_primeSpectrum_of_one (hi1 : i = 1) :
    Nat.card (PrimeSpectrum (AlarconAnderson n i)) = ω (n - 1) + 1 := by
  have : Fact (1 ≤ i) := ⟨by omega⟩
  rw [natCard_primeSpectrum_eq_add_one n i, card_nonzeroPrimes_of_one n i hi1]

/-- When `3 ≤ n` and `i = n - 1`, `PrimeSpectrum (B(n, n - 1))` has cardinality `2`. -/
theorem card_primeSpectrum_of_sub_one (hn3 : 3 ≤ n) (hin : i = n - 1) :
    Nat.card (PrimeSpectrum (AlarconAnderson n i)) = 2 := by
  have : Fact (1 ≤ i) := ⟨by omega⟩
  have : Fact (2 ≤ i) := ⟨by omega⟩
  let M : {P : PrimeSpectrum (AlarconAnderson n i) // P.asIdeal ≠ ⊥} :=
    ⟨⟨maxIdeal n i, (maxIdeal_isMaximal n i).isPrime⟩, (bot_lt_maxIdeal n i hn3).ne'⟩
  have huniq : Unique {P : PrimeSpectrum (AlarconAnderson n i) // P.asIdeal ≠ ⊥} :=
    ⟨⟨M⟩, fun ⟨P, hPne⟩ ↦ Subtype.ext <| PrimeSpectrum.ext <|
      ((isPrime_iff_of_sub_one n i hn3 hin P.asIdeal).mp P.isPrime).resolve_left hPne⟩
  rw [natCard_primeSpectrum_eq_add_one n i, Nat.card_unique]

private lemma middlePrimes_equiv (hi2 : 2 ≤ i) :
    Nonempty ({P : PrimeSpectrum (AlarconAnderson n i) //
      P.asIdeal ≠ ⊥ ∧ P.asIdeal ≠ maxIdeal n i} ≃ (n - i).primeFactors) := by
  have : Fact (2 ≤ i) := ⟨hi2⟩
  let f : (n - i).primeFactors →
      {P : PrimeSpectrum (AlarconAnderson n i) // P.asIdeal ≠ ⊥ ∧ P.asIdeal ≠ maxIdeal n i} :=
    fun p ↦ ⟨spanPrime n i p, by
      have hp := (Nat.mem_primeFactors_of_ne_zero (Nat.sub_ne_zero_of_lt hi.out)).mp p.2
      exact ⟨span_natCast_ne_bot n i (by omega) hp.1 hp.2,
        (span_natCast_lt_maxIdeal n i hp.1 hp.2).ne⟩⟩
  refine ⟨(Equiv.ofBijective f ⟨fun p q h ↦ spanPrime_injective n i (congrArg Subtype.val h),
    fun ⟨P, hbot, hmax⟩ ↦ ?_⟩).symm⟩
  rcases (isPrime_iff_interior n i hi2 P.asIdeal).mp P.isPrime with h | h | ⟨p, hp, hP⟩
  · exact absurd h hbot
  · exact absurd h hmax
  · exact ⟨⟨p, hp⟩, Subtype.ext (PrimeSpectrum.ext hP.symm)⟩

/-- When `2 ≤ i < n`, the intermediate primes `{P | P ≠ ⊥ ∧ P ≠ m_n}` have cardinality
`ω (n - i)`. -/
theorem card_middlePrimes_interior (hi2 : 2 ≤ i) :
    Nat.card {P : PrimeSpectrum (AlarconAnderson n i) //
      P.asIdeal ≠ ⊥ ∧ P.asIdeal ≠ maxIdeal n i} = ω (n - i) := by
  obtain ⟨e⟩ := middlePrimes_equiv n i hi2
  exact natCard_eq_omega_of_equiv e

/-- When `2 ≤ i < n`, the nonzero prime spectrum `Spec(B(n, i)) \ {0}` has cardinality
`ω (n - i) + 1`. -/
theorem card_nonzeroPrimes_interior (hi2 : 2 ≤ i) :
    Nat.card {P : PrimeSpectrum (AlarconAnderson n i) // P.asIdeal ≠ ⊥} = ω (n - i) + 1 := by
  have : Fact (2 ≤ i) := ⟨hi2⟩
  obtain ⟨eMid⟩ := middlePrimes_equiv n i hi2
  let M : {P : PrimeSpectrum (AlarconAnderson n i) // P.asIdeal ≠ ⊥} :=
    ⟨⟨maxIdeal n i, (maxIdeal_isMaximal n i).isPrime⟩,
      (bot_lt_maxIdeal n i (by have := hi.out; omega)).ne'⟩
  let eOpt : {P : PrimeSpectrum (AlarconAnderson n i) // P.asIdeal ≠ ⊥} ≃
      Option {P : PrimeSpectrum (AlarconAnderson n i) //
        P.asIdeal ≠ ⊥ ∧ P.asIdeal ≠ maxIdeal n i} :=
    ⟨fun P ↦ if h : P.1.asIdeal = maxIdeal n i then none else some ⟨P.1, P.2, h⟩,
      fun o ↦ match o with
        | none => M
        | some P => ⟨P.1, P.2.1⟩,
      fun P ↦ by
        dsimp only
        split_ifs with h
        · exact Subtype.ext (PrimeSpectrum.ext h.symm)
        · rfl,
      fun o ↦ by
        cases o with
        | none => simp [M]
        | some P => simp [P.2.2]⟩
  exact natCard_eq_omega_add_one_of_equiv (eOpt.trans (Equiv.optionCongr eMid))

/-- When `2 ≤ i < n`, `PrimeSpectrum (B(n, i))` has cardinality `ω (n - i) + 2`. -/
theorem card_primeSpectrum_interior (hi2 : 2 ≤ i) :
    Nat.card (PrimeSpectrum (AlarconAnderson n i)) = ω (n - i) + 2 := by
  have : Fact (1 ≤ i) := ⟨by omega⟩
  rw [natCard_primeSpectrum_eq_add_one n i, card_nonzeroPrimes_interior n i hi2]

end SpectrumCardinality

/-- For `n = 6` and `i = 2`, `4 ≤ 6` and `2 ≤ 2 ≤ 6 - 2`, `n - i = 4` is not prime, yet
`ω (6 - 2) = 1` and the nonzero prime spectrum of `B(6, 2)` has cardinality `2`. -/
theorem counterexample_six_two :
    4 ≤ 6 ∧ 2 ≤ 2 ∧ 2 ≤ 6 - 2 ∧ ¬ (6 - 2).Prime ∧ ω (6 - 2) = 1 ∧
      Nat.card {P : PrimeSpectrum (AlarconAnderson 6 2) // P.asIdeal ≠ ⊥} = 2 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · have h4 : (6 - 2 : ℕ) = 2 ^ 2 := rfl
    rw [h4, ArithmeticFunction.cardDistinctFactors_apply_prime_pow Nat.prime_two two_ne_zero]
  · rw [card_nonzeroPrimes_interior 6 2 (by decide)]
    have h4 : (6 - 2 : ℕ) = 2 ^ 2 := rfl
    rw [h4, ArithmeticFunction.cardDistinctFactors_apply_prime_pow Nat.prime_two two_ne_zero]

end AlarconAnderson

end Papers.arxiv_2510_22355
