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

public import Papers.arxiv_2510_22355.Examples.ProductAndLocalizationSpectra
public import Papers.arxiv_2510_22355.Examples.TreeLocalizations

import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic

/-!
# Dual-Tree Integer Localizations $S^{-1}\mathbb{Z}$ and Finite Product Spectrum Examples

This module formalizes the dual-tree integer localizations $S^{-1}\mathbb{Z}$ and the finite
product spectrum separation examples from Section 3 of J. Abuhlail and A. Alfaraj,
*"Lower Separation Axioms for X-top Lattices"*, `arXiv:2510.22355v1`, under standard Lean axioms:

1. **Dual-tree localizations $S^{-1}\mathbb{Z}$**:
   For any finite set `primes : Finset ℕ` of rational primes (`∀ p ∈ primes, p.Prime`), the
   multiplicative submonoid `coprimeSubmonoid primes hprimes` consists of integers divisible by no
   `p ∈ primes`, equivalently `{m : ℤ | Int.gcd m (∏ p ∈ primes, (p : ℤ)) = 1}`. When
   `1 ≤ primes.card`, the localization `DualTreeIntLoc primes hprimes` is an integral domain whose
   prime spectrum consists of the minimal prime `dualTreeBotPrime` (`⊥`) strictly below the
   `primes.card` pairwise incomparable maximal primes `dualTreeMaxPrime` (`(p)R`), forming a poset
   dual tree $\mathcal{V}_{\mathrm{primes.card}}$ of cardinality `primes.card + 1` and Krull
   dimension `1`, hence $T_{\frac{1}{2}}$ and not $T_{\frac{3}{4}}$.
2. **Product of tree localizations $R_{[2]} \times R_{[3]}$**:
   For any field `F`, `PrimeSpectrum (TreeLocalRing F 2 × TreeLocalRing F 3)` decomposes as a
   disjoint forest $\mathcal{T}_2 \sqcup \mathcal{T}_3$ and satisfies
   `TThreeQuarterSpace ∧ ¬ T1Space`.
3. **Products involving dual-tree localizations $R_1 \times R_2$ and $R_1 \times R_{[2]}$**:
   For `intLocSix` ($S_1 = \{m \in \mathbb{Z} \mid \gcd(m, 6) = 1\}$, spectrum $\mathcal{V}_2$)
   and `intLocSeventy` ($S_2 = \{m \in \mathbb{Z} \mid \gcd(m, 70) = 1\}$, spectrum
   $\mathcal{V}_3$), the spectra `PrimeSpectrum (intLocSix × intLocSeventy)`
   ($\mathcal{V}_2 \sqcup \mathcal{V}_3$) and `PrimeSpectrum (intLocSix × TreeLocalRing F 2)`
   ($\mathcal{V}_2 \sqcup \mathcal{T}_2$) both satisfy `THalfSpace ∧ ¬ TThreeQuarterSpace`.

## Main declarations

- `Papers.«arxiv-2510.22355».coprimeSubmonoid`,
  `Papers.«arxiv-2510.22355».mem_coprimeSubmonoid_iff`,
  `Papers.«arxiv-2510.22355».mem_coprimeSubmonoid_iff_gcd_eq_one`,
  `Papers.«arxiv-2510.22355».DualTreeIntLoc`,
  `Papers.«arxiv-2510.22355».dualTreeBotPrime`,
  `Papers.«arxiv-2510.22355».dualTreeMaxPrime`.
- `Papers.«arxiv-2510.22355».DualTreeIntLoc.isDomain`,
  `Papers.«arxiv-2510.22355».DualTreeIntLoc.maxPrime_injective`,
  `Papers.«arxiv-2510.22355».DualTreeIntLoc.botPrime_lt_maxPrime`,
  `Papers.«arxiv-2510.22355».DualTreeIntLoc.not_maxPrime_le`,
  `Papers.«arxiv-2510.22355».DualTreeIntLoc.primeSpectrum_eq`,
  `Papers.«arxiv-2510.22355».DualTreeIntLoc.primeSpectrum_eq_bot_or_existsUnique`,
  `Papers.«arxiv-2510.22355».DualTreeIntLoc.natCard_primeSpectrum`,
  `Papers.«arxiv-2510.22355».DualTreeIntLoc.ringKrullDim_eq_one`,
  `Papers.«arxiv-2510.22355».DualTreeIntLoc.isDualTreePoset_univ`,
  `Papers.«arxiv-2510.22355».DualTreeIntLoc.tHalfSpace_and_not_tThreeQuarterSpace`.
- `Papers.«arxiv-2510.22355».isTreeForest_treeLocalRing_two_prod_three`,
  `Papers.«arxiv-2510.22355».tThreeQuarterSpace_and_not_t1Space_treeLocalRing_two_prod_three`.
- `Papers.«arxiv-2510.22355».coprimeSixSubmonoid`,
  `Papers.«arxiv-2510.22355».intLocSix`,
  `Papers.«arxiv-2510.22355».primeSpectrum_intLocSix_eq`,
  `Papers.«arxiv-2510.22355».coprimeSeventySubmonoid`,
  `Papers.«arxiv-2510.22355».intLocSeventy`,
  `Papers.«arxiv-2510.22355».primeSpectrum_intLocSeventy_eq`,
  `Papers.«arxiv-2510.22355».tHalfSpace_and_not_tThreeQuarterSpace_intLocSix_prod_intLocSeventy`,
  `Papers.«arxiv-2510.22355».tHalfSpace_and_not_tThreeQuarterSpace_intLocSix_prod_treeLocalRing`.

## Source correspondence

- `AA1Paper25October2025.tex` (`arXiv:2510.22355v1`, Section 3,
  lines 2197--2260):
  - Punto `\label{Pn}` (lines 2197--2208): `coprimeSubmonoid`,
    `mem_coprimeSubmonoid_iff_gcd_eq_one`, `DualTreeIntLoc`, `dualTreeBotPrime`,
    `dualTreeMaxPrime`, `DualTreeIntLoc.primeSpectrum_eq`,
    `DualTreeIntLoc.isDualTreePoset_univ`,
    `DualTreeIntLoc.tHalfSpace_and_not_tThreeQuarterSpace`.
  - Examples 3.21 (`\label{R2-R3}`, lines 2210--2232):
    `isTreeForest_treeLocalRing_two_prod_three`,
    `tThreeQuarterSpace_and_not_t1Space_treeLocalRing_two_prod_three`.
  - Examples 3.22 (`\label{S1-S2}`, lines 2234--2260): `coprimeSixSubmonoid`, `intLocSix`,
    `primeSpectrum_intLocSix_eq`, `coprimeSeventySubmonoid`, `intLocSeventy`,
    `primeSpectrum_intLocSeventy_eq`, `isDualTreePoset_intLocSix`,
    `isDualTreePoset_intLocSeventy`,
    `tHalfSpace_and_not_tThreeQuarterSpace_intLocSix_prod_intLocSeventy`,
    `tHalfSpace_and_not_tThreeQuarterSpace_intLocSix_prod_treeLocalRing`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_22355

open Order hiding Ideal
open Topology TopologicalSpace

/-! ### 1. Dual-Tree Integer Localizations $S^{-1}\mathbb{Z}$ -/

section DualTreeIntLocSection

/-- Multiplicative submonoid of `ℤ` consisting of integers divisible by none of the primes in
`primes`. -/
def coprimeSubmonoid (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime) : Submonoid ℤ where
  carrier := {m : ℤ | ∀ p ∈ primes, ¬ (p : ℤ) ∣ m}
  one_mem' p hp hdvd := (hprimes p hp).not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)
  mul_mem' {a b} ha hb p hp hdvd := by
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (hprimes p hp)
    exact (hp_int.dvd_or_dvd hdvd).elim (ha p hp) (hb p hp)

/-- Explicit carrier unfolding of `coprimeSubmonoid`. -/
theorem coprimeSubmonoid_def (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime) :
    (coprimeSubmonoid primes hprimes : Set ℤ) = {m : ℤ | ∀ p ∈ primes, ¬ (p : ℤ) ∣ m} := by rfl

/-- Membership in `coprimeSubmonoid primes hprimes` means no `p ∈ primes` divides `m` in `ℤ`. -/
@[simp, grind =]
theorem mem_coprimeSubmonoid_iff {primes : Finset ℕ} {hprimes : ∀ p ∈ primes, p.Prime} {m : ℤ} :
    m ∈ coprimeSubmonoid primes hprimes ↔ ∀ p ∈ primes, ¬ (p : ℤ) ∣ m := by rfl

/-- Characterization of `coprimeSubmonoid` via `Int.gcd m (∏ p ∈ primes, (p : ℤ)) = 1`. -/
theorem mem_coprimeSubmonoid_iff_gcd_eq_one (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (m : ℤ) :
    m ∈ coprimeSubmonoid primes hprimes ↔ Int.gcd m (∏ p ∈ primes, (p : ℤ)) = 1 := by
  rw [mem_coprimeSubmonoid_iff, ← Int.isCoprime_iff_gcd_eq_one, IsCoprime.prod_right_iff]
  refine forall₂_congr fun p hp ↦ ?_
  rw [isCoprime_comm, (Nat.prime_iff_prime_int.mp (hprimes p hp)).coprime_iff_not_dvd]

/-- The localization $S^{-1}\mathbb{Z}$ at `coprimeSubmonoid primes hprimes`. -/
abbrev DualTreeIntLoc (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime) : Type :=
  Localization (coprimeSubmonoid primes hprimes)

private lemma coprimeSubmonoid_le_nonZeroDivisors {primes : Finset ℕ}
    (hprimes : ∀ p ∈ primes, p.Prime) (hn : 1 ≤ primes.card) :
    coprimeSubmonoid primes hprimes ≤ nonZeroDivisors ℤ := by
  obtain ⟨p₀, hp₀⟩ := Finset.one_le_card.mp hn
  intro m hm
  refine mem_nonZeroDivisors_of_ne_zero ?_
  rintro rfl
  exact mem_coprimeSubmonoid_iff.mp hm p₀ hp₀ (dvd_zero (p₀ : ℤ))

private lemma prime_ideal_int_of_natPrime {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)

private lemma disjoint_coprimeSubmonoid_span {primes : Finset ℕ}
    (hprimes : ∀ p ∈ primes, p.Prime) (p : primes) :
    Disjoint (coprimeSubmonoid primes hprimes : Set ℤ) (Ideal.span {(p.1 : ℤ)}) :=
  Set.disjoint_left.mpr fun _ hm hp_mem ↦
    mem_coprimeSubmonoid_iff.mp hm p.1 p.2 (Ideal.mem_span_singleton.mp hp_mem)

namespace DualTreeIntLoc

/-- When `1 ≤ primes.card` (so `0 ∉ coprimeSubmonoid primes hprimes`), `DualTreeIntLoc` is an
integral domain. -/
theorem isDomain (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime) (hn : 1 ≤ primes.card) :
    IsDomain (DualTreeIntLoc primes hprimes) :=
  IsLocalization.isDomain_localization (coprimeSubmonoid_le_nonZeroDivisors hprimes hn)

end DualTreeIntLoc

/-- The minimal prime ideal `{0}` (`⊥`) in `PrimeSpectrum (DualTreeIntLoc primes hprimes)` when
`1 ≤ primes.card`. -/
def dualTreeBotPrime (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (hn : 1 ≤ primes.card) : PrimeSpectrum (DualTreeIntLoc primes hprimes) :=
  let := DualTreeIntLoc.isDomain primes hprimes hn
  ⟨⊥, bot_ne_top, fun h ↦ by simpa only [Submodule.mem_bot] using mul_eq_zero.mp h⟩

/-- Underlying ideal of `dualTreeBotPrime`. -/
@[simp]
theorem dualTreeBotPrime_asIdeal (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (hn : 1 ≤ primes.card) : (dualTreeBotPrime primes hprimes hn).asIdeal = ⊥ := by rfl

/-- The prime ideal `(p)R` in `PrimeSpectrum (DualTreeIntLoc primes hprimes)` generated by
`p : primes`. -/
def dualTreeMaxPrime (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime) (p : primes) :
    PrimeSpectrum (DualTreeIntLoc primes hprimes) :=
  ⟨(Ideal.span {(p.1 : ℤ)}).map (algebraMap ℤ (DualTreeIntLoc primes hprimes)),
    IsLocalization.isPrime_of_isPrime_disjoint (coprimeSubmonoid primes hprimes) _ _
      (prime_ideal_int_of_natPrime (hprimes p.1 p.2))
      (disjoint_coprimeSubmonoid_span hprimes p)⟩

/-- Underlying ideal of `dualTreeMaxPrime`. -/
theorem dualTreeMaxPrime_asIdeal (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (p : primes) :
    (dualTreeMaxPrime primes hprimes p).asIdeal =
      (Ideal.span {(p.1 : ℤ)}).map (algebraMap ℤ (DualTreeIntLoc primes hprimes)) := by rfl

namespace DualTreeIntLoc

private lemma under_dualTreeMaxPrime (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (p : primes) :
    (dualTreeMaxPrime primes hprimes p).asIdeal.under ℤ = Ideal.span {(p.1 : ℤ)} :=
  IsLocalization.under_map_of_isPrime_disjoint (coprimeSubmonoid primes hprimes) _
    (prime_ideal_int_of_natPrime (hprimes p.1 p.2))
    (disjoint_coprimeSubmonoid_span hprimes p)

/-- Distinct primes `p ≠ q` in `primes` generate distinct prime ideals in `DualTreeIntLoc`. -/
theorem maxPrime_injective (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime) :
    Function.Injective (dualTreeMaxPrime primes hprimes) := by
  intro p q hpq
  have hspan : Ideal.span {(p.1 : ℤ)} = Ideal.span {(q.1 : ℤ)} := by
    rw [← under_dualTreeMaxPrime primes hprimes p, ← under_dualTreeMaxPrime primes hprimes q, hpq]
  have hassoc : Associated (p.1 : ℤ) (q.1 : ℤ) :=
    Ideal.span_singleton_eq_span_singleton.mp hspan
  have hnat : p.1 = q.1 := by
    simpa using Int.associated_iff_natAbs.mp hassoc
  exact Subtype.ext hnat

/-- The minimal prime `dualTreeBotPrime` is strictly contained in every `dualTreeMaxPrime`. -/
theorem botPrime_lt_maxPrime (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (hn : 1 ≤ primes.card) (p : primes) :
    dualTreeBotPrime primes hprimes hn < dualTreeMaxPrime primes hprimes p := by
  have hle : dualTreeBotPrime primes hprimes hn ≤ dualTreeMaxPrime primes hprimes p :=
    (bot_le : (⊥ : Ideal _) ≤ _)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hinj : Function.Injective (algebraMap ℤ (DualTreeIntLoc primes hprimes)) :=
    IsLocalization.injective _ (coprimeSubmonoid_le_nonZeroDivisors hprimes hn)
  have hmem : algebraMap ℤ (DualTreeIntLoc primes hprimes) (p.1 : ℤ) ∈
      (dualTreeMaxPrime primes hprimes p).asIdeal :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
  rw [← heq] at hmem
  change algebraMap ℤ (DualTreeIntLoc primes hprimes) (p.1 : ℤ) ∈ (⊥ : Ideal _) at hmem
  rw [Submodule.mem_bot, ← map_zero (algebraMap ℤ (DualTreeIntLoc primes hprimes))] at hmem
  exact (hprimes p.1 p.2).ne_zero (by exact_mod_cast hinj hmem)

/-- Distinct maximal primes `(p)R` and `(q)R` (`p ≠ q`) are incomparable. -/
theorem not_maxPrime_le {primes : Finset ℕ} (hprimes : ∀ p ∈ primes, p.Prime) {p q : primes}
    (hpq : p ≠ q) :
    ¬ dualTreeMaxPrime primes hprimes p ≤ dualTreeMaxPrime primes hprimes q := by
  intro hle
  have hmem : (p.1 : ℤ) ∈ Ideal.span {(q.1 : ℤ)} := by
    rw [← under_dualTreeMaxPrime primes hprimes q]
    exact hle (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))
  have hdvd : q.1 ∣ p.1 := Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hmem)
  rcases (Nat.dvd_prime (hprimes p.1 p.2)).mp hdvd with hq1 | hqp
  · exact (hprimes q.1 q.2).ne_one hq1
  · exact hpq (Subtype.ext hqp.symm)

/-- Classification of `PrimeSpectrum (DualTreeIntLoc primes hprimes)`: every prime ideal is either
`dualTreeBotPrime` or `dualTreeMaxPrime primes hprimes p` for some `p : primes`. -/
theorem primeSpectrum_eq (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (hn : 1 ≤ primes.card) (P : PrimeSpectrum (DualTreeIntLoc primes hprimes)) :
    P = dualTreeBotPrime primes hprimes hn ∨
      ∃ p : primes, P = dualTreeMaxPrime primes hprimes p := by
  let Q : Ideal ℤ := P.asIdeal.under ℤ
  have hQ_prime : Q.IsPrime := Ideal.IsPrime.comap _
  have hQ_disj : Disjoint (coprimeSubmonoid primes hprimes : Set ℤ) Q :=
    (IsLocalization.orderIsoOfPrime (coprimeSubmonoid primes hprimes)
      (DualTreeIntLoc primes hprimes) ⟨P.asIdeal, P.isPrime⟩).2.2
  have hmap_under : Q.map (algebraMap ℤ (DualTreeIntLoc primes hprimes)) = P.asIdeal :=
    IsLocalization.map_under (coprimeSubmonoid primes hprimes) _ P.asIdeal
  rcases (Ideal.isPrime_iff_of_isPrincipalIdealRing_of_noZeroDivisors (α := ℤ)).mp hQ_prime with
    hQ_bot | ⟨k, hk_prime, hQ_span⟩
  · refine Or.inl (PrimeSpectrum.ext ?_)
    rw [← hmap_under, hQ_bot, Ideal.map_bot]
    rfl
  · let p : ℕ := k.natAbs
    have hp_prime : p.Prime := Int.prime_iff_natAbs_prime.mp hk_prime
    have hQ_eq : Q = Ideal.span {(p : ℤ)} := by
      rw [hQ_span, Ideal.span_singleton_eq_span_singleton]
      exact Int.associated_natAbs k
    have hp_in_Q : (p : ℤ) ∈ Q := by
      rw [hQ_eq]
      exact Ideal.subset_span rfl
    have hp_not_S : (p : ℤ) ∉ coprimeSubmonoid primes hprimes :=
      Set.disjoint_right.mp hQ_disj hp_in_Q
    rw [mem_coprimeSubmonoid_iff] at hp_not_S
    push Not at hp_not_S
    obtain ⟨q, hq_mem, hqp_int⟩ := hp_not_S
    have hqp : q ∣ p := Int.natCast_dvd_natCast.mp hqp_int
    have hq_eq_p : q = p :=
      ((Nat.dvd_prime hp_prime).mp hqp).resolve_left (hprimes q hq_mem).ne_one
    have hp_mem : p ∈ primes := hq_eq_p ▸ hq_mem
    refine Or.inr ⟨⟨p, hp_mem⟩, PrimeSpectrum.ext ?_⟩
    rw [← hmap_under, hQ_eq]
    rfl

/-- Unique classification of `PrimeSpectrum (DualTreeIntLoc primes hprimes)`: every prime ideal is
either `dualTreeBotPrime` or `dualTreeMaxPrime primes hprimes p` for a unique `p : primes`. -/
theorem primeSpectrum_eq_bot_or_existsUnique (primes : Finset ℕ)
    (hprimes : ∀ p ∈ primes, p.Prime) (hn : 1 ≤ primes.card)
    (P : PrimeSpectrum (DualTreeIntLoc primes hprimes)) :
    P = dualTreeBotPrime primes hprimes hn ∨
      ∃! p : primes, P = dualTreeMaxPrime primes hprimes p := by
  rcases primeSpectrum_eq primes hprimes hn P with rfl | ⟨p, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨p, rfl, fun q hq ↦ (maxPrime_injective primes hprimes hq).symm⟩

/-- For `1 ≤ primes.card`, `PrimeSpectrum (DualTreeIntLoc primes hprimes)` has exact cardinality
`primes.card + 1`. -/
theorem natCard_primeSpectrum (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (hn : 1 ≤ primes.card) :
    Nat.card (PrimeSpectrum (DualTreeIntLoc primes hprimes)) = primes.card + 1 := by
  let f : Option primes → PrimeSpectrum (DualTreeIntLoc primes hprimes)
    | none => dualTreeBotPrime primes hprimes hn
    | some p => dualTreeMaxPrime primes hprimes p
  have hinj : Function.Injective f := by
    rintro (_ | p) (_ | q) h
    · rfl
    · exact absurd h (botPrime_lt_maxPrime primes hprimes hn q).ne
    · exact absurd h.symm (botPrime_lt_maxPrime primes hprimes hn p).ne
    · exact congrArg some (maxPrime_injective primes hprimes h)
  have hsurj : Function.Surjective f := fun P ↦ by
    rcases primeSpectrum_eq primes hprimes hn P with rfl | ⟨p, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some p, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm]
  simp

/-- `PrimeSpectrum (DualTreeIntLoc primes hprimes)` is finite for every `primes : Finset ℕ`. -/
instance instFinitePrimeSpectrum (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime) :
    Finite (PrimeSpectrum (DualTreeIntLoc primes hprimes)) := by
  by_cases h0 : primes.card = 0
  · have hemp : primes = ∅ := Finset.card_eq_zero.mp h0
    have hzero_mem : (0 : ℤ) ∈ coprimeSubmonoid primes hprimes := by
      simp [hemp]
    have hsub : Subsingleton (DualTreeIntLoc primes hprimes) :=
      IsLocalization.subsingleton hzero_mem
    infer_instance
  · exact Nat.finite_of_card_ne_zero
      (by rw [natCard_primeSpectrum primes hprimes (by omega)]; omega)

/-- For `1 ≤ primes.card`, `Set.univ : Set (PrimeSpectrum (DualTreeIntLoc primes hprimes))` forms
a poset dual tree $\mathcal{V}_{\mathrm{primes.card}}$. -/
theorem isDualTreePoset_univ (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (hn : 1 ≤ primes.card) :
    IsDualTreePoset primes.card
      (Set.univ : Set (PrimeSpectrum (DualTreeIntLoc primes hprimes))) := by
  rw [isDualTreePoset_iff]
  let f : primes →
      {m : PrimeSpectrum (DualTreeIntLoc primes hprimes) //
        m ∈ Set.univ ∧ m ≠ dualTreeBotPrime primes hprimes hn} :=
    fun p ↦ ⟨dualTreeMaxPrime primes hprimes p, trivial,
      (botPrime_lt_maxPrime primes hprimes hn p).ne'⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun p q hpq ↦ maxPrime_injective primes hprimes (congrArg Subtype.val hpq),
      fun ⟨P, _, hne⟩ ↦ ?_⟩
    rcases primeSpectrum_eq primes hprimes hn P with rfl | ⟨p, rfl⟩
    · exact absurd rfl hne
    · exact ⟨p, rfl⟩
  refine ⟨hn, dualTreeBotPrime primes hprimes hn, trivial,
    fun P _ ↦ (bot_le : (⊥ : Ideal _) ≤ P.asIdeal), ?_, ?_⟩
  · rw [Nat.card_congr (Equiv.ofBijective f hbij).symm]
    simp
  · intro m₁ _ hm₁ m₂ _ hm₂ hle
    rcases (primeSpectrum_eq primes hprimes hn m₁).resolve_left hm₁ with ⟨p, rfl⟩
    rcases (primeSpectrum_eq primes hprimes hn m₂).resolve_left hm₂ with ⟨q, rfl⟩
    by_cases hpq : p = q
    · exact congrArg (dualTreeMaxPrime primes hprimes) hpq
    · exact absurd hle (not_maxPrime_le hprimes hpq)

/-- For `1 ≤ primes.card`, `DualTreeIntLoc primes hprimes` has Krull dimension `1`. -/
theorem ringKrullDim_eq_one (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime)
    (hn : 1 ≤ primes.card) :
    ringKrullDim (DualTreeIntLoc primes hprimes) = 1 :=
  (tHalfSpace_and_not_tThreeQuarterSpace_primeSpectrum_of_isDualTreePoset
    (isDualTreePoset_univ primes hprimes hn)).1

/-- For `1 ≤ primes.card`, `PrimeSpectrum (DualTreeIntLoc primes hprimes)` is $T_{\frac{1}{2}}$
and not $T_{\frac{3}{4}}$. -/
theorem tHalfSpace_and_not_tThreeQuarterSpace (primes : Finset ℕ)
    (hprimes : ∀ p ∈ primes, p.Prime) (hn : 1 ≤ primes.card) :
    THalfSpace (PrimeSpectrum (DualTreeIntLoc primes hprimes)) ∧
      ¬ TThreeQuarterSpace (PrimeSpectrum (DualTreeIntLoc primes hprimes)) :=
  (tHalfSpace_and_not_tThreeQuarterSpace_primeSpectrum_of_isDualTreePoset
    (isDualTreePoset_univ primes hprimes hn)).2

end DualTreeIntLoc

end DualTreeIntLocSection

/-! ### 2. Binary Product Order-Component Forest Helper and Example $R_{[2]} \times R_{[3]}$ -/

section ProductExamples

private lemma isOrderComponentForest_prod {R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    {prop : Set (PrimeSpectrum (R₁ × R₂)) → Prop}
    (h₁ : prop (prodSpectrumLeft R₁ R₂)) (h₂ : prop (prodSpectrumRight R₁ R₂)) :
    IsOrderComponentForest prop := by
  let S : Bool → Set (PrimeSpectrum (R₁ × R₂))
    | false => prodSpectrumLeft R₁ R₂
    | true => prodSpectrumRight R₁ R₂
  refine isOrderComponentForest_of_finite S ?_ ?_ ?_
  · rw [← prodSpectrumLeft_union_right R₁ R₂]
    ext p
    simp [S, Bool.exists_bool]
  · rintro (_ | _) (_ | _) hne
    · exact absurd rfl hne
    · exact disjoint_prodSpectrumLeft_right R₁ R₂
    · exact (disjoint_prodSpectrumLeft_right R₁ R₂).symm
    · exact absurd rfl hne
  · rintro (_ | _)
    · exact ⟨isOrderComponent_prodSpectrumLeft R₁ R₂, h₁⟩
    · exact ⟨isOrderComponent_prodSpectrumRight R₁ R₂, h₂⟩

/-- For any field `F`, `prodSpectrumLeft (TreeLocalRing F 2) (TreeLocalRing F 3)` is a tree poset
$\mathcal{T}_2$ and `prodSpectrumRight (TreeLocalRing F 2) (TreeLocalRing F 3)` is a tree poset
$\mathcal{T}_3$. -/
theorem isTreePoset_summands_treeLocalRing_two_prod_three (F : Type*) [Field F] :
    IsTreePoset 2 (prodSpectrumLeft (TreeLocalRing F 2) (TreeLocalRing F 3)) ∧
      IsTreePoset 3 (prodSpectrumRight (TreeLocalRing F 2) (TreeLocalRing F 3)) :=
  ⟨isTreePoset_prodSpectrumLeft_iff.mpr (TreeLocalRing.isTreePoset_univ F (by omega)),
    isTreePoset_prodSpectrumRight_iff.mpr (TreeLocalRing.isTreePoset_univ F (by omega))⟩

/-- `PrimeSpectrum (TreeLocalRing F 2 × TreeLocalRing F 3)` decomposes as a disjoint
order-component forest $\mathcal{T}_2 \sqcup \mathcal{T}_3$ of tree posets with at least `2`
branches each. -/
theorem isTreeForest_treeLocalRing_two_prod_three (F : Type*) [Field F] :
    IsOrderComponentForest
      (fun S : Set (PrimeSpectrum (TreeLocalRing F 2 × TreeLocalRing F 3)) ↦
        ∃ n ≥ 2, IsTreePoset n S) := by
  obtain ⟨h₂, h₃⟩ := isTreePoset_summands_treeLocalRing_two_prod_three F
  exact isOrderComponentForest_prod ⟨2, le_rfl, h₂⟩ ⟨3, by omega, h₃⟩

/-- For any field `F`, `PrimeSpectrum (TreeLocalRing F 2 × TreeLocalRing F 3)` has Krull dimension
`1` and is $T_{\frac{3}{4}}$ and not $T_1$. -/
theorem tThreeQuarterSpace_and_not_t1Space_treeLocalRing_two_prod_three (F : Type*) [Field F] :
    TThreeQuarterSpace (PrimeSpectrum (TreeLocalRing F 2 × TreeLocalRing F 3)) ∧
      ¬ T1Space (PrimeSpectrum (TreeLocalRing F 2 × TreeLocalRing F 3)) := by
  obtain ⟨ht34, _, hnot1⟩ :=
    tThreeQuarterSpace_and_not_t1Space_primeSpectrum_of_treeForest
      (isTreeForest_treeLocalRing_two_prod_three F)
  exact ⟨ht34, hnot1⟩

/-- `TreeLocalRing F 2 × TreeLocalRing F 3` has Krull dimension `1` and `7` prime ideals. -/
theorem ringKrullDim_and_natCard_treeLocalRing_two_prod_three (F : Type*) [Field F] :
    ringKrullDim (TreeLocalRing F 2 × TreeLocalRing F 3) = 1 ∧
      Nat.card (PrimeSpectrum (TreeLocalRing F 2 × TreeLocalRing F 3)) = 7 := by
  refine ⟨(tThreeQuarterSpace_and_not_t1Space_primeSpectrum_of_treeForest
    (isTreeForest_treeLocalRing_two_prod_three F)).2.1, ?_⟩
  rw [natCard_primeSpectrum_prod, TreeLocalRing.natCard_primeSpectrum,
    TreeLocalRing.natCard_primeSpectrum]

/-! ### 3. Examples $R_1 \times R_2$ and $R_1 \times R_{[2]}$ for $S_1^{-1}\mathbb{Z}$ and
$S_2^{-1}\mathbb{Z}$ -/

/-- Every element of `{2, 3}` is prime. -/
theorem primes_two_three : ∀ p ∈ ({2, 3} : Finset ℕ), p.Prime := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro p (rfl | rfl)
  · exact Nat.prime_two
  · exact Nat.prime_three

/-- Every element of `{2, 5, 7}` is prime. -/
theorem primes_two_five_seven : ∀ p ∈ ({2, 5, 7} : Finset ℕ), p.Prime := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro p (rfl | rfl | rfl)
  · exact Nat.prime_two
  · exact Nat.prime_five
  · decide

/-- Submonoid $S_1 = \{m \in \mathbb{Z} \mid \gcd(m, 6) = 1\}$ corresponding to `{2, 3}`. -/
def coprimeSixSubmonoid : Submonoid ℤ := coprimeSubmonoid {2, 3} primes_two_three

/-- Explicit unfolding of `coprimeSixSubmonoid`. -/
theorem coprimeSixSubmonoid_def :
    coprimeSixSubmonoid = coprimeSubmonoid {2, 3} primes_two_three := by rfl

/-- Membership in `coprimeSixSubmonoid` holds iff `Int.gcd m 6 = 1`. -/
@[simp]
theorem mem_coprimeSixSubmonoid_iff (m : ℤ) :
    m ∈ coprimeSixSubmonoid ↔ Int.gcd m 6 = 1 := by
  rw [coprimeSixSubmonoid_def, mem_coprimeSubmonoid_iff_gcd_eq_one]
  have hprod : (∏ p ∈ ({2, 3} : Finset ℕ), (p : ℤ)) = 6 := by decide
  rw [hprod]

/-- The localization $R_1 = S_1^{-1}\mathbb{Z}$ where
$S_1 = \{m \in \mathbb{Z} \mid \gcd(m, 6) = 1\}$. -/
abbrev intLocSix : Type := DualTreeIntLoc {2, 3} primes_two_three

/-- `intLocSix` is an integral domain. -/
instance instIsDomainIntLocSix : IsDomain intLocSix :=
  DualTreeIntLoc.isDomain {2, 3} primes_two_three (by decide)

/-- Explicit description `Spec(R₁) = {{0}, (2)R₁, (3)R₁}` of `PrimeSpectrum intLocSix`. -/
theorem primeSpectrum_intLocSix_eq (P : PrimeSpectrum intLocSix) :
    P.asIdeal = ⊥ ∨
      P.asIdeal = (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ intLocSix) ∨
      P.asIdeal = (Ideal.span {(3 : ℤ)}).map (algebraMap ℤ intLocSix) := by
  rcases DualTreeIntLoc.primeSpectrum_eq {2, 3} primes_two_three (by decide) P with
    rfl | ⟨⟨p, hp⟩, rfl⟩
  · exact Or.inl rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- Submonoid $S_2 = \{m \in \mathbb{Z} \mid \gcd(m, 70) = 1\}$ corresponding to `{2, 5, 7}`. -/
def coprimeSeventySubmonoid : Submonoid ℤ := coprimeSubmonoid {2, 5, 7} primes_two_five_seven

/-- Explicit unfolding of `coprimeSeventySubmonoid`. -/
theorem coprimeSeventySubmonoid_def :
    coprimeSeventySubmonoid = coprimeSubmonoid {2, 5, 7} primes_two_five_seven := by rfl

/-- Membership in `coprimeSeventySubmonoid` holds iff `Int.gcd m 70 = 1`. -/
@[simp]
theorem mem_coprimeSeventySubmonoid_iff (m : ℤ) :
    m ∈ coprimeSeventySubmonoid ↔ Int.gcd m 70 = 1 := by
  rw [coprimeSeventySubmonoid_def, mem_coprimeSubmonoid_iff_gcd_eq_one]
  have hprod : (∏ p ∈ ({2, 5, 7} : Finset ℕ), (p : ℤ)) = 70 := by decide
  rw [hprod]

/-- The localization $R_2 = S_2^{-1}\mathbb{Z}$ where
$S_2 = \{m \in \mathbb{Z} \mid \gcd(m, 70) = 1\}$. -/
abbrev intLocSeventy : Type := DualTreeIntLoc {2, 5, 7} primes_two_five_seven

/-- `intLocSeventy` is an integral domain. -/
instance instIsDomainIntLocSeventy : IsDomain intLocSeventy :=
  DualTreeIntLoc.isDomain {2, 5, 7} primes_two_five_seven (by decide)

/-- Explicit description `Spec(R₂) = {{0}, (2)R₂, (5)R₂, (7)R₂}` of
`PrimeSpectrum intLocSeventy`. -/
theorem primeSpectrum_intLocSeventy_eq (P : PrimeSpectrum intLocSeventy) :
    P.asIdeal = ⊥ ∨
      P.asIdeal = (Ideal.span {(2 : ℤ)}).map (algebraMap ℤ intLocSeventy) ∨
      P.asIdeal = (Ideal.span {(5 : ℤ)}).map (algebraMap ℤ intLocSeventy) ∨
      P.asIdeal = (Ideal.span {(7 : ℤ)}).map (algebraMap ℤ intLocSeventy) := by
  rcases DualTreeIntLoc.primeSpectrum_eq {2, 5, 7} primes_two_five_seven (by decide) P with
    rfl | ⟨⟨p, hp⟩, rfl⟩
  · exact Or.inl rfl
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

/-- `PrimeSpectrum intLocSix` has `3` elements and forms a dual-tree poset $\mathcal{V}_2$. -/
theorem isDualTreePoset_intLocSix :
    Nat.card (PrimeSpectrum intLocSix) = 3 ∧
      IsDualTreePoset 2 (Set.univ : Set (PrimeSpectrum intLocSix)) := by
  have hcard : ({2, 3} : Finset ℕ).card = 2 := by decide
  refine ⟨?_, ?_⟩
  · simpa [hcard] using DualTreeIntLoc.natCard_primeSpectrum {2, 3} primes_two_three (by decide)
  · simpa [hcard] using DualTreeIntLoc.isDualTreePoset_univ {2, 3} primes_two_three (by decide)

/-- `PrimeSpectrum intLocSeventy` has `4` elements and forms a dual-tree poset $\mathcal{V}_3$. -/
theorem isDualTreePoset_intLocSeventy :
    Nat.card (PrimeSpectrum intLocSeventy) = 4 ∧
      IsDualTreePoset 3 (Set.univ : Set (PrimeSpectrum intLocSeventy)) := by
  have hcard : ({2, 5, 7} : Finset ℕ).card = 3 := by decide
  refine ⟨?_, ?_⟩
  · simpa [hcard] using
      DualTreeIntLoc.natCard_primeSpectrum {2, 5, 7} primes_two_five_seven (by decide)
  · simpa [hcard] using
      DualTreeIntLoc.isDualTreePoset_univ {2, 5, 7} primes_two_five_seven (by decide)

/-- `PrimeSpectrum (intLocSix × intLocSeventy)` decomposes as the disjoint union
$\mathcal{V}_2 \sqcup \mathcal{V}_3$ of dual-tree order components. -/
theorem isDualTreeSummands_intLocSix_prod_intLocSeventy :
    IsDualTreePoset 2 (prodSpectrumLeft intLocSix intLocSeventy) ∧
      IsDualTreePoset 3 (prodSpectrumRight intLocSix intLocSeventy) :=
  ⟨isDualTreePoset_prodSpectrumLeft_iff.mpr isDualTreePoset_intLocSix.2,
    isDualTreePoset_prodSpectrumRight_iff.mpr isDualTreePoset_intLocSeventy.2⟩

/-- `PrimeSpectrum (intLocSix × intLocSeventy)` is $T_{\frac{1}{2}}$ and not $T_{\frac{3}{4}}$. -/
theorem tHalfSpace_and_not_tThreeQuarterSpace_intLocSix_prod_intLocSeventy :
    THalfSpace (PrimeSpectrum (intLocSix × intLocSeventy)) ∧
      ¬ TThreeQuarterSpace (PrimeSpectrum (intLocSix × intLocSeventy)) := by
  obtain ⟨hv₂, hv₃⟩ := isDualTreeSummands_intLocSix_prod_intLocSeventy
  have hforest : IsOrderComponentForest
      (fun S : Set (PrimeSpectrum (intLocSix × intLocSeventy)) ↦
        (∃ n, IsTreePoset n S) ∨ (∃ k, IsDualTreePoset k S)) :=
    isOrderComponentForest_prod (Or.inr ⟨2, hv₂⟩) (Or.inr ⟨3, hv₃⟩)
  exact (tHalfSpace_and_not_tThreeQuarterSpace_primeSpectrum_of_dualTree hforest
    ⟨2, prodSpectrumLeft intLocSix intLocSeventy,
      isOrderComponent_prodSpectrumLeft intLocSix intLocSeventy, hv₂⟩).2

/-- For any field `F`, `PrimeSpectrum (intLocSix × TreeLocalRing F 2)` decomposes as the disjoint
union $\mathcal{V}_2 \sqcup \mathcal{T}_2$ of a dual-tree component and a tree component. -/
theorem isDualTreeAndTreeSummands_intLocSix_prod_treeLocalRing (F : Type*) [Field F] :
    IsDualTreePoset 2 (prodSpectrumLeft intLocSix (TreeLocalRing F 2)) ∧
      IsTreePoset 2 (prodSpectrumRight intLocSix (TreeLocalRing F 2)) :=
  ⟨isDualTreePoset_prodSpectrumLeft_iff.mpr isDualTreePoset_intLocSix.2,
    isTreePoset_prodSpectrumRight_iff.mpr (TreeLocalRing.isTreePoset_univ F (by omega))⟩

/-- For any field `F`, `PrimeSpectrum (intLocSix × TreeLocalRing F 2)` is $T_{\frac{1}{2}}$ and
not $T_{\frac{3}{4}}$. -/
theorem tHalfSpace_and_not_tThreeQuarterSpace_intLocSix_prod_treeLocalRing (F : Type*) [Field F] :
    THalfSpace (PrimeSpectrum (intLocSix × TreeLocalRing F 2)) ∧
      ¬ TThreeQuarterSpace (PrimeSpectrum (intLocSix × TreeLocalRing F 2)) := by
  obtain ⟨hv₂, ht₂⟩ := isDualTreeAndTreeSummands_intLocSix_prod_treeLocalRing F
  have hforest : IsOrderComponentForest
      (fun S : Set (PrimeSpectrum (intLocSix × TreeLocalRing F 2)) ↦
        (∃ n, IsTreePoset n S) ∨ (∃ k, IsDualTreePoset k S)) :=
    isOrderComponentForest_prod (Or.inr ⟨2, hv₂⟩) (Or.inl ⟨2, ht₂⟩)
  exact (tHalfSpace_and_not_tThreeQuarterSpace_primeSpectrum_of_dualTree hforest
    ⟨2, prodSpectrumLeft intLocSix (TreeLocalRing F 2),
      isOrderComponent_prodSpectrumLeft intLocSix (TreeLocalRing F 2), hv₂⟩).2

end ProductExamples

end Papers.arxiv_2510_22355
