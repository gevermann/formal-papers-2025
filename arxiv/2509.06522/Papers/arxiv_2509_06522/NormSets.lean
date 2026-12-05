module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Shubham Gupta, and
Krishnarjun Krishnamoorthy, "Diophantine tuples and Integral Ideals of $\mathbb{Q}(\sqrt{d})$",
arXiv:2509.06522 (v1), https://arxiv.org/abs/2509.06522v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2509_06522.Defs
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Basic

import PaperLib.NumberTheory.QuadraticOrder.ConductorLattice.Discriminant
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Ideal-Norm Characterization and Structure of Diophantine Sets

Ideal-norm valuation characterizations, canonical inert-prime scaling radicals, prime-splitting
criteria for Diophantine pairs, concrete counterexamples at the prime $2$, and the structure theorem
for $D(n)$ Diophantine sets and tuples at fundamental discriminants $n$, formalizing Section 3 and
the first main theorem of Kalyan Chakraborty, Shubham Gupta, and Krishnarjun Krishnamoorthy,
*"Diophantine tuples and Integral Ideals of $\mathbb{Q}(\sqrt{d})$"* (`arXiv:2509.06522v1`).

## Main declarations

- **Quadratic ideal-norm valuation criterion & non-norm obstructions (`NumberField`,
  `QuadraticAlgebra`)**:
  - `NumberField.exists_absNorm_eq_iff_forall_isInertRatPrime_even`,
    `QuadraticAlgebra.exists_absNorm_eq_iff_forall_isInertRatPrime_even`: a positive natural number
    $t > 0$ is the absolute norm of an integral ideal of a quadratic number field $K$ if and only if
    every rational prime $q$ inert in $K$ divides $t$ to an even exponent.
  - `NumberField.absNorm_ne_of_isInertRatPrime_of_odd_padicValNat`,
    `NumberField.algebraNorm_rat_ne_of_isInertRatPrime_of_odd_padicValNat`: any $\kappa > 0$ with
    odd $q$-adic valuation at an inert prime $q$ lies outside the image of both the integral ideal
    norm and the rational field norm $\mathrm{N}_{K / \mathbb{Q}}$.
- **Inert odd-valuation radical & canonical Diophantine scale (`NumberField`, `Finset`)**:
  - `NumberField.inertOddRadical`, `NumberField.inertOddRadical_def`,
    `NumberField.inertOddRadical_pos`, `NumberField.instNeZeroInertOddRadical`,
    `NumberField.squarefree_inertOddRadical`, `NumberField.prime_dvd_inertOddRadical_iff`,
    `NumberField.inertOddRadical_dvd`: squarefree product of inert rational primes dividing $t$ to
    an odd power.
  - `Finset.inertOddRadical_eq_of_isDiophantineSet`, `Finset.diophantineNormScale`,
    `Finset.diophantineNormScale_def`, `Finset.diophantineNormScale_pos`,
    `Finset.instNeZeroDiophantineNormScale`, `Finset.diophantineNormScale_eq_inertOddRadical`,
    `Finset.diophantineNormScale_dvd`, `Finset.diophantineNormScale_eq_one_iff_isIdealNormSet`:
    invariance of the inert odd-valuation radical across any $D(n)$ Diophantine set $T$ and the
    associated scale $\kappa(T) \ge 1$.
- **Scaling decomposition, coprime/unit criteria, odd-prime splitting, and fundamental
  discriminants (`Int`, `QuadraticAlgebra`, `Finset`)**:
  - `Finset.IsDiophantineSet.isIdealNormSet_or_exists_scale`,
    `Finset.IsDiophantineTuple.isIdealNormTuple_or_exists_scale`: every $D(n)$ set or $m$-tuple is
    either an ideal-norm set/tuple or $\kappa$ times a rational-modulus $D(n / \kappa^2)$
    ideal-norm set for a constant $\kappa > 1$ outside the norm image.
  - `Finset.IsDiophantineSet.isIdealNormSet_of_gcd_eq_one`,
    `Finset.IsDiophantineTuple.isIdealNormTuple_of_gcd_eq_one`,
    `Finset.IsDiophantineSet.isIdealNormSet_of_one_mem`,
    `Finset.IsDiophantineTuple.isIdealNormTuple_of_one_mem`: coprime $D(n)$ sets/tuples and $D(n)$
    sets/tuples containing $1$ are ideal-norm sets/tuples.
  - `Finset.isSplitRatPrime_of_isDiophantineSet_pair`,
    `Finset.isSplitRatPrime_of_isDiophantineTuple_pair`, `Finset.isDiophantineSet_pair_mul`,
    `Finset.isDiophantineTuple_pair_mul`: any odd prime $p \mid t_1 t_2$ coprime to $n$ for a
    $D(n)$ pair $\{t_1, t_2\}$ splits completely in $\mathbb{Q}(\sqrt{n})$, while scaling $\{t_1,
    t_2\}$ by $p > 0$ yields a $D(n p^2)$ pair.
  - `QuadraticAlgebra.isInertRatPrime_two_of_squarefree_of_mod_eight_eq_five`,
    `Int.not_isSquare_five`, `Int.instFactNotIsSquareFive`, `Int.not_isSquare_thirteen`,
    `Int.instFactNotIsSquareThirteen`, `Finset.example_neg_three_pair_two_six`,
    `Finset.example_five_pair_two_ten`, `Finset.example_thirteen_triple_two_six_eighteen`:
    inertness of $2$ for squarefree $d \equiv 5 \pmod{8}$ and concrete $2$-divisible non-norm
    Diophantine sets for $n \in \{-3, 5, 13\}$.
  - `Finset.diophantineNormScale_eq_one_or_two_of_isFundamentalDiscr`,
    `Finset.diophantineNormScale_eq_one_or_two_of_isFundamentalDiscr_of_ne_one`,
    `Finset.IsDiophantineSet.isIdealNormSet_or_even_div_two`,
    `Finset.IsDiophantineSet.isIdealNormSet_or_even_div_two_of_ne_one`,
    `Finset.IsDiophantineTuple.isIdealNormTuple_or_even_div_two`,
    `Finset.IsDiophantineTuple.isIdealNormTuple_or_even_div_two_of_ne_one`,
    `Finset.IsDiophantineSet.exists_one_or_two_mul_absNorm`,
    `Finset.IsDiophantineSet.exists_one_or_two_mul_absNorm_of_ne_one`,
    `Finset.IsDiophantineTuple.exists_one_or_two_mul_absNorm`,
    `Finset.IsDiophantineTuple.exists_one_or_two_mul_absNorm_of_ne_one`,
    `Finset.IsDiophantineSet.isIdealNormSet_of_not_isInertRatPrime_two`,
    `Finset.IsDiophantineSet.isIdealNormSet_of_not_isInertRatPrime_two_of_ne_one`,
    `Finset.IsDiophantineTuple.isIdealNormTuple_of_not_isInertRatPrime_two`,
    `Finset.IsDiophantineTuple.isIdealNormTuple_of_not_isInertRatPrime_two_of_ne_one`: structure of
    $D(n)$ sets and $m$-tuples ($m \ge 2$) when $n$ is a fundamental discriminant.

## Source correspondence

- Abstract (`KSK.tex`, lines 91–93): `Finset.IsDiophantineTuple.exists_one_or_two_mul_absNorm`,
  `Finset.IsDiophantineTuple.exists_one_or_two_mul_absNorm_of_ne_one`,
  `Finset.IsDiophantineSet.exists_one_or_two_mul_absNorm`,
  `Finset.IsDiophantineSet.exists_one_or_two_mul_absNorm_of_ne_one`
- Section 1.1 & Section 3 (`\label{Theorem "Every tuple is a norm tuple"}`, lines 120–122,
  236–238): `Finset.IsDiophantineTuple.isIdealNormTuple_or_even_div_two`,
  `Finset.IsDiophantineTuple.isIdealNormTuple_or_even_div_two_of_ne_one`,
  `Finset.IsDiophantineSet.isIdealNormSet_or_even_div_two`,
  `Finset.IsDiophantineSet.isIdealNormSet_or_even_div_two_of_ne_one`
- Section 3:
  - Lemma 3 (`\label{Lemma "Norm Forms"}`, lines 170–176):
    `Finset.IsDiophantineSet.isIdealNormSet_or_exists_scale`,
    `Finset.IsDiophantineTuple.isIdealNormTuple_or_exists_scale`
  - Corollary 1 (`\label{Corollary "Norm Tuple"}`, lines 184–187):
    `Finset.IsDiophantineSet.isIdealNormSet_of_gcd_eq_one`,
    `Finset.IsDiophantineTuple.isIdealNormTuple_of_gcd_eq_one`
  - Corollary 2 (`KSK.tex`, lines 189–191):
    `Finset.IsDiophantineSet.isIdealNormSet_of_one_mem`,
    `Finset.IsDiophantineTuple.isIdealNormTuple_of_one_mem`
  - Lemma 4 (`\label{Lemma "Every tuple is norm"}`, lines 198–218):
    `Finset.isSplitRatPrime_of_isDiophantineSet_pair`,
    `Finset.isSplitRatPrime_of_isDiophantineTuple_pair`
  - Remark 3 (`KSK.tex`, lines 220–222):
    `Finset.isDiophantineSet_pair_mul`, `Finset.isDiophantineTuple_pair_mul`
  - Example 1 (`KSK.tex`, lines 224–226):
    `Int.not_isSquare_five`, `Int.instFactNotIsSquareFive`, `Int.not_isSquare_thirteen`,
    `Int.instFactNotIsSquareThirteen`, `Finset.example_neg_three_pair_two_six`,
    `Finset.example_five_pair_two_ten`, `Finset.example_thirteen_triple_two_six_eighteen`
  - Corollary 3 (`\label{Corollary "Norm tuples fundamental discriminant"}`, lines 228–234):
    `Finset.diophantineNormScale_eq_one_or_two_of_isFundamentalDiscr`,
    `Finset.diophantineNormScale_eq_one_or_two_of_isFundamentalDiscr_of_ne_one`
  - Corollary 4 (`KSK.tex`, lines 240–242):
    `Finset.IsDiophantineSet.isIdealNormSet_of_not_isInertRatPrime_two`,
    `Finset.IsDiophantineSet.isIdealNormSet_of_not_isInertRatPrime_two_of_ne_one`,
    `Finset.IsDiophantineTuple.isIdealNormTuple_of_not_isInertRatPrime_two`,
    `Finset.IsDiophantineTuple.isIdealNormTuple_of_not_isInertRatPrime_two_of_ne_one`

## Formalization Notes

None.
-/

namespace Papers.arxiv_2509_06522

public section

open _root_.NumberField _root_.QuadraticAlgebra
open scoped NumberField Papers.arxiv_2509_06522 Papers.arxiv_2509_06522.NumberField
  Papers.arxiv_2509_06522.Finset Papers.arxiv_2509_06522.Int

/-! ### 1. Quadratic ideal-norm valuation criterion and non-norm obstructions -/

namespace NumberField

private lemma even_padicValNat_absNorm_of_isInertRatPrime {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {q : ℕ} (hq : IsInertRatPrime K q) (I : Ideal (𝓞 K)) :
    Even (padicValNat q (Ideal.absNorm I)) := by
  have : Fact q.Prime := ⟨hq.prime⟩
  let _ : Algebra.IsQuadraticExtension ℚ K := ⟨hK⟩
  simp_rw [Nat.padicValNat_def]
  refine WfDvdMonoid.induction_on_irreducible I ?_ ?_ ?_
  · rw [map_zero, multiplicity_zero_right]
    exact ⟨0, rfl⟩
  · intro J hJ
    rw [Ideal.isUnit_iff.mp hJ, ← Ideal.one_eq_top, map_one, multiplicity_one_right]
    exact ⟨0, rfl⟩
  · intro J P hJ0 hP ih
    have hP0 : P ≠ ⊥ := hP.ne_zero
    have hPnorm0 : Ideal.absNorm P ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hP0
    have hJnorm0 : Ideal.absNorm J ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hJ0
    rw [map_mul, Nat.multiplicity_mul hPnorm0 hJnorm0]
    refine Even.add ?_ ih
    have hPprime : P.IsPrime :=
      Ideal.isPrime_of_prime (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP)
    let 𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨P, hPprime, hP0⟩
    have hnormP : Ideal.absNorm P = TauCeti.rationalPrimeBelow 𝔭 ^ P.inertiaDeg ℤ :=
      TauCeti.absNorm_eq_rationalPrimeBelow_pow 𝔭
    rw [hnormP]
    by_cases hpq : TauCeti.rationalPrimeBelow 𝔭 = q
    · have hunder : P.under ℤ = Ideal.span {(q : ℤ)} := by
        simpa [hpq] using TauCeti.under_eq_span_rationalPrimeBelow 𝔭
      let _ : P.IsPrime := hPprime
      let _ : P.LiesOver (Ideal.span {(q : ℤ)}) := ⟨hunder.symm⟩
      have hf : P.inertiaDeg ℤ = 2 := by
        rw [← Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(q : ℤ)}) P (K ≃ₐ[ℚ] K),
          hq.inertiaDegIn_eq_finrank, hK]
      rw [hpq, hf, Nat.multiplicity_prime_pow]
      exact ⟨1, rfl⟩
    · have hndvd : ¬ q ∣ TauCeti.rationalPrimeBelow 𝔭 ^ P.inertiaDeg ℤ := by
        intro hdvd
        have hqp : q ∣ TauCeti.rationalPrimeBelow 𝔭 := hq.prime.dvd_of_dvd_pow hdvd
        exact hpq ((Nat.prime_dvd_prime_iff_eq hq.prime
          (TauCeti.prime_rationalPrimeBelow 𝔭)).mp hqp).symm
      rw [multiplicity_eq_zero_of_not_dvd hndvd]
      exact ⟨0, rfl⟩

private lemma exists_absNorm_eq_prime_of_not_isInertRatPrime {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime) (hnot : ¬ IsInertRatPrime K p) :
    ∃ P : Ideal (𝓞 K), Ideal.absNorm P = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨P, hPprime, hPover⟩⟩ :=
    (inferInstance : Nonempty ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)))
  let _ := hPprime
  let _ := hPover
  by_cases hram : p ∈ _root_.NumberField.ramifiedPrimes K
  · exact ⟨P, absNorm_eq_of_mem_ramifiedPrimes hK hram P⟩
  · have hsplit : IsSplitRatPrime K p :=
      (isInertRatPrime_or_isSplitRatPrime_of_notMem_ramifiedPrimes hK hp hram).resolve_left hnot
    exact ⟨P, Ideal.absNorm_eq_of_ncard_primesOver_eq_finrank P hsplit.ncard_primesOver⟩

/-- In a quadratic number field $K$ ($[K : \mathbb{Q}] = 2$), a positive natural number $t > 0$ is
the absolute norm of an integral ideal of $\mathcal{O}_K$ if and only if every rational prime $q$
inert in $K$ divides $t$ to an even exponent. -/
theorem exists_absNorm_eq_iff_forall_isInertRatPrime_even {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {t : ℕ} (ht : 0 < t) :
    (∃ I : Ideal (𝓞 K), Ideal.absNorm I = t) ↔
      ∀ q : ℕ, IsInertRatPrime K q → Even (padicValNat q t) := by
  constructor
  · rintro ⟨I, rfl⟩ q hq
    exact even_padicValNat_absNorm_of_isInertRatPrime hK hq I
  · revert ht
    refine Nat.strong_induction_on t fun m ih hm h_even ↦ ?_
    by_cases hm1 : m = 1
    · exact ⟨⊤, by rw [hm1, ← Ideal.one_eq_top, map_one]⟩
    · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      have : Fact p.Prime := ⟨hp⟩
      by_cases hpin : IsInertRatPrime K p
      · have hpos_val : 1 ≤ padicValNat p m := by
          rw [Nat.padicValNat_def]
          exact one_le_multiplicity_of_dvd hm.ne' hpm
        obtain ⟨k, hk⟩ := h_even p hpin
        have h2le : 2 ≤ padicValNat p m := by omega
        have hp2dvd : p ^ 2 ∣ m := by
          rw [Nat.padicValNat_def] at h2le
          exact (multiplicity_dvd_iff_le hm.ne').mpr h2le
        obtain ⟨m', hm'⟩ := hp2dvd
        have hm'pos : 0 < m' := by
          by_contra hle
          simp only [not_lt, Nat.le_zero] at hle
          rw [hle, mul_zero] at hm'
          omega
        have hm'lt : m' < m := by
          have hp2gt : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt two_ne_zero
          nlinarith
        have hm'_even : ∀ q : ℕ, IsInertRatPrime K q → Even (padicValNat q m') := by
          intro q hq
          have : Fact q.Prime := ⟨hq.prime⟩
          have hval : padicValNat q m = 2 * padicValNat q p + padicValNat q m' := by
            simp_rw [Nat.padicValNat_def]
            rw [hm', Nat.multiplicity_mul (pow_ne_zero 2 hp.ne_zero) hm'pos.ne',
              sq, Nat.multiplicity_mul hp.ne_zero hp.ne_zero, two_mul]
          have hqeven := h_even q hq
          rw [hval, Nat.even_add] at hqeven
          exact hqeven.mp ⟨padicValNat q p, two_mul _⟩
        obtain ⟨J, hJ⟩ := ih m' hm'lt hm'pos hm'_even
        refine ⟨Ideal.span {(p : 𝓞 K)} * J, ?_⟩
        rw [map_mul, Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK, hJ, ← hm']
      · obtain ⟨P, hP⟩ := exists_absNorm_eq_prime_of_not_isInertRatPrime hK hp hpin
        obtain ⟨m', hm'⟩ := hpm
        have hm'pos : 0 < m' := by
          by_contra hle
          simp only [not_lt, Nat.le_zero] at hle
          rw [hle, mul_zero] at hm'
          omega
        have hm'lt : m' < m := by
          have hpgt : 1 < p := hp.one_lt
          nlinarith
        have hm'_even : ∀ q : ℕ, IsInertRatPrime K q → Even (padicValNat q m') := by
          intro q hq
          have : Fact q.Prime := ⟨hq.prime⟩
          have hqp : q ≠ p := fun h ↦ hpin (h ▸ hq)
          have hndvd : ¬ q ∣ p := fun hd ↦
            hqp ((Nat.prime_dvd_prime_iff_eq hq.prime hp).mp hd)
          have hval : padicValNat q m = padicValNat q m' := by
            simp_rw [Nat.padicValNat_def]
            rw [hm', Nat.multiplicity_mul hp.ne_zero hm'pos.ne',
              multiplicity_eq_zero_of_not_dvd hndvd, zero_add]
          exact hval ▸ h_even q hq
        obtain ⟨J, hJ⟩ := ih m' hm'lt hm'pos hm'_even
        exact ⟨P * J, by rw [map_mul, hP, hJ, ← hm']⟩

/-- In a quadratic number field $K$ ($[K : \mathbb{Q}] = 2$), if a rational prime $q$ is inert in
$K$ and divides $\kappa > 0$ to an odd exponent, then no integral ideal of $\mathcal{O}_K$ has
absolute norm $\kappa$. -/
theorem absNorm_ne_of_isInertRatPrime_of_odd_padicValNat {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {q κ : ℕ} (hq : IsInertRatPrime K q) (hκ : 0 < κ)
    (hodd : Odd (padicValNat q κ)) (I : Ideal (𝓞 K)) :
    Ideal.absNorm I ≠ κ := by
  intro hI
  have heven := (exists_absNorm_eq_iff_forall_isInertRatPrime_even hK hκ).mp ⟨I, hI⟩ q hq
  exact Nat.not_even_iff_odd.mpr hodd heven

/-- In a quadratic number field $K$ ($[K : \mathbb{Q}] = 2$), if a rational prime $q$ is inert in
$K$ and divides $\kappa > 0$ to an odd exponent, then no element $x \in K$ has field norm
$\mathrm{N}_{K / \mathbb{Q}}(x) = \kappa$. -/
theorem algebraNorm_rat_ne_of_isInertRatPrime_of_odd_padicValNat {K : Type*} [Field K]
    [NumberField K] (hK : Module.finrank ℚ K = 2) {q κ : ℕ} (hq : IsInertRatPrime K q)
    (hκ : 0 < κ) (hodd : Odd (padicValNat q κ)) (x : K) :
    Algebra.norm ℚ x ≠ (κ : ℚ) := by
  intro hx
  have : Fact q.Prime := ⟨hq.prime⟩
  obtain ⟨α, β, hβmem, hdiv⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hβ0 : β ≠ 0 := nonZeroDivisors.ne_zero hβmem
  have hβK0 : algebraMap (𝓞 K) K β ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors (algebraMap (𝓞 K) K)
      (IsFractionRing.injective (𝓞 K) K) hβmem
  have hmulK : algebraMap (𝓞 K) K α = x * algebraMap (𝓞 K) K β :=
    (div_eq_iff hβK0).mp hdiv
  have hnormQ : (Algebra.norm ℤ α : ℚ) = (κ : ℚ) * (Algebra.norm ℤ β : ℚ) := by
    rw [Algebra.coe_norm_int, Algebra.coe_norm_int, RingOfIntegers.coe_eq_algebraMap,
      RingOfIntegers.coe_eq_algebraMap, hmulK, map_mul, hx]
  have hnormZ : Algebra.norm ℤ α = (κ : ℤ) * Algebra.norm ℤ β := by
    exact_mod_cast hnormQ
  have hnormNat :
      Ideal.absNorm (Ideal.span {α}) = κ * Ideal.absNorm (Ideal.span {β}) := by
    rw [Ideal.absNorm_span_singleton, Ideal.absNorm_span_singleton, hnormZ, Int.natAbs_mul,
      Int.natAbs_natCast]
  have hspanβ : Ideal.span {β} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hβ0
  have hnormβ0 : Ideal.absNorm (Ideal.span {β}) ≠ 0 :=
    mt Ideal.absNorm_eq_zero_iff.mp hspanβ
  have hevenα := even_padicValNat_absNorm_of_isInertRatPrime hK hq (Ideal.span {α})
  have hevenβ := even_padicValNat_absNorm_of_isInertRatPrime hK hq (Ideal.span {β})
  rw [hnormNat, Nat.padicValNat_def, Nat.multiplicity_mul hκ.ne' hnormβ0,
    ← Nat.padicValNat_def, ← Nat.padicValNat_def] at hevenα
  exact Nat.not_even_iff_odd.mpr hodd ((Nat.even_add.mp hevenα).mpr hevenβ)

end NumberField

namespace QuadraticAlgebra

/-- For a non-square integer $n \in \mathbb{Z}$, a positive natural number $t > 0$ is the absolute
norm of an integral ideal of $\mathcal{O}_{\mathbb{Q}(\sqrt{n})}$ if and only if every rational
prime $q$ inert in $\mathbb{Q}(\sqrt{n})$ divides $t$ to an even exponent. -/
theorem exists_absNorm_eq_iff_forall_isInertRatPrime_even {n : ℤ} [Fact (¬ IsSquare n)]
    {t : ℕ} (ht : 0 < t) :
    (∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)), Ideal.absNorm I = t) ↔
      ∀ q : ℕ, NumberField.IsInertRatPrime (QuadraticAlgebra ℚ (n : ℚ) 0) q →
        Even (padicValNat q t) :=
  NumberField.exists_absNorm_eq_iff_forall_isInertRatPrime_even (finrank_eq_two (n : ℚ) 0) ht

end QuadraticAlgebra

/-! ### 2. Inert odd-valuation radical and canonical Diophantine scale -/

namespace NumberField

/-- For a field $K$ and a natural number $t$, the squarefree product of all rational primes $q$
dividing $t$ that are inert in $K$ and divide $t$ to an odd exponent (equal to $1$ when $t = 0$ or
no such prime exists). -/
noncomputable def inertOddRadical (K : Type*) [Field K] (t : ℕ) : ℕ := by
  classical
  exact (t.primeFactors.filter fun q ↦ IsInertRatPrime K q ∧ Odd (padicValNat q t)).prod id

/-- Unfolding identity for `NumberField.inertOddRadical`. -/
theorem inertOddRadical_def (K : Type*) [Field K] (t : ℕ) :
    let _ := Classical.propDecidable
    inertOddRadical K t =
      (t.primeFactors.filter fun q ↦ IsInertRatPrime K q ∧ Odd (padicValNat q t)).prod id := by
  intro
  rw [inertOddRadical]
  congr

private lemma prime_dvd_prod_id_iff {s : Finset ℕ} {p : ℕ} (hp : p.Prime) :
    p ∣ s.prod id ↔ ∃ q ∈ s, p ∣ q := by
  classical
  refine _root_.Finset.induction_on s ?_ ?_
  · simp [hp.ne_one]
  · intro a u hau ih
    rw [_root_.Finset.prod_insert hau, hp.dvd_mul, ih, id_eq]
    simp only [_root_.Finset.mem_insert, exists_eq_or_imp]

private lemma mem_filter_inertOddRadical_iff {K : Type*} [Field K] {t q : ℕ}
    [DecidablePred fun p : ℕ ↦ IsInertRatPrime K p ∧ Odd (padicValNat p t)] :
    q ∈ t.primeFactors.filter (fun p ↦ IsInertRatPrime K p ∧ Odd (padicValNat p t)) ↔
      IsInertRatPrime K q ∧ Odd (padicValNat q t) := by
  rw [_root_.Finset.mem_filter, Nat.mem_primeFactors]
  refine ⟨fun h ↦ h.2, fun ⟨hq, hodd⟩ ↦ ⟨⟨hq.prime, ?_, ?_⟩, hq, hodd⟩⟩
  · by_contra hndvd
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvd] at hodd
    exact Nat.not_odd_zero hodd
  · rintro rfl
    rw [Nat.padicValNat_def, multiplicity_zero_right] at hodd
    exact Nat.not_odd_zero hodd

/-- The inert odd-valuation radical `NumberField.inertOddRadical K t` is always strictly
positive. -/
theorem inertOddRadical_pos (K : Type*) [Field K] (t : ℕ) : 0 < inertOddRadical K t := by
  classical
  rw [inertOddRadical]
  exact _root_.Finset.prod_pos fun q hq ↦
    (Nat.prime_of_mem_primeFactors (_root_.Finset.mem_filter.mp hq).1).pos

/-- Typeclass synthesis of `NeZero (NumberField.inertOddRadical K t)`. -/
scoped instance instNeZeroInertOddRadical (K : Type*) [Field K]
    (t : ℕ) : NeZero (inertOddRadical K t) :=
  ⟨(inertOddRadical_pos K t).ne'⟩

/-- The inert odd-valuation radical `NumberField.inertOddRadical K t` is squarefree. -/
theorem squarefree_inertOddRadical (K : Type*) [Field K] (t : ℕ) :
    Squarefree (inertOddRadical K t) := by
  classical
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdvd
  rw [inertOddRadical] at hdvd
  let s := t.primeFactors.filter fun q ↦ IsInertRatPrime K q ∧ Odd (padicValNat q t)
  have hp_dvd_prod : p ∣ s.prod id := (dvd_mul_right p p).trans hdvd
  obtain ⟨q, hqs, hpq⟩ := (prime_dvd_prod_id_iff hp).mp hp_dvd_prod
  have hqprime : q.Prime := (mem_filter_inertOddRadical_iff.mp hqs).1.prime
  obtain rfl : p = q := (Nat.prime_dvd_prime_iff_eq hp hqprime).mp hpq
  rw [← _root_.Finset.mul_prod_erase s id hqs] at hdvd
  have hp_erase : p ∣ (s.erase p).prod id := Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd
  obtain ⟨q', hq's, hpq'⟩ := (prime_dvd_prod_id_iff hp).mp hp_erase
  have hq'prime : q'.Prime :=
    (mem_filter_inertOddRadical_iff.mp (_root_.Finset.mem_of_mem_erase hq's)).1.prime
  have heq : p = q' := (Nat.prime_dvd_prime_iff_eq hp hq'prime).mp hpq'
  exact (_root_.Finset.ne_of_mem_erase hq's) heq.symm

/-- A prime $p$ divides `NumberField.inertOddRadical K t` if and only if $p$ is inert in $K$ and
divides $t$ to an odd exponent. -/
theorem prime_dvd_inertOddRadical_iff {K : Type*} [Field K] {t p : ℕ} (hp : p.Prime) :
    p ∣ inertOddRadical K t ↔ IsInertRatPrime K p ∧ Odd (padicValNat p t) := by
  classical
  rw [inertOddRadical, prime_dvd_prod_id_iff hp]
  refine ⟨?_, fun h ↦ ⟨p, mem_filter_inertOddRadical_iff.mpr h, dvd_rfl⟩⟩
  rintro ⟨q, hqs, hpq⟩
  have hq := mem_filter_inertOddRadical_iff.mp hqs
  obtain rfl : p = q := (Nat.prime_dvd_prime_iff_eq hp hq.1.prime).mp hpq
  exact hq

/-- The inert odd-valuation radical `NumberField.inertOddRadical K t` divides $t$. -/
theorem inertOddRadical_dvd (K : Type*) [Field K] (t : ℕ) : inertOddRadical K t ∣ t := by
  classical
  rw [inertOddRadical]
  have hsub :
      (t.primeFactors.filter fun q ↦ IsInertRatPrime K q ∧ Odd (padicValNat q t)) ⊆
        t.primeFactors :=
    _root_.Finset.filter_subset _ _
  revert hsub
  refine _root_.Finset.induction_on
    (t.primeFactors.filter fun q ↦ IsInertRatPrime K q ∧ Odd (padicValNat q t)) ?_ ?_
  · intro _
    exact one_dvd t
  · intro a u hau ih hsub
    rw [_root_.Finset.prod_insert hau, id_eq]
    have hat : a ∈ t.primeFactors := hsub (_root_.Finset.mem_insert_self a u)
    have haprime : a.Prime := Nat.prime_of_mem_primeFactors hat
    have hadvd : a ∣ t := Nat.dvd_of_mem_primeFactors hat
    have hudvd : u.prod id ∣ t := ih ((_root_.Finset.subset_insert a u).trans hsub)
    have hcop : a.Coprime (u.prod id) := by
      refine haprime.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      obtain ⟨q, hqu, haq⟩ := (prime_dvd_prod_id_iff haprime).mp hdvd
      have hqprime : q.Prime :=
        Nat.prime_of_mem_primeFactors (hsub (_root_.Finset.mem_insert_of_mem hqu))
      have heq : a = q := (Nat.prime_dvd_prime_iff_eq haprime hqprime).mp haq
      exact hau (heq ▸ hqu)
    exact hcop.mul_dvd_of_dvd_of_dvd hadvd hudvd

private lemma padicValNat_inertOddRadical_of_odd {K : Type*} [Field K] {t q : ℕ}
    (hq : IsInertRatPrime K q) (hodd : Odd (padicValNat q t)) :
    padicValNat q (inertOddRadical K t) = 1 := by
  have : Fact q.Prime := ⟨hq.prime⟩
  have hdvd : q ∣ inertOddRadical K t := (prime_dvd_inertOddRadical_iff hq.prime).mpr ⟨hq, hodd⟩
  have hge : 1 ≤ padicValNat q (inertOddRadical K t) := by
    rw [Nat.padicValNat_def]
    exact one_le_multiplicity_of_dvd (inertOddRadical_pos K t).ne' hdvd
  have hle : padicValNat q (inertOddRadical K t) ≤ 1 := by
    by_contra hgt
    have h2le : 2 ≤ multiplicity q (inertOddRadical K t) := by
      rw [← Nat.padicValNat_def]
      omega
    have hq2 : q ^ 2 ∣ inertOddRadical K t :=
      (multiplicity_dvd_iff_le (inertOddRadical_pos K t).ne').mpr h2le
    rw [sq] at hq2
    exact Nat.squarefree_iff_prime_squarefree.mp (squarefree_inertOddRadical K t) q hq.prime hq2
  omega

private lemma exists_absNorm_div_inertOddRadical {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {t : ℕ} (ht : 0 < t) :
    ∃ I : Ideal (𝓞 K), Ideal.absNorm I = t / inertOddRadical K t := by
  have hdvd : inertOddRadical K t ∣ t := inertOddRadical_dvd K t
  have hpos : 0 < t / inertOddRadical K t :=
    Nat.div_pos (Nat.le_of_dvd ht hdvd) (inertOddRadical_pos K t)
  refine (exists_absNorm_eq_iff_forall_isInertRatPrime_even hK hpos).mpr fun q hq ↦ ?_
  have : Fact q.Prime := ⟨hq.prime⟩
  have hmul : inertOddRadical K t * (t / inertOddRadical K t) = t := Nat.mul_div_cancel' hdvd
  have hval : padicValNat q t =
      padicValNat q (inertOddRadical K t) + padicValNat q (t / inertOddRadical K t) := by
    simp_rw [Nat.padicValNat_def]
    conv_lhs => rw [← hmul]
    exact Nat.multiplicity_mul (inertOddRadical_pos K t).ne' hpos.ne'
  by_cases hodd : Odd (padicValNat q t)
  · rw [padicValNat_inertOddRadical_of_odd hq hodd] at hval
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k, by omega⟩
  · have hndvd : ¬ q ∣ inertOddRadical K t := fun hd ↦
      hodd ((prime_dvd_inertOddRadical_iff hq.prime).mp hd).2
    have h0 : padicValNat q (inertOddRadical K t) = 0 := by
      rw [Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd hndvd
    rw [h0, zero_add] at hval
    exact hval ▸ Nat.not_odd_iff_even.mp hodd

private lemma inertOddRadical_eq_one_iff_exists_absNorm {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {t : ℕ} (ht : 0 < t) :
    inertOddRadical K t = 1 ↔ ∃ I : Ideal (𝓞 K), Ideal.absNorm I = t := by
  rw [exists_absNorm_eq_iff_forall_isInertRatPrime_even hK ht]
  constructor
  · intro h1 q hq
    by_contra hneven
    have hodd : Odd (padicValNat q t) := Nat.not_even_iff_odd.mp hneven
    have hdvd : q ∣ inertOddRadical K t := (prime_dvd_inertOddRadical_iff hq.prime).mpr ⟨hq, hodd⟩
    rw [h1] at hdvd
    exact hq.prime.ne_one (Nat.dvd_one.mp hdvd)
  · intro heven
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    obtain ⟨hpin, hodd⟩ := (prime_dvd_inertOddRadical_iff hp).mp hpdvd
    exact Nat.not_even_iff_odd.mpr hodd (heven p hpin)

end NumberField

namespace Finset

/-- Across any $D(n)$ Diophantine set $T$ (with non-square $n \in \mathbb{Z}$), every element of $T$
has the same inert odd-valuation radical in $\mathbb{Q}(\sqrt{n})$. -/
theorem inertOddRadical_eq_of_isDiophantineSet {n : ℤ} [Fact (¬ IsSquare n)] {T : Finset ℕ}
    (hT : T.IsDiophantineSet n) {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) :
    NumberField.inertOddRadical (QuadraticAlgebra ℚ (n : ℚ) 0) a =
      NumberField.inertOddRadical (QuadraticAlgebra ℚ (n : ℚ) 0) b := by
  classical
  by_cases hab : a = b
  · rw [hab]
  · let K := QuadraticAlgebra ℚ (n : ℚ) 0
    have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (n : ℚ) 0
    have hapos : 0 < a := hT.pos ha
    have hbpos : 0 < b := hT.pos hb
    obtain ⟨r, hr⟩ := hT.isSquare_of_ne ha hb hab
    have hrsq : (a : ℤ) * (b : ℤ) + n = r ^ 2 := by linear_combination hr
    obtain ⟨α, _, _, hnm⟩ := QuadraticAlgebra.mul_add_eq_sq_iff_exists_ringOfIntegers.mp hrsq
    have hnorm_ab : Ideal.absNorm (Ideal.span {α}) = a * b := by
      rw [Ideal.absNorm_span_singleton, hnm, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    have heven_ab :=
      (NumberField.exists_absNorm_eq_iff_forall_isInertRatPrime_even hK
        (Nat.mul_pos hapos hbpos)).mp ⟨Ideal.span {α}, hnorm_ab⟩
    rw [NumberField.inertOddRadical, NumberField.inertOddRadical]
    refine congrArg (fun s : Finset ℕ ↦ s.prod id) (_root_.Finset.ext fun q ↦ ?_)
    rw [NumberField.mem_filter_inertOddRadical_iff, NumberField.mem_filter_inertOddRadical_iff]
    refine and_congr_right fun hq ↦ ?_
    have : Fact q.Prime := ⟨hq.prime⟩
    have hqeven := heven_ab q hq
    rw [Nat.padicValNat_def, Nat.multiplicity_mul hapos.ne' hbpos.ne',
      ← Nat.padicValNat_def, ← Nat.padicValNat_def] at hqeven
    rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd]
    exact not_congr (Nat.even_add.mp hqeven)

/-- Canonical scaling radical $\kappa \ge 1$ of a finite set $T \subset \mathbb{N}$ at a non-square
modulus $n \in \mathbb{Z}$, defined on nonempty $T$ as the inert odd-valuation radical of $\min T$
in $\mathbb{Q}(\sqrt{n})$ and equal to $1$ on $\emptyset$. -/
noncomputable def diophantineNormScale (n : ℤ) [Fact (¬ IsSquare n)] (T : Finset ℕ) : ℕ :=
  if h : T.Nonempty then
    NumberField.inertOddRadical (QuadraticAlgebra ℚ (n : ℚ) 0) (T.min' h)
  else 1

/-- Unfolding identity for `Finset.diophantineNormScale`. -/
theorem diophantineNormScale_def (n : ℤ) [Fact (¬ IsSquare n)] (T : Finset ℕ) :
    diophantineNormScale n T =
      if h : T.Nonempty then
        NumberField.inertOddRadical (QuadraticAlgebra ℚ (n : ℚ) 0) (T.min' h)
      else 1 := by
  rfl

/-- `Finset.diophantineNormScale n T` is strictly positive for all $n$ and $T$. -/
theorem diophantineNormScale_pos (n : ℤ) [Fact (¬ IsSquare n)] (T : Finset ℕ) :
    0 < diophantineNormScale n T := by
  rw [diophantineNormScale_def]
  split_ifs with h
  · exact NumberField.inertOddRadical_pos _ _
  · exact zero_lt_one

/-- Typeclass synthesis of `NeZero (Finset.diophantineNormScale n T)`. -/
scoped instance instNeZeroDiophantineNormScale (n : ℤ)
    [Fact (¬ IsSquare n)] (T : Finset ℕ) : NeZero (diophantineNormScale n T) :=
  ⟨(diophantineNormScale_pos n T).ne'⟩

/-- For any element $t \in T$ of a $D(n)$ Diophantine set $T$, `diophantineNormScale n T` coincides
with `NumberField.inertOddRadical (QuadraticAlgebra ℚ (n : ℚ) 0) t`. -/
theorem diophantineNormScale_eq_inertOddRadical {n : ℤ} [Fact (¬ IsSquare n)] {T : Finset ℕ}
    (hT : T.IsDiophantineSet n) {t : ℕ} (ht : t ∈ T) :
    diophantineNormScale n T =
      NumberField.inertOddRadical (QuadraticAlgebra ℚ (n : ℚ) 0) t := by
  have hne : T.Nonempty := ⟨t, ht⟩
  rw [diophantineNormScale_def, dite_eq_left hne]
  exact inertOddRadical_eq_of_isDiophantineSet hT (T.min'_mem hne) ht

/-- The canonical scale `diophantineNormScale n T` divides every element of a $D(n)$ Diophantine set
$T$. -/
theorem diophantineNormScale_dvd {n : ℤ} [Fact (¬ IsSquare n)] {T : Finset ℕ}
    (hT : T.IsDiophantineSet n) {t : ℕ} (ht : t ∈ T) :
    diophantineNormScale n T ∣ t := by
  rw [diophantineNormScale_eq_inertOddRadical hT ht]
  exact NumberField.inertOddRadical_dvd _ t

/-- For any $D(n)$ Diophantine set $T$, its canonical scale `diophantineNormScale n T` equals $1$
if and only if $T$ is an ideal-norm set for $\mathbb{Q}(\sqrt{n})$. -/
theorem diophantineNormScale_eq_one_iff_isIdealNormSet {n : ℤ} [Fact (¬ IsSquare n)]
    {T : Finset ℕ} (hT : T.IsDiophantineSet n) :
    diophantineNormScale n T = 1 ↔ IsIdealNormSet T n := by
  have hK : Module.finrank ℚ (QuadraticAlgebra ℚ (n : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two (n : ℚ) 0
  rw [isIdealNormSet_iff]
  constructor
  · intro h1
    refine ⟨hT, fun t ht ↦ ?_⟩
    rw [← NumberField.inertOddRadical_eq_one_iff_exists_absNorm hK (hT.pos ht),
      ← diophantineNormScale_eq_inertOddRadical hT ht]
    exact h1
  · rintro ⟨_, hnorm⟩
    rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · rw [diophantineNormScale_def]
      simp
    · rw [diophantineNormScale_eq_inertOddRadical hT ht₀,
        NumberField.inertOddRadical_eq_one_iff_exists_absNorm hK (hT.pos ht₀)]
      exact hnorm t₀ ht₀

/-! ### 3. Scaling decomposition, coprime/unit criteria, and odd-prime splitting -/

/-- Lemma 3: every $D(n)$ Diophantine set $T$ (with non-square
$n \in \mathbb{Z}$) is either an ideal-norm set in $\mathbb{Q}(\sqrt{n})$ or admits a common
divisor $\kappa > 1$ outside the image of both the integral ideal norm and the rational field norm
of $\mathbb{Q}(\sqrt{n})$ such that dividing every element of $T$ by $\kappa$ yields a
rational-modulus $D(n / \kappa^2)$ ideal-norm set. -/
theorem IsDiophantineSet.isIdealNormSet_or_exists_scale {n : ℤ} [Fact (¬ IsSquare n)]
    {T : Finset ℕ} (hT : T.IsDiophantineSet n) :
    IsIdealNormSet T n ∨
      ∃ (κ : ℕ) (_ : NeZero κ),
        1 < κ ∧
          (∀ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)), Ideal.absNorm I ≠ κ) ∧
          (∀ x : QuadraticAlgebra ℚ (n : ℚ) 0, Algebra.norm ℚ x ≠ (κ : ℚ)) ∧
          (∀ t ∈ T, κ ∣ t) ∧
          (T.image (· / κ)).image (κ * ·) = T ∧
          IsRatIdealNormSet (T.image (· / κ)) ((n : ℚ) / (κ : ℚ) ^ 2) := by
  let K := QuadraticAlgebra ℚ (n : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (n : ℚ) 0
  let κ := diophantineNormScale n T
  by_cases h1 : κ = 1
  · exact Or.inl ((diophantineNormScale_eq_one_iff_isIdealNormSet hT).mp h1)
  · have hne : T.Nonempty := by
      rw [T.nonempty_iff_ne_empty]
      rintro rfl
      apply h1
      simp [κ, diophantineNormScale_def]
    obtain ⟨t₀, ht₀⟩ := hne
    have hκ_eq : κ = NumberField.inertOddRadical K t₀ :=
      diophantineNormScale_eq_inertOddRadical hT ht₀
    obtain ⟨q, hqprime, hqdvd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨hqin, hqodd_t₀⟩ :=
      (NumberField.prime_dvd_inertOddRadical_iff hqprime).mp (hκ_eq ▸ hqdvd)
    have hqval : padicValNat q κ = 1 :=
      hκ_eq ▸ NumberField.padicValNat_inertOddRadical_of_odd hqin hqodd_t₀
    have hdvd : ∀ t ∈ T, κ ∣ t := fun t ht ↦ diophantineNormScale_dvd hT ht
    have hκq : (κ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne κ)
    refine Or.inr ⟨κ, inferInstance, ?_, ?_, ?_, hdvd, image_mul_image_div_of_dvd hdvd, ?_⟩
    · have hpos : 0 < κ := diophantineNormScale_pos n T
      omega
    · exact NumberField.absNorm_ne_of_isInertRatPrime_of_odd_padicValNat hK hqin
        (diophantineNormScale_pos n T) (hqval ▸ odd_one)
    · exact NumberField.algebraNorm_rat_ne_of_isInertRatPrime_of_odd_padicValNat hK hqin
        (diophantineNormScale_pos n T) (hqval ▸ odd_one)
    · have hiff := isRatIdealNormSet_div_sq_iff (q := (n : ℚ)) (T := T.image (· / κ)) hκq
      rw [hiff]
      refine ⟨IsDiophantineSet.image_div hT (diophantineNormScale_pos n T) hdvd, ?_⟩
      intro s hs
      obtain ⟨t, ht, rfl⟩ := _root_.Finset.mem_image.mp hs
      change ∃ I : Ideal (𝓞 K), Ideal.absNorm I = t / diophantineNormScale n T
      rw [diophantineNormScale_eq_inertOddRadical hT ht]
      exact NumberField.exists_absNorm_div_inertOddRadical hK (hT.pos ht)

/-- Tuple form of Lemma 3: every $D(n)$ Diophantine $m$-tuple $T$
(with non-square $n \in \mathbb{Z}$) is either an ideal-norm $m$-tuple in $\mathbb{Q}(\sqrt{n})$ or
admits a common divisor $\kappa > 1$ outside the norm image such that $T = \kappa T'$ where
$T' = T / \kappa$ is a rational-modulus $D(n / \kappa^2)$ ideal-norm set of cardinality $m$. -/
theorem IsDiophantineTuple.isIdealNormTuple_or_exists_scale {n : ℤ} [Fact (¬ IsSquare n)]
    {T : Finset ℕ} {m : ℕ} (hT : T.IsDiophantineTuple n m) :
    IsIdealNormTuple T n m ∨
      ∃ (κ : ℕ) (_ : NeZero κ),
        1 < κ ∧
          (∀ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)), Ideal.absNorm I ≠ κ) ∧
          (∀ x : QuadraticAlgebra ℚ (n : ℚ) 0, Algebra.norm ℚ x ≠ (κ : ℚ)) ∧
          (∀ t ∈ T, κ ∣ t) ∧
          (T.image (· / κ)).image (κ * ·) = T ∧
          IsRatIdealNormSet (T.image (· / κ)) ((n : ℚ) / (κ : ℚ) ^ 2) ∧
          (T.image (· / κ)).card = m := by
  rcases IsDiophantineSet.isIdealNormSet_or_exists_scale hT.isDiophantineSet with hnorm |
    ⟨κ, hκ0, h1, hI, hx, hdvd, himg, hrat⟩
  · exact Or.inl ⟨hnorm, hT.card_eq⟩
  · exact Or.inr ⟨κ, hκ0, h1, hI, hx, hdvd, himg, hrat,
      (card_image_div_of_dvd hdvd).trans hT.card_eq⟩

/-- Corollary 1: every $D(n)$ Diophantine set $T$ (with
non-square $n \in \mathbb{Z}$) whose elements have greatest common divisor $1$ is an ideal-norm set
in $\mathbb{Q}(\sqrt{n})$. -/
theorem IsDiophantineSet.isIdealNormSet_of_gcd_eq_one {n : ℤ} [Fact (¬ IsSquare n)]
    {T : Finset ℕ} (hT : T.IsDiophantineSet n) (hgcd : T.gcd id = 1) :
    IsIdealNormSet T n := by
  refine (diophantineNormScale_eq_one_iff_isIdealNormSet hT).mp ?_
  have hdvd : diophantineNormScale n T ∣ T.gcd id :=
    _root_.Finset.dvd_gcd fun t ht ↦ diophantineNormScale_dvd hT ht
  rw [hgcd] at hdvd
  exact Nat.dvd_one.mp hdvd

/-- Tuple form of Corollary 1: every $D(n)$ Diophantine $m$-tuple
whose elements have greatest common divisor $1$ is an ideal-norm $m$-tuple in
$\mathbb{Q}(\sqrt{n})$. -/
theorem IsDiophantineTuple.isIdealNormTuple_of_gcd_eq_one {n : ℤ} [Fact (¬ IsSquare n)]
    {T : Finset ℕ} {m : ℕ} (hT : T.IsDiophantineTuple n m) (hgcd : T.gcd id = 1) :
    IsIdealNormTuple T n m :=
  ⟨IsDiophantineSet.isIdealNormSet_of_gcd_eq_one hT.isDiophantineSet hgcd, hT.card_eq⟩

/-- Corollary 2 (`KSK.tex`, lines 189–191): every $D(n)$ Diophantine set $T$ (with non-square
$n \in \mathbb{Z}$) containing $1$ is an ideal-norm set in $\mathbb{Q}(\sqrt{n})$. -/
theorem IsDiophantineSet.isIdealNormSet_of_one_mem {n : ℤ} [Fact (¬ IsSquare n)]
    {T : Finset ℕ} (hT : T.IsDiophantineSet n) (h1 : 1 ∈ T) :
    IsIdealNormSet T n :=
  (diophantineNormScale_eq_one_iff_isIdealNormSet hT).mp
    (Nat.dvd_one.mp (diophantineNormScale_dvd hT h1))

/-- Tuple form of Corollary 2 (`KSK.tex`, lines 189–191): every $D(n)$ Diophantine $m$-tuple
containing $1$ is an ideal-norm $m$-tuple in $\mathbb{Q}(\sqrt{n})$. -/
theorem IsDiophantineTuple.isIdealNormTuple_of_one_mem {n : ℤ} [Fact (¬ IsSquare n)]
    {T : Finset ℕ} {m : ℕ} (hT : T.IsDiophantineTuple n m) (h1 : 1 ∈ T) :
    IsIdealNormTuple T n m :=
  ⟨IsDiophantineSet.isIdealNormSet_of_one_mem hT.isDiophantineSet h1, hT.card_eq⟩

/-- Lemma 4: if $\{t_1, t_2\}$ ($t_1 \ne t_2$) is a
$D(n)$ Diophantine pair (with non-square $n \in \mathbb{Z}$) and $p$ is an odd prime dividing
$t_1 t_2$ with $\gcd(p, n) = 1$, then $p$ splits completely in $\mathbb{Q}(\sqrt{n})$. -/
theorem isSplitRatPrime_of_isDiophantineSet_pair {n : ℤ} [Fact (¬ IsSquare n)] {t₁ t₂ p : ℕ}
    (hne : t₁ ≠ t₂) (hT : ({t₁, t₂} : Finset ℕ).IsDiophantineSet n) (hp : p.Prime)
    (hodd : p ≠ 2) (hdvd : p ∣ t₁ * t₂) (hcop : IsCoprime (p : ℤ) n) :
    NumberField.IsSplitRatPrime (QuadraticAlgebra ℚ (n : ℚ) 0) p := by
  have : Fact p.Prime := ⟨hp⟩
  have hndvd : ¬ (p : ℤ) ∣ n := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mp hcop
  obtain ⟨_, _, r, hr⟩ := (PaperLib.Finset.isDiophantineSet_pair hne).mp hT
  have hdvdZ : (p : ℤ) ∣ (t₁ : ℤ) * (t₂ : ℤ) := by exact_mod_cast hdvd
  have hmul0 : (((t₁ : ℤ) * (t₂ : ℤ) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvdZ
  have hn0 : (n : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hsq : IsSquare (n : ZMod p) := by
    refine ⟨(r : ZMod p), ?_⟩
    have hrZ : (((t₁ : ℤ) * (t₂ : ℤ) + n : ℤ) : ZMod p) = ((r * r : ℤ) : ZMod p) :=
      congrArg Int.cast hr
    push_cast at hrZ hmul0
    rw [hmul0, zero_add] at hrZ
    exact hrZ
  have hleg : legendreSym p n = 1 := (legendreSym.eq_one_iff p hn0).mpr hsq
  rw [NumberField.isSplitRatPrime_iff]
  exact ⟨hp, (_root_.NumberField.ncard_primesOver_quadratic_iff
    QuadraticAlgebra.minpoly_integralSqrt_omega QuadraticAlgebra.adjoin_integralSqrt_omega
    hodd hndvd).mpr hleg⟩

/-- Tuple form of Lemma 4: if $\{t_1, t_2\}$ is a $D(n)$
Diophantine $2$-tuple (with non-square $n \in \mathbb{Z}$) and $p$ is an odd prime dividing
$t_1 t_2$ with $\gcd(p, n) = 1$, then $p$ splits completely in $\mathbb{Q}(\sqrt{n})$. -/
theorem isSplitRatPrime_of_isDiophantineTuple_pair {n : ℤ} [Fact (¬ IsSquare n)] {t₁ t₂ p : ℕ}
    (hT : ({t₁, t₂} : Finset ℕ).IsDiophantineTuple n 2) (hp : p.Prime) (hodd : p ≠ 2)
    (hdvd : p ∣ t₁ * t₂) (hcop : IsCoprime (p : ℤ) n) :
    NumberField.IsSplitRatPrime (QuadraticAlgebra ℚ (n : ℚ) 0) p := by
  obtain ⟨_, _, hne, _⟩ := PaperLib.Finset.isDiophantineTuple_pair_iff.mp hT
  exact isSplitRatPrime_of_isDiophantineSet_pair hne hT.isDiophantineSet hp hodd hdvd hcop

/-- Remark 3 (`KSK.tex`, line 221): if $\{t_1, t_2\}$ is a $D(n)$ Diophantine pair and $p > 0$,
then $\{p t_1, p t_2\}$ is a $D(n p^2)$ Diophantine pair. -/
theorem isDiophantineSet_pair_mul {n : ℤ} {t₁ t₂ p : ℕ}
    (hT : ({t₁, t₂} : Finset ℕ).IsDiophantineSet n) (hp : 0 < p) :
    ({p * t₁, p * t₂} : Finset ℕ).IsDiophantineSet (n * (p : ℤ) ^ 2) := by
  have himg : ({t₁, t₂} : Finset ℕ).image (p * ·) = {p * t₁, p * t₂} := by
    simp [_root_.Finset.image_insert, _root_.Finset.image_singleton]
  have hmul : (p : ℤ) ^ 2 * n = n * (p : ℤ) ^ 2 := mul_comm _ _
  rw [← himg, ← hmul]
  exact hT.image_mul_left hp

/-- Tuple form of Remark 3 (`KSK.tex`, line 221): if $\{t_1, t_2\}$ is a $D(n)$ Diophantine
$2$-tuple and $p > 0$, then $\{p t_1, p t_2\}$ is a $D(n p^2)$ Diophantine $2$-tuple. -/
theorem isDiophantineTuple_pair_mul {n : ℤ} {t₁ t₂ p : ℕ}
    (hT : ({t₁, t₂} : Finset ℕ).IsDiophantineTuple n 2) (hp : 0 < p) :
    ({p * t₁, p * t₂} : Finset ℕ).IsDiophantineTuple (n * (p : ℤ) ^ 2) 2 := by
  have himg : ({t₁, t₂} : Finset ℕ).image (p * ·) = {p * t₁, p * t₂} := by
    simp [_root_.Finset.image_insert, _root_.Finset.image_singleton]
  have hmul : (p : ℤ) ^ 2 * n = n * (p : ℤ) ^ 2 := mul_comm _ _
  rw [← himg, ← hmul]
  exact hT.image_mul_left hp

end Finset

/-! ### 4. Concrete counterexamples at the prime $2$ -/

namespace QuadraticAlgebra

/-- For a squarefree non-square integer $d \equiv 5 \pmod{8}$, the prime $2$ is inert in
$\mathbb{Q}(\sqrt{d})$. -/
theorem isInertRatPrime_two_of_squarefree_of_mod_eight_eq_five {d : ℤ} [Fact (¬ IsSquare d)]
    (hsf : Squarefree d) (hd8 : d % 8 = 5) :
    NumberField.IsInertRatPrime (QuadraticAlgebra ℚ (d : ℚ) 0) 2 := by
  have hd4 : d % 4 = 1 := by omega
  have hdiscr : _root_.NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0) = d :=
    discr_eq_of_mod_four_eq_one hsf hd4
  have hunr : 2 ∉ _root_.NumberField.ramifiedPrimes (QuadraticAlgebra ℚ (d : ℚ) 0) := by
    rw [_root_.NumberField.mem_ramifiedPrimes_iff_dvd_discr Nat.prime_two, hdiscr]
    omega
  have hncard :
      ((Ideal.span {(2 : ℤ)} : Ideal ℤ).primesOver
        (𝓞 (QuadraticAlgebra ℚ (d : ℚ) 0))).ncard = 1 :=
    (_root_.NumberField.ncard_primesOver_two_eq_one_iff_of_mod_four_eq_one
      minpoly_integralSqrt_omega adjoin_integralSqrt_omega hd4).mpr hd8
  exact NumberField.isInertRatPrime_iff.mpr ⟨Nat.prime_two, hunr, hncard⟩

end QuadraticAlgebra

namespace Int

private lemma not_isSquare_of_lt_of_gt {n m : ℤ} (hlo : m * m < n)
    (hhi : n < (m + 1) * (m + 1)) (hm : 0 ≤ m) : ¬ IsSquare n := by
  rintro ⟨r, rfl⟩
  have habs : |r| * |r| = r * r := abs_mul_abs_self r
  have habs_nonneg : 0 ≤ |r| := abs_nonneg r
  rcases le_or_gt |r| m with hle | hgt
  · have : |r| * |r| ≤ m * m := mul_self_le_mul_self habs_nonneg hle
    linarith
  · have hge : m + 1 ≤ |r| := by omega
    have : (m + 1) * (m + 1) ≤ |r| * |r| := mul_self_le_mul_self (by omega) hge
    linarith

/-- The integer $5$ is not a square in $\mathbb{Z}$. -/
theorem not_isSquare_five : ¬ IsSquare (5 : ℤ) :=
  not_isSquare_of_lt_of_gt (m := 2) (by norm_num) (by norm_num) (by norm_num)

/-- Typeclass synthesis of `Fact (¬ IsSquare (5 : ℤ))`. -/
scoped instance instFactNotIsSquareFive : Fact (¬ IsSquare (5 : ℤ)) :=
  ⟨not_isSquare_five⟩

/-- The integer $13$ is not a square in $\mathbb{Z}$. -/
theorem not_isSquare_thirteen : ¬ IsSquare (13 : ℤ) :=
  not_isSquare_of_lt_of_gt (m := 3) (by norm_num) (by norm_num) (by norm_num)

/-- Typeclass synthesis of `Fact (¬ IsSquare (13 : ℤ))`. -/
scoped instance instFactNotIsSquareThirteen :
    Fact (¬ IsSquare (13 : ℤ)) :=
  ⟨not_isSquare_thirteen⟩

end Int

namespace Finset

private lemma not_isIdealNormSet_of_two_mem_of_isInertRatPrime_two {n : ℤ} [Fact (¬ IsSquare n)]
    {T : Finset ℕ} (h2mem : 2 ∈ T)
    (h2inert : NumberField.IsInertRatPrime (QuadraticAlgebra ℚ (n : ℚ) 0) 2) :
    ¬ IsIdealNormSet T n := by
  intro hnorm
  obtain ⟨I, hI⟩ := hnorm.exists_absNorm h2mem
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd : Odd (padicValNat 2 2) := by
    rw [Nat.padicValNat_def, Nat.multiplicity_self (by omega)]
    exact odd_one
  exact NumberField.absNorm_ne_of_isInertRatPrime_of_odd_padicValNat
    (QuadraticAlgebra.finrank_eq_two (n : ℚ) 0) h2inert zero_lt_two hodd I hI

private lemma squarefree_int_of_prime_natAbs {n : ℤ} (hp : n.natAbs.Prime) : Squarefree n := by
  rcases Int.natAbs_eq n with h | h
  · rw [h]
    exact (Nat.prime_iff_prime_int.mp hp).squarefree
  · rw [h]
    exact (Nat.prime_iff_prime_int.mp hp).squarefree.neg

/-- Example 1 (`KSK.tex`, line 225): the pair $\{2, 6\}$ is a $D(-3)$ Diophantine set, $2$ is
inert in $\mathbb{Q}(\sqrt{-3})$, neither $2$ nor $6$ is the absolute norm of an integral ideal
of $\mathbb{Q}(\sqrt{-3})$, $\{2, 6\}$ is not an ideal-norm set in $\mathbb{Q}(\sqrt{-3})$, and
its half $\{1, 3\}$ is a rational-modulus $D(-3 / 4)$ ideal-norm set. -/
theorem example_neg_three_pair_two_six :
    ({2, 6} : Finset ℕ).IsDiophantineSet (-(3 : ℕ)) ∧
      NumberField.IsInertRatPrime (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0) 2 ∧
      (∀ I : Ideal (𝓞 (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0)), Ideal.absNorm I ≠ 2) ∧
      (∀ I : Ideal (𝓞 (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0)), Ideal.absNorm I ≠ 6) ∧
      ¬ IsIdealNormSet ({2, 6} : Finset ℕ) (-(3 : ℕ)) ∧
      IsRatIdealNormSet ({1, 3} : Finset ℕ) (((-(3 : ℕ) : ℤ) : ℚ) / 4) := by
  have hdioph : ({2, 6} : Finset ℕ).IsDiophantineSet (-(3 : ℕ)) := by
    rw [PaperLib.Finset.isDiophantineSet_pair (by omega)]
    exact ⟨by omega, by omega, ⟨3, by norm_num⟩⟩
  have hsf : Squarefree (-(3 : ℕ) : ℤ) := squarefree_int_of_prime_natAbs (by decide)
  have h2inert : NumberField.IsInertRatPrime (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0) 2 :=
    QuadraticAlgebra.isInertRatPrime_two_of_squarefree_of_mod_eight_eq_five hsf (by omega)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hodd2 : Odd (padicValNat 2 2) := by
    rw [Nat.padicValNat_def, Nat.multiplicity_self (by omega)]
    exact odd_one
  have hodd6 : Odd (padicValNat 2 6) := by
    have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    rw [h6, Nat.padicValNat_def, Nat.multiplicity_mul (by omega) (by omega),
      Nat.multiplicity_self (by omega), multiplicity_eq_zero_of_not_dvd (by omega)]
    exact odd_one
  have hne2 : ∀ I : Ideal (𝓞 (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0)),
      Ideal.absNorm I ≠ 2 :=
    NumberField.absNorm_ne_of_isInertRatPrime_of_odd_padicValNat
      (QuadraticAlgebra.finrank_eq_two _ 0) h2inert zero_lt_two hodd2
  have hne6 : ∀ I : Ideal (𝓞 (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0)),
      Ideal.absNorm I ≠ 6 :=
    NumberField.absNorm_ne_of_isInertRatPrime_of_odd_padicValNat
      (QuadraticAlgebra.finrank_eq_two _ 0) h2inert (by omega) hodd6
  have hnotnorm : ¬ IsIdealNormSet ({2, 6} : Finset ℕ) (-(3 : ℕ)) :=
    not_isIdealNormSet_of_two_mem_of_isInertRatPrime_two (by simp) h2inert
  have hrat : IsRatIdealNormSet ({1, 3} : Finset ℕ) (((-(3 : ℕ) : ℤ) : ℚ) / 4) := by
    rw [isRatIdealNormSet_div_four_iff, isRatDiophantineSet_pair (by omega)]
    refine ⟨⟨by omega, by omega, ⟨3 / 2, by norm_num⟩⟩, ?_⟩
    intro t ht
    rcases _root_.Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨⊤, by rw [← Ideal.one_eq_top, map_one]⟩
    · rw [_root_.Finset.mem_singleton.mp ht]
      let α : 𝓞 (QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0) :=
        NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -(3 : ℕ)))
      refine ⟨Ideal.span {α}, ?_⟩
      have hα : (α : QuadraticAlgebra ℚ ((-(3 : ℕ) : ℤ) : ℚ) 0) = QuadraticAlgebra.omega := by
        rw [NumberField.RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt]
      have hnmQ : (Algebra.norm ℤ α : ℚ) = 3 := by
        rw [Algebra.coe_norm_int, hα, Algebra.norm_quadraticAlgebra_apply,
          QuadraticAlgebra.norm_def]
        norm_num
      have hnmZ : Algebra.norm ℤ α = 3 := by exact_mod_cast hnmQ
      rw [Ideal.absNorm_span_singleton, hnmZ]
      rfl
  exact ⟨hdioph, h2inert, hne2, hne6, hnotnorm, hrat⟩

/-- Example 1 (`KSK.tex`, line 225): the pair $\{2, 10\}$ is a $D(5)$ Diophantine set, $2$ is
inert in $\mathbb{Q}(\sqrt{5})$, and $\{2, 10\}$ is not an ideal-norm set in
$\mathbb{Q}(\sqrt{5})$. -/
theorem example_five_pair_two_ten :
    ({2, 10} : Finset ℕ).IsDiophantineSet 5 ∧
      NumberField.IsInertRatPrime (QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0) 2 ∧
      ¬ IsIdealNormSet ({2, 10} : Finset ℕ) 5 := by
  have hdioph : ({2, 10} : Finset ℕ).IsDiophantineSet 5 := by
    rw [PaperLib.Finset.isDiophantineSet_pair (by omega)]
    exact ⟨by omega, by omega, ⟨5, by norm_num⟩⟩
  have hsf : Squarefree (5 : ℤ) := squarefree_int_of_prime_natAbs (by decide)
  have h2inert : NumberField.IsInertRatPrime (QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0) 2 :=
    QuadraticAlgebra.isInertRatPrime_two_of_squarefree_of_mod_eight_eq_five hsf (by omega)
  exact ⟨hdioph, h2inert, not_isIdealNormSet_of_two_mem_of_isInertRatPrime_two (by simp) h2inert⟩

/-- Example 1 (`KSK.tex`, line 225): the triple $\{2, 6, 18\}$ is a $D(13)$ Diophantine $3$-tuple
and is not an ideal-norm set in $\mathbb{Q}(\sqrt{13})$ because $2$ is inert in
$\mathbb{Q}(\sqrt{13})$. -/
theorem example_thirteen_triple_two_six_eighteen :
    ({2, 6, 18} : Finset ℕ).IsDiophantineTuple 13 3 ∧
      ({2, 6, 18} : Finset ℕ).IsDiophantineSet 13 ∧
      NumberField.IsInertRatPrime (QuadraticAlgebra ℚ ((13 : ℤ) : ℚ) 0) 2 ∧
      ¬ IsIdealNormSet ({2, 6, 18} : Finset ℕ) 13 := by
  have hcard : ({2, 6, 18} : Finset ℕ).card = 3 := by decide
  have hdioph : ({2, 6, 18} : Finset ℕ).IsDiophantineSet 13 := by
    rw [PaperLib.Finset.isDiophantineSet_iff]
    refine ⟨?_, ?_⟩
    · intro a ha
      simp only [_root_.Finset.mem_insert, _root_.Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> omega
    · intro a ha b hb hab
      simp only [_root_.Finset.mem_coe, _root_.Finset.mem_insert,
        _root_.Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact ⟨5, by norm_num⟩
      · exact ⟨7, by norm_num⟩
      · exact ⟨5, by norm_num⟩
      · exact absurd rfl hab
      · exact ⟨11, by norm_num⟩
      · exact ⟨7, by norm_num⟩
      · exact ⟨11, by norm_num⟩
      · exact absurd rfl hab
  have hsf : Squarefree (13 : ℤ) := squarefree_int_of_prime_natAbs (by decide)
  have h2inert : NumberField.IsInertRatPrime (QuadraticAlgebra ℚ ((13 : ℤ) : ℚ) 0) 2 :=
    QuadraticAlgebra.isInertRatPrime_two_of_squarefree_of_mod_eight_eq_five hsf (by omega)
  exact ⟨⟨hdioph, hcard⟩, hdioph, h2inert,
    not_isIdealNormSet_of_two_mem_of_isInertRatPrime_two (by simp) h2inert⟩

/-! ### 5. Fundamental discriminants and the main structure theorem -/

/-- Corollary 3: when $n$ is a
fundamental discriminant (with $n$ not a square), the canonical scale `diophantineNormScale n T` of
any $D(n)$ Diophantine set $T$ of cardinality at least $2$ is either $1$ or $2$, and the case
$\kappa = 2$ occurs only when $n$ is odd and $2$ is inert in $\mathbb{Q}(\sqrt{n})$. -/
theorem diophantineNormScale_eq_one_or_two_of_isFundamentalDiscr {n : ℤ} [Fact (¬ IsSquare n)]
    (hn : Int.IsFundamentalDiscr n) {T : Finset ℕ} (hT : T.IsDiophantineSet n)
    (hcard : 2 ≤ T.card) :
    (diophantineNormScale n T = 1 ∨ diophantineNormScale n T = 2) ∧
      (diophantineNormScale n T = 2 →
        Odd n ∧ NumberField.IsInertRatPrime (QuadraticAlgebra ℚ (n : ℚ) 0) 2) := by
  let K := QuadraticAlgebra ℚ (n : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (n : ℚ) 0
  have hdiscr : _root_.NumberField.discr K = n :=
    (TauCeti.QuadraticOrder.discr_quadraticAlgebra_eq_fundamentalDiscrPart n
      hn.emod_four_eq_zero_or_one).trans hn.fundamentalDiscrPart_eq
  obtain ⟨t₁, t₂, ht₁, ht₂, hne⟩ :=
    _root_.Finset.one_lt_card_iff.mp (lt_of_lt_of_le one_lt_two hcard)
  have hpair : ({t₁, t₂} : Finset ℕ).IsDiophantineSet n := by
    refine hT.mono fun x hx ↦ ?_
    rcases _root_.Finset.mem_insert.mp hx with rfl | hx
    · exact ht₁
    · exact _root_.Finset.mem_singleton.mp hx ▸ ht₂
  let κ := diophantineNormScale n T
  have hκ_eq : κ = NumberField.inertOddRadical K t₁ :=
    diophantineNormScale_eq_inertOddRadical hT ht₁
  have hsf : Squarefree κ := hκ_eq ▸ NumberField.squarefree_inertOddRadical K t₁
  have hprime_info : ∀ p : ℕ, p.Prime → p ∣ κ →
      p = 2 ∧ ¬ (p : ℤ) ∣ n ∧ NumberField.IsInertRatPrime K p := by
    intro p hp hpκ
    have hpin : NumberField.IsInertRatPrime K p :=
      ((NumberField.prime_dvd_inertOddRadical_iff hp).mp (hκ_eq ▸ hpκ)).1
    have hndvd : ¬ (p : ℤ) ∣ n := by
      have hunr := hpin.notMem_ramifiedPrimes
      rwa [_root_.NumberField.mem_ramifiedPrimes_iff_dvd_discr hp, hdiscr] at hunr
    have hp_eq_two : p = 2 := by
      by_contra hodd
      have hcop : IsCoprime (p : ℤ) n :=
        (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hndvd
      have hdvd_mul : p ∣ t₁ * t₂ :=
        dvd_mul_of_dvd_left (hpκ.trans (diophantineNormScale_dvd hT ht₁)) t₂
      have hsplit : NumberField.IsSplitRatPrime K p :=
        isSplitRatPrime_of_isDiophantineSet_pair hne hpair hp hodd hdvd_mul hcop
      exact hsplit.not_isInertRatPrime (by omega) hpin
    exact ⟨hp_eq_two, hndvd, hpin⟩
  have h12 : κ = 1 ∨ κ = 2 := by
    by_cases h1 : κ = 1
    · exact Or.inl h1
    · obtain ⟨p, hp, hpκ⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨rfl, _, _⟩ := hprime_info p hp hpκ
      obtain ⟨m, hm⟩ := hpκ
      by_cases hm1 : m = 1
      · exact Or.inr (by rw [hm, hm1, mul_one])
      · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
        have hqκ : q ∣ κ := hqm.trans ⟨2, by rw [hm, mul_comm]⟩
        obtain ⟨rfl, _, _⟩ := hprime_info q hq hqκ
        obtain ⟨k, hk⟩ := hqm
        exfalso
        exact Nat.squarefree_iff_prime_squarefree.mp hsf 2 Nat.prime_two
          ⟨k, by rw [hm, hk, mul_assoc]⟩
  refine ⟨h12, fun hκ2 ↦ ?_⟩
  have h2dvd : 2 ∣ κ := by
    change 2 ∣ diophantineNormScale n T
    rw [hκ2]
  obtain ⟨_, h2ndvd, h2in⟩ := hprime_info 2 Nat.prime_two h2dvd
  have hodd_n : Odd n := ⟨n / 2, by omega⟩
  exact ⟨hodd_n, h2in⟩

/-- Corollary 3 for any fundamental
discriminant $n \ne 1$, deriving `[Fact (¬ IsSquare n)]` directly from `hn` and `hn1`. -/
theorem diophantineNormScale_eq_one_or_two_of_isFundamentalDiscr_of_ne_one {n : ℤ}
    (hn : Int.IsFundamentalDiscr n) (hn1 : n ≠ 1) {T : Finset ℕ} (hT : T.IsDiophantineSet n)
    (hcard : 2 ≤ T.card) :
    let _ : Fact (¬ IsSquare n) := ⟨Int.IsFundamentalDiscr.not_isSquare_of_ne_one hn hn1⟩
    (diophantineNormScale n T = 1 ∨ diophantineNormScale n T = 2) ∧
      (diophantineNormScale n T = 2 →
        Odd n ∧ NumberField.IsInertRatPrime (QuadraticAlgebra ℚ (n : ℚ) 0) 2) := by
  have : Fact (¬ IsSquare n) := ⟨Int.IsFundamentalDiscr.not_isSquare_of_ne_one hn hn1⟩
  exact diophantineNormScale_eq_one_or_two_of_isFundamentalDiscr hn hT hcard

/-- Theorem 1: when $n$ is a fundamental
discriminant (with $n$ not a square), every $D(n)$ Diophantine set $T$ of cardinality at least $2$
is either an ideal-norm set in $\mathbb{Q}(\sqrt{n})$ or satisfies $T = 2 T'$ where every $t \in T$
is divisible by $2$, $T' = \{t / 2 : t \in T\}$ is a rational-modulus $D(n / 4)$ ideal-norm set,
and every $t \in T$ satisfies $t = 2 \, \mathrm{N}(\mathfrak{t})$ for an integral ideal
$\mathfrak{t}$ of $\mathcal{O}_{\mathbb{Q}(\sqrt{n})}$. -/
theorem IsDiophantineSet.isIdealNormSet_or_even_div_two {n : ℤ} [Fact (¬ IsSquare n)]
    (hn : Int.IsFundamentalDiscr n) {T : Finset ℕ} (hT : T.IsDiophantineSet n)
    (hcard : 2 ≤ T.card) :
    IsIdealNormSet T n ∨
      ((∀ t ∈ T, 2 ∣ t) ∧
        (T.image (· / 2)).image (2 * ·) = T ∧
        IsRatIdealNormSet (T.image (· / 2)) ((n : ℚ) / 4) ∧
        ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)), t = 2 * Ideal.absNorm I) := by
  let K := QuadraticAlgebra ℚ (n : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (n : ℚ) 0
  rcases (diophantineNormScale_eq_one_or_two_of_isFundamentalDiscr hn hT hcard).1 with h1 | h2
  · exact Or.inl ((diophantineNormScale_eq_one_iff_isIdealNormSet hT).mp h1)
  · have hdvd : ∀ t ∈ T, 2 ∣ t := fun t ht ↦ h2 ▸ diophantineNormScale_dvd hT ht
    have hdiv_norm : ∀ t ∈ T, ∃ I : Ideal (𝓞 K), Ideal.absNorm I = t / 2 := by
      intro t ht
      have hrad : NumberField.inertOddRadical K t = 2 :=
        (diophantineNormScale_eq_inertOddRadical hT ht).symm.trans h2
      rw [← hrad]
      exact NumberField.exists_absNorm_div_inertOddRadical hK (hT.pos ht)
    refine Or.inr ⟨hdvd, image_mul_image_div_of_dvd hdvd, ?_, ?_⟩
    · rw [isRatIdealNormSet_div_four_iff]
      have h4 : ((n : ℚ) / 4) = (n : ℚ) / (2 : ℚ) ^ 2 := by norm_num
      refine ⟨h4 ▸ IsDiophantineSet.image_div hT zero_lt_two hdvd, ?_⟩
      intro s hs
      obtain ⟨t, ht, rfl⟩ := _root_.Finset.mem_image.mp hs
      exact hdiv_norm t ht
    · intro t ht
      obtain ⟨I, hI⟩ := hdiv_norm t ht
      exact ⟨I, by rw [hI, Nat.mul_div_cancel' (hdvd t ht)]⟩

/-- Theorem 1 for any fundamental discriminant
$n \ne 1$, deriving `[Fact (¬ IsSquare n)]` directly from `hn` and `hn1`. -/
theorem IsDiophantineSet.isIdealNormSet_or_even_div_two_of_ne_one {n : ℤ}
    (hn : Int.IsFundamentalDiscr n) (hn1 : n ≠ 1) {T : Finset ℕ} (hT : T.IsDiophantineSet n)
    (hcard : 2 ≤ T.card) :
    let _ : Fact (¬ IsSquare n) := ⟨Int.IsFundamentalDiscr.not_isSquare_of_ne_one hn hn1⟩
    IsIdealNormSet T n ∨
      ((∀ t ∈ T, 2 ∣ t) ∧
        (T.image (· / 2)).image (2 * ·) = T ∧
        IsRatIdealNormSet (T.image (· / 2)) ((n : ℚ) / 4) ∧
        ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)), t = 2 * Ideal.absNorm I) := by
  have : Fact (¬ IsSquare n) := ⟨Int.IsFundamentalDiscr.not_isSquare_of_ne_one hn hn1⟩
  exact IsDiophantineSet.isIdealNormSet_or_even_div_two hn hT hcard

/-- Tuple form of Theorem 1: when $n$ is a
fundamental discriminant (with $n$ not a square) and $m \ge 2$, every $D(n)$ Diophantine $m$-tuple
$T$ is either an ideal-norm $m$-tuple in $\mathbb{Q}(\sqrt{n})$ or satisfies $T = 2 T'$ where $T'$
is a rational-modulus $D(n / 4)$ ideal-norm set of cardinality $m$. -/
theorem IsDiophantineTuple.isIdealNormTuple_or_even_div_two {n : ℤ} [Fact (¬ IsSquare n)]
    (hn : Int.IsFundamentalDiscr n) {T : Finset ℕ} {m : ℕ} (hT : T.IsDiophantineTuple n m)
    (hm : 2 ≤ m) :
    IsIdealNormTuple T n m ∨
      ((∀ t ∈ T, 2 ∣ t) ∧
        (T.image (· / 2)).image (2 * ·) = T ∧
        IsRatIdealNormSet (T.image (· / 2)) ((n : ℚ) / 4) ∧
        (T.image (· / 2)).card = m ∧
        ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)), t = 2 * Ideal.absNorm I) := by
  rcases IsDiophantineSet.isIdealNormSet_or_even_div_two hn hT.isDiophantineSet
      (hT.card_eq ▸ hm) with hnorm | ⟨hdvd, himg, hrat, htwo⟩
  · exact Or.inl ⟨hnorm, hT.card_eq⟩
  · exact Or.inr ⟨hdvd, himg, hrat, (card_image_div_of_dvd hdvd).trans hT.card_eq, htwo⟩

/-- Tuple form of Theorem 1 for any fundamental
discriminant $n \ne 1$, deriving `[Fact (¬ IsSquare n)]` directly from `hn` and `hn1`. -/
theorem IsDiophantineTuple.isIdealNormTuple_or_even_div_two_of_ne_one {n : ℤ}
    (hn : Int.IsFundamentalDiscr n) (hn1 : n ≠ 1) {T : Finset ℕ} {m : ℕ}
    (hT : T.IsDiophantineTuple n m) (hm : 2 ≤ m) :
    let _ : Fact (¬ IsSquare n) := ⟨Int.IsFundamentalDiscr.not_isSquare_of_ne_one hn hn1⟩
    IsIdealNormTuple T n m ∨
      ((∀ t ∈ T, 2 ∣ t) ∧
        (T.image (· / 2)).image (2 * ·) = T ∧
        IsRatIdealNormSet (T.image (· / 2)) ((n : ℚ) / 4) ∧
        (T.image (· / 2)).card = m ∧
        ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)), t = 2 * Ideal.absNorm I) := by
  have : Fact (¬ IsSquare n) := ⟨Int.IsFundamentalDiscr.not_isSquare_of_ne_one hn hn1⟩
  exact IsDiophantineTuple.isIdealNormTuple_or_even_div_two hn hT hm

/-- Abstract & Theorem 1 (`KSK.tex`, lines 91–93, 120–122): when $n$ is a fundamental discriminant
(with $n$ not a square) and $T$ is a $D(n)$ Diophantine set of cardinality at least $2$, there
exists a uniform constant $c \in \{1, 2\}$ such that every $t \in T$ is $c$ times the absolute norm
of an integral ideal of $\mathcal{O}_{\mathbb{Q}(\sqrt{n})}$. -/
theorem IsDiophantineSet.exists_one_or_two_mul_absNorm {n : ℤ} [Fact (¬ IsSquare n)]
    (hn : Int.IsFundamentalDiscr n) {T : Finset ℕ} (hT : T.IsDiophantineSet n)
    (hcard : 2 ≤ T.card) :
    ∃ c ∈ ({1, 2} : Finset ℕ),
      ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)), t = c * Ideal.absNorm I := by
  rcases IsDiophantineSet.isIdealNormSet_or_even_div_two hn hT hcard with
    hnorm | ⟨_, _, _, htwo⟩
  · refine ⟨1, by simp, fun t ht ↦ ?_⟩
    obtain ⟨I, hI⟩ := hnorm.exists_absNorm ht
    exact ⟨I, by rw [one_mul, hI]⟩
  · exact ⟨2, by simp, htwo⟩

/-- Abstract & Theorem 1 (`KSK.tex`, lines 91–93, 120–122) for any fundamental discriminant
$n \ne 1$, without requiring `[Fact (¬ IsSquare n)]`. -/
theorem IsDiophantineSet.exists_one_or_two_mul_absNorm_of_ne_one {n : ℤ}
    (hn : Int.IsFundamentalDiscr n) (hn1 : n ≠ 1) {T : Finset ℕ} (hT : T.IsDiophantineSet n)
    (hcard : 2 ≤ T.card) :
    let _ : Fact (¬ IsSquare n) := ⟨Int.IsFundamentalDiscr.not_isSquare_of_ne_one hn hn1⟩
    ∃ c ∈ ({1, 2} : Finset ℕ),
      ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)), t = c * Ideal.absNorm I := by
  have : Fact (¬ IsSquare n) := ⟨Int.IsFundamentalDiscr.not_isSquare_of_ne_one hn hn1⟩
  exact IsDiophantineSet.exists_one_or_two_mul_absNorm hn hT hcard

/-- Tuple form of the Abstract & Theorem 1 (`KSK.tex`, lines 91–93, 120–122): for any fundamental
discriminant $n$ (with $n$ not a square) and any $D(n)$ Diophantine $m$-tuple $T$ with $m \ge 2$,
there exists $c \in \{1, 2\}$ such that every $t \in T$ satisfies
$t = c \, \mathrm{N}(\mathfrak{t})$ for an integral ideal $\mathfrak{t}$ of
$\mathcal{O}_{\mathbb{Q}(\sqrt{n})}$. -/
theorem IsDiophantineTuple.exists_one_or_two_mul_absNorm {n : ℤ} [Fact (¬ IsSquare n)]
    (hn : Int.IsFundamentalDiscr n) {T : Finset ℕ} {m : ℕ} (hT : T.IsDiophantineTuple n m)
    (hm : 2 ≤ m) :
    ∃ c ∈ ({1, 2} : Finset ℕ),
      ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)), t = c * Ideal.absNorm I :=
  IsDiophantineSet.exists_one_or_two_mul_absNorm hn hT.isDiophantineSet (hT.card_eq ▸ hm)

/-- Tuple form of the Abstract & Theorem 1 (`KSK.tex`, lines 91–93, 120–122) for any fundamental
discriminant $n \ne 1$, without requiring `[Fact (¬ IsSquare n)]`. -/
theorem IsDiophantineTuple.exists_one_or_two_mul_absNorm_of_ne_one {n : ℤ}
    (hn : Int.IsFundamentalDiscr n) (hn1 : n ≠ 1) {T : Finset ℕ} {m : ℕ}
    (hT : T.IsDiophantineTuple n m) (hm : 2 ≤ m) :
    let _ : Fact (¬ IsSquare n) := ⟨Int.IsFundamentalDiscr.not_isSquare_of_ne_one hn hn1⟩
    ∃ c ∈ ({1, 2} : Finset ℕ),
      ∀ t ∈ T, ∃ I : Ideal (𝓞 (QuadraticAlgebra ℚ (n : ℚ) 0)), t = c * Ideal.absNorm I := by
  have : Fact (¬ IsSquare n) := ⟨Int.IsFundamentalDiscr.not_isSquare_of_ne_one hn hn1⟩
  exact IsDiophantineTuple.exists_one_or_two_mul_absNorm hn hT hm

/-- Corollary 4 (`KSK.tex`, lines 240–242): if $n$ is a fundamental discriminant (with $n$ not a
square) such that $2$ is not inert in $\mathbb{Q}(\sqrt{n})$, then every $D(n)$ Diophantine set $T$
of cardinality at least $2$ is an ideal-norm set in $\mathbb{Q}(\sqrt{n})$. -/
theorem IsDiophantineSet.isIdealNormSet_of_not_isInertRatPrime_two {n : ℤ} [Fact (¬ IsSquare n)]
    (hn : Int.IsFundamentalDiscr n)
    (h2 : ¬ NumberField.IsInertRatPrime (QuadraticAlgebra ℚ (n : ℚ) 0) 2) {T : Finset ℕ}
    (hT : T.IsDiophantineSet n) (hcard : 2 ≤ T.card) :
    IsIdealNormSet T n := by
  obtain ⟨h12, h2imp⟩ := diophantineNormScale_eq_one_or_two_of_isFundamentalDiscr hn hT hcard
  rcases h12 with h1 | h_eq_2
  · exact (diophantineNormScale_eq_one_iff_isIdealNormSet hT).mp h1
  · exact absurd (h2imp h_eq_2).2 h2

/-- Corollary 4 (`KSK.tex`, lines 240–242) for any fundamental discriminant $n \ne 1$, deriving
`[Fact (¬ IsSquare n)]` directly from `hn` and `hn1`. -/
theorem IsDiophantineSet.isIdealNormSet_of_not_isInertRatPrime_two_of_ne_one {n : ℤ}
    (hn : Int.IsFundamentalDiscr n) (hn1 : n ≠ 1) {T : Finset ℕ} (hT : T.IsDiophantineSet n)
    (hcard : 2 ≤ T.card) :
    let _ : Fact (¬ IsSquare n) := ⟨Int.IsFundamentalDiscr.not_isSquare_of_ne_one hn hn1⟩
    ¬ NumberField.IsInertRatPrime (QuadraticAlgebra ℚ (n : ℚ) 0) 2 → IsIdealNormSet T n := by
  intro _ h2
  exact IsDiophantineSet.isIdealNormSet_of_not_isInertRatPrime_two hn h2 hT hcard

/-- Tuple form of Corollary 4 (`KSK.tex`, lines 240–242): if $n$ is a fundamental discriminant
(with $n$ not a square) such that $2$ is not inert in $\mathbb{Q}(\sqrt{n})$, then every $D(n)$
Diophantine $m$-tuple ($m \ge 2$) is an ideal-norm $m$-tuple in $\mathbb{Q}(\sqrt{n})$. -/
theorem IsDiophantineTuple.isIdealNormTuple_of_not_isInertRatPrime_two {n : ℤ} [Fact (¬ IsSquare n)]
    (hn : Int.IsFundamentalDiscr n)
    (h2 : ¬ NumberField.IsInertRatPrime (QuadraticAlgebra ℚ (n : ℚ) 0) 2) {T : Finset ℕ}
    {m : ℕ} (hT : T.IsDiophantineTuple n m) (hm : 2 ≤ m) :
    IsIdealNormTuple T n m :=
  ⟨IsDiophantineSet.isIdealNormSet_of_not_isInertRatPrime_two hn h2 hT.isDiophantineSet
      (hT.card_eq ▸ hm),
    hT.card_eq⟩

/-- Tuple form of Corollary 4 (`KSK.tex`, lines 240–242) for any fundamental discriminant $n \ne 1$,
deriving `[Fact (¬ IsSquare n)]` directly from `hn` and `hn1`. -/
theorem IsDiophantineTuple.isIdealNormTuple_of_not_isInertRatPrime_two_of_ne_one {n : ℤ}
    (hn : Int.IsFundamentalDiscr n) (hn1 : n ≠ 1) {T : Finset ℕ} {m : ℕ}
    (hT : T.IsDiophantineTuple n m) (hm : 2 ≤ m) :
    let _ : Fact (¬ IsSquare n) := ⟨Int.IsFundamentalDiscr.not_isSquare_of_ne_one hn hn1⟩
    ¬ NumberField.IsInertRatPrime (QuadraticAlgebra ℚ (n : ℚ) 0) 2 → IsIdealNormTuple T n m := by
  intro _ h2
  exact IsDiophantineTuple.isIdealNormTuple_of_not_isInertRatPrime_two hn h2 hT hm

end Finset

end

end Papers.arxiv_2509_06522
