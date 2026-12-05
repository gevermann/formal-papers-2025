module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malcolm Hoong Wai Chen, "Rings as unions of
   proper ideals", arXiv:2508.05455 (v2), https://arxiv.org/abs/2508.05455. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.NonUnitalSubring.CoveringReduction
public import Mathlib.Algebra.Squarefree.Basic
public import Papers.arxiv_2508_05455.CoveringThree

import PaperLib.GroupTheory.PGroup.CoveringNumber
import Mathlib.Data.Nat.Squarefree

/-!
# Prime-Power Reduction, Sharp Lower Bound, and Small Orders Below 16

This module formalizes Remark 1.3 and the small-order reduction analysis of Section 3 in Malcolm
Hoong Wai Chen, *Rings as unions of proper ideals* (`arXiv:2508.05455v2`), under standard Lean
axioms:

1. **Neumann–Lewin finite-quotient reduction**: every ideal- or subring-coverable associative
   non-unital ring `R` admits a finite-index two-sided ideal `I` such that the finite quotient
   `R ⧸ I` has the exact same covering number as `R`.
2. **Primary-component decomposition and prime-power reduction**: on any finite ring `Q`,
   coverability holds iff at least one primary component `TwoSidedIdeal.primaryComponent Q p` is
   coverable; combining both steps reduces arbitrary ideal-coverable rings to finite rings of
   prime-power order $p^n$ ($n \ge 2$).
3. **Sharp lower bound for prime-power order**: an abelian group of order $p^n$ is coverable iff
   it has a quotient $C_p \times C_p$, iff $n \ge 2$ and it is non-cyclic, giving the sharp lower
   bound $p + 1 \le \sigma(R^+) \le \sigma(R) \le \eta_\ell(R), \eta_r(R) \le \eta(R)$ attained by
   `RingR1 p`–`RingR4 p`.
4. **Orders below `16`**: the prime powers $p^n < 16$ with $n \ge 2$ are precisely `{4, 8, 9}`,
   squarefree-order finite rings have all covering numbers `⊤`, and every coverable finite ring of
   order `< 16` reduces to a primary component of cardinality `4`, `8`, or `9`.

## Main declarations

- `Papers.«arxiv-2508.05455».remark_finite_quotient_reduction`
- `Papers.«arxiv-2508.05455».finiteRing_isTwoSidedIdealCoverable_iff_exists_primaryComponent`
- `Papers.«arxiv-2508.05455».finiteRing_isLeftIdealCoverable_iff_exists_primaryComponent`
- `Papers.«arxiv-2508.05455».finiteRing_isRightIdealCoverable_iff_exists_primaryComponent`
- `Papers.«arxiv-2508.05455».finiteRing_isCoverable_iff_exists_primaryComponent`
- `Papers.«arxiv-2508.05455».remark_prime_power_reduction`
- `Papers.«arxiv-2508.05455».addSubgroup_isCoverable_iff_of_card_eq_prime_pow`
- `Papers.«arxiv-2508.05455».remark_prime_power_sharp_bound`
- `Papers.«arxiv-2508.05455».prime_pow_ge_two_lt_sixteen`
- `Papers.«arxiv-2508.05455».coveringNumbers_eq_top_of_squarefree_natCard`
- `Papers.«arxiv-2508.05455».exists_prime_pow_primaryComponent_lt_sixteen`

## Source correspondence

- `rings-unions-of-ideals-v2.tex` (`arXiv:2508.05455v2`):
  - Section 1, Remark 1.3 (`\label{rem}`, lines 90–94): `remark_finite_quotient_reduction`,
    `finiteRing_isTwoSidedIdealCoverable_iff_exists_primaryComponent`,
    `remark_prime_power_reduction`, `addSubgroup_isCoverable_iff_of_card_eq_prime_pow`,
    `remark_prime_power_sharp_bound`.
  - Section 3, line 158: `prime_pow_ge_two_lt_sixteen`,
    `coveringNumbers_eq_top_of_squarefree_natCard`, `exists_prime_pow_primaryComponent_lt_sixteen`.
-/

public section

namespace Papers.arxiv_2508_05455

private lemma exists_eq_iInf_of_ne_top {ι : Type*} [Finite ι] (f : ι → ℕ∞)
    (hne : (⨅ i : ι, f i) ≠ ⊤) : ∃ i : ι, (⨅ j : ι, f j) = f i := by
  by_cases hne_ι : Nonempty ι
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨i₀, le_antisymm (iInf_le f i₀) (le_iInf fun j ↦ hi₀ j)⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne_ι
    exact (hne ((iInf_of_isEmpty f).trans sInf_empty)).elim

private lemma iInf_ne_top_iff_exists {ι : Type*} [Finite ι] (f : ι → ℕ∞) :
    (⨅ i : ι, f i) ≠ ⊤ ↔ ∃ i : ι, f i ≠ ⊤ := by
  constructor
  · intro hne
    obtain ⟨i, hi⟩ := exists_eq_iInf_of_ne_top f hne
    exact ⟨i, hi ▸ hne⟩
  · rintro ⟨i, hi⟩ htop
    exact hi (top_unique (htop ▸ iInf_le f i))

/-- Finite-quotient reduction (Remark 1.3): whenever an associative non-unital ring `R` is
coverable by finitely many proper subrings, left ideals, right ideals, or two-sided ideals, `R`
admits a finite quotient `R ⧸ I` preserving the corresponding covering number. -/
theorem remark_finite_quotient_reduction (R : Type*) [NonUnitalRing R] :
    (NonUnitalSubring.IsCoverable R →
      ∃ I : TwoSidedIdeal R, I.toAddSubgroup.FiniteIndex ∧ Finite (R ⧸ I) ∧
        NonUnitalSubring.coveringNumber (R ⧸ I) = NonUnitalSubring.coveringNumber R) ∧
    (NonUnitalSubring.IsLeftIdealCoverable R →
      ∃ I : TwoSidedIdeal R, I.toAddSubgroup.FiniteIndex ∧ Finite (R ⧸ I) ∧
        NonUnitalSubring.leftIdealCoveringNumber (R ⧸ I) =
          NonUnitalSubring.leftIdealCoveringNumber R) ∧
    (NonUnitalSubring.IsRightIdealCoverable R →
      ∃ I : TwoSidedIdeal R, I.toAddSubgroup.FiniteIndex ∧ Finite (R ⧸ I) ∧
        NonUnitalSubring.rightIdealCoveringNumber (R ⧸ I) =
          NonUnitalSubring.rightIdealCoveringNumber R) ∧
    (TwoSidedIdeal.IsCoverable R →
      ∃ I : TwoSidedIdeal R, I.toAddSubgroup.FiniteIndex ∧ Finite (R ⧸ I) ∧
        TwoSidedIdeal.coveringNumber (R ⧸ I) = TwoSidedIdeal.coveringNumber R) :=
  ⟨fun h ↦ NonUnitalSubring.exists_finiteIndex_twoSidedIdeal_coveringNumber_quotient_eq
      (NonUnitalSubring.coveringNumber_ne_top_iff.mpr h),
   fun h ↦ NonUnitalSubring.exists_finiteIndex_twoSidedIdeal_leftIdealCoveringNumber_quotient_eq
      (NonUnitalSubring.leftIdealCoveringNumber_ne_top_iff.mpr h),
   fun h ↦ NonUnitalSubring.exists_finiteIndex_twoSidedIdeal_rightIdealCoveringNumber_quotient_eq
      (NonUnitalSubring.rightIdealCoveringNumber_ne_top_iff.mpr h),
   fun h ↦ TwoSidedIdeal.exists_finiteIndex_coveringNumber_quotient_eq
      (TwoSidedIdeal.coveringNumber_ne_top_iff.mpr h)⟩

/-- On any finite associative non-unital ring `Q`, `TwoSidedIdeal.IsCoverable Q` holds iff some
primary component `TwoSidedIdeal.primaryComponent Q p` (`p ∈ (Nat.card Q).primeFactors`) is
coverable by proper two-sided ideals. -/
theorem finiteRing_isTwoSidedIdealCoverable_iff_exists_primaryComponent
    (Q : Type*) [NonUnitalRing Q] [Finite Q] :
    TwoSidedIdeal.IsCoverable Q ↔
      ∃ p ∈ (Nat.card Q).primeFactors,
        TwoSidedIdeal.IsCoverable (TwoSidedIdeal.primaryComponent Q p) := by
  rw [← TwoSidedIdeal.coveringNumber_ne_top_iff,
    TwoSidedIdeal.coveringNumber_eq_iInf_primaryComponent, iInf_ne_top_iff_exists]
  constructor
  · rintro ⟨⟨p, hp⟩, hne⟩
    exact ⟨p, hp, TwoSidedIdeal.coveringNumber_ne_top_iff.mp hne⟩
  · rintro ⟨p, hp, hc⟩
    exact ⟨⟨p, hp⟩, TwoSidedIdeal.coveringNumber_ne_top_iff.mpr hc⟩

/-- On any finite associative non-unital ring `Q`, `NonUnitalSubring.IsLeftIdealCoverable Q` holds
iff some primary component `TwoSidedIdeal.primaryComponent Q p` is left-ideal coverable. -/
theorem finiteRing_isLeftIdealCoverable_iff_exists_primaryComponent
    (Q : Type*) [NonUnitalRing Q] [Finite Q] :
    NonUnitalSubring.IsLeftIdealCoverable Q ↔
      ∃ p ∈ (Nat.card Q).primeFactors,
        NonUnitalSubring.IsLeftIdealCoverable (TwoSidedIdeal.primaryComponent Q p) := by
  rw [← NonUnitalSubring.leftIdealCoveringNumber_ne_top_iff,
    NonUnitalSubring.leftIdealCoveringNumber_eq_iInf_primaryComponent, iInf_ne_top_iff_exists]
  constructor
  · rintro ⟨⟨p, hp⟩, hne⟩
    exact ⟨p, hp, NonUnitalSubring.leftIdealCoveringNumber_ne_top_iff.mp hne⟩
  · rintro ⟨p, hp, hc⟩
    exact ⟨⟨p, hp⟩, NonUnitalSubring.leftIdealCoveringNumber_ne_top_iff.mpr hc⟩

/-- On any finite associative non-unital ring `Q`, `NonUnitalSubring.IsRightIdealCoverable Q` holds
iff some primary component `TwoSidedIdeal.primaryComponent Q p` is right-ideal coverable. -/
theorem finiteRing_isRightIdealCoverable_iff_exists_primaryComponent
    (Q : Type*) [NonUnitalRing Q] [Finite Q] :
    NonUnitalSubring.IsRightIdealCoverable Q ↔
      ∃ p ∈ (Nat.card Q).primeFactors,
        NonUnitalSubring.IsRightIdealCoverable (TwoSidedIdeal.primaryComponent Q p) := by
  rw [← NonUnitalSubring.rightIdealCoveringNumber_ne_top_iff,
    NonUnitalSubring.rightIdealCoveringNumber_eq_iInf_primaryComponent, iInf_ne_top_iff_exists]
  constructor
  · rintro ⟨⟨p, hp⟩, hne⟩
    exact ⟨p, hp, NonUnitalSubring.rightIdealCoveringNumber_ne_top_iff.mp hne⟩
  · rintro ⟨p, hp, hc⟩
    exact ⟨⟨p, hp⟩, NonUnitalSubring.rightIdealCoveringNumber_ne_top_iff.mpr hc⟩

/-- On any finite associative non-unital ring `Q`, `NonUnitalSubring.IsCoverable Q` holds iff some
primary component `TwoSidedIdeal.primaryComponent Q p` is coverable by proper subrings. -/
theorem finiteRing_isCoverable_iff_exists_primaryComponent
    (Q : Type*) [NonUnitalRing Q] [Finite Q] :
    NonUnitalSubring.IsCoverable Q ↔
      ∃ p ∈ (Nat.card Q).primeFactors,
        NonUnitalSubring.IsCoverable (TwoSidedIdeal.primaryComponent Q p) := by
  rw [← NonUnitalSubring.coveringNumber_ne_top_iff,
    NonUnitalSubring.coveringNumber_eq_iInf_primaryComponent, iInf_ne_top_iff_exists]
  constructor
  · rintro ⟨⟨p, hp⟩, hne⟩
    exact ⟨p, hp, NonUnitalSubring.coveringNumber_ne_top_iff.mp hne⟩
  · rintro ⟨p, hp, hc⟩
    exact ⟨⟨p, hp⟩, NonUnitalSubring.coveringNumber_ne_top_iff.mpr hc⟩

private lemma two_le_exponent_of_addCoverable {P : Type*} [AddGroup P] {p n : ℕ}
    (hp : p.Prime) (hcard : Nat.card P = p ^ n) (hcov : AddSubgroup.IsCoverable P) : 2 ≤ n := by
  have : Fact p.Prime := ⟨hp⟩
  have hfin : Finite P := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  by_contra! hlt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_lt_succ hlt) with rfl | rfl
  · rw [pow_zero] at hcard
    have : Subsingleton P := Finite.card_le_one_iff_subsingleton.mp (by rw [hcard])
    exact AddSubgroup.not_isCoverable_of_subsingleton hcov
  · rw [pow_one] at hcard
    have : IsAddCyclic P := isAddCyclic_of_prime_card hcard
    exact AddSubgroup.not_isCoverable_of_isAddCyclic hcov

section RemarkUniverse
universe u

/-- Prime-power reduction (Remark 1.3): whenever an associative non-unital ring `R` is coverable
by proper subrings or proper (left, right, or two-sided) ideals, its covering number equals that
of a finite prime-power ring `P` of order `p ^ n` (`p` prime, `2 ≤ n`). -/
theorem remark_prime_power_reduction (R : Type u) [NonUnitalRing R] :
    (NonUnitalSubring.IsCoverable R →
      ∃ (P : Type u) (_ : NonUnitalRing P) (_ : Finite P) (p n : ℕ),
        p.Prime ∧ 2 ≤ n ∧ Nat.card P = p ^ n ∧
          NonUnitalSubring.coveringNumber R = NonUnitalSubring.coveringNumber P) ∧
    (NonUnitalSubring.IsLeftIdealCoverable R →
      ∃ (P : Type u) (_ : NonUnitalRing P) (_ : Finite P) (p n : ℕ),
        p.Prime ∧ 2 ≤ n ∧ Nat.card P = p ^ n ∧
          NonUnitalSubring.leftIdealCoveringNumber R =
            NonUnitalSubring.leftIdealCoveringNumber P) ∧
    (NonUnitalSubring.IsRightIdealCoverable R →
      ∃ (P : Type u) (_ : NonUnitalRing P) (_ : Finite P) (p n : ℕ),
        p.Prime ∧ 2 ≤ n ∧ Nat.card P = p ^ n ∧
          NonUnitalSubring.rightIdealCoveringNumber R =
            NonUnitalSubring.rightIdealCoveringNumber P) ∧
    (TwoSidedIdeal.IsCoverable R →
      ∃ (P : Type u) (_ : NonUnitalRing P) (_ : Finite P) (p n : ℕ),
        p.Prime ∧ 2 ≤ n ∧ Nat.card P = p ^ n ∧
          TwoSidedIdeal.coveringNumber R = TwoSidedIdeal.coveringNumber P) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hcov
    obtain ⟨I, _, hfin, hq⟩ :=
      NonUnitalSubring.exists_finiteIndex_twoSidedIdeal_coveringNumber_quotient_eq
        (NonUnitalSubring.coveringNumber_ne_top_iff.mpr hcov)
    have hne : NonUnitalSubring.coveringNumber (R ⧸ I) ≠ ⊤ := by
      rw [hq]; exact NonUnitalSubring.coveringNumber_ne_top_iff.mpr hcov
    rw [NonUnitalSubring.coveringNumber_eq_iInf_primaryComponent] at hne
    obtain ⟨p, hp_inf⟩ := exists_eq_iInf_of_ne_top _ hne
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hcard : Nat.card (TwoSidedIdeal.primaryComponent (R ⧸ I) p.1) =
        p.1 ^ (Nat.card (R ⧸ I)).factorization p.1 :=
      TwoSidedIdeal.natCard_primaryComponent (R ⧸ I) hp
    have hpc : AddSubgroup.IsCoverable (TwoSidedIdeal.primaryComponent (R ⧸ I) p.1) := by
      rw [← AddSubgroup.coveringNumber_ne_top_iff]; intro htop
      apply NonUnitalSubring.coveringNumber_ne_top_iff.mpr hcov
      rw [← hq, NonUnitalSubring.coveringNumber_eq_iInf_primaryComponent, hp_inf]
      exact top_unique (htop ▸ NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber _)
    exact ⟨TwoSidedIdeal.primaryComponent (R ⧸ I) p.1, inferInstance, inferInstance, p.1, _, hp,
      two_le_exponent_of_addCoverable hp hcard hpc, hcard,
      hq.symm.trans ((NonUnitalSubring.coveringNumber_eq_iInf_primaryComponent (R ⧸ I)).trans
        hp_inf)⟩
  · intro hcov
    obtain ⟨I, _, hfin, hq⟩ :=
      NonUnitalSubring.exists_finiteIndex_twoSidedIdeal_leftIdealCoveringNumber_quotient_eq
        (NonUnitalSubring.leftIdealCoveringNumber_ne_top_iff.mpr hcov)
    have hne : NonUnitalSubring.leftIdealCoveringNumber (R ⧸ I) ≠ ⊤ := by
      rw [hq]; exact NonUnitalSubring.leftIdealCoveringNumber_ne_top_iff.mpr hcov
    rw [NonUnitalSubring.leftIdealCoveringNumber_eq_iInf_primaryComponent] at hne
    obtain ⟨p, hp_inf⟩ := exists_eq_iInf_of_ne_top _ hne
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hcard : Nat.card (TwoSidedIdeal.primaryComponent (R ⧸ I) p.1) =
        p.1 ^ (Nat.card (R ⧸ I)).factorization p.1 :=
      TwoSidedIdeal.natCard_primaryComponent (R ⧸ I) hp
    have hpc : AddSubgroup.IsCoverable (TwoSidedIdeal.primaryComponent (R ⧸ I) p.1) := by
      rw [← AddSubgroup.coveringNumber_ne_top_iff]; intro htop
      apply NonUnitalSubring.leftIdealCoveringNumber_ne_top_iff.mpr hcov
      rw [← hq, NonUnitalSubring.leftIdealCoveringNumber_eq_iInf_primaryComponent, hp_inf]
      exact top_unique (htop ▸
        (NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber _).trans
          (NonUnitalSubring.coveringNumber_le_leftIdealCoveringNumber _))
    exact ⟨TwoSidedIdeal.primaryComponent (R ⧸ I) p.1, inferInstance, inferInstance, p.1, _, hp,
      two_le_exponent_of_addCoverable hp hcard hpc, hcard,
      hq.symm.trans ((NonUnitalSubring.leftIdealCoveringNumber_eq_iInf_primaryComponent
        (R ⧸ I)).trans hp_inf)⟩
  · intro hcov
    obtain ⟨I, _, hfin, hq⟩ :=
      NonUnitalSubring.exists_finiteIndex_twoSidedIdeal_rightIdealCoveringNumber_quotient_eq
        (NonUnitalSubring.rightIdealCoveringNumber_ne_top_iff.mpr hcov)
    have hne : NonUnitalSubring.rightIdealCoveringNumber (R ⧸ I) ≠ ⊤ := by
      rw [hq]; exact NonUnitalSubring.rightIdealCoveringNumber_ne_top_iff.mpr hcov
    rw [NonUnitalSubring.rightIdealCoveringNumber_eq_iInf_primaryComponent] at hne
    obtain ⟨p, hp_inf⟩ := exists_eq_iInf_of_ne_top _ hne
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hcard : Nat.card (TwoSidedIdeal.primaryComponent (R ⧸ I) p.1) =
        p.1 ^ (Nat.card (R ⧸ I)).factorization p.1 :=
      TwoSidedIdeal.natCard_primaryComponent (R ⧸ I) hp
    have hpc : AddSubgroup.IsCoverable (TwoSidedIdeal.primaryComponent (R ⧸ I) p.1) := by
      rw [← AddSubgroup.coveringNumber_ne_top_iff]; intro htop
      apply NonUnitalSubring.rightIdealCoveringNumber_ne_top_iff.mpr hcov
      rw [← hq, NonUnitalSubring.rightIdealCoveringNumber_eq_iInf_primaryComponent, hp_inf]
      exact top_unique (htop ▸
        (NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber _).trans
          (NonUnitalSubring.coveringNumber_le_rightIdealCoveringNumber _))
    exact ⟨TwoSidedIdeal.primaryComponent (R ⧸ I) p.1, inferInstance, inferInstance, p.1, _, hp,
      two_le_exponent_of_addCoverable hp hcard hpc, hcard,
      hq.symm.trans ((NonUnitalSubring.rightIdealCoveringNumber_eq_iInf_primaryComponent
        (R ⧸ I)).trans hp_inf)⟩
  · intro hcov
    obtain ⟨I, _, hfin, hq⟩ :=
      TwoSidedIdeal.exists_finiteIndex_coveringNumber_quotient_eq
        (TwoSidedIdeal.coveringNumber_ne_top_iff.mpr hcov)
    have hne : TwoSidedIdeal.coveringNumber (R ⧸ I) ≠ ⊤ := by
      rw [hq]; exact TwoSidedIdeal.coveringNumber_ne_top_iff.mpr hcov
    rw [TwoSidedIdeal.coveringNumber_eq_iInf_primaryComponent] at hne
    obtain ⟨p, hp_inf⟩ := exists_eq_iInf_of_ne_top _ hne
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hcard : Nat.card (TwoSidedIdeal.primaryComponent (R ⧸ I) p.1) =
        p.1 ^ (Nat.card (R ⧸ I)).factorization p.1 :=
      TwoSidedIdeal.natCard_primaryComponent (R ⧸ I) hp
    have hpc : AddSubgroup.IsCoverable (TwoSidedIdeal.primaryComponent (R ⧸ I) p.1) := by
      rw [← AddSubgroup.coveringNumber_ne_top_iff]; intro htop
      apply TwoSidedIdeal.coveringNumber_ne_top_iff.mpr hcov
      rw [← hq, TwoSidedIdeal.coveringNumber_eq_iInf_primaryComponent, hp_inf]
      exact top_unique (htop ▸
        (NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber _).trans
          ((NonUnitalSubring.coveringNumber_le_leftIdealCoveringNumber _).trans
            (NonUnitalSubring.leftIdealCoveringNumber_le_twoSidedIdealCoveringNumber _)))
    exact ⟨TwoSidedIdeal.primaryComponent (R ⧸ I) p.1, inferInstance, inferInstance, p.1, _, hp,
      two_le_exponent_of_addCoverable hp hcard hpc, hcard,
      hq.symm.trans ((TwoSidedIdeal.coveringNumber_eq_iInf_primaryComponent (R ⧸ I)).trans
        hp_inf)⟩

end RemarkUniverse

/-- Additive coverability equivalence (Remark 1.3): an additive commutative group `A` of prime
power order `Nat.card A = p ^ n` is coverable by proper subgroups iff `A` admits a quotient
isomorphic to `ZMod p × ZMod p`, iff `2 ≤ n` and `A` is not cyclic. -/
theorem addSubgroup_isCoverable_iff_of_card_eq_prime_pow {A : Type*} [AddCommGroup A]
    {p n : ℕ} (hp : p.Prime) (hcard : Nat.card A = p ^ n) :
    (AddSubgroup.IsCoverable A ↔ ∃ K : AddSubgroup A, Nonempty (A ⧸ K ≃+ ZMod p × ZMod p)) ∧
    (AddSubgroup.IsCoverable A ↔ 2 ≤ n ∧ ¬ IsAddCyclic A) ∧
    (AddSubgroup.IsCoverable A → AddSubgroup.coveringNumber A = (p + 1 : ℕ)) := by
  have htfae := AddSubgroup.isCoverable_tfae_of_card_eq_prime_pow hp hcard
  refine ⟨htfae.out 1 4, ?_, fun h ↦ (htfae.out 1 2).mp h⟩
  refine ⟨fun h ↦ ⟨two_le_exponent_of_addCoverable hp hcard h, (htfae.out 1 3).mp h⟩,
    fun ⟨_, hnc⟩ ↦ (htfae.out 3 1).mp hnc⟩

/-- Sharp lower bound in Remark 1.3: for any associative non-unital ring `R` of prime-power order
`p ^ n`, `p + 1` bounds `AddSubgroup.coveringNumber R`, `NonUnitalSubring.coveringNumber R`,
`leftIdealCoveringNumber R`, `rightIdealCoveringNumber R`, and `TwoSidedIdeal.coveringNumber R` from
below, and `RingR1 p`–`RingR4 p` attain this bound sharply. -/
theorem remark_prime_power_sharp_bound {R : Type*} [NonUnitalRing R] {p n : ℕ}
    (hp : p.Prime) (hcard : Nat.card R = p ^ n) :
    ((p + 1 : ℕ) : ℕ∞) ≤ AddSubgroup.coveringNumber R ∧
      ((p + 1 : ℕ) : ℕ∞) ≤ NonUnitalSubring.coveringNumber R ∧
      ((p + 1 : ℕ) : ℕ∞) ≤ NonUnitalSubring.leftIdealCoveringNumber R ∧
      ((p + 1 : ℕ) : ℕ∞) ≤ NonUnitalSubring.rightIdealCoveringNumber R ∧
      ((p + 1 : ℕ) : ℕ∞) ≤ TwoSidedIdeal.coveringNumber R ∧
      (TwoSidedIdeal.coveringNumber (RingR1 p) = (p + 1 : ℕ) ∧
        NonUnitalSubring.leftIdealCoveringNumber (RingR2 p) = (p + 1 : ℕ) ∧
        NonUnitalSubring.rightIdealCoveringNumber (RingR3 p) = (p + 1 : ℕ) ∧
        NonUnitalSubring.leftIdealCoveringNumber (RingR4 p) = (p + 1 : ℕ) ∧
        NonUnitalSubring.rightIdealCoveringNumber (RingR4 p) = (p + 1 : ℕ)) := by
  have hadd : ((p + 1 : ℕ) : ℕ∞) ≤ AddSubgroup.coveringNumber R :=
    AddSubgroup.natCast_succ_le_coveringNumber_of_card hp hcard
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := coveringNumber_chain_inequalities R
  refine ⟨hadd, hadd.trans hc1, hadd.trans (hc1.trans hc2), hadd.trans (hc1.trans hc3),
    hadd.trans (hc1.trans (hc2.trans hc4)),
    twoSidedIdealCoveringNumber_ringR1 hp, leftIdealCoveringNumber_ringR2 hp,
    rightIdealCoveringNumber_ringR3 hp, leftIdealCoveringNumber_ringR4 hp,
    rightIdealCoveringNumber_ringR4 hp⟩

/-- The only prime powers $p^n < 16$ with $p$ prime and $n \ge 2$ are `4`, `8`, and `9`. -/
theorem prime_pow_ge_two_lt_sixteen :
    {m : ℕ | m < 16 ∧ ∃ p n : ℕ, p.Prime ∧ 2 ≤ n ∧ m = p ^ n} = ({4, 8, 9} : Set ℕ) := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hm16, p, n, hp, hn2, rfl⟩
    have hp_le3 : p ≤ 3 := by
      by_contra! hp4
      have h16 : 16 ≤ p ^ n :=
        calc 16 = 4 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp4 2
          _ ≤ p ^ n := Nat.pow_le_pow_right hp.pos hn2
      omega
    have hp2 := hp.two_le
    rcases show p = 2 ∨ p = 3 by omega with rfl | rfl
    · have hn4 : n < 4 := by
        by_contra! hn4
        have : 16 ≤ 2 ^ n :=
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn4
        omega
      rcases show n = 2 ∨ n = 3 by omega with rfl | rfl <;> norm_num
    · have hn3 : n < 3 := by
        by_contra! hn3
        have : 27 ≤ 3 ^ n :=
          calc 27 = 3 ^ 3 := by norm_num
            _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn3
        omega
      rcases show n = 2 by omega with rfl; norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨by decide, 2, 2, Nat.prime_two, le_rfl, by decide⟩
    · exact ⟨by decide, 2, 3, Nat.prime_two, by decide, by decide⟩
    · exact ⟨by decide, 3, 2, Nat.prime_three, le_rfl, by decide⟩

/-- Any finite associative non-unital ring whose cardinality is squarefree has all covering
numbers equal to `⊤`. -/
theorem coveringNumbers_eq_top_of_squarefree_natCard (R : Type*) [NonUnitalRing R] [Finite R]
    (hsq : Squarefree (Nat.card R)) :
    AddSubgroup.coveringNumber R = ⊤ ∧
      NonUnitalSubring.coveringNumber R = ⊤ ∧
      NonUnitalSubring.leftIdealCoveringNumber R = ⊤ ∧
      NonUnitalSubring.rightIdealCoveringNumber R = ⊤ ∧
      TwoSidedIdeal.coveringNumber R = ⊤ := by
  have hpos : Nat.card R ≠ 0 := Nat.card_pos.ne'
  have hfact := (Nat.squarefree_iff_factorization_le_one hpos).mp hsq
  have hadd : AddSubgroup.coveringNumber R = ⊤ := by
    rw [NonUnitalSubring.addSubgroupCoveringNumber_eq_iInf_primaryComponent, iInf_eq_top]
    rintro ⟨p, hp⟩
    have hprim : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ Nat.card R := Nat.dvd_of_mem_primeFactors hp
    have hge1 : 1 ≤ (Nat.card R).factorization p :=
      hprim.dvd_iff_one_le_factorization hpos |>.mp hdvd
    have heq1 : (Nat.card R).factorization p = 1 := le_antisymm (hfact p) hge1
    have hcard_p : Nat.card (TwoSidedIdeal.primaryComponent R p) = p := by
      rw [TwoSidedIdeal.natCard_primaryComponent R hprim, heq1, pow_one]
    have : Fact p.Prime := ⟨hprim⟩
    have : IsAddCyclic (TwoSidedIdeal.primaryComponent R p) := isAddCyclic_of_prime_card hcard_p
    exact AddSubgroup.coveringNumber_eq_top_of_isAddCyclic
  obtain ⟨hc1, hc2, hc3, hc4, _⟩ := coveringNumber_chain_inequalities R
  have hring : NonUnitalSubring.coveringNumber R = ⊤ := top_unique (hadd ▸ hc1)
  exact ⟨hadd, hring, top_unique (hring ▸ hc2), top_unique (hring ▸ hc3),
    top_unique (hring ▸ (hc2.trans hc4))⟩

/-- Every coverable finite associative non-unital ring `R` of order `< 16` has a prime factor `p`
whose primary component has cardinality in `{4, 8, 9}` and matches the covering number of `R`. -/
theorem exists_prime_pow_primaryComponent_lt_sixteen (R : Type*) [NonUnitalRing R] [Finite R]
    (hlt : Nat.card R < 16) :
    (NonUnitalSubring.IsCoverable R →
      ∃ p ∈ (Nat.card R).primeFactors,
        Nat.card (TwoSidedIdeal.primaryComponent R p) ∈ ({4, 8, 9} : Set ℕ) ∧
        NonUnitalSubring.coveringNumber R =
          NonUnitalSubring.coveringNumber (TwoSidedIdeal.primaryComponent R p)) ∧
    (NonUnitalSubring.IsLeftIdealCoverable R →
      ∃ p ∈ (Nat.card R).primeFactors,
        Nat.card (TwoSidedIdeal.primaryComponent R p) ∈ ({4, 8, 9} : Set ℕ) ∧
        NonUnitalSubring.leftIdealCoveringNumber R =
          NonUnitalSubring.leftIdealCoveringNumber (TwoSidedIdeal.primaryComponent R p)) ∧
    (NonUnitalSubring.IsRightIdealCoverable R →
      ∃ p ∈ (Nat.card R).primeFactors,
        Nat.card (TwoSidedIdeal.primaryComponent R p) ∈ ({4, 8, 9} : Set ℕ) ∧
        NonUnitalSubring.rightIdealCoveringNumber R =
          NonUnitalSubring.rightIdealCoveringNumber (TwoSidedIdeal.primaryComponent R p)) ∧
    (TwoSidedIdeal.IsCoverable R →
      ∃ p ∈ (Nat.card R).primeFactors,
        Nat.card (TwoSidedIdeal.primaryComponent R p) ∈ ({4, 8, 9} : Set ℕ) ∧
        TwoSidedIdeal.coveringNumber R =
          TwoSidedIdeal.coveringNumber (TwoSidedIdeal.primaryComponent R p)) := by
  have hcard_le : ∀ {p : ℕ},
      Nat.card (TwoSidedIdeal.primaryComponent R p) ≤ Nat.card R := fun {p} ↦
    Nat.card_le_card_of_injective
      (Subtype.val : TwoSidedIdeal.primaryComponent R p → R) Subtype.val_injective
  have hmem489 : ∀ {p : ℕ}, p.Prime →
      AddSubgroup.IsCoverable (TwoSidedIdeal.primaryComponent R p) →
      Nat.card (TwoSidedIdeal.primaryComponent R p) ∈ ({4, 8, 9} : Set ℕ) := by
    intro p hp hpc
    have hcard := TwoSidedIdeal.natCard_primaryComponent R hp
    have hn2 := two_le_exponent_of_addCoverable hp hcard hpc
    rw [← prime_pow_ge_two_lt_sixteen]
    exact ⟨lt_of_le_of_lt hcard_le hlt, p, (Nat.card R).factorization p, hp, hn2, hcard⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hcov
    have hne : NonUnitalSubring.coveringNumber R ≠ ⊤ :=
      NonUnitalSubring.coveringNumber_ne_top_iff.mpr hcov
    rw [NonUnitalSubring.coveringNumber_eq_iInf_primaryComponent] at hne
    obtain ⟨p, hp_inf⟩ := exists_eq_iInf_of_ne_top _ hne
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hpc : AddSubgroup.IsCoverable (TwoSidedIdeal.primaryComponent R p.1) := by
      rw [← AddSubgroup.coveringNumber_ne_top_iff]; intro htop
      exact hne (hp_inf.trans (top_unique
        (htop ▸ NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber _)))
    exact ⟨p.1, p.2, hmem489 hp hpc,
      (NonUnitalSubring.coveringNumber_eq_iInf_primaryComponent R).trans hp_inf⟩
  · intro hcov
    have hne : NonUnitalSubring.leftIdealCoveringNumber R ≠ ⊤ :=
      NonUnitalSubring.leftIdealCoveringNumber_ne_top_iff.mpr hcov
    rw [NonUnitalSubring.leftIdealCoveringNumber_eq_iInf_primaryComponent] at hne
    obtain ⟨p, hp_inf⟩ := exists_eq_iInf_of_ne_top _ hne
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hpc : AddSubgroup.IsCoverable (TwoSidedIdeal.primaryComponent R p.1) := by
      rw [← AddSubgroup.coveringNumber_ne_top_iff]; intro htop
      exact hne (hp_inf.trans (top_unique (htop ▸
        (NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber _).trans
          (NonUnitalSubring.coveringNumber_le_leftIdealCoveringNumber _))))
    exact ⟨p.1, p.2, hmem489 hp hpc,
      (NonUnitalSubring.leftIdealCoveringNumber_eq_iInf_primaryComponent R).trans hp_inf⟩
  · intro hcov
    have hne : NonUnitalSubring.rightIdealCoveringNumber R ≠ ⊤ :=
      NonUnitalSubring.rightIdealCoveringNumber_ne_top_iff.mpr hcov
    rw [NonUnitalSubring.rightIdealCoveringNumber_eq_iInf_primaryComponent] at hne
    obtain ⟨p, hp_inf⟩ := exists_eq_iInf_of_ne_top _ hne
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hpc : AddSubgroup.IsCoverable (TwoSidedIdeal.primaryComponent R p.1) := by
      rw [← AddSubgroup.coveringNumber_ne_top_iff]; intro htop
      exact hne (hp_inf.trans (top_unique (htop ▸
        (NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber _).trans
          (NonUnitalSubring.coveringNumber_le_rightIdealCoveringNumber _))))
    exact ⟨p.1, p.2, hmem489 hp hpc,
      (NonUnitalSubring.rightIdealCoveringNumber_eq_iInf_primaryComponent R).trans hp_inf⟩
  · intro hcov
    have hne : TwoSidedIdeal.coveringNumber R ≠ ⊤ :=
      TwoSidedIdeal.coveringNumber_ne_top_iff.mpr hcov
    rw [TwoSidedIdeal.coveringNumber_eq_iInf_primaryComponent] at hne
    obtain ⟨p, hp_inf⟩ := exists_eq_iInf_of_ne_top _ hne
    have hp : p.1.Prime := Nat.prime_of_mem_primeFactors p.2
    have hpc : AddSubgroup.IsCoverable (TwoSidedIdeal.primaryComponent R p.1) := by
      rw [← AddSubgroup.coveringNumber_ne_top_iff]; intro htop
      exact hne (hp_inf.trans (top_unique (htop ▸
        (NonUnitalSubring.addSubgroupCoveringNumber_le_coveringNumber _).trans
          ((NonUnitalSubring.coveringNumber_le_leftIdealCoveringNumber _).trans
            (NonUnitalSubring.leftIdealCoveringNumber_le_twoSidedIdealCoveringNumber _)))))
    exact ⟨p.1, p.2, hmem489 hp hpc,
      (TwoSidedIdeal.coveringNumber_eq_iInf_primaryComponent R).trans hp_inf⟩

end Papers.arxiv_2508_05455
