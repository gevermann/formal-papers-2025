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

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Papers.arxiv_2510_22355.Examples.AlarconAndersonSpectra
public import Papers.arxiv_2510_22355.PosetForests

/-!
# Applications of Quarter Separation to Two-Point Spectra, $\mathbb{N}$, and $B(n, i)$

This module formalizes the concrete applications of the quarter-separation criteria to two-element
$X$-top lattices, one-dimensional valuation rings and discrete valuation rings, products of two
fields, finite prime trees and dual trees inside $\mathrm{Spec}(\mathbb{N})$ ($\mathbb{W}$), and
the Alarcón–Anderson commutative semirings $B(n, i)$ (`AlarconAnderson n i`) from Section 3 of
J. Abuhlail and A. Alfaraj, *"Lower Separation Axioms for X-top Lattices"*, `arXiv:2510.22355v1`,
under standard Lean axioms:

1. **Two-element $X$-top lattices and concrete ring spectra**:
   `interior_closure_singleton_of_card_two_lt` and `tHalfSpace_not_tThreeQuarter_of_card_two_lt`
   for comparable two-element $X$-top lattices, `t1Space_discrete_t2_of_card_two_incomp` for
   incomparable two-element $X$-top lattices, one-dimensional valuation rings
   `tHalfSpace_not_tThreeQuarter_primeSpectrum_valuationRing` and discrete valuation rings
   `tHalfSpace_not_tThreeQuarter_primeSpectrum_dvr`, and products of two fields
   `t1Space_discrete_t2_prod_field`.
2. **Finite prime trees and dual trees in $\mathrm{Spec}(\mathbb{N})$**:
   `isXTop_maximalIdeal_union_primeSpan`, `isTreePoset_maximalIdeal_union_primeSpan`, and
   `tThreeQuarterSpace_maximalIdeal_union_primeSpan` ($\mathcal{T}_n$ is $T_{\frac{3}{4}}$ and not
   $T_1$), alongside `isXTop_bot_union_primeSpan`, `isDualTreePoset_bot_union_primeSpan`, and
   `tHalfSpace_bot_union_primeSpan` ($\mathcal{V}_n$ is $T_{\frac{1}{2}}$ and not
   $T_{\frac{3}{4}}$).
3. **Alarcón–Anderson semiring spectra and punctured spectra**:
   `zmod_maxElems_primeSet_eq` and `zmod_discrete_t2_primeSpectrum`,
   `BooleanSemiring.maxElems_primeSet_eq` and `BooleanSemiring.unique_discrete_t2_primeSpectrum`,
   `AlarconAnderson.dualTree_tHalfSpace_not_tThreeQuarter_of_one` ($B(n, 1)$),
   `AlarconAnderson.dualTree_tHalfSpace_not_tThreeQuarter_of_sub_one` ($B(n, n - 1)$),
   `AlarconAnderson.t0Space_not_tQuarterSpace_interior` ($B(n, i)$ for $2 \le i \le n - 2$), and
   the sharp prime-power dichotomy on $\mathrm{Spec}(B(n, i)) \setminus \{0\}$ together with the
   explicit topological counterexample at $(n, i) = (6, 2)$.

## Main declarations

- `Papers.«arxiv-2510.22355».tHalfSpace_not_tThreeQuarter_of_card_two_lt`,
  `Papers.«arxiv-2510.22355».t1Space_discrete_t2_of_card_two_incomp`,
  `Papers.«arxiv-2510.22355».tHalfSpace_not_tThreeQuarter_primeSpectrum_valuationRing`,
  `Papers.«arxiv-2510.22355».tHalfSpace_not_tThreeQuarter_primeSpectrum_dvr`,
  `Papers.«arxiv-2510.22355».t1Space_discrete_t2_prod_field`.
- `Papers.«arxiv-2510.22355».isXTop_maximalIdeal_union_primeSpan`,
  `Papers.«arxiv-2510.22355».isTreePoset_maximalIdeal_union_primeSpan`,
  `Papers.«arxiv-2510.22355».tThreeQuarterSpace_maximalIdeal_union_primeSpan`,
  `Papers.«arxiv-2510.22355».isXTop_bot_union_primeSpan`,
  `Papers.«arxiv-2510.22355».isDualTreePoset_bot_union_primeSpan`,
  `Papers.«arxiv-2510.22355».tHalfSpace_bot_union_primeSpan`.
- `Papers.«arxiv-2510.22355».zmod_discrete_t2_primeSpectrum`,
  `Papers.«arxiv-2510.22355».BooleanSemiring.unique_discrete_t2_primeSpectrum`,
  `Papers.«arxiv-2510.22355».isXTop_primeSet_sdiff_bot`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.dualTree_tHalfSpace_not_tThreeQuarter_of_one`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.dualTree_tHalfSpace_not_tThreeQuarter_of_sub_one`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.t0Space_not_tQuarterSpace_interior`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.isTreePoset_primeSet_sdiff_bot`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.tHalfSpace_primeSet_sdiff_bot_of_isPrimePow`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.tHalfSpace_primeSet_sdiff_bot_of_prime`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.tThreeQuarter_primeSet_sdiff_bot_of_not_isPrimePow`,
  `Papers.«arxiv-2510.22355».AlarconAnderson.counterexample_six_two_topological`.

## Source correspondence

- `AA1Paper25October2025.tex` (`arXiv:2510.22355v1`, Section 3,
  lines 2267--2282, 2312--2325, 2383--2419):
  - Example 3.23 (`\label{DVR}`, lines 2267--2282): `interior_closure_singleton_of_card_two_lt`,
    `tHalfSpace_not_tThreeQuarter_of_card_two_lt`, `t1Space_discrete_t2_of_card_two_incomp`,
    `tHalfSpace_not_tThreeQuarter_primeSpectrum_valuationRing`,
    `tHalfSpace_not_tThreeQuarter_primeSpectrum_dvr`, `t1Space_discrete_t2_prod_field`.
  - Example 3.25 (`\label{Seec-W}`, lines 2312--2325): `isXTop_maximalIdeal_union_primeSpan`,
    `isTreePoset_maximalIdeal_union_primeSpan`, `tThreeQuarterSpace_maximalIdeal_union_primeSpan`,
    `isXTop_bot_union_primeSpan`, `isDualTreePoset_bot_union_primeSpan`,
    `tHalfSpace_bot_union_primeSpan`.
  - Corollary 3.28 (`\label{Bni}`, lines 2383--2403): `zmod_maxElems_primeSet_eq`,
    `zmod_discrete_t2_primeSpectrum`, `BooleanSemiring.maxElems_primeSet_eq`,
    `BooleanSemiring.unique_discrete_t2_primeSpectrum`,
    `AlarconAnderson.dualTree_tHalfSpace_not_tThreeQuarter_of_one`,
    `AlarconAnderson.dualTree_tHalfSpace_not_tThreeQuarter_of_sub_one`,
    `AlarconAnderson.t0Space_not_tQuarterSpace_interior`.
  - Example 3.29 on `Spec(B(n, i)) \ {0}` (lines 2405--2419): `isXTop_primeSet_sdiff_bot`,
    `AlarconAnderson.isTreePoset_primeSet_sdiff_bot`,
    `AlarconAnderson.tHalfSpace_primeSet_sdiff_bot_of_isPrimePow`,
    `AlarconAnderson.tHalfSpace_primeSet_sdiff_bot_of_prime`,
    `AlarconAnderson.tThreeQuarter_primeSet_sdiff_bot_of_not_isPrimePow`,
    `AlarconAnderson.counterexample_six_two_topological`.

## Formalization notes

- In `arXiv:2510.22355v1` (lines 2415--2418), for `4 ≤ n` and `2 ≤ i ≤ n - 2` the final example
  states that if `n - i` is not prime then `2 ≤ ω(n - i)` and `Y = Spec(B(n, i)) \ {0}` is
  $T_{\frac{3}{4}}$ and not $T_1$. Because `Y` is the tree poset $\mathcal{T}_{\omega(n - i)}$,
  the topological dichotomy splits on whether `n - i` is a prime power (`IsPrimePow (n - i)`,
  where `ω(n - i) = 1` and `Y` is $T_{\frac{1}{2}}$ and not $T_{\frac{3}{4}}$) vs. not a prime
  power (`¬ IsPrimePow (n - i)`, where `2 ≤ ω(n - i)` and `Y` is $T_{\frac{3}{4}}$ and not
  $T_1$). At `(n, i) = (6, 2)`, `6 - 2 = 4 = 2 ^ 2` is not prime yet `Y` is $T_{\frac{1}{2}}$ and
  not $T_{\frac{3}{4}}$ (`AlarconAnderson.counterexample_six_two_topological`).
-/

public section

namespace Papers.arxiv_2510_22355

open Order hiding Ideal
open Order.XTop Set Topology TopologicalSpace
open scoped ArithmeticFunction.omega

/-! ### 1. Two-Element $X$-Top Lattices and Concrete Ring Spectra -/

section TwoElementXTop

variable {L : Type*} [CompleteLattice L]

private lemma forall_eq_or_eq_of_card_two {α : Type*} (hcard : Nat.card α = 2) {x y : α}
    (hne : x ≠ y) (z : α) : z = x ∨ z = y := by
  have hfin : Finite α := Nat.finite_of_card_ne_zero (hcard ▸ by decide)
  have := Fintype.ofFinite α
  classical
  have hsub : ({x, y} : Finset α) = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_pair hne, ← Nat.card_eq_fintype_card, hcard])
  exact (Finset.mem_insert.mp (hsub ▸ Finset.mem_univ z)).imp id Finset.mem_singleton.mp

private lemma finite_of_card_two {X : Set L} (hcard : Nat.card (XTop X) = 2) : X.Finite := by
  have hfin : Finite (XTop X) := Nat.finite_of_card_ne_zero (hcard ▸ by decide)
  exact Set.finite_coe_iff.mpr ((orderIsoSubtype X).toEquiv.finite_iff.mp hfin)

/-- In a two-element comparable `X`-top lattice `Order.XTop X = {x, y}` with `x < y`,
`interior (closure {x}) = Set.univ` and `x` is not a regular-open point. -/
theorem interior_closure_singleton_of_card_two_lt (X : Set L) [IsXTop L X]
    (hcard : Nat.card (XTop X) = 2) {x y : XTop X} (hlt : x < y) :
    interior (closure ({x} : Set (XTop X))) = Set.univ ∧ ¬ IsRegularOpenPoint x := by
  have hcov : ∀ z : XTop X, z = x ∨ z = y := forall_eq_or_eq_of_card_two hcard hlt.ne
  have hcl : closure ({x} : Set (XTop X)) = Set.univ := by
    rw [closure_singleton_eq_variety]
    refine Set.eq_univ_of_forall fun z ↦ mem_variety_iff.mpr ?_
    rcases hcov z with rfl | rfl
    · exact le_rfl
    · exact XTop.le_iff.mp hlt.le
  have hint : interior (closure ({x} : Set (XTop X))) = Set.univ := by
    rw [hcl, interior_univ]
  refine ⟨hint, fun hro ↦ ?_⟩
  rw [isRegularOpenPoint_iff, isRegularOpen_iff, hint] at hro
  exact hlt.ne' (Set.mem_singleton_iff.mp (hro ▸ trivial))

/-- **Two-element comparable $X$-top lattice**: if `Nat.card (Order.XTop X) = 2` with `x < y`,
then `Order.XTop X` is $T_{\frac{1}{2}}$ and not $T_{\frac{3}{4}}$. -/
theorem tHalfSpace_not_tThreeQuarter_of_card_two_lt (X : Set L) [IsXTop L X]
    (hcard : Nat.card (XTop X) = 2) {x y : XTop X} (hlt : x < y) :
    THalfSpace (XTop X) ∧ ¬ TThreeQuarterSpace (XTop X) := by
  have hfin := finite_of_card_two hcard
  have hcov : ∀ z : XTop X, z = x ∨ z = y := forall_eq_or_eq_of_card_two hcard hlt.ne
  have hdual : IsDualTreePoset 1 (Set.univ : Set (XTop X)) := by
    rw [isDualTreePoset_iff]
    refine ⟨le_rfl, x, trivial, fun m _ ↦ ?_, ?_, fun a _ hax b _ hbx _ ↦ ?_⟩
    · exact (hcov m).elim (fun hm ↦ hm ▸ le_rfl) (fun hm ↦ hm ▸ hlt.le)
    · rw [Nat.card_eq_one_iff_exists]
      exact ⟨⟨y, trivial, hlt.ne'⟩, fun ⟨m, _, hmx⟩ ↦ Subtype.ext ((hcov m).resolve_left hmx)⟩
    · exact ((hcov a).resolve_left hax).trans ((hcov b).resolve_left hbx).symm
  have hle1 : Order.krullDim (XTop X) ≤ 1 := by
    rw [Order.krullDim_le_one_iff]
    intro z
    rcases hcov z with rfl | rfl
    · left; intro w hwx
      exact (hcov w).elim (fun hw ↦ hw ▸ le_rfl) (fun hw ↦ absurd (hw ▸ hwx) hlt.not_ge)
    · right; intro w _; exact (hcov w).elim (fun hw ↦ hw ▸ hlt.le) (fun hw ↦ hw ▸ le_rfl)
  refine ⟨((tHalfSpace_xTop_tfae_of_finite X hfin).out 2 1 rfl rfl).mp hle1, fun ht34 ↦ ?_⟩
  exact (krullDim_not_dualTree_of_tThreeQuarterSpace hfin ht34).2
    ⟨1, Set.univ, isOrderComponent_univ, hdual⟩

/-- **Two-element incomparable $X$-top lattice**: if `Nat.card (Order.XTop X) = 2` with
incomparable distinct `x, y`, then `Order.XTop X` is $T_1$, discrete, and $T_2$. -/
theorem t1Space_discrete_t2_of_card_two_incomp (X : Set L) [IsXTop L X]
    (hcard : Nat.card (XTop X) = 2) {x y : XTop X} (hne : x ≠ y) (hinc : ¬ x ≤ y ∧ ¬ y ≤ x) :
    T1Space (XTop X) ∧ DiscreteTopology (XTop X) ∧ T2Space (XTop X) := by
  have hfin : Finite (XTop X) := Nat.finite_of_card_ne_zero (hcard ▸ by decide)
  have hcov : ∀ z : XTop X, z = x ∨ z = y := forall_eq_or_eq_of_card_two hcard hne
  have h0 : Order.krullDim (XTop X) ≤ 0 := by
    rw [Order.krullDim_nonpos_iff_forall_isMax]
    intro z w hzw
    rcases hcov z with rfl | rfl <;> rcases hcov w with rfl | rfl
    · exact le_rfl
    · exact absurd hzw hinc.1
    · exact absurd hzw hinc.2
    · exact le_rfl
  have ht1 : T1Space (XTop X) := (t1Space_iff_krullDim_nonpos X).mpr h0
  have hsep := finite_separation_tfae X
  exact ⟨ht1, ((hsep.out 2 1 rfl rfl).mp ⟨hfin, ht1⟩).2,
    ((hsep.out 2 5 rfl rfl).mp ⟨hfin, ht1⟩).2⟩

end TwoElementXTop

private lemma tHalfSpace_not_tThreeQuarter_of_two_primes {R : Type*} [CommSemiring R]
    {b m : PrimeSpectrum R} (hbm : b < m) (hall : ∀ Q : PrimeSpectrum R, Q = b ∨ Q = m) :
    Nat.card (PrimeSpectrum R) = 2 ∧
      THalfSpace (PrimeSpectrum R) ∧ ¬ TThreeQuarterSpace (PrimeSpectrum R) := by
  classical
  let eqv : PrimeSpectrum R ≃ Bool :=
    { toFun := fun Q ↦ decide (Q = b)
      invFun := fun t ↦ if t then b else m
      left_inv := fun Q ↦ by rcases hall Q with rfl | rfl <;> simp [hbm.ne']
      right_inv := fun t ↦ by cases t <;> simp [hbm.ne'] }
  have hcardSpec : Nat.card (PrimeSpectrum R) = 2 := by
    rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]
  let e := PrimeSpectrum.homeomorphXTop R
  let o := PrimeSpectrum.orderIsoXTop R
  have hcardX : Nat.card (XTop (Ideal.primeSet R)) = 2 := by
    rw [← Nat.card_congr o.toEquiv, hcardSpec]
  obtain ⟨hhalfX, hnot34X⟩ :=
    tHalfSpace_not_tThreeQuarter_of_card_two_lt (Ideal.primeSet R) hcardX (o.strictMono hbm)
  exact ⟨hcardSpec, e.tHalfSpace_iff.mpr hhalfX, fun h ↦ hnot34X (e.tThreeQuarterSpace_iff.mp h)⟩

/-- For any one-dimensional valuation ring `D` (`ringKrullDim D = 1`), `PrimeSpectrum D` has
cardinality `2` and is $T_{\frac{1}{2}}$ and not $T_{\frac{3}{4}}$. -/
theorem tHalfSpace_not_tThreeQuarter_primeSpectrum_valuationRing (D : Type*) [CommRing D]
    [IsDomain D] [ValuationRing D] (hdim : ringKrullDim D = 1) :
    Nat.card (PrimeSpectrum D) = 2 ∧
      THalfSpace (PrimeSpectrum D) ∧ ¬ TThreeQuarterSpace (PrimeSpectrum D) := by
  have h1 : (1 : WithBot ℕ∞) ≤ Order.krullDim (PrimeSpectrum D) := by
    rw [← ringKrullDim, hdim]
  obtain ⟨P₀, m, hP₀m⟩ := Order.one_le_krullDim_iff.mp h1
  let b : PrimeSpectrum D := ⟨⊥, Ideal.isPrime_bot⟩
  have hbm : b < m := lt_of_le_of_lt (show (⊥ : Ideal D) ≤ P₀.asIdeal from bot_le) hP₀m
  have htot := ValuationRing.iff_ideal_total.mp ‹ValuationRing D›
  refine tHalfSpace_not_tThreeQuarter_of_two_primes hbm fun Q ↦ ?_
  by_contra! hne
  have hbQ : b < Q := lt_of_le_of_ne (show (⊥ : Ideal D) ≤ Q.asIdeal from bot_le) hne.1.symm
  have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim D := by
    rcases htot.total Q.asIdeal m.asIdeal with hQm | hmQ
    · have hQm' : Q < m := lt_of_le_of_ne hQm hne.2
      let s : LTSeries (PrimeSpectrum D) := ⟨2, ![b, Q, m], fun k ↦ by
        fin_cases k
        · exact hbQ
        · exact hQm'⟩
      simpa [ringKrullDim, s] using Order.LTSeries.length_le_krullDim s
    · have hmQ' : m < Q := lt_of_le_of_ne hmQ hne.2.symm
      let s : LTSeries (PrimeSpectrum D) := ⟨2, ![b, m, Q], fun k ↦ by
        fin_cases k
        · exact hbm
        · exact hmQ'⟩
      simpa [ringKrullDim, s] using Order.LTSeries.length_le_krullDim s
  rw [hdim] at h2
  exact absurd h2 (by decide)

/-- For any discrete valuation ring `D`, `PrimeSpectrum D` has cardinality `2` and is
$T_{\frac{1}{2}}$ and not $T_{\frac{3}{4}}$. -/
theorem tHalfSpace_not_tThreeQuarter_primeSpectrum_dvr (D : Type*) [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] :
    Nat.card (PrimeSpectrum D) = 2 ∧
      THalfSpace (PrimeSpectrum D) ∧ ¬ TThreeQuarterSpace (PrimeSpectrum D) := by
  obtain ⟨_, P, ⟨hPne, hPprime⟩, hPuniq⟩ :=
    (IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime D).mp ‹_›
  let b : PrimeSpectrum D := ⟨⊥, Ideal.isPrime_bot⟩
  let m : PrimeSpectrum D := ⟨P, hPprime⟩
  have hbm : b < m := show (⊥ : Ideal D) < P from bot_lt_iff_ne_bot.mpr hPne
  refine tHalfSpace_not_tThreeQuarter_of_two_primes hbm fun Q ↦ ?_
  by_cases hbot : Q.asIdeal = ⊥
  · exact Or.inl (PrimeSpectrum.ext hbot)
  · exact Or.inr (PrimeSpectrum.ext (hPuniq Q.asIdeal ⟨hbot, Q.isPrime⟩))

/-- For any two fields `F₁, F₂`, `PrimeSpectrum (F₁ × F₂)` has cardinality `2` and is $T_1$,
discrete, and Hausdorff ($T_2$). -/
theorem t1Space_discrete_t2_prod_field (F₁ F₂ : Type*) [Field F₁] [Field F₂] :
    Nat.card (PrimeSpectrum (F₁ × F₂)) = 2 ∧
      T1Space (PrimeSpectrum (F₁ × F₂)) ∧
      DiscreteTopology (PrimeSpectrum (F₁ × F₂)) ∧
      T2Space (PrimeSpectrum (F₁ × F₂)) := by
  let h := PrimeSpectrum.primeSpectrumProdHomeo (R := F₁) (S := F₂)
  have hcard : Nat.card (PrimeSpectrum (F₁ × F₂)) = 2 := by
    rw [Nat.card_congr h.toEquiv, Nat.card_sum, Nat.card_unique, Nat.card_unique]
  exact ⟨hcard, h.symm.t1Space, h.symm.discreteTopology, h.symm.t2Space⟩

/-! ### 2. Finite Prime Trees and Dual Trees in $\mathrm{Spec}(\mathbb{N})$ -/

/-- For `primes : Finset ℕ` of primes,
`{IsLocalRing.maximalIdeal ℕ} ∪ {Ideal.span {p} | p ∈ primes}` is `X`-top in `Ideal ℕ`. -/
theorem isXTop_maximalIdeal_union_primeSpan (primes : Finset ℕ)
    (hprimes : ∀ p ∈ primes, p.Prime) :
    IsXTop (Ideal ℕ)
      ({IsLocalRing.maximalIdeal ℕ} ∪ {Ideal.span ({p} : Set ℕ) | p ∈ primes}) := by
  refine IsXTop.of_subset (X := Ideal.primeSet ℕ) ?_
  rintro I (rfl | ⟨p, hp, rfl⟩)
  · exact (IsLocalRing.maximalIdeal.isMaximal ℕ).isPrime
  · exact (Ideal.span_singleton_prime (hprimes p hp).ne_zero).mpr
      (Nat.prime_iff.mp (hprimes p hp))

/-- For `primes : Finset ℕ` of primes, `{⊥} ∪ {Ideal.span {p} | p ∈ primes}` is `X`-top in
`Ideal ℕ`. -/
theorem isXTop_bot_union_primeSpan (primes : Finset ℕ) (hprimes : ∀ p ∈ primes, p.Prime) :
    IsXTop (Ideal ℕ) ({⊥} ∪ {Ideal.span ({p} : Set ℕ) | p ∈ primes}) := by
  refine IsXTop.of_subset (X := Ideal.primeSet ℕ) ?_
  rintro I (rfl | ⟨p, hp, rfl⟩)
  · exact Ideal.isPrime_bot
  · exact (Ideal.span_singleton_prime (hprimes p hp).ne_zero).mpr
      (Nat.prime_iff.mp (hprimes p hp))

private lemma span_prime_le_span_prime_iff_nat {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Ideal.span ({p} : Set ℕ) ≤ Ideal.span ({q} : Set ℕ) ↔ p = q := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  exact ⟨fun h ↦ ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm, fun h ↦ h ▸ dvd_rfl⟩

private lemma card_sdiff_singleton_primeSpan {primes : Finset ℕ} (hprimes : ∀ p ∈ primes, p.Prime)
    {root : Ideal ℕ} (hroot_ne : ∀ p ∈ primes, Ideal.span ({p} : Set ℕ) ≠ root) :
    Nat.card {x : XTop ({root} ∪ {Ideal.span ({p} : Set ℕ) | p ∈ primes}) //
      x ∈ Set.univ ∧ x ≠ ⟨root, Or.inl rfl⟩} = primes.card := by
  let S : Set (Ideal ℕ) := {root} ∪ {Ideal.span ({p} : Set ℕ) | p ∈ primes}
  let r : XTop S := ⟨root, Or.inl rfl⟩
  let f : primes → {x : XTop S // x ∈ Set.univ ∧ x ≠ r} := fun p ↦
    ⟨⟨Ideal.span {p.1}, Or.inr ⟨p.1, p.2, rfl⟩⟩, trivial,
      fun h ↦ hroot_ne p.1 p.2 (congrArg XTop.val h)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun p q h ↦ Subtype.ext ?_, fun ⟨x, _, hxr⟩ ↦ ?_⟩
    · exact (span_prime_le_span_prime_iff_nat (hprimes p.1 p.2) (hprimes q.1 q.2)).mp
        (le_of_eq (congrArg (fun z ↦ z.1.val) h))
    · rcases x.mem with hr | ⟨p, hp, hspan⟩
      · exact absurd (XTop.ext (Set.mem_singleton_iff.mp hr)) hxr
      · exact ⟨⟨p, hp⟩, Subtype.ext (XTop.ext hspan)⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf).symm, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- For `primes : Finset ℕ` of primes with `2 ≤ primes.card`, `Order.XTop` on
`{IsLocalRing.maximalIdeal ℕ} ∪ {Ideal.span {p} | p ∈ primes}` is a tree $\mathcal{T}_n$. -/
theorem isTreePoset_maximalIdeal_union_primeSpan (primes : Finset ℕ)
    (hprimes : ∀ p ∈ primes, p.Prime) (hcard : 2 ≤ primes.card) :
    IsTreePoset primes.card
      (Set.univ : Set (XTop ({IsLocalRing.maximalIdeal ℕ} ∪
        {Ideal.span ({p} : Set ℕ) | p ∈ primes}))) := by
  let Y : Set (Ideal ℕ) := {IsLocalRing.maximalIdeal ℕ} ∪ {Ideal.span ({p} : Set ℕ) | p ∈ primes}
  let m : XTop Y := ⟨IsLocalRing.maximalIdeal ℕ, Or.inl rfl⟩
  rw [isTreePoset_iff]
  refine ⟨by omega, m, trivial, fun x _ ↦ ?_,
    card_sdiff_singleton_primeSpan hprimes fun p hp ↦
      span_prime_ne_maximalIdeal_nat (hprimes p hp),
    fun x _ hxm y _ hym hxy ↦ ?_⟩
  · rcases x.mem with hmax | ⟨p, hp, hspan⟩
    · change x.val ≤ IsLocalRing.maximalIdeal ℕ; rw [Set.mem_singleton_iff.mp hmax]
    · change x.val ≤ IsLocalRing.maximalIdeal ℕ
      rw [← hspan, Ideal.span_singleton_le_iff_mem, Nat.mem_maximalIdeal_iff]
      exact (hprimes p hp).ne_one
  · rcases x.mem with hx | ⟨p, hp, hpx⟩
    · exact absurd (XTop.ext (Set.mem_singleton_iff.mp hx)) hxm
    · rcases y.mem with hy | ⟨q, hq, hqy⟩
      · exact absurd (XTop.ext (Set.mem_singleton_iff.mp hy)) hym
      · change x.val ≤ y.val at hxy
        rw [← hpx, ← hqy, span_prime_le_span_prime_iff_nat (hprimes p hp) (hprimes q hq)] at hxy
        exact XTop.ext (by rw [← hpx, ← hqy, hxy])

/-- For `primes : Finset ℕ` of primes with `2 ≤ primes.card`, `Order.XTop` on
`{IsLocalRing.maximalIdeal ℕ} ∪ {Ideal.span {p} | p ∈ primes}` is $T_{\frac{3}{4}}$ and not
$T_1$. -/
theorem tThreeQuarterSpace_maximalIdeal_union_primeSpan (primes : Finset ℕ)
    (hprimes : ∀ p ∈ primes, p.Prime) (hcard : 2 ≤ primes.card) :
    let _ : IsXTop (Ideal ℕ) ({IsLocalRing.maximalIdeal ℕ} ∪
      {Ideal.span ({p} : Set ℕ) | p ∈ primes}) :=
      isXTop_maximalIdeal_union_primeSpan primes hprimes
    TThreeQuarterSpace (XTop ({IsLocalRing.maximalIdeal ℕ} ∪
        {Ideal.span ({p} : Set ℕ) | p ∈ primes})) ∧
      ¬ T1Space (XTop ({IsLocalRing.maximalIdeal ℕ} ∪
        {Ideal.span ({p} : Set ℕ) | p ∈ primes})) := by
  let _ := isXTop_maximalIdeal_union_primeSpan primes hprimes
  have h := tThreeQuarterSpace_and_not_t1Space_of_treeForest _
    (isOrderComponentForest_of_univ ⟨primes.card, hcard,
      isTreePoset_maximalIdeal_union_primeSpan primes hprimes hcard⟩)
  exact ⟨h.1, h.2.2⟩

/-- For `primes : Finset ℕ` of primes with `2 ≤ primes.card`, `Order.XTop` on
`{⊥} ∪ {Ideal.span {p} | p ∈ primes}` is a dual tree $\mathcal{V}_n$. -/
theorem isDualTreePoset_bot_union_primeSpan (primes : Finset ℕ)
    (hprimes : ∀ p ∈ primes, p.Prime) (hcard : 2 ≤ primes.card) :
    IsDualTreePoset primes.card
      (Set.univ : Set (XTop ({⊥} ∪ {Ideal.span ({p} : Set ℕ) | p ∈ primes}))) := by
  let Z : Set (Ideal ℕ) := {⊥} ∪ {Ideal.span ({p} : Set ℕ) | p ∈ primes}
  let b : XTop Z := ⟨⊥, Or.inl rfl⟩
  rw [isDualTreePoset_iff]
  refine ⟨by omega, b, trivial, fun x _ ↦ show (⊥ : Ideal ℕ) ≤ x.val from bot_le,
    card_sdiff_singleton_primeSpan hprimes fun p hp ↦
      mt Ideal.span_singleton_eq_bot.mp (hprimes p hp).ne_zero,
    fun x _ hxb y _ hyb hxy ↦ ?_⟩
  rcases x.mem with hx | ⟨p, hp, hpx⟩
  · exact absurd (XTop.ext (Set.mem_singleton_iff.mp hx)) hxb
  · rcases y.mem with hy | ⟨q, hq, hqy⟩
    · exact absurd (XTop.ext (Set.mem_singleton_iff.mp hy)) hyb
    · change x.val ≤ y.val at hxy
      rw [← hpx, ← hqy, span_prime_le_span_prime_iff_nat (hprimes p hp) (hprimes q hq)] at hxy
      exact XTop.ext (by rw [← hpx, ← hqy, hxy])

/-- For `primes : Finset ℕ` of primes with `2 ≤ primes.card`, `Order.XTop` on
`{⊥} ∪ {Ideal.span {p} | p ∈ primes}` is $T_{\frac{1}{2}}$ and not $T_{\frac{3}{4}}$. -/
theorem tHalfSpace_bot_union_primeSpan (primes : Finset ℕ)
    (hprimes : ∀ p ∈ primes, p.Prime) (hcard : 2 ≤ primes.card) :
    let _ : IsXTop (Ideal ℕ) ({⊥} ∪ {Ideal.span ({p} : Set ℕ) | p ∈ primes}) :=
      isXTop_bot_union_primeSpan primes hprimes
    THalfSpace (XTop ({⊥} ∪ {Ideal.span ({p} : Set ℕ) | p ∈ primes})) ∧
      ¬ TThreeQuarterSpace (XTop ({⊥} ∪ {Ideal.span ({p} : Set ℕ) | p ∈ primes})) := by
  let _ := isXTop_bot_union_primeSpan primes hprimes
  have hv := isDualTreePoset_bot_union_primeSpan primes hprimes hcard
  obtain ⟨hfin, _, hhalf, _⟩ := tHalfSpace_of_treeDualTreeForest _
    (isOrderComponentForest_of_univ (Or.inr ⟨primes.card, hv⟩))
  refine ⟨hhalf, fun ht34 ↦ ?_⟩
  exact (krullDim_not_dualTree_of_tThreeQuarterSpace hfin ht34).2
    ⟨primes.card, Set.univ, isOrderComponent_univ, hv⟩

/-! ### 3. Alarcón–Anderson Semirings $B(n, i)$: Corollary and Sharp Dichotomy -/

/-- For `2 ≤ n`, every prime ideal of `ZMod n` is maximal (`maxElems = primeSet`). -/
theorem zmod_maxElems_primeSet_eq {n : ℕ} (hn : 2 ≤ n) :
    maxElems (Ideal.primeSet (ZMod n)) = Ideal.primeSet (ZMod n) := by
  symm
  rw [← krullDim_nonpos_iff_eq_maxElems, ← ringKrullDim_eq_krullDim_xTop]
  exact (zmod_isBMaxSemiring_and_discreteTopology hn).2.2.2.1.le

/-- For `2 ≤ n`, `maxElems (Ideal.primeSet (ZMod n)) = Ideal.primeSet (ZMod n)` and
`PrimeSpectrum (ZMod n)` is discrete and Hausdorff (`T2Space`). -/
theorem zmod_discrete_t2_primeSpectrum {n : ℕ} (hn : 2 ≤ n) :
    maxElems (Ideal.primeSet (ZMod n)) = Ideal.primeSet (ZMod n) ∧
      DiscreteTopology (PrimeSpectrum (ZMod n)) ∧ T2Space (PrimeSpectrum (ZMod n)) := by
  have hdisc : DiscreteTopology (PrimeSpectrum (ZMod n)) :=
    (zmod_isBMaxSemiring_and_discreteTopology hn).2.2.2.2
  exact ⟨zmod_maxElems_primeSet_eq hn, hdisc, DiscreteTopology.toT2Space⟩

namespace BooleanSemiring

/-- In `BooleanSemiring`, both `Ideal.primeSet` and its maximal elements equal `{⊥}`. -/
theorem maxElems_primeSet_eq :
    Ideal.primeSet BooleanSemiring = {⊥} ∧
      maxElems (Ideal.primeSet BooleanSemiring) = {⊥} := by
  have hprime : Ideal.primeSet BooleanSemiring = {⊥} := by
    ext P
    simp only [Ideal.mem_primeSet_iff, Set.mem_singleton_iff]
    exact ⟨fun hP ↦ congrArg PrimeSpectrum.asIdeal (Unique.eq_default ⟨P, hP⟩),
      fun h ↦ h ▸ Ideal.isPrime_bot⟩
  have hmax : maxElems (Ideal.primeSet BooleanSemiring) = Ideal.primeSet BooleanSemiring := by
    symm
    rw [← krullDim_nonpos_iff_eq_maxElems, ← ringKrullDim_eq_krullDim_xTop]
    exact ringKrullDim_eq_zero.le
  exact ⟨hprime, hmax.trans hprime⟩

/-- `PrimeSpectrum BooleanSemiring` is unique, discrete, and Hausdorff (`T2Space`). -/
theorem unique_discrete_t2_primeSpectrum :
    Nonempty (Unique (PrimeSpectrum BooleanSemiring)) ∧
      DiscreteTopology (PrimeSpectrum BooleanSemiring) ∧
      T2Space (PrimeSpectrum BooleanSemiring) :=
  ⟨⟨instUniquePrimeSpectrum⟩, inferInstance, inferInstance⟩

end BooleanSemiring

/-- Over any commutative semiring `R`, `Ideal.primeSet R \ {⊥}` is `X`-top in `Ideal R`. -/
scoped instance isXTop_primeSet_sdiff_bot (R : Type*) [CommSemiring R] :
    IsXTop (Ideal R) (Ideal.primeSet R \ {⊥}) :=
  IsXTop.of_subset Set.sdiff_subset

namespace AlarconAnderson

/-- For `3 ≤ n`, `PrimeSpectrum (B(n, 1))` is a dual tree $\mathcal{V}_{\omega(n-1)}$, hence
$T_{\frac{1}{2}}$ and not $T_{\frac{3}{4}}$. -/
theorem dualTree_tHalfSpace_not_tThreeQuarter_of_one (n : ℕ) [Fact (2 ≤ n)] [Fact (1 < n)]
    (hn : 3 ≤ n) :
    IsDualTreePoset (ω (n - 1))
        (Set.univ : Set (PrimeSpectrum (AlarconAnderson n 1))) ∧
      THalfSpace (PrimeSpectrum (AlarconAnderson n 1)) ∧
      ¬ TThreeQuarterSpace (PrimeSpectrum (AlarconAnderson n 1)) := by
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  let b : PrimeSpectrum (AlarconAnderson n 1) := ⟨⊥, Ideal.isPrime_bot⟩
  have hpos : 1 ≤ ω (n - 1) := ArithmeticFunction.cardDistinctFactors_pos.mpr (by omega)
  have hdual : IsDualTreePoset (ω (n - 1))
      (Set.univ : Set (PrimeSpectrum (AlarconAnderson n 1))) := by
    rw [isDualTreePoset_iff]
    refine ⟨hpos, b, trivial, fun P _ ↦ show (⊥ : Ideal (AlarconAnderson n 1)) ≤ P.asIdeal from
        bot_le, ?_, fun P _ hPb Q _ hQb hPQ ↦ ?_⟩
    · let e : {P : PrimeSpectrum (AlarconAnderson n 1) // P ∈ Set.univ ∧ P ≠ b} ≃
          {P : PrimeSpectrum (AlarconAnderson n 1) // P.asIdeal ≠ ⊥} :=
        ⟨fun P ↦ ⟨P.1, fun h ↦ P.2.2 (PrimeSpectrum.ext h)⟩,
         fun P ↦ ⟨P.1, trivial, fun h ↦ P.2 (congrArg PrimeSpectrum.asIdeal h)⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr e, card_nonzeroPrimes_of_one n 1 rfl]
    · have hPne : P.asIdeal ≠ ⊥ := fun h ↦ hPb (PrimeSpectrum.ext h)
      have hQne : Q.asIdeal ≠ ⊥ := fun h ↦ hQb (PrimeSpectrum.ext h)
      rcases (isPrime_iff_of_one n 1 rfl P.asIdeal).mp P.isPrime with h | ⟨p, hp, hPp⟩
      · exact absurd h hPne
      · rcases (isPrime_iff_of_one n 1 rfl Q.asIdeal).mp Q.isPrime with h | ⟨q, hq, hQq⟩
        · exact absurd h hQne
        · have hp' := (Nat.mem_primeFactors_of_ne_zero (by omega)).mp hp
          have hq' := (Nat.mem_primeFactors_of_ne_zero (by omega)).mp hq
          have hPQ' : P.asIdeal ≤ Q.asIdeal := hPQ
          have hle : Ideal.span {(p : AlarconAnderson n 1)} ≤
              Ideal.span {(q : AlarconAnderson n 1)} := by simpa only [← hPp, ← hQq] using hPQ'
          exact PrimeSpectrum.ext
            (by rw [hPp, hQq, (span_natCast_le_iff n 1 hp'.1 hp'.2 hq'.1 hq'.2).mp hle])
  let e := PrimeSpectrum.homeomorphXTop (AlarconAnderson n 1)
  let o := PrimeSpectrum.orderIsoXTop (AlarconAnderson n 1)
  have hfinXTop : Finite (XTop (Ideal.primeSet (AlarconAnderson n 1))) :=
    o.toEquiv.finite_iff.mp inferInstance
  have hfin : (Ideal.primeSet (AlarconAnderson n 1)).Finite :=
    Set.finite_coe_iff.mp ((orderIsoSubtype _).toEquiv.finite_iff.mp hfinXTop)
  have hdim : Order.krullDim (XTop (Ideal.primeSet (AlarconAnderson n 1))) ≤ 1 := by
    rw [← ringKrullDim_eq_krullDim_xTop, ringKrullDim_eq_one_of_one n 1 hn rfl]
  exact ⟨hdual, e.tHalfSpace_iff.mpr (((tHalfSpace_xTop_tfae_of_finite _ hfin).out 2 1 rfl rfl).mp
      hdim), fun h ↦
    (krullDim_not_dualTree_of_tThreeQuarterSpace hfin (e.tThreeQuarterSpace_iff.mp h)).2
      ⟨ω (n - 1), Set.univ, isOrderComponent_univ,
        (isDualTreePoset_univ_orderIso o).mpr hdual⟩⟩

/-- For `3 ≤ n`, `PrimeSpectrum (B(n, n - 1))` is a dual tree $\mathcal{V}_1 = \mathcal{C}_2$,
hence $T_{\frac{1}{2}}$ and not $T_{\frac{3}{4}}$. -/
theorem dualTree_tHalfSpace_not_tThreeQuarter_of_sub_one (n : ℕ) [Fact (2 ≤ n)]
    [Fact (n - 1 < n)] (hn : 3 ≤ n) :
    IsDualTreePoset 1 (Set.univ : Set (PrimeSpectrum (AlarconAnderson n (n - 1)))) ∧
      THalfSpace (PrimeSpectrum (AlarconAnderson n (n - 1))) ∧
      ¬ TThreeQuarterSpace (PrimeSpectrum (AlarconAnderson n (n - 1))) := by
  have : Fact (1 ≤ n - 1) := ⟨by omega⟩
  have : Fact (2 ≤ n - 1) := ⟨by omega⟩
  let b : PrimeSpectrum (AlarconAnderson n (n - 1)) := ⟨⊥, Ideal.isPrime_bot⟩
  let m : PrimeSpectrum (AlarconAnderson n (n - 1)) :=
    ⟨maxIdeal n (n - 1), (maxIdeal_isMaximal n (n - 1)).isPrime⟩
  have hbm : b < m := bot_lt_maxIdeal n (n - 1) hn
  let e := PrimeSpectrum.homeomorphXTop (AlarconAnderson n (n - 1))
  let o := PrimeSpectrum.orderIsoXTop (AlarconAnderson n (n - 1))
  have hcardX : Nat.card (XTop (Ideal.primeSet (AlarconAnderson n (n - 1)))) = 2 := by
    rw [← Nat.card_congr o.toEquiv, card_primeSpectrum_of_sub_one n (n - 1) hn rfl]
  obtain ⟨hhalfX, hnot34X⟩ :=
    tHalfSpace_not_tThreeQuarter_of_card_two_lt _ hcardX (o.strictMono hbm)
  have hdual :
      IsDualTreePoset 1 (Set.univ : Set (PrimeSpectrum (AlarconAnderson n (n - 1)))) := by
    rw [isDualTreePoset_iff]
    refine ⟨le_rfl, b, trivial, fun P _ ↦ show (⊥ : Ideal (AlarconAnderson n (n - 1))) ≤ P.asIdeal
        from bot_le, ?_, fun P _ hPb Q _ hQb _ ↦ ?_⟩
    · have : Unique {P : PrimeSpectrum (AlarconAnderson n (n - 1)) // P ∈ Set.univ ∧ P ≠ b} :=
        ⟨⟨⟨m, trivial, hbm.ne'⟩⟩, fun ⟨P, _, hPb⟩ ↦ Subtype.ext <| PrimeSpectrum.ext <|
          ((isPrime_iff_of_sub_one n (n - 1) hn rfl P.asIdeal).mp P.isPrime).resolve_left
            fun h ↦ hPb (PrimeSpectrum.ext h)⟩
      exact Nat.card_unique
    · have hPm : P = m := PrimeSpectrum.ext <|
        ((isPrime_iff_of_sub_one n (n - 1) hn rfl P.asIdeal).mp P.isPrime).resolve_left
          fun h ↦ hPb (PrimeSpectrum.ext h)
      have hQm : Q = m := PrimeSpectrum.ext <|
        ((isPrime_iff_of_sub_one n (n - 1) hn rfl Q.asIdeal).mp Q.isPrime).resolve_left
          fun h ↦ hQb (PrimeSpectrum.ext h)
      exact hPm.trans hQm.symm
  exact ⟨hdual, e.tHalfSpace_iff.mpr hhalfX, fun h ↦ hnot34X (e.tThreeQuarterSpace_iff.mp h)⟩

/-- For `2 ≤ i ≤ n - 2` (so `4 ≤ n`), `PrimeSpectrum (B(n, i))` is $T_0$ and not
$T_{\frac{1}{4}}$. -/
theorem t0Space_not_tQuarterSpace_interior (n i : ℕ) [Fact (2 ≤ n)] [Fact (i < n)]
    (hi2 : 2 ≤ i) (hin : i ≤ n - 2) :
    T0Space (PrimeSpectrum (AlarconAnderson n i)) ∧
      ¬ TQuarterSpace (PrimeSpectrum (AlarconAnderson n i)) := by
  refine ⟨inferInstance, fun hq ↦ ?_⟩
  have hle := (tQuarterSpace_primeSpectrum_iff_ringKrullDim_le_one (AlarconAnderson n i)).mp hq
  rw [ringKrullDim_eq_two n i hi2 hin] at hle
  exact absurd hle (by decide)

/-- For `2 ≤ i ≤ n - 2` (so `4 ≤ n`), `Order.XTop (Ideal.primeSet (B(n, i)) \ {⊥})` is a tree
$\mathcal{T}_{\omega(n - i)}$. -/
theorem isTreePoset_primeSet_sdiff_bot (n i : ℕ) [Fact (2 ≤ n)] [hi : Fact (i < n)]
    (hi2 : 2 ≤ i) (hin : i ≤ n - 2) :
    IsTreePoset (ω (n - i))
      (Set.univ : Set (XTop (Ideal.primeSet (AlarconAnderson n i) \ {⊥}))) := by
  have : Fact (2 ≤ i) := ⟨hi2⟩
  have : Fact (1 ≤ i) := ⟨by omega⟩
  have hn3 : 3 ≤ n := by omega
  let Y : Set (Ideal (AlarconAnderson n i)) := Ideal.primeSet (AlarconAnderson n i) \ {⊥}
  let m : XTop Y := ⟨maxIdeal n i, (maxIdeal_isMaximal n i).isPrime, (bot_lt_maxIdeal n i hn3).ne'⟩
  have hpos : 1 ≤ ω (n - i) :=
    ArithmeticFunction.cardDistinctFactors_pos.mpr (by have := hi.out; omega)
  rw [isTreePoset_iff]
  refine ⟨hpos, m, trivial, fun P _ ↦ ?_, ?_, fun P _ hPm Q _ hQm hPQ ↦ ?_⟩
  · rcases (isPrime_iff_interior n i hi2 P.val).mp P.mem.1 with hbot | hmax | ⟨p, hp, hspan⟩
    · exact absurd hbot P.mem.2
    · change P.val ≤ maxIdeal n i; rw [hmax]
    · have hp' := (Nat.mem_primeFactors_of_ne_zero (Nat.sub_ne_zero_of_lt hi.out)).mp hp
      change P.val ≤ maxIdeal n i
      exact hspan ▸ (span_natCast_lt_maxIdeal n i hp'.1 hp'.2).le
  · let e : {P : XTop Y // P ∈ Set.univ ∧ P ≠ m} ≃
        {P : PrimeSpectrum (AlarconAnderson n i) // P.asIdeal ≠ ⊥ ∧ P.asIdeal ≠ maxIdeal n i} :=
      ⟨fun P ↦ ⟨⟨P.1.val, P.1.mem.1⟩, P.1.mem.2, fun h ↦ P.2.2 (XTop.ext h)⟩,
       fun P ↦ ⟨⟨P.1.asIdeal, P.1.isPrime, P.2.1⟩, trivial, fun h ↦ P.2.2 (congrArg XTop.val h)⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, card_middlePrimes_interior n i hi2]
  · have hPmax : P.val ≠ maxIdeal n i := fun h ↦ hPm (XTop.ext h)
    have hQmax : Q.val ≠ maxIdeal n i := fun h ↦ hQm (XTop.ext h)
    rcases (isPrime_iff_interior n i hi2 P.val).mp P.mem.1 with h | h | ⟨p, hp, hPp⟩
    · exact absurd h P.mem.2
    · exact absurd h hPmax
    · rcases (isPrime_iff_interior n i hi2 Q.val).mp Q.mem.1 with h | h | ⟨q, hq, hQq⟩
      · exact absurd h Q.mem.2
      · exact absurd h hQmax
      · have hp' := (Nat.mem_primeFactors_of_ne_zero (Nat.sub_ne_zero_of_lt hi.out)).mp hp
        have hq' := (Nat.mem_primeFactors_of_ne_zero (Nat.sub_ne_zero_of_lt hi.out)).mp hq
        change P.val ≤ Q.val at hPQ; rw [hPp, hQq] at hPQ
        exact XTop.ext (by rw [hPp, hQq, (span_natCast_le_iff n i hp'.1 hp'.2 hq'.1 hq'.2).mp hPQ])

/-- **Sharp prime-power branch for `Spec(B(n, i)) \ {0}`**: when `2 ≤ i ≤ n - 2` and
`IsPrimePow (n - i)`, `Order.XTop (Ideal.primeSet (B(n, i)) \ {⊥})` is $T_{\frac{1}{2}}$ and
not $T_{\frac{3}{4}}$. -/
theorem tHalfSpace_primeSet_sdiff_bot_of_isPrimePow (n i : ℕ) [Fact (2 ≤ n)] [hi : Fact (i < n)]
    (hi2 : 2 ≤ i) (hin : i ≤ n - 2) (hpp : IsPrimePow (n - i)) :
    THalfSpace (XTop (Ideal.primeSet (AlarconAnderson n i) \ {⊥})) ∧
      ¬ TThreeQuarterSpace (XTop (Ideal.primeSet (AlarconAnderson n i) \ {⊥})) := by
  let Y : Set (Ideal (AlarconAnderson n i)) := Ideal.primeSet (AlarconAnderson n i) \ {⊥}
  have h2 : 2 ≤ n - i := by have := hi.out; omega
  have hpos : 1 ≤ ω (n - i) := ArithmeticFunction.cardDistinctFactors_pos.mpr (by omega)
  have hnot2 : ¬ 2 ≤ ω (n - i) :=
    mt (two_le_cardDistinctFactors_iff_not_isPrimePow h2).mp (not_not.mpr hpp)
  have hω1 : ω (n - i) = 1 := by omega
  have hdual1 : IsDualTreePoset 1 (Set.univ : Set (XTop Y)) :=
    isTreePoset_one_iff_isDualTreePoset_one.mp
      (hω1 ▸ isTreePoset_primeSet_sdiff_bot n i hi2 hin)
  obtain ⟨hfin, _, hhalf, _⟩ := tHalfSpace_of_treeDualTreeForest _
    (isOrderComponentForest_of_univ (Or.inr ⟨1, hdual1⟩))
  refine ⟨hhalf, fun ht34 ↦ ?_⟩
  exact (krullDim_not_dualTree_of_tThreeQuarterSpace hfin ht34).2
    ⟨1, Set.univ, isOrderComponent_univ, hdual1⟩

/-- Prime specialization of `tHalfSpace_primeSet_sdiff_bot_of_isPrimePow`. -/
theorem tHalfSpace_primeSet_sdiff_bot_of_prime (n i : ℕ) [Fact (2 ≤ n)] [Fact (i < n)]
    (hi2 : 2 ≤ i) (hin : i ≤ n - 2) (hp : (n - i).Prime) :
    THalfSpace (XTop (Ideal.primeSet (AlarconAnderson n i) \ {⊥})) ∧
      ¬ TThreeQuarterSpace (XTop (Ideal.primeSet (AlarconAnderson n i) \ {⊥})) :=
  tHalfSpace_primeSet_sdiff_bot_of_isPrimePow n i hi2 hin hp.isPrimePow

/-- **Sharp non-prime-power branch for `Spec(B(n, i)) \ {0}`**: when `2 ≤ i ≤ n - 2` and
`¬ IsPrimePow (n - i)`, `Order.XTop (Ideal.primeSet (B(n, i)) \ {⊥})` is $T_{\frac{3}{4}}$ and
not $T_1$. -/
theorem tThreeQuarter_primeSet_sdiff_bot_of_not_isPrimePow (n i : ℕ) [Fact (2 ≤ n)]
    [hi : Fact (i < n)] (hi2 : 2 ≤ i) (hin : i ≤ n - 2) (hnpp : ¬ IsPrimePow (n - i)) :
    TThreeQuarterSpace (XTop (Ideal.primeSet (AlarconAnderson n i) \ {⊥})) ∧
      ¬ T1Space (XTop (Ideal.primeSet (AlarconAnderson n i) \ {⊥})) := by
  have h2 : 2 ≤ n - i := by have := hi.out; omega
  have hω2 : 2 ≤ ω (n - i) :=
    (two_le_cardDistinctFactors_iff_not_isPrimePow h2).mpr hnpp
  have h := tThreeQuarterSpace_and_not_t1Space_of_treeForest _
    (isOrderComponentForest_of_univ
      ⟨ω (n - i), hω2, isTreePoset_primeSet_sdiff_bot n i hi2 hin⟩)
  exact ⟨h.1, h.2.2⟩

/-- **Explicit topological counterexample at `n = 6, i = 2`**: `4 ≤ 6`, `2 ≤ 2 ≤ 6 - 2`, and
`6 - 2 = 4` is not prime, yet `Order.XTop (Ideal.primeSet (B(6, 2)) \ {⊥})` is $T_{\frac{1}{2}}$
and not $T_{\frac{3}{4}}$. -/
theorem counterexample_six_two_topological :
    4 ≤ 6 ∧ 2 ≤ 2 ∧ 2 ≤ 6 - 2 ∧ ¬ (6 - 2).Prime ∧
      THalfSpace (XTop (Ideal.primeSet (AlarconAnderson 6 2) \ {⊥})) ∧
      ¬ TThreeQuarterSpace (XTop (Ideal.primeSet (AlarconAnderson 6 2) \ {⊥})) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  have hpp : IsPrimePow (6 - 2) := by
    rw [show (6 - 2 : ℕ) = 2 ^ 2 from rfl]
    exact Nat.Prime.isPrimePow Nat.prime_two |>.pow (by decide)
  exact tHalfSpace_primeSet_sdiff_bot_of_isPrimePow 6 2 (by decide) (by decide) hpp

end AlarconAnderson

end Papers.arxiv_2510_22355
