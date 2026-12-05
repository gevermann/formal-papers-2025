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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.ZMod.LocalRing
public import Papers.arxiv_2510_22355.Examples.ProductAndLocalizationSpectra
public import Papers.arxiv_2510_22355.QuarterApplications

import Mathlib.RingTheory.KrullDimension.PID
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Concrete Low-Dimensional Local Rings and Their Zariski Separation Properties

This module formalizes the prime-spectrum trichotomy for finite-spectrum local commutative
(semi)rings of Krull dimension at most `1` and concrete ring witnesses for each regime from
Section 3 of J. Abuhlail and A. Alfaraj, *"Lower Separation Axioms for X-top Lattices"*,
`arXiv:2510.22355v1`, under standard Lean axioms:

1. **General local `(R, 𝔪)` trichotomy (`ringKrullDim R ≤ 1`)**:
   `local_primeSpectrum_of_natCard_eq_one` (`Nat.card = 1`),
   `local_primeSpectrum_of_natCard_eq_two` (`Nat.card = 2`), and
   `local_primeSpectrum_of_three_le_natCard` (`3 ≤ Nat.card`).
2. **Concrete local ring witnesses**: `ZMod (p ^ k)` (`p` prime, `1 ≤ k`),
   `NonDomainLocalOneRing F = (F[x, y] / (x^2, xy))_{(x, y)}` (1-dimensional local non-domain),
   and `NodePowerSeriesQuot F = F⟦x, y⟧ / (xy)` (1-dimensional local node ring).

## Main declarations

- `Papers.«arxiv-2510.22355».local_primeSpectrum_of_natCard_eq_one`,
  `Papers.«arxiv-2510.22355».local_primeSpectrum_of_natCard_eq_two`,
  `Papers.«arxiv-2510.22355».local_primeSpectrum_of_three_le_natCard`.
- `Papers.«arxiv-2510.22355».zmod_prime_pow_isLocalRing`, `zmod_prime_pow_isMaximal_iff`,
  `zmod_prime_pow_isPrime_iff`, `zmod_prime_pow_primeSpectrum`.
- `Papers.«arxiv-2510.22355».NonDomainPolyQuot`, `nonDomainMaxIdeal`, `NonDomainLocalOneRing`,
  `nonDomainQuotientMinPrimeEquiv`, `NonDomainLocalOneRing.not_noZeroDivisors`,
  `NonDomainLocalOneRing.not_isDomain`, `NonDomainLocalOneRing.primeSpectrum_eq`,
  `NonDomainLocalOneRing.natCard_primeSpectrum`,
  `NonDomainLocalOneRing.ringKrullDim_eq_one_and_separation`.
- `Papers.«arxiv-2510.22355».mvPowerSeriesQuotSpanXEquiv`, `NodePowerSeriesQuot`,
  `nodePrimeZero`, `nodePrimeOne`, `nodeMaxIdeal`, `NodePowerSeriesQuot.isPrime_iff`,
  `NodePowerSeriesQuot.natCard_primeSpectrum`,
  `NodePowerSeriesQuot.ringKrullDim_eq_one_and_separation`.

## Source correspondence

- `AA1Paper25October2025.tex` (`arXiv:2510.22355v1`, Section 3,
  lines 2284--2310, Example 3.24 `\label{ex-concrete}`): `local_primeSpectrum_of_natCard_eq_one`,
  `zmod_prime_pow_primeSpectrum`, `local_primeSpectrum_of_natCard_eq_two`,
  `NonDomainLocalOneRing`, `NonDomainLocalOneRing.ringKrullDim_eq_one_and_separation`,
  `local_primeSpectrum_of_three_le_natCard`, `NodePowerSeriesQuot`,
  `NodePowerSeriesQuot.ringKrullDim_eq_one_and_separation`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_22355

open Order hiding Ideal
open Set Topology TopologicalSpace

/-! ### 1. General Local `(R, 𝔪)` Classification of Dimension at Most One -/

private lemma natCard_punctured_univ_eq_sub_one {α : Type*} [Finite α] (m : α) :
    Nat.card {x : α // x ∈ (Set.univ : Set α) ∧ x ≠ m} = Nat.card α - 1 := by
  classical
  let e : Option {x : α // x ∈ (Set.univ : Set α) ∧ x ≠ m} ≃ α :=
    { toFun := fun o ↦ o.elim m Subtype.val
      invFun := fun a ↦ if h : a = m then none else some ⟨a, trivial, h⟩
      left_inv := fun o ↦ by cases o with | none => simp | some x => simp [x.2.2]
      right_inv := fun a ↦ by by_cases h : a = m <;> simp [h] }
  have := Fintype.ofFinite α; have := Fintype.ofFinite {x : α // x ∈ (Set.univ : Set α) ∧ x ≠ m}
  have hcard : Nat.card α = Nat.card {x : α // x ∈ (Set.univ : Set α) ∧ x ≠ m} + 1 := by
    rw [← Nat.card_congr e]; simp [Nat.card_eq_fintype_card]
  omega

/-- **One-point local prime spectrum**: if `(R, 𝔪)` is a local commutative semiring with
`Nat.card (PrimeSpectrum R) = 1`, then `IsLocalRing.closedPoint R` is the unique prime ideal,
`ringKrullDim R = 0`, and `PrimeSpectrum R` is discrete and Hausdorff (`T2Space`). -/
theorem local_primeSpectrum_of_natCard_eq_one {R : Type*} [CommSemiring R] [IsLocalRing R]
    (hcard : Nat.card (PrimeSpectrum R) = 1) :
    (∀ p : PrimeSpectrum R, p = IsLocalRing.closedPoint R) ∧
      Ideal.primeSet R = {IsLocalRing.maximalIdeal R} ∧
      maxElems (Ideal.primeSet R) = {IsLocalRing.maximalIdeal R} ∧
      ringKrullDim R = 0 ∧ DiscreteTopology (PrimeSpectrum R) ∧ T2Space (PrimeSpectrum R) := by
  obtain ⟨x₀, hx₀⟩ := Nat.card_eq_one_iff_exists.mp hcard
  have hall : ∀ p : PrimeSpectrum R, p = IsLocalRing.closedPoint R := fun p ↦
    (hx₀ p).trans (hx₀ (IsLocalRing.closedPoint R)).symm
  have hprimeSet : Ideal.primeSet R = {IsLocalRing.maximalIdeal R} := by
    ext I; simp only [Ideal.mem_primeSet_iff, Set.mem_singleton_iff]
    exact ⟨fun hI ↦ congrArg PrimeSpectrum.asIdeal (hall ⟨I, hI⟩),
      fun h ↦ h ▸ (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩
  have hmaxSet : maxElems (Ideal.primeSet R) = {IsLocalRing.maximalIdeal R} := by
    rw [maxElems_primeSet]; ext I
    exact ⟨IsLocalRing.eq_maximalIdeal,
      fun h ↦ (Set.mem_singleton_iff.mp h) ▸ IsLocalRing.maximalIdeal.isMaximal R⟩
  have hdim0 : Ring.KrullDimLE 0 R := Ring.KrullDimLE.mk₀ fun I hI ↦
    (show I = IsLocalRing.maximalIdeal R from congrArg PrimeSpectrum.asIdeal (hall ⟨I, hI⟩)) ▸
      IsLocalRing.maximalIdeal.isMaximal R
  have hdisc : DiscreteTopology (PrimeSpectrum R) :=
    PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mpr
      ⟨Nat.finite_of_card_ne_zero (hcard ▸ one_ne_zero), hdim0⟩
  exact ⟨hall, hprimeSet, hmaxSet, ringKrullDimZero_iff_ringKrullDim_eq_zero.mp hdim0,
    hdisc, DiscreteTopology.toT2Space⟩

/-- **Two-point local prime spectrum**: if `(R, 𝔪)` is a local commutative semiring with
`Nat.card (PrimeSpectrum R) = 2`, then `ringKrullDim R = 1` and `PrimeSpectrum R` forms
$\mathcal{T}_1 = \mathcal{C}_2 = \mathcal{V}_1$, hence is $T_{\frac{1}{2}}$ and not
$T_{\frac{3}{4}}$. -/
theorem local_primeSpectrum_of_natCard_eq_two {R : Type*} [CommSemiring R] [IsLocalRing R]
    (hcard : Nat.card (PrimeSpectrum R) = 2) :
    ringKrullDim R = 1 ∧ IsTreePoset 1 (Set.univ : Set (PrimeSpectrum R)) ∧
      IsDualTreePoset 1 (Set.univ : Set (PrimeSpectrum R)) ∧
      THalfSpace (PrimeSpectrum R) ∧ ¬ TThreeQuarterSpace (PrimeSpectrum R) := by
  have : Finite (PrimeSpectrum R) := Nat.finite_of_card_ne_zero (hcard ▸ by decide)
  let m := IsLocalRing.closedPoint R
  have hc1 : Nat.card {x : PrimeSpectrum R // x ∈ (Set.univ : Set (PrimeSpectrum R)) ∧ x ≠ m} =
      1 := (natCard_punctured_univ_eq_sub_one m).trans (by rw [hcard])
  have htree : IsTreePoset 1 (Set.univ : Set (PrimeSpectrum R)) := by
    rw [isTreePoset_iff]; obtain ⟨q, hq⟩ := Nat.card_eq_one_iff_exists.mp hc1
    refine ⟨le_rfl, m, trivial, fun x _ ↦ IsLocalRing.le_maximalIdeal x.isPrime.ne_top, hc1,
      fun x _ hxm y _ hym _ ↦ (congrArg Subtype.val (hq ⟨x, ⟨trivial, hxm⟩⟩)).trans
        (congrArg Subtype.val (hq ⟨y, ⟨trivial, hym⟩⟩)).symm⟩
  have hdual := isTreePoset_one_iff_isDualTreePoset_one.mp htree
  obtain ⟨hdim, hhalf, hnot34⟩ :=
    tHalfSpace_and_not_tThreeQuarterSpace_primeSpectrum_of_isDualTreePoset hdual
  exact ⟨hdim, htree, hdual, hhalf, hnot34⟩

/-- **Multi-branch local prime spectrum (`3 ≤ Nat.card`)**: if `(R, 𝔪)` is a local commutative
semiring of Krull dimension at most `1` with `3 ≤ Nat.card (PrimeSpectrum R)`, then
`ringKrullDim R = 1` and `PrimeSpectrum R` forms $\mathcal{T}_{n - 1}$, hence is $T_{\frac{3}{4}}$
and not $T_1$. -/
theorem local_primeSpectrum_of_three_le_natCard {R : Type*} [CommSemiring R] [IsLocalRing R]
    [Ring.KrullDimLE 1 R] (hcard : 3 ≤ Nat.card (PrimeSpectrum R)) :
    ringKrullDim R = 1 ∧
      IsTreePoset (Nat.card (PrimeSpectrum R) - 1) (Set.univ : Set (PrimeSpectrum R)) ∧
      TThreeQuarterSpace (PrimeSpectrum R) ∧ ¬ T1Space (PrimeSpectrum R) := by
  have : Finite (PrimeSpectrum R) := Nat.finite_of_card_ne_zero (by omega)
  let m := IsLocalRing.closedPoint R
  have htree : IsTreePoset (Nat.card (PrimeSpectrum R) - 1) (Set.univ : Set (PrimeSpectrum R)) := by
    rw [isTreePoset_iff]
    refine ⟨by omega, m, trivial, fun x _ ↦ IsLocalRing.le_maximalIdeal x.isPrime.ne_top,
      natCard_punctured_univ_eq_sub_one m, fun x _ hxm y _ hym hxy ↦ ?_⟩
    by_contra hne
    let s : LTSeries (PrimeSpectrum R) := ⟨2, ![x, y, m], fun k ↦ by
      fin_cases k
      · exact lt_of_le_of_ne hxy hne
      · exact lt_of_le_of_ne (show y ≤ m from IsLocalRing.le_maximalIdeal y.isPrime.ne_top) hym⟩
    have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim R := by
      simpa [ringKrullDim, s] using Order.LTSeries.length_le_krullDim s
    have hle1 : ringKrullDim R ≤ 1 := by
      simpa using (Ring.krullDimLE_iff (n := 1) (R := R)).mp inferInstance
    exact absurd (h2.trans hle1) (by decide)
  obtain ⟨ht34, hdim, hnot1⟩ :=
    tThreeQuarterSpace_and_not_t1Space_primeSpectrum_of_isTreePoset (by omega) htree
  exact ⟨hdim, htree, ht34, hnot1⟩

/-! ### 2. Concrete Witness for `Nat.card = 1`: Prime-Power Residue Rings `ZMod (p ^ k)` -/

/-- For any prime `p` and `1 ≤ k`, `ZMod (p ^ k)` is a local commutative ring. -/
theorem zmod_prime_pow_isLocalRing {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    IsLocalRing (ZMod (p ^ k)) := by
  have : Fact p.Prime := ⟨hp⟩; have : NeZero k := ⟨by omega⟩; infer_instance

private lemma ker_castHom_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    RingHom.ker (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)) =
      Ideal.span {(p : ZMod (p ^ k))} := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr ?_)
  · obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective x
    rw [RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff] at hx
    obtain ⟨q, rfl⟩ := hx; exact Ideal.mem_span_singleton.mpr ⟨q, by push_cast; rfl⟩
  · rintro _ rfl; simp [RingHom.mem_ker]

/-- An ideal of `ZMod (p ^ k)` (`p` prime, `1 ≤ k`) is maximal iff it equals `(p)`. -/
theorem zmod_prime_pow_isMaximal_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (I : Ideal (ZMod (p ^ k))) : I.IsMaximal ↔ I = Ideal.span {(p : ZMod (p ^ k))} := by
  have : Fact p.Prime := ⟨hp⟩; have : NeZero k := ⟨by omega⟩
  have hmax_span : (Ideal.span {(p : ZMod (p ^ k))}).IsMaximal :=
    ker_castHom_prime_pow hp hk ▸ RingHom.ker_isMaximal_of_surjective _ (ZMod.castHom_surjective _)
  have hmax_eq := (IsLocalRing.eq_maximalIdeal hmax_span).symm
  exact ⟨fun hI ↦ (IsLocalRing.eq_maximalIdeal hI).trans hmax_eq, fun h ↦ h ▸ hmax_span⟩

/-- An ideal of `ZMod (p ^ k)` (`p` prime, `1 ≤ k`) is prime iff it equals `(p)`. -/
theorem zmod_prime_pow_isPrime_iff {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (I : Ideal (ZMod (p ^ k))) : I.IsPrime ↔ I = Ideal.span {(p : ZMod (p ^ k))} := by
  refine ⟨fun hI ↦ ?_, fun h ↦ h ▸ ((zmod_prime_pow_isMaximal_iff hp hk _).mpr rfl).isPrime⟩
  have hp_mem : (p : ZMod (p ^ k)) ∈ I :=
    hI.mem_of_pow_mem k (by rw [← Nat.cast_pow, ZMod.natCast_self]; exact I.zero_mem)
  exact (((zmod_prime_pow_isMaximal_iff hp hk _).mpr rfl).eq_of_le hI.ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem))).symm

/-- Complete prime-spectrum description of `ZMod (p ^ k)` for prime `p` and `1 ≤ k`. -/
theorem zmod_prime_pow_primeSpectrum {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    IsLocalRing (ZMod (p ^ k)) ∧
      Ideal.primeSet (ZMod (p ^ k)) = {Ideal.span {(p : ZMod (p ^ k))}} ∧
      maxElems (Ideal.primeSet (ZMod (p ^ k))) = {Ideal.span {(p : ZMod (p ^ k))}} ∧
      Nat.card (PrimeSpectrum (ZMod (p ^ k))) = 1 ∧ ringKrullDim (ZMod (p ^ k)) = 0 ∧
      DiscreteTopology (PrimeSpectrum (ZMod (p ^ k))) ∧
      T2Space (PrimeSpectrum (ZMod (p ^ k))) := by
  have hloc := zmod_prime_pow_isLocalRing hp hk
  have hcard : Nat.card (PrimeSpectrum (ZMod (p ^ k))) = 1 := Nat.card_eq_one_iff_exists.mpr
    ⟨⟨Ideal.span {(p : ZMod (p ^ k))}, (zmod_prime_pow_isPrime_iff hp hk _).mpr rfl⟩,
      fun q ↦ PrimeSpectrum.ext ((zmod_prime_pow_isPrime_iff hp hk q.asIdeal).mp q.isPrime)⟩
  obtain ⟨_, hprime, hmax, hdim, hdisc, ht2⟩ := local_primeSpectrum_of_natCard_eq_one hcard
  have hmax_eq := (zmod_prime_pow_isMaximal_iff hp hk _).mp (IsLocalRing.maximalIdeal.isMaximal _)
  rw [hmax_eq] at hprime hmax; exact ⟨hloc, hprime, hmax, hcard, hdim, hdisc, ht2⟩

/-! ### 3. Concrete Witness for `Nat.card = 2`: `(F[x, y] / (x^2, xy))_{(x, y)}` -/

/-- The ideal `(x^2, x y)` in `F[x, y]` (`MvPolynomial (Fin 2) F`). -/
noncomputable def nonDomainIdeal (F : Type*) [CommRing F] : Ideal (MvPolynomial (Fin 2) F) :=
  Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1}
/-- Explicit unfolding of `nonDomainIdeal`. -/
theorem nonDomainIdeal_def (F : Type*) [CommRing F] :
    nonDomainIdeal F = Ideal.span {MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1} := by
  rfl
/-- The affine quotient ring `F[x, y] / (x^2, x y)`. -/
abbrev NonDomainPolyQuot (F : Type*) [CommRing F] : Type _ :=
  MvPolynomial (Fin 2) F ⧸ nonDomainIdeal F
/-- Canonical quotient homomorphism `F[x, y] →+* F[x, y] / (x^2, x y)`. -/
noncomputable abbrev nonDomainQuotMk (F : Type*) [CommRing F] :
    MvPolynomial (Fin 2) F →+* NonDomainPolyQuot F := Ideal.Quotient.mk (nonDomainIdeal F)

private lemma mk_X_zero_sq (F : Type*) [CommRing F] :
    nonDomainQuotMk F (MvPolynomial.X 0) ^ 2 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Or.inl rfl)

/-- The maximal ideal `(\overline{x}, \overline{y})` of `NonDomainPolyQuot F`. -/
noncomputable def nonDomainMaxIdeal (F : Type*) [CommRing F] : Ideal (NonDomainPolyQuot F) :=
  Ideal.span {nonDomainQuotMk F (MvPolynomial.X 0), nonDomainQuotMk F (MvPolynomial.X 1)}
/-- Explicit unfolding of `nonDomainMaxIdeal`. -/
theorem nonDomainMaxIdeal_def (F : Type*) [CommRing F] :
    nonDomainMaxIdeal F =
      Ideal.span {nonDomainQuotMk F (MvPolynomial.X 0), nonDomainQuotMk F (MvPolynomial.X 1)} := by
  rfl

private noncomputable def nonDomainConstantCoeffQuot (F : Type*) [CommRing F] :
    NonDomainPolyQuot F →+* F :=
  Ideal.Quotient.lift (nonDomainIdeal F) MvPolynomial.constantCoeff fun _ hf ↦
    RingHom.mem_ker.mp (Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> simp [RingHom.mem_ker]) hf)
private lemma ker_nonDomainConstantCoeffQuot (F : Type*) [CommRing F] :
    RingHom.ker (nonDomainConstantCoeffQuot F) = nonDomainMaxIdeal F := by
  refine le_antisymm (fun z hz ↦ ?_) (Ideal.span_le.mpr ?_)
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hfz : MvPolynomial.constantCoeff f = 0 := hz
    have hf : f ∈ Ideal.span (MvPolynomial.X '' ({0, 1} : Set (Fin 2)) :
        Set (MvPolynomial (Fin 2) F)) := MvPolynomial.mem_ideal_span_X_image.mpr fun m hm ↦ by
      have hm0 : m ≠ 0 := by rintro rfl; exact (MvPolynomial.mem_support_iff.mp hm) hfz
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
      exact ⟨i, by fin_cases i <;> simp, by simpa using hi⟩
    have hmap := Ideal.mem_map_of_mem (nonDomainQuotMk F) hf
    rwa [Ideal.map_span, Set.image_pair, Set.image_pair, ← nonDomainMaxIdeal_def] at hmap
  · rintro _ (rfl | rfl) <;> simp [RingHom.mem_ker, nonDomainConstantCoeffQuot]

/-- Over any field `F`, `nonDomainMaxIdeal F` is a maximal ideal of `NonDomainPolyQuot F`. -/
instance isMaximal_nonDomainMaxIdeal (F : Type*) [Field F] : (nonDomainMaxIdeal F).IsMaximal :=
  ker_nonDomainConstantCoeffQuot F ▸ RingHom.ker_isMaximal_of_surjective _ fun r ↦
    ⟨nonDomainQuotMk F (MvPolynomial.C r), by simp [nonDomainConstantCoeffQuot]⟩
/-- The localized 1-dimensional non-domain local ring `(F[x, y] / (x^2, x y))_{(x, y)}`. -/
abbrev NonDomainLocalOneRing (F : Type*) [Field F] : Type _ :=
  Localization.AtPrime (nonDomainMaxIdeal F)
/-- The unique minimal prime ideal `(\overline{x})` of `NonDomainPolyQuot F`. -/
noncomputable def nonDomainMinQuotPrime (F : Type*) [CommRing F] : Ideal (NonDomainPolyQuot F) :=
  Ideal.span {nonDomainQuotMk F (MvPolynomial.X 0)}
/-- Explicit unfolding of `nonDomainMinQuotPrime`. -/
theorem nonDomainMinQuotPrime_def (F : Type*) [CommRing F] :
    nonDomainMinQuotPrime F = Ideal.span {nonDomainQuotMk F (MvPolynomial.X 0)} := by rfl

private noncomputable def nonDomainProjPoly (F : Type*) [CommRing F] :
    NonDomainPolyQuot F →+* Polynomial F :=
  Ideal.Quotient.lift (nonDomainIdeal F)
    (MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X]) fun _ hf ↦
    Submodule.span_induction (by rintro _ (rfl | rfl) <;> simp) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun _ _ _ hb ↦ by rw [smul_eq_mul, map_mul, hb, mul_zero]) hf
private lemma nonDomainProjPoly_surjective (F : Type*) [CommRing F] :
    Function.Surjective (nonDomainProjPoly F) := fun p ↦
  Polynomial.induction_on' p (fun _ _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨x + y, by rw [map_add, hx, hy]⟩)
    fun k c ↦ ⟨nonDomainQuotMk F (MvPolynomial.C c * MvPolynomial.X 1 ^ k),
      by simp [nonDomainProjPoly, Polynomial.C_mul_X_pow_eq_monomial]⟩
private lemma ker_nonDomainProjPoly (F : Type*) [CommRing F] :
    RingHom.ker (nonDomainProjPoly F) = nonDomainMinQuotPrime F := by
  classical
  refine le_antisymm (fun z hz ↦ ?_) (Ideal.span_le.mpr ?_)
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    let ψ : MvPolynomial (Fin 2) F →ₐ[F] MvPolynomial (Fin 2) F := MvPolynomial.aeval
      (fun x : Fin 2 ↦ if x ∈ ({0} : Set (Fin 2))ᶜ then MvPolynomial.X (R := F) x else 0)
    have hcomp : (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)).comp
        (MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X]) = ψ.toRingHom :=
      MvPolynomial.ringHom_ext (fun r ↦ by simp [ψ]) (fun j ↦ by fin_cases j <;> simp [ψ])
    have hfz : MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X] f = 0 := hz
    have hker : f ∈ RingHom.ker ψ := RingHom.mem_ker.mpr <| by
      change ψ.toRingHom f = 0; rw [← hcomp, RingHom.comp_apply, hfz, map_zero]
    rw [← MvPolynomial.span_X_image_eq_ker_aeval_ite_mem (R := F) ({0} : Set (Fin 2))] at hker
    have hmap := Ideal.mem_map_of_mem (nonDomainQuotMk F) hker
    rwa [Ideal.map_span, Set.image_singleton, Set.image_singleton, ← nonDomainMinQuotPrime_def]
      at hmap
  · rintro _ rfl; simp [RingHom.mem_ker, nonDomainProjPoly]

/-- The quotient `NonDomainPolyQuot F ⧸ nonDomainMinQuotPrime F` is isomorphic to `F[X]`. -/
noncomputable def nonDomainQuotientMinPrimeEquiv (F : Type*) [CommRing F] :
    (NonDomainPolyQuot F ⧸ nonDomainMinQuotPrime F) ≃+* Polynomial F :=
  (Ideal.quotEquivOfEq (ker_nonDomainProjPoly F).symm).trans
    (RingHom.quotientKerEquivOfSurjective (nonDomainProjPoly_surjective F))
/-- Over any field `F`, `nonDomainMinQuotPrime F` is a prime ideal of `NonDomainPolyQuot F`. -/
instance isPrime_nonDomainMinQuotPrime (F : Type*) [Field F] :
    (nonDomainMinQuotPrime F).IsPrime := ker_nonDomainProjPoly F ▸ RingHom.ker_isPrime _
private lemma disjoint_nonDomainMinQuotPrime (F : Type*) [Field F] :
    Disjoint ((nonDomainMaxIdeal F).primeCompl : Set (NonDomainPolyQuot F))
      (nonDomainMinQuotPrime F) :=
  Set.disjoint_left.mpr fun _ hxmem hxP ↦ hxmem
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Or.inl rfl))) hxP)
/-- The unique minimal prime point `(x) R` in `PrimeSpectrum (NonDomainLocalOneRing F)`. -/
noncomputable def nonDomainMinPrime (F : Type*) [Field F] :
    PrimeSpectrum (NonDomainLocalOneRing F) :=
  ⟨(nonDomainMinQuotPrime F).map (algebraMap (NonDomainPolyQuot F) (NonDomainLocalOneRing F)),
    IsLocalization.isPrime_of_isPrime_disjoint (nonDomainMaxIdeal F).primeCompl _ _
      (isPrime_nonDomainMinQuotPrime F) (disjoint_nonDomainMinQuotPrime F)⟩
/-- Underlying ideal of `nonDomainMinPrime F`. -/
theorem nonDomainMinPrime_asIdeal (F : Type*) [Field F] :
    (nonDomainMinPrime F).asIdeal = (nonDomainMinQuotPrime F).map
      (algebraMap (NonDomainPolyQuot F) (NonDomainLocalOneRing F)) := by rfl
/-- The unique closed point `(x, y) R` in `PrimeSpectrum (NonDomainLocalOneRing F)`. -/
noncomputable def nonDomainClosedPoint (F : Type*) [Field F] :
    PrimeSpectrum (NonDomainLocalOneRing F) := IsLocalRing.closedPoint (NonDomainLocalOneRing F)
/-- Explicit unfolding of `nonDomainClosedPoint`. -/
theorem nonDomainClosedPoint_def (F : Type*) [Field F] :
    nonDomainClosedPoint F = IsLocalRing.closedPoint (NonDomainLocalOneRing F) := by rfl

private lemma coeff_single_zero_one_eq_zero_of_mem_nonDomainIdeal {F : Type*} [CommRing F]
    {p : MvPolynomial (Fin 2) F} (hp : p ∈ nonDomainIdeal F) :
    p.coeff (Finsupp.single 0 1) = 0 := by
  let e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  suffices ∀ q : MvPolynomial (Fin 2) F, (q * p).coeff e₀ = 0 by simpa using this 1
  refine Submodule.span_induction (fun x hx q ↦ ?_) (fun _ ↦ by simp)
    (fun a b _ _ ha hb q ↦ by simp [mul_add, ha q, hb q])
    (fun r a _ ha q ↦ by rw [smul_eq_mul, ← mul_assoc]; exact ha (q * r)) hp
  rcases hx with rfl | rfl
  · rw [sq, ← mul_assoc, MvPolynomial.coeff_mul_X' e₀ 0,
      ite_eq_left_iff.mpr (by simp [e₀]), MvPolynomial.coeff_mul_X']
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [e₀])
  · rw [← mul_assoc, MvPolynomial.coeff_mul_X' e₀ 1]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [e₀])
private lemma algebraMap_mk_X_zero_ne_zero (F : Type*) [Field F] :
    algebraMap (NonDomainPolyQuot F) (NonDomainLocalOneRing F)
      (nonDomainQuotMk F (MvPolynomial.X 0)) ≠ 0 := fun h0 ↦ by
  obtain ⟨⟨s, hs⟩, hmul⟩ := (IsLocalization.map_eq_zero_iff (nonDomainMaxIdeal F).primeCompl
    (NonDomainLocalOneRing F) (nonDomainQuotMk F (MvPolynomial.X 0))).mp h0
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective s
  have hgc : MvPolynomial.constantCoeff g ≠ 0 := fun hc ↦
    hs (ker_nonDomainConstantCoeffQuot F ▸ hc)
  have hcoeff0 := coeff_single_zero_one_eq_zero_of_mem_nonDomainIdeal
    (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul]; exact hmul))
  rw [MvPolynomial.coeff_mul_X' (Finsupp.single 0 1) 0,
    ite_eq_left_iff.mpr (by simp), tsub_self] at hcoeff0
  exact hgc hcoeff0

namespace NonDomainLocalOneRing

/-- `NonDomainLocalOneRing F` is a local commutative ring for every field `F`. -/
theorem isLocalRing (F : Type*) [Field F] : IsLocalRing (NonDomainLocalOneRing F) := inferInstance
/-- `NonDomainLocalOneRing F` has nonzero zero-divisors (`x ≠ 0` while `x * x = 0`). -/
theorem not_noZeroDivisors (F : Type*) [Field F] : ¬ NoZeroDivisors (NonDomainLocalOneRing F) := by
  intro _
  let x := algebraMap (NonDomainPolyQuot F) (NonDomainLocalOneRing F)
    (nonDomainQuotMk F (MvPolynomial.X 0))
  have hxx : x * x = 0 := by dsimp only [x]; rw [← map_mul, ← sq, mk_X_zero_sq, map_zero]
  exact algebraMap_mk_X_zero_ne_zero F (mul_self_eq_zero.mp hxx)
/-- `NonDomainLocalOneRing F` is not an integral domain (`¬ IsDomain`). -/
theorem not_isDomain (F : Type*) [Field F] : ¬ IsDomain (NonDomainLocalOneRing F) :=
  fun _ ↦ not_noZeroDivisors F inferInstance
/-- `NonDomainLocalOneRing F` is not reduced (`¬ IsReduced`). -/
theorem not_isReduced (F : Type*) [Field F] : ¬ IsReduced (NonDomainLocalOneRing F) := by
  intro _
  let x := algebraMap (NonDomainPolyQuot F) (NonDomainLocalOneRing F)
    (nonDomainQuotMk F (MvPolynomial.X 0))
  have hx_nil : IsNilpotent x := ⟨2, by dsimp only [x]; rw [← map_pow, mk_X_zero_sq, map_zero]⟩
  exact algebraMap_mk_X_zero_ne_zero F hx_nil.eq_zero

/-- `nonDomainMinPrime F` is strictly below `nonDomainClosedPoint F`. -/
theorem minPrime_lt_closedPoint (F : Type*) [Field F] :
    nonDomainMinPrime F < nonDomainClosedPoint F := by
  refine lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (nonDomainMinPrime F).isPrime.ne_top)
    fun heq ↦ ?_
  have hy_max : algebraMap (NonDomainPolyQuot F) (NonDomainLocalOneRing F)
      (nonDomainQuotMk F (MvPolynomial.X 1)) ∈ (nonDomainClosedPoint F).asIdeal :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (NonDomainLocalOneRing F)
      (nonDomainMaxIdeal F) _).mpr (Ideal.subset_span (Or.inr rfl))
  rw [← heq] at hy_max
  have hunder := IsLocalization.under_map_of_isPrime_disjoint (nonDomainMaxIdeal F).primeCompl
    (NonDomainLocalOneRing F) (isPrime_nonDomainMinQuotPrime F) (disjoint_nonDomainMinQuotPrime F)
  have hy_min : nonDomainQuotMk F (MvPolynomial.X 1) ∈ nonDomainMinQuotPrime F := hunder ▸ hy_max
  rw [← ker_nonDomainProjPoly F, RingHom.mem_ker] at hy_min; simp [nonDomainProjPoly] at hy_min

/-- Complete prime classification of `NonDomainLocalOneRing F`. -/
theorem primeSpectrum_eq (F : Type*) [Field F] (p : PrimeSpectrum (NonDomainLocalOneRing F)) :
    p = nonDomainMinPrime F ∨ p = nonDomainClosedPoint F := by
  let q : Ideal (NonDomainPolyQuot F) := p.asIdeal.under (NonDomainPolyQuot F)
  have hq : q.IsPrime := Ideal.IsPrime.comap _
  have hq_le : q ≤ nonDomainMaxIdeal F :=
    (IsLocalization.AtPrime.orderIsoOfPrime (NonDomainLocalOneRing F) (nonDomainMaxIdeal F)
      ⟨p.asIdeal, p.isPrime⟩).2.2
  have hmap_under : q.map (algebraMap (NonDomainPolyQuot F) (NonDomainLocalOneRing F)) =
      p.asIdeal := IsLocalization.map_under (nonDomainMaxIdeal F).primeCompl _ p.asIdeal
  have hx0_mem : nonDomainQuotMk F (MvPolynomial.X 0) ∈ q :=
    hq.mem_of_pow_mem 2 (mk_X_zero_sq F ▸ q.zero_mem)
  have hker_le : RingHom.ker (nonDomainProjPoly F) ≤ q :=
    ker_nonDomainProjPoly F ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx0_mem)
  let Qp : Ideal (Polynomial F) := q.map (nonDomainProjPoly F)
  have hQp_prime : Qp.IsPrime :=
    Ideal.map_isPrime_of_surjective (nonDomainProjPoly_surjective F) hker_le
  have hcom : Qp.comap (nonDomainProjPoly F) = q := by
    simpa [← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker_le] using
      Ideal.comap_map_of_surjective (nonDomainProjPoly F) (nonDomainProjPoly_surjective F) q
  rcases (Ideal.isPrime_iff_of_isPrincipalIdealRing_of_noZeroDivisors
      (α := Polynomial F)).mp hQp_prime with hQp_bot | ⟨f, hf_prime, hQp_span⟩
  · have hq_eq : q = nonDomainMinQuotPrime F := by
      rw [← hcom, hQp_bot, ← RingHom.ker_eq_comap_bot, ker_nonDomainProjPoly]
    exact Or.inl (PrimeSpectrum.ext (by rw [← hmap_under, hq_eq]; rfl))
  · have hle_X : Qp ≤ Ideal.span {(Polynomial.X : Polynomial F)} :=
      (Ideal.map_mono hq_le).trans <| by
        rw [nonDomainMaxIdeal_def, Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, (rfl | rfl), rfl⟩ <;> simp [nonDomainProjPoly]
    have hf_max : Qp.IsMaximal :=
      hQp_span ▸ PrincipalIdealRing.isMaximal_of_irreducible hf_prime.irreducible
    have hQp_eq_X := hf_max.eq_of_le (PrincipalIdealRing.isMaximal_of_irreducible
      (Polynomial.irreducible_X (R := F))).ne_top hle_X
    have hx1_mem : nonDomainQuotMk F (MvPolynomial.X 1) ∈ q := by
      rw [← hcom, Ideal.mem_comap, hQp_eq_X]; simp [nonDomainProjPoly]
    have hq_eq : q = nonDomainMaxIdeal F := le_antisymm hq_le <| by
      rw [nonDomainMaxIdeal_def, Ideal.span_le]; rintro _ (rfl | rfl); exacts [hx0_mem, hx1_mem]
    exact Or.inr (PrimeSpectrum.ext
      (by rw [← hmap_under, hq_eq, Localization.AtPrime.map_eq_maximalIdeal]; rfl))

/-- `PrimeSpectrum (NonDomainLocalOneRing F)` has exact cardinality `2`. -/
theorem natCard_primeSpectrum (F : Type*) [Field F] :
    Nat.card (PrimeSpectrum (NonDomainLocalOneRing F)) = 2 := by
  classical
  let eqv : Bool ≃ PrimeSpectrum (NonDomainLocalOneRing F) :=
    { toFun := fun b ↦ if b then nonDomainMinPrime F else nonDomainClosedPoint F
      invFun := fun p ↦ decide (p = nonDomainMinPrime F)
      left_inv := fun b ↦ by cases b <;> simp [(minPrime_lt_closedPoint F).ne']
      right_inv := fun p ↦ by
        rcases primeSpectrum_eq F p with rfl | rfl <;> simp [(minPrime_lt_closedPoint F).ne'] }
  rw [← Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- `NonDomainLocalOneRing F` is a 1-dimensional local non-domain whose prime spectrum forms
$\mathcal{T}_1 = \mathcal{V}_1$ and is $T_{\frac{1}{2}}$ and not $T_{\frac{3}{4}}$. -/
theorem ringKrullDim_eq_one_and_separation (F : Type*) [Field F] :
    IsLocalRing (NonDomainLocalOneRing F) ∧ ¬ IsDomain (NonDomainLocalOneRing F) ∧
      ringKrullDim (NonDomainLocalOneRing F) = 1 ∧
      IsTreePoset 1 (Set.univ : Set (PrimeSpectrum (NonDomainLocalOneRing F))) ∧
      IsDualTreePoset 1 (Set.univ : Set (PrimeSpectrum (NonDomainLocalOneRing F))) ∧
      THalfSpace (PrimeSpectrum (NonDomainLocalOneRing F)) ∧
      ¬ TThreeQuarterSpace (PrimeSpectrum (NonDomainLocalOneRing F)) := by
  obtain ⟨hdim, htree, hdual, hhalf, hnot34⟩ :=
    local_primeSpectrum_of_natCard_eq_two (natCard_primeSpectrum F)
  exact ⟨isLocalRing F, not_isDomain F, hdim, htree, hdual, hhalf, hnot34⟩

end NonDomainLocalOneRing

/-! ### 4. Concrete Witness for `3 ≤ Nat.card`: Node Power Series Quotient `F⟦x, y⟧ / (x y)` -/

private def otherFin2 (i : Fin 2) : Fin 2 := 1 - i
private lemma otherFin2_ne (i : Fin 2) : otherFin2 i ≠ i := by fin_cases i <;> decide
private def unitEmbOther (i : Fin 2) : Unit ↪ Fin 2 := ⟨fun _ ↦ otherFin2 i, fun _ _ _ ↦ rfl⟩
private noncomputable def killCoordHom (F : Type*) [CommRing F] (i : Fin 2) :
    MvPowerSeries (Fin 2) F →+* PowerSeries F :=
  (MvPowerSeries.killCompl (unitEmbOther i)).toRingHom
private lemma killCoordHom_surjective (F : Type*) [CommRing F] (i : Fin 2) :
    Function.Surjective (killCoordHom F i) := fun p ↦
  ⟨MvPowerSeries.rename (unitEmbOther i) p,
    MvPowerSeries.killCompl_rename_app (e := unitEmbOther i) p⟩
private lemma killCoordHom_X_self (F : Type*) [CommRing F] (i : Fin 2) :
    killCoordHom F i (MvPowerSeries.X i) = 0 :=
  MvPowerSeries.killCompl_X_eq_zero (R := F) (e := unitEmbOther i) fun ⟨⟨⟩, h⟩ ↦ otherFin2_ne i h
private lemma killCoordHom_X_other (F : Type*) [CommRing F] (i : Fin 2) :
    killCoordHom F i (MvPowerSeries.X (otherFin2 i)) = PowerSeries.X :=
  MvPowerSeries.killCompl_X (R := F) (e := unitEmbOther i) ()
private lemma ker_killCoordHom (F : Type*) [CommRing F] (i : Fin 2) :
    RingHom.ker (killCoordHom F i) =
      Ideal.span {(MvPowerSeries.X i : MvPowerSeries (Fin 2) F)} := by
  ext φ; rw [RingHom.mem_ker, Ideal.mem_span_singleton, MvPowerSeries.X_dvd_iff]
  refine ⟨fun h0 m hm ↦ ?_, fun hm ↦ PowerSeries.ext fun n ↦ ?_⟩
  · have hsub : m = Finsupp.embDomain (unitEmbOther i) (Finsupp.single () (m (otherFin2 i))) := by
      ext j; fin_cases i <;> fin_cases j <;> simp_all [unitEmbOther, otherFin2]
    rw [hsub, ← MvPowerSeries.coeff_killCompl]
    change MvPowerSeries.coeff _ (killCoordHom F i φ) = 0; rw [h0, map_zero]
  · rw [map_zero, ← PowerSeries.coeff_coeToMvPowerSeries]
    change MvPowerSeries.coeff (Finsupp.single () n)
      (MvPowerSeries.killCompl (unitEmbOther i) φ) = 0
    rw [MvPowerSeries.coeff_killCompl]
    exact hm _ (by fin_cases i <;> simp [unitEmbOther, otherFin2])

/-- Canonical ring isomorphism `(F⟦x, y⟧ ⧸ (x_i)) ≃+* F⟦X⟧` killing coordinate `i : Fin 2`. -/
noncomputable def mvPowerSeriesQuotSpanXEquiv (F : Type*) [CommRing F] (i : Fin 2) :
    (MvPowerSeries (Fin 2) F ⧸
      Ideal.span {(MvPowerSeries.X i : MvPowerSeries (Fin 2) F)}) ≃+* PowerSeries F :=
  (Ideal.quotEquivOfEq (ker_killCoordHom F i).symm).trans
    (RingHom.quotientKerEquivOfSurjective (killCoordHom_surjective F i))
/-- The principal node ideal `(x y)` inside `F⟦x, y⟧` (`MvPowerSeries (Fin 2) F`). -/
noncomputable def nodeIdeal (F : Type*) [CommRing F] : Ideal (MvPowerSeries (Fin 2) F) :=
  Ideal.span {MvPowerSeries.X 0 * MvPowerSeries.X 1}
/-- Explicit unfolding of `nodeIdeal`. -/
theorem nodeIdeal_def (F : Type*) [CommRing F] :
    nodeIdeal F = Ideal.span {MvPowerSeries.X 0 * MvPowerSeries.X 1} := by rfl
/-- The formal node ring `F⟦x, y⟧ / (x y)`. -/
abbrev NodePowerSeriesQuot (F : Type*) [CommRing F] : Type _ :=
  MvPowerSeries (Fin 2) F ⧸ nodeIdeal F
/-- Canonical quotient homomorphism `F⟦x, y⟧ →+* F⟦x, y⟧ / (x y)`. -/
noncomputable abbrev nodeQuotMk (F : Type*) [CommRing F] :
    MvPowerSeries (Fin 2) F →+* NodePowerSeriesQuot F := Ideal.Quotient.mk (nodeIdeal F)

private noncomputable def nodeKillCoordHom (F : Type*) [CommRing F] (i : Fin 2) :
    NodePowerSeriesQuot F →+* PowerSeries F :=
  Ideal.Quotient.lift (nodeIdeal F) (killCoordHom F i) fun _ hφ ↦ RingHom.mem_ker.mp <|
    (show nodeIdeal F ≤ RingHom.ker (killCoordHom F i) by
      rw [ker_killCoordHom, nodeIdeal_def, Ideal.span_le]; rintro _ rfl
      rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      fin_cases i; exacts [dvd_mul_right _ _, dvd_mul_left _ _]) hφ
private lemma nodeKillCoordHom_surjective (F : Type*) [CommRing F] (i : Fin 2) :
    Function.Surjective (nodeKillCoordHom F i) := fun p ↦
  let ⟨φ, hφ⟩ := killCoordHom_surjective F i p; ⟨nodeQuotMk F φ, hφ⟩
private lemma ker_nodeKillCoordHom (F : Type*) [CommRing F] (i : Fin 2) :
    RingHom.ker (nodeKillCoordHom F i) = Ideal.span {nodeQuotMk F (MvPowerSeries.X i)} := by
  refine le_antisymm (fun z hz ↦ ?_) (Ideal.span_le.mpr ?_)
  · obtain ⟨φ, rfl⟩ := Ideal.Quotient.mk_surjective z
    simpa [Ideal.map_span] using Ideal.mem_map_of_mem (nodeQuotMk F)
      (show φ ∈ Ideal.span {MvPowerSeries.X i} by rw [← ker_killCoordHom]; exact hz)
  · rintro _ rfl; simp [RingHom.mem_ker, nodeKillCoordHom, killCoordHom_X_self]

/-- Over any field `F`, `NodePowerSeriesQuot F` is nontrivial. -/
instance instNontrivialNodePowerSeriesQuot (F : Type*) [Field F] :
    Nontrivial (NodePowerSeriesQuot F) := (nodeKillCoordHom F 0).domain_nontrivial
/-- Over any field `F`, `NodePowerSeriesQuot F` is a local commutative ring. -/
instance instIsLocalRingNodePowerSeriesQuot (F : Type*) [Field F] :
    IsLocalRing (NodePowerSeriesQuot F) :=
  IsLocalRing.of_surjective' (nodeQuotMk F) Ideal.Quotient.mk_surjective
/-- First minimal prime ideal `(\overline{x})` of `NodePowerSeriesQuot F`. -/
noncomputable def nodePrimeZero (F : Type*) [CommRing F] : Ideal (NodePowerSeriesQuot F) :=
  Ideal.span {nodeQuotMk F (MvPowerSeries.X 0)}
/-- Explicit unfolding of `nodePrimeZero`. -/
theorem nodePrimeZero_def (F : Type*) [CommRing F] :
    nodePrimeZero F = Ideal.span {nodeQuotMk F (MvPowerSeries.X 0)} := by rfl
/-- Second minimal prime ideal `(\overline{y})` of `NodePowerSeriesQuot F`. -/
noncomputable def nodePrimeOne (F : Type*) [CommRing F] : Ideal (NodePowerSeriesQuot F) :=
  Ideal.span {nodeQuotMk F (MvPowerSeries.X 1)}
/-- Explicit unfolding of `nodePrimeOne`. -/
theorem nodePrimeOne_def (F : Type*) [CommRing F] :
    nodePrimeOne F = Ideal.span {nodeQuotMk F (MvPowerSeries.X 1)} := by rfl
/-- Unique maximal ideal `(\overline{x}, \overline{y})` of `NodePowerSeriesQuot F`. -/
noncomputable def nodeMaxIdeal (F : Type*) [CommRing F] : Ideal (NodePowerSeriesQuot F) :=
  Ideal.span {nodeQuotMk F (MvPowerSeries.X 0), nodeQuotMk F (MvPowerSeries.X 1)}
/-- Explicit unfolding of `nodeMaxIdeal`. -/
theorem nodeMaxIdeal_def (F : Type*) [CommRing F] :
    nodeMaxIdeal F =
      Ideal.span {nodeQuotMk F (MvPowerSeries.X 0), nodeQuotMk F (MvPowerSeries.X 1)} := by rfl

/-- Over any field `F`, `nodePrimeZero F` is a prime ideal of `NodePowerSeriesQuot F`. -/
instance isPrime_nodePrimeZero (F : Type*) [Field F] : (nodePrimeZero F).IsPrime := by
  rw [nodePrimeZero_def, ← ker_nodeKillCoordHom F 0]; exact RingHom.ker_isPrime _
/-- Over any field `F`, `nodePrimeOne F` is a prime ideal of `NodePowerSeriesQuot F`. -/
instance isPrime_nodePrimeOne (F : Type*) [Field F] : (nodePrimeOne F).IsPrime := by
  rw [nodePrimeOne_def, ← ker_nodeKillCoordHom F 1]; exact RingHom.ker_isPrime _
/-- Over any field `F`, `nodeMaxIdeal F` is a maximal ideal of `NodePowerSeriesQuot F`. -/
instance isMaximal_nodeMaxIdeal (F : Type*) [Field F] : (nodeMaxIdeal F).IsMaximal := by
  let aug : NodePowerSeriesQuot F →+* F := PowerSeries.constantCoeff.comp (nodeKillCoordHom F 0)
  have hker : RingHom.ker aug = nodeMaxIdeal F := by
    refine le_antisymm (fun z hz ↦ ?_) (Ideal.span_le.mpr ?_)
    · have hmem : nodeKillCoordHom F 0 z ∈ Ideal.span {PowerSeries.X} := by
        rwa [← PowerSeries.maximalIdeal_eq_span_X, ← PowerSeries.ker_coeff_eq_max_ideal]
      obtain ⟨p, hp⟩ := Ideal.mem_span_singleton'.mp hmem
      obtain ⟨w, rfl⟩ := nodeKillCoordHom_surjective F 0 p
      have hsub : z - w * nodeQuotMk F (MvPowerSeries.X 1) ∈
          RingHom.ker (nodeKillCoordHom F 0) := by
        rw [RingHom.mem_ker, map_sub, map_mul]
        change nodeKillCoordHom F 0 z -
          nodeKillCoordHom F 0 w * killCoordHom F 0 (MvPowerSeries.X (otherFin2 0)) = 0
        rw [killCoordHom_X_other, hp, sub_self]
      rw [ker_nodeKillCoordHom] at hsub
      have hsub' : z - w * nodeQuotMk F (MvPowerSeries.X 1) ∈ nodeMaxIdeal F :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Or.inl rfl))) hsub
      simpa using Ideal.add_mem _ hsub' (Ideal.mul_mem_left _ w (Ideal.subset_span (Or.inr rfl)))
    · rintro _ (rfl | rfl)
      · simp [aug, RingHom.mem_ker, nodeKillCoordHom, killCoordHom_X_self]
      · change PowerSeries.constantCoeff (killCoordHom F 0 (MvPowerSeries.X (otherFin2 0))) = 0
        rw [killCoordHom_X_other, PowerSeries.constantCoeff_X]
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective _ fun r ↦
    let ⟨w, hw⟩ := nodeKillCoordHom_surjective F 0 (PowerSeries.C r)
    ⟨w, by simp [aug, hw]⟩

/-- The unique maximal ideal of `NodePowerSeriesQuot F` is `nodeMaxIdeal F`. -/
theorem maximalIdeal_nodePowerSeriesQuot_eq (F : Type*) [Field F] :
    IsLocalRing.maximalIdeal (NodePowerSeriesQuot F) = nodeMaxIdeal F :=
  (IsLocalRing.eq_maximalIdeal (isMaximal_nodeMaxIdeal F)).symm

private lemma dvr_powerSeries_isPrime_iff (F : Type*) [Field F] (Q : Ideal (PowerSeries F)) :
    Q.IsPrime ↔ Q = ⊥ ∨ Q = Ideal.span {PowerSeries.X} := by
  refine ⟨fun hQ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hbot : Q = ⊥
    · exact Or.inl hbot
    · obtain ⟨_, _, _, huniq⟩ :=
        (IsDiscreteValuationRing.iff_pid_with_one_nonzero_prime (PowerSeries F)).mp inferInstance
      exact Or.inr <| ((huniq Q ⟨hbot, hQ⟩).trans (huniq (IsLocalRing.maximalIdeal (PowerSeries F))
        ⟨IsDiscreteValuationRing.not_a_field (PowerSeries F),
          (IsLocalRing.maximalIdeal.isMaximal _).isPrime⟩).symm).trans
        PowerSeries.maximalIdeal_eq_span_X
  · rcases h with rfl | rfl
    exacts [Ideal.isPrime_bot, by rw [← PowerSeries.maximalIdeal_eq_span_X]; exact
      (IsLocalRing.maximalIdeal.isMaximal (PowerSeries F)).isPrime]
private lemma eq_span_X_or_nodeMaxIdeal_of_mem (F : Type*) [Field F] (i : Fin 2)
    {P : Ideal (NodePowerSeriesQuot F)} (hP : P.IsPrime)
    (hi : nodeQuotMk F (MvPowerSeries.X i) ∈ P) :
    P = Ideal.span {nodeQuotMk F (MvPowerSeries.X i)} ∨ P = nodeMaxIdeal F := by
  have hker_le : RingHom.ker (nodeKillCoordHom F i) ≤ P :=
    ker_nodeKillCoordHom F i ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hi)
  let Q : Ideal (PowerSeries F) := P.map (nodeKillCoordHom F i)
  have hQ_prime : Q.IsPrime :=
    Ideal.map_isPrime_of_surjective (nodeKillCoordHom_surjective F i) hker_le
  have hcom : Q.comap (nodeKillCoordHom F i) = P := by
    simpa [← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker_le] using
      Ideal.comap_map_of_surjective (nodeKillCoordHom F i) (nodeKillCoordHom_surjective F i) P
  rcases (dvr_powerSeries_isPrime_iff F Q).mp hQ_prime with hQ_bot | hQ_X
  · exact Or.inl (by rw [← hcom, hQ_bot, ← RingHom.ker_eq_comap_bot, ker_nodeKillCoordHom])
  · have hother_mem : nodeQuotMk F (MvPowerSeries.X (otherFin2 i)) ∈ P := by
      rw [← hcom, Ideal.mem_comap, hQ_X]
      exact Ideal.subset_span (Set.mem_singleton_iff.mpr (killCoordHom_X_other F i))
    have hmax_le : nodeMaxIdeal F ≤ P := by
      rw [nodeMaxIdeal_def, Ideal.span_le]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> rintro _ (rfl | rfl)
      exacts [hi, hother_mem, hother_mem, hi]
    exact Or.inr ((isMaximal_nodeMaxIdeal F).eq_of_le hP.ne_top hmax_le).symm
private lemma not_span_X_le_other (F : Type*) [Field F] (i : Fin 2) :
    ¬ Ideal.span {nodeQuotMk F (MvPowerSeries.X (otherFin2 i))} ≤
      Ideal.span {nodeQuotMk F (MvPowerSeries.X i)} := fun hle ↦
  PowerSeries.X_ne_zero ((killCoordHom_X_other F i).symm.trans
    (by have h := hle (Ideal.subset_span (Set.mem_singleton _))
        rwa [← ker_nodeKillCoordHom F i, RingHom.mem_ker] at h))

namespace NodePowerSeriesQuot

/-- `nodePrimeZero F` is not contained in `nodePrimeOne F`. -/
theorem not_nodePrimeZero_le_nodePrimeOne (F : Type*) [Field F] :
    ¬ nodePrimeZero F ≤ nodePrimeOne F := not_span_X_le_other F 1
/-- `nodePrimeOne F` is not contained in `nodePrimeZero F`. -/
theorem not_nodePrimeOne_le_nodePrimeZero (F : Type*) [Field F] :
    ¬ nodePrimeOne F ≤ nodePrimeZero F := not_span_X_le_other F 0
/-- `nodePrimeZero F` is strictly contained in `nodeMaxIdeal F`. -/
theorem nodePrimeZero_lt_nodeMaxIdeal (F : Type*) [Field F] :
    nodePrimeZero F < nodeMaxIdeal F :=
  lt_of_le_of_ne
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Or.inl rfl))))
    fun heq ↦ not_nodePrimeOne_le_nodePrimeZero F
      (heq ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Or.inr rfl))))
/-- `nodePrimeOne F` is strictly contained in `nodeMaxIdeal F`. -/
theorem nodePrimeOne_lt_nodeMaxIdeal (F : Type*) [Field F] :
    nodePrimeOne F < nodeMaxIdeal F :=
  lt_of_le_of_ne
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Or.inr rfl))))
    fun heq ↦ not_nodePrimeZero_le_nodePrimeOne F
      (heq ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.subset_span (Or.inl rfl))))

/-- Exact prime-ideal classification of `NodePowerSeriesQuot F`. -/
theorem isPrime_iff (F : Type*) [Field F] (P : Ideal (NodePowerSeriesQuot F)) :
    P.IsPrime ↔ P = nodePrimeZero F ∨ P = nodePrimeOne F ∨ P = nodeMaxIdeal F := by
  refine ⟨fun hP ↦ ?_, ?_⟩
  · have hmul : nodeQuotMk F (MvPowerSeries.X 0) * nodeQuotMk F (MvPowerSeries.X 1) = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Set.mem_singleton _)
    rcases hP.mem_or_mem (hmul ▸ P.zero_mem) with h0 | h1
    · exact (eq_span_X_or_nodeMaxIdeal_of_mem F 0 hP h0).imp
        (·.trans (nodePrimeZero_def F).symm) Or.inr
    · exact Or.inr ((eq_span_X_or_nodeMaxIdeal_of_mem F 1 hP h1).imp_left
        (·.trans (nodePrimeOne_def F).symm))
  · rintro (rfl | rfl | rfl)
    exacts [isPrime_nodePrimeZero F, isPrime_nodePrimeOne F, (isMaximal_nodeMaxIdeal F).isPrime]

/-- `PrimeSpectrum (NodePowerSeriesQuot F)` has exact cardinality `3`. -/
theorem natCard_primeSpectrum (F : Type*) [Field F] :
    Nat.card (PrimeSpectrum (NodePowerSeriesQuot F)) = 3 := by
  let f : Fin 3 → PrimeSpectrum (NodePowerSeriesQuot F) :=
    ![⟨nodePrimeZero F, isPrime_nodePrimeZero F⟩, ⟨nodePrimeOne F, isPrime_nodePrimeOne F⟩,
      ⟨nodeMaxIdeal F, (isMaximal_nodeMaxIdeal F).isPrime⟩]
  have hinj : Function.Injective f := fun i j hij ↦ by
    have h := congrArg PrimeSpectrum.asIdeal hij; fin_cases i <;> fin_cases j
    exacts [rfl, absurd h.le (not_nodePrimeZero_le_nodePrimeOne F),
      absurd h (nodePrimeZero_lt_nodeMaxIdeal F).ne,
      absurd h.le (not_nodePrimeOne_le_nodePrimeZero F), rfl,
      absurd h (nodePrimeOne_lt_nodeMaxIdeal F).ne,
      absurd h.symm (nodePrimeZero_lt_nodeMaxIdeal F).ne,
      absurd h.symm (nodePrimeOne_lt_nodeMaxIdeal F).ne, rfl]
  have hsurj : Function.Surjective f := fun q ↦ by
    rcases (isPrime_iff F q.asIdeal).mp q.isPrime with h | h | h
    exacts [⟨0, PrimeSpectrum.ext h.symm⟩, ⟨1, PrimeSpectrum.ext h.symm⟩,
      ⟨2, PrimeSpectrum.ext h.symm⟩]
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_fin]

/-- `NodePowerSeriesQuot F` has Krull dimension at most `1`. -/
instance krullDimLE_one (F : Type*) [Field F] : Ring.KrullDimLE 1 (NodePowerSeriesQuot F) :=
  Ring.KrullDimLE.mk₁ fun P hP ↦ by
    rcases (isPrime_iff F P).mp hP with rfl | rfl | rfl
    · refine Or.inl ⟨⟨isPrime_nodePrimeZero F, bot_le⟩, fun Q ⟨hQ, _⟩ hQP ↦ ?_⟩
      rcases (isPrime_iff F Q).mp hQ with rfl | rfl | rfl
      exacts [le_rfl, absurd hQP (not_nodePrimeOne_le_nodePrimeZero F),
        absurd hQP (nodePrimeZero_lt_nodeMaxIdeal F).not_ge]
    · refine Or.inl ⟨⟨isPrime_nodePrimeOne F, bot_le⟩, fun Q ⟨hQ, _⟩ hQP ↦ ?_⟩
      rcases (isPrime_iff F Q).mp hQ with rfl | rfl | rfl
      exacts [absurd hQP (not_nodePrimeZero_le_nodePrimeOne F), le_rfl,
        absurd hQP (nodePrimeOne_lt_nodeMaxIdeal F).not_ge]
    · exact Or.inr (isMaximal_nodeMaxIdeal F)

/-- `NodePowerSeriesQuot F = F⟦x, y⟧ / (x y)` is a 1-dimensional local commutative ring whose prime
spectrum has cardinality `3`, forms $\mathcal{T}_2$, and is $T_{\frac{3}{4}}$ and not $T_1$. -/
theorem ringKrullDim_eq_one_and_separation (F : Type*) [Field F] :
    IsLocalRing (NodePowerSeriesQuot F) ∧ Nat.card (PrimeSpectrum (NodePowerSeriesQuot F)) = 3 ∧
      ringKrullDim (NodePowerSeriesQuot F) = 1 ∧
      IsTreePoset 2 (Set.univ : Set (PrimeSpectrum (NodePowerSeriesQuot F))) ∧
      TThreeQuarterSpace (PrimeSpectrum (NodePowerSeriesQuot F)) ∧
      ¬ T1Space (PrimeSpectrum (NodePowerSeriesQuot F)) := by
  have hcard := natCard_primeSpectrum F
  obtain ⟨hdim, htree, ht34, hnot1⟩ :=
    local_primeSpectrum_of_three_le_natCard (R := NodePowerSeriesQuot F) (by omega)
  rw [hcard] at htree; exact ⟨inferInstance, hcard, hdim, htree, ht34, hnot1⟩

end NodePowerSeriesQuot
end Papers.arxiv_2510_22355
