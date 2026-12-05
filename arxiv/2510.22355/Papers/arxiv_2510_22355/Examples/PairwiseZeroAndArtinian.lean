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
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.Noetherian.Defs
public import Papers.arxiv_2510_22355.SemiringSpectra

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Pairwise-Zero Polynomial Quotient, Artinian Product Ring, and $\mathbb{Z}/n\mathbb{Z}$ Spectra

This module formalizes three commutative ring examples from Section 2 of J. Abuhlail and
A. Alfaraj, *"Lower Separation Axioms for X-top Lattices"*, `arXiv:2510.22355v1`, under standard
Lean axioms:

1. **Infinite-variable pairwise-zero polynomial quotient (`PairwiseZeroPolyRing F`)**:
   $R = \mathbb{F}[x_0, x_1, \dots] / (x_i x_j \mid i \neq j)$ over any field $\mathbb{F}$, whose
   minimal prime ideals `pairwiseZeroMinPrime F n` are countably infinite while every minimal prime
   is absolutely minimal (`IsAMinSemiring` and `¬ IsFMinSemiring`).
2. **Artinian semilocal product (`ArtinianProdRing F`)**:
   $R = \mathbb{F}[x]/(x^2) \times \mathbb{F}[y]/(y^3)$, which is Noetherian and Artinian with
   exactly two maximal ideals (`IsFMaxSemiring`, `¬ IsLocalRing`) and Jacobson radical
   $(\bar{x}) \times (\bar{y})$ of exact nilpotency index $3$ (`J(R)^2 ≠ ⊥` and `J(R)^3 = ⊥`).
3. **Prime spectrum and irredundant Jacobson intersection of $\mathbb{Z}/n\mathbb{Z}$**:
   for $n \ge 2$, prime and maximal ideal classification via `n.primeFactors`, explicit
   irredundancy of each maximal ideal `(p)` in the intersection of the remaining maximal ideals
   (`IsBMaxSemiring`), and explicit cofactor basic-open isolation
   `PrimeSpectrum.basicOpen (n / p ^ n.factorization p : ZMod n) = {(p)}`.

## Main declarations

- `Papers.«arxiv-2510.22355».PairwiseZeroIdeal`,
  `Papers.«arxiv-2510.22355».PairwiseZeroPolyRing`,
  `Papers.«arxiv-2510.22355».pairwiseZeroMinPrime`,
  `Papers.«arxiv-2510.22355».minimalPrimes_pairwiseZeroPolyRing`,
  `Papers.«arxiv-2510.22355».infinite_minimalPrimes_pairwiseZeroPolyRing`,
  `Papers.«arxiv-2510.22355».not_sInf_minimalPrimes_sdiff_le_pairwiseZeroMinPrime`,
  `Papers.«arxiv-2510.22355».isAMinSemiring_pairwiseZeroPolyRing`,
  `Papers.«arxiv-2510.22355».not_isFMinSemiring_pairwiseZeroPolyRing`.
- `Papers.«arxiv-2510.22355».ArtinianProdRing`,
  `Papers.«arxiv-2510.22355».isNoetherianRing_artinianProdRing`,
  `Papers.«arxiv-2510.22355».isArtinianRing_artinianProdRing`,
  `Papers.«arxiv-2510.22355».isFMaxSemiring_artinianProdRing`,
  `Papers.«arxiv-2510.22355».artinianProdRing_isMaximal_iff`,
  `Papers.«arxiv-2510.22355».natCard_maximalSpectrum_artinianProdRing`,
  `Papers.«arxiv-2510.22355».jacobson_artinianProdRing_eq`,
  `Papers.«arxiv-2510.22355».jacobson_artinianProdRing_pow_two_ne_bot`,
  `Papers.«arxiv-2510.22355».jacobson_artinianProdRing_pow_three`,
  `Papers.«arxiv-2510.22355».isNilpotent_jacobson_artinianProdRing`.
- `Papers.«arxiv-2510.22355».zmod_isMaximal_span_prime`,
  `Papers.«arxiv-2510.22355».zmod_isPrime_iff_exists_mem_primeFactors`,
  `Papers.«arxiv-2510.22355».zmod_isMaximal_iff_exists_mem_primeFactors`,
  `Papers.«arxiv-2510.22355».zmod_irredundant_maximal_inter`,
  `Papers.«arxiv-2510.22355».zmod_isBMaxSemiring_of_cofactor`,
  `Papers.«arxiv-2510.22355».zmod_basicOpen_prime_cofactor_eq_singleton`.

## Source correspondence

- `AA1Paper25October2025.tex` (`arXiv:2510.22355v1`, Section 2,
  lines 1254--1294, 1540--1561):
  - Example 2.24 (`\label{Zn}`, lines 1254--1262): `zmod_isMaximal_span_prime`,
    `zmod_isPrime_iff_exists_mem_primeFactors`, `zmod_isMaximal_iff_exists_mem_primeFactors`,
    `zmod_irredundant_maximal_inter`, `zmod_isBMaxSemiring_of_cofactor`,
    `zmod_basicOpen_prime_cofactor_eq_singleton`.
  - Example 2.26 (`\label{AMin-Not-FMin}`, lines 1284--1294): `PairwiseZeroIdeal`,
    `PairwiseZeroPolyRing`, `pairwiseZeroMinPrime`, `minimalPrimes_pairwiseZeroPolyRing`,
    `infinite_minimalPrimes_pairwiseZeroPolyRing`,
    `not_sInf_minimalPrimes_sdiff_le_pairwiseZeroMinPrime`, `isAMinSemiring_pairwiseZeroPolyRing`,
    `not_isFMinSemiring_pairwiseZeroPolyRing`.
  - Example 2.34 (`\label{Ex-Art-ring}`, lines 1540--1561): `ArtinianProdRing`,
    `isNoetherianRing_artinianProdRing`, `isArtinianRing_artinianProdRing`,
    `isFMaxSemiring_artinianProdRing`, `artinianProdRing_isMaximal_iff`,
    `natCard_maximalSpectrum_artinianProdRing`, `jacobson_artinianProdRing_eq`,
    `jacobson_artinianProdRing_pow_two_ne_bot`, `jacobson_artinianProdRing_pow_three`,
    `isNilpotent_jacobson_artinianProdRing`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_22355

open Order hiding Ideal

/-! ### 1. Infinite-Variable Quotient with Infinitely Many Absolutely Minimal Primes -/

section PairwiseZero

/-- The ideal of `MvPolynomial ℕ F` generated by all products `X i * X j` for `i ≠ j`. -/
noncomputable def PairwiseZeroIdeal (F : Type*) [Field F] : Ideal (MvPolynomial ℕ F) :=
  Ideal.span {MvPolynomial.X i * MvPolynomial.X j | (i : ℕ) (j : ℕ) (_ : i ≠ j)}

/-- Explicit unfolding of `PairwiseZeroIdeal`. -/
theorem pairwiseZeroIdeal_def (F : Type*) [Field F] :
    PairwiseZeroIdeal F =
      Ideal.span {MvPolynomial.X i * MvPolynomial.X j | (i : ℕ) (j : ℕ) (_ : i ≠ j)} := by rfl

/-- The quotient ring `F[x₀, x₁, ...] / (xᵢ xⱼ | i ≠ j)` over a field `F`. -/
abbrev PairwiseZeroPolyRing (F : Type*) [Field F] : Type _ :=
  MvPolynomial ℕ F ⧸ PairwiseZeroIdeal F

/-- For `n : ℕ`, the prime ideal of `PairwiseZeroPolyRing F` generated by `{mk (X m) | m ≠ n}`. -/
noncomputable def pairwiseZeroMinPrime (F : Type*) [Field F] (n : ℕ) :
    Ideal (PairwiseZeroPolyRing F) :=
  Ideal.span {Ideal.Quotient.mk (PairwiseZeroIdeal F) (MvPolynomial.X m) |
    (m : ℕ) (_ : m ≠ n)}

/-- Explicit unfolding of `pairwiseZeroMinPrime`. -/
theorem pairwiseZeroMinPrime_def (F : Type*) [Field F] (n : ℕ) :
    pairwiseZeroMinPrime F n =
      Ideal.span {Ideal.Quotient.mk (PairwiseZeroIdeal F) (MvPolynomial.X m) |
        (m : ℕ) (_ : m ≠ n)} := by rfl

private noncomputable def evalOneVar (F : Type*) [Field F] (n : ℕ) :
    MvPolynomial ℕ F →+* Polynomial F :=
  MvPolynomial.eval₂Hom Polynomial.C (fun m ↦ if m = n then Polynomial.X else 0)

private lemma pairwiseZeroIdeal_le_ker_evalOneVar (F : Type*) [Field F] (n : ℕ) :
    PairwiseZeroIdeal F ≤ RingHom.ker (evalOneVar F n) := by
  rw [PairwiseZeroIdeal, Ideal.span_le]
  rintro _ ⟨i, j, hij, rfl⟩
  rw [SetLike.mem_coe, RingHom.mem_ker, evalOneVar, map_mul, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_X']
  by_cases hi : i = n
  · have hj : j ≠ n := fun h ↦ hij (hi.trans h.symm)
    simp [hi, hj]
  · simp [hi]

private noncomputable def descEvalOneVar (F : Type*) [Field F] (n : ℕ) :
    PairwiseZeroPolyRing F →+* Polynomial F :=
  Ideal.Quotient.lift (PairwiseZeroIdeal F) (evalOneVar F n)
    fun _ hx ↦ pairwiseZeroIdeal_le_ker_evalOneVar F n hx

private lemma descEvalOneVar_mk (F : Type*) [Field F] (n : ℕ) (p : MvPolynomial ℕ F) :
    descEvalOneVar F n (Ideal.Quotient.mk (PairwiseZeroIdeal F) p) = evalOneVar F n p := by rfl

private lemma evalOneVar_eval₂ (F : Type*) [Field F] (n : ℕ) (q : Polynomial F) :
    evalOneVar F n (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X n) q) = q := by
  induction q using Polynomial.induction_on' with
  | add a b ha hb => simp only [Polynomial.eval₂_add, map_add, ha, hb]
  | monomial k a => simp [evalOneVar, Polynomial.C_mul_X_pow_eq_monomial]

private lemma ker_evalOneVar_eq (F : Type*) [Field F] (n : ℕ) :
    RingHom.ker (evalOneVar F n) =
      Ideal.span (MvPolynomial.X '' {m : ℕ | m ≠ n} : Set (MvPolynomial ℕ F)) := by
  classical
  rw [MvPolynomial.span_X_image_eq_ker_aeval_ite_mem (R := F) {m : ℕ | m ≠ n}]
  ext p
  simp only [RingHom.mem_ker, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
  have hfac :
      MvPolynomial.aeval (fun m ↦ if m = n then MvPolynomial.X (R := F) m else 0) p =
        Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X n) (evalOneVar F n p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [evalOneVar]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p m hp =>
      rw [map_mul, map_mul, MvPolynomial.aeval_X, hp, evalOneVar, MvPolynomial.eval₂Hom_X']
      by_cases hm : m = n <;> simp [hm]
  rw [hfac]
  constructor
  · intro hp; rw [hp, Polynomial.eval₂_zero]
  · intro hp
    have hcomp := evalOneVar_eval₂ F n (evalOneVar F n p)
    rw [hp, map_zero] at hcomp
    exact hcomp.symm

private lemma ker_descEvalOneVar_eq (F : Type*) [Field F] (n : ℕ) :
    RingHom.ker (descEvalOneVar F n) = pairwiseZeroMinPrime F n := by
  apply le_antisymm
  · intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, descEvalOneVar_mk, ← RingHom.mem_ker, ker_evalOneVar_eq] at hx
    have hmap : Ideal.span (MvPolynomial.X '' {m : ℕ | m ≠ n} : Set (MvPolynomial ℕ F)) ≤
        (pairwiseZeroMinPrime F n).comap (Ideal.Quotient.mk (PairwiseZeroIdeal F)) :=
      Ideal.span_le.mpr fun _ ⟨m, hm, hm'⟩ ↦ hm' ▸ Ideal.subset_span ⟨m, hm, rfl⟩
    exact hmap hx
  · rw [pairwiseZeroMinPrime, Ideal.span_le]
    rintro _ ⟨m, hm, rfl⟩
    simp [descEvalOneVar_mk, evalOneVar, hm]

/-- For every `n : ℕ`, `pairwiseZeroMinPrime F n` is a prime ideal of `PairwiseZeroPolyRing F`. -/
instance pairwiseZeroMinPrime_isPrime (F : Type*) [Field F] (n : ℕ) :
    (pairwiseZeroMinPrime F n).IsPrime := by
  rw [← ker_descEvalOneVar_eq F n]
  exact RingHom.ker_isPrime _

/-- For `m ≠ n`, the image of `X m` belongs to `pairwiseZeroMinPrime F n`. -/
theorem mem_pairwiseZeroMinPrime_X_of_ne (F : Type*) [Field F] {m n : ℕ} (hmn : m ≠ n) :
    Ideal.Quotient.mk (PairwiseZeroIdeal F) (MvPolynomial.X m) ∈ pairwiseZeroMinPrime F n :=
  Ideal.subset_span ⟨m, hmn, rfl⟩

/-- The image of `X n` does not belong to `pairwiseZeroMinPrime F n`. -/
theorem notMem_pairwiseZeroMinPrime_X_self (F : Type*) [Field F] (n : ℕ) :
    Ideal.Quotient.mk (PairwiseZeroIdeal F) (MvPolynomial.X n) ∉ pairwiseZeroMinPrime F n := by
  rw [← ker_descEvalOneVar_eq F n, RingHom.mem_ker, descEvalOneVar_mk, evalOneVar,
    MvPolynomial.eval₂Hom_X']
  simp [Polynomial.X_ne_zero]

private lemma pairwiseZeroMinPrime_le_of_isPrime (F : Type*) [Field F]
    {P : Ideal (PairwiseZeroPolyRing F)} (hP : P.IsPrime) :
    ∃ n : ℕ, pairwiseZeroMinPrime F n ≤ P := by
  by_cases hall : ∀ n : ℕ, Ideal.Quotient.mk (PairwiseZeroIdeal F) (MvPolynomial.X n) ∈ P
  · exact ⟨0, Ideal.span_le.mpr fun _ ⟨m, _, hm⟩ ↦ hm ▸ hall m⟩
  · push Not at hall
    obtain ⟨n, hn⟩ := hall
    refine ⟨n, Ideal.span_le.mpr fun _ ⟨m, hmn, hm⟩ ↦ ?_⟩
    have hmul : Ideal.Quotient.mk (PairwiseZeroIdeal F) (MvPolynomial.X n) *
        Ideal.Quotient.mk (PairwiseZeroIdeal F) (MvPolynomial.X m) = 0 := by
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨n, m, hmn.symm, rfl⟩
    exact hm ▸ (hP.mem_or_mem (hmul ▸ P.zero_mem)).resolve_left hn

private lemma eq_of_pairwiseZeroMinPrime_le (F : Type*) [Field F] {m n : ℕ}
    (h : pairwiseZeroMinPrime F m ≤ pairwiseZeroMinPrime F n) : m = n := by
  by_contra hne
  exact notMem_pairwiseZeroMinPrime_X_self F n
    (h (mem_pairwiseZeroMinPrime_X_of_ne F (Ne.symm hne)))

/-- The indexing map `n ↦ pairwiseZeroMinPrime F n` is injective. -/
theorem pairwiseZeroMinPrime_injective (F : Type*) [Field F] :
    Function.Injective (pairwiseZeroMinPrime F) :=
  fun _ _ h ↦ eq_of_pairwiseZeroMinPrime_le F h.le

/-- The minimal prime ideals of `PairwiseZeroPolyRing F` are precisely the ideals
`pairwiseZeroMinPrime F n` for `n : ℕ`. -/
theorem minimalPrimes_pairwiseZeroPolyRing (F : Type*) [Field F] :
    minimalPrimes (PairwiseZeroPolyRing F) = Set.range (pairwiseZeroMinPrime F) := by
  ext P
  constructor
  · intro hP
    obtain ⟨n, hn⟩ := pairwiseZeroMinPrime_le_of_isPrime F hP.isPrime
    exact ⟨n, le_antisymm hn (hP.2 ⟨inferInstance, bot_le⟩ hn)⟩
  · rintro ⟨n, rfl⟩
    refine ⟨⟨inferInstance, bot_le⟩, fun Q ⟨hQ, _⟩ hle ↦ ?_⟩
    obtain ⟨m, hm⟩ := pairwiseZeroMinPrime_le_of_isPrime F hQ
    exact (eq_of_pairwiseZeroMinPrime_le F (hm.trans hle)) ▸ hm

/-- `PairwiseZeroPolyRing F` has infinitely many minimal prime ideals. -/
theorem infinite_minimalPrimes_pairwiseZeroPolyRing (F : Type*) [Field F] :
    (minimalPrimes (PairwiseZeroPolyRing F)).Infinite := by
  rw [minimalPrimes_pairwiseZeroPolyRing]
  exact Set.infinite_range_of_injective (pairwiseZeroMinPrime_injective F)

/-- For every `n : ℕ`, the image of `X n` lies in the intersection of all `pairwiseZeroMinPrime F m`
with `m ≠ n`. -/
theorem X_mem_iInf_pairwiseZeroMinPrime_ne (F : Type*) [Field F] (n : ℕ) :
    Ideal.Quotient.mk (PairwiseZeroIdeal F) (MvPolynomial.X n) ∈
      ⨅ (m : ℕ) (_ : m ≠ n), pairwiseZeroMinPrime F m := by
  simp only [Ideal.mem_iInf]
  exact fun _ hmn ↦ mem_pairwiseZeroMinPrime_X_of_ne F hmn.symm

/-- Every `pairwiseZeroMinPrime F n` is irredundant in the indexed infimum of the remaining minimal
primes. -/
theorem not_iInf_pairwiseZeroMinPrime_le (F : Type*) [Field F] (n : ℕ) :
    ¬ (⨅ (m : ℕ) (_ : m ≠ n), pairwiseZeroMinPrime F m) ≤ pairwiseZeroMinPrime F n :=
  fun hle ↦ notMem_pairwiseZeroMinPrime_X_self F n (hle (X_mem_iInf_pairwiseZeroMinPrime_ne F n))

/-- Every minimal prime `pairwiseZeroMinPrime F n` of `PairwiseZeroPolyRing F` is absolutely
minimal: it does not contain the intersection of all other minimal primes. -/
theorem not_sInf_minimalPrimes_sdiff_le_pairwiseZeroMinPrime (F : Type*) [Field F] (n : ℕ) :
    ¬ sInf (minimalPrimes (PairwiseZeroPolyRing F) \ {pairwiseZeroMinPrime F n}) ≤
      pairwiseZeroMinPrime F n := by
  intro hle
  apply notMem_pairwiseZeroMinPrime_X_self F n
  apply hle
  rw [Ideal.mem_sInf]
  rintro P ⟨hP, hne⟩
  rw [minimalPrimes_pairwiseZeroPolyRing] at hP
  obtain ⟨m, rfl⟩ := hP
  exact mem_pairwiseZeroMinPrime_X_of_ne F fun h ↦ hne (h ▸ rfl)

/-- `PairwiseZeroPolyRing F` is an `AMin`-ring. -/
theorem isAMinSemiring_pairwiseZeroPolyRing (F : Type*) [Field F] :
    IsAMinSemiring (PairwiseZeroPolyRing F) := by
  rw [isAMinSemiring_def, isAMin_iff_isIrredundantInf_minElems,
    isIrredundantInf_iff_forall_not_sInf_sdiff_le, minElems_primeSet,
    minimalPrimes_pairwiseZeroPolyRing]
  rintro P ⟨n, rfl⟩
  rw [← minimalPrimes_pairwiseZeroPolyRing F]
  exact not_sInf_minimalPrimes_sdiff_le_pairwiseZeroMinPrime F n

/-- `PairwiseZeroPolyRing F` is not an `FMin`-ring. -/
theorem not_isFMinSemiring_pairwiseZeroPolyRing (F : Type*) [Field F] :
    ¬ IsFMinSemiring (PairwiseZeroPolyRing F) := by
  rw [isFMinSemiring_iff]
  exact infinite_minimalPrimes_pairwiseZeroPolyRing F

end PairwiseZero

/-! ### 2. The Artinian Semilocal Product `F[x]/(x^2) × F[y]/(y^3)` -/

section ArtinianProd

/-- The Artinian semilocal commutative ring `F[x]/(x^2) × F[y]/(y^3)` over a field `F`. -/
abbrev ArtinianProdRing (F : Type*) [Field F] : Type _ :=
  (Polynomial F ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial F))) ×
    (Polynomial F ⧸ Ideal.span ({Polynomial.X ^ 3} : Set (Polynomial F)))

private lemma truncatedPoly_props (F : Type*) [Field F] (k : ℕ) (hk : 1 ≤ k) :
    IsNoetherianRing (Polynomial F ⧸ Ideal.span ({Polynomial.X ^ k} : Set (Polynomial F))) ∧
      IsArtinianRing (Polynomial F ⧸ Ideal.span ({Polynomial.X ^ k} : Set (Polynomial F))) ∧
      (Ideal.span ({(Ideal.Quotient.mk
        (Ideal.span ({Polynomial.X ^ k} : Set (Polynomial F))) Polynomial.X)} : Set _)).IsMaximal ∧
      ∀ P : Ideal (Polynomial F ⧸ Ideal.span ({Polynomial.X ^ k} : Set (Polynomial F))),
        P.IsPrime → P = Ideal.span ({(Ideal.Quotient.mk
          (Ideal.span ({Polynomial.X ^ k} : Set (Polynomial F))) Polynomial.X)} : Set _) := by
  let I : Ideal (Polynomial F) := Ideal.span ({Polynomial.X ^ k} : Set (Polynomial F))
  let m : Ideal (Polynomial F ⧸ I) := Ideal.span {(Ideal.Quotient.mk I Polynomial.X)}
  have hI_le : I ≤ RingHom.ker (Polynomial.evalRingHom (0 : F)) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
      Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega)]
  let φ : (Polynomial F ⧸ I) →+* F :=
    Ideal.Quotient.lift I (Polynomial.evalRingHom 0) fun _ hx ↦ RingHom.mem_ker.mp (hI_le hx)
  have hφ_mk : ∀ p : Polynomial F, φ (Ideal.Quotient.mk I p) = Polynomial.eval 0 p := fun _ ↦ rfl
  have hφ_surj : Function.Surjective φ :=
    fun c ↦ ⟨Ideal.Quotient.mk I (Polynomial.C c), by rw [hφ_mk, Polynomial.eval_C]⟩
  have hker_eq : RingHom.ker φ = m := by
    apply le_antisymm
    · intro x hx
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [RingHom.mem_ker, hφ_mk] at hx
      change p ∈ RingHom.ker (Polynomial.evalRingHom (0 : F)) at hx
      rw [Polynomial.ker_evalRingHom, Polynomial.C_0, sub_zero, Ideal.mem_span_singleton] at hx
      rcases hx with ⟨q, rfl⟩
      rw [map_mul]
      exact Ideal.mul_mem_right _ m (Ideal.subset_span rfl)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, hφ_mk,
        Polynomial.eval_X]
  have hm_max : m.IsMaximal := hker_eq ▸ RingHom.ker_isMaximal_of_surjective φ hφ_surj
  have huniq_eq : ∀ P : Ideal (Polynomial F ⧸ I), P.IsPrime → P = m := by
    intro P hP
    have hmP : m ≤ P := Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr <|
      hP.mem_of_pow_mem k <| by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)]
        exact P.zero_mem
    exact (hm_max.eq_of_le hP.ne_top hmP).symm
  have huniq : ∃! P : Ideal (Polynomial F ⧸ I), P.IsPrime := ⟨m, hm_max.isPrime, huniq_eq⟩
  have hloc_dim := ((Ring.krullDimLE_zero_and_isLocalRing_tfae (Polynomial F ⧸ I)).out 2 1).mp
    huniq
  have : Ring.KrullDimLE 0 (Polynomial F ⧸ I) := hloc_dim.1
  have hnoeth : IsNoetherianRing (Polynomial F ⧸ I) :=
    isNoetherianRing_of_surjective (Polynomial F) (Polynomial F ⧸ I) (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
  have hart : IsArtinianRing (Polynomial F ⧸ I) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  exact ⟨hnoeth, hart, hm_max, huniq_eq⟩

/-- `ArtinianProdRing F` is a Noetherian ring. -/
theorem isNoetherianRing_artinianProdRing (F : Type*) [Field F] :
    IsNoetherianRing (ArtinianProdRing F) := by
  have := (truncatedPoly_props F 2 (by omega)).1
  have := (truncatedPoly_props F 3 (by omega)).1
  infer_instance

/-- `ArtinianProdRing F` is an Artinian ring. -/
theorem isArtinianRing_artinianProdRing (F : Type*) [Field F] :
    IsArtinianRing (ArtinianProdRing F) := by
  have := (truncatedPoly_props F 2 (by omega)).2.1
  have := (truncatedPoly_props F 3 (by omega)).2.1
  infer_instance

/-- `ArtinianProdRing F` is semilocal (`Finite (MaximalSpectrum (ArtinianProdRing F))`). -/
theorem finite_maximalSpectrum_artinianProdRing (F : Type*) [Field F] :
    Finite (MaximalSpectrum (ArtinianProdRing F)) := by
  have := isArtinianRing_artinianProdRing F
  infer_instance

/-- `ArtinianProdRing F` is an `FMax`-ring. -/
theorem isFMaxSemiring_artinianProdRing (F : Type*) [Field F] :
    IsFMaxSemiring (ArtinianProdRing F) :=
  (isFMaxSemiring_iff (ArtinianProdRing F)).mpr (finite_maximalSpectrum_artinianProdRing F)

/-- Maximal ideals of `ArtinianProdRing F` are precisely `(x̄) × F[y]/(y^3)` and
`F[x]/(x^2) × (ȳ)`. -/
theorem artinianProdRing_isMaximal_iff (F : Type*) [Field F]
    (M : Ideal (ArtinianProdRing F)) :
    M.IsMaximal ↔
      M = Ideal.prod
        (Ideal.span ({(Ideal.Quotient.mk
          (Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial F))) Polynomial.X)} : Set _)) ⊤ ∨
      M = Ideal.prod ⊤
        (Ideal.span ({(Ideal.Quotient.mk
          (Ideal.span ({Polynomial.X ^ 3} : Set (Polynomial F))) Polynomial.X)} : Set _)) := by
  have h2 := truncatedPoly_props F 2 (by omega)
  have h3 := truncatedPoly_props F 3 (by omega)
  have hm2 := h2.2.2.1
  have hm3 := h3.2.2.1
  constructor
  · intro hM
    rcases (Ideal.ideal_prod_prime M).mp hM.isPrime with ⟨p, hp, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Or.inl (by rw [h2.2.2.2 p hp])
    · exact Or.inr (by rw [h3.2.2.2 q hq])
  · rintro (rfl | rfl)
    · have := hm2.isPrime
      refine ⟨⟨(Ideal.isPrime_ideal_prod_top
        (I := Ideal.span ({(Ideal.Quotient.mk
          (Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial F))) Polynomial.X)} : Set _))
        (S := Polynomial F ⧸ Ideal.span ({Polynomial.X ^ 3} : Set (Polynomial F)))).ne_top,
        fun K hK ↦ ?_⟩⟩
      by_contra hKtop
      obtain ⟨N, hNmax, hKN⟩ := Ideal.exists_le_maximal K hKtop
      rcases (Ideal.ideal_prod_prime N).mp hNmax.isPrime with ⟨p, hp', hNeq⟩ | ⟨q, hq', hNeq⟩
      · rw [hNeq, h2.2.2.2 p hp'] at hKN
        exact hK.not_ge hKN
      · have hle := hK.le.trans hKN
        rw [hNeq, h3.2.2.2 q hq'] at hle
        exact hm3.ne_top (top_le_iff.mp fun b _ ↦
          ((Ideal.mem_prod _ _).mp
            (hle ((Ideal.mem_prod _ _ (x := ((0, b) : ArtinianProdRing F))).mpr
              ⟨Ideal.zero_mem _, Submodule.mem_top⟩))).2)
    · have := hm3.isPrime
      refine ⟨⟨(Ideal.isPrime_ideal_prod_top'
        (R := Polynomial F ⧸ Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial F)))
        (I := Ideal.span ({(Ideal.Quotient.mk
          (Ideal.span ({Polynomial.X ^ 3} : Set (Polynomial F))) Polynomial.X)} : Set _))).ne_top,
        fun K hK ↦ ?_⟩⟩
      by_contra hKtop
      obtain ⟨N, hNmax, hKN⟩ := Ideal.exists_le_maximal K hKtop
      rcases (Ideal.ideal_prod_prime N).mp hNmax.isPrime with ⟨p, hp', hNeq⟩ | ⟨q, hq', hNeq⟩
      · have hle := hK.le.trans hKN
        rw [hNeq, h2.2.2.2 p hp'] at hle
        exact hm2.ne_top (top_le_iff.mp fun a _ ↦
          ((Ideal.mem_prod _ _).mp
            (hle ((Ideal.mem_prod _ _ (x := ((a, 0) : ArtinianProdRing F))).mpr
              ⟨Submodule.mem_top, Ideal.zero_mem _⟩))).1)
      · rw [hNeq, h3.2.2.2 q hq'] at hKN
        exact hK.not_ge hKN

/-- `ArtinianProdRing F` has exactly two maximal ideals. -/
theorem natCard_maximalSpectrum_artinianProdRing (F : Type*) [Field F] :
    Nat.card (MaximalSpectrum (ArtinianProdRing F)) = 2 := by
  classical
  let m₁ : Ideal (ArtinianProdRing F) :=
    Ideal.prod (Ideal.span ({(Ideal.Quotient.mk
      (Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial F))) Polynomial.X)} : Set _)) ⊤
  let m₂ : Ideal (ArtinianProdRing F) :=
    Ideal.prod ⊤ (Ideal.span ({(Ideal.Quotient.mk
      (Ideal.span ({Polynomial.X ^ 3} : Set (Polynomial F))) Polynomial.X)} : Set _))
  have hm₁ : m₁.IsMaximal := (artinianProdRing_isMaximal_iff F m₁).mpr (Or.inl rfl)
  have hm₂ : m₂.IsMaximal := (artinianProdRing_isMaximal_iff F m₂).mpr (Or.inr rfl)
  have hne : m₁ ≠ m₂ := fun h ↦
    hm₁.ne_top (Ideal.prod_eq_top_iff.mpr ⟨(Ideal.prod_inj.mp h).1, rfl⟩)
  let p₁ : MaximalSpectrum (ArtinianProdRing F) := ⟨m₁, hm₁⟩
  let p₂ : MaximalSpectrum (ArtinianProdRing F) := ⟨m₂, hm₂⟩
  have hpne : p₁ ≠ p₂ := fun h ↦ hne (congrArg MaximalSpectrum.asIdeal h)
  let e : MaximalSpectrum (ArtinianProdRing F) ≃ Bool :=
    { toFun := fun p ↦ decide (p = p₁)
      invFun := fun b ↦ if b then p₁ else p₂
      left_inv := fun p ↦ by
        rcases (artinianProdRing_isMaximal_iff F p.asIdeal).mp p.isMaximal with h | h
        · have : p = p₁ := MaximalSpectrum.ext h
          simp [this]
        · have : p = p₂ := MaximalSpectrum.ext h
          simp [this, hpne.symm]
      right_inv := fun b ↦ by cases b <;> simp [hpne.symm] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- `ArtinianProdRing F` is not a local ring. -/
theorem not_isLocalRing_artinianProdRing (F : Type*) [Field F] :
    ¬ IsLocalRing (ArtinianProdRing F) := by
  intro hloc
  have : IsLocalRing (ArtinianProdRing F) := hloc
  have hcard : Nat.card (MaximalSpectrum (ArtinianProdRing F)) = 1 := Nat.card_unique
  rw [natCard_maximalSpectrum_artinianProdRing] at hcard
  omega

/-- The Jacobson radical of `ArtinianProdRing F` equals `(x̄) × (ȳ)`. -/
theorem jacobson_artinianProdRing_eq (F : Type*) [Field F] :
    Ring.jacobson (ArtinianProdRing F) =
      Ideal.prod
        (Ideal.span ({(Ideal.Quotient.mk
          (Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial F))) Polynomial.X)} : Set _))
        (Ideal.span ({(Ideal.Quotient.mk
          (Ideal.span ({Polynomial.X ^ 3} : Set (Polynomial F))) Polynomial.X)} : Set _)) := by
  let m₁ : Ideal (ArtinianProdRing F) :=
    Ideal.prod (Ideal.span ({(Ideal.Quotient.mk
      (Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial F))) Polynomial.X)} : Set _)) ⊤
  let m₂ : Ideal (ArtinianProdRing F) :=
    Ideal.prod ⊤ (Ideal.span ({(Ideal.Quotient.mk
      (Ideal.span ({Polynomial.X ^ 3} : Set (Polynomial F))) Polynomial.X)} : Set _))
  have hm₁ : m₁.IsMaximal := (artinianProdRing_isMaximal_iff F m₁).mpr (Or.inl rfl)
  have hm₂ : m₂.IsMaximal := (artinianProdRing_isMaximal_iff F m₂).mpr (Or.inr rfl)
  have hjac : Ring.jacobson (ArtinianProdRing F) = m₁ ⊓ m₂ := by
    rw [Ring.jacobson_eq_sInf_isMaximal]
    refine le_antisymm (le_inf (sInf_le hm₁) (sInf_le hm₂)) (le_sInf fun M hM ↦ ?_)
    rcases (artinianProdRing_isMaximal_iff F M).mp hM with rfl | rfl
    · exact inf_le_left
    · exact inf_le_right
  rw [hjac]; ext ⟨a, b⟩; simp [m₁, m₂, Ideal.mem_prod]

private lemma ideal_prod_pow_le {R S : Type*} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) : ∀ n : ℕ, (Ideal.prod I J) ^ n ≤ Ideal.prod (I ^ n) (J ^ n)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ]
    refine (Ideal.mul_mono_left (ideal_prod_pow_le I J n)).trans (Ideal.mul_le.mpr ?_)
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂
    rw [Ideal.mem_prod] at h₁ h₂ ⊢
    exact ⟨Ideal.mul_mem_mul h₁.1 h₂.1, Ideal.mul_mem_mul h₁.2 h₂.2⟩

/-- The square of the Jacobson radical of `ArtinianProdRing F` is nonzero (`(0, ȳ^2) ≠ 0`). -/
theorem jacobson_artinianProdRing_pow_two_ne_bot (F : Type*) [Field F] :
    (Ring.jacobson (ArtinianProdRing F)) ^ 2 ≠ ⊥ := by
  intro hbot
  let I₃ : Ideal (Polynomial F) := Ideal.span ({Polynomial.X ^ 3} : Set (Polynomial F))
  let y : Polynomial F ⧸ I₃ := Ideal.Quotient.mk I₃ Polynomial.X
  have hy_mem : ((0, y) : ArtinianProdRing F) ∈ Ring.jacobson (ArtinianProdRing F) := by
    rw [jacobson_artinianProdRing_eq, Ideal.mem_prod]
    exact ⟨Ideal.zero_mem _, Ideal.subset_span rfl⟩
  have hy2_mem : ((0, y) : ArtinianProdRing F) * (0, y) ∈
      (Ring.jacobson (ArtinianProdRing F)) ^ 2 := by
    rw [pow_two (Ring.jacobson (ArtinianProdRing F))]
    exact Ideal.mul_mem_mul hy_mem hy_mem
  rw [hbot, Submodule.mem_bot] at hy2_mem
  have hy2_zero : y * y = 0 := congrArg Prod.snd hy2_mem
  have hX2_mem : (Polynomial.X ^ 2 : Polynomial F) ∈ I₃ := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, sq, map_mul]
    exact hy2_zero
  rw [Ideal.mem_span_singleton] at hX2_mem
  rcases hX2_mem with ⟨q, hq⟩
  by_cases hq0 : q = 0
  · rw [hq0, mul_zero] at hq
    exact pow_ne_zero 2 Polynomial.X_ne_zero hq
  · have hdeg := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_X_pow,
      Polynomial.natDegree_mul (pow_ne_zero 3 Polynomial.X_ne_zero) hq0,
      Polynomial.natDegree_X_pow] at hdeg
    omega

/-- The cube of the Jacobson radical of `ArtinianProdRing F` is `⊥`. -/
theorem jacobson_artinianProdRing_pow_three (F : Type*) [Field F] :
    (Ring.jacobson (ArtinianProdRing F)) ^ 3 = ⊥ := by
  rw [jacobson_artinianProdRing_eq]
  refine le_bot_iff.mp ((ideal_prod_pow_le _ _ 3).trans ?_)
  have h2 : (Ideal.span ({(Ideal.Quotient.mk
      (Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial F))) Polynomial.X)} : Set _)) ^ 3 = ⊥ := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨Polynomial.X, by ring⟩
  have h3 : (Ideal.span ({(Ideal.Quotient.mk
      (Ideal.span ({Polynomial.X ^ 3} : Set (Polynomial F))) Polynomial.X)} : Set _)) ^ 3 = ⊥ := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot, ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  rw [h2, h3, Ideal.prod_bot_bot]

/-- The Jacobson radical of `ArtinianProdRing F` is nilpotent. -/
theorem isNilpotent_jacobson_artinianProdRing (F : Type*) [Field F] :
    IsNilpotent (Ring.jacobson (ArtinianProdRing F)) :=
  ⟨3, jacobson_artinianProdRing_pow_three F⟩

end ArtinianProd

/-! ### 3. Prime Spectrum and Cofactor Isolation for $\mathbb{Z}/n\mathbb{Z}$ -/

section ZModCofactor

/-- For `2 ≤ n` and any prime factor `p ∈ n.primeFactors`, `Ideal.span {(p : ZMod n)}` is a
maximal ideal of `ZMod n`. -/
theorem zmod_isMaximal_span_prime {n p : ℕ} (hn : 2 ≤ n) (hp : p ∈ n.primeFactors) :
    (Ideal.span ({(p : ZMod n)} : Set (ZMod n))).IsMaximal := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hp_prime⟩
  have : NeZero n := ⟨by omega⟩
  let φ : ZMod n →+* ZMod p := ZMod.castHom hdvd (ZMod p)
  have hsurj : Function.Surjective φ := fun y ↦ by
    obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective y
    exact ⟨(k : ZMod n), by simp [φ]⟩
  have hker : RingHom.ker φ = Ideal.span ({(p : ZMod n)} : Set (ZMod n)) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective x
      rw [RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff] at hx
      obtain ⟨m, rfl⟩ := hx
      rw [Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker,
        map_natCast, ZMod.natCast_self]
  rw [← hker]
  exact RingHom.ker_isMaximal_of_surjective φ hsurj

/-- For `2 ≤ n`, the prime ideals of `ZMod n` are precisely `Ideal.span {(p : ZMod n)}` for
`p ∈ n.primeFactors`. -/
theorem zmod_isPrime_iff_exists_mem_primeFactors {n : ℕ} (hn : 2 ≤ n) (P : Ideal (ZMod n)) :
    P.IsPrime ↔ ∃ p ∈ n.primeFactors, P = Ideal.span ({(p : ZMod n)} : Set (ZMod n)) := by
  constructor
  · intro hP
    have hn0 : n ≠ 0 := by omega
    have hprod : (∏ p ∈ n.primeFactors, ((p : ZMod n) ^ n.factorization p)) = 0 := by
      simp_rw [← Nat.cast_pow]
      rw [← Nat.cast_prod, ← Nat.support_factorization]
      change ((n.factorization.prod (· ^ ·) : ℕ) : ZMod n) = 0
      rw [Nat.prod_factorization_pow_eq_self hn0]
      have : NeZero n := ⟨hn0⟩
      exact ZMod.natCast_self n
    have hmem : (∏ p ∈ n.primeFactors, ((p : ZMod n) ^ n.factorization p)) ∈ P :=
      hprod ▸ P.zero_mem
    obtain ⟨p, hp, hpow⟩ := hP.prod_mem_iff.mp hmem
    have hle : Ideal.span ({(p : ZMod n)} : Set (ZMod n)) ≤ P :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hP.mem_of_pow_mem _ hpow))
    exact ⟨p, hp, ((zmod_isMaximal_span_prime hn hp).eq_of_le hP.ne_top hle).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact (zmod_isMaximal_span_prime hn hp).isPrime

/-- For `2 ≤ n`, the maximal ideals of `ZMod n` coincide with its prime ideals and are precisely
`Ideal.span {(p : ZMod n)}` for `p ∈ n.primeFactors`. -/
theorem zmod_isMaximal_iff_exists_mem_primeFactors {n : ℕ} (hn : 2 ≤ n) (M : Ideal (ZMod n)) :
    M.IsMaximal ↔ ∃ p ∈ n.primeFactors, M = Ideal.span ({(p : ZMod n)} : Set (ZMod n)) :=
  ⟨fun hM ↦ (zmod_isPrime_iff_exists_mem_primeFactors hn M).mp hM.isPrime,
    fun ⟨_, hp, hEq⟩ ↦ hEq ▸ zmod_isMaximal_span_prime hn hp⟩

private lemma not_dvd_prime_cofactor {n p : ℕ} (hn : 2 ≤ n) (hp : p ∈ n.primeFactors) :
    ¬ p ∣ n / p ^ n.factorization p := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := by omega
  have hpow_dvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  intro hdiv
  have hsucc : p ^ (n.factorization p + 1) ∣ n :=
    calc p ^ (n.factorization p + 1)
        = p ^ n.factorization p * p := pow_succ _ _
      _ ∣ p ^ n.factorization p * (n / p ^ n.factorization p) :=
          Nat.mul_dvd_mul_left _ hdiv
      _ = n := Nat.mul_div_cancel' hpow_dvd
  have hle : n.factorization p + 1 ≤ n.factorization p :=
    (hp_prime.pow_dvd_iff_le_factorization hn0).mp hsucc
  omega

private lemma other_prime_dvd_cofactor {n p q : ℕ} (hp : p ∈ n.primeFactors)
    (hq : q ∈ n.primeFactors) (hqp : q ≠ p) : q ∣ n / p ^ n.factorization p := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hpow_dvd : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
  have hmul : q ∣ (n / p ^ n.factorization p) * p ^ n.factorization p := by
    rw [Nat.div_mul_cancel hpow_dvd]
    exact Nat.dvd_of_mem_primeFactors hq
  rcases hq_prime.dvd_mul.mp hmul with hq_div | hq_pow
  · exact hq_div
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp
      (hq_prime.dvd_of_dvd_pow hq_pow)) hqp

/-- Explicit irredundancy witness for `ZMod n` (`2 ≤ n`): for each `p ∈ n.primeFactors`, the
cofactor `n / p ^ n.factorization p` belongs to every other maximal ideal and lies outside `(p)`. -/
theorem zmod_irredundant_maximal_inter {n p : ℕ} (hn : 2 ≤ n) (hp : p ∈ n.primeFactors) :
    ¬ sInf {M : Ideal (ZMod n) | M.IsMaximal ∧ M ≠ Ideal.span {(p : ZMod n)}} ≤
      Ideal.span ({(p : ZMod n)} : Set (ZMod n)) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd_p : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hp_prime⟩
  have : NeZero n := ⟨by omega⟩
  let a : ℕ := n / p ^ n.factorization p
  intro hle
  have ha_in_other : (a : ZMod n) ∈
      sInf {M : Ideal (ZMod n) | M.IsMaximal ∧ M ≠ Ideal.span {(p : ZMod n)}} := by
    rw [Ideal.mem_sInf]
    rintro M ⟨hM, hMne⟩
    obtain ⟨q, hq, rfl⟩ := (zmod_isPrime_iff_exists_mem_primeFactors hn M).mp hM.isPrime
    have hqp : q ≠ p := fun h ↦ hMne (by subst h; rfl)
    obtain ⟨m, hm⟩ := other_prime_dvd_cofactor hp hq hqp
    dsimp only [a]
    rw [hm, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have ha_in_p : (a : ZMod n) ∈ Ideal.span ({(p : ZMod n)} : Set (ZMod n)) := hle ha_in_other
  have ha_zero : ZMod.castHom hdvd_p (ZMod p) (a : ZMod n) = 0 := by
    rw [Ideal.mem_span_singleton] at ha_in_p
    rcases ha_in_p with ⟨c, hc⟩
    rw [hc, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  rw [map_natCast, ZMod.natCast_eq_zero_iff] at ha_zero
  exact not_dvd_prime_cofactor hn hp ha_zero

/-- Direct cofactor proof that `ZMod n` (`2 ≤ n`) is a `BMax`-ring via irredundancy of its maximal
ideals. -/
theorem zmod_isBMaxSemiring_of_cofactor {n : ℕ} (hn : 2 ≤ n) : IsBMaxSemiring (ZMod n) := by
  refine ((isBMaxSemiring_tfae (ZMod n)).out 2 1 rfl rfl).mp ?_
  rw [isIrredundantInf_iff_forall_not_sInf_sdiff_le]
  intro M hM
  obtain ⟨p, hp, rfl⟩ := (zmod_isMaximal_iff_exists_mem_primeFactors hn M).mp hM
  have hsdiff :
      ({N : Ideal (ZMod n) | N.IsMaximal} \ {Ideal.span {(p : ZMod n)}}) =
        {N : Ideal (ZMod n) | N.IsMaximal ∧ N ≠ Ideal.span {(p : ZMod n)}} := by
    ext N; simp
  rw [hsdiff]
  exact zmod_irredundant_maximal_inter hn hp

/-- Explicit basic-open isolation in `PrimeSpectrum (ZMod n)`: for `2 ≤ n` and
`p ∈ n.primeFactors`, `PrimeSpectrum.basicOpen (n / p ^ n.factorization p : ZMod n)` equals
`{(p)}`. -/
theorem zmod_basicOpen_prime_cofactor_eq_singleton {n p : ℕ} (hn : 2 ≤ n)
    (hp : p ∈ n.primeFactors) :
    (PrimeSpectrum.basicOpen (((n / p ^ n.factorization p : ℕ) : ZMod n)) :
        Set (PrimeSpectrum (ZMod n))) =
      {⟨Ideal.span {(p : ZMod n)}, (zmod_isMaximal_span_prime hn hp).isPrime⟩} := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd_p : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨hp_prime⟩
  have : NeZero n := ⟨by omega⟩
  let a : ℕ := n / p ^ n.factorization p
  ext Q
  simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, Set.mem_singleton_iff]
  constructor
  · intro haQ
    obtain ⟨q, hq, hQeq⟩ := (zmod_isPrime_iff_exists_mem_primeFactors hn Q.asIdeal).mp Q.isPrime
    by_cases hqp : q = p
    · subst hqp; exact PrimeSpectrum.ext hQeq
    · exfalso
      obtain ⟨m, hm⟩ := other_prime_dvd_cofactor hp hq hqp
      apply haQ
      rw [hQeq, hm, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · rintro rfl ha_in
    have ha_zero : ZMod.castHom hdvd_p (ZMod p) (a : ZMod n) = 0 := by
      rw [Ideal.mem_span_singleton] at ha_in
      rcases ha_in with ⟨c, hc⟩
      rw [hc, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at ha_zero
    exact not_dvd_prime_cofactor hn hp ha_zero

end ZModCofactor

end Papers.arxiv_2510_22355
