module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vidya Sagar, Shikha Patel, and Shayan Srinivasa
Garani, "Decoding Algorithms for Two-dimensional Constacyclic Codes over $\mathbb{F}_q$",
arXiv:2505.06201 (v1), https://arxiv.org/abs/2505.06201. Original paper copyright (c) 2025 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2505_06201/README.md.
-/

public import Papers.arxiv_2505_06201.SpectralNulls
public import Papers.arxiv_2505_06201.ErrorLocation
public import Papers.arxiv_2505_06201.LinearSystemRank

import PaperLib.InformationTheory.Coding.SpherePacking

/-!
# Sections 5.2–5.4: Exhaustive-Search, Time-Domain, and Frequency-Domain Decoding

This module formalizes Sections 5.2–5.4 of `arXiv:2505.06201v1`, including:

1. Method I / Algorithm 2: exhaustive search over `E` using Euclidean-dual
   parity checks, search-space cardinality `Fintype.card (E → F) = Fintype.card F ^ E.card`,
   equivalence with `r - eNew ∈ C`, and unique decoding for `E.card < minDist2D C` and 2-D MDS
   codes (`IsMDS2D`).
2. Method II / Theorem 15: time-domain non-homogeneous linear system
   $A X = B$, rank equality, unique recovery of `e`, and 2-D MDS specialization.
3. Method III / Theorem 16: frequency-domain non-homogeneous linear system
   over the spectral-null complement, unknown count comparison $s' \le t'$, rank equality, unique
   recovery of `c` via `iffft2D`, and 2-D MDS specialization.

## Main declarations

* `Papers.arxiv_2505_06201.card_exhaustiveSearchSpace`,
  `Papers.arxiv_2505_06201.IsExhaustiveSearchCandidate`,
  `Papers.arxiv_2505_06201.isExhaustiveSearchCandidate_iff_sub_mem`,
  `Papers.arxiv_2505_06201.methodI_existsUnique_of_card_lt_minDist`,
  `Papers.arxiv_2505_06201.methodI_existsUnique_of_isMDS2D`.
* `Papers.arxiv_2505_06201.timeDomainSyndromeMatrix`,
  `Papers.arxiv_2505_06201.timeDomainSyndromeVec`,
  `Papers.arxiv_2505_06201.timeDomainSyndromeVec_ne_zero`,
  `Papers.arxiv_2505_06201.methodII_mulVec_error_eq`,
  `Papers.arxiv_2505_06201.methodII_rank_eq_and_existsUnique_of_card_lt_minDist`,
  `Papers.arxiv_2505_06201.methodII_rank_eq_and_existsUnique_of_isMDS2D`.
* `Papers.arxiv_2505_06201.specCompl`, `Papers.arxiv_2505_06201.timeCompl`,
  `Papers.arxiv_2505_06201.freqDomainSyndromeMatrix`,
  `Papers.arxiv_2505_06201.freqDomainSyndromeVec`,
  `Papers.arxiv_2505_06201.card_specCompl_le_card_timeCompl`,
  `Papers.arxiv_2505_06201.methodIII_mulVec_spectrum_eq`,
  `Papers.arxiv_2505_06201.methodIII_rank_eq_and_existsUnique_of_card_lt_minDist`,
  `Papers.arxiv_2505_06201.methodIII_rank_eq_and_existsUnique_of_isMDS2D`.
-/

public section

namespace Papers.arxiv_2505_06201

open Matrix

section PrivateHelpers

private lemma ne_zero_cast_E {F E : Type*} [Field F] [Field E] [Algebra F E] {L : ℕ}
    (hL : (L : F) ≠ 0) : (L : E) ≠ 0 := by
  intro h
  apply hL
  apply (algebraMap F E).injective
  simpa using h

private lemma ne_zero_of_pow_eq_unit_E {F E : Type*} [Field F] [Field E] [Algebra F E]
    {L : ℕ} [NeZero L] {μ : Fˣ} {γ : E} (hγ : γ ^ L = algebraMap F E (μ : F)) :
    γ ≠ 0 := by
  intro h
  have h0 : algebraMap F E (μ : F) = 0 := by rw [← hγ, h, zero_pow (NeZero.ne L)]
  exact μ.ne_zero ((algebraMap F E).injective (h0.trans (map_zero _).symm))

private lemma arrayHammingWeight_le_card_of_supp {F : Type*} [Semiring F] [DecidableEq F]
    {M N : ℕ} {e : Matrix (Fin M) (Fin N) F} {E : Finset (Fin M × Fin N)}
    (he : ∀ p : Fin M × Fin N, p ∉ E → e p.1 p.2 = 0) :
    arrayHammingWeight e ≤ E.card := by
  rw [arrayHammingWeight_eq_hammingNorm_flatten, hammingNorm]
  refine Finset.card_le_card fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  by_contra hpE
  exact hp.2 (by simpa [matrixFlattenLinearEquiv_apply] using he p hpE)

end PrivateHelpers

/-! ### 4. Method I / Algorithm 2: Exhaustive Search over Error Locations -/

section MethodI

/-- Cardinality of the Method I exhaustive-search space: for an
error-location set `E` of size `t = E.card` over a finite field `F` of size `q = Fintype.card F`,
there are `q ^ t` error-value assignments `E → F`. -/
theorem card_exhaustiveSearchSpace {F : Type*} [Fintype F] {M N : ℕ}
    (E : Finset (Fin M × Fin N)) :
    Fintype.card (E → F) = Fintype.card F ^ E.card := by
  rw [Fintype.card_fun, Fintype.card_coe]

/-- Exhaustive-search candidate predicate of Algorithm 2: `eNew` vanishes
outside `E` and matches the Euclidean-dual syndrome `H ⊙ eNew = H ⊙ r` for every dual array `h`.
-/
def IsExhaustiveSearchCandidate {F : Type*} [CommRing F] {M N : ℕ}
    (C : TwoDimLinearCode F M N) (E : Finset (Fin M × Fin N))
    (r eNew : Matrix (Fin M) (Fin N) F) : Prop :=
  (∀ p : Fin M × Fin N, p ∉ E → eNew p.1 p.2 = 0) ∧
    ∀ h : Matrix (Fin M) (Fin N) F,
      matrixFlattenLinearEquiv F M N h ∈ (twoDimCodeToLinearCode F M N C).euclideanDual →
        arrayInnerProd h eNew = arrayInnerProd h r

theorem isExhaustiveSearchCandidate_def {F : Type*} [CommRing F] {M N : ℕ}
    (C : TwoDimLinearCode F M N) (E : Finset (Fin M × Fin N))
    (r eNew : Matrix (Fin M) (Fin N) F) :
    IsExhaustiveSearchCandidate C E r eNew =
      ((∀ p : Fin M × Fin N, p ∉ E → eNew p.1 p.2 = 0) ∧
        ∀ h : Matrix (Fin M) (Fin N) F,
          matrixFlattenLinearEquiv F M N h ∈ (twoDimCodeToLinearCode F M N C).euclideanDual →
            arrayInnerProd h eNew = arrayInnerProd h r) := by
  rfl

@[simp, grind =]
theorem isExhaustiveSearchCandidate_iff {F : Type*} [CommRing F] {M N : ℕ}
    {C : TwoDimLinearCode F M N} {E : Finset (Fin M × Fin N)}
    {r eNew : Matrix (Fin M) (Fin N) F} :
    IsExhaustiveSearchCandidate C E r eNew ↔
      (∀ p : Fin M × Fin N, p ∉ E → eNew p.1 p.2 = 0) ∧
        ∀ h : Matrix (Fin M) (Fin N) F,
          matrixFlattenLinearEquiv F M N h ∈ (twoDimCodeToLinearCode F M N C).euclideanDual →
            arrayInnerProd h eNew = arrayInnerProd h r := by
  rfl

/-- Characterization of Method I candidates over a field: `IsExhaustiveSearchCandidate C E r eNew`
holds if and only if `eNew` is supported in `E` and `r - eNew ∈ C`. -/
theorem isExhaustiveSearchCandidate_iff_sub_mem {F : Type*} [Field F] {M N : ℕ}
    (C : TwoDimLinearCode F M N) (E : Finset (Fin M × Fin N))
    (r eNew : Matrix (Fin M) (Fin N) F) :
    IsExhaustiveSearchCandidate C E r eNew ↔
      (∀ p : Fin M × Fin N, p ∉ E → eNew p.1 p.2 = 0) ∧ r - eNew ∈ C := by
  rw [isExhaustiveSearchCandidate_iff]
  refine and_congr_right fun _ ↦ ?_
  let D := twoDimCodeToLinearCode F M N C
  have hmem : r - eNew ∈ C ↔
      matrixFlattenLinearEquiv F M N (r - eNew) ∈ D.euclideanDual.euclideanDual := by
    rw [Submodule.euclideanDual_euclideanDual, mem_twoDimCodeToLinearCode_iff]
  rw [hmem, Submodule.mem_euclideanDual']
  constructor
  · intro h y hy
    let hmat : Matrix (Fin M) (Fin N) F := (matrixFlattenLinearEquiv F M N).symm y
    have hy' : matrixFlattenLinearEquiv F M N hmat ∈ D.euclideanDual := by
      simpa [hmat] using hy
    have hdot : matrixFlattenLinearEquiv F M N (r - eNew) ⬝ᵥ y =
        arrayInnerProd hmat r - arrayInnerProd hmat eNew := by
      have hmap : matrixFlattenLinearEquiv F M N hmat = y := by
        simp [hmat]
      rw [dotProduct_comm, arrayInnerProd_eq_dotProduct_flatten,
        arrayInnerProd_eq_dotProduct_flatten, hmap, map_sub, dotProduct_sub]
    rw [hdot, h hmat hy', sub_self]
  · intro h hmat hhmat
    have hzero := h (matrixFlattenLinearEquiv F M N hmat) hhmat
    rw [dotProduct_comm, map_sub, dotProduct_sub, ← arrayInnerProd_eq_dotProduct_flatten,
      ← arrayInnerProd_eq_dotProduct_flatten, sub_eq_zero] at hzero
    exact hzero.symm

/-- Method I / Algorithm 2 uniqueness (`E.card < minDist2D C`): when `r = c + e` with `c ∈ C` and
`e` is supported inside `E`, `e` is the unique exhaustive-search candidate in `E`. -/
theorem methodI_existsUnique_of_card_lt_minDist {F : Type*} [Field F] [DecidableEq F] {M N : ℕ}
    {C : TwoDimLinearCode F M N} {E : Finset (Fin M × Fin N)}
    {r c e : Matrix (Fin M) (Fin N) F} (hr : r = c + e) (hc : c ∈ C)
    (he_supp : ∀ p : Fin M × Fin N, p ∉ E → e p.1 p.2 = 0)
    (hE : E.card < minDist2D C) :
    (∃! eNew : Matrix (Fin M) (Fin N) F, IsExhaustiveSearchCandidate C E r eNew) ∧
      IsExhaustiveSearchCandidate C E r e := by
  have he_cand : IsExhaustiveSearchCandidate C E r e := by
    rw [isExhaustiveSearchCandidate_iff_sub_mem]
    refine ⟨he_supp, ?_⟩
    simpa [hr] using hc
  refine ⟨⟨e, he_cand, fun eNew heNew ↦ ?_⟩, he_cand⟩
  dsimp only at heNew
  rw [isExhaustiveSearchCandidate_iff_sub_mem] at heNew
  have hdiff_mem : eNew - e ∈ C := by
    have hsub := C.sub_mem (by simpa [hr] using hc : r - e ∈ C) heNew.2
    have heq : (r - e) - (r - eNew) = eNew - e := by abel
    rwa [heq] at hsub
  have hdiff_supp : ∀ p : Fin M × Fin N, p ∉ E → (eNew - e) p.1 p.2 = 0 := by
    intro p hp
    rw [Matrix.sub_apply, heNew.1 p hp, he_supp p hp, sub_zero]
  have hw_le : arrayHammingWeight (eNew - e) ≤ E.card :=
    arrayHammingWeight_le_card_of_supp hdiff_supp
  by_contra hne
  have hdiff_ne : eNew - e ≠ 0 := sub_ne_zero.mpr hne
  have hflat_ne : matrixFlattenLinearEquiv F M N (eNew - e) ≠ 0 := by
    intro h0
    apply hdiff_ne
    exact (matrixFlattenLinearEquiv F M N).injective (h0.trans (map_zero _).symm)
  have hmin : minDist2D C ≤ arrayHammingWeight (eNew - e) := by
    rw [minDist2D_def, arrayHammingWeight_eq_hammingNorm_flatten]
    exact Set.hammingMinDist_le_hammingNorm (twoDimCodeToLinearCode F M N C).zero_mem
      ((mem_twoDimCodeToLinearCode_iff C (eNew - e)).mpr hdiff_mem) hflat_ne
  omega

/-- Method I / Algorithm 2 for 2-D MDS codes (`IsMDS2D E₀ μ₁ μ₂ C`): since `s / 2 < s + 1`,
exhaustive search uniquely recovers `e` whenever `E.card ≤ Nat.card (commonZeroSet E₀ μ₁ μ₂ C) / 2`.
-/
theorem methodI_existsUnique_of_isMDS2D {F E₀ : Type*} [Field F] [DecidableEq F]
    [CommSemiring E₀] [Algebra F E₀] {M N : ℕ} {μ₁ μ₂ : F}
    {C : TwoDimLinearCode F M N} (hMDS : IsMDS2D E₀ μ₁ μ₂ C)
    {E : Finset (Fin M × Fin N)} {r c e : Matrix (Fin M) (Fin N) F}
    (hr : r = c + e) (hc : c ∈ C)
    (he_supp : ∀ p : Fin M × Fin N, p ∉ E → e p.1 p.2 = 0)
    (hE : E.card ≤ Nat.card (commonZeroSet E₀ μ₁ μ₂ C) / 2) :
    (∃! eNew : Matrix (Fin M) (Fin N) F, IsExhaustiveSearchCandidate C E r eNew) ∧
      IsExhaustiveSearchCandidate C E r e := by
  have hcard : E.card < minDist2D C := by
    rw [(isMDS2D_iff.mp hMDS).2]
    omega
  exact methodI_existsUnique_of_card_lt_minDist hr hc he_supp hcard

end MethodI

/-! ### 5. Method II / Theorem 15: Time-Domain Non-Homogeneous Linear System -/

section MethodII

/-- Time-domain syndrome matrix $A \in E^{V \times E_{\mathrm{set}}}$ of Eq. `\eqref{systm}` with
entries $A_{(a,b),(i,j)} = a^i b^j$. -/
def timeDomainSyndromeMatrix {E : Type*} [CommSemiring E] {M N : ℕ}
    (V : Finset (E × E)) (Eset : Finset (Fin M × Fin N)) : Matrix V Eset E :=
  Matrix.of fun p q ↦ p.1.1 ^ (q.1.1 : ℕ) * p.1.2 ^ (q.1.2 : ℕ)

theorem timeDomainSyndromeMatrix_def {E : Type*} [CommSemiring E] {M N : ℕ}
    (V : Finset (E × E)) (Eset : Finset (Fin M × Fin N)) :
    timeDomainSyndromeMatrix V Eset =
      Matrix.of fun (p : V) (q : Eset) ↦ p.1.1 ^ (q.1.1 : ℕ) * p.1.2 ^ (q.1.2 : ℕ) := by
  rfl

@[simp, grind =]
theorem timeDomainSyndromeMatrix_apply {E : Type*} [CommSemiring E] {M N : ℕ}
    (V : Finset (E × E)) (Eset : Finset (Fin M × Fin N)) (p : V) (q : Eset) :
    timeDomainSyndromeMatrix V Eset p q = p.1.1 ^ (q.1.1 : ℕ) * p.1.2 ^ (q.1.2 : ℕ) := by
  rfl

/-- Time-domain syndrome right-hand side $B \in E^V$ of Eq. `\eqref{systm}` with entries
$B_{(a,b)} = r(a, b)$. -/
def timeDomainSyndromeVec {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} (V : Finset (E × E)) (r : Matrix (Fin M) (Fin N) F) : V → E :=
  fun p ↦ evalArray r p.1.1 p.1.2

theorem timeDomainSyndromeVec_def {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} (V : Finset (E × E)) (r : Matrix (Fin M) (Fin N) F) :
    timeDomainSyndromeVec V r = fun p : V ↦ evalArray r p.1.1 p.1.2 := by
  rfl

@[simp, grind =]
theorem timeDomainSyndromeVec_apply {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} (V : Finset (E × E)) (r : Matrix (Fin M) (Fin N) F) (p : V) :
    timeDomainSyndromeVec V r p = evalArray r p.1.1 p.1.2 := by
  rfl

/-- Non-homogeneity of the Method II linear system: when `V` enumerates `commonZeroSet` and `r ∉ C`,
the syndrome vector `timeDomainSyndromeVec V r` is nonzero (`B ≠ 0`). -/
theorem timeDomainSyndromeVec_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    {M N : ℕ} [NeZero M] [NeZero N] {μ₁ μ₂ : Fˣ} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ^ M = algebraMap F E (μ₁ : F)) (hβ : β ^ N = algebraMap F E (μ₂ : F))
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : F) ≠ 0) (hN : (N : F) ≠ 0)
    {C : TwoDimLinearCode F M N} (hC : IsConstacyclicCode2D μ₁ μ₂ C)
    {V : Finset (E × E)} (hV : (V : Set (E × E)) = commonZeroSet E (μ₁ : F) (μ₂ : F) C)
    {r : Matrix (Fin M) (Fin N) F} (hr : r ∉ C) :
    timeDomainSyndromeVec V r ≠ 0 := by
  intro hzero
  apply hr
  rw [mem_constacyclicCode2D_iff_forall_commonZeroSet hγ hβ hζ₁ hζ₂ hM hN hC]
  intro p hp
  have hpV : p ∈ V := by simpa [← hV] using hp
  simpa [timeDomainSyndromeVec_apply] using congrFun hzero ⟨p, hpV⟩

/-- Method II equation: when `r = c + e` with `c ∈ C`, `(V : Set (E × E)) ⊆ commonZeroSet`, and
`e` is supported inside `Eset`, the true error vector satisfies
`timeDomainSyndromeMatrix V Eset *ᵥ X_e = timeDomainSyndromeVec V r`. -/
theorem methodII_mulVec_error_eq {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} {μ₁ μ₂ : F} {C : TwoDimLinearCode F M N}
    {V : Finset (E × E)} (hV : (V : Set (E × E)) ⊆ commonZeroSet E μ₁ μ₂ C)
    {Eset : Finset (Fin M × Fin N)} {r c e : Matrix (Fin M) (Fin N) F}
    (hr : r = c + e) (hc : c ∈ C)
    (he_supp : ∀ q : Fin M × Fin N, q ∉ Eset → e q.1 q.2 = 0) :
    timeDomainSyndromeMatrix V Eset *ᵥ (fun q : Eset ↦ algebraMap F E (e q.1.1 q.1.2)) =
      timeDomainSyndromeVec V r := by
  classical
  ext p
  rw [Matrix.mulVec, dotProduct, timeDomainSyndromeVec_apply,
    evalArray_received_eq_evalArray_error_on_commonZeroSet hr hc (hV p.2),
    evalArray_def]
  have hsum :
      (∑ q : Eset, timeDomainSyndromeMatrix V Eset p q * algebraMap F E (e q.1.1 q.1.2)) =
      ∑ q ∈ Eset, algebraMap F E (e q.1 q.2) * p.1.1 ^ (q.1 : ℕ) * p.1.2 ^ (q.2 : ℕ) := by
    rw [← Finset.sum_coe_sort Eset (fun q ↦
      algebraMap F E (e q.1 q.2) * p.1.1 ^ (q.1 : ℕ) * p.1.2 ^ (q.2 : ℕ))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [timeDomainSyndromeMatrix_apply]
    ring
  rw [hsum, ← Fintype.sum_prod_type (f := fun q : Fin M × Fin N ↦
    algebraMap F E (e q.1 q.2) * p.1.1 ^ (q.1 : ℕ) * p.1.2 ^ (q.2 : ℕ))]
  refine Finset.sum_subset (Finset.subset_univ Eset) fun q _ hqE ↦ ?_
  rw [he_supp q hqE, map_zero, zero_mul, zero_mul]

/-- Theorem 15 (`\label{NonHomoTD}`, sharp hypothesis `Eset.card < minDist2D C`): when `V` equals
`commonZeroSet`, `r = c + e` with `c ∈ C` and `e` supported in `Eset`, and
`Eset.card < minDist2D C`, `A.rank = (augmentedMatrix A B).rank = Eset.card` and `A *ᵥ X = B` has
a unique solution recovering `e`. -/
theorem methodII_rank_eq_and_existsUnique_of_card_lt_minDist {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {M N : ℕ} [NeZero M] [NeZero N] {μ₁ μ₂ : Fˣ} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ^ M = algebraMap F E (μ₁ : F)) (hβ : β ^ N = algebraMap F E (μ₂ : F))
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : F) ≠ 0) (hN : (N : F) ≠ 0)
    {C : TwoDimLinearCode F M N} (hC : IsConstacyclicCode2D μ₁ μ₂ C)
    {V : Finset (E × E)} (hV : (V : Set (E × E)) = commonZeroSet E (μ₁ : F) (μ₂ : F) C)
    {Eset : Finset (Fin M × Fin N)} {r c e : Matrix (Fin M) (Fin N) F}
    (hr : r = c + e) (hc : c ∈ C)
    (he_supp : ∀ q : Fin M × Fin N, q ∉ Eset → e q.1 q.2 = 0)
    (hE : Eset.card < minDist2D C) :
    (timeDomainSyndromeMatrix V Eset).rank =
        (augmentedMatrix (timeDomainSyndromeMatrix V Eset) (timeDomainSyndromeVec V r)).rank ∧
      (timeDomainSyndromeMatrix V Eset).rank = Eset.card ∧
      (∃! X : Eset → E, timeDomainSyndromeMatrix V Eset *ᵥ X = timeDomainSyndromeVec V r) ∧
      (∀ X : Eset → E, timeDomainSyndromeMatrix V Eset *ᵥ X = timeDomainSyndromeVec V r →
        (Matrix.of fun i j ↦
          if h : (i, j) ∈ Eset then X ⟨(i, j), h⟩ else 0) = e.map (algebraMap F E)) := by
  classical
  let A := timeDomainSyndromeMatrix V Eset
  let B := timeDomainSyndromeVec V r
  let X₀ : Eset → E := fun q ↦ algebraMap F E (e q.1.1 q.1.2)
  have hX₀ : A *ᵥ X₀ = B := methodII_mulVec_error_eq (le_of_eq hV) hr hc he_supp
  have hinj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro K hK
    rw [Matrix.mulVecLin_apply] at hK
    let w : Matrix (Fin M) (Fin N) E :=
      Matrix.of fun i j ↦ if h : (i, j) ∈ Eset then K ⟨(i, j), h⟩ else 0
    have hw_zero : ∀ p ∈ commonZeroSet E (μ₁ : F) (μ₂ : F) C, evalArray w p.1 p.2 = 0 := by
      intro p hp
      have hpV : p ∈ V := by simpa [← hV] using hp
      have hAK : (A *ᵥ K) ⟨p, hpV⟩ = 0 := congrFun hK ⟨p, hpV⟩
      rw [evalArray_def]
      have hsum : (∑ i : Fin M, ∑ j : Fin N,
          algebraMap E E (w i j) * p.1 ^ (i : ℕ) * p.2 ^ (j : ℕ)) =
          ∑ q : Eset, A ⟨p, hpV⟩ q * K q := by
        rw [← Fintype.sum_prod_type (f := fun q : Fin M × Fin N ↦
          algebraMap E E (w q.1 q.2) * p.1 ^ (q.1 : ℕ) * p.2 ^ (q.2 : ℕ))]
        have hrestrict : (∑ q : Fin M × Fin N,
            algebraMap E E (w q.1 q.2) * p.1 ^ (q.1 : ℕ) * p.2 ^ (q.2 : ℕ)) =
            ∑ q ∈ Eset, algebraMap E E (w q.1 q.2) * p.1 ^ (q.1 : ℕ) * p.2 ^ (q.2 : ℕ) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ Eset) fun q _ hqE ↦ ?_
          simp [w, hqE]
        rw [hrestrict, ← Finset.sum_coe_sort Eset (fun q ↦
          algebraMap E E (w q.1 q.2) * p.1 ^ (q.1 : ℕ) * p.2 ^ (q.2 : ℕ))]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp [A, w, q.2]
        ring
      rw [hsum]
      simpa [Matrix.mulVec, dotProduct] using hAK
    have hw_supp : ∀ q : Fin M × Fin N, w q.1 q.2 ≠ 0 → q ∈ Eset := by
      intro ⟨i, j⟩ hne
      by_contra hnot
      apply hne
      simp [w, hnot]
    have hw0 : w = 0 :=
      eq_zero_of_evalArray_eq_zero_on_commonZeroSet_of_card_lt_minDist
        hγ hβ hζ₁ hζ₂ hM hN hC w hw_zero Eset hw_supp hE
    ext ⟨⟨i, j⟩, hij⟩
    have hij0 := congrArg (fun m : Matrix (Fin M) (Fin N) E ↦ m i j) hw0
    simpa [w, hij] using hij0
  obtain ⟨hAB, hA, huniq⟩ := existsUnique_mulVec_eq_of_injective_of_exists hinj ⟨X₀, hX₀⟩
  rw [Fintype.card_coe Eset] at hA
  refine ⟨hAB, hA, huniq, fun X hX ↦ ?_⟩
  have hXX₀ : X = X₀ := by
    obtain ⟨_, _, hu⟩ := huniq
    exact (hu X hX).trans (hu X₀ hX₀).symm
  ext i j
  simp only [Matrix.of_apply, Matrix.map_apply, hXX₀, X₀]
  split_ifs with h
  · rfl
  · rw [he_supp (i, j) h, map_zero]

/-- Theorem 15 for 2-D MDS codes: when `IsMDS2D E (μ₁ : F) (μ₂ : F) C` and
`Eset.card ≤ Nat.card (commonZeroSet E (μ₁ : F) (μ₂ : F) C) / 2`, Method II has full column rank
and uniquely recovers `e`. -/
theorem methodII_rank_eq_and_existsUnique_of_isMDS2D {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {M N : ℕ} [NeZero M] [NeZero N] {μ₁ μ₂ : Fˣ} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ^ M = algebraMap F E (μ₁ : F)) (hβ : β ^ N = algebraMap F E (μ₂ : F))
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : F) ≠ 0) (hN : (N : F) ≠ 0)
    {C : TwoDimLinearCode F M N} (hC : IsConstacyclicCode2D μ₁ μ₂ C)
    (hMDS : IsMDS2D E (μ₁ : F) (μ₂ : F) C)
    {V : Finset (E × E)} (hV : (V : Set (E × E)) = commonZeroSet E (μ₁ : F) (μ₂ : F) C)
    {Eset : Finset (Fin M × Fin N)} {r c e : Matrix (Fin M) (Fin N) F}
    (hr : r = c + e) (hc : c ∈ C)
    (he_supp : ∀ q : Fin M × Fin N, q ∉ Eset → e q.1 q.2 = 0)
    (hE : Eset.card ≤ Nat.card (commonZeroSet E (μ₁ : F) (μ₂ : F) C) / 2) :
    (timeDomainSyndromeMatrix V Eset).rank =
        (augmentedMatrix (timeDomainSyndromeMatrix V Eset) (timeDomainSyndromeVec V r)).rank ∧
      (timeDomainSyndromeMatrix V Eset).rank = Eset.card ∧
      (∃! X : Eset → E, timeDomainSyndromeMatrix V Eset *ᵥ X = timeDomainSyndromeVec V r) ∧
      (∀ X : Eset → E, timeDomainSyndromeMatrix V Eset *ᵥ X = timeDomainSyndromeVec V r →
        (Matrix.of fun i j ↦
          if h : (i, j) ∈ Eset then X ⟨(i, j), h⟩ else 0) = e.map (algebraMap F E)) := by
  have hcard : Eset.card < minDist2D C := by
    rw [(isMDS2D_iff.mp hMDS).2]
    omega
  exact methodII_rank_eq_and_existsUnique_of_card_lt_minDist
    hγ hβ hζ₁ hζ₂ hM hN hC hV hr hc he_supp hcard

end MethodII

/-! ### 6. Method III / Theorem 16: Frequency-Domain Non-Homogeneous Linear System -/

section MethodIII

/-- Non-null frequency coordinates
$\widetilde{\mathbb{E}}^c = \Omega \setminus \widetilde{\mathbb{E}}$ in Method III. -/
def specCompl {M N : ℕ} (Snull : Finset (Fin M × Fin N)) : Finset (Fin M × Fin N) :=
  Finset.univ \ Snull

theorem specCompl_def {M N : ℕ} (Snull : Finset (Fin M × Fin N)) :
    specCompl Snull = Finset.univ \ Snull := by
  rfl

@[simp, grind =]
theorem mem_specCompl_iff {M N : ℕ} {Snull : Finset (Fin M × Fin N)} {p : Fin M × Fin N} :
    p ∈ specCompl Snull ↔ p ∉ Snull := by
  rw [specCompl_def, Finset.mem_sdiff]
  simp

private def zeroPadSpec {E : Type*} [Zero E] {M N : ℕ}
    (Snull : Finset (Fin M × Fin N)) (X : specCompl Snull → E) :
    Matrix (Fin M) (Fin N) E :=
  Matrix.of fun θ φ ↦ if h : (θ, φ) ∈ specCompl Snull then X ⟨(θ, φ), h⟩ else 0

private lemma zeroPadSpec_apply_of_mem {E : Type*} [Zero E] {M N : ℕ}
    {Snull : Finset (Fin M × Fin N)} {X : specCompl Snull → E}
    {θ : Fin M} {φ : Fin N} (h : (θ, φ) ∈ specCompl Snull) :
    zeroPadSpec Snull X θ φ = X ⟨(θ, φ), h⟩ := by
  dsimp only [zeroPadSpec, Matrix.of_apply]
  split_ifs
  rfl

private lemma zeroPadSpec_apply_of_not_mem {E : Type*} [Zero E] {M N : ℕ}
    {Snull : Finset (Fin M × Fin N)} {X : specCompl Snull → E}
    {θ : Fin M} {φ : Fin N} (h : (θ, φ) ∉ specCompl Snull) :
    zeroPadSpec Snull X θ φ = 0 := by
  dsimp only [zeroPadSpec, Matrix.of_apply]
  split_ifs
  rfl

/-- Complement of the error-location set $\mathbb{E}^c = \Omega \setminus \mathbb{E}$ in Method
III. -/
def timeCompl {M N : ℕ} (Eset : Finset (Fin M × Fin N)) : Finset (Fin M × Fin N) :=
  Finset.univ \ Eset

theorem timeCompl_def {M N : ℕ} (Eset : Finset (Fin M × Fin N)) :
    timeCompl Eset = Finset.univ \ Eset := by
  rfl

@[simp, grind =]
theorem mem_timeCompl_iff {M N : ℕ} {Eset : Finset (Fin M × Fin N)} {p : Fin M × Fin N} :
    p ∈ timeCompl Eset ↔ p ∉ Eset := by
  rw [timeCompl_def, Finset.mem_sdiff]
  simp

/-- Cardinality of `specCompl Snull`: `s' = M * N - Snull.card`. -/
theorem card_specCompl {M N : ℕ} (Snull : Finset (Fin M × Fin N)) :
    (specCompl Snull).card = M * N - Snull.card := by
  rw [specCompl_def, Finset.card_sdiff_of_subset (Finset.subset_univ Snull), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Cardinality of `timeCompl Eset`: `t' = M * N - Eset.card`. -/
theorem card_timeCompl {M N : ℕ} (Eset : Finset (Fin M × Fin N)) :
    (timeCompl Eset).card = M * N - Eset.card := by
  rw [timeCompl_def, Finset.card_sdiff_of_subset (Finset.subset_univ Eset), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Unknown-vs-equation count comparison in Method III: when `Eset.card ≤ Snull.card`, the number
of unknowns `s' = (specCompl Snull).card` is at most the number of equations
`t' = (timeCompl Eset).card`. -/
theorem card_specCompl_le_card_timeCompl {M N : ℕ} {Snull Eset : Finset (Fin M × Fin N)}
    (h : Eset.card ≤ Snull.card) :
    (specCompl Snull).card ≤ (timeCompl Eset).card := by
  rw [card_specCompl, card_timeCompl]
  exact Nat.sub_le_sub_left h (M * N)

/-- Frequency-domain syndrome matrix $A$ of Eq. `\eqref{systmFD}` with entries
$\zeta_1^{-i \theta} \zeta_2^{-j \phi}$ for $(i, j) \in \mathbb{E}^c$ and
$(\theta, \phi) \in \widetilde{\mathbb{E}}^c$. -/
def freqDomainSyndromeMatrix {E : Type*} [DivisionRing E] {M N : ℕ} (ζ₁ ζ₂ : E)
    (Eset Snull : Finset (Fin M × Fin N)) : Matrix (timeCompl Eset) (specCompl Snull) E :=
  Matrix.of fun p q ↦
    (ζ₁ ^ ((p.1.1 : ℕ) * (q.1.1 : ℕ)))⁻¹ * (ζ₂ ^ ((p.1.2 : ℕ) * (q.1.2 : ℕ)))⁻¹

theorem freqDomainSyndromeMatrix_def {E : Type*} [DivisionRing E] {M N : ℕ} (ζ₁ ζ₂ : E)
    (Eset Snull : Finset (Fin M × Fin N)) :
    freqDomainSyndromeMatrix ζ₁ ζ₂ Eset Snull =
      Matrix.of fun (p : timeCompl Eset) (q : specCompl Snull) ↦
        (ζ₁ ^ ((p.1.1 : ℕ) * (q.1.1 : ℕ)))⁻¹ * (ζ₂ ^ ((p.1.2 : ℕ) * (q.1.2 : ℕ)))⁻¹ := by
  rfl

@[simp, grind =]
theorem freqDomainSyndromeMatrix_apply {E : Type*} [DivisionRing E] {M N : ℕ} (ζ₁ ζ₂ : E)
    (Eset Snull : Finset (Fin M × Fin N)) (p : timeCompl Eset) (q : specCompl Snull) :
    freqDomainSyndromeMatrix ζ₁ ζ₂ Eset Snull p q =
      (ζ₁ ^ ((p.1.1 : ℕ) * (q.1.1 : ℕ)))⁻¹ * (ζ₂ ^ ((p.1.2 : ℕ) * (q.1.2 : ℕ)))⁻¹ := by
  rfl

/-- Frequency-domain syndrome vector $B$ of Eq. `\eqref{systmFD}` with entries
$R(\zeta_1^{-i}, \zeta_2^{-j})$ for $(i, j) \in \mathbb{E}^c$, where $R = \mathrm{FFFT}(r)$. -/
def freqDomainSyndromeVec {F E : Type*} [CommSemiring F] [Field E] [Algebra F E] {M N : ℕ}
    (γ β ζ₁ ζ₂ : E) (Eset : Finset (Fin M × Fin N)) (r : Matrix (Fin M) (Fin N) F) :
    timeCompl Eset → E :=
  fun p ↦ evalArray (ffft2D γ β ζ₁ ζ₂ r) ((ζ₁ ^ (p.1.1 : ℕ))⁻¹) ((ζ₂ ^ (p.1.2 : ℕ))⁻¹)

theorem freqDomainSyndromeVec_def {F E : Type*} [CommSemiring F] [Field E] [Algebra F E]
    {M N : ℕ} (γ β ζ₁ ζ₂ : E) (Eset : Finset (Fin M × Fin N)) (r : Matrix (Fin M) (Fin N) F) :
    freqDomainSyndromeVec γ β ζ₁ ζ₂ Eset r =
      fun p : timeCompl Eset ↦
        evalArray (ffft2D γ β ζ₁ ζ₂ r) ((ζ₁ ^ (p.1.1 : ℕ))⁻¹) ((ζ₂ ^ (p.1.2 : ℕ))⁻¹) := by
  rfl

@[simp, grind =]
theorem freqDomainSyndromeVec_apply {F E : Type*} [CommSemiring F] [Field E] [Algebra F E]
    {M N : ℕ} (γ β ζ₁ ζ₂ : E) (Eset : Finset (Fin M × Fin N)) (r : Matrix (Fin M) (Fin N) F)
    (p : timeCompl Eset) :
    freqDomainSyndromeVec γ β ζ₁ ζ₂ Eset r p =
      evalArray (ffft2D γ β ζ₁ ζ₂ r) ((ζ₁ ^ (p.1.1 : ℕ))⁻¹) ((ζ₂ ^ (p.1.2 : ℕ))⁻¹) := by
  rfl

/-- Method III equation (`\eqref{SystemEqFD}`): when `r = c + e` with `c ∈ C`, `Snull ⊆
codeSpectralNullSet`, and `e` is supported in `Eset`, the restricted codeword spectrum `C_spec`
satisfies `freqDomainSyndromeMatrix ζ₁ ζ₂ Eset Snull *ᵥ X_c =
  freqDomainSyndromeVec γ β ζ₁ ζ₂ Eset r`. -/
theorem methodIII_mulVec_spectrum_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    {M N : ℕ} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ≠ 0) (hβ : β ≠ 0) (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : E) ≠ 0) (hN : (N : E) ≠ 0)
    {C : TwoDimLinearCode F M N}
    {Snull Eset : Finset (Fin M × Fin N)}
    (hS : (Snull : Set (Fin M × Fin N)) ⊆ codeSpectralNullSet γ β ζ₁ ζ₂ C)
    {r c e : Matrix (Fin M) (Fin N) F} (hr : r = c + e) (hc : c ∈ C)
    (he_supp : ∀ q : Fin M × Fin N, q ∉ Eset → e q.1 q.2 = 0) :
    freqDomainSyndromeMatrix ζ₁ ζ₂ Eset Snull *ᵥ
        (fun q : specCompl Snull ↦ ffft2D γ β ζ₁ ζ₂ c q.1.1 q.1.2) =
      freqDomainSyndromeVec γ β ζ₁ ζ₂ Eset r := by
  classical
  ext p
  have hpE : p.1 ∉ Eset := mem_timeCompl_iff.mp p.2
  have he0 : evalArray (ffft2D γ β ζ₁ ζ₂ e) ((ζ₁ ^ (p.1.1 : ℕ))⁻¹) ((ζ₂ ^ (p.1.2 : ℕ))⁻¹) = 0 :=
    (evalArray_ffft2D_inv_eq_zero_iff hγ hβ hζ₁ hζ₂ hM hN e p.1.1 p.1.2).mpr (he_supp p.1 hpE)
  rw [freqDomainSyndromeVec_apply, hr, ffft2D_add, evalArray_add, he0, add_zero]
  rw [Matrix.mulVec, dotProduct, evalArray_def]
  have hCnull : ∀ q ∈ Snull, ffft2D γ β ζ₁ ζ₂ c q.1 q.2 = 0 := fun q hq ↦
    (mem_codeSpectralNullSet_iff.mp (hS hq)) c hc
  have hsum_compl :
      (∑ q : specCompl Snull,
        freqDomainSyndromeMatrix ζ₁ ζ₂ Eset Snull p q * ffft2D γ β ζ₁ ζ₂ c q.1.1 q.1.2) =
      ∑ q ∈ specCompl Snull,
        algebraMap E E (ffft2D γ β ζ₁ ζ₂ c q.1 q.2) *
          ((ζ₁ ^ (p.1.1 : ℕ))⁻¹) ^ (q.1 : ℕ) * ((ζ₂ ^ (p.1.2 : ℕ))⁻¹) ^ (q.2 : ℕ) := by
    rw [← Finset.sum_coe_sort (specCompl Snull) (fun q ↦
      algebraMap E E (ffft2D γ β ζ₁ ζ₂ c q.1 q.2) *
        ((ζ₁ ^ (p.1.1 : ℕ))⁻¹) ^ (q.1 : ℕ) * ((ζ₂ ^ (p.1.2 : ℕ))⁻¹) ^ (q.2 : ℕ))]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [freqDomainSyndromeMatrix_apply, Algebra.algebraMap_self, RingHom.id_apply,
      inv_pow, ← pow_mul]
    ring
  rw [hsum_compl, ← Fintype.sum_prod_type (f := fun q : Fin M × Fin N ↦
    algebraMap E E (ffft2D γ β ζ₁ ζ₂ c q.1 q.2) *
      ((ζ₁ ^ (p.1.1 : ℕ))⁻¹) ^ (q.1 : ℕ) * ((ζ₂ ^ (p.1.2 : ℕ))⁻¹) ^ (q.2 : ℕ))]
  refine Finset.sum_subset (Finset.subset_univ (specCompl Snull)) fun q _ hqSC ↦ ?_
  have hqS : q ∈ Snull := by
    by_contra hnot
    exact hqSC (mem_specCompl_iff.mpr hnot)
  rw [hCnull q hqS, map_zero, zero_mul, zero_mul]

/-- Theorem 16 (`\label{Method:II}`, sharp hypothesis `Eset.card < minDist2D C`): when `Snull`
equals `codeSpectralNullSet`, `r = c + e` with `c ∈ C` and `e` supported in `Eset`, and
`Eset.card < minDist2D C`, the frequency-domain system satisfies
`A.rank = (augmentedMatrix A B).rank = (specCompl Snull).card`, has a unique solution, and
applying `iffft2D` to the zero-padded solution recovers `c.map (algebraMap F E)`. -/
theorem methodIII_rank_eq_and_existsUnique_of_card_lt_minDist {F E : Type*} [Field F]
    [DecidableEq F] [Field E] [Algebra F E] {M N : ℕ} [NeZero M] [NeZero N] {μ₁ μ₂ : Fˣ}
    {γ β ζ₁ ζ₂ : E} (hγ : γ ^ M = algebraMap F E (μ₁ : F))
    (hβ : β ^ N = algebraMap F E (μ₂ : F)) (hζ₁ : IsPrimitiveRoot ζ₁ M)
    (hζ₂ : IsPrimitiveRoot ζ₂ N) (hM : (M : F) ≠ 0) (hN : (N : F) ≠ 0)
    {C : TwoDimLinearCode F M N} (hC : IsConstacyclicCode2D μ₁ μ₂ C)
    {Snull : Finset (Fin M × Fin N)}
    (hS : (Snull : Set (Fin M × Fin N)) = codeSpectralNullSet γ β ζ₁ ζ₂ C)
    {Eset : Finset (Fin M × Fin N)} {r c e : Matrix (Fin M) (Fin N) F}
    (hr : r = c + e) (hc : c ∈ C)
    (he_supp : ∀ q : Fin M × Fin N, q ∉ Eset → e q.1 q.2 = 0)
    (hE : Eset.card < minDist2D C) :
    (freqDomainSyndromeMatrix ζ₁ ζ₂ Eset Snull).rank =
        (augmentedMatrix (freqDomainSyndromeMatrix ζ₁ ζ₂ Eset Snull)
          (freqDomainSyndromeVec γ β ζ₁ ζ₂ Eset r)).rank ∧
      (freqDomainSyndromeMatrix ζ₁ ζ₂ Eset Snull).rank = (specCompl Snull).card ∧
      (∃! X : specCompl Snull → E,
        freqDomainSyndromeMatrix ζ₁ ζ₂ Eset Snull *ᵥ X =
          freqDomainSyndromeVec γ β ζ₁ ζ₂ Eset r) ∧
      (∀ X : specCompl Snull → E,
        freqDomainSyndromeMatrix ζ₁ ζ₂ Eset Snull *ᵥ X =
          freqDomainSyndromeVec γ β ζ₁ ζ₂ Eset r →
        iffft2D γ β ζ₁ ζ₂ (Matrix.of fun θ φ ↦
          if h : (θ, φ) ∈ specCompl Snull then X ⟨(θ, φ), h⟩ else 0) =
          c.map (algebraMap F E)) := by
  classical
  have hME := ne_zero_cast_E (E := E) hM
  have hNE := ne_zero_cast_E (E := E) hN
  have hγ_ne := ne_zero_of_pow_eq_unit_E hγ
  have hβ_ne := ne_zero_of_pow_eq_unit_E hβ
  let A := freqDomainSyndromeMatrix ζ₁ ζ₂ Eset Snull
  let B := freqDomainSyndromeVec γ β ζ₁ ζ₂ Eset r
  let X₀ : specCompl Snull → E := fun q ↦ ffft2D γ β ζ₁ ζ₂ c q.1.1 q.1.2
  have hX₀ : A *ᵥ X₀ = B :=
    methodIII_mulVec_spectrum_eq hγ_ne hβ_ne hζ₁ hζ₂ hME hNE (le_of_eq hS) hr hc he_supp
  have hinj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro K hK
    rw [Matrix.mulVecLin_apply] at hK
    let D : Matrix (Fin M) (Fin N) E := zeroPadSpec Snull K
    let c' : Matrix (Fin M) (Fin N) E := iffft2D γ β ζ₁ ζ₂ D
    have hc'_null : ∀ p ∈ commonZeroSet E (μ₁ : F) (μ₂ : F) C, evalArray c' p.1 p.2 = 0 := by
      intro p hp
      obtain ⟨⟨⟨θ, φ⟩, hmem_null⟩, hθφ⟩ :=
        (codeSpectralNullSetEquivCommonZeroSet γ β ζ₁ ζ₂ hγ hβ hζ₁ hζ₂ C).surjective ⟨p, hp⟩
      have hp_eq : (γ * ζ₁ ^ (θ : ℕ), β * ζ₂ ^ (φ : ℕ)) = p :=
        (codeSpectralNullSetEquivCommonZeroSet_apply C ⟨(θ, φ), hmem_null⟩).symm.trans
          (congrArg Subtype.val hθφ)
      have hmem_S : (θ, φ) ∈ Snull := by simpa [← hS] using hmem_null
      have hnot_SC : (θ, φ) ∉ specCompl Snull := fun h ↦ (mem_specCompl_iff.mp h) hmem_S
      have hD0 : D θ φ = 0 := zeroPadSpec_apply_of_not_mem hnot_SC
      have hF : ffft2D γ β ζ₁ ζ₂ c' = D := ffft2D_iffft2D hγ_ne hβ_ne hζ₁ hζ₂ hME hNE D
      rw [← hp_eq, evalArray_eq_ffft2D, hF, hD0]
    have hc'_supp : ∀ q : Fin M × Fin N, c' q.1 q.2 ≠ 0 → q ∈ Eset := by
      intro ⟨i, j⟩ hij
      by_contra hnot
      have hTC : (i, j) ∈ timeCompl Eset := mem_timeCompl_iff.mpr hnot
      have hAK : (A *ᵥ K) ⟨(i, j), hTC⟩ = 0 := congrFun hK ⟨(i, j), hTC⟩
      have heval : evalArray D ((ζ₁ ^ (i : ℕ))⁻¹) ((ζ₂ ^ (j : ℕ))⁻¹) =
          (A *ᵥ K) ⟨(i, j), hTC⟩ := by
        rw [evalArray_def, ← Fintype.sum_prod_type (f := fun q : Fin M × Fin N ↦
          algebraMap E E (D q.1 q.2) * ((ζ₁ ^ (i : ℕ))⁻¹) ^ (q.1 : ℕ) *
            ((ζ₂ ^ (j : ℕ))⁻¹) ^ (q.2 : ℕ))]
        have hsub : (∑ q : Fin M × Fin N,
            algebraMap E E (D q.1 q.2) * ((ζ₁ ^ (i : ℕ))⁻¹) ^ (q.1 : ℕ) *
              ((ζ₂ ^ (j : ℕ))⁻¹) ^ (q.2 : ℕ)) =
            ∑ q ∈ specCompl Snull,
              algebraMap E E (D q.1 q.2) * ((ζ₁ ^ (i : ℕ))⁻¹) ^ (q.1 : ℕ) *
                ((ζ₂ ^ (j : ℕ))⁻¹) ^ (q.2 : ℕ) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ (specCompl Snull)) fun q _ hqSC ↦ ?_
          dsimp only [D]
          rw [zeroPadSpec_apply_of_not_mem hqSC, map_zero, zero_mul, zero_mul]
        rw [hsub, ← Finset.sum_coe_sort (specCompl Snull) (fun q ↦
          algebraMap E E (D q.1 q.2) * ((ζ₁ ^ (i : ℕ))⁻¹) ^ (q.1 : ℕ) *
            ((ζ₂ ^ (j : ℕ))⁻¹) ^ (q.2 : ℕ))]
        rw [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        dsimp only [D, A]
        rw [zeroPadSpec_apply_of_mem q.2, freqDomainSyndromeMatrix_apply]
        simp only [Algebra.algebraMap_self, RingHom.id_apply, inv_pow, ← pow_mul]
        ring
      have heval0 : evalArray D ((ζ₁ ^ (i : ℕ))⁻¹) ((ζ₂ ^ (j : ℕ))⁻¹) = 0 := heval.trans hAK
      rw [evalArray_ffft2D_inv_eq hγ_ne hβ_ne hME hNE D i j] at heval0
      have hpre : (M : E) * (N : E) * γ ^ (i : ℕ) * β ^ (j : ℕ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hME hNE) (pow_ne_zero _ hγ_ne))
          (pow_ne_zero _ hβ_ne)
      rw [mul_eq_zero, or_iff_right hpre] at heval0
      exact hij heval0
    have hc'0 : c' = 0 :=
      eq_zero_of_evalArray_eq_zero_on_commonZeroSet_of_card_lt_minDist
        hγ hβ hζ₁ hζ₂ hM hN hC c' hc'_null Eset hc'_supp hE
    have hD0 : D = 0 := by
      have hF : ffft2D γ β ζ₁ ζ₂ c' = D := ffft2D_iffft2D hγ_ne hβ_ne hζ₁ hζ₂ hME hNE D
      rw [← hF, hc'0, ffft2D_zero]
    ext ⟨⟨θ, φ⟩, hθφ⟩
    have h0 : D θ φ = 0 := congrArg (fun m : Matrix (Fin M) (Fin N) E ↦ m θ φ) hD0
    dsimp only [D] at h0
    rwa [zeroPadSpec_apply_of_mem hθφ] at h0
  obtain ⟨hAB, hA, huniq⟩ := existsUnique_mulVec_eq_of_injective_of_exists hinj ⟨X₀, hX₀⟩
  rw [Fintype.card_coe (specCompl Snull)] at hA
  refine ⟨hAB, hA, huniq, fun X hX ↦ ?_⟩
  have hXX₀ : X = X₀ := by
    obtain ⟨_, _, hu⟩ := huniq
    exact (hu X hX).trans (hu X₀ hX₀).symm
  have hmat : zeroPadSpec Snull X = ffft2D γ β ζ₁ ζ₂ c := by
    ext θ φ
    by_cases h : (θ, φ) ∈ specCompl Snull
    · rw [zeroPadSpec_apply_of_mem h, hXX₀]
    · rw [zeroPadSpec_apply_of_not_mem h]
      have hSmem : (θ, φ) ∈ Snull := by
        by_contra hnot
        exact h (mem_specCompl_iff.mpr hnot)
      have hnull : (θ, φ) ∈ codeSpectralNullSet γ β ζ₁ ζ₂ C := by
        simpa [← hS] using hSmem
      exact ((mem_codeSpectralNullSet_iff.mp hnull) c hc).symm
  change iffft2D γ β ζ₁ ζ₂ (zeroPadSpec Snull X) = c.map (algebraMap F E)
  rw [hmat, iffft2D_ffft2D hγ_ne hβ_ne hζ₁ hζ₂ hME hNE]

/-- Theorem 16 for 2-D MDS codes: when `IsMDS2D E (μ₁ : F) (μ₂ : F) C` and
`Eset.card ≤ Nat.card (commonZeroSet E (μ₁ : F) (μ₂ : F) C) / 2`, we have
`(specCompl Snull).card ≤ (timeCompl Eset).card`, full column rank, and unique decoding. -/
theorem methodIII_rank_eq_and_existsUnique_of_isMDS2D {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {M N : ℕ} [NeZero M] [NeZero N] {μ₁ μ₂ : Fˣ} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ^ M = algebraMap F E (μ₁ : F)) (hβ : β ^ N = algebraMap F E (μ₂ : F))
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : F) ≠ 0) (hN : (N : F) ≠ 0)
    {C : TwoDimLinearCode F M N} (hC : IsConstacyclicCode2D μ₁ μ₂ C)
    (hMDS : IsMDS2D E (μ₁ : F) (μ₂ : F) C)
    {Snull : Finset (Fin M × Fin N)}
    (hS : (Snull : Set (Fin M × Fin N)) = codeSpectralNullSet γ β ζ₁ ζ₂ C)
    {Eset : Finset (Fin M × Fin N)} {r c e : Matrix (Fin M) (Fin N) F}
    (hr : r = c + e) (hc : c ∈ C)
    (he_supp : ∀ q : Fin M × Fin N, q ∉ Eset → e q.1 q.2 = 0)
    (hE : Eset.card ≤ Nat.card (commonZeroSet E (μ₁ : F) (μ₂ : F) C) / 2) :
    (specCompl Snull).card ≤ (timeCompl Eset).card ∧
      (freqDomainSyndromeMatrix ζ₁ ζ₂ Eset Snull).rank =
        (augmentedMatrix (freqDomainSyndromeMatrix ζ₁ ζ₂ Eset Snull)
          (freqDomainSyndromeVec γ β ζ₁ ζ₂ Eset r)).rank ∧
      (freqDomainSyndromeMatrix ζ₁ ζ₂ Eset Snull).rank = (specCompl Snull).card ∧
      (∃! X : specCompl Snull → E,
        freqDomainSyndromeMatrix ζ₁ ζ₂ Eset Snull *ᵥ X =
          freqDomainSyndromeVec γ β ζ₁ ζ₂ Eset r) ∧
      (∀ X : specCompl Snull → E,
        freqDomainSyndromeMatrix ζ₁ ζ₂ Eset Snull *ᵥ X =
          freqDomainSyndromeVec γ β ζ₁ ζ₂ Eset r →
        iffft2D γ β ζ₁ ζ₂ (Matrix.of fun θ φ ↦
          if h : (θ, φ) ∈ specCompl Snull then X ⟨(θ, φ), h⟩ else 0) =
          c.map (algebraMap F E)) := by
  have hS_card : Snull.card = Nat.card (commonZeroSet E (μ₁ : F) (μ₂ : F) C) := by
    rw [← card_codeSpectralNullSet_eq_card_commonZeroSet γ β ζ₁ ζ₂ hγ hβ hζ₁ hζ₂ C, ← hS]
    exact (Set.ncard_coe_finset Snull).symm
  have hcard : Eset.card < minDist2D C := by
    rw [(isMDS2D_iff.mp hMDS).2]
    omega
  have hle : (specCompl Snull).card ≤ (timeCompl Eset).card :=
    card_specCompl_le_card_timeCompl (by omega)
  exact ⟨hle, methodIII_rank_eq_and_existsUnique_of_card_lt_minDist
    hγ hβ hζ₁ hζ₂ hM hN hC hS hr hc he_supp hcard⟩

end MethodIII

end Papers.arxiv_2505_06201
end
