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

public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2505_06201.TwoDimFFFT

import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Spectral Nulls, CZ Characterization, Dimension Formula, and Singleton Bound

This module formalizes Section 4.3 (spectral nulls, Theorem 8, Lemma 5, and Remark 3), Theorem
9, the dimension formula $\dim \mathcal{C} = M N - |V_c|$, the extension
low-weight vanishing lemma, the Singleton bound Eq. `\eqref{Singlton}`, and 2-D MDS codes of
`arXiv:2505.06201v1`, using standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_06201.evalArray_eq_ffft2D`,
  `Papers.arxiv_2505_06201.evalArray_root_iff_ffft2D_eq_zero`,
  `Papers.arxiv_2505_06201.evalArray_ffft2D_inv_eq`,
  `Papers.arxiv_2505_06201.evalArray_ffft2D_inv_eq_zero_iff`,
  `Papers.arxiv_2505_06201.ffft2D_eq_zero_of_mem_commonZeroSet`,
  `Papers.arxiv_2505_06201.commonRootGridEquiv`,
  `Papers.arxiv_2505_06201.codeSpectralNullSetEquivCommonZeroSet`, and
  `Papers.arxiv_2505_06201.card_codeSpectralNullSet_eq_card_commonZeroSet`: spectral nulls and
  bijection with the common zero set (Theorem 8, Lemma 5, and Remark 3).
* `Papers.arxiv_2505_06201.mem_constacyclicCode2D_iff_forall_commonZeroSet`,
  `Papers.arxiv_2505_06201.finrank_constacyclicCode2D`,
  `Papers.arxiv_2505_06201.eq_zero_of_evalArray_eq_zero_on_commonZeroSet_of_card_lt_minDist`,
  `Papers.arxiv_2505_06201.minDist2D_le_card_commonZeroSet_add_one`,
  `Papers.arxiv_2505_06201.IsMDS2D`, and `Papers.arxiv_2505_06201.isMDS2D_iff_isMDS`: CZ
  characterization (Theorem 9), dimension formula, low-weight vanishing lemma, Singleton bound,
  and 2-D MDS predicate bridged to `TauCeti.IsMDS`.

## Source correspondence

* Section 4.3, Eq. `\eqref{spectralnullEq}` (line 643), Theorem 8 (`\label{th6}`, lines 649–673),
  Lemma 5 (`\label{spectralNullLemma}`, lines 676–685), and Remark 3 (lines 686–688).
* Section 5.1, Theorem 9 (`\label{thm2Dconsta}`, line 869), dimension formula (line 957),
  Singleton bound Eq. `\eqref{Singlton}` (line 960), and 2-D MDS definition (line 962).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2505_06201

/-! ### Section 4.3: Spectral Nulls, Theorem 8, Lemma 5, and Remark 3 -/

section SpectralNulls

/-- Eq. `\eqref{spectralnullEq}` (line 643): evaluating the bivariate polynomial `c(x, y)` at
`(γ * ζ₁ ^ θ, β * ζ₂ ^ φ)` equals `ffft2D γ β ζ₁ ζ₂ c θ φ`. -/
theorem evalArray_eq_ffft2D {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} (γ β ζ₁ ζ₂ : E) (c : Matrix (Fin M) (Fin N) F) (θ : Fin M) (φ : Fin N) :
    evalArray c (γ * ζ₁ ^ (θ : ℕ)) (β * ζ₂ ^ (φ : ℕ)) = ffft2D γ β ζ₁ ζ₂ c θ φ := by
  rw [evalArray_def, ffft2D_apply]

/-- Theorem 8(1) (`\label{th6}`, lines 649–652): `(γ * ζ₁ ^ θ, β * ζ₂ ^ φ)` is a root of
`c(x, y)` iff `(θ, φ)` is a spectral null (`ffft2D γ β ζ₁ ζ₂ c θ φ = 0`). -/
theorem evalArray_root_iff_ffft2D_eq_zero {F E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] {M N : ℕ} (γ β ζ₁ ζ₂ : E) (c : Matrix (Fin M) (Fin N) F)
    (θ : Fin M) (φ : Fin N) :
    evalArray c (γ * ζ₁ ^ (θ : ℕ)) (β * ζ₂ ^ (φ : ℕ)) = 0 ↔
      ffft2D γ β ζ₁ ζ₂ c θ φ = 0 := by
  rw [evalArray_eq_ffft2D]

/-- Theorem 8(2) (`\label{th6}`, lines 669–671): evaluating `C(x, y)` at `(ζ₁ ^ (-i), ζ₂ ^ (-j))`
recovers `(M : E) * (N : E) * γ ^ i * β ^ j * iffft2D γ β ζ₁ ζ₂ C i j`. -/
theorem evalArray_ffft2D_inv_eq {E : Type*} [Field E] {M N : ℕ} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ≠ 0) (hβ : β ≠ 0) (hM : (M : E) ≠ 0) (hN : (N : E) ≠ 0)
    (C : Matrix (Fin M) (Fin N) E) (i : Fin M) (j : Fin N) :
    evalArray C ((ζ₁ ^ (i : ℕ))⁻¹) ((ζ₂ ^ (j : ℕ))⁻¹) =
      (M : E) * (N : E) * γ ^ (i : ℕ) * β ^ (j : ℕ) * iffft2D γ β ζ₁ ζ₂ C i j := by
  rw [evalArray_def, iffft2D_apply]
  have hMN : (M : E) * (N : E) ≠ 0 := mul_ne_zero hM hN
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun φ _ ↦ ?_
  simp only [Algebra.algebraMap_self, RingHom.id_apply, inv_pow, mul_pow, mul_inv,
    ← pow_mul, mul_comm (i : ℕ), mul_comm (j : ℕ)]
  have hγi : γ ^ (i : ℕ) * (γ ^ (i : ℕ))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hγ)
  have hβj : β ^ (j : ℕ) * (β ^ (j : ℕ))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hβ)
  have hmn : (M : E) * (N : E) * ((M : E) * (N : E))⁻¹ = 1 := mul_inv_cancel₀ hMN
  calc C θ φ * (ζ₁ ^ ((θ : ℕ) * (i : ℕ)))⁻¹ * (ζ₂ ^ ((φ : ℕ) * (j : ℕ)))⁻¹
      = C θ φ * ((M : E) * (N : E) * ((M : E) * (N : E))⁻¹) *
          (γ ^ (i : ℕ) * (γ ^ (i : ℕ))⁻¹) * (β ^ (j : ℕ) * (β ^ (j : ℕ))⁻¹) *
          (ζ₁ ^ ((θ : ℕ) * (i : ℕ)))⁻¹ * (ζ₂ ^ ((φ : ℕ) * (j : ℕ)))⁻¹ := by
        rw [hmn, hγi, hβj, mul_one, mul_one, mul_one]
    _ = _ := by ring

/-- Theorem 8(2) (`\label{th6}`, lines 653, 669–671): `C = ffft2D γ β ζ₁ ζ₂ c` vanishes at
`(ζ₁ ^ (-i), ζ₂ ^ (-j))` iff `c i j = 0`. -/
theorem evalArray_ffft2D_inv_eq_zero_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {M N : ℕ} {γ β ζ₁ ζ₂ : E} (hγ : γ ≠ 0) (hβ : β ≠ 0)
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : E) ≠ 0) (hN : (N : E) ≠ 0)
    (c : Matrix (Fin M) (Fin N) F) (i : Fin M) (j : Fin N) :
    evalArray (ffft2D γ β ζ₁ ζ₂ c) ((ζ₁ ^ (i : ℕ))⁻¹) ((ζ₂ ^ (j : ℕ))⁻¹) = 0 ↔
      c i j = 0 := by
  rw [evalArray_ffft2D_inv_eq hγ hβ hM hN, iffft2D_ffft2D_apply hγ hβ hζ₁ hζ₂ hM hN]
  have hpre : (M : E) * (N : E) * γ ^ (i : ℕ) * β ^ (j : ℕ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hM hN) (pow_ne_zero _ hγ)) (pow_ne_zero _ hβ)
  rw [mul_eq_zero, or_iff_right hpre, map_eq_zero_iff _ (algebraMap F E).injective]

/-- Lemma 5 (`\label{spectralNullLemma}`, lines 676–685): if `(γ * ζ₁ ^ θ, β * ζ₂ ^ φ)` lies in
the common zero set `V_c`, then `ffft2D γ β ζ₁ ζ₂ c θ φ = 0` for every `c ∈ C`. -/
theorem ffft2D_eq_zero_of_mem_commonZeroSet {F E : Type*} [CommSemiring F] [CommSemiring E]
    [Algebra F E] {M N : ℕ} {μ₁ μ₂ : F} {γ β ζ₁ ζ₂ : E} {C : TwoDimLinearCode F M N}
    {θ : Fin M} {φ : Fin N}
    (hp : (γ * ζ₁ ^ (θ : ℕ), β * ζ₂ ^ (φ : ℕ)) ∈ commonZeroSet E μ₁ μ₂ C) :
    ∀ c ∈ C, ffft2D γ β ζ₁ ζ₂ c θ φ = 0 := by
  intro c hc
  rw [← evalArray_eq_ffft2D]
  exact ((mem_commonZeroSet_iff.mp hp).2 c hc)

/-- Equivalence between spectral null coordinates `(θ, φ) ∈ codeSpectralNullSet` and membership of
`(γ * ζ₁ ^ θ, β * ζ₂ ^ φ)` in `commonZeroSet`. -/
theorem mem_codeSpectralNullSet_iff_mem_commonZeroSet {F E : Type*} [CommSemiring F]
    [CommSemiring E] [Algebra F E] {M N : ℕ} {μ₁ μ₂ : F} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ^ M = algebraMap F E μ₁) (hβ : β ^ N = algebraMap F E μ₂)
    (hζ₁ : ζ₁ ^ M = 1) (hζ₂ : ζ₂ ^ N = 1) (C : TwoDimLinearCode F M N)
    (θ : Fin M) (φ : Fin N) :
    (θ, φ) ∈ codeSpectralNullSet γ β ζ₁ ζ₂ C ↔
      (γ * ζ₁ ^ (θ : ℕ), β * ζ₂ ^ (φ : ℕ)) ∈ commonZeroSet E μ₁ μ₂ C := by
  rw [mem_codeSpectralNullSet_iff, mem_commonZeroSet_iff]
  have hroot : (γ * ζ₁ ^ (θ : ℕ)) ^ M = algebraMap F E μ₁ ∧
      (β * ζ₂ ^ (φ : ℕ)) ^ N = algebraMap F E μ₂ := by
    refine ⟨?_, ?_⟩
    · rw [mul_pow, hγ, ← pow_mul, mul_comm (θ : ℕ), pow_mul, hζ₁, one_pow, mul_one]
    · rw [mul_pow, hβ, ← pow_mul, mul_comm (φ : ℕ), pow_mul, hζ₂, one_pow, mul_one]
  simp only [hroot, true_and, evalArray_eq_ffft2D]

/-- Bijection between `Fin M × Fin N` and the root grid `commonRootGrid E M N (μ₁ : F) (μ₂ : F)`
given by `(θ, φ) ↦ (γ * ζ₁ ^ θ, β * ζ₂ ^ φ)`. -/
noncomputable def commonRootGridEquiv {F E : Type*} [Field F] [Field E] [Algebra F E] {M N : ℕ}
    [NeZero M] [NeZero N] {μ₁ μ₂ : Fˣ} (γ β ζ₁ ζ₂ : E)
    (hγ : γ ^ M = algebraMap F E (μ₁ : F)) (hβ : β ^ N = algebraMap F E (μ₂ : F))
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N) :
    Fin M × Fin N ≃ commonRootGrid E M N (μ₁ : F) (μ₂ : F) := by
  have hγ_ne : γ ≠ 0 := by
    intro h
    have h0 : algebraMap F E (μ₁ : F) = 0 := by
      rw [← hγ, h, zero_pow (NeZero.ne M)]
    exact μ₁.ne_zero ((algebraMap F E).injective (h0.trans (map_zero _).symm))
  have hβ_ne : β ≠ 0 := by
    intro h
    have h0 : algebraMap F E (μ₂ : F) = 0 := by
      rw [← hβ, h, zero_pow (NeZero.ne N)]
    exact μ₂.ne_zero ((algebraMap F E).injective (h0.trans (map_zero _).symm))
  refine Equiv.ofBijective
    (fun p ↦ ⟨(γ * ζ₁ ^ (p.1 : ℕ), β * ζ₂ ^ (p.2 : ℕ)), mem_commonRootGrid_iff.mpr ⟨?_, ?_⟩⟩)
    ⟨?_, ?_⟩
  · rw [mul_pow, hγ, ← pow_mul, mul_comm (p.1 : ℕ), pow_mul, hζ₁.pow_eq_one, one_pow, mul_one]
  · rw [mul_pow, hβ, ← pow_mul, mul_comm (p.2 : ℕ), pow_mul, hζ₂.pow_eq_one, one_pow, mul_one]
  · intro p q hpq
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at hpq
    have h1 := hζ₁.pow_inj p.1.isLt q.1.isLt (mul_left_cancel₀ hγ_ne hpq.1)
    have h2 := hζ₂.pow_inj p.2.isLt q.2.isLt (mul_left_cancel₀ hβ_ne hpq.2)
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · rintro ⟨⟨a, b⟩, hab⟩
    rw [mem_commonRootGrid_iff] at hab
    have hμ₁_ne : algebraMap F E (μ₁ : F) ≠ 0 := by
      intro h0
      exact μ₁.ne_zero ((algebraMap F E).injective (h0.trans (map_zero _).symm))
    have hμ₂_ne : algebraMap F E (μ₂ : F) ≠ 0 := by
      intro h0
      exact μ₂.ne_zero ((algebraMap F E).injective (h0.trans (map_zero _).symm))
    have ha1 : (a * γ⁻¹) ^ M = 1 := by
      rw [mul_pow, inv_pow, hab.1, hγ, mul_inv_cancel₀ hμ₁_ne]
    have hb1 : (b * β⁻¹) ^ N = 1 := by
      rw [mul_pow, inv_pow, hab.2, hβ, mul_inv_cancel₀ hμ₂_ne]
    obtain ⟨θ, hθ, haθ⟩ := hζ₁.eq_pow_of_pow_eq_one ha1
    obtain ⟨φ, hφ, hbφ⟩ := hζ₂.eq_pow_of_pow_eq_one hb1
    refine ⟨(⟨θ, hθ⟩, ⟨φ, hφ⟩), Subtype.ext (Prod.ext ?_ ?_)⟩
    · calc γ * ζ₁ ^ θ = γ * (a * γ⁻¹) := by rw [haθ]
        _ = a * (γ * γ⁻¹) := by ring
        _ = a := by rw [mul_inv_cancel₀ hγ_ne, mul_one]
    · calc β * ζ₂ ^ φ = β * (b * β⁻¹) := by rw [hbφ]
        _ = b * (β * β⁻¹) := by ring
        _ = b := by rw [mul_inv_cancel₀ hβ_ne, mul_one]

/-- Remark 3 (lines 686–688): bijection between `codeSpectralNullSet γ β ζ₁ ζ₂ C` and
`commonZeroSet E (μ₁ : F) (μ₂ : F) C`. -/
noncomputable def codeSpectralNullSetEquivCommonZeroSet {F E : Type*} [Field F] [Field E]
    [Algebra F E] {M N : ℕ} [NeZero M] [NeZero N] {μ₁ μ₂ : Fˣ} (γ β ζ₁ ζ₂ : E)
    (hγ : γ ^ M = algebraMap F E (μ₁ : F)) (hβ : β ^ N = algebraMap F E (μ₂ : F))
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (C : TwoDimLinearCode F M N) :
    codeSpectralNullSet γ β ζ₁ ζ₂ C ≃ commonZeroSet E (μ₁ : F) (μ₂ : F) C := by
  let e := commonRootGridEquiv γ β ζ₁ ζ₂ hγ hβ hζ₁ hζ₂
  refine Equiv.ofBijective
    (fun p ↦ ⟨(γ * ζ₁ ^ (p.1.1 : ℕ), β * ζ₂ ^ (p.1.2 : ℕ)),
      (mem_codeSpectralNullSet_iff_mem_commonZeroSet hγ hβ hζ₁.pow_eq_one hζ₂.pow_eq_one C
        p.1.1 p.1.2).mp p.2⟩)
    ⟨?_, ?_⟩
  · intro p q hpq
    have hval : (γ * ζ₁ ^ (p.1.1 : ℕ), β * ζ₂ ^ (p.1.2 : ℕ)) =
        (γ * ζ₁ ^ (q.1.1 : ℕ), β * ζ₂ ^ (q.1.2 : ℕ)) := congrArg Subtype.val hpq
    have he : e p.1 = e q.1 := Subtype.ext hval
    exact Subtype.ext (e.injective he)
  · rintro ⟨ab, hab⟩
    have hgrid : ab ∈ commonRootGrid E M N (μ₁ : F) (μ₂ : F) :=
      mem_commonRootGrid_iff.mpr (mem_commonZeroSet_iff.mp hab).1
    obtain ⟨⟨θ, φ⟩, hθφ⟩ := e.surjective ⟨ab, hgrid⟩
    have heq : (γ * ζ₁ ^ (θ : ℕ), β * ζ₂ ^ (φ : ℕ)) = ab :=
      congrArg Subtype.val hθφ
    have hmem : (θ, φ) ∈ codeSpectralNullSet γ β ζ₁ ζ₂ C :=
      (mem_codeSpectralNullSet_iff_mem_commonZeroSet hγ hβ hζ₁.pow_eq_one hζ₂.pow_eq_one C θ φ).mpr
        (heq ▸ hab)
    exact ⟨⟨(θ, φ), hmem⟩, Subtype.ext heq⟩

@[simp, grind =]
theorem codeSpectralNullSetEquivCommonZeroSet_apply {F E : Type*} [Field F] [Field E]
    [Algebra F E] {M N : ℕ} [NeZero M] [NeZero N] {μ₁ μ₂ : Fˣ} {γ β ζ₁ ζ₂ : E}
    {hγ : γ ^ M = algebraMap F E (μ₁ : F)} {hβ : β ^ N = algebraMap F E (μ₂ : F)}
    {hζ₁ : IsPrimitiveRoot ζ₁ M} {hζ₂ : IsPrimitiveRoot ζ₂ N}
    (C : TwoDimLinearCode F M N) (p : codeSpectralNullSet γ β ζ₁ ζ₂ C) :
    (codeSpectralNullSetEquivCommonZeroSet γ β ζ₁ ζ₂ hγ hβ hζ₁ hζ₂ C p : E × E) =
      (γ * ζ₁ ^ (p.1.1 : ℕ), β * ζ₂ ^ (p.1.2 : ℕ)) := by
  rfl

/-- Remark 3 (lines 686–688): the cardinality of the spectral null set equals `|V_c|`. -/
theorem card_codeSpectralNullSet_eq_card_commonZeroSet {F E : Type*} [Field F] [Field E]
    [Algebra F E] {M N : ℕ} [NeZero M] [NeZero N] {μ₁ μ₂ : Fˣ} (γ β ζ₁ ζ₂ : E)
    (hγ : γ ^ M = algebraMap F E (μ₁ : F)) (hβ : β ^ N = algebraMap F E (μ₂ : F))
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (C : TwoDimLinearCode F M N) :
    Nat.card (codeSpectralNullSet γ β ζ₁ ζ₂ C) =
      Nat.card (commonZeroSet E (μ₁ : F) (μ₂ : F) C) :=
  Nat.card_congr (codeSpectralNullSetEquivCommonZeroSet γ β ζ₁ ζ₂ hγ hβ hζ₁ hζ₂ C)

end SpectralNulls

/-! ### Theorem 9, Dimension Formula, Low-Weight Vanishing, and Singleton Bound -/

section Theorem9AndSingleton

private lemma ne_zero_cast_of_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    {L : ℕ} (hL : (L : F) ≠ 0) : (L : E) ≠ 0 := by
  intro h
  apply hL
  apply (algebraMap F E).injective
  simpa using h

private lemma ne_zero_of_pow_eq_unit {F E : Type*} [Field F] [Field E] [Algebra F E]
    {L : ℕ} [NeZero L] {μ : Fˣ} {γ : E} (hγ : γ ^ L = algebraMap F E (μ : F)) :
    γ ≠ 0 := by
  intro h
  have h0 : algebraMap F E (μ : F) = 0 := by rw [← hγ, h, zero_pow (NeZero.ne L)]
  exact μ.ne_zero ((algebraMap F E).injective (h0.trans (map_zero _).symm))

private def freqVanishingSubmodule {F E : Type*} [Field F] [Field E] [Algebra F E] {M N : ℕ}
    (γ β ζ₁ ζ₂ : E) (C : TwoDimLinearCode F M N) :
    Submodule E (Matrix (Fin M) (Fin N) E) where
  carrier := {D | ∀ p ∈ codeSpectralNullSet γ β ζ₁ ζ₂ C, D p.1 p.2 = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb p hp := by
    rw [Matrix.add_apply, ha p hp, hb p hp, add_zero]
  smul_mem' r a ha p hp := by
    rw [Matrix.smul_apply, smul_eq_mul, ha p hp, mul_zero]

private noncomputable def freqVanishingEquiv {F E : Type*} [Field F] [Field E] [Algebra F E]
    {M N : ℕ} (γ β ζ₁ ζ₂ : E) (C : TwoDimLinearCode F M N) :
    freqVanishingSubmodule γ β ζ₁ ζ₂ C ≃ₗ[E]
      ({p : Fin M × Fin N // p ∉ codeSpectralNullSet γ β ζ₁ ζ₂ C} → E) where
  toFun D p := D.1 p.1.1 p.1.2
  invFun f := by
    classical
    refine ⟨Matrix.of fun θ φ ↦
      if h : (θ, φ) ∈ codeSpectralNullSet γ β ζ₁ ζ₂ C then 0 else f ⟨(θ, φ), h⟩, ?_⟩
    rintro ⟨θ, φ⟩ hp
    rw [Matrix.of_apply]
    split_ifs with h1
    · rfl
    · exact absurd hp h1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv D := by
    classical
    ext θ φ
    dsimp only [Matrix.of_apply]
    by_cases h : (θ, φ) ∈ codeSpectralNullSet γ β ζ₁ ζ₂ C
    · split_ifs
      exact (D.2 (θ, φ) h).symm
    · split_ifs
      rfl
  right_inv f := by
    classical
    ext ⟨⟨θ, φ⟩, h⟩
    dsimp only [Matrix.of_apply]
    split_ifs
    rfl

private lemma finrank_freqVanishingSubmodule {F E : Type*} [Field F] [Field E] [Algebra F E]
    {M N : ℕ} (γ β ζ₁ ζ₂ : E) (C : TwoDimLinearCode F M N) :
    Module.finrank E (freqVanishingSubmodule γ β ζ₁ ζ₂ C) =
      M * N - Nat.card (codeSpectralNullSet γ β ζ₁ ζ₂ C) := by
  classical
  rw [(freqVanishingEquiv γ β ζ₁ ζ₂ C).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.card_eq_fintype_card]

private def entryMulLinear {E : Type*} [CommSemiring E] {M N : ℕ}
    (D : Matrix (Fin M) (Fin N) E) :
    Matrix (Fin M) (Fin N) E →ₗ[E] Matrix (Fin M) (Fin N) E where
  toFun X := Matrix.of fun θ φ ↦ D θ φ * X θ φ
  map_add' X Y := by ext θ φ; simp [mul_add]
  map_smul' r X := by ext θ φ; simp; ring

private lemma span_ffft2D_eq_freqVanishingSubmodule {F E : Type*} [Field F] [Field E]
    [Algebra F E] {M N : ℕ} [NeZero M] [NeZero N] {μ₁ μ₂ : Fˣ} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ^ M = algebraMap F E (μ₁ : F)) (hβ : β ^ N = algebraMap F E (μ₂ : F))
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : F) ≠ 0) (hN : (N : F) ≠ 0)
    {C : TwoDimLinearCode F M N} (hC : IsConstacyclicCode2D μ₁ μ₂ C) :
    Submodule.span E ((ffft2D γ β ζ₁ ζ₂) '' (C : Set (Matrix (Fin M) (Fin N) F))) =
      freqVanishingSubmodule γ β ζ₁ ζ₂ C := by
  let J := Submodule.span E ((ffft2D γ β ζ₁ ζ₂) '' (C : Set (Matrix (Fin M) (Fin N) F)))
  have hJ_le : J ≤ freqVanishingSubmodule γ β ζ₁ ζ₂ C := by
    refine Submodule.span_le.mpr ?_
    rintro D ⟨c, hc, rfl⟩ p hp
    exact (mem_codeSpectralNullSet_iff.mp hp) c hc
  refine le_antisymm hJ_le ?_
  have hC1 : IsColConstacyclicCode μ₁ C := (isConstacyclicCode2D_iff.mp hC).1
  have hC2 : IsRowConstacyclicCode μ₂ C := (isConstacyclicCode2D_iff.mp hC).2
  let D₁ : Matrix (Fin M) (Fin N) E := Matrix.of fun θ _ ↦ γ * ζ₁ ^ (θ : ℕ)
  let D₂ : Matrix (Fin M) (Fin N) E := Matrix.of fun _ φ ↦ β * ζ₂ ^ (φ : ℕ)
  have hD₁_mem : ∀ X ∈ J, entryMulLinear D₁ X ∈ J := by
    intro X hX
    have hmap : J.map (entryMulLinear D₁) ≤ J := by
      rw [Submodule.map_span_le]
      rintro _ ⟨c, hc, rfl⟩
      refine Submodule.subset_span
        ⟨colConstacyclicShift F M N μ₁ c, (isColConstacyclicCode_iff.mp hC1) c hc, ?_⟩
      ext θ φ
      simp only [entryMulLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, D₁]
      exact ffft2D_colConstacyclicShift (β := β) (ζ₂ := ζ₂) hγ hζ₁.pow_eq_one c θ φ
    exact hmap (Submodule.mem_map_of_mem hX)
  have hD₂_mem : ∀ X ∈ J, entryMulLinear D₂ X ∈ J := by
    intro X hX
    have hmap : J.map (entryMulLinear D₂) ≤ J := by
      rw [Submodule.map_span_le]
      rintro _ ⟨c, hc, rfl⟩
      refine Submodule.subset_span
        ⟨rowConstacyclicShift F M N μ₂ c, (isRowConstacyclicCode_iff.mp hC2) c hc, ?_⟩
      ext θ φ
      simp only [entryMulLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, D₂]
      exact ffft2D_rowConstacyclicShift (γ := γ) (ζ₁ := ζ₁) hβ hζ₂.pow_eq_one c θ φ
    exact hmap (Submodule.mem_map_of_mem hX)
  have hpow_mem : ∀ (i j : ℕ) (X : Matrix (Fin M) (Fin N) E), X ∈ J →
      Matrix.of (fun (θ : Fin M) (φ : Fin N) ↦
        (γ * ζ₁ ^ (θ : ℕ)) ^ i * (β * ζ₂ ^ (φ : ℕ)) ^ j * X θ φ) ∈ J := by
    intro i
    induction i with
    | zero =>
      intro j
      induction j with
      | zero =>
        intro X hX
        have hEq : Matrix.of (fun (θ : Fin M) (φ : Fin N) ↦
            (γ * ζ₁ ^ (θ : ℕ)) ^ 0 * (β * ζ₂ ^ (φ : ℕ)) ^ 0 * X θ φ) = X := by
          ext θ φ; simp
        rwa [hEq]
      | succ j ih =>
        intro X hX
        have h1 : Matrix.of (fun (θ : Fin M) (φ : Fin N) ↦
            (γ * ζ₁ ^ (θ : ℕ)) ^ 0 * (β * ζ₂ ^ (φ : ℕ)) ^ (j + 1) * X θ φ) =
            entryMulLinear D₂ (Matrix.of fun (θ : Fin M) (φ : Fin N) ↦
              (γ * ζ₁ ^ (θ : ℕ)) ^ 0 * (β * ζ₂ ^ (φ : ℕ)) ^ j * X θ φ) := by
          ext θ φ
          simp only [Matrix.of_apply, entryMulLinear, LinearMap.coe_mk, AddHom.coe_mk, D₂,
            pow_succ]
          ring
        rw [h1]
        exact hD₂_mem _ (ih X hX)
    | succ i ih =>
      intro j X hX
      have h1 : Matrix.of (fun (θ : Fin M) (φ : Fin N) ↦
          (γ * ζ₁ ^ (θ : ℕ)) ^ (i + 1) * (β * ζ₂ ^ (φ : ℕ)) ^ j * X θ φ) =
          entryMulLinear D₁ (Matrix.of fun (θ : Fin M) (φ : Fin N) ↦
            (γ * ζ₁ ^ (θ : ℕ)) ^ i * (β * ζ₂ ^ (φ : ℕ)) ^ j * X θ φ) := by
        ext θ φ
        simp only [Matrix.of_apply, entryMulLinear, LinearMap.coe_mk, AddHom.coe_mk, D₁, pow_succ]
        ring
      rw [h1]
      exact hD₁_mem _ (ih j X hX)
  have hME := ne_zero_cast_of_ne_zero (E := E) hM
  have hNE := ne_zero_cast_of_ne_zero (E := E) hN
  have hγ_ne := ne_zero_of_pow_eq_unit hγ
  have hβ_ne := ne_zero_of_pow_eq_unit hβ
  have hA_mem : ∀ (A X : Matrix (Fin M) (Fin N) E), X ∈ J →
      Matrix.of (fun θ φ ↦ A θ φ * X θ φ) ∈ J := by
    intro A X hX
    let a := iffft2D γ β ζ₁ ζ₂ A
    have hA : A = ffft2D γ β ζ₁ ζ₂ a := (ffft2D_iffft2D hγ_ne hβ_ne hζ₁ hζ₂ hME hNE A).symm
    have hdecomp : Matrix.of (fun θ φ ↦ A θ φ * X θ φ) =
        ∑ i : Fin M, ∑ j : Fin N, a i j • Matrix.of (fun (θ : Fin M) (φ : Fin N) ↦
          (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) * (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) * X θ φ) := by
      ext θ φ
      simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hA, ffft2D_apply]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (hpow_mem _ _ X hX)
  have hsingle : ∀ θ φ, (θ, φ) ∉ codeSpectralNullSet γ β ζ₁ ζ₂ C →
      Matrix.single θ φ (1 : E) ∈ J := by
    intro θ φ hp
    rw [mem_codeSpectralNullSet_iff] at hp
    push Not at hp
    obtain ⟨c, hc, hne⟩ := hp
    let X := ffft2D γ β ζ₁ ζ₂ c
    have hX : X ∈ J := Submodule.subset_span ⟨c, hc, rfl⟩
    have hAX : Matrix.of (fun θ' φ' ↦ Matrix.single θ φ (X θ φ)⁻¹ θ' φ' * X θ' φ') =
        Matrix.single θ φ (1 : E) := by
      ext θ' φ'
      simp only [Matrix.of_apply, Matrix.single_apply]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        exact inv_mul_cancel₀ hne
      · simp
    rw [← hAX]
    exact hA_mem _ _ hX
  intro D hD
  classical
  have hDsum : D = ∑ p : Fin M × Fin N,
      if p ∈ codeSpectralNullSet γ β ζ₁ ζ₂ C then 0
      else D p.1 p.2 • Matrix.single p.1 p.2 (1 : E) := by
    ext θ φ
    simp only [Matrix.sum_apply]
    rw [Finset.sum_eq_single (θ, φ)]
    · split_ifs with h
      · exact hD (θ, φ) h
      · simp
    · intro p _ hp
      split_ifs
      · rfl
      · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
        split_ifs with h1
        · exact absurd (Prod.ext h1.1 h1.2) hp
        · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hDsum]
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  split_ifs with hp
  · exact J.zero_mem
  · exact J.smul_mem _ (hsingle p.1 p.2 hp)

private lemma finrank_span_ffft2D {F E : Type*} [Field F] [Field E] [Algebra F E]
    {M N : ℕ} {γ β ζ₁ ζ₂ : E} (hγ : γ ≠ 0) (hβ : β ≠ 0)
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : E) ≠ 0) (hN : (N : E) ≠ 0) (C : TwoDimLinearCode F M N) :
    Module.finrank E
        (Submodule.span E ((ffft2D γ β ζ₁ ζ₂) '' (C : Set (Matrix (Fin M) (Fin N) F)))) =
      Module.finrank F C := by
  obtain ⟨K, hCK⟩ := Submodule.exists_isCompl C
  let bC := Module.finBasis F C
  let bK := Module.finBasis F K
  let v : Fin (Module.finrank F C) ⊕ Fin (Module.finrank F K) → Matrix (Fin M) (Fin N) F :=
    Sum.elim (fun i ↦ (bC i : Matrix (Fin M) (Fin N) F))
      (fun j ↦ (bK j : Matrix (Fin M) (Fin N) F))
  have hv_span : ⊤ ≤ Submodule.span F (Set.range v) := by
    intro m _
    have hm : m ∈ C ⊔ K := hCK.codisjoint.eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hm with ⟨c, hc, k, hk, rfl⟩
    refine Submodule.add_mem _ ?_ ?_
    · have hc' : (⟨c, hc⟩ : C) ∈ Submodule.span F (Set.range bC) := bC.mem_span ⟨c, hc⟩
      have hmap := Submodule.apply_mem_span_image_of_mem_span C.subtype hc'
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨i, ⟨i', rfl⟩, rfl⟩
      exact ⟨Sum.inl i', rfl⟩
    · have hk' : (⟨k, hk⟩ : K) ∈ Submodule.span F (Set.range bK) := bK.mem_span ⟨k, hk⟩
      have hmap := Submodule.apply_mem_span_image_of_mem_span K.subtype hk'
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨j, ⟨j', rfl⟩, rfl⟩
      exact ⟨Sum.inr j', rfl⟩
  let w : Fin (Module.finrank F C) ⊕ Fin (Module.finrank F K) → Matrix (Fin M) (Fin N) E :=
    fun t ↦ (v t).map (algebraMap F E)
  let mapMat : Matrix (Fin M) (Fin N) F →ₗ[F] Matrix (Fin M) (Fin N) E :=
    { toFun := fun m ↦ m.map (algebraMap F E)
      map_add' := fun _ _ ↦ by ext i j; simp
      map_smul' := fun r m ↦ by ext i j; simp [Algebra.smul_def] }
  have hw_span : ⊤ ≤ Submodule.span E (Set.range w) := by
    intro A _
    have hA : A = ∑ i : Fin M, ∑ j : Fin N,
        A i j • mapMat (Matrix.single i j (1 : F)) := by
      ext i' j'
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mapMat, LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.map_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single i']
      · rw [Finset.sum_eq_single j']
        · simp
        · intro j _ hj
          simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hA]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    have hmem : Matrix.single i j (1 : F) ∈ Submodule.span F (Set.range v) := hv_span trivial
    refine Submodule.span_induction (p := fun m _ ↦ mapMat m ∈ Submodule.span E (Set.range w))
      ?_ ?_ ?_ ?_ hmem
    · rintro m ⟨t, rfl⟩
      exact Submodule.subset_span ⟨t, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      have hsmul : mapMat (r • x) = algebraMap F E r • mapMat x := by
        ext a b; simp [mapMat, Algebra.smul_def]
      rw [hsmul]
      exact Submodule.smul_mem _ _ hx
  have hcard : Fintype.card (Fin (Module.finrank F C) ⊕ Fin (Module.finrank F K)) =
      Module.finrank E (Matrix (Fin M) (Fin N) E) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Submodule.finrank_add_eq_of_isCompl hCK,
      (matrixFlattenLinearEquiv F M N).finrank_eq, (matrixFlattenLinearEquiv E M N).finrank_eq,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
  have hw_indep : LinearIndependent E w :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hw_span hcard
  let e := ffft2DLinearEquiv γ β ζ₁ ζ₂ hγ hβ hζ₁ hζ₂ hM hN
  have he_map : ∀ c : Matrix (Fin M) (Fin N) F,
      e (c.map (algebraMap F E)) = ffft2D γ β ζ₁ ζ₂ c := by
    intro c
    ext θ φ
    simp [e, ffft2D_apply]
  let u : Fin (Module.finrank F C) → Matrix (Fin M) (Fin N) E :=
    fun i ↦ ffft2D γ β ζ₁ ζ₂ (bC i : Matrix (Fin M) (Fin N) F)
  have hu_indep : LinearIndependent E u := by
    have hsub : LinearIndependent E (w ∘ Sum.inl) := hw_indep.comp Sum.inl Sum.inl_injective
    have hu_eq : u = e.toLinearMap ∘ (w ∘ Sum.inl) := by
      ext i θ φ
      exact (congrArg (fun m : Matrix (Fin M) (Fin N) E ↦ m θ φ)
        (he_map (bC i : Matrix (Fin M) (Fin N) F))).symm
    rw [hu_eq]
    exact hsub.map' e.toLinearMap e.ker
  have hu_span : Submodule.span E (Set.range u) =
      Submodule.span E ((ffft2D γ β ζ₁ ζ₂) '' (C : Set (Matrix (Fin M) (Fin N) F))) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨(bC i : Matrix (Fin M) (Fin N) F), (bC i).2, rfl⟩
    · rintro _ ⟨c, hc, rfl⟩
      have hc' : (⟨c, hc⟩ : C) ∈ Submodule.span F (Set.range bC) := bC.mem_span ⟨c, hc⟩
      have hlin : c ∈ Submodule.span F (Set.range (fun i ↦ (bC i : Matrix (Fin M) (Fin N) F))) := by
        have hmap := Submodule.apply_mem_span_image_of_mem_span C.subtype hc'
        rw [← Set.range_comp] at hmap
        exact hmap
      refine Submodule.span_induction
        (p := fun m _ ↦ ffft2D γ β ζ₁ ζ₂ m ∈ Submodule.span E (Set.range u))
        ?_ ?_ ?_ ?_ hlin
      · rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, rfl⟩
      · rw [ffft2D_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        rw [ffft2D_add]
        exact Submodule.add_mem _ hx hy
      · intro r x _ hx
        have hsmul : ffft2D γ β ζ₁ ζ₂ (r • x) = algebraMap F E r • ffft2D γ β ζ₁ ζ₂ x := by
          ext θ φ; simp [ffft2D_apply, Finset.mul_sum, mul_assoc]
        rw [hsmul]
        exact Submodule.smul_mem _ _ hx
  rw [← hu_span, finrank_span_eq_card hu_indep, Fintype.card_fin]

/-- Theorem 9 (`\label{thm2Dconsta}`, line 869): for a 2-D `(μ₁, μ₂)`-constacyclic code `C`, an
array `h` lies in `C` iff `evalArray h a b = 0` for all `(a, b) ∈ commonZeroSet E μ₁ μ₂ C`. -/
theorem mem_constacyclicCode2D_iff_forall_commonZeroSet {F E : Type*} [Field F] [Field E]
    [Algebra F E] {M N : ℕ} [NeZero M] [NeZero N] {μ₁ μ₂ : Fˣ} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ^ M = algebraMap F E (μ₁ : F)) (hβ : β ^ N = algebraMap F E (μ₂ : F))
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : F) ≠ 0) (hN : (N : F) ≠ 0)
    {C : TwoDimLinearCode F M N} (hC : IsConstacyclicCode2D μ₁ μ₂ C)
    (h : Matrix (Fin M) (Fin N) F) :
    h ∈ C ↔ ∀ p ∈ commonZeroSet E (μ₁ : F) (μ₂ : F) C, evalArray h p.1 p.2 = 0 := by
  let C' : TwoDimLinearCode F M N :=
    { carrier := {m | ∀ p ∈ commonZeroSet E (μ₁ : F) (μ₂ : F) C, evalArray m p.1 p.2 = 0}
      zero_mem' := fun _ _ ↦ evalArray_zero _ _
      add_mem' := fun ha hb p hp ↦ by rw [evalArray_add, ha p hp, hb p hp, add_zero]
      smul_mem' := fun r a ha p hp ↦ by rw [evalArray_smul, ha p hp, mul_zero] }
  have hC_le : C ≤ C' := fun c hc p hp ↦ (mem_commonZeroSet_iff.mp hp).2 c hc
  have hME := ne_zero_cast_of_ne_zero (E := E) hM
  have hNE := ne_zero_cast_of_ne_zero (E := E) hN
  have hγ_ne := ne_zero_of_pow_eq_unit hγ
  have hβ_ne := ne_zero_of_pow_eq_unit hβ
  have hJ_eq := span_ffft2D_eq_freqVanishingSubmodule hγ hβ hζ₁ hζ₂ hM hN hC
  have hJ'_le : Submodule.span E ((ffft2D γ β ζ₁ ζ₂) '' (C' : Set (Matrix (Fin M) (Fin N) F))) ≤
      freqVanishingSubmodule γ β ζ₁ ζ₂ C := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨m, hm, rfl⟩ ⟨θ, φ⟩ hp
    rw [← evalArray_eq_ffft2D]
    exact hm _ ((mem_codeSpectralNullSet_iff_mem_commonZeroSet hγ hβ hζ₁.pow_eq_one
      hζ₂.pow_eq_one C θ φ).mp hp)
  have hfin_le : Module.finrank F C' ≤ Module.finrank F C := by
    rw [← finrank_span_ffft2D hγ_ne hβ_ne hζ₁ hζ₂ hME hNE C',
      ← finrank_span_ffft2D hγ_ne hβ_ne hζ₁ hζ₂ hME hNE C, hJ_eq]
    exact Submodule.finrank_mono hJ'_le
  have hCC' : C = C' := Submodule.eq_of_le_of_finrank_eq hC_le
    (le_antisymm (Submodule.finrank_mono hC_le) hfin_le)
  change h ∈ C ↔ h ∈ C'
  rw [hCC']

/-- Dimension formula (line 957): `Module.finrank F C = M * N - Nat.card (commonZeroSet ...)`. -/
theorem finrank_constacyclicCode2D {F E : Type*} [Field F] [Field E] [Algebra F E]
    {M N : ℕ} [NeZero M] [NeZero N] {μ₁ μ₂ : Fˣ} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ^ M = algebraMap F E (μ₁ : F)) (hβ : β ^ N = algebraMap F E (μ₂ : F))
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : F) ≠ 0) (hN : (N : F) ≠ 0)
    {C : TwoDimLinearCode F M N} (hC : IsConstacyclicCode2D μ₁ μ₂ C) :
    Module.finrank F C = M * N - Nat.card (commonZeroSet E (μ₁ : F) (μ₂ : F) C) := by
  have hME := ne_zero_cast_of_ne_zero (E := E) hM
  have hNE := ne_zero_cast_of_ne_zero (E := E) hN
  have hγ_ne := ne_zero_of_pow_eq_unit hγ
  have hβ_ne := ne_zero_of_pow_eq_unit hβ
  rw [← finrank_span_ffft2D hγ_ne hβ_ne hζ₁ hζ₂ hME hNE C,
    span_ffft2D_eq_freqVanishingSubmodule hγ hβ hζ₁ hζ₂ hM hN hC,
    finrank_freqVanishingSubmodule,
    card_codeSpectralNullSet_eq_card_commonZeroSet γ β ζ₁ ζ₂ hγ hβ hζ₁ hζ₂ C]

/-- Extension support vanishing lemma: any `w` over `E` vanishing on `commonZeroSet` whose nonzero
support lies in `S` with `S.card < minDist2D C` must vanish identically. -/
theorem eq_zero_of_evalArray_eq_zero_on_commonZeroSet_of_card_lt_minDist {F E : Type*}
    [Field F] [DecidableEq F] [Field E] [Algebra F E] {M N : ℕ} [NeZero M] [NeZero N]
    {μ₁ μ₂ : Fˣ} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ^ M = algebraMap F E (μ₁ : F)) (hβ : β ^ N = algebraMap F E (μ₂ : F))
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : F) ≠ 0) (hN : (N : F) ≠ 0)
    {C : TwoDimLinearCode F M N} (hC : IsConstacyclicCode2D μ₁ μ₂ C)
    (w : Matrix (Fin M) (Fin N) E)
    (hw_zero : ∀ p ∈ commonZeroSet E (μ₁ : F) (μ₂ : F) C, evalArray w p.1 p.2 = 0)
    (S : Finset (Fin M × Fin N)) (hw_supp : ∀ q : Fin M × Fin N, w q.1 q.2 ≠ 0 → q ∈ S)
    (hS : S.card < minDist2D C) :
    w = 0 := by
  have hME := ne_zero_cast_of_ne_zero (E := E) hM
  have hNE := ne_zero_cast_of_ne_zero (E := E) hN
  have hγ_ne := ne_zero_of_pow_eq_unit hγ
  have hβ_ne := ne_zero_of_pow_eq_unit hβ
  have hW_null : ffft2D γ β ζ₁ ζ₂ w ∈ freqVanishingSubmodule γ β ζ₁ ζ₂ C := by
    intro ⟨θ, φ⟩ hp
    rw [← evalArray_eq_ffft2D]
    exact hw_zero _ ((mem_codeSpectralNullSet_iff_mem_commonZeroSet hγ hβ hζ₁.pow_eq_one
      hζ₂.pow_eq_one C θ φ).mp hp)
  rw [← span_ffft2D_eq_freqVanishingSubmodule hγ hβ hζ₁ hζ₂ hM hN hC] at hW_null
  let e := ffft2DLinearEquiv γ β ζ₁ ζ₂ hγ_ne hβ_ne hζ₁ hζ₂ hME hNE
  have he_map : ∀ c : Matrix (Fin M) (Fin N) F,
      e (c.map (algebraMap F E)) = ffft2D γ β ζ₁ ζ₂ c := by
    intro c; ext θ φ; simp [e, ffft2D_apply]
  have hw_span : w ∈ Submodule.span E
      ((fun c : Matrix (Fin M) (Fin N) F ↦ c.map (algebraMap F E)) ''
        (C : Set (Matrix (Fin M) (Fin N) F))) := by
    have hpre : e.symm (ffft2D γ β ζ₁ ζ₂ w) = w := by
      rw [ffft2DLinearEquiv_symm_apply]
      simpa using iffft2D_ffft2D hγ_ne hβ_ne hζ₁ hζ₂ hME hNE w
    rw [← hpre]
    have himg : Submodule.map e.symm.toLinearMap
        (Submodule.span E ((ffft2D γ β ζ₁ ζ₂) '' (C : Set (Matrix (Fin M) (Fin N) F)))) ≤
        Submodule.span E ((fun c : Matrix (Fin M) (Fin N) F ↦ c.map (algebraMap F E)) ''
          (C : Set (Matrix (Fin M) (Fin N) F))) := by
      rw [Submodule.map_span_le]
      rintro _ ⟨c, hc, rfl⟩
      refine Submodule.subset_span ⟨c, hc, ?_⟩
      exact (by rw [← he_map c, e.symm_apply_apply] :
        e.symm (ffft2D γ β ζ₁ ζ₂ c) = c.map (algebraMap F E)).symm
    exact himg (Submodule.mem_map_of_mem hW_null)
  let bC := Module.finBasis F C
  have hw_span_b : w ∈ Submodule.span E
      (Set.range fun k : Fin (Module.finrank F C) ↦
        (bC k : Matrix (Fin M) (Fin N) F).map (algebraMap F E)) := by
    refine Submodule.span_le.mpr ?_ hw_span
    rintro _ ⟨c, hc, rfl⟩
    have hc' : (⟨c, hc⟩ : C) ∈ Submodule.span F (Set.range bC) := bC.mem_span ⟨c, hc⟩
    have hlin : c ∈ Submodule.span F (Set.range (fun k ↦ (bC k : Matrix (Fin M) (Fin N) F))) := by
      have hmap := Submodule.apply_mem_span_image_of_mem_span C.subtype hc'
      rw [← Set.range_comp] at hmap
      exact hmap
    refine Submodule.span_induction
      (p := fun m _ ↦ m.map (algebraMap F E) ∈ Submodule.span E
        (Set.range fun k : Fin (Module.finrank F C) ↦
          (bC k : Matrix (Fin M) (Fin N) F).map (algebraMap F E)))
      ?_ ?_ ?_ ?_ hlin
    · rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨k, rfl⟩
    · have h0 : Matrix.map (0 : Matrix (Fin M) (Fin N) F) (algebraMap F E) = 0 := by
        ext i j; simp
      rw [h0]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      have hadd : (x + y).map (algebraMap F E) =
          x.map (algebraMap F E) + y.map (algebraMap F E) := by ext i j; simp
      rw [hadd]; exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      have hsmul : (r • x).map (algebraMap F E) =
          algebraMap F E r • x.map (algebraMap F E) := by ext i j; simp
      rw [hsmul]; exact Submodule.smul_mem _ _ hx
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hw_span_b
  let U : Submodule F E := Submodule.span F (Set.range α)
  have : FiniteDimensional F U := FiniteDimensional.span_of_finite F (Set.finite_range α)
  let u := Module.finBasis F U
  let coeff : Fin (Module.finrank F C) → Fin (Module.finrank F U) → F :=
    fun k l ↦ u.repr ⟨α k, Submodule.subset_span ⟨k, rfl⟩⟩ l
  have hα_eq : ∀ k, α k =
      ∑ l : Fin (Module.finrank F U), algebraMap F E (coeff k l) * (u l : E) := by
    intro k
    have h1 := congrArg Subtype.val (u.sum_repr ⟨α k, Submodule.subset_span ⟨k, rfl⟩⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul, Algebra.smul_def] at h1
    exact h1.symm
  let ccomp : Fin (Module.finrank F U) → Matrix (Fin M) (Fin N) F :=
    fun l ↦ ∑ k : Fin (Module.finrank F C), coeff k l • (bC k : Matrix (Fin M) (Fin N) F)
  have hc_mem : ∀ l, ccomp l ∈ C :=
    fun l ↦ Submodule.sum_mem _ fun k _ ↦ C.smul_mem _ (bC k).2
  have hw_decomp : ∀ i j,
      w i j = ∑ l : Fin (Module.finrank F U), algebraMap F E (ccomp l i j) * (u l : E) := by
    intro i j
    rw [← hα]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, hα_eq,
      Finset.sum_mul, ccomp, map_sum, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hu_indep : LinearIndependent F (fun l : Fin (Module.finrank F U) ↦ (u l : E)) :=
    u.linearIndependent.map' U.subtype U.ker_subtype
  have hc_supp : ∀ l, ∀ q : Fin M × Fin N, q ∉ S → ccomp l q.1 q.2 = 0 := by
    intro l ⟨i, j⟩ hq
    have hw0 : w i j = 0 := by
      by_contra hne
      exact hq (hw_supp (i, j) hne)
    rw [hw_decomp i j] at hw0
    have hlin : ∑ l' : Fin (Module.finrank F U), ccomp l' i j • (u l' : E) = 0 := by
      simpa [Algebra.smul_def] using hw0
    exact (Fintype.linearIndependent_iff.mp hu_indep (fun l' ↦ ccomp l' i j) hlin) l
  have hc_zero : ∀ l, ccomp l = 0 := by
    intro l
    by_contra hne
    have hflat_mem : matrixFlattenLinearEquiv F M N (ccomp l) ∈ twoDimCodeToLinearCode F M N C :=
      (mem_twoDimCodeToLinearCode_iff C (ccomp l)).mpr (hc_mem l)
    have hflat_ne : matrixFlattenLinearEquiv F M N (ccomp l) ≠ 0 := by
      intro h0
      apply hne
      ext i j
      simpa [matrixFlattenLinearEquiv_apply] using
        congrArg (fun v : Fin M × Fin N → F ↦ v (i, j)) h0
    have hle_min : minDist2D C ≤ hammingNorm (matrixFlattenLinearEquiv F M N (ccomp l)) := by
      rw [minDist2D_def]
      exact Set.hammingMinDist_le_hammingNorm (twoDimCodeToLinearCode F M N C).zero_mem
        hflat_mem hflat_ne
    have hle_S : hammingNorm (matrixFlattenLinearEquiv F M N (ccomp l)) ≤ S.card := by
      classical
      rw [hammingNorm]
      refine Finset.card_le_card fun q hq ↦ ?_
      rw [Finset.mem_filter] at hq
      by_contra hqS
      exact hq.2 (by simpa using hc_supp l q hqS)
    omega
  ext i j
  rw [hw_decomp i j]
  simp [hc_zero]

/-- Singleton bound Eq. `\eqref{Singlton}` (line 960): for a nontrivial 2-D `(μ₁, μ₂)`-constacyclic
code `C`, `minDist2D C ≤ Nat.card (commonZeroSet E (μ₁ : F) (μ₂ : F) C) + 1`. -/
theorem minDist2D_le_card_commonZeroSet_add_one {F E : Type*} [Field F] [DecidableEq F]
    [Field E] [Algebra F E] {M N : ℕ} [NeZero M] [NeZero N] {μ₁ μ₂ : Fˣ} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ^ M = algebraMap F E (μ₁ : F)) (hβ : β ^ N = algebraMap F E (μ₂ : F))
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : F) ≠ 0) (hN : (N : F) ≠ 0)
    {C : TwoDimLinearCode F M N} (hC : IsConstacyclicCode2D μ₁ μ₂ C) (hC_ne : C ≠ ⊥) :
    minDist2D C ≤ Nat.card (commonZeroSet E (μ₁ : F) (μ₂ : F) C) + 1 := by
  have hCodeNe : twoDimCodeToLinearCode F M N C ≠ ⊥ := by
    intro hbot
    apply hC_ne
    exact (twoDimCodeToLinearCode F M N).injective (hbot.trans (map_bot _).symm)
  have hsing := TauCeti.finrank_add_hammingMinDist_le_card_add_one hCodeNe
  let eC : C ≃ₗ[F] twoDimCodeToLinearCode F M N C :=
    { toFun := fun x ↦ ⟨matrixFlattenLinearEquiv F M N x.1,
        (mem_twoDimCodeToLinearCode_iff C x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨(matrixFlattenLinearEquiv F M N).symm y.1, by
        have hy := y.2
        rw [← (matrixFlattenLinearEquiv F M N).apply_symm_apply y.1] at hy
        exact (mem_twoDimCodeToLinearCode_iff C _).mp hy⟩
      map_add' := fun _ _ ↦ by ext p; simp
      map_smul' := fun _ _ ↦ by ext p; simp
      left_inv := fun x ↦ by ext i j; simp
      right_inv := fun y ↦ by ext p; simp }
  have hfin_eq : Module.finrank F (twoDimCodeToLinearCode F M N C) = Module.finrank F C :=
    eC.symm.finrank_eq
  rw [hfin_eq, ← minDist2D_def, finrank_constacyclicCode2D hγ hβ hζ₁ hζ₂ hM hN hC,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsing
  omega

/-- Line 962: a nontrivial 2-D `(μ₁, μ₂)`-constacyclic code `C` is a 2-D maximum distance separable
(MDS) code if its minimum Hamming distance attains the Singleton bound `|V_c| + 1`. -/
def IsMDS2D {F : Type*} [Field F] [DecidableEq F] (E : Type*) [CommSemiring E] [Algebra F E]
    {M N : ℕ} (μ₁ μ₂ : F) (C : TwoDimLinearCode F M N) : Prop :=
  C ≠ ⊥ ∧ minDist2D C = Nat.card (commonZeroSet E μ₁ μ₂ C) + 1

@[simp, grind =]
theorem isMDS2D_iff {F E : Type*} [Field F] [DecidableEq F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} {μ₁ μ₂ : F} {C : TwoDimLinearCode F M N} :
    IsMDS2D E μ₁ μ₂ C ↔ C ≠ ⊥ ∧ minDist2D C = Nat.card (commonZeroSet E μ₁ μ₂ C) + 1 := by
  rfl

/-- Bridge to canonical `TauCeti.IsMDS`: for a 2-D `(μ₁, μ₂)`-constacyclic code `C`, `IsMDS2D`
holds if and only if its flattened linear code `twoDimCodeToLinearCode F M N C` is MDS
(`TauCeti.IsMDS`). -/
theorem isMDS2D_iff_isMDS {F E : Type*} [Field F] [DecidableEq F] [Field E] [Algebra F E]
    {M N : ℕ} [NeZero M] [NeZero N] {μ₁ μ₂ : Fˣ} {γ β ζ₁ ζ₂ : E}
    (hγ : γ ^ M = algebraMap F E (μ₁ : F)) (hβ : β ^ N = algebraMap F E (μ₂ : F))
    (hζ₁ : IsPrimitiveRoot ζ₁ M) (hζ₂ : IsPrimitiveRoot ζ₂ N)
    (hM : (M : F) ≠ 0) (hN : (N : F) ≠ 0)
    {C : TwoDimLinearCode F M N} (hC : IsConstacyclicCode2D μ₁ μ₂ C) :
    IsMDS2D E (μ₁ : F) (μ₂ : F) C ↔ TauCeti.IsMDS (twoDimCodeToLinearCode F M N C) := by
  have hfin_dim := finrank_constacyclicCode2D hγ hβ hζ₁ hζ₂ hM hN hC
  let eC : C ≃ₗ[F] twoDimCodeToLinearCode F M N C :=
    { toFun := fun x ↦ ⟨matrixFlattenLinearEquiv F M N x.1,
        (mem_twoDimCodeToLinearCode_iff C x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨(matrixFlattenLinearEquiv F M N).symm y.1, by
        have hy := y.2
        rw [← (matrixFlattenLinearEquiv F M N).apply_symm_apply y.1] at hy
        exact (mem_twoDimCodeToLinearCode_iff C _).mp hy⟩
      map_add' := fun _ _ ↦ by ext p; simp
      map_smul' := fun _ _ ↦ by ext p; simp
      left_inv := fun x ↦ by ext i j; simp
      right_inv := fun y ↦ by ext p; simp }
  have hfin_eq : Module.finrank F (twoDimCodeToLinearCode F M N C) = Module.finrank F C :=
    eC.symm.finrank_eq
  have hcard_le : Nat.card (commonZeroSet E (μ₁ : F) (μ₂ : F) C) ≤ M * N := by
    rw [← card_codeSpectralNullSet_eq_card_commonZeroSet γ β ζ₁ ζ₂ hγ hβ hζ₁ hζ₂ C]
    classical
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card (codeSpectralNullSet γ β ζ₁ ζ₂ C)
        ≤ Fintype.card (Fin M × Fin N) := Fintype.card_subtype_le _
      _ = M * N := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hbot : C ≠ ⊥ ↔ twoDimCodeToLinearCode F M N C ≠ ⊥ := by
    constructor
    · intro h hbot
      exact h ((twoDimCodeToLinearCode F M N).injective (hbot.trans (map_bot _).symm))
    · intro h hbot
      exact h (by rw [hbot, map_bot])
  rw [isMDS2D_iff, TauCeti.isMDS_def, hbot, hfin_eq, hfin_dim, ← minDist2D_def,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  refine and_congr_right fun _ ↦ ?_
  omega

end Theorem9AndSingleton

end Papers.arxiv_2505_06201
end
