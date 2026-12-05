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

public import PaperLib.InformationTheory.Coding.QuasiTwisted.Quotient
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Polynomial.Quotient
public import Papers.arxiv_2505_06201.TwoDimFFFT

import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Extension Degree Bounds, Quotient Algebra Isomorphisms, and 1-D FFFT Properties

This module formalizes Section 3 (`\label{section3}`, lines 322–390) and Lemma 4
(`\label{ExtLemma}`, lines 525–531) of `arXiv:2505.06201v1` using standard Lean axioms, including
counterexamples and sharp repairs for Lemma 4, Theorem 3, and Theorem 4.

## Main declarations

* `Papers.arxiv_2505_06201.extLemma1D`,
  `Papers.arxiv_2505_06201.extLemma1D_primitive_order_necessary`,
  `Papers.arxiv_2505_06201.extLemma_counterexample`,
  `Papers.arxiv_2505_06201.extLemma_of_dvd`, and
  `Papers.arxiv_2505_06201.extLemma_gcd`: Lemma 1, necessity of primitive order, and the
  counterexample and sharp repairs for Lemma 4.
* `Papers.arxiv_2505_06201.iffft1D_ffft1D_apply`,
  `Papers.arxiv_2505_06201.iffft1D_ffft1D`,
  `Papers.arxiv_2505_06201.ffft1D_iffft1D`,
  `Papers.arxiv_2505_06201.ffft1DLinearEquiv`, and
  `Papers.arxiv_2505_06201.ffft1D_injective`: Lemma 2 (1-D FFFT inversion and injectivity).
* `Papers.arxiv_2505_06201.X_pow_sub_C_eq_prod`,
  `Papers.arxiv_2505_06201.vecEquivConstacyclicPolyQuot`,
  `Papers.arxiv_2505_06201.constacyclicPolyQuotAlgEquiv`, and
  `Papers.arxiv_2505_06201.constacyclicPolyQuotAlgEquiv_comp_vecEquiv`: polynomial factorization
  and quotient algebra isomorphisms (Eqs. `\eqref{eq1}`–`\eqref{eq3}`).
* `Papers.arxiv_2505_06201.ffft1D_constacyclicShift` and
  `Papers.arxiv_2505_06201.ffft1D_entrywiseMul_iff`: 1-D constacyclic shift and convolution
  properties (Theorems 1 and 2).
* `Papers.arxiv_2505_06201.theorem3_zero_typo_counterexample`,
  `Papers.arxiv_2505_06201.theorem3_constacyclic_counterexample`,
  `Papers.arxiv_2505_06201.mem_range_algebraMap_iff_ffft1D_pow_card_cyclic`, and
  `Papers.arxiv_2505_06201.mem_range_algebraMap_iff_ffft1D_pow_card_constacyclic`: Theorem 3
  counterexamples and sharp repairs.
* `Papers.arxiv_2505_06201.theorem4_reversal_counterexample`,
  `Papers.arxiv_2505_06201.ffft1D_reverse`, and
  `Papers.arxiv_2505_06201.ffft1D_reverse_cyclic`: Theorem 4 counterexample and sharp repairs.

## Source correspondence

* Section 3, Lemma 1 (`\label{extLemma1D}`, lines 327–332), Eqs. `\eqref{eq1}`–`\eqref{eq3}`
  (lines 334–349), Lemma 2 (`\label{lemma1}`, lines 364–370), Theorems 1–4 (`\label{th3}`,
  lines 372–390).
* Section 4, Lemma 4 (`\label{ExtLemma}`, lines 525–531).

## Formalization notes

* Lemma 4 (`\label{ExtLemma}`, lines 525–531) omits the divisibility assumptions
  $r_1 \mid (q^t - 1)$ and $r_2 \mid (q^t - 1)$ (`extLemma_counterexample`, repaired in
  `extLemma_of_dvd` and `extLemma_gcd`).
* Theorem 3 (`\label{th3}`, lines 383–387) has both a typo ($a_i = 0$ for $a_i \in \mathbb{F}_q$)
  and relies on $\gamma \in \mathbb{F}_q$ (`theorem3_zero_typo_counterexample`,
  `theorem3_constacyclic_counterexample`, repaired in
  `mem_range_algebraMap_iff_ffft1D_pow_card_cyclic` and
  `mem_range_algebraMap_iff_ffft1D_pow_card_constacyclic`).
* Theorem 4 (lines 388–390) asserts $B_j = A_{n-1-j}$ for reversed words, which fails even for
  cyclic codes (`theorem4_reversal_counterexample`, repaired in `ffft1D_reverse` and
  `ffft1D_reverse_cyclic`).
-/

public section

namespace Papers.arxiv_2505_06201

/-! ### Lemma 1 & Lemma 4: Extension-Field Order Identities and Counterexample -/

section ExtensionDegreeBounds

/-- Lemma 1 (`\label{extLemma1D}`, lines 327–332): if `α` generates `Eˣ` (`IsPrimitiveRoot α
(|E| - 1)`), `γ = α ^ r₁` with `r₁ ∣ |E| - 1`, and `γ` is a primitive `M`-th root of `lam`
(`orderOf γ = M * orderOf lam`), then `r₁ * orderOf lam * M + 1 = |E|`. -/
theorem extLemma1D {E : Type*} [Field E] [Fintype E] {α γ lam : E} {r₁ M : ℕ}
    (hα : IsPrimitiveRoot α (Fintype.card E - 1))
    (hγ : γ = α ^ r₁) (hr₁ : r₁ ∣ Fintype.card E - 1)
    (hord : orderOf γ = M * orderOf lam) :
    r₁ * orderOf lam * M + 1 = Fintype.card E := by
  have hα_ord : orderOf α = Fintype.card E - 1 := hα.eq_orderOf.symm
  have hfin : IsOfFinOrder α := hα.isOfFinOrder (Nat.sub_ne_zero_of_lt Fintype.one_lt_card)
  have hγ_ord : orderOf γ = (Fintype.card E - 1) / r₁ := by
    rw [hγ, hfin.orderOf_pow α r₁, hα_ord, Nat.gcd_eq_right hr₁]
  have hmul : r₁ * (M * orderOf lam) = Fintype.card E - 1 := by
    rw [← hord, hγ_ord, Nat.mul_div_cancel' hr₁]
  have hmul' : r₁ * orderOf lam * M = Fintype.card E - 1 := by
    calc r₁ * orderOf lam * M = r₁ * (M * orderOf lam) := by ring
      _ = Fintype.card E - 1 := hmul
  have hpos : 1 ≤ Fintype.card E := Fintype.card_pos
  omega

/-- Necessity of primitive order in Lemma 1: replacing `orderOf γ = M * orderOf lam` with the
weaker condition `γ ^ M = lam` allows non-primitive roots such as `γ = 1` over `ZMod 3`, for
which `r₁ * orderOf lam * M + 1 ≠ |E|` even when `r₁ ∣ |E| - 1`. -/
theorem extLemma1D_primitive_order_necessary :
    ∃ (α γ lam : ZMod 3) (r₁ M : ℕ),
      IsPrimitiveRoot α (Fintype.card (ZMod 3) - 1) ∧
      γ = α ^ r₁ ∧
      r₁ ∣ Fintype.card (ZMod 3) - 1 ∧
      γ ^ M = lam ∧
      r₁ * orderOf lam * M + 1 ≠ Fintype.card (ZMod 3) := by
  refine ⟨2, 1, 1, 2, 2, ?_, by decide, by decide, by decide, ?_⟩
  · have h2 : IsPrimitiveRoot (-1 : ZMod 3) 2 := IsPrimitiveRoot.neg_one 3 (by decide)
    convert h2 using 1 <;> decide
  · simp

section GaloisField32Counterexample

/-- Local `Fintype` instance on `GaloisField 3 2` for `extLemma_counterexample`. -/
noncomputable local instance instFintypeGaloisFieldThreeTwo : Fintype (GaloisField 3 2) :=
  Fintype.ofFinite (GaloisField 3 2)

/-- Counterexample to Lemma 4 (`\label{ExtLemma}`, lines 525–531): over `E = GaloisField 3 2`
(`q = 3, t = 2, |E| = 9`) with `M = N = 4`, `lam₁ = lam₂ = 1`, and `γ = β = α ^ 6` (`r₁ = r₂ = 6 ≤
7`), both `γ` and `β` are primitive 4th roots of `1`, yet `r₁ * orderOf lam₁ * M + 1 = 25 ≠ 9`
because `6 ∤ 8`. -/
theorem extLemma_counterexample :
    ∃ (α γ β lam₁ lam₂ : GaloisField 3 2) (r₁ r₂ M N : ℕ),
      IsPrimitiveRoot α (Fintype.card (GaloisField 3 2) - 1) ∧
      r₁ ≤ Fintype.card (GaloisField 3 2) - 2 ∧
      r₂ ≤ Fintype.card (GaloisField 3 2) - 2 ∧
      γ = α ^ r₁ ∧
      β = α ^ r₂ ∧
      γ ^ M = lam₁ ∧
      β ^ N = lam₂ ∧
      orderOf γ = M * orderOf lam₁ ∧
      orderOf β = N * orderOf lam₂ ∧
      r₁ * orderOf lam₁ * M + 1 ≠ Fintype.card (GaloisField 3 2) := by
  have hcard : Fintype.card (GaloisField 3 2) = 9 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 (by decide)]
    norm_num
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField 3 2)ˣ)
  let α : GaloisField 3 2 := u
  have hα_ord : orderOf α = 8 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_units,
      GaloisField.card 3 2 (by decide)]
    norm_num
  have hα : IsPrimitiveRoot α (Fintype.card (GaloisField 3 2) - 1) := by
    rw [hcard]
    exact IsPrimitiveRoot.iff_orderOf.mpr hα_ord
  have hpow8 : α ^ 8 = 1 := by
    have h := hα.pow_eq_one
    rwa [hcard] at h
  have hpow4 : (α ^ 6) ^ 4 = (1 : GaloisField 3 2) := by
    calc (α ^ 6) ^ 4 = (α ^ 8) ^ 3 := by ring
      _ = 1 := by rw [hpow8, one_pow]
  have hord6 : orderOf (α ^ 6) = 4 * orderOf (1 : GaloisField 3 2) := by
    rw [orderOf_pow' α (by decide), hα_ord, orderOf_one]
    decide
  refine ⟨α, α ^ 6, α ^ 6, 1, 1, 6, 6, 4, 4, hα, ?_, ?_, rfl, rfl, hpow4, hpow4, hord6, hord6, ?_⟩
  · omega
  · omega
  · rw [orderOf_one, hcard]
    omega

end GaloisField32Counterexample

/-- Sharp repair of Lemma 4: adding `r₁ ∣ |E| - 1` and `r₂ ∣ |E| - 1`
yields both `r₁ * orderOf lam₁ * M + 1 = |E|` and `r₂ * orderOf lam₂ * N + 1 = |E|`. -/
theorem extLemma_of_dvd {E : Type*} [Field E] [Fintype E]
    {α γ β lam₁ lam₂ : E} {r₁ r₂ M N : ℕ}
    (hα : IsPrimitiveRoot α (Fintype.card E - 1))
    (hγ : γ = α ^ r₁) (hβ : β = α ^ r₂)
    (hr₁ : r₁ ∣ Fintype.card E - 1) (hr₂ : r₂ ∣ Fintype.card E - 1)
    (hord₁ : orderOf γ = M * orderOf lam₁) (hord₂ : orderOf β = N * orderOf lam₂) :
    r₁ * orderOf lam₁ * M + 1 = Fintype.card E ∧
      r₂ * orderOf lam₂ * N + 1 = Fintype.card E :=
  ⟨extLemma1D hα hγ hr₁ hord₁, extLemma1D hα hβ hr₂ hord₂⟩

/-- Unconditional GCD repair of Lemma 4: without assuming `rᵢ ∣ |E| - 1`,
the exponents satisfy `gcd(|E| - 1, r₁) * orderOf lam₁ * M + 1 = |E|` and
`gcd(|E| - 1, r₂) * orderOf lam₂ * N + 1 = |E|`. -/
theorem extLemma_gcd {E : Type*} [Field E] [Fintype E]
    {α γ β lam₁ lam₂ : E} {r₁ r₂ M N : ℕ}
    (hα : IsPrimitiveRoot α (Fintype.card E - 1))
    (hγ : γ = α ^ r₁) (hβ : β = α ^ r₂)
    (hord₁ : orderOf γ = M * orderOf lam₁) (hord₂ : orderOf β = N * orderOf lam₂) :
    Nat.gcd (Fintype.card E - 1) r₁ * orderOf lam₁ * M + 1 = Fintype.card E ∧
      Nat.gcd (Fintype.card E - 1) r₂ * orderOf lam₂ * N + 1 = Fintype.card E := by
  have hα_ord : orderOf α = Fintype.card E - 1 := hα.eq_orderOf.symm
  have hfin : IsOfFinOrder α := hα.isOfFinOrder (Nat.sub_ne_zero_of_lt Fintype.one_lt_card)
  have hpos : 1 ≤ Fintype.card E := Fintype.card_pos
  constructor
  · have hγ_ord : orderOf γ = (Fintype.card E - 1) / Nat.gcd (Fintype.card E - 1) r₁ := by
      rw [hγ, hfin.orderOf_pow α r₁, hα_ord]
    have hmul : Nat.gcd (Fintype.card E - 1) r₁ * (M * orderOf lam₁) = Fintype.card E - 1 := by
      rw [← hord₁, hγ_ord, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    have hmul' : Nat.gcd (Fintype.card E - 1) r₁ * orderOf lam₁ * M = Fintype.card E - 1 := by
      calc Nat.gcd (Fintype.card E - 1) r₁ * orderOf lam₁ * M
          = Nat.gcd (Fintype.card E - 1) r₁ * (M * orderOf lam₁) := by ring
        _ = Fintype.card E - 1 := hmul
    omega
  · have hβ_ord : orderOf β = (Fintype.card E - 1) / Nat.gcd (Fintype.card E - 1) r₂ := by
      rw [hβ, hfin.orderOf_pow α r₂, hα_ord]
    have hmul : Nat.gcd (Fintype.card E - 1) r₂ * (N * orderOf lam₂) = Fintype.card E - 1 := by
      rw [← hord₂, hβ_ord, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    have hmul' : Nat.gcd (Fintype.card E - 1) r₂ * orderOf lam₂ * N = Fintype.card E - 1 := by
      calc Nat.gcd (Fintype.card E - 1) r₂ * orderOf lam₂ * N
          = Nat.gcd (Fintype.card E - 1) r₂ * (N * orderOf lam₂) := by ring
        _ = Fintype.card E - 1 := hmul
    omega

end ExtensionDegreeBounds

/-! ### Lemma 2: 1-D FFFT Inversion, Linear Equivalence, and Injectivity -/

section OneDimInversion

private lemma ortho_sum_1D {E : Type*} [Field E] {L : ℕ} {ζ : E}
    (hζ : IsPrimitiveRoot ζ L) (hL : (L : E) ≠ 0) (a b : Fin L) :
    (∑ k : Fin L, (ζ ^ (a : ℕ)) ^ (k : ℕ) * ((ζ ^ (b : ℕ)) ^ (k : ℕ))⁻¹) =
      if a = b then (L : E) else 0 := by
  have hL0 : L ≠ 0 := by rintro rfl; exact hL (by simp)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hL0
  let r : E := ζ ^ (a : ℕ) * (ζ ^ (b : ℕ))⁻¹
  have hsum : (∑ k : Fin L, (ζ ^ (a : ℕ)) ^ (k : ℕ) * ((ζ ^ (b : ℕ)) ^ (k : ℕ))⁻¹) =
      ∑ k ∈ Finset.range L, r ^ k := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [r, mul_pow, inv_pow]
  rw [hsum]
  split_ifs with hab
  · subst hab
    simp [r, mul_inv_cancel₀ (pow_ne_zero _ hζ0)]
  · have hr1 : r ≠ 1 := by
      intro hr
      apply hab
      apply Fin.ext
      refine hζ.pow_inj a.isLt b.isLt ?_
      rwa [mul_inv_eq_one₀ (pow_ne_zero _ hζ0)] at hr
    have hrL : r ^ L = 1 := by
      simp only [r, mul_pow, inv_pow]
      rw [← pow_mul, mul_comm (a : ℕ) L, pow_mul, hζ.pow_eq_one, one_pow, one_mul,
        ← pow_mul, mul_comm (b : ℕ) L, pow_mul, hζ.pow_eq_one, one_pow, inv_one]
    have hmul : (∑ k ∈ Finset.range L, r ^ k) * (r - 1) = 0 := by
      rw [geom_sum_mul, hrL, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hr1)

/-- Lemma 2 (`\label{lemma1}`, lines 364–370), entrywise inversion: applying `iffft1D γ ξ` to
`ffft1D γ ξ a` recovers `algebraMap F E (a i)`. -/
theorem iffft1D_ffft1D_apply {F E : Type*} [Field F] [Field E] [Algebra F E] {M : ℕ}
    {γ ξ : E} (hγ : γ ≠ 0) (hξ : IsPrimitiveRoot ξ M) (hM : (M : E) ≠ 0)
    (a : Fin M → F) (i : Fin M) :
    iffft1D γ ξ (ffft1D γ ξ a) i = algebraMap F E (a i) := by
  rw [iffft1D_apply]
  have hsum : (∑ j : Fin M, (ξ ^ ((i : ℕ) * (j : ℕ)))⁻¹ * ffft1D γ ξ a j) =
      algebraMap F E (a i) * γ ^ (i : ℕ) * (M : E) := by
    simp_rw [ffft1D_apply, Finset.mul_sum]
    have h1 : ∀ (j k : Fin M),
        (ξ ^ ((i : ℕ) * (j : ℕ)))⁻¹ * (algebraMap F E (a k) * (γ * ξ ^ (j : ℕ)) ^ (k : ℕ)) =
          algebraMap F E (a k) * γ ^ (k : ℕ) *
            ((ξ ^ (k : ℕ)) ^ (j : ℕ) * ((ξ ^ (i : ℕ)) ^ (j : ℕ))⁻¹) := by
      intro j k
      rw [mul_pow, pow_right_comm ξ (j : ℕ) (k : ℕ), pow_mul ξ (i : ℕ) (j : ℕ)]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ k : Fin M,
        (∑ j : Fin M, algebraMap F E (a k) * γ ^ (k : ℕ) *
          ((ξ ^ (k : ℕ)) ^ (j : ℕ) * ((ξ ^ (i : ℕ)) ^ (j : ℕ))⁻¹)) =
        algebraMap F E (a k) * γ ^ (k : ℕ) * (if k = i then (M : E) else 0) := by
      intro k
      rw [← Finset.mul_sum, ortho_sum_1D hξ hM k i]
    simp_rw [h2]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum]
  calc ((M : E) * γ ^ (i : ℕ))⁻¹ * (algebraMap F E (a i) * γ ^ (i : ℕ) * (M : E))
      = algebraMap F E (a i) * (((M : E) * γ ^ (i : ℕ)) * ((M : E) * γ ^ (i : ℕ))⁻¹) := by ring
    _ = algebraMap F E (a i) := by
        rw [mul_inv_cancel₀ (mul_ne_zero hM (pow_ne_zero _ hγ)), mul_one]

/-- Lemma 2 (`\label{lemma1}`, lines 364–370), vector inversion:
`iffft1D γ ξ (ffft1D γ ξ a) = fun i ↦ algebraMap F E (a i)`. -/
theorem iffft1D_ffft1D {F E : Type*} [Field F] [Field E] [Algebra F E] {M : ℕ}
    {γ ξ : E} (hγ : γ ≠ 0) (hξ : IsPrimitiveRoot ξ M) (hM : (M : E) ≠ 0)
    (a : Fin M → F) :
    iffft1D γ ξ (ffft1D γ ξ a) = fun i ↦ algebraMap F E (a i) := by
  ext i
  exact iffft1D_ffft1D_apply hγ hξ hM a i

/-- Lemma 2, right inverse over `E`:
`ffft1D γ ξ (iffft1D γ ξ A) = A`. -/
theorem ffft1D_iffft1D {E : Type*} [Field E] {M : ℕ} {γ ξ : E}
    (hγ : γ ≠ 0) (hξ : IsPrimitiveRoot ξ M) (hM : (M : E) ≠ 0) (A : Fin M → E) :
    ffft1D γ ξ (iffft1D γ ξ A) = A := by
  ext j
  rw [ffft1D_apply]
  simp_rw [iffft1D_apply, Algebra.algebraMap_self, RingHom.id_apply, Finset.mul_sum,
    Finset.sum_mul]
  have h1 : ∀ (i k : Fin M),
      ((M : E) * γ ^ (i : ℕ))⁻¹ * ((ξ ^ ((i : ℕ) * (k : ℕ)))⁻¹ * A k) *
          (γ * ξ ^ (j : ℕ)) ^ (i : ℕ) =
        (M : E)⁻¹ * A k * (γ ^ (i : ℕ) * (γ ^ (i : ℕ))⁻¹) *
          ((ξ ^ (j : ℕ)) ^ (i : ℕ) * ((ξ ^ (k : ℕ)) ^ (i : ℕ))⁻¹) := by
    intro i k
    rw [mul_pow, mul_inv, mul_comm (i : ℕ) (k : ℕ), pow_mul ξ (k : ℕ) (i : ℕ)]
    ring
  simp_rw [h1, mul_inv_cancel₀ (pow_ne_zero _ hγ), mul_one]
  rw [Finset.sum_comm]
  have h2 : ∀ k : Fin M,
      (∑ i : Fin M, (M : E)⁻¹ * A k *
        ((ξ ^ (j : ℕ)) ^ (i : ℕ) * ((ξ ^ (k : ℕ)) ^ (i : ℕ))⁻¹)) =
      (M : E)⁻¹ * A k * (if j = k then (M : E) else 0) := by
    intro k
    rw [← Finset.mul_sum, ortho_sum_1D hξ hM j k]
  simp only [h2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  calc (M : E)⁻¹ * A j * (M : E) = A j * ((M : E) * (M : E)⁻¹) := by ring
    _ = A j := by rw [mul_inv_cancel₀ hM, mul_one]

/-- The 1-D FFFT as an `E`-linear equivalence on `Fin M → E`. -/
def ffft1DLinearEquiv {E : Type*} [Field E] {M : ℕ} (γ ξ : E)
    (hγ : γ ≠ 0) (hξ : IsPrimitiveRoot ξ M) (hM : (M : E) ≠ 0) :
    (Fin M → E) ≃ₗ[E] (Fin M → E) where
  toFun := ffft1D γ ξ
  invFun := iffft1D γ ξ
  map_add' a b := by
    ext j
    simp [ffft1D_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r a := by
    ext j
    simp [ffft1D_apply, Finset.mul_sum, mul_assoc]
  left_inv a := by
    simpa using iffft1D_ffft1D hγ hξ hM a
  right_inv A := ffft1D_iffft1D hγ hξ hM A

@[simp, grind =]
theorem ffft1DLinearEquiv_apply {E : Type*} [Field E] {M : ℕ} {γ ξ : E}
    {hγ : γ ≠ 0} {hξ : IsPrimitiveRoot ξ M} {hM : (M : E) ≠ 0} (a : Fin M → E) :
    ffft1DLinearEquiv γ ξ hγ hξ hM a = ffft1D γ ξ a := by
  rfl

@[simp, grind =]
theorem ffft1DLinearEquiv_symm_apply {E : Type*} [Field E] {M : ℕ} {γ ξ : E}
    {hγ : γ ≠ 0} {hξ : IsPrimitiveRoot ξ M} {hM : (M : E) ≠ 0} (A : Fin M → E) :
    (ffft1DLinearEquiv γ ξ hγ hξ hM).symm A = iffft1D γ ξ A := by
  rfl

/-- Injectivity of `ffft1D γ ξ` on `Fin M → F` when `γ ≠ 0`, `IsPrimitiveRoot ξ M`, and
`(M : E) ≠ 0`. -/
theorem ffft1D_injective {F E : Type*} [Field F] [Field E] [Algebra F E] {M : ℕ}
    {γ ξ : E} (hγ : γ ≠ 0) (hξ : IsPrimitiveRoot ξ M) (hM : (M : E) ≠ 0) :
    Function.Injective (ffft1D γ ξ : (Fin M → F) → (Fin M → E)) := by
  intro a b h
  ext i
  apply (algebraMap F E).injective
  have h1 := congrArg (fun v ↦ iffft1D γ ξ v i) h
  rwa [iffft1D_ffft1D_apply hγ hξ hM, iffft1D_ffft1D_apply hγ hξ hM] at h1

end OneDimInversion

/-! ### Equations (6)–(8): Factorization of $x^M - \gamma^M$ and Quotient Algebra Isomorphism -/

section QuotientAlgebraIso

open Polynomial

/-- Eq. `\eqref{eq1}` (line 335): when $\xi$ is a primitive $M$-th root of unity in $E$ ($M \ge 1$),
$x^M - \gamma^M = \prod_{j=0}^{M-1} (x - \gamma \xi^j)$. -/
theorem X_pow_sub_C_eq_prod {E : Type*} [Field E] {M : ℕ} [NeZero M] (γ : E) {ξ : E}
    (hξ : IsPrimitiveRoot ξ M) :
    Polynomial.X ^ M - Polynomial.C (γ ^ M) =
      ∏ j : Fin M, (Polynomial.X - Polynomial.C (γ * ξ ^ (j : ℕ))) := by
  cases M with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    by_cases hγ : γ = 0
    · subst hγ
      simp
    · have hM0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have hmon_lhs : (Polynomial.X ^ (m + 1) - Polynomial.C (γ ^ (m + 1))).Monic :=
        Polynomial.monic_X_pow_sub_C (γ ^ (m + 1)) hM0
      have hmon_rhs :
          (∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (γ * ξ ^ (j : ℕ)))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
      have hdvd_each : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))),
          (Polynomial.X - Polynomial.C (γ * ξ ^ (j : ℕ))) ∣
            (Polynomial.X ^ (m + 1) - Polynomial.C (γ ^ (m + 1))) := by
        intro j _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, mul_pow,
          ← pow_mul, mul_comm (j : ℕ) (m + 1), pow_mul, hξ.pow_eq_one, one_pow, mul_one, sub_self]
      have hcop : Set.Pairwise ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1)))
          (fun i j ↦ IsCoprime
            (Polynomial.X - Polynomial.C (γ * ξ ^ (i : ℕ)))
            (Polynomial.X - Polynomial.C (γ * ξ ^ (j : ℕ)))) := by
        intro i _ j _ hij
        refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
        refine IsUnit.mk0 _ (sub_ne_zero.mpr fun h ↦ hij ?_)
        exact Fin.ext (hξ.pow_inj i.isLt j.isLt (mul_left_cancel₀ hγ h))
      have hdvd : (∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (γ * ξ ^ (j : ℕ)))) ∣
          (Polynomial.X ^ (m + 1) - Polynomial.C (γ ^ (m + 1))) :=
        Finset.prod_dvd_of_coprime hcop hdvd_each
      have hdeg_lhs :
          (Polynomial.X ^ (m + 1) - Polynomial.C (γ ^ (m + 1))).natDegree = m + 1 :=
        Polynomial.natDegree_X_pow_sub_C (γ ^ (m + 1))
      have hdeg_rhs :
          (∏ j : Fin (m + 1), (Polynomial.X - Polynomial.C (γ * ξ ^ (j : ℕ)))).natDegree =
            m + 1 := by
        rw [Polynomial.natDegree_prod _ _ fun j _ ↦ Polynomial.X_sub_C_ne_zero _]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_rhs hmon_lhs hdvd
        (by rw [hdeg_lhs, hdeg_rhs])

/-- Eq. `\eqref{eq3}` (line 345): $E$-linear isomorphism
$\Phi'' : E^M \xrightarrow{\sim} E[x] / \langle x^M - \gamma^M \rangle$ sending
$(a_0, \dots, a_{M-1})$ to $\sum_{i=0}^{M-1} a_i x^i \bmod (x^M - \gamma^M)$, defined via
`InformationTheory.constacyclicQuotLinearEquiv`. -/
noncomputable def vecEquivConstacyclicPolyQuot {E : Type*} [Field E] (γ : E) (M : ℕ) [NeZero M] :
    (Fin M → E) ≃ₗ[E] (E[X] ⧸ Ideal.span {Polynomial.X ^ M - Polynomial.C (γ ^ M)}) :=
  InformationTheory.constacyclicQuotLinearEquiv E M (γ ^ M)

theorem vecEquivConstacyclicPolyQuot_def {E : Type*} [Field E] (γ : E) (M : ℕ) [NeZero M] :
    vecEquivConstacyclicPolyQuot γ M =
      InformationTheory.constacyclicQuotLinearEquiv E M (γ ^ M) := by
  rfl

@[simp, grind =]
theorem vecEquivConstacyclicPolyQuot_apply {E : Type*} [Field E] (γ : E) (M : ℕ) [NeZero M]
    (a : Fin M → E) :
    vecEquivConstacyclicPolyQuot γ M a =
      Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ M - Polynomial.C (γ ^ M)})
        (∑ i : Fin M, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)) := by
  rw [vecEquivConstacyclicPolyQuot_def, InformationTheory.constacyclicQuotLinearEquiv_apply]
  congr 1
  rw [TauCeti.codewordToPoly_def]
  simp only [Polynomial.C_mul_X_pow_eq_monomial]
  rfl

private noncomputable def constacyclicPolyQuotAlgHom {E : Type*} [Field E] {M : ℕ}
    {γ ξ : E} (hξ : IsPrimitiveRoot ξ M) :
    (E[X] ⧸ Ideal.span {Polynomial.X ^ M - Polynomial.C (γ ^ M)}) →ₐ[E] (Fin M → E) :=
  Ideal.Quotient.liftₐ (Ideal.span {Polynomial.X ^ M - Polynomial.C (γ ^ M)})
    (AlgHom.pi fun j : Fin M ↦ Polynomial.aeval (γ * ξ ^ (j : ℕ)))
    (fun f hf ↦ by
      rw [Ideal.mem_span_singleton] at hf
      rcases hf with ⟨q, rfl⟩
      ext j
      simp only [AlgHom.pi_apply, map_mul, map_sub, map_pow, Polynomial.aeval_X,
        Polynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, Pi.zero_apply]
      rw [mul_pow, ← pow_mul, mul_comm (j : ℕ) M, pow_mul, hξ.pow_eq_one, one_pow, mul_one,
        sub_self, zero_mul])

private lemma constacyclicPolyQuotAlgHom_comp_vecEquiv {E : Type*} [Field E] {M : ℕ} [NeZero M]
    {γ ξ : E} (hξ : IsPrimitiveRoot ξ M) (a : Fin M → E) :
    constacyclicPolyQuotAlgHom hξ (vecEquivConstacyclicPolyQuot γ M a) = ffft1D γ ξ a := by
  ext j
  rw [vecEquivConstacyclicPolyQuot_apply]
  change Polynomial.aeval (γ * ξ ^ (j : ℕ))
      (∑ i : Fin M, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)) = ffft1D γ ξ a j
  simp [ffft1D_apply]

/-- Eq. `\eqref{eq2}` (line 341): $E$-algebra isomorphism
$\Phi' : E[x] / \langle x^M - \gamma^M \rangle \xrightarrow{\sim} E^M$ given by evaluation at
$\gamma \xi^j$ for $j = 0, \dots, M-1$. -/
noncomputable def constacyclicPolyQuotAlgEquiv {E : Type*} [Field E] {M : ℕ} [NeZero M]
    {γ ξ : E} (hγ : γ ≠ 0) (hξ : IsPrimitiveRoot ξ M) (hM : (M : E) ≠ 0) :
    (E[X] ⧸ Ideal.span {Polynomial.X ^ M - Polynomial.C (γ ^ M)}) ≃ₐ[E] (Fin M → E) :=
  AlgEquiv.ofBijective (constacyclicPolyQuotAlgHom hξ)
    ((Function.Bijective.of_comp_iff (constacyclicPolyQuotAlgHom hξ)
      (vecEquivConstacyclicPolyQuot γ M).bijective).mp (by
      have hcomp :
          (constacyclicPolyQuotAlgHom hξ ∘ vecEquivConstacyclicPolyQuot γ M) =
            ⇑(ffft1DLinearEquiv γ ξ hγ hξ hM) := by
        ext a j
        exact congrFun (constacyclicPolyQuotAlgHom_comp_vecEquiv hξ a) j
      rw [hcomp]
      exact (ffft1DLinearEquiv γ ξ hγ hξ hM).bijective))

@[simp, grind =]
theorem constacyclicPolyQuotAlgEquiv_mk {E : Type*} [Field E] {M : ℕ} [NeZero M]
    {γ ξ : E} (hγ : γ ≠ 0) (hξ : IsPrimitiveRoot ξ M) (hM : (M : E) ≠ 0)
    (f : E[X]) (j : Fin M) :
    constacyclicPolyQuotAlgEquiv hγ hξ hM
        (Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ M - Polynomial.C (γ ^ M)}) f) j =
      f.eval (γ * ξ ^ (j : ℕ)) := by
  change Polynomial.aeval (γ * ξ ^ (j : ℕ)) f = f.eval (γ * ξ ^ (j : ℕ))
  rfl

/-- Eqs. `\eqref{eq2}` and `\eqref{eq3}` (lines 347–349): composing $\Phi'$ with $\Phi''$ recovers
`ffft1D γ ξ`. -/
theorem constacyclicPolyQuotAlgEquiv_comp_vecEquiv {E : Type*} [Field E] {M : ℕ} [NeZero M]
    {γ ξ : E} (hγ : γ ≠ 0) (hξ : IsPrimitiveRoot ξ M) (hM : (M : E) ≠ 0)
    (a : Fin M → E) :
    constacyclicPolyQuotAlgEquiv hγ hξ hM (vecEquivConstacyclicPolyQuot γ M a) =
      ffft1D γ ξ a :=
  constacyclicPolyQuotAlgHom_comp_vecEquiv hξ a

end QuotientAlgebraIso

/-! ### Theorems 1 & 2: 1-D Constacyclic Shift and Convolution Properties -/

section OneDimShiftAndConv

/-- Theorem 1 (lines 372–376): a 1-D $\mu$-constacyclic shift in the time domain multiplies
spectrum coordinate $j$ by $\gamma \xi^j$. -/
theorem ffft1D_constacyclicShift {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M : ℕ} [NeZero M] {μ : Fˣ} {γ ξ : E}
    (hγ : γ ^ M = algebraMap F E (μ : F)) (hξ : ξ ^ M = 1)
    (a : Fin M → F) (j : Fin M) :
    ffft1D γ ξ (TauCeti.constacyclicShift F M μ a) j = γ * ξ ^ (j : ℕ) * ffft1D γ ξ a j := by
  cases M with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    rw [ffft1D_apply, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, TauCeti.constacyclicShift_apply_zero,
      Fin.val_succ, TauCeti.constacyclicShift_apply_succ, map_mul]
    have hpow : algebraMap F E (μ : F) = (γ * ξ ^ (j : ℕ)) ^ (m + 1) := by
      rw [mul_pow, ← pow_mul, mul_comm (j : ℕ), pow_mul, hξ, one_pow, mul_one, hγ]
    have hzero : algebraMap F E (a (Fin.last m)) * algebraMap F E (μ : F) =
        algebraMap F E (a (Fin.last m)) * (γ * ξ ^ (j : ℕ)) ^ ((Fin.last m : Fin (m + 1)) : ℕ) *
          (γ * ξ ^ (j : ℕ)) := by
      rw [hpow, Fin.val_last, pow_succ, ← mul_assoc]
    have hsucc : (∑ i : Fin m, algebraMap F E (a i.castSucc) *
          (γ * ξ ^ (j : ℕ)) ^ ((i : ℕ) + 1)) =
        ∑ i : Fin m, algebraMap F E (a i.castSucc) *
          (γ * ξ ^ (j : ℕ)) ^ ((i.castSucc : Fin (m + 1)) : ℕ) * (γ * ξ ^ (j : ℕ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fin.val_castSucc, pow_succ, ← mul_assoc]
    rw [hzero, hsucc, add_comm, ← Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦
      algebraMap F E (a i) * (γ * ξ ^ (j : ℕ)) ^ (i : ℕ) * (γ * ξ ^ (j : ℕ)))]
    rw [ffft1D_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

private lemma pow_sub_mod_eq_1D {E : Type*} [Field E] {L : ℕ} {ζ : E}
    (hζ_pow : ζ ^ L = 1) (hζ_ne : ζ ≠ 0) (a b : Fin L) :
    ζ ^ (((a : ℕ) + L - (b : ℕ)) % L) = ζ ^ (a : ℕ) * (ζ ^ (b : ℕ))⁻¹ := by
  have hb : (b : ℕ) ≤ (a : ℕ) + L := by omega
  have hmod : ((a : ℕ) + L - (b : ℕ)) % L + L * (((a : ℕ) + L - (b : ℕ)) / L) =
      (a : ℕ) + L - (b : ℕ) := Nat.mod_add_div _ _
  have hpow : ζ ^ (((a : ℕ) + L - (b : ℕ)) % L) * ζ ^ (b : ℕ) = ζ ^ (a : ℕ) := by
    calc ζ ^ (((a : ℕ) + L - (b : ℕ)) % L) * ζ ^ (b : ℕ)
        = ζ ^ (((a : ℕ) + L - (b : ℕ)) % L) * (ζ ^ L) ^ (((a : ℕ) + L - (b : ℕ)) / L) *
            ζ ^ (b : ℕ) := by simp [hζ_pow]
      _ = ζ ^ (((a : ℕ) + L - (b : ℕ)) % L + L * (((a : ℕ) + L - (b : ℕ)) / L) + (b : ℕ)) := by
          simp only [← pow_mul, ← pow_add]
      _ = ζ ^ ((a : ℕ) + L) := by rw [hmod, Nat.sub_add_cancel hb]
      _ = ζ ^ (a : ℕ) := by rw [pow_add, hζ_pow, mul_one]
  exact (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hζ_ne)).mpr hpow

/-- Theorem 2 (lines 377–382): entrywise multiplication in the time domain corresponds to
cyclic convolution in the frequency domain mixed with the cyclic 1-D FFFT of `a` (`γ = 1`). -/
theorem ffft1D_entrywiseMul_iff {F E : Type*} [Field F] [Field E] [Algebra F E] {M : ℕ}
    [NeZero M] {γ ξ : E} (hγ : γ ≠ 0) (hξ : IsPrimitiveRoot ξ M) (hM : (M : E) ≠ 0)
    (a b c : Fin M → F) :
    (∀ i, c i = a i * b i) ↔
      ∀ j, ffft1D γ ξ c j = (M : E)⁻¹ *
        ∑ k : Fin M,
          ffft1D 1 ξ a ⟨((j : ℕ) + M - (k : ℕ)) % M, Nat.mod_lt _ (NeZero.pos M)⟩ *
          ffft1D γ ξ b k := by
  let d : Fin M → F := fun i ↦ a i * b i
  have hd : ∀ j, ffft1D γ ξ d j = (M : E)⁻¹ *
      ∑ k : Fin M,
        ffft1D 1 ξ a ⟨((j : ℕ) + M - (k : ℕ)) % M, Nat.mod_lt _ (NeZero.pos M)⟩ *
        ffft1D γ ξ b k := by
    intro j
    have hξ_ne : ξ ≠ 0 := hξ.ne_zero (NeZero.ne M)
    have hA : ∀ k : Fin M,
        ffft1D 1 ξ a ⟨((j : ℕ) + M - (k : ℕ)) % M, Nat.mod_lt _ (NeZero.pos M)⟩ =
        ∑ i : Fin M, algebraMap F E (a i) *
          (γ * ξ ^ (j : ℕ)) ^ (i : ℕ) * ((γ * ξ ^ (k : ℕ)) ^ (i : ℕ))⁻¹ := by
      intro k
      rw [ffft1D_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [one_mul, pow_sub_mod_eq_1D hξ.pow_eq_one hξ_ne j k]
      have hγi : γ ^ (i : ℕ) * (γ ^ (i : ℕ))⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hγ)
      calc algebraMap F E (a i) * (ξ ^ (j : ℕ) * (ξ ^ (k : ℕ))⁻¹) ^ (i : ℕ)
          = algebraMap F E (a i) *
              ((γ ^ (i : ℕ) * (γ ^ (i : ℕ))⁻¹) * (ξ ^ (j : ℕ)) ^ (i : ℕ) *
                ((ξ ^ (k : ℕ)) ^ (i : ℕ))⁻¹) := by
            simp only [hγi, one_mul, mul_pow, inv_pow]
        _ = _ := by simp only [mul_pow, mul_inv]; ring
    have hswap : (∑ i : Fin M, algebraMap F E (a i) *
          iffft1D γ ξ (ffft1D γ ξ b) i * (γ * ξ ^ (j : ℕ)) ^ (i : ℕ)) =
        (M : E)⁻¹ * ∑ k : Fin M,
          ffft1D 1 ξ a ⟨((j : ℕ) + M - (k : ℕ)) % M, Nat.mod_lt _ (NeZero.pos M)⟩ *
            ffft1D γ ξ b k := by
      simp_rw [hA, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [iffft1D_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [mul_pow, mul_inv]
      rw [mul_comm (i : ℕ) (k : ℕ), pow_mul ξ (k : ℕ) (i : ℕ)]
      ring
    calc ffft1D γ ξ d j
        = ∑ i : Fin M, algebraMap F E (a i) *
            iffft1D γ ξ (ffft1D γ ξ b) i * (γ * ξ ^ (j : ℕ)) ^ (i : ℕ) := by
          rw [ffft1D_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iffft1D_ffft1D_apply hγ hξ hM]
          simp [d, map_mul]
      _ = _ := hswap
  constructor
  · intro hc j
    have hcd : c = d := funext hc
    rw [hcd, hd]
  · intro h i
    have hffft : ffft1D γ ξ c = ffft1D γ ξ d := funext fun j ↦ (h j).trans (hd j).symm
    exact congrFun (ffft1D_injective hγ hξ hM hffft) i

end OneDimShiftAndConv

/-! ### Theorem 3: 1-D Conjugate Symmetry Counterexamples and Sharp Repairs -/

section OneDimConjugateSymmetry

private lemma zmod3_two_eq_neg_one_1D : (2 : ZMod 3) = -1 := by decide
private lemma zmod3_two_ne_zero_1D : (2 : ZMod 3) ≠ 0 := by decide
private lemma zmod3_two_sq_ne_two_1D : ((2 : ZMod 3) ^ 2) ≠ 2 := by decide

/-- Counterexample to the literal `$a_i = 0$` typo in Theorem 3 (`\label{th3}`, lines 383–387):
over `F = E = ZMod 3` with `n = 2`, `γ = 1`, `ξ = -1`, the nonzero vector `a = ![1, 0]` has
spectrum `A = ![1, 1]` satisfying `A_j^3 = A_{3j \bmod 2}` for all `j`, yet `a 0 = 1 ≠ 0`. -/
theorem theorem3_zero_typo_counterexample :
    ∃ (ξ : ZMod 3) (a : Fin 2 → ZMod 3),
      IsPrimitiveRoot ξ 2 ∧
      (∀ j : Fin 2, (ffft1D (1 : ZMod 3) ξ a j) ^ 3 =
        ffft1D (1 : ZMod 3) ξ a ⟨(3 * (j : ℕ)) % 2, Nat.mod_lt _ (by decide)⟩) ∧
      ∃ i : Fin 2, a i ≠ 0 := by
  refine ⟨-1, ![1, 0], IsPrimitiveRoot.neg_one 3 (by decide), ?_, ⟨0, by decide⟩⟩
  intro j
  fin_cases j <;> simp [ffft1D_apply, Fin.sum_univ_two]

/-- Counterexample to Theorem 3 (`\label{th3}`, lines 383–387) for constacyclic FFFT ($\gamma \notin
\mathbb{F}_q$): over `F = ZMod 3` and `E = GaloisField 3 2` (`q = 3, m = 2, n = 2 | 8`), with
`γ ^ 2 = 2`, `ξ = -1`, and `a = ![0, 1]` having all entries in `F`, we have `A_0 = γ` and
`A_0^3 = -γ ≠ γ = A_{3·0 \bmod 2}`. -/
theorem theorem3_constacyclic_counterexample :
    ∃ (γ ξ : GaloisField 3 2) (a : Fin 2 → ZMod 3),
      γ ≠ 0 ∧ γ ^ 2 = algebraMap (ZMod 3) (GaloisField 3 2) 2 ∧ IsPrimitiveRoot ξ 2 ∧
      ∃ j : Fin 2, (ffft1D γ ξ a j) ^ 3 ≠
        ffft1D γ ξ a ⟨(3 * (j : ℕ)) % 2, Nat.mod_lt _ (by decide)⟩ := by
  have hdvd : (Polynomial.X ^ 2 - Polynomial.C (2 : ZMod 3)) ∣
      (Polynomial.X ^ 3 ^ 2 - Polynomial.X) := by
    refine ⟨Polynomial.X * (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 4 + 1), ?_⟩
    rw [zmod3_two_eq_neg_one_1D, map_neg, map_one]
    ring
  have hsp : Polynomial.IsSplittingField (ZMod 3) (GaloisField 3 2)
      (Polynomial.X ^ 3 ^ 2 - Polynomial.X) :=
    FiniteField.isSplittingField_of_nat_card_eq 3 2 (GaloisField.card 3 2 (by decide))
  have hsplit : Polynomial.Splits
      (Polynomial.map (algebraMap (ZMod 3) (GaloisField 3 2))
        (Polynomial.X ^ 2 - Polynomial.C (2 : ZMod 3))) :=
    hsp.splits.of_dvd
      (Polynomial.map_ne_zero (Polynomial.X_pow_sub_X_ne_zero (R := ZMod 3) (by decide)))
      (Polynomial.map_dvd _ hdvd)
  have hdeg : (Polynomial.map (algebraMap (ZMod 3) (GaloisField 3 2))
      (Polynomial.X ^ 2 - Polynomial.C (2 : ZMod 3))).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap (ZMod 3) (GaloisField 3 2)).injective,
      Polynomial.degree_X_pow_sub_C (by norm_num : 0 < 2)]
    norm_num
  obtain ⟨γ, hγ_root⟩ := hsplit.exists_eval_eq_zero hdeg
  have hγ_sq : γ ^ 2 = algebraMap (ZMod 3) (GaloisField 3 2) 2 := by
    simpa [sub_eq_zero] using hγ_root
  have h2ne : algebraMap (ZMod 3) (GaloisField 3 2) 2 ≠ 0 := by
    intro h
    exact zmod3_two_ne_zero_1D
      ((algebraMap (ZMod 3) (GaloisField 3 2)).injective (h.trans (map_zero _).symm))
  have hγ_ne : γ ≠ 0 := fun h ↦ h2ne (by rw [← hγ_sq, h]; norm_num)
  have hξ : IsPrimitiveRoot (-1 : GaloisField 3 2) 2 := IsPrimitiveRoot.neg_one 3 (by decide)
  refine ⟨γ, -1, ![0, 1], hγ_ne, hγ_sq, hξ, ⟨0, ?_⟩⟩
  have h0 : ffft1D γ (-1 : GaloisField 3 2) (![0, 1] : Fin 2 → ZMod 3) 0 = γ := by
    rw [ffft1D_apply, Fin.sum_univ_two]
    simp
  have hidx : (⟨(3 * ((0 : Fin 2) : ℕ)) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = 0 := by
    decide
  rw [hidx]
  change (ffft1D γ (-1 : GaloisField 3 2) (![0, 1] : Fin 2 → ZMod 3) 0) ^ 3 ≠
    ffft1D γ (-1 : GaloisField 3 2) (![0, 1] : Fin 2 → ZMod 3) 0
  rw [h0]
  intro hcub
  have hγ4 : γ ^ 4 = γ ^ 2 := by
    calc γ ^ 4 = γ ^ 3 * γ := by ring
      _ = γ ^ 2 := by rw [hcub, sq]
  have hsq_sq : (γ ^ 2) ^ 2 = γ ^ 2 := by
    calc (γ ^ 2) ^ 2 = γ ^ 4 := by ring
      _ = γ ^ 2 := hγ4
  rw [hγ_sq, ← map_pow] at hsq_sq
  exact zmod3_two_sq_ne_two_1D ((algebraMap (ZMod 3) (GaloisField 3 2)).injective hsq_sq)

/-- Sharp general constacyclic repair of Theorem 3: for `a : Fin n → E`,
all entries `a i` lie in `Set.range (algebraMap F E)` if and only if
`(ffft1D γ ξ a j) ^ q = ∑ i : Fin n, a i * (γ * ξ ^ (j : ℕ)) ^ ((i : ℕ) * q)` for all `j`. -/
theorem mem_range_algebraMap_iff_ffft1D_pow_card_constacyclic {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} {γ ξ : E}
    (hγ : γ ≠ 0) (hξ : IsPrimitiveRoot ξ n) (hn : (n : E) ≠ 0) (a : Fin n → E) :
    (∀ i, a i ∈ Set.range (algebraMap F E)) ↔
      ∀ j : Fin n, (ffft1D γ ξ a j) ^ Fintype.card F =
        ∑ i : Fin n, a i * (γ * ξ ^ (j : ℕ)) ^ ((i : ℕ) * Fintype.card F) := by
  let q := Fintype.card F
  let f : E →ₐ[F] E := FiniteField.frobeniusAlgHom F E
  have hf : ∀ x : E, f x = x ^ q := fun _ ↦ rfl
  obtain ⟨p, _, k, hp_prime, hcard⟩ := FiniteField.card' F
  have hcharE : CharP E p := charP_of_injective_algebraMap' F p
  have hcop : q.Coprime n := by
    have hnd : ¬ p ∣ n := mt (CharP.cast_eq_zero_iff E p n).mpr hn
    rw [show q = p ^ (k : ℕ) from hcard]
    exact (hp_prime.coprime_iff_not_dvd.mpr hnd).pow_left k
  have hpow_lhs : ∀ j : Fin n,
      (ffft1D γ ξ a j) ^ q = ffft1D (γ ^ q) (ξ ^ q) (fun i ↦ (a i) ^ q) j := by
    intro j
    rw [← hf, ffft1D_apply, ffft1D_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [map_mul, map_pow, hf, hf, mul_pow, pow_right_comm ξ (j : ℕ) q]
  have hpow_rhs : ∀ j : Fin n,
      (∑ i : Fin n, a i * (γ * ξ ^ (j : ℕ)) ^ ((i : ℕ) * q)) =
        ffft1D (γ ^ q) (ξ ^ q) a j := by
    intro j
    rw [ffft1D_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [mul_comm (i : ℕ) q, pow_mul, mul_pow, ← pow_mul, mul_comm (j : ℕ) q, pow_mul]
  have hrhs_iff :
      (∀ j : Fin n, (ffft1D γ ξ a j) ^ Fintype.card F =
        ∑ i : Fin n, a i * (γ * ξ ^ (j : ℕ)) ^ ((i : ℕ) * Fintype.card F)) ↔
      (∀ j : Fin n,
        ffft1D (γ ^ q) (ξ ^ q) (fun i ↦ (a i) ^ q) j = ffft1D (γ ^ q) (ξ ^ q) a j) :=
    forall_congr' fun j ↦ by
      change (ffft1D γ ξ a j) ^ q = _ ↔ _
      rw [hpow_lhs j, hpow_rhs j]
  rw [hrhs_iff]
  constructor
  · intro h j
    have hmap : (fun i : Fin n ↦ (a i) ^ q) = a := by
      ext i
      exact (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (a i)).mpr (h i)
    rw [hmap]
  · intro h i
    have hinj := ffft1D_injective (F := E) (E := E) (pow_ne_zero q hγ)
      (hξ.pow_of_coprime q hcop) hn
    have heq : (fun i : Fin n ↦ (a i) ^ q) = a := hinj (funext h)
    exact (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (a i)).mp
      (congrFun heq i)

/-- Sharp cyclic/$\mathbb{F}_q$-shift repair of Theorem 3: when `γ ^ q = γ`
(in particular for cyclic FFFT $\gamma = 1$, or any $\gamma \in \mathbb{F}_q^\times$),
all entries `a i` lie in `Set.range (algebraMap F E)` if and only if
`(ffft1D γ ξ a j) ^ q = ffft1D γ ξ a (q * j mod n)` for all `j`. -/
theorem mem_range_algebraMap_iff_ffft1D_pow_card_cyclic {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {n : ℕ} [NeZero n] {γ ξ : E}
    (hγ : γ ≠ 0) (hγ_pow : γ ^ Fintype.card F = γ)
    (hξ : IsPrimitiveRoot ξ n) (hn : (n : E) ≠ 0) (a : Fin n → E) :
    (∀ i, a i ∈ Set.range (algebraMap F E)) ↔
      ∀ j : Fin n, (ffft1D γ ξ a j) ^ Fintype.card F =
        ffft1D γ ξ a ⟨(Fintype.card F * (j : ℕ)) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  rw [mem_range_algebraMap_iff_ffft1D_pow_card_constacyclic hγ hξ hn a]
  refine forall_congr' fun j ↦ ?_
  have hrhs :
      (∑ i : Fin n, a i * (γ * ξ ^ (j : ℕ)) ^ ((i : ℕ) * Fintype.card F)) =
        ffft1D γ ξ a ⟨(Fintype.card F * (j : ℕ)) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
    rw [ffft1D_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hmod :
        ξ ^ (Fintype.card F * (j : ℕ)) = ξ ^ ((Fintype.card F * (j : ℕ)) % n) := by
      conv_lhs =>
        rw [← Nat.div_add_mod (Fintype.card F * (j : ℕ)) n, pow_add, pow_mul, hξ.pow_eq_one,
          one_pow, one_mul]
    have hpow : (γ * ξ ^ (j : ℕ)) ^ ((i : ℕ) * Fintype.card F) =
        (γ * ξ ^ ((Fintype.card F * (j : ℕ)) % n)) ^ (i : ℕ) := by
      calc (γ * ξ ^ (j : ℕ)) ^ ((i : ℕ) * Fintype.card F)
          = ((γ ^ Fintype.card F) * (ξ ^ (Fintype.card F * (j : ℕ)))) ^ (i : ℕ) := by
            rw [mul_comm (i : ℕ) (Fintype.card F), pow_mul, mul_pow, ← pow_mul,
              mul_comm (j : ℕ) (Fintype.card F)]
        _ = (γ * ξ ^ ((Fintype.card F * (j : ℕ)) % n)) ^ (i : ℕ) := by
            rw [hγ_pow, hmod]
    rw [hpow]
  rw [hrhs]

end OneDimConjugateSymmetry

/-! ### Theorem 4: Reversal Property Counterexample and Sharp Repairs -/

section OneDimReversal

/-- Counterexample to Theorem 4 (lines 388–390): even for cyclic FFFT (`γ = 1`) over `F = E =
ZMod 3` with `n = 2` and `ξ = -1`, reversing `a = ![1, 0]` to `b = ![0, 1]` yields
`A = ![1, 1]` and `B = ![1, 2]`, so `B 1 = 2 ≠ 1 = A (2 - 1 - 1)`. -/
theorem theorem4_reversal_counterexample :
    ∃ (ξ : ZMod 3) (a : Fin 2 → ZMod 3),
      IsPrimitiveRoot ξ 2 ∧
      ∃ j : Fin 2,
        ffft1D (1 : ZMod 3) ξ (fun i : Fin 2 ↦ a i.rev) j ≠
          ffft1D (1 : ZMod 3) ξ a j.rev := by
  refine ⟨-1, ![1, 0], IsPrimitiveRoot.neg_one 3 (by decide), ⟨1, ?_⟩⟩
  simp only [Fin.isValue, ffft1D_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Fin.coe_ofNat_eq_mod, Nat.mod_succ, pow_one, mul_neg, mul_one, Fin.sum_univ_two, Fin.rev_zero,
    Fin.reduceLast, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.zero_mod, pow_zero,
    Fin.reduceRev, Matrix.cons_val_zero, zero_add, one_pow, add_zero, ne_eq]
  decide

/-- Sharp general constacyclic repair of Theorem 4 (lines 388–390): reversing `a : Fin n → F`
(`b_i = a_{n-1-i}`) transforms the spectrum via
`ffft1D γ ξ (fun i ↦ a i.rev) j = (γ * ξ ^ (j : ℕ)) ^ (n - 1) * ffft1D γ⁻¹ ξ⁻¹ a j`. -/
theorem ffft1D_reverse {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {γ ξ : E} (hγ : γ ≠ 0) (hξ : ξ ≠ 0) (a : Fin n → F) (j : Fin n) :
    ffft1D γ ξ (fun i : Fin n ↦ a i.rev) j =
      (γ * ξ ^ (j : ℕ)) ^ (n - 1) * ffft1D γ⁻¹ ξ⁻¹ a j := by
  rw [ffft1D_apply, ffft1D_apply, Finset.mul_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  have hrev_val : ((i.rev : Fin n) : ℕ) = n - 1 - (i : ℕ) := by
    rw [Fin.val_rev]
    omega
  have hne : γ * ξ ^ (j : ℕ) ≠ 0 := mul_ne_zero hγ (pow_ne_zero _ hξ)
  have hpow : (γ * ξ ^ (j : ℕ)) ^ (n - 1) * (γ⁻¹ * (ξ⁻¹) ^ (j : ℕ)) ^ (i.rev : ℕ) =
      (γ * ξ ^ (j : ℕ)) ^ (i : ℕ) := by
    have hinv : γ⁻¹ * (ξ⁻¹) ^ (j : ℕ) = (γ * ξ ^ (j : ℕ))⁻¹ := by
      rw [inv_pow, mul_inv]
    rw [hinv, inv_pow, ← pow_sub₀ _ hne (by rw [hrev_val]; omega), hrev_val]
    congr 1
    omega
  simp only [Fin.revPerm_apply]
  rw [← hpow]
  ring

/-- Sharp cyclic repair of Theorem 4 (lines 388–390): when `γ = 1` and `ξ ^ n = 1`, reversing `a`
satisfies `ffft1D 1 ξ (fun i ↦ a i.rev) j = (ξ ^ (j : ℕ))⁻¹ * ffft1D 1 ξ a ((n - j) mod n)`. -/
theorem ffft1D_reverse_cyclic {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ} [NeZero n]
    {ξ : E} (hξ : ξ ^ n = 1) (hξ_ne : ξ ≠ 0) (a : Fin n → F) (j : Fin n) :
    ffft1D (1 : E) ξ (fun i : Fin n ↦ a i.rev) j =
      (ξ ^ (j : ℕ))⁻¹ *
        ffft1D (1 : E) ξ a ⟨(n - (j : ℕ)) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  rw [ffft1D_reverse one_ne_zero hξ_ne a j, one_mul, inv_one]
  have hpre : (ξ ^ (j : ℕ)) ^ (n - 1) = (ξ ^ (j : ℕ))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    calc (ξ ^ (j : ℕ)) ^ (n - 1) * ξ ^ (j : ℕ)
        = (ξ ^ (j : ℕ)) ^ (n - 1 + 1) := by rw [pow_succ]
      _ = (ξ ^ (j : ℕ)) ^ n := by rw [Nat.sub_add_cancel (NeZero.pos n)]
      _ = (ξ ^ n) ^ (j : ℕ) := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 1 := by rw [hξ, one_pow]
  rw [hpre]
  congr 1
  rw [ffft1D_apply, ffft1D_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [one_mul]
  have hmod : (ξ⁻¹) ^ (j : ℕ) = ξ ^ ((n - (j : ℕ)) % n) := by
    have h1 : (ξ⁻¹) ^ (j : ℕ) = (ξ ^ (j : ℕ))⁻¹ := inv_pow ξ (j : ℕ)
    rw [h1]
    have h2 := pow_sub_mod_eq_1D hξ hξ_ne ⟨0, NeZero.pos n⟩ j
    simpa using h2.symm
  rw [hmod]

end OneDimReversal

end Papers.arxiv_2505_06201
end
