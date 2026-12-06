/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arash Javan, Ahmad Moussavi, Peter Danchev,
   "Generalizing Semi-$n$-Potent Rings", arXiv:2501.14632v1, https://arxiv.org/abs/2501.14632.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.Compatible
public import Papers.arxiv_2501_14632.Basic

/-!
# Strongly Δ-Tripotent Elements in Skew-Polynomial Rings (`arXiv:2501.14632v1`)

This module formalizes the skew-polynomial results of Section 2 of Arash Javan, Ahmad Moussavi, and
Peter Danchev, *Generalizing Semi-$n$-Potent Rings* (`arXiv:2501.14632v1`).

For an associative unital ring `R` and a ring endomorphism `α : R →+* R`, the skew-polynomial ring
`R[x, α]` with left coefficients `∑ aᵢ xⁱ` and commutation rule `x a = α(a) x` is canonically
modeled as `TauCeti.OreExtension α.toIntAlgHom 0`. We establish all results both at the general
`k`-algebra skew-polynomial level `TauCeti.OreExtension σ 0` (`σ : R →ₐ[k] R`) and at the canonical
ring-endomorphism level `TauCeti.OreExtension α.toIntAlgHom 0` (`α : R →+* R`):

1. **Δ-subring of a `2`-primal `α`-compatible skew-polynomial ring**:
   `Δ(R[x, α]) = Δ(R) + Nil_*(R[x, α]) x`, both elementwise via left coefficients and as an exact
   setwise decomposition `C d + g * X` with `d ∈ Ring.deltaSubring R` and
   `g ∈ Ring.primeRadical (OreExtension α.toIntAlgHom 0)`.
2. **Tripotent elements of `R[x, α]`**:
   every tripotent `e` in `R[x, α]` over a `2`-primal `α`-compatible ring `R` has tripotent
   constant coefficient `e.coeff 0` and nilpotent (equivalently strongly nilpotent) higher
   coefficients `e.coeff i` for `i ≥ 1`.
3. **SDT elements of `R[x, α]` and non-SDT corollary**:
   `SDT(R[x, α]) ⊆ SDT(R) + Nil_*(R)[x, α] x`, whence `R[x, α]` is never an SDT ring when `R` is
   nontrivial (in fact `OreExtension σ δ` is never an SDT ring over any nontrivial ring `R`).
4. **Intended-domain non-vacuity witness**:
   over `DualNumber (ZMod 4)` with the non-identity compatible sign-flipping automorphism
   `negEpsRingHom` (`a + b ε ↦ a - b ε`), the genuinely noncommutative skew-polynomial ring
   `OreExtension negEpsRingHom.toIntAlgHom 0` simultaneously admits non-constant tripotents,
   non-constant Δ-elements, and non-constant SDT elements while failing to be an SDT ring.

## Main declarations

* `OreExtension.monomial_mul_X`, `OreExtension.coeff_mul_X_zero`,
  `OreExtension.coeff_mul_X`, `OreExtension.coeff_mul_X_pow`:
  right-multiplication shift identities for the Ore indeterminate `X`.
* `OreExtension.mem_deltaSubring_algHom_iff_of_isTwoPrimal`,
  `OreExtension.deltaSubring_algHom_eq_add_primeRadical_mul_X`,
  `OreExtension.mem_deltaSubring_iff_of_isTwoPrimal`,
  `OreExtension.deltaSubring_eq_add_primeRadical_mul_X`:
  elementwise and setwise characterizations of `Ring.deltaSubring` for skew-polynomial extensions
  over `2`-primal compatible rings.
* `OreExtension.isTripotentElem_coeff_mem_primeRadical_algHom_of_isTwoPrimal`,
  `OreExtension.isTripotentElem_coeff_algHom_of_isTwoPrimal`,
  `OreExtension.isTripotentElem_coeff_mem_primeRadical_of_isTwoPrimal`,
  `OreExtension.isTripotentElem_coeff_of_isTwoPrimal`:
  characterization of coefficients of tripotent skew polynomials over `2`-primal compatible rings.
* `OreExtension.isSDTElem_imp_coeff_algHom_of_isTwoPrimal`,
  `OreExtension.setOf_isSDTElem_algHom_subset`,
  `OreExtension.not_isSDTRing_algHom_of_isTwoPrimal`,
  `OreExtension.isSDTElem_imp_coeff_of_isTwoPrimal`,
  `OreExtension.setOf_isSDTElem_subset`,
  `OreExtension.not_isSDTRing_of_isTwoPrimal`,
  `OreExtension.not_isSDTRing`:
  coefficient bounds and decomposition inclusion for SDT skew polynomials, together with non-SDT
  corollaries.
* `DualNumber.negEpsRingHom`, `DualNumber.instIsCompatibleNegEpsRingHomZModFour`,
  `DualNumber.isCompatible_negEpsRingHom_zmod_four`,
  `DualNumber.negEpsRingHom_zmod_four_ne_id`,
  `DualNumber.not_comm_oreExtension_negEps_zmod_four`,
  `DualNumber.skew_sdt_witness_zmod_four`:
  concrete noncommutative `2`-primal compatible skew-polynomial witness with non-constant
  tripotent, Δ-subring, and SDT elements.

## Source correspondence

In `main.tex` (Section 2, `main.tex:333–376`):

* Proposition 2.6 (`main.tex:341–349`):
  `OreExtension.mem_deltaSubring_algHom_iff_of_isTwoPrimal`,
  `OreExtension.deltaSubring_algHom_eq_add_primeRadical_mul_X`,
  `OreExtension.mem_deltaSubring_iff_of_isTwoPrimal`,
  `OreExtension.deltaSubring_eq_add_primeRadical_mul_X`.
* Proposition 2.7 (`main.tex:351–360`):
  `OreExtension.isTripotentElem_coeff_mem_primeRadical_algHom_of_isTwoPrimal`,
  `OreExtension.isTripotentElem_coeff_algHom_of_isTwoPrimal`,
  `OreExtension.isTripotentElem_coeff_mem_primeRadical_of_isTwoPrimal`,
  `OreExtension.isTripotentElem_coeff_of_isTwoPrimal`.
* Lemma 2.8 (`main.tex:368–376`):
  `OreExtension.isSDTElem_imp_coeff_algHom_of_isTwoPrimal`,
  `OreExtension.setOf_isSDTElem_algHom_subset`,
  `OreExtension.isSDTElem_imp_coeff_of_isTwoPrimal`,
  `OreExtension.setOf_isSDTElem_subset`,
  `OreExtension.not_isSDTRing_algHom_of_isTwoPrimal`,
  `OreExtension.not_isSDTRing_of_isTwoPrimal`.
-/

public section

namespace Papers.arxiv_2501_14632

open TauCeti TauCeti.OreExtension _root_.Ring _root_.DualNumber

namespace OreExtension

noncomputable section

/-! ### 1. Right-Multiplication by `X` and `C a + g * X` Decompositions -/

section MulX

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
  {σ : R →ₐ[k] R} {δ : SigmaDerivation σ}

/-- Multiplying a left monomial `a Xⁿ` on the right by `X` shifts its degree to `n + 1` in any Ore
extension `OreExtension σ δ`. -/
@[grind =]
theorem monomial_mul_X (n : ℕ) (a : R) :
    monomial (σ := σ) (δ := δ) n a * X = monomial (n + 1) a := by
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ, C_mul_X_pow_eq_monomial]

/-- Right multiplication by `X` annihilates the constant coefficient in `OreExtension σ δ`. -/
@[simp, grind =]
theorem coeff_mul_X_zero (p : OreExtension σ δ) :
    coeff (p * X) 0 = 0 := by
  induction p using induction_on with
  | zero => simp
  | add n a p _ _ ih => rw [add_mul, coeff_add, monomial_mul_X, coeff_monomial, ih]; simp

/-- Right multiplication by `X` shifts left coefficients upward by one index in
`OreExtension σ δ`. -/
@[simp, grind =]
theorem coeff_mul_X (p : OreExtension σ δ) (n : ℕ) :
    coeff (p * X) (n + 1) = coeff p n := by
  induction p using induction_on with
  | zero => simp
  | add m a p _ _ ih =>
    rw [add_mul, coeff_add, monomial_mul_X, coeff_monomial, ih, coeff_add, coeff_monomial]
    simp

/-- Right multiplication by `X ^ m` shifts left coefficients upward by `m` indices in
`OreExtension σ δ`. -/
@[simp, grind =]
theorem coeff_mul_X_pow (p : OreExtension σ δ) (n m : ℕ) :
    coeff (p * X ^ m) (n + m) = coeff p n := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ← mul_assoc, ← Nat.add_assoc, coeff_mul_X, ih]

private theorem exists_eq_C_add_mul_X (f : OreExtension σ δ) :
    ∃ g : OreExtension σ δ, (∀ j : ℕ, g.coeff j = f.coeff (j + 1)) ∧
      f = C (f.coeff 0) + g * X := by
  let g : OreExtension σ δ := ∑ j ∈ Finset.range f.natDegree, monomial j (f.coeff (j + 1))
  have hg : ∀ j : ℕ, g.coeff j = f.coeff (j + 1) := by
    intro j
    rw [finsetSum_coeff]
    by_cases hj : j < f.natDegree
    · rw [Finset.sum_eq_single j]
      · simp
      · intro m _ hmj
        simp [hmj]
      · intro hmem
        exact absurd (Finset.mem_range.mpr hj) hmem
    · rw [Finset.sum_eq_zero]
      · exact (coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < j + 1)).symm
      · intro m hm
        have hmj : m ≠ j := by
          have hlt := Finset.mem_range.mp hm
          omega
        simp [hmj]
  refine ⟨g, hg, ext fun n ↦ ?_⟩
  cases n with
  | zero => simp
  | succ j => simp [hg j]

end MulX

/-! ### 2. Δ-Subring of Skew-Polynomial Extensions -/

section DeltaSubring

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}
  [Ring.IsTwoPrimal R] [Ring.IsCompatible R (σ : R →+* R)]

/-- Over a `2`-primal `σ`-compatible ring `R`, a skew polynomial `f : OreExtension σ 0` belongs to
`Ring.deltaSubring (OreExtension σ 0)` if and only if `f.coeff 0 ∈ Ring.deltaSubring R` and
`f.coeff i ∈ Ring.primeRadical R` for every `i ≥ 1`. -/
theorem mem_deltaSubring_algHom_iff_of_isTwoPrimal {f : OreExtension σ 0} :
    f ∈ Ring.deltaSubring (OreExtension σ 0) ↔
      f.coeff 0 ∈ Ring.deltaSubring R ∧ ∀ i : ℕ, 1 ≤ i → f.coeff i ∈ Ring.primeRadical R := by
  rw [Ring.mem_deltaSubring_iff, Ring.mem_deltaSubring_iff]
  refine ⟨fun hf ↦ ⟨fun u hu ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨h0, hi⟩ U hU ↦ ?_⟩
  · have hCu : IsUnit (C (σ := σ) (δ := 0) u) := by
      simpa only [CRingHom_eq_C] using hu.map (CRingHom (σ := σ) (δ := 0))
    have hunit0 := (isUnit_iff_isTwoPrimal.mp (hf (C u) hCu)).1
    simpa only [coeff_add, coeff_C, ↓reduceIte] using hunit0
  · have hunit1 := (isUnit_iff_isTwoPrimal.mp (hf 1 isUnit_one)).2 i hi
    have h1i : coeff (1 : OreExtension σ 0) i = 0 := by
      rw [← C_one, coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    simpa only [coeff_add, h1i, add_zero] using hunit1
  · obtain ⟨hU0, hUi⟩ := isUnit_iff_isTwoPrimal.mp hU
    refine isUnit_iff_isTwoPrimal.mpr ⟨?_, fun i hi1 ↦ ?_⟩
    · rw [coeff_add]
      exact h0 (U.coeff 0) hU0
    · rw [coeff_add]
      exact (Ring.primeRadical R).add_mem (hi i hi1) (hUi i hi1)

variable (σ) in
/-- Over a `2`-primal `σ`-compatible ring `R`, `Ring.deltaSubring (OreExtension σ 0)` decomposes as
`C '' Δ(R) + Nil_*(OreExtension σ 0) * X`. -/
theorem deltaSubring_algHom_eq_add_primeRadical_mul_X :
    (Ring.deltaSubring (OreExtension σ 0) : Set (OreExtension σ 0)) =
      {f | ∃ d ∈ Ring.deltaSubring R,
        ∃ g ∈ Ring.primeRadical (OreExtension σ 0), f = C d + g * X} := by
  ext f
  simp only [SetLike.mem_coe, Set.mem_ofPred_eq, mem_deltaSubring_algHom_iff_of_isTwoPrimal]
  refine ⟨fun ⟨hf0, hfi⟩ ↦ ?_, ?_⟩
  · obtain ⟨g, hg, hfeq⟩ := exists_eq_C_add_mul_X f
    refine ⟨f.coeff 0, hf0, g, mem_primeRadical_iff_forall_coeff_mem.mpr fun j ↦ ?_, hfeq⟩
    rw [hg j]
    exact hfi (j + 1) (by omega)
  · rintro ⟨d, hd, g, hg, rfl⟩
    have hgc := mem_primeRadical_iff_forall_coeff_mem.mp hg
    refine ⟨by simpa using hd, fun i hi ↦ ?_⟩
    cases i with
    | zero => omega
    | succ j => simpa using hgc j

end DeltaSubring

section DeltaSubringRingHom

variable {R : Type*} [Ring R] [Ring.IsTwoPrimal R]

/-- Over a `2`-primal `α`-compatible ring `R`, membership `f ∈ Ring.deltaSubring` in
`OreExtension α.toIntAlgHom 0` holds iff `f.coeff 0 ∈ Ring.deltaSubring R` and
`f.coeff i ∈ Ring.primeRadical R` for all `i ≥ 1`. -/
theorem mem_deltaSubring_iff_of_isTwoPrimal {α : R →+* R} [Ring.IsCompatible R α]
    {f : OreExtension α.toIntAlgHom 0} :
    f ∈ Ring.deltaSubring (OreExtension α.toIntAlgHom 0) ↔
      f.coeff 0 ∈ Ring.deltaSubring R ∧ ∀ i : ℕ, 1 ≤ i → f.coeff i ∈ Ring.primeRadical R :=
  mem_deltaSubring_algHom_iff_of_isTwoPrimal

/-- Over a `2`-primal `α`-compatible ring `R`,
`Δ(R[x, α]) = Δ(R) + \mathrm{Nil}_*(R[x, α]) x` holds as an equality of sets in
`OreExtension α.toIntAlgHom 0`. -/
theorem deltaSubring_eq_add_primeRadical_mul_X (α : R →+* R) [Ring.IsCompatible R α] :
    (Ring.deltaSubring (OreExtension α.toIntAlgHom 0) :
        Set (OreExtension α.toIntAlgHom 0)) =
      {f | ∃ d ∈ Ring.deltaSubring R,
        ∃ g ∈ Ring.primeRadical (OreExtension α.toIntAlgHom 0), f = C d + g * X} :=
  deltaSubring_algHom_eq_add_primeRadical_mul_X α.toIntAlgHom

end DeltaSubringRingHom

/-! ### 3. Tripotent Elements of Skew-Polynomial Extensions -/

section Tripotents

section SemiringZeroCoeff

variable {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R] {σ : R →ₐ[k] R}

private theorem coeff_mul_zero_eq (p q : OreExtension σ 0) :
    coeff (p * q) 0 = coeff p 0 * coeff q 0 := by
  rw [coeff_mul_zero_derivation, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    Function.iterate_zero_apply]

private theorem isTripotentElem_coeff_zero {e : OreExtension σ 0} (he : IsTripotentElem e) :
    IsTripotentElem (e.coeff 0) := by
  rw [isTripotentElem_iff, pow_succ, sq, ← coeff_mul_zero_eq, ← coeff_mul_zero_eq, ← sq,
    ← pow_succ, he.eq]

private theorem natDegree_eq_zero_of_isTripotentElem_of_isReduced
    [IsReduced R] [Ring.IsCompatible R (σ : R →+* R)]
    {e : OreExtension σ 0} (he : IsTripotentElem e) :
    e.natDegree = 0 := by
  by_contra hm
  let m : ℕ := e.natDegree
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have htop_zero : coeff (e ^ 3) (m + m + m) = 0 := by
    rw [he.eq]
    exact coeff_eq_zero_of_natDegree_lt (by omega : e.natDegree < m + m + m)
  have htop_cube : coeff (e ^ 3) (m + m + m) =
      e.leadingCoeff * ((σ : R →+* R) : R → R)^[m] e.leadingCoeff *
        ((σ : R →+* R) : R → R)^[2 * m] e.leadingCoeff := by
    rw [pow_succ e 2, sq,
      coeff_mul_add_eq_of_natDegree_le (natDegree_mul_le e e) (le_rfl : e.natDegree ≤ m),
      coeff_mul_degree_add_degree, ← two_mul, ← leadingCoeff_def]
    rfl
  rw [htop_cube, Ring.IsCompatible.mul_iterate_mul_iterate_eq_zero_iff] at htop_zero
  have hlead0 : e.leadingCoeff = 0 := IsReduced.eq_zero _ ⟨3, htop_zero⟩
  exact hm (by rw [leadingCoeff_eq_zero.mp hlead0, natDegree_zero])

end SemiringZeroCoeff

section TwoPrimalTripotents

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}
  [Ring.IsTwoPrimal R] [Ring.IsCompatible R (σ : R →+* R)]

/-- Over a `2`-primal `σ`-compatible ring `R`, if `e : OreExtension σ 0` is tripotent, then
`e.coeff 0` is tripotent and `e.coeff i ∈ Ring.primeRadical R` for every `i ≥ 1`. -/
theorem isTripotentElem_coeff_mem_primeRadical_algHom_of_isTwoPrimal
    {e : OreExtension σ 0} (he : IsTripotentElem e) :
    IsTripotentElem (e.coeff 0) ∧ ∀ i : ℕ, 1 ≤ i → e.coeff i ∈ Ring.primeRadical R := by
  refine ⟨isTripotentElem_coeff_zero he, fun i hi ↦ ?_⟩
  let hσ : ∀ a : R, Ideal.Quotient.mk (Ring.primeRadical R) (σ a) =
      (Ring.quotientPrimeRadicalHom (σ : R →+* R)).toIntAlgHom
        (Ideal.Quotient.mk (Ring.primeRadical R) a) := fun a ↦ by simp
  let hδ : ∀ a : R, Ideal.Quotient.mk (Ring.primeRadical R) ((0 : SigmaDerivation σ) a) =
      (0 : SigmaDerivation (Ring.quotientPrimeRadicalHom (σ : R →+* R)).toIntAlgHom)
        (Ideal.Quotient.mk (Ring.primeRadical R) a) := fun _ ↦ by simp
  let π := mapRingHom (Ideal.Quotient.mk (Ring.primeRadical R)) hσ hδ
  have _ : IsReduced (R ⧸ Ring.primeRadical R) :=
    Ring.isTwoPrimal_iff_isReduced_quotient.mp inferInstance
  have _ : Ring.IsCompatible (R ⧸ Ring.primeRadical R)
      (Ring.quotientPrimeRadicalHom (σ : R →+* R)) :=
    Ring.isCompatible_quotientPrimeRadicalHom (σ : R →+* R)
  have hdeg : (π e).natDegree = 0 :=
    natDegree_eq_zero_of_isTripotentElem_of_isReduced (he.map π)
  have hci : Ideal.Quotient.mk (Ring.primeRadical R) (e.coeff i) = 0 := by
    rw [← coeff_mapRingHom (Ideal.Quotient.mk (Ring.primeRadical R)) hσ hδ e i]
    exact coeff_eq_zero_of_natDegree_lt (by omega : (π e).natDegree < i)
  exact Ideal.Quotient.eq_zero_iff_mem.mp hci

/-- Over a `2`-primal `σ`-compatible ring `R`, if `e : OreExtension σ 0` is tripotent, then
`e.coeff 0` is tripotent and `e.coeff i` is nilpotent for every `i ≥ 1`. -/
theorem isTripotentElem_coeff_algHom_of_isTwoPrimal
    {e : OreExtension σ 0} (he : IsTripotentElem e) :
    IsTripotentElem (e.coeff 0) ∧ ∀ i : ℕ, 1 ≤ i → IsNilpotent (e.coeff i) := by
  obtain ⟨he0, hei⟩ := isTripotentElem_coeff_mem_primeRadical_algHom_of_isTwoPrimal he
  exact ⟨he0, fun i hi ↦ Ring.IsTwoPrimal.mem_primeRadical_iff_isNilpotent.mp (hei i hi)⟩

end TwoPrimalTripotents

section TwoPrimalTripotentsRingHom

variable {R : Type*} [Ring R] [Ring.IsTwoPrimal R] {α : R →+* R} [Ring.IsCompatible R α]

/-- Over a `2`-primal `α`-compatible ring `R`, if `e : OreExtension α.toIntAlgHom 0` is tripotent,
then `e.coeff 0` is tripotent and `e.coeff i ∈ Ring.primeRadical R` for every `i ≥ 1`. -/
theorem isTripotentElem_coeff_mem_primeRadical_of_isTwoPrimal
    {e : OreExtension α.toIntAlgHom 0} (he : IsTripotentElem e) :
    IsTripotentElem (e.coeff 0) ∧ ∀ i : ℕ, 1 ≤ i → e.coeff i ∈ Ring.primeRadical R :=
  isTripotentElem_coeff_mem_primeRadical_algHom_of_isTwoPrimal he

/-- Over a `2`-primal `α`-compatible ring `R`, if `e : OreExtension α.toIntAlgHom 0` is tripotent,
then `e.coeff 0` is tripotent and `e.coeff i` is nilpotent for every `i ≥ 1`. -/
theorem isTripotentElem_coeff_of_isTwoPrimal
    {e : OreExtension α.toIntAlgHom 0} (he : IsTripotentElem e) :
    IsTripotentElem (e.coeff 0) ∧ ∀ i : ℕ, 1 ≤ i → IsNilpotent (e.coeff i) :=
  isTripotentElem_coeff_algHom_of_isTwoPrimal he

end TwoPrimalTripotentsRingHom

end Tripotents

/-! ### 4. SDT Elements of Skew-Polynomial Extensions and Non-SDT Corollaries -/

section SDTSkew

section AlgHomLevel

variable {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] {σ : R →ₐ[k] R}
  [Ring.IsTwoPrimal R] [Ring.IsCompatible R (σ : R →+* R)]

/-- Over a `2`-primal `σ`-compatible ring `R`, every SDT element `f : OreExtension σ 0` has an SDT
constant coefficient `f.coeff 0` and higher coefficients `f.coeff i ∈ Ring.primeRadical R`
for `i ≥ 1`. -/
theorem isSDTElem_imp_coeff_algHom_of_isTwoPrimal
    {f : OreExtension σ 0} (hf : Ring.IsSDTElem f) :
    Ring.IsSDTElem (f.coeff 0) ∧ ∀ i : ℕ, 1 ≤ i → f.coeff i ∈ Ring.primeRadical R := by
  obtain ⟨e, d, hed⟩ := Ring.isSDTElem_iff.mp hf
  obtain ⟨he, hd, hcomm, rfl⟩ := Ring.isSDTRep_iff.mp hed
  obtain ⟨he0, hei⟩ := isTripotentElem_coeff_mem_primeRadical_algHom_of_isTwoPrimal he
  obtain ⟨hd0, hdi⟩ := mem_deltaSubring_algHom_iff_of_isTwoPrimal.mp hd
  have hcomm0 : Commute (e.coeff 0) (d.coeff 0) := by
    rw [Commute, SemiconjBy, ← coeff_mul_zero_eq, ← coeff_mul_zero_eq, hcomm.eq]
  refine ⟨Ring.isSDTElem_iff.mpr ⟨e.coeff 0, d.coeff 0,
    Ring.isSDTRep_iff.mpr ⟨he0, hd0, hcomm0, coeff_add e d 0⟩⟩, fun i hi ↦ ?_⟩
  rw [coeff_add]
  exact (Ring.primeRadical R).add_mem (hei i hi) (hdi i hi)

variable (σ) in
/-- Over a `2`-primal `σ`-compatible ring `R`, every SDT skew polynomial `f : OreExtension σ 0`
decomposes as `C a + g * X` with `Ring.IsSDTElem a` and `∀ i, g.coeff i ∈ Ring.primeRadical R`. -/
theorem setOf_isSDTElem_algHom_subset :
    {f : OreExtension σ 0 | Ring.IsSDTElem f} ⊆
      {f | ∃ a, Ring.IsSDTElem a ∧ ∃ g : OreExtension σ 0,
        (∀ i, g.coeff i ∈ Ring.primeRadical R) ∧ f = C a + g * X} := by
  intro f hf
  obtain ⟨hf0, hfi⟩ := isSDTElem_imp_coeff_algHom_of_isTwoPrimal hf
  obtain ⟨g, hg, hfeq⟩ := exists_eq_C_add_mul_X f
  refine ⟨f.coeff 0, hf0, g, fun j ↦ ?_, hfeq⟩
  rw [hg j]
  exact hfi (j + 1) (by omega)

variable (σ) in
/-- Over any nontrivial `2`-primal `σ`-compatible ring `R`, `OreExtension σ 0` is not an SDT ring
because `X.coeff 1 = 1 ∉ Ring.primeRadical R`. -/
theorem not_isSDTRing_algHom_of_isTwoPrimal [Nontrivial R] :
    ¬ Ring.IsSDTRing (OreExtension σ 0) := fun h ↦ by
  have hX : Ring.IsSDTElem (X : OreExtension σ 0) := Ring.isSDTRing_iff.mp h X
  have h1mem : (1 : R) ∈ Ring.primeRadical R := by
    simpa using (isSDTElem_imp_coeff_algHom_of_isTwoPrimal hX).2 1 le_rfl
  exact not_isNilpotent_one (Ring.IsTwoPrimal.mem_primeRadical_iff_isNilpotent.mp h1mem)

end AlgHomLevel

section RingHomLevel

variable {R : Type*} [Ring R] [Ring.IsTwoPrimal R]

/-- Over a `2`-primal `α`-compatible ring `R`, every SDT element
`f : OreExtension α.toIntAlgHom 0` has an SDT constant coefficient `f.coeff 0` and higher
coefficients `f.coeff i ∈ Ring.primeRadical R` for all `i ≥ 1`. -/
theorem isSDTElem_imp_coeff_of_isTwoPrimal {α : R →+* R} [Ring.IsCompatible R α]
    {f : OreExtension α.toIntAlgHom 0} (hf : Ring.IsSDTElem f) :
    Ring.IsSDTElem (f.coeff 0) ∧ ∀ i : ℕ, 1 ≤ i → f.coeff i ∈ Ring.primeRadical R :=
  isSDTElem_imp_coeff_algHom_of_isTwoPrimal hf

/-- Over a `2`-primal `α`-compatible ring `R`,
`SDT(R[x, α]) ⊆ SDT(R) + \mathrm{Nil}_*(R)[x, α] x` holds in `OreExtension α.toIntAlgHom 0`. -/
theorem setOf_isSDTElem_subset (α : R →+* R) [Ring.IsCompatible R α] :
    {f : OreExtension α.toIntAlgHom 0 | Ring.IsSDTElem f} ⊆
      {f | ∃ a, Ring.IsSDTElem a ∧ ∃ g : OreExtension α.toIntAlgHom 0,
        (∀ i, g.coeff i ∈ Ring.primeRadical R) ∧ f = C a + g * X} :=
  setOf_isSDTElem_algHom_subset α.toIntAlgHom

/-- Over any nontrivial `2`-primal `α`-compatible ring `R`, `OreExtension α.toIntAlgHom 0` is not
an SDT ring. -/
theorem not_isSDTRing_of_isTwoPrimal [Nontrivial R] (α : R →+* R) [Ring.IsCompatible R α] :
    ¬ Ring.IsSDTRing (OreExtension α.toIntAlgHom 0) :=
  not_isSDTRing_algHom_of_isTwoPrimal α.toIntAlgHom

end RingHomLevel

section GeneralOreNotSDT

/-- Over any nontrivial associative unital ring `R`, no Ore extension `OreExtension σ δ` is an SDT
ring (`X - X ^ 3 ∉ Ring.deltaSubring (OreExtension σ δ)`). -/
theorem not_isSDTRing {k R : Type*} [CommSemiring k] [Ring R] [Algebra k R] [Nontrivial R]
    (σ : R →ₐ[k] R) (δ : SigmaDerivation σ) :
    ¬ Ring.IsSDTRing (OreExtension σ δ) := fun h ↦ by
  have hmem : (X - X ^ 3 : OreExtension σ δ) ∈ Ring.deltaSubring (OreExtension σ δ) :=
    Ring.IsSDTRing.sub_pow_three_mem_deltaSubring X
  have hu : IsUnit (1 + (X - X ^ 3) : OreExtension σ δ) :=
    Ring.isUnit_one_add_of_mem_deltaSubring hmem
  obtain ⟨g, hg⟩ := hu.exists_left_inv
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, zero_mul] at hg
    exact zero_ne_one hg
  let m : ℕ := g.natDegree
  have hc := congrArg (fun p : OreExtension σ δ ↦ p.coeff (m + 3)) hg
  have hlhs : coeff (g * (1 + (X - X ^ 3))) (m + 3) = -g.leadingCoeff := by
    have hsplit : g * (1 + (X - X ^ 3)) = g + g * X - g * X ^ 3 := by noncomm_ring
    have hX1 : coeff (g * X) (m + 3) = 0 := by
      rw [show m + 3 = (m + 2) + 1 by omega, coeff_mul_X]
      exact coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < m + 2)
    rw [hsplit, coeff_sub, coeff_add, coeff_eq_zero_of_natDegree_lt (by omega), hX1, zero_add,
      coeff_mul_X_pow, zero_sub, leadingCoeff_def]
  have hrhs : coeff (1 : OreExtension σ δ) (m + 3) = 0 := by
    rw [← C_one, coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  rw [hlhs, hrhs, neg_eq_zero] at hc
  exact hg_ne (leadingCoeff_eq_zero.mp hc)

end GeneralOreNotSDT

end SDTSkew

end

end OreExtension

/-! ### 5. Concrete Noncommutative `2`-Primal Compatible Skew-Polynomial Witness -/

namespace DualNumber

open TauCeti OreExtension

section NegEpsRingHom

variable {A : Type*} [CommRing A]

/-- The sign-flipping ring involution `a + b ε ↦ a - b ε` on `DualNumber A`. -/
@[expose] def negEpsRingHom : DualNumber A →+* DualNumber A where
  toFun x := TrivSqZeroExt.inl x.fst - TrivSqZeroExt.inr x.snd
  map_one' := by ext <;> simp
  map_mul' x y := by
    ext
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, sub_zero]
    · simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, sub_zero, zero_sub]
      ring
  map_zero' := by ext <;> simp
  map_add' x y := by
    ext
    · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, sub_zero]
    · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_sub]
      abel

/-- Definitional action of `DualNumber.negEpsRingHom`. -/
theorem negEpsRingHom_def (x : DualNumber A) :
    negEpsRingHom x = TrivSqZeroExt.inl x.fst - TrivSqZeroExt.inr x.snd :=
  rfl

/-- `DualNumber.negEpsRingHom` fixes the scalar component `fst`. -/
@[simp, grind =]
theorem negEpsRingHom_fst (x : DualNumber A) :
    (negEpsRingHom x).fst = x.fst := by
  simp [negEpsRingHom_def]

/-- `DualNumber.negEpsRingHom` negates the dual component `snd`. -/
@[simp, grind =]
theorem negEpsRingHom_snd (x : DualNumber A) :
    (negEpsRingHom x).snd = -x.snd := by
  simp [negEpsRingHom_def]

/-- `DualNumber.negEpsRingHom` sends `DualNumber.eps` to `-DualNumber.eps`. -/
@[simp, grind =]
theorem negEpsRingHom_eps :
    negEpsRingHom (DualNumber.eps : DualNumber A) = -DualNumber.eps := by
  ext <;> simp

/-- `DualNumber.negEpsRingHom` is an involution (`negEpsRingHom (negEpsRingHom x) = x`). -/
@[simp, grind =]
theorem negEpsRingHom_involutive (x : DualNumber A) :
    negEpsRingHom (negEpsRingHom x) = x := by
  ext <;> simp

end NegEpsRingHom

section ZModFourWitness

private lemma zmod_four_mul_eq_zero_cases {a b : ZMod 4} (hab : a * b = 0) :
    a = 0 ∨ b = 0 ∨ (a = 2 ∧ b = 2) := by
  revert a b hab
  decide

private lemma mul_negEps_eq_zero_of_mul_eq_zero {x y : DualNumber (ZMod 4)} (hxy : x * y = 0) :
    x * negEpsRingHom y = 0 := by
  have hfst : x.fst * y.fst = 0 := by simpa using congrArg TrivSqZeroExt.fst hxy
  have hsnd : x.fst * y.snd + x.snd * y.fst = 0 := by
    simpa [DualNumber.snd_mul] using congrArg TrivSqZeroExt.snd hxy
  ext
  · simpa using hfst
  · simp only [DualNumber.snd_mul, negEpsRingHom_fst, negEpsRingHom_snd, TrivSqZeroExt.snd_zero]
    rcases zmod_four_mul_eq_zero_cases hfst with hx0 | hy0 | ⟨hx2, hy2⟩
    · simp only [hx0, zero_mul, zero_add] at hsnd ⊢
      exact hsnd
    · simp only [hy0, mul_zero, add_zero] at hsnd ⊢
      rw [mul_neg, hsnd, neg_zero]
    · have h2neg : (2 : ZMod 4) = -2 := by decide
      rw [hx2, hy2, mul_neg, ← neg_mul, ← h2neg]
      simpa only [hx2, hy2] using hsnd

/-- On `DualNumber (ZMod 4)`, the sign-flipping ring endomorphism `DualNumber.negEpsRingHom` is
compatible (`x * y = 0 ↔ x * negEpsRingHom y = 0`). -/
instance instIsCompatibleNegEpsRingHomZModFour :
    Ring.IsCompatible (DualNumber (ZMod 4)) (negEpsRingHom (A := ZMod 4)) where
  mul_map_eq_zero_iff {x y} :=
    ⟨mul_negEps_eq_zero_of_mul_eq_zero, fun h ↦ by
      simpa only [negEpsRingHom_involutive] using mul_negEps_eq_zero_of_mul_eq_zero h⟩

/-- Theorem alias for compatibility of `DualNumber.negEpsRingHom` on `DualNumber (ZMod 4)`. -/
theorem isCompatible_negEpsRingHom_zmod_four :
    Ring.IsCompatible (DualNumber (ZMod 4)) (negEpsRingHom (A := ZMod 4)) :=
  inferInstance

/-- On `DualNumber (ZMod 4)`, `DualNumber.negEpsRingHom` is distinct from the identity ring
endomorphism (`negEpsRingHom ε = -ε ≠ ε`). -/
theorem negEpsRingHom_zmod_four_ne_id :
    negEpsRingHom (A := ZMod 4) ≠ RingHom.id (DualNumber (ZMod 4)) := fun h ↦ by
  have heps := congrArg (fun φ : DualNumber (ZMod 4) →+* DualNumber (ZMod 4) ↦
    (φ DualNumber.eps).snd) h
  simp only [negEpsRingHom_snd, snd_eps, RingHom.id_apply] at heps
  exact (by decide : (-1 : ZMod 4) ≠ 1) heps

/-- In `OreExtension (negEpsRingHom (A := ZMod 4)).toIntAlgHom 0`, `X` and `C DualNumber.eps` do
not commute, witnessing genuine noncommutativity of the skew-polynomial extension. -/
theorem not_comm_oreExtension_negEps_zmod_four :
    let α : DualNumber (ZMod 4) →+* DualNumber (ZMod 4) := negEpsRingHom
    (X : OreExtension α.toIntAlgHom 0) * C DualNumber.eps ≠ C DualNumber.eps * X := by
  intro α hcomm
  have hc1 := congrArg (fun p : OreExtension α.toIntAlgHom 0 ↦ (p.coeff 1).snd) hcomm
  rw [X_mul_C_zero, ← pow_one (X : OreExtension α.toIntAlgHom 0), C_mul_X_pow_eq_monomial,
    C_mul_X_pow_eq_monomial] at hc1
  simp only [coeff_monomial, ↓reduceIte, RingHom.toIntAlgHom_coe, α, negEpsRingHom_snd,
    snd_eps] at hc1
  exact (by decide : (-1 : ZMod 4) ≠ 1) hc1

private lemma two_mem_deltaSubring_dualNumber_zmod_four :
    (2 : DualNumber (ZMod 4)) ∈ Ring.deltaSubring (DualNumber (ZMod 4)) := by
  have h2nil : IsNilpotent (2 : DualNumber (ZMod 4)) :=
    ⟨2, by ext <;> decide⟩
  have h2pr : (2 : DualNumber (ZMod 4)) ∈ Ring.primeRadical (DualNumber (ZMod 4)) :=
    Ring.IsTwoPrimal.mem_primeRadical_of_isNilpotent h2nil
  have h2jac : (2 : DualNumber (ZMod 4)) ∈ Ring.jacobson (DualNumber (ZMod 4)) :=
    Ring.primeRadical_le_upperNilradical (DualNumber (ZMod 4)) h2pr |>
      Ring.upperNilradical_le_jacobson (DualNumber (ZMod 4))
  exact Ring.mem_deltaSubring_of_mem_jacobson h2jac

/-- Joint intended-domain non-vacuity witness on `R = DualNumber (ZMod 4)` and
`α = DualNumber.negEpsRingHom`: `R` is nontrivial, non-reduced, `2`-primal, and `α`-compatible with
`α ≠ RingHom.id R`; `OreExtension α.toIntAlgHom 0` is genuinely noncommutative and not an SDT ring,
yet simultaneously contains the non-constant tripotent `1 + C (2 * ε) * X`, the non-constant
Δ-element `C 2 + C ε * X`, and their commuting sum as a non-constant SDT element. -/
theorem skew_sdt_witness_zmod_four :
    let R := DualNumber (ZMod 4)
    let α : R →+* R := negEpsRingHom
    let e : OreExtension α.toIntAlgHom 0 := 1 + C (2 * DualNumber.eps) * X
    let d : OreExtension α.toIntAlgHom 0 := C 2 + C DualNumber.eps * X
    Nontrivial R ∧
      ¬ IsReduced R ∧
      Ring.IsTwoPrimal R ∧
      Ring.IsCompatible R α ∧
      α ≠ RingHom.id R ∧
      ((X : OreExtension α.toIntAlgHom 0) * C DualNumber.eps ≠ C DualNumber.eps * X) ∧
      IsTripotentElem e ∧ e.coeff 1 ≠ 0 ∧
      d ∈ Ring.deltaSubring (OreExtension α.toIntAlgHom 0) ∧ d.coeff 0 ≠ 0 ∧ d.coeff 1 ≠ 0 ∧
      Ring.IsSDTRep (e + d) e d ∧ Ring.IsSDTElem (e + d) ∧
      (e + d).coeff 0 ≠ 0 ∧ (e + d).coeff 1 ≠ 0 ∧
      ¬ Ring.IsSDTRing (OreExtension α.toIntAlgHom 0) := by
  intro R α e d
  have hntR : Nontrivial R :=
    ⟨⟨0, 1, fun h ↦ (by decide : (0 : ZMod 4) ≠ 1) (congrArg TrivSqZeroExt.fst h)⟩⟩
  have hnot_red : ¬ IsReduced R := fun hred ↦ by
    have he0 : (DualNumber.eps : R) = 0 := hred.eq_zero _ ⟨2, DualNumber.eps_pow_two⟩
    exact (by decide : (1 : ZMod 4) ≠ 0) (congrArg TrivSqZeroExt.snd he0)
  let z : R := 2 * DualNumber.eps
  have hz_ne : z ≠ 0 := fun hz0 ↦
    (by decide : ((2 * DualNumber.eps : DualNumber (ZMod 4)).snd : ZMod 4) ≠ 0)
      (congrArg TrivSqZeroExt.snd hz0)
  have he_eq : e = C 1 + monomial 1 z := by
    dsimp only [e, z]
    rw [C_one, ← pow_one (X : OreExtension α.toIntAlgHom 0), C_mul_X_pow_eq_monomial]
  have hd_eq : d = C 2 + monomial 1 DualNumber.eps := by
    dsimp only [d]
    rw [← pow_one (X : OreExtension α.toIntAlgHom 0), C_mul_X_pow_eq_monomial]
  have hz_add : z + z = 0 := by ext <;> decide
  have hz_mul_az : z * α z = 0 := by ext <;> decide
  have he_sq : e * e = 1 := by
    rw [he_eq]
    calc (C 1 + monomial (σ := α.toIntAlgHom) (δ := 0) 1 z) * (C 1 + monomial 1 z)
        = C 1 * C 1 + C 1 * monomial 1 z +
            monomial 1 z * C 1 + monomial 1 z * monomial 1 z := by noncomm_ring
      _ = C 1 + (monomial 1 z + monomial 1 z) + monomial 2 (z * α z) := by
          rw [← C_mul, mul_one, C_mul_monomial, one_mul, ← monomial_zero_left 1,
            monomial_mul_monomial_zero, Function.iterate_one, RingHom.toIntAlgHom_coe,
            map_one α, mul_one, monomial_zero_left, monomial_mul_monomial_zero]
          dsimp only [Function.iterate_one, RingHom.toIntAlgHom_coe]
          abel
      _ = 1 := by
          rw [← map_add (monomial 1), hz_add, hz_mul_az, map_zero, map_zero, C_one,
            add_zero, add_zero]
  have he_tri : IsTripotentElem e := by
    rw [isTripotentElem_iff, pow_succ, sq, he_sq, one_mul]
  have he_c1 : e.coeff 1 = z := by
    rw [he_eq, coeff_add, coeff_C, coeff_monomial]
    simp
  have hd_c0 : d.coeff 0 = 2 := by
    rw [hd_eq, coeff_add, coeff_C, coeff_monomial]
    simp
  have hd_c1 : d.coeff 1 = DualNumber.eps := by
    rw [hd_eq, coeff_add, coeff_C, coeff_monomial]
    simp
  have hd_delta : d ∈ Ring.deltaSubring (OreExtension α.toIntAlgHom 0) := by
    rw [mem_deltaSubring_iff_of_isTwoPrimal, hd_c0]
    refine ⟨two_mem_deltaSubring_dualNumber_zmod_four, fun i hi ↦ ?_⟩
    rcases eq_or_lt_of_le hi with rfl | hgt
    · rw [hd_c1]
      exact Ring.IsTwoPrimal.mem_primeRadical_of_isNilpotent ⟨2, DualNumber.eps_pow_two⟩
    · have hdi : d.coeff i = 0 := by
        rw [hd_eq, coeff_add, coeff_C, coeff_monomial,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), add_zero]
      rw [hdi]
      exact (Ring.primeRadical R).zero_mem
  have hcomm_ed : Commute e d := by
    have hz_d : monomial (σ := α.toIntAlgHom) (δ := 0) 1 z * d = 0 := by
      have hza2 : z * (α.toIntAlgHom : R → R) 2 = 0 := by ext <;> decide
      have hzae : z * (α.toIntAlgHom : R → R) DualNumber.eps = 0 := by ext <;> decide
      rw [hd_eq, mul_add, ← monomial_zero_left (2 : R), monomial_mul_monomial_zero,
        monomial_mul_monomial_zero]
      simp only [Function.iterate_one, hza2, hzae, map_zero, add_zero]
    have hd_z : d * monomial (σ := α.toIntAlgHom) (δ := 0) 1 z = 0 := by
      have h2z : (2 : R) * z = 0 := by ext <;> decide
      have heaz : (DualNumber.eps : R) * (α.toIntAlgHom : R → R) z = 0 := by ext <;> decide
      rw [hd_eq, add_mul, C_mul_monomial, monomial_mul_monomial_zero]
      simp only [Function.iterate_one, h2z, heaz, map_zero, add_zero]
    have he1 : e = 1 + monomial 1 z := by rw [he_eq, C_one]
    rw [Commute, SemiconjBy]
    calc e * d = (1 + monomial 1 z) * d := by rw [he1]
      _ = d := by rw [add_mul, one_mul, hz_d, add_zero]
      _ = d * (1 + monomial 1 z) := by rw [mul_add, mul_one, hd_z, add_zero]
      _ = d * e := by rw [← he1]
  have hrep : Ring.IsSDTRep (e + d) e d :=
    Ring.isSDTRep_iff.mpr ⟨he_tri, hd_delta, hcomm_ed, rfl⟩
  have he_c0 : e.coeff 0 = 1 := by
    rw [he_eq, coeff_add, coeff_C, coeff_monomial]
    simp
  have hed_c0_ne : (e + d).coeff 0 ≠ 0 := by
    rw [coeff_add, he_c0, hd_c0]
    exact fun h0 ↦
      (by decide : (((1 + 2 : DualNumber (ZMod 4)).fst) : ZMod 4) ≠ 0)
        (congrArg TrivSqZeroExt.fst h0)
  have hed_c1_ne : (e + d).coeff 1 ≠ 0 := by
    rw [coeff_add, he_c1, hd_c1]
    exact fun h0 ↦
      (by decide : (((2 * DualNumber.eps + DualNumber.eps : DualNumber (ZMod 4)).snd) : ZMod 4) ≠ 0)
        (congrArg TrivSqZeroExt.snd h0)
  have hd_c0_ne : d.coeff 0 ≠ 0 := by
    rw [hd_c0]
    exact fun h0 ↦
      (by decide : (((2 : DualNumber (ZMod 4)).fst) : ZMod 4) ≠ 0)
        (congrArg TrivSqZeroExt.fst h0)
  have hd_c1_ne : d.coeff 1 ≠ 0 := by
    rw [hd_c1]
    exact fun h0 ↦
      (by decide : (((DualNumber.eps : DualNumber (ZMod 4)).snd) : ZMod 4) ≠ 0)
        (congrArg TrivSqZeroExt.snd h0)
  exact ⟨hntR, hnot_red, inferInstance, inferInstance,
    negEpsRingHom_zmod_four_ne_id, not_comm_oreExtension_negEps_zmod_four,
    he_tri, he_c1 ▸ hz_ne, hd_delta, hd_c0_ne, hd_c1_ne, hrep,
    Ring.isSDTElem_iff.mpr ⟨e, d, hrep⟩, hed_c0_ne, hed_c1_ne,
    not_isSDTRing_of_isTwoPrimal α⟩

end ZModFourWitness

end DualNumber

end Papers.arxiv_2501_14632
