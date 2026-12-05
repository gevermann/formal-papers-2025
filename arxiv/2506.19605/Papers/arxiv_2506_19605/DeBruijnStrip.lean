module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ming Hsuan Kang, Yu Hsuan Hsieh, "De Bruijn
   Tori Without Zeros: A Field-Theoretic Perspective", arXiv:2506.19605 (v1),
   https://arxiv.org/abs/2506.19605v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Finite.Trace

/-!
# Nonzero De Bruijn Sequences, De Bruijn Strips, and Algebraic De Bruijn Tori

This module formalizes multiplicative primitive elements, nonzero De Bruijn sequences, general
De Bruijn strips, and algebraic De Bruijn tori from Ming Hsuan Kang and Yu Hsuan Hsieh,
*De Bruijn Tori Without Zeros: A Field-Theoretic Perspective* (`arXiv:2506.19605v1`).

## Main declarations

* **Primitive elements**: `IsPrimitiveElement`, `isPrimitiveElement_iff_orderOf_eq`,
  `exists_isPrimitiveElement`, `IsPrimitiveElement.finPowEquiv`,
  `IsPrimitiveElement.adjoin_eq_top`, `IsPrimitiveElement.natDegree_minpoly`,
  `IsPrimitiveElement.powerBasis`.
* **Nonzero De Bruijn sequences**: `deBruijnSeq`, `traceDeBruijnSeq`, `shiftSeq`,
  `deBruijnCoordMap`, `deBruijnCoordLinearEquiv`, `deBruijnWindow`, `deBruijnWindowEquiv`,
  `deBruijnFeedbackVec`, `deBruijnSeq_add_finrank`, `eq_deBruijnSeq_of_recurrence`,
  `trace_ne_zero`, `existsUnique_mul_trace_eq`, `existsUnique_shift_eq_traceDeBruijnSeq`,
  `natCard_nonzero_dual`, `injective_shiftSeq_traceDeBruijnSeq`.
* **De Bruijn strips**: `deBruijnStrip`, `deBruijnStripWindow`, `deBruijnStripWindowEquiv`.
* **Algebraic De Bruijn tori**: `torusShift`, `bijective_torusShift`, `torusShiftEquiv`,
  `deBruijnTorusElem`, `deBruijnTorusElem_torusShift`, `pos_left_of_mul_eq_card_sub_one`,
  `pos_right_of_mul_eq_card_sub_one`, `bijective_deBruijnTorusElem`, `deBruijnTorusElemEquiv`,
  `deBruijnTorus`, `traceDeBruijnTorus`, `existsUnique_torusShift_eq_traceDeBruijnTorus`.

## Source correspondence

* `DeBruijn_Torus.tex` (`arXiv:2506.19605v1`):
  * Section 2.1 (lines 57--97): `IsPrimitiveElement`, `deBruijnSeq`, `traceDeBruijnSeq`,
    `deBruijnCoordLinearEquiv`, `deBruijnWindowEquiv`, `deBruijnFeedbackVec`,
    `deBruijnSeq_add_finrank`, `existsUnique_shift_eq_traceDeBruijnSeq`, `natCard_nonzero_dual`,
    `injective_shiftSeq_traceDeBruijnSeq`.
  * Section 2.2 (lines 100--105): `deBruijnStrip`, `deBruijnStripWindowEquiv`.
  * Section 3.1 (`\label{construction}`, lines 136--155) and Section 3.4 (lines 300--304):
    `torusShift`, `deBruijnTorusElem`, `bijective_deBruijnTorusElem`, `deBruijnTorusElemEquiv`,
    `deBruijnTorus`, `traceDeBruijnTorus`, `existsUnique_torusShift_eq_traceDeBruijnTorus`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_19605

open Polynomial FiniteField

/-! ### 1. Multiplicative Primitive Elements -/

section PrimitiveElement

/-- An element `α` of a field `E` is a multiplicative primitive element if `α ≠ 0` and every
nonzero element of `E` is a natural-number power of `α`. -/
def IsPrimitiveElement (E : Type*) [Field E] (α : E) : Prop :=
  α ≠ 0 ∧ ∀ x : E, x ≠ 0 → ∃ k : ℕ, α ^ k = x
theorem isPrimitiveElement_def (E : Type*) [Field E] (α : E) :
    IsPrimitiveElement E α = (α ≠ 0 ∧ ∀ x : E, x ≠ 0 → ∃ k : ℕ, α ^ k = x) := by rfl
@[grind =] theorem isPrimitiveElement_iff {E : Type*} [Field E] {α : E} :
    IsPrimitiveElement E α ↔ α ≠ 0 ∧ ∀ x : E, x ≠ 0 → ∃ k : ℕ, α ^ k = x := by rfl
/-- A multiplicative primitive element of a field is nonzero. -/
theorem IsPrimitiveElement.ne_zero {E : Type*} [Field E] {α : E}
    (hα : IsPrimitiveElement E α) : α ≠ 0 := hα.1
/-- A multiplicative primitive element of a field is a unit. -/
theorem IsPrimitiveElement.isUnit {E : Type*} [Field E] {α : E}
    (hα : IsPrimitiveElement E α) : IsUnit α := hα.ne_zero.isUnit
/-- Every nonzero element of `E` is a natural-number power of a primitive element `α`. -/
theorem IsPrimitiveElement.exists_pow_eq {E : Type*} [Field E] {α : E}
    (hα : IsPrimitiveElement E α) {x : E} (hx : x ≠ 0) : ∃ k : ℕ, α ^ k = x := hα.2 x hx

/-- A multiplicative primitive element `α` of a field `E` generates `E` over any subfield `F`. -/
theorem IsPrimitiveElement.adjoin_eq_top {F E : Type*} [Field F] [Field E] [Algebra F E]
    {α : E} (hα : IsPrimitiveElement E α) : IntermediateField.adjoin F {α} = ⊤ := by
  ext x; simp only [IntermediateField.mem_top, iff_true]
  by_cases hx : x = 0
  · exact hx ▸ zero_mem _
  · obtain ⟨k, rfl⟩ := hα.2 x hx; exact pow_mem (IntermediateField.mem_adjoin_simple_self F α) k

end PrimitiveElement

section FinitePrimitiveElement
variable {E : Type*} [Field E] [Finite E]

/-- In a finite field `E`, `α` is primitive iff `orderOf α = Nat.card E - 1`. -/
theorem isPrimitiveElement_iff_orderOf_eq {α : E} :
    IsPrimitiveElement E α ↔ orderOf α = Nat.card E - 1 := by
  have hcard_pos : 0 < Nat.card E - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  refine ⟨fun hα ↦ ?_, fun hord ↦ ?_⟩
  · let u : Eˣ := Units.mk0 α hα.ne_zero
    have htop : Subgroup.zpowers u = ⊤ := eq_top_iff.mpr fun v _ ↦ by
      obtain ⟨k, hk⟩ := hα.2 v v.ne_zero; exact ⟨(k : ℤ), Units.ext (by simpa [u] using hk)⟩
    have hord : orderOf u = Nat.card E - 1 := by
      rw [← Nat.card_zpowers, htop, Subgroup.card_top, Nat.card_units]
    rwa [← orderOf_units] at hord
  · have hα0 : α ≠ 0 := by rintro rfl; rw [orderOf_zero] at hord; omega
    refine ⟨hα0, fun x hx ↦ ?_⟩
    let u : Eˣ := Units.mk0 α hα0
    have hu_ord : orderOf u = Nat.card Eˣ := by rw [← orderOf_units, Nat.card_units]; exact hord
    let f : Fin (orderOf u) → Eˣ := fun i ↦ u ^ i.1
    have hinj : Function.Injective f := fun i j hij ↦ Fin.ext (pow_injOn_Iio_orderOf i.2 j.2 hij)
    obtain ⟨i, hi⟩ := ((Nat.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by simp [hu_ord]⟩).2 (Units.mk0 x hx)
    exact ⟨i.1, congrArg Units.val hi⟩

variable (E) in
/-- Every finite field possesses a multiplicative primitive element, as its unit group is cyclic. -/
theorem exists_isPrimitiveElement : ∃ α : E, IsPrimitiveElement E α := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Eˣ)
  have htop : Subgroup.zpowers u = ⊤ := eq_top_iff.mpr fun v _ ↦ hu v
  refine ⟨u, isPrimitiveElement_iff_orderOf_eq.mpr ?_⟩
  rw [orderOf_units, ← Nat.card_zpowers, htop, Subgroup.card_top, Nat.card_units]

/-- For a primitive element `α` of `E`, `α ^ (Nat.card E - 1) = 1`. -/
theorem IsPrimitiveElement.pow_card_sub_one {α : E} (hα : IsPrimitiveElement E α) :
    α ^ (Nat.card E - 1) = 1 := by
  rw [← isPrimitiveElement_iff_orderOf_eq.mp hα, pow_orderOf_eq_one]
/-- Powers of a primitive element depend only on the exponent modulo `Nat.card E - 1`. -/
theorem IsPrimitiveElement.pow_mod_card_sub_one {α : E} (hα : IsPrimitiveElement E α) (k : ℕ) :
    α ^ (k % (Nat.card E - 1)) = α ^ k := by
  rw [← isPrimitiveElement_iff_orderOf_eq.mp hα, pow_mod_orderOf]
/-- Two powers of `α` are equal iff their exponents are congruent modulo `Nat.card E - 1`. -/
theorem IsPrimitiveElement.pow_eq_pow_iff_modeq {α : E} (hα : IsPrimitiveElement E α) {i j : ℕ} :
    α ^ i = α ^ j ↔ i ≡ j [MOD (Nat.card E - 1)] := by
  let u : Eˣ := Units.mk0 α hα.ne_zero
  have hpow : ∀ k : ℕ, α ^ k = ((u ^ k : Eˣ) : E) := fun k ↦ (Units.val_pow_eq_pow_val u k).symm
  have hu : orderOf u = Nat.card E - 1 := by
    rw [← orderOf_units, Units.val_mk0, isPrimitiveElement_iff_orderOf_eq.mp hα]
  rw [hpow i, hpow j, ← Units.ext_iff, pow_eq_pow_iff_modEq, hu]

/-- Explicit bijection `Fin (Nat.card E - 1) ≃ {x : E // x ≠ 0}` sending `i` to `α ^ i.1`. -/
noncomputable def IsPrimitiveElement.finPowEquiv {α : E} (hα : IsPrimitiveElement E α) :
    Fin (Nat.card E - 1) ≃ {x : E // x ≠ 0} :=
  Equiv.ofBijective (fun i ↦ ⟨α ^ i.1, pow_ne_zero _ hα.ne_zero⟩) <| by
    refine ⟨fun i j hij ↦ Fin.ext
      ((hα.pow_eq_pow_iff_modeq.mp (Subtype.mk.inj hij)).eq_of_lt_of_lt i.2 j.2),
      fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨k, rfl⟩ := hα.2 x hx
    exact ⟨⟨k % (Nat.card E - 1), Nat.mod_lt k (Nat.sub_pos_of_lt Finite.one_lt_card)⟩,
      Subtype.ext (hα.pow_mod_card_sub_one k)⟩
theorem IsPrimitiveElement.finPowEquiv_def {α : E} (hα : IsPrimitiveElement E α)
    (i : Fin (Nat.card E - 1)) : hα.finPowEquiv i = ⟨α ^ i.1, pow_ne_zero _ hα.ne_zero⟩  := by rfl
@[simp, grind =] theorem IsPrimitiveElement.coe_finPowEquiv_apply {α : E}
    (hα : IsPrimitiveElement E α) (i : Fin (Nat.card E - 1)) :
    (hα.finPowEquiv i : E) = α ^ i.1  := by rfl

variable (E) in
/-- When `s * t = Nat.card E - 1` for a finite field `E`, the row count `s` is positive. -/
theorem pos_left_of_mul_eq_card_sub_one {s t : ℕ} (hst : s * t = Nat.card E - 1) : 0 < s := by
  have hpos : 0 < Nat.card E - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  rw [← hst] at hpos; exact Nat.pos_of_mul_pos_right hpos

variable (E) in
/-- When `s * t = Nat.card E - 1` for a finite field `E`, the column count `t` is positive. -/
theorem pos_right_of_mul_eq_card_sub_one {s t : ℕ} (hst : s * t = Nat.card E - 1) : 0 < t := by
  have hpos : 0 < Nat.card E - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  rw [← hst] at hpos; exact Nat.pos_of_mul_pos_left hpos

end FinitePrimitiveElement

section ExtensionPrimitiveElement
variable {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]

/-- Any multiplicative primitive element `α` of a finite field `E` is integral over `F`. -/
theorem IsPrimitiveElement.isIntegral {α : E} (hα : IsPrimitiveElement E α) : IsIntegral F α :=
  ⟨X ^ (Nat.card E - 1) - 1, monic_X_pow_sub_C 1 (Nat.sub_ne_zero_of_lt Finite.one_lt_card),
    by simp [hα.pow_card_sub_one]⟩
/-- The minimal polynomial over `F` of a primitive element `α` of `E` has degree `finrank F E`. -/
theorem IsPrimitiveElement.natDegree_minpoly {α : E} (hα : IsPrimitiveElement E α) :
    (minpoly F α).natDegree = Module.finrank F E := by
  have hfin := IntermediateField.adjoin.finrank (hα.isIntegral (F := F))
  rw [hα.adjoin_eq_top, IntermediateField.finrank_top'] at hfin; exact hfin.symm

variable (F) in
/-- Canonical power basis `1, α, ..., α ^ (finrank F E - 1)` of `E` over `F` generated by `α`. -/
@[expose] noncomputable def IsPrimitiveElement.powerBasis {α : E} (hα : IsPrimitiveElement E α) :
    PowerBasis F E where
  gen := α
  dim := Module.finrank F E
  basis := (((IntermediateField.adjoin.powerBasis (hα.isIntegral (F := F))).map
    ((IntermediateField.equivOfEq hα.adjoin_eq_top).trans
      IntermediateField.topEquiv)).basis).reindex (finCongr hα.natDegree_minpoly)
  basis_eq_pow i := by
    simp only [Module.Basis.reindex_apply, PowerBasis.coe_basis, PowerBasis.map_gen,
      AlgEquiv.trans_apply, IntermediateField.adjoin.powerBasis_gen]; rfl
@[simp] theorem IsPrimitiveElement.powerBasis_gen {α : E} (hα : IsPrimitiveElement E α) :
    (hα.powerBasis F).gen = α  := by rfl
@[simp] theorem IsPrimitiveElement.powerBasis_dim {α : E} (hα : IsPrimitiveElement E α) :
    (hα.powerBasis F).dim = Module.finrank F E  := by rfl
/-- Evaluation of `(hα.powerBasis F).basis` at `i`. -/
theorem IsPrimitiveElement.powerBasis_basis_apply {α : E} (hα : IsPrimitiveElement E α)
    (i : Fin (Module.finrank F E)) : (hα.powerBasis F).basis i = α ^ i.1 :=
  (hα.powerBasis F).basis_eq_pow i

end ExtensionPrimitiveElement

/-! ### 2. Algebraic Construction of Nonzero De Bruijn Sequences -/

section DeBruijnSeq
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- The nonzero De Bruijn sequence `i ↦ ψ (α ^ i)` over `F` attached to `ψ : E →ₗ[F] F` and `α`. -/
def deBruijnSeq (ψ : E →ₗ[F] F) (α : E) (i : ℕ) : F := ψ (α ^ i)
theorem deBruijnSeq_def (ψ : E →ₗ[F] F) (α : E) : deBruijnSeq ψ α = fun i ↦ ψ (α ^ i)  := by rfl
@[simp, grind =] theorem deBruijnSeq_apply (ψ : E →ₗ[F] F) (α : E) (i : ℕ) :
    deBruijnSeq ψ α i = ψ (α ^ i)  := by rfl
/-- Periodicity of `deBruijnSeq ψ α` with period `Nat.card E - 1`. -/
theorem deBruijnSeq_add_card_sub_one [Finite E] {α : E} (hα : IsPrimitiveElement E α)
    (ψ : E →ₗ[F] F) (i : ℕ) : deBruijnSeq ψ α (i + (Nat.card E - 1)) = deBruijnSeq ψ α i := by
  simp [pow_add, hα.pow_card_sub_one]
/-- Index reduction of `deBruijnSeq ψ α` modulo `Nat.card E - 1`. -/
theorem deBruijnSeq_mod_card_sub_one [Finite E] {α : E} (hα : IsPrimitiveElement E α)
    (ψ : E →ₗ[F] F) (i : ℕ) : deBruijnSeq ψ α (i % (Nat.card E - 1)) = deBruijnSeq ψ α i := by
  simp [hα.pow_mod_card_sub_one]

/-- Forward shift of a sequence `s : ℕ → β` by `r` positions: `i ↦ s (i + r)`. -/
def shiftSeq {β : Type*} (r : ℕ) (s : ℕ → β) (i : ℕ) : β := s (i + r)
theorem shiftSeq_def {β : Type*} (r : ℕ) (s : ℕ → β) : shiftSeq r s = fun i ↦ s (i + r)  := by rfl
@[simp, grind =] theorem shiftSeq_apply {β : Type*} (r : ℕ) (s : ℕ → β) (i : ℕ) :
    shiftSeq r s i = s (i + r)  := by rfl
@[simp] theorem shiftSeq_zero {β : Type*} (s : ℕ → β) : shiftSeq 0 s = s := by ext i; simp
/-- Shifting a sequence successively by `r₂` and `r₁` shifts by `r₁ + r₂`. -/
theorem shiftSeq_shiftSeq {β : Type*} (r₁ r₂ : ℕ) (s : ℕ → β) :
    shiftSeq r₁ (shiftSeq r₂ s) = shiftSeq (r₁ + r₂) s := by
  ext i; simp [Nat.add_assoc, Nat.add_comm r₁ r₂]

section ExplicitBase
variable (F)
/-- The standard trace De Bruijn sequence `i ↦ Tr_{E/F}(α ^ i)` over `F`. -/
noncomputable def traceDeBruijnSeq (α : E) (i : ℕ) : F := deBruijnSeq (Algebra.trace F E) α i
theorem traceDeBruijnSeq_def (α : E) :
    traceDeBruijnSeq F α = deBruijnSeq (Algebra.trace F E) α := by rfl
@[simp, grind =] theorem traceDeBruijnSeq_apply (α : E) (i : ℕ) :
    traceDeBruijnSeq F α i = Algebra.trace F E (α ^ i)  := by rfl
/-- Evaluating the `r`-shifted trace De Bruijn sequence at `i` gives `Tr_{E/F}(α ^ (r + i))`. -/
theorem shiftSeq_traceDeBruijnSeq_apply (r : ℕ) (α : E) (i : ℕ) :
    shiftSeq r (traceDeBruijnSeq F α) i = Algebra.trace F E (α ^ (r + i)) := by simp [Nat.add_comm]
/-- Feedback vector `(-c_0, ..., -c_{n-1})` formed from negated coefficients of `minpoly F α`. -/
noncomputable def deBruijnFeedbackVec (α : E) : Fin (Module.finrank F E) → F :=
  fun k ↦ -(minpoly F α).coeff k.1
theorem deBruijnFeedbackVec_def (α : E) :
    deBruijnFeedbackVec F α = fun k ↦ -(minpoly F α).coeff k.1  := by rfl
@[simp, grind =] theorem deBruijnFeedbackVec_apply (α : E) (k : Fin (Module.finrank F E)) :
    deBruijnFeedbackVec F α k = -(minpoly F α).coeff k.1  := by rfl
end ExplicitBase

/-- The `F`-linear coordinate map `Ψ : E →ₗ[F] (Fin (Module.finrank F E) → F)` sending `x` to
`k ↦ ψ (α ^ k * x)`. -/
noncomputable def deBruijnCoordMap (ψ : E →ₗ[F] F) (α : E) :
    E →ₗ[F] (Fin (Module.finrank F E) → F) where
  toFun x k := ψ (α ^ k.1 * x)
  map_add' x y := by ext k; simp [mul_add]
  map_smul' c x := by ext k; simp
theorem deBruijnCoordMap_def (ψ : E →ₗ[F] F) (α : E) (x : E) :
    deBruijnCoordMap ψ α x = fun k ↦ ψ (α ^ k.1 * x)  := by rfl
@[simp, grind =] theorem deBruijnCoordMap_apply (ψ : E →ₗ[F] F) (α : E) (x : E)
    (k : Fin (Module.finrank F E)) : deBruijnCoordMap ψ α x k = ψ (α ^ k.1 * x)  := by rfl

/-- When `α` is primitive and `ψ ≠ 0`, `deBruijnCoordMap ψ α` has trivial kernel. -/
@[simp] theorem deBruijnCoordMap_eq_zero_iff [Finite E] {α : E} (hα : IsPrimitiveElement E α)
    {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0) {x : E} : deBruijnCoordMap ψ α x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ map_zero _⟩
  by_contra hx0; apply hψ; ext y; let pb := hα.powerBasis F
  have hy : y = ∑ k : Fin pb.dim, (pb.basis.repr (y * x⁻¹) k) • (α ^ k.1 * x) := by
    conv_lhs => rw [← inv_mul_cancel_right₀ hx0 y, ← pb.basis.sum_repr (y * x⁻¹)]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pb.basis_eq_pow, hα.powerBasis_gen, smul_mul_assoc]
  rw [hy, map_sum, LinearMap.zero_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hxk : ψ (α ^ k.1 * x) = 0 := by simpa using congrFun hx ⟨k.1, k.2⟩
  simp [hxk]

/-- When `α` is primitive and `ψ ≠ 0`, `deBruijnCoordMap ψ α` is an `F`-linear isomorphism. -/
noncomputable def deBruijnCoordLinearEquiv [Finite E] {α : E} (hα : IsPrimitiveElement E α)
    {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0) : E ≃ₗ[F] (Fin (Module.finrank F E) → F) :=
  have hinj : Function.Injective (deBruijnCoordMap ψ α) :=
    (injective_iff_map_eq_zero _).mpr fun _ ↦ (deBruijnCoordMap_eq_zero_iff hα hψ).mp
  LinearEquiv.ofBijective (deBruijnCoordMap ψ α)
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Module.finrank_fin_fun F).symm).mp hinj⟩
theorem deBruijnCoordLinearEquiv_def [Finite E] {α : E} (hα : IsPrimitiveElement E α)
    {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0) :
    (deBruijnCoordLinearEquiv hα hψ).toLinearMap = deBruijnCoordMap ψ α  := by rfl
@[simp] theorem deBruijnCoordLinearEquiv_apply [Finite E] {α : E} (hα : IsPrimitiveElement E α)
    {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0) (x : E) :
    deBruijnCoordLinearEquiv hα hψ x = deBruijnCoordMap ψ α x  := by rfl

/-- Length-`finrank F E` sliding window `(s_i, ..., s_{i+n-1})` of `deBruijnSeq ψ α`. -/
noncomputable def deBruijnWindow (ψ : E →ₗ[F] F) (α : E) (i : ℕ) :
    Fin (Module.finrank F E) → F := fun k ↦ deBruijnSeq ψ α (i + k.1)
theorem deBruijnWindow_def (ψ : E →ₗ[F] F) (α : E) (i : ℕ) :
    deBruijnWindow ψ α i = fun k ↦ deBruijnSeq ψ α (i + k.1)  := by rfl
@[simp, grind =] theorem deBruijnWindow_apply (ψ : E →ₗ[F] F) (α : E) (i : ℕ)
    (k : Fin (Module.finrank F E)) : deBruijnWindow ψ α i k = deBruijnSeq ψ α (i + k.1)  := by rfl
/-- The `i`-th sliding window of `deBruijnSeq ψ α` equals `deBruijnCoordMap ψ α (α ^ i)`. -/
theorem deBruijnWindow_eq_deBruijnCoordMap (ψ : E →ₗ[F] F) (α : E) (i : ℕ) :
    deBruijnWindow ψ α i = deBruijnCoordMap ψ α (α ^ i) := by ext k; simp [pow_add, mul_comm]
/-- Every length-`finrank F E` sliding window of `deBruijnSeq ψ α` is nonzero. -/
theorem deBruijnWindow_ne_zero [Finite E] {α : E} (hα : IsPrimitiveElement E α)
    {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0) (i : ℕ) : deBruijnWindow ψ α i ≠ 0 := by
  rw [deBruijnWindow_eq_deBruijnCoordMap, Ne, deBruijnCoordMap_eq_zero_iff hα hψ]
  exact pow_ne_zero i hα.ne_zero

/-- Bijection between `Fin (Nat.card E - 1)` and all nonzero tuples in
`Fin (Module.finrank F E) → F` via sliding windows of `deBruijnSeq ψ α`. -/
noncomputable def deBruijnWindowEquiv [Finite E] {α : E} (hα : IsPrimitiveElement E α)
    {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0) :
    Fin (Nat.card E - 1) ≃ {v : Fin (Module.finrank F E) → F // v ≠ 0} :=
  Equiv.ofBijective (fun i ↦ ⟨deBruijnWindow ψ α i.1, deBruijnWindow_ne_zero hα hψ i.1⟩) <| by
    refine ⟨fun i j hij ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · have hcoord : deBruijnCoordLinearEquiv hα hψ (α ^ i.1) =
          deBruijnCoordLinearEquiv hα hψ (α ^ j.1) := by
        simpa [deBruijnWindow_eq_deBruijnCoordMap] using Subtype.mk.inj hij
      exact hα.finPowEquiv.injective
        (Subtype.ext ((deBruijnCoordLinearEquiv hα hψ).injective hcoord))
    · let x := (deBruijnCoordLinearEquiv hα hψ).symm v
      have hx0 : x ≠ 0 := fun hx ↦ hv <| by
        rw [← (deBruijnCoordLinearEquiv hα hψ).apply_symm_apply v]
        exact (congrArg (deBruijnCoordLinearEquiv hα hψ) hx).trans (map_zero _)
      obtain ⟨i, hi⟩ := hα.finPowEquiv.surjective ⟨x, hx0⟩
      refine ⟨i, Subtype.ext ?_⟩; change deBruijnWindow ψ α i.1 = v
      rw [deBruijnWindow_eq_deBruijnCoordMap,
        (hα.coe_finPowEquiv_apply i).symm.trans (congrArg Subtype.val hi),
        ← deBruijnCoordLinearEquiv_apply hα hψ, LinearEquiv.apply_symm_apply]
theorem deBruijnWindowEquiv_def [Finite E] {α : E} (hα : IsPrimitiveElement E α)
    {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0) (i : Fin (Nat.card E - 1)) :
    deBruijnWindowEquiv hα hψ i =
      ⟨deBruijnWindow ψ α i.1, deBruijnWindow_ne_zero hα hψ i.1⟩  := by rfl
@[simp, grind =] theorem coe_deBruijnWindowEquiv_apply [Finite E] {α : E}
    (hα : IsPrimitiveElement E α) {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0) (i : Fin (Nat.card E - 1)) :
    (deBruijnWindowEquiv hα hψ i : Fin (Module.finrank F E) → F) = deBruijnWindow ψ α i.1  := by rfl

/-- Linear recurrence relation satisfied by `deBruijnSeq ψ α` governed by `minpoly F α`. -/
theorem deBruijnSeq_add_finrank [Finite E] {α : E} (hα : IsPrimitiveElement E α)
    (ψ : E →ₗ[F] F) (i : ℕ) :
    deBruijnSeq ψ α (i + Module.finrank F E) =
      ∑ k : Fin (Module.finrank F E),
        deBruijnFeedbackVec F α k * deBruijnSeq ψ α (i + k.1) := by
  have haeval : aeval α (minpoly F α) = 0 := minpoly.aeval F α
  rw [aeval_eq_sum_range, hα.natDegree_minpoly, Finset.sum_range_succ] at haeval
  have hlead : (minpoly F α).coeff (Module.finrank F E) = 1 := by
    rw [← hα.natDegree_minpoly]; exact (minpoly.monic (hα.isIntegral (F := F))).leadingCoeff
  rw [hlead, one_smul, add_eq_zero_iff_eq_neg, ← Fin.sum_univ_eq_sum_range] at haeval
  have hpow : α ^ (i + Module.finrank F E) =
      ∑ k : Fin (Module.finrank F E), (-(minpoly F α).coeff k.1) • α ^ (i + k.1) := by
    rw [pow_add, neg_eq_iff_eq_neg.mp haeval.symm, mul_neg, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul_comm, ← neg_smul, ← pow_add]
  simp only [deBruijnSeq_apply, deBruijnFeedbackVec_apply]; rw [hpow, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]

/-- Uniqueness of `deBruijnSeq ψ α` from its initial `finrank F E` values and linear recurrence. -/
theorem eq_deBruijnSeq_of_recurrence [Finite E] {α : E} (hα : IsPrimitiveElement E α)
    (ψ : E →ₗ[F] F) {s : ℕ → F}
    (hinit : ∀ k : Fin (Module.finrank F E), s k.1 = deBruijnSeq ψ α k.1)
    (hrec : ∀ i : ℕ, s (i + Module.finrank F E) =
      ∑ k : Fin (Module.finrank F E), deBruijnFeedbackVec F α k * s (i + k.1)) :
    s = deBruijnSeq ψ α := by
  ext m; induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < Module.finrank F E
    · exact hinit ⟨m, hm⟩
    · obtain ⟨i, rfl⟩ : ∃ i, m = i + Module.finrank F E := ⟨m - Module.finrank F E, by omega⟩
      rw [hrec i, deBruijnSeq_add_finrank hα ψ i]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [ih (i + k.1) (by omega)]

variable (F E) in
/-- Over finite fields, the relative trace map `Algebra.trace F E` is nonzero. -/
theorem trace_ne_zero [Finite E] : (Algebra.trace F E : E →ₗ[F] F) ≠ 0 := Algebra.trace_ne_zero F E

/-- Every `ψ : E →ₗ[F] F` is uniquely represented as `x ↦ Tr_{E/F}(y * x)` for some `y : E`. -/
theorem existsUnique_mul_trace_eq [Finite E] (ψ : E →ₗ[F] F) :
    ∃! y : E, ∀ x : E, ψ x = Algebra.trace F E (y * x) := by
  let B := (Algebra.traceForm F E).toDual (traceForm_nondegenerate F E)
  have hB : ∀ z x : E, B z x = Algebra.trace F E (z * x) := fun z x ↦ by
    rw [LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply]
  obtain ⟨y, hy, hy_uniq⟩ := B.bijective.existsUnique ψ
  exact ⟨y, fun x ↦ by rw [← hB, LinearMap.congr_fun hy x],
    fun z hz ↦ hy_uniq z (LinearMap.ext fun x ↦ by rw [hB, ← hz x])⟩

/-- Every nonzero `ψ : E →ₗ[F] F` yields a unique cyclic shift `r : Fin (Nat.card E - 1)` of
`traceDeBruijnSeq F α`. -/
theorem existsUnique_shift_eq_traceDeBruijnSeq [Finite E] {α : E}
    (hα : IsPrimitiveElement E α) {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0) :
    ∃! r : Fin (Nat.card E - 1), deBruijnSeq ψ α = shiftSeq r.1 (traceDeBruijnSeq F α) := by
  obtain ⟨y, hy, hy_uniq⟩ := existsUnique_mul_trace_eq ψ
  have hy0 : y ≠ 0 := by rintro rfl; exact hψ (LinearMap.ext fun x ↦ by simpa using hy x)
  let r₀ := hα.finPowEquiv.symm ⟨y, hy0⟩
  have hr₀ : α ^ r₀.1 = y := by rw [← hα.coe_finPowEquiv_apply, Equiv.apply_symm_apply]
  refine ⟨r₀, by ext i; simp [hy (α ^ i), ← hr₀, ← pow_add, Nat.add_comm], fun r hr ↦ ?_⟩
  let φ : E →ₗ[F] F := (Algebra.trace F E).comp (LinearMap.mulLeft F (α ^ r.1))
  have heq : ψ = φ := (hα.powerBasis F).basis.ext fun k ↦ by
    rw [(hα.powerBasis F).basis_eq_pow, hα.powerBasis_gen]
    simpa [φ, pow_add, mul_comm] using congrFun hr k.1
  have hpow : α ^ r.1 = y := hy_uniq (α ^ r.1) fun x ↦ LinearMap.congr_fun heq x
  exact hα.finPowEquiv.injective (Subtype.ext (by
    rw [hα.coe_finPowEquiv_apply, hpow, ← hr₀, hα.coe_finPowEquiv_apply]))

/-- The number of nonzero `F`-linear functionals `ψ : E →ₗ[F] F` equals `Nat.card E - 1`. -/
theorem natCard_nonzero_dual [Finite E] :
    Nat.card {ψ : E →ₗ[F] F // ψ ≠ 0} = Nat.card E - 1 := by
  let B := (Algebra.traceForm F E).toDual (traceForm_nondegenerate F E)
  let e : {y : E // y ≠ 0} ≃ {ψ : E →ₗ[F] F // ψ ≠ 0} :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨B y, by rwa [Ne, map_eq_zero_iff B B.injective]⟩
      invFun := fun ⟨ψ, hψ⟩ ↦ ⟨B.symm ψ, by rwa [Ne, map_eq_zero_iff B.symm B.symm.injective]⟩
      left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (B.symm_apply_apply y)
      right_inv := fun ⟨ψ, _⟩ ↦ Subtype.ext (B.apply_symm_apply ψ) }
  obtain ⟨α, hα⟩ := exists_isPrimitiveElement E
  rw [← Nat.card_congr (hα.finPowEquiv.trans e), Nat.card_fin]

/-- Distinct shifts `r` produce distinct shifted trace De Bruijn sequences. -/
theorem injective_shiftSeq_traceDeBruijnSeq [Finite E] {α : E} (hα : IsPrimitiveElement E α) :
    Function.Injective (fun r : Fin (Nat.card E - 1) ↦ shiftSeq r.1 (traceDeBruijnSeq F α)) := by
  intro r₁ r₂ hr
  let ψ : E →ₗ[F] F := (Algebra.trace F E).comp (LinearMap.mulLeft F (α ^ r₁.1))
  have hψ : ψ ≠ 0 := fun h0 ↦ pow_ne_zero r₁.1 hα.ne_zero <|
    (existsUnique_mul_trace_eq (0 : E →ₗ[F] F)).unique
      (fun x ↦ by simpa [ψ] using (LinearMap.congr_fun h0 x).symm) (fun x ↦ by simp)
  have h1 : deBruijnSeq ψ α = shiftSeq r₁.1 (traceDeBruijnSeq F α) := by
    ext i; simp [ψ, pow_add, mul_comm]
  exact (existsUnique_shift_eq_traceDeBruijnSeq hα hψ).unique h1 (h1.trans hr)

end DeBruijnSeq

/-! ### 3. From Sequences to Strips -/

section DeBruijnStrip
variable {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E]

/-- Expansion of `deBruijnSeq ψ α` along `b : Module.Basis (Fin m) K F` into an `m`-row strip. -/
def deBruijnStrip {m : ℕ} (b : Module.Basis (Fin m) K F) (ψ : E →ₗ[F] F) (α : E)
    (r : Fin m) (j : ℕ) : K := b.repr (deBruijnSeq ψ α j) r
theorem deBruijnStrip_def {m : ℕ} (b : Module.Basis (Fin m) K F) (ψ : E →ₗ[F] F) (α : E)
    (r : Fin m) (j : ℕ) : deBruijnStrip b ψ α r j = b.repr (deBruijnSeq ψ α j) r  := by rfl
@[simp, grind =] theorem deBruijnStrip_apply {m : ℕ} (b : Module.Basis (Fin m) K F)
    (ψ : E →ₗ[F] F) (α : E) (r : Fin m) (j : ℕ) :
    deBruijnStrip b ψ α r j = b.repr (deBruijnSeq ψ α j) r  := by rfl

/-- Consecutive `m × finrank F E` submatrix window of `deBruijnStrip b ψ α` starting at `j`. -/
noncomputable def deBruijnStripWindow {m : ℕ} (b : Module.Basis (Fin m) K F) (ψ : E →ₗ[F] F)
    (α : E) (j : ℕ) : Matrix (Fin m) (Fin (Module.finrank F E)) K :=
  Matrix.of fun r c ↦ deBruijnStrip b ψ α r (j + c.1)
theorem deBruijnStripWindow_def {m : ℕ} (b : Module.Basis (Fin m) K F) (ψ : E →ₗ[F] F)
    (α : E) (j : ℕ) :
    deBruijnStripWindow b ψ α j = Matrix.of fun r c ↦ deBruijnStrip b ψ α r (j + c.1)  := by rfl
@[simp, grind =] theorem deBruijnStripWindow_apply {m : ℕ} (b : Module.Basis (Fin m) K F)
    (ψ : E →ₗ[F] F) (α : E) (j : ℕ) (r : Fin m) (c : Fin (Module.finrank F E)) :
    deBruijnStripWindow b ψ α j r c = deBruijnStrip b ψ α r (j + c.1)  := by rfl

private noncomputable def tupleMatrixLinearEquiv {m n : ℕ} (b : Module.Basis (Fin m) K F) :
    (Fin n → F) ≃ₗ[K] Matrix (Fin m) (Fin n) K where
  toFun v := Matrix.of fun r c ↦ b.repr (v c) r
  invFun M c := b.repr.symm (Finsupp.equivFunOnFinite.symm fun r ↦ M r c)
  map_add' v w := by ext r c; simp
  map_smul' a v := by ext r c; simp
  left_inv v := by ext c; simp
  right_inv M := by ext r c; simp

/-- Every `m × finrank F E` submatrix window of `deBruijnStrip b ψ α` is nonzero. -/
theorem deBruijnStripWindow_ne_zero [Finite E] {m : ℕ} (b : Module.Basis (Fin m) K F)
    {α : E} (hα : IsPrimitiveElement E α) {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0) (j : ℕ) :
    deBruijnStripWindow b ψ α j ≠ 0 := by
  have heq : deBruijnStripWindow b ψ α j = tupleMatrixLinearEquiv b (deBruijnWindow ψ α j) := rfl
  rw [heq, Ne, map_eq_zero_iff (tupleMatrixLinearEquiv b) (tupleMatrixLinearEquiv b).injective]
  exact deBruijnWindow_ne_zero hα hψ j

/-- Bijection between `Fin (Nat.card E - 1)` and all nonzero `m × finrank F E` matrices over `K`
via consecutive submatrix windows of `deBruijnStrip b ψ α`. -/
noncomputable def deBruijnStripWindowEquiv [Finite E] {m : ℕ} (b : Module.Basis (Fin m) K F)
    {α : E} (hα : IsPrimitiveElement E α) {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0) :
    Fin (Nat.card E - 1) ≃ {M : Matrix (Fin m) (Fin (Module.finrank F E)) K // M ≠ 0} :=
  Equiv.ofBijective (fun j ↦ ⟨deBruijnStripWindow b ψ α j.1,
    deBruijnStripWindow_ne_zero b hα hψ j.1⟩) <| by
    refine ⟨fun i j hij ↦ (deBruijnWindowEquiv hα hψ).injective
      (Subtype.ext ((tupleMatrixLinearEquiv b).injective (Subtype.mk.inj hij))), fun ⟨M, hM⟩ ↦ ?_⟩
    let v := (tupleMatrixLinearEquiv b).symm M
    have hv0 : v ≠ 0 := by
      rwa [Ne, map_eq_zero_iff (tupleMatrixLinearEquiv b).symm
        (tupleMatrixLinearEquiv b).symm.injective]
    obtain ⟨j, hj⟩ := (deBruijnWindowEquiv hα hψ).surjective ⟨v, hv0⟩
    refine ⟨j, Subtype.ext ?_⟩; change tupleMatrixLinearEquiv b (deBruijnWindow ψ α j.1) = M
    rw [(coe_deBruijnWindowEquiv_apply hα hψ j).symm.trans (congrArg Subtype.val hj),
      LinearEquiv.apply_symm_apply]
theorem deBruijnStripWindowEquiv_def [Finite E] {m : ℕ} (b : Module.Basis (Fin m) K F)
    {α : E} (hα : IsPrimitiveElement E α) {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0)
    (j : Fin (Nat.card E - 1)) :
    deBruijnStripWindowEquiv b hα hψ j =
      ⟨deBruijnStripWindow b ψ α j.1, deBruijnStripWindow_ne_zero b hα hψ j.1⟩  := by rfl
@[simp, grind =] theorem coe_deBruijnStripWindowEquiv_apply [Finite E] {m : ℕ}
    (b : Module.Basis (Fin m) K F) {α : E} (hα : IsPrimitiveElement E α)
    {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0) (j : Fin (Nat.card E - 1)) :
    (deBruijnStripWindowEquiv b hα hψ j : Matrix (Fin m) (Fin (Module.finrank F E)) K) =
      deBruijnStripWindow b ψ α j.1  := by rfl

end DeBruijnStrip

/-! ### 4. Construction of the Algebraic De Bruijn Torus -/

section TorusShift

/-- Toroidal translation operator $T_{a,b}(i, j) = (i + a, j + b)$ on `ZMod s × ZMod t`. -/
def torusShift {s t : ℕ} (ab ij : ZMod s × ZMod t) : ZMod s × ZMod t := ij + ab
theorem torusShift_def {s t : ℕ} (ab ij : ZMod s × ZMod t) : torusShift ab ij = ij + ab  := by rfl
@[simp, grind =] theorem torusShift_apply {s t : ℕ} (ab ij : ZMod s × ZMod t) :
    torusShift ab ij = ij + ab  := by rfl
/-- First coordinate of `torusShift ab ij`. -/
theorem torusShift_fst {s t : ℕ} (ab ij : ZMod s × ZMod t) :
    (torusShift ab ij).1 = ij.1 + ab.1  := by rfl
/-- Second coordinate of `torusShift ab ij`. -/
theorem torusShift_snd {s t : ℕ} (ab ij : ZMod s × ZMod t) :
    (torusShift ab ij).2 = ij.2 + ab.2  := by rfl
/-- Shifting by `(0, 0)` is the identity on `ZMod s × ZMod t`. -/
theorem torusShift_zero {s t : ℕ} (ij : ZMod s × ZMod t) : torusShift 0 ij = ij := add_zero ij
/-- Composing two toroidal translations adds their shift vectors. -/
theorem torusShift_torusShift {s t : ℕ} (ab₁ ab₂ ij : ZMod s × ZMod t) :
    torusShift ab₁ (torusShift ab₂ ij) = torusShift (ab₁ + ab₂) ij := by
  simp [add_assoc, add_comm ab₁ ab₂]

/-- Bundled permutation `ZMod s × ZMod t ≃ ZMod s × ZMod t` given by `torusShift ab`. -/
def torusShiftEquiv {s t : ℕ} (ab : ZMod s × ZMod t) : ZMod s × ZMod t ≃ ZMod s × ZMod t where
  toFun := torusShift ab
  invFun := torusShift (-ab)
  left_inv ij := by simp
  right_inv ij := by simp
theorem torusShiftEquiv_def {s t : ℕ} (ab ij : ZMod s × ZMod t) :
    torusShiftEquiv ab ij = torusShift ab ij  := by rfl
@[simp, grind =] theorem torusShiftEquiv_apply {s t : ℕ} (ab ij : ZMod s × ZMod t) :
    torusShiftEquiv ab ij = ij + ab  := by rfl
@[simp, grind =] theorem torusShiftEquiv_symm_apply {s t : ℕ} (ab ij : ZMod s × ZMod t) :
    (torusShiftEquiv ab).symm ij = ij + -ab  := by rfl
/-- Every toroidal translation `torusShift ab` is a bijection on `ZMod s × ZMod t`. -/
theorem bijective_torusShift {s t : ℕ} (ab : ZMod s × ZMod t) :
    Function.Bijective (torusShift ab) := (torusShiftEquiv ab).bijective

end TorusShift

section DeBruijnTorusElem

/-- The toroidal array of elements $A_{i,j} = \beta^i \gamma^j$ indexed by `ZMod s × ZMod t`. -/
def deBruijnTorusElem {E : Type*} [Monoid E] {s t : ℕ} (β γ : E) (ij : ZMod s × ZMod t) : E :=
  β ^ ij.1.val * γ ^ ij.2.val
theorem deBruijnTorusElem_def {E : Type*} [Monoid E] {s t : ℕ} (β γ : E)
    (ij : ZMod s × ZMod t) : deBruijnTorusElem β γ ij = β ^ ij.1.val * γ ^ ij.2.val  := by rfl
@[simp, grind =] theorem deBruijnTorusElem_apply {E : Type*} [Monoid E] {s t : ℕ} (β γ : E)
    (ij : ZMod s × ZMod t) : deBruijnTorusElem β γ ij = β ^ ij.1.val * γ ^ ij.2.val  := by rfl
/-- At the origin `(0, 0)`, `deBruijnTorusElem β γ 0 = 1`. -/
theorem deBruijnTorusElem_zero {E : Type*} [Monoid E] {s t : ℕ} (β γ : E) :
    deBruijnTorusElem β γ (0 : ZMod s × ZMod t) = 1 := by simp

private lemma pow_zmod_val_add {E : Type*} [Monoid E] {n : ℕ} [NeZero n] {x : E}
    (hx : x ^ n = 1) (i a : ZMod n) : x ^ (i + a).val = x ^ i.val * x ^ a.val := by
  rw [ZMod.val_add, ← pow_add]; conv_rhs => rw [← Nat.div_add_mod (i.val + a.val) n]
  rw [pow_add, pow_mul, hx, one_pow, one_mul]
/-- Multiplicative homomorphism law for `deBruijnTorusElem` under `torusShift`. -/
theorem deBruijnTorusElem_torusShift {E : Type*} [CommMonoid E] {s t : ℕ} [NeZero s] [NeZero t]
    {β γ : E} (hβ : β ^ s = 1) (hγ : γ ^ t = 1) (ab ij : ZMod s × ZMod t) :
    deBruijnTorusElem β γ (torusShift ab ij) =
      deBruijnTorusElem β γ ij * deBruijnTorusElem β γ ab := by
  simp only [deBruijnTorusElem_apply, torusShift_apply, Prod.fst_add, Prod.snd_add]
  rw [pow_zmod_val_add hβ, pow_zmod_val_add hγ, mul_mul_mul_comm]
/-- For `β = α ^ t` and `γ = α ^ s`, `deBruijnTorusElem` evaluates to `α ^ (t * i + s * j)`. -/
theorem deBruijnTorusElem_pow_eq {E : Type*} [Monoid E] (α : E) {s t : ℕ}
    (ij : ZMod s × ZMod t) :
    deBruijnTorusElem (α ^ t) (α ^ s) ij = α ^ (t * ij.1.val + s * ij.2.val) := by
  rw [deBruijnTorusElem_apply, ← pow_mul, ← pow_mul, ← pow_add]

end DeBruijnTorusElem

section FiniteDeBruijnTorus
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Every entry `deBruijnTorusElem (α ^ t) (α ^ s) ij` for a primitive element `α` is nonzero. -/
theorem deBruijnTorusElem_ne_zero {α : E} (hα : IsPrimitiveElement E α) {s t : ℕ}
    (ij : ZMod s × ZMod t) : deBruijnTorusElem (α ^ t) (α ^ s) ij ≠ 0 := by
  rw [deBruijnTorusElem_pow_eq]; exact pow_ne_zero _ hα.ne_zero
/-- The algebraic De Bruijn torus $B_{i,j} = \psi(\beta^i \gamma^j)$ over `F`. -/
def deBruijnTorus {s t : ℕ} (ψ : E →ₗ[F] F) (β γ : E) (ij : ZMod s × ZMod t) : F :=
  ψ (deBruijnTorusElem β γ ij)
theorem deBruijnTorus_def {s t : ℕ} (ψ : E →ₗ[F] F) (β γ : E) (ij : ZMod s × ZMod t) :
    deBruijnTorus ψ β γ ij = ψ (deBruijnTorusElem β γ ij)  := by rfl
@[simp, grind =] theorem deBruijnTorus_apply {s t : ℕ} (ψ : E →ₗ[F] F) (β γ : E)
    (ij : ZMod s × ZMod t) : deBruijnTorus ψ β γ ij = ψ (deBruijnTorusElem β γ ij)  := by rfl

section ExplicitTraceTorus
variable (F) {s t : ℕ} (β γ : E) (ij : ZMod s × ZMod t)
/-- The trace De Bruijn torus $B_{i,j} = \mathrm{tr}_{E/F}(\beta^i \gamma^j)$ over `F`. -/
noncomputable def traceDeBruijnTorus : F := deBruijnTorus (Algebra.trace F E) β γ ij
theorem traceDeBruijnTorus_def :
    traceDeBruijnTorus F β γ ij = deBruijnTorus (Algebra.trace F E) β γ ij  := by rfl
@[simp, grind =] theorem traceDeBruijnTorus_apply :
    traceDeBruijnTorus F β γ ij = Algebra.trace F E (deBruijnTorusElem β γ ij)  := by rfl
end ExplicitTraceTorus

section PrimitiveTorus
variable [Finite E] {α : E}

/-- For `hα : IsPrimitiveElement E α` and `s * t = Nat.card E - 1`, `(α ^ t) ^ s = 1`. -/
theorem IsPrimitiveElement.pow_right_pow_left (hα : IsPrimitiveElement E α) {s t : ℕ}
    (hst : s * t = Nat.card E - 1) : (α ^ t) ^ s = 1 := by
  rw [← pow_mul, mul_comm, hst, hα.pow_card_sub_one]
/-- For `hα : IsPrimitiveElement E α` and `s * t = Nat.card E - 1`, `(α ^ s) ^ t = 1`. -/
theorem IsPrimitiveElement.pow_left_pow_right (hα : IsPrimitiveElement E α) {s t : ℕ}
    (hst : s * t = Nat.card E - 1) : (α ^ s) ^ t = 1 := by
  rw [← pow_mul, hst, hα.pow_card_sub_one]
/-- For `hα : IsPrimitiveElement E α` and `s * t = Nat.card E - 1`, `orderOf (α ^ t) = s`. -/
theorem IsPrimitiveElement.orderOf_pow_right (hα : IsPrimitiveElement E α) {s t : ℕ}
    (hst : s * t = Nat.card E - 1) : orderOf (α ^ t) = s := by
  have ht : 0 < t := pos_right_of_mul_eq_card_sub_one E hst
  rw [orderOf_pow' α ht.ne', isPrimitiveElement_iff_orderOf_eq.mp hα, ← hst,
    Nat.gcd_eq_right (dvd_mul_left t s), Nat.mul_div_cancel s ht]
/-- For `hα : IsPrimitiveElement E α` and `s * t = Nat.card E - 1`, `orderOf (α ^ s) = t`. -/
theorem IsPrimitiveElement.orderOf_pow_left (hα : IsPrimitiveElement E α) {s t : ℕ}
    (hst : s * t = Nat.card E - 1) : orderOf (α ^ s) = t := by
  have hs : 0 < s := pos_left_of_mul_eq_card_sub_one E hst
  rw [orderOf_pow' α hs.ne', isPrimitiveElement_iff_orderOf_eq.mp hα, ← hst,
    Nat.gcd_eq_right (dvd_mul_right s t), Nat.mul_div_cancel_left t hs]
/-- Specialization of `deBruijnTorusElem_torusShift` to `β = α ^ t` and `γ = α ^ s`. -/
theorem IsPrimitiveElement.deBruijnTorusElem_torusShift (hα : IsPrimitiveElement E α) {s t : ℕ}
    (hst : s * t = Nat.card E - 1) (ab ij : ZMod s × ZMod t) :
    deBruijnTorusElem (α ^ t) (α ^ s) (torusShift ab ij) =
      deBruijnTorusElem (α ^ t) (α ^ s) ij * deBruijnTorusElem (α ^ t) (α ^ s) ab := by
  have : NeZero s := ⟨(pos_left_of_mul_eq_card_sub_one E hst).ne'⟩
  have : NeZero t := ⟨(pos_right_of_mul_eq_card_sub_one E hst).ne'⟩
  exact arxiv_2506_19605.deBruijnTorusElem_torusShift (hα.pow_right_pow_left hst)
    (hα.pow_left_pow_right hst) ab ij

/-- When `s * t = Nat.card E - 1` and `Nat.Coprime s t`, `deBruijnTorusElem (α ^ t) (α ^ s)` is
injective on `ZMod s × ZMod t`. -/
theorem injective_deBruijnTorusElem (hα : IsPrimitiveElement E α) {s t : ℕ}
    (hst : s * t = Nat.card E - 1) (hcop : Nat.Coprime s t) :
    Function.Injective (deBruijnTorusElem (α ^ t) (α ^ s) : ZMod s × ZMod t → E) := by
  have : NeZero s := ⟨(pos_left_of_mul_eq_card_sub_one E hst).ne'⟩
  have : NeZero t := ⟨(pos_right_of_mul_eq_card_sub_one E hst).ne'⟩
  intro ij₁ ij₂ hij
  rw [deBruijnTorusElem_pow_eq, deBruijnTorusElem_pow_eq, hα.pow_eq_pow_iff_modeq, ← hst] at hij
  apply Prod.ext
  · have hs := hij.of_mul_right t
    have h0 : ∀ k : ℕ, s * k ≡ 0 [MOD s] := fun k ↦ Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right s k)
    have hs' : t * ij₁.1.val ≡ t * ij₂.1.val [MOD s] := by
      simpa using (Nat.ModEq.add_left _ (h0 _).symm).trans (hs.trans (Nat.ModEq.add_left _ (h0 _)))
    exact ZMod.val_injective s ((Nat.ModEq.cancel_left_of_coprime hcop hs').eq_of_lt_of_lt
      (ZMod.val_lt ij₁.1) (ZMod.val_lt ij₂.1))
  · have ht := hij.of_mul_left s
    have h0 : ∀ k : ℕ, t * k ≡ 0 [MOD t] := fun k ↦ Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right t k)
    have ht' : s * ij₁.2.val ≡ s * ij₂.2.val [MOD t] := by
      simpa using
        (Nat.ModEq.add_right _ (h0 _).symm).trans (ht.trans (Nat.ModEq.add_right _ (h0 _)))
    exact ZMod.val_injective t ((Nat.ModEq.cancel_left_of_coprime hcop.symm ht').eq_of_lt_of_lt
      (ZMod.val_lt ij₁.2) (ZMod.val_lt ij₂.2))

/-- Bijectivity of `ij ↦ (α ^ t) ^ i * (α ^ s) ^ j` onto `{x : E // x ≠ 0}` when
`s * t = Nat.card E - 1` and `Nat.Coprime s t`. -/
theorem bijective_deBruijnTorusElem (hα : IsPrimitiveElement E α) {s t : ℕ}
    (hst : s * t = Nat.card E - 1) (hcop : Nat.Coprime s t) :
    Function.Bijective (fun ij : ZMod s × ZMod t ↦
      (⟨deBruijnTorusElem (α ^ t) (α ^ s) ij, deBruijnTorusElem_ne_zero hα ij⟩ :
        {x : E // x ≠ 0})) := by
  have : NeZero s := ⟨(pos_left_of_mul_eq_card_sub_one E hst).ne'⟩
  have : NeZero t := ⟨(pos_right_of_mul_eq_card_sub_one E hst).ne'⟩
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨fun ij₁ ij₂ hij ↦ injective_deBruijnTorusElem hα hst hcop (Subtype.mk.inj hij), ?_⟩
  rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod, hst, ← Nat.card_congr hα.finPowEquiv,
    Nat.card_fin]

/-- Explicit bijection `ZMod s × ZMod t ≃ {x : E // x ≠ 0}` via
`deBruijnTorusElem (α ^ t) (α ^ s)`. -/
noncomputable def deBruijnTorusElemEquiv (hα : IsPrimitiveElement E α) {s t : ℕ}
    (hst : s * t = Nat.card E - 1) (hcop : Nat.Coprime s t) :
    ZMod s × ZMod t ≃ {x : E // x ≠ 0} :=
  Equiv.ofBijective _ (bijective_deBruijnTorusElem hα hst hcop)
theorem deBruijnTorusElemEquiv_def (hα : IsPrimitiveElement E α) {s t : ℕ}
    (hst : s * t = Nat.card E - 1) (hcop : Nat.Coprime s t) (ij : ZMod s × ZMod t) :
    deBruijnTorusElemEquiv hα hst hcop ij =
      ⟨deBruijnTorusElem (α ^ t) (α ^ s) ij, deBruijnTorusElem_ne_zero hα ij⟩  := by rfl
@[simp, grind =] theorem coe_deBruijnTorusElemEquiv_apply (hα : IsPrimitiveElement E α)
    {s t : ℕ} (hst : s * t = Nat.card E - 1) (hcop : Nat.Coprime s t) (ij : ZMod s × ZMod t) :
    (deBruijnTorusElemEquiv hα hst hcop ij : E) = deBruijnTorusElem (α ^ t) (α ^ s) ij  := by rfl

/-- Up to a unique toroidal translation `ab : ZMod s × ZMod t`, every nonzero `F`-linear map
`ψ : E →ₗ[F] F` yields a toroidal shift of `traceDeBruijnTorus F (α ^ t) (α ^ s)`. -/
theorem existsUnique_torusShift_eq_traceDeBruijnTorus (hα : IsPrimitiveElement E α) {s t : ℕ}
    (hst : s * t = Nat.card E - 1) (hcop : Nat.Coprime s t) {ψ : E →ₗ[F] F} (hψ : ψ ≠ 0) :
    ∃! ab : ZMod s × ZMod t, ∀ ij : ZMod s × ZMod t,
      deBruijnTorus ψ (α ^ t) (α ^ s) ij =
        traceDeBruijnTorus F (α ^ t) (α ^ s) (torusShift ab ij) := by
  obtain ⟨y, hy, hy_uniq⟩ := existsUnique_mul_trace_eq ψ
  have hy0 : y ≠ 0 := by rintro rfl; exact hψ (LinearMap.ext fun x ↦ by simpa using hy x)
  let ab₀ := (deBruijnTorusElemEquiv hα hst hcop).symm ⟨y, hy0⟩
  have hab₀ : deBruijnTorusElem (α ^ t) (α ^ s) ab₀ = y := by
    rw [← coe_deBruijnTorusElemEquiv_apply hα hst hcop, Equiv.apply_symm_apply]
  refine ⟨ab₀, fun ij ↦ by
    rw [deBruijnTorus_apply, traceDeBruijnTorus_apply, hα.deBruijnTorusElem_torusShift hst,
      hab₀, mul_comm, hy], fun ab hab ↦ ?_⟩
  have htr : ∀ x : E, ψ x = Algebra.trace F E (deBruijnTorusElem (α ^ t) (α ^ s) ab * x) := by
    intro x; by_cases hx0 : x = 0
    · simp [hx0]
    · obtain ⟨ij, hij⟩ := (deBruijnTorusElemEquiv hα hst hcop).surjective ⟨x, hx0⟩
      have hx : deBruijnTorusElem (α ^ t) (α ^ s) ij = x :=
        (coe_deBruijnTorusElemEquiv_apply hα hst hcop ij).symm.trans (congrArg Subtype.val hij)
      have hij_eq := hab ij
      rw [deBruijnTorus_apply, traceDeBruijnTorus_apply, hα.deBruijnTorusElem_torusShift hst,
        hx, mul_comm] at hij_eq; exact hij_eq
  have helem := hy_uniq (deBruijnTorusElem (α ^ t) (α ^ s) ab) htr
  exact (deBruijnTorusElemEquiv hα hst hcop).injective (Subtype.ext (by
    rw [coe_deBruijnTorusElemEquiv_apply, helem, ← hab₀, coe_deBruijnTorusElemEquiv_apply]))

end PrimitiveTorus
end FiniteDeBruijnTorus
end Papers.arxiv_2506_19605
