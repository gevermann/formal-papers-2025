module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Systematic Non-Binary
   Extension of LDPC-CSS Codes Preserving Orthogonality", arXiv:2510.25583 (v2),
   https://arxiv.org/abs/2510.25583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import PaperLib.InformationTheory.QuantumCode.CSS
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.RingTheory.IntegralDomain
import Mathlib.Tactic.FinCases

/-!
# Support-Preserving Non-Binary Extensions and Multiplicative Exponent Parameterization

This module formalizes the problem setting and multiplicative exponent parameterization for
support-preserving non-binary finite-field extensions of binary Calderbank--Shor--Steane (CSS)
parity-check matrix pairs `(H_C, H_D)`.

## Main declarations

* `Papers.arxiv_2510_25583.SameSupport`: support equality between two matrices (`M i j = 0 ↔
  H i j = 0`).
* `Papers.arxiv_2510_25583.IsSupportPreservingExtension`: support-preserving orthogonal
  extension `(H_Γ, H_Δ)` of a pair `(H_C, H_D)`.
* `Papers.arxiv_2510_25583.overlapSet`, `Papers.arxiv_2510_25583.isCSSPair_iff_sum_eq_zero`,
  `Papers.arxiv_2510_25583.isCSSPair_zmodTwo_iff_even_overlap`: common nonzero column indices
  `S_{i,i'}`, coordinate-sum orthogonality, and even-overlap characterization.
* `Papers.arxiv_2510_25583.ZeroOrTwoOverlap`, `Papers.arxiv_2510_25583.NonzeroEntry`,
  `Papers.arxiv_2510_25583.TwoOverlapIdx`, `Papers.arxiv_2510_25583.TwoOverlapPair`,
  `Papers.arxiv_2510_25583.IsUnitPivotRREF`: `0/2`-overlap index structures and unit-pivot
  reduced row-echelon form predicate.
* `Papers.arxiv_2510_25583.exists_primitiveRoot_units` and
  `Papers.arxiv_2510_25583.exists_primitiveRoot_galoisField_two_pow`: existence of primitive
  elements in finite fields and in `GaloisField 2 m`.
* `Papers.arxiv_2510_25583.unitPow`: modular exponent map `ZMod n → Fˣ` associated to a unit
  `α : Fˣ`, with additive homomorphism and injectivity lemmas when `IsPrimitiveRoot α n`.
* `Papers.arxiv_2510_25583.mulExtMatrix`: multiplicative parameterization of support-preserving
  extensions, completeness `exists_mulExtMatrix_of_sameSupport`, and the `0/2`-overlap congruence
  reduction `mulExt_mul_transpose_two_overlap_iff`.

## Source correspondence

Formalizes Section 2 (`Problem Setting`, `\label{eq:binary_orthogonality}`,
`\label{eq:orthogonality}`), Section 3 (`Finite-Field Extension for LDPC-CSS Codes`, up to
`\label{eq:exponent_congruences}`), and the unit-pivot RREF structure of Subsection 3.1 of
`main.tex` (`arXiv:2510.25583v2`).
-/

public section

namespace Papers.arxiv_2510_25583

open Finset Matrix

/-! ### 1. Matrix Supports and Support-Preserving CSS Extensions -/

section SupportAndCSS

/-- Two matrices `H : Matrix ρ ι R` and `M : Matrix ρ ι S` have the same support when their zero
entries coincide pointwise. -/
def SameSupport {ρ ι R S : Type*} [Zero R] [Zero S]
    (H : Matrix ρ ι R) (M : Matrix ρ ι S) : Prop :=
  ∀ i j, M i j = 0 ↔ H i j = 0

/-- Unfolding characterization of `SameSupport`. -/
theorem sameSupport_def {ρ ι R S : Type*} [Zero R] [Zero S]
    (H : Matrix ρ ι R) (M : Matrix ρ ι S) :
    SameSupport H M ↔ ∀ i j, M i j = 0 ↔ H i j = 0 := by
  unfold SameSupport
  rfl

/-- Symmetry of `SameSupport`. -/
theorem SameSupport.symm {ρ ι R S : Type*} [Zero R] [Zero S]
    {H : Matrix ρ ι R} {M : Matrix ρ ι S} (h : SameSupport H M) :
    SameSupport M H :=
  fun i j ↦ (h i j).symm

/-- Transitivity of `SameSupport`. -/
theorem SameSupport.trans {ρ ι R S T : Type*} [Zero R] [Zero S] [Zero T]
    {H : Matrix ρ ι R} {M : Matrix ρ ι S} {N : Matrix ρ ι T}
    (h₁ : SameSupport H M) (h₂ : SameSupport M N) :
    SameSupport H N :=
  fun i j ↦ (h₂ i j).trans (h₁ i j)

/-- Zero-entry equivalence for `SameSupport`. -/
theorem SameSupport.eq_zero_iff {ρ ι R S : Type*} [Zero R] [Zero S]
    {H : Matrix ρ ι R} {M : Matrix ρ ι S} (h : SameSupport H M) (i : ρ) (j : ι) :
    M i j = 0 ↔ H i j = 0 :=
  h i j

/-- Nonzero-entry equivalence for `SameSupport`. -/
theorem SameSupport.ne_zero_iff {ρ ι R S : Type*} [Zero R] [Zero S]
    {H : Matrix ρ ι R} {M : Matrix ρ ι S} (h : SameSupport H M) (i : ρ) (j : ι) :
    M i j ≠ 0 ↔ H i j ≠ 0 :=
  not_congr (h i j)

/-- For a binary matrix `H` over `ZMod 2`, `SameSupport H M` holds iff `0` maps to `0` and
`1` maps to a nonzero entry. -/
theorem sameSupport_zmodTwo_iff {ρ ι S : Type*} [Zero S]
    (H : Matrix ρ ι (ZMod 2)) (M : Matrix ρ ι S) :
    SameSupport H M ↔ ∀ i j, (H i j = 0 → M i j = 0) ∧ (H i j = 1 → M i j ≠ 0) := by
  constructor
  · intro h i j
    exact ⟨fun h0 ↦ (h i j).mpr h0, fun h1 hm ↦ by
      have hz := (h i j).mp hm
      rw [h1] at hz
      exact one_ne_zero hz⟩
  · intro h i j
    constructor
    · intro hm
      generalize ha : H i j = a
      fin_cases a
      · rfl
      · exact False.elim ((h i j).2 ha hm)
    · exact (h i j).1

/-- Over a field `F`, every nonzero entry of a support-preserving extension `M` of a binary matrix
`H` is a unit in `F`. -/
theorem SameSupport.isUnit_of_eq_one {ρ ι F : Type*} [Field F]
    {H : Matrix ρ ι (ZMod 2)} {M : Matrix ρ ι F} (h : SameSupport H M)
    {i : ρ} {j : ι} (h1 : H i j = 1) :
    IsUnit (M i j) := by
  refine Ne.isUnit ?_
  intro hm
  have hz := (h i j).mp hm
  rw [h1] at hz
  exact one_ne_zero hz

/-- A pair `(HΓ, HΔ)` over `F` is a support-preserving extension of `(HC, HD)` when it has the
same support on both matrices and satisfies CSS orthogonality `HΓ * HΔᵀ = 0`. -/
def IsSupportPreservingExtension {ι ρX ρZ R F : Type*} [Zero R] [CommRing F] [Fintype ι]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι R)
    (HΓ : Matrix ρX ι F) (HΔ : Matrix ρZ ι F) : Prop :=
  SameSupport HC HΓ ∧ SameSupport HD HΔ ∧ TauCeti.IsCSSPair HΓ HΔ

/-- Unfolding characterization of `IsSupportPreservingExtension`. -/
theorem isSupportPreservingExtension_def {ι ρX ρZ R F : Type*} [Zero R] [CommRing F] [Fintype ι]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι R)
    (HΓ : Matrix ρX ι F) (HΔ : Matrix ρZ ι F) :
    IsSupportPreservingExtension HC HD HΓ HΔ ↔
      SameSupport HC HΓ ∧ SameSupport HD HΔ ∧ TauCeti.IsCSSPair HΓ HΔ := by
  unfold IsSupportPreservingExtension
  rfl

/-- Package a support-preserving extension `(HΓ, HΔ)` as a `TauCeti.CSSCode`. -/
def toCSSCodeOfExt {ι ρX ρZ R F : Type*} [Zero R] [CommRing F]
    [Fintype ι] [Fintype ρX] [Fintype ρZ]
    {HC : Matrix ρX ι R} {HD : Matrix ρZ ι R}
    {HΓ : Matrix ρX ι F} {HΔ : Matrix ρZ ι F}
    (h : IsSupportPreservingExtension HC HD HΓ HΔ) :
    TauCeti.CSSCode F ι ρX ρZ where
  checkX := HΓ
  checkZ := HΔ
  comm := h.2.2

@[simp]
theorem toCSSCodeOfExt_checkX {ι ρX ρZ R F : Type*} [Zero R] [CommRing F]
    [Fintype ι] [Fintype ρX] [Fintype ρZ]
    {HC : Matrix ρX ι R} {HD : Matrix ρZ ι R}
    {HΓ : Matrix ρX ι F} {HΔ : Matrix ρZ ι F}
    (h : IsSupportPreservingExtension HC HD HΓ HΔ) :
    (toCSSCodeOfExt h).checkX = HΓ := by
  unfold toCSSCodeOfExt
  rfl

@[simp]
theorem toCSSCodeOfExt_checkZ {ι ρX ρZ R F : Type*} [Zero R] [CommRing F]
    [Fintype ι] [Fintype ρX] [Fintype ρZ]
    {HC : Matrix ρX ι R} {HD : Matrix ρZ ι R}
    {HΓ : Matrix ρX ι F} {HΔ : Matrix ρZ ι F}
    (h : IsSupportPreservingExtension HC HD HΓ HΔ) :
    (toCSSCodeOfExt h).checkZ = HΔ := by
  unfold toCSSCodeOfExt
  rfl

end SupportAndCSS

/-! ### 2. Row-Pair Overlap Sets and Binary Orthogonality -/

section OverlapSets

/-- Common nonzero column set `S_{i,i'}` for row `i` of `HC` and row `i'` of `HD`. -/
def overlapSet {ι ρX ρZ R S : Type*} [Fintype ι] [Zero R] [Zero S]
    [DecidableEq R] [DecidableEq S]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S) (i : ρX) (i' : ρZ) : Finset ι :=
  Finset.univ.filter fun j ↦ HC i j ≠ 0 ∧ HD i' j ≠ 0

/-- Unfolding characterization of `overlapSet`. -/
theorem overlapSet_def {ι ρX ρZ R S : Type*} [Fintype ι] [Zero R] [Zero S]
    [DecidableEq R] [DecidableEq S]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S) (i : ρX) (i' : ρZ) :
    overlapSet HC HD i i' = Finset.univ.filter fun j ↦ HC i j ≠ 0 ∧ HD i' j ≠ 0 := by
  unfold overlapSet
  rfl

@[simp, grind =]
theorem mem_overlapSet_iff {ι ρX ρZ R S : Type*} [Fintype ι] [Zero R] [Zero S]
    [DecidableEq R] [DecidableEq S]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S) (i : ρX) (i' : ρZ) (j : ι) :
    j ∈ overlapSet HC HD i i' ↔ HC i j ≠ 0 ∧ HD i' j ≠ 0 := by
  simp [overlapSet_def]

/-- Over `ZMod 2`, `overlapSet HC HD i i'` is the intersection of the row supports of `HC.row i`
and `HD.row i'`. -/
theorem overlapSet_eq_inter_support {ι ρX ρZ : Type*} [Fintype ι] [DecidableEq ι]
    (HC : Matrix ρX ι (ZMod 2)) (HD : Matrix ρZ ι (ZMod 2)) (i : ρX) (i' : ρZ) :
    overlapSet HC HD i i' =
      QuantumCoding.CSSCode.support (HC.row i) ∩ QuantumCoding.CSSCode.support (HD.row i') := by
  ext j
  simp

/-- Binary orthogonality `HC * HDᵀ = 0` over `ZMod 2` holds iff every row pair `(i, i')` has an
even number of common nonzero columns. -/
theorem isCSSPair_zmodTwo_iff_even_overlap {ι ρX ρZ : Type*} [Fintype ι]
    (HC : Matrix ρX ι (ZMod 2)) (HD : Matrix ρZ ι (ZMod 2)) :
    TauCeti.IsCSSPair HC HD ↔ ∀ i i', Even (overlapSet HC HD i i').card := by
  classical
  rw [TauCeti.isCSSPair_def]
  constructor
  · intro h i i'
    have hij : HC.row i ⬝ᵥ HD.row i' = 0 := by
      have hcon := congrFun (congrFun h i) i'
      simpa [Matrix.mul_apply, dotProduct] using hcon
    rw [overlapSet_eq_inter_support]
    exact (QuantumCoding.CSSCode.dotProduct_eq_zero_iff_even_card_inter
      (HC.row i) (HD.row i')).mp hij
  · intro h
    ext i i'
    have hdot : HC.row i ⬝ᵥ HD.row i' = 0 := by
      rw [QuantumCoding.CSSCode.dotProduct_eq_zero_iff_even_card_inter,
        ← overlapSet_eq_inter_support]
      exact h i i'
    simpa [Matrix.mul_apply, dotProduct] using hdot

/-- On a support-preserving extension `(HΓ, HΔ)` of `(HC, HD)`, the `(i, i')`-entry of
`HΓ * HΔᵀ` restricts to the overlap set `overlapSet HC HD i i'`. -/
theorem mul_transpose_apply_eq_sum_overlapSet {ι ρX ρZ R S F : Type*}
    [Fintype ι] [Zero R] [Zero S] [DecidableEq R] [DecidableEq S] [CommRing F]
    {HC : Matrix ρX ι R} {HD : Matrix ρZ ι S}
    {HΓ : Matrix ρX ι F} {HΔ : Matrix ρZ ι F}
    (hΓ : SameSupport HC HΓ) (hΔ : SameSupport HD HΔ) (i : ρX) (i' : ρZ) :
    (HΓ * HΔᵀ) i i' = ∑ j ∈ overlapSet HC HD i i', HΓ i j * HΔ i' j := by
  rw [Matrix.mul_apply]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro j _ hj
  rw [mem_overlapSet_iff] at hj
  by_cases hc : HC i j = 0
  · have h0 : HΓ i j = 0 := (hΓ i j).mpr hc
    simp [h0]
  · have hd : HD i' j = 0 := by
      by_contra hdn
      exact hj ⟨hc, hdn⟩
    have h0 : HΔ i' j = 0 := (hΔ i' j).mpr hd
    simp [h0]

/-- Support-preserving CSS orthogonality `HΓ * HΔᵀ = 0` is equivalent to vanishing of the
overlap-restricted dot products over `overlapSet HC HD i i'`. -/
theorem isCSSPair_iff_sum_overlapSet_eq_zero {ι ρX ρZ R S F : Type*}
    [Fintype ι] [Zero R] [Zero S] [DecidableEq R] [DecidableEq S] [CommRing F]
    {HC : Matrix ρX ι R} {HD : Matrix ρZ ι S}
    {HΓ : Matrix ρX ι F} {HΔ : Matrix ρZ ι F}
    (hΓ : SameSupport HC HΓ) (hΔ : SameSupport HD HΔ) :
    TauCeti.IsCSSPair HΓ HΔ ↔
      ∀ i i', ∑ j ∈ overlapSet HC HD i i', HΓ i j * HΔ i' j = 0 := by
  rw [TauCeti.isCSSPair_def]
  constructor
  · intro h i i'
    rw [← mul_transpose_apply_eq_sum_overlapSet hΓ hΔ i i', h, Matrix.zero_apply]
  · intro h
    ext i i'
    rw [mul_transpose_apply_eq_sum_overlapSet hΓ hΔ i i', Matrix.zero_apply]
    exact h i i'

/-- CSS orthogonality `HX * HZᵀ = 0` over any commutative ring is equivalent to coordinatewise
row-pair orthogonality `∑ j, HX i j * HZ i' j = 0`. -/
theorem isCSSPair_iff_sum_eq_zero {ι ρX ρZ R : Type*} [Fintype ι] [CommRing R]
    (HX : Matrix ρX ι R) (HZ : Matrix ρZ ι R) :
    TauCeti.IsCSSPair HX HZ ↔ ∀ i i', ∑ j : ι, HX i j * HZ i' j = 0 := by
  rw [TauCeti.isCSSPair_def]
  constructor
  · intro h i i'
    have hij := congrFun (congrFun h i) i'
    simpa [Matrix.mul_apply] using hij
  · intro h
    ext i i'
    simpa [Matrix.mul_apply] using h i i'

end OverlapSets

/-! ### 3. Finite-Field Primitive Elements and Multiplicative Parameterization -/

section PrimitiveAndMulExt

/-- Every finite field `F` admits a primitive element `α : Fˣ` of multiplicative order
`Nat.card F - 1`. -/
theorem exists_primitiveRoot_units (F : Type*) [Field F] [Finite F] :
    ∃ α : Fˣ, IsPrimitiveRoot α (Nat.card F - 1) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Fˣ)
  refine ⟨α, ?_⟩
  have hord : orderOf α = Nat.card F - 1 := by
    have hcard : Nat.card Fˣ = Nat.card F - 1 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_units]
    rw [← hcard]
    exact orderOf_eq_card_of_forall_mem_zpowers hα
  rw [← hord]
  exact IsPrimitiveRoot.orderOf α

/-- For `m ≠ 0`, `GaloisField 2 m` admits a primitive element `α` of order `2 ^ m - 1`. -/
theorem exists_primitiveRoot_galoisField_two_pow (m : ℕ) [NeZero m] :
    ∃ α : (GaloisField 2 m)ˣ, IsPrimitiveRoot α (2 ^ m - 1) := by
  obtain ⟨α, hα⟩ := exists_primitiveRoot_units (GaloisField 2 m)
  refine ⟨α, ?_⟩
  rwa [GaloisField.card 2 m (NeZero.ne m)] at hα

/-- Modular power map `e ↦ α ^ e.val` from `ZMod n` into `Fˣ`. -/
def unitPow {F : Type*} [Field F] {n : ℕ} (α : Fˣ) (e : ZMod n) : Fˣ :=
  α ^ e.val

/-- Unfolding characterization of `unitPow`. -/
theorem unitPow_def {F : Type*} [Field F] {n : ℕ} (α : Fˣ) (e : ZMod n) :
    unitPow α e = α ^ e.val := by
  unfold unitPow
  rfl

@[simp]
theorem unitPow_zero {F : Type*} [Field F] {n : ℕ} (α : Fˣ) :
    unitPow α (0 : ZMod n) = 1 := by
  simp [unitPow_def]

@[simp]
theorem unitPow_natCast {F : Type*} [Field F] {n : ℕ}
    {α : Fˣ} (hα : α ^ n = 1) (k : ℕ) :
    unitPow α (k : ZMod n) = α ^ k := by
  rw [unitPow_def, ZMod.val_natCast]
  have hdiv := Nat.div_add_mod k n
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hα, one_pow, one_mul]

/-- `unitPow α` converts modular addition into multiplication whenever `α ^ n = 1` (`n ≠ 0`). -/
theorem unitPow_add {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {α : Fˣ} (hα : α ^ n = 1) (a b : ZMod n) :
    unitPow α (a + b) = unitPow α a * unitPow α b := by
  rw [unitPow_def, unitPow_def, unitPow_def, ZMod.val_add]
  have hmod : α ^ ((a.val + b.val) % n) = α ^ (a.val + b.val) := by
    have hdiv := Nat.div_add_mod (a.val + b.val) n
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hα, one_pow, one_mul]
  rw [hmod, pow_add]

/-- `unitPow α` maps negation to multiplicative inversion whenever `α ^ n = 1` (`n ≠ 0`). -/
theorem unitPow_neg {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {α : Fˣ} (hα : α ^ n = 1) (a : ZMod n) :
    unitPow α (-a) = (unitPow α a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← unitPow_add hα, neg_add_cancel, unitPow_zero]

/-- `unitPow α` maps modular subtraction to division whenever `α ^ n = 1` (`n ≠ 0`). -/
theorem unitPow_sub {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {α : Fˣ} (hα : α ^ n = 1) (a b : ZMod n) :
    unitPow α (a - b) = unitPow α a * (unitPow α b)⁻¹ := by
  rw [sub_eq_add_neg, unitPow_add hα, unitPow_neg hα]

/-- For a primitive `n`-th root `α` (`n ≠ 0`), `unitPow α e = 1 ↔ e = 0`. -/
theorem unitPow_eq_one_iff {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {α : Fˣ} (hα : IsPrimitiveRoot α n) (e : ZMod n) :
    unitPow α e = 1 ↔ e = 0 := by
  rw [unitPow_def, hα.pow_eq_one_iff_dvd]
  constructor
  · intro hdvd
    rw [← ZMod.natCast_zmod_val e, ZMod.natCast_eq_zero_iff]
    exact hdvd
  · rintro rfl
    simp

/-- Injectivity of `unitPow α` when `α` is a primitive `n`-th root (`n ≠ 0`). -/
theorem unitPow_inj {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {α : Fˣ} (hα : IsPrimitiveRoot α n) {a b : ZMod n} :
    unitPow α a = unitPow α b ↔ a = b := by
  rw [← mul_inv_eq_one, ← unitPow_sub hα.pow_eq_one, unitPow_eq_one_iff hα, sub_eq_zero]

/-- Surjectivity of `unitPow α` onto `Fˣ` when `α` is a primitive element of a finite field `F`. -/
theorem unitPow_surjective_of_isPrimitiveRoot {F : Type*} [Field F] [Finite F]
    {α : Fˣ} (hα : IsPrimitiveRoot α (Nat.card F - 1)) :
    Function.Surjective (unitPow (n := Nat.card F - 1) α) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have hn : 0 < Nat.card F - 1 := by
    have hcard : 1 < Nat.card F := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    omega
  have : NeZero (Nat.card F - 1) := ⟨Nat.ne_of_gt hn⟩
  have hinj : Function.Injective (unitPow (n := Nat.card F - 1) α) :=
    fun _ _ h ↦ (unitPow_inj hα).mp h
  have hcard : Fintype.card (ZMod (Nat.card F - 1)) = Fintype.card Fˣ := by
    rw [ZMod.card, Fintype.card_units, Nat.card_eq_fintype_card]
  exact (Fintype.bijective_iff_injective_and_card (unitPow (n := Nat.card F - 1) α)).mpr
    ⟨hinj, hcard⟩ |>.2

/-- Multiplicative support-preserving matrix extension `mulExtMatrix H α e`: replaces zero entries
of `H` by `0` and nonzero entries `(i, j)` by `(α : F) ^ (e i j).val`. -/
def mulExtMatrix {ρ ι R F : Type*} [Zero R] [DecidableEq R] [Field F] {n : ℕ}
    (H : Matrix ρ ι R) (α : Fˣ) (e : ρ → ι → ZMod n) : Matrix ρ ι F :=
  Matrix.of fun i j ↦ if H i j = 0 then 0 else ((unitPow α (e i j) : Fˣ) : F)

/-- Unfolding characterization of `mulExtMatrix`. -/
theorem mulExtMatrix_def {ρ ι R F : Type*} [Zero R] [DecidableEq R] [Field F] {n : ℕ}
    (H : Matrix ρ ι R) (α : Fˣ) (e : ρ → ι → ZMod n) :
    mulExtMatrix H α e =
      Matrix.of fun i j ↦ if H i j = 0 then 0 else ((unitPow α (e i j) : Fˣ) : F) := by
  unfold mulExtMatrix
  rfl

@[simp, grind =]
theorem mulExtMatrix_apply {ρ ι R F : Type*} [Zero R] [DecidableEq R] [Field F] {n : ℕ}
    (H : Matrix ρ ι R) (α : Fˣ) (e : ρ → ι → ZMod n) (i : ρ) (j : ι) :
    mulExtMatrix H α e i j = if H i j = 0 then 0 else ((unitPow α (e i j) : Fˣ) : F) := by
  unfold mulExtMatrix
  rfl

theorem mulExtMatrix_apply_of_eq_zero {ρ ι R F : Type*} [Zero R] [DecidableEq R] [Field F]
    {n : ℕ} {H : Matrix ρ ι R} (α : Fˣ) (e : ρ → ι → ZMod n) {i : ρ} {j : ι}
    (h0 : H i j = 0) :
    mulExtMatrix H α e i j = 0 := by
  simp [h0]

theorem mulExtMatrix_apply_of_ne_zero {ρ ι R F : Type*} [Zero R] [DecidableEq R] [Field F]
    {n : ℕ} {H : Matrix ρ ι R} (α : Fˣ) (e : ρ → ι → ZMod n) {i : ρ} {j : ι}
    (h0 : H i j ≠ 0) :
    mulExtMatrix H α e i j = ((unitPow α (e i j) : Fˣ) : F) := by
  simp [h0]

/-- `mulExtMatrix H α e` always has the same support as `H`. -/
theorem sameSupport_mulExtMatrix {ρ ι R F : Type*} [Zero R] [DecidableEq R] [Field F] {n : ℕ}
    (H : Matrix ρ ι R) (α : Fˣ) (e : ρ → ι → ZMod n) :
    SameSupport H (mulExtMatrix H α e) := by
  intro i j
  by_cases h : H i j = 0
  · simp [h]
  · simp [h, Units.ne_zero]

/-- Over a finite field `F` with primitive element `α`, every matrix `M` with `SameSupport H M`
admits a multiplicative exponent matrix representation `mulExtMatrix H α e = M`. -/
theorem exists_mulExtMatrix_of_sameSupport {ρ ι R F : Type*} [Zero R] [DecidableEq R]
    [Field F] [Finite F]
    {H : Matrix ρ ι R} {M : Matrix ρ ι F} (hsup : SameSupport H M)
    {α : Fˣ} (hα : IsPrimitiveRoot α (Nat.card F - 1)) :
    ∃ e : ρ → ι → ZMod (Nat.card F - 1), mulExtMatrix H α e = M := by
  classical
  have hsurj := unitPow_surjective_of_isPrimitiveRoot hα
  have hex : ∀ i j, ∃ x : ZMod (Nat.card F - 1),
      (if H i j = 0 then (0 : F) else ((unitPow α x : Fˣ) : F)) = M i j := by
    intro i j
    by_cases h0 : H i j = 0
    · refine ⟨0, ?_⟩
      simp [h0, (hsup i j).mpr h0]
    · have hm : M i j ≠ 0 := (hsup.ne_zero_iff i j).mpr h0
      obtain ⟨x, hx⟩ := hsurj (Units.mk0 (M i j) hm)
      refine ⟨x, ?_⟩
      simp [h0, hx]
  choose e he using hex
  refine ⟨e, ?_⟩
  ext i j
  rw [mulExtMatrix_apply]
  exact he i j

/-- In characteristic `2`, `x + y = 0 ↔ x = y`. -/
theorem char_two_add_eq_zero_iff_eq {F : Type*} [Ring F] [CharP F 2] (x y : F) :
    x + y = 0 ↔ x = y := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  constructor
  · intro h
    have hneg : x = -y := eq_neg_of_add_eq_zero_left h
    have hy : -y = y := by
      have : y + y = 0 := by simpa [two_mul] using congrArg (· * y) h2
      exact (eq_neg_of_add_eq_zero_left this).symm
    exact hneg.trans hy
  · rintro rfl
    simpa [two_mul] using congrArg (· * x) h2

/-- When row `i` of `HC` and row `i'` of `HD` overlap in exactly two columns `{j₁, j₂}`,
orthogonality of row `i` of `mulExtMatrix HC α e` and row `i'` of `mulExtMatrix HD α f` over
a field of characteristic `2` reduces to the linear congruence
`e i j₁ - e i j₂ + f i' j₁ - f i' j₂ = 0` modulo `n`. -/
theorem mulExt_mul_transpose_two_overlap_iff {ι ρX ρZ R S F : Type*}
    [Fintype ι] [DecidableEq ι] [Zero R] [Zero S] [DecidableEq R] [DecidableEq S]
    [Field F] [CharP F 2] {n : ℕ} [NeZero n]
    {HC : Matrix ρX ι R} {HD : Matrix ρZ ι S}
    {α : Fˣ} (hα : IsPrimitiveRoot α n)
    (e : ρX → ι → ZMod n) (f : ρZ → ι → ZMod n)
    {i : ρX} {i' : ρZ} {j₁ j₂ : ι} (hne : j₁ ≠ j₂)
    (hS : overlapSet HC HD i i' = {j₁, j₂}) :
    (mulExtMatrix HC α e * (mulExtMatrix HD α f)ᵀ) i i' = 0 ↔
      e i j₁ - e i j₂ + f i' j₁ - f i' j₂ = 0 := by
  have hΓ := sameSupport_mulExtMatrix HC α e
  have hΔ := sameSupport_mulExtMatrix HD α f
  rw [mul_transpose_apply_eq_sum_overlapSet hΓ hΔ i i', hS, Finset.sum_pair hne]
  have hj₁ : HC i j₁ ≠ 0 ∧ HD i' j₁ ≠ 0 := by
    have hm : j₁ ∈ overlapSet HC HD i i' := by simp [hS]
    exact (mem_overlapSet_iff HC HD i i' j₁).mp hm
  have hj₂ : HC i j₂ ≠ 0 ∧ HD i' j₂ ≠ 0 := by
    have hm : j₂ ∈ overlapSet HC HD i i' := by simp [hS]
    exact (mem_overlapSet_iff HC HD i i' j₂).mp hm
  simp only [mulExtMatrix_apply_of_ne_zero _ _ hj₁.1,
    mulExtMatrix_apply_of_ne_zero _ _ hj₁.2,
    mulExtMatrix_apply_of_ne_zero _ _ hj₂.1,
    mulExtMatrix_apply_of_ne_zero _ _ hj₂.2]
  rw [char_two_add_eq_zero_iff_eq]
  norm_cast
  rw [← unitPow_add hα.pow_eq_one, ← unitPow_add hα.pow_eq_one, unitPow_inj hα]
  constructor
  · intro heq
    calc e i j₁ - e i j₂ + f i' j₁ - f i' j₂
        = (e i j₁ + f i' j₁) - (e i j₂ + f i' j₂) := by ring
      _ = 0 := sub_eq_zero.mpr heq
  · intro heq
    rw [← sub_eq_zero]
    calc (e i j₁ + f i' j₁) - (e i j₂ + f i' j₂)
        = e i j₁ - e i j₂ + f i' j₁ - f i' j₂ := by ring
      _ = 0 := heq

end PrimitiveAndMulExt

/-! ### 4. `0/2`-Overlap Structures and Unit-Pivot RREF -/

section OverlapAndRREF

/-- Every row pair `(i, i')` of `(HC, HD)` shares either `0` or `2` nonzero columns. -/
def ZeroOrTwoOverlap {ι ρX ρZ R S : Type*} [Fintype ι] [Zero R] [Zero S]
    [DecidableEq R] [DecidableEq S] (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S) : Prop :=
  ∀ i i', (overlapSet HC HD i i').card = 0 ∨ (overlapSet HC HD i i').card = 2

/-- Unfolding characterization of `ZeroOrTwoOverlap`. -/
theorem zeroOrTwoOverlap_def {ι ρX ρZ R S : Type*} [Fintype ι] [Zero R] [Zero S]
    [DecidableEq R] [DecidableEq S] (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S) :
    ZeroOrTwoOverlap HC HD ↔
      ∀ i i', (overlapSet HC HD i i').card = 0 ∨ (overlapSet HC HD i i').card = 2 := by
  unfold ZeroOrTwoOverlap; rfl

/-- Under `ZeroOrTwoOverlap`, each overlap set is either empty or has cardinality `2`. -/
theorem ZeroOrTwoOverlap.eq_empty_or_card_two {ι ρX ρZ R S : Type*} [Fintype ι]
    [Zero R] [Zero S] [DecidableEq R] [DecidableEq S]
    {HC : Matrix ρX ι R} {HD : Matrix ρZ ι S} (h : ZeroOrTwoOverlap HC HD) (i : ρX) (i' : ρZ) :
    overlapSet HC HD i i' = ∅ ∨ (overlapSet HC HD i i').card = 2 := by
  rw [zeroOrTwoOverlap_def] at h; simpa [Finset.card_eq_zero] using h i i'

/-- Stacked index type of nonzero entries `(i, j)` of `HC` and `(i', j)` of `HD`. -/
abbrev NonzeroEntry {ι ρX ρZ R S : Type*} [Zero R] [Zero S]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S) : Type _ :=
  { p : ρX × ι // HC p.1 p.2 ≠ 0 } ⊕ { q : ρZ × ι // HD q.1 q.2 ≠ 0 }

/-- Row-pair indices `(i, i')` whose overlap set `overlapSet HC HD i i'` has cardinality `2`. -/
abbrev TwoOverlapIdx {ι ρX ρZ R S : Type*} [Fintype ι] [Zero R] [Zero S]
    [DecidableEq R] [DecidableEq S] (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S) : Type _ :=
  { p : ρX × ρZ // (overlapSet HC HD p.1 p.2).card = 2 }

/-- Ordered distinct column pair `(j₁, j₂)` with `overlapSet HC HD p.1.1 p.1.2 = {j₁, j₂}`. -/
@[ext]
structure TwoOverlapPair {ι ρX ρZ R S : Type*} [Fintype ι] [DecidableEq ι]
    [Zero R] [Zero S] [DecidableEq R] [DecidableEq S]
    (HC : Matrix ρX ι R) (HD : Matrix ρZ ι S) (p : TwoOverlapIdx HC HD) where
  /-- First shared nonzero column index. -/
  j₁ : ι
  /-- Second shared nonzero column index. -/
  j₂ : ι
  /-- Distinctness of the two shared column indices. -/
  hne : j₁ ≠ j₂
  /-- Exact decomposition of the overlap set as `{j₁, j₂}`. -/
  eq_pair : overlapSet HC HD p.1.1 p.1.2 = {j₁, j₂}

namespace TwoOverlapPair

section Basic

variable {ι ρX ρZ R S : Type*} [Fintype ι] [DecidableEq ι]
  [Zero R] [Zero S] [DecidableEq R] [DecidableEq S]
  {HC : Matrix ρX ι R} {HD : Matrix ρZ ι S} {p : TwoOverlapIdx HC HD}

/-- First column is nonzero in row `p.1.1` of `HC`. -/
theorem hc_ne_zero_fst (w : TwoOverlapPair HC HD p) : HC p.1.1 w.j₁ ≠ 0 :=
  ((mem_overlapSet_iff HC HD p.1.1 p.1.2 w.j₁).mp (by simp [w.eq_pair])).1

/-- First column is nonzero in row `p.1.2` of `HD`. -/
theorem hd_ne_zero_fst (w : TwoOverlapPair HC HD p) : HD p.1.2 w.j₁ ≠ 0 :=
  ((mem_overlapSet_iff HC HD p.1.1 p.1.2 w.j₁).mp (by simp [w.eq_pair])).2

/-- Second column is nonzero in row `p.1.1` of `HC`. -/
theorem hc_ne_zero_snd (w : TwoOverlapPair HC HD p) : HC p.1.1 w.j₂ ≠ 0 :=
  ((mem_overlapSet_iff HC HD p.1.1 p.1.2 w.j₂).mp (by simp [w.eq_pair])).1

/-- Second column is nonzero in row `p.1.2` of `HD`. -/
theorem hd_ne_zero_snd (w : TwoOverlapPair HC HD p) : HD p.1.2 w.j₂ ≠ 0 :=
  ((mem_overlapSet_iff HC HD p.1.1 p.1.2 w.j₂).mp (by simp [w.eq_pair])).2

end Basic

/-- Existence of a `TwoOverlapPair` for every `2`-overlap row pair. -/
theorem nonempty {ι ρX ρZ R S : Type*} [Fintype ι] [DecidableEq ι]
    [Zero R] [Zero S] [DecidableEq R] [DecidableEq S]
    {HC : Matrix ρX ι R} {HD : Matrix ρZ ι S} (p : TwoOverlapIdx HC HD) :
    Nonempty (TwoOverlapPair HC HD p) := by
  obtain ⟨j₁, j₂, hne, hS⟩ := Finset.card_eq_two.mp p.2; exact ⟨⟨j₁, j₂, hne, hS⟩⟩

/-- Canonical `TwoOverlapPair` picking `j₁ = min'` and `j₂ = max'` under a `LinearOrder`. -/
def ofLinearOrder {ι ρX ρZ R S : Type*} [Fintype ι] [LinearOrder ι]
    [Zero R] [Zero S] [DecidableEq R] [DecidableEq S]
    {HC : Matrix ρX ι R} {HD : Matrix ρZ ι S} (p : TwoOverlapIdx HC HD) :
    TwoOverlapPair HC HD p :=
  let hne0 : (overlapSet HC HD p.1.1 p.1.2).Nonempty := Finset.card_pos.mp (by rw [p.2]; decide)
  let j₁ := (overlapSet HC HD p.1.1 p.1.2).min' hne0
  let j₂ := (overlapSet HC HD p.1.1 p.1.2).max' hne0
  have hne : j₁ ≠ j₂ := fun h ↦ by
    have hsub : overlapSet HC HD p.1.1 p.1.2 ⊆ {j₁} := fun x hx ↦ Finset.mem_singleton.mpr
      (le_antisymm ((Finset.le_max' _ x hx).trans_eq h.symm) (Finset.min'_le _ x hx))
    have hcard := Finset.card_le_card hsub; rw [p.2, Finset.card_singleton] at hcard; omega
  have hpair : overlapSet HC HD p.1.1 p.1.2 = {j₁, j₂} := by
    symm; refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [Finset.card_pair hne, p.2])
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.min'_mem _ hne0
    · rw [Finset.mem_singleton.mp hx]; exact Finset.max'_mem _ hne0
  ⟨j₁, j₂, hne, hpair⟩

end TwoOverlapPair

/-- Reduced row-echelon form with `k` unit pivots `(pivRow t, pivCol t)`. -/
structure IsUnitPivotRREF {ρ σ R : Type*} [CommRing R]
    (B : Matrix ρ σ R) {k : ℕ} (pivRow : Fin k ↪ ρ) (pivCol : Fin k ↪ σ) : Prop where
  /-- Every pivot entry `B (pivRow t) (pivCol t)` is a unit in `R`. -/
  pivot_isUnit : ∀ t : Fin k, IsUnit (B (pivRow t) (pivCol t))
  /-- Distinct pivot columns vanish in each other's pivot rows. -/
  off_diag_zero : ∀ s t : Fin k, s ≠ t → B (pivRow t) (pivCol s) = 0
  /-- Every row outside `Set.range pivRow` is identically zero. -/
  nonPivot_row_zero : ∀ r : ρ, r ∉ Set.range pivRow → ∀ c : σ, B r c = 0

/-- Entries equal to `1` or `-1` are units in any ring. -/
theorem isUnit_of_eq_one_or_neg_one {R : Type*} [Ring R] {x : R}
    (hx : x = 1 ∨ x = -1) : IsUnit x := by
  rcases hx with rfl | rfl <;> [exact isUnit_one; exact isUnit_neg_one]

/-- Ring homomorphisms preserve `IsUnitPivotRREF`. -/
theorem IsUnitPivotRREF.map {ρ σ R S : Type*} [CommRing R] [CommRing S]
    {B : Matrix ρ σ R} {k : ℕ} {pivRow : Fin k ↪ ρ} {pivCol : Fin k ↪ σ}
    (hB : IsUnitPivotRREF B pivRow pivCol) (φ : R →+* S) :
    IsUnitPivotRREF (B.map φ) pivRow pivCol where
  pivot_isUnit t := (hB.pivot_isUnit t).map φ
  off_diag_zero s t hst := by simp [hB.off_diag_zero s t hst]
  nonPivot_row_zero r hr c := by simp [hB.nonPivot_row_zero r hr c]

end OverlapAndRREF

end Papers.arxiv_2510_25583
