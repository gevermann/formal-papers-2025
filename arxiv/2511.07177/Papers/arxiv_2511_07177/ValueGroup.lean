module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cédric Aïd, "A Choice-free look at
   algebraic extensions of valuations", arXiv:2511.07177, https://arxiv.org/abs/2511.07177.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.DivisibleHull
public import Mathlib.GroupTheory.Torsion
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Papers.arxiv_2511_07177.FiniteExtensions
public import TauCeti.RingTheory.Valuation.ToAdditive

import PaperLib.Algebra.Order.OrderedGroup
import Mathlib.GroupTheory.Index

/-!
# Ramification Index, Residue Degree, and Value Group Embeddings

This module formalizes the first half of Section 5 of Cédric Aïd's *"A Choice-free look at
algebraic extensions of valuations"* (`arXiv:2511.07177`), defining the ramification index
`e(w | v)` and residue degree `f(w | v)`, proving the valuation identity and `K`-linear
independence for products `a_i * b_j` from residue-field linearly independent elements and
distinct value-group coset representatives, deducing the single-extension bound
`e(w | v) * f(w | v) ≤ [L : K]`, proving that `Γ_w / Γ_v` is torsion for algebraic extensions,
and embedding `Γ_w` into the divisible hull of `Γ_v`.

## Main declarations

* `Papers.arxiv_2511_07177.ValueGroup` and
  `Papers.arxiv_2511_07177.residue_valuationSubring_eq_zero_iff`: the multiplicative value group
  `Γ_v` of a valuation `v` and residue-kernel characterization in `O_v`.
* `Papers.arxiv_2511_07177.ramificationIndex` and
  `Papers.arxiv_2511_07177.residueDegree`: the ramification index `e(w | v) = [Γ_w : Γ_v]` and
  residue degree `f(w | v) = [κ_w : κ_v]`.
* `Papers.arxiv_2511_07177.valuation_sum_mul_eq` and
  `Papers.arxiv_2511_07177.linearIndependent_mul_of_residue_and_coset`: valuation formula and
  `K`-linear independence for products `a_i * b_j` from residue-field linearly independent
  elements and distinct value-group coset representatives.
* `Papers.arxiv_2511_07177.finiteIndex_valueGroupRange`,
  `Papers.arxiv_2511_07177.ramificationIndex_pos`,
  `Papers.arxiv_2511_07177.residueDegree_pos`, and
  `Papers.arxiv_2511_07177.ramificationIndex_mul_residueDegree_le_finrank`: finiteness and
  positivity of `e(w | v)` and `f(w | v)` and the single-extension bound
  `e(w | v) * f(w | v) ≤ [L : K]`.
* `Papers.arxiv_2511_07177.isTorsion_valueGroup_quotient`,
  `Papers.arxiv_2511_07177.toDivisibleHull`, and
  `Papers.arxiv_2511_07177.addValDivisibleHull`: torsion of `Γ_w / Γ_v` for algebraic
  extensions and canonical order-preserving embedding of `Γ_w` into `DivisibleHull Γ_v`.

## Source correspondence

Corresponds to the first half of Section 5 (`The fundamental inequality`) of
`valuation_extensions.tex` (`arXiv:2511.07177`):
* Definition (Section 5, start): `ramificationIndex`, `residueDegree`.
* Lemma `\label{ef}`: `valuation_sum_mul_eq`, `linearIndependent_mul_of_residue_and_coset`.
* Unlabelled Corollary (after `\label{ef}`): `finiteIndex_valueGroupRange`,
  `ramificationIndex_pos`, `residueDegree_pos`, `ramificationIndex_mul_residueDegree_le_finrank`.
* Unlabelled Lemma (torsion of `Γ_w / Γ_v`): `isTorsion_valueGroup_quotient`,
  `toDivisibleHull`, `addValDivisibleHull`.

## Formalization Notes

None.
-/

@[expose] public section

open IsLocalRing Valuation

namespace Papers.arxiv_2511_07177

section AddValuationHelpers

/-- If a summand `f j` has strictly minimal additive valuation among all terms of `s`, then the
additive valuation of `∑ i ∈ s, f i` equals `v (f j)`. -/
theorem addValuation_map_sum_eq_of_lt {R Γ₀ : Type*} [CommRing R]
    [LinearOrderedAddCommMonoidWithTop Γ₀] (v : AddValuation R Γ₀) {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {f : ι → R} {j : ι} (hj : j ∈ s)
    (hf : ∀ i ∈ s \ {j}, v (f j) < v (f i)) :
    v (∑ i ∈ s, f i) = v (f j) := by
  by_cases hvj : v (f j) = ⊤
  · have hsub : s \ {j} = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hlt := hf i hi
      rw [hvj] at hlt
      exact not_top_lt hlt
    have hs : s = {j} := by
      ext i
      simp only [Finset.mem_singleton]
      constructor
      · intro hi
        by_contra hij
        have himem : i ∈ s \ {j} := Finset.mem_sdiff.mpr ⟨hi, Finset.notMem_singleton.mpr hij⟩
        rw [hsub] at himem
        exact Finset.notMem_empty i himem
      · rintro rfl
        exact hj
    rw [hs, Finset.sum_singleton]
  · rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hj]
    exact AddValuation.map_add_eq_of_lt_left _
      (AddValuation.map_lt_sum' _ (lt_top_iff_ne_top.mpr hvj) hf)

private theorem addValuation_exists_map_eq_of_map_sum_eq_top {R Γ₀ : Type*} [CommRing R]
    [LinearOrderedAddCommMonoidWithTop Γ₀] (v : AddValuation R Γ₀) {ι : Type*}
    {s : Finset ι} {f : ι → R} {k : ι} (hk : k ∈ s) (hs : v (f k) ≠ ⊤)
    (h : v (∑ i ∈ s, f i) = ⊤) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ v (f i) ≠ ⊤ ∧ v (f j) ≠ ⊤ ∧ v (f i) = v (f j) := by
  classical
  by_contra! hne
  obtain ⟨c, hck, hc⟩ := Finset.exists_min_image s (fun i ↦ v (f i)) ⟨k, hk⟩
  have hvc : v (f c) < ⊤ := (hc k hk).trans_lt (lt_top_iff_ne_top.mpr hs)
  apply hvc.ne
  rw [← h]
  refine (addValuation_map_sum_eq_of_lt v hck fun i hi ↦ ?_).symm
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
  by_cases hvi : v (f i) = ⊤
  · rw [hvi]
    exact hvc
  · exact lt_of_le_of_ne (hc i hi.1) (hne c hck i hi.1 (Ne.symm hi.2) hvc.ne hvi)

end AddValuationHelpers

section ValueGroupAndIndices

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]

/-- The multiplicative value group `Γ_v` of a valuation `v : Valuation K Γ₀`. -/
abbrev ValueGroup {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation F Γ) : Type _ :=
  MonoidWithZeroHom.valueGroup (u : F →*₀ Γ)

/-- The order-preserving group homomorphism `ValueGroup v →*o ValueGroup w` induced by a
valuation extension `v.HasExtension w`. -/
noncomputable def valueGroupOrderHom (v : Valuation K Γ₀) {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation L Γw) [v.HasExtension w] :
    ValueGroup v →*o ValueGroup w where
  toMonoidHom :=
    (WithZero.unitsWithZeroEquiv.toMonoidHom).comp
      ((Units.map (Valuation.HasExtension.mapValueGroup₀ v w).toMonoidHom).comp
        WithZero.unitsWithZeroEquiv.symm.toMonoidHom)
  monotone' a b hab := by
    rw [← WithZero.coe_le_coe]
    change ((WithZero.unitsWithZeroEquiv
      (Units.map (Valuation.HasExtension.mapValueGroup₀ v w).toMonoidHom
        (WithZero.unitsWithZeroEquiv.symm a)) : ValueGroup w) : WithZero (ValueGroup w)) ≤
      ((WithZero.unitsWithZeroEquiv
        (Units.map (Valuation.HasExtension.mapValueGroup₀ v w).toMonoidHom
          (WithZero.unitsWithZeroEquiv.symm b)) : ValueGroup w) : WithZero (ValueGroup w))
    rw [WithZero.coe_unitsWithZeroEquiv_eq_units_val,
      WithZero.coe_unitsWithZeroEquiv_eq_units_val]
    simp only [Units.coe_map]
    change (Valuation.HasExtension.mapValueGroup₀ v w
        ((WithZero.unitsWithZeroEquiv.symm a : (WithZero (ValueGroup v))ˣ) :
          WithZero (ValueGroup v)) : WithZero (ValueGroup w)) ≤
      (Valuation.HasExtension.mapValueGroup₀ v w
        ((WithZero.unitsWithZeroEquiv.symm b : (WithZero (ValueGroup v))ˣ) :
          WithZero (ValueGroup v)) : WithZero (ValueGroup w))
    rw [← WithZero.coe_unitsWithZeroEquiv_eq_units_val (WithZero.unitsWithZeroEquiv.symm a),
      ← WithZero.coe_unitsWithZeroEquiv_eq_units_val (WithZero.unitsWithZeroEquiv.symm b),
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact Valuation.HasExtension.mapValueGroup₀_monotone v w (WithZero.coe_le_coe.mpr hab)

@[simp]
theorem coe_valueGroupOrderHom (v : Valuation K Γ₀) {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation L Γw) [v.HasExtension w]
    (g : ValueGroup v) :
    ((valueGroupOrderHom v w g : ValueGroup w) : WithZero (ValueGroup w)) =
      Valuation.HasExtension.mapValueGroup₀ v w (g : WithZero (ValueGroup v)) := by
  change ((WithZero.unitsWithZeroEquiv
    (Units.map (Valuation.HasExtension.mapValueGroup₀ v w).toMonoidHom
      (WithZero.unitsWithZeroEquiv.symm g)) : ValueGroup w) : WithZero (ValueGroup w)) = _
  rw [WithZero.coe_unitsWithZeroEquiv_eq_units_val]
  simp only [Units.coe_map]
  change (Valuation.HasExtension.mapValueGroup₀ v w
      ((WithZero.unitsWithZeroEquiv.symm g : (WithZero (ValueGroup v))ˣ) :
        WithZero (ValueGroup v)) : WithZero (ValueGroup w)) = _
  rw [← WithZero.coe_unitsWithZeroEquiv_eq_units_val (WithZero.unitsWithZeroEquiv.symm g),
    MulEquiv.apply_symm_apply]

theorem valueGroupOrderHom_strictMono (v : Valuation K Γ₀) {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation L Γw) [v.HasExtension w] :
    StrictMono (valueGroupOrderHom v w) := by
  intro a b hab
  rw [← WithZero.coe_lt_coe, coe_valueGroupOrderHom, coe_valueGroupOrderHom]
  exact Valuation.HasExtension.mapValueGroup₀_strictMono v w (WithZero.coe_lt_coe.mpr hab)

theorem valueGroupOrderHom_injective (v : Valuation K Γ₀) {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation L Γw) [v.HasExtension w] :
    Function.Injective (valueGroupOrderHom v w) :=
  (valueGroupOrderHom_strictMono v w).injective

/-- The ramification index `e(w | v) = [Γ_w : Γ_v]` of an extension `w` of `v`. -/
noncomputable def ramificationIndex (v : Valuation K Γ₀) {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation L Γw) [v.HasExtension w] : ℕ :=
  (valueGroupOrderHom v w).toMonoidHom.range.index

/-- The residue degree `f(w | v) = [κ_w : κ_v]` of an extension `w` of `v`. -/
noncomputable def residueDegree (v : Valuation K Γ₀) {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation L Γw) [v.HasExtension w] : ℕ :=
  Module.finrank (IsLocalRing.ResidueField v.valuationSubring)
    (IsLocalRing.ResidueField w.valuationSubring)

/-- The additive order-preserving group homomorphism
`Additive (ValueGroup v) →+o Additive (ValueGroup w)` induced by `v.HasExtension w`. -/
noncomputable def addValueGroupOrderHom (v : Valuation K Γ₀) {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation L Γw) [v.HasExtension w] :
    Additive (ValueGroup v) →+o Additive (ValueGroup w) where
  toAddMonoidHom := MonoidHom.toAdditive (valueGroupOrderHom v w).toMonoidHom
  monotone' _ _ hab := (valueGroupOrderHom v w).monotone' hab

/-- Strict monotonicity of the additive value-group embedding `addValueGroupOrderHom v w`. -/
theorem addValueGroupOrderHom_strictMono (v : Valuation K Γ₀) {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation L Γw) [v.HasExtension w] :
    StrictMono (addValueGroupOrderHom v w) :=
  valueGroupOrderHom_strictMono v w

/-- Injectivity of the additive value-group embedding `addValueGroupOrderHom v w`. -/
theorem addValueGroupOrderHom_injective (v : Valuation K Γ₀) {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation L Γw) [v.HasExtension w] :
    Function.Injective (addValueGroupOrderHom v w) :=
  (addValueGroupOrderHom_strictMono v w).injective

/-- Lifting a monotone map `f : M → N` to `WithTop M → WithTop N` preserves monotonicity. -/
theorem withTop_map_mono {M N : Type*} [Preorder M] [Preorder N] {f : M → N}
    (hf : Monotone f) : Monotone (WithTop.map f) := by
  intro a b hab
  cases a with
  | top =>
    cases b with
    | top => exact le_rfl
    | coe b => exact absurd hab (WithTop.coe_lt_top b).not_ge
  | coe a =>
    cases b with
    | top => exact le_top
    | coe b => exact WithTop.coe_le_coe.mpr (hf (WithTop.coe_le_coe.mp hab))

/-- Lifting a strictly monotone map `f : M → N` to `WithTop M → WithTop N` preserves strict
monotonicity. -/
theorem withTop_map_strictMono {M N : Type*} [Preorder M] [Preorder N] {f : M → N}
    (hf : StrictMono f) : StrictMono (WithTop.map f) := by
  intro a b hab
  cases a with
  | top => exact absurd hab not_top_lt
  | coe a =>
    cases b with
    | top => exact WithTop.coe_lt_top (f a)
    | coe b => exact WithTop.coe_lt_coe.mpr (hf (WithTop.coe_lt_coe.mp hab))

private def withTopOrderAddMonoidHom {M N : Type*} [AddCommMonoid M] [Preorder M]
    [AddCommMonoid N] [Preorder N] (f : M →+o N) :
    WithTop M →+o WithTop N where
  toFun := WithTop.map f
  map_zero' := by
    change WithTop.map f (0 : M) = (0 : N)
    rw [WithTop.map_coe, map_zero]
  map_add' x y := by
    cases x <;> cases y <;> simp [← WithTop.coe_add]
  monotone' := withTop_map_mono f.monotone'

/-- Compatibility of `addValValueGroup` with `algebraMap K L` for an extension `w` of `v`. -/
theorem addValValueGroup_algebraMap (v : Valuation K Γ₀) {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation L Γw) [v.HasExtension w] (x : K) :
    w.addValValueGroup (algebraMap K L x) =
      WithTop.map (addValueGroupOrderHom v w) (v.addValValueGroup x) := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hrx : v.restrict x ≠ 0 := (v.restrict_eq_zero_iff).not.mpr (v.ne_zero_iff.mpr hx)
    obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp hrx
    rw [Valuation.addValValueGroup_apply, Valuation.addValValueGroup_apply,
      ← Valuation.HasExtension.mapValueGroup₀_apply_restrict v w x, ← hg,
      ← coe_valueGroupOrderHom v w g]
    change WithZero.negLog (M := Additive (ValueGroup w))
        (WithZero.exp (addValueGroupOrderHom v w (Additive.ofMul g))) =
      WithTop.map (addValueGroupOrderHom v w)
        (WithZero.negLog (M := Additive (ValueGroup v)) (WithZero.exp (Additive.ofMul g)))
    rw [WithZero.negLog_exp, WithZero.negLog_exp, WithTop.map_coe, _root_.map_neg]

/-- The finite additive valuation `w(x) ∈ Additive (ValueGroup w)` of a nonzero element `x ∈ L`. -/
noncomputable def addValFinite {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation F Γ) {x : F} (hx : x ≠ 0) : Additive (ValueGroup u) :=
  WithTop.untop (u.addValValueGroup x)
    ((u.addValValueGroup_eq_top).not.mpr (u.ne_zero_iff.mpr hx))

@[simp]
theorem coe_addValFinite {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation F Γ) {x : F} (hx : x ≠ 0) :
    (addValFinite u hx : WithTop (Additive (ValueGroup u))) = u.addValValueGroup x :=
  WithTop.coe_untop _ _

@[simp]
theorem addValFinite_one {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation F Γ) :
    addValFinite u (one_ne_zero : (1 : F) ≠ 0) = 0 := by
  apply WithTop.coe_injective
  simp

@[simp]
theorem addValFinite_mul {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    addValFinite u (mul_ne_zero hx hy) = addValFinite u hx + addValFinite u hy := by
  apply WithTop.coe_injective
  simp [AddValuation.map_mul]

@[simp]
theorem addValFinite_inv {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation F Γ) {x : F} (hx : x ≠ 0) :
    addValFinite u (inv_ne_zero hx) = -addValFinite u hx := by
  apply WithTop.coe_injective
  simp [AddValuation.map_inv]

@[simp]
theorem addValFinite_div {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    addValFinite u (div_ne_zero hx hy) = addValFinite u hx - addValFinite u hy := by
  apply WithTop.coe_injective
  simp [AddValuation.map_div]

@[simp]
theorem addValFinite_pow {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation F Γ) {x : F} (hx : x ≠ 0) (n : ℕ) :
    addValFinite u (pow_ne_zero n hx) = n • addValFinite u hx := by
  apply WithTop.coe_injective
  simp [AddValuation.map_pow]

@[simp]
theorem addValFinite_zpow {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation F Γ) {x : F} (hx : x ≠ 0) (n : ℤ) :
    addValFinite u (zpow_ne_zero n hx) = n • addValFinite u hx := by
  cases n with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul] using addValFinite_pow u hx k
  | negSucc k =>
    simpa only [zpow_negSucc, negSucc_zsmul] using
      (addValFinite_inv u (pow_ne_zero (k + 1) hx)).trans
        (congrArg Neg.neg (addValFinite_pow u hx (k + 1)))

theorem addValFinite_algebraMap (v : Valuation K Γ₀) {Γw : Type*}
    [LinearOrderedCommGroupWithZero Γw] (w : Valuation L Γw) [v.HasExtension w]
    {x : K} (hx : x ≠ 0) :
    addValFinite w ((map_ne_zero (algebraMap K L)).mpr hx) =
      addValueGroupOrderHom v w (addValFinite v hx) := by
  apply WithTop.coe_injective
  rw [coe_addValFinite, addValValueGroup_algebraMap v w, ← coe_addValFinite v hx, WithTop.map_coe]

theorem surjective_addValFinite {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    (u : Valuation F Γ) :
    ∀ γ : Additive (ValueGroup u), ∃ (x : F) (hx : x ≠ 0), addValFinite u hx = γ := by
  intro γ
  let g : (MonoidWithZeroHom.ValueGroup₀ (u : F →*₀ Γ))ˣ :=
    WithZero.unitsWithZeroEquiv.symm (-γ).toMul
  obtain ⟨r, s, hr, hs, hrs⟩ := Valuation.exists_div_eq_of_unit u g
  have hr0 : r ≠ 0 := (u.ne_zero_iff).mp hr.ne'
  have hs0 : s ≠ 0 := (u.ne_zero_iff).mp hs.ne'
  refine ⟨r / s, div_ne_zero hr0 hs0, ?_⟩
  apply WithTop.coe_injective
  rw [coe_addValFinite, Valuation.addValValueGroup_apply, map_div₀, hrs]
  change WithZero.negLog (WithZero.exp (-γ)) = (γ : WithTop (Additive (ValueGroup u)))
  rw [WithZero.negLog_exp, neg_neg]

theorem addValValueGroup_nonneg_iff_val_le_one {F Γ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ] (u : Valuation F Γ) {x : F} :
    0 ≤ u.addValValueGroup x ↔ u x ≤ 1 := by
  rw [Valuation.addValValueGroup_apply, ← WithZero.negLog_one (M := Additive (ValueGroup u))]
  trans (u.restrict x ≤ 1)
  · exact WithZero.negLog_le_negLog
  · rw [← map_one u.restrict, Valuation.restrict_le_iff, map_one]

theorem addValValueGroup_pos_iff_val_lt_one {F Γ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ] (u : Valuation F Γ) {x : F} :
    0 < u.addValValueGroup x ↔ u x < 1 := by
  rw [← not_le, ← not_le, not_iff_not, Valuation.addValValueGroup_apply,
    ← WithZero.negLog_one (M := Additive (ValueGroup u))]
  trans (1 ≤ u.restrict x)
  · exact WithZero.negLog_le_negLog
  · rw [← map_one u.restrict, Valuation.restrict_le_iff, map_one]

theorem addValValueGroup_eq_zero_iff_val_eq_one {F Γ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ] (u : Valuation F Γ) {x : F} :
    u.addValValueGroup x = 0 ↔ u x = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff]
  have h1 : u.addValValueGroup x ≤ 0 ↔ 1 ≤ u x := by
    rw [Valuation.addValValueGroup_apply, ← WithZero.negLog_one (M := Additive (ValueGroup u))]
    trans (1 ≤ u.restrict x)
    · exact WithZero.negLog_le_negLog
    · rw [← map_one u.restrict, Valuation.restrict_le_iff, map_one]
  rw [h1, addValValueGroup_nonneg_iff_val_le_one, and_comm]

theorem mem_maximalIdeal_valuationSubring_iff {F Γ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ] (u : Valuation F Γ) (a : u.valuationSubring) :
    a ∈ maximalIdeal u.valuationSubring ↔ u (a : F) < 1 := by
  rw [← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    Valuation.mem_valuationSubring_iff]
  by_cases ha : (a : F) = 0
  · simp [ha]
  · simp only [ha, false_or, map_inv₀, not_le, one_lt_inv_iff₀]
    exact and_iff_right (u.pos_iff.mpr ha)

theorem residue_valuationSubring_eq_zero_iff {F Γ : Type*} [Field F]
    [LinearOrderedCommGroupWithZero Γ] (u : Valuation F Γ) (a : u.valuationSubring) :
    IsLocalRing.residue u.valuationSubring a = 0 ↔ u (a : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, mem_maximalIdeal_valuationSubring_iff]

end ValueGroupAndIndices

section SingleExtensionBound

variable {K L Γ₀ Γw : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γw]

private theorem addValValueGroup_sum_mul_eq_inf (v : Valuation K Γ₀) (w : Valuation L Γw)
    [v.HasExtension w] {n : ℕ} (a : Fin n → L)
    (ha0 : ∀ i, w.addValValueGroup (a i) = 0)
    (ha_li : LinearIndependent (IsLocalRing.ResidueField v.valuationSubring)
      (fun i ↦ IsLocalRing.residue w.valuationSubring
        ⟨a i, (Valuation.mem_valuationSubring_iff w _).mpr
          ((addValValueGroup_nonneg_iff_val_le_one w).mp (ha0 i).ge)⟩))
    (c : Fin n → K) :
    w.addValValueGroup (∑ i : Fin n, algebraMap K L (c i) * a i) =
      Finset.univ.inf fun i : Fin n ↦
        WithTop.map (addValueGroupOrderHom v w) (v.addValValueGroup (c i)) := by
  classical
  have ha_mem : ∀ i, a i ∈ w.valuationSubring := fun i ↦
    (Valuation.mem_valuationSubring_iff w _).mpr
      ((addValValueGroup_nonneg_iff_val_le_one w).mp (ha0 i).ge)
  by_cases hall : ∀ i, c i = 0
  · have hzero : (∑ i : Fin n, algebraMap K L (c i) * a i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hall i]
    rw [hzero, AddValuation.map_zero]
    symm
    rw [Finset.inf_eq_top_iff]
    intro i _
    simp [hall i]
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    obtain ⟨k, _, hkmin⟩ :=
      Finset.exists_min_image Finset.univ (fun i ↦ v.addValValueGroup (c i))
        ⟨i₀, Finset.mem_univ i₀⟩
    have hvk_lt : v.addValValueGroup (c k) < ⊤ :=
      (hkmin i₀ (Finset.mem_univ i₀)).trans_lt
        (lt_top_iff_ne_top.mpr ((v.addValValueGroup_eq_top).not.mpr (v.ne_zero_iff.mpr hi₀)))
    have hk0 : c k ≠ 0 := by
      intro hck
      rw [hck, AddValuation.map_zero] at hvk_lt
      exact lt_irrefl ⊤ hvk_lt
    let d : Fin n → K := fun i ↦ (c k)⁻¹ * c i
    have hd_nonneg : ∀ i, 0 ≤ v.addValValueGroup (d i) := fun i ↦ by
      by_cases hci : c i = 0
      · simp [d, hci]
      · have hdi : d i = (c k)⁻¹ * c i := rfl
        rw [hdi, ← coe_addValFinite v (mul_ne_zero (inv_ne_zero hk0) hci),
          addValFinite_mul v (inv_ne_zero hk0) hci, addValFinite_inv v hk0, WithTop.coe_nonneg]
        have hle := hkmin i (Finset.mem_univ i)
        rw [← coe_addValFinite v hk0, ← coe_addValFinite v hci, WithTop.coe_le_coe] at hle
        rw [← sub_eq_neg_add, sub_nonneg]
        exact hle
    have hd_mem : ∀ i, d i ∈ v.valuationSubring := fun i ↦
      (Valuation.mem_valuationSubring_iff v _).mpr
        ((addValValueGroup_nonneg_iff_val_le_one v).mp (hd_nonneg i))
    have hres_ne : IsLocalRing.residue w.valuationSubring
        ⟨∑ i : Fin n, algebraMap K L (d i) * a i, w.valuationSubring.sum_mem fun i _ ↦
          w.valuationSubring.mul_mem _ _
            (ValuationSubring.mem_comap.mp
              (by rw [comap_valuationSubring_of_hasExtension v w]; exact hd_mem i))
            (ha_mem i)⟩ ≠ 0 := by
      intro hres0
      have hlin : ∑ i : Fin n,
          IsLocalRing.residue v.valuationSubring ⟨d i, hd_mem i⟩ •
            IsLocalRing.residue w.valuationSubring ⟨a i, ha_mem i⟩ = 0 := by
        rw [← hres0]
        symm
        trans ∑ i : Fin n,
          IsLocalRing.residue w.valuationSubring
            (algebraMap v.valuationSubring w.valuationSubring ⟨d i, hd_mem i⟩ *
              ⟨a i, ha_mem i⟩)
        · rw [← map_sum]
          congr 1
          ext
          simp
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, ← Valuation.HasExtension.algebraMap_residue_eq_residue_algebraMap,
            Algebra.smul_def]
      have hdk := Fintype.linearIndependent_iff.mp ha_li _ hlin k
      have hdk1 : (⟨d k, hd_mem k⟩ : v.valuationSubring) = 1 :=
        Subtype.ext (inv_mul_cancel₀ hk0)
      rw [hdk1, map_one] at hdk
      exact one_ne_zero hdk
    have hsum_val : w.addValValueGroup (∑ i : Fin n, algebraMap K L (d i) * a i) = 0 := by
      apply le_antisymm
      · rw [← not_lt, addValValueGroup_pos_iff_val_lt_one w,
          ← residue_valuationSubring_eq_zero_iff w ⟨∑ i : Fin n, algebraMap K L (d i) * a i, _⟩]
        exact hres_ne
      · refine AddValuation.map_le_sum _ fun i _ ↦ ?_
        rw [AddValuation.map_mul, ha0 i, add_zero, addValValueGroup_algebraMap v w,
          ← (withTopOrderAddMonoidHom (addValueGroupOrderHom v w)).map_zero']
        exact (withTopOrderAddMonoidHom (addValueGroupOrderHom v w)).monotone' (hd_nonneg i)
    have hsplit : (∑ i : Fin n, algebraMap K L (c i) * a i) =
        algebraMap K L (c k) * ∑ i : Fin n, algebraMap K L (d i) * a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [d, map_mul]
      rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hk0, map_one, one_mul]
    rw [hsplit, AddValuation.map_mul, hsum_val, add_zero, addValValueGroup_algebraMap v w]
    symm
    refine le_antisymm (Finset.inf_le (Finset.mem_univ k)) (Finset.le_inf fun i _ ↦ ?_)
    exact withTop_map_mono (OrderHomClass.monotone (addValueGroupOrderHom v w))
      (hkmin i (Finset.mem_univ i))

/-- Valuation identity for products `a_i * b_j` where `a_i` have residue-field linear independence
and `w(b_j)` lie in distinct cosets modulo `Γ_v` (Lemma `\label{ef}`, first part). -/
theorem valuation_sum_mul_eq (v : Valuation K Γ₀) (w : Valuation L Γw) [v.HasExtension w]
    {n m : ℕ} (a : Fin n → L)
    (ha0 : ∀ i, w.addValValueGroup (a i) = 0)
    (ha_li : LinearIndependent (IsLocalRing.ResidueField v.valuationSubring)
      (fun i ↦ IsLocalRing.residue w.valuationSubring
        ⟨a i, (Valuation.mem_valuationSubring_iff w _).mpr
          ((addValValueGroup_nonneg_iff_val_le_one w).mp (ha0 i).ge)⟩))
    (b : Fin m → L) (hb0 : ∀ j, b j ≠ 0)
    (hb_coset : Pairwise fun j₁ j₂ ↦
      (QuotientAddGroup.mk (addValFinite w (hb0 j₁)) :
        Additive (ValueGroup w) ⧸ (addValueGroupOrderHom v w).toAddMonoidHom.range) ≠
      QuotientAddGroup.mk (addValFinite w (hb0 j₂)))
    (c : Fin n → Fin m → K) :
    w.addValValueGroup (∑ i : Fin n, ∑ j : Fin m, algebraMap K L (c i j) * a i * b j) =
      Finset.univ.inf fun p : Fin n × Fin m ↦
        w.addValValueGroup (algebraMap K L (c p.1 p.2) * a p.1 * b p.2) := by
  classical
  let S : Fin m → L := fun j ↦ ∑ i : Fin n, algebraMap K L (c i j) * a i * b j
  have hS_eq : ∀ j : Fin m, w.addValValueGroup (S j) =
      Finset.univ.inf fun i : Fin n ↦
        w.addValValueGroup (algebraMap K L (c i j) * a i * b j) := by
    intro j
    have hfac : S j = (∑ i : Fin n, algebraMap K L (c i j) * a i) * b j := by
      rw [Finset.sum_mul]
    rw [hfac, AddValuation.map_mul, addValValueGroup_sum_mul_eq_inf v w a ha0 ha_li (fun i ↦ c i j)]
    have hinf_add :
        (Finset.univ.inf fun i : Fin n ↦
          WithTop.map (addValueGroupOrderHom v w) (v.addValValueGroup (c i j))) +
          w.addValValueGroup (b j) =
        Finset.univ.inf fun i : Fin n ↦
          WithTop.map (addValueGroupOrderHom v w) (v.addValValueGroup (c i j)) +
            w.addValValueGroup (b j) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.inf_insert, Finset.inf_insert, ← ih]
        exact min_add _ _ (w.addValValueGroup (b j))
    rw [hinf_add]
    refine Finset.inf_congr rfl fun i _ ↦ ?_
    rw [AddValuation.map_mul, AddValuation.map_mul, ha0 i, add_zero,
      addValValueGroup_algebraMap v w]
  have hS_coset : ∀ j : Fin m, (hSj : S j ≠ 0) →
      (QuotientAddGroup.mk (addValFinite w hSj) :
        Additive (ValueGroup w) ⧸ (addValueGroupOrderHom v w).toAddMonoidHom.range) =
      QuotientAddGroup.mk (addValFinite w (hb0 j)) := by
    intro j hSj
    have hex : ∃ i : Fin n, c i j ≠ 0 := by
      by_contra! hzero
      apply hSj
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hzero i]
    obtain ⟨i₀, hi₀⟩ := hex
    obtain ⟨k, _, hkmin⟩ := Finset.exists_min_image Finset.univ
      (fun i ↦ w.addValValueGroup (algebraMap K L (c i j) * a i * b j))
      ⟨i₀, Finset.mem_univ i₀⟩
    have hval_eq : w.addValValueGroup (S j) =
        w.addValValueGroup (algebraMap K L (c k j) * a k * b j) := by
      rw [hS_eq j]
      exact le_antisymm (Finset.inf_le (Finset.mem_univ k))
        (Finset.le_inf fun i _ ↦ hkmin i (Finset.mem_univ i))
    have hck0 : c k j ≠ 0 := by
      intro hck
      rw [hck, map_zero, zero_mul, zero_mul, AddValuation.map_zero,
        Valuation.addValValueGroup_eq_top, w.zero_iff] at hval_eq
      exact hSj hval_eq
    have hfin : addValFinite w hSj =
        addValueGroupOrderHom v w (addValFinite v hck0) + addValFinite w (hb0 j) := by
      apply WithTop.coe_injective
      rw [coe_addValFinite, hval_eq, AddValuation.map_mul, AddValuation.map_mul, ha0 k, add_zero,
        addValValueGroup_algebraMap v w, ← coe_addValFinite v hck0, WithTop.map_coe,
        ← coe_addValFinite w (hb0 j), WithTop.coe_add]
    rw [QuotientAddGroup.eq_iff_sub_mem, hfin, add_sub_cancel_right]
    exact ⟨addValFinite v hck0, rfl⟩
  have hsum_comm : (∑ i : Fin n, ∑ j : Fin m, algebraMap K L (c i j) * a i * b j) =
      ∑ j : Fin m, S j := Finset.sum_comm
  rw [hsum_comm]
  have hS_step : w.addValValueGroup (∑ j : Fin m, S j) =
      Finset.univ.inf fun j : Fin m ↦ w.addValValueGroup (S j) := by
    by_cases hSall : ∀ j, S j = 0
    · have hzero : (∑ j : Fin m, S j) = 0 := Finset.sum_eq_zero fun j _ ↦ hSall j
      rw [hzero, AddValuation.map_zero]
      symm
      rw [Finset.inf_eq_top_iff]
      intro j _
      simp [hSall j]
    · push Not at hSall
      obtain ⟨j₀, hj₀⟩ := hSall
      obtain ⟨l, _, hlmin⟩ :=
        Finset.exists_min_image Finset.univ (fun j ↦ w.addValValueGroup (S j))
          ⟨j₀, Finset.mem_univ j₀⟩
      have hSl_lt : w.addValValueGroup (S l) < ⊤ :=
        (hlmin j₀ (Finset.mem_univ j₀)).trans_lt
          (lt_top_iff_ne_top.mpr ((w.addValValueGroup_eq_top).not.mpr (w.ne_zero_iff.mpr hj₀)))
      have hSl0 : S l ≠ 0 := fun hSl ↦ by
        rw [hSl, AddValuation.map_zero] at hSl_lt
        exact lt_irrefl ⊤ hSl_lt
      have heq_l : w.addValValueGroup (∑ j : Fin m, S j) = w.addValValueGroup (S l) := by
        refine addValuation_map_sum_eq_of_lt w.addValValueGroup (Finset.mem_univ l) fun j hj ↦ ?_
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] at hj
        by_cases hSj : S j = 0
        · rw [hSj, AddValuation.map_zero]
          exact hSl_lt
        · refine lt_of_le_of_ne (hlmin j (Finset.mem_univ j)) fun heq ↦ hb_coset hj ?_
          rw [← hS_coset l hSl0, ← hS_coset j hSj]
          congr 1
          apply WithTop.coe_injective
          rw [coe_addValFinite, coe_addValFinite, heq]
      rw [heq_l]
      exact le_antisymm (Finset.le_inf fun j _ ↦ hlmin j (Finset.mem_univ j))
        (Finset.inf_le (Finset.mem_univ l))
  rw [hS_step]
  simp_rw [hS_eq]
  exact (Finset.inf_product_right Finset.univ Finset.univ (fun p : Fin n × Fin m ↦
    w.addValValueGroup (algebraMap K L (c p.1 p.2) * a p.1 * b p.2))).symm

/-- Linear independence over `K` of products `a_i * b_j` where `a_i` have residue-field linear
independence and `w(b_j)` lie in distinct cosets modulo `Γ_v` (Lemma `\label{ef}`, second part). -/
theorem linearIndependent_mul_of_residue_and_coset (v : Valuation K Γ₀) (w : Valuation L Γw)
    [v.HasExtension w] {n m : ℕ} (a : Fin n → L)
    (ha0 : ∀ i, w.addValValueGroup (a i) = 0)
    (ha_li : LinearIndependent (IsLocalRing.ResidueField v.valuationSubring)
      (fun i ↦ IsLocalRing.residue w.valuationSubring
        ⟨a i, (Valuation.mem_valuationSubring_iff w _).mpr
          ((addValValueGroup_nonneg_iff_val_le_one w).mp (ha0 i).ge)⟩))
    (b : Fin m → L) (hb0 : ∀ j, b j ≠ 0)
    (hb_coset : Pairwise fun j₁ j₂ ↦
      (QuotientAddGroup.mk (addValFinite w (hb0 j₁)) :
        Additive (ValueGroup w) ⧸ (addValueGroupOrderHom v w).toAddMonoidHom.range) ≠
      QuotientAddGroup.mk (addValFinite w (hb0 j₂))) :
    LinearIndependent K (fun p : Fin n × Fin m ↦ a p.1 * b p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum p
  by_contra hcp
  have hsum' : (∑ i : Fin n, ∑ j : Fin m, algebraMap K L (c (i, j)) * a i * b j) = 0 := by
    rw [← Fintype.sum_prod_type']
    refine Eq.trans (Finset.sum_congr rfl fun q _ ↦ ?_) hsum
    rw [Algebra.smul_def, mul_assoc]
  have hval := valuation_sum_mul_eq v w a ha0 ha_li b hb0 hb_coset (fun i j ↦ c (i, j))
  rw [hsum', AddValuation.map_zero] at hval
  have hle : w.addValValueGroup (algebraMap K L (c p) * a p.1 * b p.2) ≤ ⊤ := le_top
  have hge : ⊤ ≤ w.addValValueGroup (algebraMap K L (c p) * a p.1 * b p.2) :=
    hval ▸ Finset.inf_le (Finset.mem_univ p)
  have htop : w.addValValueGroup (algebraMap K L (c p) * a p.1 * b p.2) = ⊤ :=
    le_antisymm hle hge
  rw [Valuation.addValValueGroup_eq_top, w.zero_iff, mul_eq_zero, mul_eq_zero] at htop
  rcases htop with (hck | hak) | hbk
  · exact hcp (FaithfulSMul.algebraMap_injective K L (hck.trans (map_zero _).symm))
  · have h0 := ha0 p.1
    rw [hak, AddValuation.map_zero] at h0
    exact WithTop.top_ne_zero h0
  · exact hb0 p.2 hbk

/-- For a finite extension `L / K` and an extension `w` of `v`, `Γ_v` has finite index in
`Γ_w`. -/
theorem finiteIndex_valueGroupRange (v : Valuation K Γ₀) [Module.Finite K L]
    (w : Valuation L Γw) [v.HasExtension w] :
    (valueGroupOrderHom v w).toMonoidHom.range.FiniteIndex := by
  have hfin_res : Module.Finite (IsLocalRing.ResidueField v.valuationSubring)
      (IsLocalRing.ResidueField w.valuationSubring) :=
    finite_residueField_of_hasExtension v w
  let f := residueDegree v w
  let bas := Module.finBasis (IsLocalRing.ResidueField v.valuationSubring)
    (IsLocalRing.ResidueField w.valuationSubring)
  have hbas_ne : ∀ i : Fin f, bas i ≠ 0 := bas.ne_zero
  choose a ha using fun i : Fin f ↦ IsLocalRing.residue_surjective (bas i)
  have ha0 : ∀ i : Fin f, w.addValValueGroup (a i : L) = 0 := fun i ↦ by
    rw [addValValueGroup_eq_zero_iff_val_eq_one]
    apply le_antisymm ((Valuation.mem_valuationSubring_iff w _).mp (a i).2)
    rw [← not_lt, ← residue_valuationSubring_eq_zero_iff w (a i), ha i]
    exact hbas_ne i
  have ha_li : LinearIndependent (IsLocalRing.ResidueField v.valuationSubring)
      (fun i : Fin f ↦ IsLocalRing.residue w.valuationSubring
        ⟨(a i : L), (Valuation.mem_valuationSubring_iff w _).mpr
          ((addValValueGroup_nonneg_iff_val_le_one w).mp (ha0 i).ge)⟩) := by
    have hfun :
        (fun i : Fin f ↦ IsLocalRing.residue w.valuationSubring
          ⟨(a i : L), (Valuation.mem_valuationSubring_iff w _).mpr
            ((addValValueGroup_nonneg_iff_val_le_one w).mp (ha0 i).ge)⟩) = bas :=
      funext ha
    rw [hfun]
    exact bas.linearIndependent
  let Q := Additive (ValueGroup w) ⧸ (addValueGroupOrderHom v w).toAddMonoidHom.range
  have hbound : ∀ (m : ℕ), (Fin m ↪ Q) → m ≤ Module.finrank K L := by
    intro m emb
    let γ : Fin m → Additive (ValueGroup w) := fun j ↦ Quotient.out (emb j)
    have hγ : ∀ j : Fin m, QuotientAddGroup.mk (γ j) = emb j := fun j ↦ Quotient.out_eq (emb j)
    choose b hb0 hb_val using fun j : Fin m ↦ surjective_addValFinite w (γ j)
    have hb_coset : Pairwise fun j₁ j₂ ↦
        (QuotientAddGroup.mk (addValFinite w (hb0 j₁)) : Q) ≠
        QuotientAddGroup.mk (addValFinite w (hb0 j₂)) := by
      intro j₁ j₂ hij heq
      rw [hb_val j₁, hb_val j₂, hγ j₁, hγ j₂] at heq
      exact hij (emb.injective heq)
    have hli := linearIndependent_mul_of_residue_and_coset v w (fun i ↦ (a i : L)) ha0 ha_li
      b hb0 hb_coset
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
    have hfpos : 0 < f := Module.finrank_pos
    calc
      m = 1 * m := (one_mul m).symm
      _ ≤ f * m := Nat.mul_le_mul_right m hfpos
      _ ≤ Module.finrank K L := hcard
  have hfinQ : Finite Q := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    have emb : Fin (Module.finrank K L + 1) ↪ Q :=
      ⟨fun i ↦ Infinite.natEmbedding Q i,
        (Infinite.natEmbedding Q).injective.comp Fin.val_injective⟩
    have hle := hbound (Module.finrank K L + 1) emb
    omega
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  let eQ : Additive (ValueGroup w) ⧸ (addValueGroupOrderHom v w).toAddMonoidHom.range ≃
      ValueGroup w ⧸ (valueGroupOrderHom v w).toMonoidHom.range :=
    { toFun := Quotient.map' Additive.toMul fun x y h ↦ by obtain ⟨α, hα⟩ := h; exact ⟨α, hα⟩
      invFun := Quotient.map' Additive.ofMul fun x y h ↦ by obtain ⟨α, hα⟩ := h; exact ⟨α, hα⟩
      left_inv := fun q ↦ by induction q using Quotient.inductionOn'; rfl
      right_inv := fun q ↦ by induction q using Quotient.inductionOn'; rfl }
  exact Finite.of_equiv Q eQ

/-- For a finite extension `L / K` and an extension `w` of `v`, `0 < ramificationIndex v w`. -/
theorem ramificationIndex_pos (v : Valuation K Γ₀) [Module.Finite K L]
    (w : Valuation L Γw) [v.HasExtension w] :
    0 < ramificationIndex v w := by
  have _ := finiteIndex_valueGroupRange v w
  dsimp only [ramificationIndex]
  exact Subgroup.index_pos

/-- For a finite extension `L / K` and an extension `w` of `v`, `0 < residueDegree v w`. -/
theorem residueDegree_pos (v : Valuation K Γ₀) [Module.Finite K L]
    (w : Valuation L Γw) [v.HasExtension w] :
    0 < residueDegree v w :=
  have _ := finite_residueField_of_hasExtension v w
  Module.finrank_pos

/-- Single-extension fundamental inequality: for a finite extension `L / K` and any extension `w`
of `v` to `L`, `e(w | v) * f(w | v) ≤ [L : K]`. -/
theorem ramificationIndex_mul_residueDegree_le_finrank (v : Valuation K Γ₀) [Module.Finite K L]
    (w : Valuation L Γw) [v.HasExtension w] :
    ramificationIndex v w * residueDegree v w ≤ Module.finrank K L := by
  have hfin_res : Module.Finite (IsLocalRing.ResidueField v.valuationSubring)
      (IsLocalRing.ResidueField w.valuationSubring) :=
    finite_residueField_of_hasExtension v w
  have _ := finiteIndex_valueGroupRange v w
  let f := residueDegree v w
  let e := ramificationIndex v w
  let bas := Module.finBasis (IsLocalRing.ResidueField v.valuationSubring)
    (IsLocalRing.ResidueField w.valuationSubring)
  have hbas_ne : ∀ i : Fin f, bas i ≠ 0 := bas.ne_zero
  choose a ha using fun i : Fin f ↦ IsLocalRing.residue_surjective (bas i)
  have ha0 : ∀ i : Fin f, w.addValValueGroup (a i : L) = 0 := fun i ↦ by
    rw [addValValueGroup_eq_zero_iff_val_eq_one]
    apply le_antisymm ((Valuation.mem_valuationSubring_iff w _).mp (a i).2)
    rw [← not_lt, ← residue_valuationSubring_eq_zero_iff w (a i), ha i]
    exact hbas_ne i
  have ha_li : LinearIndependent (IsLocalRing.ResidueField v.valuationSubring)
      (fun i : Fin f ↦ IsLocalRing.residue w.valuationSubring
        ⟨(a i : L), (Valuation.mem_valuationSubring_iff w _).mpr
          ((addValValueGroup_nonneg_iff_val_le_one w).mp (ha0 i).ge)⟩) := by
    have hfun :
        (fun i : Fin f ↦ IsLocalRing.residue w.valuationSubring
          ⟨(a i : L), (Valuation.mem_valuationSubring_iff w _).mpr
            ((addValValueGroup_nonneg_iff_val_le_one w).mp (ha0 i).ge)⟩) = bas :=
      funext ha
    rw [hfun]
    exact bas.linearIndependent
  let Q := Additive (ValueGroup w) ⧸ (addValueGroupOrderHom v w).toAddMonoidHom.range
  let eQ : Additive (ValueGroup w) ⧸ (addValueGroupOrderHom v w).toAddMonoidHom.range ≃
      ValueGroup w ⧸ (valueGroupOrderHom v w).toMonoidHom.range :=
    { toFun := Quotient.map' Additive.toMul fun x y h ↦ by obtain ⟨α, hα⟩ := h; exact ⟨α, hα⟩
      invFun := Quotient.map' Additive.ofMul fun x y h ↦ by obtain ⟨α, hα⟩ := h; exact ⟨α, hα⟩
      left_inv := fun q ↦ by induction q using Quotient.inductionOn'; rfl
      right_inv := fun q ↦ by induction q using Quotient.inductionOn'; rfl }
  have hfinQ : Finite Q := by
    have _ := Subgroup.finite_quotient_of_finiteIndex
      (H := (valueGroupOrderHom v w).toMonoidHom.range)
    exact Finite.of_equiv _ eQ.symm
  let _ : Fintype Q := Fintype.ofFinite Q
  have hcardQ : Fintype.card Q = e := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr eQ]
    rfl
  let qEquiv : Fin e ≃ Q := ((Fintype.equivFin Q).trans (Fin.castOrderIso hcardQ).toEquiv).symm
  let γ : Fin e → Additive (ValueGroup w) := fun j ↦ Quotient.out (qEquiv j)
  have hγ : ∀ j : Fin e, QuotientAddGroup.mk (γ j) = qEquiv j := fun j ↦ Quotient.out_eq (qEquiv j)
  choose b hb0 hb_val using fun j : Fin e ↦ surjective_addValFinite w (γ j)
  have hb_coset : Pairwise fun j₁ j₂ ↦
      (QuotientAddGroup.mk (addValFinite w (hb0 j₁)) : Q) ≠
      QuotientAddGroup.mk (addValFinite w (hb0 j₂)) := by
    intro j₁ j₂ hij heq
    rw [hb_val j₁, hb_val j₂, hγ j₁, hγ j₂] at heq
    exact hij (qEquiv.injective heq)
  have hli := linearIndependent_mul_of_residue_and_coset v w (fun i ↦ (a i : L)) ha0 ha_li
    b hb0 hb_coset
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at hcard
  exact hcard

end SingleExtensionBound

section TorsionAndDivisibleHull

variable {K L Γ₀ Γw : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γw]

/-- For an algebraic extension `L / K` and an extension `w` of `v`, `Γ_w / Γ_v` is torsion. -/
theorem isTorsion_valueGroup_quotient (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (w : Valuation L Γw) [v.HasExtension w] :
    IsAddTorsion
      (Additive (ValueGroup w) ⧸ (addValueGroupOrderHom v w).toAddMonoidHom.range) := by
  intro q
  obtain ⟨γ, rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨x, hx0, hxγ⟩ := surjective_addValFinite w γ
  obtain ⟨P, hP0, hPx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) x
  set d := P.natDegree
  have hd_ne : P.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
  have hsum : (∑ i ∈ Finset.range (d + 1), algebraMap K L (P.coeff i) * x ^ i) = 0 := by
    simp only [← Algebra.smul_def]
    rw [← Polynomial.aeval_eq_sum_range]
    exact hPx
  have hval_top : w.addValValueGroup
      (∑ i ∈ Finset.range (d + 1), algebraMap K L (P.coeff i) * x ^ i) = ⊤ := by
    rw [hsum, AddValuation.map_zero]
  have hd_val : w.addValValueGroup (algebraMap K L (P.coeff d) * x ^ d) ≠ ⊤ :=
    (w.addValValueGroup_eq_top).not.mpr (w.ne_zero_iff.mpr
      (mul_ne_zero ((map_ne_zero (algebraMap K L)).mpr hd_ne) (pow_ne_zero d hx0)))
  obtain ⟨i, hi, j, hj, hij, hvi, hvj, hv_eq⟩ :=
    addValuation_exists_map_eq_of_map_sum_eq_top w.addValValueGroup
      (Finset.self_mem_range_succ d) hd_val hval_top
  have hci0 : P.coeff i ≠ 0 := fun h0 ↦ hvi (by simp [h0])
  have hcj0 : P.coeff j ≠ 0 := fun h0 ↦ hvj (by simp [h0])
  have hterm_i : w.addValValueGroup (algebraMap K L (P.coeff i) * x ^ i) =
      ((addValueGroupOrderHom v w (addValFinite v hci0) + i • γ : Additive (ValueGroup w)) :
        WithTop (Additive (ValueGroup w))) := by
    rw [AddValuation.map_mul, AddValuation.map_pow, addValValueGroup_algebraMap v w,
      ← coe_addValFinite v hci0, ← coe_addValFinite w hx0, hxγ, WithTop.map_coe,
      ← WithTop.coe_nsmul, ← WithTop.coe_add]
  have hterm_j : w.addValValueGroup (algebraMap K L (P.coeff j) * x ^ j) =
      ((addValueGroupOrderHom v w (addValFinite v hcj0) + j • γ : Additive (ValueGroup w)) :
        WithTop (Additive (ValueGroup w))) := by
    rw [AddValuation.map_mul, AddValuation.map_pow, addValValueGroup_algebraMap v w,
      ← coe_addValFinite v hcj0, ← coe_addValFinite w hx0, hxγ, WithTop.map_coe,
      ← WithTop.coe_nsmul, ← WithTop.coe_add]
  rw [hterm_i, hterm_j, WithTop.coe_eq_coe] at hv_eq
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    refine ⟨addValFinite v hci0 - addValFinite v hcj0, ?_⟩
    rw [_root_.map_sub, sub_eq_iff_eq_add, add_comm]
    have hj_eq : j • γ = (j - i) • γ + i • γ := by
      rw [← add_nsmul, Nat.sub_add_cancel hlt.le]
    rw [hj_eq, ← add_assoc] at hv_eq
    exact add_right_cancel hv_eq
  · exact absurd rfl hij
  · refine ⟨i - j, Nat.sub_pos_of_lt hgt, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    refine ⟨addValFinite v hcj0 - addValFinite v hci0, ?_⟩
    rw [_root_.map_sub, sub_eq_iff_eq_add, add_comm]
    have hi_eq : i • γ = (i - j) • γ + j • γ := by
      rw [← add_nsmul, Nat.sub_add_cancel hgt.le]
    rw [hi_eq, ← add_assoc] at hv_eq
    exact (add_right_cancel hv_eq).symm

private noncomputable def divisibleHullOrderAddMonoidIso (v : Valuation K Γ₀)
    [Algebra.IsAlgebraic K L] (w : Valuation L Γw) [v.HasExtension w] :
    DivisibleHull (Additive (ValueGroup v)) ≃+o DivisibleHull (Additive (ValueGroup w)) :=
  let ι : Additive (ValueGroup v) →+o DivisibleHull (Additive (ValueGroup w)) :=
    (DivisibleHull.coeOrderAddMonoidHom (Additive (ValueGroup w))).comp
      (addValueGroupOrderHom v w)
  let f : DivisibleHull (Additive (ValueGroup v)) →+o DivisibleHull (Additive (ValueGroup w)) :=
    DivisibleHull.liftOrderAddMonoidHom ι
  have hinj : Function.Injective f := by
    refine DivisibleHull.liftOrderAddMonoidHom_injective ?_
    exact (DivisibleHull.mk_left_injective 1).comp (addValueGroupOrderHom_injective v w)
  have hsurj : Function.Surjective f := by
    intro y
    induction y with | mk γ s =>
    obtain ⟨k, hkpos, hk0⟩ :=
      isOfFinAddOrder_iff_nsmul_eq_zero.mp
        (isTorsion_valueGroup_quotient v w (QuotientAddGroup.mk γ))
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hk0
    obtain ⟨α, hα⟩ := hk0
    let kPNat : ℕ+ := ⟨k, hkpos⟩
    refine ⟨DivisibleHull.mk α (kPNat * s), ?_⟩
    apply nsmul_right_injective (kPNat * s).ne_zero
    dsimp only
    rw [DivisibleHull.nsmul_liftOrderAddMonoidHom_mk]
    change DivisibleHull.mk ((addValueGroupOrderHom v w).toAddMonoidHom α) 1 =
      (kPNat * s).val • DivisibleHull.mk γ s
    rw [hα, DivisibleHull.nsmul_mk, DivisibleHull.mk_eq_mk_iff_smul_eq_smul]
    simp only [PNat.one_coe, one_mul, PNat.mul_coe, smul_smul]
    rw [mul_comm s.val k]
    rfl
  OrderAddMonoidIso.ofBijective f ⟨hinj, hsurj⟩

/-- Canonical order-preserving group embedding
`Additive (ValueGroup w) →+o DivisibleHull (Additive (ValueGroup v))`
for an algebraic extension `L / K` and valuation extension `w` of `v`. -/
@[no_expose]
noncomputable def toDivisibleHull (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (w : Valuation L Γw) [v.HasExtension w] :
    Additive (ValueGroup w) →+o DivisibleHull (Additive (ValueGroup v)) :=
  ((divisibleHullOrderAddMonoidIso v w).symm :
    DivisibleHull (Additive (ValueGroup w)) →+o DivisibleHull (Additive (ValueGroup v))).comp
    (DivisibleHull.coeOrderAddMonoidHom (Additive (ValueGroup w)))

theorem toDivisibleHull_strictMono (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (w : Valuation L Γw) [v.HasExtension w] :
    StrictMono (toDivisibleHull v w) := by
  unfold toDivisibleHull
  exact (divisibleHullOrderAddMonoidIso v w).symm.strictMono.comp
    ((DivisibleHull.coeOrderAddMonoidHom (Additive (ValueGroup w))).strictMono_iff_injective.mpr
      (DivisibleHull.mk_left_injective 1))

theorem toDivisibleHull_injective (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (w : Valuation L Γw) [v.HasExtension w] :
    Function.Injective (toDivisibleHull v w) :=
  (toDivisibleHull_strictMono v w).injective

@[simp]
theorem toDivisibleHull_addValueGroupOrderHom (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (w : Valuation L Γw) [v.HasExtension w] (α : Additive (ValueGroup v)) :
    toDivisibleHull v w (addValueGroupOrderHom v w α) =
      (α : DivisibleHull (Additive (ValueGroup v))) := by
  unfold toDivisibleHull
  change (divisibleHullOrderAddMonoidIso v w).symm
      ((DivisibleHull.coeOrderAddMonoidHom (Additive (ValueGroup w)))
        (addValueGroupOrderHom v w α)) =
    (α : DivisibleHull (Additive (ValueGroup v)))
  rw [OrderAddMonoidIso.symm_apply_eq]
  exact (DivisibleHull.liftOrderAddMonoidHom_coe
    ((DivisibleHull.coeOrderAddMonoidHom (Additive (ValueGroup w))).comp
      (addValueGroupOrderHom v w)) α).symm

/-- Additive valuation on `L` with values in `WithTop (DivisibleHull (Additive (ValueGroup v)))`
induced by an extension `w` of `v`. -/
@[no_expose]
noncomputable def addValDivisibleHull (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (w : Valuation L Γw) [v.HasExtension w] :
    AddValuation L (WithTop (DivisibleHull (Additive (ValueGroup v)))) :=
  w.addValValueGroup.map (withTopOrderAddMonoidHom (toDivisibleHull v w)) rfl

@[simp]
theorem addValDivisibleHull_apply (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (w : Valuation L Γw) [v.HasExtension w] (x : L) :
    addValDivisibleHull v w x = WithTop.map (toDivisibleHull v w) (w.addValValueGroup x) := by
  unfold addValDivisibleHull
  rfl

theorem addValDivisibleHull_algebraMap (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (w : Valuation L Γw) [v.HasExtension w] (c : K) :
    addValDivisibleHull v w (algebraMap K L c) =
      WithTop.map (DivisibleHull.coeOrderAddMonoidHom (Additive (ValueGroup v)))
        (v.addValValueGroup c) := by
  rw [addValDivisibleHull_apply, addValValueGroup_algebraMap v w]
  cases h : v.addValValueGroup c with
  | top => rfl
  | coe α => simp

theorem addValDivisibleHull_lt_iff (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (w : Valuation L Γw) [v.HasExtension w] {x y : L} :
    addValDivisibleHull v w x < addValDivisibleHull v w y ↔
      w.addValValueGroup x < w.addValValueGroup y :=
  (withTop_map_strictMono (toDivisibleHull_strictMono v w)).lt_iff_lt

theorem addValDivisibleHull_le_iff (v : Valuation K Γ₀) [Algebra.IsAlgebraic K L]
    (w : Valuation L Γw) [v.HasExtension w] {x y : L} :
    addValDivisibleHull v w x ≤ addValDivisibleHull v w y ↔
      w.addValValueGroup x ≤ w.addValValueGroup y :=
  (withTop_map_strictMono (toDivisibleHull_strictMono v w)).le_iff_le

end TorsionAndDivisibleHull

end Papers.arxiv_2511_07177
