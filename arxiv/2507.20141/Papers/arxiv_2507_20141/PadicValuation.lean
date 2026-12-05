module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup B. Dixit, Sushant Kala, "A p-adic
   criterion for Lehmer's conjecture", arXiv:2507.20141, https://arxiv.org/abs/2507.20141.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2507_20141.Defs
public import TauCeti.FieldTheory.Minpoly.Primitive
public import TauCeti.NumberTheory.LocalField.AlgebraicExtension.Basic
public import TauCeti.NumberTheory.LocalField.NormalizedValuation

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.LocalField.Padic
import TauCeti.NumberTheory.LocalField.RamificationIndex
import TauCeti.RingTheory.Polynomial.GaussNorm

/-!
# Additive $p$-adic Valuation on $\overline{\mathbb{Q}_p}$

This module defines the additive $p$-adic valuation `padicValAlgCl` on `AlgebraicClosure ℚ_[p]`
extending `ord_p` via the spectral norm, together with multiplicativity, ultrametric inequalities,
agreement with `padicValInt` and the normalized local valuation, residue-class separation, and the
ultrametric Gauss identity on `TauCeti.primitiveMinpoly α`.

## Main declarations

* `Papers.arxiv_2507_20141.padicValAlgCl`: real-valued additive $p$-adic valuation on
  `AlgebraicClosure ℚ_[p]`.
* `Papers.arxiv_2507_20141.padicValAlgCl_mul`, `padicValAlgCl_pow`, `padicValAlgCl_prod`,
  `min_padicValAlgCl_le_add`, `min_padicValAlgCl_le_sub`: valuation identities and ultrametric
  inequalities.
* `Papers.arxiv_2507_20141.padicValAlgCl_intCast`, `padicValAlgCl_coe_intermediateField`,
  `mem_integer_of_padicValAlgCl_nonneg`: comparison with `padicValInt` and `𝒪[K]`.
* `Papers.arxiv_2507_20141.one_div_localRamificationIndex_le_padicValAlgCl_sub`,
  `one_div_localRamificationIndex_le_neg_padicValAlgCl`: $1 / e(K / \mathbb{Q}_p)$ lower bounds
  for same-residue differences and negative-valuation elements.
* `Papers.arxiv_2507_20141.padicValAlgCl_leadingCoeff_add_sum_min_zero_eq_zero`: ultrametric
  Gauss identity for `TauCeti.primitiveMinpoly α`.

## Source correspondence

* Section 3 (`p-adic.tex`, lines 310–355): the unique valuation
  extension $\omega$ and its local properties on $K / \mathbb{Q}_p$.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped Polynomial ValuativeRel IsLocalRing

namespace Papers.arxiv_2507_20141

section PadicValuationAlgCl

variable (p : ℕ) [Fact p.Prime]

/-- The additive $p$-adic valuation on `AlgebraicClosure ℚ_[p]` extending `ord_p` on `ℚ_[p]`
(with value `0` at `0`), defined via the unique spectral norm on `AlgebraicClosure ℚ_[p] / ℚ_[p]`.
-/
@[expose] def padicValAlgCl (z : AlgebraicClosure ℚ_[p]) : ℝ :=
  -Real.log (@Norm.norm (AlgebraicClosure ℚ_[p])
    (TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])).toNorm z) /
    Real.log p

/-- Unfolding lemma for `padicValAlgCl`. -/
theorem padicValAlgCl_def (z : AlgebraicClosure ℚ_[p]) :
    padicValAlgCl p z =
      -Real.log (@Norm.norm (AlgebraicClosure ℚ_[p])
        (TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])).toNorm z) /
        Real.log p :=
  rfl

private lemma log_prime_pos : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

/-- `padicValAlgCl p 0 = 0`. -/
@[simp]
theorem padicValAlgCl_zero : padicValAlgCl p 0 = 0 := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
  rw [padicValAlgCl_def]
  change -Real.log ‖(0 : AlgebraicClosure ℚ_[p])‖ / Real.log p = 0
  simp

/-- `padicValAlgCl p 1 = 0`. -/
@[simp]
theorem padicValAlgCl_one : padicValAlgCl p 1 = 0 := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
  rw [padicValAlgCl_def]
  change -Real.log ‖(1 : AlgebraicClosure ℚ_[p])‖ / Real.log p = 0
  simp

/-- Negation preserves `padicValAlgCl`. -/
@[simp]
theorem padicValAlgCl_neg (z : AlgebraicClosure ℚ_[p]) :
    padicValAlgCl p (-z) = padicValAlgCl p z := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
  rw [padicValAlgCl_def, padicValAlgCl_def]
  change -Real.log ‖-z‖ / Real.log p = -Real.log ‖z‖ / Real.log p
  rw [norm_neg]

/-- For nonzero `z : AlgebraicClosure ℚ_[p]`, its spectral norm equals `p ^ (-padicValAlgCl p z)`.
-/
theorem norm_eq_rpow_neg_padicValAlgCl {z : AlgebraicClosure ℚ_[p]} (hz : z ≠ 0) :
    let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
    ‖z‖ = (p : ℝ) ^ (-padicValAlgCl p z) := by
  dsimp only
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlogp : Real.log (p : ℝ) ≠ 0 := (log_prime_pos p).ne'
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [padicValAlgCl_def]
  change ‖z‖ = (p : ℝ) ^ (-(-Real.log ‖z‖ / Real.log p))
  rw [neg_div, neg_neg, Real.rpow_def_of_pos hp_pos,
    mul_div_cancel₀ _ hlogp, Real.exp_log hnorm_pos]

/-- On nonzero elements, `padicValAlgCl` reverses the order of the spectral norm. -/
theorem padicValAlgCl_le_iff_norm_ge {x y : AlgebraicClosure ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
    padicValAlgCl p x ≤ padicValAlgCl p y ↔ ‖y‖ ≤ ‖x‖ := by
  dsimp only
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
  have hlogp := log_prime_pos p
  rw [padicValAlgCl_def, padicValAlgCl_def]
  change -Real.log ‖x‖ / Real.log p ≤ -Real.log ‖y‖ / Real.log p ↔ ‖y‖ ≤ ‖x‖
  rw [div_le_div_iff_of_pos_right hlogp, neg_le_neg_iff,
    Real.log_le_log_iff (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)]

/-- Multiplicativity of `padicValAlgCl` on nonzero elements. -/
theorem padicValAlgCl_mul {x y : AlgebraicClosure ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValAlgCl p (x * y) = padicValAlgCl p x + padicValAlgCl p y := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
  rw [padicValAlgCl_def, padicValAlgCl_def, padicValAlgCl_def]
  change -Real.log ‖x * y‖ / Real.log p =
    -Real.log ‖x‖ / Real.log p + -Real.log ‖y‖ / Real.log p
  rw [norm_mul, Real.log_mul (norm_pos_iff.mpr hx).ne' (norm_pos_iff.mpr hy).ne']
  ring

/-- Natural-number powers under `padicValAlgCl` for nonzero elements. -/
theorem padicValAlgCl_pow {x : AlgebraicClosure ℚ_[p]} (hx : x ≠ 0) (n : ℕ) :
    padicValAlgCl p (x ^ n) = (n : ℝ) * padicValAlgCl p x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, padicValAlgCl_mul p (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

/-- Multiplicative inverse under `padicValAlgCl`. -/
theorem padicValAlgCl_inv (x : AlgebraicClosure ℚ_[p]) :
    padicValAlgCl p x⁻¹ = -padicValAlgCl p x := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
  rw [padicValAlgCl_def, padicValAlgCl_def]
  change -Real.log ‖x⁻¹‖ / Real.log p = -(-Real.log ‖x‖ / Real.log p)
  rw [norm_inv, Real.log_inv]
  ring

/-- Division under `padicValAlgCl` for nonzero elements. -/
theorem padicValAlgCl_div {x y : AlgebraicClosure ℚ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValAlgCl p (x / y) = padicValAlgCl p x - padicValAlgCl p y := by
  rw [div_eq_mul_inv, padicValAlgCl_mul p hx (inv_ne_zero hy), padicValAlgCl_inv, sub_eq_add_neg]

/-- Finite products of nonzero elements under `padicValAlgCl`. -/
theorem padicValAlgCl_prod {ι : Type*} (s : Finset ι) (f : ι → AlgebraicClosure ℚ_[p])
    (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValAlgCl p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValAlgCl p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValAlgCl_mul p (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Strong triangle (ultrametric) inequality for `padicValAlgCl` when the sum is nonzero. -/
theorem min_padicValAlgCl_le_add {x y : AlgebraicClosure ℚ_[p]} (hxy : x + y ≠ 0) :
    min (padicValAlgCl p x) (padicValAlgCl p y) ≤ padicValAlgCl p (x + y) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
  have _ := TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] (AlgebraicClosure ℚ_[p])
  have hlogp := log_prime_pos p
  have hmax : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := IsUltrametricDist.norm_add_le_max x y
  have hlog : Real.log ‖x + y‖ ≤ max (Real.log ‖x‖) (Real.log ‖y‖) := by
    rcases le_total ‖x‖ ‖y‖ with hle | hle
    · rw [max_eq_right hle] at hmax
      exact (Real.log_le_log (norm_pos_iff.mpr hxy) hmax).trans (le_max_right _ _)
    · rw [max_eq_left hle] at hmax
      exact (Real.log_le_log (norm_pos_iff.mpr hxy) hmax).trans (le_max_left _ _)
  rw [min_le_iff]
  simp only [padicValAlgCl_def, div_le_div_iff_of_pos_right hlogp, neg_le_neg_iff]
  exact le_max_iff.mp hlog

/-- Ultrametric inequality for differences `x - y` of distinct elements. -/
theorem min_padicValAlgCl_le_sub {x y : AlgebraicClosure ℚ_[p]} (hxy : x ≠ y) :
    min (padicValAlgCl p x) (padicValAlgCl p y) ≤ padicValAlgCl p (x - y) := by
  rw [sub_eq_add_neg, ← padicValAlgCl_neg p y]
  exact min_padicValAlgCl_le_add p (by simpa [sub_eq_add_neg] using sub_ne_zero.mpr hxy)

/-- Agreement of `padicValAlgCl p` with `padicValInt p` on nonzero integers. -/
theorem padicValAlgCl_intCast {n : ℤ} (hn : n ≠ 0) :
    padicValAlgCl p (n : AlgebraicClosure ℚ_[p]) = (padicValInt p n : ℝ) := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
  have hcoe : (n : AlgebraicClosure ℚ_[p]) =
      algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) (n : ℚ_[p]) := by
    simp
  have habs : (n.natAbs : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
  have hnorm : ‖(n : AlgebraicClosure ℚ_[p])‖ = (p : ℝ) ^ (-(padicValInt p n : ℝ)) := by
    rw [hcoe, TauCeti.algebraicExtensionNormedField_norm_algebraMap]
    change ((TauCeti.normalizedAbsoluteValue ℚ_[p] (n : ℚ_[p]) : NNReal) : ℝ) = _
    rw [Padic.normalizedAbsoluteValue_eq_nnnorm p]
    have hnat : ‖(n : ℚ_[p])‖ = ‖((n.natAbs : ℕ) : ℚ_[p])‖ := by
      rcases Int.natAbs_eq n with h | h
      · rw [h]; simp
      · rw [h]; simp
    have hna : ((TauCeti.normalizedAbsoluteValue ℚ_[p] (n.natAbs : ℚ_[p]) : NNReal) : ℝ) =
        ‖(n.natAbs : ℚ_[p])‖ := by
      rw [Padic.normalizedAbsoluteValue_eq_nnnorm p]
      rfl
    change ‖(n : ℚ_[p])‖ = _
    rw [hnat, ← hna, TauCeti.normalizedAbsoluteValue_natCast ℚ_[p] n.natAbs habs,
      Padic.natCard_residueField p, Padic.natCastValuation_eq_padicValNat]
    push_cast
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity), padicValInt,
      Nat.padicValNat_def]
  rw [padicValAlgCl_def]
  change -Real.log ‖(n : AlgebraicClosure ℚ_[p])‖ / Real.log p = (padicValInt p n : ℝ)
  rw [hnorm, Real.log_rpow (by exact_mod_cast (Fact.out : p.Prime).pos)]
  have hlogp : Real.log (p : ℝ) ≠ 0 := (log_prime_pos p).ne'
  field_simp

private lemma norm_intermediateField_eq {K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])}
    (x : K) :
    (let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p]);
      ‖(x : AlgebraicClosure ℚ_[p])‖) =
      (let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K; ‖x‖) := by
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p])
  let f : AbsoluteValue K ℝ :=
    { toFun := fun y ↦ ‖(y : AlgebraicClosure ℚ_[p])‖
      nonneg' := fun y ↦ norm_nonneg _
      eq_zero' := fun y ↦ by simp
      add_le' := fun y z ↦ by simpa using norm_add_le (y : AlgebraicClosure ℚ_[p]) z
      map_mul' := fun y z ↦ by simp }
  have hf : ∀ a : ℚ_[p], f (algebraMap ℚ_[p] K a) = TauCeti.normalizedAbsoluteValue ℚ_[p] a := by
    intro a
    change ‖(algebraMap ℚ_[p] K a : AlgebraicClosure ℚ_[p])‖ = _
    have hcomp : (algebraMap ℚ_[p] K a : AlgebraicClosure ℚ_[p]) =
        algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) a := rfl
    rw [hcomp, TauCeti.algebraicExtensionNormedField_norm_algebraMap]
  have huniq : f x = (let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K; ‖x‖) :=
    TauCeti.algebraicExtensionNormedField_norm_unique (K := ℚ_[p]) (M := K) hf x
  exact huniq

/-- Agreement of `padicValAlgCl p` on a finite intermediate field `K / ℚ_[p]` with the normalized
valuation of `K` divided by the ramification index `e(K / ℚ_[p])`. -/
theorem padicValAlgCl_coe_intermediateField
    {K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])} [FiniteDimensional ℚ_[p] K]
    {x : K} (hx : x ≠ 0) :
    let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
    let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
    padicValAlgCl p (x : AlgebraicClosure ℚ_[p]) =
      ((TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd : ℝ) /
        (localRamificationIndex p K : ℝ) := by
  dsimp only
  let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
  let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  have _ := TauCeti.algebraicExtension_valuativeExtension ℚ_[p] K
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] K
  let e : ℕ := localRamificationIndex p K
  let v : ℤ := (TauCeti.normalizedValuation K (Units.mk0 x hx)).toAdd
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let πu : Kˣ := Units.map (algebraMap ℚ_[p] K : ℚ_[p] →* K) (Units.mk0 (p : ℚ_[p]) hp0)
  let y : Kˣ := Units.mk0 x hx ^ e * πu ^ (-v)
  have hπ_val : (TauCeti.normalizedValuation K πu).toAdd = (e : ℤ) := by
    rw [TauCeti.toAdd_normalizedValuation_algebraMap]
    have hp1 : (TauCeti.normalizedValuation ℚ_[p] (Units.mk0 (p : ℚ_[p]) hp0)).toAdd = 1 := by
      simpa using Padic.toAdd_normalizedValuation_mk0_natCast_pow p 1 (by simpa using hp0)
    rw [hp1, mul_one]
    rfl
  have hy_val : TauCeti.normalizedValuation K y = 1 := by
    apply Multiplicative.toAdd.injective
    simp only [y, map_mul, map_zpow, toAdd_mul, toAdd_zpow, zsmul_eq_mul, hπ_val, toAdd_one]
    rw [map_pow, toAdd_pow, nsmul_eq_mul]
    change (e : ℤ) * v + (-v) * (e : ℤ) = 0
    ring
  have hy_v : ValuativeRel.valuation K (y : K) = 1 :=
    (TauCeti.normalizedValuation_eq_one_iff y).mp hy_val
  have hy_norm : ‖(y : K)‖ = 1 := by
    have hle1 : (y : K) ≤ᵥ (1 : K) :=
      (ValuativeRel.valuation K).vle_iff_le.mpr (by simp [hy_v])
    have hge1 : (1 : K) ≤ᵥ (y : K) :=
      (ValuativeRel.valuation K).vle_iff_le.mpr (by simp [hy_v])
    rw [TauCeti.vle_iff_algebraicExtensionNormedField_norm_le ℚ_[p]] at hle1 hge1
    simp only [norm_one] at hle1 hge1
    exact le_antisymm hle1 hge1
  have hπ_norm : ‖(πu : K)‖ = (p : ℝ)⁻¹ := by
    change ‖algebraMap ℚ_[p] K (p : ℚ_[p])‖ = (p : ℝ)⁻¹
    rw [TauCeti.algebraicExtensionNormedField_norm_algebraMap]
    change ((TauCeti.normalizedAbsoluteValue ℚ_[p] (p : ℚ_[p]) : NNReal) : ℝ) = (p : ℝ)⁻¹
    rw [Padic.normalizedAbsoluteValue_eq_nnnorm p]
    exact Padic.norm_p
  have hx_pow : ‖x‖ ^ e = (p : ℝ) ^ (-v) := by
    have h1 : ‖(y : K)‖ = ‖x‖ ^ e * ((p : ℝ)⁻¹) ^ (-v) := by
      simp only [y, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val,
        Units.val_mk0, norm_mul, norm_pow, norm_zpow, hπ_norm]
    rw [hy_norm, inv_zpow] at h1
    have hpos : (p : ℝ) ^ (-v) ≠ 0 :=
      zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    exact (mul_inv_eq_one₀ hpos).mp h1.symm
  have hlog_eq : (e : ℝ) * Real.log ‖x‖ = -(v : ℝ) * Real.log (p : ℝ) := by
    have h := congrArg Real.log hx_pow
    rw [Real.log_pow, Real.log_zpow] at h
    simpa using h
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (localRamificationIndex_pos p K)
  have hlogp : Real.log (p : ℝ) ≠ 0 := (log_prime_pos p).ne'
  rw [padicValAlgCl_def]
  change -Real.log
      (let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] (AlgebraicClosure ℚ_[p]);
      ‖(x : AlgebraicClosure ℚ_[p])‖) / Real.log p = (v : ℝ) / (e : ℝ)
  rw [norm_intermediateField_eq p x]
  rw [div_eq_iff hlogp, div_mul_eq_mul_div, eq_div_iff he_pos.ne']
  linarith

/-- Membership in `𝒪[K]` from `0 ≤ padicValAlgCl p (x : AlgebraicClosure ℚ_[p])`. -/
lemma mem_integer_of_padicValAlgCl_nonneg
    {K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])} [FiniteDimensional ℚ_[p] K]
    {x : K} (hx : 0 ≤ padicValAlgCl p (x : AlgebraicClosure ℚ_[p])) :
    let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
    let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
    x ∈ 𝒪[K] := by
  let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
  let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem _
  rw [padicValAlgCl_coe_intermediateField p hx0] at hx
  have he_pos : (0 : ℝ) < (localRamificationIndex p K : ℝ) :=
    Nat.cast_pos.mpr (localRamificationIndex_pos p K)
  have hv_nonneg : (0 : ℤ) ≤ (TauCeti.normalizedValuation K (Units.mk0 x hx0)).toAdd := by
    rcases div_nonneg_iff.mp hx with ⟨h, _⟩ | ⟨_, h⟩
    · exact_mod_cast h
    · linarith
  exact (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 x hx0)).mpr hv_nonneg

/-- Residue-class separation: distinct integral elements `x, y ∈ K` with the same residue in
`𝓀[K]` satisfy `padicValAlgCl p (x - y) ≥ 1 / e(K / ℚ_[p])`. -/
theorem one_div_localRamificationIndex_le_padicValAlgCl_sub
    {K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])} [FiniteDimensional ℚ_[p] K]
    {x y : K} (hx : 0 ≤ padicValAlgCl p (x : AlgebraicClosure ℚ_[p]))
    (hy : 0 ≤ padicValAlgCl p (y : AlgebraicClosure ℚ_[p])) (hne : x ≠ y) :
    let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
    let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
    have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
    IsLocalRing.residue 𝒪[K] ⟨x, mem_integer_of_padicValAlgCl_nonneg p hx⟩ =
      IsLocalRing.residue 𝒪[K] ⟨y, mem_integer_of_padicValAlgCl_nonneg p hy⟩ →
    1 / (localRamificationIndex p K : ℝ) ≤
      padicValAlgCl p ((x : AlgebraicClosure ℚ_[p]) - (y : AlgebraicClosure ℚ_[p])) := by
  dsimp only
  let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
  let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  intro hres
  let x₀ : 𝒪[K] := ⟨x, mem_integer_of_padicValAlgCl_nonneg p hx⟩
  let y₀ : 𝒪[K] := ⟨y, mem_integer_of_padicValAlgCl_nonneg p hy⟩
  have hsub0 : IsLocalRing.residue 𝒪[K] (x₀ - y₀) = 0 := by
    rw [map_sub, hres, sub_self]
  have hmem : x₀ - y₀ ∈ IsLocalRing.maximalIdeal 𝒪[K] :=
    (IsLocalRing.residue_eq_zero_iff _).mp hsub0
  have hnunit : ¬ IsUnit (x₀ - y₀) := (IsLocalRing.mem_maximalIdeal _).mp hmem
  have hne' : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hv_ne_one : TauCeti.normalizedValuation K (Units.mk0 (x - y) hne') ≠ 1 := by
    intro hv1
    apply hnunit
    rw [TauCeti.isUnit_iff_normalizedValuationWithZero_eq_one]
    have hcoe : ((x₀ - y₀ : 𝒪[K]) : K) = (Units.mk0 (x - y) hne' : K) := rfl
    rw [hcoe, TauCeti.normalizedValuationWithZero_coe, hv1, WithZero.coe_one]
  have hv_nonneg : (0 : ℤ) ≤ (TauCeti.normalizedValuation K (Units.mk0 (x - y) hne')).toAdd :=
    (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg (Units.mk0 (x - y) hne')).mp
      (x₀ - y₀).2
  have hv_ne_zero : (TauCeti.normalizedValuation K (Units.mk0 (x - y) hne')).toAdd ≠ 0 := fun h ↦
    hv_ne_one (Multiplicative.toAdd.injective (by simpa using h))
  have hv_ge_one : (1 : ℝ) ≤
      ((TauCeti.normalizedValuation K (Units.mk0 (x - y) hne')).toAdd : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ _ by omega)
  have he_pos : (0 : ℝ) < (localRamificationIndex p K : ℝ) :=
    Nat.cast_pos.mpr (localRamificationIndex_pos p K)
  have hsub_coe : ((x : AlgebraicClosure ℚ_[p]) - (y : AlgebraicClosure ℚ_[p])) =
      ((x - y : K) : AlgebraicClosure ℚ_[p]) := rfl
  rw [hsub_coe, padicValAlgCl_coe_intermediateField p hne']
  exact div_le_div_of_nonneg_right hv_ge_one he_pos.le

/-- Any element of `K` with strictly negative valuation satisfies
`padicValAlgCl p x ≤ -1 / e(K / ℚ_[p])`, i.e., `1 / e(K / ℚ_[p]) ≤ -padicValAlgCl p x`. -/
theorem one_div_localRamificationIndex_le_neg_padicValAlgCl
    {K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p])} [FiniteDimensional ℚ_[p] K]
    {x : K} (hx : padicValAlgCl p (x : AlgebraicClosure ℚ_[p]) < 0) :
    1 / (localRamificationIndex p K : ℝ) ≤
      -padicValAlgCl p (x : AlgebraicClosure ℚ_[p]) := by
  let _ := TauCeti.algebraicExtensionValuativeRel ℚ_[p] K
  let _ := TauCeti.algebraicExtensionNormedFieldTopology ℚ_[p] K
  have _ := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[p] K
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  rw [padicValAlgCl_coe_intermediateField p hx0] at hx ⊢
  have he_pos : (0 : ℝ) < (localRamificationIndex p K : ℝ) :=
    Nat.cast_pos.mpr (localRamificationIndex_pos p K)
  have hv_neg_int : (TauCeti.normalizedValuation K (Units.mk0 x hx0)).toAdd < 0 := by
    rcases div_neg_iff.mp hx with ⟨_, h⟩ | ⟨h, _⟩
    · linarith
    · exact_mod_cast h
  have hv_le : ((TauCeti.normalizedValuation K (Units.mk0 x hx0)).toAdd : ℝ) ≤ -1 := by
    exact_mod_cast (show _ ≤ (-1 : ℤ) by omega)
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (by linarith) he_pos.le

end PadicValuationAlgCl

section GaussIdentity

variable {Kbar : Type*} [Field Kbar] [CharZero Kbar] [IsAlgClosed Kbar]
variable (p : ℕ) [Fact p.Prime] (ip : Kbar →ₐ[ℚ] AlgebraicClosure ℚ_[p])

/-- Ultrametric Gauss identity for the primitive minimal polynomial `m_α`:
`padicValAlgCl p m_α.leadingCoeff + ∑ β ∈ conjugateSet α, min 0 (padicValAlgCl p (ip β)) = 0`. -/
theorem padicValAlgCl_leadingCoeff_add_sum_min_zero_eq_zero {α : Kbar} (hα : IsAlgebraic ℚ α) :
    padicValAlgCl p ((TauCeti.primitiveMinpoly α).leadingCoeff : AlgebraicClosure ℚ_[p]) +
      ∑ β ∈ conjugateSet α, min 0 (padicValAlgCl p (ip β)) = 0 := by
  classical
  let R := AlgebraicClosure ℚ_[p]
  let _ := TauCeti.algebraicExtensionNormedField ℚ_[p] R
  have _ := TauCeti.algebraicExtensionNormedField_isUltrametricDist ℚ_[p] R
  let v : AbsoluteValue R ℝ :=
    { toFun := norm
      nonneg' := norm_nonneg
      eq_zero' := fun _ ↦ norm_eq_zero
      add_le' := norm_add_le
      map_mul' := norm_mul }
  have hv_na : IsNonarchimedean v := fun x y ↦ IsUltrametricDist.norm_add_le_max x y
  let m : ℤ[X] := TauCeti.primitiveMinpoly α
  have hcomp : Int.castRingHom R = (algebraMap ℚ R).comp (Int.castRingHom ℚ) :=
    RingHom.ext_int _ _
  have hsplit : ((minpoly ℚ α).map (algebraMap ℚ R)).Splits := IsAlgClosed.splits _
  have hmon : ((minpoly ℚ α).map (algebraMap ℚ R)).Monic :=
    (minpoly.monic hα.isIntegral).map _
  have hfac : m.map (Int.castRingHom R) =
      Polynomial.C (m.leadingCoeff : R) *
        (((minpoly ℚ α).aroots R).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    rw [hcomp, ← Polynomial.map_map, TauCeti.map_primitiveMinpoly hα, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.aroots_def, ← hsplit.eq_prod_roots_of_monic hmon]
    simp [m]
  have hgauss := (TauCeti.isPrimitive_primitiveMinpoly α).mul_multiset_prod_max_one_eq_one
    hv_na hfac
  have hnd_Kbar : ((minpoly ℚ α).aroots Kbar).Nodup :=
    Polynomial.nodup_roots (minpoly.irreducible hα.isIntegral).separable.map
  have hnd_map : (((minpoly ℚ α).aroots Kbar).map ip).Nodup := hnd_Kbar.map ip.injective
  have haroots_eq : (conjugateSet α).val.map ip = (minpoly ℚ α).aroots R := by
    have hval : (conjugateSet α).val = (minpoly ℚ α).aroots Kbar := by
      rw [conjugateSet_def, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd_Kbar]
    rw [hval]
    refine Multiset.eq_of_le_of_card_le ?_ ?_
    · rw [Multiset.le_iff_subset hnd_map]
      intro r hr
      obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.mp hr
      rw [Polynomial.mem_aroots] at hβ ⊢
      refine ⟨hβ.1, ?_⟩
      have h0 := congrArg ip hβ.2
      rw [map_zero, ← Polynomial.aeval_algHom_apply] at h0
      exact h0
    · rw [Multiset.card_map, ← Multiset.toFinset_card_of_nodup hnd_Kbar,
        ← conjugateSet_def, card_conjugateSet_eq_natDegree α,
        Polynomial.aroots_def, ← hsplit.natDegree_eq_card_roots, Polynomial.natDegree_map]
  rw [← haroots_eq, Multiset.map_map, ← Finset.prod_eq_multiset_prod] at hgauss
  have hgauss' : ‖(m.leadingCoeff : R)‖ * ∏ β ∈ conjugateSet α, max 1 (v (ip β)) = 1 := hgauss
  have hlc_ne : (m.leadingCoeff : R) ≠ 0 :=
    Int.cast_ne_zero.mpr (TauCeti.leadingCoeff_primitiveMinpoly_pos α).ne'
  have hprod_pos : 0 < ∏ β ∈ conjugateSet α, max 1 (v (ip β)) :=
    Finset.prod_pos fun β _ ↦ zero_lt_one.trans_le (le_max_left 1 _)
  have hlog := congrArg Real.log hgauss'
  rw [Real.log_mul (norm_pos_iff.mpr hlc_ne).ne' hprod_pos.ne',
    Real.log_prod (fun β _ ↦ (zero_lt_one.trans_le (le_max_left 1 _)).ne'),
    Real.log_one] at hlog
  have hterm : ∀ β ∈ conjugateSet α,
      -Real.log (max 1 (v (ip β))) / Real.log p = min 0 (padicValAlgCl p (ip β)) := by
    intro β _
    rcases eq_or_ne (ip β) 0 with h0 | hne
    · simp [v, h0]
    · have hnorm_pos : 0 < ‖ip β‖ := norm_pos_iff.mpr hne
      have hlogp := log_prime_pos p
      rcases le_total 1 ‖ip β‖ with h1 | h1
      · have hv_le : padicValAlgCl p (ip β) ≤ 0 := by
          rw [padicValAlgCl_def]
          change -Real.log ‖ip β‖ / Real.log p ≤ 0
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg h1)) hlogp.le
        have hmax : max 1 (v (ip β)) = ‖ip β‖ := max_eq_right h1
        rw [hmax, min_eq_right hv_le, padicValAlgCl_def]
      · have hv_ge : 0 ≤ padicValAlgCl p (ip β) := by
          rw [padicValAlgCl_def]
          change 0 ≤ -Real.log ‖ip β‖ / Real.log p
          exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) h1)) hlogp.le
        have hmax : max 1 (v (ip β)) = 1 := max_eq_left h1
        rw [hmax, min_eq_left hv_ge]
        simp
  calc padicValAlgCl p ((m.leadingCoeff : ℤ) : R) +
        ∑ β ∈ conjugateSet α, min 0 (padicValAlgCl p (ip β))
      = -Real.log ‖(m.leadingCoeff : R)‖ / Real.log p +
          ∑ β ∈ conjugateSet α, -Real.log (max 1 (v (ip β))) / Real.log p := by
        rw [padicValAlgCl_def, Finset.sum_congr rfl hterm]
    _ = -(Real.log ‖(m.leadingCoeff : R)‖ +
          ∑ β ∈ conjugateSet α, Real.log (max 1 (v (ip β)))) / Real.log p := by
        rw [← Finset.sum_div, Finset.sum_neg_distrib]
        ring
    _ = -0 / Real.log p := by rw [hlog]
    _ = 0 := by norm_num

end GaussIdentity

end Papers.arxiv_2507_20141
