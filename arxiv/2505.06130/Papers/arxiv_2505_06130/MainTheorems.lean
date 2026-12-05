module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Heus, "Powers of commutators in infinite
   groups", arXiv:2505.06130 (v1), https://arxiv.org/abs/2505.06130. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.Tactic.TFAE
public import Papers.arxiv_2505_06130.Defs
public import Papers.arxiv_2505_06130.MultiplierSubgroups
public import Papers.arxiv_2505_06130.PSL2RMultipliers
public import Papers.arxiv_2505_06130.UniversalGroupStructure

import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_06130.BurnsideFinite
import Papers.arxiv_2505_06130.FreeProductTwist
import Papers.arxiv_2505_06130.PSL2RHemiHonda

/-!
# Main Classification Theorems for Quasi-Burnside and Quasi-Honda Groups

This module completes the formalization of Daan Heus, *"Powers of commutators in infinite groups"*
(`arXiv:2505.06130v1`), under standard Lean axioms, establishing:

1. The reduction from `G_{k,m} * ⟨b⟩` to `G_{k,m}` for powers `τ^r` and `σ^r` in Section 6,
   including the elimination of the second branch when `2 < Nat.gcd k m`.
2. The full three-way classification of `(k, l, m, r)`-quasi-Burnside parameters via `PSL(2, ℝ)`
   and the inequality `(1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m ≥ 1 ∨ r = 1 ∨ r = -1`.
3. The full three-way classification of `(k, m, r)`-quasi-Honda parameters in terms of universal
   `(k, k, m, r)`- and `(k, k, m, r^*)`-quasi-Burnside properties and the arithmetic criterion
   `(2 : ℚ) / k + (1 : ℚ) / m ≥ 1 ∨ r = 1 ∨ r = -1 ∨ (∃ hgcd : Nat.gcd k m ≤ 2, r^* = ±1)`.
4. Concrete non-vacuity and source-erratum verification theorems.

## Main declarations

* `Papers.«arxiv-2505.06130».tauAut_pow_eq_twistAut`: power formula
  `τ^n = twistAut (σ^n) (c_{n-1} ⋯ c_1 c_0)` on `G_{k,m} * ⟨b⟩`.
* `Papers.«arxiv-2505.06130».exists_tauAut_pow_mul_inv_eq_conj_iff`: general reduction of the
  `τ^r`-twisted conjugacy equation in `G_{k,m} * ⟨b⟩` to the two `σ^r`-twisted branches in
  `G_{k,m}` when `(2 : ℚ) / k + (1 : ℚ) / m ≤ 1`.
* `Papers.«arxiv-2505.06130».exists_tauAut_pow_mul_inv_eq_conj_iff_of_two_lt_gcd`: sharp
  single-branch reduction in `G_{k,m}` when `2 < Nat.gcd k m`.
* `Papers.«arxiv-2505.06130».quasiBurnside_tfae`: full three-way equivalence characterizing
  `(k, l, m, r)`-quasi-Burnside parameters.
* `Papers.«arxiv-2505.06130».quasiHonda_tfae`,
  `Papers.«arxiv-2505.06130».forall_isParamsQuasiHonda_iff_forall_isParamsQuasiBurnside`,
  `Papers.«arxiv-2505.06130».forall_isParamsQuasiHonda_iff_arithmetic`: full three-way
  equivalence and direct corollaries characterizing `(k, m, r)`-quasi-Honda parameters.
* `Papers.«arxiv-2505.06130».nonvacuous_quasiHonda_rStar_witness`: concrete witness
  `(k, m) = (3, 4)` with `r = 5 mod 12` showing that the `r^* = -1` branch of the quasi-Honda
  classification is non-vacuous outside the spherical/Euclidean and `r = ±1` regimes.
* `Papers.«arxiv-2505.06130».ceiling_lemma_misprint_counterexample_and_repair`: counterexample at
  `(k, l, m, a, b) = (2, 6, 6, 1, 1)` contrasting the misprinted denominator `b * m / k` with the
  repaired formula `b * m / l`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.06130v1`):
* `\label{Lemma: passing to subgrp our case}` (`main.tex:728–745`):
  * Part `(a)` (`\label{Lemma: passing to subgrp general}`):
    `tauAut_pow_eq_twistAut`, `exists_tauAut_pow_mul_inv_eq_conj_iff`.
  * Part `(b)` (`\label{Lemma: passing to subgrp gcd geq 3}`):
    `exists_tauAut_pow_mul_inv_eq_conj_iff_of_two_lt_gcd`.
* `\label{introduction theorem qB}` (`main.tex:108–116`): `quasiBurnside_tfae`.
* `\label{introduction theorem qH}` (`main.tex:96–104`, proof of `(1) ⇔ (2)` at
  `main.tex:747–758`): `quasiHonda_tfae`,
  `forall_isParamsQuasiHonda_iff_forall_isParamsQuasiBurnside`,
  `forall_isParamsQuasiHonda_iff_arithmetic`.
-/

public section

namespace Papers.arxiv_2505_06130

universe u

open Monoid.Coprod

open scoped MatrixGroups

/-! ### Reduction from `G_{k,m} * ⟨b⟩` to `G_{k,m}` -/

/-- The `n`-th power of `tauAut k m` is the twisting automorphism of
`UniversalCyclicGroup k m ∗ Multiplicative ℤ` associated to `sigmaAut k m ^ n` and
`cyclicPrefixProd k m n`. -/
theorem tauAut_pow_eq_twistAut (k m : ℕ) [NeZero k] (n : ℕ) :
    tauAut k m ^ n = twistAut (sigmaAut k m ^ n) (cyclicPrefixProd k m n) := by
  refine twistAut_unique (fun x ↦ ?_) (tauAut_pow_apply_bElem k m n)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply, ih, tauAut_apply_inl, pow_succ', MulAut.mul_apply]

/-- When `2 ≤ k`, `2 ≤ m`, and `(2 : ℚ) / k + (1 : ℚ) / m ≤ 1`, solvability of the
`τ^r`-twisted conjugacy equation in `G_{k,m} * ⟨b⟩` is equivalent to solvability in `G_{k,m}` of
at least one of the two `σ^r`-twisted conjugacy equations. -/
theorem exists_tauAut_pow_mul_inv_eq_conj_iff {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hsum : (2 : ℚ) / k + (1 : ℚ) / m ≤ 1) (r : (ZMod (Nat.lcm k m))ˣ) (i : ZMod k) :
    have : NeZero k := ⟨by omega⟩
    (∃ v w : UniversalCyclicGroup k m ∗ Multiplicative ℤ,
      (tauAut k m ^ (r : ZMod (Nat.lcm k m)).val) v * v⁻¹ =
        w * Monoid.Coprod.inl (UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val) * w⁻¹) ↔
      (∃ x y : UniversalCyclicGroup k m,
        (sigmaAut k m ^ (r : ZMod (Nat.lcm k m)).val) x *
            cyclicPrefixProd k m (r : ZMod (Nat.lcm k m)).val * x⁻¹ =
          y * UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val * y⁻¹ ∨
        (cyclicPrefixProd k m (r : ZMod (Nat.lcm k m)).val)⁻¹ *
            (sigmaAut k m ^ (r : ZMod (Nat.lcm k m)).val) x * x⁻¹ =
          y * UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val * y⁻¹) := by
  intro _
  rw [tauAut_pow_eq_twistAut, exists_twistAut_mul_inv_eq_conj_iff]
  have hno := not_exists_cyclic_hemi_or_demi hk hm hsum r
  constructor
  · rintro ⟨x, y, h1 | h2 | h3 | h4⟩
    · exact absurd ⟨x, y, i, Or.inl h1⟩ hno
    · exact ⟨x, y, Or.inl h2⟩
    · exact ⟨x, y, Or.inr h3⟩
    · exact absurd ⟨x, y, i, Or.inr h4⟩ hno
  · rintro ⟨x, y, h2 | h3⟩
    · exact ⟨x, y, Or.inr (Or.inl h2)⟩
    · exact ⟨x, y, Or.inr (Or.inr (Or.inl h3))⟩

/-- When `2 ≤ k`, `2 ≤ m`, `(2 : ℚ) / k + (1 : ℚ) / m ≤ 1`, and `2 < Nat.gcd k m`, solvability of
the `τ^r`-twisted conjugacy equation in `G_{k,m} * ⟨b⟩` is equivalent to solvability of the single
equation `σ^r(x) (c_{r-1} ⋯ c_1 c_0) x⁻¹ = y c_i^r y⁻¹` in `G_{k,m}`. -/
theorem exists_tauAut_pow_mul_inv_eq_conj_iff_of_two_lt_gcd {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m)
    (hsum : (2 : ℚ) / k + (1 : ℚ) / m ≤ 1) (hgcd : 2 < Nat.gcd k m)
    (r : (ZMod (Nat.lcm k m))ˣ) (i : ZMod k) :
    have : NeZero k := ⟨by omega⟩
    (∃ v w : UniversalCyclicGroup k m ∗ Multiplicative ℤ,
      (tauAut k m ^ (r : ZMod (Nat.lcm k m)).val) v * v⁻¹ =
        w * Monoid.Coprod.inl (UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val) * w⁻¹) ↔
      (∃ x y : UniversalCyclicGroup k m,
        (sigmaAut k m ^ (r : ZMod (Nat.lcm k m)).val) x *
            cyclicPrefixProd k m (r : ZMod (Nat.lcm k m)).val * x⁻¹ =
          y * UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val * y⁻¹) := by
  intro _
  have hiff := exists_tauAut_pow_mul_inv_eq_conj_iff hk hm hsum r i
  dsimp only at hiff
  rw [hiff]
  let d : ℕ := Nat.gcd k m
  have : NeZero d := ⟨by omega⟩
  let χ : UniversalCyclicGroup k m →* Multiplicative (ZMod d) :=
    UniversalCyclicGroup.lift (fun _ : ZMod k ↦ Multiplicative.ofAdd (1 : ZMod d))
      (fun _ ↦ by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one,
          (ZMod.natCast_eq_zero_iff m d).mpr (Nat.gcd_dvd_right k m), ofAdd_zero])
      (by
        rw [List.map_const', List.prod_replicate, List.length_reverse, List.length_range,
          ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
          (ZMod.natCast_eq_zero_iff k d).mpr (Nat.gcd_dvd_left k m), ofAdd_zero])
  have hχ_c : ∀ j : ZMod k, χ (UniversalCyclicGroup.c k m j) = Multiplicative.ofAdd (1 : ZMod d) :=
    fun j ↦ UniversalCyclicGroup.lift_c _ _ _ j
  have hχ_sigma : ∀ x : UniversalCyclicGroup k m, χ (sigmaAut k m x) = χ x := by
    have hcomp : χ.comp (sigmaAut k m).toMonoidHom = χ :=
      UniversalCyclicGroup.hom_ext fun j ↦ by simp [hχ_c]
    exact fun x ↦ DFunLike.congr_fun hcomp x
  have hχ_sigma_pow : ∀ (n : ℕ) (x : UniversalCyclicGroup k m), χ ((sigmaAut k m ^ n) x) = χ x := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', MulAut.mul_apply, hχ_sigma, ih]
  have hχ_pref : ∀ n : ℕ, χ (cyclicPrefixProd k m n) = Multiplicative.ofAdd (n : ZMod d) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [cyclicPrefixProd_succ, map_mul, hχ_c, ih, ← ofAdd_add, Nat.cast_succ, add_comm]
  constructor
  · rintro ⟨x, y, h1 | h2⟩
    · exact ⟨x, y, h1⟩
    · exfalso
      set R : ℕ := (r : ZMod (Nat.lcm k m)).val
      have hχ_eq := congrArg χ h2
      simp only [map_mul, map_inv, map_pow, hχ_pref R, hχ_sigma_pow R x, hχ_c i] at hχ_eq
      have hlhs :
          (Multiplicative.ofAdd (R : ZMod d))⁻¹ * χ x * (χ x)⁻¹ =
            Multiplicative.ofAdd (-(R : ZMod d)) := by
        rw [mul_inv_cancel_right, ← ofAdd_neg]
      have hrhs :
          χ y * (Multiplicative.ofAdd (1 : ZMod d)) ^ R * (χ y)⁻¹ =
            Multiplicative.ofAdd (R : ZMod d) := by
        rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, mul_comm (χ y), mul_inv_cancel_right]
      rw [hlhs, hrhs] at hχ_eq
      have hneg : -(R : ZMod d) = (R : ZMod d) := Multiplicative.ofAdd.injective hχ_eq
      have h2R : (2 : ZMod d) * (R : ZMod d) = 0 := by
        calc (2 : ZMod d) * (R : ZMod d) = (R : ZMod d) + (R : ZMod d) := two_mul _
          _ = -(R : ZMod d) + (R : ZMod d) := by rw [hneg]
          _ = 0 := neg_add_cancel _
      have hd_dvd : d ∣ Nat.lcm k m :=
        dvd_trans (Nat.gcd_dvd_left k m) (Nat.dvd_lcm_left k m)
      have : NeZero (Nat.lcm k m) := ⟨Nat.lcm_ne_zero (by omega) (by omega)⟩
      let u : (ZMod d)ˣ := ZMod.unitsMap hd_dvd r
      have hu : (u : ZMod d) = (R : ZMod d) := by
        dsimp only [u, R]
        rw [ZMod.unitsMap_val]
        change ZMod.castHom hd_dvd (ZMod d) (r : ZMod (Nat.lcm k m)) =
          ((r : ZMod (Nat.lcm k m)).val : ZMod d)
        conv_lhs =>
          rw [← ZMod.natCast_zmod_val (r : ZMod (Nat.lcm k m)), map_natCast]
      rw [← hu] at h2R
      have h2_zero : (2 : ZMod d) = 0 := by
        simpa [mul_assoc] using congrArg (· * ((u⁻¹ : (ZMod d)ˣ) : ZMod d)) h2R
      have hd2 : d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d).mp h2_zero
      have hle2 : d ≤ 2 := Nat.le_of_dvd (by omega) hd2
      dsimp only [d] at hle2
      omega
  · rintro ⟨x, y, h1⟩
    exact ⟨x, y, Or.inl h1⟩

/-! ### Full Three-Way Classifications for Quasi-Burnside and Quasi-Honda Parameters -/

/-- Three-way characterization of `(k, l, m, r)`-quasi-Burnside parameters for `2 ≤ k, l, m` and
`r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ`: every group is `(k, l, m, r)`-quasi-Burnside if and
only if `PSL(2, ℝ)` is `(k, l, m, r)`-quasi-Burnside, if and only if
`(1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m ≥ 1`, `r = 1`, or `r = -1`. -/
theorem quasiBurnside_tfae {k l m : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hm : 2 ≤ m)
    (r : (ZMod (Nat.lcm (Nat.lcm k l) m))ˣ) :
    List.TFAE
      [ ∀ (G : Type u) [Group G], IsParamsQuasiBurnside G k l m r,
        IsParamsQuasiBurnside PSL(2, ℝ) k l m r,
        (1 : ℚ) / k + (1 : ℚ) / l + (1 : ℚ) / m ≥ 1 ∨ r = 1 ∨ r = -1 ] := by
  tfae_have 1 → 2 := fun h ↦
    (isParamsQuasiBurnside_congr (MulEquiv.ulift (α := PSL(2, ℝ)))).mp (h (ULift.{u} PSL(2, ℝ)))
  tfae_have 2 → 3 := one_le_sum_inv_or_eq_pm_one_of_isParamsQuasiBurnside_psl2r hk hl hm r
  tfae_have 3 → 1 := forall_isParamsQuasiBurnside_of_inv_sum_ge_one_or_abs_eq_one hk hl hm
  tfae_finish

private lemma unitsMap_lcm_self_eq_one_iff {k m : ℕ} (s : (ZMod (Nat.lcm k m))ˣ) :
    ZMod.unitsMap (by rw [Nat.lcm_self] : Nat.lcm (Nat.lcm k k) m ∣ Nat.lcm k m) s = 1 ↔
      s = 1 := by
  constructor
  · intro h
    have hback := congrArg
      (ZMod.unitsMap (by rw [Nat.lcm_self] : Nat.lcm k m ∣ Nat.lcm (Nat.lcm k k) m)) h
    rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp, ZMod.unitsMap_self, MonoidHom.id_apply,
      map_one] at hback
    exact hback
  · rintro rfl; exact map_one _

private lemma unitsMap_lcm_self_eq_neg_one_iff {k m : ℕ} (s : (ZMod (Nat.lcm k m))ˣ) :
    ZMod.unitsMap (by rw [Nat.lcm_self] : Nat.lcm (Nat.lcm k k) m ∣ Nat.lcm k m) s = -1 ↔
      s = -1 := by
  have hneg : ∀ {a b : ℕ} (h : a ∣ b) (u : (ZMod b)ˣ), ZMod.unitsMap h (-u) = -ZMod.unitsMap h u :=
    fun h u ↦ Units.ext (by
      rw [ZMod.unitsMap_val, Units.val_neg, Units.val_neg, ZMod.unitsMap_val]
      change ZMod.castHom h (ZMod _) (-u : ZMod _) = -(ZMod.castHom h (ZMod _) (u : ZMod _))
      exact map_neg _ _)
  constructor
  · intro h
    have hback := congrArg
      (ZMod.unitsMap (by rw [Nat.lcm_self] : Nat.lcm k m ∣ Nat.lcm (Nat.lcm k k) m)) h
    rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp, ZMod.unitsMap_self, MonoidHom.id_apply,
      hneg, map_one] at hback
    exact hback
  · rintro rfl; rw [hneg, map_one]

/-- Three-way characterization of `(k, m, r)`-quasi-Honda parameters for `2 ≤ k`, `2 ≤ m`, and
`r : (ZMod (Nat.lcm k m))ˣ`: every group is `(k, m, r)`-quasi-Honda if and only if every group is
`(k, k, m, r)`-quasi-Burnside or (`Nat.gcd k m ≤ 2` and every group is
`(k, k, m, r^*)`-quasi-Burnside), if and only if `(2 : ℚ) / k + (1 : ℚ) / m ≥ 1`, `r = ±1`, or
(`Nat.gcd k m ≤ 2` and `r^* = ±1`). -/
theorem quasiHonda_tfae {k m : ℕ} (hk : 2 ≤ k) (hm : 2 ≤ m) (r : (ZMod (Nat.lcm k m))ˣ) :
    List.TFAE
      [ ∀ (G : Type u) [Group G], IsParamsQuasiHonda G k m r,
        (∀ (G : Type u) [Group G],
            IsParamsQuasiBurnside G k k m (ZMod.unitsMap (by rw [Nat.lcm_self]) r)) ∨
          (∃ hgcd : Nat.gcd k m ≤ 2, ∀ (G : Type u) [Group G],
            IsParamsQuasiBurnside G k k m
              (ZMod.unitsMap (by rw [Nat.lcm_self]) (rStar (by omega) (by omega) hgcd r))),
        (2 : ℚ) / k + (1 : ℚ) / m ≥ 1 ∨ r = 1 ∨ r = -1 ∨
          (∃ hgcd : Nat.gcd k m ≤ 2,
            rStar (by omega) (by omega) hgcd r = 1 ∨
              rStar (by omega) (by omega) hgcd r = -1) ] := by
  tfae_have 1 ↔ 2 := by
    by_cases hsum_ge : (2 : ℚ) / k + (1 : ℚ) / m ≥ 1
    · have hsum_kkm : (1 : ℚ) / k + (1 : ℚ) / k + (1 : ℚ) / m ≥ 1 := by
        linarith [show (2 : ℚ) / k = (1 : ℚ) / k + (1 : ℚ) / k by ring]
      have hqB : ∀ (G : Type u) [Group G],
          IsParamsQuasiBurnside G k k m (ZMod.unitsMap (by rw [Nat.lcm_self]) r) :=
        forall_isParamsQuasiBurnside_of_inv_sum_ge_one_or_abs_eq_one hk hk hm (Or.inl hsum_kkm)
      have hqH : ∀ (G : Type u) [Group G], IsParamsQuasiHonda G k m r :=
        fun G _ ↦ isParamsQuasiHonda_of_isParamsQuasiBurnside (hqB G)
      exact ⟨fun _ ↦ Or.inl hqB, fun _ ↦ hqH⟩
    · have hsum : (2 : ℚ) / k + (1 : ℚ) / m ≤ 1 := le_of_not_ge hsum_ge
      have : NeZero k := ⟨by omega⟩
      rw [forall_isParamsQuasiHonda_iff_cyclic hk hm r,
        forall_isParamsQuasiBurnside_diag_iff_cyclic hk hm r]
      dsimp only
      have hex_swap :
          (∃ (v w : UniversalCyclicGroup k m ∗ Multiplicative ℤ) (i : ZMod k),
            (tauAut k m ^ (r : ZMod (Nat.lcm k m)).val) v * v⁻¹ =
              w * Monoid.Coprod.inl
                (UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val) * w⁻¹) ↔
            (∃ i : ZMod k, ∃ v w : UniversalCyclicGroup k m ∗ Multiplicative ℤ,
              (tauAut k m ^ (r : ZMod (Nat.lcm k m)).val) v * v⁻¹ =
                w * Monoid.Coprod.inl
                  (UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val) * w⁻¹) :=
        ⟨fun ⟨v, w, i, h⟩ ↦ ⟨i, v, w, h⟩, fun ⟨i, v, w, h⟩ ↦ ⟨v, w, i, h⟩⟩
      rw [hex_swap]
      by_cases hgcd : Nat.gcd k m ≤ 2
      · have hiff : ∀ i : ZMod k,
            (∃ v w : UniversalCyclicGroup k m ∗ Multiplicative ℤ,
              (tauAut k m ^ (r : ZMod (Nat.lcm k m)).val) v * v⁻¹ =
                w * Monoid.Coprod.inl
                  (UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val) * w⁻¹) ↔
              (∃ x y : UniversalCyclicGroup k m,
                (sigmaAut k m ^ (r : ZMod (Nat.lcm k m)).val) x *
                    cyclicPrefixProd k m (r : ZMod (Nat.lcm k m)).val * x⁻¹ =
                  y * UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val * y⁻¹ ∨
                (cyclicPrefixProd k m (r : ZMod (Nat.lcm k m)).val)⁻¹ *
                    (sigmaAut k m ^ (r : ZMod (Nat.lcm k m)).val) x * x⁻¹ =
                  y * UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val * y⁻¹) :=
          fun i ↦ exists_tauAut_pow_mul_inv_eq_conj_iff hk hm hsum r i
        simp_rw [hiff]
        have h_exists_or :
            (∃ (i : ZMod k) (x y : UniversalCyclicGroup k m),
              (sigmaAut k m ^ (r : ZMod (Nat.lcm k m)).val) x *
                  cyclicPrefixProd k m (r : ZMod (Nat.lcm k m)).val * x⁻¹ =
                y * UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val * y⁻¹ ∨
              (cyclicPrefixProd k m (r : ZMod (Nat.lcm k m)).val)⁻¹ *
                  (sigmaAut k m ^ (r : ZMod (Nat.lcm k m)).val) x * x⁻¹ =
                y * UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val * y⁻¹) ↔
              (∃ (x y : UniversalCyclicGroup k m) (i : ZMod k),
                (sigmaAut k m ^ (r : ZMod (Nat.lcm k m)).val) x *
                    cyclicPrefixProd k m (r : ZMod (Nat.lcm k m)).val * x⁻¹ =
                  y * UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val * y⁻¹) ∨
              (∃ (x y : UniversalCyclicGroup k m) (i : ZMod k),
                (cyclicPrefixProd k m (r : ZMod (Nat.lcm k m)).val)⁻¹ *
                    (sigmaAut k m ^ (r : ZMod (Nat.lcm k m)).val) x * x⁻¹ =
                  y * UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val * y⁻¹) := by
          constructor
          · rintro ⟨i, x, y, h1 | h2⟩
            · exact Or.inl ⟨x, y, i, h1⟩
            · exact Or.inr ⟨x, y, i, h2⟩
          · rintro (⟨x, y, i, h1⟩ | ⟨x, y, i, h2⟩)
            · exact ⟨i, x, y, Or.inl h1⟩
            · exact ⟨i, x, y, Or.inr h2⟩
        rw [h_exists_or, ← forall_isParamsQuasiBurnside_rStar_iff_cyclic hk hm hgcd r]
        exact ⟨fun h ↦ h.imp_right fun hrStar ↦ ⟨hgcd, hrStar⟩,
          fun h ↦ h.imp_right fun ⟨_, hrStar⟩ ↦ hrStar⟩
      · have hiff : ∀ i : ZMod k,
            (∃ v w : UniversalCyclicGroup k m ∗ Multiplicative ℤ,
              (tauAut k m ^ (r : ZMod (Nat.lcm k m)).val) v * v⁻¹ =
                w * Monoid.Coprod.inl
                  (UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val) * w⁻¹) ↔
              (∃ x y : UniversalCyclicGroup k m,
                (sigmaAut k m ^ (r : ZMod (Nat.lcm k m)).val) x *
                    cyclicPrefixProd k m (r : ZMod (Nat.lcm k m)).val * x⁻¹ =
                  y * UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val * y⁻¹) :=
          fun i ↦ exists_tauAut_pow_mul_inv_eq_conj_iff_of_two_lt_gcd hk hm hsum (by omega) r i
        simp_rw [hiff]
        have h_exists :
            (∃ (i : ZMod k) (x y : UniversalCyclicGroup k m),
              (sigmaAut k m ^ (r : ZMod (Nat.lcm k m)).val) x *
                  cyclicPrefixProd k m (r : ZMod (Nat.lcm k m)).val * x⁻¹ =
                y * UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val * y⁻¹) ↔
              (∃ (x y : UniversalCyclicGroup k m) (i : ZMod k),
                (sigmaAut k m ^ (r : ZMod (Nat.lcm k m)).val) x *
                    cyclicPrefixProd k m (r : ZMod (Nat.lcm k m)).val * x⁻¹ =
                  y * UniversalCyclicGroup.c k m i ^ (r : ZMod (Nat.lcm k m)).val * y⁻¹) :=
          ⟨fun ⟨i, x, y, h1⟩ ↦ ⟨x, y, i, h1⟩, fun ⟨x, y, i, h1⟩ ↦ ⟨i, x, y, h1⟩⟩
        rw [h_exists]
        exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun ⟨hgcd', _⟩ ↦ absurd hgcd' hgcd⟩
  tfae_have 2 ↔ 3 := by
    have h_step : ∀ s : (ZMod (Nat.lcm k m))ˣ,
        (∀ (G : Type u) [Group G],
          IsParamsQuasiBurnside G k k m (ZMod.unitsMap (by rw [Nat.lcm_self]) s)) ↔
          ((2 : ℚ) / k + (1 : ℚ) / m ≥ 1 ∨ s = 1 ∨ s = -1) := by
      intro s
      have hq :=
        (quasiBurnside_tfae.{u} hk hk hm
          (ZMod.unitsMap (by rw [Nat.lcm_self]) s)).out 1 3 (h₁ := rfl) (h₂ := rfl)
      rw [hq, unitsMap_lcm_self_eq_one_iff, unitsMap_lcm_self_eq_neg_one_iff,
        show (1 : ℚ) / k + (1 : ℚ) / k = (2 : ℚ) / k by ring]
    rw [h_step r]
    simp_rw [h_step]
    constructor
    · rintro (h | ⟨hgcd, hsum | hs⟩)
      · exact h.imp_right (Or.imp_right Or.inl)
      · exact Or.inl hsum
      · exact Or.inr (Or.inr (Or.inr ⟨hgcd, hs⟩))
    · rintro (hsum | hr1 | hrneg1 | ⟨hgcd, hs⟩)
      · exact Or.inl (Or.inl hsum)
      · exact Or.inl (Or.inr (Or.inl hr1))
      · exact Or.inl (Or.inr (Or.inr hrneg1))
      · exact Or.inr ⟨hgcd, Or.inr hs⟩
  tfae_finish

/-- Equivalence between conditions `(1)` and `(2)` of the quasi-Honda classification. -/
theorem forall_isParamsQuasiHonda_iff_forall_isParamsQuasiBurnside {k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (r : (ZMod (Nat.lcm k m))ˣ) :
    (∀ (G : Type u) [Group G], IsParamsQuasiHonda G k m r) ↔
      (∀ (G : Type u) [Group G],
          IsParamsQuasiBurnside G k k m (ZMod.unitsMap (by rw [Nat.lcm_self]) r)) ∨
        (∃ hgcd : Nat.gcd k m ≤ 2, ∀ (G : Type u) [Group G],
          IsParamsQuasiBurnside G k k m
            (ZMod.unitsMap (by rw [Nat.lcm_self]) (rStar (by omega) (by omega) hgcd r))) :=
  (quasiHonda_tfae hk hm r).out 1 2

/-- Equivalence between condition `(1)` and the arithmetic criterion `(3)` of the quasi-Honda
classification. -/
theorem forall_isParamsQuasiHonda_iff_arithmetic {k m : ℕ}
    (hk : 2 ≤ k) (hm : 2 ≤ m) (r : (ZMod (Nat.lcm k m))ˣ) :
    (∀ (G : Type u) [Group G], IsParamsQuasiHonda G k m r) ↔
      (2 : ℚ) / k + (1 : ℚ) / m ≥ 1 ∨ r = 1 ∨ r = -1 ∨
        (∃ hgcd : Nat.gcd k m ≤ 2,
          rStar (by omega) (by omega) hgcd r = 1 ∨ rStar (by omega) (by omega) hgcd r = -1) :=
  (quasiHonda_tfae hk hm r).out 1 3

/-! ### Non-Vacuity Witness and Source-Erratum Verification -/

/-- Concrete witness `(k, m) = (3, 4)` and `r = 5 mod 12` showing that the `r^* = -1` regime of
the quasi-Honda classification is non-vacuous when `2 / k + 1 / m < 1` and `r ≠ ±1`. -/
theorem nonvacuous_quasiHonda_rStar_witness :
    let r : (ZMod (Nat.lcm 3 4))ˣ := ZMod.unitOfCoprime 5 (by decide)
    Nat.gcd 3 4 ≤ 2 ∧
      (2 : ℚ) / 3 + (1 : ℚ) / 4 < 1 ∧
      r ≠ 1 ∧
      r ≠ -1 ∧
      rStar (by omega) (by omega) (by decide) r = -1 ∧
      ∀ (G : Type u) [Group G], IsParamsQuasiHonda G 3 4 r := by
  intro r
  have hgcd : Nat.gcd 3 4 ≤ 2 := by decide
  have hsum : (2 : ℚ) / 3 + (1 : ℚ) / 4 < 1 := by norm_num
  have hr1 : r ≠ 1 := by decide
  have hrneg1 : r ≠ -1 := by decide
  have hrStar : rStar (by omega) (by omega) (by decide) r = -1 := by
    rw [rStar_eq_iff]
    constructor <;> decide
  refine ⟨hgcd, hsum, hr1, hrneg1, hrStar, ?_⟩
  exact (forall_isParamsQuasiHonda_iff_arithmetic.{u} (by omega) (by omega) r).mpr
    (Or.inr (Or.inr (Or.inr ⟨by decide, Or.inr hrStar⟩)))

/-- Concrete counterexample at `(k, l, m, a, b) = (2, 6, 6, 1, 1)` to the misprinted denominator
`b * m / k` in the fiber-cardinality formula (`main.tex:397`), together with the repaired value
`1` from `b * m / l`. -/
theorem ceiling_lemma_misprint_counterexample_and_repair :
    Nat.card {z : circleTorsionSubgroup 6 |
      (ratCircleToRealCircle (((1 : ℚ) / 2 : ℚ) : AddCircle (1 : ℚ)),
       ratCircleToRealCircle (((1 : ℚ) / 6 : ℚ) : AddCircle (1 : ℚ)),
       ratCircleToRealCircle z.1) ∈ openSimplexTorus} = 1 ∧
      (Int.ceil ((6 : ℚ) - (1 : ℚ) * 6 / 2 - (1 : ℚ) * 6 / 6) - 1).toNat = 1 ∧
      Int.ceil ((6 : ℚ) - (1 : ℚ) * 6 / 2 - (1 : ℚ) * 6 / 2) - 1 = -1 ∧
      (Int.ceil ((6 : ℚ) - (1 : ℚ) * 6 / 2 - (1 : ℚ) * 6 / 2) - 1).toNat = 0 := by
  have hcard :
      Nat.card {z : circleTorsionSubgroup 6 |
        (ratCircleToRealCircle (((1 : ℚ) / 2 : ℚ) : AddCircle (1 : ℚ)),
         ratCircleToRealCircle (((1 : ℚ) / 6 : ℚ) : AddCircle (1 : ℚ)),
         ratCircleToRealCircle z.1) ∈ openSimplexTorus} =
        (Int.ceil ((6 : ℚ) - (1 : ℚ) * 6 / 2 - (1 : ℚ) * 6 / 6) - 1).toNat :=
    card_fiber_openSimplexTorus (k := 2) (l := 6) (m := 6) (a := 1) (b := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by norm_num)
  have hceil_good : Int.ceil ((6 : ℚ) - (1 : ℚ) * 6 / 2 - (1 : ℚ) * 6 / 6) = 2 := by
    have heq : (6 : ℚ) - (1 : ℚ) * 6 / 2 - (1 : ℚ) * 6 / 6 = (2 : ℤ) := by norm_num
    rw [heq, Int.ceil_intCast]
  have hceil_bad : Int.ceil ((6 : ℚ) - (1 : ℚ) * 6 / 2 - (1 : ℚ) * 6 / 2) = 0 := by
    have heq : (6 : ℚ) - (1 : ℚ) * 6 / 2 - (1 : ℚ) * 6 / 2 = (0 : ℤ) := by norm_num
    rw [heq, Int.ceil_intCast]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcard, hceil_good]; rfl
  · rw [hceil_good]; rfl
  · rw [hceil_bad]; rfl
  · rw [hceil_bad]; rfl

end Papers.arxiv_2505_06130
