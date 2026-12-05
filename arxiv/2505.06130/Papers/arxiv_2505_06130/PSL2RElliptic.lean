module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Heus, "Powers of commutators in infinite
   groups", arXiv:2505.06130 (v1), https://arxiv.org/abs/2505.06130. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Conj
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2505_06130.PSL2RConjugacy
public import TauCeti.Algebra.Group.Conj
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic

import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.OrderOf
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Elliptic Rotations and Torsion Conjugacy Classes in `PSL(2, ℝ)`

This module formalizes the elliptic rotation elements `σ_a`, conjugacy classes `C_a`, and the
torsion conjugacy-class bijection `ℚ / ℤ ≃ PSL(2, ℝ)^Tor / ∼` from Section 3 of Daan Heus,
*Powers of commutators in infinite groups* (`main.tex`,
`arXiv:2505.06130v1`):

1. **Projective rotations and conjugacy classes**:
   `pslRot` (`σ_a`) maps `a : AddCircle (1 : ℝ)` to the projective class of
   `s_c = rotation (-c * π)`, and `pslRotClass` (`C_a`) sends `a` to its conjugacy class in
   `PSL(2, ℝ)`.
2. **Injectivity and torsion bijection**:
   `pslRotClass` is injective on `AddCircle (1 : ℝ)`, and `pslRotClass ∘ ratCircleToRealCircle`
   gives a bijection `AddCircle (1 : ℚ) ≃ {C : ConjClasses PSL(2, ℝ) // ∃ g ∈ C.carrier,
   IsOfFinOrder g}` matching torsion orders (`n • a = 0 ↔ ∀ g ∈ C.carrier, g ^ n = 1`).

## Main declarations

* `Papers.«arxiv-2505.06130».mk_rotation_int_mul_pi`,
  `Papers.«arxiv-2505.06130».neg_rotation_neg_mul_pi`
* `Papers.«arxiv-2505.06130».pslRot`, `Papers.«arxiv-2505.06130».pslRot_coe`,
  `Papers.«arxiv-2505.06130».pslRot_zero`, `Papers.«arxiv-2505.06130».pslRot_add`,
  `Papers.«arxiv-2505.06130».pslRot_neg`, `Papers.«arxiv-2505.06130».pslRot_nsmul`,
  `Papers.«arxiv-2505.06130».pslRot_zsmul`
* `Papers.«arxiv-2505.06130».pslRotClass`, `Papers.«arxiv-2505.06130».pslRotClass_def`,
  `Papers.«arxiv-2505.06130».pslRotClass_zero`, `Papers.«arxiv-2505.06130».pslRotClass_neg`,
  `Papers.«arxiv-2505.06130».pslRotClass_nsmul`, `Papers.«arxiv-2505.06130».pslRotClass_zsmul`,
  `Papers.«arxiv-2505.06130».mem_carrier_pslRotClass_zsmul`,
  `Papers.«arxiv-2505.06130».carrier_pslRotClass_zsmul`,
  `Papers.«arxiv-2505.06130».pslRotClass_eq_iff`, `Papers.«arxiv-2505.06130».pslRot_injective`,
  `Papers.«arxiv-2505.06130».pslRot_inj`, `Papers.«arxiv-2505.06130».pslRot_eq_one_iff`
* `Papers.«arxiv-2505.06130».isOfFinOrder_pslRot_iff`,
  `Papers.«arxiv-2505.06130».isOfFinOrder_pslRot_rat`,
  `Papers.«arxiv-2505.06130».existsUnique_pslRotClass_eq_of_isOfFinOrder`,
  `Papers.«arxiv-2505.06130».pslRotClassRatEquiv`,
  `Papers.«arxiv-2505.06130».pslRotClassRatEquiv_apply`,
  `Papers.«arxiv-2505.06130».pslRotClassRatEquiv_symm_apply_eq`,
  `Papers.«arxiv-2505.06130».pslRotClass_rat_bijective`,
  `Papers.«arxiv-2505.06130».zsmul_eq_zero_iff_forall_zpow_eq_one`,
  `Papers.«arxiv-2505.06130».zsmul_eq_zero_iff_pslRot_zpow_eq_one`,
  `Papers.«arxiv-2505.06130».nsmul_eq_zero_iff_pslRotClass_pow_eq_one`

## Source correspondence

* `main.tex` lines 335–338 (`σ_a`, `C_a`):
  `Papers.«arxiv-2505.06130».pslRot`, `Papers.«arxiv-2505.06130».pslRotClass`, and their
  group-operation APIs.
* `main.tex` lines 344–345 (`\label{Lemma: PSL TOR}`) and lines 353–363 (Conrad Theorem 3.1):
  `Papers.«arxiv-2505.06130».pslRotClassRatEquiv`,
  `Papers.«arxiv-2505.06130».pslRotClass_rat_bijective`,
  `Papers.«arxiv-2505.06130».zsmul_eq_zero_iff_forall_zpow_eq_one`.
-/

public section

open scoped MatrixGroups

namespace Papers.arxiv_2505_06130

/-! ### `pslRot`, `pslRotClass`, and the torsion bijection in `PSL(2, ℝ)` -/

open Matrix.SpecialLinearGroup Matrix.ProjectiveSpecialLinearGroup

/-- An integer multiple of `π` defines a trivial rotation in `PSL(2, ℝ)`. -/
theorem mk_rotation_int_mul_pi (k : ℤ) :
    (rotation ((k : ℝ) * Real.pi) : PSL(2, ℝ)) = 1 := by
  have hsin := Real.sin_int_mul_pi k
  have hcos := Real.cos_int_mul_pi k
  rcases Int.even_or_odd k with hk | hk
  · have hrot : rotation ((k : ℝ) * Real.pi) = 1 := by
      apply Matrix.SpecialLinearGroup.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [coe_rotation, hsin, hcos, hk.neg_one_zpow]
    rw [hrot, QuotientGroup.mk_one]
  · have hrot : rotation ((k : ℝ) * Real.pi) = -1 := by
      apply Matrix.SpecialLinearGroup.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [coe_rotation, hsin, hcos, hk.neg_one_zpow]
    rw [hrot, mk_neg, QuotientGroup.mk_one]

/-- Negating `rotation (-β * π)` shifts the parameter by `1`:
`-(rotation (-β * π)) = rotation (-(β - 1) * π)`. -/
theorem neg_rotation_neg_mul_pi (β : ℝ) :
    -(rotation (-β * Real.pi)) = rotation (-(β - 1) * Real.pi) := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  have hcos : Real.cos ((1 - β) * Real.pi) = -Real.cos (β * Real.pi) := by
    rw [sub_mul, one_mul, Real.cos_pi_sub]
  have hsin : Real.sin ((1 - β) * Real.pi) = Real.sin (β * Real.pi) := by
    rw [sub_mul, one_mul, Real.sin_pi_sub]
  fin_cases i <;> fin_cases j
  · simp [coe_rotation, hcos]
  · simp [coe_rotation, hsin]
  · simp [coe_rotation, hsin]
  · simp [coe_rotation, hcos]

/-- The rotation element `σ_a ∈ PSL(2, ℝ)` attached to `a : AddCircle (1 : ℝ)`, represented by
`rotation (-t * π) = !![cos (t * π), -sin (t * π); sin (t * π), cos (t * π)]`. -/
noncomputable def pslRot (a : AddCircle (1 : ℝ)) : PSL(2, ℝ) :=
  Quotient.liftOn' a (fun t : ℝ ↦ (rotation (-t * Real.pi) : PSL(2, ℝ))) fun t₁ t₂ h ↦ by
    rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at h
    obtain ⟨k, hk⟩ := h
    rw [zsmul_one] at hk
    rw [show t₂ = t₁ + (k : ℝ) by linarith,
      show -(t₁ + (k : ℝ)) * Real.pi = -t₁ * Real.pi + ((-k : ℤ) : ℝ) * Real.pi by
        push_cast; ring,
      rotation_add, QuotientGroup.mk_mul, mk_rotation_int_mul_pi (-k), mul_one]

/-- Evaluating `pslRot` on a real representative `(t : AddCircle (1 : ℝ))`. -/
@[simp]
theorem pslRot_coe (t : ℝ) :
    pslRot (t : AddCircle (1 : ℝ)) = (rotation (-t * Real.pi) : PSL(2, ℝ)) := by rfl

/-- `pslRot 0 = 1`. -/
@[simp]
theorem pslRot_zero : pslRot 0 = 1 := by
  rw [← AddCircle.coe_zero (1 : ℝ), pslRot_coe]; simp

/-- `pslRot (a + b) = pslRot a * pslRot b`. -/
theorem pslRot_add (a b : AddCircle (1 : ℝ)) :
    pslRot (a + b) = pslRot a * pslRot b := by
  induction a using QuotientAddGroup.induction_on with | _ s =>
  induction b using QuotientAddGroup.induction_on with | _ t =>
  rw [← AddCircle.coe_add, pslRot_coe, pslRot_coe, pslRot_coe,
    show -(s + t) * Real.pi = -s * Real.pi + -t * Real.pi by ring,
    rotation_add, QuotientGroup.mk_mul]

/-- `pslRot (-a) = (pslRot a)⁻¹`. -/
@[simp]
theorem pslRot_neg (a : AddCircle (1 : ℝ)) : pslRot (-a) = (pslRot a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← pslRot_add, neg_add_cancel, pslRot_zero])

/-- `pslRot (n • a) = pslRot a ^ n` for natural `n`. -/
theorem pslRot_nsmul (a : AddCircle (1 : ℝ)) (n : ℕ) :
    pslRot (n • a) = pslRot a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [add_nsmul, one_nsmul, pslRot_add, ih, pow_succ]

/-- `pslRot (n • a) = pslRot a ^ n` for integer `n`. -/
theorem pslRot_zsmul (a : AddCircle (1 : ℝ)) (n : ℤ) :
    pslRot (n • a) = pslRot a ^ n := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using pslRot_nsmul a k
  · simp [pslRot_nsmul]

/-- The conjugacy class `C_a = ConjClasses.mk (pslRot a)` in `PSL(2, ℝ)`. -/
noncomputable def pslRotClass (a : AddCircle (1 : ℝ)) : ConjClasses PSL(2, ℝ) :=
  ConjClasses.mk (pslRot a)

/-- Definitional unfolding of `pslRotClass`. -/
theorem pslRotClass_def (a : AddCircle (1 : ℝ)) :
    pslRotClass a = ConjClasses.mk (pslRot a) := by
  rfl

/-- `pslRotClass 0 = 1`. -/
@[simp]
theorem pslRotClass_zero : pslRotClass 0 = 1 := by
  rw [pslRotClass_def, pslRot_zero, ConjClasses.one_eq_mk_one]

/-- `pslRotClass (-a) = (pslRotClass a)⁻¹`. -/
@[simp]
theorem pslRotClass_neg (a : AddCircle (1 : ℝ)) :
    pslRotClass (-a) = (pslRotClass a)⁻¹ := by
  rw [pslRotClass_def, pslRotClass_def, pslRot_neg, ConjClasses.inv_mk]

/-- `pslRotClass (n • a) = pslRotClass a ^ n` for natural `n`. -/
theorem pslRotClass_nsmul (a : AddCircle (1 : ℝ)) (n : ℕ) :
    pslRotClass (n • a) = pslRotClass a ^ n := by
  rw [pslRotClass_def, pslRotClass_def, pslRot_nsmul, ConjClasses.mk_pow]

/-- `pslRotClass (n • a) = ConjClasses.mk (pslRot a ^ n)` for integer `n`. -/
theorem pslRotClass_zsmul (a : AddCircle (1 : ℝ)) (n : ℤ) :
    pslRotClass (n • a) = ConjClasses.mk (pslRot a ^ n) := by
  rw [pslRotClass_def, pslRot_zsmul]

/-- Raising any element of `pslRotClass a` to the integer power `n` gives an element of
`pslRotClass (n • a)`. -/
theorem mem_carrier_pslRotClass_zsmul {a : AddCircle (1 : ℝ)} {g : PSL(2, ℝ)}
    (hg : g ∈ (pslRotClass a).carrier) (n : ℤ) :
    g ^ n ∈ (pslRotClass (n • a)).carrier := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, pslRotClass_def, ConjClasses.mk_eq_mk_iff_isConj,
    isConj_iff] at hg
  rw [ConjClasses.mem_carrier_iff_mk_eq, pslRotClass_zsmul, ConjClasses.mk_eq_mk_iff_isConj,
    isConj_iff]
  obtain ⟨c, hc⟩ := hg
  exact ⟨c, by rw [← conj_zpow, hc]⟩

/-- The carrier of `pslRotClass (n • a)` is the `n`-th power image of the carrier of
`pslRotClass a`. -/
theorem carrier_pslRotClass_zsmul (a : AddCircle (1 : ℝ)) (n : ℤ) :
    (pslRotClass (n • a)).carrier =
      (fun g : PSL(2, ℝ) ↦ g ^ n) '' (pslRotClass a).carrier := by
  ext h
  constructor
  · intro hh
    rw [ConjClasses.mem_carrier_iff_mk_eq, pslRotClass_zsmul,
      ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hh
    obtain ⟨c, hc⟩ := hh
    refine ⟨c⁻¹ * pslRot a * c, ?_, ?_⟩
    · rw [ConjClasses.mem_carrier_iff_mk_eq, pslRotClass_def, ConjClasses.mk_eq_mk_iff_isConj,
        isConj_iff]
      exact ⟨c, by group⟩
    · dsimp only
      rw [show c⁻¹ * pslRot a * c = c⁻¹ * pslRot a * (c⁻¹)⁻¹ by rw [inv_inv],
        conj_zpow, inv_inv, ← hc]
      group
  · rintro ⟨g, hg, rfl⟩
    exact mem_carrier_pslRotClass_zsmul hg n

private lemma pslRot_eq_one_of_pslRotClass_eq_one {a : AddCircle (1 : ℝ)}
    (h : pslRotClass a = 1) : a = 0 := by
  by_contra ha
  have hmem := equivIco_mem_Ioo_of_ne_zero ha
  set α : ℝ := (AddCircle.equivIco (1 : ℝ) 0 a).1
  have ha_eq : (α : AddCircle (1 : ℝ)) = a := AddCircle.coe_equivIco
  rw [← ha_eq, pslRotClass_def, pslRot_coe, ConjClasses.one_eq_mk_one,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left, QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one] at h
  have hsin : Real.sin (α * Real.pi) = 0 := by
    rcases h with h1 | h1 <;>
      have := congrArg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0) h1 <;>
      simpa [coe_rotation] using this
  exact (sin_mul_pi_pos_of_mem_Ioo hmem).ne' hsin

/-- Two elliptic conjugacy classes `pslRotClass a` and `pslRotClass b` in `PSL(2, ℝ)` are equal if
and only if `a = b`. -/
@[simp]
theorem pslRotClass_eq_iff {a b : AddCircle (1 : ℝ)} :
    pslRotClass a = pslRotClass b ↔ a = b := by
  refine ⟨fun hab ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_cases ha : a = 0
  · rw [ha, pslRotClass_zero] at hab
    exact ha.trans (pslRot_eq_one_of_pslRotClass_eq_one hab.symm).symm
  by_cases hb : b = 0
  · rw [hb, pslRotClass_zero] at hab
    exact (pslRot_eq_one_of_pslRotClass_eq_one hab).trans hb.symm
  have hα_mem := equivIco_mem_Ioo_of_ne_zero ha
  have hβ_mem := equivIco_mem_Ioo_of_ne_zero hb
  set α : ℝ := (AddCircle.equivIco (1 : ℝ) 0 a).1
  set β : ℝ := (AddCircle.equivIco (1 : ℝ) 0 b).1
  have ha_eq : (α : AddCircle (1 : ℝ)) = a := AddCircle.coe_equivIco
  have hb_eq : (β : AddCircle (1 : ℝ)) = b := AddCircle.coe_equivIco
  rw [← ha_eq, ← hb_eq, pslRotClass_def, pslRotClass_def, pslRot_coe, pslRot_coe,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hab
  obtain ⟨q, hq⟩ := hab
  induction q using QuotientGroup.induction_on with | _ g =>
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    mk_eq_mk_iff] at hq
  have hα_Ioo : α ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hα_mem.1], hα_mem.2⟩
  have hβ_Ioo : β ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hβ_mem.1], hβ_mem.2⟩
  rcases hq with hq | hq
  · have hαβ := (isConj_rotation_iff_of_mem_Ioo hα_Ioo hβ_Ioo).mp (isConj_iff.mpr ⟨g, hq.symm⟩)
    rw [← ha_eq, ← hb_eq, hαβ]
  · have hβ1_Ioo : β - 1 ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [hβ_mem.1], by linarith [hβ_mem.2]⟩
    have hconj : IsConj (rotation (-α * Real.pi)) (rotation (-(β - 1) * Real.pi)) := by
      rw [← neg_rotation_neg_mul_pi]
      exact isConj_iff.mpr ⟨g, neg_eq_iff_eq_neg.mp hq.symm⟩
    have hαβ1 := (isConj_rotation_iff_of_mem_Ioo hα_Ioo hβ1_Ioo).mp hconj
    linarith [hα_mem.1, hβ_mem.2]

/-- `pslRot` is injective on `AddCircle (1 : ℝ)`. -/
theorem pslRot_injective : Function.Injective pslRot := fun _ _ h ↦
  pslRotClass_eq_iff.mp (congrArg ConjClasses.mk h)

/-- `pslRot a = pslRot b ↔ a = b`. -/
@[simp]
theorem pslRot_inj {a b : AddCircle (1 : ℝ)} : pslRot a = pslRot b ↔ a = b :=
  pslRot_injective.eq_iff

/-- `pslRot a = 1 ↔ a = 0`. -/
@[simp]
theorem pslRot_eq_one_iff {a : AddCircle (1 : ℝ)} : pslRot a = 1 ↔ a = 0 := by
  rw [← pslRot_zero, pslRot_inj]

/-- `pslRot a` has finite order in `PSL(2, ℝ)` if and only if `a` has finite additive order in
`AddCircle (1 : ℝ)`. -/
theorem isOfFinOrder_pslRot_iff {a : AddCircle (1 : ℝ)} :
    IsOfFinOrder (pslRot a) ↔ IsOfFinAddOrder a := by
  rw [isOfFinOrder_iff_pow_eq_one, isOfFinAddOrder_iff_nsmul_eq_zero]
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ?_
  rw [← pslRot_nsmul, pslRot_eq_one_iff]

/-- Every rational rotation `pslRot (ratCircleToRealCircle a)` has finite order in
`PSL(2, ℝ)`. -/
theorem isOfFinOrder_pslRot_rat (a : AddCircle (1 : ℚ)) :
    IsOfFinOrder (pslRot (ratCircleToRealCircle a)) :=
  isOfFinOrder_pslRot_iff.mpr
    (ratCircleToRealCircle.isOfFinAddOrder (isOfFinAddOrder_ratCircle a))

/-- Every finite-order element of `PSL(2, ℝ)` is conjugate to
`pslRot (ratCircleToRealCircle a)` for a unique `a : AddCircle (1 : ℚ)`. -/
theorem existsUnique_pslRotClass_eq_of_isOfFinOrder {g : PSL(2, ℝ)} (hg : IsOfFinOrder g) :
    ∃! a : AddCircle (1 : ℚ),
      pslRotClass (ratCircleToRealCircle a) = ConjClasses.mk g := by
  induction g using QuotientGroup.induction_on with | _ A =>
  have htr_le : |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| ≤ 2 := by
    by_contra hgt
    exact not_isOfFinOrder_mk_of_two_lt_abs_trace (not_le.mp hgt) hg
  rcases eq_or_lt_of_le htr_le with heq | hlt
  · have hsq4 : (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 = 4 := by
      have habs : (A : Matrix (Fin 2) (Fin 2) ℝ).trace ^ 2 =
          |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| ^ 2 := (sq_abs _).symm
      rw [habs, heq]
      norm_num
    rcases eq_one_or_isParabolic_of_trace_sq_eq_four hsq4 with hone | hpar
    · refine ⟨0, ?_, fun b hb ↦ ?_⟩
      · simp [hone, ConjClasses.one_eq_mk_one]
      · rw [hone, ← ConjClasses.one_eq_mk_one, ← pslRotClass_zero, pslRotClass_eq_iff,
          ratCircleToRealCircle_eq_zero_iff] at hb
        exact hb
    · exact absurd hpar.orderOf_eq_zero (IsOfFinOrder.orderOf_pos hg).ne'
  · obtain ⟨c, ⟨_, _, hconj⟩, _⟩ := existsUnique_isConj_rotation_of_abs_trace_lt_two hlt
    have hconj_psl : IsConj (A : PSL(2, ℝ)) (pslRot (c : AddCircle (1 : ℝ))) := by
      rw [pslRot_coe]
      exact (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).map_isConj hconj
    have hfin_rot : IsOfFinOrder (pslRot (c : AddCircle (1 : ℝ))) := hconj_psl.isOfFinOrder hg
    rw [isOfFinOrder_pslRot_iff, isOfFinAddOrder_iff_mem_range_ratCircleToRealCircle] at hfin_rot
    obtain ⟨a, ha⟩ := hfin_rot
    refine ⟨a, ?_, fun b hb ↦ ?_⟩
    · dsimp only
      rw [ha, pslRotClass_def, ConjClasses.mk_eq_mk_iff_isConj]
      exact hconj_psl.symm
    · have hEq : pslRotClass (ratCircleToRealCircle b) =
          pslRotClass (ratCircleToRealCircle a) := by
        dsimp only at hb
        rw [hb, ha, pslRotClass_def, ConjClasses.mk_eq_mk_iff_isConj]
        exact hconj_psl
      rw [pslRotClass_eq_iff, ratCircleToRealCircle_inj] at hEq
      exact hEq

/-- The bijection `ℚ / ℤ ≃ PSL(2, ℝ)^Tor / ∼` sending `a` to `pslRotClass a`. -/
noncomputable def pslRotClassRatEquiv :
    AddCircle (1 : ℚ) ≃ {C : ConjClasses PSL(2, ℝ) // ∃ g ∈ C.carrier, IsOfFinOrder g} :=
  Equiv.ofBijective
    (fun a ↦ ⟨pslRotClass (ratCircleToRealCircle a),
      pslRot (ratCircleToRealCircle a),
      by rw [pslRotClass_def]; exact ConjClasses.mem_carrier_mk,
      isOfFinOrder_pslRot_rat a⟩)
    ⟨fun _ _ h ↦ ratCircleToRealCircle_injective
        (pslRotClass_eq_iff.mp (congrArg Subtype.val h)),
     fun ⟨C, g, hgC, hgfin⟩ ↦ by
      rw [ConjClasses.mem_carrier_iff_mk_eq] at hgC
      obtain ⟨a, ha, _⟩ := existsUnique_pslRotClass_eq_of_isOfFinOrder hgfin
      exact ⟨a, Subtype.ext (ha.trans hgC)⟩⟩

/-- Forward evaluation of `pslRotClassRatEquiv`. -/
@[simp, grind =]
theorem pslRotClassRatEquiv_apply (a : AddCircle (1 : ℚ)) :
    (pslRotClassRatEquiv a : ConjClasses PSL(2, ℝ)) =
      pslRotClass (ratCircleToRealCircle a) := by rfl

/-- Inverse evaluation property of `pslRotClassRatEquiv`. -/
theorem pslRotClassRatEquiv_symm_apply_eq
    (C : {C : ConjClasses PSL(2, ℝ) // ∃ g ∈ C.carrier, IsOfFinOrder g}) :
    pslRotClass (ratCircleToRealCircle (pslRotClassRatEquiv.symm C)) = C.1 := by
  have h := congrArg Subtype.val (pslRotClassRatEquiv.apply_symm_apply C)
  simpa only [pslRotClassRatEquiv_apply] using h

/-- Bijectivity of `a ↦ C_a` from `AddCircle (1 : ℚ)` onto torsion conjugacy classes of
`PSL(2, ℝ)`. -/
theorem pslRotClass_rat_bijective :
    Function.Bijective
      (fun a : AddCircle (1 : ℚ) ↦
        (⟨pslRotClass (ratCircleToRealCircle a),
          pslRot (ratCircleToRealCircle a),
          by rw [pslRotClass_def]; exact ConjClasses.mem_carrier_mk,
          isOfFinOrder_pslRot_rat a⟩ :
          {C : ConjClasses PSL(2, ℝ) // ∃ g ∈ C.carrier, IsOfFinOrder g})) :=
  pslRotClassRatEquiv.bijective

/-- For `n : ℤ` and `a : AddCircle (1 : ℚ)`, `n • a = 0` iff every element `g` of
`(pslRotClass (ratCircleToRealCircle a)).carrier` satisfies `g ^ n = 1`. -/
theorem zsmul_eq_zero_iff_forall_zpow_eq_one {n : ℤ} {a : AddCircle (1 : ℚ)} :
    n • a = 0 ↔ ∀ g ∈ (pslRotClass (ratCircleToRealCircle a)).carrier, g ^ n = 1 := by
  constructor
  · intro hn g hg
    have hg_pow := mem_carrier_pslRotClass_zsmul hg n
    rw [← map_zsmul, hn, map_zero, pslRotClass_zero, ConjClasses.one_eq_mk_one,
      ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj,
      isConj_one_left] at hg_pow
    exact hg_pow
  · intro h
    have hpow : pslRot (ratCircleToRealCircle a) ^ n = 1 :=
      h _ (by rw [pslRotClass_def]; exact ConjClasses.mem_carrier_mk)
    rw [← pslRot_zsmul, ← map_zsmul, pslRot_eq_one_iff,
      ratCircleToRealCircle_eq_zero_iff] at hpow
    exact hpow

/-- For `n : ℤ` and `a : AddCircle (1 : ℚ)`, `n • a = 0` iff
`pslRot (ratCircleToRealCircle a) ^ n = 1`. -/
theorem zsmul_eq_zero_iff_pslRot_zpow_eq_one {n : ℤ} {a : AddCircle (1 : ℚ)} :
    n • a = 0 ↔ pslRot (ratCircleToRealCircle a) ^ n = 1 := by
  rw [← pslRot_zsmul, ← map_zsmul, pslRot_eq_one_iff, ratCircleToRealCircle_eq_zero_iff]

/-- For `n : ℕ` and `a : AddCircle (1 : ℚ)`, `n • a = 0` iff
`pslRotClass (ratCircleToRealCircle a) ^ n = 1`. -/
theorem nsmul_eq_zero_iff_pslRotClass_pow_eq_one {n : ℕ} {a : AddCircle (1 : ℚ)} :
    n • a = 0 ↔ pslRotClass (ratCircleToRealCircle a) ^ n = 1 := by
  rw [← pslRotClass_nsmul, ← map_nsmul, ← pslRotClass_zero, pslRotClass_eq_iff,
    ratCircleToRealCircle_eq_zero_iff]

end Papers.arxiv_2505_06130
