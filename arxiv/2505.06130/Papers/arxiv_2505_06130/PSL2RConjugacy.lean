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
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.MatrixFinTwo.Basic

import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.Analysis.Complex.UpperHalfPlane.Rotation
import TauCeti.Analysis.Complex.UpperHalfPlane.Stabilizer
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Rational and Real Circles and Conjugacy in `SL(2, ℝ)`

This module provides the circle embedding `ℚ / ℤ →+ ℝ / ℤ` and the `SL(2, ℝ)` conjugacy theory
for elliptic and hyperbolic matrices needed for Section 3 of Daan Heus, *Powers of commutators in
infinite groups* (`main.tex`, `arXiv:2505.06130v1`):

1. **Rational and real additive unit circles**:
   `ratCircleToRealCircle : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ)` is the canonical injective
   homomorphism whose image consists of all finite-order elements of `AddCircle (1 : ℝ)`.
2. **Elliptic and hyperbolic conjugacy in `SL(2, ℝ)`**:
   Every element of `SL(2, ℝ)` with `|trace A| < 2` fixes a point of `ℍ` and is conjugate in
   `SL(2, ℝ)` to `rotation (-c * π)` for a unique `c ∈ (-1, 1) \ {0}`, with the sign of
   `M 1 0 - M 0 1` separating `c` from `-c`. Moreover, two elements of `SL(2, ℝ)` with equal
   trace strictly greater than `2` are conjugate in `SL(2, ℝ)`.

## Main declarations

* `Papers.«arxiv-2505.06130».ratCircleToRealCircle`,
  `Papers.«arxiv-2505.06130».ratCircleToRealCircle_injective`,
  `Papers.«arxiv-2505.06130».equivIco_ratCircleToRealCircle`,
  `Papers.«arxiv-2505.06130».isOfFinAddOrder_iff_mem_range_ratCircleToRealCircle`,
  `Papers.«arxiv-2505.06130».isOfFinAddOrder_ratCircle`,
  `Papers.«arxiv-2505.06130».equivIco_mem_Ioo_of_ne_zero`
* `Papers.«arxiv-2505.06130».diagExp`, `Papers.«arxiv-2505.06130».diagExp_def`,
  `Papers.«arxiv-2505.06130».coe_diagExp`, `Papers.«arxiv-2505.06130».diagExp_inv`,
  `Papers.«arxiv-2505.06130».diagExp_smul_I`, `Papers.«arxiv-2505.06130».diagExp_conj_rotation`,
  `Papers.«arxiv-2505.06130».isConj_conjRotation_rotation`,
  `Papers.«arxiv-2505.06130».entry_sub_entry_conj_rotation`,
  `Papers.«arxiv-2505.06130».trace_conj_sl2`,
  `Papers.«arxiv-2505.06130».trace_rotation_neg_mul_pi`,
  `Papers.«arxiv-2505.06130».sum_sq_ge_two_of_sl2`, `sin_mul_pi_pos_of_mem_Ioo`,
  `Papers.«arxiv-2505.06130».abs_eq_abs_of_cos_mul_pi_eq`,
  `Papers.«arxiv-2505.06130».cos_mul_pi_le_imp_le`,
  `Papers.«arxiv-2505.06130».le_imp_cos_mul_pi_le`,
  `Papers.«arxiv-2505.06130».isConj_rotation_iff_of_mem_Ioo`,
  `Papers.«arxiv-2505.06130».exists_smul_eq_self_of_abs_trace_lt_two`,
  `Papers.«arxiv-2505.06130».existsUnique_isConj_rotation_of_abs_trace_lt_two`,
  `Papers.«arxiv-2505.06130».isConj_of_trace_eq_of_two_lt_trace`

## Source correspondence

* `main.tex` lines 344–345 (`\label{Lemma: PSL TOR}`) and lines
  353–363 (Conrad Theorem 3.1):
  `Papers.«arxiv-2505.06130».existsUnique_isConj_rotation_of_abs_trace_lt_two`,
  `Papers.«arxiv-2505.06130».isOfFinAddOrder_iff_mem_range_ratCircleToRealCircle`.
* `main.tex` line 505 (Thompson Theorem 3 for `PSL(2, ℝ)`):
  `Papers.«arxiv-2505.06130».isConj_of_trace_eq_of_two_lt_trace`.
-/

public section

open scoped MatrixGroups

namespace Papers.arxiv_2505_06130

/-! ### Rational and real additive unit circles -/

/-- Canonical additive homomorphism from the rational circle `ℚ / ℤ` into the real circle
`ℝ / ℤ`. -/
noncomputable def ratCircleToRealCircle : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
    ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
      (Rat.castHom ℝ : ℚ →+* ℝ).toAddMonoidHom)
    fun _ hx ↦ by
      rw [AddSubgroup.mem_zmultiples_iff] at hx
      obtain ⟨k, rfl⟩ := hx
      simp

/-- Definitional unfolding of `ratCircleToRealCircle`. -/
theorem ratCircleToRealCircle_def :
    ratCircleToRealCircle =
      QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
        ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
          (Rat.castHom ℝ : ℚ →+* ℝ).toAddMonoidHom)
        (fun _ hx ↦ by
          rw [AddSubgroup.mem_zmultiples_iff] at hx
          obtain ⟨k, rfl⟩ := hx
          simp) := by
  rfl

/-- Evaluating `ratCircleToRealCircle` on a rational class `(q : AddCircle (1 : ℚ))`. -/
@[simp, grind =]
theorem ratCircleToRealCircle_coe (q : ℚ) :
    ratCircleToRealCircle (q : AddCircle (1 : ℚ)) = ((q : ℝ) : AddCircle (1 : ℝ)) := by
  rfl

/-- `ratCircleToRealCircle` is injective. -/
theorem ratCircleToRealCircle_injective : Function.Injective ratCircleToRealCircle := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  induction a using QuotientAddGroup.induction_on with | _ q =>
  rw [ratCircleToRealCircle_coe, AddCircle.coe_eq_zero_iff] at ha
  obtain ⟨n, hn⟩ := ha
  rw [zsmul_one, ← Rat.cast_intCast] at hn
  have hq : q = (n : ℚ) := Rat.cast_injective hn.symm
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨n, by rw [hq, zsmul_one]⟩

/-- Equality of images under `ratCircleToRealCircle`. -/
@[simp]
theorem ratCircleToRealCircle_inj {a b : AddCircle (1 : ℚ)} :
    ratCircleToRealCircle a = ratCircleToRealCircle b ↔ a = b :=
  ratCircleToRealCircle_injective.eq_iff

/-- `ratCircleToRealCircle a = 0` iff `a = 0`. -/
@[simp]
theorem ratCircleToRealCircle_eq_zero_iff {a : AddCircle (1 : ℚ)} :
    ratCircleToRealCircle a = 0 ↔ a = 0 :=
  map_eq_zero_iff ratCircleToRealCircle ratCircleToRealCircle_injective

/-- The canonical `[0, 1)` representative of `ratCircleToRealCircle a` is the cast of the
canonical `[0, 1)` representative of `a : AddCircle (1 : ℚ)`. -/
theorem equivIco_ratCircleToRealCircle (a : AddCircle (1 : ℚ)) :
    (AddCircle.equivIco (1 : ℝ) 0 (ratCircleToRealCircle a) : ℝ) =
      ((AddCircle.equivIco (1 : ℚ) 0 a).1 : ℝ) := by
  set q : ℚ := (AddCircle.equivIco (1 : ℚ) 0 a).1
  have hq_mem : q ∈ Set.Ico (0 : ℚ) (0 + 1) := (AddCircle.equivIco (1 : ℚ) 0 a).2
  have hq_coe : (q : AddCircle (1 : ℚ)) = a := AddCircle.coe_equivIco
  have hqR_mem : (q : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨by exact_mod_cast hq_mem.1, by exact_mod_cast hq_mem.2⟩
  rw [← hq_coe, ratCircleToRealCircle_coe]
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := (0 : ℝ)) hqR_mem)

/-- An element of `AddCircle (1 : ℝ)` has finite additive order if and only if it lies in the
range of `ratCircleToRealCircle`. -/
theorem isOfFinAddOrder_iff_mem_range_ratCircleToRealCircle (x : AddCircle (1 : ℝ)) :
    IsOfFinAddOrder x ↔ x ∈ Set.range ratCircleToRealCircle := by
  induction x using QuotientAddGroup.induction_on with | _ t =>
  rw [AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div, div_one]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨(q : AddCircle (1 : ℚ)), by rw [ratCircleToRealCircle_coe, hq]⟩
  · rintro ⟨a, ha⟩
    induction a using QuotientAddGroup.induction_on with | _ q =>
    rw [ratCircleToRealCircle_coe, ← sub_eq_zero, ← AddCircle.coe_sub,
      AddCircle.coe_eq_zero_iff] at ha
    obtain ⟨n, hn⟩ := ha
    rw [zsmul_one] at hn
    refine ⟨q - n, ?_⟩
    push_cast
    linarith

/-- Every element of `AddCircle (1 : ℚ)` has finite additive order. -/
lemma isOfFinAddOrder_ratCircle (a : AddCircle (1 : ℚ)) : IsOfFinAddOrder a := by
  induction a using QuotientAddGroup.induction_on with | _ q =>
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨q.den, q.den_pos, ?_⟩
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
  refine ⟨q.num, ?_⟩
  rw [nsmul_eq_mul, zsmul_one]
  exact_mod_cast (q.mul_den_eq_num).symm.trans (mul_comm _ _)

/-- For a nonzero element `a : AddCircle (1 : ℝ)`, its canonical `[0, 1)` representative lies in
`(0, 1)`. -/
theorem equivIco_mem_Ioo_of_ne_zero {a : AddCircle (1 : ℝ)} (ha : a ≠ 0) :
    (AddCircle.equivIco (1 : ℝ) 0 a : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hmem := (AddCircle.equivIco (1 : ℝ) 0 a).2
  refine ⟨lt_of_le_of_ne hmem.1 (Ne.symm fun h0 ↦ ha ?_), by linarith [hmem.2]⟩
  have hcoe : ((AddCircle.equivIco (1 : ℝ) 0 a : ℝ) : AddCircle (1 : ℝ)) = a :=
    AddCircle.coe_equivIco
  rw [← hcoe, h0, AddCircle.coe_zero]

/-! ### Conjugacy of elliptic and hyperbolic matrices in `SL(2, ℝ)` -/

open UpperHalfPlane Matrix.SpecialLinearGroup

/-- Diagonal hyperbolic scaling matrix `diag(exp (t / 2), exp (-t / 2)) ∈ SL(2, ℝ)`. -/
noncomputable def diagExp (t : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.exp (t / 2), 0; 0, Real.exp (-t / 2)], by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← Real.exp_add,
      show t / 2 + -t / 2 = 0 by ring, Real.exp_zero]⟩

/-- Definitional unfolding of `diagExp`. -/
theorem diagExp_def (t : ℝ) :
    diagExp t =
      ⟨!![Real.exp (t / 2), 0; 0, Real.exp (-t / 2)], by
        rw [Matrix.det_fin_two_of, mul_zero, sub_zero, ← Real.exp_add,
          show t / 2 + -t / 2 = 0 by ring, Real.exp_zero]⟩ := by
  rfl

/-- Entrywise matrix coercion of `diagExp t`. -/
@[simp]
theorem coe_diagExp (t : ℝ) :
    (diagExp t : Matrix (Fin 2) (Fin 2) ℝ) = !![Real.exp (t / 2), 0; 0, Real.exp (-t / 2)] := by
  rfl

/-- Inversion formula for `diagExp`: `(diagExp t)⁻¹ = diagExp (-t)`. -/
theorem diagExp_inv (t : ℝ) : (diagExp t)⁻¹ = diagExp (-t) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_diagExp, Matrix.mul_apply, ← Real.exp_add, neg_div]

/-- Action of `diagExp t` on the basepoint `I ∈ ℍ`. -/
theorem diagExp_smul_I (t : ℝ) :
    diagExp t • UpperHalfPlane.I =
      ⟨Complex.I * Real.exp t, by
        simp only [Complex.mul_im, Complex.I_re, Complex.ofReal_im, mul_zero, Complex.I_im,
          Complex.ofReal_re, one_mul, zero_add]
        exact Real.exp_pos t⟩ := by
  ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [coe_diagExp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Algebra.algebraMap_self, RingHom.id_apply,
    UpperHalfPlane.coe_I, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  have hne : (Real.exp (-t / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  rw [div_eq_iff hne]
  have hexp : Real.exp t * Real.exp (-t / 2) = Real.exp (t / 2) := by
    rw [← Real.exp_add]
    ring_nf
  calc
    (Real.exp (t / 2) : ℂ) * Complex.I
        = ((Real.exp t * Real.exp (-t / 2) : ℝ) : ℂ) * Complex.I := by rw [hexp]
    _ = Complex.I * Real.exp t * Real.exp (-t / 2) := by push_cast; ring

/-- Conjugating `rotation θ` by `diagExp t` produces `conjRotation θ t`. -/
theorem diagExp_conj_rotation (θ t : ℝ) :
    diagExp t * rotation θ * (diagExp t)⁻¹ = conjRotation θ t := by
  have hexp1 : Real.exp (t / 2) * Real.exp (-t / 2) = 1 := by
    rw [← Real.exp_add, show t / 2 + -t / 2 = 0 by ring, Real.exp_zero]
  have hexp2 : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
    rw [← Real.exp_add, show t / 2 + t / 2 = t by ring]
  have hexp3 : Real.exp (-t / 2) * Real.exp (-t / 2) = Real.exp (-t) := by
    rw [← Real.exp_add, show -t / 2 + -t / 2 = -t by ring]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, diagExp_inv,
    coe_diagExp, coe_diagExp, coe_rotation, coe_conjRotation]
  ext i j
  fin_cases i <;> fin_cases j
  · suffices Real.exp (t / 2) * Real.cos θ * Real.exp (-t / 2) = Real.cos θ by
      simpa [Matrix.mul_apply] using this
    rw [mul_right_comm, hexp1, one_mul]
  · suffices Real.exp (t / 2) * Real.sin θ * Real.exp (t / 2) = Real.exp t * Real.sin θ by
      simpa [Matrix.mul_apply] using this
    rw [mul_right_comm, hexp2, mul_comm]
  · suffices -(Real.exp (-t / 2) * Real.sin θ * Real.exp (-t / 2)) =
        -(Real.exp (-t) * Real.sin θ) by
      simpa [Matrix.mul_apply] using this
    rw [mul_right_comm, hexp3, mul_comm]
  · suffices Real.exp (-t / 2) * Real.cos θ * Real.exp (t / 2) = Real.cos θ by
      simpa [Matrix.mul_apply] using this
    rw [mul_right_comm, mul_comm (Real.exp (-t / 2)), hexp1, one_mul]

/-- Every conjugated rotation `conjRotation θ t` is conjugate in `SL(2, ℝ)` to `rotation θ`. -/
theorem isConj_conjRotation_rotation (θ t : ℝ) :
    IsConj (conjRotation θ t) (rotation θ) :=
  IsConj.symm (isConj_iff.mpr ⟨diagExp t, diagExp_conj_rotation θ t⟩)

/-- For `g ∈ SL(2, ℝ)`, conjugating `rotation (-c * π)` by `g` scales the entry difference
`M 1 0 - M 0 1` by `g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2`. -/
theorem entry_sub_entry_conj_rotation (g : SL(2, ℝ)) (c : ℝ) :
    ((g * rotation (-c * Real.pi) * g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 -
        ((g * rotation (-c * Real.pi) * g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      (g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2) * Real.sin (c * Real.pi) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := g.fin_two_mul_sub_mul_eq_one
  rw [neg_mul]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_rotation,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.cos_neg, Real.sin_neg, neg_neg]
  ring_nf

/-- Trace invariance under conjugation in `SL(2, ℝ)`. -/
theorem trace_conj_sl2 (g X : SL(2, ℝ)) :
    ((g * X * g⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      (X : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- Trace of `rotation (-c * π)`. -/
theorem trace_rotation_neg_mul_pi (c : ℝ) :
    ((rotation (-c * Real.pi) : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace =
      2 * Real.cos (c * Real.pi) := by
  rw [coe_rotation, Matrix.trace_fin_two_of, neg_mul, Real.cos_neg]
  ring

/-- Lower bound `2 ≤ g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2` for `g ∈ SL(2, ℝ)`. -/
theorem sum_sq_ge_two_of_sl2 (g : SL(2, ℝ)) :
    2 ≤ g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2 := by
  have hdet := g.fin_two_mul_sub_mul_eq_one
  nlinarith [sq_nonneg (g 0 0 - g 1 1), sq_nonneg (g 0 1 + g 1 0)]

/-- Positivity of `sin (c * π)` on `(0, 1)`. -/
theorem sin_mul_pi_pos_of_mem_Ioo {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.sin (c * Real.pi) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos hc.1 Real.pi_pos) (mul_lt_of_lt_one_left Real.pi_pos hc.2)

private lemma abs_mul_pi_mem_Icc {c : ℝ} (hc : c ∈ Set.Ioo (-1 : ℝ) 1) :
    |c| * Real.pi ∈ Set.Icc (0 : ℝ) Real.pi := by
  have habs : |c| < 1 := abs_lt.mpr hc
  exact ⟨mul_nonneg (abs_nonneg c) Real.pi_pos.le, mul_le_of_le_one_left Real.pi_pos.le habs.le⟩

/-- Equal cosines `cos (a * π) = cos (b * π)` for `a, b ∈ (-1, 1)` imply `|a| = |b|`. -/
theorem abs_eq_abs_of_cos_mul_pi_eq {a b : ℝ}
    (ha : a ∈ Set.Ioo (-1 : ℝ) 1) (hb : b ∈ Set.Ioo (-1 : ℝ) 1)
    (h : Real.cos (a * Real.pi) = Real.cos (b * Real.pi)) : |a| = |b| := by
  have hcos : Real.cos (|a| * Real.pi) = Real.cos (|b| * Real.pi) := by
    rw [← abs_of_pos Real.pi_pos, ← abs_mul, ← abs_mul, Real.cos_abs, Real.cos_abs, h]
  exact mul_right_cancel₀ Real.pi_pos.ne'
    (Real.strictAntiOn_cos.injOn (abs_mul_pi_mem_Icc ha) (abs_mul_pi_mem_Icc hb) hcos)

/-- Antitonicity converse for `x ↦ cos (x * π)` on `[0, 1]`. -/
theorem cos_mul_pi_le_imp_le {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (h : Real.cos (y * Real.pi) ≤ Real.cos (x * Real.pi)) : x ≤ y := by
  by_contra hlt
  have hgt : y * Real.pi < x * Real.pi := mul_lt_mul_of_pos_right (not_le.mp hlt) Real.pi_pos
  have h1 : y * Real.pi ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨mul_nonneg hy.1 Real.pi_pos.le, mul_le_of_le_one_left Real.pi_pos.le hy.2⟩
  have h2 : x * Real.pi ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨mul_nonneg hx.1 Real.pi_pos.le, mul_le_of_le_one_left Real.pi_pos.le hx.2⟩
  exact (Real.strictAntiOn_cos h1 h2 hgt).not_ge h

/-- Antitonicity of `x ↦ cos (x * π)` on `[0, 1]`. -/
theorem le_imp_cos_mul_pi_le {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (h : x ≤ y) :
    Real.cos (y * Real.pi) ≤ Real.cos (x * Real.pi) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · have h1 : x * Real.pi ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨mul_nonneg hx.1 Real.pi_pos.le, mul_le_of_le_one_left Real.pi_pos.le hx.2⟩
    have h2 : y * Real.pi ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨mul_nonneg hy.1 Real.pi_pos.le, mul_le_of_le_one_left Real.pi_pos.le hy.2⟩
    exact (Real.strictAntiOn_cos h1 h2 (mul_lt_mul_of_pos_right hlt Real.pi_pos)).le

/-- Two rotations `rotation (-c * π)` and `rotation (-d * π)` with `c, d ∈ (-1, 1)` are conjugate
in `SL(2, ℝ)` if and only if `c = d`. -/
theorem isConj_rotation_iff_of_mem_Ioo {c d : ℝ}
    (hc : c ∈ Set.Ioo (-1 : ℝ) 1) (hd : d ∈ Set.Ioo (-1 : ℝ) 1) :
    IsConj (rotation (-c * Real.pi)) (rotation (-d * Real.pi)) ↔ c = d := by
  refine ⟨fun hconj ↦ ?_, fun h ↦ h ▸ IsConj.refl _⟩
  rw [isConj_iff] at hconj
  obtain ⟨g, hg⟩ := hconj
  have htr : Real.cos (c * Real.pi) = Real.cos (d * Real.pi) := by
    have h1 := congrArg (fun M : SL(2, ℝ) ↦ (M : Matrix (Fin 2) (Fin 2) ℝ).trace) hg
    rw [trace_conj_sl2, trace_rotation_neg_mul_pi, trace_rotation_neg_mul_pi] at h1
    linarith
  rcases abs_eq_abs.mp (abs_eq_abs_of_cos_mul_pi_eq hc hd htr) with hcd | rfl
  · exact hcd
  · by_cases hd0 : d = 0
    · simp [hd0]
    · have hentry := entry_sub_entry_conj_rotation g (-d)
      rw [hg, coe_rotation] at hentry
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.sin_neg, neg_mul, neg_neg] at hentry
      have hzero : (2 + (g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2)) *
          Real.sin (d * Real.pi) = 0 := by linarith
      have hpos : 0 < 2 + (g 0 0 ^ 2 + g 0 1 ^ 2 + g 1 0 ^ 2 + g 1 1 ^ 2) := by
        linarith [sum_sq_ge_two_of_sl2 g]
      have hsin0 : Real.sin (d * Real.pi) = 0 := (mul_eq_zero.mp hzero).resolve_left hpos.ne'
      have hsin_abs : Real.sin (|d| * Real.pi) = 0 := by
        rcases le_or_gt 0 d with h0 | h0
        · rwa [abs_of_nonneg h0]
        · rwa [abs_of_neg h0, neg_mul, Real.sin_neg, neg_eq_zero]
      exact absurd hsin_abs (sin_mul_pi_pos_of_mem_Ioo ⟨abs_pos.mpr hd0, abs_lt.mpr hd⟩).ne'

/-- Every element of `SL(2, ℝ)` with `|trace A| < 2` fixes a point of `ℍ`. -/
theorem exists_smul_eq_self_of_abs_trace_lt_two {A : SL(2, ℝ)}
    (hA : |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2) :
    ∃ z : UpperHalfPlane, A • z = z := by
  have hEllMat : (A : Matrix (Fin 2) (Fin 2) ℝ).IsElliptic :=
    (Matrix.isElliptic_iff_abs_trace_lt_two A.det_coe).mpr hA
  have hEll : (mapGL ℝ A).IsElliptic := by
    rw [Matrix.GeneralLinearGroup.IsElliptic, mapGL_coe_matrix]
    simpa [Matrix.map_id'] using hEllMat
  refine ⟨UpperHalfPlane.fixedPt (mapGL ℝ A) hEll, ?_⟩
  rw [MulAction.compHom_smul_def]
  exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt (by simp) hEll).mpr rfl

/-- Every `A ∈ SL(2, ℝ)` with `|trace A| < 2` is conjugate in `SL(2, ℝ)` to `rotation (-c * π)`
for a unique `c ∈ (-1, 1) \ {0}`. -/
theorem existsUnique_isConj_rotation_of_abs_trace_lt_two {A : SL(2, ℝ)}
    (hA : |(A : Matrix (Fin 2) (Fin 2) ℝ).trace| < 2) :
    ∃! c : ℝ, c ∈ Set.Ioo (-1 : ℝ) 1 ∧ c ≠ 0 ∧ IsConj A (rotation (-c * Real.pi)) := by
  obtain ⟨z, hz⟩ := exists_smul_eq_self_of_abs_trace_lt_two hA
  let g : SL(2, ℝ) := z.toSL2R
  let K : SL(2, ℝ) := g⁻¹ * A * g
  have hKI : K • UpperHalfPlane.I = UpperHalfPlane.I := by
    dsimp only [K]
    rw [mul_smul, mul_smul, UpperHalfPlane.toSL2R_smul_I, hz]
    exact inv_smul_eq_iff.mpr (UpperHalfPlane.toSL2R_smul_I z).symm
  obtain ⟨h11, h10⟩ := (smul_I_eq_I_iff K).mp hKI
  have hsq : K 0 0 ^ 2 + K 0 1 ^ 2 = 1 := sq_add_sq_eq_one_of_smul_I_eq_I hKI
  let w : ℂ := K 0 0 - K 1 0 * Complex.I
  have hw_re : w.re = K 0 0 := by simp [w]
  have hw_im : w.im = K 0 1 := by simp [w, h10]
  have hnorm : ‖w‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, hw_re, hw_im, hsq, Real.sqrt_one]
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hnorm
  have hcos : Real.cos w.arg = K 0 0 := by rw [Complex.cos_arg hw0, hnorm, div_one, hw_re]
  have hsin : Real.sin w.arg = K 0 1 := by rw [Complex.sin_arg, hnorm, div_one, hw_im]
  have hKrot : K = rotation w.arg := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j; fin_cases i <;> fin_cases j <;> simp [coe_rotation, hcos, hsin, h11, h10]
  have htrK : (K : Matrix (Fin 2) (Fin 2) ℝ).trace = (A : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    have hK' : g * K * g⁻¹ = A := by dsimp only [K]; group
    rw [← hK', trace_conj_sl2]
  have hcos_abs : |Real.cos w.arg| < 1 := by
    have htr_rot : (K : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 * Real.cos w.arg := by
      rw [hKrot, coe_rotation, Matrix.trace_fin_two_of]; ring
    rw [htrK] at htr_rot
    have h2 : |2 * Real.cos w.arg| < 2 := by rw [← htr_rot]; exact hA
    rw [abs_mul, abs_two] at h2; linarith
  have hw_mem := Complex.arg_mem_Ioc w
  have hw_ne_pi : w.arg ≠ Real.pi := fun hpi ↦ by
    rw [hpi, Real.cos_pi, abs_neg, abs_one] at hcos_abs; exact lt_irrefl 1 hcos_abs
  have hw_ne_zero : w.arg ≠ 0 := fun h0 ↦ by
    rw [h0, Real.cos_zero, abs_one] at hcos_abs; exact lt_irrefl 1 hcos_abs
  let c : ℝ := -w.arg / Real.pi
  have hc_mem : c ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨(lt_div_iff₀ Real.pi_pos).mpr (by linarith [lt_of_le_of_ne hw_mem.2 hw_ne_pi]),
     (div_lt_iff₀ Real.pi_pos).mpr (by linarith [hw_mem.1])⟩
  have hc_mul : -c * Real.pi = w.arg := by dsimp only [c]; field_simp
  have hAK : IsConj A (rotation (-c * Real.pi)) := by
    rw [isConj_iff]; refine ⟨g⁻¹, ?_⟩; rw [hc_mul, ← hKrot]; simp [K, mul_assoc]
  refine ⟨c, ⟨hc_mem, by simp [c, hw_ne_zero], hAK⟩, fun d ⟨hd_mem, _, hd_conj⟩ ↦ ?_⟩
  exact (isConj_rotation_iff_of_mem_Ioo hd_mem hc_mem).mp (hd_conj.symm.trans hAK)

private lemma diag_mul_eq_of_eigenvectors {N : Matrix (Fin 2) (Fin 2) ℝ} {lam1 lam2 : ℝ}
    {v₁ v₂ : Fin 2 → ℝ} (hv₁ : N.mulVec v₁ = lam1 • v₁) (hv₂ : N.mulVec v₂ = lam2 • v₂) :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![v₁ 0, v₂ 0; v₁ 1, v₂ 1]
    N * Q = Q * !![lam1, 0; 0, lam2] := by
  intro Q
  ext i j
  fin_cases i <;> fin_cases j
  · have h := congrFun hv₁ 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h
    simpa [Q, Matrix.mul_apply, mul_comm lam1] using h
  · have h := congrFun hv₂ 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h
    simpa [Q, Matrix.mul_apply, mul_comm lam2] using h
  · have h := congrFun hv₁ 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h
    simpa [Q, Matrix.mul_apply, mul_comm lam1] using h
  · have h := congrFun hv₂ 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at h
    simpa [Q, Matrix.mul_apply, mul_comm lam2] using h

private lemma exists_eigenvector_fin_two {N : Matrix (Fin 2) (Fin 2) ℝ} (hdet : N.det = 1)
    {t lam : ℝ} (htr : N.trace = t) (hlam : lam ^ 2 - t * lam + 1 = 0) (htlam : 2 * lam - t ≠ 0) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ N.mulVec v = lam • v := by
  have htr' : N 0 0 + N 1 1 = t := by simpa [Matrix.trace_fin_two] using htr
  have hdet' : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  have hquad : (N 0 0 - lam) * (N 1 1 - lam) - N 0 1 * N 1 0 = 0 := by
    linear_combination hdet' - lam * htr' + hlam
  by_cases hcond : N 0 1 ≠ 0 ∨ N 0 0 - lam ≠ 0
  · refine ⟨![-(N 0 1), N 0 0 - lam], ?_, ?_⟩
    · intro hv0
      rcases hcond with hb | ha
      · exact hb (by simpa using congrFun hv0 0)
      · exact ha (by simpa using congrFun hv0 1)
    · ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct]; ring
      · simp [Matrix.mulVec, dotProduct]; linear_combination hquad
  · have hb0 : N 0 1 = 0 := not_not.mp fun hb ↦ hcond (Or.inl hb)
    have ha0 : N 0 0 - lam = 0 := not_not.mp fun ha ↦ hcond (Or.inr ha)
    have he_ne : N 1 1 - lam ≠ 0 := fun he0 ↦ htlam (by linear_combination htr' - ha0 - he0)
    refine ⟨![N 1 1 - lam, -(N 1 0)], fun hv0 ↦ he_ne (by simpa using congrFun hv0 0), ?_⟩
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct]; linear_combination (N 1 1 - lam) * ha0 - N 1 0 * hb0
    · simp [Matrix.mulVec, dotProduct]; ring

private noncomputable def diagHyp {t : ℝ} (ht : 2 < t) : SL(2, ℝ) :=
  ⟨!![(t + Real.sqrt (t ^ 2 - 4)) / 2, 0; 0, (t - Real.sqrt (t ^ 2 - 4)) / 2], by
    have hd2 : Real.sqrt (t ^ 2 - 4) ^ 2 = t ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero]
    linear_combination -hd2 / 4⟩

private lemma isConj_diagHyp {N : SL(2, ℝ)} {t : ℝ} (ht : 2 < t)
    (htr : (N : Matrix (Fin 2) (Fin 2) ℝ).trace = t) : IsConj N (diagHyp ht) := by
  let d := Real.sqrt (t ^ 2 - 4)
  let lam1 := (t + d) / 2
  let lam2 := (t - d) / 2
  have hd : 0 < d := Real.sqrt_pos.mpr (by nlinarith)
  have hd2 : d ^ 2 = t ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  obtain ⟨v₁, hv₁_ne, hv₁⟩ := exists_eigenvector_fin_two N.det_coe htr
    (show lam1 ^ 2 - t * lam1 + 1 = 0 by dsimp only [lam1]; linear_combination hd2 / 4)
    (show 2 * lam1 - t ≠ 0 by dsimp only [lam1]; linarith)
  obtain ⟨v₂, hv₂_ne, hv₂⟩ := exists_eigenvector_fin_two N.det_coe htr
    (show lam2 ^ 2 - t * lam2 + 1 = 0 by dsimp only [lam2]; linear_combination hd2 / 4)
    (show 2 * lam2 - t ≠ 0 by dsimp only [lam2]; linarith)
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![v₁ 0, v₂ 0; v₁ 1, v₂ 1]
  have hQ_det : Q.det ≠ 0 := by
    intro hdet0
    rw [Matrix.det_fin_two_of] at hdet0
    have hcomb : ∀ k : Fin 2, v₂ k • v₁ - v₁ k • v₂ = 0 := fun k ↦ by
      ext i; fin_cases k <;> fin_cases i <;> simp <;> linarith
    refine hv₂_ne (funext fun k ↦ ?_)
    have h1 := congrArg (N : Matrix (Fin 2) (Fin 2) ℝ).mulVec (hcomb k)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hv₁, hv₂,
      Matrix.mulVec_zero] at h1
    have h2 := congrArg (lam2 • ·) (hcomb k); rw [smul_sub, smul_zero] at h2
    have h3 : (v₂ k * (lam1 - lam2)) • v₁ = 0 := by
      have hsub : v₂ k • (lam1 • v₁) - v₁ k • (lam2 • v₂) -
          (lam2 • (v₂ k • v₁) - lam2 • (v₁ k • v₂)) = (v₂ k * (lam1 - lam2)) • v₁ := by
        ext i; simp [smul_eq_mul]; ring
      rw [← hsub, h1, h2, sub_zero]
    exact (mul_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hv₁_ne)).resolve_right
      (by dsimp only [lam1, lam2]; linarith)
  have hNQ : (N : Matrix (Fin 2) (Fin 2) ℝ) * Q = Q * !![lam1, 0; 0, lam2] :=
    diag_mul_eq_of_eigenvectors hv₁ hv₂
  let P₀ : Matrix (Fin 2) (Fin 2) ℝ := if 0 < Q.det then Q else Q * !![-1, 0; 0, 1]
  have hP₀_pos : 0 < P₀.det := by
    dsimp only [P₀]; split_ifs with hpos
    · exact hpos
    · have hneg1 : (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by
        norm_num [Matrix.det_fin_two_of]
      rw [Matrix.det_mul, hneg1, mul_neg_one]; linarith [lt_of_le_of_ne (le_of_not_gt hpos) hQ_det]
  have hNP₀ : (N : Matrix (Fin 2) (Fin 2) ℝ) * P₀ = P₀ * !![lam1, 0; 0, lam2] := by
    dsimp only [P₀]; split_ifs with hpos
    · exact hNQ
    · have hcomm : (!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![lam1, 0; 0, lam2] =
          !![lam1, 0; 0, lam2] * !![-1, 0; 0, 1] := by ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [← Matrix.mul_assoc, hNQ, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc]
  let P : SL(2, ℝ) := ⟨(Real.sqrt P₀.det)⁻¹ • P₀, by
    rw [Matrix.det_smul, Fintype.card_fin, inv_pow, Real.sq_sqrt hP₀_pos.le]
    exact inv_mul_cancel₀ hP₀_pos.ne'⟩
  rw [isConj_iff]; refine ⟨P⁻¹, Subtype.ext ?_⟩
  rw [inv_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
  change ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * (N : Matrix (Fin 2) (Fin 2) ℝ) *
      (P : Matrix (Fin 2) (Fin 2) ℝ) = !![lam1, 0; 0, lam2]
  have hNP : (N : Matrix (Fin 2) (Fin 2) ℝ) * (P : Matrix (Fin 2) (Fin 2) ℝ) =
      (P : Matrix (Fin 2) (Fin 2) ℝ) * !![lam1, 0; 0, lam2] := by
    change (N : Matrix (Fin 2) (Fin 2) ℝ) * ((Real.sqrt P₀.det)⁻¹ • P₀) =
      ((Real.sqrt P₀.det)⁻¹ • P₀) * !![lam1, 0; 0, lam2]
    rw [Matrix.mul_smul, Matrix.smul_mul, hNP₀]
  have hmul : ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
      (P : Matrix (Fin 2) (Fin 2) ℝ) = 1 := Subtype.ext_iff.mp (inv_mul_cancel P)
  rw [Matrix.mul_assoc, hNP, ← Matrix.mul_assoc, hmul, Matrix.one_mul]

/-- Two matrices in `SL(2, ℝ)` with equal trace strictly greater than `2` are conjugate in
`SL(2, ℝ)`. -/
theorem isConj_of_trace_eq_of_two_lt_trace {M N : SL(2, ℝ)}
    (hM : 2 < (M : Matrix (Fin 2) (Fin 2) ℝ).trace)
    (hMN : (M : Matrix (Fin 2) (Fin 2) ℝ).trace = (N : Matrix (Fin 2) (Fin 2) ℝ).trace) :
    IsConj M N :=
  (isConj_diagHyp hM rfl).trans (isConj_diagHyp hM hMN.symm).symm

end Papers.arxiv_2505_06130
