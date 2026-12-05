module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Morbello, "Moduli space of
   connections on rational irregular curves", arXiv:2511.04561,
   https://arxiv.org/abs/2511.04561. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2511.04561/README.md.
-/

public import Papers.arxiv_2511_04561.ConnectionFuchs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.Tactic.LinearCombination

/-!
# Reduction to `O(-1) ⊕ O` for Irreducible Connections (`Proposition 1.13`, `\label{corO1}`)

Formalization of Proposition 1.13 (`\label{corO1}`, lines 539–544) of Mattia Morbello's paper
`arXiv:2511.04561` under standard Lean axioms: every irreducible rank-2 meromorphic connection
`(E, D, ∇)` on `ℙ¹_ℂ` with `deg D = 4` is meromorphically gauge equivalent (preserving the polar
divisor `D`) to a connection on `splitBundle (-1) 0` (`O(-1) ⊕ O`).
-/

public section

open Complex Filter Function Matrix OnePoint Polynomial Set Topology
open scoped Manifold MatrixGroups

namespace Papers.arxiv_2511_04561

section Prop113

private theorem exists_gl2_upper_zero (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ A : GL (Fin 2) ℂ,
      (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * M *
        (A : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = 0 := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq
    ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 * M 1 0) (by norm_num : 0 < 2)
  let lam : ℂ := (M 0 0 + M 1 1 + δ) / 2
  let N : Matrix (Fin 2) (Fin 2) ℂ := M - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hdetN : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 0 := by
    simp only [N, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.isValue,
      ↓reduceIte, mul_one, Fin.reduceEq, mul_zero, sub_zero, lam]
    linear_combination hδ / 4
  have hex_vec : ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ N *ᵥ w = 0 := by
    by_cases h0 : N 0 0 ≠ 0 ∨ N 0 1 ≠ 0
    · refine ⟨![-N 0 1, N 0 0], fun h ↦ ?_, ?_⟩
      · rcases h0 with h00 | h01
        · exact h00 (by simpa using congrFun h 1)
        · exact h01 (neg_eq_zero.mp (by simpa using congrFun h 0))
      · ext i; fin_cases i <;>
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, Pi.zero_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one]
        · ring
        · linear_combination hdetN
    · push Not at h0
      by_cases h1 : N 1 0 ≠ 0 ∨ N 1 1 ≠ 0
      · refine ⟨![-N 1 1, N 1 0], fun h ↦ ?_, ?_⟩
        · rcases h1 with h10 | h11
          · exact h10 (by simpa using congrFun h 1)
          · exact h11 (neg_eq_zero.mp (by simpa using congrFun h 0))
        · ext i; fin_cases i <;>
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Pi.zero_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one]
          · rw [h0.1, h0.2]; ring
          · ring
      · push Not at h1
        refine ⟨![1, 0], fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
        ext i; fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2, h1.1, h1.2]
  obtain ⟨w, hw0, hNw⟩ := hex_vec
  obtain ⟨A, hA01, hA11⟩ := exists_gl2_col1 w hw0
  refine ⟨A, ?_⟩
  have hMw : M *ᵥ w = lam • w := by
    ext i
    have h0 := congrFun hNw i
    simp only [N, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
    simp only [Pi.smul_apply, smul_eq_mul]; linear_combination h0
  have hcol : (M * (A : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = lam * (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ∧
      (M * (A : Matrix (Fin 2) (Fin 2) ℂ)) 1 1 = lam * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
    constructor
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA01, hA11] using
        congrFun hMw 0
    · simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA01, hA11] using
        congrFun hMw 1
  have hAiA : (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) *
      (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 +
      (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) *
      (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
    have h : (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
        (A : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h01 := congrFun (congrFun h 0) 1
    simpa only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] using h01
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two, hcol.1, hcol.2]
  linear_combination lam * hAiA

private theorem gl2_inv_mul_01 (A : GL (Fin 2) ℂ) :
    (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) *
        (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 +
      (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) *
        (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 0 := by
  have h : (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
      (A : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h01 := congrFun (congrFun h 0) 1
  simpa only [Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] using h01

private theorem gaugeTransform_liftGLC_eq (A : GL (Fin 2) ℂ)
    (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) :
    gaugeTransform (liftGLC A) Ω =
      (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).map RatFunc.C) * Ω *
        ((A : Matrix (Fin 2) (Fin 2) ℂ).map RatFunc.C) := by
  rw [gaugeTransform_def, liftGLC_val, liftGLC_inv_val, ratFuncMatrixDeriv_C,
    Matrix.mul_zero, add_zero]

private theorem isRegularOnOverlap_mul_liftGLC_right {g : GL (Fin 2) (RatFunc ℂ)}
    (A : GL (Fin 2) ℂ)
    (hg : ∀ i j, IsRegularOnOverlap ((g : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) :
    ∀ i j, IsRegularOnOverlap
      (((g * liftGLC A : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
  intro i j
  rw [Units.val_mul, liftGLC_val]
  exact isRegularOnOverlap_of_mul_const_right hg i j

private theorem isRegularOnOverlap_mul_liftGLC_inv_left (A : GL (Fin 2) ℂ)
    {g : GL (Fin 2) (RatFunc ℂ)}
    (hg : ∀ i j, IsRegularOnOverlap ((g : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j)) :
    ∀ i j, IsRegularOnOverlap
      ((((liftGLC A)⁻¹ * g : GL (Fin 2) (RatFunc ℂ)) :
        Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
  intro i j
  rw [Units.val_mul, liftGLC_inv_val]
  exact isRegularOnOverlap_of_mul_const_left hg i j

private theorem det_liftGLC (A : GL (Fin 2) ℂ) :
    ((liftGLC A : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det =
      RatFunc.C (A : Matrix (Fin 2) (Fin 2) ℂ).det := by
  rw [liftGLC_val, Matrix.det_fin_two, Matrix.det_fin_two]; simp

private theorem det_liftGLC_inv (A : GL (Fin 2) ℂ) :
    (((liftGLC A)⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det =
      RatFunc.C ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det := by
  rw [liftGLC_inv_val, Matrix.det_fin_two, Matrix.det_fin_two]; simp

private theorem det_elmPlusMatrix (a : ℂ) :
    ((elmPlusMatrix a : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det =
      RatFunc.X - RatFunc.C a := by
  rw [elmPlusMatrix_val, Matrix.det_fin_two]; simp

private theorem exists_finite_elmPlus_gauge (C : Rank2MeromorphicConnection) (a : ℂ)
    (hp : 1 ≤ C.divisor (a : OnePoint ℂ)) :
    ∃ A : GL (Fin 2) ℂ,
      ∀ (z : ℂ) (i j : Fin 2),
        (-(C.divisor (z : OnePoint ℂ) : ℤ) : WithTop ℤ) ≤
          (ratFuncOneForm ((gaugeTransform (liftGLC A * elmPlusMatrix a) C.omega0) i j)).order
            (z : OnePoint ℂ) := by
  set n := C.divisor (a : OnePoint ℂ)
  let L : Matrix (Fin 2) (Fin 2) ℂ := connLaurentCoeffAt C.omega0 a n
  obtain ⟨A, hA01⟩ := exists_gl2_upper_zero L
  refine ⟨A, ?_⟩
  let M0 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := gaugeTransform (liftGLC A) C.omega0
  have hM0_eq := gaugeTransform_liftGLC_eq A C.omega0
  have hM0_pole : ∀ (z : ℂ) (i j : Fin 2),
      (-(C.divisor (z : OnePoint ℂ) : ℤ) : WithTop ℤ) ≤
        (ratFuncOneForm (M0 i j)).order (z : OnePoint ℂ) := fun z i j ↦ by
    dsimp only [M0]; rw [hM0_eq]
    simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two, add_mul]
    refine ratFuncOneForm_order_add_ge ?_ ?_ <;>
    · refine ratFuncOneForm_order_add_ge ?_ ?_ <;>
      · rw [mul_comm (_ * _)]
        exact ratFuncOneForm_order_C_mul_ge _ (ratFuncOneForm_order_C_mul_ge _
          (C.pole_bound_finite z _ _))
  have hM0_res01 : (ratFuncOneForm ((RatFunc.X - RatFunc.C a) ^ (n - 1) * M0 0 1)).residue
      (a : OnePoint ℂ) = 0 := by
    have hlin : connLaurentCoeffAt M0 a n =
        ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * L *
          (A : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      rw [connLaurentCoeffAt_def, connResAt_apply, Matrix.smul_apply, smul_eq_mul]
      dsimp only [M0]; rw [hM0_eq]
      simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two, mul_add, add_mul]
      have hres_C : ∀ (c₁ c₂ : ℂ) (r : RatFunc ℂ),
          (ratFuncOneForm ((RatFunc.X - RatFunc.C a) ^ (n - 1) *
            (RatFunc.C c₁ * r * RatFunc.C c₂))).residue (a : OnePoint ℂ) =
            c₁ * (ratFuncOneForm ((RatFunc.X - RatFunc.C a) ^ (n - 1) * r)).residue
              (a : OnePoint ℂ) * c₂ := fun c₁ c₂ r ↦ by
        have heq : (RatFunc.X - RatFunc.C a) ^ (n - 1) * (RatFunc.C c₁ * r * RatFunc.C c₂) =
            RatFunc.C (c₁ * c₂) * ((RatFunc.X - RatFunc.C a) ^ (n - 1) * r) := by
          rw [map_mul]; ring
        rw [heq, TauCeti.RiemannSurface.OneForm.residue_def,
          TauCeti.RiemannSurface.OneForm.residue_def, OnePoint.chartAt_coe,
          OnePoint.affineChart_coe]
        have hev : (ratFuncOneForm (RatFunc.C (c₁ * c₂) *
            ((RatFunc.X - RatFunc.C a) ^ (n - 1) * r))).coeff OnePoint.affineChart =ᶠ[𝓝[≠] a]
            fun w ↦ (c₁ * c₂) * (ratFuncOneForm ((RatFunc.X - RatFunc.C a) ^ (n - 1) * r)).coeff
              OnePoint.affineChart w := by
          filter_upwards [ratFuncOneForm_coeff_affine_eventuallyEq _ a,
            ratFuncOneForm_coeff_affine_eventuallyEq _ a,
            eventually_denom_ne_zero ((RatFunc.X - RatFunc.C a) ^ (n - 1) * r) a] with w h1 h2 hd
          rw [h1, h2, eval_mul_of_isRegAt (isRegAt_const w _) ((isRegAt_def w _).mpr hd), eval_C]
        rw [TauCeti.Contour.residue_congr_nhdsNE hev, TauCeti.Contour.residue_const_mul]; ring
      repeat rw [ratFuncOneForm_residue_add]
      simp only [hres_C, L, connLaurentCoeffAt_def, connResAt_apply, Matrix.smul_apply, smul_eq_mul]
    have h01 := congrFun (congrFun hlin 0) 1
    rw [hA01] at h01
    simpa [connLaurentCoeffAt_def, connResAt_apply] using h01
  have hM0_01_ord : (-((n - 1 : ℕ) : ℤ) : WithTop ℤ) ≤
      (ratFuncOneForm (M0 0 1)).order (a : OnePoint ℂ) :=
    order_le_succ_of_leading_residue_zero hp (hM0_pole a 0 1) hM0_res01
  let Ω0' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
    gaugeTransform (liftGLC A * elmPlusMatrix a) C.omega0
  have hΩ0'_eq : Ω0' = gaugeTransform (elmPlusMatrix a) M0 := by
    dsimp only [Ω0', M0]; rw [← gaugeTransform_mul]
  have hcomp : Ω0' 0 0 = M0 0 0 + (RatFunc.X - RatFunc.C a)⁻¹ ∧
      Ω0' 0 1 = (RatFunc.X - RatFunc.C a)⁻¹ * M0 0 1 ∧
      Ω0' 1 0 = (RatFunc.X - RatFunc.C a) * M0 1 0 ∧
      Ω0' 1 1 = M0 1 1 := by
    rw [hΩ0'_eq, gaugeTransform_def, elmPlusMatrix_val, elmPlusMatrix_inv_val]
    have hxa := ratFunc_X_sub_C_ne_zero a
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, ratFuncMatrixDeriv_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, ratFuncDeriv_sub, ratFuncDeriv_X, ratFuncDeriv_C,
        ratFuncDeriv_zero, ratFuncDeriv_one, mul_zero, zero_mul, add_zero, zero_add,
        mul_one, one_mul, sub_zero]
    · field_simp [hxa]
    · ring
  intro z i j; change _ ≤ (ratFuncOneForm (Ω0' i j)).order _
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one]
  · rw [hcomp.1]
    refine ratFuncOneForm_order_add_ge (hM0_pole z 0 0) ?_
    rw [ratFuncOneForm_order_inv_X_sub_finite]
    split_ifs with hza
    · subst hza
      have hp' : (1 : ℤ) ≤ (C.divisor (z : OnePoint ℂ) : ℤ) := Nat.one_le_cast.mpr hp
      exact WithTop.coe_le_coe.mpr (by change -(C.divisor (z : OnePoint ℂ) : ℤ) ≤ -1; omega)
    · exact WithTop.coe_le_coe.mpr (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _))
  · rw [hcomp.2.1, ← _root_.zpow_neg_one, ratFuncOneForm_order_mul_X_sub_finite]
    split_ifs with hza
    · subst hza
      calc (-(C.divisor (z : OnePoint ℂ) : ℤ) : WithTop ℤ)
          = ((-1 : ℤ) : WithTop ℤ) + (((-((n - 1 : ℕ) : ℤ) : ℤ)) : WithTop ℤ) := by
            change ((-(C.divisor (z : OnePoint ℂ) : ℤ) : ℤ) : WithTop ℤ) =
              ((-1 : ℤ) : WithTop ℤ) + (((-((n - 1 : ℕ) : ℤ) : ℤ)) : WithTop ℤ)
            rw [← WithTop.coe_add]; congr 1; omega
        _ ≤ ((-1 : ℤ) : WithTop ℤ) + (ratFuncOneForm (M0 0 1)).order (z : OnePoint ℂ) :=
            add_le_add_right hM0_01_ord _
    · simpa using hM0_pole z 0 1
  · rw [hcomp.2.2.1, ← zpow_one (RatFunc.X - RatFunc.C a),
      ratFuncOneForm_order_mul_X_sub_finite]
    split_ifs with hza
    · subst hza
      refine le_trans ?_ (add_le_add_right (hM0_pole z 1 0) 1)
      change ((-(C.divisor (z : OnePoint ℂ) : ℤ) : ℤ) : WithTop ℤ) ≤
        ((1 : ℤ) : WithTop ℤ) + ((-(C.divisor (z : OnePoint ℂ) : ℤ) : ℤ) : WithTop ℤ)
      rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
    · simpa using hM0_pole z 1 0
  · rw [hcomp.2.2.2]; exact hM0_pole z 1 1

private theorem exists_conn_parity_flip_zero (C : Rank2MeromorphicConnection)
    (hp : 1 ≤ C.divisor ((0 : ℂ) : OnePoint ℂ)) :
    ∃ C' : Rank2MeromorphicConnection,
      MeromorphicGaugeEquivConn C C' ∧ C'.divisor = C.divisor ∧
      (C'.bundle.degree = C.bundle.degree - 1 ∨ C'.bundle.degree = C.bundle.degree + 1) := by
  obtain ⟨A, hΩ0'_pole⟩ := exists_finite_elmPlus_gauge C 0 hp
  let G0 : GL (Fin 2) (RatFunc ℂ) := liftGLC A * elmPlusMatrix 0
  let Ω0' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := gaugeTransform G0 C.omega0
  let g' : GL (Fin 2) (RatFunc ℂ) := C.bundle.cocycle * G0
  have hg'_mem : ∀ i j, IsRegularOnOverlap ((g' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
    have hEA := isRegularOnOverlap_mul_liftGLC_right A C.bundle.cocycle_mem
    intro i j
    have hg'eq : g' = (C.bundle.cocycle * liftGLC A) * elmPlusMatrix 0 := by
      dsimp only [g', G0]; group
    rw [hg'eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, elmPlusMatrix_val]
    fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one]
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_zero, sub_zero, mul_zero, add_zero]
      exact isRegularOnOverlap_mul (hEA i 0) isRegularOnOverlap_X
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, zero_add, mul_one]
      exact hEA i 1
  have hg'i_mem : ∀ i j, IsRegularOnOverlap
      (((g'⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
    have hg'i : g'⁻¹ = (elmPlusMatrix 0)⁻¹ * ((liftGLC A)⁻¹ * C.bundle.cocycle⁻¹) := by
      dsimp only [g', G0]; group
    have hAEi := isRegularOnOverlap_mul_liftGLC_inv_left A C.bundle.inv_mem
    intro i j
    rw [hg'i, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, elmPlusMatrix_inv_val]
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one]
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_zero, sub_zero, zero_mul, add_zero]
      exact isRegularOnOverlap_mul isRegularOnOverlap_X_inv (hAEi 0 j)
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, zero_add, one_mul]
      exact hAEi 1 j
  let E' : Rank2BundleP1 := ⟨g', hg'_mem, hg'i_mem⟩
  let C' : Rank2MeromorphicConnection :=
    { bundle := E'
      divisor := C.divisor
      omega0 := Ω0'
      omegaInf := C.omegaInf
      compat := by dsimp only [Ω0', E', g']; rw [C.compat, ← gaugeTransform_mul]
      pole_bound_finite := hΩ0'_pole
      pole_bound_infty := C.pole_bound_infty }
  refine ⟨C', (meromorphicGaugeEquivConn_def C C').mpr
    ⟨G0⁻¹, 1, by dsimp only [C', E', g']; group,
      gaugeTransform_inv_eq rfl, by simp [C']⟩, rfl, Or.inl ?_⟩
  rw [Rank2BundleP1.degree_def, Rank2BundleP1.degree_def]
  have hdet : (g' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det =
      (C.bundle.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det *
        RatFunc.C (A : Matrix (Fin 2) (Fin 2) ℂ).det * (RatFunc.X : RatFunc ℂ) := by
    simp only [g', G0, Units.val_mul, Matrix.det_mul, det_liftGLC, det_elmPlusMatrix,
      map_zero, sub_zero]
    ring
  rw [show (C'.bundle.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det =
    (g' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det from rfl, hdet,
    RatFunc.intDegree_mul (mul_ne_zero C.bundle.cocycle.det_ne_zero
      (ratFunc_C_ne_zero A.det_ne_zero)) x_ne_zero,
    RatFunc.intDegree_mul C.bundle.cocycle.det_ne_zero (ratFunc_C_ne_zero A.det_ne_zero),
    RatFunc.intDegree_C, add_zero, RatFunc.intDegree_X]
  omega

private theorem exists_conn_parity_flip_ne_zero (C : Rank2MeromorphicConnection) (a : ℂ)
    (ha0 : a ≠ 0) (hp : 1 ≤ C.divisor (a : OnePoint ℂ)) :
    ∃ C' : Rank2MeromorphicConnection,
      MeromorphicGaugeEquivConn C C' ∧ C'.divisor = C.divisor ∧
      (C'.bundle.degree = C.bundle.degree - 1 ∨ C'.bundle.degree = C.bundle.degree + 1) := by
  obtain ⟨A, hΩ0'_pole⟩ := exists_finite_elmPlus_gauge C a hp
  let G0 : GL (Fin 2) (RatFunc ℂ) := liftGLC A * elmPlusMatrix a
  let Ω0' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := gaugeTransform G0 C.omega0
  let wA : Fin 2 → ℂ := fun i ↦ (A : Matrix (Fin 2) (Fin 2) ℂ) i 1
  have hwA : wA ≠ 0 := fun h0 ↦ A.det_ne_zero <| by
    rw [Matrix.det_fin_two]
    have h00 := congrFun h0 0; have h10 := congrFun h0 1
    simp only [wA, Pi.zero_apply] at h00 h10; rw [h00, h10]; ring
  let G0a : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ ((C.bundle.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j).eval
      (RingHom.id ℂ) a
  let G0ai : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ (((C.bundle.cocycle⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
      Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j).eval (RingHom.id ℂ) a
  have hreg : ∀ i j, IsRegAt a ((C.bundle.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) :=
    fun i j ↦ isRegAt_of_isRegularOnOverlap ha0 (C.bundle.cocycle_mem i j)
  have hregi : ∀ i j, IsRegAt a (((C.bundle.cocycle⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
      Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) :=
    fun i j ↦ isRegAt_of_isRegularOnOverlap ha0 (C.bundle.inv_mem i j)
  have hG0aiG0a : G0ai * G0a = 1 := by
    ext i j
    have h1 := congrArg (fun r : RatFunc ℂ ↦ r.eval (RingHom.id ℂ) a)
      (congrFun (congrFun (gl_inv_mul C.bundle.cocycle) i) j)
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h1 ⊢
    rw [eval_add_of_isRegAt (isRegAt_mul (hregi i 0) (hreg 0 j))
        (isRegAt_mul (hregi i 1) (hreg 1 j)),
      eval_mul_of_isRegAt (hregi i 0) (hreg 0 j),
      eval_mul_of_isRegAt (hregi i 1) (hreg 1 j)] at h1
    simp only [G0ai, G0a, Matrix.of_apply]
    rw [h1]
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, ← map_one RatFunc.C, eval_C]
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, ← map_zero RatFunc.C, eval_C]
  have hwB : G0a *ᵥ wA ≠ 0 := fun h0 ↦ hwA <| by
    have := congrArg (Matrix.mulVec G0ai) h0
    rw [Matrix.mulVec_mulVec, hG0aiG0a, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  obtain ⟨B, hB01, hB11⟩ := exists_gl2_col1 (G0a *ᵥ wA) hwB
  let M : GL (Fin 2) (RatFunc ℂ) := (liftGLC B)⁻¹ * C.bundle.cocycle * liftGLC A
  have hM01 : ((M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1).eval (RingHom.id ℂ) a = 0 := by
    have hmid : ∀ r s, IsRegAt a
        ((RatFunc.C (((B⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) r 0) *
            (C.bundle.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 s) +
          (RatFunc.C (((B⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) r 1) *
            (C.bundle.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 s)) := fun r s ↦
      isRegAt_add (isRegAt_mul (isRegAt_const _ _) (hreg 0 s))
        (isRegAt_mul (isRegAt_const _ _) (hreg 1 s))
    simp only [M, Units.val_mul, liftGLC_inv_val, liftGLC_val, Matrix.mul_apply, Matrix.map_apply,
      Fin.sum_univ_two]
    rw [eval_add_of_isRegAt (isRegAt_mul (hmid 0 0) (isRegAt_const _ _))
        (isRegAt_mul (hmid 0 1) (isRegAt_const _ _)),
      eval_mul_of_isRegAt (hmid 0 0) (isRegAt_const _ _),
      eval_mul_of_isRegAt (hmid 0 1) (isRegAt_const _ _),
      eval_add_of_isRegAt (isRegAt_mul (isRegAt_const _ _) (hreg 0 0))
        (isRegAt_mul (isRegAt_const _ _) (hreg 1 0)),
      eval_add_of_isRegAt (isRegAt_mul (isRegAt_const _ _) (hreg 0 1))
        (isRegAt_mul (isRegAt_const _ _) (hreg 1 1)),
      eval_mul_of_isRegAt (isRegAt_const _ _) (hreg 0 0),
      eval_mul_of_isRegAt (isRegAt_const _ _) (hreg 1 0),
      eval_mul_of_isRegAt (isRegAt_const _ _) (hreg 0 1),
      eval_mul_of_isRegAt (isRegAt_const _ _) (hreg 1 1)]
    simp only [eval_C]
    have h0 := hB01; have h1 := hB11
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, G0a, Matrix.of_apply, wA] at h0 h1
    linear_combination gl2_inv_mul_01 B -
      (((B⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * h0 -
      (((B⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) * h1
  have hMi01 : ((((M⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1)).eval
      (RingHom.id ℂ) a = 0 := by
    have hMi : M⁻¹ = (liftGLC A)⁻¹ * C.bundle.cocycle⁻¹ * liftGLC B := by dsimp only [M]; group
    rw [hMi]
    have hmid : ∀ r s, IsRegAt a
        ((RatFunc.C (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) r 0) *
            (((C.bundle.cocycle⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
              Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 s)) +
          (RatFunc.C (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) r 1) *
            (((C.bundle.cocycle⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
              Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 1 s))) := fun r s ↦
      isRegAt_add (isRegAt_mul (isRegAt_const _ _) (hregi 0 s))
        (isRegAt_mul (isRegAt_const _ _) (hregi 1 s))
    simp only [Units.val_mul, liftGLC_inv_val, liftGLC_val, Matrix.mul_apply, Matrix.map_apply,
      Fin.sum_univ_two]
    rw [eval_add_of_isRegAt (isRegAt_mul (hmid 0 0) (isRegAt_const _ _))
        (isRegAt_mul (hmid 0 1) (isRegAt_const _ _)),
      eval_mul_of_isRegAt (hmid 0 0) (isRegAt_const _ _),
      eval_mul_of_isRegAt (hmid 0 1) (isRegAt_const _ _),
      eval_add_of_isRegAt (isRegAt_mul (isRegAt_const _ _) (hregi 0 0))
        (isRegAt_mul (isRegAt_const _ _) (hregi 1 0)),
      eval_add_of_isRegAt (isRegAt_mul (isRegAt_const _ _) (hregi 0 1))
        (isRegAt_mul (isRegAt_const _ _) (hregi 1 1)),
      eval_mul_of_isRegAt (isRegAt_const _ _) (hregi 0 0),
      eval_mul_of_isRegAt (isRegAt_const _ _) (hregi 1 0),
      eval_mul_of_isRegAt (isRegAt_const _ _) (hregi 0 1),
      eval_mul_of_isRegAt (isRegAt_const _ _) (hregi 1 1)]
    simp only [eval_C]
    have hback : G0ai *ᵥ (G0a *ᵥ wA) = wA := by
      rw [Matrix.mulVec_mulVec, hG0aiG0a, Matrix.one_mulVec]
    have h0 := congrFun hback 0; have h1 := congrFun hback 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← hB01, ← hB11] at h0 h1
    simp only [G0ai, Matrix.of_apply, wA] at h0 h1
    linear_combination gl2_inv_mul_01 A +
      (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * h0 +
      (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1) * h1
  let g' : GL (Fin 2) (RatFunc ℂ) := (diagRatioPlus a)⁻¹ * M * elmPlusMatrix a
  have hM_ov : ∀ i j, IsRegularOnOverlap ((M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) :=
    isRegularOnOverlap_mul_liftGLC_right A
      (isRegularOnOverlap_mul_liftGLC_inv_left B C.bundle.cocycle_mem)
  have hMi_ov : ∀ i j, IsRegularOnOverlap
      (((M⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
    have hMi : M⁻¹ = (liftGLC A)⁻¹ * C.bundle.cocycle⁻¹ * liftGLC B := by dsimp only [M]; group
    rw [hMi]
    exact isRegularOnOverlap_mul_liftGLC_right B
      (isRegularOnOverlap_mul_liftGLC_inv_left A C.bundle.inv_mem)
  have hxa : (RatFunc.X - RatFunc.C a : RatFunc ℂ) ≠ 0 := ratFunc_X_sub_C_ne_zero a
  have hrat_ov : IsRegularOnOverlap ((RatFunc.X - RatFunc.C a) / RatFunc.X) := by
    rw [div_eq_mul_inv]
    exact isRegularOnOverlap_mul (isRegularOnOverlap_sub isRegularOnOverlap_X
      (isRegularOnOverlap_const _)) isRegularOnOverlap_X_inv
  have hg'_mem : ∀ i j, IsRegularOnOverlap ((g' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
    intro i j
    simp only [g', Units.val_mul, diagRatioPlus_inv_val, elmPlusMatrix_val, Matrix.mul_apply,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul,
        add_zero, zero_add, mul_one, one_mul]
    · rw [show RatFunc.X / (RatFunc.X - RatFunc.C a) *
          (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0 * (RatFunc.X - RatFunc.C a) =
        RatFunc.X * (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0 by field_simp [hxa]]
      exact isRegularOnOverlap_mul isRegularOnOverlap_X (hM_ov 0 0)
    · rw [show RatFunc.X / (RatFunc.X - RatFunc.C a) *
          (M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 =
        RatFunc.X * ((M : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1 /
          (RatFunc.X - RatFunc.C a)) by ring]
      exact isRegularOnOverlap_mul isRegularOnOverlap_X
        (isRegularOnOverlap_div_X_sub_of_eval_eq_zero ha0 (hM_ov 0 1) hM01)
    · exact isRegularOnOverlap_mul (hM_ov 1 0)
        (isRegularOnOverlap_sub isRegularOnOverlap_X (isRegularOnOverlap_const _))
    · exact hM_ov 1 1
  have hg'i_mem : ∀ i j, IsRegularOnOverlap
      (((g'⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
    have hg'i : g'⁻¹ = (elmPlusMatrix a)⁻¹ * M⁻¹ * diagRatioPlus a := by dsimp only [g']; group
    intro i j; rw [hg'i]
    simp only [Units.val_mul, diagRatioPlus_val, elmPlusMatrix_inv_val, Matrix.mul_apply,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul,
        add_zero, zero_add, mul_one, one_mul]
    · rw [show (RatFunc.X - RatFunc.C a)⁻¹ *
          (((M⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0) *
          ((RatFunc.X - RatFunc.C a) / RatFunc.X) =
        (RatFunc.X : RatFunc ℂ)⁻¹ * (((M⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
          Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 0) by field_simp [x_ne_zero, hxa]]
      exact isRegularOnOverlap_mul isRegularOnOverlap_X_inv (hMi_ov 0 0)
    · rw [show (RatFunc.X - RatFunc.C a)⁻¹ *
          (((M⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1) =
        (((M⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) 0 1) /
          (RatFunc.X - RatFunc.C a) by rw [div_eq_inv_mul]]
      exact isRegularOnOverlap_div_X_sub_of_eval_eq_zero ha0 (hMi_ov 0 1) hMi01
    · exact isRegularOnOverlap_mul (hMi_ov 1 0) hrat_ov
    · exact hMi_ov 1 1
  let E' : Rank2BundleP1 := ⟨g', hg'_mem, hg'i_mem⟩
  let GInf : GL (Fin 2) (RatFunc ℂ) := liftGLC B * diagRatioPlus a
  let ΩInf' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := gaugeTransform GInf C.omegaInf
  have hΩInf'_pole : ∀ i j,
      (-(C.divisor ∞ : ℤ) : WithTop ℤ) ≤ (ratFuncOneForm (ΩInf' i j)).order ∞ := by
    let MInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := gaugeTransform (liftGLC B) C.omegaInf
    have hMInf_eq := gaugeTransform_liftGLC_eq B C.omegaInf
    have hMInf_pole : ∀ i j,
        (-(C.divisor ∞ : ℤ) : WithTop ℤ) ≤ (ratFuncOneForm (MInf i j)).order ∞ := fun i j ↦ by
      dsimp only [MInf]; rw [hMInf_eq]
      simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two, add_mul]
      refine ratFuncOneForm_order_add_ge ?_ ?_ <;>
      · refine ratFuncOneForm_order_add_ge ?_ ?_ <;>
        · rw [mul_comm (_ * _)]
          exact ratFuncOneForm_order_C_mul_ge _ (ratFuncOneForm_order_C_mul_ge _
            (C.pole_bound_infty _ _))
    have hΩInf'_eq : ΩInf' = gaugeTransform (diagRatioPlus a) MInf := by
      dsimp only [ΩInf', GInf, MInf]; rw [← gaugeTransform_mul]
    have hderiv_ratio : ratFuncDeriv ((RatFunc.X - RatFunc.C a) / RatFunc.X) =
        RatFunc.C a / (RatFunc.X ^ 2) := by
      rw [ratFuncDeriv_div, ratFuncDeriv_sub, ratFuncDeriv_X, ratFuncDeriv_C, sub_zero,
        one_mul, mul_one]; ring
    have hcomp : ΩInf' 0 0 = MInf 0 0 + RatFunc.C a / (RatFunc.X * (RatFunc.X - RatFunc.C a)) ∧
        ΩInf' 0 1 = ((RatFunc.X - RatFunc.C a) / RatFunc.X) ^ (-1 : ℤ) * MInf 0 1 ∧
        ΩInf' 1 0 = ((RatFunc.X - RatFunc.C a) / RatFunc.X) ^ (1 : ℤ) * MInf 1 0 ∧
        ΩInf' 1 1 = MInf 1 1 := by
      rw [hΩInf'_eq, gaugeTransform_def, diagRatioPlus_val, diagRatioPlus_inv_val]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, ratFuncMatrixDeriv_apply,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, ratFuncDeriv_zero, ratFuncDeriv_one, mul_zero, zero_mul,
          add_zero, zero_add, mul_one, one_mul, hderiv_ratio, _root_.zpow_neg_one, zpow_one,
          inv_div]
      · field_simp [x_ne_zero, hxa]
      · ring
    intro i j; fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one]
    · rw [hcomp.1]
      exact ratFuncOneForm_order_add_ge (hMInf_pole 0 0)
        (le_trans (WithTop.coe_le_coe.mpr (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _)))
          (ratFuncOneForm_order_ratio_deriv_infty a))
    · rw [hcomp.2.1, ratFuncOneForm_order_mul_ratio_infty]; exact hMInf_pole 0 1
    · rw [hcomp.2.2.1, ratFuncOneForm_order_mul_ratio_infty]; exact hMInf_pole 1 0
    · rw [hcomp.2.2.2]; exact hMInf_pole 1 1
  let C' : Rank2MeromorphicConnection :=
    { bundle := E'
      divisor := C.divisor
      omega0 := Ω0'
      omegaInf := ΩInf'
      compat := by
        dsimp only [Ω0', ΩInf', E', g', M, G0, GInf]
        rw [C.compat, ← gaugeTransform_mul, ← gaugeTransform_mul]
        congr 1; group
      pole_bound_finite := hΩ0'_pole
      pole_bound_infty := hΩInf'_pole }
  refine ⟨C', (meromorphicGaugeEquivConn_def C C').mpr
    ⟨G0⁻¹, GInf⁻¹, by dsimp only [C', E', g', M, G0, GInf]; group,
      gaugeTransform_inv_eq rfl, gaugeTransform_inv_eq rfl⟩, rfl, Or.inl ?_⟩
  rw [Rank2BundleP1.degree_def, Rank2BundleP1.degree_def]
  have hdet : (g' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det =
      RatFunc.C ((B⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det *
        (C.bundle.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det *
        RatFunc.C (A : Matrix (Fin 2) (Fin 2) ℂ).det * (RatFunc.X : RatFunc ℂ) := by
    simp only [g', M, Units.val_mul, Matrix.det_mul, det_liftGLC, det_liftGLC_inv,
      det_elmPlusMatrix]
    have h1 : (((diagRatioPlus a)⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
        Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det = RatFunc.X / (RatFunc.X - RatFunc.C a) := by
      rw [diagRatioPlus_inv_val, Matrix.det_fin_two]; simp
    rw [h1]; field_simp [hxa]
  have hB0_det : ((B⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := B⁻¹.det_ne_zero
  rw [show (C'.bundle.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det =
    (g' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det from rfl, hdet,
    RatFunc.intDegree_mul (mul_ne_zero (mul_ne_zero (ratFunc_C_ne_zero hB0_det)
      C.bundle.cocycle.det_ne_zero) (ratFunc_C_ne_zero A.det_ne_zero)) x_ne_zero,
    RatFunc.intDegree_mul (mul_ne_zero (ratFunc_C_ne_zero hB0_det) C.bundle.cocycle.det_ne_zero)
      (ratFunc_C_ne_zero A.det_ne_zero),
    RatFunc.intDegree_mul (ratFunc_C_ne_zero hB0_det) C.bundle.cocycle.det_ne_zero,
    RatFunc.intDegree_C, RatFunc.intDegree_C, zero_add, add_zero, RatFunc.intDegree_X]
  omega

private theorem exists_conn_parity_flip_infty (C : Rank2MeromorphicConnection)
    (hp : 1 ≤ C.divisor ∞) :
    ∃ C' : Rank2MeromorphicConnection,
      MeromorphicGaugeEquivConn C C' ∧ C'.divisor = C.divisor ∧
      (C'.bundle.degree = C.bundle.degree - 1 ∨ C'.bundle.degree = C.bundle.degree + 1) := by
  set n := C.divisor ∞
  let Ωw : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
    (-((RatFunc.X : RatFunc ℂ) ^ 2)⁻¹) • C.omegaInf.map invInfEquiv
  let L : Matrix (Fin 2) (Fin 2) ℂ := connLaurentCoeffAt Ωw 0 n
  obtain ⟨A, hA01⟩ := exists_gl2_upper_zero L
  let MInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := gaugeTransform (liftGLC A) C.omegaInf
  have hMInf_eq := gaugeTransform_liftGLC_eq A C.omegaInf
  have hMInf_pole : ∀ i j,
      (-(C.divisor ∞ : ℤ) : WithTop ℤ) ≤ (ratFuncOneForm (MInf i j)).order ∞ := fun i j ↦ by
    dsimp only [MInf]; rw [hMInf_eq]
    simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two, add_mul]
    refine ratFuncOneForm_order_add_ge ?_ ?_ <;>
    · refine ratFuncOneForm_order_add_ge ?_ ?_ <;>
      · rw [mul_comm (_ * _)]
        exact ratFuncOneForm_order_C_mul_ge _ (ratFuncOneForm_order_C_mul_ge _
          (C.pole_bound_infty _ _))
  let MInfW : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) :=
    (-((RatFunc.X : RatFunc ℂ) ^ 2)⁻¹) • MInf.map invInfEquiv
  have hMInfW_eq : MInfW = (((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).map RatFunc.C) *
      Ωw * ((A : Matrix (Fin 2) (Fin 2) ℂ).map RatFunc.C) := by
    ext i j
    dsimp only [MInfW, Ωw, MInf]; rw [hMInf_eq]
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two,
      smul_eq_mul, map_add, map_mul, invInfEquiv_C]
    ring
  have hMInf_01_ord : (-((n - 1 : ℕ) : ℤ) : WithTop ℤ) ≤
      (ratFuncOneForm (MInf 0 1)).order ∞ := by
    rw [ratFuncOneForm_order_infty_eq_zero]
    have hres01 : (ratFuncOneForm ((RatFunc.X - RatFunc.C 0) ^ (n - 1) * MInfW 0 1)).residue
        ((0 : ℂ) : OnePoint ℂ) = 0 := by
      have hlin : connLaurentCoeffAt MInfW 0 n =
          ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) * L *
            (A : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j
        rw [connLaurentCoeffAt_def, connResAt_apply, Matrix.smul_apply, smul_eq_mul, hMInfW_eq]
        simp only [Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two, mul_add, add_mul]
        have hres_C : ∀ (c₁ c₂ : ℂ) (r : RatFunc ℂ),
            (ratFuncOneForm ((RatFunc.X - RatFunc.C 0) ^ (n - 1) *
              (RatFunc.C c₁ * r * RatFunc.C c₂))).residue ((0 : ℂ) : OnePoint ℂ) =
              c₁ * (ratFuncOneForm ((RatFunc.X - RatFunc.C 0) ^ (n - 1) * r)).residue
                ((0 : ℂ) : OnePoint ℂ) * c₂ := fun c₁ c₂ r ↦ by
          have heq : (RatFunc.X - RatFunc.C 0) ^ (n - 1) * (RatFunc.C c₁ * r * RatFunc.C c₂) =
              RatFunc.C (c₁ * c₂) * ((RatFunc.X - RatFunc.C 0) ^ (n - 1) * r) := by
            rw [map_mul]; ring
          rw [heq, TauCeti.RiemannSurface.OneForm.residue_def,
            TauCeti.RiemannSurface.OneForm.residue_def, OnePoint.chartAt_coe,
            OnePoint.affineChart_coe]
          have hev : (ratFuncOneForm (RatFunc.C (c₁ * c₂) *
              ((RatFunc.X - RatFunc.C 0) ^ (n - 1) * r))).coeff OnePoint.affineChart =ᶠ[
              𝓝[≠] (0 : ℂ)]
              fun w ↦ (c₁ * c₂) * (ratFuncOneForm ((RatFunc.X - RatFunc.C 0) ^ (n - 1) * r)).coeff
                OnePoint.affineChart w := by
            filter_upwards [ratFuncOneForm_coeff_affine_eventuallyEq _ 0,
              ratFuncOneForm_coeff_affine_eventuallyEq _ 0,
              eventually_denom_ne_zero ((RatFunc.X - RatFunc.C 0) ^ (n - 1) * r) 0] with
              w h1 h2 hd
            rw [h1, h2, eval_mul_of_isRegAt (isRegAt_const w _) ((isRegAt_def w _).mpr hd), eval_C]
          rw [TauCeti.Contour.residue_congr_nhdsNE hev, TauCeti.Contour.residue_const_mul]; ring
        repeat rw [ratFuncOneForm_residue_add]
        simp only [hres_C, L, connLaurentCoeffAt_def, connResAt_apply, Matrix.smul_apply,
          smul_eq_mul]
      have h01 := congrFun (congrFun hlin 0) 1
      rw [hA01] at h01
      simpa [connLaurentCoeffAt_def, connResAt_apply] using h01
    have hpole0 : (-(n : ℤ) : WithTop ℤ) ≤
        (ratFuncOneForm (MInfW 0 1)).order ((0 : ℂ) : OnePoint ℂ) := by
      have hmw : MInfW 0 1 = -((RatFunc.X : RatFunc ℂ) ^ 2)⁻¹ * invInfEquiv (MInf 0 1) := by
        simp [MInfW]
      rw [hmw, ← ratFuncOneForm_order_infty_eq_zero]
      exact hMInf_pole 0 1
    exact order_le_succ_of_leading_residue_zero hp hpole0 hres01
  let GInf : GL (Fin 2) (RatFunc ℂ) := liftGLC A * (elmPlusMatrix 0)⁻¹
  let ΩInf' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := gaugeTransform GInf C.omegaInf
  have hΩInf'_eq : ΩInf' = gaugeTransform (elmPlusMatrix 0)⁻¹ MInf := by
    dsimp only [ΩInf', GInf, MInf]; rw [← gaugeTransform_mul]
  have hΩInf'_pole : ∀ i j,
      (-(C.divisor ∞ : ℤ) : WithTop ℤ) ≤ (ratFuncOneForm (ΩInf' i j)).order ∞ := by
    have hcomp : ΩInf' 0 0 = MInf 0 0 - (RatFunc.X : RatFunc ℂ)⁻¹ ∧
        ΩInf' 0 1 = (RatFunc.X : RatFunc ℂ) * MInf 0 1 ∧
        ΩInf' 1 0 = (RatFunc.X : RatFunc ℂ)⁻¹ * MInf 1 0 ∧
        ΩInf' 1 1 = MInf 1 1 := by
      rw [hΩInf'_eq, gaugeTransform_def, inv_inv, elmPlusMatrix_val, elmPlusMatrix_inv_val]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, ratFuncMatrixDeriv_apply,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, map_zero, sub_zero, ratFuncDeriv_inv, ratFuncDeriv_X,
          ratFuncDeriv_zero, ratFuncDeriv_one, mul_zero, zero_mul, add_zero, zero_add,
          mul_one, one_mul]
      · field_simp [x_ne_zero]; ring
      · ring
    intro i j; fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one]
    · rw [hcomp.1]
      have hp' : (1 : ℤ) ≤ (C.divisor ∞ : ℤ) := Nat.one_le_cast.mpr hp
      exact ratFuncOneForm_order_sub_ge (hMInf_pole 0 0)
        (le_trans (WithTop.coe_le_coe.mpr (by change -(C.divisor ∞ : ℤ) ≤ -1; omega))
          ratFuncOneForm_order_inv_X_infty)
    · rw [hcomp.2.1, ← zpow_one (RatFunc.X : RatFunc ℂ),
        ratFuncOneForm_order_X_zpow_mul_infty 1 (MInf 0 1)]
      calc (-(C.divisor ∞ : ℤ) : WithTop ℤ)
          = ((-1 : ℤ) : WithTop ℤ) + (((-((n - 1 : ℕ) : ℤ) : ℤ)) : WithTop ℤ) := by
            change ((-(C.divisor ∞ : ℤ) : ℤ) : WithTop ℤ) =
              ((-1 : ℤ) : WithTop ℤ) + (((-((n - 1 : ℕ) : ℤ) : ℤ)) : WithTop ℤ)
            rw [← WithTop.coe_add]; congr 1; omega
        _ ≤ ((-1 : ℤ) : WithTop ℤ) + (ratFuncOneForm (MInf 0 1)).order ∞ :=
            add_le_add_right hMInf_01_ord _
    · rw [hcomp.2.2.1, ← _root_.zpow_neg_one (RatFunc.X : RatFunc ℂ),
        ratFuncOneForm_order_X_zpow_mul_infty (-1) (MInf 1 0)]
      refine le_trans ?_ (add_le_add_right (hMInf_pole 1 0) 1)
      change ((-(C.divisor ∞ : ℤ) : ℤ) : WithTop ℤ) ≤
        ((1 : ℤ) : WithTop ℤ) + ((-(C.divisor ∞ : ℤ) : ℤ) : WithTop ℤ)
      rw [← WithTop.coe_add]; exact WithTop.coe_le_coe.mpr (by omega)
    · rw [hcomp.2.2.2]; exact hMInf_pole 1 1
  let g' : GL (Fin 2) (RatFunc ℂ) := GInf⁻¹ * C.bundle.cocycle
  have hg'_mem : ∀ i j, IsRegularOnOverlap ((g' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
    have hg'eq : g' = elmPlusMatrix 0 * ((liftGLC A)⁻¹ * C.bundle.cocycle) := by
      dsimp only [g', GInf]; group
    have hAE := isRegularOnOverlap_mul_liftGLC_inv_left A C.bundle.cocycle_mem
    intro i j
    rw [hg'eq, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, elmPlusMatrix_val]
    fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one]
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_zero, sub_zero, zero_mul, add_zero]
      exact isRegularOnOverlap_mul isRegularOnOverlap_X (hAE 0 j)
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, zero_add, one_mul]
      exact hAE 1 j
  have hg'i_mem : ∀ i j, IsRegularOnOverlap
      (((g'⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) i j) := by
    have hg'i : g'⁻¹ = (C.bundle.cocycle⁻¹ * liftGLC A) * (elmPlusMatrix 0)⁻¹ := by
      dsimp only [g', GInf]; group
    have hEiA := isRegularOnOverlap_mul_liftGLC_right A C.bundle.inv_mem
    intro i j
    rw [hg'i, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, elmPlusMatrix_inv_val]
    fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one]
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_zero, sub_zero, mul_zero, add_zero]
      exact isRegularOnOverlap_mul (hEiA i 0) isRegularOnOverlap_X_inv
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, zero_add, mul_one]
      exact hEiA i 1
  let E' : Rank2BundleP1 := ⟨g', hg'_mem, hg'i_mem⟩
  let C' : Rank2MeromorphicConnection :=
    { bundle := E'
      divisor := C.divisor
      omega0 := C.omega0
      omegaInf := ΩInf'
      compat := by
        dsimp only [ΩInf', E', g']; rw [C.compat, ← gaugeTransform_mul]; congr 1; group
      pole_bound_finite := C.pole_bound_finite
      pole_bound_infty := hΩInf'_pole }
  refine ⟨C', (meromorphicGaugeEquivConn_def C C').mpr
    ⟨1, GInf⁻¹, by dsimp only [C', E', g']; group, by simp [C'],
      gaugeTransform_inv_eq rfl⟩, rfl, Or.inl ?_⟩
  rw [Rank2BundleP1.degree_def, Rank2BundleP1.degree_def]
  have hdet : (g' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det =
      (RatFunc.X : RatFunc ℂ) * RatFunc.C ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det *
        (C.bundle.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det := by
    have hg'eq : g' = elmPlusMatrix 0 * (liftGLC A)⁻¹ * C.bundle.cocycle := by
      dsimp only [g', GInf]; group
    rw [hg'eq]
    simp only [Units.val_mul, Matrix.det_mul, det_elmPlusMatrix, det_liftGLC_inv,
      map_zero, sub_zero]
  have hAi_det : ((A⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := A⁻¹.det_ne_zero
  rw [show (C'.bundle.cocycle : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det =
    (g' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)).det from rfl, hdet,
    RatFunc.intDegree_mul (mul_ne_zero x_ne_zero (ratFunc_C_ne_zero hAi_det))
      C.bundle.cocycle.det_ne_zero,
    RatFunc.intDegree_mul x_ne_zero (ratFunc_C_ne_zero hAi_det),
    RatFunc.intDegree_C, add_zero, RatFunc.intDegree_X]
  omega

private theorem exists_conn_parity_flip_same_divisor (C : Rank2MeromorphicConnection)
    (p : OnePoint ℂ) (hp : 1 ≤ C.divisor p) :
    ∃ C' : Rank2MeromorphicConnection,
      MeromorphicGaugeEquivConn C C' ∧ C'.divisor = C.divisor ∧
      (C'.bundle.degree = C.bundle.degree - 1 ∨ C'.bundle.degree = C.bundle.degree + 1) := by
  cases p with
  | coe a =>
    by_cases ha0 : a = 0
    · subst ha0; exact exists_conn_parity_flip_zero C hp
    · exact exists_conn_parity_flip_ne_zero C a ha0 hp
  | infty => exact exists_conn_parity_flip_infty C hp

private noncomputable def scalarGL (r : RatFunc ℂ) (hr : r ≠ 0) : GL (Fin 2) (RatFunc ℂ) where
  val := r • (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))
  inv := r⁻¹ • (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ))
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hr]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hr]

private theorem gaugeTransform_scalarGL (r : RatFunc ℂ) (hr : r ≠ 0)
    (Ω : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) :
    gaugeTransform (scalarGL r hr) Ω =
      Ω + (ratFuncDeriv r / r) • (1 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) := by
  rw [gaugeTransform_def]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [scalarGL, Units.val_mk, Units.inv_mk, Matrix.add_apply, Matrix.mul_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte,
      Fin.reduceEq, Fin.sum_univ_two, ratFuncMatrixDeriv_apply, ratFuncDeriv_zero, smul_eq_mul,
      mul_zero, zero_mul, add_zero, zero_add, mul_one] <;>
    field_simp [hr]

private theorem ratFuncDeriv_zpow_div (r : RatFunc ℂ) (hr : r ≠ 0) (k : ℤ) :
    ratFuncDeriv (r ^ k) / (r ^ k) = RatFunc.C (k : ℂ) * (ratFuncDeriv r / r) := by
  have hpow : ∀ n : ℕ, ratFuncDeriv (r ^ n) = RatFunc.C (n : ℂ) * r ^ (n - 1) * ratFuncDeriv r :=
    fun n ↦ by rw [ratFuncDeriv_pow, map_natCast]
  rcases k with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, hpow n]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      field_simp [hr, pow_ne_zero m hr]
  · rw [zpow_negSucc, ratFuncDeriv_inv, hpow (n + 1), Nat.add_sub_cancel]
    simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, map_neg, map_add, map_natCast, map_one,
      pow_succ]
    field_simp [hr, pow_ne_zero n hr]

private theorem exists_holomorphicGaugeEquiv_on_iso (C : Rank2MeromorphicConnection)
    {E' : Rank2BundleP1} (Φ : Rank2BundleIso C.bundle E') :
    ∃ C' : Rank2MeromorphicConnection,
      HolomorphicGaugeEquiv C C' ∧ C'.bundle = E' ∧ C'.divisor = C.divisor := by
  let Ω0' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := gaugeTransform Φ.mat0⁻¹ C.omega0
  let ΩInf' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := gaugeTransform Φ.matInf⁻¹ C.omegaInf
  have hpoly_an : ∀ (p : ℂ[X]) (z : ℂ), AnalyticAt ℂ (fun w : ℂ ↦ p.eval w) z := fun p z ↦ by
    have hfun : (fun w : ℂ ↦ p.eval w) =
        fun w ↦ ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * w ^ j := by
      ext w; exact Polynomial.eval_eq_sum_range w
    rw [hfun]
    exact Finset.analyticAt_fun_sum (Finset.range (p.natDegree + 1)) fun j _ ↦
      analyticAt_const.mul (analyticAt_id.pow j)
  have hreg_mul : ∀ (z : ℂ) (f r : RatFunc ℂ) (m : ℤ), IsRegAt z f →
      (m : WithTop ℤ) ≤ (ratFuncOneForm r).order (z : OnePoint ℂ) →
      (m : WithTop ℤ) ≤ (ratFuncOneForm (f * r)).order (z : OnePoint ℂ) := fun z f r m hf hr ↦ by
    have hev : (ratFuncOneForm (f * r)).coeff OnePoint.affineChart =ᶠ[𝓝[≠] z]
        fun w ↦ f.eval (RingHom.id ℂ) w * (ratFuncOneForm r).coeff OnePoint.affineChart w := by
      filter_upwards [ratFuncOneForm_coeff_affine_eventuallyEq (f * r) z,
        ratFuncOneForm_coeff_affine_eventuallyEq r z, eventually_denom_ne_zero f z,
        eventually_denom_ne_zero r z] with w h1 h2 hdf hdr
      rw [h1, h2, eval_mul_of_isRegAt ((isRegAt_def w f).mpr hdf) ((isRegAt_def w r).mpr hdr)]
    have hf_an : AnalyticAt ℂ (fun w : ℂ ↦ f.eval (RingHom.id ℂ) w) z := by
      have hdf : f.denom.eval z ≠ 0 := (isRegAt_def z f).mp hf
      have hopen : IsOpen {w : ℂ | f.denom.eval w ≠ 0} :=
        isOpen_ne.preimage f.denom.continuous_aeval
      have hev' : (fun w : ℂ ↦ f.eval (RingHom.id ℂ) w) =ᶠ[𝓝 z]
          fun w ↦ f.num.eval w / f.denom.eval w :=
        Filter.eventually_of_mem (hopen.mem_nhds hdf) fun w hw ↦
          (ratFunc_eval_eq_div_of_ne_zero (RatFunc.num_div_denom f).symm hw).2
      exact ((hpoly_an f.num z).div (hpoly_an f.denom z) hdf).congr hev'.symm
    rw [TauCeti.RiemannSurface.OneForm.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe,
      meromorphicOrderAt_congr hev,
      show (fun w : ℂ ↦ f.eval (RingHom.id ℂ) w * (ratFuncOneForm r).coeff OnePoint.affineChart w) =
        (fun w : ℂ ↦ f.eval (RingHom.id ℂ) w) * (ratFuncOneForm r).coeff OnePoint.affineChart
        from rfl,
      meromorphicOrderAt_mul hf_an.meromorphicAt
        (by simpa [TauCeti.RiemannSurface.OneForm.meromorphicAt_def, OnePoint.chartAt_coe,
              OnePoint.affineChart_coe] using ratFuncOneForm_meromorphicAt r (z : OnePoint ℂ))]
    rw [TauCeti.RiemannSurface.OneForm.order_def, OnePoint.chartAt_coe,
      OnePoint.affineChart_coe] at hr
    exact le_trans (by simpa using hr) (add_le_add hf_an.meromorphicOrderAt_nonneg le_rfl)
  have hreg_ord0 : ∀ (z : ℂ) (f : RatFunc ℂ), IsRegAt z f →
      (0 : WithTop ℤ) ≤ (ratFuncOneForm f).order (z : OnePoint ℂ) := fun z f hf ↦ by
    have h1 : (0 : WithTop ℤ) ≤ (ratFuncOneForm 1).order (z : OnePoint ℂ) := by
      rw [TauCeti.RiemannSurface.OneForm.order_def, OnePoint.chartAt_coe, OnePoint.affineChart_coe]
      have hev : (ratFuncOneForm 1).coeff OnePoint.affineChart =ᶠ[𝓝[≠] z] fun _ ↦ (1 : ℂ) := by
        filter_upwards [ratFuncOneForm_coeff_affine_eventuallyEq 1 z] with w hw
        rw [hw, ← map_one RatFunc.C, eval_C]
      rw [meromorphicOrderAt_congr hev, meromorphicOrderAt_const]
      simp only [one_ne_zero, ↓reduceIte, le_rfl]
    simpa using hreg_mul z f 1 0 hf h1
  have hu0_reg : ∀ (z : ℂ) (r : RatFunc ℂ), IsRegularOnU0 r → IsRegAt z r := fun z r hr ↦ by
    rcases (isRegularOnU0_def r).mp hr with ⟨p, hp⟩
    rw [hp]; exact isRegAt_poly z p
  have hfin : ∀ (z : ℂ) (i j : Fin 2),
      (-(C.divisor (z : OnePoint ℂ) : ℤ) : WithTop ℤ) ≤
        (ratFuncOneForm (Ω0' i j)).order (z : OnePoint ℂ) := fun z i j ↦ by
    rw [show Ω0' = (Φ.mat0 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) * C.omega0 *
        ((Φ.mat0⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) +
        (Φ.mat0 : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
          ratFuncMatrixDeriv ((Φ.mat0⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
            Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) by
      dsimp only [Ω0']; rw [gaugeTransform_def]; simp]
    refine ratFuncOneForm_order_add_ge ?_ ?_
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, add_mul]
      refine ratFuncOneForm_order_add_ge ?_ ?_ <;>
      · refine ratFuncOneForm_order_add_ge ?_ ?_ <;>
        · rw [mul_comm (_ * _)]
          exact hreg_mul z _ _ _ (hu0_reg z _ (Φ.mat0_inv_mem _ _))
            (hreg_mul z _ _ _ (hu0_reg z _ (Φ.mat0_mem _ _)) (C.pole_bound_finite z _ _))
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, ratFuncMatrixDeriv_apply]
      refine le_trans (WithTop.coe_le_coe.mpr (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _))) ?_
      refine ratFuncOneForm_order_add_ge ?_ ?_ <;>
        exact hreg_ord0 z _ (isRegAt_mul (hu0_reg z _ (Φ.mat0_mem _ _))
          (isRegAt_deriv (hu0_reg z _ (Φ.mat0_inv_mem _ _))))
  have huinf_deg : ∀ (p : ℂ[X]) (k : ℕ),
      (algebraMap ℂ[X] (RatFunc ℂ) p / (RatFunc.X : RatFunc ℂ) ^ k).intDegree ≤ 0 →
      p.natDegree ≤ k := fun p k h2 ↦ by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · rw [div_eq_mul_inv, ← zpow_natCast, ← _root_.zpow_neg,
        RatFunc.intDegree_mul (RatFunc.algebraMap_ne_zero hp0) (zpow_ne_zero _ x_ne_zero),
        RatFunc.intDegree_polynomial, intDegree_X_zpow] at h2
      omega
  have huinf_mul : ∀ (f r : RatFunc ℂ) (m : ℤ), IsRegularOnUInf f →
      (m : WithTop ℤ) ≤ (ratFuncOneForm r).order ∞ →
      (m : WithTop ℤ) ≤ (ratFuncOneForm (f * r)).order ∞ := fun f r m hf hr ↦ by
    rw [isRegularOnUInf_def, isRegularOnOverlap_def] at hf
    rcases hf.1 with ⟨p, k, rfl⟩
    have hdeg : p.natDegree ≤ k := huinf_deg p k hf.2
    let g : ℂ → ℂ := fun w ↦ ∑ j ∈ Finset.range (k + 1), p.coeff j * w ^ (k - j)
    have hg_an : AnalyticAt ℂ g 0 :=
      Finset.analyticAt_fun_sum (Finset.range (k + 1)) fun j _ ↦
        analyticAt_const.mul (analyticAt_id.pow (k - j))
    have hev : (ratFuncOneForm
        ((algebraMap ℂ[X] (RatFunc ℂ) p / (RatFunc.X : RatFunc ℂ) ^ k) * r)).coeff
        OnePoint.invChart =ᶠ[𝓝[≠] (0 : ℂ)]
        fun w ↦ g w * (ratFuncOneForm r).coeff OnePoint.invChart w := by
      filter_upwards [ratFuncOneForm_coeff_infty_eventuallyEq _,
        ratFuncOneForm_coeff_infty_eventuallyEq r, eventually_denom_inv_ne_zero r,
        self_mem_nhdsWithin] with w h1 h2 hdr (hw : w ≠ 0)
      have hregf : IsRegAt w⁻¹ (algebraMap ℂ[X] (RatFunc ℂ) p / (RatFunc.X : RatFunc ℂ) ^ k) :=
        isRegAt_of_isRegularOnOverlap (inv_ne_zero hw)
          ((isRegularOnOverlap_def _).mpr ⟨p, k, rfl⟩)
      have hdiv : algebraMap ℂ[X] (RatFunc ℂ) p / (RatFunc.X : RatFunc ℂ) ^ k =
          algebraMap ℂ[X] (RatFunc ℂ) p / algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ k) := by simp
      have hfev : (algebraMap ℂ[X] (RatFunc ℂ) p / (RatFunc.X : RatFunc ℂ) ^ k).eval
          (RingHom.id ℂ) w⁻¹ = g w := by
        rw [(ratFunc_eval_eq_div_of_ne_zero hdiv (by simp [hw])).2,
          Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) w⁻¹]
        simp only [Polynomial.eval_pow, Polynomial.eval_X, g, Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [inv_pow, inv_pow, div_inv_eq_mul, mul_assoc, mul_comm (w ^ j)⁻¹, ← pow_sub₀ w hw hjk]
      rw [h1, h2, eval_mul_of_isRegAt hregf ((isRegAt_def _ _).mpr hdr), hfev]; ring
    rw [TauCeti.RiemannSurface.OneForm.order_def, OnePoint.chartAt_infty, OnePoint.invChart_infty,
      meromorphicOrderAt_congr hev,
      show (fun w : ℂ ↦ g w * (ratFuncOneForm r).coeff OnePoint.invChart w) =
        g * (ratFuncOneForm r).coeff OnePoint.invChart from rfl,
      meromorphicOrderAt_mul hg_an.meromorphicAt
        (by simpa [TauCeti.RiemannSurface.OneForm.meromorphicAt_def, OnePoint.chartAt_infty,
              OnePoint.invChart_infty] using ratFuncOneForm_meromorphicAt r ∞)]
    rw [TauCeti.RiemannSurface.OneForm.order_def, OnePoint.chartAt_infty,
      OnePoint.invChart_infty] at hr
    exact le_trans (by simpa using hr) (add_le_add hg_an.meromorphicOrderAt_nonneg le_rfl)
  have huinf_deriv_ord0 : ∀ f : RatFunc ℂ, IsRegularOnUInf f →
      (0 : WithTop ℤ) ≤ (ratFuncOneForm (ratFuncDeriv f)).order ∞ := fun f hf ↦ by
    rw [isRegularOnUInf_def, isRegularOnOverlap_def] at hf
    rcases hf.1 with ⟨p, k, rfl⟩
    have hdeg : p.natDegree ≤ k := huinf_deg p k hf.2
    let g : ℂ → ℂ := fun w ↦
      ∑ j ∈ Finset.range (k + 1), ((k - j : ℕ) : ℂ) * p.coeff j * w ^ (k - j - 1)
    have hg_an : AnalyticAt ℂ g 0 :=
      Finset.analyticAt_fun_sum (Finset.range (k + 1)) fun j _ ↦
        analyticAt_const.mul (analyticAt_id.pow (k - j - 1))
    have hderiv_eq : ratFuncDeriv (algebraMap ℂ[X] (RatFunc ℂ) p / (RatFunc.X : RatFunc ℂ) ^ k) =
        ∑ j ∈ Finset.range (k + 1),
          RatFunc.C (p.coeff j) * RatFunc.C (-((k - j : ℕ) : ℂ)) *
            (RatFunc.X : RatFunc ℂ) ^ (-((k - j + 1 : ℕ) : ℤ)) := by
      have hp_sum : algebraMap ℂ[X] (RatFunc ℂ) p / (RatFunc.X : RatFunc ℂ) ^ k =
          ∑ j ∈ Finset.range (k + 1),
            RatFunc.C (p.coeff j) * (RatFunc.X : RatFunc ℂ) ^ (-((k - j : ℕ) : ℤ)) := by
        conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hdeg)]
        simp only [map_sum, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [mul_div_assoc, _root_.zpow_neg, zpow_natCast, div_eq_mul_inv,
          show (RatFunc.X : RatFunc ℂ) ^ j * ((RatFunc.X : RatFunc ℂ) ^ k)⁻¹ =
            ((RatFunc.X : RatFunc ℂ) ^ (k - j))⁻¹ by
            have h1 : (RatFunc.X : RatFunc ℂ) ^ k =
                (RatFunc.X : RatFunc ℂ) ^ j * (RatFunc.X : RatFunc ℂ) ^ (k - j) := by
              rw [← pow_add, Nat.add_sub_of_le hjk]
            rw [h1]; field_simp [pow_ne_zero j x_ne_zero, pow_ne_zero (k - j) x_ne_zero]]
      rw [hp_sum]
      have hsum_d : ∀ (s : Finset ℕ) (u : ℕ → RatFunc ℂ),
          ratFuncDeriv (∑ j ∈ s, u j) = ∑ j ∈ s, ratFuncDeriv (u j) := fun s u ↦ by
        classical
        induction s using Finset.induction_on with
        | empty => simp [ratFuncDeriv_zero]
        | insert j s hjs ih =>
          rw [Finset.sum_insert hjs, Finset.sum_insert hjs, ratFuncDeriv_add, ih]
      rw [hsum_d]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ratFuncDeriv_mul, ratFuncDeriv_C, zero_mul, zero_add]
      set m := k - j
      rcases m with _ | m'
      · simp [ratFuncDeriv_one]
      · have h1 := ratFuncDeriv_zpow_div (RatFunc.X : RatFunc ℂ) x_ne_zero (-((m' + 1 : ℕ) : ℤ))
        rw [ratFuncDeriv_X] at h1
        have hnz : (RatFunc.X : RatFunc ℂ) ^ (-((m' + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ x_ne_zero
        have h2 := congrArg (· * (RatFunc.X : RatFunc ℂ) ^ (-((m' + 1 : ℕ) : ℤ))) h1
        rw [div_mul_cancel₀ _ hnz] at h2
        rw [h2]
        have h3 : (1 / (RatFunc.X : RatFunc ℂ)) * (RatFunc.X : RatFunc ℂ) ^ (-((m' + 1 : ℕ) : ℤ)) =
            (RatFunc.X : RatFunc ℂ) ^ (-((m' + 1 + 1 : ℕ) : ℤ)) := by
          rw [one_div, ← _root_.zpow_neg_one, ← zpow_add₀ x_ne_zero]; congr 1; omega
        rw [mul_assoc (RatFunc.C _), mul_assoc (RatFunc.C _), h3]; push_cast; ring
    have hev : (ratFuncOneForm (ratFuncDeriv (algebraMap ℂ[X] (RatFunc ℂ) p /
        (RatFunc.X : RatFunc ℂ) ^ k))).coeff OnePoint.invChart =ᶠ[𝓝[≠] (0 : ℂ)] g := by
      filter_upwards [ratFuncOneForm_coeff_infty_eventuallyEq _,
        self_mem_nhdsWithin] with w h1 (hw : w ≠ 0)
      rw [h1, hderiv_eq]
      have hreg_sum : ∀ (t : Finset ℕ) (u : ℕ → RatFunc ℂ), (∀ m ∈ t, IsRegAt w⁻¹ (u m)) →
          IsRegAt w⁻¹ (∑ m ∈ t, u m) := fun t u ht ↦ by
        classical
        induction t using Finset.induction_on with
        | empty => simpa using isRegAt_const w⁻¹ 0
        | insert m t' hmt' ih' =>
          rw [Finset.sum_insert hmt']
          exact isRegAt_add (ht m (Finset.mem_insert_self m t'))
            (ih' fun r hr ↦ ht r (Finset.mem_insert_of_mem hr))
      have hev_sum : ∀ (s : Finset ℕ) (u : ℕ → RatFunc ℂ), (∀ j ∈ s, IsRegAt w⁻¹ (u j)) →
          (∑ j ∈ s, u j).eval (RingHom.id ℂ) w⁻¹ = ∑ j ∈ s, (u j).eval (RingHom.id ℂ) w⁻¹ := by
        intro s u hu; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert j s hjs ih =>
          rw [Finset.sum_insert hjs, Finset.sum_insert hjs]
          rw [eval_add_of_isRegAt (hu j (Finset.mem_insert_self j s))
            (hreg_sum s u fun m hm ↦ hu m (Finset.mem_insert_of_mem hm)),
            ih fun m hm ↦ hu m (Finset.mem_insert_of_mem hm)]
      rw [hev_sum _ _ fun j _ ↦ isRegAt_mul (isRegAt_mul (isRegAt_const _ _) (isRegAt_const _ _))
        (isRegAt_of_isRegularOnOverlap (inv_ne_zero hw) (isRegularOnOverlap_X_zpow _)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [eval_mul_of_isRegAt (isRegAt_mul (isRegAt_const _ _) (isRegAt_const _ _))
          (isRegAt_of_isRegularOnOverlap (inv_ne_zero hw) (isRegularOnOverlap_X_zpow _)),
        eval_mul_of_isRegAt (isRegAt_const _ _) (isRegAt_const _ _), eval_C, eval_C]
      set m := k - j
      have hxp : ((RatFunc.X : RatFunc ℂ) ^ (-((m + 1 : ℕ) : ℤ))).eval (RingHom.id ℂ) w⁻¹ =
          w ^ (m + 1) := by
        rw [_root_.zpow_neg, zpow_natCast, show ((RatFunc.X : RatFunc ℂ) ^ (m + 1))⁻¹ =
          1 / (RatFunc.X : RatFunc ℂ) ^ (m + 1) from inv_eq_one_div _]
        have hdiv : (1 : RatFunc ℂ) / (RatFunc.X : RatFunc ℂ) ^ (m + 1) =
            algebraMap ℂ[X] (RatFunc ℂ) 1 /
              algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.X ^ (m + 1)) := by simp
        rw [(ratFunc_eval_eq_div_of_ne_zero hdiv (by simp [hw])).2]; simp [inv_pow]
      rw [hxp]
      rcases m with _ | m'
      · simp
      · simp only [Nat.add_sub_cancel]; field_simp [hw]; ring
    rw [TauCeti.RiemannSurface.OneForm.order_def, OnePoint.chartAt_infty, OnePoint.invChart_infty,
      meromorphicOrderAt_congr hev]
    exact hg_an.meromorphicOrderAt_nonneg
  have hinf : ∀ i j, (-(C.divisor ∞ : ℤ) : WithTop ℤ) ≤ (ratFuncOneForm (ΩInf' i j)).order ∞ := by
    intro i j
    rw [show ΩInf' = (Φ.matInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) * C.omegaInf *
        ((Φ.matInf⁻¹ : GL (Fin 2) (RatFunc ℂ)) : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) +
        (Φ.matInf : Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) *
          ratFuncMatrixDeriv ((Φ.matInf⁻¹ : GL (Fin 2) (RatFunc ℂ)) :
            Matrix (Fin 2) (Fin 2) (RatFunc ℂ)) by
      dsimp only [ΩInf']; rw [gaugeTransform_def]; simp]
    refine ratFuncOneForm_order_add_ge ?_ ?_
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, add_mul]
      refine ratFuncOneForm_order_add_ge ?_ ?_ <;>
      · refine ratFuncOneForm_order_add_ge ?_ ?_ <;>
        · rw [mul_comm (_ * _)]
          exact huinf_mul _ _ _ (Φ.matInf_inv_mem _ _)
            (huinf_mul _ _ _ (Φ.matInf_mem _ _) (C.pole_bound_infty _ _))
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, ratFuncMatrixDeriv_apply]
      refine le_trans (WithTop.coe_le_coe.mpr (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _))) ?_
      refine ratFuncOneForm_order_add_ge ?_ ?_ <;>
        exact huinf_mul _ _ 0 (Φ.matInf_mem _ _) (huinf_deriv_ord0 _ (Φ.matInf_inv_mem _ _))
  let C' : Rank2MeromorphicConnection :=
    { bundle := E'
      divisor := C.divisor
      omega0 := Ω0'
      omegaInf := ΩInf'
      compat := by
        dsimp only [Ω0', ΩInf']
        rw [C.compat, ← gaugeTransform_mul, ← gaugeTransform_mul]
        congr 1
        calc C.bundle.cocycle * Φ.mat0⁻¹
            = Φ.matInf⁻¹ * (Φ.matInf * C.bundle.cocycle) * Φ.mat0⁻¹ := by group
          _ = Φ.matInf⁻¹ * (E'.cocycle * Φ.mat0) * Φ.mat0⁻¹ := by rw [Φ.compat]
          _ = Φ.matInf⁻¹ * E'.cocycle := by group
      pole_bound_finite := hfin
      pole_bound_infty := hinf }
  refine ⟨C', (holomorphicGaugeEquiv_def C C').mpr ⟨rfl, Φ, ?_, ?_⟩, rfl, rfl⟩
  · simpa [inv_inv] using gaugeTransform_inv_eq (rfl : Ω0' = gaugeTransform Φ.mat0⁻¹ C.omega0)
  · simpa [inv_inv] using gaugeTransform_inv_eq (rfl : ΩInf' = gaugeTransform Φ.matInf⁻¹ C.omegaInf)

/-- **Proposition 1.13 (`\label{corO1}`, lines 539–544):** every irreducible rank-2 meromorphic
connection `(E, D, ∇)` on `ℙ¹_ℂ` with `deg D = 4` is meromorphically gauge equivalent (with the
exact same polar divisor `D`) to a connection `(E', D, ∇')` on `E' = splitBundle (-1) 0`
(`O(-1) ⊕ O`). -/
theorem prop_1_13_exists_meromorphicGaugeEquiv_O_neg_one_O (C : Rank2MeromorphicConnection)
    (hirr : C.IsIrreducible) (hdegD : (C.divisor.sum fun _ n ↦ n) = 4) :
    ∃ C' : Rank2MeromorphicConnection,
      MeromorphicGaugeEquivConn C C' ∧ C'.bundle = splitBundle (-1) 0 ∧ C'.divisor = C.divisor := by
  have hsupp_ne : C.divisor.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : C.divisor.sum (fun _ n ↦ n) = 0 := by rw [Finsupp.sum, hemp, Finset.sum_empty]
    omega
  obtain ⟨p, hp_mem⟩ := hsupp_ne
  have hp : 1 ≤ C.divisor p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp_mem)
  -- Step 1: reduce to an odd-degree bundle `C₁` via at most one elementary transformation at `p`
  obtain ⟨C₁, hC₁_eq, hC₁_D, hC₁_odd⟩ : ∃ C₁ : Rank2MeromorphicConnection,
      MeromorphicGaugeEquivConn C C₁ ∧ C₁.divisor = C.divisor ∧ Odd C₁.bundle.degree := by
    rcases Int.even_or_odd C.bundle.degree with ⟨k, hk⟩ | hodd
    · obtain ⟨C₁, h1, hD1, hdeg1⟩ := exists_conn_parity_flip_same_divisor C p hp
      refine ⟨C₁, h1, hD1, ?_⟩
      rcases hdeg1 with hdeg1 | hdeg1
      · exact ⟨k - 1, by omega⟩
      · exact ⟨k, by omega⟩
    · exact ⟨C, meromorphicGaugeEquivConn_refl C, rfl, hodd⟩
  -- Step 2: Birkhoff–Grothendieck + splitting gap bound gives `C₂` on `O(b - 1) ⊕ O(b)`
  obtain ⟨k₁, k₂, hkle, ⟨Φ⟩, hdeg1⟩ := C₁.bundle.exists_splitBundle_iso
  -- Swap `(k₁, k₂)` to `(k₂, k₁)` via the permutation matrix `!![0, 1; 1, 0]` so `a ≤ b`
  let swapGL : GL (Fin 2) (RatFunc ℂ) :=
    { val := !![0, 1; 1, 0], inv := !![0, 1; 1, 0]
      val_inv := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      inv_val := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }
  have hov0 : IsRegularOnOverlap (0 : RatFunc ℂ) := by
    rw [← map_zero RatFunc.C]; exact isRegularOnOverlap_const 0
  have hov1 : IsRegularOnOverlap (1 : RatFunc ℂ) := by
    rw [← map_one RatFunc.C]; exact isRegularOnOverlap_const 1
  let Φswap : Rank2BundleIso (splitBundle k₁ k₂) (splitBundle k₂ k₁) :=
    { mat0 := swapGL, matInf := swapGL
      mat0_mem := fun i j ↦ by
        rw [isRegularOnU0_def]
        fin_cases i <;> fin_cases j <;> [exact ⟨0, by simp [swapGL]⟩; exact ⟨1, by simp [swapGL]⟩;
          exact ⟨1, by simp [swapGL]⟩; exact ⟨0, by simp [swapGL]⟩]
      mat0_inv_mem := fun i j ↦ by
        rw [isRegularOnU0_def]
        fin_cases i <;> fin_cases j <;> [exact ⟨0, by simp [swapGL]⟩; exact ⟨1, by simp [swapGL]⟩;
          exact ⟨1, by simp [swapGL]⟩; exact ⟨0, by simp [swapGL]⟩]
      matInf_mem := fun i j ↦ by
        rw [isRegularOnUInf_def]
        fin_cases i <;> fin_cases j <;>
          [exact ⟨by simpa [swapGL] using hov0, by simp [swapGL]⟩;
           exact ⟨by simpa [swapGL] using hov1, by simp [swapGL]⟩;
           exact ⟨by simpa [swapGL] using hov1, by simp [swapGL]⟩;
           exact ⟨by simpa [swapGL] using hov0, by simp [swapGL]⟩]
      matInf_inv_mem := fun i j ↦ by
        rw [isRegularOnUInf_def]
        fin_cases i <;> fin_cases j <;>
          [exact ⟨by simpa [swapGL] using hov0, by simp [swapGL]⟩;
           exact ⟨by simpa [swapGL] using hov1, by simp [swapGL]⟩;
           exact ⟨by simpa [swapGL] using hov1, by simp [swapGL]⟩;
           exact ⟨by simpa [swapGL] using hov0, by simp [swapGL]⟩]
      compat := by
        apply Units.ext; ext i j
        simp only [Units.val_mul, splitBundle_cocycle_val]
        fin_cases i <;> fin_cases j <;>
          simp [swapGL, Matrix.mul_apply, Fin.sum_univ_two] }
  obtain ⟨C₂, hC₂_hol, hC₂_E, hC₂_D⟩ := exists_holomorphicGaugeEquiv_on_iso C₁ (Φ.trans Φswap)
  have hC₂_irr : C₂.IsIrreducible :=
    (meromorphicGaugeEquivConn_isIrreducible_iff (meromorphicGaugeEquivConn_trans hC₁_eq
      (holomorphicGaugeEquiv_imp_meromorphic hC₂_hol))).mp hirr
  have hC₂_degD : (C₂.divisor.sum fun _ n ↦ n) = 4 := by rw [hC₂_D, hC₁_D, hdegD]
  have hclass := splitBundle_classification_deg_four hC₂_E hkle hC₂_irr hC₂_degD
  rcases hC₁_odd with ⟨m, hm⟩
  have hk_eq : k₂ = m ∧ k₁ = m + 1 := by
    have := hclass.2.2.1 (m + 1) (by omega); omega
  have hC₂_E' : C₂.bundle = splitBundle (k₁ - 1) k₁ := by rw [hC₂_E, hk_eq.1, hk_eq.2]; simp
  -- Step 3: scalar twist by `O(-k₁)` supported at `p ∈ |D|` reaches `splitBundle (-1) 0`
  cases p with
  | coe a₀ =>
    have hp2 : 1 ≤ C₂.divisor (a₀ : OnePoint ℂ) := by rw [hC₂_D, hC₁_D]; exact hp
    let r₀ : RatFunc ℂ := (RatFunc.X - RatFunc.C a₀) ^ k₁
    have hr₀ : r₀ ≠ 0 := zpow_ne_zero k₁ (ratFunc_X_sub_C_ne_zero a₀)
    let rInf : RatFunc ℂ := ((RatFunc.X - RatFunc.C a₀) / RatFunc.X) ^ k₁
    have hrInf : rInf ≠ 0 := zpow_ne_zero k₁ (div_ne_zero (ratFunc_X_sub_C_ne_zero a₀) x_ne_zero)
    let G₀ : GL (Fin 2) (RatFunc ℂ) := scalarGL r₀ hr₀
    let GInf : GL (Fin 2) (RatFunc ℂ) := scalarGL rInf hrInf
    let Ω0' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := gaugeTransform G₀ C₂.omega0
    let ΩInf' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := gaugeTransform GInf C₂.omegaInf
    have hlog0 : ratFuncDeriv r₀ / r₀ = RatFunc.C (k₁ : ℂ) * (RatFunc.X - RatFunc.C a₀)⁻¹ := by
      dsimp only [r₀]
      rw [ratFuncDeriv_zpow_div _ (ratFunc_X_sub_C_ne_zero a₀) k₁, ratFuncDeriv_sub, ratFuncDeriv_X,
        ratFuncDeriv_C, sub_zero, one_div]
    have hlogInf : ratFuncDeriv rInf / rInf =
        RatFunc.C (k₁ : ℂ) * (RatFunc.C a₀ / (RatFunc.X * (RatFunc.X - RatFunc.C a₀))) := by
      dsimp only [rInf]
      rw [ratFuncDeriv_zpow_div _ (div_ne_zero (ratFunc_X_sub_C_ne_zero a₀) x_ne_zero) k₁,
        ratFuncDeriv_div, ratFuncDeriv_sub, ratFuncDeriv_X, ratFuncDeriv_C, sub_zero, one_mul,
        mul_one]
      have hxa := ratFunc_X_sub_C_ne_zero a₀
      field_simp [x_ne_zero, hxa]; ring
    have hcoc_eq : GInf⁻¹ * C₂.bundle.cocycle = (splitBundle (-1) 0).cocycle * G₀⁻¹ := by
      rw [hC₂_E']; apply Units.ext; ext i j
      have hrat_inv : rInf⁻¹ = (RatFunc.X : RatFunc ℂ) ^ k₁ * r₀⁻¹ := by
        dsimp only [rInf, r₀]; rw [div_zpow, inv_div, div_eq_mul_inv]
      simp only [Units.val_mul, splitBundle_cocycle_val]
      fin_cases i <;> fin_cases j <;>
        simp only [GInf, G₀, scalarGL, Units.inv_mk, Matrix.mul_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.reduceEq, smul_eq_mul, mul_zero,
          zero_mul, add_zero, zero_add, mul_one, hrat_inv]
      · rw [mul_comm ((RatFunc.X : RatFunc ℂ) ^ k₁) r₀⁻¹, mul_assoc, ← zpow_add₀ x_ne_zero]
        have h1 : k₁ + -(k₁ - 1) = -(-1) := by omega
        rw [h1]; ring
      · rw [mul_comm ((RatFunc.X : RatFunc ℂ) ^ k₁) r₀⁻¹, mul_assoc, ← zpow_add₀ x_ne_zero]
        have h1 : k₁ + -k₁ = -(0 : ℤ) := by omega
        rw [h1]; ring
    let C₃ : Rank2MeromorphicConnection :=
      { bundle := splitBundle (-1) 0
        divisor := C₂.divisor
        omega0 := Ω0'
        omegaInf := ΩInf'
        compat := by
          dsimp only [Ω0', ΩInf']; rw [C₂.compat, ← gaugeTransform_mul, ← gaugeTransform_mul]
          congr 1
          calc C₂.bundle.cocycle * G₀
              = GInf * (GInf⁻¹ * C₂.bundle.cocycle) * G₀ := by group
            _ = GInf * ((splitBundle (-1) 0).cocycle * G₀⁻¹) * G₀ := by rw [hcoc_eq]
            _ = GInf * (splitBundle (-1) 0).cocycle := by group
        pole_bound_finite := fun z i j ↦ by
          dsimp only [Ω0', G₀]; rw [gaugeTransform_scalarGL, hlog0]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij; simp only [Matrix.one_apply_eq, mul_one]
            refine ratFuncOneForm_order_add_ge (C₂.pole_bound_finite z i i)
              (ratFuncOneForm_order_C_mul_ge _ ?_)
            rw [ratFuncOneForm_order_inv_X_sub_finite]
            split_ifs with hza
            · subst hza
              have hp2' : (1 : ℤ) ≤ (C₂.divisor (z : OnePoint ℂ) : ℤ) := Nat.one_le_cast.mpr hp2
              exact WithTop.coe_le_coe.mpr
                (by change -(C₂.divisor (z : OnePoint ℂ) : ℤ) ≤ -1; omega)
            · exact WithTop.coe_le_coe.mpr (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _))
          · simp only [Matrix.one_apply_ne hij, mul_zero, add_zero]
            exact C₂.pole_bound_finite z i j
        pole_bound_infty := fun i j ↦ by
          dsimp only [ΩInf', GInf]; rw [gaugeTransform_scalarGL, hlogInf]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij; simp only [Matrix.one_apply_eq, mul_one]
            exact ratFuncOneForm_order_add_ge (C₂.pole_bound_infty i i)
              (ratFuncOneForm_order_C_mul_ge _
                (le_trans (WithTop.coe_le_coe.mpr (Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _)))
                  (ratFuncOneForm_order_ratio_deriv_infty a₀)))
          · simp only [Matrix.one_apply_ne hij, mul_zero, add_zero]
            exact C₂.pole_bound_infty i j }
    refine ⟨C₃, meromorphicGaugeEquivConn_trans hC₁_eq (meromorphicGaugeEquivConn_trans
      (holomorphicGaugeEquiv_imp_meromorphic hC₂_hol)
      ((meromorphicGaugeEquivConn_def C₂ C₃).mpr
        ⟨G₀⁻¹, GInf⁻¹, hcoc_eq, gaugeTransform_inv_eq rfl, gaugeTransform_inv_eq rfl⟩)), rfl,
      by rw [show C₃.divisor = C₂.divisor from rfl, hC₂_D, hC₁_D]⟩
  | infty =>
    have hp2 : 1 ≤ C₂.divisor ∞ := by rw [hC₂_D, hC₁_D]; exact hp
    let rInf : RatFunc ℂ := (RatFunc.X : RatFunc ℂ) ^ (-k₁)
    have hrInf : rInf ≠ 0 := zpow_ne_zero (-k₁) x_ne_zero
    let GInf : GL (Fin 2) (RatFunc ℂ) := scalarGL rInf hrInf
    let ΩInf' : Matrix (Fin 2) (Fin 2) (RatFunc ℂ) := gaugeTransform GInf C₂.omegaInf
    have hlogInf : ratFuncDeriv rInf / rInf =
        RatFunc.C ((-k₁ : ℤ) : ℂ) * (RatFunc.X : RatFunc ℂ)⁻¹ := by
      dsimp only [rInf]; rw [ratFuncDeriv_zpow_div _ x_ne_zero (-k₁), ratFuncDeriv_X, one_div]
    have hcoc_eq : GInf⁻¹ * C₂.bundle.cocycle = (splitBundle (-1) 0).cocycle * 1 := by
      rw [hC₂_E', mul_one]; apply Units.ext; ext i j
      have hri : rInf⁻¹ = (RatFunc.X : RatFunc ℂ) ^ k₁ := by
        dsimp only [rInf]; rw [← _root_.zpow_neg, neg_neg]
      simp only [Units.val_mul, splitBundle_cocycle_val]
      fin_cases i <;> fin_cases j <;>
        simp only [GInf, scalarGL, Units.inv_mk, Matrix.mul_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.reduceEq, smul_eq_mul, mul_zero,
          zero_mul, add_zero, zero_add, mul_one, hri, ← zpow_add₀ x_ne_zero]
      · congr 1; omega
      · congr 1; omega
    let C₃ : Rank2MeromorphicConnection :=
      { bundle := splitBundle (-1) 0
        divisor := C₂.divisor
        omega0 := C₂.omega0
        omegaInf := ΩInf'
        compat := by
          dsimp only [ΩInf']; rw [C₂.compat, ← gaugeTransform_mul]
          congr 1; calc C₂.bundle.cocycle = GInf * (GInf⁻¹ * C₂.bundle.cocycle) := by group
            _ = GInf * ((splitBundle (-1) 0).cocycle * 1) := by rw [hcoc_eq]
            _ = GInf * (splitBundle (-1) 0).cocycle := by group
        pole_bound_finite := C₂.pole_bound_finite
        pole_bound_infty := fun i j ↦ by
          dsimp only [ΩInf', GInf]; rw [gaugeTransform_scalarGL, hlogInf]
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij; simp only [Matrix.one_apply_eq, mul_one]
            have hp2' : (1 : ℤ) ≤ (C₂.divisor ∞ : ℤ) := Nat.one_le_cast.mpr hp2
            exact ratFuncOneForm_order_add_ge (C₂.pole_bound_infty i i)
              (ratFuncOneForm_order_C_mul_ge _
                (le_trans (WithTop.coe_le_coe.mpr (by change -(C₂.divisor ∞ : ℤ) ≤ -1; omega))
                  ratFuncOneForm_order_inv_X_infty))
          · simp only [Matrix.one_apply_ne hij, mul_zero, add_zero]
            exact C₂.pole_bound_infty i j }
    refine ⟨C₃, meromorphicGaugeEquivConn_trans hC₁_eq (meromorphicGaugeEquivConn_trans
      (holomorphicGaugeEquiv_imp_meromorphic hC₂_hol)
      ((meromorphicGaugeEquivConn_def C₂ C₃).mpr
        ⟨1, GInf⁻¹, hcoc_eq, by simp [C₃], gaugeTransform_inv_eq rfl⟩)), rfl,
      by rw [show C₃.divisor = C₂.divisor from rfl, hC₂_D, hC₁_D]⟩

end Prop113

end Papers.arxiv_2511_04561
