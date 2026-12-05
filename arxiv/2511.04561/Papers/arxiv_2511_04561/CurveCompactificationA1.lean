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

public import PaperLib.AlgebraicGeometry.DuVal.Basic
public import Papers.arxiv_2511_04561.CurveCompactification

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination

/-!
# `A₁` Du Val Singularity, Discrepancy `0`, and Introduction Theorem A (`Section 4.1`)

Formalization of Proposition 4.7 (`\label{Msing}`, lines 931–944) and Introduction Theorem A
(`\label{A}`, lines 258–260) of Mattia Morbello's paper `arXiv:2511.04561` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open AlgebraicGeometry MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2511_04561

noncomputable section

/-! ### Section 4: `A₁` Du Val Singularity and Discrepancy `0` (Proposition 4.7) -/

/-- Dehomogenized ideal on the affine chart `{Z₀ = 1}` of `BarM ⊂ ℙ⁵_ℂ` in
`ℂ[z₁, z₂, z₃, z₄, z₅]`. -/
def barMChartIdeal : Ideal (MvPolynomial (Fin 5) ℂ) :=
  Ideal.span
    { MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2,
      MvPolynomial.X 0 * MvPolynomial.X 4 - MvPolynomial.X 1 * MvPolynomial.X 3,
      MvPolynomial.X 1 * MvPolynomial.X 4 - MvPolynomial.X 2 * MvPolynomial.X 3,
      MvPolynomial.X 3 + MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 1 ^ 2,
      MvPolynomial.X 4 + MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1 * MvPolynomial.X 2 }

theorem barMChartIdeal_def :
    barMChartIdeal = Ideal.span
      { MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2,
        MvPolynomial.X 0 * MvPolynomial.X 4 - MvPolynomial.X 1 * MvPolynomial.X 3,
        MvPolynomial.X 1 * MvPolynomial.X 4 - MvPolynomial.X 2 * MvPolynomial.X 3,
        MvPolynomial.X 3 + MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 1 ^ 2,
        MvPolynomial.X 4 + MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1 * MvPolynomial.X 2 } := by rfl

/-- Coordinate ring of the affine chart `{Z₀ ≠ 0}` of `BarM ⊂ ℙ⁵_ℂ` around `pSing`. -/
abbrev barMChartZ0Ring : Type := MvPolynomial (Fin 5) ℂ ⧸ barMChartIdeal

/-- Quadric cone equation `z₁ z₃ - z₂² ∈ ℂ[z₁, z₂, z₃]` of the `A₁` singularity. -/
def a1QuadricPoly : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2

theorem a1QuadricPoly_def :
    a1QuadricPoly = MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 := by rfl

/-- Reduced 3-variable coordinate ring `ℂ[z₁, z₂, z₃] / (z₁ z₃ - z₂²)` of `BarM` near `pSing`. -/
abbrev barMChartRing : Type :=
  MvPolynomial (Fin 3) ℂ ⧸ Ideal.span ({a1QuadricPoly} : Set (MvPolynomial (Fin 3) ℂ))

/-- Canonical Du Val `A₁` coordinate ring `ℂ[X₀, X₁, X₂] / (duValPoly ℂ (.A 1))`. -/
abbrev duValA1Ring : Type :=
  MvPolynomial (Fin 3) ℂ ⧸
    Ideal.span ({AlgebraicGeometry.duValPoly (R := ℂ) (.A 1)} : Set (MvPolynomial (Fin 3) ℂ))

/-- Explicit `ℂ`-algebra isomorphism eliminating `z₄ = z₂² - z₁ z₂` and `z₅ = z₂ z₃ - z₂²` on
the affine chart `{Z₀ = 1}` of `BarM`: `barMChartZ0Ring ≃ₐ[ℂ] barMChartRing`. -/
def barMChartZ0RingEquivChartRing : barMChartZ0Ring ≃ₐ[ℂ] barMChartRing :=
  let qI : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {a1QuadricPoly}
  let mk3 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] barMChartRing := Ideal.Quotient.mkₐ ℂ qI
  let mk5 : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] barMChartZ0Ring := Ideal.Quotient.mkₐ ℂ barMChartIdeal
  let fPoly : MvPolynomial (Fin 5) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.aeval
      ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
        MvPolynomial.X 1 ^ 2 - MvPolynomial.X 0 * MvPolynomial.X 1,
        MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2]
  let gPoly : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 5) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
  have hf : ∀ p ∈ barMChartIdeal, (mk3.comp fPoly) p = 0 := by
    have hle : barMChartIdeal ≤ RingHom.ker (mk3.comp fPoly).toRingHom := by
      rw [barMChartIdeal_def, Ideal.span_le]; intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change mk3 (fPoly p) = 0
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · rw [show fPoly _ = a1QuadricPoly by simp [fPoly, a1QuadricPoly]]
        exact Ideal.subset_span (Set.mem_singleton _)
      · rw [show fPoly _ = MvPolynomial.X 1 * a1QuadricPoly by simp [fPoly, a1QuadricPoly]; ring]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · rw [show fPoly _ = MvPolynomial.X 1 * a1QuadricPoly by simp [fPoly, a1QuadricPoly]; ring]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · rw [show fPoly _ = 0 by simp [fPoly]]; exact Ideal.zero_mem _
      · rw [show fPoly _ = 0 by simp [fPoly]]; exact Ideal.zero_mem _
    exact fun p hp ↦ hle hp
  have hg : ∀ p ∈ qI, (mk5.comp gPoly) p = 0 := by
    have hle : qI ≤ RingHom.ker (mk5.comp gPoly).toRingHom := by
      rw [Ideal.span_le]; rintro p rfl
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change mk5 (gPoly a1QuadricPoly) = 0
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
        show gPoly a1QuadricPoly = MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 by
          simp [gPoly, a1QuadricPoly], barMChartIdeal_def]
      exact Ideal.subset_span (by simp)
    exact fun p hp ↦ hle hp
  let toF := Ideal.Quotient.liftₐ barMChartIdeal (mk3.comp fPoly) hf
  let invF := Ideal.Quotient.liftₐ qI (mk5.comp gPoly) hg
  have hcompL : (invF.comp toF).comp mk5 = mk5 := by
    apply MvPolynomial.algHom_ext; intro i
    change mk5 (gPoly (fPoly (MvPolynomial.X i))) = mk5 (MvPolynomial.X i)
    fin_cases i
    · simp [fPoly, gPoly]
    · simp [fPoly, gPoly]
    · simp [fPoly, gPoly]
    · simp only [mk5, Ideal.Quotient.mkₐ_eq_mk]; rw [Ideal.Quotient.eq]
      change gPoly (fPoly (MvPolynomial.X 3)) - MvPolynomial.X 3 ∈ barMChartIdeal
      rw [show gPoly (fPoly (MvPolynomial.X 3)) - MvPolynomial.X 3 =
        -(MvPolynomial.X 3 + MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 1 ^ 2) by
        simp [fPoly, gPoly]; ring]
      exact Submodule.neg_mem _ (Ideal.subset_span (by simp))
    · simp only [mk5, Ideal.Quotient.mkₐ_eq_mk]; rw [Ideal.Quotient.eq]
      change gPoly (fPoly (MvPolynomial.X 4)) - MvPolynomial.X 4 ∈ barMChartIdeal
      rw [show gPoly (fPoly (MvPolynomial.X 4)) - MvPolynomial.X 4 =
        -(MvPolynomial.X 4 + MvPolynomial.X 1 ^ 2 - MvPolynomial.X 1 * MvPolynomial.X 2) by
        simp [fPoly, gPoly]; ring]
      exact Submodule.neg_mem _ (Ideal.subset_span (by simp))
  have hcompR : (toF.comp invF).comp mk3 = mk3 := by
    apply MvPolynomial.algHom_ext; intro i
    change mk3 (fPoly (gPoly (MvPolynomial.X i))) = mk3 (MvPolynomial.X i)
    fin_cases i <;> simp [fPoly, gPoly]
  AlgEquiv.ofAlgHom toF invF
    (Ideal.Quotient.algHom_ext ℂ hcompR) (Ideal.Quotient.algHom_ext ℂ hcompL)

/-- **Proposition 4.7 (`A₁` Du Val isomorphism):** Explicit `ℂ`-algebra isomorphism
`ℂ[z₁, z₂, z₃] / (z₁ z₃ - z₂²) ≃ₐ[ℂ] ℂ[X₀, X₁, X₂] / (duValPoly ℂ (.A 1))`
via `z₁ ↦ X₀ + i X₁`, `z₂ ↦ i X₂`, `z₃ ↦ X₀ - i X₁`. -/
def barMChartRingEquivDuValA1 : barMChartRing ≃ₐ[ℂ] duValA1Ring :=
  let I1 : Ideal (MvPolynomial (Fin 3) ℂ) := Ideal.span {a1QuadricPoly}
  let I2 : Ideal (MvPolynomial (Fin 3) ℂ) :=
    Ideal.span {AlgebraicGeometry.duValPoly (R := ℂ) (.A 1)}
  let mk1 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] barMChartRing := Ideal.Quotient.mkₐ ℂ I1
  let mk2 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] duValA1Ring := Ideal.Quotient.mkₐ ℂ I2
  let fPoly : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.aeval
      ![MvPolynomial.X 0 + C Complex.I * MvPolynomial.X 1,
        C Complex.I * MvPolynomial.X 2,
        MvPolynomial.X 0 - C Complex.I * MvPolynomial.X 1]
  let gPoly : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.aeval
      ![C (1 / 2 : ℂ) * (MvPolynomial.X 0 + MvPolynomial.X 2),
        C (-Complex.I / 2 : ℂ) * (MvPolynomial.X 0 - MvPolynomial.X 2),
        C (-Complex.I : ℂ) * MvPolynomial.X 1]
  have hI2 : C Complex.I ^ 2 = (-1 : MvPolynomial (Fin 3) ℂ) := by
    rw [← C_pow, Complex.I_sq, map_neg, map_one]
  have hfPoly : fPoly a1QuadricPoly = AlgebraicGeometry.duValPoly (R := ℂ) (.A 1) := by
    rw [a1QuadricPoly_def, AlgebraicGeometry.duValPoly_A]
    simp only [fPoly, map_sub, map_mul, map_pow, aeval_X, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination -(MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2) * hI2
  have hgPoly : gPoly (AlgebraicGeometry.duValPoly (R := ℂ) (.A 1)) = a1QuadricPoly := by
    rw [a1QuadricPoly_def, AlgebraicGeometry.duValPoly_A]
    simp only [gPoly, map_add, map_pow, aeval_X, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    have h1 : C (1 / 2 : ℂ) ^ 2 = (C (1 / 4 : ℂ) : MvPolynomial (Fin 3) ℂ) := by
      rw [← C_pow]; norm_num
    have h2 : C (-Complex.I / 2 : ℂ) ^ 2 = (C (-1 / 4 : ℂ) : MvPolynomial (Fin 3) ℂ) := by
      rw [← C_pow]; congr 1
      calc (-Complex.I / 2) ^ 2 = Complex.I ^ 2 / 4 := by ring
        _ = -1 / 4 := by rw [Complex.I_sq]
    have h3 : C (-Complex.I : ℂ) ^ 2 = (-1 : MvPolynomial (Fin 3) ℂ) := by
      rw [← C_pow, neg_sq, Complex.I_sq, map_neg, map_one]
    have h4 : (C (1 / 4 : ℂ) : MvPolynomial (Fin 3) ℂ) + C (-1 / 4 : ℂ) = 0 := by
      rw [← C_add]; norm_num
    have h5 : (2 : MvPolynomial (Fin 3) ℂ) * C (1 / 4 : ℂ) - 2 * C (-1 / 4 : ℂ) = 1 := by
      rw [show (2 : MvPolynomial (Fin 3) ℂ) = C 2 from (map_ofNat C 2).symm,
        ← C_mul, ← C_mul, ← C_sub]; norm_num
    linear_combination (MvPolynomial.X 0 + MvPolynomial.X 2) ^ 2 * h1 +
      (MvPolynomial.X 0 - MvPolynomial.X 2) ^ 2 * h2 + MvPolynomial.X 1 ^ 2 * h3 +
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 2 ^ 2) * h4 +
      MvPolynomial.X 0 * MvPolynomial.X 2 * h5
  have hf : ∀ p ∈ I1, (mk2.comp fPoly) p = 0 := by
    have hle : I1 ≤ RingHom.ker (mk2.comp fPoly).toRingHom := by
      rw [Ideal.span_le]; rintro p rfl
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change mk2 (fPoly a1QuadricPoly) = 0
      rw [hfPoly, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    exact fun p hp ↦ hle hp
  have hg : ∀ p ∈ I2, (mk1.comp gPoly) p = 0 := by
    have hle : I2 ≤ RingHom.ker (mk1.comp gPoly).toRingHom := by
      rw [Ideal.span_le]; rintro p rfl
      rw [SetLike.mem_coe, RingHom.mem_ker]
      change mk1 (gPoly (AlgebraicGeometry.duValPoly (R := ℂ) (.A 1))) = 0
      rw [hgPoly, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (Set.mem_singleton _)
    exact fun p hp ↦ hle hp
  let toF := Ideal.Quotient.liftₐ I1 (mk2.comp fPoly) hf
  let invF := Ideal.Quotient.liftₐ I2 (mk1.comp gPoly) hg
  have hcompR : (toF.comp invF).comp mk2 = mk2 := by
    apply MvPolynomial.algHom_ext; intro i
    change mk2 (fPoly (gPoly (MvPolynomial.X i))) = mk2 (MvPolynomial.X i)
    congr 1; fin_cases i
    · change fPoly (gPoly (MvPolynomial.X 0)) = MvPolynomial.X 0
      simp only [fPoly, gPoly, aeval_X, map_mul, map_add, aeval_C, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        MvPolynomial.algebraMap_eq]
      have h2 : (C (1 / 2 : ℂ) : MvPolynomial (Fin 3) ℂ) * 2 = 1 := by
        rw [show (2 : MvPolynomial (Fin 3) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
      linear_combination MvPolynomial.X 0 * h2
    · change fPoly (gPoly (MvPolynomial.X 1)) = MvPolynomial.X 1
      simp only [fPoly, gPoly, aeval_X, map_mul, map_sub, aeval_C, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, MvPolynomial.algebraMap_eq]
      have h2 : (C (-Complex.I / 2 : ℂ) : MvPolynomial (Fin 3) ℂ) * (2 * C Complex.I) = 1 := by
        rw [show (2 : MvPolynomial (Fin 3) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul, ← C_mul]
        have : (-Complex.I / 2) * (2 * Complex.I) = 1 := by
          calc (-Complex.I / 2) * (2 * Complex.I) = -(Complex.I ^ 2) := by ring
            _ = 1 := by rw [Complex.I_sq]; ring
        rw [this, map_one]
      linear_combination MvPolynomial.X 1 * h2
    · change fPoly (gPoly (MvPolynomial.X 2)) = MvPolynomial.X 2
      simp only [fPoly, gPoly, aeval_X, map_mul, aeval_C, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        MvPolynomial.algebraMap_eq]
      have h2 : (C (-Complex.I : ℂ) : MvPolynomial (Fin 3) ℂ) * C Complex.I = 1 := by
        rw [← C_mul]
        have : (-Complex.I) * Complex.I = 1 := by
          calc (-Complex.I) * Complex.I = -(Complex.I ^ 2) := by ring
            _ = 1 := by rw [Complex.I_sq]; ring
        rw [this, map_one]
      linear_combination MvPolynomial.X 2 * h2
  have hcompL : (invF.comp toF).comp mk1 = mk1 := by
    have hcP : (C (1 / 2 : ℂ) : MvPolynomial (Fin 3) ℂ) +
        C Complex.I * C (-Complex.I / 2 : ℂ) = 1 := by
      rw [← C_mul, ← C_add]
      have : (1 / 2 : ℂ) + Complex.I * (-Complex.I / 2) = 1 := by
        calc (1 / 2 : ℂ) + Complex.I * (-Complex.I / 2) = (1 - Complex.I ^ 2) / 2 := by ring
          _ = 1 := by rw [Complex.I_sq]; norm_num
      rw [this, map_one]
    have hcM : (C (1 / 2 : ℂ) : MvPolynomial (Fin 3) ℂ) -
        C Complex.I * C (-Complex.I / 2 : ℂ) = 0 := by
      rw [← C_mul, ← C_sub]
      have : (1 / 2 : ℂ) - Complex.I * (-Complex.I / 2) = 0 := by
        calc (1 / 2 : ℂ) - Complex.I * (-Complex.I / 2) = (1 + Complex.I ^ 2) / 2 := by ring
          _ = 0 := by rw [Complex.I_sq]; norm_num
      rw [this, map_zero]
    apply MvPolynomial.algHom_ext; intro i
    change mk1 (gPoly (fPoly (MvPolynomial.X i))) = mk1 (MvPolynomial.X i)
    congr 1; fin_cases i
    · change gPoly (fPoly (MvPolynomial.X 0)) = MvPolynomial.X 0
      simp only [fPoly, gPoly, aeval_X, map_add, map_mul, aeval_C, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, MvPolynomial.algebraMap_eq]
      linear_combination MvPolynomial.X 0 * hcP + MvPolynomial.X 2 * hcM
    · change gPoly (fPoly (MvPolynomial.X 1)) = MvPolynomial.X 1
      simp only [fPoly, gPoly, aeval_X, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_mul, aeval_C,
        MvPolynomial.algebraMap_eq]
      have h2 : (C Complex.I : MvPolynomial (Fin 3) ℂ) * C (-Complex.I : ℂ) = 1 := by
        rw [← C_mul]
        have : Complex.I * (-Complex.I) = 1 := by
          calc Complex.I * (-Complex.I) = -(Complex.I ^ 2) := by ring
            _ = 1 := by rw [Complex.I_sq]; ring
        rw [this, map_one]
      linear_combination MvPolynomial.X 1 * h2
    · change gPoly (fPoly (MvPolynomial.X 2)) = MvPolynomial.X 2
      simp only [fPoly, gPoly, aeval_X, map_sub, map_mul, aeval_C, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, MvPolynomial.algebraMap_eq]
      linear_combination MvPolynomial.X 0 * hcM + MvPolynomial.X 2 * hcP
  AlgEquiv.ofAlgHom toF invF
    (Ideal.Quotient.algHom_ext ℂ hcompR) (Ideal.Quotient.algHom_ext ℂ hcompL)

/-- Complete `ℂ`-algebra isomorphism from the affine chart `{Z₀ = 1}` of `BarM ⊂ ℙ⁵_ℂ` to the
canonical Du Val `A₁` quotient `ℂ[X₀, X₁, X₂] / (duValPoly ℂ (.A 1))`. -/
def barMChartZ0RingEquivDuValA1 : barMChartZ0Ring ≃ₐ[ℂ] duValA1Ring :=
  barMChartZ0RingEquivChartRing.trans barMChartRingEquivDuValA1

theorem barMChartZ0RingEquivDuValA1_def :
    barMChartZ0RingEquivDuValA1 =
      barMChartZ0RingEquivChartRing.trans barMChartRingEquivDuValA1 := by rfl

/-- Direct isolated-singularity check via `isSingularAt`: the quadric cone
`z₁ z₃ - z₂² = 0` is singular at the origin `0` and smooth everywhere else. -/
theorem a1QuadricPoly_isSingularAt_iff (v : Fin 3 → ℂ) :
    isSingularAt a1QuadricPoly v ↔ v = 0 := by
  rw [isSingularAt_fin3_iff, a1QuadricPoly_def]
  have hp0 : MvPolynomial.pderiv (0 : Fin 3)
      (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℂ) =
      MvPolynomial.X 2 := by
    simp [MvPolynomial.pderiv_X, pow_two]
  have hp1 : MvPolynomial.pderiv (1 : Fin 3)
      (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℂ) =
      -(2 * MvPolynomial.X 1) := by
    simp [MvPolynomial.pderiv_X, pow_two]; ring
  have hp2 : MvPolynomial.pderiv (2 : Fin 3)
      (MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℂ) =
      MvPolynomial.X 0 := by
    simp [MvPolynomial.pderiv_X, pow_two]
  rw [hp0, hp1, hp2]
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_neg, eval_ofNat]
  constructor
  · rintro ⟨-, hv2, hv1, hv0⟩
    have hv1' : v 1 = 0 := by
      have h : (2 : ℂ) * v 1 = 0 := by linear_combination -hv1
      exact (mul_eq_zero.mp h).resolve_left two_ne_zero
    funext i; fin_cases i
    · exact hv0
    · exact hv1'
    · exact hv2
  · rintro rfl; simp

/-- The canonical Du Val `A₁` polynomial `duValPoly ℂ (.A 1)` has `0` as its unique isolated
singular point. -/
theorem duValA1_isSingularAt_iff (v : Fin 3 → ℂ) :
    isSingularAt (AlgebraicGeometry.duValPoly (R := ℂ) (.A 1)) v ↔ v = 0 := by
  rw [isSingularAt_iff]
  exact AlgebraicGeometry.eval_duValPoly_and_pderiv_eq_zero_iff (by decide) v

/-- Discrepancy equation (`main.tex` L940–943) for `K_{M̃} = π^* K_{M̄} + α A_∞`: intersecting
both sides with `A_∞` yields `(K_{M̃} · A_∞) = 0 + α · (A_∞²)`. -/
def aInfDiscrepancyEq (α : ℚ) : Prop :=
  (picMTildeForm picMTildeCanonical picMtAInf : ℚ) =
    0 + α * (picMTildeForm picMtAInf picMtAInf : ℚ)

theorem aInfDiscrepancyEq_def (α : ℚ) :
    aInfDiscrepancyEq α =
      ((picMTildeForm picMTildeCanonical picMtAInf : ℚ) =
        0 + α * (picMTildeForm picMtAInf picMtAInf : ℚ)) := by rfl

/-- The discrepancy of the contraction `π : M̃ → M̄` along `A_∞` is uniquely `α = 0`
(`main.tex` L940–944). -/
theorem aInfDiscrepancyEq_iff (α : ℚ) : aInfDiscrepancyEq α ↔ α = 0 := by
  rw [aInfDiscrepancyEq_def, picMTildeForm_canonical_AInf, picMTildeForm_AInf_self]
  norm_num

/-- **Proposition 4.7 (`\label{Msing}`):** `M̄` has an isolated strictly canonical singularity
of `A₁` Du Val type (canonical since discrepancy `α = 0 ≥ 0`, non-terminal since `¬ (0 < α)`). -/
theorem prop_4_7_barM_strictlyCanonical_A1 :
    picMTildeCanonical =
      (-2 : ℤ) • (picMtQ0 + picMtA0) - picMtB01 - picMtBInf0 + picMtBInfInf ∧
    picMTildeForm picMTildeCanonical picMtAInf = 0 ∧
    picMTildeForm picMtAInf picMtAInf = -2 ∧
    (∀ α : ℚ, aInfDiscrepancyEq α ↔ α = 0) ∧
    (∃! α : ℚ, aInfDiscrepancyEq α) ∧
    (∀ α : ℚ, aInfDiscrepancyEq α → 0 ≤ α ∧ ¬ (0 < α)) ∧
    Nonempty (barMChartZ0Ring ≃ₐ[ℂ] duValA1Ring) ∧
    Nonempty (barMChartRing ≃ₐ[ℂ] duValA1Ring) ∧
    (∀ v : Fin 3 → ℂ, isSingularAt a1QuadricPoly v ↔ v = 0) :=
  ⟨picMTildeCanonical_eq_paper_formula,
   picMTildeForm_canonical_AInf,
   picMTildeForm_AInf_self,
   aInfDiscrepancyEq_iff,
   ⟨0, (aInfDiscrepancyEq_iff 0).mpr rfl, fun α h ↦ (aInfDiscrepancyEq_iff α).mp h⟩,
   fun α h ↦ by rw [(aInfDiscrepancyEq_iff α).mp h]; exact ⟨le_rfl, lt_irrefl 0⟩,
   ⟨barMChartZ0RingEquivDuValA1⟩,
   ⟨barMChartRingEquivDuValA1⟩,
   a1QuadricPoly_isSingularAt_iff⟩

/-! ### Section 5: Introduction Theorem A (`\label{A}`) -/

/-- **Introduction Theorem A (`\label{A}`, `main.tex` lines 258–260):**
The compactification `M̄` (`BarM ⊂ ℙ⁵_ℂ`) of the moduli space of rational irregular curves is
isomorphic to the singular surface obtained by contracting the unique effective `(-2)`-curve
`A_∞` in the degree-5 weak del Pezzo surface `M̃`; the resulting singularity at `pSing` is an
isolated strictly canonical Du Val singularity of `A₁`-type (discrepancy `α = 0`). -/
theorem intro_theorem_A :
    picMTildeForm picMTildeCanonical picMTildeCanonical = 5 ∧
    picMTildeForm picMtAInf picMtAInf = -2 ∧
    picMTildeForm picMTildeCanonical picMtAInf = 0 ∧
    (∀ v : PicMTilde,
      picMTildeForm v v = -2 → picMTildeForm picMTildeCanonical v = 0 →
      IsEffectiveClassMTilde v → v = picMtAInf) ∧
    BarM = barMQuadricLocus ∧
    (∀ y : BlowupMTilde, anticanonicalMap y = pSing ↔ y ∈ mtAInf) ∧
    Set.BijOn anticanonicalMap (mtAInfᶜ) (BarM \ {pSing}) ∧
    Nonempty (Quotient contractAInfSetoid ≃ BarM) ∧
    Nonempty (Quotient p1p2Setoid ≃ BarM) ∧
    Nonempty (barMChartZ0Ring ≃ₐ[ℂ] duValA1Ring) ∧
    (∀ v : Fin 3 → ℂ, isSingularAt a1QuadricPoly v ↔ v = 0) ∧
    (∀ α : ℚ, aInfDiscrepancyEq α ↔ α = 0) :=
  ⟨picMTildeForm_canonical_self,
   picMTildeForm_AInf_self,
   picMTildeForm_canonical_AInf,
   picMtAInf_unique_effective_root,
   BarM_eq_barMQuadricLocus,
   anticanonicalMap_eq_pSing_iff,
   anticanonicalMap_bijOn_compl_AInf,
   ⟨contractAInfQuotientEquivBarM⟩,
   ⟨markedConicCompactEquivBarM⟩,
   ⟨barMChartZ0RingEquivDuValA1⟩,
   a1QuadricPoly_isSingularAt_iff,
   aInfDiscrepancyEq_iff⟩

end

end Papers.arxiv_2511_04561
