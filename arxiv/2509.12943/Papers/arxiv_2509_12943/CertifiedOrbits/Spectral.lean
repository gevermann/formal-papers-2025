module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayanho Biswas, Soumitro Banerjee, Viktor
   Avrutin, Iryna Sushko, "Doubling bifurcations of invariant closed curves in 3D maps",
   arXiv:2509.12943 (v1), https://arxiv.org/abs/2509.12943v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12943.CertifiedOrbits.Basic
public import Papers.arxiv_2509_12943.InvariantCurves.ResonantScenarios
public import PaperLib.Dynamics.DiscreteStability.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Certified CRH, Spectral Root-Isolation, and Block-Focus Certifiers

This module provides 3D cubic characteristic-polynomial arithmetic on `ScaledMat3`, the
Cayley–Routh–Hurwitz (CRH) attraction certifier, 4-node and 6-node real spectral root-isolation
certifiers, and block-triangular complex-focus attracting/saddle certifiers under standard Lean
axioms.

## Main declarations

* Cubic `charpoly` & `ScaledMat3` invariants: `minor2Sum`, `charpoly_fin_three`, `ScaledMat3.trace`,
  `ScaledMat3.minor2Sum`, `ScaledMat3.det`, `ScaledMat3.charpolyAt`, `ScaledMat3.blockDet2`,
  `ScaledMat3.blockDisc`, `ScaledMat3.crhA3`, `ScaledMat3.crhA2`, `ScaledMat3.crhA1`,
  `ScaledMat3.crhA0`, `ScaledMat3.crhH`.
* Spectral & CRH certifiers: `isDiscreteAttractingPt_of_ivCRH`, `monic_cubic_eq_prod_of_roots`,
  `exists_three_real_roots_of_signs`, `avoidsPMOneScaled`, `isDiscreteAttractingPt_of_ivCharpoly`,
  `isDiscreteSaddlePt_of_ivCharpoly`, `hasThreeRealMultipliers_of_ivCharpoly4`,
  `hasThreeRealMultipliers_of_ivCharpoly6`, `isDiscreteAttractingPt_and_focus_of_ivBlockZero12`,
  `isDiscreteSaddlePt_and_focus_of_ivBlockZero12`.

## Source correspondence

* Rigorous spectral and stability verification supporting Sections 4 and 5 of S. Biswas,
  S. Banerjee, V. Avrutin, I. Sushko, *Doubling bifurcations of invariant closed curves in 3D
  maps*, `arXiv:2509.12943v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_12943

open Dynamics Polynomial

private lemma ivScaleNat_real_eq : ((ivScaleNat : ℕ) : ℝ) = (ivScale : ℝ) := rfl

/-- Sum of principal $2 \times 2$ minors of a $3 \times 3$ real matrix `A`. -/
def minor2Sum (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
    (A 1 1 * A 2 2 - A 1 2 * A 2 1)
lemma minor2Sum_def (A : Matrix (Fin 3) (Fin 3) ℝ) : minor2Sum A =
    (A 0 0 * A 1 1 - A 0 1 * A 1 0) + (A 0 0 * A 2 2 - A 0 2 * A 2 0) +
      (A 1 1 * A 2 2 - A 1 2 * A 2 1) := rfl

/-- Explicit monic cubic expansion of `A.charpoly` for `A : Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem charpoly_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.charpoly = Polynomial.X ^ 3 - Polynomial.C A.trace * Polynomial.X ^ 2 +
      Polynomial.C (minor2Sum A) * Polynomial.X - Polynomial.C A.det := by
  refine Polynomial.funext fun t ↦ ?_
  rw [Matrix.eval_charpoly, Matrix.det_fin_three, Matrix.trace_fin_three, minor2Sum_def]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.diagonal_apply_ne _ (by decide : (2 : Fin 3) ≠ 1), zero_sub]
  rw [Matrix.det_fin_three]; ring

/-- Interval trace of `M : ScaledMat3`. -/
def ScaledMat3.trace (M : ScaledMat3) : ScaledInterval :=
  (M.r0.x0.add M.r1.x1).add M.r2.x2
theorem ScaledMat3.trace_mem {M : ScaledMat3} {A : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.mem A) :
    M.trace.mem ivScaleNat A.trace := by
  rw [ScaledMat3.trace, Matrix.trace_fin_three]
  exact ScaledInterval.mem_add (ScaledInterval.mem_add hM.1.1 hM.2.1.2.1) hM.2.2.2.2

/-- Interval sum of principal $2 \times 2$ minors of `M : ScaledMat3`. -/
def ScaledMat3.minor2Sum (M : ScaledMat3) : ScaledInterval :=
  ((M.r0.x0.mul ivScaleNat M.r1.x1).sub (M.r0.x1.mul ivScaleNat M.r1.x0)).add
    (((M.r0.x0.mul ivScaleNat M.r2.x2).sub (M.r0.x2.mul ivScaleNat M.r2.x0)).add
      ((M.r1.x1.mul ivScaleNat M.r2.x2).sub (M.r1.x2.mul ivScaleNat M.r2.x1)))
theorem ScaledMat3.minor2Sum_mem {M : ScaledMat3} {A : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.mem A) :
    M.minor2Sum.mem ivScaleNat (Papers.arxiv_2509_12943.minor2Sum A) := by
  rw [ScaledMat3.minor2Sum, Papers.arxiv_2509_12943.minor2Sum_def, add_assoc]
  exact ScaledInterval.mem_add
    (ScaledInterval.mem_sub (ScaledInterval.mem_mul ivScaleNat_pos hM.1.1 hM.2.1.2.1)
      (ScaledInterval.mem_mul ivScaleNat_pos hM.1.2.1 hM.2.1.1))
    (ScaledInterval.mem_add
      (ScaledInterval.mem_sub (ScaledInterval.mem_mul ivScaleNat_pos hM.1.1 hM.2.2.2.2)
        (ScaledInterval.mem_mul ivScaleNat_pos hM.1.2.2 hM.2.2.1))
      (ScaledInterval.mem_sub (ScaledInterval.mem_mul ivScaleNat_pos hM.2.1.2.1 hM.2.2.2.2)
        (ScaledInterval.mem_mul ivScaleNat_pos hM.2.1.2.2 hM.2.2.2.1)))

/-- Interval determinant of `M : ScaledMat3`. -/
def ScaledMat3.det (M : ScaledMat3) : ScaledInterval :=
  ((M.r0.x0.mul ivScaleNat
      ((M.r1.x1.mul ivScaleNat M.r2.x2).sub (M.r1.x2.mul ivScaleNat M.r2.x1))).sub
    (M.r0.x1.mul ivScaleNat
      ((M.r1.x0.mul ivScaleNat M.r2.x2).sub (M.r1.x2.mul ivScaleNat M.r2.x0)))).add
    (M.r0.x2.mul ivScaleNat
      ((M.r1.x0.mul ivScaleNat M.r2.x1).sub (M.r1.x1.mul ivScaleNat M.r2.x0)))
theorem ScaledMat3.det_mem {M : ScaledMat3} {A : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.mem A) :
    M.det.mem ivScaleNat A.det := by
  rw [ScaledMat3.det, show A.det = A 0 0 * (A 1 1 * A 2 2 - A 1 2 * A 2 1) -
      A 0 1 * (A 1 0 * A 2 2 - A 1 2 * A 2 0) +
      A 0 2 * (A 1 0 * A 2 1 - A 1 1 * A 2 0) by rw [Matrix.det_fin_three]; ring]
  exact ScaledInterval.mem_add
    (ScaledInterval.mem_sub
      (ScaledInterval.mem_mul ivScaleNat_pos hM.1.1 (ScaledInterval.mem_sub
        (ScaledInterval.mem_mul ivScaleNat_pos hM.2.1.2.1 hM.2.2.2.2)
        (ScaledInterval.mem_mul ivScaleNat_pos hM.2.1.2.2 hM.2.2.2.1)))
      (ScaledInterval.mem_mul ivScaleNat_pos hM.1.2.1 (ScaledInterval.mem_sub
        (ScaledInterval.mem_mul ivScaleNat_pos hM.2.1.1 hM.2.2.2.2)
        (ScaledInterval.mem_mul ivScaleNat_pos hM.2.1.2.2 hM.2.2.1))))
    (ScaledInterval.mem_mul ivScaleNat_pos hM.1.2.2 (ScaledInterval.mem_sub
      (ScaledInterval.mem_mul ivScaleNat_pos hM.2.1.1 hM.2.2.2.1)
      (ScaledInterval.mem_mul ivScaleNat_pos hM.2.1.2.1 hM.2.2.1)))

/-- Interval evaluation of `charpoly` at `t : ScaledInterval` in Horner form. -/
def ScaledMat3.charpolyAt (M : ScaledMat3) (t : ScaledInterval) : ScaledInterval :=
  ((((t.sub M.trace).mul ivScaleNat t).add M.minor2Sum).mul ivScaleNat t).sub M.det
theorem ScaledMat3.charpolyAt_mem {M : ScaledMat3} {A : Matrix (Fin 3) (Fin 3) ℝ}
    {t : ScaledInterval} {x : ℝ} (hM : M.mem A) (ht : t.mem ivScaleNat x) :
    (M.charpolyAt t).mem ivScaleNat (A.charpoly.eval x) := by
  rw [ScaledMat3.charpolyAt, show A.charpoly.eval x =
      ((x - A.trace) * x + Papers.arxiv_2509_12943.minor2Sum A) * x - A.det by
    rw [charpoly_fin_three]; simp only [Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]; ring]
  exact ScaledInterval.mem_sub (ScaledInterval.mem_mul ivScaleNat_pos
    (ScaledInterval.mem_add (ScaledInterval.mem_mul ivScaleNat_pos
      (ScaledInterval.mem_sub ht (M.trace_mem hM)) ht) (M.minor2Sum_mem hM)) ht)
    (M.det_mem hM)

/-- Upper-left $2 \times 2$ determinant interval of `M : ScaledMat3`. -/
def ScaledMat3.blockDet2 (M : ScaledMat3) : ScaledInterval :=
  (M.r0.x0.mul ivScaleNat M.r1.x1).sub (M.r0.x1.mul ivScaleNat M.r1.x0)

/-- Soundness of `ScaledMat3.blockDet2`. -/
theorem ScaledMat3.blockDet2_mem {M : ScaledMat3} {A : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.mem A) :
    M.blockDet2.mem ivScaleNat (A 0 0 * A 1 1 - A 0 1 * A 1 0) :=
  ScaledInterval.mem_sub (ScaledInterval.mem_mul ivScaleNat_pos hM.1.1 hM.2.1.2.1)
    (ScaledInterval.mem_mul ivScaleNat_pos hM.1.2.1 hM.2.1.1)

/-- Upper-left $2 \times 2$ discriminant interval `tr² - 4 det₂` of `M : ScaledMat3`. -/
def ScaledMat3.blockDisc (M : ScaledMat3) : ScaledInterval :=
  ((M.r0.x0.add M.r1.x1).sq ivScaleNat).sub (ivScaleInt 4 M.blockDet2)

/-- Soundness of `ScaledMat3.blockDisc`. -/
theorem ScaledMat3.blockDisc_mem {M : ScaledMat3} {A : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.mem A) :
    M.blockDisc.mem ivScaleNat
      ((A 0 0 + A 1 1) ^ 2 - 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0)) := by
  have h4 := ivScaleInt_mem 4 (M.blockDet2_mem hM)
  norm_num at h4
  exact ScaledInterval.mem_sub
    (ScaledInterval.mem_sq ivScaleNat_pos (ScaledInterval.mem_add hM.1.1 hM.2.1.2.1)) h4

private theorem isDiscreteAttracting_of_crh (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA3 : 0 < 1 - A.trace + minor2Sum A - A.det)
    (hA2 : 0 < 3 - A.trace - minor2Sum A + 3 * A.det)
    (hA1 : 0 < 3 + A.trace - minor2Sum A - 3 * A.det)
    (hA0 : 0 < 1 + A.trace + minor2Sum A + A.det)
    (hH : 0 < (3 - A.trace - minor2Sum A + 3 * A.det) *
        (3 + A.trace - minor2Sum A - 3 * A.det) -
      (1 - A.trace + minor2Sum A - A.det) * (1 + A.trace + minor2Sum A + A.det)) :
    Dynamics.IsDiscreteAttracting (Matrix.toLin' A) := by
  intro z hz
  rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, charpoly_fin_three] at hz
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap] at hz
  by_contra hnorm; rw [not_lt] at hnorm
  let τ : ℝ := A.trace; let σ : ℝ := minor2Sum A; let δ : ℝ := A.det
  have hz1 : z - 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re ((sub_eq_zero.mp h0) ▸ hz)
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re, one_pow,
      mul_one, Complex.zero_re] at hre
    change 1 - τ + σ - δ = 0 at hre; linarith
  let A3 : ℝ := 1 - τ + σ - δ; let A2 : ℝ := 3 - τ - σ + 3 * δ
  let A1 : ℝ := 3 + τ - σ - 3 * δ; let A0 : ℝ := 1 + τ + σ + δ; let w : ℂ := (z + 1) / (z - 1)
  have hw_re : 0 ≤ w.re := by
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hdiv : w.re = ((z.re + 1) * (z.re - 1) + z.im * z.im) / Complex.normSq (z - 1) := by
      dsimp [w]; rw [Complex.div_re]
      simp [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]; ring
    rw [hdiv]; exact div_nonneg (by nlinarith) (Complex.normSq_pos.mpr hz1).le
  have hw_poly : (A3 : ℂ) * w ^ 3 + (A2 : ℂ) * w ^ 2 + (A1 : ℂ) * w + (A0 : ℂ) = 0 := by
    have hrel : (A3 : ℂ) * w ^ 3 + (A2 : ℂ) * w ^ 2 + (A1 : ℂ) * w + (A0 : ℂ) =
        8 * (z ^ 3 - (τ : ℂ) * z ^ 2 + (σ : ℂ) * z - (δ : ℂ)) / (z - 1) ^ 3 := by
      dsimp [w, A3, A2, A1, A0]; push_cast; field_simp [hz1]; ring
    rw [hrel, hz, mul_zero, zero_div]
  by_cases him : w.im = 0
  · have hre := congrArg Complex.re ((Complex.ext rfl him : w = (w.re : ℂ)) ▸ hw_poly)
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, ← Complex.ofReal_pow, mul_zero, sub_zero] at hre
    have h1 : 0 ≤ A3 * w.re ^ 3 + A2 * w.re ^ 2 + A1 * w.re := by
      have ha3 : 0 < A3 := hA3; have ha2 : 0 < A2 := hA2; have ha1 : 0 < A1 := hA1; positivity
    linarith [hA0]
  · let u : ℝ := w.re; let v : ℝ := w.im
    have hw_sq : w ^ 2 = ⟨u ^ 2 - v ^ 2, 2 * u * v⟩ :=
      Complex.ext (by simp [u, v, pow_two]) (by simp [u, v, pow_two]; ring)
    have hw_cub : w ^ 3 = ⟨u ^ 3 - 3 * u * v ^ 2, 3 * u ^ 2 * v - v ^ 3⟩ :=
      Complex.ext (by simp [u, v, pow_three]; ring) (by simp [u, v, pow_three]; ring)
    have hre := congrArg Complex.re hw_poly; have him_eq := congrArg Complex.im hw_poly
    rw [hw_sq, hw_cub, (rfl : w = ⟨u, v⟩)] at hre him_eq
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im,
      zero_mul, sub_zero, add_zero] at hre him_eq
    change A3 * (u ^ 3 - 3 * u * v ^ 2) + A2 * (u ^ 2 - v ^ 2) + A1 * u + A0 = 0 at hre
    change A3 * (3 * u ^ 2 * v - v ^ 3) + A2 * (2 * u * v) + A1 * v = 0 at him_eq
    have hv2 : A3 * v ^ 2 = 3 * A3 * u ^ 2 + 2 * A2 * u + A1 := by
      have hlin := (mul_eq_zero.mp (show v * (3 * A3 * u ^ 2 + 2 * A2 * u + A1 - A3 * v ^ 2) = 0
        by linarith)).resolve_left him
      linarith
    have hcub : 8 * A3 ^ 2 * u ^ 3 + 8 * A3 * A2 * u ^ 2 + 2 * (A2 ^ 2 + A3 * A1) * u +
        (A2 * A1 - A3 * A0) = 0 := by
      linear_combination -A3 * hre - congrArg ((3 * A3 * u + A2) * ·) hv2
    have hnn : 0 ≤ 8 * A3 ^ 2 * u ^ 3 + 8 * A3 * A2 * u ^ 2 + 2 * (A2 ^ 2 + A3 * A1) * u := by
      have hu : 0 ≤ u := hw_re; have ha3 : 0 < A3 := hA3
      have ha2 : 0 < A2 := hA2; have ha1 : 0 < A1 := hA1; positivity
    linarith [hH]

/-- Interval Cayley–Routh–Hurwitz coefficient `A₃`. -/
def ScaledMat3.crhA3 (M : ScaledMat3) : ScaledInterval :=
  (((ScaledInterval.ofInt ivScaleNat 1).sub M.trace).add M.minor2Sum).sub M.det
/-- Interval Cayley–Routh–Hurwitz coefficient `A₂`. -/
def ScaledMat3.crhA2 (M : ScaledMat3) : ScaledInterval :=
  (((ScaledInterval.ofInt ivScaleNat 3).sub M.trace).sub M.minor2Sum).add (ivScaleInt 3 M.det)
/-- Interval Cayley–Routh–Hurwitz coefficient `A₁`. -/
def ScaledMat3.crhA1 (M : ScaledMat3) : ScaledInterval :=
  (((ScaledInterval.ofInt ivScaleNat 3).add M.trace).sub M.minor2Sum).sub (ivScaleInt 3 M.det)
/-- Interval Cayley–Routh–Hurwitz coefficient `A₀`. -/
def ScaledMat3.crhA0 (M : ScaledMat3) : ScaledInterval :=
  (((ScaledInterval.ofInt ivScaleNat 1).add M.trace).add M.minor2Sum).add M.det
/-- Interval Cayley–Routh–Hurwitz determinant `A₂ A₁ - A₃ A₀`. -/
def ScaledMat3.crhH (M : ScaledMat3) : ScaledInterval :=
  (M.crhA2.mul ivScaleNat M.crhA1).sub (M.crhA3.mul ivScaleNat M.crhA0)

/-- Certifies `Dynamics.IsDiscreteAttractingPt F p` via the 3D Cayley–Routh–Hurwitz criterion. -/
theorem isDiscreteAttractingPt_of_ivCRH {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    (hfp : Function.IsFixedPt F p) (hdiff : DifferentiableAt ℝ F p)
    {M : ScaledMat3} (hM : M.mem (Dynamics.jacobianMatrix F p))
    (h3 : 0 < M.crhA3.lo) (h2 : 0 < M.crhA2.lo) (h1 : 0 < M.crhA1.lo) (h0 : 0 < M.crhA0.lo)
    (hH : 0 < M.crhH.lo) :
    Dynamics.IsDiscreteAttractingPt F p := by
  have hi1 : (ScaledInterval.ofInt ivScaleNat 1).mem ivScaleNat (1 : ℝ) := by
    simpa using ScaledInterval.mem_ofInt ivScaleNat_pos 1
  have hi3 : (ScaledInterval.ofInt ivScaleNat 3).mem ivScaleNat (3 : ℝ) := by
    simpa using ScaledInterval.mem_ofInt ivScaleNat_pos 3
  have htr := M.trace_mem hM; have hm2s := M.minor2Sum_mem hM; have hdt := M.det_mem hM
  have hs3 : (ivScaleInt 3 M.det).mem ivScaleNat (3 * (Dynamics.jacobianMatrix F p).det) := by
    have hs := ivScaleInt_mem 3 hdt; norm_cast at hs
  have hm3 := ScaledInterval.mem_sub (ScaledInterval.mem_add (ScaledInterval.mem_sub hi1 htr) hm2s)
    hdt
  have hm2 := ScaledInterval.mem_add (ScaledInterval.mem_sub (ScaledInterval.mem_sub hi3 htr) hm2s)
    hs3
  have hm1 := ScaledInterval.mem_sub (ScaledInterval.mem_sub (ScaledInterval.mem_add hi3 htr) hm2s)
    hs3
  have hm0 := ScaledInterval.mem_add (ScaledInterval.mem_add (ScaledInterval.mem_add hi1 htr) hm2s)
    hdt
  refine ⟨hfp, hdiff, fun z hz ↦ ?_⟩
  rw [Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix] at hz
  exact isDiscreteAttracting_of_crh _ (pos_of_iv_lo_pos hm3 h3) (pos_of_iv_lo_pos hm2 h2)
    (pos_of_iv_lo_pos hm1 h1) (pos_of_iv_lo_pos hm0 h0)
    (pos_of_iv_lo_pos (ScaledInterval.mem_sub (ScaledInterval.mem_mul ivScaleNat_pos hm2 hm1)
      (ScaledInterval.mem_mul ivScaleNat_pos hm3 hm0)) hH) z hz

lemma monic_cubic_eq_prod_of_roots {p : Polynomial ℝ} (hmon : p.Monic) (hdeg : p.natDegree = 3)
    {r₁ r₂ r₃ : ℝ} (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hr1 : p.IsRoot r₁) (hr2 : p.IsRoot r₂) (hr3 : p.IsRoot r₃) :
    p = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  obtain ⟨q₁, hq1⟩ := Polynomial.dvd_iff_isRoot.mpr hr1
  have hr2' : q₁.IsRoot r₂ := by
    simp only [Polynomial.IsRoot, hq1, eval_mul, eval_sub, eval_X, eval_C] at hr2
    exact (mul_eq_zero.mp hr2).resolve_left (sub_ne_zero.mpr h12.symm)
  obtain ⟨q₂, hq2⟩ := Polynomial.dvd_iff_isRoot.mpr hr2'
  have hr3' : q₂.IsRoot r₃ := by
    simp only [Polynomial.IsRoot, hq1, hq2, eval_mul, eval_sub, eval_X, eval_C] at hr3
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hr3).resolve_left
      (sub_ne_zero.mpr h13.symm))).resolve_left (sub_ne_zero.mpr h23.symm)
  obtain ⟨q₃, hq3⟩ := Polynomial.dvd_iff_isRoot.mpr hr3'
  have hprod : p = ((X - C r₁) * (X - C r₂) * (X - C r₃)) * q₃ := by rw [hq1, hq2, hq3]; ring
  have hpm_mon : ((X - C r₁) * (X - C r₂) * (X - C r₃)).Monic :=
    ((monic_X_sub_C r₁).mul (monic_X_sub_C r₂)).mul (monic_X_sub_C r₃)
  have hpm_deg : ((X - C r₁) * (X - C r₂) * (X - C r₃)).natDegree = 3 := by
    rw [((monic_X_sub_C r₁).mul (monic_X_sub_C r₂)).natDegree_mul' (monic_X_sub_C r₃).ne_zero,
      (monic_X_sub_C r₁).natDegree_mul' (monic_X_sub_C r₂).ne_zero,
      natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
  have hq3_ne : q₃ ≠ 0 := fun h ↦ by simp [h, hprod] at hmon
  have hq3_deg : q₃.natDegree = 0 := by have hd := hprod ▸ hpm_mon.natDegree_mul' hq3_ne; omega
  have hq3_mon : q₃.Monic := by
    have hlc := congrArg leadingCoeff hprod
    rw [hmon.leadingCoeff, leadingCoeff_mul, hpm_mon.leadingCoeff, one_mul] at hlc; exact hlc.symm
  rw [hprod, eq_C_of_natDegree_eq_zero hq3_deg,
    show q₃.coeff 0 = 1 by simpa [leadingCoeff, hq3_deg] using hq3_mon.leadingCoeff,
    map_one, mul_one]

lemma exists_root_Ioo_neg_pos {p : Polynomial ℝ} {u v : ℝ} (huv : u < v)
    (hu : p.eval u < 0) (hv : 0 < p.eval v) : ∃ r ∈ Set.Ioo u v, p.eval r = 0 := by
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc huv.le p.continuousOn ⟨hu.le, hv.le⟩
  exact ⟨r, ⟨lt_of_le_of_ne hr.1 (fun h ↦ by linarith [h ▸ hreq]),
    lt_of_le_of_ne hr.2 (fun h ↦ by linarith [h ▸ hreq])⟩, hreq⟩

lemma exists_root_Ioo_pos_neg {p : Polynomial ℝ} {u v : ℝ} (huv : u < v)
    (hu : 0 < p.eval u) (hv : p.eval v < 0) : ∃ r ∈ Set.Ioo u v, p.eval r = 0 := by
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc' huv.le p.continuousOn ⟨hv.le, hu.le⟩
  exact ⟨r, ⟨lt_of_le_of_ne hr.1 (fun h ↦ by linarith [h ▸ hreq]),
    lt_of_le_of_ne hr.2 (fun h ↦ by linarith [h ▸ hreq])⟩, hreq⟩

lemma ivCharpoly_root_Ioo_neg_pos {A : Matrix (Fin 3) (Fin 3) ℝ} {M : ScaledMat3} (hM : M.mem A)
    {u v : ℤ} (huv : u < v) (hu : (M.charpolyAt (ivOfScaled u)).hi < 0)
    (hv : 0 < (M.charpolyAt (ivOfScaled v)).lo) :
    ∃ r ∈ Set.Ioo ((u : ℝ) / ivScale) ((v : ℝ) / ivScale), A.charpoly.eval r = 0 :=
  exists_root_Ioo_neg_pos (div_lt_div_of_pos_right (by exact_mod_cast huv) ivScale_real_pos)
    (neg_of_iv_hi_neg (M.charpolyAt_mem hM (ivOfScaled_mem u)) hu)
    (pos_of_iv_lo_pos (M.charpolyAt_mem hM (ivOfScaled_mem v)) hv)

lemma ivCharpoly_root_Ioo_pos_neg {A : Matrix (Fin 3) (Fin 3) ℝ} {M : ScaledMat3} (hM : M.mem A)
    {u v : ℤ} (huv : u < v) (hu : 0 < (M.charpolyAt (ivOfScaled u)).lo)
    (hv : (M.charpolyAt (ivOfScaled v)).hi < 0) :
    ∃ r ∈ Set.Ioo ((u : ℝ) / ivScale) ((v : ℝ) / ivScale), A.charpoly.eval r = 0 :=
  exists_root_Ioo_pos_neg (div_lt_div_of_pos_right (by exact_mod_cast huv) ivScale_real_pos)
    (pos_of_iv_lo_pos (M.charpolyAt_mem hM (ivOfScaled_mem u)) hu)
    (neg_of_iv_hi_neg (M.charpolyAt_mem hM (ivOfScaled_mem v)) hv)

/-- Three real sign changes `(−, +, −, +)` of `A.charpoly` isolate eigenvalues `r₁ < r₂ < r₃`. -/
theorem exists_three_real_roots_of_signs {A : Matrix (Fin 3) (Fin 3) ℝ} {a b c d : ℝ}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : A.charpoly.eval a < 0) (hb : 0 < A.charpoly.eval b)
    (hc : A.charpoly.eval c < 0) (hd : 0 < A.charpoly.eval d) :
    ∃ r₁ ∈ Set.Ioo a b, ∃ r₂ ∈ Set.Ioo b c, ∃ r₃ ∈ Set.Ioo c d,
      ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 ↔
        z = (r₁ : ℂ) ∨ z = (r₂ : ℂ) ∨ z = (r₃ : ℂ) := by
  obtain ⟨r₁, hr1, hz1⟩ := exists_root_Ioo_neg_pos hab ha hb
  obtain ⟨r₂, hr2, hz2⟩ := exists_root_Ioo_pos_neg hbc hb hc
  obtain ⟨r₃, hr3, hz3⟩ := exists_root_Ioo_neg_pos hcd hc hd
  refine ⟨r₁, hr1, r₂, hr2, r₃, hr3, fun z ↦ ?_⟩
  let q := A.charpoly.map (algebraMap ℝ ℂ); have hmon := Matrix.charpoly_monic A
  have hq_ne : q ≠ 0 := (hmon.map (algebraMap ℝ ℂ)).ne_zero
  let S : Finset ℂ := {(r₁ : ℂ), (r₂ : ℂ), (r₃ : ℂ)}
  have hS_sub : S.val ≤ q.roots := by
    rw [Finset.val_le_iff_val_subset]
    intro w hw; simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton, S] at hw
    rw [Polynomial.mem_roots hq_ne, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    rcases hw with rfl | rfl | rfl <;>
      simp [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply, hz1, hz2, hz3]
  have hroots_eq : S.val = q.roots := Multiset.eq_of_le_of_card_le hS_sub (by
    have h12 : (r₁ : ℂ) ≠ r₂ := by exact_mod_cast (hr1.2.trans hr2.1).ne
    have h13 : (r₁ : ℂ) ≠ r₃ := by exact_mod_cast (hr1.2.trans (hbc.trans hr3.1)).ne
    have h23 : (r₂ : ℂ) ≠ r₃ := by exact_mod_cast (hr2.2.trans hr3.1).ne
    have hSc : S.card = 3 := by simp [S, h12, h13, h23]
    have hqd : q.natDegree = 3 := by
      rw [Polynomial.Monic.natDegree_map hmon, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    simpa [hSc, hqd] using Polynomial.card_roots' q)
  rw [show Polynomial.aeval z A.charpoly = 0 ↔ z ∈ q.roots by
    rw [Polynomial.mem_roots hq_ne, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def],
    ← hroots_eq, Finset.mem_val]; simp [S]

private lemma ivCharpoly_roots {A : Matrix (Fin 3) (Fin 3) ℝ} {M : ScaledMat3} (hM : M.mem A)
    {a b c d : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hsa : (M.charpolyAt (ivOfScaled a)).hi < 0) (hsb : 0 < (M.charpolyAt (ivOfScaled b)).lo)
    (hsc : (M.charpolyAt (ivOfScaled c)).hi < 0) (hsd : 0 < (M.charpolyAt (ivOfScaled d)).lo) :
    ∃ r₁ ∈ Set.Ioo ((a : ℝ) / ivScale) ((b : ℝ) / ivScale),
      ∃ r₂ ∈ Set.Ioo ((b : ℝ) / ivScale) ((c : ℝ) / ivScale),
        ∃ r₃ ∈ Set.Ioo ((c : ℝ) / ivScale) ((d : ℝ) / ivScale),
          ∀ z : ℂ, Polynomial.aeval z A.charpoly = 0 ↔
            z = (r₁ : ℂ) ∨ z = (r₂ : ℂ) ∨ z = (r₃ : ℂ) :=
  exists_three_real_roots_of_signs
    (div_lt_div_of_pos_right (by exact_mod_cast hab) ivScale_real_pos)
    (div_lt_div_of_pos_right (by exact_mod_cast hbc) ivScale_real_pos)
    (div_lt_div_of_pos_right (by exact_mod_cast hcd) ivScale_real_pos)
    (neg_of_iv_hi_neg (M.charpolyAt_mem hM (ivOfScaled_mem a)) hsa)
    (pos_of_iv_lo_pos (M.charpolyAt_mem hM (ivOfScaled_mem b)) hsb)
    (neg_of_iv_hi_neg (M.charpolyAt_mem hM (ivOfScaled_mem c)) hsc)
    (pos_of_iv_lo_pos (M.charpolyAt_mem hM (ivOfScaled_mem d)) hsd)

/-- Certifies `HasThreeRealMultipliers` from 6-node `(−, +)`, `(+, −)`, `(−, +)` sign changes. -/
theorem hasThreeRealMultipliers_of_ivCharpoly6
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : ℕ} {x : Fin 3 → ℝ}
    (hp : 1 ≤ p) (hfp : (f^[p]) x = x) (hdiff : DifferentiableAt ℝ (f^[p]) x)
    {M : ScaledMat3} (hM : M.mem (Dynamics.jacobianMatrix (f^[p]) x))
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℤ}
    (h1 : a₁ < b₁) (h12 : b₁ ≤ a₂) (h2 : a₂ < b₂) (h23 : b₂ ≤ a₃) (h3 : a₃ < b₃)
    (hsa1 : (M.charpolyAt (ivOfScaled a₁)).hi < 0)
    (hsb1 : 0 < (M.charpolyAt (ivOfScaled b₁)).lo)
    (hsa2 : 0 < (M.charpolyAt (ivOfScaled a₂)).lo)
    (hsb2 : (M.charpolyAt (ivOfScaled b₂)).hi < 0)
    (hsa3 : (M.charpolyAt (ivOfScaled a₃)).hi < 0)
    (hsb3 : 0 < (M.charpolyAt (ivOfScaled b₃)).lo) :
    ∃ r₁ ∈ Set.Ioo ((a₁ : ℝ) / ivScale) ((b₁ : ℝ) / ivScale),
      ∃ r₂ ∈ Set.Ioo ((a₂ : ℝ) / ivScale) ((b₂ : ℝ) / ivScale),
        ∃ r₃ ∈ Set.Ioo ((a₃ : ℝ) / ivScale) ((b₃ : ℝ) / ivScale),
          HasThreeRealMultipliers f p x r₁ r₂ r₃ := by
  have hS := ivScale_real_pos
  obtain ⟨r₁, hr1, hz1⟩ := ivCharpoly_root_Ioo_neg_pos hM h1 hsa1 hsb1
  obtain ⟨r₂, hr2, hz2⟩ := ivCharpoly_root_Ioo_pos_neg hM h2 hsa2 hsb2
  obtain ⟨r₃, hr3, hz3⟩ := ivCharpoly_root_Ioo_neg_pos hM h3 hsa3 hsb3
  have hlt12 : r₁ < r₂ := hr1.2.trans_le
    ((div_le_div_of_nonneg_right (by exact_mod_cast h12) hS.le).trans hr2.1.le)
  have hlt23 : r₂ < r₃ := hr2.2.trans_le
    ((div_le_div_of_nonneg_right (by exact_mod_cast h23) hS.le).trans hr3.1.le)
  exact ⟨r₁, hr1, r₂, hr2, r₃, hr3, hp, hfp, hdiff, monic_cubic_eq_prod_of_roots
    (Matrix.charpoly_monic _) (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
    hlt12.ne (hlt12.trans hlt23).ne hlt23.ne hz1 hz2 hz3⟩

/-- Certifies `HasThreeRealMultipliers` from 4-node `(−, +, −, +)` sign changes. -/
theorem hasThreeRealMultipliers_of_ivCharpoly4
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : ℕ} {x : Fin 3 → ℝ}
    (hp : 1 ≤ p) (hfp : (f^[p]) x = x) (hdiff : DifferentiableAt ℝ (f^[p]) x)
    {M : ScaledMat3} (hM : M.mem (Dynamics.jacobianMatrix (f^[p]) x))
    {a b c d : ℤ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hsa : (M.charpolyAt (ivOfScaled a)).hi < 0) (hsb : 0 < (M.charpolyAt (ivOfScaled b)).lo)
    (hsc : (M.charpolyAt (ivOfScaled c)).hi < 0) (hsd : 0 < (M.charpolyAt (ivOfScaled d)).lo) :
    ∃ r₁ ∈ Set.Ioo ((a : ℝ) / ivScale) ((b : ℝ) / ivScale),
      ∃ r₂ ∈ Set.Ioo ((b : ℝ) / ivScale) ((c : ℝ) / ivScale),
        ∃ r₃ ∈ Set.Ioo ((c : ℝ) / ivScale) ((d : ℝ) / ivScale),
          HasThreeRealMultipliers f p x r₁ r₂ r₃ :=
  hasThreeRealMultipliers_of_ivCharpoly6 hp hfp hdiff hM hab le_rfl hbc le_rfl hcd
    hsa hsb hsb hsc hsc hsd

lemma hasThreeRealMultipliers_perm231 {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {p : ℕ}
    {x : Fin 3 → ℝ} {r₁ r₂ r₃ : ℝ} (h : HasThreeRealMultipliers f p x r₁ r₂ r₃) :
    HasThreeRealMultipliers f p x r₂ r₃ r₁ := ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2]; ring⟩

lemma hasThreeRealMultipliers_perm132 {f : (Fin 3 → ℝ) → Fin 3 → ℝ} {p : ℕ}
    {x : Fin 3 → ℝ} {r₁ r₂ r₃ : ℝ} (h : HasThreeRealMultipliers f p x r₁ r₂ r₃) :
    HasThreeRealMultipliers f p x r₁ r₃ r₂ := ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.2]; ring⟩

/-- Certifies `Dynamics.IsDiscreteAttractingPt F p` via interval sign changes of `charpoly`. -/
theorem isDiscreteAttractingPt_of_ivCharpoly
    {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hfp : Function.IsFixedPt F x) (hdiff : DifferentiableAt ℝ F x)
    {M : ScaledMat3} (hM : M.mem (Dynamics.jacobianMatrix F x))
    (a b c d : ℤ) (ha_ge : -ivScale ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hd_le : d ≤ ivScale)
    (hsa : (M.charpolyAt (ivOfScaled a)).hi < 0) (hsb : 0 < (M.charpolyAt (ivOfScaled b)).lo)
    (hsc : (M.charpolyAt (ivOfScaled c)).hi < 0) (hsd : 0 < (M.charpolyAt (ivOfScaled d)).lo) :
    Dynamics.IsDiscreteAttractingPt F x := by
  have hS := ivScale_real_pos
  obtain ⟨r₁, hr1, r₂, hr2, r₃, hr3, hroots⟩ := ivCharpoly_roots hM hab hbc hcd hsa hsb hsc hsd
  have hneg1 : (-1 : ℝ) ≤ a / ivScale :=
    (le_div_iff₀ hS).mpr (by rw [neg_one_mul]; exact_mod_cast ha_ge)
  have hpos1 : (d : ℝ) / ivScale ≤ 1 := (div_le_iff₀ hS).mpr (by rw [one_mul]; exact_mod_cast hd_le)
  have hab_r := div_lt_div_of_pos_right (by exact_mod_cast hab : (a : ℝ) < b) hS
  have hbc_r := div_lt_div_of_pos_right (by exact_mod_cast hbc : (b : ℝ) < c) hS
  have hcd_r := div_lt_div_of_pos_right (by exact_mod_cast hcd : (c : ℝ) < d) hS
  refine ⟨hfp, hdiff, fun z hz ↦ ?_⟩
  rw [Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix,
    Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hroots] at hz
  have hbd : ∀ r : ℝ, (-1 : ℝ) < r → r < 1 → ‖(r : ℂ)‖ < 1 := fun r hlo hhi ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨hlo, hhi⟩
  rcases hz with rfl | rfl | rfl
  · exact hbd r₁ (hneg1.trans_lt hr1.1) (hr1.2.trans (hbc_r.trans (hcd_r.trans_le hpos1)))
  · exact hbd r₂ (hneg1.trans_lt (hab_r.trans hr2.1)) (hr2.2.trans (hcd_r.trans_le hpos1))
  · exact hbd r₃ (hneg1.trans_lt (hab_r.trans (hbc_r.trans hr3.1))) (hr3.2.trans_le hpos1)

/-- Decidable condition that the open scaled interval `(u / ivScale, v / ivScale)` avoids `±1`. -/
def avoidsPMOneScaled (u v : ℤ) : Prop :=
  (v ≤ -ivScale ∨ -ivScale ≤ u) ∧ (v ≤ ivScale ∨ ivScale ≤ u)
lemma avoidsPMOneScaled_def (u v : ℤ) :
    avoidsPMOneScaled u v = ((v ≤ -ivScale ∨ -ivScale ≤ u) ∧ (v ≤ ivScale ∨ ivScale ≤ u)) := rfl
@[simp, grind =] lemma avoidsPMOneScaled_iff {u v : ℤ} :
    avoidsPMOneScaled u v ↔ (v ≤ -ivScale ∨ -ivScale ≤ u) ∧ (v ≤ ivScale ∨ ivScale ≤ u) := Iff.rfl

private lemma norm_ne_one_of_avoidsPMOne {u v : ℤ} {r : ℝ} (hav : avoidsPMOneScaled u v)
    (hr : r ∈ Set.Ioo ((u : ℝ) / ivScale) ((v : ℝ) / ivScale)) : ‖(r : ℂ)‖ ≠ 1 := by
  have hS := ivScale_real_pos; rw [Complex.norm_real, Real.norm_eq_abs]; intro habs
  rcases abs_eq zero_le_one |>.mp habs with rfl | rfl
  · rcases hav.2 with h1 | h1
    · linarith [hr.2,
        (div_le_iff₀ hS).mpr (by rw [one_mul]; exact_mod_cast h1 : (v : ℝ) ≤ 1 * ivScale)]
    · linarith [hr.1,
        (le_div_iff₀ hS).mpr (by rw [one_mul]; exact_mod_cast h1 : 1 * (ivScale : ℝ) ≤ u)]
  · rcases hav.1 with h1 | h1
    · linarith [hr.2, (div_le_iff₀ hS).mpr
        (by rw [neg_one_mul]; exact_mod_cast h1 : (v : ℝ) ≤ -1 * ivScale)]
    · linarith [hr.1, (le_div_iff₀ hS).mpr
        (by rw [neg_one_mul]; exact_mod_cast h1 : -1 * (ivScale : ℝ) ≤ u)]

/-- Certifies `Dynamics.IsDiscreteSaddlePt F x` via interval sign changes of `charpoly`. -/
theorem isDiscreteSaddlePt_of_ivCharpoly
    {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    (hfp : Function.IsFixedPt F p) (hdiff : DifferentiableAt ℝ F p)
    {M : ScaledMat3} (hM : M.mem (Dynamics.jacobianMatrix F p))
    (a b c d : ℤ) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hsa : (M.charpolyAt (ivOfScaled a)).hi < 0) (hsb : 0 < (M.charpolyAt (ivOfScaled b)).lo)
    (hsc : (M.charpolyAt (ivOfScaled c)).hi < 0) (hsd : 0 < (M.charpolyAt (ivOfScaled d)).lo)
    (hav1 : avoidsPMOneScaled a b) (hav2 : avoidsPMOneScaled b c)
    (hav3 : avoidsPMOneScaled c d)
    (hin : (-ivScale ≤ a ∧ b ≤ ivScale) ∨ (-ivScale ≤ b ∧ c ≤ ivScale) ∨
      (-ivScale ≤ c ∧ d ≤ ivScale))
    (hout : (b ≤ -ivScale ∨ ivScale ≤ a) ∨ (c ≤ -ivScale ∨ ivScale ≤ b) ∨
      (d ≤ -ivScale ∨ ivScale ≤ c)) :
    Dynamics.IsDiscreteSaddlePt F p := by
  have hS := ivScale_real_pos
  obtain ⟨r₁, hr1, r₂, hr2, r₃, hr3, hroots⟩ := ivCharpoly_roots hM hab hbc hcd hsa hsb hsc hsd
  have hspec : ∀ r : ℝ, (r = r₁ ∨ r = r₂ ∨ r = r₃) →
      (r : ℂ) ∈ Dynamics.complexifiedSpectrum (fderiv ℝ F p).toLinearMap := fun r hr ↦ by
    rw [Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix,
      Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hroots]
    rcases hr with rfl | rfl | rfl <;> simp
  have hhyp : Dynamics.IsDiscreteHyperbolic (fderiv ℝ F p).toLinearMap := fun z hz ↦ by
    rw [Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix,
      Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hroots] at hz
    rcases hz with rfl | rfl | rfl
    · exact norm_ne_one_of_avoidsPMOne hav1 hr1
    · exact norm_ne_one_of_avoidsPMOne hav2 hr2
    · exact norm_ne_one_of_avoidsPMOne hav3 hr3
  refine ⟨hfp, hdiff, hhyp, ?_, ?_⟩
  · rcases hin with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(r₁ : ℂ), hspec r₁ (Or.inl rfl), by
        simpa [Complex.norm_real, Real.norm_eq_abs] using abs_lt_one_of_Ioo_scaled h1 h2 hr1⟩
    · exact ⟨(r₂ : ℂ), hspec r₂ (Or.inr (Or.inl rfl)), by
        simpa [Complex.norm_real, Real.norm_eq_abs] using abs_lt_one_of_Ioo_scaled h1 h2 hr2⟩
    · exact ⟨(r₃ : ℂ), hspec r₃ (Or.inr (Or.inr rfl)), by
        simpa [Complex.norm_real, Real.norm_eq_abs] using abs_lt_one_of_Ioo_scaled h1 h2 hr3⟩
  · rcases hout with h | h | h
    · exact ⟨(r₁ : ℂ), hspec r₁ (Or.inl rfl), by
        simpa [Complex.norm_real, Real.norm_eq_abs] using one_lt_abs_of_Ioo_scaled h hr1⟩
    · exact ⟨(r₂ : ℂ), hspec r₂ (Or.inr (Or.inl rfl)), by
        simpa [Complex.norm_real, Real.norm_eq_abs] using one_lt_abs_of_Ioo_scaled h hr2⟩
    · exact ⟨(r₃ : ℂ), hspec r₃ (Or.inr (Or.inr rfl)), by
        simpa [Complex.norm_real, Real.norm_eq_abs] using one_lt_abs_of_Ioo_scaled h hr3⟩

private def finTwoSumFinOneEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3 where
  toFun | Sum.inl 0 => 0 | Sum.inl 1 => 1 | Sum.inr _ => 2
  invFun | 0 => Sum.inl 0 | 1 => Sum.inl 1 | 2 => Sum.inr 0
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

private theorem complexFocusSpectrum_of_blockZero12 (A : Matrix (Fin 3) (Fin 3) ℝ)
    (h20 : A 2 0 = 0) (h21 : A 2 1 = 0)
    (hdisc : (A 0 0 + A 1 1) ^ 2 - 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) < 0)
    (hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 < 1) :
    ∃ μ : ℂ, μ.im ≠ 0 ∧ ‖μ‖ < 1 ∧
      Dynamics.complexifiedSpectrum (Matrix.toLin' A) = {μ, star μ, (A 2 2 : ℂ)} := by
  let A2 : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ A i.castSucc j.castSucc
  let B2 : Matrix (Fin 2) (Fin 1) ℝ := fun i _ ↦ A i.castSucc 2
  let D1 : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ A 2 2
  have hspec_blk : Dynamics.complexifiedSpectrum (Matrix.toLin' A) =
      Dynamics.complexifiedSpectrum (Matrix.toLin' A2) ∪ {(A 2 2 : ℂ)} := by
    rw [← Dynamics.complexifiedSpectrum_toLin'_submatrix_equiv A finTwoSumFinOneEquiv,
      show A.submatrix finTwoSumFinOneEquiv finTwoSumFinOneEquiv = Matrix.fromBlocks A2 B2 0 D1 by
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
          simp [Matrix.fromBlocks, finTwoSumFinOneEquiv, A2, B2, D1, h20, h21],
      Dynamics.complexifiedSpectrum_toLin'_fromBlocks_zero₂₁]; congr 1
    rw [show D1 = Matrix.diagonal fun _ : Fin 1 ↦ A 2 2 by ext i j; fin_cases i; fin_cases j; rfl]
    ext z; simp only [Dynamics.mem_complexifiedSpectrum_toLin'_diagonal_iff,
      Set.mem_singleton_iff, exists_const, eq_comm]
  have htr2 : A2.trace = A 0 0 + A 1 1 := by rw [Matrix.trace_fin_two]; rfl
  have hdet2 : A2.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by rw [Matrix.det_fin_two]; rfl
  have h4pos : 0 < 4 * A2.det - A2.trace ^ 2 := by rw [htr2, hdet2]; linarith
  let δ := Real.sqrt (4 * A2.det - A2.trace ^ 2); let μ : ℂ := ⟨A2.trace / 2, δ / 2⟩
  have hδ_sq : δ ^ 2 = 4 * A2.det - A2.trace ^ 2 := Real.sq_sqrt h4pos.le
  have hμ_im : μ.im ≠ 0 := by dsimp [μ]; linarith [Real.sqrt_pos.mpr h4pos]
  have hnorm_sq : ‖μ‖ ^ 2 = A2.det := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [μ]; nlinarith [hδ_sq]
  have hμ_norm : ‖μ‖ < 1 := by
    have : ‖μ‖ ^ 2 < 1 ^ 2 := by linarith [hnorm_sq, hdet2, hdet]
    nlinarith [norm_nonneg μ]
  have hA2_char : A2.charpoly =
      Polynomial.X ^ 2 - Polynomial.C A2.trace * Polynomial.X + Polynomial.C A2.det := by
    refine Polynomial.funext fun t ↦ ?_
    rw [Matrix.eval_charpoly, Matrix.det_fin_two, Matrix.trace_fin_two]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0), zero_sub]
    rw [Matrix.det_fin_two]; ring
  have hspec2 : Dynamics.complexifiedSpectrum (Matrix.toLin' A2) = {μ, star μ} := by
    ext z; rw [Dynamics.mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, hA2_char]
    have hsum : μ + star μ = (A2.trace : ℂ) := by apply Complex.ext <;> simp [μ]
    have hmul : μ * star μ = (A2.det : ℂ) := by
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re]; dsimp [μ]; nlinarith [hδ_sq]
      · simp [μ]; ring
    rw [show Polynomial.aeval z
        (Polynomial.X ^ 2 - Polynomial.C A2.trace * Polynomial.X + Polynomial.C A2.det) =
        (z - μ) * (z - star μ) by
      simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        Complex.coe_algebraMap]; rw [← hsum, ← hmul]; ring,
      mul_eq_zero, sub_eq_zero, sub_eq_zero]; simp
  refine ⟨μ, hμ_im, hμ_norm, ?_⟩
  rw [hspec_blk, hspec2]; ext z
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Block-triangular $2 \times 2 + 1 \times 1$ complex-focus attracting certifier. -/
theorem isDiscreteAttracting_and_focus_of_blockZero12 (A : Matrix (Fin 3) (Fin 3) ℝ)
    (h20 : A 2 0 = 0) (h21 : A 2 1 = 0)
    (hdisc : (A 0 0 + A 1 1) ^ 2 - 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) < 0)
    (hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 < 1) (hd3 : |A 2 2| < 1) :
    Dynamics.IsDiscreteAttracting (Matrix.toLin' A) ∧
      ∃ μ : ℂ, μ.im ≠ 0 ∧ ‖μ‖ < 1 ∧
        Dynamics.complexifiedSpectrum (Matrix.toLin' A) = {μ, star μ, (A 2 2 : ℂ)} := by
  obtain ⟨μ, hμ_im, hμ_norm, hspec⟩ := complexFocusSpectrum_of_blockZero12 A h20 h21 hdisc hdet
  refine ⟨fun z hz ↦ ?_, μ, hμ_im, hμ_norm, hspec⟩
  rw [hspec] at hz; rcases hz with rfl | rfl | rfl
  · exact hμ_norm
  · simpa [Complex.norm_conj] using hμ_norm
  · simpa [Complex.norm_real, Real.norm_eq_abs] using hd3

/-- Block-triangular $2 \times 2 + 1 \times 1$ complex-focus saddle certifier. -/
theorem isDiscreteSaddle_and_focus_of_blockZero12 (A : Matrix (Fin 3) (Fin 3) ℝ)
    (h20 : A 2 0 = 0) (h21 : A 2 1 = 0)
    (hdisc : (A 0 0 + A 1 1) ^ 2 - 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) < 0)
    (hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 < 1) (hd3 : 1 < |A 2 2|) :
    Dynamics.IsDiscreteSaddle (Matrix.toLin' A) ∧
      ∃ μ : ℂ, μ.im ≠ 0 ∧ ‖μ‖ < 1 ∧
        Dynamics.complexifiedSpectrum (Matrix.toLin' A) = {μ, star μ, (A 2 2 : ℂ)} := by
  obtain ⟨μ, hμ_im, hμ_norm, hspec⟩ := complexFocusSpectrum_of_blockZero12 A h20 h21 hdisc hdet
  have hnorm3 : 1 < ‖(A 2 2 : ℂ)‖ := by simpa [Complex.norm_real, Real.norm_eq_abs] using hd3
  refine ⟨⟨fun z hz ↦ ?_, ⟨μ, hspec ▸ Set.mem_insert _ _, hμ_norm⟩,
      ⟨(A 2 2 : ℂ), by rw [hspec]; simp, hnorm3⟩⟩, μ, hμ_im, hμ_norm, hspec⟩
  rw [hspec] at hz; rcases hz with rfl | rfl | rfl
  · exact hμ_norm.ne
  · simpa [Complex.norm_conj] using hμ_norm.ne
  · exact hnorm3.ne'

private theorem ivBlock2_bounds {M : ScaledMat3} {A : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.mem A)
    (hdisc : M.blockDisc.hi < 0) (hdet : M.blockDet2.hi < ivScale) :
    (A 0 0 + A 1 1) ^ 2 - 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) < 0 ∧
      A 0 0 * A 1 1 - A 0 1 * A 1 0 < 1 := by
  have hS := ivScale_real_pos
  have hdt := ScaledInterval.mem_sub (ScaledInterval.mem_mul ivScaleNat_pos hM.1.1 hM.2.1.2.1)
    (ScaledInterval.mem_mul ivScaleNat_pos hM.1.2.1 hM.2.1.1)
  have hds := ScaledInterval.mem_sub
    (ScaledInterval.mem_sq ivScaleNat_pos (ScaledInterval.mem_add hM.1.1 hM.2.1.2.1))
    (ivScaleInt_mem 4 hdt)
  have hds_lt := neg_of_iv_hi_neg hds hdisc
  have hdt_lt : A 0 0 * A 1 1 - A 0 1 * A 1 0 < 1 :=
    hdt.2.trans_lt ((div_lt_one hS).mpr (by exact_mod_cast hdet))
  refine ⟨by norm_num at hds_lt; exact sub_lt_zero.mpr hds_lt, hdt_lt⟩

/-- Interval-certified block-triangular complex-focus attracting fixed-point certifier. -/
theorem isDiscreteAttractingPt_and_focus_of_ivBlockZero12
    {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    (hfp : Function.IsFixedPt F p) (hdiff : DifferentiableAt ℝ F p)
    (h20 : Dynamics.jacobianMatrix F p 2 0 = 0) (h21 : Dynamics.jacobianMatrix F p 2 1 = 0)
    {M : ScaledMat3} (hM : M.mem (Dynamics.jacobianMatrix F p))
    (hdisc : M.blockDisc.hi < 0) (hdet : M.blockDet2.hi < ivScale)
    (hd3_lo : -ivScale < M.r2.x2.lo) (hd3_hi : M.r2.x2.hi < ivScale) :
    Dynamics.IsDiscreteAttractingPt F p ∧
      ∃ μ : ℂ, μ.im ≠ 0 ∧ ‖μ‖ < 1 ∧
        Dynamics.complexifiedSpectrum (fderiv ℝ F p).toLinearMap =
          {μ, star μ, (Dynamics.jacobianMatrix F p 2 2 : ℂ)} := by
  have hS := ivScale_real_pos; obtain ⟨h1, h2⟩ := ivBlock2_bounds hM hdisc hdet
  have hd3 : |Dynamics.jacobianMatrix F p 2 2| < 1 := by
    have hm := hM.2.2.2.2; rw [ScaledInterval.mem_def, ivScaleNat_real_eq] at hm; rw [abs_lt]
    exact ⟨((div_lt_div_of_pos_right (by exact_mod_cast hd3_lo : (-ivScale : ℝ) < M.r2.x2.lo)
        hS).trans_le hm.1).trans_le' (by rw [neg_div, div_self hS.ne']),
      hm.2.trans_lt ((div_lt_one hS).mpr (by exact_mod_cast hd3_hi))⟩
  obtain ⟨hatt, μ, hμ_im, hμ_norm, hspec⟩ :=
    isDiscreteAttracting_and_focus_of_blockZero12 (Dynamics.jacobianMatrix F p) h20 h21 h1 h2 hd3
  rw [← Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix] at hspec
  refine ⟨⟨hfp, hdiff, fun z hz ↦ ?_⟩, μ, hμ_im, hμ_norm, hspec⟩
  rw [Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix] at hz; exact hatt z hz

/-- Interval-certified block-triangular complex-focus saddle fixed-point certifier. -/
theorem isDiscreteSaddlePt_and_focus_of_ivBlockZero12
    {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    (hfp : Function.IsFixedPt F p) (hdiff : DifferentiableAt ℝ F p)
    (h20 : Dynamics.jacobianMatrix F p 2 0 = 0) (h21 : Dynamics.jacobianMatrix F p 2 1 = 0)
    {M : ScaledMat3} (hM : M.mem (Dynamics.jacobianMatrix F p))
    (hdisc : M.blockDisc.hi < 0) (hdet : M.blockDet2.hi < ivScale)
    (hd3 : M.r2.x2.hi < -ivScale ∨ ivScale < M.r2.x2.lo) :
    Dynamics.IsDiscreteSaddlePt F p ∧
      ∃ μ : ℂ, μ.im ≠ 0 ∧ ‖μ‖ < 1 ∧
        Dynamics.complexifiedSpectrum (fderiv ℝ F p).toLinearMap =
          {μ, star μ, (Dynamics.jacobianMatrix F p 2 2 : ℂ)} := by
  have hS := ivScale_real_pos; obtain ⟨h1, h2⟩ := ivBlock2_bounds hM hdisc hdet
  have hd3_abs : 1 < |Dynamics.jacobianMatrix F p 2 2| := by
    have hm := hM.2.2.2.2; rw [ScaledInterval.mem_def, ivScaleNat_real_eq] at hm; rw [lt_abs]
    rcases hd3 with hhi | hlo
    · exact Or.inr (by linarith [hm.2,
        div_lt_div_of_pos_right (by exact_mod_cast hhi : (M.r2.x2.hi : ℝ) < -ivScale) hS,
        show (-ivScale : ℝ) / ivScale = -1 by rw [neg_div, div_self hS.ne']])
    · exact Or.inl (by linarith [hm.1,
        (one_lt_div hS).mpr (by exact_mod_cast hlo : (ivScale : ℝ) < M.r2.x2.lo)])
  obtain ⟨hsad, μ, hμ_im, hμ_norm, hspec⟩ :=
    isDiscreteSaddle_and_focus_of_blockZero12 (Dynamics.jacobianMatrix F p) h20 h21 h1 h2 hd3_abs
  rw [← Dynamics.complexifiedSpectrum_fderiv_eq_toLin'_jacobianMatrix] at hspec
  refine ⟨⟨hfp, hdiff, ?_⟩, μ, hμ_im, hμ_norm, hspec⟩
  rw [Dynamics.isDiscreteSaddle_iff, ← Dynamics.toLin'_jacobianMatrix]; exact hsad

end Papers.arxiv_2509_12943
