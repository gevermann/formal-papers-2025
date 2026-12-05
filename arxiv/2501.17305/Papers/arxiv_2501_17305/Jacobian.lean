module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Páez Chávez, Aytül Gökçe, Thomas
   Götz, Burcu Gürbüz, "An SIRS-model considering waning efficiency and periodic
   re-vaccination", arXiv:2501.17305 (v1), https://arxiv.org/abs/2501.17305. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2501_17305.Defs

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.GroupTheory.Perm.Fin

/-!
# Jacobian Linearization, Characteristic Polynomial, and Spectral Criterion at the DFE

This module formalizes the smoothness and Fréchet linearization of the discrete vaccination-age
SIRSV vector field `sirsvVectorField` at the positive-vaccination disease-free equilibrium
`dfePosVacc`, computes the characteristic polynomials of the cyclic vaccination block
`cyclicShiftSubId` and of the full Jacobian `sirsvJacobian`, and establishes the eigenvalue sign
and multiplicity criterion governed by `basicReproNumPosVacc` under standard Lean axioms.

## Main declarations

* `contDiff_sirsvVectorField`, `contDiff_one_sirsvVectorField`: analytic (`ContDiff ℝ ⊤`) and
  `C¹` (`ContDiff ℝ 1`) regularity of `sirsvVectorField`.
* `hasFDerivAt_sirsvVectorField_dfePosVacc`, `fderiv_sirsvVectorField_dfePosVacc_kI`,
  `erratum_jacobian_kI_counterexample`: exact Fréchet derivative of `sirsvVectorField` at
  `dfePosVacc P N` equal to `Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsvJacobian P α β γ ν ω)`, exact
  `J_{kI}` entry via cyclic predecessor `k - 1`, and Case-1 counterexample refuting the unshifted
  `sirbg.tex:302` formula on non-constant `ω`.
* `charpoly_cyclicShiftSubId`, `det_cyclicShiftSubId_sub_X`: exact formulas
  `(X + 1) ^ P - 1` and `(-1) ^ P * ((X + 1) ^ P - 1)` for the cyclic vaccination block `C_P`.
* `charpoly_sirsvJacobian`, `det_sirsvJacobian_sub_X`: exact factorization of the full
  `(P + 3) × (P + 3)` Jacobian characteristic polynomial and `det (J - λ E)`.
* `jacobianII_lt_zero_iff`, `jacobianII_eq_zero_iff`, `jacobianII_pos_iff`,
  `root_cyclic_charpoly_re_neg_of_ne_zero`, `rootMultiplicity_zero_cyclic_charpoly`,
  `sirsvJacobian_spectral_criterion`, `sirsvJacobian_exists_pos_root`: equivalence between
  `J_{II} < 0` and `R_{0,ν>0} < 1`, simple zero eigenvalue + strictly negative real parts of all
  nonzero eigenvalues when `R_{0,ν>0} < 1`, and existence of a strictly positive real eigenvalue
  when `R_{0,ν>0} > 1`.

## Source correspondence

Formalizes Section 3 (`sirbg.tex`, lines 288–326) of
`sirbg.tex` (`arXiv:2501.17305v1`):
* Lines 288–302: `contDiff_sirsvVectorField`,
  `hasFDerivAt_sirsvVectorField_dfePosVacc`, `fderiv_sirsvVectorField_dfePosVacc_kI`,
  `erratum_jacobian_kI_counterexample`.
* Lines 304–325: `charpoly_cyclicShiftSubId`, `det_cyclicShiftSubId_sub_X`,
  `charpoly_sirsvJacobian`, `det_sirsvJacobian_sub_X`.
* Line 326: `jacobianII_lt_zero_iff`, `root_cyclic_charpoly_re_neg_of_ne_zero`,
  `rootMultiplicity_zero_cyclic_charpoly`, `sirsvJacobian_spectral_criterion`,
  `sirsvJacobian_exists_pos_root`.

## Formalization Notes

* `sirbg.tex:301-302`: In `J_{II}` and `J_{kI}`, the source prints `V_k^*` in place of the DFE
  value `V_k^0`, and writes `J_{kI} = -(\beta / N)(1 - \omega_k) V_k^* = -(\beta / P)(1 - \omega_k)`
  with index `k` rather than the cyclic predecessor index `k - 1` required by Eqs. `(3d)`–`(3e)`
  (`sirbg.tex:224-226`). Refuted for Table 1's non-constant `\omega` in
  `erratum_jacobian_kI_counterexample` and repaired in `fderiv_sirsvVectorField_dfePosVacc_kI`;
  the characteristic polynomial is unaffected because `sirsvJacobian` is block lower-triangular.
-/

public section

open Filter Matrix Polynomial Topology

namespace Papers.arxiv_2501_17305

/-! ## 1. Regularity and Fréchet Derivative of `sirsvVectorField` -/

section Linearization

private lemma sirsvVectorField_apply_inl_zero (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ)
    (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    sirsvVectorField P α β γ ν N ω Z (Sum.inl 0) =
      -β * Z (Sum.inl 0) * (Z (Sum.inl 1) / N) - ν * Z (Sum.inl 0) + α * Z (Sum.inl 2) := by
  rw [← compS_def (sirsvVectorField P α β γ ν N ω Z), compS_sirsvVectorField,
    compS_def, compI_def, compR_def]

private lemma sirsvVectorField_apply_inl_one (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ)
    (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    sirsvVectorField P α β γ ν N ω Z (Sum.inl 1) =
      β * (Z (Sum.inl 1) / N) * (Z (Sum.inl 0) + ∑ k : Fin P, (1 - ω k) * Z (Sum.inr k)) -
        γ * Z (Sum.inl 1) := by
  rw [← compI_def (sirsvVectorField P α β γ ν N ω Z), compI_sirsvVectorField,
    compS_def, compI_def]
  simp_rw [compV_def]

private lemma sirsvVectorField_apply_inl_two (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ)
    (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    sirsvVectorField P α β γ ν N ω Z (Sum.inl 2) =
      γ * Z (Sum.inl 1) - α * Z (Sum.inl 2) := by
  rw [← compR_def (sirsvVectorField P α β γ ν N ω Z), compR_sirsvVectorField,
    compI_def, compR_def]

private lemma sirsvVectorField_apply_inr (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ)
    (Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) (k : Fin P) :
    sirsvVectorField P α β γ ν N ω Z (Sum.inr k) =
      (1 - β * (1 - ω (k - 1)) * (Z (Sum.inl 1) / N)) * Z (Sum.inr (k - 1)) - Z (Sum.inr k) +
        if k = 0 then ν * Z (Sum.inl 0) else 0 := by
  rw [← compV_def (sirsvVectorField P α β γ ν N ω Z) k, compV_sirsvVectorField,
    compI_def, compS_def, compV_def, compV_def]

/-- The discrete-age SIRSV vector field `sirsvVectorField` is analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_sirsvVectorField (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ) :
    ContDiff ℝ ⊤ (sirsvVectorField P α β γ ν N ω) := by
  refine contDiff_euclidean.2 fun j ↦ ?_
  have hc (m : Fin 3 ⊕ Fin P) :
      ContDiff ℝ ⊤ (fun Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P) ↦ Z m) :=
    contDiff_euclidean.mp contDiff_id m
  rcases j with i | k
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · have hEq : (fun Z ↦ sirsvVectorField P α β γ ν N ω Z (Sum.inl 0)) =
          fun Z ↦ -β * Z (Sum.inl 0) * (Z (Sum.inl 1) / N) - ν * Z (Sum.inl 0) +
            α * Z (Sum.inl 2) :=
        funext (sirsvVectorField_apply_inl_zero P α β γ ν N ω)
      rw [hEq]
      exact (((contDiff_const.mul (hc (Sum.inl 0))).mul ((hc (Sum.inl 1)).div_const N)).sub
        (contDiff_const.mul (hc (Sum.inl 0)))).add (contDiff_const.mul (hc (Sum.inl 2)))
    · have hEq : (fun Z ↦ sirsvVectorField P α β γ ν N ω Z (Sum.inl 1)) =
          fun Z ↦ β * (Z (Sum.inl 1) / N) *
            (Z (Sum.inl 0) + ∑ k : Fin P, (1 - ω k) * Z (Sum.inr k)) - γ * Z (Sum.inl 1) :=
        funext (sirsvVectorField_apply_inl_one P α β γ ν N ω)
      rw [hEq]
      refine ((contDiff_const.mul ((hc (Sum.inl 1)).div_const N)).mul ((hc (Sum.inl 0)).add
        (ContDiff.sum fun k _ ↦ contDiff_const.mul (hc (Sum.inr k))))).sub
        (contDiff_const.mul (hc (Sum.inl 1)))
    · have hEq : (fun Z ↦ sirsvVectorField P α β γ ν N ω Z (Sum.inl 2)) =
          fun Z ↦ γ * Z (Sum.inl 1) - α * Z (Sum.inl 2) :=
        funext (sirsvVectorField_apply_inl_two P α β γ ν N ω)
      rw [hEq]
      exact (contDiff_const.mul (hc (Sum.inl 1))).sub (contDiff_const.mul (hc (Sum.inl 2)))
  · simp_rw [sirsvVectorField_apply_inr]
    have hvac : ContDiff ℝ ⊤
        (fun Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P) ↦ if k = 0 then ν * Z (Sum.inl 0) else 0) := by
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]
        exact contDiff_const.mul (hc (Sum.inl 0))
      · simp only [hk, ↓reduceIte]
        exact contDiff_const
    exact (((contDiff_const.sub (contDiff_const.mul ((hc (Sum.inl 1)).div_const N))).mul
      (hc (Sum.inr (k - 1)))).sub (hc (Sum.inr k))).add hvac

/-- The discrete-age SIRSV vector field `sirsvVectorField` is `C¹` (`ContDiff ℝ 1`). -/
theorem contDiff_one_sirsvVectorField (P : ℕ) [NeZero P] (α β γ ν N : ℝ) (ω : Fin P → ℝ) :
    ContDiff ℝ 1 (sirsvVectorField P α β γ ν N ω) :=
  (contDiff_sirsvVectorField P α β γ ν N ω).of_le le_top

private lemma proj_toEuclideanCLM_sirsvJacobian_apply {P : ℕ} [NeZero P] (α β γ ν : ℝ)
    (ω : Fin P → ℝ) (j : Fin 3 ⊕ Fin P) (h : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    ((EuclideanSpace.proj j).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsvJacobian P α β γ ν ω))) h =
      sirsvJacobian P α β γ ν ω j (Sum.inl 0) * h (Sum.inl 0) +
        sirsvJacobian P α β γ ν ω j (Sum.inl 1) * h (Sum.inl 1) +
        sirsvJacobian P α β γ ν ω j (Sum.inl 2) * h (Sum.inl 2) +
        ∑ k : Fin P, sirsvJacobian P α β γ ν ω j (Sum.inr k) * h (Sum.inr k) := by
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsvJacobian P α β γ ν ω) h) j = _
  rw [Matrix.toEuclideanCLM_apply_apply, sum_univ_sirsv]

private lemma sirsvJacobian_inl_zero_apply {P : ℕ} [NeZero P] (α β γ ν : ℝ) (ω : Fin P → ℝ)
    (h : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    ((EuclideanSpace.proj (Sum.inl 0)).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsvJacobian P α β γ ν ω))) h =
      -ν * h (Sum.inl 0) + α * h (Sum.inl 2) := by
  rw [proj_toEuclideanCLM_sirsvJacobian_apply, sirsvJacobian_def]
  simp [fromBlocks_apply₁₁, fromBlocks_apply₁₂]

private lemma sirsvJacobian_inl_one_apply {P : ℕ} [NeZero P] (α β γ ν : ℝ) (ω : Fin P → ℝ)
    (h : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    ((EuclideanSpace.proj (Sum.inl 1)).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsvJacobian P α β γ ν ω))) h =
      jacobianII P β γ ω * h (Sum.inl 1) := by
  rw [proj_toEuclideanCLM_sirsvJacobian_apply, sirsvJacobian_def]
  simp [fromBlocks_apply₁₁, fromBlocks_apply₁₂]

private lemma sirsvJacobian_inl_two_apply {P : ℕ} [NeZero P] (α β γ ν : ℝ) (ω : Fin P → ℝ)
    (h : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    ((EuclideanSpace.proj (Sum.inl 2)).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsvJacobian P α β γ ν ω))) h =
      γ * h (Sum.inl 1) - α * h (Sum.inl 2) := by
  rw [proj_toEuclideanCLM_sirsvJacobian_apply, sirsvJacobian_def]
  simp [fromBlocks_apply₁₁, fromBlocks_apply₁₂, sub_eq_add_neg]

private lemma sirsvJacobian_inr_apply {P : ℕ} [NeZero P] (α β γ ν : ℝ) (ω : Fin P → ℝ)
    (k : Fin P) (h : EuclideanSpace ℝ (Fin 3 ⊕ Fin P)) :
    ((EuclideanSpace.proj (Sum.inr k)).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsvJacobian P α β γ ν ω))) h =
      (if k = 0 then ν * h (Sum.inl 0) else 0) -
        ((β / (P : ℝ)) * (1 - ω (k - 1))) * h (Sum.inl 1) -
        h (Sum.inr k) + h (Sum.inr (k - 1)) := by
  rw [proj_toEuclideanCLM_sirsvJacobian_apply, sirsvJacobian_def]
  simp only [fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.of_apply, cyclicShiftSubId_apply,
    Fin.isValue]
  have hsum : (∑ m : Fin P,
      ((if k = m then (-1 : ℝ) else 0) + (if m = k - 1 then 1 else 0)) * h (Sum.inr m)) =
      -h (Sum.inr k) + h (Sum.inr (k - 1)) := by
    simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [hsum]
  by_cases hk : k = 0 <;> simp [hk] <;> ring

/-- The Fréchet derivative of `sirsvVectorField` at the positive-vaccination disease-free
equilibrium `dfePosVacc P N` is the continuous linear operator induced by `sirsvJacobian`. -/
theorem hasFDerivAt_sirsvVectorField_dfePosVacc {P : ℕ} [NeZero P] {α β γ ν N : ℝ}
    {ω : Fin P → ℝ} (hN : N ≠ 0) :
    HasFDerivAt (sirsvVectorField P α β γ ν N ω)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsvJacobian P α β γ ν ω)) (dfePosVacc P N) := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro j
  rw [hasFDerivWithinAt_univ]
  set Z₀ := dfePosVacc P N
  have hS0 : Z₀ (Sum.inl 0) = 0 := by
    rw [← compS_def, compS_dfePosVacc]
  have hI0 : Z₀ (Sum.inl 1) = 0 := by
    rw [← compI_def, compI_dfePosVacc]
  have hV0 (k : Fin P) : Z₀ (Sum.inr k) = N / P := by
    rw [← compV_def, compV_dfePosVacc]
  have hd (m : Fin 3 ⊕ Fin P) :
      HasFDerivAt (𝕜 := ℝ) (fun Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P) ↦ Z m)
        (EuclideanSpace.proj (𝕜 := ℝ) m) Z₀ :=
    PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 Z₀ m
  have hdI_div :
      HasFDerivAt (𝕜 := ℝ) (fun Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P) ↦ Z (Sum.inl 1) / N)
        (N⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl 1)) Z₀ := by
    simpa only [div_eq_inv_mul] using (hd (Sum.inl 1)).const_mul N⁻¹
  rcases j with i | k
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · rw [show (fun Z ↦ sirsvVectorField P α β γ ν N ω Z (Sum.inl 0)) =
          fun Z ↦ -β * Z (Sum.inl 0) * (Z (Sum.inl 1) / N) - ν * Z (Sum.inl 0) +
            α * Z (Sum.inl 2) from
        funext (sirsvVectorField_apply_inl_zero P α β γ ν N ω)]
      refine ((((hd (Sum.inl 0)).const_mul (-β)).mul hdI_div).sub
        ((hd (Sum.inl 0)).const_mul ν)).add ((hd (Sum.inl 2)).const_mul α) |>.congr_fderiv ?_
      ext h
      rw [sirsvJacobian_inl_zero_apply]
      simp [hS0, hI0]
    · rw [show (fun Z ↦ sirsvVectorField P α β γ ν N ω Z (Sum.inl 1)) =
          fun Z ↦ β * (Z (Sum.inl 1) / N) *
            (Z (Sum.inl 0) + ∑ k : Fin P, (1 - ω k) * Z (Sum.inr k)) - γ * Z (Sum.inl 1) from
        funext (sirsvVectorField_apply_inl_one P α β γ ν N ω)]
      have hg₁ : HasFDerivAt (fun Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P) ↦ β * (Z (Sum.inl 1) / N))
          (β • (N⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl 1))) Z₀ :=
        hdI_div.const_mul β
      have hg₂ : HasFDerivAt
          (fun Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P) ↦
            Z (Sum.inl 0) + ∑ k : Fin P, (1 - ω k) * Z (Sum.inr k))
          (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (0 : Fin 3)) +
            ∑ k : Fin P, (1 - ω k) • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr k)) Z₀ :=
        (hd (Sum.inl 0)).fun_add
          (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
            (hd (Sum.inr k)).const_mul (1 - ω k))
      refine ((hg₁.mul hg₂).sub ((hd (Sum.inl 1)).const_mul γ)).congr_fderiv ?_
      ext h
      rw [sirsvJacobian_inl_one_apply, jacobianII_def]
      simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_add, FunLike.coe_sum,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, PiLp.proj_apply,
        hS0, hI0, hV0, zero_div, mul_zero, zero_mul, zero_add]
      rw [← Finset.sum_mul]
      field_simp [hN]
    · rw [show (fun Z ↦ sirsvVectorField P α β γ ν N ω Z (Sum.inl 2)) =
          fun Z ↦ γ * Z (Sum.inl 1) - α * Z (Sum.inl 2) from
        funext (sirsvVectorField_apply_inl_two P α β γ ν N ω)]
      refine (((hd (Sum.inl 1)).const_mul γ).sub ((hd (Sum.inl 2)).const_mul α)).congr_fderiv ?_
      ext h
      rw [sirsvJacobian_inl_two_apply]
      simp
  · simp_rw [sirsvVectorField_apply_inr]
    have hf₁ : HasFDerivAt
        (fun Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P) ↦ 1 - β * (1 - ω (k - 1)) * (Z (Sum.inl 1) / N))
        (-((β * (1 - ω (k - 1))) • (N⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl 1)))) Z₀ :=
      (hdI_div.const_mul (β * (1 - ω (k - 1)))).const_sub 1
    have hvac : HasFDerivAt
        (fun Z : EuclideanSpace ℝ (Fin 3 ⊕ Fin P) ↦ if k = 0 then ν * Z (Sum.inl 0) else 0)
        (if k = 0 then ν • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (0 : Fin 3)) else 0) Z₀ := by
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]
        exact (hd (Sum.inl 0)).const_mul ν
      · simp only [hk, ↓reduceIte]
        exact hasFDerivAt_const 0 Z₀
    refine (((hf₁.mul (hd (Sum.inr (k - 1)))).sub (hd (Sum.inr k))).add hvac).congr_fderiv ?_
    ext h
    rw [sirsvJacobian_inr_apply]
    simp only [FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_neg, Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, PiLp.proj_apply, hI0, hV0, zero_div,
      mul_zero, sub_zero, one_smul]
    have hif :
        (if k = 0 then ν • EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (0 : Fin 3)) else 0) h =
          if k = 0 then ν * h (Sum.inl 0) else 0 := by
      by_cases hk : k = 0 <;> simp [hk]
    rw [hif]
    field_simp [hN]
    ring

/-- Exact `J_{kI}` entry of the Fréchet derivative of `sirsvVectorField` at `dfePosVacc P N`:
for any continuous linear map `L` satisfying `HasFDerivAt (sirsvVectorField P α β γ ν N ω) L
(dfePosVacc P N)`, the `Sum.inr k` coordinate of `L` on the infectious unit vector equals
`-((β / (P : ℝ)) * (1 - ω (k - 1))) = sirsvJacobian P α β γ ν ω (Sum.inr k) (Sum.inl 1)`. -/
theorem fderiv_sirsvVectorField_dfePosVacc_kI {P : ℕ} [NeZero P] {α β γ ν N : ℝ}
    {ω : Fin P → ℝ} (hN : N ≠ 0)
    {L : EuclideanSpace ℝ (Fin 3 ⊕ Fin P) →L[ℝ] EuclideanSpace ℝ (Fin 3 ⊕ Fin P)}
    (hL : HasFDerivAt (sirsvVectorField P α β γ ν N ω) L (dfePosVacc P N)) (k : Fin P) :
    L (EuclideanSpace.single (Sum.inl 1) (1 : ℝ)) (Sum.inr k) =
        -((β / (P : ℝ)) * (1 - ω (k - 1))) ∧
      sirsvJacobian P α β γ ν ω (Sum.inr k) (Sum.inl 1) =
        -((β / (P : ℝ)) * (1 - ω (k - 1))) := by
  have hEq : L = Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsvJacobian P α β γ ν ω) :=
    hL.unique (hasFDerivAt_sirsvVectorField_dfePosVacc hN)
  subst hEq
  refine ⟨?_, ?_⟩
  · change ((EuclideanSpace.proj (Sum.inr k)).comp
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsvJacobian P α β γ ν ω)))
        (EuclideanSpace.single (Sum.inl 1) (1 : ℝ)) = _
    rw [sirsvJacobian_inr_apply]
    simp [EuclideanSpace.single]
  · rw [sirsvJacobian_def]
    simp [fromBlocks_apply₂₁]

/-- Counterexample showing that the literal `sirbg.tex:302` formula `-(β / P) * (1 - ω k)`
disagrees with the true `J_{0, I}` Fréchet derivative entry at `dfePosVacc` for Table 1's
strictly decreasing waning efficiency `ω k = Real.exp (-(k : ℝ) / 60)` (`P = 90`, `N = 1000`). -/
theorem erratum_jacobian_kI_counterexample :
    ∃ (α β γ ν N : ℝ) (ω : Fin 90 → ℝ),
      0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < ν ∧ 0 < N ∧
      (∀ k, 0 < ω k ∧ ω k ≤ 1) ∧ StrictAnti ω ∧
      HasFDerivAt (sirsvVectorField 90 α β γ ν N ω)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsvJacobian 90 α β γ ν ω)) (dfePosVacc 90 N) ∧
      fderiv ℝ (sirsvVectorField 90 α β γ ν N ω) (dfePosVacc 90 N)
          (EuclideanSpace.single (Sum.inl 1) (1 : ℝ)) (Sum.inr 0) ≠
        -((β / (90 : ℝ)) * (1 - ω 0)) ∧
      sirsvJacobian 90 α β γ ν ω (Sum.inr 0) (Sum.inl 1) ≠
        -((β / (90 : ℝ)) * (1 - ω 0)) := by
  let ω : Fin 90 → ℝ := fun k ↦ Real.exp (-(k : ℝ) / 60)
  have hω_bounds : ∀ k : Fin 90, 0 < ω k ∧ ω k ≤ 1 := fun k ↦ by
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k.val
    linarith
  have hω_anti : StrictAnti ω := by
    intro j k hjk
    dsimp only [ω]
    rw [Real.exp_lt_exp]
    have hcast : ((j : ℕ) : ℝ) < ((k : ℕ) : ℝ) := Nat.cast_lt.mpr hjk
    linarith
  have hF : HasFDerivAt (sirsvVectorField 90 0.005 0.23 0.1 0.01 1000 ω)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsvJacobian 90 0.005 0.23 0.1 0.01 ω))
      (dfePosVacc 90 1000) :=
    hasFDerivAt_sirsvVectorField_dfePosVacc (by norm_num : (1000 : ℝ) ≠ 0)
  have hfd : fderiv ℝ (sirsvVectorField 90 0.005 0.23 0.1 0.01 1000 ω) (dfePosVacc 90 1000) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (sirsvJacobian 90 0.005 0.23 0.1 0.01 ω) :=
    hF.fderiv
  obtain ⟨hL, hM⟩ := fderiv_sirsvVectorField_dfePosVacc_kI (by norm_num : (1000 : ℝ) ≠ 0) hF 0
  have hprev : ((0 - 1 : Fin 90) : ℕ) = 89 := rfl
  have hne : -((0.23 / (90 : ℝ)) * (1 - ω (0 - 1))) ≠ -((0.23 / (90 : ℝ)) * (1 - ω 0)) := by
    dsimp only [ω]
    rw [hprev]
    have h0 : Real.exp (-(((0 : Fin 90) : ℕ) : ℝ) / 60) = 1 := by simp
    have h89 : Real.exp (-((89 : ℕ) : ℝ) / 60) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    rw [h0]
    linarith
  refine ⟨0.005, 0.23, 0.1, 0.01, 1000, ω, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hω_bounds, hω_anti, hF, ?_, hM ▸ hne⟩
  rw [hfd]
  exact hL ▸ hne

end Linearization

/-! ## 2. Characteristic Polynomial of the Cyclic Block `cyclicShiftSubId` -/

section CyclicBlock

private def cyclicShiftMatrix (R : Type*) [CommRing R] (P : ℕ) :
    Matrix (Fin P) (Fin P) R :=
  Matrix.of fun i j ↦ let _ := i.neZero; if j = i - 1 then 1 else 0

private lemma cyclicShiftSubId_eq_cyclicShiftMatrix_sub_one (R : Type*) [CommRing R] (P : ℕ)
    [NeZero P] :
    cyclicShiftSubId R P = cyclicShiftMatrix R P - 1 := by
  ext i j
  rw [cyclicShiftSubId_apply, Matrix.sub_apply, cyclicShiftMatrix, Matrix.of_apply,
    Matrix.one_apply]
  split_ifs <;> ring

private lemma perm_eq_one_or_finRotate_of_step {n : ℕ} (σ : Equiv.Perm (Fin (n + 2)))
    (hstep : ∀ i : Fin (n + 2), σ i = i ∨ σ i = i + 1) :
    σ = 1 ∨ σ = finRotate (n + 2) := by
  have h1_ne : (1 : Fin (n + 2)) ≠ 0 :=
    Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 2)])
  by_cases hfix : ∃ i₀ : Fin (n + 2), σ i₀ = i₀
  · left
    obtain ⟨i₀, hi₀⟩ := hfix
    have hwalk : ∀ m : ℕ, ∀ k : Fin (n + 2), k.val = m → σ (i₀ + k) = i₀ + k := by
      intro m
      induction m with
      | zero =>
        intro k hk
        have hk0 : k = 0 := Fin.ext hk
        simpa [hk0] using hi₀
      | succ m ih =>
        intro k hk
        let k' : Fin (n + 2) := ⟨m, by omega⟩
        have hk_eq : k = k' + 1 := by
          refine Fin.ext ?_
          simp [k', Fin.val_add, hk,
            Nat.mod_eq_of_lt (by omega : 1 < n + 2), Nat.mod_eq_of_lt (by omega : m + 1 < n + 2)]
        have ihk' := ih k' rfl
        set x : Fin (n + 2) := i₀ + k'
        obtain ⟨j, hj⟩ := σ.surjective (x + 1)
        have hstepj : x + 1 = j ∨ x + 1 = j + 1 := hj ▸ hstep j
        have h_next : σ (x + 1) = x + 1 := by
          rcases hstepj with rfl | hj1
          · exact hj
          · exfalso
            have hjx : j = x := add_right_cancel hj1.symm
            rw [hjx, ihk'] at hj
            have hx : x + 1 = x + 0 := by rw [add_zero]; exact hj.symm
            exact h1_ne (add_left_cancel hx)
        simpa [x, hk_eq, add_assoc] using h_next
    refine Equiv.ext fun i ↦ ?_
    have hi : i = i₀ + (i - i₀) := (add_sub_cancel i₀ i).symm
    calc σ i = σ (i₀ + (i - i₀)) := by rw [← hi]
      _ = i₀ + (i - i₀) := hwalk (i - i₀).val (i - i₀) rfl
      _ = i := hi.symm
  · right
    push Not at hfix
    refine Equiv.ext fun i ↦ ?_
    rw [finRotate_apply]
    exact (hstep i).resolve_left (hfix i)

private lemma charpoly_cyclicShiftMatrix (R : Type*) [CommRing R] (P : ℕ) [NeZero P] :
    (cyclicShiftMatrix R P).charpoly = Polynomial.X ^ P - 1 := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne P)
  rw [hn]
  rcases n with _ | m
  · rw [Matrix.charpoly, Matrix.det_unique]
    simp [cyclicShiftMatrix, Matrix.charmatrix_apply_eq]
  · have h1_ne : (1 : Fin (m + 2)) ≠ 0 :=
      Fin.ne_of_val_ne (by simp [Nat.mod_eq_of_lt (by omega : 1 < m + 2)])
    set M : Matrix (Fin (m + 2)) (Fin (m + 2)) (Polynomial R) :=
      Matrix.charmatrix (cyclicShiftMatrix R (m + 2))
    have hM_diag (i : Fin (m + 2)) : M i i = Polynomial.X := by
      have hne : i ≠ i - 1 := fun h ↦ h1_ne (sub_eq_self.1 h.symm)
      simp only [M, Matrix.charmatrix_apply_eq, cyclicShiftMatrix, Matrix.of_apply]
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, map_zero, sub_zero]
    have hM_sub (i : Fin (m + 2)) : M (i + 1) i = -1 := by
      have hne : i + 1 ≠ i := fun h ↦ h1_ne (add_left_cancel (by rw [add_zero, h]))
      simp [M, hne, cyclicShiftMatrix]
    have hM_zero {r c : Fin (m + 2)} (h1 : r ≠ c) (h2 : r ≠ c + 1) : M r c = 0 := by
      have hsub : c ≠ r - 1 := fun h ↦ h2 (eq_add_of_sub_eq h.symm)
      simp only [M, Matrix.charmatrix_apply_ne _ _ _ h1, cyclicShiftMatrix, Matrix.of_apply]
      rw [ite_eq_right_iff.mpr fun h ↦ (hsub h).elim, map_zero, neg_zero]
    rw [Matrix.charpoly]
    change M.det = Polynomial.X ^ (m + 2) - 1
    rw [Matrix.det_apply]
    have hsub_set :
        ({(1 : Equiv.Perm (Fin (m + 2))), finRotate (m + 2)} :
          Finset (Equiv.Perm (Fin (m + 2)))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub_set]
    · have hne_rot : (1 : Equiv.Perm (Fin (m + 2))) ≠ finRotate (m + 2) := by
        intro h
        have h0 := congrArg (fun e : Equiv.Perm (Fin (m + 2)) ↦ e 0) h
        simp only [Equiv.Perm.one_apply, finRotate_apply, zero_add] at h0
        exact h1_ne h0.symm
      rw [Finset.sum_pair hne_rot]
      have hterm1 :
          Equiv.Perm.sign (1 : Equiv.Perm (Fin (m + 2))) •
              ∏ i : Fin (m + 2), M ((1 : Equiv.Perm (Fin (m + 2))) i) i =
            Polynomial.X ^ (m + 2) := by
        simp [hM_diag]
      have hterm2 :
          Equiv.Perm.sign (finRotate (m + 2)) •
              ∏ i : Fin (m + 2), M (finRotate (m + 2) i) i =
            (-1 : Polynomial R) := by
        rw [sign_finRotate]
        have hprod : (∏ i : Fin (m + 2), M (finRotate (m + 2) i) i) =
            (-1 : Polynomial R) ^ (m + 2) := by
          simp_rw [finRotate_apply, hM_sub]
          simp
        rw [hprod, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
          zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
        have hexp : m + 2 - 1 = m + 1 := rfl
        rw [hexp, pow_succ (-1 : Polynomial R) (m + 1), ← mul_assoc, ← mul_pow]
        simp
      rw [hterm1, hterm2, sub_eq_add_neg]
    · intro σ _ hσ
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ
      have hnot : ¬ ∀ i : Fin (m + 2), σ i = i ∨ σ i = i + 1 := fun h ↦ by
        rcases perm_eq_one_or_finRotate_of_step σ h with rfl | rfl
        · exact hσ.1 rfl
        · exact hσ.2 rfl
      push Not at hnot
      obtain ⟨i, hi1, hi2⟩ := hnot
      have hzero : (∏ j : Fin (m + 2), M (σ j) j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (hM_zero hi1 hi2)
      simp [hzero]

/-- The characteristic polynomial of the cyclic `P × P` matrix `cyclicShiftSubId R P` is
`(X + 1) ^ P - 1` over any commutative ring `R`. -/
theorem charpoly_cyclicShiftSubId (R : Type*) [CommRing R] (P : ℕ) [NeZero P] :
    (cyclicShiftSubId R P).charpoly = (Polynomial.X + 1) ^ P - 1 := by
  let φ : Polynomial R →+* Polynomial R :=
    Polynomial.eval₂RingHom Polynomial.C (Polynomial.X + 1)
  have hmap :
      Matrix.charmatrix (cyclicShiftSubId R P) =
        (Matrix.charmatrix (cyclicShiftMatrix R P)).map φ := by
    ext i j
    rw [cyclicShiftSubId_eq_cyclicShiftMatrix_sub_one, Matrix.map_apply]
    by_cases h : i = j
    · subst h
      simp [φ, Matrix.charmatrix_apply_eq, Matrix.one_apply_eq]
      ring
    · simp [φ, Matrix.charmatrix_apply_ne _ _ _ h, Matrix.one_apply_ne h]
  calc (cyclicShiftSubId R P).charpoly
      = (Matrix.charmatrix (cyclicShiftSubId R P)).det := rfl
    _ = ((Matrix.charmatrix (cyclicShiftMatrix R P)).map φ).det := by rw [hmap]
    _ = (φ.mapMatrix (Matrix.charmatrix (cyclicShiftMatrix R P))).det := rfl
    _ = φ ((Matrix.charmatrix (cyclicShiftMatrix R P)).det) := by rw [← RingHom.map_det]
    _ = φ ((cyclicShiftMatrix R P).charpoly) := rfl
    _ = φ (Polynomial.X ^ P - 1) := by rw [charpoly_cyclicShiftMatrix]
    _ = (Polynomial.X + 1) ^ P - 1 := by simp [φ]

/-- Determinant identity `det (C_P - X I) = (-1) ^ P * ((X + 1) ^ P - 1)` for the cyclic
vaccination block `cyclicShiftSubId R P`. -/
theorem det_cyclicShiftSubId_sub_X (R : Type*) [CommRing R] (P : ℕ) [NeZero P] :
    Matrix.det ((cyclicShiftSubId R P).map Polynomial.C - (Polynomial.X : Polynomial R) • 1) =
      (-1 : Polynomial R) ^ P * ((Polynomial.X + 1) ^ P - 1) := by
  have hneg :
      (cyclicShiftSubId R P).map Polynomial.C - (Polynomial.X : Polynomial R) • 1 =
        -(Matrix.charmatrix (cyclicShiftSubId R P)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.charmatrix_apply_eq, Matrix.one_apply_eq]
    · simp [Matrix.charmatrix_apply_ne _ _ _ h, Matrix.one_apply_ne h]
  rw [hneg, Matrix.det_neg, Fintype.card_fin]
  exact congrArg ((-1 : Polynomial R) ^ P * ·) (charpoly_cyclicShiftSubId R P)

end CyclicBlock

/-! ## 3. Characteristic Polynomial of `sirsvJacobian` -/

section JacobianCharpoly

/-- The characteristic polynomial of the `(P + 3) × (P + 3)` Jacobian `sirsvJacobian` factors as
`(X - J_{II}) * (X + α) * (X + ν) * ((X + 1) ^ P - 1)`. -/
theorem charpoly_sirsvJacobian (P : ℕ) [NeZero P] (α β γ ν : ℝ) (ω : Fin P → ℝ) :
    (sirsvJacobian P α β γ ν ω).charpoly =
      (Polynomial.X - Polynomial.C (jacobianII P β γ ω)) * (Polynomial.X + Polynomial.C α) *
        (Polynomial.X + Polynomial.C ν) * ((Polynomial.X + 1) ^ P - 1) := by
  rw [sirsvJacobian_def, Matrix.charpoly_fromBlocks_zero₁₂, charpoly_cyclicShiftSubId]
  congr 1
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp
  ring

/-- Determinant identity `det (J - X I)` for the `(P + 3) × (P + 3)` Jacobian `sirsvJacobian`. -/
theorem det_sirsvJacobian_sub_X (P : ℕ) [NeZero P] (α β γ ν : ℝ) (ω : Fin P → ℝ) :
    Matrix.det ((sirsvJacobian P α β γ ν ω).map Polynomial.C -
      (Polynomial.X : Polynomial ℝ) • 1) =
      (-1 : Polynomial ℝ) ^ P * (Polynomial.C (jacobianII P β γ ω) - Polynomial.X) *
        (Polynomial.X + Polynomial.C α) * (Polynomial.X + Polynomial.C ν) *
        ((Polynomial.X + 1) ^ P - 1) := by
  have hneg :
      (sirsvJacobian P α β γ ν ω).map Polynomial.C - (Polynomial.X : Polynomial ℝ) • 1 =
        -(Matrix.charmatrix (sirsvJacobian P α β γ ν ω)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp [Matrix.charmatrix_apply_eq, Matrix.one_apply_eq]
    · simp [Matrix.charmatrix_apply_ne _ _ _ h, Matrix.one_apply_ne h]
  rw [hneg, Matrix.det_neg, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  change (-1 : Polynomial ℝ) ^ (3 + P) * (sirsvJacobian P α β γ ν ω).charpoly = _
  rw [charpoly_sirsvJacobian, pow_add]
  have hm3 : (-1 : Polynomial ℝ) ^ 3 = -1 := by norm_num
  rw [hm3]
  ring

end JacobianCharpoly

/-! ## 4. Spectral Criterion in Terms of `basicReproNumPosVacc` -/

section SpectralCriterion

private lemma jacobianII_eq_mul_basicReproNumPosVacc_sub_one {P : ℕ} [NeZero P] {β γ : ℝ}
    {ω : Fin P → ℝ} (hγ : 0 < γ) :
    jacobianII P β γ ω = γ * (basicReproNumPosVacc P β γ ω - 1) := by
  have hP : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne P)
  rw [jacobianII_def, basicReproNumPosVacc_def]
  field_simp [hγ.ne', hP]

/-- For `γ > 0`, `jacobianII P β γ ω < 0` holds if and only if
`basicReproNumPosVacc P β γ ω < 1`. -/
theorem jacobianII_lt_zero_iff {P : ℕ} [NeZero P] {β γ : ℝ} {ω : Fin P → ℝ} (hγ : 0 < γ) :
    jacobianII P β γ ω < 0 ↔ basicReproNumPosVacc P β γ ω < 1 := by
  rw [jacobianII_eq_mul_basicReproNumPosVacc_sub_one hγ, mul_neg_iff]
  constructor
  · rintro (⟨_, hsub⟩ | ⟨hneg, _⟩)
    · linarith
    · linarith
  · intro hlt
    exact Or.inl ⟨hγ, sub_neg.mpr hlt⟩

/-- For `γ > 0`, `jacobianII P β γ ω = 0` holds if and only if
`basicReproNumPosVacc P β γ ω = 1`. -/
theorem jacobianII_eq_zero_iff {P : ℕ} [NeZero P] {β γ : ℝ} {ω : Fin P → ℝ} (hγ : 0 < γ) :
    jacobianII P β γ ω = 0 ↔ basicReproNumPosVacc P β γ ω = 1 := by
  rw [jacobianII_eq_mul_basicReproNumPosVacc_sub_one hγ, mul_eq_zero, or_iff_right hγ.ne',
    sub_eq_zero]

/-- For `γ > 0`, `0 < jacobianII P β γ ω` holds if and only if
`1 < basicReproNumPosVacc P β γ ω`. -/
theorem jacobianII_pos_iff {P : ℕ} [NeZero P] {β γ : ℝ} {ω : Fin P → ℝ} (hγ : 0 < γ) :
    0 < jacobianII P β γ ω ↔ 1 < basicReproNumPosVacc P β γ ω := by
  rw [jacobianII_eq_mul_basicReproNumPosVacc_sub_one hγ, mul_pos_iff_of_pos_left hγ, sub_pos]

/-- Every complex root `μ` of `(X + 1) ^ P - 1` is either `0` or satisfies `μ.re < 0`. -/
theorem root_cyclic_charpoly_re_neg_of_ne_zero {P : ℕ} [NeZero P] {μ : ℂ}
    (hμ : Polynomial.aeval μ ((Polynomial.X + 1 : Polynomial ℝ) ^ P - 1) = 0) :
    μ = 0 ∨ μ.re < 0 := by
  have hpow : (μ + 1) ^ P = 1 := by
    rw [map_sub, map_pow, map_add, aeval_X, map_one, sub_eq_zero] at hμ
    exact hμ
  have hnorm_pow : ‖μ + 1‖ ^ P = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hnorm : ‖μ + 1‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg (μ + 1)) (NeZero.ne P)).1 hnorm_pow
  have hsq : Complex.normSq (μ + 1) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  rw [Complex.normSq_apply] at hsq
  have hre_im : μ.re ^ 2 + 2 * μ.re + μ.im ^ 2 = 0 := by
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hsq
    linarith
  by_cases hre : μ.re < 0
  · exact Or.inr hre
  · left
    have hre_nonneg : 0 ≤ μ.re := not_lt.1 hre
    have hre0 : μ.re = 0 := by nlinarith [sq_nonneg μ.re, sq_nonneg μ.im]
    have him0 : μ.im = 0 := by nlinarith [sq_nonneg μ.im]
    exact Complex.ext hre0 him0

/-- Zero is a simple root (multiplicity `1`) of `(X + 1) ^ P - 1` over `ℝ`. -/
theorem rootMultiplicity_zero_cyclic_charpoly (P : ℕ) [NeZero P] :
    ((Polynomial.X + 1 : Polynomial ℝ) ^ P - 1).rootMultiplicity 0 = 1 := by
  set p : Polynomial ℝ := (Polynomial.X + 1) ^ P - 1
  have hderiv : Polynomial.derivative p = (P : Polynomial ℝ) * (Polynomial.X + 1) ^ (P - 1) := by
    simp only [p, derivative_sub, derivative_one, sub_zero, derivative_pow, derivative_add,
      derivative_X, add_zero, mul_one, map_natCast]
  have hderiv0 : ¬ (Polynomial.derivative p).IsRoot 0 := by
    rw [Polynomial.IsRoot, hderiv, eval_mul, eval_natCast, eval_pow, eval_add, eval_X, eval_one,
      zero_add, one_pow, mul_one]
    exact Nat.cast_ne_zero.2 (NeZero.ne P)
  have hp : p ≠ 0 := by
    intro h0
    apply hderiv0
    rw [h0, derivative_zero, Polynomial.IsRoot, eval_zero]
  have hroot0 : p.IsRoot 0 := by
    simp [p, Polynomial.IsRoot]
  have hpos : 0 < p.rootMultiplicity 0 := (Polynomial.rootMultiplicity_pos hp).2 hroot0
  have hnot_gt : ¬ 1 < p.rootMultiplicity 0 := by
    rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hp]
    exact fun h ↦ hderiv0 h.2
  omega

/-- Spectral criterion at the positive-vaccination DFE when `basicReproNumPosVacc P β γ ω < 1`:
`0` is a simple eigenvalue (`rootMultiplicity 0 = 1`) and every nonzero complex eigenvalue `μ` has
strictly negative real part `μ.re < 0`. -/
theorem sirsvJacobian_spectral_criterion {P : ℕ} [NeZero P] {α β γ ν : ℝ} {ω : Fin P → ℝ}
    (hα : 0 < α) (hν : 0 < ν) (hγ : 0 < γ) (hR0 : basicReproNumPosVacc P β γ ω < 1) :
    Polynomial.aeval (0 : ℂ) (sirsvJacobian P α β γ ν ω).charpoly = 0 ∧
      (sirsvJacobian P α β γ ν ω).charpoly.rootMultiplicity 0 = 1 ∧
      ∀ μ : ℂ, Polynomial.aeval μ (sirsvJacobian P α β γ ν ω).charpoly = 0 →
        μ ≠ 0 → μ.re < 0 := by
  have hJ : jacobianII P β γ ω < 0 := (jacobianII_lt_zero_iff hγ).2 hR0
  refine ⟨?_, ?_, ?_⟩
  · rw [charpoly_sirsvJacobian]
    simp [map_sub, map_mul, map_pow, map_add]
  · set q : Polynomial ℝ :=
      (Polynomial.X - Polynomial.C (jacobianII P β γ ω)) *
        (Polynomial.X + Polynomial.C α) * (Polynomial.X + Polynomial.C ν)
    set c : Polynomial ℝ := (Polynomial.X + 1) ^ P - 1
    have hq_not_root : ¬ q.IsRoot 0 := by
      rw [Polynomial.IsRoot, eval_mul, eval_mul, eval_sub, eval_add, eval_add, eval_X, eval_C,
        eval_C, eval_C]
      have hprod : (-jacobianII P β γ ω) * α * ν > 0 := mul_pos (mul_pos (neg_pos.2 hJ) hα) hν
      linarith
    have hq0 : q ≠ 0 := fun h ↦ hq_not_root (by simp [h])
    have hc0 : c ≠ 0 := by
      intro hc
      have h1 : c.rootMultiplicity 0 = 0 := by simp [hc]
      rw [rootMultiplicity_zero_cyclic_charpoly P] at h1
      exact one_ne_zero h1
    rw [charpoly_sirsvJacobian]
    change (q * c).rootMultiplicity 0 = 1
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hq0 hc0),
      Polynomial.rootMultiplicity_eq_zero hq_not_root, zero_add,
      rootMultiplicity_zero_cyclic_charpoly P]
  · intro μ hμ hμ0
    rw [charpoly_sirsvJacobian] at hμ
    simp only [map_mul, mul_eq_zero] at hμ
    rcases hμ with ((h1 | h2) | h3) | h4
    · rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at h1
      simpa [h1] using hJ
    · rw [map_add, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at h2
      simpa [h2] using neg_lt_zero.2 hα
    · rw [map_add, aeval_X, aeval_C, add_eq_zero_iff_eq_neg] at h3
      simpa [h3] using neg_lt_zero.2 hν
    · exact (root_cyclic_charpoly_re_neg_of_ne_zero h4).resolve_left hμ0

/-- When `1 < basicReproNumPosVacc P β γ ω`, `jacobianII P β γ ω` is a strictly positive real
eigenvalue of `sirsvJacobian P α β γ ν ω`. -/
theorem sirsvJacobian_exists_pos_root {P : ℕ} [NeZero P] {α β γ ν : ℝ} {ω : Fin P → ℝ}
    (hγ : 0 < γ) (hR0 : 1 < basicReproNumPosVacc P β γ ω) :
    0 < jacobianII P β γ ω ∧
      Polynomial.aeval ((jacobianII P β γ ω : ℝ) : ℂ)
        (sirsvJacobian P α β γ ν ω).charpoly = 0 := by
  refine ⟨(jacobianII_pos_iff hγ).2 hR0, ?_⟩
  rw [charpoly_sirsvJacobian]
  simp [map_sub, map_mul]

end SpectralCriterion

end Papers.arxiv_2501_17305
