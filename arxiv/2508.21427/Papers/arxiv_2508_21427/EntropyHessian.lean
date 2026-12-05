module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Thein, Hendrik Ranocha,
   "Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
   Entropy-Stable Discontinuous Galerkin Methods", arXiv:2508.21427,
   https://arxiv.org/abs/2508.21427, DOI: https://doi.org/10.1016/j.jcp.2026.114959. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2508_21427.ConservativeSystem
public import Papers.arxiv_2508_21427.EntropyFirstDerivatives
public import Papers.arxiv_2508_21427.FluxAndEntropy

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Entropy Hessian, Strict Convexity/Concavity, and Appendix A Discrepancies

Formalization of Appendix A (`\label{app:entropy}`, `lines 1821–1882`) of Ferdinand Thein and
Hendrik Ranocha, *Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler
Equations with Entropy-Stable Discontinuous Galerkin Methods* (`arXiv:2508.21427`,
`manuscript_thein_ranocha_rev1.tex`).

## Main declarations

* **Entropy Hessian, regularity, and strict convexity/concavity**:
  `mathEntropyHessianMatrixPrim`, `mathEntropyHessianMatrix`, `hasFDerivAt_physEntropyVars`,
  `hasFDerivAt_mathEntropyVars`, `fderiv_mathEntropyVars_eq`, `contDiffOn_consPressure`,
  `contDiffOn_physEntropy`, `contDiffOn_mathEntropy`, `fderiv_fderiv_mathEntropy_eq`,
  `mathEntropyHessianMatrixPrim_posDef`, `fderiv_fderiv_mathEntropy_pos`,
  `strictConvexOn_mathEntropy`, `strictConcaveOn_physEntropy`.
* **Appendix A discrepancy witnesses (`d = 2`, `p = 1`, `u = (2, 0)`)**: `paperA1Matrix`,
  `paperA2Matrix`, `paperA3Matrix`, `paperHessianNegEntropyMatrix`,
  `not_paperA3_mulVec_zero_mem`, `paperHessianNegEntropy_not_posSemidef`,
  `paperSecondDeriv_castSucc_ne_fderiv`, `paperMixedDeriv_ne_fderiv`.

## Source correspondence

* `manuscript_thein_ranocha_rev1.tex`, Appendix A
  (`lines 1821–1882`): repaired Hessian `mathEntropyHessianMatrixPrim`,
  `mathEntropyHessianMatrix`, `hasFDerivAt_physEntropyVars`, `hasFDerivAt_mathEntropyVars`,
  `fderiv_fderiv_mathEntropy_pos`, `strictConvexOn_mathEntropy`, `strictConcaveOn_physEntropy`.

## Formalization Notes

* `arXiv:2508.21427`, Appendix A (`lines 1825–1882`):
  - **Spatial Hessian coefficients (`lines 1825–1826, 1851–1858`)**: The stated expressions
    write `(1 + u_i²) (3 + 2 |u|²) + u_i² (1 + |u|²)` and `u_i u_j (4 + 3 |u|²)` for the
    spatial second derivatives, whereas differentiating `h_i = -(1/4) p^(-1/4) u_i` yields
    `(3 + 2 |u|²) + u_i² (7 + 6 |u|²)` and `u_i u_j (7 + 6 |u|²)`.
  - **Mixed energy–momentum second derivative (`lines 1827, 1861–1867`)**: Line 1827 writes
    `∂_{w_i w_{d+1}}² η = -u_i (5 + 6 |u|²) / (16 p^(5/4) (3 + 2 |u|²))`, whereas the true
    partial derivative is positive (`+u_i (5 + 6 |u|²) / (16 p^(5/4) (3 + 2 |u|²))`), making the
    off-diagonal border entries of `D²(-η)` negative (`-u_i (5 + 6 |u|²) Γ`).
  - **Consequences for `A₁ + A₂ + A₃` and `ker(A₃)` (`lines 1875–1881`)**: Under the stated
    coefficients and signs, `(1, 0, 0) ∉ ker(A₃)` (`not_paperA3_mulVec_zero_mem`) and
    `A₁ + A₂ + A₃` is indefinite at `d = 2, p = 1, u = (2, 0)` along `v = (-1, 0, 1)`
    (`paperHessianNegEntropy_not_posSemidef`).
-/

@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped BigOperators Matrix Topology

/-! ### Private Helpers -/

private noncomputable def coordProj (d : ℕ) (i : Fin (d + 1)) : (Fin (d + 1) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) i

private lemma sum_ite_eq_add_mul {d : ℕ} (a : Fin d) (c₁ c₂ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (v : Fin (d + 1) → ℝ) :
    (∑ b : Fin d, ((if a = b then c₁ else 0) + c₂ * u b) * v b.castSucc) =
      c₁ * v a.castSucc + c₂ * ∑ b : Fin d, u b * v b.castSucc := by
  have hsp : ∀ b : Fin d, ((if a = b then c₁ else 0) + c₂ * u b) * v b.castSucc =
      (if b = a then c₁ * v b.castSucc else 0) + c₂ * (u b * v b.castSucc) := fun b ↦ by
    by_cases hba : a = b
    · subst hba; simp; ring
    · simp [hba, Ne.symm hba]; ring
  simp only [hsp, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum]

private lemma sum_consPressure_spatial {d : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (v : Fin (d + 1) → ℝ) :
    (∑ j : Fin d, (-2 * u j * lorentzFactor u / (3 + 2 * ‖u‖ ^ 2)) * v j.castSucc) =
      (-2 * lorentzFactor u / (3 + 2 * ‖u‖ ^ 2)) * ∑ b : Fin d, u b * v b.castSucc := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma rpow_neg_quarter_eq_mul_neg_five_quarters {p : ℝ} (hp : 0 < p) :
    p ^ (-(1 / 4 : ℝ)) = p * p ^ (-(5 / 4 : ℝ)) := by
  calc p ^ (-(1 / 4 : ℝ)) = p ^ ((1 : ℝ) + -(5 / 4 : ℝ)) := by norm_num
    _ = p * p ^ (-(5 / 4 : ℝ)) := by rw [Real.rpow_add hp, Real.rpow_one]

private lemma alg_physEntropyVars_castSucc {p p54 Γ r ua S va vL : ℝ}
    (hp : p ≠ 0) (hp54 : p54 ≠ 0) (hΓ : Γ ≠ 0) (hD : 3 + 2 * r ≠ 0) (hΓsq : Γ ^ 2 = 1 + r) :
    -(1 / 4 : ℝ) * (p * p54⁻¹ * ((4 * p * Γ)⁻¹ * va +
        ua * (5 + 4 * r) / (4 * p * Γ * (3 + 2 * r)) * S -
        ua * (1 + r) / (p * (3 + 2 * r)) * vL)) +
      ua * (-(1 / 4 : ℝ) * (-(1 / 4 : ℝ) * (p54⁻¹ * (-2 * Γ / (3 + 2 * r) * S +
        (1 + 2 * r) / (3 + 2 * r) * vL)))) =
      -(16 * p54 * Γ * (3 + 2 * r))⁻¹ * ((3 + 2 * r) * va + ua * (7 + 6 * r) * S) +
        -(16 * p54 * Γ * (3 + 2 * r))⁻¹ * -(ua * (5 + 6 * r) * Γ) * vL := by
  set D := 3 + 2 * r
  field_simp [hp, hp54, hΓ, hD]; dsimp [D]; ring_nf; simp only [hΓsq]; ring

private lemma alg_physEntropyVars_last {p p54 Γ r S vL : ℝ}
    (hp : p ≠ 0) (hp54 : p54 ≠ 0) (hΓ : Γ ≠ 0) (hΓsq : Γ ^ 2 = 1 + r) :
    (1 / 4 : ℝ) * (p * p54⁻¹ * (Γ⁻¹ * ((3 + 4 * r) * Γ / (4 * p * (3 + 2 * r)) * S -
        r * (1 + r) / (p * (3 + 2 * r)) * vL))) +
      Γ * ((1 / 4 : ℝ) * (-(1 / 4 : ℝ) * (p54⁻¹ * (-2 * Γ / (3 + 2 * r) * S +
        (1 + 2 * r) / (3 + 2 * r) * vL)))) =
      (5 + 6 * r) * Γ / (16 * p54 * Γ * (3 + 2 * r)) * S +
        -(16 * p54 * Γ * (3 + 2 * r))⁻¹ * (Γ ^ 2 * (1 + 6 * r)) * vL := by
  have hΓ3 : Γ ^ 3 = Γ * (1 + r) := by linear_combination Γ * hΓsq
  field_simp [hp, hp54, hΓ]; ring_nf; simp only [hΓsq, hΓ3]; ring

/-! ### 1. Entropy Hessian, Strict Convexity/Concavity, and Appendix A Errata -/

section EntropyHessian

/-- Corrected Hessian matrix `D²_w (-η)` in primitive variables `(p, u)`:
spatial block `((3 + 2‖u‖²) δ_{ij} + (7 + 6‖u‖²) u_i u_j)`, mixed border
`-(5 + 6‖u‖²) Γ(u) u_i`, and energy entry `Γ(u)² (1 + 6‖u‖²)`, divided by
`16 p^(5/4) Γ(u) (3 + 2‖u‖²)`. -/
noncomputable def mathEntropyHessianMatrixPrim {d : ℕ} (p : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  (16 * p ^ (5 / 4 : ℝ) * lorentzFactor u * (3 + 2 * ‖u‖ ^ 2))⁻¹ •
    Matrix.of fun i j : Fin (d + 1) ↦
      Fin.lastCases (Fin.lastCases ((lorentzFactor u) ^ 2 * (1 + 6 * ‖u‖ ^ 2))
          (fun b ↦ -(u b * (5 + 6 * ‖u‖ ^ 2) * lorentzFactor u)) j)
        (fun a ↦ Fin.lastCases (-(u a * (5 + 6 * ‖u‖ ^ 2) * lorentzFactor u))
          (fun b ↦ (if a = b then 3 + 2 * ‖u‖ ^ 2 else 0) + u a * u b * (7 + 6 * ‖u‖ ^ 2)) j) i

theorem mathEntropyHessianMatrixPrim_apply {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (i j : Fin (d + 1)) : mathEntropyHessianMatrixPrim p u i j =
      (16 * p ^ (5 / 4 : ℝ) * lorentzFactor u * (3 + 2 * ‖u‖ ^ 2))⁻¹ *
        Fin.lastCases (Fin.lastCases ((lorentzFactor u) ^ 2 * (1 + 6 * ‖u‖ ^ 2))
            (fun b ↦ -(u b * (5 + 6 * ‖u‖ ^ 2) * lorentzFactor u)) j)
          (fun a ↦ Fin.lastCases (-(u a * (5 + 6 * ‖u‖ ^ 2) * lorentzFactor u))
            (fun b ↦ (if a = b then 3 + 2 * ‖u‖ ^ 2 else 0) + u a * u b * (7 + 6 * ‖u‖ ^ 2)) j)
          i := rfl

/-- Corrected Hessian matrix `D²_w (-η)(w)` in conservative coordinates. -/
noncomputable def mathEntropyHessianMatrix {d : ℕ} (w : Fin (d + 1) → ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  mathEntropyHessianMatrixPrim (consPressure w) (consVelocity w)
theorem mathEntropyHessianMatrix_def {d : ℕ} : (mathEntropyHessianMatrix (d := d)) =
    fun w ↦ mathEntropyHessianMatrixPrim (consPressure w) (consVelocity w) := rfl
theorem mathEntropyHessianMatrix_apply {d : ℕ} (w : Fin (d + 1) → ℝ) (i j : Fin (d + 1)) :
    mathEntropyHessianMatrix w i j =
      mathEntropyHessianMatrixPrim (consPressure w) (consVelocity w) i j := rfl

/-- Symmetry of `mathEntropyHessianMatrixPrim`. -/
theorem mathEntropyHessianMatrixPrim_isSymm {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    (mathEntropyHessianMatrixPrim p u).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, mathEntropyHessianMatrixPrim_apply]; congr 1
  refine Fin.lastCases ?_ (fun a ↦ ?_) i <;> refine Fin.lastCases ?_ (fun b ↦ ?_) j <;>
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
  · by_cases hab : a = b; · subst hab; simp
    · simp only [hab, Ne.symm hab, ↓reduceIte, zero_add]; ring

/-- Symmetry of `mathEntropyHessianMatrix`. -/
theorem mathEntropyHessianMatrix_isSymm {d : ℕ} (w : Fin (d + 1) → ℝ) :
    (mathEntropyHessianMatrix w).IsSymm := mathEntropyHessianMatrixPrim_isSymm _ _

private lemma hasFDerivAt_physEntropyVars_castSucc {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (a : Fin d) :
    HasFDerivAt (fun w' ↦ physEntropyVars w' a.castSucc)
      (∑ j : Fin (d + 1), -(mathEntropyHessianMatrix w a.castSucc j) • coordProj d j) w := by
  have hp := consPressure_pos_of_mem hw; have hΓ := lorentzFactor_pos (consVelocity w)
  have hD : 3 + 2 * ‖consVelocity w‖ ^ 2 ≠ 0 := by positivity
  have hp54 : consPressure w ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have hcongr : (fun w' ↦ physEntropyVars w' a.castSucc) =ᶠ[𝓝 w]
      (fun w' ↦ -(1 / 4 : ℝ) * (consPressure w') ^ (-(1 / 4 : ℝ))) *
        (fun w' ↦ consVelocity w' a) :=
    Filter.eventually_of_mem ((isOpen_consAdmissibleSet d).mem_nhds hw) fun w' hw' ↦ by
      change physEntropyVars w' a.castSucc =
        -(1 / 4 : ℝ) * (consPressure w') ^ (-(1 / 4 : ℝ)) * consVelocity w' a
      rw [physEntropyVars_apply, physEntropyVarsPrim_castSucc_eq (consPressure_pos_of_mem hw')]
  have hprod := (((hasFDerivAt_consPressure_rpow hw (-(1 / 4 : ℝ))).const_mul (-(1 / 4 : ℝ))).mul
    (hasFDerivAt_consVelocity_coord hw a)).congr_of_eventuallyEq hcongr
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [Fin.sum_univ_castSucc, add_apply, smul_apply, sum_apply, coordProj,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Fin.lastCases_castSucc, Fin.lastCases_last,
    mathEntropyHessianMatrix_apply, mathEntropyHessianMatrixPrim_apply]
  rw [fderiv_consVelocity_coord_prim hw a v, fderiv_consPressure_apply_prim hw v,
    show -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) by norm_num,
    rpow_neg_quarter_eq_mul_neg_five_quarters hp, Real.rpow_neg hp.le (5 / 4 : ℝ),
    sum_consPressure_spatial]
  have hsum : (∑ b : Fin d, -((16 * consPressure w ^ (5 / 4 : ℝ) * lorentzFactor (consVelocity w) *
      (3 + 2 * ‖consVelocity w‖ ^ 2))⁻¹ * ((if a = b then 3 + 2 * ‖consVelocity w‖ ^ 2 else 0) +
        consVelocity w a * consVelocity w b * (7 + 6 * ‖consVelocity w‖ ^ 2))) * v b.castSucc) =
      ∑ b : Fin d, ((if a = b then -(16 * consPressure w ^ (5 / 4 : ℝ) *
        lorentzFactor (consVelocity w) * (3 + 2 * ‖consVelocity w‖ ^ 2))⁻¹ *
          (3 + 2 * ‖consVelocity w‖ ^ 2) else 0) + (-(16 * consPressure w ^ (5 / 4 : ℝ) *
        lorentzFactor (consVelocity w) * (3 + 2 * ‖consVelocity w‖ ^ 2))⁻¹ *
        consVelocity w a * (7 + 6 * ‖consVelocity w‖ ^ 2)) * consVelocity w b) * v b.castSucc :=
    Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
  rw [hsum, sum_ite_eq_add_mul]
  have halg := alg_physEntropyVars_castSucc (p := consPressure w)
    (p54 := consPressure w ^ (5 / 4 : ℝ)) (Γ := lorentzFactor (consVelocity w))
    (r := ‖consVelocity w‖ ^ 2) (ua := consVelocity w a)
    (S := ∑ b : Fin d, consVelocity w b * v b.castSucc) (va := v a.castSucc) (vL := v (Fin.last d))
    hp.ne' hp54 hΓ.ne' hD (lorentzFactor_sq (consVelocity w))
  linear_combination halg

private lemma sum_u_mul_fderiv_consVelocity {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (v : Fin (d + 1) → ℝ) :
    (∑ a : Fin d, consVelocity w a *
      ((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) a).comp (consVelocityFDeriv w) v)) =
      ((3 + 4 * ‖consVelocity w‖ ^ 2) * lorentzFactor (consVelocity w) /
        (4 * consPressure w * (3 + 2 * ‖consVelocity w‖ ^ 2))) *
        (∑ b : Fin d, consVelocity w b * v b.castSucc) -
      (‖consVelocity w‖ ^ 2 * (1 + ‖consVelocity w‖ ^ 2) /
        (consPressure w * (3 + 2 * ‖consVelocity w‖ ^ 2))) * v (Fin.last d) := by
  have hp := consPressure_pos_of_mem hw
  have hΓ := lorentzFactor_pos (consVelocity w)
  have hD : 3 + 2 * ‖consVelocity w‖ ^ 2 ≠ 0 := by positivity
  simp_rw [fderiv_consVelocity_coord_prim hw]
  have hterm : ∀ a : Fin d, consVelocity w a *
      ((4 * consPressure w * lorentzFactor (consVelocity w))⁻¹ * v a.castSucc +
        consVelocity w a * (5 + 4 * ‖consVelocity w‖ ^ 2) /
          (4 * consPressure w * lorentzFactor (consVelocity w) *
            (3 + 2 * ‖consVelocity w‖ ^ 2)) * (∑ b : Fin d, consVelocity w b * v b.castSucc) -
        consVelocity w a * (1 + ‖consVelocity w‖ ^ 2) /
          (consPressure w * (3 + 2 * ‖consVelocity w‖ ^ 2)) * v (Fin.last d)) =
      (4 * consPressure w * lorentzFactor (consVelocity w))⁻¹ * (consVelocity w a * v a.castSucc) +
      ((5 + 4 * ‖consVelocity w‖ ^ 2) / (4 * consPressure w * lorentzFactor (consVelocity w) *
        (3 + 2 * ‖consVelocity w‖ ^ 2)) * (∑ b : Fin d, consVelocity w b * v b.castSucc)) *
        (consVelocity w a) ^ 2 -
      ((1 + ‖consVelocity w‖ ^ 2) / (consPressure w * (3 + 2 * ‖consVelocity w‖ ^ 2)) *
        v (Fin.last d)) * (consVelocity w a) ^ 2 := fun a ↦ by ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← EuclideanSpace.real_norm_sq_eq]
  have hΓsq := lorentzFactor_sq (consVelocity w)
  set S := ∑ b : Fin d, consVelocity w b * v b.castSucc
  field_simp [hp.ne', hΓ.ne', hD]; ring_nf; simp only [hΓsq]; ring

private lemma hasFDerivAt_physEntropyVars_last {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    HasFDerivAt (fun w' ↦ physEntropyVars w' (Fin.last d))
      (∑ j : Fin (d + 1), -(mathEntropyHessianMatrix w (Fin.last d) j) • coordProj d j) w := by
  have hp := consPressure_pos_of_mem hw
  have hΓ := lorentzFactor_pos (consVelocity w)
  have hp54 : consPressure w ^ (5 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hp _).ne'
  have hcongr : (fun w' ↦ physEntropyVars w' (Fin.last d)) =ᶠ[𝓝 w]
      (fun w' ↦ (1 / 4 : ℝ) * (consPressure w') ^ (-(1 / 4 : ℝ))) *
        (lorentzFactor ∘ consVelocity) :=
    Filter.eventually_of_mem ((isOpen_consAdmissibleSet d).mem_nhds hw) fun w' hw' ↦ by
      change physEntropyVars w' (Fin.last d) =
        (1 / 4 : ℝ) * (consPressure w') ^ (-(1 / 4 : ℝ)) * lorentzFactor (consVelocity w')
      rw [physEntropyVars_apply, physEntropyVarsPrim_last_eq (consPressure_pos_of_mem hw')]
  have hΓ_w := ((hasFDerivAt_lorentzFactor_space (consVelocity w)).comp w
    (hasFDerivAt_consVelocity hw))
  have hprod := (((hasFDerivAt_consPressure_rpow hw (-(1 / 4 : ℝ))).const_mul (1 / 4 : ℝ)).mul
    hΓ_w).congr_of_eventuallyEq hcongr
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hΓv : (((lorentzFactor (consVelocity w))⁻¹ • innerSL ℝ (consVelocity w)).comp
      (consVelocityFDeriv w)) v =
      (lorentzFactor (consVelocity w))⁻¹ * ∑ a : Fin d, consVelocity w a *
        ((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) a).comp (consVelocityFDeriv w) v) := by
    rw [ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  simp only [Fin.sum_univ_castSucc, add_apply, smul_apply, sum_apply, coordProj,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Fin.lastCases_castSucc, Fin.lastCases_last,
    mathEntropyHessianMatrix_apply, mathEntropyHessianMatrixPrim_apply, Function.comp_apply]
  rw [hΓv, sum_u_mul_fderiv_consVelocity hw v, fderiv_consPressure_apply_prim hw v,
    show -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) by norm_num,
    rpow_neg_quarter_eq_mul_neg_five_quarters hp, Real.rpow_neg hp.le (5 / 4 : ℝ),
    sum_consPressure_spatial]
  have hsum : (∑ b : Fin d, -((16 * consPressure w ^ (5 / 4 : ℝ) * lorentzFactor (consVelocity w) *
      (3 + 2 * ‖consVelocity w‖ ^ 2))⁻¹ *
      -(consVelocity w b * (5 + 6 * ‖consVelocity w‖ ^ 2) * lorentzFactor (consVelocity w))) *
      v b.castSucc) = ((5 + 6 * ‖consVelocity w‖ ^ 2) * lorentzFactor (consVelocity w) /
        (16 * consPressure w ^ (5 / 4 : ℝ) * lorentzFactor (consVelocity w) *
          (3 + 2 * ‖consVelocity w‖ ^ 2))) * ∑ b : Fin d, consVelocity w b * v b.castSucc := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsum]
  have halg := alg_physEntropyVars_last (p := consPressure w) (p54 := consPressure w ^ (5 / 4 : ℝ))
    (Γ := lorentzFactor (consVelocity w)) (r := ‖consVelocity w‖ ^ 2)
    (S := ∑ b : Fin d, consVelocity w b * v b.castSucc) (vL := v (Fin.last d))
    hp.ne' hp54 hΓ.ne' (lorentzFactor_sq (consVelocity w))
  linear_combination halg

/-- Fréchet differentiability of the physical entropy variables `h = physEntropyVars` on
`consAdmissibleSet d` with Jacobian `-mathEntropyHessianMatrix w`. -/
theorem hasFDerivAt_physEntropyVars {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    HasFDerivAt (physEntropyVars (d := d))
      (-mathEntropyHessianMatrix w).mulVecLin.toContinuousLinearMap w := by
  have hpi : HasFDerivAt (physEntropyVars (d := d))
      (ContinuousLinearMap.pi fun i ↦
        ∑ j : Fin (d + 1), -(mathEntropyHessianMatrix w i j) • coordProj d j) w :=
    hasFDerivAt_pi.mpr fun i ↦ Fin.lastCases (hasFDerivAt_physEntropyVars_last hw)
      (hasFDerivAt_physEntropyVars_castSucc hw) i
  refine hpi.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  ext i; simp [Matrix.mulVec, dotProduct, coordProj]

/-- Fréchet differentiability of the mathematical entropy variables `h̃ = mathEntropyVars` on
`consAdmissibleSet d` with Jacobian `mathEntropyHessianMatrix w`. -/
theorem hasFDerivAt_mathEntropyVars {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) :
    HasFDerivAt (mathEntropyVars (d := d))
      (mathEntropyHessianMatrix w).mulVecLin.toContinuousLinearMap w := by
  refine ((hasFDerivAt_physEntropyVars hw).neg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w' ↦ (mathEntropyVars_apply w').symm)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  ext i; simp [Matrix.mulVec, dotProduct]

/-- Formula for `fderiv ℝ mathEntropyVars w v` on `consAdmissibleSet d`. -/
theorem fderiv_mathEntropyVars_eq {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (v : Fin (d + 1) → ℝ) :
    fderiv ℝ (mathEntropyVars (d := d)) w v = mathEntropyHessianMatrix w *ᵥ v := by
  rw [(hasFDerivAt_mathEntropyVars hw).fderiv]; rfl

/-- Smoothness (`C^n` for all `n : WithTop ℕ∞`) of `consPressure` on `consAdmissibleSet d`. -/
theorem contDiffOn_consPressure {d : ℕ} {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (consPressure (d := d)) (consAdmissibleSet d) := by
  have hE : ContDiff ℝ n (energyComp (d := d)) := (coordProj d (Fin.last d)).contDiff
  have hD : ContDiff ℝ n (consDiscriminant (d := d)) := by
    have heq : (consDiscriminant (d := d)) = fun w ↦
        4 * (energyComp w) ^ 2 - 3 * ∑ j : Fin d, (w j.castSucc) ^ 2 := by
      ext w; rw [consDiscriminant_apply, norm_sq_momentumVec]
    rw [heq]
    exact (contDiff_const.mul (hE.pow 2)).sub (contDiff_const.mul (ContDiff.sum fun j _ ↦
      (coordProj d j.castSucc).contDiff.pow 2))
  have heq : (consPressure (d := d)) =
      fun w ↦ (1 / 3 : ℝ) * (-energyComp w + Real.sqrt (consDiscriminant w)) :=
    consPressure_def
  rw [heq]
  exact contDiffOn_const.mul (hE.neg.contDiffOn.add
    (hD.contDiffOn.sqrt fun _ hw ↦ (consDiscriminant_pos_of_mem hw).ne'))

/-- Smoothness (`C²`) of `physEntropy` on `consAdmissibleSet d`. -/
theorem contDiffOn_physEntropy {d : ℕ} :
    ContDiffOn ℝ 2 (physEntropy (d := d)) (consAdmissibleSet d) := by
  have hE : ContDiff ℝ 2 (energyComp (d := d)) := (coordProj d (Fin.last d)).contDiff
  have hp : ContDiffOn ℝ 2 (consPressure (d := d)) (consAdmissibleSet d) := contDiffOn_consPressure
  exact (((hp.rpow_const_of_ne fun _ hw ↦ (consPressure_pos_of_mem hw).ne').mul
    ((hE.contDiffOn.add hp).sqrt fun _ hw ↦
      (energyComp_add_consPressure_pos_of_mem hw).ne')).div_const 2).congr
    fun _ hw ↦ physEntropy_eq_sqrt hw

/-- Smoothness (`C²`) of `mathEntropy` on `consAdmissibleSet d`. -/
theorem contDiffOn_mathEntropy {d : ℕ} :
    ContDiffOn ℝ 2 (mathEntropy (d := d)) (consAdmissibleSet d) := by
  have heq : (mathEntropy (d := d)) = fun w ↦ -physEntropy w := mathEntropy_def
  rw [heq]; exact contDiffOn_physEntropy.neg

/-- Exact Hessian bilinear form identity on `consAdmissibleSet d`:
`fderiv ℝ (fderiv ℝ mathEntropy) w v₁ v₂ = v₁ ⬝ᵥ (mathEntropyHessianMatrix w *ᵥ v₂)`. -/
theorem fderiv_fderiv_mathEntropy_eq {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) (v₁ v₂ : Fin (d + 1) → ℝ) :
    fderiv ℝ (fderiv ℝ (mathEntropy (d := d))) w v₁ v₂ =
      v₁ ⬝ᵥ (mathEntropyHessianMatrix w *ᵥ v₂) := by
  have hev : fderiv ℝ (mathEntropy (d := d)) =ᶠ[𝓝 w]
      fun w' ↦ ∑ i : Fin (d + 1), mathEntropyVars w' i • coordProj d i :=
    Filter.eventually_of_mem ((isOpen_consAdmissibleSet d).mem_nhds hw) fun w' hw' ↦
      ContinuousLinearMap.ext fun v ↦ by rw [fderiv_mathEntropy hw' v]; simp [dotProduct, coordProj]
  have hsum : HasFDerivAt (fun w' ↦ ∑ i : Fin (d + 1), mathEntropyVars w' i • coordProj d i)
      (∑ i : Fin (d + 1),
        ((coordProj d i).comp
          (mathEntropyHessianMatrix w).mulVecLin.toContinuousLinearMap).smulRight
          (coordProj d i)) w :=
    HasFDerivAt.fun_sum fun i _ ↦
      ((coordProj d i).hasFDerivAt.comp w (hasFDerivAt_mathEntropyVars hw)).smul_const
        (coordProj d i)
  rw [(hsum.congr_of_eventuallyEq hev).fderiv]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    coordProj, ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply]
  have hsymm : v₁ ⬝ᵥ (mathEntropyHessianMatrix w *ᵥ v₂) =
      v₂ ⬝ᵥ (mathEntropyHessianMatrix w *ᵥ v₁) :=
    calc v₁ ⬝ᵥ (mathEntropyHessianMatrix w *ᵥ v₂)
        = (v₁ ᵥ* mathEntropyHessianMatrix w) ⬝ᵥ v₂ := Matrix.dotProduct_mulVec _ _ _
      _ = v₂ ⬝ᵥ (v₁ ᵥ* mathEntropyHessianMatrix w) := dotProduct_comm _ _
      _ = v₂ ⬝ᵥ (v₁ ᵥ* (mathEntropyHessianMatrix w)ᵀ) := by
          rw [(mathEntropyHessianMatrix_isSymm w).eq]
      _ = v₂ ⬝ᵥ (mathEntropyHessianMatrix w *ᵥ v₁) := by rw [Matrix.vecMul_transpose]
  rw [hsymm, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma schur_sos_identity {d : ℕ} {p : ℝ} (hp : 0 < p) (u : EuclideanSpace ℝ (Fin d))
    (v : Fin (d + 1) → ℝ) :
    (1 + 6 * ‖u‖ ^ 2) * ((16 * p ^ (5 / 4 : ℝ) * lorentzFactor u * (3 + 2 * ‖u‖ ^ 2)) *
        (v ⬝ᵥ (mathEntropyHessianMatrixPrim p u *ᵥ v))) =
      (3 + 2 * ‖u‖ ^ 2) * ‖momentumVec v‖ ^ 2 +
        6 * (3 + 2 * ‖u‖ ^ 2) * (‖u‖ ^ 2 * ‖momentumVec v‖ ^ 2 - (inner ℝ u (momentumVec v)) ^ 2) +
        (lorentzFactor u * (1 + 6 * ‖u‖ ^ 2) * v (Fin.last d) -
          (5 + 6 * ‖u‖ ^ 2) * inner ℝ u (momentumVec v)) ^ 2 := by
  have hΓ := lorentzFactor_pos u
  have huv : inner ℝ u (momentumVec v) = ∑ j : Fin d, u j * v j.castSucc := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, momentumVec_apply, mul_comm]
  have hvnorm : ‖momentumVec v‖ ^ 2 = ∑ j : Fin d, (v j.castSucc) ^ 2 := norm_sq_momentumVec v
  let c := (16 * p ^ (5 / 4 : ℝ) * lorentzFactor u * (3 + 2 * ‖u‖ ^ 2))
  have hc_inv : c * c⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hcancel : ∀ x y : ℝ, c * (c⁻¹ * x * y) = x * y := fun x y ↦ by
    rw [← mul_assoc, ← mul_assoc, hc_inv, one_mul]
  have hmulVec : ∀ i : Fin (d + 1), c * (mathEntropyHessianMatrixPrim p u *ᵥ v) i =
      Fin.lastCases
        (-(5 + 6 * ‖u‖ ^ 2) * lorentzFactor u * inner ℝ u (momentumVec v) +
          lorentzFactor u ^ 2 * (1 + 6 * ‖u‖ ^ 2) * v (Fin.last d))
        (fun a ↦ (3 + 2 * ‖u‖ ^ 2) * v a.castSucc + (7 + 6 * ‖u‖ ^ 2) * u a *
          inner ℝ u (momentumVec v) - u a * (5 + 6 * ‖u‖ ^ 2) * lorentzFactor u * v (Fin.last d))
        i := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, mathEntropyHessianMatrixPrim_apply]; rw [Finset.mul_sum]
    have hsum_c : (∑ x : Fin (d + 1), c * ((16 * p ^ (5 / 4 : ℝ) * lorentzFactor u *
        (3 + 2 * ‖u‖ ^ 2))⁻¹ * Fin.lastCases
          (Fin.lastCases ((lorentzFactor u) ^ 2 * (1 + 6 * ‖u‖ ^ 2))
            (fun b ↦ -(u b * (5 + 6 * ‖u‖ ^ 2) * lorentzFactor u)) x)
          (fun a ↦ Fin.lastCases (-(u a * (5 + 6 * ‖u‖ ^ 2) * lorentzFactor u))
            (fun b ↦ (if a = b then 3 + 2 * ‖u‖ ^ 2 else 0) +
              u a * u b * (7 + 6 * ‖u‖ ^ 2)) x) i * v x)) =
        ∑ x : Fin (d + 1), Fin.lastCases
          (Fin.lastCases ((lorentzFactor u) ^ 2 * (1 + 6 * ‖u‖ ^ 2))
            (fun b ↦ -(u b * (5 + 6 * ‖u‖ ^ 2) * lorentzFactor u)) x)
          (fun a ↦ Fin.lastCases (-(u a * (5 + 6 * ‖u‖ ^ 2) * lorentzFactor u))
            (fun b ↦ (if a = b then 3 + 2 * ‖u‖ ^ 2 else 0) +
              u a * u b * (7 + 6 * ‖u‖ ^ 2)) x) i * v x :=
      Finset.sum_congr rfl fun x _ ↦ hcancel _ _
    rw [hsum_c]; refine Fin.lastCases ?_ (fun a ↦ ?_) i
    · simp only [Fin.lastCases_last, Fin.sum_univ_castSucc, Fin.lastCases_castSucc]
      rw [huv, Finset.mul_sum, show (∑ j : Fin d, -(u j * (5 + 6 * ‖u‖ ^ 2) *
          lorentzFactor u) * v j.castSucc) = ∑ j : Fin d, -(5 + 6 * ‖u‖ ^ 2) *
          lorentzFactor u * (u j * v j.castSucc) from Finset.sum_congr rfl fun j _ ↦ by ring]
    · simp only [Fin.lastCases_castSucc, Fin.sum_univ_castSucc, Fin.lastCases_last]
      rw [show (∑ b : Fin d, ((if a = b then 3 + 2 * ‖u‖ ^ 2 else 0) +
          u a * u b * (7 + 6 * ‖u‖ ^ 2)) * v b.castSucc) = ∑ b : Fin d,
          ((if a = b then 3 + 2 * ‖u‖ ^ 2 else 0) + ((7 + 6 * ‖u‖ ^ 2) * u a) * u b) *
          v b.castSucc from Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring]
      rw [sum_ite_eq_add_mul, ← huv]; ring
  rw [dotProduct, Finset.mul_sum]
  have hprod_c : (∑ i : Fin (d + 1), c * (v i * (mathEntropyHessianMatrixPrim p u *ᵥ v) i)) =
      ∑ i : Fin (d + 1), v i * (c * (mathEntropyHessianMatrixPrim p u *ᵥ v) i) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hprod_c]; simp_rw [hmulVec]; rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [show (∑ a : Fin d, v a.castSucc * ((3 + 2 * ‖u‖ ^ 2) * v a.castSucc +
      (7 + 6 * ‖u‖ ^ 2) * u a * inner ℝ u (momentumVec v) -
      u a * (5 + 6 * ‖u‖ ^ 2) * lorentzFactor u * v (Fin.last d))) =
      ∑ a : Fin d, ((3 + 2 * ‖u‖ ^ 2) * (v a.castSucc) ^ 2 +
        ((7 + 6 * ‖u‖ ^ 2) * inner ℝ u (momentumVec v) -
          (5 + 6 * ‖u‖ ^ 2) * lorentzFactor u * v (Fin.last d)) * (u a * v a.castSucc)) from
    Finset.sum_congr rfl fun a _ ↦ by ring]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hvnorm, ← huv]; ring

private lemma dotProduct_mulVec_mathEntropyHessianMatrixPrim_pos {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) {v : Fin (d + 1) → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (mathEntropyHessianMatrixPrim p u *ᵥ v) := by
  have hΓ := lorentzFactor_pos u
  have h16 : 0 < 1 + 6 * ‖u‖ ^ 2 := by positivity
  have hc : 0 < 16 * p ^ (5 / 4 : ℝ) * lorentzFactor u * (3 + 2 * ‖u‖ ^ 2) := by positivity
  have hcs : 0 ≤ ‖u‖ ^ 2 * ‖momentumVec v‖ ^ 2 - (inner ℝ u (momentumVec v)) ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u (momentumVec v)) 2
    rw [sq_abs, mul_pow] at hsq; linarith
  have hterm2 : 0 ≤ 6 * (3 + 2 * ‖u‖ ^ 2) *
      (‖u‖ ^ 2 * ‖momentumVec v‖ ^ 2 - (inner ℝ u (momentumVec v)) ^ 2) :=
    mul_nonneg (by positivity) hcs
  have hrhs : 0 < (3 + 2 * ‖u‖ ^ 2) * ‖momentumVec v‖ ^ 2 +
      6 * (3 + 2 * ‖u‖ ^ 2) * (‖u‖ ^ 2 * ‖momentumVec v‖ ^ 2 - (inner ℝ u (momentumVec v)) ^ 2) +
      (lorentzFactor u * (1 + 6 * ‖u‖ ^ 2) * v (Fin.last d) -
        (5 + 6 * ‖u‖ ^ 2) * inner ℝ u (momentumVec v)) ^ 2 := by
    by_cases hvm : momentumVec v = 0
    · have hvlast : v (Fin.last d) ≠ 0 := fun hlast ↦ hv <| by
        ext i; refine Fin.lastCases hlast (fun j ↦ ?_) i
        simpa [momentumVec_apply] using congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) hvm
      have hterm1 : 0 ≤ (3 + 2 * ‖u‖ ^ 2) * ‖momentumVec v‖ ^ 2 := by positivity
      have hterm3 : 0 < (lorentzFactor u * (1 + 6 * ‖u‖ ^ 2) * v (Fin.last d) -
          (5 + 6 * ‖u‖ ^ 2) * inner ℝ u (momentumVec v)) ^ 2 := by
        rw [hvm, inner_zero_right, mul_zero, sub_zero]
        exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hΓ.ne' h16.ne') hvlast)
      linarith
    · have hterm1 : 0 < (3 + 2 * ‖u‖ ^ 2) * ‖momentumVec v‖ ^ 2 :=
        mul_pos (by positivity) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hvm))
      have hterm3 : 0 ≤ (lorentzFactor u * (1 + 6 * ‖u‖ ^ 2) * v (Fin.last d) -
          (5 + 6 * ‖u‖ ^ 2) * inner ℝ u (momentumVec v)) ^ 2 := sq_nonneg _
      linarith
  rw [← schur_sos_identity hp u v] at hrhs
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hrhs h16.le) hc.le

/-- Positive definiteness of `mathEntropyHessianMatrixPrim p u` for `0 < p`. -/
theorem mathEntropyHessianMatrixPrim_posDef {d : ℕ} {p : ℝ} (hp : 0 < p)
    (u : EuclideanSpace ℝ (Fin d)) : (mathEntropyHessianMatrixPrim p u).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simpa [Matrix.isHermitian_iff_isSymm] using mathEntropyHessianMatrixPrim_isSymm p u)
    (fun _ hv ↦ by simpa using dotProduct_mulVec_mathEntropyHessianMatrixPrim_pos hp u hv)

/-- Strict positive-definiteness of the Hessian of `mathEntropy` on `consAdmissibleSet d`. -/
theorem fderiv_fderiv_mathEntropy_pos {d : ℕ} {w : Fin (d + 1) → ℝ}
    (hw : w ∈ consAdmissibleSet d) {v : Fin (d + 1) → ℝ} (hv : v ≠ 0) :
    0 < fderiv ℝ (fderiv ℝ (mathEntropy (d := d))) w v v := by
  rw [fderiv_fderiv_mathEntropy_eq hw v v, mathEntropyHessianMatrix_def]
  exact dotProduct_mulVec_mathEntropyHessianMatrixPrim_pos (consPressure_pos_of_mem hw)
    (consVelocity w) hv

/-- Strict convexity of `mathEntropy` on `consAdmissibleSet d`. -/
theorem strictConvexOn_mathEntropy {d : ℕ} :
    StrictConvexOn ℝ (consAdmissibleSet d) (mathEntropy (d := d)) :=
  Convex.strictConvexOn_of_hessian_pos (isOpen_consAdmissibleSet d) (convex_consAdmissibleSet d)
    contDiffOn_mathEntropy (fun _ hw _ hv ↦ fderiv_fderiv_mathEntropy_pos hw hv)

/-- Strict concavity of the physical entropy `physEntropy` on `consAdmissibleSet d`. -/
theorem strictConcaveOn_physEntropy {d : ℕ} :
    StrictConcaveOn ℝ (consAdmissibleSet d) (physEntropy (d := d)) := by
  have heq : (physEntropy (d := d)) = -mathEntropy := by
    ext w; rw [Pi.neg_apply, mathEntropy_apply, neg_neg]
  rw [heq]; exact strictConvexOn_mathEntropy.neg

/-! #### Appendix A Hessian Discrepancy Witnesses (`d = 2`, `p = 1`, `u = (2, 0)`) -/

/-- Matrix `A₁` as stated in Appendix A (`lines 1844–1849`) of `arXiv:2508.21427`. -/
noncomputable def paperA1Matrix {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j : Fin (d + 1) ↦
    Fin.lastCases (0 : ℝ)
      (fun a ↦ Fin.lastCases (0 : ℝ) (fun b ↦ if a = b then 3 + 2 * ‖u‖ ^ 2 else 0) j) i

/-- Matrix `A₂` as stated in Appendix A (`lines 1851–1858`) of `arXiv:2508.21427`. -/
noncomputable def paperA2Matrix {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j : Fin (d + 1) ↦
    Fin.lastCases (0 : ℝ)
      (fun a ↦ Fin.lastCases (0 : ℝ) (fun b ↦ (4 + 3 * ‖u‖ ^ 2) * (u a * u b)) j) i

/-- Matrix `A₃` as stated in Appendix A (`lines 1861–1867`) of `arXiv:2508.21427`. -/
noncomputable def paperA3Matrix {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j : Fin (d + 1) ↦
    Fin.lastCases
      (Fin.lastCases ((1 + ‖u‖ ^ 2) * (1 + 6 * ‖u‖ ^ 2))
        (fun b ↦ u b * (5 + 6 * ‖u‖ ^ 2) * lorentzFactor u) j)
      (fun a ↦ Fin.lastCases (u a * (5 + 6 * ‖u‖ ^ 2) * lorentzFactor u) (fun _ ↦ 0) j) i

/-- Matrix `D²(-η)` as stated in Appendix A (`line 1836`) of `arXiv:2508.21427`. -/
noncomputable def paperHessianNegEntropyMatrix {d : ℕ} (p : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  (16 * p ^ (5 / 4 : ℝ) * lorentzFactor u * (3 + 2 * ‖u‖ ^ 2))⁻¹ •
    (paperA1Matrix u + paperA2Matrix u + paperA3Matrix u)

private lemma witness_u2_norm_sq :
    ‖(WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num

private lemma witness_u2_lorentzFactor :
    lorentzFactor (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2)) = Real.sqrt 5 := by
  rw [lorentzFactor_apply, witness_u2_norm_sq]; norm_num

private lemma sum_fin3_castSucc (f : Fin (2 + 1) → ℝ) :
    (∑ i : Fin (2 + 1), f i) =
      f (0 : Fin 2).castSucc + f (1 : Fin 2).castSucc + f (Fin.last 2) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_two]

/-- Counterexample to the Appendix A claim (`line 1875`) that `(v₁, …, v_d, 0)^T ∈ ker(A₃)`:
for `d = 2`, `u = (2, 0)`, the vector `(1, 0, 0)` is not in `ker(A₃)`. -/
theorem not_paperA3_mulVec_zero_mem :
    (![1, 0, 0] : Fin 3 → ℝ) ∉
      LinearMap.ker (paperA3Matrix (WithLp.toLp 2 ![2, 0])).mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; intro hzero
  have h2 := congrFun hzero 2
  change (paperA3Matrix (WithLp.toLp 2 ![2, 0]) *ᵥ ![1, 0, 0]) (Fin.last 2) = 0 at h2
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at h2
  simp only [paperA3Matrix, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
    Fin.sum_univ_two] at h2
  rw [witness_u2_norm_sq, witness_u2_lorentzFactor] at h2; norm_num at h2

/-- Counterexample showing `A₁ + A₂ + A₃` and `paperHessianNegEntropyMatrix` fail positive
semidefiniteness on a genuine admissible `2`-dimensional state (`p = 1`, `u = (2, 0)`,
`v = (-1, 0, 1)`). -/
theorem paperHessianNegEntropy_not_posSemidef :
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let v₀ : Fin 3 → ℝ := ![-1, 0, 1]
    ValidSpaceDim 2 ∧
      primToCons 1 u₀ ∈ consAdmissibleSet 2 ∧
      v₀ ⬝ᵥ ((paperA1Matrix u₀ + paperA2Matrix u₀ + paperA3Matrix u₀) *ᵥ v₀) < 0 ∧
      ¬ (paperHessianNegEntropyMatrix 1 u₀).PosSemidef := by
  intro u₀ v₀
  have hu0 : u₀ 0 = 2 := rfl; have hu1 : u₀ 1 = 0 := rfl
  have hv0 : v₀ (0 : Fin 2).castSucc = -1 := rfl
  have hv1 : v₀ (1 : Fin 2).castSucc = 0 := rfl; have hv2 : v₀ (Fin.last 2) = 1 := rfl
  have hnorm : ‖u₀‖ ^ 2 = 4 := witness_u2_norm_sq
  have hlz : lorentzFactor u₀ = Real.sqrt 5 := witness_u2_lorentzFactor
  have hquad : v₀ ⬝ᵥ ((paperA1Matrix u₀ + paperA2Matrix u₀ + paperA3Matrix u₀) *ᵥ v₀) =
      200 - 116 * Real.sqrt 5 := by
    rw [Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add]
    have h1 : v₀ ⬝ᵥ (paperA1Matrix u₀ *ᵥ v₀) = 11 := by
      rw [dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_two]
      simp only [Matrix.mulVec, dotProduct, sum_fin3_castSucc, paperA1Matrix, Matrix.of_apply,
        Fin.lastCases_castSucc, Fin.lastCases_last, hv0, hv1, hv2, hnorm]; norm_num
    have h2 : v₀ ⬝ᵥ (paperA2Matrix u₀ *ᵥ v₀) = 64 := by
      rw [dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_two]
      simp only [Matrix.mulVec, dotProduct, sum_fin3_castSucc, paperA2Matrix, Matrix.of_apply,
        Fin.lastCases_castSucc, Fin.lastCases_last, hv0, hv1, hv2, hu0, hu1, hnorm]; norm_num
    have h3 : v₀ ⬝ᵥ (paperA3Matrix u₀ *ᵥ v₀) = 125 - 116 * Real.sqrt 5 := by
      rw [dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_two]
      simp only [Matrix.mulVec, dotProduct, sum_fin3_castSucc, paperA3Matrix, Matrix.of_apply,
        Fin.lastCases_castSucc, Fin.lastCases_last, hv0, hv1, hv2, hu0, hu1, hnorm, hlz]; ring
    rw [h1, h2, h3]; ring
  have hlt : 200 < 116 * Real.sqrt 5 := by
    rw [← sq_lt_sq₀ (by norm_num) (by positivity)]
    have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hneg : v₀ ⬝ᵥ ((paperA1Matrix u₀ + paperA2Matrix u₀ + paperA3Matrix u₀) *ᵥ v₀) < 0 := by
    rw [hquad]; linarith
  refine ⟨validSpaceDim_two, primToCons_mem_consAdmissibleSet one_pos u₀, hneg, fun hpsd ↦ ?_⟩
  have hnn := hpsd.dotProduct_mulVec_nonneg v₀
  simp only [star_trivial, paperHessianNegEntropyMatrix, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul] at hnn
  have hpos_pre : 0 < (16 * (1 : ℝ) ^ (5 / 4 : ℝ) * lorentzFactor u₀ * (3 + 2 * ‖u₀‖ ^ 2))⁻¹ :=
    inv_pos.mpr (by have := lorentzFactor_pos u₀; positivity)
  linarith [mul_neg_of_pos_of_neg hpos_pre hneg]

private lemma physEntropyVars_u2_fderiv_single (k : Fin 3) :
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    fderiv ℝ (fun w ↦ physEntropyVars w 0) (primToCons 1 u₀) (Pi.single k 1) =
      -(mathEntropyHessianMatrixPrim (1 : ℝ) u₀ 0 k) := by
  intro u₀; have hw₀ := primToCons_mem_consAdmissibleSet one_pos u₀
  change fderiv ℝ (fun w ↦ physEntropyVars w (0 : Fin 2).castSucc)
      (primToCons 1 u₀) (Pi.single k 1) = _
  rw [(hasFDerivAt_physEntropyVars_castSucc hw₀ 0).fderiv]
  simp only [sum_apply, smul_apply, coordProj, ContinuousLinearMap.proj_apply, smul_eq_mul,
    mathEntropyHessianMatrix_def, consPressure_primToCons one_pos u₀,
    consVelocity_primToCons one_pos u₀]
  rw [Finset.sum_eq_single k (fun b _ hbk ↦ by simp [hbk])
    (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]; simp

/-- Discrepancy at `d = 2, p = 1, u = (2, 0)` between the actual second derivative
`∂²_{w₀} η` and the formula stated in Appendix A (`line 1825`). -/
theorem paperSecondDeriv_castSucc_ne_fderiv :
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    fderiv ℝ (fun w ↦ physEntropyVars w 0) (primToCons 1 u₀) (Pi.single 0 1) ≠
      -(((1 + u₀ 0 ^ 2) * (3 + 2 * ‖u₀‖ ^ 2) + u₀ 0 ^ 2 * (1 + ‖u₀‖ ^ 2)) /
        (16 * (1 : ℝ) ^ (5 / 4 : ℝ) * lorentzFactor u₀ * (3 + 2 * ‖u₀‖ ^ 2))) := by
  intro u₀; have h0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl; have hu0 : u₀ 0 = 2 := rfl
  rw [physEntropyVars_u2_fderiv_single 0, mathEntropyHessianMatrixPrim_apply,
    witness_u2_norm_sq, witness_u2_lorentzFactor, Real.one_rpow]
  simp only [h0, Fin.lastCases_castSucc, ↓reduceIte, hu0]
  have hs : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  intro heq; field_simp [hs] at heq; norm_num at heq

/-- Discrepancy at `d = 2, p = 1, u = (2, 0)` between the actual mixed second derivative
`∂²_{w₀ w₂} η` and the negative formula stated in Appendix A (`line 1827`). -/
theorem paperMixedDeriv_ne_fderiv :
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    fderiv ℝ (fun w ↦ physEntropyVars w 0) (primToCons 1 u₀) (Pi.single 2 1) ≠
      -(u₀ 0 * (5 + 6 * ‖u₀‖ ^ 2) / (16 * (1 : ℝ) ^ (5 / 4 : ℝ) * (3 + 2 * ‖u₀‖ ^ 2))) := by
  intro u₀; have h0 : (0 : Fin 3) = (0 : Fin 2).castSucc := rfl
  have h2 : (2 : Fin 3) = Fin.last 2 := rfl; have hu0 : u₀ 0 = 2 := rfl
  rw [physEntropyVars_u2_fderiv_single 2, mathEntropyHessianMatrixPrim_apply,
    witness_u2_norm_sq, witness_u2_lorentzFactor, Real.one_rpow]
  simp only [h0, h2, Fin.lastCases_castSucc, Fin.lastCases_last, hu0]
  have hs : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  intro heq; field_simp [hs] at heq; norm_num at heq

end EntropyHessian

end Papers.arxiv_2508_21427
