module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Guarino, Yannis Voet, Pablo
   Antolin, Annalisa Buffa, "Stabilization techniques for immersogeometric analysis of plate and
   shell problems in explicit dynamics", arXiv:2509.00522 (v1),
   https://arxiv.org/abs/2509.00522v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2509_00522.ShellReduction

import PaperLib.LinearAlgebra.Matrix.AlbertSchur
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Reissner–Mindlin Variational Problem, Thickness Integration, and Lamé Erratum

Formalizes Section 2.3 and Appendix B.2–B.5 of Guarino–Voet–Antolin–Buffa (`arXiv:2509.00522v1`):

1. **Case-1 Lamé parameter erratum (`Article.tex:1191-1194`)**: the source inserts the reduced
   plane-stress value `E ν / (1 - ν^2)` for the 3D Lamé constant `λ` before applying the
   elimination factor `2 λ μ / (λ + 2 μ)`. We prove a counterexample at `(E, ν) = (1, 1/4)`,
   formalize the sharp repair `λ_{3D} = Elasticity.lameFirstParam E ν` yielding `E ν / (1 - ν^2)`,
   and prove positive definiteness of `shellElasticityTensor` on nonzero symmetric `2 × 2` strains.
2. **Thickness integration (App. B.2–B.3)**: exact Lebesgue integration of `1, ξ₃, ξ₃^2` over
   `T = (-τ/2, τ/2)`, inertia matrix `W = diag(ρ_u I₃, ρ_θ I₃)` (with SPD and symmetric
   non-diagonal `ξ₃`-dependent `ρ` witness), rescaled stiffness tensors `E_u, E_θ`, generalized
   stresses `N, M, Q`, shear correction factor `α_s = 5/6`, and exact thickness reductions.
3. **Volume/traction reductions & weak form (Sec. 2.3, App. B.4–B.5, `ThreeDTwoD.png`)**:
   boundary decomposition `∂Ω_N = ∂Ω_N⁻ ∪ ∂Ω_N⁺ ∪ ∂Ω_N⁰`, distributed loads `f₁, f₂, h, n`,
   bilinear/linear forms `a, b, F`, and weak formulation `\eqref{eq: variational_problem}`.

## Source correspondence

* Section 2.3 (`Article.tex:286-318`, `\eqref{eq: variational_problem}`–`\eqref{eq: linear_form_F}`)
* Appendix B (`Article.tex:1072-1261`, `ThreeDTwoD.png`, `\eqref{eq: inertia_forces}`,
  `\eqref{eq: internal_forces}`, `\eqref{eq: body_forces}`, `\eqref{eq: surface_tractions}`)

## Formalization Notes

* Case-1 discrepancy in `Article.tex:1191-1194`: `λ = E ν / (1 - ν^2)` is the reduced
  plane-stress effective parameter `2 λ_{3D} μ / (λ_{3D} + 2 μ)`, not the 3D Lamé parameter
  `λ_{3D} = E ν / ((1 + ν)(1 - 2 ν))`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00522

open Elasticity Matrix MeasureTheory ParametricSurface WithLp
open scoped InnerProductSpace Matrix RealInnerProductSpace Topology

/-! ### 1. Lamé parameters, Case-1 plane-stress erratum, and elasticity SPD -/

section LameAndSPD

/-- Plane-stress effective first Lamé parameter `λ̄ = E ν / (1 - ν^2)` printed as `λ` in
`Article.tex:1193`. -/
def paperPlaneStressLambda (E nu : ℝ) : ℝ := E * nu / (1 - nu ^ 2)

/-- Effective in-plane coefficient `2 λ μ / (λ + 2 μ)` produced by eliminating `σ_{33} = 0` in
`shellElasticityTensor` (`Article.tex:316, 1210`). -/
def shellElasticityEffectiveCoeff (lam mu : ℝ) : ℝ := 2 * lam * mu / (lam + 2 * mu)

theorem paperPlaneStressLambda_def (E nu : ℝ) :
    paperPlaneStressLambda E nu = E * nu / (1 - nu ^ 2) := by rfl

theorem shellElasticityEffectiveCoeff_def (lam mu : ℝ) :
    shellElasticityEffectiveCoeff lam mu = 2 * lam * mu / (lam + 2 * mu) := by rfl

/-- **Case-1 Source Erratum (`Article.tex:1191-1194`):** substituting the printed formula
`λ = E ν / (1 - ν^2)` and `μ = E / (2 (1 + ν))` into `2 λ μ / (λ + 2 μ)` double-counts the
plane-stress reduction, yielding `E ν / (1 + ν)` instead of `E ν / (1 - ν^2)`. -/
theorem paperLameFormula_planeStress_erratum {E nu : ℝ} (hE : E ≠ 0) (hnu0 : nu ≠ 0)
    (h1nu : 1 + nu ≠ 0) (h1nuSq : 1 - nu ^ 2 ≠ 0) :
    shellElasticityEffectiveCoeff (paperPlaneStressLambda E nu) (shearModulus E nu) =
        E * nu / (1 + nu) ∧
      shellElasticityEffectiveCoeff (paperPlaneStressLambda E nu) (shearModulus E nu) ≠
        E * nu / (1 - nu ^ 2) := by
  have hval :
      shellElasticityEffectiveCoeff (paperPlaneStressLambda E nu) (shearModulus E nu) =
        E * nu / (1 + nu) := by
    rw [shellElasticityEffectiveCoeff_def, paperPlaneStressLambda_def, shearModulus_def]
    have h1m : 1 - nu ≠ 0 := fun h ↦ h1nuSq (by nlinarith)
    have hfac : 1 - nu ^ 2 = (1 - nu) * (1 + nu) := by ring
    have hsum : E * nu / (1 - nu ^ 2) + 2 * (E / (2 * (1 + nu))) = E / (1 - nu ^ 2) := by
      rw [hfac]
      field_simp [h1nu, h1m]
      ring
    have hden : E * nu / (1 - nu ^ 2) + 2 * (E / (2 * (1 + nu))) ≠ 0 := by
      rw [hsum]
      exact div_ne_zero hE h1nuSq
    calc
      2 * (E * nu / (1 - nu ^ 2)) * (E / (2 * (1 + nu))) /
          (E * nu / (1 - nu ^ 2) + 2 * (E / (2 * (1 + nu))))
        = 2 * (E * nu / (1 - nu ^ 2)) * (E / (2 * (1 + nu))) / (E / (1 - nu ^ 2)) := by rw [hsum]
      _ = E * nu / (1 + nu) := by
            field_simp [hE, h1nu, h1nuSq]
  refine ⟨hval, ?_⟩
  rw [hval]
  intro heq
  have hcancel : (1 + nu) = (1 - nu ^ 2) := by
    have hmul : E * nu * (1 - nu ^ 2) = E * nu * (1 + nu) := by
      calc
        E * nu * (1 - nu ^ 2) = (E * nu / (1 + nu)) * (1 + nu) * (1 - nu ^ 2) := by
            field_simp [h1nu]
        _ = (E * nu / (1 - nu ^ 2)) * (1 + nu) * (1 - nu ^ 2) := by rw [heq]
        _ = E * nu * (1 + nu) := by field_simp [h1nuSq]
    have hsub : (E * nu) * ((1 - nu ^ 2) - (1 + nu)) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with hEnu | hdiff
    · exact absurd hEnu (mul_ne_zero hE hnu0)
    · linarith
  have hnu_sq : nu * (1 + nu) = 0 := by linarith
  rcases mul_eq_zero.mp hnu_sq with h | h
  · exact hnu0 h
  · exact h1nu h

/-- Concrete counterexample for `Article.tex:1191-1194` at the paper's benchmark parameters
`E = 1`, `ν = 1/4` (Examples 1–4): the effective coefficient evaluates to `1/5 ≠ 4/15`. -/
theorem paperLameFormula_planeStress_counterexample :
    shellElasticityEffectiveCoeff (paperPlaneStressLambda 1 (1 / 4)) (shearModulus 1 (1 / 4)) =
        1 / 5 ∧
      paperPlaneStressLambda 1 (1 / 4) = 4 / 15 ∧
      shellElasticityEffectiveCoeff (paperPlaneStressLambda 1 (1 / 4)) (shearModulus 1 (1 / 4)) ≠
        paperPlaneStressLambda 1 (1 / 4) := by
  have h1 :
      shellElasticityEffectiveCoeff (paperPlaneStressLambda 1 (1 / 4)) (shearModulus 1 (1 / 4)) =
        1 / 5 := by
    rw [shellElasticityEffectiveCoeff_def, paperPlaneStressLambda_def, shearModulus_def]
    norm_num
  refine ⟨h1, by norm_num [paperPlaneStressLambda_def], ?_⟩
  rw [h1]
  norm_num [paperPlaneStressLambda_def]

/-- **Sharp repair for `Article.tex:1191-1194`:** using the 3D Lamé constant
`λ_{3D} = Elasticity.lameFirstParam E ν` and `μ = Elasticity.shearModulus E ν` gives exact
plane-stress effective modulus `2 λ_{3D} μ / (λ_{3D} + 2 μ) = E ν / (1 - ν^2)`. -/
theorem shellElasticityEffectiveCoeff_lameFirstParam {E nu : ℝ} (hE : E ≠ 0) (h1p : 1 + nu ≠ 0)
    (h12 : 1 - 2 * nu ≠ 0) (h1m : 1 - nu ≠ 0) :
    shellElasticityEffectiveCoeff (lameFirstParam E nu) (shearModulus E nu) =
      paperPlaneStressLambda E nu := by
  rw [shellElasticityEffectiveCoeff_def, lameFirstParam_def, shearModulus_def,
    paperPlaneStressLambda_def]
  have hden12 : (1 + nu) * (1 - 2 * nu) ≠ 0 := mul_ne_zero h1p h12
  have hsum :
      E * nu / ((1 + nu) * (1 - 2 * nu)) + 2 * (E / (2 * (1 + nu))) =
        E * (1 - nu) / ((1 + nu) * (1 - 2 * nu)) := by
    refine (eq_div_iff hden12).mpr ?_
    have hA : (E * nu / ((1 + nu) * (1 - 2 * nu))) * ((1 + nu) * (1 - 2 * nu)) = E * nu :=
      div_mul_cancel₀ _ hden12
    have hB : 2 * (E / (2 * (1 + nu))) * ((1 + nu) * (1 - 2 * nu)) = E * (1 - 2 * nu) := by
      have h2p : 2 * (1 + nu) ≠ 0 := mul_ne_zero two_ne_zero h1p
      calc
        2 * (E / (2 * (1 + nu))) * ((1 + nu) * (1 - 2 * nu))
          = (E / (2 * (1 + nu))) * (2 * (1 + nu)) * (1 - 2 * nu) := by ring
        _ = E * (1 - 2 * nu) := by rw [div_mul_cancel₀ _ h2p]
    rw [add_mul, hA, hB]
    ring
  have hfac : 1 - nu ^ 2 = (1 - nu) * (1 + nu) := by ring
  rw [hsum, hfac]
  field_simp [hE, h1p, h12, h1m]

private lemma posDef_two_pos_diag_det {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.PosDef) :
    0 < C 0 0 ∧ 0 < C.det := by
  have h00 : 0 < C 0 0 := by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
      hC.dotProduct_mulVec_pos (x := Pi.single 0 (1 : ℝ)) (by simp)
  have hsym : C 1 0 = C 0 1 := by
    have h := congrFun (congrFun hC.isHermitian 0) 1
    simpa [Matrix.conjTranspose_apply] using h
  have hdet_pos : 0 < C.det := by
    rw [Matrix.det_fin_two, hsym]
    by_cases hb : C 0 1 = 0
    · have h11 : 0 < C 1 1 := by
        simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using
          hC.dotProduct_mulVec_pos (x := Pi.single 1 (1 : ℝ)) (by simp)
      simpa [hb] using mul_pos h00 h11
    · let v : Fin 2 → ℝ := ![-C 0 1, C 0 0]
      have hv : v ≠ 0 := fun h0 ↦ hb (by simpa [v] using congrFun h0 0)
      have hquad := hC.dotProduct_mulVec_pos hv
      rw [star_trivial] at hquad
      have hcalc : v ⬝ᵥ (C *ᵥ v) = C 0 0 * (C 0 0 * C 1 1 - C 0 1 * C 0 1) := by
        simp only [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, hsym]
        ring
      rw [hcalc] at hquad
      have hpos : 0 < C 0 0 * C 1 1 - C 0 1 * C 0 1 := by
        nlinarith
      linarith
  exact ⟨h00, hdet_pos⟩

private lemma posDef_two_cholesky {C : Matrix (Fin 2) (Fin 2) ℝ} (hC : C.PosDef) :
    ∃ L : Matrix (Fin 2) (Fin 2) ℝ, IsUnit L ∧ L * Lᵀ = C := by
  obtain ⟨ha, hd⟩ := posDef_two_pos_diag_det hC
  have hsym : C 1 0 = C 0 1 := by
    have h := congrFun (congrFun hC.isHermitian 0) 1
    simpa [Matrix.conjTranspose_apply] using h
  have hda : 0 < C.det / C 0 0 := div_pos hd ha
  let L : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![Real.sqrt (C 0 0), 0], ![C 0 1 / Real.sqrt (C 0 0), Real.sqrt (C.det / C 0 0)]]
  have hsq_a : Real.sqrt (C 0 0) * Real.sqrt (C 0 0) = C 0 0 := Real.mul_self_sqrt ha.le
  have hsa_ne : Real.sqrt (C 0 0) ≠ 0 := (Real.sqrt_pos.mpr ha).ne'
  have hsq_da : Real.sqrt (C.det / C 0 0) * Real.sqrt (C.det / C 0 0) = C.det / C 0 0 :=
    Real.mul_self_sqrt hda.le
  have hunit : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    have hL00 : L 0 0 = Real.sqrt (C 0 0) := rfl
    have hL01 : L 0 1 = 0 := rfl
    have hL11 : L 1 1 = Real.sqrt (C.det / C 0 0) := rfl
    rw [hL00, hL01, hL11, zero_mul, sub_zero]
    exact mul_ne_zero hsa_ne (Real.sqrt_pos.mpr hda).ne'
  refine ⟨L, hunit, ?_⟩
  ext i j
  have hdet_eq : C.det = C 0 0 * C 1 1 - C 0 1 * C 0 1 := by
    rw [Matrix.det_fin_two, hsym]
  have hL00 : L 0 0 = Real.sqrt (C 0 0) := rfl
  have hL01 : L 0 1 = 0 := rfl
  have hL10 : L 1 0 = C 0 1 / Real.sqrt (C 0 0) := rfl
  have hL11 : L 1 1 = Real.sqrt (C.det / C 0 0) := rfl
  have h01 : Real.sqrt (C 0 0) * (C 0 1 / Real.sqrt (C 0 0)) = C 0 1 := by
    field_simp [hsa_ne]
  have h11 :
      (C 0 1 / Real.sqrt (C 0 0)) * (C 0 1 / Real.sqrt (C 0 0)) +
        Real.sqrt (C.det / C 0 0) * Real.sqrt (C.det / C 0 0) = C 1 1 := by
    have h1 :
        (C 0 1 / Real.sqrt (C 0 0)) * (C 0 1 / Real.sqrt (C 0 0)) = (C 0 1 * C 0 1) / C 0 0 := by
      rw [div_mul_div_comm, hsq_a]
    rw [h1, hsq_da, hdet_eq]
    field_simp [ha.ne']
    ring
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply]
  match i, j with
  | 0, 0 => rw [hL00, hL01]; linarith
  | 0, 1 => rw [hL00, hL01, hL10, zero_mul, add_zero, h01]
  | 1, 0 => rw [hL10, hL00, hL01, mul_zero, add_zero, hsym, mul_comm, h01]
  | 1, 1 => rw [hL10, hL11]; exact h11

/-- **Positive definiteness of `shellElasticityTensor` (`Article.tex:316, 1210`):**
at any regular point (`normalCross F p ≠ 0`) with `0 < μ` and nonnegative effective coupling
`0 ≤ 2 λ μ / (λ + 2 μ)`, `E^{αβγδ} ε_{αβ} ε_{γδ} > 0` for every nonzero symmetric `2 × 2`
strain matrix `ε`. -/
theorem quadContract_shellElasticityTensor_pos {lam mu : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : normalCross F p ≠ 0) (hmu : 0 < mu)
    (heff : 0 ≤ shellElasticityEffectiveCoeff lam mu)
    {eps : Matrix (Fin 2) (Fin 2) ℝ} (hsym : eps.IsSymm) (hne : eps ≠ 0) :
    0 < quadContract (shellElasticityTensor lam mu F p) (outerProd eps eps) := by
  let aInv := invFirstFundForm F p
  have haPos : aInv.PosDef := invFirstFundForm_posDef hnc
  obtain ⟨L, hLunit, hLLT⟩ := posDef_two_cholesky haPos
  let M : Matrix (Fin 2) (Fin 2) ℝ := Lᵀ * eps * L
  have hM_ne : M ≠ 0 := by
    intro hM0
    have hLTunit : IsUnit Lᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det L).mp hLunit
    have hmul1 : Lᵀ * (eps * L) = 0 := by simpa [M, Matrix.mul_assoc] using hM0
    have heL : eps * L = 0 := hLTunit.mul_right_eq_zero.mp hmul1
    exact hne (hLunit.mul_left_eq_zero.mp heL)
  have hM_sq_pos : 0 < ∑ q : Fin 2, ∑ r : Fin 2, M q r ^ 2 := by
    obtain ⟨q₀, r₀, hqr⟩ : ∃ q r : Fin 2, M q r ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hM_ne (Matrix.ext fun q r ↦ hnone q r)
    refine Finset.sum_pos' (fun q _ ↦ Finset.sum_nonneg fun r _ ↦ sq_nonneg _)
      ⟨q₀, Finset.mem_univ q₀, Finset.sum_pos' (fun r _ ↦ sq_nonneg _)
        ⟨r₀, Finset.mem_univ r₀, sq_pos_of_ne_zero hqr⟩⟩
  have hquad_eq :
      ∑ α : Fin 2, ∑ β : Fin 2, ∑ γ : Fin 2, ∑ δ : Fin 2,
          aInv α γ * aInv β δ * (eps α β * eps γ δ) =
        ∑ q : Fin 2, ∑ r : Fin 2, M q r ^ 2 := by
    have ha00 : aInv 0 0 = L 0 0 * L 0 0 + L 0 1 * L 0 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using
        (congrFun (congrFun hLLT 0) 0).symm
    have ha01 : aInv 0 1 = L 0 0 * L 1 0 + L 0 1 * L 1 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using
        (congrFun (congrFun hLLT 0) 1).symm
    have ha10 : aInv 1 0 = L 1 0 * L 0 0 + L 1 1 * L 0 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using
        (congrFun (congrFun hLLT 1) 0).symm
    have ha11 : aInv 1 1 = L 1 0 * L 1 0 + L 1 1 * L 1 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using
        (congrFun (congrFun hLLT 1) 1).symm
    simp only [Fin.sum_univ_two, ha00, ha01, ha10, ha11, M, Matrix.mul_apply,
      Matrix.transpose_apply]
    ring
  have hsym01 : eps 1 0 = eps 0 1 := by
    have h := congrFun (congrFun hsym 0) 1
    simpa [Matrix.transpose_apply] using h
  have ha01 : aInv 1 0 = aInv 0 1 := invFirstFundForm_symm F p 1 0
  let s : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, aInv α β * eps α β
  have hfull :
      quadContract (shellElasticityTensor lam mu F p) (outerProd eps eps) =
        shellElasticityEffectiveCoeff lam mu * s ^ 2 +
          2 * mu * ∑ q : Fin 2, ∑ r : Fin 2, M q r ^ 2 := by
    rw [← hquad_eq]
    simp only [quadContract_def, outerProd_apply, shellElasticityTensor_apply,
      shellElasticityEffectiveCoeff_def, s, Fin.sum_univ_two, aInv, hsym01, ha01]
    ring
  rw [hfull]
  have hs_nonneg : 0 ≤ shellElasticityEffectiveCoeff lam mu * s ^ 2 :=
    mul_nonneg heff (sq_nonneg s)
  have hsec_pos : 0 < 2 * mu * ∑ q : Fin 2, ∑ r : Fin 2, M q r ^ 2 :=
    mul_pos (mul_pos two_pos hmu) hM_sq_pos
  linarith

/-- Specialization of `quadContract_shellElasticityTensor_pos` to repaired 3D Lamé constants
`λ_{3D} = Elasticity.lameFirstParam E ν`, `μ = Elasticity.shearModulus E ν` with `E > 0`,
`0 ≤ ν < 1/2`. -/
theorem quadContract_shellElasticityTensor_pos_of_youngPoisson {E nu : ℝ}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {p : EuclideanSpace ℝ (Fin 2)}
    (hnc : normalCross F p ≠ 0) (hE : 0 < E) (hnu0 : 0 ≤ nu) (hnu2 : nu < 1 / 2)
    {eps : Matrix (Fin 2) (Fin 2) ℝ} (hsym : eps.IsSymm) (hne : eps ≠ 0) :
    0 < quadContract (shellElasticityTensor (lameFirstParam E nu) (shearModulus E nu) F p)
      (outerProd eps eps) := by
  have hmu : 0 < shearModulus E nu := shearModulus_pos hE (by linarith)
  have h1p : 1 + nu ≠ 0 := by linarith
  have h12 : 1 - 2 * nu ≠ 0 := by linarith
  have h1m : 1 - nu ≠ 0 := by linarith
  have heff :
      0 ≤ shellElasticityEffectiveCoeff (lameFirstParam E nu) (shearModulus E nu) := by
    rw [shellElasticityEffectiveCoeff_lameFirstParam hE.ne' h1p h12 h1m,
      paperPlaneStressLambda_def]
    exact div_nonneg (mul_nonneg hE.le hnu0) (by nlinarith)
  exact quadContract_shellElasticityTensor_pos hnc hmu heff hsym hne

end LameAndSPD

/-! ### 2. Thickness integrals and inertia reduction (Appendix B.2 & B.3) -/

section ThicknessIntegration

/-- Lebesgue integral of a constant `c` over `T = (-τ/2, τ/2)` equals `τ * c`. -/
theorem thickness_integral_const {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) :
    ∫ _ in thicknessInterval τ, c = τ * c := by
  rw [thicknessInterval_def, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const,
    smul_eq_mul]
  ring

/-- Lebesgue integral of `ξ₃` over `T = (-τ/2, τ/2)` vanishes. -/
theorem thickness_integral_id (τ : ℝ) :
    ∫ ξ₃ in thicknessInterval τ, ξ₃ = 0 := by
  by_cases hτ : 0 ≤ τ
  · rw [thicknessInterval_def, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), integral_id]
    ring
  · rw [thicknessInterval_def, Set.Ioo_eq_empty (by linarith), setIntegral_empty]

/-- Lebesgue integral of `ξ₃ ^ 2` over `T = (-τ/2, τ/2)` equals `τ ^ 3 / 12`. -/
theorem thickness_integral_sq {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ ξ₃ in thicknessInterval τ, ξ₃ ^ 2 = τ ^ 3 / 12 := by
  rw [thicknessInterval_def, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), integral_pow]
  norm_num
  ring

/-- Translational inertia density `ρ_u = τ ρ` (`Article.tex:306, 1138`). -/
def membraneInertiaDensity (τ rho : ℝ) : ℝ := τ * rho

/-- Rotational inertia density `ρ_θ = (τ^3 / 12) ρ` (`Article.tex:306, 1138`). -/
def rotationalInertiaDensity (τ rho : ℝ) : ℝ := τ ^ 3 / 12 * rho

theorem membraneInertiaDensity_def (τ rho : ℝ) :
    membraneInertiaDensity τ rho = τ * rho := by rfl

theorem rotationalInertiaDensity_def (τ rho : ℝ) :
    rotationalInertiaDensity τ rho = τ ^ 3 / 12 * rho := by rfl

/-- Constant-density thickness integrals recover `ρ_u = τ ρ` and `ρ_θ = (τ^3 / 12) ρ`. -/
theorem inertiaDensity_eq_thickness_integral {τ : ℝ} (hτ : 0 ≤ τ) (rho : ℝ) :
    (∫ _ in thicknessInterval τ, rho) = membraneInertiaDensity τ rho ∧
      (∫ ξ₃ in thicknessInterval τ, rho * ξ₃ ^ 2) = rotationalInertiaDensity τ rho := by
  refine ⟨thickness_integral_const hτ rho, ?_⟩
  rw [integral_const_mul, thickness_integral_sq hτ, rotationalInertiaDensity_def]
  ring

/-- Shell inertia density matrix `W = diag(ρ_u I₃, ρ_θ I₃)` (`Article.tex:306, 1136`). -/
def rmInertiaDensityMatrix (rhou rhotheta : ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks (rhou • 1) 0 0 (rhotheta • 1)

theorem rmInertiaDensityMatrix_def (rhou rhotheta : ℝ) :
    rmInertiaDensityMatrix rhou rhotheta =
      Matrix.fromBlocks (rhou • 1) 0 0 (rhotheta • 1) := by rfl

private lemma posDef_smul_one {n : Type*} [Finite n] [DecidableEq n] {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix n n ℝ)).PosDef := by
  cases nonempty_fintype n
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  · rw [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hdot : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
    exact mul_pos hc hdot

/-- Positive definiteness of `W = diag(ρ_u I₃, ρ_θ I₃)` when `τ > 0` and `ρ > 0`. -/
theorem posDef_rmInertiaDensityMatrix {τ rho : ℝ} (hτ : 0 < τ) (hrho : 0 < rho) :
    (rmInertiaDensityMatrix (membraneInertiaDensity τ rho)
      (rotationalInertiaDensity τ rho)).PosDef := by
  rw [rmInertiaDensityMatrix_def, Matrix.PosDef.fromBlocks_diagonal_iff]
  have h1 : (0 : ℝ) < membraneInertiaDensity τ rho := mul_pos hτ hrho
  have h2 : (0 : ℝ) < rotationalInertiaDensity τ rho :=
    mul_pos (div_pos (pow_pos hτ 3) (by norm_num)) hrho
  exact ⟨posDef_smul_one h1, posDef_smul_one h2⟩

/-- General `ξ₃`-dependent symmetric inertia matrix `W(ρ)` (`Remark Article.tex:1141-1143`). -/
def xi3InertiaCouplingMatrix (τ : ℝ) (rho : ℝ → ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  let m0 := ∫ ξ₃ in thicknessInterval τ, rho ξ₃
  let m1 := ∫ ξ₃ in thicknessInterval τ, rho ξ₃ * ξ₃
  let m2 := ∫ ξ₃ in thicknessInterval τ, rho ξ₃ * ξ₃ ^ 2
  Matrix.fromBlocks (m0 • 1) (m1 • 1) (m1 • 1) (m2 • 1)

theorem xi3InertiaCouplingMatrix_def (τ : ℝ) (rho : ℝ → ℝ) :
    xi3InertiaCouplingMatrix τ rho =
      let m0 := ∫ ξ₃ in thicknessInterval τ, rho ξ₃
      let m1 := ∫ ξ₃ in thicknessInterval τ, rho ξ₃ * ξ₃
      let m2 := ∫ ξ₃ in thicknessInterval τ, rho ξ₃ * ξ₃ ^ 2
      Matrix.fromBlocks (m0 • 1) (m1 • 1) (m1 • 1) (m2 • 1) := by rfl

/-- **Remark (`Article.tex:1141-1143`):** for any thickness-dependent density `ρ(ξ₃)`, the
inertia coupling matrix `W(ρ)` is always symmetric, and is non-diagonal whenever the first
moment `∫_T ξ₃ ρ(ξ₃) dξ₃ ≠ 0`. -/
theorem xi3InertiaCouplingMatrix_isSymm_and_nonDiag (τ : ℝ) (rho : ℝ → ℝ) :
    (xi3InertiaCouplingMatrix τ rho).IsSymm ∧
      ((∫ ξ₃ in thicknessInterval τ, rho ξ₃ * ξ₃) ≠ 0 →
        xi3InertiaCouplingMatrix τ rho (Sum.inl 0) (Sum.inr 0) ≠ 0) := by
  refine ⟨?_, ?_⟩
  · ext a b
    rcases a with i | i <;> rcases b with j | j <;>
      simp [xi3InertiaCouplingMatrix_def, Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  · intro hm1
    simpa [xi3InertiaCouplingMatrix_def] using hm1

/-- Concrete witness for the Remark at `Article.tex:1141-1143`: `ρ(ξ₃) = 2 + ξ₃` on `τ = 2`
yields symmetric, non-diagonal `W` with off-diagonal entry `2 / 3 ≠ 0`. -/
theorem xi3InertiaCouplingMatrix_nonDiag_witness :
    let rho : ℝ → ℝ := fun ξ₃ ↦ 2 + ξ₃
    (xi3InertiaCouplingMatrix 2 rho).IsSymm ∧
      xi3InertiaCouplingMatrix 2 rho (Sum.inl 0) (Sum.inr 0) = 2 / 3 ∧
      xi3InertiaCouplingMatrix 2 rho (Sum.inl 0) (Sum.inr 0) ≠ 0 := by
  intro rho
  have hm1 : (∫ ξ₃ in thicknessInterval 2, rho ξ₃ * ξ₃) = 2 / 3 := by
    have hfun : (fun ξ₃ : ℝ ↦ rho ξ₃ * ξ₃) = fun ξ₃ ↦ 2 * ξ₃ + ξ₃ ^ 2 := by
      ext ξ₃; simp only [rho]; ring
    rw [hfun, thicknessInterval_def, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
    have hi1 : IntervalIntegrable (fun x : ℝ ↦ 2 * x) volume (-2 / 2) (2 / 2) :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ x ^ 2) volume (-2 / 2) (2 / 2) :=
      (continuous_pow 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]
    norm_num
  have hgen := xi3InertiaCouplingMatrix_isSymm_and_nonDiag 2 rho
  refine ⟨hgen.1, ?_, ?_⟩
  · simpa [xi3InertiaCouplingMatrix_def] using hm1
  · exact hgen.2 (by rw [hm1]; norm_num)

/-- **Inertia thickness reduction (`\eqref{eq: inertia_forces}`, `Article.tex:1128-1135`):**
integrating `ρ (ü + ξ₃ θ̈) · (v + ξ₃ φ) √a` over `ξ₃ ∈ (-τ/2, τ/2)` for constant `ρ` reduces
exactly to `(ρ_u (ü · v) + ρ_θ (θ̈ · φ)) √a`. -/
theorem thickness_inertia_reduction {τ : ℝ} (hτ : 0 ≤ τ) (rho sqrtA : ℝ)
    (uddot v thddot phi : EuclideanSpace ℝ (Fin 3)) :
    (∫ ξ₃ in thicknessInterval τ,
        rho * ⟪uddot + ξ₃ • thddot, v + ξ₃ • phi⟫_ℝ * sqrtA) =
      (membraneInertiaDensity τ rho * ⟪uddot, v⟫_ℝ +
        rotationalInertiaDensity τ rho * ⟪thddot, phi⟫_ℝ) * sqrtA := by
  have hexp :
      (fun ξ₃ : ℝ ↦ rho * ⟪uddot + ξ₃ • thddot, v + ξ₃ • phi⟫_ℝ * sqrtA) =
        fun ξ₃ : ℝ ↦
          (rho * sqrtA) * ⟪uddot, v⟫_ℝ +
            ((rho * sqrtA) * (⟪uddot, phi⟫_ℝ + ⟪thddot, v⟫_ℝ)) * ξ₃ +
            ((rho * sqrtA) * ⟪thddot, phi⟫_ℝ) * ξ₃ ^ 2 := by
    ext ξ₃
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hexp, thicknessInterval_def, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ (rho * sqrtA) * ⟪uddot, v⟫_ℝ) volume
      (-τ / 2) (τ / 2) := intervalIntegrable_const
  have hi1 : IntervalIntegrable
      (fun ξ₃ : ℝ ↦ (rho * sqrtA * (⟪uddot, phi⟫_ℝ + ⟪thddot, v⟫_ℝ)) * ξ₃) volume
      (-τ / 2) (τ / 2) := (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun ξ₃ : ℝ ↦ (rho * sqrtA * ⟪thddot, phi⟫_ℝ) * ξ₃ ^ 2)
      volume (-τ / 2) (τ / 2) :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const_mul, integral_pow]
  simp only [membraneInertiaDensity_def, rotationalInertiaDensity_def]
  norm_num
  ring

/-- Membrane rescaled shell elasticity tensor `E_u = τ E` (`Article.tex:314, 1221`). -/
def membraneElasticityTensor (τ lam mu : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : FourthOrderTensor (Fin 2) :=
  fun α β γ δ ↦ τ * shellElasticityTensor lam mu F p α β γ δ

/-- Bending rescaled shell elasticity tensor `E_θ = (τ^3 / 12) E` (`Article.tex:314, 1221`). -/
def bendingElasticityTensor (τ lam mu : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : FourthOrderTensor (Fin 2) :=
  fun α β γ δ ↦ (τ ^ 3 / 12) * shellElasticityTensor lam mu F p α β γ δ

/-- Shear correction factor `α_s = 5/6` (`Article.tex:314`). -/
def shearCorrectionFactor : ℝ := 5 / 6

/-- Generalized membrane stress `N^{αβ}(u) = E_u^{αβγδ} ε̄_{γδ}(u)` (`Article.tex:312`). -/
def generalizedMembraneStress (τ lam mu : ℝ)
    (F u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  applyMatrix (membraneElasticityTensor τ lam mu F p)
    (Matrix.of fun γ δ ↦ rmMembraneStrain F u p γ δ)

/-- Generalized bending stress `M^{αβ}(u, θ) = E_θ^{αβγδ} κ_{γδ}(u, θ)` (`Article.tex:312`). -/
def generalizedBendingStress (τ lam mu : ℝ)
    (F u θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  applyMatrix (bendingElasticityTensor τ lam mu F p)
    (Matrix.of fun γ δ ↦ rmBendingStrain F u θ p γ δ)

/-- Generalized transverse shear stress `Q^α = μ α_s τ a^{αβ} γ_β` (`Article.tex:312`). -/
def generalizedShearStress (alphas τ mu : ℝ)
    (F u θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) : ℝ :=
  ∑ β : Fin 2, mu * alphas * τ * invFirstFundForm F p α β * rmShearStrain F u θ p β

theorem membraneElasticityTensor_apply (τ lam mu : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α β γ δ : Fin 2) :
    membraneElasticityTensor τ lam mu F p α β γ δ =
      τ * shellElasticityTensor lam mu F p α β γ δ := by rfl

theorem bendingElasticityTensor_apply (τ lam mu : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α β γ δ : Fin 2) :
    bendingElasticityTensor τ lam mu F p α β γ δ =
      (τ ^ 3 / 12) * shellElasticityTensor lam mu F p α β γ δ := by rfl

theorem shearCorrectionFactor_def : shearCorrectionFactor = 5 / 6 := by rfl

theorem generalizedMembraneStress_apply (τ lam mu : ℝ)
    (F u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) :
    generalizedMembraneStress τ lam mu F u p α β =
      ∑ γ : Fin 2, ∑ δ : Fin 2,
        membraneElasticityTensor τ lam mu F p α β γ δ * rmMembraneStrain F u p γ δ := by
  simp [generalizedMembraneStress, applyMatrix_apply]

theorem generalizedBendingStress_apply (τ lam mu : ℝ)
    (F u θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α β : Fin 2) :
    generalizedBendingStress τ lam mu F u θ p α β =
      ∑ γ : Fin 2, ∑ δ : Fin 2,
        bendingElasticityTensor τ lam mu F p α β γ δ * rmBendingStrain F u θ p γ δ := by
  simp [generalizedBendingStress, applyMatrix_apply]

theorem generalizedShearStress_apply (alphas τ mu : ℝ)
    (F u θ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    generalizedShearStress alphas τ mu F u θ p α =
      ∑ β : Fin 2, mu * alphas * τ * invFirstFundForm F p α β * rmShearStrain F u θ p β := by
  rfl

/-- Unscaled internal shell density `N(u):ε(v) + M(u):κ(v) + Q(u)·γ(v)` (with shear factor
`alphas`). -/
def rmInternalPointwise (alphas τ lam mu : ℝ)
    (F u θ v φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∑ α : Fin 2, ∑ β : Fin 2,
      generalizedMembraneStress τ lam mu F u p α β * rmMembraneStrain F v p α β) +
    (∑ α : Fin 2, ∑ β : Fin 2,
      generalizedBendingStress τ lam mu F u θ p α β * rmBendingStrain F v φ p α β) +
    (∑ α : Fin 2,
      generalizedShearStress alphas τ mu F u θ p α * rmShearStrain F v φ p α)

theorem rmInternalPointwise_def (alphas τ lam mu : ℝ)
    (F u θ v φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    rmInternalPointwise alphas τ lam mu F u θ v φ p =
      (∑ α : Fin 2, ∑ β : Fin 2,
          generalizedMembraneStress τ lam mu F u p α β * rmMembraneStrain F v p α β) +
        (∑ α : Fin 2, ∑ β : Fin 2,
          generalizedBendingStress τ lam mu F u θ p α β * rmBendingStrain F v φ p α β) +
        (∑ α : Fin 2,
          generalizedShearStress alphas τ mu F u θ p α * rmShearStrain F v φ p α) := by rfl

/-- **Internal force thickness integration (`Article.tex:1213-1220`):**
integrating the first-order reduced 3D strain contraction over `ξ₃ ∈ (-τ/2, τ/2)` produces
`N(u) : ε̄(v) + M(u) : κ(v) + Q_uncorrected(u) · γ(v)` (`α_s = 1` before the ad hoc `5/6`
factor). -/
theorem thickness_internal_reduction {τ : ℝ} (hτ : 0 ≤ τ) (lam mu : ℝ)
    (F u θ v φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    let epsLinU : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ξ₃ ↦
      Matrix.of fun α β ↦ rmMembraneStrain F u p α β + ξ₃ * rmBendingStrain F u θ p α β
    let epsLinV : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun ξ₃ ↦
      Matrix.of fun α β ↦ rmMembraneStrain F v p α β + ξ₃ * rmBendingStrain F v φ p α β
    (∫ ξ₃ in thicknessInterval τ,
        quadContract (shellElasticityTensor lam mu F p) (outerProd (epsLinV ξ₃) (epsLinU ξ₃)) +
          ∑ α : Fin 2, ∑ β : Fin 2,
            rmShearStrain F v φ p α * (mu * invFirstFundForm F p α β) *
              rmShearStrain F u θ p β) =
      rmInternalPointwise 1 τ lam mu F u θ v φ p := by
  intro epsLinU epsLinV
  let E := shellElasticityTensor lam mu F p
  let c0 : ℝ :=
    quadContract E (outerProd (Matrix.of (rmMembraneStrain F v p))
      (Matrix.of (rmMembraneStrain F u p))) +
      ∑ α : Fin 2, ∑ β : Fin 2,
        rmShearStrain F v φ p α * (mu * invFirstFundForm F p α β) * rmShearStrain F u θ p β
  let c1 : ℝ :=
    quadContract E (outerProd (Matrix.of (rmMembraneStrain F v p))
        (Matrix.of (rmBendingStrain F u θ p))) +
      quadContract E (outerProd (Matrix.of (rmBendingStrain F v φ p))
        (Matrix.of (rmMembraneStrain F u p)))
  let c2 : ℝ :=
    quadContract E (outerProd (Matrix.of (rmBendingStrain F v φ p))
      (Matrix.of (rmBendingStrain F u θ p)))
  have hpoly :
      (fun ξ₃ : ℝ ↦
        quadContract E (outerProd (epsLinV ξ₃) (epsLinU ξ₃)) +
          ∑ α : Fin 2, ∑ β : Fin 2,
            rmShearStrain F v φ p α * (mu * invFirstFundForm F p α β) *
              rmShearStrain F u θ p β) =
        fun ξ₃ : ℝ ↦ c0 + c1 * ξ₃ + c2 * ξ₃ ^ 2 := by
    ext ξ₃
    simp only [c0, c1, c2, quadContract_def, outerProd_apply, epsLinU, epsLinV, Matrix.of_apply,
      Fin.sum_univ_two]
    ring
  rw [hpoly, thicknessInterval_def, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hi0 : IntervalIntegrable (fun _ : ℝ ↦ c0) volume (-τ / 2) (τ / 2) :=
    intervalIntegrable_const
  have hi1 : IntervalIntegrable (fun ξ₃ : ℝ ↦ c1 * ξ₃) volume (-τ / 2) (τ / 2) :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun ξ₃ : ℝ ↦ c2 * ξ₃ ^ 2) volume (-τ / 2) (τ / 2) :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const_mul, integral_pow]
  have ha01 : invFirstFundForm F p 1 0 = invFirstFundForm F p 0 1 :=
    invFirstFundForm_symm F p 1 0
  have hres :
      (τ / 2 - -τ / 2) * c0 + c1 * (((τ / 2) ^ 2 - (-τ / 2) ^ 2) / 2) +
          c2 * (((τ / 2) ^ (2 + 1) - (-τ / 2) ^ (2 + 1)) / (↑2 + 1)) =
        rmInternalPointwise 1 τ lam mu F u θ v φ p := by
    have hMaj := hasMajorSymm_shellElasticityTensor lam mu F p
    rw [hasMajorSymm_iff] at hMaj
    simp only [rmInternalPointwise_def, generalizedMembraneStress_apply,
      generalizedBendingStress_apply, generalizedShearStress_apply, membraneElasticityTensor_apply,
      bendingElasticityTensor_apply, c0, c1, c2, quadContract_def, outerProd_apply,
      Matrix.of_apply, Fin.sum_univ_two, E]
    simp only [hMaj 0 0 0 1, hMaj 0 0 1 0, hMaj 0 0 1 1, hMaj 0 1 1 0, hMaj 0 1 1 1,
      hMaj 1 0 1 1, ha01]
    ring
  exact hres

end ThicknessIntegration

/-! ### 3. Boundary decomposition, external loads, and 2D variational problem (Sec. 2.3, B.4–B.5) -/

section VariationalProblem

/-- Disjoint boundary partition `∂S = ∂S_D ∪ ∂S_N` (`ThreeDTwoD.png`, `Article.tex:305`). -/
def IsBoundaryPartition (bdS dSD dSN : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Disjoint dSD dSN ∧ dSD ∪ dSN = bdS

theorem isBoundaryPartition_iff (bdS dSD dSN : Set (EuclideanSpace ℝ (Fin 2))) :
    IsBoundaryPartition bdS dSD dSN ↔ Disjoint dSD dSN ∧ dSD ∪ dSN = bdS := Iff.rfl

/-- Bottom face `∂Ω_N⁻ = S × {-τ/2}` (`Article.tex:1086`). -/
def neumannBottomFace (S : Set (EuclideanSpace ℝ (Fin 2))) (τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  S ×ˢ {-τ / 2}

/-- Top face `∂Ω_N⁺ = S × {τ/2}` (`Article.tex:1086`). -/
def neumannTopFace (S : Set (EuclideanSpace ℝ (Fin 2))) (τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  S ×ˢ {τ / 2}

/-- Lateral Neumann boundary `∂Ω_N⁰ = ∂S_N × T` (`Article.tex:1086`). -/
def neumannSideFace (dSN : Set (EuclideanSpace ℝ (Fin 2))) (τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  dSN ×ˢ thicknessInterval τ

/-- Lateral Dirichlet boundary `∂Ω_D = ∂S_D × T` (`ThreeDTwoD.png`). -/
def dirichletSideFace (dSD : Set (EuclideanSpace ℝ (Fin 2))) (τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  dSD ×ˢ thicknessInterval τ

/-- Total 3D Neumann boundary `∂Ω_N = ∂Ω_N⁻ ∪ ∂Ω_N⁺ ∪ ∂Ω_N⁰`
(`ThreeDTwoD.png`, `Article.tex:1083`). -/
def neumannBoundary3D (S dSN : Set (EuclideanSpace ℝ (Fin 2))) (τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  neumannBottomFace S τ ∪ neumannTopFace S τ ∪ neumannSideFace dSN τ

/-- Pairwise disjointness of `∂Ω_N⁻`, `∂Ω_N⁺`, and `∂Ω_N⁰` for `τ > 0` (`Article.tex:1083-1086`). -/
theorem pairwise_disjoint_neumannParts (S dSN : Set (EuclideanSpace ℝ (Fin 2))) {τ : ℝ}
    (hτ : 0 < τ) :
    Disjoint (neumannBottomFace S τ) (neumannTopFace S τ) ∧
      Disjoint (neumannBottomFace S τ) (neumannSideFace dSN τ) ∧
      Disjoint (neumannTopFace S τ) (neumannSideFace dSN τ) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Set.disjoint_left] <;> intro x hx1 hx2
  · have h1 : x.2 = -τ / 2 := hx1.2
    have h2 : x.2 = τ / 2 := hx2.2
    linarith
  · have h1 : x.2 = -τ / 2 := hx1.2
    have h2 : x.2 ∈ thicknessInterval τ := hx2.2
    rw [thicknessInterval_def, Set.mem_Ioo] at h2
    linarith
  · have h1 : x.2 = τ / 2 := hx1.2
    have h2 : x.2 ∈ thicknessInterval τ := hx2.2
    rw [thicknessInterval_def, Set.mem_Ioo] at h2
    linarith

/-- Disjointness of `∂Ω_D = ∂S_D × T` and `∂Ω_N = ∂Ω_N⁻ ∪ ∂Ω_N⁺ ∪ ∂Ω_N⁰` (`ThreeDTwoD.png`). -/
theorem disjoint_dirichletSide_neumannBoundary3D
    {bdS dSD dSN : Set (EuclideanSpace ℝ (Fin 2))} (S : Set (EuclideanSpace ℝ (Fin 2)))
    (τ : ℝ) (hpart : IsBoundaryPartition bdS dSD dSN) :
    Disjoint (dirichletSideFace dSD τ) (neumannBoundary3D S dSN τ) := by
  rw [Set.disjoint_left]
  intro x hxD hxN
  rcases hxN with (hxB | hxT) | hxS
  · have h1 : x.2 ∈ thicknessInterval τ := hxD.2
    have h2 : x.2 = -τ / 2 := hxB.2
    rw [thicknessInterval_def, Set.mem_Ioo] at h1
    linarith
  · have h1 : x.2 ∈ thicknessInterval τ := hxD.2
    have h2 : x.2 = τ / 2 := hxT.2
    rw [thicknessInterval_def, Set.mem_Ioo] at h1
    linarith
  · exact Set.disjoint_left.mp hpart.1 hxD.1 hxS.1

/-- Distributed body force `f₁(p) = ∫_T f(p, ξ₃) dξ₃` (`Article.tex:1238`). -/
def shellBodyForce (τ : ℝ) (f3D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  ∫ ξ₃ in thicknessInterval τ, f3D p ξ₃

/-- Distributed body moment `m₁(p) = ∫_T ξ₃ f(p, ξ₃) dξ₃` (`Article.tex:1238`). -/
def shellBodyMoment (τ : ℝ) (f3D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  ∫ ξ₃ in thicknessInterval τ, ξ₃ • f3D p ξ₃

/-- Top/bottom surface traction resultant force `f₂(p) = h⁺(p) + h⁻(p)` (`Article.tex:1252`). -/
def shellFaceForce (hPlus hMinus : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  hPlus p + hMinus p

/-- Top/bottom surface traction resultant moment `m₂(p) = (τ/2)(h⁺(p) - h⁻(p))`
(`Article.tex:1252`). -/
def shellFaceMoment (τ : ℝ) (hPlus hMinus : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  (τ / 2) • (hPlus p - hMinus p)

/-- Side traction resultant `h(p) = ∫_T h⁰(p, ξ₃) dξ₃` (`Article.tex:1253`). -/
def shellSideForce (τ : ℝ) (h0 : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  ∫ ξ₃ in thicknessInterval τ, h0 p ξ₃

/-- Side traction moment resultant `n(p) = ∫_T ξ₃ h⁰(p, ξ₃) dξ₃` (`Article.tex:1253`). -/
def shellSideMoment (τ : ℝ) (h0 : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  ∫ ξ₃ in thicknessInterval τ, ξ₃ • h0 p ξ₃

theorem shellBodyForce_def (τ : ℝ)
    (f3D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    shellBodyForce τ f3D p = ∫ ξ₃ in thicknessInterval τ, f3D p ξ₃ := by rfl

theorem shellBodyMoment_def (τ : ℝ)
    (f3D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    shellBodyMoment τ f3D p = ∫ ξ₃ in thicknessInterval τ, ξ₃ • f3D p ξ₃ := by rfl

theorem shellFaceForce_def (hPlus hMinus : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    shellFaceForce hPlus hMinus p = hPlus p + hMinus p := by rfl

theorem shellFaceMoment_def (τ : ℝ)
    (hPlus hMinus : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    shellFaceMoment τ hPlus hMinus p = (τ / 2) • (hPlus p - hMinus p) := by rfl

theorem shellSideForce_def (τ : ℝ)
    (h0 : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    shellSideForce τ h0 p = ∫ ξ₃ in thicknessInterval τ, h0 p ξ₃ := by rfl

theorem shellSideMoment_def (τ : ℝ)
    (h0 : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) :
    shellSideMoment τ h0 p = ∫ ξ₃ in thicknessInterval τ, ξ₃ • h0 p ξ₃ := by rfl

/-- **Body-force thickness reduction (`\eqref{eq: body_forces}`, `Article.tex:1230-1240`):**
for integrable `f(p, ·)` and `ξ₃ ↦ ξ₃ f(p, ξ₃)` on `T`, integrating `f · (v + ξ₃ φ) √a` over `T`
equals `(f₁ · v + m₁ · φ) √a`. -/
theorem thickness_bodyForce_reduction (τ : ℝ)
    (f3D : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3))
    {p : EuclideanSpace ℝ (Fin 2)}
    (hf0 : IntegrableOn (f3D p) (thicknessInterval τ))
    (hf1 : IntegrableOn (fun ξ₃ ↦ ξ₃ • f3D p ξ₃) (thicknessInterval τ))
    (v φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (sqrtA : ℝ) :
    (∫ ξ₃ in thicknessInterval τ, ⟪f3D p ξ₃, v p + ξ₃ • φ p⟫_ℝ * sqrtA) =
      (⟪shellBodyForce τ f3D p, v p⟫_ℝ + ⟪shellBodyMoment τ f3D p, φ p⟫_ℝ) * sqrtA := by
  have hexp :
      (fun ξ₃ : ℝ ↦ ⟪f3D p ξ₃, v p + ξ₃ • φ p⟫_ℝ * sqrtA) =
        fun ξ₃ : ℝ ↦ (⟪v p, f3D p ξ₃⟫_ℝ + ⟪φ p, ξ₃ • f3D p ξ₃⟫_ℝ) * sqrtA := by
    ext ξ₃
    simp only [inner_add_right, real_inner_smul_right, real_inner_comm]
  rw [hexp, integral_mul_const]
  have hi0 : IntegrableOn (fun ξ₃ : ℝ ↦ ⟪v p, f3D p ξ₃⟫_ℝ) (thicknessInterval τ) :=
    (innerSL ℝ (v p)).integrable_comp hf0
  have hi1 : IntegrableOn (fun ξ₃ : ℝ ↦ ⟪φ p, ξ₃ • f3D p ξ₃⟫_ℝ) (thicknessInterval τ) :=
    (innerSL ℝ (φ p)).integrable_comp hf1
  rw [integral_add hi0 hi1]
  have hleft :
      (∫ ξ₃ in thicknessInterval τ, ⟪v p, f3D p ξ₃⟫_ℝ) = ⟪shellBodyForce τ f3D p, v p⟫_ℝ := by
    rw [real_inner_comm, shellBodyForce_def]
    exact ContinuousLinearMap.integral_comp_comm (innerSL ℝ (v p)) hf0
  have hright :
      (∫ ξ₃ in thicknessInterval τ, ⟪φ p, ξ₃ • f3D p ξ₃⟫_ℝ) =
        ⟪shellBodyMoment τ f3D p, φ p⟫_ℝ := by
    rw [real_inner_comm, shellBodyMoment_def]
    exact ContinuousLinearMap.integral_comp_comm (innerSL ℝ (φ p)) hf1
  rw [hleft, hright]

/-- **Surface traction algebraic identity (`\eqref{eq: surface_tractions}`,
`Article.tex:1245-1254`):** top/bottom face terms reduce to `f₂ · v + m₂ · φ`, and side
thickness integrals reduce to `h · v + n · φ`. -/
theorem surfaceTraction_face_and_side_reduction (τ : ℝ)
    (hPlus hMinus : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (h0 : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 3))
    {p : EuclideanSpace ℝ (Fin 2)}
    (hh0 : IntegrableOn (h0 p) (thicknessInterval τ))
    (hh1 : IntegrableOn (fun ξ₃ ↦ ξ₃ • h0 p ξ₃) (thicknessInterval τ))
    (v φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    (⟪hMinus p, v p - (τ / 2) • φ p⟫_ℝ + ⟪hPlus p, v p + (τ / 2) • φ p⟫_ℝ =
        ⟪shellFaceForce hPlus hMinus p, v p⟫_ℝ + ⟪shellFaceMoment τ hPlus hMinus p, φ p⟫_ℝ) ∧
      ((∫ ξ₃ in thicknessInterval τ, ⟪h0 p ξ₃, v p + ξ₃ • φ p⟫_ℝ) =
        ⟪shellSideForce τ h0 p, v p⟫_ℝ + ⟪shellSideMoment τ h0 p, φ p⟫_ℝ) := by
  refine ⟨?_, ?_⟩
  · simp only [shellFaceForce_def, shellFaceMoment_def, inner_sub_right, inner_add_right,
      inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_right]
    ring
  · have hb := thickness_bodyForce_reduction τ h0 hh0 hh1 v φ 1
    simpa only [mul_one, shellBodyForce_def, shellBodyMoment_def,
      shellSideForce_def, shellSideMoment_def] using hb

/-- Reissner–Mindlin internal stiffness bilinear form `a(u, v)` (`\eqref{eq: bilinear_form_a}`,
`Article.tex:301`). -/
def rmInternalBilinear (alphas τ lam mu : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (F u θ v φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ p in S, rmInternalPointwise alphas τ lam mu F u θ v φ p * surfaceAreaElement F p

/-- Reissner–Mindlin inertia bilinear form `b(ü, v)` (`\eqref{eq: bilinear_b}`,
`Article.tex:302`). -/
def rmInertiaBilinear (rhou rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2)))
    (F uddot thddot v φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ p in S,
    (rhou p * ⟪uddot p, v p⟫_ℝ + rhotheta p * ⟪thddot p, φ p⟫_ℝ) * surfaceAreaElement F p

/-- Reissner–Mindlin external load functional `F(v)` (`\eqref{eq: linear_form_F}`,
`Article.tex:303`) integrated over `S` against `√a dS` and over `∂S_N` against measure `μ_bd`. -/
def rmLoadFunctional (S dSN : Set (EuclideanSpace ℝ (Fin 2)))
    (μ_bd : Measure (EuclideanSpace ℝ (Fin 2)))
    (F f m h n v φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∫ p in S, (⟪f p, v p⟫_ℝ + ⟪m p, φ p⟫_ℝ) * surfaceAreaElement F p) +
    ∫ p in dSN, (⟪h p, v p⟫_ℝ + ⟪n p, φ p⟫_ℝ) * surfaceAreaElement F p ∂μ_bd

theorem rmInternalBilinear_def (alphas τ lam mu : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (F u θ v φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    rmInternalBilinear alphas τ lam mu S F u θ v φ =
      ∫ p in S, rmInternalPointwise alphas τ lam mu F u θ v φ p * surfaceAreaElement F p := by
  rfl

theorem rmInertiaBilinear_def (rhou rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ)
    (S : Set (EuclideanSpace ℝ (Fin 2)))
    (F uddot thddot v φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    rmInertiaBilinear rhou rhotheta S F uddot thddot v φ =
      ∫ p in S,
        (rhou p * ⟪uddot p, v p⟫_ℝ + rhotheta p * ⟪thddot p, φ p⟫_ℝ) *
          surfaceAreaElement F p := by
  rfl

theorem rmLoadFunctional_def (S dSN : Set (EuclideanSpace ℝ (Fin 2)))
    (μ_bd : Measure (EuclideanSpace ℝ (Fin 2)))
    (F f m h n v φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    rmLoadFunctional S dSN μ_bd F f m h n v φ =
      (∫ p in S, (⟪f p, v p⟫_ℝ + ⟪m p, φ p⟫_ℝ) * surfaceAreaElement F p) +
        ∫ p in dSN, (⟪h p, v p⟫_ℝ + ⟪n p, φ p⟫_ℝ) * surfaceAreaElement F p ∂μ_bd := by
  rfl

/-- Symmetry of the Reissner–Mindlin internal stiffness bilinear form `a(u, v) = a(v, u)`. -/
theorem rmInternalBilinear_symm (alphas τ lam mu : ℝ) (S : Set (EuclideanSpace ℝ (Fin 2)))
    (F u θ v φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    rmInternalBilinear alphas τ lam mu S F u θ v φ =
      rmInternalBilinear alphas τ lam mu S F v φ u θ := by
  simp only [rmInternalBilinear_def]
  have hfun :
      (fun p ↦ rmInternalPointwise alphas τ lam mu F u θ v φ p * surfaceAreaElement F p) =
        fun p ↦ rmInternalPointwise alphas τ lam mu F v φ u θ p * surfaceAreaElement F p := by
    ext p
    congr 1
    have hMaj := hasMajorSymm_shellElasticityTensor lam mu F p
    rw [hasMajorSymm_iff] at hMaj
    have ha01 : invFirstFundForm F p 1 0 = invFirstFundForm F p 0 1 :=
      invFirstFundForm_symm F p 1 0
    simp only [rmInternalPointwise_def, generalizedMembraneStress_apply,
      generalizedBendingStress_apply, generalizedShearStress_apply, membraneElasticityTensor_apply,
      bendingElasticityTensor_apply, Fin.sum_univ_two]
    simp only [hMaj 0 0 0 1, hMaj 0 0 1 0, hMaj 0 0 1 1, hMaj 0 1 1 0, hMaj 0 1 1 1,
      hMaj 1 0 1 1, ha01]
    ring
  rw [hfun]

/-- Two-dimensional Reissner–Mindlin weak variational problem
`b(u, v) + a(u, v) = F(v)` (`\eqref{eq: variational_problem}`, `Article.tex:296`). -/
def IsRMVariationalSolution (alphas τ lam mu : ℝ)
    (rhou rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ)
    (S dSN : Set (EuclideanSpace ℝ (Fin 2))) (μ_bd : Measure (EuclideanSpace ℝ (Fin 2)))
    (F f m h n u θ uddot thddot : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (V : Set ((EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) ×
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)))) : Prop :=
  (u, θ) ∈ V ∧
    ∀ v φ, (v, φ) ∈ V →
      rmInertiaBilinear rhou rhotheta S F uddot thddot v φ +
          rmInternalBilinear alphas τ lam mu S F u θ v φ =
        rmLoadFunctional S dSN μ_bd F f m h n v φ

theorem isRMVariationalSolution_iff (alphas τ lam mu : ℝ)
    (rhou rhotheta : EuclideanSpace ℝ (Fin 2) → ℝ)
    (S dSN : Set (EuclideanSpace ℝ (Fin 2))) (μ_bd : Measure (EuclideanSpace ℝ (Fin 2)))
    (F f m h n u θ uddot thddot : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (V : Set ((EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) ×
      (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)))) :
    IsRMVariationalSolution alphas τ lam mu rhou rhotheta S dSN μ_bd F f m h n u θ uddot thddot V ↔
      (u, θ) ∈ V ∧
        ∀ v φ, (v, φ) ∈ V →
          rmInertiaBilinear rhou rhotheta S F uddot thddot v φ +
              rmInternalBilinear alphas τ lam mu S F u θ v φ =
            rmLoadFunctional S dSN μ_bd F f m h n v φ :=
  Iff.rfl

end VariationalProblem

end Papers.arxiv_2509_00522
