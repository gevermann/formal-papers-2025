module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bauer, Alice Le Brigant, Cy Maor,
   "A Riemannian viewpoint on the Amari-Cencov α-connections and Proudman-Johnson equations",
   arXiv:2508.00371 (v1), https://arxiv.org/abs/2508.00371v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00371.ExponentialFamily
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# One-Dimensional Gaussian Natural Exponential Family Witness

Unconditional instantiation of the two-dimensional exponential-family metricity dichotomy
(`Papers.arxiv_2508_00371.ExponentialFamily`) on the one-dimensional normal natural exponential
family (`\theta \in \{\theta \in \mathbb{R}^2 \mid \theta_1 < 0\}`), formalized under standard Lean
axioms for `arXiv:2508.00371v1` (`alpha_v2.tex`, Section 4.3):
- `gaussianNatDomain`, `gaussianNatBase`, `gaussianNatStat`, `gaussianNatLogPart`
- `integral_expFamilyDensity_gaussianNat`
- `posDef_paramFisherRao_gaussianNat`
- `coordCurvature_gaussianNat_ne_zero`
- `exists_isLeviCivitaCoord_gaussianNat_iff`

## Formalization Notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_00371

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix

section GaussianWitness

/-- Natural parameter domain `\{\theta \in \mathbb{R}^2 \mid \theta_1 < 0\}` of the normal
exponential family. -/
@[expose] def gaussianNatDomain : Set (Fin 2 → ℝ) := {θ : Fin 2 → ℝ | θ 1 < 0}

@[simp, grind =] theorem mem_gaussianNatDomain_iff (θ : Fin 2 → ℝ) :
    θ ∈ gaussianNatDomain ↔ θ 1 < 0 := Iff.rfl

/-- Base log-density `h(x) = 0` of the one-dimensional normal exponential family. -/
@[expose] def gaussianNatBase (_ : Fin 1 → ℝ) : ℝ := 0

@[simp, grind =] theorem gaussianNatBase_apply (x : Fin 1 → ℝ) : gaussianNatBase x = 0 := rfl

/-- Sufficient statistic `\varphi(x) = (x_0, x_0^2)` of the normal exponential family. -/
@[expose] def gaussianNatStat (x : Fin 1 → ℝ) : Fin 2 → ℝ := ![x 0, (x 0) ^ 2]

@[simp, grind =] theorem gaussianNatStat_apply_zero (x : Fin 1 → ℝ) :
    gaussianNatStat x 0 = x 0 := rfl

@[simp, grind =] theorem gaussianNatStat_apply_one (x : Fin 1 → ℝ) :
    gaussianNatStat x 1 = (x 0) ^ 2 := rfl

/-- Log-partition `F(\theta) = -\theta_0^2 / (4 \theta_1) - \frac{1}{2} \log(-\theta_1 / \pi)` of
the one-dimensional normal exponential family on `gaussianNatDomain`. -/
@[expose] def gaussianNatLogPart (θ : Fin 2 → ℝ) : ℝ :=
  -(θ 0) ^ 2 / (4 * θ 1) - (1 / 2) * Real.log (-θ 1 / Real.pi)

@[simp, grind =] theorem gaussianNatLogPart_apply (θ : Fin 2 → ℝ) :
    gaussianNatLogPart θ = -(θ 0) ^ 2 / (4 * θ 1) - (1 / 2) * Real.log (-θ 1 / Real.pi) := rfl

/-- Openness of `gaussianNatDomain`. -/
theorem isOpen_gaussianNatDomain : IsOpen gaussianNatDomain :=
  isOpen_lt (continuous_apply 1) continuous_const

/-- Smoothness (`C^n`) of `gaussianNatLogPart` on `gaussianNatDomain`. -/
theorem contDiffOn_gaussianNatLogPart {m : ℕ∞ω} :
    ContDiffOn ℝ m gaussianNatLogPart gaussianNatDomain :=
  ((((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).pow 2).neg.contDiffOn).div
    ((contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)).contDiffOn)
    fun θ hθ ↦ mul_ne_zero (by norm_num) (mem_gaussianNatDomain_iff θ |>.mp hθ).ne).sub
    (contDiffOn_const.mul ((((contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).neg.div_const
      Real.pi).contDiffOn).log fun θ hθ ↦
      div_ne_zero (neg_ne_zero.mpr (mem_gaussianNatDomain_iff θ |>.mp hθ).ne) Real.pi_ne_zero))

/-- Normalization `\int p(x, \theta)\,dx = 1` of the one-dimensional normal exponential family on
`gaussianNatDomain`. -/
theorem integral_expFamilyDensity_gaussianNat {θ : Fin 2 → ℝ} (hθ : θ ∈ gaussianNatDomain) :
    ∫ x : Fin 1 → ℝ,
      expFamilyDensity gaussianNatBase gaussianNatStat gaussianNatLogPart x θ = 1 := by
  rw [mem_gaussianNatDomain_iff] at hθ
  let b := -θ 1; have hb : 0 < b := neg_pos.mpr hθ; let μ := θ 0 / (2 * b)
  have hfactor : ∀ x : Fin 1 → ℝ,
      expFamilyDensity gaussianNatBase gaussianNatStat gaussianNatLogPart x θ =
        ∏ i : Fin 1, √(b / Real.pi) * Real.exp (-b * (x i - μ) ^ 2) := fun x ↦ by
    rw [Fin.prod_univ_one, expFamilyDensity_apply, gaussianNatBase_apply, Fin.sum_univ_two,
      gaussianNatStat_apply_zero, gaussianNatStat_apply_one, gaussianNatLogPart_apply,
      show √(b / Real.pi) = Real.exp ((1 / 2) * Real.log (-θ 1 / Real.pi)) by
        rw [show (1 / 2 : ℝ) * Real.log (-θ 1 / Real.pi) = Real.log (b / Real.pi) / 2 by ring,
          Real.exp_half, Real.exp_log (div_pos hb Real.pi_pos)], ← Real.exp_add]
    congr 1; dsimp [b, μ]; field_simp [hb.ne', hθ.ne]; ring
  simp_rw [hfactor]
  rw [MeasureTheory.integral_fin_nat_prod_volume_eq_prod (n := 1)
    (fun _ y ↦ √(b / Real.pi) * Real.exp (-b * (y - μ) ^ 2)), Fin.prod_univ_one,
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-b * y ^ 2)) μ,
    integral_gaussian b, ← Real.sqrt_mul (div_pos hb Real.pi_pos).le,
    show (b / Real.pi) * (Real.pi / b) = 1 by field_simp [hb.ne', Real.pi_ne_zero], Real.sqrt_one]

private lemma diffAt_proj (j : Fin 2) (θ : Fin 2 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ y j) θ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).differentiableAt

private lemma diffAt_fun_div {f g : (Fin 2 → ℝ) → ℝ} {θ : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) (hg0 : g θ ≠ 0) :
    DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ f y / g y) θ := by
  have hinv : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ (g y)⁻¹) θ :=
    ((hasDerivAt_inv hg0).comp_hasFDerivAt θ hg.hasFDerivAt).differentiableAt
  rw [show (fun y : Fin 2 → ℝ ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ from
    funext fun _ ↦ div_eq_mul_inv _ _]
  exact hf.mul hinv

private lemma diffAt_fun_log {f : (Fin 2 → ℝ) → ℝ} {θ : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f θ) (hf0 : f θ ≠ 0) :
    DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ Real.log (f y)) θ :=
  ((Real.hasDerivAt_log hf0).comp_hasFDerivAt θ hf.hasFDerivAt).differentiableAt

private lemma pd_sq_coord (i j : Fin 2) (θ : Fin 2 → ℝ) :
    partialDeriv i (fun y : Fin 2 → ℝ ↦ (y j) ^ 2) θ = 2 * θ j * (if i = j then 1 else 0) := by
  rw [show (fun y : Fin 2 → ℝ ↦ (y j) ^ 2) = fun y ↦ y j * y j from funext fun y ↦ sq (y j),
    partialDeriv_mul i (diffAt_proj j θ) (diffAt_proj j θ), partialDeriv_coord]; ring

private lemma pd_cube_coord (i j : Fin 2) (θ : Fin 2 → ℝ) :
    partialDeriv i (fun y : Fin 2 → ℝ ↦ (y j) ^ 3) θ =
      3 * (θ j) ^ 2 * (if i = j then 1 else 0) := by
  have hd2 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ (y j) ^ 2) θ := (diffAt_proj j θ).pow 2
  rw [show (fun y : Fin 2 → ℝ ↦ (y j) ^ 3) = fun y ↦ (y j) ^ 2 * y j from funext fun y ↦ by ring,
    partialDeriv_mul i hd2 (diffAt_proj j θ), pd_sq_coord, partialDeriv_coord]; ring

private lemma pd_gaussianNatLogPart (k : Fin 2) {θ : Fin 2 → ℝ} (hθ : θ ∈ gaussianNatDomain) :
    partialDeriv k gaussianNatLogPart θ =
      if k = 0 then -θ 0 / (2 * θ 1) else (θ 0) ^ 2 / (4 * (θ 1) ^ 2) - 1 / (2 * θ 1) := by
  have hθlt := (mem_gaussianNatDomain_iff θ).mp hθ
  have hd0s : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ -(y 0) ^ 2) θ :=
    ((diffAt_proj 0 θ).pow 2).neg
  have hd1m : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ 4 * y 1) θ := (diffAt_proj 1 θ).const_mul 4
  have hd1n : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ -y 1) θ := (diffAt_proj 1 θ).neg
  have hd1p := diffAt_fun_div hd1n (differentiableAt_const Real.pi) Real.pi_ne_zero
  have h4ne : (4 * θ 1 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hθlt.ne
  have hpne : (-θ 1 / Real.pi : ℝ) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hθlt.ne) Real.pi_ne_zero
  rw [show gaussianNatLogPart =
      fun y ↦ -(y 0) ^ 2 / (4 * y 1) - (1 / 2) * Real.log (-y 1 / Real.pi) from rfl,
    partialDeriv_sub k (diffAt_fun_div hd0s hd1m h4ne) ((diffAt_fun_log hd1p hpne).const_mul _),
    partialDeriv_div k hd0s hd1m h4ne, partialDeriv_neg, pd_sq_coord, partialDeriv_const_mul,
    partialDeriv_coord, partialDeriv_const_mul, partialDeriv_log k hd1p hpne,
    partialDeriv_div k hd1n (differentiableAt_const Real.pi) Real.pi_ne_zero,
    partialDeriv_neg, partialDeriv_coord, partialDeriv_const]
  fin_cases k <;> simp <;> field_simp [hθlt.ne, Real.pi_ne_zero]; ring

private lemma pd2_gaussianNatLogPart {θ : Fin 2 → ℝ} (hθ : θ ∈ gaussianNatDomain) :
    partialDeriv 0 (partialDeriv 0 gaussianNatLogPart) θ = -1 / (2 * θ 1) ∧
    partialDeriv 0 (partialDeriv 1 gaussianNatLogPart) θ = θ 0 / (2 * (θ 1) ^ 2) ∧
    partialDeriv 1 (partialDeriv 1 gaussianNatLogPart) θ =
      -(θ 0) ^ 2 / (2 * (θ 1) ^ 3) + 1 / (2 * (θ 1) ^ 2) := by
  have hθlt := (mem_gaussianNatDomain_iff θ).mp hθ
  have hd0n : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ -y 0) θ := (diffAt_proj 0 θ).neg
  have hd0s : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ (y 0) ^ 2) θ := (diffAt_proj 0 θ).pow 2
  have hd1m : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ 2 * y 1) θ := (diffAt_proj 1 θ).const_mul 2
  have hd1s : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ 4 * (y 1) ^ 2) θ :=
    ((diffAt_proj 1 θ).pow 2).const_mul 4
  have h2ne : (2 * θ 1 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hθlt.ne
  have h4sqne : (4 * (θ 1) ^ 2 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hθlt.ne)
  have hnhds := isOpen_gaussianNatDomain.mem_nhds hθ
  have h1_step : ∀ j : Fin 2, partialDeriv j (partialDeriv 1 gaussianNatLogPart) θ =
      ((2 * θ 0 * (if j = 0 then 1 else 0)) * (4 * (θ 1) ^ 2) -
        (θ 0) ^ 2 * (4 * (2 * θ 1 * (if j = 1 then 1 else 0)))) / (4 * (θ 1) ^ 2) ^ 2 -
      (0 * (2 * θ 1) - 1 * (2 * (if j = 1 then 1 else 0))) / (2 * θ 1) ^ 2 := fun j ↦ by
    rw [partialDeriv_congr_eventuallyEq j (Filter.eventuallyEq_of_mem hnhds fun _ hy ↦ by
        rw [pd_gaussianNatLogPart 1 hy, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]),
      partialDeriv_sub j (diffAt_fun_div hd0s hd1s h4sqne)
        (diffAt_fun_div (differentiableAt_const (1 : ℝ)) hd1m h2ne),
      partialDeriv_div j hd0s hd1s h4sqne,
      partialDeriv_div j (differentiableAt_const (1 : ℝ)) hd1m h2ne,
      pd_sq_coord, partialDeriv_const_mul, pd_sq_coord, partialDeriv_const,
      partialDeriv_const_mul, partialDeriv_coord]
  refine ⟨?_, by rw [h1_step 0]; simp; field_simp [hθlt.ne]; ring,
    by rw [h1_step 1]; simp; field_simp [hθlt.ne]; ring⟩
  rw [partialDeriv_congr_eventuallyEq 0 (Filter.eventuallyEq_of_mem hnhds fun _ hy ↦ by
      rw [pd_gaussianNatLogPart 0 hy, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]),
    partialDeriv_div 0 hd0n hd1m h2ne, partialDeriv_neg, partialDeriv_coord,
    partialDeriv_const_mul, partialDeriv_coord]; simp; field_simp [hθlt.ne]

private lemma gaussianNatStat_measurable (m : Fin 2) :
    Measurable (fun x : Fin 1 → ℝ ↦ gaussianNatStat x m) := by
  fin_cases m; exacts [measurable_pi_apply 0, (measurable_pi_apply 0).pow_const 2]

private lemma paramFisherRao_gaussianNat_entries {θ : Fin 2 → ℝ} (hθ : θ ∈ gaussianNatDomain) :
    let G := paramFisherRao
      (expFamilyDensity gaussianNatBase gaussianNatStat gaussianNatLogPart) θ
    G 0 0 = -1 / (2 * θ 1) ∧ G 0 1 = θ 0 / (2 * (θ 1) ^ 2) ∧ G 1 0 = θ 0 / (2 * (θ 1) ^ 2) ∧
    G 1 1 = -(θ 0) ^ 2 / (2 * (θ 1) ^ 3) + 1 / (2 * (θ 1) ^ 2) := by
  have h2 := pd2_gaussianNatLogPart hθ
  have hG_eq := fun i j ↦ paramFisherRao_expFamily isOpen_gaussianNatDomain measurable_const
    gaussianNatStat_measurable contDiffOn_gaussianNatLogPart
    (fun _ h ↦ integral_expFamilyDensity_gaussianNat h) hθ i j
  exact ⟨(hG_eq 0 0).trans h2.1, (hG_eq 0 1).trans h2.2.1,
    (congrFun (congrFun (paramFisherRao_isSymm _ θ) 0) 1).trans ((hG_eq 0 1).trans h2.2.1),
    (hG_eq 1 1).trans h2.2.2⟩

/-- Positive definiteness of the Fisher–Rao metric on the one-dimensional normal exponential
family over `gaussianNatDomain`. -/
theorem posDef_paramFisherRao_gaussianNat {θ : Fin 2 → ℝ} (hθ : θ ∈ gaussianNatDomain) :
    (paramFisherRao
      (expFamilyDensity gaussianNatBase gaussianNatStat gaussianNatLogPart) θ).PosDef := by
  let G := paramFisherRao (expFamilyDensity gaussianNatBase gaussianNatStat gaussianNatLogPart) θ
  have hθlt := (mem_gaussianNatDomain_iff θ).mp hθ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (paramFisherRao_isSymm _ θ)) fun v hv ↦ ?_
  rcases paramFisherRao_gaussianNat_entries hθ with ⟨hG00, hG01, hG10, hG11⟩
  rw [show star v ⬝ᵥ (G *ᵥ v) =
      (-1 / (2 * θ 1)) * (v 0 - (θ 0 / θ 1) * v 1) ^ 2 + (1 / (2 * (θ 1) ^ 2)) * (v 1) ^ 2 by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, G]
    rw [hG00, hG01, hG10, hG11]; field_simp [hθlt.ne]; ring]
  have hc1 : 0 < -1 / (2 * θ 1) := div_pos_of_neg_of_neg (by norm_num) (by linarith)
  have hc2 : 0 < 1 / (2 * (θ 1) ^ 2) :=
    div_pos one_pos (mul_pos two_pos (sq_pos_of_ne_zero hθlt.ne))
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (funext fun i ↦ by fin_cases i <;> simp [hv0, hv1])
    rw [hv1, mul_zero, sub_zero, zero_pow two_ne_zero, mul_zero, add_zero]
    exact mul_pos hc1 (sq_pos_of_ne_zero hv0)
  · linarith [mul_nonneg hc1.le (sq_nonneg (v 0 - (θ 0 / θ 1) * v 1)),
      mul_pos hc2 (sq_pos_of_ne_zero hv1)]

/-- Non-flatness of the Fisher–Rao metric of the one-dimensional normal exponential family at
`\theta_0 = (0, -1/2)`. -/
theorem coordCurvature_gaussianNat_ne_zero :
    let θ₀ : Fin 2 → ℝ := ![0, -1 / 2]
    θ₀ ∈ gaussianNatDomain ∧ coordCurvature (paramAlphaChristoffelSecond 0
      (expFamilyDensity gaussianNatBase gaussianNatStat gaussianNatLogPart)) θ₀ 0 1 1 0 ≠ 0 := by
  let θ₀ : Fin 2 → ℝ := ![0, -1 / 2]
  let G := paramFisherRao (expFamilyDensity gaussianNatBase gaussianNatStat gaussianNatLogPart) θ₀
  have hθ₀ : θ₀ ∈ gaussianNatDomain := by rw [mem_gaussianNatDomain_iff]; norm_num [θ₀]
  refine ⟨hθ₀, ?_⟩
  change coordCurvature (paramAlphaChristoffelSecond 0
    (expFamilyDensity gaussianNatBase gaussianNatStat gaussianNatLogPart)) θ₀ 0 1 1 0 ≠ 0
  rw [coordCurvature_expFamily 0 (h := gaussianNatBase) isOpen_gaussianNatDomain
    measurable_const gaussianNatStat_measurable contDiffOn_gaussianNatLogPart
    (fun _ h ↦ integral_expFamilyDensity_gaussianNat h)
    (fun _ h ↦ posDef_paramFisherRao_gaussianNat h) hθ₀ 0 1 1 0]
  rcases paramFisherRao_gaussianNat_entries hθ₀ with ⟨hG00, hG01, hG10, hG11⟩
  have hG00' : G 0 0 = 1 := by dsimp only [G]; rw [hG00]; norm_num [θ₀]
  have hG01' : G 0 1 = 0 := by dsimp only [G]; rw [hG01]; norm_num [θ₀]
  have hG10' : G 1 0 = 0 := by dsimp only [G]; rw [hG10]; norm_num [θ₀]
  have hG11' : G 1 1 = 2 := by dsimp only [G]; rw [hG11]; norm_num [θ₀]
  have hdet : G.det = 2 := by
    rw [Matrix.det_fin_two, hG00', hG01', hG10', hG11']; norm_num
  have hmul := Matrix.mul_nonsing_inv G (Ne.isUnit (by rw [hdet]; norm_num))
  have hinv_entry (a b : Fin 2) :
      (G * G⁻¹) a b = (if a = 0 then G⁻¹ 0 b else 2 * G⁻¹ 1 b) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases a
    · change G 0 0 * G⁻¹ 0 b + G 0 1 * G⁻¹ 1 b = G⁻¹ 0 b
      rw [hG00', hG01']; ring
    · change G 1 0 * G⁻¹ 0 b + G 1 1 * G⁻¹ 1 b = 2 * G⁻¹ 1 b
      rw [hG10', hG11']; ring
  have h00inv : G⁻¹ 0 0 = 1 := by
    have h := congrFun (congrFun hmul 0) 0; rw [hinv_entry] at h; simpa using h
  have h01inv : G⁻¹ 0 1 = 0 := by
    have h := congrFun (congrFun hmul 0) 1; rw [hinv_entry] at h; simpa using h
  have h10inv : G⁻¹ 1 0 = 0 := by
    have h := congrFun (congrFun hmul 1) 0; rw [hinv_entry] at h; simpa using h
  have h11inv : G⁻¹ 1 1 = 1 / 2 := by
    have h := congrFun (congrFun hmul 1) 1; rw [hinv_entry] at h; simp at h; linarith
  have hd0ns : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ -(y 0) ^ 2) θ₀ :=
    ((diffAt_proj 0 θ₀).pow 2).neg
  have hd1c : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ 2 * (y 1) ^ 3) θ₀ :=
    ((diffAt_proj 1 θ₀).pow 3).const_mul 2
  have hd1s : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ 2 * (y 1) ^ 2) θ₀ :=
    ((diffAt_proj 1 θ₀).pow 2).const_mul 2
  have hd1m : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ 2 * y 1) θ₀ := (diffAt_proj 1 θ₀).const_mul 2
  have hnhds := isOpen_gaussianNatDomain.mem_nhds hθ₀
  have hpd_10 : ∀ y ∈ gaussianNatDomain,
      partialDeriv 1 (partialDeriv 0 gaussianNatLogPart) y = y 0 / (2 * (y 1) ^ 2) := by
    intro y hy
    have hylt := (mem_gaussianNatDomain_iff y).mp hy
    have hy2 : (2 * y 1 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hylt.ne
    rw [partialDeriv_congr_eventuallyEq 1 (Filter.eventuallyEq_of_mem
        (isOpen_gaussianNatDomain.mem_nhds hy) fun _ hz ↦ by
        rw [pd_gaussianNatLogPart 0 hz, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]),
      partialDeriv_div (f := fun x : Fin 2 → ℝ ↦ -x 0) (g := fun x : Fin 2 → ℝ ↦ 2 * x 1) 1
        (diffAt_proj 0 y).neg ((diffAt_proj 1 y).const_mul 2) hy2,
      partialDeriv_neg, partialDeriv_coord, partialDeriv_const_mul, partialDeriv_coord]
    simp; field_simp [hylt.ne]
  have h00_step (j : Fin 2) :
      partialDeriv j (partialDeriv 0 (partialDeriv 0 gaussianNatLogPart)) θ₀ =
        if j = 0 then 0 else 2 := by
    rw [partialDeriv_congr_eventuallyEq j (Filter.eventuallyEq_of_mem hnhds fun _ hy ↦
        (pd2_gaussianNatLogPart hy).1),
      partialDeriv_div j (differentiableAt_const (-1 : ℝ)) hd1m (by norm_num [θ₀]),
      partialDeriv_const, partialDeriv_const_mul, partialDeriv_coord]
    fin_cases j <;> norm_num [θ₀]
  have h01_step (j : Fin 2) :
      partialDeriv j (partialDeriv 0 (partialDeriv 1 gaussianNatLogPart)) θ₀ =
        if j = 0 then 2 else 0 := by
    rw [partialDeriv_congr_eventuallyEq j (Filter.eventuallyEq_of_mem hnhds fun _ hy ↦
        (pd2_gaussianNatLogPart hy).2.1),
      partialDeriv_div j (diffAt_proj 0 θ₀) hd1s (by norm_num [θ₀]),
      partialDeriv_coord, partialDeriv_const_mul, pd_sq_coord]
    fin_cases j <;> norm_num [θ₀]
  have h10_step (j : Fin 2) :
      partialDeriv j (partialDeriv 1 (partialDeriv 0 gaussianNatLogPart)) θ₀ =
        if j = 0 then 2 else 0 := by
    rw [partialDeriv_congr_eventuallyEq j (Filter.eventuallyEq_of_mem hnhds fun _ hy ↦
        hpd_10 _ hy),
      partialDeriv_div j (diffAt_proj 0 θ₀) hd1s (by norm_num [θ₀]),
      partialDeriv_coord, partialDeriv_const_mul, pd_sq_coord]
    fin_cases j <;> norm_num [θ₀]
  have h11_step (j : Fin 2) :
      partialDeriv j (partialDeriv 1 (partialDeriv 1 gaussianNatLogPart)) θ₀ =
        if j = 0 then 0 else 8 := by
    rw [partialDeriv_congr_eventuallyEq j (Filter.eventuallyEq_of_mem hnhds fun _ hy ↦
        (pd2_gaussianNatLogPart hy).2.2),
      partialDeriv_add j (diffAt_fun_div hd0ns hd1c (by norm_num [θ₀]))
        (diffAt_fun_div (differentiableAt_const (1 : ℝ)) hd1s (by norm_num [θ₀])),
      partialDeriv_div j hd0ns hd1c (by norm_num [θ₀]),
      partialDeriv_div j (differentiableAt_const (1 : ℝ)) hd1s (by norm_num [θ₀]),
      partialDeriv_neg, pd_sq_coord, partialDeriv_const_mul, pd_cube_coord,
      partialDeriv_const, partialDeriv_const_mul, pd_sq_coord]
    fin_cases j <;> norm_num [θ₀]
  simp only [Fin.sum_univ_two, G, h00inv, h01inv, h10inv, h11inv,
    h00_step 0, h00_step 1, h01_step 0, h01_step 1,
    h10_step 0, h10_step 1, h11_step 0, h11_step 1]
  norm_num

/-- Unconditional metricity dichotomy on the one-dimensional normal exponential family
(`n = 1`, `d = 2`): `\nabla^{(\alpha)}` is Levi-Civita for some `C²` Riemannian metric on
`gaussianNatDomain` if and only if `\alpha \in \{-1, 0, 1\}`. -/
theorem exists_isLeviCivitaCoord_gaussianNat_iff (α : ℝ) :
    (∃ g : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ,
      IsLeviCivitaCoord gaussianNatDomain g (paramAlphaChristoffelSecond α
        (expFamilyDensity gaussianNatBase gaussianNatStat gaussianNatLogPart))) ↔
      α = -1 ∨ α = 0 ∨ α = 1 :=
  exists_isLeviCivitaCoord_expFamily_two_iff α isOpen_gaussianNatDomain measurable_const
    gaussianNatStat_measurable contDiffOn_gaussianNatLogPart
    (fun _ h ↦ integral_expFamilyDensity_gaussianNat h)
    (fun _ h ↦ posDef_paramFisherRao_gaussianNat h)
    ⟨![0, -1 / 2], coordCurvature_gaussianNat_ne_zero.1, 0, 1, 1, 0,
      coordCurvature_gaussianNat_ne_zero.2⟩

end GaussianWitness

end Papers.arxiv_2508_00371

end
