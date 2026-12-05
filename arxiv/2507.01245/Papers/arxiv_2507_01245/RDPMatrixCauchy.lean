module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wisdom Kwame Attipoe, Andreas Kleefeld,
   Emmanuel Asante-Asamani, "A fourth-order exponential time differencing scheme with real and
   distinct poles rational approximation for solving non-linear reaction-diffusion systems",
   arXiv:2507.01245 (v1), https://arxiv.org/abs/2507.01245v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01245.RDPRational
public import PaperLib.Analysis.Matrix.PrimaryMatrixFunction.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Matrix RDP Rational Approximations and Cauchy Integral Formulas (`arXiv:2507.01245`)

Formalization of the matrix-valued Section 3.2 theory of Attipoe, Kleefeld, and Asante-Asamani,
*A fourth-order exponential time differencing scheme with real and distinct poles rational
approximation for solving non-linear reaction-diffusion systems*
(`ETDRK4RDP_Scheme_Paper.tex`, `arXiv:2507.01245v1`):

- Matrix RDP polynomial-inverse and partial-fraction representations at full and half steps
  (Eqs. `\eqref{eqn2.33}`–`\eqref{eqn2.3331}`) and elementary-symmetric denominator expansion
  (Section 3.3, line 343).
- Counterexample to the missing `1 / 2` factor in printed Eq. `\eqref{eqn2.331122}`.
- General spectrum-enclosing Cauchy integral representations via `Matrix.primaryFun`
  (`primaryFun_evalScalar_eq`, `primaryFun_evalNegScalar_eq`,
  `primaryFun_evalNegScalar_eq_of_isUnit`) without any `‖M‖ < r` operator-norm restriction,
  complemented by explicit circle-contour integral representations
  (`circleIntegral_resolvent_eq`, `circleIntegral_inv_one_add_mul_resolvent_eq`,
  `circleIntegral_evalNegScalar_mul_resolvent_eq`, `circleIntegral_evalScalar_mul_resolvent_eq`,
  `circleIntegral_evalNegScalar_mul_resolvent_witness`) for Eq. `\eqref{cauchy1}`.
-/

@[expose] public section

namespace Papers.arxiv_2507_01245

open Polynomial
open scoped Topology

/-! ### Matrix RDP Approximation and Partial Fractions -/

section MatrixRDP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix denominator product $(I + b_0 M)(I + b_1 M)(I + b_2 M)(I + b_3 M)$ of $R(-M)$
(Eq. (2.33)). -/
def RDPParams.denomNegMatrix (p : RDPParams) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 + p.b 0 • M) * (1 + p.b 1 • M) * (1 + p.b 2 • M) * (1 + p.b 3 • M)

lemma RDPParams.denomNegMatrix_def (p : RDPParams) (M : Matrix ι ι ℝ) :
    p.denomNegMatrix M =
      (1 + p.b 0 • M) * (1 + p.b 1 • M) * (1 + p.b 2 • M) * (1 + p.b 3 • M) := rfl

/-- Matrix numerator polynomial $I + a_1 M + a_2 M^2 + a_3 M^3$ of $R(-M)$ (Eq. (2.33)). -/
def RDPParams.numNegMatrix (p : RDPParams) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 + p.a1 • M + p.a2 • M ^ 2 + p.a3 • M ^ 3

lemma RDPParams.numNegMatrix_def (p : RDPParams) (M : Matrix ι ι ℝ) :
    p.numNegMatrix M = 1 + p.a1 • M + p.a2 • M ^ 2 + p.a3 • M ^ 3 := rfl

/-- Matrix RDP approximation $R(-M) = N(-M) D(-M)^{-1}$ (Eq. (2.33)). -/
noncomputable def RDPParams.evalNegMatrix (p : RDPParams) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  p.numNegMatrix M * (p.denomNegMatrix M)⁻¹

lemma RDPParams.evalNegMatrix_def (p : RDPParams) (M : Matrix ι ι ℝ) :
    p.evalNegMatrix M = p.numNegMatrix M * (p.denomNegMatrix M)⁻¹ := rfl

/-- Partial-fraction evaluation $R_{\mathrm{PF}}(-M) = \sum_{i=0}^3 w_i (I + b_i M)^{-1}$
(Eq. (2.3311)). -/
noncomputable def RDPParams.evalNegMatrixPF (p : RDPParams) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  ∑ i : Fin 4, p.weight i • (1 + p.b i • M)⁻¹

lemma RDPParams.evalNegMatrixPF_def (p : RDPParams) (M : Matrix ι ι ℝ) :
    p.evalNegMatrixPF M = ∑ i : Fin 4, p.weight i • (1 + p.b i • M)⁻¹ := rfl

/-- General matrix partial-fraction decomposition for any degree-3 matrix polynomial divided by
a four-factor product $\prod_{i=0}^3 (I + b_i M)$ with nonzero, pairwise distinct $b_i$ and
invertible factors $I + b_i M$. -/
theorem matrix_poly_deg3_mul_denom_inv_eq_sum {b : Fin 4 → ℝ}
    (hb0 : ∀ i, b i ≠ 0) (hbinj : Function.Injective b)
    (c₀ c₁ c₂ c₃ : ℝ) {M : Matrix ι ι ℝ} (hunit : ∀ i, IsUnit (1 + b i • M)) :
    (c₀ • 1 + c₁ • M + c₂ • M ^ 2 + c₃ • M ^ 3) *
        ((1 + b 0 • M) * (1 + b 1 • M) * (1 + b 2 • M) * (1 + b 3 • M))⁻¹ =
      ∑ i : Fin 4, pfWeight b c₀ c₁ c₂ c₃ i • (1 + b i • M)⁻¹ := by
  let D : Matrix ι ι ℝ := (1 + b 0 • M) * (1 + b 1 • M) * (1 + b 2 • M) * (1 + b 3 • M)
  have hD_unit : IsUnit D := ((hunit 0).mul (hunit 1)).mul (hunit 2) |>.mul (hunit 3)
  have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD_unit
  have haeval_fac : ∀ j : Fin 4,
      Polynomial.aeval M (1 + C (b j) * X) = 1 + b j • M := fun j ↦ by
    simp only [map_add, map_one, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
  have hD_eq : Polynomial.aeval M (∏ j : Fin 4, (1 + C (b j) * X)) = D := by
    rw [Fin.prod_univ_four]
    simp only [map_mul, haeval_fac, D, mul_assoc]
  have hinv_D : ∀ i : Fin 4, (1 + b i • M)⁻¹ * D =
      Polynomial.aeval M (∏ j ∈ Finset.univ.erase i, (1 + C (b j) * X)) := fun i ↦ by
    have hpoly := congrArg (Polynomial.aeval M)
      ((Finset.mul_prod_erase Finset.univ (fun j ↦ 1 + C (b j) * X) (Finset.mem_univ i)).symm)
    rw [hD_eq, map_mul, haeval_fac] at hpoly
    have hFi_det : IsUnit (1 + b i • M).det := (Matrix.isUnit_iff_isUnit_det _).mp (hunit i)
    rw [hpoly, Matrix.nonsing_inv_mul_cancel_left (1 + b i • M) _ hFi_det]
  have hnum := congrArg (Polynomial.aeval M)
    (poly_deg3_eq_sum_partialFraction_num hb0 hbinj c₀ c₁ c₂ c₃)
  have hnumL : Polynomial.aeval M (C c₀ + C c₁ * X + C c₂ * X ^ 2 + C c₃ * X ^ 3) =
      c₀ • 1 + c₁ • M + c₂ • M ^ 2 + c₃ • M ^ 3 := by
    simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
  have hnumR : Polynomial.aeval M (∑ i : Fin 4, C (pfWeight b c₀ c₁ c₂ c₃ i) *
      ∏ j ∈ Finset.univ.erase i, (1 + C (b j) * X)) =
      ∑ i : Fin 4, pfWeight b c₀ c₁ c₂ c₃ i •
        Polynomial.aeval M (∏ j ∈ Finset.univ.erase i, (1 + C (b j) * X)) := by
    simp only [map_sum, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [hnumL, hnumR] at hnum
  have hmul_D : (∑ i : Fin 4, pfWeight b c₀ c₁ c₂ c₃ i • (1 + b i • M)⁻¹) * D =
      c₀ • 1 + c₁ • M + c₂ • M ^ 2 + c₃ • M ^ 3 := by
    rw [Finset.sum_mul, hnum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_mul_assoc, hinv_D i]
  calc
    (c₀ • 1 + c₁ • M + c₂ • M ^ 2 + c₃ • M ^ 3) * D⁻¹
        = (∑ i : Fin 4, pfWeight b c₀ c₁ c₂ c₃ i • (1 + b i • M)⁻¹) * D * D⁻¹ := by
          rw [hmul_D]
    _ = ∑ i : Fin 4, pfWeight b c₀ c₁ c₂ c₃ i • (1 + b i • M)⁻¹ :=
          Matrix.mul_nonsing_inv_cancel_right D _ hD_det

/-- Matrix partial-fraction decomposition (Eq. (2.33) = Eq. (2.3311)). -/
theorem evalNegMatrix_eq_evalNegMatrixPF (p : RDPParams) {M : Matrix ι ι ℝ}
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hunit : ∀ i, IsUnit (1 + p.b i • M)) :
    p.evalNegMatrix M = p.evalNegMatrixPF M := by
  rw [RDPParams.evalNegMatrix_def, RDPParams.numNegMatrix_def, RDPParams.denomNegMatrix_def,
    RDPParams.evalNegMatrixPF_def]
  have h := matrix_poly_deg3_mul_denom_inv_eq_sum hb0 hbinj 1 p.a1 p.a2 p.a3 hunit
  simp only [one_smul, ← weight_eq_pfWeight] at h
  exact h

/-- Explicit half-step matrix expansion of `p.evalNegMatrix ((1 / 2 : ℝ) • M)`. -/
theorem evalNegMatrix_half_eq (p : RDPParams) (M : Matrix ι ι ℝ) :
    p.evalNegMatrix ((1 / 2 : ℝ) • M) =
      (1 + (p.a1 / 2) • M + (p.a2 / 4) • M ^ 2 + (p.a3 / 8) • M ^ 3) *
        ((1 + (p.b 0 / 2) • M) * (1 + (p.b 1 / 2) • M) *
          (1 + (p.b 2 / 2) • M) * (1 + (p.b 3 / 2) • M))⁻¹ := by
  rw [RDPParams.evalNegMatrix_def, RDPParams.numNegMatrix_def, RDPParams.denomNegMatrix_def]
  have hpow2 : ((1 / 2 : ℝ) • M) ^ 2 = (1 / 4 : ℝ) • M ^ 2 := by
    rw [sq, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq M]; norm_num
  have hpow3 : ((1 / 2 : ℝ) • M) ^ 3 = (1 / 8 : ℝ) • M ^ 3 := by
    rw [pow_succ _ 2, hpow2, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ M 2]; norm_num
  rw [hpow2, hpow3]
  simp only [smul_smul, mul_one_div]

/-- Explicit half-step partial-fraction expansion of `p.evalNegMatrixPF ((1 / 2 : ℝ) • M)`. -/
theorem evalNegMatrixPF_half_eq (p : RDPParams) (M : Matrix ι ι ℝ) :
    p.evalNegMatrixPF ((1 / 2 : ℝ) • M) =
      ∑ i : Fin 4, p.weight i • (1 + (p.b i / 2) • M)⁻¹ := by
  rw [RDPParams.evalNegMatrixPF_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; ring_nf

/-- Half-step matrix partial-fraction decomposition (repaired Eq. (2.331122) = Eq. (2.3331)):
all four denominator poles carry the factor `1 / 2`. -/
theorem evalNegMatrix_half_eq_evalNegMatrixPF (p : RDPParams) {M : Matrix ι ι ℝ}
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hunit : ∀ i, IsUnit (1 + (p.b i / 2) • M)) :
    (1 + (p.a1 / 2) • M + (p.a2 / 4) • M ^ 2 + (p.a3 / 8) • M ^ 3) *
        ((1 + (p.b 0 / 2) • M) * (1 + (p.b 1 / 2) • M) *
          (1 + (p.b 2 / 2) • M) * (1 + (p.b 3 / 2) • M))⁻¹ =
      ∑ i : Fin 4, p.weight i • (1 + (p.b i / 2) • M)⁻¹ := by
  have hunit' : ∀ i, IsUnit (1 + p.b i • ((1 / 2 : ℝ) • M)) := fun i ↦ by
    rw [smul_smul]; simpa only [mul_one_div] using hunit i
  have h := evalNegMatrix_eq_evalNegMatrixPF p hb0 hbinj hunit'
  rwa [evalNegMatrix_half_eq, evalNegMatrixPF_half_eq] at h

/-- Expanded elementary-symmetric matrix denominator identity (line 343 of the paper). -/
theorem denomNegMatrix_eq_expanded (p : RDPParams) (M : Matrix ι ι ℝ) :
    p.denomNegMatrix M =
      1 + p.alpha • M + p.beta • M ^ 2 + p.gamma • M ^ 3 + p.rho • M ^ 4 := by
  have h := congrArg (Polynomial.aeval M) (denomNegPoly_eq_expanded p)
  have hL : Polynomial.aeval M p.denomNegPoly = p.denomNegMatrix M := by
    rw [RDPParams.denomNegPoly_def, RDPParams.denomNegMatrix_def, Fin.prod_univ_four]
    simp only [map_add, map_one, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, mul_assoc]
  have hR : Polynomial.aeval M
      (1 + C p.alpha * X + C p.beta * X ^ 2 + C p.gamma * X ^ 3 + C p.rho * X ^ 4) =
      1 + p.alpha • M + p.beta • M ^ 2 + p.gamma • M ^ 3 + p.rho • M ^ 4 := by
    simp only [map_add, map_one, map_mul, map_pow, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [hL, hR] at h
  exact h

end MatrixRDP

/-! ### Cauchy's Integral Formula for Rational Matrix Resolvents (Eq. (224)) -/

section CauchyResolvent

private lemma map_one_add_smul {ι : Type*} [DecidableEq ι] (b : ℝ) (M : Matrix ι ι ℝ) :
    (1 + b • M).map (algebraMap ℝ ℂ) =
      1 + (b : ℂ) • M.map (algebraMap ℝ ℂ) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Complex.coe_algebraMap]
  split_ifs <;> simp

section WithFintype

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isUnit_of_map_complex (A : Matrix ι ι ℝ)
    (hA : IsUnit (A.map (algebraMap ℝ ℂ))) : IsUnit A := by
  have hdetℂ : IsUnit (A.map (algebraMap ℝ ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hA
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  have h0' : (A.map (algebraMap ℝ ℂ)).det = 0 := by
    change (RingHom.mapMatrix (algebraMap ℝ ℂ) A).det = 0
    rw [← RingHom.map_det, h0, map_zero]
  rw [h0'] at hdetℂ
  exact not_isUnit_zero hdetℂ

private lemma map_evalNegMatrixPF (p : RDPParams) {M : Matrix ι ι ℝ}
    (hunit : ∀ i : Fin 4, IsUnit (1 + p.b i • M)) :
    (p.evalNegMatrixPF M).map (algebraMap ℝ ℂ) =
      ∑ i : Fin 4, (p.weight i : ℂ) • (1 + (p.b i : ℂ) • M.map (algebraMap ℝ ℂ))⁻¹ := by
  rw [RDPParams.evalNegMatrixPF_def, Fin.sum_univ_four]
  have hmap_add : ∀ A B : Matrix ι ι ℝ,
      (A + B).map (algebraMap ℝ ℂ) = A.map (algebraMap ℝ ℂ) + B.map (algebraMap ℝ ℂ) :=
    fun A B ↦ by ext r' c'; simp
  have hmap_smul : ∀ (c : ℝ) (A : Matrix ι ι ℝ),
      (c • A).map (algebraMap ℝ ℂ) = (c : ℂ) • A.map (algebraMap ℝ ℂ) :=
    fun c A ↦ by ext r' c'; simp
  have hmap_inv : ∀ i : Fin 4,
      ((1 + p.b i • M)⁻¹).map (algebraMap ℝ ℂ) =
        (1 + (p.b i : ℂ) • M.map (algebraMap ℝ ℂ))⁻¹ := fun i ↦ by
    have hdetℝ : IsUnit (1 + p.b i • M).det := (Matrix.isUnit_iff_isUnit_det _).mp (hunit i)
    have hmul1 : (1 + (p.b i : ℂ) • M.map (algebraMap ℝ ℂ)) *
        ((1 + p.b i • M)⁻¹).map (algebraMap ℝ ℂ) = 1 := by
      rw [← map_one_add_smul]
      change (RingHom.mapMatrix (algebraMap ℝ ℂ)) (1 + p.b i • M) *
        (RingHom.mapMatrix (algebraMap ℝ ℂ)) (1 + p.b i • M)⁻¹ = 1
      rw [← map_mul, Matrix.mul_nonsing_inv _ hdetℝ, map_one]
    exact (Matrix.inv_eq_right_inv hmul1).symm
  simp only [hmap_add, hmap_smul, hmap_inv, Fin.sum_univ_four]

/-! #### General Spectrum-Enclosing Cauchy Integral via `Matrix.primaryFun` -/

private lemma differentiableOn_finset_sum {ι' : Type*} (s : Finset ι') {U : Set ℂ}
    {f : ι' → ℂ → ℂ} (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun z ↦ ∑ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact differentiableOn_const (0 : ℂ)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma primaryFun_finset_sum {ι' : Type*} (s : Finset ι') {U : Set ℂ} {f : ι' → ℂ → ℂ}
    {A : Matrix ι ι ℂ} (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U)
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U) :
    PaperLib.Matrix.primaryFun U (fun z ↦ ∑ i ∈ s, f i z) A =
      ∑ i ∈ s, PaperLib.Matrix.primaryFun U (f i) A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using PaperLib.Matrix.primaryFun_const (0 : ℂ) hU hAU
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs := differentiableOn_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [PaperLib.Matrix.primaryFun_add hU hAU hfi hfs,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma isUnit_smul_matrix {c : ℂ} (hc : c ≠ 0) {X : Matrix ι ι ℂ} (hX : IsUnit X) :
    IsUnit (c • X) := by
  have hcX : c • X = (c • (1 : Matrix ι ι ℂ)) * X := by rw [smul_mul_assoc, one_mul]
  have h1 : IsUnit (c • (1 : Matrix ι ι ℂ)) :=
    ⟨⟨c • 1, c⁻¹ • 1, by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, one_mul],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, one_mul]⟩, rfl⟩
  rw [hcX]
  exact h1.mul hX

private lemma inv_smul_matrix {c : ℂ} (hc : c ≠ 0) {X : Matrix ι ι ℂ} (hX : IsUnit X) :
    (c • X)⁻¹ = c⁻¹ • X⁻¹ := by
  have hX_det : IsUnit X.det := (Matrix.isUnit_iff_isUnit_det X).mp hX
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.mul_nonsing_inv X hX_det]

private lemma primaryFun_one_sub_mul_inv {U : Set ℂ} {b : ℂ} {A : Matrix ι ι ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (hb : b ≠ 0) (hbinv : b⁻¹ ∉ U) :
    PaperLib.Matrix.primaryFun U (fun z ↦ (1 - b * z)⁻¹) A = (1 - b • A)⁻¹ := by
  obtain ⟨hX, hpf⟩ := PaperLib.Matrix.primaryFun_sub_inv hU hAU hbinv
  have hfun : Set.EqOn (fun z ↦ (1 - b * z)⁻¹) (fun z ↦ b⁻¹ * (b⁻¹ - z)⁻¹) U := fun z _ ↦ by
    dsimp only
    have hfac : 1 - b * z = b * (b⁻¹ - z) := by
      rw [mul_sub, mul_inv_cancel₀ hb]
    rw [hfac, mul_inv, mul_comm]
  have hmat : b • (b⁻¹ • (1 : Matrix ι ι ℂ) - A) = 1 - b • A := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hb, one_smul]
  rw [PaperLib.Matrix.primaryFun_congr hU hAU hfun, PaperLib.Matrix.primaryFun_smul, hpf,
    ← inv_smul_matrix hb hX, hmat]

private lemma primaryFun_one_add_mul_inv {U : Set ℂ} {b : ℂ} {A : Matrix ι ι ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U) (hb : b ≠ 0) (hbinv : -b⁻¹ ∉ U) :
    IsUnit (1 + b • A) ∧
      PaperLib.Matrix.primaryFun U (fun z ↦ (1 + b * z)⁻¹) A = (1 + b • A)⁻¹ := by
  obtain ⟨hX, hpf⟩ := PaperLib.Matrix.primaryFun_sub_inv hU hAU hbinv
  have hnb : -b ≠ 0 := neg_ne_zero.mpr hb
  have hfun : Set.EqOn (fun z ↦ (1 + b * z)⁻¹) (fun z ↦ (-b)⁻¹ * (-b⁻¹ - z)⁻¹) U :=
    fun z _ ↦ by
      dsimp only
      have hfac : 1 + b * z = (-b) * (-b⁻¹ - z) := by
        rw [mul_sub, neg_mul_neg, mul_inv_cancel₀ hb]; ring
      rw [hfac, mul_inv, mul_comm]
  have hmat : (-b) • (-b⁻¹ • (1 : Matrix ι ι ℂ) - A) = 1 + b • A := by
    rw [smul_sub, smul_smul, neg_mul_neg, mul_inv_cancel₀ hb, one_smul,
      show (-b) • A = -(b • A) from neg_smul b A, sub_neg_eq_add]
  refine ⟨?_, ?_⟩
  · have hu : IsUnit ((-b) • (-b⁻¹ • (1 : Matrix ι ι ℂ) - A)) := isUnit_smul_matrix hnb hX
    rwa [hmat] at hu
  · rw [PaperLib.Matrix.primaryFun_congr hU hAU hfun, PaperLib.Matrix.primaryFun_smul, hpf,
      ← inv_smul_matrix hnb hX, hmat]

/-- **General Spectrum-Enclosing Cauchy Integral for $R(A)$ (Eq. `\eqref{cauchy1}`)**:
for any open neighborhood `U` of `spectrum ℂ A` avoiding the four poles `(p.b i : ℂ)⁻¹`, without
any norm restriction `‖A‖ < r`,
$\frac{1}{2\pi \mathrm{i}} \oint_C R(z) (z I - A)^{-1}\,dz = \sum_{i=0}^3 w_i (I - b_i A)^{-1}$. -/
theorem primaryFun_evalScalar_eq (p : RDPParams) {U : Set ℂ} {A : Matrix ι ι ℂ}
    (hU : IsOpen U) (hAU : spectrum ℂ A ⊆ U)
    (hpoles : ∀ i, ((p.b i : ℂ)⁻¹) ∉ U) (hb0 : ∀ i, p.b i ≠ 0)
    (hbinj : Function.Injective p.b) :
    PaperLib.Matrix.primaryFun U p.evalScalar A =
      ∑ i : Fin 4, (p.weight i : ℂ) • (1 - (p.b i : ℂ) • A)⁻¹ := by
  have hne : ∀ z ∈ U, ∀ i : Fin 4, 1 - (p.b i : ℂ) * z ≠ 0 := fun z hzU i h0 ↦ by
    have hbi : (p.b i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb0 i)
    have hz_eq : z = (p.b i : ℂ)⁻¹ := by
      calc
        z = (p.b i : ℂ)⁻¹ * ((p.b i : ℂ) * z) := by field_simp [hbi]
        _ = (p.b i : ℂ)⁻¹ * 1 := by congr 1; linear_combination -h0
        _ = (p.b i : ℂ)⁻¹ := mul_one _
    exact hpoles i (hz_eq ▸ hzU)
  have hcongr : Set.EqOn p.evalScalar
      (fun z ↦ ∑ i : Fin 4, (p.weight i : ℂ) * (1 - (p.b i : ℂ) * z)⁻¹) U := fun z hzU ↦ by
    rw [evalScalar_eq_sum_partialFraction p hb0 hbinj (hne z hzU)]
    exact Finset.sum_congr rfl fun i _ ↦ div_eq_mul_inv _ _
  have hdiff : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      DifferentiableOn ℂ (fun z : ℂ ↦ (p.weight i : ℂ) * (1 - (p.b i : ℂ) * z)⁻¹) U :=
    fun i _ ↦ DifferentiableOn.const_mul
      (((differentiable_const (1 : ℂ)).sub (differentiable_id.const_mul _)).differentiableOn.inv
        fun z hzU ↦ hne z hzU i) _
  rw [PaperLib.Matrix.primaryFun_congr hU hAU hcongr,
    primaryFun_finset_sum Finset.univ hU hAU hdiff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbi : (p.b i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb0 i)
  rw [PaperLib.Matrix.primaryFun_smul, primaryFun_one_sub_mul_inv hU hAU hbi (hpoles i)]

/-- **General Spectrum-Enclosing Cauchy Integral for $R(-M)$ (Eq. `\eqref{cauchy1}`)**:
for any real square matrix `M` and any open neighborhood `U` of
`spectrum ℂ (M.map (algebraMap ℝ ℂ))` avoiding the four poles `-((p.b i : ℂ)⁻¹)`, without any
norm restriction `‖M‖ < r`,
$\frac{1}{2\pi \mathrm{i}} \oint_C R(-z) (z I - M)^{-1}\,dz = R(-M)$. -/
theorem primaryFun_evalNegScalar_eq (p : RDPParams) {U : Set ℂ} {M : Matrix ι ι ℝ}
    (hU : IsOpen U) (hMU : spectrum ℂ (M.map (algebraMap ℝ ℂ)) ⊆ U)
    (hpoles : ∀ i, -((p.b i : ℂ)⁻¹) ∉ U) (hb0 : ∀ i, p.b i ≠ 0)
    (hbinj : Function.Injective p.b) :
    PaperLib.Matrix.primaryFun U p.evalNegScalar (M.map (algebraMap ℝ ℂ)) =
      (p.evalNegMatrix M).map (algebraMap ℝ ℂ) := by
  let Mℂ : Matrix ι ι ℂ := M.map (algebraMap ℝ ℂ)
  have hne : ∀ z ∈ U, ∀ i : Fin 4, 1 + (p.b i : ℂ) * z ≠ 0 := fun z hzU i h0 ↦ by
    have hbi : (p.b i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb0 i)
    have hz_eq : z = -((p.b i : ℂ)⁻¹) := by
      calc
        z = (p.b i : ℂ)⁻¹ * ((p.b i : ℂ) * z) := by field_simp [hbi]
        _ = (p.b i : ℂ)⁻¹ * (-1) := by congr 1; linear_combination h0
        _ = -((p.b i : ℂ)⁻¹) := by ring
    exact hpoles i (hz_eq ▸ hzU)
  have hcongr : Set.EqOn p.evalNegScalar
      (fun z ↦ ∑ i : Fin 4, (p.weight i : ℂ) * (1 + (p.b i : ℂ) * z)⁻¹) U := fun z hzU ↦ by
    rw [evalNegScalar_eq_sum_partialFraction p hb0 hbinj (hne z hzU)]
    exact Finset.sum_congr rfl fun i _ ↦ div_eq_mul_inv _ _
  have hdiff : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      DifferentiableOn ℂ (fun z : ℂ ↦ (p.weight i : ℂ) * (1 + (p.b i : ℂ) * z)⁻¹) U :=
    fun i _ ↦ DifferentiableOn.const_mul
      (((differentiable_const (1 : ℂ)).add (differentiable_id.const_mul _)).differentiableOn.inv
        fun z hzU ↦ hne z hzU i) _
  have hterm : ∀ i : Fin 4,
      IsUnit (1 + (p.b i : ℂ) • Mℂ) ∧
        PaperLib.Matrix.primaryFun U (fun z ↦ (1 + (p.b i : ℂ) * z)⁻¹) Mℂ =
          (1 + (p.b i : ℂ) • Mℂ)⁻¹ := fun i ↦
    primaryFun_one_add_mul_inv hU hMU (Complex.ofReal_ne_zero.mpr (hb0 i)) (hpoles i)
  have hunitℝ : ∀ i : Fin 4, IsUnit (1 + p.b i • M) := fun i ↦
    isUnit_of_map_complex (1 + p.b i • M)
      (by simpa only [map_one_add_smul] using (hterm i).1)
  rw [evalNegMatrix_eq_evalNegMatrixPF p hb0 hbinj hunitℝ, map_evalNegMatrixPF p hunitℝ,
    PaperLib.Matrix.primaryFun_congr hU hMU hcongr,
    primaryFun_finset_sum Finset.univ hU hMU hdiff]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PaperLib.Matrix.primaryFun_smul, (hterm i).2]

/-- **Unrestricted Invertible-Resolvent Cauchy Integral for $R(-M)$ (Eq. `\eqref{cauchy1}`)**:
for ANY real square matrix `M : Matrix ι ι ℝ` with invertible resolvent factors
`IsUnit (1 + p.b i • M)` (with no norm bound on `M`), evaluating `Matrix.primaryFun` on the
maximal pole-complement domain `{z : ℂ | ∀ i : Fin 4, z ≠ -((p.b i : ℂ)⁻¹)}` yields
`(p.evalNegMatrix M).map (algebraMap ℝ ℂ)`. -/
theorem primaryFun_evalNegScalar_eq_of_isUnit (p : RDPParams) {M : Matrix ι ι ℝ}
    (hb0 : ∀ i, p.b i ≠ 0) (hbinj : Function.Injective p.b)
    (hunit : ∀ i, IsUnit (1 + p.b i • M)) :
    PaperLib.Matrix.primaryFun {z : ℂ | ∀ i : Fin 4, z ≠ -((p.b i : ℂ)⁻¹)}
        p.evalNegScalar (M.map (algebraMap ℝ ℂ)) =
      (p.evalNegMatrix M).map (algebraMap ℝ ℂ) := by
  let U : Set ℂ := {z : ℂ | ∀ i : Fin 4, z ≠ -((p.b i : ℂ)⁻¹)}
  have hU_eq : U = ⋂ i : Fin 4, ({-((p.b i : ℂ)⁻¹)} : Set ℂ)ᶜ := by
    ext z; simp [U]
  have hU : IsOpen U := by
    rw [hU_eq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_compl_singleton
  have hpoles : ∀ i : Fin 4, -((p.b i : ℂ)⁻¹) ∉ U := fun i h ↦ h i rfl
  have hMU : spectrum ℂ (M.map (algebraMap ℝ ℂ)) ⊆ U := by
    intro z hz i hz_eq
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hz
    apply hz
    have hbi : (p.b i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb0 i)
    have hunitℂ : IsUnit (1 + (p.b i : ℂ) • M.map (algebraMap ℝ ℂ)) := by
      rw [← map_one_add_smul]
      exact (hunit i).map (RingHom.mapMatrix (algebraMap ℝ ℂ)).toMonoidHom
    have hscaled : IsUnit (-((p.b i : ℂ)⁻¹) • (1 + (p.b i : ℂ) • M.map (algebraMap ℝ ℂ))) :=
      isUnit_smul_matrix (neg_ne_zero.mpr (inv_ne_zero hbi)) hunitℂ
    have hmat_eq : -((p.b i : ℂ)⁻¹) • (1 + (p.b i : ℂ) • M.map (algebraMap ℝ ℂ)) =
        z • (1 : Matrix ι ι ℂ) - M.map (algebraMap ℝ ℂ) := by
      rw [hz_eq, smul_add, smul_smul, neg_mul, inv_mul_cancel₀ hbi, neg_one_smul,
        ← sub_eq_add_neg]
    rwa [hmat_eq] at hscaled
  exact primaryFun_evalNegScalar_eq p hU hMU hpoles hb0 hbinj

/-! #### Explicit Circle-Contour Integral Representations -/

open scoped Matrix.Norms.Operator

private lemma isUnit_one_add_smul_of_mul_lt {b : ℂ} {M : Matrix ι ι ℂ} {r : ℝ}
    (hM : ‖M‖ < r) (hb : ‖b‖ * r < 1) : IsUnit (1 + b • M) := by
  have hnorm : ‖-(b • M)‖ < 1 := by
    rw [norm_neg, norm_smul]
    exact (mul_le_mul_of_nonneg_left hM.le (norm_nonneg b)).trans_lt hb
  simpa [sub_neg_eq_add] using _root_.isUnit_one_sub_of_norm_lt_one hnorm

private lemma one_add_mul_ne_zero_of_norm_le {b z : ℂ} {r : ℝ}
    (hz : ‖z‖ ≤ r) (hb : ‖b‖ * r < 1) : 1 + b * z ≠ 0 := by
  intro h0
  have h1 : ‖(1 : ℂ)‖ ≤ ‖1 + b * z‖ + ‖-(b * z)‖ := by
    simpa using norm_add_le (1 + b * z) (-(b * z))
  rw [h0, norm_zero, zero_add, norm_neg, norm_mul, norm_one] at h1
  have hmul : ‖b‖ * ‖z‖ ≤ ‖b‖ * r := mul_le_mul_of_nonneg_left hz (norm_nonneg b)
  linarith

private lemma isUnit_z_smul_one_sub_of_norm_lt {M : Matrix ι ι ℂ} {r : ℝ} (hr : 0 < r)
    (hM : ‖M‖ < r) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) r) :
    IsUnit (z • (1 : Matrix ι ι ℂ) - M) := by
  have hznorm : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hznorm.trans_gt hr).ne'
  have hT : ‖z⁻¹ • M‖ < 1 := by
    rw [norm_smul, norm_inv, hznorm, inv_mul_lt_iff₀ hr, mul_one]; exact hM
  have hdecomp : z • (1 : Matrix ι ι ℂ) - M = z • (1 - z⁻¹ • M) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul]
  rw [hdecomp]
  exact isUnit_smul_matrix hz0 (_root_.isUnit_one_sub_of_norm_lt_one hT)

private lemma resolvent_eq_tsum_zpow_smul {M : Matrix ι ι ℂ} {r : ℝ} (hr : 0 < r)
    (hM : ‖M‖ < r) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) r) :
    (z • (1 : Matrix ι ι ℂ) - M)⁻¹ = ∑' j : ℕ, z⁻¹ ^ (j + 1) • M ^ j := by
  have hznorm : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hznorm.trans_gt hr).ne'
  have hT : ‖z⁻¹ • M‖ < 1 := by
    rw [norm_smul, norm_inv, hznorm, inv_mul_lt_iff₀ hr, mul_one]; exact hM
  have hdet1 : IsUnit (1 - z⁻¹ • M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (_root_.isUnit_one_sub_of_norm_lt_one hT)
  have hinv : (z • (1 : Matrix ι ι ℂ) - M)⁻¹ = z⁻¹ • (1 - z⁻¹ • M)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc
      (z • (1 : Matrix ι ι ℂ) - M) * (z⁻¹ • (1 - z⁻¹ • M)⁻¹)
          = (z • (1 - z⁻¹ • M)) * (z⁻¹ • (1 - z⁻¹ • M)⁻¹) := by
            rw [smul_sub, smul_smul, mul_inv_cancel₀ hz0, one_smul]
      _ = (z * z⁻¹) • ((1 - z⁻¹ • M) * (1 - z⁻¹ • M)⁻¹) := by rw [smul_mul_smul_comm]
      _ = 1 := by rw [mul_inv_cancel₀ hz0, one_smul, Matrix.mul_nonsing_inv _ hdet1]
  have hsmul_tsum : z⁻¹ • ∑' j : ℕ, (z⁻¹ • M) ^ j = ∑' j : ℕ, z⁻¹ • (z⁻¹ • M) ^ j :=
    ((summable_geometric_of_norm_lt_one hT).hasSum.const_smul z⁻¹).tsum_eq.symm
  rw [hinv, Matrix.nonsing_inv_eq_ringInverse, ← geom_series_eq_inverse _ hT]
  refine hsmul_tsum.trans (tsum_congr fun j ↦ ?_)
  rw [smul_pow, smul_smul, ← pow_succ']

private lemma continuousOn_zinv_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : ℝ} (hr : 0 < r) (v : E) (k : ℕ) :
    ContinuousOn (fun z : ℂ ↦ z⁻¹ ^ k • v) (Metric.sphere (0 : ℂ) r) :=
  ((continuousOn_id.inv₀ fun (_ : ℂ) hz ↦
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp hz).trans_gt hr).ne').pow k).smul
    continuousOn_const

private lemma tendstoUniformlyOn_resolvent_partialSum [Nonempty ι] {M : Matrix ι ι ℂ} {r : ℝ}
    (hr : 0 < r) (hM : ‖M‖ < r) :
    TendstoUniformlyOn
      (fun N : ℕ ↦ fun z : ℂ ↦ ∑ j ∈ Finset.range N, z⁻¹ ^ (j + 1) • M ^ j)
      (fun z : ℂ ↦ ∑' j : ℕ, z⁻¹ ^ (j + 1) • M ^ j)
      Filter.atTop (Metric.sphere (0 : ℂ) r) := by
  have hu : Summable (fun j : ℕ ↦ r⁻¹ * (‖M‖ / r) ^ j) :=
    (summable_geometric_of_lt_one (div_nonneg (norm_nonneg M) hr.le)
      ((div_lt_one hr).mpr hM)).mul_left r⁻¹
  refine tendstoUniformlyOn_tsum_nat hu fun j z hz ↦ ?_
  calc
    ‖z⁻¹ ^ (j + 1) • M ^ j‖ = r⁻¹ ^ (j + 1) * ‖M ^ j‖ := by
      rw [norm_smul, norm_pow, norm_inv, mem_sphere_zero_iff_norm.mp hz]
    _ ≤ r⁻¹ ^ (j + 1) * ‖M‖ ^ j := by gcongr; exact norm_pow_le M j
    _ = r⁻¹ * (‖M‖ / r) ^ j := by
      rw [pow_succ', div_eq_mul_inv, mul_pow, mul_comm (‖M‖ ^ j), mul_assoc]

private lemma continuousOn_resolvent_sphere [Nonempty ι] {M : Matrix ι ι ℂ} {r : ℝ}
    (hr : 0 < r) (hM : ‖M‖ < r) :
    ContinuousOn (fun z : ℂ ↦ (z • (1 : Matrix ι ι ℂ) - M)⁻¹) (Metric.sphere (0 : ℂ) r) := by
  have hcont_part : ∀ N : ℕ, ContinuousOn
      (fun z : ℂ ↦ ∑ j ∈ Finset.range N, z⁻¹ ^ (j + 1) • M ^ j) (Metric.sphere (0 : ℂ) r) := by
    intro N; induction N with
    | zero => simpa using continuousOn_const
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (continuousOn_zinv_pow_smul hr (M ^ n) (n + 1))
  exact ((tendstoUniformlyOn_resolvent_partialSum hr hM).continuousOn
    (Filter.Eventually.of_forall hcont_part).frequently).congr fun _ hz ↦
      resolvent_eq_tsum_zpow_smul hr hM hz

/-- Cauchy's integral formula for the identity function on matrices (Eq. `\eqref{cauchy1}`):
for `‖M‖ < r`, $\frac{1}{2\pi \mathrm{i}} \oint_{|z|=r} (z I - M)^{-1}\,dz = I$. -/
theorem circleIntegral_resolvent_eq {M : Matrix ι ι ℂ} (r : ℝ) (hr : 0 < r) (hM : ‖M‖ < r) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      (∮ z in C((0 : ℂ), r), (z • (1 : Matrix ι ι ℂ) - M)⁻¹) = 1 := by
  cases isEmpty_or_nonempty ι
  · exact Subsingleton.elim _ _
  have hcont_part : ∀ N : ℕ, ContinuousOn
      (fun z : ℂ ↦ ∑ j ∈ Finset.range N, z⁻¹ ^ (j + 1) • M ^ j) (Metric.sphere (0 : ℂ) r) := by
    intro N; induction N with
    | zero => simpa using continuousOn_const
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (continuousOn_zinv_pow_smul hr (M ^ n) (n + 1))
  have htend_int :=
    (tendstoUniformlyOn_resolvent_partialSum hr hM).tendsto_circleIntegral_of_continuousOn
      hr.le (Filter.Eventually.of_forall hcont_part)
  have hpart_val : ∀ m : ℕ,
      (∮ z in C((0 : ℂ), r), ∑ j ∈ Finset.range (m + 1), z⁻¹ ^ (j + 1) • M ^ j) =
        (2 * Real.pi * Complex.I : ℂ) • (1 : Matrix ι ι ℂ) := by
    intro m
    have hint_term : ∀ j ∈ Finset.range (m + 1),
        CircleIntegrable (fun z : ℂ ↦ z⁻¹ ^ (j + 1) • M ^ j) 0 r := fun j _ ↦
      (continuousOn_zinv_pow_smul hr (M ^ j) (j + 1)).circleIntegrable hr.le
    rw [circleIntegral.integral_fun_sum hint_term, Finset.sum_eq_single 0]
    · simp only [zero_add, pow_one, circleIntegral.integral_smul_const, pow_zero]
      have h0 : (∮ z in C((0 : ℂ), r), z⁻¹) = 2 * Real.pi * Complex.I := by
        simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) hr.ne'
      rw [h0]
    · intro j _ hj0
      rw [circleIntegral.integral_smul_const]
      have hpow : (fun z : ℂ ↦ z⁻¹ ^ (j + 1)) = fun z : ℂ ↦ (z - 0) ^ (-(j + 1 : ℤ)) := by
        funext z
        rw [sub_zero, zpow_neg, inv_pow]
        exact congrArg Inv.inv (zpow_natCast z (j + 1)).symm
      rw [hpow, circleIntegral.integral_sub_zpow_of_ne (by omega) (0 : ℂ) (0 : ℂ) r, zero_smul]
    · intro h0_abs; exact (h0_abs (Finset.mem_range.mpr (Nat.succ_pos m))).elim
  have htsum_int : (∮ z in C((0 : ℂ), r), ∑' j : ℕ, z⁻¹ ^ (j + 1) • M ^ j) =
      (2 * Real.pi * Complex.I : ℂ) • (1 : Matrix ι ι ℂ) := by
    have htend_shift := htend_int.comp (Filter.tendsto_add_atTop_nat 1)
    have hconst : (fun m : ℕ ↦ ∮ z in C((0 : ℂ), r),
        ∑ j ∈ Finset.range (m + 1), z⁻¹ ^ (j + 1) • M ^ j) =
        fun _ : ℕ ↦ (2 * Real.pi * Complex.I : ℂ) • (1 : Matrix ι ι ℂ) := funext hpart_val
    rw [Function.comp_def, hconst] at htend_shift
    exact tendsto_nhds_unique htend_shift tendsto_const_nhds
  have hcongr : (∮ z in C((0 : ℂ), r), (z • (1 : Matrix ι ι ℂ) - M)⁻¹) =
      ∮ z in C((0 : ℂ), r), ∑' j : ℕ, z⁻¹ ^ (j + 1) • M ^ j :=
    circleIntegral.integral_congr hr.le fun _ hz ↦ resolvent_eq_tsum_zpow_smul hr hM hz
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hcongr, htsum_int, inv_smul_smul₀ h2piI]

private lemma inv_one_add_mul_resolvent_eq_sub {b : ℂ} {M : Matrix ι ι ℂ} {r : ℝ}
    (hr : 0 < r) (hM : ‖M‖ < r) (hb : ‖b‖ * r < 1) {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) r) :
    (1 + b * z)⁻¹ • (z • (1 : Matrix ι ι ℂ) - M)⁻¹ =
      (1 + b • M)⁻¹ * (z • (1 : Matrix ι ι ℂ) - M)⁻¹ -
        (b * (1 + b * z)⁻¹) • (1 + b • M)⁻¹ := by
  have hbM_unit : IsUnit (1 + b • M) := isUnit_one_add_smul_of_mul_lt hM hb
  have hbM_det : IsUnit (1 + b • M).det := (Matrix.isUnit_iff_isUnit_det _).mp hbM_unit
  have hbz1 : 1 + b * z ≠ 0 :=
    one_add_mul_ne_zero_of_norm_le (mem_sphere_zero_iff_norm.mp hz).le hb
  have hzM_unit : IsUnit (z • (1 : Matrix ι ι ℂ) - M) := isUnit_z_smul_one_sub_of_norm_lt hr hM hz
  have hzM_det : IsUnit (z • (1 : Matrix ι ι ℂ) - M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hzM_unit
  apply hzM_unit.mul_right_cancel
  apply hbM_unit.mul_left_cancel
  have hL : (1 + b • M) * (((1 + b * z)⁻¹ • (z • (1 : Matrix ι ι ℂ) - M)⁻¹) *
      (z • (1 : Matrix ι ι ℂ) - M)) = (1 + b * z)⁻¹ • (1 + b • M) := by
    rw [smul_mul_assoc, Matrix.nonsing_inv_mul _ hzM_det, mul_smul_comm, mul_one]
  have hR : (1 + b • M) * (((1 + b • M)⁻¹ * (z • (1 : Matrix ι ι ℂ) - M)⁻¹ -
      (b * (1 + b * z)⁻¹) • (1 + b • M)⁻¹) * (z • (1 : Matrix ι ι ℂ) - M)) =
      1 - (b * (1 + b * z)⁻¹) • (z • (1 : Matrix ι ι ℂ) - M) := by
    rw [sub_mul, mul_sub, mul_assoc (1 + b • M)⁻¹, Matrix.nonsing_inv_mul _ hzM_det, mul_one,
      Matrix.mul_nonsing_inv _ hbM_det, smul_mul_assoc,
      mul_smul_comm (b * (1 + b * z)⁻¹) (1 + b • M) ((1 + b • M)⁻¹ * (z • (1 : Matrix ι ι ℂ) - M)),
      ← mul_assoc (1 + b • M), Matrix.mul_nonsing_inv _ hbM_det, one_mul]
  rw [hL, hR]
  apply smul_right_injective (Matrix ι ι ℂ) hbz1; dsimp only
  rw [smul_smul, mul_inv_cancel₀ hbz1, one_smul, smul_sub, smul_smul,
    mul_left_comm (1 + b * z) b (1 + b * z)⁻¹, mul_inv_cancel₀ hbz1, mul_one,
    add_smul, one_smul, smul_sub, smul_smul]
  abel

/-- Cauchy's integral formula for a simple rational factor $(1 + b z)^{-1}$ evaluated on a
complex matrix $M$ (Eq. `\eqref{cauchy1}`): for `‖M‖ < r` and `‖b‖ * r < 1`,
$\frac{1}{2\pi \mathrm{i}} \oint_{|z|=r} (1 + b z)^{-1} (z I - M)^{-1}\,dz = (I + b M)^{-1}$. -/
theorem circleIntegral_inv_one_add_mul_resolvent_eq {b : ℂ} {M : Matrix ι ι ℂ} (r : ℝ)
    (hr : 0 < r) (hM : ‖M‖ < r) (hb : ‖b‖ * r < 1) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      (∮ z in C((0 : ℂ), r), (1 + b * z)⁻¹ • (z • (1 : Matrix ι ι ℂ) - M)⁻¹) =
      (1 + b • M)⁻¹ := by
  cases isEmpty_or_nonempty ι
  · exact Subsingleton.elim _ _
  let f₁ : ℂ → Matrix ι ι ℂ := fun z ↦ (1 + b • M)⁻¹ * (z • (1 : Matrix ι ι ℂ) - M)⁻¹
  let f₂ : ℂ → Matrix ι ι ℂ := fun z ↦ (b * (1 + b * z)⁻¹) • (1 + b • M)⁻¹
  have hcongr : (∮ z in C((0 : ℂ), r), (1 + b * z)⁻¹ • (z • (1 : Matrix ι ι ℂ) - M)⁻¹) =
      ∮ z in C((0 : ℂ), r), (f₁ z - f₂ z) :=
    circleIntegral.integral_congr hr.le fun _ hz ↦ inv_one_add_mul_resolvent_eq_sub hr hM hb hz
  have hf₁_cont : ContinuousOn f₁ (Metric.sphere (0 : ℂ) r) :=
    continuousOn_const.mul (continuousOn_resolvent_sphere hr hM)
  have hf₂_diff : DifferentiableOn ℂ f₂ (Metric.closedBall (0 : ℂ) r) :=
    (DifferentiableOn.const_mul
      (((differentiable_id.const_mul b).const_add 1).differentiableOn.inv fun z hz ↦
        one_add_mul_ne_zero_of_norm_le (mem_closedBall_zero_iff.mp hz) hb) b).smul_const _
  have hf₂_diffCl : DiffContOnCl ℂ f₂ (Metric.ball (0 : ℂ) r) :=
    ⟨hf₂_diff.mono Metric.ball_subset_closedBall,
      hf₂_diff.continuousOn.mono Metric.closure_ball_subset_closedBall⟩
  have hf₁_int : (∮ z in C((0 : ℂ), r), f₁ z) =
      (1 + b • M)⁻¹ * (∮ z in C((0 : ℂ), r), (z • (1 : Matrix ι ι ℂ) - M)⁻¹) := by
    let L : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
      ContinuousLinearMap.mul ℂ (Matrix ι ι ℂ) (1 + b • M)⁻¹
    have hres_int : CircleIntegrable (fun z : ℂ ↦ (z • (1 : Matrix ι ι ℂ) - M)⁻¹) 0 r :=
      (continuousOn_resolvent_sphere hr hM).circleIntegrable hr.le
    have hcomm := L.integral_comp_comm
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp hres_int.out)
    have hL_eq : ∀ θ : ℝ, deriv (circleMap (0 : ℂ) r) θ • f₁ (circleMap (0 : ℂ) r θ) =
        L (deriv (circleMap (0 : ℂ) r) θ •
          (circleMap (0 : ℂ) r θ • (1 : Matrix ι ι ℂ) - M)⁻¹) := fun θ ↦ by
      change deriv (circleMap (0 : ℂ) r) θ •
        ((1 + b • M)⁻¹ * (circleMap (0 : ℂ) r θ • (1 : Matrix ι ι ℂ) - M)⁻¹) =
        (1 + b • M)⁻¹ * (deriv (circleMap (0 : ℂ) r) θ •
          (circleMap (0 : ℂ) r θ • (1 : Matrix ι ι ℂ) - M)⁻¹)
      rw [mul_smul_comm]
    calc
      (∮ z in C((0 : ℂ), r), f₁ z)
          = ∫ θ in (0 : ℝ)..2 * Real.pi, L (deriv (circleMap (0 : ℂ) r) θ •
              (circleMap (0 : ℂ) r θ • (1 : Matrix ι ι ℂ) - M)⁻¹) := by
            simp only [circleIntegral, hL_eq]
      _ = L (∮ z in C((0 : ℂ), r), (z • (1 : Matrix ι ι ℂ) - M)⁻¹) := by
            change (∫ θ in (0 : ℝ)..2 * Real.pi, L (deriv (circleMap (0 : ℂ) r) θ •
              (circleMap (0 : ℂ) r θ • (1 : Matrix ι ι ℂ) - M)⁻¹)) =
              L (∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap (0 : ℂ) r) θ •
              (circleMap (0 : ℂ) r θ • (1 : Matrix ι ι ℂ) - M)⁻¹)
            rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
              intervalIntegral.integral_of_le Real.two_pi_pos.le]
            exact hcomm
      _ = (1 + b • M)⁻¹ * (∮ z in C((0 : ℂ), r), (z • (1 : Matrix ι ι ℂ) - M)⁻¹) := rfl
  rw [hcongr, circleIntegral.integral_sub (hf₁_cont.circleIntegrable hr.le)
    ((hf₂_diff.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable hr.le),
    hf₂_diffCl.circleIntegral_eq_zero hr.le, sub_zero, hf₁_int,
    ← mul_smul_comm (2 * Real.pi * Complex.I : ℂ)⁻¹ (1 + b • M)⁻¹
      (∮ z in C((0 : ℂ), r), (z • (1 : Matrix ι ι ℂ) - M)⁻¹),
    circleIntegral_resolvent_eq r hr hM, mul_one]

/-- Cauchy's integral formula for the negated-argument RDP rational matrix function
`p.evalNegMatrix M` (Eq. `\eqref{cauchy1}`): when the poles lie outside the closed disk of radius
`r` (`∀ i, |p.b i| * r < 1`) and the spectrum of `M` lies strictly inside
(`‖M.map (algebraMap ℝ ℂ)‖ < r`),
$\frac{1}{2\pi \mathrm{i}} \oint_{|z|=r} R(-z) (z I - M)^{-1}\,dz = R(-M)$. -/
theorem circleIntegral_evalNegScalar_mul_resolvent_eq (p : RDPParams) {M : Matrix ι ι ℝ} (r : ℝ)
    (hr : 0 < r) (hM : ‖M.map (algebraMap ℝ ℂ)‖ < r)
    (hbr : ∀ i : Fin 4, |p.b i| * r < 1) (hb0 : ∀ i : Fin 4, p.b i ≠ 0)
    (hbinj : Function.Injective p.b) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      (∮ z in C((0 : ℂ), r),
        p.evalNegScalar z • (z • (1 : Matrix ι ι ℂ) - M.map (algebraMap ℝ ℂ))⁻¹) =
      (p.evalNegMatrix M).map (algebraMap ℝ ℂ) := by
  cases isEmpty_or_nonempty ι
  · exact Subsingleton.elim _ _
  let Mℂ : Matrix ι ι ℂ := M.map (algebraMap ℝ ℂ)
  have hbi_r : ∀ i : Fin 4, ‖(p.b i : ℂ)‖ * r < 1 := fun i ↦ by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hbr i
  have hcongr : (∮ z in C((0 : ℂ), r), p.evalNegScalar z • (z • (1 : Matrix ι ι ℂ) - Mℂ)⁻¹) =
      ∮ z in C((0 : ℂ), r), ∑ i : Fin 4, (p.weight i : ℂ) •
        ((1 + (p.b i : ℂ) * z)⁻¹ • (z • (1 : Matrix ι ι ℂ) - Mℂ)⁻¹) := by
    refine circleIntegral.integral_congr hr.le fun z hz ↦ ?_
    have hbz : ∀ i : Fin 4, 1 + (p.b i : ℂ) * z ≠ 0 := fun i ↦
      one_add_mul_ne_zero_of_norm_le (mem_sphere_zero_iff_norm.mp hz).le (hbi_r i)
    rw [evalNegScalar_eq_sum_partialFraction p hb0 hbinj hbz, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_mul_inv, smul_smul]
  have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin 4)), CircleIntegrable
      (fun z : ℂ ↦ (p.weight i : ℂ) • ((1 + (p.b i : ℂ) * z)⁻¹ • (z • (1 : Matrix ι ι ℂ) - Mℂ)⁻¹))
      0 r := fun i _ ↦
    (((ContinuousOn.inv₀ (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun _ hz ↦ one_add_mul_ne_zero_of_norm_le (mem_sphere_zero_iff_norm.mp hz).le
        (hbi_r i)).smul (continuousOn_resolvent_sphere hr hM)).const_smul
          (p.weight i : ℂ)).circleIntegrable hr.le
  have hunitℝ : ∀ i : Fin 4, IsUnit (1 + p.b i • M) := fun i ↦
    isUnit_of_map_complex (1 + p.b i • M)
      (by rw [map_one_add_smul]; exact isUnit_one_add_smul_of_mul_lt hM (hbi_r i))
  have hmap_pf : (p.evalNegMatrix M).map (algebraMap ℝ ℂ) =
      ∑ i : Fin 4, (p.weight i : ℂ) • (1 + (p.b i : ℂ) • Mℂ)⁻¹ := by
    rw [evalNegMatrix_eq_evalNegMatrixPF p hb0 hbinj hunitℝ]
    exact map_evalNegMatrixPF p hunitℝ
  rw [hcongr, circleIntegral.integral_fun_sum hint_term, Finset.smul_sum, hmap_pf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [circleIntegral.integral_smul, smul_comm,
    circleIntegral_inv_one_add_mul_resolvent_eq r hr hM (hbi_r i)]

/-- Cauchy's integral formula for the scalar RDP rational function `p.evalScalar` evaluated on a
complex square matrix `A` (Eq. `\eqref{cauchy1}`): when the poles `(p.b i : ℂ)⁻¹` lie outside the
closed disk of radius `r` (`∀ i, |p.b i| * r < 1`) and `‖A‖ < r`,
$\frac{1}{2\pi \mathrm{i}} \oint_{|z|=r} R(z) (z I - A)^{-1}\,dz =
  \sum_{i=0}^3 w_i (I - b_i A)^{-1}$. -/
theorem circleIntegral_evalScalar_mul_resolvent_eq (p : RDPParams) {A : Matrix ι ι ℂ} (r : ℝ)
    (hr : 0 < r) (hA : ‖A‖ < r)
    (hbr : ∀ i : Fin 4, |p.b i| * r < 1) (hb0 : ∀ i : Fin 4, p.b i ≠ 0)
    (hbinj : Function.Injective p.b) :
    (2 * Real.pi * Complex.I : ℂ)⁻¹ •
      (∮ z in C((0 : ℂ), r), p.evalScalar z • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) =
      ∑ i : Fin 4, (p.weight i : ℂ) • (1 - (p.b i : ℂ) • A)⁻¹ := by
  cases isEmpty_or_nonempty ι
  · exact Subsingleton.elim _ _
  have hbi_r : ∀ i : Fin 4, ‖-((p.b i : ℂ))‖ * r < 1 := fun i ↦ by
    simpa [norm_neg, Complex.norm_real, Real.norm_eq_abs] using hbr i
  have hcongr : (∮ z in C((0 : ℂ), r), p.evalScalar z • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) =
      ∮ z in C((0 : ℂ), r), ∑ i : Fin 4, (p.weight i : ℂ) •
        ((1 + (-(p.b i : ℂ)) * z)⁻¹ • (z • (1 : Matrix ι ι ℂ) - A)⁻¹) := by
    refine circleIntegral.integral_congr hr.le fun z hz ↦ ?_
    have hbz : ∀ i : Fin 4, 1 - (p.b i : ℂ) * z ≠ 0 := fun i ↦ by
      have hne := one_add_mul_ne_zero_of_norm_le (mem_sphere_zero_iff_norm.mp hz).le (hbi_r i)
      simpa [sub_eq_add_neg, neg_mul] using hne
    rw [evalScalar_eq_sum_partialFraction p hb0 hbinj hbz, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_eq_mul_inv, smul_smul, sub_eq_add_neg, ← neg_mul]
  have hint_term : ∀ i ∈ (Finset.univ : Finset (Fin 4)), CircleIntegrable
      (fun z : ℂ ↦
        (p.weight i : ℂ) • ((1 + (-(p.b i : ℂ)) * z)⁻¹ • (z • (1 : Matrix ι ι ℂ) - A)⁻¹))
      0 r := fun i _ ↦
    (((ContinuousOn.inv₀ (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      fun _ hz ↦ one_add_mul_ne_zero_of_norm_le (mem_sphere_zero_iff_norm.mp hz).le
        (hbi_r i)).smul (continuousOn_resolvent_sphere hr hA)).const_smul
          (p.weight i : ℂ)).circleIntegrable hr.le
  rw [hcongr, circleIntegral.integral_fun_sum hint_term, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [circleIntegral.integral_smul, smul_comm,
    circleIntegral_inv_one_add_mul_resolvent_eq r hr hA (hbi_r i), neg_smul, ← sub_eq_add_neg]

/-- Non-degenerate joint-hypothesis witness for `circleIntegral_evalNegScalar_mul_resolvent_eq`
using `exactOrder4RDPParams`, the non-scalar diagonal matrix `diag(1/4, 1/2)`, and radius
`r = 3 / 4`. -/
theorem circleIntegral_evalNegScalar_mul_resolvent_witness :
    let p := exactOrder4RDPParams
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 4, 1 / 2]
    let r : ℝ := 3 / 4
    M 0 0 ≠ M 1 1 ∧ 0 < r ∧ ‖M.map (algebraMap ℝ ℂ)‖ < r ∧
      (∀ i : Fin 4, |p.b i| * r < 1) ∧
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        (∮ z in C((0 : ℂ), r),
          p.evalNegScalar z •
            (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M.map (algebraMap ℝ ℂ))⁻¹) =
        (p.evalNegMatrix M).map (algebraMap ℝ ℂ) := by
  intro p M r
  have hMns : M 0 0 ≠ M 1 1 := by
    simp only [M, Matrix.diagonal_apply_eq]
    norm_num
  have hr : 0 < r := by norm_num [r]
  have hMnorm : ‖M.map (algebraMap ℝ ℂ)‖ < r := by
    rw [show M = Matrix.diagonal ![1 / 4, 1 / 2] from rfl,
      Matrix.diagonal_map (map_zero (algebraMap ℝ ℂ)),
      Matrix.linfty_opNorm_diagonal, pi_norm_lt_iff hr]
    intro i
    simp only [Complex.coe_algebraMap, Complex.norm_real, Real.norm_eq_abs]
    fin_cases i <;> norm_num [r]
  have hbr : ∀ i : Fin 4, |p.b i| * r < 1 := fun i ↦ by
    fin_cases i <;> norm_num [p, r, exactOrder4RDPParams_def]
  exact ⟨hMns, hr, hMnorm, hbr,
    circleIntegral_evalNegScalar_mul_resolvent_eq p r hr hMnorm hbr
      (fun i ↦ (exactOrder4RDPParams_poles_pos i).ne') exactOrder4RDPParams_poles_injective⟩

end WithFintype

end CauchyResolvent

/-! ### Eq. (2.331122) Half-Step Erratum Counterexample -/

/-- Counterexample to the missing `1 / 2` factor in the second denominator factor of Eq.
(2.331122) (Section 3.2, line 258): on `p = exactOrder4RDPParams` and `M = 1`, the printed
formula with `(1 + p.b 1 • M)` instead of `(1 + (p.b 1 / 2) • M)` disagrees with the
partial-fraction expansion Eq. (2.3331) `∑ i, p.weight i • (1 + (p.b i / 2) • M)⁻¹`. -/
theorem eq2_331122_missing_half_erratum_counterexample :
    let p := exactOrder4RDPParams
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    (1 + (p.a1 / 2) • M + (p.a2 / 4) • M ^ 2 + (p.a3 / 8) • M ^ 3) *
        ((1 + (p.b 0 / 2) • M) * (1 + p.b 1 • M) *
          (1 + (p.b 2 / 2) • M) * (1 + (p.b 3 / 2) • M))⁻¹ ≠
      ∑ i : Fin 4, p.weight i • (1 + (p.b i / 2) • M)⁻¹ := by
  intro p M heq
  have h00 := congrArg (fun X : Matrix (Fin 1) (Fin 1) ℝ ↦ X 0 0) heq
  have hmul : ∀ A B : Matrix (Fin 1) (Fin 1) ℝ, (A * B) 0 0 = A 0 0 * B 0 0 :=
    fun A B ↦ by simp [Matrix.mul_apply]
  have hinv : ∀ A : Matrix (Fin 1) (Fin 1) ℝ, A⁻¹ 0 0 = (A 0 0)⁻¹ := fun A ↦ by
    rw [← Matrix.det_fin_one A⁻¹, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
      Matrix.det_fin_one]
  simp only [M, pow_succ, pow_zero, hmul, hinv, Matrix.sum_apply, Fin.sum_univ_four,
    Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, mul_one] at h00
  have he0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide
  have he1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide
  have he2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide
  have he3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide
  simp only [RDPParams.weight_def, Fin.isValue, he0, he1, he2, he3] at h00
  norm_num [p, exactOrder4RDPParams_def] at h00

end Papers.arxiv_2507_01245
