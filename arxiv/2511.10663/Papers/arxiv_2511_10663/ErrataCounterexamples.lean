module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Puzio, Sam McCrosson, "Convolutions
   and Gaussians in Renormalization", arXiv:2511.10663 (v1), https://arxiv.org/abs/2511.10663.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2511_10663.SymmetricTensors
public import Papers.arxiv_2511_10663.SymmetricPosDef
public import Papers.arxiv_2511_10663.OscillatorGroup
public import Papers.arxiv_2511_10663.AnnihilationSubgroups
public import Papers.arxiv_2511_10663.OscillatorAction
public import Papers.arxiv_2511_10663.GaussianCharacterization
public import Papers.arxiv_2511_10663.GeneratingFunctions
public import Papers.arxiv_2511_10663.Renormalization

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Compiled Source Discrepancies (`arXiv:2511.10663v1`)

Explicit counterexamples on `V = ℝ`, `μ = MeasureTheory.volume`, and `errataP = rankOneSym 1`
witnessing all 7 discrepancies in `arXiv:2511.10663v1` (`main.tex`): unnormalized `Wunnorm`
(`L185`, `L830`, `L960`), signed `det M` (`L502`, `L623`, `L775`), `eq:ActCom` direction (`L807`,
`L1123`), `cgrlPaper` diagram and semigroup failures (`L1008`, `L1015–1017`), `urSection` /
`c = 1` non-positivity (`L1031`, `L1043`, `L1049`, `L1110`), `n = 1` series index (`L199–200`),
and non-conjugacy of `An(0)` and `An(errataP)` (`L549`).
-/

public section
namespace Papers.arxiv_2511_10663
open LinearMap (GeneralLinearGroup)
open MeasureTheory (Measure volume)

section OneDimModel
/-- Canonical 1D positive-definite symmetric tensor `1 ⊗ 1` on `ℝ`. -/
def errataP : Sym2Tensor ℝ := rankOneSym (1 : ℝ)
theorem errataP_def : errataP = rankOneSym (1 : ℝ) := (rfl)
/-- `errataP` is positive definite. -/
theorem errataP_posDef : errataP.IsPosDef := rankOneSym_one_isPosDef
@[simp] theorem errataP_toLin (k : Module.Dual ℝ ℝ) : errataP.toLin k = k 1 := by
  simp [errataP_def]
theorem errataP_toBilin (j k : Module.Dual ℝ ℝ) : errataP.toBilin j k = j 1 * k 1 :=
  Sym2Tensor.toBilin_rankOneSym (1 : ℝ) j k
theorem errataP_invBilin (x y : ℝ) : errataP.invBilin errataP_posDef x y = x * y := by
  have huniq : LinearMap.mul ℝ ℝ = errataP.invBilin errataP_posDef :=
    Sym2Tensor.invBilin_unique errataP errataP_posDef fun k v ↦ by
      rw [LinearMap.mul_apply', errataP_toLin]
      simpa [smul_eq_mul, mul_comm] using (k.map_smul v (1 : ℝ)).symm
  exact LinearMap.congr_fun (LinearMap.congr_fun huniq.symm x) y
/-- Explicit formula for `gaussianUnnorm errataP errataP_posDef`. -/
theorem gaussianUnnorm_errataP (x : ℝ) :
    gaussianUnnorm errataP errataP_posDef x = Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
  rw [gaussianUnnorm_apply, errataP_invBilin]; congr 1; ring
/-- Normalization constant `gaussianNormConst volume errataP errataP_posDef = √(2 * π)`. -/
theorem gaussianNormConst_errataP :
    gaussianNormConst volume errataP errataP_posDef = Real.sqrt (2 * Real.pi) := by
  rw [gaussianNormConst_def]; simp_rw [gaussianUnnorm_errataP]
  rw [integral_gaussian (1 / 2 : ℝ)]; congr 1; ring
/-- Explicit formula for `gaussianDensity volume errataP errataP_posDef`. -/
theorem gaussianDensity_errataP (x : ℝ) :
    gaussianDensity volume errataP errataP_posDef x =
      Real.exp (-(1 / 2 : ℝ) * x ^ 2) / Real.sqrt (2 * Real.pi) := by
  rw [gaussianDensity_apply, gaussianUnnorm_errataP, gaussianNormConst_errataP]
/-- Reflection `-1 • id` in `GL(ℝ)` with negative determinant `-1`. -/
def negIdGL : GeneralLinearGroup ℝ ℝ :=
  Units.mk ((-1 : ℝ) • LinearMap.id) ((-1 : ℝ) • LinearMap.id)
    (LinearMap.ext fun _ ↦ by simp) (LinearMap.ext fun _ ↦ by simp)
theorem negIdGL_def : negIdGL = Units.mk ((-1 : ℝ) • LinearMap.id) ((-1 : ℝ) • LinearMap.id)
    (LinearMap.ext fun _ ↦ by simp) (LinearMap.ext fun _ ↦ by simp) := (rfl)
@[simp] theorem negIdGL_apply (x : ℝ) : negIdGL.val x = -x := by simp [negIdGL_def]
@[simp] theorem negIdGL_inv : negIdGL⁻¹ = negIdGL := by
  apply Units.ext; apply LinearMap.ext; intro x; simp [negIdGL_def]
theorem negIdGL_det : LinearMap.det (negIdGL : ℝ →ₗ[ℝ] ℝ) = -1 := by simp
/-- Dilation `2 • id` in `GL(ℝ)` with positive determinant `2`. -/
noncomputable def twoGL : GeneralLinearGroup ℝ ℝ :=
  Units.mk ((2 : ℝ) • LinearMap.id) ((2 : ℝ)⁻¹ • LinearMap.id)
    (LinearMap.ext fun _ ↦ by simp) (LinearMap.ext fun _ ↦ by simp)
theorem twoGL_def : twoGL = Units.mk ((2 : ℝ) • LinearMap.id) ((2 : ℝ)⁻¹ • LinearMap.id)
    (LinearMap.ext fun _ ↦ by simp) (LinearMap.ext fun _ ↦ by simp) := (rfl)
@[simp] theorem twoGL_apply (x : ℝ) : twoGL.val x = 2 * x := by simp [twoGL_def, smul_eq_mul]
@[simp] theorem twoGL_inv_apply (x : ℝ) : twoGL⁻¹.val x = 2⁻¹ * x := by
  simp [twoGL_def, smul_eq_mul]
theorem twoGL_det : LinearMap.det (twoGL : ℝ →ₗ[ℝ] ℝ) = 2 := by simp
theorem twoGL_inv_det : LinearMap.det (twoGL⁻¹.val : ℝ →ₗ[ℝ] ℝ) = 2⁻¹ := by
  have h : (twoGL⁻¹.val : ℝ →ₗ[ℝ] ℝ) = (2 : ℝ)⁻¹ • LinearMap.id := rfl
  rw [h, LinearMap.det_smul]
  simp
@[simp] theorem actSym_twoGL_errataP : actSym twoGL errataP = (4 : ℝ) • errataP := by
  rw [errataP_def, actSym_rankOneSym, twoGL_apply, mul_one,
    show (2 : ℝ) = (2 : ℝ) • (1 : ℝ) by norm_num, rankOneSym_smul]; norm_num
end OneDimModel

section Erratum1UnnormalizedGeneratingFunction
/-- Value of unnormalized `Wunnorm` at `(errataP, 0, 0)` equals `(1 / 2) * log (2 * π)`. -/
theorem Wunnorm_errataP_zero_zero :
    Wunnorm volume errataP errataP_posDef 0 0 = (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
  rw [Wunnorm_def, Zunnorm_zero_zero, gaussianNormConst_errataP,
    Real.log_sqrt (by positivity)]; ring

/-- Counterexample to unnormalized `GenAsConvo` (`main.tex` L185 vs L830): at `I = 0`, `J = 0`,
`Wunnorm volume errataP errataP_posDef 0 0 = (1/2) * log(2π) ≠ 0`, whereas the RHS vanishes. -/
theorem erratum_unnormalized_GenAsConvo :
    Wunnorm volume errataP errataP_posDef 0 0 ≠
      (1 / 2 : ℝ) * errataP.toBilin 0 0 +
        Wtilde volume errataP errataP_posDef 0 (errataP.toLin 0) := by
  rw [Wunnorm_eq_add_Wtilde_add_log volume errataP errataP_posDef 0 measurable_const ⟨0, by simp⟩,
    gaussianNormConst_errataP, Real.log_sqrt (by positivity), ne_eq, add_eq_left]
  exact mul_ne_zero (Real.log_pos (by linarith [Real.pi_gt_three])).ne' (by norm_num)

/-- Value of unnormalized `Wunnorm` after `actSym twoGL⁻¹` misses `log 2` (`lem:rescaling`). -/
theorem Wunnorm_actSym_twoGL_inv_zero_zero :
    Wunnorm volume (actSym twoGL⁻¹ errataP) (errataP_posDef.actSym twoGL⁻¹) 0 0 =
      Wunnorm volume errataP errataP_posDef 0 0 - Real.log 2 := by
  rw [Wunnorm_def, Zunnorm_zero_zero,
    gaussianNormConst_actSym volume errataP errataP_posDef twoGL⁻¹, twoGL_inv_det,
    abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), gaussianNormConst_errataP,
    Real.log_mul (by norm_num) (by positivity), Real.log_inv, ← gaussianNormConst_errataP,
    ← Zunnorm_zero_zero volume errataP errataP_posDef, ← Wunnorm_def]; ring

/-- Counterexample to unnormalized `lem:rescaling` (`main.tex` L960): at `M = twoGL`, `I = 0`,
`J = 0`, `Wunnorm` omits the `log 2` Jacobian term. -/
theorem erratum_unnormalized_rescaling :
    Wunnorm volume errataP errataP_posDef 0 0 ≠
      Wunnorm volume (actSym twoGL⁻¹ errataP) (errataP_posDef.actSym twoGL⁻¹) 0 0 := by
  rw [Wunnorm_actSym_twoGL_inv_zero_zero]
  intro h; exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne' (by linarith)
end Erratum1UnnormalizedGeneratingFunction

section Erratum2SignedDeterminant
/-- Counterexample to signed `det M` in `def:ActFun` (`main.tex` L502) and `lem:ActGaus` (L775):
for `negIdGL` (`det = -1 < 0`), `actFunPaper negIdGL (gaussianDensity ...) 0 < 0` while the RHS
Gaussian density is strictly positive. -/
theorem erratum_actFunPaper_neg_det :
    let gP := gaussianDensity volume errataP errataP_posDef
    actFunPaper negIdGL gP 0 < 0 ∧
      0 < gaussianDensity volume (actSym negIdGL⁻¹ errataP) (errataP_posDef.actSym negIdGL⁻¹) 0 ∧
      actFunPaper negIdGL gP ≠
        gaussianDensity volume (actSym negIdGL⁻¹ errataP) (errataP_posDef.actSym negIdGL⁻¹) := by
  intro gP; have hg0 : 0 < gP 0 := gaussianDensity_pos volume errataP errataP_posDef 0
  have hneg : actFunPaper negIdGL gP 0 < 0 := by
    rw [actFunPaper_apply, negIdGL_det, negIdGL_apply, neg_zero]; linarith
  have hpos := gaussianDensity_pos volume (actSym negIdGL⁻¹ errataP)
    (errataP_posDef.actSym negIdGL⁻¹) 0
  exact ⟨hneg, hpos, fun heq ↦ by have h0 := congrFun heq 0; linarith⟩

/-- Counterexample to signed `det M` in `lem:ConvAct1` (`main.tex` L623): at `M = negIdGL`,
`k = 0`, and `f = g = gaussianDensity volume errataP errataP_posDef`, the LHS is positive at `0`
while the signed RHS is negative. -/
theorem erratum_convAct1_neg_det :
    let gP := gaussianDensity volume errataP errataP_posDef
    0 < oscAct (conv volume gP gP) ⟨negIdGL, 0, 0, 0⟩ 0 ∧
      LinearMap.det (negIdGL : ℝ →ₗ[ℝ] ℝ) *
          conv volume (oscAct gP ⟨negIdGL, 0, 0, 0⟩) (oscAct gP ⟨negIdGL, 0, 0, 0⟩) 0 < 0 ∧
      oscAct (conv volume gP gP) ⟨negIdGL, 0, 0, 0⟩ ≠
        fun x ↦ LinearMap.det (negIdGL : ℝ →ₗ[ℝ] ℝ) *
          conv volume (oscAct gP ⟨negIdGL, 0, 0, 0⟩) (oscAct gP ⟨negIdGL, 0, 0, 0⟩) x := by
  intro gP
  have hL : 0 < oscAct (conv volume gP gP) ⟨negIdGL, 0, 0, 0⟩ 0 := by
    rw [oscAct_apply, LinearMap.zero_apply, zero_add, Real.exp_zero, one_mul, negIdGL_apply,
      neg_zero, add_zero]
    dsimp only [gP]; rw [conv_gaussianDensity]; exact gaussianDensity_pos volume _ _ 0
  have hR : LinearMap.det (negIdGL : ℝ →ₗ[ℝ] ℝ) *
      conv volume (oscAct gP ⟨negIdGL, 0, 0, 0⟩) (oscAct gP ⟨negIdGL, 0, 0, 0⟩) 0 < 0 := by
    have h := congrFun (oscAct_conv_gl_dual volume gP gP negIdGL 0) 0
    rw [negIdGL_det, abs_neg, abs_one, one_mul] at h; rw [negIdGL_det, ← h]; linarith
  exact ⟨hL, hR, fun heq ↦ by have h0 := congrFun heq 0; linarith⟩
end Erratum2SignedDeterminant

section Erratum3ActComDirection
private lemma actFun_twoGL_apply (f : ℝ → ℝ) (x : ℝ) : actFun twoGL f x = 2 * f (2 * x) := by
  rw [actFun_apply, twoGL_det, abs_of_pos (by norm_num : (0 : ℝ) < 2), twoGL_apply]

/-- Counterexample to the `ActFun`/`ActSym` square `eq:ActCom` (`main.tex` L807, L1123): for
`twoGL` (`0 < det`), `actFun twoGL (gaussianDensity ... errataP) 0 = 2 / √(2π)`, whereas
`gaussianDensity ... (actSym twoGL errataP) 0 = 1 / (2 * √(2π))`. -/
theorem erratum_actCom_direction :
    actFun twoGL (gaussianDensity volume errataP errataP_posDef) 0 = 2 / Real.sqrt (2 * Real.pi) ∧
      gaussianDensity volume (actSym twoGL errataP) (errataP_posDef.actSym twoGL) 0 =
        1 / (2 * Real.sqrt (2 * Real.pi)) ∧
      actFun twoGL (gaussianDensity volume errataP errataP_posDef) 0 ≠
        gaussianDensity volume (actSym twoGL errataP) (errataP_posDef.actSym twoGL) 0 := by
  have hL : actFun twoGL (gaussianDensity volume errataP errataP_posDef) 0 =
      2 / Real.sqrt (2 * Real.pi) := by
    rw [congrFun (actFun_gaussianDensity volume errataP errataP_posDef twoGL) 0,
      gaussianDensity_zero, gaussianNormConst_actSym volume errataP errataP_posDef twoGL⁻¹,
      twoGL_inv_det, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), gaussianNormConst_errataP,
      mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  have hR : gaussianDensity volume (actSym twoGL errataP) (errataP_posDef.actSym twoGL) 0 =
      1 / (2 * Real.sqrt (2 * Real.pi)) := by
    rw [gaussianDensity_zero, gaussianNormConst_actSym volume errataP errataP_posDef twoGL,
      twoGL_det, abs_of_pos (by norm_num : (0 : ℝ) < 2), gaussianNormConst_errataP, one_div]
  refine ⟨hL, hR, fun heq ↦ ?_⟩; rw [hL, hR] at heq
  have hmul := congrArg (· * (2 * Real.sqrt (2 * Real.pi))) heq
  field_simp [(by positivity : (0 : ℝ) < Real.sqrt (2 * Real.pi)).ne'] at hmul; norm_num at hmul
end Erratum3ActComDirection

section Erratum4CgrlPaper
/-- Paper formula `Cgrl(M, P)(I) = ActFun(M, Wtilde[P, I])` (`eq:WAction`, `main.tex` L1016). -/
noncomputable def cgrlPaper {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] (μ : Measure V) (M : GeneralLinearGroup ℝ V)
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ) (x : V) : ℝ :=
  actFun M (Wtilde μ P hP I) x
theorem cgrlPaper_def {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] (μ : Measure V) (M : GeneralLinearGroup ℝ V)
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ) :
    cgrlPaper μ M P hP I = actFun M (Wtilde μ P hP I) := (rfl)
@[simp] theorem cgrlPaper_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] (μ : Measure V) (M : GeneralLinearGroup ℝ V)
    (P : Sym2Tensor V) (hP : P.IsPosDef) (I : V → ℝ) (x : V) :
    cgrlPaper μ M P hP I x = actFun M (Wtilde μ P hP I) x := (rfl)

private lemma gaussianDensity_congr {C₁ C₂ : Sym2Tensor ℝ} (h : C₁ = C₂) (h₁ : C₁.IsPosDef)
    (h₂ : C₂.IsPosDef) : gaussianDensity volume C₁ h₁ = gaussianDensity volume C₂ h₂ := by
  subst h; rfl
private lemma smul_errataP_invBilin {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    (r • errataP).invBilin (errataP_posDef.smul hr) x y = r⁻¹ * (x * y) := by
  let B : LinearMap.BilinForm ℝ ℝ := r⁻¹ • LinearMap.mul ℝ ℝ
  have huniq : B = (r • errataP).invBilin (errataP_posDef.smul hr) :=
    Sym2Tensor.invBilin_unique (r • errataP) (errataP_posDef.smul hr) fun k v ↦ by
      simp only [B, LinearMap.smul_apply, smul_eq_mul, LinearMap.mul_apply',
        Sym2Tensor.toLin_smul, errataP_toLin, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
      simpa [smul_eq_mul, mul_comm] using (k.map_smul v (1 : ℝ)).symm
  simpa [B, smul_eq_mul] using LinearMap.congr_fun (LinearMap.congr_fun huniq.symm x) y
private lemma gaussianNormConst_smul_errataP {r : ℝ} (hr : 0 < r) :
    gaussianNormConst volume (r • errataP) (errataP_posDef.smul hr) =
      Real.sqrt (2 * Real.pi * r) := by
  rw [gaussianNormConst_def]; simp_rw [gaussianUnnorm_apply, smul_errataP_invBilin hr,
    show ∀ x : ℝ, -((1 / 2 : ℝ) * (r⁻¹ * (x * x))) = -(1 / (2 * r)) * x ^ 2 from
      fun _ ↦ by ring]
  rw [integral_gaussian (1 / (2 * r)), show Real.pi / (1 / (2 * r)) = 2 * Real.pi * r by
    rw [div_div_eq_mul_div, div_one]; ring]
private lemma Wtilde_smul_errataP_quad_zero {C : Sym2Tensor ℝ} (hC : C.IsPosDef) {r a : ℝ}
    (hCr : C = r • errataP) (hr : 0 < r) (ha : 0 < a) (b : ℝ) :
    Wtilde volume C hC (fun φ ↦ b - a * φ ^ 2) 0 =
      b - (1 / 2 : ℝ) * Real.log (1 + 2 * r * a) := by
  subst hCr; rw [Wtilde_apply, conv_apply]
  have hint : ∀ t : ℝ, gaussianDensity volume (r • errataP) hC t *
      Real.exp (b - a * (0 - t) ^ 2) =
      (Real.exp b * (Real.sqrt (2 * Real.pi * r))⁻¹) * Real.exp (-(1 / (2 * r) + a) * t ^ 2) :=
      fun t ↦ by
    rw [gaussianDensity_apply, gaussianNormConst_smul_errataP hr, gaussianUnnorm_apply,
      smul_errataP_invBilin hr, div_eq_mul_inv, mul_right_comm _ (Real.sqrt _)⁻¹, ← Real.exp_add,
      mul_comm _ (Real.sqrt _)⁻¹, mul_right_comm (Real.exp b), ← Real.exp_add,
      mul_comm (Real.sqrt _)⁻¹]; congr 2; ring
  simp_rw [hint]; rw [MeasureTheory.integral_const_mul, integral_gaussian (1 / (2 * r) + a)]
  rw [show Real.pi / (1 / (2 * r) + a) = (2 * Real.pi * r) / (1 + 2 * r * a) by
      field_simp [hr.ne', (by positivity : 1 + 2 * r * a ≠ 0)],
    Real.sqrt_div (by positivity), div_eq_mul_inv, mul_assoc (Real.exp b),
    ← mul_assoc (Real.sqrt (2 * Real.pi * r))⁻¹, inv_mul_cancel₀ (by positivity), one_mul,
    Real.log_mul (Real.exp_ne_zero b) (by positivity), Real.log_exp, Real.log_inv,
    Real.log_sqrt (by positivity)]; ring
private lemma exp_quad_eq_smul_gaussianDensity :
    (fun φ : ℝ ↦ Real.exp (-((1 / 2 : ℝ) * φ ^ 2))) =
      Real.sqrt (2 * Real.pi) • gaussianDensity volume errataP errataP_posDef := by
  ext φ; rw [Pi.smul_apply, smul_eq_mul, gaussianDensity_errataP,
    show -((1 / 2 : ℝ) * φ ^ 2) = -(1 / 2 : ℝ) * φ ^ 2 by ring, mul_div_cancel₀ _ (by positivity)]
private lemma Wtilde_errataP_quad (x : ℝ) :
    Wtilde volume errataP errataP_posDef (fun φ : ℝ ↦ -((1 / 2 : ℝ) * φ ^ 2)) x =
      -((1 / 2 : ℝ) * Real.log 2) - (1 / 4 : ℝ) * x ^ 2 := by
  have hpos2 : (0 : ℝ) < 2 := by norm_num
  have hsum : errataP + errataP = (2 : ℝ) • errataP := by module
  rw [Wtilde_apply, exp_quad_eq_smul_gaussianDensity, conv_smul, Pi.smul_apply, smul_eq_mul,
    conv_gaussianDensity, gaussianDensity_congr hsum _ (errataP_posDef.smul hpos2),
    gaussianDensity_apply, gaussianUnnorm_apply, smul_errataP_invBilin hpos2,
    gaussianNormConst_smul_errataP hpos2, Real.sqrt_mul (by positivity) 2, div_eq_mul_inv,
    mul_inv, mul_left_comm (Real.exp _), ← mul_assoc (Real.sqrt (2 * Real.pi)),
    mul_inv_cancel₀ (by positivity), one_mul, mul_comm,
    show -((1 / 2 : ℝ) * ((2 : ℝ)⁻¹ * (x * x))) = -((1 / 4 : ℝ) * x ^ 2) by ring,
    Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_exp]; ring
private lemma log_inj_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    Real.log a ≠ Real.log b := fun h ↦ hne (Real.log_injOn_pos ha hb h)

/-- Counterexample to diagram `L1008` for `cgrlPaper` (`main.tex` L1008–1011): at
`I(x) = -(1/2) * x^2`, `P = errataP`, `M = twoGL`, `cgrlPaper ... 0 = -log 2` while the
bottom-right composition equals `-(1/2) * log 33`. -/
theorem erratum_cgrlPaper_diagram_eq_1008 :
    let I : ℝ → ℝ := fun x ↦ -((1 / 2 : ℝ) * x ^ 2)
    cgrlPaper volume twoGL errataP errataP_posDef I 0 ≠
      Wtilde volume (actSym twoGL errataP) (errataP_posDef.actSym twoGL) (actFun twoGL I) 0 := by
  intro I
  have hL : cgrlPaper volume twoGL errataP errataP_posDef I 0 = -Real.log 2 := by
    rw [cgrlPaper_apply, actFun_twoGL_apply, mul_zero, Wtilde_errataP_quad 0]; ring
  have hR : Wtilde volume (actSym twoGL errataP) (errataP_posDef.actSym twoGL)
      (actFun twoGL I) 0 = -((1 / 2 : ℝ) * Real.log 33) := by
    rw [show actFun twoGL I = fun φ ↦ 0 - 4 * φ ^ 2 from funext fun φ ↦ by
        rw [actFun_twoGL_apply]; simp only [I]; ring,
      Wtilde_smul_errataP_quad_zero (errataP_posDef.actSym twoGL) actSym_twoGL_errataP
        (by norm_num) (by norm_num : (0 : ℝ) < 4) 0,
      show (1 + 2 * 4 * 4 : ℝ) = 33 by norm_num]; ring
  rw [hL, hR]; intro h
  exact log_inj_ne (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 33) (by norm_num) (by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith)

private lemma cgrlPaper_twoGL_one_errataP_at_zero :
    let I : ℝ → ℝ := fun x ↦ -((1 / 2 : ℝ) * x ^ 2)
    let P₂ := errataP + actSym twoGL errataP
    cgrlPaper volume (twoGL * 1) P₂ (errataP_posDef.add (errataP_posDef.actSym twoGL)) I 0 =
      -Real.log 6 := by
  intro I P₂; have hpos6 : (0 : ℝ) < 6 := by norm_num
  have hsum6 : P₂ + errataP = (6 : ℝ) • errataP := by simp only [P₂, actSym_twoGL_errataP]; module
  rw [cgrlPaper_apply, mul_one, actFun_twoGL_apply, mul_zero, Wtilde_apply,
    exp_quad_eq_smul_gaussianDensity, conv_smul, Pi.smul_apply, smul_eq_mul, conv_gaussianDensity,
    gaussianDensity_congr hsum6 _ (errataP_posDef.smul hpos6), gaussianDensity_zero,
    gaussianNormConst_smul_errataP hpos6, Real.sqrt_mul (by positivity) 6, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul, Real.log_inv, Real.log_sqrt (by norm_num)]; ring

/-- Counterexample showing `cgrlPaper` fails the right-action semigroup law on
`GL(ℝ) ⋉ Sym₂⁺(ℝ)` (`main.tex` L1015–1017): at `g₁ = (twoGL, errataP)`, `g₂ = (1, errataP)`,
`I(x) = -(1/2) * x^2`, `cgrlPaper g₂ (cgrlPaper g₁ I) 0 = -(1/2) * log 20` while
`cgrlPaper (g₁ * g₂) I 0 = -log 6`. -/
theorem erratum_cgrlPaper_not_semigroup :
    let I : ℝ → ℝ := fun x ↦ -((1 / 2 : ℝ) * x ^ 2)
    let P₂ := errataP + actSym twoGL errataP
    cgrlPaper volume (1 : GeneralLinearGroup ℝ ℝ) errataP errataP_posDef
        (cgrlPaper volume twoGL errataP errataP_posDef I) 0 ≠
      cgrlPaper volume (twoGL * 1) P₂ (errataP_posDef.add (errataP_posDef.actSym twoGL)) I 0 := by
  intro I P₂
  have hL : cgrlPaper volume (1 : GeneralLinearGroup ℝ ℝ) errataP errataP_posDef
      (cgrlPaper volume twoGL errataP errataP_posDef I) 0 = -((1 / 2 : ℝ) * Real.log 20) := by
    rw [cgrlPaper_apply, actFun_one, show cgrlPaper volume twoGL errataP errataP_posDef I =
          fun φ ↦ -Real.log 2 - 2 * φ ^ 2 from funext fun φ ↦ by
            rw [cgrlPaper_apply, actFun_twoGL_apply, Wtilde_errataP_quad]; ring,
      Wtilde_smul_errataP_quad_zero errataP_posDef (one_smul ℝ errataP).symm one_pos
        (by norm_num : (0 : ℝ) < 2) (-Real.log 2),
      show (1 + 2 * 1 * 2 : ℝ) = 5 by norm_num,
      show Real.log (20 : ℝ) = 2 * Real.log 2 + Real.log 5 by
        rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
          Real.log_pow]; norm_num]; ring
  rw [hL, cgrlPaper_twoGL_one_errataP_at_zero]; intro h
  exact log_inj_ne (by norm_num : (0 : ℝ) < 20) (by norm_num : (0 : ℝ) < 36) (by norm_num) (by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith)

/-- Counterexample showing `cgrlPaper` also fails the left-action semigroup law on
`GL(ℝ) ⋉ Sym₂⁺(ℝ)`: at `g₁ = (twoGL, errataP)`, `g₂ = (1, errataP)`, `I(x) = -(1/2) * x^2`,
`cgrlPaper g₁ (cgrlPaper g₂ I) 0 = -log 3` while `cgrlPaper (g₁ * g₂) I 0 = -log 6`. -/
theorem erratum_cgrlPaper_not_left_semigroup :
    let I : ℝ → ℝ := fun x ↦ -((1 / 2 : ℝ) * x ^ 2)
    let P₂ := errataP + actSym twoGL errataP
    cgrlPaper volume twoGL errataP errataP_posDef
        (cgrlPaper volume (1 : GeneralLinearGroup ℝ ℝ) errataP errataP_posDef I) 0 ≠
      cgrlPaper volume (twoGL * 1) P₂ (errataP_posDef.add (errataP_posDef.actSym twoGL)) I 0 := by
  intro I P₂
  have hL : cgrlPaper volume twoGL errataP errataP_posDef (cgrlPaper volume
      (1 : GeneralLinearGroup ℝ ℝ) errataP errataP_posDef I) 0 = -Real.log 3 := by
    rw [cgrlPaper_apply, actFun_twoGL_apply, mul_zero,
      show cgrlPaper volume (1 : GeneralLinearGroup ℝ ℝ) errataP errataP_posDef I =
          fun φ ↦ -((1 / 2 : ℝ) * Real.log 2) - (1 / 4 : ℝ) * φ ^ 2 from funext fun φ ↦ by
            rw [cgrlPaper_apply, actFun_one, Wtilde_errataP_quad],
      Wtilde_smul_errataP_quad_zero errataP_posDef (one_smul ℝ errataP).symm one_pos
        (by norm_num : (0 : ℝ) < 1 / 4) (-((1 / 2 : ℝ) * Real.log 2)),
      show (1 + 2 * 1 * (1 / 4 : ℝ)) = 3 / 2 by norm_num,
      Real.log_div (by norm_num) (by norm_num)]; ring
  rw [hL, cgrlPaper_twoGL_one_errataP_at_zero]; intro h
  exact log_inj_ne (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 6) (by norm_num)
    (by linarith)
end Erratum4CgrlPaper

section Erratum5UrAndScaleOne
private lemma not_isPosDef_smul_nonpos_errataP {r : ℝ} (hr : r ≤ 0) :
    ¬ (r • errataP).IsPosDef := by
  intro hpos; rw [Sym2Tensor.isPosDef_iff] at hpos
  have hid : (LinearMap.id : Module.Dual ℝ ℝ) ≠ 0 := fun h0 ↦ by
    have h1 := LinearMap.congr_fun h0 1; norm_num at h1
  have hlt := hpos LinearMap.id hid
  simp only [Sym2Tensor.toBilin_smul, LinearMap.smul_apply, smul_eq_mul, errataP_toBilin,
    LinearMap.id_apply, mul_one] at hlt; linarith
private lemma zero_not_isPosDef : ¬ (0 : Sym2Tensor ℝ).IsPosDef := by
  rw [show (0 : Sym2Tensor ℝ) = (0 : ℝ) • errataP by simp]
  exact not_isPosDef_smul_nonpos_errataP le_rfl

/-- Counterexample showing `urSection errataP 1` has symmetric tensor part `0`, which is not
positive definite (`main.tex` L1049). -/
theorem erratum_ur_one_not_posDef :
    (errataP - actSym (1 : GeneralLinearGroup ℝ ℝ) errataP = 0) ∧
      ¬ (errataP - actSym (1 : GeneralLinearGroup ℝ ℝ) errataP).IsPosDef := by
  rw [actSym_one]; exact ⟨sub_self errataP, by rw [sub_self errataP]; exact zero_not_isPosDef⟩

/-- Counterexample showing `urSection errataP twoGL` has symmetric tensor part `-3 • errataP`,
which is not positive definite (`main.tex` L1049). -/
theorem erratum_ur_two_not_posDef :
    (errataP - actSym twoGL errataP = (-3 : ℝ) • errataP) ∧
      ¬ (errataP - actSym twoGL errataP).IsPosDef := by
  rw [actSym_twoGL_errataP, show errataP - (4 : ℝ) • errataP = (-3 : ℝ) • errataP by module]
  exact ⟨rfl, not_isPosDef_smul_nonpos_errataP (by norm_num)⟩

/-- Counterexample showing `c = 1` in `R` (`main.tex` L1031, L1043, L1110) gives zero propagator
difference `P₁ - P₁ = 0`, which is not in `Sym₂⁺(ℝ)`. -/
theorem erratum_renorm_one_not_posDef :
    stdHeatKernelCutoff.prop (1 : ScalePos) - stdHeatKernelCutoff.prop ((1 : ScalePos) * 1) = 0 ∧
      ¬ (stdHeatKernelCutoff.prop (1 : ScalePos) -
        stdHeatKernelCutoff.prop ((1 : ScalePos) * 1)).IsPosDef := by
  rw [one_mul]; exact ⟨sub_self (stdHeatKernelCutoff.prop (1 : ScalePos)),
    by rw [sub_self (stdHeatKernelCutoff.prop (1 : ScalePos))]; exact zero_not_isPosDef⟩
end Erratum5UrAndScaleOne

section Erratum6And7Remarks
/-- Counterexample to the `n = 1` lower summation index in `main.tex` L199–200: at `J = 0`,
every `n ≥ 1` moment term vanishes (`∑' n ≥ 1 = 0`), whereas `Z[P, 0](0) / Z[P, 0](0) = 1`. -/
theorem erratum_remark_obs_sum_from_one :
    let s := ∑' n : { n : ℕ // 1 ≤ n }, (Nat.factorial n.1 : ℝ)⁻¹ *
      ((0 : Module.Dual ℝ ℝ) 1) ^ n.1 *
        expectation volume errataP errataP_posDef 0 (fun φ ↦ φ ^ n.1)
    s = 0 ∧
      Znorm volume errataP errataP_posDef 0 0 / Znorm volume errataP errataP_posDef 0 0 = 1 ∧
      s ≠ Znorm volume errataP errataP_posDef 0 0 / Znorm volume errataP errataP_posDef 0 0 := by
  intro s
  have hsum : s = 0 := by
    dsimp only [s]
    rw [show (fun n : { n : ℕ // 1 ≤ n } ↦ (Nat.factorial n.1 : ℝ)⁻¹ *
          ((0 : Module.Dual ℝ ℝ) 1) ^ n.1 *
            expectation volume errataP errataP_posDef 0 (fun φ ↦ φ ^ n.1)) = fun _ ↦ 0 from
        funext fun n ↦ by simp [zero_pow (Nat.pos_iff_ne_zero.mp n.2)], tsum_zero]
  have hratio := Znorm_div_Znorm_zero volume errataP errataP_posDef measurable_const (I := 0)
    ⟨0, by simp⟩
  exact ⟨hsum, hratio, by rw [hsum, hratio]; norm_num⟩

/-- Every conjugate of `anOsc 0 k` in `Osc V` has zero vector component. -/
theorem conj_anOsc_zero_vec {V : Type*} [AddCommGroup V] [Module ℝ V] (g : Osc V)
    (k : Multiplicative (Module.Dual ℝ V)) : (g * anOsc (0 : Sym2Tensor V) k * g⁻¹).vec = 0 := by
  simp only [Osc.mul_vec, Osc.mul_mat, anOsc_apply, Sym2Tensor.toLin_zero, LinearMap.zero_apply,
    map_zero, add_zero, mul_one, Osc.inv_vec]
  rw [map_neg, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Module.End.one_eq_id, LinearMap.id_apply, add_neg_cancel]

/-- Counterexample to the prose claim (`main.tex` L549) that `An(C)` and `An(C')` are always
conjugate in `Osc(V)`: `An(0)` and `An(errataP)` are not conjugate subgroups in `Osc ℝ`. -/
theorem erratum_anOsc_not_conjugate :
    (∀ (g : Osc ℝ) (k : Multiplicative (Module.Dual ℝ ℝ)),
      (g * anOsc (0 : Sym2Tensor ℝ) k * g⁻¹).vec = 0) ∧
      (anOsc errataP (Multiplicative.ofAdd (LinearMap.id : Module.Dual ℝ ℝ))).vec = 1 ∧
      ¬ ∃ g : Osc ℝ, Subgroup.map (MulAut.conj g).toMonoidHom
        (anOsc (0 : Sym2Tensor ℝ)).range = (anOsc errataP).range := by
  refine ⟨fun g k ↦ conj_anOsc_zero_vec g k, by simp [anOsc_apply], ?_⟩
  rintro ⟨g, hg⟩; let k₀ : Multiplicative (Module.Dual ℝ ℝ) := Multiplicative.ofAdd LinearMap.id
  have hmem : anOsc errataP k₀ ∈ (anOsc errataP).range := ⟨k₀, rfl⟩
  rw [← hg, Subgroup.mem_map] at hmem; obtain ⟨x, ⟨k, rfl⟩, hx⟩ := hmem
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hx
  have hvec := congrArg Osc.vec hx; rw [conj_anOsc_zero_vec g k] at hvec; simp [k₀] at hvec
end Erratum6And7Remarks
end Papers.arxiv_2511_10663
