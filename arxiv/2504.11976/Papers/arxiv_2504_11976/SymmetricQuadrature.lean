module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie M. Taylor, David Pardo, "Stochastic
   Quadrature Rules for Solving PDEs using Neural Networks", arXiv:2504.11976 (v3),
   https://arxiv.org/abs/2504.11976v3. Original paper copyright (c) 2026 Jamie M. Taylor, David
   Pardo, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2504_11976.SiegelOBrien3DRules

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Odd-Function Exactness of Symmetric Quadrature Rules (`arXiv:2504.11976v3`)

Formalizes the symmetry and odd-function exactness claims from Section 6.1 of Jamie M. Taylor and
David Pardo, *Stochastic Quadrature Rules for Solving PDEs using Neural Networks*
(`arXiv:2504.11976v3`, `StochasticIntegrationFinal.tex:566, 579`), proved under standard Lean
axioms:

1. **Odd integrals on $[-1, 1]^d$ (`setIntegral_symmCube_odd`)**: every integrable odd function
   $f : \mathbb{R}^d \to \mathbb{R}$ satisfies $\int_{[-1, 1]^d} f(x)\,dx = 0$ by negation
   invariance of Lebesgue measure and symmetry of $[-1, 1]^d$.
2. **Haber's $P_1$ antipodal rule (`antipodalCubeRule_eval_odd`, `antipodalCubeRule_exact_odd`)**:
   for $d \ge 1$, `Quadrature.antipodalCubeRule x` evaluates to $0$ and integrates every integrable
   odd function exactly on $[-1, 1]^d$ (`StochasticIntegrationFinal.tex:566`).
3. **Siegel–O'Brien $P_3$ rules in 1D, 2D, and 3D (`p3Rule1D_eval_odd`, `p3Rule1D_exact_odd`,
   `p3Rule2D_eval_odd`, `p3Rule2D_exact_odd`, `p3Rule3D_eval_odd`, `p3Rule3D_exact_odd`)**:
   for nonzero sample nodes ($t \ne 0$, $z \ne 0$), all three rules are symmetric under negation
   and integrate every integrable odd function exactly (`StochasticIntegrationFinal.tex:579`).
4. **Non-polynomial witness (`symmetricRules_odd_nonpoly_witness`)**: concrete verification on the
   non-polynomial odd integrand $y \mapsto \sin(y_0)$ for all four rules.
-/

public section

namespace Papers.arxiv_2504_11976

noncomputable section

open MeasureTheory

local notation "E^" d:70 => EuclideanSpace ℝ (Fin d)
local notation "E2" => EuclideanSpace ℝ (Fin 2)

private lemma odd_apply_zero {d : ℕ} {f : E^d → ℝ} (hf : ∀ x, f (-x) = -f x) : f 0 = 0 := by
  have h := hf 0
  rw [neg_zero] at h
  linarith

private lemma neg_toLp1 (t : ℝ) : (WithLp.toLp 2 ![-t] : E^1) = -(WithLp.toLp 2 ![t] : E^1) := by
  ext i
  fin_cases i
  simp

private lemma neg_rot90 (z : E2) :
    (WithLp.toLp 2 ![z 1, -z 0] : E2) = -(WithLp.toLp 2 ![-z 1, z 0] : E2) := by
  ext i
  fin_cases i <;> simp

private lemma lift3_neg (s : E^1) (yz : E2) :
    (WithLp.toLp 2 ![(-s) 0, (-yz) 0, (-yz) 1] : E^3) =
      -(WithLp.toLp 2 ![s 0, yz 0, yz 1] : E^3) := by
  ext i
  fin_cases i <;> simp

private lemma p3Rule2D_eval_neg {z : E2} (hz : z ≠ 0) (g : E2 → ℝ) :
    (p3Rule2D z).eval (fun yz ↦ g (-yz)) = (p3Rule2D z).eval g := by
  have hden : 3 * ‖z‖ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  rw [p3Rule2D_eval, p3Rule2D_eval, neg_neg, neg_zero]
  have h1 : -(WithLp.toLp 2 ![-z 1, z 0] : E2) = WithLp.toLp 2 ![z 1, -z 0] :=
    (neg_rot90 z).symm
  have h2 : -(WithLp.toLp 2 ![z 1, -z 0] : E2) = WithLp.toLp 2 ![-z 1, z 0] := by
    rw [neg_rot90 z, neg_neg]
  rw [h1, h2]
  field_simp [hden]
  ring

/-- Every integrable odd function $f : \mathbb{R}^d \to \mathbb{R}$ has vanishing Bochner integral
over the symmetric cube $[-1, 1]^d$. -/
theorem setIntegral_symmCube_odd {d : ℕ} {f : E^d → ℝ} (hf : ∀ x, f (-x) = -f x)
    (hf_int : IntegrableOn f (Quadrature.symmCube d) volume) :
    ∫ x in Quadrature.symmCube d, f x = 0 := by
  let negIso : E^d ≃ₗᵢ[ℝ] E^d := LinearIsometryEquiv.neg ℝ
  have hpre : negIso ⁻¹' Quadrature.symmCube d = Quadrature.symmCube d := by
    ext x
    exact Quadrature.neg_mem_symmCube_iff
  have hneg : ∫ x in Quadrature.symmCube d, f (-x) = ∫ x in Quadrature.symmCube d, f x := by
    have h := negIso.measurePreserving.setIntegral_preimage_emb
      negIso.toMeasurableEquiv.measurableEmbedding f (Quadrature.symmCube d)
    rw [hpre] at h
    exact h
  have hsum : (∫ x in Quadrature.symmCube d, f x) + (∫ x in Quadrature.symmCube d, f (-x)) = 0 := by
    have hfneg_int : IntegrableOn (fun x ↦ f (-x)) (Quadrature.symmCube d) volume := by
      rw [show (fun x ↦ f (-x)) = -f from funext hf]
      exact hf_int.neg
    rw [← integral_add hf_int hfneg_int]
    simp [hf]
  linarith

/-- Haber's two-point antipodal rule $P_1$ on $[-1, 1]^d$ ($d \ge 1$) vanishes on every odd
function. -/
theorem antipodalCubeRule_eval_odd {d : ℕ} (hd : 0 < d) (x : E^d) {f : E^d → ℝ}
    (hf : ∀ y, f (-y) = -f y) :
    (Quadrature.antipodalCubeRule x).eval f = 0 := by
  rw [Quadrature.antipodalCubeRule_eval, hf x]
  have hpow : (2 : ℝ) ^ (d - 1) = (2 : ℝ) ^ d / 2 := by
    have hmul : (2 : ℝ) ^ (d - 1) * 2 = (2 : ℝ) ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    linarith
  rw [hpow]
  ring

/-- Haber's two-point antipodal rule $P_1$ ($d \ge 1$) integrates every integrable odd function
exactly on $[-1, 1]^d$. -/
theorem antipodalCubeRule_exact_odd {d : ℕ} (hd : 0 < d) (x : E^d) {f : E^d → ℝ}
    (hf : ∀ y, f (-y) = -f y) (hf_int : IntegrableOn f (Quadrature.symmCube d) volume) :
    (Quadrature.antipodalCubeRule x).eval f = ∫ y in Quadrature.symmCube d, f y := by
  rw [antipodalCubeRule_eval_odd hd x hf, setIntegral_symmCube_odd hf hf_int]

/-- The 1D 3-point Siegel–O'Brien rule $P_3$ (at $t \ne 0$) vanishes on every odd function. -/
theorem p3Rule1D_eval_odd {t : ℝ} (ht : t ≠ 0) {f : E^1 → ℝ} (hf : ∀ y, f (-y) = -f y) :
    (p3Rule1D t).eval f = 0 := by
  have hden : 3 * t ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 ht)
  rw [p3Rule1D_eval, neg_toLp1, hf, odd_apply_zero hf]
  field_simp [hden]
  ring

/-- The 1D 3-point Siegel–O'Brien rule $P_3$ (at $t \ne 0$) integrates every integrable odd
function exactly on $[-1, 1]$. -/
theorem p3Rule1D_exact_odd {t : ℝ} (ht : t ≠ 0) {f : E^1 → ℝ} (hf : ∀ y, f (-y) = -f y)
    (hf_int : IntegrableOn f (Quadrature.symmCube 1) volume) :
    (p3Rule1D t).eval f = ∫ y in Quadrature.symmCube 1, f y := by
  rw [p3Rule1D_eval_odd ht hf, setIntegral_symmCube_odd hf hf_int]

/-- The 2D 5-point Siegel–O'Brien rule $P_3^{\mathrm{2D}}$ (at $z \ne 0$) vanishes on every odd
function. -/
theorem p3Rule2D_eval_odd {z : E2} (hz : z ≠ 0) {f : E2 → ℝ} (hf : ∀ y, f (-y) = -f y) :
    (p3Rule2D z).eval f = 0 := by
  have hden : 3 * ‖z‖ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  rw [p3Rule2D_eval, neg_rot90, hf, hf z, odd_apply_zero hf]
  field_simp [hden]
  ring

/-- The 2D 5-point Siegel–O'Brien rule $P_3^{\mathrm{2D}}$ (at $z \ne 0$) integrates every
integrable odd function exactly on $[-1, 1]^2$. -/
theorem p3Rule2D_exact_odd {z : E2} (hz : z ≠ 0) {f : E2 → ℝ} (hf : ∀ y, f (-y) = -f y)
    (hf_int : IntegrableOn f (Quadrature.symmCube 2) volume) :
    (p3Rule2D z).eval f = ∫ y in Quadrature.symmCube 2, f y := by
  rw [p3Rule2D_eval_odd hz hf, setIntegral_symmCube_odd hf hf_int]

/-- The 3D 15-point Siegel–O'Brien tensor-product rule $P_3^{\mathrm{3D}}$ (at $t \ne 0$,
$z \ne 0$) vanishes on every odd function. -/
theorem p3Rule3D_eval_odd {t : ℝ} (ht : t ≠ 0) {z : E2} (hz : z ≠ 0) {f : E^3 → ℝ}
    (hf : ∀ y, f (-y) = -f y) :
    (p3Rule3D t z).eval f = 0 := by
  rw [p3Rule3D_eval]
  refine p3Rule1D_eval_odd ht fun s ↦ ?_
  rw [← p3Rule2D_eval_neg hz (fun yz ↦ f (WithLp.toLp 2 ![(-s) 0, yz 0, yz 1]))]
  have hfun : (fun yz : E2 ↦ f (WithLp.toLp 2 ![(-s) 0, (-yz) 0, (-yz) 1])) =
      fun yz : E2 ↦ -f (WithLp.toLp 2 ![s 0, yz 0, yz 1]) := by
    ext yz
    rw [lift3_neg, hf]
  rw [hfun, Quadrature.QuadratureRule.eval_def, Quadrature.QuadratureRule.eval_def,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The 3D 15-point Siegel–O'Brien tensor-product rule $P_3^{\mathrm{3D}}$ (at $t \ne 0$,
$z \ne 0$) integrates every integrable odd function exactly on $[-1, 1]^3$. -/
theorem p3Rule3D_exact_odd {t : ℝ} (ht : t ≠ 0) {z : E2} (hz : z ≠ 0) {f : E^3 → ℝ}
    (hf : ∀ y, f (-y) = -f y) (hf_int : IntegrableOn f (Quadrature.symmCube 3) volume) :
    (p3Rule3D t z).eval f = ∫ y in Quadrature.symmCube 3, f y := by
  rw [p3Rule3D_eval_odd ht hz hf, setIntegral_symmCube_odd hf hf_int]

/-- Concrete non-polynomial odd-function witness $y \mapsto \sin(y_0)$ showing that Haber's $P_1$
rule and the 1D, 2D, and 3D Siegel–O'Brien $P_3$ rules all integrate it exactly to $0$ at concrete
interior sample points. -/
theorem symmetricRules_odd_nonpoly_witness :
    ((Quadrature.antipodalCubeRule (WithLp.toLp 2 ![1 / 2, 1 / 3] : E2)).eval
        (fun y ↦ Real.sin (y 0)) =
      ∫ y in Quadrature.symmCube 2, Real.sin (y 0) ∧
    (Quadrature.antipodalCubeRule (WithLp.toLp 2 ![1 / 2, 1 / 3] : E2)).eval
        (fun y ↦ Real.sin (y 0)) = 0) ∧
    ((p3Rule1D (1 / 2)).eval (fun y ↦ Real.sin (y 0)) =
      ∫ y in Quadrature.symmCube 1, Real.sin (y 0) ∧
    (p3Rule1D (1 / 2)).eval (fun y ↦ Real.sin (y 0)) = 0) ∧
    ((p3Rule2D (WithLp.toLp 2 ![1 / 2, 1 / 3])).eval (fun y ↦ Real.sin (y 0)) =
      ∫ y in Quadrature.symmCube 2, Real.sin (y 0) ∧
    (p3Rule2D (WithLp.toLp 2 ![1 / 2, 1 / 3])).eval (fun y ↦ Real.sin (y 0)) = 0) ∧
    ((p3Rule3D (1 / 2) (WithLp.toLp 2 ![1 / 2, 1 / 3])).eval (fun y ↦ Real.sin (y 0)) =
      ∫ y in Quadrature.symmCube 3, Real.sin (y 0) ∧
    (p3Rule3D (1 / 2) (WithLp.toLp 2 ![1 / 2, 1 / 3])).eval (fun y ↦ Real.sin (y 0)) = 0) := by
  have hodd : ∀ {d : ℕ} [NeZero d] (y : E^d),
      Real.sin ((-y) 0) = -Real.sin (y 0) := fun y ↦ by
    rw [PiLp.neg_apply, Real.sin_neg]
  have hint : ∀ {d : ℕ} [NeZero d],
      IntegrableOn (fun y : E^d ↦ Real.sin (y 0)) (Quadrature.symmCube d) volume := by
    intro d _
    have hcont : Continuous (fun y : E^d ↦ Real.sin (y 0)) :=
      Real.continuous_sin.comp (EuclideanSpace.proj (0 : Fin d)).continuous
    exact hcont.continuousOn.integrableOn_compact (Quadrature.isCompact_symmCube d)
  have ht : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hz : (WithLp.toLp 2 ![1 / 2, 1 / 3] : E2) ≠ 0 := by
    intro h
    have h0 : (WithLp.toLp 2 ![1 / 2, 1 / 3] : E2) 0 = (0 : E2) 0 := congrArg (· 0) h
    norm_num at h0
  exact ⟨⟨antipodalCubeRule_exact_odd (by decide) _ hodd hint,
      antipodalCubeRule_eval_odd (by decide) _ hodd⟩,
    ⟨p3Rule1D_exact_odd ht hodd hint, p3Rule1D_eval_odd ht hodd⟩,
    ⟨p3Rule2D_exact_odd hz hodd hint, p3Rule2D_eval_odd hz hodd⟩,
    ⟨p3Rule3D_exact_odd ht hz hodd hint, p3Rule3D_eval_odd ht hz hodd⟩⟩

end

end Papers.arxiv_2504_11976
