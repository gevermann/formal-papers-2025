module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Bhandari, S. D. Pathak, "Stark
   Energy Shifts due to Quantum Gravity in RGUP Algebra", arXiv:2505.12985 (v1),
   https://arxiv.org/abs/2505.12985. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12985.HydrogenRadial

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Pointwise and $L^2(\mathbb{R}^3)$ Laplacian Expectations for the $1s$ Hydrogen State

Shared lightweight $1s$ Laplacian foundation for `GroundStateBiharmonic` and `GroundStateStark`
(`GS_St.tex:238`, `arXiv:2505.12985v1`) under standard Lean axioms:

* `psi100_coordFlip`, `laplacian_psi100Real`, `laplacian_laplacian_psi100Real`, and
  `laplacian_psi100_eq_ofReal`.
* Exact $L^2(\mathbb{R}^3)$ expectations `expect_neg_laplacian_psi100` ($1 / a_0^2$) and
  `expect_laplacian_sq_psi100` ($5 / a_0^4$).
* $L^2(\mathbb{R}^3)$ embedding `laplacianPsi100Lp` with `norm_laplacianPsi100Lp_sq` and
  `inner_psi100Lp_neg_laplacianPsi100Lp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12985

open Filter InnerProductSpace Laplacian MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal RealInnerProductSpace

private lemma psi100_eq_ofReal'' (a₀ : ℝ) (x : E3) : psi100 a₀ x =
    (((Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ * Real.exp (-(1 / a₀) * ‖x‖) : ℝ) : ℂ) := by
  rw [psi100_apply, ← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 3; ring

private lemma psi100_re_eq'' (a₀ : ℝ) (x : E3) : (psi100 a₀ x).re =
    (Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ * Real.exp (-(1 / a₀) * ‖x‖) := by
  rw [psi100_eq_ofReal'', Complex.ofReal_re]

private lemma psi100_re_sq'' {a₀ : ℝ} (ha₀ : 0 < a₀) (x : E3) :
    (psi100 a₀ x).re ^ 2 = (Real.pi * a₀ ^ 3)⁻¹ * Real.exp (-(2 / a₀) * ‖x‖) := by
  rw [psi100_re_eq'', mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-- Parity invariance of `psi100` under coordinate reflection `coordFlip`. -/
theorem psi100_coordFlip (a₀ : ℝ) (j : Fin 3) (x : E3) :
    psi100 a₀ (coordFlip j x) = psi100 a₀ x := by simp [psi100_apply]

/-- Pointwise Laplacian of the real $1s$ wavefunction away from the origin. -/
theorem laplacian_psi100Real {a₀ : ℝ} (ha₀ : 0 < a₀) {x : E3} (hx : x ≠ 0) :
    Δ (fun y : E3 ↦ (psi100 a₀ y).re) x = (1 / a₀ ^ 2 - 2 / (a₀ * ‖x‖)) * (psi100 a₀ x).re := by
  let N : ℝ := (Real.sqrt (Real.pi * a₀ ^ 3))⁻¹
  have hrad : ContDiffAt ℝ 2 (fun y : E3 ↦ Real.exp (-(1 / a₀) * ‖y‖)) x :=
    (by fun_prop : ContDiff ℝ 2 fun r : ℝ ↦ Real.exp (-(1 / a₀) * r)).contDiffAt.comp x
      (contDiffAt_norm ℝ hx)
  rw [show (fun y : E3 ↦ (psi100 a₀ y).re) = N • fun y : E3 ↦ Real.exp (-(1 / a₀) * ‖y‖) from
      funext fun y ↦ by rw [psi100_re_eq'']; rfl,
    laplacian_smul N hrad, smul_eq_mul, laplacian_exp_neg_mul_norm hx, psi100_re_eq'']
  dsimp [N]; field_simp [ha₀.ne', norm_ne_zero_iff.mpr hx]

/-- Ground-state kinetic Laplacian expectation
$\int \psi_{100}(x) (-\Delta \psi_{100}(x))\,dx = 1 / a_0^2$ (`GS_St.tex:238`). -/
theorem expect_neg_laplacian_psi100 {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∫ x : E3, (psi100 a₀ x).re * (-Δ (fun y : E3 ↦ (psi100 a₀ y).re) x) = 1 / a₀ ^ 2 := by
  have hae : (fun x : E3 ↦ (psi100 a₀ x).re * (-Δ (fun y : E3 ↦ (psi100 a₀ y).re) x)) =ᵐ[volume]
      fun x : E3 ↦ (Real.pi * a₀ ^ 3)⁻¹ *
        ((2 / a₀) * (‖x‖⁻¹ * Real.exp (-(2 / a₀) * ‖x‖)) -
         (1 / a₀ ^ 2) * (‖x‖ ^ 0 * Real.exp (-(2 / a₀) * ‖x‖))) := by
    filter_upwards [ae_ne_zero_e3] with x hx
    rw [laplacian_psi100Real ha₀ hx, show (psi100 a₀ x).re * -((1 / a₀ ^ 2 - 2 / (a₀ * ‖x‖)) *
      (psi100 a₀ x).re) = (psi100 a₀ x).re ^ 2 * (2 / (a₀ * ‖x‖) - 1 / a₀ ^ 2) by ring,
      psi100_re_sq'' ha₀ x]
    simp only [pow_zero, one_mul]; field_simp [ha₀.ne', norm_ne_zero_iff.mpr hx]
  have h1 := (integrable_inv_norm_mul_exp_neg_mul (a := 2 / a₀) (by positivity)).const_mul
    (2 / a₀)
  have h0 := (integrable_norm_pow_mul_exp_neg_mul 0 (a := 2 / a₀) (by positivity)).const_mul
    (1 / a₀ ^ 2)
  rw [integral_congr_ae hae, integral_const_mul, integral_sub h1 h0, integral_const_mul,
    integral_const_mul, integral_inv_norm_mul_exp_neg_mul (a := 2 / a₀) (by positivity),
    integral_norm_pow_mul_exp_neg_mul 0 (a := 2 / a₀) (by positivity)]
  norm_num [Nat.factorial]; field_simp [Real.pi_ne_zero, ha₀.ne']; ring

/-- Ground-state fourth-order Laplacian expectation
$\int (\Delta \psi_{100}(x))^2\,dx = 5 / a_0^4$ (`GS_St.tex:238`). -/
theorem expect_laplacian_sq_psi100 {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∫ x : E3, (Δ (fun y : E3 ↦ (psi100 a₀ y).re) x) ^ 2 = 5 / a₀ ^ 4 := by
  have h0 := (integrable_norm_pow_mul_exp_neg_mul 0 (a := 2 / a₀) (by positivity)).const_mul
    (1 / a₀ ^ 4)
  have h1 := (integrable_inv_norm_mul_exp_neg_mul (a := 2 / a₀) (by positivity)).const_mul
    (4 / a₀ ^ 3)
  have h2 := (integrable_inv_norm_sq_mul_exp_neg_mul (a := 2 / a₀) (by positivity)).const_mul
    (4 / a₀ ^ 2)
  have h01 : Integrable (fun x : E3 ↦ (1 / a₀ ^ 4) * (‖x‖ ^ 0 * Real.exp (-(2 / a₀) * ‖x‖)) -
      (4 / a₀ ^ 3) * (‖x‖⁻¹ * Real.exp (-(2 / a₀) * ‖x‖))) := h0.sub h1
  have hae : (fun x : E3 ↦ (Δ (fun y : E3 ↦ (psi100 a₀ y).re) x) ^ 2) =ᵐ[volume]
      fun x : E3 ↦ (Real.pi * a₀ ^ 3)⁻¹ *
        (((1 / a₀ ^ 4) * (‖x‖ ^ 0 * Real.exp (-(2 / a₀) * ‖x‖)) -
          (4 / a₀ ^ 3) * (‖x‖⁻¹ * Real.exp (-(2 / a₀) * ‖x‖))) +
         (4 / a₀ ^ 2) * ((‖x‖ ^ 2)⁻¹ * Real.exp (-(2 / a₀) * ‖x‖))) := by
    filter_upwards [ae_ne_zero_e3] with x hx
    rw [laplacian_psi100Real ha₀ hx, mul_pow, psi100_re_sq'' ha₀ x]
    simp only [pow_zero, one_mul]; field_simp [ha₀.ne', norm_ne_zero_iff.mpr hx]; ring
  rw [integral_congr_ae hae, integral_const_mul, integral_add h01 h2, integral_sub h0 h1,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_norm_pow_mul_exp_neg_mul 0 (a := 2 / a₀) (by positivity),
    integral_inv_norm_mul_exp_neg_mul (a := 2 / a₀) (by positivity),
    integral_inv_norm_sq_mul_exp_neg_mul (a := 2 / a₀) (by positivity)]
  norm_num [Nat.factorial]; field_simp [Real.pi_ne_zero, ha₀.ne']; ring

private lemma laplacian_inv_norm_mul_exp_neg_mul' {c : ℝ} {x : E3} (hx : x ≠ 0) :
    Δ (fun y : E3 ↦ ‖y‖⁻¹ * Real.exp (-c * ‖y‖)) x = (c ^ 2 / ‖x‖) * Real.exp (-c * ‖x‖) := by
  let F : ℝ → ℝ := fun r ↦ r⁻¹ * Real.exp (-c * r); have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hF : ContDiffAt ℝ 2 F ‖x‖ := (contDiffAt_id.inv hx0).mul
    (by fun_prop : ContDiff ℝ 2 fun r ↦ Real.exp (-c * r)).contDiffAt
  have hexp : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ Real.exp (-c * t)) (-c * Real.exp (-c * r)) r :=
    fun r ↦ by simpa [mul_comm] using ((hasDerivAt_id' r).const_mul (-c)).exp
  have hd1 : ∀ r : ℝ, r ≠ 0 → HasDerivAt F ((-r⁻¹ ^ 2 - c * r⁻¹) * Real.exp (-c * r)) r :=
    fun r hr ↦ ((hasDerivAt_inv hr).mul (hexp r)).congr_deriv (by simp only [inv_pow]; ring)
  have hc : HasDerivAt (fun t : ℝ ↦ -t⁻¹ ^ 2 - c * t⁻¹) (2 * ‖x‖⁻¹ ^ 3 + c * ‖x‖⁻¹ ^ 2) ‖x‖ :=
    (((hasDerivAt_inv hx0).pow 2).neg.sub ((hasDerivAt_inv hx0).const_mul c)).congr_deriv
      (by simp only [inv_pow]; field_simp [hx0]; ring)
  have hd2 : HasDerivAt (deriv F)
      ((2 * ‖x‖⁻¹ ^ 3 + 2 * c * ‖x‖⁻¹ ^ 2 + c ^ 2 * ‖x‖⁻¹) * Real.exp (-c * ‖x‖)) ‖x‖ :=
    ((hc.mul (hexp ‖x‖)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_ne.mem_nhds hx0] with t ht using (hd1 t ht).deriv)).congr_deriv
      (by ring)
  change Δ (fun y : E3 ↦ F ‖y‖) x = _
  rw [hF.laplacian_comp_norm hx, finrank_euclideanSpace_fin, (hd1 ‖x‖ hx0).deriv, hd2.deriv]
  norm_num; field_simp [hx0]; ring

/-- Pointwise iterated Laplacian $\Delta(\Delta \psi_{100})(x)$ away from the origin. -/
theorem laplacian_laplacian_psi100Real {a₀ : ℝ} (ha₀ : 0 < a₀) {x : E3} (hx : x ≠ 0) :
    Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) x =
      (1 / a₀ ^ 4 - 4 / (a₀ ^ 3 * ‖x‖)) * (psi100 a₀ x).re := by
  let N : ℝ := (Real.sqrt (Real.pi * a₀ ^ 3))⁻¹
  let g1 : E3 → ℝ := fun y ↦ Real.exp (-(1 / a₀) * ‖y‖)
  let g2 : E3 → ℝ := fun y ↦ ‖y‖⁻¹ * Real.exp (-(1 / a₀) * ‖y‖)
  let f1 : E3 → ℝ := (1 / a₀ ^ 2) • g1; let f2 : E3 → ℝ := (2 / a₀) • g2
  have hg1 : ContDiffAt ℝ 2 g1 x :=
    (by fun_prop : ContDiff ℝ 2 fun r : ℝ ↦ Real.exp (-(1 / a₀) * r)).contDiffAt.comp x
      (contDiffAt_norm ℝ hx)
  have hg2 : ContDiffAt ℝ 2 g2 x := ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).mul hg1
  have hc1 : ContDiffAt ℝ 2 f1 x := hg1.const_smul (1 / a₀ ^ 2)
  have hc2 : ContDiffAt ℝ 2 f2 x := hg2.const_smul (2 / a₀)
  have h12 : ContDiffAt ℝ 2 (f1 - f2) x := hc1.sub hc2
  have hae : Δ (fun y : E3 ↦ (psi100 a₀ y).re) =ᶠ[𝓝 x] N • (f1 - f2) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    rw [laplacian_psi100Real ha₀ hy, psi100_re_eq'']
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, f1, f2, g1, g2, N]
    field_simp [ha₀.ne', norm_ne_zero_iff.mpr hy]
  rw [(laplacian_congr_nhds hae).eq_of_nhds, laplacian_smul N h12, hc1.laplacian_sub hc2]
  dsimp only [f1, f2]
  rw [laplacian_smul _ hg1, laplacian_smul _ hg2, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    laplacian_exp_neg_mul_norm hx, laplacian_inv_norm_mul_exp_neg_mul' hx, psi100_re_eq'']
  dsimp [N, g1, g2]; field_simp [ha₀.ne', norm_ne_zero_iff.mpr hx]; ring

/-- Complex Laplacian of `psi100 a₀` equals the real coercion of its real Laplacian. -/
theorem laplacian_psi100_eq_ofReal (a₀ : ℝ) (x : E3) :
    Δ (psi100 a₀) x = ((Δ (fun y : E3 ↦ (psi100 a₀ y).re) x : ℝ) : ℂ) := by
  have heq : psi100 a₀ = fun y : E3 ↦ Complex.ofRealCLM ((psi100 a₀ y).re) := funext fun y ↦ by
    rw [psi100_eq_ofReal'', Complex.ofReal_re]; rfl
  rw [heq]
  have hL : ∀ f : E3 → ℝ, Δ (fun y ↦ Complex.ofRealCLM (f y)) x = Complex.ofRealCLM (Δ f x) := by
    intro f
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply,
      TauCeti.traceL_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfd : fderiv ℝ (fun y ↦ Complex.ofRealCLM (f y)) =
        fun y ↦ Complex.ofRealCLM.comp (fderiv ℝ f y) := by
      ext y v
      by_cases hy : DifferentiableAt ℝ f y
      · exact congrArg (fun L : E3 →L[ℝ] ℂ ↦ L v)
          (Complex.ofRealCLM.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
      · have hny : ¬DifferentiableAt ℝ (fun z ↦ Complex.ofRealCLM (f z)) y := fun hc ↦ hy <| by
          simpa [Function.comp_def] using
            (Complex.reCLM.hasFDerivAt.comp y hc.hasFDerivAt).differentiableAt
        rw [fderiv_zero_of_not_differentiableAt hy, fderiv_zero_of_not_differentiableAt hny]
        simp
    rw [hfd]
    let T : (E3 →L[ℝ] ℝ) →L[ℝ] (E3 →L[ℝ] ℂ) :=
      ContinuousLinearMap.compL ℝ E3 ℝ ℂ Complex.ofRealCLM
    change (fderiv ℝ (T ∘ fderiv ℝ f) x) _ _ = _
    by_cases h2 : DifferentiableAt ℝ (fderiv ℝ f) x
    · rw [(T.hasFDerivAt.comp x h2.hasFDerivAt).fderiv]; rfl
    · have hn2 : ¬DifferentiableAt ℝ (T ∘ fderiv ℝ f) x := fun hc ↦ h2 <| by
        let S : (E3 →L[ℝ] ℂ) →L[ℝ] (E3 →L[ℝ] ℝ) :=
          ContinuousLinearMap.compL ℝ E3 ℂ ℝ Complex.reCLM
        have hST : ∀ y, S (T (fderiv ℝ f y)) = fderiv ℝ f y := fun y ↦ by ext v; simp [S, T]
        simpa [Function.comp_def, hST] using (S.hasFDerivAt.comp x hc.hasFDerivAt).differentiableAt
      rw [fderiv_zero_of_not_differentiableAt h2, fderiv_zero_of_not_differentiableAt hn2]
      simp
  exact hL (fun y ↦ (psi100 a₀ y).re)

/-- `Δ (psi100 a₀)` lies in `L²(E3)` when `0 < a₀`. -/
theorem memLp_laplacian_psi100 {a₀ : ℝ} (ha₀ : 0 < a₀) : MemLp (Δ (psi100 a₀)) 2 volume := by
  let g_ae : E3 → ℂ := fun x ↦
    (((Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ * (1 / a₀ ^ 2 - 2 / (a₀ * ‖x‖)) *
      Real.exp (-(1 / a₀) * ‖x‖) : ℝ) : ℂ)
  have hae : Δ (psi100 a₀) =ᵐ[volume] g_ae := by
    filter_upwards [ae_ne_zero_e3] with x hx
    rw [laplacian_psi100_eq_ofReal, laplacian_psi100Real ha₀ hx, psi100_re_eq'']
    dsimp [g_ae]; congr 1; ring
  have hm : AEStronglyMeasurable (Δ (psi100 a₀)) volume :=
    (by dsimp [g_ae]; fun_prop : AEStronglyMeasurable g_ae volume).congr hae.symm
  rw [memLp_two_iff_integrable_sq_norm hm]
  refine (((integrable_norm_pow_mul_exp_neg_mul 0 (a := 2 / a₀) (by positivity)).const_mul
    (2 * (1 / a₀ ^ 2) ^ 2 * (Real.pi * a₀ ^ 3)⁻¹)).add
    ((integrable_inv_norm_sq_mul_exp_neg_mul (a := 2 / a₀) (by positivity)).const_mul
      (2 * (2 / a₀) ^ 2 * (Real.pi * a₀ ^ 3)⁻¹))).mono' (hm.norm.pow 2) ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), hx]; dsimp [g_ae]
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, inv_pow,
    Real.sq_sqrt (by positivity), ← Real.exp_nat_mul, Nat.cast_ofNat,
    show 2 * (-(1 / a₀) * ‖x‖) = -(2 / a₀) * ‖x‖ by ring]
  have hsq : (1 / a₀ ^ 2 - 2 / (a₀ * ‖x‖)) ^ 2 ≤
      2 * (1 / a₀ ^ 2) ^ 2 + 2 * (2 / a₀) ^ 2 * (‖x‖ ^ 2)⁻¹ := by
    rw [show 2 / (a₀ * ‖x‖) = (2 / a₀) * ‖x‖⁻¹ by ring, ← inv_pow ‖x‖ 2]
    nlinarith [sq_nonneg (1 / a₀ ^ 2 + (2 / a₀) * ‖x‖⁻¹)]
  have hbd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
    (by positivity : 0 ≤ (Real.pi * a₀ ^ 3)⁻¹)) (Real.exp_pos (-(2 / a₀) * ‖x‖)).le
  simp only [pow_zero, one_mul]; linarith

/-- $L^2(\mathbb{R}^3)$ embedding of $\Delta \psi_{100}$. -/
def laplacianPsi100Lp (a₀ : ℝ) (ha₀ : 0 < a₀) : Lp ℂ 2 (volume : Measure E3) :=
  (memLp_laplacian_psi100 ha₀).toLp (Δ (psi100 a₀))

theorem laplacianPsi100Lp_def (a₀ : ℝ) (ha₀ : 0 < a₀) :
    laplacianPsi100Lp a₀ ha₀ = (memLp_laplacian_psi100 ha₀).toLp (Δ (psi100 a₀)) := by
  rw [laplacianPsi100Lp]

/-- Almost-everywhere representative of `laplacianPsi100Lp a₀ ha₀`. -/
theorem laplacianPsi100Lp_coeFn (a₀ : ℝ) (ha₀ : 0 < a₀) :
    (laplacianPsi100Lp a₀ ha₀ : E3 → ℂ) =ᵐ[volume] Δ (psi100 a₀) := by
  rw [laplacianPsi100Lp_def]; exact (memLp_laplacian_psi100 ha₀).coeFn_toLp

/-- Exact $L^2$ norm squared `‖laplacianPsi100Lp a₀ ha₀‖ ^ 2 = 5 / a₀ ^ 4` (`GS_St.tex:238`). -/
theorem norm_laplacianPsi100Lp_sq {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ‖laplacianPsi100Lp a₀ ha₀‖ ^ 2 = 5 / a₀ ^ 4 := by
  rw [laplacianPsi100Lp_def, norm_toLp_sq_eq_integral, ← expect_laplacian_sq_psi100 ha₀]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [laplacian_psi100_eq_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Exact $L^2$ kinetic inner product `⟪psi100Lp a₀ ha₀, -laplacianPsi100Lp a₀ ha₀⟫_ℂ = 1 / a₀ ^ 2`.
-/
theorem inner_psi100Lp_neg_laplacianPsi100Lp {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ⟪psi100Lp a₀ ha₀, -laplacianPsi100Lp a₀ ha₀⟫_ℂ = ((1 / a₀ ^ 2 : ℝ) : ℂ) := by
  rw [inner_neg_right, psi100Lp_def, laplacianPsi100Lp_def, inner_toLp_eq_integral,
    ← expect_neg_laplacian_psi100 ha₀, ← integral_neg]
  have heq : (∫ x : E3, -(starRingEnd ℂ (psi100 a₀ x) * Δ (psi100 a₀) x)) =
      ∫ x : E3, (((psi100 a₀ x).re * (-Δ (fun y : E3 ↦ (psi100 a₀ y).re) x) : ℝ) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [psi100_eq_ofReal'', Complex.conj_ofReal, laplacian_psi100_eq_ofReal, Complex.ofReal_re]
    push_cast; ring
  rw [heq]; exact integral_ofReal

end Papers.arxiv_2505_12985
