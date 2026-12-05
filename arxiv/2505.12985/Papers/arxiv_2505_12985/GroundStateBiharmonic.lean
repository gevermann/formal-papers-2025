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

public import Papers.arxiv_2505_12985.GroundStateLaplacian
public import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakLaplacianLp

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Distributional Biharmonic Analysis of the $1s$ Hydrogen Ground State

Companion module to `GroundStateStark` for Section 3.1 (`GS_St.tex:228-276`) of
`arXiv:2505.12985v1` under standard Lean axioms. Proves that for every smooth compactly
supported test function $\varphi \in C_c^\infty(\mathbb{R}^3, \mathbb{R})$,
$$\int \Delta \varphi \, \Delta \psi_{100}
  = \int \varphi \, \Delta_{\mathrm{pt}}(\Delta_{\mathrm{pt}} \psi_{100})
    + \frac{8\pi}{a_0} \psi_{100}(0) \, \varphi(0)$$
(`integral_laplacian_mul_laplacian_psi100Real`), deduces
`laplacianPsi100Lp a₀ ha₀ ∉ (TauCeti.weakLaplacianLp E3 ℂ 2).domain`
(`not_mem_domain_weakLaplacianLp_laplacianPsi100Lp`), and records the pointwise contrast
$-3 / a_0^4$ vs. $+5 / a_0^4$ (`integral_psi100_mul_laplacian_laplacian_psi100Real`).
-/

public section

noncomputable section

namespace Papers.arxiv_2505_12985

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ComplexConjugate ContDiff Distributions ENNReal RealInnerProductSpace

private lemma psi100_eq_ofReal' (a₀ : ℝ) (x : E3) : psi100 a₀ x =
    (((Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ * Real.exp (-(1 / a₀) * ‖x‖) : ℝ) : ℂ) := by
  rw [psi100_apply, ← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 3; ring

private lemma psi100_re_eq' (a₀ : ℝ) (x : E3) : (psi100 a₀ x).re =
    (Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ * Real.exp (-(1 / a₀) * ‖x‖) := by
  rw [psi100_eq_ofReal', Complex.ofReal_re]

private lemma psi100_re_sq' {a₀ : ℝ} (ha₀ : 0 < a₀) (x : E3) :
    (psi100 a₀ x).re ^ 2 = (Real.pi * a₀ ^ 3)⁻¹ * Real.exp (-(2 / a₀) * ‖x‖) := by
  rw [psi100_re_eq', mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  congr 2; push_cast; ring

private lemma integrable_mul_inv_norm_of_hasCompactSupport {f : E3 → ℝ} (hf : Continuous f)
    (hfc : HasCompactSupport f) : Integrable (fun x : E3 ↦ f x * ‖x‖⁻¹) volume := by
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf
  obtain ⟨R, hR⟩ := hfc.isCompact.isBounded.subset_closedBall (0 : E3)
  refine ((integrable_inv_norm_mul_exp_neg_mul (a := 1) one_pos).const_mul
    (max C 0 * Real.exp (max R 0))).mono'
    (hf.aestronglyMeasurable.mul continuous_norm.measurable.inv.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ tsupport f
  · have hnx : ‖x‖ ≤ max R 0 :=
      (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)
    have hexp : 1 ≤ Real.exp (max R 0) * Real.exp (-1 * ‖x‖) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
    rw [norm_mul, norm_inv, norm_norm]
    calc ‖f x‖ * ‖x‖⁻¹ ≤ max C 0 * ‖x‖⁻¹ :=
          mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left C 0))
            (inv_nonneg.mpr (norm_nonneg _))
      _ = max C 0 * ‖x‖⁻¹ * 1 := (mul_one _).symm
      _ ≤ max C 0 * ‖x‖⁻¹ * (Real.exp (max R 0) * Real.exp (-1 * ‖x‖)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = max C 0 * Real.exp (max R 0) * (‖x‖⁻¹ * Real.exp (-1 * ‖x‖)) := by ring
  · have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [h0, zero_mul, norm_zero]; positivity

private lemma contDiff_norm_sq_e3 : ContDiff ℝ 2 (fun y : E3 ↦ ‖y‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq, id_eq] using
    (contDiff_id (E := E3)).inner ℝ contDiff_id

private lemma laplacian_exp_neg_div_sqrt_sq_add {a₀ ε : ℝ} (ha₀ : 0 < a₀) (hε : 0 < ε) (x : E3) :
    Δ (fun y : E3 ↦ Real.exp (-Real.sqrt (‖y‖ ^ 2 + ε ^ 2) / a₀)) x =
      (‖x‖ ^ 2 / (a₀ ^ 2 * (‖x‖ ^ 2 + ε ^ 2)) -
        (2 * ‖x‖ ^ 2 + 3 * ε ^ 2) /
          (a₀ * (‖x‖ ^ 2 + ε ^ 2) * Real.sqrt (‖x‖ ^ 2 + ε ^ 2))) *
        Real.exp (-Real.sqrt (‖x‖ ^ 2 + ε ^ 2) / a₀) := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (-Real.sqrt t / a₀)
  let q : E3 → ℝ := fun y ↦ ‖y‖ ^ 2 + ε ^ 2
  have hqx : 0 < q x := by dsimp [q]; positivity
  have hs : Real.sqrt (q x) ≠ 0 := (Real.sqrt_pos.mpr hqx).ne'
  have hsq : Real.sqrt (q x) ^ 2 = q x := Real.sq_sqrt hqx.le
  have hF_d1 : ∀ t > 0, HasDerivAt F
      (-(2 * a₀ * Real.sqrt t)⁻¹ * Real.exp (-Real.sqrt t / a₀)) t := fun t ht ↦ by
    have harg : HasDerivAt (fun s : ℝ ↦ -Real.sqrt s / a₀) (-(2 * a₀ * Real.sqrt t)⁻¹) t :=
      (((Real.hasDerivAt_sqrt ht.ne').fun_neg).div_const a₀).congr_deriv
        (by field_simp [ha₀.ne', (Real.sqrt_pos.mpr ht).ne'])
    exact harg.exp.congr_deriv (by ring)
  have hF_d2 : HasDerivAt (deriv F)
      ((1 / (4 * a₀ ^ 2 * q x) + 1 / (4 * a₀ * q x * Real.sqrt (q x))) *
        Real.exp (-Real.sqrt (q x) / a₀)) (q x) := by
    have hinv : HasDerivAt (fun y : ℝ ↦ -(2 * a₀ * Real.sqrt y)⁻¹)
        ((4 * a₀ * q x * Real.sqrt (q x))⁻¹) (q x) :=
      ((((Real.hasDerivAt_sqrt hqx.ne').const_mul (2 * a₀)).inv (by positivity)).fun_neg)
        |>.congr_deriv
        (by
          field_simp [ha₀.ne', hs, hqx.ne']
          generalize Real.sqrt (q x) = sv at hsq ⊢; rw [← hsq]; ring)
    refine ((hinv.mul (hF_d1 (q x) hqx)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioi.mem_nhds hqx] with t ht; exact (hF_d1 t ht).deriv)).congr_deriv
      (by
        dsimp only [F]; field_simp [ha₀.ne', hs, hqx.ne']
        generalize Real.sqrt (q x) = sv at hsq ⊢; rw [← hsq]; ring)
  have hq_cd : ContDiff ℝ 2 q := contDiff_norm_sq_e3.add contDiff_const
  have hF_cd : ContDiffAt ℝ 2 F (q x) := ((contDiffAt_id.sqrt hqx.ne').neg.div_const a₀).exp
  have hgradq : ‖gradient q x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    have hgr : HasGradientAt q ((2 : ℝ) • x) x := hasGradientAt_iff_hasFDerivAt.mpr
      (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (ε ^ 2)).congr_fderiv (by ext v; simp))
    rw [hgr.gradient, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow]; ring
  have hΔq : Δ q x = 6 := by
    change Δ ((fun y : E3 ↦ ‖y‖ ^ 2) + fun _ : E3 ↦ ε ^ 2) x = 6
    rw [contDiff_norm_sq_e3.contDiffAt.laplacian_add contDiffAt_const]
    simp [TauCeti.laplacian_norm_sq]; norm_num
  change Δ (F ∘ q) x = _
  rw [hF_cd.laplacian_comp hq_cd.contDiffAt, hgradq, hΔq, (hF_d1 (q x) hqx).deriv, hF_d2.deriv]
  dsimp only [q] at hs hsq hqx ⊢
  field_simp [ha₀.ne', hs, hqx.ne']
  generalize Real.sqrt (‖x‖ ^ 2 + ε ^ 2) = sv at hsq ⊢
  have hq' : ‖x‖ ^ 2 + ε ^ 2 = sv ^ 2 := hsq.symm
  grind

private lemma laplacian_inv_sqrt_mul_exp_sub_one {a₀ ε : ℝ} (ha₀ : 0 < a₀) (hε : 0 < ε) (x : E3) :
    Δ (fun y : E3 ↦ (Real.exp (-Real.sqrt (‖y‖ ^ 2 + ε ^ 2) / a₀) - 1) /
        Real.sqrt (‖y‖ ^ 2 + ε ^ 2)) x =
      (‖x‖ ^ 2 / (a₀ ^ 2 * (‖x‖ ^ 2 + ε ^ 2) * Real.sqrt (‖x‖ ^ 2 + ε ^ 2))) *
          Real.exp (-Real.sqrt (‖x‖ ^ 2 + ε ^ 2) / a₀) -
        (3 * ε ^ 2 / ((‖x‖ ^ 2 + ε ^ 2) ^ 2 * Real.sqrt (‖x‖ ^ 2 + ε ^ 2))) *
          (Real.exp (-Real.sqrt (‖x‖ ^ 2 + ε ^ 2) / a₀) - 1 +
            (Real.sqrt (‖x‖ ^ 2 + ε ^ 2) / a₀) *
              Real.exp (-Real.sqrt (‖x‖ ^ 2 + ε ^ 2) / a₀)) := by
  let F : ℝ → ℝ := fun t ↦ (Real.exp (-Real.sqrt t / a₀) - 1) / Real.sqrt t
  let q : E3 → ℝ := fun y ↦ ‖y‖ ^ 2 + ε ^ 2
  have hqx : 0 < q x := by dsimp [q]; positivity
  have hs : Real.sqrt (q x) ≠ 0 := (Real.sqrt_pos.mpr hqx).ne'
  have hsq : Real.sqrt (q x) ^ 2 = q x := Real.sq_sqrt hqx.le
  have hF_d1 : ∀ t > 0, HasDerivAt F
      ((-(2 * a₀ * t)⁻¹ * Real.exp (-Real.sqrt t / a₀)) -
        (2 * t * Real.sqrt t)⁻¹ * (Real.exp (-Real.sqrt t / a₀) - 1)) t := fun t ht ↦ by
    have hst : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hnum : HasDerivAt (fun s : ℝ ↦ Real.exp (-Real.sqrt s / a₀) - 1)
        (-(2 * a₀ * Real.sqrt t)⁻¹ * Real.exp (-Real.sqrt t / a₀)) t := by
      have harg : HasDerivAt (fun s : ℝ ↦ -Real.sqrt s / a₀) (-(2 * a₀ * Real.sqrt t)⁻¹) t :=
        (((Real.hasDerivAt_sqrt ht.ne').fun_neg).div_const a₀).congr_deriv
          (by field_simp [ha₀.ne', hst])
      exact (harg.exp.sub_const 1).congr_deriv (by ring)
    exact (hnum.div (Real.hasDerivAt_sqrt ht.ne') hst).congr_deriv
      (by
        field_simp [ha₀.ne', hst, ht.ne']
        generalize Real.sqrt t = sv at hsqt ⊢; rw [← hsqt]; ring)
  have hF_d2 : HasDerivAt (deriv F)
      ((1 / (4 * a₀ ^ 2 * q x * Real.sqrt (q x)) + 3 / (4 * a₀ * q x ^ 2)) *
          Real.exp (-Real.sqrt (q x) / a₀) +
        (3 / (4 * q x ^ 2 * Real.sqrt (q x))) * (Real.exp (-Real.sqrt (q x) / a₀) - 1)) (q x) := by
    have hA : HasDerivAt (fun t : ℝ ↦ -(2 * a₀ * t)⁻¹ * Real.exp (-Real.sqrt t / a₀))
        (((2 * a₀ * q x ^ 2)⁻¹ + (4 * a₀ ^ 2 * q x * Real.sqrt (q x))⁻¹) *
          Real.exp (-Real.sqrt (q x) / a₀)) (q x) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -(2 * a₀ * t)⁻¹) ((2 * a₀ * q x ^ 2)⁻¹) (q x) :=
        ((((hasDerivAt_id' (q x)).const_mul (2 * a₀)).inv (by positivity)).fun_neg).congr_deriv
          (by field_simp [ha₀.ne', hqx.ne'])
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.sqrt t / a₀))
          (-(2 * a₀ * Real.sqrt (q x))⁻¹ * Real.exp (-Real.sqrt (q x) / a₀)) (q x) :=
        ((((Real.hasDerivAt_sqrt hqx.ne').fun_neg).div_const a₀).exp).congr_deriv
          (by field_simp [ha₀.ne', hs])
      exact (h1.mul h2).congr_deriv
        (by
          field_simp [ha₀.ne', hs, hqx.ne']
          generalize Real.sqrt (q x) = sv at hsq ⊢; rw [← hsq]; ring)
    have hB : HasDerivAt (fun t : ℝ ↦ (2 * t * Real.sqrt t)⁻¹ * (Real.exp (-Real.sqrt t / a₀) - 1))
        (-(3 / (4 * q x ^ 2 * Real.sqrt (q x))) * (Real.exp (-Real.sqrt (q x) / a₀) - 1) -
          (4 * a₀ * q x ^ 2)⁻¹ * Real.exp (-Real.sqrt (q x) / a₀)) (q x) := by
      have hden : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.sqrt t) (3 * Real.sqrt (q x)) (q x) :=
        (((hasDerivAt_id' (q x)).const_mul 2).mul (Real.hasDerivAt_sqrt hqx.ne')).congr_deriv
          (by
            field_simp [hs]
            generalize Real.sqrt (q x) = sv at hsq ⊢; rw [← hsq]; ring)
      have h1 : HasDerivAt (fun t : ℝ ↦ (2 * t * Real.sqrt t)⁻¹)
          (-(3 / (4 * q x ^ 2 * Real.sqrt (q x)))) (q x) :=
        (hden.inv (by positivity)).congr_deriv (by field_simp [hs, hqx.ne']; ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.sqrt t / a₀) - 1)
          (-(2 * a₀ * Real.sqrt (q x))⁻¹ * Real.exp (-Real.sqrt (q x) / a₀)) (q x) :=
        (((((Real.hasDerivAt_sqrt hqx.ne').fun_neg).div_const a₀).exp).sub_const 1).congr_deriv
          (by field_simp [ha₀.ne', hs])
      exact (h1.mul h2).congr_deriv
        (by
          field_simp [ha₀.ne', hs, hqx.ne']
          generalize Real.sqrt (q x) = sv at hsq ⊢; rw [← hsq]; ring)
    refine ((hA.sub hB).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioi.mem_nhds hqx] with t ht; exact (hF_d1 t ht).deriv)).congr_deriv
      (by field_simp [ha₀.ne', hs, hqx.ne']; ring)
  have hq_cd : ContDiff ℝ 2 q := contDiff_norm_sq_e3.add contDiff_const
  have hF_cd : ContDiffAt ℝ 2 F (q x) :=
    (((contDiffAt_id.sqrt hqx.ne').neg.div_const a₀).exp.sub contDiffAt_const).div
      (contDiffAt_id.sqrt hqx.ne') hs
  have hgradq : ‖gradient q x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    have hgr : HasGradientAt q ((2 : ℝ) • x) x := hasGradientAt_iff_hasFDerivAt.mpr
      (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (ε ^ 2)).congr_fderiv (by ext v; simp))
    rw [hgr.gradient, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow]; ring
  have hΔq : Δ q x = 6 := by
    change Δ ((fun y : E3 ↦ ‖y‖ ^ 2) + fun _ : E3 ↦ ε ^ 2) x = 6
    rw [contDiff_norm_sq_e3.contDiffAt.laplacian_add contDiffAt_const]
    simp [TauCeti.laplacian_norm_sq]; norm_num
  change Δ (F ∘ q) x = _
  rw [hF_cd.laplacian_comp hq_cd.contDiffAt, hgradq, hΔq, (hF_d1 (q x) hqx).deriv, hF_d2.deriv]
  dsimp only [q] at hs hsq hqx ⊢
  field_simp [ha₀.ne', hs, hqx.ne']
  generalize Real.sqrt (‖x‖ ^ 2 + ε ^ 2) = sv at hsq ⊢
  have hq' : ‖x‖ ^ 2 + ε ^ 2 = sv ^ 2 := hsq.symm
  grind

private lemma exp_sub_one_add_mul_exp_abs_le_sq {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) - 1 + u * Real.exp (-u)| ≤ u ^ 2 := by
  have h1 : (1 + u) * Real.exp (-u) ≤ 1 := by
    calc (1 + u) * Real.exp (-u) ≤ Real.exp u * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp u]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : 1 - u ^ 2 ≤ (1 + u) * Real.exp (-u) := by
    calc 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
      _ ≤ (1 + u) * Real.exp (-u) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-u)]) (by linarith)
  rw [abs_le]; constructor <;> linarith

private lemma integral_laplacian_mul_exp_neg_div {a₀ : ℝ} (ha₀ : 0 < a₀) {φ : E3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x : E3, Δ φ x * Real.exp (-‖x‖ / a₀) =
      ∫ x : E3, φ x * ((1 / a₀ ^ 2 - 2 / (a₀ * ‖x‖)) * Real.exp (-‖x‖ / a₀)) := by
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let f : ℕ → E3 → ℝ := fun n x ↦ Real.exp (-Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2) / a₀)
  have hε_pos : ∀ n, 0 < ε n := fun _ ↦ by dsimp [ε]; positivity
  have hf_cd : ∀ n, ContDiff ℝ 2 (f n) := fun n ↦
    (((contDiff_norm_sq_e3.add contDiff_const).sqrt
      fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n))).ne').neg.div_const
      a₀).exp
  have hgreen : ∀ n, (∫ x, Δ φ x * f n x) = ∫ x, φ x * Δ (f n) x := fun n ↦ by
    let ψ : 𝓓((⊤ : Opens E3), ℝ) := ⟨φ, hφ, hφc, subset_univ _⟩
    simpa [ψ, smul_eq_mul] using
      (hf_cd n).contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
  have hε0 : Tendsto (fun n ↦ (ε n) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa [ε, zero_pow two_ne_zero] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).pow 2
  have hsqrt : ∀ x : E3, Tendsto (fun n ↦ Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2)) atTop (𝓝 ‖x‖) :=
    fun x ↦ by
      simpa [Real.sqrt_sq (norm_nonneg x)] using (by simpa using tendsto_const_nhds.add hε0 :
        Tendsto (fun n ↦ ‖x‖ ^ 2 + (ε n) ^ 2) atTop (𝓝 (‖x‖ ^ 2))).sqrt
  have hL : Tendsto (fun n ↦ ∫ x, Δ φ x * f n x) atTop
      (𝓝 (∫ x, Δ φ x * Real.exp (-‖x‖ / a₀))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖Δ φ x‖)
      (fun n ↦ ((hφ.of_le (by simp)).continuous_laplacian.mul (hf_cd n).continuous)
        |>.aestronglyMeasurable)
      ((hφ.of_le (by simp)).continuous_laplacian.norm.integrable_of_hasCompactSupport
        hφc.laplacian.norm) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦
        tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
          ((hsqrt x).neg.div_const a₀)))
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (Real.sqrt_nonneg _)) ha₀.le))
  have hbound_int : Integrable (fun x : E3 ↦ ‖φ x‖ * (1 / a₀ ^ 2 + 3 / (a₀ * ‖x‖))) volume := by
    have h1 := (hφ.continuous.norm.integrable_of_hasCompactSupport (μ := (volume : Measure E3))
      hφc.norm).mul_const (1 / a₀ ^ 2)
    have h2 : Integrable (fun x : E3 ↦ ‖φ x‖ * (3 / (a₀ * ‖x‖))) volume :=
      ((integrable_mul_inv_norm_of_hasCompactSupport hφ.continuous.norm hφc.norm).const_mul
        (3 / a₀)).congr (ae_of_all _ fun _ ↦ by ring)
    exact (h1.add h2).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  have hR : Tendsto (fun n ↦ ∫ x, φ x * Δ (f n) x) atTop
      (𝓝 (∫ x, φ x * ((1 / a₀ ^ 2 - 2 / (a₀ * ‖x‖)) * Real.exp (-‖x‖ / a₀)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖φ x‖ * (1 / a₀ ^ 2 + 3 / (a₀ * ‖x‖)))
      (fun n ↦ (hφ.continuous.mul (hf_cd n).continuous_laplacian).aestronglyMeasurable)
      hbound_int (fun n ↦ ?_) ?_
    · filter_upwards [ae_ne_zero_e3] with x hx
      rw [laplacian_exp_neg_div_sqrt_sq_add ha₀ (hε_pos n) x, norm_mul, norm_mul]
      set q := ‖x‖ ^ 2 + (ε n) ^ 2; set s := Real.sqrt q
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx; have hq : 0 < q := by positivity
      have hs : ‖x‖ ≤ s := (Real.sqrt_sq (norm_nonneg x)).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
      have hA : ‖x‖ ^ 2 / (a₀ ^ 2 * q) ≤ 1 / a₀ ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (ε n), sq_pos_of_pos ha₀]
      have hB : (2 * ‖x‖ ^ 2 + 3 * (ε n) ^ 2) / (a₀ * q * s) ≤ 3 / (a₀ * ‖x‖) := calc
        _ ≤ (3 * q) / (a₀ * q * s) :=
            div_le_div_of_nonneg_right (by dsimp [q]; nlinarith [sq_nonneg ‖x‖]) (by positivity)
        _ = 3 / (a₀ * s) := by field_simp [ha₀.ne', hq.ne', (hx0.trans_le hs).ne']
        _ ≤ 3 / (a₀ * ‖x‖) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul_of_nonneg_left hs ha₀.le)
      have hcoef : ‖‖x‖ ^ 2 / (a₀ ^ 2 * q) - (2 * ‖x‖ ^ 2 + 3 * (ε n) ^ 2) / (a₀ * q * s)‖ ≤
          1 / a₀ ^ 2 + 3 / (a₀ * ‖x‖) := by
        rw [Real.norm_eq_abs, abs_le]
        have : 0 ≤ ‖x‖ ^ 2 / (a₀ ^ 2 * q) := by positivity
        have : 0 ≤ (2 * ‖x‖ ^ 2 + 3 * (ε n) ^ 2) / (a₀ * q * s) := by positivity
        constructor <;> linarith
      have hexp : ‖Real.exp (-s / a₀)‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Real.sqrt_nonneg _)) ha₀.le)
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _) hexp).trans hcoef)
        (norm_nonneg _)
    · filter_upwards [ae_ne_zero_e3] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      dsimp only [f]; simp_rw [laplacian_exp_neg_div_sqrt_sq_add ha₀ (hε_pos _) x]
      have ht : Tendsto (fun n ↦ ‖x‖ ^ 2 + (ε n) ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add hε0
      have hA : Tendsto (fun n ↦ ‖x‖ ^ 2 / (a₀ ^ 2 * (‖x‖ ^ 2 + (ε n) ^ 2))) atTop
          (𝓝 (1 / a₀ ^ 2)) := by
        have hq : Tendsto (fun n ↦ ‖x‖ ^ 2 / (a₀ ^ 2 * (‖x‖ ^ 2 + (ε n) ^ 2))) atTop
            (𝓝 (‖x‖ ^ 2 / (a₀ ^ 2 * ‖x‖ ^ 2))) :=
          (tendsto_const_nhds (x := ‖x‖ ^ 2)).div
            ((tendsto_const_nhds (x := a₀ ^ 2)).mul ht) (by positivity)
        rwa [show ‖x‖ ^ 2 / (a₀ ^ 2 * ‖x‖ ^ 2) = 1 / a₀ ^ 2 by field_simp [ha₀.ne', hx0.ne']] at hq
      have hB : Tendsto (fun n ↦ (2 * ‖x‖ ^ 2 + 3 * (ε n) ^ 2) /
          (a₀ * (‖x‖ ^ 2 + (ε n) ^ 2) * Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2))) atTop
          (𝓝 (2 / (a₀ * ‖x‖))) := by
        have hnum : Tendsto (fun n ↦ 2 * ‖x‖ ^ 2 + 3 * (ε n) ^ 2) atTop (𝓝 (2 * ‖x‖ ^ 2)) := by
          simpa using (tendsto_const_nhds (x := 2 * ‖x‖ ^ 2)).add
            ((tendsto_const_nhds (x := (3 : ℝ))).mul hε0)
        have hq : Tendsto (fun n ↦ (2 * ‖x‖ ^ 2 + 3 * (ε n) ^ 2) /
            (a₀ * (‖x‖ ^ 2 + (ε n) ^ 2) * Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2))) atTop
            (𝓝 ((2 * ‖x‖ ^ 2) / (a₀ * ‖x‖ ^ 2 * ‖x‖))) :=
          hnum.div (((tendsto_const_nhds (x := a₀)).mul ht).mul (hsqrt x)) (by positivity)
        rwa [show (2 * ‖x‖ ^ 2) / (a₀ * ‖x‖ ^ 2 * ‖x‖) = 2 / (a₀ * ‖x‖) by
          field_simp [ha₀.ne', hx0.ne']] at hq
      exact tendsto_const_nhds.mul ((hA.sub hB).mul
        (Real.continuous_exp.continuousAt.tendsto.comp ((hsqrt x).neg.div_const a₀)))
  simp_rw [hgreen] at hL; exact tendsto_nhds_unique hL hR

private lemma integral_laplacian_mul_exp_sub_one_div_norm {a₀ : ℝ} (ha₀ : 0 < a₀) {φ : E3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x : E3, Δ φ x * ((Real.exp (-‖x‖ / a₀) - 1) / ‖x‖) =
      ∫ x : E3, φ x * (Real.exp (-‖x‖ / a₀) / (a₀ ^ 2 * ‖x‖)) := by
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let f : ℕ → E3 → ℝ :=
    fun n x ↦ (Real.exp (-Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2) / a₀) - 1) /
      Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2)
  have hε_pos : ∀ n, 0 < ε n := fun _ ↦ by dsimp [ε]; positivity
  have hf_cd : ∀ n, ContDiff ℝ 2 (f n) := fun n ↦
    ((((contDiff_norm_sq_e3.add contDiff_const).sqrt
      fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n))).ne').neg.div_const
      a₀).exp.sub contDiff_const).div
      ((contDiff_norm_sq_e3.add contDiff_const).sqrt
        fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n))).ne')
      (fun _ ↦ (Real.sqrt_pos.mpr
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n)))).ne')
  have hgreen : ∀ n, (∫ x, Δ φ x * f n x) = ∫ x, φ x * Δ (f n) x := fun n ↦ by
    let ψ : 𝓓((⊤ : Opens E3), ℝ) := ⟨φ, hφ, hφc, subset_univ _⟩
    simpa [ψ, smul_eq_mul] using
      (hf_cd n).contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ψ
  have hε0 : Tendsto (fun n ↦ (ε n) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa [ε, zero_pow two_ne_zero] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).pow 2
  have hsqrt : ∀ x : E3, Tendsto (fun n ↦ Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2)) atTop (𝓝 ‖x‖) :=
    fun x ↦ by
      simpa [Real.sqrt_sq (norm_nonneg x)] using (by simpa using tendsto_const_nhds.add hε0 :
        Tendsto (fun n ↦ ‖x‖ ^ 2 + (ε n) ^ 2) atTop (𝓝 (‖x‖ ^ 2))).sqrt
  have hL : Tendsto (fun n ↦ ∫ x, Δ φ x * f n x) atTop
      (𝓝 (∫ x, Δ φ x * ((Real.exp (-‖x‖ / a₀) - 1) / ‖x‖))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖Δ φ x‖ * (1 / a₀))
      (fun n ↦ ((hφ.of_le (by simp)).continuous_laplacian.mul (hf_cd n).continuous)
        |>.aestronglyMeasurable)
      (((hφ.of_le (by simp)).continuous_laplacian.norm.integrable_of_hasCompactSupport
        hφc.laplacian.norm).mul_const (1 / a₀)) (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      set s := Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos]
      have h1 : 1 - s / a₀ ≤ Real.exp (-s / a₀) := by
        have := Real.add_one_le_exp (-s / a₀); rw [neg_div] at this ⊢; linarith
      have h2 : Real.exp (-s / a₀) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_pos.le) ha₀.le)
      have hdiv : 1 / a₀ * s = s / a₀ := by ring
      rw [hdiv, abs_le]; constructor <;> linarith
    · filter_upwards [ae_ne_zero_e3] with x hx
      exact tendsto_const_nhds.mul (((Real.continuous_exp.continuousAt.tendsto.comp
        ((hsqrt x).neg.div_const a₀)).sub tendsto_const_nhds).div (hsqrt x)
        (norm_ne_zero_iff.mpr hx))
  have hbound_int : Integrable (fun x : E3 ↦ ‖φ x‖ * (4 / (a₀ ^ 2 * ‖x‖))) volume :=
    ((integrable_mul_inv_norm_of_hasCompactSupport hφ.continuous.norm hφc.norm).const_mul
      (4 / a₀ ^ 2)).congr (ae_of_all _ fun _ ↦ by ring)
  have hR : Tendsto (fun n ↦ ∫ x, φ x * Δ (f n) x) atTop
      (𝓝 (∫ x, φ x * (Real.exp (-‖x‖ / a₀) / (a₀ ^ 2 * ‖x‖)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖φ x‖ * (4 / (a₀ ^ 2 * ‖x‖)))
      (fun n ↦ (hφ.continuous.mul (hf_cd n).continuous_laplacian).aestronglyMeasurable)
      hbound_int (fun n ↦ ?_) ?_
    · filter_upwards [ae_ne_zero_e3] with x hx
      rw [laplacian_inv_sqrt_mul_exp_sub_one ha₀ (hε_pos n) x, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      set q := ‖x‖ ^ 2 + (ε n) ^ 2; set s := Real.sqrt q
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx; have hq : 0 < q := by positivity
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hq
      have hsq : s ^ 2 = q := Real.sq_sqrt hq.le
      have hs_ge : ‖x‖ ≤ s := (Real.sqrt_sq (norm_nonneg x)).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
      have hA : ‖(‖x‖ ^ 2 / (a₀ ^ 2 * q * s)) * Real.exp (-s / a₀)‖ ≤ 1 / (a₀ ^ 2 * ‖x‖) := by
        rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
        have hexp : Real.exp (-s / a₀) ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs_pos.le) ha₀.le)
        calc (‖x‖ ^ 2 / (a₀ ^ 2 * q * s)) * Real.exp (-s / a₀)
            ≤ ‖x‖ ^ 2 / (a₀ ^ 2 * q * s) := mul_le_of_le_one_right (by positivity) hexp
          _ ≤ q / (a₀ ^ 2 * q * s) :=
              div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
          _ = 1 / (a₀ ^ 2 * s) := by field_simp [ha₀.ne', hq.ne', hs_pos.ne']
          _ ≤ 1 / (a₀ ^ 2 * ‖x‖) := div_le_div_of_nonneg_left zero_le_one (by positivity)
              (mul_le_mul_of_nonneg_left hs_ge (sq_nonneg a₀))
      have hB : ‖(3 * (ε n) ^ 2 / (q ^ 2 * s)) *
            (Real.exp (-s / a₀) - 1 + (s / a₀) * Real.exp (-s / a₀))‖ ≤ 3 / (a₀ ^ 2 * ‖x‖) := by
        rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
        have hrem : |Real.exp (-s / a₀) - 1 + (s / a₀) * Real.exp (-s / a₀)| ≤ (s / a₀) ^ 2 := by
          simpa [neg_div] using exp_sub_one_add_mul_exp_abs_le_sq (div_nonneg hs_pos.le ha₀.le)
        have hε_le : (ε n) ^ 2 ≤ q := le_add_of_nonneg_left (sq_nonneg _)
        calc (3 * (ε n) ^ 2 / (q ^ 2 * s)) *
                |Real.exp (-s / a₀) - 1 + (s / a₀) * Real.exp (-s / a₀)|
            ≤ (3 * q / (q ^ 2 * s)) * (s / a₀) ^ 2 :=
              mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by positivity))
                hrem (abs_nonneg _) (by positivity)
          _ = 3 / (a₀ ^ 2 * s) := by field_simp [ha₀.ne', hq.ne', hs_pos.ne']; nlinarith [hsq]
          _ ≤ 3 / (a₀ ^ 2 * ‖x‖) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
              (mul_le_mul_of_nonneg_left hs_ge (sq_nonneg a₀))
      calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ 1 / (a₀ ^ 2 * ‖x‖) + 3 / (a₀ ^ 2 * ‖x‖) := add_le_add hA hB
        _ = 4 / (a₀ ^ 2 * ‖x‖) := by ring
    · filter_upwards [ae_ne_zero_e3] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      dsimp only [f]; simp_rw [laplacian_inv_sqrt_mul_exp_sub_one ha₀ (hε_pos _) x]
      have ht : Tendsto (fun n ↦ ‖x‖ ^ 2 + (ε n) ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add hε0
      have hexp : Tendsto (fun n ↦ Real.exp (-Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2) / a₀)) atTop
          (𝓝 (Real.exp (-‖x‖ / a₀))) :=
        Real.continuous_exp.continuousAt.tendsto.comp ((hsqrt x).neg.div_const a₀)
      have hA : Tendsto (fun n ↦ (‖x‖ ^ 2 /
          (a₀ ^ 2 * (‖x‖ ^ 2 + (ε n) ^ 2) * Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2))) *
          Real.exp (-Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2) / a₀)) atTop
          (𝓝 (Real.exp (-‖x‖ / a₀) / (a₀ ^ 2 * ‖x‖))) := by
        have h1 : Tendsto (fun n ↦ (‖x‖ ^ 2 /
            (a₀ ^ 2 * (‖x‖ ^ 2 + (ε n) ^ 2) * Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2))) *
            Real.exp (-Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2) / a₀)) atTop
            (𝓝 ((‖x‖ ^ 2 / (a₀ ^ 2 * ‖x‖ ^ 2 * ‖x‖)) * Real.exp (-‖x‖ / a₀))) :=
          ((tendsto_const_nhds (x := ‖x‖ ^ 2)).div
            (((tendsto_const_nhds (x := a₀ ^ 2)).mul ht).mul (hsqrt x)) (by positivity)).mul hexp
        rwa [show ‖x‖ ^ 2 / (a₀ ^ 2 * ‖x‖ ^ 2 * ‖x‖) * Real.exp (-‖x‖ / a₀) =
          Real.exp (-‖x‖ / a₀) / (a₀ ^ 2 * ‖x‖) by field_simp [ha₀.ne', hx0.ne']] at h1
      have hB : Tendsto (fun n ↦ (3 * (ε n) ^ 2 /
          ((‖x‖ ^ 2 + (ε n) ^ 2) ^ 2 * Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2))) *
          (Real.exp (-Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2) / a₀) - 1 +
            (Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2) / a₀) *
              Real.exp (-Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2) / a₀))) atTop (𝓝 0) := by
        have hfac : Tendsto (fun n ↦ 3 * (ε n) ^ 2 /
            ((‖x‖ ^ 2 + (ε n) ^ 2) ^ 2 * Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2))) atTop (𝓝 0) := by
          have h0 : Tendsto (fun n ↦ 3 * (ε n) ^ 2 /
              ((‖x‖ ^ 2 + (ε n) ^ 2) ^ 2 * Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2))) atTop
              (𝓝 ((3 * 0) / ((‖x‖ ^ 2) ^ 2 * ‖x‖))) :=
            ((tendsto_const_nhds (x := (3 : ℝ))).mul hε0).div
              ((ht.pow 2).mul (hsqrt x)) (by positivity)
          simpa using h0
        have hbr := (hexp.sub (tendsto_const_nhds (x := (1 : ℝ)))).add
          (((hsqrt x).div_const a₀).mul hexp)
        simpa using hfac.mul hbr
      simpa only [sub_zero] using tendsto_const_nhds.mul (hA.sub hB)
  simp_rw [hgreen] at hL; exact tendsto_nhds_unique hL hR

/-- **Exact distributional biharmonic identity for the $1s$ hydrogen ground state**: for every
smooth compactly supported test function $\varphi \in C_c^\infty(\mathbb{R}^3, \mathbb{R})$,
$$\int_{\mathbb{R}^3} \Delta \varphi(x) \, \Delta \psi_{100}(x)\,dx
  = \int_{\mathbb{R}^3} \varphi(x) \, \Delta_{\mathrm{pt}}(\Delta_{\mathrm{pt}} \psi_{100})(x)\,dx
    + \frac{8\pi}{a_0} \psi_{100}(0) \, \varphi(0).$$
Because $\Delta \psi_{100}$ has a $-2\psi_{100}(0)/(a_0 \|x\|)$ Coulomb singularity at the origin,
its distributional Laplacian carries a nonzero Dirac mass $\frac{8\pi}{a_0}\psi_{100}(0)\,\delta_0$
that the pointwise iterated Laplacian $\Delta(\Delta \psi_{100})$ omits. -/
theorem integral_laplacian_mul_laplacian_psi100Real {a₀ : ℝ} (ha₀ : 0 < a₀) {φ : E3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x : E3, Δ φ x * Δ (fun y : E3 ↦ (psi100 a₀ y).re) x =
      (∫ x : E3, φ x * Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) x) +
        (8 * Real.pi / a₀) * (psi100 a₀ 0).re * φ 0 := by
  let N : ℝ := (Real.sqrt (Real.pi * a₀ ^ 3))⁻¹
  have h1 := integral_laplacian_mul_exp_neg_div ha₀ hφ hφc
  have h2 := integral_laplacian_mul_exp_sub_one_div_norm ha₀ hφ hφc
  have h3 : ∫ x : E3, Δ φ x * ‖x‖⁻¹ = -(4 * Real.pi) * φ 0 := by
    have hnk := TauCeti.integral_laplacian_mul_newtonianKernel (n := 3) (by norm_num) (by norm_num)
      (hφ.of_le (by simp)) hφc
    have hEq : (fun x : E3 ↦ Δ φ x * ‖x‖⁻¹) = fun x : E3 ↦ (4 * Real.pi) *
        (Δ φ x * TauCeti.newtonianKernel 3 x) := funext fun x ↦ by
      rw [TauCeti.newtonianKernel_three]; field_simp [Real.pi_ne_zero]
    rw [hEq, integral_const_mul, hnk]; ring
  have hΔφc : Continuous (Δ φ) := (hφ.of_le (by simp)).continuous_laplacian
  have hI1 : Integrable (fun x : E3 ↦ Δ φ x * Real.exp (-‖x‖ / a₀)) volume :=
    (hΔφc.mul
      (Real.continuous_exp.comp (continuous_norm.neg.div_const a₀))).integrable_of_hasCompactSupport
      hφc.laplacian.mul_right
  have hI2 : Integrable (fun x : E3 ↦ Δ φ x * ((Real.exp (-‖x‖ / a₀) - 1) / ‖x‖)) volume := by
    refine ((hΔφc.norm.integrable_of_hasCompactSupport hφc.laplacian.norm).mul_const (1 / a₀)).mono'
      ?_ (ae_of_all _ fun x ↦ ?_)
    · exact (hΔφc.aestronglyMeasurable.mul
        (((Real.continuous_exp.comp (continuous_norm.neg.div_const a₀)).sub
          (continuous_const (y := (1 : ℝ)))).aestronglyMeasurable.mul
          continuous_norm.measurable.inv.aestronglyMeasurable)).congr
        (ae_of_all _ fun _ ↦ by simp [div_eq_mul_inv])
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      by_cases hx : x = 0
      · subst hx; simp [ha₀.le]
      · have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
        have hlo : 1 - ‖x‖ / a₀ ≤ Real.exp (-‖x‖ / a₀) := by
          have := Real.add_one_le_exp (-‖x‖ / a₀); rw [neg_div] at this ⊢; linarith
        have hhi : Real.exp (-‖x‖ / a₀) ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx0.le) ha₀.le)
        have hdiv : 1 / a₀ * ‖x‖ = ‖x‖ / a₀ := by ring
        rw [hdiv, abs_le]; constructor <;> linarith
  have hI3 : Integrable (fun x : E3 ↦ Δ φ x * ‖x‖⁻¹) volume :=
    integrable_mul_inv_norm_of_hasCompactSupport hΔφc hφc.laplacian
  have hI23 : Integrable
      (fun x : E3 ↦ Δ φ x * ((Real.exp (-‖x‖ / a₀) - 1) / ‖x‖) + Δ φ x * ‖x‖⁻¹) volume :=
    hI2.add hI3
  have hL_ae : (fun x : E3 ↦ Δ φ x * Δ (fun y : E3 ↦ (psi100 a₀ y).re) x) =ᵐ[volume]
      fun x : E3 ↦ N * ((1 / a₀ ^ 2) * (Δ φ x * Real.exp (-‖x‖ / a₀)) -
        (2 / a₀) * (Δ φ x * ((Real.exp (-‖x‖ / a₀) - 1) / ‖x‖) + Δ φ x * ‖x‖⁻¹)) := by
    filter_upwards [ae_ne_zero_e3] with x hx
    rw [laplacian_psi100Real ha₀ hx, psi100_re_eq']
    have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hexp : -(1 / a₀) * ‖x‖ = -‖x‖ / a₀ := by ring
    rw [hexp]; dsimp [N]; field_simp [ha₀.ne', hx0]; ring
  have hφexp_c : Continuous (fun x : E3 ↦ φ x * Real.exp (-‖x‖ / a₀)) :=
    hφ.continuous.mul (Real.continuous_exp.comp (continuous_norm.neg.div_const a₀))
  have hR1 : Integrable (fun x : E3 ↦
      φ x * ((1 / a₀ ^ 2 - 2 / (a₀ * ‖x‖)) * Real.exp (-‖x‖ / a₀))) volume := by
    have hA : Integrable (fun x : E3 ↦ φ x * ((1 / a₀ ^ 2) * Real.exp (-‖x‖ / a₀))) volume :=
      (hφ.continuous.mul (continuous_const.mul
        (Real.continuous_exp.comp (continuous_norm.neg.div_const a₀))))
        |>.integrable_of_hasCompactSupport hφc.mul_right
    have hB : Integrable (fun x : E3 ↦ φ x * ((2 / (a₀ * ‖x‖)) * Real.exp (-‖x‖ / a₀))) volume :=
      ((integrable_mul_inv_norm_of_hasCompactSupport hφexp_c hφc.mul_right).const_mul
        (2 / a₀)).congr (ae_of_all _ fun _ ↦ by ring)
    exact (hA.sub hB).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  have hR2 : Integrable (fun x : E3 ↦ φ x * (Real.exp (-‖x‖ / a₀) / (a₀ ^ 2 * ‖x‖))) volume :=
    ((integrable_mul_inv_norm_of_hasCompactSupport hφexp_c hφc.mul_right).const_mul
      (1 / a₀ ^ 2)).congr (ae_of_all _ fun _ ↦ by ring)
  have hR_ae : (fun x : E3 ↦ φ x * Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) x) =ᵐ[volume]
      fun x : E3 ↦ N * ((1 / a₀ ^ 2) * (φ x * ((1 / a₀ ^ 2 - 2 / (a₀ * ‖x‖)) *
        Real.exp (-‖x‖ / a₀))) - (2 / a₀) * (φ x * (Real.exp (-‖x‖ / a₀) / (a₀ ^ 2 * ‖x‖)))) := by
    filter_upwards [ae_ne_zero_e3] with x hx
    rw [laplacian_laplacian_psi100Real ha₀ hx, psi100_re_eq']
    have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hexp : -(1 / a₀) * ‖x‖ = -‖x‖ / a₀ := by ring
    rw [hexp]; dsimp [N]; field_simp [ha₀.ne', hx0]; ring
  have hR_eq : (∫ x : E3, φ x * Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) x) =
      ∫ x : E3, N * ((1 / a₀ ^ 2) * (φ x * ((1 / a₀ ^ 2 - 2 / (a₀ * ‖x‖)) *
        Real.exp (-‖x‖ / a₀))) - (2 / a₀) * (φ x * (Real.exp (-‖x‖ / a₀) / (a₀ ^ 2 * ‖x‖)))) :=
    integral_congr_ae hR_ae
  rw [integral_congr_ae hL_ae, hR_eq,
    integral_const_mul, integral_sub (hI1.const_mul _) (hI23.const_mul _),
    integral_const_mul, integral_const_mul, integral_add hI2 hI3, h1, h2, h3,
    integral_const_mul, integral_sub (hR1.const_mul _) (hR2.const_mul _),
    integral_const_mul, integral_const_mul]
  have h0 : (psi100 a₀ 0).re = N := by simp [N]
  rw [h0]; ring

/-- **Non-membership of $\Delta \psi_{100}$ in the domain of the $L^2$ weak Laplacian**:
$\Delta \psi_{100} \notin \mathrm{dom}(\Delta_{L^2})$ for every $a_0 > 0$. Consequently, the
distributional biharmonic action $\Delta^2 \psi_{100}$ (and hence $V'_{\mathrm{RGUP}} |1,0,0\rangle$
for $\beta \neq 0$) does NOT lie in $L^2(\mathbb{R}^3)$, so the exact $\mathcal{O}(\beta^2)$
completeness sum $\langle 1,0,0 | (V'_{\mathrm{RGUP}})^2 | 1,0,0 \rangle$ diverges in $L^2$ and
Eqs. (264)–(276) strictly require truncation to $\mathcal{O}(\beta)$. -/
theorem not_mem_domain_weakLaplacianLp_laplacianPsi100Lp {a₀ : ℝ} (ha₀ : 0 < a₀) :
    laplacianPsi100Lp a₀ ha₀ ∉ (TauCeti.weakLaplacianLp E3 ℂ 2).domain := by
  intro hmem
  rw [TauCeti.mem_domain_weakLaplacianLp_iff] at hmem
  obtain ⟨g, hg⟩ := hmem
  have hg_loc : Integrable (fun x : E3 ↦ (g x).re) (volume.restrict (closedBall (0 : E3) 2)) :=
    ((Complex.reCLM.comp_memLp' (Lp.memLp g)).locallyIntegrable one_le_two).integrableOn_isCompact
      (isCompact_closedBall (0 : E3) 2)
  have hpt_mem : MemLp (fun x : E3 ↦ Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) x) 2 volume := by
    let p_ae : E3 → ℝ := fun x ↦
      (Real.sqrt (Real.pi * a₀ ^ 3))⁻¹ * (1 / a₀ ^ 4 - 4 / (a₀ ^ 3 * ‖x‖)) *
        Real.exp (-(1 / a₀) * ‖x‖)
    have hae : (fun x : E3 ↦ Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) x) =ᵐ[volume] p_ae := by
      filter_upwards [ae_ne_zero_e3] with x hx
      rw [laplacian_laplacian_psi100Real ha₀ hx, psi100_re_eq']; dsimp [p_ae]; ring
    have hm : AEStronglyMeasurable (fun x : E3 ↦ Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) x) volume :=
      (by dsimp [p_ae]; fun_prop : AEStronglyMeasurable p_ae volume).congr hae.symm
    rw [memLp_two_iff_integrable_sq_norm hm]
    refine (((integrable_norm_pow_mul_exp_neg_mul 0 (a := 2 / a₀) (by positivity)).const_mul
      (2 * (1 / a₀ ^ 4) ^ 2 * (Real.pi * a₀ ^ 3)⁻¹)).add
      ((integrable_inv_norm_sq_mul_exp_neg_mul (a := 2 / a₀) (by positivity)).const_mul
        (2 * (4 / a₀ ^ 3) ^ 2 * (Real.pi * a₀ ^ 3)⁻¹))).mono' (hm.norm.pow 2) ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), hx]; dsimp [p_ae]
    rw [sq_abs, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
      ← Real.exp_nat_mul, Nat.cast_ofNat, show 2 * (-(1 / a₀) * ‖x‖) = -(2 / a₀) * ‖x‖ by ring]
    have hsq : (1 / a₀ ^ 4 - 4 / (a₀ ^ 3 * ‖x‖)) ^ 2 ≤
        2 * (1 / a₀ ^ 4) ^ 2 + 2 * (4 / a₀ ^ 3) ^ 2 * (‖x‖ ^ 2)⁻¹ := by
      rw [show 4 / (a₀ ^ 3 * ‖x‖) = (4 / a₀ ^ 3) * ‖x‖⁻¹ by ring, ← inv_pow ‖x‖ 2]
      nlinarith [sq_nonneg (1 / a₀ ^ 4 + (4 / a₀ ^ 3) * ‖x‖⁻¹)]
    have hbd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
      (by positivity : 0 ≤ (Real.pi * a₀ ^ 3)⁻¹)) (Real.exp_pos (-(2 / a₀) * ‖x‖)).le
    simp only [pow_zero, one_mul]; linarith
  have hpt_loc : Integrable (fun x : E3 ↦ Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) x)
      (volume.restrict (closedBall (0 : E3) 2)) :=
    (hpt_mem.locallyIntegrable one_le_two).integrableOn_isCompact (isCompact_closedBall (0 : E3) 2)
  let h : E3 → ℝ := fun x ↦ (g x).re - Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) x
  have hh_int : Integrable (fun x : E3 ↦ (closedBall (0 : E3) 2).indicator (fun y ↦ |h y|) x)
      volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact (hg_loc.sub hpt_loc).abs
  let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let b : ℕ → ContDiffBump (0 : E3) := fun n ↦ ⟨r n, 2 * r n, by dsimp [r]; positivity,
    by dsimp [r]; linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]⟩
  have hconst : ∀ n : ℕ, ∫ x : E3, b n x * h x = (8 * Real.pi / a₀) * (psi100 a₀ 0).re := by
    intro n
    let φ : 𝓓((⊤ : Opens E3), ℝ) :=
      ⟨b n, (b n).contDiff, (b n).hasCompactSupport, subset_univ _⟩
    have hgn := congrArg Complex.re (hg φ)
    have hL : (∫ x : E3, Δ (φ : E3 → ℝ) x • laplacianPsi100Lp a₀ ha₀ x).re =
        ∫ x : E3, Δ (b n : E3 → ℝ) x * Δ (fun y : E3 ↦ (psi100 a₀ y).re) x := by
      have h1 : (∫ x : E3, Δ (φ : E3 → ℝ) x • laplacianPsi100Lp a₀ ha₀ x) =
          ∫ x : E3, ((Δ (b n : E3 → ℝ) x * Δ (fun y : E3 ↦ (psi100 a₀ y).re) x : ℝ) : ℂ) := by
        refine integral_congr_ae ?_
        filter_upwards [laplacianPsi100Lp_coeFn a₀ ha₀] with x hx
        rw [hx, laplacian_psi100_eq_ofReal]; simp [φ, Complex.real_smul]
      rw [h1, show (∫ x : E3, ((Δ (b n : E3 → ℝ) x *
            Δ (fun y : E3 ↦ (psi100 a₀ y).re) x : ℝ) : ℂ)) =
          ((∫ x : E3, Δ (b n : E3 → ℝ) x * Δ (fun y : E3 ↦ (psi100 a₀ y).re) x : ℝ) : ℂ) from
        integral_ofReal, Complex.ofReal_re]
    have hR : (∫ x : E3, (φ : E3 → ℝ) x • g x).re = ∫ x : E3, b n x * (g x).re := by
      have hint : Integrable (fun x : E3 ↦ (φ : E3 → ℝ) x • g x) volume :=
        ((Lp.memLp g).locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
          φ.contDiff.continuous φ.hasCompactSupport
      change Complex.reCLM (∫ x : E3, (φ : E3 → ℝ) x • g x) = _
      rw [← Complex.reCLM.integral_comp_comm hint]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [φ, Complex.real_smul])
    rw [hL, hR] at hgn
    have hdist := integral_laplacian_mul_laplacian_psi100Real ha₀ (b n).contDiff
      (b n).hasCompactSupport
    have hb0 : b n 0 = 1 :=
      (b n).one_of_mem_closedBall (mem_closedBall_self (by dsimp [b, r]; positivity))
    rw [hb0, mul_one] at hdist
    have hg_i : Integrable (fun x : E3 ↦ b n x * (g x).re) volume :=
      ((Complex.reCLM.comp_memLp' (Lp.memLp g)).locallyIntegrable
        one_le_two).integrable_smul_left_of_hasCompactSupport
        (b n).continuous (b n).hasCompactSupport
    have hpt_i : Integrable (fun x : E3 ↦ b n x * Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) x)
        volume :=
      (hpt_mem.locallyIntegrable one_le_two).integrable_smul_left_of_hasCompactSupport
        (b n).continuous (b n).hasCompactSupport
    have hsub : ∫ x : E3, b n x * h x =
        (∫ x : E3, b n x * (g x).re) -
          ∫ x : E3, b n x * Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) x := by
      rw [← integral_sub hg_i hpt_i]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [h]; ring)
    linarith
  have hzero : Tendsto (fun n : ℕ ↦ ∫ x : E3, b n x * h x) atTop (𝓝 0) := by
    have hr0 : Tendsto r atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    have hlim : Tendsto (fun n : ℕ ↦ ∫ x : E3, b n x * h x) atTop (𝓝 (∫ _ : E3, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ (closedBall (0 : E3) 2).indicator (fun y ↦ |h y|) x)
        (fun n ↦ ((b n).continuous.aestronglyMeasurable.mul
          ((Complex.reCLM.comp_memLp' (Lp.memLp g)).aestronglyMeasurable.sub
            hpt_mem.aestronglyMeasurable)))
        hh_int (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (b n).nonneg]
        by_cases hx : x ∈ closedBall (0 : E3) 2
        · rw [indicator_of_mem hx]
          exact mul_le_of_le_one_left (abs_nonneg _) (b n).le_one
        · have hout : x ∉ ball (0 : E3) (b n).rOut := fun hm ↦ hx <| by
            have hr1 : 2 * r n ≤ 2 := by
              have : r n ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
              linarith
            exact (ball_subset_closedBall.trans (closedBall_subset_closedBall hr1)) hm
          rw [indicator_of_notMem hx, (b n).zero_of_le_dist (by simpa [mem_ball] using hout),
            zero_mul]
      · filter_upwards [ae_ne_zero_e3] with x hx
        have hpos : 0 < ‖x‖ / 2 := div_pos (norm_pos_iff.mpr hx) two_pos
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(hr0.eventually (Iio_mem_nhds hpos))] with n hn
        have hdist : (b n).rOut ≤ dist x 0 := by
          dsimp [b]; rw [dist_zero_right]; linarith [mem_Iio.mp hn]
        rw [(b n).zero_of_le_dist hdist, zero_mul]
    simpa only [integral_zero] using hlim
  have heq : (8 * Real.pi / a₀) * (psi100 a₀ 0).re = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (hconst n).symm) hzero
  have hpos : 0 < (8 * Real.pi / a₀) * (psi100 a₀ 0).re := by
    rw [psi100_re_eq']; simp only [norm_zero, mul_zero, Real.exp_zero, mul_one]; positivity
  exact hpos.ne' heq

/-- Contrast diagnostic for the Coulomb cusp: integrating `psi100` against the pointwise iterated
Laplacian away from $0$ yields $-3 / a_0^4$, differing from the exact $H^2$ fourth-order expectation
`expect_laplacian_sq_psi100` ($+5 / a_0^4$) by precisely the omitted Dirac-delta contribution
$(8\pi / a_0) \psi_{100}(0)^2 = 8 / a_0^4$. -/
theorem integral_psi100_mul_laplacian_laplacian_psi100Real {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∫ x : E3, (psi100 a₀ x).re * Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) x = -3 / a₀ ^ 4 ∧
      (∫ x : E3, (Δ (fun y : E3 ↦ (psi100 a₀ y).re) x) ^ 2) -
          (∫ x : E3, (psi100 a₀ x).re * Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) x) =
        (8 * Real.pi / a₀) * (psi100 a₀ 0).re ^ 2 := by
  have h0 := (integrable_norm_pow_mul_exp_neg_mul 0 (a := 2 / a₀) (by positivity)).const_mul
    (1 / a₀ ^ 4)
  have h1 := (integrable_inv_norm_mul_exp_neg_mul (a := 2 / a₀) (by positivity)).const_mul
    (4 / a₀ ^ 3)
  have hae : (fun x : E3 ↦ (psi100 a₀ x).re * Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) x) =ᵐ[volume]
      fun x : E3 ↦ (Real.pi * a₀ ^ 3)⁻¹ *
        ((1 / a₀ ^ 4) * (‖x‖ ^ 0 * Real.exp (-(2 / a₀) * ‖x‖)) -
         (4 / a₀ ^ 3) * (‖x‖⁻¹ * Real.exp (-(2 / a₀) * ‖x‖))) := by
    filter_upwards [ae_ne_zero_e3] with x hx
    rw [laplacian_laplacian_psi100Real ha₀ hx,
      show (psi100 a₀ x).re * ((1 / a₀ ^ 4 - 4 / (a₀ ^ 3 * ‖x‖)) * (psi100 a₀ x).re) =
        (psi100 a₀ x).re ^ 2 * (1 / a₀ ^ 4 - 4 / (a₀ ^ 3 * ‖x‖)) by ring,
      psi100_re_sq' ha₀ x]
    simp only [pow_zero, one_mul]; field_simp [ha₀.ne', norm_ne_zero_iff.mpr hx]
  have hval : ∫ x : E3, (psi100 a₀ x).re * Δ (Δ (fun y : E3 ↦ (psi100 a₀ y).re)) x =
      -3 / a₀ ^ 4 := by
    rw [integral_congr_ae hae, integral_const_mul, integral_sub h0 h1, integral_const_mul,
      integral_const_mul, integral_norm_pow_mul_exp_neg_mul 0 (a := 2 / a₀) (by positivity),
      integral_inv_norm_mul_exp_neg_mul (a := 2 / a₀) (by positivity)]
    norm_num [Nat.factorial]; field_simp [Real.pi_ne_zero, ha₀.ne']; ring
  refine ⟨hval, ?_⟩
  rw [expect_laplacian_sq_psi100 ha₀, hval, psi100_re_sq' ha₀ 0]
  simp only [norm_zero, mul_zero, Real.exp_zero, mul_one]
  field_simp [Real.pi_ne_zero, ha₀.ne']; ring

end Papers.arxiv_2505_12985
