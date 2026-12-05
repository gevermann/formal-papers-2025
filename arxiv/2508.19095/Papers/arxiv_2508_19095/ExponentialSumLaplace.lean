module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, Armin Mohammadioroojeh,
   "Approximating functions on ${\mathbb R}^+$ by exponential sums", arXiv:2508.19095,
   https://arxiv.org/abs/2508.19095, DOI: https://doi.org/10.1016/j.cam.2026.117756. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.PaleyWiener.BromwichInversion
public import PaperLib.Analysis.LaplaceTransform.SecondOrderTransfer
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.CompletelyMonotone.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential Sums, Unilateral Laplace Transforms, and Sector-Boundary Interpolation Nodes

This module develops the analytic foundations for exponential-sum approximation on $[0, \infty)$ via
rational Laplace-transform approximation, following Sections 1 and 4 of Alexey Kuznetsov and Armin
Mohammadioroojeh, *Approximating functions on $\mathbb{R}^+$ by exponential sums*
(`arXiv:2508.19095v2`), proved under standard Lean axioms:
1. Complex exponential sums `LaplaceTransform.expSum`, smoothness, explicit first and iterated
   derivatives (`LaplaceTransform.deriv_expSum`, `LaplaceTransform.neg_deriv_expSum`,
   `LaplaceTransform.iteratedDeriv_expSum`), and $L^1$/$L^p$ integrability on $(0, \infty)$ when
   active exponents lie in the open right half-plane.
2. Unilateral Laplace transforms using the canonical `_root_.LaplaceTransform.complexLaplace`
   (from `PaperLib.Analysis.LaplaceTransform.SecondOrderTransfer`) and
   `LaplaceTransform.realLaplace`, convergence on $\mathrm{Re}(z) \ge 0$ for $L^1(0, \infty)$
   profiles, Schwarz conjugate symmetry `LaplaceTransform.realLaplace_conj`, and the partial
   fraction Laplace identity `LaplaceTransform.complexLaplace_expSum`.
3. Forward $L^1$ and Hölder $L^p$ Laplace approximation bounds
   (`LaplaceTransform.norm_complexLaplace_sub_le_eLpNorm_one`,
   `LaplaceTransform.norm_complexLaplace_sub_le_eLpNorm_div`) together with their specializations to
   real profiles and exponential sums, and the converse vertical-line Bromwich $L^1$ inversion
   bound `LaplaceTransform.norm_bromwichInversion_sub_le`.
4. The piecewise-linear sector-boundary curve `LaplaceTransform.sectorBoundaryCurve`, its canonical
   parameterization `LaplaceTransform.sectorBoundaryParam`, and the $p$ equidistant conjugate-pair
   interpolation nodes `LaplaceTransform.sectorBoundaryNode`, including endpoint formulas, closed
   and open right-half-plane localization (for even $p$ versus the origin node for odd $p$), strict
   imaginary-part monotonicity, conjugate symmetry under `Fin.rev`, and constant arc-length spacing.
5. Exponentially shifted Laplace transforms and exponential sums on $\mathrm{Re}(z) \ge c$,
   convergence of the Laplace integral of $(1 + x)^{-1}$ on $\mathrm{Re}(z) > 0$ despite
   non-integrability on $(0, \infty)$, and complete monotonicity of $(1 + x)^{-1}$ and nonnegative
   real exponential sums (`LaplaceTransform.isCompletelyMonotone_inv_one_add`,
   `LaplaceTransform.isCompletelyMonotone_real_expSum`).

## Main declarations

- `LaplaceTransform.expSum`, `LaplaceTransform.deriv_expSum`, `LaplaceTransform.neg_deriv_expSum`,
  `LaplaceTransform.iteratedDeriv_expSum`, `LaplaceTransform.integrableOn_expSum_Ioi`,
  `LaplaceTransform.memLp_expSum_Ioi`
- `LaplaceTransform.realLaplace`, `LaplaceTransform.realLaplace_conj`,
  `LaplaceTransform.complexLaplace_expSum`
- `LaplaceTransform.norm_complexLaplace_sub_le_eLpNorm_one`,
  `LaplaceTransform.norm_complexLaplace_sub_le_eLpNorm_div`,
  `LaplaceTransform.norm_realLaplace_sub_partialFraction_le_eLpNorm_div`,
  `LaplaceTransform.norm_bromwichInversion_sub_le`
- `LaplaceTransform.sectorBoundaryCurve`, `LaplaceTransform.sectorBoundaryParam`,
  `LaplaceTransform.image_sectorBoundaryParam_Icc`, `LaplaceTransform.sectorBoundaryNode`,
  `LaplaceTransform.sectorBoundaryNode_re_pos_of_even`,
  `LaplaceTransform.strictMono_im_sectorBoundaryNode`, `LaplaceTransform.sectorBoundaryNode_rev`,
  `LaplaceTransform.eVariationOn_sectorBoundaryParam_step`
- `LaplaceTransform.realLaplace_mul_exp_neg`, `LaplaceTransform.cexp_mul_expSum`,
  `LaplaceTransform.isCompletelyMonotone_inv_one_add`,
  `LaplaceTransform.integrableOn_inv_one_add_mul_cexp_Ioi`,
  `LaplaceTransform.isCompletelyMonotone_real_expSum`

## Source correspondence

- `revised_version.tex`, Section 1 (`\label{def:phi}`):
  `LaplaceTransform.expSum`, `LaplaceTransform.deriv_expSum`,
  `LaplaceTransform.iteratedDeriv_expSum`, `LaplaceTransform.iteratedDeriv_expSum_zero`,
  `LaplaceTransform.integrableOn_expSum_Ioi`, `LaplaceTransform.memLp_expSum_Ioi`.
- `revised_version.tex`, Section 3.4 (`\label{tilde_phi}`):
  `LaplaceTransform.neg_deriv_expSum`.
- `revised_version.tex`, Section 1
  (`\label{def:F_Laplace_transform}`, `\label{eqn:Phi_partial_fraction}`):
  `_root_.LaplaceTransform.complexLaplace`, `LaplaceTransform.realLaplace`,
  `LaplaceTransform.integrableOn_mul_cexp_Ioi_of_re_nonneg`,
  `LaplaceTransform.integrableOn_ofReal_mul_cexp_Ioi_of_re_nonneg`,
  `LaplaceTransform.realLaplace_conj`, `LaplaceTransform.integral_cexp_neg_mul_cexp_neg_Ioi`,
  `LaplaceTransform.complexLaplace_expSum`, `LaplaceTransform.complexLaplace_expSum_of_pos_re`,
  `LaplaceTransform.norm_complexLaplace_sub_le_integral_norm`,
  `LaplaceTransform.norm_complexLaplace_sub_le_eLpNorm_one`,
  `LaplaceTransform.norm_complexLaplace_sub_le_eLpNorm_div`,
  `LaplaceTransform.norm_realLaplace_sub_partialFraction_le_eLpNorm_one`,
  `LaplaceTransform.norm_realLaplace_sub_partialFraction_le_eLpNorm_div`,
  `LaplaceTransform.norm_bromwichInversion_sub_le`,
  `LaplaceTransform.norm_sub_le_of_eq_bromwichInversion`.
- `revised_version.tex`, Section 1 (`\label{fig1}`,
  `\label{fig_1_even}`, `\label{fig_1_odd}`, `\label{fig_1c}`):
  `LaplaceTransform.sectorBoundaryCurve`, `LaplaceTransform.sectorBoundaryParam`,
  `LaplaceTransform.image_sectorBoundaryParam_Icc`, `LaplaceTransform.sectorBoundaryNode`,
  `LaplaceTransform.sectorBoundaryNode_zero`, `LaplaceTransform.sectorBoundaryNode_last`,
  `LaplaceTransform.sectorBoundaryNode_mem_sectorBoundaryCurve`,
  `LaplaceTransform.sectorBoundaryNode_re_nonneg`,
  `LaplaceTransform.sectorBoundaryNode_re_pos_of_even`,
  `LaplaceTransform.sectorBoundaryNode_odd_mid`,
  `LaplaceTransform.strictMono_im_sectorBoundaryNode`,
  `LaplaceTransform.injective_sectorBoundaryNode`, `LaplaceTransform.sectorBoundaryNode_rev`,
  `LaplaceTransform.eVariationOn_sectorBoundaryParam_step`.
- `revised_version.tex`, Section 4 (`\label{Section_conclusion}`):
  `LaplaceTransform.realLaplace_mul_exp_neg`, `LaplaceTransform.cexp_mul_expSum`,
  `LaplaceTransform.complexLaplace_cexp_mul_expSum`,
  `LaplaceTransform.isCompletelyMonotone_inv_one_add`,
  `LaplaceTransform.not_integrableOn_inv_one_add_Ioi`,
  `LaplaceTransform.integrableOn_inv_one_add_mul_cexp_Ioi`,
  `LaplaceTransform.integrableOn_inv_one_add_mul_cexp_sectorBoundaryNode_of_even`,
  `LaplaceTransform.isCompletelyMonotone_real_expSum`,
  `LaplaceTransform.ofReal_sum_mul_exp_eq_expSum`.
-/

@[expose] public section

namespace Papers.arxiv_2508_19095

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace LaplaceTransform

open _root_.LaplaceTransform

/-! ### 1. Complex Exponential Sums -/

section ExponentialSum

/-- Finite complex exponential sum $\phi(x) = \sum_{j=1}^M c_j \mathrm{e}^{-\lambda_j x}$ evaluated
at $x \in \mathbb{R}$. -/
noncomputable def expSum {M : ℕ} (c lam : Fin M → ℂ) (x : ℝ) : ℂ :=
  ∑ j : Fin M, c j * Complex.exp (-lam j * (x : ℂ))

/-- Definitional unfolding of `LaplaceTransform.expSum`. -/
lemma expSum_def {M : ℕ} (c lam : Fin M → ℂ) (x : ℝ) :
    expSum c lam x = ∑ j : Fin M, c j * Complex.exp (-lam j * (x : ℂ)) := rfl

@[simp, grind =]
lemma expSum_zero_terms (c lam : Fin 0 → ℂ) (x : ℝ) : expSum c lam x = 0 := by
  simp [expSum_def]

@[simp, grind =]
lemma expSum_zero_coeff {M : ℕ} (lam : Fin M → ℂ) (x : ℝ) : expSum 0 lam x = 0 := by
  simp [expSum_def]

@[simp, grind =]
lemma expSum_zero_arg {M : ℕ} (c lam : Fin M → ℂ) : expSum c lam 0 = ∑ j : Fin M, c j := by
  simp [expSum_def]

/-- Every finite complex exponential sum `expSum c lam` is continuous on $\mathbb{R}$. -/
theorem continuous_expSum {M : ℕ} (c lam : Fin M → ℂ) : Continuous (expSum c lam) := by
  unfold expSum
  fun_prop

/-- Every finite complex exponential sum `expSum c lam` is $C^n$ smooth on $\mathbb{R}$ for any
smoothness order $n$. -/
theorem contDiff_expSum {M : ℕ} (c lam : Fin M → ℂ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (expSum c lam) := by
  unfold expSum
  refine ContDiff.sum fun j _ ↦ ?_
  exact contDiff_const.mul
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))

/-- Every finite complex exponential sum `expSum c lam` is $\mathbb{R}$-differentiable everywhere on
$\mathbb{R}$. -/
theorem differentiable_expSum {M : ℕ} (c lam : Fin M → ℂ) : Differentiable ℝ (expSum c lam) :=
  (contDiff_expSum c lam (n := ∞)).differentiable (by simp)

/-- Pointwise derivative `HasDerivAt` of `expSum c lam` at $x \in \mathbb{R}$. -/
theorem hasDerivAt_expSum {M : ℕ} (c lam : Fin M → ℂ) (x : ℝ) :
    HasDerivAt (expSum c lam)
      (∑ j : Fin M, (-c j * lam j) * Complex.exp (-lam j * (x : ℂ))) x := by
  unfold expSum
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hlin : HasDerivAt (fun y : ℝ ↦ -lam j * (y : ℂ)) (-lam j) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-lam j)
  have hexp : HasDerivAt (fun y : ℝ ↦ Complex.exp (-lam j * (y : ℂ)))
      (Complex.exp (-lam j * (x : ℂ)) * (-lam j)) x :=
    (Complex.hasDerivAt_exp (-lam j * (x : ℂ))).comp x hlin
  convert hexp.const_mul (c j) using 1
  ring

/-- First derivative of `expSum c lam` at $x \in \mathbb{R}$. -/
theorem deriv_expSum {M : ℕ} (c lam : Fin M → ℂ) (x : ℝ) :
    deriv (expSum c lam) x = ∑ j : Fin M, (-c j * lam j) * Complex.exp (-lam j * (x : ℂ)) :=
  (hasDerivAt_expSum c lam x).deriv

/-- Negated first derivative $-\phi'(x) = \sum_{j=1}^M c_j \lambda_j \mathrm{e}^{-\lambda_j x}$,
expressed as an exponential sum with coefficients $j \mapsto c_j \lambda_j$. -/
theorem neg_deriv_expSum {M : ℕ} (c lam : Fin M → ℂ) (x : ℝ) :
    -deriv (expSum c lam) x = expSum (fun j ↦ c j * lam j) lam x := by
  rw [deriv_expSum, expSum_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma iteratedDeriv_expSum_eq_expSum {M : ℕ} (c lam : Fin M → ℂ) (k : ℕ) :
    iteratedDeriv k (expSum c lam) = expSum (fun j ↦ c j * (-lam j) ^ k) lam := by
  induction k with
  | zero =>
      ext x
      simp [expSum_def]
  | succ k ih =>
      ext x
      rw [iteratedDeriv_succ, ih, deriv_expSum, expSum_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring

/-- The $k$-th iterated derivative of `expSum c lam` at $x \in \mathbb{R}$ is
$\sum_{j=1}^M c_j (-\lambda_j)^k \mathrm{e}^{-\lambda_j x}$. -/
theorem iteratedDeriv_expSum {M : ℕ} (c lam : Fin M → ℂ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (expSum c lam) x =
      ∑ j : Fin M, c j * (-lam j) ^ k * Complex.exp (-lam j * (x : ℂ)) := by
  rw [iteratedDeriv_expSum_eq_expSum, expSum_def]

/-- Evaluating the $k$-th iterated derivative of `expSum c lam` at $0$ gives the moment sum
$\sum_{j=1}^M c_j (-\lambda_j)^k$. -/
theorem iteratedDeriv_expSum_zero {M : ℕ} (c lam : Fin M → ℂ) (k : ℕ) :
    iteratedDeriv k (expSum c lam) 0 = ∑ j : Fin M, c j * (-lam j) ^ k := by
  rw [iteratedDeriv_expSum]
  simp

/-- If every active exponent satisfies $\mathrm{Re}(\lambda_j) > 0$, then `expSum c lam` is Bochner
integrable on $(0, \infty)$. -/
theorem integrableOn_expSum_Ioi {M : ℕ} {c lam : Fin M → ℂ}
    (hlam : ∀ j, c j ≠ 0 → 0 < (lam j).re) :
    IntegrableOn (expSum c lam) (Ioi 0) volume := by
  unfold expSum
  refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
  by_cases hc : c j = 0
  · simp [hc]
  · have hre : (-lam j).re < 0 := by rw [Complex.neg_re]; linarith [hlam j hc]
    exact (integrableOn_exp_mul_complex_Ioi hre 0).const_mul (c j)

/-- If every active exponent satisfies $\mathrm{Re}(\lambda_j) > 0$, then `expSum c lam` belongs to
$L^p((0, \infty))$ for every $1 \le p \le \infty$. -/
theorem memLp_expSum_Ioi {M : ℕ} {c lam : Fin M → ℂ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hlam : ∀ j, c j ≠ 0 → 0 < (lam j).re) :
    MemLp (expSum c lam) p (volume.restrict (Ioi 0)) := by
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin M)),
      MemLp (fun x : ℝ ↦ c j * Complex.exp (-lam j * (x : ℂ))) p (volume.restrict (Ioi 0)) := by
    intro j _
    by_cases hc : c j = 0
    · simp [hc]
    · have hpos : 0 < (lam j).re := hlam j hc
      have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ c j * Complex.exp (-lam j * (x : ℂ)))
          (volume.restrict (Ioi 0)) :=
        (Continuous.aestronglyMeasurable (by fun_prop)).restrict
      rcases eq_or_ne p ⊤ with rfl | hp_top
      · refine memLp_top_of_bound hmeas ‖c j‖ ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [norm_mul, Complex.norm_exp]
        have hre : (-lam j * (x : ℂ)).re ≤ 0 := by
          simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
            Complex.ofReal_im, mul_zero, sub_zero]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpos.le) (mem_Ioi.mp hx).le
        exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr hre)
      · have hp0 : p ≠ 0 := ( zero_lt_one.trans_le hp ).ne'
        have hp_real : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
        rw [← integrable_norm_rpow_iff hmeas hp0 hp_top]
        have heq : (fun x : ℝ ↦ ‖c j * Complex.exp (-lam j * (x : ℂ))‖ ^ p.toReal) =
            fun x : ℝ ↦ ‖c j‖ ^ p.toReal * Real.exp (-(p.toReal * (lam j).re) * x) := by
          ext x
          rw [norm_mul, Complex.norm_exp, Real.mul_rpow (norm_nonneg _) (Real.exp_nonneg _),
            ← Real.exp_mul]
          congr 2
          simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
            Complex.ofReal_im, mul_zero, sub_zero]
          ring
        rw [heq]
        have hneg : -(p.toReal * (lam j).re) < 0 := neg_neg_of_pos (mul_pos hp_real hpos)
        exact (integrableOn_exp_mul_Ioi hneg 0).const_mul (‖c j‖ ^ p.toReal)
  exact memLp_finsetSum Finset.univ hterm

end ExponentialSum

/-! ### 2. Unilateral Laplace Transforms and Partial Fraction Decomposition -/

section UnilateralLaplace

/-- Unilateral Laplace transform $F(z) = \int_0^\infty \mathrm{e}^{-z x} f(x)\,\mathrm{d}x$ of a
real-valued function $f : \mathbb{R} \to \mathbb{R}$ at $z \in \mathbb{C}$, defined via the
canonical complex Laplace transform `_root_.LaplaceTransform.complexLaplace`. -/
noncomputable def realLaplace (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  complexLaplace (fun x ↦ (f x : ℂ)) z

/-- Definitional unfolding of `LaplaceTransform.realLaplace`. -/
lemma realLaplace_def (f : ℝ → ℝ) (z : ℂ) :
    realLaplace f z = complexLaplace (fun x ↦ (f x : ℂ)) z := rfl

@[simp, grind =]
lemma realLaplace_zero (z : ℂ) : realLaplace 0 z = 0 := by
  simp [realLaplace_def, complexLaplace_def]

/-- Linearity of `realLaplace` under real scalar multiplication. -/
theorem realLaplace_const_mul (a : ℝ) (f : ℝ → ℝ) (z : ℂ) :
    realLaplace (fun x ↦ a * f x) z = (a : ℂ) * realLaplace f z := by
  simp_rw [realLaplace_def, Complex.ofReal_mul, complexLaplace_const_mul]

/-- Additivity of `realLaplace` when both Laplace integrands are integrable on $(0, \infty)$. -/
theorem realLaplace_add {f g : ℝ → ℝ} {z : ℂ}
    (hf : IntegrableOn (fun x : ℝ ↦ (f x : ℂ) * Complex.exp (-z * (x : ℂ))) (Ioi 0) volume)
    (hg : IntegrableOn (fun x : ℝ ↦ (g x : ℂ) * Complex.exp (-z * (x : ℂ))) (Ioi 0) volume) :
    realLaplace (f + g) z = realLaplace f z + realLaplace g z := by
  have hf' : IntegrableOn (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * (f x : ℂ)) (Ioi 0) volume :=
    hf.congr_fun (fun x _ ↦ mul_comm _ _) measurableSet_Ioi
  have hg' : IntegrableOn (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * (g x : ℂ)) (Ioi 0) volume :=
    hg.congr_fun (fun x _ ↦ mul_comm _ _) measurableSet_Ioi
  rw [realLaplace_def, realLaplace_def, realLaplace_def, ← complexLaplace_add hf' hg']
  congr 1
  ext x
  simp

/-- Subtraction formula for `realLaplace` when both Laplace integrands are integrable on
$(0, \infty)$. -/
theorem realLaplace_sub {f g : ℝ → ℝ} {z : ℂ}
    (hf : IntegrableOn (fun x : ℝ ↦ (f x : ℂ) * Complex.exp (-z * (x : ℂ))) (Ioi 0) volume)
    (hg : IntegrableOn (fun x : ℝ ↦ (g x : ℂ) * Complex.exp (-z * (x : ℂ))) (Ioi 0) volume) :
    realLaplace (f - g) z = realLaplace f z - realLaplace g z := by
  have hf' : IntegrableOn (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * (f x : ℂ)) (Ioi 0) volume :=
    hf.congr_fun (fun x _ ↦ mul_comm _ _) measurableSet_Ioi
  have hg' : IntegrableOn (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * (g x : ℂ)) (Ioi 0) volume :=
    hg.congr_fun (fun x _ ↦ mul_comm _ _) measurableSet_Ioi
  rw [realLaplace_def, realLaplace_def, realLaplace_def, ← complexLaplace_sub hf' hg']
  congr 1
  ext x
  simp

/-- If $f \in L^1((0, \infty))$ and $\mathrm{Re}(z) \ge 0$, then $x \mapsto f(x)\mathrm{e}^{-z x}$
is Bochner integrable on $(0, \infty)$. -/
theorem integrableOn_mul_cexp_Ioi_of_re_nonneg {f : ℝ → ℂ} {z : ℂ}
    (hf : IntegrableOn f (Ioi 0) volume) (hz : 0 ≤ z.re) :
    IntegrableOn (fun x : ℝ ↦ f x * Complex.exp (-z * (x : ℂ))) (Ioi 0) volume := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)))
      (volume.restrict (Ioi 0)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).restrict
  refine hf.integrable.mono (hf.aestronglyMeasurable.mul hmeas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, Complex.norm_exp]
  have hre : (-z * (x : ℂ)).re ≤ 0 := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (mem_Ioi.mp hx).le
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr hre)

/-- If a real-valued function $f : \mathbb{R} \to \mathbb{R}$ is integrable on $(0, \infty)$ and
$\mathrm{Re}(z) \ge 0$, then its complex Laplace integrand is integrable on $(0, \infty)$. -/
theorem integrableOn_ofReal_mul_cexp_Ioi_of_re_nonneg {f : ℝ → ℝ} {z : ℂ}
    (hf : IntegrableOn f (Ioi 0) volume) (hz : 0 ≤ z.re) :
    IntegrableOn (fun x : ℝ ↦ (f x : ℂ) * Complex.exp (-z * (x : ℂ))) (Ioi 0) volume :=
  integrableOn_mul_cexp_Ioi_of_re_nonneg hf.ofReal hz

/-- Schwarz conjugate symmetry $F(\overline{z}) = \overline{F(z)}$ for the Laplace transform of any
real-valued function $f : \mathbb{R} \to \mathbb{R}$. -/
theorem realLaplace_conj (f : ℝ → ℝ) (z : ℂ) :
    realLaplace f (star z) = star (realLaplace f z) := by
  simp only [realLaplace_def, complexLaplace_def, RCLike.star_def]
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_ofReal]

/-- Single-mode Laplace integral $\int_0^\infty \mathrm{e}^{-w x} \mathrm{e}^{-z x}\,\mathrm{d}x =
(z + w)^{-1}$ on the open half-plane $\mathrm{Re}(z + w) > 0$. -/
theorem integral_cexp_neg_mul_cexp_neg_Ioi {z w : ℂ} (hzw : 0 < (z + w).re) :
    ∫ x in Ioi (0 : ℝ), Complex.exp (-w * (x : ℂ)) * Complex.exp (-z * (x : ℂ)) = (z + w)⁻¹ := by
  have heq : (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)) * Complex.exp (-z * (x : ℂ))) =
      fun x : ℝ ↦ Complex.exp (-(z + w) * (x : ℂ)) := by
    ext x
    rw [← Complex.exp_add]
    congr 1
    ring
  have hre : (-(z + w)).re < 0 := by rw [Complex.neg_re]; linarith
  rw [heq, integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [neg_div_neg_eq, one_div]

/-- Single-mode Laplace transform formula `complexLaplace (fun x ↦ exp (-w * x)) z = (z + w)⁻¹`
for $\mathrm{Re}(z + w) > 0$. -/
theorem complexLaplace_cexp_neg {z w : ℂ} (hzw : 0 < (z + w).re) :
    complexLaplace (fun x ↦ Complex.exp (-w * (x : ℂ))) z = (z + w)⁻¹ := by
  rw [complexLaplace_def]
  rw [setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm _ _]
  exact integral_cexp_neg_mul_cexp_neg_Ioi hzw

/-- Integrability of the Laplace integrand of `expSum c lam` at $z \in \mathbb{C}$ whenever every
active mode satisfies $\mathrm{Re}(z + \lambda_j) > 0$. -/
theorem integrableOn_expSum_mul_cexp_Ioi {M : ℕ} {c lam : Fin M → ℂ} {z : ℂ}
    (hz : ∀ j, c j ≠ 0 → 0 < (z + lam j).re) :
    IntegrableOn (fun x : ℝ ↦ expSum c lam x * Complex.exp (-z * (x : ℂ))) (Ioi 0) volume := by
  have heq : (fun x : ℝ ↦ expSum c lam x * Complex.exp (-z * (x : ℂ))) =
      expSum c (fun j ↦ z + lam j) := by
    ext x
    rw [expSum_def, expSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  rw [heq]
  exact integrableOn_expSum_Ioi hz

/-- Partial fraction identity for the Laplace transform of an exponential sum: whenever every
active mode satisfies $\mathrm{Re}(z + \lambda_j) > 0$,
`complexLaplace (expSum c lam) z = ∑ j, c j / (z + lam j)`. -/
theorem complexLaplace_expSum {M : ℕ} {c lam : Fin M → ℂ} {z : ℂ}
    (hz : ∀ j, c j ≠ 0 → 0 < (z + lam j).re) :
    complexLaplace (expSum c lam) z = ∑ j : Fin M, c j / (z + lam j) := by
  rw [complexLaplace_def]
  have hsum : (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * expSum c lam x) =
      fun x : ℝ ↦ ∑ j : Fin M,
        c j * (Complex.exp (-lam j * (x : ℂ)) * Complex.exp (-z * (x : ℂ))) := by
    ext x
    rw [expSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, integral_finsetSum Finset.univ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hc : c j = 0
    · simp [hc]
    · rw [integral_const_mul, integral_cexp_neg_mul_cexp_neg_Ioi (hz j hc), div_eq_mul_inv]
  · intro j _
    by_cases hc : c j = 0
    · simp [hc]
    · have heq : (fun x : ℝ ↦
          c j * (Complex.exp (-lam j * (x : ℂ)) * Complex.exp (-z * (x : ℂ)))) =
          fun x : ℝ ↦ c j * Complex.exp (-(z + lam j) * (x : ℂ)) := by
        ext x
        rw [← Complex.exp_add]
        congr 2
        ring
      rw [heq]
      have hre : (-(z + lam j)).re < 0 := by rw [Complex.neg_re]; linarith [hz j hc]
      exact (integrableOn_exp_mul_complex_Ioi hre 0).const_mul (c j)

/-- Partial fraction identity for `complexLaplace (expSum c lam) z` when all exponents satisfy
$\mathrm{Re}(z + \lambda_j) > 0$. -/
theorem complexLaplace_expSum_of_pos_re {M : ℕ} (c : Fin M → ℂ) {lam : Fin M → ℂ} {z : ℂ}
    (hz : ∀ j, 0 < (z + lam j).re) :
    complexLaplace (expSum c lam) z = ∑ j : Fin M, c j / (z + lam j) :=
  complexLaplace_expSum fun j _ ↦ hz j

end UnilateralLaplace

/-! ### 3. Forward and Converse Laplace Approximation Bounds -/

section ErrorBounds

/-- Forward $L^1$ Laplace error bound in integral form on the closed right half-plane
$\mathrm{Re}(z) \ge 0$. -/
theorem norm_complexLaplace_sub_le_integral_norm {f g : ℝ → ℂ} {z : ℂ}
    (hf : IntegrableOn f (Ioi 0) volume) (hg : IntegrableOn g (Ioi 0) volume) (hz : 0 ≤ z.re) :
    ‖complexLaplace f z - complexLaplace g z‖ ≤ ∫ x in Ioi (0 : ℝ), ‖f x - g x‖ := by
  have hfi := (integrableOn_mul_cexp_Ioi_of_re_nonneg hf hz).congr_fun
    (fun x _ ↦ mul_comm _ _) measurableSet_Ioi
  have hgi := (integrableOn_mul_cexp_Ioi_of_re_nonneg hg hz).congr_fun
    (fun x _ ↦ mul_comm _ _) measurableSet_Ioi
  have hsub_int :
      IntegrableOn (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * (f - g) x) (Ioi 0) volume :=
    (hfi.sub hgi).congr_fun (fun x _ ↦ (mul_sub _ _ _).symm) measurableSet_Ioi
  rw [← complexLaplace_sub hfi hgi, complexLaplace_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on hsub_int.norm (hf.sub hg).norm measurableSet_Ioi fun x hx ↦ ?_
  simp only [Pi.sub_apply, norm_mul, Complex.norm_exp]
  have hre : (-z * (x : ℂ)).re ≤ 0 := by
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) (mem_Ioi.mp hx).le
  exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr hre)

/-- Forward $L^1$ Laplace error bound in `eLpNorm` form on the closed right half-plane
$\mathrm{Re}(z) \ge 0$. -/
theorem norm_complexLaplace_sub_le_eLpNorm_one {f g : ℝ → ℂ} {z : ℂ}
    (hf : IntegrableOn f (Ioi 0) volume) (hg : IntegrableOn g (Ioi 0) volume) (hz : 0 ≤ z.re) :
    ‖complexLaplace f z - complexLaplace g z‖ ≤
      (eLpNorm (f - g) 1 (volume.restrict (Ioi 0))).toReal := by
  have hfg : MemLp (f - g) 1 (volume.restrict (Ioi 0)) := memLp_one_iff_integrable.mpr (hf.sub hg)
  have _hne : eLpNorm (f - g) 1 (volume.restrict (Ioi 0)) ≠ ⊤ := hfg.eLpNorm_ne_top
  rw [hfg.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, Real.rpow_one, inv_one]
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact norm_complexLaplace_sub_le_integral_norm hf hg hz

/-- Forward $L^1$ Laplace error bound in integral form for a real-valued function $f$ and a
decaying exponential sum `expSum c lam` on $\mathrm{Re}(z) \ge 0$. -/
theorem norm_realLaplace_sub_expSum_le_integral_norm {M : ℕ} {f : ℝ → ℝ} {c lam : Fin M → ℂ}
    {z : ℂ} (hf : IntegrableOn f (Ioi 0) volume) (hlam : ∀ j, c j ≠ 0 → 0 < (lam j).re)
    (hz : 0 ≤ z.re) :
    ‖realLaplace f z - complexLaplace (expSum c lam) z‖ ≤
      ∫ x in Ioi (0 : ℝ), ‖(f x : ℂ) - expSum c lam x‖ :=
  norm_complexLaplace_sub_le_integral_norm hf.ofReal (integrableOn_expSum_Ioi hlam) hz

/-- Forward $L^1$ Laplace error bound in `eLpNorm` form for a real-valued function $f$ and a
decaying exponential sum `expSum c lam` on $\mathrm{Re}(z) \ge 0$. -/
theorem norm_realLaplace_sub_expSum_le_eLpNorm_one {M : ℕ} {f : ℝ → ℝ} {c lam : Fin M → ℂ}
    {z : ℂ} (hf : IntegrableOn f (Ioi 0) volume) (hlam : ∀ j, c j ≠ 0 → 0 < (lam j).re)
    (hz : 0 ≤ z.re) :
    ‖realLaplace f z - complexLaplace (expSum c lam) z‖ ≤
      (eLpNorm ((fun x ↦ (f x : ℂ)) - expSum c lam) 1 (volume.restrict (Ioi 0))).toReal :=
  norm_complexLaplace_sub_le_eLpNorm_one hf.ofReal (integrableOn_expSum_Ioi hlam) hz

/-- Forward $L^1$ rational partial-fraction error bound on $\mathrm{Re}(z) \ge 0$ for a real-valued
profile $f \in L^1(0, \infty)$ approximated by `expSum c lam`. -/
theorem norm_realLaplace_sub_partialFraction_le_eLpNorm_one {M : ℕ} {f : ℝ → ℝ}
    {c lam : Fin M → ℂ} {z : ℂ} (hf : IntegrableOn f (Ioi 0) volume)
    (hlam : ∀ j, c j ≠ 0 → 0 < (lam j).re) (hz : 0 ≤ z.re) :
    ‖realLaplace f z - ∑ j : Fin M, c j / (z + lam j)‖ ≤
      (eLpNorm ((fun x ↦ (f x : ℂ)) - expSum c lam) 1 (volume.restrict (Ioi 0))).toReal := by
  have hzlam : ∀ j, c j ≠ 0 → 0 < (z + lam j).re := fun j hcj ↦ by
    simp only [Complex.add_re]
    linarith [hlam j hcj]
  rw [← complexLaplace_expSum hzlam]
  exact norm_realLaplace_sub_expSum_le_eLpNorm_one hf hlam hz

/-- Forward Hölder $L^p$ Laplace error bound on the open right half-plane $\mathrm{Re}(z) > 0$:
for conjugate exponents $1/p + 1/q = 1$ ($p, q > 1$),
$\|F(z) - G(z)\| \le \|f - g\|_{L^p(0, \infty)} / (q\,\mathrm{Re}(z))^{1/q}$. -/
theorem norm_complexLaplace_sub_le_eLpNorm_div {f g : ℝ → ℂ} {p q : ℝ} {z : ℂ}
    (hpq : p.HolderConjugate q) (hz : 0 < z.re)
    (hf : IntegrableOn (fun x : ℝ ↦ f x * Complex.exp (-z * (x : ℂ))) (Ioi 0) volume)
    (hg : IntegrableOn (fun x : ℝ ↦ g x * Complex.exp (-z * (x : ℂ))) (Ioi 0) volume)
    (hfg : MemLp (f - g) (ENNReal.ofReal p) (volume.restrict (Ioi 0))) :
    ‖complexLaplace f z - complexLaplace g z‖ ≤
      (eLpNorm (f - g) (ENNReal.ofReal p) (volume.restrict (Ioi 0))).toReal /
        (q * z.re) ^ (1 / q) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let k : ℝ → ℂ := fun x ↦ Complex.exp (-z * (x : ℂ))
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hqz_pos : 0 < q * z.re := mul_pos hq_pos hz
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq_pos).ne'
  have _hne_top : eLpNorm (f - g) (ENNReal.ofReal p) μ ≠ ⊤ := hfg.eLpNorm_ne_top
  have hk_meas : AEStronglyMeasurable k μ :=
    (Continuous.aestronglyMeasurable (by fun_prop)).restrict
  have hk_rpow_eq : (fun x : ℝ ↦ ‖k x‖ ^ q) = fun x : ℝ ↦ Real.exp (-(q * z.re) * x) := by
    ext x
    simp only [k, Complex.norm_exp, ← Real.exp_mul]
    congr 1
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have hk_int : Integrable (fun x : ℝ ↦ ‖k x‖ ^ q) μ := by
    rw [hk_rpow_eq]
    exact integrableOn_exp_mul_Ioi (neg_neg_of_pos hqz_pos) 0
  have hk_mem : MemLp k (ENNReal.ofReal q) μ := by
    rw [← integrable_norm_rpow_iff hk_meas hq0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq_pos.le]
    exact hk_int
  have hk_val : (∫ x, ‖k x‖ ^ q ∂μ) ^ (1 / q) = ((q * z.re) ^ (1 / q))⁻¹ := by
    rw [hk_rpow_eq]
    have hint_val : ∫ x, Real.exp (-(q * z.re) * x) ∂μ = (q * z.re)⁻¹ := by
      change ∫ x in Ioi (0 : ℝ), Real.exp (-(q * z.re) * x) = (q * z.re)⁻¹
      rw [integral_exp_mul_Ioi (neg_neg_of_pos hqz_pos) 0, mul_zero, Real.exp_zero,
        neg_div_neg_eq, one_div]
    rw [hint_val, Real.inv_rpow hqz_pos.le]
  have hfg_val : (∫ x, ‖(f - g) x‖ ^ p ∂μ) ^ (1 / p) =
      (eLpNorm (f - g) (ENNReal.ofReal p) μ).toReal := by
    rw [hfg.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp_pos.le, one_div]
    have hnn : 0 ≤ (∫ x, ‖(f - g) x‖ ^ p ∂μ) ^ p⁻¹ :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
    rw [ENNReal.toReal_ofReal hnn]
  have hf' : IntegrableOn (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * f x) (Ioi 0) volume :=
    hf.congr_fun (fun x _ ↦ mul_comm _ _) measurableSet_Ioi
  have hg' : IntegrableOn (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ)) * g x) (Ioi 0) volume :=
    hg.congr_fun (fun x _ ↦ mul_comm _ _) measurableSet_Ioi
  rw [← complexLaplace_sub hf' hg', complexLaplace_def]
  calc ‖∫ x, (k x * (f - g) x) ∂μ‖
    _ ≤ ∫ x, ‖k x * (f - g) x‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖(f - g) x‖ * ‖k x‖ ∂μ := by simp_rw [norm_mul, mul_comm]
    _ ≤ (∫ x, ‖(f - g) x‖ ^ p ∂μ) ^ (1 / p) * (∫ x, ‖k x‖ ^ q ∂μ) ^ (1 / q) :=
      integral_mul_norm_le_Lp_mul_Lq hpq hfg hk_mem
    _ = (eLpNorm (f - g) (ENNReal.ofReal p) μ).toReal / (q * z.re) ^ (1 / q) := by
      rw [hfg_val, hk_val, ← div_eq_mul_inv]

/-- Specialization of the Hölder $L^p$ Laplace error bound to a real-valued profile $f$ and an
exponential sum `expSum c lam` on $\mathrm{Re}(z) > 0$. -/
theorem norm_realLaplace_sub_expSum_le_eLpNorm_div {M : ℕ} {f : ℝ → ℝ} {c lam : Fin M → ℂ}
    {p q : ℝ} {z : ℂ} (hpq : p.HolderConjugate q) (hz : 0 < z.re)
    (hf : IntegrableOn (fun x : ℝ ↦ (f x : ℂ) * Complex.exp (-z * (x : ℂ))) (Ioi 0) volume)
    (hlam : ∀ j, c j ≠ 0 → 0 < (z + lam j).re)
    (hfg : MemLp ((fun x ↦ (f x : ℂ)) - expSum c lam) (ENNReal.ofReal p)
      (volume.restrict (Ioi 0))) :
    ‖realLaplace f z - complexLaplace (expSum c lam) z‖ ≤
      (eLpNorm ((fun x ↦ (f x : ℂ)) - expSum c lam) (ENNReal.ofReal p)
        (volume.restrict (Ioi 0))).toReal / (q * z.re) ^ (1 / q) :=
  norm_complexLaplace_sub_le_eLpNorm_div hpq hz hf (integrableOn_expSum_mul_cexp_Ioi hlam) hfg

/-- Specialization of the Hölder $L^p$ Laplace error bound to the partial fraction rational
function $\sum_{j=1}^M c_j / (z + \lambda_j)$ on $\mathrm{Re}(z) > 0$. -/
theorem norm_realLaplace_sub_partialFraction_le_eLpNorm_div {M : ℕ} {f : ℝ → ℝ}
    {c lam : Fin M → ℂ} {p q : ℝ} {z : ℂ} (hpq : p.HolderConjugate q) (hz : 0 < z.re)
    (hf : IntegrableOn (fun x : ℝ ↦ (f x : ℂ) * Complex.exp (-z * (x : ℂ))) (Ioi 0) volume)
    (hlam : ∀ j, c j ≠ 0 → 0 < (z + lam j).re)
    (hfg : MemLp ((fun x ↦ (f x : ℂ)) - expSum c lam) (ENNReal.ofReal p)
      (volume.restrict (Ioi 0))) :
    ‖realLaplace f z - ∑ j : Fin M, c j / (z + lam j)‖ ≤
      (eLpNorm ((fun x ↦ (f x : ℂ)) - expSum c lam) (ENNReal.ofReal p)
        (volume.restrict (Ioi 0))).toReal / (q * z.re) ^ (1 / q) := by
  rw [← complexLaplace_expSum hlam]
  exact norm_realLaplace_sub_expSum_le_eLpNorm_div hpq hz hf hlam hfg

private lemma integrable_bromwichIntegrand (c x : ℝ) {W : ℂ → ℂ}
    (hW : Integrable (fun y : ℝ ↦ W ((c : ℂ) + (y : ℂ) * Complex.I)) volume) :
    Integrable (fun y : ℝ ↦
      Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (x : ℂ)) *
        W ((c : ℂ) + (y : ℂ) * Complex.I)) volume := by
  have hexp_meas : AEStronglyMeasurable
      (fun y : ℝ ↦ Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (x : ℂ))) volume :=
    Continuous.aestronglyMeasurable (by fun_prop)
  refine (hW.norm.const_mul (Real.exp (c * x))).mono' (hexp_meas.mul hW.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, Complex.norm_exp]
  have hre : (((c : ℂ) + (y : ℂ) * Complex.I) * (x : ℂ)).re = c * x := by simp
  rw [hre]

/-- Vertical-line $L^1$ bound on `PaleyWiener.bromwichInversion c W x` for any abscissa
$c \in \mathbb{R}$ and $x \in \mathbb{R}$. -/
theorem norm_bromwichInversion_le (c x : ℝ) (W : ℂ → ℂ) :
    ‖PaleyWiener.bromwichInversion c W x‖ ≤
      Real.exp (c * x) / (2 * Real.pi) *
        ∫ y : ℝ, ‖W ((c : ℂ) + (y : ℂ) * Complex.I)‖ := by
  rw [PaleyWiener.bromwichInversion_def, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc (2 * Real.pi)⁻¹ *
        ‖∫ y : ℝ, Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (x : ℂ)) *
          W ((c : ℂ) + (y : ℂ) * Complex.I)‖
    _ ≤ (2 * Real.pi)⁻¹ *
        ∫ y : ℝ, ‖Complex.exp (((c : ℂ) + (y : ℂ) * Complex.I) * (x : ℂ)) *
          W ((c : ℂ) + (y : ℂ) * Complex.I)‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = (2 * Real.pi)⁻¹ * ∫ y : ℝ, Real.exp (c * x) * ‖W ((c : ℂ) + (y : ℂ) * Complex.I)‖ := by
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [norm_mul, Complex.norm_exp]
      have hre : (((c : ℂ) + (y : ℂ) * Complex.I) * (x : ℂ)).re = c * x := by simp
      rw [hre]
    _ = Real.exp (c * x) / (2 * Real.pi) * ∫ y : ℝ, ‖W ((c : ℂ) + (y : ℂ) * Complex.I)‖ := by
      rw [integral_const_mul, div_eq_mul_inv]
      ring

/-- Difference-function vertical-line Bromwich $L^1$ bound for `PaleyWiener.bromwichInversion` at
any abscissa $c \in \mathbb{R}$. -/
theorem norm_bromwichInversion_sub_apply_le (c x : ℝ) (F R : ℂ → ℂ) :
    ‖PaleyWiener.bromwichInversion c (F - R) x‖ ≤
      Real.exp (c * x) / (2 * Real.pi) *
        ∫ y : ℝ, ‖F ((c : ℂ) + (y : ℂ) * Complex.I) - R ((c : ℂ) + (y : ℂ) * Complex.I)‖ :=
  norm_bromwichInversion_le c x (F - R)

/-- Linearity of `PaleyWiener.bromwichInversion` under subtraction when both vertical slices along
$\mathrm{Re}(z) = c$ are integrable. -/
theorem bromwichInversion_sub (c x : ℝ) {F R : ℂ → ℂ}
    (hF : Integrable (fun y : ℝ ↦ F ((c : ℂ) + (y : ℂ) * Complex.I)) volume)
    (hR : Integrable (fun y : ℝ ↦ R ((c : ℂ) + (y : ℂ) * Complex.I)) volume) :
    PaleyWiener.bromwichInversion c F x - PaleyWiener.bromwichInversion c R x =
      PaleyWiener.bromwichInversion c (F - R) x := by
  rw [PaleyWiener.bromwichInversion_def, PaleyWiener.bromwichInversion_def,
    PaleyWiener.bromwichInversion_def, ← mul_sub,
    ← integral_sub (integrable_bromwichIntegrand c x hF) (integrable_bromwichIntegrand c x hR)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp [mul_sub]

/-- Converse vertical-line Bromwich $L^1$ bound: for any abscissa $c \in \mathbb{R}$, $x \in
\mathbb{R}$, and functions $F, R : \mathbb{C} \to \mathbb{C}$ with integrable vertical slices along
$c + \mathrm{i}\mathbb{R}$, the difference of their Bromwich inversions is bounded by
$\frac{\mathrm{e}^{c x}}{2\pi} \int_{\mathbb{R}} \|F(c + \mathrm{i} y) - R(c + \mathrm{i} y)\|
\,\mathrm{d}y$. -/
theorem norm_bromwichInversion_sub_le (c x : ℝ) {F R : ℂ → ℂ}
    (hF : Integrable (fun y : ℝ ↦ F ((c : ℂ) + (y : ℂ) * Complex.I)) volume)
    (hR : Integrable (fun y : ℝ ↦ R ((c : ℂ) + (y : ℂ) * Complex.I)) volume) :
    ‖PaleyWiener.bromwichInversion c F x - PaleyWiener.bromwichInversion c R x‖ ≤
      Real.exp (c * x) / (2 * Real.pi) *
        ∫ y : ℝ, ‖F ((c : ℂ) + (y : ℂ) * Complex.I) - R ((c : ℂ) + (y : ℂ) * Complex.I)‖ := by
  rw [bromwichInversion_sub c x hF hR]
  exact norm_bromwichInversion_sub_apply_le c x F R

/-- Pointwise inverse-Laplace error bound for functions $f, \phi$ represented by vertical-line
Bromwich integrals of $F$ and $R$ along $\mathrm{Re}(z) = c$. -/
theorem norm_sub_le_of_eq_bromwichInversion {c x : ℝ} {f φ : ℝ → ℂ} {F R : ℂ → ℂ}
    (hf : f x = PaleyWiener.bromwichInversion c F x)
    (hφ : φ x = PaleyWiener.bromwichInversion c R x)
    (hF : Integrable (fun y : ℝ ↦ F ((c : ℂ) + (y : ℂ) * Complex.I)) volume)
    (hR : Integrable (fun y : ℝ ↦ R ((c : ℂ) + (y : ℂ) * Complex.I)) volume) :
    ‖f x - φ x‖ ≤
      Real.exp (c * x) / (2 * Real.pi) *
        ∫ y : ℝ, ‖F ((c : ℂ) + (y : ℂ) * Complex.I) - R ((c : ℂ) + (y : ℂ) * Complex.I)‖ := by
  rw [hf, hφ]
  exact norm_bromwichInversion_sub_le c x hF hR

/-- Exponentially weighted uniform error bound
$\mathrm{e}^{-c x} \|f(x) - \phi(x)\| \le \frac{1}{2\pi} \int_{\mathbb{R}} \|F(c + \mathrm{i} y) -
R(c + \mathrm{i} y)\|\,\mathrm{d}y$ when $f$ and $\phi$ coincide with the Bromwich inversions of $F$
and $R$ along $\mathrm{Re}(z) = c$. -/
theorem exp_neg_mul_norm_sub_le_of_eq_bromwichInversion {c x : ℝ} {f φ : ℝ → ℂ} {F R : ℂ → ℂ}
    (hf : f x = PaleyWiener.bromwichInversion c F x)
    (hφ : φ x = PaleyWiener.bromwichInversion c R x)
    (hF : Integrable (fun y : ℝ ↦ F ((c : ℂ) + (y : ℂ) * Complex.I)) volume)
    (hR : Integrable (fun y : ℝ ↦ R ((c : ℂ) + (y : ℂ) * Complex.I)) volume) :
    Real.exp (-c * x) * ‖f x - φ x‖ ≤
      (2 * Real.pi)⁻¹ *
        ∫ y : ℝ, ‖F ((c : ℂ) + (y : ℂ) * Complex.I) - R ((c : ℂ) + (y : ℂ) * Complex.I)‖ := by
  have hbound := mul_le_mul_of_nonneg_left
    (norm_sub_le_of_eq_bromwichInversion hf hφ hF hR) (Real.exp_nonneg (-c * x))
  refine hbound.trans_eq ?_
  rw [← mul_assoc, div_eq_mul_inv, ← mul_assoc, ← Real.exp_add]
  have hzero : -c * x + c * x = 0 := by ring
  rw [hzero, Real.exp_zero, one_mul]

/-- Right-half-plane ($c > 0$) Bromwich inversion error bound between a real-valued profile $f$ and
an exponential sum `expSum cVec lam` with $\mathrm{Re}(\lambda_j) \ge 0$, expressed directly in
terms of `realLaplace f` and the partial fraction $\sum_j c_j / (z + \lambda_j)$ along
$c + \mathrm{i}\mathbb{R}$. -/
theorem norm_ofReal_sub_expSum_le_of_eq_bromwichInversion {M : ℕ} {c x : ℝ}
    {f : ℝ → ℝ} {cVec lam : Fin M → ℂ} {F R : ℂ → ℂ} (hc : 0 < c)
    (hf_inv : (f x : ℂ) = PaleyWiener.bromwichInversion c F x)
    (hφ_inv : expSum cVec lam x = PaleyWiener.bromwichInversion c R x)
    (hF_lap : ∀ y : ℝ, F ((c : ℂ) + (y : ℂ) * Complex.I) =
      realLaplace f ((c : ℂ) + (y : ℂ) * Complex.I))
    (hR_lap : ∀ z : ℂ, 0 < z.re → R z = complexLaplace (expSum cVec lam) z)
    (hlam : ∀ j, cVec j ≠ 0 → 0 ≤ (lam j).re)
    (hF_int : Integrable (fun y : ℝ ↦ F ((c : ℂ) + (y : ℂ) * Complex.I)) volume)
    (hR_int : Integrable (fun y : ℝ ↦ R ((c : ℂ) + (y : ℂ) * Complex.I)) volume) :
    ‖(f x : ℂ) - expSum cVec lam x‖ ≤
      Real.exp (c * x) / (2 * Real.pi) *
        ∫ y : ℝ, ‖realLaplace f ((c : ℂ) + (y : ℂ) * Complex.I) -
          ∑ j : Fin M, cVec j / ((c : ℂ) + (y : ℂ) * Complex.I + lam j)‖ := by
  refine (norm_sub_le_of_eq_bromwichInversion (f := fun y ↦ (f y : ℂ))
    hf_inv hφ_inv hF_int hR_int).trans_eq ?_
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hz_re : 0 < ((c : ℂ) + (y : ℂ) * Complex.I).re := by simpa using hc
  have hz_lam : ∀ j, cVec j ≠ 0 → 0 < ((c : ℂ) + (y : ℂ) * Complex.I + lam j).re := fun j hj ↦ by
    have := hlam j hj
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
    linarith
  dsimp only
  rw [hF_lap y, hR_lap _ hz_re, complexLaplace_expSum hz_lam]

end ErrorBounds

/-! ### 4. Sector-Boundary Curve $\gamma_{A, B}$ and Equidistant Conjugate-Symmetric Nodes -/

section SectorBoundary

/-- Piecewise-linear V-shaped sector-boundary curve
$\gamma_{A, B} = [A - B\mathrm{i}, 0] \cup [0, A + B\mathrm{i}] \subset \mathbb{C}$. -/
noncomputable def sectorBoundaryCurve (A B : ℝ) : Set ℂ :=
  segment ℝ ((A : ℂ) - (B : ℂ) * Complex.I) 0 ∪ segment ℝ 0 ((A : ℂ) + (B : ℂ) * Complex.I)

/-- Definitional unfolding of `LaplaceTransform.sectorBoundaryCurve`. -/
lemma sectorBoundaryCurve_def (A B : ℝ) :
    sectorBoundaryCurve A B =
      segment ℝ ((A : ℂ) - (B : ℂ) * Complex.I) 0 ∪
        segment ℝ 0 ((A : ℂ) + (B : ℂ) * Complex.I) := rfl

/-- Constant-speed parameterization $t \mapsto |t| A + \mathrm{i} t B$ of $\gamma_{A, B}$ for
$t \in [-1, 1]$. -/
noncomputable def sectorBoundaryParam (A B t : ℝ) : ℂ :=
  ((|t| * A : ℝ) : ℂ) + ((t * B : ℝ) : ℂ) * Complex.I

/-- Definitional unfolding of `LaplaceTransform.sectorBoundaryParam`. -/
lemma sectorBoundaryParam_def (A B t : ℝ) :
    sectorBoundaryParam A B t = ((|t| * A : ℝ) : ℂ) + ((t * B : ℝ) : ℂ) * Complex.I := rfl

@[simp, grind =]
lemma sectorBoundaryParam_re (A B t : ℝ) : (sectorBoundaryParam A B t).re = |t| * A := by
  simp [sectorBoundaryParam_def]

@[simp, grind =]
lemma sectorBoundaryParam_im (A B t : ℝ) : (sectorBoundaryParam A B t).im = t * B := by
  simp [sectorBoundaryParam_def]

@[simp, grind =]
lemma sectorBoundaryParam_zero (A B : ℝ) : sectorBoundaryParam A B 0 = 0 := by
  simp [sectorBoundaryParam_def]

@[simp, grind =]
lemma sectorBoundaryParam_neg_one (A B : ℝ) :
    sectorBoundaryParam A B (-1) = (A : ℂ) - (B : ℂ) * Complex.I := by
  simp [sectorBoundaryParam_def, sub_eq_add_neg]

@[simp, grind =]
lemma sectorBoundaryParam_one (A B : ℝ) :
    sectorBoundaryParam A B 1 = (A : ℂ) + (B : ℂ) * Complex.I := by
  simp [sectorBoundaryParam_def]

/-- Reversing the sign of $t$ conjugates `sectorBoundaryParam A B t`. -/
theorem sectorBoundaryParam_neg (A B t : ℝ) :
    sectorBoundaryParam A B (-t) = star (sectorBoundaryParam A B t) := by
  apply Complex.ext
  · simp [sectorBoundaryParam_def]
  · simp [sectorBoundaryParam_def]

/-- The image of $[-1, 1]$ under `sectorBoundaryParam A B` is the piecewise-linear curve
`sectorBoundaryCurve A B`. -/
theorem image_sectorBoundaryParam_Icc (A B : ℝ) :
    sectorBoundaryParam A B '' Icc (-1 : ℝ) 1 = sectorBoundaryCurve A B := by
  have hIcc : Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 0 ∪ Icc (0 : ℝ) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [hIcc, image_union, sectorBoundaryCurve_def]
  congr 1
  · ext z
    simp only [mem_image, mem_Icc, segment_eq_image, smul_zero, add_zero]
    constructor
    · rintro ⟨t, ⟨ht1, ht0⟩, rfl⟩
      refine ⟨1 + t, ⟨by linarith, by linarith⟩, ?_⟩
      rw [Complex.real_smul, sectorBoundaryParam_def, abs_of_nonpos ht0]
      push_cast
      ring
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      refine ⟨-(1 - θ), ⟨by linarith, by linarith⟩, ?_⟩
      rw [Complex.real_smul, sectorBoundaryParam_def, abs_of_nonpos (by linarith)]
      push_cast
      ring
  · ext z
    simp only [mem_image, mem_Icc, segment_eq_image, smul_zero, zero_add]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
      rw [Complex.real_smul, sectorBoundaryParam_def, abs_of_nonneg ht0]
      push_cast
      ring
    · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      refine ⟨θ, ⟨hθ0, hθ1⟩, ?_⟩
      rw [Complex.real_smul, sectorBoundaryParam_def, abs_of_nonneg hθ0]
      push_cast
      ring

/-- The $j$-th equidistant interpolation node $z_{j+1}$ ($j \in \{0, \dots, p - 1\}$) along the
sector-boundary curve $\gamma_{A, B}$ at parameter $t_j = -1 + \frac{2 j}{p - 1}$. -/
noncomputable def sectorBoundaryNode (p : ℕ) (A B : ℝ) (j : Fin p) : ℂ :=
  sectorBoundaryParam A B (-1 + 2 * (j.1 : ℝ) / ((p : ℝ) - 1))

/-- Definitional unfolding of `LaplaceTransform.sectorBoundaryNode`. -/
lemma sectorBoundaryNode_def (p : ℕ) (A B : ℝ) (j : Fin p) :
    sectorBoundaryNode p A B j =
      sectorBoundaryParam A B (-1 + 2 * (j.1 : ℝ) / ((p : ℝ) - 1)) := rfl

/-- For $p \ge 2$, the initial interpolation node ($j = 0$) is $A - B\mathrm{i}$. -/
theorem sectorBoundaryNode_zero {p : ℕ} (hp : 2 ≤ p) (A B : ℝ) :
    sectorBoundaryNode p A B ⟨0, by omega⟩ = (A : ℂ) - (B : ℂ) * Complex.I := by
  simp [sectorBoundaryNode_def]

/-- For $p \ge 2$, the final interpolation node ($j = p - 1$) is $A + B\mathrm{i}$. -/
theorem sectorBoundaryNode_last {p : ℕ} (hp : 2 ≤ p) (A B : ℝ) :
    sectorBoundaryNode p A B ⟨p - 1, by omega⟩ = (A : ℂ) + (B : ℂ) * Complex.I := by
  rw [sectorBoundaryNode_def]
  have hp1 : (1 : ℕ) ≤ p := by omega
  have hne : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  rw [Nat.cast_sub hp1, Nat.cast_one, mul_div_cancel_right₀ 2 hne]
  norm_num

/-- For $p \ge 2$, every interpolation node `sectorBoundaryNode p A B j` lies on
`sectorBoundaryCurve A B`. -/
theorem sectorBoundaryNode_mem_sectorBoundaryCurve {p : ℕ} (hp : 2 ≤ p) (A B : ℝ) (j : Fin p) :
    sectorBoundaryNode p A B j ∈ sectorBoundaryCurve A B := by
  rw [← image_sectorBoundaryParam_Icc, sectorBoundaryNode_def]
  refine mem_image_of_mem _ ⟨?_, ?_⟩
  · have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hj_nn : (0 : ℝ) ≤ 2 * (j.1 : ℝ) / ((p : ℝ) - 1) := by positivity
    linarith
  · have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hj_le : (j.1 : ℝ) ≤ (p : ℝ) - 1 := by
      have : j.1 + 1 ≤ p := j.isLt
      have hcast : (j.1 : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
      linarith
    have hdiv : 2 * (j.1 : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hp_pos]
      linarith
    linarith

/-- When $A \ge 0$, every point on `sectorBoundaryCurve A B` lies in the closed right half-plane
$\mathrm{Re}(z) \ge 0$. -/
theorem sectorBoundaryCurve_re_nonneg {A B : ℝ} {z : ℂ} (hA : 0 ≤ A)
    (hz : z ∈ sectorBoundaryCurve A B) : 0 ≤ z.re := by
  rw [← image_sectorBoundaryParam_Icc] at hz
  rcases hz with ⟨t, _, rfl⟩
  rw [sectorBoundaryParam_re]
  exact mul_nonneg (abs_nonneg t) hA

/-- When $A \ge 0$, every node `sectorBoundaryNode p A B j` lies in the closed right half-plane
$\mathrm{Re}(z) \ge 0$. -/
theorem sectorBoundaryNode_re_nonneg {p : ℕ} {A B : ℝ} (hA : 0 ≤ A) (j : Fin p) :
    0 ≤ (sectorBoundaryNode p A B j).re := by
  rw [sectorBoundaryNode_def, sectorBoundaryParam_re]
  exact mul_nonneg (abs_nonneg _) hA

/-- When $p$ is even and $A > 0$, every node `sectorBoundaryNode p A B j` lies strictly inside the
open right half-plane $\mathrm{Re}(z) > 0$. -/
theorem sectorBoundaryNode_re_pos_of_even {p : ℕ} {A B : ℝ} (heven : Even p) (hA : 0 < A)
    (j : Fin p) : 0 < (sectorBoundaryNode p A B j).re := by
  rw [sectorBoundaryNode_def, sectorBoundaryParam_re]
  refine mul_pos (abs_pos.mpr ?_) hA
  intro hzero
  have hp2 : 2 ≤ p := by
    rcases heven with ⟨k, rfl⟩
    have := j.isLt
    omega
  have hp_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have heq : 2 * (j.1 : ℝ) = (p : ℝ) - 1 := by
    have h1 : 2 * (j.1 : ℝ) / ((p : ℝ) - 1) = 1 := by linarith
    linarith [(div_eq_iff hp_ne).mp h1]
  have hnat : 2 * j.1 + 1 = p := by
    have hcast : ((2 * j.1 + 1 : ℕ) : ℝ) = (p : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_injective hcast
  rcases heven with ⟨k, hk⟩
  omega

/-- When $p = 2 m + 1$ is odd with $m \ge 1$ (so $p \ge 3$), the middle node at index $m$ equals
the origin $0$. -/
theorem sectorBoundaryNode_odd_mid {m : ℕ} (hm : 1 ≤ m) (A B : ℝ) :
    sectorBoundaryNode (2 * m + 1) A B ⟨m, by omega⟩ = 0 := by
  rw [sectorBoundaryNode_def]
  have hm_ne : (m : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hparam : -1 + 2 * (m : ℝ) / (((2 * m + 1 : ℕ) : ℝ) - 1) = 0 := by
    push_cast
    rw [add_sub_cancel_right, mul_div_mul_left (m : ℝ) (m : ℝ) two_ne_zero, div_self hm_ne]
    norm_num
  rw [hparam, sectorBoundaryParam_zero]

/-- For $B > 0$, the imaginary parts of `sectorBoundaryNode p A B` are strictly increasing with the
index $j \in \mathrm{Fin}\,p$. -/
theorem strictMono_im_sectorBoundaryNode {p : ℕ} {A B : ℝ} (hB : 0 < B) :
    StrictMono (fun j : Fin p ↦ (sectorBoundaryNode p A B j).im) := by
  intro i j hij
  have hp2 : 2 ≤ p := by
    have := j.isLt
    have : i.1 < j.1 := hij
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hij_cast : (i.1 : ℝ) < (j.1 : ℝ) := by exact_mod_cast hij
  simp only [sectorBoundaryNode_def, sectorBoundaryParam_im]
  refine mul_lt_mul_of_pos_right ?_ hB
  have hdiv : 2 * (i.1 : ℝ) / ((p : ℝ) - 1) < 2 * (j.1 : ℝ) / ((p : ℝ) - 1) :=
    div_lt_div_of_pos_right (by linarith) hp_pos
  linarith

/-- For $B > 0$, the node map `sectorBoundaryNode p A B : Fin p → ℂ` is injective (all $p$
interpolation points are pairwise distinct). -/
theorem injective_sectorBoundaryNode {p : ℕ} {A B : ℝ} (hB : 0 < B) :
    Function.Injective (sectorBoundaryNode p A B) := by
  intro i j hij
  exact (strictMono_im_sectorBoundaryNode (p := p) (A := A) hB).injective
    (congr_arg Complex.im hij)

/-- Conjugate symmetry $z_{p + 1 - j} = \overline{z}_j$ for $p \ge 2$: reversing the index via
`Fin.rev` conjugates `sectorBoundaryNode p A B j`. -/
theorem sectorBoundaryNode_rev {p : ℕ} (hp : 2 ≤ p) (A B : ℝ) (j : Fin p) :
    sectorBoundaryNode p A B (Fin.rev j) = star (sectorBoundaryNode p A B j) := by
  rw [sectorBoundaryNode_def, sectorBoundaryNode_def, ← sectorBoundaryParam_neg]
  congr 1
  have hp1 : 1 ≤ p := by omega
  have hj_le : j.1 ≤ p - 1 := by
    have := j.isLt
    omega
  have hp_ne : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  rw [Fin.val_rev, show p - (j.1 + 1) = p - 1 - j.1 by omega, Nat.cast_sub hj_le,
    Nat.cast_sub hp1, Nat.cast_one]
  field_simp [hp_ne]
  ring

private lemma norm_sectorBoundaryParam_sub_of_nonpos (A B : ℝ) {s t : ℝ} (hst : s ≤ t)
    (ht : t ≤ 0) :
    ‖sectorBoundaryParam A B t - sectorBoundaryParam A B s‖ =
      (t - s) * Real.sqrt (A ^ 2 + B ^ 2) := by
  have hs : s ≤ 0 := hst.trans ht
  have hdiff : sectorBoundaryParam A B t - sectorBoundaryParam A B s =
      ((-(t - s) : ℝ) : ℂ) * ((A : ℂ) - (B : ℂ) * Complex.I) := by
    rw [sectorBoundaryParam_def, sectorBoundaryParam_def, abs_of_nonpos ht, abs_of_nonpos hs]
    push_cast
    ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (sub_nonneg.mpr hst)]
  congr 1
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, zero_sub, Complex.mul_im,
    add_zero]
  congr 1
  ring

private lemma norm_sectorBoundaryParam_sub_of_nonneg (A B : ℝ) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) :
    ‖sectorBoundaryParam A B t - sectorBoundaryParam A B s‖ =
      (t - s) * Real.sqrt (A ^ 2 + B ^ 2) := by
  have ht : 0 ≤ t := hs.trans hst
  have hdiff : sectorBoundaryParam A B t - sectorBoundaryParam A B s =
      ((t - s : ℝ) : ℂ) * ((A : ℂ) + (B : ℂ) * Complex.I) := by
    rw [sectorBoundaryParam_def, sectorBoundaryParam_def, abs_of_nonneg ht, abs_of_nonneg hs]
    push_cast
    ring
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)]
  congr 1
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, zero_add,
    Complex.mul_im]
  congr 1
  ring

private lemma eVariationOn_sectorBoundaryParam_Icc_nonpos (A B : ℝ) {a b : ℝ} (hab : a ≤ b)
    (hb : b ≤ 0) :
    eVariationOn (sectorBoundaryParam A B) (Icc a b) =
      ENNReal.ofReal ((b - a) * Real.sqrt (A ^ 2 + B ^ 2)) := by
  let L : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
  apply le_antisymm
  · refine iSup_le ?_
    rintro ⟨n, u, hu, humem⟩
    have hstep : ∀ i : ℕ, edist (sectorBoundaryParam A B (u (i + 1)))
        (sectorBoundaryParam A B (u i)) = ENNReal.ofReal ((u (i + 1) - u i) * L) := fun i ↦ by
      rw [edist_dist, dist_eq_norm, norm_sectorBoundaryParam_sub_of_nonpos A B
        (hu (Nat.le_succ i)) (((humem (i + 1)).2).trans hb)]
    simp_rw [hstep]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i))) (Real.sqrt_nonneg _)]
    rw [← Finset.sum_mul, Finset.sum_range_sub]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    linarith [(humem 0).1, (humem n).2]
  · have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
    calc ENNReal.ofReal ((b - a) * L)
      _ = edist (sectorBoundaryParam A B b) (sectorBoundaryParam A B a) := by
        rw [edist_dist, dist_eq_norm, norm_sectorBoundaryParam_sub_of_nonpos A B hab hb]
      _ ≤ eVariationOn (sectorBoundaryParam A B) (Icc a b) :=
        eVariationOn.edist_le (sectorBoundaryParam A B) hb_mem ha_mem

private lemma eVariationOn_sectorBoundaryParam_Icc_nonneg (A B : ℝ) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    eVariationOn (sectorBoundaryParam A B) (Icc a b) =
      ENNReal.ofReal ((b - a) * Real.sqrt (A ^ 2 + B ^ 2)) := by
  let L : ℝ := Real.sqrt (A ^ 2 + B ^ 2)
  apply le_antisymm
  · refine iSup_le ?_
    rintro ⟨n, u, hu, humem⟩
    have hstep : ∀ i : ℕ, edist (sectorBoundaryParam A B (u (i + 1)))
        (sectorBoundaryParam A B (u i)) = ENNReal.ofReal ((u (i + 1) - u i) * L) := fun i ↦ by
      rw [edist_dist, dist_eq_norm,
        norm_sectorBoundaryParam_sub_of_nonneg A B (ha.trans (humem i).1) (hu (Nat.le_succ i))]
    simp_rw [hstep]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i))) (Real.sqrt_nonneg _)]
    rw [← Finset.sum_mul, Finset.sum_range_sub]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    linarith [(humem 0).1, (humem n).2]
  · have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
    calc ENNReal.ofReal ((b - a) * L)
      _ = edist (sectorBoundaryParam A B b) (sectorBoundaryParam A B a) := by
        rw [edist_dist, dist_eq_norm, norm_sectorBoundaryParam_sub_of_nonneg A B ha hab]
      _ ≤ eVariationOn (sectorBoundaryParam A B) (Icc a b) :=
        eVariationOn.edist_le (sectorBoundaryParam A B) hb_mem ha_mem

/-- Exact arc length (total variation) of `sectorBoundaryParam A B` on any parameter interval
$[a, b]$ ($a \le b$): $(b - a)\sqrt{A^2 + B^2}$. -/
theorem eVariationOn_sectorBoundaryParam_Icc (A B : ℝ) {a b : ℝ} (hab : a ≤ b) :
    eVariationOn (sectorBoundaryParam A B) (Icc a b) =
      ENNReal.ofReal ((b - a) * Real.sqrt (A ^ 2 + B ^ 2)) := by
  rcases le_total b 0 with hb0 | hb0
  · exact eVariationOn_sectorBoundaryParam_Icc_nonpos A B hab hb0
  · rcases le_total 0 a with ha0 | ha0
    · exact eVariationOn_sectorBoundaryParam_Icc_nonneg A B ha0 hab
    · have hsplit := eVariationOn.Icc_add_Icc (sectorBoundaryParam A B) (s := univ) ha0 hb0
        (mem_univ 0)
      simp only [univ_inter] at hsplit
      rw [← hsplit, eVariationOn_sectorBoundaryParam_Icc_nonpos A B ha0 le_rfl,
        eVariationOn_sectorBoundaryParam_Icc_nonneg A B le_rfl hb0,
        ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ha0) (Real.sqrt_nonneg _))
          (mul_nonneg (sub_nonneg.mpr hb0) (Real.sqrt_nonneg _))]
      congr 1
      ring

/-- Total arc length of $\gamma_{A, B}$ (`sectorBoundaryParam A B` over $[-1, 1]$) is
$2\sqrt{A^2 + B^2}$. -/
theorem eVariationOn_sectorBoundaryParam_unit (A B : ℝ) :
    eVariationOn (sectorBoundaryParam A B) (Icc (-1 : ℝ) 1) =
      ENNReal.ofReal (2 * Real.sqrt (A ^ 2 + B ^ 2)) := by
  rw [eVariationOn_sectorBoundaryParam_Icc A B (by norm_num)]
  norm_num

/-- Equidistant arc-length property along $\gamma_{A, B}$: for every consecutive pair of node
parameters $t_j$ and $t_{j+1}$ ($j + 1 < p$), the curve arc length on $[t_j, t_{j+1}]$ equals the
constant step $\frac{2\sqrt{A^2 + B^2}}{p - 1}$, independent of $j$. -/
theorem eVariationOn_sectorBoundaryParam_step {p : ℕ} (A B : ℝ) {j : ℕ} (hj : j + 1 < p) :
    eVariationOn (sectorBoundaryParam A B)
      (Icc (-1 + 2 * (j : ℝ) / ((p : ℝ) - 1)) (-1 + 2 * ((j + 1 : ℕ) : ℝ) / ((p : ℝ) - 1))) =
      ENNReal.ofReal (2 * Real.sqrt (A ^ 2 + B ^ 2) / ((p : ℝ) - 1)) := by
  have hp2 : 2 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hle : -1 + 2 * (j : ℝ) / ((p : ℝ) - 1) ≤ -1 + 2 * ((j + 1 : ℕ) : ℝ) / ((p : ℝ) - 1) := by
    have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
    have hdiv : 2 * (j : ℝ) / ((p : ℝ) - 1) ≤ 2 * ((j + 1 : ℕ) : ℝ) / ((p : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) hp_pos.le
    linarith
  rw [eVariationOn_sectorBoundaryParam_Icc A B hle]
  congr 1
  push_cast
  field_simp [hp_pos.ne']
  ring

/-- Euclidean chord step along the lower segment $[A - B\mathrm{i}, 0]$: whenever $2(j + 1) \le p -
1$ ($j + 1 < p$), consecutive nodes lie on $[A - B\mathrm{i}, 0]$ at Euclidean distance
$\frac{2\sqrt{A^2 + B^2}}{p - 1}$. -/
theorem dist_sectorBoundaryNode_succ_of_le {p : ℕ} (A B : ℝ) {j : ℕ} (hj : j + 1 < p)
    (hlow : 2 * (j + 1) ≤ p - 1) :
    dist (sectorBoundaryNode p A B ⟨j + 1, hj⟩)
      (sectorBoundaryNode p A B ⟨j, Nat.lt_of_succ_lt hj⟩) =
      2 * Real.sqrt (A ^ 2 + B ^ 2) / ((p : ℝ) - 1) := by
  have hp2 : 2 ≤ p := by omega
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have ht0 : -1 + 2 * ((j + 1 : ℕ) : ℝ) / ((p : ℝ) - 1) ≤ 0 := by
    have hcast : 2 * ((j + 1 : ℕ) : ℝ) ≤ (p : ℝ) - 1 := by
      have h := (Nat.cast_le (α := ℝ)).mpr hlow
      rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp1, Nat.cast_one] at h
    have hdiv : 2 * ((j + 1 : ℕ) : ℝ) / ((p : ℝ) - 1) ≤ 1 := (div_le_one hp_pos).mpr hcast
    linarith
  have hst : -1 + 2 * (j : ℝ) / ((p : ℝ) - 1) ≤ -1 + 2 * ((j + 1 : ℕ) : ℝ) / ((p : ℝ) - 1) := by
    have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
    have hdiv : 2 * (j : ℝ) / ((p : ℝ) - 1) ≤ 2 * ((j + 1 : ℕ) : ℝ) / ((p : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) hp_pos.le
    linarith
  rw [dist_eq_norm, sectorBoundaryNode_def, sectorBoundaryNode_def,
    norm_sectorBoundaryParam_sub_of_nonpos A B hst ht0]
  push_cast
  field_simp [hp_pos.ne']
  ring

/-- Euclidean chord step along the upper segment $[0, A + B\mathrm{i}]$: whenever $p - 1 \le 2 j$
($j + 1 < p$), consecutive nodes lie on $[0, A + B\mathrm{i}]$ at Euclidean distance
$\frac{2\sqrt{A^2 + B^2}}{p - 1}$. -/
theorem dist_sectorBoundaryNode_succ_of_ge {p : ℕ} (A B : ℝ) {j : ℕ} (hj : j + 1 < p)
    (hupp : p - 1 ≤ 2 * j) :
    dist (sectorBoundaryNode p A B ⟨j + 1, hj⟩)
      (sectorBoundaryNode p A B ⟨j, Nat.lt_of_succ_lt hj⟩) =
      2 * Real.sqrt (A ^ 2 + B ^ 2) / ((p : ℝ) - 1) := by
  have hp2 : 2 ≤ p := by omega
  have hp1 : 1 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    linarith
  have hs0 : 0 ≤ -1 + 2 * (j : ℝ) / ((p : ℝ) - 1) := by
    have hcast : (p : ℝ) - 1 ≤ 2 * (j : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hupp
      rwa [Nat.cast_sub hp1, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at h
    have hdiv : 1 ≤ 2 * (j : ℝ) / ((p : ℝ) - 1) := (one_le_div hp_pos).mpr hcast
    linarith
  have hst : -1 + 2 * (j : ℝ) / ((p : ℝ) - 1) ≤ -1 + 2 * ((j + 1 : ℕ) : ℝ) / ((p : ℝ) - 1) := by
    have : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
    have hdiv : 2 * (j : ℝ) / ((p : ℝ) - 1) ≤ 2 * ((j + 1 : ℕ) : ℝ) / ((p : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) hp_pos.le
    linarith
  rw [dist_eq_norm, sectorBoundaryNode_def, sectorBoundaryNode_def,
    norm_sectorBoundaryParam_sub_of_nonneg A B hs0 hst]
  push_cast
  field_simp [hp_pos.ne']
  ring

end SectorBoundary

/-! ### 5. Exponentially Shifted Laplace Transforms and Complete Monotonicity -/

section Extensions

/-- If $\tilde{f}(x) = f(x) \mathrm{e}^{-c x}$ is integrable on $(0, \infty)$, then the Laplace
integrand of $f$ is integrable on $(0, \infty)$ throughout the shifted half-plane
$\mathrm{Re}(z) \ge c$. -/
theorem integrableOn_ofReal_mul_cexp_Ioi_of_re_ge {f : ℝ → ℝ} {c : ℝ} {z : ℂ}
    (hf : IntegrableOn (fun x : ℝ ↦ f x * Real.exp (-c * x)) (Ioi 0) volume) (hz : c ≤ z.re) :
    IntegrableOn (fun x : ℝ ↦ (f x : ℂ) * Complex.exp (-z * (x : ℂ))) (Ioi 0) volume := by
  have hz' : 0 ≤ (z - (c : ℂ)).re := by
    simp only [Complex.sub_re, Complex.ofReal_re]
    linarith
  have hint := integrableOn_ofReal_mul_cexp_Ioi_of_re_nonneg hf hz'
  refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Complex frequency-shift identity: multiplying $f$ by $\mathrm{e}^{-w x}$ shifts its unilateral
Laplace transform from $z - w$ to $z$. -/
theorem complexLaplace_mul_cexp_neg (f : ℝ → ℂ) (w z : ℂ) :
    complexLaplace (fun x ↦ f x * Complex.exp (-w * (x : ℂ))) (z - w) = complexLaplace f z := by
  rw [complexLaplace_def, complexLaplace_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [← mul_assoc, mul_right_comm _ (f x), ← Complex.exp_add]
  congr 2
  ring

/-- Real exponential-damping identity: the unilateral Laplace transform of
$\tilde{f}(x) = f(x) \mathrm{e}^{-c x}$ at $z - c$ equals the Laplace transform of $f$ at $z$. -/
theorem realLaplace_mul_exp_neg (f : ℝ → ℝ) (c : ℝ) (z : ℂ) :
    realLaplace (fun x ↦ f x * Real.exp (-c * x)) (z - (c : ℂ)) = realLaplace f z := by
  rw [realLaplace_def, realLaplace_def, ← complexLaplace_mul_cexp_neg (fun x ↦ (f x : ℂ)) (c : ℂ) z]
  congr 1
  ext x
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  rfl

/-- Multiplying an exponential sum `expSum cVec tildeLam` by $\mathrm{e}^{c x}$ produces the
exponential sum with shifted exponents $j \mapsto \tilde{\lambda}_j - c$. -/
theorem cexp_mul_expSum {M : ℕ} (c : ℝ) (cVec tildeLam : Fin M → ℂ) (x : ℝ) :
    Complex.exp ((c : ℂ) * (x : ℂ)) * expSum cVec tildeLam x =
      expSum cVec (fun j ↦ tildeLam j - (c : ℂ)) x := by
  rw [expSum_def, expSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

/-- Shifted partial-fraction Laplace identity on $\mathrm{Re}(z) > c$: if every active exponent of
`expSum cVec tildeLam` satisfies $\mathrm{Re}(\tilde{\lambda}_j) \ge 0$, then the Laplace transform
of $x \mapsto \mathrm{e}^{c x} \phi(x)$ at $z$ is
$\sum_{j=1}^M c_j / (z - c + \tilde{\lambda}_j)$. -/
theorem complexLaplace_cexp_mul_expSum {M : ℕ} {c : ℝ} {cVec tildeLam : Fin M → ℂ} {z : ℂ}
    (hlam : ∀ j, cVec j ≠ 0 → 0 ≤ (tildeLam j).re) (hz : c < z.re) :
    complexLaplace (fun x ↦ Complex.exp ((c : ℂ) * (x : ℂ)) * expSum cVec tildeLam x) z =
      ∑ j : Fin M, cVec j / (z - (c : ℂ) + tildeLam j) := by
  have heq : (fun x : ℝ ↦ Complex.exp ((c : ℂ) * (x : ℂ)) * expSum cVec tildeLam x) =
      expSum cVec (fun j ↦ tildeLam j - (c : ℂ)) :=
    funext (cexp_mul_expSum c cVec tildeLam)
  have hz' : ∀ j, cVec j ≠ 0 → 0 < (z + (tildeLam j - (c : ℂ))).re := fun j hj ↦ by
    have := hlam j hj
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    linarith
  rw [heq, complexLaplace_expSum hz']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  ring

private lemma hasDerivAt_inv_one_add_pow (n : ℕ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ) * (1 + x)⁻¹ ^ (n + 1))
      ((-1 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ) * (1 + t)⁻¹ ^ (n + 2)) t := by
  have hpos : 1 + t ≠ 0 := by linarith
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := by
    simpa using (hasDerivAt_id t).const_add 1
  have hinv : HasDerivAt (fun x : ℝ ↦ (1 + x)⁻¹) (-((1 + t)⁻¹ ^ 2)) t := by
    convert h1.inv hpos using 1
    rw [neg_div, one_div, inv_pow]
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 + x)⁻¹ ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (1 + t)⁻¹ ^ n * -((1 + t)⁻¹ ^ 2)) t :=
    hinv.pow (n + 1)
  convert hpow.const_mul ((-1 : ℝ) ^ n * (n.factorial : ℝ)) using 1
  rw [Nat.factorial_succ, Nat.cast_mul]
  ring

/-- Explicit formula for the $n$-th iterated derivative of $x \mapsto (1 + x)^{-1}$ on
$(-1, \infty)$: $(-1)^n n!\,(1 + x)^{-(n + 1)}$. -/
theorem iteratedDeriv_inv_one_add (n : ℕ) {t : ℝ} (ht : -1 < t) :
    iteratedDeriv n (fun x : ℝ ↦ (1 + x)⁻¹) t =
      (-1 : ℝ) ^ n * (n.factorial : ℝ) * (1 + t)⁻¹ ^ (n + 1) := by
  have h_open : ∀ k : ℕ, ∀ s : ℝ, -1 < s →
      iteratedDeriv k (fun x : ℝ ↦ (1 + x)⁻¹) s =
        (-1 : ℝ) ^ k * (k.factorial : ℝ) * (1 + s)⁻¹ ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro s _
        simp
    | succ k ih =>
        intro s hs
        rw [iteratedDeriv_succ]
        have hev : iteratedDeriv k (fun x : ℝ ↦ (1 + x)⁻¹) =ᶠ[𝓝 s]
            fun x : ℝ ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ) * (1 + x)⁻¹ ^ (k + 1) := by
          filter_upwards [isOpen_Ioi.mem_nhds hs] with x hx
          exact ih x hx
        rw [hev.deriv_eq, (hasDerivAt_inv_one_add_pow k hs).deriv]
  exact h_open n t ht

/-- The function $x \mapsto (1 + x)^{-1}$ is completely monotone on $[0, \infty)$
(`TauCeti.IsCompletelyMonotone`). -/
theorem isCompletelyMonotone_inv_one_add :
    TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ (1 + x)⁻¹) := by
  rw [TauCeti.isCompletelyMonotone_iff]
  have hcontAt : ∀ t : ℝ, 0 ≤ t → ContDiffAt ℝ ∞ (fun x : ℝ ↦ (1 + x)⁻¹) t := fun t ht ↦ by
    have hne : (1 : ℝ) + t ≠ 0 := by linarith
    exact (contDiffAt_const.add contDiffAt_id).inv hne
  refine ⟨fun t ht ↦ (hcontAt t (mem_Ici.mp ht)).contDiffWithinAt, fun n t ht ↦ ?_⟩
  have hcd_n : ContDiffAt ℝ (n : WithTop ℕ∞) (fun x : ℝ ↦ (1 + x)⁻¹) t :=
    (hcontAt t ht).of_le (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcd_n (mem_Ici.mpr ht),
    iteratedDeriv_inv_one_add n (by linarith)]
  have hsign : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (n.factorial : ℝ) * (1 + t)⁻¹ ^ (n + 1)) =
      (n.factorial : ℝ) * (1 + t)⁻¹ ^ (n + 1) := by
    rw [← mul_assoc, ← mul_assoc, ← mul_pow]
    norm_num
  rw [hsign]
  have hpos : 0 ≤ (1 + t)⁻¹ := inv_nonneg.mpr (by linarith)
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hpos _)

/-- The profile $x \mapsto (1 + x)^{-1}$ is not integrable on $(0, \infty)$ with respect to
Lebesgue measure. -/
theorem not_integrableOn_inv_one_add_Ioi :
    ¬ IntegrableOn (fun x : ℝ ↦ (1 + x)⁻¹) (Ioi 0) volume := by
  intro hint
  have hmp : MeasurePreserving (fun x : ℝ ↦ x - 1) volume volume :=
    measurePreserving_sub_right volume 1
  have hpre : (fun x : ℝ ↦ x - 1) ⁻¹' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
    ext x
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro hx <;> linarith
  have hint1 : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioi 1) volume := by
    have hemb := (MeasurableEquiv.subRight (1 : ℝ)).measurableEmbedding
    have hcomp := (hmp.integrableOn_comp_preimage hemb).mpr hint
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [Function.comp_apply]
    congr 1
    ring
  have hrpow : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioi 1) volume := by
    refine hint1.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    rw [Real.rpow_neg_one]
  rw [integrableOn_Ioi_rpow_iff zero_lt_one] at hrpow
  linarith

/-- For every $z \in \mathbb{C}$ in the open right half-plane $\mathrm{Re}(z) > 0$, the Laplace
integrand $x \mapsto (1 + x)^{-1} \mathrm{e}^{-z x}$ is Bochner integrable on $(0, \infty)$. -/
theorem integrableOn_inv_one_add_mul_cexp_Ioi {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ ↦ (((1 + x)⁻¹ : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ)))
      (Ioi 0) volume := by
  have hre : (-z).re < 0 := by rw [Complex.neg_re]; linarith
  have hmaj : IntegrableOn (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))) (Ioi 0) volume :=
    integrableOn_exp_mul_complex_Ioi hre 0
  have hcont : ContinuousOn
      (fun x : ℝ ↦ (((1 + x)⁻¹ : ℝ) : ℂ) * Complex.exp (-z * (x : ℂ))) (Ioi 0) := by
    refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    exact (Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ ↦ 1 + x)).inv₀
      fun x hx ↦ by linarith [mem_Ioi.mp hx]
  refine hmaj.integrable.mono (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := mem_Ioi.mp hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
  have hle1 : (1 + x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact mul_le_of_le_one_left (norm_nonneg _) hle1

/-- When $p$ is even and $A > 0$, the Laplace integral of $(1 + x)^{-1}$ converges absolutely at
every sector-boundary interpolation node `sectorBoundaryNode p A B j`. -/
theorem integrableOn_inv_one_add_mul_cexp_sectorBoundaryNode_of_even {p : ℕ} {A B : ℝ}
    (heven : Even p) (hA : 0 < A) (j : Fin p) :
    IntegrableOn
      (fun x : ℝ ↦ (((1 + x)⁻¹ : ℝ) : ℂ) *
        Complex.exp (-sectorBoundaryNode p A B j * (x : ℂ))) (Ioi 0) volume :=
  integrableOn_inv_one_add_mul_cexp_Ioi (sectorBoundaryNode_re_pos_of_even heven hA j)

/-- Every real exponential sum $\sum_{j=1}^M c_j \mathrm{e}^{-\lambda_j x}$ with nonnegative
weights $c_j \ge 0$ and nonnegative rates $\lambda_j \ge 0$ is completely monotone on $[0, \infty)$
(`TauCeti.IsCompletelyMonotone`). -/
theorem isCompletelyMonotone_real_expSum {M : ℕ} {c lam : Fin M → ℝ}
    (hc : ∀ j, 0 ≤ c j) (hlam : ∀ j, 0 ≤ lam j) :
    TauCeti.IsCompletelyMonotone (fun x : ℝ ↦ ∑ j : Fin M, c j * Real.exp (-lam j * x)) := by
  refine TauCeti.IsCompletelyMonotone.sum fun j _ ↦ ?_
  have hexp := (TauCeti.isCompletelyMonotone_exp_neg_mul (hlam j)).smul (hc j)
  exact hexp.congr fun x _ ↦ by simp [Pi.smul_apply, smul_eq_mul]

/-- Coercion bridge identifying a real exponential sum $\sum_{j=1}^M c_j \mathrm{e}^{-\lambda_j x}$
with `LaplaceTransform.expSum` applied to the coerced complex parameters. -/
theorem ofReal_sum_mul_exp_eq_expSum {M : ℕ} (c lam : Fin M → ℝ) (x : ℝ) :
    ((∑ j : Fin M, c j * Real.exp (-lam j * x) : ℝ) : ℂ) =
      expSum (fun j ↦ (c j : ℂ)) (fun j ↦ (lam j : ℂ)) x := by
  rw [expSum_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  push_cast
  rfl

end Extensions

end LaplaceTransform

end Papers.arxiv_2508_19095
