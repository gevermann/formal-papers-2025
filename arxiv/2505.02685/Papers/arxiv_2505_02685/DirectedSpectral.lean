module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yumou Fei and Renato Ferreira Pinto Jr., "On the Spectral Expansion of Monotone Subsets of the
Hypercube", arXiv:2505.02685v2 (submitted 2026-07-03, updated 2026-07-07),
https://arxiv.org/abs/2505.02685. Original paper copyright (c) 2025-2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2505_02685.Defs
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spectral Theory and Heat Flow for Directed Weighted Graphs

Nonlinear spectral theory and gradient heat flow on finite directed weighted graphs $G = (V, w)$
over the uniform expectation Hilbert space $L^2(V)$, establishing convergence of the directed heat
semigroup to a monotone equilibrium, positivity and variational tightness of the dynamical spectral
gap, the directed Poincaré inequality, and the reverse directed Poincaré inequality.

## Main declarations

- **Directed Laplacian & Lipschitz**: `dirLaplacian`, `dirLaplacian_apply`, `IsGraphMonotone`,
  `stdLaplacian`, `dirLaplacian_eq_half_stdLaplacian_of_symm`, `antimonotoneSymmWeight`,
  `dirLaplacian_eq_stdLaplacian_antimonotone`, `dirLaplacianLipConst`, `lipschitzWith_dirLaplacian`.
- **Energy, convexity, gradient & decay integral**: `dirEnergy`, `dirEnergy_eq_half_expect`,
  `dirEnergy_nonneg`, `dirEnergy_eq_zero_iff_isGraphMonotone`, `partialUniformDeriv`,
  `contDiff_one_and_gradient_of_continuous_partialUniformDeriv`, `contDiff_one_dirEnergy`,
  `convexOn_dirEnergy`, `hasGradientAt_dirEnergy`, `dirLaplacian_eq_neg_half_gradient_dirEnergy`,
  `intervalIntegrable_sqrt_neg_deriv`, `integral_sqrt_neg_deriv_le`.
- **Heat flow, dynamical spectral gap & Poincaré**: `dirHeatFlow`, `dirHeatFlow_zero`,
  `dirHeatFlow_add`, `continuous_dirHeatFlow`, `tendsto_dirHeatFlow_nhds_zero`,
  `hasDerivAt_dirHeatFlow`, `eq_dirHeatFlow_of_hasDerivAt`,
  `dirLaplacian_eq_zero_of_isGraphMonotone`, `dirHeatFlow_eq_self_of_isGraphMonotone`,
  `hasDerivAt_dirHeatFlow_eq_neg_half_gradient`, `dynSpectralGap`, `dynSpectralGap_pos`,
  `dynSpectralGap_lt_top_iff`, `hasDerivAt_dirEnergy_dirHeatFlow`,
  `hasDerivAt_dirEnergy_dirHeatFlow_laplacian`, `deriv_dirEnergy_dirHeatFlow_le`,
  `dirEnergy_dirHeatFlow_le_exp_mul`, `le_dynSpectralGap_iff`,
  `deriv_dirEnergy_dirHeatFlow_le_toReal`, `monotoneEquilibrium`, `tendsto_dirHeatFlow_atTop`,
  `isGraphMonotone_monotoneEquilibrium`, `existsUnique_monotone_tendsto_dirHeatFlow`,
  `ofReal_norm_sub_monotoneEquilibrium_sq_le`, `norm_sub_monotoneEquilibrium_sq_le_inv_toReal`,
  `norm_sub_monotoneEquilibrium_sq_le`, `maxTotalWeightedDeg`,
  `dirEnergy_le_maxTotalWeightedDeg_mul_norm_sub_sq`,
  `inv_maxTotalWeightedDeg_mul_dirEnergy_le_norm_sub_sq`.

## Source correspondence

`main.tex`: Section 4 (`\label{sec:spectral-directed}`:
`\label{subsection:laplacian}`, `\label{def:laplacian-general}`,
`\label{obs:standard-laplacian}`, `\label{lemma:laplacian-lipschitz}`,
`\label{subsec:energy-functional}`, `\label{prop:energy-violations}`, `\label{lemma:frechet}`,
`\label{lemma:energy-c1}`, `\label{lem:gradient}`, `\label{subsection:heat-flow}`,
`\label{obs:stationary}`, `\label{prop:gradient-system}`, `\label{cor:convergence}`,
`\label{subsection:spectral-gap}`, `\label{def:directed-spectral-gap}`,
`\label{prop:rate-of-change-energy}`, `\label{prop:exponential-decay}`,
`\label{thm:directed-poincare-spectral}`), Section 6.1
(`\label{subsec:reverse-directed-Poincare}`), and Appendix A (`\label{appendix:lemmas}`,
`\label{lemma:exponential-decay-integral-sqrt}`).
-/

@[expose] public section

namespace Papers.arxiv_2505_02685

open Filter
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 4.1: Directed Laplacian, Monotonicity, Standard Comparison, and Lipschitz Bound -/

section LaplacianDefs
variable {V : Type*}

/-- Monotonicity $f(u) \le f(v)$ along all positive-weight directed edges $w(u, v) > 0$. -/
def IsGraphMonotone (w : V → V → ℝ) (f : UniformL2 V) : Prop :=
  ∀ u v : V, 0 < w u v → f u ≤ f v
theorem isGraphMonotone_def (w : V → V → ℝ) (f : UniformL2 V) :
    IsGraphMonotone w f = ∀ u v : V, 0 < w u v → f u ≤ f v := rfl
@[simp, grind =] theorem isGraphMonotone_iff {w : V → V → ℝ} {f : UniformL2 V} :
    IsGraphMonotone w f ↔ ∀ u v : V, 0 < w u v → f u ≤ f v := Iff.rfl

/-- Any graph-monotone function is nondecreasing along directed paths of positive-weight edges. -/
theorem isGraphMonotone_le_of_reflTransGen {w : V → V → ℝ} {g : UniformL2 V}
    (hg : IsGraphMonotone w g) {u v : V} (h : Relation.ReflTransGen (fun x y ↦ 0 < w x y) u v) :
    g u ≤ g v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans (hg _ _ hstep)

/-- Symmetrized $f$-antimonotone edge weight retaining edges $(u, v)$ with $f(u) > f(v)$. -/
noncomputable def antimonotoneSymmWeight (w : V → V → ℝ) (f : UniformL2 V) (u v : V) : ℝ :=
  (1 / 2 : ℝ) * ((if f v < f u then w u v else 0) + (if f u < f v then w v u else 0))
theorem antimonotoneSymmWeight_def (w : V → V → ℝ) (f : UniformL2 V) (u v : V) :
    antimonotoneSymmWeight w f u v =
      (1 / 2 : ℝ) * ((if f v < f u then w u v else 0) + (if f u < f v then w v u else 0)) := rfl
end LaplacianDefs

section LaplacianFintype
variable {V : Type*} [Fintype V]

/-- Directed Laplacian
$\mathcal{L}^-_w f = \frac{1}{2} \sum_{u, v} w(u, v)(f(u) - f(v))^+(e_v - e_u)$ on `UniformL2 V`. -/
noncomputable def dirLaplacian (w : V → V → ℝ) (f : UniformL2 V) : UniformL2 V :=
  (1 / 2 : ℝ) • ∑ u : V, ∑ v : V, (w u v * max (f u - f v) 0) • (uniformBasis v - uniformBasis u)
theorem dirLaplacian_def (w : V → V → ℝ) (f : UniformL2 V) :
    dirLaplacian w f = (1 / 2 : ℝ) • ∑ u : V, ∑ v : V,
      (w u v * max (f u - f v) 0) • (uniformBasis v - uniformBasis u) := rfl

/-- Pointwise evaluation of the directed Laplacian at a vertex $u \in V$. -/
@[simp, grind =] theorem dirLaplacian_apply (w : V → V → ℝ) (f : UniformL2 V) (u : V) :
    dirLaplacian w f u =
      (1 / 2 : ℝ) * ∑ v : V, (-w u v * max (f u - f v) 0 + w v u * max (f v - f u) 0) := by
  classical
  rw [dirLaplacian_def, UniformL2.smul_apply, UniformL2.sum_apply]; congr 1
  simp only [UniformL2.sum_apply, UniformL2.smul_apply, UniformL2.sub_apply, uniformBasis_def,
    UniformL2.ofFn_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  have h1 : (∑ x : V, ∑ y : V, if y = u then w x y * max (f x - f y) 0 else 0) =
      ∑ v : V, w v u * max (f v - f u) 0 := Finset.sum_congr rfl fun v _ ↦ by simp
  have h2 : (∑ x : V, ∑ y : V, if x = u then w x y * max (f x - f y) 0 else 0) =
      ∑ v : V, w u v * max (f u - f v) 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ by simp
  rw [h1, h2, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- Standard unnormalized linear Laplacian $(\mathcal{L}_w f)(u) = \sum_v w(u, v)(f(v) - f(u))$. -/
noncomputable def stdLaplacian (w : V → V → ℝ) : UniformL2 V →ₗ[ℝ] UniformL2 V where
  toFun f := ⟨fun u ↦ ∑ v : V, w u v * (f v - f u)⟩
  map_add' f g := by
    ext u; simp only [UniformL2.ofFn_apply, UniformL2.add_apply]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ by ring
  map_smul' c f := by
    ext u; simp only [UniformL2.ofFn_apply, UniformL2.smul_apply, RingHom.id_apply]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring
theorem stdLaplacian_def (w : V → V → ℝ) (f : UniformL2 V) :
    stdLaplacian w f = ⟨fun u ↦ ∑ v : V, w u v * (f v - f u)⟩ := rfl
@[simp, grind =] theorem stdLaplacian_apply (w : V → V → ℝ) (f : UniformL2 V) (u : V) :
    stdLaplacian w f u = ∑ v : V, w u v * (f v - f u) := rfl

/-- For symmetric weights, $\mathcal{L}^-_w f = \frac{1}{2} \mathcal{L}_w f$. -/
theorem dirLaplacian_eq_half_stdLaplacian_of_symm {w : V → V → ℝ}
    (hsymm : ∀ u v : V, w u v = w v u) (f : UniformL2 V) :
    dirLaplacian w f = (1 / 2 : ℝ) • stdLaplacian w f := by
  ext u; rw [dirLaplacian_apply, UniformL2.smul_apply, stdLaplacian_apply]; congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [hsymm v u]
  rcases le_total (f u) (f v) with hle | hle
  · rw [max_eq_right (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
  · rw [max_eq_left (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]; ring

/-- Pointwise identity $\mathcal{L}^-_w f = \mathcal{L}_{w_f} f$ via `antimonotoneSymmWeight`. -/
theorem dirLaplacian_eq_stdLaplacian_antimonotone (w : V → V → ℝ) (f : UniformL2 V) :
    dirLaplacian w f = stdLaplacian (antimonotoneSymmWeight w f) f := by
  ext u; rw [dirLaplacian_apply, stdLaplacian_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_; rw [antimonotoneSymmWeight_def]
  rcases lt_trichotomy (f u) (f v) with hlt | heq | hgt
  · rw [max_eq_right (sub_nonpos.mpr hlt.le), max_eq_left (sub_nonneg.mpr hlt.le)]
    simp only [hlt, not_lt_of_gt hlt, ↓reduceIte]; ring
  · simp [heq]
  · rw [max_eq_left (sub_nonneg.mpr hgt.le), max_eq_right (sub_nonpos.mpr hgt.le)]
    simp only [hgt, not_lt_of_gt hgt, ↓reduceIte]; ring

/-- Global Lipschitz constant $2 \sum_{u, v \in V} |w(u, v)|$ for `dirLaplacian w`. -/
noncomputable def dirLaplacianLipConst (w : V → V → ℝ) : ℝ≥0 := 2 * ∑ u : V, ∑ v : V, ‖w u v‖₊
theorem dirLaplacianLipConst_def (w : V → V → ℝ) :
    dirLaplacianLipConst w = 2 * ∑ u : V, ∑ v : V, ‖w u v‖₊ := rfl

/-- Every monotone function lies in the kernel of $\mathcal{L}^-_w$: $\mathcal{L}^-_w f = 0$. -/
theorem dirLaplacian_eq_zero_of_isGraphMonotone {w : V → V → ℝ}
    (hw : ∀ u v : V, 0 ≤ w u v) {f : UniformL2 V} (hf : IsGraphMonotone w f) :
    dirLaplacian w f = 0 := by
  ext u; rw [dirLaplacian_apply, UniformL2.zero_apply]
  suffices hsum : ∑ v : V, (-w u v * max (f u - f v) 0 + w v u * max (f v - f u) 0) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  have h1 : w u v * max (f u - f v) 0 = 0 := (eq_or_lt_of_le (hw u v)).elim
    (fun h0 ↦ by simp [← h0]) (fun hp ↦ by simp [max_eq_right (sub_nonpos.mpr (hf u v hp))])
  have h2 : w v u * max (f v - f u) 0 = 0 := (eq_or_lt_of_le (hw v u)).elim
    (fun h0 ↦ by simp [← h0]) (fun hp ↦ by simp [max_eq_right (sub_nonpos.mpr (hf v u hp))])
  linarith

end LaplacianFintype

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  have h1 : a - b ≤ |a - b| := le_abs_self (a - b)
  have h2 : -(a - b) ≤ |a - b| := neg_le_abs (a - b)
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
  · rw [max_eq_right ha, max_eq_left hb]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [max_eq_left ha, max_eq_right hb]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [max_eq_left ha, max_eq_left hb]

/-- Partial derivative $\partial_u F(f) = \left.\frac{d}{dt}\right|_{t=0} F(f + t e_u)$. -/
noncomputable def partialUniformDeriv {V : Type*} (F : UniformL2 V → ℝ) (u : V)
    (f : UniformL2 V) : ℝ := deriv (fun t : ℝ ↦ F (f + t • uniformBasis u)) 0
theorem partialUniformDeriv_def {V : Type*} (F : UniformL2 V → ℝ) (u : V) (f : UniformL2 V) :
    partialUniformDeriv F u f = deriv (fun t : ℝ ↦ F (f + t • uniformBasis u)) 0 := rfl

private lemma hasDerivAt_translate_uniformBasis {V : Type*} {F : UniformL2 V → ℝ}
    (hdiff : ∀ (u : V) (g : UniformL2 V),
      DifferentiableAt ℝ (fun t : ℝ ↦ F (g + t • uniformBasis u)) 0)
    (u : V) (g : UniformL2 V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ F (g + s • uniformBasis u))
      (partialUniformDeriv F u (g + t • uniformBasis u)) t := by
  let sub_t : ℝ → ℝ := fun s ↦ s - t
  have h0 : HasDerivAt (fun τ : ℝ ↦ F ((g + t • uniformBasis u) + τ • uniformBasis u))
      (partialUniformDeriv F u (g + t • uniformBasis u)) (sub_t t) := by
    dsimp only [sub_t]; rw [sub_self]; exact (hdiff u (g + t • uniformBasis u)).hasDerivAt
  have hsub : HasDerivAt sub_t 1 t := by simpa [sub_t] using (hasDerivAt_id t).sub_const t
  refine ((HasDerivAt.comp t h0 hsub).congr_deriv (mul_one _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only [Function.comp_def, sub_t]; congr 1; rw [add_assoc, ← add_smul, add_sub_cancel]

private lemma mul_max_zero_eq_sq (x : ℝ) : x * max x 0 = max x 0 ^ 2 := by
  rcases le_total x 0 with hx | hx <;> [rw [max_eq_right hx]; rw [max_eq_left hx]] <;> ring

private lemma hasDerivAt_half_max_zero_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * max y 0 ^ 2) (max x 0) x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (max x 0) x := by
      rw [max_eq_right hlt.le]; exact hasDerivAt_const x 0
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with y hy; simp [max_eq_right hy.le]
  · rw [max_self, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hε)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    simp only [zero_add, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, smul_zero, sub_zero, Real.norm_eq_abs]
    have hmax_le : max h 0 ^ 2 ≤ |h| ^ 2 := (le_total h 0).elim
      (fun hh0 ↦ by rw [max_eq_right hh0, sq_abs]; simpa using sq_nonneg h)
      (fun hh0 ↦ by rw [max_eq_left hh0, sq_abs])
    calc |(1 / 2 : ℝ) * max h 0 ^ 2| = (1 / 2 : ℝ) * max h 0 ^ 2 := abs_of_nonneg (by positivity)
      _ ≤ ((1 / 2 : ℝ) * |h|) * |h| := by linarith
      _ ≤ ε * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)
  · have hpos : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) (max x 0) x := by
      rw [max_eq_left hgt.le]
      exact ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    refine hpos.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt] with y hy; simp [max_eq_left hy.le]

/-! ### Appendix Lemma A.1: Integral of $\sqrt{-F'(s)}$ under Exponential Decay -/

private lemma setLIntegral_neg_deriv_le_of_antitoneOn {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hanti : AntitoneOn g (Set.Icc a b))
    (hdiff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ g x) :
    ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (-deriv g x) ≤ ENNReal.ofReal (g a - g b) := by
  let clamp : ℝ → ℝ := fun x ↦ max a (min b x)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Set.Icc a b :=
    fun x ↦ ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  let G : ℝ → ℝ := fun x ↦ g (clamp x)
  have hG_anti : Antitone G := fun x y hxy ↦
    hanti (hclamp_mem x) (hclamp_mem y) (max_le_max_left a (min_le_min_left b hxy))
  have hG_meas : Measurable G := hG_anti.measurable
  have hG_int : ∀ u v : ℝ, IntervalIntegrable G MeasureTheory.volume u v :=
    fun _ _ ↦ hG_anti.intervalIntegrable
  let step : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let dq : ℕ → ℝ → ℝ := fun n x ↦ (G x - G (x + step n)) / step n
  have hstep_pos : ∀ n : ℕ, 0 < step n := fun n ↦ by dsimp [step]; positivity
  have hdq_nonneg : ∀ (n : ℕ) (x : ℝ), 0 ≤ dq n x := fun n x ↦
    div_nonneg (sub_nonneg.mpr (hG_anti (by linarith [hstep_pos n]))) (hstep_pos n).le
  have hpt : ∀ x ∈ Set.Ioo a b, ENNReal.ofReal (-deriv g x) ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal (dq n x)) Filter.atTop := fun x hx ↦ by
    have hG_eq : G =ᶠ[𝓝 x] g := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      dsimp only [G, clamp]; rw [min_eq_right hy.2.le, max_eq_right hy.1.le]
    have hstep_tend : Filter.Tendsto step Filter.atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Filter.Eventually.of_forall fun n ↦ (hstep_pos n).ne'⟩
    have hslope : Filter.Tendsto (fun h : ℝ ↦ h⁻¹ * (G (x + h) - G x))
        (𝓝[≠] 0) (𝓝 (deriv g x)) := by
      simpa [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul] using
        (hdiff x hx).hasDerivAt.congr_of_eventuallyEq hG_eq
    have hdq_tend : Filter.Tendsto (fun n : ℕ ↦ dq n x) Filter.atTop (𝓝 (-deriv g x)) :=
      ((hslope.comp hstep_tend).neg).congr fun n ↦ by dsimp [Function.comp_def, dq]; ring
    exact ((ENNReal.continuous_ofReal.tendsto _).comp hdq_tend).liminf_eq.ge
  have hbound_n : ∀ n : ℕ,
      ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (dq n x) ≤ ENNReal.ofReal (g a - g b) := fun n ↦ by
    have hshift_int : IntervalIntegrable (fun x ↦ G (x + step n)) MeasureTheory.volume a b := by
      simpa using (hG_int (a + step n) (b + step n)).comp_add_right (step n)
    have hdq_int_on := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      (((hG_int a b).sub hshift_int).div_const (step n))
    rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hdq_int_on
        (Filter.Eventually.of_forall (hdq_nonneg n)), ← intervalIntegral.integral_of_le hab.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint_eq : ∫ x in a..b, dq n x =
        ((∫ x in a..b, G x) - ∫ x in (a + step n)..(b + step n), G x) / step n := by
      dsimp only [dq]; rw [intervalIntegral.integral_div,
        intervalIntegral.integral_sub (hG_int a b) hshift_int,
        intervalIntegral.integral_comp_add_right]
    have hadj : (∫ x in a..b, G x) - (∫ x in (a + step n)..(b + step n), G x) =
        (∫ x in a..(a + step n), G x) - ∫ x in b..(b + step n), G x := by
      linarith [intervalIntegral.integral_add_adjacent_intervals (hG_int a (a + step n))
          (hG_int (a + step n) (b + step n)),
        intervalIntegral.integral_add_adjacent_intervals (hG_int a b) (hG_int b (b + step n))]
    have hleft_le : ∫ x in a..(a + step n), G x ≤ step n * g a := by
      rw [← show ∫ _ in a..(a + step n), g a = step n * g a by
        simp [intervalIntegral.integral_const, smul_eq_mul]]
      exact intervalIntegral.integral_mono_on (by linarith [hstep_pos n]) (hG_int _ _)
        intervalIntegrable_const fun x _ ↦ hanti ⟨le_rfl, hab.le⟩ (hclamp_mem x) (le_max_left _ _)
    have hright_eq : ∫ x in b..(b + step n), G x = step n * g b :=
      (intervalIntegral.integral_congr (g := fun _ ↦ g b) fun x hx ↦ by
        rw [Set.uIcc_of_le (by linarith [hstep_pos n])] at hx
        dsimp only [G, clamp]; rw [min_eq_left hx.1, max_eq_right hab.le]).trans
        (by simp [intervalIntegral.integral_const, smul_eq_mul])
    rw [hint_eq, hadj, hright_eq, div_le_iff₀ (hstep_pos n)]; linarith
  exact ((MeasureTheory.setLIntegral_mono' (μ := MeasureTheory.volume)
    measurableSet_Ioo fun x hx ↦ hpt x hx).trans (MeasureTheory.lintegral_liminf_le fun n ↦
      ((hG_meas.sub (hG_meas.comp (measurable_id.add_const (step n)))).div_const
        (step n)).ennreal_ofReal)).trans
    (Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hbound_n).frequently)

private lemma lintegral_sqrt_neg_deriv_le_aux {t K : ℝ} (ht : 0 < t) (hK : 0 < K) {F : ℝ → ℝ}
    (hF_nonneg : ∀ s ∈ Set.Icc 0 t, 0 ≤ F s)
    (hdiff : ∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ F s)
    (hdecay : ∀ s ∈ Set.Icc 0 t, deriv F s ≤ -K * F s) :
    ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (Real.sqrt (-deriv F s)) ≤
      ENNReal.ofReal ((2 / Real.sqrt K) * Real.sqrt (F 0)) := by
  have hF_cont : ContinuousOn F (Set.Icc 0 t) :=
    fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt
  have hF_anti : AntitoneOn F (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hF_cont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs; exact (hdiff s (Set.Ioo_subset_Icc_self hs)).differentiableWithinAt
    · rw [interior_Icc] at hs; have hs' := Set.Ioo_subset_Icc_self hs
      linarith [hdecay s hs', mul_nonneg hK.le (hF_nonneg s hs')]
  have hpos_interval : ∀ {b : ℝ}, 0 < b → b ≤ t → (∀ s ∈ Set.Ioo 0 b, 0 < F s) →
      ∫⁻ s in Set.Ioo 0 b, ENNReal.ofReal (Real.sqrt (-deriv F s)) ≤
        ENNReal.ofReal ((2 / Real.sqrt K) * Real.sqrt (F 0)) := by
    intro b hb0 hbt hFpos
    let g : ℝ → ℝ := fun s ↦ Real.sqrt (F s)
    have hg_anti : AntitoneOn g (Set.Icc 0 b) := fun x hx y hy hxy ↦
      Real.sqrt_le_sqrt (hF_anti ⟨hx.1, hx.2.trans hbt⟩ ⟨hy.1, hy.2.trans hbt⟩ hxy)
    have hg_diff : ∀ s ∈ Set.Ioo 0 b, DifferentiableAt ℝ g s := fun s hs ↦
      (hdiff s ⟨hs.1.le, hs.2.le.trans hbt⟩).sqrt (hFpos s hs).ne'
    have hpt : ∀ s ∈ Set.Ioo 0 b, Real.sqrt (-deriv F s) ≤ (2 / Real.sqrt K) * (-deriv g s) := by
      intro s hs
      have hs_mem : s ∈ Set.Icc 0 t := ⟨hs.1.le, hs.2.le.trans hbt⟩
      have hFs_pos : 0 < F s := hFpos s hs
      have hsqrtF_pos : 0 < Real.sqrt (F s) := Real.sqrt_pos.mpr hFs_pos
      have hneg_ge : K * F s ≤ -deriv F s := by linarith [hdecay s hs_mem]
      have hsqrt_ge : Real.sqrt K * Real.sqrt (F s) ≤ Real.sqrt (-deriv F s) :=
        Real.sqrt_mul hK.le (F s) ▸ Real.sqrt_le_sqrt hneg_ge
      have hmul_le : Real.sqrt K * Real.sqrt (F s) * Real.sqrt (-deriv F s) ≤ -deriv F s :=
        (mul_le_mul_of_nonneg_right hsqrt_ge (Real.sqrt_nonneg _)).trans_eq
          (Real.mul_self_sqrt (le_trans (mul_nonneg hK.le hFs_pos.le) hneg_ge))
      rw [((hdiff s hs_mem).hasDerivAt.sqrt hFs_pos.ne').deriv, div_mul_eq_mul_div,
        le_div_iff₀ (Real.sqrt_pos.mpr hK)]
      calc Real.sqrt (-deriv F s) * Real.sqrt K
          = (Real.sqrt K * Real.sqrt (F s) * Real.sqrt (-deriv F s)) / Real.sqrt (F s) := by
            field_simp [hsqrtF_pos.ne']
        _ ≤ (-deriv F s) / Real.sqrt (F s) := div_le_div_of_nonneg_right hmul_le hsqrtF_pos.le
        _ = 2 * (-(deriv F s / (2 * Real.sqrt (F s)))) := by ring
    have hc_nn : 0 ≤ 2 / Real.sqrt K := by positivity
    calc ∫⁻ s in Set.Ioo 0 b, ENNReal.ofReal (Real.sqrt (-deriv F s))
        ≤ ∫⁻ s in Set.Ioo 0 b, ENNReal.ofReal ((2 / Real.sqrt K) * (-deriv g s)) :=
          MeasureTheory.setLIntegral_mono' measurableSet_Ioo
            fun s hs ↦ ENNReal.ofReal_le_ofReal (hpt s hs)
      _ = ENNReal.ofReal (2 / Real.sqrt K) *
            ∫⁻ s in Set.Ioo 0 b, ENNReal.ofReal (-deriv g s) := by
          simp_rw [ENNReal.ofReal_mul hc_nn]
          exact MeasureTheory.lintegral_const_mul _ (measurable_deriv g).neg.ennreal_ofReal
      _ ≤ ENNReal.ofReal (2 / Real.sqrt K) * ENNReal.ofReal (g 0 - g b) := by
          gcongr; exact setLIntegral_neg_deriv_le_of_antitoneOn hb0 hg_anti hg_diff
      _ ≤ ENNReal.ofReal ((2 / Real.sqrt K) * Real.sqrt (F 0)) := by
          rw [← ENNReal.ofReal_mul hc_nn]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (F b)]) hc_nn)
  let Z : Set ℝ := {s ∈ Set.Icc 0 t | F s = 0}
  by_cases hZ : Z.Nonempty
  · let s_star : ℝ := sInf Z
    have hZ_bdd : BddBelow Z := ⟨0, fun s hs ↦ hs.1.1⟩
    have hs_mem_Z : s_star ∈ Z :=
      (hF_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csInf_mem hZ hZ_bdd
    have hs_Icc : s_star ∈ Set.Icc 0 t := hs_mem_Z.1
    have hzero_tail : ∀ s ∈ Set.Ioo s_star t, deriv F s = 0 := fun s hs ↦ by
      have hev : F =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
        have hy_Icc : y ∈ Set.Icc 0 t := ⟨hs_Icc.1.trans hy.1.le, hy.2.le⟩
        exact le_antisymm (hs_mem_Z.2 ▸ hF_anti hs_Icc hy_Icc hy.1.le) (hF_nonneg y hy_Icc)
      rw [hev.deriv_eq, deriv_const]
    have htail_lint : ∫⁻ s in Set.Ioo s_star t, ENNReal.ofReal (Real.sqrt (-deriv F s)) = 0 :=
      (MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        simp [hzero_tail s hs]).trans MeasureTheory.lintegral_zero
    have hIoc_split : Set.Ioc 0 t = Set.Ioc 0 s_star ∪ Set.Ioc s_star t := by
      ext x; simp only [Set.mem_Ioc, Set.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ (le_or_gt x s_star).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩),
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans hs_Icc.2⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨hs_Icc.1.trans_lt h1, h2⟩)⟩
    rw [hIoc_split, MeasureTheory.lintegral_union measurableSet_Ioc
      (Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ not_lt_of_ge hx1.2 hx2.1),
      ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc,
      ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc, htail_lint, add_zero]
    exact (eq_or_lt_of_le hs_Icc.1).elim (fun h0 ↦ by rw [← h0]; simp) fun hs_pos ↦
      hpos_interval hs_pos hs_Icc.2 fun s hs ↦ lt_of_le_of_ne
        (hF_nonneg s ⟨hs.1.le, hs.2.le.trans hs_Icc.2⟩) fun heq ↦
          not_le_of_gt hs.2 (csInf_le hZ_bdd ⟨⟨hs.1.le, hs.2.le.trans hs_Icc.2⟩, heq.symm⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at hZ; rw [← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
    refine hpos_interval ht le_rfl fun s hs ↦ lt_of_le_of_ne
      (hF_nonneg s (Set.Ioo_subset_Icc_self hs)) fun heq ↦ ?_
    have hmem : s ∈ Z := ⟨Set.Ioo_subset_Icc_self hs, heq.symm⟩; simp [hZ] at hmem

/-- Under non-negativity, differentiability on $[0, t]$, and $F'(s) \le -K F(s)$ with $t, K > 0$,
$s \mapsto \sqrt{-F'(s)}$ is interval-integrable on $[0, t]$. -/
theorem intervalIntegrable_sqrt_neg_deriv {t K : ℝ} (ht : 0 < t) (hK : 0 < K) {F : ℝ → ℝ}
    (hF_nonneg : ∀ s ∈ Set.Icc 0 t, 0 ≤ F s) (hdiff : ∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ F s)
    (hdecay : ∀ s ∈ Set.Icc 0 t, deriv F s ≤ -K * F s) :
    IntervalIntegrable (fun s ↦ Real.sqrt (-deriv F s)) MeasureTheory.volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  refine ⟨(measurable_deriv F).neg.sqrt.aestronglyMeasurable, ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)]
  exact (lintegral_sqrt_neg_deriv_le_aux ht hK hF_nonneg hdiff hdecay).trans_lt
    ENNReal.ofReal_lt_top

/-- If $F : [0, t] \to [0, +\infty)$ is differentiable on $[0, t]$ and satisfies
$F'(s) \le -K F(s)$ for $t, K > 0$, then
$\int_0^t \sqrt{-F'(s)} \, ds \le \frac{2}{\sqrt{K}} \sqrt{F(0)}$. -/
theorem integral_sqrt_neg_deriv_le {t K : ℝ} (ht : 0 < t) (hK : 0 < K) {F : ℝ → ℝ}
    (hF_nonneg : ∀ s ∈ Set.Icc 0 t, 0 ≤ F s) (hdiff : ∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ F s)
    (hdecay : ∀ s ∈ Set.Icc 0 t, deriv F s ≤ -K * F s) :
    ∫ s in (0 : ℝ)..t, Real.sqrt (-deriv F s) ≤ (2 / Real.sqrt K) * Real.sqrt (F 0) := by
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
    (intervalIntegrable_sqrt_neg_deriv ht hK hF_nonneg hdiff hdecay)
  have hbound := lintegral_sqrt_neg_deriv_le_aux ht hK hF_nonneg hdiff hdecay
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _),
    ← intervalIntegral.integral_of_le ht.le] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound

private lemma exists_pos_rayleigh_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric)
    (hnn : ∀ x : E, 0 ≤ ⟪x, T x⟫_ℝ) (hex : ∃ x : E, 0 < ⟪x, T x⟫_ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, 0 < ⟪x, T x⟫_ℝ → c ≤ ‖T x‖ ^ 2 / ⟪x, T x⟫_ℝ := by
  let n : ℕ := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin n) ℝ E := hT.eigenvectorBasis rfl
  let μ : Fin n → ℝ := hT.eigenvalues rfl
  have hμ_nn : ∀ i : Fin n, 0 ≤ μ i := fun i ↦
    eigenvalue_nonneg_of_nonneg (hT.hasEigenvalue_eigenvalues rfl i) fun x ↦ by simpa using hnn x
  have hnorm_sq : ∀ x : E, ‖T x‖ ^ 2 = ∑ i : Fin n, μ i ^ 2 * (b.repr x i) ^ 2 := fun x ↦ by
    rw [← b.repr.norm_map (T x), EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, hT.eigenvectorBasis_apply_self_apply rfl x i]
    simp only [RCLike.ofReal_real_eq_id, id_eq]; dsimp only [b, μ]; ring
  have hinner_eq : ∀ x : E, ⟪x, T x⟫_ℝ = ∑ i : Fin n, μ i * (b.repr x i) ^ 2 := fun x ↦ by
    rw [← b.repr.inner_map_map x (T x), PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, RCLike.conj_to_real, hT.eigenvectorBasis_apply_self_apply rfl x i]
    simp only [RCLike.ofReal_real_eq_id, id_eq]; dsimp only [b, μ]; ring
  let posSet : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < μ i
  have hpos_ne : posSet.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hex; rw [hinner_eq] at hx₀
    by_contra! hempty
    have hall : ∀ i : Fin n, μ i = 0 := fun i ↦ by
      have hni : i ∉ posSet := by simp [hempty]
      exact le_antisymm (not_lt.mp (by simpa [posSet] using hni)) (hμ_nn i)
    simp [hall] at hx₀
  let c : ℝ := posSet.inf' hpos_ne μ
  refine ⟨c, (Finset.lt_inf'_iff hpos_ne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2, fun x hx ↦ ?_⟩
  rw [le_div_iff₀ hx, hinner_eq x, hnorm_sq x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ (eq_or_lt_of_le (hμ_nn i)).elim (fun h0 ↦ by simp [← h0])
    fun hpos ↦ by
      have hc_le : c ≤ μ i := Finset.inf'_le μ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
      nlinarith [sq_nonneg (b.repr x i), mul_le_mul_of_nonneg_right hc_le hpos.le]

private lemma tendsto_exp_neg_mul_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Filter.Tendsto (fun s : ℝ ↦ Real.exp (-a * s) * b) Filter.atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp
    (Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -a < 0) Filter.tendsto_id)).mul_const b

/-! ### Sections 4.2–4.4 & 6.1 on Finite Nonempty Graphs -/

section FiniteNonemptyGraph
variable {V : Type*} [Fintype V] [Nonempty V]

private lemma abs_apply_le_sqrt_card_mul_norm (h : UniformL2 V) (u : V) :
    |h u| ≤ Real.sqrt (Fintype.card V) * ‖h‖ := by
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt := Real.sqrt_le_sqrt (x := h u ^ 2) (y := (Fintype.card V : ℝ) * ‖h‖ ^ 2) (by
    rw [UniformL2.norm_sq_eq, mul_div_cancel₀ _ hcard_pos.ne']
    exact Finset.single_le_sum (fun x _ ↦ sq_nonneg (h x)) (Finset.mem_univ u))
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hcard_pos.le, Real.sqrt_sq (norm_nonneg h)] at hsqrt

private lemma norm_uniformBasis_eq (u : V) :
    ‖(uniformBasis u : UniformL2 V)‖ = 1 / Real.sqrt (Fintype.card V) := by
  classical
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [UniformL2.norm_sq_eq, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact congrArg (· / _) (by simp [uniformBasis])

/-- Global Lipschitz continuity of $\mathcal{L}^-_w : L^2(V) \to L^2(V)$. -/
theorem lipschitzWith_dirLaplacian (w : V → V → ℝ) :
    LipschitzWith (dirLaplacianLipConst w) (dirLaplacian w) := by
  refine LipschitzWith.of_dist_le_mul fun f g ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, dirLaplacian_def, dirLaplacian_def, ← smul_sub,
    ← Finset.sum_sub_distrib, show (∑ u : V,
      (∑ v : V, (w u v * max (f u - f v) 0) • (uniformBasis v - uniformBasis u) -
        ∑ v : V, (w u v * max (g u - g v) 0) • (uniformBasis v - uniformBasis u))) =
      ∑ u : V, ∑ v : V, (w u v * (max (f u - f v) 0 - max (g u - g v) 0)) •
        (uniformBasis v - uniformBasis u) from Finset.sum_congr rfl fun u _ ↦ by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun v _ ↦ by rw [← sub_smul, mul_sub],
    norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (Fintype.card V) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hterm : ∀ u v : V, ‖(w u v * (max (f u - f v) 0 - max (g u - g v) 0)) •
      (uniformBasis v - uniformBasis u : UniformL2 V)‖ ≤ 4 * |w u v| * ‖f - g‖ := fun u v ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hdiff : |max (f u - f v) 0 - max (g u - g v) 0| ≤
        2 * Real.sqrt (Fintype.card V) * ‖f - g‖ := by
      have h2 : |(f u - f v) - (g u - g v)| ≤ |(f - g) u| + |(f - g) v| := by
        simpa [sub_sub_sub_comm] using abs_sub ((f - g) u) ((f - g) v)
      linarith [abs_max_zero_sub_max_zero_le (f u - f v) (g u - g v),
        abs_apply_le_sqrt_card_mul_norm (f - g) u, abs_apply_le_sqrt_card_mul_norm (f - g) v]
    have hbas : ‖(uniformBasis v - uniformBasis u : UniformL2 V)‖ ≤
        2 / Real.sqrt (Fintype.card V) :=
      (norm_sub_le _ _).trans_eq (by rw [norm_uniformBasis_eq, norm_uniformBasis_eq]; ring)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)) hbas (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp [hsqrt_pos.ne']; ring)
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ hterm u v))) (by positivity)).trans_eq ?_
  rw [dirLaplacianLipConst_def]; push_cast
  simp only [Real.norm_eq_abs, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- Directed Dirichlet energy $\mathcal{E}^-_w(f) = -\langle f, \mathcal{L}^-_w f \rangle$. -/
noncomputable def dirEnergy (w : V → V → ℝ) (f : UniformL2 V) : ℝ := -⟪f, dirLaplacian w f⟫_ℝ
theorem dirEnergy_def (w : V → V → ℝ) (f : UniformL2 V) :
    dirEnergy w f = -⟪f, dirLaplacian w f⟫_ℝ := rfl

/-- Expectation formula
$\mathcal{E}^-_w(f) = \frac{1}{2 |V|} \sum_{u, v} w(u, v)((f(u) - f(v))^+)^2$. -/
theorem dirEnergy_eq_half_expect (w : V → V → ℝ) (f : UniformL2 V) :
    dirEnergy w f = (1 / 2 : ℝ) *
      ((∑ u : V, ∑ v : V, w u v * max (f u - f v) 0 ^ 2) / (Fintype.card V : ℝ)) := by
  rw [dirEnergy_def, UniformL2.inner_apply, ← neg_div, mul_div_assoc']; congr 1
  have hsum : (∑ u : V, f u * dirLaplacian w f u) = (1 / 2 : ℝ) * ∑ u : V,
      ((∑ v : V, w v u * f u * max (f v - f u) 0) - ∑ v : V, w u v * f u * max (f u - f v) 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [dirLaplacian_apply, ← mul_assoc, mul_comm (f u) (1 / 2 : ℝ), mul_assoc,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun v _ ↦ by ring)
  rw [show -(∑ u : V, f u * dirLaplacian w f u) = (1 / 2 : ℝ) *
    ((∑ u : V, ∑ v : V, w u v * f u * max (f u - f v) 0) -
      ∑ u : V, ∑ v : V, w v u * f u * max (f v - f u) 0) by rw [hsum, Finset.sum_sub_distrib]; ring]
  congr 1
  rw [Finset.sum_comm (f := fun u v ↦ w v u * f u * max (f v - f u) 0), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← mul_max_zero_eq_sq]; ring

/-- Non-negativity of the directed Dirichlet energy for non-negative edge weights. -/
theorem dirEnergy_nonneg {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v) (f : UniformL2 V) :
    0 ≤ dirEnergy w f := by
  rw [dirEnergy_eq_half_expect]
  exact mul_nonneg (by positivity) (div_nonneg
    (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg (hw u v) (sq_nonneg _))
    (Nat.cast_nonneg _))

/-- Vanishing of $\mathcal{E}^-_w(f)$ characterizes `IsGraphMonotone w f`. -/
theorem dirEnergy_eq_zero_iff_isGraphMonotone {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v)
    (f : UniformL2 V) : dirEnergy w f = 0 ↔ IsGraphMonotone w f := by
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hsum_zero : dirEnergy w f = 0 ↔
      ∑ u : V, ∑ v : V, w u v * max (f u - f v) 0 ^ 2 = 0 := by
    rw [dirEnergy_eq_half_expect]
    exact ⟨fun h ↦ (div_eq_zero_iff.mp
      ((mul_eq_zero.mp h).resolve_left (by norm_num))).resolve_right hcard_ne,
      fun h ↦ by simp [h]⟩
  rw [hsum_zero, Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (hw u v) (sq_nonneg _)]
  simp only [Finset.mem_univ, forall_true_left, isGraphMonotone_iff]
  refine ⟨fun h u v hwuv ↦ ?_, fun h u ↦ Finset.sum_eq_zero fun v _ ↦ ?_⟩
  · have huv := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
      mul_nonneg (hw u y) (sq_nonneg _)).mp (h u) v (Finset.mem_univ v)
    have hmax : max (f u - f v) 0 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp huv).resolve_left hwuv.ne')
    linarith [le_max_left (f u - f v) 0]
  · exact (eq_or_lt_of_le (hw u v)).elim (fun h0 ↦ by simp [← h0])
      (fun hp ↦ by simp [max_eq_right (sub_nonpos.mpr (h u v hp))])

private noncomputable def evalCLM (u : V) : UniformL2 V →L[ℝ] ℝ :=
  LinearMap.mkContinuous ⟨⟨fun f ↦ f u, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    (Real.sqrt (Fintype.card V))
    fun f ↦ by simpa [Real.norm_eq_abs] using abs_apply_le_sqrt_card_mul_norm f u

@[simp] private lemma evalCLM_apply (u : V) (f : UniformL2 V) : evalCLM u f = f u := rfl

/-- Continuous partial derivatives along $\{e_u\}_{u \in V}$ imply $C^1$ regularity and
$(\nabla F(f))(u) = |V| \, \partial_u F(f)$ on `UniformL2 V`. -/
theorem contDiff_one_and_gradient_of_continuous_partialUniformDeriv {F : UniformL2 V → ℝ}
    (hdiff : ∀ (u : V) (f : UniformL2 V),
      DifferentiableAt ℝ (fun t : ℝ ↦ F (f + t • uniformBasis u)) 0)
    (hcont : ∀ u : V, Continuous (partialUniformDeriv F u)) :
    ContDiff ℝ 1 F ∧
      ∀ (f : UniformL2 V) (u : V),
        gradient F f u = (Fintype.card V : ℝ) * partialUniformDeriv F u f := by
  let v : UniformL2 V → UniformL2 V :=
    fun f ↦ ⟨fun u ↦ (Fintype.card V : ℝ) * partialUniformDeriv F u f⟩
  have hv_cont : Continuous v := by
    have heq : v = fun f ↦
        ∑ u : V, ((Fintype.card V : ℝ) * partialUniformDeriv F u f) • uniformBasis u := by
      ext f x; exact congrArg (fun g : UniformL2 V ↦ g x) (eq_sum_uniformBasis (v f))
    rw [heq]; fun_prop
  have hgrad : ∀ f : UniformL2 V, HasGradientAt F (v f) f := by
    intro f; rw [hasGradientAt_iff_isLittleO_nhds_zero]
    let n : ℕ := Fintype.card V
    let σ : Fin n ≃ V := (Fintype.equivFin V).symm
    let trunc : UniformL2 V → ℕ → UniformL2 V := fun h k ↦
      ∑ j : Fin n, if j.1 < k then h (σ j) • uniformBasis (σ j) else 0
    have htrunc_n : ∀ h : UniformL2 V, trunc h n = h := fun h ↦ by
      rw [show trunc h n = ∑ j : Fin n, h (σ j) • uniformBasis (σ j) from
        Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt],
        Equiv.sum_comp σ fun u ↦ h u • uniformBasis u, ← eq_sum_uniformBasis h]
    have htrunc_succ : ∀ (h : UniformL2 V) (i : Fin n),
        trunc h (i.1 + 1) = trunc h i.1 + h (σ i) • uniformBasis (σ i) := fun h i ↦ by
      have hsplit : ∀ j : Fin n,
          (if j.1 < i.1 + 1 then h (σ j) • uniformBasis (σ j) else 0) =
            (if j.1 < i.1 then h (σ j) • uniformBasis (σ j) else 0) +
              if j = i then h (σ j) • uniformBasis (σ j) else 0 := fun j ↦ by
        rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
        · have hne : j ≠ i := fun hji ↦ hlt.ne (congrArg Fin.val hji)
          simp [hlt, Nat.lt_succ_of_lt hlt, hne]
        · cases Fin.ext heq; simp
        · have hne : j ≠ i := fun hji ↦ hgt.ne' (congrArg Fin.val hji)
          have hnlt : ¬ j.1 < i.1 + 1 := by omega
          simp [not_lt_of_gt hgt, hnlt, hne]
      simp only [trunc, hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
    have htele : ∀ h : UniformL2 V, F (f + h) - F f - ⟪v f, h⟫_ℝ =
        ∑ i : Fin n, (F (f + trunc h i.1 + h (σ i) • uniformBasis (σ i)) - F (f + trunc h i.1) -
          partialUniformDeriv F (σ i) f * h (σ i)) := fun h ↦ by
      have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
      have hinner : ⟪v f, h⟫_ℝ = ∑ i : Fin n, partialUniformDeriv F (σ i) f * h (σ i) := by
        rw [UniformL2.inner_apply, show (∑ x : V, v f x * h x) =
          (Fintype.card V : ℝ) * ∑ x : V, partialUniformDeriv F x f * h x by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ ↦ by dsimp [v]; ring,
          mul_div_cancel_left₀ _ hcard_ne,
          ← Equiv.sum_comp σ fun x ↦ partialUniformDeriv F x f * h x]
      have hr := Finset.sum_range_sub (fun k ↦ F (f + trunc h k)) n
      rw [htrunc_n h, show trunc h 0 = 0 by simp [trunc], add_zero,
        ← Fin.sum_univ_eq_sum_range] at hr
      rw [← hr, hinner, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [htrunc_succ h i, ← add_assoc]
    have hterm_o : ∀ i : Fin n,
        (fun h : UniformL2 V ↦ F (f + trunc h i.1 + h (σ i) • uniformBasis (σ i)) -
          F (f + trunc h i.1) - partialUniformDeriv F (σ i) f * h (σ i)) =o[𝓝 0] fun h ↦ h := by
      intro i
      refine Asymptotics.IsLittleO.trans_isBigO ?_
        ((evalCLM (σ i)).isBigO_id (𝓝 (0 : UniformL2 V)))
      rw [Asymptotics.isLittleO_iff]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousAt_iff.mp ((hcont (σ i)).continuousAt (x := f)) ε hε
      have htrunc_cont : Continuous fun h : UniformL2 V ↦ trunc h i.1 := by
        have hpart : ∀ j : Fin n, Continuous fun h : UniformL2 V ↦
            if j.1 < i.1 then h (σ j) • uniformBasis (σ j) else 0 := fun j ↦ by
          by_cases hj : j.1 < i.1 <;> simp only [hj, ↓reduceIte]
          · exact (evalCLM (σ j)).continuous.smul continuous_const
          · exact continuous_const
        dsimp only [trunc]; fun_prop
      have hnorm_cont : Continuous fun h : UniformL2 V ↦
          ‖trunc h i.1‖ + ‖h (σ i) • (uniformBasis (σ i) : UniformL2 V)‖ :=
        htrunc_cont.norm.add (((evalCLM (σ i)).continuous.smul continuous_const).norm)
      have htend := hnorm_cont.continuousAt (x := (0 : UniformL2 V))
      rw [ContinuousAt, show ‖trunc (0 : UniformL2 V) i.1‖ +
        ‖(0 : UniformL2 V) (σ i) • (uniformBasis (σ i) : UniformL2 V)‖ = 0 by simp [trunc]] at htend
      filter_upwards [htend.eventually (gt_mem_nhds hδ_pos)] with h hh
      let φ : ℝ → ℝ := fun t ↦
        F (f + trunc h i.1 + t • uniformBasis (σ i)) - partialUniformDeriv F (σ i) f * t
      let φ' : ℝ → ℝ := fun t ↦
        partialUniformDeriv F (σ i) (f + trunc h i.1 + t • uniformBasis (σ i)) -
          partialUniformDeriv F (σ i) f
      have hφ_deriv : ∀ t ∈ segment ℝ (0 : ℝ) (h (σ i)),
          HasDerivWithinAt φ (φ' t) (segment ℝ (0 : ℝ) (h (σ i))) t := fun t _ ↦
        ((hasDerivAt_translate_uniformBasis hdiff (σ i) (f + trunc h i.1) t).sub
          (by simpa using (hasDerivAt_id t).const_mul _)).hasDerivWithinAt
      have hφ_bound : ∀ t ∈ segment ℝ (0 : ℝ) (h (σ i)), ‖φ' t‖ ≤ ε := fun t ht ↦ by
        have ht_le : |t| ≤ |h (σ i)| := by
          rcases ht with ⟨a, b, ha, hb, hab, rfl⟩
          simp only [smul_eq_mul, mul_zero, zero_add, abs_mul, abs_of_nonneg hb]
          simpa using mul_le_mul_of_nonneg_right (by linarith : b ≤ 1) (abs_nonneg (h (σ i)))
        refine (hδ ?_).le
        rw [dist_eq_norm, show f + trunc h i.1 + t • uniformBasis (σ i) - f =
          trunc h i.1 + t • uniformBasis (σ i) by abel]
        refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt ?_ hh)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ht_le (norm_nonneg _))
      have hmvt := (convex_segment (0 : ℝ) (h (σ i))).norm_image_sub_le_of_norm_hasDerivWithin_le
        hφ_deriv hφ_bound (left_mem_segment ℝ 0 (h (σ i))) (right_mem_segment ℝ 0 (h (σ i)))
      have hφ_diff : φ (h (σ i)) - φ 0 =
          F (f + trunc h i.1 + h (σ i) • uniformBasis (σ i)) - F (f + trunc h i.1) -
            partialUniformDeriv F (σ i) f * h (σ i) := by
        simp only [φ, zero_smul, add_zero, mul_zero, sub_zero]; ring
      rw [hφ_diff, sub_zero] at hmvt; simpa [evalCLM_apply] using hmvt
    exact (Asymptotics.IsLittleO.sum (s := (Finset.univ : Finset (Fin n)))
      fun i _ ↦ hterm_o i).congr'
      (Filter.Eventually.of_forall fun h ↦ (Finset.sum_apply h Finset.univ _).trans (htele h).symm)
      Filter.EventuallyEq.rfl
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨(InnerProductSpace.toDual ℝ (UniformL2 V)) ∘ v,
    (InnerProductSpace.toDual ℝ (UniformL2 V)).continuous.comp hv_cont,
    fun f ↦ (hgrad f).hasFDerivAt⟩, fun f u ↦ ?_⟩
  rw [(hgrad f).gradient]; rfl

private lemma partialUniformDeriv_dirEnergy (w : V → V → ℝ) (u : V) (f : UniformL2 V) :
    partialUniformDeriv (dirEnergy w) u f =
      (∑ v : V, (w u v * max (f u - f v) 0 - w v u * max (f v - f u) 0)) / (Fintype.card V : ℝ) ∧
      DifferentiableAt ℝ (fun t : ℝ ↦ dirEnergy w (f + t • uniformBasis u)) 0 := by
  classical
  have hterm : ∀ x y : V, HasDerivAt (fun t : ℝ ↦ w x y * ((1 / 2 : ℝ) *
      max ((f + t • uniformBasis u) x - (f + t • uniformBasis u) y) 0 ^ 2))
      (w x y * max (f x - f y) 0 * (uniformBasis u x - uniformBasis u y)) 0 := fun x y ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ f x + t * uniformBasis u x) (uniformBasis u x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (uniformBasis u x)).const_add (f x)
    have h2 : HasDerivAt (fun t : ℝ ↦ f y + t * uniformBasis u y) (uniformBasis u y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (uniformBasis u y)).const_add (f y)
    have hlin : HasDerivAt (fun t : ℝ ↦ (f + t • uniformBasis u) x - (f + t • uniformBasis u) y)
        (uniformBasis u x - uniformBasis u y) 0 := h1.sub h2
    have houter : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * max z 0 ^ 2) (max (f x - f y) 0)
        ((f + (0 : ℝ) • uniformBasis u) x - (f + (0 : ℝ) • uniformBasis u) y) := by
      simpa using hasDerivAt_half_max_zero_sq (f x - f y)
    refine ((houter.comp (0 : ℝ) hlin).const_mul (w x y)).congr_deriv ?_; ring
  have hd_energy : HasDerivAt (fun t : ℝ ↦ dirEnergy w (f + t • uniformBasis u))
      ((∑ x : V, ∑ y : V, w x y * max (f x - f y) 0 * (uniformBasis u x - uniformBasis u y)) /
        (Fintype.card V : ℝ)) 0 := by
    rw [show (fun t : ℝ ↦ dirEnergy w (f + t • uniformBasis u)) = fun t : ℝ ↦
      (∑ x : V, ∑ y : V, w x y * ((1 / 2 : ℝ) *
        max ((f + t • uniformBasis u) x - (f + t • uniformBasis u) y) 0 ^ 2)) / (Fintype.card V : ℝ)
      by ext t; rw [dirEnergy_eq_half_expect, mul_div_assoc', Finset.mul_sum]
         exact congrArg (· / _) (Finset.sum_congr rfl fun x _ ↦ by
           rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring)]
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦
      HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦ hterm x y).div_const _
  have hsimp_sum :
      (∑ x : V, ∑ y : V, w x y * max (f x - f y) 0 * (uniformBasis u x - uniformBasis u y)) =
        ∑ v : V, (w u v * max (f u - f v) 0 - w v u * max (f v - f u) 0) := by
    simp only [mul_sub, Finset.sum_sub_distrib, uniformBasis_def, UniformL2.ofFn_apply, mul_ite,
      mul_one, mul_zero]
    rw [show (∑ x : V, ∑ y : V, if u = x then w x y * max (f x - f y) 0 else 0) =
          ∑ v : V, w u v * max (f u - f v) 0 by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ ↦ by simp,
      show (∑ x : V, ∑ y : V, if u = y then w x y * max (f x - f y) 0 else 0) =
          ∑ v : V, w v u * max (f v - f u) 0 from Finset.sum_congr rfl fun v _ ↦ by simp,
      ← Finset.sum_sub_distrib]
  rw [hsimp_sum] at hd_energy; exact ⟨hd_energy.deriv, hd_energy.differentiableAt⟩

private lemma continuous_partialUniformDeriv_dirEnergy (w : V → V → ℝ) (u : V) :
    Continuous (partialUniformDeriv (dirEnergy w) u) := by
  rw [show partialUniformDeriv (dirEnergy w) u = fun f ↦
    (∑ v : V, (w u v * max (f u - f v) 0 - w v u * max (f v - f u) 0)) / (Fintype.card V : ℝ)
    from funext fun f ↦ (partialUniformDeriv_dirEnergy w u f).1]
  have hpart : ∀ v : V, Continuous fun f : UniformL2 V ↦
      w u v * max (f u - f v) 0 - w v u * max (f v - f u) 0 := fun v ↦
    (continuous_const.mul (((evalCLM u).continuous.sub (evalCLM v).continuous).max
      continuous_const)).sub (continuous_const.mul
      (((evalCLM v).continuous.sub (evalCLM u).continuous).max continuous_const))
  fun_prop

/-- The directed Dirichlet energy functional $\mathcal{E}^-_w : L^2(V) \to \mathbb{R}$ is $C^1$. -/
theorem contDiff_one_dirEnergy (w : V → V → ℝ) : ContDiff ℝ 1 (dirEnergy w) :=
  (contDiff_one_and_gradient_of_continuous_partialUniformDeriv
    (fun u f ↦ (partialUniformDeriv_dirEnergy w u f).2)
    (continuous_partialUniformDeriv_dirEnergy w)).1

/-- Convexity of $\mathcal{E}^-_w$ on `UniformL2 V` for non-negative edge weights. -/
theorem convexOn_dirEnergy {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v) :
    ConvexOn ℝ Set.univ (dirEnergy w) := by
  refine ⟨convex_univ, fun f _ g _ a b ha hb hab ↦ ?_⟩
  simp only [dirEnergy_eq_half_expect]
  suffices hsum : ∑ u : V, ∑ v : V, w u v * max ((a • f + b • g) u - (a • f + b • g) v) 0 ^ 2 ≤
      a * ∑ u : V, ∑ v : V, w u v * max (f u - f v) 0 ^ 2 +
        b * ∑ u : V, ∑ v : V, w u v * max (g u - g v) 0 ^ 2 by
    have hcard_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum hcard_nn)
      (by positivity)).trans_eq (by ring)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  let x : ℝ := max (f u - f v) 0
  let y : ℝ := max (g u - g v) 0
  have hx : 0 ≤ x := le_max_right _ _
  have hy : 0 ≤ y := le_max_right _ _
  have hmax_le : max ((a • f + b • g) u - (a • f + b • g) v) 0 ≤ a * x + b * y := by
    refine max_le ?_ (by positivity)
    simp only [UniformL2.add_apply, UniformL2.smul_apply]
    linarith [mul_le_mul_of_nonneg_left (le_max_left (f u - f v) 0) ha,
      mul_le_mul_of_nonneg_left (le_max_left (g u - g v) 0) hb]
  have hsq_le := pow_le_pow_left₀ (le_max_right _ _) hmax_le 2
  have hconv_sq : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq; nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  exact (mul_le_mul_of_nonneg_left (hsq_le.trans hconv_sq) (hw u v)).trans_eq (by ring)

/-- Gradient relation $\mathcal{L}^-_w f = -\frac{1}{2} \nabla \mathcal{E}^-_w(f)$. -/
theorem dirLaplacian_eq_neg_half_gradient_dirEnergy (w : V → V → ℝ) (f : UniformL2 V) :
    dirLaplacian w f = -(1 / 2 : ℝ) • gradient (dirEnergy w) f := by
  have hgrad_apply := (contDiff_one_and_gradient_of_continuous_partialUniformDeriv
    (F := dirEnergy w) (fun u g ↦ (partialUniformDeriv_dirEnergy w u g).2)
    (continuous_partialUniformDeriv_dirEnergy w)).2
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  ext u
  rw [dirLaplacian_apply, UniformL2.smul_apply, hgrad_apply f u,
    (partialUniformDeriv_dirEnergy w u f).1, mul_div_cancel₀ _ hcard_ne,
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- The directed Dirichlet energy $\mathcal{E}^-_w$ has gradient $-2 \mathcal{L}^-_w f$ at $f$. -/
theorem hasGradientAt_dirEnergy (w : V → V → ℝ) (f : UniformL2 V) :
    HasGradientAt (dirEnergy w) (-(2 : ℝ) • dirLaplacian w f) f := by
  have hdiff : DifferentiableAt ℝ (dirEnergy w) f :=
    (contDiff_one_dirEnergy w).differentiable one_ne_zero f
  have hgrad : gradient (dirEnergy w) f = -(2 : ℝ) • dirLaplacian w f := by
    rw [dirLaplacian_eq_neg_half_gradient_dirEnergy, smul_smul]; norm_num
  exact hgrad ▸ hdiff.hasGradientAt

/-! ### Section 4.3: Directed Heat Flow Semigroup and Stationary Monotone Solutions -/

/-- Directed heat flow $P_t f \in L^2(V)$ solving $\frac{d}{dt} (P_t f) = \mathcal{L}^-_w (P_t f)$
with $P_0 f = f$. -/
noncomputable def dirHeatFlow (w : V → V → ℝ) (f : UniformL2 V) (t : ℝ) : UniformL2 V :=
  ODE.globalSolution (dirLaplacian w) (lipschitzWith_dirLaplacian w) f t
theorem dirHeatFlow_def (w : V → V → ℝ) (f : UniformL2 V) (t : ℝ) :
    dirHeatFlow w f t =
      ODE.globalSolution (dirLaplacian w) (lipschitzWith_dirLaplacian w) f t := rfl
@[simp, grind =] theorem dirHeatFlow_zero (w : V → V → ℝ) (f : UniformL2 V) :
    dirHeatFlow w f 0 = f :=
  ODE.globalSolution_zero (dirLaplacian w) (lipschitzWith_dirLaplacian w) f

/-- Semigroup flow property $P_s (P_t f) = P_{s + t} f$ of the directed heat flow. -/
theorem dirHeatFlow_add (w : V → V → ℝ) (f : UniformL2 V) (s t : ℝ) :
    dirHeatFlow w (dirHeatFlow w f t) s = dirHeatFlow w f (s + t) := by
  rw [dirHeatFlow_def, dirHeatFlow_def, dirHeatFlow_def, add_comm s t]
  exact (ODE.globalSolution_add (dirLaplacian w) (lipschitzWith_dirLaplacian w) f t s).symm

/-- Continuity of the directed heat flow trajectory $t \mapsto P_t f$. -/
theorem continuous_dirHeatFlow (w : V → V → ℝ) (f : UniformL2 V) : Continuous (dirHeatFlow w f) :=
  ODE.continuous_globalSolution_apply (dirLaplacian w) (lipschitzWith_dirLaplacian w) f

/-- Strong continuity at $t = 0$: $\lim_{t \to 0} P_t f = f$ in `UniformL2 V`. -/
theorem tendsto_dirHeatFlow_nhds_zero (w : V → V → ℝ) (f : UniformL2 V) :
    Filter.Tendsto (dirHeatFlow w f) (𝓝 0) (𝓝 f) := by
  have h := (continuous_dirHeatFlow w f).continuousAt (x := 0)
  rwa [ContinuousAt, dirHeatFlow_zero] at h

/-- ODE law $\frac{d}{dt} (P_t f) = \mathcal{L}^-_w (P_t f)$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_dirHeatFlow (w : V → V → ℝ) (f : UniformL2 V) (t : ℝ) :
    HasDerivAt (dirHeatFlow w f) (dirLaplacian w (dirHeatFlow w f t)) t :=
  ODE.hasDerivAt_globalSolution (dirLaplacian w) (lipschitzWith_dirLaplacian w) f t

/-- Uniqueness: any solution $\gamma'(t) = \mathcal{L}^-_w(\gamma(t))$ equals
`dirHeatFlow w (γ 0)`. -/
theorem eq_dirHeatFlow_of_hasDerivAt {w : V → V → ℝ} {γ : ℝ → UniformL2 V}
    (hγ : ∀ t : ℝ, HasDerivAt γ (dirLaplacian w (γ t)) t) : γ = dirHeatFlow w (γ 0) :=
  ODE.eq_globalSolution (dirLaplacian w) (lipschitzWith_dirLaplacian w) hγ

/-- Monotone functions are stationary solutions of the directed heat flow: $P_t f = f$. -/
theorem dirHeatFlow_eq_self_of_isGraphMonotone {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v)
    {f : UniformL2 V} (hf : IsGraphMonotone w f) (t : ℝ) : dirHeatFlow w f t = f := by
  have hconst : (fun _ : ℝ ↦ f) = dirHeatFlow w f := eq_dirHeatFlow_of_hasDerivAt fun s ↦ by
    rw [dirLaplacian_eq_zero_of_isGraphMonotone hw hf]; exact hasDerivAt_const s f
  exact (congrFun hconst t).symm

/-- Gradient flow $\frac{d}{dt} (P_t f) = -\frac{1}{2} \nabla \mathcal{E}^-_w (P_t f)$. -/
theorem hasDerivAt_dirHeatFlow_eq_neg_half_gradient (w : V → V → ℝ) (f : UniformL2 V) (t : ℝ) :
    HasDerivAt (dirHeatFlow w f) (-(1 / 2 : ℝ) • gradient (dirEnergy w) (dirHeatFlow w f t)) t :=
  dirLaplacian_eq_neg_half_gradient_dirEnergy w (dirHeatFlow w f t) ▸ hasDerivAt_dirHeatFlow w f t

/-! ### Section 4.4: Dynamical Spectral Gap, Energy Decay, Monotone Equilibrium, and Poincaré -/

/-- Dynamical spectral gap $\lambda^-(G) = \inf_{\mathcal{E}^-_w(f) > 0}
\|\mathcal{L}^-_w f\|_2^2 / \mathcal{E}^-_w(f) \in [0, +\infty]$. -/
noncomputable def dynSpectralGap (w : V → V → ℝ) : ℝ≥0∞ :=
  sInf ((fun f : UniformL2 V ↦ ENNReal.ofReal (‖dirLaplacian w f‖ ^ 2 / dirEnergy w f)) ''
    {f : UniformL2 V | 0 < dirEnergy w f})
theorem dynSpectralGap_def (w : V → V → ℝ) :
    dynSpectralGap w =
      sInf ((fun f : UniformL2 V ↦ ENNReal.ofReal (‖dirLaplacian w f‖ ^ 2 / dirEnergy w f)) ''
        {f : UniformL2 V | 0 < dirEnergy w f}) := rfl

/-- Finiteness of $\lambda^-(G)$ characterizes existence of $u \neq v$ with $w(u, v) > 0$. -/
theorem dynSpectralGap_lt_top_iff {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v) :
    dynSpectralGap w < ⊤ ↔ ∃ u v : V, u ≠ v ∧ 0 < w u v := by
  rw [dynSpectralGap_def, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, -⟩
    rw [Set.mem_ofPred_eq, dirEnergy_eq_half_expect] at hf
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_pos : 0 < ∑ u : V, ∑ v : V, w u v * max (f u - f v) 0 ^ 2 := by
      by_contra! hle
      linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 1 / 2)
        (div_nonpos_of_nonpos_of_nonneg hle hcard_pos.le)]
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_pos.ne'
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    have hmax_ne : max (f u - f v) 0 ^ 2 ≠ 0 := right_ne_zero_of_mul hv
    exact ⟨u, v, fun heq ↦ by subst heq; simp at hmax_ne,
      lt_of_le_of_ne (hw u v) (left_ne_zero_of_mul hv).symm⟩
  · rintro ⟨u, v, huv, hwuv⟩
    let f : UniformL2 V := uniformBasis u
    have hf_pos : 0 < dirEnergy w f := by
      rw [dirEnergy_eq_half_expect]
      refine mul_pos (by positivity) (div_pos ?_ (Nat.cast_pos.mpr Fintype.card_pos))
      have hle1 := Finset.single_le_sum (f := fun y ↦ w u y * max (f u - f y) 0 ^ 2)
        (fun y _ ↦ mul_nonneg (hw u y) (sq_nonneg _)) (Finset.mem_univ v)
      have hle2 := Finset.single_le_sum (f := fun x ↦ ∑ y : V, w x y * max (f x - f y) 0 ^ 2)
        (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ mul_nonneg (hw x y) (sq_nonneg _))
        (Finset.mem_univ u)
      have huv_val : w u v * max (f u - f v) 0 ^ 2 = w u v := by
        simp [f, uniformBasis_same, uniformBasis_of_ne huv]
      linarith
    exact ⟨_, ⟨f, hf_pos, rfl⟩, ENNReal.ofReal_lt_top⟩

private lemma isSymmetric_neg_stdLaplacian {w' : V → V → ℝ} (hsymm : ∀ u v : V, w' u v = w' v u) :
    (-stdLaplacian w' : UniformL2 V →ₗ[ℝ] UniformL2 V).IsSymmetric := by
  intro f g
  simp only [LinearMap.neg_apply, UniformL2.inner_apply, UniformL2.neg_apply]; congr 1
  have h1 : (∑ x : V, -stdLaplacian w' f x * g x) =
      (∑ x : V, ∑ y : V, w' x y * f x * g x) - ∑ x : V, ∑ y : V, w' x y * f y * g x := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [stdLaplacian_apply, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have h2 : (∑ x : V, f x * -stdLaplacian w' g x) =
      (∑ x : V, ∑ y : V, w' x y * f x * g x) - ∑ x : V, ∑ y : V, w' x y * f x * g y := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [stdLaplacian_apply, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [h1, h2]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    rw [hsymm y x, mul_assoc]

private lemma inner_neg_stdLaplacian_nonneg {w' : V → V → ℝ} (hsymm : ∀ u v : V, w' u v = w' v u)
    (hw' : ∀ u v : V, 0 ≤ w' u v) (f : UniformL2 V) : 0 ≤ ⟪f, (-stdLaplacian w') f⟫_ℝ := by
  have heq : ⟪f, (-stdLaplacian w') f⟫_ℝ = 2 * dirEnergy w' f := by
    rw [dirEnergy_def, dirLaplacian_eq_half_stdLaplacian_of_symm hsymm, LinearMap.neg_apply,
      inner_neg_right, inner_smul_right]; ring
  exact heq ▸ mul_nonneg zero_le_two (dirEnergy_nonneg hw' f)

/-- Strict positivity $0 < \lambda^-(G)$ of the dynamical spectral gap for non-negative weights. -/
theorem dynSpectralGap_pos {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v) :
    0 < dynSpectralGap w := by
  classical
  let subW : (V → V → Bool) → V → V → ℝ := fun B u v ↦
    (1 / 2 : ℝ) * ((if B u v then w u v else 0) + (if B v u then w v u else 0))
  have hsub_symm : ∀ B u v, subW B u v = subW B v u := fun B u v ↦ by dsimp [subW]; ring
  have hsub_nn : ∀ B u v, 0 ≤ subW B u v := fun B u v ↦ by
    dsimp [subW]
    have h1 : 0 ≤ if B u v then w u v else 0 := by split_ifs <;> [exact hw u v; exact le_rfl]
    have h2 : 0 ≤ if B v u then w v u else 0 := by split_ifs <;> [exact hw v u; exact le_rfl]
    positivity
  let Bf : UniformL2 V → V → V → Bool := fun f u v ↦ decide (f v < f u)
  have hlap_Bf : ∀ f : UniformL2 V, (-stdLaplacian (subW (Bf f))) f = -dirLaplacian w f := by
    intro f
    have hsub_eq : subW (Bf f) = antimonotoneSymmWeight w f := by
      ext u v; simp [subW, Bf, antimonotoneSymmWeight_def]
    rw [LinearMap.neg_apply, hsub_eq, dirLaplacian_eq_stdLaplacian_antimonotone]
  have hinner_Bf : ∀ f : UniformL2 V, ⟪f, (-stdLaplacian (subW (Bf f))) f⟫_ℝ = dirEnergy w f :=
    fun f ↦ by rw [hlap_Bf f, inner_neg_right, ← dirEnergy_def]
  let active : Finset (V → V → Bool) := Finset.univ.filter fun B ↦
    ∃ g : UniformL2 V, 0 < ⟪g, (-stdLaplacian (subW B)) g⟫_ℝ
  by_cases hact : active.Nonempty
  · have hex_bound : ∀ B ∈ active,
        ∃ c : ℝ, 0 < c ∧ ∀ g : UniformL2 V, 0 < ⟪g, (-stdLaplacian (subW B)) g⟫_ℝ →
          c ≤ ‖(-stdLaplacian (subW B)) g‖ ^ 2 / ⟪g, (-stdLaplacian (subW B)) g⟫_ℝ :=
      fun B hB ↦ exists_pos_rayleigh_lower_bound (isSymmetric_neg_stdLaplacian (hsub_symm B))
        (inner_neg_stdLaplacian_nonneg (hsub_symm B) (hsub_nn B)) (Finset.mem_filter.mp hB).2
    let boundFn : (V → V → Bool) → ℝ := fun B ↦
      if hB : B ∈ active then (hex_bound B hB).choose else 1
    let c_star : ℝ := active.inf' hact boundFn
    have hc_pos : 0 < c_star := (Finset.lt_inf'_iff hact).mpr fun B hB ↦ by
      simp only [boundFn, hB, ↓reduceDIte]; exact (hex_bound B hB).choose_spec.1
    refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc_pos) ?_
    rw [dynSpectralGap_def]; refine le_sInf ?_; rintro _ ⟨f, hf, rfl⟩
    rw [Set.mem_ofPred_eq] at hf
    have hBf_mem : Bf f ∈ active :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, (hinner_Bf f).symm ▸ hf⟩
    have hc_le : c_star ≤ boundFn (Bf f) := Finset.inf'_le boundFn hBf_mem
    have hray : boundFn (Bf f) ≤
        ‖(-stdLaplacian (subW (Bf f))) f‖ ^ 2 / ⟪f, (-stdLaplacian (subW (Bf f))) f⟫_ℝ := by
      simp only [boundFn, hBf_mem, ↓reduceDIte]
      exact (hex_bound (Bf f) hBf_mem).choose_spec.2 f ((hinner_Bf f).symm ▸ hf)
    rw [hinner_Bf f, hlap_Bf f, norm_neg] at hray
    exact ENNReal.ofReal_le_ofReal (hc_le.trans hray)
  · rw [Finset.not_nonempty_iff_eq_empty] at hact
    have hempty : {f : UniformL2 V | 0 < dirEnergy w f} = ∅ := by
      ext f; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hnot_act : Bf f ∉ active := by simp [hact]
      have hno_pos : ¬ ∃ g : UniformL2 V, 0 < ⟪g, (-stdLaplacian (subW (Bf f))) g⟫_ℝ := by
        simpa [active] using hnot_act
      push Not at hno_pos; exact hinner_Bf f ▸ hno_pos f
    rw [dynSpectralGap_def, hempty, Set.image_empty, sInf_empty]; exact ENNReal.zero_lt_top

/-- Dissipation identity $\frac{d}{dt} \mathcal{E}^-_w(P_t f) = -2 \|\frac{d}{dt}(P_t f)\|_2^2$. -/
theorem hasDerivAt_dirEnergy_dirHeatFlow (w : V → V → ℝ) (f : UniformL2 V) (t : ℝ) :
    HasDerivAt (fun s ↦ dirEnergy w (dirHeatFlow w f s))
      (-2 * ‖deriv (dirHeatFlow w f) t‖ ^ 2) t := by
  have hflow := hasDerivAt_dirHeatFlow w f t
  refine ((hasGradientAt_dirEnergy w (dirHeatFlow w f t)).hasFDerivAt.comp_hasDerivAt t
    hflow).congr_deriv ?_
  rw [InnerProductSpace.toDual_apply_apply, hflow.deriv, inner_smul_left]; simp

/-- Energy dissipation $\frac{d}{dt} \mathcal{E}^-_w(P_t f) = -2 \|\mathcal{L}^-_w(P_t f)\|_2^2$. -/
theorem hasDerivAt_dirEnergy_dirHeatFlow_laplacian (w : V → V → ℝ) (f : UniformL2 V) (t : ℝ) :
    HasDerivAt (fun s ↦ dirEnergy w (dirHeatFlow w f s))
      (-2 * ‖dirLaplacian w (dirHeatFlow w f t)‖ ^ 2) t := by
  have h := hasDerivAt_dirEnergy_dirHeatFlow w f t; rwa [(hasDerivAt_dirHeatFlow w f t).deriv] at h

/-- Differential energy decay for any $c \in \mathbb{R}$ with
$\mathrm{ofReal}(c) \le \lambda^-(G)$. -/
theorem deriv_dirEnergy_dirHeatFlow_le {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v) {c : ℝ}
    (hc : ENNReal.ofReal c ≤ dynSpectralGap w) (f : UniformL2 V) (t : ℝ) :
    deriv (fun s ↦ dirEnergy w (dirHeatFlow w f s)) t ≤
      -2 * c * dirEnergy w (dirHeatFlow w f t) := by
  rw [(hasDerivAt_dirEnergy_dirHeatFlow_laplacian w f t).deriv]
  rcases eq_or_lt_of_le (dirEnergy_nonneg hw (dirHeatFlow w f t)) with hE0 | hE_pos
  · rw [← hE0, mul_zero]; linarith [sq_nonneg ‖dirLaplacian w (dirHeatFlow w f t)‖]
  · have hmem : ENNReal.ofReal
        (‖dirLaplacian w (dirHeatFlow w f t)‖ ^ 2 / dirEnergy w (dirHeatFlow w f t)) ∈
        (fun g : UniformL2 V ↦ ENNReal.ofReal (‖dirLaplacian w g‖ ^ 2 / dirEnergy w g)) ''
          {g : UniformL2 V | 0 < dirEnergy w g} := ⟨dirHeatFlow w f t, hE_pos, rfl⟩
    have hc_le_div : c ≤
        ‖dirLaplacian w (dirHeatFlow w f t)‖ ^ 2 / dirEnergy w (dirHeatFlow w f t) :=
      (ENNReal.ofReal_le_ofReal_iff (div_nonneg (sq_nonneg _) hE_pos.le)).mp
        (hc.trans (sInf_le hmem))
    linarith [(le_div_iff₀ hE_pos).mp hc_le_div]

/-- Exponential energy decay $\mathcal{E}^-_w(P_t f) \le e^{-2 c t} \mathcal{E}^-_w(f)$ for
$t \ge 0$ and $\mathrm{ofReal}(c) \le \lambda^-(G)$. -/
theorem dirEnergy_dirHeatFlow_le_exp_mul {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v) {c : ℝ}
    (hc : ENNReal.ofReal c ≤ dynSpectralGap w) (f : UniformL2 V) {t : ℝ} (ht : 0 ≤ t) :
    dirEnergy w (dirHeatFlow w f t) ≤ Real.exp (-2 * c * t) * dirEnergy w f := by
  let E : ℝ → ℝ := fun s ↦ dirEnergy w (dirHeatFlow w f s)
  let Φ : ℝ → ℝ := fun s ↦ Real.exp (2 * c * s) * E s
  have hΦ_deriv : ∀ s : ℝ,
      HasDerivAt Φ (Real.exp (2 * c * s) * (2 * c * E s + deriv E s)) s := fun s ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * c * r))
        (Real.exp (2 * c * s) * (2 * c)) s :=
      (Real.hasDerivAt_exp (2 * c * s)).comp s (by simpa using (hasDerivAt_id s).const_mul (2 * c))
    exact (hexp.mul (hasDerivAt_dirEnergy_dirHeatFlow w f s).differentiableAt.hasDerivAt
      ).congr_deriv (by ring)
  have hΦ_anti : Antitone Φ :=
    antitone_of_deriv_nonpos (fun s ↦ (hΦ_deriv s).differentiableAt) fun s ↦ by
      rw [(hΦ_deriv s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [deriv_dirEnergy_dirHeatFlow_le hw hc f s])
  have hle : Φ t ≤ Φ 0 := hΦ_anti ht
  dsimp only [Φ, E] at hle; rw [mul_zero, Real.exp_zero, one_mul, dirHeatFlow_zero] at hle
  calc dirEnergy w (dirHeatFlow w f t)
      = Real.exp (-2 * c * t) * (Real.exp (2 * c * t) * dirEnergy w (dirHeatFlow w f t)) := by
        rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    _ ≤ Real.exp (-2 * c * t) * dirEnergy w f :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

/-- Tightness characterization of $\lambda^-(G)$ as the largest exponential energy decay rate. -/
theorem le_dynSpectralGap_iff {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v) {c : ℝ≥0} :
    (c : ℝ≥0∞) ≤ dynSpectralGap w ↔
      ∀ (f : UniformL2 V) (t : ℝ), 0 ≤ t →
        deriv (fun s ↦ dirEnergy w (dirHeatFlow w f s)) t ≤
          -2 * (c : ℝ) * dirEnergy w (dirHeatFlow w f t) := by
  refine ⟨fun hc f t _ ↦ deriv_dirEnergy_dirHeatFlow_le hw
    (by rwa [ENNReal.ofReal_coe_nnreal]) f t, fun h ↦ ?_⟩
  rw [dynSpectralGap_def]; refine le_sInf ?_; rintro _ ⟨g, hg, rfl⟩; rw [Set.mem_ofPred_eq] at hg
  have h0 := h g 0 le_rfl
  rw [(hasDerivAt_dirEnergy_dirHeatFlow_laplacian w g 0).deriv, dirHeatFlow_zero] at h0
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hg).mpr (by linarith))

/-- Real-valued decay rate
$\frac{d}{dt}\mathcal{E}^-_w(P_t f) \le -2\lambda^-(G)\mathcal{E}^-_w(P_t f)$ for
$\lambda^-(G) < \infty$. -/
theorem deriv_dirEnergy_dirHeatFlow_le_toReal {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v)
    (hfin : dynSpectralGap w ≠ ⊤) (f : UniformL2 V) (t : ℝ) :
    deriv (fun s ↦ dirEnergy w (dirHeatFlow w f s)) t ≤
      -2 * (dynSpectralGap w).toReal * dirEnergy w (dirHeatFlow w f t) :=
  deriv_dirEnergy_dirHeatFlow_le hw (ENNReal.ofReal_toReal hfin).le f t

private lemma norm_sub_dirHeatFlow_le_of_pos_bound {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v)
    {c : ℝ} (hc_pos : 0 < c) (hc : ENNReal.ofReal c ≤ dynSpectralGap w) (g : UniformL2 V)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖g - dirHeatFlow w g t‖ ≤ (1 / Real.sqrt c) * Real.sqrt (dirEnergy w g) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [dirHeatFlow_zero, sub_self, norm_zero]; positivity
  · have hint_eq : dirHeatFlow w g t - g =
        ∫ s in (0 : ℝ)..t, dirLaplacian w (dirHeatFlow w g s) := by
      have h := ODE.globalSolution_eq_integral (dirLaplacian w) (lipschitzWith_dirLaplacian w) g t
      simp only [← dirHeatFlow_def] at h; rw [h, add_sub_cancel_left]
    have hnorm_int : ‖g - dirHeatFlow w g t‖ ≤
        ∫ s in (0 : ℝ)..t, ‖dirLaplacian w (dirHeatFlow w g s)‖ := by
      rw [norm_sub_rev, hint_eq]; exact intervalIntegral.norm_integral_le_integral_norm ht_pos.le
    let F : ℝ → ℝ := fun s ↦ dirEnergy w (dirHeatFlow w g s)
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsqrtc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
    have hlap_eq : ∀ s : ℝ,
        ‖dirLaplacian w (dirHeatFlow w g s)‖ = (1 / Real.sqrt 2) * Real.sqrt (-deriv F s) := by
      intro s
      have hd : -deriv F s = 2 * ‖dirLaplacian w (dirHeatFlow w g s)‖ ^ 2 := by
        have h := (hasDerivAt_dirEnergy_dirHeatFlow_laplacian w g s).deriv
        dsimp only [F] at h ⊢; linarith
      rw [hd, Real.sqrt_mul zero_le_two, Real.sqrt_sq (norm_nonneg _)]; field_simp [hsqrt2_ne]
    have hint_rw : (∫ s in (0 : ℝ)..t, ‖dirLaplacian w (dirHeatFlow w g s)‖) =
        (1 / Real.sqrt 2) * ∫ s in (0 : ℝ)..t, Real.sqrt (-deriv F s) := by
      simp_rw [hlap_eq]; exact intervalIntegral.integral_const_mul _ _
    have hA1 := integral_sqrt_neg_deriv_le ht_pos (by positivity : 0 < 2 * c)
      (fun _ _ ↦ dirEnergy_nonneg hw _)
      (fun s _ ↦ (hasDerivAt_dirEnergy_dirHeatFlow_laplacian w g s).differentiableAt)
      (fun s _ ↦ by simpa [F, mul_assoc] using deriv_dirEnergy_dirHeatFlow_le hw hc g s)
    calc ‖g - dirHeatFlow w g t‖
        ≤ (1 / Real.sqrt 2) * ((2 / Real.sqrt (2 * c)) * Real.sqrt (F 0)) :=
          (hnorm_int.trans_eq hint_rw).trans (mul_le_mul_of_nonneg_left hA1 (by positivity))
      _ = (1 / Real.sqrt c) * Real.sqrt (dirEnergy w g) := by
          dsimp only [F]; rw [dirHeatFlow_zero, Real.sqrt_mul zero_le_two]
          have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
          field_simp [hsqrt2_ne, hsqrtc_ne]; linear_combination -Real.sqrt (dirEnergy w g) * hsq2

/-- Monotone equilibrium $P_\infty f = \lim_{t \to \infty} P_t f \in L^2(V)$. -/
noncomputable def monotoneEquilibrium (w : V → V → ℝ) (f : UniformL2 V) : UniformL2 V :=
  limUnder Filter.atTop (dirHeatFlow w f)
theorem monotoneEquilibrium_def (w : V → V → ℝ) (f : UniformL2 V) :
    monotoneEquilibrium w f = limUnder Filter.atTop (dirHeatFlow w f) := rfl

private lemma exists_pos_real_le_dynSpectralGap {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v) :
    ∃ c : ℝ, 0 < c ∧ ENNReal.ofReal c ≤ dynSpectralGap w := by
  have hpos := dynSpectralGap_pos hw
  by_cases htop : dynSpectralGap w = ⊤
  · exact ⟨1, zero_lt_one, by simp [htop]⟩
  · exact ⟨(dynSpectralGap w).toReal, ENNReal.toReal_pos hpos.ne' htop,
      (ENNReal.ofReal_toReal htop).le⟩

/-- Convergence $P_t f \to P_\infty f$ in `UniformL2 V` as $t \to +\infty$. -/
theorem tendsto_dirHeatFlow_atTop {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v) (f : UniformL2 V) :
    Filter.Tendsto (dirHeatFlow w f) Filter.atTop (𝓝 (monotoneEquilibrium w f)) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_real_le_dynSpectralGap hw
  have hcauchy : CauchySeq (dirHeatFlow w f) := by
    rw [Metric.cauchySeq_iff']; intro ε hε
    have hexp0 := tendsto_exp_neg_mul_atTop (by positivity : 0 < 2 * c) (dirEnergy w f)
    have hsqrt0 : Filter.Tendsto
        (fun s : ℝ ↦ Real.sqrt (Real.exp (-(2 * c) * s) * dirEnergy w f)) Filter.atTop (𝓝 0) := by
      have hc0 := (Real.continuous_sqrt.tendsto 0).comp hexp0; rwa [Real.sqrt_zero] at hc0
    have htend_zero : Filter.Tendsto
        (fun s : ℝ ↦ (1 / Real.sqrt c) * Real.sqrt (Real.exp (-2 * c * s) * dirEnergy w f))
        Filter.atTop (𝓝 0) := by simpa [neg_mul] using hsqrt0.const_mul (1 / Real.sqrt c)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (htend_zero.eventually (gt_mem_nhds hε))
    refine ⟨max 0 M, fun t ht ↦ ?_⟩
    let N : ℝ := max 0 M
    rw [dist_comm, dist_eq_norm, show dirHeatFlow w f t =
      dirHeatFlow w (dirHeatFlow w f N) (t - N) by rw [dirHeatFlow_add, sub_add_cancel]]
    calc ‖dirHeatFlow w f N - dirHeatFlow w (dirHeatFlow w f N) (t - N)‖
        ≤ (1 / Real.sqrt c) * Real.sqrt (dirEnergy w (dirHeatFlow w f N)) :=
          norm_sub_dirHeatFlow_le_of_pos_bound hw hc_pos hc (dirHeatFlow w f N)
            (sub_nonneg.mpr ht)
      _ ≤ (1 / Real.sqrt c) * Real.sqrt (Real.exp (-2 * c * N) * dirEnergy w f) := by
          gcongr; exact dirEnergy_dirHeatFlow_le_exp_mul hw hc f (le_max_left 0 M)
      _ < ε := hM N (le_max_right 0 M)
  rw [monotoneEquilibrium_def]; exact hcauchy.tendsto_limUnder

/-- The limit state `monotoneEquilibrium w f` is monotone along all positive-weight edges. -/
theorem isGraphMonotone_monotoneEquilibrium {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v)
    (f : UniformL2 V) : IsGraphMonotone w (monotoneEquilibrium w f) := by
  obtain ⟨c, hc_pos, hc⟩ := exists_pos_real_le_dynSpectralGap hw
  rw [← dirEnergy_eq_zero_iff_isGraphMonotone hw]
  have htend1 := ((contDiff_one_dirEnergy w).continuous.tendsto _).comp
    (tendsto_dirHeatFlow_atTop hw f)
  have hexp0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-2 * c * t) * dirEnergy w f)
      Filter.atTop (𝓝 0) := by
    simpa [neg_mul] using tendsto_exp_neg_mul_atTop (by positivity : 0 < 2 * c) (dirEnergy w f)
  refine tendsto_nhds_unique htend1
    (squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ dirEnergy_nonneg hw _) ?_ hexp0)
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  exact dirEnergy_dirHeatFlow_le_exp_mul hw hc f ht

/-- Existence and uniqueness of the monotone limit $f^* = \lim_{t \to \infty} P_t f$. -/
theorem existsUnique_monotone_tendsto_dirHeatFlow {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v)
    (f : UniformL2 V) :
    ∃! f_star : UniformL2 V,
      IsGraphMonotone w f_star ∧ Filter.Tendsto (dirHeatFlow w f) Filter.atTop (𝓝 f_star) :=
  ⟨monotoneEquilibrium w f,
    ⟨isGraphMonotone_monotoneEquilibrium hw f, tendsto_dirHeatFlow_atTop hw f⟩,
    fun _ hg ↦ tendsto_nhds_unique hg.2 (tendsto_dirHeatFlow_atTop hw f)⟩

/-- The monotone equilibrium $P_\infty f$ is constant on each strongly connected component of $G$.
-/
theorem monotoneEquilibrium_eq_of_stronglyConnected {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v)
    (f : UniformL2 V) {u v : V}
    (huv : Relation.ReflTransGen (fun x y ↦ 0 < w x y) u v)
    (hvu : Relation.ReflTransGen (fun x y ↦ 0 < w x y) v u) :
    monotoneEquilibrium w f u = monotoneEquilibrium w f v :=
  le_antisymm
    (isGraphMonotone_le_of_reflTransGen (isGraphMonotone_monotoneEquilibrium hw f) huv)
    (isGraphMonotone_le_of_reflTransGen (isGraphMonotone_monotoneEquilibrium hw f) hvu)

private lemma norm_sub_monotoneEquilibrium_sq_le_of_pos_bound {w : V → V → ℝ}
    (hw : ∀ u v : V, 0 ≤ w u v) {c : ℝ} (hc_pos : 0 < c) (hc : ENNReal.ofReal c ≤ dynSpectralGap w)
    (f : UniformL2 V) : ‖f - monotoneEquilibrium w f‖ ^ 2 ≤ (1 / c) * dirEnergy w f := by
  have hbound_t : ∀ᶠ t : ℝ in Filter.atTop,
      ‖f - dirHeatFlow w f t‖ ^ 2 ≤ (1 / c) * dirEnergy w f := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_dirHeatFlow_le_of_pos_bound hw hc_pos hc f ht) 2
    rwa [mul_pow, div_pow, one_pow, Real.sq_sqrt hc_pos.le,
      Real.sq_sqrt (dirEnergy_nonneg hw f)] at hsq
  exact le_of_tendsto ((((continuous_const.sub continuous_id).norm.pow 2).tendsto _).comp
    (tendsto_dirHeatFlow_atTop hw f)) hbound_t

/-- Directed Poincaré inequality in $\mathbb{R}_{\ge 0}^\infty$:
$\|f - P_\infty f\|_2^2 \le \lambda^-(G)^{-1} \mathcal{E}^-_w(f)$. -/
theorem ofReal_norm_sub_monotoneEquilibrium_sq_le {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v)
    (f : UniformL2 V) :
    ENNReal.ofReal (‖f - monotoneEquilibrium w f‖ ^ 2) ≤
      (dynSpectralGap w)⁻¹ * ENNReal.ofReal (dirEnergy w f) := by
  rcases eq_or_lt_of_le (dirEnergy_nonneg hw f) with hE0 | hE_pos
  · have hmono := (dirEnergy_eq_zero_iff_isGraphMonotone hw f).mp hE0.symm
    have hconst : Filter.Tendsto (dirHeatFlow w f) Filter.atTop (𝓝 f) := by
      rw [show dirHeatFlow w f = fun _ ↦ f from
        funext fun t ↦ dirHeatFlow_eq_self_of_isGraphMonotone hw hmono t]
      exact tendsto_const_nhds
    simp [tendsto_nhds_unique (tendsto_dirHeatFlow_atTop hw f) hconst]
  · have hmem : ENNReal.ofReal (‖dirLaplacian w f‖ ^ 2 / dirEnergy w f) ∈
        (fun g : UniformL2 V ↦ ENNReal.ofReal (‖dirLaplacian w g‖ ^ 2 / dirEnergy w g)) ''
          {g : UniformL2 V | 0 < dirEnergy w g} := ⟨f, hE_pos, rfl⟩
    have hlt_top : dynSpectralGap w < ⊤ := (sInf_le hmem).trans_lt ENNReal.ofReal_lt_top
    let c : ℝ := (dynSpectralGap w).toReal
    have hc_pos : 0 < c := ENNReal.toReal_pos (dynSpectralGap_pos hw).ne' hlt_top.ne
    have hc_eq : ENNReal.ofReal c = dynSpectralGap w := ENNReal.ofReal_toReal hlt_top.ne
    calc ENNReal.ofReal (‖f - monotoneEquilibrium w f‖ ^ 2)
        ≤ ENNReal.ofReal ((1 / c) * dirEnergy w f) := ENNReal.ofReal_le_ofReal
            (norm_sub_monotoneEquilibrium_sq_le_of_pos_bound hw hc_pos hc_eq.le f)
      _ = ENNReal.ofReal (c⁻¹) * ENNReal.ofReal (dirEnergy w f) := by
          rw [one_div, ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]
      _ = (dynSpectralGap w)⁻¹ * ENNReal.ofReal (dirEnergy w f) := by
          rw [ENNReal.ofReal_inv_of_pos hc_pos, hc_eq]

/-- Unconditional real-valued directed Poincaré inequality:
$\|f - P_\infty f\|_2^2 \le (\lambda^-(G)^{-1}).\mathrm{toReal} \cdot \mathcal{E}^-_w(f)$. -/
theorem norm_sub_monotoneEquilibrium_sq_le_inv_toReal {w : V → V → ℝ}
    (hw : ∀ u v : V, 0 ≤ w u v) (f : UniformL2 V) :
    ‖f - monotoneEquilibrium w f‖ ^ 2 ≤ ((dynSpectralGap w)⁻¹).toReal * dirEnergy w f := by
  have hrhs_ne_top : (dynSpectralGap w)⁻¹ * ENNReal.ofReal (dirEnergy w f) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (dynSpectralGap_pos hw).ne') ENNReal.ofReal_ne_top
  have htoReal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hrhs_ne_top).mpr
    (ofReal_norm_sub_monotoneEquilibrium_sq_le hw f)
  rwa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (dirEnergy_nonneg hw f)] at htoReal

/-- Real-valued directed Poincaré inequality
$\|f - P_\infty f\|_2^2 \le \frac{1}{\lambda^-(G)} \mathcal{E}^-_w(f)$ when $\lambda^-(G)$ is
finite. -/
theorem norm_sub_monotoneEquilibrium_sq_le {w : V → V → ℝ} (hw : ∀ u v : V, 0 ≤ w u v)
    (hfin : dynSpectralGap w ≠ ⊤) (f : UniformL2 V) :
    ‖f - monotoneEquilibrium w f‖ ^ 2 ≤ (1 / (dynSpectralGap w).toReal) * dirEnergy w f :=
  norm_sub_monotoneEquilibrium_sq_le_of_pos_bound hw
    (ENNReal.toReal_pos (dynSpectralGap_pos hw).ne' hfin) (ENNReal.ofReal_toReal hfin).le f

/-! ### Section 6.1: Reverse Directed Poincaré Inequality -/

/-- Maximum total weighted degree $d_w(G) = \max_{u \in V} \sum_{v \in V} (w(u, v) + w(v, u))$. -/
noncomputable def maxTotalWeightedDeg (w : V → V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun u : V ↦ ∑ v : V, (w u v + w v u)
theorem maxTotalWeightedDeg_def (w : V → V → ℝ) :
    maxTotalWeightedDeg w =
      Finset.univ.sup' Finset.univ_nonempty fun u : V ↦ ∑ v : V, (w u v + w v u) := rfl

/-- Multiplicative reverse directed Poincaré inequality
$\mathcal{E}^-_w(f) \le d_w(G) \|f - g\|_2^2$ for any $f \in L^2(V)$ and monotone $g \in L^2(V)$. -/
theorem dirEnergy_le_maxTotalWeightedDeg_mul_norm_sub_sq {w : V → V → ℝ}
    (hw : ∀ u v : V, 0 ≤ w u v) (f : UniformL2 V) {g : UniformL2 V} (hg : IsGraphMonotone w g) :
    dirEnergy w f ≤ maxTotalWeightedDeg w * ‖f - g‖ ^ 2 := by
  rw [dirEnergy_eq_half_expect, UniformL2.norm_sq_eq, mul_div_assoc', mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hpair : ∀ u v : V,
      w u v * max (f u - f v) 0 ^ 2 ≤ 2 * w u v * ((f - g) u ^ 2 + (f - g) v ^ 2) := fun u v ↦ by
    rcases eq_or_lt_of_le (hw u v) with h0 | hw_pos
    · simp [← h0]
    · rcases le_or_gt (f u - f v) 0 with hle | hgt
      · rw [max_eq_right hle, zero_pow two_ne_zero, mul_zero]
        exact mul_nonneg (mul_nonneg zero_le_two hw_pos.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      · rw [max_eq_left hgt.le]
        have hsub_le : f u - f v ≤ |(f - g) u| + |(f - g) v| := by
          have h1 := le_abs_self ((f - g) u); have h2 := neg_le_abs ((f - g) v)
          simp only [UniformL2.sub_apply] at h1 h2 ⊢; linarith [hg u v hw_pos]
        have hsq2 : (|(f - g) u| + |(f - g) v|) ^ 2 ≤ 2 * ((f - g) u ^ 2 + (f - g) v ^ 2) := by
          nlinarith [sq_nonneg (|(f - g) u| - |(f - g) v|), sq_abs ((f - g) u), sq_abs ((f - g) v)]
        exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hgt.le hsub_le 2).trans hsq2)
          hw_pos.le).trans_eq (by ring)
  have hsum1 : (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, w u v * max (f u - f v) 0 ^ 2 ≤
      ∑ u : V, ∑ v : V, w u v * ((f - g) u ^ 2 + (f - g) v ^ 2) :=
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hpair u v) (by positivity)).trans_eq
      (by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by ring)
  have hsum2 : (∑ u : V, ∑ v : V, w u v * ((f - g) u ^ 2 + (f - g) v ^ 2)) =
      ∑ u : V, (f - g) u ^ 2 * ∑ v : V, (w u v + w v u) := by
    have hsplit : (∑ u : V, ∑ v : V, w u v * ((f - g) u ^ 2 + (f - g) v ^ 2)) =
        (∑ u : V, ∑ v : V, w u v * (f - g) u ^ 2) +
          ∑ u : V, ∑ v : V, w u v * (f - g) v ^ 2 := by simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, Finset.sum_comm (f := fun u v ↦ w u v * (f - g) v ^ 2), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ ↦ by ring
  refine (hsum1.trans_eq hsum2).trans ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun u _ ↦ ?_
  exact (mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun x : V ↦ ∑ v : V, (w x v + w v x)) (Finset.mem_univ u))
    (sq_nonneg _)).trans_eq (mul_comm _ _)

/-- Reverse directed Poincaré inequality $\frac{1}{d_w(G)} \mathcal{E}^-_w(f) \le \|f - g\|_2^2$
for graphs with $d_w(G) > 0$ and monotone $g \in L^2(V)$. -/
theorem inv_maxTotalWeightedDeg_mul_dirEnergy_le_norm_sub_sq {w : V → V → ℝ}
    (hw : ∀ u v : V, 0 ≤ w u v) (hd : 0 < maxTotalWeightedDeg w) (f : UniformL2 V)
    {g : UniformL2 V} (hg : IsGraphMonotone w g) :
    (1 / maxTotalWeightedDeg w) * dirEnergy w f ≤ ‖f - g‖ ^ 2 := by
  rw [one_div, inv_mul_le_iff₀ hd]
  exact dirEnergy_le_maxTotalWeightedDeg_mul_norm_sub_sq hw f hg
end FiniteNonemptyGraph

end Papers.arxiv_2505_02685
