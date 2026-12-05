module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soufiane Atouani, Olivier Marchal, Julyan
   Arbel, "Optimal sub-Gaussian variance proxy for 3-mass distributions", arXiv:2510.06132,
   https://arxiv.org/abs/2510.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06132.BoundedSupport
public import Papers.arxiv_2510_06132.HalfLineMerged
public import Mathlib.Analysis.SpecialFunctions.Arcosh

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Order.IntermediateValue

/-!
# Symmetric 3-Mass Distributions: Phase Transition and Optimal Variance Proxy

Section 3.1 of `arXiv:2510.06132` (`TheoSymmetric3mass`, Eqs. `eq:sigma1`, `eq:sigma2`) on
`{-a, 0, a}` (`a > 0`, `0 < p ≤ 1/2`): scaling to `a = 1`, derivatives of `g_Y`, strict regime
`1/6 ≤ p ≤ 1/2`, and non-strict regime `0 < p < 1/6`.

## Formalization Notes

* `TheoSymmetric3mass` (`arxive.tex:325,346`) omits `a²` in `Var[X] = 2p`; restored as `2a²p`.
* `arxive.tex:272` writes `N_p(λ) ≥ 1` where `2p cosh λ + 1 - 2p ≥ 1` is intended; `arxive.tex:291`
  misstates `g'(λ₀)` (`< 0` near `2p`), whereas `g'(λ₀; σ₁²(p)) > 0` holds.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Topology Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_06132

section Scaling
private abbrev symmM (p : ℝ) : Measure ℝ := threeMassMeasure 1 p p
private lemma prob_symm {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    IsProbabilityMeasure (symmM p) := isProbabilityMeasure_threeMassMeasure hp0 hp0 (by linarith)
private lemma prob_symm16 {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) :
    p ≤ 1 / 2 ∧ IsProbabilityMeasure (symmM p) := ⟨by linarith, prob_symm hp0.le (by linarith)⟩
private lemma symmDenom_pos {p : ℝ} (hp0 : 0 ≤ p) (lam : ℝ) :
    0 < 2 * p * Real.cosh lam + 1 - 2 * p := by nlinarith [Real.one_le_cosh lam]
/-- Scaling `threeMassMeasure a p₁ p₂` by `c` yields `threeMassMeasure (c * a) p₁ p₂`. -/
lemma threeMassMeasure_map_const_mul (c a p₁ p₂ : ℝ) :
    (threeMassMeasure a p₁ p₂).map (fun x : ℝ ↦ c * x) = threeMassMeasure (c * a) p₁ p₂ := by
  have hm := measurable_const_mul c
  simp [threeMassMeasure_def, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm]
/-- Rescaling `X ~ threeMassMeasure a p₁ p₂` (`a ≠ 0`) to `threeMassMeasure 1 p₁ p₂`. -/
lemma hasLaw_inv_mul_threeMassMeasure_symm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a p₁ p₂ : ℝ} (ha : a ≠ 0) (hX : HasLaw X (threeMassMeasure a p₁ p₂) P) :
    HasLaw (fun ω ↦ a⁻¹ * X ω) (threeMassMeasure 1 p₁ p₂) P :=
  ⟨hX.aemeasurable.const_mul a⁻¹, by rw [← Function.comp_def _ X,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul a⁻¹).aemeasurable
      hX.aemeasurable, hX.map_eq, threeMassMeasure_map_const_mul, inv_mul_cancel₀ ha]⟩
/-- The symmetric 3-mass law `threeMassMeasure a p p` (`0 ≤ p ≤ 1/2`) is centered. -/
lemma integral_id_threeMassMeasure_symm (a : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    ∫ x, x ∂threeMassMeasure a p p = 0 := by
  have h := integral_threeMassMeasure (a := a) hp0 hp0 (by linarith) id; simp at h; linarith
/-- The variance of `threeMassMeasure a p p` (`0 ≤ p ≤ 1/2`) equals `2 * a ^ 2 * p`. -/
lemma variance_id_threeMassMeasure_symm (a : ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    Var[id; threeMassMeasure a p p] = 2 * a ^ 2 * p := by
  have := isProbabilityMeasure_threeMassMeasure (a := a) hp0 hp0 (by linarith)
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq, integral_id_threeMassMeasure_symm a hp0 hp1, sub_zero]
  rw [integral_threeMassMeasure (a := a) hp0 hp0 (by linarith) (fun x : ℝ ↦ x ^ 2)]; ring
private lemma symm_var1 {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) : Var[id; symmM p] = 2 * p := by
  simpa using variance_id_threeMassMeasure_symm 1 hp0 hp1
section LawReduction
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {a p : ℝ}
/-- Moments and scaling reduction `Y := a⁻¹ * X` for `HasLaw X (threeMassMeasure a p p) P`. -/
lemma symmThreeMass_moments_and_scaling (ha : a ≠ 0) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hX : HasLaw X (threeMassMeasure a p p) P) : P[X] = 0 ∧ Var[X; P] = 2 * a ^ 2 * p ∧
      HasLaw (fun ω ↦ a⁻¹ * X ω) (threeMassMeasure 1 p p) P ∧
      P[fun ω ↦ a⁻¹ * X ω] = 0 ∧ Var[fun ω ↦ a⁻¹ * X ω; P] = 2 * p :=
  let hY := hasLaw_inv_mul_threeMassMeasure_symm ha hX
  ⟨hX.integral_eq.trans (integral_id_threeMassMeasure_symm a hp0 hp1),
    hX.variance_eq.trans (variance_id_threeMassMeasure_symm a hp0 hp1), hY,
    hY.integral_eq.trans (integral_id_threeMassMeasure_symm 1 hp0 hp1),
    hY.variance_eq.trans (symm_var1 hp0 hp1)⟩
private lemma symm_scaling (ha : a ≠ 0) (hX : HasLaw X (threeMassMeasure a p p) P) :
    (X = fun ω ↦ a * (a⁻¹ * X ω) + 0) ∧ Integrable (fun ω ↦ a⁻¹ * X ω) P ∧
      IdentDistrib (fun ω ↦ a⁻¹ * X ω) id P (symmM p) :=
  let hY := hasLaw_inv_mul_threeMassMeasure_symm ha hX
  ⟨funext fun ω ↦ by simp [mul_inv_cancel_left₀ ha], hY.integrable (integrable_threeMassMeasure
    1 p p id), ⟨hY.aemeasurable, measurable_id.aemeasurable, by simp [hY.map_eq]⟩⟩
/-- Variance-proxy scaling equivalence for `threeMassMeasure a p p` (`a ≠ 0`). -/
lemma isVarianceProxy_symm_iff (ha : a ≠ 0) (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hX : HasLaw X (threeMassMeasure a p p) P) (s : ℝ) :
    IsVarianceProxy X P (a ^ 2 * s) ↔ IsVarianceProxy id (threeMassMeasure 1 p p) s :=
  have := prob_symm hp0 hp1
  have := isProbabilityMeasure_threeMassMeasure (a := a) hp0 hp0 (by linarith)
  have := hX.isProbabilityMeasure
  let ⟨hXeq, hYint, hid⟩ := symm_scaling ha hX
  (hXeq.symm ▸ isVarianceProxy_const_mul_add_iff hYint (b := 0) (v := s) ha).trans
    (isVarianceProxy_congr_identDistrib hid)
/-- Optimal variance proxy scaling for `threeMassMeasure a p p` (`a ≠ 0`). -/
lemma optimalVarianceProxy_symm_eq (ha : a ≠ 0) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) (hX : HasLaw X (threeMassMeasure a p p) P) :
    optimalVarianceProxy X P = a ^ 2 * optimalVarianceProxy id (threeMassMeasure 1 p p) :=
  have := prob_symm hp0 hp1
  have := isProbabilityMeasure_threeMassMeasure (a := a) hp0 hp0 (by linarith)
  have := hX.isProbabilityMeasure
  let ⟨hXeq, hYint, hid⟩ := symm_scaling ha hX
  (hXeq.symm ▸ optimalVarianceProxy_const_mul_add hYint (b := 0) ha).trans
    (congrArg (a ^ 2 * ·) (optimalVarianceProxy_congr_identDistrib hid))
/-- Strict sub-Gaussianity scaling invariance for `threeMassMeasure a p p` (`a ≠ 0`). -/
lemma isStrictlySubgaussian_symm_iff (ha : a ≠ 0) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) (hX : HasLaw X (threeMassMeasure a p p) P) :
    IsStrictlySubgaussian X P ↔ IsStrictlySubgaussian id (threeMassMeasure 1 p p) :=
  have := prob_symm hp0 hp1
  have := isProbabilityMeasure_threeMassMeasure (a := a) hp0 hp0 (by linarith)
  have := hX.isProbabilityMeasure
  let ⟨hXeq, hYint, hid⟩ := symm_scaling ha hX
  (hXeq.symm ▸ isStrictlySubgaussian_const_mul_add_iff hYint (b := 0) ha).trans
    (isStrictlySubgaussian_congr_identDistrib hid)
end LawReduction
/-- Explicit centered CGF of `threeMassMeasure 1 p p`. -/
lemma centeredCGF_threeMass_symm {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (lam : ℝ) :
    centeredCGF id (threeMassMeasure 1 p p) lam =
      Real.log (2 * p * Real.cosh lam + 1 - 2 * p) := by
  have hm0 : ∫ x : ℝ, x ∂symmM p = 0 := integral_id_threeMassMeasure_symm 1 hp0 hp1
  rw [centeredCGF_def, cgf, mgf]; simp only [id_eq, hm0, sub_zero]
  rw [integral_threeMassMeasure hp0 hp0 (by linarith) (fun x : ℝ ↦ Real.exp (lam * x)),
    Real.cosh_eq]; congr 1; simp only [mul_neg, mul_one, mul_zero, Real.exp_zero]; ring
/-- Explicit discrepancy function `g_Y(λ; s)` for `threeMassMeasure 1 p p`. -/
lemma gFun_threeMass_symm {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (s lam : ℝ) :
    gFun id (threeMassMeasure 1 p p) s lam =
      1 / 2 * lam ^ 2 * s - Real.log (2 * p * Real.cosh lam + 1 - 2 * p) := by
  rw [gFun_def, centeredCGF_threeMass_symm hp0 hp1 lam]
/-- Evenness of `gFun id (threeMassMeasure 1 p p) s` in `λ`. -/
lemma gFun_threeMass_symm_neg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (s lam : ℝ) :
    gFun id (threeMassMeasure 1 p p) s (-lam) = gFun id (threeMassMeasure 1 p p) s lam := by
  simp [gFun_threeMass_symm hp0 hp1]
/-- Bounded-support asymptotics for `threeMassMeasure 1 p p` (`0 ≤ p ≤ 1/2`). -/
lemma asymptInf_threeMass_symm {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (s : ℝ) :
    integrableExpSet (fun x ↦ id x - (threeMassMeasure 1 p p)[id]) (threeMassMeasure 1 p p) =
        Set.univ ∧ Tendsto (fun lam ↦ centeredCGF id (threeMassMeasure 1 p p) lam / lam ^ 2)
        (atBot ⊔ atTop) (𝓝 0) ∧ IsSubgaussian id (threeMassMeasure 1 p p) ∧
      Tendsto (iteratedDeriv 2 (gFun id (threeMassMeasure 1 p p) s)) (atBot ⊔ atTop) (𝓝 s) :=
  have := prob_symm hp0 hp1
  asymptInf_bounded measurable_id.aemeasurable ⟨1, ((hasLaw_threeMassMeasure_iff (a := 1)
    one_pos hp0 hp0 (by linarith)).mp (HasLaw.id (μ := symmM p))).2.1.mono fun x hx ↦ by
      rcases hx with rfl | rfl | rfl <;> norm_num⟩ s
private lemma contDiff_gFun_symm {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (s : ℝ) :
    ContDiff ℝ ⊤ (gFun id (symmM p) s) := contDiff_gFun (asymptInf_threeMass_symm hp0 hp1 s).1 s
/-- `s > 0` is a variance proxy for `threeMassMeasure 1 p p` iff `gFun ... s ≥ 0` on `[0, ∞)`. -/
lemma isVarianceProxy_threeMass_symm_iff_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    {s : ℝ} (hs : 0 < s) : IsVarianceProxy id (threeMassMeasure 1 p p) s ↔
      ∀ lam ≥ 0, 0 ≤ gFun id (threeMassMeasure 1 p p) s lam := by
  have := prob_symm hp0 hp1
  rw [isVarianceProxy_iff_gFun_nonneg (asymptInf_threeMass_symm hp0 hp1 s).1 hs]
  exact ⟨fun h lam _ ↦ h lam, fun h lam ↦ (le_total 0 lam).elim (h lam) fun hn ↦
    gFun_threeMass_symm_neg hp0 hp1 s lam ▸ h (-lam) (neg_nonneg.mpr hn)⟩
private lemma symm_vp_of_gFun_pos {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) {s : ℝ} (hs : 0 < s)
    (hpos : ∀ lam > 0, 0 < gFun id (symmM p) s lam) :
    (∀ lam ≠ 0, 0 < gFun id (symmM p) s lam) ∧ IsVarianceProxy id (symmM p) s :=
  have := prob_symm hp0 hp1
  have hall (l : ℝ) (hl : l ≠ 0) : 0 < gFun id (symmM p) s l := (lt_or_gt_of_ne hl).elim
    (fun hn ↦ gFun_threeMass_symm_neg hp0 hp1 s l ▸ hpos (-l) (neg_pos.mpr hn)) (hpos l)
  ⟨hall, (isVarianceProxy_threeMass_symm_iff_nonneg hp0 hp1 hs).mpr fun l hl ↦
    hl.eq_or_lt.elim (fun h ↦ by rw [← h, gFun_zero]) fun h ↦ (hall l h.ne').le⟩
end Scaling

section Derivatives
private lemma hasDerivAt_symmDenom (p lam : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * p * Real.cosh t + 1 - 2 * p) (2 * p * Real.sinh lam) lam := by
  simpa using (((hasDerivAt_cosh lam).const_mul (2 * p)).add_const 1).sub_const (2 * p)
private lemma symm_d2_eq {p s t : ℝ} :
    deriv (deriv (gFun id (symmM p) s)) t = iteratedDeriv 2 (gFun id (symmM p) s) t := by
  rw [← iteratedDeriv_one, ← iteratedDeriv_succ' (n := 1)]
/-- First derivative of `gFun id (threeMassMeasure 1 p p) s` with respect to `λ`. -/
lemma deriv_gFun_symm {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (s lam : ℝ) :
    deriv (gFun id (threeMassMeasure 1 p p) s) lam =
      lam * s - 2 * p * Real.sinh lam / (2 * p * Real.cosh lam + 1 - 2 * p) :=
  ((((hasDerivAt_pow 2 lam).const_mul (1 / 2 : ℝ)).mul_const s).congr_deriv (by ring) |>.fun_sub
    ((hasDerivAt_symmDenom p lam).log (symmDenom_pos hp0 lam).ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ gFun_threeMass_symm hp0 hp1 s t) |>.deriv
/-- Second derivative of `gFun id (threeMassMeasure 1 p p) s` with respect to `λ`. -/
lemma iteratedDeriv_two_gFun_symm {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (s lam : ℝ) :
    iteratedDeriv 2 (gFun id (threeMassMeasure 1 p p) s) lam = s + 2 * p *
      (2 * p * Real.cosh lam - Real.cosh lam - 2 * p) /
        (2 * p * Real.cosh lam + 1 - 2 * p) ^ 2 := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ t * s) s lam := by simpa using (hasDerivAt_id lam).mul_const s
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, funext (deriv_gFun_symm hp0 hp1 s),
    (hd1.fun_sub (((hasDerivAt_sinh lam).const_mul (2 * p)).fun_div (hasDerivAt_symmDenom p lam)
      (symmDenom_pos hp0 lam).ne')).deriv]
  field_simp [(symmDenom_pos hp0 lam).ne']
  linear_combination -4 * p ^ 2 * Real.cosh_sq_sub_sinh_sq lam
/-- Numerator `N_p(λ) = 4p² + 4p - 1 + 2p(1 - 2p) cosh λ` governing the sign of `g'''(λ; s)`. -/
def symmNp (p lam : ℝ) : ℝ := 4 * p ^ 2 + 4 * p - 1 + 2 * p * (1 - 2 * p) * Real.cosh lam
/-- Third derivative of `gFun id (threeMassMeasure 1 p p) s` with respect to `λ`. -/
lemma iteratedDeriv_three_gFun_symm {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (s lam : ℝ) :
    iteratedDeriv 3 (gFun id (threeMassMeasure 1 p p) s) lam =
      2 * p * Real.sinh lam * symmNp p lam / (2 * p * Real.cosh lam + 1 - 2 * p) ^ 3 := by
  have hd : HasDerivAt (fun t : ℝ ↦ s + 2 * p * (2 * p * Real.cosh t - Real.cosh t - 2 * p) /
      (2 * p * Real.cosh t + 1 - 2 * p) ^ 2) _ lam := (hasDerivAt_const lam s).fun_add
    ((((((hasDerivAt_cosh lam).const_mul (2 * p)).fun_sub (hasDerivAt_cosh lam)).sub_const
      (2 * p)).const_mul (2 * p)).fun_div ((hasDerivAt_symmDenom p lam).pow 2)
      (pow_ne_zero 2 (symmDenom_pos hp0 lam).ne'))
  rw [iteratedDeriv_succ (n := 2), funext (iteratedDeriv_two_gFun_symm hp0 hp1 s), hd.deriv]
  simp only [symmNp, Nat.add_one_sub_one, pow_one, zero_add]
  field_simp [(symmDenom_pos hp0 lam).ne']; ring
@[simp] lemma symmNp_zero (p : ℝ) : symmNp p 0 = 6 * p - 1 := by simp [symmNp]; ring
/-- `symmNp p` is strictly increasing on `[0, ∞)` whenever `0 < p < 1/2`. -/
lemma strictMonoOn_symmNp {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    StrictMonoOn (symmNp p) (Ici 0) := fun _ hx _ hy hxy ↦ by
  have hlt := Real.cosh_strictMonoOn hx hy hxy; simp only [symmNp]
  nlinarith [mul_pos (by positivity : 0 < 2 * p) (sub_pos.mpr (by linarith : 2 * p < 1))]
/-- At `λ = 0`, `iteratedDeriv 2 (gFun id (threeMassMeasure 1 p p) s) 0 = s - 2 * p`. -/
lemma iteratedDeriv_two_gFun_symm_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (s : ℝ) :
    iteratedDeriv 2 (gFun id (threeMassMeasure 1 p p) s) 0 = s - 2 * p := by
  rw [iteratedDeriv_two_gFun_symm hp0 hp1 s 0, Real.cosh_zero]; ring
private lemma symm_g1_monoOn {p s : ℝ} {S : Set ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hS : Convex ℝ S) (h2 : ∀ t ∈ interior S, 0 < iteratedDeriv 2 (gFun id (symmM p) s) t) :
    StrictMonoOn (deriv (gFun id (symmM p) s)) S :=
  strictMonoOn_of_deriv_pos hS ((contDiff_gFun_symm hp0 hp1 s).continuous_deriv
    (by simp)).continuousOn fun t ht ↦ symm_d2_eq ▸ h2 t ht
private lemma symm_g1_antiOn {p s : ℝ} {S : Set ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hS : Convex ℝ S) (h2 : ∀ t ∈ interior S, iteratedDeriv 2 (gFun id (symmM p) s) t < 0) :
    StrictAntiOn (deriv (gFun id (symmM p) s)) S :=
  strictAntiOn_of_deriv_neg hS ((contDiff_gFun_symm hp0 hp1 s).continuous_deriv
    (by simp)).continuousOn fun t ht ↦ symm_d2_eq ▸ h2 t ht
private lemma symm_g0_monoOn {p s : ℝ} {S : Set ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hS : Convex ℝ S) (h1 : ∀ t ∈ interior S, 0 < deriv (gFun id (symmM p) s) t) :
    StrictMonoOn (gFun id (symmM p) s) S :=
  strictMonoOn_of_deriv_pos hS (contDiff_gFun_symm hp0 hp1 s).continuous.continuousOn h1
private lemma symm_g1_neg_Ioc {p s b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hb : 0 < b)
    (h2 : ∀ t ∈ Ioo 0 b, iteratedDeriv 2 (gFun id (symmM p) s) t < 0) :
    ∀ t ∈ Ioc 0 b, deriv (gFun id (symmM p) s) t < 0 := fun _ ht ↦ have := prob_symm hp0 hp1
  (deriv_gFun_zero (asymptInf_threeMass_symm hp0 hp1 s).1 s) ▸ symm_g1_antiOn hp0 hp1
    (convex_Icc 0 b) (fun u hu ↦ h2 u (interior_Icc.subset hu)) ⟨le_rfl, hb.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
private lemma symm_g0_neg_Ioc {p s b : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (hb : 0 < b)
    (h1 : ∀ t ∈ Ioo 0 b, deriv (gFun id (symmM p) s) t < 0) :
    ∀ t ∈ Ioc 0 b, gFun id (symmM p) s t < 0 := fun _ ht ↦ have := prob_symm hp0 hp1
  (gFun_zero (X := id) (P := symmM p) s) ▸ strictAntiOn_of_deriv_neg (convex_Icc 0 b)
    (contDiff_gFun_symm hp0 hp1 s).continuous.continuousOn
    (fun u hu ↦ h1 u (interior_Icc.subset hu)) ⟨le_rfl, hb.le⟩ ⟨ht.1.le, ht.2⟩ ht.1
end Derivatives

section StrictRegime
/-- Boundary Rademacher case `p = 1/2`: strictly sub-Gaussian with `Var[X] = σ_opt² = a²`. -/
theorem symmThreeMass_rademacher {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a : ℝ} (ha : 0 < a)
    (hX : HasLaw X (threeMassMeasure a (1 / 2) (1 / 2)) P) :
    IsStrictlySubgaussian X P ∧ Var[X; P] = a ^ 2 ∧ optimalVarianceProxy X P = a ^ 2 := by
  have hp0 : (0 : ℝ) ≤ 1 / 2 := one_half_pos.le; have := prob_symm hp0 le_rfl
  have hvp1 : IsVarianceProxy id (symmM (1 / 2)) 1 :=
    (isVarianceProxy_threeMass_symm_iff_nonneg hp0 le_rfl one_pos).mpr fun lam _ ↦ by
      rw [gFun_threeMass_symm hp0 le_rfl]; norm_num
      exact (Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_exp_half_sq _)).trans_eq
        (by rw [Real.log_exp]; ring)
  have hopt1 : optimalVarianceProxy id (symmM (1 / 2)) = 1 := le_antisymm
    (csInf_le bddBelow_isVarianceProxy hvp1)
    (by linarith [symm_var1 hp0 le_rfl, variance_le_optimalVarianceProxy ⟨1, hvp1⟩])
  exact ⟨(isStrictlySubgaussian_symm_iff ha.ne' hp0 le_rfl hX).mpr
      ⟨⟨1, hvp1⟩, by rw [hopt1, symm_var1 hp0 le_rfl]; norm_num⟩,
    by rw [hX.variance_eq, variance_id_threeMassMeasure_symm a hp0 le_rfl]; ring,
    by rw [optimalVarianceProxy_symm_eq ha.ne' hp0 le_rfl hX, hopt1, mul_one]⟩
/-- For `1/6 ≤ p < 1/2` and `s ≥ 2p`, `gFun id (threeMassMeasure 1 p p) s > 0` on `ℝ \ {0}`. -/
lemma gFun_pos_of_ge_one_sixth {p : ℝ} (hp0 : 1 / 6 ≤ p) (hp1 : p < 1 / 2)
    {s : ℝ} (hs : 2 * p ≤ s) {lam : ℝ} (hlam : lam ≠ 0) :
    0 < gFun id (threeMassMeasure 1 p p) s lam := by
  have hp_pos : 0 < p := by linarith
  have := prob_symm hp_pos.le hp1.le
  suffices ∀ x > 0, 0 < gFun id (symmM p) s x from (lt_or_gt_of_ne hlam).elim
    (fun hn ↦ gFun_threeMass_symm_neg hp_pos.le hp1.le s lam ▸ this (-lam) (neg_pos.mpr hn))
    (this lam)
  have h2_mono : StrictMonoOn (iteratedDeriv 2 (gFun id (symmM p) s)) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) ((contDiff_gFun_symm hp_pos.le hp1.le s)
      |>.continuous_iteratedDeriv 2 (by simp)).continuousOn fun t ht ↦ by
        rw [← iteratedDeriv_succ (n := 2), iteratedDeriv_three_gFun_symm hp_pos.le hp1.le]
        have ht' : 0 < t := interior_Ici.subset ht
        exact div_pos (mul_pos (mul_pos (by positivity) (Real.sinh_pos_iff.mpr ht'))
          ((by rw [symmNp_zero]; linarith : 0 ≤ symmNp p 0).trans_lt
            (strictMonoOn_symmNp hp_pos hp1 le_rfl ht'.le ht')))
          (pow_pos (symmDenom_pos hp_pos.le t) 3)
  have hasy := asymptInf_threeMass_symm hp_pos.le hp1.le s
  exact prop01Zeros_no_zero_pos hasy.1 hasy.2.1 (by linarith [symm_var1 hp_pos.le hp1.le])
    fun t ht ↦ ((by rw [iteratedDeriv_two_gFun_symm_zero hp_pos.le hp1.le]; linarith :
      0 ≤ iteratedDeriv 2 (gFun id (symmM p) s) 0).trans_lt (h2_mono le_rfl ht.le ht)).ne'
/-- Strictly sub-Gaussian regime `1/6 ≤ p < 1/2`: `optimalVarianceProxy X P = Var[X] = 2a²p`. -/
theorem symmThreeMass_strict_of_ge_one_sixth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a p : ℝ} (ha : 0 < a) (hp0 : 1 / 6 ≤ p)
    (hp1 : p < 1 / 2) (hX : HasLaw X (threeMassMeasure a p p) P) :
    IsStrictlySubgaussian X P ∧ Var[X; P] = 2 * a ^ 2 * p ∧
      optimalVarianceProxy X P = 2 * a ^ 2 * p := by
  have hp_pos : 0 < p := by linarith
  have := prob_symm hp_pos.le hp1.le
  have hvp := (symm_vp_of_gFun_pos hp_pos.le hp1.le (by positivity) fun lam hlam ↦
    gFun_pos_of_ge_one_sixth hp0 hp1 le_rfl hlam.ne').2
  have hopt1 : optimalVarianceProxy id (symmM p) = 2 * p := le_antisymm
    (csInf_le bddBelow_isVarianceProxy hvp)
    (by linarith [symm_var1 hp_pos.le hp1.le, variance_le_optimalVarianceProxy ⟨2 * p, hvp⟩])
  exact ⟨(isStrictlySubgaussian_symm_iff ha.ne' hp_pos.le hp1.le hX).mpr
      ⟨⟨2 * p, hvp⟩, hopt1.trans (symm_var1 hp_pos.le hp1.le).symm⟩,
    by rw [hX.variance_eq, variance_id_threeMassMeasure_symm a hp_pos.le hp1.le],
    by rw [optimalVarianceProxy_symm_eq ha.ne' hp_pos.le hp1.le hX, hopt1]; ring⟩
end StrictRegime

section NonStrictSetup
/-- Inflection threshold `λ₀(p) = arcosh((1 - 4p - 4p²) / (2p(1 - 2p)))` for `0 < p < 1/6`. -/
def symmLambdaZero (p : ℝ) : ℝ := Real.arcosh ((1 - 4 * p - 4 * p ^ 2) / (2 * p * (1 - 2 * p)))
/-- Upper variance-proxy bound `σ₁²(p) = (1 - 2p)² / (4(1 - 4p))` for `0 < p < 1/6`. -/
def symmSigmaOneSq (p : ℝ) : ℝ := (1 - 2 * p) ^ 2 / (4 * (1 - 4 * p))
/-- First positive zero `λ₁(s)` of `g''(·; s)` on `(0, λ₀)` for `0 < p < 1/6`. -/
def symmLambda1 (p s : ℝ) : ℝ := Real.arcosh (((1 - 2 * p) * (1 - 2 * s) -
  Real.sqrt ((1 - 2 * p) ^ 2 - 4 * (1 - 4 * p) * s)) / (4 * p * s))
/-- Second positive zero `λ₂(s)` of `g''(·; s)` on `(λ₀, ∞)` for `0 < p < 1/6`. -/
def symmLambda2 (p s : ℝ) : ℝ := Real.arcosh (((1 - 2 * p) * (1 - 2 * s) +
  Real.sqrt ((1 - 2 * p) ^ 2 - 4 * (1 - 4 * p) * s)) / (4 * p * s))
/-- Positivity of `symmLambdaZero p` for `0 < p < 1/6`. -/
lemma symmLambdaZero_pos {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) : 0 < symmLambdaZero p :=
  Real.arcosh_pos ((one_lt_div (by nlinarith)).mpr (by linarith))
/-- Hyperbolic cosine of `symmLambdaZero p`. -/
lemma cosh_symmLambdaZero {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) :
    Real.cosh (symmLambdaZero p) = (1 - 4 * p - 4 * p ^ 2) / (2 * p * (1 - 2 * p)) :=
  Real.cosh_arcosh ((one_le_div (by nlinarith)).mpr (by linarith))
/-- Sign of `symmNp p` for `0 < p < 1/6`: zero at `λ₀`, `< 0` on `[0, λ₀)`, `> 0` on `(λ₀, ∞)`. -/
lemma symmNp_sign_lt_one_sixth {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) :
    symmNp p (symmLambdaZero p) = 0 ∧ (∀ lam ∈ Ico 0 (symmLambdaZero p), symmNp p lam < 0) ∧
      (∀ lam ∈ Ioi (symmLambdaZero p), 0 < symmNp p lam) :=
  have h0 : symmNp p (symmLambdaZero p) = 0 := by
    rw [symmNp, cosh_symmLambdaZero hp0 hp16, mul_div_cancel₀ _ (by nlinarith)]; ring
  have hm := strictMonoOn_symmNp hp0 (by linarith); have hl0 := symmLambdaZero_pos hp0 hp16
  ⟨h0, fun _ h ↦ h0 ▸ hm h.1 hl0.le h.2, fun _ h ↦ h0 ▸ hm hl0.le (hl0.le.trans h.le) h⟩
/-- Sign of `g'''(·; s)` for `0 < p < 1/6`: `< 0` on `(0, λ₀)`, `0` at `λ₀`, `> 0` on `(λ₀, ∞)`. -/
lemma iteratedDeriv_three_gFun_sign_lt_one_sixth {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) (s : ℝ) :
    iteratedDeriv 3 (gFun id (threeMassMeasure 1 p p) s) (symmLambdaZero p) = 0 ∧
      (∀ lam ∈ Ioo 0 (symmLambdaZero p),
        iteratedDeriv 3 (gFun id (threeMassMeasure 1 p p) s) lam < 0) ∧
      (∀ lam ∈ Ioi (symmLambdaZero p),
        0 < iteratedDeriv 3 (gFun id (threeMassMeasure 1 p p) s) lam) :=
  let ⟨hz, hneg, hpos⟩ := symmNp_sign_lt_one_sixth hp0 hp16
  have h3 (t : ℝ) := iteratedDeriv_three_gFun_symm hp0.le (prob_symm16 hp0 hp16).1 s t
  ⟨by rw [h3, hz, mul_zero, zero_div], fun _ h ↦ h3 _ ▸ div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos (by positivity) (Real.sinh_pos_iff.mpr h.1))
      (hneg _ ⟨h.1.le, h.2⟩)) (pow_pos (symmDenom_pos hp0.le _) 3),
    fun _ h ↦ h3 _ ▸ div_pos (mul_pos (mul_pos (by positivity) (Real.sinh_pos_iff.mpr
      ((symmLambdaZero_pos hp0 hp16).trans h))) (hpos _ h)) (pow_pos (symmDenom_pos hp0.le _) 3)⟩
/-- Monotonicity of `g''(·; s)` on `[0, λ₀]` (decreasing) and `[λ₀, ∞)` (increasing). -/
lemma iteratedDeriv_two_gFun_mono_lt_one_sixth {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) (s : ℝ) :
    StrictAntiOn (iteratedDeriv 2 (gFun id (threeMassMeasure 1 p p) s))
        (Icc 0 (symmLambdaZero p)) ∧
      StrictMonoOn (iteratedDeriv 2 (gFun id (threeMassMeasure 1 p p) s))
        (Ici (symmLambdaZero p)) :=
  have hc2 := (contDiff_gFun_symm hp0.le (by linarith) s).continuous_iteratedDeriv 2 (by simp)
  let ⟨_, h3n, h3p⟩ := iteratedDeriv_three_gFun_sign_lt_one_sixth hp0 hp16 s
  ⟨strictAntiOn_of_deriv_neg (convex_Icc 0 (symmLambdaZero p)) hc2.continuousOn fun t ht ↦ by
      rw [← iteratedDeriv_succ (n := 2)]; exact h3n t (interior_Icc.subset ht),
    strictMonoOn_of_deriv_pos (convex_Ici (symmLambdaZero p)) hc2.continuousOn fun t ht ↦ by
      rw [← iteratedDeriv_succ (n := 2)]; exact h3p t (interior_Ici.subset ht)⟩
/-- For `0 < p < 1/6`, `2 * p < symmSigmaOneSq p < 1 / 2`. -/
lemma symmSigmaOneSq_bounds {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) :
    2 * p < symmSigmaOneSq p ∧ symmSigmaOneSq p < 1 / 2 :=
  have h14 : 0 < 4 * (1 - 4 * p) := by linarith
  ⟨by rw [symmSigmaOneSq, lt_div_iff₀ h14]; linarith [sq_pos_of_pos (by linarith : 0 < 1 - 6 * p)],
    by rw [symmSigmaOneSq, div_lt_iff₀ h14]; nlinarith⟩
/-- Evaluation `g''(λ₀; s) = s - σ₁²(p)` for `0 < p < 1/6`. -/
lemma iteratedDeriv_two_gFun_symmLambdaZero {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) (s : ℝ) :
    iteratedDeriv 2 (gFun id (threeMassMeasure 1 p p) s) (symmLambdaZero p) =
      s - symmSigmaOneSq p := by
  set c₀ := Real.cosh (symmLambdaZero p)
  have hc0 : 2 * p * (1 - 2 * p) * c₀ = 1 - 4 * p - 4 * p ^ 2 := by
    dsimp only [c₀]; rw [cosh_symmLambdaZero hp0 hp16, mul_div_cancel₀ _ (by nlinarith)]
  rw [iteratedDeriv_two_gFun_symm hp0.le (by linarith), symmSigmaOneSq, sub_eq_add_neg]; congr 1
  rw [← neg_div, div_eq_div_iff (pow_ne_zero 2 (symmDenom_pos hp0.le _).ne') (by linarith)]
  linear_combination (2 * p * (1 - 2 * p) * c₀ - (1 - 4 * p - 4 * p ^ 2)) * hc0
/-- For `0 < p < 1/6` and `s ≥ σ₁²(p)`, `s` is a variance proxy and `gFun > 0` on `ℝ \ {0}`. -/
lemma isVarianceProxy_of_symmSigmaOneSq_le {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6)
    {s : ℝ} (hs : symmSigmaOneSq p ≤ s) :
    (∀ lam ≠ 0, 0 < gFun id (threeMassMeasure 1 p p) s lam) ∧
      IsVarianceProxy id (threeMassMeasure 1 p p) s := by
  obtain ⟨hp_le, _⟩ := prob_symm16 hp0 hp16; have hl0 := symmLambdaZero_pos hp0 hp16
  obtain ⟨hanti, hmono⟩ := iteratedDeriv_two_gFun_mono_lt_one_sixth hp0 hp16 s
  have hm : 0 ≤ iteratedDeriv 2 (gFun id (symmM p) s) (symmLambdaZero p) :=
    (iteratedDeriv_two_gFun_symmLambdaZero hp0 hp16 s).symm ▸ sub_nonneg.mpr hs
  exact symm_vp_of_gFun_pos hp0.le hp_le (by linarith [(symmSigmaOneSq_bounds hp0 hp16).1])
    fun lam hlam ↦ (deriv_pos_and_gFun_pos_of_secondDeriv_nonneg
      (asymptInf_threeMass_symm hp0.le hp_le s).1 (symm_var1 hp0.le hp_le ▸
        ((symmSigmaOneSq_bounds hp0 hp16).1.trans_le hs)) (fun t ht ↦ (le_total t
          (symmLambdaZero p)).elim (fun h ↦ hm.trans (hanti.antitoneOn ⟨ht.le, h⟩
            ⟨hl0.le, le_rfl⟩ h)) fun h ↦ hm.trans (hmono.monotoneOn le_rfl h h)) lam hlam).2
private lemma symm_two_mul_neg_Ioc {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) :
    ∀ lam ∈ Ioc 0 (symmLambdaZero p), deriv (gFun id (symmM p) (2 * p)) lam < 0 ∧
      gFun id (symmM p) (2 * p) lam < 0 :=
  have hp_le := (prob_symm16 hp0 hp16).1; have hl0 := symmLambdaZero_pos hp0 hp16
  have h1 := symm_g1_neg_Ioc hp0.le hp_le hl0 fun t ht ↦
    (by rw [iteratedDeriv_two_gFun_symm_zero hp0.le hp_le, sub_self] :
      iteratedDeriv 2 (gFun id (symmM p) (2 * p)) 0 = 0) ▸ (iteratedDeriv_two_gFun_mono_lt_one_sixth
      hp0 hp16 (2 * p)).1 ⟨le_rfl, hl0.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  fun lam h ↦ ⟨h1 lam h, symm_g0_neg_Ioc hp0.le hp_le hl0
    (fun t ht ↦ h1 t (Ioo_subset_Ioc_self ht)) lam h⟩
/-- For `0 < p < 1/6`, `gFun, g' < 0` on `(0, λ₀]` at `2p`, `¬ IsStrictlySubgaussian X P`, and
`2a²p < optimalVarianceProxy X P ≤ a² σ₁²(p)`. -/
lemma not_isStrictlySubgaussian_of_lt_one_sixth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a p : ℝ} (ha : 0 < a) (hp0 : 0 < p)
    (hp16 : p < 1 / 6) (hX : HasLaw X (threeMassMeasure a p p) P) :
    (∀ lam ∈ Ioc 0 (symmLambdaZero p), deriv (gFun id (threeMassMeasure 1 p p) (2 * p)) lam < 0 ∧
        gFun id (threeMassMeasure 1 p p) (2 * p) lam < 0) ∧
      ¬ IsVarianceProxy id (threeMassMeasure 1 p p) (2 * p) ∧ ¬ IsStrictlySubgaussian X P ∧
      2 * a ^ 2 * p < optimalVarianceProxy X P ∧
      optimalVarianceProxy X P ≤ a ^ 2 * symmSigmaOneSq p := by
  obtain ⟨hp_le, _⟩ := prob_symm16 hp0 hp16
  have hneg := symm_two_mul_neg_Ioc hp0 hp16; have hl0 := symmLambdaZero_pos hp0 hp16
  have hnvp : ¬ IsVarianceProxy id (symmM p) (2 * p) := fun hvp ↦ by
    linarith [(isVarianceProxy_threeMass_symm_iff_nonneg hp0.le hp_le (by positivity)).mp hvp
      (symmLambdaZero p) hl0.le, (hneg (symmLambdaZero p) ⟨hl0, le_rfl⟩).2]
  have hsub1 := (asymptInf_threeMass_symm hp0.le hp_le (2 * p)).2.2.1
  have hopt_gt1 : 2 * p < optimalVarianceProxy id (symmM p) := lt_of_le_of_ne
    (by linarith [symm_var1 hp0.le hp_le, variance_le_optimalVarianceProxy hsub1]) fun heq ↦
    hnvp ((optimalVarianceProxy_le_iff_of_pos hsub1 (by positivity)).mp heq.symm.le)
  have hopt_le1 : optimalVarianceProxy id (symmM p) ≤ symmSigmaOneSq p :=
    csInf_le bddBelow_isVarianceProxy (isVarianceProxy_of_symmSigmaOneSq_le hp0 hp16 le_rfl).2
  have hoptX := optimalVarianceProxy_symm_eq ha.ne' hp0.le hp_le hX
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha.ne'
  have hns : ¬ IsStrictlySubgaussian X P := fun hs ↦ by
    have h1 := ((isStrictlySubgaussian_symm_iff ha.ne' hp0.le hp_le hX).mp hs).2
    have h2 := symm_var1 hp0.le hp_le
    linarith
  exact ⟨hneg, hnvp, hns, by rw [hoptX]; nlinarith, by rw [hoptX]; nlinarith⟩
private lemma iteratedDeriv_two_gFun_symm_factor {p s : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6)
    (hs_lo : 0 < s) (hs_hi : s ≤ symmSigmaOneSq p) (lam : ℝ) :
    let Δ := (1 - 2 * p) ^ 2 - 4 * (1 - 4 * p) * s
    let c₁ := ((1 - 2 * p) * (1 - 2 * s) - Real.sqrt Δ) / (4 * p * s)
    let c₂ := ((1 - 2 * p) * (1 - 2 * s) + Real.sqrt Δ) / (4 * p * s)
    iteratedDeriv 2 (gFun id (symmM p) s) lam = 4 * p ^ 2 * s *
      (Real.cosh lam - c₁) * (Real.cosh lam - c₂) / (2 * p * Real.cosh lam + 1 - 2 * p) ^ 2 := by
  dsimp only; set Δ := (1 - 2 * p) ^ 2 - 4 * (1 - 4 * p) * s; set A := (1 - 2 * p) * (1 - 2 * s)
  have hΔ : 0 ≤ Δ := by
    have hm := mul_le_mul_of_nonneg_left hs_hi (by linarith : 0 ≤ 4 * (1 - 4 * p))
    rw [symmSigmaOneSq, mul_div_cancel₀ _ (by linarith)] at hm; linarith
  rw [iteratedDeriv_two_gFun_symm hp0.le (by linarith), show 4 * p ^ 2 * s *
    (Real.cosh lam - (A - Real.sqrt Δ) / (4 * p * s)) *
      (Real.cosh lam - (A + Real.sqrt Δ) / (4 * p * s)) =
    4 * p ^ 2 * s * ((Real.cosh lam - A / (4 * p * s)) ^ 2 - (Real.sqrt Δ) ^ 2 / (4 * p * s) ^ 2)
    by ring, Real.sq_sqrt hΔ]
  dsimp only [A, Δ]; field_simp [hp0.ne', hs_lo.ne', (symmDenom_pos hp0.le lam).ne']; ring
private lemma symm_root_args_ordering {p s : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6)
    (hs_lo : 2 * p ≤ s) (hs_hi : s ≤ symmSigmaOneSq p) :
    let Δ := (1 - 2 * p) ^ 2 - 4 * (1 - 4 * p) * s
    let c₁ := ((1 - 2 * p) * (1 - 2 * s) - Real.sqrt Δ) / (4 * p * s)
    let c₂ := ((1 - 2 * p) * (1 - 2 * s) + Real.sqrt Δ) / (4 * p * s)
    (1 : ℝ) ≤ c₁ ∧ (2 * p < s → (1 : ℝ) < c₁) ∧ c₁ ≤ Real.cosh (symmLambdaZero p) ∧
      Real.cosh (symmLambdaZero p) ≤ c₂ ∧ (s < symmSigmaOneSq p →
        c₁ < Real.cosh (symmLambdaZero p) ∧ Real.cosh (symmLambdaZero p) < c₂) := by
  dsimp only; set Δ := (1 - 2 * p) ^ 2 - 4 * (1 - 4 * p) * s; set c₀ := Real.cosh (symmLambdaZero p)
  set c₁ := ((1 - 2 * p) * (1 - 2 * s) - Real.sqrt Δ) / (4 * p * s)
  set c₂ := ((1 - 2 * p) * (1 - 2 * s) + Real.sqrt Δ) / (4 * p * s)
  have hs_pos : 0 < s := by linarith
  have hps : 0 < 4 * p * s := by positivity
  have hm : 4 * (1 - 4 * p) * s ≤ (1 - 2 * p) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hs_hi (by linarith : 0 ≤ 4 * (1 - 4 * p))
    rwa [symmSigmaOneSq, mul_div_cancel₀ _ (by linarith)] at h
  have hL : 0 < (1 - 2 * p) * (1 - 2 * s) - 4 * p * s := by
    nlinarith [mul_pos (by linarith : 0 < 1 - 2 * p) (by linarith : 0 < 1 - 6 * p)]
  have hdiff : ((1 - 2 * p) * (1 - 2 * s) - 4 * p * s) ^ 2 - Δ = 4 * s * (s - 2 * p) := by
    dsimp only [Δ]; ring
  have hc12 : c₁ ≤ c₂ := div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg Δ]) hps.le
  have hfact := iteratedDeriv_two_gFun_symm_factor hp0 hp16 hs_pos hs_hi (symmLambdaZero p)
  rw [iteratedDeriv_two_gFun_symmLambdaZero hp0 hp16] at hfact
  have hprod_eq : 4 * p ^ 2 * s * ((c₀ - c₁) * (c₀ - c₂)) =
      (s - symmSigmaOneSq p) * (2 * p * c₀ + 1 - 2 * p) ^ 2 := by
    linear_combination -(eq_div_iff (sq_pos_of_pos (symmDenom_pos hp0.le _)).ne' |>.mp hfact)
  have h4 : 0 < 4 * p ^ 2 * s := by positivity
  have hnp : (c₀ - c₁) * (c₀ - c₂) ≤ 0 := by nlinarith
  refine ⟨(le_div_iff₀ hps).mpr <| by
      linarith [Real.sqrt_le_iff.mpr ⟨hL.le, show Δ ≤ _ by nlinarith⟩],
    fun _ ↦ (lt_div_iff₀ hps).mpr <| by
      linarith [(Real.sqrt_lt' hL).mpr (show Δ < _ by nlinarith)],
    by nlinarith, by nlinarith, fun _ ↦ ?_⟩
  have hden_sq : 0 < (2 * p * c₀ + 1 - 2 * p) ^ 2 := sq_pos_of_pos (symmDenom_pos hp0.le _)
  have hng : (c₀ - c₁) * (c₀ - c₂) < 0 := by nlinarith
  exact ⟨by nlinarith, by nlinarith⟩
/-- Ordering `0 ≤ symmLambda1 p s ≤ symmLambdaZero p ≤ symmLambda2 p s` and `cosh` evaluations. -/
lemma symmLambda1_symmLambda2_props {p s : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6)
    (hs_lo : 2 * p ≤ s) (hs_hi : s ≤ symmSigmaOneSq p) :
    Real.cosh (symmLambda1 p s) = ((1 - 2 * p) * (1 - 2 * s) -
        Real.sqrt ((1 - 2 * p) ^ 2 - 4 * (1 - 4 * p) * s)) / (4 * p * s) ∧
      Real.cosh (symmLambda2 p s) = ((1 - 2 * p) * (1 - 2 * s) +
        Real.sqrt ((1 - 2 * p) ^ 2 - 4 * (1 - 4 * p) * s)) / (4 * p * s) ∧
      0 ≤ symmLambda1 p s ∧ (2 * p < s → 0 < symmLambda1 p s) ∧
      symmLambda1 p s ≤ symmLambdaZero p ∧ symmLambdaZero p ≤ symmLambda2 p s ∧
      (s < symmSigmaOneSq p →
        symmLambda1 p s < symmLambdaZero p ∧ symmLambdaZero p < symmLambda2 p s) :=
  let ⟨hc1_ge, hc1_gt, hc1_c0, hc0_c2, hstrict⟩ := symm_root_args_ordering hp0 hp16 hs_lo hs_hi
  have hc1_pos := zero_lt_one.trans_le hc1_ge
  have hc2_pos := zero_lt_one.trans_le (hc1_ge.trans (hc1_c0.trans hc0_c2))
  have hl0_eq := (Real.arcosh_cosh (symmLambdaZero_pos hp0 hp16).le).symm
  ⟨Real.cosh_arcosh hc1_ge, Real.cosh_arcosh (hc1_ge.trans (hc1_c0.trans hc0_c2)),
    Real.arcosh_nonneg hc1_ge, fun h ↦ Real.arcosh_pos (hc1_gt h),
    by rw [symmLambda1, hl0_eq]; exact (Real.arcosh_le_arcosh hc1_pos (Real.cosh_pos _)).mpr hc1_c0,
    by rw [symmLambda2, hl0_eq]; exact (Real.arcosh_le_arcosh (Real.cosh_pos _) hc2_pos).mpr hc0_c2,
    fun h ↦ by rw [symmLambda1, symmLambda2, hl0_eq]; exact
      ⟨(Real.arcosh_lt_arcosh hc1_pos (Real.cosh_pos _)).mpr (hstrict h).1,
        (Real.arcosh_lt_arcosh (Real.cosh_pos _) hc2_pos).mpr (hstrict h).2⟩⟩
/-- Explicit zeros and sign intervals of `g''(·; s)` on `(0, ∞)` for `2p ≤ s < σ₁²(p)`. -/
lemma iteratedDeriv_two_gFun_zeros_and_sign {p s : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6)
    (hs_lo : 2 * p ≤ s) (hs_hi : s < symmSigmaOneSq p) :
    iteratedDeriv 2 (gFun id (threeMassMeasure 1 p p) s) (symmLambda1 p s) = 0 ∧
      iteratedDeriv 2 (gFun id (threeMassMeasure 1 p p) s) (symmLambda2 p s) = 0 ∧
      (∀ lam ∈ Ico 0 (symmLambda1 p s),
        0 < iteratedDeriv 2 (gFun id (threeMassMeasure 1 p p) s) lam) ∧
      (∀ lam ∈ Ioo (symmLambda1 p s) (symmLambda2 p s),
        iteratedDeriv 2 (gFun id (threeMassMeasure 1 p p) s) lam < 0) ∧
      (∀ lam ∈ Ioi (symmLambda2 p s),
        0 < iteratedDeriv 2 (gFun id (threeMassMeasure 1 p p) s) lam) ∧
      (∀ lam > 0, iteratedDeriv 2 (gFun id (threeMassMeasure 1 p p) s) lam = 0 ↔
        lam = symmLambda1 p s ∨ lam = symmLambda2 p s) := by
  obtain ⟨hc1, hc2, hl1_nn, _, _, _, hstrict⟩ :=
    symmLambda1_symmLambda2_props hp0 hp16 hs_lo hs_hi.le
  let l₁ := symmLambda1 p s; let l₂ := symmLambda2 p s; have hs_pos : 0 < s := by linarith
  have hl12 : l₁ < l₂ := (hstrict hs_hi).1.trans (hstrict hs_hi).2
  have hl2_nn : 0 ≤ l₂ := hl1_nn.trans hl12.le; have h4 : 0 < 4 * p ^ 2 * s := by positivity
  have hfac (lam : ℝ) : iteratedDeriv 2 (gFun id (symmM p) s) lam = 4 * p ^ 2 * s *
      (Real.cosh lam - Real.cosh l₁) * (Real.cosh lam - Real.cosh l₂) /
        (2 * p * Real.cosh lam + 1 - 2 * p) ^ 2 := by
    rw [hc1, hc2]; exact iteratedDeriv_two_gFun_symm_factor hp0 hp16 hs_pos hs_hi.le lam
  have hcs {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) := Real.cosh_strictMonoOn hx (hx.trans hxy.le) hxy
  have hpos_of {lam : ℝ} (h : 0 < (Real.cosh lam - Real.cosh l₁) *
      (Real.cosh lam - Real.cosh l₂)) :=
    (hfac lam).symm ▸ div_pos (by rw [mul_assoc]; exact mul_pos h4 h)
      (sq_pos_of_pos (symmDenom_pos hp0.le _))
  have hp1 (lam : ℝ) (h : lam ∈ Ico 0 l₁) := hpos_of (mul_pos_of_neg_of_neg
    (sub_neg.mpr (hcs h.1 h.2)) (sub_neg.mpr (hcs h.1 (h.2.trans hl12))))
  have hn12 (lam : ℝ) (h : lam ∈ Ioo l₁ l₂) := (hfac lam).symm ▸ div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (mul_pos h4 (sub_pos.mpr (hcs hl1_nn h.1)))
      (sub_neg.mpr (hcs (hl1_nn.trans h.1.le) h.2))) (sq_pos_of_pos (symmDenom_pos hp0.le lam))
  have hp2 (lam : ℝ) (h : lam ∈ Ioi l₂) :=
    hpos_of (mul_pos (sub_pos.mpr (hcs hl1_nn (hl12.trans h))) (sub_pos.mpr (hcs hl2_nn h)))
  exact ⟨by simp [hfac, l₁, l₂], by simp [hfac, l₁, l₂], hp1, hn12, hp2, fun lam hlam ↦
    ⟨fun heq ↦ (lt_trichotomy lam l₁).elim (fun h1 ↦ absurd heq (hp1 lam ⟨hlam.le, h1⟩).ne')
      fun h1 ↦ h1.elim Or.inl fun h1 ↦ (lt_trichotomy lam l₂).elim (fun h2 ↦
        absurd heq (hn12 lam ⟨h1, h2⟩).ne) fun h2 ↦ h2.elim Or.inr fun h2 ↦
          absurd heq (hp2 lam h2).ne', by rintro (rfl | rfl) <;> simp [hfac, l₁, l₂]⟩⟩
private lemma symm_atMostTwoZeros {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) (s : ℝ) :
    ∃ z₁ z₂ : ℝ, ∀ lam > 0, iteratedDeriv 2 (gFun id (symmM p) s) lam = 0 →
      lam = z₁ ∨ lam = z₂ := by
  classical
  obtain ⟨hanti, hmono⟩ := iteratedDeriv_two_gFun_mono_lt_one_sixth hp0 hp16 s
  let f := iteratedDeriv 2 (gFun id (symmM p) s)
  refine ⟨if h : ∃ z ∈ Ioc 0 (symmLambdaZero p), f z = 0 then h.choose else 0,
    if h : ∃ z ∈ Ici (symmLambdaZero p), f z = 0 then h.choose else 0, fun lam hl he ↦ ?_⟩
  rcases le_or_gt lam (symmLambdaZero p) with hle | hgt
  · left; split_ifs with h'
    · exact hanti.injOn ⟨hl.le, hle⟩ ⟨h'.choose_spec.1.1.le, h'.choose_spec.1.2⟩
        (he.trans h'.choose_spec.2.symm)
    · exact absurd ⟨lam, ⟨hl, hle⟩, he⟩ h'
  · right; split_ifs with h'
    · exact hmono.injOn hgt.le h'.choose_spec.1 (he.trans h'.choose_spec.2.symm)
    · exact absurd ⟨lam, hgt.le, he⟩ h'
end NonStrictSetup

section SigmaTwoAndCrit
/-- Positivity of `g'(λ₀; σ₁²(p))` for `0 < p < 1/6`. -/
lemma deriv_gFun_symmSigmaOneSq_symmLambdaZero_pos {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) :
    0 < deriv (gFun id (threeMassMeasure 1 p p) (symmSigmaOneSq p)) (symmLambdaZero p) :=
  have hp_le := (prob_symm16 hp0 hp16).1; have := (prob_symm16 hp0 hp16).2
  have hl0 := symmLambdaZero_pos hp0 hp16
  (deriv_gFun_zero (asymptInf_threeMass_symm hp0.le hp_le (symmSigmaOneSq p)).1 _) ▸
    symm_g1_monoOn hp0.le hp_le (convex_Icc 0 (symmLambdaZero p)) (fun _ ht ↦
      ((iteratedDeriv_two_gFun_symmLambdaZero hp0 hp16 _).trans (sub_self _)) ▸
      (iteratedDeriv_two_gFun_mono_lt_one_sixth hp0 hp16 _).1 ⟨(interior_Icc.subset ht).1.le,
        (interior_Icc.subset ht).2.le⟩ ⟨hl0.le, le_rfl⟩ (interior_Icc.subset ht).2)
      ⟨le_rfl, hl0.le⟩ ⟨hl0.le, le_rfl⟩ hl0
private lemma symmLambda1_two_mul {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) :
    symmLambda1 p (2 * p) = 0 := by
  rw [symmLambda1, show (1 - 2 * p) ^ 2 - 4 * (1 - 4 * p) * (2 * p) = (1 - 6 * p) ^ 2 by ring,
    Real.sqrt_sq (by linarith), show ((1 - 2 * p) * (1 - 2 * (2 * p)) - (1 - 6 * p)) /
      (4 * p * (2 * p)) = 1 by field_simp [hp0.ne']; ring, Real.arcosh_zero]
private lemma symmLambda2_symmSigmaOneSq {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) :
    symmLambda2 p (symmSigmaOneSq p) = symmLambdaZero p := by
  have hs1 : 0 < symmSigmaOneSq p := by linarith [(symmSigmaOneSq_bounds hp0 hp16).1]
  have hs1_eq : 4 * (1 - 4 * p) * symmSigmaOneSq p = (1 - 2 * p) ^ 2 := by
    rw [symmSigmaOneSq, mul_div_cancel₀ _ (by linarith)]
  rw [symmLambda2, show (1 - 2 * p) ^ 2 - 4 * (1 - 4 * p) * symmSigmaOneSq p = 0 by linarith,
    Real.sqrt_zero, add_zero, show (1 - 2 * p) * (1 - 2 * symmSigmaOneSq p) /
      (4 * p * symmSigmaOneSq p) = Real.cosh (symmLambdaZero p) by
    rw [cosh_symmLambdaZero hp0 hp16, div_eq_div_iff (by positivity) (by nlinarith)]
    linear_combination -2 * p * hs1_eq, Real.arcosh_cosh (symmLambdaZero_pos hp0 hp16).le]
private lemma symm_two_mul_g1_neg_lam2 {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) :
    0 < symmLambda2 p (2 * p) ∧
      (∀ lam ∈ Ioc 0 (symmLambda2 p (2 * p)), deriv (gFun id (symmM p) (2 * p)) lam < 0) ∧
      (∀ lam ∈ Ioi (symmLambda2 p (2 * p)),
        0 < iteratedDeriv 2 (gFun id (symmM p) (2 * p)) lam) := by
  have hs_lt := (symmSigmaOneSq_bounds hp0 hp16).1
  obtain ⟨_, _, _, hn12, hp2, _⟩ := iteratedDeriv_two_gFun_zeros_and_sign hp0 hp16 le_rfl hs_lt
  have hl2 : 0 < symmLambda2 p (2 * p) := (symmLambdaZero_pos hp0 hp16).trans
    ((symmLambda1_symmLambda2_props hp0 hp16 le_rfl hs_lt.le).2.2.2.2.2.2 hs_lt).2
  rw [symmLambda1_two_mul hp0 hp16] at hn12
  exact ⟨hl2, symm_g1_neg_Ioc hp0.le (by linarith) hl2 hn12, hp2⟩
private def symmF2 (p s : ℝ) : ℝ := deriv (gFun id (symmM p) s) (symmLambda2 p s)
private lemma symmF2_eq_zero_iff {p s : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6)
    (hs_lo : 2 * p < s) (hs_hi : s < symmSigmaOneSq p) : symmF2 p s = 0 ↔
      s = 2 * p * Real.sinh (symmLambda2 p s) /
        (symmLambda2 p s * (2 * p * Real.cosh (symmLambda2 p s) + 1 - 2 * p)) := by
  have hl2 : 0 < symmLambda2 p s := (symmLambdaZero_pos hp0 hp16).trans
    ((symmLambda1_symmLambda2_props hp0 hp16 hs_lo.le hs_hi.le).2.2.2.2.2.2 hs_hi).2
  have hden := (symmDenom_pos hp0.le (symmLambda2 p s)).ne'
  rw [symmF2, deriv_gFun_symm hp0.le (by linarith), sub_eq_zero]
  exact ⟨fun h ↦ by have h1 := (eq_div_iff hden).mp h; field_simp [hl2.ne', hden]; linarith,
    fun h ↦ by nth_rw 2 [h]; field_simp [hl2.ne', hden]⟩
private lemma symmF2_strictMonoOn {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) :
    StrictMonoOn (symmF2 p) (Icc (2 * p) (symmSigmaOneSq p)) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
  have hs₁_lt : s₁ < symmSigmaOneSq p := hlt.trans_le hs₂.2
  obtain ⟨_, _, _, hn12, hp2, _⟩ := iteratedDeriv_two_gFun_zeros_and_sign hp0 hp16 hs₁.1 hs₁_lt
  have hl0_1 := (symmLambda1_symmLambda2_props hp0 hp16 hs₁.1 hs₁_lt.le).2.2.2.2
  have hl0_2 := (symmLambda1_symmLambda2_props hp0 hp16 hs₂.1 hs₂.2).2.2.2.2.2.1
  have hmin : symmF2 p s₁ ≤ deriv (gFun id (symmM p) s₁) (symmLambda2 p s₂) :=
    (le_total (symmLambda2 p s₂) (symmLambda2 p s₁)).elim
      (fun hle ↦ (symm_g1_antiOn hp0.le (by linarith) (convex_Icc _ _) fun t ht ↦
        hn12 t (interior_Icc.subset ht)).antitoneOn ⟨hl0_1.1.trans hl0_2, hle⟩
        ⟨hl0_1.1.trans hl0_1.2.1, le_rfl⟩ hle)
      (fun hge ↦ (symm_g1_monoOn hp0.le (by linarith) (convex_Ici _) fun t ht ↦
        hp2 t (interior_Ici.subset ht)).monotoneOn le_rfl hge hge)
  have hdiff : deriv (gFun id (symmM p) s₁) (symmLambda2 p s₂) < symmF2 p s₂ := by
    rw [symmF2, deriv_gFun_symm hp0.le (by linarith), deriv_gFun_symm hp0.le (by linarith)]
    nlinarith [(symmLambdaZero_pos hp0 hp16).trans_le hl0_2]
  exact hmin.trans_lt hdiff
/-- Existence and uniqueness of `σ₂²(p) ∈ (2p, σ₁²(p))` solving Eq. (`eq:sigma2`). -/
theorem existsUnique_symmSigmaTwoSq {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) :
    ∃! s₂ : ℝ, 2 * p < s₂ ∧ s₂ < symmSigmaOneSq p ∧
      s₂ = 2 * p * Real.sinh (symmLambda2 p s₂) /
        (symmLambda2 p s₂ * (2 * p * Real.cosh (symmLambda2 p s₂) + 1 - 2 * p)) := by
  have hp_le := (prob_symm16 hp0 hp16).1
  have hcont_lam2 : ContinuousOn (symmLambda2 p) (Icc (2 * p) (symmSigmaOneSq p)) :=
    Real.continuousOn_arcosh.comp (ContinuousOn.div (ContinuousOn.add (by fun_prop)
      (ContinuousOn.sqrt (by fun_prop))) (by fun_prop) fun s hs ↦
      (mul_pos (by positivity) (by linarith [hs.1])).ne') fun s hs ↦
      let ⟨h1, _, h2, h3, _⟩ := symm_root_args_ordering hp0 hp16 hs.1 hs.2
      h1.trans (h2.trans h3)
  have hcont_F₂ : ContinuousOn (symmF2 p) (Icc (2 * p) (symmSigmaOneSq p)) :=
    ContinuousOn.congr ((hcont_lam2.mul continuousOn_id).sub (ContinuousOn.div
      ((Real.continuous_sinh.comp_continuousOn hcont_lam2).const_mul _)
      (((Real.continuous_cosh.comp_continuousOn hcont_lam2).const_mul _ |>.add_const _).sub
        continuousOn_const) fun s _ ↦ (symmDenom_pos hp0.le _).ne'))
      fun s _ ↦ deriv_gFun_symm hp0.le hp_le _ _
  have hs_lt := (symmSigmaOneSq_bounds hp0 hp16).1; obtain ⟨hl2, hneg, _⟩ :=
    symm_two_mul_g1_neg_lam2 hp0 hp16
  have hhi_gt : 0 < symmF2 p (symmSigmaOneSq p) := by
    simpa [symmF2, symmLambda2_symmSigmaOneSq hp0 hp16] using
      deriv_gFun_symmSigmaOneSq_symmLambdaZero_pos hp0 hp16
  obtain ⟨s₂, hs₂_mem, hs₂_eq⟩ := intermediate_value_Icc hs_lt.le hcont_F₂
    ⟨(hneg _ ⟨hl2, le_rfl⟩).le, hhi_gt.le⟩
  have hs₂_gt : 2 * p < s₂ := lt_of_le_of_ne hs₂_mem.1 fun h ↦ by
    have := hneg _ ⟨hl2, le_rfl⟩; rw [← h, symmF2] at hs₂_eq; linarith
  have hs₂_lt : s₂ < symmSigmaOneSq p := lt_of_le_of_ne hs₂_mem.2 fun h ↦ by linarith [h ▸ hs₂_eq]
  exact ⟨s₂, ⟨hs₂_gt, hs₂_lt, (symmF2_eq_zero_iff hp0 hp16 hs₂_gt hs₂_lt).mp hs₂_eq⟩,
    fun s' ⟨hs'1, hs'2, hs'_eq⟩ ↦ (symmF2_strictMonoOn hp0 hp16).injOn ⟨hs'1.le, hs'2.le⟩ hs₂_mem
      (((symmF2_eq_zero_iff hp0 hp16 hs'1 hs'2).mpr hs'_eq).trans hs₂_eq.symm)⟩
/-- The upper bound `σ₂²(p) ∈ (2p, σ₁²(p))` for `0 < p < 1/6`. -/
def symmSigmaTwoSq (p : ℝ) : ℝ :=
  if hp : 0 < p ∧ p < 1 / 6 then Classical.choose (existsUnique_symmSigmaTwoSq hp.1 hp.2).exists
  else 0
/-- Specification of `symmSigmaTwoSq p` for `0 < p < 1/6`. -/
lemma symmSigmaTwoSq_spec {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) :
    2 * p < symmSigmaTwoSq p ∧ symmSigmaTwoSq p < symmSigmaOneSq p ∧
      symmSigmaTwoSq p = 2 * p * Real.sinh (symmLambda2 p (symmSigmaTwoSq p)) /
        (symmLambda2 p (symmSigmaTwoSq p) *
          (2 * p * Real.cosh (symmLambda2 p (symmSigmaTwoSq p)) + 1 - 2 * p)) := by
  rw [symmSigmaTwoSq]; split_ifs with hp
  · exact Classical.choose_spec (existsUnique_symmSigmaTwoSq hp.1 hp.2).exists
  · exact False.elim (hp ⟨hp0, hp16⟩)
/-- Every `s ≥ σ₂²(p)` is a variance proxy for `threeMassMeasure 1 p p`. -/
lemma isVarianceProxy_of_symmSigmaTwoSq_le {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6)
    {s : ℝ} (hs : symmSigmaTwoSq p ≤ s) :
    (∀ lam ≠ 0, 0 < gFun id (threeMassMeasure 1 p p) s lam) ∧
      IsVarianceProxy id (threeMassMeasure 1 p p) s := by
  rcases le_or_gt (symmSigmaOneSq p) s with hs1 | hs1
  · exact isVarianceProxy_of_symmSigmaOneSq_le hp0 hp16 hs1
  obtain ⟨hs₂_gt, hs₂_lt, hs₂_eq⟩ := symmSigmaTwoSq_spec hp0 hp16
  have hs_gt : 2 * p < s := hs₂_gt.trans_le hs; obtain ⟨hp_le, _⟩ := prob_symm16 hp0 hp16
  obtain ⟨_, _, hp1, hn12, hp2, _⟩ := iteratedDeriv_two_gFun_zeros_and_sign hp0 hp16 hs_gt.le hs1
  obtain ⟨_, _, hl1_nn, hl1_pos, _, _, hstrict⟩ :=
    symmLambda1_symmLambda2_props hp0 hp16 hs_gt.le hs1.le
  let l₁ := symmLambda1 p s; let l₂ := symmLambda2 p s
  have hl12 : l₁ < l₂ := (hstrict hs1).1.trans (hstrict hs1).2
  have hl2_pos : 0 < l₂ := (hl1_pos hs_gt).trans hl12
  have hdl2_nn : 0 ≤ deriv (gFun id (symmM p) s) l₂ :=
    ((symmF2_eq_zero_iff hp0 hp16 hs₂_gt hs₂_lt).mpr hs₂_eq) ▸
      (symmF2_strictMonoOn hp0 hp16).monotoneOn ⟨hs₂_gt.le, hs₂_lt.le⟩ ⟨hs_gt.le, hs1.le⟩ hs
  have hd_pos {t : ℝ} (ht : 0 < t) (hne : t ≠ l₂) : 0 < deriv (gFun id (symmM p) s) t :=
    (le_total t l₁).elim
      (fun h1 ↦ (deriv_gFun_zero (asymptInf_threeMass_symm hp0.le hp_le s).1 s) ▸
        symm_g1_monoOn hp0.le hp_le (convex_Icc 0 l₁) (fun u hu ↦ hp1 u (Ioo_subset_Ico_self
          (interior_Icc.subset hu))) ⟨le_rfl, hl1_nn⟩ ⟨ht.le, h1⟩ ht)
      fun h1 ↦ (lt_or_gt_of_ne hne).elim
        (fun h2 ↦ hdl2_nn.trans_lt (symm_g1_antiOn hp0.le hp_le (convex_Icc _ _)
          (fun u hu ↦ hn12 u (interior_Icc.subset hu)) ⟨h1, h2.le⟩ ⟨hl12.le, le_rfl⟩ h2))
        fun h2 ↦ hdl2_nn.trans_lt (symm_g1_monoOn hp0.le hp_le (convex_Ici _)
          (fun u hu ↦ hp2 u (interior_Ici.subset hu)) le_rfl h2.le h2)
  have h02 := symm_g0_monoOn hp0.le hp_le (convex_Icc 0 l₂) fun t ht ↦
    hd_pos (interior_Icc.subset ht).1 (interior_Icc.subset ht).2.ne
  have hgt0 {lam : ℝ} (h1 : 0 < lam) (h2 : lam ≤ l₂) : 0 < gFun id (symmM p) s lam := by
    simpa [gFun_zero] using h02 ⟨le_rfl, hl2_pos.le⟩ ⟨h1.le, h2⟩ h1
  exact symm_vp_of_gFun_pos hp0.le hp_le (by linarith) fun lam hlam ↦ (le_total lam l₂).elim
    (hgt0 hlam) fun hge ↦ (hgt0 hl2_pos le_rfl).trans_le ((symm_g0_monoOn hp0.le hp_le
      (convex_Ici l₂) fun t ht ↦ hd_pos (hl2_pos.trans (interior_Ici.subset ht))
        (interior_Ici.subset ht).ne').monotoneOn le_rfl hge hge)
/-- For `0 < p < 1/6`, `a ^ 2 * symmSigmaTwoSq p` bounds `optimalVarianceProxy X P` above. -/
lemma optimalVarianceProxy_le_symmSigmaTwoSq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a p : ℝ} (ha : 0 < a) (hp0 : 0 < p)
    (hp16 : p < 1 / 6) (hX : HasLaw X (threeMassMeasure a p p) P) :
    optimalVarianceProxy X P ≤ a ^ 2 * symmSigmaTwoSq p := by
  rw [optimalVarianceProxy_symm_eq ha.ne' hp0.le (by linarith) hX]
  exact mul_le_mul_of_nonneg_left (csInf_le bddBelow_isVarianceProxy
    (isVarianceProxy_of_symmSigmaTwoSq_le hp0 hp16 le_rfl).2) (sq_nonneg a)
/-- Equivalence between the coupled system `g = 0 = g'` and the closed-form system for `λ ≠ 0`. -/
lemma symmCrit_system_iff_closedForm {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    {lam s : ℝ} (hlam : lam ≠ 0) :
    (gFun id (threeMassMeasure 1 p p) s lam = 0 ∧
        deriv (gFun id (threeMassMeasure 1 p p) s) lam = 0) ↔
      (s = 2 * p * Real.sinh lam / (lam * (2 * p * Real.cosh lam + 1 - 2 * p)) ∧
        p * lam * Real.sinh lam - (1 - 2 * p + 2 * p * Real.cosh lam) *
          Real.log (1 - 2 * p + 2 * p * Real.cosh lam) = 0) := by
  set D : ℝ := 2 * p * Real.cosh lam + 1 - 2 * p; have hden : D ≠ 0 := (symmDenom_pos hp0 lam).ne'
  rw [gFun_threeMass_symm hp0 hp1, deriv_gFun_symm hp0 hp1,
    show 1 - 2 * p + 2 * p * Real.cosh lam = D by dsimp only [D]; ring]
  change (1 / 2 * lam ^ 2 * s - Real.log D = 0 ∧ lam * s - 2 * p * Real.sinh lam / D = 0) ↔ _
  refine ⟨fun ⟨hg, hd⟩ ↦ ?_, fun ⟨hs, heq⟩ ↦ ⟨?_, by rw [hs, sub_eq_zero]; field_simp [hlam, hden]⟩⟩
  · have hs : s = 2 * p * Real.sinh lam / (lam * D) := by
      have h1 := (eq_div_iff hden).mp (sub_eq_zero.mp hd); field_simp [hlam, hden]; linarith
    exact ⟨hs, (div_eq_zero_iff.mp (by rw [← hg, hs]; field_simp [hlam, hden])).resolve_right hden⟩
  · rw [hs, show 1 / 2 * lam ^ 2 * (2 * p * Real.sinh lam / (lam * D)) - Real.log D =
      (p * lam * Real.sinh lam - D * Real.log D) / D by field_simp [hlam, hden], heq, zero_div]
private lemma symmCrit_unique_pos {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) {lam₁ s₁ lam₂ s₂ : ℝ}
    (hl₁ : 0 < lam₁) (hs₁ : 0 < s₁) (hg₁ : gFun id (symmM p) s₁ lam₁ = 0)
    (hd₁ : deriv (gFun id (symmM p) s₁) lam₁ = 0) (hl₂ : 0 < lam₂) (hs₂ : 0 < s₂)
    (hg₂ : gFun id (symmM p) s₂ lam₂ = 0) (hd₂ : deriv (gFun id (symmM p) s₂) lam₂ = 0) :
    lam₁ = lam₂ ∧ s₁ = s₂ := by
  obtain ⟨hp_le, _⟩ := prob_symm16 hp0 hp16
  obtain ⟨hexp, ho, _⟩ := asymptInf_threeMass_symm hp0.le hp_le (2 * p)
  have hgt2p (lam s : ℝ) (hl : 0 < lam) (hs : 0 < s) (hg : gFun id (symmM p) s lam = 0)
      (hd : deriv (gFun id (symmM p) s) lam = 0) : Var[id; symmM p] < s := by
    rcases lt_trichotomy s (2 * p) with hlt | rfl | hgt
    · exact False.elim (lemmaNumber2_repaired_pos hexp ho hs
        (by linarith [symm_var1 hp0.le hp_le]) (symm_atMostTwoZeros hp0 hp16 s) ⟨lam, hl, hg, hd⟩)
    · obtain ⟨_, hneg, hp2⟩ := symm_two_mul_g1_neg_lam2 hp0 hp16
      have hl2_lt : symmLambda2 p (2 * p) < lam := not_le.mp fun hle ↦ (hneg lam ⟨hl, hle⟩).ne hd
      linarith [symm_g0_neg_Ioc hp0.le hp_le hl (fun t ht ↦ (le_or_gt t _).elim
        (fun hle ↦ hneg t ⟨ht.1, hle⟩) fun hgt ↦ hd ▸ symm_g1_monoOn hp0.le hp_le (convex_Ici _)
          (fun u hu ↦ hp2 u (interior_Ici.subset hu)) hgt.le hl2_lt.le ht.2) lam ⟨hl, le_rfl⟩]
    · linarith [symm_var1 hp0.le hp_le]
  exact (lemmaNumber_repaired_pos hexp ho fun t _ ↦ symm_atMostTwoZeros hp0 hp16 t).1
    lam₁ s₁ lam₂ s₂ hl₁ (hgt2p lam₁ s₁ hl₁ hs₁ hg₁ hd₁) hg₁ hd₁
    hl₂ (hgt2p lam₂ s₂ hl₂ hs₂ hg₂ hd₂) hg₂ hd₂
/-- Existence, uniqueness, closed form, and optimality of `(λ_c, s_c)` for `0 < p < 1/6`. -/
theorem existsUnique_symmCrit_pos {p : ℝ} (hp0 : 0 < p) (hp16 : p < 1 / 6) :
    ∃! pair : ℝ × ℝ, 0 < pair.1 ∧ 0 < pair.2 ∧
      gFun id (threeMassMeasure 1 p p) pair.2 pair.1 = 0 ∧
      deriv (gFun id (threeMassMeasure 1 p p) pair.2) pair.1 = 0 ∧
      symmLambdaZero p < pair.1 ∧ 2 * p < pair.2 ∧ pair.2 < symmSigmaOneSq p ∧
      optimalVarianceProxy id (threeMassMeasure 1 p p) = pair.2 ∧
      pair.2 = 2 * p * Real.sinh pair.1 / (pair.1 * (2 * p * Real.cosh pair.1 + 1 - 2 * p)) ∧
      p * pair.1 * Real.sinh pair.1 - (1 - 2 * p + 2 * p * Real.cosh pair.1) *
        Real.log (1 - 2 * p + 2 * p * Real.cosh pair.1) = 0 ∧
      (∀ lam > 0, p * lam * Real.sinh lam - (1 - 2 * p + 2 * p * Real.cosh lam) *
        Real.log (1 - 2 * p + 2 * p * Real.cosh lam) = 0 → lam = pair.1) := by
  obtain ⟨hp_le, _⟩ := prob_symm16 hp0 hp16; have hl0 := symmLambdaZero_pos hp0 hp16
  have hvar : Var[id; symmM p] = 2 * p := symm_var1 hp0.le hp_le
  obtain ⟨hexp, ho, _⟩ := asymptInf_threeMass_symm hp0.le hp_le (2 * p)
  have hg2p_neg := (symm_two_mul_neg_Ioc hp0 hp16 (symmLambdaZero p) ⟨hl0, le_rfl⟩).2
  let ε : ℝ := (-gFun id (symmM p) (2 * p) (symmLambdaZero p)) / (symmLambdaZero p) ^ 2
  have hε_pos : 0 < ε := div_pos (neg_pos.mpr hg2p_neg) (sq_pos_of_pos hl0)
  have hs0_neg : gFun id (symmM p) (2 * p + ε) (symmLambdaZero p) < 0 := by
    simp only [ε, gFun_def] at hg2p_neg ⊢; field_simp [hl0.ne']; linarith
  obtain ⟨lc, hlc_pos, hlc_crit, hsc_gt⟩ := exists_pos_critLambda_gt_of_neg_pos hexp ho
    (by linarith) ⟨symmLambdaZero p, hl0, hs0_neg⟩
  set sc : ℝ := deriv (centeredCGF id (symmM p)) lc / lc
  have hsc_gt2p : 2 * p < sc := by linarith
  rw [mem_critLambdaSet_iff] at hlc_crit
  have hg_lc : gFun id (symmM p) sc lc = 0 := by
    have h1 := hlc_crit.2.1; rw [gFun_def]; dsimp only [sc] at *; field_simp [hlc_pos.ne'] at h1 ⊢
    linarith
  have hd_lc : deriv (gFun id (symmM p) sc) lc = 0 := by
    rw [deriv_gFun hexp sc lc]; dsimp only [sc]; field_simp [hlc_pos.ne']; ring
  have hsc_lt1 : sc < symmSigmaOneSq p := not_le.mp fun hge ↦
    ((isVarianceProxy_of_symmSigmaOneSq_le hp0 hp16 hge).1 lc hlc_pos.ne').ne' hg_lc
  have h2_all (t : ℝ) (_ : Var[id; symmM p] < t) := symm_atMostTwoZeros hp0 hp16 t
  obtain ⟨hz1, hz2, _⟩ := iteratedDeriv_two_gFun_zeros_and_sign hp0 hp16 hsc_gt2p.le hsc_lt1
  obtain ⟨_, _, _, hl1_pos, _, _, hstrict⟩ :=
    symmLambda1_symmLambda2_props hp0 hp16 hsc_gt2p.le hsc_lt1.le
  have hl0_lt_lc := (hstrict hsc_lt1).2.trans ((lemmaNumber_pointwise_pos hexp ho
    (hvar ▸ hsc_gt2p) (h2_all sc (hvar ▸ hsc_gt2p)) lc hlc_pos ⟨hg_lc, hd_lc⟩).2.2.2
    (symmLambda1 p sc) (symmLambda2 p sc) (hl1_pos hsc_gt2p)
    ((hstrict hsc_lt1).1.trans (hstrict hsc_lt1).2) hz1 hz2)
  have hiff := ((lemmaNumber_repaired_pos hexp ho h2_all).2.1 lc sc hlc_pos (hvar ▸ hsc_gt2p)
    hg_lc hd_lc).2.2
  have hvp_sc : IsVarianceProxy id (symmM p) sc :=
    (isVarianceProxy_threeMass_symm_iff_nonneg hp0.le hp_le (by linarith)).mpr
      ((hiff sc (hvar ▸ hsc_gt2p.le)).mpr le_rfl)
  have hopt_eq : optimalVarianceProxy id (symmM p) = sc := le_antisymm
    (csInf_le bddBelow_isVarianceProxy hvp_sc) (le_csInf ⟨sc, hvp_sc⟩ fun t ht ↦
      (hiff t (hvar ▸ variance_le_of_isVarianceProxy ht)).mp fun x hx ↦
        (isVarianceProxy_threeMass_symm_iff_nonneg hp0.le hp_le ht.1).mp ht x hx)
  have hcf := (symmCrit_system_iff_closedForm hp0.le hp_le hlc_pos.ne').mp ⟨hg_lc, hd_lc⟩
  exact ⟨(lc, sc), ⟨hlc_pos, by linarith, hg_lc, hd_lc, hl0_lt_lc, hsc_gt2p, hsc_lt1, hopt_eq,
    hcf.1, hcf.2, fun lam hlam heq ↦
      let ⟨hg, hd⟩ := (symmCrit_system_iff_closedForm hp0.le hp_le hlam.ne').mpr ⟨rfl, heq⟩
      (symmCrit_unique_pos hp0 hp16 hlam (div_pos (mul_pos (by positivity)
        (Real.sinh_pos_iff.mpr hlam)) (mul_pos hlam (symmDenom_pos hp0.le lam)))
        hg hd hlc_pos (by linarith) hg_lc hd_lc).1⟩,
    fun ⟨_, _⟩ ⟨hl, hs, hg, hd, _⟩ ↦
      let ⟨e1, e2⟩ := symmCrit_unique_pos hp0 hp16 hl hs hg hd hlc_pos (by linarith) hg_lc hd_lc
      Prod.ext e1 e2⟩
/-- Optimal variance proxy classification for `X ~ threeMassMeasure a p p` (`a > 0`, `0 < p < 1/2`),
covering the strict (`1/6 ≤ p < 1/2`) and non-strict (`0 < p < 1/6`) regimes. -/
theorem theoSymmetric3mass {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a p : ℝ} (ha : 0 < a) (hp0 : 0 < p)
    (hp1 : p < 1 / 2) (hX : HasLaw X (threeMassMeasure a p p) P) :
    (1 / 6 ≤ p → IsStrictlySubgaussian X P ∧ Var[X; P] = 2 * a ^ 2 * p ∧
        optimalVarianceProxy X P = 2 * a ^ 2 * p) ∧
      (p < 1 / 6 → ¬ IsStrictlySubgaussian X P ∧ Var[X; P] = 2 * a ^ 2 * p ∧
        ∃! pair : ℝ × ℝ, 0 < pair.1 ∧ 0 < pair.2 ∧
          symmLambdaZero p < pair.1 ∧ 2 * p < pair.2 ∧ pair.2 < symmSigmaOneSq p ∧
          gFun id (threeMassMeasure 1 p p) pair.2 pair.1 = 0 ∧
          deriv (gFun id (threeMassMeasure 1 p p) pair.2) pair.1 = 0 ∧
          pair.2 = 2 * p * Real.sinh pair.1 /
            (pair.1 * (2 * p * Real.cosh pair.1 + 1 - 2 * p)) ∧
          p * pair.1 * Real.sinh pair.1 - (1 - 2 * p + 2 * p * Real.cosh pair.1) *
            Real.log (1 - 2 * p + 2 * p * Real.cosh pair.1) = 0 ∧
          (∀ lam > 0, p * lam * Real.sinh lam - (1 - 2 * p + 2 * p * Real.cosh lam) *
            Real.log (1 - 2 * p + 2 * p * Real.cosh lam) = 0 → lam = pair.1) ∧
          optimalVarianceProxy X P = a ^ 2 * pair.2 ∧
          2 * a ^ 2 * p < optimalVarianceProxy X P ∧
          optimalVarianceProxy X P < a ^ 2 * symmSigmaOneSq p) :=
  ⟨fun hge ↦ symmThreeMass_strict_of_ge_one_sixth ha hge hp1 hX, fun hp16 ↦
    have hp_le := hp1.le; have hns := not_isStrictlySubgaussian_of_lt_one_sixth ha hp0 hp16 hX
    have hoptX := optimalVarianceProxy_symm_eq ha.ne' hp0.le hp_le hX
    let ⟨⟨lc, sc⟩, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, _⟩ :=
      existsUnique_symmCrit_pos hp0 hp16
    have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha.ne'
    ⟨hns.2.2.1, by rw [hX.variance_eq, variance_id_threeMassMeasure_symm a hp0.le hp_le],
      (lc, sc), ⟨h1, h2, h5, h6, h7, h3, h4, h9, h10, h11, by rw [hoptX, h8],
        hns.2.2.2.1, by rw [hoptX, h8]; nlinarith⟩, fun ⟨lam, s⟩ ⟨hl, hs, _, _, _, hg, hd, _⟩ ↦
        let ⟨e1, e2⟩ := symmCrit_unique_pos hp0 hp16 hl hs hg hd h1 h2 h3 h4; Prod.ext e1 e2⟩⟩
end SigmaTwoAndCrit

end Papers.arxiv_2510_06132
