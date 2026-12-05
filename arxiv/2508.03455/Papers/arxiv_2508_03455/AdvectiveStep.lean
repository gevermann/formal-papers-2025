module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Takemura, "Error estimates of fully
   semi-Lagrangian schemes for diffusive conservation laws", arXiv:2508.03455,
   https://arxiv.org/abs/2508.03455. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03455.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.Contracting
import Papers.arxiv_2508_03455.PeriodicSobolev

/-!
# Implicit Advective Operator: Fixed Point, Regularity, and $L^2$ Stability

This module proves contraction fixed-point existence and uniqueness, $C^{s-1}$ regularity
bootstrapping, first-derivative $W^{1,\infty}(\mathbb{T})$ bounds, backward characteristic
bijectivity, and $L^2(\mathbb{T})$ Jacobian pullback stability for the implicit advective
semi-Lagrangian operator $\mathcal{S}_{\Delta t}^{\mathrm{A}}$ in `arXiv:2508.03455v2` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_03455.isAdvectiveFixedPoint_advectiveStep_of_lt`,
  `Papers.arxiv_2508_03455.advectiveStep_eq_of_isAdvectiveFixedPoint_of_lt`: contraction
  fixed-point existence and global uniqueness.
* `Papers.arxiv_2508_03455.sobolevSeminormT_one_top_advectiveStep_le_one_add`,
  `Papers.arxiv_2508_03455.sobolevSeminormT_one_top_advectiveStep_le`,
  `Papers.arxiv_2508_03455.mul_sobolevSeminormT_one_top_advectiveStep_le_half`,
  `Papers.arxiv_2508_03455.deriv_approxCharLift_advectiveStep_mem_Icc`,
  `Papers.arxiv_2508_03455.bijective_approxChar_advectiveStep`: $C^{s-1}$ bootstrap,
  $W^{1,\infty}(\mathbb{T})$ derivative bounds, and characteristic bijectivity.
* `Papers.arxiv_2508_03455.memLp_two_comp_approxChar_advectiveStep`,
  `Papers.arxiv_2508_03455.lpNormT_two_comp_approxChar_advectiveStep_le`,
  `Papers.arxiv_2508_03455.lpNormT_two_advectiveStep_le`: $L^2(\mathbb{T})$ Jacobian pullback
  and stability.

## Source correspondence

* Source file: `FSL_main.tex` (`arXiv:2508.03455v2`),
  Section 2.3 and Appendix A.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03455

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

/-! ### 1. Contraction fixed point, $C^{s-1}$ bootstrap, and characteristic bijectivity -/

/-- Downward monotonicity of finite-order `ContDiff` regularity on $\mathbb{R}$. -/
theorem contDiff_of_le_nat (m : ℕ) {n : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ (n : ℕ) g)
    (h : m ≤ n) : ContDiff ℝ (m : ℕ) g := hg.of_le (by exact_mod_cast h)

/-- $W^{s,\infty}(\mathbb{R})$ functions with $1 \le s$ are $C^{s-1}(\mathbb{R})$. -/
theorem contDiff_of_memWInftyR {s : ℕ} (hs : 1 ≤ s) {f : ℝ → ℝ} (hf : MemWInftyR s f) :
    ContDiff ℝ (s - 1 : ℕ) f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs; simpa using ((memWInftyR_succ_iff m f).mp hf).1

/-- Iterated derivatives of order $j$ of a $C^{m+j}$ function are $C^m$. -/
theorem contDiff_iteratedDeriv_nat {j m : ℕ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ (m + j : ℕ) g) : ContDiff ℝ (m : ℕ) (iteratedDeriv j g) := by
  have hc : ∀ i, iteratedDeriv i (iteratedDeriv j g) = iteratedDeriv (i + j) g := fun i ↦ by
    ext x; simp [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  rw [contDiff_nat_iff_iteratedDeriv] at hg ⊢
  exact ⟨fun i hi ↦ hc i ▸ hg.1 (i + j) (by omega), fun i hi ↦ hc i ▸ hg.2 (i + j) (by omega)⟩

/-- Pointwise first-derivative bound on `periodicLift v` by $|v|_{1,\infty}$. -/
theorem abs_deriv_vL_le {s : ℕ} (hs : 2 ≤ s) {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) (y : ℝ) : |deriv (periodicLift v) y| ≤ sobolevSeminormT 1 ∞ v := by
  simpa [sobolevSeminormT_def, periodicIteratedDeriv_coe, iteratedDeriv_one] using
    abs_le_lpNormT_top_of_continuous
      (continuous_periodicIteratedDeriv_of_memPeriodicHs (by omega : 1 < s) hv) (y : UnitAddCircle)

/-- Pointwise first-derivative bound on $f \in W^{s,\infty}(\mathbb{R})$ by $|f|_{1,\infty}$. -/
theorem abs_deriv_f_le {s : ℕ} (hs : 2 ≤ s) {f : ℝ → ℝ} (hf : MemWInftyR s f) (ξ : ℝ) :
    |deriv f ξ| ≤ wInftySeminormR 1 f := by
  simpa [iteratedDeriv_one] using abs_iteratedDeriv_le_wInftySeminormR (by omega : 1 < s) hf ξ

private theorem abs_vL_sub_le {s : ℕ} (hs : 2 ≤ s) {v : UnitAddCircle → ℝ}
    (hv : MemPeriodicHs s v) (y₁ y₂ : ℝ) :
    |periodicLift v y₁ - periodicLift v y₂| ≤ sobolevSeminormT 1 ∞ v * |y₁ - y₂| := by
  have hvW := (hv.memPeriodicWInfty_pred (by omega)).mono (by omega : 1 ≤ s - 1)
  simpa [wInftySeminormR_periodicLift, iteratedDeriv_zero] using
    abs_iteratedDeriv_sub_le_wInftySeminormR (k := 0) (s := 1) le_rfl (memWInftyR_periodicLift hvW)
      y₁ y₂

private theorem contractingWith_advectivePointMap {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold f v) (x : ℝ) :
    ContractingWith (1 / 3 : NNReal) fun ξ ↦ periodicLift v (x - f ξ * dt) := by
  have hthresh := ((lt_advectiveThreshold_iff hdt0 f v).mp hdt).2
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ ?_⟩
  simp only [Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have hf_lip : |f ξ₁ - f ξ₂| ≤ wInftySeminormR 1 f * |ξ₁ - ξ₂| := by
    simpa [iteratedDeriv_zero] using abs_iteratedDeriv_sub_le_wInftySeminormR
      (k := 0) (s := 1) le_rfl (hf.mono (by omega)) ξ₁ ξ₂
  have hv_lip := abs_vL_sub_le hs hv (x - f ξ₁ * dt) (x - f ξ₂ * dt)
  rw [show (x - f ξ₁ * dt) - (x - f ξ₂ * dt) = -(f ξ₁ - f ξ₂) * dt by ring,
    abs_mul, abs_neg, abs_of_nonneg hdt0] at hv_lip
  have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf_lip hdt0)
    (sobolevSeminormT_nonneg 1 ∞ v)
  have h2 := mul_le_mul_of_nonneg_right (by linarith :
    sobolevSeminormT 1 ∞ v * (wInftySeminormR 1 f * dt) ≤ 1 / 3) (abs_nonneg (ξ₁ - ξ₂))
  linarith

/-- For $\Delta t < \Delta t_1$, `advectiveStep dt f v` satisfies the implicit fixed-point
equation $w = v \circ X_{\Delta t}^1[f \circ w]$. -/
theorem isAdvectiveFixedPoint_advectiveStep_of_lt {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold f v) : IsAdvectiveFixedPoint dt f v (advectiveStep dt f v) := by
  let hc := contractingWith_advectivePointMap hs hdt0 hf hv hdt
  let wR : ℝ → ℝ := fun x ↦ (hc x).fixedPoint _
  have hwR_fp : ∀ x, periodicLift v (x - f (wR x) * dt) = wR x :=
    fun x ↦ (hc x).fixedPoint_isFixedPt
  have hwR_per : Function.Periodic wR 1 := fun x ↦ (hc x).fixedPoint_unique <| by
    have hmap : (fun ξ ↦ periodicLift v ((x + 1) - f ξ * dt)) =
        (fun ξ ↦ periodicLift v (x - f ξ * dt)) := by
      ext ξ; rw [show x + 1 - f ξ * dt = (x - f ξ * dt) + 1 by ring, periodic_periodicLift]
    simpa [Function.IsFixedPt, hmap] using hwR_fp (x + 1)
  refine isAdvectiveFixedPoint_advectiveStep ⟨Function.Periodic.lift hwR_per, ?_⟩
  rw [isAdvectiveFixedPoint_iff]; intro z; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  simpa [approxChar_apply, Function.Periodic.lift_coe hwR_per x, periodicLift_apply] using
    (hwR_fp x).symm

/-- Global uniqueness of the implicit advective fixed point among all functions
$\mathbb{T} \to \mathbb{R}$ when $\Delta t < \Delta t_1$. -/
theorem advectiveStep_eq_of_isAdvectiveFixedPoint_of_lt {s : ℕ} (hs : 2 ≤ s) {dt : ℝ}
    (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v z : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hv : MemPeriodicHs s v) (hdt : dt < advectiveThreshold f v)
    (hz : IsAdvectiveFixedPoint dt f v z) : z = advectiveStep dt f v := by
  have hw := isAdvectiveFixedPoint_advectiveStep_of_lt hs hdt0 hf hv hdt
  ext q; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hc := contractingWith_advectivePointMap hs hdt0 hf hv hdt x
  have hfix : ∀ u, IsAdvectiveFixedPoint dt f v u → Function.IsFixedPt
      (fun ξ ↦ periodicLift v (x - f ξ * dt)) (u (x : UnitAddCircle)) := fun u hu ↦ by
    simpa [Function.IsFixedPt, approxChar_apply, periodicLift_apply] using
      ((isAdvectiveFixedPoint_iff dt f v u).mp hu (x : UnitAddCircle)).symm
  exact (hc.fixedPoint_unique (hfix z hz)).trans (hc.fixedPoint_unique (hfix _ hw)).symm

/-- Explicit real-line formula for `approxCharLift dt (f ∘ w)`. -/
theorem approxCharLift_comp_eq (dt : ℝ) (f : ℝ → ℝ) (w : UnitAddCircle → ℝ) :
    approxCharLift dt (f ∘ w) = fun x : ℝ ↦ x - f (periodicLift w x) * dt := by
  ext x; simp [approxCharLift_apply, periodicLift_apply]

/-- Pointwise fixed-point identity for `periodicLift (advectiveStep dt f v)`. -/
theorem periodicLift_advectiveStep_eq {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold f v) (x : ℝ) :
    periodicLift (advectiveStep dt f v) x =
      periodicLift v (approxCharLift dt (f ∘ advectiveStep dt f v) x) := by
  simpa [periodicLift_apply, coe_approxCharLift] using (isAdvectiveFixedPoint_iff dt f v
    (advectiveStep dt f v)).mp (isAdvectiveFixedPoint_advectiveStep_of_lt hs hdt0 hf hv hdt) x

/-- Implicit differentiation denominator $\gamma(x) = 1 + f'(w(x)) v'(X(x)) \Delta t$. -/
noncomputable def advectiveGamma (dt : ℝ) (f : ℝ → ℝ) (v : UnitAddCircle → ℝ)
    (x : ℝ) : ℝ :=
  1 + deriv f (periodicLift (advectiveStep dt f v) x) *
    deriv (periodicLift v) (approxCharLift dt (f ∘ advectiveStep dt f v) x) * dt

/-- Unfolding identity for `advectiveGamma`. -/
theorem advectiveGamma_def (dt : ℝ) (f : ℝ → ℝ) (v : UnitAddCircle → ℝ) :
    advectiveGamma dt f v = fun x : ℝ ↦
      1 + deriv f (periodicLift (advectiveStep dt f v) x) *
        deriv (periodicLift v) (approxCharLift dt (f ∘ advectiveStep dt f v) x) * dt := by rfl

/-- Lower bound $\gamma(x) > 2/3$ and inverse upper bound on `advectiveGamma`. -/
theorem advectiveGamma_bounds {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold f v) (x : ℝ) :
    2 / 3 < advectiveGamma dt f v x ∧ (advectiveGamma dt f v x)⁻¹ ≤
      1 + (3 / 2 : ℝ) * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ v * dt := by
  set a := wInftySeminormR 1 f * sobolevSeminormT 1 ∞ v * dt
  have ha0 : 0 ≤ a :=
    mul_nonneg (mul_nonneg (wInftySeminormR_nonneg 1 f) (sobolevSeminormT_nonneg 1 ∞ v)) hdt0
  have ha3 : 3 * a < 1 := by linarith [((lt_advectiveThreshold_iff hdt0 f v).mp hdt).2]
  have hprod : |deriv f (periodicLift (advectiveStep dt f v) x) *
      deriv (periodicLift v) (approxCharLift dt (f ∘ advectiveStep dt f v) x) * dt| ≤ a := by
    rw [abs_mul, abs_mul, abs_of_nonneg hdt0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (abs_deriv_f_le hs hf _)
      (abs_deriv_vL_le hs hv _) (abs_nonneg _) (wInftySeminormR_nonneg 1 f)) hdt0
  have hγ_ge : 1 - a ≤ advectiveGamma dt f v x := by
    rw [advectiveGamma]; linarith [(abs_le.mp hprod).1]
  refine ⟨by linarith, (inv_anti₀ (by linarith) hγ_ge).trans ?_⟩
  rw [show 1 + (3 / 2 : ℝ) * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ v * dt =
    1 + (3 / 2 : ℝ) * a by dsimp [a]; ring]
  exact (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - a)).mpr (by nlinarith)

/-- Differentiability and derivative formula for `periodicLift (advectiveStep dt f v)`. -/
theorem hasDerivAt_periodicLift_advectiveStep {s : ℕ} (hs : 2 ≤ s) {dt : ℝ}
    (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hv : MemPeriodicHs s v) (hdt : dt < advectiveThreshold f v) (x : ℝ) :
    HasDerivAt (periodicLift (advectiveStep dt f v))
      (deriv (periodicLift v) (approxCharLift dt (f ∘ advectiveStep dt f v) x) /
        advectiveGamma dt f v x) x := by
  let wL := periodicLift (advectiveStep dt f v)
  let XL := approxCharLift dt (f ∘ advectiveStep dt f v); let vL := periodicLift v
  have hvC1 := contDiff_of_le_nat 1 (contDiff_periodicLift_of_memPeriodicHs (by omega) hv)
    (by omega)
  have hfC1 := contDiff_of_le_nat 1 (contDiff_of_memWInftyR (by omega) hf) (by omega)
  have hw_cont : Continuous wL := by
    refine (LipschitzWith.of_dist_le_mul
      (K := Real.toNNReal ((3 / 2 : ℝ) * sobolevSeminormT 1 ∞ v)) fun z y ↦ ?_).continuous
    rw [Real.dist_eq, Real.dist_eq,
      Real.coe_toNNReal _ (mul_nonneg (by norm_num) (sobolevSeminormT_nonneg 1 ∞ v))]
    have hthresh := ((lt_advectiveThreshold_iff hdt0 f v).mp hdt).2
    have hv_lip := abs_vL_sub_le hs hv (XL z) (XL y); dsimp only [XL] at hv_lip
    rw [← periodicLift_advectiveStep_eq hs hdt0 hf hv hdt z,
      ← periodicLift_advectiveStep_eq hs hdt0 hf hv hdt y] at hv_lip
    have hf_lip : |f (wL z) - f (wL y)| ≤ wInftySeminormR 1 f * |wL z - wL y| := by
      simpa [iteratedDeriv_zero] using abs_iteratedDeriv_sub_le_wInftySeminormR (k := 0) (s := 1)
        le_rfl (hf.mono (by omega)) (wL z) (wL y)
    have hX_sub : |XL z - XL y| ≤ |z - y| + |f (wL z) - f (wL y)| * dt := by
      rw [show XL z - XL y = (z - y) - (f (wL z) - f (wL y)) * dt by
        simp only [XL, wL, approxCharLift_comp_eq]; ring]
      exact (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg hdt0])
    have h1 := mul_le_mul_of_nonneg_left hX_sub (sobolevSeminormT_nonneg 1 ∞ v)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf_lip hdt0)
      (sobolevSeminormT_nonneg 1 ∞ v)
    have h3 := mul_le_mul_of_nonneg_right (by linarith :
      wInftySeminormR 1 f * sobolevSeminormT 1 ∞ v * dt ≤ 1 / 3) (abs_nonneg (wL z - wL y))
    dsimp only [wL, XL] at *; linarith
  have hX_cont : Continuous XL := by
    rw [show XL = fun y : ℝ ↦ y - f (wL y) * dt from approxCharLift_comp_eq _ _ _]; fun_prop
  have hsub_int : ∀ {g : ℝ → ℝ}, ContDiff ℝ 1 g → ∀ a b : ℝ,
      g b - g a = (∫ θ in (0 : ℝ)..1, deriv g (a + θ * (b - a))) * (b - a) := fun {g} hg a b ↦ by
    have hd : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ g (a + t * (b - a)))
        (deriv g (a + θ * (b - a)) * (b - a)) θ := fun θ ↦
      ((hg.differentiable one_ne_zero) _).hasDerivAt.comp θ
        ((((hasDerivAt_id θ).mul_const (b - a)).const_add a).congr_deriv (by ring))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun θ _ ↦ hd θ)
      ((((hg.continuous_deriv le_rfl).comp (by fun_prop)).mul continuous_const).intervalIntegrable
        0 1)
    rw [intervalIntegral.integral_mul_const] at h; simpa using h.symm
  let Vavg : ℝ → ℝ := fun τ ↦ ∫ θ in (0 : ℝ)..1, deriv vL (XL x + θ * (XL (x + τ) - XL x))
  let Favg : ℝ → ℝ := fun τ ↦ ∫ θ in (0 : ℝ)..1, deriv f (wL x + θ * (wL (x + τ) - wL x))
  have hV_cont : Continuous Vavg :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun τ θ ↦ deriv vL (XL x + θ * (XL (x + τ) - XL x)))
      ((hvC1.continuous_deriv le_rfl).comp
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ XL x + p.2 * (XL (x + p.1) - XL x))) 0 1
  have hF_cont : Continuous Favg :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun τ θ ↦ deriv f (wL x + θ * (wL (x + τ) - wL x)))
      ((hfC1.continuous_deriv le_rfl).comp
        (by fun_prop : Continuous fun p : ℝ × ℝ ↦ wL x + p.2 * (wL (x + p.1) - wL x))) 0 1
  have hV_bd : ∀ τ, |Vavg τ| ≤ sobolevSeminormT 1 ∞ v := fun τ ↦ by
    simpa [Vavg, vL, Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := sobolevSeminormT 1 ∞ v)
      fun θ _ ↦ (Real.norm_eq_abs _).trans_le (abs_deriv_vL_le hs hv _)
  have hF_bd : ∀ τ, |Favg τ| ≤ wInftySeminormR 1 f := fun τ ↦ by
    simpa [Favg, Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := wInftySeminormR 1 f)
      fun θ _ ↦ (Real.norm_eq_abs _).trans_le (abs_deriv_f_le hs hf _)
  have hdenom_pos : ∀ τ, 0 < 1 + Favg τ * Vavg τ * dt := fun τ ↦ by
    have hthresh := ((lt_advectiveThreshold_iff hdt0 f v).mp hdt).2
    have hprod : |Favg τ * Vavg τ * dt| ≤ wInftySeminormR 1 f * sobolevSeminormT 1 ∞ v * dt := by
      rw [abs_mul, abs_mul, abs_of_nonneg hdt0]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hF_bd τ) (hV_bd τ) (abs_nonneg _) (wInftySeminormR_nonneg 1 f)) hdt0
    linarith [(abs_le.mp hprod).1]
  let Q : ℝ → ℝ := fun τ ↦ Vavg τ / (1 + Favg τ * Vavg τ * dt)
  have hdiff_eq : ∀ τ : ℝ, wL (x + τ) - wL x = Q τ * τ := fun τ ↦ by
    have hv_sub : wL (x + τ) - wL x = Vavg τ * (XL (x + τ) - XL x) := by
      have := hsub_int hvC1 (XL x) (XL (x + τ)); dsimp only [wL, vL, XL, Vavg] at this ⊢
      rwa [← periodicLift_advectiveStep_eq hs hdt0 hf hv hdt (x + τ),
        ← periodicLift_advectiveStep_eq hs hdt0 hf hv hdt x] at this
    have hf_sub : f (wL (x + τ)) - f (wL x) = Favg τ * (wL (x + τ) - wL x) :=
      hsub_int hfC1 (wL x) (wL (x + τ))
    have hX_sub : XL (x + τ) - XL x = τ - (f (wL (x + τ)) - f (wL x)) * dt := by
      simp only [XL, wL, approxCharLift_comp_eq]; ring
    rw [hX_sub, hf_sub] at hv_sub
    simpa [Q] using
      ((eq_div_iff (hdenom_pos τ).ne').mpr (by linarith)).trans (mul_div_right_comm _ _ _)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hQ0 : Q 0 = deriv vL (XL x) / advectiveGamma dt f v x := by
    simp [Q, Vavg, Favg, advectiveGamma, wL, XL, vL]
  have hQt : Tendsto Q (nhdsWithin 0 {0}ᶜ) (nhds (deriv vL (XL x) / advectiveGamma dt f v x)) :=
    hQ0 ▸ (hV_cont.div (by fun_prop) fun τ ↦ (hdenom_pos τ).ne').continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  refine Tendsto.congr' ?_ hQt; filter_upwards [self_mem_nhdsWithin] with τ hτ
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hτ
  change Q τ = τ⁻¹ • (wL (x + τ) - wL x); rw [smul_eq_mul, hdiff_eq τ]; field_simp [hτ]

/-- $C^{s-1}$ regularity bootstrap for `periodicLift (advectiveStep dt f v)`. -/
theorem contDiff_periodicLift_advectiveStep {s : ℕ} (hs : 2 ≤ s) {dt : ℝ}
    (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hv : MemPeriodicHs s v) (hdt : dt < advectiveThreshold f v) :
    ContDiff ℝ (s - 1 : ℕ) (periodicLift (advectiveStep dt f v)) := by
  let wL := periodicLift (advectiveStep dt f v)
  have hdiff : Differentiable ℝ wL := fun x ↦
    (hasDerivAt_periodicLift_advectiveStep hs hdt0 hf hv hdt x).differentiableAt
  have hderiv_eq : deriv wL = fun x ↦ deriv (periodicLift v)
      (approxCharLift dt (f ∘ advectiveStep dt f v) x) / advectiveGamma dt f v x :=
    funext fun x ↦ (hasDerivAt_periodicLift_advectiveStep hs hdt0 hf hv hdt x).deriv
  have hvC := contDiff_periodicLift_of_memPeriodicHs (by omega) hv
  have hfC := contDiff_of_memWInftyR (by omega) hf
  have hind : ∀ m : ℕ, m ≤ s - 1 → ContDiff ℝ m wL := fun m ↦ by
    induction m with
    | zero => exact fun _ ↦ contDiff_zero.mpr hdiff.continuous
    | succ k ih =>
        intro hk; have hwk := ih (by omega)
        have hX_k : ContDiff ℝ k (approxCharLift dt (f ∘ advectiveStep dt f v)) := by
          rw [approxCharLift_comp_eq]
          exact contDiff_id.sub (((contDiff_of_le_nat k hfC (by omega)).comp hwk).mul
            contDiff_const)
        have hv_d := (contDiff_succ_iff_deriv.mp
          (by simpa using contDiff_of_le_nat (k + 1) hvC hk : ContDiff ℝ (k + 1) _)).2.2
        have hf_d := (contDiff_succ_iff_deriv.mp
          (by simpa using contDiff_of_le_nat (k + 1) hfC hk : ContDiff ℝ (k + 1) _)).2.2
        have hnum_k : ContDiff ℝ k (deriv (periodicLift v) ∘
            approxCharLift dt (f ∘ advectiveStep dt f v)) := hv_d.comp hX_k
        have hγ_k : ContDiff ℝ k (advectiveGamma dt f v) :=
          contDiff_const.add (((hf_d.comp hwk).mul hnum_k).mul contDiff_const)
        push_cast; rw [contDiff_succ_iff_deriv]
        exact ⟨hdiff, by simp, hderiv_eq ▸ hnum_k.div hγ_k fun x ↦
          by linarith [(advectiveGamma_bounds hs hdt0 hf hv hdt x).1]⟩
  exact hind (s - 1) le_rfl

/-- $C^l$ regularity of `approxCharLift dt (f ∘ advectiveStep dt f v)` for $l \le s - 1$. -/
theorem contDiff_approxCharLift_advectiveStep {s l : ℕ} (hs : 2 ≤ s) (hls : l ≤ s - 1)
    {dt : ℝ} (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hv : MemPeriodicHs s v) (hdt : dt < advectiveThreshold f v) :
    ContDiff ℝ (l : ℕ) (approxCharLift dt (f ∘ advectiveStep dt f v)) := by
  have hwC := contDiff_of_le_nat l (contDiff_periodicLift_advectiveStep hs hdt0 hf hv hdt) hls
  have hfC := contDiff_of_le_nat l (contDiff_of_memWInftyR (by omega) hf) hls
  rw [approxCharLift_comp_eq]; exact contDiff_id.sub ((hfC.comp hwC).mul contDiff_const)

/-- Pointwise first-derivative bound on `periodicLift (advectiveStep dt f v)`. -/
theorem abs_deriv_wL_le {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt) {f : ℝ → ℝ}
    {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold f v) (x : ℝ) :
    |deriv (periodicLift (advectiveStep dt f v)) x| ≤
      sobolevSeminormT 1 ∞ (advectiveStep dt f v) := by
  have hwC1 :=
    contDiff_of_le_nat 1 (contDiff_periodicLift_advectiveStep hs hdt0 hf hv hdt) (by omega)
  simpa [sobolevSeminormT_def, periodicIteratedDeriv_coe, iteratedDeriv_one] using
    abs_le_lpNormT_top_of_continuous (continuous_periodicIteratedDeriv_of_contDiff le_rfl hwC1)
      (x : UnitAddCircle)

/-- Refined $W^{1,\infty}$ stability bound
$|w|_{1,\infty} \le (1 + \frac{3}{2}|f|_{1,\infty}|v|_{1,\infty}\Delta t)|v|_{1,\infty}$ for
$w = \mathcal{S}_{\Delta t}^{\mathrm{A}}(v)$. -/
theorem sobolevSeminormT_one_top_advectiveStep_le_one_add {s : ℕ} (hs : 2 ≤ s) {dt : ℝ}
    (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hv : MemPeriodicHs s v) (hdt : dt < advectiveThreshold f v) :
    sobolevSeminormT 1 ∞ (advectiveStep dt f v) ≤
      (1 + (3 / 2 : ℝ) * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ v * dt) *
        sobolevSeminormT 1 ∞ v := by
  rw [sobolevSeminormT_def]
  have hprod0 :=
    mul_nonneg (mul_nonneg (wInftySeminormR_nonneg 1 f) (sobolevSeminormT_nonneg 1 ∞ v)) hdt0
  refine lpNormT_top_le_of_forall_le (mul_nonneg (by linarith) (sobolevSeminormT_nonneg 1 ∞ v))
    fun z ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [periodicIteratedDeriv_coe, iteratedDeriv_one,
    (hasDerivAt_periodicLift_advectiveStep hs hdt0 hf hv hdt x).deriv]
  have ⟨hγ_gt, hγ_inv⟩ := advectiveGamma_bounds hs hdt0 hf hv hdt x
  have hγ_pos : 0 < advectiveGamma dt f v x := by linarith
  rw [div_eq_mul_inv, abs_mul, abs_of_pos (inv_pos.mpr hγ_pos), mul_comm]
  exact mul_le_mul hγ_inv (abs_deriv_vL_le hs hv _) (abs_nonneg _)
    ((inv_pos.mpr hγ_pos).le.trans hγ_inv)

/-- Uniform first-derivative bound
$|\mathcal{S}_{\Delta t}^{\mathrm{A}}(v)|_{1,\infty} \le \frac{3}{2}|v|_{1,\infty}$ when
$\Delta t < \Delta t_1$. -/
theorem sobolevSeminormT_one_top_advectiveStep_le {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold f v) :
    sobolevSeminormT 1 ∞ (advectiveStep dt f v) ≤ (3 / 2 : ℝ) * sobolevSeminormT 1 ∞ v := by
  have hthresh := ((lt_advectiveThreshold_iff hdt0 f v).mp hdt).2
  exact (sobolevSeminormT_one_top_advectiveStep_le_one_add hs hdt0 hf hv hdt).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sobolevSeminormT_nonneg 1 ∞ v))

/-- Product bound $\Delta t \, |f|_{1,\infty} |\mathcal{S}_{\Delta t}^{\mathrm{A}}(v)|_{1,\infty}
\le 1 / 2$ when $\Delta t < \Delta t_1$. -/
theorem mul_sobolevSeminormT_one_top_advectiveStep_le_half {s : ℕ} (hs : 2 ≤ s) {dt : ℝ}
    (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hv : MemPeriodicHs s v) (hdt : dt < advectiveThreshold f v) :
    dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ (advectiveStep dt f v) ≤ 1 / 2 := by
  have hthresh := ((lt_advectiveThreshold_iff hdt0 f v).mp hdt).2
  linarith [mul_le_mul_of_nonneg_left
    (sobolevSeminormT_one_top_advectiveStep_le hs hdt0 hf hv hdt)
    (mul_nonneg hdt0 (wInftySeminormR_nonneg 1 f))]

/-- Derivative identity for `approxCharLift dt (f ∘ advectiveStep dt f v)`. -/
theorem hasDerivAt_approxCharLift_advectiveStep {s : ℕ} (hs : 2 ≤ s) {dt : ℝ}
    (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hv : MemPeriodicHs s v) (hdt : dt < advectiveThreshold f v) (x : ℝ) :
    HasDerivAt (approxCharLift dt (f ∘ advectiveStep dt f v))
      (1 - deriv f (periodicLift (advectiveStep dt f v) x) *
        deriv (periodicLift (advectiveStep dt f v)) x * dt) x := by
  have hfC1 := contDiff_of_le_nat 1 (contDiff_of_memWInftyR (by omega) hf) (by omega)
  have hw := hasDerivAt_periodicLift_advectiveStep hs hdt0 hf hv hdt x
  rw [approxCharLift_comp_eq, hw.deriv]
  exact (hasDerivAt_id x).sub
    ((((hfC1.differentiable one_ne_zero) _).hasDerivAt.comp x hw).mul_const dt)

/-- Pointwise Jacobian bounds $\frac{1}{2} \le \partial_x X_{\Delta t}^1[f \circ w](x) \le
\frac{3}{2}$ for $w = \mathcal{S}_{\Delta t}^{\mathrm{A}}(v)$. -/
theorem deriv_approxCharLift_advectiveStep_mem_Icc {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold f v) (x : ℝ) :
    1 / 2 ≤ deriv (approxCharLift dt (f ∘ advectiveStep dt f v)) x ∧
      deriv (approxCharLift dt (f ∘ advectiveStep dt f v)) x ≤ 3 / 2 := by
  rw [(hasDerivAt_approxCharLift_advectiveStep hs hdt0 hf hv hdt x).deriv]
  have hprod : |deriv f (periodicLift (advectiveStep dt f v) x) *
      deriv (periodicLift (advectiveStep dt f v)) x * dt| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hdt0]
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul
      (abs_deriv_f_le hs hf (periodicLift (advectiveStep dt f v) x))
      (abs_deriv_wL_le hs hdt0 hf hv hdt x) (abs_nonneg _)
      (wInftySeminormR_nonneg 1 f)) hdt0
    linarith [mul_sobolevSeminormT_one_top_advectiveStep_le_half hs hdt0 hf hv hdt]
  have habs := abs_le.mp hprod; exact ⟨by linarith, by linarith⟩

/-- For $\Delta t < \Delta t_1$, the backward characteristic map
$X_{\Delta t}^1[f \circ \mathcal{S}_{\Delta t}^{\mathrm{A}}(v)] : \mathbb{T} \to \mathbb{T}$ is a
bijection. -/
theorem bijective_approxChar_advectiveStep {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold f v) :
    Function.Bijective (approxChar dt (f ∘ advectiveStep dt f v)) := by
  let XL := approxCharLift dt (f ∘ advectiveStep dt f v)
  have hdiff : Differentiable ℝ XL := fun x ↦
    (hasDerivAt_approxCharLift_advectiveStep hs hdt0 hf hv hdt x).differentiableAt
  have hmono : StrictMono XL := strictMono_of_deriv_pos fun x ↦ by
    linarith [(deriv_approxCharLift_advectiveStep_mem_Icc hs hdt0 hf hv hdt x).1]
  have hadd_int : ∀ x (k : ℤ), XL (x + (k : ℝ)) = XL x + (k : ℝ) := fun x k ↦ by
    simp [XL, approxCharLift_apply]; ring
  refine ⟨fun z₁ z₂ heq ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨x₁, rfl⟩ := QuotientAddGroup.mk_surjective z₁
    obtain ⟨x₂, rfl⟩ := QuotientAddGroup.mk_surjective z₂
    rw [← coe_approxCharLift, ← coe_approxCharLift, QuotientAddGroup.eq] at heq
    rw [QuotientAddGroup.eq]; obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp heq
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨n, ?_⟩
    have hXL_eq : XL (x₁ + (n : ℝ)) = XL x₂ := by
      have := hadd_int x₁ n; simp only [zsmul_eq_mul, mul_one] at hn
      change (n : ℝ) = -XL x₁ + XL x₂ at hn; linarith
    have hx_eq := hmono.injective hXL_eq; simp only [zsmul_eq_mul, mul_one]; linarith
  · obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
    let n : ℤ := ⌈|r - XL 0|⌉ + 1
    have hn_gt : |r - XL 0| < (n : ℝ) := by
      dsimp [n]; push_cast; linarith [Int.le_ceil |r - XL 0|]
    have hneg : XL (-(n : ℝ)) ≤ r := by
      rw [show -(n : ℝ) = 0 + ((-n : ℤ) : ℝ) by push_cast; ring, hadd_int]
      have := (abs_le.mp hn_gt.le).1; push_cast; linarith
    have hpos : r ≤ XL (n : ℝ) := by
      have := hadd_int 0 n; rw [zero_add] at this; linarith [(abs_le.mp hn_gt.le).2]
    have hnn : -(n : ℝ) ≤ (n : ℝ) := by
      have h0n : (0 : ℤ) < n := by dsimp [n]; linarith [Int.ceil_nonneg (abs_nonneg (r - XL 0))]
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h0n
      linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hnn hdiff.continuous.continuousOn ⟨hneg, hpos⟩
    exact ⟨(x : UnitAddCircle), by rw [← coe_approxCharLift]; exact congrArg _ hx⟩

/-! ### 2. $L^2(\mathbb{T})$ characteristic pullback and stability -/

private theorem measurePreserving_coe_equivIoc' :
    MeasurePreserving (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0)
      (volume : Measure UnitAddCircle) ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) (0 + 1))) :=
  (measurePreserving_subtype_coe measurableSet_Ioc).comp (AddCircle.measurePreserving_equivIoc 1)

private theorem iUnion_Ioc_int_eq_univ' :
    (⋃ n : ℤ, Ioc (n : ℝ) ((n : ℝ) + 1)) = (Set.univ : Set ℝ) := by
  ext x; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
  exact ⟨⌈x⌉ - 1, by push_cast; linarith [Int.ceil_lt_add_one x],
    by push_cast; linarith [Int.le_ceil x]⟩

/-- Equivalence of `AEStronglyMeasurable` for a periodic function and its lift on $\mathbb{R}$. -/
theorem aestronglyMeasurable_periodicLift_iff' (u : UnitAddCircle → ℝ) :
    AEStronglyMeasurable (periodicLift u) (volume : Measure ℝ) ↔
      AEStronglyMeasurable u (volume : Measure UnitAddCircle) := by
  refine ⟨fun hL ↦ ?_, fun hu ↦ ?_⟩
  · have h := hL.restrict.comp_measurePreserving measurePreserving_coe_equivIoc'
    rwa [show (periodicLift u) ∘ (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0) = u by
      ext y; simp [Function.comp_apply, periodicLift_apply, AddCircle.coe_equivIoc]] at h
  · rw [periodicLift_def, ← Measure.restrict_univ (μ := (volume : Measure ℝ)),
      ← iUnion_Ioc_int_eq_univ', aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ hu.comp_measurePreserving (UnitAddCircle.measurePreserving_mk (n : ℝ))

/-- Descend a Lebesgue-a.e. property on $\mathbb{R}$ to Haar-a.e. on `UnitAddCircle`. -/
theorem ae_unitAddCircle_of_ae_real (P : UnitAddCircle → Prop)
    (h : ∀ᵐ t : ℝ ∂(volume : Measure ℝ), P (t : UnitAddCircle)) :
    ∀ᵐ z ∂(volume : Measure UnitAddCircle), P z := by
  filter_upwards [measurePreserving_coe_equivIoc'.quasiMeasurePreserving.ae
    (ae_restrict_of_ae h : ∀ᵐ t : ℝ ∂(volume : Measure ℝ).restrict (Ioc 0 (0 + 1)),
      P (t : UnitAddCircle))] with z hz
  change P (((AddCircle.equivIoc (1 : ℝ) 0 z : Ioc (0 : ℝ) (0 + 1)) : ℝ) : UnitAddCircle) at hz
  rwa [AddCircle.coe_equivIoc] at hz

private theorem null_preimage_Ioo_of_deriv_pos {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {M : Set ℝ}
    (hM_meas : MeasurableSet M) (hM_null : volume M = 0) (p q : ℝ)
    (hpos : ∀ t ∈ Ioo p q, 0 < deriv g t) : volume ((g ⁻¹' M) ∩ Ioo p q) = 0 := by
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ioo p q) hg.continuous.continuousOn
    ((hg.differentiable one_ne_zero).differentiableOn.mono interior_subset) fun t ht ↦
      (hpos t (by simpa using ht)).le
  have hlin := MeasureTheory.lintegral_deriv_eq_volume_image_of_monotoneOn
    ((hg.continuous.measurable hM_meas).inter measurableSet_Ioo)
    (fun t _ ↦ (hg.differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt)
    (hmono.mono Set.inter_subset_right)
  rw [measure_mono_null ((image_mono Set.inter_subset_left).trans
    (image_preimage_subset g M)) hM_null] at hlin
  have hae :=
    (lintegral_eq_zero_iff (hg.continuous_deriv le_rfl).measurable.ennreal_ofReal).mp hlin
  rw [EventuallyEq, ae_restrict_iff' ((hg.continuous.measurable hM_meas).inter measurableSet_Ioo)]
    at hae
  rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [hae] with t ht hts
  have h0 := ht hts; simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h0
  linarith [hpos t hts.2]

/-- Pullback of an a.e. property along a strictly increasing $C^1$ diffeomorphism. -/
theorem ae_of_ae_comp_c1_pos {X : ℝ → ℝ} (hX : ContDiff ℝ 1 X)
    (hX' : ∀ x : ℝ, 0 < deriv X x) {P : ℝ → Prop} (hP : ∀ᵐ y ∂(volume : Measure ℝ), P y) :
    ∀ᵐ x ∂(volume : Measure ℝ), P (X x) := by
  let N := toMeasurable (volume : Measure ℝ) {y : ℝ | ¬ P y}
  have hI : ∀ n : ℤ, volume ((X ⁻¹' N) ∩ Ioo (n : ℝ) ((n : ℝ) + 2)) = 0 := fun n ↦
    null_preimage_Ioo_of_deriv_pos hX (measurableSet_toMeasurable _ _)
      (by rw [measure_toMeasurable]; exact ae_iff.mp hP) n ((n : ℝ) + 2) fun t _ ↦ hX' t
  rw [ae_iff]; refine measure_mono_null (fun x hx ↦ mem_iUnion.mpr ?_) (measure_iUnion_null hI)
  refine ⟨⌊x⌋ - 1, subset_toMeasurable _ _ hx, ?_⟩; push_cast
  exact ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩

/-- Pullback of an a.e. property along a $C^1$ map on the locus where its derivative is nonzero. -/
theorem ae_mul_deriv_of_c1 {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) {P : ℝ → Prop}
    (hP : ∀ᵐ ξ ∂(volume : Measure ℝ), P ξ) :
    ∀ᵐ x ∂(volume : Measure ℝ), deriv u x ≠ 0 → P (u x) := by
  classical
  let N := toMeasurable (volume : Measure ℝ) {ξ : ℝ | ¬ P ξ}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN_null : volume N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hP
  have hneg_null : volume ((Neg.neg) ⁻¹' N) = 0 := by simpa using hN_null
  let D : Bool → ℝ → ℝ := fun b t ↦ if b then deriv u t else -deriv u t
  let S : Bool → ℚ × ℚ → Set ℝ := fun b pq ↦
    if ∀ t ∈ Ioo (pq.1 : ℝ) pq.2, 0 < D b t then (u ⁻¹' N) ∩ Ioo (pq.1 : ℝ) pq.2 else ∅
  have hS_null : ∀ b (pq : ℚ × ℚ), volume (S b pq) = 0 := fun b pq ↦ by
    dsimp only [S]
    by_cases h : ∀ t ∈ Ioo (pq.1 : ℝ) pq.2, 0 < D b t
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; cases b
      · have h' := null_preimage_Ioo_of_deriv_pos hu.neg
          (measurableSet_preimage measurable_neg hN_meas) hneg_null pq.1 pq.2 fun t ht ↦ by
            have := h t ht; change 0 < deriv (-u) t; simpa [D, deriv.neg] using this
        rwa [show ((fun x ↦ -u x) ⁻¹' (Neg.neg ⁻¹' N)) = u ⁻¹' N by ext x; simp] at h'
      · exact null_preimage_Ioo_of_deriv_pos hu hN_meas hN_null pq.1 pq.2 fun t ht ↦ by
          simpa [D] using h t ht
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), measure_empty]
  rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_)
    (measure_iUnion_null fun b ↦ measure_iUnion_null (hS_null b))
  push Not at hx; obtain ⟨hne, hnotP⟩ := hx
  have hxN : u x ∈ N := subset_toMeasurable (volume : Measure ℝ) {ξ : ℝ | ¬ P ξ} hnotP
  have hit : ∀ b : Bool, IsOpen {t | 0 < D b t} → 0 < D b x →
      x ∈ ⋃ b, ⋃ pq, S b pq := fun b ho hx0 ↦ by
    obtain ⟨δ, _, hsub⟩ := Metric.isOpen_iff.mp ho x hx0
    obtain ⟨p, _, hp2⟩ := exists_rat_btwn (by linarith : x - δ < x)
    obtain ⟨q, hq1, _⟩ := exists_rat_btwn (by linarith : x < x + δ)
    have hall : ∀ t ∈ Ioo (p : ℝ) q, 0 < D b t := fun t ht ↦
      hsub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    refine mem_iUnion.mpr ⟨b, mem_iUnion.mpr ⟨(p, q), ?_⟩⟩
    dsimp only [S]; rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]; exact ⟨hxN, hp2, hq1⟩
  have hu'_cont := hu.continuous_deriv le_rfl
  rcases lt_trichotomy (deriv u x) 0 with hlt | heq | hgt
  · exact hit false (isOpen_lt continuous_const hu'_cont.neg) (by simpa [D] using hlt)
  · exact absurd heq hne
  · exact hit true (isOpen_lt continuous_const hu'_cont) (by simpa [D] using hgt)

/-- Almost-everywhere chain rule for the composition of a Lipschitz a.e.-differentiable map with
a $C^1$ inner map. -/
theorem ae_hasDerivAt_comp_of_lipschitz {g g' u : ℝ → ℝ} {K : NNReal}
    (hlip : LipschitzWith K g) (hg : ∀ᵐ ξ ∂(volume : Measure ℝ), HasDerivAt g (g' ξ) ξ)
    (hu : ContDiff ℝ 1 u) :
    ∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt (fun t ↦ g (u t)) (g' (u x) * deriv u x) x := by
  have hu_diff : Differentiable ℝ u := hu.differentiable one_ne_zero
  filter_upwards [ae_mul_deriv_of_c1 hu hg] with x hx
  by_cases h0 : deriv u x = 0
  · rw [h0, mul_zero]; have hu0 : HasDerivAt u 0 x := h0 ▸ (hu_diff x).hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope_zero] at hu0 ⊢
    refine squeeze_zero_norm (fun τ ↦ ?_) (hu0.norm.const_mul (K : ℝ) |>.trans (by simp))
    simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul]
    have hd : |g (u (x + τ)) - g (u x)| ≤ (K : ℝ) * |u (x + τ) - u x| := by
      simpa [Real.dist_eq] using hlip.dist_le_mul (u (x + τ)) (u x)
    exact (mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans_eq (mul_left_comm _ _ _)
  · rw [← Function.comp_def]; exact (hx h0).comp x (hu_diff x).hasDerivAt

private theorem char_sq_integrable_and_integral_eq {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v φ : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold f v)
    (hφ : MeasureTheory.MemLp φ 2 (volume : Measure UnitAddCircle)) :
    MeasureTheory.MemLp (φ ∘ approxChar dt (f ∘ advectiveStep dt f v)) 2
        (volume : Measure UnitAddCircle) ∧
      IntegrableOn (fun x : ℝ ↦ deriv (approxCharLift dt (f ∘ advectiveStep dt f v)) x •
          (periodicLift φ (approxCharLift dt (f ∘ advectiveStep dt f v) x)) ^ 2)
        (Icc (0 : ℝ) 1) (volume : Measure ℝ) ∧
      ∫ x in Icc (0 : ℝ) 1, deriv (approxCharLift dt (f ∘ advectiveStep dt f v)) x •
          (periodicLift φ (approxCharLift dt (f ∘ advectiveStep dt f v) x)) ^ 2 =
        lpNormT 2 φ ^ 2 := by
  let ψ := φ ∘ approxChar dt (f ∘ advectiveStep dt f v)
  let XL := approxCharLift dt (f ∘ advectiveStep dt f v)
  have hXL_C1 := contDiff_approxCharLift_advectiveStep hs (by omega : 1 ≤ s - 1) hdt0 hf hv hdt
  have hXL_pos : ∀ x : ℝ, 1 / 2 ≤ deriv XL x := fun x ↦
    (deriv_approxCharLift_advectiveStep_mem_Icc hs hdt0 hf hv hdt x).1
  have hφL_meas := (aestronglyMeasurable_periodicLift_iff' φ).mpr hφ.aestronglyMeasurable
  have hψL_meas : AEStronglyMeasurable (periodicLift ψ) (volume : Measure ℝ) := by
    rw [show periodicLift ψ = (periodicLift φ) ∘ XL by ext x; simp [ψ, XL, periodicLift_apply]]
    exact ⟨fun x ↦ hφL_meas.mk (periodicLift φ) (XL x),
      hφL_meas.stronglyMeasurable_mk.comp_measurable hXL_C1.continuous.measurable,
      ae_of_ae_comp_c1_pos hXL_C1 (fun x ↦ by linarith [hXL_pos x]) hφL_meas.ae_eq_mk⟩
  have hψ_meas := (aestronglyMeasurable_periodicLift_iff' ψ).mp hψL_meas
  have hshift : XL 1 = XL 0 + 1 := by
    simpa [XL] using approxCharLift_add_one dt (f ∘ advectiveStep dt f v) 0
  have hsq_lift : (fun y : ℝ ↦ (periodicLift φ y) ^ 2) = periodicLift (fun z ↦ (φ z) ^ 2) := by
    ext y; simp [periodicLift_apply]
  have hg_int : IntegrableOn (fun y : ℝ ↦ (periodicLift φ y) ^ 2) (Icc (XL 0) (XL 1))
      (volume : Measure ℝ) := by
    rw [hshift, hsq_lift, integrableOn_Icc_iff_integrableOn_Ioc, periodicLift_def]
    exact (UnitAddCircle.measurePreserving_mk (XL 0)).integrable_comp_of_integrable
      hφ.integrable_sq
  have hjac_int := (MeasureTheory.integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg
    hXL_C1.continuous.continuousOn (fun x _ ↦ (hXL_C1.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ by linarith [hXL_pos x]) zero_le_one).mpr hg_int
  have hjac_eq : ∫ x in Icc (0 : ℝ) 1, deriv XL x • (periodicLift φ (XL x)) ^ 2 =
      lpNormT 2 φ ^ 2 := by
    have h1 := MeasureTheory.integral_Icc_deriv_smul_of_deriv_nonneg
      (g := fun y : ℝ ↦ (periodicLift φ y) ^ 2) hXL_C1.continuous.continuousOn
      (fun x _ ↦ (hXL_C1.differentiable one_ne_zero x).hasDerivAt)
      (fun x _ ↦ by linarith [hXL_pos x]) zero_le_one
    dsimp only [XL] at hshift
    rw [h1, hshift, hsq_lift, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith),
      ← integral_unitAddCircle_eq_intervalIntegral, ← lpNormT_two_sq_eq_integral hφ]
  have hψsq_int : IntegrableOn (periodicLift (fun z ↦ (ψ z) ^ 2)) (Icc (0 : ℝ) 1)
      (volume : Measure ℝ) := by
    refine (hjac_int.const_mul 2).mono' (by
      rw [show periodicLift (fun z ↦ (ψ z) ^ 2) = fun x ↦ (periodicLift ψ x) ^ 2 by
        ext x; simp [periodicLift_apply]]
      exact (hψL_meas.pow 2).restrict) ?_
    filter_upwards with x; simp only [periodicLift_apply, smul_eq_mul, Real.norm_eq_abs]
    have hx : ψ (x : UnitAddCircle) = φ (XL x : UnitAddCircle) := by simp [ψ, XL]
    rw [hx, abs_of_nonneg (sq_nonneg _)]
    nlinarith [hXL_pos x, sq_nonneg (φ (XL x : UnitAddCircle))]
  have hcomp := measurePreserving_coe_equivIoc'.integrable_comp_of_integrable
    (by simpa [IntegrableOn] using hψsq_int.congr_set_ae Ioc_ae_eq_Icc :
      Integrable (periodicLift (fun z ↦ (ψ z) ^ 2))
        ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) (0 + 1))))
  rw [show (periodicLift (fun z ↦ (ψ z) ^ 2)) ∘ (Subtype.val ∘ AddCircle.equivIoc (1 : ℝ) 0) =
    fun z ↦ (ψ z) ^ 2 by
    ext y; simp [Function.comp_apply, periodicLift_apply, AddCircle.coe_equivIoc]] at hcomp
  exact ⟨(MeasureTheory.memLp_two_iff_integrable_sq hψ_meas).mpr hcomp, hjac_int, hjac_eq⟩

/-- Composition with `approxChar dt (f ∘ advectiveStep dt f v)` preserves $L^2(\mathbb{T})$
membership when $\Delta t < \Delta t_1$. -/
theorem memLp_two_comp_approxChar_advectiveStep {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v φ : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold f v)
    (hφ : MeasureTheory.MemLp φ 2 (volume : Measure UnitAddCircle)) :
    MeasureTheory.MemLp (φ ∘ approxChar dt (f ∘ advectiveStep dt f v)) 2
      (volume : Measure UnitAddCircle) :=
  (char_sq_integrable_and_integral_eq hs hdt0 hf hv hdt hφ).1

/-- $L^2(\mathbb{T})$ Jacobian stability bound
$\|\phi \circ X_{\Delta t}^1[f \circ w]\|_{0,2} \le
(1 + 3 \Delta t |f|_{1,\infty}|v|_{1,\infty})\|\phi\|_{0,2}$ for
$w = \mathcal{S}_{\Delta t}^{\mathrm{A}}(v)$. -/
theorem lpNormT_two_comp_approxChar_advectiveStep_le {s : ℕ} (hs : 2 ≤ s) {dt : ℝ}
    (hdt0 : 0 ≤ dt) {f : ℝ → ℝ} {v φ : UnitAddCircle → ℝ} (hf : MemWInftyR s f)
    (hv : MemPeriodicHs s v) (hdt : dt < advectiveThreshold f v)
    (hφ : MeasureTheory.MemLp φ 2 (volume : Measure UnitAddCircle)) :
    lpNormT 2 (φ ∘ approxChar dt (f ∘ advectiveStep dt f v)) ≤
      (1 + 3 * dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ v) * lpNormT 2 φ := by
  let ψ := φ ∘ approxChar dt (f ∘ advectiveStep dt f v)
  let XL := approxCharLift dt (f ∘ advectiveStep dt f v)
  obtain ⟨hψ_mem, hjac_int, hjac_eq⟩ := char_sq_integrable_and_integral_eq hs hdt0 hf hv hdt hφ
  set a := wInftySeminormR 1 f * sobolevSeminormT 1 ∞ v * dt
  have ha0 : 0 ≤ a := mul_nonneg
    (mul_nonneg (wInftySeminormR_nonneg 1 f) (sobolevSeminormT_nonneg 1 ∞ v)) hdt0
  have ha3 : 3 * a < 1 := by linarith [((lt_advectiveThreshold_iff hdt0 f v).mp hdt).2]
  set c := 1 - (3 / 2 : ℝ) * a
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hc_le_deriv : ∀ x : ℝ, c ≤ deriv XL x := fun x ↦ by
    dsimp only [XL]; rw [(hasDerivAt_approxCharLift_advectiveStep hs hdt0 hf hv hdt x).deriv]
    have hw_le := (abs_deriv_wL_le hs hdt0 hf hv hdt x).trans
      (sobolevSeminormT_one_top_advectiveStep_le hs hdt0 hf hv hdt)
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul
      (abs_deriv_f_le hs hf (periodicLift (advectiveStep dt f v) x))
      hw_le (abs_nonneg _) (wInftySeminormR_nonneg 1 f)) hdt0
    have hprod : |deriv f (periodicLift (advectiveStep dt f v) x) *
        deriv (periodicLift (advectiveStep dt f v)) x * dt| ≤ (3 / 2 : ℝ) * a := by
      rw [abs_mul, abs_mul, abs_of_nonneg hdt0]; dsimp [a]; linarith
    dsimp [c]; linarith [(abs_le.mp hprod).2]
  have hψ_int : IntegrableOn (fun x : ℝ ↦ (periodicLift ψ x) ^ 2) (Icc (0 : ℝ) 1)
      (volume : Measure ℝ) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc,
      show (fun x ↦ (periodicLift ψ x) ^ 2) = (fun z ↦ (ψ z) ^ 2) ∘ QuotientAddGroup.mk by
        ext x; simp [periodicLift_apply]]
    simpa [IntegrableOn, zero_add, ψ] using
      (UnitAddCircle.measurePreserving_mk 0).integrable_comp_of_integrable hψ_mem.integrable_sq
  have hc_mul_sq : c * lpNormT 2 ψ ^ 2 ≤ lpNormT 2 φ ^ 2 := by
    rw [lpNormT_two_sq_eq_intervalIntegral hψ_mem, intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_const_mul, ← hjac_eq]
    refine MeasureTheory.setIntegral_mono_on (hψ_int.const_mul c) hjac_int measurableSet_Icc
      fun x _ ↦ ?_
    have hx : periodicLift ψ x = periodicLift φ (XL x) := by simp [ψ, XL, periodicLift_apply]
    simp only [smul_eq_mul]; rw [hx]
    exact mul_le_mul_of_nonneg_right (hc_le_deriv x) (sq_nonneg _)
  have hpoly_ge : 1 ≤ c * (1 + 3 * a) ^ 2 := by
    have : c * (1 + 3 * a) ^ 2 - 1 = (9 / 2 : ℝ) * a * (1 - 3 * a ^ 2) := by dsimp [c]; ring
    nlinarith [show 3 * a ^ 2 ≤ 1 by nlinarith]
  have hsq_le : lpNormT 2 ψ ^ 2 ≤ ((1 + 3 * a) * lpNormT 2 φ) ^ 2 :=
    le_of_mul_le_mul_left (calc c * lpNormT 2 ψ ^ 2 ≤ 1 * lpNormT 2 φ ^ 2 := by linarith
      _ ≤ (c * (1 + 3 * a) ^ 2) * lpNormT 2 φ ^ 2 :=
        mul_le_mul_of_nonneg_right hpoly_ge (sq_nonneg _)
      _ = c * ((1 + 3 * a) * lpNormT 2 φ) ^ 2 := by ring) hc_pos
  have hle := (abs_le_of_sq_le_sq' hsq_le (mul_nonneg (by linarith) (lpNormT_nonneg 2 φ))).2
  simpa [ψ, a, mul_assoc, mul_comm, mul_left_comm] using hle

/-- $L^2(\mathbb{T})$ stability bound
$\|\mathcal{S}_{\Delta t}^{\mathrm{A}}(v)\|_{0,2} \le
(1 + 3 \Delta t |f|_{1,\infty}|v|_{1,\infty})\|v\|_{0,2}$. -/
theorem lpNormT_two_advectiveStep_le {s : ℕ} (hs : 2 ≤ s) {dt : ℝ} (hdt0 : 0 ≤ dt)
    {f : ℝ → ℝ} {v : UnitAddCircle → ℝ} (hf : MemWInftyR s f) (hv : MemPeriodicHs s v)
    (hdt : dt < advectiveThreshold f v) :
    lpNormT 2 (advectiveStep dt f v) ≤
      (1 + 3 * dt * wInftySeminormR 1 f * sobolevSeminormT 1 ∞ v) * lpNormT 2 v := by
  have hfp : advectiveStep dt f v = v ∘ approxChar dt (f ∘ advectiveStep dt f v) :=
    funext fun z ↦ (isAdvectiveFixedPoint_iff dt f v (advectiveStep dt f v)).mp
      (isAdvectiveFixedPoint_advectiveStep_of_lt hs hdt0 hf hv hdt) z
  conv_lhs => rw [hfp]
  exact lpNormT_two_comp_approxChar_advectiveStep_le hs hdt0 hf hv hdt
    (memPeriodicHs_zero_iff v |>.mp (hv.mono (Nat.zero_le s)))

end Papers.arxiv_2508_03455
