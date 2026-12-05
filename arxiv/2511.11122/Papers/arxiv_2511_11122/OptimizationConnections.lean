module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuyang Huang, Dante Kalise, Hicham
   Kouhkouh, "Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence
   Rates", arXiv:2511.11122, https://arxiv.org/abs/2511.11122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MetricRegularity.LinearOpenness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2511_11122.Defs
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2511_11122.BellmanProps
import Papers.arxiv_2511_11122.CostAndLipschitz

/-!
# Connections to Classical Optimization Theory

Formalization of Sections 5.1--5.3 of Yuyang Huang, Dante Kalise, and Hicham Kouhkouh,
*Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence Rates*
(`arXiv:2511.11122`, standard Lean axioms):

1. **Polyak–Łojasiewicz inequality**: equivalence between value-function bound `(B)` and the PL
   gradient inequality `\frac{1}{2}\|D u_\lambda(x)\|^2 \ge (K - \lambda) u_\lambda(x)` at
   differentiability points, almost everywhere via Rademacher's theorem, and globally for
   everywhere-differentiable value functions.
2. **Smooth strongly convex functions**: quadratic upper bound from local `L`-smoothness `(G1)`,
   first-order quadratic lower bound from `μ`-strong convexity `(G2)`, uniqueness of the global
   minimizer `\mathfrak{M} = \{x^*\}`, and two-sided quadratic growth `(D)`.
3. **Metric regularity**: Fenchel–Moreau subdifferential bridge via `TauCeti.subdifferential`,
   characterization `(\partial f)^{-1}(0) = \mathfrak{M}`, subgradient residual bound, and metric
   regularity at `0` with modulus `2 / \mathfrak{c}_1`.

Section 5.4 (bounded truncation and benchmark optimization examples) is formalized in
`Papers/arxiv_2511_11122/OptimizationExamples.lean`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2511_11122
variable {n : ℕ}

/-! ### Polyak–Łojasiewicz condition -/
section PolyakLojasiewicz

private lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : E → ℝ} {x v : E} (hg : DifferentiableAt ℝ g x) (t : ℝ)
    (ht : t = 0) :
    HasDerivAt (fun s : ℝ ↦ g (x + s • v)) (inner ℝ (gradient g x) v) t := by
  subst ht
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
    have h0 := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    rwa [one_smul] at h0
  have hg' : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hg.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ g (x + s • v)) ((fderiv ℝ g x) v) 0 :=
    hg'.comp_hasDerivAt 0 hline
  rwa [inner_gradient_left]

private lemma norm_gradient_valueFun_le {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh) (hM : √(2 * (fHigh - fLow)) ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} :
    ‖gradient (valueFun lam M f) x‖ ≤ √(2 * (fHigh - fLow)) := by
  have hlip := lipschitzWith_valueFun hlam hf hM
  have h1 := norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at h1
  simpa only [gradient, LinearIsometryEquiv.norm_map] using h1

private lemma hjb_ge_of_differentiableAt {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh) (hM : √(2 * (fHigh - fLow)) ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hdu : DifferentiableAt ℝ (valueFun lam M f) x) :
    lam * valueFun lam M f x + (1 / 2 : ℝ) * ‖gradient (valueFun lam M f) x‖ ^ 2 ≤ f x := by
  set u := valueFun lam M f
  set p := gradient u x
  have hc_norm : ‖-p‖ ≤ M := by
    rw [norm_neg]; exact (norm_gradient_valueFun_le hlam hf hM).trans hM
  have hα : IsAdmissibleCtrl M (fun _ : ℝ ↦ -p) := IsAdmissibleCtrl.const hc_norm
  have hmono := bellmanMonotoneFun_monotoneOn hlam hf x hα
  let φ : ℝ → ℝ := fun s ↦ ((1 / 2 : ℝ) * ‖-p‖ ^ 2 + f (x + s • (-p))) * Real.exp (-lam * s)
  have hφ_cont : Continuous φ :=
    (continuous_const.add (hf.continuous.comp (continuous_const.add
      (continuous_id.smul continuous_const)))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hd_int : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, φ s) (φ 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 0)
      (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 0)) hφ_cont.continuousAt
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam) 0 := by
    simpa only [id_eq, mul_zero, Real.exp_zero, one_mul, mul_one] using
      ((hasDerivAt_id (0 : ℝ)).const_mul (-lam)).exp
  have hd_u : HasDerivAt (fun t : ℝ ↦ u (x + t • (-p))) (inner ℝ p (-p)) 0 :=
    hasDerivAt_line hdu 0 rfl
  have hd_tail : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t) * u (x + t • (-p)))
      ((-lam) * u x + 1 * inner ℝ p (-p)) 0 := by
    have hmul : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t) * u (x + t • (-p)))
        ((-lam) * u (x + (0 : ℝ) • (-p)) + Real.exp (-lam * 0) * inner ℝ p (-p)) 0 :=
      hd_exp.mul hd_u
    simpa only [zero_smul, add_zero, mul_zero, Real.exp_zero] using hmul
  have hd_tot : HasDerivAt
      (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, φ s) + Real.exp (-lam * t) * u (x + t • (-p)))
      (φ 0 + ((-lam) * u x + 1 * inner ℝ p (-p))) 0 := hd_int.add hd_tail
  have hslope_tot : Tendsto
      (fun t : ℝ ↦ ((∫ s in (0 : ℝ)..t, φ s) + Real.exp (-lam * t) * u (x + t • (-p)) - u x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (φ 0 + ((-lam) * u x + 1 * inner ℝ p (-p)))) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hd_tot.tendsto_slope_zero_right
  have hnonneg : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 ≤ ((∫ s in (0 : ℝ)..t, φ s) + Real.exp (-lam * t) * u (x + t • (-p)) - u x) / t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    have hm := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht0.le ht0.le
    rw [bellmanMonotoneFun_zero, bellmanMonotoneFun_apply,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht0.le] at hm
    simp only [ctrlTrajectory_const] at hm
    exact div_nonneg (sub_nonneg.2 hm) ht0.le
  have h0le := ge_of_tendsto hslope_tot hnonneg
  have hφ0 : φ 0 = (1 / 2 : ℝ) * ‖p‖ ^ 2 + f x := by
    simp [φ, norm_neg]
  rw [hφ0, inner_neg_right, real_inner_self_eq_norm_sq] at h0le
  linarith

private lemma hjb_le_of_differentiableAt {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh) (hM0 : 0 ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hdu : DifferentiableAt ℝ (valueFun lam M f) x) :
    f x ≤ lam * valueFun lam M f x + (1 / 2 : ℝ) * ‖gradient (valueFun lam M f) x‖ ^ 2 := by
  set u := valueFun lam M f
  set p := gradient u x
  suffices hε : ∀ ε > 0,
      f x - lam * u x - (1 / 2 : ℝ) * ‖p‖ ^ 2 ≤ (2 + M) * ε by
    by_contra hlt
    push Not at hlt
    set gap := f x - lam * u x - (1 / 2 : ℝ) * ‖p‖ ^ 2
    have hgap : 0 < gap := by dsimp [gap]; linarith
    have htest := hε (gap / (2 * (2 + M))) (div_pos hgap (by positivity))
    have hsimp : (2 + M) * (gap / (2 * (2 + M))) = gap / 2 := by
      have hne : (2 + M : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  intro ε hε
  obtain ⟨δf, hδf, hball_f⟩ := Metric.continuousAt_iff.1 hf.continuous.continuousAt ε hε
  have hgrad := hdu.hasFDerivAt.isLittleO
  rw [Asymptotics.isLittleO_iff] at hgrad
  obtain ⟨δu, hδu, hball_u⟩ := Metric.eventually_nhds_iff.1 (hgrad hε)
  have hd_exp : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-lam * t)) / lam) 1 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam) 0 := by
      simpa only [id_eq, mul_zero, Real.exp_zero, one_mul, mul_one] using
        ((hasDerivAt_id (0 : ℝ)).const_mul (-lam)).exp
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-lam * t)) / lam) ((0 - -lam) / lam) 0 :=
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h0).div_const lam
    have heq : ((0 - -lam) / lam : ℝ) = 1 := by field_simp [hlam.ne']; ring
    rwa [heq] at h1
  have hlim_q : Tendsto (fun t : ℝ ↦
      f x * (((1 - Real.exp (-lam * t)) / lam) / t) +
      u x * ((Real.exp (-lam * t) - 1) / t) -
      (1 / 2 : ℝ) * ‖p‖ ^ 2 * Real.exp (-lam * t))
      (𝓝[>] 0) (𝓝 (f x * 1 + u x * (-lam) - (1 / 2 : ℝ) * ‖p‖ ^ 2 * 1)) := by
    have hexp0 : HasDerivAt (fun t : ℝ ↦ Real.exp (-lam * t)) (-lam) 0 := by
      simpa only [id_eq, mul_zero, Real.exp_zero, one_mul, mul_one] using
        ((hasDerivAt_id (0 : ℝ)).const_mul (-lam)).exp
    have hc_exp : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun t : ℝ ↦ Real.exp (-lam * t)) := by fun_prop
      have hc0 : Tendsto (fun t : ℝ ↦ Real.exp (-lam * t)) (𝓝 0) (𝓝 (Real.exp (-lam * 0))) :=
        hc.tendsto 0
      rw [mul_zero, Real.exp_zero] at hc0
      exact hc0.mono_left nhdsWithin_le_nhds
    have hs1 : Tendsto (fun t : ℝ ↦ ((1 - Real.exp (-lam * t)) / lam) / t)
        (𝓝[>] 0) (𝓝 1) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hd_exp.tendsto_slope_zero_right
    have hs2 : Tendsto (fun t : ℝ ↦ (Real.exp (-lam * t) - 1) / t)
        (𝓝[>] 0) (𝓝 (-lam)) := by
      simpa [smul_eq_mul, div_eq_inv_mul] using hexp0.tendsto_slope_zero_right
    exact ((hs1.const_mul (f x)).add (hs2.const_mul (u x))).sub
      (hc_exp.const_mul ((1 / 2 : ℝ) * ‖p‖ ^ 2))
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      f x * (((1 - Real.exp (-lam * t)) / lam) / t) +
      u x * ((Real.exp (-lam * t) - 1) / t) -
      (1 / 2 : ℝ) * ‖p‖ ^ 2 * Real.exp (-lam * t) ≤ (2 + M) * ε := by
    set tMax := min (δf / (M + 1)) (δu / (M + 1))
    have htMax : 0 < tMax := lt_min (div_pos hδf (by positivity)) (div_pos hδu (by positivity))
    have hM1 : 0 < M + 1 := by positivity
    filter_upwards [Ioo_mem_nhdsGT htMax] with t ht
    have ht0 : 0 < t := ht.1
    have ht_lt : t < tMax := ht.2
    have hMt_f : M * t < δf := by
      have h1 : t < δf / (M + 1) := ht_lt.trans_le (min_le_left _ _)
      have h2 : t * (M + 1) < δf := (lt_div_iff₀ hM1).1 h1
      nlinarith
    have hMt_u : M * t < δu := by
      have h1 : t < δu / (M + 1) := ht_lt.trans_le (min_le_right _ _)
      have h2 : t * (M + 1) < δu := (lt_div_iff₀ hM1).1 h1
      nlinarith
    set S := {v | ∃ α, IsAdmissibleCtrl M α ∧
      v = (∫ s in (0 : ℝ)..t, ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) *
        Real.exp (-lam * s)) + Real.exp (-lam * t) * u (ctrlTrajectory x α t)}
    have hSne : S.Nonempty := ⟨_, fun _ ↦ 0, IsAdmissibleCtrl.zero hM0, rfl⟩
    have hdpp := valueFun_dpp hlam hM0 ht0.le hf x
    obtain ⟨_, ⟨α, hα, rfl⟩, hα_lt⟩ := exists_lt_of_csInf_lt hSne
      (show sInf S < u x + ε * t by rw [← hdpp]; linarith [mul_pos hε ht0])
    set z := ctrlTrajectory x α t
    have hzx : ‖z - x‖ ≤ M * t := by
      simpa [z, ctrlTrajectory_zero, sub_zero, abs_of_nonneg ht0.le] using
        norm_ctrlTrajectory_sub_le x hα le_rfl ht0.le
    have hu_rem : |u z - u x - inner ℝ p (z - x)| ≤ ε * (M * t) := by
      have h := hball_u (show dist z x < δu by rw [dist_eq_norm]; exact hzx.trans_lt hMt_u)
      rw [Real.norm_eq_abs, ← inner_gradient_left] at h
      exact h.trans (mul_le_mul_of_nonneg_left hzx hε.le)
    have hinner_int : inner ℝ p (z - x) = ∫ s in (0 : ℝ)..t, inner ℝ p (α s) := by
      have hsub : z - x = ∫ s in (0 : ℝ)..t, α s := by simp [z, ctrlTrajectory_apply]
      rw [hsub]
      simpa only [innerSL_apply_apply] using
        ((innerSL ℝ p).intervalIntegral_comp_comm (hα.intervalIntegrable le_rfl ht0.le)).symm
    have hI_run : IntervalIntegrable
        (fun s ↦ ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s))
        volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le).2
        ((hα.costFunctional_integrableOn hlam hf x).mono_set Ioc_subset_Ioi_self)
    have hI_lin : IntervalIntegrable
        (fun s ↦ Real.exp (-lam * t) * inner ℝ p (α s)) volume 0 t := by
      have hI_p : IntervalIntegrable (fun s ↦ inner ℝ p (α s)) volume 0 t := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le]
        exact (innerSL ℝ p).integrable_comp (hα.integrableOn_Ioc le_rfl)
      exact hI_p.const_mul _
    have hI_low : IntervalIntegrable
        (fun s ↦ f x * Real.exp (-lam * s) - ε -
          (1 / 2 : ℝ) * ‖p‖ ^ 2 * Real.exp (-lam * t)) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) 0 t
    have hcomb_int : ∫ s in (0 : ℝ)..t,
        (f x * Real.exp (-lam * s) - ε - (1 / 2 : ℝ) * ‖p‖ ^ 2 * Real.exp (-lam * t)) ≤
        (∫ s in (0 : ℝ)..t,
          ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)) +
        Real.exp (-lam * t) * ∫ s in (0 : ℝ)..t, inner ℝ p (α s) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hI_run hI_lin]
      refine intervalIntegral.integral_mono_on ht0.le hI_low (hI_run.add hI_lin) fun s hs ↦ ?_
      have hs0 : 0 ≤ s := hs.1
      have hst : s ≤ t := hs.2
      have hdist_s : dist (ctrlTrajectory x α s) x < δf := by
        rw [dist_eq_norm]
        have hns := norm_ctrlTrajectory_sub_le x hα le_rfl hs0
        rw [ctrlTrajectory_zero, sub_zero, abs_of_nonneg hs0] at hns
        exact (hns.trans (mul_le_mul_of_nonneg_left hst hM0)).trans_lt hMt_f
      have hfs_dist := hball_f hdist_s
      rw [Real.dist_eq] at hfs_dist
      have hfs : -ε < f (ctrlTrajectory x α s) - f x := (abs_lt.1 hfs_dist).1
      have hexp_le1 : Real.exp (-lam * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have hexp_ts : Real.exp (-lam * t) ≤ Real.exp (-lam * s) :=
        Real.exp_le_exp.2 (by nlinarith)
      have hsq : -(1 / 2 : ℝ) * ‖p‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖α s‖ ^ 2 + inner ℝ p (α s) := by
        have h0 : 0 ≤ (1 / 2 : ℝ) * ‖α s + p‖ ^ 2 := by positivity
        rw [norm_add_sq_real, real_inner_comm] at h0
        linarith
      have hquad : -(1 / 2 : ℝ) * ‖p‖ ^ 2 * Real.exp (-lam * t) ≤
          (1 / 2 : ℝ) * ‖α s‖ ^ 2 * Real.exp (-lam * s) +
          Real.exp (-lam * t) * inner ℝ p (α s) := by
        have h1 := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-lam * t)).le
        have h2 : (1 / 2 : ℝ) * ‖α s‖ ^ 2 * Real.exp (-lam * t) ≤
            (1 / 2 : ℝ) * ‖α s‖ ^ 2 * Real.exp (-lam * s) :=
          mul_le_mul_of_nonneg_left hexp_ts (by positivity)
        linarith
      have hf_term : f x * Real.exp (-lam * s) - ε ≤
          f (ctrlTrajectory x α s) * Real.exp (-lam * s) := by
        have hpos_e := (Real.exp_pos (-lam * s)).le
        nlinarith
      change f x * Real.exp (-lam * s) - ε - (1 / 2 : ℝ) * ‖p‖ ^ 2 * Real.exp (-lam * t) ≤
        ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s) +
          Real.exp (-lam * t) * inner ℝ p (α s)
      linarith
    have hint_exp : ∫ s in (0 : ℝ)..t, Real.exp (-lam * s) =
        (1 - Real.exp (-lam * t)) / lam := by
      have hd : ∀ s ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun r ↦ Real.exp (-lam * r) / (-lam)) (Real.exp (-lam * s)) s := fun s _ ↦ by
        have h1 := ((hasDerivAt_id s).const_mul (-lam)).exp.div_const (-lam)
        simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ (neg_ne_zero.2 hlam.ne')] using h1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 t), mul_zero, Real.exp_zero]
      have hne := hlam.ne'; field_simp; ring
    have hint_low : ∫ s in (0 : ℝ)..t,
        (f x * Real.exp (-lam * s) - ε - (1 / 2 : ℝ) * ‖p‖ ^ 2 * Real.exp (-lam * t)) =
        f x * ((1 - Real.exp (-lam * t)) / lam) -
          (ε + (1 / 2 : ℝ) * ‖p‖ ^ 2 * Real.exp (-lam * t)) * t := by
      have hsub_eq : (fun s ↦ f x * Real.exp (-lam * s) - ε -
          (1 / 2 : ℝ) * ‖p‖ ^ 2 * Real.exp (-lam * t)) =
          fun s ↦ f x * Real.exp (-lam * s) -
            (ε + (1 / 2 : ℝ) * ‖p‖ ^ 2 * Real.exp (-lam * t)) := funext fun _ ↦ by ring
      rw [hsub_eq, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 t) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, hint_exp, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_comm t]
    rw [hint_low, ← hinner_int] at hcomb_int
    have hexp_t_le1 : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hexp_t_pos : 0 ≤ Real.exp (-lam * t) := (Real.exp_pos _).le
    have hu_lower : u x + inner ℝ p (z - x) - ε * (M * t) ≤ u z := by
      linarith [(abs_le.1 hu_rem).1]
    have htail_lower : Real.exp (-lam * t) * (u x + inner ℝ p (z - x) - ε * (M * t)) ≤
        Real.exp (-lam * t) * u z := mul_le_mul_of_nonneg_left hu_lower hexp_t_pos
    have herr_mul : Real.exp (-lam * t) * (ε * (M * t)) ≤ ε * (M * t) :=
      mul_le_of_le_one_left (by positivity) hexp_t_le1
    have hα_lt' : (∫ s in (0 : ℝ)..t,
        ((1 / 2 : ℝ) * ‖α s‖ ^ 2 + f (ctrlTrajectory x α s)) * Real.exp (-lam * s)) +
        Real.exp (-lam * t) * u z < u x + ε * t := hα_lt
    have htot_t : f x * ((1 - Real.exp (-lam * t)) / lam) +
        (Real.exp (-lam * t) - 1) * u x -
        (1 / 2 : ℝ) * ‖p‖ ^ 2 * Real.exp (-lam * t) * t ≤ (2 + M) * ε * t := by
      linarith
    have hdiv : (f x * ((1 - Real.exp (-lam * t)) / lam) +
        (Real.exp (-lam * t) - 1) * u x -
        (1 / 2 : ℝ) * ‖p‖ ^ 2 * Real.exp (-lam * t) * t) / t =
        f x * (((1 - Real.exp (-lam * t)) / lam) / t) +
        u x * ((Real.exp (-lam * t) - 1) / t) -
        (1 / 2 : ℝ) * ‖p‖ ^ 2 * Real.exp (-lam * t) := by
      have hne := ht0.ne'; field_simp
    have htot_div : (f x * ((1 - Real.exp (-lam * t)) / lam) +
        (Real.exp (-lam * t) - 1) * u x -
        (1 / 2 : ℝ) * ‖p‖ ^ 2 * Real.exp (-lam * t) * t) / t ≤ (2 + M) * ε :=
      (div_le_iff₀ ht0).2 htot_t
    linarith
  have hlim_le := le_of_tendsto hlim_q hev
  linarith

private lemma hjb_eq_of_differentiableAt {lam M fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh) (hM : √(2 * (fHigh - fLow)) ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hdu : DifferentiableAt ℝ (valueFun lam M f) x) :
    lam * valueFun lam M f x + (1 / 2 : ℝ) * ‖gradient (valueFun lam M f) x‖ ^ 2 = f x :=
  le_antisymm (hjb_ge_of_differentiableAt hlam hf hM hdu)
    (hjb_le_of_differentiableAt hlam hf ((Real.sqrt_nonneg _).trans hM) hdu)

private lemma shifted_hjb_eq_of_differentiableAt {lam M fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) {x : EuclideanSpace ℝ (Fin n)}
    (hdu : DifferentiableAt ℝ (shiftedValueFun lam M f) x) :
    lam * shiftedValueFun lam M f x +
      (1 / 2 : ℝ) * ‖gradient (shiftedValueFun lam M f) x‖ ^ 2 = shiftedObj f x := by
  have hfn : shiftedValueFun lam M f = valueFun lam M (shiftedObj f) :=
    funext (shiftedValueFun_def lam M f)
  rw [hfn] at hdu ⊢
  exact hjb_eq_of_differentiableAt hlam hf.shiftedObj (by simpa using hM) hdu

/-- Pointwise equivalence between `K * u_λ(x) ≤ f(x)` and the Polyak–Łojasiewicz inequality
`(K - λ) * u_λ(x) ≤ (1/2) * ‖∇ u_λ(x)‖²` at every point of differentiability of `valueFun`. -/
theorem pl_iff_at_differentiableAt {lam M K fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh) (hM : √(2 * (fHigh - fLow)) ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hdu : DifferentiableAt ℝ (valueFun lam M f) x) :
    K * valueFun lam M f x ≤ f x ↔
      (K - lam) * valueFun lam M f x ≤ (1 / 2 : ℝ) * ‖gradient (valueFun lam M f) x‖ ^ 2 := by
  rw [← hjb_eq_of_differentiableAt hlam hf hM hdu]
  constructor <;> intro h <;> linarith

/-- Pointwise equivalence between `K * \tilde{u}_λ(x) ≤ \tilde{f}(x)` and the shifted
Polyak–Łojasiewicz inequality `(K - λ) * \tilde{u}_λ(x) ≤ (1/2) * ‖∇ \tilde{u}_λ(x)‖²` at every
point of differentiability of `shiftedValueFun`. -/
theorem shifted_pl_iff_at_differentiableAt {lam M K fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M) {x : EuclideanSpace ℝ (Fin n)}
    (hdu : DifferentiableAt ℝ (shiftedValueFun lam M f) x) :
    K * shiftedValueFun lam M f x ≤ shiftedObj f x ↔
      (K - lam) * shiftedValueFun lam M f x ≤
        (1 / 2 : ℝ) * ‖gradient (shiftedValueFun lam M f) x‖ ^ 2 := by
  rw [← shifted_hjb_eq_of_differentiableAt hlam hf hM hdu]
  constructor <;> intro h <;> linarith

/-- Under `(A1)` and `(B)` with `M ≥ √(2(fHigh - fLow))`, the Polyak–Łojasiewicz inequality holds
almost everywhere on `ℝⁿ`. -/
theorem HasValuePL.ae_pl_ineq {lam M K fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hM : √(2 * (fHigh - fLow)) ≤ M)
    (hPL : HasValuePL lam M K f) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n),
      (K - lam) * valueFun lam M f x ≤ (1 / 2 : ℝ) * ‖gradient (valueFun lam M f) x‖ ^ 2 := by
  filter_upwards [(lipschitzWith_valueFun hPL.lam_pos hf hM).ae_differentiableAt] with x hdx
  exact (pl_iff_at_differentiableAt hPL.lam_pos hf hM hdx).1 (hPL.le_obj x)

/-- Under `(A1)` and shifted `(B)` with `M ≥ √(2(fHigh - fLow))`, the shifted Polyak–Łojasiewicz
inequality holds almost everywhere on `ℝⁿ`. -/
theorem HasShiftedValuePL.ae_pl_ineq {lam M K fLow fHigh : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsNiceObj f fLow fHigh) (hM : √(2 * (fHigh - fLow)) ≤ M)
    (hPL : HasShiftedValuePL lam M K f) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n),
      (K - lam) * shiftedValueFun lam M f x ≤
        (1 / 2 : ℝ) * ‖gradient (shiftedValueFun lam M f) x‖ ^ 2 := by
  have hfn : shiftedValueFun lam M f = valueFun lam M (shiftedObj f) :=
    funext (shiftedValueFun_def lam M f)
  have hlip : LipschitzWith (Real.toNNReal √(2 * (fHigh - fLow))) (shiftedValueFun lam M f) := by
    rw [hfn]; simpa using lipschitzWith_valueFun hPL.lam_pos hf.shiftedObj (by simpa using hM)
  filter_upwards [hlip.ae_differentiableAt] with x hdx
  exact (shifted_pl_iff_at_differentiableAt hPL.lam_pos hf hM hdx).1 (hPL.le_shiftedObj x)

/-- Conversely, if the shifted PL inequality holds almost everywhere, then
`K * shiftedValueFun lam M f x ≤ shiftedObj f x` holds almost everywhere. -/
theorem ae_le_shiftedObj_of_ae_shifted_pl_ineq {lam M K fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hf : IsNiceObj f fLow fHigh)
    (hM : √(2 * (fHigh - fLow)) ≤ M)
    (hpl : ∀ᵐ x : EuclideanSpace ℝ (Fin n),
      (K - lam) * shiftedValueFun lam M f x ≤
        (1 / 2 : ℝ) * ‖gradient (shiftedValueFun lam M f) x‖ ^ 2) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n), K * shiftedValueFun lam M f x ≤ shiftedObj f x := by
  have hfn : shiftedValueFun lam M f = valueFun lam M (shiftedObj f) :=
    funext (shiftedValueFun_def lam M f)
  have hlip : LipschitzWith (Real.toNNReal √(2 * (fHigh - fLow))) (shiftedValueFun lam M f) := by
    rw [hfn]; simpa using lipschitzWith_valueFun hlam hf.shiftedObj (by simpa using hM)
  filter_upwards [hlip.ae_differentiableAt, hpl] with x hdx hx
  exact (shifted_pl_iff_at_differentiableAt hlam hf hM hdx).2 hx

/-- When `valueFun lam M f` is everywhere differentiable (classical HJB solution), Assumption `(B)`
is equivalent to the global Polyak–Łojasiewicz inequality. -/
theorem hasValuePL_iff_pl_of_differentiable {lam M K fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hK : lam < K)
    (hf : IsNiceObj f fLow fHigh) (hM : √(2 * (fHigh - fLow)) ≤ M)
    (hdu : Differentiable ℝ (valueFun lam M f)) :
    HasValuePL lam M K f ↔ ∀ x,
      (K - lam) * valueFun lam M f x ≤ (1 / 2 : ℝ) * ‖gradient (valueFun lam M f) x‖ ^ 2 := by
  rw [hasValuePL_iff]
  exact ⟨fun h x ↦ (pl_iff_at_differentiableAt hlam hf hM (hdu x)).1 (h.2.2 x),
    fun h ↦ ⟨hlam, hK, fun x ↦ (pl_iff_at_differentiableAt hlam hf hM (hdu x)).2 (h x)⟩⟩

/-- When `shiftedValueFun lam M f` is everywhere differentiable, shifted Assumption `(B)` is
equivalent to the global shifted Polyak–Łojasiewicz inequality. -/
theorem hasShiftedValuePL_iff_pl_of_differentiable {lam M K fLow fHigh : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hK : lam < K)
    (hf : IsNiceObj f fLow fHigh) (hM : √(2 * (fHigh - fLow)) ≤ M)
    (hdu : Differentiable ℝ (shiftedValueFun lam M f)) :
    HasShiftedValuePL lam M K f ↔ ∀ x,
      (K - lam) * shiftedValueFun lam M f x ≤
        (1 / 2 : ℝ) * ‖gradient (shiftedValueFun lam M f) x‖ ^ 2 := by
  rw [hasShiftedValuePL_iff]
  exact ⟨fun h x ↦ (shifted_pl_iff_at_differentiableAt hlam hf hM (hdu x)).1 (h.2.2 x),
    fun h ↦ ⟨hlam, hK, fun x ↦ (shifted_pl_iff_at_differentiableAt hlam hf hM (hdu x)).2 (h x)⟩⟩

end PolyakLojasiewicz

/-! ### Smooth strongly convex functions -/
section SmoothStronglyConvex

/-- Local `L`-smoothness `(G1)` implies the quadratic upper bound
`f y ≤ f x + ⟪∇f(x), y - x⟫ + (L / 2) ‖y - x‖²` whenever the segment `[x, y]` lies in
`{z | infDist z (globalMinimizers f) ≤ r}`. -/
theorem IsLocallySmoothNearMin.quad_upper_bound_of_segment {r L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hG1 : IsLocallySmoothNearMin f r L)
    {x y : EuclideanSpace ℝ (Fin n)}
    (hseg : segment ℝ x y ⊆ {z | Metric.infDist z (globalMinimizers f) ≤ r}) :
    f y ≤ f x + inner ℝ (gradient f x) (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by
  rw [isLocallySmoothNearMin_iff] at hG1
  rcases hG1 with ⟨_, _, hdiff, hlip⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1,
      Metric.infDist (x + t • (y - x)) (globalMinimizers f) ≤ r := fun t ht ↦ by
    have hlin : x + t • (y - x) = (1 - t) • x + t • y := by module
    rw [hlin]
    exact hseg ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, by ring, rfl⟩
  have hx : Metric.infDist x (globalMinimizers f) ≤ r := by
    simpa using hmem 0 ⟨le_rfl, zero_le_one⟩
  let g : ℝ → ℝ := fun t ↦
    f (x + t • (y - x)) - f x - t * inner ℝ (gradient f x) (y - x) -
      (L / 2) * t ^ 2 * ‖y - x‖ ^ 2
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g (inner ℝ (gradient f (x + t • (y - x)) - gradient f x) (y - x) -
        L * t * ‖y - x‖ ^ 2) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      have h0 := ((hasDerivAt_id' t).smul_const (y - x)).const_add x
      rwa [one_smul] at h0
    have hf_t : HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x)))
        (inner ℝ (gradient f (x + t • (y - x))) (y - x)) t := by
      have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x)))
          ((fderiv ℝ f (x + t • (y - x))) (y - x)) t :=
        (hdiff _ (hmem t ht)).hasFDerivAt.comp_hasDerivAt t hline
      rwa [inner_gradient_left]
    have hlin_t : HasDerivAt (fun s : ℝ ↦ s * inner ℝ (gradient f x) (y - x))
        (inner ℝ (gradient f x) (y - x)) t := by
      have h0 := (hasDerivAt_id' t).mul_const (inner ℝ (gradient f x) (y - x))
      rwa [one_mul] at h0
    have hquad_t : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖y - x‖ ^ 2)
        (L * t * ‖y - x‖ ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖y - x‖ ^ 2)
          ((L / 2) * ((2 : ℝ) * t ^ (2 - 1)) * ‖y - x‖ ^ 2) t :=
        ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖y - x‖ ^ 2)
      have heq : (L / 2) * ((2 : ℝ) * t ^ (2 - 1)) * ‖y - x‖ ^ 2 = L * t * ‖y - x‖ ^ 2 := by ring
      rwa [heq] at h1
    have htot : HasDerivAt g
        (inner ℝ (gradient f (x + t • (y - x))) (y - x) -
          inner ℝ (gradient f x) (y - x) - L * t * ‖y - x‖ ^ 2) t :=
      ((hf_t.sub_const (f x)).sub hlin_t).sub hquad_t
    rwa [← inner_sub_left] at htot
  have hg_cont : ContinuousOn g (Icc 0 1) := fun t ht ↦
    (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_anti : AntitoneOn g (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hg_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      rw [(hg_deriv t ht_mem).deriv]
      have hcs := real_inner_le_norm (gradient f (x + t • (y - x)) - gradient f x) (y - x)
      have hgl := hlip (x + t • (y - x)) (hmem t ht_mem) x hx
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le] at hgl
      nlinarith [norm_nonneg (y - x)]
  have h10 : g 1 ≤ g 0 := hg_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = f y - f x - inner ℝ (gradient f x) (y - x) - (L / 2) * ‖y - x‖ ^ 2 := by
    simp [g, one_smul, add_sub_cancel]
  linarith

/-- First-order quadratic lower bound for a `μ`-strongly convex function at any point of
differentiability `x ∈ Ω`. -/
theorem quad_lower_bound_of_strongConvexOn {Ω : Set (EuclideanSpace ℝ (Fin n))} {μ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hsc : StrongConvexOn Ω μ f)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) (hy : y ∈ Ω) (hdx : DifferentiableAt ℝ f x) :
    f x + inner ℝ (gradient f x) (y - x) + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y := by
  have hd : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) (inner ℝ (gradient f x) (y - x)) 0 := by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) 0 := by
      have h0 := ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x
      rwa [one_smul] at h0
    have hdx' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (y - x)) := by
      simpa only [zero_smul, add_zero] using hdx.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) ((fderiv ℝ f x) (y - x)) 0 :=
      hdx'.comp_hasDerivAt 0 hline
    rwa [inner_gradient_left]
  have hlim_rhs : Tendsto (fun t : ℝ ↦ f y - f x - (1 - t) * (μ / 2 * ‖y - x‖ ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (f y - f x - (1 - 0) * (μ / 2 * ‖y - x‖ ^ 2))) := by
    have hc : Continuous (fun t : ℝ ↦ f y - f x - (1 - t) * (μ / 2 * ‖y - x‖ ^ 2)) := by fun_prop
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_lhs : Tendsto (fun t : ℝ ↦ (f (x + t • (y - x)) - f x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (gradient f x) (y - x))) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (f (x + t • (y - x)) - f x) / t ≤ f y - f x - (1 - t) * (μ / 2 * ‖y - x‖ ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    have hineq := hsc.2 hy hx ht0.le (sub_nonneg.2 ht1.le) (by ring)
    dsimp only at hineq
    have hcomb : t • y + (1 - t) • x = x + t • (y - x) := by module
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hineq
    exact (div_le_iff₀ ht0).2 (by nlinarith)
  have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hev
  linarith

/-- Under `(G2)`, if `f` is differentiable at `x` with `infDist x (globalMinimizers f) ≤ r`, then
`f x + ⟪∇f(x), y - x⟫ + (μ / 2) ‖y - x‖² ≤ f y` for all `y` in the `r`-tube. -/
theorem IsStronglyConvexNearMin.quad_lower_bound {r μ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hG2 : IsStronglyConvexNearMin f r μ) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : Metric.infDist x (globalMinimizers f) ≤ r)
    (hy : Metric.infDist y (globalMinimizers f) ≤ r) (hdx : DifferentiableAt ℝ f x) :
    f x + inner ℝ (gradient f x) (y - x) + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y :=
  quad_lower_bound_of_strongConvexOn (isStronglyConvexNearMin_iff.1 hG2).2.2 hx hy hdx

/-- If `f` is bounded below and satisfies both `(G1)` and `(G2)`, then `f` has a unique global
minimizer `x*` (`globalMinimizers f = {x*}`), and `f` satisfies the two-sided quadratic sandwich
`(μ / 2) ‖x - x*‖² ≤ f x - globalMinVal f ≤ (L / 2) ‖x - x*‖²` on `{infDist(·, M) ≤ r}`. -/
theorem unique_minimizer_and_bounds_of_smooth_stronglyConvex {r L μ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hbdd : BddBelow (Set.range f))
    (hG1 : IsLocallySmoothNearMin f r L) (hG2 : IsStronglyConvexNearMin f r μ) :
    ∃ xStar : EuclideanSpace ℝ (Fin n), globalMinimizers f = {xStar} ∧
      ∀ x, Metric.infDist x (globalMinimizers f) ≤ r →
        (μ / 2) * ‖x - xStar‖ ^ 2 ≤ f x - globalMinVal f ∧
          f x - globalMinVal f ≤ (L / 2) * ‖x - xStar‖ ^ 2 := by
  have hG1' := isLocallySmoothNearMin_iff.1 hG1
  have hG2' := isStronglyConvexNearMin_iff.1 hG2
  rcases hG1' with ⟨hr, _, hdiff, _⟩
  rcases hG2' with ⟨_, hμ, hsc⟩
  have hne : (globalMinimizers f).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hΩ_univ : {x | Metric.infDist x (globalMinimizers f) ≤ r} = Set.univ := by
      ext z; simp [hemp, hr.le]
    have hsc_u : StrongConvexOn Set.univ μ f := hΩ_univ ▸ hsc
    have hdiff_u : Differentiable ℝ f := fun z ↦
      hdiff z (by simp [hemp, hr.le])
    set g0 := gradient f 0
    set R := (2 * ‖g0‖ + 2) / μ + 1
    have hR : 0 ≤ R := by positivity
    obtain ⟨x₀, _, hx₀_min⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn
        ⟨0, mem_closedBall_self hR⟩ hdiff_u.continuous.continuousOn
    have hx₀_glob : ∀ y, f x₀ ≤ f y := fun y ↦ by
      by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R
      · exact hx₀_min hy
      · have hyR : R < ‖y‖ := by simpa [mem_closedBall_zero_iff] using hy
        have hlb := quad_lower_bound_of_strongConvexOn hsc_u (mem_univ 0) (mem_univ y) (hdiff_u 0)
        rw [sub_zero] at hlb
        have hcs : -‖g0‖ * ‖y‖ ≤ inner ℝ g0 y := by
          have h1 := abs_real_inner_le_norm g0 y
          linarith [(abs_le.1 h1).1]
        have hR_def : 2 * ‖g0‖ + 2 = μ * (R - 1) := by dsimp [R]; field_simp; ring
        have hR1 : 1 ≤ R := by
          dsimp [R]
          linarith [div_nonneg (by positivity : 0 ≤ 2 * ‖g0‖ + 2) hμ.le]
        have hy1 : 1 < ‖y‖ := lt_of_le_of_lt hR1 hyR
        have hpos_quad : 0 < -‖g0‖ * ‖y‖ + (μ / 2) * ‖y‖ ^ 2 := by
          have hμy : 2 * ‖g0‖ + 2 < μ * ‖y‖ := by nlinarith
          nlinarith
        have hf0_lt : f 0 < f y := by linarith
        exact (hx₀_min (mem_closedBall_self hR)).trans hf0_lt.le
    have hx₀_mem : x₀ ∈ globalMinimizers f :=
      mem_globalMinimizers_iff.2 (le_antisymm (le_globalMinVal hx₀_glob) (globalMinVal_le hbdd x₀))
    rw [hemp] at hx₀_mem
    exact hx₀_mem
  obtain ⟨xStar, hxStar⟩ := hne
  have huniq : globalMinimizers f = {xStar} := by
    ext y; simp only [mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hxStar⟩
    have hx_in : Metric.infDist xStar (globalMinimizers f) ≤ r :=
      (Metric.infDist_zero_of_mem hxStar).trans_le hr.le
    have hy_in : Metric.infDist y (globalMinimizers f) ≤ r :=
      (Metric.infDist_zero_of_mem hy).trans_le hr.le
    have hmid := hsc.2 hy_in hx_in (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    dsimp only at hmid
    rw [mem_globalMinimizers_iff.1 hxStar, mem_globalMinimizers_iff.1 hy] at hmid
    simp only [smul_eq_mul] at hmid
    have hglb := globalMinVal_le hbdd ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • xStar)
    have hsq0 : ‖y - xStar‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm0 : ‖y - xStar‖ = 0 := sq_eq_zero_iff.1 (le_antisymm hsq0 (sq_nonneg _))
    exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
  refine ⟨xStar, huniq, fun x hx ↦ ?_⟩
  have hxStar_in : Metric.infDist xStar (globalMinimizers f) ≤ r :=
    (Metric.infDist_zero_of_mem hxStar).trans_le hr.le
  have hmin_glob : IsLocalMin f xStar :=
    Filter.Eventually.of_forall fun z ↦ (mem_globalMinimizers_iff.1 hxStar).trans_le
      (globalMinVal_le hbdd z)
  have hgrad0 : gradient f xStar = 0 := by
    have hfderiv0 := hmin_glob.hasFDerivAt_eq_zero (hdiff xStar hxStar_in).hasGradientAt.hasFDerivAt
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      (by simpa using hfderiv0)
  have hseg : segment ℝ xStar x ⊆ {z | Metric.infDist z (globalMinimizers f) ≤ r} :=
    hsc.1.segment_subset hxStar_in hx
  have hlow := hG2.quad_lower_bound hxStar_in hx (hdiff xStar hxStar_in)
  have hupp := hG1.quad_upper_bound_of_segment hseg
  rw [hgrad0, inner_zero_left, add_zero, mem_globalMinimizers_iff.1 hxStar] at hlow hupp
  exact ⟨by linarith, by linarith⟩

/-- In positive dimension `0 < n`, `(G1)` and `(G2)` for a bounded-below function automatically
imply `μ ≤ L` and `HasQuadGrowth f r μ L`. -/
theorem hasQuadGrowth_of_smooth_stronglyConvex (hn : 0 < n) {r L μ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hbdd : BddBelow (Set.range f))
    (hG1 : IsLocallySmoothNearMin f r L) (hG2 : IsStronglyConvexNearMin f r μ) :
    HasQuadGrowth f r μ L := by
  obtain ⟨xStar, huniq, hbounds⟩ :=
    unique_minimizer_and_bounds_of_smooth_stronglyConvex hbdd hG1 hG2
  have hr : 0 < r := (isLocallySmoothNearMin_iff.1 hG1).1
  have hμ : 0 < μ := (isStronglyConvexNearMin_iff.1 hG2).2.1
  have hμL : μ ≤ L := by
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    set z := xStar + r • e₀
    have hzx : ‖z - xStar‖ = r := by
      simp [z, norm_smul, Real.norm_of_nonneg hr.le, he₀]
    have hz_in : Metric.infDist z (globalMinimizers f) ≤ r := by
      rw [huniq, Metric.infDist_singleton, dist_eq_norm, hzx]
    obtain ⟨hl, hu⟩ := hbounds z hz_in
    rw [hzx] at hl hu
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    nlinarith
  rw [hasQuadGrowth_iff]
  refine ⟨hr, hμ, hμL, fun x hx ↦ ?_⟩
  obtain ⟨hl, hu⟩ := hbounds x hx
  have hdist : Metric.infDist x (globalMinimizers f) = ‖x - xStar‖ := by
    rw [huniq, Metric.infDist_singleton, dist_eq_norm]
  rw [hdist]
  exact ⟨hl, hu⟩

/-- Specialization of `hasQuadGrowth_of_smooth_stronglyConvex` under `(A1)` (`IsNiceObj`). -/
theorem IsNiceObj.hasQuadGrowth_of_smooth_stronglyConvex (hn : 0 < n) {fLow fHigh r L μ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsNiceObj f fLow fHigh)
    (hG1 : IsLocallySmoothNearMin f r L) (hG2 : IsStronglyConvexNearMin f r μ) :
    HasQuadGrowth f r μ L :=
  Papers.arxiv_2511_11122.hasQuadGrowth_of_smooth_stronglyConvex hn hf.bddBelow hG1 hG2

end SmoothStronglyConvex

/-! ### Metric regularity -/
section MetricRegularity

/-- Global Fenchel–Moreau subdifferential `\partial f(x)` on `EuclideanSpace ℝ (Fin n)`, realized
via `TauCeti.subdifferential` with the inner-product pairing `innerₗ`. -/
def convexSubdiff (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun y ↦ (f y : EReal)) x

lemma convexSubdiff_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    convexSubdiff f x =
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) (fun y ↦ (f y : EReal)) x := by
  rfl

lemma mem_convexSubdiff_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} :
    v ∈ convexSubdiff f x ↔ ∀ y, f x - f y ≤ inner ℝ v (x - y) := by
  rw [convexSubdiff_def, TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun y ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm v (y - x),
    show x - y = -(y - x) by abel, inner_neg_right]
  constructor <;> intro h <;> linarith

/-- For any bounded-below function `f`, the inverse subdifferential at `0` coincides with the set
of global minimizers: `(\partial f)^{-1}(0) = \mathfrak{M}`. -/
theorem inv_convexSubdiff_zero_eq_globalMinimizers {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : BddBelow (Set.range f)) :
    SetValuedMap.inv (convexSubdiff f) 0 = globalMinimizers f := by
  ext x
  rw [SetValuedMap.mem_inv_iff, mem_convexSubdiff_iff, mem_globalMinimizers_iff]
  simp only [inner_zero_left]
  refine ⟨fun h ↦ le_antisymm (le_globalMinVal fun y ↦ by linarith [h y]) (globalMinVal_le hbdd x),
    fun hx y ↦ by linarith [globalMinVal_le hbdd y]⟩

/-- When `f` is bounded above (in particular under `IsNiceObj`), `(\partial f)^{-1}(y) = ∅` for
every nonzero `y ≠ 0`, showing that `V = {0}` is sharp for bounded objectives. -/
theorem inv_convexSubdiff_ne_zero_empty_of_bddAbove {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbdd : BddAbove (Set.range f)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    SetValuedMap.inv (convexSubdiff f) y = ∅ := by
  obtain ⟨B, hB⟩ := hbdd
  ext x
  simp only [SetValuedMap.mem_inv_iff, mem_convexSubdiff_iff, mem_empty_iff_false, iff_false]
  intro hx
  have hy_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hy)
  set t := (f x - B - 1) / ‖y‖ ^ 2
  have htest := hx (x - t • y)
  have hf_le : f (x - t • y) ≤ B := hB (mem_range_self _)
  rw [sub_sub_cancel, inner_smul_right, real_inner_self_eq_norm_sq] at htest
  have hmul : t * ‖y‖ ^ 2 = f x - B - 1 := div_mul_cancel₀ _ hy_pos.ne'
  linarith

/-- Pointwise subgradient inequality relative to any global minimizer `x* ∈ globalMinimizers f`:
`f x - globalMinVal f ≤ ⟪v, x - x*⟫ ≤ ‖v‖ * ‖x - x*‖`. -/
theorem sub_globalMinVal_le_inner_of_mem_convexSubdiff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x xStar v : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ globalMinimizers f)
    (hv : v ∈ convexSubdiff f x) :
    f x - globalMinVal f ≤ inner ℝ v (x - xStar) ∧
      inner ℝ v (x - xStar) ≤ ‖v‖ * ‖x - xStar‖ := by
  have h1 := (mem_convexSubdiff_iff.1 hv) xStar
  rw [mem_globalMinimizers_iff.1 hxStar] at h1
  exact ⟨h1, real_inner_le_norm v (x - xStar)⟩

private lemma sub_globalMinVal_le_norm_mul_infDist {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hmin : HasMinimizer f) {x v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ convexSubdiff f x) :
    f x - globalMinVal f ≤ ‖v‖ * Metric.infDist x (globalMinimizers f) := by
  rcases eq_or_lt_of_le (norm_nonneg v) with hv0 | hv_pos
  · obtain ⟨xStar, hxStar⟩ := hasMinimizer_iff.1 hmin
    obtain ⟨h1, h2⟩ := sub_globalMinVal_le_inner_of_mem_convexSubdiff hxStar hv
    rw [← hv0, zero_mul] at h2 ⊢
    exact h1.trans h2
  · have hle_d : (f x - globalMinVal f) / ‖v‖ ≤ Metric.infDist x (globalMinimizers f) :=
      (Metric.le_infDist (hasMinimizer_iff.1 hmin)).2 fun xStar hxStar ↦ by
        obtain ⟨h1, h2⟩ := sub_globalMinVal_le_inner_of_mem_convexSubdiff hxStar hv
        rw [dist_eq_norm, div_le_iff₀' hv_pos]
        exact h1.trans h2
    exact (div_le_iff₀' hv_pos).1 hle_d

/-- Subgradient residual bound: `f x - globalMinVal f ≤ infDist 0 (convexSubdiff f x) *
infDist x (globalMinimizers f)` whenever `HasMinimizer f` and `(convexSubdiff f x).Nonempty`. -/
theorem sub_globalMinVal_le_infDist_mul_infDist {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hmin : HasMinimizer f) {x : EuclideanSpace ℝ (Fin n)}
    (hsub : (convexSubdiff f x).Nonempty) :
    f x - globalMinVal f ≤
      Metric.infDist 0 (convexSubdiff f x) * Metric.infDist x (globalMinimizers f) := by
  have h_v : ∀ v ∈ convexSubdiff f x,
      f x - globalMinVal f ≤ ‖v‖ * Metric.infDist x (globalMinimizers f) := fun v hv ↦
    sub_globalMinVal_le_norm_mul_infDist hmin hv
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := globalMinimizers f)) with hd0 | hd_pos
  · obtain ⟨v, hv⟩ := hsub
    have h0 := h_v v hv
    rw [← hd0, mul_zero] at h0 ⊢
    exact h0
  · have hle_sub : (f x - globalMinVal f) / Metric.infDist x (globalMinimizers f) ≤
        Metric.infDist 0 (convexSubdiff f x) :=
      (Metric.le_infDist hsub).2 fun v hv ↦ by
        rw [dist_zero_left]
        exact (div_le_iff₀ hd_pos).2 (h_v v hv)
    exact (div_le_iff₀ hd_pos).1 hle_sub

/-- Under `HasMinimizer f` and `HasQuadGrowth f r c₁ c₂`, every subgradient
`v ∈ convexSubdiff f x` in the `r`-tube around `globalMinimizers f` satisfies
`infDist x (globalMinimizers f) ≤ (2 / c₁) * ‖v‖`. -/
theorem infDist_le_of_hasQuadGrowth_mem_convexSubdiff {r c₁ c₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hmin : HasMinimizer f) (hQG : HasQuadGrowth f r c₁ c₂)
    {x v : EuclideanSpace ℝ (Fin n)} (hx : Metric.infDist x (globalMinimizers f) ≤ r)
    (hv : v ∈ convexSubdiff f x) :
    Metric.infDist x (globalMinimizers f) ≤ (2 / c₁) * ‖v‖ := by
  rcases hasQuadGrowth_iff.1 hQG with ⟨_, hc₁, _, hbounds⟩
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := globalMinimizers f)) with hd0 | hd_pos
  · rw [← hd0]
    exact mul_nonneg (div_nonneg zero_le_two hc₁.le) (norm_nonneg v)
  · have hv_le := sub_globalMinVal_le_norm_mul_infDist hmin hv
    have hlow := (hbounds x hx).1
    have hcomb : (c₁ / 2) * Metric.infDist x (globalMinimizers f) ^ 2 ≤
        ‖v‖ * Metric.infDist x (globalMinimizers f) := hlow.trans hv_le
    have hmul : (c₁ / 2) * Metric.infDist x (globalMinimizers f) ≤ ‖v‖ := by
      refine le_of_mul_le_mul_right ?_ hd_pos
      simpa only [sq, mul_assoc] using hcomb
    exact ((le_div_iff₀' (half_pos hc₁)).2 hmul).trans_eq (by ring)

/-- Subgradient residual error bound
`dist(x, (\partial f)^{-1}(0)) ≤ (2 / c₁) dist(0, \partial f(x))` in the `r`-tube around
`globalMinimizers f` whenever `(convexSubdiff f x).Nonempty`. -/
theorem infDist_inv_convexSubdiff_le_of_hasQuadGrowth {r c₁ c₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hbdd : BddBelow (Set.range f))
    (hmin : HasMinimizer f) (hQG : HasQuadGrowth f r c₁ c₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : Metric.infDist x (globalMinimizers f) ≤ r)
    (hsub : (convexSubdiff f x).Nonempty) :
    Metric.infDist x (SetValuedMap.inv (convexSubdiff f) 0) ≤
      (2 / c₁) * Metric.infDist 0 (convexSubdiff f x) := by
  rw [inv_convexSubdiff_zero_eq_globalMinimizers hbdd]
  have hc₁ : 0 < c₁ := (hasQuadGrowth_iff.1 hQG).2.1
  have hpos : 0 < 2 / c₁ := div_pos two_pos hc₁
  have hle : Metric.infDist x (globalMinimizers f) / (2 / c₁) ≤
      Metric.infDist 0 (convexSubdiff f x) :=
    (Metric.le_infDist hsub).2 fun v hv ↦ by
      rw [dist_zero_left]
      exact (div_le_iff₀' hpos).2 (infDist_le_of_hasQuadGrowth_mem_convexSubdiff hmin hQG hx hv)
  exact (div_le_iff₀' hpos).1 hle

/-- Metric regularity (subregularity at `0`) of `convexSubdiff f` on the `r`-tube around
`globalMinimizers f` with modulus `2 / c₁` under `HasQuadGrowth f r c₁ c₂`. -/
theorem metricRegularity_convexSubdiff_of_hasQuadGrowth {r c₁ c₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hbdd : BddBelow (Set.range f))
    (hmin : HasMinimizer f) (hQG : HasQuadGrowth f r c₁ c₂) :
    VariationalAnalysis.IsGammaMetricallyRegularWithConstant (fun _ ↦ ⊤) (convexSubdiff f)
      {x | Metric.infDist x (globalMinimizers f) ≤ r} {0} (2 / c₁) := by
  have hc₁ : 0 < c₁ := (hasQuadGrowth_iff.1 hQG).2.1
  have hκ : 0 < 2 / c₁ := div_pos two_pos hc₁
  rw [VariationalAnalysis.isGammaMetricallyRegularWithConstant_iff]
  refine ⟨hκ, fun x hx y hy _ ↦ ?_⟩
  rw [mem_singleton_iff.1 hy]
  by_cases hsub : (convexSubdiff f x).Nonempty
  · have hinv_ne : (SetValuedMap.inv (convexSubdiff f) 0).Nonempty := by
      rw [inv_convexSubdiff_zero_eq_globalMinimizers hbdd]; exact hasMinimizer_iff.1 hmin
    have hreal := infDist_inv_convexSubdiff_le_of_hasQuadGrowth hbdd hmin hQG hx hsub
    rw [← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hinv_ne),
      ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top hsub),
      ← Metric.infDist, ← Metric.infDist, ← ENNReal.ofReal_mul hκ.le]
    exact ENNReal.ofReal_le_ofReal hreal
  · rw [Set.not_nonempty_iff_eq_empty.1 hsub, Metric.infEDist_empty,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hκ).ne']
    exact le_top

end MetricRegularity

end Papers.arxiv_2511_11122
end
