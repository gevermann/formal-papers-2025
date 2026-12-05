module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hind El Baggari, Ilham Ouelddris,
   "Logarithmic Convexity and impulse Approximate Controllability for Degenerate Parabolic
   Equations with Robin Boundary Conditions", arXiv:2505.03663v1,
   https://arxiv.org/abs/2505.03663v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03663.Defs
public import TauCeti.Analysis.Semigroups.Dissipative.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearPMap

import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Degenerate Robin Operator as a Densely Defined m-Dissipative Self-Adjoint `LinearPMap`

Construction of the unbounded degenerate elliptic operator $\mathcal{A} u = (x^\alpha u_x)_x$
with Robin boundary condition $\beta_0 u(0) - \beta_1 (x^\alpha u_x)(0^+) = 0$ and Dirichlet
boundary condition $u(1) = 0$ as a `LinearPMap` on `L2Unit`, together with canonical continuous
representatives, graph-norm $L^\infty$ bounds, symmetry, dissipativity, density of the domain,
m-dissipativity (via Lax–Milgram on $H^1_\alpha(0, 1)$), and self-adjointness.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2505.03663».eqOn_Icc_of_ae_eq_Ioo` and
  `Papers.«arxiv-2505.03663».hasDerivAt_of_memH2Alpha_Ioo`: uniqueness on $[0, 1]$ and
  interior differentiability of $H^2_\alpha(0, 1)$ functions.
* `Papers.«arxiv-2505.03663».degenerateRobinDomainSubmodule`,
  `Papers.«arxiv-2505.03663».canonRep`, `Papers.«arxiv-2505.03663».canonFlux`, and
  `Papers.«arxiv-2505.03663».degenerateRobinPMap`: canonical `LinearPMap` realization of
  $(\mathcal{A}, D(\mathcal{A}))$ on `L2Unit`.
* `Papers.«arxiv-2505.03663».integral_rpow_deriv_canonRep_sq_le`,
  `Papers.«arxiv-2505.03663».exists_canonRep_sup_bound`, and
  `Papers.«arxiv-2505.03663».exists_canonFlux_sup_bound`: energy and $L^\infty$ graph-norm bounds.
* `Papers.«arxiv-2505.03663».degenerateRobinPMap_inner_eq`,
  `Papers.«arxiv-2505.03663».degenerateRobinPMap_isDissipative`,
  `Papers.«arxiv-2505.03663».degenerateRobinPMap_dense`,
  `Papers.«arxiv-2505.03663».degenerateRobinPMap_isMDissipative`, and
  `Papers.«arxiv-2505.03663».degenerateRobinPMap_adjoint_eq`: operator-theoretic properties
  underlying `Proposition 1` of `arXiv:2505.03663`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Interval

namespace Papers.arxiv_2505_03663

/-! ### Private Measure, $L^2$, and Weighted Energy Helpers -/

private abbrev unitMeasure : Measure ℝ :=
  volume.restrict (Ioo (0 : ℝ) 1)

private lemma intervalIntegral_zero_one_eq_Ioo (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in Ioo (0 : ℝ) 1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma inner_L2Unit_eq_intervalIntegral (u v : L2Unit) :
    ⟪u, v⟫_ℝ = ∫ x in (0 : ℝ)..1, (u : ℝ → ℝ) x * (v : ℝ → ℝ) x := by
  rw [L2.inner_def, intervalIntegral_zero_one_eq_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_sq_L2Unit_eq_intervalIntegral (u : L2Unit) :
    ‖u‖ ^ 2 = ∫ x in (0 : ℝ)..1, (u : ℝ → ℝ) x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_L2Unit_eq_intervalIntegral]
  exact intervalIntegral.integral_congr fun x _ ↦ (sq _).symm

private lemma continuousOn_Icc_of_ac {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1) :
    ContinuousOn f (Icc 0 1) := by
  have h := hf.continuousOn
  rwa [uIcc_of_le zero_le_one] at h

private lemma memLp_two_of_continuousOn_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) :
    MemLp f 2 unitMeasure := by
  refine (memLp_two_iff_integrable_sq_norm
    ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)).mpr ?_
  exact ((hf.norm.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self

private lemma rpow_mul_rpow_neg_half {α x : ℝ} (hx : 0 < x) :
    x ^ (-(α / 2)) * x ^ (α / 2) = 1 := by
  rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]

private lemma rpow_half_mul_half {α x : ℝ} (hx : 0 < x) :
    x ^ (α / 2) * x ^ (α / 2) = x ^ α := by
  rw [← Real.rpow_add hx, add_halves]

private lemma rpow_alpha_mul_neg {α x : ℝ} (hx : 0 < x) :
    x ^ α * x ^ (-α) = 1 := by
  rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]

private lemma rpow_neg_mul_alpha {α x : ℝ} (hx : 0 < x) :
    x ^ (-α) * x ^ α = 1 := by
  rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]

private lemma memLp_rpow_neg_half {α : ℝ} (hα : IsDegeneracyRate α) :
    MemLp (fun x : ℝ ↦ x ^ (-(α / 2))) 2 unitMeasure := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-(α / 2))) (Ioo 0 1) := fun x hx ↦
    (Real.continuousAt_rpow_const x (-(α / 2)) (Or.inl hx.1.ne')).continuousWithinAt
  refine (memLp_two_iff_integrable_sq_norm
    (hcont.aestronglyMeasurable measurableSet_Ioo)).mpr ?_
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (-α)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith [hα.2])
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hint
  refine hint.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _), ← Real.rpow_mul_natCast hx.1.le]
  congr 1; push_cast; ring

private lemma integral_abs_mul_le_sqrt {f g : ℝ → ℝ}
    (hf : MemLp f 2 unitMeasure) (hg : MemLp g 2 unitMeasure) :
    ∫ x in (0 : ℝ)..1, |f x * g x| ≤
      Real.sqrt (∫ x in (0 : ℝ)..1, f x ^ 2) * Real.sqrt (∫ x in (0 : ℝ)..1, g x ^ 2) := by
  let F : L2Unit := hf.norm.toLp (fun x ↦ ‖f x‖)
  let G : L2Unit := hg.norm.toLp (fun x ↦ ‖g x‖)
  have hFG : ⟪F, G⟫_ℝ = ∫ x in (0 : ℝ)..1, |f x * g x| := by
    rw [inner_L2Unit_eq_intervalIntegral, intervalIntegral_zero_one_eq_Ioo,
      intervalIntegral_zero_one_eq_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hf.norm, MemLp.coeFn_toLp hg.norm] with x hxF hxG
    rw [hxF, hxG, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have hnorm : ∀ {h : ℝ → ℝ} (hh : MemLp h 2 unitMeasure),
      ‖hh.norm.toLp (fun x ↦ ‖h x‖)‖ = Real.sqrt (∫ x in (0 : ℝ)..1, h x ^ 2) := fun hh ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_L2Unit_eq_intervalIntegral,
      intervalIntegral_zero_one_eq_Ioo, intervalIntegral_zero_one_eq_Ioo]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hh.norm] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  rw [← hFG, ← hnorm hf, ← hnorm hg]
  exact real_inner_le_norm F G

private lemma abs_le_sqrt_energy_of_memH1Alpha {α : ℝ} (hα : IsDegeneracyRate α)
    {u : ℝ → ℝ} (hu : MemH1Alpha α u) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |u x| ≤ Real.sqrt (∫ t in (0 : ℝ)..1, t ^ (-α)) *
      Real.sqrt (∫ t in (0 : ℝ)..1, t ^ α * deriv u t ^ 2) := by
  have hsub : ∫ t in x..1, deriv u t = u 1 - u x :=
    (hu.2.1.mono (by
      rw [uIcc_of_le hx.2, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hx.1 le_rfl)).integral_deriv_eq_sub
  have hint_abs : IntervalIntegrable (fun t ↦ |deriv u t|) volume 0 1 :=
    hu.2.1.intervalIntegrable_deriv.abs
  have hle1 : |u x| ≤ ∫ t in x..1, |deriv u t| := by
    rw [show u x = -∫ t in x..1, deriv u t by linarith [hu.2.2.2], abs_neg]
    exact intervalIntegral.abs_integral_le_integral_abs hx.2
  have hle2 : ∫ t in x..1, |deriv u t| ≤ ∫ t in (0 : ℝ)..1, |deriv u t| := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_abs.mono_set (by
        rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hx.2))
      (hint_abs.mono_set (by
        rw [uIcc_of_le hx.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx.1 le_rfl))
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..x, |deriv u t| :=
      intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ abs_nonneg _
    linarith
  have hcs := integral_abs_mul_le_sqrt (memLp_rpow_neg_half hα) hu.2.2.1
  have h1 : (∫ t in (0 : ℝ)..1, |t ^ (-(α / 2)) * (t ^ (α / 2) * deriv u t)|) =
      ∫ t in (0 : ℝ)..1, |deriv u t| := by
    refine intervalIntegral.integral_congr_uIoo ?_
    rw [uIoo_of_le zero_le_one]
    intro t ht; dsimp only; rw [← mul_assoc, rpow_mul_rpow_neg_half ht.1, one_mul]
  have h2 : (∫ t in (0 : ℝ)..1, (t ^ (-(α / 2))) ^ 2) = ∫ t in (0 : ℝ)..1, t ^ (-α) := by
    refine intervalIntegral.integral_congr_uIoo ?_
    rw [uIoo_of_le zero_le_one]
    intro t ht; dsimp only; rw [← Real.rpow_mul_natCast ht.1.le]; congr 1; push_cast; ring
  have h3 : (∫ t in (0 : ℝ)..1, (t ^ (α / 2) * deriv u t) ^ 2) =
      ∫ t in (0 : ℝ)..1, t ^ α * deriv u t ^ 2 := by
    refine intervalIntegral.integral_congr_uIoo ?_
    rw [uIoo_of_le zero_le_one]
    intro t ht; dsimp only
    rw [mul_pow, ← Real.rpow_mul_natCast ht.1.le]; congr 2; push_cast; ring
  rw [h1, h2, h3] at hcs
  exact (hle1.trans hle2).trans hcs

private lemma div_nonneg_of_mul_nonneg {β₀ β₁ : ℝ} (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) :
    0 ≤ β₀ / β₁ := by
  have h : β₀ / β₁ = (β₀ * β₁) / β₁ ^ 2 := by field_simp [hβ₁]
  rw [h]
  exact div_nonneg hβ (sq_nonneg β₁)

private lemma ae_deriv_add_of_ac {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 1) (hg : AbsolutelyContinuousOnInterval g 0 1) :
    ∀ᵐ x ∂unitMeasure, deriv (f + g) x = deriv f x + deriv g x := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hf.ae_differentiableAt, hg.ae_differentiableAt] with x hdf hdg hx
  have hx' : x ∈ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx
  exact ((hdf hx').hasDerivAt.add (hdg hx').hasDerivAt).deriv

private lemma hasDerivAt_of_ac_ae_rpow_mul {α : ℝ} {u g : ℝ → ℝ}
    (hu_ac : AbsolutelyContinuousOnInterval u 0 1) (hg_cont : ContinuousOn g (Icc 0 1))
    (hae : deriv u =ᵐ[unitMeasure] fun t ↦ t ^ (-α) * g t)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt u (x ^ (-α) * g x) x := by
  let a : ℝ := x / 2
  let b : ℝ := (x + 1) / 2
  have ha_def : a = x / 2 := rfl
  have hb_def : b = (x + 1) / 2 := rfl
  have ha0 : 0 < a := by linarith [hx.1]
  have hax : a < x := by linarith [hx.1]
  have hxb : x < b := by linarith [hx.2]
  have hb1 : b < 1 := by linarith [hx.2]
  have hcont_f : ContinuousOn (fun t : ℝ ↦ t ^ (-α) * g t) (Icc a b) := by
    refine ContinuousOn.mul ?_ (hg_cont.mono (Icc_subset_Icc ha0.le hb1.le))
    intro t ht
    exact (Real.continuousAt_rpow_const t (-α)
      (Or.inl (lt_of_lt_of_le ha0 ht.1).ne')).continuousWithinAt
  have hint_f : IntervalIntegrable (fun t : ℝ ↦ t ^ (-α) * g t) volume a x :=
    (hcont_f.mono (Icc_subset_Icc le_rfl hxb.le)).intervalIntegrable_of_Icc hax.le
  have hmeas_f : StronglyMeasurableAtFilter (fun t : ℝ ↦ t ^ (-α) * g t) (𝓝 x) volume :=
    (hcont_f.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x ⟨hax, hxb⟩
  have hderiv_int : HasDerivAt (fun y ↦ u a + ∫ t in a..y, t ^ (-α) * g t) (x ^ (-α) * g x) x :=
    (intervalIntegral.integral_hasDerivAt_right hint_f hmeas_f
      (hcont_f.continuousAt (Icc_mem_nhds hax hxb))).const_add (u a)
  refine hderiv_int.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hax hxb] with y hy
  have hsub := (hu_ac.mono (by
    rw [uIcc_of_le hy.1.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha0.le (hy.2.le.trans hb1.le))).integral_deriv_eq_sub
  have hcongr : ∫ t in a..y, deriv u t = ∫ t in a..y, t ^ (-α) * g t := by
    rw [intervalIntegral.integral_of_le hy.1.le, intervalIntegral.integral_of_le hy.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo ha0.le (hy.2.le.trans hb1.le)) hae)
  linarith

/-! ### Uniqueness and Linearity of Domain Representatives -/

/-- Two functions continuous on $[0, 1]$ that agree almost everywhere on $(0, 1)$ agree everywhere
on $[0, 1]$. -/
theorem eqOn_Icc_of_ae_eq_Ioo {u₁ u₂ : ℝ → ℝ}
    (hu₁ : ContinuousOn u₁ (Icc 0 1)) (hu₂ : ContinuousOn u₂ (Icc 0 1))
    (hae : u₁ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u₂) :
    EqOn u₁ u₂ (Icc 0 1) := by
  have hae' : u₁ =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] u₂ := by
    rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  refine Measure.eqOn_of_ae_eq hae' hu₁ hu₂ ?_
  rw [interior_Icc, closure_Ioo zero_ne_one]

/-- Every $u \in H^2_\alpha(0, 1)$ with continuous flux extension $g$ on $[0, 1]$ is
differentiable at every interior point $x \in (0, 1)$ with derivative $x^{-\alpha} g(x)$. -/
theorem hasDerivAt_of_memH2Alpha_Ioo {α : ℝ} (_hα : IsDegeneracyRate α) {u g : ℝ → ℝ}
    (hu : MemH2Alpha α u) (hg_cont : ContinuousOn g (Icc 0 1))
    (hg_eq : ∀ x ∈ Ioo (0 : ℝ) 1, g x = x ^ α * deriv u x)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt u (x ^ (-α) * g x) x := by
  refine hasDerivAt_of_ac_ae_rpow_mul hu.1.2.1 hg_cont ?_ hx
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
  dsimp only
  rw [hg_eq t ht, ← mul_assoc, rpow_neg_mul_alpha ht.1, one_mul]

/-- Zero belongs to $H^1_\alpha(0, 1)$. -/
theorem memH1Alpha_zero (α : ℝ) : MemH1Alpha α (0 : ℝ → ℝ) := by
  refine ⟨MemLp.zero,
    ((contDiff_const (c := (0 : ℝ))).contDiffOn (n := 1)).absolutelyContinuousOnInterval,
    ?_, rfl⟩
  have h : (fun x : ℝ ↦ x ^ (α / 2) * deriv (0 : ℝ → ℝ) x) = 0 := by
    ext x; simp [Pi.zero_def]
  rw [h]; exact MemLp.zero

/-- $H^1_\alpha(0, 1)$ is closed under addition. -/
theorem memH1Alpha_add {α : ℝ} {u v : ℝ → ℝ} (hu : MemH1Alpha α u) (hv : MemH1Alpha α v) :
    MemH1Alpha α (u + v) := by
  refine ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, ?_, by simp [hu.2.2.2, hv.2.2.2]⟩
  refine (hu.2.2.1.add hv.2.2.1).ae_eq ?_
  filter_upwards [ae_deriv_add_of_ac hu.2.1 hv.2.1] with x hd
  simp only [Pi.add_apply, hd, mul_add]

/-- $H^1_\alpha(0, 1)$ is closed under scalar multiplication. -/
theorem memH1Alpha_smul {α : ℝ} (c : ℝ) {u : ℝ → ℝ} (hu : MemH1Alpha α u) :
    MemH1Alpha α (c • u) := by
  refine ⟨hu.1.const_smul c, hu.2.1.const_smul c, ?_, by simp [hu.2.2.2]⟩
  have h : (fun x : ℝ ↦ x ^ (α / 2) * deriv (c • u) x) =
      c • (fun x : ℝ ↦ x ^ (α / 2) * deriv u x) := by
    ext x
    change x ^ (α / 2) * deriv (fun y ↦ c * u y) x = c * (x ^ (α / 2) * deriv u x)
    rw [deriv_const_mul_field]; ring
  rw [h]; exact hu.2.2.1.const_smul c

/-- Zero belongs to $H^2_\alpha(0, 1)$. -/
theorem memH2Alpha_zero (α : ℝ) : MemH2Alpha α (0 : ℝ → ℝ) := by
  refine ⟨memH1Alpha_zero α, 0,
    ((contDiff_const (c := (0 : ℝ))).contDiffOn (n := 1)).absolutelyContinuousOnInterval,
    fun _ _ ↦ by simp [Pi.zero_def], ?_⟩
  have h : deriv (0 : ℝ → ℝ) = 0 := by ext x; simp [Pi.zero_def]
  rw [h]; exact MemLp.zero

/-- $H^2_\alpha(0, 1)$ is closed under addition. -/
theorem memH2Alpha_add {α : ℝ} (hα : IsDegeneracyRate α) {u v : ℝ → ℝ}
    (hu : MemH2Alpha α u) (hv : MemH2Alpha α v) :
    MemH2Alpha α (u + v) := by
  obtain ⟨g₁, hg₁_ac, hg₁_eq, hg₁_lp⟩ := hu.2
  obtain ⟨g₂, hg₂_ac, hg₂_eq, hg₂_lp⟩ := hv.2
  refine ⟨memH1Alpha_add hu.1 hv.1, g₁ + g₂, hg₁_ac.add hg₂_ac, ?_, ?_⟩
  · intro x hx
    have hd₁ := hasDerivAt_of_memH2Alpha_Ioo hα hu (continuousOn_Icc_of_ac hg₁_ac) hg₁_eq hx
    have hd₂ := hasDerivAt_of_memH2Alpha_Ioo hα hv (continuousOn_Icc_of_ac hg₂_ac) hg₂_eq hx
    change g₁ x + g₂ x = x ^ α * deriv (u + v) x
    rw [(hd₁.add hd₂).deriv, mul_add, ← mul_assoc, ← mul_assoc, rpow_alpha_mul_neg hx.1,
      one_mul, one_mul]
  · refine (hg₁_lp.add hg₂_lp).ae_eq ?_
    filter_upwards [ae_deriv_add_of_ac hg₁_ac hg₂_ac] with x hd
    exact hd.symm

/-- $H^2_\alpha(0, 1)$ is closed under scalar multiplication. -/
theorem memH2Alpha_smul {α : ℝ} (hα : IsDegeneracyRate α) (c : ℝ) {u : ℝ → ℝ}
    (hu : MemH2Alpha α u) :
    MemH2Alpha α (c • u) := by
  obtain ⟨g, hg_ac, hg_eq, hg_lp⟩ := hu.2
  refine ⟨memH1Alpha_smul c hu.1, c • g, hg_ac.const_smul c, ?_, ?_⟩
  · intro x hx
    have hd := ((hasDerivAt_of_memH2Alpha_Ioo hα hu (continuousOn_Icc_of_ac hg_ac)
      hg_eq hx).const_mul c).deriv
    change c * g x = x ^ α * deriv (fun y ↦ c * u y) x
    rw [hd]
    calc c * g x = c * (x ^ α * x ^ (-α) * g x) := by rw [rpow_alpha_mul_neg hx.1, one_mul]
      _ = x ^ α * (c * (x ^ (-α) * g x)) := by ring
  · have h : deriv (c • g) = c • deriv g := by
      ext x; exact deriv_const_mul_field c
    rw [h]; exact hg_lp.const_smul c

/-- Zero belongs to $D(\mathcal{A})$. -/
theorem memDegenerateRobinDomain_zero (α β₀ β₁ : ℝ) :
    MemDegenerateRobinDomain α β₀ β₁ (0 : ℝ → ℝ) := by
  refine ⟨memH2Alpha_zero α, ?_⟩
  rw [robinBoundaryFlux_eq_of_eqOn (g := fun _ ↦ (0 : ℝ)) continuousOn_const
    (fun _ _ ↦ by simp [Pi.zero_def])]
  simp

/-- $D(\mathcal{A})$ is closed under addition. -/
theorem memDegenerateRobinDomain_add {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α) {u v : ℝ → ℝ}
    (hu : MemDegenerateRobinDomain α β₀ β₁ u) (hv : MemDegenerateRobinDomain α β₀ β₁ v) :
    MemDegenerateRobinDomain α β₀ β₁ (u + v) := by
  refine ⟨memH2Alpha_add hα hu.1 hv.1, ?_⟩
  obtain ⟨g₁, hg₁_ac, hg₁_eq, _⟩ := hu.1.2
  obtain ⟨g₂, hg₂_ac, hg₂_eq, _⟩ := hv.1.2
  have h1c := continuousOn_Icc_of_ac hg₁_ac
  have h2c := continuousOn_Icc_of_ac hg₂_ac
  have hflux12 : robinBoundaryFlux α (u + v) = g₁ 0 + g₂ 0 := by
    refine robinBoundaryFlux_eq_of_eqOn (h1c.add h2c) fun x hx ↦ ?_
    have hd₁ := hasDerivAt_of_memH2Alpha_Ioo hα hu.1 h1c hg₁_eq hx
    have hd₂ := hasDerivAt_of_memH2Alpha_Ioo hα hv.1 h2c hg₂_eq hx
    change g₁ x + g₂ x = x ^ α * deriv (u + v) x
    rw [(hd₁.add hd₂).deriv, mul_add, ← mul_assoc, ← mul_assoc, rpow_alpha_mul_neg hx.1,
      one_mul, one_mul]
  have hu0 : β₀ * u 0 - β₁ * g₁ 0 = 0 := by
    rw [← robinBoundaryFlux_eq_of_eqOn h1c hg₁_eq]; exact hu.2
  have hv0 : β₀ * v 0 - β₁ * g₂ 0 = 0 := by
    rw [← robinBoundaryFlux_eq_of_eqOn h2c hg₂_eq]; exact hv.2
  change β₀ * (u 0 + v 0) - β₁ * robinBoundaryFlux α (u + v) = 0
  rw [hflux12]; linarith

/-- $D(\mathcal{A})$ is closed under scalar multiplication. -/
theorem memDegenerateRobinDomain_smul {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α) (c : ℝ)
    {u : ℝ → ℝ} (hu : MemDegenerateRobinDomain α β₀ β₁ u) :
    MemDegenerateRobinDomain α β₀ β₁ (c • u) := by
  refine ⟨memH2Alpha_smul hα c hu.1, ?_⟩
  obtain ⟨g, hg_ac, hg_eq, _⟩ := hu.1.2
  have hgc := continuousOn_Icc_of_ac hg_ac
  have hfluxc : robinBoundaryFlux α (c • u) = c * g 0 := by
    refine robinBoundaryFlux_eq_of_eqOn (continuousOn_const.mul hgc) fun x hx ↦ ?_
    have hd := ((hasDerivAt_of_memH2Alpha_Ioo hα hu.1 hgc hg_eq hx).const_mul c).deriv
    change c * g x = x ^ α * deriv (fun y ↦ c * u y) x
    rw [hd]
    calc c * g x = c * (x ^ α * x ^ (-α) * g x) := by rw [rpow_alpha_mul_neg hx.1, one_mul]
      _ = x ^ α * (c * (x ^ (-α) * g x)) := by ring
  have hu0 : β₀ * u 0 - β₁ * g 0 = 0 := by
    rw [← robinBoundaryFlux_eq_of_eqOn hgc hg_eq]; exact hu.2
  change β₀ * (c * u 0) - β₁ * robinBoundaryFlux α (c • u) = 0
  rw [hfluxc]
  calc β₀ * (c * u 0) - β₁ * (c * g 0) = c * (β₀ * u 0 - β₁ * g 0) := by ring
    _ = 0 := by rw [hu0, mul_zero]

/-! ### Canonical `LinearPMap` Realization of $(\mathcal{A}, D(\mathcal{A}))$ on `L2Unit` -/

/-- The domain $D(\mathcal{A})$ as a linear subspace of `L2Unit`. -/
def degenerateRobinDomainSubmodule (α β₀ β₁ : ℝ) (hα : IsDegeneracyRate α) :
    Submodule ℝ L2Unit where
  carrier := {v : L2Unit | ∃ u : ℝ → ℝ, MemDegenerateRobinDomain α β₀ β₁ u ∧
    (v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u}
  zero_mem' := ⟨0, memDegenerateRobinDomain_zero α β₀ β₁, Lp.coeFn_zero ℝ 2 _⟩
  add_mem' := by
    rintro v₁ v₂ ⟨u₁, hu₁, hae₁⟩ ⟨u₂, hu₂, hae₂⟩
    refine ⟨u₁ + u₂, memDegenerateRobinDomain_add hα hu₁ hu₂, ?_⟩
    filter_upwards [Lp.coeFn_add v₁ v₂, hae₁, hae₂] with x hadd h1 h2
    change ((v₁ + v₂ : L2Unit) : ℝ → ℝ) x = u₁ x + u₂ x
    rw [hadd, Pi.add_apply, h1, h2]
  smul_mem' := by
    rintro c v ⟨u, hu, hae⟩
    refine ⟨c • u, memDegenerateRobinDomain_smul hα c hu, ?_⟩
    filter_upwards [Lp.coeFn_smul c v, hae] with x hsmul h1
    change ((c • v : L2Unit) : ℝ → ℝ) x = c * u x
    rw [hsmul, Pi.smul_apply, h1, smul_eq_mul]

/-- Membership characterization for `degenerateRobinDomainSubmodule`. -/
@[simp]
theorem mem_degenerateRobinDomainSubmodule_iff {α β₀ β₁ : ℝ} {hα : IsDegeneracyRate α}
    {v : L2Unit} :
    v ∈ degenerateRobinDomainSubmodule α β₀ β₁ hα ↔
      ∃ u : ℝ → ℝ, MemDegenerateRobinDomain α β₀ β₁ u ∧
        (v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u :=
  Iff.rfl

/-- Chosen canonical representative in $D(\mathcal{A})$ for an element of
`degenerateRobinDomainSubmodule`. -/
def canonRep {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (v : degenerateRobinDomainSubmodule α β₀ β₁ hα) : ℝ → ℝ :=
  v.2.choose

/-- `canonRep hα v` satisfies `MemDegenerateRobinDomain α β₀ β₁`. -/
theorem canonRep_mem {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (v : degenerateRobinDomainSubmodule α β₀ β₁ hα) :
    MemDegenerateRobinDomain α β₀ β₁ (canonRep hα v) :=
  v.2.choose_spec.1

/-- `canonRep hα v` agrees a.e. on $(0, 1)$ with `(v : L2Unit)`. -/
theorem canonRep_ae_eq {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (v : degenerateRobinDomainSubmodule α β₀ β₁ hα) :
    ((v : L2Unit) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] canonRep hα v :=
  v.2.choose_spec.2

/-- `canonRep hα v` is continuous on $[0, 1]$. -/
theorem canonRep_continuousOn {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (v : degenerateRobinDomainSubmodule α β₀ β₁ hα) :
    ContinuousOn (canonRep hα v) (Icc 0 1) :=
  continuousOn_Icc_of_ac (canonRep_mem hα v).1.1.2.1

/-- Any function continuous on $[0, 1]$ agreeing a.e. on $(0, 1)$ with `v` equals `canonRep hα v`
pointwise on $[0, 1]$. -/
theorem canonRep_eq_of_ae_eq {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (v : degenerateRobinDomainSubmodule α β₀ β₁ hα) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 1))
    (hae : ((v : L2Unit) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] u) :
    EqOn (canonRep hα v) u (Icc 0 1) :=
  eqOn_Icc_of_ae_eq_Ioo (canonRep_continuousOn hα v) hu ((canonRep_ae_eq hα v).symm.trans hae)

/-- `canonRep` of `0` vanishes on $[0, 1]$. -/
theorem canonRep_zero {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    canonRep hα (0 : degenerateRobinDomainSubmodule α β₀ β₁ hα) x = 0 :=
  canonRep_eq_of_ae_eq hα 0 continuousOn_const (Lp.coeFn_zero ℝ 2 _) hx

/-- `canonRep` is additive pointwise on $[0, 1]$. -/
theorem canonRep_add {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (v₁ v₂ : degenerateRobinDomainSubmodule α β₀ β₁ hα) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    canonRep hα (v₁ + v₂) x = canonRep hα v₁ x + canonRep hα v₂ x := by
  refine canonRep_eq_of_ae_eq hα (v₁ + v₂)
    ((canonRep_continuousOn hα v₁).add (canonRep_continuousOn hα v₂)) ?_ hx
  filter_upwards [Lp.coeFn_add (v₁ : L2Unit) (v₂ : L2Unit),
    canonRep_ae_eq hα v₁, canonRep_ae_eq hα v₂] with t hadd h1 h2
  change (((v₁ : L2Unit) + (v₂ : L2Unit) : L2Unit) : ℝ → ℝ) t = canonRep hα v₁ t + canonRep hα v₂ t
  rw [hadd, Pi.add_apply, h1, h2]

/-- `canonRep` is homogeneous pointwise on $[0, 1]$. -/
theorem canonRep_smul {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α) (c : ℝ)
    (v : degenerateRobinDomainSubmodule α β₀ β₁ hα) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    canonRep hα (c • v) x = c * canonRep hα v x := by
  refine canonRep_eq_of_ae_eq hα (c • v)
    (continuousOn_const.mul (canonRep_continuousOn hα v)) ?_ hx
  filter_upwards [Lp.coeFn_smul c (v : L2Unit), canonRep_ae_eq hα v] with t hsmul h1
  change ((c • (v : L2Unit) : L2Unit) : ℝ → ℝ) t = c * canonRep hα v t
  rw [hsmul, Pi.smul_apply, h1, smul_eq_mul]

/-- `canonRep` preserves subtraction pointwise on $[0, 1]$. -/
theorem canonRep_sub {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (v₁ v₂ : degenerateRobinDomainSubmodule α β₀ β₁ hα) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    canonRep hα (v₁ - v₂) x = canonRep hα v₁ x - canonRep hα v₂ x := by
  have hsub : v₁ - v₂ = v₁ + (-1 : ℝ) • v₂ := by rw [sub_eq_add_neg, neg_one_smul]
  rw [hsub, canonRep_add hα v₁ ((-1 : ℝ) • v₂) hx, canonRep_smul hα (-1) v₂ hx]; ring

/-- Canonical absolutely continuous flux extension $g(x) = x^\alpha u_x(x)$ on $[0, 1]$ for
$v \in D(\mathcal{A})$. -/
def canonFlux {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (v : degenerateRobinDomainSubmodule α β₀ β₁ hα) : ℝ → ℝ :=
  (canonRep_mem hα v).1.2.choose

/-- `canonFlux hα v` is absolutely continuous on $[0, 1]$. -/
theorem canonFlux_ac {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (v : degenerateRobinDomainSubmodule α β₀ β₁ hα) :
    AbsolutelyContinuousOnInterval (canonFlux hα v) 0 1 :=
  (canonRep_mem hα v).1.2.choose_spec.1

/-- `canonFlux hα v` is continuous on $[0, 1]$. -/
theorem canonFlux_continuousOn {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (v : degenerateRobinDomainSubmodule α β₀ β₁ hα) :
    ContinuousOn (canonFlux hα v) (Icc 0 1) :=
  continuousOn_Icc_of_ac (canonFlux_ac hα v)

/-- On $(0, 1)$, `canonFlux hα v` equals $x^\alpha (\mathrm{canonRep}\;v)'(x)$. -/
theorem canonFlux_eq {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (v : degenerateRobinDomainSubmodule α β₀ β₁ hα) :
    ∀ x ∈ Ioo (0 : ℝ) 1, canonFlux hα v x = x ^ α * deriv (canonRep hα v) x :=
  (canonRep_mem hα v).1.2.choose_spec.2.1

/-- The derivative of `canonFlux hα v` lies in $L^2(0, 1)$. -/
theorem canonFlux_deriv_memLp {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (v : degenerateRobinDomainSubmodule α β₀ β₁ hα) :
    MemLp (deriv (canonFlux hα v)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  (canonRep_mem hα v).1.2.choose_spec.2.2

/-- Robin boundary condition at $x = 0$: when $\beta_1 \ne 0$,
`canonFlux hα v 0 = (β₀ / β₁) * canonRep hα v 0`. -/
theorem canonFlux_zero_eq {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α) (hβ₁ : β₁ ≠ 0)
    (v : degenerateRobinDomainSubmodule α β₀ β₁ hα) :
    canonFlux hα v 0 = (β₀ / β₁) * canonRep hα v 0 := by
  have h0 : β₀ * canonRep hα v 0 - β₁ * canonFlux hα v 0 = 0 := by
    rw [← robinBoundaryFlux_eq_of_eqOn (canonFlux_continuousOn hα v) (canonFlux_eq hα v)]
    exact (canonRep_mem hα v).2
  field_simp [hβ₁]; linarith

/-- `canonFlux` of `0` vanishes on $[0, 1]$. -/
theorem canonFlux_zero {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    canonFlux hα (0 : degenerateRobinDomainSubmodule α β₀ β₁ hα) x = 0 := by
  refine eqOn_Icc_of_ae_eq_Ioo (canonFlux_continuousOn hα 0) continuousOn_const ?_ hx
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
  rw [canonFlux_eq hα 0 t ht]
  have hev : canonRep hα (0 : degenerateRobinDomainSubmodule α β₀ β₁ hα) =ᶠ[𝓝 t] 0 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact canonRep_zero hα (Ioo_subset_Icc_self hy)
  rw [hev.deriv_eq]; simp [Pi.zero_def]

/-- `canonFlux` is additive pointwise on $[0, 1]$. -/
theorem canonFlux_add {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (v₁ v₂ : degenerateRobinDomainSubmodule α β₀ β₁ hα) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    canonFlux hα (v₁ + v₂) x = canonFlux hα v₁ x + canonFlux hα v₂ x := by
  refine eqOn_Icc_of_ae_eq_Ioo (canonFlux_continuousOn hα (v₁ + v₂))
    ((canonFlux_continuousOn hα v₁).add (canonFlux_continuousOn hα v₂)) ?_ hx
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
  rw [canonFlux_eq hα (v₁ + v₂) t ht]
  have hev : canonRep hα (v₁ + v₂) =ᶠ[𝓝 t] canonRep hα v₁ + canonRep hα v₂ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact canonRep_add hα v₁ v₂ (Ioo_subset_Icc_self hy)
  have hd₁ := hasDerivAt_of_memH2Alpha_Ioo hα (canonRep_mem hα v₁).1
    (canonFlux_continuousOn hα v₁) (canonFlux_eq hα v₁) ht
  have hd₂ := hasDerivAt_of_memH2Alpha_Ioo hα (canonRep_mem hα v₂).1
    (canonFlux_continuousOn hα v₂) (canonFlux_eq hα v₂) ht
  rw [hev.deriv_eq, (hd₁.add hd₂).deriv, mul_add, ← mul_assoc, ← mul_assoc,
    rpow_alpha_mul_neg ht.1, one_mul, one_mul]
  rfl

/-- `canonFlux` is homogeneous pointwise on $[0, 1]$. -/
theorem canonFlux_smul {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α) (c : ℝ)
    (v : degenerateRobinDomainSubmodule α β₀ β₁ hα) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    canonFlux hα (c • v) x = c * canonFlux hα v x := by
  refine eqOn_Icc_of_ae_eq_Ioo (canonFlux_continuousOn hα (c • v))
    (continuousOn_const.mul (canonFlux_continuousOn hα v)) ?_ hx
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
  rw [canonFlux_eq hα (c • v) t ht]
  have hev : canonRep hα (c • v) =ᶠ[𝓝 t] fun y ↦ c * canonRep hα v y := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact canonRep_smul hα c v (Ioo_subset_Icc_self hy)
  have hd := ((hasDerivAt_of_memH2Alpha_Ioo hα (canonRep_mem hα v).1
    (canonFlux_continuousOn hα v) (canonFlux_eq hα v) ht).const_mul c).deriv
  rw [hev.deriv_eq, hd]
  calc t ^ α * (c * (t ^ (-α) * canonFlux hα v t))
      = c * (t ^ α * t ^ (-α) * canonFlux hα v t) := by ring
    _ = c * canonFlux hα v t := by rw [rpow_alpha_mul_neg ht.1, one_mul]

/-- `canonFlux` preserves subtraction pointwise on $[0, 1]$. -/
theorem canonFlux_sub {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (v₁ v₂ : degenerateRobinDomainSubmodule α β₀ β₁ hα) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    canonFlux hα (v₁ - v₂) x = canonFlux hα v₁ x - canonFlux hα v₂ x := by
  have hsub : v₁ - v₂ = v₁ + (-1 : ℝ) • v₂ := by rw [sub_eq_add_neg, neg_one_smul]
  rw [hsub, canonFlux_add hα v₁ ((-1 : ℝ) • v₂) hx, canonFlux_smul hα (-1) v₂ hx]; ring

/-- Underlying linear map on `degenerateRobinDomainSubmodule` sending $v \mapsto (x^\alpha u_x)_x$
in `L2Unit`. -/
def degenerateRobinToFun (α β₀ β₁ : ℝ) (hα : IsDegeneracyRate α) :
    degenerateRobinDomainSubmodule α β₀ β₁ hα →ₗ[ℝ] L2Unit where
  toFun v := (canonFlux_deriv_memLp hα v).toLp (deriv (canonFlux hα v))
  map_add' v₁ v₂ := by
    apply Lp.ext
    have hae_d : ∀ᵐ t ∂unitMeasure,
        deriv (canonFlux hα (v₁ + v₂)) t =
          deriv (canonFlux hα v₁) t + deriv (canonFlux hα v₂) t := by
      filter_upwards [ae_deriv_add_of_ac (canonFlux_ac hα v₁) (canonFlux_ac hα v₂),
        ae_restrict_mem measurableSet_Ioo] with t hd ht
      have hev : canonFlux hα (v₁ + v₂) =ᶠ[𝓝 t] canonFlux hα v₁ + canonFlux hα v₂ := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
        exact canonFlux_add hα v₁ v₂ (Ioo_subset_Icc_self hy)
      rw [hev.deriv_eq, hd]
    filter_upwards [MemLp.coeFn_toLp (canonFlux_deriv_memLp hα (v₁ + v₂)),
      Lp.coeFn_add ((canonFlux_deriv_memLp hα v₁).toLp _) ((canonFlux_deriv_memLp hα v₂).toLp _),
      MemLp.coeFn_toLp (canonFlux_deriv_memLp hα v₁),
      MemLp.coeFn_toLp (canonFlux_deriv_memLp hα v₂), hae_d] with t h12 hadd h1 h2 hd
    rw [h12, hadd, Pi.add_apply, h1, h2, hd]
  map_smul' c v := by
    apply Lp.ext
    have hae_d : ∀ᵐ t ∂unitMeasure,
        deriv (canonFlux hα (c • v)) t = c * deriv (canonFlux hα v) t := by
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
      have hev : canonFlux hα (c • v) =ᶠ[𝓝 t] fun y ↦ c * canonFlux hα v y := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
        exact canonFlux_smul hα c v (Ioo_subset_Icc_self hy)
      rw [hev.deriv_eq, deriv_const_mul_field]
    filter_upwards [MemLp.coeFn_toLp (canonFlux_deriv_memLp hα (c • v)),
      Lp.coeFn_smul c ((canonFlux_deriv_memLp hα v).toLp _),
      MemLp.coeFn_toLp (canonFlux_deriv_memLp hα v), hae_d] with t hc hsmul h1 hd
    rw [hc, RingHom.id_apply, hsmul, Pi.smul_apply, h1, smul_eq_mul, hd]

/-- The degenerate Robin operator $(\mathcal{A}, D(\mathcal{A}))$ as an unbounded `LinearPMap`
on `L2Unit`. -/
@[expose] def degenerateRobinPMap (α β₀ β₁ : ℝ) (hα : IsDegeneracyRate α) :
    L2Unit →ₗ.[ℝ] L2Unit :=
  ⟨degenerateRobinDomainSubmodule α β₀ β₁ hα, degenerateRobinToFun α β₀ β₁ hα⟩

/-- Almost everywhere on $(0, 1)$, `degenerateRobinPMap α β₀ β₁ hα v` agrees with
`degenerateRobinOp α (canonRep hα v)`. -/
theorem degenerateRobinPMap_apply_ae_eq {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (v : (degenerateRobinPMap α β₀ β₁ hα).domain) :
    ((degenerateRobinPMap α β₀ β₁ hα v : L2Unit) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      degenerateRobinOp α (canonRep hα v) :=
  (MemLp.coeFn_toLp (canonFlux_deriv_memLp hα v)).trans
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hx ↦
      (degenerateRobinOp_eq_deriv_of_eqOn (canonFlux_eq hα v) hx).symm)

private lemma inner_degenerateRobinPMap_eq_intervalIntegral {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α)
    (u v : (degenerateRobinPMap α β₀ β₁ hα).domain) :
    ⟪degenerateRobinPMap α β₀ β₁ hα u, (v : L2Unit)⟫_ℝ =
      ∫ x in (0 : ℝ)..1, degenerateRobinOp α (canonRep hα u) x * canonRep hα v x := by
  rw [inner_L2Unit_eq_intervalIntegral, intervalIntegral_zero_one_eq_Ioo,
    intervalIntegral_zero_one_eq_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [degenerateRobinPMap_apply_ae_eq hα u, canonRep_ae_eq hα v] with x hAu hv
  rw [hAu, hv]

/-! ### Graph-Norm Embeddings -/

/-- Energy bound in terms of the graph pairing:
$\int_0^1 x^\alpha u_x^2\,dx \le \|\mathcal{A} v\| \|v\|$. -/
theorem integral_rpow_deriv_canonRep_sq_le {α β₀ β₁ : ℝ}
    (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0)
    (v : (degenerateRobinPMap α β₀ β₁ hα).domain) :
    ∫ x in (0 : ℝ)..1, x ^ α * deriv (canonRep hα v) x ^ 2 ≤
      ‖degenerateRobinPMap α β₀ β₁ hα v‖ * ‖(v : L2Unit)‖ := by
  have hid := integral_degenerateRobinOp_mul_self hβ₁ (canonRep_mem hα v)
  rw [← inner_degenerateRobinPMap_eq_intervalIntegral hα v v] at hid
  have hbd : 0 ≤ (β₀ / β₁) * canonRep hα v 0 ^ 2 :=
    mul_nonneg (div_nonneg_of_mul_nonneg hβ hβ₁) (sq_nonneg _)
  have hcs : -⟪degenerateRobinPMap α β₀ β₁ hα v, (v : L2Unit)⟫_ℝ ≤
      ‖degenerateRobinPMap α β₀ β₁ hα v‖ * ‖(v : L2Unit)‖ :=
    (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  linarith

/-- Uniform $L^\infty([0, 1])$ bound on `canonRep` by the graph norm $\|v\| + \|\mathcal{A} v\|$. -/
theorem exists_canonRep_sup_bound {α β₀ β₁ : ℝ}
    (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) :
    ∃ C > (0 : ℝ), ∀ v : (degenerateRobinPMap α β₀ β₁ hα).domain, ∀ x ∈ Icc (0 : ℝ) 1,
      |canonRep hα v x| ≤ C * (‖(v : L2Unit)‖ + ‖degenerateRobinPMap α β₀ β₁ hα v‖) := by
  let K : ℝ := Real.sqrt (∫ t in (0 : ℝ)..1, t ^ (-α))
  refine ⟨K + 1, by positivity, fun v x hx ↦ ?_⟩
  have h1 := abs_le_sqrt_energy_of_memH1Alpha hα (canonRep_mem hα v).1.1 hx
  have h2 := integral_rpow_deriv_canonRep_sq_le hα hβ hβ₁ v
  have hsq : Real.sqrt (∫ t in (0 : ℝ)..1, t ^ α * deriv (canonRep hα v) t ^ 2) ≤
      ‖(v : L2Unit)‖ + ‖degenerateRobinPMap α β₀ β₁ hα v‖ := by
    calc Real.sqrt (∫ t in (0 : ℝ)..1, t ^ α * deriv (canonRep hα v) t ^ 2)
        ≤ Real.sqrt ((‖(v : L2Unit)‖ + ‖degenerateRobinPMap α β₀ β₁ hα v‖) ^ 2) :=
          Real.sqrt_le_sqrt (h2.trans (by
            nlinarith [norm_nonneg (v : L2Unit), norm_nonneg (degenerateRobinPMap α β₀ β₁ hα v)]))
      _ = ‖(v : L2Unit)‖ + ‖degenerateRobinPMap α β₀ β₁ hα v‖ :=
          Real.sqrt_sq (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hKnn : 0 ≤ K := Real.sqrt_nonneg _
  have hgn : 0 ≤ ‖(v : L2Unit)‖ + ‖degenerateRobinPMap α β₀ β₁ hα v‖ :=
    add_nonneg (norm_nonneg _) (norm_nonneg _)
  calc |canonRep hα v x|
      ≤ K * Real.sqrt (∫ t in (0 : ℝ)..1, t ^ α * deriv (canonRep hα v) t ^ 2) := h1
    _ ≤ K * (‖(v : L2Unit)‖ + ‖degenerateRobinPMap α β₀ β₁ hα v‖) :=
        mul_le_mul_of_nonneg_left hsq hKnn
    _ ≤ (K + 1) * (‖(v : L2Unit)‖ + ‖degenerateRobinPMap α β₀ β₁ hα v‖) := by nlinarith

/-- Uniform $L^\infty([0, 1])$ bound on `canonFlux` by the graph norm
$\|v\| + \|\mathcal{A} v\|$. -/
theorem exists_canonFlux_sup_bound {α β₀ β₁ : ℝ}
    (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) :
    ∃ C > (0 : ℝ), ∀ v : (degenerateRobinPMap α β₀ β₁ hα).domain, ∀ x ∈ Icc (0 : ℝ) 1,
      |canonFlux hα v x| ≤ C * (‖(v : L2Unit)‖ + ‖degenerateRobinPMap α β₀ β₁ hα v‖) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_canonRep_sup_bound hα hβ hβ₁
  refine ⟨|β₀ / β₁| * C₀ + 1, by positivity, fun v x hx ↦ ?_⟩
  have hsub : ∫ t in (0 : ℝ)..x, deriv (canonFlux hα v) t =
      canonFlux hα v x - canonFlux hα v 0 :=
    ((canonFlux_ac hα v).mono (by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc le_rfl hx.2)).integral_deriv_eq_sub
  have hint_abs : IntervalIntegrable (fun t ↦ |deriv (canonFlux hα v) t|) volume 0 1 :=
    (canonFlux_ac hα v).intervalIntegrable_deriv.abs
  have hle1 : |∫ t in (0 : ℝ)..x, deriv (canonFlux hα v) t| ≤
      ∫ t in (0 : ℝ)..1, |deriv (canonFlux hα v) t| := by
    have h1 : |∫ t in (0 : ℝ)..x, deriv (canonFlux hα v) t| ≤
        ∫ t in (0 : ℝ)..x, |deriv (canonFlux hα v) t| :=
      intervalIntegral.abs_integral_le_integral_abs hx.1
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_abs.mono_set (by
        rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hx.2))
      (hint_abs.mono_set (by
        rw [uIcc_of_le hx.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hx.1 le_rfl))
    have hnn : 0 ≤ ∫ t in x..1, |deriv (canonFlux hα v) t| :=
      intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ abs_nonneg _
    linarith
  have hcs : ∫ t in (0 : ℝ)..1, |deriv (canonFlux hα v) t| ≤
      ‖degenerateRobinPMap α β₀ β₁ hα v‖ := by
    have h := integral_abs_mul_le_sqrt (memLp_const (1 : ℝ)) (canonFlux_deriv_memLp hα v)
    simp only [one_mul, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      Real.sqrt_one] at h
    have hnorm : Real.sqrt (∫ t in (0 : ℝ)..1, deriv (canonFlux hα v) t ^ 2) =
        ‖degenerateRobinPMap α β₀ β₁ hα v‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (degenerateRobinPMap α β₀ β₁ hα v)),
        norm_sq_L2Unit_eq_intervalIntegral, intervalIntegral_zero_one_eq_Ioo,
        intervalIntegral_zero_one_eq_Ioo]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (canonFlux_deriv_memLp hα v)] with t ht
      exact congrArg (· ^ 2) ht.symm
    linarith
  have hg0 : |canonFlux hα v 0| ≤
      |β₀ / β₁| * C₀ * (‖(v : L2Unit)‖ + ‖degenerateRobinPMap α β₀ β₁ hα v‖) := by
    rw [canonFlux_zero_eq hα hβ₁ v, abs_mul]
    have hmul := mul_le_mul_of_nonneg_left (hC₀ v 0 ⟨le_rfl, zero_le_one⟩) (abs_nonneg (β₀ / β₁))
    linarith
  have hnv : 0 ≤ ‖(v : L2Unit)‖ := norm_nonneg _
  calc |canonFlux hα v x|
      ≤ |canonFlux hα v 0| + |∫ t in (0 : ℝ)..x, deriv (canonFlux hα v) t| := by
        rw [show canonFlux hα v x = canonFlux hα v 0 + ∫ t in (0 : ℝ)..x, deriv (canonFlux hα v) t
          by linarith]
        exact abs_add_le _ _
    _ ≤ |β₀ / β₁| * C₀ * (‖(v : L2Unit)‖ + ‖degenerateRobinPMap α β₀ β₁ hα v‖) +
          ‖degenerateRobinPMap α β₀ β₁ hα v‖ := add_le_add hg0 (hle1.trans hcs)
    _ ≤ (|β₀ / β₁| * C₀ + 1) * (‖(v : L2Unit)‖ + ‖degenerateRobinPMap α β₀ β₁ hα v‖) := by
        nlinarith

/-! ### Symmetry, Dissipativity, Density, m-Dissipativity, and Self-Adjointness -/

/-- Symmetry of the degenerate Robin operator on `L2Unit` when $\beta_1 \ne 0$. -/
theorem degenerateRobinPMap_inner_eq {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α) (hβ₁ : β₁ ≠ 0)
    (u v : (degenerateRobinPMap α β₀ β₁ hα).domain) :
    ⟪degenerateRobinPMap α β₀ β₁ hα u, (v : L2Unit)⟫_ℝ =
      ⟪(u : L2Unit), degenerateRobinPMap α β₀ β₁ hα v⟫_ℝ := by
  rw [inner_degenerateRobinPMap_eq_intervalIntegral hα u v,
    real_inner_comm, inner_degenerateRobinPMap_eq_intervalIntegral hα v u,
    integral_degenerateRobinOp_mul_eq hβ₁ (canonRep_mem hα u) (canonRep_mem hα v)]
  exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

/-- Dissipativity of `degenerateRobinPMap` under $\beta_0 \beta_1 \ge 0$, $\beta_1 \ne 0$. -/
theorem degenerateRobinPMap_isDissipative {α β₀ β₁ : ℝ}
    (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) :
    TauCeti.Semigroups.IsDissipative (degenerateRobinPMap α β₀ β₁ hα) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
  intro v
  rw [inner_degenerateRobinPMap_eq_intervalIntegral hα v v]
  exact integral_degenerateRobinOp_mul_self_nonpos (κ := 1 / 2)
    ⟨⟨by norm_num, by norm_num⟩, hβ, hβ₁⟩ (canonRep_mem hα v)

private lemma memDegenerateRobinDomain_of_contDiffBump {α β₀ β₁ : ℝ}
    (hα : IsDegeneracyRate α) {c : ℝ} (b : ContDiffBump c)
    (hleft : 0 < c - b.rOut) (hright : c + b.rOut < 1) :
    MemDegenerateRobinDomain α β₀ β₁ (b : ℝ → ℝ) := by
  have hb_zero_left : ∀ x, x ≤ c - b.rOut → b x = 0 := fun x hx ↦
    b.zero_of_le_dist (by rw [Real.dist_eq, abs_of_nonpos (by linarith [b.rOut_pos])]; linarith)
  have hb_zero_right : ∀ x, c + b.rOut ≤ x → b x = 0 := fun x hx ↦
    b.zero_of_le_dist (by rw [Real.dist_eq, abs_of_nonneg (by linarith [b.rOut_pos])]; linarith)
  have hb_smooth : ContDiff ℝ 2 (b : ℝ → ℝ) := b.contDiff
  have hb_deriv_cont : Continuous (deriv (b : ℝ → ℝ)) :=
    (hb_smooth.of_le (by norm_num)).continuous_deriv le_rfl
  have hb_deriv_zero_left : ∀ x < c - b.rOut, deriv (b : ℝ → ℝ) x = 0 := fun x hx ↦ by
    have hev : (b : ℝ → ℝ) =ᶠ[𝓝 x] 0 := by
      filter_upwards [Iio_mem_nhds hx] with y hy; exact hb_zero_left y hy.le
    rw [hev.deriv_eq]; simp [Pi.zero_def]
  let g : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else x ^ α * deriv (b : ℝ → ℝ) x
  have hg_zero_near : ∀ x < c - b.rOut, g x = 0 := fun x hx ↦ by
    dsimp only [g]; split_ifs with hle
    · rfl
    · rw [hb_deriv_zero_left x hx, mul_zero]
  have hg_cd : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x < c - b.rOut
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hx] with y hy; exact hg_zero_near y hy
    · have hx_pos : 0 < x := lt_of_lt_of_le hleft (not_lt.mp hx)
      have hev : g =ᶠ[𝓝 x] fun y ↦ y ^ α * deriv (b : ℝ → ℝ) y := by
        filter_upwards [Ioi_mem_nhds hx_pos] with y hy
        dsimp only [g]
        exact ite_eq_right_iff.mpr fun hle ↦ absurd hy (not_lt.mpr hle)
      have hdb : ContDiff ℝ 1 (deriv (b : ℝ → ℝ)) :=
        (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (b : ℝ → ℝ) from hb_smooth)).2.2
      exact ((contDiffAt_id.rpow_const_of_ne hx_pos.ne').mul
        hdb.contDiffAt).congr_of_eventuallyEq hev
  have hg_eq : ∀ x ∈ Ioo (0 : ℝ) 1, g x = x ^ α * deriv (b : ℝ → ℝ) x := fun x hx ↦ by
    dsimp only [g]
    exact ite_eq_right_iff.mpr fun hle ↦ absurd hx.1 (not_lt.mpr hle)
  refine ⟨⟨⟨memLp_two_of_continuousOn_Icc b.continuous.continuousOn,
    ((hb_smooth.of_le (by norm_num)).contDiffOn).absolutelyContinuousOnInterval,
    memLp_two_of_continuousOn_Icc
      ((continuous_id.rpow_const fun _ ↦ Or.inr (by linarith [hα.1])).continuousOn.mul
        hb_deriv_cont.continuousOn),
    hb_zero_right 1 hright.le⟩, g, hg_cd.contDiffOn.absolutelyContinuousOnInterval, hg_eq,
    memLp_two_of_continuousOn_Icc (hg_cd.continuous_deriv le_rfl).continuousOn⟩, ?_⟩
  rw [robinBoundaryFlux_eq_of_eqOn hg_cd.continuous.continuousOn hg_eq,
    hb_zero_left 0 hleft.le, hg_zero_near 0 hleft]; ring

/-- Density of the domain $D(\mathcal{A})$ in `L2Unit`. -/
theorem degenerateRobinPMap_dense {α β₀ β₁ : ℝ} (hα : IsDegeneracyRate α) :
    Dense ((degenerateRobinPMap α β₀ β₁ hα).domain : Set L2Unit) := by
  set K : Submodule ℝ L2Unit := (degenerateRobinPMap α β₀ β₁ hα).domain
  suffices hbot : Kᗮ = ⊥ by
    have hcl_orth : K.topologicalClosureᗮ = ⊥ :=
      le_bot_iff.mp ((Submodule.orthogonal_le K.le_topologicalClosure).trans hbot.le)
    have hcl : K.topologicalClosure = ⊤ :=
      (Submodule.orthogonal_eq_bot_iff (K := K.topologicalClosure)).mp hcl_orth
    intro x
    have hx : x ∈ (K.topologicalClosure : Set L2Unit) := by rw [hcl]; trivial
    exact hx
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hint_f : Integrable (f : ℝ → ℝ) unitMeasure := (Lp.memLp f).integrable one_le_two
  have hint_ab : ∀ a b : ℝ, 0 < a → a < b → b < 1 → ∫ x in a..b, (f : ℝ → ℝ) x = 0 := by
    intro a b ha hab hb
    let c : ℝ := (a + b) / 2
    let r : ℝ := (b - a) / 2
    let m : ℝ := min a (1 - b)
    have hc_def : c = (a + b) / 2 := rfl
    have hr_def : r = (b - a) / 2 := rfl
    have hr_pos : 0 < r := by linarith
    have hm_pos : 0 < m := lt_min ha (by linarith)
    let bump : ℕ → ContDiffBump c := fun n ↦
      { rIn := r, rOut := r + m / (n + 2 : ℝ), rIn_pos := hr_pos,
        rIn_lt_rOut := by have : 0 < m / (n + 2 : ℝ) := div_pos hm_pos (by positivity); linarith }
    have hzero : ∀ n : ℕ, ∫ x in Ioo (0 : ℝ) 1, (bump n x) * (f : ℝ → ℝ) x = 0 := fun n ↦ by
      have hd : m / (n + 2 : ℝ) < m := by
        rw [div_lt_iff₀ (by positivity)]
        have hn : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      have hma : m ≤ a := min_le_left a (1 - b)
      have hmb : m ≤ 1 - b := min_le_right a (1 - b)
      have hmem : MemDegenerateRobinDomain α β₀ β₁ (bump n : ℝ → ℝ) :=
        memDegenerateRobinDomain_of_contDiffBump hα (bump n)
          (by change 0 < c - (r + m / (n + 2 : ℝ)); linarith)
          (by change c + (r + m / (n + 2 : ℝ)) < 1; linarith)
      let v : K := ⟨hmem.1.1.1.toLp (bump n : ℝ → ℝ),
        ⟨bump n, hmem, MemLp.coeFn_toLp hmem.1.1.1⟩⟩
      have hinner : ⟪(v : L2Unit), f⟫_ℝ = 0 := hf v v.2
      rw [inner_L2Unit_eq_intervalIntegral, intervalIntegral_zero_one_eq_Ioo] at hinner
      refine (integral_congr_ae ?_).trans hinner
      filter_upwards [MemLp.coeFn_toLp hmem.1.1.1] with x hx
      exact congrArg (· * (f : ℝ → ℝ) x) hx.symm
    have htend : Tendsto (fun n : ℕ ↦ ∫ x in Ioo (0 : ℝ) 1, (bump n x) * (f : ℝ → ℝ) x)
        atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1, (Icc a b).indicator (f : ℝ → ℝ) x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖(f : ℝ → ℝ) x‖)
        (fun n ↦ (bump n).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
        hint_f.norm (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [norm_mul, Real.norm_of_nonneg (bump n).nonneg]
          exact mul_le_of_le_one_left (norm_nonneg _) (bump n).le_one) ?_
      refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ Icc a b
      · rw [indicator_of_mem hx]
        have hball : x ∈ Metric.closedBall c r := by
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; constructor <;> linarith [hx.1, hx.2]
        exact tendsto_const_nhds.congr fun n ↦ by
          rw [(bump n).one_of_mem_closedBall hball, one_mul]
      · rw [indicator_of_notMem hx]
        have hdist : r < dist x c := by
          rw [Real.dist_eq]
          by_cases hxa : x < a
          · rw [abs_of_nonpos (by linarith)]; linarith
          · have hbx : b < x := by
              rcases lt_or_ge b x with h | h
              · exact h
              · exact absurd ⟨not_lt.mp hxa, h⟩ hx
            rw [abs_of_nonneg (by linarith)]; linarith
        have hlim : Tendsto (fun n : ℕ ↦ r + m / (n + 2 : ℝ)) atTop (𝓝 (r + 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        rw [add_zero] at hlim
        exact tendsto_const_nhds.congr' ((hlim.eventually (gt_mem_nhds hdist)).mono fun n hn ↦ by
          dsimp only; rw [(bump n).zero_of_le_dist hn.le, zero_mul])
    have hlim0 : ∫ x in Ioo (0 : ℝ) 1, (Icc a b).indicator (f : ℝ → ℝ) x = 0 :=
      tendsto_nhds_unique (htend.congr fun n ↦ hzero n) tendsto_const_nhds
    rwa [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr (Icc_subset_Ioo ha hb), integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab.le] at hlim0
  let F : ℝ → ℝ := fun x ↦ ∫ t in (1 / 2 : ℝ)..x, (f : ℝ → ℝ) t
  have hF_zero : ∀ x ∈ Ioo (0 : ℝ) 1, F x = 0 := fun x hx ↦ by
    dsimp only [F]
    rcases lt_trichotomy x (1 / 2 : ℝ) with hlt | heq | hgt
    · rw [intervalIntegral.integral_symm, hint_ab x (1 / 2) hx.1 hlt (by norm_num), neg_zero]
    · rw [heq, intervalIntegral.integral_same]
    · exact hint_ab (1 / 2) x (by norm_num) hgt hx.2
  have hint_01 : IntervalIntegrable (f : ℝ → ℝ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]; exact hint_f
  have hae_zero : (f : ℝ → ℝ) =ᵐ[unitMeasure] 0 := by
    change ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), (f : ℝ → ℝ) x = 0
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hint_01.ae_hasDerivAt_integral] with x hdx hx
    have hx' : x ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx
    have h12 : (1 / 2 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; constructor <;> norm_num
    have hd2 : HasDerivAt F 0 x := by
      refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hF_zero y hy
    exact (hdx hx' (1 / 2) h12).unique hd2
  exact Lp.ext (hae_zero.trans (Lp.coeFn_zero ℝ 2 _).symm)

/-! ### Auxiliary Hilbert Space $H^1_\alpha(0, 1)$ and Lax–Milgram m-Dissipativity -/

private def h1AlphaSubmodule (α : ℝ) : Submodule ℝ (WithLp 2 (L2Unit × L2Unit)) where
  carrier := {p | ∃ u : ℝ → ℝ, MemH1Alpha α u ∧
    ((WithLp.ofLp p).1 : ℝ → ℝ) =ᵐ[unitMeasure] u ∧
    ((WithLp.ofLp p).2 : ℝ → ℝ) =ᵐ[unitMeasure] fun x ↦ x ^ (α / 2) * deriv u x}
  zero_mem' := ⟨0, memH1Alpha_zero α, Lp.coeFn_zero ℝ 2 _,
    (Lp.coeFn_zero ℝ 2 _).trans (Eventually.of_forall fun _ ↦ by simp [Pi.zero_def])⟩
  add_mem' := by
    rintro p₁ p₂ ⟨u₁, hu₁, h1a, h1b⟩ ⟨u₂, hu₂, h2a, h2b⟩
    refine ⟨u₁ + u₂, memH1Alpha_add hu₁ hu₂, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add (WithLp.ofLp p₁).1 (WithLp.ofLp p₂).1, h1a, h2a]
        with x ha h1 h2
      change (((WithLp.ofLp p₁).1 + (WithLp.ofLp p₂).1 : L2Unit) : ℝ → ℝ) x = u₁ x + u₂ x
      rw [ha, Pi.add_apply, h1, h2]
    · filter_upwards [Lp.coeFn_add (WithLp.ofLp p₁).2 (WithLp.ofLp p₂).2, h1b, h2b,
        ae_deriv_add_of_ac hu₁.2.1 hu₂.2.1] with x ha h1 h2 hd
      change (((WithLp.ofLp p₁).2 + (WithLp.ofLp p₂).2 : L2Unit) : ℝ → ℝ) x = _
      rw [ha, Pi.add_apply, h1, h2, hd]; ring
  smul_mem' := by
    rintro c p ⟨u, hu, h1, h2⟩
    refine ⟨c • u, memH1Alpha_smul c hu, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c (WithLp.ofLp p).1, h1] with x hs ha
      change ((c • (WithLp.ofLp p).1 : L2Unit) : ℝ → ℝ) x = c * u x
      rw [hs, Pi.smul_apply, ha, smul_eq_mul]
    · filter_upwards [Lp.coeFn_smul c (WithLp.ofLp p).2, h2] with x hs hb
      change ((c • (WithLp.ofLp p).2 : L2Unit) : ℝ → ℝ) x = _
      rw [hs, Pi.smul_apply, hb, smul_eq_mul]
      change c * (x ^ (α / 2) * deriv u x) = x ^ (α / 2) * deriv (fun y ↦ c * u y) x
      rw [deriv_const_mul_field]; ring

private lemma h1AlphaSubmodule_isClosed {α : ℝ} (hα : IsDegeneracyRate α) :
    IsClosed (h1AlphaSubmodule α : Set (WithLp 2 (L2Unit × L2Unit))) := by
  refine IsSeqClosed.isClosed fun p q hp htend ↦ ?_
  have h1_tend : Tendsto (fun n ↦ (WithLp.ofLp (p n)).1) atTop (𝓝 (WithLp.ofLp q).1) :=
    ((WithLp.fstL 2 ℝ L2Unit L2Unit).continuous.tendsto q).comp htend
  have h2_tend : Tendsto (fun n ↦ (WithLp.ofLp (p n)).2) atTop (𝓝 (WithLp.ofLp q).2) :=
    ((WithLp.sndL 2 ℝ L2Unit L2Unit).continuous.tendsto q).comp htend
  set w : L2Unit := (WithLp.ofLp q).2
  let h : ℝ → ℝ := fun t ↦ t ^ (-(α / 2)) * (w : ℝ → ℝ) t
  have hh_int : IntervalIntegrable h volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (memLp_rpow_neg_half hα).integrable_mul (Lp.memLp w)
  let u : ℝ → ℝ := fun x ↦ ∫ t in (1 : ℝ)..x, h t
  have hu_ac : AbsolutelyContinuousOnInterval u 0 1 :=
    hh_int.absolutelyContinuousOnInterval_intervalIntegral
      (by rw [uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩)
  have hu_lp : MemLp u 2 unitMeasure := memLp_two_of_continuousOn_Icc (continuousOn_Icc_of_ac hu_ac)
  have hu_deriv : (fun x ↦ x ^ (α / 2) * deriv u x) =ᵐ[unitMeasure] (w : ℝ → ℝ) := by
    change ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), x ^ (α / 2) * deriv u x = (w : ℝ → ℝ) x
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hh_int.ae_hasDerivAt_integral] with x hdx hx
    have hx' : x ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx
    have h1' : (1 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩
    rw [(hdx hx' 1 h1').deriv]; dsimp only [h]
    rw [← mul_assoc, mul_comm (x ^ (α / 2)), rpow_mul_rpow_neg_half hx.1, one_mul]
  have hmem : MemH1Alpha α u :=
    ⟨hu_lp, hu_ac, (Lp.memLp w).ae_eq hu_deriv.symm, intervalIntegral.integral_same⟩
  have h1_to_u : Tendsto (fun n ↦ (WithLp.ofLp (p n)).1) atTop (𝓝 (hu_lp.toLp u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    let K : ℝ := Real.sqrt (∫ t in (0 : ℝ)..1, t ^ (-α))
    have hbound : ∀ n : ℕ, ‖(WithLp.ofLp (p n)).1 - hu_lp.toLp u‖ ≤
        K * ‖(WithLp.ofLp (p n)).2 - w‖ := fun n ↦ by
      obtain ⟨un, hun, hun1, hun2⟩ := hp n
      have hdiff_mem : MemH1Alpha α (un - u) := by
        simpa [sub_eq_add_neg, neg_one_smul] using
          memH1Alpha_add hun (memH1Alpha_smul (-1 : ℝ) hmem)
      have hsq_eq : ∫ t in (0 : ℝ)..1, t ^ α * deriv (un - u) t ^ 2 =
          ‖(WithLp.ofLp (p n)).2 - w‖ ^ 2 := by
        rw [norm_sq_L2Unit_eq_intervalIntegral, intervalIntegral_zero_one_eq_Ioo,
          intervalIntegral_zero_one_eq_Ioo]
        refine integral_congr_ae ?_
        have hd_sub : ∀ᵐ t ∂unitMeasure, deriv (un - u) t = deriv un t - deriv u t := by
          rw [ae_restrict_iff' measurableSet_Ioo]
          filter_upwards [hun.2.1.ae_differentiableAt, hu_ac.ae_differentiableAt]
            with t hd1 hd2 ht
          have ht' : t ∈ uIcc (0 : ℝ) 1 := by
            rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht
          exact ((hd1 ht').hasDerivAt.sub (hd2 ht').hasDerivAt).deriv
        filter_upwards [Lp.coeFn_sub (WithLp.ofLp (p n)).2 w, hun2, hu_deriv, hd_sub,
          ae_restrict_mem measurableSet_Ioo] with t hsub h2n h2u hd ht
        rw [hsub, Pi.sub_apply, h2n, ← h2u, hd, ← rpow_half_mul_half ht.1]
        ring
      have hsq_norm : ‖(WithLp.ofLp (p n)).1 - hu_lp.toLp u‖ ^ 2 ≤
          (K * ‖(WithLp.ofLp (p n)).2 - w‖) ^ 2 := by
        rw [norm_sq_L2Unit_eq_intervalIntegral, intervalIntegral_zero_one_eq_Ioo]
        calc ∫ x in Ioo (0 : ℝ) 1, (((WithLp.ofLp (p n)).1 - hu_lp.toLp u : L2Unit) : ℝ → ℝ) x ^ 2
            = ∫ x in Ioo (0 : ℝ) 1, (un x - u x) ^ 2 := by
              refine integral_congr_ae ?_
              filter_upwards [Lp.coeFn_sub (WithLp.ofLp (p n)).1 (hu_lp.toLp u),
                hun1, MemLp.coeFn_toLp hu_lp] with x hsub h1n h1u
              rw [hsub, Pi.sub_apply, h1n, h1u]
          _ ≤ ∫ _x in Ioo (0 : ℝ) 1, (K * ‖(WithLp.ofLp (p n)).2 - w‖) ^ 2 := by
              refine integral_mono_ae (hun.1.sub hu_lp).integrable_sq
                (integrableOn_const (by simp)) ?_
              refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
              have hle := abs_le_sqrt_energy_of_memH1Alpha hα hdiff_mem (Ioo_subset_Icc_self hx)
              rw [hsq_eq, Real.sqrt_sq (norm_nonneg _)] at hle
              dsimp only
              rw [← sq_abs (un x - u x)]
              exact pow_le_pow_left₀ (abs_nonneg _) hle 2
          _ = (K * ‖(WithLp.ofLp (p n)).2 - w‖) ^ 2 := by simp
      nlinarith [norm_nonneg ((WithLp.ofLp (p n)).1 - hu_lp.toLp u),
        mul_nonneg (Real.sqrt_nonneg (∫ t in (0 : ℝ)..1, t ^ (-α)))
          (norm_nonneg ((WithLp.ofLp (p n)).2 - w))]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      (by simpa using (tendsto_iff_norm_sub_tendsto_zero.mp h2_tend).const_mul K)
  refine ⟨u, hmem, ?_, hu_deriv.symm⟩
  rw [tendsto_nhds_unique h1_tend h1_to_u]
  exact MemLp.coeFn_toLp hu_lp

private lemma degenerateRobinPMap_one_sub_surjective {α β₀ β₁ : ℝ}
    (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) :
    Function.Surjective (fun v : (degenerateRobinPMap α β₀ β₁ hα).domain ↦
      (1 : ℝ) • (v : L2Unit) - degenerateRobinPMap α β₀ β₁ hα v) := by
  set H := h1AlphaSubmodule α
  have : CompleteSpace ↥H := (h1AlphaSubmodule_isClosed hα).completeSpace_coe
  let rep : ↥H → ℝ → ℝ := fun p ↦ p.2.choose
  have hrep_mem : ∀ p : ↥H, MemH1Alpha α (rep p) := fun p ↦ p.2.choose_spec.1
  have hrep_ae1 : ∀ p : ↥H,
      ((WithLp.ofLp (p : WithLp 2 (L2Unit × L2Unit))).1 : ℝ → ℝ) =ᵐ[unitMeasure] rep p :=
    fun p ↦ p.2.choose_spec.2.1
  have hrep_ae2 : ∀ p : ↥H,
      ((WithLp.ofLp (p : WithLp 2 (L2Unit × L2Unit))).2 : ℝ → ℝ) =ᵐ[unitMeasure]
        fun x ↦ x ^ (α / 2) * deriv (rep p) x := fun p ↦ p.2.choose_spec.2.2
  have hrep_cont : ∀ p : ↥H, ContinuousOn (rep p) (Icc 0 1) :=
    fun p ↦ continuousOn_Icc_of_ac (hrep_mem p).2.1
  have hrep_eq : ∀ (p : ↥H) {u : ℝ → ℝ}, ContinuousOn u (Icc 0 1) →
      ((WithLp.ofLp (p : WithLp 2 (L2Unit × L2Unit))).1 : ℝ → ℝ) =ᵐ[unitMeasure] u →
      EqOn (rep p) u (Icc 0 1) := fun p u hu hae ↦
    eqOn_Icc_of_ae_eq_Ioo (hrep_cont p) hu ((hrep_ae1 p).symm.trans hae)
  let K : ℝ := Real.sqrt (∫ t in (0 : ℝ)..1, t ^ (-α))
  let evalZero : ↥H →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun p ↦ rep p 0
        map_add' := fun p₁ p₂ ↦ by
          refine hrep_eq (p₁ + p₂) ((hrep_cont p₁).add (hrep_cont p₂)) ?_ ⟨le_rfl, zero_le_one⟩
          filter_upwards [Lp.coeFn_add (WithLp.ofLp p₁.1).1 (WithLp.ofLp p₂.1).1,
            hrep_ae1 p₁, hrep_ae1 p₂] with x hadd h1 h2
          change (((WithLp.ofLp p₁.1).1 + (WithLp.ofLp p₂.1).1 : L2Unit) : ℝ → ℝ) x =
            rep p₁ x + rep p₂ x
          rw [hadd, Pi.add_apply, h1, h2]
        map_smul' := fun c p ↦ by
          refine hrep_eq (c • p) (continuousOn_const.mul (hrep_cont p)) ?_ ⟨le_rfl, zero_le_one⟩
          filter_upwards [Lp.coeFn_smul c (WithLp.ofLp p.1).1, hrep_ae1 p] with x hsmul h1
          change ((c • (WithLp.ofLp p.1).1 : L2Unit) : ℝ → ℝ) x = c * rep p x
          rw [hsmul, Pi.smul_apply, h1, smul_eq_mul] }
      K
      (fun p ↦ by
        rw [Real.norm_eq_abs]
        have hle := abs_le_sqrt_energy_of_memH1Alpha hα (hrep_mem p) ⟨le_rfl, zero_le_one⟩
        have hsq : ∫ t in (0 : ℝ)..1, t ^ α * deriv (rep p) t ^ 2 =
            ‖(WithLp.ofLp (p : WithLp 2 (L2Unit × L2Unit))).2‖ ^ 2 := by
          rw [norm_sq_L2Unit_eq_intervalIntegral, intervalIntegral_zero_one_eq_Ioo,
            intervalIntegral_zero_one_eq_Ioo]
          refine integral_congr_ae ?_
          filter_upwards [hrep_ae2 p, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
          rw [ht, mul_pow, ← Real.rpow_mul_natCast ht_mem.1.le]; congr 2; push_cast; ring
        have h2le : ‖(WithLp.ofLp (p : WithLp 2 (L2Unit × L2Unit))).2‖ ≤ ‖p‖ := by
          have hnorm_sq : ‖p‖ ^ 2 =
              ‖(WithLp.ofLp (p : WithLp 2 (L2Unit × L2Unit))).1‖ ^ 2 +
              ‖(WithLp.ofLp (p : WithLp 2 (L2Unit × L2Unit))).2‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, Submodule.coe_inner, WithLp.prod_inner_apply,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
          nlinarith [norm_nonneg p, norm_nonneg (WithLp.ofLp p.1).1,
            norm_nonneg (WithLp.ofLp p.1).2]
        rw [hsq, Real.sqrt_sq (norm_nonneg _)] at hle
        exact hle.trans (mul_le_mul_of_nonneg_left h2le (Real.sqrt_nonneg _)))
  let B : ↥H →L[ℝ] ↥H →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun p ↦
          { toFun := fun q ↦ ⟪p, q⟫_ℝ + (β₀ / β₁) * evalZero p * evalZero q
            map_add' := fun q₁ q₂ ↦ by rw [inner_add_right, map_add]; ring
            map_smul' := fun c q ↦ by
              rw [inner_smul_right, map_smul, RingHom.id_apply, smul_eq_mul]; ring }
        map_add' := fun p₁ p₂ ↦ by ext q; simp [inner_add_left]; ring
        map_smul' := fun c p ↦ by ext q; simp [inner_smul_left]; ring }
      (1 + (β₀ / β₁) * ‖evalZero‖ ^ 2)
      (fun p q ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |⟪p, q⟫_ℝ| ≤ ‖p‖ * ‖q‖ := abs_real_inner_le_norm p q
        have h2 : |(β₀ / β₁) * evalZero p * evalZero q| ≤
            (β₀ / β₁) * ‖evalZero‖ ^ 2 * ‖p‖ * ‖q‖ := by
          have hnn : 0 ≤ β₀ / β₁ := div_nonneg_of_mul_nonneg hβ hβ₁
          have hp := evalZero.le_opNorm p
          have hq := evalZero.le_opNorm q
          rw [Real.norm_eq_abs] at hp hq
          rw [abs_mul, abs_mul, abs_of_nonneg hnn]
          calc (β₀ / β₁) * |evalZero p| * |evalZero q|
              ≤ (β₀ / β₁) * (‖evalZero‖ * ‖p‖) * (‖evalZero‖ * ‖q‖) := by
                gcongr
            _ = (β₀ / β₁) * ‖evalZero‖ ^ 2 * ‖p‖ * ‖q‖ := by ring
        calc |⟪p, q⟫_ℝ + (β₀ / β₁) * evalZero p * evalZero q|
            ≤ |⟪p, q⟫_ℝ| + |(β₀ / β₁) * evalZero p * evalZero q| := abs_add_le _ _
          _ ≤ ‖p‖ * ‖q‖ + (β₀ / β₁) * ‖evalZero‖ ^ 2 * ‖p‖ * ‖q‖ := add_le_add h1 h2
          _ = (1 + (β₀ / β₁) * ‖evalZero‖ ^ 2) * ‖p‖ * ‖q‖ := by ring)
  have hB_coerc : IsCoercive B := by
    refine ⟨1, zero_lt_one, fun p ↦ ?_⟩
    have h1 : B p p = ‖p‖ ^ 2 + (β₀ / β₁) * evalZero p * evalZero p := by
      change ⟪p, p⟫_ℝ + (β₀ / β₁) * evalZero p * evalZero p = _
      rw [real_inner_self_eq_norm_sq]
    have hnn : 0 ≤ (β₀ / β₁) * evalZero p * evalZero p := by
      rw [mul_assoc]; exact mul_nonneg (div_nonneg_of_mul_nonneg hβ hβ₁) (mul_self_nonneg _)
    linarith
  intro f
  let ℓ : StrongDual ℝ ↥H :=
    (innerSL ℝ f).comp ((WithLp.fstL 2 ℝ L2Unit L2Unit).comp H.subtypeL)
  let p : ↥H := hB_coerc.solutionOfFunctional ℓ
  set u : ℝ → ℝ := rep p
  have hu_mem : MemH1Alpha α u := hrep_mem p
  have hvar : ∀ q : ↥H,
      (∫ x in (0 : ℝ)..1, (u x - (f : ℝ → ℝ) x) * rep q x) +
        (∫ x in (0 : ℝ)..1, x ^ α * deriv u x * deriv (rep q) x) +
        (β₀ / β₁) * u 0 * rep q 0 = 0 := fun q ↦ by
    have hsol := hB_coerc.apply_solutionOfFunctional_eq ℓ q
    have hB_eq : B p q =
        ⟪(WithLp.ofLp p.1).1, (WithLp.ofLp q.1).1⟫_ℝ +
        ⟪(WithLp.ofLp p.1).2, (WithLp.ofLp q.1).2⟫_ℝ +
        (β₀ / β₁) * u 0 * rep q 0 := by
      change ⟪p, q⟫_ℝ + (β₀ / β₁) * evalZero p * evalZero q = _
      rw [Submodule.coe_inner, WithLp.prod_inner_apply]
      rfl
    have hℓ_eq : ℓ q = ⟪f, (WithLp.ofLp q.1).1⟫_ℝ := rfl
    rw [hB_eq, hℓ_eq] at hsol
    have hi1 : ⟪(WithLp.ofLp p.1).1, (WithLp.ofLp q.1).1⟫_ℝ - ⟪f, (WithLp.ofLp q.1).1⟫_ℝ =
        ∫ x in (0 : ℝ)..1, (u x - (f : ℝ → ℝ) x) * rep q x := by
      rw [← inner_sub_left, inner_L2Unit_eq_intervalIntegral,
        intervalIntegral_zero_one_eq_Ioo, intervalIntegral_zero_one_eq_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (WithLp.ofLp p.1).1 f, hrep_ae1 p, hrep_ae1 q]
        with x hsub h1p h1q
      rw [hsub, Pi.sub_apply, h1p, h1q]
    have hi2 : ⟪(WithLp.ofLp p.1).2, (WithLp.ofLp q.1).2⟫_ℝ =
        ∫ x in (0 : ℝ)..1, x ^ α * deriv u x * deriv (rep q) x := by
      rw [inner_L2Unit_eq_intervalIntegral, intervalIntegral_zero_one_eq_Ioo,
        intervalIntegral_zero_one_eq_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hrep_ae2 p, hrep_ae2 q, ae_restrict_mem measurableSet_Ioo]
        with x h2p h2q hx
      rw [h2p, h2q]
      calc (x ^ (α / 2) * deriv u x) * (x ^ (α / 2) * deriv (rep q) x)
          = (x ^ (α / 2) * x ^ (α / 2)) * deriv u x * deriv (rep q) x := by ring
        _ = x ^ α * deriv u x * deriv (rep q) x := by rw [rpow_half_mul_half hx.1]
    linarith
  have huf_lp : MemLp (fun x ↦ u x - (f : ℝ → ℝ) x) 2 unitMeasure := hu_mem.1.sub (Lp.memLp f)
  have huf_int : IntervalIntegrable (fun x ↦ u x - (f : ℝ → ℝ) x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact huf_lp.integrable one_le_two
  let G : ℝ → ℝ := fun x ↦ (β₀ / β₁) * u 0 + ∫ s in (0 : ℝ)..x, (u s - (f : ℝ → ℝ) s)
  have hG_ac : AbsolutelyContinuousOnInterval G 0 1 :=
    (((contDiff_const (c := (β₀ / β₁) * u 0)).contDiffOn
        (n := 1)).absolutelyContinuousOnInterval).add
      (huf_int.absolutelyContinuousOnInterval_intervalIntegral
        (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩))
  have hG_cont : ContinuousOn G (Icc 0 1) := continuousOn_Icc_of_ac hG_ac
  have hG_deriv : deriv G =ᵐ[unitMeasure] fun x ↦ u x - (f : ℝ → ℝ) x := by
    change ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), deriv G x = u x - (f : ℝ → ℝ) x
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [huf_int.ae_hasDerivAt_integral] with x hdx hx
    have hx' : x ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx
    have h0' : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩
    exact ((hdx hx' 0 h0').const_add ((β₀ / β₁) * u 0)).deriv
  have hG0 : G 0 = (β₀ / β₁) * u 0 := by simp [G]
  have horth : ∀ v : ℝ → ℝ, MemH1Alpha α v →
      ∫ x in (0 : ℝ)..1, (x ^ α * deriv u x - G x) * deriv v x = 0 := fun v hv ↦ by
    let q : ↥H := ⟨WithLp.toLp 2 (hv.1.toLp v, hv.2.2.1.toLp (fun x ↦ x ^ (α / 2) * deriv v x)),
      ⟨v, hv, MemLp.coeFn_toLp hv.1, MemLp.coeFn_toLp hv.2.2.1⟩⟩
    have hqv : EqOn (rep q) v (Icc 0 1) :=
      hrep_eq q (continuousOn_Icc_of_ac hv.2.1) (MemLp.coeFn_toLp hv.1)
    have hvar_v : (∫ x in (0 : ℝ)..1, (u x - (f : ℝ → ℝ) x) * v x) +
        (∫ x in (0 : ℝ)..1, x ^ α * deriv u x * deriv v x) + (β₀ / β₁) * u 0 * v 0 = 0 := by
      have hq := hvar q
      have h1 : ∫ x in (0 : ℝ)..1, (u x - (f : ℝ → ℝ) x) * rep q x =
          ∫ x in (0 : ℝ)..1, (u x - (f : ℝ → ℝ) x) * v x := by
        refine intervalIntegral.integral_congr_uIoo ?_
        rw [uIoo_of_le zero_le_one]
        intro x hx; dsimp only; rw [hqv (Ioo_subset_Icc_self hx)]
      have h2 : ∫ x in (0 : ℝ)..1, x ^ α * deriv u x * deriv (rep q) x =
          ∫ x in (0 : ℝ)..1, x ^ α * deriv u x * deriv v x := by
        refine intervalIntegral.integral_congr_uIoo ?_
        rw [uIoo_of_le zero_le_one]
        intro x hx; dsimp only
        have hev : rep q =ᶠ[𝓝 x] v := by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hqv (Ioo_subset_Icc_self hy)
        rw [hev.deriv_eq]
      rwa [h1, h2, hqv ⟨le_rfl, zero_le_one⟩] at hq
    have hibp := hG_ac.integral_mul_deriv_eq_deriv_mul hv.2.1
    rw [hv.2.2.2, mul_zero, zero_sub, hG0] at hibp
    have hderiv_int : ∫ x in (0 : ℝ)..1, deriv G x * v x =
        ∫ x in (0 : ℝ)..1, (u x - (f : ℝ → ℝ) x) * v x := by
      rw [intervalIntegral_zero_one_eq_Ioo, intervalIntegral_zero_one_eq_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hG_deriv] with x hx; rw [hx]
    rw [hderiv_int] at hibp
    have hint1 : IntervalIntegrable (fun x ↦ x ^ α * deriv u x * deriv v x) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      refine (hu_mem.2.2.1.integrable_mul hv.2.2.1).congr ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
      change (x ^ (α / 2) * deriv u x) * (x ^ (α / 2) * deriv v x) = x ^ α * deriv u x * deriv v x
      calc (x ^ (α / 2) * deriv u x) * (x ^ (α / 2) * deriv v x)
          = (x ^ (α / 2) * x ^ (α / 2)) * deriv u x * deriv v x := by ring
        _ = x ^ α * deriv u x * deriv v x := by rw [rpow_half_mul_half hx.1]
    have hint2 : IntervalIntegrable (fun x ↦ G x * deriv v x) volume 0 1 := by
      obtain ⟨M, hM⟩ := hG_ac.exists_bound
      have hM_int : IntegrableOn (fun x ↦ M * ‖deriv v x‖) (Ioo (0 : ℝ) 1) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        exact hv.2.1.intervalIntegrable_deriv.norm.const_mul M
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      refine hM_int.mono'
        (((hG_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
          (hv.2.1.intervalIntegrable_deriv.aestronglyMeasurable.mono_set Ioo_subset_Ioc_self))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right
            (hM x (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx)) (norm_nonneg _))
    have hsub_int : ∫ x in (0 : ℝ)..1, (x ^ α * deriv u x - G x) * deriv v x =
        (∫ x in (0 : ℝ)..1, x ^ α * deriv u x * deriv v x) -
          ∫ x in (0 : ℝ)..1, G x * deriv v x := by
      rw [← intervalIntegral.integral_sub hint1 hint2]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    linarith
  have hG_rpow_lp : MemLp (fun t : ℝ ↦ t ^ (-(α / 2)) * G t) 2 unitMeasure := by
    obtain ⟨M, hM⟩ := hG_ac.exists_bound
    refine ((memLp_rpow_neg_half hα).const_mul (max M 0)).mono'
      (((memLp_rpow_neg_half hα).aestronglyMeasurable).mul
        ((hG_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
    have hMt : ‖G t‖ ≤ max M 0 :=
      (hM t (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self ht)).trans (le_max_left _ _)
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    calc t ^ (-(α / 2)) * ‖G t‖ ≤ t ^ (-(α / 2)) * max M 0 :=
          mul_le_mul_of_nonneg_left hMt (Real.rpow_nonneg ht.1.le _)
      _ = max M 0 * t ^ (-(α / 2)) := mul_comm _ _
  let ψ : ℝ → ℝ := fun t ↦ t ^ (α / 2) * deriv u t - t ^ (-(α / 2)) * G t
  have hψ_lp : MemLp ψ 2 unitMeasure := hu_mem.2.2.1.sub hG_rpow_lp
  let htest : ℝ → ℝ := fun t ↦ t ^ (-(α / 2)) * ψ t
  have htest_int : IntervalIntegrable htest volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    exact (memLp_rpow_neg_half hα).integrable_mul hψ_lp
  let vtest : ℝ → ℝ := fun x ↦ ∫ t in (1 : ℝ)..x, htest t
  have hv_ac : AbsolutelyContinuousOnInterval vtest 0 1 :=
    htest_int.absolutelyContinuousOnInterval_intervalIntegral
      (by rw [uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩)
  have hv_deriv : deriv vtest =ᵐ[unitMeasure] htest := by
    change ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), deriv vtest x = htest x
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [htest_int.ae_hasDerivAt_integral] with x hdx hx
    have hx' : x ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hx
    have h1' : (1 : ℝ) ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact ⟨zero_le_one, le_rfl⟩
    exact (hdx hx' 1 h1').deriv
  have hv_mem : MemH1Alpha α vtest := by
    refine ⟨memLp_two_of_continuousOn_Icc (continuousOn_Icc_of_ac hv_ac), hv_ac,
      hψ_lp.ae_eq ?_, intervalIntegral.integral_same⟩
    filter_upwards [hv_deriv, ae_restrict_mem measurableSet_Ioo] with x hdx hx
    rw [hdx]; dsimp only [htest]
    rw [← mul_assoc, mul_comm (x ^ (α / 2)), rpow_mul_rpow_neg_half hx.1, one_mul]
  have hzero_sq : ∫ x in Ioo (0 : ℝ) 1, ψ x ^ 2 = 0 := by
    have h := horth vtest hv_mem
    rw [intervalIntegral_zero_one_eq_Ioo] at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards [hv_deriv, ae_restrict_mem measurableSet_Ioo] with x hdx hx
    rw [hdx]; dsimp only [htest, ψ]
    have hr3 : x ^ (-(α / 2)) * x ^ (-(α / 2)) = x ^ (-α) := by
      rw [← Real.rpow_add hx.1]; congr 1; ring
    have htest_eq : x ^ (-(α / 2)) * (x ^ (α / 2) * deriv u x - x ^ (-(α / 2)) * G x) =
        deriv u x - x ^ (-α) * G x := by
      rw [mul_sub, ← mul_assoc, rpow_mul_rpow_neg_half hx.1, one_mul, ← mul_assoc, hr3]
    rw [htest_eq]
    calc (x ^ (α / 2) * deriv u x - x ^ (-(α / 2)) * G x) ^ 2
        = (x ^ (α / 2) * x ^ (α / 2)) * deriv u x ^ 2 -
            2 * (x ^ (α / 2) * x ^ (-(α / 2))) * deriv u x * G x +
            (x ^ (-(α / 2)) * x ^ (-(α / 2))) * G x ^ 2 := by ring
      _ = x ^ α * deriv u x ^ 2 - (1 + 1) * deriv u x * G x + x ^ (-α) * G x ^ 2 := by
          rw [rpow_half_mul_half hx.1, hr3, mul_comm (x ^ (α / 2)),
            rpow_mul_rpow_neg_half hx.1]; ring
      _ = x ^ α * deriv u x ^ 2 - (x ^ α * x ^ (-α)) * deriv u x * G x -
            deriv u x * G x + x ^ (-α) * G x ^ 2 := by
          rw [rpow_alpha_mul_neg hx.1]; ring
      _ = (x ^ α * deriv u x - G x) * (deriv u x - x ^ (-α) * G x) := by ring
  have hu_deriv_ae : deriv u =ᵐ[unitMeasure] fun x ↦ x ^ (-α) * G x := by
    have hsq_zero : (fun x ↦ ψ x ^ 2) =ᵐ[unitMeasure] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hψ_lp.integrable_sq).mp hzero_sq
    filter_upwards [hsq_zero, ae_restrict_mem measurableSet_Ioo] with x hx hx_mem
    have h1 : x ^ (α / 2) * deriv u x = x ^ (-(α / 2)) * G x :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    calc deriv u x = x ^ (-(α / 2)) * (x ^ (α / 2) * deriv u x) := by
          rw [← mul_assoc, rpow_mul_rpow_neg_half hx_mem.1, one_mul]
      _ = (x ^ (-(α / 2)) * x ^ (-(α / 2))) * G x := by rw [h1]; ring
      _ = x ^ (-α) * G x := by rw [← Real.rpow_add hx_mem.1]; congr 2; ring
  have hG_eq : ∀ x ∈ Ioo (0 : ℝ) 1, G x = x ^ α * deriv u x := fun x hx ↦ by
    rw [(hasDerivAt_of_ac_ae_rpow_mul hu_mem.2.1 hG_cont hu_deriv_ae hx).deriv,
      ← mul_assoc, rpow_alpha_mul_neg hx.1, one_mul]
  have hu_dom : MemDegenerateRobinDomain α β₀ β₁ u := by
    refine ⟨⟨hu_mem, G, hG_ac, hG_eq, huf_lp.ae_eq hG_deriv.symm⟩, ?_⟩
    rw [robinBoundaryFlux_eq_of_eqOn hG_cont hG_eq, hG0]; field_simp [hβ₁]; ring
  let v : (degenerateRobinPMap α β₀ β₁ hα).domain :=
    ⟨(WithLp.ofLp p.1).1, ⟨u, hu_dom, hrep_ae1 p⟩⟩
  refine ⟨v, ?_⟩
  dsimp only
  rw [one_smul]
  apply Lp.ext
  have hrep_v : EqOn (canonRep hα v) u (Icc 0 1) :=
    canonRep_eq_of_ae_eq hα v (hrep_cont p) (hrep_ae1 p)
  have hflux_v : EqOn (canonFlux hα v) G (Icc 0 1) := by
    refine eqOn_Icc_of_ae_eq_Ioo (canonFlux_continuousOn hα v) hG_cont ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
    rw [canonFlux_eq hα v x hx, hG_eq x hx]
    have hev : canonRep hα v =ᶠ[𝓝 x] u := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hrep_v (Ioo_subset_Icc_self hy)
    rw [hev.deriv_eq]
  have hAv_ae : ((degenerateRobinPMap α β₀ β₁ hα v : L2Unit) : ℝ → ℝ) =ᵐ[unitMeasure]
      fun x ↦ u x - (f : ℝ → ℝ) x := by
    refine ((MemLp.coeFn_toLp (canonFlux_deriv_memLp hα v)).trans ?_).trans hG_deriv
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
    have hev : canonFlux hα v =ᶠ[𝓝 x] G := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hflux_v (Ioo_subset_Icc_self hy)
    exact hev.deriv_eq
  filter_upwards [Lp.coeFn_sub (v : L2Unit) (degenerateRobinPMap α β₀ β₁ hα v),
    hrep_ae1 p, hAv_ae] with x hsub hvx hAv
  rw [hsub, Pi.sub_apply]
  change ((WithLp.ofLp p.1).1 : ℝ → ℝ) x - _ = _
  rw [hvx, hAv]; ring

/-- The degenerate Robin operator is m-dissipative under $\beta_0 \beta_1 \ge 0$ and
$\beta_1 \ne 0$. -/
theorem degenerateRobinPMap_isMDissipative {α β₀ β₁ : ℝ}
    (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) :
    TauCeti.Semigroups.IsMDissipative (degenerateRobinPMap α β₀ β₁ hα) :=
  (degenerateRobinPMap_isDissipative hα hβ hβ₁).isMDissipative zero_lt_one
    (degenerateRobinPMap_one_sub_surjective hα hβ hβ₁)

/-- Self-adjointness of the degenerate Robin operator:
`(degenerateRobinPMap α β₀ β₁ hα).adjoint = degenerateRobinPMap α β₀ β₁ hα`. -/
theorem degenerateRobinPMap_adjoint_eq {α β₀ β₁ : ℝ}
    (hα : IsDegeneracyRate α) (hβ : 0 ≤ β₀ * β₁) (hβ₁ : β₁ ≠ 0) :
    (degenerateRobinPMap α β₀ β₁ hα).adjoint = degenerateRobinPMap α β₀ β₁ hα := by
  set A := degenerateRobinPMap α β₀ β₁ hα
  have hdense : Dense (A.domain : Set L2Unit) := degenerateRobinPMap_dense hα
  have hsym : A.IsFormalAdjoint A := fun u v ↦ degenerateRobinPMap_inner_eq hα hβ₁ u v
  have hle : A ≤ A.adjoint := hsym.le_adjoint hdense
  have hsurj := degenerateRobinPMap_one_sub_surjective hα hβ hβ₁
  have hdom_eq : A.adjoint.domain = A.domain := by
    refine le_antisymm ?_ hle.1
    intro y hy
    let y' : A.adjoint.domain := ⟨y, hy⟩
    obtain ⟨x, hx⟩ := hsurj (y - A.adjoint y')
    dsimp only at hx
    rw [one_smul] at hx
    have horth : ∀ w : A.domain,
        ⟪(x : L2Unit) - y, (1 : ℝ) • (w : L2Unit) - A w⟫_ℝ = 0 := fun w ↦ by
      rw [one_smul, inner_sub_right, inner_sub_left, inner_sub_left,
        (degenerateRobinPMap_inner_eq hα hβ₁ x w).symm,
        (LinearPMap.adjoint_isFormalAdjoint hdense y' w).symm]
      have h3 : ⟪(x : L2Unit) - A x, (w : L2Unit)⟫_ℝ = ⟪y - A.adjoint y', (w : L2Unit)⟫_ℝ := by
        rw [hx]
      rw [inner_sub_left, inner_sub_left] at h3
      linarith
    obtain ⟨w, hw⟩ := hsurj ((x : L2Unit) - y)
    dsimp only at hw
    have hnorm := horth w
    rw [hw, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hnorm
    rw [← hnorm]; exact x.2
  exact LinearPMap.ext hdom_eq fun x hx_adj hx_A ↦
    (hle.2 (x := ⟨x, hx_A⟩) (y := ⟨x, hx_adj⟩) rfl).symm

end Papers.arxiv_2505_03663
