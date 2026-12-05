module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Cass, Francesco Piatti, Jeffrey Pei,
   "Numerical Schemes for Signature Kernels", arXiv:2502.08470,
   https://arxiv.org/abs/2502.08470v1, DOI: https://doi.org/10.1137/25m1740681. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2502_08470.RiemannKernel

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Riemann–Bessel Integral Solution and Uniqueness for the Linear Goursat PDE

This module defines the Riemann integral solution `goursatRiemannSol` for the constant-coefficient
linear Goursat PDE $\partial_t \partial_s k = C k$ on a closed rectangle $[a, b] \times [c, d]$
with $C^1$ boundary data $k(s, c) = \sigma(s)$ and $k(a, t) = \tau(t)$ ($\sigma(a) = \tau(c)$),
and establishes its boundary values, integration-by-parts form, continuity, classical PDE
satisfaction, Volterra integral characterization, and uniqueness, under standard Lean axioms.

## Main declarations

* `goursatRiemannSol`, `goursatRiemannSol_def`, `goursatRiemannSol_symm`: Riemann integral
  solution formula and coordinate-swap symmetry.
* `goursatRiemannSol_eq_besselI`: modified Bessel $I_0$ representation when $C \ge 0$, $a \le s$,
  and $c \le t$.
* `goursatRiemannSol_bottom`, `goursatRiemannSol_left`: boundary values on the bottom and left
  edges of $[a, b] \times [c, d]$.
* `goursatRiemannSol_ibp`, `continuousOn_goursatRiemannSol`: integration-by-parts identity and
  joint continuity on $[a, b] \times [c, d]$.
* `goursatRiemannSol_pde`, `goursatRiemannSol_integral_eq`,
  `goursat_eq_riemannSol_of_integral_eq`, `goursat_bessel_solution`: classical PDE satisfaction,
  Volterra integral equation, and uniqueness of classical solutions.

## Source correspondence

Formalizes Section 3.1 (Theorem 3.1) and
the integration-by-parts step of Appendix A.1 from *Numerical Schemes for Signature Kernels*
(`arXiv:2502.08470`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_08470

open Filter MeasureTheory Set Topology
open scoped ContDiff Interval Nat

/-- Exact Riemann integral solution formula for the Goursat problem $\partial_s \partial_t k = C k$
with boundary data $k(s, c) = \sigma(s)$ and $k(a, t) = \tau(t)$. -/
noncomputable def goursatRiemannSol (C a c : ℝ) (σ τ : ℝ → ℝ) (s t : ℝ) : ℝ :=
  σ a * riemannKernel C (s - a) (t - c) +
    (∫ r in a..s, deriv σ r * riemannKernel C (s - r) (t - c)) +
    (∫ r in c..t, deriv τ r * riemannKernel C (s - a) (t - r))

/-- Definitional unfolding of `goursatRiemannSol`. -/
theorem goursatRiemannSol_def (C a c : ℝ) (σ τ : ℝ → ℝ) (s t : ℝ) :
    goursatRiemannSol C a c σ τ s t =
      σ a * riemannKernel C (s - a) (t - c) +
        (∫ r in a..s, deriv σ r * riemannKernel C (s - r) (t - c)) +
        (∫ r in c..t, deriv τ r * riemannKernel C (s - a) (t - r)) := by
  rw [goursatRiemannSol]

/-- Coordinate-swap symmetry of `goursatRiemannSol` when the corner values match. -/
theorem goursatRiemannSol_symm {C a c : ℝ} {σ τ : ℝ → ℝ} (hmatch : σ a = τ c) (s t : ℝ) :
    goursatRiemannSol C c a τ σ t s = goursatRiemannSol C a c σ τ s t := by
  rw [goursatRiemannSol_def, goursatRiemannSol_def, ← hmatch,
    riemannKernel_symm C (t - c) (s - a)]
  have h1 : (∫ r in c..t, deriv τ r * riemannKernel C (t - r) (s - a)) =
      ∫ r in c..t, deriv τ r * riemannKernel C (s - a) (t - r) :=
    intervalIntegral.integral_congr fun r _ ↦ by rw [riemannKernel_symm]
  have h2 : (∫ r in a..s, deriv σ r * riemannKernel C (t - c) (s - r)) =
      ∫ r in a..s, deriv σ r * riemannKernel C (s - r) (t - c) :=
    intervalIntegral.integral_congr fun r _ ↦ by rw [riemannKernel_symm]
  rw [h1, h2]
  ring

/-- Modified Bessel representation of `goursatRiemannSol` when $C \ge 0$, $a \le s$, and
$c \le t$. -/
theorem goursatRiemannSol_eq_besselI {C a c s t : ℝ} (hC : 0 ≤ C) (hs : a ≤ s) (ht : c ≤ t)
    (σ τ : ℝ → ℝ) :
    goursatRiemannSol C a c σ τ s t =
      σ a * Real.besselI 0 (2 * Real.sqrt (C * (s - a) * (t - c))) +
        (∫ r in a..s, deriv σ r * Real.besselI 0 (2 * Real.sqrt (C * (s - r) * (t - c)))) +
        (∫ r in c..t, deriv τ r * Real.besselI 0 (2 * Real.sqrt (C * (s - a) * (t - r)))) := by
  rw [goursatRiemannSol_def]
  have h0 : 0 ≤ C * (s - a) * (t - c) := by positivity
  rw [riemannKernel_eq_besselI_of_nonneg h0]
  congr 1
  · congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hs] at hr
    have h1 : 0 ≤ C * (s - r) * (t - c) :=
      mul_nonneg (mul_nonneg hC (sub_nonneg.mpr hr.2)) (sub_nonneg.mpr ht)
    rw [riemannKernel_eq_besselI_of_nonneg h1]
  · refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le ht] at hr
    have h2 : 0 ≤ C * (s - a) * (t - r) :=
      mul_nonneg (mul_nonneg hC (sub_nonneg.mpr hs)) (sub_nonneg.mpr hr.2)
    rw [riemannKernel_eq_besselI_of_nonneg h2]

private lemma integral_congr_Ioo {f g : ℝ → ℝ} {a s : ℝ} (has : a ≤ s)
    (h : ∀ r ∈ Ioo a s, f r = g r) :
    (∫ r in a..s, f r) = ∫ r in a..s, g r := by
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ r ∂volume, r ∉ ({a, s} : Set ℝ) := by
    have h0 : volume ({a, s} : Set ℝ) = 0 := (Set.toFinite ({a, s} : Set ℝ)).measure_zero volume
    simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using h0
  filter_upwards [hae] with r hr hmem
  rw [uIoc_of_le has] at hmem
  exact h r ⟨hmem.1, lt_of_le_of_ne hmem.2 fun hEq ↦ hr (by simp [hEq])⟩

private lemma continuousOn_fst_mul {f : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {s t : Set ℝ}
    (hf : ContinuousOn f s) (hg : Continuous g) :
    ContinuousOn (Function.uncurry fun r u ↦ f r * g (r, u)) (s ×ˢ t) := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1) (s ×ˢ t) :=
    hf.comp continuousOn_fst fun p hp ↦ hp.1
  exact h1.mul hg.continuousOn

private lemma integral_deriv_eq_sub_of_contDiffOn {f : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Icc a b) :
    (∫ r in a..x, deriv f r) = f x - f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hxa : x = a := le_antisymm hx.2 hx.1
    subst hxa
    simp
  · have hsub : uIcc a x ⊆ Icc a b := by
      rw [uIcc_of_le hx.1]
      exact Icc_subset_Icc le_rfl hx.2
    have hcont : ContinuousOn (derivWithin f (Icc a b)) (uIcc a x) :=
      (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl).mono hsub
    have hftc : (∫ r in a..x, derivWithin f (Icc a b) r) = f x - f a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (hf.continuousOn.mono (by rw [← uIcc_of_le hx.1]; exact hsub)) ?_
        hcont.intervalIntegrable
      intro r hr
      have hr' : r ∈ Ioo a b := ⟨hr.1, lt_of_lt_of_le hr.2 hx.2⟩
      have hdw := (hf.differentiableOn one_ne_zero r (Ioo_subset_Icc_self hr')).hasDerivWithinAt
      exact hdw.hasDerivAt (Icc_mem_nhds hr'.1 hr'.2)
    rw [← hftc]
    refine integral_congr_Ioo hx.1 fun r hrx ↦ ?_
    have hr' : r ∈ Ioo a b := ⟨hrx.1, lt_of_lt_of_le hrx.2 hx.2⟩
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds hr'.1 hr'.2)).symm

private lemma integral_deriv_mul_eq_derivWithin {f g : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Icc a b) :
    (∫ r in a..x, deriv f r * g r) = ∫ r in a..x, derivWithin f (Icc a b) r * g r := by
  refine integral_congr_Ioo hx.1 fun r hrx ↦ ?_
  have hr' : r ∈ Ioo a b := ⟨hrx.1, lt_of_lt_of_le hrx.2 hx.2⟩
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr'.1 hr'.2)]

/-- Bottom boundary condition $k(s, c) = \sigma(s)$ for `goursatRiemannSol`. -/
theorem goursatRiemannSol_bottom {C a b c s : ℝ} (hab : a ≤ b)
    {σ τ : ℝ → ℝ} (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hs : s ∈ Icc a b) :
    goursatRiemannSol C a c σ τ s c = σ s := by
  rw [goursatRiemannSol_def, sub_self, riemannKernel_zero_right, mul_one,
    intervalIntegral.integral_same, add_zero]
  have hcongr : (∫ r in a..s, deriv σ r * riemannKernel C (s - r) 0) = ∫ r in a..s, deriv σ r := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [riemannKernel_zero_right, mul_one]
  rw [hcongr, integral_deriv_eq_sub_of_contDiffOn hab hσ hs]
  ring

/-- Left boundary condition $k(a, t) = \tau(t)$ for `goursatRiemannSol`. -/
theorem goursatRiemannSol_left {C a c d t : ℝ} (hcd : c ≤ d)
    {σ τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 1 τ (Icc c d)) (hmatch : σ a = τ c) (ht : t ∈ Icc c d) :
    goursatRiemannSol C a c σ τ a t = τ t := by
  rw [← goursatRiemannSol_symm hmatch]
  exact goursatRiemannSol_bottom hcd hτ ht

private lemma integral_deriv_mul_riemannKernel_ibp {C a b s w : ℝ} (hab : a ≤ b)
    {σ : ℝ → ℝ} (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hs : s ∈ Icc a b) :
    (∫ r in a..s, deriv σ r * riemannKernel C (s - r) w) =
      σ s - σ a * riemannKernel C (s - a) w +
        C * w * ∫ r in a..s, σ r * riemannKernelDeriv C (s - r) w := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hsa : s = a := le_antisymm hs.2 hs.1
    rw [hsa]
    simp
  · rw [integral_deriv_mul_eq_derivWithin hs]
    have hsub : uIcc a s ⊆ Icc a b := by
      rw [uIcc_of_le hs.1]
      exact Icc_subset_Icc le_rfl hs.2
    have hu : ∀ r ∈ Ioo (min a s) (max a s), HasDerivAt σ (derivWithin σ (Icc a b) r) r := by
      intro r hr
      rw [min_eq_left hs.1, max_eq_right hs.1] at hr
      have hr' : r ∈ Ioo a b := ⟨hr.1, lt_of_lt_of_le hr.2 hs.2⟩
      exact (hσ.differentiableOn one_ne_zero r
        (Ioo_subset_Icc_self hr')).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hr'.1 hr'.2)
    have hv : ∀ r ∈ Ioo (min a s) (max a s),
        HasDerivAt (fun x ↦ riemannKernel C (s - x) w)
          (-(C * w * riemannKernelDeriv C (s - r) w)) r := by
      intro r _
      have h1 := hasDerivAt_riemannKernel_fst C (s - r) w
      have h2 : HasDerivAt (fun x ↦ s - x) (-1) r := (hasDerivAt_id r).const_sub s
      exact (h1.comp r h2).congr_deriv (by ring)
    have hu' : ContinuousOn (derivWithin σ (Icc a b)) (uIcc a s) :=
      (hσ.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl).mono hsub
    have hv_cont : Continuous (fun x ↦ riemannKernel C (s - x) w) :=
      (contDiff_riemannKernel C).continuous.comp
        ((continuous_const.sub continuous_id).prodMk continuous_const)
    have hv'_cont : Continuous (fun x ↦ -(C * w * riemannKernelDeriv C (s - x) w)) :=
      (continuous_const.mul ((contDiff_riemannKernelDeriv C).continuous.comp
        ((continuous_const.sub continuous_id).prodMk continuous_const))).neg
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (hσ.continuousOn.mono hsub) hv_cont.continuousOn hu hv
      hu'.intervalIntegrable (hv'_cont.intervalIntegrable _ _)
    have hcomm : (∫ r in a..s, derivWithin σ (Icc a b) r * riemannKernel C (s - r) w) =
        (σ s * riemannKernel C (s - s) w - σ a * riemannKernel C (s - a) w) -
          ∫ r in a..s, σ r * (-(C * w * riemannKernelDeriv C (s - r) w)) := by
      linarith [hibp]
    rw [hcomm, sub_self, riemannKernel_zero_left, mul_one]
    have hneg : (∫ r in a..s, σ r * (-(C * w * riemannKernelDeriv C (s - r) w))) =
        -(C * w * ∫ r in a..s, σ r * riemannKernelDeriv C (s - r) w) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
    rw [hneg]
    ring

/-- Integration-by-parts identity for `goursatRiemannSol`, valid for every $C \in \mathbb{R}$. -/
theorem goursatRiemannSol_ibp {C a b c d s t : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {σ τ : ℝ → ℝ} (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hτ : ContDiffOn ℝ 1 τ (Icc c d))
    (hmatch : σ a = τ c) (hs : s ∈ Icc a b) (ht : t ∈ Icc c d) :
    goursatRiemannSol C a c σ τ s t =
      -σ a * riemannKernel C (s - a) (t - c) + σ s + τ t +
        C * (t - c) * (∫ r in a..s, σ r * riemannKernelDeriv C (s - r) (t - c)) +
        C * (s - a) * (∫ r in c..t, τ r * riemannKernelDeriv C (s - a) (t - r)) := by
  have hibp_s := integral_deriv_mul_riemannKernel_ibp (C := C) (w := t - c) hab hσ hs
  have hibp_t : (∫ r in c..t, deriv τ r * riemannKernel C (s - a) (t - r)) =
      τ t - τ c * riemannKernel C (s - a) (t - c) +
        C * (s - a) * ∫ r in c..t, τ r * riemannKernelDeriv C (s - a) (t - r) := by
    have h1 : (∫ r in c..t, deriv τ r * riemannKernel C (s - a) (t - r)) =
        ∫ r in c..t, deriv τ r * riemannKernel C (t - r) (s - a) :=
      intervalIntegral.integral_congr fun r _ ↦ by rw [riemannKernel_symm]
    have h2 : (∫ r in c..t, τ r * riemannKernelDeriv C (t - r) (s - a)) =
        ∫ r in c..t, τ r * riemannKernelDeriv C (s - a) (t - r) :=
      intervalIntegral.integral_congr fun r _ ↦ by rw [riemannKernelDeriv_symm]
    rw [h1, integral_deriv_mul_riemannKernel_ibp (C := C) (w := s - a) hcd hτ ht,
      riemannKernel_symm, h2]
  rw [goursatRiemannSol_def, hibp_s, hibp_t, ← hmatch]
  ring

private lemma continuousOn_integral_box_upper {a b c d : ℝ} (hab : a ≤ b)
    {F : ℝ × (ℝ × ℝ) → ℝ}
    (hF : ContinuousOn F (Icc a b ×ˢ (Icc a b ×ˢ Icc c d))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ r in a..p.1, F (r, p)) (Icc a b ×ˢ Icc c d) := by
  have hcomp : IsCompact (Icc a b ×ˢ (Icc a b ×ˢ Icc c d)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have huc := hcomp.uniformContinuousOn_of_continuous hF
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ q ∈ Icc a b ×ˢ (Icc a b ×ˢ Icc c d), |F q| ≤ M := by
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF
    exact ⟨max M 0, le_max_right _ _, fun q hq ↦ (hM q hq).trans (le_max_left _ _)⟩
  obtain ⟨M, hM0, hM⟩ := hbdd
  rw [Metric.continuousOn_iff]
  intro p₀ hp₀ ε hε
  have hε2 : 0 < ε / (2 * (b - a + 1)) := by
    have : 0 < b - a + 1 := by linarith
    positivity
  obtain ⟨δ₁, hδ₁, hucδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (b - a + 1))) hε2
  set δ := min δ₁ (ε / (2 * (M + 1)))
  have hδ : 0 < δ := lt_min hδ₁ (by positivity)
  refine ⟨δ, hδ, fun p hp hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hsplit : (∫ r in a..p.1, F (r, p)) - (∫ r in a..p₀.1, F (r, p₀)) =
      (∫ r in a..p₀.1, (F (r, p) - F (r, p₀))) + (∫ r in p₀.1..p.1, F (r, p)) := by
    have hint1 : IntervalIntegrable (fun r ↦ F (r, p)) volume a p₀.1 := by
      refine (hF.comp (continuousOn_id.prodMk continuousOn_const) fun r hr ↦ ?_).intervalIntegrable
      rw [uIcc_of_le hp₀.1.1] at hr
      exact ⟨⟨hr.1, hr.2.trans hp₀.1.2⟩, hp⟩
    have hint2 : IntervalIntegrable (fun r ↦ F (r, p)) volume p₀.1 p.1 := by
      refine (hF.comp (continuousOn_id.prodMk continuousOn_const) fun r hr ↦ ?_).intervalIntegrable
      exact ⟨Icc_subset_Icc (le_min hp₀.1.1 hp.1.1) (max_le hp₀.1.2 hp.1.2) hr, hp⟩
    have hint3 : IntervalIntegrable (fun r ↦ F (r, p₀)) volume a p₀.1 := by
      refine (hF.comp (continuousOn_id.prodMk continuousOn_const) fun r hr ↦ ?_).intervalIntegrable
      rw [uIcc_of_le hp₀.1.1] at hr
      exact ⟨⟨hr.1, hr.2.trans hp₀.1.2⟩, hp₀⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
      intervalIntegral.integral_sub hint1 hint3]
    ring
  rw [hsplit]
  have h1 : |∫ r in a..p₀.1, (F (r, p) - F (r, p₀))| ≤ (ε / (2 * (b - a + 1))) * |p₀.1 - a| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun r ↦ F (r, p) - F (r, p₀)) fun r hr ↦ by
        rw [uIoc_of_le hp₀.1.1] at hr
        have hrI : r ∈ Icc a b := ⟨hr.1.le, hr.2.trans hp₀.1.2⟩
        have hdist' : dist (r, p) (r, p₀) < δ₁ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
          exact hdist.trans_le (min_le_left _ _)
        simpa [Real.norm_eq_abs, Real.dist_eq] using
          (hucδ (r, p) ⟨hrI, hp⟩ (r, p₀) ⟨hrI, hp₀⟩ hdist').le
  have h2 : |∫ r in p₀.1..p.1, F (r, p)| ≤ M * |p.1 - p₀.1| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun r ↦ F (r, p)) fun r hr ↦ by
        have hrI : r ∈ Icc a b :=
          Icc_subset_Icc (le_min hp₀.1.1 hp.1.1) (max_le hp₀.1.2 hp.1.2) (Ioc_subset_Icc_self hr)
        simpa [Real.norm_eq_abs] using hM (r, p) ⟨hrI, hp⟩
  have hle1 : (ε / (2 * (b - a + 1))) * |p₀.1 - a| < ε / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hp₀.1.1)]
    have hba : p₀.1 - a < b - a + 1 := by linarith [hp₀.1.2]
    have hpos : 0 < b - a + 1 := by linarith
    calc (ε / (2 * (b - a + 1))) * (p₀.1 - a)
        < (ε / (2 * (b - a + 1))) * (b - a + 1) := by gcongr
      _ = ε / 2 := by field_simp [hpos.ne']
  have hle2 : M * |p.1 - p₀.1| < ε / 2 := by
    have hp1 : |p.1 - p₀.1| < ε / (2 * (M + 1)) := by
      calc |p.1 - p₀.1| = dist p.1 p₀.1 := (Real.dist_eq _ _).symm
        _ ≤ dist p p₀ := by rw [Prod.dist_eq]; exact le_max_left _ _
        _ < δ := hdist
        _ ≤ ε / (2 * (M + 1)) := min_le_right _ _
    have hM1 : 0 < M + 1 := by linarith
    calc M * |p.1 - p₀.1| ≤ (M + 1) * |p.1 - p₀.1| := by nlinarith [abs_nonneg (p.1 - p₀.1)]
      _ < (M + 1) * (ε / (2 * (M + 1))) := by gcongr
      _ = ε / 2 := by field_simp [hM1.ne']
  calc |(∫ r in a..p₀.1, (F (r, p) - F (r, p₀))) + ∫ r in p₀.1..p.1, F (r, p)|
      ≤ |∫ r in a..p₀.1, (F (r, p) - F (r, p₀))| + |∫ r in p₀.1..p.1, F (r, p)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- Continuity of `goursatRiemannSol` on the closed rectangle $[a, b] \times [c, d]$. -/
theorem continuousOn_goursatRiemannSol {C a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {σ τ : ℝ → ℝ} (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hτ : ContDiffOn ℝ 1 τ (Icc c d))
    (hmatch : σ a = τ c) :
    ContinuousOn (Function.uncurry (goursatRiemannSol C a c σ τ)) (Icc a b ×ˢ Icc c d) := by
  have heq : EqOn (Function.uncurry (goursatRiemannSol C a c σ τ))
      (fun p : ℝ × ℝ ↦
        -σ a * riemannKernel C (p.1 - a) (p.2 - c) + σ p.1 + τ p.2 +
          C * (p.2 - c) * (∫ r in a..p.1, σ r * riemannKernelDeriv C (p.1 - r) (p.2 - c)) +
          C * (p.1 - a) * (∫ r in c..p.2, τ r * riemannKernelDeriv C (p.1 - a) (p.2 - r)))
      (Icc a b ×ˢ Icc c d) :=
    fun p hp ↦ goursatRiemannSol_ibp hab hcd hσ hτ hmatch hp.1 hp.2
  refine ContinuousOn.congr ?_ heq
  have hR : Continuous (fun p : ℝ × ℝ ↦ riemannKernel C (p.1 - a) (p.2 - c)) :=
    (contDiff_riemannKernel C).continuous.comp
      ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const))
  have hσp : ContinuousOn (fun p : ℝ × ℝ ↦ σ p.1) (Icc a b ×ˢ Icc c d) :=
    hσ.continuousOn.comp continuousOn_fst fun p hp ↦ hp.1
  have hτp : ContinuousOn (fun p : ℝ × ℝ ↦ τ p.2) (Icc a b ×ˢ Icc c d) :=
    hτ.continuousOn.comp continuousOn_snd fun p hp ↦ hp.2
  have hI1 : ContinuousOn
      (fun p : ℝ × ℝ ↦ ∫ r in a..p.1, σ r * riemannKernelDeriv C (p.1 - r) (p.2 - c))
      (Icc a b ×ˢ Icc c d) := by
    refine continuousOn_integral_box_upper (F := fun q : ℝ × (ℝ × ℝ) ↦
      σ q.1 * riemannKernelDeriv C (q.2.1 - q.1) (q.2.2 - c)) hab ?_
    have h1 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ σ q.1) (Icc a b ×ˢ (Icc a b ×ˢ Icc c d)) :=
      hσ.continuousOn.comp continuousOn_fst fun q hq ↦ hq.1
    have h2 : Continuous (fun q : ℝ × (ℝ × ℝ) ↦
        riemannKernelDeriv C (q.2.1 - q.1) (q.2.2 - c)) :=
      (contDiff_riemannKernelDeriv C).continuous.comp
        (((continuous_fst.comp continuous_snd).sub continuous_fst).prodMk
          ((continuous_snd.comp continuous_snd).sub continuous_const))
    exact h1.mul h2.continuousOn
  have hI2 : ContinuousOn
      (fun p : ℝ × ℝ ↦ ∫ r in c..p.2, τ r * riemannKernelDeriv C (p.1 - a) (p.2 - r))
      (Icc a b ×ˢ Icc c d) := by
    have hswap : ContinuousOn
        (fun p : ℝ × ℝ ↦ ∫ r in c..p.1, τ r * riemannKernelDeriv C (p.2 - a) (p.1 - r))
        (Icc c d ×ˢ Icc a b) := by
      refine continuousOn_integral_box_upper (F := fun q : ℝ × (ℝ × ℝ) ↦
        τ q.1 * riemannKernelDeriv C (q.2.2 - a) (q.2.1 - q.1)) hcd ?_
      have h1 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ τ q.1) (Icc c d ×ˢ (Icc c d ×ˢ Icc a b)) :=
        hτ.continuousOn.comp continuousOn_fst fun q hq ↦ hq.1
      have h2 : Continuous (fun q : ℝ × (ℝ × ℝ) ↦
          riemannKernelDeriv C (q.2.2 - a) (q.2.1 - q.1)) :=
        (contDiff_riemannKernelDeriv C).continuous.comp
          (((continuous_snd.comp continuous_snd).sub continuous_const).prodMk
            ((continuous_fst.comp continuous_snd).sub continuous_fst))
      exact h1.mul h2.continuousOn
    exact hswap.comp (continuousOn_snd.prodMk continuousOn_fst) fun p hp ↦ ⟨hp.2, hp.1⟩
  exact (((((continuousOn_const.mul hR.continuousOn).add hσp).add hτp).add
    ((continuousOn_const.mul (continuousOn_snd.sub continuousOn_const)).mul hI1)).add
    ((continuousOn_const.mul (continuousOn_fst.sub continuousOn_const)).mul hI2))

private lemma hasDerivAt_goursatRiemannSol_fst {C a b c d s t : ℝ} (hab : a < b) (hcd : c ≤ d)
    {σ τ : ℝ → ℝ} (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hτ : ContDiffOn ℝ 1 τ (Icc c d))
    (hs : s ∈ Ioo a b) (ht : t ∈ Icc c d) :
    HasDerivAt (fun u ↦ goursatRiemannSol C a c σ τ u t)
      (σ a * (C * (t - c) * riemannKernelDeriv C (s - a) (t - c)) +
        deriv σ s +
        (∫ r in a..s, deriv σ r * (C * (t - c) * riemannKernelDeriv C (s - r) (t - c))) +
        (∫ r in c..t, deriv τ r * (C * (t - r) * riemannKernelDeriv C (s - a) (t - r)))) s := by
  set δ := min (s - a) (b - s) / 2
  have hδ : 0 < δ := by
    have h1 : 0 < s - a := sub_pos.mpr hs.1
    have h2 : 0 < b - s := sub_pos.mpr hs.2
    positivity
  have hterm1 : HasDerivAt (fun u ↦ σ a * riemannKernel C (u - a) (t - c))
      (σ a * (C * (t - c) * riemannKernelDeriv C (s - a) (t - c))) s := by
    have h1 := (hasDerivAt_riemannKernel_fst C (s - a) (t - c)).comp s
      ((hasDerivAt_id s).sub_const a)
    simpa using h1.const_mul (σ a)
  have hσ'c : ContinuousOn (derivWithin σ (Icc a b)) (Icc a b) :=
    hσ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hterm2 : HasDerivAt (fun u ↦ ∫ r in a..u, deriv σ r * riemannKernel C (u - r) (t - c))
      (deriv σ s +
        ∫ r in a..s, deriv σ r * (C * (t - c) * riemannKernelDeriv C (s - r) (t - c))) s := by
    have hev : (fun u ↦ ∫ r in a..u, deriv σ r * riemannKernel C (u - r) (t - c)) =ᶠ[𝓝 s]
        (fun u ↦ ∫ r in a..u, derivWithin σ (Icc a b) r * riemannKernel C (u - r) (t - c)) := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
      exact integral_deriv_mul_eq_derivWithin hu
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hF : ContinuousOn
        (Function.uncurry fun r u ↦ derivWithin σ (Icc a b) r * riemannKernel C (u - r) (t - c))
        (Icc a b ×ˢ Icc (s - δ) (s + δ)) :=
      continuousOn_fst_mul hσ'c ((contDiff_riemannKernel C).continuous.comp
        ((continuous_snd.sub continuous_fst).prodMk continuous_const))
    have hFt : ContinuousOn
        (Function.uncurry fun r u ↦
          derivWithin σ (Icc a b) r * (C * (t - c) * riemannKernelDeriv C (u - r) (t - c)))
        (Icc a b ×ˢ Icc (s - δ) (s + δ)) :=
      continuousOn_fst_mul hσ'c
        (continuous_const.mul ((contDiff_riemannKernelDeriv C).continuous.comp
          ((continuous_snd.sub continuous_fst).prodMk continuous_const)))
    have hderiv : ∀ r ∈ Icc a b, ∀ u ∈ Icc (s - δ) (s + δ),
        HasDerivAt (fun v ↦ derivWithin σ (Icc a b) r * riemannKernel C (v - r) (t - c))
          (derivWithin σ (Icc a b) r *
            (C * (t - c) * riemannKernelDeriv C (u - r) (t - c))) u := by
      intro r _ u _
      have h1 := (hasDerivAt_riemannKernel_fst C (u - r) (t - c)).comp u
        ((hasDerivAt_id u).sub_const r)
      simpa using h1.const_mul (derivWithin σ (Icc a b) r)
    have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn hδ hF hFt hderiv
      ⟨le_rfl, hab.le⟩ (Icc_mem_nhds hs.1 hs.2) (hasDerivAt_id s)
    refine hleib.congr_deriv ?_
    rw [sub_self, riemannKernel_zero_left, mul_one, mul_one,
      derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2),
      ← integral_deriv_mul_eq_derivWithin (Ioo_subset_Icc_self hs)]
  have hterm3 : HasDerivAt (fun u ↦ ∫ r in c..t, deriv τ r * riemannKernel C (u - a) (t - r))
      (∫ r in c..t, deriv τ r * (C * (t - r) * riemannKernelDeriv C (s - a) (t - r))) s := by
    rcases eq_or_lt_of_le hcd with hcd_eq | hcd_lt
    · have htc : t = c := le_antisymm (hcd_eq ▸ ht.2) ht.1
      rw [htc]
      simpa using hasDerivAt_const s (0 : ℝ)
    · have hτ'c : ContinuousOn (derivWithin τ (Icc c d)) (Icc c d) :=
        hτ.continuousOn_derivWithin (uniqueDiffOn_Icc hcd_lt) le_rfl
      have heq : (fun u ↦ ∫ r in c..t, deriv τ r * riemannKernel C (u - a) (t - r)) =
          fun u ↦ ∫ r in c..t, derivWithin τ (Icc c d) r * riemannKernel C (u - a) (t - r) :=
        funext fun u ↦ integral_deriv_mul_eq_derivWithin ht
      rw [heq]
      have hF : ContinuousOn
          (Function.uncurry fun r u ↦
            derivWithin τ (Icc c d) r * riemannKernel C (u - a) (t - r))
          (Icc c d ×ˢ Icc (s - δ) (s + δ)) :=
        continuousOn_fst_mul hτ'c ((contDiff_riemannKernel C).continuous.comp
          ((continuous_snd.sub continuous_const).prodMk (continuous_const.sub continuous_fst)))
      have hFt : ContinuousOn
          (Function.uncurry fun r u ↦
            derivWithin τ (Icc c d) r * (C * (t - r) * riemannKernelDeriv C (u - a) (t - r)))
          (Icc c d ×ˢ Icc (s - δ) (s + δ)) :=
        continuousOn_fst_mul hτ'c
          ((continuous_const.mul (continuous_const.sub continuous_fst)).mul
            ((contDiff_riemannKernelDeriv C).continuous.comp
              ((continuous_snd.sub continuous_const).prodMk
                (continuous_const.sub continuous_fst))))
      have hderiv : ∀ r ∈ Icc c d, ∀ u ∈ Icc (s - δ) (s + δ),
          HasDerivAt (fun v ↦ derivWithin τ (Icc c d) r * riemannKernel C (v - a) (t - r))
            (derivWithin τ (Icc c d) r *
              (C * (t - r) * riemannKernelDeriv C (u - a) (t - r))) u := by
        intro r _ u _
        have h1 := (hasDerivAt_riemannKernel_fst C (u - a) (t - r)).comp u
          ((hasDerivAt_id u).sub_const a)
        simpa using h1.const_mul (derivWithin τ (Icc c d) r)
      have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn hδ hF hFt hderiv
        ⟨le_rfl, hcd_lt.le⟩ (Filter.Eventually.of_forall fun _ ↦ ht) (hasDerivAt_const s t)
      refine hleib.congr_deriv ?_
      rw [mul_zero, zero_add, ← integral_deriv_mul_eq_derivWithin ht]
  have hsum := (hterm1.add hterm2).add hterm3
  have heq_sol : (fun u ↦ goursatRiemannSol C a c σ τ u t) = fun u ↦
      σ a * riemannKernel C (u - a) (t - c) +
        (∫ r in a..u, deriv σ r * riemannKernel C (u - r) (t - c)) +
        (∫ r in c..t, deriv τ r * riemannKernel C (u - a) (t - r)) :=
    funext fun u ↦ goursatRiemannSol_def C a c σ τ u t
  rw [heq_sol]
  refine hsum.congr_deriv ?_
  ring

private lemma hasDerivAt_goursat_fst_snd {C a b c d s t : ℝ} (hab : a < b) (hcd : c < d)
    {σ τ : ℝ → ℝ} (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hτ : ContDiffOn ℝ 1 τ (Icc c d))
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo c d) :
    HasDerivAt (fun v ↦
      σ a * (C * (v - c) * riemannKernelDeriv C (s - a) (v - c)) +
        derivWithin σ (Icc a b) s +
        (∫ u in a..s, derivWithin σ (Icc a b) u *
          (C * (v - c) * riemannKernelDeriv C (s - u) (v - c))) +
        (∫ x in c..v, derivWithin τ (Icc c d) x *
          (C * (v - x) * riemannKernelDeriv C (s - a) (v - x))))
      (C * goursatRiemannSol C a c σ τ s t) t := by
  set δ := min (t - c) (d - t) / 2
  have hδ : 0 < δ := by
    have h1 : 0 < t - c := sub_pos.mpr ht.1
    have h2 : 0 < d - t := sub_pos.mpr ht.2
    positivity
  have hd1 : HasDerivAt (fun v ↦ σ a * (C * (v - c) * riemannKernelDeriv C (s - a) (v - c)))
      (σ a * (C * riemannKernel C (s - a) (t - c))) t := by
    have h1 := (hasDerivAt_riemannKernel_mixed C (s - a) (t - c)).comp t
      ((hasDerivAt_id t).sub_const c)
    simpa using h1.const_mul (σ a)
  have hσ'c : ContinuousOn (derivWithin σ (Icc a b)) (Icc a b) :=
    hσ.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hd3 : HasDerivAt
      (fun v ↦ ∫ u in a..s, derivWithin σ (Icc a b) u *
        (C * (v - c) * riemannKernelDeriv C (s - u) (v - c)))
      (∫ u in a..s, derivWithin σ (Icc a b) u * (C * riemannKernel C (s - u) (t - c))) t := by
    have hF : ContinuousOn
        (Function.uncurry fun u v ↦ derivWithin σ (Icc a b) u *
          (C * (v - c) * riemannKernelDeriv C (s - u) (v - c)))
        (Icc a b ×ˢ Icc (t - δ) (t + δ)) :=
      continuousOn_fst_mul hσ'c
        ((continuous_const.mul (continuous_snd.sub continuous_const)).mul
          ((contDiff_riemannKernelDeriv C).continuous.comp
            ((continuous_const.sub continuous_fst).prodMk
              (continuous_snd.sub continuous_const))))
    have hFt : ContinuousOn
        (Function.uncurry fun u v ↦ derivWithin σ (Icc a b) u *
          (C * riemannKernel C (s - u) (v - c)))
        (Icc a b ×ˢ Icc (t - δ) (t + δ)) :=
      continuousOn_fst_mul hσ'c
        (continuous_const.mul ((contDiff_riemannKernel C).continuous.comp
          ((continuous_const.sub continuous_fst).prodMk (continuous_snd.sub continuous_const))))
    have hderiv : ∀ u ∈ Icc a b, ∀ v ∈ Icc (t - δ) (t + δ),
        HasDerivAt (fun x ↦ derivWithin σ (Icc a b) u *
            (C * (x - c) * riemannKernelDeriv C (s - u) (x - c)))
          (derivWithin σ (Icc a b) u * (C * riemannKernel C (s - u) (v - c))) v := by
      intro u _ v _
      have h1 := (hasDerivAt_riemannKernel_mixed C (s - u) (v - c)).comp v
        ((hasDerivAt_id v).sub_const c)
      simpa using h1.const_mul (derivWithin σ (Icc a b) u)
    have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn hδ hF hFt hderiv
      ⟨le_rfl, hab.le⟩ (Filter.Eventually.of_forall fun _ ↦ Ioo_subset_Icc_self hs)
      (hasDerivAt_const t s)
    simpa using hleib
  have hτ'c : ContinuousOn (derivWithin τ (Icc c d)) (Icc c d) :=
    hτ.continuousOn_derivWithin (uniqueDiffOn_Icc hcd) le_rfl
  have hd4 : HasDerivAt
      (fun v ↦ ∫ x in c..v, derivWithin τ (Icc c d) x *
        (C * (v - x) * riemannKernelDeriv C (s - a) (v - x)))
      (∫ x in c..t, derivWithin τ (Icc c d) x * (C * riemannKernel C (s - a) (t - x))) t := by
    have hF : ContinuousOn
        (Function.uncurry fun x v ↦ derivWithin τ (Icc c d) x *
          (C * (v - x) * riemannKernelDeriv C (s - a) (v - x)))
        (Icc c d ×ˢ Icc (t - δ) (t + δ)) :=
      continuousOn_fst_mul hτ'c
        ((continuous_const.mul (continuous_snd.sub continuous_fst)).mul
          ((contDiff_riemannKernelDeriv C).continuous.comp
            (continuous_const.prodMk (continuous_snd.sub continuous_fst))))
    have hFt : ContinuousOn
        (Function.uncurry fun x v ↦ derivWithin τ (Icc c d) x *
          (C * riemannKernel C (s - a) (v - x)))
        (Icc c d ×ˢ Icc (t - δ) (t + δ)) :=
      continuousOn_fst_mul hτ'c
        (continuous_const.mul ((contDiff_riemannKernel C).continuous.comp
          (continuous_const.prodMk (continuous_snd.sub continuous_fst))))
    have hderiv : ∀ x ∈ Icc c d, ∀ v ∈ Icc (t - δ) (t + δ),
        HasDerivAt (fun y ↦ derivWithin τ (Icc c d) x *
            (C * (y - x) * riemannKernelDeriv C (s - a) (y - x)))
          (derivWithin τ (Icc c d) x * (C * riemannKernel C (s - a) (v - x))) v := by
      intro x _ v _
      have h1 := (hasDerivAt_riemannKernel_mixed C (s - a) (v - x)).comp v
        ((hasDerivAt_id v).sub_const x)
      simpa using h1.const_mul (derivWithin τ (Icc c d) x)
    have hleib := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn hδ hF hFt hderiv
      ⟨le_rfl, hcd.le⟩ (Icc_mem_nhds ht.1 ht.2) (hasDerivAt_id t)
    simpa using hleib
  have htot := ((hd1.add (hasDerivAt_const t (derivWithin σ (Icc a b) s))).add hd3).add hd4
  refine htot.congr_deriv ?_
  rw [← integral_deriv_mul_eq_derivWithin (Ioo_subset_Icc_self hs),
    ← integral_deriv_mul_eq_derivWithin (Ioo_subset_Icc_self ht)]
  have hI1 : (∫ u in a..s, deriv σ u * (C * riemannKernel C (s - u) (t - c))) =
      C * ∫ u in a..s, deriv σ u * riemannKernel C (s - u) (t - c) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ by ring
  have hI2 : (∫ x in c..t, deriv τ x * (C * riemannKernel C (s - a) (t - x))) =
      C * ∫ x in c..t, deriv τ x * riemannKernel C (s - a) (t - x) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hI1, hI2, goursatRiemannSol_def]
  ring

/-- `goursatRiemannSol` satisfies the Goursat PDE $\partial_t \partial_s k = C k$ on the open
rectangle $(a, b) \times (c, d)$. -/
theorem goursatRiemannSol_pde {C a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {σ τ : ℝ → ℝ} (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hτ : ContDiffOn ℝ 1 τ (Icc c d))
    {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo c d) :
    partialSnd (partialFst (Function.uncurry (goursatRiemannSol C a c σ τ))) (s, t) =
      C * goursatRiemannSol C a c σ τ s t := by
  rw [partialSnd_def]
  have hfst_eq : (fun v ↦
      partialFst (Function.uncurry (goursatRiemannSol C a c σ τ)) (s, v)) =ᶠ[𝓝 t]
      fun v ↦
        σ a * (C * (v - c) * riemannKernelDeriv C (s - a) (v - c)) +
          derivWithin σ (Icc a b) s +
          (∫ u in a..s, derivWithin σ (Icc a b) u *
            (C * (v - c) * riemannKernelDeriv C (s - u) (v - c))) +
          (∫ x in c..v, derivWithin τ (Icc c d) x *
            (C * (v - x) * riemannKernelDeriv C (s - a) (v - x))) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with v hv
    rw [partialFst_def]
    dsimp only [Function.uncurry]
    rw [(hasDerivAt_goursatRiemannSol_fst hab hcd.le hσ hτ hs hv).deriv,
      derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2),
      integral_deriv_mul_eq_derivWithin (Ioo_subset_Icc_self hs),
      integral_deriv_mul_eq_derivWithin hv]
  rw [hfst_eq.deriv_eq]
  exact (hasDerivAt_goursat_fst_snd hab hcd hσ hτ hs ht).deriv

/-- `goursatRiemannSol` satisfies the Volterra integral Goursat equation on $[a, b] \times [c, d]$.
-/
theorem goursatRiemannSol_integral_eq {C a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {σ τ : ℝ → ℝ} (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hτ : ContDiffOn ℝ 1 τ (Icc c d))
    (hmatch : σ a = τ c) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc c d) :
    goursatRiemannSol C a c σ τ s t =
      σ s + τ t - σ a + C * ∫ r in a..s, ∫ w in c..t, goursatRiemannSol C a c σ τ r w := by
  rcases eq_or_lt_of_le hab with hab_eq | hab_lt
  · have hsa : s = a := le_antisymm (hab_eq ▸ hs.2) hs.1
    rw [hsa, goursatRiemannSol_left hcd hτ hmatch ht, intervalIntegral.integral_same]
    ring
  rcases eq_or_lt_of_le hcd with hcd_eq | hcd_lt
  · have htc : t = c := le_antisymm (hcd_eq ▸ ht.2) ht.1
    rw [htc, goursatRiemannSol_bottom hab_lt.le hσ hs]
    have h0 : (∫ r in a..s, ∫ w in c..c, goursatRiemannSol C a c σ τ r w) = 0 := by simp
    rw [h0, hmatch]
    ring
  let k := goursatRiemannSol C a c σ τ
  let ks : ℝ → ℝ → ℝ := fun r w ↦
    σ a * (C * (w - c) * riemannKernelDeriv C (r - a) (w - c)) +
      derivWithin σ (Icc a b) r +
      (∫ u in a..r, derivWithin σ (Icc a b) u *
        (C * (w - c) * riemannKernelDeriv C (r - u) (w - c))) +
      (∫ v in c..w, derivWithin τ (Icc c d) v *
        (C * (w - v) * riemannKernelDeriv C (r - a) (w - v)))
  have hcont_k : ContinuousOn (Function.uncurry k) (Icc a b ×ˢ Icc c d) :=
    continuousOn_goursatRiemannSol hab_lt.le hcd_lt.le hσ hτ hmatch
  have hσ'c : ContinuousOn (derivWithin σ (Icc a b)) (Icc a b) :=
    hσ.continuousOn_derivWithin (uniqueDiffOn_Icc hab_lt) le_rfl
  have hτ'c : ContinuousOn (derivWithin τ (Icc c d)) (Icc c d) :=
    hτ.continuousOn_derivWithin (uniqueDiffOn_Icc hcd_lt) le_rfl
  have hinner : ∀ r ∈ Ioo a s,
      C * (∫ w in c..t, k r w) = ks r t - derivWithin σ (Icc a b) r := by
    intro r hr
    have hr_ab : r ∈ Ioo a b := ⟨hr.1, lt_of_lt_of_le hr.2 hs.2⟩
    have hr_Icc : r ∈ Icc a b := Ioo_subset_Icc_self hr_ab
    have hcont_ks : ContinuousOn (fun w ↦ ks r w) (Icc c t) := by
      have h1 : Continuous (fun w ↦
          σ a * (C * (w - c) * riemannKernelDeriv C (r - a) (w - c))) :=
        continuous_const.mul ((continuous_const.mul (continuous_id.sub continuous_const)).mul
          ((contDiff_riemannKernelDeriv C).continuous.comp
            (continuous_const.prodMk (continuous_id.sub continuous_const))))
      have h3 : ContinuousOn
          (fun w ↦ ∫ u in a..r, derivWithin σ (Icc a b) u *
            (C * (w - c) * riemannKernelDeriv C (r - u) (w - c))) (Icc c t) := by
        have hF : ContinuousOn
            (Function.uncurry fun u w ↦ derivWithin σ (Icc a b) u *
              (C * (w - c) * riemannKernelDeriv C (r - u) (w - c)))
            (Icc a b ×ˢ Icc c d) :=
          continuousOn_fst_mul hσ'c
            ((continuous_const.mul (continuous_snd.sub continuous_const)).mul
              ((contDiff_riemannKernelDeriv C).continuous.comp
                ((continuous_const.sub continuous_fst).prodMk
                  (continuous_snd.sub continuous_const))))
        exact (intervalIntegral.continuousOn_integral_upper_of_continuousOn hF
          ⟨le_rfl, hab_lt.le⟩ continuousOn_const fun _ _ ↦ hr_Icc).mono
          (Icc_subset_Icc le_rfl ht.2)
      have h4 : ContinuousOn
          (fun w ↦ ∫ v in c..w, derivWithin τ (Icc c d) v *
            (C * (w - v) * riemannKernelDeriv C (r - a) (w - v))) (Icc c t) := by
        have hF : ContinuousOn
            (Function.uncurry fun v w ↦ derivWithin τ (Icc c d) v *
              (C * (w - v) * riemannKernelDeriv C (r - a) (w - v)))
            (Icc c d ×ˢ Icc c d) :=
          continuousOn_fst_mul hτ'c
            ((continuous_const.mul (continuous_snd.sub continuous_fst)).mul
              ((contDiff_riemannKernelDeriv C).continuous.comp
                (continuous_const.prodMk (continuous_snd.sub continuous_fst))))
        exact (intervalIntegral.continuousOn_integral_upper_of_continuousOn hF
          ⟨le_rfl, hcd_lt.le⟩ continuousOn_id fun w hw ↦ hw).mono
          (Icc_subset_Icc le_rfl ht.2)
      exact ((h1.continuousOn.add continuousOn_const).add h3).add h4
    have hderiv_ks : ∀ w ∈ Ioo c t, HasDerivAt (fun v ↦ ks r v) (C * k r w) w :=
      fun w hw ↦ hasDerivAt_goursat_fst_snd hab_lt hcd_lt hσ hτ hr_ab
        ⟨hw.1, lt_of_lt_of_le hw.2 ht.2⟩
    have hint_k : IntervalIntegrable (fun w ↦ C * k r w) volume c t := by
      have hc : ContinuousOn (fun w ↦ C * k r w) (Icc c t) :=
        continuousOn_const.mul (hcont_k.comp (continuousOn_const.prodMk continuousOn_id)
          fun w hw ↦ ⟨hr_Icc, hw.1, hw.2.trans ht.2⟩)
      exact (hc.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_ks hderiv_ks hint_k
    rw [intervalIntegral.integral_const_mul] at hftc
    have hkc : ks r c = derivWithin σ (Icc a b) r := by simp [ks]
    rw [hkc] at hftc
    exact hftc
  have hcont_ks_t : ContinuousOn (fun r ↦ ks r t) (Icc a s) := by
    have h1 : Continuous (fun r ↦
        σ a * (C * (t - c) * riemannKernelDeriv C (r - a) (t - c))) :=
      continuous_const.mul (continuous_const.mul ((contDiff_riemannKernelDeriv C).continuous.comp
        ((continuous_id.sub continuous_const).prodMk continuous_const)))
    have h3 : ContinuousOn
        (fun r ↦ ∫ u in a..r, derivWithin σ (Icc a b) u *
          (C * (t - c) * riemannKernelDeriv C (r - u) (t - c))) (Icc a s) := by
      have hF : ContinuousOn
          (Function.uncurry fun u r ↦ derivWithin σ (Icc a b) u *
            (C * (t - c) * riemannKernelDeriv C (r - u) (t - c)))
          (Icc a b ×ˢ Icc a b) :=
        continuousOn_fst_mul hσ'c
          (continuous_const.mul ((contDiff_riemannKernelDeriv C).continuous.comp
            ((continuous_snd.sub continuous_fst).prodMk continuous_const)))
      exact (intervalIntegral.continuousOn_integral_upper_of_continuousOn hF
        ⟨le_rfl, hab_lt.le⟩ continuousOn_id fun r hr ↦ hr).mono (Icc_subset_Icc le_rfl hs.2)
    have h4 : ContinuousOn
        (fun r ↦ ∫ v in c..t, derivWithin τ (Icc c d) v *
          (C * (t - v) * riemannKernelDeriv C (r - a) (t - v))) (Icc a s) := by
      have hF : ContinuousOn
          (Function.uncurry fun v r ↦ derivWithin τ (Icc c d) v *
            (C * (t - v) * riemannKernelDeriv C (r - a) (t - v)))
          (Icc c d ×ˢ Icc a b) :=
        continuousOn_fst_mul hτ'c
          ((continuous_const.mul (continuous_const.sub continuous_fst)).mul
            ((contDiff_riemannKernelDeriv C).continuous.comp
              ((continuous_snd.sub continuous_const).prodMk
                (continuous_const.sub continuous_fst))))
      exact (intervalIntegral.continuousOn_integral_upper_of_continuousOn hF
        ⟨le_rfl, hcd_lt.le⟩ continuousOn_const fun _ _ ↦ ht).mono (Icc_subset_Icc le_rfl hs.2)
    exact ((h1.continuousOn.add (hσ'c.mono (Icc_subset_Icc le_rfl hs.2))).add h3).add h4
  have houter : C * (∫ r in a..s, ∫ w in c..t, k r w) =
      ∫ r in a..s, (ks r t - derivWithin σ (Icc a b) r) := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr_Ioo hs.1 hinner
  have hftc_k : (∫ r in a..s, ks r t) = k s t - k a t := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hcont_k.comp (continuousOn_id.prodMk continuousOn_const)
        fun r hr ↦ ⟨⟨hr.1, hr.2.trans hs.2⟩, ht⟩)
      ?_ (hcont_ks_t.mono (by rw [uIcc_of_le hs.1])).intervalIntegrable
    intro r hr
    have hr_ab : r ∈ Ioo a b := ⟨hr.1, lt_of_lt_of_le hr.2 hs.2⟩
    refine (hasDerivAt_goursatRiemannSol_fst hab_lt hcd_lt.le hσ hτ hr_ab ht).congr_deriv ?_
    simp only [ks]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr_ab.1 hr_ab.2),
      integral_deriv_mul_eq_derivWithin (Ioo_subset_Icc_self hr_ab),
      integral_deriv_mul_eq_derivWithin ht]
  have hftc_σ : (∫ r in a..s, derivWithin σ (Icc a b) r) = σ s - σ a := by
    rw [← integral_deriv_eq_sub_of_contDiffOn hab_lt.le hσ hs]
    exact integral_congr_Ioo hs.1 fun r hrs ↦
      derivWithin_of_mem_nhds (Icc_mem_nhds hrs.1 (lt_of_lt_of_le hrs.2 hs.2))
  have hint_ks : IntervalIntegrable (fun r ↦ ks r t) volume a s :=
    (hcont_ks_t.mono (by rw [uIcc_of_le hs.1])).intervalIntegrable
  have hint_σ' : IntervalIntegrable (fun r ↦ derivWithin σ (Icc a b) r) volume a s :=
    (hσ'c.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2)).intervalIntegrable
  rw [houter, intervalIntegral.integral_sub hint_ks hint_σ', hftc_k, hftc_σ,
    show k a t = τ t from goursatRiemannSol_left hcd_lt.le hτ hmatch ht]
  ring

private lemma volterra_zero_of_bound {C a b c d : ℝ} (hcd : c ≤ d)
    {δ : ℝ × ℝ → ℝ} (hcont : ContinuousOn δ (Icc a b ×ˢ Icc c d))
    (heq : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d,
      δ (s, t) = C * ∫ r in a..s, ∫ w in c..t, δ (r, w)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, δ (s, t) = 0 := by
  have hcomp : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hcont
  set B := max M 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hbound : ∀ n : ℕ, ∀ s ∈ Icc a b, ∀ t ∈ Icc c d,
      |δ (s, t)| ≤ B * (|C| * (s - a) * (t - c)) ^ n / ((n ! : ℝ) ^ 2) := by
    intro n
    induction n with
    | zero =>
      intro s hs t ht
      have h0 : |δ (s, t)| ≤ B := (hM (s, t) ⟨hs, ht⟩).trans (le_max_left M 0)
      simpa only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, one_pow, div_one] using h0
    | succ k ih =>
      intro s hs t ht
      rw [heq s hs t ht, abs_mul]
      have hinner : ∀ r ∈ Icc a s,
          |∫ w in c..t, δ (r, w)| ≤
            B * |C| ^ k * (r - a) ^ k * (t - c) ^ (k + 1) / ((k ! : ℝ) * ((k + 1)! : ℝ)) := by
        intro r hr
        have hr_ab : r ∈ Icc a b := ⟨hr.1, hr.2.trans hs.2⟩
        have hint_δ : IntervalIntegrable (fun w ↦ |δ (r, w)|) volume c t := by
          have hc : ContinuousOn (fun w ↦ |δ (r, w)|) (Icc c t) :=
            continuous_abs.comp_continuousOn
              (hcont.comp (continuousOn_const.prodMk continuousOn_id)
                fun w hw ↦ ⟨hr_ab, hw.1, hw.2.trans ht.2⟩)
          exact (hc.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
        have hint_rhs : IntervalIntegrable
            (fun w ↦ B * (|C| * (r - a) * (w - c)) ^ k / ((k ! : ℝ) ^ 2)) volume c t :=
          ((continuous_const.mul
            ((continuous_const.mul (continuous_id.sub continuous_const)).pow k)).div_const _
          ).intervalIntegrable _ _
        have h1 : |∫ w in c..t, δ (r, w)| ≤ ∫ w in c..t, |δ (r, w)| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
        have h2 : (∫ w in c..t, |δ (r, w)|) ≤
            ∫ w in c..t, B * (|C| * (r - a) * (w - c)) ^ k / ((k ! : ℝ) ^ 2) :=
          intervalIntegral.integral_mono_on ht.1 hint_δ hint_rhs fun w hw ↦
            ih r hr_ab w ⟨hw.1, hw.2.trans ht.2⟩
        have h3 : (∫ w in c..t, B * (|C| * (r - a) * (w - c)) ^ k / ((k ! : ℝ) ^ 2)) =
            B * |C| ^ k * (r - a) ^ k / ((k ! : ℝ) ^ 2) * ∫ w in c..t, (w - c) ^ k := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun w _ ↦ by rw [mul_pow, mul_pow]; ring
        have hpow : (∫ w in c..t, (w - c) ^ k) = (t - c) ^ (k + 1) / (k + 1 : ℝ) := by
          rw [intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ k) c, sub_self,
            integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
        have hfac : ((k ! : ℝ) ^ 2) * (k + 1 : ℝ) = (k ! : ℝ) * ((k + 1)! : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, sq]; push_cast; ring
        calc |∫ w in c..t, δ (r, w)|
            ≤ ∫ w in c..t, B * (|C| * (r - a) * (w - c)) ^ k / ((k ! : ℝ) ^ 2) := h1.trans h2
          _ = B * |C| ^ k * (r - a) ^ k / ((k ! : ℝ) ^ 2) *
              ((t - c) ^ (k + 1) / (k + 1 : ℝ)) := by rw [h3, hpow]
          _ = B * |C| ^ k * (r - a) ^ k * (t - c) ^ (k + 1) /
              ((k ! : ℝ) * ((k + 1)! : ℝ)) := by
                rw [← hfac]; field_simp [Nat.factorial_ne_zero k]
      have hcont_in : ContinuousOn (fun r ↦ ∫ w in c..t, δ (r, w)) (Icc a s) := by
        have hF : ContinuousOn (Function.uncurry fun w r ↦ δ (r, w)) (Icc c d ×ˢ Icc a b) :=
          hcont.comp (continuousOn_snd.prodMk continuousOn_fst) fun p hp ↦ ⟨hp.2, hp.1⟩
        exact (intervalIntegral.continuousOn_integral_upper_of_continuousOn hF
          ⟨le_rfl, hcd⟩ continuousOn_const fun _ _ ↦ ht).mono (Icc_subset_Icc le_rfl hs.2)
      have hint_in : IntervalIntegrable (fun r ↦ |∫ w in c..t, δ (r, w)|) volume a s :=
        ((continuous_abs.comp_continuousOn hcont_in).mono
          (by rw [uIcc_of_le hs.1])).intervalIntegrable
      have hint_rhs : IntervalIntegrable
          (fun r ↦ B * |C| ^ k * (r - a) ^ k * (t - c) ^ (k + 1) / ((k ! : ℝ) * ((k + 1)! : ℝ)))
          volume a s :=
        ((((continuous_const.mul ((continuous_id.sub continuous_const).pow k)).mul
          continuous_const).div_const _)).intervalIntegrable _ _
      have h1 : |∫ r in a..s, ∫ w in c..t, δ (r, w)| ≤ ∫ r in a..s, |∫ w in c..t, δ (r, w)| :=
        intervalIntegral.abs_integral_le_integral_abs hs.1
      have h2 : (∫ r in a..s, |∫ w in c..t, δ (r, w)|) ≤
          ∫ r in a..s, B * |C| ^ k * (r - a) ^ k * (t - c) ^ (k + 1) /
            ((k ! : ℝ) * ((k + 1)! : ℝ)) :=
        intervalIntegral.integral_mono_on hs.1 hint_in hint_rhs hinner
      have h3 : (∫ r in a..s, B * |C| ^ k * (r - a) ^ k * (t - c) ^ (k + 1) /
            ((k ! : ℝ) * ((k + 1)! : ℝ))) =
          B * |C| ^ k * (t - c) ^ (k + 1) / ((k ! : ℝ) * ((k + 1)! : ℝ)) *
            ∫ r in a..s, (r - a) ^ k := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun r _ ↦ by ring
      have hpow : (∫ r in a..s, (r - a) ^ k) = (s - a) ^ (k + 1) / (k + 1 : ℝ) := by
        rw [intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ k) a, sub_self,
          integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
      have hfac : ((k ! : ℝ) * ((k + 1)! : ℝ)) * (k + 1 : ℝ) = (((k + 1)! : ℝ) ^ 2) := by
        rw [Nat.factorial_succ, Nat.cast_mul, sq]; push_cast; ring
      calc |C| * |∫ r in a..s, ∫ w in c..t, δ (r, w)|
          ≤ |C| * (B * |C| ^ k * (t - c) ^ (k + 1) / ((k ! : ℝ) * ((k + 1)! : ℝ)) *
              ((s - a) ^ (k + 1) / (k + 1 : ℝ))) := by
            gcongr
            calc |∫ r in a..s, ∫ w in c..t, δ (r, w)|
                ≤ _ := h1.trans h2
              _ = _ := by rw [h3, hpow]
        _ = B * (|C| * (s - a) * (t - c)) ^ (k + 1) / (((k + 1)! : ℝ) ^ 2) := by
          rw [mul_pow, mul_pow, pow_succ', ← hfac]
          have hne1 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hne2 : (((k + 1)! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne3 : (k + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hne1, hne2, hne3]
          ring
  intro s hs t ht
  have h0 := ((hasSum_riemannKernel |C| (s - a) (t - c)).mul_left B).summable.tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop] at h0
  have htend : Tendsto (fun n : ℕ ↦ B * (|C| * (s - a) * (t - c)) ^ n / ((n ! : ℝ) ^ 2))
      atTop (𝓝 0) := by simpa [mul_div_assoc] using h0
  have hle : |δ (s, t)| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Filter.Eventually.of_forall fun n ↦ hbound n s hs t ht)
  exact abs_nonpos_iff.mp hle

/-- Uniqueness of continuous solutions to the Volterra integral Goursat equation on
$[a, b] \times [c, d]$. -/
theorem goursat_eq_riemannSol_of_integral_eq {C a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {σ τ : ℝ → ℝ} (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hτ : ContDiffOn ℝ 1 τ (Icc c d))
    (hmatch : σ a = τ c) {k : ℝ × ℝ → ℝ} (hk : ContinuousOn k (Icc a b ×ˢ Icc c d))
    (hint : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d,
      k (s, t) = σ s + τ t - σ a + C * ∫ r in a..s, ∫ w in c..t, k (r, w)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, k (s, t) = goursatRiemannSol C a c σ τ s t := by
  let δ : ℝ × ℝ → ℝ := fun p ↦ k p - goursatRiemannSol C a c σ τ p.1 p.2
  have hcont_g := continuousOn_goursatRiemannSol (C := C) hab hcd hσ hτ hmatch
  have hcont_δ : ContinuousOn δ (Icc a b ×ˢ Icc c d) := hk.sub hcont_g
  have hint_outer : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f (Icc a b ×ˢ Icc c d) →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, IntervalIntegrable (fun r ↦ ∫ w in c..t, f (r, w)) volume a s :=
    fun {f} hf s hs t ht ↦ by
      have hF : ContinuousOn (Function.uncurry fun w r ↦ f (r, w)) (Icc c d ×ˢ Icc a b) :=
        hf.comp (continuousOn_snd.prodMk continuousOn_fst) fun p hp ↦ ⟨hp.2, hp.1⟩
      exact ((intervalIntegral.continuousOn_integral_upper_of_continuousOn hF
        ⟨le_rfl, hcd⟩ continuousOn_const fun _ _ ↦ ht).mono
        (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2)).intervalIntegrable
  have hzero := volterra_zero_of_bound hcd hcont_δ (by
    intro s hs t ht
    have h1 := hint s hs t ht
    have h2 := goursatRiemannSol_integral_eq (C := C) hab hcd hσ hτ hmatch hs ht
    have hsub : (∫ r in a..s, ∫ w in c..t, δ (r, w)) =
        (∫ r in a..s, ∫ w in c..t, k (r, w)) -
          (∫ r in a..s, ∫ w in c..t, goursatRiemannSol C a c σ τ r w) := by
      have hinner : ∀ r ∈ uIcc a s,
          (∫ w in c..t, δ (r, w)) =
            (∫ w in c..t, k (r, w)) - (∫ w in c..t, goursatRiemannSol C a c σ τ r w) := by
        intro r hr
        rw [uIcc_of_le hs.1] at hr
        have hr_ab : r ∈ Icc a b := ⟨hr.1, hr.2.trans hs.2⟩
        have hc1 : ContinuousOn (fun w ↦ k (r, w)) (Icc c t) :=
          hk.comp (continuousOn_const.prodMk continuousOn_id)
            fun w hw ↦ ⟨hr_ab, hw.1, hw.2.trans ht.2⟩
        have hc2 : ContinuousOn (fun w ↦ goursatRiemannSol C a c σ τ r w) (Icc c t) :=
          hcont_g.comp (continuousOn_const.prodMk continuousOn_id)
            fun w hw ↦ ⟨hr_ab, hw.1, hw.2.trans ht.2⟩
        exact intervalIntegral.integral_sub
          (hc1.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
          (hc2.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
      rw [intervalIntegral.integral_congr hinner]
      exact intervalIntegral.integral_sub (hint_outer hk s hs t ht) (hint_outer hcont_g s hs t ht)
    simp only [δ] at hsub ⊢
    rw [hsub]
    linarith)
  intro s hs t ht
  exact sub_eq_zero.mp (hzero s hs t ht)

/-- Every classical solution $k$ to the Goursat problem $\partial_t \partial_s k = C k$ on
$[a, b] \times [c, d]$ with $C^1$ boundary data $k(s, c) = \sigma(s)$ and $k(a, t) = \tau(t)$
($\sigma(a) = \tau(c)$) coincides with the Riemann integral formula `goursatRiemannSol C a c σ τ`.
-/
theorem goursat_bessel_solution {C a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    {σ τ : ℝ → ℝ} (hσ : ContDiffOn ℝ 1 σ (Icc a b)) (hτ : ContDiffOn ℝ 1 τ (Icc c d))
    (hmatch : σ a = τ c) {k : ℝ × ℝ → ℝ}
    (hk : ContinuousOn k (Icc a b ×ˢ Icc c d))
    (hks : ContinuousOn (partialFst k) (Icc a b ×ˢ Icc c d))
    (hderiv_s : ∀ s ∈ Ioo a b, ∀ t ∈ Icc c d,
      HasDerivAt (fun u ↦ k (u, t)) (partialFst k (s, t)) s)
    (hderiv_st : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo c d,
      HasDerivAt (fun v ↦ partialFst k (s, v)) (C * k (s, t)) t)
    (hbot : ∀ s ∈ Icc a b, k (s, c) = σ s)
    (hleft : ∀ t ∈ Icc c d, k (a, t) = τ t) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, k (s, t) = goursatRiemannSol C a c σ τ s t := by
  refine goursat_eq_riemannSol_of_integral_eq hab hcd hσ hτ hmatch hk ?_
  intro s hs t ht
  rcases eq_or_lt_of_le hab with hab_eq | hab_lt
  · have hsa : s = a := le_antisymm (hab_eq ▸ hs.2) hs.1
    rw [hsa, hleft t ht, intervalIntegral.integral_same]
    ring
  rcases eq_or_lt_of_le hcd with hcd_eq | hcd_lt
  · have htc : t = c := le_antisymm (hcd_eq ▸ ht.2) ht.1
    rw [htc, hbot s hs]
    have h0 : (∫ r in a..s, ∫ w in c..c, k (r, w)) = 0 := by simp
    rw [h0, hmatch]
    ring
  have hinner : ∀ r ∈ Ioo a s,
      C * (∫ w in c..t, k (r, w)) = partialFst k (r, t) - partialFst k (r, c) := by
    intro r hr
    have hr_ab : r ∈ Ioo a b := ⟨hr.1, lt_of_lt_of_le hr.2 hs.2⟩
    have hr_Icc : r ∈ Icc a b := Ioo_subset_Icc_self hr_ab
    have hcont_ks : ContinuousOn (fun w ↦ partialFst k (r, w)) (Icc c t) :=
      hks.comp (continuousOn_const.prodMk continuousOn_id)
        fun w hw ↦ ⟨hr_Icc, hw.1, hw.2.trans ht.2⟩
    have hc_k : ContinuousOn (fun w ↦ C * k (r, w)) (Icc c t) :=
      continuousOn_const.mul (hk.comp (continuousOn_const.prodMk continuousOn_id)
        fun w hw ↦ ⟨hr_Icc, hw.1, hw.2.trans ht.2⟩)
    have hint_k : IntervalIntegrable (fun w ↦ C * k (r, w)) volume c t :=
      (hc_k.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_ks
      (fun w hw ↦ hderiv_st r hr_ab w ⟨hw.1, lt_of_lt_of_le hw.2 ht.2⟩) hint_k
    rw [intervalIntegral.integral_const_mul] at hftc
    exact hftc
  have houter : C * (∫ r in a..s, ∫ w in c..t, k (r, w)) =
      ∫ r in a..s, (partialFst k (r, t) - partialFst k (r, c)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_congr_Ioo hs.1 hinner
  have hc_t : ContinuousOn (fun r ↦ partialFst k (r, t)) (Icc a s) :=
    hks.comp (continuousOn_id.prodMk continuousOn_const) fun r hr ↦ ⟨⟨hr.1, hr.2.trans hs.2⟩, ht⟩
  have hc_c : ContinuousOn (fun r ↦ partialFst k (r, c)) (Icc a s) :=
    hks.comp (continuousOn_id.prodMk continuousOn_const)
      fun r hr ↦ ⟨⟨hr.1, hr.2.trans hs.2⟩, le_rfl, hcd_lt.le⟩
  have hint_t : IntervalIntegrable (fun r ↦ partialFst k (r, t)) volume a s :=
    (hc_t.mono (by rw [uIcc_of_le hs.1])).intervalIntegrable
  have hint_c : IntervalIntegrable (fun r ↦ partialFst k (r, c)) volume a s :=
    (hc_c.mono (by rw [uIcc_of_le hs.1])).intervalIntegrable
  have hftc_t : (∫ r in a..s, partialFst k (r, t)) = k (s, t) - k (a, t) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hk.comp (continuousOn_id.prodMk continuousOn_const)
        fun r hr ↦ ⟨⟨hr.1, hr.2.trans hs.2⟩, ht⟩)
      (fun r hr ↦ hderiv_s r ⟨hr.1, lt_of_lt_of_le hr.2 hs.2⟩ t ht) hint_t
  have hftc_c : (∫ r in a..s, partialFst k (r, c)) = k (s, c) - k (a, c) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
      (hk.comp (continuousOn_id.prodMk continuousOn_const)
        fun r hr ↦ ⟨⟨hr.1, hr.2.trans hs.2⟩, le_rfl, hcd_lt.le⟩)
      (fun r hr ↦ hderiv_s r ⟨hr.1, lt_of_lt_of_le hr.2 hs.2⟩ c ⟨le_rfl, hcd_lt.le⟩) hint_c
  rw [houter, intervalIntegral.integral_sub hint_t hint_c, hftc_t, hftc_c,
    hbot s hs, hbot a ⟨le_rfl, hab_lt.le⟩, hleft t ht]
  ring

end Papers.arxiv_2502_08470
