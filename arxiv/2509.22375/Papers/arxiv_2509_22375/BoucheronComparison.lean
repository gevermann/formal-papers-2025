module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Crowley, Iñaki Esnaola, "Symmetry
   of concentration and scaling for self-bounding functions", arXiv:2509.22375,
   https://arxiv.org/abs/2509.22375. Original paper copyright (c) 2025 George Crowley,
   Iñaki Esnaola, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2509_22375.Defs
public import «Papers».arxiv_2509_22375.EntropyAndHarris
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boucheron Differential-Inequality Comparisons and Parametric Sub-Gamma Analysis

This module formalizes the differential-inequality comparison lemmas, the parametric sub-Gamma
cumulant-generating family, and the rational upper bound on the exponential cumulant kernel
$\psi(-x)$ from Section 4.2–4.3 of Crowley and Esnaola (`arXiv:2509.22375`):

1. **Boucheron's first comparison lemma (`boucheron_ode_comparison`)**: if
   $f(\lambda) G'(\lambda) - f'(\lambda) G(\lambda) \leq f(\lambda)^2 g(\lambda)$ on an open
   interval $I \ni 0$ with $f(0) = 0$, $f'(0) > 0$, $f'(x) \neq 0$ for $x \neq 0$, and
   $G(0) = G'(0) = 0$, then $G(\lambda) \leq f(\lambda) \int_0^\lambda g(x)\,dx$ for all
   $\lambda \in I$.
2. **Boucheron's second comparison lemma (`boucheron_second_comparison`)**: reduces
   $M(\lambda H'(\lambda) - H(\lambda)) \leq \rho(\lambda)(a H'(\lambda) + v)$ with
   $\rho \leq \rho_0$ to $H(\lambda) \leq v\,G_0(\lambda)$ via `boucheron_ode_comparison`.
3. **Parametric sub-Gamma family (`scaledSubGammaCGF`, `denomParam`, `rhoParam`)**: derivatives,
   second derivative at $0$, and exact differential identity for
   $G_\gamma(\lambda) = \frac{M \lambda^2}{2(1 - \gamma \lambda M / 2)}$.
4. **Rational cumulant bound (`psi_neg_le_sq_div_two_mul_one_add_third`)**:
   $\psi(-x) \leq \frac{x^2}{2(1 + x / 3)}$ for all $x > -3$.

## Main declarations

* `Papers.«arxiv-2509.22375».boucheron_ode_comparison`: Lemma 2 differential-inequality comparison.
* `Papers.«arxiv-2509.22375».boucheron_second_comparison`: Lemma 3 comparison with a reference
  solution $G_0$.
* `Papers.«arxiv-2509.22375».scaledSubGammaCGF`, `Papers.«arxiv-2509.22375».denomParam`,
  `Papers.«arxiv-2509.22375».rhoParam`, `Papers.«arxiv-2509.22375».scaledSubGammaCGF_ode`:
  parametric sub-Gamma CGF and exact differential identity.
* `Papers.«arxiv-2509.22375».psi_neg_le_sq_div_two_mul_one_add_third`: rational upper bound on
  $\psi(-x)$ for $x > -3$.

## Source correspondence

* `Draft.tex`, Section 4.2 (`\label{lemma:Boucheron_ODE}` and
  `\label{lemma:boucheron_second_proof}`, lines 386–468): `boucheron_ode_comparison`,
  `boucheron_second_comparison`, `scaledSubGammaCGF`, `denomParam`, `rhoParam`,
  `scaledSubGammaCGF_ode`.
* `Draft.tex`, Section 4.3 (`Examination of satisfaction of
  Condition 1`, lines 469–495): `psi_neg_le_sq_div_two_mul_one_add_third`.
-/

public section

namespace Papers.arxiv_2509_22375

open MeasureTheory Set Filter
open scoped Topology

/-! ### 1. Boucheron's First and Second Differential-Inequality Comparisons (Lemmas 2 & 3) -/

section BoucheronComparison

private lemma hasDerivAt_of_contDiffOn_one {I : Set ℝ} (hI_open : IsOpen I)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f I) {x : ℝ} (hx : x ∈ I) :
    HasDerivAt f (deriv f x) x :=
  ((hf.differentiableOn one_ne_zero).differentiableAt (hI_open.mem_nhds hx)).hasDerivAt

private lemma f_pos_of_pos_of_mem {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ} (hf_mono : MonotoneOn f I) (hf_c1 : ContDiffOn ℝ 1 f I)
    (hf0 : f 0 = 0) (hf'_ne : ∀ x ∈ I, x ≠ 0 → deriv f x ≠ 0) {x : ℝ} (hxI : x ∈ I)
    (hx : 0 < x) : 0 < f x := by
  have h0x : 0 ≤ f x := hf0 ▸ hf_mono hI0 hxI hx.le
  rcases h0x.eq_or_lt with hfx0 | hpos
  · have hsub : Icc 0 x ⊆ I := hI_conv.ordConnected.out hI0 hxI
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hx (hf_c1.continuousOn.mono hsub)
      (hf0.trans hfx0)
    exact False.elim (hf'_ne c (hsub (Ioo_subset_Icc_self hc)) hc.1.ne' hc0)
  · exact hpos

private lemma f_neg_of_neg_of_mem {I : Set ℝ} (hI_conv : Convex ℝ I)
    (hI0 : (0 : ℝ) ∈ I) {f : ℝ → ℝ} (hf_mono : MonotoneOn f I) (hf_c1 : ContDiffOn ℝ 1 f I)
    (hf0 : f 0 = 0) (hf'_ne : ∀ x ∈ I, x ≠ 0 → deriv f x ≠ 0) {x : ℝ} (hxI : x ∈ I)
    (hx : x < 0) : f x < 0 := by
  have hx0 : f x ≤ 0 := hf0 ▸ hf_mono hxI hI0 hx.le
  rcases hx0.lt_or_eq with hneg | hfx0
  · exact hneg
  · have hsub : Icc x 0 ⊆ I := hI_conv.ordConnected.out hxI hI0
    obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hx (hf_c1.continuousOn.mono hsub)
      (hfx0.trans hf0.symm)
    exact False.elim (hf'_ne c (hsub (Ioo_subset_Icc_self hc)) hc.2.ne hc0)

private lemma continuousOn_ite_zero_of_tendsto {I : Set ℝ} (hI_open : IsOpen I)
    {c₀ : ℝ} {h : ℝ → ℝ} (hh_cont : ContinuousOn h (I \ {0}))
    (htend : Tendsto h (𝓝[≠] 0) (𝓝 c₀)) :
    ContinuousOn (fun x ↦ if x = 0 then c₀ else h x) I := by
  let q : ℝ → ℝ := fun x ↦ if x = 0 then c₀ else h x
  have hq_cont0 : ContinuousAt q 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · simpa [q] using hε
    · simpa [q, hx0] using hball hx0 hx
  intro x hx
  rcases eq_or_ne x 0 with rfl | hx0
  · exact hq_cont0.continuousWithinAt
  · have hopen_sub : IsOpen (I \ {0}) := hI_open.sdiff isClosed_singleton
    have hcongr : ∀ᶠ y in 𝓝 x, h y = q y :=
      Filter.mem_of_superset (hopen_sub.mem_nhds ⟨hx, hx0⟩) fun y hy ↦
        (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hy.2).symm
    exact ((hh_cont.continuousAt (hopen_sub.mem_nhds ⟨hx, hx0⟩)).congr hcongr).continuousWithinAt

private lemma hasDerivAt_integral_zero_right {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI0 : (0 : ℝ) ∈ I) {g : ℝ → ℝ} (hg : ContinuousOn g I)
    {x : ℝ} (hx : x ∈ I) :
    HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, g t) (g x) x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI_open x hx
  have hsub_ball : Icc (x - ε / 2) (x + ε / 2) ⊆ I := fun y hy ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have hint_0a : IntervalIntegrable g volume 0 (x - ε / 2) := by
    rcases le_total 0 (x - ε / 2) with h | h
    · have hc := hg.mono
        (hI_conv.ordConnected.out hI0 (hsub_ball (left_mem_Icc.mpr (by linarith))))
      rw [← uIcc_of_le h] at hc; exact hc.intervalIntegrable
    · have hc := hg.mono
        (hI_conv.ordConnected.out (hsub_ball (left_mem_Icc.mpr (by linarith))) hI0)
      rw [← uIcc_of_ge h] at hc; exact hc.intervalIntegrable
  have hint_ab : IntervalIntegrable g volume (x - ε / 2) (x + ε / 2) := by
    have hc := hg.mono hsub_ball; rw [← uIcc_of_le (by linarith)] at hc; exact hc.intervalIntegrable
  have hsub_x : uIcc (x - ε / 2) x ⊆ uIcc (x - ε / 2) (x + ε / 2) := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc_right (by linarith)
  have hderiv_right : HasDerivAt (fun u ↦ ∫ t in (x - ε / 2)..u, g t) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right
      (hint_ab.mono_set hsub_x)
      (hg.stronglyMeasurableAtFilter hI_open x hx)
      (hg.continuousAt (hI_open.mem_nhds hx))
  have heq : ∀ᶠ u in 𝓝 x, (∫ t in (0 : ℝ)..u, g t) =
      (∫ t in (0 : ℝ)..(x - ε / 2), g t) + ∫ t in (x - ε / 2)..u, g t := by
    refine Filter.mem_of_superset
      (Ioo_mem_nhds (a := x - ε / 2) (b := x + ε / 2) (by linarith) (by linarith)) fun u hu ↦ ?_
    have hsub_u : uIcc (x - ε / 2) u ⊆ uIcc (x - ε / 2) (x + ε / 2) := by
      rw [uIcc_of_le (by linarith [hu.1]), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc_right hu.2.le
    exact (intervalIntegral.integral_add_adjacent_intervals hint_0a
      (hint_ab.mono_set hsub_u)).symm
  exact (hderiv_right.const_add _).congr_of_eventuallyEq heq

private lemma eq_integral_zero_of_hasDerivAt_on_Ioo {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) (hI0 : (0 : ℝ) ∈ I) {g w : ℝ → ℝ} (hg : ContinuousOn g I)
    (hw_cont : ContinuousOn w I) (hw0 : w 0 = 0)
    (hw_deriv : ∀ x ∈ I, x ≠ 0 → HasDerivAt w (g x) x) :
    ∀ lam ∈ I, ∫ t in (0 : ℝ)..lam, g t = w lam := by
  have hcheck : ∀ a b : ℝ, a ∈ I → b ∈ I → a < b → (0 : ℝ) ∉ Ioo a b →
      w b - ∫ t in (0 : ℝ)..b, g t = w a - ∫ t in (0 : ℝ)..a, g t := by
    intro a b ha hb hab h0_notMem
    have hsub : Icc a b ⊆ I := hI_conv.ordConnected.out ha hb
    have hd_zero : ∀ x ∈ Ioo a b, HasDerivAt (fun u ↦ w u - ∫ t in (0 : ℝ)..u, g t) 0 x :=
      fun x hx ↦ by
        have hxI := hsub (Ioo_subset_Icc_self hx)
        have hd := (hw_deriv x hxI (fun h ↦ h0_notMem (h ▸ hx))).sub
          (hasDerivAt_integral_zero_right hI_open hI_conv hI0 hg hxI)
        rwa [sub_self] at hd
    have hcd : ContinuousOn (fun u ↦ w u - ∫ t in (0 : ℝ)..u, g t) (Icc a b) :=
      (hw_cont.mono hsub).sub fun x hx ↦
        (hasDerivAt_integral_zero_right hI_open hI_conv hI0 hg
          (hsub hx)).continuousAt.continuousWithinAt
    have h1 := antitoneOn_of_deriv_nonpos (convex_Icc a b) hcd
      (fun x hx ↦ by
        rw [interior_Icc] at hx; exact (hd_zero x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [interior_Icc] at hx; rw [(hd_zero x hx).deriv])
      (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
    have h2 := antitoneOn_of_deriv_nonpos (convex_Icc a b) hcd.neg
      (fun x hx ↦ by
        rw [interior_Icc] at hx; exact ((hd_zero x hx).neg).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx
        have hnd : HasDerivAt (-fun u ↦ w u - ∫ t in (0 : ℝ)..u, g t) (-0) x :=
          (hd_zero x hx).neg
        rw [hnd.deriv, neg_zero])
      (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
    dsimp only [Pi.neg_apply] at h2; linarith
  intro lam hlam
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · have heq := hcheck lam 0 hlam hI0 hneg (fun h ↦ lt_irrefl 0 h.2)
    simp only [intervalIntegral.integral_same, hw0, sub_zero] at heq; linarith
  · simp [hw0]
  · have heq := hcheck 0 lam hI0 hlam hpos (fun h ↦ lt_irrefl 0 h.1)
    simp only [intervalIntegral.integral_same, hw0, sub_zero] at heq; linarith

/-- **Boucheron's ODE comparison lemma (Lemma 2)**: if $f$ is nondecreasing and $C^1$ on an open
interval $I \ni 0$ with $f(0) = 0$, $f'(0) > 0$, and $f'(x) \neq 0$ for $x \neq 0$, $g$ is
continuous on $I$, and $G$ is $C^1$ on $I$ with $G(0) = G'(0) = 0$ and
$f(\lambda) G'(\lambda) - f'(\lambda) G(\lambda) \leq f(\lambda)^2 g(\lambda)$ on $I$, then
$G(\lambda) \leq f(\lambda) \int_0^\lambda g(x)\,dx$ for all $\lambda \in I$. -/
theorem boucheron_ode_comparison {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI0 : (0 : ℝ) ∈ I) {f g G : ℝ → ℝ}
    (hf_mono : MonotoneOn f I) (hf_c1 : ContDiffOn ℝ 1 f I)
    (hf0 : f 0 = 0) (hf'0 : 0 < deriv f 0) (hf'_ne : ∀ x ∈ I, x ≠ 0 → deriv f x ≠ 0)
    (hg : ContinuousOn g I)
    (hG_c1 : ContDiffOn ℝ 1 G I) (hG0 : G 0 = 0) (hG'0 : deriv G 0 = 0)
    (hode : ∀ lam ∈ I, f lam * deriv G lam - deriv f lam * G lam ≤ f lam ^ 2 * g lam) :
    ∀ lam ∈ I, G lam ≤ f lam * ∫ x in (0 : ℝ)..lam, g x := by
  have hf_ne : ∀ x ∈ I, x ≠ 0 → f x ≠ 0 := fun x hxI hx0 ↦
    hx0.lt_or_gt.elim (fun h ↦ (f_neg_of_neg_of_mem hI_conv hI0 hf_mono hf_c1 hf0 hf'_ne hxI h).ne)
      (fun h ↦ (f_pos_of_pos_of_mem hI_conv hI0 hf_mono hf_c1 hf0 hf'_ne hxI h).ne')
  let q : ℝ → ℝ := fun x ↦ if x = 0 then 0 else G x / f x
  have hq_tendsto0 : Tendsto (fun x ↦ G x / f x) (𝓝[≠] 0) (𝓝 0) := by
    have hf_s := (hasDerivAt_of_contDiffOn_one hI_open hf_c1 hI0).tendsto_slope_zero
    have hG_s := (hasDerivAt_of_contDiffOn_one hI_open hG_c1 hI0).tendsto_slope_zero
    simp only [hf0, hG0, sub_zero, hG'0, zero_add, smul_eq_mul] at hf_s hG_s
    have hdiv := hG_s.div hf_s hf'0.ne'; rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    simp only [Pi.div_apply]; field_simp [hx]
  have hq_cont : ContinuousOn q I := continuousOn_ite_zero_of_tendsto hI_open
    ((hG_c1.continuousOn.mono sdiff_subset).div (hf_c1.continuousOn.mono sdiff_subset)
      fun y hy ↦ hf_ne y hy.1 (Set.mem_sdiff_singleton.mp hy).2) hq_tendsto0
  have hq_deriv : ∀ x ∈ I, x ≠ 0 →
      HasDerivAt q ((f x * deriv G x - deriv f x * G x) / f x ^ 2) x := by
    intro x hx hx0
    have hdiv := (hasDerivAt_of_contDiffOn_one hI_open hG_c1 hx).div
      (hasDerivAt_of_contDiffOn_one hI_open hf_c1 hx) (hf_ne x hx hx0)
    have heq : ∀ᶠ y in 𝓝 x, q y = G y / f y :=
      Filter.mem_of_superset ((hI_open.sdiff isClosed_singleton).mem_nhds ⟨hx, hx0⟩) fun y hy ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hy.2
    exact (hdiv.congr_of_eventuallyEq heq).congr_deriv (by ring)
  let φ : ℝ → ℝ := fun x ↦ q x - ∫ t in (0 : ℝ)..x, g t
  have hφ_cont : ContinuousOn φ I := hq_cont.sub fun x hx ↦
    (hasDerivAt_integral_zero_right hI_open hI_conv hI0 hg hx).continuousAt.continuousWithinAt
  have hφ_anti : ∀ a b : ℝ, a ∈ I → b ∈ I → a < b → (0 : ℝ) ∉ Ioo a b → φ b ≤ φ a := by
    intro a b ha hb hab h0_notMem
    have hsub : Icc a b ⊆ I := hI_conv.ordConnected.out ha hb
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (hφ_cont.mono hsub)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; have hxI := hsub (Ioo_subset_Icc_self hx)
        have hd := (hq_deriv x hxI (fun h ↦ h0_notMem (h ▸ hx))).sub
          (hasDerivAt_integral_zero_right hI_open hI_conv hI0 hg hxI)
        exact hd.differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Icc] at hx; have hxI := hsub (Ioo_subset_Icc_self hx)
        have hx0 : x ≠ 0 := fun h ↦ h0_notMem (h ▸ hx)
        have hφ_d : HasDerivAt φ
            ((f x * deriv G x - deriv f x * G x) / f x ^ 2 - g x) x :=
          (hq_deriv x hxI hx0).sub (hasDerivAt_integral_zero_right hI_open hI_conv hI0 hg hxI)
        rw [hφ_d.deriv]
        have hdiv_le : (f x * deriv G x - deriv f x * G x) / f x ^ 2 ≤ g x :=
          (div_le_iff₀ (sq_pos_of_ne_zero (hf_ne x hxI hx0))).mpr
            (by simpa [mul_comm] using hode x hxI)
        linarith)
      (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab.le
  intro lam hlam
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · have hφ_le := hφ_anti lam 0 hlam hI0 hneg (fun h ↦ lt_irrefl 0 h.2)
    have hφ0 : φ 0 = 0 := by simp [φ, q]
    have hflam_neg := f_neg_of_neg_of_mem hI_conv hI0 hf_mono hf_c1 hf0 hf'_ne hlam hneg
    have hmul := mul_le_mul_of_nonpos_left (by dsimp only [φ] at hφ_le; linarith :
      ∫ t in (0 : ℝ)..lam, g t ≤ q lam) hflam_neg.le
    have hq_lam : f lam * q lam = G lam := by
      simp only [q, hneg.ne, ↓reduceIte]; exact mul_div_cancel₀ _ hflam_neg.ne
    linarith
  · simp [hf0, hG0]
  · have hφ_le := hφ_anti 0 lam hI0 hlam hpos (fun h ↦ lt_irrefl 0 h.1)
    have hφ0 : φ 0 = 0 := by simp [φ, q]
    have hflam_pos := f_pos_of_pos_of_mem hI_conv hI0 hf_mono hf_c1 hf0 hf'_ne hlam hpos
    have hmul := mul_le_mul_of_nonneg_left (by dsimp only [φ] at hφ_le; linarith :
      q lam ≤ ∫ t in (0 : ℝ)..lam, g t) hflam_pos.le
    have hq_lam : f lam * q lam = G lam := by
      simp only [q, hpos.ne', ↓reduceIte]; exact mul_div_cancel₀ _ hflam_pos.ne'
    linarith

private lemma tendsto_div_sq_half_second_deriv {I : Set ℝ} (hI_open : IsOpen I)
    (hI0 : (0 : ℝ) ∈ I) {M : ℝ} {G₀ : ℝ → ℝ} (hG₀_c2 : ContDiffOn ℝ 2 G₀ I)
    (hG₀0 : G₀ 0 = 0) (hG₀'0 : deriv G₀ 0 = 0) (hG₀''0 : deriv (deriv G₀) 0 = M) :
    Tendsto (fun lam : ℝ ↦ (lam * deriv G₀ lam - G₀ lam) / lam ^ 2) (𝓝[≠] 0) (𝓝 (M / 2)) := by
  have hG₀_c1 : ContDiffOn ℝ 1 G₀ I := hG₀_c2.of_le (by norm_num)
  have hG₀'_c1 : ContDiffOn ℝ 1 (deriv G₀) I :=
    ((contDiffOn_succ_iff_deriv_of_isOpen hI_open).mp hG₀_c2).2.2
  have hslope1 : Tendsto (fun lam : ℝ ↦ deriv G₀ lam / lam) (𝓝[≠] 0) (𝓝 M) := by
    have hs := (hasDerivAt_of_contDiffOn_one hI_open hG₀'_c1 hI0).tendsto_slope_zero
    simp only [hG₀'0, sub_zero, hG₀''0, zero_add, smul_eq_mul] at hs
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0); field_simp [hx]
  have hslope2 : Tendsto (fun lam : ℝ ↦ G₀ lam / lam ^ 2) (𝓝[≠] 0) (𝓝 (M / 2)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ₁, hδ₁, h1'⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope1 (2 * ε) (by positivity)
    obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.mp hI_open 0 hI0
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun lam hlam_ne hlam_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hlam_dist
    have hlam_lt1 : |lam| < δ₁ := hlam_dist.trans_le (min_le_left _ _)
    have hlam_lt2 : |lam| < δ₂ := hlam_dist.trans_le (min_le_right _ _)
    let r : ℝ → ℝ := fun x ↦ G₀ x - (M / 2) * x ^ 2
    have hr_deriv : ∀ x ∈ Metric.ball (0 : ℝ) δ₂, HasDerivAt r (deriv G₀ x - M * x) x := fun x hx ↦
      (hasDerivAt_of_contDiffOn_one hI_open hG₀_c1 (hball hx)).sub
        (((hasDerivAt_pow 2 x).const_mul (M / 2)).congr_deriv (by simp; ring))
    have hr_cont : ContinuousOn r (Metric.ball (0 : ℝ) δ₂) :=
      (hG₀_c1.continuousOn.mono hball).sub (continuous_const.mul (continuous_pow 2)).continuousOn
    have hbound_of_c : ∀ {c : ℝ}, c ≠ 0 → |c| < δ₁ →
        (r lam - r 0) * (2 * c) = (lam ^ 2 - 0 ^ 2) * (deriv G₀ c - M * c) →
        |G₀ lam / lam ^ 2 - M / 2| < ε := by
      intro c hc_ne hc_lt hratio
      have hcd : |deriv G₀ c / c - M| < 2 * ε := by
        simpa [Real.dist_eq] using h1' hc_ne (by simpa [Real.dist_eq] using hc_lt)
      have hr0 : r 0 = 0 := by simp [r, hG₀0]
      rw [hr0, sub_zero, zero_pow two_ne_zero, sub_zero] at hratio
      have hstep : (G₀ lam / lam ^ 2 - M / 2) * (2 * c) = (deriv G₀ c / c - M) * c := by
        rw [← mul_left_inj' (pow_ne_zero 2 hlam_ne)]
        dsimp only [r] at hratio
        calc (G₀ lam / lam ^ 2 - M / 2) * (2 * c) * lam ^ 2
            = (G₀ lam / lam ^ 2 * lam ^ 2 - M / 2 * lam ^ 2) * (2 * c) := by ring
          _ = (G₀ lam - M / 2 * lam ^ 2) * (2 * c) := by
              rw [div_mul_cancel₀ _ (pow_ne_zero 2 hlam_ne)]
          _ = lam ^ 2 * (deriv G₀ c - M * c) := hratio
          _ = (deriv G₀ c / c * c - M * c) * lam ^ 2 := by rw [div_mul_cancel₀ _ hc_ne]; ring
          _ = (deriv G₀ c / c - M) * c * lam ^ 2 := by ring
      have habs : |G₀ lam / lam ^ 2 - M / 2| * (2 * |c|) = |deriv G₀ c / c - M| * |c| := by
        have := congrArg abs hstep
        simp only [abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] at this; exact this
      have hc_abs_pos : 0 < |c| := abs_pos.mpr hc_ne
      nlinarith
    rcases Ne.lt_or_gt hlam_ne with hneg | hpos
    · have hsub_ball : Icc lam 0 ⊆ Metric.ball (0 : ℝ) δ₂ := fun y hy ↦ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; rw [abs_lt] at hlam_lt2
        constructor <;> linarith [hy.1, hy.2, hlam_lt2.1]
      obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope r
        (fun x ↦ deriv G₀ x - M * x) hneg (hr_cont.mono hsub_ball)
        (fun x hx ↦ hr_deriv x (hsub_ball (Ioo_subset_Icc_self hx)))
        (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ 2 * x) (continuous_pow 2).continuousOn
        (fun x _ ↦ by simpa using hasDerivAt_pow 2 x)
      exact hbound_of_c hc.2.ne (by rw [abs_lt] at hlam_lt1 ⊢; constructor <;>
        linarith [hc.1, hc.2, hlam_lt1.1]) (by linarith)
    · have hsub_ball : Icc 0 lam ⊆ Metric.ball (0 : ℝ) δ₂ := fun y hy ↦ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; rw [abs_lt] at hlam_lt2
        constructor <;> linarith [hy.1, hy.2, hlam_lt2.2]
      obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope r
        (fun x ↦ deriv G₀ x - M * x) hpos (hr_cont.mono hsub_ball)
        (fun x hx ↦ hr_deriv x (hsub_ball (Ioo_subset_Icc_self hx)))
        (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ 2 * x) (continuous_pow 2).continuousOn
        (fun x _ ↦ by simpa using hasDerivAt_pow 2 x)
      exact hbound_of_c hc.1.ne' (by rw [abs_lt] at hlam_lt1 ⊢; constructor <;>
        linarith [hc.1, hc.2, hlam_lt1.2]) hratio.symm
  have hsub := hslope1.sub hslope2
  rw [show M - M / 2 = M / 2 by ring] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0); field_simp [hx]

/-- **Boucheron's second comparison lemma (Lemma 3)**: on an open interval $I \ni 0$ with
$M > 0$ and $v > 0$, if $H$ and $G_0$ are $C^2$ on $I$ with
$H(0) = H'(0) = G_0(0) = G_0'(0) = 0$, $G_0''(0) = M$, $1 + a G_0'(\lambda) > 0$,
$a H'(\lambda) + v > 0$,
$M(\lambda G_0'(\lambda) - G_0(\lambda)) = \rho_0(\lambda)(a G_0'(\lambda) + 1)$,
$M(\lambda H'(\lambda) - H(\lambda)) \leq \rho(\lambda)(a H'(\lambda) + v)$, and
$\rho(\lambda) \leq \rho_0(\lambda)$ on $I$, then $H(\lambda) \leq v\,G_0(\lambda)$ for all
$\lambda \in I$. -/
theorem boucheron_second_comparison {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI0 : (0 : ℝ) ∈ I) {a M v : ℝ} (hM : 0 < M) (hv : 0 < v)
    {ρ ρ₀ H G₀ : ℝ → ℝ}
    (hH_c2 : ContDiffOn ℝ 2 H I) (hH0 : H 0 = 0) (hH'0 : deriv H 0 = 0)
    (hH_ode : ∀ lam ∈ I, M * (lam * deriv H lam - H lam) ≤ ρ lam * (a * deriv H lam + v))
    (hH_pos : ∀ lam ∈ I, 0 < a * deriv H lam + v)
    (hG₀_c2 : ContDiffOn ℝ 2 G₀ I) (hG₀0 : G₀ 0 = 0) (hG₀'0 : deriv G₀ 0 = 0)
    (hG₀''0 : deriv (deriv G₀) 0 = M)
    (hG₀_pos : ∀ lam ∈ I, 0 < 1 + a * deriv G₀ lam)
    (hG₀_ode : ∀ lam ∈ I, M * (lam * deriv G₀ lam - G₀ lam) = ρ₀ lam * (a * deriv G₀ lam + 1))
    (hρ_le : ∀ lam ∈ I, ρ lam ≤ ρ₀ lam) :
    ∀ lam ∈ I, H lam ≤ v * G₀ lam := by
  have hH_c1 : ContDiffOn ℝ 1 H I := hH_c2.of_le (by norm_num)
  have hG₀_c1 : ContDiffOn ℝ 1 G₀ I := hG₀_c2.of_le (by norm_num)
  let f : ℝ → ℝ := fun lam ↦ lam + a * G₀ lam
  have hf_c1 : ContDiffOn ℝ 1 f I := contDiffOn_id.add (contDiffOn_const.mul hG₀_c1)
  have hf_deriv : ∀ lam ∈ I, HasDerivAt f (1 + a * deriv G₀ lam) lam := fun lam hlam ↦
    ((hasDerivAt_id lam).add
      ((hasDerivAt_of_contDiffOn_one hI_open hG₀_c1 hlam).const_mul a)).congr_deriv (by ring)
  have hf_deriv_eq : ∀ lam ∈ I, deriv f lam = 1 + a * deriv G₀ lam :=
    fun lam hlam ↦ (hf_deriv lam hlam).deriv
  have hf0 : f 0 = 0 := by simp [f, hG₀0]
  have hf'0 : 0 < deriv f 0 := by simp [hf_deriv_eq 0 hI0, hG₀'0]
  have hf'_ne : ∀ lam ∈ I, lam ≠ 0 → deriv f lam ≠ 0 := fun lam hlam _ ↦ by
    rw [hf_deriv_eq lam hlam]; exact (hG₀_pos lam hlam).ne'
  have hf_mono : MonotoneOn f I := monotoneOn_of_deriv_nonneg hI_conv hf_c1.continuousOn
    ((hf_c1.differentiableOn one_ne_zero).mono interior_subset) fun lam hlam ↦ by
      rw [hf_deriv_eq lam (interior_subset hlam)]; exact (hG₀_pos lam (interior_subset hlam)).le
  have hf_ne : ∀ lam ∈ I, lam ≠ 0 → f lam ≠ 0 := fun lam hlam hne ↦
    hne.lt_or_gt.elim (fun h ↦ (f_neg_of_neg_of_mem hI_conv hI0 hf_mono hf_c1 hf0 hf'_ne hlam h).ne)
      (fun h ↦ (f_pos_of_pos_of_mem hI_conv hI0 hf_mono hf_c1 hf0 hf'_ne hlam h).ne')
  let g : ℝ → ℝ := fun lam ↦
    if lam = 0 then v * (M / 2) else v * (lam * deriv G₀ lam - G₀ lam) / f lam ^ 2
  have hg_tendsto0 : Tendsto (fun lam ↦ v * (lam * deriv G₀ lam - G₀ lam) / f lam ^ 2)
      (𝓝[≠] 0) (𝓝 (v * (M / 2))) := by
    have hnum := tendsto_div_sq_half_second_deriv hI_open hI0 hG₀_c2 hG₀0 hG₀'0 hG₀''0
    have hf_s := (hf_deriv 0 hI0).tendsto_slope_zero
    simp only [hf0, sub_zero, hG₀'0, mul_zero, add_zero, zero_add, smul_eq_mul] at hf_s
    have hden : Tendsto (fun lam : ℝ ↦ (f lam / lam) ^ 2) (𝓝[≠] 0) (𝓝 1) := by
      simpa using (hf_s.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0); field_simp [hx])).pow 2
    have hlim := (hnum.div hden one_ne_zero).const_mul v; rw [div_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_and.mpr
      ⟨nhdsWithin_le_nhds (hI_open.mem_nhds hI0), self_mem_nhdsWithin⟩] with x hx
    have hfx : f x ≠ 0 := hf_ne x hx.1 hx.2
    simp only [Pi.div_apply]; field_simp [hx.2, hfx]; exact mul_div_cancel_left₀ _ hx.2
  have hg_cont : ContinuousOn g I := by
    have hG₀'_c1 : ContDiffOn ℝ 1 (deriv G₀) I :=
      ((contDiffOn_succ_iff_deriv_of_isOpen hI_open).mp hG₀_c2).2.2
    exact continuousOn_ite_zero_of_tendsto hI_open
      ((continuousOn_const.mul ((continuousOn_id.mul (hG₀'_c1.continuousOn.mono sdiff_subset)).sub
        (hG₀_c1.continuousOn.mono sdiff_subset))).div
        ((hf_c1.continuousOn.mono sdiff_subset).pow 2)
        fun y hy ↦ pow_ne_zero 2 (hf_ne y hy.1 (Set.mem_sdiff_singleton.mp hy).2))
      hg_tendsto0
  have hode_f : ∀ lam ∈ I, f lam * deriv H lam - deriv f lam * H lam ≤ f lam ^ 2 * g lam := by
    intro lam hlam
    rcases eq_or_ne lam 0 with rfl | hlam0
    · simp [f, hf0, hH0, g]
    · have hrhs : f lam ^ 2 * g lam = v * (lam * deriv G₀ lam - G₀ lam) := by
        simp only [g, hlam0, ↓reduceIte]
        exact mul_div_cancel₀ _ (pow_ne_zero 2 (hf_ne lam hlam hlam0))
      rw [hrhs, hf_deriv_eq lam hlam]
      have h1 : M * (lam * deriv H lam - H lam) ≤ ρ₀ lam * (a * deriv H lam + v) :=
        (hH_ode lam hlam).trans (mul_le_mul_of_nonneg_right (hρ_le lam hlam) (hH_pos lam hlam).le)
      have h2 := mul_le_mul_of_nonneg_left h1
        (by linarith [hG₀_pos lam hlam] : 0 ≤ a * deriv G₀ lam + 1)
      have h3 : (a * deriv G₀ lam + 1) * (ρ₀ lam * (a * deriv H lam + v)) =
          M * ((lam * deriv G₀ lam - G₀ lam) * (a * deriv H lam + v)) := by
        calc (a * deriv G₀ lam + 1) * (ρ₀ lam * (a * deriv H lam + v))
            = (ρ₀ lam * (a * deriv G₀ lam + 1)) * (a * deriv H lam + v) := by ring
          _ = M * (lam * deriv G₀ lam - G₀ lam) * (a * deriv H lam + v) := by
              rw [← hG₀_ode lam hlam]
          _ = M * ((lam * deriv G₀ lam - G₀ lam) * (a * deriv H lam + v)) := by ring
      rw [h3, ← mul_assoc, mul_comm (a * deriv G₀ lam + 1) M, mul_assoc] at h2
      have h4 := le_of_mul_le_mul_left h2 hM; dsimp only [f]; linarith
  have hcomp := boucheron_ode_comparison hI_open hI_conv hI0 hf_mono hf_c1 hf0 hf'0 hf'_ne
    hg_cont hH_c1 hH0 hH'0 hode_f
  let w : ℝ → ℝ := fun x ↦ if x = 0 then 0 else v * (G₀ x / f x)
  have hw_tendsto0 : Tendsto (fun x ↦ v * (G₀ x / f x)) (𝓝[≠] 0) (𝓝 0) := by
    have hG₀_s := (hasDerivAt_of_contDiffOn_one hI_open hG₀_c1 hI0).tendsto_slope_zero
    have hf_s := (hf_deriv 0 hI0).tendsto_slope_zero
    simp only [hf0, hG₀0, sub_zero, hG₀'0, mul_zero, add_zero, zero_add, smul_eq_mul] at hf_s hG₀_s
    have hdiv := (hG₀_s.div hf_s one_ne_zero).const_mul v; rw [zero_div, mul_zero] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
    simp only [Pi.div_apply]; field_simp [hx]
  have hw_cont : ContinuousOn w I := continuousOn_ite_zero_of_tendsto hI_open
    ((continuousOn_const (c := v)).mul
      ((hG₀_c1.continuousOn.mono sdiff_subset).div
        (hf_c1.continuousOn.mono sdiff_subset)
        fun y hy ↦ hf_ne y hy.1 (Set.mem_sdiff_singleton.mp hy).2)) hw_tendsto0
  have hw_deriv : ∀ x ∈ I, x ≠ 0 → HasDerivAt w (g x) x := by
    intro x hx hx0
    have hdiv := ((hasDerivAt_of_contDiffOn_one hI_open hG₀_c1 hx).div
      (hf_deriv x hx) (hf_ne x hx hx0)).const_mul v
    have heq : ∀ᶠ y in 𝓝 x, w y = v * (G₀ y / f y) :=
      Filter.mem_of_superset ((hI_open.sdiff isClosed_singleton).mem_nhds ⟨hx, hx0⟩) fun y hy ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hy.2
    refine (hdiv.congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [g, hx0, ↓reduceIte, f]; have hfx := hf_ne x hx hx0; field_simp [hfx]; ring
  have hw_eq_int := eq_integral_zero_of_hasDerivAt_on_Ioo hI_open hI_conv hI0 hg_cont hw_cont
    (by simp [w]) hw_deriv
  intro lam hlam
  have hle := hcomp lam hlam; rw [hw_eq_int lam hlam] at hle
  rcases eq_or_ne lam 0 with rfl | hlam0
  · simp [hH0, hG₀0]
  · have hflam := hf_ne lam hlam hlam0
    have hfw : f lam * w lam = v * G₀ lam := by
      simp only [w, hlam0, ↓reduceIte]
      calc f lam * (v * (G₀ lam / f lam)) = v * (f lam * (G₀ lam / f lam)) := by ring
        _ = v * G₀ lam := by rw [mul_div_cancel₀ _ hflam]
    linarith

end BoucheronComparison

/-! ### 2. Parametric Sub-Gamma Cumulant Family -/

section ParametricFamily

/-- Parametric sub-Gamma cumulant-generating upper bound
$G_\gamma(\lambda) = \frac{M \lambda^2}{2(1 - \gamma \lambda M / 2)}$. -/
@[expose] noncomputable def scaledSubGammaCGF (M gamma lam : ℝ) : ℝ :=
  M * lam ^ 2 / (2 * (1 - gamma * lam * M / 2))

/-- Function-level unfolding of `scaledSubGammaCGF`. -/
theorem scaledSubGammaCGF_def :
    scaledSubGammaCGF = fun M gamma lam ↦ M * lam ^ 2 / (2 * (1 - gamma * lam * M / 2)) := rfl

/-- Pointwise evaluation of `scaledSubGammaCGF`. -/
@[simp, grind =]
theorem scaledSubGammaCGF_apply (M gamma lam : ℝ) :
    scaledSubGammaCGF M gamma lam = M * lam ^ 2 / (2 * (1 - gamma * lam * M / 2)) := rfl

/-- Denominator polynomial $D_\gamma(\lambda) =
$4\bigl(1 + \lambda M(a - \gamma) + \frac{M \gamma \lambda^2}{4}(M \gamma - M a)\bigr)$. -/
@[expose] noncomputable def denomParam (M a gamma lam : ℝ) : ℝ :=
  4 * (1 + lam * M * (a - gamma) + M * gamma * lam ^ 2 / 4 * (M * gamma - M * a))

/-- Function-level unfolding of `denomParam`. -/
theorem denomParam_def :
    denomParam = fun M a gamma lam ↦
      4 * (1 + lam * M * (a - gamma) + M * gamma * lam ^ 2 / 4 * (M * gamma - M * a)) := rfl

/-- Pointwise evaluation of `denomParam`. -/
@[simp, grind =]
theorem denomParam_apply (M a gamma lam : ℝ) :
    denomParam M a gamma lam =
      4 * (1 + lam * M * (a - gamma) + M * gamma * lam ^ 2 / 4 * (M * gamma - M * a)) := rfl

/-- Rational comparison kernel
$\rho_\gamma(\lambda) = \frac{2 M^2 \lambda^2}{D_\gamma(\lambda)}$. -/
@[expose] noncomputable def rhoParam (M a gamma lam : ℝ) : ℝ :=
  2 * M ^ 2 * lam ^ 2 / denomParam M a gamma lam

/-- Function-level unfolding of `rhoParam`. -/
theorem rhoParam_def :
    rhoParam = fun M a gamma lam ↦ 2 * M ^ 2 * lam ^ 2 / denomParam M a gamma lam := rfl

/-- Pointwise evaluation of `rhoParam`. -/
@[simp, grind =]
theorem rhoParam_apply (M a gamma lam : ℝ) :
    rhoParam M a gamma lam = 2 * M ^ 2 * lam ^ 2 / denomParam M a gamma lam := rfl

/-- `scaledSubGammaCGF M gamma` vanishes at $\lambda = 0$. -/
theorem scaledSubGammaCGF_zero (M gamma : ℝ) :
    scaledSubGammaCGF M gamma 0 = 0 := by
  simp [scaledSubGammaCGF]

private lemma scaledSubGammaCGF_den_ne_zero {M gamma lam : ℝ} (h : M * gamma * lam ≠ 2) :
    2 * (1 - gamma * lam * M / 2) ≠ 0 := by
  rw [show 2 * (1 - gamma * lam * M / 2) = 2 - M * gamma * lam by ring]
  exact sub_ne_zero.mpr h.symm

/-- First derivative of `scaledSubGammaCGF M gamma` whenever $M \gamma \lambda \neq 2$. -/
theorem hasDerivAt_scaledSubGammaCGF (M gamma lam : ℝ) (h : M * gamma * lam ≠ 2) :
    HasDerivAt (scaledSubGammaCGF M gamma)
      (M * lam * (4 - M * gamma * lam) / (M * gamma * lam - 2) ^ 2) lam := by
  have hnum : HasDerivAt (fun t : ℝ ↦ M * t ^ 2) (2 * M * lam) lam :=
    ((hasDerivAt_pow 2 lam).const_mul M).congr_deriv (by simp; ring)
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * (1 - gamma * t * M / 2)) (-M * gamma) lam := by
    have h1 : HasDerivAt (fun t : ℝ ↦ gamma * t * M / 2) (M * gamma / 2) lam :=
      ((((hasDerivAt_id lam).const_mul gamma).mul_const M).div_const 2).congr_deriv
        (by ring)
    exact (((hasDerivAt_const lam (1 : ℝ)).sub h1).const_mul 2).congr_deriv (by ring)
  refine (hnum.div hden (scaledSubGammaCGF_den_ne_zero h)).congr_deriv ?_
  have hden_ne := scaledSubGammaCGF_den_ne_zero h
  have hsq_ne : (M * gamma * lam - 2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr h)
  field_simp [hden_ne, hsq_ne]; ring

/-- `deriv` evaluation of `scaledSubGammaCGF M gamma` whenever $M \gamma \lambda \neq 2$. -/
theorem deriv_scaledSubGammaCGF (M gamma lam : ℝ) (h : M * gamma * lam ≠ 2) :
    deriv (scaledSubGammaCGF M gamma) lam =
      M * lam * (4 - M * gamma * lam) / (M * gamma * lam - 2) ^ 2 :=
  (hasDerivAt_scaledSubGammaCGF M gamma lam h).deriv

/-- First derivative of `scaledSubGammaCGF M gamma` at $\lambda = 0$ is $0$. -/
@[simp]
theorem deriv_scaledSubGammaCGF_zero (M gamma : ℝ) :
    deriv (scaledSubGammaCGF M gamma) 0 = 0 := by
  rw [deriv_scaledSubGammaCGF M gamma 0 (by norm_num)]; simp

/-- Second derivative of `scaledSubGammaCGF M gamma` at $\lambda = 0$ is $M$. -/
@[simp]
theorem deriv_deriv_scaledSubGammaCGF_zero (M gamma : ℝ) :
    deriv (deriv (scaledSubGammaCGF M gamma)) 0 = M := by
  let g₁ : ℝ → ℝ := fun t ↦ M * t * (4 - M * gamma * t) / (M * gamma * t - 2) ^ 2
  have hopen : IsOpen {t : ℝ | M * gamma * t ≠ 2} :=
    isOpen_ne.preimage (continuous_const.mul continuous_id)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), deriv (scaledSubGammaCGF M gamma) t = g₁ t :=
    Filter.mem_of_superset (hopen.mem_nhds (by simp)) fun t ht ↦
      deriv_scaledSubGammaCGF M gamma t ht
  have hnum : HasDerivAt (fun t : ℝ ↦ M * t * (4 - M * gamma * t)) (4 * M) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ M * t) M 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul M).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ 4 - M * gamma * t) (-M * gamma) 0 :=
      ((hasDerivAt_const (0 : ℝ) (4 : ℝ)).sub
        ((hasDerivAt_id (0 : ℝ)).const_mul (M * gamma))).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ (M * gamma * t - 2) ^ 2) (-4 * M * gamma) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ M * gamma * t - 2) (M * gamma) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul (M * gamma)).sub_const 2).congr_deriv (by ring)
    have h2 := (hasDerivAt_pow 2 (M * gamma * (0 : ℝ) - 2)).comp (0 : ℝ) h1
    exact h2.congr_deriv (by simp only [mul_zero, zero_sub, Nat.cast_ofNat]; ring)
  exact ((hnum.div hden (by norm_num)).congr_deriv (by ring)).congr_of_eventuallyEq hev |>.deriv

/-- `scaledSubGammaCGF M gamma` is $C^2$ on any open set avoiding $M \gamma \lambda = 2$. -/
theorem contDiffOn_scaledSubGammaCGF {I : Set ℝ} (hI_open : IsOpen I)
    (M gamma : ℝ) (h : ∀ lam ∈ I, M * gamma * lam ≠ 2) :
    ContDiffOn ℝ 2 (scaledSubGammaCGF M gamma) I := by
  have h2 : (2 : WithTop ℕ∞) = 1 + 1 := rfl
  rw [h2, contDiffOn_succ_iff_deriv_of_isOpen hI_open]
  refine ⟨fun lam hlam ↦ ((hasDerivAt_scaledSubGammaCGF M gamma lam
      (h lam hlam)).differentiableAt).differentiableWithinAt,
    fun h ↦ absurd h (by decide), ?_⟩
  have hg₁_c1 : ContDiffOn ℝ 1
      (fun t ↦ M * t * (4 - M * gamma * t) / (M * gamma * t - 2) ^ 2) I :=
    ((contDiffOn_const.mul contDiffOn_id).mul
      (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id))).div
      (((contDiffOn_const.mul contDiffOn_id).sub contDiffOn_const).pow 2)
      fun lam hlam ↦ pow_ne_zero 2 (sub_ne_zero.mpr (h lam hlam))
  exact hg₁_c1.congr fun lam hlam ↦ deriv_scaledSubGammaCGF M gamma lam (h lam hlam)

/-- Exact factorization
$1 + a G_\gamma'(\lambda) = \frac{D_\gamma(\lambda)}{(M\gamma\lambda - 2)^2}$. -/
theorem one_add_mul_deriv_scaledSubGammaCGF (M a gamma lam : ℝ) (h : M * gamma * lam ≠ 2) :
    1 + a * deriv (scaledSubGammaCGF M gamma) lam =
      denomParam M a gamma lam / (M * gamma * lam - 2) ^ 2 := by
  have hsq : (M * gamma * lam - 2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr h)
  calc 1 + a * deriv (scaledSubGammaCGF M gamma) lam
      = ((M * gamma * lam - 2) ^ 2 + a * (M * lam * (4 - M * gamma * lam))) /
          (M * gamma * lam - 2) ^ 2 := by
        rw [deriv_scaledSubGammaCGF M gamma lam h, ← mul_div_assoc, one_add_div hsq]
    _ = denomParam M a gamma lam / (M * gamma * lam - 2) ^ 2 := by
        dsimp only [denomParam]; ring

/-- Positivity of $1 + a G_\gamma'(\lambda)$ from $D_\gamma(\lambda) > 0$. -/
theorem one_add_mul_deriv_scaledSubGammaCGF_pos (M a gamma lam : ℝ)
    (h : M * gamma * lam ≠ 2) (hD : 0 < denomParam M a gamma lam) :
    0 < 1 + a * deriv (scaledSubGammaCGF M gamma) lam := by
  rw [one_add_mul_deriv_scaledSubGammaCGF M a gamma lam h]
  exact div_pos hD (sq_pos_of_ne_zero (sub_ne_zero.mpr h))

/-- Exact differential equation $M(\lambda G_\gamma'(\lambda) - G_\gamma(\lambda)) =
$\rho_\gamma(\lambda)(a G_\gamma'(\lambda) + 1)$. -/
theorem scaledSubGammaCGF_ode (M a gamma lam : ℝ)
    (h : M * gamma * lam ≠ 2) (hD : denomParam M a gamma lam ≠ 0) :
    M * (lam * deriv (scaledSubGammaCGF M gamma) lam - scaledSubGammaCGF M gamma lam) =
      rhoParam M a gamma lam * (a * deriv (scaledSubGammaCGF M gamma) lam + 1) := by
  have h1 : a * deriv (scaledSubGammaCGF M gamma) lam + 1 =
      denomParam M a gamma lam / (M * gamma * lam - 2) ^ 2 := by
    linarith [one_add_mul_deriv_scaledSubGammaCGF M a gamma lam h]
  rw [h1, deriv_scaledSubGammaCGF M gamma lam h]
  dsimp only [scaledSubGammaCGF, rhoParam]
  have hsq : (M * gamma * lam - 2) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr h)
  rw [show 2 * (1 - gamma * lam * M / 2) = -(M * gamma * lam - 2) by ring]
  field_simp [hsq, hD]; ring

end ParametricFamily

/-! ### 3. Rational Upper Bound on $\psi(-x)$ -/

section RationalPsiBound

/-- Rational upper bound $\psi(-x) \leq \frac{x^2}{2(1 + x / 3)}$ for all $x > -3$. -/
theorem psi_neg_le_sq_div_two_mul_one_add_third {x : ℝ} (hx : -3 < x) :
    psi (-x) ≤ x ^ 2 / (2 * (1 + x / 3)) := by
  have hden : 0 < 2 * (1 + x / 3) := by linarith
  rw [le_div_iff₀ hden]
  let k : ℝ → ℝ := fun t ↦ (t - 2) * Real.exp t + t + 2
  have hk_deriv : ∀ t : ℝ, HasDerivAt k ((t - 1) * Real.exp t + 1) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s - 2) 1 t := (hasDerivAt_id t).sub_const 2
    exact (((h1.mul (Real.hasDerivAt_exp t)).add (hasDerivAt_id t)).add_const
      (2 : ℝ)).congr_deriv (by ring)
  have hk_mono : Monotone k := monotone_of_deriv_nonneg
    (fun t ↦ (hk_deriv t).differentiableAt) fun t ↦ by
      rw [(hk_deriv t).deriv]
      have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
      rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos t).ne'] at hmul; linarith
  have hk0 : k 0 = 0 := by simp [k]
  let h : ℝ → ℝ := fun t ↦ t ^ 2 - 2 * (1 + t / 3) * (Real.exp (-t) + t - 1)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h ((2 / 3) * Real.exp (-t) * k t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * (1 + s / 3)) (2 / 3) t :=
      ((((hasDerivAt_id t).div_const 3).const_add (1 : ℝ)).const_mul 2).congr_deriv
        (by ring)
    have hexp_neg : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) + s - 1) (-Real.exp (-t) + 1) t :=
      ((hexp_neg.add (hasDerivAt_id t)).sub_const 1).congr_deriv (by ring)
    refine (h1.sub (h2.mul h3)).congr_deriv ?_
    dsimp only [k]
    have hprod : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc 2 * t - (2 / 3 * (Real.exp (-t) + t - 1) + 2 * (1 + t / 3) * (-Real.exp (-t) + 1))
        = (2 / 3) * (t - 2) * (Real.exp (-t) * Real.exp t) + (2 / 3) * (t + 2) * Real.exp (-t) := by
            rw [hprod]; ring
      _ = 2 / 3 * Real.exp (-t) * ((t - 2) * Real.exp t + t + 2) := by ring
  have hh0 : h 0 = 0 := by simp [h]
  have hh_nonneg : 0 ≤ h x := by
    rcases le_total 0 x with hx0 | hx0
    · exact hh0 ▸ monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht; rw [(hh_deriv t).deriv]
          exact mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (hk0 ▸ hk_mono ht.le))
        le_rfl hx0 hx0
    · exact hh0 ▸ antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Iic] at ht; rw [(hh_deriv t).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (Real.exp_pos _).le)
            (hk0 ▸ hk_mono ht.le))
        hx0 le_rfl hx0
  dsimp only [h] at hh_nonneg; simp only [psi_apply]; linarith

end RationalPsiBound

end Papers.arxiv_2509_22375
