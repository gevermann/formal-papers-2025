/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Boetius, Abdelrahman Abdelnaby, Ashok
   Kumar, Stefan Leue, Abdalla Swikir, Fares J. Abu-Dakka, "Stable Robot Motions on Manifolds:
   Learning Lyapunov-Constrained Neural Manifold ODEs", arXiv:2510.05707 (v1),
   https://arxiv.org/abs/2510.05707. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05707.Defs
public import Mathlib.Geometry.Manifold.Riemannian.Basic

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Geometry.Manifold.MFDeriv.Curve

/-!
# Lyapunov Stability on Riemannian Manifolds

This module formalizes Lyapunov exponential decay and quasi-global stability criteria on
Riemannian manifolds from Boetius et al., `arXiv:2510.05707v1` (Section 3.2, Theorem 1), under
standard Lean axioms using canonical `Mathlib`, `TauCeti`, and `PaperLib` interfaces.

## Main declarations

* `Papers.arxiv_2510_05707.lyapunov_le_exp_of_isMIntegralCurveOn_Icc`,
  `Papers.arxiv_2510_05707.lyapunov_le_exp_of_isMIntegralCurveOn`:
  exponential decay `V (ξ t) ≤ V (ξ 0) * Real.exp (-α * t)` along manifold integral curves.
* `Papers.arxiv_2510_05707.dist_le_of_lyapunov_decay_Icc`,
  `Papers.arxiv_2510_05707.dist_le_of_lyapunov_decay`:
  distance decay with rate `α / p` and overshoot `(c₂ / c₁) ^ (1 / p)` from power bounds.
* `Papers.arxiv_2510_05707.lyapunov_isQuasiGloballyStableWith`,
  `Papers.arxiv_2510_05707.lyapunov_isQuasiGloballyStable`,
  `Papers.arxiv_2510_05707.lyapunov_isAlphaExpStable`,
  `Papers.arxiv_2510_05707.lyapunov_isAlphaExpStable_of_p_le_one`:
  everywhere-differentiable manifold Lyapunov stability theorem (with repaired rate `α / p`,
  and literal rate `α` when `p ≤ 1`).
* `Papers.arxiv_2510_05707.avoid_singularity_of_isLocalMax`,
  `Papers.arxiv_2510_05707.lyapunov_isQuasiGloballyStableWith_of_singularity`,
  `Papers.arxiv_2510_05707.lyapunov_isAlphaExpStable_of_singularity`:
  extension to continuous Lyapunov functions differentiable off a finite singular locus of
  positive local maxima, automatically avoided by all forward trajectories starting outside it.
* `Papers.arxiv_2510_05707.avoid_singularity_of_locallyLipschitz`,
  `Papers.arxiv_2510_05707.lyapunov_isQuasiGloballyStableWith_of_locallyLipschitz`:
  singularity avoidance and quasi-global stability on Riemannian manifolds where `f = 0` on
  `E_sing` and `V` is locally Lipschitz around `E_sing` (without local-maximum assumptions).

## Source correspondence

* `root.tex` (`arXiv:2510.05707v1`):
  * Section 3.2: `lyapunov_isQuasiGloballyStableWith`,
    `lyapunov_isQuasiGloballyStable`, `lyapunov_isAlphaExpStable`,
    `lyapunov_isAlphaExpStable_of_p_le_one`, and the singular-locus extension for manifolds with
    cut loci.
-/

public section

noncomputable section

open Bundle Manifold Metric Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_05707

/-! ### 1. ODE Lyapunov Decay Along Integral Curves -/

section DecayEstimates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- Exponential decay of a scalar Lyapunov function along an integral curve on `[0, T]`,
requiring differentiability and the Lie-derivative bound only on `[0, T)`. -/
theorem lyapunov_le_exp_of_isMIntegralCurveOn_Icc
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : (x : M) → TangentSpace I x} {V : M → ℝ} {ξ : ℝ → M} {α T : ℝ}
    (hT : 0 ≤ T) (hξ : IsMIntegralCurveOn ξ f (Icc 0 T))
    (hcont : ContinuousOn (V ∘ ξ) (Icc 0 T))
    (hdiff : ∀ t ∈ Ico 0 T, MDifferentiableAt I 𝓘(ℝ) V (ξ t))
    (hdec : ∀ t ∈ Ico 0 T, lieDeriv I f V (ξ t) ≤ -α * V (ξ t)) :
    ∀ t ∈ Icc 0 T, V (ξ t) ≤ V (ξ 0) * Real.exp (-α * t) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (α * t) * V (ξ t)
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (Continuous.continuousOn (by fun_prop)).mul hcont
  have hg_deriv : ∀ s ∈ interior (Icc 0 T), HasDerivWithinAt g
      (α * Real.exp (α * s) * V (ξ s) + Real.exp (α * s) * lieDeriv I f V (ξ s))
      (interior (Icc 0 T)) s := by
    intro s hs
    have hs' : s ∈ Ioo 0 T := by simpa [interior_Icc] using hs
    have hs_icc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs'
    have hs_ico : s ∈ Ico 0 T := Ioo_subset_Ico_self hs'
    have hVξ : HasDerivWithinAt (V ∘ ξ) (lieDeriv I f V (ξ s)) (interior (Icc 0 T)) s :=
      (hasDerivWithinAt_comp_of_isMIntegralCurveOn hξ hs_icc (hdiff s hs_ico)).mono
        interior_subset
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (α * t)) (α * Real.exp (α * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul α).exp
    exact hexp.hasDerivWithinAt.mul hVξ
  have hg_nonpos : ∀ s ∈ interior (Icc 0 T),
      α * Real.exp (α * s) * V (ξ s) + Real.exp (α * s) * lieDeriv I f V (ξ s) ≤ 0 := by
    intro s hs
    have hs' : s ∈ Ioo 0 T := by simpa [interior_Icc] using hs
    have hfac : α * Real.exp (α * s) * V (ξ s) + Real.exp (α * s) * lieDeriv I f V (ξ s) =
        Real.exp (α * s) * (lieDeriv I f V (ξ s) + α * V (ξ s)) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (by linarith [hdec s (Ioo_subset_Ico_self hs')])
  have h_anti : AntitoneOn g (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg_cont hg_deriv hg_nonpos
  intro t ht
  have hgt : Real.exp (α * t) * V (ξ t) ≤ V (ξ 0) := by
    simpa [g] using h_anti ⟨le_rfl, hT⟩ ht ht.1
  calc V (ξ t)
      = Real.exp (-α * t) * (Real.exp (α * t) * V (ξ t)) := by
          rw [← mul_assoc, ← Real.exp_add]
          simp
    _ ≤ Real.exp (-α * t) * V (ξ 0) :=
          mul_le_mul_of_nonneg_left hgt (Real.exp_pos _).le
    _ = V (ξ 0) * Real.exp (-α * t) := mul_comm _ _

/-- Exponential decay of a scalar Lyapunov function along a forward integral curve on `[0, ∞)`. -/
theorem lyapunov_le_exp_of_isMIntegralCurveOn
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : (x : M) → TangentSpace I x} {V : M → ℝ} {ξ : ℝ → M} {α : ℝ}
    (hξ : IsMIntegralCurveOn ξ f (Ici 0))
    (hcont : ContinuousOn (V ∘ ξ) (Ici 0))
    (hdiff : ∀ t ≥ 0, MDifferentiableAt I 𝓘(ℝ) V (ξ t))
    (hdec : ∀ t ≥ 0, lieDeriv I f V (ξ t) ≤ -α * V (ξ t)) :
    ∀ t ≥ 0, V (ξ t) ≤ V (ξ 0) * Real.exp (-α * t) := by
  intro t ht
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (V ∘ ξ) (lieDeriv I f V (ξ s)) (Ici s) s := fun s hs ↦
    (hasDerivWithinAt_comp_of_isMIntegralCurveOn hξ hs (hdiff s hs)).mono
      (Ici_subset_Ici.mpr hs)
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hcont hderiv hdec ht

private lemma dist_le_of_lyapunov_le_exp
    {M : Type*} [PseudoMetricSpace M] {V : M → ℝ} {x₀ y x_e : M} {α c₁ c₂ p t : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p)
    (hlow : c₁ * dist y x_e ^ p ≤ V y)
    (hup : V x₀ ≤ c₂ * dist x₀ x_e ^ p)
    (hdec : V y ≤ V x₀ * Real.exp (-α * t)) :
    dist y x_e ≤ (c₂ / c₁) ^ (1 / p) * Real.exp (-(α / p) * t) * dist x₀ x_e := by
  have hpow : dist y x_e ^ p ≤ (c₂ / c₁) * Real.exp (-α * t) * dist x₀ x_e ^ p := by
    have h1 : c₁ * dist y x_e ^ p ≤ c₂ * dist x₀ x_e ^ p * Real.exp (-α * t) :=
      hlow.trans (hdec.trans (mul_le_mul_of_nonneg_right hup (Real.exp_pos _).le))
    rw [← le_div_iff₀' hc₁] at h1
    refine h1.trans_eq ?_
    ring
  have hpow_rhs : ((c₂ / c₁) ^ (1 / p) * Real.exp (-(α / p) * t) * dist x₀ x_e) ^ p =
      (c₂ / c₁) * Real.exp (-α * t) * dist x₀ x_e ^ p := by
    rw [Real.mul_rpow (by positivity) dist_nonneg,
      Real.mul_rpow (by positivity) (Real.exp_pos _).le]
    rw [one_div, Real.rpow_inv_rpow (div_pos hc₂ hc₁).le hp.ne']
    rw [← Real.exp_mul]
    have hexp : -(α / p) * t * p = -α * t := by
      field_simp [hp.ne']
    rw [hexp]
  exact (Real.rpow_le_rpow_iff dist_nonneg (by positivity) hp).mp (hpow.trans_eq hpow_rhs.symm)

/-- Distance decay along an integral curve on `[0, T]` from power-type Lyapunov bounds
`c₁ * dist x x_e ^ p ≤ V x ≤ c₂ * dist x x_e ^ p`. -/
theorem dist_le_of_lyapunov_decay_Icc
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : (x : M) → TangentSpace I x} {V : M → ℝ} {ξ : ℝ → M} {x_e : M} {α c₁ c₂ p T : ℝ}
    (hT : 0 ≤ T) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p)
    (hξ : IsMIntegralCurveOn ξ f (Icc 0 T))
    (hcont : ContinuousOn (V ∘ ξ) (Icc 0 T))
    (hdiff : ∀ t ∈ Ico 0 T, MDifferentiableAt I 𝓘(ℝ) V (ξ t))
    (hdec : ∀ t ∈ Ico 0 T, lieDeriv I f V (ξ t) ≤ -α * V (ξ t))
    (hlow : ∀ x, c₁ * dist x x_e ^ p ≤ V x)
    (hup : ∀ x, V x ≤ c₂ * dist x x_e ^ p) :
    ∀ t ∈ Icc 0 T,
      dist (ξ t) x_e ≤ (c₂ / c₁) ^ (1 / p) * Real.exp (-(α / p) * t) * dist (ξ 0) x_e := by
  have hVdec := lyapunov_le_exp_of_isMIntegralCurveOn_Icc hT hξ hcont hdiff hdec
  intro t ht
  exact dist_le_of_lyapunov_le_exp hc₁ hc₂ hp (hlow (ξ t)) (hup (ξ 0)) (hVdec t ht)

/-- Distance decay along a forward integral curve on `[0, ∞)` from power-type Lyapunov bounds
`c₁ * dist x x_e ^ p ≤ V x ≤ c₂ * dist x x_e ^ p`. -/
theorem dist_le_of_lyapunov_decay
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {f : (x : M) → TangentSpace I x} {V : M → ℝ} {ξ : ℝ → M} {x_e : M} {α c₁ c₂ p : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p)
    (hξ : IsMIntegralCurveOn ξ f (Ici 0))
    (hcont : ContinuousOn (V ∘ ξ) (Ici 0))
    (hdiff : ∀ t ≥ 0, MDifferentiableAt I 𝓘(ℝ) V (ξ t))
    (hdec : ∀ t ≥ 0, lieDeriv I f V (ξ t) ≤ -α * V (ξ t))
    (hlow : ∀ x, c₁ * dist x x_e ^ p ≤ V x)
    (hup : ∀ x, V x ≤ c₂ * dist x x_e ^ p) :
    ∀ t ≥ 0,
      dist (ξ t) x_e ≤ (c₂ / c₁) ^ (1 / p) * Real.exp (-(α / p) * t) * dist (ξ 0) x_e := by
  have hVdec := lyapunov_le_exp_of_isMIntegralCurveOn hξ hcont hdiff hdec
  intro t ht
  exact dist_le_of_lyapunov_le_exp hc₁ hc₂ hp (hlow (ξ t)) (hup (ξ 0)) (hVdec t ht)

end DecayEstimates

/-! ### 2. Everywhere-Differentiable Manifold Lyapunov Stability -/

section GlobalLyapunov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Quantitative quasi-global stability from a globally differentiable Lyapunov function with
power-type distance bounds (`V x_e = 0` and `0 < V x` for `x ≠ x_e` follow from `hlow` and
`hup`): the sharp decay rate is `α / p` with overshoot `(c₂ / c₁) ^ (1 / p)`. -/
theorem lyapunov_isQuasiGloballyStableWith
    {f : (x : M) → TangentSpace I x} {V : M → ℝ} {x_e : M} {E_set : Set M} {α c₁ c₂ p : ℝ}
    (heq : IsEquilibriumPoint I f x_e) (hE : E_set.Finite)
    (hV : MDifferentiable I 𝓘(ℝ) V)
    (hα : 0 ≤ α) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p)
    (hlow : ∀ x, c₁ * dist x x_e ^ p ≤ V x)
    (hup : ∀ x, V x ≤ c₂ * dist x x_e ^ p)
    (hdec : ∀ x, lieDeriv I f V x ≤ -α * V x) :
    IsQuasiGloballyStableWith I f x_e E_set (α / p) ((c₂ / c₁) ^ (1 / p)) := by
  rw [isQuasiGloballyStableWith_def]
  refine ⟨heq, hE, div_nonneg hα hp.le, Real.rpow_pos_of_pos (div_pos hc₂ hc₁) _, ?_⟩
  intro x₀ _ ξ h0 hξ t ht
  have hcont : ContinuousOn (V ∘ ξ) (Ici 0) :=
    hV.continuous.comp_continuousOn hξ.continuousOn
  have hdist := dist_le_of_lyapunov_decay hc₁ hc₂ hp hξ hcont (fun s _ ↦ hV (ξ s))
    (fun s _ ↦ hdec (ξ s)) hlow hup t ht
  simpa [h0] using hdist

/-- Quasi-global stability from a globally differentiable Lyapunov function with power-type
distance bounds. -/
theorem lyapunov_isQuasiGloballyStable
    {f : (x : M) → TangentSpace I x} {V : M → ℝ} {x_e : M} {α c₁ c₂ p : ℝ}
    (heq : IsEquilibriumPoint I f x_e) (hV : MDifferentiable I 𝓘(ℝ) V)
    (hα : 0 ≤ α) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p)
    (hlow : ∀ x, c₁ * dist x x_e ^ p ≤ V x)
    (hup : ∀ x, V x ≤ c₂ * dist x x_e ^ p)
    (hdec : ∀ x, lieDeriv I f V x ≤ -α * V x) :
    IsQuasiGloballyStable I f x_e := by
  rw [isQuasiGloballyStable_iff]
  exact ⟨∅, α / p, (c₂ / c₁) ^ (1 / p),
    lyapunov_isQuasiGloballyStableWith heq finite_empty hV hα hc₁ hc₂ hp hlow hup hdec⟩

/-- `(α / p)`-exponential stability from a globally differentiable Lyapunov function with
power-type distance bounds and `0 < α`. -/
theorem lyapunov_isAlphaExpStable
    {f : (x : M) → TangentSpace I x} {V : M → ℝ} {x_e : M} {α c₁ c₂ p : ℝ}
    (heq : IsEquilibriumPoint I f x_e) (hV : MDifferentiable I 𝓘(ℝ) V)
    (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p)
    (hlow : ∀ x, c₁ * dist x x_e ^ p ≤ V x)
    (hup : ∀ x, V x ≤ c₂ * dist x x_e ^ p)
    (hdec : ∀ x, lieDeriv I f V x ≤ -α * V x) :
    IsAlphaExpStable I f x_e (α / p) := by
  rw [isAlphaExpStable_iff]
  refine ⟨div_pos hα hp, ∅, (c₂ / c₁) ^ (1 / p), ?_⟩
  exact lyapunov_isQuasiGloballyStableWith heq finite_empty hV hα.le hc₁ hc₂ hp hlow hup hdec

/-- When `p ≤ 1`, a globally differentiable Lyapunov function with power-type distance bounds
certifies literal `α`-exponential stability. -/
theorem lyapunov_isAlphaExpStable_of_p_le_one
    {f : (x : M) → TangentSpace I x} {V : M → ℝ} {x_e : M} {α c₁ c₂ p : ℝ}
    (heq : IsEquilibriumPoint I f x_e) (hV : MDifferentiable I 𝓘(ℝ) V)
    (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p) (hp1 : p ≤ 1)
    (hlow : ∀ x, c₁ * dist x x_e ^ p ≤ V x)
    (hup : ∀ x, V x ≤ c₂ * dist x x_e ^ p)
    (hdec : ∀ x, lieDeriv I f V x ≤ -α * V x) :
    IsAlphaExpStable I f x_e α := by
  rw [isAlphaExpStable_iff]
  have hstab := lyapunov_isQuasiGloballyStableWith heq finite_empty hV hα.le hc₁ hc₂ hp
    hlow hup hdec
  have hrate : α ≤ α / p := (le_div_iff₀ hp).mpr (mul_le_of_le_one_right hα.le hp1)
  exact ⟨hα, ∅, (c₂ / c₁) ^ (1 / p), hstab.mono_rate hα.le hrate⟩

end GlobalLyapunov

/-! ### 3. Singular-Locus Extension and Local-Maximum Avoidance -/

section SingularLocus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Forward integral curves starting outside a finite singular locus `E_sing` of positive local
maxima of a continuous Lyapunov function `V` (differentiable with `lieDeriv ≤ -α * V`, `α > 0`,
off `E_sing`) can never enter `E_sing`. -/
theorem avoid_singularity_of_isLocalMax
    {f : (x : M) → TangentSpace I x} {V : M → ℝ} {E_sing : Set M} {α : ℝ}
    (hα : 0 < α) (hE : E_sing.Finite) (hVcont : Continuous V)
    (hVoff : ∀ x ∉ E_sing, MDifferentiableAt I 𝓘(ℝ) V x ∧ lieDeriv I f V x ≤ -α * V x)
    (hEmax : ∀ z ∈ E_sing, 0 < V z ∧ ∀ᶠ y in 𝓝 z, V y ≤ V z)
    {x₀ : M} (hx₀ : x₀ ∉ E_sing) {ξ : ℝ → M} (h0 : ξ 0 = x₀)
    (hξ : IsMIntegralCurveOn ξ f (Ici 0)) :
    ∀ t ≥ 0, ξ t ∉ E_sing := by
  intro t ht hmem
  let S : Set ℝ := Ici 0 ∩ ξ ⁻¹' E_sing
  have hS_ne : S.Nonempty := ⟨t, ht, hmem⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
  have hS_closed : IsClosed S :=
    hξ.continuousOn.preimage_isClosed_of_isClosed isClosed_Ici hE.isClosed
  let tstar : ℝ := sInf S
  have htstar : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htstar_nonneg : 0 ≤ tstar := htstar.1
  have htstar_mem : ξ tstar ∈ E_sing := htstar.2
  have htstar_ne : tstar ≠ 0 := fun h ↦ hx₀ (by simpa [h, h0] using htstar_mem)
  have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_nonneg htstar_ne.symm
  have h_avoid : ∀ s ∈ Ico 0 tstar, ξ s ∉ E_sing := fun s hs hsmem ↦
    not_le_of_gt hs.2 (csInf_le hS_bdd ⟨hs.1, hsmem⟩)
  have hξ_at : ContinuousAt ξ tstar :=
    (hξ.continuousOn tstar htstar_nonneg).continuousAt (Ici_mem_nhds htstar_pos)
  have hV_pos : 0 < V (ξ tstar) := (hEmax (ξ tstar) htstar_mem).1
  have hV_locmax : ∀ᶠ y in 𝓝 (ξ tstar), V y ≤ V (ξ tstar) := (hEmax (ξ tstar) htstar_mem).2
  have h_ev : ∀ᶠ s in 𝓝 tstar, 0 < V (ξ s) ∧ V (ξ s) ≤ V (ξ tstar) :=
    ((hVcont.continuousAt.comp hξ_at).eventually (Ioi_mem_nhds hV_pos)).and
      (hξ_at.eventually hV_locmax)
  obtain ⟨ε, hε, hε_ball⟩ := Metric.mem_nhds_iff.mp h_ev
  let δ : ℝ := min (ε / 2) (tstar / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos htstar_pos)
  have hδ_lt_tstar : δ < tstar := (min_le_right _ _).trans_lt (half_lt_self htstar_pos)
  have hδ_lt_eps : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let D : Set ℝ := Icc (tstar - δ) tstar
  have hD_sub_Ici : D ⊆ Ici 0 := fun s hs ↦ by
    change 0 ≤ s
    linarith [hs.1, hδ_lt_tstar]
  have hD_sub_ball : D ⊆ Metric.ball tstar ε := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
    linarith [hs.1, hδ_lt_eps]
  have hD_cont : ContinuousOn (V ∘ ξ) D :=
    hVcont.comp_continuousOn (hξ.continuousOn.mono hD_sub_Ici)
  have hD_deriv : ∀ s ∈ interior D,
      HasDerivWithinAt (V ∘ ξ) (lieDeriv I f V (ξ s)) (interior D) s := by
    intro s hs
    have hs' : s ∈ Ioo (tstar - δ) tstar := by simpa [D, interior_Icc] using hs
    have hs_ico : s ∈ Ico 0 tstar := ⟨by linarith [hs'.1, hδ_lt_tstar], hs'.2⟩
    have hdiff : MDifferentiableAt I 𝓘(ℝ) V (ξ s) := (hVoff (ξ s) (h_avoid s hs_ico)).1
    exact (hasDerivWithinAt_comp_of_isMIntegralCurveOn hξ hs_ico.1 hdiff).mono
      (interior_subset.trans hD_sub_Ici)
  have hD_neg : ∀ s ∈ interior D, lieDeriv I f V (ξ s) < 0 := by
    intro s hs
    have hs' : s ∈ Ioo (tstar - δ) tstar := by simpa [D, interior_Icc] using hs
    have hs_ico : s ∈ Ico 0 tstar := ⟨by linarith [hs'.1, hδ_lt_tstar], hs'.2⟩
    have hdec := (hVoff (ξ s) (h_avoid s hs_ico)).2
    have hVs_pos : 0 < V (ξ s) := (hε_ball (hD_sub_ball (interior_subset hs))).1
    linarith [mul_pos hα hVs_pos]
  have h_anti : StrictAntiOn (V ∘ ξ) D :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hD_cont hD_deriv hD_neg
  have h_lt : V (ξ tstar) < V (ξ (tstar - δ)) :=
    h_anti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
  have h_le : V (ξ (tstar - δ)) ≤ V (ξ tstar) :=
    (hε_ball (hD_sub_ball ⟨le_rfl, by linarith⟩)).2
  linarith

/-- Quantitative quasi-global stability for a continuous Lyapunov function differentiable off a
finite singular locus `E_sing` of positive local maxima (`V x_e = 0` and `0 < V x` for `x ≠ x_e`
follow from `hlow` and `hup`). -/
theorem lyapunov_isQuasiGloballyStableWith_of_singularity
    {f : (x : M) → TangentSpace I x} {V : M → ℝ} {x_e : M} {E_sing : Set M} {α c₁ c₂ p : ℝ}
    (heq : IsEquilibriumPoint I f x_e) (hE : E_sing.Finite) (hVcont : Continuous V)
    (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p)
    (hVoff : ∀ x ∉ E_sing, MDifferentiableAt I 𝓘(ℝ) V x ∧ lieDeriv I f V x ≤ -α * V x)
    (hEmax : ∀ z ∈ E_sing, 0 < V z ∧ ∀ᶠ y in 𝓝 z, V y ≤ V z)
    (hlow : ∀ x, c₁ * dist x x_e ^ p ≤ V x)
    (hup : ∀ x, V x ≤ c₂ * dist x x_e ^ p) :
    IsQuasiGloballyStableWith I f x_e E_sing (α / p) ((c₂ / c₁) ^ (1 / p)) := by
  rw [isQuasiGloballyStableWith_def]
  refine ⟨heq, hE, div_nonneg hα.le hp.le, Real.rpow_pos_of_pos (div_pos hc₂ hc₁) _, ?_⟩
  intro x₀ hx₀ ξ h0 hξ t ht
  have h_avoid : ∀ s ≥ 0, ξ s ∉ E_sing :=
    avoid_singularity_of_isLocalMax hα hE hVcont hVoff hEmax hx₀ h0 hξ
  have hcont : ContinuousOn (V ∘ ξ) (Ici 0) :=
    hVcont.comp_continuousOn hξ.continuousOn
  have hdist := dist_le_of_lyapunov_decay hc₁ hc₂ hp hξ hcont
    (fun s hs ↦ (hVoff (ξ s) (h_avoid s hs)).1)
    (fun s hs ↦ (hVoff (ξ s) (h_avoid s hs)).2)
    hlow hup t ht
  simpa [h0] using hdist

/-- `(α / p)`-exponential stability for a continuous Lyapunov function differentiable off a finite
singular locus `E_sing` of positive local maxima. -/
theorem lyapunov_isAlphaExpStable_of_singularity
    {f : (x : M) → TangentSpace I x} {V : M → ℝ} {x_e : M} {E_sing : Set M} {α c₁ c₂ p : ℝ}
    (heq : IsEquilibriumPoint I f x_e) (hE : E_sing.Finite) (hVcont : Continuous V)
    (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p)
    (hVoff : ∀ x ∉ E_sing, MDifferentiableAt I 𝓘(ℝ) V x ∧ lieDeriv I f V x ≤ -α * V x)
    (hEmax : ∀ z ∈ E_sing, 0 < V z ∧ ∀ᶠ y in 𝓝 z, V y ≤ V z)
    (hlow : ∀ x, c₁ * dist x x_e ^ p ≤ V x)
    (hup : ∀ x, V x ≤ c₂ * dist x x_e ^ p) :
    IsAlphaExpStable I f x_e (α / p) := by
  rw [isAlphaExpStable_iff]
  exact ⟨div_pos hα hp, E_sing, (c₂ / c₁) ^ (1 / p),
    lyapunov_isQuasiGloballyStableWith_of_singularity heq hE hVcont hα hc₁ hc₂ hp hVoff hEmax
      hlow hup⟩

/-- Quasi-global stability for a continuous Lyapunov function differentiable off a finite singular
locus `E_sing` of positive local maxima. -/
theorem lyapunov_isQuasiGloballyStable_of_singularity
    {f : (x : M) → TangentSpace I x} {V : M → ℝ} {x_e : M} {E_sing : Set M} {α c₁ c₂ p : ℝ}
    (heq : IsEquilibriumPoint I f x_e) (hE : E_sing.Finite) (hVcont : Continuous V)
    (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p)
    (hVoff : ∀ x ∉ E_sing, MDifferentiableAt I 𝓘(ℝ) V x ∧ lieDeriv I f V x ≤ -α * V x)
    (hEmax : ∀ z ∈ E_sing, 0 < V z ∧ ∀ᶠ y in 𝓝 z, V y ≤ V z)
    (hlow : ∀ x, c₁ * dist x x_e ^ p ≤ V x)
    (hup : ∀ x, V x ≤ c₂ * dist x x_e ^ p) :
    IsQuasiGloballyStable I f x_e :=
  (lyapunov_isAlphaExpStable_of_singularity heq hE hVcont hα hc₁ hc₂ hp hVoff hEmax hlow
    hup).isQuasiGloballyStable

/-- When `p ≤ 1`, a continuous Lyapunov function differentiable off a finite singular locus
`E_sing` of positive local maxima certifies literal `α`-exponential stability. -/
theorem lyapunov_isAlphaExpStable_of_p_le_one_of_singularity
    {f : (x : M) → TangentSpace I x} {V : M → ℝ} {x_e : M} {E_sing : Set M} {α c₁ c₂ p : ℝ}
    (heq : IsEquilibriumPoint I f x_e) (hE : E_sing.Finite) (hVcont : Continuous V)
    (hα : 0 < α) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p) (hp1 : p ≤ 1)
    (hVoff : ∀ x ∉ E_sing, MDifferentiableAt I 𝓘(ℝ) V x ∧ lieDeriv I f V x ≤ -α * V x)
    (hEmax : ∀ z ∈ E_sing, 0 < V z ∧ ∀ᶠ y in 𝓝 z, V y ≤ V z)
    (hlow : ∀ x, c₁ * dist x x_e ^ p ≤ V x)
    (hup : ∀ x, V x ≤ c₂ * dist x x_e ^ p) :
    IsAlphaExpStable I f x_e α := by
  rw [isAlphaExpStable_iff]
  have hstab := lyapunov_isQuasiGloballyStableWith_of_singularity heq hE hVcont hα hc₁ hc₂ hp
    hVoff hEmax hlow hup
  have hrate : α ≤ α / p := (le_div_iff₀ hp).mpr (mul_le_of_le_one_right hα.le hp1)
  exact ⟨hα, E_sing, (c₂ / c₁) ^ (1 / p), hstab.mono_rate hα.le hrate⟩

/-- On a Riemannian manifold, forward integral curves starting outside a finite singular locus
`E_sing` where `f z = 0` (`z ∈ E_sing`) and `V` is locally Lipschitz (`V z > 0`, `α > 0`,
`L_f V ≤ -α V` off `E_sing`) never hit `E_sing`: in an extended chart at a putative first hitting
time `tstar`, `f(ξ tstar) = 0` yields `(extChartAt ∘ ξ)'(tstar) = 0`, contradicting the MVT slope
`≤ -α V(z) / 2 < 0` on `(tstar - δ, tstar)`. -/
theorem avoid_singularity_of_locallyLipschitz
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {f : (x : M) → TangentSpace I x} {V : M → ℝ} {E_sing : Set M} {α : ℝ}
    (hα : 0 < α) (hE : E_sing.Finite) (hf_zero : ∀ z ∈ E_sing, f z = 0)
    (hVlip : ∀ z ∈ E_sing, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L V (Metric.ball z r))
    (hVoff : ∀ x ∉ E_sing, MDifferentiableAt I 𝓘(ℝ) V x ∧ lieDeriv I f V x ≤ -α * V x)
    (hEpos : ∀ z ∈ E_sing, 0 < V z)
    {x₀ : M} (hx₀ : x₀ ∉ E_sing) {ξ : ℝ → M} (h0 : ξ 0 = x₀)
    (hξ : IsMIntegralCurveOn ξ f (Ici 0)) :
    ∀ t ≥ 0, ξ t ∉ E_sing := by
  intro t ht hmem
  let S : Set ℝ := Ici 0 ∩ ξ ⁻¹' E_sing
  have hS_ne : S.Nonempty := ⟨t, ht, hmem⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
  have hS_closed : IsClosed S :=
    hξ.continuousOn.preimage_isClosed_of_isClosed isClosed_Ici hE.isClosed
  let tstar : ℝ := sInf S
  have htstar : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htstar_nonneg : 0 ≤ tstar := htstar.1
  have htstar_mem : ξ tstar ∈ E_sing := htstar.2
  have htstar_ne : tstar ≠ 0 := fun h ↦ hx₀ (by simpa [h, h0] using htstar_mem)
  have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar_nonneg htstar_ne.symm
  have h_avoid : ∀ s ∈ Ico 0 tstar, ξ s ∉ E_sing := fun s hs hsmem ↦
    not_le_of_gt hs.2 (csInf_le hS_bdd ⟨hs.1, hsmem⟩)
  let z : M := ξ tstar
  have hV_pos : 0 < V z := hEpos z htstar_mem
  obtain ⟨r, hr_pos, L_V, hL_V⟩ := hVlip z htstar_mem
  have hV_at : ContinuousAt V z :=
    hL_V.continuousOn.continuousAt (Metric.ball_mem_nhds z hr_pos)
  obtain ⟨C_ch, _, hC_ch⟩ := eventually_riemannianEDist_le_edist_extChartAt I z
  have hξ_at_tstar : IsMIntegralCurveAt ξ f tstar :=
    hξ.isMIntegralCurveAt (Ici_mem_nhds htstar_pos)
  have hξ_cont : ContinuousAt ξ tstar :=
    (hξ.continuousOn tstar htstar_nonneg).continuousAt (Ici_mem_nhds htstar_pos)
  have hchart_raw :=
    TauCeti.Manifold.hasDerivAt_extChartAt_comp_curve hξ_at_tstar.hasMFDerivAt
  have hchart0 : HasDerivAt ((extChartAt I z) ∘ ξ) 0 tstar := by
    refine hchart_raw.congr_deriv ?_
    change f (ξ tstar) = 0
    exact hf_zero z htstar_mem
  let den : ℝ := 4 * (((L_V : ℝ) + 1) * ((C_ch : ℝ) + 1))
  have hden_pos : 0 < den := by positivity
  let η : ℝ := (α * V z) / den
  have hη_pos : 0 < η := div_pos (mul_pos hα hV_pos) hden_pos
  have hchart_o := (hasDerivAt_iff_isLittleO.mp hchart0).bound hη_pos
  have hchart_ev :
      ∀ᶠ s in 𝓝 tstar, ‖extChartAt I z (ξ s) - extChartAt I z z‖ ≤ η * |s - tstar| := by
    filter_upwards [hchart_o] with s hs
    simpa [Function.comp_apply, z, Real.norm_eq_abs] using hs
  have hdist_ev : ∀ᶠ s in 𝓝 tstar,
      dist (ξ s) z ≤ (C_ch : ℝ) * ‖extChartAt I z (ξ s) - extChartAt I z z‖ := by
    filter_upwards [hξ_cont.eventually hC_ch] with s hs
    rw [dist_comm, dist_edist, IsRiemannianManifold.out (I := I) z (ξ s)]
    have hfin : (C_ch : ℝ≥0∞) * edist (extChartAt I z z) (extChartAt I z (ξ s)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)
    have htr := ENNReal.toReal_mono hfin hs
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← dist_edist, dist_comm, dist_eq_norm] at htr
    exact htr
  have hV_half : ∀ᶠ s in 𝓝 tstar, V z / 2 ≤ V (ξ s) :=
    (hV_at.comp hξ_cont).eventually (Ici_mem_nhds (half_lt_self hV_pos))
  have hball_ev : ∀ᶠ s in 𝓝 tstar, ξ s ∈ Metric.ball z r :=
    hξ_cont.eventually (Metric.ball_mem_nhds z hr_pos)
  have hall : ∀ᶠ s in 𝓝 tstar,
      ξ s ∈ Metric.ball z r ∧ V z / 2 ≤ V (ξ s) ∧
        dist (ξ s) z ≤ (C_ch : ℝ) * ‖extChartAt I z (ξ s) - extChartAt I z z‖ ∧
        ‖extChartAt I z (ξ s) - extChartAt I z z‖ ≤ η * |s - tstar| :=
    hball_ev.and (hV_half.and (hdist_ev.and hchart_ev))
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp hall
  let δ : ℝ := min (ε / 2) (tstar / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε_pos) (half_pos htstar_pos)
  have hδ_lt_tstar : δ < tstar := (min_le_right _ _).trans_lt (half_lt_self htstar_pos)
  have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε_pos)
  let a : ℝ := tstar - δ
  have ha_pos : 0 < a := sub_pos.mpr hδ_lt_tstar
  have ha_ball : a ∈ Metric.ball tstar ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
    linarith
  have hcont_Icc : ContinuousOn (V ∘ ξ) (Icc a tstar) := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · exact (hV_at.comp hξ_cont).continuousWithinAt
    · have hs_ico : s ∈ Ico 0 tstar := ⟨by linarith [hs.1, ha_pos], hs_lt⟩
      have hs_pos : 0 < s := by linarith [hs.1, ha_pos]
      have hξ_at_s : ContinuousAt ξ s :=
        (hξ.continuousOn s hs_ico.1).continuousAt (Ici_mem_nhds hs_pos)
      have hV_at_s : ContinuousAt V (ξ s) :=
        (hVoff (ξ s) (h_avoid s hs_ico)).1.continuousAt
      exact (hV_at_s.comp hξ_at_s).continuousWithinAt
  have hderiv_Ioo :
      ∀ s ∈ Ioo a tstar, HasDerivAt (V ∘ ξ) (lieDeriv I f V (ξ s)) s := by
    intro s hs
    have hs_ico : s ∈ Ico 0 tstar := ⟨by linarith [hs.1, ha_pos], hs.2⟩
    have hs_pos : 0 < s := by linarith [hs.1, ha_pos]
    have hξ_at_s : IsMIntegralCurveAt ξ f s :=
      hξ.isMIntegralCurveAt (Ici_mem_nhds hs_pos)
    exact hasDerivAt_comp_of_isMIntegralCurveAt hξ_at_s (hVoff (ξ s) (h_avoid s hs_ico)).1
  obtain ⟨c, hc_mem, hc_slope⟩ :=
    exists_hasDerivAt_eq_slope (V ∘ ξ) (fun s ↦ lieDeriv I f V (ξ s))
      (by linarith : a < tstar) hcont_Icc hderiv_Ioo
  have hc_ico : c ∈ Ico 0 tstar := ⟨by linarith [hc_mem.1, ha_pos], hc_mem.2⟩
  have hc_ball : c ∈ Metric.ball tstar ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hc_mem.2.le)]
    linarith [hc_mem.1, hδ_lt_ε]
  have hVc_half : V z / 2 ≤ V (ξ c) := (hε_ball hc_ball).2.1
  have hdec_c : lieDeriv I f V (ξ c) ≤ -α * V (ξ c) := (hVoff (ξ c) (h_avoid c hc_ico)).2
  have hslope_le : (V z - V (ξ a)) / δ ≤ -(α * V z / 2) := by
    have hsub : tstar - a = δ := by simp [a]
    change lieDeriv I f V (ξ c) = (V z - V (ξ a)) / (tstar - a) at hc_slope
    rw [hsub] at hc_slope
    linarith [mul_le_mul_of_nonneg_left hVc_half hα.le]
  have hlow_diff : (α * V z / 2) * δ ≤ V (ξ a) - V z := by
    have hmul := (div_le_iff₀ hδ_pos).mp hslope_le
    linarith
  have hLip_a : V (ξ a) - V z ≤ (L_V : ℝ) * dist (ξ a) z := by
    have h1 := hL_V.dist_le_mul (ξ a) (hε_ball ha_ball).1 z (Metric.mem_ball_self hr_pos)
    rw [Real.dist_eq] at h1
    exact (le_abs_self _).trans h1
  have hdist_a : dist (ξ a) z ≤ (C_ch : ℝ) * (η * δ) := by
    have hda := (hε_ball ha_ball).2.2.1
    have hca := (hε_ball ha_ball).2.2.2
    have habs : |a - tstar| = δ := by
      simp [a, abs_of_nonpos (by linarith : -δ ≤ 0)]
    rw [habs] at hca
    exact hda.trans (mul_le_mul_of_nonneg_left hca C_ch.coe_nonneg)
  have hup_diff : V (ξ a) - V z ≤ (α * V z / 4) * δ := by
    have h1 : V (ξ a) - V z ≤ ((L_V : ℝ) * (C_ch : ℝ)) * η * δ := by
      calc V (ξ a) - V z ≤ (L_V : ℝ) * dist (ξ a) z := hLip_a
        _ ≤ (L_V : ℝ) * ((C_ch : ℝ) * (η * δ)) :=
            mul_le_mul_of_nonneg_left hdist_a L_V.coe_nonneg
        _ = ((L_V : ℝ) * (C_ch : ℝ)) * η * δ := by ring
    have hcoeff : ((L_V : ℝ) * (C_ch : ℝ)) * η ≤ α * V z / 4 := by
      have hlc : (L_V : ℝ) * (C_ch : ℝ) ≤ ((L_V : ℝ) + 1) * ((C_ch : ℝ) + 1) := by
        nlinarith [L_V.coe_nonneg, C_ch.coe_nonneg]
      have hcalc : (((L_V : ℝ) + 1) * ((C_ch : ℝ) + 1)) * η = α * V z / 4 := by
        dsimp [η, den]
        have hpos1 : ((L_V : ℝ) + 1) * ((C_ch : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hpos1]
      exact (mul_le_mul_of_nonneg_right hlc hη_pos.le).trans_eq hcalc
    exact h1.trans (mul_le_mul_of_nonneg_right hcoeff hδ_pos.le)
  have hpos_prod : 0 < α * V z * δ := by positivity
  linarith

private lemma lyapunov_le_of_nonpos_of_finite_singularity
    {f : (x : M) → TangentSpace I x} {V : M → ℝ} {E_sing : Set M} {ξ : ℝ → M} {t : ℝ}
    (hE : E_sing.Finite) (hVcont : Continuous V)
    (hVoff : ∀ x ∉ E_sing, MDifferentiableAt I 𝓘(ℝ) V x ∧ lieDeriv I f V x ≤ 0)
    (hξ : IsMIntegralCurveOn ξ f (Ici 0)) (ht : 0 ≤ t) :
    V (ξ t) ≤ V (ξ 0) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact le_rfl
  by_contra! hlt
  let δ : ℝ := (V (ξ t) - V (ξ 0)) / (2 * t)
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlt) (by positivity)
  let h : ℝ → ℝ := fun u ↦ V (ξ u) - δ * u
  have hh_cont : ContinuousOn h (Icc 0 t) :=
    (hVcont.comp_continuousOn (hξ.continuousOn.mono fun _ (hs : _ ∈ Icc 0 t) ↦ hs.1)).sub
      (continuous_const.mul continuous_id).continuousOn
  obtain ⟨u_max, hu_max_mem, hu_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ht_pos.le⟩ hh_cont
  let Mval : ℝ := h u_max
  let K : Set ℝ := Icc 0 t ∩ h ⁻¹' {Mval}
  have hK_closed : IsClosed K :=
    hh_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hK_ne : K.Nonempty := ⟨u_max, hu_max_mem, rfl⟩
  have hK_bdd : BddBelow K := ⟨0, fun _ hs ↦ hs.1.1⟩
  let u₁ : ℝ := sInf K
  have hu₁_mem : u₁ ∈ K := hK_closed.csInf_mem hK_ne hK_bdd
  have hu₁_icc : u₁ ∈ Icc 0 t := hu₁_mem.1
  have hu₁_eq : h u₁ = Mval := hu₁_mem.2
  have h0_lt_ht : h 0 < h t := by
    have hδt : δ * t = (V (ξ t) - V (ξ 0)) / 2 := by
      dsimp [δ]
      field_simp [ht_pos.ne']
    have ht_eq : h t = (V (ξ t) + V (ξ 0)) / 2 := by
      dsimp [h]
      linarith
    have h0_eq : h 0 = V (ξ 0) := by
      simp [h]
    linarith
  have hu₁_ne : u₁ ≠ 0 := by
    intro h0
    have hle_t : h t ≤ Mval := hu_max ⟨ht_pos.le, le_rfl⟩
    rw [← hu₁_eq, h0] at hle_t
    linarith
  have hu₁_pos : 0 < u₁ := lt_of_le_of_ne hu₁_icc.1 hu₁_ne.symm
  have h_strict_lt : ∀ u ∈ Ico 0 u₁, h u < h u₁ := by
    intro u hu
    have hu_icc : u ∈ Icc 0 t := ⟨hu.1, hu.2.le.trans hu₁_icc.2⟩
    have hle : h u ≤ h u₁ := hu₁_eq ▸ hu_max hu_icc
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have huK : u ∈ K := ⟨hu_icc, heq.trans hu₁_eq⟩
    exact not_le_of_gt hu.2 (csInf_le hK_bdd huK)
  have hξ_ne : ∀ u ∈ Ico 0 u₁, ξ u ≠ ξ u₁ := by
    intro u hu heq
    have hlt' := h_strict_lt u hu
    have hgt' : h u₁ < h u := by
      dsimp only [h]
      rw [heq]
      nlinarith [hu.2]
    linarith
  let E' : Set M := E_sing \ {ξ u₁}
  have hE'_closed : IsClosed E' := (hE.subset sdiff_subset).isClosed
  have hξu₁_notMem : ξ u₁ ∉ E' := fun hmem ↦ hmem.2 rfl
  have hξ_at_u₁ : ContinuousAt ξ u₁ :=
    (hξ.continuousOn u₁ hu₁_icc.1).continuousAt (Ici_mem_nhds hu₁_pos)
  have hev : ∀ᶠ u in 𝓝 u₁, ξ u ∉ E' :=
    hξ_at_u₁.eventually (hE'_closed.isOpen_compl.mem_nhds hξu₁_notMem)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hev
  let u₀ : ℝ := max 0 (u₁ - r / 2)
  have hu₀_nonneg : 0 ≤ u₀ := le_max_left _ _
  have hu₀_lt : u₀ < u₁ := max_lt hu₁_pos (by linarith)
  have h_avoid : ∀ u ∈ Ioo u₀ u₁, ξ u ∉ E_sing := by
    intro u hu hmem
    have hu_ico : u ∈ Ico 0 u₁ := ⟨hu₀_nonneg.trans hu.1.le, hu.2⟩
    have hu_ball : u ∈ Metric.ball u₁ r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2.le)]
      have hru : u₁ - r / 2 ≤ u := (le_max_right 0 (u₁ - r / 2)).trans hu.1.le
      linarith
    exact hr_ball hu_ball ⟨hmem, hξ_ne u hu_ico⟩
  have hcont_sub : ContinuousOn (V ∘ ξ) (Icc u₀ u₁) :=
    hVcont.comp_continuousOn (hξ.continuousOn.mono fun _ hs ↦ hu₀_nonneg.trans hs.1)
  have hderiv_sub :
      ∀ u ∈ Ioo u₀ u₁, HasDerivAt (V ∘ ξ) (lieDeriv I f V (ξ u)) u := by
    intro u hu
    have hu_pos : 0 < u := hu₀_nonneg.trans_lt hu.1
    have hξ_at_u : IsMIntegralCurveAt ξ f u := hξ.isMIntegralCurveAt (Ici_mem_nhds hu_pos)
    exact hasDerivAt_comp_of_isMIntegralCurveAt hξ_at_u (hVoff (ξ u) (h_avoid u hu)).1
  obtain ⟨c, hc_mem, hc_slope⟩ :=
    exists_hasDerivAt_eq_slope (V ∘ ξ) (fun u ↦ lieDeriv I f V (ξ u)) hu₀_lt hcont_sub
      hderiv_sub
  have hdec_c : lieDeriv I f V (ξ c) ≤ 0 := (hVoff (ξ c) (h_avoid c hc_mem)).2
  change lieDeriv I f V (ξ c) = (V (ξ u₁) - V (ξ u₀)) / (u₁ - u₀) at hc_slope
  have hdiff_pos : 0 < u₁ - u₀ := sub_pos.mpr hu₀_lt
  have hV_le : V (ξ u₁) ≤ V (ξ u₀) := by
    have hdiv : (V (ξ u₁) - V (ξ u₀)) / (u₁ - u₀) ≤ 0 := hc_slope ▸ hdec_c
    have hsub_le := (div_le_iff₀ hdiff_pos).mp hdiv
    linarith
  have hu₀_lt_h : h u₀ < h u₁ := h_strict_lt u₀ ⟨hu₀_nonneg, hu₀_lt⟩
  have hu₁_lt_h : h u₁ < h u₀ := by
    dsimp only [h]
    nlinarith
  linarith

/-- Quantitative quasi-global stability on a Riemannian manifold for a locally Lipschitz Lyapunov
function differentiable off a finite singular locus `E_sing` where `f = 0`, with no local-maximum
hypothesis on `E_sing` (`0 ≤ α`). -/
theorem lyapunov_isQuasiGloballyStableWith_of_locallyLipschitz
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {f : (x : M) → TangentSpace I x} {V : M → ℝ} {x_e : M} {E_sing : Set M} {α c₁ c₂ p : ℝ}
    (heq : IsEquilibriumPoint I f x_e) (hE : E_sing.Finite)
    (hf_zero : ∀ z ∈ E_sing, f z = 0)
    (hVlip : ∀ z ∈ E_sing, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L V (Metric.ball z r))
    (hα : 0 ≤ α) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hp : 0 < p)
    (hVoff : ∀ x ∉ E_sing, MDifferentiableAt I 𝓘(ℝ) V x ∧ lieDeriv I f V x ≤ -α * V x)
    (hEpos : ∀ z ∈ E_sing, 0 < V z)
    (hlow : ∀ x, c₁ * dist x x_e ^ p ≤ V x)
    (hup : ∀ x, V x ≤ c₂ * dist x x_e ^ p) :
    IsQuasiGloballyStableWith I f x_e E_sing (α / p) ((c₂ / c₁) ^ (1 / p)) := by
  rw [isQuasiGloballyStableWith_def]
  refine ⟨heq, hE, div_nonneg hα hp.le, Real.rpow_pos_of_pos (div_pos hc₂ hc₁) _, ?_⟩
  intro x₀ hx₀ ξ h0 hξ t ht
  rcases hα.eq_or_lt with rfl | hα_pos
  · have hVcont : Continuous V := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ E_sing
      · obtain ⟨r, hr, _, hL⟩ := hVlip x hx
        exact hL.continuousOn.continuousAt (Metric.ball_mem_nhds x hr)
      · exact (hVoff x hx).1.continuousAt
    have hVoff0 : ∀ x ∉ E_sing, MDifferentiableAt I 𝓘(ℝ) V x ∧ lieDeriv I f V x ≤ 0 :=
      fun x hx ↦ ⟨(hVoff x hx).1, by simpa using (hVoff x hx).2⟩
    have hVle : V (ξ t) ≤ V (ξ 0) :=
      lyapunov_le_of_nonpos_of_finite_singularity hE hVcont hVoff0 hξ ht
    have hdist := dist_le_of_lyapunov_le_exp hc₁ hc₂ hp (hlow (ξ t)) (hup (ξ 0)) (α := 0)
      (t := t) (by simpa using hVle)
    simpa [h0, zero_div] using hdist
  · have h_avoid : ∀ s ≥ 0, ξ s ∉ E_sing :=
      avoid_singularity_of_locallyLipschitz hα_pos hE hf_zero hVlip hVoff hEpos hx₀ h0 hξ
    have hcont : ContinuousOn (V ∘ ξ) (Ici 0) := fun s hs ↦
      ((hVoff (ξ s) (h_avoid s hs)).1.continuousAt).comp_continuousWithinAt (hξ.continuousOn s hs)
    have hdist := dist_le_of_lyapunov_decay hc₁ hc₂ hp hξ hcont
      (fun s hs ↦ (hVoff (ξ s) (h_avoid s hs)).1)
      (fun s hs ↦ (hVoff (ξ s) (h_avoid s hs)).2)
      hlow hup t ht
    simpa [h0] using hdist

end SingularLocus

end Papers.arxiv_2510_05707
