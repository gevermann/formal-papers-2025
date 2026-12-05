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

public import Papers.arxiv_2510_05707.LyapunovStability
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Stable Neural Manifold ODEs: Projection Inequality, Theorem 2, and `ℝ^3` Witness

This module formalizes the stability guarantee for Lyapunov-constrained Neural Manifold ODEs
(sNMODE) from Boetius et al., `arXiv:2510.05707v1` (Sections 4.1–4.2, Theorem 2), under
standard Lean axioms using canonical `Mathlib`, `TauCeti`, and `PaperLib` interfaces.

## Main declarations

* `Papers.arxiv_2510_05707.stableVectorField_equilibrium`,
  `Papers.arxiv_2510_05707.sNMODE_equilibrium`:
  equilibrium consistency `f(x_e) = 0` from `g(x_e) = 0` and `V(x_e) = 0`.
* `Papers.arxiv_2510_05707.lieDeriv_stableVectorField_eq`,
  `Papers.arxiv_2510_05707.lieDeriv_stableVectorField_le`:
  Lyapunov-projection Lie derivative identity and bound `\mathcal{L}_f V(x) ≤ -\alpha V(x)`.
* `Papers.arxiv_2510_05707.sNMODE_lyapunovCandidate_le_mul_dist_sq`:
  explicit quadratic upper bound on `lyapunovCandidate` via Lipschitz constants of `ι`, `H_net`,
  and `C`.
* `Papers.arxiv_2510_05707.sNMODE_isQuasiGloballyStableWith_global`,
  `Papers.arxiv_2510_05707.sNMODE_isQuasiGloballyStable_global`,
  `Papers.arxiv_2510_05707.sNMODE_isAlphaExpStable_global`,
  `Papers.arxiv_2510_05707.sNMODE_isQuasiGloballyStableWith_of_singularity`,
  `Papers.arxiv_2510_05707.sNMODE_isQuasiGloballyStable_of_singularity`,
  `Papers.arxiv_2510_05707.sNMODE_isAlphaExpStable_of_singularity`:
  Theorem 2 for globally differentiable Lyapunov functions and for
  manifolds with a finite singular locus `E_sing` (with repaired exponential rate `\alpha / 2`).
* `Papers.arxiv_2510_05707.sNMODE_r3_joint_witness`:
  joint non-vacuity witness on `ℝ^3` (`E_sing = ∅`, nonlinear base field and smooth convex `C`).

## Source correspondence

* `root.tex` (`arXiv:2510.05707v1`):
  * Section 4.1: `stableVectorField`
    equilibrium consistency and quadratic bounds.
  * Section 4.2: stability of
    sNMODEs with rate `\alpha / 2`.
-/

public section

noncomputable section

open Bundle Manifold Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold NNReal

namespace Papers.arxiv_2510_05707

/-! ### 1. Equilibrium, Lie-Derivative Projection Inequality, and Quadratic Bounds -/

section ProjectionAndBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- If `g x_e = 0` and `V x_e = 0`, then `x_e` is an equilibrium point of `stableVectorField`,
regardless of whether `x_e ∈ E_sing` or `mgradient I V x_e = 0`. -/
theorem stableVectorField_equilibrium
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {g : (x : M) → TangentSpace I x} {V : M → ℝ} {α : ℝ}
    {E_sing : Set M} [DecidablePred (· ∈ E_sing)] {x_e : M}
    (hg : g x_e = 0) (hV : V x_e = 0) :
    IsEquilibriumPoint I (stableVectorField I g V α E_sing) x_e := by
  rw [isEquilibriumPoint_iff]
  by_cases hx : x_e ∈ E_sing
  · exact stableVectorField_of_mem hx
  · rw [stableVectorField_of_notMem hx, hg, lieDeriv_apply, hg, inner_zero_right, hV]
    simp

/-- Equilibrium consistency for the sNMODE architecture: `x_e` is always an equilibrium point of
`stableVectorField I (baseVectorField I ι hι h x_e) (lyapunovCandidate ι F C ε x_e) α E_sing`. -/
theorem sNMODE_equilibrium
    {M E_amb E' : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [NormedAddCommGroup E_amb] [InnerProductSpace ℝ E_amb]
    (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (h : E_amb → E_amb) (F : E_amb → E') (C : E' → ℝ) (ε α : ℝ)
    (E_sing : Set M) [DecidablePred (· ∈ E_sing)] (x_e : M) :
    IsEquilibriumPoint I
      (stableVectorField I (baseVectorField I ι hι h x_e)
        (lyapunovCandidate ι F C ε x_e) α E_sing) x_e :=
  stableVectorField_equilibrium (baseVectorField_self ι hι h x_e)
    (lyapunovCandidate_self ι F C ε x_e)

/-- Exact Lie-derivative projection formula off `E_sing` whenever `mgradient I V x ≠ 0`:
`\mathcal{L}_f V(x) = \mathcal{L}_g V(x) - \max(0, \mathcal{L}_g V(x) + \alpha V(x))`. -/
theorem lieDeriv_stableVectorField_eq
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {g : (x : M) → TangentSpace I x} {V : M → ℝ} {α : ℝ}
    {E_sing : Set M} [DecidablePred (· ∈ E_sing)] {x : M}
    (hx : x ∉ E_sing) (hgrad : TauCeti.Manifold.mgradient I V x ≠ 0) :
    lieDeriv I (stableVectorField I g V α E_sing) V x =
      lieDeriv I g V x - max 0 (lieDeriv I g V x + α * V x) := by
  rw [lieDeriv_apply, stableVectorField_of_notMem hx, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, ← lieDeriv_apply]
  have hnorm : ‖TauCeti.Manifold.mgradient I V x‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hgrad)
  rw [div_mul_cancel₀ _ hnorm]

/-- Lyapunov-projection inequality off `E_sing` whenever `mgradient I V x ≠ 0`:
`\mathcal{L}_f V(x) ≤ -\alpha V(x)`. -/
theorem lieDeriv_stableVectorField_le
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {g : (x : M) → TangentSpace I x} {V : M → ℝ} {α : ℝ}
    {E_sing : Set M} [DecidablePred (· ∈ E_sing)] {x : M}
    (hx : x ∉ E_sing) (hgrad : TauCeti.Manifold.mgradient I V x ≠ 0) :
    lieDeriv I (stableVectorField I g V α E_sing) V x ≤ -α * V x := by
  rw [lieDeriv_stableVectorField_eq hx hgrad]
  linarith [le_max_right 0 (lieDeriv I g V x + α * V x)]

/-- Explicit quadratic upper bound on the sNMODE Lyapunov candidate from Lipschitz constants of
`ι`, `H_net`, and `C`: `V(x) ≤ c₂ * d(x, x_e)^2` with
`c₂ = (1 / 2) * (L_C * √(L_H^2 + 1) * L_ι)^2 + ε`. -/
theorem sNMODE_lyapunovCandidate_le_mul_dist_sq
    {M E_amb E_feat : Type*} [PseudoMetricSpace M]
    [SeminormedAddCommGroup E_amb] [SeminormedAddCommGroup E_feat]
    {ι : M → E_amb} {H_net : E_amb → E_feat} {C : WithLp 2 (E_feat × E_amb) → ℝ}
    {L_ι L_H L_C : ℝ≥0} (hι : LipschitzWith L_ι ι) (hH : LipschitzWith L_H H_net)
    (hC : LipschitzWith L_C C) (ε : ℝ) (x_e x : M) :
    lyapunovCandidate ι (featureLift H_net) C ε x_e x ≤
      ((1 / 2 : ℝ) * ((L_C : ℝ) * Real.sqrt ((L_H : ℝ) ^ 2 + 1) * L_ι) ^ 2 + ε) *
        dist x x_e ^ 2 := by
  have hF := lipschitzWith_featureLift hH
  have hle := lyapunovCandidate_le_mul_dist_sq hι hF hC ε x_e x
  rwa [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hle

/-- Local Lipschitzness of the sNMODE Lyapunov candidate on every unit metric ball `Metric.ball z 1`
under global Lipschitz bounds on `ι`, `H_net`, and `C` with `0 ≤ ε`. -/
theorem sNMODE_lyapunovCandidate_lipschitzOn_ball
    {M E_amb E_feat : Type*} [PseudoMetricSpace M]
    [SeminormedAddCommGroup E_amb] [SeminormedAddCommGroup E_feat]
    {ι : M → E_amb} {H_net : E_amb → E_feat} {C : WithLp 2 (E_feat × E_amb) → ℝ}
    {L_ι L_H L_C : ℝ≥0} (hι : LipschitzWith L_ι ι) (hH : LipschitzWith L_H H_net)
    (hC : LipschitzWith L_C C) {ε : ℝ} (hε : 0 ≤ ε) (x_e z : M) :
    ∃ L_V : ℝ≥0,
      LipschitzOnWith L_V (lyapunovCandidate ι (featureLift H_net) C ε x_e) (Metric.ball z 1) := by
  let L₁ : ℝ := (L_C : ℝ) * Real.sqrt ((L_H : ℝ) ^ 2 + 1) * L_ι
  let L_V : ℝ≥0 := Real.toNNReal (L₁ + 2 * ε * (1 + dist z x_e))
  have hLV_nn : 0 ≤ L₁ + 2 * ε * (1 + dist z x_e) := by positivity
  refine ⟨L_V, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal _ hLV_nn, lyapunovCandidate_def, lyapunovCandidate_def, Real.dist_eq]
  set F := featureLift H_net
  have hF : LipschitzWith (Real.toNNReal (Real.sqrt ((L_H : ℝ) ^ 2 + 1))) F :=
    lipschitzWith_featureLift hH
  have hsig :
      |smoothedRelu (C (F (ι x)) - C (F (ι x_e))) - smoothedRelu (C (F (ι y)) - C (F (ι x_e)))| ≤
        L₁ * dist x y := by
    have hs := lipschitzWith_smoothedRelu.dist_le_mul
      (C (F (ι x)) - C (F (ι x_e))) (C (F (ι y)) - C (F (ι x_e)))
    have hsub : dist (C (F (ι x)) - C (F (ι x_e))) (C (F (ι y)) - C (F (ι x_e))) =
        dist (C (F (ι x))) (C (F (ι y))) := by
      rw [Real.dist_eq, Real.dist_eq]
      ring_nf
    rw [NNReal.coe_one, one_mul, hsub, Real.dist_eq] at hs
    have hCxy := hC.dist_le_mul (F (ι x)) (F (ι y))
    have hFxy := hF.dist_le_mul (ι x) (ι y)
    have hιxy := hι.dist_le_mul x y
    rw [Real.dist_eq] at hCxy
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at hFxy
    calc |smoothedRelu (C (F (ι x)) - C (F (ι x_e))) -
            smoothedRelu (C (F (ι y)) - C (F (ι x_e)))|
        ≤ |C (F (ι x)) - C (F (ι y))| := hs
      _ ≤ (L_C : ℝ) * dist (F (ι x)) (F (ι y)) := hCxy
      _ ≤ (L_C : ℝ) * (Real.sqrt ((L_H : ℝ) ^ 2 + 1) * dist (ι x) (ι y)) :=
          mul_le_mul_of_nonneg_left hFxy L_C.coe_nonneg
      _ ≤ (L_C : ℝ) * (Real.sqrt ((L_H : ℝ) ^ 2 + 1) * ((L_ι : ℝ) * dist x y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hιxy (Real.sqrt_nonneg _))
            L_C.coe_nonneg
      _ = L₁ * dist x y := by ring
  have hquad : |ε * dist x x_e ^ 2 - ε * dist y x_e ^ 2| ≤
      (2 * ε * (1 + dist z x_e)) * dist x y := by
    have hdx : dist x x_e ≤ 1 + dist z x_e := by
      have hx1 : dist x z < 1 := Metric.mem_ball.mp hx
      linarith [dist_triangle x z x_e]
    have hdy : dist y x_e ≤ 1 + dist z x_e := by
      have hy1 : dist y z < 1 := Metric.mem_ball.mp hy
      linarith [dist_triangle y z x_e]
    have hsum : dist x x_e + dist y x_e ≤ 2 * (1 + dist z x_e) := by linarith
    have hdiff : |dist x x_e - dist y x_e| ≤ dist x y := abs_dist_sub_le x y x_e
    have hfac : ε * dist x x_e ^ 2 - ε * dist y x_e ^ 2 =
        ε * ((dist x x_e + dist y x_e) * (dist x x_e - dist y x_e)) := by ring
    rw [hfac, abs_mul, abs_of_nonneg hε, abs_mul,
      abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    calc ε * ((dist x x_e + dist y x_e) * |dist x x_e - dist y x_e|)
        ≤ ε * (2 * (1 + dist z x_e) * dist x y) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)) hε
      _ = (2 * ε * (1 + dist z x_e)) * dist x y := by ring
  have htri :
      |(smoothedRelu (C (F (ι x)) - C (F (ι x_e))) + ε * dist x x_e ^ 2) -
          (smoothedRelu (C (F (ι y)) - C (F (ι x_e))) + ε * dist y x_e ^ 2)| ≤
        |smoothedRelu (C (F (ι x)) - C (F (ι x_e))) -
            smoothedRelu (C (F (ι y)) - C (F (ι x_e)))| +
          |ε * dist x x_e ^ 2 - ε * dist y x_e ^ 2| := by
    have hsplit :
        (smoothedRelu (C (F (ι x)) - C (F (ι x_e))) + ε * dist x x_e ^ 2) -
            (smoothedRelu (C (F (ι y)) - C (F (ι x_e))) + ε * dist y x_e ^ 2) =
          (smoothedRelu (C (F (ι x)) - C (F (ι x_e))) -
              smoothedRelu (C (F (ι y)) - C (F (ι x_e)))) +
            (ε * dist x x_e ^ 2 - ε * dist y x_e ^ 2) := by ring
    rw [hsplit]
    exact abs_add_le _ _
  linarith

end ProjectionAndBounds

/-! ### 2. Theorem 2: Stability of sNMODE (Global and Singular-Locus Cases) -/

section TheoremTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {E_amb : Type*} [NormedAddCommGroup E_amb] [InnerProductSpace ℝ E_amb]
  {E_feat : Type*} [SeminormedAddCommGroup E_feat]

/-- **Theorem 2 (global case, quantitative)**: when `E_sing = ∅`, `0 < ε`, `0 ≤ α`, `ι`, `H_net`,
and `C` are Lipschitz, `V` is everywhere manifold-differentiable, and `\nabla V(x) ≠ 0` away
from `x_e`, the sNMODE vector field is quasi-globally stable with decay rate `\alpha / 2` and
overshoot `\sqrt{c₂ / ε}`. -/
theorem sNMODE_isQuasiGloballyStableWith_global
    {ι : M → E_amb} (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (h : E_amb → E_amb) (H_net : E_amb → E_feat) (C : WithLp 2 (E_feat × E_amb) → ℝ)
    {ε α : ℝ} (x_e : M) {L_ι L_H L_C : ℝ≥0}
    [DecidablePred (· ∈ (∅ : Set M))]
    (hι_lip : LipschitzWith L_ι ι) (hH_lip : LipschitzWith L_H H_net)
    (hC_lip : LipschitzWith L_C C) (hε : 0 < ε) (hα : 0 ≤ α)
    (hVdiff : MDifferentiable I 𝓘(ℝ) (lyapunovCandidate ι (featureLift H_net) C ε x_e))
    (hgrad : ∀ x ≠ x_e,
      TauCeti.Manifold.mgradient I (lyapunovCandidate ι (featureLift H_net) C ε x_e) x ≠ 0) :
    IsQuasiGloballyStableWith I
      (stableVectorField I (baseVectorField I ι hι h x_e)
        (lyapunovCandidate ι (featureLift H_net) C ε x_e) α ∅)
      x_e ∅ (α / 2)
      (Real.sqrt (((1 / 2 : ℝ) * ((L_C : ℝ) * Real.sqrt ((L_H : ℝ) ^ 2 + 1) * L_ι) ^ 2 + ε) /
        ε)) := by
  set g := baseVectorField I ι hι h x_e
  set V := lyapunovCandidate ι (featureLift H_net) C ε x_e
  set f := stableVectorField I g V α ∅
  set c₂ := (1 / 2 : ℝ) * ((L_C : ℝ) * Real.sqrt ((L_H : ℝ) ^ 2 + 1) * L_ι) ^ 2 + ε
  have hc₂ : 0 < c₂ := by positivity
  have heq : IsEquilibriumPoint I f x_e :=
    sNMODE_equilibrium ι hι h (featureLift H_net) C ε α ∅ x_e
  have hdec : ∀ x, lieDeriv I f V x ≤ -α * V x := by
    intro x
    by_cases hx : x = x_e
    · subst hx
      have hVx : V x = 0 := lyapunovCandidate_self _ _ _ _ x
      rw [lieDeriv_apply, isEquilibriumPoint_iff.mp heq, inner_zero_right, hVx]
      simp
    · exact lieDeriv_stableVectorField_le (notMem_empty x) (hgrad x hx)
  have hlow : ∀ x, ε * dist x x_e ^ (2 : ℝ) ≤ V x := fun x ↦ by
    simpa only [Real.rpow_two] using
      mul_dist_sq_le_lyapunovCandidate ι (featureLift H_net) C ε x_e x
  have hup : ∀ x, V x ≤ c₂ * dist x x_e ^ (2 : ℝ) := fun x ↦ by
    simpa only [Real.rpow_two] using
      sNMODE_lyapunovCandidate_le_mul_dist_sq hι_lip hH_lip hC_lip ε x_e x
  have hstab := lyapunov_isQuasiGloballyStableWith (f := f) (V := V) (x_e := x_e) (E_set := ∅)
    heq finite_empty hVdiff hα hε hc₂ two_pos hlow hup hdec
  rw [Real.sqrt_eq_rpow]
  exact hstab

/-- **Theorem 2 (global case, qualitative)**: under the hypotheses of
`sNMODE_isQuasiGloballyStableWith_global`, `x_e` is a quasi-globally stable equilibrium point of
the sNMODE vector field. -/
theorem sNMODE_isQuasiGloballyStable_global
    {ι : M → E_amb} (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (h : E_amb → E_amb) (H_net : E_amb → E_feat) (C : WithLp 2 (E_feat × E_amb) → ℝ)
    {ε α : ℝ} (x_e : M) {L_ι L_H L_C : ℝ≥0}
    [DecidablePred (· ∈ (∅ : Set M))]
    (hι_lip : LipschitzWith L_ι ι) (hH_lip : LipschitzWith L_H H_net)
    (hC_lip : LipschitzWith L_C C) (hε : 0 < ε) (hα : 0 ≤ α)
    (hVdiff : MDifferentiable I 𝓘(ℝ) (lyapunovCandidate ι (featureLift H_net) C ε x_e))
    (hgrad : ∀ x ≠ x_e,
      TauCeti.Manifold.mgradient I (lyapunovCandidate ι (featureLift H_net) C ε x_e) x ≠ 0) :
    IsQuasiGloballyStable I
      (stableVectorField I (baseVectorField I ι hι h x_e)
        (lyapunovCandidate ι (featureLift H_net) C ε x_e) α ∅) x_e := by
  rw [isQuasiGloballyStable_iff]
  exact ⟨∅, α / 2, _, sNMODE_isQuasiGloballyStableWith_global hι h H_net C x_e hι_lip hH_lip
    hC_lip hε hα hVdiff hgrad⟩

/-- **Theorem 2 (global case, exponential)**: when `0 < α` in addition to the hypotheses of
`sNMODE_isQuasiGloballyStableWith_global`, the sNMODE vector field is `(α / 2)`-exponentially
stable at `x_e`. -/
theorem sNMODE_isAlphaExpStable_global
    {ι : M → E_amb} (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (h : E_amb → E_amb) (H_net : E_amb → E_feat) (C : WithLp 2 (E_feat × E_amb) → ℝ)
    {ε α : ℝ} (x_e : M) {L_ι L_H L_C : ℝ≥0}
    [DecidablePred (· ∈ (∅ : Set M))]
    (hι_lip : LipschitzWith L_ι ι) (hH_lip : LipschitzWith L_H H_net)
    (hC_lip : LipschitzWith L_C C) (hε : 0 < ε) (hα : 0 < α)
    (hVdiff : MDifferentiable I 𝓘(ℝ) (lyapunovCandidate ι (featureLift H_net) C ε x_e))
    (hgrad : ∀ x ≠ x_e,
      TauCeti.Manifold.mgradient I (lyapunovCandidate ι (featureLift H_net) C ε x_e) x ≠ 0) :
    IsAlphaExpStable I
      (stableVectorField I (baseVectorField I ι hι h x_e)
        (lyapunovCandidate ι (featureLift H_net) C ε x_e) α ∅) x_e (α / 2) := by
  rw [isAlphaExpStable_iff]
  exact ⟨half_pos hα, ∅, _, sNMODE_isQuasiGloballyStableWith_global hι h H_net C x_e hι_lip hH_lip
    hC_lip hε hα.le hVdiff hgrad⟩

/-- **Theorem 2 (singular-locus case, quantitative)**: on a Riemannian manifold with a finite
singular locus `E_sing` (`x_e ∉ E_sing`) where `V` is manifold-differentiable off `E_sing` and
has nonvanishing gradient outside `{x_e} ∪ E_sing`, the sNMODE vector field is quasi-globally
stable with exceptional set `E_sing`, decay rate `\alpha / 2`, and overshoot `\sqrt{c₂ / ε}`
(forward integral curves cannot enter `E_sing` because `f = 0` on `E_sing` and `V` is locally
Lipschitz). -/
theorem sNMODE_isQuasiGloballyStableWith_of_singularity
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {ι : M → E_amb} (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (h : E_amb → E_amb) (H_net : E_amb → E_feat) (C : WithLp 2 (E_feat × E_amb) → ℝ)
    {ε α : ℝ} (x_e : M) (E_sing : Set M) [DecidablePred (· ∈ E_sing)] {L_ι L_H L_C : ℝ≥0}
    (hι_lip : LipschitzWith L_ι ι) (hH_lip : LipschitzWith L_H H_net)
    (hC_lip : LipschitzWith L_C C) (hε : 0 < ε) (hα : 0 ≤ α)
    (hE : E_sing.Finite) (hx_e : x_e ∉ E_sing)
    (hVdiff : ∀ x ∉ E_sing,
      MDifferentiableAt I 𝓘(ℝ) (lyapunovCandidate ι (featureLift H_net) C ε x_e) x)
    (hgrad : ∀ x ∉ insert x_e E_sing,
      TauCeti.Manifold.mgradient I (lyapunovCandidate ι (featureLift H_net) C ε x_e) x ≠ 0) :
    IsQuasiGloballyStableWith I
      (stableVectorField I (baseVectorField I ι hι h x_e)
        (lyapunovCandidate ι (featureLift H_net) C ε x_e) α E_sing)
      x_e E_sing (α / 2)
      (Real.sqrt (((1 / 2 : ℝ) * ((L_C : ℝ) * Real.sqrt ((L_H : ℝ) ^ 2 + 1) * L_ι) ^ 2 + ε) /
        ε)) := by
  set g := baseVectorField I ι hι h x_e
  set V := lyapunovCandidate ι (featureLift H_net) C ε x_e
  set f := stableVectorField I g V α E_sing
  set c₂ := (1 / 2 : ℝ) * ((L_C : ℝ) * Real.sqrt ((L_H : ℝ) ^ 2 + 1) * L_ι) ^ 2 + ε
  have hc₂ : 0 < c₂ := by positivity
  have heq : IsEquilibriumPoint I f x_e :=
    sNMODE_equilibrium ι hι h (featureLift H_net) C ε α E_sing x_e
  have hf_zero : ∀ z ∈ E_sing, f z = 0 := fun z hz ↦ stableVectorField_of_mem hz
  have hVlip : ∀ z ∈ E_sing, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L V (Metric.ball z r) :=
    fun z _ ↦ ⟨1, one_pos,
      sNMODE_lyapunovCandidate_lipschitzOn_ball hι_lip hH_lip hC_lip hε.le x_e z⟩
  have hVoff : ∀ x ∉ E_sing, MDifferentiableAt I 𝓘(ℝ) V x ∧ lieDeriv I f V x ≤ -α * V x := by
    intro x hx
    refine ⟨hVdiff x hx, ?_⟩
    by_cases hxe : x = x_e
    · subst hxe
      have hVx : V x = 0 := lyapunovCandidate_self _ _ _ _ x
      rw [lieDeriv_apply, isEquilibriumPoint_iff.mp heq, inner_zero_right, hVx]
      simp
    · exact lieDeriv_stableVectorField_le hx (hgrad x (fun hm ↦ hm.elim hxe hx))
  have hEpos : ∀ z ∈ E_sing, 0 < V z := fun z hz ↦
    lyapunovCandidate_pos ι (featureLift H_net) C hε (fun h ↦ hx_e (h ▸ hz))
  have hlow : ∀ x, ε * dist x x_e ^ (2 : ℝ) ≤ V x := fun x ↦ by
    simpa only [Real.rpow_two] using
      mul_dist_sq_le_lyapunovCandidate ι (featureLift H_net) C ε x_e x
  have hup : ∀ x, V x ≤ c₂ * dist x x_e ^ (2 : ℝ) := fun x ↦ by
    simpa only [Real.rpow_two] using
      sNMODE_lyapunovCandidate_le_mul_dist_sq hι_lip hH_lip hC_lip ε x_e x
  have hstab := lyapunov_isQuasiGloballyStableWith_of_locallyLipschitz (f := f) (V := V)
    (x_e := x_e) (E_sing := E_sing) heq hE hf_zero hVlip hα hε hc₂ two_pos hVoff hEpos
    hlow hup
  rw [Real.sqrt_eq_rpow]
  exact hstab

/-- **Theorem 2 (singular-locus case, qualitative)**: under the hypotheses of
`sNMODE_isQuasiGloballyStableWith_of_singularity`, `x_e` is a quasi-globally stable equilibrium
point of `f`. -/
theorem sNMODE_isQuasiGloballyStable_of_singularity
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {ι : M → E_amb} (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (h : E_amb → E_amb) (H_net : E_amb → E_feat) (C : WithLp 2 (E_feat × E_amb) → ℝ)
    {ε α : ℝ} (x_e : M) (E_sing : Set M) [DecidablePred (· ∈ E_sing)] {L_ι L_H L_C : ℝ≥0}
    (hι_lip : LipschitzWith L_ι ι) (hH_lip : LipschitzWith L_H H_net)
    (hC_lip : LipschitzWith L_C C) (hε : 0 < ε) (hα : 0 ≤ α)
    (hE : E_sing.Finite) (hx_e : x_e ∉ E_sing)
    (hVdiff : ∀ x ∉ E_sing,
      MDifferentiableAt I 𝓘(ℝ) (lyapunovCandidate ι (featureLift H_net) C ε x_e) x)
    (hgrad : ∀ x ∉ insert x_e E_sing,
      TauCeti.Manifold.mgradient I (lyapunovCandidate ι (featureLift H_net) C ε x_e) x ≠ 0) :
    IsQuasiGloballyStable I
      (stableVectorField I (baseVectorField I ι hι h x_e)
        (lyapunovCandidate ι (featureLift H_net) C ε x_e) α E_sing) x_e := by
  rw [isQuasiGloballyStable_iff]
  exact ⟨E_sing, α / 2, _, sNMODE_isQuasiGloballyStableWith_of_singularity hι h H_net C x_e E_sing
    hι_lip hH_lip hC_lip hε hα hE hx_e hVdiff hgrad⟩

/-- **Theorem 2 (singular-locus case, exponential)**: under the hypotheses of
`sNMODE_isQuasiGloballyStableWith_of_singularity`, the sNMODE vector field is
`(α / 2)`-exponentially stable at `x_e`. -/
theorem sNMODE_isAlphaExpStable_of_singularity
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    {ι : M → E_amb} (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (h : E_amb → E_amb) (H_net : E_amb → E_feat) (C : WithLp 2 (E_feat × E_amb) → ℝ)
    {ε α : ℝ} (x_e : M) (E_sing : Set M) [DecidablePred (· ∈ E_sing)] {L_ι L_H L_C : ℝ≥0}
    (hι_lip : LipschitzWith L_ι ι) (hH_lip : LipschitzWith L_H H_net)
    (hC_lip : LipschitzWith L_C C) (hε : 0 < ε) (hα : 0 < α)
    (hE : E_sing.Finite) (hx_e : x_e ∉ E_sing)
    (hVdiff : ∀ x ∉ E_sing,
      MDifferentiableAt I 𝓘(ℝ) (lyapunovCandidate ι (featureLift H_net) C ε x_e) x)
    (hgrad : ∀ x ∉ insert x_e E_sing,
      TauCeti.Manifold.mgradient I (lyapunovCandidate ι (featureLift H_net) C ε x_e) x ≠ 0) :
    IsAlphaExpStable I
      (stableVectorField I (baseVectorField I ι hι h x_e)
        (lyapunovCandidate ι (featureLift H_net) C ε x_e) α E_sing) x_e (α / 2) := by
  rw [isAlphaExpStable_iff]
  exact ⟨half_pos hα, E_sing, _, sNMODE_isQuasiGloballyStableWith_of_singularity hι h H_net C x_e
    E_sing hι_lip hH_lip hC_lip hε hα.le hE hx_e hVdiff hgrad⟩

end TheoremTwo

/-! ### 3. Joint Non-Vacuity Domain Witness (`ℝ^3`) -/

section DomainWitnesses

private lemma r3_psi_norm {F : Type*} [NormedAddCommGroup F] (y : WithLp 2 (F × F)) :
    ‖WithLp.toLp 2 ((1 : ℝ), y.ofLp.1)‖ = Real.sqrt (1 + ‖y.ofLp.1‖ ^ 2) := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp

private lemma r3_C_lipschitz {F : Type*} [NormedAddCommGroup F] :
    LipschitzWith 1 (fun y : WithLp 2 (F × F) ↦ Real.sqrt (1 + ‖y.ofLp.1‖ ^ 2) - 1) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y z
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  have hy : Real.sqrt (1 + ‖y.ofLp.1‖ ^ 2) = ‖WithLp.toLp 2 ((1 : ℝ), y.ofLp.1)‖ :=
    (r3_psi_norm y).symm
  have hz : Real.sqrt (1 + ‖z.ofLp.1‖ ^ 2) = ‖WithLp.toLp 2 ((1 : ℝ), z.ofLp.1)‖ :=
    (r3_psi_norm z).symm
  have hsub : Real.sqrt (1 + ‖y.ofLp.1‖ ^ 2) - 1 - (Real.sqrt (1 + ‖z.ofLp.1‖ ^ 2) - 1) =
      ‖WithLp.toLp 2 ((1 : ℝ), y.ofLp.1)‖ - ‖WithLp.toLp 2 ((1 : ℝ), z.ofLp.1)‖ := by
    rw [hy, hz]; ring
  rw [hsub]
  have hdiff : WithLp.toLp 2 ((1 : ℝ), y.ofLp.1) - WithLp.toLp 2 ((1 : ℝ), z.ofLp.1) =
      WithLp.toLp 2 ((0 : ℝ), y.ofLp.1 - z.ofLp.1) := by
    apply WithLp.ofLp_injective
    ext <;> simp
  have hnorm_diff : ‖WithLp.toLp 2 ((1 : ℝ), y.ofLp.1) - WithLp.toLp 2 ((1 : ℝ), z.ofLp.1)‖ =
      ‖y.ofLp.1 - z.ofLp.1‖ := by
    rw [hdiff, WithLp.prod_norm_eq_of_L2]
    simp [Real.sqrt_sq (norm_nonneg _)]
  have hle_prod : ‖y.ofLp.1 - z.ofLp.1‖ ≤ dist y z := by
    rw [WithLp.prod_dist_eq_of_L2]
    simp only [dist_eq_norm, ← WithLp.ofLp_fst, ← WithLp.ofLp_snd]
    have hsq : ‖y.ofLp.1 - z.ofLp.1‖ ^ 2 ≤
        ‖y.ofLp.1 - z.ofLp.1‖ ^ 2 + ‖y.ofLp.2 - z.ofLp.2‖ ^ 2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    calc ‖y.ofLp.1 - z.ofLp.1‖
        = Real.sqrt (‖y.ofLp.1 - z.ofLp.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (‖y.ofLp.1 - z.ofLp.1‖ ^ 2 + ‖y.ofLp.2 - z.ofLp.2‖ ^ 2) :=
          Real.sqrt_le_sqrt hsq
  exact (abs_norm_sub_norm_le _ _).trans (hnorm_diff ▸ hle_prod)

private lemma r3_C_convexOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ConvexOn ℝ univ (fun y : WithLp 2 (F × F) ↦ Real.sqrt (1 + ‖y.ofLp.1‖ ^ 2) - 1) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let ψ : WithLp 2 (F × F) → WithLp 2 (ℝ × F) := fun w ↦ WithLp.toLp 2 ((1 : ℝ), w.ofLp.1)
  have hψ_comb : ψ (a • y + b • z) = a • ψ y + b • ψ z := by
    apply WithLp.ofLp_injective
    ext
    · change (1 : ℝ) = a * 1 + b * 1
      linarith
    · simp [ψ]
  have hnorm_le : ‖ψ (a • y + b • z)‖ ≤ a * ‖ψ y‖ + b * ‖ψ z‖ := by
    rw [hψ_comb]
    calc ‖a • ψ y + b • ψ z‖
        ≤ ‖a • ψ y‖ + ‖b • ψ z‖ := norm_add_le _ _
      _ = a * ‖ψ y‖ + b * ‖ψ z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  rw [← r3_psi_norm (a • y + b • z), ← r3_psi_norm y, ← r3_psi_norm z]
  linarith

private lemma r3_V_hasFDerivAt
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x : F) :
    let V : F → ℝ := fun z ↦ smoothedRelu (Real.sqrt (1 + ‖z‖ ^ 2) - 1) + ‖z‖ ^ 2
    let c : ℝ := smoothedReluDeriv (Real.sqrt (1 + ‖x‖ ^ 2) - 1) *
      (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ + 2
    HasFDerivAt V (c • innerSL ℝ x) x := by
  intro V c
  have hsq : HasFDerivAt (fun z : F ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv
      (by ext w; simp [smul_apply, nsmul_eq_mul])
  have h1 : HasFDerivAt (fun z : F ↦ 1 + ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
    hsq.const_add 1
  have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hsqrt_raw := (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x h1
  have hsqrt : HasFDerivAt (fun z : F ↦ Real.sqrt (1 + ‖z‖ ^ 2))
      ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • innerSL ℝ x) x := by
    refine hsqrt_raw.congr_fderiv ?_
    ext w
    simp only [smul_apply, smul_eq_mul]
    have hs : Real.sqrt (1 + ‖x‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hs]
  have hsub := hsqrt.sub_const 1
  have hsr := (hasDerivAt_smoothedRelu (Real.sqrt (1 + ‖x‖ ^ 2) - 1)).comp_hasFDerivAt x hsub
  have hadd := hsr.add hsq
  refine hadd.congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, smul_eq_mul, c]
  ring

private lemma r3_V_grad_ne_zero
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {x : F} (hx : x ≠ 0) :
    let V : F → ℝ := fun z ↦ smoothedRelu (Real.sqrt (1 + ‖z‖ ^ 2) - 1) + ‖z‖ ^ 2
    TauCeti.Manifold.mgradient 𝓘(ℝ, F) V x ≠ 0 := by
  intro V
  let c : ℝ := smoothedReluDeriv (Real.sqrt (1 + ‖x‖ ^ 2) - 1) *
    (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ + 2
  have hfd : HasFDerivAt V (c • innerSL ℝ x) x := r3_V_hasFDerivAt x
  have hdual : (InnerProductSpace.toDual ℝ F).symm (innerSL ℝ x) = x := by
    have hd : innerSL ℝ x = InnerProductSpace.toDual ℝ F x := by
      ext y
      rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    rw [hd]
    exact (InnerProductSpace.toDual ℝ F).symm_apply_apply x
  have hgrad_eq : gradient V x = c • x := by
    simp only [gradient, hfd.fderiv, map_smul, hdual]
  have hmgrad : TauCeti.Manifold.mgradient 𝓘(ℝ, F) V x = gradient V x :=
    TauCeti.Manifold.mgradient_eq_gradient_of_eq rfl V x
  have h01 := smoothedReluDeriv_mem_Icc (Real.sqrt (1 + ‖x‖ ^ 2) - 1)
  have hsqrt_pos : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hc_pos : 0 < c := by
    have hmul : 0 ≤ smoothedReluDeriv (Real.sqrt (1 + ‖x‖ ^ 2) - 1) *
        (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ :=
      mul_nonneg h01.1 (inv_nonneg.mpr hsqrt_pos.le)
    linarith
  have hcx : c • x ≠ 0 := smul_ne_zero hc_pos.ne' hx
  rw [hmgrad, hgrad_eq]
  exact hcx

/-- **Witness 1 (Euclidean `ℝ^3`, global stability)**: non-degenerate sNMODE with nonlinear base
field `h(x) = x + sin(x₀) e₀`, invertible `featureLift id`, `1`-Lipschitz convex
`C(y) = √(1 + ‖y₁‖²) - 1`, `ε = 1`, `α = 2`, and `E_sing = ∅`, satisfying all hypotheses of
`sNMODE_isAlphaExpStable_global` and `ConvexOn ℝ univ C`, and certifying `1`-exponential stability
with overshoot `√2`. -/
theorem sNMODE_r3_joint_witness :
    let E3 := EuclideanSpace ℝ (Fin 3)
    let ι : E3 → E3 := id
    let h : E3 → E3 := fun x ↦ x + Real.sin (x 0) • EuclideanSpace.single 0 (1 : ℝ)
    let H_net : E3 → E3 := id
    let C : WithLp 2 (E3 × E3) → ℝ := fun y ↦ Real.sqrt (1 + ‖y.ofLp.1‖ ^ 2) - 1
    ∃ hι : ∀ x, Function.Injective (mvfderiv 𝓘(ℝ, E3) ι x),
      let g := baseVectorField 𝓘(ℝ, E3) ι hι h 0
      let V := lyapunovCandidate ι (featureLift H_net) C 1 0
      let f := stableVectorField 𝓘(ℝ, E3) g V 2 ∅
      ConvexOn ℝ univ C ∧ C 0 = 0 ∧
        LipschitzWith 1 ι ∧ LipschitzWith 1 H_net ∧ LipschitzWith 1 C ∧
        MDifferentiable 𝓘(ℝ, E3) 𝓘(ℝ) V ∧
        (∀ x ≠ (0 : E3), TauCeti.Manifold.mgradient 𝓘(ℝ, E3) V x ≠ 0) ∧
        (∃ x : E3, g x ≠ 0) ∧
        (∃ x : E3, h ((2 : ℝ) • x) ≠ (2 : ℝ) • h x) ∧
        IsQuasiGloballyStableWith 𝓘(ℝ, E3) f 0 ∅ 1 (Real.sqrt 2) ∧
        IsAlphaExpStable 𝓘(ℝ, E3) f 0 1 := by
  dsimp only
  let E3 := EuclideanSpace ℝ (Fin 3)
  let ι : E3 → E3 := id
  have hι : ∀ x, Function.Injective (mvfderiv 𝓘(ℝ, E3) ι x) := by
    intro x v₁ v₂ hv
    rw [TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply, fderiv_id] at hv
    change v₁ = v₂ at hv
    exact hv
  refine ⟨hι, ?_⟩
  let h : E3 → E3 := fun x ↦ x + Real.sin (x 0) • EuclideanSpace.single 0 (1 : ℝ)
  let H_net : E3 → E3 := id
  let C : WithLp 2 (E3 × E3) → ℝ := fun y ↦ Real.sqrt (1 + ‖y.ofLp.1‖ ^ 2) - 1
  let g := baseVectorField 𝓘(ℝ, E3) ι hι h 0
  let V := lyapunovCandidate ι (featureLift H_net) C 1 0
  let f := stableVectorField 𝓘(ℝ, E3) g V 2 ∅
  have hC_zero : C 0 = 0 := by simp [C]
  have hC_conv : ConvexOn ℝ univ C := r3_C_convexOn
  have hι_lip : LipschitzWith 1 ι := LipschitzWith.id
  have hH_lip : LipschitzWith 1 H_net := LipschitzWith.id
  have hC_lip : LipschitzWith 1 C := r3_C_lipschitz
  have hV_eq : V = fun z : E3 ↦ smoothedRelu (Real.sqrt (1 + ‖z‖ ^ 2) - 1) + ‖z‖ ^ 2 := by
    funext z
    simp [V, lyapunovCandidate_def, featureLift_def, C, ι, H_net, dist_zero_right]
  have hV_diff : MDifferentiable 𝓘(ℝ, E3) 𝓘(ℝ) V := by
    rw [hV_eq]
    intro x
    exact (r3_V_hasFDerivAt x).differentiableAt.mdifferentiableAt
  have hV_grad : ∀ x ≠ (0 : E3), TauCeti.Manifold.mgradient 𝓘(ℝ, E3) V x ≠ 0 := by
    intro x hx
    rw [hV_eq]
    exact r3_V_grad_ne_zero hx
  have hg_ne : ∃ x : E3, g x ≠ 0 := by
    let x₁ : E3 := EuclideanSpace.single 1 (1 : ℝ)
    refine ⟨x₁, ?_⟩
    have hx₁_zero : (x₁ : E3) 0 = 0 := by
      simp [x₁, EuclideanSpace.single]
    have hx₁_one : (x₁ : E3) 1 = 1 := by
      simp [x₁, EuclideanSpace.single]
    have hx₁_ne : x₁ ≠ 0 := by
      intro h0
      have := congrArg (fun v : E3 ↦ v 1) h0
      simp [hx₁_one] at this
    have hh0 : h 0 = 0 := by simp [h]
    have hhx₁ : h x₁ = x₁ := by simp [h, hx₁_zero]
    intro hg0
    have hmv := congrArg (mvfderiv 𝓘(ℝ, E3) ι x₁) hg0
    rw [map_zero] at hmv
    dsimp only [g] at hmv
    rw [baseVectorField_def] at hmv
    have harg : h (ι x₁) - h (ι 0) = x₁ := by
      simp only [ι, id_eq, hhx₁, hh0, sub_zero]
    rw [harg, mvfderiv_ambientTangentProj] at hmv
    let v : TangentSpace 𝓘(ℝ, E3) x₁ := x₁
    have hv : mvfderiv 𝓘(ℝ, E3) ι x₁ v = x₁ := by
      dsimp only [ι]
      rw [TauCeti.mvfderiv_eq_fderiv_apply, fderiv_id]
      rfl
    have hmem : x₁ ∈ LinearMap.range (mvfderiv 𝓘(ℝ, E3) ι x₁).toLinearMap := ⟨v, hv⟩
    rw [Submodule.starProjection_eq_self_iff.mpr hmem] at hmv
    exact hx₁_ne hmv
  have hh_nonlin : ∃ x : E3, h ((2 : ℝ) • x) ≠ (2 : ℝ) • h x := by
    let e₀ : E3 := EuclideanSpace.single 0 (1 : ℝ)
    refine ⟨(Real.pi / 2) • e₀, ?_⟩
    intro heq
    have h0_eq := congrArg (fun v : E3 ↦ v 0) heq
    have he₀0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
    dsimp only [h] at h0_eq
    change (2 : ℝ) * ((Real.pi / 2) * e₀ 0) +
        Real.sin ((2 : ℝ) * ((Real.pi / 2) * e₀ 0)) * e₀ 0 =
      (2 : ℝ) * ((Real.pi / 2) * e₀ 0 +
        Real.sin ((Real.pi / 2) * e₀ 0) * e₀ 0) at h0_eq
    rw [he₀0, mul_one, mul_one, mul_one] at h0_eq
    have hpi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    rw [hpi, Real.sin_pi, Real.sin_pi_div_two] at h0_eq
    linarith
  have hstab := sNMODE_isQuasiGloballyStableWith_global hι h H_net C (0 : E3)
    hι_lip hH_lip hC_lip zero_lt_one (by norm_num : (0 : ℝ) ≤ 2) hV_diff hV_grad
  have hsqrt2 : ((1 / 2 : ℝ) * ((1 : ℝ) * Real.sqrt ((1 : ℝ) ^ 2 + 1) * 1) ^ 2 + 1) / 1 = 2 := by
    norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp := sNMODE_isAlphaExpStable_global hι h H_net C (0 : E3)
    hι_lip hH_lip hC_lip zero_lt_one (by norm_num : (0 : ℝ) < 2) hV_diff hV_grad
  have hrate : (2 : ℝ) / 2 = 1 := by norm_num
  rw [hrate] at hstab hexp
  simp only [NNReal.coe_one] at hstab
  rw [hsqrt2] at hstab
  exact ⟨hC_conv, hC_zero, hι_lip, hH_lip, hC_lip, hV_diff, hV_grad, hg_ne, hh_nonlin, hstab, hexp⟩

end DomainWitnesses

end Papers.arxiv_2510_05707
