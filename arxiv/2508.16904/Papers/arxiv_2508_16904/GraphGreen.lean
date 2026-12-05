module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minghong Han, Bingsong Long, Hairong Yuan,
   "Uniqueness of transonic shock solutions in general approximate nozzles for steady potential
   flow", arXiv:2508.16904, https://arxiv.org/abs/2508.16904v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16904.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Connected.Basic

import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.PathConnected

/-!
# Partial Calculus, 2D Graph-Domain Green's Theorem, and Elliptic Maximum Principles

Calculus identities for partial derivatives on `E2 := EuclideanSpace ℝ (Fin 2)`, Green's theorem
on periodic graph domains `a ≤ x¹ ≤ x_s(x²)` and `x_s(x²) ≤ x¹ ≤ b`, topology of the downstream
region `downstreamRegion b x_s`, and diagonal elliptic strong maximum/minimum principles and
Hopf boundary-point lemmas backed by `TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma`.
-/

public section

namespace Papers.arxiv_2508_16904

open Filter MeasureTheory Metric Set Topology

/-! ### Part 1: Partial derivative calculus lemmas on `E2` -/

private lemma mkE2_norm_sq (z : E2) : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private lemma hasDerivAt_mkE2_fst (t y : ℝ) :
    HasDerivAt (fun s : ℝ => mkE2 s y) e1 t := by
  have h : (fun s : ℝ => mkE2 s y) = fun s : ℝ => s • e1 + y • e2 :=
    funext fun s => mkE2_eq_add s y
  rw [h]
  simpa using ((hasDerivAt_id t).smul_const e1).add_const (y • e2)

private lemma hasDerivAt_mkE2_snd (t y : ℝ) :
    HasDerivAt (fun s : ℝ => mkE2 t s) e2 y := by
  have h : (fun s : ℝ => mkE2 t s) = fun s : ℝ => t • e1 + s • e2 :=
    funext fun s => mkE2_eq_add t s
  rw [h]
  simpa using ((hasDerivAt_id y).smul_const e2).const_add (t • e1)

private lemma contDiff_mkE2_uncurry {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : ℝ × ℝ => mkE2 p.1 p.2) := by
  have h : (fun p : ℝ × ℝ => mkE2 p.1 p.2) = fun p : ℝ × ℝ => p.1 • e1 + p.2 • e2 :=
    funext fun p => mkE2_eq_add p.1 p.2
  rw [h]
  exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

/-- Directional derivative along the first coordinate equals `partial1`. -/
theorem hasDerivAt_comp_fst {φ : E2 → ℝ} {t y : ℝ}
    (hφ : DifferentiableAt ℝ φ (mkE2 t y)) :
    HasDerivAt (fun s => φ (mkE2 s y)) (partial1 φ (mkE2 t y)) t := by
  rw [partial1_def]
  exact hφ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_mkE2_fst t y)

/-- Directional derivative along the second coordinate equals `partial2`. -/
theorem hasDerivAt_comp_snd {φ : E2 → ℝ} {t y : ℝ}
    (hφ : DifferentiableAt ℝ φ (mkE2 t y)) :
    HasDerivAt (fun s => φ (mkE2 t s)) (partial2 φ (mkE2 t y)) y := by
  rw [partial2_def]
  exact hφ.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_mkE2_snd t y)

/-- `partial1 φ x` equals the 1D derivative along the first coordinate slice. -/
theorem partial1_eq_deriv {φ : E2 → ℝ} {x : E2} (hφ : DifferentiableAt ℝ φ x) :
    partial1 φ x = deriv (fun t => φ (mkE2 t (x 1))) (x 0) := by
  have h : DifferentiableAt ℝ φ (mkE2 (x 0) (x 1)) := by rwa [mkE2_eta]
  have hd := (hasDerivAt_comp_fst h).deriv
  simpa [mkE2_eta] using hd.symm

/-- `partial2 φ x` equals the 1D derivative along the second coordinate slice. -/
theorem partial2_eq_deriv {φ : E2 → ℝ} {x : E2} (hφ : DifferentiableAt ℝ φ x) :
    partial2 φ x = deriv (fun y => φ (mkE2 (x 0) y)) (x 1) := by
  have h : DifferentiableAt ℝ φ (mkE2 (x 0) (x 1)) := by rwa [mkE2_eta]
  have hd := (hasDerivAt_comp_snd h).deriv
  simpa [mkE2_eta] using hd.symm

/-- Fréchet derivative on `E2` expands in coordinates via `partial1` and `partial2`. -/
theorem fderiv_apply_eq {φ : E2 → ℝ} {x v : E2} (_hφ : DifferentiableAt ℝ φ x) :
    fderiv ℝ φ x v = partial1 φ x * v 0 + partial2 φ x * v 1 := by
  have hv : v = v 0 • e1 + v 1 • e2 := by
    rw [← mkE2_eq_add, mkE2_eta]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, partial1_def, partial2_def]
  ring

private lemma fderiv_partial_eq_fderiv_fderiv {φ : E2 → ℝ} {x : E2} (hφ : ContDiffAt ℝ 2 φ x)
    (v w : E2) :
    fderiv ℝ (fun z => fderiv ℝ φ z v) x w = fderiv ℝ (fderiv ℝ φ) x w v := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ φ) x :=
      hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact h1.differentiableAt (by norm_num)
  have hcomp : HasFDerivAt (fun z => ContinuousLinearMap.apply ℝ ℝ v (fderiv ℝ φ z))
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ φ) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hdiff.hasFDerivAt
  have heq : fderiv ℝ (fun z => fderiv ℝ φ z v) x =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ φ) x) :=
    hcomp.fderiv
  simpa using congrArg (fun L => L w) heq

/-- Symmetry of mixed second partial derivatives for `C²` functions on `E2`. -/
theorem partial12_eq_partial21 {φ : E2 → ℝ} {x : E2} (hφ : ContDiffAt ℝ 2 φ x) :
    partial12 φ x = fderiv ℝ (partial2 φ) x e1 := by
  have hsymm := hφ.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  have h1 : partial12 φ x = fderiv ℝ (fderiv ℝ φ) x e2 e1 := by
    rw [partial12_def]
    have hfun : partial1 φ = fun z => fderiv ℝ φ z e1 := funext fun z => partial1_def φ z
    rw [hfun]
    exact fderiv_partial_eq_fderiv_fderiv hφ e1 e2
  have h2 : fderiv ℝ (partial2 φ) x e1 = fderiv ℝ (fderiv ℝ φ) x e1 e2 := by
    have hfun : partial2 φ = fun z => fderiv ℝ φ z e2 := funext fun z => partial2_def φ z
    rw [hfun]
    exact fderiv_partial_eq_fderiv_fderiv hφ e2 e1
  rw [h1, h2]
  exact hsymm.eq e2 e1

/-- Second Fréchet derivative at `(e₁, e₁)` equals `partial11`. -/
theorem fderiv_fderiv_e1_e1 {φ : E2 → ℝ} {x : E2} (hφ : ContDiffAt ℝ 2 φ x) :
    fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) =
      partial11 φ x := by
  rw [← e1_def, partial11_def]
  have hfun : partial1 φ = fun z => fderiv ℝ φ z e1 := funext fun z => partial1_def φ z
  rw [hfun]
  exact (fderiv_partial_eq_fderiv_fderiv hφ e1 e1).symm

/-- Second Fréchet derivative at `(e₁, e₂)` equals `partial12`. -/
theorem fderiv_fderiv_e1_e2 {φ : E2 → ℝ} {x : E2} (hφ : ContDiffAt ℝ 2 φ x) :
    fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
      partial12 φ x := by
  rw [← e1_def, ← e2_def, partial12_eq_partial21 hφ]
  have hfun : partial2 φ = fun z => fderiv ℝ φ z e2 := funext fun z => partial2_def φ z
  rw [hfun]
  exact (fderiv_partial_eq_fderiv_fderiv hφ e2 e1).symm

/-- Second Fréchet derivative at `(e₂, e₁)` equals `partial12`. -/
theorem fderiv_fderiv_e2_e1 {φ : E2 → ℝ} {x : E2} (hφ : ContDiffAt ℝ 2 φ x) :
    fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) =
      partial12 φ x := by
  rw [← e1_def, ← e2_def, partial12_def]
  have hfun : partial1 φ = fun z => fderiv ℝ φ z e1 := funext fun z => partial1_def φ z
  rw [hfun]
  exact (fderiv_partial_eq_fderiv_fderiv hφ e1 e2).symm

/-- Second Fréchet derivative at `(e₂, e₂)` equals `partial22`. -/
theorem fderiv_fderiv_e2_e2 {φ : E2 → ℝ} {x : E2} (hφ : ContDiffAt ℝ 2 φ x) :
    fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) =
      partial22 φ x := by
  rw [← e2_def, partial22_def]
  have hfun : partial2 φ = fun z => fderiv ℝ φ z e2 := funext fun z => partial2_def φ z
  rw [hfun]
  exact (fderiv_partial_eq_fderiv_fderiv hφ e2 e2).symm

private lemma fderiv_shift2_eq {φ : E2 → ℝ} {x : E2} (hper : Periodic2 φ)
    (_hφ : DifferentiableAt ℝ φ x) :
    fderiv ℝ φ (shift2 x (2 * Real.pi)) = fderiv ℝ φ x := by
  have hcomp : (fun z => φ (z + (2 * Real.pi) • e2)) = φ := by
    funext z
    rw [← shift2_eq_add]
    exact (periodic2_def φ).mp hper z
  rw [shift2_eq_add, ← fderiv_comp_add_right ((2 * Real.pi) • e2), hcomp]

/-- `partial1` of a `2π`-periodic function is `2π`-periodic. -/
theorem periodic2_partial1 {φ : E2 → ℝ} {x : E2} (hper : Periodic2 φ)
    (hφ : DifferentiableAt ℝ φ x) :
    partial1 φ (shift2 x (2 * Real.pi)) = partial1 φ x := by
  rw [partial1_def, partial1_def, fderiv_shift2_eq hper hφ]

/-- `partial2` of a `2π`-periodic function is `2π`-periodic. -/
theorem periodic2_partial2 {φ : E2 → ℝ} {x : E2} (hper : Periodic2 φ)
    (hφ : DifferentiableAt ℝ φ x) :
    partial2 φ (shift2 x (2 * Real.pi)) = partial2 φ x := by
  rw [partial2_def, partial2_def, fderiv_shift2_eq hper hφ]

/-- Regularity transfers from `f : ℝ → ℝ` to `z ↦ f (z 0)` on `E2`. -/
theorem contDiffAt_of_comp_fst {k : WithTop ℕ∞} {f : ℝ → ℝ} {x : E2}
    (hf : ContDiffAt ℝ k f (x 0)) :
    ContDiffAt ℝ k (fun z : E2 => f (z 0)) x := by
  have hproj : ContDiffAt ℝ k (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
  exact hf.comp x hproj

private lemma partial1_of_comp_fst_of_diff {f : ℝ → ℝ} {x : E2}
    (hf : DifferentiableAt ℝ f (x 0)) :
    partial1 (fun z : E2 => f (z 0)) x = deriv f (x 0) := by
  have hproj : HasFDerivAt (fun z : E2 => z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hcomp : HasFDerivAt (fun z : E2 => f (z 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f (x 0))).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x :=
    hf.hasDerivAt.hasFDerivAt.comp x hproj
  rw [partial1_def, hcomp.fderiv]
  simp

private lemma partial2_of_comp_fst_of_diff {f : ℝ → ℝ} {x : E2}
    (hf : DifferentiableAt ℝ f (x 0)) :
    partial2 (fun z : E2 => f (z 0)) x = 0 := by
  have hproj : HasFDerivAt (fun z : E2 => z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hcomp : HasFDerivAt (fun z : E2 => f (z 0))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f (x 0))).comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x :=
    hf.hasDerivAt.hasFDerivAt.comp x hproj
  rw [partial2_def, hcomp.fderiv]
  simp

private lemma differentiableAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f t) : DifferentiableAt ℝ (deriv f) t := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) t :=
    hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) t := h1.differentiableAt (by norm_num)
  exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp t hdiff

/-- First partial `∂₁` of a 1D function `z ↦ f (z 0)`. -/
theorem partial1_of_comp_fst {f : ℝ → ℝ} {x : E2} (hf : ContDiffAt ℝ 1 f (x 0)) :
    partial1 (fun z : E2 => f (z 0)) x = deriv f (x 0) :=
  partial1_of_comp_fst_of_diff (hf.differentiableAt (by norm_num))

/-- First partial `∂₂` of a 1D function `z ↦ f (z 0)` vanishes. -/
theorem partial2_of_comp_fst {f : ℝ → ℝ} {x : E2} (hf : ContDiffAt ℝ 1 f (x 0)) :
    partial2 (fun z : E2 => f (z 0)) x = 0 :=
  partial2_of_comp_fst_of_diff (hf.differentiableAt (by norm_num))

/-- Second partial `∂₁₁` of a 1D function `z ↦ f (z 0)`. -/
theorem partial11_of_comp_fst {f : ℝ → ℝ} {x : E2} (hf : ContDiffAt ℝ 2 f (x 0)) :
    partial11 (fun z : E2 => f (z 0)) x = deriv (deriv f) (x 0) := by
  have hev : ∀ᶠ t in 𝓝 (x 0), DifferentiableAt ℝ f t :=
    (hf.eventually (by norm_num)).mono fun t ht => ht.differentiableAt (by norm_num)
  have hevE : ∀ᶠ z in 𝓝 x, partial1 (fun w : E2 => f (w 0)) z = deriv f (z 0) := by
    have hcont : Continuous (fun z : E2 => z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    exact (hcont.continuousAt.eventually hev).mono fun z hz => partial1_of_comp_fst_of_diff hz
  rw [partial11_def, Filter.EventuallyEq.fderiv_eq hevE]
  simpa [partial1_def] using
    partial1_of_comp_fst_of_diff (differentiableAt_deriv_of_contDiffAt_two hf)

/-- Mixed second partial `∂₁₂` of a 1D function `z ↦ f (z 0)` vanishes. -/
theorem partial12_of_comp_fst {f : ℝ → ℝ} {x : E2} (hf : ContDiffAt ℝ 2 f (x 0)) :
    partial12 (fun z : E2 => f (z 0)) x = 0 := by
  have hev : ∀ᶠ t in 𝓝 (x 0), DifferentiableAt ℝ f t :=
    (hf.eventually (by norm_num)).mono fun t ht => ht.differentiableAt (by norm_num)
  have hevE : ∀ᶠ z in 𝓝 x, partial1 (fun w : E2 => f (w 0)) z = deriv f (z 0) := by
    have hcont : Continuous (fun z : E2 => z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    exact (hcont.continuousAt.eventually hev).mono fun z hz => partial1_of_comp_fst_of_diff hz
  rw [partial12_def, Filter.EventuallyEq.fderiv_eq hevE]
  simpa [partial2_def] using
    partial2_of_comp_fst_of_diff (differentiableAt_deriv_of_contDiffAt_two hf)

/-- Second partial `∂₂₂` of a 1D function `z ↦ f (z 0)` vanishes. -/
theorem partial22_of_comp_fst {f : ℝ → ℝ} {x : E2} (hf : ContDiffAt ℝ 2 f (x 0)) :
    partial22 (fun z : E2 => f (z 0)) x = 0 := by
  have hev : ∀ᶠ t in 𝓝 (x 0), DifferentiableAt ℝ f t :=
    (hf.eventually (by norm_num)).mono fun t ht => ht.differentiableAt (by norm_num)
  have hevE : ∀ᶠ z in 𝓝 x, partial2 (fun w : E2 => f (w 0)) z = 0 := by
    have hcont : Continuous (fun z : E2 => z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    exact (hcont.continuousAt.eventually hev).mono fun z hz => partial2_of_comp_fst_of_diff hz
  rw [partial22_def, Filter.EventuallyEq.fderiv_eq hevE]
  simp

/-! ### Part 2: 2D Graph-Domain Green's Theorem -/

private lemma continuous_partial1_of_contDiffAt {φ : E2 → ℝ} (S : Set E2)
    (hφ : ∀ x ∈ S, ContDiffAt ℝ 1 φ x) :
    ContinuousOn (partial1 φ) S := by
  intro x hx
  have hf : ContinuousAt (fderiv ℝ φ) x := (hφ x hx).continuousAt_fderiv (by norm_num)
  have hfun : partial1 φ = fun z => ContinuousLinearMap.apply ℝ ℝ e1 (fderiv ℝ φ z) :=
    funext fun z => partial1_def φ z
  rw [hfun]
  exact ((ContinuousLinearMap.apply ℝ ℝ e1).continuous.continuousAt.comp hf).continuousWithinAt

private lemma continuous_partial2_of_contDiffAt {φ : E2 → ℝ} (S : Set E2)
    (hφ : ∀ x ∈ S, ContDiffAt ℝ 1 φ x) :
    ContinuousOn (partial2 φ) S := by
  intro x hx
  have hf : ContinuousAt (fderiv ℝ φ) x := (hφ x hx).continuousAt_fderiv (by norm_num)
  have hfun : partial2 φ = fun z => ContinuousLinearMap.apply ℝ ℝ e2 (fderiv ℝ φ z) :=
    funext fun z => partial2_def φ z
  rw [hfun]
  exact ((ContinuousLinearMap.apply ℝ ℝ e2).continuous.continuousAt.comp hf).continuousWithinAt

/-- Leibniz rule for moving-endpoint interval integrals `y ↦ ∫ t in x_lo y..x_hi y, Q (t, y)`. -/
private lemma hasDerivAt_integral_strip {x_lo x_hi : ℝ → ℝ} {Q : E2 → ℝ}
    (hlo_cd : ContDiff ℝ 1 x_lo) (hhi_cd : ContDiff ℝ 1 x_hi)
    (hlt : ∀ y : ℝ, x_lo y < x_hi y)
    (hQ_cd : ∀ x : E2, x_lo (x 1) ≤ x 0 → x 0 ≤ x_hi (x 1) → ContDiffAt ℝ 1 Q x)
    (y₀ : ℝ) :
    HasDerivAt (fun y => ∫ t in (x_lo y)..(x_hi y), Q (mkE2 t y))
      (deriv x_hi y₀ * Q (mkE2 (x_hi y₀) y₀) - deriv x_lo y₀ * Q (mkE2 (x_lo y₀) y₀) +
        ∫ t in (x_lo y₀)..(x_hi y₀), partial2 Q (mkE2 t y₀)) y₀ := by
  let S : Set E2 := {x : E2 | x_lo (x 1) ≤ x 0 ∧ x 0 ≤ x_hi (x 1)}
  let L : ℝ → ℝ := fun y => x_hi y - x_lo y
  let Φ : ℝ × ℝ → E2 := fun p => mkE2 (L p.1 * p.2 + x_lo p.1) p.1
  let F : ℝ → ℝ → ℝ := fun y s => Q (Φ (y, s))
  let dF : ℝ → ℝ := fun s =>
    partial1 Q (Φ (y₀, s)) * ((deriv x_hi y₀ - deriv x_lo y₀) * s + deriv x_lo y₀) +
      partial2 Q (Φ (y₀, s))
  have hL_cd : ContDiff ℝ 1 L := hhi_cd.sub hlo_cd
  have hΦ_mem : ∀ p ∈ (univ : Set ℝ) ×ˢ Set.uIcc (0 : ℝ) 1, Φ p ∈ S := by
    intro p hp
    have hs : p.2 ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using hp.2
    simp only [S, mem_ofPred_eq, Φ, mkE2_zero, mkE2_one, L]
    constructor <;> nlinarith [hlt p.1, hs.1, hs.2]
  have hΦ_cd : ContDiff ℝ 1 Φ := by
    have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => L p.1 * p.2 + x_lo p.1) :=
      ((hL_cd.comp contDiff_fst).mul contDiff_snd).add (hlo_cd.comp contDiff_fst)
    exact contDiff_mkE2_uncurry.comp (h1.prodMk contDiff_fst)
  have hF_cd : ContDiffOn ℝ 1 F.uncurry ((univ : Set ℝ) ×ˢ Set.uIcc (0 : ℝ) 1) := by
    intro p hp
    have hmem := hΦ_mem p hp
    exact ((hQ_cd (Φ p) hmem.1 hmem.2).comp p hΦ_cd.contDiffAt).contDiffWithinAt
  -- Continuity of the sliced integrands on `[0, 1]`.
  have hΦs_cont : ContinuousOn (fun s => Φ (y₀, s)) (Set.uIcc 0 1) :=
    (hΦ_cd.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hΦs_maps : Set.MapsTo (fun s => Φ (y₀, s)) (Set.uIcc 0 1) S :=
    fun s hs => hΦ_mem (y₀, s) ⟨mem_univ _, hs⟩
  have hp1_cont : ContinuousOn (fun s => partial1 Q (Φ (y₀, s))) (Set.uIcc 0 1) :=
    (continuous_partial1_of_contDiffAt S fun x hx => hQ_cd x hx.1 hx.2).comp hΦs_cont hΦs_maps
  have hp2_cont : ContinuousOn (fun s => partial2 Q (Φ (y₀, s))) (Set.uIcc 0 1) :=
    (continuous_partial2_of_contDiffAt S fun x hx => hQ_cd x hx.1 hx.2).comp hΦs_cont hΦs_maps
  have hF0_cont : ContinuousOn (fun s => F y₀ s) (Set.uIcc 0 1) := by
    have hQ_cont : ContinuousOn Q S :=
      fun x hx => (hQ_cd x hx.1 hx.2).continuousAt.continuousWithinAt
    exact hQ_cont.comp hΦs_cont hΦs_maps
  have hlin_cont : ContinuousOn
      (fun s : ℝ => (deriv x_hi y₀ - deriv x_lo y₀) * s + deriv x_lo y₀) (Set.uIcc 0 1) :=
    ((continuous_const.mul continuous_id).add continuous_const).continuousOn
  have hdF_cont : ContinuousOn dF (Set.uIcc 0 1) := (hp1_cont.mul hlin_cont).add hp2_cont
  -- Change of variables: `∫ t in x_lo y..x_hi y, Q (t, y) = L y * ∫ s in 0..1, F y s`.
  have hcov : (fun y => ∫ t in (x_lo y)..(x_hi y), Q (mkE2 t y)) =
      fun y => L y * ∫ s in (0 : ℝ)..1, F y s := by
    funext y
    have h := intervalIntegral.mul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (c := L y) (d := x_lo y) (f := fun t => Q (mkE2 t y))
    simpa [F, Φ, L] using h.symm
  rw [hcov]
  -- Compute `HasDerivAt (fun y => F y s) (dF s) y₀` for each `s ∈ [0, 1]`.
  have hL_d : HasDerivAt L (deriv x_hi y₀ - deriv x_lo y₀) y₀ :=
    (hhi_cd.differentiable (by norm_num) y₀).hasDerivAt.sub
      (hlo_cd.differentiable (by norm_num) y₀).hasDerivAt
  have hFy_hasDeriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun y => F y s) (dF s) y₀ := by
    intro s hs
    have hmem := hΦ_mem (y₀, s) ⟨mem_univ _, hs⟩
    have hQdiff : DifferentiableAt ℝ Q (Φ (y₀, s)) :=
      (hQ_cd (Φ (y₀, s)) hmem.1 hmem.2).differentiableAt (by norm_num)
    have ht_d : HasDerivAt (fun y => L y * s + x_lo y)
        ((deriv x_hi y₀ - deriv x_lo y₀) * s + deriv x_lo y₀) y₀ :=
      (hL_d.mul_const s).add (hlo_cd.differentiable (by norm_num) y₀).hasDerivAt
    have hΦy_d : HasDerivAt (fun y => Φ (y, s))
        (((deriv x_hi y₀ - deriv x_lo y₀) * s + deriv x_lo y₀) • e1 + (1 : ℝ) • e2) y₀ := by
      have heq : (fun y => Φ (y, s)) = fun y => (L y * s + x_lo y) • e1 + y • e2 :=
        funext fun y => mkE2_eq_add _ _
      rw [heq]
      exact (ht_d.smul_const e1).add ((hasDerivAt_id y₀).smul_const e2)
    have hcomp := hQdiff.hasFDerivAt.comp_hasDerivAt_of_eq y₀ hΦy_d rfl
    rw [fderiv_apply_eq hQdiff] at hcomp
    simpa [Function.comp_def, F, dF] using hcomp
  -- Differentiate the fixed-limits integral `H y := ∫ s in 0..1, F y s`.
  have hH_fderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (x₀ := y₀) (u := univ) Filter.univ_mem hF_cd
  have hH_deriv : HasDerivAt (fun y => ∫ s in (0 : ℝ)..1, F y s)
      (∫ s in (0 : ℝ)..1, dF s) y₀ := by
    have hd := hH_fderiv.hasDerivAt
    have hfd_eq : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        fderiv ℝ (fun y => F y s) y₀ = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dF s) :=
      fun s hs => (hFy_hasDeriv s hs).hasFDerivAt.fderiv
    have h_int : IntervalIntegrable (fun s => fderiv ℝ (fun y => F y s) y₀) volume 0 1 := by
      have hcont_smul : ContinuousOn
          (fun s => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dF s)) (Set.uIcc 0 1) :=
        ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.continuousOn).comp
          hdF_cont (Set.mapsTo_univ _ _)
      exact (hcont_smul.congr hfd_eq).intervalIntegrable
    have happly : (∫ s in (0 : ℝ)..1, fderiv ℝ (fun y => F y s) y₀) (1 : ℝ) =
        ∫ s in (0 : ℝ)..1, dF s := by
      have hcomm := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm h_int
      rw [ContinuousLinearMap.apply_apply] at hcomm
      rw [← hcomm]
      refine intervalIntegral.integral_congr fun s hs => ?_
      simp [hfd_eq s hs]
    simpa [happly] using hd
  -- Product rule on `L y * H y` and FTC in `s` on `[0, 1]`.
  have hprod : HasDerivAt (fun y => L y * ∫ s in (0 : ℝ)..1, F y s)
      ((deriv x_hi y₀ - deriv x_lo y₀) * (∫ s in (0 : ℝ)..1, F y₀ s) +
        L y₀ * (∫ s in (0 : ℝ)..1, dF s)) y₀ :=
    hL_d.mul hH_deriv
  suffices hval : (deriv x_hi y₀ - deriv x_lo y₀) * (∫ s in (0 : ℝ)..1, F y₀ s) +
      L y₀ * (∫ s in (0 : ℝ)..1, dF s) =
      deriv x_hi y₀ * Q (mkE2 (x_hi y₀) y₀) - deriv x_lo y₀ * Q (mkE2 (x_lo y₀) y₀) +
        ∫ t in (x_lo y₀)..(x_hi y₀), partial2 Q (mkE2 t y₀) by
    rwa [hval] at hprod
  have hint1 : IntervalIntegrable
      (fun s => partial1 Q (Φ (y₀, s)) * ((deriv x_hi y₀ - deriv x_lo y₀) * s + deriv x_lo y₀))
      volume 0 1 := (hp1_cont.mul hlin_cont).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s => partial2 Q (Φ (y₀, s))) volume 0 1 :=
    hp2_cont.intervalIntegrable
  have hdF_split : ∫ s in (0 : ℝ)..1, dF s =
      (∫ s in (0 : ℝ)..1,
        partial1 Q (Φ (y₀, s)) * ((deriv x_hi y₀ - deriv x_lo y₀) * s + deriv x_lo y₀)) +
      (∫ s in (0 : ℝ)..1, partial2 Q (Φ (y₀, s))) :=
    intervalIntegral.integral_add hint1 hint2
  rw [hdF_split, mul_add]
  have hpart2 : L y₀ * (∫ s in (0 : ℝ)..1, partial2 Q (Φ (y₀, s))) =
      ∫ t in (x_lo y₀)..(x_hi y₀), partial2 Q (mkE2 t y₀) := by
    have h := intervalIntegral.mul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (c := L y₀) (d := x_lo y₀) (f := fun t => partial2 Q (mkE2 t y₀))
    simpa [Φ, L] using h
  rw [hpart2]
  have hftc_d : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u => ((deriv x_hi y₀ - deriv x_lo y₀) * u + deriv x_lo y₀) * F y₀ u)
        ((deriv x_hi y₀ - deriv x_lo y₀) * F y₀ s +
          L y₀ * (partial1 Q (Φ (y₀, s)) *
            ((deriv x_hi y₀ - deriv x_lo y₀) * s + deriv x_lo y₀))) s := by
    intro s hs
    have hmem := hΦ_mem (y₀, s) ⟨mem_univ _, hs⟩
    have hQdiff : DifferentiableAt ℝ Q (Φ (y₀, s)) :=
      (hQ_cd (Φ (y₀, s)) hmem.1 hmem.2).differentiableAt (by norm_num)
    have hlin_d : HasDerivAt (fun u => (deriv x_hi y₀ - deriv x_lo y₀) * u + deriv x_lo y₀)
        (deriv x_hi y₀ - deriv x_lo y₀) s := by
      simpa using
        ((hasDerivAt_id s).const_mul (deriv x_hi y₀ - deriv x_lo y₀)).add_const (deriv x_lo y₀)
    have hΦs_d : HasDerivAt (fun u => Φ (y₀, u)) (L y₀ • e1) s := by
      have heq : (fun u => Φ (y₀, u)) = fun u => (L y₀ * u + x_lo y₀) • e1 + y₀ • e2 :=
        funext fun u => mkE2_eq_add _ _
      rw [heq]
      have hu : HasDerivAt (fun u => L y₀ * u + x_lo y₀) (L y₀) s := by
        simpa using ((hasDerivAt_id s).const_mul (L y₀)).add_const (x_lo y₀)
      exact (hu.smul_const e1).add_const (y₀ • e2)
    have hFs_d : HasDerivAt (fun u => F y₀ u) (L y₀ * partial1 Q (Φ (y₀, s))) s := by
      have hcomp := hQdiff.hasFDerivAt.comp_hasDerivAt_of_eq s hΦs_d rfl
      rw [fderiv_apply_eq hQdiff] at hcomp
      simpa [Function.comp_def, F, mul_comm] using hcomp
    have hmul := hlin_d.mul hFs_d
    convert hmul using 1
    ring
  have hftc_int : IntervalIntegrable
      (fun s => (deriv x_hi y₀ - deriv x_lo y₀) * F y₀ s +
        L y₀ * (partial1 Q (Φ (y₀, s)) *
          ((deriv x_hi y₀ - deriv x_lo y₀) * s + deriv x_lo y₀))) volume 0 1 :=
    (hF0_cont.const_mul _).intervalIntegrable.add (hint1.const_mul _)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc_d hftc_int
  rw [intervalIntegral.integral_add (hF0_cont.const_mul _).intervalIntegrable
      (hint1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have hF1 : F y₀ 1 = Q (mkE2 (x_hi y₀) y₀) := by simp [F, Φ, L]
  have hF0 : F y₀ 0 = Q (mkE2 (x_lo y₀) y₀) := by simp [F, Φ, L]
  have hrhs : ((deriv x_hi y₀ - deriv x_lo y₀) * 1 + deriv x_lo y₀) * F y₀ 1 -
      ((deriv x_hi y₀ - deriv x_lo y₀) * 0 + deriv x_lo y₀) * F y₀ 0 =
      deriv x_hi y₀ * Q (mkE2 (x_hi y₀) y₀) - deriv x_lo y₀ * Q (mkE2 (x_lo y₀) y₀) := by
    rw [hF1, hF0]; ring
  linarith

/-- General 2D Green's theorem on a `2π`-periodic strip `x_lo(y) ≤ x ≤ x_hi(y)`. -/
private lemma green_graph_strip {x_lo x_hi : ℝ → ℝ} {P Q : E2 → ℝ}
    (hlo_per : Function.Periodic x_lo (2 * Real.pi))
    (hhi_per : Function.Periodic x_hi (2 * Real.pi))
    (hlo_cd : ContDiff ℝ 1 x_lo) (hhi_cd : ContDiff ℝ 1 x_hi)
    (hlt : ∀ y : ℝ, x_lo y < x_hi y)
    (hQ_per : Periodic2 Q)
    (hPQ_cd : ∀ x : E2, x_lo (x 1) ≤ x 0 → x 0 ≤ x_hi (x 1) →
      ContDiffAt ℝ 1 P x ∧ ContDiffAt ℝ 1 Q x) :
    ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ t in (x_lo y)..(x_hi y),
        (partial1 P (mkE2 t y) + partial2 Q (mkE2 t y)) =
      ∫ y in (0 : ℝ)..(2 * Real.pi),
        (P (mkE2 (x_hi y) y) - P (mkE2 (x_lo y) y) -
          (deriv x_hi y * Q (mkE2 (x_hi y) y) - deriv x_lo y * Q (mkE2 (x_lo y) y))) := by
  let S : Set E2 := {x : E2 | x_lo (x 1) ≤ x 0 ∧ x 0 ≤ x_hi (x 1)}
  have hP_cd : ∀ x ∈ S, ContDiffAt ℝ 1 P x := fun x hx => (hPQ_cd x hx.1 hx.2).1
  have hQ_cd : ∀ x ∈ S, ContDiffAt ℝ 1 Q x := fun x hx => (hPQ_cd x hx.1 hx.2).2
  have hinner_split : ∀ y : ℝ,
      ∫ t in (x_lo y)..(x_hi y), (partial1 P (mkE2 t y) + partial2 Q (mkE2 t y)) =
        (P (mkE2 (x_hi y) y) - P (mkE2 (x_lo y) y)) +
        ∫ t in (x_lo y)..(x_hi y), partial2 Q (mkE2 t y) := by
    intro y
    have hmaps : Set.MapsTo (fun t => mkE2 t y) (Set.uIcc (x_lo y) (x_hi y)) S := by
      intro t ht
      have ht' : t ∈ Set.Icc (x_lo y) (x_hi y) := by
        simpa [Set.uIcc_of_le (hlt y).le] using ht
      simpa [S] using ht'
    have hmk : Continuous (fun t => mkE2 t y) :=
      (contDiff_mkE2_uncurry (k := 1)).continuous.comp (continuous_id.prodMk continuous_const)
    have hp1 : IntervalIntegrable (fun t => partial1 P (mkE2 t y)) volume (x_lo y) (x_hi y) :=
      ((continuous_partial1_of_contDiffAt S hP_cd).comp hmk.continuousOn hmaps).intervalIntegrable
    have hp2 : IntervalIntegrable (fun t => partial2 Q (mkE2 t y)) volume (x_lo y) (x_hi y) :=
      ((continuous_partial2_of_contDiffAt S hQ_cd).comp hmk.continuousOn hmaps).intervalIntegrable
    have hd : ∀ t ∈ Set.uIcc (x_lo y) (x_hi y),
        HasDerivAt (fun s => P (mkE2 s y)) (partial1 P (mkE2 t y)) t := fun t ht =>
      hasDerivAt_comp_fst ((hP_cd (mkE2 t y) (hmaps ht)).differentiableAt (by norm_num))
    rw [intervalIntegral.integral_add hp1 hp2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd hp1]
  -- Continuity of outer integrands on `ℝ`.
  have hP_cont : ContinuousOn P S := fun x hx => (hP_cd x hx).continuousAt.continuousWithinAt
  have hQ_cont : ContinuousOn Q S := fun x hx => (hQ_cd x hx).continuousAt.continuousWithinAt
  have hP_hi_cont : Continuous (fun y => P (mkE2 (x_hi y) y)) := by
    have hmk : Continuous (fun y => mkE2 (x_hi y) y) :=
      (contDiff_mkE2_uncurry (k := 1)).continuous.comp (hhi_cd.continuous.prodMk continuous_id)
    exact hP_cont.comp_continuous hmk fun y => by simp [S, (hlt y).le]
  have hP_lo_cont : Continuous (fun y => P (mkE2 (x_lo y) y)) := by
    have hmk : Continuous (fun y => mkE2 (x_lo y) y) :=
      (contDiff_mkE2_uncurry (k := 1)).continuous.comp (hlo_cd.continuous.prodMk continuous_id)
    exact hP_cont.comp_continuous hmk fun y => by simp [S, (hlt y).le]
  have hQ_hi_cont : Continuous (fun y => deriv x_hi y * Q (mkE2 (x_hi y) y)) := by
    have hmk : Continuous (fun y => mkE2 (x_hi y) y) :=
      (contDiff_mkE2_uncurry (k := 1)).continuous.comp (hhi_cd.continuous.prodMk continuous_id)
    exact (hhi_cd.continuous_deriv (by norm_num)).mul
      (hQ_cont.comp_continuous hmk fun y => by simp [S, (hlt y).le])
  have hQ_lo_cont : Continuous (fun y => deriv x_lo y * Q (mkE2 (x_lo y) y)) := by
    have hmk : Continuous (fun y => mkE2 (x_lo y) y) :=
      (contDiff_mkE2_uncurry (k := 1)).continuous.comp (hlo_cd.continuous.prodMk continuous_id)
    exact (hlo_cd.continuous_deriv (by norm_num)).mul
      (hQ_cont.comp_continuous hmk fun y => by simp [S, (hlt y).le])
  have hQ2_cont : Continuous (fun y => ∫ t in (x_lo y)..(x_hi y), partial2 Q (mkE2 t y)) := by
    have hcov : (fun y => ∫ t in (x_lo y)..(x_hi y), partial2 Q (mkE2 t y)) =
        fun y => (x_hi y - x_lo y) *
          ∫ s in (0 : ℝ)..1, partial2 Q (mkE2 ((x_hi y - x_lo y) * s + x_lo y) y) := by
      funext y
      have h := intervalIntegral.mul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
        (c := x_hi y - x_lo y) (d := x_lo y) (f := fun t => partial2 Q (mkE2 t y))
      simpa using h.symm
    rw [hcov]
    refine (hhi_cd.continuous.sub hlo_cd.continuous).mul ?_
    let G₂ : ℝ → ℝ → ℝ := fun y s => partial2 Q (mkE2 ((x_hi y - x_lo y) * s + x_lo y) y)
    have hcont_p2 : ContinuousOn G₂.uncurry ((univ : Set ℝ) ×ˢ Set.uIcc (0 : ℝ) 1) := by
      have hΦ_cont : Continuous (fun p : ℝ × ℝ =>
          mkE2 ((x_hi p.1 - x_lo p.1) * p.2 + x_lo p.1) p.1) :=
        (contDiff_mkE2_uncurry (k := 1)).continuous.comp
          ((((hhi_cd.continuous.sub hlo_cd.continuous).comp continuous_fst).mul continuous_snd
            |>.add (hlo_cd.continuous.comp continuous_fst)).prodMk continuous_fst)
      refine (continuous_partial2_of_contDiffAt S hQ_cd).comp hΦ_cont.continuousOn ?_
      intro p hp
      have hs : p.2 ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le (zero_le_one' ℝ)] using hp.2
      simp only [S, mem_ofPred_eq, mkE2_zero, mkE2_one]
      constructor <;> nlinarith [hlt p.1, hs.1, hs.2]
    have hcd0 : ContDiffOn ℝ 0 (fun y => ∫ s in (0 : ℝ)..1, G₂ y s) univ :=
      (contDiffOn_zero.mpr hcont_p2).parametric_intervalIntegral isOpen_univ
    exact continuousOn_univ.mp (contDiffOn_zero.mp hcd0)
  -- Apply FTC in `y` on `[0, 2π]` to `G y := ∫ t in x_lo y..x_hi y, Q (mkE2 t y)`.
  have hG_ftc : ∫ y in (0 : ℝ)..(2 * Real.pi),
      (deriv x_hi y * Q (mkE2 (x_hi y) y) - deriv x_lo y * Q (mkE2 (x_lo y) y) +
        ∫ t in (x_lo y)..(x_hi y), partial2 Q (mkE2 t y)) = 0 := by
    have hd : ∀ y ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun y => ∫ t in (x_lo y)..(x_hi y), Q (mkE2 t y))
          (deriv x_hi y * Q (mkE2 (x_hi y) y) - deriv x_lo y * Q (mkE2 (x_lo y) y) +
            ∫ t in (x_lo y)..(x_hi y), partial2 Q (mkE2 t y)) y :=
      fun y _ => hasDerivAt_integral_strip hlo_cd hhi_cd hlt (fun x h1 h2 => hQ_cd x ⟨h1, h2⟩) y
    have hint : IntervalIntegrable
        (fun y => deriv x_hi y * Q (mkE2 (x_hi y) y) - deriv x_lo y * Q (mkE2 (x_lo y) y) +
          ∫ t in (x_lo y)..(x_hi y), partial2 Q (mkE2 t y)) volume 0 (2 * Real.pi) :=
      ((hQ_hi_cont.sub hQ_lo_cont).add hQ2_cont).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have hperG : (∫ t in (x_lo (2 * Real.pi))..(x_hi (2 * Real.pi)), Q (mkE2 t (2 * Real.pi))) =
        ∫ t in (x_lo 0)..(x_hi 0), Q (mkE2 t 0) := by
      have hlo0 : x_lo (2 * Real.pi) = x_lo 0 := by simpa using hlo_per 0
      have hhi0 : x_hi (2 * Real.pi) = x_hi 0 := by simpa using hhi_per 0
      rw [hlo0, hhi0]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hsh : mkE2 t (2 * Real.pi) = shift2 (mkE2 t 0) (2 * Real.pi) := by
        rw [shift2_def]; simp
      rw [hsh]
      exact (periodic2_def Q).mp hQ_per (mkE2 t 0)
    linarith
  have hint_P : IntervalIntegrable
      (fun y => P (mkE2 (x_hi y) y) - P (mkE2 (x_lo y) y)) volume 0 (2 * Real.pi) :=
    (hP_hi_cont.sub hP_lo_cont).intervalIntegrable _ _
  have hint_Qbdry : IntervalIntegrable
      (fun y => deriv x_hi y * Q (mkE2 (x_hi y) y) - deriv x_lo y * Q (mkE2 (x_lo y) y))
      volume 0 (2 * Real.pi) :=
    (hQ_hi_cont.sub hQ_lo_cont).intervalIntegrable _ _
  have hint_Q2 : IntervalIntegrable
      (fun y => ∫ t in (x_lo y)..(x_hi y), partial2 Q (mkE2 t y)) volume 0 (2 * Real.pi) :=
    hQ2_cont.intervalIntegrable _ _
  rw [intervalIntegral.integral_congr fun y _ => hinner_split y]
  rw [intervalIntegral.integral_add hint_P hint_Q2]
  rw [intervalIntegral.integral_sub hint_P hint_Qbdry]
  rw [intervalIntegral.integral_add hint_Qbdry hint_Q2] at hG_ftc
  linarith

/-- 2D Green's theorem on the `2π`-periodic upstream graph domain `a ≤ x¹ ≤ x_s(x²)`. -/
theorem green_graph_upstream {a : ℝ} {x_s : ℝ → ℝ} {P Q : E2 → ℝ}
    (hxs_per : Function.Periodic x_s (2 * Real.pi))
    (hxs_cd : ContDiff ℝ 1 x_s)
    (hxs_gt : ∀ y : ℝ, a < x_s y)
    (_hP_per : Periodic2 P) (hQ_per : Periodic2 Q)
    (hPQ_cd : ∀ x ∈ closedUpstream a x_s, ContDiffAt ℝ 1 P x ∧ ContDiffAt ℝ 1 Q x) :
    ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ t in a..(x_s y),
        (partial1 P (mkE2 t y) + partial2 Q (mkE2 t y)) =
      ∫ y in (0 : ℝ)..(2 * Real.pi),
        (P (mkE2 (x_s y) y) - deriv x_s y * Q (mkE2 (x_s y) y) - P (mkE2 a y)) := by
  have h := green_graph_strip (x_lo := fun _ => a) (x_hi := x_s)
    (fun _ => rfl) hxs_per contDiff_const hxs_cd hxs_gt hQ_per
    (fun x h1 h2 => hPQ_cd x (mem_closedUpstream.mpr ⟨h1, h2⟩))
  rw [h]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [deriv_const', zero_mul, sub_zero]
  ring

/-- 2D Green's theorem on the `2π`-periodic downstream graph domain `x_s(x²) ≤ x¹ ≤ b`. -/
theorem green_graph_downstream {b : ℝ} {x_s : ℝ → ℝ} {P Q : E2 → ℝ}
    (hxs_per : Function.Periodic x_s (2 * Real.pi))
    (hxs_cd : ContDiff ℝ 1 x_s)
    (hxs_lt : ∀ y : ℝ, x_s y < b)
    (_hP_per : Periodic2 P) (hQ_per : Periodic2 Q)
    (hPQ_cd : ∀ x ∈ closedDownstream b x_s, ContDiffAt ℝ 1 P x ∧ ContDiffAt ℝ 1 Q x) :
    ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ t in (x_s y)..b,
        (partial1 P (mkE2 t y) + partial2 Q (mkE2 t y)) =
      ∫ y in (0 : ℝ)..(2 * Real.pi),
        (P (mkE2 b y) - (P (mkE2 (x_s y) y) - deriv x_s y * Q (mkE2 (x_s y) y))) := by
  have h := green_graph_strip (x_lo := x_s) (x_hi := fun _ => b)
    hxs_per (fun _ => rfl) hxs_cd contDiff_const hxs_lt hQ_per
    (fun x h1 h2 => hPQ_cd x (mem_closedDownstream.mpr ⟨h1, h2⟩))
  rw [h]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [deriv_const', zero_mul, zero_sub]
  ring

/-! ### Part 3: Topology, Elliptic Maximum Principle, Hopf Lemma, and Interior Balls -/

/-- A continuous `2π`-periodic function strictly below `b` has a uniform upper bound `< b`. -/
private lemma exists_upper_bound_of_periodic {b : ℝ} {x_s : ℝ → ℝ}
    (hxs_per : Function.Periodic x_s (2 * Real.pi))
    (hxs_cont : Continuous x_s) (hxs_lt : ∀ y : ℝ, x_s y < b) :
    ∃ M < b, ∀ y : ℝ, x_s y ≤ M := by
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    Set.nonempty_Icc.mpr (by positivity)
  obtain ⟨y₀, hy₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hxs_cont.continuousOn
  refine ⟨x_s y₀, hxs_lt y₀, fun y => ?_⟩
  have hT : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊y / (2 * Real.pi)⌋
  have hrem_mem : y - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    constructor
    · have h1 : (k : ℝ) ≤ y / (2 * Real.pi) := Int.floor_le _
      have h2 := (le_div_iff₀ hT).mp h1
      linarith
    · have h1 : y / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h2 := (div_lt_iff₀ hT).mp h1
      linarith
  have hper_eq : x_s y = x_s (y - (k : ℝ) * (2 * Real.pi)) := by
    have h := hxs_per.int_mul k (y - (k : ℝ) * (2 * Real.pi))
    simpa [sub_add_cancel] using h
  rw [hper_eq]
  exact hmax hrem_mem

/-- The open downstream region `Ω⁺ = {(x¹, x²) | x_s(x²) < x¹ < b}` is open in `E2`. -/
theorem isOpen_downstreamRegion {b : ℝ} {x_s : ℝ → ℝ} (hxs : Continuous x_s) :
    IsOpen (downstreamRegion b x_s) := by
  have h0 : Continuous (fun x : E2 => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous (fun x : E2 => x_s (x 1)) :=
    hxs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hset : downstreamRegion b x_s = {x : E2 | x_s (x 1) < x 0} ∩ {x : E2 | x 0 < b} := by
    ext x; simp
  rw [hset]
  exact (isOpen_lt h1 h0).inter (isOpen_lt h0 continuous_const)

/-- The open downstream region `Ω⁺` is preconnected for continuous `2π`-periodic `x_s < b`. -/
theorem isPreconnected_downstreamRegion {b : ℝ} {x_s : ℝ → ℝ}
    (hxs_per : Function.Periodic x_s (2 * Real.pi))
    (hxs_cont : Continuous x_s) (hxs_lt : ∀ y : ℝ, x_s y < b) :
    IsPreconnected (downstreamRegion b x_s) := by
  obtain ⟨M, hMb, hMle⟩ := exists_upper_bound_of_periodic hxs_per hxs_cont hxs_lt
  set m : ℝ := (M + b) / 2 with hm
  have hMm : M < m := by rw [hm]; linarith
  have hmb : m < b := by rw [hm]; linarith
  have hbase : mkE2 m 0 ∈ downstreamRegion b x_s := by
    simp only [mem_downstreamRegion, mkE2_zero, mkE2_one]
    exact ⟨(hMle 0).trans_lt hMm, hmb⟩
  have hpc : IsPathConnected (downstreamRegion b x_s) := by
    refine ⟨mkE2 m 0, hbase, fun x hx => ?_⟩
    rw [mem_downstreamRegion] at hx
    have hj1 : JoinedIn (downstreamRegion b x_s) (mkE2 m 0) (mkE2 m (x 1)) := by
      refine ⟨{
        toFun := fun t => mkE2 m ((t : ℝ) * x 1)
        continuous_toFun := (contDiff_mkE2_uncurry (k := 1)).continuous.comp
          (continuous_const.prodMk (continuous_subtype_val.mul continuous_const))
        source' := by simp
        target' := by simp
      }, fun t => ?_⟩
      change mkE2 m ((t : ℝ) * x 1) ∈ downstreamRegion b x_s
      simp only [mem_downstreamRegion, mkE2_zero, mkE2_one]
      exact ⟨(hMle _).trans_lt hMm, hmb⟩
    have hj2 : JoinedIn (downstreamRegion b x_s) (mkE2 m (x 1)) x := by
      refine ⟨{
        toFun := fun t => mkE2 ((1 - (t : ℝ)) * m + (t : ℝ) * x 0) (x 1)
        continuous_toFun := (contDiff_mkE2_uncurry (k := 1)).continuous.comp
          (((continuous_const.sub continuous_subtype_val).mul continuous_const |>.add
            (continuous_subtype_val.mul continuous_const)).prodMk continuous_const)
        source' := by simp
        target' := by simp
      }, fun t => ?_⟩
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      change mkE2 ((1 - (t : ℝ)) * m + (t : ℝ) * x 0) (x 1) ∈ downstreamRegion b x_s
      simp only [mem_downstreamRegion, mkE2_zero, mkE2_one]
      have hxs_m : x_s (x 1) < m := (hMle (x 1)).trans_lt hMm
      rcases eq_or_lt_of_le ht0 with h0 | hpos
      · rw [← h0]; exact ⟨by linarith, by linarith⟩
      · constructor <;> nlinarith [hx.1, hx.2, hxs_m, hmb]
    exact hj1.trans hj2
  exact hpc.isConnected.isPreconnected

/-! #### Diagonal elliptic operator bridge to `TauCeti.PDE` -/

private noncomputable def diagMat (a11 a22 : E2 → ℝ) (x : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![a11 x, a22 x]

private noncomputable def driftVec (b1 b2 : E2 → ℝ) (x : E2) : E2 :=
  mkE2 (b1 x) (b2 x)

private lemma diagMat_toQuadraticForm' (a11 a22 : E2 → ℝ) (x ξ : E2) :
    (diagMat a11 a22 x).toQuadraticForm' ξ = a11 x * (ξ 0) ^ 2 + a22 x * (ξ 1) ^ 2 := by
  simp only [diagMat, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec_diagonal,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma diagMat_trace (a11 a22 : E2 → ℝ) (x : E2) :
    (diagMat a11 a22 x).trace = a11 x + a22 x := by
  simp [diagMat, Matrix.trace, Fin.sum_univ_two]

private lemma diagMat_elliptic {a11 a22 : E2 → ℝ} {x : E2} {lam : ℝ}
    (h1 : lam ≤ a11 x) (h2 : lam ≤ a22 x) (ξ : E2) :
    lam * ‖ξ‖ ^ 2 ≤ (diagMat a11 a22 x).toQuadraticForm' ξ := by
  rw [mkE2_norm_sq, diagMat_toQuadraticForm']
  nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]

private lemma driftVec_norm_le {b1 b2 : E2 → ℝ} {x : E2} {B : ℝ}
    (h1 : |b1 x| ≤ B) (h2 : |b2 x| ≤ B) :
    ‖driftVec b1 b2 x‖ ≤ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg (b1 x)).trans h1
  have hsq : ‖driftVec b1 b2 x‖ ^ 2 ≤ (2 * B) ^ 2 := by
    rw [mkE2_norm_sq]
    simp only [driftVec, mkE2_zero, mkE2_one]
    have hb1sq : (b1 x) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (b1 x)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hb2sq : (b2 x) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (b2 x)]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith [sq_nonneg B]
  exact le_of_sq_le_sq hsq (by linarith)

private lemma diagOp_eq {a11 a22 b1 b2 ψ : E2 → ℝ} {x : E2} (hcd : ContDiffAt ℝ 2 ψ x) :
    ∑ i : Fin 2, ∑ j : Fin 2,
        diagMat a11 a22 x i j *
          fderiv ℝ (fderiv ℝ ψ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ ψ x (driftVec b1 b2 x) =
    a11 x * partial11 ψ x + a22 x * partial22 ψ x +
      b1 x * partial1 ψ x + b2 x * partial2 ψ x := by
  simp only [Fin.sum_univ_two, diagMat, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_ne ![a11 x, a22 x] (by decide : (0 : Fin 2) ≠ 1),
    Matrix.diagonal_apply_ne ![a11 x, a22 x] (by decide : (1 : Fin 2) ≠ 0),
    zero_mul, add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fderiv_fderiv_e1_e1 hcd, fderiv_fderiv_e2_e2 hcd,
    fderiv_apply_eq (hcd.differentiableAt (by norm_num))]
  simp only [driftVec, mkE2_zero, mkE2_one]
  ring

private lemma partial1_neg {ψ : E2 → ℝ} {x : E2} :
    partial1 (fun z => -ψ z) x = -partial1 ψ x := by
  rw [partial1_def, partial1_def, fderiv_fun_neg]
  rfl

private lemma partial2_neg {ψ : E2 → ℝ} {x : E2} :
    partial2 (fun z => -ψ z) x = -partial2 ψ x := by
  rw [partial2_def, partial2_def, fderiv_fun_neg]
  rfl

private lemma partial11_neg {ψ : E2 → ℝ} {x : E2} :
    partial11 (fun z => -ψ z) x = -partial11 ψ x := by
  rw [partial11_def, partial11_def]
  have h : partial1 (fun z => -ψ z) = fun z => -partial1 ψ z := funext fun _ => partial1_neg
  rw [h, fderiv_fun_neg]
  rfl

private lemma partial22_neg {ψ : E2 → ℝ} {x : E2} :
    partial22 (fun z => -ψ z) x = -partial22 ψ x := by
  rw [partial22_def, partial22_def]
  have h : partial2 (fun z => -ψ z) = fun z => -partial2 ψ z := funext fun _ => partial2_neg
  rw [h, fderiv_fun_neg]
  rfl

/-- Strong maximum principle for a diagonal elliptic PDE on `downstreamRegion b x_s`. -/
theorem strongMaxPrinciple_downstream {b lam Λ B : ℝ} {x_s : ℝ → ℝ}
    {a11 a22 b1 b2 ψ : E2 → ℝ} {p : E2}
    (hxs_per : Function.Periodic x_s (2 * Real.pi))
    (hxs_cont : Continuous x_s) (hxs_lt : ∀ y : ℝ, x_s y < b)
    (hp : p ∈ downstreamRegion b x_s)
    (hlam : 0 < lam)
    (ha11_lo : ∀ x ∈ downstreamRegion b x_s, lam ≤ a11 x)
    (ha22_lo : ∀ x ∈ downstreamRegion b x_s, lam ≤ a22 x)
    (ha11_hi : ∀ x ∈ downstreamRegion b x_s, a11 x ≤ Λ)
    (ha22_hi : ∀ x ∈ downstreamRegion b x_s, a22 x ≤ Λ)
    (hb1 : ∀ x ∈ downstreamRegion b x_s, |b1 x| ≤ B)
    (hb2 : ∀ x ∈ downstreamRegion b x_s, |b2 x| ≤ B)
    (hcd : ∀ x ∈ downstreamRegion b x_s, ContDiffAt ℝ 2 ψ x)
    (hpde : ∀ x ∈ downstreamRegion b x_s,
      a11 x * partial11 ψ x + a22 x * partial22 ψ x +
        b1 x * partial1 ψ x + b2 x * partial2 ψ x = 0)
    (hmax : IsMaxOn ψ (downstreamRegion b x_s) p) :
    Set.EqOn ψ (fun _ => ψ p) (downstreamRegion b x_s) := by
  have hopen := isOpen_downstreamRegion (b := b) hxs_cont
  have hconn := isPreconnected_downstreamRegion hxs_per hxs_cont hxs_lt
  refine TauCeti.PDE.eqOn_const_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isMaxOn
    (a := diagMat a11 a22) (b := driftVec b1 b2) hopen hp hconn hcd ?_ ?_ ?_ ?_ hmax
  · intro x hx
    refine ⟨lam, hlam, Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz ξ => ?_⟩
    exact diagMat_elliptic (ha11_lo z hz) (ha22_lo z hz) ξ
  · intro x hx
    exact Filter.isBoundedUnder_of_eventually_le (a := 2 * Λ)
      (Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz => by
        rw [diagMat_trace]; linarith [ha11_hi z hz, ha22_hi z hz])
  · intro x hx
    exact Filter.isBoundedUnder_of_eventually_le (a := 2 * B)
      (Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz =>
        driftVec_norm_le (hb1 z hz) (hb2 z hz))
  · intro x hx
    rw [diagOp_eq (hcd x hx), hpde x hx]

/-- Strong minimum principle for a diagonal elliptic PDE on `downstreamRegion b x_s`. -/
theorem strongMinPrinciple_downstream {b lam Λ B : ℝ} {x_s : ℝ → ℝ}
    {a11 a22 b1 b2 ψ : E2 → ℝ} {p : E2}
    (hxs_per : Function.Periodic x_s (2 * Real.pi))
    (hxs_cont : Continuous x_s) (hxs_lt : ∀ y : ℝ, x_s y < b)
    (hp : p ∈ downstreamRegion b x_s)
    (hlam : 0 < lam)
    (ha11_lo : ∀ x ∈ downstreamRegion b x_s, lam ≤ a11 x)
    (ha22_lo : ∀ x ∈ downstreamRegion b x_s, lam ≤ a22 x)
    (ha11_hi : ∀ x ∈ downstreamRegion b x_s, a11 x ≤ Λ)
    (ha22_hi : ∀ x ∈ downstreamRegion b x_s, a22 x ≤ Λ)
    (hb1 : ∀ x ∈ downstreamRegion b x_s, |b1 x| ≤ B)
    (hb2 : ∀ x ∈ downstreamRegion b x_s, |b2 x| ≤ B)
    (hcd : ∀ x ∈ downstreamRegion b x_s, ContDiffAt ℝ 2 ψ x)
    (hpde : ∀ x ∈ downstreamRegion b x_s,
      a11 x * partial11 ψ x + a22 x * partial22 ψ x +
        b1 x * partial1 ψ x + b2 x * partial2 ψ x = 0)
    (hmin : IsMinOn ψ (downstreamRegion b x_s) p) :
    Set.EqOn ψ (fun _ => ψ p) (downstreamRegion b x_s) := by
  have hneg := strongMaxPrinciple_downstream (ψ := fun z => -ψ z)
    hxs_per hxs_cont hxs_lt hp hlam ha11_lo ha22_lo ha11_hi ha22_hi hb1 hb2
    (fun x hx => (hcd x hx).neg)
    (fun x hx => by
      rw [partial11_neg, partial22_neg, partial1_neg, partial2_neg]
      linarith [hpde x hx])
    (fun x hx => neg_le_neg (hmin hx))
  intro x hx
  have hx' := hneg hx
  linarith

/-- Hopf boundary-point lemma (maximum version) on an interior ball in `downstreamRegion b x_s`:
the outward normal derivative at `x₀ ∈ ∂B(y, R)` is strictly positive. -/
theorem hopfLemma_ball_max {b lam Λ B R : ℝ} {x_s : ℝ → ℝ}
    {a11 a22 b1 b2 ψ : E2 → ℝ} {y x₀ : E2}
    (hR : 0 < R)
    (hball : Metric.ball y R ⊆ downstreamRegion b x_s)
    (hx₀ : x₀ ∈ Metric.sphere y R)
    (hlam : 0 < lam)
    (ha11_lo : ∀ x ∈ downstreamRegion b x_s, lam ≤ a11 x)
    (ha22_lo : ∀ x ∈ downstreamRegion b x_s, lam ≤ a22 x)
    (ha11_hi : ∀ x ∈ downstreamRegion b x_s, a11 x ≤ Λ)
    (ha22_hi : ∀ x ∈ downstreamRegion b x_s, a22 x ≤ Λ)
    (hb1 : ∀ x ∈ downstreamRegion b x_s, |b1 x| ≤ B)
    (hb2 : ∀ x ∈ downstreamRegion b x_s, |b2 x| ≤ B)
    (hcd : ∀ x ∈ downstreamRegion b x_s, ContDiffAt ℝ 2 ψ x)
    (hdiff : DifferentiableAt ℝ ψ x₀)
    (hpde : ∀ x ∈ downstreamRegion b x_s,
      a11 x * partial11 ψ x + a22 x * partial22 ψ x +
        b1 x * partial1 ψ x + b2 x * partial2 ψ x = 0)
    (hlt : ∀ x ∈ Metric.ball y R, ψ x < ψ x₀) :
    0 < fderiv ℝ ψ x₀ (R⁻¹ • (x₀ - y)) := by
  have hline : HasDerivAt (fun t : ℝ => x₀ + t • (R⁻¹ • (x₀ - y))) (R⁻¹ • (x₀ - y)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (R⁻¹ • (x₀ - y))).const_add x₀
  have hd : HasDerivAt (fun t : ℝ => ψ (x₀ + t • (R⁻¹ • (x₀ - y))))
      (fderiv ℝ ψ x₀ (R⁻¹ • (x₀ - y))) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  exact TauCeti.PDE.pos_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv
    (a := diagMat a11 a22) (b := driftVec b1 b2) (c := fun _ => (0 : ℝ))
    (Λ := 2 * Λ) (β := 2 * B) (γ := 0)
    hR hx₀ hlam
    (fun x hx ξ => diagMat_elliptic (ha11_lo x (hball hx)) (ha22_lo x (hball hx)) ξ)
    (fun x hx => by
      rw [diagMat_trace]; linarith [ha11_hi x (hball hx), ha22_hi x (hball hx)])
    (fun x hx => driftVec_norm_le (hb1 x (hball hx)) (hb2 x (hball hx)))
    (fun _ _ => le_rfl)
    (fun x hx => hcd x (hball hx))
    hdiff.continuousAt.continuousWithinAt
    (fun x hx => by
      simp only [zero_mul]
      rw [diagOp_eq (hcd x (hball hx)), hpde x (hball hx)])
    hlt
    (Or.inl fun _ _ => rfl)
    hd.hasDerivWithinAt

/-- Hopf boundary-point lemma (minimum version) on an interior ball in `downstreamRegion b x_s`:
the outward normal derivative at `x₀ ∈ ∂B(y, R)` is strictly negative. -/
theorem hopfLemma_ball_min {b lam Λ B R : ℝ} {x_s : ℝ → ℝ}
    {a11 a22 b1 b2 ψ : E2 → ℝ} {y x₀ : E2}
    (hR : 0 < R)
    (hball : Metric.ball y R ⊆ downstreamRegion b x_s)
    (hx₀ : x₀ ∈ Metric.sphere y R)
    (hlam : 0 < lam)
    (ha11_lo : ∀ x ∈ downstreamRegion b x_s, lam ≤ a11 x)
    (ha22_lo : ∀ x ∈ downstreamRegion b x_s, lam ≤ a22 x)
    (ha11_hi : ∀ x ∈ downstreamRegion b x_s, a11 x ≤ Λ)
    (ha22_hi : ∀ x ∈ downstreamRegion b x_s, a22 x ≤ Λ)
    (hb1 : ∀ x ∈ downstreamRegion b x_s, |b1 x| ≤ B)
    (hb2 : ∀ x ∈ downstreamRegion b x_s, |b2 x| ≤ B)
    (hcd : ∀ x ∈ downstreamRegion b x_s, ContDiffAt ℝ 2 ψ x)
    (hdiff : DifferentiableAt ℝ ψ x₀)
    (hpde : ∀ x ∈ downstreamRegion b x_s,
      a11 x * partial11 ψ x + a22 x * partial22 ψ x +
        b1 x * partial1 ψ x + b2 x * partial2 ψ x = 0)
    (hgt : ∀ x ∈ Metric.ball y R, ψ x₀ < ψ x) :
    fderiv ℝ ψ x₀ (R⁻¹ • (x₀ - y)) < 0 := by
  have hpos := hopfLemma_ball_max (ψ := fun z => -ψ z)
    hR hball hx₀ hlam ha11_lo ha22_lo ha11_hi ha22_hi hb1 hb2
    (fun x hx => (hcd x hx).neg) hdiff.neg
    (fun x hx => by
      rw [partial11_neg, partial22_neg, partial1_neg, partial2_neg]
      linarith [hpde x hx])
    (fun x hx => neg_lt_neg (hgt x hx))
  rw [fderiv_fun_neg] at hpos
  simp only [neg_apply] at hpos
  linarith

/-! #### Interior ball geometric lemmas -/

private lemma dist_mkE2_horiz (c₁ c₂ y₀ : ℝ) :
    dist (mkE2 c₁ y₀) (mkE2 c₂ y₀) = |c₁ - c₂| := by
  rw [dist_eq_norm]
  have hsub : mkE2 c₁ y₀ - mkE2 c₂ y₀ = (c₁ - c₂) • e1 := by
    ext i
    fin_cases i <;> simp
  rw [hsub, norm_smul, Real.norm_eq_abs, e1_def, PiLp.norm_single, norm_one, mul_one]

/-- Every point on the exit boundary `Σ₁ = {b} × ℝ` admits an interior ball in `Ω⁺`. -/
theorem interiorBall_exitBoundary {b : ℝ} {x_s : ℝ → ℝ}
    (hxs_per : Function.Periodic x_s (2 * Real.pi))
    (hxs_cont : Continuous x_s) (hxs_lt : ∀ y : ℝ, x_s y < b) (y₀ : ℝ) :
    ∃ R > 0,
      Metric.ball (mkE2 (b - R) y₀) R ⊆ downstreamRegion b x_s ∧
      mkE2 b y₀ ∈ Metric.sphere (mkE2 (b - R) y₀) R := by
  obtain ⟨M, hMb, hMle⟩ := exists_upper_bound_of_periodic hxs_per hxs_cont hxs_lt
  refine ⟨(b - M) / 2, by linarith, ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h0 : |x 0 - (b - (b - M) / 2)| < (b - M) / 2 := by
      have hle : |x 0 - (b - (b - M) / 2)| ≤ ‖x - mkE2 (b - (b - M) / 2) y₀‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (x - mkE2 (b - (b - M) / 2) y₀) (0 : Fin 2)
      exact hle.trans_lt hx
    rw [abs_lt] at h0
    rw [mem_downstreamRegion]
    exact ⟨(hMle (x 1)).trans_lt (by linarith), by linarith⟩
  · rw [Metric.mem_sphere, dist_mkE2_horiz]
    rw [sub_sub_cancel, abs_of_pos (by linarith)]

/-- A global maximum point of `x_s` on the shock curve admits an interior ball in `Ω⁺`. -/
theorem interiorBall_shock_of_isMax {b y_hat : ℝ} {x_s : ℝ → ℝ}
    (hmax : ∀ y : ℝ, x_s y ≤ x_s y_hat) (hlt : x_s y_hat < b) :
    ∃ R > 0,
      Metric.ball (mkE2 (x_s y_hat + R) y_hat) R ⊆ downstreamRegion b x_s ∧
      mkE2 (x_s y_hat) y_hat ∈ Metric.sphere (mkE2 (x_s y_hat + R) y_hat) R := by
  refine ⟨(b - x_s y_hat) / 2, by linarith, ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h0 : |x 0 - (x_s y_hat + (b - x_s y_hat) / 2)| < (b - x_s y_hat) / 2 := by
      have hle : |x 0 - (x_s y_hat + (b - x_s y_hat) / 2)| ≤
          ‖x - mkE2 (x_s y_hat + (b - x_s y_hat) / 2) y_hat‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (x - mkE2 (x_s y_hat + (b - x_s y_hat) / 2) y_hat) (0 : Fin 2)
      exact hle.trans_lt hx
    rw [abs_lt] at h0
    rw [mem_downstreamRegion]
    exact ⟨(hmax (x 1)).trans_lt (by linarith), by linarith⟩
  · rw [Metric.mem_sphere, dist_mkE2_horiz]
    have h : x_s y_hat - (x_s y_hat + (b - x_s y_hat) / 2) = -((b - x_s y_hat) / 2) := by ring
    rw [h, abs_neg, abs_of_pos (by linarith)]

/-- Any shock point with a local quadratic upper bound `x_s(y) ≤ x_s(y₀) + M(y - y₀)²`
admits an interior ball in `Ω⁺`. -/
theorem interiorBall_shock_of_quad_upper {b y₀ : ℝ} {x_s : ℝ → ℝ}
    (hlt : x_s y₀ < b)
    (hquad : ∃ δ > 0, ∃ M ≥ 0, ∀ y : ℝ, |y - y₀| < δ → x_s y ≤ x_s y₀ + M * (y - y₀) ^ 2) :
    ∃ R > 0,
      Metric.ball (mkE2 (x_s y₀ + R) y₀) R ⊆ downstreamRegion b x_s ∧
      mkE2 (x_s y₀) y₀ ∈ Metric.sphere (mkE2 (x_s y₀ + R) y₀) R := by
  obtain ⟨δ, hδ, M, hM, hbound⟩ := hquad
  let R : ℝ := min ((b - x_s y₀) / 2) (min δ (1 / (2 * M + 1)))
  have h2M1 : 0 < 2 * M + 1 := by linarith
  have hR_pos : 0 < R :=
    lt_min (by linarith) (lt_min hδ (one_div_pos.mpr h2M1))
  have hR_b : R ≤ (b - x_s y₀) / 2 := min_le_left _ _
  have hR_δ : R ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hR_M : R ≤ 1 / (2 * M + 1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R, hR_pos, ?_, ?_⟩
  · intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hsq : (x 0 - (x_s y₀ + R)) ^ 2 + (x 1 - y₀) ^ 2 < R ^ 2 := by
      have h1 : ‖x - mkE2 (x_s y₀ + R) y₀‖ ^ 2 < R ^ 2 :=
        pow_lt_pow_left₀ hx (norm_nonneg _) (by decide)
      rw [mkE2_norm_sq] at h1
      simpa using h1
    have hv_lt : |x 1 - y₀| < δ := by
      have hle : |x 1 - y₀| ≤ ‖x - mkE2 (x_s y₀ + R) y₀‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (x - mkE2 (x_s y₀ + R) y₀) (1 : Fin 2)
      exact (hle.trans_lt hx).trans_le hR_δ
    have hu_lt : x 0 < b := by
      have hle : |x 0 - (x_s y₀ + R)| ≤ ‖x - mkE2 (x_s y₀ + R) y₀‖ := by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (x - mkE2 (x_s y₀ + R) y₀) (0 : Fin 2)
      have habs : |x 0 - (x_s y₀ + R)| < R := hle.trans_lt hx
      rw [abs_lt] at habs
      linarith
    have h2RM : 2 * R * M ≤ 1 := by
      have h1 : R * (2 * M + 1) ≤ 1 := (le_div_iff₀ h2M1).mp hR_M
      nlinarith
    have hxs_le : x_s (x 1) ≤ x_s y₀ + M * (x 1 - y₀) ^ 2 := hbound (x 1) hv_lt
    have h_u_gt : M * (x 1 - y₀) ^ 2 < x 0 - x_s y₀ := by
      set u := x 0 - x_s y₀
      set v := x 1 - y₀
      have hsq' : (u - R) ^ 2 + v ^ 2 < R ^ 2 := by
        convert hsq using 2
        ring
      have h2Ru : u ^ 2 + v ^ 2 < 2 * R * u := by nlinarith
      have hprod : 2 * R * (M * v ^ 2) < 2 * R * u := by
        have h1 : (2 * R * M) * v ^ 2 ≤ 1 * v ^ 2 :=
          mul_le_mul_of_nonneg_right h2RM (sq_nonneg v)
        nlinarith [sq_nonneg u]
      nlinarith
    rw [mem_downstreamRegion]
    exact ⟨by linarith, hu_lt⟩
  · rw [Metric.mem_sphere, dist_mkE2_horiz]
    have h : x_s y₀ - (x_s y₀ + R) = -R := by ring
    rw [h, abs_neg, abs_of_pos hR_pos]

end Papers.arxiv_2508_16904
