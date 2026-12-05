module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalmali Bandyopadhyay, F. Ayça Çetinkaya,
   Tom Cuchta, "Prüfer Transformation and Spectral Analysis for a Sturm--Liouville-Type Equation",
   arXiv:2508.12369, https://arxiv.org/abs/2508.12369. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.ProjIcc

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Generalized Prüfer Coordinates and Quasi-Derivative Systems

This module formalizes in Lean with standard axioms the generalized Prüfer transformation,
equivalence with the linear quasi-derivative Sturm--Liouville-type equation, phase Lipschitz
continuity and global well-posedness, amplitude-phase decoupling, and smooth polar lifting on
compact intervals `[a, b]`.

## Main declarations

- `Papers.arxiv_2508_12369.quasiDerivWithin`, `Papers.arxiv_2508_12369.quasiDeriv`,
  `Papers.arxiv_2508_12369.IsLinearQuasiSLSolOn`,
  `Papers.arxiv_2508_12369.isLinearQuasiSLSolOn_Icc_iff_classical`,
  `Papers.arxiv_2508_12369.IsQuasiSLEigenSolOn`,
  `Papers.arxiv_2508_12369.isQuasiSLEigenSolOn_Icc_iff_classical`.
- `Papers.arxiv_2508_12369.pruferAmplitudeSq`, `Papers.arxiv_2508_12369.pruferPhaseAtan`,
  `Papers.arxiv_2508_12369.PruferSubstitutionOn`,
  `Papers.arxiv_2508_12369.linearPruferPhaseRHS`,
  `Papers.arxiv_2508_12369.linearPruferAmpRHS`,
  `Papers.arxiv_2508_12369.IsLinearPruferSystemSolOn`,
  `Papers.arxiv_2508_12369.eq_zero_iff_exists_int_mul_pi_of_prufer`.
- `Papers.arxiv_2508_12369.exists_polar_lift_Icc_of_init`,
  `Papers.arxiv_2508_12369.exists_polar_lift_Icc`,
  `Papers.arxiv_2508_12369.isLinearQuasiSLSolOn_of_isLinearPruferSystemSolOn`,
  `Papers.arxiv_2508_12369.existsUnique_linearQuasiSLSolOn_Icc`,
  `Papers.arxiv_2508_12369.eqOn_zero_of_isLinearQuasiSLSolOn`,
  `Papers.arxiv_2508_12369.pruferAmplitudeSq_pos_of_isLinearQuasiSLSolOn`,
  `Papers.arxiv_2508_12369.exists_isLinearPruferSystemSolOn_of_init`,
  `Papers.arxiv_2508_12369.exists_isLinearPruferSystemSolOn_of_nontrivial`,
  `Papers.arxiv_2508_12369.exists_isLinearPruferSystemSolOn_of_contDiffOn_two`,
  `Papers.arxiv_2508_12369.prufer_system_equivalence`.
- `Papers.arxiv_2508_12369.linearPruferPhaseLipConst`,
  `Papers.arxiv_2508_12369.linearPruferPhaseLipConstSup`,
  `Papers.arxiv_2508_12369.hasDerivAt_linearPruferPhaseRHS`,
  `Papers.arxiv_2508_12369.abs_linearPruferPhaseRHS_sub_le`,
  `Papers.arxiv_2508_12369.lipschitzWith_linearPruferPhaseRHS`,
  `Papers.arxiv_2508_12369.abs_linearPruferPhaseRHS_sub_le_sup`,
  `Papers.arxiv_2508_12369.lipschitzWith_linearPruferPhaseRHS_sup`,
  `Papers.arxiv_2508_12369.existsUnique_linearPruferPhase_Icc`,
  `Papers.arxiv_2508_12369.existsUnique_continuousMap_linearPruferPhase_Icc`.
- `Papers.arxiv_2508_12369.linearPruferAmpFactor`,
  `Papers.arxiv_2508_12369.linearPruferAmpRHS_eq_mul_factor`,
  `Papers.arxiv_2508_12369.existsUnique_linearPruferAmp_Icc`,
  `Papers.arxiv_2508_12369.linear_quasi_sl_prufer_benchmark_Icc`.

## Source correspondence

- Source paper: `arXiv:2508.12369v2` (`PruferCTSarXiv.tex`),
  Section 2 and Section 3 opening, equations `(1.1)`, `(2.1)`–`(2.11)`, and `(3.2)`,
  Theorem 2.1, Lemma 2.2, and Corollary 2.3.

## Formalization notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Real Set Topology
open scoped NNReal

namespace Papers.arxiv_2508_12369

private lemma contDiffOn_one_of_hasDerivWithinAt {f f' : ℝ → ℝ} {S : Set ℝ} (hS : UniqueDiffOn ℝ S)
    (hf : ∀ x ∈ S, HasDerivWithinAt f (f' x) S x) (hf' : ContinuousOn f' S) : ContDiffOn ℝ 1 f S :=
  (contDiffOn_one_iff_derivWithin hS).mpr ⟨fun x hx ↦ (hf x hx).differentiableWithinAt,
    hf'.congr fun x hx ↦ (hf x hx).derivWithin (hS x hx)⟩

private lemma fst_contOn {α : Type*} [TopologicalSpace α] {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) : ContinuousOn (fun z : ℝ × α ↦ f z.1) (Icc a b ×ˢ univ) :=
  hf.comp continuousOn_fst fun _ h ↦ h.1

private lemma abs_sub_le_of_hasDerivAt_le {g g' : ℝ → ℝ} {L : ℝ} (hg : ∀ θ, HasDerivAt g (g' θ) θ)
    (hb : ∀ θ, |g' θ| ≤ L) (θ₁ θ₂ : ℝ) : |g θ₁ - g θ₂| ≤ L * |θ₁ - θ₂| := by
  have hseg : ∀ u v : ℝ, u ≤ v → |g v - g u| ≤ L * (v - u) := fun u v huv ↦ by
    simpa [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_le_segment' (a := u) (b := v)
      (fun θ _ ↦ (hg θ).hasDerivWithinAt) (fun θ _ ↦ by simpa [Real.norm_eq_abs] using hb θ)
      v (right_mem_Icc.mpr huv)
  rcases le_total θ₂ θ₁ with hle | hle
  · simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using hseg θ₂ θ₁ hle
  · rw [abs_sub_comm, abs_sub_comm θ₁ θ₂]
    simpa [abs_of_nonneg (sub_nonneg.mpr hle)] using hseg θ₁ θ₂ hle

private lemma hasDerivWithinAt_integral_Icc {a b x₀ : ℝ} (hx₀ : x₀ ∈ Icc a b) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun r ↦ ∫ t in x₀..r, w t) (w x) (Icc a b) x := by
  have hab : a ≤ b := hx₀.1.trans hx₀.2
  let g : ℝ → ℝ := fun s ↦ w (projIcc a b hab s)
  have hg_cont : Continuous g :=
    hw.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun s ↦ (projIcc a b hab s).2
  have hprim : HasDerivAt (fun r ↦ ∫ s in x₀..r, g s) (w x) x := by
    simpa only [g, projIcc_of_mem hab hx] using
      (hg_cont.integral_hasStrictDerivAt x₀ x).hasDerivAt
  have hEq : ∀ r ∈ Icc a b, ∫ s in x₀..r, w s = ∫ s in x₀..r, g s := fun r hr ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      simp only [g, projIcc_of_mem hab (uIcc_subset_Icc hx₀ hr hs)]
  exact hprim.hasDerivWithinAt.congr hEq (hEq x hx)

private lemma hasDerivWithinAt_primitive_Icc {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (θ₀ : ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun r ↦ θ₀ + ∫ t in a..r, w t) (w x) (Icc a b) x :=
  (hasDerivWithinAt_integral_Icc (left_mem_Icc.mpr hab) hw hx).const_add θ₀

/-! ### 1. Quasi-Derivative and Linear Sturm--Liouville-Type Equation -/

/-- Within-set quasi-derivative `D_s y (x) = y'(x) + s(x) y(x)` relative to `S : Set ℝ`. -/
noncomputable def quasiDerivWithin (s y : ℝ → ℝ) (S : Set ℝ) (x : ℝ) : ℝ :=
  derivWithin y S x + s x * y x

theorem quasiDerivWithin_def (s y : ℝ → ℝ) (S : Set ℝ) :
    quasiDerivWithin s y S = fun x ↦ derivWithin y S x + s x * y x := by rfl

@[simp, grind =] theorem quasiDerivWithin_apply (s y : ℝ → ℝ) (S : Set ℝ) (x : ℝ) :
    quasiDerivWithin s y S x = derivWithin y S x + s x * y x := by rfl

/-- Two-sided quasi-derivative `D_s y (x) = y'(x) + s(x) y(x)` on `ℝ`. -/
noncomputable def quasiDeriv (s y : ℝ → ℝ) (x : ℝ) : ℝ := deriv y x + s x * y x

theorem quasiDeriv_def (s y : ℝ → ℝ) : quasiDeriv s y = fun x ↦ deriv y x + s x * y x := by rfl

@[simp, grind =] theorem quasiDeriv_apply (s y : ℝ → ℝ) (x : ℝ) :
    quasiDeriv s y x = deriv y x + s x * y x := by rfl

/-- When `S` is a neighborhood of `x`, `quasiDerivWithin` agrees with two-sided `quasiDeriv`. -/
theorem quasiDerivWithin_eq_quasiDeriv {s y : ℝ → ℝ} {S : Set ℝ} {x : ℝ} (hS : S ∈ 𝓝 x) :
    quasiDerivWithin s y S x = quasiDeriv s y x := by simp [derivWithin_of_mem_nhds hS]

private lemma hasDerivWithinAt_quasiSL_zero (p s : ℝ → ℝ) (S : Set ℝ) (x : ℝ) :
    HasDerivWithinAt (fun t ↦ p t * quasiDerivWithin s (0 : ℝ → ℝ) S t) 0 S x := by
  have hzero : (fun t ↦ p t * quasiDerivWithin s (0 : ℝ → ℝ) S t) = fun _ ↦ 0 := by
    ext t; change p t * (derivWithin (fun _ : ℝ ↦ (0 : ℝ)) S t + s t * 0) = 0; simp
  simpa only [hzero] using hasDerivWithinAt_const x S (0 : ℝ)

private lemma hasDerivWithinAt_quasiSL_iff_derivWithin {p s y rhs : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hs : ContDiffOn ℝ 1 s (Icc a b))
    (hy : ContDiffOn ℝ 2 y (Icc a b)) :
    (DifferentiableOn ℝ y (Icc a b) ∧
      ∀ x ∈ Icc a b, HasDerivWithinAt (fun t ↦ p t * quasiDerivWithin s y (Icc a b) t)
        (rhs x) (Icc a b) x) ↔
      ∀ x ∈ Icc a b, derivWithin (fun t ↦ p t * (derivWithin y (Icc a b) t + s t * y t))
        (Icc a b) x = rhs x := by
  have hU := uniqueDiffOn_Icc hab; have hy1 : ContDiffOn ℝ 1 y (Icc a b) := hy.of_le (by norm_num)
  have hw_diff : DifferentiableOn ℝ (fun t ↦ p t * quasiDerivWithin s y (Icc a b) t) (Icc a b) :=
    (hp.mul ((hy.derivWithin hU (by norm_num)).add (hs.mul hy1))).differentiableOn one_ne_zero
  refine ⟨fun ⟨_, hsol⟩ x hx ↦ ?_, fun hpt ↦ ⟨hy1.differentiableOn one_ne_zero, fun x hx ↦ ?_⟩⟩
  · simpa only [quasiDerivWithin_apply] using (hsol x hx).derivWithin (hU x hx)
  · have hd : derivWithin (fun t ↦ p t * quasiDerivWithin s y (Icc a b) t) (Icc a b) x = rhs x := by
      simpa only [quasiDerivWithin_apply] using hpt x hx
    exact hd ▸ (hw_diff x hx).hasDerivWithinAt

/-- First-order quasi-derivative formulation of the homogeneous linear non-self-adjoint equation
`-(p(x)(y'(x) + s(x)y(x)))' + s(x)p(x)(y'(x) + s(x)y(x)) + q(x)y(x) = 0` on `S : Set ℝ`. -/
def IsLinearQuasiSLSolOn (p s q y : ℝ → ℝ) (S : Set ℝ) : Prop :=
  DifferentiableOn ℝ y S ∧ ∀ x ∈ S, HasDerivWithinAt (fun t ↦ p t * quasiDerivWithin s y S t)
    (s x * p x * quasiDerivWithin s y S x + q x * y x) S x

theorem isLinearQuasiSLSolOn_def (p s q y : ℝ → ℝ) (S : Set ℝ) :
    IsLinearQuasiSLSolOn p s q y S = (DifferentiableOn ℝ y S ∧
      ∀ x ∈ S, HasDerivWithinAt (fun t ↦ p t * quasiDerivWithin s y S t)
        (s x * p x * quasiDerivWithin s y S x + q x * y x) S x) := by rfl

@[simp, grind =] theorem isLinearQuasiSLSolOn_iff {p s q y : ℝ → ℝ} {S : Set ℝ} :
    IsLinearQuasiSLSolOn p s q y S ↔ DifferentiableOn ℝ y S ∧
      ∀ x ∈ S, HasDerivWithinAt (fun t ↦ p t * quasiDerivWithin s y S t)
        (s x * p x * quasiDerivWithin s y S x + q x * y x) S x := by rfl

/-- The identically zero function solves `IsLinearQuasiSLSolOn` on every set `S`. -/
theorem isLinearQuasiSLSolOn_zero (p s q : ℝ → ℝ) (S : Set ℝ) : IsLinearQuasiSLSolOn p s q 0 S :=
  ⟨differentiableOn_const 0,
    fun x _ ↦ (hasDerivWithinAt_quasiSL_zero p s S x).congr_deriv (by simp)⟩

private lemma IsLinearQuasiSLSolOn.linear_comb {p s q y₁ y₂ : ℝ → ℝ} {S : Set ℝ}
    (hy₁ : IsLinearQuasiSLSolOn p s q y₁ S) (hy₂ : IsLinearQuasiSLSolOn p s q y₂ S) (c₁ c₂ : ℝ) :
    IsLinearQuasiSLSolOn p s q (fun x ↦ c₁ * y₁ x + c₂ * y₂ x) S := by
  have hqd : ∀ t ∈ S, quasiDerivWithin s (fun z ↦ c₁ * y₁ z + c₂ * y₂ z) S t =
      c₁ * quasiDerivWithin s y₁ S t + c₂ * quasiDerivWithin s y₂ S t := fun t ht ↦ by
    have hdw : derivWithin (fun z ↦ c₁ * y₁ z + c₂ * y₂ z) S t =
        c₁ * derivWithin y₁ S t + c₂ * derivWithin y₂ S t := by
      by_cases hU : UniqueDiffWithinAt ℝ S t
      · exact (((hy₁.1 t ht).hasDerivWithinAt.const_mul c₁).fun_add
          ((hy₂.1 t ht).hasDerivWithinAt.const_mul c₂)).derivWithin hU
      · simp [derivWithin_zero_of_not_uniqueDiffWithinAt hU]
    simp only [quasiDerivWithin_apply, hdw]; ring
  refine ⟨(hy₁.1.const_mul c₁).add (hy₂.1.const_mul c₂), fun x hx ↦ ?_⟩
  have hd := (((hy₁.2 x hx).const_mul c₁).fun_add ((hy₂.2 x hx).const_mul c₂)).congr_deriv
    (show c₁ * (s x * p x * quasiDerivWithin s y₁ S x + q x * y₁ x) +
        c₂ * (s x * p x * quasiDerivWithin s y₂ S x + q x * y₂ x) =
      s x * p x * (c₁ * quasiDerivWithin s y₁ S x + c₂ * quasiDerivWithin s y₂ S x) +
        q x * (c₁ * y₁ x + c₂ * y₂ x) by ring)
  rw [← hqd x hx] at hd
  exact hd.congr (fun t ht ↦ by rw [hqd t ht]; ring) (by rw [hqd x hx]; ring)

/-- Scalar multiplication closure of `IsLinearQuasiSLSolOn`. -/
theorem IsLinearQuasiSLSolOn.const_mul {p s q y : ℝ → ℝ} {S : Set ℝ}
    (hy : IsLinearQuasiSLSolOn p s q y S) (c : ℝ) :
    IsLinearQuasiSLSolOn p s q (fun x ↦ c * y x) S := by
  simpa using hy.linear_comb (isLinearQuasiSLSolOn_zero p s q S) c 0

/-- Negation closure of `IsLinearQuasiSLSolOn`. -/
theorem IsLinearQuasiSLSolOn.neg {p s q y : ℝ → ℝ} {S : Set ℝ}
    (hy : IsLinearQuasiSLSolOn p s q y S) : IsLinearQuasiSLSolOn p s q (fun x ↦ -y x) S := by
  simpa only [neg_one_mul] using hy.const_mul (-1)

/-- Additive closure of `IsLinearQuasiSLSolOn`. -/
theorem IsLinearQuasiSLSolOn.add {p s q y₁ y₂ : ℝ → ℝ} {S : Set ℝ}
    (hy₁ : IsLinearQuasiSLSolOn p s q y₁ S) (hy₂ : IsLinearQuasiSLSolOn p s q y₂ S) :
    IsLinearQuasiSLSolOn p s q (fun x ↦ y₁ x + y₂ x) S := by
  simpa using hy₁.linear_comb hy₂ 1 1

/-- Subtractive closure of `IsLinearQuasiSLSolOn`. -/
theorem IsLinearQuasiSLSolOn.sub {p s q y₁ y₂ : ℝ → ℝ} {S : Set ℝ}
    (hy₁ : IsLinearQuasiSLSolOn p s q y₁ S) (hy₂ : IsLinearQuasiSLSolOn p s q y₂ S) :
    IsLinearQuasiSLSolOn p s q (fun x ↦ y₁ x - y₂ x) S := by
  simpa only [sub_eq_add_neg] using hy₁.add hy₂.neg

/-- Classical `C^2` bridge on `[a, b]` (`a < b`) for `IsLinearQuasiSLSolOn`. -/
theorem isLinearQuasiSLSolOn_Icc_iff_classical {p s q y : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hs : ContDiffOn ℝ 1 s (Icc a b))
    (hy : ContDiffOn ℝ 2 y (Icc a b)) :
    IsLinearQuasiSLSolOn p s q y (Icc a b) ↔ ∀ x ∈ Icc a b,
      -derivWithin (fun t ↦ p t * (derivWithin y (Icc a b) t + s t * y t)) (Icc a b) x +
        s x * p x * (derivWithin y (Icc a b) x + s x * y x) + q x * y x = 0 := by
  rw [isLinearQuasiSLSolOn_iff, hasDerivWithinAt_quasiSL_iff_derivWithin hab hp hs hy]
  exact forall₂_congr fun x _ ↦ by
    simp only [quasiDerivWithin_apply]; constructor <;> intro h <;> linarith

/-- Spectral eigenvalue problem for `IsLinearQuasiSLSolOn` with weight `ω` and parameter `lam`. -/
def IsQuasiSLEigenSolOn (p s q ω : ℝ → ℝ) (lam : ℝ) (y : ℝ → ℝ) (S : Set ℝ) : Prop :=
  IsLinearQuasiSLSolOn p s (fun x ↦ q x - lam * ω x) y S

theorem isQuasiSLEigenSolOn_def (p s q ω : ℝ → ℝ) (lam : ℝ) (y : ℝ → ℝ) (S : Set ℝ) :
    IsQuasiSLEigenSolOn p s q ω lam y S =
      IsLinearQuasiSLSolOn p s (fun x ↦ q x - lam * ω x) y S := by rfl

@[simp, grind =] theorem isQuasiSLEigenSolOn_iff {p s q ω : ℝ → ℝ} {lam : ℝ} {y : ℝ → ℝ}
    {S : Set ℝ} : IsQuasiSLEigenSolOn p s q ω lam y S ↔
      IsLinearQuasiSLSolOn p s (fun x ↦ q x - lam * ω x) y S := by rfl

/-- Explicit `derivWithin` characterization of `IsQuasiSLEigenSolOn` without `quasiDerivWithin`. -/
theorem isQuasiSLEigenSolOn_iff_derivWithin {p s q ω : ℝ → ℝ} {lam : ℝ} {y : ℝ → ℝ}
    {S : Set ℝ} : IsQuasiSLEigenSolOn p s q ω lam y S ↔ DifferentiableOn ℝ y S ∧
      ∀ x ∈ S, HasDerivWithinAt (fun t ↦ p t * (derivWithin y S t + s t * y t))
        (s x * p x * (derivWithin y S x + s x * y x) + (q x - lam * ω x) * y x) S x := by
  simp [isQuasiSLEigenSolOn_iff, isLinearQuasiSLSolOn_iff]

/-- Classical `C^2` bridge on `[a, b]` (`a < b`) for `IsQuasiSLEigenSolOn`. -/
theorem isQuasiSLEigenSolOn_Icc_iff_classical {p s q ω : ℝ → ℝ} {lam : ℝ} {y : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hp : ContDiffOn ℝ 1 p (Icc a b)) (hs : ContDiffOn ℝ 1 s (Icc a b))
    (hy : ContDiffOn ℝ 2 y (Icc a b)) :
    IsQuasiSLEigenSolOn p s q ω lam y (Icc a b) ↔ ∀ x ∈ Icc a b,
      -derivWithin (fun t ↦ p t * (derivWithin y (Icc a b) t + s t * y t)) (Icc a b) x +
        s x * p x * (derivWithin y (Icc a b) x + s x * y x) + q x * y x = lam * ω x * y x := by
  rw [isQuasiSLEigenSolOn_iff, isLinearQuasiSLSolOn_iff,
    hasDerivWithinAt_quasiSL_iff_derivWithin hab hp hs hy]
  exact forall₂_congr fun x _ ↦ by
    simp only [quasiDerivWithin_apply]; constructor <;> intro h <;> linarith

/-! ### 2. Generalized Prüfer Coordinates and Linear Prüfer System -/

/-- Squared generalized Prüfer amplitude `r(x)^2 = y(x)^2 + (p(x)(y'(x) + s(x)y(x)))^2` on `S`. -/
noncomputable def pruferAmplitudeSq (p s y : ℝ → ℝ) (S : Set ℝ) (x : ℝ) : ℝ :=
  y x ^ 2 + (p x * quasiDerivWithin s y S x) ^ 2

theorem pruferAmplitudeSq_def (p s y : ℝ → ℝ) (S : Set ℝ) :
    pruferAmplitudeSq p s y S = fun x ↦ y x ^ 2 + (p x * quasiDerivWithin s y S x) ^ 2 := by rfl

@[simp, grind =] theorem pruferAmplitudeSq_apply (p s y : ℝ → ℝ) (S : Set ℝ) (x : ℝ) :
    pruferAmplitudeSq p s y S x = y x ^ 2 + (p x * quasiDerivWithin s y S x) ^ 2 := by rfl

/-- Pointwise nonnegativity of `pruferAmplitudeSq`. -/
theorem pruferAmplitudeSq_nonneg (p s y : ℝ → ℝ) (S : Set ℝ) (x : ℝ) :
    0 ≤ pruferAmplitudeSq p s y S x := by rw [pruferAmplitudeSq_apply]; positivity

/-- Principal-branch Prüfer phase `arctan(y(x) / -(p(x)(y'(x) + s(x)y(x))))` on `S`. -/
noncomputable def pruferPhaseAtan (p s y : ℝ → ℝ) (S : Set ℝ) (x : ℝ) : ℝ :=
  Real.arctan (y x / -(p x * quasiDerivWithin s y S x))

theorem pruferPhaseAtan_def (p s y : ℝ → ℝ) (S : Set ℝ) : pruferPhaseAtan p s y S =
    fun x ↦ Real.arctan (y x / -(p x * quasiDerivWithin s y S x)) := by rfl

@[simp, grind =] theorem pruferPhaseAtan_apply (p s y : ℝ → ℝ) (S : Set ℝ) (x : ℝ) :
    pruferPhaseAtan p s y S x = Real.arctan (y x / -(p x * quasiDerivWithin s y S x)) := by rfl

/-- Tangent recovery `-(p(x) D_s y(x)) tan(pruferPhaseAtan(x)) = y(x)` when `p(x) D_s y(x) ≠ 0`. -/
theorem tan_pruferPhaseAtan {p s y : ℝ → ℝ} {S : Set ℝ} {x : ℝ}
    (h : p x * quasiDerivWithin s y S x ≠ 0) :
    -(p x * quasiDerivWithin s y S x) * Real.tan (pruferPhaseAtan p s y S x) = y x := by
  rw [pruferPhaseAtan_apply, Real.tan_arctan, mul_div_cancel₀ _ (neg_ne_zero.mpr h)]

/-- Generalized Prüfer coordinate substitution `p(x)(y'(x) + s(x)y(x)) = -r(x) cos(θ(x))` and
`y(x) = r(x) sin(θ(x))` on `S : Set ℝ`. -/
def PruferSubstitutionOn (p s y r θ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, p x * quasiDerivWithin s y S x = -r x * Real.cos (θ x) ∧ y x = r x * Real.sin (θ x)

theorem pruferSubstitutionOn_def (p s y r θ : ℝ → ℝ) (S : Set ℝ) :
    PruferSubstitutionOn p s y r θ S =
      (∀ x ∈ S, p x * quasiDerivWithin s y S x = -r x * Real.cos (θ x) ∧
        y x = r x * Real.sin (θ x)) := by rfl

@[simp, grind =] theorem pruferSubstitutionOn_iff {p s y r θ : ℝ → ℝ} {S : Set ℝ} :
    PruferSubstitutionOn p s y r θ S ↔
      ∀ x ∈ S, p x * quasiDerivWithin s y S x = -r x * Real.cos (θ x) ∧
        y x = r x * Real.sin (θ x) := by rfl

/-- Under `PruferSubstitutionOn p s y r θ S`, `pruferAmplitudeSq` equals `r(x)^2` on `S`. -/
theorem pruferAmplitudeSq_eq_sq_of_pruferSubstitutionOn {p s y r θ : ℝ → ℝ} {S : Set ℝ}
    (h : PruferSubstitutionOn p s y r θ S) :
    ∀ x ∈ S, pruferAmplitudeSq p s y S x = r x ^ 2 := fun x hx ↦ by
  obtain ⟨h1, h2⟩ := h x hx; rw [pruferAmplitudeSq_apply, h1, h2]
  linear_combination r x ^ 2 * Real.sin_sq_add_cos_sq (θ x)

/-- Decoupled Prüfer phase right-hand side for `IsLinearQuasiSLSolOn`. -/
noncomputable def linearPruferPhaseRHS (p s q : ℝ → ℝ) (x θVal : ℝ) : ℝ :=
  -(Real.cos θVal ^ 2 / p x) - 2 * s x * Real.sin θVal * Real.cos θVal + q x * Real.sin θVal ^ 2

theorem linearPruferPhaseRHS_def (p s q : ℝ → ℝ) : linearPruferPhaseRHS p s q = fun x θVal ↦
    -(Real.cos θVal ^ 2 / p x) - 2 * s x * Real.sin θVal * Real.cos θVal +
      q x * Real.sin θVal ^ 2 := by rfl

@[simp, grind =] theorem linearPruferPhaseRHS_apply (p s q : ℝ → ℝ) (x θVal : ℝ) :
    linearPruferPhaseRHS p s q x θVal = -(Real.cos θVal ^ 2 / p x) -
      2 * s x * Real.sin θVal * Real.cos θVal + q x * Real.sin θVal ^ 2 := by rfl

/-- Linear Prüfer amplitude right-hand side for `IsLinearQuasiSLSolOn`. -/
noncomputable def linearPruferAmpRHS (p s q : ℝ → ℝ) (x rVal θVal : ℝ) : ℝ :=
  rVal * (-(1 / p x + q x) * Real.sin θVal * Real.cos θVal +
    s x * (Real.cos θVal ^ 2 - Real.sin θVal ^ 2))

theorem linearPruferAmpRHS_def (p s q : ℝ → ℝ) : linearPruferAmpRHS p s q = fun x rVal θVal ↦
    rVal * (-(1 / p x + q x) * Real.sin θVal * Real.cos θVal +
      s x * (Real.cos θVal ^ 2 - Real.sin θVal ^ 2)) := by rfl

@[simp, grind =] theorem linearPruferAmpRHS_apply (p s q : ℝ → ℝ) (x rVal θVal : ℝ) :
    linearPruferAmpRHS p s q x rVal θVal =
      rVal * (-(1 / p x + q x) * Real.sin θVal * Real.cos θVal +
        s x * (Real.cos θVal ^ 2 - Real.sin θVal ^ 2)) := by rfl

/-- First-order Prüfer differential system `(r, θ)` associated with `IsLinearQuasiSLSolOn`. -/
def IsLinearPruferSystemSolOn (p s q r θ : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ x ∈ S, HasDerivWithinAt r (linearPruferAmpRHS p s q x (r x) (θ x)) S x ∧
    HasDerivWithinAt θ (linearPruferPhaseRHS p s q x (θ x)) S x

theorem isLinearPruferSystemSolOn_def (p s q r θ : ℝ → ℝ) (S : Set ℝ) :
    IsLinearPruferSystemSolOn p s q r θ S =
      (∀ x ∈ S, HasDerivWithinAt r (linearPruferAmpRHS p s q x (r x) (θ x)) S x ∧
        HasDerivWithinAt θ (linearPruferPhaseRHS p s q x (θ x)) S x) := by rfl

@[simp, grind =] theorem isLinearPruferSystemSolOn_iff {p s q r θ : ℝ → ℝ} {S : Set ℝ} :
    IsLinearPruferSystemSolOn p s q r θ S ↔
      ∀ x ∈ S, HasDerivWithinAt r (linearPruferAmpRHS p s q x (r x) (θ x)) S x ∧
        HasDerivWithinAt θ (linearPruferPhaseRHS p s q x (θ x)) S x := by rfl

/-- When `y(x) = r(x) sin(θ(x))` with `r(x) ≠ 0`, zeros of `y` coincide with zeros of `sin(θ)`. -/
private lemma eq_zero_iff_sin_eq_zero_of_prufer {y r θ : ℝ → ℝ} {x : ℝ}
    (hy : y x = r x * Real.sin (θ x)) (hr : r x ≠ 0) :
    y x = 0 ↔ Real.sin (θ x) = 0 := by rw [hy, mul_eq_zero_iff_left hr]

/-- When `y(x) = r(x) sin(θ(x))` with `r(x) ≠ 0`, `y(x) = 0` holds iff `θ(x) ∈ π ℤ`. -/
theorem eq_zero_iff_exists_int_mul_pi_of_prufer {y r θ : ℝ → ℝ} {x : ℝ}
    (hy : y x = r x * Real.sin (θ x)) (hr : r x ≠ 0) : y x = 0 ↔ ∃ k : ℤ, θ x = k * Real.pi := by
  rw [eq_zero_iff_sin_eq_zero_of_prufer hy hr, Real.sin_eq_zero_iff]; simp_rw [eq_comm]

/-- Positive-amplitude specialization `0 < r(x)`: `y(x) = 0 ↔ sin(θ(x)) = 0`. -/
theorem eq_zero_iff_sin_eq_zero_of_prufer_pos {y r θ : ℝ → ℝ} {x : ℝ}
    (hy : y x = r x * Real.sin (θ x)) (hr : 0 < r x) :
    y x = 0 ↔ Real.sin (θ x) = 0 := eq_zero_iff_sin_eq_zero_of_prufer hy hr.ne'

/-- Positive-amplitude specialization `0 < r(x)`: `y(x) = 0 ↔ ∃ k : ℤ, θ(x) = k * π`. -/
theorem eq_zero_iff_exists_int_mul_pi_of_prufer_pos {y r θ : ℝ → ℝ} {x : ℝ}
    (hy : y x = r x * Real.sin (θ x)) (hr : 0 < r x) :
    y x = 0 ↔ ∃ k : ℤ, θ x = k * Real.pi := eq_zero_iff_exists_int_mul_pi_of_prufer hy hr.ne'

/-! ### 3. Smooth Polar-Angle Lift on `[a, b]` -/

/-- Existence of an initial Prüfer angle `θ₀` via `Complex.arg`. -/
theorem exists_prufer_init_angle (u₀ v₀ : ℝ) :
    ∃ θ₀ : ℝ, -Real.sqrt (u₀ ^ 2 + v₀ ^ 2) * Real.cos θ₀ = u₀ ∧
      Real.sqrt (u₀ ^ 2 + v₀ ^ 2) * Real.sin θ₀ = v₀ := by
  let z : ℂ := ((-u₀ : ℝ) : ℂ) + (v₀ : ℂ) * Complex.I
  have hnorm : ‖z‖ = Real.sqrt (u₀ ^ 2 + v₀ ^ 2) := by
    have hn := Complex.norm_add_mul_I (-u₀) v₀; rw [neg_sq] at hn; exact hn
  refine ⟨Complex.arg z, ?_, ?_⟩
  · have hc := Complex.norm_mul_cos_arg z; have hre : z.re = -u₀ := by simp [z]
    rw [hnorm, hre] at hc; linarith
  · have hs := Complex.norm_mul_sin_arg z; have him : z.im = v₀ := by simp [z]
    rwa [hnorm, him] at hs

/-- Smooth polar-angle lift on `[a, b]` with prescribed initial angle `θ₀` at `a`. -/
theorem exists_polar_lift_Icc_of_init {a b : ℝ} (hab : a ≤ b) {u v u' v' : ℝ → ℝ}
    (hu : ∀ x ∈ Icc a b, HasDerivWithinAt u (u' x) (Icc a b) x)
    (hv : ∀ x ∈ Icc a b, HasDerivWithinAt v (v' x) (Icc a b) x)
    (hu' : ContinuousOn u' (Icc a b)) (hv' : ContinuousOn v' (Icc a b))
    (huv : ∀ x ∈ Icc a b, u x ^ 2 + v x ^ 2 ≠ 0) {θ₀ : ℝ}
    (hcos₀ : -Real.sqrt (u a ^ 2 + v a ^ 2) * Real.cos θ₀ = u a)
    (hsin₀ : Real.sqrt (u a ^ 2 + v a ^ 2) * Real.sin θ₀ = v a) :
    let r : ℝ → ℝ := fun x ↦ Real.sqrt (u x ^ 2 + v x ^ 2)
    let θ : ℝ → ℝ := fun x ↦ θ₀ + ∫ t in a..x, (u' t * v t - u t * v' t) / (u t ^ 2 + v t ^ 2)
    θ a = θ₀ ∧ (∀ x ∈ Icc a b, 0 < r x ∧ r x ^ 2 = u x ^ 2 + v x ^ 2) ∧
      (∀ x ∈ Icc a b, u x = -r x * Real.cos (θ x) ∧ v x = r x * Real.sin (θ x)) ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt r ((u x * u' x + v x * v' x) / r x) (Icc a b) x) ∧
      (∀ x ∈ Icc a b,
        HasDerivWithinAt θ ((u' x * v x - u x * v' x) / (u x ^ 2 + v x ^ 2)) (Icc a b) x) := by
  intro r θ; have ha_mem : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hu_cont : ContinuousOn u (Icc a b) := fun x hx ↦ (hu x hx).continuousWithinAt
  have hv_cont : ContinuousOn v (Icc a b) := fun x hx ↦ (hv x hx).continuousWithinAt
  have hr_pos_sq : ∀ x ∈ Icc a b, 0 < r x ∧ r x ^ 2 = u x ^ 2 + v x ^ 2 := fun x hx ↦ by
    have hp : 0 < u x ^ 2 + v x ^ 2 := lt_of_le_of_ne (by positivity) (huv x hx).symm
    exact ⟨Real.sqrt_pos.mpr hp, Real.sq_sqrt hp.le⟩
  have hr_deriv : ∀ x ∈ Icc a b,
      HasDerivWithinAt r ((u x * u' x + v x * v' x) / r x) (Icc a b) x := fun x hx ↦ by
    have hsq := (((hu x hx).fun_pow 2).add ((hv x hx).fun_pow 2)).congr_deriv
      (show 2 * u x ^ (2 - 1) * u' x + 2 * v x ^ (2 - 1) * v' x =
        2 * u x * u' x + 2 * v x * v' x by ring)
    have hr_ne : r x ≠ 0 := (hr_pos_sq x hx).1.ne'
    exact (hsq.sqrt (huv x hx)).congr_deriv (by
      change (2 * u x * u' x + 2 * v x * v' x) / (2 * r x) = (u x * u' x + v x * v' x) / r x
      field_simp [hr_ne])
  let w : ℝ → ℝ := fun t ↦ (u' t * v t - u t * v' t) / (u t ^ 2 + v t ^ 2)
  have hw_cont : ContinuousOn w (Icc a b) :=
    ((hu'.mul hv_cont).sub (hu_cont.mul hv')).div ((hu_cont.pow 2).add (hv_cont.pow 2)) huv
  have hθ_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt θ (w x) (Icc a b) x := fun x hx ↦
    hasDerivWithinAt_primitive_Icc hab hw_cont θ₀ hx
  have hθa : θ a = θ₀ := by simp [θ]
  refine ⟨hθa, hr_pos_sq, ?_, hr_deriv, hθ_deriv⟩
  let c : ℝ → ℝ := fun x ↦ -u x / r x; let s₁ : ℝ → ℝ := fun x ↦ v x / r x
  let E : ℝ → ℝ := fun x ↦ (c x - Real.cos (θ x)) ^ 2 + (s₁ x - Real.sin (θ x)) ^ 2
  have hE_deriv : ∀ x ∈ Icc a b, HasDerivWithinAt E 0 (Icc a b) x := fun x hx ↦ by
    have hr_ne := (hr_pos_sq x hx).1.ne'; have hr_sq := (hr_pos_sq x hx).2; have huv_ne := huv x hx
    have hc_d : HasDerivWithinAt c (-s₁ x * w x) (Icc a b) x :=
      (((hu x hx).fun_neg.div (hr_deriv x hx) hr_ne)).congr_deriv
        (by dsimp only [s₁, w]; field_simp [hr_ne, huv_ne]; rw [hr_sq]; ring)
    have hs_d : HasDerivWithinAt s₁ (c x * w x) (Icc a b) x :=
      (((hv x hx).div (hr_deriv x hx) hr_ne)).congr_deriv
        (by dsimp only [c, w]; field_simp [hr_ne, huv_ne]; rw [hr_sq]; ring)
    exact ((((hc_d.fun_sub (hθ_deriv x hx).cos).fun_pow 2).fun_add
      ((hs_d.fun_sub (hθ_deriv x hx).sin).fun_pow 2))).congr_deriv (by ring)
  have hEa : E a = 0 := by
    have hra_ne : r a ≠ 0 := (hr_pos_sq a ha_mem).1.ne'
    have hcos_r : -r a * Real.cos θ₀ = u a := hcos₀; have hsin_r : r a * Real.sin θ₀ = v a := hsin₀
    have hca : c a = Real.cos θ₀ := by dsimp only [c]; rw [← hcos_r]; field_simp [hra_ne]
    have hsa : s₁ a = Real.sin θ₀ := by dsimp only [s₁]; rw [← hsin_r]; field_simp [hra_ne]
    simp [E, hca, hsa, hθa]
  intro x hx
  have hEx_le := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := E) (f' := fun _ ↦ 0)
    (δ := 0) (K := 0) (ε := 0) ha_mem (fun t ht ↦ (hE_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hE_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (by simp [hEa]) (fun _ _ ↦ by simp) x hx
  rw [gronwallBound_ε0_δ0] at hEx_le; have hEx : E x = 0 := norm_le_zero_iff.mp hEx_le
  have hc_eq : -u x / r x = Real.cos (θ x) := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg (c x - Real.cos (θ x)), sq_nonneg (s₁ x - Real.sin (θ x)), hEx]))
  have hs_eq : v x / r x = Real.sin (θ x) := sub_eq_zero.mp (sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg (c x - Real.cos (θ x)), sq_nonneg (s₁ x - Real.sin (θ x)), hEx]))
  have hr_ne : r x ≠ 0 := (hr_pos_sq x hx).1.ne'
  exact ⟨by rw [← hc_eq]; field_simp [hr_ne], by rw [← hs_eq]; field_simp [hr_ne]⟩

/-- Smooth polar-angle lift on `[a, b]` choosing an initial angle via `exists_prufer_init_angle`. -/
theorem exists_polar_lift_Icc {a b : ℝ} (hab : a ≤ b) {u v u' v' : ℝ → ℝ}
    (hu : ∀ x ∈ Icc a b, HasDerivWithinAt u (u' x) (Icc a b) x)
    (hv : ∀ x ∈ Icc a b, HasDerivWithinAt v (v' x) (Icc a b) x)
    (hu' : ContinuousOn u' (Icc a b)) (hv' : ContinuousOn v' (Icc a b))
    (huv : ∀ x ∈ Icc a b, u x ^ 2 + v x ^ 2 ≠ 0) :
    ∃ r θ : ℝ → ℝ, (∀ x ∈ Icc a b, 0 < r x ∧ r x ^ 2 = u x ^ 2 + v x ^ 2) ∧
      (∀ x ∈ Icc a b, u x = -r x * Real.cos (θ x) ∧ v x = r x * Real.sin (θ x)) ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt r ((u x * u' x + v x * v' x) / r x) (Icc a b) x) ∧
      (∀ x ∈ Icc a b,
        HasDerivWithinAt θ ((u' x * v x - u x * v' x) / (u x ^ 2 + v x ^ 2)) (Icc a b) x) := by
  obtain ⟨θ₀, hcos₀, hsin₀⟩ := exists_prufer_init_angle (u a) (v a)
  have h := exists_polar_lift_Icc_of_init hab hu hv hu' hv' huv hcos₀ hsin₀
  exact ⟨_, _, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma exists_quasiSL_polar_lift {p s q y F : ℝ → ℝ} {a b θ₀ : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hF : ContinuousOn F (Icc a b)) (hy_diff : DifferentiableOn ℝ y (Icc a b))
    (hu_d : ∀ x ∈ Icc a b, HasDerivWithinAt (fun t ↦ p t * quasiDerivWithin s y (Icc a b) t)
      (F x * quasiDerivWithin s y (Icc a b) x + q x * y x) (Icc a b) x)
    (hamp_pos : ∀ x ∈ Icc a b, 0 < pruferAmplitudeSq p s y (Icc a b) x)
    (hcos₀ : -Real.sqrt (pruferAmplitudeSq p s y (Icc a b) a) * Real.cos θ₀ =
      p a * quasiDerivWithin s y (Icc a b) a)
    (hsin₀ : Real.sqrt (pruferAmplitudeSq p s y (Icc a b) a) * Real.sin θ₀ = y a) :
    ∃ r θ : ℝ → ℝ, θ a = θ₀ ∧ ContDiffOn ℝ 1 r (Icc a b) ∧ ContDiffOn ℝ 1 θ (Icc a b) ∧
      PruferSubstitutionOn p s y r θ (Icc a b) ∧ (∀ x ∈ Icc a b, 0 < r x) ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt r
        (r x * (-(1 / p x + q x) * Real.sin (θ x) * Real.cos (θ x) - s x * Real.sin (θ x) ^ 2) +
          (F x / p x) * r x * Real.cos (θ x) ^ 2) (Icc a b) x) ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt θ
        (-(Real.cos (θ x) ^ 2 / p x) - s x * Real.sin (θ x) * Real.cos (θ x) +
          q x * Real.sin (θ x) ^ 2 - (F x / p x) * Real.sin (θ x) * Real.cos (θ x))
        (Icc a b) x) := by
  have hU := uniqueDiffOn_Icc hab
  have hp_ne : ∀ x ∈ Icc a b, p x ≠ 0 := fun x hx ↦ (hp_pos x hx).ne'
  let u : ℝ → ℝ := fun x ↦ p x * quasiDerivWithin s y (Icc a b) x
  let u' : ℝ → ℝ := fun x ↦ F x * quasiDerivWithin s y (Icc a b) x + q x * y x
  let v' : ℝ → ℝ := fun x ↦ derivWithin y (Icc a b) x
  have hy_cont := hy_diff.continuousOn
  have hu_cont : ContinuousOn u (Icc a b) := fun x hx ↦ (hu_d x hx).continuousWithinAt
  have hqd_cont : ContinuousOn (quasiDerivWithin s y (Icc a b)) (Icc a b) :=
    (hu_cont.div hp hp_ne).congr fun x hx ↦ by dsimp only [Pi.div_apply, u]; field_simp [hp_ne x hx]
  have hu'_cont : ContinuousOn u' (Icc a b) := (hF.mul hqd_cont).add (hq.mul hy_cont)
  have hv'_cont : ContinuousOn v' (Icc a b) := (hqd_cont.sub (hs.mul hy_cont)).congr fun x _ ↦ by
    dsimp only [Pi.sub_apply, Pi.mul_apply, v']; rw [quasiDerivWithin_apply]; ring
  have huv_ne : ∀ x ∈ Icc a b, u x ^ 2 + y x ^ 2 ≠ 0 := fun x hx ↦ by
    have hpos := hamp_pos x hx; rw [pruferAmplitudeSq_apply] at hpos; dsimp only [u]; linarith
  have hcos₀' : -Real.sqrt (u a ^ 2 + y a ^ 2) * Real.cos θ₀ = u a := by
    simpa only [pruferAmplitudeSq_apply, u, add_comm (y a ^ 2)] using hcos₀
  have hsin₀' : Real.sqrt (u a ^ 2 + y a ^ 2) * Real.sin θ₀ = y a := by
    simpa only [pruferAmplitudeSq_apply, u, add_comm (y a ^ 2)] using hsin₀
  let r : ℝ → ℝ := fun x ↦ Real.sqrt (u x ^ 2 + y x ^ 2)
  let θ : ℝ → ℝ := fun x ↦ θ₀ + ∫ t in a..x, (u' t * y t - u t * v' t) / (u t ^ 2 + y t ^ 2)
  have hlift : θ a = θ₀ ∧ (∀ x ∈ Icc a b, 0 < r x ∧ r x ^ 2 = u x ^ 2 + y x ^ 2) ∧
      (∀ x ∈ Icc a b, u x = -r x * Real.cos (θ x) ∧ y x = r x * Real.sin (θ x)) ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt r ((u x * u' x + y x * v' x) / r x) (Icc a b) x) ∧
      (∀ x ∈ Icc a b,
        HasDerivWithinAt θ ((u' x * y x - u x * v' x) / (u x ^ 2 + y x ^ 2)) (Icc a b) x) :=
    exists_polar_lift_Icc_of_init hab.le hu_d
      (fun x hx ↦ (hy_diff x hx).hasDerivWithinAt) hu'_cont hv'_cont huv_ne hcos₀' hsin₀'
  rcases hlift with ⟨hθa, hr_pos_sq, hsub, hr_d, hθ_d⟩
  have haux : ∀ x ∈ Icc a b, quasiDerivWithin s y (Icc a b) x = -r x * Real.cos (θ x) / p x ∧
      derivWithin y (Icc a b) x = -r x * Real.cos (θ x) / p x - s x * (r x * Real.sin (θ x)) := by
    intro x hx; obtain ⟨hu_eq, hy_eq⟩ := hsub x hx; have hpx := hp_ne x hx
    have hqd_eq : quasiDerivWithin s y (Icc a b) x = -r x * Real.cos (θ x) / p x := by
      have h1 : p x * quasiDerivWithin s y (Icc a b) x = -r x * Real.cos (θ x) := hu_eq
      field_simp [hpx]; linarith
    refine ⟨hqd_eq, ?_⟩
    have h1 := quasiDerivWithin_apply s y (Icc a b) x; rw [hqd_eq, hy_eq] at h1; linarith
  exact ⟨r, θ, hθa,
    contDiffOn_one_of_hasDerivWithinAt hU hr_d
      (((hu_cont.mul hu'_cont).add (hy_cont.mul hv'_cont)).div
        (fun x hx ↦ (hr_d x hx).continuousWithinAt) fun x hx ↦ (hr_pos_sq x hx).1.ne'),
    contDiffOn_one_of_hasDerivWithinAt hU hθ_d
      (((hu'_cont.mul hy_cont).sub (hu_cont.mul hv'_cont)).div
        ((hu_cont.pow 2).add (hy_cont.pow 2)) huv_ne),
    hsub, fun x hx ↦ (hr_pos_sq x hx).1,
    fun x hx ↦ (hr_d x hx).congr_deriv (by
      have hr_ne := (hr_pos_sq x hx).1.ne'; have hpx := hp_ne x hx
      have hu_eq := (hsub x hx).1; have hy_eq := (hsub x hx).2
      dsimp only [u', v']; rw [hu_eq, hy_eq, (haux x hx).1, (haux x hx).2]
      field_simp [hr_ne, hpx]; ring),
    fun x hx ↦ (hθ_d x hx).congr_deriv (by
      have hr_ne := (hr_pos_sq x hx).1.ne'; have hpx := hp_ne x hx
      have hu_eq := (hsub x hx).1; have hy_eq := (hsub x hx).2
      rw [← (hr_pos_sq x hx).2]; dsimp only [u', v']
      rw [hu_eq, hy_eq, (haux x hx).1, (haux x hx).2]; field_simp [hr_ne, hpx]; ring)⟩

/-! ### 4. Equivalence of the Linear Quasi-Derivative Equation and Prüfer System -/

private lemma prufer_reconstruct {p r θ r' θ' rhs : ℝ → ℝ} (s : ℝ → ℝ) {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hp : ∀ x ∈ S, p x ≠ 0)
    (hr : ∀ x ∈ S, HasDerivWithinAt r (r' x) S x) (hθ : ∀ x ∈ S, HasDerivWithinAt θ (θ' x) S x)
    (h_sin : ∀ x ∈ S, r' x * Real.sin (θ x) + r x * (Real.cos (θ x) * θ' x) =
      -r x * Real.cos (θ x) / p x - s x * (r x * Real.sin (θ x)))
    (h_cos : ∀ x ∈ S, -r' x * Real.cos (θ x) + -r x * (-Real.sin (θ x) * θ' x) = rhs x) :
    PruferSubstitutionOn p s (fun x ↦ r x * Real.sin (θ x)) r θ S ∧
      DifferentiableOn ℝ (fun x ↦ r x * Real.sin (θ x)) S ∧
      ∀ x ∈ S, HasDerivWithinAt
        (fun t ↦ p t * quasiDerivWithin s (fun z ↦ r z * Real.sin (θ z)) S t) (rhs x) S x ∧
        quasiDerivWithin s (fun z ↦ r z * Real.sin (θ z)) S x = -r x * Real.cos (θ x) / p x := by
  let y : ℝ → ℝ := fun x ↦ r x * Real.sin (θ x)
  have hy_d : ∀ x ∈ S, HasDerivWithinAt y (-r x * Real.cos (θ x) / p x - s x * y x) S x :=
    fun x hx ↦ ((hr x hx).mul (hθ x hx).sin).congr_deriv (h_sin x hx)
  have hqd : ∀ x ∈ S, quasiDerivWithin s y S x = -r x * Real.cos (θ x) / p x := fun x hx ↦ by
    rw [quasiDerivWithin_apply, (hy_d x hx).derivWithin (hS x hx)]; ring
  have hsub : PruferSubstitutionOn p s y r θ S := fun x hx ↦
    ⟨by rw [hqd x hx]; field_simp [hp x hx], rfl⟩
  exact ⟨hsub, fun x hx ↦ (hy_d x hx).differentiableWithinAt, fun x hx ↦
    ⟨(((hr x hx).fun_neg.mul (hθ x hx).cos).congr_deriv (h_cos x hx)).congr
      (fun t ht ↦ (hsub t ht).1) (hsub x hx).1, hqd x hx⟩⟩

/-- Forward reconstruction for the linear Prüfer system on `S`. -/
theorem isLinearQuasiSLSolOn_of_isLinearPruferSystemSolOn {p s q r θ : ℝ → ℝ} {S : Set ℝ}
    (hS : UniqueDiffOn ℝ S) (hp : ∀ x ∈ S, p x ≠ 0) (hpr : IsLinearPruferSystemSolOn p s q r θ S) :
    PruferSubstitutionOn p s (fun x ↦ r x * Real.sin (θ x)) r θ S ∧
      IsLinearQuasiSLSolOn p s q (fun x ↦ r x * Real.sin (θ x)) S := by
  have hrec := prufer_reconstruct s hS hp (fun x hx ↦ (hpr x hx).1) (fun x hx ↦ (hpr x hx).2)
    (rhs := fun x ↦ s x * p x * (-r x * Real.cos (θ x) / p x) + q x * (r x * Real.sin (θ x)))
    (fun x hx ↦ by
      have hp_ne := hp x hx; simp only [linearPruferAmpRHS_apply, linearPruferPhaseRHS_apply]
      field_simp [hp_ne]
      linear_combination (-r x * Real.cos (θ x) - p x * r x * s x * Real.sin (θ x)) *
        Real.sin_sq_add_cos_sq (θ x))
    (fun x hx ↦ by
      have hp_ne := hp x hx; simp only [linearPruferAmpRHS_apply, linearPruferPhaseRHS_apply]
      field_simp [hp_ne]
      linear_combination (p x * q x * r x * Real.sin (θ x) -
        p x * r x * s x * Real.cos (θ x)) * Real.sin_sq_add_cos_sq (θ x))
  exact ⟨hrec.1, hrec.2.1, fun x hx ↦ (hrec.2.2 x hx).1.congr_deriv (by rw [(hrec.2.2 x hx).2])⟩

private lemma abs_linear_pair_le (A B : ℝ) (Y Z : ℝ × ℝ) :
    |A * (Y.2 - Z.2) + B * (Y.1 - Z.1)| ≤ (|A| + |B|) * ‖Y - Z‖ := by
  have hn1 : |Y.1 - Z.1| ≤ ‖Y - Z‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have hn2 : |Y.2 - Z.2| ≤ ‖Y - Z‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
  have h1 : |A * (Y.2 - Z.2)| ≤ |A| * ‖Y - Z‖ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hn2 (abs_nonneg A)
  have h2 : |B * (Y.1 - Z.1)| ≤ |B| * ‖Y - Z‖ := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hn1 (abs_nonneg B)
  linarith [abs_add_le (A * (Y.2 - Z.2)) (B * (Y.1 - Z.1))]

/-- Global Cauchy existence and uniqueness on `[a, b]` (`a < b`) for `IsLinearQuasiSLSolOn`. -/
theorem existsUnique_linearQuasiSLSolOn_Icc {p s q : ℝ → ℝ} {a b x₀ : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hx₀ : x₀ ∈ Icc a b) (y₀ u₀ : ℝ) :
    ∃ y : ℝ → ℝ, ContDiffOn ℝ 1 y (Icc a b) ∧ IsLinearQuasiSLSolOn p s q y (Icc a b) ∧
      y x₀ = y₀ ∧ quasiDerivWithin s y (Icc a b) x₀ = u₀ ∧
      ∀ y₂ : ℝ → ℝ, IsLinearQuasiSLSolOn p s q y₂ (Icc a b) →
        y₂ x₀ = y₀ → quasiDerivWithin s y₂ (Icc a b) x₀ = u₀ → EqOn y₂ y (Icc a b) := by
  have hU_diff := uniqueDiffOn_Icc hab
  have hp_ne : ∀ x ∈ Icc a b, p x ≠ 0 := fun x hx ↦ (hp_pos x hx).ne'
  let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun t Y ↦ (Y.2 / p t - s t * Y.1, s t * Y.2 + q t * Y.1)
  have hy1 : ContinuousOn (fun z : ℝ × (ℝ × ℝ) ↦ z.2.1) (Icc a b ×ˢ univ) :=
    continuous_fst.comp_continuousOn continuousOn_snd
  have hy2 : ContinuousOn (fun z : ℝ × (ℝ × ℝ) ↦ z.2.2) (Icc a b ×ˢ univ) :=
    continuous_snd.comp_continuousOn continuousOn_snd
  have hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ) :=
    ((hy2.div (fst_contOn hp) fun z hz ↦ hp_ne z.1 hz.1).sub ((fst_contOn hs).mul hy1)).prodMk
      (((fst_contOn hs).mul hy2).add ((fst_contOn hq).mul hy1))
  let L_fn : ℝ → ℝ := fun t ↦ 1 / p t + |s t| + |q t|
  obtain ⟨t_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x₀, hx₀⟩
    (((continuousOn_const.div hp hp_ne).add hs.abs).add hq.abs : ContinuousOn L_fn (Icc a b))
  have hF_lip : ∀ t ∈ Icc a b, ∀ Y Z : ℝ × ℝ, ‖F t Y - F t Z‖ ≤ L_fn t_max * ‖Y - Z‖ := by
    intro t ht Y Z; have hpt : 0 < p t := hp_pos t ht
    have hc1 : |(Y.2 / p t - s t * Y.1) - (Z.2 / p t - s t * Z.1)| ≤ L_fn t * ‖Y - Z‖ := by
      rw [show (Y.2 / p t - s t * Y.1) - (Z.2 / p t - s t * Z.1) =
          (1 / p t) * (Y.2 - Z.2) + (-s t) * (Y.1 - Z.1) by ring]
      refine (abs_linear_pair_le _ _ Y Z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [abs_of_pos (one_div_pos.mpr hpt), abs_neg]; dsimp only [L_fn]; linarith [abs_nonneg (q t)]
    have hc2 : |(s t * Y.2 + q t * Y.1) - (s t * Z.2 + q t * Z.1)| ≤ L_fn t * ‖Y - Z‖ := by
      rw [show (s t * Y.2 + q t * Y.1) - (s t * Z.2 + q t * Z.1) =
          s t * (Y.2 - Z.2) + q t * (Y.1 - Z.1) by ring]
      refine (abs_linear_pair_le _ _ Y Z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      dsimp only [L_fn]; linarith [one_div_pos.mpr hpt]
    have hFnorm : ‖F t Y - F t Z‖ ≤ L_fn t * ‖Y - Z‖ := by
      rw [Prod.norm_def]; simpa [F, Real.norm_eq_abs] using max_le hc1 hc2
    exact hFnorm.trans (mul_le_mul_of_nonneg_right (hmax ht) (norm_nonneg _))
  let γ : ℝ → ℝ × ℝ := ODE.nonautFlow F a b x₀ (y₀, p x₀ * u₀); let y : ℝ → ℝ := fun t ↦ (γ t).1
  have hγ_cont : ContinuousOn γ (Icc a b) := ODE.continuousOn_nonautFlow hx₀ hF_cont hF_lip _
  have hγ_init : γ x₀ = (y₀, p x₀ * u₀) := ODE.nonautFlow_init F hx₀ _
  have hγ_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt γ (F t (γ t)) (Icc a b) t :=
    fun t ht ↦ ODE.hasDerivWithinAt_nonautFlow hx₀ hF_cont hF_lip _ ht
  have hy_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt y ((γ t).2 / p t - s t * y t) (Icc a b) t :=
    fun t ht ↦ (hγ_deriv t ht).hasFDerivWithinAt.fst.hasDerivWithinAt.congr_deriv (by simp [F, y])
  have hγ2_deriv : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ (γ τ).2) (s t * (γ t).2 + q t * y t) (Icc a b) t :=
    fun t ht ↦ (hγ_deriv t ht).hasFDerivWithinAt.snd.hasDerivWithinAt.congr_deriv (by simp [F, y])
  have hqd : ∀ t ∈ Icc a b, quasiDerivWithin s y (Icc a b) t = (γ t).2 / p t := fun t ht ↦ by
    rw [quasiDerivWithin_apply, (hy_deriv t ht).derivWithin (hU_diff t ht)]; ring
  have hpqd : ∀ t ∈ Icc a b, p t * quasiDerivWithin s y (Icc a b) t = (γ t).2 := fun t ht ↦ by
    rw [hqd t ht]; field_simp [hp_ne t ht]
  refine ⟨y, contDiffOn_one_of_hasDerivWithinAt hU_diff hy_deriv
      (((continuous_snd.comp_continuousOn hγ_cont).div hp hp_ne).sub
        (hs.mul (continuous_fst.comp_continuousOn hγ_cont))),
    ⟨fun t ht ↦ (hy_deriv t ht).differentiableWithinAt, fun t ht ↦
      ((hγ2_deriv t ht).congr_deriv (by rw [← hpqd t ht]; ring)).congr
        (fun τ hτ ↦ hpqd τ hτ) (hpqd t ht)⟩,
    congrArg Prod.fst hγ_init,
    by rw [hqd x₀ hx₀, congrArg Prod.snd hγ_init]; field_simp [hp_ne x₀ hx₀],
    fun y₂ hy₂ hy₂_0 hu₂_0 ↦ ?_⟩
  let γ₂ : ℝ → ℝ × ℝ := fun t ↦ (y₂ t, p t * quasiDerivWithin s y₂ (Icc a b) t)
  have hγ₂_init : γ₂ x₀ = (y₀, p x₀ * u₀) := by dsimp only [γ₂]; rw [hy₂_0, hu₂_0]
  have hγ₂_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt γ₂ (F t (γ₂ t)) (Icc a b) t := fun t ht ↦
    ((hy₂.1 t ht).hasDerivWithinAt.congr_deriv
      (by dsimp only [γ₂]; rw [quasiDerivWithin_apply]; field_simp [hp_ne t ht]; ring)).prodMk
      ((hy₂.2 t ht).congr_deriv (by dsimp only [γ₂]; ring))
  exact fun t ht ↦ congrArg Prod.fst (ODE.eq_nonautFlow_of_hasDerivWithinAt hx₀ hF_cont hF_lip
    (hy₂.1.continuousOn.prodMk fun t ht ↦ (hy₂.2 t ht).continuousWithinAt) hγ₂_init hγ₂_deriv ht)

/-- Homogeneous Cauchy uniqueness on `[a, b]` (`a < b`) for `IsLinearQuasiSLSolOn`. -/
theorem eqOn_zero_of_isLinearQuasiSLSolOn {p s q y : ℝ → ℝ} {a b x₀ : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hx₀ : x₀ ∈ Icc a b) (hy : IsLinearQuasiSLSolOn p s q y (Icc a b))
    (hy₀ : y x₀ = 0) (hu₀ : quasiDerivWithin s y (Icc a b) x₀ = 0) : EqOn y 0 (Icc a b) := by
  obtain ⟨_, _, _, _, _, huniq⟩ := existsUnique_linearQuasiSLSolOn_Icc hab hp hp_pos hs hq hx₀ 0 0
  exact (huniq y hy hy₀ hu₀).trans (huniq 0 (isLinearQuasiSLSolOn_zero p s q (Icc a b)) rfl (by
    change derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) x₀ + s x₀ * 0 = 0; simp)).symm

/-- Nonvanishing squared amplitude for nontrivial solutions of `IsLinearQuasiSLSolOn`. -/
theorem pruferAmplitudeSq_pos_of_isLinearQuasiSLSolOn {p s q y : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hy : IsLinearQuasiSLSolOn p s q y (Icc a b)) (hnt : ∃ x₀ ∈ Icc a b, y x₀ ≠ 0) :
    ∀ x ∈ Icc a b, 0 < pruferAmplitudeSq p s y (Icc a b) x := fun x hx ↦ by
  by_contra hnot; obtain ⟨x₀, hx₀, hy₀⟩ := hnt
  have h0 := le_antisymm (not_lt.mp hnot) (pruferAmplitudeSq_nonneg p s y (Icc a b) x)
  rw [pruferAmplitudeSq_apply] at h0
  have hyx : y x = 0 := sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg (y x), sq_nonneg (p x * quasiDerivWithin s y (Icc a b) x)])
  have hpux : p x * quasiDerivWithin s y (Icc a b) x = 0 := sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg (y x), sq_nonneg (p x * quasiDerivWithin s y (Icc a b) x)])
  exact hy₀ (eqOn_zero_of_isLinearQuasiSLSolOn hab hp hp_pos hs hq hx hy hyx
    ((mul_eq_zero.mp hpux).resolve_left (hp_pos x hx).ne') hx₀)

/-- Linear Prüfer polar lift with prescribed initial angle `θ₀` at `a` on `[a, b]` (`a < b`). -/
theorem exists_isLinearPruferSystemSolOn_of_init {p s q y : ℝ → ℝ} {a b θ₀ : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hsol : IsLinearQuasiSLSolOn p s q y (Icc a b)) (hnt : ∃ x₀ ∈ Icc a b, y x₀ ≠ 0)
    (hcos₀ : -Real.sqrt (pruferAmplitudeSq p s y (Icc a b) a) * Real.cos θ₀ =
      p a * quasiDerivWithin s y (Icc a b) a)
    (hsin₀ : Real.sqrt (pruferAmplitudeSq p s y (Icc a b) a) * Real.sin θ₀ = y a) :
    ∃ r θ : ℝ → ℝ, θ a = θ₀ ∧ ContDiffOn ℝ 1 r (Icc a b) ∧ ContDiffOn ℝ 1 θ (Icc a b) ∧
      IsLinearPruferSystemSolOn p s q r θ (Icc a b) ∧ PruferSubstitutionOn p s y r θ (Icc a b) ∧
      ∀ x ∈ Icc a b, 0 < r x := by
  obtain ⟨r, θ, hθa, hr_cd, hθ_cd, hsub, hr_pos, hr_d, hθ_d⟩ :=
    exists_quasiSL_polar_lift (F := fun x ↦ s x * p x) hab hp hp_pos hs hq (hs.mul hp)
      hsol.1 hsol.2
      (pruferAmplitudeSq_pos_of_isLinearQuasiSLSolOn hab hp hp_pos hs hq hsol hnt) hcos₀ hsin₀
  exact ⟨r, θ, hθa, hr_cd, hθ_cd, fun x hx ↦ by
    have hpx := (hp_pos x hx).ne'
    exact ⟨(hr_d x hx).congr_deriv (by rw [linearPruferAmpRHS_apply]; field_simp [hpx]; ring),
      (hθ_d x hx).congr_deriv (by rw [linearPruferPhaseRHS_apply]; field_simp [hpx]; ring)⟩,
    hsub, hr_pos⟩

/-- Linear Prüfer polar lift on `[a, b]` (`a < b`) for nontrivial solutions of
`IsLinearQuasiSLSolOn`. -/
theorem exists_isLinearPruferSystemSolOn_of_nontrivial {p s q y : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hsol : IsLinearQuasiSLSolOn p s q y (Icc a b)) (hnt : ∃ x₀ ∈ Icc a b, y x₀ ≠ 0) :
    ∃ r θ : ℝ → ℝ, ContDiffOn ℝ 1 r (Icc a b) ∧ ContDiffOn ℝ 1 θ (Icc a b) ∧
      IsLinearPruferSystemSolOn p s q r θ (Icc a b) ∧ PruferSubstitutionOn p s y r θ (Icc a b) ∧
      ∀ x ∈ Icc a b, 0 < r x := by
  obtain ⟨θ₀, hcos₀, hsin₀⟩ :=
    exists_prufer_init_angle (p a * quasiDerivWithin s y (Icc a b) a) (y a)
  rw [add_comm] at hcos₀ hsin₀
  obtain ⟨r, θ, _, hr_cd, hθ_cd, hpr, hsub, hr_pos⟩ :=
    exists_isLinearPruferSystemSolOn_of_init hab hp hp_pos hs hq hsol hnt hcos₀ hsin₀
  exact ⟨r, θ, hr_cd, hθ_cd, hpr, hsub, hr_pos⟩

/-- Classical `C^2` converse of the Prüfer equivalence on `[a, b]` (`a < b`). -/
theorem exists_isLinearPruferSystemSolOn_of_contDiffOn_two {p s q y : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContDiffOn ℝ 1 p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContDiffOn ℝ 1 s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hy : ContDiffOn ℝ 2 y (Icc a b))
    (heq : ∀ x ∈ Icc a b,
      -derivWithin (fun t ↦ p t * (derivWithin y (Icc a b) t + s t * y t)) (Icc a b) x +
        s x * p x * (derivWithin y (Icc a b) x + s x * y x) + q x * y x = 0)
    (hnt : ∃ x₀ ∈ Icc a b, y x₀ ≠ 0) :
    ∃ r θ : ℝ → ℝ, ContDiffOn ℝ 1 r (Icc a b) ∧ ContDiffOn ℝ 1 θ (Icc a b) ∧
      IsLinearPruferSystemSolOn p s q r θ (Icc a b) ∧ PruferSubstitutionOn p s y r θ (Icc a b) ∧
      ∀ x ∈ Icc a b, r x ≠ 0 := by
  have hsol := (isLinearQuasiSLSolOn_Icc_iff_classical hab hp hs hy).mpr heq
  obtain ⟨r, θ, hr_cd, hθ_cd, hpr, hsub, hr_pos⟩ :=
    exists_isLinearPruferSystemSolOn_of_nontrivial hab hp.continuousOn hp_pos hs.continuousOn hq
      hsol hnt
  exact ⟨r, θ, hr_cd, hθ_cd, hpr, hsub, fun x hx ↦ (hr_pos x hx).ne'⟩

/-- Bidirectional equivalence between the linear quasi-derivative equation and its generalized
Prüfer system on `[a, b]` (`a < b`). -/
theorem prufer_system_equivalence {p s q : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b)) :
    (∀ r θ : ℝ → ℝ, IsLinearPruferSystemSolOn p s q r θ (Icc a b) →
      PruferSubstitutionOn p s (fun x ↦ r x * Real.sin (θ x)) r θ (Icc a b) ∧
        IsLinearQuasiSLSolOn p s q (fun x ↦ r x * Real.sin (θ x)) (Icc a b)) ∧
    (∀ y : ℝ → ℝ, IsLinearQuasiSLSolOn p s q y (Icc a b) → (∃ x₀ ∈ Icc a b, y x₀ ≠ 0) →
      ∃ r θ : ℝ → ℝ, ContDiffOn ℝ 1 r (Icc a b) ∧ ContDiffOn ℝ 1 θ (Icc a b) ∧
        IsLinearPruferSystemSolOn p s q r θ (Icc a b) ∧ PruferSubstitutionOn p s y r θ (Icc a b) ∧
        ∀ x ∈ Icc a b, r x ≠ 0) :=
  ⟨fun r θ hpr ↦ isLinearQuasiSLSolOn_of_isLinearPruferSystemSolOn (uniqueDiffOn_Icc hab)
      (fun x hx ↦ (hp_pos x hx).ne') hpr,
    fun y hsol hnt ↦ by
      obtain ⟨r, θ, hr_cd, hθ_cd, hpr, hsub, hr_pos⟩ :=
        exists_isLinearPruferSystemSolOn_of_nontrivial hab hp hp_pos hs hq hsol hnt
      exact ⟨r, θ, hr_cd, hθ_cd, hpr, hsub, fun x hx ↦ (hr_pos x hx).ne'⟩⟩

/-! ### 5. Lipschitz Continuity and Global Well-Posedness of the Prüfer Phase Equation -/

/-- Pointwise spatial Lipschitz constant for `θ ↦ linearPruferPhaseRHS p s q x θ`. -/
noncomputable def linearPruferPhaseLipConst (p s q : ℝ → ℝ) (x : ℝ) : ℝ :=
  1 / p x + 2 * |s x| + |q x|

theorem linearPruferPhaseLipConst_def (p s q : ℝ → ℝ) :
    linearPruferPhaseLipConst p s q = fun x ↦ 1 / p x + 2 * |s x| + |q x| := by rfl

@[simp, grind =] theorem linearPruferPhaseLipConst_apply (p s q : ℝ → ℝ) (x : ℝ) :
    linearPruferPhaseLipConst p s q x = 1 / p x + 2 * |s x| + |q x| := by rfl

/-- Strict positivity of `linearPruferPhaseLipConst` whenever `0 < p x`. -/
theorem linearPruferPhaseLipConst_pos {p s q : ℝ → ℝ} {x : ℝ} (hp : 0 < p x) :
    0 < linearPruferPhaseLipConst p s q x := by rw [linearPruferPhaseLipConst_apply]; positivity

/-- Uniform spatial Lipschitz constant `\hat{L}` for `linearPruferPhaseRHS p s q` on `[a, b]`. -/
noncomputable def linearPruferPhaseLipConstSup (p s q : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup ((fun x ↦ 1 / p x + 2 * |s x| + |q x|) '' Icc a b)

theorem linearPruferPhaseLipConstSup_def (p s q : ℝ → ℝ) (a b : ℝ) :
    linearPruferPhaseLipConstSup p s q a b =
      sSup ((fun x ↦ 1 / p x + 2 * |s x| + |q x|) '' Icc a b) := by rfl

private lemma linearPruferPhaseLipConst_le_sup {p s q : ℝ → ℝ} {a b x : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ t ∈ Icc a b, 0 < p t)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b)) (hx : x ∈ Icc a b) :
    linearPruferPhaseLipConst p s q x ≤ linearPruferPhaseLipConstSup p s q a b := by
  have hp_ne : ∀ t ∈ Icc a b, p t ≠ 0 := fun t ht ↦ (hp_pos t ht).ne'
  have hL_cont : ContinuousOn (linearPruferPhaseLipConst p s q) (Icc a b) :=
    ((continuousOn_const.div hp hp_ne).add (continuousOn_const.mul hs.abs)).add hq.abs
  obtain ⟨t_max, ht_max, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, left_mem_Icc.mpr hab⟩ hL_cont
  have hbdd : BddAbove ((linearPruferPhaseLipConst p s q) '' Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hL_cont).bddAbove
  rw [linearPruferPhaseLipConstSup_def]
  exact (hmax hx).trans (le_csSup hbdd ⟨t_max, ht_max, rfl⟩)

/-- Exact partial derivative `∂f/∂θ` of `linearPruferPhaseRHS p s q x` with respect to `θ`. -/
theorem hasDerivAt_linearPruferPhaseRHS (p s q : ℝ → ℝ) (x θ : ℝ) :
    HasDerivAt (linearPruferPhaseRHS p s q x)
      (Real.sin (2 * θ) / p x - 2 * s x * Real.cos (2 * θ) + q x * Real.sin (2 * θ)) θ := by
  rw [linearPruferPhaseRHS_def]
  have hcos := Real.hasDerivAt_cos θ
  have hsin := Real.hasDerivAt_sin θ
  have ht1 := (((hcos.fun_pow 2).div_const (p x)).neg).congr_deriv
    (show -((2 * Real.cos θ ^ (2 - 1) * -Real.sin θ) / p x) = Real.sin (2 * θ) / p x by
      rw [Real.sin_two_mul]; ring)
  have ht2 := (((hsin.const_mul (2 * s x)).mul hcos)).congr_deriv
    (show 2 * s x * Real.cos θ * Real.cos θ + 2 * s x * Real.sin θ * -Real.sin θ =
        2 * s x * Real.cos (2 * θ) by rw [Real.cos_two_mul']; ring)
  have ht3 := ((hsin.fun_pow 2).const_mul (q x)).congr_deriv
    (show q x * (2 * Real.sin θ ^ (2 - 1) * Real.cos θ) = q x * Real.sin (2 * θ) by
      rw [Real.sin_two_mul]; ring)
  exact (ht1.sub ht2).add ht3

/-- Pointwise spatial Lipschitz bound for `θ ↦ linearPruferPhaseRHS p s q x θ` when `0 < p x`. -/
theorem abs_linearPruferPhaseRHS_sub_le {p s q : ℝ → ℝ} {x : ℝ} (hp : 0 < p x) (θ₁ θ₂ : ℝ) :
    |linearPruferPhaseRHS p s q x θ₁ - linearPruferPhaseRHS p s q x θ₂| ≤
      (1 / p x + 2 * |s x| + |q x|) * |θ₁ - θ₂| := by
  refine abs_sub_le_of_hasDerivAt_le (hasDerivAt_linearPruferPhaseRHS p s q x) (fun θ ↦ ?_) θ₁ θ₂
  have hb1 : |Real.sin (2 * θ) / p x| ≤ 1 / p x := by
    rw [abs_div, abs_of_pos hp]; exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hp.le
  have hb2 : |2 * s x * Real.cos (2 * θ)| ≤ 2 * |s x| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
  have hb3 : |q x * Real.sin (2 * θ)| ≤ |q x| := by
    rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
  linarith [abs_add_le (Real.sin (2 * θ) / p x -
    2 * s x * Real.cos (2 * θ)) (q x * Real.sin (2 * θ)),
    abs_sub (Real.sin (2 * θ) / p x) (2 * s x * Real.cos (2 * θ))]

/-- Bundled `LipschitzWith` statement for `linearPruferPhaseRHS p s q x` when `0 < p x`. -/
theorem lipschitzWith_linearPruferPhaseRHS {p s q : ℝ → ℝ} {x : ℝ} (hp : 0 < p x) :
    LipschitzWith (Real.toNNReal (linearPruferPhaseLipConst p s q x))
      (linearPruferPhaseRHS p s q x) := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  rw [Real.coe_toNNReal _ (linearPruferPhaseLipConst_pos hp).le, Real.dist_eq, Real.dist_eq,
    linearPruferPhaseLipConst_apply]
  exact abs_linearPruferPhaseRHS_sub_le hp θ₁ θ₂

/-- Uniform Lipschitz bound on `[a, b]` using `linearPruferPhaseLipConstSup p s q a b`. -/
theorem abs_linearPruferPhaseRHS_sub_le_sup {p s q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b)) :
    ∀ x ∈ Icc a b, ∀ θ₁ θ₂ : ℝ,
      |linearPruferPhaseRHS p s q x θ₁ - linearPruferPhaseRHS p s q x θ₂| ≤
        linearPruferPhaseLipConstSup p s q a b * |θ₁ - θ₂| := fun x hx θ₁ θ₂ ↦ by
  have hle := linearPruferPhaseLipConst_le_sup hab hp hp_pos hs hq hx
  rw [linearPruferPhaseLipConst_apply] at hle
  exact (abs_linearPruferPhaseRHS_sub_le (hp_pos x hx) θ₁ θ₂).trans
    (mul_le_mul_of_nonneg_right hle (abs_nonneg _))

/-- Uniform `LipschitzWith` statement on `[a, b]` using `linearPruferPhaseLipConstSup`. -/
theorem lipschitzWith_linearPruferPhaseRHS_sup {p s q : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b)) :
    ∀ x ∈ Icc a b,
      LipschitzWith (Real.toNNReal (linearPruferPhaseLipConstSup p s q a b))
        (linearPruferPhaseRHS p s q x) := fun x hx ↦ by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hnonneg : 0 ≤ linearPruferPhaseLipConstSup p s q a b :=
    (linearPruferPhaseLipConst_pos (hp_pos a ha)).le.trans
      (linearPruferPhaseLipConst_le_sup hab hp hp_pos hs hq ha)
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  rw [Real.coe_toNNReal _ hnonneg, Real.dist_eq, Real.dist_eq]
  exact abs_linearPruferPhaseRHS_sub_le_sup hab hp hp_pos hs hq x hx θ₁ θ₂

/-- Global Cauchy existence and uniqueness on `[a, b]` for the decoupled linear Prüfer phase. -/
theorem existsUnique_linearPruferPhase_Icc {p s q : ℝ → ℝ} {a b x₀ : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hx₀ : x₀ ∈ Icc a b) (θ₀ : ℝ) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc a b) ∧ θ x₀ = θ₀ ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt θ (linearPruferPhaseRHS p s q x (θ x)) (Icc a b) x) ∧
      ∀ θ₂ : ℝ → ℝ, θ₂ x₀ = θ₀ →
        (∀ x ∈ Icc a b, HasDerivWithinAt θ₂ (linearPruferPhaseRHS p s q x (θ₂ x)) (Icc a b) x) →
        EqOn θ₂ θ (Icc a b) := by
  have hp_ne : ∀ x ∈ Icc a b, p x ≠ 0 := fun x hx ↦ (hp_pos x hx).ne'
  have hsin : ContinuousOn (fun z : ℝ × ℝ ↦ Real.sin z.2) (Icc a b ×ˢ univ) :=
    Real.continuous_sin.comp_continuousOn continuousOn_snd
  have hcos : ContinuousOn (fun z : ℝ × ℝ ↦ Real.cos z.2) (Icc a b ×ˢ univ) :=
    Real.continuous_cos.comp_continuousOn continuousOn_snd
  have hF_cont : ContinuousOn (uncurry (linearPruferPhaseRHS p s q)) (Icc a b ×ˢ univ) :=
    (((hcos.pow 2).div (fst_contOn hp) fun z hz ↦ hp_ne z.1 hz.1).neg.sub
      (((continuousOn_const.mul (fst_contOn hs)).mul hsin).mul hcos)).add
      ((fst_contOn hq).mul (hsin.pow 2))
  have hLip : ∀ t ∈ Icc a b, ∀ u v : ℝ,
      ‖linearPruferPhaseRHS p s q t u - linearPruferPhaseRHS p s q t v‖ ≤
        linearPruferPhaseLipConstSup p s q a b * ‖u - v‖ := fun t ht u v ↦ by
    simpa only [Real.norm_eq_abs] using
      abs_linearPruferPhaseRHS_sub_le_sup (hx₀.1.trans hx₀.2) hp hp_pos hs hq t ht u v
  exact ⟨ODE.nonautFlow (linearPruferPhaseRHS p s q) a b x₀ θ₀,
    ODE.continuousOn_nonautFlow hx₀ hF_cont hLip θ₀,
    ODE.nonautFlow_init (linearPruferPhaseRHS p s q) hx₀ θ₀,
    fun x hx ↦ ODE.hasDerivWithinAt_nonautFlow hx₀ hF_cont hLip θ₀ hx,
    fun θ₂ h0 hd ↦ ODE.eq_nonautFlow_of_hasDerivWithinAt hx₀ hF_cont hLip
      (fun x hx ↦ (hd x hx).continuousWithinAt) h0 hd⟩

/-- Bundled `∃! θ : C(Icc a b, ℝ), ...` formulation of global existence and uniqueness for the
decoupled linear Prüfer phase equation on `[a, b]`. -/
theorem existsUnique_continuousMap_linearPruferPhase_Icc {p s q : ℝ → ℝ} {a b x₀ : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hx₀ : x₀ ∈ Icc a b) (θ₀ : ℝ) :
    ∃! θ : C(Icc a b, ℝ), θ ⟨x₀, hx₀⟩ = θ₀ ∧ ∀ x (hx : x ∈ Icc a b),
      HasDerivWithinAt (fun t ↦ θ (projIcc a b (hx₀.1.trans hx₀.2) t))
        (linearPruferPhaseRHS p s q x (θ ⟨x, hx⟩)) (Icc a b) x := by
  have hab : a ≤ b := hx₀.1.trans hx₀.2
  obtain ⟨γ, hγ_cont, hγ_init, hγ_deriv, hγ_uniq⟩ :=
    existsUnique_linearPruferPhase_Icc hp hp_pos hs hq hx₀ θ₀
  refine ⟨⟨fun z ↦ γ z.1, hγ_cont.comp_continuous continuous_subtype_val fun z ↦ z.2⟩,
    ⟨hγ_init, fun x hx ↦ (hγ_deriv x hx).congr (fun t ht ↦ by simp [projIcc_of_mem hab ht])
      (by simp [projIcc_of_mem hab hx])⟩, fun θ₂ ⟨h₂_init, h₂_deriv⟩ ↦ ?_⟩
  have hEq := hγ_uniq (fun t ↦ θ₂ (projIcc a b hab t))
    (by simpa [projIcc_of_mem hab hx₀] using h₂_init)
    (fun x hx ↦ by simpa [projIcc_of_mem hab hx] using h₂_deriv x hx)
  ext ⟨x, hx⟩; simpa [projIcc_of_mem hab hx] using hEq hx

/-! ### 6. Decoupling of the Prüfer Amplitude Equation -/

/-- Decoupled amplitude factor `F(x)` in `r'(x) = r(x) F(x)` for a given phase function `θ`. -/
noncomputable def linearPruferAmpFactor (p s q θ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(Real.cos (θ x) * Real.sin (θ x) / p x) - s x * Real.sin (θ x) ^ 2 +
    s x * Real.cos (θ x) ^ 2 - q x * Real.sin (θ x) * Real.cos (θ x)

theorem linearPruferAmpFactor_def (p s q θ : ℝ → ℝ) : linearPruferAmpFactor p s q θ =
    fun x ↦ -(Real.cos (θ x) * Real.sin (θ x) / p x) - s x * Real.sin (θ x) ^ 2 +
      s x * Real.cos (θ x) ^ 2 - q x * Real.sin (θ x) * Real.cos (θ x) := by rfl

@[simp, grind =] theorem linearPruferAmpFactor_apply (p s q θ : ℝ → ℝ) (x : ℝ) :
    linearPruferAmpFactor p s q θ x =
      -(Real.cos (θ x) * Real.sin (θ x) / p x) - s x * Real.sin (θ x) ^ 2 +
        s x * Real.cos (θ x) ^ 2 - q x * Real.sin (θ x) * Real.cos (θ x) := by rfl

/-- Factorization
`linearPruferAmpRHS p s q x rVal (θ x) = rVal * linearPruferAmpFactor p s q θ x`. -/
theorem linearPruferAmpRHS_eq_mul_factor (p s q θ : ℝ → ℝ) (x rVal : ℝ) :
    linearPruferAmpRHS p s q x rVal (θ x) = rVal * linearPruferAmpFactor p s q θ x := by
  simp only [linearPruferAmpRHS_apply, linearPruferAmpFactor_apply]; ring

/-- Explicit exponential solution and uniqueness on `[a, b]` for the decoupled linear Prüfer
amplitude equation `r'(x) = linearPruferAmpRHS p s q x (r x) (θ x)`. -/
theorem existsUnique_linearPruferAmp_Icc {p s q θ : ℝ → ℝ} {a b x₀ : ℝ}
    (hp : ContinuousOn p (Icc a b)) (hp_pos : ∀ x ∈ Icc a b, 0 < p x)
    (hs : ContinuousOn s (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hθ : ContinuousOn θ (Icc a b)) (hx₀ : x₀ ∈ Icc a b) (r₀ : ℝ) :
    let r : ℝ → ℝ := fun x ↦ r₀ * Real.exp (∫ t in x₀..x, linearPruferAmpFactor p s q θ t)
    r x₀ = r₀ ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt r (linearPruferAmpRHS p s q x (r x) (θ x)) (Icc a b) x) ∧
      (0 < r₀ → ∀ x ∈ Icc a b, 0 < r x) ∧
      ∀ r₂ : ℝ → ℝ, r₂ x₀ = r₀ →
        (∀ x ∈ Icc a b,
          HasDerivWithinAt r₂ (linearPruferAmpRHS p s q x (r₂ x) (θ x)) (Icc a b) x) →
        EqOn r₂ r (Icc a b) := by
  intro r
  have hp_ne : ∀ x ∈ Icc a b, p x ≠ 0 := fun x hx ↦ (hp_pos x hx).ne'
  have hsin : ContinuousOn (fun x ↦ Real.sin (θ x)) (Icc a b) :=
    Real.continuous_sin.comp_continuousOn hθ
  have hcos : ContinuousOn (fun x ↦ Real.cos (θ x)) (Icc a b) :=
    Real.continuous_cos.comp_continuousOn hθ
  let F : ℝ → ℝ := linearPruferAmpFactor p s q θ
  have hF_cont : ContinuousOn F (Icc a b) := by
    have hF_eq : F = fun x ↦ -(Real.cos (θ x) * Real.sin (θ x) / p x) - s x * Real.sin (θ x) ^ 2 +
        s x * Real.cos (θ x) ^ 2 - q x * Real.sin (θ x) * Real.cos (θ x) :=
      linearPruferAmpFactor_def p s q θ
    rw [hF_eq]
    exact (((((hcos.mul hsin).div hp hp_ne).neg).sub (hs.mul (hsin.pow 2))).add
      (hs.mul (hcos.pow 2))).sub ((hq.mul hsin).mul hcos)
  have hI_deriv : ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun t ↦ ∫ s in x₀..t, F s) (F x) (Icc a b) x := fun x hx ↦
    hasDerivWithinAt_integral_Icc hx₀ hF_cont hx
  have hr₀ : r x₀ = r₀ := by simp [r]
  have hr_deriv : ∀ x ∈ Icc a b,
      HasDerivWithinAt r (linearPruferAmpRHS p s q x (r x) (θ x)) (Icc a b) x := fun x hx ↦
    ((hI_deriv x hx).exp.const_mul r₀).congr_deriv (by
      rw [linearPruferAmpRHS_eq_mul_factor]; dsimp only [r, F]; ring)
  refine ⟨hr₀, hr_deriv, fun hr₀_pos x _ ↦ mul_pos hr₀_pos (Real.exp_pos _),
    fun r₂ hr₂₀ hr₂_d x hx ↦ ?_⟩
  let E : ℝ → ℝ := fun t ↦ r₂ t * Real.exp (-(∫ s in x₀..t, F s)) - r₀
  have hE_deriv : ∀ t ∈ Icc a b, HasDerivWithinAt E 0 (Icc a b) t := fun t ht ↦ by
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (-(∫ s in x₀..u, F s)))
        (Real.exp (-(∫ s in x₀..t, F s)) * (-F t)) (Icc a b) t :=
      (hI_deriv t ht).fun_neg.exp
    have hr₂_dt : HasDerivWithinAt r₂ (r₂ t * F t) (Icc a b) t := by
      simpa only [linearPruferAmpRHS_eq_mul_factor] using hr₂_d t ht
    exact ((hr₂_dt.mul hexp).sub (hasDerivWithinAt_const t (Icc a b) r₀)).congr_deriv (by ring)
  have hEx_le := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := E) (f' := fun _ ↦ 0)
    (δ := 0) (K := 0) (ε := 0) hx₀ (fun t ht ↦ (hE_deriv t ht).continuousWithinAt)
    (fun t ht ↦ (hE_deriv t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (by simp [E, hr₂₀]) (fun _ _ ↦ by simp) x hx
  rw [gronwallBound_ε0_δ0] at hEx_le
  have hmul : r₂ x * Real.exp (-(∫ s in x₀..x, F s)) = r₀ :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hEx_le)
  calc r₂ x = r₂ x * (Real.exp (-(∫ s in x₀..x, F s)) * Real.exp (∫ s in x₀..x, F s)) := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = (r₂ x * Real.exp (-(∫ s in x₀..x, F s))) * Real.exp (∫ s in x₀..x, F s) := by ring
    _ = r x := by rw [hmul]

/-! ### 7. Non-Degenerate Oscillating Benchmark on `[0, π]` -/

/-- Non-degenerate linear benchmark on `[0, π]` with `p(x) = 1`, `s(x) = 1`, `q(x) = -2`, and
oscillating solution `y(x) = sin(x)`. -/
theorem linear_quasi_sl_prufer_benchmark_Icc :
    let p : ℝ → ℝ := fun _ ↦ 1; let s : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ → ℝ := fun _ ↦ -2; let y : ℝ → ℝ := Real.sin
    IsLinearQuasiSLSolOn p s q y (Icc 0 Real.pi) ∧
      y 0 = 0 ∧ y Real.pi = 0 ∧ 0 < y (Real.pi / 2) ∧
      ∃ r θ : ℝ → ℝ, ContDiffOn ℝ 1 r (Icc 0 Real.pi) ∧ ContDiffOn ℝ 1 θ (Icc 0 Real.pi) ∧
        IsLinearPruferSystemSolOn p s q r θ (Icc 0 Real.pi) ∧
        PruferSubstitutionOn p s y r θ (Icc 0 Real.pi) ∧ ∀ x ∈ Icc 0 Real.pi, 0 < r x := by
  intro p s q y; have hU : UniqueDiffOn ℝ (Icc 0 Real.pi) := uniqueDiffOn_Icc Real.pi_pos
  have hpqd : ∀ x ∈ Icc 0 Real.pi,
      p x * quasiDerivWithin s y (Icc 0 Real.pi) x = Real.cos x + Real.sin x := fun x hx ↦ by
    rw [quasiDerivWithin_apply, (Real.hasDerivAt_sin x).hasDerivWithinAt.derivWithin (hU x hx)]
    dsimp only [p, s, y]; ring
  have hsol : IsLinearQuasiSLSolOn p s q y (Icc 0 Real.pi) := by
    refine ⟨fun x _ ↦ (Real.hasDerivAt_sin x).differentiableAt.differentiableWithinAt,
      fun x hx ↦ ?_⟩
    have hqd_x : quasiDerivWithin s y (Icc 0 Real.pi) x = Real.cos x + Real.sin x := by
      rw [quasiDerivWithin_apply, (Real.hasDerivAt_sin x).hasDerivWithinAt.derivWithin (hU x hx)]
      dsimp only [s, y]; ring
    exact (((Real.hasDerivAt_cos x).add (Real.hasDerivAt_sin x)).hasDerivWithinAt.congr_deriv
      (by rw [hqd_x]; dsimp only [p, s, q, y]; ring)).congr (fun t ht ↦ hpqd t ht) (hpqd x hx)
  have hy_half : 0 < y (Real.pi / 2) := by
    dsimp only [y]; rw [Real.sin_pi_div_two]; norm_num
  exact ⟨hsol, by simp [y], by simp [y], hy_half, exists_isLinearPruferSystemSolOn_of_nontrivial
    Real.pi_pos continuousOn_const (fun _ _ ↦ zero_lt_one) continuousOn_const
    continuousOn_const hsol
    ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hy_half.ne'⟩⟩

end Papers.arxiv_2508_12369
