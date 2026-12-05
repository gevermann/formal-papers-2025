/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bisna Mary Eldo, Sarbendu Rakshit, Naoki
   Masuda, "Dimensional reduction of dynamical systems on graphons", arXiv:2503.17268 (v2),
   https://arxiv.org/abs/2503.17268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17268.Defs
public import Papers.arxiv_2503_17268.ExistenceBoundedness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Positively Invariant Domains, Bounded-Domain Existence, and Uniform Bounds (v2)

This module formalizes the bounded-domain Lipschitz hypotheses (Assumption 1), positively
invariant domain framework (Assumption 2), clamping Lipschitz extensions, the Fréchet-Lyapunov
inward-pointing positive invariance theorem, Theorem 1 (existence, uniqueness, regularity, and
continuous dependence on the invariant domain $S \subset L^q(I)$), and Remark 1 (uniform-in-$(T,W)$
$L^\infty(I)$ bound) of `arXiv:2503.17268v2`.

## Source correspondence

- `arXiv_v2.tex` (`arXiv:2503.17268v2`):
  - Section 3,
  - Section 3.1.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped ENNReal InnerProductSpace NNReal Topology unitInterval

namespace Papers.arxiv_2503_17268

/-! ### 1. Bounded-Domain Lipschitz Assumptions (v2 Assumption 1) -/

section BoundedLipschitz

/-- Bounded-domain Assumption 1: `f` is Lipschitz on `Ω ⊆ ℝ`. -/
def IsSelfLipschitzOn (Ω : Set ℝ) (f : ℝ → ℝ) (Lf : ℝ) : Prop :=
  0 ≤ Lf ∧ ∀ x ∈ Ω, ∀ x' ∈ Ω, |f x - f x'| ≤ Lf * |x - x'|

@[simp, grind =]
theorem isSelfLipschitzOn_iff (Ω : Set ℝ) (f : ℝ → ℝ) (Lf : ℝ) :
    IsSelfLipschitzOn Ω f Lf ↔ 0 ≤ Lf ∧ ∀ x ∈ Ω, ∀ x' ∈ Ω, |f x - f x'| ≤ Lf * |x - x'| := by
  rw [IsSelfLipschitzOn]

theorem IsSelfLipschitzOn.nonneg {Ω : Set ℝ} {f : ℝ → ℝ} {Lf : ℝ}
    (hf : IsSelfLipschitzOn Ω f Lf) : 0 ≤ Lf := hf.1

theorem IsSelfLipschitz.isSelfLipschitzOn {f : ℝ → ℝ} {Lf : ℝ}
    (hf : IsSelfLipschitz f Lf) (Ω : Set ℝ) : IsSelfLipschitzOn Ω f Lf :=
  ⟨hf.nonneg, fun x _ x' _ ↦ (isSelfLipschitz_iff f Lf).mp hf x x'⟩

/-- Bounded-domain Assumption 1: `G` is Lipschitz on `Ω × Ω`. -/
def IsCouplingLipschitzOn (Ω : Set ℝ) (G : ℝ → ℝ → ℝ) (LG : ℝ) : Prop :=
  0 ≤ LG ∧ ∀ x₁ ∈ Ω, ∀ y₁ ∈ Ω, ∀ x₂ ∈ Ω, ∀ y₂ ∈ Ω,
    |G x₁ y₁ - G x₂ y₂| ≤ LG * Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2)

@[simp, grind =]
theorem isCouplingLipschitzOn_iff (Ω : Set ℝ) (G : ℝ → ℝ → ℝ) (LG : ℝ) :
    IsCouplingLipschitzOn Ω G LG ↔
      0 ≤ LG ∧ ∀ x₁ ∈ Ω, ∀ y₁ ∈ Ω, ∀ x₂ ∈ Ω, ∀ y₂ ∈ Ω,
        |G x₁ y₁ - G x₂ y₂| ≤ LG * Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [IsCouplingLipschitzOn]

theorem IsCouplingLipschitzOn.nonneg {Ω : Set ℝ} {G : ℝ → ℝ → ℝ} {LG : ℝ}
    (hG : IsCouplingLipschitzOn Ω G LG) : 0 ≤ LG := hG.1

theorem IsCouplingLipschitzOn.abs_sub_le_add {Ω : Set ℝ} {G : ℝ → ℝ → ℝ} {LG : ℝ}
    (hG : IsCouplingLipschitzOn Ω G LG) {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : x₁ ∈ Ω) (hy₁ : y₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) (hy₂ : y₂ ∈ Ω) :
    |G x₁ y₁ - G x₂ y₂| ≤ LG * (|x₁ - x₂| + |y₁ - y₂|) := by
  have hsq : Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) ≤ |x₁ - x₂| + |y₁ - y₂| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [← sq_abs (x₁ - x₂), ← sq_abs (y₁ - y₂)]
    nlinarith [abs_nonneg (x₁ - x₂), abs_nonneg (y₁ - y₂)]
  exact (hG.2 x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂).trans (mul_le_mul_of_nonneg_left hsq hG.nonneg)

theorem IsCouplingLipschitz.isCouplingLipschitzOn {G : ℝ → ℝ → ℝ} {LG : ℝ}
    (hG : IsCouplingLipschitz G LG) (Ω : Set ℝ) : IsCouplingLipschitzOn Ω G LG :=
  ⟨hG.nonneg, fun x₁ _ y₁ _ x₂ _ y₂ _ ↦ (isCouplingLipschitz_iff G LG).mp hG x₁ y₁ x₂ y₂⟩

end BoundedLipschitz

/-! ### 2. Clamping Lipschitz Extensions onto `[a, b]` -/

section ClampingExtensions

/-- Nearest-point projection (clamping) of `x : ℝ` onto `[a, b]` when `a ≤ b`. -/
def clampIcc (a b x : ℝ) : ℝ := max a (min x b)

theorem clampIcc_def (a b : ℝ) : clampIcc a b = fun x ↦ max a (min x b) := by
  funext x; rw [clampIcc]

@[simp, grind =]
theorem clampIcc_apply (a b x : ℝ) : clampIcc a b x = max a (min x b) := by rw [clampIcc]

theorem clampIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clampIcc a b x ∈ Icc a b := by
  rw [clampIcc_apply]; exact ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

theorem clampIcc_eq_self {a b x : ℝ} (hx : x ∈ Icc a b) : clampIcc a b x = x := by
  rw [clampIcc_apply, min_eq_left hx.2, max_eq_right hx.1]

theorem abs_clampIcc_sub_le (a b x y : ℝ) : |clampIcc a b x - clampIcc a b y| ≤ |x - y| := by
  simp only [clampIcc_apply]
  have h1 := abs_max_sub_max_le_abs (min x b) (min y b) a
  have h2 : |min x b - min y b| ≤ |x - y| := by simpa using abs_min_sub_min_le_max x b y b
  rw [max_comm a (min x b), max_comm a (min y b)]; exact h1.trans h2

theorem continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) := by
  rw [clampIcc_def]; exact continuous_const.max (continuous_id.min continuous_const)

/-- Clamping extension `x ↦ f (clampIcc a b x)` of `f` from `[a, b]` to `ℝ`. -/
def extendSelfIcc (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f (clampIcc a b x)

theorem extendSelfIcc_def (a b : ℝ) (f : ℝ → ℝ) :
    extendSelfIcc a b f = fun x ↦ f (clampIcc a b x) := by funext x; rw [extendSelfIcc]

@[simp, grind =]
theorem extendSelfIcc_apply (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    extendSelfIcc a b f x = f (clampIcc a b x) := by rw [extendSelfIcc]

theorem extendSelfIcc_eq_of_mem {a b : ℝ} (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    extendSelfIcc a b f x = f x := by rw [extendSelfIcc_apply, clampIcc_eq_self hx]

theorem isSelfLipschitz_extendSelfIcc {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} {Lf : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) : IsSelfLipschitz (extendSelfIcc a b f) Lf := by
  rw [isSelfLipschitz_iff]; intro x x'; rw [extendSelfIcc_apply, extendSelfIcc_apply]
  exact (hf.2 _ (clampIcc_mem hab x) _ (clampIcc_mem hab x')).trans
    (mul_le_mul_of_nonneg_left (abs_clampIcc_sub_le a b x x') hf.nonneg)

/-- Clamping extension `(x, y) ↦ G (clampIcc a b x) (clampIcc a b y)` on `ℝ^2`. -/
def extendCouplingIcc (a b : ℝ) (G : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  G (clampIcc a b x) (clampIcc a b y)

theorem extendCouplingIcc_def (a b : ℝ) (G : ℝ → ℝ → ℝ) :
    extendCouplingIcc a b G = fun x y ↦ G (clampIcc a b x) (clampIcc a b y) := by
  funext x y; rw [extendCouplingIcc]

@[simp, grind =]
theorem extendCouplingIcc_apply (a b : ℝ) (G : ℝ → ℝ → ℝ) (x y : ℝ) :
    extendCouplingIcc a b G x y = G (clampIcc a b x) (clampIcc a b y) := by rw [extendCouplingIcc]

theorem extendCouplingIcc_eq_of_mem {a b : ℝ} (G : ℝ → ℝ → ℝ) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : extendCouplingIcc a b G x y = G x y := by
  rw [extendCouplingIcc_apply, clampIcc_eq_self hx, clampIcc_eq_self hy]

theorem isCouplingLipschitz_extendCouplingIcc {a b : ℝ} (hab : a ≤ b) {G : ℝ → ℝ → ℝ}
    {LG : ℝ} (hG : IsCouplingLipschitzOn (Icc a b) G LG) :
    IsCouplingLipschitz (extendCouplingIcc a b G) LG := by
  rw [isCouplingLipschitz_iff]; intro x₁ y₁ x₂ y₂
  rw [extendCouplingIcc_apply, extendCouplingIcc_apply]
  have h1 := hG.2 _ (clampIcc_mem hab x₁) _ (clampIcc_mem hab y₁)
    _ (clampIcc_mem hab x₂) _ (clampIcc_mem hab y₂)
  have hx : (clampIcc a b x₁ - clampIcc a b x₂) ^ 2 ≤ (x₁ - x₂) ^ 2 := by
    rw [← sq_abs (clampIcc a b x₁ - clampIcc a b x₂), ← sq_abs (x₁ - x₂)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampIcc_sub_le a b x₁ x₂) 2
  have hy : (clampIcc a b y₁ - clampIcc a b y₂) ^ 2 ≤ (y₁ - y₂) ^ 2 := by
    rw [← sq_abs (clampIcc a b y₁ - clampIcc a b y₂), ← sq_abs (y₁ - y₂)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampIcc_sub_le a b y₁ y₂) 2
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add hx hy)) hG.nonneg)

end ClampingExtensions

/-! ### 3. Invariant Domain, `L^∞ → L^q` Embedding, and Intrinsic Solutions (v2 Assumption 2) -/

section InvariantSolutions

/-- Domain `S = { u ∈ L^q(I) | u(y) ∈ Ω for a.e. y ∈ I }`. -/
def invariantDomain (Ω : Set ℝ) (q : ℝ≥0∞) : Set (Lp ℝ q (volume : Measure I)) :=
  { u | ∀ᵐ y : I ∂volume, (u : I → ℝ) y ∈ Ω }

@[simp, grind =]
theorem mem_invariantDomain_iff (Ω : Set ℝ) (q : ℝ≥0∞) (u : Lp ℝ q (volume : Measure I)) :
    u ∈ invariantDomain Ω q ↔ ∀ᵐ y : I ∂volume, (u : I → ℝ) y ∈ Ω := Iff.rfl

/-- Canonical continuous linear embedding `L^∞(I) →L[ℝ] L^q(I)` for `1 ≤ q`. -/
def lpTopToLp (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Lp ℝ ∞ (volume : Measure I) →L[ℝ] Lp ℝ q (volume : Measure I) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ((Lp.memLp u).mono_exponent le_top).toLp (u : I → ℝ)
      map_add' := fun u v ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (u + v)).mono_exponent le_top).coeFn_toLp, Lp.coeFn_add u v,
          Lp.coeFn_add (((Lp.memLp u).mono_exponent le_top).toLp (u : I → ℝ))
            (((Lp.memLp v).mono_exponent le_top).toLp (v : I → ℝ)),
          ((Lp.memLp u).mono_exponent le_top).coeFn_toLp,
          ((Lp.memLp v).mono_exponent le_top).coeFn_toLp] with y huv h1 h2 hu hv
        rw [huv, h1, h2, Pi.add_apply, Pi.add_apply, hu, hv]
      map_smul' := fun c u ↦ Lp.ext <| by
        filter_upwards [((Lp.memLp (c • u)).mono_exponent le_top).coeFn_toLp, Lp.coeFn_smul c u,
          Lp.coeFn_smul c (((Lp.memLp u).mono_exponent le_top).toLp (u : I → ℝ)),
          ((Lp.memLp u).mono_exponent le_top).coeFn_toLp] with y hcu h1 h2 hu
        rw [RingHom.id_apply, hcu, h1, h2, Pi.smul_apply, Pi.smul_apply, hu] }
    1 fun u ↦ by
      let uq : Lp ℝ q (volume : Measure I) :=
        ((Lp.memLp u).mono_exponent le_top).toLp (u : I → ℝ)
      change ‖uq‖ ≤ 1 * ‖u‖
      rw [one_mul, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae ((Lp.memLp u).mono_exponent le_top).coeFn_toLp]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u) (eLpNorm_le_eLpNorm_of_exponent_le le_top)

theorem coeFn_lpTopToLp (q : ℝ≥0∞) [Fact (1 ≤ q)] (u : Lp ℝ ∞ (volume : Measure I)) :
    (lpTopToLp q u : I → ℝ) =ᵐ[volume] u :=
  ((Lp.memLp u).mono_exponent le_top).coeFn_toLp

theorem norm_lpTopToLp_le (q : ℝ≥0∞) [Fact (1 ≤ q)] (u : Lp ℝ ∞ (volume : Measure I)) :
    ‖lpTopToLp q u‖ ≤ ‖u‖ :=
  ((lpTopToLp q).le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg u) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

theorem lpTopToLp_inj (q : ℝ≥0∞) [Fact (1 ≤ q)] {u v : Lp ℝ ∞ (volume : Measure I)} :
    lpTopToLp q u = lpTopToLp q v ↔ u = v := by
  refine ⟨fun h ↦ Lp.ext ?_, fun h ↦ congrArg (lpTopToLp q) h⟩
  filter_upwards [coeFn_lpTopToLp q u, coeFn_lpTopToLp q v] with y hu hv; rw [← hu, ← hv, h]

theorem lpTopToLp_mem_invariantDomain_iff (Ω : Set ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : Lp ℝ ∞ (volume : Measure I)) :
    lpTopToLp q u ∈ invariantDomain Ω q ↔ u ∈ invariantDomain Ω ∞ := by
  simp only [mem_invariantDomain_iff]
  exact ⟨fun h ↦ by filter_upwards [coeFn_lpTopToLp q u, h] with y hy hyΩ; rwa [← hy],
    fun h ↦ by filter_upwards [coeFn_lpTopToLp q u, h] with y hy hyΩ; rwa [hy]⟩

theorem memLp_top_of_mem_invariantDomain {a b : ℝ} {q : ℝ≥0∞}
    (u : Lp ℝ q (volume : Measure I)) (hu : u ∈ invariantDomain (Icc a b) q) :
    MemLp (u : I → ℝ) ∞ (volume : Measure I) := by
  refine MemLp.of_bound (Lp.aestronglyMeasurable u) (max |a| |b|) ?_
  filter_upwards [hu] with y hy; rw [Real.norm_eq_abs, abs_le]
  exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le a) hy.1),
    le_trans hy.2 (le_trans (le_abs_self b) (le_max_right _ _))⟩

theorem graphonRHSLp_lpTopToLp (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (u : Lp ℝ ∞ (volume : Measure I)) :
    graphonRHSLp f G hf hG W q (lpTopToLp q u) =
      lpTopToLp q (graphonRHSLp f G hf hG W ∞ u) := by
  apply Lp.ext
  have hK : ∀ y : I, (lpTopToLp q u : I → ℝ) y = u y →
      graphonCouplingMap W G (lpTopToLp q u) y = graphonCouplingMap W G u y := fun y hy ↦ by
    rw [graphonCouplingMap_def, graphonCouplingMap_def]
    refine integral_congr_ae ?_; filter_upwards [coeFn_lpTopToLp q u] with y' hy'; rw [hy, hy']
  filter_upwards [coeFn_graphonRHSLp f G hf hG W q (lpTopToLp q u),
    coeFn_lpTopToLp q (graphonRHSLp f G hf hG W ∞ u),
    coeFn_graphonRHSLp f G hf hG W ∞ u, coeFn_lpTopToLp q u] with y hL h1 hR hy
  rw [hL, h1, hR, graphonRHSMap_def, graphonRHSMap_def]
  dsimp only
  rw [hy, hK y hy]

theorem graphonSolution_lpTopToLp (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (g : Lp ℝ ∞ (volume : Measure I)) (t : ℝ) :
    graphonSolution f G hf hG W q (lpTopToLp q g) t =
      lpTopToLp q (graphonSolution f G hf hG W ∞ g t) := by
  let x : ℝ → Lp ℝ q (volume : Measure I) :=
    fun s ↦ lpTopToLp q (graphonSolution f G hf hG W ∞ g s)
  have hx : IsGraphonSolution f G hf hG W q (lpTopToLp q g) x := by
    rw [isGraphonSolution_iff]
    refine ⟨by simp [x], fun s ↦ ?_⟩
    have hderiv := HasFDerivAt.comp_hasDerivAt s (lpTopToLp q).hasFDerivAt
      (hasDerivAt_graphonSolution f G hf hG W ∞ g s)
    simpa only [Function.comp_def, x, ← graphonRHSLp_lpTopToLp f G hf hG W q] using hderiv
  exact (congrFun (eq_graphonSolution f G hf hG W q hx) t).symm

theorem graphonRHSMap_congr_invariant {a b : ℝ} (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (W : Graphon I (volume : Measure I)) {q : ℝ≥0∞} {u : Lp ℝ q (volume : Measure I)}
    (hu : u ∈ invariantDomain (Icc a b) q) :
    graphonRHSMap (extendSelfIcc a b f) (extendCouplingIcc a b G) W u =ᵐ[volume]
      graphonRHSMap f G W u := by
  filter_upwards [hu] with y hy
  rw [graphonRHSMap_def, graphonRHSMap_def]
  dsimp only
  rw [extendSelfIcc_eq_of_mem f hy, graphonCouplingMap_def, graphonCouplingMap_def]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [hu] with y' hy'; rw [extendCouplingIcc_eq_of_mem G hy hy']

theorem memLp_graphonRHSMap_of_mem_invariantDomain {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    (W : Graphon I (volume : Measure I)) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {u : Lp ℝ q (volume : Measure I)} (hu : u ∈ invariantDomain (Icc a b) q) :
    MemLp (graphonRHSMap f G W u) q (volume : Measure I) :=
  (Lp.memLp (graphonRHSLp (extendSelfIcc a b f) (extendCouplingIcc a b G)
    (isSelfLipschitz_extendSelfIcc hab hf) (isCouplingLipschitz_extendCouplingIcc hab hG)
    W q u)).ae_eq
      ((coeFn_graphonRHSLp _ _ _ _ W q u).trans (graphonRHSMap_congr_invariant f G W hu))

/-- Intrinsic solution predicate on `[0, T]` inside `invariantDomain Ω q`. -/
def IsGraphonSolutionOn (Ω : Set ℝ) (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (T : ℝ) (g : Lp ℝ q (volume : Measure I)) (x : ℝ → Lp ℝ q (volume : Measure I)) : Prop :=
  x 0 = g ∧ (∀ t ∈ Icc (0 : ℝ) T, x t ∈ invariantDomain Ω q) ∧
    ∀ t ∈ Icc (0 : ℝ) T, ∃ v : Lp ℝ q (volume : Measure I),
      HasDerivWithinAt x v (Icc 0 T) t ∧ (v : I → ℝ) =ᵐ[volume] graphonRHSMap f G W (x t)

@[simp, grind =]
theorem isGraphonSolutionOn_iff (Ω : Set ℝ) (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (T : ℝ) (g : Lp ℝ q (volume : Measure I)) (x : ℝ → Lp ℝ q (volume : Measure I)) :
    IsGraphonSolutionOn Ω f G W q T g x ↔
      x 0 = g ∧ (∀ t ∈ Icc (0 : ℝ) T, x t ∈ invariantDomain Ω q) ∧
        ∀ t ∈ Icc (0 : ℝ) T, ∃ v : Lp ℝ q (volume : Measure I),
          HasDerivWithinAt x v (Icc 0 T) t ∧ (v : I → ℝ) =ᵐ[volume] graphonRHSMap f G W (x t) :=
  Iff.rfl

/-- Intrinsic global forward-time solution predicate on `[0, ∞)` inside `invariantDomain Ω q`. -/
def IsGraphonSolutionOnIci (Ω : Set ℝ) (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (g : Lp ℝ q (volume : Measure I)) (x : ℝ → Lp ℝ q (volume : Measure I)) : Prop :=
  x 0 = g ∧ (∀ t ∈ Ici (0 : ℝ), x t ∈ invariantDomain Ω q) ∧
    ∀ t ∈ Ici (0 : ℝ), ∃ v : Lp ℝ q (volume : Measure I),
      HasDerivWithinAt x v (Ici 0) t ∧ (v : I → ℝ) =ᵐ[volume] graphonRHSMap f G W (x t)

@[simp, grind =]
theorem isGraphonSolutionOnIci_iff (Ω : Set ℝ) (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (g : Lp ℝ q (volume : Measure I)) (x : ℝ → Lp ℝ q (volume : Measure I)) :
    IsGraphonSolutionOnIci Ω f G W q g x ↔
      x 0 = g ∧ (∀ t ∈ Ici (0 : ℝ), x t ∈ invariantDomain Ω q) ∧
        ∀ t ∈ Ici (0 : ℝ), ∃ v : Lp ℝ q (volume : Measure I),
          HasDerivWithinAt x v (Ici 0) t ∧ (v : I → ℝ) =ᵐ[volume] graphonRHSMap f G W (x t) :=
  Iff.rfl

section SharedParams

variable (a b : ℝ) (hab : a ≤ b) (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
  (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
  (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- v2 Assumption 2: `invariantDomain (Icc a b) q` is positively
invariant for the clamping-extended graphon ODE on `L^q(I)`. -/
def IsPositivelyInvariantDomain : Prop :=
  ∀ g ∈ invariantDomain (Icc a b) q, ∀ t ≥ (0 : ℝ),
    graphonSolution (extendSelfIcc a b f) (extendCouplingIcc a b G)
      (isSelfLipschitz_extendSelfIcc hab hf) (isCouplingLipschitz_extendCouplingIcc hab hG)
      W q g t ∈ invariantDomain (Icc a b) q

@[simp, grind =]
theorem isPositivelyInvariantDomain_iff :
    IsPositivelyInvariantDomain a b hab f G hf hG W q ↔
      ∀ g ∈ invariantDomain (Icc a b) q, ∀ t ≥ (0 : ℝ),
        graphonSolution (extendSelfIcc a b f) (extendCouplingIcc a b G)
          (isSelfLipschitz_extendSelfIcc hab hf) (isCouplingLipschitz_extendCouplingIcc hab hG)
          W q g t ∈ invariantDomain (Icc a b) q := Iff.rfl

/-- Canonical solution trajectory for bounded-domain graphon data `(f, G)` on `[a, b]`. -/
def graphonSolutionOn (g : Lp ℝ q (volume : Measure I)) : ℝ → Lp ℝ q (volume : Measure I) :=
  graphonSolution (extendSelfIcc a b f) (extendCouplingIcc a b G)
    (isSelfLipschitz_extendSelfIcc hab hf) (isCouplingLipschitz_extendCouplingIcc hab hG) W q g

theorem graphonSolutionOn_def (g : Lp ℝ q (volume : Measure I)) :
    graphonSolutionOn a b hab f G hf hG W q g =
      graphonSolution (extendSelfIcc a b f) (extendCouplingIcc a b G)
        (isSelfLipschitz_extendSelfIcc hab hf) (isCouplingLipschitz_extendCouplingIcc hab hG)
        W q g := by rw [graphonSolutionOn]

@[simp]
theorem graphonSolutionOn_zero (g : Lp ℝ q (volume : Measure I)) :
    graphonSolutionOn a b hab f G hf hG W q g 0 = g := by
  rw [graphonSolutionOn_def, graphonSolution_zero]

theorem continuous_graphonSolutionOn_apply (g : Lp ℝ q (volume : Measure I)) :
    Continuous (graphonSolutionOn a b hab f G hf hG W q g) := by
  rw [graphonSolutionOn_def]
  exact continuous_graphonSolution_apply _ _ _ _ W q g

theorem contDiff_graphonSolutionOn (g : Lp ℝ q (volume : Measure I)) :
    ContDiff ℝ 1 (graphonSolutionOn a b hab f G hf hG W q g) := by
  rw [graphonSolutionOn_def]
  exact contDiff_graphonSolution _ _ _ _ W q g

theorem dist_graphonSolutionOn_le (g₁ g₂ : Lp ℝ q (volume : Measure I)) (t : ℝ) :
    dist (graphonSolutionOn a b hab f G hf hG W q g₁ t)
      (graphonSolutionOn a b hab f G hf hG W q g₂ t) ≤
        dist g₁ g₂ * Real.exp ((Lf + 2 * LG) * |t|) := by
  rw [graphonSolutionOn_def, graphonSolutionOn_def]
  exact dist_graphonSolution_le _ _ _ _ W q g₁ g₂ t

theorem continuous_graphonSolutionOn :
    Continuous fun p : ℝ × Lp ℝ q (volume : Measure I) ↦
      graphonSolutionOn a b hab f G hf hG W q p.2 p.1 := by
  simpa only [graphonSolutionOn_def] using continuous_graphonSolution
    (extendSelfIcc a b f) (extendCouplingIcc a b G)
    (isSelfLipschitz_extendSelfIcc hab hf) (isCouplingLipschitz_extendCouplingIcc hab hG) W q

theorem continuous_graphonSolutionOn_continuousMap :
    Continuous fun g : Lp ℝ q (volume : Measure I) ↦
      (⟨graphonSolutionOn a b hab f G hf hG W q g,
        continuous_graphonSolutionOn_apply a b hab f G hf hG W q g⟩ :
          C(ℝ, Lp ℝ q (volume : Measure I))) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous ((fun p : ℝ × Lp ℝ q (volume : Measure I) ↦
      graphonSolutionOn a b hab f G hf hG W q p.2 p.1) ∘
        (fun p : Lp ℝ q (volume : Measure I) × ℝ ↦ (p.2, p.1)))
  exact (continuous_graphonSolutionOn a b hab f G hf hG W q).comp
    (continuous_snd.prodMk continuous_fst)

theorem isGraphonSolutionOn_graphonSolutionOn
    (hinv : IsPositivelyInvariantDomain a b hab f G hf hG W q)
    (T : ℝ) {g : Lp ℝ q (volume : Measure I)} (hg : g ∈ invariantDomain (Icc a b) q) :
    IsGraphonSolutionOn (Icc a b) f G W q T g (graphonSolutionOn a b hab f G hf hG W q g) := by
  rw [isGraphonSolutionOn_iff, graphonSolutionOn_def]
  refine ⟨graphonSolution_zero _ _ _ _ W q g, fun t ht ↦ hinv g hg t ht.1, fun t ht ↦
    ⟨_, (hasDerivAt_graphonSolution _ _ _ _ W q g t).hasDerivWithinAt,
      (coeFn_graphonRHSLp _ _ _ _ W q _).trans
        (graphonRHSMap_congr_invariant f G W (hinv g hg t ht.1))⟩⟩

theorem isGraphonSolutionOnIci_graphonSolutionOn
    (hinv : IsPositivelyInvariantDomain a b hab f G hf hG W q)
    {g : Lp ℝ q (volume : Measure I)} (hg : g ∈ invariantDomain (Icc a b) q) :
    IsGraphonSolutionOnIci (Icc a b) f G W q g (graphonSolutionOn a b hab f G hf hG W q g) := by
  rw [isGraphonSolutionOnIci_iff, graphonSolutionOn_def]
  refine ⟨graphonSolution_zero _ _ _ _ W q g, fun t ht ↦ hinv g hg t ht, fun t ht ↦
    ⟨_, (hasDerivAt_graphonSolution _ _ _ _ W q g t).hasDerivWithinAt,
      (coeFn_graphonRHSLp _ _ _ _ W q _).trans
        (graphonRHSMap_congr_invariant f G W (hinv g hg t ht))⟩⟩

/-- Uniqueness on `[0, T]` (`0 < T`): any `IsGraphonSolutionOn` equals `graphonSolutionOn`. -/
theorem eqOn_graphonSolutionOn_of_isGraphonSolutionOn {T : ℝ} (hT : 0 < T)
    {g : Lp ℝ q (volume : Measure I)} {x : ℝ → Lp ℝ q (volume : Measure I)}
    (hx : IsGraphonSolutionOn (Icc a b) f G W q T g x) :
    Set.EqOn x (graphonSolutionOn a b hab f G hf hG W q g) (Icc 0 T) := by
  rw [isGraphonSolutionOn_iff] at hx
  rcases hx with ⟨hx0, hx_mem, hx_deriv⟩
  let fExt := extendSelfIcc a b f; let GExt := extendCouplingIcc a b G
  let hfExt := isSelfLipschitz_extendSelfIcc hab hf
  let hGExt := isCouplingLipschitz_extendCouplingIcc hab hG
  let xExt := graphonSolutionOn a b hab f G hf hG W q g
  have hx_cont : ContinuousOn x (Icc 0 T) :=
    fun t ht ↦ (hx_deriv t ht).choose_spec.1.continuousWithinAt
  have hxExt_cont : ContinuousOn xExt (Icc 0 T) := by
    dsimp only [xExt]; rw [graphonSolutionOn_def]
    exact (continuous_graphonSolution_apply _ _ _ _ W q g).continuousOn
  have hdiff : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt (fun s ↦ x s - xExt s)
      (graphonRHSLp fExt GExt hfExt hGExt W q (x t) -
        graphonRHSLp fExt GExt hfExt hGExt W q (xExt t)) t := fun t ht ↦ by
    obtain ⟨v, hv_d, hv_ae⟩ := hx_deriv t ⟨ht.1.le, ht.2.le⟩
    have hv_eq : v = graphonRHSLp fExt GExt hfExt hGExt W q (x t) := Lp.ext <|
      hv_ae.trans ((coeFn_graphonRHSLp fExt GExt hfExt hGExt W q (x t)).trans
        (graphonRHSMap_congr_invariant f G W (hx_mem t ⟨ht.1.le, ht.2.le⟩))).symm
    have hxt : HasDerivAt x (graphonRHSLp fExt GExt hfExt hGExt W q (x t)) t := by
      rw [← hv_eq]; exact hv_d.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hxExt : HasDerivAt xExt (graphonRHSLp fExt GExt hfExt hGExt W q (xExt t)) t := by
      dsimp only [xExt]; rw [graphonSolutionOn_def]
      exact hasDerivAt_graphonSolution fExt GExt hfExt hGExt W q g t
    exact hxt.sub hxExt
  have hbound : ∀ t ∈ Ioo (0 : ℝ) T,
      ‖graphonRHSLp fExt GExt hfExt hGExt W q (x t) -
        graphonRHSLp fExt GExt hfExt hGExt W q (xExt t)‖ ≤
        (Lf + 2 * LG) * ‖x t - xExt t‖ + 0 := fun t _ ↦ by
    rw [add_zero]; exact norm_graphonRHSLp_sub_le fExt GExt hfExt hGExt W q (x t) (xExt t)
  have hinit : ‖x 0 - xExt 0‖ ≤ 0 := by simp [xExt, hx0]
  intro t ht
  have hgron := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (t₀ := 0) ⟨le_rfl, hT.le⟩
    (hx_cont.sub hxExt_cont) hdiff hinit hbound t ht
  have hzero : gronwallBound 0 (Lf + 2 * LG) 0 |t - 0| = 0 := by
    by_cases hK0 : Lf + 2 * LG = 0
    · simp [gronwallBound_K0, hK0]
    · simp [gronwallBound_of_K_ne_0 hK0]
  rw [hzero] at hgron; exact sub_eq_zero.mp (norm_le_zero_iff.mp hgron)

end SharedParams

end InvariantSolutions

/-! ### 4. Fréchet-Lyapunov Inward-Pointing Positive Invariance Theorem -/

section InwardInvariance

private lemma abs_clampIcc_le_max_abs (a b x : ℝ) : |clampIcc a b x| ≤ max |a| |b| := by
  rw [clampIcc_apply, abs_le]
  exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le a) (le_max_left _ _)),
    max_le (le_trans (le_abs_self a) (le_max_left _ _))
      (le_trans (min_le_right _ _) (le_trans (le_abs_self b) (le_max_right _ _)))⟩

/-- Clamping operator on $L^2(I)$ induced by `clampIcc a b`. -/
def clampLp (a b : ℝ) (u : Lp ℝ 2 (volume : Measure I)) : Lp ℝ 2 (volume : Measure I) :=
  (MemLp.of_bound
    ((continuous_clampIcc a b).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
    (max |a| |b|) (ae_of_all _ fun y ↦ by
      simpa only [Real.norm_eq_abs] using abs_clampIcc_le_max_abs a b (u y))).toLp
    (fun y ↦ clampIcc a b (u y))

theorem clampLp_def (a b : ℝ) (u : Lp ℝ 2 (volume : Measure I)) :
    clampLp a b u =
      (MemLp.of_bound
        ((continuous_clampIcc a b).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
        (max |a| |b|) (ae_of_all _ fun y ↦ by
          simpa only [Real.norm_eq_abs] using abs_clampIcc_le_max_abs a b (u y))).toLp
        (fun y ↦ clampIcc a b (u y)) := by rw [clampLp]

theorem coeFn_clampLp (a b : ℝ) (u : Lp ℝ 2 (volume : Measure I)) :
    (clampLp a b u : I → ℝ) =ᵐ[volume] fun y ↦ clampIcc a b (u y) := by
  rw [clampLp_def]; exact MemLp.coeFn_toLp _

theorem clampLp_eq_self_of_mem {a b : ℝ} {u : Lp ℝ 2 (volume : Measure I)}
    (hu : u ∈ invariantDomain (Icc a b) 2) : clampLp a b u = u := by
  apply Lp.ext
  filter_upwards [coeFn_clampLp a b u, hu] with y hy hyΩ; rw [hy, clampIcc_eq_self hyΩ]

theorem mem_invariantDomain_of_eq_clampLp {a b : ℝ} (hab : a ≤ b)
    {u : Lp ℝ 2 (volume : Measure I)} (hu : u = clampLp a b u) :
    u ∈ invariantDomain (Icc a b) 2 := by
  rw [mem_invariantDomain_iff]
  filter_upwards [coeFn_clampLp a b u] with y hy; rw [hu, hy]; exact clampIcc_mem hab (u y)

/-- Squared $L^2$-distance `‖u - clampLp a b u‖^2` to the invariant cube `[a, b]`. -/
def excessSq (a b : ℝ) (u : Lp ℝ 2 (volume : Measure I)) : ℝ := ‖u - clampLp a b u‖ ^ 2

theorem excessSq_def (a b : ℝ) (u : Lp ℝ 2 (volume : Measure I)) :
    excessSq a b u = ‖u - clampLp a b u‖ ^ 2 := by rw [excessSq]

theorem excessSq_nonneg (a b : ℝ) (u : Lp ℝ 2 (volume : Measure I)) : 0 ≤ excessSq a b u := by
  rw [excessSq_def]; exact sq_nonneg _

theorem excessSq_eq_zero_iff (a b : ℝ) (u : Lp ℝ 2 (volume : Measure I)) :
    excessSq a b u = 0 ↔ u = clampLp a b u := by
  rw [excessSq_def, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

private lemma abs_sq_sub_clamp_error (a b r δ : ℝ) :
    |(r + δ - clampIcc a b (r + δ)) ^ 2 - (r - clampIcc a b r) ^ 2 -
      2 * (r - clampIcc a b r) * δ| ≤ δ ^ 2 := by
  simp only [clampIcc_apply, max_def, min_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    nlinarith [sq_nonneg (r + δ - a), sq_nonneg (r + δ - b), sq_nonneg (r - a), sq_nonneg (r - b)]

private lemma excessSq_eq_integral (a b : ℝ) (u : Lp ℝ 2 (volume : Measure I)) :
    excessSq a b u = ∫ y : I, ((u : I → ℝ) y - clampIcc a b (u y)) ^ 2 := by
  rw [excessSq_def, ← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub u (clampLp a b u), coeFn_clampLp a b u] with y hsub hc
  rw [hsub, Pi.sub_apply, hc, Real.norm_eq_abs, sq_abs]

private lemma integrable_sub_clampIcc_sq (a b : ℝ) (u : Lp ℝ 2 (volume : Measure I)) :
    Integrable (fun y : I ↦ ((u : I → ℝ) y - clampIcc a b (u y)) ^ 2) volume := by
  refine ((Lp.memLp (u - clampLp a b u)).integrable_norm_pow two_ne_zero).congr ?_
  filter_upwards [Lp.coeFn_sub u (clampLp a b u), coeFn_clampLp a b u] with y hsub hc
  rw [hsub, Pi.sub_apply, hc, Real.norm_eq_abs, sq_abs]

/-- Fréchet derivative of `excessSq a b` at `u : L^2(I)` is `h ↦ 2 * ⟪u - clampLp a b u, h⟫_ℝ`. -/
theorem hasFDerivAt_excessSq (a b : ℝ) (u : Lp ℝ 2 (volume : Measure I)) :
    HasFDerivAt (excessSq a b) ((2 : ℝ) • innerSL ℝ (u - clampLp a b u)) u := by
  rw [hasFDerivAt_iff_tendsto]
  have hrem : ∀ u' : Lp ℝ 2 (volume : Measure I),
      |excessSq a b u' - excessSq a b u -
          ((2 : ℝ) • innerSL ℝ (u - clampLp a b u)) (u' - u)| ≤ ‖u' - u‖ ^ 2 := by
    intro u'; let h : Lp ℝ 2 (volume : Measure I) := u' - u
    have hu' : u' = u + h := by simp [h]
    have h1 := excessSq_eq_integral a b u'; have h2 := excessSq_eq_integral a b u
    have h3 : ((2 : ℝ) • innerSL ℝ (u - clampLp a b u)) h =
        ∫ y : I, 2 * ((u : I → ℝ) y - clampIcc a b (u y)) * h y := by
      change 2 * ⟪u - clampLp a b u, h⟫_ℝ = _; rw [L2.inner_def, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u (clampLp a b u), coeFn_clampLp a b u] with y hsub hc
      rw [hsub, Pi.sub_apply, hc, RCLike.inner_apply, conj_trivial, mul_comm (h y)]; ring
    have hint1 := integrable_sub_clampIcc_sq a b u'
    have hint2 := integrable_sub_clampIcc_sq a b u
    have hint3 : Integrable (fun y : I ↦ 2 * ((u : I → ℝ) y - clampIcc a b (u y)) * h y)
        volume := by
      refine ((L2.integrable_inner (u - clampLp a b u) h).const_mul 2).congr ?_
      filter_upwards [Lp.coeFn_sub u (clampLp a b u), coeFn_clampLp a b u] with y hsub hc
      rw [hsub, Pi.sub_apply, hc, RCLike.inner_apply, conj_trivial, mul_comm (h y)]; ring
    have hae : (u' : I → ℝ) =ᵐ[volume] fun y ↦ u y + h y := by rw [hu']; exact Lp.coeFn_add u h
    have hint_diff : Integrable (fun y : I ↦
        ((u y + h y - clampIcc a b (u y + h y)) ^ 2 - (u y - clampIcc a b (u y)) ^ 2 -
          2 * (u y - clampIcc a b (u y)) * h y)) volume :=
      ((hint1.sub hint2).sub hint3).congr (by filter_upwards [hae] with y hy; simp [hy])
    have hint12 : Integrable (fun y : I ↦
        ((u' : I → ℝ) y - clampIcc a b (u' y)) ^ 2 -
          ((u : I → ℝ) y - clampIcc a b (u y)) ^ 2) volume := hint1.sub hint2
    have hdiff_eq : excessSq a b u' - excessSq a b u -
          ((2 : ℝ) • innerSL ℝ (u - clampLp a b u)) h =
        ∫ y : I, ((u y + h y - clampIcc a b (u y + h y)) ^ 2 -
          (u y - clampIcc a b (u y)) ^ 2 - 2 * (u y - clampIcc a b (u y)) * h y) := by
      rw [h1, h2, h3, ← integral_sub hint1 hint2, ← integral_sub hint12 hint3]
      refine integral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [hy]
    have hint_h2 : Integrable (fun y : I ↦ (h y) ^ 2) volume :=
      ((Lp.memLp h).integrable_norm_pow two_ne_zero).congr
        (ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
    have hnorm_h : ∫ y : I, (h y) ^ 2 = ‖h‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq h]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
    rw [hdiff_eq, ← Real.norm_eq_abs]
    calc ‖∫ y : I, ((u y + h y - clampIcc a b (u y + h y)) ^ 2 -
            (u y - clampIcc a b (u y)) ^ 2 - 2 * (u y - clampIcc a b (u y)) * h y)‖
        ≤ ∫ y : I, ‖((u y + h y - clampIcc a b (u y + h y)) ^ 2 -
            (u y - clampIcc a b (u y)) ^ 2 - 2 * (u y - clampIcc a b (u y)) * h y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : I, (h y) ^ 2 :=
          integral_mono hint_diff.norm hint_h2 fun y ↦ by
            rw [Real.norm_eq_abs]; exact abs_sq_sub_clamp_error a b (u y) (h y)
      _ = ‖h‖ ^ 2 := hnorm_h
  have hup : ∀ u' : Lp ℝ 2 (volume : Measure I),
      ‖u' - u‖⁻¹ * ‖excessSq a b u' - excessSq a b u -
          ((2 : ℝ) • innerSL ℝ (u - clampLp a b u)) (u' - u)‖ ≤ ‖u' - u‖ := fun u' ↦ by
    rw [Real.norm_eq_abs]
    by_cases h0 : ‖u' - u‖ = 0
    · simp [h0]
    · calc ‖u' - u‖⁻¹ * |excessSq a b u' - excessSq a b u -
              ((2 : ℝ) • innerSL ℝ (u - clampLp a b u)) (u' - u)|
          ≤ ‖u' - u‖⁻¹ * ‖u' - u‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hrem u') (inv_nonneg.mpr (norm_nonneg _))
        _ = ‖u' - u‖ := by field_simp
  have hcont : Continuous (fun t : Lp ℝ 2 (volume : Measure I) ↦ ‖t - u‖) :=
    (continuous_id.sub continuous_const).norm
  exact squeeze_zero (fun u' ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)) hup
    (by simpa only [sub_self, norm_zero] using hcont.tendsto u)

private lemma inner_sub_clampLp_graphonRHSLp_nonpos {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    (W : Graphon I (volume : Measure I))
    (ha : ∀ y : I, ∀ v : I → ℝ, Measurable v → (∀ y', v y' ∈ Icc a b) →
      0 ≤ f a + ∫ y' : I, W y y' * G a (v y'))
    (hb : ∀ y : I, ∀ v : I → ℝ, Measurable v → (∀ y', v y' ∈ Icc a b) →
      f b + ∫ y' : I, W y y' * G b (v y') ≤ 0)
    (u : Lp ℝ 2 (volume : Measure I)) :
    ⟪u - clampLp a b u, graphonRHSLp (extendSelfIcc a b f) (extendCouplingIcc a b G)
      (isSelfLipschitz_extendSelfIcc hab hf) (isCouplingLipschitz_extendCouplingIcc hab hG)
      W 2 u⟫_ℝ ≤ 0 := by
  let v : I → ℝ := fun y' ↦ clampIcc a b (u y')
  have hv_meas : Measurable v :=
    (continuous_clampIcc a b).measurable.comp (Lp.stronglyMeasurable u).measurable
  have hv_mem : ∀ y' : I, v y' ∈ Icc a b := fun y' ↦ clampIcc_mem hab (u y')
  rw [L2.inner_def]; refine integral_nonpos_of_ae ?_
  filter_upwards [Lp.coeFn_sub u (clampLp a b u), coeFn_clampLp a b u,
    coeFn_graphonRHSLp (extendSelfIcc a b f) (extendCouplingIcc a b G)
      (isSelfLipschitz_extendSelfIcc hab hf) (isCouplingLipschitz_extendCouplingIcc hab hG)
      W 2 u] with y hsub hc hR
  change _ ≤ 0
  rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hc, hR,
    graphonRHSMap_def, graphonCouplingMap_def, mul_comm]
  dsimp only
  have hcoupl : ∀ c : ℝ,
      (∫ y' : I, W y y' * extendCouplingIcc a b G c (u y')) =
        ∫ y' : I, W y y' * G (clampIcc a b c) (v y') := fun c ↦
    integral_congr_ae (ae_of_all _ fun y' ↦ by dsimp only; rw [extendCouplingIcc_apply])
  rcases lt_trichotomy (u y) a with hlt | heq | hgt
  · have hc_a : clampIcc a b (u y) = a := by
      rw [clampIcc_apply, min_eq_left (hlt.le.trans hab), max_eq_left hlt.le]
    have hRHS : 0 ≤ extendSelfIcc a b f (u y) +
        ∫ y' : I, W y y' * extendCouplingIcc a b G (u y) (u y') := by
      rw [extendSelfIcc_apply, hcoupl (u y), hc_a]; exact ha y v hv_meas hv_mem
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hRHS
  · rw [clampIcc_eq_self ⟨heq.symm.le, heq ▸ hab⟩, sub_self, zero_mul]
  · rcases le_or_gt (u y) b with hle | hgtb
    · rw [clampIcc_eq_self ⟨hgt.le, hle⟩, sub_self, zero_mul]
    · have hc_b : clampIcc a b (u y) = b := by
        rw [clampIcc_apply, min_eq_right hgtb.le, max_eq_right hab]
      have hRHS : extendSelfIcc a b f (u y) +
          ∫ y' : I, W y y' * extendCouplingIcc a b G (u y) (u y') ≤ 0 := by
        rw [extendSelfIcc_apply, hcoupl (u y), hc_b]; exact hb y v hv_meas hv_mem
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hRHS

/-- General Fréchet-Lyapunov inward-pointing positive invariance theorem for all `1 ≤ q ≤ ∞`. -/
theorem isPositivelyInvariantDomain_of_inward_boundary {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (ha : ∀ y : I, ∀ v : I → ℝ, Measurable v → (∀ y', v y' ∈ Icc a b) →
      0 ≤ f a + ∫ y' : I, W y y' * G a (v y'))
    (hb : ∀ y : I, ∀ v : I → ℝ, Measurable v → (∀ y', v y' ∈ Icc a b) →
      f b + ∫ y' : I, W y y' * G b (v y') ≤ 0) :
    IsPositivelyInvariantDomain a b hab f G hf hG W q := by
  let fExt := extendSelfIcc a b f; let GExt := extendCouplingIcc a b G
  let hfExt := isSelfLipschitz_extendSelfIcc hab hf
  let hGExt := isCouplingLipschitz_extendCouplingIcc hab hG
  have hinv2 : ∀ g₂ ∈ invariantDomain (Icc a b) 2, ∀ t ≥ (0 : ℝ),
      graphonSolution fExt GExt hfExt hGExt W 2 g₂ t ∈ invariantDomain (Icc a b) 2 := by
    intro g₂ hg₂ t ht
    let x := graphonSolution fExt GExt hfExt hGExt W 2 g₂
    let Φ : ℝ → ℝ := fun s ↦ excessSq a b (x s)
    have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ
        (2 * ⟪x s - clampLp a b (x s),
          graphonRHSLp fExt GExt hfExt hGExt W 2 (x s)⟫_ℝ) s := fun s ↦ by
      have h := HasFDerivAt.comp_hasDerivAt s (hasFDerivAt_excessSq a b (x s))
        (hasDerivAt_graphonSolution fExt GExt hfExt hGExt W 2 g₂ s)
      simpa only [Function.comp_def, smul_apply, smul_eq_mul, innerSL_apply_apply] using h
    have hΦ_anti : AntitoneOn Φ (Ici (0 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (continuous_iff_continuousAt.mpr fun s ↦ (hΦ_deriv s).continuousAt).continuousOn
        (fun s _ ↦ (hΦ_deriv s).differentiableAt.differentiableWithinAt) fun s _ ↦ ?_
      rw [(hΦ_deriv s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (inner_sub_clampLp_graphonRHSLp_nonpos hab f G hf hG W ha hb (x s))
    have hΦ_zero : Φ 0 = 0 := by
      dsimp only [Φ, x]; rw [graphonSolution_zero, excessSq_eq_zero_iff]
      exact (clampLp_eq_self_of_mem hg₂).symm
    exact mem_invariantDomain_of_eq_clampLp hab ((excessSq_eq_zero_iff a b (x t)).mp
      (le_antisymm ((hΦ_anti (Set.mem_Ici.mpr le_rfl) ht ht).trans_eq hΦ_zero)
        (excessSq_nonneg a b (x t))))
  intro g hg t ht
  let gTop : Lp ℝ ∞ (volume : Measure I) :=
    (memLp_top_of_mem_invariantDomain g hg).toLp (g : I → ℝ)
  have hgTop_eq : lpTopToLp q gTop = g := Lp.ext <| by
    filter_upwards [coeFn_lpTopToLp q gTop,
      (memLp_top_of_mem_invariantDomain g hg).coeFn_toLp] with y hy1 hy2; rw [hy1, hy2]
  have hgTop_mem : gTop ∈ invariantDomain (Icc a b) ∞ := by
    rw [← lpTopToLp_mem_invariantDomain_iff (Icc a b) q, hgTop_eq]; exact hg
  have hxTop_mem : graphonSolution fExt GExt hfExt hGExt W ∞ gTop t ∈
      invariantDomain (Icc a b) ∞ := by
    rw [← lpTopToLp_mem_invariantDomain_iff (Icc a b) 2,
      ← graphonSolution_lpTopToLp fExt GExt hfExt hGExt W 2 gTop t]
    exact hinv2 _ ((lpTopToLp_mem_invariantDomain_iff (Icc a b) 2 gTop).mpr hgTop_mem) t ht
  rw [← hgTop_eq, graphonSolution_lpTopToLp fExt GExt hfExt hGExt W q gTop t,
    lpTopToLp_mem_invariantDomain_iff]
  exact hxTop_mem

/-- Bound-based inward-pointing invariance criterion over `[a, b]`. -/
theorem isPositivelyInvariantDomain_of_inward_bounds {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)] (m M : ℝ)
    (hm : ∀ v ∈ Icc a b, m ≤ G a v)
    (hfa : ∀ y : I, 0 ≤ f a + graphonWeightedDegree W y * m)
    (hM : ∀ v ∈ Icc a b, G b v ≤ M)
    (hfb : ∀ y : I, f b + graphonWeightedDegree W y * M ≤ 0) :
    IsPositivelyInvariantDomain a b hab f G hf hG W q := by
  have hGExt_cont := (isCouplingLipschitz_extendCouplingIcc hab hG).continuous
  have hint_c : ∀ (c : ℝ) (hc : c ∈ Icc a b) (y : I) (v : I → ℝ),
      Measurable v → (∀ y', v y' ∈ Icc a b) →
      Integrable (fun y' : I ↦ W y y' * G c (v y')) volume := fun c hc y v hv hv_mem ↦ by
    have hcont : Continuous fun r : ℝ ↦ extendCouplingIcc a b G c r :=
      hGExt_cont.comp (continuous_const.prodMk continuous_id)
    have hmeas : AEStronglyMeasurable (fun y' : I ↦ W y y' * G c (v y')) volume := by
      have hEq : (fun y' : I ↦ W y y' * G c (v y')) =
          fun y' : I ↦ W y y' * extendCouplingIcc a b G c (v y') := by
        funext y'; rw [extendCouplingIcc_eq_of_mem G hc (hv_mem y')]
      rw [hEq]
      exact (W.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
        (hcont.measurable.comp hv).aestronglyMeasurable
    refine Integrable.of_bound hmeas (|G c c| + LG * |b - a|) (ae_of_all _ fun y' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg y y')]
    have hdiff_le : |v y' - c| ≤ |b - a| := by
      rw [abs_le, abs_of_nonneg (sub_nonneg.mpr hab)]
      exact ⟨by linarith [(hv_mem y').1, hc.2], by linarith [(hv_mem y').2, hc.1]⟩
    have hGbd : |G c (v y')| ≤ |G c c| + LG * |b - a| := by
      calc |G c (v y')| = |(G c (v y') - G c c) + G c c| := by ring_nf
        _ ≤ |G c (v y') - G c c| + |G c c| := abs_add_le _ _
        _ ≤ LG * (|c - c| + |v y' - c|) + |G c c| :=
            add_le_add (hG.abs_sub_le_add hc (hv_mem y') hc hc) le_rfl
        _ = LG * |v y' - c| + |G c c| := by simp
        _ ≤ LG * |b - a| + |G c c| :=
            add_le_add (mul_le_mul_of_nonneg_left hdiff_le hG.nonneg) le_rfl
        _ = |G c c| + LG * |b - a| := add_comm _ _
    exact (mul_le_of_le_one_left (abs_nonneg _) (W.le_one y y')).trans hGbd
  have hint_const : ∀ (c : ℝ) (y : I), Integrable (fun y' : I ↦ W y y' * c) volume :=
    fun c y ↦ (Integrable.of_bound (f := fun y' : I ↦ W y y')
      (W.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
      (ae_of_all _ fun y' ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (W.nonneg y y')]; exact W.le_one y y')).mul_const c
  refine isPositivelyInvariantDomain_of_inward_boundary hab f G hf hG W q ?_ ?_
  · intro y v hv hv_mem
    have hmono := integral_mono (hint_const m y) (hint_c a ⟨le_rfl, hab⟩ y v hv hv_mem)
      fun y' ↦ mul_le_mul_of_nonneg_left (hm (v y') (hv_mem y')) (W.nonneg y y')
    have heq : ∫ y' : I, W y y' * m = graphonWeightedDegree W y * m := by
      rw [integral_mul_const, graphonWeightedDegree_def]
    linarith [hfa y]
  · intro y v hv hv_mem
    have hmono := integral_mono (hint_c b ⟨hab, le_rfl⟩ y v hv hv_mem) (hint_const M y)
      fun y' ↦ mul_le_mul_of_nonneg_left (hM (v y') (hv_mem y')) (W.nonneg y y')
    have heq : ∫ y' : I, W y y' * M = graphonWeightedDegree W y * M := by
      rw [integral_mul_const, graphonWeightedDegree_def]
    linarith [hfb y]

/-- Purely pointwise inward-pointing invariance criterion over `s ∈ [0, 1]` and `v ∈ [a, b]`. -/
theorem isPositivelyInvariantDomain_of_inward_pointwise {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc a b, 0 ≤ f a + s * G a v)
    (hb : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc a b, f b + s * G b v ≤ 0) :
    IsPositivelyInvariantDomain a b hab f G hf hG W q := by
  have hGExt_cont := (isCouplingLipschitz_extendCouplingIcc hab hG).continuous
  have ha_cont : ContinuousOn (G a) (Icc a b) :=
    (hGExt_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.congr fun v hv ↦
      (extendCouplingIcc_eq_of_mem G ⟨le_rfl, hab⟩ hv).symm
  have hb_cont : ContinuousOn (G b) (Icc a b) :=
    (hGExt_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.congr fun v hv ↦
      (extendCouplingIcc_eq_of_mem G ⟨hab, le_rfl⟩ hv).symm
  obtain ⟨v₀, hv₀, hv₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, ⟨le_rfl, hab⟩⟩ ha_cont
  obtain ⟨v₁, hv₁, hv₁_max⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, hab⟩⟩ hb_cont
  exact isPositivelyInvariantDomain_of_inward_bounds hab f G hf hG W q (G a v₀) (G b v₁)
    (fun v hv ↦ hv₀_min hv)
    (fun y ↦ ha _ ⟨graphonWeightedDegree_nonneg W y, graphonWeightedDegree_le_one W y⟩ v₀ hv₀)
    (fun v hv ↦ hv₁_max hv)
    (fun y ↦ hb _ ⟨graphonWeightedDegree_nonneg W y, graphonWeightedDegree_le_one W y⟩ v₁ hv₁)

end InwardInvariance

/-! ### 5. v2 Theorem 1 and Remark 1 -/

section MainTheorems

/-- v2 Theorem 1: existence, invariance, `[0, T]` uniqueness,
$C^1(\mathbb{R}; L^q(I))$ regularity, and continuous dependence on initial data in `S`. -/
theorem theorem_1_exists_unique_invariant_lq {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hinv : IsPositivelyInvariantDomain a b hab f G hf hG W q) {T : ℝ} (hT : 0 < T) :
    (∀ g ∈ invariantDomain (Icc a b) q,
      IsGraphonSolutionOn (Icc a b) f G W q T g (graphonSolutionOn a b hab f G hf hG W q g) ∧
      IsGraphonSolutionOnIci (Icc a b) f G W q g (graphonSolutionOn a b hab f G hf hG W q g)) ∧
    (∀ g ∈ invariantDomain (Icc a b) q, ∀ x : ℝ → Lp ℝ q (volume : Measure I),
      IsGraphonSolutionOn (Icc a b) f G W q T g x →
        Set.EqOn x (graphonSolutionOn a b hab f G hf hG W q g) (Icc 0 T)) ∧
    (∀ g ∈ invariantDomain (Icc a b) q,
      ContDiff ℝ 1 (graphonSolutionOn a b hab f G hf hG W q g)) ∧
    (∀ g ∈ invariantDomain (Icc a b) q, ∀ t ≥ (0 : ℝ),
      graphonSolutionOn a b hab f G hf hG W q g t ∈ invariantDomain (Icc a b) q) ∧
    (∀ g₁ g₂ : Lp ℝ q (volume : Measure I), ∀ t : ℝ,
      dist (graphonSolutionOn a b hab f G hf hG W q g₁ t)
        (graphonSolutionOn a b hab f G hf hG W q g₂ t) ≤
          dist g₁ g₂ * Real.exp ((Lf + 2 * LG) * |t|)) ∧
    Continuous (fun p : ℝ × Lp ℝ q (volume : Measure I) ↦
      graphonSolutionOn a b hab f G hf hG W q p.2 p.1) ∧
    Continuous (fun g : Lp ℝ q (volume : Measure I) ↦
      (⟨graphonSolutionOn a b hab f G hf hG W q g,
        continuous_graphonSolutionOn_apply a b hab f G hf hG W q g⟩ :
          C(ℝ, Lp ℝ q (volume : Measure I)))) :=
  ⟨fun _ hg ↦ ⟨isGraphonSolutionOn_graphonSolutionOn a b hab f G hf hG W q hinv T hg,
      isGraphonSolutionOnIci_graphonSolutionOn a b hab f G hf hG W q hinv hg⟩,
    fun _ _ _ hx ↦ eqOn_graphonSolutionOn_of_isGraphonSolutionOn a b hab f G hf hG W q hT hx,
    fun g _ ↦ contDiff_graphonSolutionOn a b hab f G hf hG W q g,
    fun g hg t ht ↦ hinv g hg t ht,
    fun g₁ g₂ t ↦ dist_graphonSolutionOn_le a b hab f G hf hG W q g₁ g₂ t,
    continuous_graphonSolutionOn a b hab f G hf hG W q,
    continuous_graphonSolutionOn_continuousMap a b hab f G hf hG W q⟩

/-- Conjugate-exponent formulation of v2 Theorem 1 for `p ≥ 2` and
`q = p / (p - 1)`. -/
theorem theorem_1_exists_unique_invariant_conj {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    (W : Graphon I (volume : Measure I)) {p : ℝ} (hp : 2 ≤ p) {T : ℝ} (hT : 0 < T) :
    let q : ℝ≥0∞ := ENNReal.ofReal (p / (p - 1))
    let _ : Fact (1 ≤ q) := fact_one_le_conjExponent (by linarith)
    IsPositivelyInvariantDomain a b hab f G hf hG W q →
      MemLp (Function.uncurry ⇑W) (ENNReal.ofReal p) ((volume : Measure I).prod volume) ∧
        (1 ≤ q) ∧
        (∀ g ∈ invariantDomain (Icc a b) q,
          IsGraphonSolutionOn (Icc a b) f G W q T g
            (graphonSolutionOn a b hab f G hf hG W q g) ∧
          IsGraphonSolutionOnIci (Icc a b) f G W q g
            (graphonSolutionOn a b hab f G hf hG W q g)) ∧
        (∀ g ∈ invariantDomain (Icc a b) q, ∀ x : ℝ → Lp ℝ q (volume : Measure I),
          IsGraphonSolutionOn (Icc a b) f G W q T g x →
            Set.EqOn x (graphonSolutionOn a b hab f G hf hG W q g) (Icc 0 T)) ∧
        (∀ g ∈ invariantDomain (Icc a b) q,
          ContDiff ℝ 1 (graphonSolutionOn a b hab f G hf hG W q g)) ∧
        (∀ g ∈ invariantDomain (Icc a b) q, ∀ t ≥ (0 : ℝ),
          graphonSolutionOn a b hab f G hf hG W q g t ∈ invariantDomain (Icc a b) q) ∧
        (∀ g₁ g₂ : Lp ℝ q (volume : Measure I), ∀ t : ℝ,
          dist (graphonSolutionOn a b hab f G hf hG W q g₁ t)
            (graphonSolutionOn a b hab f G hf hG W q g₂ t) ≤
              dist g₁ g₂ * Real.exp ((Lf + 2 * LG) * |t|)) ∧
        Continuous (fun p : ℝ × Lp ℝ q (volume : Measure I) ↦
          graphonSolutionOn a b hab f G hf hG W q p.2 p.1) := by
  dsimp only
  let q : ℝ≥0∞ := ENNReal.ofReal (p / (p - 1))
  let hq : Fact (1 ≤ q) := fact_one_le_conjExponent (by linarith)
  intro hinv
  have hmain := theorem_1_exists_unique_invariant_lq hab f G hf hG W q hinv hT
  exact ⟨memLp_graphon W (ENNReal.ofReal p), hq.out, hmain.1, hmain.2.1, hmain.2.2.1,
    hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2.1⟩

/-- v2 Remark 1: uniform-in-`(T, W)` $L^\infty(I)$ bound `max |a| |b|`. -/
theorem remark_1_uniform_linfty_bound (a b : ℝ) (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (W : Graphon I (volume : Measure I)) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {T : ℝ} (hT : 0 < T) (g : Lp ℝ q (volume : Measure I))
    (x : ℝ → Lp ℝ q (volume : Measure I))
    (hx : IsGraphonSolutionOn (Icc a b) f G W q T g x) :
    (∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ y : I ∂volume, |(x t : I → ℝ) y| ≤ max |a| |b|) ∧
    (∀ t ∈ Icc (0 : ℝ) T,
      eLpNorm (x t : I → ℝ) ∞ (volume : Measure I) ≤ ENNReal.ofReal (max |a| |b|)) ∧
    (⨆ t : Icc (0 : ℝ) T, (eLpNorm (x t.1 : I → ℝ) ∞ (volume : Measure I)).toReal ≤
      max |a| |b|) := by
  rw [isGraphonSolutionOn_iff] at hx
  have h1 : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ y : I ∂volume, |(x t : I → ℝ) y| ≤ max |a| |b| :=
    fun t ht ↦ by
      filter_upwards [hx.2.1 t ht] with y hy; rw [abs_le]
      exact ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le a) hy.1),
        le_trans hy.2 (le_trans (le_abs_self b) (le_max_right _ _))⟩
  have h2 : ∀ t ∈ Icc (0 : ℝ) T,
      eLpNorm (x t : I → ℝ) ∞ (volume : Measure I) ≤ ENNReal.ofReal (max |a| |b|) := fun t ht ↦ by
    have hb := eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable (x t)) (p := ∞)
      (by simpa only [Real.norm_eq_abs] using h1 t ht)
    simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using hb
  have : Nonempty (Icc (0 : ℝ) T) := ⟨⟨0, ⟨le_rfl, hT.le⟩⟩⟩
  refine ⟨h1, h2, ciSup_le fun t ↦ ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h2 t.1 t.2)).trans_eq
    (ENNReal.toReal_ofReal (le_max_of_le_left (abs_nonneg a)))

/-- Specialized $L^\infty(I)$ norm form of v2 Remark 1. -/
theorem remark_1_uniform_linfty_bound_top (a b : ℝ) (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (W : Graphon I (volume : Measure I)) {T : ℝ} (hT : 0 < T)
    (g : Lp ℝ ∞ (volume : Measure I)) (x : ℝ → Lp ℝ ∞ (volume : Measure I))
    (hx : IsGraphonSolutionOn (Icc a b) f G W ∞ T g x) :
    ⨆ t : Icc (0 : ℝ) T, ‖x t.1‖ ≤ max |a| |b| := by
  have h := (remark_1_uniform_linfty_bound a b f G W ∞ hT g x hx).2.2
  refine le_trans (le_of_eq (congrArg iSup ?_)) h
  funext t; rw [Lp.norm_def]

end MainTheorems

end Papers.arxiv_2503_17268
