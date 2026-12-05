module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Varner, Vivak Patel, "A Novel
   First-order Method with Event-driven Objective Evaluations", arXiv:2503.03526 (v1),
   https://arxiv.org/abs/2503.03526v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Zoutendijk
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Problem Formulation and Smoothness Foundations

Assumptions and local Lipschitz smoothness definitions for unconstrained minimization of a
differentiable objective $F : \mathbb{R}^n \to \mathbb{R}$ with locally Lipschitz gradient,
together with compact-set Lipschitz extraction, the convex-ball descent lemma, and one-dimensional
gluing lemmas for piecewise smooth functions.

## Main declarations

- **Problem assumptions**: `Papers.arxiv_2503_03526.IsLowerBounded`,
  `Papers.arxiv_2503_03526.HasLowerBound`, `Papers.arxiv_2503_03526.IsLocallyLipBall`,
  `Papers.arxiv_2503_03526.isLocallyLipBall_iff_locallyLipschitz`,
  `Papers.arxiv_2503_03526.IsLocallyLipSmooth`.
- **Compactness and descent helpers**:
  `Papers.arxiv_2503_03526.exists_pos_lipschitzOnWith_of_isCompact`,
  `Papers.arxiv_2503_03526.sub_le_inner_add_half_mul_norm_sq_of_locallyLipSmooth`,
  `Papers.arxiv_2503_03526.locallyLipschitz_at_glue_point`,
  `Papers.arxiv_2503_03526.locallyLipschitz_of_local_agree`.

## Source correspondence

Read against `sections/formulation.tex`
(`arXiv:2503.03526v1`):

- `\label{as:lower-bounded}`: `IsLowerBounded`, `HasLowerBound`.
- `\label{def-locally-lip}`: `IsLocallyLipBall`, `isLocallyLipBall_iff_locallyLipschitz`.
- `\label{as:locally-lipschitz-cont}`: `IsLocallyLipSmooth`.

## Formalization Notes

None.
-/

public section

open Filter Set Metric
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology NNReal

namespace Papers.arxiv_2503_03526

/-! ### 1. Problem assumptions and local Lipschitz smoothness -/

section ProblemFormulation

variable {E F : Type*}

/-- Continuity and explicit lower boundedness of an objective function `f : E → ℝ` by `fStar`. -/
def IsLowerBounded [TopologicalSpace E] (f : E → ℝ) (fStar : ℝ) : Prop :=
  Continuous f ∧ ∀ θ : E, fStar ≤ f θ

theorem isLowerBounded_def [TopologicalSpace E] (f : E → ℝ) (fStar : ℝ) :
    IsLowerBounded f fStar = (Continuous f ∧ ∀ θ : E, fStar ≤ f θ) := by
  delta IsLowerBounded; rfl

@[simp, grind =]
theorem isLowerBounded_iff [TopologicalSpace E] {f : E → ℝ} {fStar : ℝ} :
    IsLowerBounded f fStar ↔ Continuous f ∧ ∀ θ : E, fStar ≤ f θ := by
  rw [isLowerBounded_def]

/-- Continuity and existence of a finite lower bound for an objective function `f : E → ℝ`. -/
def HasLowerBound [TopologicalSpace E] (f : E → ℝ) : Prop :=
  Continuous f ∧ BddBelow (Set.range f)

theorem hasLowerBound_def [TopologicalSpace E] (f : E → ℝ) :
    HasLowerBound f = (Continuous f ∧ BddBelow (Set.range f)) := by
  delta HasLowerBound; rfl

@[simp, grind =]
theorem hasLowerBound_iff [TopologicalSpace E] {f : E → ℝ} :
    HasLowerBound f ↔ Continuous f ∧ BddBelow (Set.range f) := by
  rw [hasLowerBound_def]

/-- `HasLowerBound f` holds iff `f` satisfies `IsLowerBounded f fStar` for some `fStar : ℝ`. -/
theorem hasLowerBound_iff_exists_isLowerBounded [TopologicalSpace E] {f : E → ℝ} :
    HasLowerBound f ↔ ∃ fStar : ℝ, IsLowerBounded f fStar := by
  simp [HasLowerBound, IsLowerBounded, BddBelow, lowerBounds, Set.Nonempty]

/-- Forgetting the explicit lower bound `fStar` yields `HasLowerBound f`. -/
theorem IsLowerBounded.hasLowerBound [TopologicalSpace E] {f : E → ℝ} {fStar : ℝ}
    (h : IsLowerBounded f fStar) : HasLowerBound f :=
  hasLowerBound_iff_exists_isLowerBounded.mpr ⟨fStar, h⟩

/-- Open-ball characterization of local Lipschitz continuity for a map `G : E → F` between
normed spaces. -/
def IsLocallyLipBall [NormedAddCommGroup E] [NormedAddCommGroup F] (G : E → F) : Prop :=
  Continuous G ∧ ∀ θ : E, ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ, 0 ≤ L ∧
    ∀ θ₁ ∈ Metric.ball θ r, ∀ θ₂ ∈ Metric.ball θ r, ‖G θ₁ - G θ₂‖ ≤ L * ‖θ₁ - θ₂‖

theorem isLocallyLipBall_def [NormedAddCommGroup E] [NormedAddCommGroup F] (G : E → F) :
    IsLocallyLipBall G = (Continuous G ∧ ∀ θ : E, ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ, 0 ≤ L ∧
      ∀ θ₁ ∈ Metric.ball θ r, ∀ θ₂ ∈ Metric.ball θ r, ‖G θ₁ - G θ₂‖ ≤ L * ‖θ₁ - θ₂‖) := by
  delta IsLocallyLipBall; rfl

@[simp, grind =]
theorem isLocallyLipBall_iff [NormedAddCommGroup E] [NormedAddCommGroup F] {G : E → F} :
    IsLocallyLipBall G ↔ Continuous G ∧ ∀ θ : E, ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ, 0 ≤ L ∧
      ∀ θ₁ ∈ Metric.ball θ r, ∀ θ₂ ∈ Metric.ball θ r, ‖G θ₁ - G θ₂‖ ≤ L * ‖θ₁ - θ₂‖ := by
  rw [isLocallyLipBall_def]

/-- The open-ball local Lipschitz predicate coincides with Mathlib's `LocallyLipschitz`. -/
theorem isLocallyLipBall_iff_locallyLipschitz [NormedAddCommGroup E] [NormedAddCommGroup F]
    (G : E → F) :
    IsLocallyLipBall G ↔ LocallyLipschitz G := by
  rw [isLocallyLipBall_iff]
  constructor
  · rintro ⟨_, hball⟩ θ
    obtain ⟨r, hr, L, hL, hLip⟩ := hball θ
    refine ⟨L.toNNReal, Metric.ball θ r, Metric.ball_mem_nhds θ hr, ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hLip x hx y hy
  · intro hloc
    refine ⟨hloc.continuous, fun θ ↦ ?_⟩
    obtain ⟨K, t, ht, hKt⟩ := hloc θ
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp ht
    refine ⟨r, hr, (K : ℝ), K.coe_nonneg, fun θ₁ h₁ θ₂ h₂ ↦ ?_⟩
    have hdist := hKt.dist_le_mul θ₁ (hrsub h₁) θ₂ (hrsub h₂)
    simpa [dist_eq_norm] using hdist

/-- Differentiability of `f : E → ℝ` with locally Lipschitz gradient `∇ f`. -/
def IsLocallyLipSmooth [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) : Prop :=
  Differentiable ℝ f ∧ LocallyLipschitz (∇ f)

theorem isLocallyLipSmooth_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) :
    IsLocallyLipSmooth f = (Differentiable ℝ f ∧ LocallyLipschitz (∇ f)) := by
  delta IsLocallyLipSmooth; rfl

@[simp, grind =]
theorem isLocallyLipSmooth_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} :
    IsLocallyLipSmooth f ↔ Differentiable ℝ f ∧ LocallyLipschitz (∇ f) := by
  rw [isLocallyLipSmooth_def]

/-- Every `IsLocallyLipSmooth` function is Fréchet differentiable over `ℝ`. -/
theorem IsLocallyLipSmooth.differentiable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : IsLocallyLipSmooth f) : Differentiable ℝ f :=
  (isLocallyLipSmooth_iff.mp hf).1

/-- Every `IsLocallyLipSmooth` function is continuous. -/
theorem IsLocallyLipSmooth.continuous [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : IsLocallyLipSmooth f) : Continuous f :=
  hf.differentiable.continuous

/-- Every `IsLocallyLipSmooth` function has locally Lipschitz gradient `∇ f`. -/
theorem IsLocallyLipSmooth.locallyLipschitz_gradient [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : IsLocallyLipSmooth f) :
    LocallyLipschitz (∇ f) :=
  (isLocallyLipSmooth_iff.mp hf).2

/-- Every `IsLocallyLipSmooth` function has continuous gradient `∇ f`. -/
theorem IsLocallyLipSmooth.continuous_gradient [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : IsLocallyLipSmooth f) :
    Continuous (∇ f) :=
  hf.locallyLipschitz_gradient.continuous

end ProblemFormulation

/-! ### 2. Compact Lipschitz constants and convex-set descent lemma -/

section CompactLipschitz

/-- Any locally Lipschitz map admits a strictly positive Lipschitz constant on any compact set. -/
theorem exists_pos_lipschitzOnWith_of_isCompact {H₁ H₂ : Type*}
    [PseudoMetricSpace H₁] [PseudoMetricSpace H₂] {g : H₁ → H₂} {K : Set H₁}
    (hg : LocallyLipschitz g) (hK : IsCompact K) :
    ∃ L : ℝ≥0, 0 < (L : ℝ) ∧ LipschitzOnWith L g K := by
  obtain ⟨L, hL⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  exact ⟨max L 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hL.weaken (le_max_left _ _)⟩

/-- Quadratic descent upper bound along any convex set `C` on which `∇ f` is `L`-Lipschitz. -/
theorem sub_le_inner_add_half_mul_norm_sq_of_locallyLipSmooth {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {C : Set E} {L : ℝ} (hf : IsLocallyLipSmooth f)
    (hC : Convex ℝ C) (hL : 0 ≤ L) (hlip : LipschitzOnWith L.toNNReal (∇ f) C)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    f y - f x ≤ ⟪∇ f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 := by
  refine Optimization.sub_le_inner_add_half_mul_norm_sq_of_lipschitzOn hC
    (fun z _ ↦ hf.differentiable z) ?_ hx hy
  intro u hu v hv
  have hd := hlip.dist_le_mul u hu v hv
  simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hd

end CompactLipschitz

/-! ### 3. One-dimensional local Lipschitz gluing helpers -/

section OneDimGluing

/-- If a real function `g : ℝ → ℝ` agrees with locally Lipschitz functions `g₁` on `(x - r, x]`
and `g₂` on `[x, x + r)` for some `r > 0`, then `g` is Lipschitz on a neighborhood of `x`. -/
theorem locallyLipschitz_at_glue_point {g g₁ g₂ : ℝ → ℝ} {x r : ℝ} (hr : 0 < r)
    (hg₁ : ∀ y ∈ Set.Ioc (x - r) x, g y = g₁ y)
    (hg₂ : ∀ y ∈ Set.Ico x (x + r), g y = g₂ y)
    (hloc₁ : ∃ K₁ : ℝ≥0, ∃ t₁ ∈ 𝓝 x, LipschitzOnWith K₁ g₁ t₁)
    (hloc₂ : ∃ K₂ : ℝ≥0, ∃ t₂ ∈ 𝓝 x, LipschitzOnWith K₂ g₂ t₂) :
    ∃ K : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith K g t := by
  obtain ⟨K₁, t₁, ht₁, hLip₁⟩ := hloc₁
  obtain ⟨K₂, t₂, ht₂, hLip₂⟩ := hloc₂
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.mem_nhds_iff.mp ht₁
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.mem_nhds_iff.mp ht₂
  set ρ : ℝ := min r (min r₁ r₂)
  have hρ : 0 < ρ := lt_min hr (lt_min hr₁ hr₂)
  refine ⟨max K₁ K₂, Metric.ball x ρ, Metric.ball_mem_nhds x hρ, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro a ha b hb
  have ha_abs : |a - x| < ρ := by simpa [Real.dist_eq] using ha
  have hb_abs : |b - x| < ρ := by simpa [Real.dist_eq] using hb
  have ha_ball₁ : a ∈ Metric.ball x r₁ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact ha_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hb_ball₁ : b ∈ Metric.ball x r₁ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hb_abs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ha_ball₂ : a ∈ Metric.ball x r₂ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact ha_abs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hb_ball₂ : b ∈ Metric.ball x r₂ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact hb_abs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hle_left : ∀ u ∈ Metric.ball x ρ, u ≤ x → g u = g₁ u := fun u hu hux ↦ by
    have hlt : |u - x| < ρ := by simpa [Real.dist_eq] using hu
    have hlo : x - r < u := by linarith [(abs_lt.mp hlt).1, min_le_left r (min r₁ r₂)]
    exact hg₁ u ⟨hlo, hux⟩
  have hle_right : ∀ u ∈ Metric.ball x ρ, x ≤ u → g u = g₂ u := fun u hu hxu ↦ by
    have hlt : |u - x| < ρ := by simpa [Real.dist_eq] using hu
    have hhi : u < x + r := by linarith [(abs_lt.mp hlt).2, min_le_left r (min r₁ r₂)]
    exact hg₂ u ⟨hxu, hhi⟩
  have hx_mem_ball₁ : x ∈ Metric.ball x r₁ := Metric.mem_ball_self hr₁
  have hx_mem_ball₂ : x ∈ Metric.ball x r₂ := Metric.mem_ball_self hr₂
  have hL₁ : ∀ u ∈ Metric.ball x r₁, ∀ v ∈ Metric.ball x r₁,
      dist (g₁ u) (g₁ v) ≤ (max K₁ K₂ : ℝ≥0) * dist u v := fun u hu v hv ↦
    (hLip₁.dist_le_mul u (hsub₁ hu) v (hsub₁ hv)).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg)
  have hL₂ : ∀ u ∈ Metric.ball x r₂, ∀ v ∈ Metric.ball x r₂,
      dist (g₂ u) (g₂ v) ≤ (max K₁ K₂ : ℝ≥0) * dist u v := fun u hu v hv ↦
    (hLip₂.dist_le_mul u (hsub₂ hu) v (hsub₂ hv)).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg)
  rcases le_total a x with hax | hxa <;> rcases le_total b x with hbx | hxb
  · rw [hle_left a ha hax, hle_left b hb hbx]
    exact hL₁ a ha_ball₁ b hb_ball₁
  · have hgx₁ : g x = g₁ x := hg₁ x ⟨sub_lt_self x hr, le_rfl⟩
    have hgx₂ : g x = g₂ x := hg₂ x ⟨le_rfl, lt_add_of_pos_right x hr⟩
    have hax_d := hL₁ a ha_ball₁ x hx_mem_ball₁
    have hxb_d := hL₂ x hx_mem_ball₂ b hb_ball₂
    rw [← hgx₁, ← hle_left a ha hax] at hax_d
    rw [← hgx₂, ← hle_right b hb hxb] at hxb_d
    have hdist_eq : dist a x + dist x b = dist a b := by
      simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hax),
        abs_of_nonpos (sub_nonpos.mpr hxb)]
      rw [abs_of_nonpos (sub_nonpos.mpr (hax.trans hxb))]
      ring
    calc
      dist (g a) (g b) ≤ dist (g a) (g x) + dist (g x) (g b) := dist_triangle _ _ _
      _ ≤ (max K₁ K₂ : ℝ≥0) * dist a x + (max K₁ K₂ : ℝ≥0) * dist x b := add_le_add hax_d hxb_d
      _ = (max K₁ K₂ : ℝ≥0) * dist a b := by rw [← mul_add, hdist_eq]
  · have hgx₁ : g x = g₁ x := hg₁ x ⟨sub_lt_self x hr, le_rfl⟩
    have hgx₂ : g x = g₂ x := hg₂ x ⟨le_rfl, lt_add_of_pos_right x hr⟩
    have hax_d := hL₂ a ha_ball₂ x hx_mem_ball₂
    have hxb_d := hL₁ x hx_mem_ball₁ b hb_ball₁
    rw [← hgx₂, ← hle_right a ha hxa] at hax_d
    rw [← hgx₁, ← hle_left b hb hbx] at hxb_d
    have hdist_eq : dist a x + dist x b = dist a b := by
      simp only [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxa),
        abs_of_nonneg (sub_nonneg.mpr hbx)]
      rw [abs_of_nonneg (sub_nonneg.mpr (hbx.trans hxa))]
      ring
    calc
      dist (g a) (g b) ≤ dist (g a) (g x) + dist (g x) (g b) := dist_triangle _ _ _
      _ ≤ (max K₁ K₂ : ℝ≥0) * dist a x + (max K₁ K₂ : ℝ≥0) * dist x b := add_le_add hax_d hxb_d
      _ = (max K₁ K₂ : ℝ≥0) * dist a b := by rw [← mul_add, hdist_eq]
  · rw [hle_right a ha hxa, hle_right b hb hxb]
    exact hL₂ a ha_ball₂ b hb_ball₂

/-- A function that agrees on a neighborhood of every point with a locally Lipschitz function is
itself locally Lipschitz. -/
theorem locallyLipschitz_of_local_agree {X Y : Type*}
    [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {g : X → Y}
    (h : ∀ x : X, ∃ hloc : X → Y, LocallyLipschitz hloc ∧ g =ᶠ[𝓝 x] hloc) :
    LocallyLipschitz g := by
  intro x
  obtain ⟨hloc, hloc_lip, heq⟩ := h x
  obtain ⟨K, t, ht, hKt⟩ := hloc_lip x
  refine ⟨K, t ∩ {y | g y = hloc y}, Filter.inter_mem ht heq, ?_⟩
  intro u hu v hv
  rw [show g u = hloc u from hu.2, show g v = hloc v from hv.2]
  exact hKt hu.1 hv.1

end OneDimGluing

end Papers.arxiv_2503_03526
