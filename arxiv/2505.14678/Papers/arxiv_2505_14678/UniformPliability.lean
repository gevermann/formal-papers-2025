module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gareth Speight, Scott Zimmerman,
   "Directional Pliability, Whitney Extension, and Lusin Approximation for Curves in Carnot
   Groups", arXiv:2505.14678v1, https://arxiv.org/abs/2505.14678. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14678.Pliability

import PaperLib.Geometry.SubRiemannian.HorizontalODE
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Endpoint-Jet Interpolation, Uniform Pliability, and Coordinate Whitney Estimates

This module formalizes the uniform pliability and coordinate difference-quotient estimates of
Gareth Speight and Scott Zimmerman, *Directional Pliability, Whitney Extension, and Lusin
Approximation for Curves in Carnot Groups* (`arXiv:2505.14678v1`), under standard Lean axioms:

1. Arbitrary endpoint-jet interpolation by $C^1_H$ curves (`exists_c1Horizontal_from_to`) via
   horizontal group generation (`CarnotGroup.horizontalClosure_eq_top`) and smooth scalar-profile
   rays.
2. Uniform pliability radius on compact subsets of pliable horizontal directions
   (`uniform_pliable_on_compact`) via rescaled horizontal ODE trajectories
   (`CarnotGroup.exists_curve_of_continuous_control`) and compactness.
3. Euclidean (`L²`) coordinate representation (`eucCoords`, `eucLeftTransDiff`) and comparison
   between Carnot and Euclidean Whitney difference quotients on compact sets
   (`euclidean_quotient_lt_of_carnot_quotient_lt`, `IsModulusOfContinuity`,
   `exists_modulus_euclidean_whitney_of_carnot_whitney`,
   `exists_modulus_euclidean_whitney_abs`).

## Main declarations

- `Papers.«arxiv-2505.14678».exists_c1Horizontal_from_to`: arbitrary endpoint-jet interpolation in
  $C^1_H([a, b], G)$ on any Carnot group `G`.
- `Papers.«arxiv-2505.14678».uniform_pliable_on_compact`: uniform pliability parameter on compact
  subsets of pliable horizontal vectors.
- `Papers.«arxiv-2505.14678».eucCoords`, `Papers.«arxiv-2505.14678».eucLeftTransDiff`: Euclidean
  `L²` coordinate map and left-translated horizontal differential on `ℝ^(dim G)`.
- `Papers.«arxiv-2505.14678».euclidean_quotient_lt_of_carnot_quotient_lt`: Euclidean coordinate
  difference-quotient bound at the identity from the Carnot difference-quotient bound.
- `Papers.«arxiv-2505.14678».IsModulusOfContinuity`,
  `Papers.«arxiv-2505.14678».exists_modulus_euclidean_whitney_of_carnot_whitney`,
  `Papers.«arxiv-2505.14678».exists_modulus_euclidean_whitney_abs`: modulus of continuity
  controlling Euclidean Whitney remainders from Carnot Whitney remainders on compact sets.

## Source correspondence

- `main.tex`, Section 3 (lines 480--884):
  - Endpoint-jet interpolation (`exists_c1Horizontal_from_to`, used at line 950).
  - `\label{p-unifpliable}`: `uniform_pliable_on_compact`.
  - `\label{l-toostrong}`: `eucCoords`, `euclidean_quotient_lt_of_carnot_quotient_lt`.
  - `\label{l-toostrong2}`: `eucLeftTransDiff`, `IsModulusOfContinuity`,
    `exists_modulus_euclidean_whitney_of_carnot_whitney`,
    `exists_modulus_euclidean_whitney_abs`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_14678

/-! ### Endpoint-Jet Interpolation in $C^1_H([a, b], G)$ -/

section EndpointInterpolation

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- Restricting a globally Pansu-differentiable curve `(γ, u)` on `ℝ` to `C1HorizontalCurve G a b`.
-/
private noncomputable def c1CurveOfGlobal (a b : ℝ) {γ : ℝ → G}
    {u : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))}
    (hu : Continuous u)
    (hpansu : ∀ t : ℝ, HasCurvePansuDerivWithinAt γ (u t) Set.univ t) :
    C1HorizontalCurve G a b where
  toContinuousMap := ⟨fun t ↦ γ t.1, by
    have hdiff : Differentiable ℝ (HomogeneousGroup.coords ∘ γ) := fun s ↦ by
      have hd := (hpansu s).hasDerivWithinAt_coords
      rw [hasDerivWithinAt_univ] at hd
      exact hd.differentiableAt
    have hγ_cont : Continuous γ := by
      have heq : γ = HomogeneousGroup.coords.symm ∘ (HomogeneousGroup.coords ∘ γ) := by
        ext s; simp
      rw [heq]
      exact HomogeneousGroup.coords.symm.continuous.comp hdiff.continuous
    exact hγ_cont.comp continuous_subtype_val⟩
  deriv := ⟨fun t ↦ u t.1, hu.comp continuous_subtype_val⟩
  hasPansuDeriv' _ t := by
    have h0 := hpansu t.1
    rw [hasCurvePansuDerivWithinAt_def] at h0 ⊢
    refine (h0.mono_left (nhdsWithin_mono _
      (sdiff_subset_sdiff (subset_univ (Icc a b)) le_rfl))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s ⟨hs, _⟩
    dsimp only [ContinuousMap.coe_mk]
    have hcs : max a (min b s) = s := by rw [min_eq_right hs.2, max_eq_right hs.1]
    have hct : max a (min b t.1) = t.1 := by rw [min_eq_right t.2.2, max_eq_right t.2.1]
    rw [hcs, hct]

private theorem c1CurveOfGlobal_toContinuousMap (a b : ℝ) {γ : ℝ → G}
    {u : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))}
    (hu : Continuous u)
    (hpansu : ∀ t : ℝ, HasCurvePansuDerivWithinAt γ (u t) Set.univ t)
    (t : Icc a b) :
    (c1CurveOfGlobal a b hu hpansu).toContinuousMap t = γ t.1 := rfl

private theorem c1CurveOfGlobal_deriv (a b : ℝ) {γ : ℝ → G}
    {u : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))}
    (hu : Continuous u)
    (hpansu : ∀ t : ℝ, HasCurvePansuDerivWithinAt γ (u t) Set.univ t)
    (t : Icc a b) :
    (c1CurveOfGlobal a b hu hpansu).deriv t = u t.1 := rfl

/-- Concatenation of two $C^1_H$ curves `γ₁` on `[a, b]` and `γ₂` on `[b, c]` with matching jet at
`b`. -/
private noncomputable def concatC1Curve {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (γ₁ : C1HorizontalCurve G a b) (γ₂ : C1HorizontalCurve G b c)
    (hpos : γ₁.toContinuousMap ⟨b, ⟨hab.le, le_rfl⟩⟩ = γ₂.toContinuousMap ⟨b, ⟨le_rfl, hbc.le⟩⟩)
    (hvel : γ₁.deriv ⟨b, ⟨hab.le, le_rfl⟩⟩ = γ₂.deriv ⟨b, ⟨le_rfl, hbc.le⟩⟩) :
    C1HorizontalCurve G a c :=
  let cl₁ : ℝ → Icc a b := fun s ↦
    ⟨max a (min b s), ⟨le_max_left a _, max_le hab.le (min_le_left b s)⟩⟩
  let cl₂ : ℝ → Icc b c := fun s ↦
    ⟨max b (min c s), ⟨le_max_left b _, max_le hbc.le (min_le_left c s)⟩⟩
  have hcl₁_cont : Continuous cl₁ :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hcl₂_cont : Continuous cl₂ :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  let g : ℝ → G := fun s ↦
    if s ≤ b then γ₁.toContinuousMap (cl₁ s) else γ₂.toContinuousMap (cl₂ s)
  let v : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) := fun s ↦
    if s ≤ b then γ₁.deriv (cl₁ s) else γ₂.deriv (cl₂ s)
  have hcl₁_b : cl₁ b = ⟨b, ⟨hab.le, le_rfl⟩⟩ := by
    ext; dsimp [cl₁]; rw [min_self, max_eq_right hab.le]
  have hcl₂_b : cl₂ b = ⟨b, ⟨le_rfl, hbc.le⟩⟩ := by
    ext; dsimp [cl₂]; rw [min_eq_right hbc.le, max_self]
  have hg_cont : Continuous g :=
    Continuous.if_le (γ₁.toContinuousMap.continuous.comp hcl₁_cont)
      (γ₂.toContinuousMap.continuous.comp hcl₂_cont) continuous_id continuous_const
      (fun s hs ↦ by subst hs; rw [hcl₁_b, hcl₂_b]; exact hpos)
  have hv_cont : Continuous v :=
    Continuous.if_le (γ₁.deriv.continuous.comp hcl₁_cont)
      (γ₂.deriv.continuous.comp hcl₂_cont) continuous_id continuous_const
      (fun s hs ↦ by subst hs; rw [hcl₁_b, hcl₂_b]; exact hvel)
  { toContinuousMap := ⟨fun t ↦ g t.1, hg_cont.comp continuous_subtype_val⟩
    deriv := ⟨fun t ↦ v t.1, hv_cont.comp continuous_subtype_val⟩
    hasPansuDeriv' := fun _ t ↦ by
      have hg_on₁ : ∀ {s : ℝ}, s ≤ b → g s = γ₁.toContinuousMap (cl₁ s) :=
        fun hs ↦ ite_eq_left_iff.mpr fun h ↦ (h hs).elim
      have hg_on₂ : ∀ {s : ℝ}, b ≤ s → g s = γ₂.toContinuousMap (cl₂ s) :=
        fun {s} hs ↦ by
          rcases hs.eq_or_lt with rfl | hgt
          · dsimp [g]; rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, hcl₁_b, hcl₂_b, hpos]
          · exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hgt h).elim
      have hclamp_eq : ∀ {s : ℝ}, s ∈ Icc a c → g (max a (min c s)) = g s := fun {s} hs ↦ by
        rw [min_eq_right hs.2, max_eq_right hs.1]
      rcases lt_trichotomy t.1 b with hlt | heq | hgt
      · have hp₁ := γ₁.hasPansuDeriv' hab ⟨t.1, ⟨t.2.1, hlt.le⟩⟩
        rw [hasCurvePansuDerivWithinAt_def] at hp₁ ⊢
        have hnhds : 𝓝[Icc a c \ {t.1}] t.1 ≤ 𝓝[Icc a b \ {t.1}] t.1 := by
          rw [nhdsWithin_le_iff]
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s ⟨hs, hne⟩ hslt
          exact ⟨⟨hs.1, hslt.le⟩, hne⟩
        have hvt : v t.1 = γ₁.deriv ⟨t.1, ⟨t.2.1, hlt.le⟩⟩ := by
          dsimp [v]; rw [ite_eq_left_iff.mpr fun h ↦ (h hlt.le).elim]
          congr 1; ext; dsimp [cl₁]; rw [min_eq_right hlt.le, max_eq_right t.2.1]
        refine (hp₁.mono_left hnhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s ⟨hs, _⟩ hslt
        dsimp only [ContinuousMap.coe_mk]
        rw [hclamp_eq hs, hclamp_eq t.2, hg_on₁ hslt.le, hg_on₁ hlt.le, hvt]
      · have hp₁ := γ₁.hasPansuDeriv' hab ⟨b, ⟨hab.le, le_rfl⟩⟩
        have hp₂ := γ₂.hasPansuDeriv' hbc ⟨b, ⟨le_rfl, hbc.le⟩⟩
        rw [hasCurvePansuDerivWithinAt_def] at hp₁ hp₂ ⊢
        have hunion : Icc a c \ {t.1} = (Icc a b \ {b}) ∪ (Icc b c \ {b}) := by
          rw [heq]; ext s; simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_union]
          exact ⟨fun ⟨⟨has, hsc⟩, hne⟩ ↦
              (le_or_gt s b).elim (fun hsb ↦ Or.inl ⟨⟨has, hsb⟩, hne⟩)
                (fun hbs ↦ Or.inr ⟨⟨hbs.le, hsc⟩, hne⟩),
            fun h ↦ h.elim (fun ⟨⟨has, hsb⟩, hne⟩ ↦ ⟨⟨has, hsb.trans hbc.le⟩, hne⟩)
              (fun ⟨⟨hbs, hsc⟩, hne⟩ ↦ ⟨⟨hab.le.trans hbs, hsc⟩, hne⟩)⟩
        rw [hunion, heq, nhdsWithin_union, tendsto_sup]
        have hvb₁ : v b = γ₁.deriv ⟨b, ⟨hab.le, le_rfl⟩⟩ := by
          dsimp [v]; rw [ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim, hcl₁_b]
        have hvb₂ : v b = γ₂.deriv ⟨b, ⟨le_rfl, hbc.le⟩⟩ := hvb₁.trans hvel
        have htb : t = ⟨b, ⟨hab.le, hbc.le⟩⟩ := by ext; exact heq
        constructor
        · refine hp₁.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s ⟨hs, _⟩
          dsimp only [ContinuousMap.coe_mk]
          rw [htb]
          dsimp only
          rw [hclamp_eq ⟨hs.1, hs.2.trans hbc.le⟩, hclamp_eq ⟨hab.le, hbc.le⟩,
            hg_on₁ hs.2, hg_on₁ le_rfl, hvb₁]
        · refine hp₂.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s ⟨hs, _⟩
          dsimp only [ContinuousMap.coe_mk]
          rw [htb]
          dsimp only
          rw [hclamp_eq ⟨hab.le.trans hs.1, hs.2⟩, hclamp_eq ⟨hab.le, hbc.le⟩,
            hg_on₂ hs.1, hg_on₂ le_rfl, hvb₂]
      · have hp₂ := γ₂.hasPansuDeriv' hbc ⟨t.1, ⟨hgt.le, t.2.2⟩⟩
        rw [hasCurvePansuDerivWithinAt_def] at hp₂ ⊢
        have hnhds : 𝓝[Icc a c \ {t.1}] t.1 ≤ 𝓝[Icc b c \ {t.1}] t.1 := by
          rw [nhdsWithin_le_iff]
          filter_upwards [self_mem_nhdsWithin,
            nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s ⟨hs, hne⟩ hsgt
          exact ⟨⟨hsgt.le, hs.2⟩, hne⟩
        have hvt : v t.1 = γ₂.deriv ⟨t.1, ⟨hgt.le, t.2.2⟩⟩ := by
          dsimp [v]; rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hgt h).elim]
          congr 1; ext; dsimp [cl₂]; rw [min_eq_right t.2.2, max_eq_right hgt.le]
        refine (hp₂.mono_left hnhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s ⟨hs, _⟩ hsgt
        dsimp only [ContinuousMap.coe_mk]
        rw [hclamp_eq hs, hclamp_eq t.2, hg_on₂ hsgt.le, hg_on₂ hgt.le, hvt] }

private theorem concatC1Curve_toContinuousMap_left {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (γ₁ : C1HorizontalCurve G a b) (γ₂ : C1HorizontalCurve G b c)
    (hpos : γ₁.toContinuousMap ⟨b, ⟨hab.le, le_rfl⟩⟩ = γ₂.toContinuousMap ⟨b, ⟨le_rfl, hbc.le⟩⟩)
    (hvel : γ₁.deriv ⟨b, ⟨hab.le, le_rfl⟩⟩ = γ₂.deriv ⟨b, ⟨le_rfl, hbc.le⟩⟩)
    (t : Icc a c) (ht : t.1 ≤ b) :
    (concatC1Curve hab hbc γ₁ γ₂ hpos hvel).toContinuousMap t =
      γ₁.toContinuousMap ⟨t.1, ⟨t.2.1, ht⟩⟩ := by
  dsimp [concatC1Curve]
  rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
  congr 1; ext; dsimp; rw [min_eq_right ht, max_eq_right t.2.1]

private theorem concatC1Curve_toContinuousMap_right {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (γ₁ : C1HorizontalCurve G a b) (γ₂ : C1HorizontalCurve G b c)
    (hpos : γ₁.toContinuousMap ⟨b, ⟨hab.le, le_rfl⟩⟩ = γ₂.toContinuousMap ⟨b, ⟨le_rfl, hbc.le⟩⟩)
    (hvel : γ₁.deriv ⟨b, ⟨hab.le, le_rfl⟩⟩ = γ₂.deriv ⟨b, ⟨le_rfl, hbc.le⟩⟩)
    (t : Icc a c) (ht : b < t.1) :
    (concatC1Curve hab hbc γ₁ γ₂ hpos hvel).toContinuousMap t =
      γ₂.toContinuousMap ⟨t.1, ⟨ht.le, t.2.2⟩⟩ := by
  dsimp [concatC1Curve]
  rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht h).elim]
  congr 1; ext; dsimp; rw [min_eq_right t.2.2, max_eq_right ht.le]

private theorem concatC1Curve_deriv_left {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (γ₁ : C1HorizontalCurve G a b) (γ₂ : C1HorizontalCurve G b c)
    (hpos : γ₁.toContinuousMap ⟨b, ⟨hab.le, le_rfl⟩⟩ = γ₂.toContinuousMap ⟨b, ⟨le_rfl, hbc.le⟩⟩)
    (hvel : γ₁.deriv ⟨b, ⟨hab.le, le_rfl⟩⟩ = γ₂.deriv ⟨b, ⟨le_rfl, hbc.le⟩⟩)
    (t : Icc a c) (ht : t.1 ≤ b) :
    (concatC1Curve hab hbc γ₁ γ₂ hpos hvel).deriv t = γ₁.deriv ⟨t.1, ⟨t.2.1, ht⟩⟩ := by
  dsimp [concatC1Curve]
  rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
  congr 1; ext; dsimp; rw [min_eq_right ht, max_eq_right t.2.1]

private theorem concatC1Curve_deriv_right {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (γ₁ : C1HorizontalCurve G a b) (γ₂ : C1HorizontalCurve G b c)
    (hpos : γ₁.toContinuousMap ⟨b, ⟨hab.le, le_rfl⟩⟩ = γ₂.toContinuousMap ⟨b, ⟨le_rfl, hbc.le⟩⟩)
    (hvel : γ₁.deriv ⟨b, ⟨hab.le, le_rfl⟩⟩ = γ₂.deriv ⟨b, ⟨le_rfl, hbc.le⟩⟩)
    (t : Icc a c) (ht : b < t.1) :
    (concatC1Curve hab hbc γ₁ γ₂ hpos hvel).deriv t = γ₂.deriv ⟨t.1, ⟨ht.le, t.2.2⟩⟩ := by
  dsimp [concatC1Curve]
  rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr ht h).elim]
  congr 1; ext; dsimp; rw [min_eq_right t.2.2, max_eq_right ht.le]

private theorem isCurveFromTo_concatC1Curve {a b c : ℝ} (hab : a < b) (hbc : b < c)
    {γ₁ : C1HorizontalCurve G a b} {γ₂ : C1HorizontalCurve G b c}
    {x y z : G} {X Y Z : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))}
    (h₁ : IsCurveFromTo hab.le γ₁ x X y Y) (h₂ : IsCurveFromTo hbc.le γ₂ y Y z Z)
    (hpos : γ₁.toContinuousMap ⟨b, ⟨hab.le, le_rfl⟩⟩ = γ₂.toContinuousMap ⟨b, ⟨le_rfl, hbc.le⟩⟩)
    (hvel : γ₁.deriv ⟨b, ⟨hab.le, le_rfl⟩⟩ = γ₂.deriv ⟨b, ⟨le_rfl, hbc.le⟩⟩) :
    IsCurveFromTo (hab.trans hbc).le (concatC1Curve hab hbc γ₁ γ₂ hpos hvel) x X z Z := by
  rw [isCurveFromTo_def] at h₁ h₂ ⊢
  rw [C1HorizontalCurve.jetAt_apply, C1HorizontalCurve.jetAt_apply] at h₁ h₂ ⊢
  constructor
  · rw [concatC1Curve_toContinuousMap_left hab hbc γ₁ γ₂ hpos hvel _ hab.le,
      concatC1Curve_deriv_left hab hbc γ₁ γ₂ hpos hvel _ hab.le]
    exact h₁.1
  · rw [concatC1Curve_toContinuousMap_right hab hbc γ₁ γ₂ hpos hvel _ hbc,
      concatC1Curve_deriv_right hab hbc γ₁ γ₂ hpos hvel _ hbc]
    exact h₂.2

/-- Pure affine time reparametrization `t ↦ γ((t - a) / (b - a))` on `[a, b]` (`a < b`), scaling
velocity by `(b - a)⁻¹` while preserving positions without group dilation. -/
private noncomputable def timeReparam {a b : ℝ} (hab : a < b) (γ : C1HorizontalCurve G 0 1) :
    C1HorizontalCurve G a b :=
  let φ : Icc a b → Icc (0 : ℝ) 1 := fun t ↦
    ⟨(t.1 - a) / (b - a),
      ⟨div_nonneg (sub_nonneg.mpr t.2.1) (sub_pos.mpr hab).le,
       (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right t.2.2 a)⟩⟩
  have hφ_cont : Continuous φ :=
    Continuous.subtype_mk ((continuous_subtype_val.sub continuous_const).div_const _) _
  { toContinuousMap := ⟨fun t ↦ γ.toContinuousMap (φ t), γ.toContinuousMap.continuous.comp hφ_cont⟩
    deriv := ⟨fun t ↦ (b - a)⁻¹ • γ.deriv (φ t),
      (γ.deriv.continuous.comp hφ_cont).const_smul (b - a)⁻¹⟩
    hasPansuDeriv' _ t := by
      have hlen : 0 < b - a := sub_pos.mpr hab
      have hpd := (γ.hasPansuDeriv' zero_lt_one (φ t))
      rw [hasCurvePansuDerivWithinAt_def] at hpd ⊢
      let α : ℝ → ℝ := fun s ↦ (s - a) / (b - a)
      have hα_cont : ContinuousWithinAt α (Icc a b) t.1 :=
        ((continuous_id.sub continuous_const).div_const _).continuousWithinAt
      have hα_maps : MapsTo α (Icc a b \ {t.1}) (Icc (0 : ℝ) 1 \ {(φ t).1}) := by
        rintro s ⟨hs, hne⟩
        refine ⟨⟨div_nonneg (sub_nonneg.mpr hs.1) hlen.le,
          (div_le_one hlen).mpr (sub_le_sub_right hs.2 a)⟩, ?_⟩
        intro heq
        rw [mem_singleton_iff] at heq hne
        dsimp [α, φ] at heq
        exact hne (by linarith [(div_left_inj₀ hlen.ne').mp heq])
      have hα_tend : Tendsto α (𝓝[Icc a b \ {t.1}] t.1) (𝓝[Icc (0 : ℝ) 1 \ {(φ t).1}] (φ t).1) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within α (hα_cont.mono sdiff_subset)
          (by filter_upwards [self_mem_nhdsWithin] with s hs using hα_maps hs)
      have hmul := (hpd.comp hα_tend).const_mul (b - a)⁻¹
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hcs : (⟨max a (min b s),
          ⟨le_max_left a _, max_le hab.le (min_le_left b s)⟩⟩ : Icc a b) = ⟨s, hs.1⟩ := by
        ext; dsimp; rw [min_eq_right hs.1.2, max_eq_right hs.1.1]
      have hct : (⟨max a (min b t.1),
          ⟨le_max_left a _, max_le hab.le (min_le_left b t.1)⟩⟩ : Icc a b) = t := by
        ext; dsimp; rw [min_eq_right t.2.2, max_eq_right t.2.1]
      have hcα : (⟨max 0 (min 1 (α s)),
          ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 (α s))⟩⟩ : Icc (0 : ℝ) 1) =
          φ ⟨s, hs.1⟩ := by
        have hαs := (hα_maps hs).1
        ext; dsimp; rw [min_eq_right hαs.2, max_eq_right hαs.1]
      have hcφt : (⟨max 0 (min 1 (φ t).1),
          ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 (φ t).1)⟩⟩ : Icc (0 : ℝ) 1) =
          φ t := by
        ext; dsimp; rw [min_eq_right (φ t).2.2, max_eq_right (φ t).2.1]
      dsimp only [Function.comp_apply, ContinuousMap.coe_mk]
      rw [hcs, hct, hcα, hcφt]
      have hdα : α s - (φ t).1 = (s - t.1) / (b - a) := by dsimp [α, φ]; ring
      have hsm : (s - t.1) • ((b - a)⁻¹ • γ.deriv (φ t)) = (α s - (φ t).1) • γ.deriv (φ t) := by
        rw [hdα, smul_smul, div_eq_mul_inv]
      rw [hsm, hdα, abs_div, abs_of_pos hlen]
      field_simp [hlen.ne'] }

private theorem isCurveFromTo_timeReparam_zero_vel {a b : ℝ} (hab : a < b)
    {γ : C1HorizontalCurve G 0 1} {x y : G}
    (h : IsCurveFromTo zero_le_one γ x 0 y 0) :
    IsCurveFromTo hab.le (timeReparam hab γ) x 0 y 0 := by
  have hlen : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [isCurveFromTo_def] at h ⊢
  rw [C1HorizontalCurve.jetAt_apply, C1HorizontalCurve.jetAt_apply] at h ⊢
  have h0p : γ.toContinuousMap ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = x := congrArg Prod.fst h.1
  have h0v : γ.deriv ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 0 := congrArg Prod.snd h.1
  have h1p : γ.toContinuousMap ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = y := congrArg Prod.fst h.2
  have h1v : γ.deriv ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = 0 := congrArg Prod.snd h.2
  have heq0 : (⟨(a - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr le_rfl) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hab.le a)⟩⟩ : Icc (0 : ℝ) 1) =
      ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by ext; simp
  have heq1 : (⟨(b - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hab.le) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr le_rfl⟩⟩ : Icc (0 : ℝ) 1) =
      ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by ext; dsimp; exact div_self hlen
  dsimp [timeReparam]
  rw [heq0, heq1, h0p, h0v, h1p, h1v, smul_zero]
  exact ⟨rfl, rfl⟩

/-- Dilated affine reparametrization `t ↦ δ_{b - a}(γ((t - a) / (b - a)))` on `[a, b]` (`a < b`),
preserving horizontal velocity `t ↦ γ'((t - a) / (b - a))` at every point of `[a, b]`. -/
private noncomputable def scaleReparam {a b : ℝ} (hab : a < b) (γ : C1HorizontalCurve G 0 1) :
    C1HorizontalCurve G a b :=
  let φ : Icc a b → Icc (0 : ℝ) 1 := fun t ↦
    ⟨(t.1 - a) / (b - a),
      ⟨div_nonneg (sub_nonneg.mpr t.2.1) (sub_pos.mpr hab).le,
       (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right t.2.2 a)⟩⟩
  have hφ_cont : Continuous φ :=
    Continuous.subtype_mk ((continuous_subtype_val.sub continuous_const).div_const _) _
  { toContinuousMap :=
      ⟨fun t ↦ HomogeneousGroup.dilation (b - a) (γ.toContinuousMap (φ t)),
        (HomogeneousGroup.continuous_dilation (b - a)).comp
          (γ.toContinuousMap.continuous.comp hφ_cont)⟩
    deriv := ⟨fun t ↦ γ.deriv (φ t), γ.deriv.continuous.comp hφ_cont⟩
    hasPansuDeriv' := fun _ t ↦ by
      have hlen : 0 < b - a := sub_pos.mpr hab
      have hpd := γ.hasPansuDeriv' zero_lt_one (φ t)
      rw [hasCurvePansuDerivWithinAt_def] at hpd ⊢
      let α : ℝ → ℝ := fun s ↦ (s - a) / (b - a)
      have hα_cont : ContinuousWithinAt α (Icc a b) t.1 :=
        ((continuous_id.sub continuous_const).div_const _).continuousWithinAt
      have hα_maps : MapsTo α (Icc a b \ {t.1}) (Icc (0 : ℝ) 1 \ {(φ t).1}) := by
        rintro s ⟨hs, hne⟩
        refine ⟨⟨div_nonneg (sub_nonneg.mpr hs.1) hlen.le,
          (div_le_one hlen).mpr (sub_le_sub_right hs.2 a)⟩, ?_⟩
        intro heq
        rw [mem_singleton_iff] at heq hne
        dsimp [α, φ] at heq
        exact hne (by linarith [(div_left_inj₀ hlen.ne').mp heq])
      have hα_tend : Tendsto α (𝓝[Icc a b \ {t.1}] t.1)
          (𝓝[Icc (0 : ℝ) 1 \ {(φ t).1}] (φ t).1) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within α (hα_cont.mono sdiff_subset)
          (by filter_upwards [self_mem_nhdsWithin] with s hs using hα_maps hs)
      refine (hpd.comp hα_tend).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hcs : (⟨max a (min b s),
          ⟨le_max_left a _, max_le hab.le (min_le_left b s)⟩⟩ : Icc a b) = ⟨s, hs.1⟩ := by
        ext; dsimp; rw [min_eq_right hs.1.2, max_eq_right hs.1.1]
      have hct : (⟨max a (min b t.1),
          ⟨le_max_left a _, max_le hab.le (min_le_left b t.1)⟩⟩ : Icc a b) = t := by
        ext; dsimp; rw [min_eq_right t.2.2, max_eq_right t.2.1]
      have hcα : (⟨max 0 (min 1 (α s)),
          ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 (α s))⟩⟩ : Icc (0 : ℝ) 1) =
          φ ⟨s, hs.1⟩ := by
        have hαs := (hα_maps hs).1
        ext; dsimp; rw [min_eq_right hαs.2, max_eq_right hαs.1]
      have hcφt : (⟨max 0 (min 1 (φ t).1),
          ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 (φ t).1)⟩⟩ : Icc (0 : ℝ) 1) =
          φ t := by
        ext; dsimp; rw [min_eq_right (φ t).2.2, max_eq_right (φ t).2.1]
      dsimp only [Function.comp_apply, ContinuousMap.coe_mk]
      rw [hcs, hct, hcα, hcφt]
      have hdα : α s - (φ t).1 = (s - t.1) / (b - a) := by dsimp [α, φ]; ring
      rw [hdα, abs_div, abs_of_pos hlen, ← HomogeneousGroup.dilation_inv hlen,
        ← HomogeneousGroup.dilation_mul hlen]
      have hsm : (b - a) • (((s - t.1) / (b - a)) • γ.deriv (φ t)) =
          (s - t.1) • γ.deriv (φ t) := by
        rw [smul_smul, mul_div_cancel₀ _ hlen.ne']
      conv_rhs =>
        rw [← hsm, CarnotGroup.horizontalEmbed_smul hlen.le, CarnotGroup.dist_dilation hlen.le]
      field_simp [hlen.ne'] }

private theorem scaleReparam_toContinuousMap {a b : ℝ} (hab : a < b)
    (γ : C1HorizontalCurve G 0 1) (t : Icc a b) :
    (scaleReparam hab γ).toContinuousMap t =
      HomogeneousGroup.dilation (b - a)
        (γ.toContinuousMap ⟨(t.1 - a) / (b - a),
          ⟨div_nonneg (sub_nonneg.mpr t.2.1) (sub_pos.mpr hab).le,
           (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right t.2.2 a)⟩⟩) := rfl

private theorem scaleReparam_deriv {a b : ℝ} (hab : a < b)
    (γ : C1HorizontalCurve G 0 1) (t : Icc a b) :
    (scaleReparam hab γ).deriv t =
      γ.deriv ⟨(t.1 - a) / (b - a),
        ⟨div_nonneg (sub_nonneg.mpr t.2.1) (sub_pos.mpr hab).le,
         (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right t.2.2 a)⟩⟩ := rfl

/-- Smooth scalar-profile horizontal ray curve `t ↦ horizontalEmbed (φ t • V)` on `[a, b]`. -/
private noncomputable def smoothRayCurve (a b : ℝ) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (hφ' : Continuous φ')
    (V : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :
    C1HorizontalCurve G a b :=
  c1CurveOfGlobal a b (γ := fun t ↦ CarnotGroup.horizontalEmbed (φ t • V))
    (u := fun t ↦ φ' t • V) (hφ'.smul continuous_const) fun t₀ ↦ by
      rw [hasCurvePansuDerivWithinAt_def]
      have hslope := (hasDerivAt_iff_tendsto_slope.mp (hφ t₀)).sub_const (φ' t₀)
      rw [sub_self] at hslope
      have hnorm : Tendsto (fun t ↦ ‖slope φ t₀ t - φ' t₀‖ * ‖V‖) (𝓝[≠] t₀) (𝓝 0) := by
        simpa using hslope.norm.mul_const ‖V‖
      refine (hnorm.mono_left
        (nhdsWithin_mono t₀ (fun _ (hs : _ ∈ Set.univ \ {t₀}) ↦ hs.2))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ⟨_, hne⟩
      have hdt : t - t₀ ≠ 0 := sub_ne_zero.mpr hne
      have hrel : (CarnotGroup.horizontalEmbed (φ t₀ • V))⁻¹ *
          CarnotGroup.horizontalEmbed (φ t • V) =
          CarnotGroup.horizontalEmbed ((φ t - φ t₀) • V) := by
        have hadd : φ t = φ t₀ + (φ t - φ t₀) := by ring
        conv_lhs => rw [hadd, CarnotGroup.horizontalEmbed_add_smul, inv_mul_cancel_left]
      have hd : dist (CarnotGroup.horizontalEmbed ((φ t - φ t₀) • V))
          (CarnotGroup.horizontalEmbed ((t - t₀) • (φ' t₀ • V))) =
          |φ t - φ t₀ - (t - t₀) * φ' t₀| * ‖V‖ := by
        have hsplit : φ t - φ t₀ = (t - t₀) * φ' t₀ + (φ t - φ t₀ - (t - t₀) * φ' t₀) := by ring
        rw [smul_smul (t - t₀) (φ' t₀) V]
        conv_lhs => rw [hsplit, CarnotGroup.horizontalEmbed_add_smul]
        rw [← mul_one (CarnotGroup.horizontalEmbed (((t - t₀) * φ' t₀) • V)),
          mul_assoc, CarnotGroup.dist_mul_left, one_mul, dist_comm,
          CarnotGroup.dist_one_left, CarnotGroup.homNorm_horizontalEmbed,
          norm_smul, Real.norm_eq_abs]
      rw [hrel, hd, slope_def_field, Real.norm_eq_abs]
      have hq : |φ t - φ t₀ - (t - t₀) * φ' t₀| * ‖V‖ / |t - t₀| =
          |(φ t - φ t₀) / (t - t₀) - φ' t₀| * ‖V‖ := by
        have h1 : (φ t - φ t₀) / (t - t₀) - φ' t₀ =
            (φ t - φ t₀ - (t - t₀) * φ' t₀) / (t - t₀) := by field_simp [hdt]
        rw [h1, abs_div, div_mul_eq_mul_div]
      exact hq.symm

private theorem smoothRayCurve_toContinuousMap (a b : ℝ) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (hφ' : Continuous φ')
    (V : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) (t : Icc a b) :
    (smoothRayCurve a b hφ hφ' V).toContinuousMap t =
      CarnotGroup.horizontalEmbed (φ t.1 • V) := rfl

private theorem smoothRayCurve_deriv (a b : ℝ) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (hφ' : Continuous φ')
    (V : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) (t : Icc a b) :
    (smoothRayCurve a b hφ hφ' V).deriv t = φ' t.1 • V := rfl

private theorem isCurveFromTo_mulLeft {a b : ℝ} {hab : a ≤ b} {γ : C1HorizontalCurve G a b}
    {x y : G} {X Y : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))}
    (h : IsCurveFromTo hab γ x X y Y) (g : G) :
    IsCurveFromTo hab (γ.mulLeft g) (g * x) X (g * y) Y := by
  rw [isCurveFromTo_def] at h ⊢
  rw [C1HorizontalCurve.jetAt_apply, C1HorizontalCurve.jetAt_apply] at h ⊢
  have h1p : γ.toContinuousMap ⟨a, ⟨le_rfl, hab⟩⟩ = x := congrArg Prod.fst h.1
  have h1v : γ.deriv ⟨a, ⟨le_rfl, hab⟩⟩ = X := congrArg Prod.snd h.1
  have h2p : γ.toContinuousMap ⟨b, ⟨hab, le_rfl⟩⟩ = y := congrArg Prod.fst h.2
  have h2v : γ.deriv ⟨b, ⟨hab, le_rfl⟩⟩ = Y := congrArg Prod.snd h.2
  refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
  · dsimp only; rw [C1HorizontalCurve.mulLeft_toContinuousMap_apply, h1p]
  · dsimp only; rw [C1HorizontalCurve.mulLeft_deriv_apply, h1v]
  · dsimp only; rw [C1HorizontalCurve.mulLeft_toContinuousMap_apply, h2p]
  · dsimp only; rw [C1HorizontalCurve.mulLeft_deriv_apply, h2v]

private def zeroVelReachable (w : G) : Prop :=
  ∃ γ : C1HorizontalCurve G 0 1, IsCurveFromTo zero_le_one γ (1 : G) 0 w 0

private theorem zeroVelReachable_one : zeroVelReachable (1 : G) :=
  ⟨C1HorizontalCurve.horizontalLineCurve 0 1 0, by
    rw [isCurveFromTo_def]; constructor <;> (ext <;> simp)⟩

private theorem zeroVelReachable_mul {w₁ w₂ : G}
    (h₁ : zeroVelReachable w₁) (h₂ : zeroVelReachable w₂) :
    zeroVelReachable (w₁ * w₂) := by
  obtain ⟨γ₁, hγ₁⟩ := h₁
  obtain ⟨γ₂, hγ₂⟩ := h₂
  have hhalf1 : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf2 : (1 / 2 : ℝ) < 1 := by norm_num
  let δ₁ := timeReparam hhalf1 γ₁
  let δ₂ := (timeReparam hhalf2 γ₂).mulLeft w₁
  have hδ₁ : IsCurveFromTo hhalf1.le δ₁ 1 0 w₁ 0 :=
    isCurveFromTo_timeReparam_zero_vel hhalf1 hγ₁
  have hδ₂ : IsCurveFromTo hhalf2.le δ₂ w₁ 0 (w₁ * w₂) 0 := by
    simpa [mul_one] using isCurveFromTo_mulLeft
      (isCurveFromTo_timeReparam_zero_vel hhalf2 hγ₂) w₁
  have hpos : δ₁.toContinuousMap ⟨1 / 2, ⟨hhalf1.le, le_rfl⟩⟩ =
      δ₂.toContinuousMap ⟨1 / 2, ⟨le_rfl, hhalf2.le⟩⟩ :=
    (congrArg Prod.fst hδ₁.2).trans (congrArg Prod.fst hδ₂.1).symm
  have hvel : δ₁.deriv ⟨1 / 2, ⟨hhalf1.le, le_rfl⟩⟩ =
      δ₂.deriv ⟨1 / 2, ⟨le_rfl, hhalf2.le⟩⟩ :=
    (congrArg Prod.snd hδ₁.2).trans (congrArg Prod.snd hδ₂.1).symm
  exact ⟨concatC1Curve hhalf1 hhalf2 δ₁ δ₂ hpos hvel,
    isCurveFromTo_concatC1Curve hhalf1 hhalf2 hδ₁ hδ₂ hpos hvel⟩

private theorem zeroVelReachable_horizontalEmbed
    (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :
    zeroVelReachable (CarnotGroup.horizontalEmbed v) := by
  let φ : ℝ → ℝ := fun t ↦ 3 * t ^ 2 - 2 * t ^ 3
  let φ' : ℝ → ℝ := fun t ↦ 6 * t - 6 * t ^ 2
  have hφ : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hd := ((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)
    exact hd.congr_deriv (by dsimp [φ']; ring)
  have hφ' : Continuous φ' :=
    (continuous_const.mul continuous_id).sub (continuous_const.mul (continuous_pow 2))
  refine ⟨smoothRayCurve 0 1 hφ hφ' v, ?_⟩
  rw [isCurveFromTo_def, C1HorizontalCurve.jetAt_apply, C1HorizontalCurve.jetAt_apply,
    smoothRayCurve_toContinuousMap, smoothRayCurve_deriv, smoothRayCurve_toContinuousMap,
    smoothRayCurve_deriv]
  have h0 : φ 0 = 0 := by dsimp [φ]; ring
  have h0' : φ' 0 = 0 := by dsimp [φ']; ring
  have h1 : φ 1 = 1 := by dsimp [φ]; ring
  have h1' : φ' 1 = 0 := by dsimp [φ']; ring
  simp [h0, h0', h1, h1']

/-- Every element of `G` can be reached from `(1, 0)` with zero terminal horizontal velocity
`(w, 0)` by a curve in `C^1_H([0, 1], G)`. -/
private theorem exists_c1Horizontal_zero_vel (w : G) :
    ∃ γ : C1HorizontalCurve G 0 1, IsCurveFromTo zero_le_one γ (1 : G) 0 w 0 := by
  let H : Subgroup G :=
    { carrier := {g : G | zeroVelReachable g ∧ zeroVelReachable g⁻¹}
      one_mem' := ⟨zeroVelReachable_one, by simpa using zeroVelReachable_one⟩
      mul_mem' := fun {g₁ g₂} h₁ h₂ ↦
        ⟨zeroVelReachable_mul h₁.1 h₂.1, by
          rw [mul_inv_rev]
          exact zeroVelReachable_mul h₂.2 h₁.2⟩
      inv_mem' := fun {g} h ↦ ⟨h.2, by simpa using h.1⟩ }
  have htop : H = ⊤ := by
    rw [eq_top_iff, ← CarnotGroup.horizontalClosure_eq_top (G := G), Subgroup.closure_le]
    rintro g ⟨j, s, rfl⟩
    refine ⟨zeroVelReachable_horizontalEmbed _, ?_⟩
    rw [← CarnotGroup.horizontalEmbed_neg]
    exact zeroVelReachable_horizontalEmbed _
  have hw : w ∈ H := htop.symm ▸ Subgroup.mem_top w
  exact hw.1

/-- **Arbitrary endpoint-jet interpolation in $C^1_H([a, b], G)$**: on any Carnot group `G`, for
any `a < b` and any endpoint jets `(x, X), (y, Y) ∈ G × 𝔤_1`, there exists a curve
`γ ∈ C^1_H([a, b], G)` from `(x, X)` to `(y, Y)`. -/
theorem exists_c1Horizontal_from_to {a b : ℝ} (hab : a < b)
    (x : G) (X : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)))
    (y : G) (Y : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :
    ∃ γ : C1HorizontalCurve G a b, IsCurveFromTo hab.le γ x X y Y := by
  have hlen : 0 < b - a := sub_pos.mpr hab
  let z : G := HomogeneousGroup.dilation (b - a)⁻¹ (x⁻¹ * y)
  have ht1 : (0 : ℝ) < 1 / 3 := by norm_num
  have ht2 : (1 / 3 : ℝ) < 2 / 3 := by norm_num
  have ht3 : (2 / 3 : ℝ) < 1 := by norm_num
  let φ₁ : ℝ → ℝ := fun t ↦ t - (3 / 2 : ℝ) * t ^ 2
  let φ₁' : ℝ → ℝ := fun t ↦ 1 - 3 * t
  have hφ₁ : ∀ t : ℝ, HasDerivAt φ₁ (φ₁' t) t := fun t ↦ by
    have hd := (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).const_mul (3 / 2 : ℝ))
    exact hd.congr_deriv (by dsimp [φ₁']; ring)
  have hφ₁' : Continuous φ₁' := continuous_const.sub (continuous_const.mul continuous_id)
  let γ₁ := smoothRayCurve 0 (1 / 3) hφ₁ hφ₁' X
  let x₁ : G := γ₁.toContinuousMap ⟨1 / 3, ⟨ht1.le, le_rfl⟩⟩
  have hγ₁ : IsCurveFromTo ht1.le γ₁ 1 X x₁ 0 := by
    rw [isCurveFromTo_def, C1HorizontalCurve.jetAt_apply, C1HorizontalCurve.jetAt_apply]
    have h0 : φ₁ 0 = 0 := by dsimp [φ₁]; ring
    have h0' : φ₁' 0 = 1 := by dsimp [φ₁']; ring
    have h1' : φ₁' (1 / 3) = 0 := by dsimp [φ₁']; ring
    refine ⟨Prod.ext ?_ ?_, Prod.ext rfl ?_⟩
    · dsimp [γ₁]; rw [smoothRayCurve_toContinuousMap]; dsimp only; rw [h0, zero_smul,
        CarnotGroup.horizontalEmbed_zero]
    · dsimp [γ₁]; rw [smoothRayCurve_deriv]; dsimp only; rw [h0', one_smul]
    · dsimp [γ₁]; rw [smoothRayCurve_deriv]; dsimp only; rw [h1', zero_smul]
  let φ₃ : ℝ → ℝ := fun t ↦ (3 / 2 : ℝ) * (t - 2 / 3) ^ 2
  let φ₃' : ℝ → ℝ := fun t ↦ 3 * (t - 2 / 3)
  have hφ₃ : ∀ t : ℝ, HasDerivAt φ₃ (φ₃' t) t := fun t ↦ by
    have hsh : HasDerivAt (fun s : ℝ ↦ s - 2 / 3) 1 t := (hasDerivAt_id t).sub_const (2 / 3)
    have hd := ((hasDerivAt_pow 2 (t - 2 / 3)).scomp t hsh).const_mul (3 / 2 : ℝ)
    exact hd.congr_deriv (by dsimp [φ₃']; ring)
  have hφ₃' : Continuous φ₃' := continuous_const.mul (continuous_id.sub continuous_const)
  let γ₃_raw := smoothRayCurve (2 / 3) 1 hφ₃ hφ₃' Y
  let y₃ : G := γ₃_raw.toContinuousMap ⟨1, ⟨ht3.le, le_rfl⟩⟩
  have hγ₃_raw : IsCurveFromTo ht3.le γ₃_raw 1 0 y₃ Y := by
    rw [isCurveFromTo_def, C1HorizontalCurve.jetAt_apply, C1HorizontalCurve.jetAt_apply]
    have h0 : φ₃ (2 / 3) = 0 := by dsimp [φ₃]; ring
    have h0' : φ₃' (2 / 3) = 0 := by dsimp [φ₃']; ring
    have h1' : φ₃' 1 = 1 := by dsimp [φ₃']; ring
    refine ⟨Prod.ext ?_ ?_, Prod.ext rfl ?_⟩
    · dsimp [γ₃_raw]; rw [smoothRayCurve_toContinuousMap]; dsimp only; rw [h0, zero_smul,
        CarnotGroup.horizontalEmbed_zero]
    · dsimp [γ₃_raw]; rw [smoothRayCurve_deriv]; dsimp only; rw [h0', zero_smul]
    · dsimp [γ₃_raw]; rw [smoothRayCurve_deriv]; dsimp only; rw [h1', one_smul]
  let γ₃ := γ₃_raw.mulLeft (z * y₃⁻¹)
  have hγ₃ : IsCurveFromTo ht3.le γ₃ (z * y₃⁻¹) 0 z Y := by
    simpa [mul_one, inv_mul_cancel_right] using isCurveFromTo_mulLeft hγ₃_raw (z * y₃⁻¹)
  obtain ⟨β, hβ⟩ := exists_c1Horizontal_zero_vel (x₁⁻¹ * (z * y₃⁻¹))
  let γ₂ := (timeReparam ht2 β).mulLeft x₁
  have hγ₂ : IsCurveFromTo ht2.le γ₂ x₁ 0 (z * y₃⁻¹) 0 := by
    simpa [mul_one, mul_inv_cancel_left] using
      isCurveFromTo_mulLeft (isCurveFromTo_timeReparam_zero_vel ht2 hβ) x₁
  have hpos₁₂ : γ₁.toContinuousMap ⟨1 / 3, ⟨ht1.le, le_rfl⟩⟩ =
      γ₂.toContinuousMap ⟨1 / 3, ⟨le_rfl, ht2.le⟩⟩ :=
    (congrArg Prod.fst hγ₁.2).trans (congrArg Prod.fst hγ₂.1).symm
  have hvel₁₂ : γ₁.deriv ⟨1 / 3, ⟨ht1.le, le_rfl⟩⟩ = γ₂.deriv ⟨1 / 3, ⟨le_rfl, ht2.le⟩⟩ :=
    (congrArg Prod.snd hγ₁.2).trans (congrArg Prod.snd hγ₂.1).symm
  let γ₁₂ := concatC1Curve ht1 ht2 γ₁ γ₂ hpos₁₂ hvel₁₂
  have hγ₁₂ : IsCurveFromTo (ht1.trans ht2).le γ₁₂ 1 X (z * y₃⁻¹) 0 :=
    isCurveFromTo_concatC1Curve ht1 ht2 hγ₁ hγ₂ hpos₁₂ hvel₁₂
  have hpos₂₃ : γ₁₂.toContinuousMap ⟨2 / 3, ⟨(ht1.trans ht2).le, le_rfl⟩⟩ =
      γ₃.toContinuousMap ⟨2 / 3, ⟨le_rfl, ht3.le⟩⟩ :=
    (congrArg Prod.fst hγ₁₂.2).trans (congrArg Prod.fst hγ₃.1).symm
  have hvel₂₃ : γ₁₂.deriv ⟨2 / 3, ⟨(ht1.trans ht2).le, le_rfl⟩⟩ =
      γ₃.deriv ⟨2 / 3, ⟨le_rfl, ht3.le⟩⟩ :=
    (congrArg Prod.snd hγ₁₂.2).trans (congrArg Prod.snd hγ₃.1).symm
  let γ_unit := concatC1Curve (ht1.trans ht2) ht3 γ₁₂ γ₃ hpos₂₃ hvel₂₃
  have hγ_unit : IsCurveFromTo zero_le_one γ_unit 1 X z Y :=
    isCurveFromTo_concatC1Curve (ht1.trans ht2) ht3 hγ₁₂ hγ₃ hpos₂₃ hvel₂₃
  refine ⟨(γ_unit.rescaleFromUnit hab).mulLeft x, ?_⟩
  rw [isCurveFromTo_def] at hγ_unit ⊢
  rw [C1HorizontalCurve.jetAt_apply, C1HorizontalCurve.jetAt_apply] at hγ_unit ⊢
  have hu0p : γ_unit.toContinuousMap ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 1 :=
    congrArg Prod.fst hγ_unit.1
  have hu0v : γ_unit.deriv ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = X := congrArg Prod.snd hγ_unit.1
  have hu1p : γ_unit.toContinuousMap ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = z :=
    congrArg Prod.fst hγ_unit.2
  have hu1v : γ_unit.deriv ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = Y := congrArg Prod.snd hγ_unit.2
  constructor
  · refine Prod.ext ?_ ?_
    · rw [C1HorizontalCurve.mulLeft_toContinuousMap_apply, C1HorizontalCurve.rescaleFromUnit_left,
        hu0p, HomogeneousGroup.dilation_apply_one, mul_one]
    · rw [C1HorizontalCurve.mulLeft_deriv_apply, C1HorizontalCurve.rescaleFromUnit_deriv_left,
        hu0v]
  · refine Prod.ext ?_ ?_
    · rw [C1HorizontalCurve.mulLeft_toContinuousMap_apply, C1HorizontalCurve.rescaleFromUnit_right,
        hu1p]
      dsimp [z]
      rw [HomogeneousGroup.dilation_dilation_inv hlen, mul_inv_cancel_left]
    · rw [C1HorizontalCurve.mulLeft_deriv_apply, C1HorizontalCurve.rescaleFromUnit_deriv_right,
        hu1v]

end EndpointInterpolation

/-! ### Uniform Pliability on Compact Subsets of Pliable Directions -/

section UniformPliability

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

private theorem continuousAt_dilation_scalar_one (z : G) :
    ContinuousAt (fun r : ℝ ↦ HomogeneousGroup.dilation r z) 1 := by
  have hcoords_cont : ContinuousAt
      (fun r : ℝ ↦ fun i : Fin (HomogeneousGroup.dim G) ↦
        r ^ HomogeneousGroup.weights (G := G) i * HomogeneousGroup.coords z i) 1 := by
    rw [continuousAt_pi]
    intro i
    exact (Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)).mul continuousAt_const
  have hsymm : ContinuousAt (HomogeneousGroup.coords (G := G)).symm
      (fun i ↦ (1 : ℝ) ^ HomogeneousGroup.weights (G := G) i * HomogeneousGroup.coords z i) :=
    HomogeneousGroup.coords.symm.continuous.continuousAt
  have hcomp := hsymm.comp hcoords_cont
  exact hcomp.congr (Eventually.of_forall fun r ↦ (HomogeneousGroup.dilation_def r z).symm)

/-- Local perturbation neighborhood around a single pliable direction `Y₀`: any `(W, Z, z)`
sufficiently close to `(Y₀, Y₀, exp Y₀)` admits a unit-interval $C^1_H$ curve from `(1, W)` to
`(z, Z)` with velocity uniformly within `ε` of `W`. -/
private theorem exists_local_pliable_ball
    {Y₀ : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))}
    (hY₀ : IsPliableVector (G := G) Y₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν > 0, ∀ (W Z : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) (z : G),
      ‖W - Y₀‖ < ν → ‖Z - Y₀‖ < ν → dist z (CarnotGroup.horizontalEmbed Y₀) < ν →
      ∃ γ : C1HorizontalCurve G 0 1,
        IsCurveFromTo zero_le_one γ (1 : G) W z Z ∧
        ∀ t : Icc (0 : ℝ) 1, ‖γ.deriv t - W‖ < ε := by
  obtain ⟨η₀, hη₀, hpli⟩ := (isPliableVector_iff_forall_pos Y₀).mp hY₀ (ε / 4) (by positivity)
  let ν : ℝ := min (ε / 4) (η₀ / 2)
  have hν : 0 < ν := lt_min (by positivity) (half_pos hη₀)
  refine ⟨ν, hν, fun W Z z hW hZ hz ↦ ?_⟩
  let u : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) :=
    fun s ↦ s • Y₀ + (1 - s) • W
  have hu_cont : Continuous u :=
    (continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const)
  obtain ⟨β, hβ0, hβ_pansu⟩ := CarnotGroup.exists_curve_of_continuous_control (G := G) hu_cont
  have hx_tend : Tendsto (fun ρ : ℝ ↦ HomogeneousGroup.dilation ρ (β 1)) (𝓝[>] 0) (𝓝 1) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hc : Continuous (fun ρ : ℝ ↦ ρ * CarnotGroup.homNorm (β 1)) :=
      continuous_id'.mul continuous_const
    have hm : Tendsto (fun ρ : ℝ ↦ ρ * CarnotGroup.homNorm (β 1)) (𝓝[>] 0) (𝓝 0) := by
      have ht := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [zero_mul] at ht
    filter_upwards [self_mem_nhdsWithin, hm.eventually (Iio_mem_nhds hδ)] with ρ (hρ : 0 < ρ) hlt
    rw [CarnotGroup.dist_one_right, CarnotGroup.homNorm_dilation hρ.le]
    exact hlt
  have hinv_tend : Tendsto (fun ρ : ℝ ↦ (HomogeneousGroup.dilation ρ (β 1))⁻¹ * z)
      (𝓝[>] 0) (𝓝 z) := by
    simpa using (hx_tend.inv.mul tendsto_const_nhds)
  have hdil_tend : Tendsto (fun ρ : ℝ ↦ HomogeneousGroup.dilation (1 - ρ) z) (𝓝[>] 0) (𝓝 z) := by
    have hc_sub : Continuous (fun ρ : ℝ ↦ 1 - ρ) := continuous_const.sub continuous_id'
    have hsub : Tendsto (fun ρ : ℝ ↦ 1 - ρ) (𝓝[>] 0) (𝓝 1) := by
      have ht := (hc_sub.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [sub_zero] at ht
    have hc : Tendsto ((fun r : ℝ ↦ HomogeneousGroup.dilation r z) ∘ (fun ρ : ℝ ↦ 1 - ρ))
        (𝓝[>] 0) (𝓝 (HomogeneousGroup.dilation 1 z)) :=
      (continuousAt_dilation_scalar_one z).tendsto.comp hsub
    rwa [HomogeneousGroup.dilation_one] at hc
  have ha_tend : Tendsto
      (fun ρ : ℝ ↦ dist (HomogeneousGroup.dilation (1 - ρ)⁻¹
        ((HomogeneousGroup.dilation ρ (β 1))⁻¹ * z)) z)
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ρ : ℝ ↦ (1 - ρ)⁻¹ *
        dist ((HomogeneousGroup.dilation ρ (β 1))⁻¹ * z) (HomogeneousGroup.dilation (1 - ρ) z))
        (𝓝[>] 0) (𝓝 0) := by
      have hinv1 : Tendsto (fun ρ : ℝ ↦ (1 - ρ)⁻¹) (𝓝[>] 0) (𝓝 1) := by
        have hc : ContinuousAt (fun ρ : ℝ ↦ (1 - ρ)⁻¹) 0 :=
          (continuous_const.sub continuous_id').continuousAt.inv₀ (by norm_num)
        have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        rwa [sub_zero, inv_one] at ht
      have hd0 : Tendsto (fun ρ : ℝ ↦
          dist ((HomogeneousGroup.dilation ρ (β 1))⁻¹ * z) (HomogeneousGroup.dilation (1 - ρ) z))
          (𝓝[>] 0) (𝓝 0) := by
        simpa [dist_self] using hinv_tend.dist hdil_tend
      simpa using hinv1.mul hd0
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ρ hρ
    have h1ρ : 0 < 1 - ρ := by linarith [hρ.2]
    conv_rhs =>
      rw [← HomogeneousGroup.dilation_inv_dilation h1ρ z,
        CarnotGroup.dist_dilation (inv_pos.mpr h1ρ).le,
        HomogeneousGroup.dilation_inv_dilation h1ρ z]
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo (0 : ℝ) (1 / 2) ∧
      dist (HomogeneousGroup.dilation (1 - ρ)⁻¹
        ((HomogeneousGroup.dilation ρ (β 1))⁻¹ * z)) z < η₀ / 2 :=
    Filter.eventually_and.mpr ⟨Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
      ha_tend.eventually (Iio_mem_nhds (half_pos hη₀))⟩
  obtain ⟨ρ, hρ_Ioo, ha_dist⟩ := hev.exists
  have hρ_pos : 0 < ρ := hρ_Ioo.1
  have hρ_lt1 : ρ < 1 := by linarith [hρ_Ioo.2]
  have h1ρ_pos : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  let x_ρ : G := HomogeneousGroup.dilation ρ (β 1)
  let a_ρ : G := HomogeneousGroup.dilation (1 - ρ)⁻¹ (x_ρ⁻¹ * z)
  have ha_Y₀ : dist a_ρ (CarnotGroup.horizontalEmbed Y₀) < η₀ := by
    have hν_le : ν ≤ η₀ / 2 := min_le_right _ _
    linarith [dist_triangle a_ρ z (CarnotGroup.horizontalEmbed Y₀)]
  have hZ_Y₀ : ‖Z - Y₀‖ < η₀ := hZ.trans_le ((min_le_right _ _).trans (half_le_self hη₀.le))
  obtain ⟨γ_a, hγ_a_ft, hγ_a_vel⟩ := hpli a_ρ Z hZ_Y₀ ha_Y₀
  let γ_ρ : C1HorizontalCurve G 0 ρ :=
    c1CurveOfGlobal 0 ρ (γ := fun t ↦ HomogeneousGroup.dilation ρ (β (t / ρ)))
      (u := fun t ↦ u (t / ρ)) (hu_cont.comp (continuous_id.div_const ρ)) fun t₀ ↦ by
        have hp := hβ_pansu (t₀ / ρ)
        rw [hasCurvePansuDerivWithinAt_def] at hp ⊢
        have hdiv_maps : MapsTo (fun t : ℝ ↦ t / ρ) (Set.univ \ {t₀}) (Set.univ \ {t₀ / ρ}) := by
          rintro t ⟨_, hne⟩
          refine ⟨mem_univ _, fun heq ↦ hne ?_⟩
          rw [mem_singleton_iff] at heq ⊢
          exact (div_left_inj₀ hρ_pos.ne').mp heq
        have hdiv_tend : Tendsto (fun t : ℝ ↦ t / ρ) (𝓝[Set.univ \ {t₀}] t₀)
            (𝓝[Set.univ \ {t₀ / ρ}] (t₀ / ρ)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((continuous_id.div_const ρ).continuousWithinAt)
            (by filter_upwards [self_mem_nhdsWithin] with t ht using hdiv_maps ht)
        refine (hp.comp hdiv_tend).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        dsimp only [Function.comp_apply]
        have hdt : t - t₀ = ρ * (t / ρ - t₀ / ρ) := by field_simp [hρ_pos.ne']
        have hsm : (t - t₀) • u (t₀ / ρ) = ρ • ((t / ρ - t₀ / ρ) • u (t₀ / ρ)) := by
          rw [hdt, mul_smul]
        rw [← HomogeneousGroup.dilation_inv hρ_pos, ← HomogeneousGroup.dilation_mul hρ_pos,
          hsm, CarnotGroup.horizontalEmbed_smul hρ_pos.le,
          CarnotGroup.dist_dilation hρ_pos.le, hdt, abs_mul, abs_of_pos hρ_pos]
        field_simp [hρ_pos.ne']
  let δ₂ : C1HorizontalCurve G ρ 1 := (scaleReparam hρ_lt1 γ_a).mulLeft x_ρ
  rw [isCurveFromTo_def, C1HorizontalCurve.jetAt_apply, C1HorizontalCurve.jetAt_apply] at hγ_a_ft
  have hγa0p : γ_a.toContinuousMap ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = 1 :=
    congrArg Prod.fst hγ_a_ft.1
  have hγa0v : γ_a.deriv ⟨0, ⟨le_rfl, zero_le_one⟩⟩ = Y₀ := congrArg Prod.snd hγ_a_ft.1
  have hγa1p : γ_a.toContinuousMap ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = a_ρ :=
    congrArg Prod.fst hγ_a_ft.2
  have hγa1v : γ_a.deriv ⟨1, ⟨zero_le_one, le_rfl⟩⟩ = Z := congrArg Prod.snd hγ_a_ft.2
  have hpos : γ_ρ.toContinuousMap ⟨ρ, ⟨hρ_pos.le, le_rfl⟩⟩ =
      δ₂.toContinuousMap ⟨ρ, ⟨le_rfl, hρ_lt1.le⟩⟩ := by
    dsimp [γ_ρ, δ₂, x_ρ]
    rw [c1CurveOfGlobal_toContinuousMap, div_self hρ_pos.ne',
      C1HorizontalCurve.mulLeft_toContinuousMap_apply, scaleReparam_toContinuousMap]
    have h0 : (⟨(ρ - ρ) / (1 - ρ), ⟨div_nonneg (sub_nonneg.mpr le_rfl) h1ρ_pos.le,
        (div_le_one h1ρ_pos).mpr (sub_le_sub_right hρ_lt1.le ρ)⟩⟩ : Icc (0 : ℝ) 1) =
        ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by ext; simp
    rw [h0, hγa0p, HomogeneousGroup.dilation_apply_one, mul_one]
  have hvel : γ_ρ.deriv ⟨ρ, ⟨hρ_pos.le, le_rfl⟩⟩ = δ₂.deriv ⟨ρ, ⟨le_rfl, hρ_lt1.le⟩⟩ := by
    dsimp [γ_ρ, δ₂, u]
    rw [c1CurveOfGlobal_deriv, div_self hρ_pos.ne', sub_self, zero_smul, add_zero, one_smul,
      C1HorizontalCurve.mulLeft_deriv_apply, scaleReparam_deriv]
    have h0 : (⟨(ρ - ρ) / (1 - ρ), ⟨div_nonneg (sub_nonneg.mpr le_rfl) h1ρ_pos.le,
        (div_le_one h1ρ_pos).mpr (sub_le_sub_right hρ_lt1.le ρ)⟩⟩ : Icc (0 : ℝ) 1) =
        ⟨0, ⟨le_rfl, zero_le_one⟩⟩ := by ext; simp
    rw [h0, hγa0v]
  refine ⟨concatC1Curve hρ_pos hρ_lt1 γ_ρ δ₂ hpos hvel, ?_, ?_⟩
  · rw [isCurveFromTo_def, C1HorizontalCurve.jetAt_apply, C1HorizontalCurve.jetAt_apply]
    constructor
    · refine Prod.ext ?_ ?_
      · rw [concatC1Curve_toContinuousMap_left hρ_pos hρ_lt1 _ _ hpos hvel _ hρ_pos.le]
        dsimp [γ_ρ]
        rw [c1CurveOfGlobal_toContinuousMap, zero_div, hβ0, HomogeneousGroup.dilation_apply_one]
      · rw [concatC1Curve_deriv_left hρ_pos hρ_lt1 _ _ hpos hvel _ hρ_pos.le]
        dsimp [γ_ρ, u]
        rw [c1CurveOfGlobal_deriv, zero_div, zero_smul, sub_zero, one_smul, zero_add]
    · refine Prod.ext ?_ ?_
      · rw [concatC1Curve_toContinuousMap_right hρ_pos hρ_lt1 _ _ hpos hvel _ hρ_lt1]
        dsimp [δ₂]
        rw [C1HorizontalCurve.mulLeft_toContinuousMap_apply, scaleReparam_toContinuousMap]
        have h1 : (⟨(1 - ρ) / (1 - ρ), ⟨div_nonneg (sub_nonneg.mpr hρ_lt1.le) h1ρ_pos.le,
            (div_le_one h1ρ_pos).mpr le_rfl⟩⟩ : Icc (0 : ℝ) 1) =
            ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by ext; dsimp; exact div_self h1ρ_pos.ne'
        rw [h1, hγa1p]
        dsimp [a_ρ]
        rw [HomogeneousGroup.dilation_dilation_inv h1ρ_pos, mul_inv_cancel_left]
      · rw [concatC1Curve_deriv_right hρ_pos hρ_lt1 _ _ hpos hvel _ hρ_lt1]
        dsimp [δ₂]
        rw [C1HorizontalCurve.mulLeft_deriv_apply, scaleReparam_deriv]
        have h1 : (⟨(1 - ρ) / (1 - ρ), ⟨div_nonneg (sub_nonneg.mpr hρ_lt1.le) h1ρ_pos.le,
            (div_le_one h1ρ_pos).mpr le_rfl⟩⟩ : Icc (0 : ℝ) 1) =
            ⟨1, ⟨zero_le_one, le_rfl⟩⟩ := by ext; dsimp; exact div_self h1ρ_pos.ne'
        rw [h1, hγa1v]
  · intro t
    rcases le_or_gt t.1 ρ with ht | ht
    · rw [concatC1Curve_deriv_left hρ_pos hρ_lt1 _ _ hpos hvel t ht]
      dsimp [γ_ρ, u]
      rw [c1CurveOfGlobal_deriv]
      have hsub : (t.1 / ρ) • Y₀ + (1 - t.1 / ρ) • W - W = (t.1 / ρ) • (Y₀ - W) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (div_nonneg t.2.1 hρ_pos.le)]
      have hθ : t.1 / ρ ≤ 1 := (div_le_one hρ_pos).mpr ht
      calc (t.1 / ρ) * ‖Y₀ - W‖ ≤ 1 * ‖Y₀ - W‖ :=
            mul_le_mul_of_nonneg_right hθ (norm_nonneg _)
        _ = ‖W - Y₀‖ := by rw [one_mul, norm_sub_rev]
        _ < ν := hW
        _ ≤ ε / 4 := min_le_left _ _
        _ < ε := by linarith
    · rw [concatC1Curve_deriv_right hρ_pos hρ_lt1 _ _ hpos hvel t ht]
      dsimp [δ₂]
      rw [C1HorizontalCurve.mulLeft_deriv_apply, scaleReparam_deriv]
      let θ : Icc (0 : ℝ) 1 := ⟨(t.1 - ρ) / (1 - ρ),
        ⟨div_nonneg (sub_nonneg.mpr ht.le) h1ρ_pos.le,
         (div_le_one h1ρ_pos).mpr (sub_le_sub_right t.2.2 ρ)⟩⟩
      have hν_le : ν ≤ ε / 4 := min_le_left _ _
      have htri := norm_sub_le_norm_sub_add_norm_sub (γ_a.deriv θ) Y₀ W
      rw [norm_sub_rev Y₀ W] at htri
      linarith [hγ_a_vel θ]

/-- **Uniform pliability on compact sets**: if `ω ⊆ 𝔤_1` is compact and every vector `W ∈ ω` is
pliable, then for any `ε > 0` there exists `η > 0` such that for all `W ∈ ω`, `z ∈ G`, and
`Z ∈ 𝔤_1` satisfying `‖Z - W‖ < η` and `dist z (exp W) < η`, there exists `γ ∈ C^1_H([0, 1], G)`
from `(1, W)` to `(z, Z)` with `sup_{t ∈ [0, 1]} ‖γ'(t) - W‖ < ε`. -/
theorem uniform_pliable_on_compact
    {ω : Set (EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)))}
    (hω_compact : IsCompact ω)
    (hω_pliable : ∀ W ∈ ω, IsPliableVector (G := G) W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ W ∈ ω, ∀ (z : G) (Z : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))),
      ‖Z - W‖ < η → dist z (CarnotGroup.horizontalEmbed W) < η →
      ∃ γ : C1HorizontalCurve G 0 1,
        IsCurveFromTo zero_le_one γ (1 : G) W z Z ∧
        ∀ t : Icc (0 : ℝ) 1, ‖γ.deriv t - W‖ < ε := by
  rcases ω.eq_empty_or_nonempty with rfl | hω_ne
  · exact ⟨1, zero_lt_one, fun _ h ↦ False.elim h⟩
  have hball : ∀ Y : ω, ∃ r > 0, ∃ ν > 0, r ≤ ν ∧
      (∀ W, ‖W - Y.1‖ < r →
        dist (CarnotGroup.horizontalEmbed W) (CarnotGroup.horizontalEmbed Y.1) < ν / 2) ∧
      ∀ (W Z : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) (z : G),
        ‖W - Y.1‖ < ν → ‖Z - Y.1‖ < ν → dist z (CarnotGroup.horizontalEmbed Y.1) < ν →
        ∃ γ : C1HorizontalCurve G 0 1,
          IsCurveFromTo zero_le_one γ (1 : G) W z Z ∧
          ∀ t : Icc (0 : ℝ) 1, ‖γ.deriv t - W‖ < ε := by
    intro Y
    obtain ⟨ν, hν, hloc⟩ := exists_local_pliable_ball (hω_pliable Y.1 Y.2) hε
    obtain ⟨r₀, hr₀, hemb⟩ := Metric.continuousAt_iff.mp
      (CarnotGroup.continuous_horizontalEmbed.continuousAt (x := Y.1)) (ν / 2) (half_pos hν)
    refine ⟨min r₀ ν, lt_min hr₀ hν, ν, hν, min_le_right _ _, fun W hW ↦ hemb ?_, hloc⟩
    rw [dist_eq_norm]
    exact hW.trans_le (min_le_left _ _)
  choose r hr_pos ν _ hr_le_ν hemb_lt hloc using hball
  obtain ⟨F, hcov⟩ := hω_compact.elim_finite_subcover
    (fun Y : ω ↦ Metric.ball Y.1 (r Y / 2))
    (fun Y ↦ Metric.isOpen_ball)
    (fun W hW ↦ mem_iUnion.mpr ⟨⟨W, hW⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨W, hW⟩))⟩)
  obtain ⟨W₀, hW₀⟩ := hω_ne
  obtain ⟨Y₀, hY₀F, _⟩ := mem_iUnion₂.mp (hcov hW₀)
  let η : ℝ := F.inf' ⟨Y₀, hY₀F⟩ (fun Y ↦ r Y / 2)
  have hη_pos : 0 < η := (Finset.lt_inf'_iff _).mpr fun Y _ ↦ half_pos (hr_pos Y)
  refine ⟨η, hη_pos, fun W hW z Z hZW hzW ↦ ?_⟩
  obtain ⟨Y, hYF, hWY_ball⟩ := mem_iUnion₂.mp (hcov hW)
  rw [Metric.mem_ball, dist_eq_norm] at hWY_ball
  have hη_le : η ≤ r Y / 2 := Finset.inf'_le _ hYF
  have hWY_r : ‖W - Y.1‖ < r Y := hWY_ball.trans (half_lt_self (hr_pos Y))
  have hWY_ν : ‖W - Y.1‖ < ν Y := hWY_r.trans_le (hr_le_ν Y)
  have hZY_ν : ‖Z - Y.1‖ < ν Y := by
    have htri := norm_sub_le_norm_sub_add_norm_sub Z W Y.1
    linarith [hr_le_ν Y]
  have hzY_ν : dist z (CarnotGroup.horizontalEmbed Y.1) < ν Y := by
    have htri := dist_triangle z (CarnotGroup.horizontalEmbed W)
      (CarnotGroup.horizontalEmbed Y.1)
    have he := hemb_lt Y W hWY_r
    linarith [hr_le_ν Y]
  exact hloc Y W Z z hWY_ν hZY_ν hzY_ν

end UniformPliability

/-! ### Euclidean Coordinates and Whitney Difference-Quotient Comparison -/

section CoordinateComparison

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]

/-- Euclidean (`L²`) coordinate representation of a point `x : G` in `ℝ^(dim G)`. -/
noncomputable def eucCoords (x : G) : EuclideanSpace ℝ (Fin (HomogeneousGroup.dim G)) :=
  WithLp.toLp 2 (HomogeneousGroup.coords x)

/-- Definitional unfolding of `eucCoords`. -/
theorem eucCoords_def (x : G) :
    eucCoords x = WithLp.toLp 2 (HomogeneousGroup.coords x) := by
  unfold eucCoords; rfl

@[simp]
theorem eucCoords_apply (x : G) (i : Fin (HomogeneousGroup.dim G)) :
    eucCoords x i = HomogeneousGroup.coords x i := by
  unfold eucCoords; rfl

@[simp]
theorem ofLp_eucCoords (x : G) :
    WithLp.ofLp (eucCoords x) = HomogeneousGroup.coords x := by
  unfold eucCoords; rfl

@[simp]
theorem eucCoords_one : eucCoords (1 : G) = 0 := by
  ext i; simp [eucCoords_apply]

/-- Left-translated horizontal differential in Euclidean (`L²`) coordinates on `ℝ^(dim G)`. -/
noncomputable def eucLeftTransDiff
    (u : EuclideanSpace ℝ (Fin (HomogeneousGroup.dim G))) :
    EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)) →L[ℝ]
      EuclideanSpace ℝ (Fin (HomogeneousGroup.dim G)) :=
  ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (HomogeneousGroup.dim G) ↦ ℝ)).symm :
      (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ]
        EuclideanSpace ℝ (Fin (HomogeneousGroup.dim G))).comp
    (CarnotGroup.leftTransDiff (G := G) (WithLp.ofLp u))

/-- Definitional unfolding of `eucLeftTransDiff`. -/
theorem eucLeftTransDiff_def
    (u : EuclideanSpace ℝ (Fin (HomogeneousGroup.dim G))) :
    eucLeftTransDiff (G := G) u =
      ((PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin (HomogeneousGroup.dim G) ↦ ℝ)).symm :
          (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ]
            EuclideanSpace ℝ (Fin (HomogeneousGroup.dim G))).comp
        (CarnotGroup.leftTransDiff (G := G) (WithLp.ofLp u)) := by
  unfold eucLeftTransDiff; rfl

@[simp]
theorem eucLeftTransDiff_apply
    (u : EuclideanSpace ℝ (Fin (HomogeneousGroup.dim G)))
    (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G)))
    (i : Fin (HomogeneousGroup.dim G)) :
    eucLeftTransDiff (G := G) u v i =
      CarnotGroup.leftTransDiff (G := G) (WithLp.ofLp u) v i := by
  unfold eucLeftTransDiff; rfl

@[simp]
theorem ofLp_eucLeftTransDiff
    (u : EuclideanSpace ℝ (Fin (HomogeneousGroup.dim G)))
    (v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))) :
    WithLp.ofLp (eucLeftTransDiff (G := G) u v) =
      CarnotGroup.leftTransDiff (G := G) (WithLp.ofLp u) v := by
  unfold eucLeftTransDiff; rfl

/-- Smoothness of `u ↦ eucLeftTransDiff u`. -/
theorem contDiff_eucLeftTransDiff : ContDiff ℝ ⊤ (eucLeftTransDiff (G := G)) :=
  contDiff_const.clm_comp
    ((CarnotGroup.contDiff_leftTransDiff (G := G)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (HomogeneousGroup.dim G) ↦ ℝ)).contDiff)

/-- Continuity of `eucCoords`. -/
theorem continuous_eucCoords : Continuous (eucCoords (G := G)) :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (HomogeneousGroup.dim G) ↦ ℝ)).symm.continuous.comp
      HomogeneousGroup.coords.continuous

/-- Equivalence between horizontal coordinate derivatives in `Fin (dim G) → ℝ` and in
`EuclideanSpace ℝ (Fin (dim G))`. -/
theorem hasDerivAt_coords_iff_eucCoords {Γ : ℝ → G}
    {V : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))} {t : ℝ} :
    HasDerivAt (HomogeneousGroup.coords ∘ Γ)
        (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (Γ t)) V) t ↔
      HasDerivAt (eucCoords ∘ Γ)
        (eucLeftTransDiff (G := G) (eucCoords (Γ t)) V) t := by
  let e : EuclideanSpace ℝ (Fin (HomogeneousGroup.dim G)) ≃L[ℝ]
      (Fin (HomogeneousGroup.dim G) → ℝ) :=
    PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (HomogeneousGroup.dim G) ↦ ℝ)
  constructor
  · intro hd
    exact e.symm.hasFDerivAt.comp_hasDerivAt t hd
  · intro hd
    exact e.hasFDerivAt.comp_hasDerivAt t hd

/-- Within-set Euclidean coordinate derivative of a Pansu-differentiable curve. -/
theorem hasDerivWithinAt_eucCoords {γ : ℝ → G}
    {v : EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))} {dom : Set ℝ} {t₀ : ℝ}
    (hγ : HasCurvePansuDerivWithinAt γ v dom t₀) :
    HasDerivWithinAt (eucCoords ∘ γ)
      (eucLeftTransDiff (G := G) (eucCoords (γ t₀)) v) dom t₀ :=
  (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (HomogeneousGroup.dim G) ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivWithinAt
      t₀ hγ.hasDerivWithinAt_coords

/-- **Carnot difference-quotient bound implies Euclidean difference-quotient bound at the
identity**: for compact `K ⊆ ℝ` and continuous `f : ℝ → G`, `X : ℝ → 𝔤_1` on `K`, there exists a
constant `C > 0` such that whenever `ε > 0` and `x, y ∈ K` satisfy `0 < y - x < 1`, `f x = 1`, and
`dist (f y) (exp ((y - x) • X x)) / (y - x) < ε`, we have
`‖eucCoords (f y) - eucCoords (exp ((y - x) • X x))‖ / (y - x) < C * ε`. -/
theorem euclidean_quotient_lt_of_carnot_quotient_lt
    {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ → G} (hf : ContinuousOn f K)
    {X : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))} (hX : ContinuousOn X K) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {x y : ℝ}, x ∈ K → y ∈ K →
      0 < y - x → y - x < 1 → f x = 1 →
      dist (f y) (CarnotGroup.horizontalEmbed ((y - x) • X x)) / (y - x) < ε →
      ‖eucCoords (f y) - eucCoords (CarnotGroup.horizontalEmbed ((y - x) • X x))‖ / (y - x) <
        C * ε := by
  let e : (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin (HomogeneousGroup.dim G)) :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin (HomogeneousGroup.dim G) ↦ ℝ)).symm.toContinuousLinearMap
  obtain ⟨R₁, hR₁⟩ := (hK.image_of_continuousOn hf).isBounded.subset_closedBall (1 : G)
  obtain ⟨R₂, hR₂⟩ := (hK.image_of_continuousOn hX.norm).isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max (max R₁ 0) (max R₂ 0) + 1
  obtain ⟨K_c, _, hLip_c⟩ := CarnotGroup.exists_lipschitzOnWith_coords_closedBall (G := G) R
  let C : ℝ := ‖e‖ * (K_c : ℝ) + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun {ε} hε {x y} hx hy hyx0 hyx1 _ hdist ↦ ?_⟩
  have hfy_R : f y ∈ closedBall (1 : G) R :=
    closedBall_subset_closedBall
      ((le_max_left R₁ 0).trans ((le_max_left _ _).trans (by dsimp [R]; linarith)))
      (hR₁ ⟨y, hy, rfl⟩)
  have hXx_le : ‖X x‖ ≤ max R₂ 0 := by
    have hm := hR₂ ⟨x, hx, rfl⟩
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm
    exact hm.trans (le_max_left R₂ 0)
  have hemb_R : CarnotGroup.horizontalEmbed ((y - x) • X x) ∈ closedBall (1 : G) R := by
    rw [mem_closedBall, CarnotGroup.dist_one_right, CarnotGroup.homNorm_horizontalEmbed,
      norm_smul, Real.norm_of_nonneg hyx0.le]
    have hprod : (y - x) * ‖X x‖ ≤ 1 * max R₂ 0 :=
      mul_le_mul hyx1.le hXx_le (norm_nonneg _) zero_le_one
    have hmax : max R₂ 0 ≤ R := (le_max_right _ _).trans (by dsimp [R]; linarith)
    linarith
  have hlip := hLip_c.dist_le_mul (f y) hfy_R
    (CarnotGroup.horizontalEmbed ((y - x) • X x)) hemb_R
  rw [dist_eq_norm] at hlip
  have heuc : ‖eucCoords (f y) - eucCoords (CarnotGroup.horizontalEmbed ((y - x) • X x))‖ ≤
      C * dist (f y) (CarnotGroup.horizontalEmbed ((y - x) • X x)) := by
    have he_eq : eucCoords (f y) - eucCoords (CarnotGroup.horizontalEmbed ((y - x) • X x)) =
        e (HomogeneousGroup.coords (f y) -
          HomogeneousGroup.coords (CarnotGroup.horizontalEmbed ((y - x) • X x))) := by
      ext i; simp [e, eucCoords_apply]
    rw [he_eq]
    calc ‖e (HomogeneousGroup.coords (f y) -
            HomogeneousGroup.coords (CarnotGroup.horizontalEmbed ((y - x) • X x)))‖
      _ ≤ ‖e‖ * ‖HomogeneousGroup.coords (f y) -
            HomogeneousGroup.coords (CarnotGroup.horizontalEmbed ((y - x) • X x))‖ :=
          e.le_opNorm _
      _ ≤ ‖e‖ * ((K_c : ℝ) * dist (f y) (CarnotGroup.horizontalEmbed ((y - x) • X x))) :=
          mul_le_mul_of_nonneg_left hlip (norm_nonneg e)
      _ ≤ C * dist (f y) (CarnotGroup.horizontalEmbed ((y - x) • X x)) := by
          dsimp [C]; nlinarith [dist_nonneg (x := f y)
            (y := CarnotGroup.horizontalEmbed ((y - x) • X x))]
  calc ‖eucCoords (f y) - eucCoords (CarnotGroup.horizontalEmbed ((y - x) • X x))‖ / (y - x)
    _ ≤ (C * dist (f y) (CarnotGroup.horizontalEmbed ((y - x) • X x))) / (y - x) :=
        div_le_div_of_nonneg_right heuc hyx0.le
    _ = C * (dist (f y) (CarnotGroup.horizontalEmbed ((y - x) • X x)) / (y - x)) :=
        mul_div_assoc _ _ _
    _ < C * ε := mul_lt_mul_of_pos_left hdist hC_pos

/-- A **modulus of continuity** `α : ℝ → ℝ` is a function that is nonnegative and nondecreasing on
`[0, ∞)`, right-continuous at `0`, and vanishes at `0`. -/
def IsModulusOfContinuity (α : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 ≤ α t) ∧ MonotoneOn α (Ici 0) ∧ ContinuousWithinAt α (Ici 0) 0 ∧ α 0 = 0

/-- Definitional unfolding of `IsModulusOfContinuity`. -/
theorem isModulusOfContinuity_def (α : ℝ → ℝ) :
    IsModulusOfContinuity α ↔
      (∀ t ≥ 0, 0 ≤ α t) ∧ MonotoneOn α (Ici 0) ∧ ContinuousWithinAt α (Ici 0) 0 ∧ α 0 = 0 :=
  Iff.rfl

/-- **Two-sided Carnot-to-Euclidean Whitney difference-quotient bound on compact sets**: for compact
`K ⊆ ℝ` and continuous `f : ℝ → G`, `X : ℝ → 𝔤_1` on `K`, there exists a modulus of continuity `α`
such that whenever `0 < ε < 1` and `x, y ∈ K` satisfy `0 < |y - x| < ε` and
`dist (f y) (f x * exp ((y - x) • X x)) / |y - x| < ε`, we have
`‖eucCoords (f y) - eucCoords (f x) - (y - x) • eucLeftTransDiff (eucCoords (f x)) (X x)‖ / |y - x|
< α ε`. -/
theorem exists_modulus_euclidean_whitney_abs
    {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ → G} (hf : ContinuousOn f K)
    {X : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))} (hX : ContinuousOn X K) :
    ∃ α : ℝ → ℝ, IsModulusOfContinuity α ∧
      ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) 1 → ∀ {x y : ℝ}, x ∈ K → y ∈ K →
        0 < |y - x| → |y - x| < ε →
        dist (f y) (f x * CarnotGroup.horizontalEmbed ((y - x) • X x)) / |y - x| < ε →
        ‖eucCoords (f y) - eucCoords (f x) -
            (y - x) • eucLeftTransDiff (G := G) (eucCoords (f x)) (X x)‖ / |y - x| < α ε := by
  let e : (Fin (HomogeneousGroup.dim G) → ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin (HomogeneousGroup.dim G)) :=
    (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin (HomogeneousGroup.dim G) ↦ ℝ)).symm.toContinuousLinearMap
  obtain ⟨R₁, hR₁⟩ := (hK.image_of_continuousOn hf).isBounded.subset_closedBall (1 : G)
  obtain ⟨R₂, hR₂⟩ := (hK.image_of_continuousOn hX.norm).isBounded.subset_closedBall (0 : ℝ)
  let M_f : ℝ := max R₁ 0
  let M_X : ℝ := max R₂ 0
  let R : ℝ := M_f + M_X + 1
  obtain ⟨K_c, _, hLip_c⟩ := CarnotGroup.exists_lipschitzOnWith_coords_closedBall (G := G) R
  obtain ⟨M_c₀, hM_c₀⟩ := ((isCompact_closedBall (1 : G) R).image
    HomogeneousGroup.coords.continuous).isBounded.subset_closedBall 0
  let M_c : ℝ := max M_c₀ 1
  obtain ⟨K_D, hLip_D⟩ := (CarnotGroup.contDiff_leftTransDiff (G := G)).contDiffOn
    |>.exists_lipschitzOnWith (by simp) (convex_closedBall 0 M_c) (isCompact_closedBall 0 M_c)
  let C_tot : ℝ := ‖e‖ * ((K_c : ℝ) + (K_D : ℝ) * (K_c : ℝ) * M_X ^ 2) + 2
  have hC_pos : 0 < C_tot := by dsimp [C_tot]; positivity
  let α : ℝ → ℝ := fun t ↦ C_tot * max t 0
  have hα_mod : IsModulusOfContinuity α := by
    refine ⟨fun t _ ↦ by dsimp [α]; positivity,
      fun t₁ _ t₂ _ h12 ↦ mul_le_mul_of_nonneg_left (max_le_max_right 0 h12) hC_pos.le,
      ((continuous_id.max continuous_const).const_mul C_tot).continuousWithinAt,
      by simp [α]⟩
  refine ⟨α, hα_mod, fun {ε} hε {x y} hx hy hpos hlt_ε hdist ↦ ?_⟩
  let h : ℝ := y - x
  have hh_lt1 : |h| < 1 := hlt_ε.trans hε.2
  have hfx_le : CarnotGroup.homNorm (f x) ≤ M_f := by
    have hm := hR₁ ⟨x, hx, rfl⟩
    rw [mem_closedBall, CarnotGroup.dist_one_right] at hm
    exact hm.trans (le_max_left R₁ 0)
  have hfy_R : f y ∈ closedBall (1 : G) R := by
    have hm := hR₁ ⟨y, hy, rfl⟩
    rw [mem_closedBall] at hm ⊢
    exact hm.trans ((le_max_left R₁ 0).trans (by dsimp [R, M_f, M_X]; linarith [le_max_right R₂ 0]))
  have hXx_le : ‖X x‖ ≤ M_X := by
    have hm := hR₂ ⟨x, hx, rfl⟩
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm
    exact hm.trans (le_max_left R₂ 0)
  let q : ℝ → G := fun s ↦ f x * CarnotGroup.horizontalEmbed ((s * h) • X x)
  have hq_R : ∀ s ∈ Icc (0 : ℝ) 1, q s ∈ closedBall (1 : G) R := fun s hs ↦ by
    rw [mem_closedBall, CarnotGroup.dist_one_right]
    calc CarnotGroup.homNorm (q s)
      _ ≤ CarnotGroup.homNorm (f x) +
            CarnotGroup.homNorm (CarnotGroup.horizontalEmbed ((s * h) • X x)) :=
          CarnotGroup.homNorm_mul_le _ _
      _ = CarnotGroup.homNorm (f x) + |s * h| * ‖X x‖ := by
          rw [CarnotGroup.homNorm_horizontalEmbed, norm_smul, Real.norm_eq_abs]
      _ ≤ M_f + 1 * M_X := by
          have hsh : |s * h| ≤ 1 := by
            rw [abs_mul, abs_of_nonneg hs.1]
            exact (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg h)).trans (by linarith)
          exact add_le_add hfx_le (mul_le_mul hsh hXx_le (norm_nonneg _) zero_le_one)
      _ ≤ R := by dsimp [R]; linarith
  have hq_c : ∀ s ∈ Icc (0 : ℝ) 1,
      HomogeneousGroup.coords (q s) ∈ closedBall (0 : Fin (HomogeneousGroup.dim G) → ℝ) M_c :=
    fun s hs ↦ closedBall_subset_closedBall (le_max_left M_c₀ 1) (hM_c₀ ⟨q s, hq_R s hs, rfl⟩)
  have hterm1 : ‖HomogeneousGroup.coords (f y) - HomogeneousGroup.coords (q 1)‖ ≤
      (K_c : ℝ) * dist (f y) (q 1) := by
    simpa [dist_eq_norm] using hLip_c.dist_le_mul (f y) hfy_R (q 1)
      (hq_R 1 ⟨zero_le_one, le_rfl⟩)
  let g_lin : ℝ → (Fin (HomogeneousGroup.dim G) → ℝ) := fun s ↦
    HomogeneousGroup.coords (q s) -
      s • CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x)) (h • X x)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g_lin
      (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (q s)) (h • X x) -
        CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x)) (h • X x)) s := by
    intro s
    have hray := CarnotGroup.hasDerivAt_coords_mul_horizontalEmbed (q s) (h • X x)
    have heq_q : (fun τ : ℝ ↦ HomogeneousGroup.coords
        (q s * CarnotGroup.horizontalEmbed (τ • (h • X x)))) =
        fun τ ↦ HomogeneousGroup.coords (q (s + τ)) := by
      ext τ i
      dsimp [q]
      rw [mul_assoc, smul_smul τ h (X x), ← CarnotGroup.horizontalEmbed_add_smul, add_mul]
    rw [heq_q] at hray
    have hsh : HasDerivAt (fun t : ℝ ↦ t - s) 1 s := by
      simpa using (hasDerivAt_id s).sub_const s
    have hray' : HasDerivAt (fun τ ↦ HomogeneousGroup.coords (q (s + τ)))
        (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (q s)) (h • X x))
        (s - s) := by simpa [sub_self] using hray
    have hq_d : HasDerivAt (fun t ↦ HomogeneousGroup.coords (q t))
        (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (q s)) (h • X x)) s :=
      (by simpa [Function.comp_def, one_smul] using hray'.scomp (h := fun t : ℝ ↦ t - s) s hsh :
        HasDerivAt (fun t ↦ HomogeneousGroup.coords (q (s + (t - s)))) _ s).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by simp)
    have hlin_d : HasDerivAt (fun t : ℝ ↦
        t • CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x)) (h • X x))
        (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x)) (h • X x)) s := by
      simpa [one_smul] using (hasDerivAt_id s).smul_const _
    exact hq_d.sub hlin_d
  have hg_norm : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (q s)) (h • X x) -
        CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x)) (h • X x)‖ ≤
      (K_D : ℝ) * (K_c : ℝ) * M_X ^ 2 * |h| ^ 2 := fun s hs ↦ by
    have hq0 : q 0 = f x := by simp [q]
    have hd_qs : dist (q s) (f x) ≤ |h| * M_X := by
      dsimp [q]
      rw [← mul_one (f x), mul_assoc, one_mul, CarnotGroup.dist_mul_left,
        CarnotGroup.dist_one_right, CarnotGroup.homNorm_horizontalEmbed, norm_smul,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
      calc s * |h| * ‖X x‖ ≤ 1 * |h| * ‖X x‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg h))
              (norm_nonneg _)
        _ ≤ |h| * M_X := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hXx_le (abs_nonneg h)
    have hc_qs : ‖HomogeneousGroup.coords (q s) - HomogeneousGroup.coords (f x)‖ ≤
        (K_c : ℝ) * (|h| * M_X) := by
      have hl := hLip_c.dist_le_mul (q s) (hq_R s hs) (f x)
        (hq0 ▸ hq_R 0 ⟨le_rfl, zero_le_one⟩)
      rw [dist_eq_norm] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left hd_qs K_c.coe_nonneg)
    have hd_D := hLip_D.dist_le_mul (HomogeneousGroup.coords (q s)) (hq_c s hs)
      (HomogeneousGroup.coords (f x)) (hq0 ▸ hq_c 0 ⟨le_rfl, zero_le_one⟩)
    rw [dist_eq_norm, dist_eq_norm] at hd_D
    have hsub_clm : CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (q s)) (h • X x) -
        CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x)) (h • X x) =
        (CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (q s)) -
          CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x))) (h • X x) := rfl
    rw [hsub_clm]
    calc ‖(CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (q s)) -
            CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x))) (h • X x)‖
      _ ≤ ‖CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (q s)) -
            CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x))‖ * ‖h • X x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((K_D : ℝ) * ((K_c : ℝ) * (|h| * M_X))) * (|h| * M_X) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hd_D.trans (mul_le_mul_of_nonneg_left hc_qs K_D.coe_nonneg))
            (mul_le_mul_of_nonneg_left hXx_le (abs_nonneg h))
            (mul_nonneg (abs_nonneg h) (norm_nonneg (X x))) (by positivity)
      _ = (K_D : ℝ) * (K_c : ℝ) * M_X ^ 2 * |h| ^ 2 := by ring
  have hterm2 : ‖HomogeneousGroup.coords (q 1) - HomogeneousGroup.coords (f x) -
      h • CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x)) (X x)‖ ≤
      (K_D : ℝ) * (K_c : ℝ) * M_X ^ 2 * |h| ^ 2 := by
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hg_deriv s).hasDerivWithinAt)
      (fun s hs ↦ hg_norm s hs)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hg10 : g_lin 1 - g_lin 0 =
        HomogeneousGroup.coords (q 1) - HomogeneousGroup.coords (f x) -
          h • CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x)) (X x) := by
      dsimp [g_lin, q]; simp [map_smul]; abel
    rw [hg10, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
    exact hmvt
  have hq1_eq : q 1 = f x * CarnotGroup.horizontalEmbed (h • X x) := by dsimp [q]; rw [one_mul]
  have htotal_coords : ‖HomogeneousGroup.coords (f y) - HomogeneousGroup.coords (f x) -
      h • CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x)) (X x)‖ ≤
      (K_c : ℝ) * dist (f y) (q 1) + (K_D : ℝ) * (K_c : ℝ) * M_X ^ 2 * |h| ^ 2 := by
    have hsplit : HomogeneousGroup.coords (f y) - HomogeneousGroup.coords (f x) -
        h • CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x)) (X x) =
        (HomogeneousGroup.coords (f y) - HomogeneousGroup.coords (q 1)) +
        (HomogeneousGroup.coords (q 1) - HomogeneousGroup.coords (f x) -
          h • CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x)) (X x)) := by abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  have he_vec : eucCoords (f y) - eucCoords (f x) -
      h • eucLeftTransDiff (G := G) (eucCoords (f x)) (X x) =
      e (HomogeneousGroup.coords (f y) - HomogeneousGroup.coords (f x) -
        h • CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x)) (X x)) := by
    ext i; simp [e, eucCoords_apply]
  have hquot_coords : (‖HomogeneousGroup.coords (f y) - HomogeneousGroup.coords (f x) -
      h • CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x)) (X x)‖ / |h|) ≤
      ((K_c : ℝ) + (K_D : ℝ) * (K_c : ℝ) * M_X ^ 2) * ε := by
    have hdiv := div_le_div_of_nonneg_right htotal_coords hpos.le
    rw [add_div] at hdiv
    have hq1_lt : dist (f y) (q 1) / |h| < ε := by rwa [hq1_eq]
    have hd1 : (K_c : ℝ) * dist (f y) (q 1) / |h| ≤ (K_c : ℝ) * ε := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hq1_lt.le K_c.coe_nonneg
    have hd2 : (K_D : ℝ) * (K_c : ℝ) * M_X ^ 2 * |h| ^ 2 / |h| ≤
        (K_D : ℝ) * (K_c : ℝ) * M_X ^ 2 * ε := by
      have hsq : (K_D : ℝ) * (K_c : ℝ) * M_X ^ 2 * |h| ^ 2 / |h| =
          (K_D : ℝ) * (K_c : ℝ) * M_X ^ 2 * |h| := by
        field_simp [hpos.ne']
      rw [hsq]
      exact mul_le_mul_of_nonneg_left hlt_ε.le (by positivity)
    linarith
  have hα_eps : α ε = C_tot * ε := by dsimp [α]; rw [max_eq_left hε.1.le]
  rw [he_vec, hα_eps]
  calc ‖e (HomogeneousGroup.coords (f y) - HomogeneousGroup.coords (f x) -
          h • CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x)) (X x))‖ / |h|
    _ ≤ (‖e‖ * ‖HomogeneousGroup.coords (f y) - HomogeneousGroup.coords (f x) -
          h • CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x)) (X x)‖) / |h| :=
        div_le_div_of_nonneg_right (e.le_opNorm _) hpos.le
    _ = ‖e‖ * (‖HomogeneousGroup.coords (f y) - HomogeneousGroup.coords (f x) -
          h • CarnotGroup.leftTransDiff (G := G) (HomogeneousGroup.coords (f x)) (X x)‖ / |h|) :=
        mul_div_assoc _ _ _
    _ ≤ ‖e‖ * (((K_c : ℝ) + (K_D : ℝ) * (K_c : ℝ) * M_X ^ 2) * ε) :=
        mul_le_mul_of_nonneg_left hquot_coords (norm_nonneg e)
    _ < C_tot * ε := by dsimp [C_tot]; nlinarith [hε.1]

/-- **Carnot Whitney implies classical Euclidean Whitney on compact sets**: for compact `K ⊆ ℝ` and
continuous `f : ℝ → G`, `X : ℝ → 𝔤_1` on `K`, there exists a modulus of continuity `α` such that
whenever `0 < ε < 1` and `x, y ∈ K` satisfy `0 < y - x < ε` and
`dist (f y) (f x * exp ((y - x) • X x)) / (y - x) < ε`, we have
`‖eucCoords (f y) - eucCoords (f x) - (y - x) • eucLeftTransDiff (eucCoords (f x)) (X x)‖ / (y - x)
< α ε`. -/
theorem exists_modulus_euclidean_whitney_of_carnot_whitney
    {K : Set ℝ} (hK : IsCompact K)
    {f : ℝ → G} (hf : ContinuousOn f K)
    {X : ℝ → EuclideanSpace ℝ (Fin (CarnotGroup.horDim G))} (hX : ContinuousOn X K) :
    ∃ α : ℝ → ℝ, IsModulusOfContinuity α ∧
      ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) 1 → ∀ {x y : ℝ}, x ∈ K → y ∈ K →
        0 < y - x → y - x < ε →
        dist (f y) (f x * CarnotGroup.horizontalEmbed ((y - x) • X x)) / (y - x) < ε →
        ‖eucCoords (f y) - eucCoords (f x) -
            (y - x) • eucLeftTransDiff (G := G) (eucCoords (f x)) (X x)‖ / (y - x) < α ε := by
  obtain ⟨α, hα, hbd⟩ := exists_modulus_euclidean_whitney_abs hK hf hX
  refine ⟨α, hα, fun {ε} hε {x y} hx hy hyx0 hyxε hdist ↦ ?_⟩
  have habs : |y - x| = y - x := abs_of_pos hyx0
  simpa [habs] using hbd hε hx hy (by rwa [habs]) (by rwa [habs]) (by rwa [habs])

end CoordinateComparison

end Papers.arxiv_2505_14678
