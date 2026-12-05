module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges,
"On the Constructive Theory of Jordan Curves", arXiv:2502.09784 (v1),
https://arxiv.org/abs/2502.09784. Original paper copyright (c) 14 February 2025
Douglas S. Bridges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2502_09784.Paths
public import TauCeti.Topology.JordanCurve.Interval

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Parameter Equivalence and Parameterized Jordan Curves (`arXiv:2502.09784v1`)

Monotone interval homeomorphisms, affine interval reparameterizations (`affineIntervalMap`),
equivalence of parameterized paths (`AreEquivalentPaths`) and its invariance properties, the
Jordan-curve conditions `\textsf{J1}` and `\textsf{J2}`, parameterized Jordan curves
(`IsParamJordanCurve`), reparameterization to `[0, 2π]`, the standard circle curve
`t ↦ exp (t * I)`, and the bridge to `TauCeti.IsJordanCurve` from Douglas S. Bridges, *On the
Constructive Theory of Jordan Curves* (`arXiv:2502.09784v1`), proved under standard Lean axioms on
canonical `Mathlib` and `TauCeti` carriers.

## Main declarations

* `Papers.«arxiv-2502.09784».uniformContinuousOn_invFunOn_of_isCompact` and
  `Papers.«arxiv-2502.09784».image_Icc_and_uniformContinuousOn_invFunOn_of_strictMonoOn`:
  uniform continuity of set-theoretic inverses on compact sets and strictly increasing real maps.
* `Papers.«arxiv-2502.09784».affineIntervalMap` and
  `Papers.«arxiv-2502.09784».AreEquivalentPaths`: affine reparameterization and equivalence of
  paths, preserving carriers, closedness, piecewise differentiability, piecewise smoothness,
  polygonality, and being a parameterized Jordan curve.
* `Papers.«arxiv-2502.09784».SatisfiesJ1`, `Papers.«arxiv-2502.09784».SatisfiesJ2`,
  `Papers.«arxiv-2502.09784».IsParamJordanCurve`,
  `Papers.«arxiv-2502.09784».isParamJordanCurve_iff_closed_and_injOn_Ico`,
  `Papers.«arxiv-2502.09784».IsParamJordanCurve.isJordanCurve_pathCarrier`,
  `Papers.«arxiv-2502.09784».IsParamJordanCurve.isSmoothParamAt_of_isSmoothPointOf`,
  `Papers.«arxiv-2502.09784».IsParamJordanCurve.exists_areEquivalentPaths_two_pi`, and
  `Papers.«arxiv-2502.09784».isParamJordanCurve_exp_mul_I`.

## Source correspondence

* `main.tex` (`arXiv:2502.09784v1`):
  * Section 2, Proposition `\label{jun10p3}` and equivalent paths (lines 429–480):
    `image_Icc_and_uniformContinuousOn_invFunOn_of_strictMonoOn`, `affineIntervalMap`,
    `AreEquivalentPaths`.
  * Section 3, Jordan curves (`\textsf{J1}`, `\textsf{J2}`, lines 528–541): `SatisfiesJ1`,
    `SatisfiesJ2`, `IsParamJordanCurve`, `IsParamJordanCurve.exists_areEquivalentPaths_two_pi`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09784

open Filter Metric Set Topology
open scoped ContDiff

/-! ### 1. Monotone interval homeomorphisms and compact inverse continuity -/

/-- On a compact subset `K ⊆ s` of a nonempty metric space `X`, if `f : X → Y` is continuous on
`K` and injective on `s`, then `Function.invFunOn f s` is uniformly continuous on `f '' K`. -/
theorem uniformContinuousOn_invFunOn_of_isCompact {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] {f : X → Y} {s K : Set X} [Nonempty X] (hKs : K ⊆ s) (hK : IsCompact K)
    (hcont : ContinuousOn f K) (hinj : InjOn f s) :
    UniformContinuousOn (Function.invFunOn f s) (f '' K) := by
  have hcomp_src : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let bij : BijOn f K (f '' K) := (hinj.mono hKs).bijOn_image
  let e : K ≃ₜ f '' K :=
    Continuous.homeoOfEquivCompactToT2 (f := bij.equiv f) (hcont.mapsToRestrict bij.mapsTo)
  have hinv_cont : ContinuousOn (Function.invFunOn f s) (f '' K) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp e.symm.continuous).congr fun z ↦ ?_
    obtain ⟨x, hxK, hxz⟩ := z.2
    have he : e ⟨x, hxK⟩ = z := Subtype.ext hxz
    have hsymm : (e.symm z : X) = x := congrArg Subtype.val (e.symm_apply_eq.mpr he.symm)
    change (e.symm z : X) = Function.invFunOn f s z.1
    rw [hsymm, ← hxz, hinj.leftInvOn_invFunOn (hKs hxK)]
  exact (hK.image_of_continuousOn hcont).uniformContinuousOn_of_continuous hinv_cont

/-- If `a < b` and `f : ℝ → ℝ` is continuous and strictly increasing on `[a, b]`, then `f` maps
`[a, b]` onto `[f a, f b]` and its set-theoretic inverse `Function.invFunOn f (Set.Icc a b)` is
uniformly continuous on `[f a, f b]`. -/
theorem image_Icc_and_uniformContinuousOn_invFunOn_of_strictMonoOn {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hcont : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b)) :
    f '' Icc a b = Icc (f a) (f b) ∧
      UniformContinuousOn (Function.invFunOn f (Icc a b)) (Icc (f a) (f b)) := by
  have himg : f '' Icc a b = Icc (f a) (f b) :=
    Subset.antisymm (fun _ ⟨x, hx, hxy⟩ ↦ hxy ▸
      ⟨hmono.monotoneOn ⟨le_rfl, hab.le⟩ hx hx.1, hmono.monotoneOn hx ⟨hab.le, le_rfl⟩ hx.2⟩)
      (intermediate_value_Icc hab.le hcont)
  exact ⟨himg, himg ▸ uniformContinuousOn_invFunOn_of_isCompact Subset.rfl isCompact_Icc hcont
    hmono.injOn⟩

/-! ### 2. Affine interval reparameterizations and path equivalence -/

/-- The affine interval reparameterization sending `[a, b]` to `[c, d]` via
`x ↦ (1 - (x - a) / (b - a)) * c + ((x - a) / (b - a)) * d`. -/
def affineIntervalMap (a b c d : ℝ) (x : ℝ) : ℝ :=
  (1 - (x - a) / (b - a)) * c + ((x - a) / (b - a)) * d

/-- Definitional equation for `affineIntervalMap`. -/
theorem affineIntervalMap_def (a b c d : ℝ) :
    affineIntervalMap a b c d =
      fun x : ℝ ↦ (1 - (x - a) / (b - a)) * c + ((x - a) / (b - a)) * d := by rfl

/-- Pointwise evaluation formula for `affineIntervalMap`. -/
theorem affineIntervalMap_apply (a b c d x : ℝ) :
    affineIntervalMap a b c d x =
      (1 - (x - a) / (b - a)) * c + ((x - a) / (b - a)) * d := by rfl

/-- Evaluation of `affineIntervalMap a b c d` at the left endpoint `a`. -/
@[simp, grind =]
theorem affineIntervalMap_left (a b c d : ℝ) : affineIntervalMap a b c d a = c := by
  simp [affineIntervalMap_apply]

/-- Evaluation of `affineIntervalMap a b c d` at the right endpoint `b` when `a < b`. -/
theorem affineIntervalMap_right {a b : ℝ} (hab : a < b) (c d : ℝ) :
    affineIntervalMap a b c d b = d := by
  simp [affineIntervalMap_apply, sub_ne_zero.mpr hab.ne']

private theorem affineIntervalMap_sub (a b c d x y : ℝ) :
    affineIntervalMap a b c d x - affineIntervalMap a b c d y = (d - c) / (b - a) * (x - y) := by
  rw [affineIntervalMap_apply, affineIntervalMap_apply]; ring

/-- On `[a, b]` with `a < b`, `affineIntervalMap a b a b` is the identity map. -/
theorem affineIntervalMap_self {a b : ℝ} (hab : a < b) (x : ℝ) :
    affineIntervalMap a b a b x = x := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [affineIntervalMap_apply]; field_simp; ring

/-- Composition of two affine interval reparameterizations through `[a₂, b₂]` (`a₂ < b₂`). -/
theorem affineIntervalMap_comp {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h₂ : a₂ < b₂) (x : ℝ) :
    affineIntervalMap a₂ b₂ a₁ b₁ (affineIntervalMap a₃ b₃ a₂ b₂ x) =
      affineIntervalMap a₃ b₃ a₁ b₁ x := by
  have hne : b₂ - a₂ ≠ 0 := sub_ne_zero.mpr h₂.ne'
  rw [affineIntervalMap_apply, affineIntervalMap_apply, affineIntervalMap_apply]
  rw [show ((1 - (x - a₃) / (b₃ - a₃)) * a₂ + (x - a₃) / (b₃ - a₃) * b₂ - a₂) / (b₂ - a₂) =
    (x - a₃) / (b₃ - a₃) by
    rw [show (1 - (x - a₃) / (b₃ - a₃)) * a₂ + (x - a₃) / (b₃ - a₃) * b₂ - a₂ =
      (x - a₃) / (b₃ - a₃) * (b₂ - a₂) by ring, mul_div_cancel_right₀ _ hne]]

/-- `affineIntervalMap c d a b` and `affineIntervalMap a b c d` are mutual inverses when
`a < b` and `c < d`. -/
theorem affineIntervalMap_comp_symm {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    affineIntervalMap c d a b ∘ affineIntervalMap a b c d = id := by
  ext x; exact (affineIntervalMap_comp hcd x).trans (affineIntervalMap_self hab x)

/-- Pointwise inverse identity for `affineIntervalMap`. -/
theorem affineIntervalMap_symm_apply {a b c d : ℝ} (hab : a < b) (hcd : c < d) (x : ℝ) :
    affineIntervalMap c d a b (affineIntervalMap a b c d x) = x :=
  congrFun (affineIntervalMap_comp_symm hab hcd) x

/-- Pointwise derivative of `affineIntervalMap a b c d`. -/
theorem hasDerivAt_affineIntervalMap (a b c d x : ℝ) :
    HasDerivAt (affineIntervalMap a b c d) ((d - c) / (b - a)) x := by
  rw [affineIntervalMap_def]
  let hq := ((hasDerivAt_id' x).sub_const a).div_const (b - a)
  exact ((((hasDerivAt_const x (1 : ℝ)).sub hq).mul_const c).add (hq.mul_const d)).congr_deriv
    (by ring)

/-- Smoothness (`C^n`) of `affineIntervalMap a b c d`. -/
theorem contDiff_affineIntervalMap (a b c d : ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (affineIntervalMap a b c d) := by
  rw [affineIntervalMap_def]; fun_prop

/-- When `a < b` and `c < d`, `affineIntervalMap a b c d` is strictly increasing on `ℝ`. -/
theorem strictMono_affineIntervalMap {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    StrictMono (affineIntervalMap a b c d) := fun x y hxy ↦ by
  have hpos := mul_pos (div_pos (sub_pos.mpr hcd) (sub_pos.mpr hab)) (sub_pos.mpr hxy)
  linarith [affineIntervalMap_sub a b c d y x]

/-- When `a < b` and `c < d`, `affineIntervalMap a b c d` is strictly increasing on `[a, b]`. -/
theorem strictMonoOn_affineIntervalMap {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    StrictMonoOn (affineIntervalMap a b c d) (Icc a b) :=
  (strictMono_affineIntervalMap hab hcd).strictMonoOn _

/-- When `a < b` and `c ≤ d`, `affineIntervalMap a b c d` maps `[a, b]` onto `[c, d]`. -/
theorem image_affineIntervalMap_Icc {a b c d : ℝ} (hab : a < b) (hcd : c ≤ d) :
    affineIntervalMap a b c d '' Icc a b = Icc c d := by
  rcases hcd.eq_or_lt with rfl | hlt
  · have hconst : ∀ x, affineIntervalMap a b c c x = c := fun x ↦ by
      rw [affineIntervalMap_apply]; ring
    simp [hconst, nonempty_Icc.mpr hab.le]
  · have himg := (image_Icc_and_uniformContinuousOn_invFunOn_of_strictMonoOn hab
      (contDiff_affineIntervalMap a b c d 1).continuous.continuousOn
      (strictMonoOn_affineIntervalMap hab hlt)).1
    rwa [affineIntervalMap_left, affineIntervalMap_right hab] at himg

section EquivPaths

variable {γ₁ γ₂ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}

/-- Equivalence of parameterized paths `γ₁` on `[a₁, b₁]` and `γ₂` on `[a₂, b₂]` via orientation-
preserving affine reparameterization. -/
def AreEquivalentPaths (γ₁ : ℝ → ℂ) (a₁ b₁ : ℝ) (γ₂ : ℝ → ℂ) (a₂ b₂ : ℝ) : Prop :=
  IsParamPath γ₁ a₁ b₁ ∧ a₂ < b₂ ∧ EqOn γ₂ (γ₁ ∘ affineIntervalMap a₂ b₂ a₁ b₁) (Icc a₂ b₂)

/-- Definitional equation for `AreEquivalentPaths`. -/
theorem areEquivalentPaths_def (γ₁ : ℝ → ℂ) (a₁ b₁ : ℝ) (γ₂ : ℝ → ℂ) (a₂ b₂ : ℝ) :
    AreEquivalentPaths γ₁ a₁ b₁ γ₂ a₂ b₂ =
      (IsParamPath γ₁ a₁ b₁ ∧ a₂ < b₂ ∧
        EqOn γ₂ (γ₁ ∘ affineIntervalMap a₂ b₂ a₁ b₁) (Icc a₂ b₂)) := by rfl

/-- Characterization of `AreEquivalentPaths` via affine reparameterization. -/
@[simp, grind =]
theorem areEquivalentPaths_iff :
    AreEquivalentPaths γ₁ a₁ b₁ γ₂ a₂ b₂ ↔
      IsParamPath γ₁ a₁ b₁ ∧ a₂ < b₂ ∧
        EqOn γ₂ (γ₁ ∘ affineIntervalMap a₂ b₂ a₁ b₁) (Icc a₂ b₂) := Iff.rfl

/-- Right path regularity from `AreEquivalentPaths`. -/
theorem AreEquivalentPaths.isParamPath_right (h : AreEquivalentPaths γ₁ a₁ b₁ γ₂ a₂ b₂) :
    IsParamPath γ₂ a₂ b₂ := by
  rw [isParamPath_iff_continuousOn]
  have hmaps : MapsTo (affineIntervalMap a₂ b₂ a₁ b₁) (Icc a₂ b₂) (Icc a₁ b₁) := by
    rw [mapsTo_iff_image_subset, image_affineIntervalMap_Icc h.2.1 h.1.lt.le]
  exact ⟨h.2.1, (h.1.continuousOn.comp
    (contDiff_affineIntervalMap a₂ b₂ a₁ b₁ 1).continuous.continuousOn hmaps).congr h.2.2⟩

/-- Reflexivity of `AreEquivalentPaths` on any parameterized path. -/
theorem AreEquivalentPaths.refl {γ : ℝ → ℂ} {a b : ℝ} (hγ : IsParamPath γ a b) :
    AreEquivalentPaths γ a b γ a b :=
  ⟨hγ, hγ.lt, fun x _ ↦ congrArg γ (affineIntervalMap_self hγ.lt x).symm⟩

/-- Symmetry of `AreEquivalentPaths`. -/
theorem AreEquivalentPaths.symm (h : AreEquivalentPaths γ₁ a₁ b₁ γ₂ a₂ b₂) :
    AreEquivalentPaths γ₂ a₂ b₂ γ₁ a₁ b₁ := by
  refine ⟨h.isParamPath_right, h.1.lt, fun s hs ↦ ?_⟩
  have ht : affineIntervalMap a₁ b₁ a₂ b₂ s ∈ Icc a₂ b₂ := by
    rw [← image_affineIntervalMap_Icc h.1.lt h.2.1.le]; exact mem_image_of_mem _ hs
  simp only [Function.comp_apply]
  rw [h.2.2 ht, Function.comp_apply, affineIntervalMap_symm_apply h.1.lt h.2.1 s]

/-- Transitivity of `AreEquivalentPaths`. -/
theorem AreEquivalentPaths.trans {γ₃ : ℝ → ℂ} {a₃ b₃ : ℝ}
    (h₁₂ : AreEquivalentPaths γ₁ a₁ b₁ γ₂ a₂ b₂) (h₂₃ : AreEquivalentPaths γ₂ a₂ b₂ γ₃ a₃ b₃) :
    AreEquivalentPaths γ₁ a₁ b₁ γ₃ a₃ b₃ := by
  refine ⟨h₁₂.1, h₂₃.2.1, fun u hu ↦ ?_⟩
  have hv : affineIntervalMap a₃ b₃ a₂ b₂ u ∈ Icc a₂ b₂ := by
    rw [← image_affineIntervalMap_Icc h₂₃.2.1 h₁₂.2.1.le]; exact mem_image_of_mem _ hu
  simp only [Function.comp_apply]
  rw [h₂₃.2.2 hu, Function.comp_apply, h₁₂.2.2 hv, Function.comp_apply,
    affineIntervalMap_comp h₁₂.2.1 u]

/-- Equivalent paths have identical carriers. -/
theorem AreEquivalentPaths.pathCarrier_eq (h : AreEquivalentPaths γ₁ a₁ b₁ γ₂ a₂ b₂) :
    pathCarrier γ₁ a₁ b₁ = pathCarrier γ₂ a₂ b₂ := by
  rw [h.1.pathCarrier_eq_image, h.isParamPath_right.pathCarrier_eq_image, image_congr h.2.2,
    image_comp, image_affineIntervalMap_Icc h.2.1 h.1.lt.le]

/-- Equivalence of paths preserves closedness (`IsClosedParamPath`). -/
theorem AreEquivalentPaths.isClosedParamPath_iff (h : AreEquivalentPaths γ₁ a₁ b₁ γ₂ a₂ b₂) :
    IsClosedParamPath γ₁ a₁ b₁ ↔ IsClosedParamPath γ₂ a₂ b₂ := by
  have ha : γ₂ a₂ = γ₁ a₁ := by
    rw [h.2.2 (left_mem_Icc.mpr h.2.1.le), Function.comp_apply, affineIntervalMap_left]
  have hb : γ₂ b₂ = γ₁ b₁ := by
    rw [h.2.2 (right_mem_Icc.mpr h.2.1.le), Function.comp_apply, affineIntervalMap_right h.2.1]
  exact ⟨fun hc ↦ Papers.arxiv_2502_09784.isClosedParamPath_iff.mpr
      ⟨h.isParamPath_right, ha.trans (hc.eq_endpoints.trans hb.symm)⟩,
    fun hc ↦ Papers.arxiv_2502_09784.isClosedParamPath_iff.mpr
      ⟨h.1, ha.symm.trans (hc.eq_endpoints.trans hb)⟩⟩

private theorem AreEquivalentPaths.bishopDiff_subinterval {c d : ℝ}
    (h : AreEquivalentPaths γ₁ a₁ b₁ γ₂ a₂ b₂) (hac : a₁ ≤ c) (hcd : c < d) (hdb : d ≤ b₁)
    (hd : IsBishopDifferentiableOnCompact γ₁ (Icc c d)) :
    IsBishopDifferentiableOnCompact γ₂
      (Icc (affineIntervalMap a₁ b₁ a₂ b₂ c) (affineIntervalMap a₁ b₁ a₂ b₂ d)) := by
  let f := affineIntervalMap a₂ b₂ a₁ b₁
  let g := affineIntervalMap a₁ b₁ a₂ b₂
  have hg_mono := strictMono_affineIntervalMap h.1.lt h.2.1
  have hf_mono := strictMono_affineIntervalMap h.2.1 h.1.lt
  have hlo : f (g c) = c := affineIntervalMap_symm_apply h.1.lt h.2.1 c
  have hhi : f (g d) = d := affineIntervalMap_symm_apply h.1.lt h.2.1 d
  have hsub : Icc (g c) (g d) ⊆ Icc a₂ b₂ :=
    Icc_subset_Icc (affineIntervalMap_left a₁ b₁ a₂ b₂ ▸ hg_mono.monotone hac)
      (affineIntervalMap_right h.1.lt a₂ b₂ ▸ hg_mono.monotone hdb)
  rw [isBishopDifferentiableOnCompact_Icc_iff_contDiffOn (hg_mono hcd)]
  exact (((isBishopDifferentiableOnCompact_Icc_iff_contDiffOn hcd).mp hd).comp
    ((contDiff_affineIntervalMap a₂ b₂ a₁ b₁ 1).contDiffOn (s := Icc (g c) (g d)))
    fun s hs ↦ ⟨le_of_eq_of_le hlo.symm (hf_mono.monotone hs.1),
      le_of_le_of_eq (hf_mono.monotone hs.2) hhi⟩).congr
    fun s hs ↦ h.2.2 (hsub hs)

private theorem AreEquivalentPaths.isPiecewiseDiffPath_imp
    (h : AreEquivalentPaths γ₁ a₁ b₁ γ₂ a₂ b₂) (hp₁ : IsPiecewiseDiffPath γ₁ a₁ b₁) :
    IsPiecewiseDiffPath γ₂ a₂ b₂ := by
  rw [isPiecewiseDiffPath_iff] at hp₁ ⊢
  obtain ⟨-, -, n, hn, t, ht, ha, hb, hpieces⟩ := hp₁
  have hg_mono := strictMono_affineIntervalMap h.1.lt h.2.1
  refine ⟨h.2.1, h.isParamPath_right.continuousOn, n, hn, affineIntervalMap a₁ b₁ a₂ b₂ ∘ t,
    hg_mono.comp ht, by simp [ha], by simp [hb, affineIntervalMap_right h.1.lt], fun k ↦
      h.bishopDiff_subinterval (ha ▸ ht.monotone (Fin.zero_le _)) (ht k.castSucc_lt_succ)
        (hb ▸ ht.monotone (Fin.le_last _)) (hpieces k)⟩

/-- Equivalence of paths preserves piecewise differentiability (`IsPiecewiseDiffPath`). -/
theorem AreEquivalentPaths.isPiecewiseDiffPath_iff (h : AreEquivalentPaths γ₁ a₁ b₁ γ₂ a₂ b₂) :
    IsPiecewiseDiffPath γ₁ a₁ b₁ ↔ IsPiecewiseDiffPath γ₂ a₂ b₂ :=
  ⟨h.isPiecewiseDiffPath_imp, h.symm.isPiecewiseDiffPath_imp⟩

private theorem AreEquivalentPaths.isPiecewiseSmoothPath_imp
    (h : AreEquivalentPaths γ₁ a₁ b₁ γ₂ a₂ b₂) (hp₁ : IsPiecewiseSmoothPath γ₁ a₁ b₁) :
    IsPiecewiseSmoothPath γ₂ a₂ b₂ := by
  rw [isPiecewiseSmoothPath_iff] at hp₁ ⊢
  obtain ⟨-, -, n, hn, t, ht, ha, hb, hpieces⟩ := hp₁
  let f := affineIntervalMap a₂ b₂ a₁ b₁
  let g := affineIntervalMap a₁ b₁ a₂ b₂
  have hg_mono := strictMono_affineIntervalMap h.1.lt h.2.1
  have hf_mono := strictMono_affineIntervalMap h.2.1 h.1.lt
  refine ⟨h.2.1, h.isParamPath_right.continuousOn, n, hn, g ∘ t, hg_mono.comp ht,
    by simp [g, ha], by simp [g, hb, affineIntervalMap_right h.1.lt], fun k ↦ ?_⟩
  simp only [Function.comp_apply]
  have hac : a₁ ≤ t k.castSucc := ha ▸ ht.monotone (Fin.zero_le _)
  have hdb : t k.succ ≤ b₁ := hb ▸ ht.monotone (Fin.le_last _)
  refine ⟨h.bishopDiff_subinterval hac (ht k.castSucc_lt_succ) hdb (hpieces k).1, fun s hs ↦ ?_⟩
  have hfs : f s ∈ Ioo (t k.castSucc) (t k.succ) :=
    ⟨affineIntervalMap_symm_apply h.1.lt h.2.1 (t k.castSucc) ▸ hf_mono hs.1,
      affineIntervalMap_symm_apply h.1.lt h.2.1 (t k.succ) ▸ hf_mono hs.2⟩
  have hs_Ioo₂ : s ∈ Ioo a₂ b₂ :=
    ⟨(affineIntervalMap_left a₁ b₁ a₂ b₂ ▸ hg_mono.monotone hac).trans_lt hs.1,
      hs.2.trans_le (affineIntervalMap_right h.1.lt a₂ b₂ ▸ hg_mono.monotone hdb)⟩
  have hC1_piece := (isBishopDifferentiableOnCompact_Icc_iff_contDiffOn
    (ht k.castSucc_lt_succ)).mp (hpieces k).1
  have hdγ₁ : HasDerivAt γ₁ (deriv γ₁ (f s)) (f s) :=
    ((hC1_piece.contDiffAt (Icc_mem_nhds hfs.1 hfs.2)).differentiableAt one_ne_zero).hasDerivAt
  have hdcomp : HasDerivAt (γ₁ ∘ f) (((b₁ - a₁) / (b₂ - a₂)) • deriv γ₁ (f s)) s :=
    hdγ₁.scomp s (hasDerivAt_affineIntervalMap a₂ b₂ a₁ b₁ s)
  have hev : γ₂ =ᶠ[𝓝 s] (γ₁ ∘ f) :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds hs_Ioo₂.1 hs_Ioo₂.2) fun u hu ↦ h.2.2 hu
  rw [hev.deriv_eq, hdcomp.deriv]
  exact smul_ne_zero (div_pos (sub_pos.mpr h.1.lt) (sub_pos.mpr h.2.1)).ne'
    ((hpieces k).2 (f s) hfs)

/-- Equivalence of paths preserves piecewise smoothness (`IsPiecewiseSmoothPath`). -/
theorem AreEquivalentPaths.isPiecewiseSmoothPath_iff (h : AreEquivalentPaths γ₁ a₁ b₁ γ₂ a₂ b₂) :
    IsPiecewiseSmoothPath γ₁ a₁ b₁ ↔ IsPiecewiseSmoothPath γ₂ a₂ b₂ :=
  ⟨h.isPiecewiseSmoothPath_imp, h.symm.isPiecewiseSmoothPath_imp⟩

private theorem AreEquivalentPaths.isPolygonalPath_imp
    (h : AreEquivalentPaths γ₁ a₁ b₁ γ₂ a₂ b₂) (hp₁ : IsPolygonalPath γ₁ a₁ b₁) :
    IsPolygonalPath γ₂ a₂ b₂ := by
  rw [isPolygonalPath_iff] at hp₁ ⊢
  obtain ⟨-, N, hN, s, hs, ha, hb, hseg⟩ := hp₁
  let f := affineIntervalMap a₂ b₂ a₁ b₁
  let g := affineIntervalMap a₁ b₁ a₂ b₂
  have hg_mono := strictMono_affineIntervalMap h.1.lt h.2.1
  have hf_mono := strictMono_affineIntervalMap h.2.1 h.1.lt
  refine ⟨h.2.1, N, hN, g ∘ s, hg_mono.comp hs, by simp [g, ha],
    by simp [g, hb, affineIntervalMap_right h.1.lt], fun i t ht ↦ ?_⟩
  simp only [Function.comp_apply] at ht ⊢
  have hsub_Icc : Icc (g (s i.castSucc)) (g (s i.succ)) ⊆ Icc a₂ b₂ :=
    Icc_subset_Icc
      (by simpa [g, ha] using hg_mono.monotone (hs.monotone (Fin.zero_le i.castSucc)))
      (by simpa [g, hb, affineIntervalMap_right h.1.lt] using
        hg_mono.monotone (hs.monotone (Fin.le_last i.succ)))
  have hlo : f (g (s i.castSucc)) = s i.castSucc := affineIntervalMap_symm_apply h.1.lt h.2.1 _
  have hhi : f (g (s i.succ)) = s i.succ := affineIntervalMap_symm_apply h.1.lt h.2.1 _
  have hft : f t ∈ Icc (s i.castSucc) (s i.succ) :=
    ⟨hlo ▸ hf_mono.monotone ht.1, hhi ▸ hf_mono.monotone ht.2⟩
  have hγ₂_lo : γ₂ (g (s i.castSucc)) = γ₁ (s i.castSucc) :=
    (h.2.2 (hsub_Icc ⟨le_rfl, (hg_mono (hs i.castSucc_lt_succ)).le⟩)).trans (congrArg γ₁ hlo)
  have hγ₂_hi : γ₂ (g (s i.succ)) = γ₁ (s i.succ) :=
    (h.2.2 (hsub_Icc ⟨(hg_mono (hs i.castSucc_lt_succ)).le, le_rfl⟩)).trans (congrArg γ₁ hhi)
  have hquot : (t - g (s i.castSucc)) / (g (s i.succ) - g (s i.castSucc)) =
      (f t - s i.castSucc) / (s i.succ - s i.castSucc) := by
    conv_lhs => rw [(affineIntervalMap_symm_apply h.2.1 h.1.lt t).symm]
    dsimp only [g]
    rw [affineIntervalMap_sub, affineIntervalMap_sub,
      mul_div_mul_left _ _ (div_ne_zero (sub_ne_zero.mpr h.2.1.ne') (sub_ne_zero.mpr h.1.lt.ne'))]
  rw [h.2.2 (hsub_Icc ht), hγ₂_lo, hγ₂_hi, hquot]
  exact hseg i (f t) hft

/-- Equivalence of paths preserves polygonality (`IsPolygonalPath`). -/
theorem AreEquivalentPaths.isPolygonalPath_iff (h : AreEquivalentPaths γ₁ a₁ b₁ γ₂ a₂ b₂) :
    IsPolygonalPath γ₁ a₁ b₁ ↔ IsPolygonalPath γ₂ a₂ b₂ :=
  ⟨h.isPolygonalPath_imp, h.symm.isPolygonalPath_imp⟩

end EquivPaths

/-! ### 3. Parameterized Jordan curves (`\textsf{J1}`, `\textsf{J2}`) and `IsJordanCurve` -/

section JordanCurve

variable {γ : ℝ → ℂ} {a b : ℝ}

/-- Condition `\textsf{J1}` on `[a, b]`: for all `t ∈ [a, b]` and `t' ∈ (a, b)` with `t ≠ t'`,
`γ t ≠ γ t'`. -/
def SatisfiesJ1 (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, ∀ t' ∈ Ioo a b, t ≠ t' → γ t ≠ γ t'

/-- Definitional equation for `SatisfiesJ1`. -/
theorem satisfiesJ1_def (γ : ℝ → ℂ) (a b : ℝ) :
    SatisfiesJ1 γ a b = (∀ t ∈ Icc a b, ∀ t' ∈ Ioo a b, t ≠ t' → γ t ≠ γ t') := by rfl

/-- Unfolded characterization of `SatisfiesJ1`. -/
theorem satisfiesJ1_iff :
    SatisfiesJ1 γ a b ↔ ∀ t ∈ Icc a b, ∀ t' ∈ Ioo a b, t ≠ t' → γ t ≠ γ t' := Iff.rfl

/-- Condition `\textsf{J1}` implies injectivity of `γ` on `(a, b)`. -/
theorem SatisfiesJ1.injOn_Ioo (h : SatisfiesJ1 γ a b) : InjOn γ (Ioo a b) :=
  fun t ht t' ht' heq ↦ by_contra fun hne ↦ h t (Ioo_subset_Icc_self ht) t' ht' hne heq

/-- Condition `\textsf{J1}` implies injectivity of `γ` on `[a, b)`. -/
theorem SatisfiesJ1.injOn_Ico (h : SatisfiesJ1 γ a b) : InjOn γ (Ico a b) :=
  fun t ht t' ht' heq ↦ by
    rcases lt_trichotomy t t' with hlt | rfl | hgt
    · exact absurd heq (h t ⟨ht.1, ht.2.le⟩ t' ⟨ht.1.trans_lt hlt, ht'.2⟩ hlt.ne)
    · rfl
    · exact absurd heq.symm (h t' ⟨ht'.1, ht'.2.le⟩ t ⟨ht'.1.trans_lt hgt, ht.2⟩ hgt.ne)

/-- Condition `\textsf{J1}` implies injectivity of `γ` on `(a, b]`. -/
theorem SatisfiesJ1.injOn_Ioc (h : SatisfiesJ1 γ a b) : InjOn γ (Ioc a b) :=
  fun t ht t' ht' heq ↦ by
    rcases lt_trichotomy t t' with hlt | rfl | hgt
    · exact absurd heq.symm (h t' ⟨ht'.1.le, ht'.2⟩ t ⟨ht.1, hlt.trans_le ht'.2⟩ hlt.ne')
    · rfl
    · exact absurd heq (h t ⟨ht.1.le, ht.2⟩ t' ⟨ht'.1, hgt.trans_le ht.2⟩ hgt.ne')

/-- Left-inverse evaluation of `Function.invFunOn γ (Set.Ioo a b)` at `γ t` for `t ∈ (a, b)`. -/
theorem SatisfiesJ1.invFunOn_Ioo_apply {t : ℝ} (h : SatisfiesJ1 γ a b) (ht : t ∈ Ioo a b) :
    Function.invFunOn γ (Ioo a b) (γ t) = t := h.injOn_Ioo.leftInvOn_invFunOn ht

/-- Left-inverse evaluation of `Function.invFunOn γ (Set.Ico a b)` at `γ t` for `t ∈ [a, b)`. -/
theorem SatisfiesJ1.invFunOn_Ico_apply {t : ℝ} (h : SatisfiesJ1 γ a b) (ht : t ∈ Ico a b) :
    Function.invFunOn γ (Ico a b) (γ t) = t := h.injOn_Ico.leftInvOn_invFunOn ht

/-- Left-inverse evaluation of `Function.invFunOn γ (Set.Ioc a b)` at `γ t` for `t ∈ (a, b]`. -/
theorem SatisfiesJ1.invFunOn_Ioc_apply {t : ℝ} (h : SatisfiesJ1 γ a b) (ht : t ∈ Ioc a b) :
    Function.invFunOn γ (Ioc a b) (γ t) = t := h.injOn_Ioc.leftInvOn_invFunOn ht

/-- Under `SatisfiesJ1`, `Function.invFunOn γ (Set.Ioo a b)` and
`Function.invFunOn γ (Set.Ico a b)` coincide on `γ '' (a, b)`. -/
theorem SatisfiesJ1.eqOn_invFunOn_Ioo_Ico (h : SatisfiesJ1 γ a b) :
    EqOn (Function.invFunOn γ (Ioo a b)) (Function.invFunOn γ (Ico a b)) (γ '' Ioo a b) := by
  rintro _ ⟨t, ht, rfl⟩
  rw [h.invFunOn_Ioo_apply ht, h.invFunOn_Ico_apply (Ioo_subset_Ico_self ht)]

/-- Under `SatisfiesJ1`, `Function.invFunOn γ (Set.Ioo a b)` and
`Function.invFunOn γ (Set.Ioc a b)` coincide on `γ '' (a, b)`. -/
theorem SatisfiesJ1.eqOn_invFunOn_Ioo_Ioc (h : SatisfiesJ1 γ a b) :
    EqOn (Function.invFunOn γ (Ioo a b)) (Function.invFunOn γ (Ioc a b)) (γ '' Ioo a b) := by
  rintro _ ⟨t, ht, rfl⟩
  rw [h.invFunOn_Ioo_apply ht, h.invFunOn_Ioc_apply (Ioo_subset_Ioc_self ht)]

/-- Condition `\textsf{J2}` on `[a, b]`: for every compact subset `K ⊆ (a, b)`, the inverse
`Function.invFunOn γ (Set.Ioo a b)` is uniformly continuous on `γ '' K`. -/
def SatisfiesJ2 (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  ∀ K : Set ℝ, K ⊆ Ioo a b → IsCompact K →
    UniformContinuousOn (Function.invFunOn γ (Ioo a b)) (γ '' K)

/-- Definitional equation for `SatisfiesJ2`. -/
theorem satisfiesJ2_def (γ : ℝ → ℂ) (a b : ℝ) :
    SatisfiesJ2 γ a b =
      (∀ K : Set ℝ, K ⊆ Ioo a b → IsCompact K →
        UniformContinuousOn (Function.invFunOn γ (Ioo a b)) (γ '' K)) := by rfl

/-- Unfolded characterization of `SatisfiesJ2`. -/
theorem satisfiesJ2_iff :
    SatisfiesJ2 γ a b ↔
      ∀ K : Set ℝ, K ⊆ Ioo a b → IsCompact K →
        UniformContinuousOn (Function.invFunOn γ (Ioo a b)) (γ '' K) := Iff.rfl

/-- A parameterized Jordan curve (simple closed curve) on `[a, b]`: a closed parameterized path
satisfying `\textsf{J1}` and `\textsf{J2}`. -/
def IsParamJordanCurve (γ : ℝ → ℂ) (a b : ℝ) : Prop :=
  IsClosedParamPath γ a b ∧ SatisfiesJ1 γ a b ∧ SatisfiesJ2 γ a b

/-- Definitional equation for `IsParamJordanCurve`. -/
theorem isParamJordanCurve_def (γ : ℝ → ℂ) (a b : ℝ) :
    IsParamJordanCurve γ a b =
      (IsClosedParamPath γ a b ∧ SatisfiesJ1 γ a b ∧ SatisfiesJ2 γ a b) := by rfl

/-- Characterization of `IsParamJordanCurve` as a closed path satisfying `\textsf{J1}` and
`\textsf{J2}`. -/
@[simp, grind =]
theorem isParamJordanCurve_iff :
    IsParamJordanCurve γ a b ↔
      IsClosedParamPath γ a b ∧ SatisfiesJ1 γ a b ∧ SatisfiesJ2 γ a b := Iff.rfl

/-- Underlying closed parameterized path of a parameterized Jordan curve. -/
theorem IsParamJordanCurve.isClosedParamPath (hγ : IsParamJordanCurve γ a b) :
    IsClosedParamPath γ a b := hγ.1

/-- Underlying parameterized path of a parameterized Jordan curve. -/
theorem IsParamJordanCurve.isParamPath (hγ : IsParamJordanCurve γ a b) : IsParamPath γ a b :=
  hγ.1.isParamPath

/-- Endpoint equality `γ a = γ b` of a parameterized Jordan curve. -/
theorem IsParamJordanCurve.eq_endpoints (hγ : IsParamJordanCurve γ a b) : γ a = γ b :=
  hγ.1.eq_endpoints

/-- Condition `\textsf{J1}` for a parameterized Jordan curve. -/
theorem IsParamJordanCurve.satisfiesJ1 (hγ : IsParamJordanCurve γ a b) : SatisfiesJ1 γ a b :=
  hγ.2.1

/-- Condition `\textsf{J2}` for a parameterized Jordan curve. -/
theorem IsParamJordanCurve.satisfiesJ2 (hγ : IsParamJordanCurve γ a b) : SatisfiesJ2 γ a b :=
  hγ.2.2

/-- A parameterized Jordan curve on `[a, b]` is injective on `[a, b)`. -/
theorem IsParamJordanCurve.injOn_Ico (hγ : IsParamJordanCurve γ a b) : InjOn γ (Ico a b) :=
  hγ.satisfiesJ1.injOn_Ico

/-- Classically (via compactness of closed subsets of `[a, b]` into the Hausdorff space `ℂ`), a
map `γ : ℝ → ℂ` is a parameterized Jordan curve on `[a, b]` if and only if it is a closed
parameterized path on `[a, b]` that is injective on `[a, b)`. -/
theorem isParamJordanCurve_iff_closed_and_injOn_Ico :
    IsParamJordanCurve γ a b ↔ IsClosedParamPath γ a b ∧ InjOn γ (Ico a b) := by
  refine ⟨fun h ↦ ⟨h.isClosedParamPath, h.injOn_Ico⟩, fun ⟨hcl, hinj⟩ ↦ ?_⟩
  have hJ1 : SatisfiesJ1 γ a b := fun t ht t' ht' hne heq ↦ by
    rcases ht.2.lt_or_eq with htb | rfl
    · exact hne (hinj ⟨ht.1, htb⟩ ⟨ht'.1.le, ht'.2⟩ heq)
    · exact ht'.1.ne (hinj ⟨le_rfl, hcl.isParamPath.lt⟩ ⟨ht'.1.le, ht'.2⟩
        (hcl.eq_endpoints.trans heq))
  exact ⟨hcl, hJ1, fun K hKsub hKcomp ↦
    uniformContinuousOn_invFunOn_of_isCompact hKsub hKcomp
      (hcl.isParamPath.continuousOn.mono (hKsub.trans Ioo_subset_Icc_self)) hJ1.injOn_Ioo⟩

/-- The carrier `pathCarrier γ a b` of any parameterized Jordan curve `γ` on `[a, b]` is a
topological Jordan curve (`TauCeti.IsJordanCurve`). -/
theorem IsParamJordanCurve.isJordanCurve_pathCarrier (hγ : IsParamJordanCurve γ a b) :
    TauCeti.IsJordanCurve (pathCarrier γ a b) := by
  rw [hγ.isParamPath.pathCarrier_eq_image]
  exact TauCeti.isJordanCurve_image_Icc hγ.isParamPath.lt hγ.isParamPath.continuousOn
    hγ.eq_endpoints hγ.injOn_Ico

/-- On a parameterized Jordan curve `γ`, if `t₀ ∈ (a, b)` and `γ t₀` is a smooth point of `γ`,
then `t₀` itself is a smooth parameter of `γ`. -/
theorem IsParamJordanCurve.isSmoothParamAt_of_isSmoothPointOf {t₀ : ℝ}
    (hγ : IsParamJordanCurve γ a b) (ht₀ : t₀ ∈ Ioo a b) (hsm : IsSmoothPointOf γ a b (γ t₀)) :
    IsSmoothParamAt γ a b t₀ := by
  obtain ⟨t, ht, heq⟩ := isSmoothPointOf_iff.mp hsm
  rwa [← hγ.satisfiesJ1.injOn_Ioo ht.mem_Ioo ht₀ heq]

end JordanCurve

/-- Equivalence of paths preserves the property of being a parameterized Jordan curve. -/
theorem AreEquivalentPaths.isParamJordanCurve_iff {γ₁ γ₂ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (h : AreEquivalentPaths γ₁ a₁ b₁ γ₂ a₂ b₂) :
    IsParamJordanCurve γ₁ a₁ b₁ ↔ IsParamJordanCurve γ₂ a₂ b₂ := by
  have himp {η₁ η₂ : ℝ → ℂ} {c₁ d₁ c₂ d₂ : ℝ}
      (heq : AreEquivalentPaths η₁ c₁ d₁ η₂ c₂ d₂)
      (hJ : IsParamJordanCurve η₁ c₁ d₁) : IsParamJordanCurve η₂ c₂ d₂ := by
    rw [isParamJordanCurve_iff_closed_and_injOn_Ico] at hJ ⊢
    refine ⟨heq.isClosedParamPath_iff.mp hJ.1, fun s hs t ht hst ↦ ?_⟩
    have hf_mono := strictMono_affineIntervalMap heq.2.1 heq.1.lt
    have hfs : affineIntervalMap c₂ d₂ c₁ d₁ s ∈ Ico c₁ d₁ :=
      ⟨le_of_eq_of_le (affineIntervalMap_left c₂ d₂ c₁ d₁).symm (hf_mono.monotone hs.1),
        lt_of_lt_of_eq (hf_mono hs.2) (affineIntervalMap_right heq.2.1 c₁ d₁)⟩
    have hft : affineIntervalMap c₂ d₂ c₁ d₁ t ∈ Ico c₁ d₁ :=
      ⟨le_of_eq_of_le (affineIntervalMap_left c₂ d₂ c₁ d₁).symm (hf_mono.monotone ht.1),
        lt_of_lt_of_eq (hf_mono ht.2) (affineIntervalMap_right heq.2.1 c₁ d₁)⟩
    rw [heq.2.2 (Ico_subset_Icc_self hs), heq.2.2 (Ico_subset_Icc_self ht)] at hst
    exact hf_mono.injective (hJ.2 hfs hft hst)
  exact ⟨himp h, himp h.symm⟩

/-- Every parameterized Jordan curve `γ` on `[a, b]` is equivalent to a parameterized Jordan curve
`γ'` on `[0, 2π]`. -/
theorem IsParamJordanCurve.exists_areEquivalentPaths_two_pi {γ : ℝ → ℂ} {a b : ℝ}
    (hγ : IsParamJordanCurve γ a b) :
    ∃ γ' : ℝ → ℂ, AreEquivalentPaths γ a b γ' 0 (2 * Real.pi) ∧
      IsParamJordanCurve γ' 0 (2 * Real.pi) := by
  let γ' : ℝ → ℂ := γ ∘ affineIntervalMap 0 (2 * Real.pi) a b
  have heq : AreEquivalentPaths γ a b γ' 0 (2 * Real.pi) :=
    ⟨hγ.isParamPath, Real.two_pi_pos, eqOn_refl _ _⟩
  exact ⟨γ', heq, heq.isParamJordanCurve_iff.mp hγ⟩

/-- The standard parameterization `t ↦ exp (t * I)` of the unit circle on `[0, 2π]` is a smooth
parameterized Jordan curve. -/
theorem isParamJordanCurve_exp_mul_I :
    IsParamJordanCurve (fun t : ℝ ↦ Complex.exp (t * Complex.I)) 0 (2 * Real.pi) ∧
      IsSmoothPath (fun t : ℝ ↦ Complex.exp (t * Complex.I)) 0 (2 * Real.pi) := by
  have heq : (fun s : ℝ ↦ Complex.exp (s * Complex.I)) =
      fun s : ℝ ↦ Complex.exp (s • Complex.I) := by
    ext s; rw [Complex.real_smul]
  have hsm : IsSmoothPath (fun t : ℝ ↦ Complex.exp (t * Complex.I)) 0 (2 * Real.pi) := by
    have hc : ContDiffOn ℝ 1 (fun s : ℝ ↦ Complex.exp (s • Complex.I)) (Icc 0 (2 * Real.pi)) := by
      fun_prop
    refine isSmoothPath_iff.mpr
      ⟨isDiffPath_iff_contDiffOn.mpr ⟨Real.two_pi_pos, heq.symm ▸ hc⟩, fun t _ ↦ ?_⟩
    have hd : HasDerivAt (fun s : ℝ ↦ Complex.exp (s • Complex.I))
        (Complex.exp (t • Complex.I) * ((1 : ℝ) • Complex.I)) t :=
      ((hasDerivAt_id' t).smul_const Complex.I).cexp
    rw [heq, hd.deriv, one_smul]
    exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero
  refine ⟨isParamJordanCurve_iff_closed_and_injOn_Ico.mpr
    ⟨isClosedParamPath_iff.mpr
      ⟨hsm.isDiffPath.isPiecewiseDiffPath.isParamPath, by simp [Complex.exp_two_pi_mul_I]⟩,
      fun s hs t ht hst ↦ ?_⟩, hsm⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hst
  have him : s = t + n * (2 * Real.pi) := by
    have h' := congrArg Complex.im hn; simpa [mul_assoc, mul_comm, mul_left_comm] using h'
  have hn0 : n = 0 := by
    have h1 : n < (1 : ℤ) := by
      exact_mod_cast (by nlinarith [hs.2, ht.1, Real.pi_pos] : (n : ℝ) < 1)
    have h2 : (-1 : ℤ) < n := by
      exact_mod_cast (by nlinarith [hs.1, ht.2, Real.pi_pos] : (-1 : ℝ) < (n : ℝ))
    omega
  simpa [hn0] using him

end Papers.arxiv_2502_09784

end

end
