module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Adela Mihai, Cihan
   Özgür, "Torqued and Anti-Torqued Vector Fields on Hyperbolic Spaces", arXiv:2504.13514,
   https://arxiv.org/abs/2504.13514. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Maps.Proper.Basic
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.RegularValue
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Submersion flow, level-set splitting, and topological non-existence obstruction

This module formalizes the Riemannian submersion, normalized gradient vector field, Escape-Lemma
completeness, global-flow level-set splitting homeomorphism, and topological non-existence
obstruction on spaces homeomorphic to a Euclidean vector space of dimension at least two under
standard Lean axioms, following Aydin, Mihai, and Özgür (`arXiv:2504.13514`).

## Main declarations

* `Papers.«arxiv-2504.13514».isRegularPoint_of_mgradient_ne_zero`,
  `Papers.«arxiv-2504.13514».isRegularValue_of_mgradient_ne_zero`, and
  `Papers.«arxiv-2504.13514».finrank_ker_mfderiv_of_mgradient_ne_zero`: nowhere-vanishing
  Riemannian gradient implies regularity at every point and value, with codimension-one kernel.
* `Papers.«arxiv-2504.13514».normalizedGradient`,
  `Papers.«arxiv-2504.13514».contMDiff_normalizedGradient`,
  `Papers.«arxiv-2504.13514».mvfderiv_normalizedGradient`, and
  `Papers.«arxiv-2504.13514».apply_integralCurve_normalizedGradient`: the smooth vector field
  `T = ‖∇f‖⁻² • ∇f` satisfies `df(T) = 1` and translates `f` at unit speed along integral curves.
* `Papers.«arxiv-2504.13514».isCompleteVectorField_normalizedGradient` and
  `Papers.«arxiv-2504.13514».apply_globalFlow_normalizedGradient`: when `f` is proper, the Escape
  Lemma forces `normalizedGradient I f` to be complete, and its global flow satisfies
  `f (φ_t p) = f p + t`.
* `Papers.«arxiv-2504.13514».levelSet`, `Papers.«arxiv-2504.13514».isCompact_levelSet`, and
  `Papers.«arxiv-2504.13514».levelSetFlowHomeomorph`: compact level sets `f ⁻¹' {f x₀}` of a
  proper function and the global-flow splitting homeomorphism `ℝ × levelSet f x₀ ≃ₜ M`.
* `Papers.«arxiv-2504.13514».isConnected_compl_ball_of_two_le_finrank`,
  `Papers.«arxiv-2504.13514».not_nonempty_prod_compact_homeomorph_of_two_le_finrank`,
  `Papers.«arxiv-2504.13514».not_exists_mgradient_ne_zero_of_isProperMap`, and
  `Papers.«arxiv-2504.13514».exists_ne_of_isProperMap_of_pos_finrank`: connectedness of ball
  complements in dimension at least two, impossibility of `ℝ × Σ ≃ₜ V` for compact nonempty `Σ`,
  and the resulting obstruction to proper smooth functions with nowhere-vanishing gradient.

## Source correspondence

* Section 4 (`Manuscript-Aydin-Mihai-Ozgur.tex`, lines 406–415, equation `local`): submersion and
  codimension-one level-set regularity from `∇f ≠ 0`, normalized gradient vector field
  `T = ‖∇f‖⁻² ∇f`, unit directional derivative `T(f) = 1`, and linear growth along integral
  curves (`apply_integralCurve_normalizedGradient`).
* Section 4 (`Manuscript-Aydin-Mihai-Ozgur.tex`, lines 416–439, equation `local2`): Escape-Lemma
  completeness (`isCompleteVectorField_normalizedGradient`), level-set return time and uniqueness
  (`globalFlow_normalizedGradient_mem_levelSet`, `eq_of_globalFlow_normalizedGradient_eq`), and
  the global-flow product splitting (`levelSetFlowHomeomorph`).
* Section 4 (`Manuscript-Aydin-Mihai-Ozgur.tex`, lines 439–442): topological impossibility of
  splitting a real vector space of dimension at least two as `ℝ × Σ` with compact `Σ`
  (`not_nonempty_prod_compact_homeomorph_of_two_le_finrank`,
  `not_exists_mgradient_ne_zero_of_isProperMap`).

## Formalization notes

* Equation `local` (`Manuscript-Aydin-Mihai-Ozgur.tex`, line 414) prints
  `T(φ_t(p)) = f(p) + t`, equating a tangent vector to a real scalar, whereas lines 431–432 use
  the intended identity `f(φ_t(p)) = f(p) + t`; this is formalized as
  `apply_integralCurve_normalizedGradient` and `apply_globalFlow_normalizedGradient`.
* See `README.md#formalization-notes`: on a noncompact Riemannian manifold, nowhere-vanishing
  gradient alone does not imply compactness of level sets or completeness of
  `normalizedGradient I f`, nor can `ℝ × Σ` be ruled out in dimension one (`Σ` a point);
  properness (`IsProperMap f`) and `2 ≤ Module.finrank ℝ V` are therefore included explicitly.
-/

public section

noncomputable section

open Bundle Filter Function Set Topology
open scoped ContDiff Manifold TauCeti

namespace Papers.arxiv_2504_13514

open TauCeti TauCeti.Manifold

/-! ### Submersion regularity and the normalized gradient vector field -/

section NormalizedGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A point where the Riemannian gradient of `f` is nonzero is a regular point of `f`. -/
theorem isRegularPoint_of_mgradient_ne_zero {f : M → ℝ} {x : M} (hx : mgradient I f x ≠ 0) :
    IsRegularPoint I 𝓘(ℝ) f x :=
  isRegularPoint_iff_mvfderiv_ne_zero.mpr (mt mgradient_eq_zero_iff.mpr hx)

/-- If the Riemannian gradient of `f` vanishes nowhere, then every real number is a regular value
of `f`. -/
theorem isRegularValue_of_mgradient_ne_zero {f : M → ℝ} (hgrad : ∀ x, mgradient I f x ≠ 0)
    (y : ℝ) : IsRegularValue I 𝓘(ℝ) f y :=
  isRegularValue_iff.mpr fun _ _ ↦ isRegularPoint_of_mgradient_ne_zero (hgrad _)

/-- At any point where `mgradient I f x ≠ 0`, the kernel of `mfderiv I 𝓘(ℝ) f x` has codimension
one in the model space `E`. -/
theorem finrank_ker_mfderiv_of_mgradient_ne_zero {f : M → ℝ} {x : M} (hx : mgradient I f x ≠ 0) :
    Module.finrank ℝ (mfderiv I 𝓘(ℝ) f x).ker = Module.finrank ℝ E - 1 := by
  have hdim := (isRegularPoint_of_mgradient_ne_zero hx).finrank_ker_mfderiv_add_finrank
  rw [Module.finrank_self] at hdim; omega

variable (I) in
/-- The normalized gradient vector field `(‖∇f(x)‖ ^ 2)⁻¹ • ∇f(x)` associated with a real-valued
function `f` on a Riemannian manifold. -/
@[nolint defsWithUnderscore]
def normalizedGradient (f : M → ℝ) (x : M) : TangentSpace I x :=
  (‖mgradient I f x‖ ^ 2)⁻¹ • mgradient I f x

/-- Pointwise evaluation formula for `normalizedGradient`. -/
@[simp]
theorem normalizedGradient_apply (f : M → ℝ) (x : M) :
    normalizedGradient I f x = (‖mgradient I f x‖ ^ 2)⁻¹ • mgradient I f x := by
  rw [normalizedGradient]

/-- Unapplied function-level formula for `normalizedGradient`. -/
theorem normalizedGradient_def (f : M → ℝ) :
    normalizedGradient I f = fun x ↦ (‖mgradient I f x‖ ^ 2)⁻¹ • mgradient I f x := by
  ext x; rw [normalizedGradient_apply]

/-- At any point where `mgradient I f x ≠ 0`, the normalized gradient is nonzero. -/
theorem normalizedGradient_ne_zero {f : M → ℝ} {x : M} (hx : mgradient I f x ≠ 0) :
    normalizedGradient I f x ≠ 0 := by
  rw [normalizedGradient_apply]
  exact smul_ne_zero (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))) hx

/-- The norm of `normalizedGradient I f x` is the reciprocal of `‖mgradient I f x‖`. -/
theorem norm_normalizedGradient (f : M → ℝ) (x : M) :
    ‖normalizedGradient I f x‖ = ‖mgradient I f x‖⁻¹ := by
  by_cases hx : mgradient I f x = 0
  · rw [normalizedGradient_apply, hx, norm_zero, smul_zero, norm_zero, inv_zero]
  · have hpos : 0 < ‖mgradient I f x‖ := norm_pos_iff.mpr hx
    rw [normalizedGradient_apply, norm_smul, norm_inv, norm_pow, Real.norm_of_nonneg hpos.le,
      sq, mul_inv, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

/-- Pairing `normalizedGradient I f x` with `mgradient I f x` gives `1` whenever the gradient at
`x` is nonzero. -/
theorem inner_normalizedGradient_mgradient {f : M → ℝ} {x : M} (hx : mgradient I f x ≠ 0) :
    inner ℝ (normalizedGradient I f x) (mgradient I f x) = 1 := by
  rw [normalizedGradient_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]

/-- The directional derivative of `f` along `normalizedGradient I f` equals `1` wherever the
gradient of `f` is nonzero. -/
theorem mvfderiv_normalizedGradient {f : M → ℝ} {x : M} (hx : mgradient I f x ≠ 0) :
    mvfderiv I f x (normalizedGradient I f x) = 1 := by
  rw [normalizedGradient_apply, map_smul, mvfderiv_apply_mgradient,
    real_inner_self_eq_norm_sq, smul_eq_mul,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))]

/-- For a smooth function `f` with nowhere-vanishing gradient on a smooth Riemannian manifold,
`normalizedGradient I f` is a smooth vector field. -/
theorem contMDiff_normalizedGradient
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f) (hgrad : ∀ x, mgradient I f x ≠ 0) :
    CMDiff (⊤ : ℕ∞) (T% (normalizedGradient I f)) := by
  have htop : ((⊤ : ℕ∞) : ℕ∞ω) + 1 = (⊤ : ℕ∞) := by
    change (((⊤ : ℕ∞) + 1 : ℕ∞) : ℕ∞ω) = (⊤ : ℕ∞); simp
  let _ : IsManifold I (((⊤ : ℕ∞) : ℕ∞ω) + 1) M := by rwa [htop]
  have hf' : ContMDiff I 𝓘(ℝ) (((⊤ : ℕ∞) : ℕ∞ω) + 1) f := by rwa [htop]
  have hsq := contMDiff_norm_sq_mgradient (I := I) (n := (⊤ : ℕ∞)) hf'
  have hmgrad := contMDiff_mgradient (I := I) (n := (⊤ : ℕ∞)) hf'
  refine ((hsq.inv₀ fun x ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hgrad x))).smul_section
    hmgrad).congr fun x ↦ ?_
  simp [normalizedGradient_apply]

/-- `C¹` regularity of `normalizedGradient I f` in the form expected by the global-flow API. -/
theorem contMDiff_one_normalizedGradient
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f) (hgrad : ∀ x, mgradient I f x ≠ 0) :
    CMDiff 1 (T% (normalizedGradient I f)) :=
  (contMDiff_normalizedGradient hf hgrad).of_le (by simp)

/-- Along any integral curve `γ` of `normalizedGradient I f` on a preconnected time set `s`, `f`
grows with unit slope: `f (γ t) = f (γ t₀) + (t - t₀)`. -/
theorem apply_integralCurve_normalizedGradient_sub {f : M → ℝ} (hgrad : ∀ x, mgradient I f x ≠ 0)
    {γ : ℝ → M} {s : Set ℝ} (hs : IsPreconnected s)
    (hγ : IsMIntegralCurveOn γ (normalizedGradient I f) s) {t₀ t : ℝ} (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) : f (γ t) = f (γ t₀) + (t - t₀) := by
  let g : ℝ → ℝ := f ∘ γ - id
  have hd (u : ℝ) (hu : u ∈ s) : HasDerivWithinAt g 0 s u := by
    have hmv := mvfderiv_normalizedGradient (hgrad (γ u))
    have hmd := mdifferentiableAt_of_mvfderiv_apply_ne_zero (by rw [hmv]; exact one_ne_zero)
    have hcomp := TauCeti.Manifold.hasDerivWithinAt_comp_curve hmd (hγ u hu)
    rw [hmv] at hcomp; simpa only [sub_self] using hcomp.sub (hasDerivWithinAt_id u s)
  have hle := (Real.convex_iff_isPreconnected.2 hs).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun _ ↦ 0) (C := 0) hd (fun _ _ ↦ by simp) ht₀ ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, g, Pi.sub_apply, comp_apply, id_eq] at hle
  linarith

/-- Along any integral curve `γ` of `normalizedGradient I f` on a preconnected time set `s`
containing `0`, `f (γ t) = f (γ 0) + t`. -/
theorem apply_integralCurve_normalizedGradient {f : M → ℝ} (hgrad : ∀ x, mgradient I f x ≠ 0)
    {γ : ℝ → M} {s : Set ℝ} (hs : IsPreconnected s) (h0 : (0 : ℝ) ∈ s)
    (hγ : IsMIntegralCurveOn γ (normalizedGradient I f) s) {t : ℝ} (ht : t ∈ s) :
    f (γ t) = f (γ 0) + t := by
  simpa using apply_integralCurve_normalizedGradient_sub hgrad hs hγ h0 ht

end NormalizedGradient

/-! ### Escape-Lemma completeness and the global-flow level-set splitting -/

section LevelSetSplitting

/-- The level set `f ⁻¹' {f x₀}` passing through `x₀`. -/
@[nolint defsWithUnderscore]
def levelSet {M : Type*} (f : M → ℝ) (x₀ : M) : Set M := f ⁻¹' {f x₀}

/-- Unapplied set-level definition of `levelSet`. -/
theorem levelSet_def {M : Type*} (f : M → ℝ) (x₀ : M) : levelSet f x₀ = f ⁻¹' {f x₀} := by
  rw [levelSet]

/-- Membership in `levelSet f x₀` means taking the same value under `f` as `x₀`. -/
@[simp]
theorem mem_levelSet_iff {M : Type*} {f : M → ℝ} {x₀ x : M} :
    x ∈ levelSet f x₀ ↔ f x = f x₀ := by
  rw [levelSet_def, mem_preimage, mem_singleton_iff]

/-- The base point `x₀` belongs to its own level set `levelSet f x₀`. -/
theorem self_mem_levelSet {M : Type*} (f : M → ℝ) (x₀ : M) : x₀ ∈ levelSet f x₀ :=
  mem_levelSet_iff.mpr rfl

/-- Every level set `levelSet f x₀` is nonempty. -/
theorem nonempty_levelSet {M : Type*} (f : M → ℝ) (x₀ : M) : (levelSet f x₀).Nonempty :=
  ⟨x₀, self_mem_levelSet f x₀⟩

/-- Every level set `levelSet f x₀` of a proper function `f : M → ℝ` is compact. -/
theorem isCompact_levelSet {M : Type*} [TopologicalSpace M] {f : M → ℝ}
    (hproper : IsProperMap f) (x₀ : M) : IsCompact (levelSet f x₀) :=
  hproper.isCompact_preimage isCompact_singleton

/-- Subtype compactness of `levelSet f x₀` for a proper function `f : M → ℝ`. -/
theorem compactSpace_levelSet {M : Type*} [TopologicalSpace M] {f : M → ℝ}
    (hproper : IsProperMap f) (x₀ : M) : CompactSpace (levelSet f x₀) :=
  isCompact_iff_compactSpace.mp (isCompact_levelSet hproper x₀)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M] [T2Space M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The global flow of `normalizedGradient I f` translates `f` linearly in time:
`f (globalFlow (normalizedGradient I f) hv hcomplete t p) = f p + t`. -/
theorem apply_globalFlow_normalizedGradient {f : M → ℝ} (hgrad : ∀ x, mgradient I f x ≠ 0)
    (hv : CMDiff 1 (T% (normalizedGradient I f)))
    (hcomplete : IsCompleteVectorField (normalizedGradient I f)) (t : ℝ) (p : M) :
    f (globalFlow (normalizedGradient I f) hv hcomplete t p) = f p + t := by
  have hγ : IsMIntegralCurveOn (fun s ↦ globalFlow (normalizedGradient I f) hv hcomplete s p)
      (normalizedGradient I f) univ :=
    (isMIntegralCurve_globalFlow hv hcomplete p).isMIntegralCurveOn univ
  have h := apply_integralCurve_normalizedGradient hgrad isPreconnected_univ (mem_univ 0) hγ
    (mem_univ t)
  rwa [Flow.map_zero_apply] at h

/-- Flowing any point `q : M` for time `f x₀ - f q` along `normalizedGradient I f` lands in the
level set `levelSet f x₀`. -/
theorem globalFlow_normalizedGradient_mem_levelSet {f : M → ℝ} (hgrad : ∀ x, mgradient I f x ≠ 0)
    (hv : CMDiff 1 (T% (normalizedGradient I f)))
    (hcomplete : IsCompleteVectorField (normalizedGradient I f)) (x₀ q : M) :
    globalFlow (normalizedGradient I f) hv hcomplete (f x₀ - f q) q ∈ levelSet f x₀ := by
  rw [mem_levelSet_iff, apply_globalFlow_normalizedGradient hgrad hv hcomplete]; ring

/-- Injectivity of the global-flow map from `ℝ × levelSet f x₀`: if two points on the same level
set flow to the same point in `M`, then both the flow times and the starting points agree. -/
theorem eq_of_globalFlow_normalizedGradient_eq {f : M → ℝ} (hgrad : ∀ x, mgradient I f x ≠ 0)
    (hv : CMDiff 1 (T% (normalizedGradient I f)))
    (hcomplete : IsCompleteVectorField (normalizedGradient I f))
    {x₀ q₁ q₂ : M} (hq₁ : q₁ ∈ levelSet f x₀) (hq₂ : q₂ ∈ levelSet f x₀) {t₁ t₂ : ℝ}
    (heq : globalFlow (normalizedGradient I f) hv hcomplete t₁ q₁ =
      globalFlow (normalizedGradient I f) hv hcomplete t₂ q₂) :
    t₁ = t₂ ∧ q₁ = q₂ := by
  have hval := congrArg f heq
  rw [apply_globalFlow_normalizedGradient hgrad hv hcomplete,
    apply_globalFlow_normalizedGradient hgrad hv hcomplete,
    mem_levelSet_iff.mp hq₁, mem_levelSet_iff.mp hq₂] at hval
  have ht : t₁ = t₂ := by linarith
  refine ⟨ht, ?_⟩
  subst ht
  let φ := globalFlow (normalizedGradient I f) hv hcomplete
  calc
    q₁ = φ (-t₁ + t₁) q₁ := by rw [neg_add_cancel, φ.map_zero_apply]
    _ = φ (-t₁) (φ t₁ q₂) := by rw [φ.map_add, heq]
    _ = q₂ := by rw [← φ.map_add, neg_add_cancel, φ.map_zero_apply]

variable [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]

/-- By the Escape Lemma, if `f : M → ℝ` is smooth, proper, and has nowhere-vanishing gradient on a
boundaryless smooth Riemannian manifold, then `normalizedGradient I f` is a complete vector
field. -/
theorem isCompleteVectorField_normalizedGradient {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f) (hgrad : ∀ x, mgradient I f x ≠ 0)
    (hproper : IsProperMap f) :
    IsCompleteVectorField (normalizedGradient I f) := by
  have hv1 : CMDiff 1 (T% (normalizedGradient I f)) := contMDiff_one_normalizedGradient hf hgrad
  rw [isCompleteVectorField_iff_maximalIntegralCurveInterval]
  intro x
  let J := maximalIntegralCurveInterval (normalizedGradient I f) x
  let γ := maximalIntegralCurve (normalizedGradient I f) x
  have h0 : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval (hv1 x)
  have hγ : IsMIntegralCurveOn γ (normalizedGradient I f) J :=
    isMIntegralCurveOn_maximalIntegralCurve hv1
  have hfγ (t : ℝ) (ht : t ∈ J) : f (γ t) = f x + t := by
    have h := apply_integralCurve_normalizedGradient hgrad
      isPreconnected_maximalIntegralCurveInterval h0 hγ ht
    rwa [show γ 0 = x from maximalIntegralCurve_zero] at h
  apply maximalIntegralCurveInterval_eq_univ_of_not_bddAbove_not_bddBelow
  · intro hbdd
    have hb : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0⟩ hbdd
    obtain ⟨a, ha_neg, hb_pos, hIoo⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isLUB hb
    have hK : IsCompact (f ⁻¹' Icc (f x) (f x + sSup J)) :=
      hproper.isCompact_preimage isCompact_Icc
    obtain ⟨t, htK, ht0, htb⟩ := ((eventually_notMem_nhdsLT_maximalIntegralCurve hv1 hb hK).and
      (Ioo_mem_nhdsLT hb_pos)).exists
    have htJ : t ∈ J := hIoo ⟨ha_neg.trans ht0, htb⟩
    exact htK ⟨by rw [hfγ t htJ]; linarith, by rw [hfγ t htJ]; linarith⟩
  · intro hbdd
    have ha : IsGLB J (sInf J) := isGLB_csInf ⟨0, h0⟩ hbdd
    obtain ⟨b, hb_pos, ha_neg, hIoo⟩ := exists_Ioo_subset_maximalIntegralCurveInterval_of_isGLB ha
    have hK : IsCompact (f ⁻¹' Icc (f x + sInf J) (f x)) :=
      hproper.isCompact_preimage isCompact_Icc
    obtain ⟨t, htK, hta, ht0⟩ := ((eventually_notMem_nhdsGT_maximalIntegralCurve hv1 ha hK).and
      (Ioo_mem_nhdsGT ha_neg)).exists
    have htJ : t ∈ J := hIoo ⟨hta, ht0.trans hb_pos⟩
    exact htK ⟨by rw [hfγ t htJ]; linarith, by rw [hfγ t htJ]; linarith⟩

/-- A proper smooth function with nowhere-vanishing gradient on a nonempty boundaryless Riemannian
manifold is surjective onto `ℝ`. -/
theorem surjective_of_mgradient_ne_zero_of_isProperMap [Nonempty M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f) (hgrad : ∀ x, mgradient I f x ≠ 0)
    (hproper : IsProperMap f) : Surjective f := by
  have hv := contMDiff_one_normalizedGradient hf hgrad
  have hcomplete := isCompleteVectorField_normalizedGradient hf hgrad hproper
  obtain ⟨x₀⟩ := ‹Nonempty M›
  intro y
  refine ⟨globalFlow (normalizedGradient I f) hv hcomplete (y - f x₀) x₀, ?_⟩
  rw [apply_globalFlow_normalizedGradient hgrad hv hcomplete]; ring

/-- Global-flow product splitting homeomorphism `ℝ × levelSet f x₀ ≃ₜ M` induced by a smooth
proper function `f : M → ℝ` with nowhere-vanishing Riemannian gradient. -/
@[nolint defsWithUnderscore]
def levelSetFlowHomeomorph {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f) (hgrad : ∀ x, mgradient I f x ≠ 0)
    (hproper : IsProperMap f) (x₀ : M) : ℝ × levelSet f x₀ ≃ₜ M := by
  let hv := contMDiff_one_normalizedGradient hf hgrad
  let hcomplete := isCompleteVectorField_normalizedGradient hf hgrad hproper
  let φ := globalFlow (normalizedGradient I f) hv hcomplete
  exact
    { toFun := fun tq ↦ φ tq.1 tq.2.1
      invFun := fun q ↦ (f q - f x₀,
        ⟨φ (f x₀ - f q) q, globalFlow_normalizedGradient_mem_levelSet hgrad hv hcomplete x₀ q⟩)
      left_inv := fun ⟨t, q, hq⟩ ↦ by
        have hfp : f (φ t q) = f x₀ + t := by
          rw [apply_globalFlow_normalizedGradient hgrad hv hcomplete, mem_levelSet_iff.mp hq]
        refine Prod.ext (by dsimp only; linarith) (Subtype.ext ?_)
        dsimp only
        rw [show f x₀ - f (φ t q) = -t by linarith, ← φ.map_add (-t) t q, neg_add_cancel,
          φ.map_zero_apply]
      right_inv := fun q ↦ by
        dsimp only
        rw [← φ.map_add (f q - f x₀) (f x₀ - f q) q, sub_add_sub_cancel, sub_self,
          φ.map_zero_apply]
      continuous_toFun := φ.continuous continuous_fst (continuous_subtype_val.comp continuous_snd)
      continuous_invFun := (hf.continuous.sub continuous_const).prodMk
        ((φ.continuous (continuous_const.sub hf.continuous) continuous_id).subtype_mk _) }

/-- Forward evaluation of `levelSetFlowHomeomorph` in terms of `maximalIntegralCurve`. -/
@[simp]
theorem levelSetFlowHomeomorph_apply {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f) (hgrad : ∀ x, mgradient I f x ≠ 0)
    (hproper : IsProperMap f) (x₀ : M) (tq : ℝ × levelSet f x₀) :
    levelSetFlowHomeomorph hf hgrad hproper x₀ tq =
      maximalIntegralCurve (normalizedGradient I f) tq.2.1 tq.1 := by
  rw [levelSetFlowHomeomorph]; exact globalFlow_apply _ _ tq.1 tq.2.1

/-- Forward evaluation of `levelSetFlowHomeomorph` in terms of `globalFlow`. -/
theorem levelSetFlowHomeomorph_apply_globalFlow {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f) (hgrad : ∀ x, mgradient I f x ≠ 0)
    (hproper : IsProperMap f) (hv : CMDiff 1 (T% (normalizedGradient I f)))
    (hcomplete : IsCompleteVectorField (normalizedGradient I f))
    (x₀ : M) (t : ℝ) (q : levelSet f x₀) :
    levelSetFlowHomeomorph hf hgrad hproper x₀ (t, q) =
      globalFlow (normalizedGradient I f) hv hcomplete t q.1 := by
  rw [levelSetFlowHomeomorph_apply, globalFlow_apply]

/-- First component of `(levelSetFlowHomeomorph hf hgrad hproper x₀).symm q`. -/
@[simp]
theorem levelSetFlowHomeomorph_symm_apply_fst {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f) (hgrad : ∀ x, mgradient I f x ≠ 0)
    (hproper : IsProperMap f) (x₀ q : M) :
    ((levelSetFlowHomeomorph hf hgrad hproper x₀).symm q).1 = f q - f x₀ := by
  rw [levelSetFlowHomeomorph]; rfl

/-- Ambient point of the second component of `(levelSetFlowHomeomorph hf hgrad hproper x₀).symm q`
in terms of `maximalIntegralCurve`. -/
@[simp]
theorem levelSetFlowHomeomorph_symm_apply_snd_coe {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f) (hgrad : ∀ x, mgradient I f x ≠ 0)
    (hproper : IsProperMap f) (x₀ q : M) :
    (((levelSetFlowHomeomorph hf hgrad hproper x₀).symm q).2 : M) =
      maximalIntegralCurve (normalizedGradient I f) q (f x₀ - f q) := by
  rw [levelSetFlowHomeomorph]; exact globalFlow_apply _ _ (f x₀ - f q) q

/-- Full inverse formula for `levelSetFlowHomeomorph` in terms of `globalFlow`. -/
theorem levelSetFlowHomeomorph_symm_apply {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f) (hgrad : ∀ x, mgradient I f x ≠ 0)
    (hproper : IsProperMap f) (hv : CMDiff 1 (T% (normalizedGradient I f)))
    (hcomplete : IsCompleteVectorField (normalizedGradient I f)) (x₀ q : M) :
    (levelSetFlowHomeomorph hf hgrad hproper x₀).symm q =
      (f q - f x₀, ⟨globalFlow (normalizedGradient I f) hv hcomplete (f x₀ - f q) q,
        globalFlow_normalizedGradient_mem_levelSet hgrad hv hcomplete x₀ q⟩) := by
  refine Prod.ext (levelSetFlowHomeomorph_symm_apply_fst hf hgrad hproper x₀ q) (Subtype.ext ?_)
  dsimp only; rw [levelSetFlowHomeomorph_symm_apply_snd_coe, globalFlow_apply]

end LevelSetSplitting

/-! ### Topological obstruction to splitting Euclidean spaces of dimension at least two -/

section TopologicalObstruction

/-- Helper extracting two unit vectors with trivial linear-combination kernel in a real normed
space of finite rank at least two. -/
private theorem exists_norm_one_pair_of_two_le_finrank
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (hdim : 2 ≤ Module.finrank ℝ V) :
    ∃ e₁ e₂ : V, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ∀ a b : ℝ, a • e₁ + b • e₂ = 0 → a = 0 ∧ b = 0 := by
  have hpos : 0 < Module.finrank ℝ V := by omega
  have _ : Module.Finite ℝ V := Module.finite_of_finrank_pos hpos
  have _ : Nontrivial V := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨u₁, hu₁⟩ := exists_ne (0 : V)
  have hspan_ne_top : (ℝ ∙ u₁) ≠ ⊤ := fun htop ↦ by
    have h1 : Module.finrank ℝ (ℝ ∙ u₁) = 1 := finrank_span_singleton hu₁
    rw [htop, finrank_top] at h1; omega
  obtain ⟨u₂, hu₂⟩ : ∃ u₂ : V, u₂ ∉ (ℝ ∙ u₁) := by
    by_contra! hall; exact hspan_ne_top (Submodule.eq_top_iff'.mpr hall)
  have hu₂0 : u₂ ≠ 0 := fun h0 ↦ hu₂ (h0 ▸ Submodule.zero_mem _)
  have he₁0 : ‖u₁‖⁻¹ • u₁ ≠ 0 := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hu₁)) hu₁
  refine ⟨‖u₁‖⁻¹ • u₁, ‖u₂‖⁻¹ • u₂, norm_smul_inv_norm hu₁, norm_smul_inv_norm hu₂0,
    fun a b hab ↦ ?_⟩
  by_cases hb : b = 0
  · subst hb; rw [zero_smul, add_zero, smul_eq_zero] at hab; exact ⟨hab.resolve_right he₁0, rfl⟩
  · exfalso
    rw [smul_smul, smul_smul] at hab
    have hc : b * ‖u₂‖⁻¹ ≠ 0 := mul_ne_zero hb (inv_ne_zero (norm_ne_zero_iff.mpr hu₂0))
    have heq : (b * ‖u₂‖⁻¹) • u₂ = (-(a * ‖u₁‖⁻¹)) • u₁ := by
      rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hab
    have hu₂_eq : u₂ = ((b * ‖u₂‖⁻¹)⁻¹ * -(a * ‖u₁‖⁻¹)) • u₁ := by
      rw [← smul_smul, ← heq, inv_smul_smul₀ hc]
    exact hu₂ (hu₂_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u₁))

/-- Spherical-projection arc connecting two norm-`R` linearly independent vectors inside the
complement of `Metric.ball 0 R`. -/
private theorem exists_isPreconnected_compl_ball_of_indep
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {R : ℝ} (hR : 0 < R) {x w : V}
    (hx : ‖x‖ = R) (hw : ‖w‖ = R) (hind : ∀ a b : ℝ, a • x + b • w = 0 → a = 0 ∧ b = 0) :
    ∃ T ⊆ (Metric.ball (0 : V) R)ᶜ, IsPreconnected T ∧ x ∈ T ∧ w ∈ T := by
  let g : ℝ → V := fun s ↦ (1 - s) • x + s • w
  have hg_ne (s : ℝ) : ‖g s‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ by
    obtain ⟨hs1, hs2⟩ := hind (1 - s) s h0; linarith
  let γ : ℝ → V := fun s ↦ (R / ‖g s‖) • g s
  have hg_cont : Continuous g := by fun_prop
  have hγ_cont : Continuous γ :=
    (continuous_const.div (continuous_norm.comp hg_cont) hg_ne).smul hg_cont
  have hγ_norm (s : ℝ) : ‖γ s‖ = R := by
    have hpos : 0 < ‖g s‖ := lt_of_le_of_ne (norm_nonneg _) (hg_ne s).symm
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hpos.le), div_mul_cancel₀ R hpos.ne']
  refine ⟨γ '' Icc (0 : ℝ) 1, ?_, isPreconnected_Icc.image γ hγ_cont.continuousOn,
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ, g, hx, div_self hR.ne']⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ, g, hw, div_self hR.ne']⟩⟩
  rintro _ ⟨s, _, rfl⟩; simp [Metric.mem_ball, dist_zero_right, hγ_norm s]

/-- In any real normed space `V` with `2 ≤ Module.finrank ℝ V`, the complement of every open ball
`Metric.ball 0 R` is connected. -/
theorem isConnected_compl_ball_of_two_le_finrank
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (hdim : 2 ≤ Module.finrank ℝ V) (R : ℝ) :
    IsConnected (Metric.ball (0 : V) R)ᶜ := by
  by_cases hR : R ≤ 0
  · rw [Metric.ball_eq_empty.mpr hR, compl_empty]; exact isConnected_univ
  push Not at hR
  obtain ⟨e₁, e₂, he₁, he₂, hind12⟩ := exists_norm_one_pair_of_two_le_finrank hdim
  let S : Set V := (Metric.ball (0 : V) R)ᶜ
  have hmem_of_norm {z : V} (hz : R ≤ ‖z‖) : z ∈ S := by
    simpa [S, Metric.mem_ball, dist_zero_right] using hz
  have hRe₁_norm : ‖R • e₁‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le, he₁, mul_one]
  have hRe₂_norm : ‖R • e₂‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le, he₂, mul_one]
  have hindR12 : ∀ a b : ℝ, a • (R • e₁) + b • (R • e₂) = 0 → a = 0 ∧ b = 0 := fun a b hab ↦ by
    rw [smul_smul, smul_smul] at hab
    obtain ⟨haR, hbR⟩ := hind12 (a * R) (b * R) hab
    exact ⟨(mul_eq_zero.mp haR).resolve_right hR.ne', (mul_eq_zero.mp hbR).resolve_right hR.ne'⟩
  obtain ⟨T₁₂, hT₁₂S, hT₁₂, hRe₂_mem, hRe₁_mem⟩ :=
    exists_isPreconnected_compl_ball_of_indep hR hRe₂_norm hRe₁_norm fun a b h ↦ by
      rw [add_comm] at h; exact (hindR12 b a h).symm
  have hreach (v : V) (hv : v ∈ S) : ∃ T ⊆ S, IsPreconnected T ∧ v ∈ T ∧ R • e₁ ∈ T := by
    have hv_norm : R ≤ ‖v‖ := by simpa [S, Metric.mem_ball, dist_zero_right] using hv
    have hv_pos : 0 < ‖v‖ := hR.trans_le hv_norm
    set v' : V := (R / ‖v‖) • v with hv'_def
    have hv'_norm : ‖v'‖ = R := by
      rw [hv'_def, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hv_pos.le),
        div_mul_cancel₀ R hv_pos.ne']
    let rad : ℝ → V := fun s ↦ ((1 - s) + s * (R / ‖v‖)) • v
    have hrad_cont : Continuous rad := by fun_prop
    have hrad_sub : rad '' Icc (0 : ℝ) 1 ⊆ S := by
      rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩; apply hmem_of_norm
      have hcoef : 0 ≤ (1 - s) + s * (R / ‖v‖) :=
        add_nonneg (sub_nonneg.mpr hs1) (mul_nonneg hs0 (div_nonneg hR.le hv_pos.le))
      have hval : ((1 - s) + s * (R / ‖v‖)) * ‖v‖ = (1 - s) * ‖v‖ + s * R := by
        rw [add_mul, mul_assoc, div_mul_cancel₀ R hv_pos.ne']
      rw [norm_smul, Real.norm_of_nonneg hcoef, hval]; nlinarith
    have hv_rad : v ∈ rad '' Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [rad]⟩
    have hv'_rad : v' ∈ rad '' Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [rad, hv'_def]⟩
    have hrad_pre : IsPreconnected (rad '' Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image rad hrad_cont.continuousOn
    by_cases hdep : ∀ a b : ℝ, a • v' + b • (R • e₁) = 0 → a = 0 ∧ b = 0
    · obtain ⟨T', hT'S, hT', hv'_T', hRe₁_T'⟩ :=
        exists_isPreconnected_compl_ball_of_indep hR hv'_norm hRe₁_norm hdep
      exact ⟨rad '' Icc 0 1 ∪ T', union_subset hrad_sub hT'S,
        hrad_pre.union' ⟨v', hv'_rad, hv'_T'⟩ hT', Or.inl hv_rad, Or.inr hRe₁_T'⟩
    · push Not at hdep
      obtain ⟨a, b, hab0, hne⟩ := hdep
      have he₁0 : e₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₁]; exact one_ne_zero)
      have ha : a ≠ 0 := by
        rintro rfl; rw [zero_smul, zero_add, smul_smul, smul_eq_zero, mul_eq_zero] at hab0
        exact hne rfl ((hab0.resolve_right he₁0).resolve_right hR.ne')
      have hv'_eq : v' = (-a⁻¹ * b * R) • e₁ := by
        have h1 : a • v' = (-(b * R)) • e₁ := by
          rw [neg_smul, ← smul_smul]; exact eq_neg_of_add_eq_zero_left hab0
        rw [← inv_smul_smul₀ ha v', h1, smul_smul]; ring_nf
      have hind2 : ∀ c d : ℝ, c • v' + d • (R • e₂) = 0 → c = 0 ∧ d = 0 := fun c d hcd ↦ by
        rw [hv'_eq, smul_smul, smul_smul] at hcd
        obtain ⟨hc1, hd1⟩ := hind12 (c * (-a⁻¹ * b * R)) (d * R) hcd
        have hc_coef : -a⁻¹ * b * R ≠ 0 := fun hzero ↦ by
          rw [hzero, zero_smul] at hv'_eq; rw [hv'_eq, norm_zero] at hv'_norm; linarith
        exact ⟨(mul_eq_zero.mp hc1).resolve_right hc_coef,
          (mul_eq_zero.mp hd1).resolve_right hR.ne'⟩
      obtain ⟨T', hT'S, hT', hv'_T', hRe₂_T'⟩ :=
        exists_isPreconnected_compl_ball_of_indep hR hv'_norm hRe₂_norm hind2
      have hT'_12 : IsPreconnected (T' ∪ T₁₂) := hT'.union' ⟨R • e₂, hRe₂_T', hRe₂_mem⟩ hT₁₂
      exact ⟨rad '' Icc 0 1 ∪ (T' ∪ T₁₂), union_subset hrad_sub (union_subset hT'S hT₁₂S),
        hrad_pre.union' ⟨v', hv'_rad, Or.inl hv'_T'⟩ hT'_12,
        Or.inl hv_rad, Or.inr (Or.inr hRe₁_mem)⟩
  refine ⟨⟨R • e₁, hmem_of_norm hRe₁_norm.ge⟩, isPreconnected_of_forall_pair fun x hx y hy ↦ ?_⟩
  obtain ⟨Tx, hTxS, hTx, hxTx, heTx⟩ := hreach x hx
  obtain ⟨Ty, hTyS, hTy, hyTy, heTy⟩ := hreach y hy
  exact ⟨Tx ∪ Ty, union_subset hTxS hTyS, Or.inl hxTx, Or.inr hyTy,
    hTx.union' ⟨R • e₁, heTx, heTy⟩ hTy⟩

/-- Helper ruling out boundedness of the image of a closed ray under `e : ℝ × S ≃ₜ V`. -/
private theorem not_subset_closedBall_ray
    {S : Type*} [TopologicalSpace S] [Nonempty S]
    {V : Type*} [NormedAddCommGroup V] [ProperSpace V]
    (e : ℝ × S ≃ₜ V) {J : Set ℝ} (hJ : IsClosed J) {R : ℝ}
    (hsub : e '' (J ×ˢ (univ : Set S)) ⊆ Metric.closedBall (0 : V) R)
    (hunb : ∀ a b : ℝ, ∃ t ∈ J, t < a ∨ b < t) : False := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  let F : Set V := e '' (J ×ˢ (univ : Set S))
  have hF : IsCompact F :=
    (isCompact_closedBall (0 : V) R).of_isClosed_subset (e.isClosedMap _ (hJ.prod isClosed_univ))
      hsub
  have himg : IsCompact ((Prod.fst ∘ e.symm) '' F) :=
    hF.image (continuous_fst.comp e.symm.continuous)
  obtain ⟨a, ha⟩ := himg.bddBelow
  obtain ⟨b, hb⟩ := himg.bddAbove
  obtain ⟨t, htJ, hlt⟩ := hunb a b
  have ht_mem : t ∈ (Prod.fst ∘ e.symm) '' F := ⟨e (t, s₀), ⟨(t, s₀), ⟨htJ, mem_univ s₀⟩, rfl⟩,
    by simp⟩
  rcases hlt with hta | hbt <;> linarith [ha ht_mem, hb ht_mem]

/-- No product `ℝ × S` with `S` compact and nonempty can be homeomorphic to a real normed vector
space `V` of finite rank at least two. -/
theorem not_nonempty_prod_compact_homeomorph_of_two_le_finrank
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (hdim : 2 ≤ Module.finrank ℝ V) :
    ¬ Nonempty (ℝ × S ≃ₜ V) := by
  rintro ⟨e⟩
  have _ : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have _ : ProperSpace V := FiniteDimensional.proper ℝ V
  let K : Set V := e '' ({(0 : ℝ)} ×ˢ (univ : Set S))
  have hK : IsCompact K := (isCompact_singleton.prod isCompact_univ).image e.continuous
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_ball (0 : V) |>.mp hK.isBounded
  let R : ℝ := max R₀ 1
  have hK_ball : K ⊆ Metric.ball (0 : V) R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  let U_neg : Set V := e '' (Iio (0 : ℝ) ×ˢ (univ : Set S))
  let U_pos : Set V := e '' (Ioi (0 : ℝ) ×ˢ (univ : Set S))
  have hU_neg : IsOpen U_neg := e.isOpenMap _ (isOpen_Iio.prod isOpen_univ)
  have hU_pos : IsOpen U_pos := e.isOpenMap _ (isOpen_Ioi.prod isOpen_univ)
  let C : Set V := (Metric.ball (0 : V) R)ᶜ
  have hC_sub : C ⊆ U_neg ∪ U_pos := fun y hy ↦ by
    have hyK : y ∉ K := fun hmem ↦ hy (hK_ball hmem)
    obtain ⟨⟨t, s⟩, rfl⟩ := e.surjective y
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact Or.inl ⟨(t, s), ⟨ht, mem_univ s⟩, rfl⟩
    · exact (hyK ⟨(0, s), ⟨rfl, mem_univ s⟩, rfl⟩).elim
    · exact Or.inr ⟨(t, s), ⟨ht, mem_univ s⟩, rfl⟩
  have hdisj : ¬ (C ∩ (U_neg ∩ U_pos)).Nonempty := by
    rintro ⟨y, _, ⟨⟨t₁, s₁⟩, ⟨ht₁, _⟩, rfl⟩, ⟨⟨t₂, s₂⟩, ⟨ht₂, _⟩, heq⟩⟩
    have ht : t₂ = t₁ := congrArg Prod.fst (e.injective heq)
    simp only [mem_Iio] at ht₁; simp only [mem_Ioi] at ht₂; linarith
  have hpre : IsPreconnected C := (isConnected_compl_ball_of_two_le_finrank hdim R).isPreconnected
  have hor : ¬ (C ∩ U_neg).Nonempty ∨ ¬ (C ∩ U_pos).Nonempty := by
    by_contra! hboth; exact hdisj (hpre U_neg U_pos hU_neg hU_pos hC_sub hboth.1 hboth.2)
  rcases hor with hneg | hpos
  · refine not_subset_closedBall_ray e isClosed_Iic (R := R) ?_ fun a _ ↦
      ⟨min (-1) (a - 1), min_le_left _ _, Or.inl (by linarith [min_le_right (-1) (a - 1)])⟩
    rintro _ ⟨⟨t, s⟩, ⟨ht, _⟩, rfl⟩; simp only [mem_Iic] at ht
    have hmem : e (t, s) ∈ U_neg := ⟨(t, s), ⟨by change t < 0; linarith, mem_univ s⟩, rfl⟩
    exact Metric.ball_subset_closedBall (by_contra fun hnot ↦ hneg ⟨e (t, s), hnot, hmem⟩)
  · refine not_subset_closedBall_ray e isClosed_Ici (R := R) ?_ fun _ b ↦
      ⟨max 1 (b + 1), le_max_left _ _, Or.inr (by linarith [le_max_right 1 (b + 1)])⟩
    rintro _ ⟨⟨t, s⟩, ⟨ht, _⟩, rfl⟩; simp only [mem_Ici] at ht
    have hmem : e (t, s) ∈ U_pos := ⟨(t, s), ⟨by change 0 < t; linarith, mem_univ s⟩, rfl⟩
    exact Metric.ball_subset_closedBall (by_contra fun hnot ↦ hpos ⟨e (t, s), hnot, hmem⟩)

section ManifoldObstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [BoundarylessManifold I M] [T2Space M]
  [IsManifold I (⊤ : ℕ∞) M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On a boundaryless smooth Riemannian manifold `M` homeomorphic to a real normed space `V` with
`2 ≤ Module.finrank ℝ V`, there is no smooth proper function `f : M → ℝ` whose Riemannian
gradient is nowhere zero. -/
theorem not_exists_mgradient_ne_zero_of_isProperMap
    (hMV : Nonempty (M ≃ₜ V)) (hdim : 2 ≤ Module.finrank ℝ V) :
    ¬ ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f ∧ IsProperMap f ∧ ∀ x, mgradient I f x ≠ 0 := by
  rintro ⟨f, hf, hproper, hgrad⟩
  obtain ⟨eMV⟩ := hMV
  let x₀ : M := eMV.symm 0
  let _ : CompactSpace (levelSet f x₀) := compactSpace_levelSet hproper x₀
  have _ : Nonempty (levelSet f x₀) := (nonempty_levelSet f x₀).to_subtype
  exact not_nonempty_prod_compact_homeomorph_of_two_le_finrank hdim
    ⟨(levelSetFlowHomeomorph hf hgrad hproper x₀).trans eMV⟩

/-- Equivalent formulation: every smooth proper function `f : M → ℝ` on a boundaryless smooth
Riemannian manifold homeomorphic to a real normed space `V` with `2 ≤ Module.finrank ℝ V` has at
least one critical point (`mgradient I f x = 0`). -/
theorem exists_mgradient_eq_zero_of_isProperMap
    (hMV : Nonempty (M ≃ₜ V)) (hdim : 2 ≤ Module.finrank ℝ V)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f) (hproper : IsProperMap f) :
    ∃ x : M, mgradient I f x = 0 := by
  by_contra! hgrad
  exact not_exists_mgradient_ne_zero_of_isProperMap hMV hdim ⟨f, hf, hproper, hgrad⟩

end ManifoldObstruction

/-- Any proper map `f : M → ℝ` on a topological space `M` homeomorphic to a real normed space `V`
with `1 ≤ Module.finrank ℝ V` is non-constant (`∃ x y : M, f x ≠ f y`), since `M` cannot be
compact. -/
theorem exists_ne_of_isProperMap_of_pos_finrank
    {M : Type*} [TopologicalSpace M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hMV : Nonempty (M ≃ₜ V)) (hdim : 1 ≤ Module.finrank ℝ V)
    {f : M → ℝ} (hproper : IsProperMap f) :
    ∃ x y : M, f x ≠ f y := by
  obtain ⟨eMV⟩ := hMV
  have _ : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let x₀ : M := eMV.symm 0
  by_contra! hconst
  have huniv : levelSet f x₀ = univ := by ext x; simp [hconst x x₀]
  have hcompM : IsCompact (univ : Set M) := huniv ▸ isCompact_levelSet hproper x₀
  have hcompV : IsCompact (univ : Set V) := by
    rw [← eMV.surjective.range_eq, ← image_univ]; exact hcompM.image eMV.continuous
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hcompV.isBounded
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let w : V := ((max R 0 + 1) / ‖v₀‖) • v₀
  have hw_le : ‖w‖ ≤ R := hR w (mem_univ w)
  have hcoef : 0 ≤ (max R 0 + 1) / ‖v₀‖ := div_nonneg (by positivity) hv₀_pos.le
  have hw_eq : ‖w‖ = max R 0 + 1 := by
    rw [norm_smul, Real.norm_of_nonneg hcoef, div_mul_cancel₀ _ hv₀_pos.ne']
  linarith [le_max_left R 0]

end TopologicalObstruction

end Papers.arxiv_2504_13514
