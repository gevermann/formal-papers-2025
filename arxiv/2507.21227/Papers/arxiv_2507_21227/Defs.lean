module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Basic.ENNReal.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Spacetime Domains, Characteristic Regions, and Null Operators

Core spacetime intervals, characteristic triangles, slice partial derivatives, and null directional
operators `L^± = ∂_τ ± ∂_λ` for the motion of a rigid elastic rod in an expanding universe,
formalized from Simão Correia, José Natário, and Jorge Drumond Silva, *"Elastic rigid rod in an
expanding universe"*, `arXiv:2507.21227v1`.

## Main declarations

- `Papers.«arxiv-2507.21227».rodInterval`, `timeInterval`, `stripDomain`, `compactStrip`,
  `nonnegHalfPlaneStrip`: spatial interval `[0, 1]` and spacetime strip domains `[0, T) × [0, 1]`.
- `Papers.«arxiv-2507.21227».cauchyDevOn`, `cauchyDevInit`, `regionB`, `segmentL`, `cauchyDevL`:
  characteristic regions `𝒟`, `ℬ`, `ℒ`, and `𝒟'` in `(τ, λ)`-coordinates.
- `Papers.«arxiv-2507.21227».partialTauOn`, `partialLambda`, `partialTauSqOn`, `partialLambdaSq`,
  `nullPlusOn`, `nullMinusOn`: slice partial derivatives `u̇`, `u'`, `ü`, `u''` and null directional
  operators `L⁺ = ∂_τ + ∂_λ`, `L⁻ = ∂_τ - ∂_λ`.

## Source correspondence

- `Expanding_rod.tex`, Section 3 (`\label{section3}`): future Cauchy development `𝒟`
  (`\label{Domain}`) and null vector fields `L^±` (`\label{L+-}`).
- `Expanding_rod.tex`, Section 4 (`\label{section4}`): regions `ℬ` (`\label{Domain2}`),
  `ℒ`, and `𝒟'` (`\label{Domain3}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function Set Topology
open scoped ContDiff ENNReal Topology

/-! ### 1. Spacetime Domains and Characteristic Regions -/

/-- The normalized undeformed rod interval `[0, 1]`. -/
def rodInterval : Set ℝ := Set.Icc 0 1

theorem rodInterval_def : rodInterval = Set.Icc 0 1 := by rfl

@[simp]
theorem mem_rodInterval_iff {y : ℝ} : y ∈ rodInterval ↔ 0 ≤ y ∧ y ≤ 1 := by
  exact Iff.rfl

theorem zero_mem_rodInterval : (0 : ℝ) ∈ rodInterval := by
  rw [rodInterval_def]
  exact ⟨le_rfl, zero_le_one⟩

theorem one_mem_rodInterval : (1 : ℝ) ∈ rodInterval := by
  rw [rodInterval_def]
  exact ⟨zero_le_one, le_rfl⟩

theorem rodInterval_nonempty : rodInterval.Nonempty := ⟨0, zero_mem_rodInterval⟩

theorem isCompact_rodInterval : IsCompact rodInterval := by
  rw [rodInterval_def]
  exact isCompact_Icc

theorem convex_rodInterval : Convex ℝ rodInterval := by
  rw [rodInterval_def]
  exact convex_Icc 0 1

theorem uniqueDiffOn_rodInterval : UniqueDiffOn ℝ rodInterval := by
  rw [rodInterval_def]
  exact uniqueDiffOn_Icc zero_lt_one

/-- Half-open future time interval `[0, T)` for `T : ℝ≥0∞`, equal to `[0, ∞)` when `T = ⊤` and to
`[0, T₀)` when `T = ENNReal.ofReal T₀`. -/
def timeInterval (T : ℝ≥0∞) : Set ℝ := {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T}

theorem timeInterval_def (T : ℝ≥0∞) :
    timeInterval T = {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T} := by rfl

@[simp]
theorem mem_timeInterval_iff {T : ℝ≥0∞} {τ : ℝ} :
    τ ∈ timeInterval T ↔ 0 ≤ τ ∧ ENNReal.ofReal τ < T := by
  exact Iff.rfl

@[simp]
theorem timeInterval_top : timeInterval ⊤ = Set.Ici 0 := by
  ext τ
  simp [timeInterval, ENNReal.ofReal_lt_top]

@[simp]
theorem timeInterval_ofReal (t₀ : ℝ) : timeInterval (ENNReal.ofReal t₀) = Set.Ico 0 t₀ := by
  ext τ
  simp only [mem_timeInterval_iff, Set.mem_Ico]
  refine ⟨fun ⟨h0, hlt⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, hlt⟩ ↦ ⟨h0, ?_⟩⟩
  · by_contra! hle
    exact (ENNReal.ofReal_le_ofReal hle).not_gt hlt
  · exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt

theorem zero_mem_timeInterval_iff {T : ℝ≥0∞} : (0 : ℝ) ∈ timeInterval T ↔ 0 < T := by
  simp [timeInterval]

theorem timeInterval_mono {T₁ T₂ : ℝ≥0∞} (h : T₁ ≤ T₂) :
    timeInterval T₁ ⊆ timeInterval T₂ :=
  fun _ hmem ↦ by
    rw [mem_timeInterval_iff] at hmem ⊢
    exact ⟨hmem.1, lt_of_lt_of_le hmem.2 h⟩

theorem Icc_subset_timeInterval {T : ℝ≥0∞} {τ₁ : ℝ} (hτ₁ : τ₁ ∈ timeInterval T) :
    Set.Icc 0 τ₁ ⊆ timeInterval T :=
  fun _ ⟨h0, hle⟩ ↦ by
    rw [mem_timeInterval_iff] at hτ₁ ⊢
    exact ⟨h0, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hle) hτ₁.2⟩

theorem convex_timeInterval (T : ℝ≥0∞) : Convex ℝ (timeInterval T) := by
  rcases eq_or_ne T ⊤ with rfl | hne
  · rw [timeInterval_top]
    exact convex_Ici 0
  · have hT : T = ENNReal.ofReal T.toReal := (ENNReal.ofReal_toReal hne).symm
    rw [hT, timeInterval_ofReal]
    exact convex_Ico 0 T.toReal

theorem uniqueDiffOn_timeInterval {T : ℝ≥0∞} (_hT : 0 < T) :
    UniqueDiffOn ℝ (timeInterval T) := by
  rcases eq_or_ne T ⊤ with rfl | hne
  · rw [timeInterval_top]
    exact uniqueDiffOn_Ici 0
  · have hTeq : T = ENNReal.ofReal T.toReal := (ENNReal.ofReal_toReal hne).symm
    rw [hTeq, timeInterval_ofReal]
    exact uniqueDiffOn_Ico 0 T.toReal

/-- Spacetime strip `[0, T) × [0, 1]` on which a solution with lifespan `T` is defined. -/
def stripDomain (T : ℝ≥0∞) : Set (ℝ × ℝ) := timeInterval T ×ˢ rodInterval

theorem stripDomain_def (T : ℝ≥0∞) : stripDomain T = timeInterval T ×ˢ rodInterval := by rfl

@[simp]
theorem mem_stripDomain_iff {T : ℝ≥0∞} {p : ℝ × ℝ} :
    p ∈ stripDomain T ↔ p.1 ∈ timeInterval T ∧ p.2 ∈ rodInterval := by
  exact Iff.rfl

theorem stripDomain_mono {T₁ T₂ : ℝ≥0∞} (h : T₁ ≤ T₂) :
    stripDomain T₁ ⊆ stripDomain T₂ := by
  rw [stripDomain_def, stripDomain_def]
  exact Set.prod_mono (timeInterval_mono h) Subset.rfl

theorem uniqueDiffOn_stripDomain {T : ℝ≥0∞} (hT : 0 < T) :
    UniqueDiffOn ℝ (stripDomain T) := by
  rw [stripDomain_def]
  exact (uniqueDiffOn_timeInterval hT).prod uniqueDiffOn_rodInterval

/-- Compact spacetime rectangle `[τ₀, τ₁] × [0, 1]` used in local contraction arguments. -/
def compactStrip (τ₀ τ₁ : ℝ) : Set (ℝ × ℝ) := Set.Icc τ₀ τ₁ ×ˢ rodInterval

theorem compactStrip_def (τ₀ τ₁ : ℝ) :
    compactStrip τ₀ τ₁ = Set.Icc τ₀ τ₁ ×ˢ rodInterval := by rfl

@[simp]
theorem mem_compactStrip_iff {τ₀ τ₁ : ℝ} {p : ℝ × ℝ} :
    p ∈ compactStrip τ₀ τ₁ ↔ (τ₀ ≤ p.1 ∧ p.1 ≤ τ₁) ∧ p.2 ∈ rodInterval := by
  exact Iff.rfl

theorem uniqueDiffOn_compactStrip {τ₀ τ₁ : ℝ} (h : τ₀ < τ₁) :
    UniqueDiffOn ℝ (compactStrip τ₀ τ₁) := by
  rw [compactStrip_def]
  exact (uniqueDiffOn_Icc h).prod uniqueDiffOn_rodInterval

/-- Full future half-strip `[0, ∞) × [0, 1]`, equal to `stripDomain ⊤`. -/
def nonnegHalfPlaneStrip : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ rodInterval

theorem nonnegHalfPlaneStrip_def : nonnegHalfPlaneStrip = Set.Ici 0 ×ˢ rodInterval := by rfl

@[simp]
theorem stripDomain_top : stripDomain ⊤ = nonnegHalfPlaneStrip := by
  rw [stripDomain_def, timeInterval_top, nonnegHalfPlaneStrip_def]

@[simp]
theorem mem_nonnegHalfPlaneStrip_iff {p : ℝ × ℝ} :
    p ∈ nonnegHalfPlaneStrip ↔ 0 ≤ p.1 ∧ p.2 ∈ rodInterval := by
  exact Iff.rfl

/-- General future Cauchy development of the horizontal segment `{τ₀} × [a, b]` in `ℝ × ℝ`,
consisting of points `(τ, λ)` with `τ₀ ≤ τ` and `a + (τ - τ₀) ≤ λ ≤ b - (τ - τ₀)`. -/
def cauchyDevOn (τ₀ a b : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | τ₀ ≤ p.1 ∧ a + (p.1 - τ₀) ≤ p.2 ∧ p.2 ≤ b - (p.1 - τ₀)}

theorem cauchyDevOn_def (τ₀ a b : ℝ) :
    cauchyDevOn τ₀ a b =
      {p : ℝ × ℝ | τ₀ ≤ p.1 ∧ a + (p.1 - τ₀) ≤ p.2 ∧ p.2 ≤ b - (p.1 - τ₀)} := by rfl

@[simp]
theorem mem_cauchyDevOn_iff {τ₀ a b : ℝ} {p : ℝ × ℝ} :
    p ∈ cauchyDevOn τ₀ a b ↔ τ₀ ≤ p.1 ∧ a + (p.1 - τ₀) ≤ p.2 ∧ p.2 ≤ b - (p.1 - τ₀) := by
  exact Iff.rfl

/-- Future Cauchy development `𝒟 = {(τ, λ) ∈ ℝ² : 0 ≤ τ ≤ 1/2 - |λ - 1/2|}` of the initial rod
segment `{0} × [0, 1]`. -/
def cauchyDevInit : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 / 2 - |p.2 - 1 / 2|}

theorem cauchyDevInit_def :
    cauchyDevInit = {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 / 2 - |p.2 - 1 / 2|} := by rfl

theorem mem_cauchyDevInit_iff {p : ℝ × ℝ} :
    p ∈ cauchyDevInit ↔ 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.1 + p.2 ≤ 1 := by
  rw [cauchyDevInit_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, hle⟩
    have habs : |p.2 - 1 / 2| ≤ 1 / 2 - p.1 := by linarith
    rcases abs_le.mp habs with ⟨hl, hr⟩
    exact ⟨h0, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, ?_⟩
    have habs : |p.2 - 1 / 2| ≤ 1 / 2 - p.1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

theorem cauchyDevInit_eq_cauchyDevOn : cauchyDevInit = cauchyDevOn 0 0 1 := by
  ext p
  rw [mem_cauchyDevInit_iff, mem_cauchyDevOn_iff]
  constructor <;> intro ⟨h0, h1, h2⟩ <;> refine ⟨h0, by linarith, by linarith⟩

/-- Left boundary-influenced characteristic triangle
`ℬ = {(τ, λ) ∈ ℝ² : 0 ≤ λ ≤ 1/2 - |τ - 1/2|}` from Section 4. -/
def regionB : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 / 2 - |p.1 - 1 / 2|}

theorem regionB_def :
    regionB = {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1 / 2 - |p.1 - 1 / 2|} := by rfl

theorem mem_regionB_iff {p : ℝ × ℝ} :
    p ∈ regionB ↔ 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 + p.2 ≤ 1 := by
  rw [regionB_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, hle⟩
    have habs : |p.1 - 1 / 2| ≤ 1 / 2 - p.2 := by linarith
    rcases abs_le.mp habs with ⟨hl, hr⟩
    exact ⟨h0, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨h0, ?_⟩
    have habs : |p.1 - 1 / 2| ≤ 1 / 2 - p.2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

/-- Horizontal spacelike line segment
`ℒ = {(τ, λ) ∈ ℝ² : τ = 1/2 + δ ∧ 1/2 - δ - Δ ≤ λ ≤ 1/2 - δ}` inside `ℬ`. -/
def segmentL (δ Δ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 = 1 / 2 + δ ∧ 1 / 2 - δ - Δ ≤ p.2 ∧ p.2 ≤ 1 / 2 - δ}

theorem segmentL_def (δ Δ : ℝ) :
    segmentL δ Δ =
      {p : ℝ × ℝ | p.1 = 1 / 2 + δ ∧ 1 / 2 - δ - Δ ≤ p.2 ∧ p.2 ≤ 1 / 2 - δ} := by rfl

@[simp]
theorem mem_segmentL_iff {δ Δ : ℝ} {p : ℝ × ℝ} :
    p ∈ segmentL δ Δ ↔ p.1 = 1 / 2 + δ ∧ 1 / 2 - δ - Δ ≤ p.2 ∧ p.2 ≤ 1 / 2 - δ := by
  exact Iff.rfl

/-- Future Cauchy development `𝒟'` of the segment `ℒ(δ, Δ)`. -/
def cauchyDevL (δ Δ : ℝ) : Set (ℝ × ℝ) :=
  cauchyDevOn (1 / 2 + δ) (1 / 2 - δ - Δ) (1 / 2 - δ)

theorem cauchyDevL_def (δ Δ : ℝ) :
    cauchyDevL δ Δ = cauchyDevOn (1 / 2 + δ) (1 / 2 - δ - Δ) (1 / 2 - δ) := by rfl

/-! ### 2. Slice Partial Derivatives and Null Operators -/

/-- Time partial derivative `u̇(τ, λ)` taken within the time domain `J`. -/
def partialTauOn (J : Set ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  derivWithin (fun τ ↦ u (τ, p.2)) J p.1

theorem partialTauOn_def (J : Set ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialTauOn J u p = derivWithin (fun τ ↦ u (τ, p.2)) J p.1 := by rfl

/-- Spatial partial derivative `u'(τ, λ)` taken within `rodInterval = [0, 1]`. -/
def partialLambda (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  derivWithin (fun y ↦ u (p.1, y)) rodInterval p.2

theorem partialLambda_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialLambda u p = derivWithin (fun y ↦ u (p.1, y)) rodInterval p.2 := by rfl

/-- Second time partial derivative `ü(τ, λ)` taken within `J`. -/
def partialTauSqOn (J : Set ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialTauOn J (partialTauOn J u) p

theorem partialTauSqOn_def (J : Set ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialTauSqOn J u p = partialTauOn J (partialTauOn J u) p := by rfl

/-- Second spatial partial derivative `u''(τ, λ)` taken within `rodInterval = [0, 1]`. -/
def partialLambdaSq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialLambda (partialLambda u) p

theorem partialLambdaSq_def (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialLambdaSq u p = partialLambda (partialLambda u) p := by rfl

/-- Future-directed rightward null derivative `L⁺ u = u̇ + u'` within time domain `J`. -/
def nullPlusOn (J : Set ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialTauOn J u p + partialLambda u p

theorem nullPlusOn_def (J : Set ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    nullPlusOn J u p = partialTauOn J u p + partialLambda u p := by rfl

theorem nullPlusOn_eq (J : Set ℝ) (u : ℝ × ℝ → ℝ) :
    nullPlusOn J u = fun p ↦ partialTauOn J u p + partialLambda u p := by rfl

/-- Future-directed leftward null derivative `L⁻ u = u̇ - u'` within time domain `J`. -/
def nullMinusOn (J : Set ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialTauOn J u p - partialLambda u p

theorem nullMinusOn_def (J : Set ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    nullMinusOn J u p = partialTauOn J u p - partialLambda u p := by rfl

theorem nullMinusOn_eq (J : Set ℝ) (u : ℝ × ℝ → ℝ) :
    nullMinusOn J u = fun p ↦ partialTauOn J u p - partialLambda u p := by rfl

theorem add_nullPlusOn_nullMinusOn (J : Set ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    nullPlusOn J u p + nullMinusOn J u p = 2 * partialTauOn J u p := by
  rw [nullPlusOn_def, nullMinusOn_def]
  ring

theorem sub_nullPlusOn_nullMinusOn (J : Set ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    nullPlusOn J u p - nullMinusOn J u p = 2 * partialLambda u p := by
  rw [nullPlusOn_def, nullMinusOn_def]
  ring

theorem sq_nullPlusOn_add_sq_nullMinusOn (J : Set ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (nullPlusOn J u p) ^ 2 + (nullMinusOn J u p) ^ 2 =
      2 * (partialTauOn J u p ^ 2 + partialLambda u p ^ 2) := by
  rw [nullPlusOn_def, nullMinusOn_def]
  ring

/-- On `J ×ˢ rodInterval`, a `C^1` function has `partialTauOn J u p = fderivWithin ... (1, 0)`. -/
theorem partialTauOn_eq_fderivWithin {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (J ×ˢ rodInterval)) {p : ℝ × ℝ} (hp : p ∈ J ×ˢ rodInterval) :
    partialTauOn J u p = fderivWithin ℝ u (J ×ˢ rodInterval) p (1, 0) := by
  have hfd : HasFDerivWithinAt u (fderivWithin ℝ u (J ×ˢ rodInterval) p) (J ×ˢ rodInterval) p :=
    (hu.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hinl : HasDerivWithinAt (fun τ : ℝ ↦ (τ, p.2)) (1, 0) J p.1 :=
    (hasDerivAt_id p.1).hasDerivWithinAt.prodMk (hasDerivWithinAt_const p.1 J p.2)
  have hmaps : MapsTo (fun τ : ℝ ↦ (τ, p.2)) J (J ×ˢ rodInterval) := fun _ hτ ↦ ⟨hτ, hp.2⟩
  have hcomp : HasDerivWithinAt (fun τ ↦ u (τ, p.2))
      (fderivWithin ℝ u (J ×ˢ rodInterval) p (1, 0)) J p.1 := by
    simpa [Function.comp_def] using hfd.comp_hasDerivWithinAt p.1 hinl hmaps
  exact hcomp.derivWithin (hJ p.1 hp.1)

/-- On `J ×ˢ rodInterval`, a `C^1` function has `partialLambda u p = fderivWithin ... (0, 1)`. -/
theorem partialLambda_eq_fderivWithin {J : Set ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (J ×ˢ rodInterval)) {p : ℝ × ℝ} (hp : p ∈ J ×ˢ rodInterval) :
    partialLambda u p = fderivWithin ℝ u (J ×ˢ rodInterval) p (0, 1) := by
  have hfd : HasFDerivWithinAt u (fderivWithin ℝ u (J ×ˢ rodInterval) p) (J ×ˢ rodInterval) p :=
    (hu.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hinr : HasDerivWithinAt (fun y : ℝ ↦ (p.1, y)) (0, 1) rodInterval p.2 :=
    (hasDerivWithinAt_const p.2 rodInterval p.1).prodMk (hasDerivAt_id p.2).hasDerivWithinAt
  have hmaps : MapsTo (fun y : ℝ ↦ (p.1, y)) rodInterval (J ×ˢ rodInterval) :=
    fun _ hy ↦ ⟨hp.1, hy⟩
  have hcomp : HasDerivWithinAt (fun y ↦ u (p.1, y))
      (fderivWithin ℝ u (J ×ˢ rodInterval) p (0, 1)) rodInterval p.2 := by
    simpa [Function.comp_def] using hfd.comp_hasDerivWithinAt p.2 hinr hmaps
  exact hcomp.derivWithin (uniqueDiffOn_rodInterval p.2 hp.2)

theorem fderivWithin_apply_eq_partials {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (J ×ˢ rodInterval)) {p : ℝ × ℝ} (hp : p ∈ J ×ˢ rodInterval)
    (v : ℝ × ℝ) :
    fderivWithin ℝ u (J ×ˢ rodInterval) p v =
      v.1 * partialTauOn J u p + v.2 * partialLambda u p := by
  rw [partialTauOn_eq_fderivWithin hJ hu hp, partialLambda_eq_fderivWithin hu hp]
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]

theorem hasDerivWithinAt_partialTauOn {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (J ×ˢ rodInterval)) {p : ℝ × ℝ} (hp : p ∈ J ×ˢ rodInterval) :
    HasDerivWithinAt (fun τ ↦ u (τ, p.2)) (partialTauOn J u p) J p.1 := by
  rw [partialTauOn_eq_fderivWithin hJ hu hp]
  have hfd : HasFDerivWithinAt u (fderivWithin ℝ u (J ×ˢ rodInterval) p) (J ×ˢ rodInterval) p :=
    (hu.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hinl : HasDerivWithinAt (fun τ : ℝ ↦ (τ, p.2)) (1, 0) J p.1 :=
    (hasDerivAt_id p.1).hasDerivWithinAt.prodMk (hasDerivWithinAt_const p.1 J p.2)
  have hmaps : MapsTo (fun τ : ℝ ↦ (τ, p.2)) J (J ×ˢ rodInterval) := fun _ hτ ↦ ⟨hτ, hp.2⟩
  simpa [Function.comp_def] using hfd.comp_hasDerivWithinAt p.1 hinl hmaps

theorem hasDerivWithinAt_partialLambda {J : Set ℝ} {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (J ×ˢ rodInterval)) {p : ℝ × ℝ} (hp : p ∈ J ×ˢ rodInterval) :
    HasDerivWithinAt (fun y ↦ u (p.1, y)) (partialLambda u p) rodInterval p.2 := by
  rw [partialLambda_eq_fderivWithin hu hp]
  have hfd : HasFDerivWithinAt u (fderivWithin ℝ u (J ×ˢ rodInterval) p) (J ×ˢ rodInterval) p :=
    (hu.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
  have hinr : HasDerivWithinAt (fun y : ℝ ↦ (p.1, y)) (0, 1) rodInterval p.2 :=
    (hasDerivWithinAt_const p.2 rodInterval p.1).prodMk (hasDerivAt_id p.2).hasDerivWithinAt
  have hmaps : MapsTo (fun y : ℝ ↦ (p.1, y)) rodInterval (J ×ˢ rodInterval) :=
    fun _ hy ↦ ⟨hp.1, hy⟩
  simpa [Function.comp_def] using hfd.comp_hasDerivWithinAt p.2 hinr hmaps

theorem continuousOn_partialTauOn {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (J ×ˢ rodInterval)) :
    ContinuousOn (partialTauOn J u) (J ×ˢ rodInterval) := by
  have hS : UniqueDiffOn ℝ (J ×ˢ rodInterval) := hJ.prod uniqueDiffOn_rodInterval
  have hcont : ContinuousOn (fun p ↦ fderivWithin ℝ u (J ×ˢ rodInterval) p (1, 0))
      (J ×ˢ rodInterval) :=
    (hu.continuousOn_fderivWithin hS le_rfl).clm_apply continuousOn_const
  exact hcont.congr fun p hp ↦ partialTauOn_eq_fderivWithin hJ hu hp

theorem continuousOn_partialLambda {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (J ×ˢ rodInterval)) :
    ContinuousOn (partialLambda u) (J ×ˢ rodInterval) := by
  have hS : UniqueDiffOn ℝ (J ×ˢ rodInterval) := hJ.prod uniqueDiffOn_rodInterval
  have hcont : ContinuousOn (fun p ↦ fderivWithin ℝ u (J ×ˢ rodInterval) p (0, 1))
      (J ×ˢ rodInterval) :=
    (hu.continuousOn_fderivWithin hS le_rfl).clm_apply continuousOn_const
  exact hcont.congr fun p hp ↦ partialLambda_eq_fderivWithin hu hp

theorem continuousOn_nullPlusOn {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (J ×ˢ rodInterval)) :
    ContinuousOn (nullPlusOn J u) (J ×ˢ rodInterval) :=
  (continuousOn_partialTauOn hJ hu).add (continuousOn_partialLambda hJ hu)

theorem continuousOn_nullMinusOn {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {u : ℝ × ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 u (J ×ˢ rodInterval)) :
    ContinuousOn (nullMinusOn J u) (J ×ˢ rodInterval) :=
  (continuousOn_partialTauOn hJ hu).sub (continuousOn_partialLambda hJ hu)

/-- Time partial derivatives agree on sub-domains `J₁ ⊆ J₂` when both have `UniqueDiffOn`. -/
theorem partialTauOn_mono {J₁ J₂ : Set ℝ} (hJ₁ : UniqueDiffOn ℝ J₁) (hJ₂ : UniqueDiffOn ℝ J₂)
    (hsub : J₁ ⊆ J₂) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (J₂ ×ˢ rodInterval)) {p : ℝ × ℝ}
    (hp : p ∈ J₁ ×ˢ rodInterval) :
    partialTauOn J₁ u p = partialTauOn J₂ u p := by
  have hd : HasDerivWithinAt (fun τ ↦ u (τ, p.2)) (partialTauOn J₂ u p) J₁ p.1 :=
    (hasDerivWithinAt_partialTauOn hJ₂ hu ⟨hsub hp.1, hp.2⟩).mono hsub
  exact hd.derivWithin (hJ₁ p.1 hp.1)

theorem nullPlusOn_mono {J₁ J₂ : Set ℝ} (hJ₁ : UniqueDiffOn ℝ J₁) (hJ₂ : UniqueDiffOn ℝ J₂)
    (hsub : J₁ ⊆ J₂) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (J₂ ×ˢ rodInterval)) {p : ℝ × ℝ}
    (hp : p ∈ J₁ ×ˢ rodInterval) :
    nullPlusOn J₁ u p = nullPlusOn J₂ u p := by
  rw [nullPlusOn_def, nullPlusOn_def, partialTauOn_mono hJ₁ hJ₂ hsub hu hp]

theorem nullMinusOn_mono {J₁ J₂ : Set ℝ} (hJ₁ : UniqueDiffOn ℝ J₁) (hJ₂ : UniqueDiffOn ℝ J₂)
    (hsub : J₁ ⊆ J₂) {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (J₂ ×ˢ rodInterval)) {p : ℝ × ℝ}
    (hp : p ∈ J₁ ×ˢ rodInterval) :
    nullMinusOn J₁ u p = nullMinusOn J₂ u p := by
  rw [nullMinusOn_def, nullMinusOn_def, partialTauOn_mono hJ₁ hJ₂ hsub hu hp]

/-- Chain rule along a rightward characteristic `s ↦ (s, η + s)` inside `J ×ˢ rodInterval`. -/
theorem hasDerivWithinAt_along_nullPlus {J Kset : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (J ×ˢ rodInterval)) {η s : ℝ}
    (hmaps : MapsTo (fun r ↦ (r, η + r)) Kset (J ×ˢ rodInterval)) (hs : s ∈ Kset) :
    HasDerivWithinAt (fun r ↦ u (r, η + r)) (nullPlusOn J u (s, η + s)) Kset s := by
  have hp : (s, η + s) ∈ J ×ˢ rodInterval := hmaps hs
  have hfd : HasFDerivWithinAt u
      (fderivWithin ℝ u (J ×ˢ rodInterval) (s, η + s)) (J ×ˢ rodInterval) (s, η + s) :=
    (hu.differentiableOn one_ne_zero _ hp).hasFDerivWithinAt
  have hcurve : HasDerivWithinAt (fun r : ℝ ↦ (r, η + r)) (1, 1) Kset s :=
    (hasDerivAt_id s).hasDerivWithinAt.prodMk
      ((hasDerivAt_id s).const_add η).hasDerivWithinAt
  have hcomp := hfd.comp_hasDerivWithinAt s hcurve hmaps
  have hval : fderivWithin ℝ u (J ×ˢ rodInterval) (s, η + s) (1, 1) =
      nullPlusOn J u (s, η + s) := by
    rw [fderivWithin_apply_eq_partials hJ hu hp (1, 1), nullPlusOn_def]
    ring
  simpa [Function.comp_def, hval] using hcomp

/-- Chain rule along a leftward characteristic `s ↦ (s, ξ - s)` inside `J ×ˢ rodInterval`. -/
theorem hasDerivWithinAt_along_nullMinus {J Kset : Set ℝ} (hJ : UniqueDiffOn ℝ J)
    {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (J ×ˢ rodInterval)) {ξ s : ℝ}
    (hmaps : MapsTo (fun r ↦ (r, ξ - r)) Kset (J ×ˢ rodInterval)) (hs : s ∈ Kset) :
    HasDerivWithinAt (fun r ↦ u (r, ξ - r)) (nullMinusOn J u (s, ξ - s)) Kset s := by
  have hp : (s, ξ - s) ∈ J ×ˢ rodInterval := hmaps hs
  have hfd : HasFDerivWithinAt u
      (fderivWithin ℝ u (J ×ˢ rodInterval) (s, ξ - s)) (J ×ˢ rodInterval) (s, ξ - s) :=
    (hu.differentiableOn one_ne_zero _ hp).hasFDerivWithinAt
  have hsub : HasDerivAt (fun r : ℝ ↦ ξ - r) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub ξ
  have hcurve : HasDerivWithinAt (fun r : ℝ ↦ (r, ξ - r)) (1, -1) Kset s :=
    (hasDerivAt_id s).hasDerivWithinAt.prodMk hsub.hasDerivWithinAt
  have hcomp := hfd.comp_hasDerivWithinAt s hcurve hmaps
  have hval : fderivWithin ℝ u (J ×ˢ rodInterval) (s, ξ - s) (1, -1) =
      nullMinusOn J u (s, ξ - s) := by
    rw [fderivWithin_apply_eq_partials hJ hu hp (1, -1), nullMinusOn_def]
    ring
  simpa [Function.comp_def, hval] using hcomp

end Papers.arxiv_2507_21227
