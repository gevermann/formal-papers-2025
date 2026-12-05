module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lane P. Hughston, Levent A. Mengütürk,
   "Martingale Projections and Quantum Decoherence", arXiv:2509.19491 (v1),
   https://arxiv.org/abs/2509.19491. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19491.PathSpace
public import Papers.arxiv_2509_19491.MartingaleProjection
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Order.Cadlag

/-!
# Path Transformation Examples and Structural Properties

This module formalizes Example 2.3 and Appendix Examples A.1–A.8 of Hughston and Mengütürk
(`arXiv:2509.19491v1`) under standard Lean axioms.

## Main declarations

- Example 2.3 (`\label{examplesimplebegin}`, Equation (6a)): `sinGaussianJumpTransformation`,
  `sinGaussianJumpTransformation_isRandomPathTransformationBetween`,
  `sinGaussianJumpTransformation_measurable`,
  `sinGaussianJumpTransformation_not_measurable_witness`.
- Example A.1: `IsPathPreservingTransformation`, `idPathTransformation`,
  `idPathTransformation_isPathPreserving`.
- Example A.2: `subWindowPath`, `IsReduciblePathTransformation`,
  `restrictionInducedTransformation`, `restrictionInducedTransformation_isReducible`.
- Example A.3: `IsInvertiblePathTransformation`, `additiveShiftTransformation`,
  `additiveShiftTransformation_isInvertible`, `affineScaleShiftTransformation`,
  `affineScaleShiftTransformation_isInvertible`.
- Example A.4: `dupireVerticalBump`,
  `dupireHorizontalStretch`, `dupireVerticalBump_horizontalStretch_not_comm`,
  `dupireVerticalBump_horizontalStretch_not_comm_witness`.
- Example A.5: `IsCommutativePathTransformations`,
  `interiorVerticalBump`, `interiorVerticalBump_horizontalStretch_comm`,
  `interiorVerticalBump_horizontalStretch_comm_witness`.
- Example A.6: `IsMetricContinuousAtTransformation`, `IsMetricContinuousTransformation`,
  `IsMetricHolderTransformation`, `IsMetricLipschitzTransformation`,
  `isMetricLipschitz_iff_holder_one`, `isMetricHolder_isContinuous`,
  `uniformSupPseudoMetricSpace`, `additiveShiftTransformation_isMetricLipschitz`.
- Example A.7: `jumpRemovalTransformation`,
  `jumpRemovalTransformation_isPathTransformationBetween`, `jumpRemovalTransformation_evalAt_jump`,
  `jumpRemovedRealPath`, `jumpRemovalTransformation_eq_jumpRemovedRealPath`,
  `jumpRemovalTransformation_continuousAt_jump`.
- Example A.8: `IsMonotonicProjection`, `infProjection_zero_isMonotonicProjection`,
  `supProjection_zero_isMonotonicProjection`, `endpointProjection_zero_isMonotonicProjection`,
  `IsMonotonicProjection.mono_of_isCadlag`.
-/

@[expose] public section

open Set Filter Topology
open scoped MeasureTheory

namespace Papers.arxiv_2509_19491

/-- Evaluate a path `lam` whose window equals `[a, b]` at a point `s` of `TimeWindow T a b`. -/
def evalAtWindow {M : Type*} {T : Set ℝ} (lam : LambdaPath M T)
    {a b : T} {hab : a ≤ b} (hw : lam.window = ⟨a, b, hab⟩) (s : TimeWindow T a b) : M :=
  (hw ▸ lam.path) s

private lemma evalAtWindow_congr {M : Type*} {T : Set ℝ} {lam₁ lam₂ : LambdaPath M T}
    (heq : lam₁ = lam₂) {a b : T} {hab : a ≤ b}
    (hw₁ : lam₁.window = ⟨a, b, hab⟩) (hw₂ : lam₂.window = ⟨a, b, hab⟩)
    (s : TimeWindow T a b) :
    evalAtWindow lam₁ hw₁ s = evalAtWindow lam₂ hw₂ s := by
  subst heq
  rfl

/-! ### Sinusoidal Process with Random Jump Time -/

section Example23

/-- Left endpoint $0 \in [0, 3\pi]$. -/
def exampleHorizonZero : Set.Icc (0 : ℝ) (3 * Real.pi) :=
  ⟨0, le_rfl, by linarith [Real.pi_pos]⟩

/-- Intermediate endpoint $\pi \in [0, 3\pi]$. -/
noncomputable def exampleHorizonPi : Set.Icc (0 : ℝ) (3 * Real.pi) :=
  ⟨Real.pi, Real.pi_nonneg, by linarith [Real.pi_pos]⟩

/-- Intermediate endpoint $2\pi \in [0, 3\pi]$. -/
noncomputable def exampleHorizonTwoPi : Set.Icc (0 : ℝ) (3 * Real.pi) :=
  ⟨2 * Real.pi, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Right endpoint $3\pi \in [0, 3\pi]$. -/
noncomputable def exampleHorizonThreePi : Set.Icc (0 : ℝ) (3 * Real.pi) :=
  ⟨3 * Real.pi, by linarith [Real.pi_pos], le_rfl⟩

theorem exampleHorizonZero_le_twoPi : exampleHorizonZero ≤ exampleHorizonTwoPi := by
  change (0 : ℝ) ≤ 2 * Real.pi
  linarith [Real.pi_pos]

theorem exampleHorizonPi_le_threePi : exampleHorizonPi ≤ exampleHorizonThreePi := by
  change Real.pi ≤ 3 * Real.pi
  linarith [Real.pi_pos]

/-- Output path segment on $[\pi, 3\pi]$ associated to `sinGaussianJumpTransformation`. -/
noncomputable def example23Segment {Ω : Type*} (ε τ : Ω → ℝ) (ω : Ω)
    (lam : LambdaPath ℝ (Set.Icc (0 : ℝ) (3 * Real.pi))) :
    SegmentPath ℝ (Set.Icc (0 : ℝ) (3 * Real.pi)) exampleHorizonPi exampleHorizonThreePi :=
  fun s ↦ by
    classical
    exact if h : lam.window =
        ⟨exampleHorizonZero, exampleHorizonTwoPi, exampleHorizonZero_le_twoPi⟩ then
      if hs : (s : ℝ) < 2 * Real.pi then
        (h ▸ lam.path) ⟨(s : ℝ), Real.pi_nonneg.trans s.2.1, le_of_lt hs, s.2.2.2⟩
      else
        (h ▸ lam.path) (TimeWindow.rightEndpoint exampleHorizonZero_le_twoPi) +
          Real.sin (s : ℝ) + ε ω * (if τ ω ≤ (s : ℝ) then 1 else 0)
    else
      0

/-- Random path transformation on $\boldsymbol{\Lambda}(\mathbb{R}, [0, 3\pi])$ sending a
$[0, 2\pi]$-path $X$ to the $[\pi, 3\pi]$-path equal to $X_t$ on $[\pi, 2\pi)$ and
$X_{2\pi} + \sin(t) + \epsilon \mathbf{1}(\tau \le t)$ on $[2\pi, 3\pi]$. -/
noncomputable def sinGaussianJumpTransformation {Ω : Type*} (ε τ : Ω → ℝ) :
    RandomPathTransformation Ω ℝ (Set.Icc (0 : ℝ) (3 * Real.pi)) :=
  fun ω lam ↦ LambdaPath.ofSegment exampleHorizonPi_le_threePi (example23Segment ε τ ω lam)

@[simp]
theorem sinGaussianJumpTransformation_window {Ω : Type*} (ε τ : Ω → ℝ) (ω : Ω)
    (lam : LambdaPath ℝ (Set.Icc (0 : ℝ) (3 * Real.pi))) :
    (sinGaussianJumpTransformation ε τ ω lam).window =
      ⟨exampleHorizonPi, exampleHorizonThreePi, exampleHorizonPi_le_threePi⟩ :=
  rfl

/-- The sinusoidal-plus-jump transformation is a random path transformation from $[0, 2\pi]$ to
$[\pi, 3\pi]$. -/
theorem sinGaussianJumpTransformation_isRandomPathTransformationBetween
    {Ω : Type*} (ε τ : Ω → ℝ) :
    IsRandomPathTransformationBetween (sinGaussianJumpTransformation ε τ)
      exampleHorizonZero exampleHorizonTwoPi exampleHorizonPi exampleHorizonThreePi :=
  ⟨exampleHorizonZero_le_twoPi, exampleHorizonPi_le_threePi, fun _ ↦
    ⟨exampleHorizonZero_le_twoPi, exampleHorizonPi_le_threePi, fun _ _ _ _ ↦ rfl⟩⟩

/-- Evaluation of `sinGaussianJumpTransformation` on a restricted process $X$ for
$t \in [\pi, 2\pi)$. -/
theorem sinGaussianJumpTransformation_restrict_of_lt_twoPi {Ω : Type*} (ε τ : Ω → ℝ)
    (X : Set.Icc (0 : ℝ) (3 * Real.pi) → Ω → ℝ) (ω : Ω)
    (s : TimeWindow (Set.Icc (0 : ℝ) (3 * Real.pi)) exampleHorizonPi exampleHorizonThreePi)
    (hs : (s : ℝ) < 2 * Real.pi) :
    (sinGaussianJumpTransformation ε τ ω
      (restrictPath (fun t ↦ X t ω) exampleHorizonZero_le_twoPi)).path s =
      X s.toHorizon ω := by
  change example23Segment ε τ ω (restrictPath (fun t ↦ X t ω) exampleHorizonZero_le_twoPi) s = _
  dsimp only [example23Segment]
  split_ifs with h1
  · rfl
  · exact absurd rfl h1

/-- Evaluation of `sinGaussianJumpTransformation` on a restricted process $X$ for
$t \in [2\pi, 3\pi]$. -/
theorem sinGaussianJumpTransformation_restrict_of_twoPi_le {Ω : Type*} (ε τ : Ω → ℝ)
    (X : Set.Icc (0 : ℝ) (3 * Real.pi) → Ω → ℝ) (ω : Ω)
    (s : TimeWindow (Set.Icc (0 : ℝ) (3 * Real.pi)) exampleHorizonPi exampleHorizonThreePi)
    (hs : 2 * Real.pi ≤ (s : ℝ)) :
    (sinGaussianJumpTransformation ε τ ω
      (restrictPath (fun t ↦ X t ω) exampleHorizonZero_le_twoPi)).path s =
      X exampleHorizonTwoPi ω + Real.sin (s : ℝ) + ε ω * (if τ ω ≤ (s : ℝ) then 1 else 0) := by
  have hnotlt : ¬ (s : ℝ) < 2 * Real.pi := not_lt.mpr hs
  change example23Segment ε τ ω (restrictPath (fun t ↦ X t ω) exampleHorizonZero_le_twoPi) s = _
  dsimp only [example23Segment]
  split_ifs with h1 <;> first | rfl | exact absurd rfl h1

/-- Specialization to $X_t = \sin(t) + W_t$ on $[2\pi, 3\pi]$, where $\sin(2\pi) = 0$. -/
theorem sinGaussianJumpTransformation_sinGaussian_of_twoPi_le {Ω : Type*} (ε τ : Ω → ℝ)
    (W : Set.Icc (0 : ℝ) (3 * Real.pi) → Ω → ℝ) (ω : Ω)
    (s : TimeWindow (Set.Icc (0 : ℝ) (3 * Real.pi)) exampleHorizonPi exampleHorizonThreePi)
    (hs : 2 * Real.pi ≤ (s : ℝ)) :
    (sinGaussianJumpTransformation ε τ ω
      (restrictPath (fun t ↦ Real.sin (t : ℝ) + W t ω) exampleHorizonZero_le_twoPi)).path s =
      W exampleHorizonTwoPi ω + Real.sin (s : ℝ) + ε ω * (if τ ω ≤ (s : ℝ) then 1 else 0) := by
  rw [sinGaussianJumpTransformation_restrict_of_twoPi_le ε τ
    (fun t ω' ↦ Real.sin (t : ℝ) + W t ω') ω s hs]
  have hsin : Real.sin (exampleHorizonTwoPi : ℝ) = 0 := Real.sin_two_pi
  rw [hsin, zero_add]

/-- For any measurable process $X$ on $[0, 3\pi]$ and measurable random variables
$\epsilon : \Omega \to \mathbb{R}$, $\tau : \Omega \to \mathbb{R}_+$, each coordinate
$Y_s(\omega)$ of `sinGaussianJumpTransformation` on $[\pi, 3\pi]$ is measurable. -/
theorem sinGaussianJumpTransformation_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : Set.Icc (0 : ℝ) (3 * Real.pi) → Ω → ℝ) (hX : ∀ t, Measurable (X t))
    (ε τ : Ω → ℝ) (hε : Measurable ε) (hτ : Measurable τ)
    (_hτ_nonneg : ∀ ω, 0 ≤ τ ω)
    (s : TimeWindow (Set.Icc (0 : ℝ) (3 * Real.pi)) exampleHorizonPi exampleHorizonThreePi) :
    Measurable (fun ω ↦ (sinGaussianJumpTransformation ε τ ω
      (restrictPath (fun t ↦ X t ω) exampleHorizonZero_le_twoPi)).path s) := by
  by_cases hs : (s : ℝ) < 2 * Real.pi
  · have heq : (fun ω ↦ (sinGaussianJumpTransformation ε τ ω
        (restrictPath (fun t ↦ X t ω) exampleHorizonZero_le_twoPi)).path s) = X s.toHorizon :=
      funext fun ω ↦ sinGaussianJumpTransformation_restrict_of_lt_twoPi ε τ X ω s hs
    rw [heq]; exact hX s.toHorizon
  · have heq : (fun ω ↦ (sinGaussianJumpTransformation ε τ ω
        (restrictPath (fun t ↦ X t ω) exampleHorizonZero_le_twoPi)).path s) =
        fun ω ↦ X exampleHorizonTwoPi ω + Real.sin (s : ℝ) +
          ε ω * (if τ ω ≤ (s : ℝ) then 1 else 0) :=
      funext fun ω ↦ sinGaussianJumpTransformation_restrict_of_twoPi_le ε τ X ω s (not_lt.mp hs)
    rw [heq]
    have hind : Measurable (fun ω ↦ if τ ω ≤ (s : ℝ) then (1 : ℝ) else 0) :=
      Measurable.ite (hτ measurableSet_Iic) measurable_const measurable_const
    exact ((hX exampleHorizonTwoPi).add measurable_const).add (hε.mul hind)

/-- Lines 201–202: even when the input path $\boldsymbol{X}_{[0,2\pi]}$ is $\mathcal{G}$-measurable
(here $\mathcal{G} = \bot$ and $X \equiv 0$), the transformed output at $3\pi$ need not be
$\mathcal{G}$-measurable when $\epsilon$ is non-constant. -/
theorem sinGaussianJumpTransformation_not_measurable_witness :
    let mG : MeasurableSpace Bool := ⊥
    let X : Set.Icc (0 : ℝ) (3 * Real.pi) → Bool → ℝ := fun _ _ ↦ 0
    let τ : Bool → ℝ := fun _ ↦ 0
    let ε : Bool → ℝ := fun b ↦ if b then 1 else 0
    (∀ t, Measurable[mG] (X t)) ∧ (∀ ω, 0 ≤ τ ω) ∧
    ¬ Measurable[mG] (fun ω ↦ (sinGaussianJumpTransformation ε τ ω
      (restrictPath (fun t ↦ X t ω) exampleHorizonZero_le_twoPi)).path
        (TimeWindow.rightEndpoint exampleHorizonPi_le_threePi)) := by
  intro mG X τ ε
  refine ⟨fun _ ↦ measurable_const, fun _ ↦ le_rfl, fun hmeas ↦ ?_⟩
  let s := TimeWindow.rightEndpoint exampleHorizonPi_le_threePi
  have hs : 2 * Real.pi ≤ (s : ℝ) := by change 2 * Real.pi ≤ 3 * Real.pi; linarith [Real.pi_pos]
  let Y : Bool → ℝ := fun ω ↦ (sinGaussianJumpTransformation ε τ ω
    (restrictPath (fun t ↦ X t ω) exampleHorizonZero_le_twoPi)).path s
  have hY_eq : ∀ ω : Bool, Y ω = ε ω := by
    intro ω
    change (sinGaussianJumpTransformation ε τ ω
      (restrictPath (fun t ↦ X t ω) exampleHorizonZero_le_twoPi)).path s = ε ω
    rw [sinGaussianJumpTransformation_restrict_of_twoPi_le ε τ X ω s hs]
    have hsin : Real.sin (s : ℝ) = 0 := by
      change Real.sin (3 * Real.pi) = 0
      rw [show (3 : ℝ) * Real.pi = ↑(3 : ℕ) * Real.pi by norm_num, Real.sin_nat_mul_pi]
    have hτs : τ ω ≤ (s : ℝ) := by change (0 : ℝ) ≤ 3 * Real.pi; linarith [Real.pi_pos]
    dsimp only [X]; rw [hsin]; split_ifs; ring
  have hpre : MeasurableSet[mG] (Y ⁻¹' {(1 : ℝ)}) := hmeas (measurableSet_singleton 1)
  rcases MeasurableSpace.measurableSet_bot_iff.mp hpre with h | h
  · have htrue : true ∈ Y ⁻¹' {(1 : ℝ)} := by
      simp only [mem_preimage, mem_singleton_iff, hY_eq]; dsimp only [ε]; simp
    rw [h] at htrue; exact htrue
  · have hfalse : false ∈ Y ⁻¹' {(1 : ℝ)} := by rw [h]; trivial
    simp only [mem_preimage, mem_singleton_iff, hY_eq] at hfalse
    dsimp only [ε] at hfalse; simp at hfalse

end Example23

/-! ### Path-Preserving, Reducible, and Invertible Path Transformations -/

section PathPreservingReducibleInvertible

/-- A deterministic path transformation $\boldsymbol{\Gamma}^{(p,r)\mapsto(p,r)}$ is
**path-preserving** on $\mathbb{T}_{[p,r]}$ ($p \le r$) if it fixes every path supported on
$\mathbb{T}_{[p,r]}$. -/
def IsPathPreservingTransformation {M : Type*} {T : Set ℝ}
    (Γ : PathTransformation M T) (p r : T) : Prop :=
  p ≤ r ∧ ∀ (lam : LambdaPath M T) (hpr : p ≤ r), lam.window = ⟨p, r, hpr⟩ → Γ lam = lam

theorem IsPathPreservingTransformation.isPathTransformationBetween {M : Type*} {T : Set ℝ}
    {Γ : PathTransformation M T} {p r : T} (h : IsPathPreservingTransformation Γ p r) :
    IsPathTransformationBetween Γ p r p r :=
  ⟨h.1, h.1, fun lam hpr _ hlam ↦ by rw [h.2 lam hpr hlam, hlam]⟩

/-- The identity path transformation on $\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T})$. -/
def idPathTransformation {M : Type*} {T : Set ℝ} : PathTransformation M T :=
  id

/-- The identity path transformation is path-preserving on $\mathbb{T}_{[p,r]}$ for every
$p \le r \in \mathbb{T}$. -/
theorem idPathTransformation_isPathPreserving {M : Type*} {T : Set ℝ} {p r : T}
    (hpr : p ≤ r) :
    IsPathPreservingTransformation (idPathTransformation : PathTransformation M T) p r :=
  ⟨hpr, fun _ _ _ ↦ rfl⟩

/-- Embed a point of a sub-window $\mathbb{T}_{[u,v]}$ into $\mathbb{T}_{[p,r]}$ when
$p \le u$ and $v \le r$. -/
def TimeWindow.castSub {T : Set ℝ} {p u v r : T} (hpu : p ≤ u) (hvr : v ≤ r)
    (w : TimeWindow T u v) : TimeWindow T p r :=
  ⟨w.1, (show (p : ℝ) ≤ (u : ℝ) from hpu).trans w.2.1,
    w.2.2.1.trans (show (v : ℝ) ≤ (r : ℝ) from hvr), w.2.2.2⟩

/-- Restrict a path on $\mathbb{T}_{[p,r]}$ to the sub-window $\mathbb{T}_{[u,v]}$ when
$p \le u \le v \le r$, leaving paths on other windows unchanged. -/
noncomputable def subWindowPath {M : Type*} {T : Set ℝ} {p u v r : T}
    (hpu : p ≤ u) (huv : u ≤ v) (hvr : v ≤ r) : PathTransformation M T :=
  fun lam ↦ by
    classical
    exact if h : lam.window = ⟨p, r, (hpu.trans huv).trans hvr⟩ then
      LambdaPath.ofSegment huv fun w ↦ (h ▸ lam.path) (w.castSub hpu hvr)
    else
      lam

theorem subWindowPath_window_of_eq {M : Type*} {T : Set ℝ} {p u v r : T}
    (hpu : p ≤ u) (huv : u ≤ v) (hvr : v ≤ r) (lam : LambdaPath M T)
    (hlam : lam.window = ⟨p, r, (hpu.trans huv).trans hvr⟩) :
    (subWindowPath hpu huv hvr lam).window = ⟨u, v, huv⟩ := by
  dsimp only [subWindowPath]
  split_ifs with h
  · rfl
  · exact absurd hlam h

theorem subWindowPath_idempotent {M : Type*} {T : Set ℝ} {p u v r : T}
    (hpu : p ≤ u) (huv : u ≤ v) (hvr : v ≤ r) (lam : LambdaPath M T)
    (hlam : lam.window = ⟨p, r, (hpu.trans huv).trans hvr⟩) :
    subWindowPath hpu huv hvr (subWindowPath hpu huv hvr lam) =
      subWindowPath hpu huv hvr lam := by
  by_cases huv_pr : (⟨u, v, huv⟩ : TimeEndpointPair T) = ⟨p, r, (hpu.trans huv).trans hvr⟩
  · have hpu_eq : p = u := (congrArg TimeEndpointPair.startTime huv_pr).symm
    have hvr_eq : v = r := congrArg TimeEndpointPair.endTime huv_pr
    subst hpu_eq; subst hvr_eq
    rcases lam with ⟨w, path⟩; dsimp only at hlam; subst hlam
    have hsub : subWindowPath hpu huv hvr ⟨⟨p, v, huv⟩, path⟩ = ⟨⟨p, v, huv⟩, path⟩ := by
      dsimp only [subWindowPath]
      split_ifs with h
      · exact LambdaPath.ext rfl (heq_of_eq (funext fun _ ↦ rfl))
      · exact absurd rfl h
    rw [hsub, hsub]
  · have hne : (subWindowPath hpu huv hvr lam).window ≠ ⟨p, r, (hpu.trans huv).trans hvr⟩ := by
      rw [subWindowPath_window_of_eq hpu huv hvr lam hlam]; exact huv_pr
    classical
    let lam' := subWindowPath hpu huv hvr lam
    change (if h : lam'.window = ⟨p, r, (hpu.trans huv).trans hvr⟩ then _ else lam') = lam'
    split_ifs with h
    · exact absurd h hne
    · rfl

/-- A path transformation $\boldsymbol{\Gamma}$ from $\mathbb{T}_{[p,r]}$ to $\mathbb{T}_{[s,t]}$
is **reducible** onto a sub-window $\mathbb{T}_{[u,v]} \subseteq \mathbb{T}_{[p,r]}$
($p \le u \le v \le r$) if it also maps $\mathbb{T}_{[u,v]}$-paths to $\mathbb{T}_{[s,t]}$-paths
and its action on any $\mathbb{T}_{[p,r]}$-path depends only on its restriction to
$\mathbb{T}_{[u,v]}$. -/
def IsReduciblePathTransformation {M : Type*} {T : Set ℝ}
    (Γ : PathTransformation M T) (p u v r s t : T)
    (hpu : p ≤ u) (huv : u ≤ v) (hvr : v ≤ r) : Prop :=
  IsPathTransformationBetween Γ p r s t ∧
  IsPathTransformationBetween Γ u v s t ∧
  ∀ (lam : LambdaPath M T),
    lam.window = ⟨p, r, (hpu.trans huv).trans hvr⟩ →
    Γ lam = Γ (subWindowPath hpu huv hvr lam)

/-- Restrict a path to $\mathbb{T}_{[u,v]}$ and then apply $\boldsymbol{\Gamma}_0$. -/
noncomputable def restrictionInducedTransformation {M : Type*} {T : Set ℝ}
    (Γ₀ : PathTransformation M T) {p u v r : T}
    (hpu : p ≤ u) (huv : u ≤ v) (hvr : v ≤ r) : PathTransformation M T :=
  fun lam ↦ Γ₀ (subWindowPath hpu huv hvr lam)

/-- Precomposing any path transformation from $\mathbb{T}_{[u,v]}$ to $\mathbb{T}_{[s,t]}$ with
sub-window restriction yields a reducible path transformation from $\mathbb{T}_{[p,r]}$ onto
$\mathbb{T}_{[u,v]}$. -/
theorem restrictionInducedTransformation_isReducible {M : Type*} {T : Set ℝ}
    {Γ₀ : PathTransformation M T} {p u v r s t : T}
    (hpu : p ≤ u) (huv : u ≤ v) (hvr : v ≤ r)
    (hΓ₀ : IsPathTransformationBetween Γ₀ u v s t) :
    IsReduciblePathTransformation
      (restrictionInducedTransformation Γ₀ hpu huv hvr) p u v r s t hpu huv hvr := by
  refine ⟨⟨(hpu.trans huv).trans hvr, hΓ₀.le_right, fun lam _ hst hlam ↦ ?_⟩,
    ⟨huv, hΓ₀.le_right, fun lam _ hst hlam ↦ ?_⟩, ?_⟩
  · exact hΓ₀.2.2 (subWindowPath hpu huv hvr lam) huv hst
      (subWindowPath_window_of_eq hpu huv hvr lam hlam)
  · by_cases huv_pr : (⟨u, v, huv⟩ : TimeEndpointPair T) = ⟨p, r, (hpu.trans huv).trans hvr⟩
    · exact hΓ₀.2.2 (subWindowPath hpu huv hvr lam) huv hst
        (subWindowPath_window_of_eq hpu huv hvr lam (hlam.trans huv_pr))
    · have hne : lam.window ≠ ⟨p, r, (hpu.trans huv).trans hvr⟩ := by rw [hlam]; exact huv_pr
      have hsub : subWindowPath hpu huv hvr lam = lam := by
        dsimp only [subWindowPath]
        split_ifs with h
        · exact absurd h hne
        · rfl
      dsimp only [restrictionInducedTransformation]; rw [hsub]; exact hΓ₀.2.2 lam huv hst hlam
  · intro lam hlam
    dsimp only [restrictionInducedTransformation]
    rw [subWindowPath_idempotent hpu huv hvr lam hlam]

/-- A path transformation $\boldsymbol{\Gamma}$ from $\mathbb{T}_{[p,r]}$ to $\mathbb{T}_{[s,t]}$
is **invertible** between $\mathbb{T}_{[p,r]}$ and $\mathbb{T}_{[s,t]}$ if there exists an
endomorphism $\boldsymbol{\Gamma}_*$ from $\mathbb{T}_{[s,t]}$ to $\mathbb{T}_{[p,r]}$ acting as a
two-sided inverse on paths supported on those windows. -/
def IsInvertiblePathTransformation {M : Type*} {T : Set ℝ}
    (Γ : PathTransformation M T) (p r s t : T) : Prop :=
  IsPathTransformationBetween Γ p r s t ∧
  ∃ Γ_inv : PathTransformation M T,
    IsPathTransformationBetween Γ_inv s t p r ∧
    (∀ (lam : LambdaPath M T) (hpr : p ≤ r), lam.window = ⟨p, r, hpr⟩ → Γ_inv (Γ lam) = lam) ∧
    (∀ (lam : LambdaPath M T) (hst : s ≤ t), lam.window = ⟨s, t, hst⟩ → Γ (Γ_inv lam) = lam)

/-- Additive shift transformation adding a deterministic drift $c_s$ at every time $s$. -/
def additiveShiftTransformation {M : Type*} [AddGroup M] {T : Set ℝ} (c : T → M) :
    PathTransformation M T :=
  fun lam ↦ ⟨lam.window, fun s ↦ lam.path s + c s.toHorizon⟩

/-- Every additive shift transformation is invertible on $\mathbb{T}_{[p,r]}$ ($p \le r$) with
inverse given by shifting by $-c$. -/
theorem additiveShiftTransformation_isInvertible {M : Type*} [AddGroup M] {T : Set ℝ}
    (c : T → M) {p r : T} (hpr : p ≤ r) :
    IsInvertiblePathTransformation (additiveShiftTransformation c) p r p r := by
  refine ⟨⟨hpr, hpr, fun _ _ _ hlam ↦ hlam⟩, additiveShiftTransformation (fun t ↦ -c t),
    ⟨hpr, hpr, fun _ _ _ hlam ↦ hlam⟩, ?_, ?_⟩
  · intro lam _ _; exact LambdaPath.ext rfl (heq_of_eq (funext fun s ↦ by
      simp [additiveShiftTransformation]))
  · intro lam _ _; exact LambdaPath.ext rfl (heq_of_eq (funext fun s ↦ by
      simp [additiveShiftTransformation]))

/-- Pointwise affine scaling and shift $x_s \mapsto a x_s + c_s$ on real-valued paths. -/
def affineScaleShiftTransformation {T : Set ℝ} (a : ℝ) (c : T → ℝ) :
    PathTransformation ℝ T :=
  fun lam ↦ ⟨lam.window, fun s ↦ a * lam.path s + c s.toHorizon⟩

/-- For $a \neq 0$, the affine path transformation $x_s \mapsto a x_s + c_s$ is invertible on
$\mathbb{T}_{[p,r]}$ ($p \le r$) with inverse $y_s \mapsto a^{-1} y_s - a^{-1} c_s$. -/
theorem affineScaleShiftTransformation_isInvertible {T : Set ℝ}
    {a : ℝ} (ha : a ≠ 0) (c : T → ℝ) {p r : T} (hpr : p ≤ r) :
    IsInvertiblePathTransformation (affineScaleShiftTransformation a c) p r p r := by
  refine ⟨⟨hpr, hpr, fun _ _ _ hlam ↦ hlam⟩,
    affineScaleShiftTransformation a⁻¹ (fun t ↦ -a⁻¹ * c t),
    ⟨hpr, hpr, fun _ _ _ hlam ↦ hlam⟩, ?_, ?_⟩
  · intro lam _ _; refine LambdaPath.ext rfl (heq_of_eq (funext fun s ↦ ?_))
    dsimp only [affineScaleShiftTransformation]; field_simp; ring
  · intro lam _ _; refine LambdaPath.ext rfl (heq_of_eq (funext fun s ↦ ?_))
    dsimp only [affineScaleShiftTransformation]; field_simp; ring

end PathPreservingReducibleInvertible

/-! ### Dupire Vertical Bump and Horizontal Stretch Operations -/

section FunctionalItoOperations

/-- Dupire vertical bump on $\mathbb{T}_{[u,t]}$: adds $\epsilon$ at the right endpoint $s = t$
and leaves $s \in [u, t)$ unchanged. -/
noncomputable def dupireVerticalBump {T : Set ℝ} (ε : ℝ) (u t : T) : PathTransformation ℝ T :=
  fun lam ↦
    ⟨lam.window, fun s ↦ by
      classical
      exact if lam.window.startTime = u ∧ lam.window.endTime = t ∧ (s : ℝ) = (t : ℝ) then
        lam.path s + ε
      else
        lam.path s⟩

theorem dupireVerticalBump_isPathTransformationBetween {T : Set ℝ} (ε : ℝ) {u t : T}
    (hut : u ≤ t) :
    IsPathTransformationBetween (dupireVerticalBump ε u t) u t u t :=
  ⟨hut, hut, fun _ _ _ hlam ↦ hlam⟩

/-- Dupire horizontal stretch from $\mathbb{T}_{[u,t]}$ to $\mathbb{T}_{[u, t_\alpha]}$
($t_\alpha = t + \alpha$): agrees with $X_s$ for $s \in [u, t]$ and clamps to $X_t$ for
$s \in (t, t_\alpha]$. -/
noncomputable def dupireHorizontalStretch {T : Set ℝ} (α : ℝ) (u t tα : T) :
    PathTransformation ℝ T :=
  fun lam ↦ by
    classical
    exact if h : ∃ (hut : u ≤ t) (httα : t ≤ tα),
        (tα : ℝ) = (t : ℝ) + α ∧ lam.window = ⟨u, t, hut⟩ then
      let hut := h.choose
      let httα := h.choose_spec.choose
      let hw := h.choose_spec.choose_spec.2
      LambdaPath.ofSegment (hut.trans httα) fun s ↦
        if hs : (s : ℝ) ≤ (t : ℝ) then
          (hw ▸ lam.path) ⟨s.1, s.2.1, hs, s.2.2.2⟩
        else
          (hw ▸ lam.path) (TimeWindow.rightEndpoint hut)
    else
      lam

theorem dupireHorizontalStretch_window_of_eq {T : Set ℝ} {α : ℝ} {u t tα : T}
    (hut : u ≤ t) (httα : t ≤ tα) (htα : (tα : ℝ) = (t : ℝ) + α)
    (lam : LambdaPath ℝ T) (hlam : lam.window = ⟨u, t, hut⟩) :
    (dupireHorizontalStretch α u t tα lam).window = ⟨u, tα, hut.trans httα⟩ := by
  have hcond : ∃ (hut' : u ≤ t) (httα' : t ≤ tα),
      (tα : ℝ) = (t : ℝ) + α ∧ lam.window = ⟨u, t, hut'⟩ :=
    ⟨hut, httα, htα, hlam⟩
  dsimp only [dupireHorizontalStretch]
  split_ifs
  rfl

theorem dupireHorizontalStretch_isPathTransformationBetween {T : Set ℝ}
    {α : ℝ} {u t tα : T} (hut : u ≤ t) (httα : t ≤ tα) (htα : (tα : ℝ) = (t : ℝ) + α) :
    IsPathTransformationBetween (dupireHorizontalStretch α u t tα) u t u tα :=
  ⟨hut, hut.trans httα, fun lam hut' _ hlam ↦
    dupireHorizontalStretch_window_of_eq hut' httα htα lam hlam⟩

private lemma dupireVerticalBump_eval {T : Set ℝ} (ε : ℝ) {u t : T} (hut : u ≤ t)
    (lam : LambdaPath ℝ T) (hlam : lam.window = ⟨u, t, hut⟩) (s : TimeWindow T u t) :
    evalAtWindow (dupireVerticalBump ε u t lam) hlam s =
      if (s : ℝ) = (t : ℝ) then evalAtWindow lam hlam s + ε else evalAtWindow lam hlam s := by
  rcases lam with ⟨w, path⟩; dsimp only at hlam; subst hlam
  dsimp only [evalAtWindow, dupireVerticalBump]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd h1.2.2 h2
  · exact absurd ⟨rfl, rfl, h3⟩ h1
  · rfl

private lemma dupireHorizontalStretch_eval {T : Set ℝ} {α : ℝ} {u t tα : T}
    (hut : u ≤ t) (httα : t ≤ tα) (htα : (tα : ℝ) = (t : ℝ) + α)
    (lam : LambdaPath ℝ T) (hlam : lam.window = ⟨u, t, hut⟩)
    (hw : (dupireHorizontalStretch α u t tα lam).window = ⟨u, tα, hut.trans httα⟩)
    (s : TimeWindow T u tα) :
    evalAtWindow (dupireHorizontalStretch α u t tα lam) hw s =
      if hs : (s : ℝ) ≤ (t : ℝ) then
        evalAtWindow lam hlam ⟨s.1, s.2.1, hs, s.2.2.2⟩
      else
        evalAtWindow lam hlam (TimeWindow.rightEndpoint hut) := by
  have hcond : ∃ (hut' : u ≤ t) (httα' : t ≤ tα),
      (tα : ℝ) = (t : ℝ) + α ∧ lam.window = ⟨u, t, hut'⟩ := ⟨hut, httα, htα, hlam⟩
  have hdef : dupireHorizontalStretch α u t tα lam =
      LambdaPath.ofSegment (hut.trans httα) fun s' ↦ by
        classical
        exact if hs : (s' : ℝ) ≤ (t : ℝ) then
          evalAtWindow lam hlam ⟨s'.1, s'.2.1, hs, s'.2.2.2⟩
        else evalAtWindow lam hlam (TimeWindow.rightEndpoint hut) := by
    dsimp only [dupireHorizontalStretch]; split_ifs; rfl
  exact evalAtWindow_congr hdef hw rfl s

/-- Non-commutativity of Dupire's vertical bump and horizontal stretch: for $\epsilon > 0$ and
$u \le t < t_\alpha$ ($t_\alpha = t + \alpha$), stretching then bumping differs at $s = t$ from
bumping then stretching ($X_t + \epsilon \neq X_t$). -/
theorem dupireVerticalBump_horizontalStretch_not_comm {T : Set ℝ}
    {ε α : ℝ} (hε : 0 < ε) {u t tα : T}
    (hut : u ≤ t) (httα : t < tα) (htα : (tα : ℝ) = (t : ℝ) + α)
    (lam : LambdaPath ℝ T) (hlam : lam.window = ⟨u, t, hut⟩) :
    (dupireHorizontalStretch α u t tα ∘ dupireVerticalBump ε u t) lam ≠
      (dupireVerticalBump ε u tα ∘ dupireHorizontalStretch α u t tα) lam := by
  intro heq; dsimp only [Function.comp_apply] at heq
  have hutα : u ≤ tα := hut.trans (le_of_lt httα)
  have hhs_w := dupireHorizontalStretch_window_of_eq hut (le_of_lt httα) htα lam hlam
  have hlhs_w := dupireHorizontalStretch_window_of_eq hut (le_of_lt httα) htα
    (dupireVerticalBump ε u t lam) hlam
  let s_t : TimeWindow T u tα := ⟨(t : ℝ), hut, le_of_lt httα, t.2⟩
  have hval_eq := evalAtWindow_congr heq hlhs_w hhs_w s_t
  have hpt : (⟨s_t.1, s_t.2.1, le_rfl, s_t.2.2.2⟩ : TimeWindow T u t) =
      TimeWindow.rightEndpoint hut := Subtype.ext rfl
  have hlhs : evalAtWindow (dupireHorizontalStretch α u t tα (dupireVerticalBump ε u t lam))
      hlhs_w s_t = evalAtWindow lam hlam (TimeWindow.rightEndpoint hut) + ε := by
    rw [dupireHorizontalStretch_eval hut (le_of_lt httα) htα (dupireVerticalBump ε u t lam)
      hlam hlhs_w s_t]
    split_ifs with hs
    · rw [hpt, dupireVerticalBump_eval ε hut lam hlam]
      split_ifs with heq_t
      · rfl
      · exact absurd rfl heq_t
    · exact absurd le_rfl hs
  have hrhs : evalAtWindow (dupireVerticalBump ε u tα (dupireHorizontalStretch α u t tα lam))
      hhs_w s_t = evalAtWindow lam hlam (TimeWindow.rightEndpoint hut) := by
    rw [dupireVerticalBump_eval ε hutα (dupireHorizontalStretch α u t tα lam) hhs_w s_t,
      dupireHorizontalStretch_eval hut (le_of_lt httα) htα lam hlam hhs_w s_t]
    split_ifs with heq_tα
    · exact absurd heq_tα (ne_of_lt (httα : (t : ℝ) < (tα : ℝ)))
    · exact absurd heq_tα (ne_of_lt (httα : (t : ℝ) < (tα : ℝ)))
    · rw [hpt]
    · rfl
  rw [hlhs, hrhs] at hval_eq; linarith

/-- Two path transformations $\boldsymbol{\Gamma}_1, \boldsymbol{\Gamma}_2$ commute on
$\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T})$ if
$\boldsymbol{\Gamma}_1 \circ \boldsymbol{\Gamma}_2 =
\boldsymbol{\Gamma}_2 \circ \boldsymbol{\Gamma}_1$. -/
def IsCommutativePathTransformations {M : Type*} {T : Set ℝ}
    (Γ₁ Γ₂ : PathTransformation M T) : Prop :=
  Γ₁ ∘ Γ₂ = Γ₂ ∘ Γ₁

theorem isCommutativePathTransformations_iff {M : Type*} {T : Set ℝ}
    (Γ₁ Γ₂ : PathTransformation M T) :
    IsCommutativePathTransformations Γ₁ Γ₂ ↔ ∀ lam, Γ₁ (Γ₂ lam) = Γ₂ (Γ₁ lam) :=
  ⟨fun h lam ↦ congrFun h lam, fun h ↦ funext h⟩

/-- Concrete non-commutativity witness for Dupire's vertical bump and horizontal stretch on
$\mathbb{T} = [0, 2]$ with $u = 0$, $t = 1$, $t_\alpha = 2$, $\epsilon = \alpha = 1$. -/
theorem dupireVerticalBump_horizontalStretch_not_comm_witness :
    let T : Set ℝ := Set.Icc (0 : ℝ) 2
    let u : T := ⟨0, by dsimp [T]; norm_num⟩
    let t : T := ⟨1, by dsimp [T]; norm_num⟩
    let tα : T := ⟨2, by dsimp [T]; norm_num⟩
    let lam : LambdaPath ℝ T :=
      restrictPath (fun _ ↦ (0 : ℝ)) (show u ≤ t by change (0 : ℝ) ≤ 1; norm_num)
    ¬ IsCommutativePathTransformations
        (dupireHorizontalStretch 1 u t tα) (dupireVerticalBump 1 u t) ∧
      (dupireHorizontalStretch 1 u t tα ∘ dupireVerticalBump 1 u t) lam ≠
        (dupireVerticalBump 1 u tα ∘ dupireHorizontalStretch 1 u t tα) lam := by
  intro T u t tα lam
  have hut : u ≤ t := by change (0 : ℝ) ≤ 1; norm_num
  have httα : t < tα := by change (1 : ℝ) < 2; norm_num
  have htα : (tα : ℝ) = (t : ℝ) + 1 := by change (2 : ℝ) = 1 + 1; norm_num
  refine ⟨fun hcomm ↦ ?_, dupireVerticalBump_horizontalStretch_not_comm
    (by norm_num : (0 : ℝ) < 1) hut httα htα lam rfl⟩
  have heq := congrFun hcomm lam; dsimp only [Function.comp_apply] at heq
  have hutα : u ≤ tα := hut.trans (le_of_lt httα)
  have hhs_w := dupireHorizontalStretch_window_of_eq hut (le_of_lt httα) htα lam rfl
  have hlhs_w := dupireHorizontalStretch_window_of_eq hut (le_of_lt httα) htα
    (dupireVerticalBump 1 u t lam) rfl
  let s_t : TimeWindow T u tα := ⟨(t : ℝ), hut, le_of_lt httα, t.2⟩
  have hval := evalAtWindow_congr heq hlhs_w hhs_w s_t
  have hlhs : evalAtWindow (dupireHorizontalStretch 1 u t tα (dupireVerticalBump 1 u t lam))
      hlhs_w s_t = 1 := by
    rw [dupireHorizontalStretch_eval hut (le_of_lt httα) htα
      (dupireVerticalBump 1 u t lam) rfl hlhs_w s_t]
    split_ifs with hs
    · have hpt : (⟨s_t.1, s_t.2.1, hs, s_t.2.2.2⟩ : TimeWindow T u t) =
          TimeWindow.rightEndpoint hut := Subtype.ext rfl
      rw [hpt, dupireVerticalBump_eval 1 hut lam rfl]
      split_ifs with ht
      · change (0 : ℝ) + 1 = 1; ring
      · exact absurd rfl ht
    · exact absurd le_rfl hs
  have hrhs : evalAtWindow (dupireVerticalBump 1 u t (dupireHorizontalStretch 1 u t tα lam))
      hhs_w s_t = 0 := by
    have hno : dupireVerticalBump 1 u t (dupireHorizontalStretch 1 u t tα lam) =
        dupireHorizontalStretch 1 u t tα lam := by
      rcases hlam' : dupireHorizontalStretch 1 u t tα lam with ⟨w', p'⟩
      have hw' : w' = ⟨u, tα, hutα⟩ := (congrArg LambdaPath.window hlam').symm.trans hhs_w
      subst hw'
      refine LambdaPath.ext rfl (heq_of_eq (funext fun s' ↦ ?_))
      dsimp only [dupireVerticalBump]
      split_ifs with hc
      · exfalso; have h21 : (2 : ℝ) = 1 := congrArg (Subtype.val : T → ℝ) hc.2.1; norm_num at h21
      · rfl
    rw [evalAtWindow_congr hno hhs_w hhs_w s_t,
      dupireHorizontalStretch_eval hut (le_of_lt httα) htα lam rfl hhs_w s_t]
    split_ifs <;> rfl
  rw [hlhs, hrhs] at hval; norm_num at hval

/-- Modified vertical bump $\hat{\boldsymbol{\Gamma}}_\epsilon$ adding $\epsilon$ at an
interior time $\tau^* \in (u, t)$ rather than at the right endpoint $t$. -/
noncomputable def interiorVerticalBump {T : Set ℝ} (ε : ℝ) (u t τStar : T) :
    PathTransformation ℝ T :=
  fun lam ↦
    ⟨lam.window, fun s ↦ by
      classical
      exact if u < τStar ∧ τStar < t ∧ lam.window.startTime = u ∧ lam.window.endTime = t ∧
          (s : ℝ) = (τStar : ℝ) then
        lam.path s + ε
      else
        lam.path s⟩

theorem interiorVerticalBump_isPathTransformationBetween {T : Set ℝ}
    (ε : ℝ) {u t : T} (hut : u ≤ t) (τStar : T) :
    IsPathTransformationBetween (interiorVerticalBump ε u t τStar) u t u t :=
  ⟨hut, hut, fun _ _ _ hlam ↦ hlam⟩

private lemma interiorVerticalBump_eval {T : Set ℝ} (ε : ℝ) {u t τStar : T}
    (huτ : u < τStar) (hτt : τStar < t) (lam : LambdaPath ℝ T)
    (hlam : lam.window = ⟨u, t, (le_of_lt huτ).trans (le_of_lt hτt)⟩)
    (s : TimeWindow T u t) :
    evalAtWindow (interiorVerticalBump ε u t τStar lam) hlam s =
      if (s : ℝ) = (τStar : ℝ) then evalAtWindow lam hlam s + ε else evalAtWindow lam hlam s := by
  rcases lam with ⟨w, path⟩; dsimp only at hlam; subst hlam
  dsimp only [evalAtWindow, interiorVerticalBump]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd h1.2.2.2.2 h2
  · exact absurd ⟨huτ, hτt, rfl, rfl, h3⟩ h1
  · rfl

/-- Commutativity of an interior vertical bump at $\tau^* \in (u, t)$ with Dupire's horizontal
stretch from $\mathbb{T}_{[u,t]}$ to $\mathbb{T}_{[u, t_\alpha]}$ when $t < t_\alpha$. -/
theorem interiorVerticalBump_horizontalStretch_comm {T : Set ℝ}
    (ε α : ℝ) {u t tα τStar : T}
    (huτ : u < τStar) (hτt : τStar < t) (httα : t < tα) (htα : (tα : ℝ) = (t : ℝ) + α)
    (lam : LambdaPath ℝ T)
    (hlam : lam.window = ⟨u, t, (le_of_lt huτ).trans (le_of_lt hτt)⟩) :
    (dupireHorizontalStretch α u t tα ∘ interiorVerticalBump ε u t τStar) lam =
      (interiorVerticalBump ε u tα τStar ∘ dupireHorizontalStretch α u t tα) lam := by
  dsimp only [Function.comp_apply]
  have hut : u ≤ t := (le_of_lt huτ).trans (le_of_lt hτt)
  have hτtα : τStar < tα := hτt.trans httα
  have hutα : u ≤ tα := hut.trans (le_of_lt httα)
  have hhs_w := dupireHorizontalStretch_window_of_eq hut (le_of_lt httα) htα lam hlam
  have hlhs_w := dupireHorizontalStretch_window_of_eq hut (le_of_lt httα) htα
    (interiorVerticalBump ε u t τStar lam) hlam
  rcases lhs_def : dupireHorizontalStretch α u t tα (interiorVerticalBump ε u t τStar lam) with
    ⟨wl, pl⟩
  rcases rhs_def : interiorVerticalBump ε u tα τStar (dupireHorizontalStretch α u t tα lam) with
    ⟨wr, pr⟩
  have hwl : wl = ⟨u, tα, hutα⟩ := by rw [← hlhs_w, lhs_def]
  have hwr : wr = ⟨u, tα, hutα⟩ := (congrArg LambdaPath.window rhs_def).symm.trans hhs_w
  subst hwl; subst hwr
  refine LambdaPath.ext rfl (heq_of_eq (funext fun s ↦ ?_))
  have hpl : pl s =
      evalAtWindow (dupireHorizontalStretch α u t tα (interiorVerticalBump ε u t τStar lam))
        hlhs_w s := (evalAtWindow_congr lhs_def hlhs_w rfl s).symm
  have hpr : pr s =
      evalAtWindow (interiorVerticalBump ε u tα τStar (dupireHorizontalStretch α u t tα lam))
        hhs_w s := (evalAtWindow_congr rhs_def hhs_w rfl s).symm
  change pl s = pr s
  rw [hpl, hpr,
    dupireHorizontalStretch_eval hut (le_of_lt httα) htα
      (interiorVerticalBump ε u t τStar lam) hlam hlhs_w s,
    interiorVerticalBump_eval ε huτ hτtα (dupireHorizontalStretch α u t tα lam) hhs_w s,
    dupireHorizontalStretch_eval hut (le_of_lt httα) htα lam hlam hhs_w s]
  by_cases hs_le : (s : ℝ) ≤ (t : ℝ)
  · split_ifs
    all_goals
      rw [interiorVerticalBump_eval ε huτ hτt lam hlam ⟨s.1, s.2.1, hs_le, s.2.2.2⟩]
      split_ifs <;> first | rfl | exact absurd ‹_› ‹¬ _›
  · have hs_gt : (t : ℝ) < (s : ℝ) := lt_of_not_ge hs_le
    have hs_ne : (s : ℝ) ≠ (τStar : ℝ) := ne_of_gt (lt_trans hτt hs_gt)
    have ht_ne : ((TimeWindow.rightEndpoint hut : TimeWindow T u t) : ℝ) ≠ (τStar : ℝ) :=
      ne_of_gt hτt
    split_ifs <;> first
      | exact absurd ‹_› hs_le
      | (rw [interiorVerticalBump_eval ε huτ hτt lam hlam (TimeWindow.rightEndpoint hut)]
         split_ifs <;> first | rfl | exact absurd ‹_› ht_ne)

/-- Concrete commutativity witness for an interior vertical bump at $\tau^* = 1/2$ and Dupire's
horizontal stretch on $\mathbb{T} = [0, 2]$ with $u = 0$, $t = 1$, $t_\alpha = 2$. -/
theorem interiorVerticalBump_horizontalStretch_comm_witness :
    let T : Set ℝ := Set.Icc (0 : ℝ) 2
    let u : T := ⟨0, by dsimp [T]; norm_num⟩
    let τStar : T := ⟨1 / 2, by dsimp [T]; norm_num⟩
    let t : T := ⟨1, by dsimp [T]; norm_num⟩
    let tα : T := ⟨2, by dsimp [T]; norm_num⟩
    let lam : LambdaPath ℝ T :=
      restrictPath (fun _ ↦ (0 : ℝ)) (show u ≤ t by change (0 : ℝ) ≤ 1; norm_num)
    (dupireHorizontalStretch 1 u t tα ∘ interiorVerticalBump 1 u t τStar) lam =
      (interiorVerticalBump 1 u tα τStar ∘ dupireHorizontalStretch 1 u t tα) lam := by
  intro T u τStar t tα lam
  exact interiorVerticalBump_horizontalStretch_comm 1 1 (by change (0 : ℝ) < 1 / 2; norm_num)
    (by change (1 / 2 : ℝ) < 1; norm_num) (by change (1 : ℝ) < 2; norm_num)
    (by change (2 : ℝ) = 1 + 1; norm_num) lam rfl

end FunctionalItoOperations

/-! ### Metric Continuity, Jump Removal, and Monotonic Projections -/

section MetricJumpAndMonotonic

/-- Continuity of a path transformation $\boldsymbol{\Gamma}$ at a path
$\boldsymbol{X}_{\mathbb{T}_{[p,r]}}$ with respect to two `PseudoMetricSpace` structures
$m_1, m_2$ on $\boldsymbol{\Lambda}(\mathbb{M}, \mathbb{T})$. -/
def IsMetricContinuousAtTransformation {M : Type*} {T : Set ℝ}
    (m₁ m₂ : PseudoMetricSpace (LambdaPath M T))
    (Γ : PathTransformation M T) (p r : T) (lam : LambdaPath M T) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (lam' : LambdaPath M T) (hpr : p ≤ r), lam'.window = ⟨p, r, hpr⟩ →
      @dist (LambdaPath M T) m₁.toDist lam lam' < δ →
      @dist (LambdaPath M T) m₂.toDist (Γ lam) (Γ lam') < ε

/-- Metric continuity of $\boldsymbol{\Gamma}$ across all paths supported on
$\mathbb{T}_{[p,r]}$ ($p \le r$). -/
def IsMetricContinuousTransformation {M : Type*} {T : Set ℝ}
    (m₁ m₂ : PseudoMetricSpace (LambdaPath M T))
    (Γ : PathTransformation M T) (p r : T) : Prop :=
  p ≤ r ∧
  ∀ (lam : LambdaPath M T) (hpr : p ≤ r), lam.window = ⟨p, r, hpr⟩ →
    IsMetricContinuousAtTransformation m₁ m₂ Γ p r lam

/-- Hölder continuity of $\boldsymbol{\Gamma}$ on $\mathbb{T}_{[p,r]}$ ($p \le r$) with
exponent $\alpha$ and constant $K$. -/
def IsMetricHolderTransformation {M : Type*} {T : Set ℝ}
    (m₁ m₂ : PseudoMetricSpace (LambdaPath M T))
    (Γ : PathTransformation M T) (p r : T) (α K : ℝ) : Prop :=
  p ≤ r ∧
  ∀ (lam lam' : LambdaPath M T) (hpr : p ≤ r),
    lam.window = ⟨p, r, hpr⟩ → lam'.window = ⟨p, r, hpr⟩ →
    @dist (LambdaPath M T) m₂.toDist (Γ lam) (Γ lam') ≤
      K * (@dist (LambdaPath M T) m₁.toDist lam lam') ^ α

/-- Lipschitz continuity of $\boldsymbol{\Gamma}$ on $\mathbb{T}_{[p,r]}$ ($p \le r$) with
constant $K$. -/
def IsMetricLipschitzTransformation {M : Type*} {T : Set ℝ}
    (m₁ m₂ : PseudoMetricSpace (LambdaPath M T))
    (Γ : PathTransformation M T) (p r : T) (K : ℝ) : Prop :=
  p ≤ r ∧
  ∀ (lam lam' : LambdaPath M T) (hpr : p ≤ r),
    lam.window = ⟨p, r, hpr⟩ → lam'.window = ⟨p, r, hpr⟩ →
    @dist (LambdaPath M T) m₂.toDist (Γ lam) (Γ lam') ≤
      K * @dist (LambdaPath M T) m₁.toDist lam lam'

/-- Lipschitz continuity coincides with Hölder continuity of exponent $\alpha = 1$. -/
theorem isMetricLipschitz_iff_holder_one {M : Type*} {T : Set ℝ}
    (m₁ m₂ : PseudoMetricSpace (LambdaPath M T))
    (Γ : PathTransformation M T) (p r : T) (K : ℝ) :
    IsMetricLipschitzTransformation m₁ m₂ Γ p r K ↔
      IsMetricHolderTransformation m₁ m₂ Γ p r 1 K := by
  simp [IsMetricLipschitzTransformation, IsMetricHolderTransformation]

/-- Every Hölder-continuous path transformation with exponent $\alpha > 0$ and constant $K > 0$
is continuous on $\mathbb{T}_{[p,r]}$. -/
theorem isMetricHolder_isContinuous {M : Type*} {T : Set ℝ}
    (m₁ m₂ : PseudoMetricSpace (LambdaPath M T))
    (Γ : PathTransformation M T) (p r : T) {α K : ℝ}
    (hα : 0 < α) (hK : 0 < K)
    (hHolder : IsMetricHolderTransformation m₁ m₂ Γ p r α K) :
    IsMetricContinuousTransformation m₁ m₂ Γ p r := by
  refine ⟨hHolder.1, fun lam hpr hlam ε hε ↦ ?_⟩
  refine ⟨(ε / K) ^ (1 / α), Real.rpow_pos_of_pos (div_pos hε hK) _, ?_⟩
  intro lam' hpr' hlam' hlt
  have hpow : (@dist (LambdaPath M T) m₁.toDist lam lam') ^ α < ((ε / K) ^ (1 / α)) ^ α :=
    Real.rpow_lt_rpow (@dist_nonneg (LambdaPath M T) m₁ lam lam') hlt hα
  have hpow_eq : ((ε / K) ^ (1 / α)) ^ α = ε / K := by
    rw [← Real.rpow_mul (div_nonneg (le_of_lt hε) (le_of_lt hK)),
      one_div_mul_cancel (ne_of_gt hα), Real.rpow_one]
  rw [hpow_eq] at hpow
  calc
    @dist (LambdaPath M T) m₂.toDist (Γ lam) (Γ lam') ≤
        K * (@dist (LambdaPath M T) m₁.toDist lam lam') ^ α :=
      hHolder.2 lam lam' hpr hlam hlam'
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hpow hK
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hK)

/-- Submodule of uniformly bounded segment paths on `w : TimeEndpointPair T`. -/
def boundedSegmentSubmodule (T : Set ℝ) (w : TimeEndpointPair T) :
    Submodule ℝ (SegmentPath ℝ T w.startTime w.endTime) where
  carrier := {f | BddAbove (range fun s ↦ |f s|)}
  zero_mem' := ⟨0, by rintro _ ⟨s, rfl⟩; simp⟩
  add_mem' := by
    rintro _ _ ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
    exact ⟨M₁ + M₂, by
      rintro _ ⟨s, rfl⟩
      exact (abs_add_le _ _).trans (add_le_add (h₁ ⟨s, rfl⟩) (h₂ ⟨s, rfl⟩))⟩
  smul_mem' := by
    rintro a f ⟨M, hM⟩
    exact ⟨|a| * M, by
      rintro _ ⟨s, rfl⟩
      simpa [Pi.smul_apply, smul_eq_mul, abs_mul] using
        mul_le_mul_of_nonneg_left (hM ⟨s, rfl⟩) (abs_nonneg a)⟩

/-- Chosen linear complement of `boundedSegmentSubmodule T w`. -/
noncomputable def segCompl (T : Set ℝ) (w : TimeEndpointPair T) :
    Submodule ℝ (SegmentPath ℝ T w.startTime w.endTime) :=
  (boundedSegmentSubmodule T w).exists_isCompl.choose

theorem segCompl_isCompl (T : Set ℝ) (w : TimeEndpointPair T) :
    IsCompl (boundedSegmentSubmodule T w) (segCompl T w) :=
  (boundedSegmentSubmodule T w).exists_isCompl.choose_spec

/-- Linear decomposition of a segment path into bounded and complementary components. -/
noncomputable def segDecomp (T : Set ℝ) (w : TimeEndpointPair T) :
    SegmentPath ℝ T w.startTime w.endTime →ₗ[ℝ]
      (boundedSegmentSubmodule T w × segCompl T w) :=
  ((boundedSegmentSubmodule T w).prodEquivOfIsCompl (segCompl T w)
    (segCompl_isCompl T w)).symm.toLinearMap

/-- Translation-invariant norm extending `sSup (range fun s ↦ |f s|)` on bounded segments. -/
noncomputable def segNorm (T : Set ℝ) (w : TimeEndpointPair T)
    (f : SegmentPath ℝ T w.startTime w.endTime) : ℝ := by
  classical
  exact sSup (range fun s ↦ |(segDecomp T w f).1.1 s|) +
    if (segDecomp T w f).2 = 0 then 0 else 1

private lemma segNorm_nonneg (T : Set ℝ) (w : TimeEndpointPair T)
    (f : SegmentPath ℝ T w.startTime w.endTime) : 0 ≤ segNorm T w f := by
  classical
  obtain ⟨s₀⟩ := timeWindow_nonempty w.le
  have hs : 0 ≤ sSup (range fun s ↦ |(segDecomp T w f).1.1 s|) :=
    (abs_nonneg _).trans (le_csSup (segDecomp T w f).1.2 ⟨s₀, rfl⟩)
  have hif : (0 : ℝ) ≤ if (segDecomp T w f).2 = 0 then 0 else 1 := by split_ifs <;> norm_num
  exact add_nonneg hs hif

private lemma segNorm_zero (T : Set ℝ) (w : TimeEndpointPair T) : segNorm T w 0 = 0 := by
  classical
  obtain ⟨s₀⟩ := timeWindow_nonempty w.le
  have hr : (range fun s : TimeWindow T w.startTime w.endTime ↦
      |(segDecomp T w 0).1.1 s|) = {0} := by
    ext x
    simp only [map_zero, Prod.fst_zero, ZeroMemClass.coe_zero, Pi.zero_apply, abs_zero,
      mem_range, mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨s₀, h.symm⟩⟩
  rw [segNorm, hr]; simp

private lemma segNorm_neg (T : Set ℝ) (w : TimeEndpointPair T)
    (f : SegmentPath ℝ T w.startTime w.endTime) : segNorm T w (-f) = segNorm T w f := by
  classical
  simp only [segNorm, map_neg, Prod.fst_neg, Submodule.coe_neg, Pi.neg_apply, abs_neg,
    Prod.snd_neg, neg_eq_zero]

private lemma segNorm_add_le (T : Set ℝ) (w : TimeEndpointPair T)
    (f g : SegmentPath ℝ T w.startTime w.endTime) :
    segNorm T w (f + g) ≤ segNorm T w f + segNorm T w g := by
  classical
  obtain ⟨s₀⟩ := timeWindow_nonempty w.le
  have h1 : sSup (range fun s ↦ |(segDecomp T w (f + g)).1.1 s|) ≤
      sSup (range fun s ↦ |(segDecomp T w f).1.1 s|) +
        sSup (range fun s ↦ |(segDecomp T w g).1.1 s|) := by
    refine csSup_le ⟨_, ⟨s₀, rfl⟩⟩ ?_
    rintro _ ⟨s, rfl⟩; dsimp only
    have hadd : (segDecomp T w (f + g)).1.1 s =
        (segDecomp T w f).1.1 s + (segDecomp T w g).1.1 s := by simp [map_add]
    rw [hadd]
    exact (abs_add_le _ _).trans (add_le_add
      (le_csSup (segDecomp T w f).1.2 ⟨s, rfl⟩) (le_csSup (segDecomp T w g).1.2 ⟨s, rfl⟩))
  have h2 : (if (segDecomp T w (f + g)).2 = 0 then (0 : ℝ) else 1) ≤
      (if (segDecomp T w f).2 = 0 then 0 else 1) +
        (if (segDecomp T w g).2 = 0 then 0 else 1) := by
    by_cases hf : (segDecomp T w f).2 = 0 <;> by_cases hg : (segDecomp T w g).2 = 0
    · have hfg : (segDecomp T w (f + g)).2 = 0 := by simp [map_add, hf, hg]
      simp only [hf, hg, hfg, ↓reduceIte]; norm_num
    all_goals split_ifs <;> norm_num
  simp only [segNorm]; linarith

/-- Uniform supremum distance on `LambdaPath ℝ T` extending `sSup |lam₁ - lam₂|`. -/
noncomputable def uniformDist (T : Set ℝ) (lam₁ lam₂ : LambdaPath ℝ T) : ℝ := by
  classical
  exact if h : lam₁.window = lam₂.window then
    segNorm T lam₁.window (lam₁.path - (h ▸ lam₂.path))
  else
    segNorm T lam₁.window lam₁.path + 1 + segNorm T lam₂.window lam₂.path

theorem uniformDist_self (T : Set ℝ) (lam : LambdaPath ℝ T) :
    uniformDist T lam lam = 0 := by
  classical simp [uniformDist, segNorm_zero]

theorem uniformDist_comm (T : Set ℝ) (lam₁ lam₂ : LambdaPath ℝ T) :
    uniformDist T lam₁ lam₂ = uniformDist T lam₂ lam₁ := by
  classical
  rcases lam₁ with ⟨w₁, p₁⟩; rcases lam₂ with ⟨w₂, p₂⟩; dsimp only [uniformDist]
  by_cases h : w₁ = w₂
  · subst h; simp only [↓reduceDIte]
    rw [show p₁ - p₂ = -(p₂ - p₁) by ring, segNorm_neg]
  · have h' : w₂ ≠ w₁ := fun h21 ↦ h h21.symm
    simp only [h, h', ↓reduceDIte]; ring

theorem uniformDist_triangle (T : Set ℝ) (lam₁ lam₂ lam₃ : LambdaPath ℝ T) :
    uniformDist T lam₁ lam₃ ≤ uniformDist T lam₁ lam₂ + uniformDist T lam₂ lam₃ := by
  classical
  rcases lam₁ with ⟨w₁, p₁⟩; rcases lam₂ with ⟨w₂, p₂⟩; rcases lam₃ with ⟨w₃, p₃⟩
  dsimp only [uniformDist]
  by_cases h₁₂ : w₁ = w₂
  · subst h₁₂
    by_cases h₂₃ : w₁ = w₃
    · subst h₂₃; simp only [↓reduceDIte]
      rw [show p₁ - p₃ = (p₁ - p₂) + (p₂ - p₃) by ring]
      exact segNorm_add_le T w₁ (p₁ - p₂) (p₂ - p₃)
    · simp only [↓reduceDIte, h₂₃]
      have htri : segNorm T w₁ p₁ ≤ segNorm T w₁ (p₁ - p₂) + segNorm T w₁ p₂ := by
        simpa [sub_add_cancel] using segNorm_add_le T w₁ (p₁ - p₂) p₂
      linarith
  · by_cases h₂₃ : w₂ = w₃
    · subst h₂₃; simp only [h₁₂, ↓reduceDIte]
      have htri : segNorm T w₂ p₃ ≤ segNorm T w₂ (p₃ - p₂) + segNorm T w₂ p₂ := by
        simpa [sub_add_cancel] using segNorm_add_le T w₂ (p₃ - p₂) p₂
      rw [show p₃ - p₂ = -(p₂ - p₃) by ring, segNorm_neg] at htri
      linarith [segNorm_nonneg T w₁ p₁]
    · by_cases h₁₃ : w₁ = w₃
      · subst h₁₃
        have h₁₃' : w₂ ≠ w₁ := fun h21 ↦ h₁₂ h21.symm
        simp only [↓reduceDIte, h₁₂, h₁₃']
        have htri : segNorm T w₁ (p₁ - p₃) ≤ segNorm T w₁ p₁ + segNorm T w₁ (-p₃) := by
          simpa [sub_eq_add_neg] using segNorm_add_le T w₁ p₁ (-p₃)
        rw [segNorm_neg] at htri; linarith [segNorm_nonneg T w₂ p₂]
      · simp only [h₁₂, h₂₃, h₁₃, ↓reduceDIte]; linarith [segNorm_nonneg T w₂ p₂]

/-- Canonical uniform supremum `PseudoMetricSpace` on `LambdaPath ℝ T`, extending
`sSup (range fun s ↦ |lam₁.path s - lam₂.path s|)` from bounded same-window differences to
all paths via a linear complement of the bounded-segment submodule. -/
@[instance_reducible]
noncomputable def uniformSupPseudoMetricSpace (T : Set ℝ) :
    PseudoMetricSpace (LambdaPath ℝ T) where
  dist := uniformDist T
  dist_self := uniformDist_self T
  dist_comm := uniformDist_comm T
  dist_triangle := uniformDist_triangle T
  edist x y := ENNReal.ofReal (uniformDist T x y)
  edist_dist _ _ := rfl
  toUniformSpace :=
    .ofDist (uniformDist T) (uniformDist_self T) (uniformDist_comm T) (uniformDist_triangle T)
  uniformity_dist := rfl
  toBornology := Bornology.ofDist (uniformDist T) (uniformDist_comm T) (uniformDist_triangle T)
  cobounded_sets := rfl

theorem uniformSupPseudoMetricSpace_dist_eq {T : Set ℝ} {p r : T} (hpr : p ≤ r)
    {lam₁ lam₂ : LambdaPath ℝ T} (h₁ : lam₁.window = ⟨p, r, hpr⟩)
    (h₂ : lam₂.window = ⟨p, r, hpr⟩)
    (hbdd : BddAbove (range fun s : TimeWindow T p r ↦
      |(h₁ ▸ lam₁.path) s - (h₂ ▸ lam₂.path) s|)) :
    @dist (LambdaPath ℝ T) (uniformSupPseudoMetricSpace T).toDist lam₁ lam₂ =
      sSup (range fun s : TimeWindow T p r ↦ |(h₁ ▸ lam₁.path) s - (h₂ ▸ lam₂.path) s|) := by
  rcases lam₁ with ⟨w₁, p₁⟩; rcases lam₂ with ⟨w₂, p₂⟩; dsimp only at h₁ h₂
  subst h₁; subst h₂
  change uniformDist T ⟨⟨p, r, hpr⟩, p₁⟩ ⟨⟨p, r, hpr⟩, p₂⟩ = _
  dsimp only [uniformDist]; simp only [↓reduceDIte]
  have hmem : p₁ - p₂ ∈ boundedSegmentSubmodule T ⟨p, r, hpr⟩ := hbdd
  have hdec : segDecomp T ⟨p, r, hpr⟩ (p₁ - p₂) = (⟨p₁ - p₂, hmem⟩, 0) :=
    Submodule.prodEquivOfIsCompl_symm_apply_left _ _ (segCompl_isCompl T ⟨p, r, hpr⟩)
      ⟨p₁ - p₂, hmem⟩
  simp [segNorm, hdec]

/-- On $\mathbb{T} = [0, 1]$ equipped with the uniform supremum pseudometric, every additive
shift transformation `additiveShiftTransformation c` is 1-Lipschitz (and hence continuous). -/
theorem additiveShiftTransformation_isMetricLipschitz (c : Set.Icc (0 : ℝ) 1 → ℝ) :
    let T : Set ℝ := Set.Icc (0 : ℝ) 1
    let p : T := ⟨0, by dsimp [T]; norm_num⟩
    let r : T := ⟨1, by dsimp [T]; norm_num⟩
    let m := uniformSupPseudoMetricSpace T
    IsMetricLipschitzTransformation m m (additiveShiftTransformation c) p r 1 ∧
      IsMetricContinuousTransformation m m (additiveShiftTransformation c) p r := by
  intro T p r m
  have hpr : p ≤ r := by change (0 : ℝ) ≤ 1; norm_num
  have hLip : IsMetricLipschitzTransformation m m (additiveShiftTransformation c) p r 1 := by
    refine ⟨hpr, fun lam lam' hpr' h₁ h₂ ↦ ?_⟩
    rcases lam with ⟨w₁, p₁⟩; rcases lam' with ⟨w₂, p₂⟩; dsimp only at h₁ h₂
    subst h₁; subst h₂
    have hdiff : (fun s ↦ (p₁ s + c s.toHorizon) - (p₂ s + c s.toHorizon)) = p₁ - p₂ := by
      funext s; dsimp; ring
    have heq : @dist (LambdaPath ℝ T) m.toDist
        (additiveShiftTransformation c ⟨⟨p, r, hpr'⟩, p₁⟩)
        (additiveShiftTransformation c ⟨⟨p, r, hpr'⟩, p₂⟩) =
        @dist (LambdaPath ℝ T) m.toDist ⟨⟨p, r, hpr'⟩, p₁⟩ ⟨⟨p, r, hpr'⟩, p₂⟩ := by
      change uniformDist T _ _ = uniformDist T _ _
      dsimp only [uniformDist, additiveShiftTransformation]; simp only [↓reduceDIte]
      change segNorm T ⟨p, r, hpr'⟩ (fun s ↦ (p₁ s + c s.toHorizon) - (p₂ s + c s.toHorizon)) =
        segNorm T ⟨p, r, hpr'⟩ (p₁ - p₂)
      rw [hdiff]
    rw [heq, one_mul]
  exact ⟨hLip, isMetricHolder_isContinuous m m (additiveShiftTransformation c) p r
    zero_lt_one zero_lt_one ((isMetricLipschitz_iff_holder_one m m _ p r 1).mp hLip)⟩

/-- Discontinuity-removing path transformation on $\mathbb{T}_{[u,t]}$: leaves $s \in [u, \tau)$
unchanged and subtracts $\Delta$ on $s \in [\tau, t]$. -/
noncomputable def jumpRemovalTransformation {T : Set ℝ} (Δ : ℝ) (u t τ : T) :
    PathTransformation ℝ T :=
  fun lam ↦
    ⟨lam.window, fun s ↦ by
      classical
      exact if u < τ ∧ τ < t ∧ lam.window.startTime = u ∧ lam.window.endTime = t ∧
          (τ : ℝ) ≤ (s : ℝ) then
        lam.path s - Δ
      else
        lam.path s⟩

theorem jumpRemovalTransformation_isPathTransformationBetween {T : Set ℝ}
    (Δ : ℝ) {u t : T} (hut : u ≤ t) (τ : T) :
    IsPathTransformationBetween (jumpRemovalTransformation Δ u t τ) u t u t :=
  ⟨hut, hut, fun _ _ _ hlam ↦ hlam⟩

theorem jumpRemovalTransformation_apply_of_lt {T : Set ℝ}
    (Δ : ℝ) {u t τ : T} (huτ : u < τ) (hτt : τ < t)
    (lam : LambdaPath ℝ T)
    (hlam : lam.window = ⟨u, t, (le_of_lt huτ).trans (le_of_lt hτt)⟩)
    (s : TimeWindow T u t) (hs : (s : ℝ) < (τ : ℝ)) :
    evalAtWindow (jumpRemovalTransformation Δ u t τ lam) hlam s =
      evalAtWindow lam hlam s := by
  rcases lam with ⟨w, path⟩; dsimp only at hlam; subst hlam
  dsimp only [evalAtWindow, jumpRemovalTransformation]
  split_ifs with h1
  · exact absurd h1.2.2.2.2 (not_le.mpr hs)
  · rfl

theorem jumpRemovalTransformation_apply_of_le {T : Set ℝ}
    (Δ : ℝ) {u t τ : T} (huτ : u < τ) (hτt : τ < t)
    (lam : LambdaPath ℝ T)
    (hlam : lam.window = ⟨u, t, (le_of_lt huτ).trans (le_of_lt hτt)⟩)
    (s : TimeWindow T u t) (hs : (τ : ℝ) ≤ (s : ℝ)) :
    evalAtWindow (jumpRemovalTransformation Δ u t τ lam) hlam s =
      evalAtWindow lam hlam s - Δ := by
  rcases lam with ⟨w, path⟩; dsimp only at hlam; subst hlam
  dsimp only [evalAtWindow, jumpRemovalTransformation]
  split_ifs with h1
  · rfl
  · exact absurd ⟨huτ, hτt, rfl, rfl, hs⟩ h1

/-- At the jump time $\tau \in (u, t)$, if $X_\tau = L + \Delta$, the transformed path takes the
value $X_\tau - \Delta = L$. -/
theorem jumpRemovalTransformation_evalAt_jump {T : Set ℝ}
    {Δ L : ℝ} {u t τ : T} (huτ : u < τ) (hτt : τ < t)
    (lam : LambdaPath ℝ T)
    (hlam : lam.window = ⟨u, t, (le_of_lt huτ).trans (le_of_lt hτt)⟩)
    (hjump : evalAtWindow lam hlam ⟨τ.1, le_of_lt huτ, le_of_lt hτt, τ.2⟩ = L + Δ) :
    evalAtWindow (jumpRemovalTransformation Δ u t τ lam) hlam
      ⟨τ.1, le_of_lt huτ, le_of_lt hτt, τ.2⟩ = L := by
  rw [jumpRemovalTransformation_apply_of_le Δ huτ hτt lam hlam _ le_rfl, hjump]; ring

/-- Scalar trajectory obtained by removing a jump $\Delta$ at time $\tau$: $X_s$ for $s < \tau$
and $X_s - \Delta$ for $\tau \le s$. -/
noncomputable def jumpRemovedRealPath (X : ℝ → ℝ) (τ Δ : ℝ) (s : ℝ) : ℝ :=
  if s < τ then X s else X s - Δ

/-- On $\mathbb{T} = [a, b]$ with $a \le u < \tau < t \le b$, `jumpRemovalTransformation` on the
restriction of $X : \mathbb{R} \to \mathbb{R}$ coincides pointwise on $\mathbb{T}_{[u,t]}$ with
`jumpRemovedRealPath`. -/
theorem jumpRemovalTransformation_eq_jumpRemovedRealPath (X : ℝ → ℝ) (Δ a b : ℝ)
    {u t τ : Set.Icc a b} (huτ : u < τ) (hτt : τ < t)
    (s : TimeWindow (Set.Icc a b) u t) :
    let hut : u ≤ t := (le_of_lt huτ).trans (le_of_lt hτt)
    evalAtWindow
      (jumpRemovalTransformation Δ u t τ (restrictPath (fun x : Set.Icc a b ↦ X x.1) hut))
      rfl s = jumpRemovedRealPath X τ.1 Δ s.1 := by
  dsimp only
  by_cases hs : s.1 < τ.1
  · rw [jumpRemovalTransformation_apply_of_lt Δ huτ hτt _ rfl s hs]
    change X s.1 = jumpRemovedRealPath X τ.1 Δ s.1
    simp [jumpRemovedRealPath, hs]
  · rw [jumpRemovalTransformation_apply_of_le Δ huτ hτt _ rfl s (not_lt.mp hs)]
    change X s.1 - Δ = jumpRemovedRealPath X τ.1 Δ s.1
    simp [jumpRemovedRealPath, hs]

/-- For a càdlàg path `X` (`IsCadlag X`) with jump $\Delta = X_\tau - X_{\tau-}$ at $\tau$,
removing the jump yields matching left and right limits $X_{\tau-}$ and continuity at $\tau$. -/
theorem jumpRemovalTransformation_continuousAt_jump {X : ℝ → ℝ} (hX : IsCadlag X)
    (τ : ℝ) {Δ : ℝ} (hΔ : Δ = X τ - Function.leftLim X τ) :
    Tendsto (jumpRemovedRealPath X τ Δ) (𝓝[<] τ) (𝓝 (Function.leftLim X τ)) ∧
    Tendsto (jumpRemovedRealPath X τ Δ) (𝓝[>] τ) (𝓝 (Function.leftLim X τ)) ∧
    ContinuousAt (jumpRemovedRealPath X τ Δ) τ := by
  have hleft : Tendsto (jumpRemovedRealPath X τ Δ) (𝓝[<] τ) (𝓝 (Function.leftLim X τ)) := by
    refine (hX.tendsto_nhdsLT_leftLim τ).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < τ); simp [jumpRemovedRealPath, hs]
  have hright : Tendsto (jumpRemovedRealPath X τ Δ) (𝓝[>] τ) (𝓝 (Function.leftLim X τ)) := by
    have hrc : Tendsto (fun s ↦ X s - Δ) (𝓝[>] τ) (𝓝 (X τ - Δ)) :=
      (hX.isRightContinuous τ).sub_const Δ
    have hlim : X τ - Δ = Function.leftLim X τ := by rw [hΔ]; ring
    rw [hlim] at hrc
    refine hrc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : τ < s)
    simp [jumpRemovedRealPath, not_lt.mpr (le_of_lt hs)]
  refine ⟨hleft, hright, ?_⟩
  have hval : jumpRemovedRealPath X τ Δ τ = Function.leftLim X τ := by
    simp [jumpRemovedRealPath, hΔ]
  have hne : Tendsto (jumpRemovedRealPath X τ Δ) (𝓝[{τ}ᶜ] τ)
      (𝓝 (jumpRemovedRealPath X τ Δ τ)) := by
    rw [← nhdsLT_sup_nhdsGT τ, hval]; exact hleft.sup hright
  exact continuousWithinAt_compl_self.mp hne

/-- A deterministic projection transformation $\boldsymbol{\Gamma}^{(p,r)\mapsto(t)}$ on
$\boldsymbol{\Lambda}(\mathbb{R}, \mathbb{T})$ ($p \le r \le t$) is **monotonic** if it
preserves the pointwise partial order on bounded path segments in $\mathbb{T}_{[p,r]}$. -/
def IsMonotonicProjection {T : Set ℝ}
    (Γ : PathTransformation ℝ T) (p r t : T) : Prop :=
  p ≤ r ∧ r ≤ t ∧
  IsPathTransformationBetween Γ p r t t ∧
  ∀ (hpr : p ≤ r) (x y : SegmentPath ℝ T p r),
    Bornology.IsBounded (range x) → Bornology.IsBounded (range y) →
    x ≤ y → evalAtEnd (Γ (LambdaPath.ofSegment hpr x)) ≤ evalAtEnd (Γ (LambdaPath.ofSegment hpr y))

/-- The deterministic infimum projection $\boldsymbol{x}_{\mathbb{T}_{[p,r]}} \mapsto
\inf\{\boldsymbol{x}_{\mathbb{T}_{[p,r]}}\}$ at time $t$ ($p \le r \le t$) is a monotonic
projection. -/
theorem infProjection_zero_isMonotonicProjection {Ω : Type*} {T : Set ℝ}
    (ω : Ω) {p r t : T} (hpr : p ≤ r) (hrt : r ≤ t) :
    IsMonotonicProjection (infProjection (fun _ : Ω ↦ (0 : ℝ)) t ω) p r t := by
  refine ⟨hpr, hrt, ⟨hpr, le_rfl, fun _ _ _ _ ↦ rfl⟩, fun hpr' x y hx _ hxy ↦ ?_⟩
  have h1 : evalAtEnd (infProjection (fun _ : Ω ↦ (0 : ℝ)) t ω (LambdaPath.ofSegment hpr' x)) =
      sInf (range x) := by change sInf (range x) + (t : ℝ) * 0 = sInf (range x); ring
  have h2 : evalAtEnd (infProjection (fun _ : Ω ↦ (0 : ℝ)) t ω (LambdaPath.ofSegment hpr' y)) =
      sInf (range y) := by change sInf (range y) + (t : ℝ) * 0 = sInf (range y); ring
  rw [h1, h2]
  refine le_csInf ⟨y (TimeWindow.leftEndpoint hpr'), mem_range_self _⟩ ?_
  rintro _ ⟨s, rfl⟩
  exact (csInf_le hx.bddBelow (mem_range_self s)).trans (hxy s)

/-- The deterministic supremum projection $\boldsymbol{x}_{\mathbb{T}_{[p,r]}} \mapsto
\sup\{\boldsymbol{x}_{\mathbb{T}_{[p,r]}}\}$ at time $t$ ($p \le r \le t$) is a monotonic
projection. -/
theorem supProjection_zero_isMonotonicProjection {Ω : Type*} {T : Set ℝ}
    (ω : Ω) {p r t : T} (hpr : p ≤ r) (hrt : r ≤ t) :
    IsMonotonicProjection (supProjection (fun _ : Ω ↦ (0 : ℝ)) t ω) p r t := by
  refine ⟨hpr, hrt, ⟨hpr, le_rfl, fun _ _ _ _ ↦ rfl⟩, fun hpr' x y _ hy hxy ↦ ?_⟩
  have h1 : evalAtEnd (supProjection (fun _ : Ω ↦ (0 : ℝ)) t ω (LambdaPath.ofSegment hpr' x)) =
      sSup (range x) := by change sSup (range x) + (t : ℝ) * 0 = sSup (range x); ring
  have h2 : evalAtEnd (supProjection (fun _ : Ω ↦ (0 : ℝ)) t ω (LambdaPath.ofSegment hpr' y)) =
      sSup (range y) := by change sSup (range y) + (t : ℝ) * 0 = sSup (range y); ring
  rw [h1, h2]
  refine csSup_le ⟨x (TimeWindow.leftEndpoint hpr'), mem_range_self _⟩ ?_
  rintro _ ⟨s, rfl⟩
  exact (hxy s).trans (le_csSup hy.bddAbove (mem_range_self s))

/-- The deterministic right-endpoint projection $\boldsymbol{x}_{\mathbb{T}_{[p,r]}} \mapsto
x_r$ at time $t$ ($p \le r \le t$) is a monotonic projection. -/
theorem endpointProjection_zero_isMonotonicProjection {Ω : Type*} {T : Set ℝ}
    (ω : Ω) {p r t : T} (hpr : p ≤ r) (hrt : r ≤ t) :
    IsMonotonicProjection (endpointProjection (fun _ : Ω ↦ (0 : ℝ)) t ω) p r t := by
  refine ⟨hpr, hrt, ⟨hpr, le_rfl, fun _ _ _ _ ↦ rfl⟩, fun hpr' x y _ _ hxy ↦ ?_⟩
  have h1 :
      evalAtEnd (endpointProjection (fun _ : Ω ↦ (0 : ℝ)) t ω (LambdaPath.ofSegment hpr' x)) =
        x (TimeWindow.rightEndpoint hpr') := by
    change x (TimeWindow.rightEndpoint hpr') + (t : ℝ) * 0 = _; ring
  have h2 :
      evalAtEnd (endpointProjection (fun _ : Ω ↦ (0 : ℝ)) t ω (LambdaPath.ofSegment hpr' y)) =
        y (TimeWindow.rightEndpoint hpr') := by
    change y (TimeWindow.rightEndpoint hpr') + (t : ℝ) * 0 = _; ring
  rw [h1, h2]
  exact hxy (TimeWindow.rightEndpoint hpr')

/-- On a compact horizon $\mathbb{T}$, any monotonic projection preserves the pointwise order of
càdlàg paths (`IsCadlag`) restricted to $\mathbb{T}_{[p,r]}$. -/
theorem IsMonotonicProjection.mono_of_isCadlag {T : Set ℝ} (hT : IsCompact T)
    {Γ : PathTransformation ℝ T} {p r t : T} (hΓ : IsMonotonicProjection Γ p r t)
    {x y : ℝ → ℝ} (hx : IsCadlag x) (hy : IsCadlag y)
    (hxy : ∀ s : TimeWindow T p r, x s.1 ≤ y s.1) :
    evalAtEnd (Γ (restrictPath (fun s : T ↦ x s.1) hΓ.1)) ≤
      evalAtEnd (Γ (restrictPath (fun s : T ↦ y s.1) hΓ.1)) := by
  have hbx : Bornology.IsBounded (range (restrictSegment (fun s : T ↦ x s.1) p r)) :=
    (isBounded_image_of_isCadlag_of_isCompact hx hT).subset
      (by rintro _ ⟨s, rfl⟩; exact ⟨s.1, s.2.2.2, rfl⟩)
  have hby : Bornology.IsBounded (range (restrictSegment (fun s : T ↦ y s.1) p r)) :=
    (isBounded_image_of_isCadlag_of_isCompact hy hT).subset
      (by rintro _ ⟨s, rfl⟩; exact ⟨s.1, s.2.2.2, rfl⟩)
  exact hΓ.2.2.2 hΓ.1 _ _ hbx hby hxy

end MetricJumpAndMonotonic

end Papers.arxiv_2509_19491
