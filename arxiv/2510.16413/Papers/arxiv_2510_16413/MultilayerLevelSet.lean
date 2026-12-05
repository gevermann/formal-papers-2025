/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenbin Li, Ken K. T. Hung, Shingyu Leung,
   "A multilayer level-set method for eikonal-based traveltime tomography", arXiv:2510.16413 (v1),
   https://arxiv.org/abs/2510.16413, DOI: https://doi.org/10.1016/j.jcp.2026.114941. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SignedDistance.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Multilayer Level-Set Formulation, Reinitialization, and Interface Evolution

This module formalizes Section 2 and Section 3.3.1 of Li, Hung, and Leung (`arXiv:2510.16413`)
under standard Lean axioms:

* **Section 2.1 (`\eqref{eqn2.1}`–`\eqref{eqn2.5}`, disjoint 2-region variant, Examples 1–2)**:
  nested sublevel sets `Ω_n = {x | φ(x) < i_n}`, interface level sets `∂Ω_n = {x | φ(x) = i_n}`
  via `EuclideanGeometry.levelSet`, signed distance functions `d_n`, deterministic nearest-phase
  selection `closestPhaseIndex` (breaking ties toward the largest index), truncated multilayer
  level-set construction `φ(x) = i_{n_x} + min(max(d_{n_x}(x), -Δi/2), Δi/2)`, range bounds
  `[i_0 - Δi/2, i_{N-1} + Δi/2]`, the two-disjoint-region sign convention `d_1`, and concrete
  planar Examples 1 and 2 (linked to `EuclideanGeometry.sphereSignedDist` and `multilayerLevelSet`,
  with complete interface and sublevel characterizations).
* **Section 2.3 & Section 3.3.1 (`\eqref{reinitialization}`–`\eqref{eqn2.12}`, lines 434–436)**:
  tubular eikonal signed-distance fields `ReinitSignedFields` via `EuclideanGeometry.IsEikonalOn`,
  reinitialization assembly `reinitializeMultilayer`, unconditional two-level (`N = 2`) branch
  representation `reinitializeMultilayer_two`, exact preservation of all `i_n`-level interfaces
  (`reinitializeMultilayer_levelInterface_eq`), and concrete instantiation on `example1Phi`.
* **Section 2.4 (`\S 2.4.1`–`\S 2.4.2`)**:
  normal-velocity evolution `φ_t + v_n |∇φ| = 0` on expanding/shrinking concentric circles (meeting
  at `t = 0.5`) and mean-curvature shrinking circle laws `r(t) = √(r₀² - 2 t)` and
  `r(t) = √(r₀² - 10 t)` (satisfying the 2D curvature motion law on the interface and colliding at
  `t_* = 1.5 < 1.6` before independent extinction at `1.6`).

## Source correspondence

* `lihunleu25.tex` (Section 2, lines 97–328; Section 3.3.1,
  lines 434–436):
  * `\eqref{eqn2.1}`–`\eqref{eqn2.3}`: `StrictMonoLevels`, `ArithmeticLevels`, `sublevelSet`,
    `levelInterface`, `nested_sublevelSets`, `strict_nested_sublevelSets`,
    `monotone_arithmeticLevels`.
  * `\eqref{eqn2.4}`–`\eqref{eqn2.5}`: `signedDistToSet`, `clampHalfStep`, `closestPhaseIndex`,
    `multilayerLevelSet`, `multilayerLevelSet_mem_Icc`, `multilayerLevelSet_eq_add_of_closest`.
  * Disjoint two-region sign convention (lines 129–138): `disjointRegionSignedDist`,
    `disjointRegionSignedDist_eq_neg_signedDistToSet`.
  * Examples 1 & 2 (lines 151–169): `example1Phi`, `example1Phi_eq_sphereSignedDist`,
    `example1_sublevelSet_iff`, `example1_levelInterface_iff`, `example1_eq_multilayerLevelSet`,
    `example2Phi`, `example2Phi_eq_multilayerLevelSet`, `example2_zero_levelInterface_iff`,
    `example2_one_levelInterface_iff`, `example2_zero_sublevelSet_iff`,
    `example2_one_sublevelSet_iff`.
  * `\eqref{reinitialization}`–`\eqref{eqn2.12}` & lines 434–436: `ReinitSignedFields`,
    `reinitializeMultilayer`, `reinitializeMultilayer_two`,
    `reinitializeMultilayer_levelInterface_eq`, `example1_reinitSignedFields`.
  * Moving interfaces (lines 241–328): `NormalMotionLaw`, `normal_motion_circle_pde`,
    `normal_motion_two_circles_meet`, `shrinkingRadius`, `shrinkingRadius_hasDerivAt`,
    `shrinkingRadius_mean_curvature_pde`, `shrinkingRadius_collision_before_extinction`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_16413

open Set Metric

/-! ### Section 2.1: Multilayer level-set formulation (`\eqref{eqn2.1}`–`\eqref{eqn2.5}`) -/

/-- Strictly increasing finite sequence of real level values `i_0 < i_1 < ⋯ < i_{N-1}`. -/
def StrictMonoLevels {N : ℕ} (lvl : Fin N → ℝ) : Prop :=
  StrictMono lvl

/-- Unfolding equation for `StrictMonoLevels`. -/
theorem strictMonoLevels_def {N : ℕ} (lvl : Fin N → ℝ) :
    StrictMonoLevels lvl = StrictMono lvl := by rfl

/-- `StrictMonoLevels lvl` holds if and only if `lvl` is strictly monotone. -/
@[simp]
theorem strictMonoLevels_iff {N : ℕ} {lvl : Fin N → ℝ} :
    StrictMonoLevels lvl ↔ StrictMono lvl := Iff.rfl

/-- A strictly increasing level sequence is monotone. -/
theorem StrictMonoLevels.monotone {N : ℕ} {lvl : Fin N → ℝ}
    (h : StrictMonoLevels lvl) : Monotone lvl :=
  StrictMono.monotone h

/-- Strict order preservation for `StrictMonoLevels`. -/
theorem StrictMonoLevels.lt {N : ℕ} {lvl : Fin N → ℝ}
    (h : StrictMonoLevels lvl) {m n : Fin N} (hmn : m < n) : lvl m < lvl n :=
  h hmn

/-- Arithmetic sequence of level values with constant positive spacing `Δi = i_{k+1} - i_k > 0`. -/
def ArithmeticLevels {N : ℕ} (lvl : Fin N → ℝ) (Δi : ℝ) : Prop :=
  0 < Δi ∧ ∀ (k : ℕ) (hk : k + 1 < N),
    lvl ⟨k + 1, hk⟩ - lvl ⟨k, Nat.lt_of_succ_lt hk⟩ = Δi

/-- Unfolding equation for `ArithmeticLevels`. -/
theorem arithmeticLevels_def {N : ℕ} (lvl : Fin N → ℝ) (Δi : ℝ) :
    ArithmeticLevels lvl Δi =
      (0 < Δi ∧ ∀ (k : ℕ) (hk : k + 1 < N),
        lvl ⟨k + 1, hk⟩ - lvl ⟨k, Nat.lt_of_succ_lt hk⟩ = Δi) := by rfl

/-- Positivity of the level step `Δi` in `ArithmeticLevels`. -/
theorem ArithmeticLevels.pos {N : ℕ} {lvl : Fin N → ℝ} {Δi : ℝ}
    (h : ArithmeticLevels lvl Δi) : 0 < Δi :=
  h.1

/-- Adjacent difference `lvl (k + 1) - lvl k = Δi` in `ArithmeticLevels`. -/
theorem ArithmeticLevels.sub_eq {N : ℕ} {lvl : Fin N → ℝ} {Δi : ℝ}
    (h : ArithmeticLevels lvl Δi) (k : ℕ) (hk : k + 1 < N) :
    lvl ⟨k + 1, hk⟩ - lvl ⟨k, Nat.lt_of_succ_lt hk⟩ = Δi :=
  h.2 k hk

/-- Any two distinct indices `a < b` in `ArithmeticLevels lvl Δi` are separated by at least `Δi`. -/
theorem ArithmeticLevels.gap_ge {N : ℕ} {lvl : Fin N → ℝ} {Δi : ℝ}
    (h : ArithmeticLevels lvl Δi) {a b : Fin N} (hab : a < b) :
    Δi ≤ lvl b - lvl a := by
  obtain ⟨ia, ha⟩ := a
  obtain ⟨ib, hb⟩ := b
  change ia < ib at hab
  induction ib with
  | zero => omega
  | succ k ih =>
      have hk : k < N := Nat.lt_of_succ_lt hb
      have hstep : lvl ⟨k + 1, hb⟩ - lvl ⟨k, hk⟩ = Δi := h.sub_eq k hb
      rcases Nat.lt_succ_iff_lt_or_eq.1 hab with hlt | rfl
      · linarith [ih hk hlt, h.pos]
      · linarith

/-- Every arithmetic level sequence with positive spacing `Δi > 0` is strictly increasing. -/
theorem monotone_arithmeticLevels {N : ℕ} {lvl : Fin N → ℝ} {Δi : ℝ}
    (harith : ArithmeticLevels lvl Δi) : StrictMonoLevels lvl := by
  rw [strictMonoLevels_iff]
  intro a b hab
  linarith [harith.gap_ge hab, harith.pos]

/-- Sublevel domain `{x | φ(x) < i_n}` associated with the `n`-th level value. -/
def sublevelSet {α : Type*} {N : ℕ} (φ : α → ℝ) (lvl : Fin N → ℝ) (n : Fin N) : Set α :=
  {x | φ x < lvl n}

/-- Unfolding equation for `sublevelSet`. -/
theorem sublevelSet_def {α : Type*} {N : ℕ} (φ : α → ℝ) (lvl : Fin N → ℝ) (n : Fin N) :
    sublevelSet φ lvl n = {x | φ x < lvl n} := by rfl

/-- Membership characterization for `sublevelSet`. -/
@[simp]
theorem mem_sublevelSet_iff {α : Type*} {N : ℕ} {φ : α → ℝ} {lvl : Fin N → ℝ}
    {n : Fin N} {x : α} : x ∈ sublevelSet φ lvl n ↔ φ x < lvl n := Iff.rfl

/-- Interface level set `{x | φ(x) = i_n}`, defined via `EuclideanGeometry.levelSet`. -/
def levelInterface {α : Type*} {N : ℕ} (φ : α → ℝ) (lvl : Fin N → ℝ) (n : Fin N) : Set α :=
  EuclideanGeometry.levelSet φ (lvl n)

/-- Expresses `levelInterface` directly as `EuclideanGeometry.levelSet`. -/
theorem levelInterface_eq_levelSet {α : Type*} {N : ℕ} (φ : α → ℝ) (lvl : Fin N → ℝ) (n : Fin N) :
    levelInterface φ lvl n = EuclideanGeometry.levelSet φ (lvl n) := by rfl

/-- Unfolding equation for `levelInterface` as a set comprehension. -/
theorem levelInterface_def {α : Type*} {N : ℕ} (φ : α → ℝ) (lvl : Fin N → ℝ) (n : Fin N) :
    levelInterface φ lvl n = {x | φ x = lvl n} :=
  EuclideanGeometry.levelSet_def φ (lvl n)

/-- Membership characterization for `levelInterface`. -/
@[simp]
theorem mem_levelInterface_iff {α : Type*} {N : ℕ} {φ : α → ℝ} {lvl : Fin N → ℝ}
    {n : Fin N} {x : α} : x ∈ levelInterface φ lvl n ↔ φ x = lvl n :=
  EuclideanGeometry.mem_levelSet_iff

/-- Monotone inclusion of sublevel sets `sublevelSet φ lvl m ⊆ sublevelSet φ lvl n` for `m ≤ n`. -/
theorem nested_sublevelSets {α : Type*} {N : ℕ} {φ : α → ℝ} {lvl : Fin N → ℝ}
    (hlvl : StrictMonoLevels lvl) {m n : Fin N} (hmn : m ≤ n) :
    sublevelSet φ lvl m ⊆ sublevelSet φ lvl n :=
  fun _ hx ↦ lt_of_lt_of_le hx (hlvl.monotone hmn)

/-- Strict inclusion `sublevelSet φ lvl m ⊂ sublevelSet φ lvl n` whenever `m < n` and the `m`-th
interface level set is nonempty. -/
theorem strict_nested_sublevelSets {α : Type*} {N : ℕ} {φ : α → ℝ} {lvl : Fin N → ℝ}
    (hlvl : StrictMonoLevels lvl) {m n : Fin N} (hmn : m < n)
    (hne : (levelInterface φ lvl m).Nonempty) :
    sublevelSet φ lvl m ⊂ sublevelSet φ lvl n := by
  refine ssubset_iff_subset_ne.mpr ⟨nested_sublevelSets hlvl hmn.le, ?_⟩
  obtain ⟨x, hx⟩ := hne
  rw [mem_levelInterface_iff] at hx
  intro heq
  have hx_n : x ∈ sublevelSet φ lvl n := by
    rw [mem_sublevelSet_iff, hx]
    exact hlvl.lt hmn
  have hx_m : x ∈ sublevelSet φ lvl m := heq ▸ hx_n
  rw [mem_sublevelSet_iff, hx] at hx_m
  exact lt_irrefl _ hx_m

/-- Signed distance function to the frontier of `Ω`, negative inside `Ω` and nonnegative on `Ωᶜ`. -/
def signedDistToSet {E : Type*} [PseudoMetricSpace E] (Ω : Set E) (x : E) : ℝ := by
  classical
  exact if x ∈ Ω then -Metric.infDist x (frontier Ω) else Metric.infDist x (frontier Ω)

/-- Opposite-sign distance convention to the frontier of `Ω₁`, nonnegative inside `Ω₁` and
nonpositive on `Ω₁ᶜ`, used to represent disjoint phase interiors on distinct level values. -/
def disjointRegionSignedDist {E : Type*} [PseudoMetricSpace E] (Ω₁ : Set E) (x : E) : ℝ := by
  classical
  exact if x ∈ Ω₁ then Metric.infDist x (frontier Ω₁) else -Metric.infDist x (frontier Ω₁)

/-- `disjointRegionSignedDist` is the negation of `signedDistToSet`. -/
theorem disjointRegionSignedDist_eq_neg_signedDistToSet {E : Type*} [PseudoMetricSpace E]
    (Ω₁ : Set E) (x : E) :
    disjointRegionSignedDist Ω₁ x = -signedDistToSet Ω₁ x := by
  classical
  by_cases hx : x ∈ Ω₁ <;> simp [disjointRegionSignedDist, signedDistToSet, hx]

/-- Symmetric clamping operator `min(max(t, -Δi/2), Δi/2)` onto `[-Δi/2, Δi/2]`. -/
def clampHalfStep (Δi t : ℝ) : ℝ :=
  min (max t (-(Δi / 2))) (Δi / 2)

/-- Unfolding equation for `clampHalfStep`. -/
theorem clampHalfStep_def (Δi t : ℝ) :
    clampHalfStep Δi t = min (max t (-(Δi / 2))) (Δi / 2) := by rfl

/-- For `0 ≤ Δi`, `clampHalfStep Δi t` lies in `[-Δi/2, Δi/2]`. -/
theorem clampHalfStep_mem_Icc {Δi : ℝ} (hΔ : 0 ≤ Δi) (t : ℝ) :
    clampHalfStep Δi t ∈ Icc (-(Δi / 2)) (Δi / 2) :=
  ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩

/-- `clampHalfStep Δi` acts as the identity on `[-Δi/2, Δi/2]`. -/
theorem clampHalfStep_eq_self {Δi t : ℝ} (ht : t ∈ Icc (-(Δi / 2)) (Δi / 2)) :
    clampHalfStep Δi t = t := by
  rw [clampHalfStep_def, max_eq_left ht.1, min_eq_left ht.2]

/-- For `0 < Δi`, `clampHalfStep Δi t` vanishes if and only if `t = 0`. -/
theorem clampHalfStep_eq_zero_iff {Δi t : ℝ} (hΔ : 0 < Δi) :
    clampHalfStep Δi t = 0 ↔ t = 0 := by
  constructor
  · intro h0
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hmax : max t (-(Δi / 2)) < 0 := max_lt hlt (by linarith)
      have hmin : clampHalfStep Δi t < 0 := lt_of_le_of_lt (min_le_left _ _) hmax
      linarith
    · rfl
    · have hmax : 0 < max t (-(Δi / 2)) := lt_of_lt_of_le hgt (le_max_left _ _)
      have hmin : 0 < clampHalfStep Δi t := lt_min hmax (by linarith)
      linarith
  · rintro rfl
    exact clampHalfStep_eq_self ⟨by linarith, by linarith⟩

/-- For `0 < Δi`, `clampHalfStep Δi t` is strictly negative if and only if `t < 0`. -/
theorem clampHalfStep_lt_zero_iff {Δi t : ℝ} (hΔ : 0 < Δi) :
    clampHalfStep Δi t < 0 ↔ t < 0 := by
  rw [clampHalfStep_def, min_lt_iff, max_lt_iff]
  constructor
  · rintro (⟨ht, _⟩ | hhalf)
    · exact ht
    · linarith
  · intro ht
    exact Or.inl ⟨ht, by linarith⟩

/-- Deterministic nearest-interface index `n_x ∈ argmin_n |d_n|`, selecting the largest minimizer
index when ties occur. -/
def closestPhaseIndex {N : ℕ} (hN : 0 < N) (d : Fin N → ℝ) : Fin N := by
  classical
  let S := Finset.univ.filter (fun k : Fin N ↦ ∀ m : Fin N, |d k| ≤ |d m|)
  have hne : S.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun m : Fin N ↦ |d m|)
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun m ↦ hk m (Finset.mem_univ m)⟩⟩
  exact S.max' hne

/-- `closestPhaseIndex hN d` minimizes `n ↦ |d n|` over `Fin N`. -/
theorem abs_apply_closestPhaseIndex_le {N : ℕ} (hN : 0 < N) (d : Fin N → ℝ) (n : Fin N) :
    |d (closestPhaseIndex hN d)| ≤ |d n| := by
  classical
  let S := Finset.univ.filter (fun k : Fin N ↦ ∀ m : Fin N, |d k| ≤ |d m|)
  have hne : S.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun m : Fin N ↦ |d m|)
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun m ↦ hk m (Finset.mem_univ m)⟩⟩
  have hmem : S.max' hne ∈ S := Finset.max'_mem S hne
  exact (Finset.mem_filter.mp hmem).2 n

/-- Among all indices minimizing `|d n|`, `closestPhaseIndex hN d` is the largest. -/
theorem le_closestPhaseIndex_of_forall_le {N : ℕ} (hN : 0 < N) (d : Fin N → ℝ) {n : Fin N}
    (hn : ∀ m : Fin N, |d n| ≤ |d m|) :
    n ≤ closestPhaseIndex hN d := by
  classical
  let S := Finset.univ.filter (fun k : Fin N ↦ ∀ m : Fin N, |d k| ≤ |d m|)
  have hne : S.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun m : Fin N ↦ |d m|)
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun m ↦ hk m (Finset.mem_univ m)⟩⟩
  exact Finset.le_max' S n (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn⟩)

/-- Multilayer level-set function `φ(x) = i_{n_x} + clampHalfStep Δi (d_{n_x}(x))` assembled from
candidate signed-distance fields `d_n` and nearest-phase index `n_x = closestPhaseIndex`. -/
def multilayerLevelSet {α : Type*} {N : ℕ} (hN : 0 < N) (lvl : Fin N → ℝ) (Δi : ℝ)
    (d : Fin N → α → ℝ) (x : α) : ℝ :=
  let nx := closestPhaseIndex hN (fun n ↦ d n x)
  lvl nx + clampHalfStep Δi (d nx x)

/-- Unfolding equation for `multilayerLevelSet`. -/
theorem multilayerLevelSet_def {α : Type*} {N : ℕ} (hN : 0 < N) (lvl : Fin N → ℝ) (Δi : ℝ)
    (d : Fin N → α → ℝ) (x : α) :
    multilayerLevelSet hN lvl Δi d x =
      lvl (closestPhaseIndex hN (fun n ↦ d n x)) +
        clampHalfStep Δi (d (closestPhaseIndex hN (fun n ↦ d n x)) x) := by rfl

/-- Global range bound `multilayerLevelSet hN lvl Δi d x ∈ [i_0 - Δi/2, i_{N-1} + Δi/2]` for
arithmetic levels `lvl` with step `Δi`. -/
theorem multilayerLevelSet_mem_Icc {α : Type*} {N : ℕ} (hN : 0 < N)
    {lvl : Fin N → ℝ} {Δi : ℝ} (harith : ArithmeticLevels lvl Δi)
    (d : Fin N → α → ℝ) (x : α) :
    multilayerLevelSet hN lvl Δi d x ∈
      Icc (lvl ⟨0, hN⟩ - Δi / 2) (lvl ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ + Δi / 2) := by
  have hmono := (monotone_arithmeticLevels harith).monotone
  set nx := closestPhaseIndex hN (fun n ↦ d n x)
  have hclamp := clampHalfStep_mem_Icc harith.pos.le (d nx x)
  have h0 : (⟨0, hN⟩ : Fin N) ≤ nx := Nat.zero_le _
  have hlast : nx ≤ ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := Nat.le_pred_of_lt nx.isLt
  refine ⟨?_, ?_⟩
  · have := hmono h0
    rw [multilayerLevelSet_def]
    linarith [hclamp.1]
  · have := hmono hlast
    rw [multilayerLevelSet_def]
    linarith [hclamp.2]

/-- Local signed-distance representation near the `n`-th interface: whenever `n` is the strict
unique minimizer of `m ↦ |d m x|` and `|d n x| ≤ Δi / 2`, `multilayerLevelSet` equals
`lvl n + d n x`. -/
theorem multilayerLevelSet_eq_add_of_closest {α : Type*} {N : ℕ} (hN : 0 < N)
    (lvl : Fin N → ℝ) {Δi : ℝ} (d : Fin N → α → ℝ) {x : α} {n : Fin N}
    (hstrict : ∀ m : Fin N, m ≠ n → |d n x| < |d m x|)
    (hband : |d n x| ≤ Δi / 2) :
    multilayerLevelSet hN lvl Δi d x = lvl n + d n x := by
  have hnx : closestPhaseIndex hN (fun k ↦ d k x) = n := by
    by_contra hne
    have h1 := abs_apply_closestPhaseIndex_le hN (fun k ↦ d k x) n
    have h2 := hstrict _ hne
    linarith
  rw [multilayerLevelSet_def, hnx, clampHalfStep_eq_self (abs_le.1 hband)]

/-! ### Planar circle examples (Section 2.1, Examples 1–2, `lihunleu25.tex:151-169`) -/

/-- Planar signed-distance function `φ(p) = ‖p‖ - 1 / 2` to the circle of radius `1 / 2` centered
at the origin. -/
def example1Phi (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖p‖ - 1 / 2

/-- Unfolding equation for `example1Phi`. -/
theorem example1Phi_def (p : EuclideanSpace ℝ (Fin 2)) :
    example1Phi p = ‖p‖ - 1 / 2 := by rfl

/-- Identification of `example1Phi` with `EuclideanGeometry.sphereSignedDist (1 / 2)`. -/
@[simp]
theorem example1Phi_eq_sphereSignedDist :
    example1Phi = EuclideanGeometry.sphereSignedDist (d := 2) (1 / 2) := by rfl

/-- Sublevel characterization `example1Phi p < n ↔ ‖p‖ < n + 1 / 2` as concentric open disks. -/
theorem example1_sublevelSet_iff (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    example1Phi p < (n : ℝ) ↔ ‖p‖ < (n : ℝ) + 1 / 2 := by
  rw [example1Phi_def]
  constructor <;> intro h <;> linarith

/-- Interface characterization `example1Phi p = n ↔ ‖p‖ = n + 1 / 2` as concentric circles. -/
theorem example1_levelInterface_iff (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    example1Phi p = (n : ℝ) ↔ ‖p‖ = (n : ℝ) + 1 / 2 := by
  rw [example1Phi_def]
  constructor <;> intro h <;> linarith

/-- On the disk `‖p‖ ≤ N`, the `N`-layer level-set construction with levels `i_n = n`, spacing
`Δi = 1`, and concentric circle signed distances `d_n(q) = ‖q‖ - (n + 1 / 2)` coincides
pointwise with `example1Phi`. -/
theorem example1_eq_multilayerLevelSet {N : ℕ} (hN : 0 < N)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ ≤ (N : ℝ)) :
    multilayerLevelSet hN (fun n : Fin N ↦ (n.1 : ℝ)) 1
      (fun n q ↦ ‖q‖ - ((n.1 : ℝ) + 1 / 2)) p = example1Phi p := by
  have hex : ∃ k : Fin N, |‖p‖ - ((k.1 : ℝ) + 1 / 2)| ≤ 1 / 2 := by
    rcases lt_or_eq_of_le hp with hlt | heq
    · let m := ⌊‖p‖⌋₊
      have hm_lt : m < N := (Nat.floor_lt (norm_nonneg p)).mpr hlt
      refine ⟨⟨m, hm_lt⟩, abs_le.mpr ⟨?_, ?_⟩⟩
      · have hle : (m : ℝ) ≤ ‖p‖ := Nat.floor_le (norm_nonneg p)
        linarith
      · have hgt : ‖p‖ < (m : ℝ) + 1 := Nat.lt_floor_add_one ‖p‖
        linarith
    · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_⟩
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN, Nat.cast_one]
      rw [heq]
      dsimp only
      rw [hcast, abs_le]
      constructor <;> linarith
  obtain ⟨k, hk⟩ := hex
  set nx := closestPhaseIndex hN (fun n : Fin N ↦ ‖p‖ - ((n.1 : ℝ) + 1 / 2))
  have hnx : |‖p‖ - ((nx.1 : ℝ) + 1 / 2)| ≤ 1 / 2 :=
    (abs_apply_closestPhaseIndex_le hN (fun n : Fin N ↦ ‖p‖ - ((n.1 : ℝ) + 1 / 2)) k).trans hk
  rw [multilayerLevelSet_def, clampHalfStep_eq_self (abs_le.mp hnx), example1Phi_def]
  ring

/-- Center `(-1, 0)` of the left disk in the two-disk planar configuration. -/
def example2Center0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]

/-- Center `(1, 0)` of the right disk in the two-disk planar configuration. -/
def example2Center1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

private theorem norm_example2Center0_sub_example2Center1 :
    ‖example2Center0 - example2Center1‖ = 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
  simp [example2Center0, example2Center1, Fin.sum_univ_two]
  norm_num

/-- Signed distance `d_0(p) = ‖p - (-1, 0)‖ - 3 / 10` to the left circle of radius `3 / 10`. -/
def example2d0 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖p - example2Center0‖ - 3 / 10

/-- Unfolding equation for `example2d0`. -/
theorem example2d0_def (p : EuclideanSpace ℝ (Fin 2)) :
    example2d0 p = ‖p - example2Center0‖ - 3 / 10 := by rfl

/-- Reversed-sign distance `d_1(p) = 3 / 10 - ‖p - (1, 0)‖` to the right circle of radius
`3 / 10`. -/
def example2d1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 / 10 - ‖p - example2Center1‖

/-- Unfolding equation for `example2d1`. -/
theorem example2d1_def (p : EuclideanSpace ℝ (Fin 2)) :
    example2d1 p = 3 / 10 - ‖p - example2Center1‖ := by rfl

/-- Two-phase planar level-set function representing two disjoint disks of radius `3 / 10` at
levels `0` and `1` with unit level spacing. -/
def example2Phi (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if |example2d0 p| < |example2d1 p| then
    clampHalfStep 1 (example2d0 p)
  else
    1 + clampHalfStep 1 (example2d1 p)

/-- Unfolding equation for `example2Phi`. -/
theorem example2Phi_def (p : EuclideanSpace ℝ (Fin 2)) :
    example2Phi p =
      if |example2d0 p| < |example2d1 p| then
        clampHalfStep 1 (example2d0 p)
      else
        1 + clampHalfStep 1 (example2d1 p) := by rfl

/-- Zero-level interface characterization `example2Phi p = 0 ↔ ‖p - (-1, 0)‖ = 3 / 10`. -/
theorem example2_zero_levelInterface_iff (p : EuclideanSpace ℝ (Fin 2)) :
    example2Phi p = 0 ↔ ‖p - example2Center0‖ = 3 / 10 := by
  rw [example2Phi_def]
  split_ifs with hlt
  · rw [clampHalfStep_eq_zero_iff zero_lt_one, example2d0_def, sub_eq_zero]
  · simp only [example2d0_def, example2d1_def] at hlt ⊢
    constructor
    · intro h0
      have hcl := clampHalfStep_mem_Icc (zero_le_one (α := ℝ)) (3 / 10 - ‖p - example2Center1‖)
      linarith [hcl.1]
    · intro hr
      exfalso
      have htri : ‖example2Center0 - example2Center1‖ ≤
          ‖p - example2Center1‖ + ‖p - example2Center0‖ := by
        calc ‖example2Center0 - example2Center1‖
            = ‖(p - example2Center1) - (p - example2Center0)‖ := by congr 1; abel
          _ ≤ ‖p - example2Center1‖ + ‖p - example2Center0‖ := norm_sub_le _ _
      have hd1 : 7 / 5 ≤ ‖p - example2Center1‖ - 3 / 10 := by
        linarith [norm_example2Center0_sub_example2Center1, htri, hr]
      have habs0 : |‖p - example2Center0‖ - 3 / 10| = 0 := by simp [hr]
      have habs1 : 7 / 5 ≤ |3 / 10 - ‖p - example2Center1‖| := by
        rw [abs_sub_comm]
        exact hd1.trans (le_abs_self _)
      linarith

/-- Unit-level interface characterization `example2Phi p = 1 ↔ ‖p - (1, 0)‖ = 3 / 10`. -/
theorem example2_one_levelInterface_iff (p : EuclideanSpace ℝ (Fin 2)) :
    example2Phi p = 1 ↔ ‖p - example2Center1‖ = 3 / 10 := by
  rw [example2Phi_def]
  split_ifs with hlt
  · simp only [example2d0_def, example2d1_def] at hlt ⊢
    constructor
    · intro h1
      have hcl := clampHalfStep_mem_Icc (zero_le_one (α := ℝ)) (‖p - example2Center0‖ - 3 / 10)
      linarith [hcl.2]
    · intro hr
      exfalso
      have habs1 : |3 / 10 - ‖p - example2Center1‖| = 0 := by simp [hr]
      linarith [abs_nonneg (‖p - example2Center0‖ - 3 / 10)]
  · rw [example2d1_def]
    constructor
    · intro h1
      have hcl : clampHalfStep 1 (3 / 10 - ‖p - example2Center1‖) = 0 := by linarith
      rw [clampHalfStep_eq_zero_iff zero_lt_one] at hcl
      linarith
    · intro hr
      rw [hr, sub_self, (clampHalfStep_eq_zero_iff zero_lt_one).mpr rfl, add_zero]

/-- Zero-sublevel characterization `example2Phi p < 0 ↔ ‖p - (-1, 0)‖ < 3 / 10`. -/
theorem example2_zero_sublevelSet_iff (p : EuclideanSpace ℝ (Fin 2)) :
    example2Phi p < 0 ↔ ‖p - example2Center0‖ < 3 / 10 := by
  rw [example2Phi_def]
  split_ifs with hlt
  · rw [clampHalfStep_lt_zero_iff zero_lt_one, example2d0_def, sub_lt_zero]
  · simp only [example2d0_def, example2d1_def] at hlt ⊢
    constructor
    · intro h0
      have hcl := clampHalfStep_mem_Icc (zero_le_one (α := ℝ)) (3 / 10 - ‖p - example2Center1‖)
      linarith [hcl.1]
    · intro hr
      exfalso
      have htri : ‖example2Center0 - example2Center1‖ ≤
          ‖p - example2Center1‖ + ‖p - example2Center0‖ := by
        calc ‖example2Center0 - example2Center1‖
            = ‖(p - example2Center1) - (p - example2Center0)‖ := by congr 1; abel
          _ ≤ ‖p - example2Center1‖ + ‖p - example2Center0‖ := norm_sub_le _ _
      have habs0 : |‖p - example2Center0‖ - 3 / 10| ≤ 3 / 10 := by
        rw [abs_le]
        exact ⟨by linarith [norm_nonneg (p - example2Center0)], by linarith⟩
      have hd1 : 7 / 5 < ‖p - example2Center1‖ - 3 / 10 := by
        linarith [norm_example2Center0_sub_example2Center1, htri, hr]
      have habs1 : 7 / 5 < |3 / 10 - ‖p - example2Center1‖| := by
        rw [abs_sub_comm]
        exact hd1.trans_le (le_abs_self _)
      linarith

/-- Unit-sublevel characterization `example2Phi p < 1 ↔ 3 / 10 < ‖p - (1, 0)‖`. -/
theorem example2_one_sublevelSet_iff (p : EuclideanSpace ℝ (Fin 2)) :
    example2Phi p < 1 ↔ 3 / 10 < ‖p - example2Center1‖ := by
  rw [example2Phi_def]
  split_ifs with hlt
  · simp only [example2d0_def, example2d1_def] at hlt ⊢
    constructor
    · intro _
      by_contra hle
      push Not at hle
      have htri : ‖example2Center0 - example2Center1‖ ≤
          ‖p - example2Center0‖ + ‖p - example2Center1‖ := by
        calc ‖example2Center0 - example2Center1‖
            = ‖example2Center1 - example2Center0‖ := norm_sub_rev _ _
          _ = ‖(p - example2Center0) - (p - example2Center1)‖ := by congr 1; abel
          _ ≤ ‖p - example2Center0‖ + ‖p - example2Center1‖ := norm_sub_le _ _
      have habs1 : |3 / 10 - ‖p - example2Center1‖| ≤ 3 / 10 := by
        rw [abs_le]
        exact ⟨by linarith, by linarith [norm_nonneg (p - example2Center1)]⟩
      have hd0 : 7 / 5 ≤ ‖p - example2Center0‖ - 3 / 10 := by
        linarith [norm_example2Center0_sub_example2Center1, htri, hle]
      have habs0 : 7 / 5 ≤ |‖p - example2Center0‖ - 3 / 10| := hd0.trans (le_abs_self _)
      linarith
    · intro _
      have hcl := clampHalfStep_mem_Icc (zero_le_one (α := ℝ)) (‖p - example2Center0‖ - 3 / 10)
      linarith [hcl.2]
  · rw [example2d1_def]
    constructor
    · intro h1
      have hcl : clampHalfStep 1 (3 / 10 - ‖p - example2Center1‖) < 0 := by linarith
      rw [clampHalfStep_lt_zero_iff zero_lt_one] at hcl
      linarith
    · intro hr
      have hcl : clampHalfStep 1 (3 / 10 - ‖p - example2Center1‖) < 0 :=
        (clampHalfStep_lt_zero_iff zero_lt_one).mpr (by linarith)
      linarith

/-! ### Section 2.3 & 3.3.1: Reinitialization (`\eqref{reinitialization}`–`\eqref{eqn2.12}`) -/

/-- Steady-state signed-distance reinitialization fields `ψ_n` associated with the `i_n`-level
interfaces of `φ`: each `U_n` is an open neighborhood of `levelInterface φ lvl n` on which `ψ_n`
satisfies the eikonal identity `EuclideanGeometry.IsEikonalOn (ψ n) (U n)`, while globally the sign
and zero set of `ψ_n` agree with `φ - i_n`. -/
structure ReinitSignedFields {d N : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lvl : Fin N → ℝ) (U : Fin N → Set (EuclideanSpace ℝ (Fin d)))
    (ψ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Each tubular neighborhood `U n` is open. -/
  isOpen_tube : ∀ n, IsOpen (U n)
  /-- Each `n`-th interface is contained in `U n`. -/
  interface_subset : ∀ n, levelInterface φ lvl n ⊆ U n
  /-- The zero set of `ψ n` coincides with `{x | φ x = lvl n}`. -/
  zero_iff : ∀ n x, ψ n x = 0 ↔ φ x = lvl n
  /-- Strict positivity of `ψ n` coincides with `{x | lvl n < φ x}`. -/
  pos_iff : ∀ n x, 0 < ψ n x ↔ lvl n < φ x
  /-- Strict negativity of `ψ n` coincides with `{x | φ x < lvl n}`. -/
  neg_iff : ∀ n x, ψ n x < 0 ↔ φ x < lvl n
  /-- Each `ψ n` satisfies `‖∇ψ_n‖ = 1` on `U n`. -/
  eikonal_on : ∀ n, EuclideanGeometry.IsEikonalOn (ψ n) (U n)

/-- Reinitialized multilayer level-set function assembled from signed-distance fields `ψ_n`. -/
def reinitializeMultilayer {α : Type*} {N : ℕ} (hN : 0 < N) (lvl : Fin N → ℝ) (Δi : ℝ)
    (ψ : Fin N → α → ℝ) (x : α) : ℝ :=
  multilayerLevelSet hN lvl Δi ψ x

/-- Unfolding equation for `reinitializeMultilayer`. -/
theorem reinitializeMultilayer_def {α : Type*} {N : ℕ} (hN : 0 < N) (lvl : Fin N → ℝ) (Δi : ℝ)
    (ψ : Fin N → α → ℝ) (x : α) :
    reinitializeMultilayer hN lvl Δi ψ x = multilayerLevelSet hN lvl Δi ψ x := by rfl

/-- Explicit two-phase (`N = 2`) reinitialization formula holding unconditionally for all `x`,
with ties `|ψ 0 x| = |ψ 1 x|` resolved to phase `1`. -/
theorem reinitializeMultilayer_two {α : Type*} (lvl : Fin 2 → ℝ) (Δi : ℝ)
    (ψ : Fin 2 → α → ℝ) (x : α) :
    reinitializeMultilayer (by omega) lvl Δi ψ x =
      if |ψ 0 x| < |ψ 1 x| then
        lvl 0 + clampHalfStep Δi (ψ 0 x)
      else
        lvl 1 + clampHalfStep Δi (ψ 1 x) := by
  rw [reinitializeMultilayer_def, multilayerLevelSet_def]
  set nx := closestPhaseIndex (by omega : 0 < 2) (fun n ↦ ψ n x) with hnx_def
  split_ifs with hlt
  · have hnx0 : nx = 0 := by
      obtain ⟨k, hk⟩ := nx
      interval_cases k
      · rfl
      · exfalso
        have hmin := abs_apply_closestPhaseIndex_le (by omega : 0 < 2) (fun n ↦ ψ n x) 0
        rw [← hnx_def] at hmin
        have h1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
        rw [h1] at hmin
        linarith
    rw [hnx0]
  · have hle0 : |ψ 1 x| ≤ |ψ 0 x| := not_lt.mp hlt
    have hforall : ∀ m : Fin 2, |ψ 1 x| ≤ |ψ m x| := by
      intro ⟨m, hm⟩
      interval_cases m
      · exact hle0
      · exact le_rfl
    have h1le : (1 : Fin 2) ≤ nx :=
      le_closestPhaseIndex_of_forall_le (by omega : 0 < 2) (fun n ↦ ψ n x) hforall
    have hnx1 : nx = 1 := by
      ext
      have hlt2 := nx.isLt
      change 1 ≤ nx.1 at h1le
      omega
    rw [hnx1]

/-- Identification of `example2Phi` as a two-layer `multilayerLevelSet` with `lvl = ![0, 1]`,
`Δi = 1`, and `d = ![example2d0, example2d1]`. -/
theorem example2Phi_eq_multilayerLevelSet (p : EuclideanSpace ℝ (Fin 2)) :
    example2Phi p =
      multilayerLevelSet (N := 2) (by omega) ![0, 1] 1 ![example2d0, example2d1] p := by
  rw [← reinitializeMultilayer_def, reinitializeMultilayer_two]
  simp [example2Phi_def]

/-- Interface preservation under multilayer reinitialization: if `lvl` is an arithmetic sequence
with positive spacing `Δi` and each `ψ n` has zero set `{φ = lvl n}`, then every `n`-th level
interface of `reinitializeMultilayer hN lvl Δi ψ` equals `levelInterface φ lvl n`. -/
theorem reinitializeMultilayer_levelInterface_eq {α : Type*} {N : ℕ} (hN : 0 < N)
    {lvl : Fin N → ℝ} {Δi : ℝ} (harith : ArithmeticLevels lvl Δi)
    {φ : α → ℝ} {ψ : Fin N → α → ℝ}
    (hzero : ∀ (n : Fin N) (x : α), ψ n x = 0 ↔ φ x = lvl n) (n : Fin N) :
    levelInterface (reinitializeMultilayer hN lvl Δi ψ) lvl n = levelInterface φ lvl n := by
  have hlvl : StrictMono lvl := monotone_arithmeticLevels harith
  ext x
  simp only [mem_levelInterface_iff, reinitializeMultilayer_def, multilayerLevelSet_def]
  set nx := closestPhaseIndex hN (fun m ↦ ψ m x)
  constructor
  · intro heq
    have hcl := clampHalfStep_mem_Icc harith.pos.le (ψ nx x)
    have hnx_eq : nx = n := by
      rcases lt_trichotomy nx n with hlt | h_eq | hgt
      · exfalso
        linarith [harith.gap_ge hlt, hcl.2, harith.pos]
      · exact h_eq
      · exfalso
        linarith [harith.gap_ge hgt, hcl.1, harith.pos]
    rw [hnx_eq] at heq
    have hclamp0 : clampHalfStep Δi (ψ n x) = 0 := by linarith
    exact (hzero n x).mp ((clampHalfStep_eq_zero_iff harith.pos).mp hclamp0)
  · intro hφ
    have hψn : ψ n x = 0 := (hzero n x).mpr hφ
    have hψnx_le : |ψ nx x| ≤ |ψ n x| := abs_apply_closestPhaseIndex_le hN (fun m ↦ ψ m x) n
    rw [hψn, abs_zero] at hψnx_le
    have hψnx : ψ nx x = 0 := abs_eq_zero.mp (le_antisymm hψnx_le (abs_nonneg _))
    have hφ_nx : φ x = lvl nx := (hzero nx x).mp hψnx
    have hnx_eq : nx = n := hlvl.injective (hφ_nx.symm.trans hφ)
    rw [hψnx, (clampHalfStep_eq_zero_iff harith.pos).mpr rfl, add_zero, hnx_eq]

/-- Concrete instantiation of `ReinitSignedFields` for `example1Phi` across any number `N` of
concentric circular interfaces `‖p‖ = n + 1 / 2` on the punctured plane `{0}ᶜ`. -/
theorem example1_reinitSignedFields (N : ℕ) :
    ReinitSignedFields example1Phi (fun n : Fin N ↦ (n.1 : ℝ))
      (fun _ ↦ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))))
      (fun n ↦ EuclideanGeometry.sphereSignedDist (d := 2) ((n.1 : ℝ) + 1 / 2)) := by
  refine
    { isOpen_tube := fun _ ↦ isOpen_compl_singleton
      interface_subset := fun n p hp ↦ ?_
      zero_iff := fun n p ↦ ?_
      pos_iff := fun n p ↦ ?_
      neg_iff := fun n p ↦ ?_
      eikonal_on := fun n ↦ EuclideanGeometry.isEikonalOn_sphereSignedDist ((n.1 : ℝ) + 1 / 2) }
  · rw [mem_levelInterface_iff, example1_levelInterface_iff] at hp
    rw [mem_compl_singleton_iff]
    intro hp0
    rw [hp0, norm_zero] at hp
    have hnn : (0 : ℝ) ≤ (n.1 : ℝ) := Nat.cast_nonneg n.1
    linarith
  · rw [EuclideanGeometry.sphereSignedDist_apply, example1Phi_def]
    constructor <;> intro h <;> linarith
  · rw [EuclideanGeometry.sphereSignedDist_apply, example1Phi_def]
    constructor <;> intro h <;> linarith
  · rw [EuclideanGeometry.sphereSignedDist_apply, example1Phi_def]
    constructor <;> intro h <;> linarith

/-! ### Section 2.4: Moving interfaces (`lihunleu25.tex:241-328`) -/

/-- Level-set normal-velocity evolution equation `∂_t φ + v_n ‖∇_x φ‖ = 0` on `ℝ^d \ {0}`. -/
def NormalMotionLaw {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (vn : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
    x ≠ 0 →
      deriv (fun s ↦ φ x s) t + vn x t * ‖fderiv ℝ (fun y ↦ φ y t) x‖ = 0

/-- Exact signed-distance sphere evolution `φ(x, t) = ‖x‖ - (r₀ + v_n t)` satisfies
`NormalMotionLaw` with constant normal speed `v_n` at every `x ≠ 0`. -/
theorem normal_motion_circle_pde {d : ℕ} (r₀ vn : ℝ) :
    NormalMotionLaw (fun (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) ↦ ‖x‖ - (r₀ + vn * t))
      (fun _ _ ↦ vn) := by
  intro x t hx
  have hdt : HasDerivAt (fun s : ℝ ↦ ‖x‖ - (r₀ + vn * s)) (-vn) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ r₀ + vn * s) vn t := by
      simpa using ((hasDerivAt_id t).const_mul vn).const_add r₀
    have hsub : HasDerivAt (fun s : ℝ ↦ ‖x‖ - (r₀ + vn * s)) (0 - vn) t :=
      (hasDerivAt_const t ‖x‖).sub h1
    convert hsub using 1
    ring
  have hnorm_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x :=
    differentiableAt_id.norm ℝ hx
  have hfd_sub : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ - (r₀ + vn * t)) x =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x :=
    fderiv_sub_const (r₀ + vn * t)
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_of_ne x 0 hx
  have hnorm_fd : ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x‖ = 1 :=
    norm_fderiv_norm hnorm_diff
  rw [hdt.deriv, hfd_sub, hnorm_fd]
  ring

/-- An expanding inner circle of initial radius `1` (`v_n = 1`) and a shrinking outer concentric
circle of initial radius `2` (`v_n = -1`), represented by `φ_in(x, t) = ‖x‖ - (1 + t)` and
`φ_out(x, t) = ‖x‖ - (2 - t)` in `ℝ²`, both satisfy `NormalMotionLaw` and for `t ∈ [0, 2]` have
coinciding zero-level interfaces if and only if `t = 1 / 2` (meeting on the common circle of
radius `3 / 2`). -/
theorem normal_motion_two_circles_meet :
    let φ_in : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun x t ↦ EuclideanGeometry.sphereSignedDist (1 + 1 * t) x
    let φ_out : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun x t ↦ EuclideanGeometry.sphereSignedDist (2 + (-1) * t) x
    NormalMotionLaw φ_in (fun _ _ ↦ 1) ∧
    NormalMotionLaw φ_out (fun _ _ ↦ -1) ∧
    (∀ t ∈ Icc (0 : ℝ) 2,
      EuclideanGeometry.levelSet (fun x ↦ φ_in x t) 0 =
        EuclideanGeometry.levelSet (fun x ↦ φ_out x t) 0 ↔ t = 1 / 2) ∧
    EuclideanGeometry.levelSet (fun x ↦ φ_in x (1 / 2)) 0 =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (3 / 2) := by
  intro φ_in φ_out
  have hsphere : ∀ r : ℝ,
      EuclideanGeometry.levelSet (fun x : EuclideanSpace ℝ (Fin 2) ↦
        EuclideanGeometry.sphereSignedDist r x) 0 =
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) r := by
    intro r
    ext x
    rw [EuclideanGeometry.mem_levelSet_iff, EuclideanGeometry.sphereSignedDist_apply,
      sub_eq_zero, Metric.mem_sphere, dist_zero_right]
  refine ⟨normal_motion_circle_pde 1 1, normal_motion_circle_pde 2 (-1), ?_, ?_⟩
  · intro t ht
    rw [hsphere (1 + 1 * t), hsphere (2 + (-1) * t)]
    constructor
    · intro heq
      let x₀ : EuclideanSpace ℝ (Fin 2) := (1 + 1 * t) • EuclideanGeometry.stdBasisVec 0
      have hx₀_norm : ‖x₀‖ = 1 + 1 * t := by
        rw [norm_smul, Real.norm_eq_abs, EuclideanGeometry.norm_stdBasisVec, mul_one,
          abs_of_nonneg (by linarith [ht.1])]
      have hx₀_in : x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (1 + 1 * t) := by
        rw [Metric.mem_sphere, dist_zero_right]
        exact hx₀_norm
      have hx₀_out : x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) (2 + (-1) * t) :=
        heq ▸ hx₀_in
      rw [Metric.mem_sphere, dist_zero_right, hx₀_norm] at hx₀_out
      linarith
    · rintro rfl
      norm_num
  · rw [hsphere]
    norm_num

/-- Exact radius `r(t) = √(r₀² - 2 κ_mult t)` of a planar circle shrinking with normal speed
`v_n = -κ_mult κ = -κ_mult / r`. -/
def shrinkingRadius (r₀ κ_mult t : ℝ) : ℝ :=
  Real.sqrt (r₀ ^ 2 - 2 * κ_mult * t)

/-- Unfolding equation for `shrinkingRadius`. -/
theorem shrinkingRadius_def (r₀ κ_mult t : ℝ) :
    shrinkingRadius r₀ κ_mult t = Real.sqrt (r₀ ^ 2 - 2 * κ_mult * t) := by rfl

/-- Time derivative `r'(t) = -κ_mult / r(t)` prior to extinction (`2 κ_mult t < r₀²`). -/
theorem shrinkingRadius_hasDerivAt {r₀ κ_mult t : ℝ} (hpos : 0 < r₀ ^ 2 - 2 * κ_mult * t) :
    HasDerivAt (shrinkingRadius r₀ κ_mult) (-κ_mult / shrinkingRadius r₀ κ_mult t) t := by
  have hinner : HasDerivAt (fun s : ℝ ↦ r₀ ^ 2 - 2 * κ_mult * s) (-2 * κ_mult) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * κ_mult * s) (2 * κ_mult) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * κ_mult)
    have hsub : HasDerivAt (fun s : ℝ ↦ r₀ ^ 2 - 2 * κ_mult * s) (0 - 2 * κ_mult) t :=
      (hasDerivAt_const t (r₀ ^ 2)).sub h1
    convert hsub using 1
    ring
  refine (hinner.sqrt hpos.ne').congr_deriv ?_
  rw [shrinkingRadius_def]
  field_simp [Real.sqrt_ne_zero'.2 hpos]

/-- Planar level-set mean-curvature PDE identity on the shrinking circle `‖x‖ = r(t)`: for
`φ(x, t) = ‖x‖ - shrinkingRadius r₀ κ_mult t`, the normal velocity `-κ_mult div(∇φ)` satisfies
`∂_t φ(x, t) + (-κ_mult div(∇φ)(x)) ‖∇φ(x, t)‖ = 0`. -/
theorem shrinkingRadius_mean_curvature_pde {r₀ κ_mult t : ℝ}
    (hpos : 0 < r₀ ^ 2 - 2 * κ_mult * t) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = shrinkingRadius r₀ κ_mult t) :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun y s ↦ EuclideanGeometry.sphereSignedDist (shrinkingRadius r₀ κ_mult s) y
    deriv (fun s ↦ φ x s) t +
      (-κ_mult * EuclideanGeometry.euclideanDiv (gradient (fun y ↦ φ y t)) x) *
        ‖fderiv ℝ (fun y ↦ φ y t) x‖ = 0 := by
  intro φ
  have hr_pos : 0 < shrinkingRadius r₀ κ_mult t := Real.sqrt_pos.mpr hpos
  have hx_pos : 0 < ‖x‖ := hx.symm ▸ hr_pos
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  have hdt : HasDerivAt (fun s ↦ φ x s) (κ_mult / shrinkingRadius r₀ κ_mult t) t := by
    have hsub : HasDerivAt (fun s ↦ ‖x‖ - shrinkingRadius r₀ κ_mult s)
        (0 - (-κ_mult / shrinkingRadius r₀ κ_mult t)) t :=
      (hasDerivAt_const t ‖x‖).sub (shrinkingRadius_hasDerivAt hpos)
    simpa only [φ, EuclideanGeometry.sphereSignedDist_apply, zero_sub, neg_div, neg_neg] using hsub
  have hdiv : EuclideanGeometry.euclideanDiv (gradient (fun y ↦ φ y t)) x = ‖x‖⁻¹ := by
    change EuclideanGeometry.euclideanDiv
      (gradient (EuclideanGeometry.sphereSignedDist (shrinkingRadius r₀ κ_mult t))) x = ‖x‖⁻¹
    rw [← EuclideanGeometry.trace_euclideanHessian_eq_euclideanDiv_gradient,
      EuclideanGeometry.euclideanHessian_sphereSignedDist _ hx_ne]
    have hsq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
      ↓reduceIte]
    field_simp [hx_pos.ne']
    linarith [hsq]
  have hnorm_fd : ‖fderiv ℝ (fun y ↦ φ y t) x‖ = 1 := by
    have hnorm_diff : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) x :=
      differentiableAt_id.norm ℝ hx_ne
    have : Nontrivial (EuclideanSpace ℝ (Fin 2)) := nontrivial_of_ne x 0 hx_ne
    change ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ - shrinkingRadius r₀ κ_mult t) x‖ = 1
    rw [fderiv_sub_const, norm_fderiv_norm hnorm_diff]
  rw [hdt.deriv, hdiv, hx, hnorm_fd]
  field_simp [hr_pos.ne']
  ring

/-- Collision before independent extinction for concentric planar circles under curvature-scaled
shrinkage: an inner circle with `(r₀, κ_mult) = (2, 1)` vanishes at `t = 2`, an uncoupled outer
circle with `(r₀, κ_mult) = (4, 5)` would vanish at `t = 8 / 5`, and the two radii coincide earlier
at `t = 3 / 2 < 8 / 5` with common radius `1`. -/
theorem shrinkingRadius_collision_before_extinction :
    shrinkingRadius 2 1 2 = 0 ∧
    shrinkingRadius 4 5 (8 / 5) = 0 ∧
    (3 / 2 : ℝ) < 8 / 5 ∧
    shrinkingRadius 2 1 (3 / 2) = 1 ∧
    shrinkingRadius 4 5 (3 / 2) = 1 := by
  simp only [shrinkingRadius_def]
  refine ⟨?_, ?_, by norm_num, ?_, ?_⟩ <;> norm_num

end Papers.arxiv_2510_16413
