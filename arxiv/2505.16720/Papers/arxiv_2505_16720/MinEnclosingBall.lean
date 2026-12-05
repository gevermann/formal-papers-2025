module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnús M. Halldórsson, Nicolaos Matsakis,
   Pavel Veselý, "Streaming Diameter of High-Dimensional Points", arXiv:2505.16720,
   https://arxiv.org/abs/2505.16720. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.Finset.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum Enclosing Balls, Approximation Predicates, and the Half-Space Lemma

This module defines the Euclidean extent problems studied in `arXiv:2505.16720`
("Streaming Diameter of High-Dimensional Points", Section 2) and establishes the core geometric
properties of Minimum Enclosing Balls (MEBs) in real inner product spaces:

* `IsMinEnclosingBall`, `IsApproxMEB`, `IsApproxFN`, `IsApproxFP`, `IsApproxCoreset`
* Existence and uniqueness of the MEB for every nonempty compact set in a proper real inner
  product space (`existsUnique_isMinEnclosingBall_of_isCompact`, `compactMebCenter`,
  `compactMebRadius`, and the `Finset` specializations `finsetMebCenter`, `finsetMebRadius`)
* Lemma 1 (`lm:halfspace`, Lemma 2.2 in Bădoiu–Har-Peled–Indyk 2002):
  `exists_boundary_mem_halfspace_of_isMinEnclosingBall`, together with its Pythagorean distance
  corollary `exists_boundary_dist_sq_ge_of_isMinEnclosingBall`
* The dual barycentric contact characterization for the MEB of a finite union of closed balls
  (`exists_barycentric_weights_of_meb_iUnion_closedBall`), used in the unconditional proof of the
  Chan–Pathak MEB union theorem (`th:chanPathak`).
-/

public section

namespace Papers.arxiv_2505_16720

open scoped RealInnerProductSpace BigOperators

/-! ### 1. Extent Problem Predicates -/

/-- A closed ball `Metric.closedBall c r` is a Minimum Enclosing Ball (MEB) of `K` if `0 ≤ r`,
`K ⊆ Metric.closedBall c r`, and every closed ball containing `K` has radius at least `r`. -/
def IsMinEnclosingBall {E : Type*} [PseudoMetricSpace E] (K : Set E) (c : E) (r : ℝ) : Prop :=
  0 ≤ r ∧ K ⊆ Metric.closedBall c r ∧
    ∀ c' : E, ∀ r' : ℝ, K ⊆ Metric.closedBall c' r' → r ≤ r'

/-- Characterization of `IsMinEnclosingBall`. -/
theorem isMinEnclosingBall_iff {E : Type*} [PseudoMetricSpace E] (K : Set E) (c : E) (r : ℝ) :
    IsMinEnclosingBall K c r ↔
      0 ≤ r ∧ K ⊆ Metric.closedBall c r ∧
        ∀ c' : E, ∀ r' : ℝ, K ⊆ Metric.closedBall c' r' → r ≤ r' :=
  Iff.rfl

/-- A ball `Metric.closedBall c r` is an `α`-approximate MEB of `K` (`α`-MEB) if it encloses `K`
and its radius is at most `α` times the radius of any MEB of `K`. -/
def IsApproxMEB {E : Type*} [PseudoMetricSpace E] (α : ℝ) (K : Set E) (c : E) (r : ℝ) : Prop :=
  K ⊆ Metric.closedBall c r ∧ ∀ c' : E, ∀ r' : ℝ, IsMinEnclosingBall K c' r' → r ≤ α * r'

/-- Characterization of `IsApproxMEB`. -/
theorem isApproxMEB_iff {E : Type*} [PseudoMetricSpace E] (α : ℝ) (K : Set E) (c : E) (r : ℝ) :
    IsApproxMEB α K c r ↔
      K ⊆ Metric.closedBall c r ∧ ∀ c' : E, ∀ r' : ℝ, IsMinEnclosingBall K c' r' → r ≤ α * r' :=
  Iff.rfl

/-- A point `x ∈ S` is an `α`-approximate farthest neighbor (`α`-FN) of a query point `q` in `S` if
`dist q p ≤ α * dist q x` for every `p ∈ S`. -/
def IsApproxFN {E : Type*} [PseudoMetricSpace E] (α : ℝ) (S : Set E) (q x : E) : Prop :=
  x ∈ S ∧ ∀ p ∈ S, dist q p ≤ α * dist q x

/-- Characterization of `IsApproxFN`. -/
theorem isApproxFN_iff {E : Type*} [PseudoMetricSpace E] (α : ℝ) (S : Set E) (q x : E) :
    IsApproxFN α S q x ↔ x ∈ S ∧ ∀ p ∈ S, dist q p ≤ α * dist q x :=
  Iff.rfl

/-- A pair `(a, b) ∈ S × S` is an `α`-approximate farthest pair (`α`-FP) of `S` if
`dist p q ≤ α * dist a b` for all `p, q ∈ S`. -/
def IsApproxFP {E : Type*} [PseudoMetricSpace E] (α : ℝ) (S : Set E) (pair : E × E) : Prop :=
  pair.1 ∈ S ∧ pair.2 ∈ S ∧ ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ α * dist pair.1 pair.2

/-- Characterization of `IsApproxFP`. -/
theorem isApproxFP_iff {E : Type*} [PseudoMetricSpace E] (α : ℝ) (S : Set E) (pair : E × E) :
    IsApproxFP α S pair ↔
      pair.1 ∈ S ∧ pair.2 ∈ S ∧ ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ α * dist pair.1 pair.2 :=
  Iff.rfl

/-- A subset `S' ⊆ S` is an `α`-coreset for the MEB of `S` if `S'` has a minimum enclosing ball
whose `α`-expansion contains every point of `S`. -/
def IsApproxCoreset {E : Type*} [PseudoMetricSpace E] (α : ℝ) (S S' : Set E) : Prop :=
  S' ⊆ S ∧ ∃ c : E, ∃ r : ℝ, IsMinEnclosingBall S' c r ∧ S ⊆ Metric.closedBall c (α * r)

/-- Characterization of `IsApproxCoreset`. -/
theorem isApproxCoreset_iff {E : Type*} [PseudoMetricSpace E] (α : ℝ) (S S' : Set E) :
    IsApproxCoreset α S S' ↔
      S' ⊆ S ∧ ∃ c : E, ∃ r : ℝ, IsMinEnclosingBall S' c r ∧ S ⊆ Metric.closedBall c (α * r) :=
  Iff.rfl

/-! ### 2. Basic Properties, Existence, and Uniqueness of the MEB -/

/-- The radius of a minimal enclosing ball is nonnegative. -/
theorem IsMinEnclosingBall.radius_nonneg {E : Type*} [PseudoMetricSpace E]
    {K : Set E} {c : E} {r : ℝ} (h : IsMinEnclosingBall K c r) : 0 ≤ r :=
  h.1

/-- Every point of `K` lies in its minimal enclosing ball. -/
theorem IsMinEnclosingBall.subset {E : Type*} [PseudoMetricSpace E]
    {K : Set E} {c : E} {r : ℝ} (h : IsMinEnclosingBall K c r) :
    K ⊆ Metric.closedBall c r :=
  h.2.1

/-- Every point of `K` has distance at most `r` from the MEB center `c`. -/
theorem IsMinEnclosingBall.dist_le {E : Type*} [PseudoMetricSpace E]
    {K : Set E} {c : E} {r : ℝ} (h : IsMinEnclosingBall K c r) {x : E} (hx : x ∈ K) :
    dist x c ≤ r :=
  Metric.mem_closedBall.mp (h.2.1 hx)

/-- Any closed ball enclosing `K` has radius at least the MEB radius. -/
theorem IsMinEnclosingBall.le_radius {E : Type*} [PseudoMetricSpace E]
    {K : Set E} {c : E} {r : ℝ} (h : IsMinEnclosingBall K c r)
    {c' : E} {r' : ℝ} (hsub : K ⊆ Metric.closedBall c' r') :
    r ≤ r' :=
  h.2.2 c' r' hsub

/-- Monotonicity of MEB radius with respect to set inclusion. -/
theorem IsMinEnclosingBall.radius_mono {E : Type*} [PseudoMetricSpace E]
    {K₁ K₂ : Set E} {c₁ c₂ : E} {r₁ r₂ : ℝ}
    (h₁ : IsMinEnclosingBall K₁ c₁ r₁) (h₂ : IsMinEnclosingBall K₂ c₂ r₂)
    (hsub : K₁ ⊆ K₂) : r₁ ≤ r₂ :=
  h₁.le_radius (hsub.trans h₂.subset)

/-- The MEB of a singleton `{p}` is `Metric.closedBall p 0`. -/
theorem isMinEnclosingBall_singleton {E : Type*} [PseudoMetricSpace E] (p : E) :
    IsMinEnclosingBall ({p} : Set E) p 0 := by
  refine ⟨le_rfl, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_singleton_iff] at hx
    simp [hx]
  · intro c' r' hsub
    have hp : dist p c' ≤ r' := Metric.mem_closedBall.mp (hsub (Set.mem_singleton p))
    exact dist_nonneg.trans hp

/-- Uniqueness of the MEB in any real inner product space (via the parallelogram law). -/
theorem IsMinEnclosingBall.unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : K.Nonempty) {c₁ c₂ : E} {r₁ r₂ : ℝ}
    (h₁ : IsMinEnclosingBall K c₁ r₁) (h₂ : IsMinEnclosingBall K c₂ r₂) :
    c₁ = c₂ ∧ r₁ = r₂ := by
  have hr : r₁ = r₂ := le_antisymm (h₁.le_radius h₂.subset) (h₂.le_radius h₁.subset)
  refine ⟨?_, hr⟩
  subst hr
  by_contra hne
  have hd_pos : 0 < ‖c₁ - c₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let m : E := (2 : ℝ)⁻¹ • (c₁ + c₂)
  have hmid : ∀ x ∈ K, ‖x - m‖ ^ 2 ≤ r₁ ^ 2 - (4 : ℝ)⁻¹ * ‖c₁ - c₂‖ ^ 2 := by
    intro x hx
    have hx₁ : ‖x - c₁‖ ≤ r₁ := by simpa [dist_eq_norm] using h₁.dist_le hx
    have hx₂ : ‖x - c₂‖ ≤ r₁ := by simpa [dist_eq_norm] using h₂.dist_le hx
    have hpar := parallelogram_law_with_norm ℝ (x - c₁) (x - c₂)
    have hadd : (x - c₁) + (x - c₂) = (2 : ℝ) • (x - m) := by
      simp only [m]
      module
    have hsub : (x - c₁) - (x - c₂) = c₂ - c₁ := by abel
    rw [hadd, hsub, norm_smul, Real.norm_ofNat, norm_sub_rev c₂ c₁] at hpar
    have hsq1 : ‖x - c₁‖ ^ 2 ≤ r₁ ^ 2 := by nlinarith [norm_nonneg (x - c₁), h₁.radius_nonneg]
    have hsq2 : ‖x - c₂‖ ^ 2 ≤ r₁ ^ 2 := by nlinarith [norm_nonneg (x - c₂), h₁.radius_nonneg]
    nlinarith [sq_nonneg ‖x - m‖, sq_nonneg ‖c₁ - c₂‖]
  rcases hK with ⟨x₀, hx₀⟩
  have hrad_nonneg : 0 ≤ r₁ ^ 2 - (4 : ℝ)⁻¹ * ‖c₁ - c₂‖ ^ 2 :=
    (sq_nonneg ‖x₀ - m‖).trans (hmid x₀ hx₀)
  let r' : ℝ := Real.sqrt (r₁ ^ 2 - (4 : ℝ)⁻¹ * ‖c₁ - c₂‖ ^ 2)
  have hsub' : K ⊆ Metric.closedBall m r' := by
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact Real.le_sqrt_of_sq_le (hmid x hx)
  have hle : r₁ ≤ r' := h₁.le_radius hsub'
  have hsq_le : r₁ ^ 2 ≤ r' ^ 2 := by
    have hr'_nn : 0 ≤ r' := Real.sqrt_nonneg _
    nlinarith [h₁.radius_nonneg, hr'_nn]
  rw [Real.sq_sqrt hrad_nonneg] at hsq_le
  nlinarith [sq_pos_of_pos hd_pos]

/-- Maximum distance from a point `c` to a nonempty compact set `K`. -/
private noncomputable def maxDist {E : Type*} [PseudoMetricSpace E]
    (K : Set E) (c : E) : ℝ :=
  sSup ((fun x ↦ dist x c) '' K)

private theorem dist_le_maxDist {E : Type*} [PseudoMetricSpace E]
    {K : Set E} (hcomp : IsCompact K) (c : E) {x : E} (hx : x ∈ K) :
    dist x c ≤ maxDist K c := by
  have hbdd : BddAbove ((fun y ↦ dist y c) '' K) :=
    (hcomp.image (continuous_id.dist continuous_const)).isBounded.bddAbove
  exact le_csSup hbdd ⟨x, hx, rfl⟩

private theorem maxDist_le_iff_of_isCompact {E : Type*} [PseudoMetricSpace E]
    {K : Set E} (hK : K.Nonempty) (hcomp : IsCompact K) {c : E} {r : ℝ} :
    maxDist K c ≤ r ↔ K ⊆ Metric.closedBall c r := by
  have hbdd : BddAbove ((fun y ↦ dist y c) '' K) :=
    (hcomp.image (continuous_id.dist continuous_const)).isBounded.bddAbove
  constructor
  · intro h x hx
    exact Metric.mem_closedBall.mpr ((le_csSup hbdd ⟨x, hx, rfl⟩).trans h)
  · intro h
    exact csSup_le (hK.image _) (fun y hy ↦ by
      rcases hy with ⟨z, hz, rfl⟩
      exact Metric.mem_closedBall.mp (h hz))

private theorem maxDist_nonneg {E : Type*} [PseudoMetricSpace E]
    {K : Set E} (hK : K.Nonempty) (hcomp : IsCompact K) (c : E) :
    0 ≤ maxDist K c := by
  rcases hK with ⟨x, hx⟩
  exact dist_nonneg.trans (dist_le_maxDist hcomp c hx)

private theorem continuous_maxDist {E : Type*} [PseudoMetricSpace E]
    {K : Set E} (hK : K.Nonempty) (hcomp : IsCompact K) :
    Continuous (maxDist K) := by
  refine Metric.continuous_iff.mpr fun c ε hε ↦ ⟨ε, hε, fun c' hc' ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 : maxDist K c' ≤ maxDist K c + dist c' c := by
    rw [maxDist_le_iff_of_isCompact hK hcomp]
    intro x hx
    rw [Metric.mem_closedBall]
    calc dist x c' ≤ dist x c + dist c c' := dist_triangle x c c'
      _ = dist x c + dist c' c := by rw [dist_comm c c']
      _ ≤ maxDist K c + dist c' c := by linarith [dist_le_maxDist hcomp c hx]
  have h2 : maxDist K c ≤ maxDist K c' + dist c' c := by
    rw [maxDist_le_iff_of_isCompact hK hcomp]
    intro x hx
    rw [Metric.mem_closedBall]
    calc dist x c ≤ dist x c' + dist c' c := dist_triangle x c' c
      _ ≤ maxDist K c' + dist c' c := by linarith [dist_le_maxDist hcomp c' hx]
  constructor <;> linarith

/-- Every nonempty compact subset of a proper real inner product space admits a unique minimal
enclosing closed ball. -/
theorem existsUnique_isMinEnclosingBall_of_isCompact {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {K : Set E} (hK : K.Nonempty) (hcomp : IsCompact K) :
    ∃! p : E × ℝ, IsMinEnclosingBall K p.1 p.2 := by
  rcases hK with ⟨x₀, hx₀⟩
  have hK' : K.Nonempty := ⟨x₀, hx₀⟩
  let R₀ : ℝ := maxDist K x₀
  have hR₀ : 0 ≤ R₀ := maxDist_nonneg hK' hcomp x₀
  let B₀ : Set E := Metric.closedBall x₀ (2 * R₀)
  have hB₀_comp : IsCompact B₀ := isCompact_closedBall x₀ (2 * R₀)
  have hB₀_ne : B₀.Nonempty := ⟨x₀, Metric.mem_closedBall_self (by linarith)⟩
  obtain ⟨c, hc_mem, hc_min⟩ :=
    hB₀_comp.exists_isMinOn hB₀_ne (continuous_maxDist hK' hcomp).continuousOn
  have hmin_all : ∀ c' : E, maxDist K c ≤ maxDist K c' := by
    intro c'
    by_cases hc' : c' ∈ B₀
    · exact hc_min hc'
    · have hgt : 2 * R₀ < dist c' x₀ := by
        simpa [B₀, Metric.mem_closedBall, not_le] using hc'
      have hx₀_mem : x₀ ∈ B₀ := Metric.mem_closedBall_self (by linarith)
      have hc_le : maxDist K c ≤ R₀ := hc_min hx₀_mem
      have hdist_le : dist x₀ c' ≤ maxDist K c' := dist_le_maxDist hcomp c' hx₀
      rw [dist_comm] at hdist_le
      linarith
  have hmeb : IsMinEnclosingBall K c (maxDist K c) := by
    refine ⟨maxDist_nonneg hK' hcomp c,
      (maxDist_le_iff_of_isCompact hK' hcomp).mp le_rfl, ?_⟩
    intro c' r' hsub'
    exact (hmin_all c').trans ((maxDist_le_iff_of_isCompact hK' hcomp).mpr hsub')
  refine ⟨(c, maxDist K c), hmeb, ?_⟩
  rintro ⟨c', r'⟩ h'
  have ⟨hc_eq, hr_eq⟩ := h'.unique hK' hmeb
  exact Prod.ext hc_eq hr_eq

/-- The unique center of the MEB of a nonempty compact subset `K`. -/
noncomputable def compactMebCenter {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (K : Set E) (hK : K.Nonempty) (hcomp : IsCompact K) : E :=
  (existsUnique_isMinEnclosingBall_of_isCompact hK hcomp).choose.1

/-- The unique radius of the MEB of a nonempty compact subset `K`. -/
noncomputable def compactMebRadius {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (K : Set E) (hK : K.Nonempty) (hcomp : IsCompact K) : ℝ :=
  (existsUnique_isMinEnclosingBall_of_isCompact hK hcomp).choose.2

/-- `(compactMebCenter K, compactMebRadius K)` is the MEB of `K`. -/
theorem isMinEnclosingBall_compactMeb {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {K : Set E} (hK : K.Nonempty) (hcomp : IsCompact K) :
    IsMinEnclosingBall K (compactMebCenter K hK hcomp) (compactMebRadius K hK hcomp) :=
  (existsUnique_isMinEnclosingBall_of_isCompact hK hcomp).choose_spec.1

/-- Uniqueness of the center of any MEB of `K`. -/
theorem eq_compactMebCenter_of_isMinEnclosingBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {K : Set E} (hK : K.Nonempty) (hcomp : IsCompact K) {c : E} {r : ℝ}
    (h : IsMinEnclosingBall K c r) :
    c = compactMebCenter K hK hcomp :=
  (h.unique hK (isMinEnclosingBall_compactMeb hK hcomp)).1

/-- Uniqueness of the radius of any MEB of `K`. -/
theorem eq_compactMebRadius_of_isMinEnclosingBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {K : Set E} (hK : K.Nonempty) (hcomp : IsCompact K) {c : E} {r : ℝ}
    (h : IsMinEnclosingBall K c r) :
    r = compactMebRadius K hK hcomp :=
  (h.unique hK (isMinEnclosingBall_compactMeb hK hcomp)).2

/-- The unique MEB center of a nonempty finite set `S`. -/
noncomputable def finsetMebCenter {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (S : Finset E) (hS : S.Nonempty) : E :=
  compactMebCenter (S : Set E) (Finset.coe_nonempty.mpr hS) S.finite_toSet.isCompact

/-- The unique MEB radius of a nonempty finite set `S`. -/
noncomputable def finsetMebRadius {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (S : Finset E) (hS : S.Nonempty) : ℝ :=
  compactMebRadius (S : Set E) (Finset.coe_nonempty.mpr hS) S.finite_toSet.isCompact

/-- `(finsetMebCenter S, finsetMebRadius S)` is the MEB of `(S : Set E)`. -/
theorem isMinEnclosingBall_finsetMeb {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {S : Finset E} (hS : S.Nonempty) :
    IsMinEnclosingBall (S : Set E) (finsetMebCenter S hS) (finsetMebRadius S hS) :=
  isMinEnclosingBall_compactMeb (Finset.coe_nonempty.mpr hS) S.finite_toSet.isCompact

/-- `finsetMebRadius` is nonnegative. -/
theorem finsetMebRadius_nonneg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {S : Finset E} (hS : S.Nonempty) :
    0 ≤ finsetMebRadius S hS :=
  (isMinEnclosingBall_finsetMeb hS).radius_nonneg

/-- Every point of `S` has distance at most `finsetMebRadius S` from `finsetMebCenter S`. -/
theorem dist_finsetMebCenter_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    {S : Finset E} (hS : S.Nonempty) {x : E} (hx : x ∈ S) :
    dist x (finsetMebCenter S hS) ≤ finsetMebRadius S hS :=
  (isMinEnclosingBall_finsetMeb hS).dist_le (Finset.mem_coe.mpr hx)

/-- The MEB of a singleton finset `{p}` has center `p` and radius `0`. -/
theorem finsetMeb_singleton {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
    (p : E) :
    finsetMebCenter ({p} : Finset E) (Finset.singleton_nonempty p) = p ∧
    finsetMebRadius ({p} : Finset E) (Finset.singleton_nonempty p) = 0 := by
  have hm := isMinEnclosingBall_finsetMeb (Finset.singleton_nonempty p)
  have hs : IsMinEnclosingBall (({p} : Finset E) : Set E) p 0 := by
    simpa [Finset.coe_singleton] using isMinEnclosingBall_singleton p
  exact hm.unique (by simp) hs

/-! ### 3. Lemma 1 (`lm:halfspace`, Lemma 2.2 in Bădoiu–Har-Peled–Indyk 2002) -/

/-- **Lemma 1** (`lm:halfspace`, Lemma 2.2 in [Bădoiu–Har-Peled–Indyk, STOC 2002]):
If `Metric.closedBall c r` is the MEB of a nonempty compact set `K` in a real inner product space,
then any closed half-space `{x | α ≤ ⟪x, u⟫_ℝ}` containing `c` (i.e., `α ≤ ⟪c, u⟫_ℝ`) contains a
point `q ∈ K` on the boundary sphere `dist q c = r`. -/
theorem exists_boundary_mem_halfspace_of_isMinEnclosingBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : K.Nonempty) (hcomp : IsCompact K) {c : E} {r : ℝ}
    (hmeb : IsMinEnclosingBall K c r) (u : E) {α : ℝ} (hα : α ≤ ⟪c, u⟫) :
    ∃ q ∈ K, dist q c = r ∧ α ≤ ⟪q, u⟫ := by
  -- It suffices to find `q ∈ K` with `dist q c = r` and `0 ≤ ⟪q - c, u⟫`.
  suffices h : ∃ q ∈ K, dist q c = r ∧ 0 ≤ ⟪q - c, u⟫ by
    rcases h with ⟨q, hqK, hqdist, hqinn⟩
    rw [inner_sub_left] at hqinn
    exact ⟨q, hqK, hqdist, by linarith⟩
  by_cases hr0 : r = 0
  · rcases hK with ⟨q, hqK⟩
    have hqd : dist q c = 0 := le_antisymm (hr0 ▸ hmeb.dist_le hqK) dist_nonneg
    have hqc : q = c := dist_eq_zero.mp hqd
    exact ⟨q, hqK, hr0.symm ▸ hqd, by simp [hqc]⟩
  have hr_pos : 0 < r := lt_of_le_of_ne hmeb.radius_nonneg (Ne.symm hr0)
  by_contra hnone
  push Not at hnone
  -- Define open sets `U n = {x | dist x (c - (1 / (n + 1)) • u) < r}`.
  let t : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  let U : ℕ → Set E := fun n ↦ Metric.ball (c - t n • u) r
  have hU_open : ∀ n, IsOpen (U n) := fun _ ↦ Metric.isOpen_ball
  have hcover : K ⊆ ⋃ n, U n := by
    intro x hx
    have hxle : dist x c ≤ r := hmeb.dist_le hx
    by_cases hxeq : dist x c = r
    · have hinn : ⟪x - c, u⟫ < 0 := hnone x hx hxeq
      have hpos : 0 < (-2 * ⟪x - c, u⟫) / (‖u‖ ^ 2 + 1) :=
        div_pos (by linarith) (by positivity)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      simp only [U, Metric.mem_ball, dist_eq_norm]
      have ht_pos : 0 < t n := by positivity
      have hsq : ‖x - (c - t n • u)‖ ^ 2 < r ^ 2 := by
        have hrew : x - (c - t n • u) = (x - c) + t n • u := by abel
        rw [hrew, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le,
          inner_smul_right]
        have hxnorm : ‖x - c‖ = r := by simpa [dist_eq_norm] using hxeq
        rw [hxnorm]
        have ht_lt : t n < (-2 * ⟪x - c, u⟫) / (‖u‖ ^ 2 + 1) := hn
        have hmul : t n * (‖u‖ ^ 2 + 1) < -2 * ⟪x - c, u⟫ :=
          (lt_div_iff₀ (by positivity)).mp ht_lt
        have hstep : 2 * (t n * ⟪x - c, u⟫) + (t n * ‖u‖) ^ 2 < 0 := by
          have : t n * (2 * ⟪x - c, u⟫ + t n * ‖u‖ ^ 2) < 0 := by
            apply mul_neg_of_pos_of_neg ht_pos
            nlinarith [ht_pos]
          linarith
        linarith
      nlinarith [norm_nonneg (x - (c - t n • u))]
    · have hxlt : dist x c < r := lt_of_le_of_ne hxle hxeq
      have hpos : 0 < (r - dist x c) / (‖u‖ + 1) := by positivity
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      simp only [U, Metric.mem_ball]
      have ht_pos : 0 < t n := by positivity
      have htri : dist x (c - t n • u) ≤ dist x c + t n * ‖u‖ := by
        calc dist x (c - t n • u)
            ≤ dist x c + dist c (c - t n • u) := dist_triangle x c (c - t n • u)
          _ = dist x c + ‖t n • u‖ := by rw [dist_eq_norm c, sub_sub_cancel]
          _ = dist x c + t n * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hmul : t n * (‖u‖ + 1) < r - dist x c :=
        (lt_div_iff₀ (by positivity)).mp hn
      nlinarith
  -- Extract a finite subcover and take the largest index `N`.
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover U hU_open hcover
  let N : ℕ := F.sup id
  -- Show `U n ⊆ U m` whenever `n ≤ m` and `x ∈ K`, using convexity of `s ↦ ‖x - (c - s • u)‖^2`.
  have hK_sub : K ⊆ U N := by
    intro x hx
    have hxF : x ∈ ⋃ n ∈ F, U n := hF hx
    simp only [Set.mem_iUnion, exists_prop] at hxF
    rcases hxF with ⟨n, hnF, hxn⟩
    have hnN : n ≤ N := Finset.le_sup (f := id) hnF
    have ht_le : t N ≤ t n := by
      simp only [t]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hnN 1
    have ht_pos : 0 < t N := by positivity
    have htn_pos : 0 < t n := by positivity
    simp only [U, Metric.mem_ball, dist_eq_norm] at hxn ⊢
    have hxnorm : ‖x - c‖ ≤ r := by simpa [dist_eq_norm] using hmeb.dist_le hx
    have h1 : ‖(x - c) + t n • u‖ ^ 2 < r ^ 2 := by
      have hrew : x - (c - t n • u) = (x - c) + t n • u := by abel
      rw [← hrew]
      nlinarith [norm_nonneg (x - (c - t n • u))]
    have h2 : ‖(x - c) + t N • u‖ ^ 2 < r ^ 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, inner_smul_right]
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg htn_pos.le, inner_smul_right] at h1
      have hq : 0 < t N / t n := div_pos ht_pos htn_pos
      have hq_le : t N / t n ≤ 1 := (div_le_one htn_pos).mpr ht_le
      have hlin : (1 - t N / t n) * ‖x - c‖ ^ 2 + (t N / t n) *
          (‖x - c‖ ^ 2 + 2 * (t n * ⟪x - c, u⟫) + (t n * ‖u‖) ^ 2) < r ^ 2 := by
        have hsqx : ‖x - c‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (x - c)]
        nlinarith
      have hconv : (t N * ‖u‖) ^ 2 ≤ (t N / t n) * (t n * ‖u‖) ^ 2 := by
        have hrew2 : (t N / t n) * (t n * ‖u‖) ^ 2 = (t N * t n) * ‖u‖ ^ 2 := by
          field_simp [htn_pos.ne']
        rw [hrew2]
        have : t N ^ 2 ≤ t N * t n := by nlinarith
        nlinarith [sq_nonneg ‖u‖]
      have hrew3 : (t N / t n) * (t n * ⟪x - c, u⟫) = t N * ⟪x - c, u⟫ := by
        field_simp [htn_pos.ne']
      linarith
    have hrewN : x - (c - t N • u) = (x - c) + t N • u := by abel
    rw [hrewN]
    nlinarith [norm_nonneg ((x - c) + t N • u)]
  -- By compactness of `K`, the continuous distance to `c - t N • u` attains a max `< r`.
  have hcont_dist : Continuous (fun x : E ↦ dist x (c - t N • u)) :=
    continuous_id.dist continuous_const
  obtain ⟨x_max, hx_max_mem, hx_max⟩ :=
    hcomp.exists_isMaxOn hK hcont_dist.continuousOn
  let r' : ℝ := dist x_max (c - t N • u)
  have hr'_lt : r' < r := by
    simpa [r', U, Metric.mem_ball] using hK_sub hx_max_mem
  have hsub' : K ⊆ Metric.closedBall (c - t N • u) r' := by
    intro x hx
    exact Metric.mem_closedBall.mpr (hx_max hx)
  have hle : r ≤ r' := hmeb.le_radius hsub'
  linarith

/-- Pythagorean consequence of Lemma 1 (`lm:halfspace`): if `Metric.closedBall c r` is the MEB of
a nonempty compact set `K`, then for any point `x`, there is a boundary point `q ∈ K` with
`dist q c = r` and `dist x q ^ 2 ≥ dist x c ^ 2 + r ^ 2`. -/
theorem exists_boundary_dist_sq_ge_of_isMinEnclosingBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : K.Nonempty) (hcomp : IsCompact K) {c : E} {r : ℝ}
    (hmeb : IsMinEnclosingBall K c r) (x : E) :
    ∃ q ∈ K, dist q c = r ∧ dist x c ^ 2 + r ^ 2 ≤ dist x q ^ 2 := by
  obtain ⟨q, hqK, hqdist, hqinn⟩ :=
    exists_boundary_mem_halfspace_of_isMinEnclosingBall hK hcomp hmeb (c - x) (le_rfl)
  refine ⟨q, hqK, hqdist, ?_⟩
  have hrew : x - q = (x - c) + (c - q) := by abel
  have hsub : 0 ≤ ⟪q - c, c - x⟫ := by
    rw [inner_sub_left]
    linarith
  have hnorm : ‖x - q‖ ^ 2 = ‖x - c‖ ^ 2 + ‖q - c‖ ^ 2 + 2 * ⟪q - c, c - x⟫ := by
    rw [hrew, norm_add_sq_real, norm_sub_rev c q]
    have : ⟪x - c, c - q⟫ = ⟪q - c, c - x⟫ := by
      have h1 : x - c = -(c - x) := by abel
      have h2 : c - q = -(q - c) := by abel
      rw [h1, h2, inner_neg_neg, real_inner_comm]
    linarith
  simp only [dist_eq_norm] at hqdist ⊢
  rw [hnorm, hqdist]
  linarith

/-- Corollary of `exists_boundary_dist_sq_ge_of_isMinEnclosingBall` for `dist x q`:
`Real.sqrt (dist x c ^ 2 + r ^ 2) ≤ dist x q`. -/
theorem exists_boundary_dist_ge_sqrt_of_isMinEnclosingBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : K.Nonempty) (hcomp : IsCompact K) {c : E} {r : ℝ}
    (hmeb : IsMinEnclosingBall K c r) (x : E) :
    ∃ q ∈ K, dist q c = r ∧ Real.sqrt (dist x c ^ 2 + r ^ 2) ≤ dist x q := by
  obtain ⟨q, hqK, hqdist, hsq⟩ :=
    exists_boundary_dist_sq_ge_of_isMinEnclosingBall hK hcomp hmeb x
  exact ⟨q, hqK, hqdist, Real.sqrt_le_iff.mpr ⟨dist_nonneg, hsq⟩⟩

/-! ### 4. Dual Barycentric Contact Characterization for a Union of Closed Balls -/

/-- A closed ball `Metric.closedBall c₁ r₁` is contained in `Metric.closedBall c₂ r₂` whenever
`dist c₁ c₂ + r₁ ≤ r₂`. -/
theorem closedBall_subset_closedBall_of_dist_add_le {E : Type*} [PseudoMetricSpace E]
    {c₁ c₂ : E} {r₁ r₂ : ℝ} (h : dist c₁ c₂ + r₁ ≤ r₂) :
    Metric.closedBall c₁ r₁ ⊆ Metric.closedBall c₂ r₂ := by
  intro x hx
  rw [Metric.mem_closedBall] at hx ⊢
  calc dist x c₂ ≤ dist x c₁ + dist c₁ c₂ := dist_triangle x c₁ c₂
    _ ≤ r₁ + dist c₁ c₂ := by linarith
    _ ≤ r₂ := by linarith

/-- In a nontrivial real normed space, `Metric.closedBall c₁ r₁ ⊆ Metric.closedBall c₂ r₂` with
`0 ≤ r₁` implies `dist c₁ c₂ + r₁ ≤ r₂`. -/
theorem dist_add_le_of_closedBall_subset_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {c₁ c₂ : E} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hsub : Metric.closedBall c₁ r₁ ⊆ Metric.closedBall c₂ r₂) :
    dist c₁ c₂ + r₁ ≤ r₂ := by
  by_cases hceq : c₁ = c₂
  · subst hceq
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let x : E := c₁ + (r₁ / ‖v‖) • v
    have hx : x ∈ Metric.closedBall c₁ r₁ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp only [x, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr₁ hvn.le)]
      rw [div_mul_cancel₀ _ hvn.ne']
    have hx2 : dist x c₁ ≤ r₂ := Metric.mem_closedBall.mp (hsub hx)
    rw [dist_eq_norm] at hx2
    simp only [x, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr₁ hvn.le),
      div_mul_cancel₀ _ hvn.ne'] at hx2
    simpa [dist_self] using hx2
  · have hd : 0 < ‖c₁ - c₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hceq)
    let x : E := c₁ + (r₁ / ‖c₁ - c₂‖) • (c₁ - c₂)
    have hx : x ∈ Metric.closedBall c₁ r₁ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp only [x, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (div_nonneg hr₁ hd.le)]
      rw [div_mul_cancel₀ _ hd.ne']
    have hx2 : dist x c₂ ≤ r₂ := Metric.mem_closedBall.mp (hsub hx)
    have hrew : x - c₂ = (1 + r₁ / ‖c₁ - c₂‖) • (c₁ - c₂) := by
      simp only [x]
      module
    rw [dist_eq_norm, hrew, norm_smul,
      Real.norm_of_nonneg (by positivity)] at hx2
    have hmul : (1 + r₁ / ‖c₁ - c₂‖) * ‖c₁ - c₂‖ = ‖c₁ - c₂‖ + r₁ := by
      field_simp [hd.ne']
    rw [dist_eq_norm]
    linarith

/-- If `Metric.closedBall c R` is the MEB of a finite union `⋃ i, Metric.closedBall (c i) (r i)`
with `0 ≤ r i < R` for every `i`, then `c` is a convex combination `c = ∑ i, μ i • c i` of centers
of active balls satisfying `dist (c i) c = R - r i`. -/
theorem exists_barycentric_weights_of_meb_iUnion_closedBall {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {u : ℕ} (hu : 0 < u) (cs : Fin u → E) (rs : Fin u → ℝ) (hrs : ∀ i, 0 ≤ rs i)
    {c : E} {R : ℝ} (hR_gt : ∀ i, rs i < R)
    (hmeb : IsMinEnclosingBall (⋃ i : Fin u, Metric.closedBall (cs i) (rs i)) c R) :
    ∃ μ : Fin u → ℝ,
      (∀ i, 0 ≤ μ i) ∧
      (∑ i, μ i = 1) ∧
      (∑ i, μ i • cs i = c) ∧
      (∀ i, 0 < μ i → dist (cs i) c = R - rs i) := by
  classical
  have hle_R : ∀ i, dist (cs i) c + rs i ≤ R := fun i ↦
    dist_add_le_of_closedBall_subset_closedBall (hrs i)
      ((Set.subset_iUnion _ i).trans hmeb.subset)
  let J : Finset (Fin u) := Finset.univ.filter (fun i ↦ dist (cs i) c + rs i = R)
  have hJ_ne : J.Nonempty := by
    have huniv_ne : (Finset.univ : Finset (Fin u)).Nonempty :=
      ⟨⟨0, hu⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun i ↦ dist (cs i) c + rs i) huniv_ne
    have hi₀_eq : dist (cs i₀) c + rs i₀ = R := by
      apply le_antisymm (hle_R i₀)
      apply hmeb.le_radius (c' := c)
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      exact closedBall_subset_closedBall_of_dist_add_le (hi₀_max i (Finset.mem_univ i)) hxi
    exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_eq⟩⟩
  let v : Fin u → E := fun i ↦ (R - rs i)⁻¹ • (cs i - c)
  have hv_norm : ∀ i ∈ J, ‖v i‖ = 1 := by
    intro i hi
    have heq : dist (cs i) c + rs i = R := (Finset.mem_filter.mp hi).2
    have hpos : 0 < R - rs i := sub_pos.mpr (hR_gt i)
    have hdist : ‖cs i - c‖ = R - rs i := by
      rw [← dist_eq_norm]
      linarith
    simp only [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), hdist,
      inv_mul_cancel₀ hpos.ne']
  -- Show `0 ∈ convexHull ℝ (v '' (J : Set (Fin u)))`.
  let C : Set E := convexHull ℝ (v '' (J : Set (Fin u)))
  have h0_mem : (0 : E) ∈ C := by
    by_contra h0
    have hC_comp : IsCompact C := (J.finite_toSet.image v).isCompact_convexHull (𝕜 := ℝ)
    have hC_ne : C.Nonempty :=
      ((Finset.coe_nonempty.mpr hJ_ne).image v).mono (subset_convexHull ℝ _)
    have hC_conv : Convex ℝ C := convex_convexHull ℝ _
    obtain ⟨w, hwC, hw_min⟩ := hC_comp.exists_isMinOn hC_ne continuous_norm.continuousOn
    have hw_ne : w ≠ 0 := fun h ↦ h0 (h ▸ hwC)
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    -- For every `i ∈ J`, `‖w‖ ^ 2 ≤ ⟪w, v i⟫`.
    have hinn_ge : ∀ i ∈ J, ‖w‖ ^ 2 ≤ ⟪w, v i⟫ := by
      intro i hi
      have hviC : v i ∈ C := subset_convexHull ℝ _ ⟨i, Finset.mem_coe.mpr hi, rfl⟩
      by_contra hlt
      push Not at hlt
      let d : E := v i - w
      have hdw : ⟪w, d⟫ < 0 := by
        simp only [d, inner_sub_right, real_inner_self_eq_norm_sq]
        linarith
      let s : ℝ := min 1 ((-⟪w, d⟫) / (‖d‖ ^ 2 + 1))
      have hs_pos : 0 < s := lt_min zero_lt_one (div_pos (by linarith) (by positivity))
      have hs_le1 : s ≤ 1 := min_le_left _ _
      have hs_mem : (1 - s) • w + s • v i ∈ C :=
        hC_conv hwC hviC (by linarith) hs_pos.le (by ring)
      have hrew : (1 - s) • w + s • v i = w + s • d := by
        simp only [d]
        module
      have hnorm_le : ‖w‖ ≤ ‖w + s • d‖ := by
        rw [← hrew]
        exact hw_min hs_mem
      have hsq_lt : ‖w + s • d‖ ^ 2 < ‖w‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hs_pos.le, inner_smul_right]
        have hs_lt : s ≤ (-⟪w, d⟫) / (‖d‖ ^ 2 + 1) := min_le_right _ _
        have hmul : s * (‖d‖ ^ 2 + 1) ≤ -⟪w, d⟫ :=
          (le_div_iff₀ (by positivity)).mp hs_lt
        have : s * (2 * ⟪w, d⟫ + s * ‖d‖ ^ 2) < 0 := by
          apply mul_neg_of_pos_of_neg hs_pos
          nlinarith [hs_pos, hdw]
        linarith
      nlinarith [norm_nonneg w, norm_nonneg (w + s • d)]
    -- Move center `c` to `c + t • w` for a sufficiently small `t > 0`.
    let m₁ : ℝ := Finset.inf' J hJ_ne (fun i ↦ R - rs i)
    have hm₁_pos : 0 < m₁ := (Finset.lt_inf'_iff hJ_ne).mpr (fun i _ ↦ sub_pos.mpr (hR_gt i))
    have hgap_exists : ∃ t : ℝ, 0 < t ∧ ∀ i : Fin u, dist (cs i) (c + t • w) + rs i < R := by
      let Jc : Finset (Fin u) := Finset.univ \ J
      by_cases hJc : Jc.Nonempty
      · let m₂ : ℝ := Finset.inf' Jc hJc (fun i ↦ R - (dist (cs i) c + rs i))
        have hm₂_pos : 0 < m₂ := by
          refine (Finset.lt_inf'_iff hJc).mpr fun i hi ↦ ?_
          have hnotJ : i ∉ J := (Finset.mem_sdiff.mp hi).2
          have hne' : dist (cs i) c + rs i ≠ R := fun heq ↦
            hnotJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
          exact sub_pos.mpr (lt_of_le_of_ne (hle_R i) hne')
        let t : ℝ := min m₁ (m₂ / (2 * ‖w‖))
        have ht_pos : 0 < t := lt_min hm₁_pos (by positivity)
        refine ⟨t, ht_pos, fun i ↦ ?_⟩
        by_cases hi : i ∈ J
        · have hpos_i : 0 < R - rs i := sub_pos.mpr (hR_gt i)
          have hrew_i : cs i - (c + t • w) = (R - rs i) • v i - t • w := by
            simp only [v, smul_smul, mul_inv_cancel₀ hpos_i.ne', one_smul]
            abel
          have hsq : ‖cs i - (c + t • w)‖ ^ 2 < (R - rs i) ^ 2 := by
            rw [hrew_i, norm_sub_sq_real, norm_smul (R - rs i), norm_smul t,
              Real.norm_of_nonneg hpos_i.le, Real.norm_of_nonneg ht_pos.le,
              hv_norm i hi, mul_one, real_inner_smul_left, real_inner_smul_right,
              real_inner_comm w (v i)]
            have ht_le_m1 : t ≤ R - rs i :=
              (min_le_left _ _).trans (Finset.inf'_le _ hi)
            have hi_inn : ‖w‖ ^ 2 ≤ ⟪w, v i⟫ := hinn_ge i hi
            have hprod : (R - rs i) * t * ‖w‖ ^ 2 ≤ (R - rs i) * (t * ⟪w, v i⟫) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_left hi_inn (mul_pos hpos_i ht_pos).le
            have hcmp : (t * ‖w‖) ^ 2 ≤ (R - rs i) * t * ‖w‖ ^ 2 := by
              have h1 : t * (t * ‖w‖ ^ 2) ≤ (R - rs i) * (t * ‖w‖ ^ 2) :=
                mul_le_mul_of_nonneg_right ht_le_m1 (mul_pos ht_pos (sq_pos_of_pos hw_pos)).le
              linarith [show (t * ‖w‖) ^ 2 = t * (t * ‖w‖ ^ 2) by ring,
                show (R - rs i) * t * ‖w‖ ^ 2 = (R - rs i) * (t * ‖w‖ ^ 2) by ring]
            have htw_pos : 0 < (t * ‖w‖) ^ 2 := sq_pos_of_pos (mul_pos ht_pos hw_pos)
            linarith
          rw [dist_eq_norm]
          nlinarith [norm_nonneg (cs i - (c + t • w))]
        · have hiJc : i ∈ Jc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
          have hgap : m₂ ≤ R - (dist (cs i) c + rs i) := Finset.inf'_le _ hiJc
          have htri : dist (cs i) (c + t • w) ≤ dist (cs i) c + t * ‖w‖ := by
            calc dist (cs i) (c + t • w)
                ≤ dist (cs i) c + dist c (c + t • w) := dist_triangle _ _ _
              _ = dist (cs i) c + ‖t • w‖ := by
                  rw [dist_eq_norm c, sub_add_cancel_left, norm_neg]
              _ = dist (cs i) c + t * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          have htw : t * ‖w‖ ≤ m₂ / 2 := by
            have h1 : t ≤ m₂ / (2 * ‖w‖) := min_le_right _ _
            have h2 := mul_le_mul_of_nonneg_right h1 hw_pos.le
            have h3 : m₂ / (2 * ‖w‖) * ‖w‖ = m₂ / 2 := by field_simp [hw_pos.ne']
            linarith
          linarith
      · refine ⟨m₁, hm₁_pos, fun i ↦ ?_⟩
        have hi : i ∈ J := by
          by_contra hni
          exact hJc ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hni⟩⟩
        have hpos_i : 0 < R - rs i := sub_pos.mpr (hR_gt i)
        have hrew_i : cs i - (c + m₁ • w) = (R - rs i) • v i - m₁ • w := by
          simp only [v, smul_smul, mul_inv_cancel₀ hpos_i.ne', one_smul]
          abel
        have hsq : ‖cs i - (c + m₁ • w)‖ ^ 2 < (R - rs i) ^ 2 := by
          rw [hrew_i, norm_sub_sq_real, norm_smul (R - rs i), norm_smul m₁,
            Real.norm_of_nonneg hpos_i.le, Real.norm_of_nonneg hm₁_pos.le,
            hv_norm i hi, mul_one, real_inner_smul_left, real_inner_smul_right,
            real_inner_comm w (v i)]
          have hm1_le : m₁ ≤ R - rs i := Finset.inf'_le _ hi
          have hi_inn : ‖w‖ ^ 2 ≤ ⟪w, v i⟫ := hinn_ge i hi
          have hprod : (R - rs i) * m₁ * ‖w‖ ^ 2 ≤ (R - rs i) * (m₁ * ⟪w, v i⟫) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_left hi_inn (mul_pos hpos_i hm₁_pos).le
          have hcmp : (m₁ * ‖w‖) ^ 2 ≤ (R - rs i) * m₁ * ‖w‖ ^ 2 := by
            have h1 : m₁ * (m₁ * ‖w‖ ^ 2) ≤ (R - rs i) * (m₁ * ‖w‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hm1_le (mul_pos hm₁_pos (sq_pos_of_pos hw_pos)).le
            linarith [show (m₁ * ‖w‖) ^ 2 = m₁ * (m₁ * ‖w‖ ^ 2) by ring,
              show (R - rs i) * m₁ * ‖w‖ ^ 2 = (R - rs i) * (m₁ * ‖w‖ ^ 2) by ring]
          have hmw_pos : 0 < (m₁ * ‖w‖) ^ 2 := sq_pos_of_pos (mul_pos hm₁_pos hw_pos)
          linarith
        rw [dist_eq_norm]
        nlinarith [norm_nonneg (cs i - (c + m₁ • w))]
    obtain ⟨t, _, ht_lt⟩ := hgap_exists
    have huniv_ne : (Finset.univ : Finset (Fin u)).Nonempty :=
      ⟨⟨0, hu⟩, Finset.mem_univ _⟩
    obtain ⟨i_max, _, hi_max⟩ :=
      Finset.exists_max_image Finset.univ (fun i ↦ dist (cs i) (c + t • w) + rs i) huniv_ne
    let R' : ℝ := dist (cs i_max) (c + t • w) + rs i_max
    have hR'_lt : R' < R := ht_lt i_max
    have hsub' : (⋃ i : Fin u, Metric.closedBall (cs i) (rs i)) ⊆
        Metric.closedBall (c + t • w) R' := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
      exact closedBall_subset_closedBall_of_dist_add_le (hi_max i (Finset.mem_univ i)) hxi
    linarith [hmeb.le_radius hsub']
  -- Extract convex combination weights on `J` from `0 ∈ convexHull ℝ (v '' J)`.
  have hC_eq : C = convexHull ℝ ((J.image v : Finset E) : Set E) := by
    simp [C, Finset.coe_image]
  rw [hC_eq, Finset.mem_convexHull'] at h0_mem
  obtain ⟨w_img, hw_nn, hw_sum, hw_comb⟩ := h0_mem
  have hsec : ∀ y ∈ J.image v, ∃ i ∈ J, v i = y := fun y hy ↦ Finset.mem_image.mp hy
  let sec : E → Fin u := fun y ↦
    if hy : y ∈ J.image v then (hsec y hy).choose else ⟨0, hu⟩
  have hsec_mem : ∀ y ∈ J.image v, sec y ∈ J := fun y hy ↦ by
    simp only [sec, hy, ↓reduceDIte]
    exact (hsec y hy).choose_spec.1
  have hsec_val : ∀ y ∈ J.image v, v (sec y) = y := fun y hy ↦ by
    simp only [sec, hy, ↓reduceDIte]
    exact (hsec y hy).choose_spec.2
  let lam : Fin u → ℝ := fun i ↦
    if i ∈ J ∧ sec (v i) = i then w_img (v i) else 0
  have hlam_nn : ∀ i, 0 ≤ lam i := by
    intro i
    simp only [lam]
    split_ifs with h
    · exact hw_nn (v i) (Finset.mem_image_of_mem v h.1)
    · exact le_rfl
  have hlam_out : ∀ i, i ∉ J → lam i = 0 := fun i hi ↦ by simp [lam, hi]
  have hlam_sum : ∑ i, lam i = 1 := by
    have h1 : ∑ i, lam i = ∑ i ∈ J, lam i := by
      symm
      exact Finset.sum_subset (Finset.subset_univ J) (fun i _ hi ↦ hlam_out i hi)
    rw [h1, ← hw_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := v) (fun i hi ↦ Finset.mem_image_of_mem v hi)]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.sum_eq_single (sec y)]
    · simp [lam, hsec_mem y hy, hsec_val y hy]
    · intro i hi hne
      have hiv : v i = y := (Finset.mem_filter.mp hi).2
      simp [lam, hiv, Ne.symm hne]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨hsec_mem y hy, hsec_val y hy⟩)
  have hlam_comb : ∑ i, lam i • v i = 0 := by
    have h1 : ∑ i, lam i • v i = ∑ i ∈ J, lam i • v i := by
      symm
      exact Finset.sum_subset (Finset.subset_univ J) (fun i _ hi ↦ by simp [hlam_out i hi])
    rw [h1, ← hw_comb,
      ← Finset.sum_fiberwise_of_maps_to (g := v) (fun i hi ↦ Finset.mem_image_of_mem v hi)]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.sum_eq_single (sec y)]
    · simp [lam, hsec_mem y hy, hsec_val y hy]
    · intro i hi hne
      have hiv : v i = y := (Finset.mem_filter.mp hi).2
      simp [lam, hiv, Ne.symm hne]
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨hsec_mem y hy, hsec_val y hy⟩)
  -- Reweight `μ i := (lam i / (R - rs i)) / Z`.
  let raw : Fin u → ℝ := fun i ↦ lam i / (R - rs i)
  have hraw_nn : ∀ i, 0 ≤ raw i := fun i ↦
    div_nonneg (hlam_nn i) (sub_pos.mpr (hR_gt i)).le
  let Z : ℝ := ∑ i, raw i
  have hZ_pos : 0 < Z := by
    have hex : ∃ i, 0 < lam i := by
      by_contra hall
      push Not at hall
      have hle0 : ∑ i, lam i ≤ 0 := Finset.sum_nonpos (fun i _ ↦ hall i)
      linarith
    rcases hex with ⟨i₀, hi₀⟩
    have hraw_i₀ : 0 < raw i₀ := div_pos hi₀ (sub_pos.mpr (hR_gt i₀))
    exact lt_of_lt_of_le hraw_i₀
      (Finset.single_le_sum (fun i _ ↦ hraw_nn i) (Finset.mem_univ i₀))
  let μ : Fin u → ℝ := fun i ↦ raw i / Z
  refine ⟨μ, fun i ↦ div_nonneg (hraw_nn i) hZ_pos.le, ?_, ?_, ?_⟩
  · simp only [μ, ← Finset.sum_div, Z, div_self hZ_pos.ne']
  · have hzero : ∑ i, μ i • (cs i - c) = 0 := by
      have hterm : ∀ i, μ i • (cs i - c) = Z⁻¹ • (lam i • v i) := by
        intro i
        simp only [μ, raw, v, smul_smul, div_eq_mul_inv]
        congr 1
        ring
      simp only [hterm, ← Finset.smul_sum, hlam_comb, smul_zero]
    have hsplit : ∑ i, μ i • (cs i - c) = (∑ i, μ i • cs i) - (∑ i, μ i) • c := by
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    have hsum1 : ∑ i, μ i = 1 := by simp only [μ, ← Finset.sum_div, Z, div_self hZ_pos.ne']
    rw [hsplit, hsum1, one_smul, sub_eq_zero] at hzero
    exact hzero
  · intro i hμi
    have hlam_pos : 0 < lam i := by
      by_contra hle
      push Not at hle
      have hlam0 : lam i = 0 := le_antisymm hle (hlam_nn i)
      simp [μ, raw, hlam0] at hμi
    have hiJ : i ∈ J := by
      by_contra hni
      have := hlam_out i hni
      linarith
    have heq : dist (cs i) c + rs i = R := (Finset.mem_filter.mp hiJ).2
    linarith

end Papers.arxiv_2505_16720
