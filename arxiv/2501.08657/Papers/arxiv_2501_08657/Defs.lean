module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Galise, Hitoshi Ishii, "Liouville
   type results for the fractional truncated Laplacians in a half-space", arXiv:2501.08657,
   https://arxiv.org/abs/2501.08657, DOI: https://doi.org/10.1088/1361-6544/add835. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.FractionalDirichlet
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.Topology.Grassmannian.Orthonormal

import Mathlib.Topology.Semicontinuity.Basic

/-!
# Core Definitions for Fractional Truncated Laplacians in a Half-Space

Foundational definitions for the formalization of Galise–Ishii (`arXiv:2501.08657`): the upper
half-space $\mathbb{R}^N_+$, the normalizing constant $C_s$, the fractional growth space
$\mathcal{S}$, the directional $2s$-fractional operator $\mathcal{I}_\xi$, the minimal and maximal
$k$-th fractional truncated Laplacians $\mathcal{I}^\pm_k$, and viscosity
supersolutions/subsolutions.

## Main declarations

* `Papers.«arxiv-2501.08657».lastCoord`, `Papers.«arxiv-2501.08657».eLast`,
  `Papers.«arxiv-2501.08657».halfSpacePos`: last-coordinate projection, basis vector $e_N$, and
  open upper half-space $\mathbb{R}^N_+$.
* `Papers.«arxiv-2501.08657».fracConst`: normalizing constant $C_s$ via
  `MeasureTheory.fractionalKernelConst 1 (2 * s)`.
* `Papers.«arxiv-2501.08657».MemGrowthSpaceOn`, `Papers.«arxiv-2501.08657».MemGrowthSpace`:
  fractional growth space $\mathcal{S}$.
* `Papers.«arxiv-2501.08657».dirFracOp`, `Papers.«arxiv-2501.08657».truncFracOpMin`,
  `Papers.«arxiv-2501.08657».truncFracOpMax`, `Papers.«arxiv-2501.08657».truncFracOp`:
  directional and $k$-th truncated fractional Laplacians over `TauCeti.finiteOrthonormalFrame`.
* `Papers.«arxiv-2501.08657».IsViscositySupersol`,
  `Papers.«arxiv-2501.08657».IsViscositySubsol`,
  `Papers.«arxiv-2501.08657».IsHalfSpacePowSupersol`: viscosity solution predicates.

## Source correspondence

Corresponds to `arXiv:2501.08657` (`main.tex`): equations `\eqref{2912eq1}`, `\eqref{eq1}`,
`\eqref{1710eq1}`, Definition `\ref{S}`, and Definition `\ref{defviscsol,2210eq1}` (where the
subsolution inequality is formalized using the patched function `patchOnBall u φ x₀ r`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_08657

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Half-space geometry in `EuclideanSpace ℝ (Fin N)` -/

section HalfSpace

/-- The $N$-th (last) coordinate $x_N$ of $x \in \mathbb{R}^N$. -/
def lastCoord {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if h : 0 < N then x ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ else 0

theorem lastCoord_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    lastCoord x = if h : 0 < N then x ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ else 0 := rfl

theorem lastCoord_apply {N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin N)) :
    lastCoord x = x ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
  simp [lastCoord, hN]

@[simp]
theorem lastCoord_zero (N : ℕ) : lastCoord (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  by_cases hN : 0 < N <;> simp [lastCoord, hN]

@[simp]
theorem lastCoord_add {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    lastCoord (x + y) = lastCoord x + lastCoord y := by
  by_cases hN : 0 < N <;> simp [lastCoord, hN]

@[simp]
theorem lastCoord_sub {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    lastCoord (x - y) = lastCoord x - lastCoord y := by
  by_cases hN : 0 < N <;> simp [lastCoord, hN]

@[simp]
theorem lastCoord_smul {N : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    lastCoord (c • x) = c * lastCoord x := by
  by_cases hN : 0 < N <;> simp [lastCoord, hN]

theorem abs_lastCoord_le_norm {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    |lastCoord x| ≤ ‖x‖ := by
  by_cases hN : 0 < N
  · rw [lastCoord_apply hN]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  · simp [lastCoord, hN, norm_nonneg]

/-- Continuous linear functional extracting the last coordinate $x_N$. -/
def lastCoordCLM (N : ℕ) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  if h : 0 < N then EuclideanSpace.proj ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ else 0

@[simp]
theorem lastCoordCLM_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    lastCoordCLM N x = lastCoord x := by
  by_cases h : 0 < N <;> simp [lastCoordCLM, lastCoord, h]

theorem continuous_lastCoord (N : ℕ) : Continuous (lastCoord (N := N)) := by
  simpa [funext lastCoordCLM_apply] using (lastCoordCLM N).continuous

/-- The $N$-th canonical unit vector $e_N \in \mathbb{R}^N$. -/
def eLast (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  if h : 0 < N then EuclideanSpace.single ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ 1 else 0

theorem eLast_def (N : ℕ) :
    eLast N =
      if h : 0 < N then EuclideanSpace.single ⟨N - 1, Nat.sub_lt h zero_lt_one⟩ 1 else 0 :=
  rfl

@[simp]
theorem lastCoord_eLast {N : ℕ} (hN : 0 < N) : lastCoord (eLast N) = 1 := by
  simp [lastCoord, eLast, hN]

@[simp]
theorem norm_eLast {N : ℕ} (hN : 0 < N) : ‖eLast N‖ = 1 := by
  simp [eLast, hN]

theorem inner_eLast {N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin N)) :
    ⟪x, eLast N⟫_ℝ = lastCoord x := by
  simp [eLast, lastCoord, hN, EuclideanSpace.inner_single_right]

theorem inner_eLast_left {N : ℕ} (hN : 0 < N) (x : EuclideanSpace ℝ (Fin N)) :
    ⟪eLast N, x⟫_ℝ = lastCoord x := by
  rw [real_inner_comm, inner_eLast hN]

/-- The open upper half-space $\mathbb{R}^N_+ = \{x \in \mathbb{R}^N : x_N > 0\}$. -/
def halfSpacePos (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | 0 < lastCoord x}

theorem halfSpacePos_def (N : ℕ) :
    halfSpacePos N = {x : EuclideanSpace ℝ (Fin N) | 0 < lastCoord x} := rfl

@[simp, grind =]
theorem mem_halfSpacePos_iff {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} :
    x ∈ halfSpacePos N ↔ 0 < lastCoord x := Iff.rfl

theorem isOpen_halfSpacePos (N : ℕ) : IsOpen (halfSpacePos N) :=
  isOpen_lt continuous_const (continuous_lastCoord N)

theorem convex_halfSpacePos (N : ℕ) : Convex ℝ (halfSpacePos N) := by
  intro x hx y hy a b ha hb hab
  rw [mem_halfSpacePos_iff, lastCoord_add, lastCoord_smul, lastCoord_smul]
  rcases ha.eq_or_lt with rfl | ha'
  · have hb' : b = 1 := by linarith
    subst hb'
    simpa using hy
  · nlinarith [mem_halfSpacePos_iff.1 hx, mem_halfSpacePos_iff.1 hy]

theorem eLast_mem_halfSpacePos {N : ℕ} (hN : 0 < N) : eLast N ∈ halfSpacePos N := by
  rw [mem_halfSpacePos_iff, lastCoord_eLast hN]
  exact zero_lt_one

theorem isConnected_halfSpacePos {N : ℕ} (hN : 0 < N) : IsConnected (halfSpacePos N) :=
  ⟨⟨eLast N, eLast_mem_halfSpacePos hN⟩, (convex_halfSpacePos N).isPreconnected⟩

theorem add_smul_eLast_mem_halfSpacePos {N : ℕ} (hN : 0 < N)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ halfSpacePos N) {c : ℝ} (hc : 0 ≤ c) :
    x + c • eLast N ∈ halfSpacePos N := by
  rw [mem_halfSpacePos_iff, lastCoord_add, lastCoord_smul, lastCoord_eLast hN, mul_one]
  linarith [mem_halfSpacePos_iff.1 hx]

theorem ball_subset_halfSpacePos {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    (hx : r ≤ lastCoord x) : Metric.ball x r ⊆ halfSpacePos N := by
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hdiff : |lastCoord y - lastCoord x| ≤ ‖y - x‖ := by
    rw [← lastCoord_sub]
    exact abs_lastCoord_le_norm (y - x)
  have h1 : lastCoord x - lastCoord y < r := by
    rw [abs_sub_comm] at hdiff
    exact (le_abs_self _).trans_lt (hdiff.trans_lt hy)
  rw [mem_halfSpacePos_iff]
  linarith

theorem closedBall_subset_halfSpacePos {N : ℕ} {x : EuclideanSpace ℝ (Fin N)} {r : ℝ}
    (hx : r < lastCoord x) : Metric.closedBall x r ⊆ halfSpacePos N := by
  intro y hy
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hdiff : |lastCoord y - lastCoord x| ≤ ‖y - x‖ := by
    rw [← lastCoord_sub]
    exact abs_lastCoord_le_norm (y - x)
  have h1 : lastCoord x - lastCoord y ≤ r := by
    rw [abs_sub_comm] at hdiff
    exact (le_abs_self _).trans (hdiff.trans hy)
  rw [mem_halfSpacePos_iff]
  linarith

theorem closure_halfSpacePos {N : ℕ} (hN : 0 < N) :
    closure (halfSpacePos N) = {x : EuclideanSpace ℝ (Fin N) | 0 ≤ lastCoord x} := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ hx ↦ le_of_lt (mem_halfSpacePos_iff.1 hx))
      (isClosed_le continuous_const (continuous_lastCoord N))
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    refine ⟨x + (ε / 2) • eLast N, ?_, ?_⟩
    · rw [mem_halfSpacePos_iff, lastCoord_add, lastCoord_smul, lastCoord_eLast hN, mul_one]
      have hx0 : 0 ≤ lastCoord x := hx
      linarith
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hε), norm_eLast hN, mul_one]
      linarith

end HalfSpace

/-! ### Normalizing constant and growth space $\mathcal{S}$ -/

section GrowthSpace

/-- Normalizing constant $C_s > 0$ of the one-dimensional $2s$-fractional operator. -/
def fracConst (s : ℝ) : ℝ :=
  MeasureTheory.fractionalKernelConst 1 (2 * s)

theorem fracConst_def (s : ℝ) :
    fracConst s = MeasureTheory.fractionalKernelConst 1 (2 * s) := rfl

theorem fracConst_pos {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) : 0 < fracConst s :=
  MeasureTheory.fractionalKernelConst_pos 1 (by linarith) (by linarith)

/-- Growth and directional measurability space $\mathcal{S}$ on a domain $\Omega$. -/
def MemGrowthSpaceOn {N : ℕ} (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ = 1 →
    Measurable (fun τ : ℝ ↦ u (x + τ • ξ))) ∧
  ∃ α ∈ Set.Ico 0 (2 * s), ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin N),
    |u x| ≤ C * (1 + ‖x‖) ^ α

/-- The half-space growth class $\mathcal{S}$ from Definition `S`. -/
abbrev MemGrowthSpace {N : ℕ} (s : ℝ) (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  MemGrowthSpaceOn s (halfSpacePos N) u

theorem memGrowthSpaceOn_def {N : ℕ} (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    MemGrowthSpaceOn s Ω u =
      ((∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ = 1 →
        Measurable (fun τ : ℝ ↦ u (x + τ • ξ))) ∧
      ∃ α ∈ Set.Ico 0 (2 * s), ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin N),
        |u x| ≤ C * (1 + ‖x‖) ^ α) := rfl

@[simp, grind =]
theorem memGrowthSpaceOn_iff {N : ℕ} (s : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    MemGrowthSpaceOn s Ω u ↔
      (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ = 1 →
        Measurable (fun τ : ℝ ↦ u (x + τ • ξ))) ∧
      ∃ α ∈ Set.Ico 0 (2 * s), ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin N),
        |u x| ≤ C * (1 + ‖x‖) ^ α := Iff.rfl

theorem MemGrowthSpaceOn.mono {N : ℕ} {s : ℝ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : MemGrowthSpaceOn s Ω₂ u) (hΩ : Ω₁ ⊆ Ω₂) :
    MemGrowthSpaceOn s Ω₁ u :=
  ⟨fun x hx ξ hξ ↦ hu.1 x (hΩ hx) ξ hξ, hu.2⟩

theorem MemGrowthSpaceOn.neg {N : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : MemGrowthSpaceOn s Ω u) :
    MemGrowthSpaceOn s Ω (-u) := by
  refine ⟨fun x hx ξ hξ ↦ (hu.1 x hx ξ hξ).neg, ?_⟩
  rcases hu.2 with ⟨α, hα, C, hC, hbd⟩
  exact ⟨α, hα, C, hC, fun x ↦ by simpa [abs_neg] using hbd x⟩

theorem MemGrowthSpaceOn.smul {N : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (c : ℝ) (hu : MemGrowthSpaceOn s Ω u) :
    MemGrowthSpaceOn s Ω (c • u) := by
  refine ⟨fun x hx ξ hξ ↦ (hu.1 x hx ξ hξ).const_smul c, ?_⟩
  rcases hu.2 with ⟨α, hα, C, hC, hbd⟩
  refine ⟨α, hα, (|c| + 1) * C, mul_pos (by positivity) hC, fun x ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  calc |c| * |u x| ≤ (|c| + 1) * |u x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ (|c| + 1) * (C * (1 + ‖x‖) ^ α) := mul_le_mul_of_nonneg_left (hbd x) (by positivity)
    _ = (|c| + 1) * C * (1 + ‖x‖) ^ α := by ring

theorem MemGrowthSpaceOn.add_const {N : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} (hu : MemGrowthSpaceOn s Ω u) (c : ℝ) :
    MemGrowthSpaceOn s Ω (fun x ↦ u x + c) := by
  refine ⟨fun x hx ξ hξ ↦ (hu.1 x hx ξ hξ).add_const c, ?_⟩
  rcases hu.2 with ⟨α, hα, C, hC, hbd⟩
  refine ⟨α, hα, C + |c| + 1, by positivity, fun x ↦ ?_⟩
  have h1 : 1 ≤ (1 + ‖x‖) ^ α := Real.one_le_rpow (by linarith [norm_nonneg x]) hα.1
  calc |u x + c| ≤ |u x| + |c| := abs_add_le _ _
    _ ≤ C * (1 + ‖x‖) ^ α + |c| * (1 + ‖x‖) ^ α := by
        gcongr
        · exact hbd x
        · exact le_mul_of_one_le_right (abs_nonneg c) h1
    _ ≤ (C + |c| + 1) * (1 + ‖x‖) ^ α := by
        have hp : 0 ≤ (1 + ‖x‖) ^ α := by positivity
        nlinarith

theorem MemGrowthSpaceOn.const {N : ℕ} {s : ℝ} (hs : 0 < s)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) (c : ℝ) :
    MemGrowthSpaceOn s Ω (fun _ ↦ c) :=
  ⟨fun _ _ _ _ ↦ measurable_const, 0, ⟨le_rfl, by linarith⟩, |c| + 1, by positivity,
    fun x ↦ by simp [le_add_of_le_of_nonneg le_rfl zero_le_one]⟩

theorem MemGrowthSpaceOn.of_bounded {N : ℕ} {s : ℝ} (hs : 0 < s)
    (Ω : Set (EuclideanSpace ℝ (Fin N))) {u : EuclideanSpace ℝ (Fin N) → ℝ}
    (hm : Measurable u) {M : ℝ} (hM : ∀ x, |u x| ≤ M) :
    MemGrowthSpaceOn s Ω u := by
  refine ⟨fun x _ ξ _ ↦ ?_, 0, ⟨le_rfl, by linarith⟩, max M 1,
    lt_of_lt_of_le zero_lt_one (le_max_right M 1), fun x ↦ ?_⟩
  · exact hm.comp (continuous_const.add (continuous_id.smul continuous_const)).measurable
  · simpa using (hM x).trans (le_max_left M 1)

theorem MemGrowthSpaceOn.add {N : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpaceOn s Ω u) (hv : MemGrowthSpaceOn s Ω v) :
    MemGrowthSpaceOn s Ω (u + v) := by
  refine ⟨fun x hx ξ hξ ↦ (hu.1 x hx ξ hξ).add (hv.1 x hx ξ hξ), ?_⟩
  rcases hu.2 with ⟨α₁, hα₁, C₁, hC₁, hbd₁⟩
  rcases hv.2 with ⟨α₂, hα₂, C₂, hC₂, hbd₂⟩
  refine ⟨max α₁ α₂, ⟨le_max_of_le_left hα₁.1, max_lt hα₁.2 hα₂.2⟩, C₁ + C₂, add_pos hC₁ hC₂,
    fun x ↦ ?_⟩
  have hx1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hp1 : (1 + ‖x‖) ^ α₁ ≤ (1 + ‖x‖) ^ max α₁ α₂ :=
    Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
  have hp2 : (1 + ‖x‖) ^ α₂ ≤ (1 + ‖x‖) ^ max α₁ α₂ :=
    Real.rpow_le_rpow_of_exponent_le hx1 (le_max_right _ _)
  calc |u x + v x| ≤ |u x| + |v x| := abs_add_le _ _
    _ ≤ C₁ * (1 + ‖x‖) ^ α₁ + C₂ * (1 + ‖x‖) ^ α₂ := add_le_add (hbd₁ x) (hbd₂ x)
    _ ≤ C₁ * (1 + ‖x‖) ^ max α₁ α₂ + C₂ * (1 + ‖x‖) ^ max α₁ α₂ := by gcongr
    _ = (C₁ + C₂) * (1 + ‖x‖) ^ max α₁ α₂ := by ring

theorem MemGrowthSpaceOn.min {N : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : MemGrowthSpaceOn s Ω u) (hv : MemGrowthSpaceOn s Ω v) :
    MemGrowthSpaceOn s Ω (fun x ↦ Min.min (u x) (v x)) := by
  refine ⟨fun x hx ξ hξ ↦ (hu.1 x hx ξ hξ).min (hv.1 x hx ξ hξ), ?_⟩
  rcases hu.2 with ⟨α₁, hα₁, C₁, hC₁, hbd₁⟩
  rcases hv.2 with ⟨α₂, hα₂, C₂, hC₂, hbd₂⟩
  refine ⟨max α₁ α₂, ⟨le_max_of_le_left hα₁.1, max_lt hα₁.2 hα₂.2⟩, C₁ + C₂, add_pos hC₁ hC₂,
    fun x ↦ ?_⟩
  have hx1 : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hp1 : (1 + ‖x‖) ^ α₁ ≤ (1 + ‖x‖) ^ max α₁ α₂ :=
    Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left _ _)
  have hp2 : (1 + ‖x‖) ^ α₂ ≤ (1 + ‖x‖) ^ max α₁ α₂ :=
    Real.rpow_le_rpow_of_exponent_le hx1 (le_max_right _ _)
  have hmin : |Min.min (u x) (v x)| ≤ |u x| + |v x| := by
    rcases le_total (u x) (v x) with h | h
    · rw [min_eq_left h]; linarith [abs_nonneg (v x)]
    · rw [min_eq_right h]; linarith [abs_nonneg (u x)]
  calc |Min.min (u x) (v x)| ≤ |u x| + |v x| := hmin
    _ ≤ C₁ * (1 + ‖x‖) ^ α₁ + C₂ * (1 + ‖x‖) ^ α₂ := add_le_add (hbd₁ x) (hbd₂ x)
    _ ≤ (C₁ + C₂) * (1 + ‖x‖) ^ max α₁ α₂ := by nlinarith

theorem MemGrowthSpaceOn.translate {N : ℕ} {s : ℝ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {v : EuclideanSpace ℝ (Fin N)}
    (hu : MemGrowthSpaceOn s Ω' u) (hΩ : ∀ x ∈ Ω, x + v ∈ Ω') :
    MemGrowthSpaceOn s Ω (fun x ↦ u (x + v)) := by
  refine ⟨fun x hx ξ hξ ↦ ?_, ?_⟩
  · have hm := hu.1 (x + v) (hΩ x hx) ξ hξ
    simpa [add_right_comm] using hm
  · rcases hu.2 with ⟨α, hα, C, hC, hbd⟩
    refine ⟨α, hα, C * (1 + ‖v‖) ^ α,
      mul_pos hC (Real.rpow_pos_of_pos (by linarith [norm_nonneg v]) _), fun x ↦ ?_⟩
    have htri : 1 + ‖x + v‖ ≤ (1 + ‖x‖) * (1 + ‖v‖) := by
      have := norm_add_le x v
      nlinarith [norm_nonneg x, norm_nonneg v]
    have hpow : (1 + ‖x + v‖) ^ α ≤ ((1 + ‖x‖) * (1 + ‖v‖)) ^ α :=
      Real.rpow_le_rpow (by linarith [norm_nonneg (x + v)]) htri hα.1
    rw [Real.mul_rpow (by linarith [norm_nonneg x]) (by linarith [norm_nonneg v])] at hpow
    calc |u (x + v)| ≤ C * (1 + ‖x + v‖) ^ α := hbd (x + v)
      _ ≤ C * ((1 + ‖x‖) ^ α * (1 + ‖v‖) ^ α) := mul_le_mul_of_nonneg_left hpow hC.le
      _ = C * (1 + ‖v‖) ^ α * (1 + ‖x‖) ^ α := by ring

theorem MemGrowthSpaceOn.rescale {N : ℕ} {s : ℝ} {Ω Ω' : Set (EuclideanSpace ℝ (Fin N))}
    {u : EuclideanSpace ℝ (Fin N) → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : MemGrowthSpaceOn s Ω' u) (hΩ : ∀ x ∈ Ω, c • x ∈ Ω') :
    MemGrowthSpaceOn s Ω (fun x ↦ u (c • x)) := by
  refine ⟨fun x hx ξ hξ ↦ ?_, ?_⟩
  · have hm := hu.1 (c • x) (hΩ x hx) ξ hξ
    have heq : (fun τ : ℝ ↦ u (c • (x + τ • ξ))) = fun τ : ℝ ↦ u (c • x + (c * τ) • ξ) := by
      ext τ; simp [smul_add, mul_smul]
    rw [heq]
    exact hm.comp (measurable_const_mul c)
  · rcases hu.2 with ⟨α, hα, C, hC, hbd⟩
    refine ⟨α, hα, C * (1 + c) ^ α, mul_pos hC (Real.rpow_pos_of_pos (by linarith) _), fun x ↦ ?_⟩
    have htri : 1 + ‖c • x‖ ≤ (1 + ‖x‖) * (1 + c) := by
      rw [norm_smul, Real.norm_of_nonneg hc.le]
      nlinarith [norm_nonneg x]
    have hpow : (1 + ‖c • x‖) ^ α ≤ ((1 + ‖x‖) * (1 + c)) ^ α :=
      Real.rpow_le_rpow (by linarith [norm_nonneg (c • x)]) htri hα.1
    rw [Real.mul_rpow (by linarith [norm_nonneg x]) (by linarith)] at hpow
    calc |u (c • x)| ≤ C * (1 + ‖c • x‖) ^ α := hbd (c • x)
      _ ≤ C * ((1 + ‖x‖) ^ α * (1 + c) ^ α) := mul_le_mul_of_nonneg_left hpow hC.le
      _ = C * (1 + c) ^ α * (1 + ‖x‖) ^ α := by ring

/-- Replacing $u$ inside $B_r(x_0)$ by a function $\varphi$ (`patchOnBall u φ x₀ r`). -/
def patchOnBall {N : ℕ} (u φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) : EuclideanSpace ℝ (Fin N) → ℝ :=
  fun x ↦ by classical exact if x ∈ Metric.ball x₀ r then φ x else u x

theorem patchOnBall_def {N : ℕ} (u φ : EuclideanSpace ℝ (Fin N) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    patchOnBall u φ x₀ r =
      fun x ↦ by classical exact if x ∈ Metric.ball x₀ r then φ x else u x := rfl

@[simp]
theorem patchOnBall_of_mem {N : ℕ} (u φ : EuclideanSpace ℝ (Fin N) → ℝ)
    {x₀ x : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hx : x ∈ Metric.ball x₀ r) :
    patchOnBall u φ x₀ r x = φ x := by
  classical
  simp [patchOnBall, hx]

@[simp]
theorem patchOnBall_of_notMem {N : ℕ} (u φ : EuclideanSpace ℝ (Fin N) → ℝ)
    {x₀ x : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hx : x ∉ Metric.ball x₀ r) :
    patchOnBall u φ x₀ r x = u x := by
  classical
  simp [patchOnBall, hx]

theorem MemGrowthSpaceOn.patchOnBall {N : ℕ} {s : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {u φ : EuclideanSpace ℝ (Fin N) → ℝ} (hu : MemGrowthSpaceOn s Ω u)
    {x₀ : EuclideanSpace ℝ (Fin N)} {r : ℝ} (_hr : 0 < r)
    (hφ : ContinuousOn φ (Metric.closedBall x₀ r)) :
    MemGrowthSpaceOn s Ω (patchOnBall u φ x₀ r) := by
  refine ⟨fun x hx ξ hξ ↦ ?_, ?_⟩
  · classical
    let B : Set ℝ := {τ : ℝ | x + τ • ξ ∈ Metric.ball x₀ r}
    have hS : MeasurableSet B :=
      (isOpen_ball.preimage
        (continuous_const.add (continuous_id.smul continuous_const))).measurableSet
    have hcont : ContinuousOn (fun τ : ℝ ↦ φ (x + τ • ξ)) B :=
      hφ.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
        (fun _ hτ ↦ ball_subset_closedBall hτ)
    have hm1 : Measurable (Set.indicator B (fun τ : ℝ ↦ φ (x + τ • ξ))) := by
      have hp : Set.indicator B (fun τ : ℝ ↦ φ (x + τ • ξ)) =
          Set.piecewise B (fun τ : ℝ ↦ φ (x + τ • ξ)) 0 := by
        ext τ
        by_cases hτ : τ ∈ B <;> simp [Set.piecewise, hτ]
      rw [hp]
      exact hcont.measurable_piecewise continuousOn_const hS
    have hm2 : Measurable (Set.indicator Bᶜ (fun τ : ℝ ↦ u (x + τ • ξ))) :=
      (hu.1 x hx ξ hξ).indicator hS.compl
    have heq : (fun τ : ℝ ↦ Papers.arxiv_2501_08657.patchOnBall u φ x₀ r (x + τ • ξ)) =
        fun τ : ℝ ↦ Set.indicator B (fun τ : ℝ ↦ φ (x + τ • ξ)) τ +
          Set.indicator Bᶜ (fun τ : ℝ ↦ u (x + τ • ξ)) τ := by
      ext τ
      by_cases hτ : τ ∈ B
      · have hτ' : x + τ • ξ ∈ Metric.ball x₀ r := hτ
        rw [patchOnBall_of_mem u φ hτ', Set.indicator_of_mem hτ,
          Set.indicator_of_notMem (Set.notMem_compl_iff.2 hτ), add_zero]
      · have hτ' : x + τ • ξ ∉ Metric.ball x₀ r := hτ
        rw [patchOnBall_of_notMem u φ hτ', Set.indicator_of_notMem hτ,
          Set.indicator_of_mem hτ, zero_add]
    rw [heq]
    exact hm1.add hm2
  · obtain ⟨M, hM⟩ := isCompact_closedBall x₀ r |>.exists_bound_of_continuousOn hφ
    rcases hu.2 with ⟨α, hα, C, hC, hbd⟩
    have h1 : ∀ x : EuclideanSpace ℝ (Fin N), 1 ≤ (1 + ‖x‖) ^ α :=
      fun x ↦ Real.one_le_rpow (by linarith [norm_nonneg x]) hα.1
    refine ⟨α, hα, C + |M| + 1, by positivity, fun x ↦ ?_⟩
    by_cases hx : x ∈ Metric.ball x₀ r
    · rw [patchOnBall_of_mem u φ hx]
      have hMx : |φ x| ≤ |M| := (hM x (ball_subset_closedBall hx)).trans (le_abs_self M)
      calc |φ x| ≤ |M| * 1 := by linarith
        _ ≤ |M| * (1 + ‖x‖) ^ α := mul_le_mul_of_nonneg_left (h1 x) (abs_nonneg M)
        _ ≤ (C + |M| + 1) * (1 + ‖x‖) ^ α := by
            gcongr; linarith [hC]
    · rw [patchOnBall_of_notMem u φ hx]
      calc |u x| ≤ C * (1 + ‖x‖) ^ α := hbd x
        _ ≤ (C + |M| + 1) * (1 + ‖x‖) ^ α := by
            gcongr; linarith [abs_nonneg M]

end GrowthSpace

/-! ### Directional and truncated operators and viscosity definitions -/

section Operators

/-- Integrand $(u(x + \tau\xi) + u(x - \tau\xi) - 2 u(x)) / \tau^{1 + 2s}$ of $\mathcal{I}_\xi$. -/
def secondDiffIntegrand {N : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (τ : ℝ) : ℝ :=
  (u (x + τ • ξ) + u (x - τ • ξ) - 2 * u x) / τ ^ (1 + 2 * s)

theorem secondDiffIntegrand_def {N : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) (τ : ℝ) :
    secondDiffIntegrand s ξ u x τ =
      (u (x + τ • ξ) + u (x - τ • ξ) - 2 * u x) / τ ^ (1 + 2 * s) := rfl

/-- Directional $2s$-fractional operator $\mathcal{I}_\xi u(x)$. -/
def dirFracOp {N : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  fracConst s * ∫ τ in Set.Ioi (0 : ℝ), secondDiffIntegrand s ξ u x τ

theorem dirFracOp_def {N : ℕ} (s : ℝ) (ξ : EuclideanSpace ℝ (Fin N))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    dirFracOp s ξ u x =
      fracConst s * ∫ τ in Set.Ioi (0 : ℝ), secondDiffIntegrand s ξ u x τ := rfl

/-- Quadratic second-difference bound at $x$ with radius $r > 0$ and constant $M \ge 0$. -/
def HasQuadDiffAt {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (r M : ℝ) : Prop :=
  0 < r ∧ 0 ≤ M ∧
  ∀ h : EuclideanSpace ℝ (Fin N), ‖h‖ < r → |u (x + h) + u (x - h) - 2 * u x| ≤ M * ‖h‖ ^ 2

/-- Extract the $i$-th unit vector of an orthonormal $k$-frame as an element of `ℝ^N`. -/
def frameVec {k N : ℕ} (ξ : TauCeti.finiteOrthonormalFrame ℝ k N) (i : Fin k) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (ξ.1 i)

theorem frameVec_def {k N : ℕ} (ξ : TauCeti.finiteOrthonormalFrame ℝ k N) (i : Fin k) :
    frameVec ξ i = WithLp.toLp 2 (ξ.1 i) := rfl

theorem frameVec_orthonormal {k N : ℕ} (ξ : TauCeti.finiteOrthonormalFrame ℝ k N) :
    Orthonormal ℝ (frameVec ξ) := ξ.2

@[simp]
theorem norm_frameVec {k N : ℕ} (ξ : TauCeti.finiteOrthonormalFrame ℝ k N) (i : Fin k) :
    ‖frameVec ξ i‖ = 1 :=
  (frameVec_orthonormal ξ).1 i

theorem inner_frameVec {k N : ℕ} (ξ : TauCeti.finiteOrthonormalFrame ℝ k N) (i j : Fin k) :
    ⟪frameVec ξ i, frameVec ξ j⟫_ℝ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [(frameVec_orthonormal ξ).1 i]
  · simp [h, (frameVec_orthonormal ξ).2 h]

/-- Construct a `TauCeti.finiteOrthonormalFrame ℝ k N` from an orthonormal family `v`. -/
def mkFrame {k N : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin N)) (hv : Orthonormal ℝ v) :
    TauCeti.finiteOrthonormalFrame ℝ k N :=
  ⟨fun i ↦ (v i).ofLp, by simpa using hv⟩

@[simp]
theorem frameVec_mkFrame {k N : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin N)) (hv : Orthonormal ℝ v)
    (i : Fin k) :
    frameVec (mkFrame v hv) i = v i := by
  ext j; rfl

theorem continuous_frameVec {k N : ℕ} (i : Fin k) :
    Continuous (fun ξ : TauCeti.finiteOrthonormalFrame ℝ k N ↦ frameVec ξ i) := by
  have h1 : Continuous (fun ξ : TauCeti.finiteOrthonormalFrame ℝ k N ↦ ξ.1 i) :=
    (continuous_apply i).comp continuous_subtype_val
  exact (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp h1

/-- Directional sum $\sum_{i=1}^k \mathcal{I}_{\xi_i} u(x)$ along a $k$-frame $\xi$. -/
def frameSumOp {k N : ℕ} (s : ℝ) (ξ : TauCeti.finiteOrthonormalFrame ℝ k N)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ i : Fin k, dirFracOp s (frameVec ξ i) u x

theorem frameSumOp_def {k N : ℕ} (s : ℝ) (ξ : TauCeti.finiteOrthonormalFrame ℝ k N)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    frameSumOp s ξ u x = ∑ i : Fin k, dirFracOp s (frameVec ξ i) u x := rfl

/-- Minimal $k$-th fractional truncated Laplacian $\mathcal{I}^-_k u(x)$. -/
def truncFracOpMin (k : ℕ) {N : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sInf (Set.range fun ξ : TauCeti.finiteOrthonormalFrame ℝ k N ↦ frameSumOp s ξ u x)

/-- Maximal $k$-th fractional truncated Laplacian $\mathcal{I}^+_k u(x)$. -/
def truncFracOpMax (k : ℕ) {N : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  sSup (Set.range fun ξ : TauCeti.finiteOrthonormalFrame ℝ k N ↦ frameSumOp s ξ u x)

theorem truncFracOpMin_def (k : ℕ) {N : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    truncFracOpMin k s u x =
      sInf (Set.range fun ξ : TauCeti.finiteOrthonormalFrame ℝ k N ↦ frameSumOp s ξ u x) := rfl

theorem truncFracOpMax_def (k : ℕ) {N : ℕ} (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    truncFracOpMax k s u x =
      sSup (Set.range fun ξ : TauCeti.finiteOrthonormalFrame ℝ k N ↦ frameSumOp s ξ u x) := rfl

/-- Selector for minimal or maximal $k$-th fractional truncated Laplacian $\mathcal{I}^\pm_k$. -/
inductive TruncLapKind : Type
  | min (k : ℕ)
  | max (k : ℕ)

/-- Evaluate the $k$-th fractional truncated Laplacian specified by `op : TruncLapKind`. -/
def truncFracOp {N : ℕ} (op : TruncLapKind) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  match op with
  | .min k => truncFracOpMin k s u x
  | .max k => truncFracOpMax k s u x

@[simp]
theorem truncFracOp_min {N : ℕ} (k : ℕ) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    truncFracOp (.min k) s u x = truncFracOpMin k s u x := rfl

@[simp]
theorem truncFracOp_max {N : ℕ} (k : ℕ) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) :
    truncFracOp (.max k) s u x = truncFracOpMax k s u x := rfl

/-- Rank index $k$ associated to `op : TruncLapKind`. -/
def TruncLapKind.rank : TruncLapKind → ℕ
  | .min k => k
  | .max k => k

@[simp]
theorem TruncLapKind.rank_min (k : ℕ) : (TruncLapKind.min k).rank = k := rfl

@[simp]
theorem TruncLapKind.rank_max (k : ℕ) : (TruncLapKind.max k).rank = k := rfl

/-- Viscosity supersolution of $\mathcal{I} u + f(x, u) = 0$ in $\Omega \subseteq \mathbb{R}^N$. -/
def IsViscositySupersol {N : ℕ} (op : TruncLapKind) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  MemGrowthSpaceOn s Ω u ∧ LowerSemicontinuousOn u Ω ∧
  ∀ x₀ ∈ Ω, ∀ r > 0, Metric.ball x₀ r ⊆ Ω →
    ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r) →
      φ x₀ = u x₀ → (∀ x ∈ Metric.ball x₀ r, φ x ≤ u x) →
      truncFracOp op s (patchOnBall u φ x₀ r) x₀ + f x₀ (u x₀) ≤ 0

/-- Viscosity subsolution of $\mathcal{I} u + f(x, u) = 0$ in $\Omega \subseteq \mathbb{R}^N$. -/
def IsViscositySubsol {N : ℕ} (op : TruncLapKind) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  MemGrowthSpaceOn s Ω u ∧ UpperSemicontinuousOn u Ω ∧
  ∀ x₀ ∈ Ω, ∀ r > 0, Metric.ball x₀ r ⊆ Ω →
    ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r) →
      φ x₀ = u x₀ → (∀ x ∈ Metric.ball x₀ r, u x ≤ φ x) →
      0 ≤ truncFracOp op s (patchOnBall u φ x₀ r) x₀ + f x₀ (u x₀)

theorem isViscositySupersol_def {N : ℕ} (op : TruncLapKind) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsViscositySupersol op s Ω f u =
      (MemGrowthSpaceOn s Ω u ∧ LowerSemicontinuousOn u Ω ∧
      ∀ x₀ ∈ Ω, ∀ r > 0, Metric.ball x₀ r ⊆ Ω →
        ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r) →
          φ x₀ = u x₀ → (∀ x ∈ Metric.ball x₀ r, φ x ≤ u x) →
          truncFracOp op s (patchOnBall u φ x₀ r) x₀ + f x₀ (u x₀) ≤ 0) := rfl

@[simp, grind =]
theorem isViscositySupersol_iff {N : ℕ} (op : TruncLapKind) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsViscositySupersol op s Ω f u ↔
      MemGrowthSpaceOn s Ω u ∧ LowerSemicontinuousOn u Ω ∧
      ∀ x₀ ∈ Ω, ∀ r > 0, Metric.ball x₀ r ⊆ Ω →
        ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r) →
          φ x₀ = u x₀ → (∀ x ∈ Metric.ball x₀ r, φ x ≤ u x) →
          truncFracOp op s (patchOnBall u φ x₀ r) x₀ + f x₀ (u x₀) ≤ 0 := Iff.rfl

theorem isViscositySubsol_def {N : ℕ} (op : TruncLapKind) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsViscositySubsol op s Ω f u =
      (MemGrowthSpaceOn s Ω u ∧ UpperSemicontinuousOn u Ω ∧
      ∀ x₀ ∈ Ω, ∀ r > 0, Metric.ball x₀ r ⊆ Ω →
        ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r) →
          φ x₀ = u x₀ → (∀ x ∈ Metric.ball x₀ r, u x ≤ φ x) →
          0 ≤ truncFracOp op s (patchOnBall u φ x₀ r) x₀ + f x₀ (u x₀)) := rfl

@[simp, grind =]
theorem isViscositySubsol_iff {N : ℕ} (op : TruncLapKind) (s : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsViscositySubsol op s Ω f u ↔
      MemGrowthSpaceOn s Ω u ∧ UpperSemicontinuousOn u Ω ∧
      ∀ x₀ ∈ Ω, ∀ r > 0, Metric.ball x₀ r ⊆ Ω →
        ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
          ContDiffOn ℝ 2 φ (Metric.closedBall x₀ r) →
          φ x₀ = u x₀ → (∀ x ∈ Metric.ball x₀ r, u x ≤ φ x) →
          0 ≤ truncFracOp op s (patchOnBall u φ x₀ r) x₀ + f x₀ (u x₀) := Iff.rfl

/-- Viscosity supersolution of $\mathcal{I} u + u^p = 0$ in $\mathbb{R}^N_+$ with
$u \ge 0$ in $\mathbb{R}^N \setminus \mathbb{R}^N_+$. -/
def IsHalfSpacePowSupersol {N : ℕ} (op : TruncLapKind) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  IsViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ p) u ∧
  ∀ x : EuclideanSpace ℝ (Fin N), x ∉ halfSpacePos N → 0 ≤ u x

theorem isHalfSpacePowSupersol_def {N : ℕ} (op : TruncLapKind) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsHalfSpacePowSupersol op s p u =
      (IsViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ p) u ∧
      ∀ x : EuclideanSpace ℝ (Fin N), x ∉ halfSpacePos N → 0 ≤ u x) := rfl

@[simp, grind =]
theorem isHalfSpacePowSupersol_iff {N : ℕ} (op : TruncLapKind) (s p : ℝ)
    (u : EuclideanSpace ℝ (Fin N) → ℝ) :
    IsHalfSpacePowSupersol op s p u ↔
      IsViscositySupersol op s (halfSpacePos N) (fun _ y ↦ y ^ p) u ∧
      ∀ x : EuclideanSpace ℝ (Fin N), x ∉ halfSpacePos N → 0 ≤ u x := Iff.rfl

end Operators

end Papers.arxiv_2501_08657
