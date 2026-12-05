module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rod Halburd, Risto Korhonen, Yan Liu,
   Techheang Meng, "On the extension of analytic solutions of first-order difference equations",
   arXiv:2502.03955, https://arxiv.org/abs/2502.03955, DOI:
   https://doi.org/10.1016/j.jmaa.2025.130336. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MeromorphicDifference.Shift
public import PaperLib.Analysis.Nevanlinna.RationalFunction
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Half-Planes, Strips, Left-Half-Plane Branches, Banach Contraction, and Meromorphic Continuation

Shared analytic infrastructure for the formalization of `arXiv:2502.03955`:

- Left and right half-planes and horizontal strips (`negHalfPlane`, `negStrip`, `posStrip`)
  together with asymptotic strip filters (`stripNegFilter`, `stripPosFilter`).
- Holomorphic logarithm and fractional-power branches on the open left half-plane (`leftLog`,
  `leftPow`) avoiding the principal branch cut along `(-∞, 0]`.
- Completeness of closed weighted spaces of bounded holomorphic functions in `(U →ᵇ ℂ)` and the
  Banach fixed-point theorem (`th3_1`).
- Identity principle and forward meromorphic continuation on
  `TauCeti.RiemannSurface.MeromorphicFunction ℂ` for autonomous and non-autonomous equations.

## Source correspondence

- `HalburdKLM.tex:89-93`, `126-132`, `167-170`: `negHalfPlane`, `negStrip`, `posStrip`,
  `stripNegFilter`, `stripPosFilter`.
- `HalburdKLM.tex:218-220`: `th3_1`.
- `HalburdKLM.tex:262-278`, `519`, `1005-1020`, `1087-1091`: completeness of bounded analytic
  strip/half-plane spaces and meromorphic continuation across strips and half-planes.
-/

public section

namespace Papers.arxiv_2502_03955

open Complex Filter Metric Set Topology
open scoped BoundedContinuousFunction Manifold OnePoint

section DomainsAndFilters

/-- The left open half-plane $D(\rho) := \{z \in \mathbb{C} \mid \mathrm{Re}(z) < -\rho\}$. -/
def negHalfPlane (ρ : ℝ) : Set ℂ := {z : ℂ | z.re < -ρ}

/-- Definitional unfolding of `negHalfPlane`. -/
theorem negHalfPlane_def (ρ : ℝ) : negHalfPlane ρ = {z : ℂ | z.re < -ρ} := by
  rw [negHalfPlane]

/-- Membership characterization for `negHalfPlane`. -/
@[simp, grind =]
theorem mem_negHalfPlane_iff {ρ : ℝ} {z : ℂ} : z ∈ negHalfPlane ρ ↔ z.re < -ρ := by
  rw [negHalfPlane_def]; rfl

/-- The left horizontal half-strip
$D(\rho, \sigma) := \{z \in \mathbb{C} \mid \mathrm{Re}(z) < -\rho,\ |\mathrm{Im}(z)| < \sigma\}$.
-/
def negStrip (ρ σ : ℝ) : Set ℂ := {z : ℂ | z.re < -ρ ∧ |z.im| < σ}

/-- Definitional unfolding of `negStrip`. -/
theorem negStrip_def (ρ σ : ℝ) : negStrip ρ σ = {z : ℂ | z.re < -ρ ∧ |z.im| < σ} := by
  rw [negStrip]

/-- Membership characterization for `negStrip`. -/
@[simp, grind =]
theorem mem_negStrip_iff {ρ σ : ℝ} {z : ℂ} :
    z ∈ negStrip ρ σ ↔ z.re < -ρ ∧ |z.im| < σ := by
  rw [negStrip_def]; rfl

/-- The right horizontal half-strip
$\widehat{D}(\rho, \sigma) :=
\{z \in \mathbb{C} \mid \mathrm{Re}(z) > \rho,\ |\mathrm{Im}(z)| < \sigma\}$. -/
def posStrip (ρ σ : ℝ) : Set ℂ := {z : ℂ | ρ < z.re ∧ |z.im| < σ}

/-- Definitional unfolding of `posStrip`. -/
theorem posStrip_def (ρ σ : ℝ) : posStrip ρ σ = {z : ℂ | ρ < z.re ∧ |z.im| < σ} := by
  rw [posStrip]

/-- Membership characterization for `posStrip`. -/
@[simp, grind =]
theorem mem_posStrip_iff {ρ σ : ℝ} {z : ℂ} :
    z ∈ posStrip ρ σ ↔ ρ < z.re ∧ |z.im| < σ := by
  rw [posStrip_def]; rfl

/-- The full horizontal strip $\{z \in \mathbb{C} \mid |\mathrm{Im}(z)| < \sigma\}$. -/
def horizStrip (σ : ℝ) : Set ℂ := {z : ℂ | |z.im| < σ}

/-- Definitional unfolding of `horizStrip`. -/
theorem horizStrip_def (σ : ℝ) : horizStrip σ = {z : ℂ | |z.im| < σ} := by
  rw [horizStrip]

/-- Membership characterization for `horizStrip`. -/
@[simp, grind =]
theorem mem_horizStrip_iff {σ : ℝ} {z : ℂ} : z ∈ horizStrip σ ↔ |z.im| < σ := by
  rw [horizStrip_def]; rfl

/-- Filter expressing $\mathrm{Re}(z) \to -\infty$ inside the horizontal strip
$|\mathrm{Im}(z)| < \sigma$. -/
def stripNegFilter (σ : ℝ) : Filter ℂ :=
  Filter.comap Complex.re Filter.atBot ⊓ Filter.principal (horizStrip σ)

/-- Definitional unfolding of `stripNegFilter`. -/
theorem stripNegFilter_def (σ : ℝ) :
    stripNegFilter σ =
      Filter.comap Complex.re Filter.atBot ⊓ Filter.principal (horizStrip σ) := by
  rw [stripNegFilter]

/-- Filter expressing $\mathrm{Re}(z) \to +\infty$ inside the horizontal strip
$|\mathrm{Im}(z)| < \sigma$. -/
def stripPosFilter (σ : ℝ) : Filter ℂ :=
  Filter.comap Complex.re Filter.atTop ⊓ Filter.principal (horizStrip σ)

/-- Definitional unfolding of `stripPosFilter`. -/
theorem stripPosFilter_def (σ : ℝ) :
    stripPosFilter σ =
      Filter.comap Complex.re Filter.atTop ⊓ Filter.principal (horizStrip σ) := by
  rw [stripPosFilter]

theorem isOpen_negHalfPlane (ρ : ℝ) : IsOpen (negHalfPlane ρ) := by
  rw [negHalfPlane_def]
  exact isOpen_lt Complex.continuous_re continuous_const

theorem isOpen_negStrip (ρ σ : ℝ) : IsOpen (negStrip ρ σ) := by
  rw [negStrip_def]
  exact (isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

theorem isOpen_posStrip (ρ σ : ℝ) : IsOpen (posStrip ρ σ) := by
  rw [posStrip_def]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)

theorem isOpen_horizStrip (σ : ℝ) : IsOpen (horizStrip σ) := by
  rw [horizStrip_def]
  exact isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

private lemma convex_lt_comb {a b u v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : u < c) (hv : v < c) : a * u + b * v < c := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hv
  · have h1 : a * u < a * c := mul_lt_mul_of_pos_left hu ha_pos
    have h2 : b * v ≤ b * c := mul_le_mul_of_nonneg_left hv.le hb
    linarith [show a * c + b * c = c by linear_combination c * hab]

private lemma convex_gt_comb {a b u v c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : c < u) (hv : c < v) : c < a * u + b * v := by
  have h := convex_lt_comb ha hb hab (neg_lt_neg hu) (neg_lt_neg hv)
  linarith

theorem convex_negHalfPlane (ρ : ℝ) : Convex ℝ (negHalfPlane ρ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_negHalfPlane_iff] at hx hy ⊢
  simp only [Complex.real_smul, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact convex_lt_comb ha hb hab hx hy

theorem convex_negStrip (ρ σ : ℝ) : Convex ℝ (negStrip ρ σ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_negStrip_iff] at hx hy ⊢
  simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  refine ⟨convex_lt_comb ha hb hab hx.1 hy.1, ?_⟩
  rw [abs_lt] at hx hy ⊢
  exact ⟨convex_gt_comb ha hb hab hx.2.1 hy.2.1, convex_lt_comb ha hb hab hx.2.2 hy.2.2⟩

theorem convex_posStrip (ρ σ : ℝ) : Convex ℝ (posStrip ρ σ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_posStrip_iff] at hx hy ⊢
  simp only [Complex.real_smul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  refine ⟨convex_gt_comb ha hb hab hx.1 hy.1, ?_⟩
  rw [abs_lt] at hx hy ⊢
  exact ⟨convex_gt_comb ha hb hab hx.2.1 hy.2.1, convex_lt_comb ha hb hab hx.2.2 hy.2.2⟩

theorem convex_horizStrip (σ : ℝ) : Convex ℝ (horizStrip σ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_horizStrip_iff] at hx hy ⊢
  simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  rw [abs_lt] at hx hy ⊢
  exact ⟨convex_gt_comb ha hb hab hx.1 hy.1, convex_lt_comb ha hb hab hx.2 hy.2⟩

theorem isPreconnected_negHalfPlane (ρ : ℝ) : IsPreconnected (negHalfPlane ρ) :=
  (convex_negHalfPlane ρ).isPreconnected

theorem isPreconnected_negStrip (ρ σ : ℝ) : IsPreconnected (negStrip ρ σ) :=
  (convex_negStrip ρ σ).isPreconnected

theorem isPreconnected_posStrip (ρ σ : ℝ) : IsPreconnected (posStrip ρ σ) :=
  (convex_posStrip ρ σ).isPreconnected

theorem isPreconnected_horizStrip (σ : ℝ) : IsPreconnected (horizStrip σ) :=
  (convex_horizStrip σ).isPreconnected

theorem nonempty_negHalfPlane (ρ : ℝ) : (negHalfPlane ρ).Nonempty :=
  ⟨((-ρ - 1 : ℝ) : ℂ), by simp [mem_negHalfPlane_iff]⟩

theorem nonempty_negStrip {ρ σ : ℝ} (hσ : 0 < σ) : (negStrip ρ σ).Nonempty :=
  ⟨((-ρ - 1 : ℝ) : ℂ), by simp [mem_negStrip_iff, hσ]⟩

theorem nonempty_posStrip {ρ σ : ℝ} (hσ : 0 < σ) : (posStrip ρ σ).Nonempty :=
  ⟨((ρ + 1 : ℝ) : ℂ), by simp [mem_posStrip_iff, hσ]⟩

theorem nonempty_horizStrip {σ : ℝ} (hσ : 0 < σ) : (horizStrip σ).Nonempty :=
  ⟨0, by simp [mem_horizStrip_iff, hσ]⟩

theorem negStrip_subset_negHalfPlane {ρ σ : ℝ} : negStrip ρ σ ⊆ negHalfPlane ρ :=
  fun _ hz ↦ hz.1

theorem negHalfPlane_mono {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) : negHalfPlane ρ₂ ⊆ negHalfPlane ρ₁ :=
  fun _ hz ↦ lt_of_lt_of_le hz (neg_le_neg h)

theorem negStrip_mono {ρ₁ ρ₂ σ₁ σ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (hσ : σ₁ ≤ σ₂) :
    negStrip ρ₂ σ₁ ⊆ negStrip ρ₁ σ₂ :=
  fun _ hz ↦ ⟨lt_of_lt_of_le hz.1 (neg_le_neg hρ), lt_of_lt_of_le hz.2 hσ⟩

theorem posStrip_mono {ρ₁ ρ₂ σ₁ σ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (hσ : σ₁ ≤ σ₂) :
    posStrip ρ₂ σ₁ ⊆ posStrip ρ₁ σ₂ :=
  fun _ hz ↦ ⟨lt_of_le_of_lt hρ hz.1, lt_of_lt_of_le hz.2 hσ⟩

theorem sub_nat_mem_negHalfPlane {ρ : ℝ} {z : ℂ} (hz : z ∈ negHalfPlane ρ) (k : ℕ) :
    z - k ∈ negHalfPlane ρ := by
  rw [mem_negHalfPlane_iff] at hz ⊢
  simp only [Complex.sub_re, Complex.natCast_re]
  linarith

theorem sub_nat_mem_negStrip {ρ σ : ℝ} {z : ℂ} (hz : z ∈ negStrip ρ σ) (k : ℕ) :
    z - k ∈ negStrip ρ σ := by
  rw [mem_negStrip_iff] at hz ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im, sub_zero]
  exact ⟨by linarith [hz.1], hz.2⟩

theorem add_nat_mem_posStrip {ρ σ : ℝ} {z : ℂ} (hz : z ∈ posStrip ρ σ) (k : ℕ) :
    z + k ∈ posStrip ρ σ := by
  rw [mem_posStrip_iff] at hz ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im, add_zero]
  exact ⟨by linarith [hz.1], hz.2⟩

theorem norm_gt_of_mem_negHalfPlane {ρ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∈ negHalfPlane ρ) :
    ρ < ‖z‖ := by
  rw [mem_negHalfPlane_iff] at hz
  have hre : ρ < |z.re| := by rw [abs_of_neg (by linarith)]; linarith
  exact hre.trans_le (Complex.abs_re_le_norm z)

theorem norm_gt_of_mem_posStrip {ρ σ : ℝ} (hρ : 0 ≤ ρ) {z : ℂ} (hz : z ∈ posStrip ρ σ) :
    ρ < ‖z‖ := by
  rw [mem_posStrip_iff] at hz
  have hre : ρ < |z.re| := by rw [abs_of_pos (by linarith)]; linarith
  exact hre.trans_le (Complex.abs_re_le_norm z)

theorem stripNegFilter_neBot {σ : ℝ} (hσ : 0 < σ) : (stripNegFilter σ).NeBot := by
  rw [stripNegFilter_def, Filter.inf_principal_neBot_iff]
  intro U hU
  rw [Filter.mem_comap] at hU
  obtain ⟨s, hs, hsub⟩ := hU
  obtain ⟨R, hR⟩ := Filter.mem_atBot_sets.mp hs
  refine ⟨((min (-1) R : ℝ) : ℂ), hsub ?_, ?_⟩
  · simpa using hR (min (-1) R) (min_le_right _ _)
  · simp [mem_horizStrip_iff, hσ]

theorem stripPosFilter_neBot {σ : ℝ} (hσ : 0 < σ) : (stripPosFilter σ).NeBot := by
  rw [stripPosFilter_def, Filter.inf_principal_neBot_iff]
  intro U hU
  rw [Filter.mem_comap] at hU
  obtain ⟨s, hs, hsub⟩ := hU
  obtain ⟨R, hR⟩ := Filter.mem_atTop_sets.mp hs
  refine ⟨((max 1 R : ℝ) : ℂ), hsub ?_, ?_⟩
  · simpa using hR (max 1 R) (le_max_right _ _)
  · simp [mem_horizStrip_iff, hσ]

theorem eventually_stripNegFilter_iff {σ : ℝ} {p : ℂ → Prop} :
    (∀ᶠ z in stripNegFilter σ, p z) ↔ ∃ ρ > 0, ∀ z ∈ negStrip ρ σ, p z := by
  rw [stripNegFilter_def, Filter.eventually_inf_principal, Filter.eventually_comap,
    Filter.eventually_atBot]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨max 1 (-R + 1), by positivity, fun z hz ↦ ?_⟩
    rw [mem_negStrip_iff] at hz
    have hzR : z.re ≤ R := by linarith [le_max_right (1 : ℝ) (-R + 1), hz.1]
    exact hR z.re hzR z rfl (mem_horizStrip_iff.mpr hz.2)
  · rintro ⟨ρ, _, hp⟩
    refine ⟨-ρ - 1, fun b hb z hre hzim ↦ hp z ?_⟩
    rw [mem_negStrip_iff]
    exact ⟨by linarith, mem_horizStrip_iff.mp hzim⟩

theorem eventually_stripPosFilter_iff {σ : ℝ} {p : ℂ → Prop} :
    (∀ᶠ z in stripPosFilter σ, p z) ↔ ∃ ρ > 0, ∀ z ∈ posStrip ρ σ, p z := by
  rw [stripPosFilter_def, Filter.eventually_inf_principal, Filter.eventually_comap,
    Filter.eventually_atTop]
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨max 1 (R + 1), by positivity, fun z hz ↦ ?_⟩
    rw [mem_posStrip_iff] at hz
    have hzR : R ≤ z.re := by linarith [le_max_right (1 : ℝ) (R + 1), hz.1]
    exact hR z.re hzR z rfl (mem_horizStrip_iff.mpr hz.2)
  · rintro ⟨ρ, _, hp⟩
    refine ⟨ρ + 1, fun b hb z hre hzim ↦ hp z ?_⟩
    rw [mem_posStrip_iff]
    exact ⟨by linarith, mem_horizStrip_iff.mp hzim⟩

theorem negStrip_mem_stripNegFilter (ρ σ : ℝ) : negStrip ρ σ ∈ stripNegFilter σ :=
  eventually_stripNegFilter_iff.mpr
    ⟨max 1 ρ, by positivity, fun _ hz ↦ negStrip_mono (le_max_right _ _) le_rfl hz⟩

theorem posStrip_mem_stripPosFilter (ρ σ : ℝ) : posStrip ρ σ ∈ stripPosFilter σ :=
  eventually_stripPosFilter_iff.mpr
    ⟨max 1 ρ, by positivity, fun _ hz ↦ posStrip_mono (le_max_right _ _) le_rfl hz⟩

theorem tendsto_stripNegFilter_iff {α : Type*} [TopologicalSpace α] {σ : ℝ} {f : ℂ → α}
    {a : α} :
    Tendsto f (stripNegFilter σ) (𝓝 a) ↔
      ∀ s ∈ 𝓝 a, ∃ ρ > 0, ∀ z ∈ negStrip ρ σ, f z ∈ s := by
  simp only [Filter.tendsto_def]
  exact forall₂_congr fun s _ ↦ eventually_stripNegFilter_iff

theorem tendsto_stripPosFilter_iff {α : Type*} [TopologicalSpace α] {σ : ℝ} {f : ℂ → α}
    {a : α} :
    Tendsto f (stripPosFilter σ) (𝓝 a) ↔
      ∀ s ∈ 𝓝 a, ∃ ρ > 0, ∀ z ∈ posStrip ρ σ, f z ∈ s := by
  simp only [Filter.tendsto_def]
  exact forall₂_congr fun s _ ↦ eventually_stripPosFilter_iff

end DomainsAndFilters

section LeftLogAndPow

/-- Holomorphic logarithm branch on the open left half-plane
$\{z \in \mathbb{C} \mid \mathrm{Re}(z) < 0\}$, defined by
$\log_{\mathrm{left}}(z) := \log(-z) + \mathrm{i}\pi$. -/
noncomputable def leftLog (z : ℂ) : ℂ := Complex.log (-z) + Complex.I * Real.pi

/-- Definitional unfolding of `leftLog`. -/
theorem leftLog_def (z : ℂ) :
    leftLog z = Complex.log (-z) + Complex.I * Real.pi := by
  rw [leftLog]

/-- Holomorphic complex power branch on the open left half-plane,
defined by $z_{\mathrm{left}}^s := \exp(s \cdot \log_{\mathrm{left}}(z))$. -/
noncomputable def leftPow (z s : ℂ) : ℂ := Complex.exp (s * leftLog z)

/-- Definitional unfolding of `leftPow`. -/
theorem leftPow_def (z s : ℂ) :
    leftPow z s = Complex.exp (s * leftLog z) := by
  rw [leftPow]

@[simp]
theorem exp_leftLog {z : ℂ} (hz : z ≠ 0) : Complex.exp (leftLog z) = z := by
  rw [leftLog_def, Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr hz),
    mul_comm Complex.I _, Complex.exp_pi_mul_I]
  ring

theorem neg_mem_slitPlane_of_re_neg {z : ℂ} (hz : z.re < 0) : (-z) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  simpa using neg_pos.mpr hz

theorem analyticAt_leftLog {z : ℂ} (hz : z.re < 0) : AnalyticAt ℂ leftLog z := by
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.log (-w)) z :=
    (analyticAt_clog (neg_mem_slitPlane_of_re_neg hz)).comp analyticAt_id.neg
  have hdef : leftLog = fun w : ℂ ↦ Complex.log (-w) + Complex.I * Real.pi :=
    funext leftLog_def
  rw [hdef]
  exact h1.add analyticAt_const

theorem analyticOnNhd_leftLog : AnalyticOnNhd ℂ leftLog {z : ℂ | z.re < 0} :=
  fun _ hz ↦ analyticAt_leftLog hz

theorem analyticOnNhd_leftLog_negHalfPlane (ρ : ℝ) (hρ : 0 ≤ ρ) :
    AnalyticOnNhd ℂ leftLog (negHalfPlane ρ) :=
  analyticOnNhd_leftLog.mono fun _ hz ↦ lt_of_lt_of_le hz (neg_nonpos.mpr hρ)

theorem analyticAt_leftPow {z : ℂ} (hz : z.re < 0) (s : ℂ) :
    AnalyticAt ℂ (fun w ↦ leftPow w s) z := by
  have hdef : (fun w ↦ leftPow w s) = fun w ↦ Complex.exp (s * leftLog w) :=
    funext fun w ↦ leftPow_def w s
  rw [hdef]
  exact (analyticAt_const.mul (analyticAt_leftLog hz)).cexp

theorem analyticOnNhd_leftPow (s : ℂ) :
    AnalyticOnNhd ℂ (fun w ↦ leftPow w s) {z : ℂ | z.re < 0} :=
  fun _ hz ↦ analyticAt_leftPow hz s

theorem analyticOnNhd_leftPow_negHalfPlane (ρ : ℝ) (hρ : 0 ≤ ρ) (s : ℂ) :
    AnalyticOnNhd ℂ (fun w ↦ leftPow w s) (negHalfPlane ρ) :=
  (analyticOnNhd_leftPow s).mono fun _ hz ↦ lt_of_lt_of_le hz (neg_nonpos.mpr hρ)

@[simp]
theorem leftPow_zero (z : ℂ) : leftPow z 0 = 1 := by
  simp [leftPow_def]

@[simp]
theorem leftPow_one {z : ℂ} (hz : z ≠ 0) : leftPow z 1 = z := by
  simp [leftPow_def, exp_leftLog hz]

theorem leftPow_add (z s₁ s₂ : ℂ) :
    leftPow z (s₁ + s₂) = leftPow z s₁ * leftPow z s₂ := by
  simp only [leftPow_def, add_mul, Complex.exp_add]

theorem leftPow_natCast {z : ℂ} (hz : z ≠ 0) (n : ℕ) : leftPow z n = z ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, leftPow_add, ih, leftPow_one hz, pow_succ]

theorem leftPow_ne_zero (z s : ℂ) : leftPow z s ≠ 0 := by
  rw [leftPow_def]
  exact Complex.exp_ne_zero _

theorem leftLog_re (z : ℂ) : (leftLog z).re = Real.log ‖z‖ := by
  simp [leftLog_def, Complex.log_re]

theorem norm_leftPow_ofReal {z : ℂ} (hz : z ≠ 0) (r : ℝ) :
    ‖leftPow z (r : ℂ)‖ = ‖z‖ ^ r := by
  rw [leftPow_def, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, leftLog_re, mul_comm r _, ← Real.rpow_def_of_pos (norm_pos_iff.mpr hz) r]

theorem abs_leftLog_im_le {z : ℂ} (hz : z.re < 0) : |(leftLog z).im| ≤ 3 * Real.pi / 2 := by
  rw [leftLog_def, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  have hre : 0 < (-z).re := by simpa using neg_pos.mpr hz
  have hlt : |Complex.arg (-z)| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  rw [abs_lt] at hlt
  rw [abs_le, Complex.log_im]
  constructor <;> linarith [Real.pi_pos, hlt.1, hlt.2]

theorem norm_leftLog_le {z : ℂ} (hz : z.re < 0) (hz1 : 1 ≤ ‖z‖) :
    ‖leftLog z‖ ≤ Real.log ‖z‖ + 3 * Real.pi / 2 := by
  have h1 : ‖leftLog z‖ ≤ |(leftLog z).re| + |(leftLog z).im| :=
    Complex.norm_le_abs_re_add_abs_im (leftLog z)
  have hre : |(leftLog z).re| = Real.log ‖z‖ := by
    rw [leftLog_re, abs_of_nonneg (Real.log_nonneg hz1)]
  linarith [h1, hre, abs_leftLog_im_le hz]

theorem hasDerivAt_leftLog {z : ℂ} (hz : z.re < 0) : HasDerivAt leftLog z⁻¹ z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.log (-w)) ((-z)⁻¹ * (-1)) z :=
    (Complex.hasDerivAt_log (neg_mem_slitPlane_of_re_neg hz)).comp z (hasDerivAt_id z).neg
  have h2 : (-z)⁻¹ * (-1 : ℂ) = z⁻¹ := by rw [inv_neg, neg_mul_neg, mul_one]
  rw [h2] at h1
  have hdef : leftLog = fun w : ℂ ↦ Complex.log (-w) + Complex.I * Real.pi :=
    funext leftLog_def
  rw [hdef]
  simpa only [add_zero] using h1.fun_add (hasDerivAt_const z (Complex.I * Real.pi))

theorem hasDerivAt_leftPow {z : ℂ} (hz : z.re < 0) (s : ℂ) :
    HasDerivAt (fun w ↦ leftPow w s) (s * leftPow z s * z⁻¹) z := by
  have hmul : HasDerivAt (fun w ↦ s * leftLog w) (s * z⁻¹) z :=
    (hasDerivAt_leftLog hz).const_mul s
  have hdef : (fun w ↦ leftPow w s) = fun w ↦ Complex.exp (s * leftLog w) :=
    funext fun w ↦ leftPow_def w s
  rw [hdef, leftPow_def]
  simpa [mul_assoc, mul_left_comm] using hmul.cexp

theorem leftLog_add_one_sub {z : ℂ} (hz : z.re < -1) :
    leftLog (z + 1) - leftLog z = Complex.log (1 + z⁻¹) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz; linarith
  have hz1 : z + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hpos0 : 0 < (-z).re := by simp; linarith
  have hquot : 1 + z⁻¹ = -(z + 1) / (-z) := by field_simp [hz0]
  rw [leftLog_def, leftLog_def, add_sub_add_right_eq_sub, hquot]
  have hmul : -(z + 1) = (-z) * (-(z + 1) / (-z)) := by
    have hn : -z ≠ 0 := neg_ne_zero.mpr hz0
    field_simp [hn]
  have hre_div : 0 < (-(z + 1) / (-z)).re := by
    rw [← hquot, Complex.add_re, Complex.one_re, Complex.inv_re]
    have hnsq : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.normSq_apply]; ring
    have hnz : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
    have hnum : 0 < Complex.normSq z + z.re := by
      rw [hnsq]; nlinarith [sq_nonneg z.im]
    rw [one_add_div hnz.ne']
    exact div_pos hnum hnz
  have harg_lt1 : |(Complex.log (-z)).im| < Real.pi / 2 := by
    rw [Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos0)
  have harg_lt2 : |(Complex.log (-(z + 1) / (-z))).im| < Real.pi / 2 := by
    rw [Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_div)
  have him_gt : -Real.pi < (Complex.log (-z) + Complex.log (-(z + 1) / (-z))).im := by
    rw [Complex.add_im]; rw [abs_lt] at harg_lt1 harg_lt2; linarith
  have him_le : (Complex.log (-z) + Complex.log (-(z + 1) / (-z))).im ≤ Real.pi := by
    rw [Complex.add_im]; rw [abs_lt] at harg_lt1 harg_lt2; linarith
  have hexp : Complex.exp (Complex.log (-z) + Complex.log (-(z + 1) / (-z))) = -(z + 1) := by
    rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr hz0),
      Complex.exp_log (div_ne_zero (neg_ne_zero.mpr hz1) (neg_ne_zero.mpr hz0)), ← hmul]
  have hadd := Complex.log_exp him_gt him_le
  rw [hexp] at hadd
  rw [hadd, add_sub_cancel_left]

theorem leftLog_sub_one {z : ℂ} (hz : z.re < 0) :
    leftLog (z - 1) - leftLog z = Complex.log (1 - z⁻¹) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hz1 : z - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hpos0 : 0 < (-z).re := by simp; linarith
  have hquot : 1 - z⁻¹ = -(z - 1) / (-z) := by field_simp [hz0]
  rw [leftLog_def, leftLog_def, add_sub_add_right_eq_sub, hquot]
  have hre_div : 0 < (-(z - 1) / (-z)).re := by
    rw [← hquot, Complex.sub_re, Complex.one_re, Complex.inv_re]
    have hsq : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz0
    have hdiv_neg : z.re / Complex.normSq z < 0 := div_neg_of_neg_of_pos hz hsq
    linarith
  have harg_lt1 : |(Complex.log (-z)).im| < Real.pi / 2 := by
    rw [Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpos0)
  have harg_lt2 : |(Complex.log (-(z - 1) / (-z))).im| < Real.pi / 2 := by
    rw [Complex.log_im]; exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_div)
  have him_gt : -Real.pi < (Complex.log (-z) + Complex.log (-(z - 1) / (-z))).im := by
    rw [Complex.add_im]; rw [abs_lt] at harg_lt1 harg_lt2; linarith
  have him_le : (Complex.log (-z) + Complex.log (-(z - 1) / (-z))).im ≤ Real.pi := by
    rw [Complex.add_im]; rw [abs_lt] at harg_lt1 harg_lt2; linarith
  have hmul : -(z - 1) = (-z) * (-(z - 1) / (-z)) := by
    have hn : -z ≠ 0 := neg_ne_zero.mpr hz0
    field_simp [hn]
  have hexp : Complex.exp (Complex.log (-z) + Complex.log (-(z - 1) / (-z))) = -(z - 1) := by
    rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr hz0),
      Complex.exp_log (div_ne_zero (neg_ne_zero.mpr hz1) (neg_ne_zero.mpr hz0)), ← hmul]
  have hadd := Complex.log_exp him_gt him_le
  rw [hexp] at hadd
  rw [hadd, add_sub_cancel_left]

theorem norm_sub_nat_ge_geom {z : ℂ} (hz : z.re < 0) (k : ℕ) (hk : 1 ≤ k) {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    ‖z‖ ^ p * (k : ℝ) ^ q ≤ ‖z - k‖ := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hsq : ‖z‖ ^ 2 + (k : ℝ) ^ 2 ≤ ‖z - k‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.natCast_re,
      Complex.natCast_im, sub_zero]
    have hcross : 0 ≤ -2 * z.re * k := by nlinarith [hz, hk_pos]
    nlinarith
  have hz_le : ‖z‖ ≤ ‖z - k‖ := by
    nlinarith [norm_nonneg z, norm_nonneg (z - k), sq_nonneg (k : ℝ)]
  have hk_le : (k : ℝ) ≤ ‖z - k‖ := by
    nlinarith [norm_nonneg z, norm_nonneg (z - k), sq_nonneg ‖z‖]
  have hzk_pos : 0 < ‖z - k‖ := lt_of_lt_of_le hk_pos hk_le
  calc ‖z‖ ^ p * (k : ℝ) ^ q
      ≤ ‖z - k‖ ^ p * ‖z - k‖ ^ q :=
        mul_le_mul (Real.rpow_le_rpow (norm_nonneg z) hz_le hp)
          (Real.rpow_le_rpow hk_pos.le hk_le hq) (by positivity) (by positivity)
    _ = ‖z - k‖ ^ (p + q) := (Real.rpow_add hzk_pos p q).symm
    _ = ‖z - k‖ := by rw [hpq, Real.rpow_one]

end LeftLogAndPow

section BanachFixedPoint

/-- Banach fixed point theorem (Theorem 3.1): a contracting self-map on a complete nonempty
metric space has a unique fixed point. -/
theorem th3_1 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {K : NNReal} {T : X → X} (hT : ContractingWith K T) :
    ∃! x : X, T x = x :=
  ⟨ContractingWith.fixedPoint T hT, ContractingWith.fixedPoint_isFixedPt hT,
    fun _ hy ↦ ContractingWith.fixedPoint_unique hT hy⟩

/-- Extension by zero outside a subset `U ⊆ ℂ` of a bounded continuous function `U →ᵇ ℂ`. -/
noncomputable def extendZero (U : Set ℂ) (f : U →ᵇ ℂ) : ℂ → ℂ := by
  classical
  exact fun z ↦ if hz : z ∈ U then f ⟨z, hz⟩ else 0

theorem extendZero_apply {U : Set ℂ} {f : U →ᵇ ℂ} {z : ℂ} (hz : z ∈ U) :
    extendZero U f z = f ⟨z, hz⟩ := by
  classical
  change (if h : z ∈ U then f ⟨z, h⟩ else 0) = f ⟨z, hz⟩
  simp [hz]

theorem extendZero_apply_subtype {U : Set ℂ} (f : U →ᵇ ℂ) (z : U) :
    extendZero U f z.1 = f z :=
  extendZero_apply z.2

theorem isClosed_analyticOnNhd_extendZero {U : Set ℂ} (hU : IsOpen U) :
    IsClosed {f : U →ᵇ ℂ | AnalyticOnNhd ℂ (extendZero U f) U} := by
  rw [← isSeqClosed_iff_isClosed]
  intro F f hF hlim
  change AnalyticOnNhd ℂ (extendZero U f) U
  have hUnif : TendstoUniformlyOn (fun n ↦ extendZero U (F n)) (extendZero U f) atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn z hz ↦ ?_⟩
    rw [extendZero_apply hz, extendZero_apply hz, dist_comm]
    exact lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist (⟨z, hz⟩ : U)) (hN n hn)
  have hDiff : ∀ n, DifferentiableOn ℂ (extendZero U (F n)) U := fun n ↦
    (hF n).differentiableOn
  exact (TendstoUniformlyOn.differentiableOn hUnif (Filter.Eventually.of_forall hDiff)
    hU).analyticOnNhd hU

theorem isClosed_forall_norm_sub_le {U : Set ℂ} (c : U → ℂ) (R : U → ℝ) :
    IsClosed {f : U →ᵇ ℂ | ∀ z : U, ‖f z - c z‖ ≤ R z} := by
  have heq : {f : U →ᵇ ℂ | ∀ z : U, ‖f z - c z‖ ≤ R z} =
      ⋂ z : U, {f : U →ᵇ ℂ | ‖f z - c z‖ ≤ R z} := by
    ext f; simp
  rw [heq]
  refine isClosed_iInter fun z ↦ ?_
  have hcont : Continuous (fun f : U →ᵇ ℂ ↦ ‖f z - c z‖) := by
    rw [Metric.continuous_iff]
    intro f ε hε
    refine ⟨ε, hε, fun g hfg ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : |‖g z - c z‖ - ‖f z - c z‖| ≤ ‖(g z - c z) - (f z - c z)‖ :=
      abs_norm_sub_norm_le _ _
    have h2 : (g z - c z) - (f z - c z) = g z - f z := by ring
    rw [h2] at h1
    have h3 : ‖g z - f z‖ ≤ dist g f := by
      simpa [dist_eq_norm] using (BoundedContinuousFunction.dist_coe_le_dist z :
        dist (g z) (f z) ≤ dist g f)
    exact lt_of_le_of_lt (h1.trans h3) hfg
  exact isClosed_le hcont continuous_const

theorem isClosed_analytic_weighted_ball {U : Set ℂ} (hU : IsOpen U) (c : U → ℂ) (R : U → ℝ) :
    IsClosed {f : U →ᵇ ℂ |
      AnalyticOnNhd ℂ (extendZero U f) U ∧ ∀ z : U, ‖f z - c z‖ ≤ R z} :=
  (isClosed_analyticOnNhd_extendZero hU).inter (isClosed_forall_norm_sub_le c R)

theorem isComplete_analytic_weighted_ball {U : Set ℂ} (hU : IsOpen U) (c : U → ℂ) (R : U → ℝ) :
    IsComplete {f : U →ᵇ ℂ |
      AnalyticOnNhd ℂ (extendZero U f) U ∧ ∀ z : U, ‖f z - c z‖ ≤ R z} :=
  (isClosed_analytic_weighted_ball hU c R).isComplete

end BanachFixedPoint

section MeromorphicIdentityAndContinuation

/-- Two global meromorphic functions on `ℂ` that agree on a nonempty open set `U ⊆ ℂ` are equal
everywhere on `ℂ`. -/
theorem meromorphicFunction_eq_of_eqOn_open {f g : TauCeti.RiemannSurface.MeromorphicFunction ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) (hfg : Set.EqOn f g U) : f = g := by
  by_contra hne_fg
  obtain ⟨z₀, hz₀⟩ := hne
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne_fg
  have hfin_ne := (f - g).eventually_finitePart_ne_zero hsub_ne z₀
  have hf_ne_inf := f.eventually_ne_infty z₀
  have hg_ne_inf := g.eventually_ne_infty z₀
  have hevU : ∀ᶠ z in 𝓝[≠] z₀, z ∈ U := nhdsWithin_le_nhds (hU.mem_nhds hz₀)
  obtain ⟨z, hz_ne, hz_fin, hz_gi, hzU⟩ :=
    (hfin_ne.and (hf_ne_inf.and (hg_ne_inf.and hevU))).exists
  have hfz : f z = g z := hfg hzU
  have hfp : f.finitePart z = g.finitePart z := by
    simp [TauCeti.RiemannSurface.MeromorphicFunction.finitePart_def, hfz]
  have hf_fp : (f - g) z = ((0 : ℂ) : OnePoint ℂ) := by
    rw [TauCeti.RiemannSurface.MeromorphicFunction.sub_apply hz_fin hz_gi, hfp, sub_self]
  have hfp0 : (f - g).finitePart z = 0 :=
    TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe hf_fp
  exact hz_ne hfp0

/-- Two global meromorphic functions on `ℂ` that take equal finite values on a nonempty open set
`U ⊆ ℂ` are equal everywhere. -/
theorem meromorphicFunction_eq_of_eqOn_coe {f g : TauCeti.RiemannSurface.MeromorphicFunction ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    {φ : ℂ → ℂ} (hf : ∀ z ∈ U, f z = (φ z : OnePoint ℂ))
    (hg : ∀ z ∈ U, g z = (φ z : OnePoint ℂ)) : f = g :=
  meromorphicFunction_eq_of_eqOn_open hU hne fun z hz ↦ (hf z hz).trans (hg z hz).symm

/-- Extend a holomorphic solution `y₀` of the autonomous rational difference equation
`y₀ (z + 1) = ratFuncEquiv R (y₀ z)` on a left half-plane `negHalfPlane ρ` to a global
meromorphic function `y : TauCeti.RiemannSurface.MeromorphicFunction ℂ` satisfying
`∀ z : ℂ, y (z + 1) = TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (y z)` and
agreeing with `(y₀ z : OnePoint ℂ)` on `negHalfPlane ρ`. -/
theorem exists_meromorphicFunction_autonomous_of_halfPlane (R : RatFunc ℂ) (ρ : ℝ)
    {y₀ : ℂ → ℂ} (hy₀_an : AnalyticOnNhd ℂ y₀ (negHalfPlane ρ))
    (hy₀_eq : ∀ z ∈ negHalfPlane ρ,
      (y₀ (z + 1) : OnePoint ℂ) =
        TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (y₀ z : OnePoint ℂ)) :
    ∃ y : TauCeti.RiemannSurface.MeromorphicFunction ℂ,
      (∀ z ∈ negHalfPlane ρ, y z = (y₀ z : OnePoint ℂ)) ∧
      (∀ z : ℂ,
        y (z + 1) = TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R (y z)) := by
  set f := ⇑(TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R)
  have hf_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f :=
    (TauCeti.RiemannSurface.MeromorphicFunction.ratFuncEquiv R).mdifferentiable
  let step : ℕ → ℂ → OnePoint ℂ := Nat.rec (fun z ↦ (y₀ z : OnePoint ℂ)) fun _ prev z ↦
    f (prev (z - 1))
  have hstep_mdiff : ∀ n : ℕ, ∀ z ∈ negHalfPlane (ρ - n),
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (step n) z := by
    intro n
    induction n with
    | zero =>
      intro z hz
      have hz0 : z ∈ negHalfPlane ρ := by simpa using hz
      exact (OnePoint.mdifferentiableAt_coe_comp_iff).mpr
        (hy₀_an z hz0).differentiableAt.mdifferentiableAt
    | succ n ih =>
      intro z hz
      have hzm1 : z - 1 ∈ negHalfPlane (ρ - n) := by
        rw [mem_negHalfPlane_iff] at hz ⊢
        simp only [Complex.sub_re, Complex.one_re, Nat.cast_succ] at hz ⊢
        linarith
      have hprev : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (step n) (z - 1) := ih (z - 1) hzm1
      have htr : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ w - 1) z :=
        (mdifferentiableAt_id.sub mdifferentiableAt_const).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      exact (hf_mdiff _).comp z (hprev.comp z htr)
  have hstep_agree : ∀ n : ℕ, ∀ z ∈ negHalfPlane (ρ - n), step (n + 1) z = step n z := by
    intro n
    induction n with
    | zero =>
      intro z hz
      have hz0 : z ∈ negHalfPlane ρ := by simpa using hz
      have hzm1 : z - 1 ∈ negHalfPlane ρ := by simpa using sub_nat_mem_negHalfPlane hz0 1
      change f (y₀ (z - 1) : OnePoint ℂ) = (y₀ z : OnePoint ℂ)
      have heq := hy₀_eq (z - 1) hzm1
      simpa [sub_add_cancel] using heq.symm
    | succ n ih =>
      intro z hz
      have hzm1 : z - 1 ∈ negHalfPlane (ρ - n) := by
        rw [mem_negHalfPlane_iff] at hz ⊢
        simp only [Complex.sub_re, Complex.one_re, Nat.cast_succ] at hz ⊢
        linarith
      change f (step (n + 1) (z - 1)) = f (step n (z - 1))
      rw [ih (z - 1) hzm1]
  have hstep_mono : ∀ {m n : ℕ}, m ≤ n → ∀ z ∈ negHalfPlane (ρ - m), step n z = step m z := by
    intro m n hmn
    induction hmn with
    | refl => intro _ _; rfl
    | @step k hmk ih =>
      intro z hz
      have hzk : z ∈ negHalfPlane (ρ - k) :=
        negHalfPlane_mono (by have : (m : ℝ) ≤ k := Nat.cast_le.mpr hmk; linarith) hz
      rw [hstep_agree k z hzk, ih z hz]
  let idx (z : ℂ) : ℕ := Nat.floor (max 0 (z.re + ρ)) + 1
  have hmem_idx : ∀ z : ℂ, z ∈ negHalfPlane (ρ - idx z) := by
    intro z
    rw [mem_negHalfPlane_iff]
    have hlt : z.re + ρ < (idx z : ℝ) := by
      have h1 : max 0 (z.re + ρ) < (Nat.floor (max 0 (z.re + ρ)) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h2 : (idx z : ℝ) = (Nat.floor (max 0 (z.re + ρ)) : ℝ) + 1 := by
        simp [idx, Nat.cast_add, Nat.cast_one]
      linarith [le_max_right 0 (z.re + ρ)]
    linarith
  let yFun : ℂ → OnePoint ℂ := fun z ↦ step (idx z) z
  have hyFun_eq_step : ∀ {M : ℕ} {z : ℂ}, z ∈ negHalfPlane (ρ - M) → idx z ≤ M →
      yFun z = step M z := by
    intro M z _ hM
    exact (hstep_mono hM z (hmem_idx z)).symm
  have hyFun_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) yFun := by
    intro z₀
    let M : ℕ := Nat.floor (max 0 (z₀.re + ρ + 1)) + 1
    have hball : ∀ z ∈ Metric.ball z₀ 1, z ∈ negHalfPlane (ρ - M) ∧ idx z ≤ M := by
      intro z hz
      have hre : z.re < z₀.re + 1 := by
        have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := Complex.abs_re_le_norm (z - z₀)
        have h2 : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        linarith [(abs_lt.mp (h1.trans_lt h2)).2]
      have hle_max : max 0 (z.re + ρ) ≤ max 0 (z₀.re + ρ + 1) :=
        max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
      have hidx_le : idx z ≤ M :=
        Nat.add_le_add_right (Nat.floor_mono hle_max) 1
      have hzm : z ∈ negHalfPlane (ρ - M) := by
        rw [mem_negHalfPlane_iff]
        have h1 : max 0 (z₀.re + ρ + 1) < (M : ℝ) := by
          have : (M : ℝ) = (Nat.floor (max 0 (z₀.re + ρ + 1)) : ℝ) + 1 := by
            simp [M, Nat.cast_add, Nat.cast_one]
          linarith [Nat.lt_floor_add_one (max 0 (z₀.re + ρ + 1))]
        linarith [le_max_right 0 (z₀.re + ρ + 1)]
      exact ⟨hzm, hidx_le⟩
    have hz₀M : z₀ ∈ negHalfPlane (ρ - M) := (hball z₀ (Metric.mem_ball_self zero_lt_one)).1
    have hev : yFun =ᶠ[𝓝 z₀] step M := by
      filter_upwards [Metric.ball_mem_nhds z₀ zero_lt_one] with z hz
      exact hyFun_eq_step (hball z hz).1 (hball z hz).2
    exact (hstep_mdiff M z₀ hz₀M).congr_of_eventuallyEq hev
  have hyFun_on_halfPlane : ∀ z ∈ negHalfPlane ρ, yFun z = (y₀ z : OnePoint ℂ) := by
    intro z hz
    change step (idx z) z = step 0 z
    exact hstep_mono (Nat.zero_le (idx z)) z (by simpa using hz)
  have hne_inf : yFun ≠ fun _ ↦ ∞ := by
    obtain ⟨z₀, hz₀⟩ := nonempty_negHalfPlane ρ
    intro h
    have h1 := congrFun h z₀
    rw [hyFun_on_halfPlane z₀ hz₀] at h1
    exact OnePoint.coe_ne_infty (y₀ z₀) h1
  let y : TauCeti.RiemannSurface.MeromorphicFunction ℂ := ⟨yFun, hyFun_mdiff, hne_inf⟩
  refine ⟨y, hyFun_on_halfPlane, ?_⟩
  let gFun : ℂ → OnePoint ℂ := f ∘ yFun
  have hg_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) gFun := hf_mdiff.comp hyFun_mdiff
  have hg_ne_inf : gFun ≠ fun _ ↦ ∞ := by
    obtain ⟨z₀, hz₀⟩ := nonempty_negHalfPlane ρ
    intro h
    have h1 := congrFun h z₀
    change f (yFun z₀) = ∞ at h1
    rw [hyFun_on_halfPlane z₀ hz₀, ← hy₀_eq z₀ hz₀] at h1
    exact OnePoint.coe_ne_infty _ h1
  let g : TauCeti.RiemannSurface.MeromorphicFunction ℂ := ⟨gFun, hg_mdiff, hg_ne_inf⟩
  have heq : TauCeti.RiemannSurface.MeromorphicFunction.shiftAlgEquiv 1 y = g := by
    refine meromorphicFunction_eq_of_eqOn_open (isOpen_negHalfPlane ρ) (nonempty_negHalfPlane ρ) ?_
    intro z hz
    rw [TauCeti.RiemannSurface.MeromorphicFunction.shiftAlgEquiv_apply_apply]
    change yFun (z + 1) = f (yFun z)
    have hz1 : z + 1 ∈ negHalfPlane (ρ - 1) := by
      rw [mem_negHalfPlane_iff] at hz ⊢
      simp only [Complex.add_re, Complex.one_re]
      linarith
    change step (idx (z + 1)) (z + 1) = f (step (idx z) z)
    have h1 : step (idx (z + 1)) (z + 1) = step 1 (z + 1) :=
      hstep_mono (Nat.succ_le_succ (Nat.zero_le _)) (z + 1) (by simpa using hz1)
    have h2 : step 1 (z + 1) = f (y₀ z : OnePoint ℂ) := by
      change f (y₀ (z + 1 - 1) : OnePoint ℂ) = f (y₀ z : OnePoint ℂ)
      rw [add_sub_cancel_right]
    have h3 : step (idx z) z = (y₀ z : OnePoint ℂ) := hyFun_on_halfPlane z hz
    rw [h1, h2, h3]
  intro z
  have hz := DFunLike.congr_fun heq z
  rwa [TauCeti.RiemannSurface.MeromorphicFunction.shiftAlgEquiv_apply_apply] at hz

/-- Helper for rational step evaluation in non-autonomous equations. -/
noncomputable def nonAutoStep (lam : ℂ) (p q : ℕ)
    (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ) (z : ℂ) (u : ℂ) : ℂ :=
  (lam * u + ∑ j ∈ Finset.Icc 2 p, (a j).finitePart z * u ^ j) /
    (1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * u ^ k)

/-- Build a global meromorphic solution of the non-autonomous difference equation `(2.1)` from a
compatible family of analytic strip solutions `yStrip σ` on `negStrip (ρ σ) σ` for `σ > 0`. -/
theorem exists_meromorphicFunction_nonautonomous_of_strips (lam : ℂ) (p q : ℕ)
    (a b : ℕ → TauCeti.RiemannSurface.MeromorphicFunction ℂ)
    (ρ : ℝ → ℝ) (yStrip : ℝ → ℂ → ℂ)
    (hy_an : ∀ σ > 0, AnalyticOnNhd ℂ (yStrip σ) (negStrip (ρ σ) σ))
    (hy_eq : ∀ σ > 0, ∀ z ∈ negStrip (ρ σ) σ,
      yStrip σ (z + 1) = nonAutoStep lam p q a b z (yStrip σ z))
    (hy_compat : ∀ σ₁ σ₂ : ℝ, 0 < σ₁ → σ₁ ≤ σ₂ →
      ∃ ρ₀ ≥ max (ρ σ₁) (ρ σ₂),
        ∀ z ∈ negStrip ρ₀ σ₁, yStrip σ₁ z = yStrip σ₂ z)
    (hy_ab_fin : ∀ σ > 0, ∀ z ∈ negStrip (ρ σ) σ,
      (∀ j ∈ Finset.Icc 2 p, a j z ≠ ∞) ∧ (∀ k ∈ Finset.Icc 1 q, b k z ≠ ∞))
    (hy_den_ne : ∀ σ > 0, ∀ z ∈ negStrip (ρ σ) σ,
      1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * yStrip σ z ^ k ≠ 0) :
    ∃ y : TauCeti.RiemannSurface.MeromorphicFunction ℂ,
      (1 + ∑ k ∈ Finset.Icc 1 q,
        b k * y ^ k : TauCeti.RiemannSurface.MeromorphicFunction ℂ) ≠ 0 ∧
      TauCeti.RiemannSurface.MeromorphicFunction.shiftAlgEquiv 1 y =
        (algebraMap ℂ (TauCeti.RiemannSurface.MeromorphicFunction ℂ) lam * y +
          ∑ j ∈ Finset.Icc 2 p, a j * y ^ j) /
        (1 + ∑ k ∈ Finset.Icc 1 q, b k * y ^ k) ∧
      ∀ σ > 0, ∃ ρ' ≥ ρ σ, ∀ z ∈ negStrip ρ' σ,
        y z = (yStrip σ z : OnePoint ℂ) := by
  have stripMero : ∀ σ > 0, ∃ Y : ℂ → ℂ,
      (∀ z ∈ horizStrip σ, MeromorphicAt Y z) ∧
      (∀ z ∈ negStrip (ρ σ) σ, Y z = yStrip σ z) ∧
      (∀ z ∈ horizStrip σ,
        Y =ᶠ[𝓝[≠] z] fun w ↦ nonAutoStep lam p q a b (w - 1) (Y (w - 1))) := by
    intro σ hσ
    let step : ℕ → ℂ → ℂ :=
      Nat.rec (yStrip σ) fun _ prev z ↦ nonAutoStep lam p q a b (z - 1) (prev (z - 1))
    have hstep_mero : ∀ n : ℕ, ∀ z ∈ negStrip (ρ σ - n) σ, MeromorphicAt (step n) z := by
      intro n
      induction n with
      | zero =>
        intro z hz
        exact ((hy_an σ hσ) z (by simpa using hz)).meromorphicAt
      | succ n ih =>
        intro z hz
        have hzm1 : z - 1 ∈ negStrip (ρ σ - n) σ := by
          rw [mem_negStrip_iff] at hz ⊢
          simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
            Nat.cast_succ] at hz ⊢
          exact ⟨by linarith [hz.1], hz.2⟩
        have htr : AnalyticAt ℂ (fun w : ℂ ↦ w - 1) z := analyticAt_id.sub analyticAt_const
        have hprev : MeromorphicAt (fun w ↦ step n (w - 1)) z :=
          (ih (z - 1) hzm1).comp_analyticAt (g := fun w : ℂ ↦ w - 1) htr
        have ha : ∀ j : ℕ, MeromorphicAt (fun w ↦ (a j).finitePart (w - 1)) z := fun j ↦ by
          have haj : MeromorphicAt (a j).finitePart (z - 1) := by
            simpa using (TauCeti.RiemannSurface.meromorphicAt_def _ _).mp
              ((a j).meromorphicAt_finitePart (z - 1))
          exact haj.comp_analyticAt (g := fun w : ℂ ↦ w - 1) htr
        have hb : ∀ k : ℕ, MeromorphicAt (fun w ↦ (b k).finitePart (w - 1)) z := fun k ↦ by
          have hbk : MeromorphicAt (b k).finitePart (z - 1) := by
            simpa using (TauCeti.RiemannSurface.meromorphicAt_def _ _).mp
              ((b k).meromorphicAt_finitePart (z - 1))
          exact hbk.comp_analyticAt (g := fun w : ℂ ↦ w - 1) htr
        have hnum : MeromorphicAt (fun w ↦
            lam * step n (w - 1) + ∑ j ∈ Finset.Icc 2 p,
              (a j).finitePart (w - 1) * step n (w - 1) ^ j) z :=
          ((MeromorphicAt.const lam z).mul hprev).add
            (MeromorphicAt.fun_sum fun j _ ↦ (ha j).mul (hprev.pow j))
        have hden : MeromorphicAt (fun w ↦
            1 + ∑ k ∈ Finset.Icc 1 q,
              (b k).finitePart (w - 1) * step n (w - 1) ^ k) z :=
          (MeromorphicAt.const 1 z).add
            (MeromorphicAt.fun_sum fun k _ ↦ (hb k).mul (hprev.pow k))
        exact hnum.div hden
    have hstep_agree : ∀ n : ℕ, ∀ z ∈ negStrip (ρ σ - n) σ,
        step (n + 1) =ᶠ[𝓝[≠] z] step n := by
      intro n
      induction n with
      | zero =>
        intro z hz
        have hz0 : z ∈ negStrip (ρ σ) σ := by simpa using hz
        filter_upwards [nhdsWithin_le_nhds ((isOpen_negStrip (ρ σ) σ).mem_nhds hz0)] with w hw
        have hwm1 : w - 1 ∈ negStrip (ρ σ) σ := by simpa using sub_nat_mem_negStrip hw 1
        have heq := hy_eq σ hσ (w - 1) hwm1
        simpa [step, sub_add_cancel] using heq.symm
      | succ n ih =>
        intro z hz
        have hzm1 : z - 1 ∈ negStrip (ρ σ - n) σ := by
          rw [mem_negStrip_iff] at hz ⊢
          simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
            Nat.cast_succ] at hz ⊢
          exact ⟨by linarith [hz.1], hz.2⟩
        have hprev := ih (z - 1) hzm1
        have ht : Tendsto (fun w : ℂ ↦ w - 1) (𝓝[≠] z) (𝓝[≠] (z - 1)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · exact ((continuous_id.sub continuous_const).continuousAt.tendsto).mono_left
              nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with w hw
            exact fun h ↦ hw (Set.mem_singleton_iff.mpr
              (by linear_combination Set.mem_singleton_iff.mp h))
        filter_upwards [ht.eventually hprev] with w hw
        change nonAutoStep lam p q a b (w - 1) (step (n + 1) (w - 1)) =
          nonAutoStep lam p q a b (w - 1) (step n (w - 1))
        rw [hw]
    have hstep_mono : ∀ {m n : ℕ}, m ≤ n → ∀ z ∈ negStrip (ρ σ - m) σ,
        step n =ᶠ[𝓝[≠] z] step m := by
      intro m n hmn
      induction hmn with
      | refl => intro _ _; exact EventuallyEq.rfl
      | @step k hmk ih =>
        intro z hz
        have hzk : z ∈ negStrip (ρ σ - k) σ :=
          negStrip_mono (by have : (m : ℝ) ≤ k := Nat.cast_le.mpr hmk; linarith) le_rfl hz
        exact (hstep_agree k z hzk).trans (ih z hz)
    let idx (z : ℂ) : ℕ := Nat.floor (max 0 (z.re + ρ σ)) + 2
    let Y : ℂ → ℂ := fun z ↦ step (idx z) z
    have hY_eq : ∀ z₀ ∈ horizStrip σ,
        ∃ M : ℕ, z₀ ∈ negStrip (ρ σ - M) σ ∧ Y =ᶠ[𝓝[≠] z₀] step M := by
      intro z₀ hz₀
      let M : ℕ := Nat.floor (max 0 (z₀.re + ρ σ + 1)) + 2
      have hz₀M : z₀ ∈ negStrip (ρ σ - M) σ := by
        rw [mem_negStrip_iff]
        refine ⟨?_, hz₀⟩
        have h1 : max 0 (z₀.re + ρ σ + 1) < (Nat.floor (max 0 (z₀.re + ρ σ + 1)) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h2 : (M : ℝ) = (Nat.floor (max 0 (z₀.re + ρ σ + 1)) : ℝ) + 2 := by
          simp [M, Nat.cast_add, Nat.cast_ofNat]
        linarith [le_max_right 0 (z₀.re + ρ σ + 1)]
      let S_n : Finset ℕ := by
        classical
        exact (Finset.range (M + 1)).filter fun n ↦ z₀.re < -(ρ σ - (n : ℝ))
      have hfin_ev : ∀ᶠ z in 𝓝[≠] z₀, ∀ n ∈ S_n, step n z = step M z := by
        have h_all : ∀ n ∈ S_n, ∀ᶠ z in 𝓝[≠] z₀, step n z = step M z := by
          intro n hn
          have hn_mem := Finset.mem_filter.mp hn
          have hnm : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn_mem.1)
          have hz₀n : z₀ ∈ negStrip (ρ σ - n) σ := ⟨hn_mem.2, hz₀⟩
          exact (hstep_mono hnm z₀ hz₀n).symm
        exact (Filter.eventually_all_finset S_n).mpr h_all
      have hball : ∀ᶠ z in 𝓝[≠] z₀, idx z ∈ S_n := by
        filter_upwards
          [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 2))]
          with z hz
        have hnorm : ‖z - z₀‖ < 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        have hre_abs : |z.re - z₀.re| < 1 / 2 := (Complex.abs_re_le_norm (z - z₀)).trans_lt hnorm
        have hre_lt : z.re < z₀.re + 1 := by linarith [(abs_lt.mp hre_abs).2]
        have hre_gt : z₀.re - 1 / 2 < z.re := by linarith [(abs_lt.mp hre_abs).1]
        have hle_max : max 0 (z.re + ρ σ) ≤ max 0 (z₀.re + ρ σ + 1) :=
          max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))
        have hidx_le : idx z ≤ M := Nat.add_le_add_right (Nat.floor_mono hle_max) 2
        have hfl : max 0 (z.re + ρ σ) < (Nat.floor (max 0 (z.re + ρ σ)) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hcast : (idx z : ℝ) = (Nat.floor (max 0 (z.re + ρ σ)) : ℝ) + 2 := by
          simp [idx, Nat.cast_add, Nat.cast_ofNat]
        have hlt_n : z₀.re < -(ρ σ - (idx z : ℝ)) := by
          linarith [le_max_right 0 (z.re + ρ σ)]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hidx_le), hlt_n⟩
      refine ⟨M, hz₀M, ?_⟩
      filter_upwards [hfin_ev, hball] with z hze hzb
      exact hze (idx z) hzb
    refine ⟨Y, ?_, ?_, ?_⟩
    · intro z₀ hz₀
      obtain ⟨M, hz₀M, hYM⟩ := hY_eq z₀ hz₀
      exact (hstep_mero M z₀ hz₀M).congr hYM.symm
    · intro z₀ hz₀
      have hidx : idx z₀ = 2 := by
        have hneg : z₀.re + ρ σ < 0 := by rw [mem_negStrip_iff] at hz₀; linarith [hz₀.1]
        simp [idx, max_eq_left hneg.le]
      have hzm1 : z₀ - 1 ∈ negStrip (ρ σ) σ := by simpa using sub_nat_mem_negStrip hz₀ 1
      have hzm2 : z₀ - 2 ∈ negStrip (ρ σ) σ := by
        have h := sub_nat_mem_negStrip hz₀ 2
        simpa using h
      dsimp [Y]
      rw [hidx]
      change nonAutoStep lam p q a b (z₀ - 1)
        (nonAutoStep lam p q a b (z₀ - 1 - 1) (yStrip σ (z₀ - 1 - 1))) = yStrip σ z₀
      have h21 : z₀ - 1 - 1 = z₀ - 2 := by ring
      have hstep1 : nonAutoStep lam p q a b (z₀ - 2) (yStrip σ (z₀ - 2)) = yStrip σ (z₀ - 1) := by
        simpa [show z₀ - 2 + 1 = z₀ - 1 by ring] using (hy_eq σ hσ (z₀ - 2) hzm2).symm
      rw [h21, hstep1]
      exact (hy_eq σ hσ (z₀ - 1) hzm1).symm.trans (by rw [sub_add_cancel])
    · intro z₀ hz₀
      obtain ⟨M, hz₀M, hYM⟩ := hY_eq z₀ hz₀
      have hz₀m1 : z₀ - 1 ∈ horizStrip σ := by
        rw [mem_horizStrip_iff] at hz₀ ⊢; simpa using hz₀
      obtain ⟨N, hz₀N, hYN⟩ := hY_eq (z₀ - 1) hz₀m1
      let K := max M (N + 1)
      have hK_eq_M : step K =ᶠ[𝓝[≠] z₀] step M :=
        hstep_mono (le_max_left M (N + 1)) z₀ hz₀M
      have hKm1_eq_N : step (K - 1) =ᶠ[𝓝[≠] (z₀ - 1)] step N :=
        hstep_mono (by omega) (z₀ - 1) hz₀N
      have hstepK : step K = fun w ↦ nonAutoStep lam p q a b (w - 1) (step (K - 1) (w - 1)) := by
        rw [show K = (K - 1) + 1 by omega]; rfl
      have ht : Tendsto (fun w : ℂ ↦ w - 1) (𝓝[≠] z₀) (𝓝[≠] (z₀ - 1)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · exact ((continuous_id.sub continuous_const).continuousAt.tendsto).mono_left
            nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw
          exact fun h ↦ hw (Set.mem_singleton_iff.mpr
            (by linear_combination Set.mem_singleton_iff.mp h))
      filter_upwards [hYM, hK_eq_M, ht.eventually hYN, ht.eventually hKm1_eq_N] with
        w hw1 hw2 hw3 hw4
      rw [hw1, ← hw2, hstepK]
      dsimp
      rw [hw4, ← hw3]
  choose Y_fn hY_mero hY_init _hY_step using stripMero
  have hY_compat : ∀ {m n : ℕ}, 1 ≤ m → m ≤ n → ∀ {hm : (0 : ℝ) < m} {hn : (0 : ℝ) < n},
      ∀ z ∈ horizStrip (m : ℝ),
      Y_fn (m : ℝ) hm =ᶠ[𝓝[≠] z] Y_fn (n : ℝ) hn := by
    intro m n hm hmn hm_pos hn_pos
    have hmn_real : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    obtain ⟨ρ₀, hρ₀_max, hρ₀_eq⟩ := hy_compat (m : ℝ) (n : ℝ) hm_pos hmn_real
    set S : Set ℂ := horizStrip (m : ℝ)
    have hS_conn : IsPreconnected S := isPreconnected_horizStrip _
    have hYm : MeromorphicOn (Y_fn (m : ℝ) hm_pos) S := hY_mero (m : ℝ) hm_pos
    have hYn : MeromorphicOn (Y_fn (n : ℝ) hn_pos) S := fun z hz ↦
      hY_mero (n : ℝ) hn_pos z (mem_horizStrip_iff.mpr (lt_of_lt_of_le
        (mem_horizStrip_iff.mp hz) hmn_real))
    have hdiff_mero : MeromorphicOn (fun z ↦ Y_fn (m : ℝ) hm_pos z -
        Y_fn (n : ℝ) hn_pos z) S := hYm.sub hYn
    obtain ⟨z_base, hz_base⟩ := nonempty_negStrip (ρ := ρ₀) (σ := (m : ℝ)) hm_pos
    have hev_base : (fun z ↦ Y_fn (m : ℝ) hm_pos z -
        Y_fn (n : ℝ) hn_pos z) =ᶠ[𝓝[≠] z_base] 0 := by
      filter_upwards [nhdsWithin_le_nhds ((isOpen_negStrip ρ₀ (m : ℝ)).mem_nhds hz_base)] with z hz
      have hzm : z ∈ negStrip (ρ (m : ℝ)) (m : ℝ) :=
        negStrip_mono (le_trans (le_max_left _ _) hρ₀_max) le_rfl hz
      have hzn : z ∈ negStrip (ρ (n : ℝ)) (n : ℝ) :=
        negStrip_mono (le_trans (le_max_right _ _) hρ₀_max) hmn_real hz
      rw [hY_init (m : ℝ) hm_pos z hzm, hY_init (n : ℝ) hn_pos z hzn,
        hρ₀_eq z hz, sub_self]
      rfl
    have hord_top : meromorphicOrderAt (fun z ↦ Y_fn (m : ℝ) hm_pos z -
        Y_fn (n : ℝ) hn_pos z) z_base = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr hev_base
    have h_zero_everywhere : ∀ z ∈ S, (fun w ↦ Y_fn (m : ℝ) hm_pos w -
        Y_fn (n : ℝ) hn_pos w) =ᶠ[𝓝[≠] z] 0 := by
      intro z hz
      change ∀ᶠ w in 𝓝[≠] z, Y_fn (m : ℝ) hm_pos w - Y_fn (n : ℝ) hn_pos w = 0
      rw [← meromorphicOrderAt_eq_top_iff]
      exact hdiff_mero.meromorphicOrderAt_eq_top_of_isPreconnected hS_conn hz_base.2 hz hord_top
    intro z hz
    exact (h_zero_everywhere z hz).mono fun w hw ↦ sub_eq_zero.mp hw
  let stripIdx (z : ℂ) : ℕ := Nat.floor |z.im| + 2
  have hstrip_pos (z : ℂ) : (0 : ℝ) < stripIdx z := Nat.cast_pos.mpr (Nat.succ_pos _)
  let Yglobal : ℂ → ℂ := fun z ↦ Y_fn (stripIdx z : ℝ) (hstrip_pos z) z
  have hYglobal_eq : ∀ z₀ : ℂ, ∃ M : ℕ, ∃ (hM1 : 1 ≤ M) (hM_pos : (0 : ℝ) < M),
      z₀ ∈ horizStrip (M : ℝ) ∧ Yglobal =ᶠ[𝓝[≠] z₀] Y_fn (M : ℝ) hM_pos := by
    intro z₀
    let M : ℕ := Nat.floor (|z₀.im| + 1) + 2
    have hM1 : 1 ≤ M := by dsimp [M]; omega
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hz₀M : z₀ ∈ horizStrip (M : ℝ) := by
      rw [mem_horizStrip_iff]
      have hfl : |z₀.im| + 1 < (Nat.floor (|z₀.im| + 1) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hcast : (M : ℝ) = (Nat.floor (|z₀.im| + 1) : ℝ) + 2 := by
        simp [M, Nat.cast_add, Nat.cast_ofNat]
      linarith
    let S_idx : Finset ℕ := (Finset.range (M + 1)).filter fun n ↦ 1 ≤ n ∧ |z₀.im| < (n : ℝ)
    have hfin : ∀ᶠ z in 𝓝[≠] z₀, ∀ n ∈ S_idx, ∀ (hn : (0 : ℝ) < n),
        Y_fn (n : ℝ) hn z = Y_fn (M : ℝ) hM_pos z := by
      have h_all : ∀ n ∈ S_idx, ∀ᶠ z in 𝓝[≠] z₀, ∀ (hn : (0 : ℝ) < n),
          Y_fn (n : ℝ) hn z = Y_fn (M : ℝ) hM_pos z := fun n hn ↦ by
        have hn_mem := Finset.mem_filter.mp hn
        have hnm : n ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn_mem.1)
        have hn_pos : (0 : ℝ) < n :=
          Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn_mem.2.1)
        exact (@hY_compat n M hn_mem.2.1 hnm hn_pos hM_pos z₀
          (mem_horizStrip_iff.mpr hn_mem.2.2)).mono fun z hz _ ↦ hz
      exact (Filter.eventually_all_finset S_idx).mpr h_all
    have hball : ∀ᶠ z in 𝓝[≠] z₀, stripIdx z ∈ S_idx := by
      filter_upwards
        [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 2))]
        with z hz
      have hdist : |(|z.im| - |z₀.im|)| < 1 / 2 := by
        have h1 : |z.im - z₀.im| ≤ ‖z - z₀‖ := Complex.abs_im_le_norm (z - z₀)
        have h2 : |(|z.im| - |z₀.im|)| ≤ |z.im - z₀.im| := abs_abs_sub_abs_le_abs_sub _ _
        have h3 : ‖z - z₀‖ < 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        exact lt_of_le_of_lt (h2.trans h1) h3
      have h1_lt : |z₀.im| < (stripIdx z : ℝ) := by
        have hfl : |z.im| < (Nat.floor |z.im| : ℝ) + 1 := Nat.lt_floor_add_one _
        have hcast : (stripIdx z : ℝ) = (Nat.floor |z.im| : ℝ) + 2 := by
          simp [stripIdx, Nat.cast_add, Nat.cast_ofNat]
        linarith [(abs_lt.mp hdist).1]
      have h_le_M : stripIdx z ≤ M := by
        have hle_im : |z.im| ≤ |z₀.im| + 1 := by linarith [(abs_lt.mp hdist).2]
        exact Nat.add_le_add_right (Nat.floor_mono hle_im) 2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h_le_M), by dsimp [stripIdx]; omega, h1_lt⟩
    refine ⟨M, hM1, hM_pos, hz₀M, ?_⟩
    filter_upwards [hfin, hball] with z hzf hzb
    exact hzf (stripIdx z) hzb (hstrip_pos z)
  have hYglobal_mero : ∀ z : ℂ, TauCeti.RiemannSurface.MeromorphicAt Yglobal z := by
    intro z
    obtain ⟨M, _, hM_pos, hzM, heq⟩ := hYglobal_eq z
    exact (TauCeti.RiemannSurface.meromorphicAt_def Yglobal z).mpr
      (by simpa using (hY_mero (M : ℝ) hM_pos z hzM).congr heq.symm)
  let y := TauCeti.RiemannSurface.MeromorphicFunction.ofMeromorphic hYglobal_mero
  have hy_strip_eq : ∀ σ > 0, ∃ ρ' ≥ ρ σ, ∀ z ∈ negStrip ρ' σ,
      y z = (yStrip σ z : OnePoint ℂ) := by
    intro σ hσ
    let M : ℕ := Nat.floor σ + 2
    have hM1 : 1 ≤ M := by dsimp [M]; omega
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
    have hσM : σ ≤ (M : ℝ) := by
      have hfl : σ < (Nat.floor σ : ℝ) + 1 := Nat.lt_floor_add_one σ
      have hcast : (M : ℝ) = (Nat.floor σ : ℝ) + 2 := by
        simp [M, Nat.cast_add, Nat.cast_ofNat]
      linarith
    obtain ⟨ρ₀, hρ₀_max, hρ₀_eq⟩ := hy_compat σ (M : ℝ) hσ hσM
    refine ⟨ρ₀, le_trans (le_max_left _ _) hρ₀_max, fun z hz ↦ ?_⟩
    have hzM : z ∈ negStrip (ρ (M : ℝ)) (M : ℝ) :=
      negStrip_mono (le_trans (le_max_right _ _) hρ₀_max) hσM hz
    have hY_nhds : ∀ w ∈ negStrip (ρ (M : ℝ)) (M : ℝ),
        Y_fn (M : ℝ) hM_pos w = yStrip (M : ℝ) w :=
      hY_init (M : ℝ) hM_pos
    obtain ⟨K, hK1, hK_pos, hzK, hevK⟩ := hYglobal_eq z
    have hev_MK : Y_fn (M : ℝ) hM_pos =ᶠ[𝓝[≠] z] Y_fn (K : ℝ) hK_pos := by
      by_cases hMK : M ≤ K
      · exact hY_compat hM1 hMK z (mem_horizStrip_iff.mpr (lt_of_lt_of_le hz.2 hσM))
      · exact (hY_compat hK1 (Nat.le_of_not_le hMK) z hzK).symm
    have hYglobal_nhds : Yglobal =ᶠ[𝓝[≠] z] yStrip (M : ℝ) := by
      filter_upwards [hevK, hev_MK,
        nhdsWithin_le_nhds ((isOpen_negStrip (ρ (M : ℝ)) (M : ℝ)).mem_nhds hzM)] with w h1 h2 hw
      rw [h1, ← h2, hY_nhds w hw]
    have hcont : ContinuousAt (yStrip (M : ℝ)) z :=
      ((hy_an (M : ℝ) hM_pos) z hzM).continuousAt
    have hy_val : y z = (yStrip (M : ℝ) z : OnePoint ℂ) := by
      refine TauCeti.RiemannSurface.MeromorphicFunction.apply_eq_of_tendsto
        (φ := fun w ↦ (yStrip (M : ℝ) w : OnePoint ℂ)) ?_ ?_
      · exact (OnePoint.continuous_coe.tendsto _).comp (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      · rw [TauCeti.RiemannSurface.MeromorphicFunction.coe_ofMeromorphic]
        filter_upwards [TauCeti.RiemannSurface.eventually_sphereMap_eq (hYglobal_mero z),
          hYglobal_nhds] with w hw1 hw2
        rw [hw1, hw2]
    rw [hy_val, hρ₀_eq z hz]
  obtain ⟨ρ₁, hρ₁, hy₁⟩ := hy_strip_eq 1 zero_lt_one
  have hden_val : ∀ z ∈ negStrip ρ₁ 1,
      (1 + ∑ k ∈ Finset.Icc 1 q,
        b k * y ^ k : TauCeti.RiemannSurface.MeromorphicFunction ℂ) z =
      ((1 + ∑ k ∈ Finset.Icc 1 q, (b k).finitePart z * yStrip 1 z ^ k : ℂ) : OnePoint ℂ) := by
    intro z hz
    have hzm : z ∈ negStrip (ρ 1) 1 := negStrip_mono hρ₁ le_rfl hz
    have hbk := (hy_ab_fin 1 zero_lt_one z hzm).2
    have hyz := hy₁ z hz
    have hterm : ∀ k ∈ Finset.Icc 1 q, (b k * y ^ k) z =
        (((b k).finitePart z * yStrip 1 z ^ k : ℂ) : OnePoint ℂ) := by
      intro k hk
      rw [TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe
        (TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (hbk k hk)).symm
        (TauCeti.RiemannSurface.MeromorphicFunction.pow_apply_of_eq_coe hyz k)]
    rw [TauCeti.RiemannSurface.MeromorphicFunction.add_apply_of_eq_coe
      (congrFun TauCeti.RiemannSurface.MeromorphicFunction.coe_one z)
      (TauCeti.RiemannSurface.MeromorphicFunction.sum_apply_of_eq_coe hterm)]
  have hy_den_nonzero : (1 + ∑ k ∈ Finset.Icc 1 q,
      b k * y ^ k : TauCeti.RiemannSurface.MeromorphicFunction ℂ) ≠ 0 := by
    intro hzero
    obtain ⟨z₀, hz₀⟩ := nonempty_negStrip (ρ := ρ₁) (σ := 1) zero_lt_one
    have hzm : z₀ ∈ negStrip (ρ 1) 1 := negStrip_mono hρ₁ le_rfl hz₀
    have h1 := hden_val z₀ hz₀
    rw [hzero, TauCeti.RiemannSurface.MeromorphicFunction.coe_zero] at h1
    exact hy_den_ne 1 zero_lt_one z₀ hzm (OnePoint.coe_injective h1).symm
  refine ⟨y, hy_den_nonzero, ?_, hy_strip_eq⟩
  refine meromorphicFunction_eq_of_eqOn_open (isOpen_negStrip (ρ₁ + 1) 1)
    (nonempty_negStrip zero_lt_one) fun z hz ↦ ?_
  have hz1 : z ∈ negStrip ρ₁ 1 := negStrip_mono (by linarith) le_rfl hz
  have hzm : z ∈ negStrip (ρ 1) 1 := negStrip_mono hρ₁ le_rfl hz1
  have hz_add1 : z + 1 ∈ negStrip ρ₁ 1 := by
    rw [mem_negStrip_iff] at hz ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
    exact ⟨by linarith [hz.1], hz.2⟩
  rw [TauCeti.RiemannSurface.MeromorphicFunction.shiftAlgEquiv_apply_apply, hy₁ (z + 1) hz_add1,
    hy_eq 1 zero_lt_one z hzm]
  have haj := (hy_ab_fin 1 zero_lt_one z hzm).1
  have hyz := hy₁ z hz1
  have hnum_term : ∀ j ∈ Finset.Icc 2 p, (a j * y ^ j) z =
      (((a j).finitePart z * yStrip 1 z ^ j : ℂ) : OnePoint ℂ) := by
    intro j hj
    rw [TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe
      (TauCeti.RiemannSurface.MeromorphicFunction.coe_finitePart (haj j hj)).symm
      (TauCeti.RiemannSurface.MeromorphicFunction.pow_apply_of_eq_coe hyz j)]
  have hnum_val : (algebraMap ℂ (TauCeti.RiemannSurface.MeromorphicFunction ℂ) lam * y +
      ∑ j ∈ Finset.Icc 2 p, a j * y ^ j) z =
      ((lam * yStrip 1 z + ∑ j ∈ Finset.Icc 2 p, (a j).finitePart z * yStrip 1 z ^ j : ℂ) :
        OnePoint ℂ) := by
    rw [TauCeti.RiemannSurface.MeromorphicFunction.add_apply_of_eq_coe
      (TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe
        (congrFun (TauCeti.RiemannSurface.MeromorphicFunction.coe_algebraMap lam) z) hyz)
      (TauCeti.RiemannSurface.MeromorphicFunction.sum_apply_of_eq_coe hnum_term)]
  rw [div_eq_mul_inv, TauCeti.RiemannSurface.MeromorphicFunction.mul_apply_of_eq_coe hnum_val
    (TauCeti.RiemannSurface.MeromorphicFunction.inv_apply_of_eq_coe (hden_val z hz1)
      (hy_den_ne 1 zero_lt_one z hzm)),
    ← div_eq_mul_inv]
  rfl

end MeromorphicIdentityAndContinuation

section RationalShiftHelpers

/-- Shifted numerator polynomial for $R(\gamma + u) - \gamma$. -/
noncomputable def ratShiftPolyNum (R : RatFunc ℂ) (γ : ℂ) : Polynomial ℂ :=
  R.num.comp (Polynomial.X + Polynomial.C γ) -
    Polynomial.C γ * R.denom.comp (Polynomial.X + Polynomial.C γ)

/-- Shifted denominator polynomial for $R(\gamma + u) - \gamma$. -/
noncomputable def ratShiftPolyDen (R : RatFunc ℂ) (γ : ℂ) : Polynomial ℂ :=
  R.denom.comp (Polynomial.X + Polynomial.C γ)

theorem ratShiftPolyDen_eval_zero (R : RatFunc ℂ) {γ : ℂ} (hden : R.denom.eval γ ≠ 0) :
    (ratShiftPolyDen R γ).eval 0 ≠ 0 := by
  simpa [ratShiftPolyDen] using hden

theorem ratShiftPolyNum_eval_zero (R : RatFunc ℂ) {γ : ℂ}
    (hfix : R.eval (RingHom.id ℂ) γ = γ) (hden : R.denom.eval γ ≠ 0) :
    (ratShiftPolyNum R γ).eval 0 = 0 := by
  simp only [ratShiftPolyNum, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, zero_add, Polynomial.eval_mul]
  have hev : R.num.eval γ / R.denom.eval γ = γ := by
    simpa [RatFunc.eval, Polynomial.eval₂_id] using hfix
  rw [sub_eq_zero]
  exact (div_eq_iff hden).mp hev

theorem evalRatFunc_add_sub (R : RatFunc ℂ) (γ u : ℂ) :
    ValueDistribution.evalRatFunc R (γ + u) - γ =
      (ratShiftPolyNum R γ).eval u / (ratShiftPolyDen R γ).eval u ∨
      (ratShiftPolyDen R γ).eval u = 0 := by
  by_cases h0 : (ratShiftPolyDen R γ).eval u = 0
  · exact Or.inr h0
  · left
    have hden : R.denom.eval (γ + u) ≠ 0 := by
      simpa [ratShiftPolyDen, add_comm] using h0
    rw [ValueDistribution.evalRatFunc_def]
    simp only [ratShiftPolyNum, ratShiftPolyDen, Polynomial.eval_sub, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul]
    rw [add_comm u γ]
    field_simp [hden]

theorem analyticAt_evalRatFunc {R : RatFunc ℂ} {γ : ℂ} (hden : R.denom.eval γ ≠ 0) :
    AnalyticAt ℂ (ValueDistribution.evalRatFunc R) γ := by
  have heq : ValueDistribution.evalRatFunc R = fun z ↦ R.num.eval z / R.denom.eval z :=
    funext (ValueDistribution.evalRatFunc_def R)
  rw [heq]
  have h1 : AnalyticAt ℂ (fun z ↦ R.num.eval z) γ := R.num.differentiable.analyticAt γ
  have h2 : AnalyticAt ℂ (fun z ↦ R.denom.eval z) γ := R.denom.differentiable.analyticAt γ
  exact h1.div h2 hden

end RationalShiftHelpers

end Papers.arxiv_2502_03955
