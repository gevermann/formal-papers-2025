module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Loutchko, Keisuke Sugie, Tetsuya J
   Kobayashi, "Information geometry of perturbed gradient flow systems on hypergraphs: A
   perspective towards nonequilibrium physics", arXiv:2510.27268 (v2),
   https://arxiv.org/abs/2510.27268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Convex.FenchelMoreau

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Convex.Strong

/-!
# Dissipation Potentials and Legendre-Fenchel Duality

This module formalizes the fiberwise dissipation-potential axioms (strict convexity, 1-coercivity,
even symmetry, normalization at `0`, and $C^1$ regularity) and their complete Legendre-Fenchel
duality theory for `arXiv:2510.27268v2` under standard Lean axioms:

- `IsOneCoercive`, `IsDissipationPotential`, `legendreDual` (via `TauCeti.fenchelConjugate`),
  `fluxMap`, and `forceMap`.
- Bijectivity and mutual inversion of `fluxMap` and `forceMap` on finite-dimensional real inner
  product spaces (`forceMap_fluxMap`, `fluxMap_forceMap`, `legendreEquiv`).
- Young-Fenchel inequality `young_fenchel` and equality characterization `young_fenchel_eq_iff`.
- Preservation of all dissipation-potential axioms under Legendre conjugation
  (`legendreDual_isDissipationPotential`) and biconjugation `legendreDual_legendreDual`.
- Local uniform 1-coercivity (`exists_nhds_uniform_coercive`) and joint parametric continuity
  (`continuous_forceMap_uncurry`) of continuously varying families of dissipation potentials.

## Main declarations

- `Papers.«arxiv-2510.27268».IsOneCoercive`
- `Papers.«arxiv-2510.27268».IsDissipationPotential`
- `Papers.«arxiv-2510.27268».legendreDual`
- `Papers.«arxiv-2510.27268».fluxMap`
- `Papers.«arxiv-2510.27268».forceMap`
- `Papers.«arxiv-2510.27268».IsDissipationPotential.young_fenchel`
- `Papers.«arxiv-2510.27268».IsDissipationPotential.young_fenchel_eq_iff`
- `Papers.«arxiv-2510.27268».IsDissipationPotential.legendreDual_isDissipationPotential`
- `Papers.«arxiv-2510.27268».IsDissipationPotential.continuous_forceMap_uncurry`

## Source correspondence

- `article_0.99.tex` (`arXiv:2510.27268v2`):
  - Section 2.1 (properties (a)--(d) and Young-Fenchel relation, Eq. (2.3)).
  - Section 2.2 (hypergraph Young-Fenchel relation, Eq. (2.10)).
  - Section 3 (mutually inverse Legendre gradient maps).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_27268

open Filter InnerProductSpace Set Topology
open scoped ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real-valued potential `φ : F → ℝ` is 1-coercive (superlinear) if `φ y / ‖y‖ → +∞` as
`‖y‖ → ∞`, equivalently for every slope `c : ℝ` there exists a radius `R : ℝ` above which
`c * ‖y‖ ≤ φ y`. -/
def IsOneCoercive {F : Type*} [SeminormedAddCommGroup F] (φ : F → ℝ) : Prop :=
  ∀ c : ℝ, ∃ R : ℝ, ∀ y : F, R ≤ ‖y‖ → c * ‖y‖ ≤ φ y

theorem isOneCoercive_def {F : Type*} [SeminormedAddCommGroup F] (φ : F → ℝ) :
    IsOneCoercive φ = ∀ c : ℝ, ∃ R : ℝ, ∀ y : F, R ≤ ‖y‖ → c * ‖y‖ ≤ φ y := by
  rw [IsOneCoercive]

@[simp, grind =]
theorem isOneCoercive_iff {F : Type*} [SeminormedAddCommGroup F] {φ : F → ℝ} :
    IsOneCoercive φ ↔ ∀ c : ℝ, ∃ R : ℝ, ∀ y : F, R ≤ ‖y‖ → c * ‖y‖ ≤ φ y := by
  rw [IsOneCoercive]

/-- Fiberwise dissipation-potential axioms: strict convexity, 1-coercivity, even symmetry,
vanishing at the origin (which with strict convexity and symmetry implies global nonnegativity
with unique minimum `0`), and $C^1$ regularity. -/
structure IsDissipationPotential (φ : E → ℝ) : Prop where
  /-- Strict convexity on the whole fiber. -/
  strictConvex : StrictConvexOn ℝ Set.univ φ
  /-- Superlinear 1-coercivity at infinity. -/
  oneCoercive : IsOneCoercive φ
  /-- Even symmetry `φ (-f) = φ f`. -/
  even : ∀ f : E, φ (-f) = φ f
  /-- Normalization `φ 0 = 0` at the origin. -/
  map_zero : φ 0 = 0
  /-- Continuous differentiability ($C^1$) on the fiber. -/
  contDiff_one : ContDiff ℝ 1 φ

/-- The Legendre-Fenchel conjugate `Ψ(j) = sup_f (⟪j, f⟫ - Ψ*(f))` of a fiber potential
`φ : E → ℝ`, defined via `TauCeti.fenchelConjugate` with respect to the inner product pairing. -/
def legendreDual (φ : E → ℝ) (j : E) : ℝ :=
  (TauCeti.fenchelConjugate (innerₗ E) (fun f ↦ (φ f : EReal)) j).toReal

theorem legendreDual_def (φ : E → ℝ) (j : E) :
    legendreDual φ j =
      (TauCeti.fenchelConjugate (innerₗ E) (fun f ↦ (φ f : EReal)) j).toReal := by
  rw [legendreDual]

/-- Force-to-flux Legendre map `f ↦ ∇φ(f)` (`D_f Ψ*(x, f)`). -/
def fluxMap [CompleteSpace E] (φ : E → ℝ) (f : E) : E :=
  gradient φ f

theorem fluxMap_def [CompleteSpace E] (φ : E → ℝ) : fluxMap φ = gradient φ := by
  ext f; rw [fluxMap]

theorem fluxMap_apply [CompleteSpace E] (φ : E → ℝ) (f : E) :
    fluxMap φ f = gradient φ f := by
  rw [fluxMap]

/-- Flux-to-force Legendre map `j ↦ ∇(legendreDual φ)(j)` (`D_j Ψ(x, j)`). -/
def forceMap [CompleteSpace E] (φ : E → ℝ) (j : E) : E :=
  gradient (legendreDual φ) j

theorem forceMap_def [CompleteSpace E] (φ : E → ℝ) :
    forceMap φ = gradient (legendreDual φ) := by
  ext j; rw [forceMap]

theorem forceMap_apply [CompleteSpace E] (φ : E → ℝ) (j : E) :
    forceMap φ j = gradient (legendreDual φ) j := by
  rw [forceMap]

namespace IsDissipationPotential

/-- Every dissipation potential is differentiable everywhere. -/
theorem differentiable {φ : E → ℝ} (hφ : IsDissipationPotential φ) : Differentiable ℝ φ :=
  hφ.contDiff_one.differentiable one_ne_zero

/-- Every dissipation potential is continuous. -/
theorem continuous {φ : E → ℝ} (hφ : IsDissipationPotential φ) : Continuous φ :=
  hφ.contDiff_one.continuous

/-- `fluxMap φ` is continuous for any $C^1$ dissipation potential `φ`. -/
theorem continuous_fluxMap [CompleteSpace E] {φ : E → ℝ} (hφ : IsDissipationPotential φ) :
    Continuous (fluxMap φ) := by
  have hdf : Continuous (fderiv ℝ φ) := hφ.contDiff_one.continuous_fderiv one_ne_zero
  have hfg : fluxMap φ = fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x) := by
    ext x; rw [fluxMap_apply, gradient]
  rw [hfg]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp hdf

/-- Global nonnegativity `0 ≤ φ f` derived from strict convexity, evenness, and `φ 0 = 0`. -/
theorem nonneg {φ : E → ℝ} (hφ : IsDissipationPotential φ) (f : E) : 0 ≤ φ f := by
  have hmid : (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • (-f) = 0 := by module
  have hle := hφ.strictConvex.convexOn.2 (mem_univ f) (mem_univ (-f))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid, hφ.map_zero, hφ.even] at hle
  simp only [smul_eq_mul] at hle
  linarith

/-- The origin minimizes `φ` over the entire fiber. -/
theorem isMinOn_zero {φ : E → ℝ} (hφ : IsDissipationPotential φ) :
    IsMinOn φ Set.univ 0 := fun f _ ↦ by
  rw [hφ.map_zero]
  exact hφ.nonneg f

/-- Strict positivity `0 < φ f` away from the origin. -/
theorem pos_of_ne_zero {φ : E → ℝ} (hφ : IsDissipationPotential φ) {f : E} (hf : f ≠ 0) :
    0 < φ f := by
  have hne : f ≠ -f := fun h ↦ hf (by
    have h2 : (2 : ℝ) • f = 0 := by
      calc (2 : ℝ) • f = f + f := two_smul ℝ f
        _ = f + (-f) := by nth_rw 2 [h]
        _ = 0 := add_neg_cancel f
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero)
  have hmid : (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • (-f) = 0 := by module
  have hlt := hφ.strictConvex.2 (mem_univ f) (mem_univ (-f)) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [hmid, hφ.map_zero, hφ.even] at hlt
  simp only [smul_eq_mul] at hlt
  linarith

/-- `φ f = 0` holds if and only if `f = 0`. -/
theorem eq_zero_iff {φ : E → ℝ} (hφ : IsDissipationPotential φ) (f : E) :
    φ f = 0 ↔ f = 0 :=
  ⟨fun h0 ↦ by_contra fun hf ↦ (hφ.pos_of_ne_zero hf).ne' h0, fun h ↦ h ▸ hφ.map_zero⟩

/-- First-order convexity tangent inequality `φ f + ⟪fluxMap φ f, f' - f⟫ ≤ φ f'`. -/
theorem tangent_le [CompleteSpace E] {φ : E → ℝ} (hφ : IsDissipationPotential φ) (f f' : E) :
    φ f + ⟪fluxMap φ f, f' - f⟫_ℝ ≤ φ f' := by
  have hle := (strongConvexOn_zero.mpr hφ.strictConvex.convexOn).add_add_le_of_hasFDerivWithinAt
    (mem_univ f) (mem_univ f') (hφ.differentiable f).hasFDerivAt.hasFDerivWithinAt
  simp only [zero_div, zero_mul, add_zero] at hle
  rwa [fluxMap_apply, inner_gradient_left]

/-- Strict tangent inequality `φ f + ⟪fluxMap φ f, f' - f⟫ < φ f'` for `f ≠ f'`. -/
theorem tangent_lt [CompleteSpace E] {φ : E → ℝ} (hφ : IsDissipationPotential φ) {f f' : E}
    (hne : f ≠ f') :
    φ f + ⟪fluxMap φ f, f' - f⟫_ℝ < φ f' := by
  set m := (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • f'
  have hlt := hφ.strictConvex.2 (mem_univ f) (mem_univ f') hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have htan := hφ.tangent_le f m
  have hmf : m - f = (1 / 2 : ℝ) • (f' - f) := by simp only [m]; module
  rw [hmf, inner_smul_right] at htan
  simp only [smul_eq_mul] at hlt
  linarith

/-- Strict monotonicity of `fluxMap φ`: `0 < ⟪fluxMap φ f₁ - fluxMap φ f₂, f₁ - f₂⟫` for
`f₁ ≠ f₂`. -/
theorem inner_fluxMap_sub_pos [CompleteSpace E] {φ : E → ℝ} (hφ : IsDissipationPotential φ)
    {f₁ f₂ : E} (hne : f₁ ≠ f₂) :
    0 < ⟪fluxMap φ f₁ - fluxMap φ f₂, f₁ - f₂⟫_ℝ := by
  have h1 := hφ.tangent_lt hne
  have h2 := hφ.tangent_lt hne.symm
  have hsub : ⟪fluxMap φ f₁ - fluxMap φ f₂, f₁ - f₂⟫_ℝ =
      -⟪fluxMap φ f₁, f₂ - f₁⟫_ℝ - ⟪fluxMap φ f₂, f₁ - f₂⟫_ℝ := by
    rw [inner_sub_left, ← neg_sub f₁ f₂, inner_neg_right]
    ring
  linarith

/-- `fluxMap φ` is strictly injective on the fiber. -/
theorem fluxMap_injective [CompleteSpace E] {φ : E → ℝ} (hφ : IsDissipationPotential φ) :
    Function.Injective (fluxMap φ) := fun f₁ f₂ h ↦ by
  by_contra hne
  have hpos := hφ.inner_fluxMap_sub_pos hne
  rw [h, sub_self, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- `fluxMap φ 0 = 0` since `0` minimizes `φ`. -/
@[simp]
theorem fluxMap_zero [CompleteSpace E] {φ : E → ℝ} (hφ : IsDissipationPotential φ) :
    fluxMap φ 0 = 0 := by
  have hmin : IsLocalMin φ 0 := hφ.isMinOn_zero.isLocalMin Filter.univ_mem
  have hf0 : fderiv ℝ φ 0 = 0 := hmin.fderiv_eq_zero
  rw [fluxMap_apply, gradient, hf0, _root_.map_zero]

/-- Oddness of `fluxMap φ` from even symmetry of `φ`. -/
theorem fluxMap_neg [CompleteSpace E] {φ : E → ℝ} (hφ : IsDissipationPotential φ) (f : E) :
    fluxMap φ (-f) = -fluxMap φ f := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [fluxMap_apply, map_neg, fluxMap_apply, toDual_gradient, toDual_gradient]
  ext v
  have hcomp : HasFDerivAt (fun x ↦ φ (-x)) ((fderiv ℝ φ (-f)).comp
      (-ContinuousLinearMap.id ℝ E)) f :=
    (hφ.differentiable (-f)).hasFDerivAt.comp f (hasFDerivAt_id f).neg
  have heq : (fun x ↦ φ (-x)) = φ := funext hφ.even
  rw [heq] at hcomp
  have hf := hcomp.unique (hφ.differentiable f).hasFDerivAt
  have hv := ContinuousLinearMap.ext_iff.mp hf v
  change (fderiv ℝ φ (-f)) (-v) = (fderiv ℝ φ f) v at hv
  rw [map_neg] at hv
  change (fderiv ℝ φ (-f)) v = -(fderiv ℝ φ f) v
  linarith

/-- Attainment of the Fenchel-Legendre supremum on finite-dimensional fibers: for every `j : E`,
there exists `f : E` with `fluxMap φ f = j`. -/
theorem fluxMap_surjective [FiniteDimensional ℝ E] {φ : E → ℝ} (hφ : IsDissipationPotential φ) :
    Function.Surjective (fluxMap φ) := by
  intro j
  obtain ⟨R₀, hR₀⟩ := hφ.oneCoercive (‖j‖ + 1)
  set R := max R₀ 1
  have hR_pos : (0 : ℝ) < R := by positivity
  have hK : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : E) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  set g : E → ℝ := fun f ↦ φ f - ⟪j, f⟫_ℝ
  have hg_cont : Continuous g :=
    hφ.continuous.sub (continuous_const.inner continuous_id)
  obtain ⟨f₀, _, hf₀_min⟩ := hK.exists_isMinOn hne hg_cont.continuousOn
  have hg0 : g 0 = 0 := by simp [g, hφ.map_zero]
  have hf₀_glob : ∀ f : E, g f₀ ≤ g f := by
    intro f
    by_cases hf : f ∈ Metric.closedBall (0 : E) R
    · exact hf₀_min hf
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hf
      have hR₀_le : R₀ ≤ ‖f‖ := le_trans (le_max_left R₀ 1) hf.le
      have hcoer := hR₀ f hR₀_le
      have hcs : ⟪j, f⟫_ℝ ≤ ‖j‖ * ‖f‖ := real_inner_le_norm j f
      have h1 : (0 : ℝ) < ‖f‖ := lt_trans hR_pos hf
      have hg_pos : 0 ≤ g f := by
        simp only [g]
        linarith
      have hf₀_le0 : g f₀ ≤ 0 := by
        rw [← hg0]
        exact hf₀_min (Metric.mem_closedBall_self hR_pos.le)
      exact le_trans hf₀_le0 hg_pos
  have hloc : IsLocalMin g f₀ := IsMinOn.isLocalMin (fun f _ ↦ hf₀_glob f) Filter.univ_mem
  have hgd : HasFDerivAt g (fderiv ℝ φ f₀ - innerSL ℝ j) f₀ :=
    (hφ.differentiable f₀).hasFDerivAt.sub (innerSL ℝ j).hasFDerivAt
  have hzero : fderiv ℝ φ f₀ - innerSL ℝ j = 0 := hgd.unique (by
    rw [← hloc.fderiv_eq_zero]
    exact hgd.differentiableAt.hasFDerivAt)
  have heq : fderiv ℝ φ f₀ = innerSL ℝ j := sub_eq_zero.mp hzero
  use f₀
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [fluxMap_apply, toDual_gradient, heq]
  rfl

/-- `fluxMap φ` is a bijection on finite-dimensional fibers. -/
theorem fluxMap_bijective [FiniteDimensional ℝ E] {φ : E → ℝ} (hφ : IsDissipationPotential φ) :
    Function.Bijective (fluxMap φ) :=
  ⟨hφ.fluxMap_injective, hφ.fluxMap_surjective⟩

/-- Evaluation of `TauCeti.fenchelConjugate` at `fluxMap φ f`. -/
theorem fenchelConjugate_eq_at_fluxMap [CompleteSpace E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) (f : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun y ↦ (φ y : EReal)) (fluxMap φ f) =
      ((⟪fluxMap φ f, f⟫_ℝ - φ f : ℝ) : EReal) := by
  apply le_antisymm
  · refine TauCeti.fenchelConjugate_le (B := innerₗ E) (f := fun y ↦ (φ y : EReal))
      (y := fluxMap φ f) fun y ↦ ?_
    rw [← EReal.coe_sub]
    refine EReal.coe_le_coe_iff.mpr ?_
    have htan := hφ.tangent_le f y
    have hinner : ⟪fluxMap φ f, y - f⟫_ℝ = ⟪fluxMap φ f, y⟫_ℝ - ⟪fluxMap φ f, f⟫_ℝ :=
      inner_sub_right _ _ _
    have hbl : innerₗ E y (fluxMap φ f) = ⟪fluxMap φ f, y⟫_ℝ := by
      simp only [innerₗ_apply_apply, real_inner_comm]
    rw [hbl]
    linarith
  · have hle := TauCeti.sub_le_fenchelConjugate (B := innerₗ E)
      (fun y ↦ (φ y : EReal)) f (fluxMap φ f)
    have hbl : innerₗ E f (fluxMap φ f) = ⟪fluxMap φ f, f⟫_ℝ := by
      simp only [innerₗ_apply_apply, real_inner_comm]
    rwa [hbl, ← EReal.coe_sub] at hle

/-- Formula for `legendreDual φ` at `fluxMap φ f`:
`legendreDual φ (fluxMap φ f) = ⟪fluxMap φ f, f⟫ - φ f`. -/
theorem legendreDual_fluxMap [CompleteSpace E] {φ : E → ℝ} (hφ : IsDissipationPotential φ)
    (f : E) :
    legendreDual φ (fluxMap φ f) = ⟪fluxMap φ f, f⟫_ℝ - φ f := by
  rw [legendreDual_def, hφ.fenchelConjugate_eq_at_fluxMap f, EReal.toReal_coe]

/-- Exact EReal cast of `legendreDual φ` on finite-dimensional fibers. -/
theorem coe_legendreDual_eq_fenchelConjugate [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) (j : E) :
    ((legendreDual φ j : ℝ) : EReal) =
      TauCeti.fenchelConjugate (innerₗ E) (fun y ↦ (φ y : EReal)) j := by
  obtain ⟨f, rfl⟩ := hφ.fluxMap_surjective j
  rw [hφ.legendreDual_fluxMap f, hφ.fenchelConjugate_eq_at_fluxMap f]

/-- **Young-Fenchel inequality**: `⟪j, f⟫ ≤ legendreDual φ j + φ f`. -/
theorem young_fenchel [FiniteDimensional ℝ E] {φ : E → ℝ} (hφ : IsDissipationPotential φ)
    (j f : E) :
    ⟪j, f⟫_ℝ ≤ legendreDual φ j + φ f := by
  obtain ⟨f₀, rfl⟩ := hφ.fluxMap_surjective j
  rw [hφ.legendreDual_fluxMap f₀]
  have htan := hφ.tangent_le f₀ f
  rw [inner_sub_right] at htan
  linarith

/-- Equality holds in Young-Fenchel if and only if `j = fluxMap φ f`. -/
theorem young_fenchel_eq_iff_fluxMap [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) (j f : E) :
    legendreDual φ j + φ f = ⟪j, f⟫_ℝ ↔ j = fluxMap φ f := by
  constructor
  · intro heq
    obtain ⟨f₀, rfl⟩ := hφ.fluxMap_surjective j
    by_contra hne
    have hff₀ : f₀ ≠ f := fun h ↦ hne (h ▸ rfl)
    have hlt := hφ.tangent_lt hff₀
    rw [hφ.legendreDual_fluxMap f₀] at heq
    rw [inner_sub_right] at hlt
    linarith
  · rintro rfl
    linarith [hφ.legendreDual_fluxMap f]

/-- Convergence criterion via compactness and uniqueness of cluster points. -/
theorem tendsto_of_compact_unique_cluster {α β : Type*} [TopologicalSpace β]
    {l : Filter α} {g : α → β} {K : Set β} {y₀ : β} (hK : IsCompact K)
    (hmem : ∀ᶠ x in l, g x ∈ K)
    (huniq : ∀ y ∈ K, ClusterPt y (Filter.map g l) → y = y₀) :
    Tendsto g l (𝓝 y₀) := by
  by_contra hnot
  rw [Filter.tendsto_def] at hnot
  push Not at hnot
  obtain ⟨s, hs, hns⟩ := hnot
  obtain ⟨U, hUs, hUopen, hy₀U⟩ := mem_nhds_iff.mp hs
  have hnotU : ¬ (∀ᶠ x in l, g x ∈ U) := fun hU ↦ hns (Filter.mem_of_superset hU fun _ hx ↦ hUs hx)
  have hneBot : Filter.NeBot (Filter.map g l ⊓ 𝓟 Uᶜ) := by
    rw [Filter.inf_principal_neBot_iff]
    intro V hV
    rw [Filter.mem_map] at hV
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hnotU
    filter_upwards [hV] with x hx
    by_contra hxU
    have hmem_inter : g x ∈ V ∩ Uᶜ := ⟨hx, hxU⟩
    rw [hemp] at hmem_inter
    exact hmem_inter
  have hleK : Filter.map g l ⊓ 𝓟 Uᶜ ≤ 𝓟 K :=
    le_trans inf_le_left (Filter.le_principal_iff.mpr hmem)
  obtain ⟨y, hyK, hcl⟩ := hK hleK
  have hcl_map : ClusterPt y (Filter.map g l) := hcl.mono inf_le_left
  have hy_eq : y = y₀ := huniq y hyK hcl_map
  have hcl_compl : ClusterPt y (𝓟 Uᶜ) := hcl.mono inf_le_right
  have hy_compl : y ∈ closure Uᶜ := mem_closure_iff_clusterPt.mpr hcl_compl
  rw [hUopen.isClosed_compl.closure_eq, hy_eq] at hy_compl
  exact hy_compl hy₀U

private theorem inv_fluxMap_continuous [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) (g : E → E) (hg : ∀ j, fluxMap φ (g j) = j) :
    Continuous g := by
  rw [continuous_iff_continuousAt]
  intro j₀
  obtain ⟨R₀, hR₀⟩ := hφ.oneCoercive (‖j₀‖ + 2)
  set R := max R₀ (|φ (g j₀)| + 1)
  have hR_nonneg : 0 ≤ R := le_trans (by positivity) (le_max_right R₀ _)
  have hmem_ball : ∀ᶠ j in 𝓝 j₀, g j ∈ Metric.closedBall (0 : E) R := by
    filter_upwards [Metric.ball_mem_nhds j₀ zero_lt_one] with j hj
    rw [Metric.mem_ball, dist_eq_norm] at hj
    have hj_norm : ‖j‖ ≤ ‖j₀‖ + 1 := by linarith [norm_sub_norm_le j j₀]
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hcoer := hR₀ (g j) (le_trans (le_max_left _ _) hnot.le)
    have hyf : 0 ≤ legendreDual φ j := by
      have h0 := hφ.young_fenchel j 0
      simpa [hφ.map_zero] using h0
    have hval : legendreDual φ j = ⟪j, g j⟫_ℝ - φ (g j) := by
      simpa [hg j] using hφ.legendreDual_fluxMap (g j)
    have hcs : ⟪j, g j⟫_ℝ ≤ ‖j‖ * ‖g j‖ := real_inner_le_norm j (g j)
    have hmul : ‖j‖ * ‖g j‖ ≤ (‖j₀‖ + 1) * ‖g j‖ :=
      mul_le_mul_of_nonneg_right hj_norm (norm_nonneg _)
    have hpos_norm : 0 < ‖g j‖ := lt_of_le_of_lt hR_nonneg hnot
    linarith
  have hK : IsCompact (Metric.closedBall (0 : E) R) := isCompact_closedBall 0 R
  refine tendsto_of_compact_unique_cluster hK hmem_ball fun fStar _ hfStar ↦ ?_
  have hcont_flux : ContinuousAt (fluxMap φ) fStar := hφ.continuous_fluxMap.continuousAt
  have hcl_img : ClusterPt (fluxMap φ fStar) (Filter.map (fluxMap φ ∘ g) (𝓝 j₀)) := by
    rw [← Filter.map_map]
    exact hfStar.map hcont_flux tendsto_id
  have hcomp_id : fluxMap φ ∘ g = id := funext hg
  rw [hcomp_id, Filter.map_id] at hcl_img
  have heq_j : fluxMap φ fStar = j₀ := eq_of_nhds_neBot hcl_img.neBot
  exact hφ.fluxMap_injective (heq_j.trans (hg j₀).symm)

/-- Differentiability and exact gradient of `legendreDual φ` at `fluxMap φ f`:
`HasGradientAt (legendreDual φ) f (fluxMap φ f)`. -/
theorem hasGradientAt_legendreDual_fluxMap [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) (f : E) :
    HasGradientAt (legendreDual φ) f (fluxMap φ f) := by
  let g : E → E := Function.surjInv hφ.fluxMap_surjective
  have hg : ∀ j, fluxMap φ (g j) = j := Function.surjInv_eq hφ.fluxMap_surjective
  have hg_f : g (fluxMap φ f) = f := hφ.fluxMap_injective (hg (fluxMap φ f))
  have hg_cont : Continuous g := inv_fluxMap_continuous hφ g hg
  rw [hasGradientAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hball : ∀ᶠ j in 𝓝 (fluxMap φ f), g j ∈ Metric.closedBall f c :=
    hg_cont.continuousAt (hg_f.symm ▸ Metric.closedBall_mem_nhds f hc)
  filter_upwards [hball] with j hj
  rw [Metric.mem_closedBall, dist_eq_norm] at hj
  have hlow : 0 ≤ legendreDual φ j - legendreDual φ (fluxMap φ f) -
      ⟪f, j - fluxMap φ f⟫_ℝ := by
    have hy := hφ.young_fenchel j f
    have heq := hφ.legendreDual_fluxMap f
    rw [inner_sub_right, real_inner_comm j f, real_inner_comm (fluxMap φ f) f]
    linarith
  have hupp : legendreDual φ j - legendreDual φ (fluxMap φ f) -
      ⟪f, j - fluxMap φ f⟫_ℝ ≤ ⟪g j - f, j - fluxMap φ f⟫_ℝ := by
    have hy := hφ.young_fenchel (fluxMap φ f) (g j)
    have heq_j : legendreDual φ j = ⟪j, g j⟫_ℝ - φ (g j) := by
      have h0 := hφ.legendreDual_fluxMap (g j)
      rwa [hg j] at h0
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm j (g j), real_inner_comm (fluxMap φ f) (g j),
      real_inner_comm j f, real_inner_comm (fluxMap φ f) f]
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg hlow]
  calc legendreDual φ j - legendreDual φ (fluxMap φ f) - ⟪f, j - fluxMap φ f⟫_ℝ
      ≤ ⟪g j - f, j - fluxMap φ f⟫_ℝ := hupp
    _ ≤ ‖g j - f‖ * ‖j - fluxMap φ f‖ := real_inner_le_norm _ _
    _ ≤ c * ‖j - fluxMap φ f‖ := mul_le_mul_of_nonneg_right hj (norm_nonneg _)

/-- `forceMap φ (fluxMap φ f) = f` (left inverse property of Legendre gradients). -/
@[simp]
theorem forceMap_fluxMap [FiniteDimensional ℝ E] {φ : E → ℝ} (hφ : IsDissipationPotential φ)
    (f : E) :
    forceMap φ (fluxMap φ f) = f := by
  rw [forceMap_apply]
  exact (hφ.hasGradientAt_legendreDual_fluxMap f).gradient

/-- `fluxMap φ (forceMap φ j) = j` (right inverse property of Legendre gradients). -/
@[simp]
theorem fluxMap_forceMap [FiniteDimensional ℝ E] {φ : E → ℝ} (hφ : IsDissipationPotential φ)
    (j : E) :
    fluxMap φ (forceMap φ j) = j := by
  obtain ⟨f, rfl⟩ := hφ.fluxMap_surjective j
  rw [hφ.forceMap_fluxMap f]

/-- `legendreDual φ` is everywhere differentiable with gradient `forceMap φ`. -/
theorem hasGradientAt_legendreDual [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) (j : E) :
    HasGradientAt (legendreDual φ) (forceMap φ j) j := by
  obtain ⟨f, rfl⟩ := hφ.fluxMap_surjective j
  rw [hφ.forceMap_fluxMap f]
  exact hφ.hasGradientAt_legendreDual_fluxMap f

/-- `legendreDual φ` is differentiable on the entire fiber. -/
theorem differentiable_legendreDual [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) :
    Differentiable ℝ (legendreDual φ) := fun j ↦
  (hφ.hasGradientAt_legendreDual j).differentiableAt

/-- `forceMap φ` is continuous on finite-dimensional fibers. -/
theorem continuous_forceMap [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) :
    Continuous (forceMap φ) :=
  inv_fluxMap_continuous hφ (forceMap φ) hφ.fluxMap_forceMap

/-- `legendreDual φ` is $C^1$ on finite-dimensional fibers. -/
theorem contDiff_one_legendreDual [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) :
    ContDiff ℝ 1 (legendreDual φ) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨hφ.differentiable_legendreDual, ?_⟩
  have hfeq : fderiv ℝ (legendreDual φ) =
      fun j ↦ InnerProductSpace.toDual ℝ E (forceMap φ j) := by
    ext j v
    rw [forceMap_apply, toDual_gradient]
  rw [hfeq]
  exact (InnerProductSpace.toDual ℝ E).continuous.comp hφ.continuous_forceMap

/-- `forceMap φ` is a bijection on finite-dimensional fibers. -/
theorem forceMap_bijective [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) :
    Function.Bijective (forceMap φ) :=
  ⟨Function.LeftInverse.injective hφ.fluxMap_forceMap,
    Function.RightInverse.surjective hφ.forceMap_fluxMap⟩

/-- Bundled equivalence `(fluxMap φ, forceMap φ)` between force and flux fibers. -/
def legendreEquiv [FiniteDimensional ℝ E] {φ : E → ℝ} (hφ : IsDissipationPotential φ) :
    E ≃ E where
  toFun := fluxMap φ
  invFun := forceMap φ
  left_inv := hφ.forceMap_fluxMap
  right_inv := hφ.fluxMap_forceMap

@[simp]
theorem legendreEquiv_apply [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) (f : E) :
    hφ.legendreEquiv f = fluxMap φ f := by
  dsimp [legendreEquiv]

@[simp]
theorem legendreEquiv_symm_apply [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) (j : E) :
    hφ.legendreEquiv.symm j = forceMap φ j := by
  dsimp [legendreEquiv]

/-- Symmetric Young-Fenchel equality characterization:
`legendreDual φ j + φ f = ⟪j, f⟫ ↔ j = fluxMap φ f ∧ f = forceMap φ j`. -/
theorem young_fenchel_eq_iff [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) (j f : E) :
    legendreDual φ j + φ f = ⟪j, f⟫_ℝ ↔ j = fluxMap φ f ∧ f = forceMap φ j := by
  rw [hφ.young_fenchel_eq_iff_fluxMap]
  exact ⟨fun hj ↦ ⟨hj, by rw [hj, hφ.forceMap_fluxMap]⟩, fun h ↦ h.1⟩

/-- Young-Fenchel equality characterization in terms of `forceMap φ`. -/
theorem young_fenchel_eq_iff_forceMap [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) (j f : E) :
    legendreDual φ j + φ f = ⟪j, f⟫_ℝ ↔ f = forceMap φ j := by
  rw [hφ.young_fenchel_eq_iff]
  exact ⟨fun h ↦ h.2, fun hf ↦ ⟨by rw [hf, hφ.fluxMap_forceMap], hf⟩⟩

/-- Formula `legendreDual φ j = ⟪j, forceMap φ j⟫ - φ (forceMap φ j)`. -/
theorem legendreDual_eq_inner_sub [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) (j : E) :
    legendreDual φ j = ⟪j, forceMap φ j⟫_ℝ - φ (forceMap φ j) := by
  linarith [(hφ.young_fenchel_eq_iff_forceMap j (forceMap φ j)).mpr rfl]

/-- Normalization `legendreDual φ 0 = 0`. -/
@[simp]
theorem legendreDual_zero [FiniteDimensional ℝ E] {φ : E → ℝ} (hφ : IsDissipationPotential φ) :
    legendreDual φ 0 = 0 := by
  simpa [hφ.fluxMap_zero, hφ.map_zero] using hφ.legendreDual_fluxMap 0

/-- `forceMap φ 0 = 0`. -/
@[simp]
theorem forceMap_zero [FiniteDimensional ℝ E] {φ : E → ℝ} (hφ : IsDissipationPotential φ) :
    forceMap φ 0 = 0 := by
  simpa [hφ.fluxMap_zero] using hφ.forceMap_fluxMap 0

/-- Even symmetry `legendreDual φ (-j) = legendreDual φ j`. -/
theorem legendreDual_even [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) (j : E) :
    legendreDual φ (-j) = legendreDual φ j := by
  obtain ⟨f, rfl⟩ := hφ.fluxMap_surjective j
  rw [← hφ.fluxMap_neg f, hφ.legendreDual_fluxMap (-f), hφ.legendreDual_fluxMap f,
    hφ.fluxMap_neg, hφ.even, inner_neg_left, inner_neg_right, neg_neg]

/-- Oddness `forceMap φ (-j) = -forceMap φ j`. -/
theorem forceMap_neg [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) (j : E) :
    forceMap φ (-j) = -forceMap φ j := by
  obtain ⟨f, rfl⟩ := hφ.fluxMap_surjective j
  rw [← hφ.fluxMap_neg f, hφ.forceMap_fluxMap, hφ.forceMap_fluxMap]

/-- Strict convexity of `legendreDual φ` on finite-dimensional fibers. -/
theorem strictConvexOn_legendreDual [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) :
    StrictConvexOn ℝ Set.univ (legendreDual φ) := by
  refine ⟨convex_univ, fun j₁ _ j₂ _ hne a b ha hb hab ↦ ?_⟩
  set m := a • j₁ + b • j₂
  have hm_eq := hφ.legendreDual_eq_inner_sub m
  have hj₁ := hφ.young_fenchel j₁ (forceMap φ m)
  have hj₂ := hφ.young_fenchel j₂ (forceMap φ m)
  have hne_m : j₁ ≠ m := fun h ↦ hne (by
    have hbm : b • (j₁ - j₂) = 0 := by
      calc b • (j₁ - j₂) = (a + b) • j₁ - (a • j₁ + b • j₂) := by module
        _ = (1 : ℝ) • j₁ - m := by rw [hab]
        _ = 0 := by simp [h]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hbm).resolve_left hb.ne'))
  have hj₁_strict : ⟪j₁, forceMap φ m⟫_ℝ < legendreDual φ j₁ + φ (forceMap φ m) :=
    lt_of_le_of_ne hj₁ fun heq ↦ hne_m (by
      have h1 := (hφ.young_fenchel_eq_iff_fluxMap j₁ (forceMap φ m)).mp heq.symm
      rwa [hφ.fluxMap_forceMap] at h1)
  have hinner_m : ⟪m, forceMap φ m⟫_ℝ =
      a * ⟪j₁, forceMap φ m⟫_ℝ + b * ⟪j₂, forceMap φ m⟫_ℝ := by
    simp only [m, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hmul₁ := mul_lt_mul_of_pos_left hj₁_strict ha
  have hmul₂ := mul_le_mul_of_nonneg_left hj₂ hb.le
  have hphi_ab : a * φ (forceMap φ m) + b * φ (forceMap φ m) = φ (forceMap φ m) := by
    calc a * φ (forceMap φ m) + b * φ (forceMap φ m) = (a + b) * φ (forceMap φ m) := by ring
      _ = φ (forceMap φ m) := by rw [hab, one_mul]
  simp only [smul_eq_mul]; linarith

/-- Superlinear 1-coercivity of `legendreDual φ` on finite-dimensional fibers. -/
theorem isOneCoercive_legendreDual [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) :
    IsOneCoercive (legendreDual φ) := by
  intro c
  set K := max (c + 1) 1
  have hK_pos : 0 < K := by positivity
  have hK_ge : c + 1 ≤ K := le_max_left (c + 1) 1
  obtain ⟨f_max, _, hf_max⟩ := (isCompact_closedBall (0 : E) K).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hK_pos.le⟩ hφ.continuous.continuousOn
  set M := max (φ f_max) 0
  refine ⟨M + 1, fun j hj ↦ ?_⟩
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hj_pos : 0 < ‖j‖ := lt_of_lt_of_le (by positivity) hj
  set f := (K / ‖j‖) • j
  have hf_mem : f ∈ Metric.closedBall (0 : E) K := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hK_pos hj_pos), div_mul_cancel₀ _ hj_pos.ne']
  have hφ_le : φ f ≤ M := le_trans (hf_max hf_mem) (le_max_left _ _)
  have hy := hφ.young_fenchel j f
  have hinner : ⟪j, f⟫_ℝ = K * ‖j‖ := by
    simp only [f, inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hj_pos.ne']
  have hsub : 1 * ‖j‖ ≤ (K - c) * ‖j‖ := mul_le_mul_of_nonneg_right (by linarith) hj_pos.le
  linarith

/-- If `φ` satisfies the dissipation potential axioms on a finite-dimensional fiber, then its
Legendre conjugate `legendreDual φ` also satisfies all dissipation potential axioms. -/
theorem legendreDual_isDissipationPotential [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) :
    IsDissipationPotential (legendreDual φ) :=
  ⟨hφ.strictConvexOn_legendreDual, hφ.isOneCoercive_legendreDual, hφ.legendreDual_even,
    hφ.legendreDual_zero, hφ.contDiff_one_legendreDual⟩

/-- Nonnegativity `0 ≤ legendreDual φ j`. -/
theorem legendreDual_nonneg [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) (j : E) : 0 ≤ legendreDual φ j :=
  hφ.legendreDual_isDissipationPotential.nonneg j

/-- `legendreDual φ j = 0 ↔ j = 0`. -/
theorem legendreDual_eq_zero_iff [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) (j : E) : legendreDual φ j = 0 ↔ j = 0 :=
  hφ.legendreDual_isDissipationPotential.eq_zero_iff j

/-- Fenchel-Moreau biconjugation `legendreDual (legendreDual φ) = φ`. -/
@[simp]
theorem legendreDual_legendreDual [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : IsDissipationPotential φ) : legendreDual (legendreDual φ) = φ := by
  ext f
  have h := hφ.legendreDual_isDissipationPotential.legendreDual_fluxMap (fluxMap φ f)
  have hflux_eq : fluxMap (legendreDual φ) (fluxMap φ f) = forceMap φ (fluxMap φ f) := by
    rw [fluxMap_apply, forceMap_apply]
  rw [hflux_eq, hφ.forceMap_fluxMap, hφ.legendreDual_fluxMap] at h
  linarith [real_inner_comm f (fluxMap φ f)]

/-- Local uniform 1-coercivity of a continuously varying family `Ψstar : Y → E → ℝ` of dissipation
potentials around any basepoint `y₀ : Y`. -/
theorem exists_nhds_uniform_coercive [FiniteDimensional ℝ E] {Y : Type*}
    [TopologicalSpace Y] {Ψstar : Y → E → ℝ}
    (hY : ∀ y : Y, IsDissipationPotential (Ψstar y))
    (hcont : Continuous (Function.uncurry Ψstar)) (y₀ : Y) (M : ℝ) :
    ∃ U ∈ 𝓝 y₀, ∃ R > 0, ∀ y ∈ U, ∀ z : E, R ≤ ‖z‖ → M * ‖z‖ ≤ Ψstar y z := by
  obtain ⟨R₀, hR₀⟩ := (hY y₀).oneCoercive (|M| + 1)
  set R := max R₀ 1
  have hR_pos : 0 < R := by positivity
  have hOpen : IsOpen (Function.uncurry Ψstar ⁻¹' Set.Ioi ((|M| + (1 / 2 : ℝ)) * R)) :=
    isOpen_Ioi.preimage hcont
  have hSlice : ({y₀} : Set Y) ×ˢ Metric.sphere (0 : E) R ⊆
      Function.uncurry Ψstar ⁻¹' Set.Ioi ((|M| + (1 / 2 : ℝ)) * R) := by
    rintro ⟨y, z⟩ ⟨hy_eq, hz_sp⟩
    rw [Set.mem_singleton_iff] at hy_eq; subst hy_eq
    rw [Set.mem_preimage, Set.mem_Ioi, Function.uncurry_apply_pair]
    rw [Metric.mem_sphere, dist_zero_right] at hz_sp
    have hcoer := hR₀ z (by rw [hz_sp]; exact le_max_left R₀ 1)
    rw [hz_sp] at hcoer; linarith
  obtain ⟨U, W, hUopen, _, hy₀U, hSpW, hProd⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere 0 R) hOpen hSlice
  refine ⟨U, hUopen.mem_nhds (hy₀U (Set.mem_singleton y₀)), R, hR_pos, fun y hyU z hz ↦ ?_⟩
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hR_pos hz
  set t := R / ‖z‖
  have ht_pos : 0 < t := div_pos hR_pos hz_pos
  have ht_le : t ≤ 1 := (div_le_one hz_pos).mpr hz
  have hz_sp : t • z ∈ Metric.sphere (0 : E) R := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos, div_mul_cancel₀ _ hz_pos.ne']
  have hgt : (|M| + (1 / 2 : ℝ)) * R < Ψstar y (t • z) := by
    simpa using hProd (Set.mk_mem_prod hyU (hSpW hz_sp))
  have hconv := (hY y).strictConvex.convexOn.2 (mem_univ (0 : E)) (mem_univ z)
    (sub_nonneg.mpr ht_le) ht_pos.le (by ring)
  rw [smul_zero, zero_add, (hY y).map_zero, smul_eq_mul, mul_zero, zero_add, smul_eq_mul] at hconv
  have hmul : (|M| + (1 / 2 : ℝ)) * R ≤ (R / ‖z‖) * Ψstar y z := le_trans hgt.le hconv
  have hmul2 : (|M| + (1 / 2 : ℝ)) * (R * ‖z‖) ≤ R * Ψstar y z := by
    have h1 := mul_le_mul_of_nonneg_right hmul hz_pos.le
    have h2 : R / ‖z‖ * Ψstar y z * ‖z‖ = R * Ψstar y z := by field_simp [hz_pos.ne']
    linarith
  have hle_abs : (|M| + (1 / 2 : ℝ)) * ‖z‖ ≤ Ψstar y z := by nlinarith
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self M]) hz_pos.le) hle_abs

private theorem clusterPt_pair_of_clusterPt_snd {Y Z W : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] {g : Y × Z → W} {y₀ : Y} {z₀ : Z} {w₀ : W}
    (hw : ClusterPt w₀ (Filter.map g (𝓝 (y₀, z₀)))) :
    ClusterPt (y₀, w₀) (Filter.map (fun p : Y × Z ↦ (p.1, g p)) (𝓝 (y₀, z₀))) := by
  rw [clusterPt_iff_nonempty] at hw ⊢
  intro U hU V hV
  rw [Filter.mem_map] at hV
  obtain ⟨U₁, hU₁, U₂, hU₂, hUprod⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨V₁, hV₁, V₂, hV₂, hVprod⟩ := mem_nhds_prod_iff.mp hV
  have hUV_nhds : (U₁ ∩ V₁) ×ˢ V₂ ∈ 𝓝 (y₀, z₀) :=
    prod_mem_nhds (Filter.inter_mem hU₁ hV₁) hV₂
  obtain ⟨w, hwU₂, hwMap⟩ := hw hU₂ (Filter.image_mem_map hUV_nhds)
  obtain ⟨p, ⟨⟨hpU₁, hpV₁⟩, hpV₂⟩, rfl⟩ := hwMap
  exact ⟨(p.1, g p), hUprod ⟨hpU₁, hwU₂⟩, Set.mem_preimage.mp (hVprod ⟨hpV₁, hpV₂⟩)⟩

/-- Joint parametric continuity of `(y, j) ↦ forceMap (Ψstar y) j` whenever `Ψstar` and
`(y, f) ↦ fluxMap (Ψstar y) f` are continuous on `Y × E`. -/
theorem continuous_forceMap_uncurry [FiniteDimensional ℝ E] {Y : Type*}
    [TopologicalSpace Y] {Ψstar : Y → E → ℝ}
    (hY : ∀ y : Y, IsDissipationPotential (Ψstar y))
    (hcontΨ : Continuous (Function.uncurry Ψstar))
    (hcontFlux : Continuous (fun p : Y × E ↦ fluxMap (Ψstar p.1) p.2)) :
    Continuous (fun p : Y × E ↦ forceMap (Ψstar p.1) p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y₀, j₀⟩
  obtain ⟨U, hU_nhds, R₀, _, hcoer⟩ :=
    exists_nhds_uniform_coercive hY hcontΨ y₀ (‖j₀‖ + 2)
  set R := max R₀ 1
  have hmem : ∀ᶠ p : Y × E in 𝓝 (y₀, j₀),
      forceMap (Ψstar p.1) p.2 ∈ Metric.closedBall (0 : E) R := by
    filter_upwards [prod_mem_nhds hU_nhds (Metric.ball_mem_nhds j₀ zero_lt_one)] with p ⟨hpU, hpB⟩
    have hj_norm : ‖p.2‖ ≤ ‖j₀‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hpB; linarith [norm_sub_norm_le p.2 j₀]
    set f := forceMap (Ψstar p.1) p.2
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    have hf_pos : 0 < ‖f‖ := lt_of_le_of_lt (by positivity) hnot
    have hcoer_f := hcoer p.1 hpU f (le_trans (le_max_left R₀ 1) hnot.le)
    have hleg := (hY p.1).legendreDual_eq_inner_sub p.2
    have hnn := (hY p.1).legendreDual_nonneg p.2
    have hcs : ⟪p.2, f⟫_ℝ ≤ ‖p.2‖ * ‖f‖ := real_inner_le_norm _ _
    have hmul : ‖p.2‖ * ‖f‖ ≤ (‖j₀‖ + 1) * ‖f‖ :=
      mul_le_mul_of_nonneg_right hj_norm hf_pos.le
    linarith
  refine tendsto_of_compact_unique_cluster (isCompact_closedBall 0 R) hmem fun fStar _ hfStar ↦ ?_
  have hcl_pair := clusterPt_pair_of_clusterPt_snd hfStar
  let F : Y × E → E := fun q ↦ fluxMap (Ψstar q.1) q.2
  have hcl_F : ClusterPt (F (y₀, fStar))
      (Filter.map (F ∘ fun p : Y × E ↦ (p.1, forceMap (Ψstar p.1) p.2)) (𝓝 (y₀, j₀))) := by
    rw [← Filter.map_map]
    exact hcl_pair.map hcontFlux.continuousAt tendsto_id
  have hcomp_j : (F ∘ fun p : Y × E ↦ (p.1, forceMap (Ψstar p.1) p.2)) = Prod.snd :=
    funext fun p ↦ (hY p.1).fluxMap_forceMap p.2
  rw [hcomp_j] at hcl_F
  have hcl_j₀ : ClusterPt (F (y₀, fStar)) (𝓝 j₀) := hcl_F.mono continuous_snd.continuousAt
  have heq : fluxMap (Ψstar y₀) fStar = j₀ := eq_of_nhds_neBot hcl_j₀.neBot
  exact (hY y₀).fluxMap_injective (heq.trans ((hY y₀).fluxMap_forceMap j₀).symm)

end IsDissipationPotential

end Papers.arxiv_2510_27268
