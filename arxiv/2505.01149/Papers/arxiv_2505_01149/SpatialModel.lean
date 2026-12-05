module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimberly Shen, Simon Levin, Denis D.
   Patterson, "Spatial modeling of forest-savanna bistability: Impacts of fire dynamics and
   timescale separation", arXiv:2505.01149 (v1), https://arxiv.org/abs/2505.01149v1, DOI:
   https://doi.org/10.1007/s00285-026-02363-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.JumpChain
public import Papers.arxiv_2505_01149.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Spatial Stochastic FGBA Model, Mean-Field IDE Reduction, and Sojourn Laws

This module formalizes the finite-`N` continuous-time Markov chain (CTMC) formulation of the
spatial FGBA forest-savanna model, its uniformized pure-jump process construction, isolated
transition sojourn holding laws, the spatial mean-field integro-differential equation (IDE)
system, its uniform-kernel and spatially homogeneous reductions to the 4D nonspatial mean-field
ODE `mfField4`, and steady-state classification (`arXiv:2505.01149v1`, Section 2 and Appendix C).

## Main declarations

* `SiteConfig`, `siteWeightedCover`, `singleSiteFlipRate`, `spatialOffDiagRate`,
  `spatialGenerator`: finite-`N` single-site jump rates and conservative rate matrix.
* `hasNonnegOffDiag_spatialOffDiagRate`, `isMarkovGenerator_spatialGenerator`,
  `isMarkovGenerator_spatialGenerator_periodicGaussian`, `spatialGenerator_singleFlip_eq`:
  Markov generator properties and single-site flip evaluation.
* `exists_isMarkovJumpProcess_spatialFGBA`: uniformized `ProbabilityTheory.IsMarkovJumpProcess`
  construction on `(ℕ → ℝ) × (ℕ → SiteConfig N)`.
* `sojourn_allBurning_eq_exp`, `sojourn_allAsh_eq_exp`, `sojourn_allForest_eq_exp`: Appendix C
  isolated nonspatial transition holding-time laws.
* `spatialMeanFieldRHS`, `spatialMeanFieldRHS_sum_eq_zero`: spatial McKean-Vlasov mean-field IDE
  vector field and pointwise mass conservation.
* `isMeanFieldODE_of_uniformKernel`, `isMeanFieldODE_of_spatiallyHomogeneous`: exact reductions
  from the spatial IDE to `mfField4`.
* `mfField4_steadyState_eq_zero_iff`, `mfField4_steadyState_classification`: GBA vs. FGBA
  classification of steady states on `ODE.massSimplex (Fin 4) 1`.

## Source correspondence

* `arxiv_plain_version.tex` (`arXiv:2505.01149v1`):
  - Section 2.1 (`\label{sec.model}`, Table `\ref{tab:neighbor}`, Fig. `\ref{fig:spatial_FGBA}`):
    `SiteConfig`, `siteWeightedCover`, `singleSiteFlipRate`, `spatialOffDiagRate`,
    `spatialGenerator`, `isMarkovGenerator_spatialGenerator`,
    `exists_isMarkovJumpProcess_spatialFGBA`.
  - Section 2.2 (`\label{sec.mean_field}`, Eqs. `\eqref{eq.spatial_MF}`, `\eqref{eqn:mf}`,
    Fig. `\ref{fig:markov_chain}`): `spatialMeanFieldRHS`, `spatialMeanFieldRHS_sum_eq_zero`,
    `isMeanFieldODE_of_uniformKernel`, `isMeanFieldODE_of_spatiallyHomogeneous`,
    `mfField4_steadyState_eq_zero_iff`, `mfField4_steadyState_classification`.
  - Appendix C.1 (`\label{app.testing}`, Fig. `\ref{fig:fire_quench}`):
    `sojourn_allBurning_eq_exp`, `sojourn_allAsh_eq_exp`, `sojourn_allForest_eq_exp`.

## Formalization Notes

* Section 2.1 (Eq. following Table `\ref{tab:neighbor}`, line 181) writes the local grass cover
  sum with dummy variable `i = 1` instead of `j = 1`; `siteWeightedCover` sums over `j : Fin N`.
-/

public section

namespace Papers.arxiv_2505_01149

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix NNReal

/-! ### 1. Finite-`N` Spatial CTMC and Transition Rates -/

/-- Spatial configuration assigning a `LandCover` state to each of the `N` vegetation sites. -/
abbrev SiteConfig (N : ℕ) : Type := Fin N → LandCover

theorem card_siteConfig (N : ℕ) : Fintype.card (SiteConfig N) = 4 ^ N := by simp

/-- Kernel-weighted average cover of land-cover state `s` around site `i` in configuration `x`:
`(1 / N) * ∑ j, if x j = s then W (r i) (r j) else 0`. -/
noncomputable def siteWeightedCover {N : ℕ} {Pos : Type*} (r : Fin N → Pos)
    (W : Pos → Pos → ℝ) (x : SiteConfig N) (i : Fin N) (s : LandCover) : ℝ :=
  (1 / (N : ℝ)) * ∑ j : Fin N, if x j = s then W (r i) (r j) else 0

theorem siteWeightedCover_def {N : ℕ} {Pos : Type*} (r : Fin N → Pos)
    (W : Pos → Pos → ℝ) (x : SiteConfig N) (i : Fin N) (s : LandCover) :
    siteWeightedCover r W x i s =
      (1 / (N : ℝ)) * ∑ j : Fin N, if x j = s then W (r i) (r j) else 0 := by rfl

@[simp] theorem siteWeightedCover_apply {N : ℕ} {Pos : Type*} (r : Fin N → Pos)
    (W : Pos → Pos → ℝ) (x : SiteConfig N) (i : Fin N) (s : LandCover) :
    siteWeightedCover r W x i s =
      (1 / (N : ℝ)) * ∑ j : Fin N, if x j = s then W (r i) (r j) else 0 := by rfl

theorem siteWeightedCover_nonneg {N : ℕ} {Pos : Type*} (r : Fin N → Pos)
    {W : Pos → Pos → ℝ} (hW : ∀ u v, 0 ≤ W u v) (x : SiteConfig N) (i : Fin N)
    (s : LandCover) : 0 ≤ siteWeightedCover r W x i s := by
  rw [siteWeightedCover_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
  split_ifs
  · exact hW _ _
  · exact le_rfl

/-- Single-site transition rate at site `i` from `fromState` to `toState` given configuration `x`,
combining Table 1 neighbor/spontaneous rates with cascade fire ignitions `ΦG` and `ΦF`. -/
noncomputable def singleSiteFlipRate {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) (x : SiteConfig N) (i : Fin N)
    (fromState toState : LandCover) : ℝ :=
  match fromState, toState with
  | .grass, .forest => φG * siteWeightedCover r WF x i .forest
  | .ash, .forest => φA * siteWeightedCover r WF x i .forest
  | .forest, .burning =>
      βF * siteWeightedCover r WB x i .burning + ΦF (siteWeightedCover r WG x i .grass)
  | .grass, .burning =>
      βG * siteWeightedCover r WB x i .burning + ΦG (siteWeightedCover r WG x i .grass)
  | .forest, .grass => μ
  | .burning, .ash => q
  | .ash, .grass => γ
  | _, _ => 0

theorem singleSiteFlipRate_def {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) (x : SiteConfig N) (i : Fin N)
    (fromState toState : LandCover) :
    singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x i fromState toState =
      match fromState, toState with
      | .grass, .forest => φG * siteWeightedCover r WF x i .forest
      | .ash, .forest => φA * siteWeightedCover r WF x i .forest
      | .forest, .burning =>
          βF * siteWeightedCover r WB x i .burning + ΦF (siteWeightedCover r WG x i .grass)
      | .grass, .burning =>
          βG * siteWeightedCover r WB x i .burning + ΦG (siteWeightedCover r WG x i .grass)
      | .forest, .grass => μ
      | .burning, .ash => q
      | .ash, .grass => γ
      | _, _ => 0 := by rfl

@[simp] theorem singleSiteFlipRate_grass_forest {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) (x : SiteConfig N) (i : Fin N) :
    singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x i .grass .forest =
      φG * siteWeightedCover r WF x i .forest := by rfl

@[simp] theorem singleSiteFlipRate_ash_forest {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) (x : SiteConfig N) (i : Fin N) :
    singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x i .ash .forest =
      φA * siteWeightedCover r WF x i .forest := by rfl

@[simp] theorem singleSiteFlipRate_forest_burning {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) (x : SiteConfig N) (i : Fin N) :
    singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x i .forest .burning =
      βF * siteWeightedCover r WB x i .burning + ΦF (siteWeightedCover r WG x i .grass) := by rfl

@[simp] theorem singleSiteFlipRate_grass_burning {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) (x : SiteConfig N) (i : Fin N) :
    singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x i .grass .burning =
      βG * siteWeightedCover r WB x i .burning + ΦG (siteWeightedCover r WG x i .grass) := by rfl

@[simp] theorem singleSiteFlipRate_forest_grass {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) (x : SiteConfig N) (i : Fin N) :
    singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x i .forest .grass = μ := by rfl

@[simp] theorem singleSiteFlipRate_burning_ash {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) (x : SiteConfig N) (i : Fin N) :
    singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x i .burning .ash = q := by rfl

@[simp] theorem singleSiteFlipRate_ash_grass {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) (x : SiteConfig N) (i : Fin N) :
    singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x i .ash .grass = γ := by rfl

@[simp] theorem singleSiteFlipRate_self {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) (x : SiteConfig N) (i : Fin N) (c : LandCover) :
    singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x i c c = 0 := by
  cases c <;> rfl

theorem singleSiteFlipRate_nonneg {N : ℕ} {Pos : Type*}
    {φG φA βF βG μ q γ : ℝ} (hφG : 0 ≤ φG) (hφA : 0 ≤ φA) (hβF : 0 ≤ βF) (hβG : 0 ≤ βG)
    (hμ : 0 ≤ μ) (hq : 0 ≤ q) (hγ : 0 ≤ γ) {ΦG ΦF : ℝ → ℝ}
    (hΦG : ∀ u, 0 ≤ u → 0 ≤ ΦG u) (hΦF : ∀ u, 0 ≤ u → 0 ≤ ΦF u)
    (r : Fin N → Pos) {WF WB WG : Pos → Pos → ℝ}
    (hWF : ∀ u v, 0 ≤ WF u v) (hWB : ∀ u v, 0 ≤ WB u v) (hWG : ∀ u v, 0 ≤ WG u v)
    (x : SiteConfig N) (i : Fin N) (fromState toState : LandCover) :
    0 ≤ singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x i fromState toState := by
  cases fromState <;> cases toState <;> simp only [singleSiteFlipRate_def]
  all_goals first
    | exact le_rfl
    | exact hμ
    | exact hq
    | exact hγ
    | exact mul_nonneg hφG (siteWeightedCover_nonneg r hWF x i .forest)
    | exact mul_nonneg hφA (siteWeightedCover_nonneg r hWF x i .forest)
    | exact add_nonneg (mul_nonneg hβF (siteWeightedCover_nonneg r hWB x i .burning))
        (hΦF _ (siteWeightedCover_nonneg r hWG x i .grass))
    | exact add_nonneg (mul_nonneg hβG (siteWeightedCover_nonneg r hWB x i .burning))
        (hΦG _ (siteWeightedCover_nonneg r hWG x i .grass))

/-- Off-diagonal configuration transition rate kernel `q(x, y)` on `SiteConfig N`: nonzero only
when `y` is obtained from `x` by flipping a single site `i` to `y i ≠ x i`. -/
noncomputable def spatialOffDiagRate {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) (x y : SiteConfig N) : ℝ :=
  ∑ i : Fin N, if y = Function.update x i (y i) ∧ y i ≠ x i then
    singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x i (x i) (y i)
  else 0

theorem spatialOffDiagRate_def {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) (x y : SiteConfig N) :
    spatialOffDiagRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x y =
      ∑ i : Fin N, if y = Function.update x i (y i) ∧ y i ≠ x i then
        singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x i (x i) (y i)
      else 0 := by rfl

@[simp] theorem spatialOffDiagRate_apply {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) (x y : SiteConfig N) :
    spatialOffDiagRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x y =
      ∑ i : Fin N, if y = Function.update x i (y i) ∧ y i ≠ x i then
        singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x i (x i) (y i)
      else 0 := by rfl

theorem hasNonnegOffDiag_spatialOffDiagRate {N : ℕ} {Pos : Type*}
    {φG φA βF βG μ q γ : ℝ} (hφG : 0 ≤ φG) (hφA : 0 ≤ φA) (hβF : 0 ≤ βF) (hβG : 0 ≤ βG)
    (hμ : 0 ≤ μ) (hq : 0 ≤ q) (hγ : 0 ≤ γ) {ΦG ΦF : ℝ → ℝ}
    (hΦG : ∀ u, 0 ≤ u → 0 ≤ ΦG u) (hΦF : ∀ u, 0 ≤ u → 0 ≤ ΦF u)
    (r : Fin N → Pos) {WF WB WG : Pos → Pos → ℝ}
    (hWF : ∀ u v, 0 ≤ WF u v) (hWB : ∀ u v, 0 ≤ WB u v) (hWG : ∀ u v, 0 ≤ WG u v) :
    HasNonnegOffDiag (spatialOffDiagRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG) := by
  intro x y _
  rw [spatialOffDiagRate_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact singleSiteFlipRate_nonneg hφG hφA hβF hβG hμ hq hγ hΦG hΦF r hWF hWB hWG x i _ _
  · exact le_rfl

/-- Conservative zero-row-sum CTMC generator matrix on `SiteConfig N` for the spatial FGBA
interacting particle system. -/
noncomputable def spatialGenerator {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) : Matrix (SiteConfig N) (SiteConfig N) ℝ :=
  jumpRateMatrix (spatialOffDiagRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG)

theorem spatialGenerator_def {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) :
    spatialGenerator φG φA βF βG μ q γ ΦG ΦF r WF WB WG =
      jumpRateMatrix (spatialOffDiagRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG) := by rfl

theorem isMarkovGenerator_spatialGenerator {N : ℕ} {Pos : Type*}
    {φG φA βF βG μ q γ : ℝ} (hφG : 0 ≤ φG) (hφA : 0 ≤ φA) (hβF : 0 ≤ βF) (hβG : 0 ≤ βG)
    (hμ : 0 ≤ μ) (hq : 0 ≤ q) (hγ : 0 ≤ γ) {ΦG ΦF : ℝ → ℝ}
    (hΦG : ∀ u, 0 ≤ u → 0 ≤ ΦG u) (hΦF : ∀ u, 0 ≤ u → 0 ≤ ΦF u)
    (r : Fin N → Pos) {WF WB WG : Pos → Pos → ℝ}
    (hWF : ∀ u v, 0 ≤ WF u v) (hWB : ∀ u v, 0 ≤ WB u v) (hWG : ∀ u v, 0 ≤ WG u v) :
    (spatialGenerator φG φA βF βG μ q γ ΦG ΦF r WF WB WG).IsMarkovGenerator :=
  (Matrix.isMarkovGenerator_jumpRateMatrix_iff _).mpr
    (hasNonnegOffDiag_spatialOffDiagRate hφG hφA hβF hβG hμ hq hγ hΦG hΦF r hWF hWB hWG)

/-- Specialization of `isMarkovGenerator_spatialGenerator` to periodic Gaussian spreading kernels
on `TorusSquare L`. -/
theorem isMarkovGenerator_spatialGenerator_periodicGaussian {N : ℕ} {L σF σB σG : ℝ}
    {φG φA βF βG μ q γ : ℝ} (hφG : 0 ≤ φG) (hφA : 0 ≤ φA) (hβF : 0 ≤ βF) (hβG : 0 ≤ βG)
    (hμ : 0 ≤ μ) (hq : 0 ≤ q) (hγ : 0 ≤ γ) {ΦG ΦF : ℝ → ℝ}
    (hΦG : ∀ u, 0 ≤ u → 0 ≤ ΦG u) (hΦF : ∀ u, 0 ≤ u → 0 ≤ ΦF u) (r : Fin N → TorusSquare L) :
    (spatialGenerator φG φA βF βG μ q γ ΦG ΦF r
      (periodicGaussianKernel L σF) (periodicGaussianKernel L σB)
      (periodicGaussianKernel L σG)).IsMarkovGenerator :=
  isMarkovGenerator_spatialGenerator hφG hφA hβF hβG hμ hq hγ hΦG hΦF r
    (periodicGaussianKernel_nonneg L σF) (periodicGaussianKernel_nonneg L σB)
    (periodicGaussianKernel_nonneg L σG)

/-- Off-diagonal entry of `spatialGenerator` at a single-site flip `Function.update x i c`
with `c ≠ x i`. -/
theorem spatialGenerator_singleFlip_eq {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) (x : SiteConfig N) (i : Fin N) {c : LandCover} (hc : c ≠ x i) :
    spatialGenerator φG φA βF βG μ q γ ΦG ΦF r WF WB WG x (Function.update x i c) =
      singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x i (x i) c := by
  have hne : x ≠ Function.update x i c := fun h ↦ hc (by
    have h1 := congrFun h i
    simp at h1
    exact h1.symm)
  rw [spatialGenerator_def, jumpRateMatrix_of_ne _ hne, spatialOffDiagRate_def]
  rw [Finset.sum_eq_single i]
  · simp [hc]
  · intro j _ hji
    have hj : Function.update x i c j = x j := Function.update_of_ne hji c x
    simp [hj]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-! ### 2. Uniformized Continuous-Time Markov Jump Process Witness -/

/-- For any `N : ℕ`, any Markov generator `Q` on `SiteConfig N` and initial probability measure
`ν` admit a genuine right-constant `IsMarkovJumpProcess` on `(ℕ → ℝ) × (ℕ → SiteConfig N)`. -/
theorem exists_isMarkovJumpProcess_spatialFGBA {N : ℕ}
    {Q : Matrix (SiteConfig N) (SiteConfig N) ℝ} (hQ : Q.IsMarkovGenerator)
    (ν : Measure (SiteConfig N)) [IsProbabilityMeasure ν] :
    ∃ (P : Measure ((ℕ → ℝ) × (ℕ → SiteConfig N)))
      (X : ℝ≥0 → (ℕ → ℝ) × (ℕ → SiteConfig N) → SiteConfig N),
      IsMarkovJumpProcess P X ν Q := by
  let Λ : ℝ := Matrix.maxDepartureRate Q + 1
  have hΛ : 0 < Λ := by linarith [Matrix.maxDepartureRate_nonneg hQ.isMetzler]
  have hbound : ∀ x : SiteConfig N, Q.departureRate x ≤ Λ := fun x ↦ by
    linarith [Matrix.departureRate_le_maxDepartureRate Q x]
  let U : Matrix.rowStochastic ℝ≥0 (SiteConfig N) := Matrix.uniformizedRowStochastic hQ hΛ hbound
  have : IsProbabilityMeasure (expMeasure Λ) := isProbabilityMeasure_expMeasure hΛ
  let μE : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ expMeasure Λ)
  let μY : Measure (ℕ → SiteConfig N) :=
    TauCeti.Probability.markovChainLaw ν (Matrix.rowStochastic.toKernel U)
  let X : ℝ≥0 → (ℕ → ℝ) × (ℕ → SiteConfig N) → SiteConfig N :=
    uniformizedJumpProcess (fun n ω ↦ ω.2 n)
      (TauCeti.Probability.renewalCountNat (fun n ω ↦ Real.toNNReal (ω.1 n)))
  let E : ℕ → ((ℕ → ℝ) × (ℕ → SiteConfig N)) → ℝ≥0 := fun n ω ↦ Real.toNNReal (ω.1 n)
  have hE_indep : iIndepFun E (μE.prod μY) := by
    have hi := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ expMeasure Λ)
      (X := fun (_ : ℕ) (x : ℝ) ↦ x) fun _ ↦ measurable_id).comp
      (fun _ ↦ Real.toNNReal) (fun _ ↦ measurable_real_toNNReal)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
    intro S sets hS
    have hpre (n : ℕ) :
        E n ⁻¹' sets n = ((fun w : ℕ → ℝ ↦ Real.toNNReal (w n)) ⁻¹' sets n) ×ˢ Set.univ := by
      ext ω; simp [E]
    have hinter : (⋂ i ∈ S, E i ⁻¹' sets i) =
        (⋂ i ∈ S, (fun w : ℕ → ℝ ↦ Real.toNNReal (w i)) ⁻¹' sets i) ×ˢ Set.univ := by
      ext ω; simp [E]
    rw [hinter, Measure.prod_prod, measure_univ, mul_one]
    have hset : (⋂ i ∈ S, (fun w : ℕ → ℝ ↦ Real.toNNReal (w i)) ⁻¹' sets i) =
        ⋂ i ∈ S, (Real.toNNReal ∘ fun ω : ℕ → ℝ ↦ ω i) ⁻¹' sets i := rfl
    dsimp only [μE]; rw [hset, hi S fun i hiS ↦ hS i hiS]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hpre i, Measure.prod_prod, measure_univ, mul_one]; rfl
  have hE_law : ∀ n, HasLaw (fun ω ↦ (E n ω : ℝ)) (expMeasure Λ) (μE.prod μY) := fun n ↦ by
    have hcoord : HasLaw (fun ω : (ℕ → ℝ) × (ℕ → SiteConfig N) ↦ ω.1 n)
        (expMeasure Λ) (μE.prod μY) :=
      ⟨((measurable_pi_apply n).comp measurable_fst).aemeasurable, by
        rw [← Function.comp_def (fun w : ℕ → ℝ ↦ w n) Prod.fst,
          ← Measure.map_map (measurable_pi_apply n) measurable_fst, measurePreserving_fst.map_eq,
          Measure.infinitePi_map_eval]⟩
    refine hcoord.congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hcoord] with ω hω
    simpa [E] using (Real.coe_toNNReal (ω.1 n) hω.le).symm
  refine ⟨μE.prod μY, X, ?_⟩
  exact isMarkovJumpProcess_uniformized_of_expMeasure hQ ‹IsProbabilityMeasure ν› hΛ hbound
    (fun n ↦ (measurable_pi_apply n).comp measurable_snd)
    (by convert (measurePreserving_snd (μ := μE) (ν := μY)).hasLaw)
    (fun n ↦ measurable_real_toNNReal.comp ((measurable_pi_apply n).comp measurable_fst))
    hE_indep hE_law (indepFun_prod
      (measurable_pi_iff.mpr fun n ↦ measurable_real_toNNReal.comp (measurable_pi_apply n))
      measurable_id)

/-! ### 3. Appendix C Isolated Transition Sojourn Laws -/

private theorem spatialOffDiagRate_eq_zero_of_ne_update {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) (x y : SiteConfig N)
    (h : ∀ i : Fin N, ∀ c : LandCover, c ≠ x i → y ≠ Function.update x i c) :
    spatialOffDiagRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x y = 0 := by
  rw [spatialOffDiagRate_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  split_ifs with hcond
  · exact False.elim (h i (y i) hcond.2 hcond.1)
  · rfl

private theorem spatialGenerator_diag_eq_neg_sum {N : ℕ} {Pos : Type*}
    (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ) (r : Fin N → Pos)
    (WF WB WG : Pos → Pos → ℝ) (x : SiteConfig N) :
    spatialGenerator φG φA βF βG μ q γ ΦG ΦF r WF WB WG x x =
      -∑ i : Fin N, ∑ c ∈ Finset.univ.erase (x i),
        singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x i (x i) c := by
  rw [spatialGenerator_def, jumpRateMatrix_diag]
  congr 1
  let S : Finset ((_ : Fin N) × LandCover) :=
    Finset.univ.sigma fun i : Fin N ↦ Finset.univ.erase (x i)
  let f : ((_ : Fin N) × LandCover) → SiteConfig N := fun p ↦ Function.update x p.1 p.2
  have hf_mem : ∀ p ∈ S, f p ∈ Finset.univ.erase x := by
    intro ⟨i, c⟩ hp
    have hc : c ≠ x i := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp).2).1
    exact Finset.mem_erase.mpr ⟨fun h ↦ hc (by simpa [f] using congrFun h i), Finset.mem_univ _⟩
  have hf_inj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, f p₁ = f p₂ → p₁ = p₂ := by
    rintro ⟨i₁, c₁⟩ hp₁ ⟨i₂, c₂⟩ hp₂ heq
    have hc₁ : c₁ ≠ x i₁ := (Finset.mem_erase.mp (Finset.mem_sigma.mp hp₁).2).1
    have hi : i₁ = i₂ := by
      by_contra hne
      have h1 := congrFun heq i₁
      simp only [f, Function.update_of_ne hne, Function.update_self] at h1
      exact hc₁ h1
    subst hi
    have hc : c₁ = c₂ := by simpa [f] using congrFun heq i₁
    subst hc
    rfl
  have hsum :
      ∑ z ∈ Finset.univ.erase x, spatialOffDiagRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x z =
        ∑ p ∈ S,
          spatialOffDiagRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG x (f p) := by
    refine (Finset.sum_subset (Finset.image_subset_iff.mpr hf_mem) ?_).symm.trans ?_
    · intro z _ hnot
      refine spatialOffDiagRate_eq_zero_of_ne_update φG φA βF βG μ q γ ΦG ΦF r WF WB WG x z ?_
      intro i c hc hzu
      have hpS : (⟨i, c⟩ : (_ : Fin N) × LandCover) ∈ S :=
        Finset.mem_sigma.mpr ⟨Finset.mem_univ i, Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩⟩
      exact hnot (Finset.mem_image.mpr ⟨⟨i, c⟩, hpS, hzu.symm⟩)
    · rw [Finset.sum_image hf_inj]
  rw [hsum, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c hc ↦ ?_
  have hc' : c ≠ x i := (Finset.mem_erase.mp hc).1
  have h1 := spatialGenerator_singleFlip_eq φG φA βF βG μ q γ ΦG ΦF r WF WB WG x i hc'
  have hne : x ≠ Function.update x i c := fun h ↦ hc' (by
    have h2 := congrFun h i
    simp at h2
    exact h2.symm)
  rwa [spatialGenerator_def, jumpRateMatrix_of_ne _ hne] at h1

/-- Appendix C.1 (`app.testing`): for the homogeneous burning state `fun _ ↦ .burning`, every
site can only quench to `.ash` at rate `q`, so the diagonal rate is `-((N : ℝ) * q)` and the
first-sojourn holding probability on `[0, t]` equals `exp (-((N : ℝ) * q) * t)`. -/
theorem sojourn_allBurning_eq_exp {N : ℕ} {Pos : Type*} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → SiteConfig N}
    {φG φA βF βG μ q γ : ℝ} {ΦG ΦF : ℝ → ℝ} {r : Fin N → Pos} {WF WB WG : Pos → Pos → ℝ}
    (hX : IsMarkovJumpProcess P X (Measure.dirac (fun _ : Fin N ↦ LandCover.burning))
      (spatialGenerator φG φA βF βG μ q γ ΦG ΦF r WF WB WG)) (t : ℝ≥0) :
    P {ω | ∀ s ∈ Set.Icc (0 : ℝ≥0) t, X s ω = fun _ ↦ .burning} =
      ENNReal.ofReal (Real.exp (-((N : ℝ) * q) * (t : ℝ))) := by
  rw [hX.prob_forall_mem_Icc_eq_exp_diag t, spatialGenerator_diag_eq_neg_sum]
  have hsite (i : Fin N) :
      ∑ c ∈ Finset.univ.erase (LandCover.burning),
        singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG
          (fun _ ↦ .burning) i .burning c = q := by
    have huniv : (Finset.univ : Finset LandCover) = {.forest, .grass, .burning, .ash} := rfl
    rw [huniv]
    have herase : ({LandCover.forest, .grass, .burning, .ash} : Finset LandCover).erase .burning =
        {.forest, .grass, .ash} := by decide
    rw [herase, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp [singleSiteFlipRate_def]
  simp_rw [hsite]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf

/-- Appendix C.1 (`app.testing`): for the homogeneous ash state `fun _ ↦ .ash`, every site can
only regrow to `.grass` at rate `γ`, giving first-sojourn holding probability
`exp (-((N : ℝ) * γ) * t)`. -/
theorem sojourn_allAsh_eq_exp {N : ℕ} {Pos : Type*} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → SiteConfig N}
    {φG φA βF βG μ q γ : ℝ} {ΦG ΦF : ℝ → ℝ}
    {r : Fin N → Pos} {WF WB WG : Pos → Pos → ℝ}
    (hX : IsMarkovJumpProcess P X (Measure.dirac (fun _ : Fin N ↦ LandCover.ash))
      (spatialGenerator φG φA βF βG μ q γ ΦG ΦF r WF WB WG)) (t : ℝ≥0) :
    P {ω | ∀ s ∈ Set.Icc (0 : ℝ≥0) t, X s ω = fun _ ↦ .ash} =
      ENNReal.ofReal (Real.exp (-((N : ℝ) * γ) * (t : ℝ))) := by
  rw [hX.prob_forall_mem_Icc_eq_exp_diag t, spatialGenerator_diag_eq_neg_sum]
  have hsite (i : Fin N) :
      ∑ c ∈ Finset.univ.erase (LandCover.ash),
        singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG
          (fun _ ↦ .ash) i .ash c = γ := by
    have huniv : (Finset.univ : Finset LandCover) = {.forest, .grass, .burning, .ash} := rfl
    rw [huniv]
    have herase : ({LandCover.forest, .grass, .burning, .ash} : Finset LandCover).erase .ash =
        {.forest, .grass, .burning} := by decide
    rw [herase, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp [singleSiteFlipRate_def]
  simp_rw [hsite]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf

/-- Appendix C.1 (`app.testing`): for the homogeneous forest state `fun _ ↦ .forest` with
`ΦF 0 = 0` (e.g. `f₀ = f₁ = 0`), every site can only transition to `.grass` at rate `μ`,
giving first-sojourn holding probability `exp (-((N : ℝ) * μ) * t)`. -/
theorem sojourn_allForest_eq_exp {N : ℕ} {Pos : Type*} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → SiteConfig N}
    {φG φA βF βG μ q γ : ℝ} {ΦG ΦF : ℝ → ℝ} (hΦF0 : ΦF 0 = 0)
    {r : Fin N → Pos} {WF WB WG : Pos → Pos → ℝ}
    (hX : IsMarkovJumpProcess P X (Measure.dirac (fun _ : Fin N ↦ LandCover.forest))
      (spatialGenerator φG φA βF βG μ q γ ΦG ΦF r WF WB WG)) (t : ℝ≥0) :
    P {ω | ∀ s ∈ Set.Icc (0 : ℝ≥0) t, X s ω = fun _ ↦ .forest} =
      ENNReal.ofReal (Real.exp (-((N : ℝ) * μ) * (t : ℝ))) := by
  rw [hX.prob_forall_mem_Icc_eq_exp_diag t, spatialGenerator_diag_eq_neg_sum]
  have hsite (i : Fin N) :
      ∑ c ∈ Finset.univ.erase (LandCover.forest),
        singleSiteFlipRate φG φA βF βG μ q γ ΦG ΦF r WF WB WG
          (fun _ ↦ .forest) i .forest c = μ := by
    have huniv : (Finset.univ : Finset LandCover) = {.forest, .grass, .burning, .ash} := rfl
    rw [huniv]
    have herase : ({LandCover.forest, .grass, .burning, .ash} : Finset LandCover).erase .forest =
        {.grass, .burning, .ash} := by decide
    rw [herase, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp [singleSiteFlipRate_def, hΦF0]
  simp_rw [hsite]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf

/-! ### 4. Spatial Mean-Field IDE and Uniform-Kernel Reduction -/

/-- Right-hand side of the spatial mean-field integro-differential equation `\eqref{eq.spatial_MF}`
at location `r ∈ Ω` for kernels `WF, WB, WG` and spatial density fields `F, G, B, A`. -/
noncomputable def spatialMeanFieldRHS (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (WF WB WG : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (F G B A : (ℝ × ℝ) → ℝ) (r : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let convF := ∫ r' in Ω, WF r r' * F r'
  let convB := ∫ r' in Ω, WB r r' * B r'
  let convG := ∫ r' in Ω, WG r r' * G r'
  WithLp.toLp 2 fun i : Fin 4 ↦
    match i with
    | 0 => (φG * G r + φA * A r) * convF - βF * convB * F r - ΦF convG * F r - μ * F r
    | 1 => γ * A r + μ * F r - φG * convF * G r - ΦG convG * G r - βG * convB * G r
    | 2 => ΦG convG * G r + ΦF convG * F r + (βG * G r + βF * F r) * convB - q * B r
    | 3 => q * B r - γ * A r - φA * convF * A r

theorem spatialMeanFieldRHS_def (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (WF WB WG : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (F G B A : (ℝ × ℝ) → ℝ) (r : ℝ × ℝ) :
    spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG F G B A r =
      WithLp.toLp 2
        ![(φG * G r + φA * A r) * (∫ r' in Ω, WF r r' * F r') -
            βF * (∫ r' in Ω, WB r r' * B r') * F r -
            ΦF (∫ r' in Ω, WG r r' * G r') * F r - μ * F r,
          γ * A r + μ * F r - φG * (∫ r' in Ω, WF r r' * F r') * G r -
            ΦG (∫ r' in Ω, WG r r' * G r') * G r -
            βG * (∫ r' in Ω, WB r r' * B r') * G r,
          ΦG (∫ r' in Ω, WG r r' * G r') * G r + ΦF (∫ r' in Ω, WG r r' * G r') * F r +
            (βG * G r + βF * F r) * (∫ r' in Ω, WB r r' * B r') - q * B r,
          q * B r - γ * A r - φA * (∫ r' in Ω, WF r r' * F r') * A r] := by
  ext i; fin_cases i <;> rfl

@[simp] theorem spatialMeanFieldRHS_zero (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (WF WB WG : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (F G B A : (ℝ × ℝ) → ℝ) (r : ℝ × ℝ) :
    spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG F G B A r 0 =
      (φG * G r + φA * A r) * (∫ r' in Ω, WF r r' * F r') -
        βF * (∫ r' in Ω, WB r r' * B r') * F r -
        ΦF (∫ r' in Ω, WG r r' * G r') * F r - μ * F r := by rfl

@[simp] theorem spatialMeanFieldRHS_one (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (WF WB WG : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (F G B A : (ℝ × ℝ) → ℝ) (r : ℝ × ℝ) :
    spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG F G B A r 1 =
      γ * A r + μ * F r - φG * (∫ r' in Ω, WF r r' * F r') * G r -
        ΦG (∫ r' in Ω, WG r r' * G r') * G r -
        βG * (∫ r' in Ω, WB r r' * B r') * G r := by rfl

@[simp] theorem spatialMeanFieldRHS_two (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (WF WB WG : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (F G B A : (ℝ × ℝ) → ℝ) (r : ℝ × ℝ) :
    spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG F G B A r 2 =
      ΦG (∫ r' in Ω, WG r r' * G r') * G r + ΦF (∫ r' in Ω, WG r r' * G r') * F r +
        (βG * G r + βF * F r) * (∫ r' in Ω, WB r r' * B r') - q * B r := by rfl

@[simp] theorem spatialMeanFieldRHS_three (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (WF WB WG : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (F G B A : (ℝ × ℝ) → ℝ) (r : ℝ × ℝ) :
    spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG F G B A r 3 =
      q * B r - γ * A r - φA * (∫ r' in Ω, WF r r' * F r') * A r := by rfl

/-- Pointwise mass conservation for `spatialMeanFieldRHS`: the four rate components sum to `0`
at every `r ∈ Ω` for arbitrary spreading kernels. -/
theorem spatialMeanFieldRHS_sum_eq_zero (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (WF WB WG : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (F G B A : (ℝ × ℝ) → ℝ) (r : ℝ × ℝ) :
    ∑ i : Fin 4, spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG F G B A r i = 0 := by
  rw [Fin.sum_univ_four, spatialMeanFieldRHS_zero, spatialMeanFieldRHS_one,
    spatialMeanFieldRHS_two, spatialMeanFieldRHS_three]
  ring

/-- Spatially homogeneous reduction: if `F, G, B, A` are constant on `Ω` and each kernel integrates
to `1` over `Ω`, then `spatialMeanFieldRHS` coincides with `mfField4`. -/
theorem spatialMeanFieldRHS_of_spatiallyHomogeneous (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ)
    {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω) {WF WB WG : (ℝ × ℝ) → (ℝ × ℝ) → ℝ}
    {F G B A : (ℝ × ℝ) → ℝ} {F₀ G₀ B₀ A₀ : ℝ}
    (hF : EqOn F (fun _ ↦ F₀) Ω) (hG : EqOn G (fun _ ↦ G₀) Ω)
    (hB : EqOn B (fun _ ↦ B₀) Ω) (hA : EqOn A (fun _ ↦ A₀) Ω)
    {r : ℝ × ℝ} (hr : r ∈ Ω)
    (hWF : ∫ r' in Ω, WF r r' = 1) (hWB : ∫ r' in Ω, WB r r' = 1)
    (hWG : ∫ r' in Ω, WG r r' = 1) :
    spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG F G B A r =
      mfField4 φG φA βF βG μ q γ ΦG ΦF (WithLp.toLp 2 ![F₀, G₀, B₀, A₀]) := by
  have hcF : (∫ r' in Ω, WF r r' * F r') = F₀ := by
    rw [setIntegral_congr_fun hΩ_meas fun r' hr' ↦ by rw [hF hr'], integral_mul_const, hWF, one_mul]
  have hcB : (∫ r' in Ω, WB r r' * B r') = B₀ := by
    rw [setIntegral_congr_fun hΩ_meas fun r' hr' ↦ by rw [hB hr'], integral_mul_const, hWB, one_mul]
  have hcG : (∫ r' in Ω, WG r r' * G r') = G₀ := by
    rw [setIntegral_congr_fun hΩ_meas fun r' hr' ↦ by rw [hG hr'], integral_mul_const, hWG, one_mul]
  ext i
  fin_cases i <;>
    simp [spatialMeanFieldRHS_zero, spatialMeanFieldRHS_one, spatialMeanFieldRHS_two,
      spatialMeanFieldRHS_three, hcF, hcB, hcG, hF hr, hG hr, hB hr, hA hr]

/-- ODE form of `spatialMeanFieldRHS_of_spatiallyHomogeneous`: a spatially homogeneous solution
`(F₀(t), G₀(t), B₀(t), A₀(t))` of the spatial mean-field IDE on `Ω` with normalized kernels
satisfies `HasDerivAt ... (mfField4 ...)`. -/
theorem isMeanFieldODE_of_spatiallyHomogeneous (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ)
    {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω) {WF WB WG : (ℝ × ℝ) → (ℝ × ℝ) → ℝ}
    {F G B A : (ℝ × ℝ) → ℝ → ℝ} {X₀ : ℝ → EuclideanSpace ℝ (Fin 4)} {t₀ : ℝ}
    (hF : EqOn (fun r ↦ F r t₀) (fun _ ↦ X₀ t₀ 0) Ω)
    (hG : EqOn (fun r ↦ G r t₀) (fun _ ↦ X₀ t₀ 1) Ω)
    (hB : EqOn (fun r ↦ B r t₀) (fun _ ↦ X₀ t₀ 2) Ω)
    (hA : EqOn (fun r ↦ A r t₀) (fun _ ↦ X₀ t₀ 3) Ω)
    {r : ℝ × ℝ} (hr : r ∈ Ω)
    (hWF : ∫ r' in Ω, WF r r' = 1) (hWB : ∫ r' in Ω, WB r r' = 1)
    (hWG : ∫ r' in Ω, WG r r' = 1)
    (hODE : HasDerivAt X₀ (spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG
      (fun r' ↦ F r' t₀) (fun r' ↦ G r' t₀) (fun r' ↦ B r' t₀) (fun r' ↦ A r' t₀) r) t₀) :
    HasDerivAt X₀ (mfField4 φG φA βF βG μ q γ ΦG ΦF (X₀ t₀)) t₀ := by
  have hvec : WithLp.toLp 2 ![X₀ t₀ 0, X₀ t₀ 1, X₀ t₀ 2, X₀ t₀ 3] = X₀ t₀ := by
    ext i; fin_cases i <;> rfl
  rwa [spatialMeanFieldRHS_of_spatiallyHomogeneous φG φA βF βG μ q γ ΦG ΦF hΩ_meas
    hF hG hB hA hr hWF hWB hWG, hvec] at hODE

private lemma setIntegral_linComb4 {Ω : Set (ℝ × ℝ)} {F G B A : (ℝ × ℝ) → ℝ}
    (hF : IntegrableOn F Ω) (hG : IntegrableOn G Ω)
    (hB : IntegrableOn B Ω) (hA : IntegrableOn A Ω) (a b c d : ℝ) :
    (∫ r in Ω, (a * F r + b * G r + c * B r + d * A r)) =
      a * (∫ r in Ω, F r) + b * (∫ r in Ω, G r) + c * (∫ r in Ω, B r) + d * (∫ r in Ω, A r) := by
  have h1 := integral_add (((hF.const_mul a).add (hG.const_mul b)).add (hB.const_mul c))
    (hA.const_mul d)
  have h2 := integral_add ((hF.const_mul a).add (hG.const_mul b)) (hB.const_mul c)
  have h3 := integral_add (hF.const_mul a) (hG.const_mul b)
  simp only [Pi.add_apply, integral_const_mul] at h1 h2 h3
  linarith

/-- Uniform-kernel mean-field reduction (`\eqref{eq.spatial_MF}` → `\eqref{eqn:mf}`): when
`WF = WB = WG ≡ (volume.real Ω)⁻¹` on a finite-measure domain `Ω` with `0 < volume.real Ω`,
the spatial averages `(F̄, Ḡ, B̄, Ā)` of any integrable solution satisfying Leibniz differentiation
under `∫ r in Ω, ...` satisfy `HasDerivAt ... (mfField4 ...)` and `F̄ + Ḡ + B̄ + Ā = 1`, even
when the underlying spatial densities `F, G, B, A` are spatially inhomogeneous. -/
theorem isMeanFieldODE_of_uniformKernel (φG φA βF βG μ q γ : ℝ) (ΦG ΦF : ℝ → ℝ)
    {Ω : Set (ℝ × ℝ)} (hΩ_meas : MeasurableSet Ω) (hΩ_pos : 0 < volume.real Ω)
    {WF WB WG : (ℝ × ℝ) → (ℝ × ℝ) → ℝ}
    (hWF : ∀ r ∈ Ω, EqOn (WF r) (fun _ ↦ (volume.real Ω)⁻¹) Ω)
    (hWB : ∀ r ∈ Ω, EqOn (WB r) (fun _ ↦ (volume.real Ω)⁻¹) Ω)
    (hWG : ∀ r ∈ Ω, EqOn (WG r) (fun _ ↦ (volume.real Ω)⁻¹) Ω)
    {F G B A : (ℝ × ℝ) → ℝ → ℝ} {t₀ : ℝ}
    (hF_int : IntegrableOn (fun r ↦ F r t₀) Ω) (hG_int : IntegrableOn (fun r ↦ G r t₀) Ω)
    (hB_int : IntegrableOn (fun r ↦ B r t₀) Ω) (hA_int : IntegrableOn (fun r ↦ A r t₀) Ω)
    (hsum1 : ∀ r ∈ Ω, F r t₀ + G r t₀ + B r t₀ + A r t₀ = 1)
    (hF_deriv : HasDerivAt (fun t ↦ ∫ r in Ω, F r t)
      (∫ r in Ω, spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG
        (fun r' ↦ F r' t₀) (fun r' ↦ G r' t₀) (fun r' ↦ B r' t₀) (fun r' ↦ A r' t₀) r 0) t₀)
    (hG_deriv : HasDerivAt (fun t ↦ ∫ r in Ω, G r t)
      (∫ r in Ω, spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG
        (fun r' ↦ F r' t₀) (fun r' ↦ G r' t₀) (fun r' ↦ B r' t₀) (fun r' ↦ A r' t₀) r 1) t₀)
    (hB_deriv : HasDerivAt (fun t ↦ ∫ r in Ω, B r t)
      (∫ r in Ω, spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG
        (fun r' ↦ F r' t₀) (fun r' ↦ G r' t₀) (fun r' ↦ B r' t₀) (fun r' ↦ A r' t₀) r 2) t₀)
    (hA_deriv : HasDerivAt (fun t ↦ ∫ r in Ω, A r t)
      (∫ r in Ω, spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG
        (fun r' ↦ F r' t₀) (fun r' ↦ G r' t₀) (fun r' ↦ B r' t₀) (fun r' ↦ A r' t₀) r 3) t₀) :
    let Xbar : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦
      WithLp.toLp 2 fun i : Fin 4 ↦
        match i with
        | 0 => (volume.real Ω)⁻¹ * ∫ r in Ω, F r t
        | 1 => (volume.real Ω)⁻¹ * ∫ r in Ω, G r t
        | 2 => (volume.real Ω)⁻¹ * ∫ r in Ω, B r t
        | 3 => (volume.real Ω)⁻¹ * ∫ r in Ω, A r t
    HasDerivAt Xbar (mfField4 φG φA βF βG μ q γ ΦG ΦF (Xbar t₀)) t₀ ∧
      Xbar t₀ 0 + Xbar t₀ 1 + Xbar t₀ 2 + Xbar t₀ 3 = 1 := by
  intro Xbar
  set c : ℝ := (volume.real Ω)⁻¹
  set Fbar : ℝ := c * ∫ r in Ω, F r t₀
  set Gbar : ℝ := c * ∫ r in Ω, G r t₀
  set Bbar : ℝ := c * ∫ r in Ω, B r t₀
  set Abar : ℝ := c * ∫ r in Ω, A r t₀
  have hcF (r : ℝ × ℝ) (hr : r ∈ Ω) : (∫ r' in Ω, WF r r' * F r' t₀) = Fbar := by
    rw [setIntegral_congr_fun hΩ_meas fun r' hr' ↦ by rw [hWF r hr hr'], integral_const_mul]
  have hcB (r : ℝ × ℝ) (hr : r ∈ Ω) : (∫ r' in Ω, WB r r' * B r' t₀) = Bbar := by
    rw [setIntegral_congr_fun hΩ_meas fun r' hr' ↦ by rw [hWB r hr hr'], integral_const_mul]
  have hcG (r : ℝ × ℝ) (hr : r ∈ Ω) : (∫ r' in Ω, WG r r' * G r' t₀) = Gbar := by
    rw [setIntegral_congr_fun hΩ_meas fun r' hr' ↦ by rw [hWG r hr hr'], integral_const_mul]
  have h0 :
      c * (∫ r in Ω, spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG
        (fun r' ↦ F r' t₀) (fun r' ↦ G r' t₀) (fun r' ↦ B r' t₀) (fun r' ↦ A r' t₀) r 0) =
      mfField4 φG φA βF βG μ q γ ΦG ΦF (Xbar t₀) 0 := by
    have hcongr :
        (∫ r in Ω, spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG
          (fun r' ↦ F r' t₀) (fun r' ↦ G r' t₀) (fun r' ↦ B r' t₀) (fun r' ↦ A r' t₀) r 0) =
        ∫ r in Ω, ((-(βF * Bbar + ΦF Gbar + μ)) * F r t₀ + (φG * Fbar) * G r t₀ +
          0 * B r t₀ + (φA * Fbar) * A r t₀) := by
      refine setIntegral_congr_fun hΩ_meas fun r hr ↦ ?_
      rw [spatialMeanFieldRHS_zero, hcF r hr, hcB r hr, hcG r hr]; ring
    rw [hcongr, setIntegral_linComb4 hF_int hG_int hB_int hA_int, mfField4_zero]
    change c * ((-(βF * Bbar + ΦF Gbar + μ)) * (∫ r in Ω, F r t₀) +
        (φG * Fbar) * (∫ r in Ω, G r t₀) + 0 * (∫ r in Ω, B r t₀) +
        (φA * Fbar) * (∫ r in Ω, A r t₀)) =
      (φG * Gbar + φA * Abar) * Fbar - βF * Bbar * Fbar - ΦF Gbar * Fbar - μ * Fbar
    dsimp only [Fbar, Gbar, Bbar, Abar, c]; ring
  have h1 :
      c * (∫ r in Ω, spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG
        (fun r' ↦ F r' t₀) (fun r' ↦ G r' t₀) (fun r' ↦ B r' t₀) (fun r' ↦ A r' t₀) r 1) =
      mfField4 φG φA βF βG μ q γ ΦG ΦF (Xbar t₀) 1 := by
    have hcongr :
        (∫ r in Ω, spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG
          (fun r' ↦ F r' t₀) (fun r' ↦ G r' t₀) (fun r' ↦ B r' t₀) (fun r' ↦ A r' t₀) r 1) =
        ∫ r in Ω, (μ * F r t₀ + (-(φG * Fbar + ΦG Gbar + βG * Bbar)) * G r t₀ +
          0 * B r t₀ + γ * A r t₀) := by
      refine setIntegral_congr_fun hΩ_meas fun r hr ↦ ?_
      rw [spatialMeanFieldRHS_one, hcF r hr, hcB r hr, hcG r hr]; ring
    rw [hcongr, setIntegral_linComb4 hF_int hG_int hB_int hA_int, mfField4_one]
    change c * (μ * (∫ r in Ω, F r t₀) +
        (-(φG * Fbar + ΦG Gbar + βG * Bbar)) * (∫ r in Ω, G r t₀) +
        0 * (∫ r in Ω, B r t₀) + γ * (∫ r in Ω, A r t₀)) =
      γ * Abar + μ * Fbar - φG * Fbar * Gbar - ΦG Gbar * Gbar - βG * Bbar * Gbar
    dsimp only [Fbar, Gbar, Bbar, Abar, c]; ring
  have h2 :
      c * (∫ r in Ω, spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG
        (fun r' ↦ F r' t₀) (fun r' ↦ G r' t₀) (fun r' ↦ B r' t₀) (fun r' ↦ A r' t₀) r 2) =
      mfField4 φG φA βF βG μ q γ ΦG ΦF (Xbar t₀) 2 := by
    have hcongr :
        (∫ r in Ω, spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG
          (fun r' ↦ F r' t₀) (fun r' ↦ G r' t₀) (fun r' ↦ B r' t₀) (fun r' ↦ A r' t₀) r 2) =
        ∫ r in Ω, ((ΦF Gbar + βF * Bbar) * F r t₀ + (ΦG Gbar + βG * Bbar) * G r t₀ +
          (-q) * B r t₀ + 0 * A r t₀) := by
      refine setIntegral_congr_fun hΩ_meas fun r hr ↦ ?_
      rw [spatialMeanFieldRHS_two, hcB r hr, hcG r hr]; ring
    rw [hcongr, setIntegral_linComb4 hF_int hG_int hB_int hA_int, mfField4_two]
    change c * ((ΦF Gbar + βF * Bbar) * (∫ r in Ω, F r t₀) +
        (ΦG Gbar + βG * Bbar) * (∫ r in Ω, G r t₀) +
        (-q) * (∫ r in Ω, B r t₀) + 0 * (∫ r in Ω, A r t₀)) =
      ΦG Gbar * Gbar + ΦF Gbar * Fbar + (βG * Gbar + βF * Fbar) * Bbar - q * Bbar
    dsimp only [Fbar, Gbar, Bbar, c]; ring
  have h3 :
      c * (∫ r in Ω, spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG
        (fun r' ↦ F r' t₀) (fun r' ↦ G r' t₀) (fun r' ↦ B r' t₀) (fun r' ↦ A r' t₀) r 3) =
      mfField4 φG φA βF βG μ q γ ΦG ΦF (Xbar t₀) 3 := by
    have hcongr :
        (∫ r in Ω, spatialMeanFieldRHS φG φA βF βG μ q γ ΦG ΦF Ω WF WB WG
          (fun r' ↦ F r' t₀) (fun r' ↦ G r' t₀) (fun r' ↦ B r' t₀) (fun r' ↦ A r' t₀) r 3) =
        ∫ r in Ω, (0 * F r t₀ + 0 * G r t₀ + q * B r t₀ + (-(γ + φA * Fbar)) * A r t₀) := by
      refine setIntegral_congr_fun hΩ_meas fun r hr ↦ ?_
      rw [spatialMeanFieldRHS_three, hcF r hr]; ring
    rw [hcongr, setIntegral_linComb4 hF_int hG_int hB_int hA_int, mfField4_three]
    change c * (0 * (∫ r in Ω, F r t₀) + 0 * (∫ r in Ω, G r t₀) +
        q * (∫ r in Ω, B r t₀) + (-(γ + φA * Fbar)) * (∫ r in Ω, A r t₀)) =
      q * Bbar - γ * Abar - φA * Fbar * Abar
    dsimp only [Fbar, Bbar, Abar, c]; ring
  refine ⟨?_, ?_⟩
  · let e0 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
    let e1 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Pi.single 1 (1 : ℝ))
    let e2 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Pi.single 2 (1 : ℝ))
    let e3 : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Pi.single 3 (1 : ℝ))
    have hXbar_eq : Xbar = fun t ↦
        (c * ∫ r in Ω, F r t) • e0 + (c * ∫ r in Ω, G r t) • e1 +
        (c * ∫ r in Ω, B r t) • e2 + (c * ∫ r in Ω, A r t) • e3 := by
      ext t i
      fin_cases i <;> simp [Xbar, c, e0, e1, e2, e3]
    have hsum_deriv :=
      ((((hF_deriv.const_mul c).smul_const e0).add
        ((hG_deriv.const_mul c).smul_const e1)).add
        ((hB_deriv.const_mul c).smul_const e2)).add
        ((hA_deriv.const_mul c).smul_const e3)
    rw [hXbar_eq]
    refine hsum_deriv.congr_deriv ?_
    ext i
    fin_cases i
    · simpa [e0, e1, e2, e3] using h0
    · simpa [e0, e1, e2, e3] using h1
    · simpa [e0, e1, e2, e3] using h2
    · simpa [e0, e1, e2, e3] using h3
  · have hsum_int :
        (∫ r in Ω, (F r t₀ + G r t₀ + B r t₀ + A r t₀)) = volume.real Ω := by
      rw [setIntegral_congr_fun hΩ_meas hsum1]
      simp
    have hlin :
        (∫ r in Ω, F r t₀) + (∫ r in Ω, G r t₀) + (∫ r in Ω, B r t₀) + (∫ r in Ω, A r t₀) =
          ∫ r in Ω, (F r t₀ + G r t₀ + B r t₀ + A r t₀) := by
      have h := setIntegral_linComb4 hF_int hG_int hB_int hA_int 1 1 1 1
      simpa only [one_mul] using h.symm
    change Fbar + Gbar + Bbar + Abar = 1
    calc
      Fbar + Gbar + Bbar + Abar
        = (volume.real Ω)⁻¹ *
            ((∫ r in Ω, F r t₀) + (∫ r in Ω, G r t₀) + (∫ r in Ω, B r t₀) +
              (∫ r in Ω, A r t₀)) := by dsimp only [Fbar, Gbar, Bbar, Abar, c]; ring
      _ = (volume.real Ω)⁻¹ * volume.real Ω := by rw [hlin, hsum_int]
      _ = 1 := inv_mul_cancel₀ hΩ_pos.ne'

/-! ### 5. Steady-State Dichotomy for `mfField4` -/

/-- Along the `G → B → A → G` cycle of `mfField4`, any nonnegative equilibrium has `G = 0` if and
only if `B = 0` and `A = 0` (and in that case `F = 0` as well). -/
theorem mfField4_steadyState_eq_zero_iff (φG φA βF βG : ℝ) {μ q γ : ℝ}
    (hμ : 0 < μ) (hq : 0 < q) (hγ : 0 < γ)
    {ΦG ΦF : ℝ → ℝ} (hΦG : ∀ g, 0 < ΦG g) (hΦF : ∀ g, 0 ≤ ΦF g)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ ODE.nonnegOrthant (Fin 4))
    (heq : mfField4 φG φA βF βG μ q γ ΦG ΦF x = 0) :
    (x 1 = 0 ↔ x 2 = 0 ∧ x 3 = 0) ∧ (x 1 = 0 → x 0 = 0) := by
  have he1 : γ * x 3 + μ * x 0 - φG * x 0 * x 1 - ΦG (x 1) * x 1 - βG * x 2 * x 1 = 0 := by
    simpa [mfField4_one] using congrFun (congrArg WithLp.ofLp heq) 1
  have he2 : ΦG (x 1) * x 1 + ΦF (x 1) * x 0 + (βG * x 1 + βF * x 0) * x 2 - q * x 2 = 0 := by
    simpa [mfField4_two] using congrFun (congrArg WithLp.ofLp heq) 2
  have he3 : q * x 2 - γ * x 3 - φA * x 0 * x 3 = 0 := by
    simpa [mfField4_three] using congrFun (congrArg WithLp.ofLp heq) 3
  have hx0 : 0 ≤ x 0 := hx 0
  have hx1 : 0 ≤ x 1 := hx 1
  have hx2 : 0 ≤ x 2 := hx 2
  have hx3 : 0 ≤ x 3 := hx 3
  have hG_imp : x 1 = 0 → x 0 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
    intro hG0
    rw [hG0] at he1
    have hsum1 : γ * x 3 + μ * x 0 = 0 := by linarith
    have hA0 : x 3 = 0 := by
      have hle : γ * x 3 ≤ 0 := by linarith [mul_nonneg hμ.le hx0]
      exact le_antisymm (nonpos_of_mul_nonpos_right hle hγ) hx3
    have hF0 : x 0 = 0 := by
      have hle : μ * x 0 ≤ 0 := by linarith [mul_nonneg hγ.le hx3]
      exact le_antisymm (nonpos_of_mul_nonpos_right hle hμ) hx0
    rw [hA0] at he3
    have hB0 : x 2 = 0 := by
      have hqB : q * x 2 = 0 := by linarith
      exact (mul_eq_zero.mp hqB).resolve_left hq.ne'
    exact ⟨hF0, hB0, hA0⟩
  have hBA_imp : x 2 = 0 ∧ x 3 = 0 → x 1 = 0 := by
    rintro ⟨hB0, _⟩
    rw [hB0] at he2
    have hsum2 : ΦG (x 1) * x 1 + ΦF (x 1) * x 0 = 0 := by linarith
    have hle : ΦG (x 1) * x 1 ≤ 0 := by linarith [mul_nonneg (hΦF (x 1)) hx0]
    exact le_antisymm (nonpos_of_mul_nonpos_right hle (hΦG (x 1))) hx1
  exact ⟨⟨fun hG0 ↦ (hG_imp hG0).2, hBA_imp⟩, fun hG0 ↦ (hG_imp hG0).1⟩

/-- Steady-state classification on `ODE.massSimplex (Fin 4) 1`: under positive turnover rates
`μ, q, γ > 0` and positive grass flammability `ΦG > 0`, every equilibrium `x` on the unit simplex
has strictly positive grass, burning, and ash fractions (`x 1, x 2, x 3 > 0`) and is either a
grassland-burning-ash (GBA) equilibrium (`x 0 = 0`) or an interior forest-grass-burning-ash
(FGBA) equilibrium (`x 0 > 0`). -/
theorem mfField4_steadyState_classification (φG φA βF βG : ℝ) {μ q γ : ℝ}
    (hμ : 0 < μ) (hq : 0 < q) (hγ : 0 < γ)
    {ΦG ΦF : ℝ → ℝ} (hΦG : ∀ g, 0 < ΦG g) (hΦF : ∀ g, 0 ≤ ΦF g)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ ODE.massSimplex (Fin 4) 1)
    (heq : mfField4 φG φA βF βG μ q γ ΦG ΦF x = 0) :
    0 < x 1 ∧ 0 < x 2 ∧ 0 < x 3 ∧ (x 0 = 0 ∨ 0 < x 0) := by
  have hiff := mfField4_steadyState_eq_zero_iff φG φA βF βG hμ hq hγ hΦG hΦF hx.1 heq
  have hsum : x 0 + x 1 + x 2 + x 3 = 1 := by
    simpa [Fin.sum_univ_four, add_assoc] using hx.2
  have hG_ne : x 1 ≠ 0 := by
    intro hG0
    obtain ⟨hB0, hA0⟩ := hiff.1.mp hG0
    have hF0 := hiff.2 hG0
    linarith
  have hG_pos : 0 < x 1 := lt_of_le_of_ne (hx.1 1) hG_ne.symm
  have hB_pos : 0 < x 2 := by
    refine lt_of_le_of_ne (hx.1 2) (fun hB0 ↦ ?_)
    have he2 : ΦG (x 1) * x 1 + ΦF (x 1) * x 0 + (βG * x 1 + βF * x 0) * x 2 - q * x 2 = 0 := by
      simpa [mfField4_two] using congrFun (congrArg WithLp.ofLp heq) 2
    rw [hB0.symm] at he2
    have hpos : 0 < ΦG (x 1) * x 1 + ΦF (x 1) * x 0 :=
      add_pos_of_pos_of_nonneg (mul_pos (hΦG (x 1)) hG_pos) (mul_nonneg (hΦF (x 1)) (hx.1 0))
    linarith
  have hA_pos : 0 < x 3 := by
    refine lt_of_le_of_ne (hx.1 3) (fun hA0 ↦ ?_)
    have he3 : q * x 2 - γ * x 3 - φA * x 0 * x 3 = 0 := by
      simpa [mfField4_three] using congrFun (congrArg WithLp.ofLp heq) 3
    rw [hA0.symm] at he3
    have hpos : 0 < q * x 2 := mul_pos hq hB_pos
    linarith
  exact ⟨hG_pos, hB_pos, hA_pos, (eq_or_lt_of_le (hx.1 0)).imp Eq.symm id⟩

end Papers.arxiv_2505_01149
