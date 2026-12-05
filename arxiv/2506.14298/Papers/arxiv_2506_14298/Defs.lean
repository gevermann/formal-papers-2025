module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Zhaolin Wang, Yuanwei Liu,
   and Zhiguo Ding, "Capacity Characterization of Pinching-Antenna Systems", arXiv:2506.14298 (v1),
   https://arxiv.org/abs/2506.14298v1. Original paper copyright (c) 2025 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Positivity

/-!
# Pinching-Antenna Systems: System Model, Channels, and Uplink Capacity Regions (`arXiv:2506.14298`)

Foundational definitions and structural lemmas for the two-user pinching-antenna system (PASS)
served by a single pinched dielectric waveguide aligned along the $x$-axis at height $d$ and
$y$-coordinate $y_{\mathrm{p}}$, covering the 3D Euclidean geometry, free-space line-of-sight
and in-waveguide phase-shifted channels, feasible pinching beamformer sets $\mathcal{P}$ and
$\mathcal{P}_{\mathrm{spacing}}$, successive interference cancellation (SIC) decoding orders,
achievable per-user and sum-rate bounds, fixed-antenna vs. PASS capacity regions, and
rate-profile feasibility predicates.

## Main declarations

- `WaveguideConfig`, `WaveguideConfig.userX`, `WaveguideConfig.userY`,
  `WaveguideConfig.lateralDistSq`, `WaveguideConfig.IsAdmissible`, `benchConfig`,
  `asymBenchConfig` (in `Papers.arxiv_2506_14298`).
- `userLoc`, `waveguidePoint`, `WaveguideConfig.userVec`, `WaveguideConfig.feedVec`,
  `WaveguideConfig.pinchVec`, `WaveguideConfig.fixedVec`, `spatialChannel`, `inWaveguidePhase`,
  `effectiveChannel`, `fixedChannel` (in `Papers.arxiv_2506_14298`).
- `norm_sq_userVec_sub_pinchVec`, `norm_userVec_sub_pinchVec`,
  `norm_userVec_sub_pinchVec_pos`, `norm_pinchVec_sub_feedVec`, `normSq_spatialChannel`,
  `normSq_fixedChannel`, `normSq_effectiveChannel_single`, `effectiveChannel_comp_equiv`,
  `continuous_effectiveChannel`, `continuous_normSq_effectiveChannel`.
- `IsFeasibleBeamformer`, `IsSpacingFeasible`, `IsStrictFeasibleBeamformer`,
  `isCompact_isFeasibleBeamformer`, `nonempty_isFeasibleBeamformer`,
  `isCompact_isFeasibleBeamformer_single`, `exists_strictMono_perm_of_isFeasibleBeamformer`.
- `DecodingOrder`, `DecodingOrder.firstUser`, `DecodingOrder.secondUser`, `sicFirstRate`,
  `sicSecondRate`, `sicUserRate`, `perUserRate`, `sumRateBound`, `fixedPerUserRate`,
  `fixedSumRateBound`, `fixedCapacityRegion`, `uplinkSpecificCapacityRegion`,
  `uplinkCapacityRegion`, `cornerBox`, `IsRateProfileFeasible`, `IsSimplifiedRateProfileFeasible`.
- `sicFirstRate_add_sicSecondRate_eq_sumRateBound`, `cornerBox_subset_uplinkSpecificCapacityRegion`,
  `convex_uplinkSpecificCapacityRegion`, `isCompact_uplinkSpecificCapacityRegion`,
  `zero_mem_uplinkSpecificCapacityRegion`, `uplinkSpecificCapacityRegion_eq_convexHull_cornerBox`,
  `uplinkCapacityRegion_eq_strictMono`.

## Source correspondence

In `Manuscript.tex` (`arXiv:2506.14298v1`):
- Section II: `WaveguideConfig`, `userLoc`,
  `waveguidePoint`, `spatialChannel`, `inWaveguidePhase`, `effectiveChannel`, `fixedChannel`,
  `norm_pinchVec_sub_feedVec`.
- Section III-A: `DecodingOrder`, `sicFirstRate`,
  `sicSecondRate`, `sicUserRate`, `perUserRate`, `sumRateBound`, `fixedPerUserRate`,
  `fixedSumRateBound`, `fixedCapacityRegion`, `uplinkSpecificCapacityRegion`,
  `uplinkCapacityRegion`, `IsFeasibleBeamformer`, `IsSpacingFeasible`,
  `IsStrictFeasibleBeamformer`.
- Section III-B: `IsRateProfileFeasible`,
  `IsSimplifiedRateProfileFeasible`, `cornerBox`,
  `uplinkSpecificCapacityRegion_eq_convexHull_cornerBox`.
- Section III-C: `normSq_effectiveChannel_single`,
  `isCompact_isFeasibleBeamformer_single`.
- Section V:
  `benchConfig`, `asymBenchConfig`, `benchConfig_isAdmissible`, `asymBenchConfig_isAdmissible`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_14298

open scoped BigOperators

/-! ### System geometry, radio parameters, and benchmark configurations -/

/-- Pure-data configuration for a two-user pinching-antenna system (PASS) and a conventional
fixed-antenna reference on a single pinched waveguide along the $x$-axis. -/
@[ext] structure WaveguideConfig where
  /-- Free-space path-loss constant $\eta = c^2 / (16 \pi^2 f_{\mathrm{c}}^2)$. -/
  η : ℝ
  /-- Free-space wavenumber $k_0 = 2\pi / \lambda$. -/
  k₀ : ℝ
  /-- Guided wavelength $\lambda_{\mathrm{g}} = \lambda / n_{\mathrm{eff}}$ in the waveguide. -/
  lamG : ℝ
  /-- Vertical height $d$ of the waveguide above the user plane $z = 0$. -/
  d : ℝ
  /-- Constant $y$-coordinate $y_{\mathrm{p}}$ of the waveguide axis. -/
  yₚ : ℝ
  /-- Feed-point $x$-coordinate $q_0$ along the waveguide. -/
  q₀ : ℝ
  /-- Maximum deployment $x$-coordinate $q_{\max}$ along the waveguide. -/
  qₘₐₓ : ℝ
  /-- Additive complex Gaussian noise variance $\sigma^2$. -/
  σSq : ℝ
  /-- Minimum inter-antenna spacing $\Delta$ to mitigate mutual coupling. -/
  Δ : ℝ
  /-- First user $x$-coordinate $x_1$. -/
  x₁ : ℝ
  /-- First user $y$-coordinate $y_1$. -/
  y₁ : ℝ
  /-- Second user $x$-coordinate $x_2$. -/
  x₂ : ℝ
  /-- Second user $y$-coordinate $y_2$. -/
  y₂ : ℝ
  /-- Reference fixed-antenna $x$-coordinate $q_{\mathrm{f}}$ on the waveguide. -/
  qF : ℝ

namespace WaveguideConfig

/-- The $x$-coordinate of user `k : Fin 2` (`0` for user 1, `1` for user 2). -/
def userX (c : WaveguideConfig) (k : Fin 2) : ℝ :=
  if k = 0 then c.x₁ else c.x₂

/-- Definitional unfolding of `WaveguideConfig.userX`. -/
lemma userX_def (c : WaveguideConfig) (k : Fin 2) :
    c.userX k = if k = 0 then c.x₁ else c.x₂ := rfl

/-- User 1 $x$-coordinate `c.userX 0 = c.x₁`. -/
@[simp, grind =] theorem userX_zero (c : WaveguideConfig) : c.userX 0 = c.x₁ := rfl

/-- User 2 $x$-coordinate `c.userX 1 = c.x₂`. -/
@[simp, grind =] theorem userX_one (c : WaveguideConfig) : c.userX 1 = c.x₂ := rfl

/-- The $y$-coordinate of user `k : Fin 2` (`0` for user 1, `1` for user 2). -/
def userY (c : WaveguideConfig) (k : Fin 2) : ℝ :=
  if k = 0 then c.y₁ else c.y₂

/-- Definitional unfolding of `WaveguideConfig.userY`. -/
lemma userY_def (c : WaveguideConfig) (k : Fin 2) :
    c.userY k = if k = 0 then c.y₁ else c.y₂ := rfl

/-- User 1 $y$-coordinate `c.userY 0 = c.y₁`. -/
@[simp, grind =] theorem userY_zero (c : WaveguideConfig) : c.userY 0 = c.y₁ := rfl

/-- User 2 $y$-coordinate `c.userY 1 = c.y₂`. -/
@[simp, grind =] theorem userY_one (c : WaveguideConfig) : c.userY 1 = c.y₂ := rfl

/-- Squared perpendicular distance $d_k^2 = d^2 + (y_k - y_{\mathrm{p}})^2$ between user `k` and
the waveguide line. -/
def lateralDistSq (c : WaveguideConfig) (k : Fin 2) : ℝ :=
  c.d ^ 2 + (c.userY k - c.yₚ) ^ 2

/-- Definitional unfolding of `WaveguideConfig.lateralDistSq`. -/
lemma lateralDistSq_def (c : WaveguideConfig) (k : Fin 2) :
    c.lateralDistSq k = c.d ^ 2 + (c.userY k - c.yₚ) ^ 2 := rfl

/-- When the waveguide height `c.d` is strictly positive, `c.lateralDistSq k > 0`. -/
theorem lateralDistSq_pos_of_pos (c : WaveguideConfig) (hd : 0 < c.d) (k : Fin 2) :
    0 < c.lateralDistSq k := by
  rw [lateralDistSq_def]
  positivity

/-- When `c.d > 0`, `c.lateralDistSq k + (c.userX k - q) ^ 2 > 0` for every $x$-coordinate `q`. -/
theorem lateralDistSq_add_sq_pos_of_pos (c : WaveguideConfig) (hd : 0 < c.d) (k : Fin 2)
    (q : ℝ) : 0 < c.lateralDistSq k + (c.userX k - q) ^ 2 := by
  have hlat : 0 < c.lateralDistSq k := c.lateralDistSq_pos_of_pos hd k
  positivity

/-- Admissibility predicate capturing the standing physical parameter positivity, minimum-spacing
nonnegativity, user ordering, and deployment-interval assumptions on a `WaveguideConfig`. -/
def IsAdmissible (c : WaveguideConfig) : Prop :=
  0 < c.η ∧ 0 < c.lamG ∧ 0 < c.d ∧ 0 < c.σSq ∧ 0 ≤ c.Δ ∧
    c.x₁ ≤ c.x₂ ∧ c.q₀ ≤ c.x₁ ∧ c.x₂ ≤ c.qₘₐₓ ∧ c.q₀ ≤ c.qF ∧ c.qF ≤ c.qₘₐₓ

/-- Definitional unfolding of `WaveguideConfig.IsAdmissible`. -/
lemma isAdmissible_def (c : WaveguideConfig) :
    c.IsAdmissible ↔
      0 < c.η ∧ 0 < c.lamG ∧ 0 < c.d ∧ 0 < c.σSq ∧ 0 ≤ c.Δ ∧
        c.x₁ ≤ c.x₂ ∧ c.q₀ ≤ c.x₁ ∧ c.x₂ ≤ c.qₘₐₓ ∧ c.q₀ ≤ c.qF ∧ c.qF ≤ c.qₘₐₓ := Iff.rfl

/-- Equivalence characterization of `WaveguideConfig.IsAdmissible`. -/
@[simp, grind =] theorem isAdmissible_iff (c : WaveguideConfig) :
    c.IsAdmissible ↔
      0 < c.η ∧ 0 < c.lamG ∧ 0 < c.d ∧ 0 < c.σSq ∧ 0 ≤ c.Δ ∧
        c.x₁ ≤ c.x₂ ∧ c.q₀ ≤ c.x₁ ∧ c.x₂ ≤ c.qₘₐₓ ∧ c.q₀ ≤ c.qF ∧ c.qF ≤ c.qₘₐₓ := Iff.rfl

namespace IsAdmissible

/-- Channel gain scale `c.η` is positive under admissibility. -/
theorem η_pos {c : WaveguideConfig} (hc : c.IsAdmissible) : 0 < c.η := hc.1

/-- Guided wavelength `c.lamG` is positive under admissibility. -/
theorem lamG_pos {c : WaveguideConfig} (hc : c.IsAdmissible) : 0 < c.lamG := hc.2.1

/-- Waveguide height `c.d` is positive under admissibility. -/
theorem d_pos {c : WaveguideConfig} (hc : c.IsAdmissible) : 0 < c.d := hc.2.2.1

/-- Noise variance `c.σSq` is positive under admissibility. -/
theorem σSq_pos {c : WaveguideConfig} (hc : c.IsAdmissible) : 0 < c.σSq := hc.2.2.2.1

/-- Minimum inter-antenna spacing `c.Δ` is nonnegative under admissibility. -/
theorem Δ_nonneg {c : WaveguideConfig} (hc : c.IsAdmissible) : 0 ≤ c.Δ := hc.2.2.2.2.1

/-- User 1 lies to the left of or at user 2 (`c.x₁ ≤ c.x₂`) under admissibility. -/
theorem x₁_le_x₂ {c : WaveguideConfig} (hc : c.IsAdmissible) : c.x₁ ≤ c.x₂ := hc.2.2.2.2.2.1

/-- Feed coordinate `c.q₀` precedes user 1 (`c.q₀ ≤ c.x₁`) under admissibility. -/
theorem q₀_le_x₁ {c : WaveguideConfig} (hc : c.IsAdmissible) : c.q₀ ≤ c.x₁ := hc.2.2.2.2.2.2.1

/-- User 2 lies within the waveguide range (`c.x₂ ≤ c.qₘₐₓ`) under admissibility. -/
theorem x₂_le_qₘₐₓ {c : WaveguideConfig} (hc : c.IsAdmissible) : c.x₂ ≤ c.qₘₐₓ :=
  hc.2.2.2.2.2.2.2.1

/-- Fixed-antenna coordinate `c.qF` is at least `c.q₀` under admissibility. -/
theorem q₀_le_qF {c : WaveguideConfig} (hc : c.IsAdmissible) : c.q₀ ≤ c.qF :=
  hc.2.2.2.2.2.2.2.2.1

/-- Fixed-antenna coordinate `c.qF` is at most `c.qₘₐₓ` under admissibility. -/
theorem qF_le_qₘₐₓ {c : WaveguideConfig} (hc : c.IsAdmissible) : c.qF ≤ c.qₘₐₓ :=
  hc.2.2.2.2.2.2.2.2.2

/-- Waveguide interval is nonempty (`c.q₀ ≤ c.qₘₐₓ`) under admissibility. -/
theorem q₀_le_qₘₐₓ {c : WaveguideConfig} (hc : c.IsAdmissible) : c.q₀ ≤ c.qₘₐₓ :=
  hc.q₀_le_qF.trans hc.qF_le_qₘₐₓ

/-- Squared lateral distance `c.lateralDistSq k` is positive under admissibility. -/
theorem lateralDistSq_pos {c : WaveguideConfig} (hc : c.IsAdmissible) (k : Fin 2) :
    0 < c.lateralDistSq k :=
  c.lateralDistSq_pos_of_pos hc.d_pos k

/-- Total squared Euclidean distance `c.lateralDistSq k + (c.userX k - q) ^ 2` is positive under
admissibility. -/
theorem lateralDistSq_add_sq_pos {c : WaveguideConfig} (hc : c.IsAdmissible) (k : Fin 2)
    (q : ℝ) : 0 < c.lateralDistSq k + (c.userX k - q) ^ 2 :=
  c.lateralDistSq_add_sq_pos_of_pos hc.d_pos k q

/-- Both users' $x$-coordinates lie in `[c.q₀, c.qₘₐₓ]` under admissibility. -/
theorem userX_mem_Icc {c : WaveguideConfig} (hc : c.IsAdmissible) (k : Fin 2) :
    c.userX k ∈ Set.Icc c.q₀ c.qₘₐₓ := by
  fin_cases k
  · exact ⟨hc.q₀_le_x₁, hc.x₁_le_x₂.trans hc.x₂_le_qₘₐₓ⟩
  · exact ⟨hc.q₀_le_x₁.trans hc.x₁_le_x₂, hc.x₂_le_qₘₐₓ⟩

/-- Fixed-antenna coordinate `c.qF` lies in `[c.q₀, c.qₘₐₓ]` under admissibility. -/
theorem qF_mem_Icc {c : WaveguideConfig} (hc : c.IsAdmissible) :
    c.qF ∈ Set.Icc c.q₀ c.qₘₐₓ :=
  ⟨hc.q₀_le_qF, hc.qF_le_qₘₐₓ⟩

end IsAdmissible

end WaveguideConfig

/-- Symmetric benchmark configuration modeled on the numerical setup at $28\ \mathrm{GHz}$ with
$x_1 = -5$, $x_2 = 5$, $y_1 = 1$, $y_2 = -1$, $d = 3$, $q_0 = -11$, $q_{\max} = 11$, and
$q_{\mathrm{f}} = 0$. -/
def benchConfig : WaveguideConfig where
  η := (3 / 280 : ℝ) ^ 2 / (16 * Real.pi ^ 2)
  k₀ := 2 * Real.pi / (3 / 280 : ℝ)
  lamG := (3 / 280 : ℝ) / (7 / 5 : ℝ)
  d := 3
  yₚ := 0
  q₀ := -11
  qₘₐₓ := 11
  σSq := (1 : ℝ) / 10 ^ 12
  Δ := (3 / 280 : ℝ) / 2
  x₁ := -5
  y₁ := 1
  x₂ := 5
  y₂ := -1
  qF := 0

/-- Definitional unfolding of `benchConfig`. -/
lemma benchConfig_def :
    benchConfig =
      { η := (3 / 280 : ℝ) ^ 2 / (16 * Real.pi ^ 2), k₀ := 2 * Real.pi / (3 / 280 : ℝ),
        lamG := (3 / 280 : ℝ) / (7 / 5 : ℝ), d := 3, yₚ := 0, q₀ := -11, qₘₐₓ := 11,
        σSq := (1 : ℝ) / 10 ^ 12, Δ := (3 / 280 : ℝ) / 2, x₁ := -5, y₁ := 1, x₂ := 5,
        y₂ := -1, qF := 0 } := rfl

/-- The symmetric benchmark `benchConfig` satisfies `WaveguideConfig.IsAdmissible`. -/
theorem benchConfig_isAdmissible : benchConfig.IsAdmissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [benchConfig] <;>
    first | positivity | norm_num

/-- Asymmetric single-pinch benchmark configuration with user locations $x_1 = 4$, $x_2 = 6$,
$y_1 = 1$, $y_2 = -2$, $d = 3$, $q_0 = -10$, $q_{\max} = 10$, and $q_{\mathrm{f}} = 0$. -/
def asymBenchConfig : WaveguideConfig where
  η := (3 / 280 : ℝ) ^ 2 / (16 * Real.pi ^ 2)
  k₀ := 2 * Real.pi / (3 / 280 : ℝ)
  lamG := (3 / 280 : ℝ) / (7 / 5 : ℝ)
  d := 3
  yₚ := 0
  q₀ := -10
  qₘₐₓ := 10
  σSq := (1 : ℝ) / 10 ^ 12
  Δ := (3 / 280 : ℝ) / 2
  x₁ := 4
  y₁ := 1
  x₂ := 6
  y₂ := -2
  qF := 0

/-- Definitional unfolding of `asymBenchConfig`. -/
lemma asymBenchConfig_def :
    asymBenchConfig =
      { η := (3 / 280 : ℝ) ^ 2 / (16 * Real.pi ^ 2), k₀ := 2 * Real.pi / (3 / 280 : ℝ),
        lamG := (3 / 280 : ℝ) / (7 / 5 : ℝ), d := 3, yₚ := 0, q₀ := -10, qₘₐₓ := 10,
        σSq := (1 : ℝ) / 10 ^ 12, Δ := (3 / 280 : ℝ) / 2, x₁ := 4, y₁ := 1, x₂ := 6,
        y₂ := -2, qF := 0 } := rfl

/-- The asymmetric benchmark `asymBenchConfig` satisfies `WaveguideConfig.IsAdmissible`. -/
theorem asymBenchConfig_isAdmissible : asymBenchConfig.IsAdmissible := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [asymBenchConfig] <;>
    first | positivity | norm_num

/-! ### 3D Euclidean geometry and LoS / effective channel model -/

/-- Three-dimensional location $[x, y, 0]^{\mathsf{T}} \in \mathbb{R}^3$ of a ground user. -/
def userLoc (x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x, y, 0]

/-- Definitional unfolding of `userLoc`. -/
lemma userLoc_def (x y : ℝ) : userLoc x y = !₂[x, y, 0] := rfl

/-- Three-dimensional location $[q, y_{\mathrm{p}}, d]^{\mathsf{T}} \in \mathbb{R}^3$ on the
elevated waveguide. -/
def waveguidePoint (q yₚ d : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q, yₚ, d]

/-- Definitional unfolding of `waveguidePoint`. -/
lemma waveguidePoint_def (q yₚ d : ℝ) : waveguidePoint q yₚ d = !₂[q, yₚ, d] := rfl

namespace WaveguideConfig

/-- Position vector $\mathbf{u}_k = [x_k, y_k, 0]^{\mathsf{T}}$ of user `k : Fin 2`. -/
def userVec (c : WaveguideConfig) (k : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  userLoc (c.userX k) (c.userY k)

/-- Definitional unfolding of `WaveguideConfig.userVec`. -/
lemma userVec_def (c : WaveguideConfig) (k : Fin 2) :
    c.userVec k = userLoc (c.userX k) (c.userY k) := rfl

/-- Feed-point vector $\bm{\psi}_0 = [q_0, y_{\mathrm{p}}, d]^{\mathsf{T}}$ on the waveguide. -/
def feedVec (c : WaveguideConfig) : EuclideanSpace ℝ (Fin 3) :=
  waveguidePoint c.q₀ c.yₚ c.d

/-- Definitional unfolding of `WaveguideConfig.feedVec`. -/
lemma feedVec_def (c : WaveguideConfig) :
    c.feedVec = waveguidePoint c.q₀ c.yₚ c.d := rfl

/-- Pinching-antenna vector $\bm{\psi}(q) = [q, y_{\mathrm{p}}, d]^{\mathsf{T}}$ at coordinate
`q` on the waveguide. -/
def pinchVec (c : WaveguideConfig) (q : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  waveguidePoint q c.yₚ c.d

/-- Definitional unfolding of `WaveguideConfig.pinchVec`. -/
lemma pinchVec_def (c : WaveguideConfig) (q : ℝ) :
    c.pinchVec q = waveguidePoint q c.yₚ c.d := rfl

/-- Fixed-antenna vector $\bm{\psi}_{\mathrm{f}} = [q_{\mathrm{f}}, y_{\mathrm{p}},
d]^{\mathsf{T}}$ on the waveguide. -/
def fixedVec (c : WaveguideConfig) : EuclideanSpace ℝ (Fin 3) :=
  waveguidePoint c.qF c.yₚ c.d

/-- Definitional unfolding of `WaveguideConfig.fixedVec`. -/
lemma fixedVec_def (c : WaveguideConfig) :
    c.fixedVec = waveguidePoint c.qF c.yₚ c.d := rfl

end WaveguideConfig

/-- Squared Euclidean distance between user `k` and a pinching antenna at coordinate `q` equals
$d_k^2 + (x_k - q)^2$. -/
theorem norm_sq_userVec_sub_pinchVec (c : WaveguideConfig) (k : Fin 2) (q : ℝ) :
    ‖c.userVec k - c.pinchVec q‖ ^ 2 = c.lateralDistSq k + (c.userX k - q) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [WaveguideConfig.userVec_def, WaveguideConfig.pinchVec_def, userLoc_def,
    waveguidePoint_def, WaveguideConfig.lateralDistSq_def, PiLp.sub_apply, Fin.isValue]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Euclidean distance between user `k` and a pinching antenna at coordinate `q` equals
$\sqrt{d_k^2 + (x_k - q)^2}$. -/
theorem norm_userVec_sub_pinchVec (c : WaveguideConfig) (k : Fin 2) (q : ℝ) :
    ‖c.userVec k - c.pinchVec q‖ = √(c.lateralDistSq k + (c.userX k - q) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_userVec_sub_pinchVec]

/-- When `c.d > 0`, the distance `‖c.userVec k - c.pinchVec q‖` is strictly positive. -/
theorem norm_userVec_sub_pinchVec_pos (c : WaveguideConfig) (hd : 0 < c.d) (k : Fin 2)
    (q : ℝ) : 0 < ‖c.userVec k - c.pinchVec q‖ := by
  rw [norm_userVec_sub_pinchVec]
  exact Real.sqrt_pos.mpr (c.lateralDistSq_add_sq_pos_of_pos hd k q)

/-- Euclidean distance along the waveguide between `c.pinchVec q` and `c.feedVec` equals
$|q - q_0|$. -/
theorem norm_pinchVec_sub_feedVec (c : WaveguideConfig) (q : ℝ) :
    ‖c.pinchVec q - c.feedVec‖ = |q - c.q₀| := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [WaveguideConfig.pinchVec_def, WaveguideConfig.feedVec_def, waveguidePoint_def,
    PiLp.sub_apply, Fin.isValue]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsq : (q - c.q₀) ^ 2 + (c.yₚ - c.yₚ) ^ 2 + (c.d - c.d) ^ 2 = (q - c.q₀) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq_eq_abs]

/-- Free-space LoS spatial channel coefficient between user `k` and a pinching antenna at `q`:
$h(\mathbf{u}_k, \bm{\psi}(q)) = \eta^{1/2} \mathrm{e}^{-\mathrm{j} k_0 \lVert \mathbf{u}_k -
\bm{\psi}(q) \rVert} / \lVert \mathbf{u}_k - \bm{\psi}(q) \rVert$. -/
def spatialChannel (c : WaveguideConfig) (k : Fin 2) (q : ℝ) : ℂ :=
  ((√c.η : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((c.k₀ * ‖c.userVec k - c.pinchVec q‖ : ℝ) : ℂ)) /
    ((‖c.userVec k - c.pinchVec q‖ : ℝ) : ℂ)

/-- Definitional unfolding of `spatialChannel`. -/
lemma spatialChannel_def (c : WaveguideConfig) (k : Fin 2) (q : ℝ) :
    spatialChannel c k q =
      ((√c.η : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((c.k₀ * ‖c.userVec k - c.pinchVec q‖ : ℝ) : ℂ)) /
        ((‖c.userVec k - c.pinchVec q‖ : ℝ) : ℂ) := rfl

/-- In-waveguide propagation phase shift $\phi(q) = 2 \pi \lVert \bm{\psi}(q) - \bm{\psi}_0
\rVert / \lambda_{\mathrm{g}}$ for a pinching antenna at coordinate `q`. -/
def inWaveguidePhase (c : WaveguideConfig) (q : ℝ) : ℝ :=
  2 * Real.pi * ‖c.pinchVec q - c.feedVec‖ / c.lamG

/-- Definitional unfolding of `inWaveguidePhase`. -/
lemma inWaveguidePhase_def (c : WaveguideConfig) (q : ℝ) :
    inWaveguidePhase c q = 2 * Real.pi * ‖c.pinchVec q - c.feedVec‖ / c.lamG := rfl

/-- Effective normalized channel coefficient $h_k(\mathbf{q}) = \frac{1}{\sqrt{N}} \sum_{n=1}^N
h(\mathbf{u}_k, \bm{\psi}(q_n)) \mathrm{e}^{-\mathrm{j}\phi(q_n)}$ for an $N$-element pinching
beamformer `q : Fin N → ℝ`. -/
def effectiveChannel {N : ℕ} (c : WaveguideConfig) (q : Fin N → ℝ) (k : Fin 2) : ℂ :=
  ((1 / √(N : ℝ)) : ℂ) *
    ∑ n : Fin N, spatialChannel c k (q n) *
      Complex.exp (-Complex.I * (inWaveguidePhase c (q n) : ℂ))

/-- Definitional unfolding of `effectiveChannel`. -/
lemma effectiveChannel_def {N : ℕ} (c : WaveguideConfig) (q : Fin N → ℝ) (k : Fin 2) :
    effectiveChannel c q k =
      ((1 / √(N : ℝ)) : ℂ) *
        ∑ n : Fin N, spatialChannel c k (q n) *
          Complex.exp (-Complex.I * (inWaveguidePhase c (q n) : ℂ)) := rfl

/-- Spatial channel coefficient $h_k^{\mathrm{f}} = h(\mathbf{u}_k, \bm{\psi}_{\mathrm{f}})$
of the conventional fixed-antenna benchmark. -/
def fixedChannel (c : WaveguideConfig) (k : Fin 2) : ℂ :=
  spatialChannel c k c.qF

/-- Definitional unfolding of `fixedChannel`. -/
lemma fixedChannel_def (c : WaveguideConfig) (k : Fin 2) :
    fixedChannel c k = spatialChannel c k c.qF := rfl

private lemma norm_exp_neg_I_mul_ofReal (x : ℝ) :
    ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  have h : (-Complex.I * (x : ℂ)) = Complex.I * ((-x : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal]

/-- Squared magnitude of the LoS spatial channel when `0 ≤ c.η`:
$\lvert h(\mathbf{u}_k, \bm{\psi}(q)) \rvert^2 = \eta / (d_k^2 + (x_k - q)^2)$. -/
theorem normSq_spatialChannel {c : WaveguideConfig} (hη : 0 ≤ c.η) (k : Fin 2) (q : ℝ) :
    ‖spatialChannel c k q‖ ^ 2 = c.η / (c.lateralDistSq k + (c.userX k - q) ^ 2) := by
  rw [spatialChannel_def, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    norm_exp_neg_I_mul_ofReal, mul_one, div_pow, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Real.sq_sqrt hη, norm_sq_userVec_sub_pinchVec]

/-- Squared magnitude of the fixed-antenna channel when `0 ≤ c.η`. -/
theorem normSq_fixedChannel {c : WaveguideConfig} (hη : 0 ≤ c.η) (k : Fin 2) :
    ‖fixedChannel c k‖ ^ 2 = c.η / (c.lateralDistSq k + (c.userX k - c.qF) ^ 2) :=
  normSq_spatialChannel hη k c.qF

/-- In the single-pinch case (`N = 1`), the squared effective channel magnitude agrees with the
squared spatial channel magnitude. -/
theorem normSq_effectiveChannel_single_eq_normSq_spatialChannel (c : WaveguideConfig) (q₁ : ℝ)
    (k : Fin 2) :
    ‖effectiveChannel c (fun _ : Fin 1 ↦ q₁) k‖ ^ 2 = ‖spatialChannel c k q₁‖ ^ 2 := by
  have hnorm : ‖effectiveChannel c (fun _ : Fin 1 ↦ q₁) k‖ = ‖spatialChannel c k q₁‖ := by
    rw [effectiveChannel_def, Fin.sum_univ_one, norm_mul, norm_mul, norm_exp_neg_I_mul_ofReal,
      mul_one]
    have h1 : ‖((1 / √((1 : ℕ) : ℝ)) : ℂ)‖ = 1 := by norm_num
    rw [h1, one_mul]
  rw [hnorm]

/-- Squared effective channel magnitude in the single-pinch case (`N = 1`) when `0 ≤ c.η`. -/
theorem normSq_effectiveChannel_single {c : WaveguideConfig} (hη : 0 ≤ c.η) (q₁ : ℝ) (k : Fin 2) :
    ‖effectiveChannel c (fun _ : Fin 1 ↦ q₁) k‖ ^ 2 =
      c.η / (c.lateralDistSq k + (c.userX k - q₁) ^ 2) := by
  rw [normSq_effectiveChannel_single_eq_normSq_spatialChannel, normSq_spatialChannel hη k q₁]

/-- Effective channel is invariant under permuting the pinching-antenna indices. -/
theorem effectiveChannel_comp_equiv {N : ℕ} (c : WaveguideConfig) (q : Fin N → ℝ)
    (σ : Fin N ≃ Fin N) (k : Fin 2) :
    effectiveChannel c (q ∘ σ) k = effectiveChannel c q k := by
  rw [effectiveChannel_def, effectiveChannel_def]
  congr 1
  exact σ.sum_comp fun n ↦
    spatialChannel c k (q n) * Complex.exp (-Complex.I * (inWaveguidePhase c (q n) : ℂ))

private lemma continuous_pinchVec (c : WaveguideConfig) : Continuous c.pinchVec := by
  have hfun : Continuous (fun q : ℝ ↦ (![q, c.yₚ, c.d] : Fin 3 → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  have hcomp : Continuous (fun q : ℝ ↦ WithLp.toLp 2 (![q, c.yₚ, c.d] : Fin 3 → ℝ)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hfun
  exact hcomp

private lemma continuous_inWaveguidePhase (c : WaveguideConfig) :
    Continuous (inWaveguidePhase c) := by
  unfold inWaveguidePhase
  exact (continuous_const.mul ((continuous_pinchVec c).sub continuous_const).norm).div_const _

/-- Spatial channel $q \mapsto h(\mathbf{u}_k, \bm{\psi}(q))$ is continuous when `0 < c.d`. -/
theorem continuous_spatialChannel (c : WaveguideConfig) (hd : 0 < c.d) (k : Fin 2) :
    Continuous (spatialChannel c k) := by
  have hnorm : Continuous fun q : ℝ ↦ ‖c.userVec k - c.pinchVec q‖ :=
    (continuous_const.sub (continuous_pinchVec c)).norm
  have hnum : Continuous fun q : ℝ ↦ ((√c.η : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((c.k₀ * ‖c.userVec k - c.pinchVec q‖ : ℝ) : ℂ)) :=
    continuous_const.mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul hnorm))))
  have hden : Continuous fun q : ℝ ↦ ((‖c.userVec k - c.pinchVec q‖ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp hnorm
  have hne : ∀ q : ℝ, ((‖c.userVec k - c.pinchVec q‖ : ℝ) : ℂ) ≠ 0 := fun q ↦
    Complex.ofReal_ne_zero.mpr (norm_userVec_sub_pinchVec_pos c hd k q).ne'
  have hfun : spatialChannel c k = fun q : ℝ ↦
      ((√c.η : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((c.k₀ * ‖c.userVec k - c.pinchVec q‖ : ℝ) : ℂ)) /
        ((‖c.userVec k - c.pinchVec q‖ : ℝ) : ℂ) :=
    funext fun q ↦ spatialChannel_def c k q
  rw [hfun]
  exact hnum.div hden hne

/-- Effective channel $\mathbf{q} \mapsto h_k(\mathbf{q})$ is continuous on $\mathbb{R}^N$ when
`0 < c.d`. -/
theorem continuous_effectiveChannel {N : ℕ} (c : WaveguideConfig) (hd : 0 < c.d) (k : Fin 2) :
    Continuous fun q : Fin N → ℝ ↦ effectiveChannel c q k := by
  have hterm : ∀ n : Fin N, Continuous fun q : Fin N → ℝ ↦
      spatialChannel c k (q n) * Complex.exp (-Complex.I * (inWaveguidePhase c (q n) : ℂ)) :=
    fun n ↦
      ((continuous_spatialChannel c hd k).comp (continuous_apply n)).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul
            (Complex.continuous_ofReal.comp
              ((continuous_inWaveguidePhase c).comp (continuous_apply n)))))
  have hfun : (fun q : Fin N → ℝ ↦ effectiveChannel c q k) = fun q : Fin N → ℝ ↦
      ((1 / √(N : ℝ)) : ℂ) * ∑ n : Fin N,
        spatialChannel c k (q n) * Complex.exp (-Complex.I * (inWaveguidePhase c (q n) : ℂ)) :=
    funext fun q ↦ effectiveChannel_def c q k
  rw [hfun]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun n _ ↦ hterm n)

/-- Squared effective channel magnitude $\mathbf{q} \mapsto \lvert h_k(\mathbf{q}) \rvert^2$ is
continuous on $\mathbb{R}^N$ when `0 < c.d`. -/
theorem continuous_normSq_effectiveChannel {N : ℕ} (c : WaveguideConfig) (hd : 0 < c.d)
    (k : Fin 2) : Continuous fun q : Fin N → ℝ ↦ ‖effectiveChannel c q k‖ ^ 2 :=
  (continuous_effectiveChannel c hd k).norm.pow 2

/-! ### Feasible pinching beamformer sets -/

/-- Minimum inter-antenna spacing predicate $\mathcal{P}_{\mathrm{spacing}}(\Delta)$: every pair
of distinct antennas is separated by at least $\Delta$. -/
def IsSpacingFeasible {N : ℕ} (Δ : ℝ) (q : Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, i ≠ j → Δ ≤ |q i - q j|

/-- Definitional unfolding of `IsSpacingFeasible`. -/
lemma isSpacingFeasible_def {N : ℕ} (Δ : ℝ) (q : Fin N → ℝ) :
    IsSpacingFeasible Δ q ↔ ∀ i j : Fin N, i ≠ j → Δ ≤ |q i - q j| := Iff.rfl

/-- Equivalence characterization of `IsSpacingFeasible`. -/
@[simp, grind =] theorem isSpacingFeasible_iff {N : ℕ} (Δ : ℝ) (q : Fin N → ℝ) :
    IsSpacingFeasible Δ q ↔ ∀ i j : Fin N, i ≠ j → Δ ≤ |q i - q j| := Iff.rfl

/-- Feasibility predicate $\mathcal{P}$ for a pinching beamformer `q : Fin N → ℝ`: all antenna
coordinates lie in `[c.q₀, c.qₘₐₓ]` and satisfy the minimum spacing `c.Δ`. -/
def IsFeasibleBeamformer {N : ℕ} (c : WaveguideConfig) (q : Fin N → ℝ) : Prop :=
  (∀ n : Fin N, q n ∈ Set.Icc c.q₀ c.qₘₐₓ) ∧ (∀ i j : Fin N, i ≠ j → c.Δ ≤ |q i - q j|)

/-- Definitional unfolding of `IsFeasibleBeamformer`. -/
lemma isFeasibleBeamformer_def {N : ℕ} (c : WaveguideConfig) (q : Fin N → ℝ) :
    IsFeasibleBeamformer c q ↔
      (∀ n : Fin N, q n ∈ Set.Icc c.q₀ c.qₘₐₓ) ∧
        (∀ i j : Fin N, i ≠ j → c.Δ ≤ |q i - q j|) := Iff.rfl

/-- Equivalence characterization of `IsFeasibleBeamformer`. -/
@[simp, grind =] theorem isFeasibleBeamformer_iff {N : ℕ} (c : WaveguideConfig)
    (q : Fin N → ℝ) :
    IsFeasibleBeamformer c q ↔
      (∀ n : Fin N, q n ∈ Set.Icc c.q₀ c.qₘₐₓ) ∧
        (∀ i j : Fin N, i ≠ j → c.Δ ≤ |q i - q j|) := Iff.rfl

/-- Strictly increasing feasible beamformer predicate: `IsFeasibleBeamformer c q ∧ StrictMono q`. -/
def IsStrictFeasibleBeamformer {N : ℕ} (c : WaveguideConfig) (q : Fin N → ℝ) : Prop :=
  IsFeasibleBeamformer c q ∧ StrictMono q

/-- Definitional unfolding of `IsStrictFeasibleBeamformer`. -/
lemma isStrictFeasibleBeamformer_def {N : ℕ} (c : WaveguideConfig) (q : Fin N → ℝ) :
    IsStrictFeasibleBeamformer c q ↔ IsFeasibleBeamformer c q ∧ StrictMono q := Iff.rfl

/-- Equivalence characterization of `IsStrictFeasibleBeamformer`. -/
@[simp, grind =] theorem isStrictFeasibleBeamformer_iff {N : ℕ} (c : WaveguideConfig)
    (q : Fin N → ℝ) :
    IsStrictFeasibleBeamformer c q ↔ IsFeasibleBeamformer c q ∧ StrictMono q := Iff.rfl

/-- Every strictly increasing feasible beamformer is feasible. -/
theorem IsStrictFeasibleBeamformer.isFeasibleBeamformer {N : ℕ} {c : WaveguideConfig}
    {q : Fin N → ℝ} (hq : IsStrictFeasibleBeamformer c q) : IsFeasibleBeamformer c q := hq.1

/-- Permuting the antenna coordinates preserves `IsFeasibleBeamformer`. -/
theorem isFeasibleBeamformer_comp_equiv {N : ℕ} {c : WaveguideConfig} {q : Fin N → ℝ}
    (hq : IsFeasibleBeamformer c q) (σ : Fin N ≃ Fin N) :
    IsFeasibleBeamformer c (q ∘ σ) :=
  ⟨fun n ↦ hq.1 (σ n), fun i j hij ↦ hq.2 (σ i) (σ j) (σ.injective.ne hij)⟩

/-- In the single-pinch case (`N = 1`), `IsFeasibleBeamformer c q` reduces to
`q 0 ∈ Set.Icc c.q₀ c.qₘₐₓ`. -/
theorem isFeasibleBeamformer_fin_one_iff (c : WaveguideConfig) (q : Fin 1 → ℝ) :
    IsFeasibleBeamformer c q ↔ q 0 ∈ Set.Icc c.q₀ c.qₘₐₓ := by
  refine ⟨fun h ↦ h.1 0, fun h ↦ ⟨fun n ↦ ?_, fun i j hij ↦ ?_⟩⟩
  · simpa [Fin.eq_zero n] using h
  · exact False.elim (hij (Subsingleton.elim i j))

/-- The feasible beamformer set `{q : Fin N → ℝ | IsFeasibleBeamformer c q}` is compact. -/
theorem isCompact_isFeasibleBeamformer {N : ℕ} (c : WaveguideConfig) :
    IsCompact {q : Fin N → ℝ | IsFeasibleBeamformer c q} := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin N ↦ Set.Icc c.q₀ c.qₘₐₓ) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsep : IsClosed
      (⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≠ j), {q : Fin N → ℝ | c.Δ ≤ |q i - q j|}) :=
    isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_Ici.preimage ((continuous_apply i).sub (continuous_apply j)).abs
  have heq : {q : Fin N → ℝ | IsFeasibleBeamformer c q} =
      (Set.pi Set.univ fun _ : Fin N ↦ Set.Icc c.q₀ c.qₘₐₓ) ∩
        (⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i ≠ j), {q : Fin N → ℝ | c.Δ ≤ |q i - q j|}) := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_iInter, Set.mem_ofPred_eq,
      isFeasibleBeamformer_iff]
  rw [heq]
  exact hbox.inter_right hsep

/-- When `c` is admissible and the waveguide span accommodates `N` antennas at spacing `c.Δ`,
the feasible beamformer set is nonempty. -/
theorem nonempty_isFeasibleBeamformer {N : ℕ} {c : WaveguideConfig} (hc : c.IsAdmissible)
    (hspan : c.q₀ + ((N - 1 : ℕ) : ℝ) * c.Δ ≤ c.qₘₐₓ) :
    {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty := by
  refine ⟨fun n ↦ c.q₀ + (n : ℝ) * c.Δ, fun n ↦ ?_, fun i j hij ↦ ?_⟩
  · have hn_le : (n : ℕ) ≤ N - 1 := Nat.le_pred_of_lt n.isLt
    have hn_real : (n : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hn_le
    refine ⟨?_, ?_⟩
    · have hmul : 0 ≤ (n : ℝ) * c.Δ := mul_nonneg (Nat.cast_nonneg _) hc.Δ_nonneg
      linarith
    · have hmul : (n : ℝ) * c.Δ ≤ ((N - 1 : ℕ) : ℝ) * c.Δ :=
        mul_le_mul_of_nonneg_right hn_real hc.Δ_nonneg
      linarith
  · have hdiff : |(i : ℝ) - (j : ℝ)| ≥ 1 := by
      have hij_ne : ((i : ℤ) - (j : ℤ)) ≠ 0 := by
        intro heq
        apply hij
        apply Fin.ext
        omega
      have habs : (1 : ℤ) ≤ |(i : ℤ) - (j : ℤ)| := Int.one_le_abs hij_ne
      have habsR : (1 : ℝ) ≤ ((|(i : ℤ) - (j : ℤ)| : ℤ) : ℝ) := by exact_mod_cast habs
      simpa [Int.cast_abs] using habsR
    have hcalc : |(c.q₀ + (i : ℝ) * c.Δ) - (c.q₀ + (j : ℝ) * c.Δ)| =
        |(i : ℝ) - (j : ℝ)| * c.Δ := by
      have hsub : (c.q₀ + (i : ℝ) * c.Δ) - (c.q₀ + (j : ℝ) * c.Δ) =
          ((i : ℝ) - (j : ℝ)) * c.Δ := by ring
      rw [hsub, abs_mul, abs_of_nonneg hc.Δ_nonneg]
    rw [hcalc]
    nlinarith [hc.Δ_nonneg]

/-- For a single pinching antenna (`N = 1`), the feasible beamformer set is nonempty whenever
`c.IsAdmissible`. -/
theorem nonempty_isFeasibleBeamformer_single {c : WaveguideConfig} (hc : c.IsAdmissible) :
    {q : Fin 1 → ℝ | IsFeasibleBeamformer c q}.Nonempty :=
  nonempty_isFeasibleBeamformer hc (by simpa using hc.q₀_le_qₘₐₓ)

/-- For a single pinching antenna (`N = 1`), the feasible beamformer set is compact. -/
theorem isCompact_isFeasibleBeamformer_single (c : WaveguideConfig) :
    IsCompact {q : Fin 1 → ℝ | IsFeasibleBeamformer c q} :=
  isCompact_isFeasibleBeamformer c

/-- When `0 < c.Δ`, every feasible beamformer can be sorted into a strictly increasing feasible
beamformer by a permutation of `Fin N`. -/
theorem exists_strictMono_perm_of_isFeasibleBeamformer {N : ℕ} {c : WaveguideConfig}
    (hΔ : 0 < c.Δ) {q : Fin N → ℝ} (hq : IsFeasibleBeamformer c q) :
    ∃ σ : Fin N ≃ Fin N, IsStrictFeasibleBeamformer c (q ∘ σ) := by
  let σ : Equiv.Perm (Fin N) := Tuple.sort q
  refine ⟨σ, isFeasibleBeamformer_comp_equiv hq σ, ?_⟩
  have hmono : Monotone (q ∘ σ) := Tuple.monotone_sort q
  have hinj : Function.Injective (q ∘ σ) := by
    intro i j heq
    by_contra hij
    have hsep := hq.2 (σ i) (σ j) (σ.injective.ne hij)
    simp only [Function.comp_apply] at heq
    rw [heq, sub_self, abs_zero] at hsep
    linarith
  exact hmono.strictMono_of_injective hinj

/-! ### Decoding order, SIC rates, capacity regions, and rate-profile feasibility -/

/-- Two-user successive interference cancellation (SIC) decoding order:
`orderI` ($\bm{\pi}^{\mathrm{I}} = [2, 1]^{\mathsf{T}}$) decodes user 2 before user 1;
`orderII` ($\bm{\pi}^{\mathrm{II}} = [1, 2]^{\mathsf{T}}$) decodes user 1 before user 2. -/
inductive DecodingOrder
  /-- Decoding order $\bm{\pi}^{\mathrm{I}} = [2, 1]^{\mathsf{T}}$ (user 2 first, then user 1). -/
  | orderI
  /-- Decoding order $\bm{\pi}^{\mathrm{II}} = [1, 2]^{\mathsf{T}}$ (user 1 first, then user 2). -/
  | orderII
  deriving DecidableEq, Repr

/-- `Fintype` instance enumerating the two SIC decoding orders. -/
instance : Fintype DecodingOrder where
  elems := {.orderI, .orderII}
  complete := by rintro (_ | _) <;> simp

namespace DecodingOrder

/-- First decoded user index (`1` for `orderI`, `0` for `orderII`). -/
def firstUser : DecodingOrder → Fin 2
  | .orderI => 1
  | .orderII => 0

/-- Definitional unfolding of `DecodingOrder.firstUser`. -/
lemma firstUser_def (ord : DecodingOrder) :
    ord.firstUser = match ord with | .orderI => 1 | .orderII => 0 := rfl

/-- Second decoded user index (`0` for `orderI`, `1` for `orderII`). -/
def secondUser : DecodingOrder → Fin 2
  | .orderI => 0
  | .orderII => 1

/-- Definitional unfolding of `DecodingOrder.secondUser`. -/
lemma secondUser_def (ord : DecodingOrder) :
    ord.secondUser = match ord with | .orderI => 0 | .orderII => 1 := rfl

/-- Under `orderI`, the first decoded user is user 2 (`1`). -/
@[simp, grind =] theorem firstUser_orderI : orderI.firstUser = 1 := rfl

/-- Under `orderII`, the first decoded user is user 1 (`0`). -/
@[simp, grind =] theorem firstUser_orderII : orderII.firstUser = 0 := rfl

/-- Under `orderI`, the second decoded user is user 1 (`0`). -/
@[simp, grind =] theorem secondUser_orderI : orderI.secondUser = 0 := rfl

/-- Under `orderII`, the second decoded user is user 2 (`1`). -/
@[simp, grind =] theorem secondUser_orderII : orderII.secondUser = 1 := rfl

/-- The first and second decoded users are always distinct. -/
theorem firstUser_ne_secondUser (ord : DecodingOrder) : ord.firstUser ≠ ord.secondUser := by
  cases ord <;> decide

/-- Every user index equals either `ord.firstUser` or `ord.secondUser`. -/
theorem eq_firstUser_or_secondUser (ord : DecodingOrder) (k : Fin 2) :
    k = ord.firstUser ∨ k = ord.secondUser := by
  cases ord <;> fin_cases k <;> simp

end DecodingOrder

/-- Achievable uplink rate $\mathcal{R}_1^{\mathrm{U}}(\bm{\pi}, \mathbf{q}, \mathbf{p})$ of the
first decoded user under decoding order `ord` and transmit powers `p₁, p₂`. -/
def sicFirstRate (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (ord : DecodingOrder)
    (p₁ p₂ : ℝ) : ℝ :=
  Real.logb 2
    (1 + ((if ord.firstUser = 0 then p₁ else p₂) * ‖effectiveChannel c q ord.firstUser‖ ^ 2) /
      ((if ord.secondUser = 0 then p₁ else p₂) * ‖effectiveChannel c q ord.secondUser‖ ^ 2 +
        c.σSq))

/-- Definitional unfolding of `sicFirstRate`. -/
lemma sicFirstRate_def (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (ord : DecodingOrder)
    (p₁ p₂ : ℝ) :
    sicFirstRate c q ord p₁ p₂ =
      Real.logb 2
        (1 + ((if ord.firstUser = 0 then p₁ else p₂) *
            ‖effectiveChannel c q ord.firstUser‖ ^ 2) /
          ((if ord.secondUser = 0 then p₁ else p₂) *
            ‖effectiveChannel c q ord.secondUser‖ ^ 2 + c.σSq)) :=
  rfl

/-- Explicit `sicFirstRate` formula under `DecodingOrder.orderI`. -/
theorem sicFirstRate_orderI (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (p₁ p₂ : ℝ) :
    sicFirstRate c q .orderI p₁ p₂ =
      Real.logb 2
        (1 + (p₂ * ‖effectiveChannel c q 1‖ ^ 2) /
          (p₁ * ‖effectiveChannel c q 0‖ ^ 2 + c.σSq)) := by
  simp [sicFirstRate_def]

/-- Explicit `sicFirstRate` formula under `DecodingOrder.orderII`. -/
theorem sicFirstRate_orderII (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (p₁ p₂ : ℝ) :
    sicFirstRate c q .orderII p₁ p₂ =
      Real.logb 2
        (1 + (p₁ * ‖effectiveChannel c q 0‖ ^ 2) /
          (p₂ * ‖effectiveChannel c q 1‖ ^ 2 + c.σSq)) := by
  simp [sicFirstRate_def]

/-- Achievable uplink rate $\mathcal{R}_2^{\mathrm{U}}(\bm{\pi}, \mathbf{q}, \mathbf{p})$ of the
second decoded user (interference-free) under decoding order `ord` and powers `p₁, p₂`. -/
def sicSecondRate (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (ord : DecodingOrder)
    (p₁ p₂ : ℝ) : ℝ :=
  Real.logb 2
    (1 + ((if ord.secondUser = 0 then p₁ else p₂) *
      ‖effectiveChannel c q ord.secondUser‖ ^ 2) / c.σSq)

/-- Definitional unfolding of `sicSecondRate`. -/
lemma sicSecondRate_def (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (ord : DecodingOrder)
    (p₁ p₂ : ℝ) :
    sicSecondRate c q ord p₁ p₂ =
      Real.logb 2
        (1 + ((if ord.secondUser = 0 then p₁ else p₂) *
          ‖effectiveChannel c q ord.secondUser‖ ^ 2) / c.σSq) :=
  rfl

/-- Explicit `sicSecondRate` formula under `DecodingOrder.orderI`. -/
theorem sicSecondRate_orderI (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (p₁ p₂ : ℝ) :
    sicSecondRate c q .orderI p₁ p₂ =
      Real.logb 2 (1 + (p₁ * ‖effectiveChannel c q 0‖ ^ 2) / c.σSq) := by
  simp [sicSecondRate_def]

/-- Explicit `sicSecondRate` formula under `DecodingOrder.orderII`. -/
theorem sicSecondRate_orderII (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (p₁ p₂ : ℝ) :
    sicSecondRate c q .orderII p₁ p₂ =
      Real.logb 2 (1 + (p₂ * ‖effectiveChannel c q 1‖ ^ 2) / c.σSq) := by
  simp [sicSecondRate_def]

/-- Achievable uplink rate of user `k : Fin 2` under SIC decoding order `ord`. -/
def sicUserRate (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (ord : DecodingOrder)
    (p₁ p₂ : ℝ) (k : Fin 2) : ℝ :=
  if k = ord.firstUser then sicFirstRate c q ord p₁ p₂ else sicSecondRate c q ord p₁ p₂

/-- Definitional unfolding of `sicUserRate`. -/
lemma sicUserRate_def (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (ord : DecodingOrder)
    (p₁ p₂ : ℝ) (k : Fin 2) :
    sicUserRate c q ord p₁ p₂ k =
      if k = ord.firstUser then sicFirstRate c q ord p₁ p₂ else sicSecondRate c q ord p₁ p₂ := rfl

/-- Evaluating `sicUserRate` at `ord.firstUser` yields `sicFirstRate`. -/
@[simp, grind =] theorem sicUserRate_firstUser (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ)
    (ord : DecodingOrder) (p₁ p₂ : ℝ) :
    sicUserRate c q ord p₁ p₂ ord.firstUser = sicFirstRate c q ord p₁ p₂ := by
  simp [sicUserRate_def]

/-- Evaluating `sicUserRate` at `ord.secondUser` yields `sicSecondRate`. -/
@[simp, grind =] theorem sicUserRate_secondUser (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ)
    (ord : DecodingOrder) (p₁ p₂ : ℝ) :
    sicUserRate c q ord p₁ p₂ ord.secondUser = sicSecondRate c q ord p₁ p₂ := by
  simp [sicUserRate_def, ord.firstUser_ne_secondUser.symm]

/-- User 1's SIC rate under `DecodingOrder.orderI` equals `sicSecondRate`. -/
theorem sicUserRate_orderI_zero (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (p₁ p₂ : ℝ) :
    sicUserRate c q .orderI p₁ p₂ 0 = sicSecondRate c q .orderI p₁ p₂ := by
  simp [sicUserRate_def]

/-- User 2's SIC rate under `DecodingOrder.orderI` equals `sicFirstRate`. -/
theorem sicUserRate_orderI_one (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (p₁ p₂ : ℝ) :
    sicUserRate c q .orderI p₁ p₂ 1 = sicFirstRate c q .orderI p₁ p₂ := by
  simp [sicUserRate_def]

/-- User 1's SIC rate under `DecodingOrder.orderII` equals `sicFirstRate`. -/
theorem sicUserRate_orderII_zero (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (p₁ p₂ : ℝ) :
    sicUserRate c q .orderII p₁ p₂ 0 = sicFirstRate c q .orderII p₁ p₂ := by
  simp [sicUserRate_def]

/-- User 2's SIC rate under `DecodingOrder.orderII` equals `sicSecondRate`. -/
theorem sicUserRate_orderII_one (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (p₁ p₂ : ℝ) :
    sicUserRate c q .orderII p₁ p₂ 1 = sicSecondRate c q .orderII p₁ p₂ := by
  simp [sicUserRate_def]

/-- Single-user capacity bound $r_k^{\mathrm{U}}(\mathbf{q}) = \log_2(1 + P_k \lvert
h_k(\mathbf{q}) \rvert^2 / \sigma^2)$ for user `k` under PASS. -/
def perUserRate (c : WaveguideConfig) {N : ℕ} (Pₖ : ℝ) (q : Fin N → ℝ) (k : Fin 2) : ℝ :=
  Real.logb 2 (1 + Pₖ * ‖effectiveChannel c q k‖ ^ 2 / c.σSq)

/-- Definitional unfolding of `perUserRate`. -/
lemma perUserRate_def (c : WaveguideConfig) {N : ℕ} (Pₖ : ℝ) (q : Fin N → ℝ) (k : Fin 2) :
    perUserRate c Pₖ q k = Real.logb 2 (1 + Pₖ * ‖effectiveChannel c q k‖ ^ 2 / c.σSq) := rfl

/-- Sum-rate capacity bound $r_{1,2}^{\mathrm{U}}(\mathbf{q}) = \log_2(1 + (P_1 \lvert
h_1(\mathbf{q}) \rvert^2 + P_2 \lvert h_2(\mathbf{q}) \rvert^2) / \sigma^2)$ under PASS. -/
def sumRateBound (c : WaveguideConfig) {N : ℕ} (P₁ P₂ : ℝ) (q : Fin N → ℝ) : ℝ :=
  Real.logb 2
    (1 + (P₁ * ‖effectiveChannel c q 0‖ ^ 2 + P₂ * ‖effectiveChannel c q 1‖ ^ 2) / c.σSq)

/-- Definitional unfolding of `sumRateBound`. -/
lemma sumRateBound_def (c : WaveguideConfig) {N : ℕ} (P₁ P₂ : ℝ) (q : Fin N → ℝ) :
    sumRateBound c P₁ P₂ q =
      Real.logb 2
        (1 + (P₁ * ‖effectiveChannel c q 0‖ ^ 2 + P₂ * ‖effectiveChannel c q 1‖ ^ 2) / c.σSq) :=
  rfl

/-- Single-user capacity bound $\log_2(1 + P_k \lvert h_k^{\mathrm{f}} \rvert^2 / \sigma^2)$ for
user `k` in the conventional fixed-antenna system. -/
def fixedPerUserRate (c : WaveguideConfig) (Pₖ : ℝ) (k : Fin 2) : ℝ :=
  Real.logb 2 (1 + Pₖ * ‖fixedChannel c k‖ ^ 2 / c.σSq)

/-- Definitional unfolding of `fixedPerUserRate`. -/
lemma fixedPerUserRate_def (c : WaveguideConfig) (Pₖ : ℝ) (k : Fin 2) :
    fixedPerUserRate c Pₖ k = Real.logb 2 (1 + Pₖ * ‖fixedChannel c k‖ ^ 2 / c.σSq) := rfl

/-- Sum-rate capacity bound $\log_2(1 + (P_1 \lvert h_1^{\mathrm{f}} \rvert^2 + P_2 \lvert
h_2^{\mathrm{f}} \rvert^2) / \sigma^2)$ in the conventional fixed-antenna system. -/
def fixedSumRateBound (c : WaveguideConfig) (P₁ P₂ : ℝ) : ℝ :=
  Real.logb 2 (1 + (P₁ * ‖fixedChannel c 0‖ ^ 2 + P₂ * ‖fixedChannel c 1‖ ^ 2) / c.σSq)

/-- Definitional unfolding of `fixedSumRateBound`. -/
lemma fixedSumRateBound_def (c : WaveguideConfig) (P₁ P₂ : ℝ) :
    fixedSumRateBound c P₁ P₂ =
      Real.logb 2 (1 + (P₁ * ‖fixedChannel c 0‖ ^ 2 + P₂ * ‖fixedChannel c 1‖ ^ 2) / c.σSq) :=
  rfl

/-- Uplink capacity region $\mathcal{C}_{\mathrm{f}}^{\mathrm{U}}$ of the conventional
fixed-antenna benchmark. -/
def fixedCapacityRegion (c : WaveguideConfig) (P₁ P₂ : ℝ) : Set (ℝ × ℝ) :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 ≤ fixedPerUserRate c P₁ 0 ∧ r.2 ≤ fixedPerUserRate c P₂ 1 ∧
    r.1 + r.2 ≤ fixedSumRateBound c P₁ P₂}

/-- Definitional unfolding of `fixedCapacityRegion`. -/
lemma fixedCapacityRegion_def (c : WaveguideConfig) (P₁ P₂ : ℝ) :
    fixedCapacityRegion c P₁ P₂ =
      {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 ≤ fixedPerUserRate c P₁ 0 ∧ r.2 ≤ fixedPerUserRate c P₂ 1 ∧
        r.1 + r.2 ≤ fixedSumRateBound c P₁ P₂} := rfl

/-- Membership characterization for `fixedCapacityRegion`. -/
@[simp, grind =] theorem mem_fixedCapacityRegion_iff (c : WaveguideConfig) (P₁ P₂ : ℝ)
    (r : ℝ × ℝ) :
    r ∈ fixedCapacityRegion c P₁ P₂ ↔
      0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 ≤ fixedPerUserRate c P₁ 0 ∧ r.2 ≤ fixedPerUserRate c P₂ 1 ∧
        r.1 + r.2 ≤ fixedSumRateBound c P₁ P₂ := Iff.rfl

/-- Fixed-beamformer uplink capacity region $\mathcal{C}^{\mathrm{U}}(\mathbf{q})$ of the PASS
for a specific pinching beamformer `q : Fin N → ℝ`. -/
def uplinkSpecificCapacityRegion (c : WaveguideConfig) {N : ℕ} (P₁ P₂ : ℝ)
    (q : Fin N → ℝ) : Set (ℝ × ℝ) :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 ≤ perUserRate c P₁ q 0 ∧ r.2 ≤ perUserRate c P₂ q 1 ∧
    r.1 + r.2 ≤ sumRateBound c P₁ P₂ q}

/-- Definitional unfolding of `uplinkSpecificCapacityRegion`. -/
lemma uplinkSpecificCapacityRegion_def (c : WaveguideConfig) {N : ℕ} (P₁ P₂ : ℝ)
    (q : Fin N → ℝ) :
    uplinkSpecificCapacityRegion c P₁ P₂ q =
      {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 ≤ perUserRate c P₁ q 0 ∧ r.2 ≤ perUserRate c P₂ q 1 ∧
        r.1 + r.2 ≤ sumRateBound c P₁ P₂ q} := rfl

/-- Membership characterization for `uplinkSpecificCapacityRegion`. -/
@[simp, grind =] theorem mem_uplinkSpecificCapacityRegion_iff (c : WaveguideConfig) {N : ℕ}
    (P₁ P₂ : ℝ) (q : Fin N → ℝ) (r : ℝ × ℝ) :
    r ∈ uplinkSpecificCapacityRegion c P₁ P₂ q ↔
      0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1 ≤ perUserRate c P₁ q 0 ∧ r.2 ≤ perUserRate c P₂ q 1 ∧
        r.1 + r.2 ≤ sumRateBound c P₁ P₂ q := Iff.rfl

/-- Full uplink capacity region $\mathcal{C}^{\mathrm{U}}$ of an $N$-antenna PASS, defined as the
convex hull over time sharing of $\bigcup_{\mathbf{q} \in \mathcal{P}}
\mathcal{C}^{\mathrm{U}}(\mathbf{q})$. -/
def uplinkCapacityRegion (c : WaveguideConfig) (N : ℕ) (P₁ P₂ : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ
    (⋃ q ∈ {q : Fin N → ℝ | IsFeasibleBeamformer c q}, uplinkSpecificCapacityRegion c P₁ P₂ q)

/-- Definitional unfolding of `uplinkCapacityRegion`. -/
lemma uplinkCapacityRegion_def (c : WaveguideConfig) (N : ℕ) (P₁ P₂ : ℝ) :
    uplinkCapacityRegion c N P₁ P₂ =
      convexHull ℝ
        (⋃ q ∈ {q : Fin N → ℝ | IsFeasibleBeamformer c q},
          uplinkSpecificCapacityRegion c P₁ P₂ q) := rfl

/-- SIC corner-point box $\mathcal{C}_{\bm{\pi}}^{\mathrm{U}}(\mathbf{q}) =
[0, \mathcal{R}_1^{\mathrm{U}}] \times [0, \mathcal{R}_2^{\mathrm{U}}]$ associated with decoding
order `ord` and beamformer `q`. -/
def cornerBox (c : WaveguideConfig) {N : ℕ} (P₁ P₂ : ℝ) (ord : DecodingOrder)
    (q : Fin N → ℝ) : Set (ℝ × ℝ) :=
  {r | r.1 ∈ Set.Icc 0 (sicUserRate c q ord P₁ P₂ 0) ∧
    r.2 ∈ Set.Icc 0 (sicUserRate c q ord P₁ P₂ 1)}

/-- Definitional unfolding of `cornerBox`. -/
lemma cornerBox_def (c : WaveguideConfig) {N : ℕ} (P₁ P₂ : ℝ) (ord : DecodingOrder)
    (q : Fin N → ℝ) :
    cornerBox c P₁ P₂ ord q =
      {r | r.1 ∈ Set.Icc 0 (sicUserRate c q ord P₁ P₂ 0) ∧
        r.2 ∈ Set.Icc 0 (sicUserRate c q ord P₁ P₂ 1)} := rfl

/-- Membership characterization for `cornerBox`. -/
@[simp, grind =] theorem mem_cornerBox_iff (c : WaveguideConfig) {N : ℕ} (P₁ P₂ : ℝ)
    (ord : DecodingOrder) (q : Fin N → ℝ) (r : ℝ × ℝ) :
    r ∈ cornerBox c P₁ P₂ ord q ↔
      r.1 ∈ Set.Icc 0 (sicUserRate c q ord P₁ P₂ 0) ∧
        r.2 ∈ Set.Icc 0 (sicUserRate c q ord P₁ P₂ 1) := Iff.rfl

/-- Feasibility predicate for the general rate-profile sum-rate maximization problem with variable
powers `p₁ ∈ [0, P₁]` and `p₂ ∈ [0, P₂]`. -/
def IsRateProfileFeasible (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder) (α P₁ P₂ : ℝ)
    (q : Fin N → ℝ) (R p₁ p₂ : ℝ) : Prop :=
  IsFeasibleBeamformer c q ∧ 0 ≤ R ∧ p₁ ∈ Set.Icc 0 P₁ ∧ p₂ ∈ Set.Icc 0 P₂ ∧
    α * R ≤ sicFirstRate c q ord p₁ p₂ ∧ (1 - α) * R ≤ sicSecondRate c q ord p₁ p₂

/-- Definitional unfolding of `IsRateProfileFeasible`. -/
lemma isRateProfileFeasible_def (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (R p₁ p₂ : ℝ) :
    IsRateProfileFeasible c ord α P₁ P₂ q R p₁ p₂ ↔
      IsFeasibleBeamformer c q ∧ 0 ≤ R ∧ p₁ ∈ Set.Icc 0 P₁ ∧ p₂ ∈ Set.Icc 0 P₂ ∧
        α * R ≤ sicFirstRate c q ord p₁ p₂ ∧ (1 - α) * R ≤ sicSecondRate c q ord p₁ p₂ :=
  Iff.rfl

/-- Equivalence characterization of `IsRateProfileFeasible`. -/
@[simp, grind =] theorem isRateProfileFeasible_iff (c : WaveguideConfig) {N : ℕ}
    (ord : DecodingOrder) (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (R p₁ p₂ : ℝ) :
    IsRateProfileFeasible c ord α P₁ P₂ q R p₁ p₂ ↔
      IsFeasibleBeamformer c q ∧ 0 ≤ R ∧ p₁ ∈ Set.Icc 0 P₁ ∧ p₂ ∈ Set.Icc 0 P₂ ∧
        α * R ≤ sicFirstRate c q ord p₁ p₂ ∧ (1 - α) * R ≤ sicSecondRate c q ord p₁ p₂ :=
  Iff.rfl

/-- Feasibility predicate for the simplified rate-profile sum-rate maximization problem at full
transmit powers `p₁ = P₁`, `p₂ = P₂`. -/
def IsSimplifiedRateProfileFeasible (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (R : ℝ) : Prop :=
  IsFeasibleBeamformer c q ∧ 0 ≤ R ∧
    α * R ≤ sicFirstRate c q ord P₁ P₂ ∧ (1 - α) * R ≤ sicSecondRate c q ord P₁ P₂

/-- Definitional unfolding of `IsSimplifiedRateProfileFeasible`. -/
lemma isSimplifiedRateProfileFeasible_def (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (R : ℝ) :
    IsSimplifiedRateProfileFeasible c ord α P₁ P₂ q R ↔
      IsFeasibleBeamformer c q ∧ 0 ≤ R ∧
        α * R ≤ sicFirstRate c q ord P₁ P₂ ∧ (1 - α) * R ≤ sicSecondRate c q ord P₁ P₂ :=
  Iff.rfl

/-- Equivalence characterization of `IsSimplifiedRateProfileFeasible`. -/
@[simp, grind =] theorem isSimplifiedRateProfileFeasible_iff (c : WaveguideConfig) {N : ℕ}
    (ord : DecodingOrder) (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (R : ℝ) :
    IsSimplifiedRateProfileFeasible c ord α P₁ P₂ q R ↔
      IsFeasibleBeamformer c q ∧ 0 ≤ R ∧
        α * R ≤ sicFirstRate c q ord P₁ P₂ ∧ (1 - α) * R ≤ sicSecondRate c q ord P₁ P₂ :=
  Iff.rfl

/-- When `0 ≤ P₁` and `0 ≤ P₂`, simplified rate-profile feasibility coincides with general
rate-profile feasibility evaluated at full powers `(P₁, P₂)`. -/
theorem isSimplifiedRateProfileFeasible_iff_isRateProfileFeasible (c : WaveguideConfig) {N : ℕ}
    (ord : DecodingOrder) (α : ℝ) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (q : Fin N → ℝ)
    (R : ℝ) :
    IsSimplifiedRateProfileFeasible c ord α P₁ P₂ q R ↔
      IsRateProfileFeasible c ord α P₁ P₂ q R P₁ P₂ := by
  simp [hP₁, hP₂]

/-! ### Basic properties of SIC rates, capacity bounds, and MAC capacity pentagons -/

/-- Nonnegativity of `sicFirstRate` when `0 ≤ p₁`, `0 ≤ p₂`, and `0 < c.σSq`. -/
theorem sicFirstRate_nonneg (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (ord : DecodingOrder)
    {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hσ : 0 < c.σSq) :
    0 ≤ sicFirstRate c q ord p₁ p₂ := by
  rw [sicFirstRate_def]
  apply Real.logb_nonneg (by norm_num)
  have hpfirst : 0 ≤ (if ord.firstUser = 0 then p₁ else p₂) := by split_ifs <;> assumption
  have hpsecond : 0 ≤ (if ord.secondUser = 0 then p₁ else p₂) := by split_ifs <;> assumption
  have hnum : 0 ≤ (if ord.firstUser = 0 then p₁ else p₂) *
      ‖effectiveChannel c q ord.firstUser‖ ^ 2 :=
    mul_nonneg hpfirst (sq_nonneg _)
  have hden : 0 < (if ord.secondUser = 0 then p₁ else p₂) *
      ‖effectiveChannel c q ord.secondUser‖ ^ 2 + c.σSq :=
    add_pos_of_nonneg_of_pos (mul_nonneg hpsecond (sq_nonneg _)) hσ
  linarith [div_nonneg hnum hden.le]

/-- Nonnegativity of `sicSecondRate` when `0 ≤ p₁`, `0 ≤ p₂`, and `0 < c.σSq`. -/
theorem sicSecondRate_nonneg (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (ord : DecodingOrder)
    {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hσ : 0 < c.σSq) :
    0 ≤ sicSecondRate c q ord p₁ p₂ := by
  rw [sicSecondRate_def]
  apply Real.logb_nonneg (by norm_num)
  have hpsecond : 0 ≤ (if ord.secondUser = 0 then p₁ else p₂) := by split_ifs <;> assumption
  have hnum : 0 ≤ (if ord.secondUser = 0 then p₁ else p₂) *
      ‖effectiveChannel c q ord.secondUser‖ ^ 2 :=
    mul_nonneg hpsecond (sq_nonneg _)
  linarith [div_nonneg hnum hσ.le]

/-- Nonnegativity of `sicUserRate` when `0 ≤ p₁`, `0 ≤ p₂`, and `0 < c.σSq`. -/
theorem sicUserRate_nonneg (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (ord : DecodingOrder)
    {p₁ p₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hσ : 0 < c.σSq) (k : Fin 2) :
    0 ≤ sicUserRate c q ord p₁ p₂ k := by
  rw [sicUserRate_def]
  split_ifs
  · exact sicFirstRate_nonneg c q ord hp₁ hp₂ hσ
  · exact sicSecondRate_nonneg c q ord hp₁ hp₂ hσ

/-- Nonnegativity of `perUserRate` when `0 ≤ Pₖ` and `0 < c.σSq`. -/
theorem perUserRate_nonneg (c : WaveguideConfig) {N : ℕ} {Pₖ : ℝ} (hP : 0 ≤ Pₖ)
    (hσ : 0 < c.σSq) (q : Fin N → ℝ) (k : Fin 2) : 0 ≤ perUserRate c Pₖ q k := by
  rw [perUserRate_def]
  apply Real.logb_nonneg (by norm_num)
  have hnum : 0 ≤ Pₖ * ‖effectiveChannel c q k‖ ^ 2 := mul_nonneg hP (sq_nonneg _)
  linarith [div_nonneg hnum hσ.le]

/-- Nonnegativity of `sumRateBound` when `0 ≤ P₁`, `0 ≤ P₂`, and `0 < c.σSq`. -/
theorem sumRateBound_nonneg (c : WaveguideConfig) {N : ℕ} {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁)
    (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq) (q : Fin N → ℝ) : 0 ≤ sumRateBound c P₁ P₂ q := by
  rw [sumRateBound_def]
  apply Real.logb_nonneg (by norm_num)
  have hnum : 0 ≤ P₁ * ‖effectiveChannel c q 0‖ ^ 2 + P₂ * ‖effectiveChannel c q 1‖ ^ 2 :=
    add_nonneg (mul_nonneg hP₁ (sq_nonneg _)) (mul_nonneg hP₂ (sq_nonneg _))
  linarith [div_nonneg hnum hσ.le]

/-- Under any SIC decoding order `ord`, the sum of the first and second decoded rates equals
`sumRateBound` when `0 ≤ P₁`, `0 ≤ P₂`, and `0 < c.σSq`. -/
theorem sicFirstRate_add_sicSecondRate_eq_sumRateBound (c : WaveguideConfig) {N : ℕ}
    (q : Fin N → ℝ) (ord : DecodingOrder) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hσ : 0 < c.σSq) :
    sicFirstRate c q ord P₁ P₂ + sicSecondRate c q ord P₁ P₂ = sumRateBound c P₁ P₂ q := by
  have ha : 0 ≤ P₁ * ‖effectiveChannel c q 0‖ ^ 2 := mul_nonneg hP₁ (sq_nonneg _)
  have hb : 0 ≤ P₂ * ‖effectiveChannel c q 1‖ ^ 2 := mul_nonneg hP₂ (sq_nonneg _)
  cases ord
  · rw [sicFirstRate_orderI, sicSecondRate_orderI, sumRateBound_def]
    have hpos1 : 0 < 1 + (P₂ * ‖effectiveChannel c q 1‖ ^ 2) /
        (P₁ * ‖effectiveChannel c q 0‖ ^ 2 + c.σSq) := by
      have hden : 0 < P₁ * ‖effectiveChannel c q 0‖ ^ 2 + c.σSq := by linarith
      linarith [div_nonneg hb hden.le]
    have hpos2 : 0 < 1 + (P₁ * ‖effectiveChannel c q 0‖ ^ 2) / c.σSq := by
      linarith [div_nonneg ha hσ.le]
    rw [← Real.logb_mul hpos1.ne' hpos2.ne']
    congr 1
    have hden : P₁ * ‖effectiveChannel c q 0‖ ^ 2 + c.σSq ≠ 0 := by linarith
    field_simp [hden, hσ.ne']
    ring
  · rw [sicFirstRate_orderII, sicSecondRate_orderII, sumRateBound_def]
    have hpos1 : 0 < 1 + (P₁ * ‖effectiveChannel c q 0‖ ^ 2) /
        (P₂ * ‖effectiveChannel c q 1‖ ^ 2 + c.σSq) := by
      have hden : 0 < P₂ * ‖effectiveChannel c q 1‖ ^ 2 + c.σSq := by linarith
      linarith [div_nonneg ha hden.le]
    have hpos2 : 0 < 1 + (P₂ * ‖effectiveChannel c q 1‖ ^ 2) / c.σSq := by
      linarith [div_nonneg hb hσ.le]
    rw [← Real.logb_mul hpos1.ne' hpos2.ne']
    congr 1
    have hden : P₂ * ‖effectiveChannel c q 1‖ ^ 2 + c.σSq ≠ 0 := by linarith
    field_simp [hden, hσ.ne']
    ring

/-- Under `orderI`, the second-decoded rate equals user 1's interference-free rate
`perUserRate c P₁ q 0`. -/
theorem sicSecondRate_orderI_eq_perUserRate (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ)
    (P₁ P₂ : ℝ) :
    sicSecondRate c q .orderI P₁ P₂ = perUserRate c P₁ q 0 := by
  rw [sicSecondRate_orderI, perUserRate_def]

/-- Under `orderII`, the second-decoded rate equals user 2's interference-free rate
`perUserRate c P₂ q 1`. -/
theorem sicSecondRate_orderII_eq_perUserRate (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ)
    (P₁ P₂ : ℝ) :
    sicSecondRate c q .orderII P₁ P₂ = perUserRate c P₂ q 1 := by
  rw [sicSecondRate_orderII, perUserRate_def]

/-- Under `orderI`, the first-decoded rate is bounded above by user 2's interference-free rate
`perUserRate c P₂ q 1`. -/
theorem sicFirstRate_orderI_le_perUserRate (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq) :
    sicFirstRate c q .orderI P₁ P₂ ≤ perUserRate c P₂ q 1 := by
  rw [sicFirstRate_orderI, perUserRate_def]
  have ha : 0 ≤ P₁ * ‖effectiveChannel c q 0‖ ^ 2 := mul_nonneg hP₁ (sq_nonneg _)
  have hb : 0 ≤ P₂ * ‖effectiveChannel c q 1‖ ^ 2 := mul_nonneg hP₂ (sq_nonneg _)
  have hden : 0 < P₁ * ‖effectiveChannel c q 0‖ ^ 2 + c.σSq := by linarith
  have hpos1 : 0 < 1 + (P₂ * ‖effectiveChannel c q 1‖ ^ 2) /
      (P₁ * ‖effectiveChannel c q 0‖ ^ 2 + c.σSq) := by
    linarith [div_nonneg hb hden.le]
  apply Real.logb_le_logb_of_le (by norm_num) hpos1
  gcongr
  linarith

/-- Under `orderII`, the first-decoded rate is bounded above by user 1's interference-free rate
`perUserRate c P₁ q 0`. -/
theorem sicFirstRate_orderII_le_perUserRate (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq) :
    sicFirstRate c q .orderII P₁ P₂ ≤ perUserRate c P₁ q 0 := by
  rw [sicFirstRate_orderII, perUserRate_def]
  have ha : 0 ≤ P₁ * ‖effectiveChannel c q 0‖ ^ 2 := mul_nonneg hP₁ (sq_nonneg _)
  have hb : 0 ≤ P₂ * ‖effectiveChannel c q 1‖ ^ 2 := mul_nonneg hP₂ (sq_nonneg _)
  have hden : 0 < P₂ * ‖effectiveChannel c q 1‖ ^ 2 + c.σSq := by linarith
  have hpos1 : 0 < 1 + (P₁ * ‖effectiveChannel c q 0‖ ^ 2) /
      (P₂ * ‖effectiveChannel c q 1‖ ^ 2 + c.σSq) := by
    linarith [div_nonneg ha hden.le]
  apply Real.logb_le_logb_of_le (by norm_num) hpos1
  gcongr
  linarith

/-- User 1's individual rate bound does not exceed the sum-rate bound when `0 ≤ P₁`, `0 ≤ P₂`, and
`0 < c.σSq`. -/
theorem perUserRate_le_sumRateBound_zero (c : WaveguideConfig) {N : ℕ} {P₁ P₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq) (q : Fin N → ℝ) :
    perUserRate c P₁ q 0 ≤ sumRateBound c P₁ P₂ q := by
  have h1 := sicFirstRate_nonneg c q .orderI hP₁ hP₂ hσ
  have hsum := sicFirstRate_add_sicSecondRate_eq_sumRateBound c q .orderI hP₁ hP₂ hσ
  rw [sicSecondRate_orderI_eq_perUserRate] at hsum
  linarith

/-- User 2's individual rate bound does not exceed the sum-rate bound when `0 ≤ P₁`, `0 ≤ P₂`, and
`0 < c.σSq`. -/
theorem perUserRate_le_sumRateBound_one (c : WaveguideConfig) {N : ℕ} {P₁ P₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq) (q : Fin N → ℝ) :
    perUserRate c P₂ q 1 ≤ sumRateBound c P₁ P₂ q := by
  have h1 := sicFirstRate_nonneg c q .orderII hP₁ hP₂ hσ
  have hsum := sicFirstRate_add_sicSecondRate_eq_sumRateBound c q .orderII hP₁ hP₂ hσ
  rw [sicSecondRate_orderII_eq_perUserRate] at hsum
  linarith

/-- Single-pinch effective rate at `qF` agrees with `fixedPerUserRate`. -/
theorem fixedPerUserRate_eq_perUserRate_single (c : WaveguideConfig) (Pₖ : ℝ) (k : Fin 2) :
    fixedPerUserRate c Pₖ k = perUserRate c Pₖ (fun _ : Fin 1 ↦ c.qF) k := by
  rw [fixedPerUserRate_def, perUserRate_def, fixedChannel_def]
  have hnorm : ‖effectiveChannel c (fun _ : Fin 1 ↦ c.qF) k‖ ^ 2 =
      ‖spatialChannel c k c.qF‖ ^ 2 :=
    normSq_effectiveChannel_single_eq_normSq_spatialChannel c c.qF k
  rw [hnorm]

/-- Single-pinch sum-rate bound at `qF` agrees with `fixedSumRateBound`. -/
theorem fixedSumRateBound_eq_sumRateBound_single (c : WaveguideConfig) (P₁ P₂ : ℝ) :
    fixedSumRateBound c P₁ P₂ = sumRateBound c P₁ P₂ (fun _ : Fin 1 ↦ c.qF) := by
  rw [fixedSumRateBound_def, sumRateBound_def, fixedChannel_def, fixedChannel_def]
  have h0 : ‖effectiveChannel c (fun _ : Fin 1 ↦ c.qF) 0‖ ^ 2 = ‖spatialChannel c 0 c.qF‖ ^ 2 :=
    normSq_effectiveChannel_single_eq_normSq_spatialChannel c c.qF 0
  have h1 : ‖effectiveChannel c (fun _ : Fin 1 ↦ c.qF) 1‖ ^ 2 = ‖spatialChannel c 1 c.qF‖ ^ 2 :=
    normSq_effectiveChannel_single_eq_normSq_spatialChannel c c.qF 1
  rw [h0, h1]

/-- Fixed-antenna capacity region equals the single-pinch capacity region at `fun _ ↦ c.qF`. -/
theorem fixedCapacityRegion_eq_uplinkSpecificCapacityRegion_single (c : WaveguideConfig)
    (P₁ P₂ : ℝ) :
    fixedCapacityRegion c P₁ P₂ = uplinkSpecificCapacityRegion c P₁ P₂ (fun _ : Fin 1 ↦ c.qF) := by
  ext r
  simp only [mem_fixedCapacityRegion_iff, mem_uplinkSpecificCapacityRegion_iff,
    fixedPerUserRate_eq_perUserRate_single, fixedSumRateBound_eq_sumRateBound_single]

/-- Specific uplink capacity region is invariant under permuting the antenna indices. -/
theorem uplinkSpecificCapacityRegion_comp_equiv (c : WaveguideConfig) {N : ℕ} (P₁ P₂ : ℝ)
    (q : Fin N → ℝ) (σ : Fin N ≃ Fin N) :
    uplinkSpecificCapacityRegion c P₁ P₂ (q ∘ σ) = uplinkSpecificCapacityRegion c P₁ P₂ q := by
  ext r
  simp only [mem_uplinkSpecificCapacityRegion_iff, perUserRate_def, sumRateBound_def,
    effectiveChannel_comp_equiv]

/-- Every SIC corner box is contained in `uplinkSpecificCapacityRegion` when `0 ≤ P₁`, `0 ≤ P₂`,
and `0 < c.σSq`. -/
theorem cornerBox_subset_uplinkSpecificCapacityRegion (c : WaveguideConfig) {N : ℕ}
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq) (ord : DecodingOrder)
    (q : Fin N → ℝ) :
    cornerBox c P₁ P₂ ord q ⊆ uplinkSpecificCapacityRegion c P₁ P₂ q := by
  intro r hr
  rw [mem_cornerBox_iff] at hr
  rw [mem_uplinkSpecificCapacityRegion_iff]
  have hsum := sicFirstRate_add_sicSecondRate_eq_sumRateBound c q ord hP₁ hP₂ hσ
  cases ord
  · rw [sicUserRate_orderI_zero, sicUserRate_orderI_one] at hr
    have h0 : sicSecondRate c q .orderI P₁ P₂ = perUserRate c P₁ q 0 :=
      sicSecondRate_orderI_eq_perUserRate c q P₁ P₂
    have h1 : sicFirstRate c q .orderI P₁ P₂ ≤ perUserRate c P₂ q 1 :=
      sicFirstRate_orderI_le_perUserRate c q hP₁ hP₂ hσ
    exact ⟨hr.1.1, hr.2.1, hr.1.2.trans_eq h0, hr.2.2.trans h1, by linarith [hr.1.2, hr.2.2]⟩
  · rw [sicUserRate_orderII_zero, sicUserRate_orderII_one] at hr
    have h0 : sicFirstRate c q .orderII P₁ P₂ ≤ perUserRate c P₁ q 0 :=
      sicFirstRate_orderII_le_perUserRate c q hP₁ hP₂ hσ
    have h1 : sicSecondRate c q .orderII P₁ P₂ = perUserRate c P₂ q 1 :=
      sicSecondRate_orderII_eq_perUserRate c q P₁ P₂
    exact ⟨hr.1.1, hr.2.1, hr.1.2.trans h0, hr.2.2.trans_eq h1, by linarith [hr.1.2, hr.2.2]⟩

/-- For any beamformer `q`, `uplinkSpecificCapacityRegion c P₁ P₂ q` is convex. -/
theorem convex_uplinkSpecificCapacityRegion (c : WaveguideConfig) {N : ℕ} (P₁ P₂ : ℝ)
    (q : Fin N → ℝ) : Convex ℝ (uplinkSpecificCapacityRegion c P₁ P₂ q) := by
  intro x hx y hy a b ha hb hab
  rw [mem_uplinkSpecificCapacityRegion_iff] at hx hy ⊢
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  refine ⟨by nlinarith, by nlinarith, ?_, ?_, ?_⟩
  · have hax : a * x.1 ≤ a * perUserRate c P₁ q 0 := mul_le_mul_of_nonneg_left hx.2.2.1 ha
    have hby : b * y.1 ≤ b * perUserRate c P₁ q 0 := mul_le_mul_of_nonneg_left hy.2.2.1 hb
    nlinarith
  · have hax : a * x.2 ≤ a * perUserRate c P₂ q 1 := mul_le_mul_of_nonneg_left hx.2.2.2.1 ha
    have hby : b * y.2 ≤ b * perUserRate c P₂ q 1 := mul_le_mul_of_nonneg_left hy.2.2.2.1 hb
    nlinarith
  · have hax : a * (x.1 + x.2) ≤ a * sumRateBound c P₁ P₂ q :=
      mul_le_mul_of_nonneg_left hx.2.2.2.2 ha
    have hby : b * (y.1 + y.2) ≤ b * sumRateBound c P₁ P₂ q :=
      mul_le_mul_of_nonneg_left hy.2.2.2.2 hb
    nlinarith

/-- For any beamformer `q`, `uplinkSpecificCapacityRegion c P₁ P₂ q` is compact. -/
theorem isCompact_uplinkSpecificCapacityRegion (c : WaveguideConfig) {N : ℕ} (P₁ P₂ : ℝ)
    (q : Fin N → ℝ) : IsCompact (uplinkSpecificCapacityRegion c P₁ P₂ q) := by
  have hrect : IsCompact
      ((Set.Icc 0 (perUserRate c P₁ q 0)) ×ˢ (Set.Icc 0 (perUserRate c P₂ q 1))) :=
    isCompact_Icc.prod isCompact_Icc
  have hhalf : IsClosed {r : ℝ × ℝ | r.1 + r.2 ≤ sumRateBound c P₁ P₂ q} :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const
  have heq : uplinkSpecificCapacityRegion c P₁ P₂ q =
      ((Set.Icc 0 (perUserRate c P₁ q 0)) ×ˢ (Set.Icc 0 (perUserRate c P₂ q 1))) ∩
        {r : ℝ × ℝ | r.1 + r.2 ≤ sumRateBound c P₁ P₂ q} := by
    ext r
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, Set.mem_ofPred_eq,
      mem_uplinkSpecificCapacityRegion_iff]
    tauto
  rw [heq]
  exact hrect.inter_right hhalf

/-- The origin `(0, 0)` belongs to `uplinkSpecificCapacityRegion c P₁ P₂ q` when `0 ≤ P₁`,
`0 ≤ P₂`, and `0 < c.σSq`. -/
theorem zero_mem_uplinkSpecificCapacityRegion (c : WaveguideConfig) {N : ℕ} {P₁ P₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq) (q : Fin N → ℝ) :
    (0 : ℝ × ℝ) ∈ uplinkSpecificCapacityRegion c P₁ P₂ q := by
  rw [mem_uplinkSpecificCapacityRegion_iff]
  exact ⟨le_rfl, le_rfl, perUserRate_nonneg c hP₁ hσ q 0, perUserRate_nonneg c hP₂ hσ q 1,
    by simpa using sumRateBound_nonneg c hP₁ hP₂ hσ q⟩

/-- The MAC capacity pentagon `uplinkSpecificCapacityRegion c P₁ P₂ q` equals the convex hull of
the union of its two SIC corner boxes `cornerBox orderI` and `cornerBox orderII`. -/
theorem uplinkSpecificCapacityRegion_eq_convexHull_cornerBox (c : WaveguideConfig) {N : ℕ}
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq) (q : Fin N → ℝ) :
    uplinkSpecificCapacityRegion c P₁ P₂ q =
      convexHull ℝ (cornerBox c P₁ P₂ .orderI q ∪ cornerBox c P₁ P₂ .orderII q) := by
  apply Set.Subset.antisymm
  · intro r hr
    rw [mem_uplinkSpecificCapacityRegion_iff] at hr
    rcases hr with ⟨hx0, hy0, hxr1, hyr2, hxy⟩
    set r₁ := perUserRate c P₁ q 0
    set r₂ := perUserRate c P₂ q 1
    set r₁₂ := sumRateBound c P₁ P₂ q
    have hsumI : sicFirstRate c q .orderI P₁ P₂ + r₁ = r₁₂ := by
      simpa [r₁, r₁₂, sicSecondRate_orderI_eq_perUserRate] using
        sicFirstRate_add_sicSecondRate_eq_sumRateBound c q .orderI hP₁ hP₂ hσ
    have hsumII : sicFirstRate c q .orderII P₁ P₂ + r₂ = r₁₂ := by
      simpa [r₂, r₁₂, sicSecondRate_orderII_eq_perUserRate] using
        sicFirstRate_add_sicSecondRate_eq_sumRateBound c q .orderII hP₁ hP₂ hσ
    have hr₁_le : r₁ ≤ r₁₂ := perUserRate_le_sumRateBound_zero c hP₁ hP₂ hσ q
    have hr₂_le : r₂ ≤ r₁₂ := perUserRate_le_sumRateBound_one c hP₁ hP₂ hσ q
    have hr₁_nonneg : 0 ≤ r₁ := perUserRate_nonneg c hP₁ hσ q 0
    have hr₂_nonneg : 0 ≤ r₂ := perUserRate_nonneg c hP₂ hσ q 1
    have hboxI : ∀ a b : ℝ, 0 ≤ a → a ≤ r₁ → 0 ≤ b → b ≤ r₁₂ - r₁ →
        (a, b) ∈ cornerBox c P₁ P₂ .orderI q := by
      intro a b ha0 har hb0 hbr
      rw [mem_cornerBox_iff, sicUserRate_orderI_zero, sicUserRate_orderI_one,
        sicSecondRate_orderI_eq_perUserRate]
      exact ⟨⟨ha0, har⟩, ⟨hb0, by linarith⟩⟩
    have hboxII : ∀ a b : ℝ, 0 ≤ a → a ≤ r₁₂ - r₂ → 0 ≤ b → b ≤ r₂ →
        (a, b) ∈ cornerBox c P₁ P₂ .orderII q := by
      intro a b ha0 har hb0 hbr
      rw [mem_cornerBox_iff, sicUserRate_orderII_zero, sicUserRate_orderII_one,
        sicSecondRate_orderII_eq_perUserRate]
      exact ⟨⟨ha0, by linarith⟩, ⟨hb0, hbr⟩⟩
    by_cases hy_le : r.2 ≤ r₁₂ - r₁
    · exact subset_convexHull ℝ _ (Or.inl (hboxI r.1 r.2 hx0 hxr1 hy0 hy_le))
    · by_cases hx_le : r.1 ≤ r₁₂ - r₂
      · exact subset_convexHull ℝ _ (Or.inr (hboxII r.1 r.2 hx0 hx_le hy0 hyr2))
      · push Not at hy_le hx_le
        have hx_pos : 0 < r.1 := lt_of_le_of_lt (sub_nonneg.mpr hr₂_le) hx_le
        have hy_pos : 0 < r.2 := lt_of_le_of_lt (sub_nonneg.mpr hr₁_le) hy_le
        have hs_pos : 0 < r.1 + r.2 := add_pos hx_pos hy_pos
        have hr₁₂_pos : 0 < r₁₂ := lt_of_lt_of_le hs_pos hxy
        have hgap_pos : 0 < r₁ + r₂ - r₁₂ := by linarith
        let u : ℝ := (r₁₂ / (r.1 + r.2)) * r.1
        let v : ℝ := (r₁₂ / (r.1 + r.2)) * r.2
        have huv_sum : u + v = r₁₂ := by
          dsimp [u, v]
          field_simp [hs_pos.ne']
        have hu_le : u ≤ r₁ := by
          dsimp [u]
          rw [mul_comm, mul_div_assoc', div_le_iff₀ hs_pos]
          have hmul : r.1 * (r₁₂ - r₁) ≤ r₁ * r.2 := by
            have h1 : r.1 * (r₁₂ - r₁) ≤ r₁ * (r₁₂ - r₁) :=
              mul_le_mul_of_nonneg_right hxr1 (sub_nonneg.mpr hr₁_le)
            have h2 : r₁ * (r₁₂ - r₁) ≤ r₁ * r.2 :=
              mul_le_mul_of_nonneg_left hy_le.le hr₁_nonneg
            exact h1.trans h2
          linarith
        have hv_le : v ≤ r₂ := by
          dsimp [v]
          rw [mul_comm, mul_div_assoc', div_le_iff₀ hs_pos]
          have hmul : r.2 * (r₁₂ - r₂) ≤ r₂ * r.1 := by
            have h1 : r.2 * (r₁₂ - r₂) ≤ r₂ * (r₁₂ - r₂) :=
              mul_le_mul_of_nonneg_right hyr2 (sub_nonneg.mpr hr₂_le)
            have h2 : r₂ * (r₁₂ - r₂) ≤ r₂ * r.1 :=
              mul_le_mul_of_nonneg_left hx_le.le hr₂_nonneg
            exact h1.trans h2
          linarith
        have hP1_mem : (r₁, r₁₂ - r₁) ∈
            cornerBox c P₁ P₂ .orderI q ∪ cornerBox c P₁ P₂ .orderII q :=
          Or.inl (hboxI r₁ (r₁₂ - r₁) hr₁_nonneg le_rfl (sub_nonneg.mpr hr₁_le) le_rfl)
        have hP2_mem : (r₁₂ - r₂, r₂) ∈
            cornerBox c P₁ P₂ .orderI q ∪ cornerBox c P₁ P₂ .orderII q :=
          Or.inr (hboxII (r₁₂ - r₂) r₂ (sub_nonneg.mpr hr₂_le) le_rfl hr₂_nonneg le_rfl)
        have hzero_mem : (0, 0) ∈
            cornerBox c P₁ P₂ .orderI q ∪ cornerBox c P₁ P₂ .orderII q :=
          Or.inl (hboxI 0 0 le_rfl hr₁_nonneg le_rfl (sub_nonneg.mpr hr₁_le))
        let t : ℝ := (r₁ - u) / (r₁ + r₂ - r₁₂)
        have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu_le) hgap_pos.le
        have ht1 : t ≤ 1 := by
          rw [div_le_one hgap_pos]
          linarith
        have huv_mem : (u, v) ∈
            convexHull ℝ (cornerBox c P₁ P₂ .orderI q ∪ cornerBox c P₁ P₂ .orderII q) := by
          have hseg := segment_subset_convexHull (𝕜 := ℝ) hP1_mem hP2_mem
          apply hseg
          refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, ?_⟩
          ext
          · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
            dsimp [t]
            field_simp [hgap_pos.ne']
            ring
          · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
            dsimp [t]
            have hv_eq : v = r₁₂ - u := by linarith
            rw [hv_eq]
            field_simp [hgap_pos.ne']
            ring
        let lam : ℝ := (r.1 + r.2) / r₁₂
        have hlam0 : 0 ≤ lam := div_nonneg hs_pos.le hr₁₂_pos.le
        have hlam1 : lam ≤ 1 := (div_le_one hr₁₂_pos).mpr hxy
        have hr_eq : (1 - lam) • (0 : ℝ × ℝ) + lam • (u, v) = r := by
          ext
          · simp only [Prod.smul_fst, Prod.fst_add, Prod.fst_zero, smul_eq_mul, mul_zero,
              zero_add]
            dsimp [lam, u]
            field_simp [hs_pos.ne', hr₁₂_pos.ne']
          · simp only [Prod.smul_snd, Prod.snd_add, Prod.snd_zero, smul_eq_mul, mul_zero,
              zero_add]
            dsimp [lam, v]
            field_simp [hs_pos.ne', hr₁₂_pos.ne']
        rw [← hr_eq]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hzero_mem) huv_mem
          (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam)
  · refine convexHull_min ?_ (convex_uplinkSpecificCapacityRegion c P₁ P₂ q)
    exact Set.union_subset
      (cornerBox_subset_uplinkSpecificCapacityRegion c hP₁ hP₂ hσ .orderI q)
      (cornerBox_subset_uplinkSpecificCapacityRegion c hP₁ hP₂ hσ .orderII q)

/-- When `0 < c.Δ`, the union of fixed-beamformer uplink capacity regions over all feasible
beamformers equals the union over strictly increasing feasible beamformers. -/
theorem iUnion_uplinkSpecificCapacityRegion_eq_strictMono (c : WaveguideConfig) (N : ℕ)
    (P₁ P₂ : ℝ) (hΔ : 0 < c.Δ) :
    (⋃ q ∈ {q : Fin N → ℝ | IsFeasibleBeamformer c q},
        uplinkSpecificCapacityRegion c P₁ P₂ q) =
      (⋃ q ∈ {q : Fin N → ℝ | IsStrictFeasibleBeamformer c q},
        uplinkSpecificCapacityRegion c P₁ P₂ q) := by
  ext r
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨q, hq, hr⟩
    obtain ⟨σ, hσ⟩ := exists_strictMono_perm_of_isFeasibleBeamformer hΔ hq
    refine ⟨q ∘ σ, hσ, ?_⟩
    rwa [uplinkSpecificCapacityRegion_comp_equiv]
  · rintro ⟨q, hq, hr⟩
    exact ⟨q, hq.isFeasibleBeamformer, hr⟩

/-- When `0 < c.Δ`, the full uplink capacity region `uplinkCapacityRegion` coincides with the
convex hull taken over strictly increasing feasible beamformers. -/
theorem uplinkCapacityRegion_eq_strictMono (c : WaveguideConfig) (N : ℕ) (P₁ P₂ : ℝ)
    (hΔ : 0 < c.Δ) :
    uplinkCapacityRegion c N P₁ P₂ =
      convexHull ℝ
        (⋃ q ∈ {q : Fin N → ℝ | IsStrictFeasibleBeamformer c q},
          uplinkSpecificCapacityRegion c P₁ P₂ q) := by
  rw [uplinkCapacityRegion_def, iUnion_uplinkSpecificCapacityRegion_eq_strictMono c N P₁ P₂ hΔ]

/-- For an admissible configuration, the conventional fixed-antenna capacity region is contained in
the single-pinch PASS capacity region. -/
theorem fixedCapacityRegion_subset_uplinkCapacityRegion_single {c : WaveguideConfig}
    (hc : c.IsAdmissible) (P₁ P₂ : ℝ) :
    fixedCapacityRegion c P₁ P₂ ⊆ uplinkCapacityRegion c 1 P₁ P₂ := by
  rw [fixedCapacityRegion_eq_uplinkSpecificCapacityRegion_single, uplinkCapacityRegion_def]
  have hq : IsFeasibleBeamformer c (fun _ : Fin 1 ↦ c.qF) :=
    (isFeasibleBeamformer_fin_one_iff c _).mpr hc.qF_mem_Icc
  exact (Set.subset_biUnion_of_mem hq).trans (subset_convexHull ℝ _)

end Papers.arxiv_2506_14298

end
