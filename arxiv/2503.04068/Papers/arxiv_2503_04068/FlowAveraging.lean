module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, "Quantitative Flow
   Approximation Properties of Narrow Neural ODEs", arXiv:2503.04068,
   https://arxiv.org/abs/2503.04068. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Papers.arxiv_2503_04068.LinearGrowth
public import Papers.arxiv_2503_04068.NodeDefs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Quantitative Flow Averaging for Narrow and Wide Neural ODEs

This module constructs the canonical flows and time-one flow maps for narrow, oscillatory
switching, and wide shallow neural ODEs on `L1Vec d`, and proves the quantitative flow
approximation theorem bounding the uniform distance between the oscillatory narrow neural ODE
trajectory and the averaged wide neural ODE trajectory on `[0, T]`.

## Main declarations

- **Canonical flows and time-one maps**: `narrowFlow`, `narrowTimeOneMap`, `switchingFlow`,
  `switchingTimeOneMap`, `wideFlow`, `wideTimeOneMap`, together with their `_def` lemmas,
  initial conditions, continuity, integral and differential characterizations, and uniqueness
  transfers (`eqOn_switchingFlow_of_eq_integral`, `eqOn_wideFlow_of_hasDerivAt`,
  `eqOn_wideFlow_of_eq_integral`).
- **Averaging quadrature and quantitative flow approximation**:
  - `norm_integral_switchingField_sub_wideField_le`: uniform-in-time `O(1 / N)` averaging
    estimate on `[0, t]` via midpoint piecewise-constant approximation and period cancellation.
  - `integralSol_switchingField_sub_wideField_le`: general integral-solution comparison bound
    allowing distinct initial states.
  - `switchingFlow_sub_wideFlow_le`: comparison bound for `switchingFlow` and `wideFlow` with
    distinct initial states.
  - `switchingFlow_sub_wideFlow_le_of_eq_init`: repaired pure switching-error bound for shared
    initial state `z₀ ∈ Metric.ball 0 r`.
  - `switchingFlow_sub_wideFlow_lt_of_nat_gt`,
    `exists_numSwitches_switchingFlow_sub_wideFlow_lt`,
    `switchingTimeOneMap_sub_wideTimeOneMap_le`,
    `exists_numSwitches_switchingTimeOneMap_sub_wideTimeOneMap_lt`: explicit switching-count
    thresholds and uniform approximation of the time-one flow map on `Metric.ball 0 r`.
- **Intended-domain non-vacuity witness**: `flowAveragingWitness_nonvacuous`, instantiating the
  repaired bound on a concrete 2-dimensional, 2-piece ReLU neural ODE with non-commuting weight
  matrices, nonzero biases, `wideGrowthConst > 0`, and `wideLipConst > 0`.

## Source correspondence

- `main.tex`:
  - Eq. (1), line 122, and Eq. (3): `narrowFlow`,
    `narrowTimeOneMap`, `switchingFlow`, `switchingTimeOneMap`, `wideFlow`, `wideTimeOneMap`.
  - Lemma 4 (lines 249–298): `norm_integral_switchingField_sub_wideField_le`,
    `integralSol_switchingField_sub_wideField_le`, `switchingFlow_sub_wideFlow_le`,
    `switchingFlow_sub_wideFlow_le_of_eq_init`,
    `exists_numSwitches_switchingFlow_sub_wideFlow_lt`,
    `switchingTimeOneMap_sub_wideTimeOneMap_le`,
    `exists_numSwitches_switchingTimeOneMap_sub_wideTimeOneMap_lt`.

## Formalization Notes

Lemma 4 (lines 249–298) in `main.tex` exhibits three issues
repaired in this formalization:
1. It assumes `z(0), y(0) ∈ B_r(0)` without requiring `z(0) = y(0)` and omits the initial-data
   error term `‖z(0) - y(0)‖` inside the prefactor of `exp(K̃ T)`. We prove both the general
   perturbed-initial-condition bound containing `‖z 0 - y 0‖` and the pure switching-error bound
   under `z₀ = y₀ ∈ Metric.ball 0 r`.
2. Its constant `X = c + L(r + ct)e^{Lt}` retains a free time variable `t`, its constant
   `L = K ‖A_i‖₁ ‖W_i‖₁` omits `m` and `sup_i`, and its definitions of `c` and `K̃` index over
   `{1..N}` instead of `{1..m}`. We use the repaired uniform constants `c := wideGrowthConst σ A b`,
   `K̃ := wideLipConst (K : ℝ) A W`, and `X_T := c + K̃ * (r + c * T) * Real.exp (K̃ * T)`.
3. It writes `X, K̃, c > 0`; our bounds hold for all `0 < T`, `0 < N`, `[NeZero m]` with
   `0 ≤ c, K̃` automatically.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal

namespace Papers.arxiv_2503_04068

/-! ### Canonical flows and time-one flow maps -/

section CanonicalFlows

/-- Canonical Carathéodory flow of a narrow neural ODE vector field `narrowField σ A W b` on
`[0, T]` starting from `x₀` at `t = 0`. -/
noncomputable def narrowFlow {d : ℕ} {σ : ℝ → ℝ} {A W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → L1Vec d} {T : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (narrowField σ A W b) 0 T k) (x₀ : L1Vec d) :
    ℝ → L1Vec d :=
  hf.forwardSol x₀

/-- Definitional expansion of `narrowFlow`. -/
theorem narrowFlow_def {d : ℕ} {σ : ℝ → ℝ} {A W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → L1Vec d} {T : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (narrowField σ A W b) 0 T k) (x₀ : L1Vec d) :
    narrowFlow hf x₀ = hf.forwardSol x₀ := rfl

/-- Time-one flow map `Ψ(x₀) = x(1)` of a narrow neural ODE on `[0, 1]`. -/
noncomputable def narrowTimeOneMap {d : ℕ} {σ : ℝ → ℝ} {A W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → L1Vec d} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (narrowField σ A W b) 0 1 k) (x₀ : L1Vec d) :
    L1Vec d :=
  narrowFlow hf x₀ 1

/-- Definitional expansion of `narrowTimeOneMap`. -/
theorem narrowTimeOneMap_def {d : ℕ} {σ : ℝ → ℝ} {A W : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ → L1Vec d} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (narrowField σ A W b) 0 1 k) (x₀ : L1Vec d) :
    narrowTimeOneMap hf x₀ = narrowFlow hf x₀ 1 := rfl

/-- Canonical Carathéodory flow of the `(T / N)`-periodic oscillatory switching neural ODE
vector field `switchingField σ A W b N T` on `[0, T]` starting from `z₀` at `t = 0`. -/
noncomputable def switchingFlow {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) (z₀ : L1Vec d) : ℝ → L1Vec d :=
  (isCaratheodoryLipschitzOn_switchingField hσ A W b N hT).forwardSol z₀

/-- Definitional expansion of `switchingFlow`. -/
theorem switchingFlow_def {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) (z₀ : L1Vec d) :
    switchingFlow hσ A W b N hT z₀ =
      (isCaratheodoryLipschitzOn_switchingField hσ A W b N hT).forwardSol z₀ := rfl

/-- Time-one flow map `Ψ^N(z₀) = z(1)` of the oscillatory switching field on `[0, 1]`. -/
noncomputable def switchingTimeOneMap {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (N : ℕ) (z₀ : L1Vec d) : L1Vec d :=
  switchingFlow hσ A W b N zero_le_one z₀ 1

/-- Definitional expansion of `switchingTimeOneMap`. -/
theorem switchingTimeOneMap_def {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (N : ℕ) (z₀ : L1Vec d) :
    switchingTimeOneMap hσ A W b N z₀ = switchingFlow hσ A W b N zero_le_one z₀ 1 := rfl

/-- `switchingFlow` coincides with `narrowFlow` for the piecewise-constant switching weights. -/
theorem switchingFlow_eq_narrowFlow {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) (z₀ : L1Vec d) :
    switchingFlow hσ A W b N hT z₀ =
      narrowFlow (isCaratheodoryLipschitzOn_switchingField hσ A W b N hT) z₀ := rfl

/-- `switchingTimeOneMap` coincides with `narrowTimeOneMap` at `T = 1`. -/
theorem switchingTimeOneMap_eq_narrowTimeOneMap {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (N : ℕ) (z₀ : L1Vec d) :
    switchingTimeOneMap hσ A W b N z₀ =
      narrowTimeOneMap (isCaratheodoryLipschitzOn_switchingField hσ A W b N zero_le_one) z₀ := rfl

/-- Continuity of `switchingFlow` on `[0, T]`. -/
theorem continuousOn_switchingFlow {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) (z₀ : L1Vec d) :
    ContinuousOn (switchingFlow hσ A W b N hT z₀) (Icc 0 T) :=
  (isCaratheodoryLipschitzOn_switchingField hσ A W b N hT).continuousOn_forwardSol z₀

/-- Initial condition `switchingFlow ... 0 = z₀`. -/
@[simp, grind =]
theorem switchingFlow_initial {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) (z₀ : L1Vec d) :
    switchingFlow hσ A W b N hT z₀ 0 = z₀ :=
  (isCaratheodoryLipschitzOn_switchingField hσ A W b N hT).forwardSol_initial z₀

/-- Integral equation satisfied by `switchingFlow` on `[0, T]`. -/
theorem switchingFlow_eq_integral {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) (z₀ : L1Vec d) :
    ∀ t ∈ Icc 0 T, switchingFlow hσ A W b N hT z₀ t =
      z₀ + ∫ s in (0 : ℝ)..t,
        switchingField σ A W b N T s (switchingFlow hσ A W b N hT z₀ s) :=
  (isCaratheodoryLipschitzOn_switchingField hσ A W b N hT).forwardSol_eq_add_intervalIntegral z₀

/-- Uniqueness transfer for continuous integral solutions of the switching neural ODE. -/
theorem eqOn_switchingFlow_of_eq_integral {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) {z₀ : L1Vec d} {z : ℝ → L1Vec d}
    (hz_cont : ContinuousOn z (Icc 0 T))
    (hz_eq : ∀ t ∈ Icc 0 T, z t = z₀ + ∫ s in (0 : ℝ)..t, switchingField σ A W b N T s (z s)) :
    EqOn z (switchingFlow hσ A W b N hT z₀) (Icc 0 T) :=
  ODE.IsCaratheodoryLipschitzOn.eqOn_forwardSol_of_eq_add_intervalIntegral
    (isCaratheodoryLipschitzOn_switchingField hσ A W b N hT) hz_cont hz_eq

/-- Linear-growth trajectory bound for `switchingFlow` starting in `Metric.ball 0 r`. -/
theorem norm_switchingFlow_le {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) {r : ℝ} {z₀ : L1Vec d}
    (hz₀ : z₀ ∈ Metric.ball 0 r) :
    ∀ t ∈ Icc 0 T, ‖switchingFlow hσ A W b N hT z₀ t‖ ≤
      (r + wideGrowthConst σ A b * t) * Real.exp (wideLipConst (K : ℝ) A W * t) :=
  norm_forwardSol_le_of_linear_growth (wideGrowthConst_nonneg σ A b)
    (wideLipConst_nonneg (K : ℝ) A W) (isCaratheodoryLipschitzOn_switchingField hσ A W b N hT)
    (fun t _ y ↦ norm_switchingField_le_of_lipschitzWith hσ A W b N T t y) hz₀

/-- Canonical autonomous flow of the wide shallow neural ODE vector field `wideField σ A W b`
on `[0, T]` starting from `y₀` at `t = 0`. -/
noncomputable def wideFlow {m d : ℕ} (σ : ℝ → ℝ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (T : ℝ) (y₀ : L1Vec d) : ℝ → L1Vec d :=
  ODE.nonautFlow (fun _ x ↦ wideField σ A W b x) 0 T 0 y₀

/-- Definitional expansion of `wideFlow`. -/
theorem wideFlow_def {m d : ℕ} (σ : ℝ → ℝ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (T : ℝ) (y₀ : L1Vec d) :
    wideFlow σ A W b T y₀ = ODE.nonautFlow (fun _ x ↦ wideField σ A W b x) 0 T 0 y₀ := rfl

/-- Time-one flow map `y₀ ↦ y(1)` of the wide shallow neural ODE on `[0, 1]`. -/
noncomputable def wideTimeOneMap {m d : ℕ} (σ : ℝ → ℝ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (y₀ : L1Vec d) : L1Vec d :=
  wideFlow σ A W b 1 y₀ 1

/-- Definitional expansion of `wideTimeOneMap`. -/
theorem wideTimeOneMap_def {m d : ℕ} (σ : ℝ → ℝ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (y₀ : L1Vec d) :
    wideTimeOneMap σ A W b y₀ = wideFlow σ A W b 1 y₀ 1 := rfl

private lemma continuousOn_uncurry_wideField {m d : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (T : ℝ) :
    ContinuousOn (Function.uncurry fun (_ : ℝ) x ↦ wideField σ A W b x) (Icc 0 T ×ˢ univ) :=
  ((lipschitzWith_wideField hσ A W b).continuous.comp continuous_snd).continuousOn

private lemma wideField_lip_on {m d : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (T : ℝ) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x y,
      ‖wideField σ A W b x - wideField σ A W b y‖ ≤ wideLipConst (K : ℝ) A W * ‖x - y‖ :=
  fun _ _ x y ↦ norm_wideField_sub_le (fun u v ↦ by simpa [Real.dist_eq] using hσ.dist_le_mul u v)
    A W b x y

/-- The wide vector field `wideField σ A W b` is $L^1$-Carathéodory-Lipschitz on `[0, T]` with
constant weight `wideLipConst (K : ℝ) A W`. -/
theorem isCaratheodoryLipschitzOn_wideField {m d : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {T : ℝ} (hT : 0 ≤ T) :
    ODE.IsCaratheodoryLipschitzOn (fun _ x ↦ wideField σ A W b x) 0 T
      (fun _ ↦ wideLipConst (K : ℝ) A W) := by
  refine ⟨hT, integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne),
    Eventually.of_forall fun _ ↦ wideLipConst_nonneg _ _ _,
    fun _ ↦ aestronglyMeasurable_const,
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne),
    Eventually.of_forall fun t x y ↦
      norm_wideField_sub_le (fun u v ↦ by simpa [Real.dist_eq] using hσ.dist_le_mul u v)
        A W b x y⟩

/-- Initial condition `wideFlow ... 0 = y₀`. -/
@[simp, grind =]
theorem wideFlow_initial {m d : ℕ} (σ : ℝ → ℝ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {T : ℝ} (hT : 0 ≤ T) (y₀ : L1Vec d) :
    wideFlow σ A W b T y₀ 0 = y₀ :=
  ODE.nonautFlow_init _ (left_mem_Icc.mpr hT) y₀

/-- Continuity of `wideFlow` on `[0, T]`. -/
theorem continuousOn_wideFlow {m d : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {T : ℝ} (hT : 0 ≤ T) (y₀ : L1Vec d) :
    ContinuousOn (wideFlow σ A W b T y₀) (Icc 0 T) :=
  ODE.continuousOn_nonautFlow (left_mem_Icc.mpr hT) (continuousOn_uncurry_wideField hσ A W b T)
    (wideField_lip_on hσ A W b T) y₀

/-- Integral equation satisfied by `wideFlow` on `[0, T]`. -/
theorem wideFlow_eq_integral {m d : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {T : ℝ} (hT : 0 ≤ T) (y₀ : L1Vec d) :
    ∀ t ∈ Icc 0 T, wideFlow σ A W b T y₀ t =
      y₀ + ∫ s in (0 : ℝ)..t, wideField σ A W b (wideFlow σ A W b T y₀ s) :=
  fun _ ht ↦ ODE.nonautFlow_eq_integral (left_mem_Icc.mpr hT)
    (continuousOn_uncurry_wideField hσ A W b T) (wideField_lip_on hσ A W b T) y₀ ht

/-- Within-interval derivative of `wideFlow` on `[0, T]`. -/
theorem hasDerivWithinAt_wideFlow {m d : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {T : ℝ} (hT : 0 ≤ T) (y₀ : L1Vec d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (wideFlow σ A W b T y₀) (wideField σ A W b (wideFlow σ A W b T y₀ t))
      (Icc 0 T) t :=
  ODE.hasDerivWithinAt_nonautFlow (left_mem_Icc.mpr hT)
    (continuousOn_uncurry_wideField hσ A W b T) (wideField_lip_on hσ A W b T) y₀ ht

/-- Interior derivative of `wideFlow` on `(0, T)`. -/
theorem hasDerivAt_wideFlow {m d : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {T : ℝ} (hT : 0 ≤ T) (y₀ : L1Vec d) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (wideFlow σ A W b T y₀) (wideField σ A W b (wideFlow σ A W b T y₀ t)) t :=
  ODE.hasDerivAt_nonautFlow (left_mem_Icc.mpr hT)
    (continuousOn_uncurry_wideField hσ A W b T) (wideField_lip_on hσ A W b T) y₀ ht

/-- Uniqueness transfer from interior derivatives for `wideFlow`. -/
theorem eqOn_wideFlow_of_hasDerivAt {m d : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {T : ℝ} (hT : 0 ≤ T) {y₀ : L1Vec d} {y : ℝ → L1Vec d}
    (hy_cont : ContinuousOn y (Icc 0 T)) (hy_init : y 0 = y₀)
    (hy_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt y (wideField σ A W b (y t)) t) :
    EqOn y (wideFlow σ A W b T y₀) (Icc 0 T) :=
  ODE.eq_nonautFlow_of_hasDerivAt (left_mem_Icc.mpr hT)
    (continuousOn_uncurry_wideField hσ A W b T) (wideField_lip_on hσ A W b T)
    hy_cont hy_init hy_deriv

/-- Uniqueness transfer from integral equations for `wideFlow`. -/
theorem eqOn_wideFlow_of_eq_integral {m d : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {T : ℝ} (hT : 0 ≤ T) {y₀ : L1Vec d} {y : ℝ → L1Vec d}
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_eq : ∀ t ∈ Icc 0 T, y t = y₀ + ∫ s in (0 : ℝ)..t, wideField σ A W b (y s)) :
    EqOn y (wideFlow σ A W b T y₀) (Icc 0 T) := by
  have hy_init : y 0 = y₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hy_eq 0 (left_mem_Icc.mpr hT)
  refine eqOn_wideFlow_of_hasDerivAt hσ A W b hT hy_cont hy_init fun t ht ↦ ?_
  have hcomp : ContinuousOn (fun s ↦ wideField σ A W b (y s)) (Icc 0 T) :=
    (lipschitzWith_wideField hσ A W b).continuous.comp_continuousOn hy_cont
  let g : ℝ → L1Vec d := fun s ↦ wideField σ A W b (y (projIcc 0 T hT s))
  have hg_cont : Continuous g :=
    hcomp.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT)))
      fun s ↦ (projIcc 0 T hT s).2
  have hprim : HasDerivAt (fun r ↦ y₀ + ∫ s in (0 : ℝ)..r, g s) (wideField σ A W b (y t)) t := by
    simpa only [g, projIcc_of_mem hT (Ioo_subset_Icc_self ht)] using
      (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add y₀
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
  rw [hy_eq r hr]
  congr 1
  exact intervalIntegral.integral_congr fun s hs ↦ by
    simp only [g, projIcc_of_mem hT (uIcc_subset_Icc (left_mem_Icc.mpr hT) hr hs)]

end CanonicalFlows

/-! ### Averaging quadrature and quantitative flow approximation -/

section FlowAveraging

private lemma integrableOn_switching_comp {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (N : ℕ) {T : ℝ} (hT : 0 ≤ T) {z : ℝ → L1Vec d}
    (hz_cont : ContinuousOn z (Icc 0 T)) :
    IntegrableOn (fun s ↦ switchingField σ A W b N T s (z s)) (Icc 0 T) :=
  (isCaratheodoryLipschitzOn_switchingField hσ A W b N hT).integrableOn_comp hz_cont

private lemma integrableOn_wide_comp {m d : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {T : ℝ} (hT : 0 ≤ T) {z : ℝ → L1Vec d}
    (hz_cont : ContinuousOn z (Icc 0 T)) :
    IntegrableOn (fun s ↦ wideField σ A W b (z s)) (Icc 0 T) :=
  (isCaratheodoryLipschitzOn_wideField hσ A W b hT).integrableOn_comp hz_cont

private lemma intervalIntegrable_sub_Icc {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    {T u v : ℝ} (hg : IntegrableOn g (Icc 0 T)) (hu : u ∈ Icc 0 T) (hv : v ∈ Icc 0 T) :
    IntervalIntegrable g volume u v := by
  rcases le_total u v with huv | hvu
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
      (hg.mono_set (Icc_subset_Icc hu.1 hv.2))
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hvu).mpr
      (hg.mono_set (Icc_subset_Icc hv.1 hu.2))).symm

private lemma norm_integral_le_const_mul_abs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {T M τ₁ τ₂ : ℝ} (hbd : ∀ s ∈ Icc 0 T, ‖g s‖ ≤ M)
    (hτ₁ : τ₁ ∈ Icc 0 T) (hτ₂ : τ₂ ∈ Icc 0 T) :
    ‖∫ s in τ₁..τ₂, g s‖ ≤ M * |τ₁ - τ₂| := by
  rcases le_total τ₁ τ₂ with hle | hle
  · have hint : ‖∫ s in τ₁..τ₂, g s‖ ≤ ∫ s in τ₁..τ₂, M := by
      refine intervalIntegral.norm_integral_le_of_norm_le hle ?_ intervalIntegrable_const
      refine Eventually.of_forall fun s hs ↦ ?_
      exact hbd s ⟨hτ₁.1.trans hs.1.le, hs.2.trans hτ₂.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hint : ‖∫ s in τ₂..τ₁, g s‖ ≤ ∫ s in τ₂..τ₁, M := by
      refine intervalIntegral.norm_integral_le_of_norm_le hle ?_ intervalIntegrable_const
      refine Eventually.of_forall fun s hs ↦ ?_
      exact hbd s ⟨hτ₂.1.trans hs.1.le, hs.2.trans hτ₁.2⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith

private lemma integral_abs_sub_midpoint {a b : ℝ} (hab : a ≤ b) :
    (∫ τ in a..b, |τ - (a + b) / 2|) = (b - a) ^ 2 / 4 := by
  let m : ℝ := (a + b) / 2
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  have h1 : (∫ τ in a..m, |τ - m|) = ∫ τ in a..m, (m - τ) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ham] at hτ
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.2)]
  have h2 : (∫ τ in m..b, |τ - m|) = ∫ τ in m..b, (τ - m) := by
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hmb] at hτ
    rw [abs_of_nonneg (sub_nonneg.mpr hτ.1)]
  have hev1 : (∫ τ in a..m, (m - τ)) = (m - a) ^ 2 / 2 := by
    have hd : ∀ τ ∈ uIcc a m,
        HasDerivAt (fun r : ℝ ↦ -((m - r) * (m - r)) / 2) (m - τ) τ := fun τ _ ↦ by
      have hsub : HasDerivAt (fun r : ℝ ↦ m - r) (-1) τ := (hasDerivAt_id τ).const_sub m
      have hsq : HasDerivAt (fun r : ℝ ↦ (m - r) * (m - r))
          ((-1) * (m - τ) + (m - τ) * (-1)) τ := hsub.mul hsub
      convert (hsq.neg.div_const 2) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  have hev2 : (∫ τ in m..b, (τ - m)) = (b - m) ^ 2 / 2 := by
    have hd : ∀ τ ∈ uIcc m b,
        HasDerivAt (fun r : ℝ ↦ (r - m) * (r - m) / 2) (τ - m) τ := fun τ _ ↦ by
      have hsub : HasDerivAt (fun r : ℝ ↦ r - m) 1 τ := (hasDerivAt_id τ).sub_const m
      have hsq : HasDerivAt (fun r : ℝ ↦ (r - m) * (r - m))
          (1 * (τ - m) + (τ - m) * 1) τ := hsub.mul hsub
      convert (hsq.div_const 2) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    ring
  have hcont : Continuous fun τ : ℝ ↦ |τ - m| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a m) (hcont.intervalIntegrable m b), h1, h2, hev1, hev2]
  dsimp [m]
  ring

private lemma z_traj_and_lip_bounds {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {N : ℕ} {T r : ℝ} (hT : 0 ≤ T) {z : ℝ → L1Vec d}
    (hz_cont : ContinuousOn z (Icc 0 T)) (hz_init : z 0 ∈ Metric.ball 0 r)
    (hz_eq : ∀ t ∈ Icc 0 T, z t = z 0 + ∫ s in (0 : ℝ)..t, switchingField σ A W b N T s (z s)) :
    let c := wideGrowthConst σ A b
    let Ktilde := wideLipConst (K : ℝ) A W
    let X := c + Ktilde * (r + c * T) * Real.exp (Ktilde * T)
    (0 ≤ X) ∧
    (∀ s : ℝ, ∀ τ ∈ Icc 0 T, ‖switchingField σ A W b N T s (z τ)‖ ≤ X) ∧
    (∀ τ ∈ Icc 0 T, ‖wideField σ A W b (z τ)‖ ≤ X) ∧
    (∀ τ₁ ∈ Icc 0 T, ∀ τ₂ ∈ Icc 0 T, ‖z τ₁ - z τ₂‖ ≤ X * |τ₁ - τ₂|) := by
  intro c Ktilde X
  have hc : 0 ≤ c := wideGrowthConst_nonneg σ A b
  have hK : 0 ≤ Ktilde := wideLipConst_nonneg (K : ℝ) A W
  have hr : 0 ≤ r := (norm_nonneg (z 0)).trans (mem_ball_zero_iff.mp hz_init).le
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hz_int := integrableOn_switching_comp hσ A W b N hT hz_cont
  have hz_bnd : ∀ τ ∈ Icc 0 T, ‖z τ‖ ≤ (r + c * τ) * Real.exp (Ktilde * τ) :=
    norm_le_of_linear_growth_integral_ball hc hK hz_cont hz_int hz_eq hz_init
      fun s _ ↦ norm_switchingField_le_of_lipschitzWith hσ A W b N T s (z s)
  have hz_unif : ∀ τ ∈ Icc 0 T, ‖z τ‖ ≤ (r + c * T) * Real.exp (Ktilde * T) := fun τ hτ ↦ by
    refine (hz_bnd τ hτ).trans ?_
    exact mul_le_mul (by gcongr; exact hτ.2) (Real.exp_le_exp.mpr (by gcongr; exact hτ.2))
      (Real.exp_pos _).le (by positivity)
  have hQ_bnd : ∀ s : ℝ, ∀ τ ∈ Icc 0 T, ‖switchingField σ A W b N T s (z τ)‖ ≤ X :=
    fun s τ hτ ↦ by
      calc ‖switchingField σ A W b N T s (z τ)‖
          ≤ c + Ktilde * ‖z τ‖ := norm_switchingField_le_of_lipschitzWith hσ A W b N T s (z τ)
        _ ≤ c + Ktilde * ((r + c * T) * Real.exp (Ktilde * T)) := by gcongr; exact hz_unif τ hτ
        _ = X := by dsimp [X]; ring
  have hQtilde_bnd : ∀ τ ∈ Icc 0 T, ‖wideField σ A W b (z τ)‖ ≤ X := fun τ hτ ↦ by
    calc ‖wideField σ A W b (z τ)‖
        ≤ c + Ktilde * ‖z τ‖ := norm_wideField_le_of_lipschitzWith hσ A W b (z τ)
      _ ≤ c + Ktilde * ((r + c * T) * Real.exp (Ktilde * T)) := by gcongr; exact hz_unif τ hτ
      _ = X := by dsimp [X]; ring
  refine ⟨hX, hQ_bnd, hQtilde_bnd, fun τ₁ hτ₁ τ₂ hτ₂ ↦ ?_⟩
  have hdiff : z τ₁ - z τ₂ = ∫ s in τ₂..τ₁, switchingField σ A W b N T s (z s) := by
    rw [hz_eq τ₁ hτ₁, hz_eq τ₂ hτ₂, add_sub_add_left_eq_sub, sub_eq_iff_eq_add]
    rw [add_comm]
    have h0 := left_mem_Icc.mpr hT
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_sub_Icc hz_int h0 hτ₂)
      (intervalIntegrable_sub_Icc hz_int hτ₂ hτ₁)).symm
  rw [hdiff, abs_sub_comm]
  exact norm_integral_le_const_mul_abs (fun s hs ↦ hQ_bnd s s hs) hτ₂ hτ₁

/-- **Averaging quadrature estimate for the switching vs. wide neural ODE vector fields.**
Along any continuous solution `z` of the `(T / N)`-periodic switching ODE with
`z 0 ∈ Metric.ball 0 r`, the time-averaged discrepancy
`‖∫ s in 0..t, switchingField ... s (z s) - ∫ s in 0..t, wideField ... (z s)‖`
is bounded uniformly for all `t ∈ [0, T]` by `2 * (T / N) * X + Ktilde * X * T ^ 2 / (2 * N)`. -/
theorem norm_integral_switchingField_sub_wideField_le {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {N : ℕ} (hN : 0 < N) {T r : ℝ} (hT : 0 < T) {z : ℝ → L1Vec d}
    (hz_cont : ContinuousOn z (Icc 0 T)) (hz_init : z 0 ∈ Metric.ball 0 r)
    (hz_eq : ∀ t ∈ Icc 0 T, z t = z 0 + ∫ s in (0 : ℝ)..t, switchingField σ A W b N T s (z s)) :
    let c := wideGrowthConst σ A b
    let Ktilde := wideLipConst (K : ℝ) A W
    let X := c + Ktilde * (r + c * T) * Real.exp (Ktilde * T)
    ∀ t ∈ Icc 0 T,
      ‖(∫ s in (0 : ℝ)..t, switchingField σ A W b N T s (z s)) -
        (∫ s in (0 : ℝ)..t, wideField σ A W b (z s))‖ ≤
        2 * (T / N) * X + Ktilde * X * T ^ 2 / (2 * N) := by
  intro c Ktilde X t ht
  have hbounds := z_traj_and_lip_bounds hσ A W b hT.le hz_cont hz_init hz_eq
  obtain ⟨hX, hQ_bnd, hQtilde_bnd, hz_lip⟩ := hbounds
  have hK : 0 ≤ Ktilde := wideLipConst_nonneg (K : ℝ) A W
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  let h : ℝ := T / (N : ℝ)
  have hh_pos : 0 < h := div_pos hT hNpos
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  let u : ℕ → ℝ := fun k ↦ min (a k) t
  have ha_mono : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦ by
    dsimp [a]
    push_cast
    nlinarith [hh_pos.le]
  have ha0 : a 0 = 0 := by simp [a]
  have haN : a N = T := by
    dsimp [a, h]
    field_simp [hN0]
  have ha_mem : ∀ k ≤ N, a k ∈ Icc 0 T := fun k hk ↦ by
    refine ⟨mul_nonneg (Nat.cast_nonneg k) hh_pos.le, ?_⟩
    rw [← haN]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hh_pos.le
  have hu0 : u 0 = 0 := by simp [u, ha0, ht.1]
  have huN : u N = t := by simp [u, haN, ht.2]
  have hu_mem : ∀ k ≤ N, u k ∈ Icc 0 T := fun k hk ↦
    ⟨le_min (ha_mem k hk).1 ht.1, (min_le_right _ _).trans ht.2⟩
  have hu_mono : ∀ k : ℕ, u k ≤ u (k + 1) := fun k ↦ min_le_min_right t (ha_mono k)
  have hQ_int := integrableOn_switching_comp hσ A W b N hT.le hz_cont
  have hQt_int := integrableOn_wide_comp hσ A W b hT.le hz_cont
  have hsplit_Q : (∫ s in (0 : ℝ)..t, switchingField σ A W b N T s (z s)) =
      ∑ k ∈ Finset.range N, ∫ s in (u k)..(u (k + 1)), switchingField σ A W b N T s (z s) := by
    rw [← hu0, ← huN]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
      intervalIntegrable_sub_Icc hQ_int (hu_mem k hk.le) (hu_mem (k + 1) hk)).symm
  have hsplit_Qt : (∫ s in (0 : ℝ)..t, wideField σ A W b (z s)) =
      ∑ k ∈ Finset.range N, ∫ s in (u k)..(u (k + 1)), wideField σ A W b (z s) := by
    rw [← hu0, ← huN]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
      intervalIntegrable_sub_Icc hQt_int (hu_mem k hk.le) (hu_mem (k + 1) hk)).symm
  rw [hsplit_Q, hsplit_Qt, ← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
  let mid : Fin N → ℝ := fun i ↦ (a i + a (i + 1)) / 2
  have hmid_mem : ∀ i : Fin N, mid i ∈ Icc (a i) (a (i + 1)) := fun i ↦ by
    have hle := ha_mono i
    exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hmid_Icc : ∀ i : Fin N, mid i ∈ Icc 0 T := fun i ↦
    ⟨(ha_mem i i.isLt.le).1.trans (hmid_mem i).1, (hmid_mem i).2.trans (ha_mem (i + 1) i.isLt).2⟩
  let D : Fin N → L1Vec d := fun i ↦
    (∫ s in (u i)..(u (i + 1)), switchingField σ A W b N T s (z (mid i))) -
      (∫ s in (u i)..(u (i + 1)), wideField σ A W b (z (mid i)))
  let E₁ : Fin N → L1Vec d := fun i ↦
    ∫ s in (u i)..(u (i + 1)),
      (switchingField σ A W b N T s (z s) - switchingField σ A W b N T s (z (mid i)))
  let E₂ : Fin N → L1Vec d := fun i ↦
    ∫ s in (u i)..(u (i + 1)),
      (wideField σ A W b (z (mid i)) - wideField σ A W b (z s))
  have hQ_fix_int : ∀ (i : Fin N) (u₁ u₂ : ℝ),
      IntervalIntegrable (fun s ↦ switchingField σ A W b N T s (z (mid i))) volume u₁ u₂ :=
    fun i u₁ u₂ ↦
      IntervalIntegrable.mono_fun' intervalIntegrable_const
        (measurable_switchingField_time σ A W b N T (z (mid i))).aestronglyMeasurable.restrict
        (Eventually.of_forall fun s ↦ hQ_bnd s (mid i) (hmid_Icc i))
  have hdecomp : ∀ i : Fin N,
      (∫ s in (u i)..(u (i + 1)), switchingField σ A W b N T s (z s)) -
        (∫ s in (u i)..(u (i + 1)), wideField σ A W b (z s)) =
      D i + E₁ i + E₂ i := fun i ↦ by
    have h1 := intervalIntegrable_sub_Icc hQ_int (hu_mem i i.isLt.le) (hu_mem (i + 1) i.isLt)
    have h2 := hQ_fix_int i (u i) (u (i + 1))
    have h3 := intervalIntegrable_sub_Icc hQt_int (hu_mem i i.isLt.le) (hu_mem (i + 1) i.isLt)
    have h4 : IntervalIntegrable (fun _ : ℝ ↦ wideField σ A W b (z (mid i))) volume
        (u i) (u (i + 1)) := intervalIntegrable_const
    dsimp [D, E₁, E₂]
    rw [intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_sub h4 h3]
    abel
  simp_rw [hdecomp, Finset.sum_add_distrib]
  have hD_zero_of_le : ∀ i : Fin N, t ≤ a i ∨ a (i + 1) ≤ t → D i = 0 := fun i hi ↦ by
    rcases hi with hti | hit
    · have hui : u i = t := min_eq_right hti
      have huip : u (i + 1) = t := min_eq_right (hti.trans (ha_mono i))
      simp [D, hui, huip]
    · have hui : u i = a i := min_eq_left ((ha_mono i).trans hit)
      have huip : u (i + 1) = a (i + 1) := min_eq_left hit
      dsimp [D]
      rw [hui, huip]
      have hper := integral_switchingField_period σ A W b hN hT (i : ℤ) (z (mid i))
      have ha_eq1 : ((i : ℤ) : ℝ) * (T / N) = a i := by simp [a, h]
      have ha_eq2 : (((i : ℤ) : ℝ) + 1) * (T / N) = a (i + 1) := by
        simp [a, h, Nat.cast_add, Nat.cast_one]
      rw [ha_eq1, ha_eq2] at hper
      rw [hper, intervalIntegral.integral_const, show a (i + 1) - a i = T / N by
        simp only [a, h, Nat.cast_add, Nat.cast_one]; ring, sub_self]
  have hD_bnd_partial : ∀ i : Fin N, ‖D i‖ ≤ 2 * (T / N) * X := fun i ↦ by
    by_cases hi : a i < t ∧ t < a (i + 1)
    · have hui : u i = a i := min_eq_left hi.1.le
      have huip : u (i + 1) = t := min_eq_right hi.2.le
      have hlen : t - a i ≤ T / N := by
        have : a (i + 1) - a i = T / N := by
          simp only [a, h, Nat.cast_add, Nat.cast_one]; ring
        linarith [hi.2]
      have hQ_piece : ‖∫ s in (u i)..(u (i + 1)), switchingField σ A W b N T s (z (mid i))‖ ≤
          (t - a i) * X := by
        rw [hui, huip]
        have hle : ‖∫ s in (a i)..t, switchingField σ A W b N T s (z (mid i))‖ ≤
            ∫ s in (a i)..t, X :=
          intervalIntegral.norm_integral_le_of_norm_le hi.1.le
            (Eventually.of_forall fun s _ ↦ hQ_bnd s (mid i) (hmid_Icc i))
            intervalIntegrable_const
        simpa [intervalIntegral.integral_const, smul_eq_mul] using hle
      have hQt_piece : ‖∫ s in (u i)..(u (i + 1)), wideField σ A W b (z (mid i))‖ ≤
          (t - a i) * X := by
        rw [hui, huip, intervalIntegral.integral_const, norm_smul,
          Real.norm_of_nonneg (sub_nonneg.mpr hi.1.le)]
        exact mul_le_mul_of_nonneg_left (hQtilde_bnd (mid i) (hmid_Icc i)) (sub_nonneg.mpr hi.1.le)
      calc ‖D i‖
          ≤ ‖∫ s in (u i)..(u (i + 1)), switchingField σ A W b N T s (z (mid i))‖ +
              ‖∫ s in (u i)..(u (i + 1)), wideField σ A W b (z (mid i))‖ := norm_sub_le _ _
        _ ≤ (t - a i) * X + (t - a i) * X := add_le_add hQ_piece hQt_piece
        _ = 2 * (t - a i) * X := by ring
        _ ≤ 2 * (T / N) * X := by gcongr
    · rw [not_and_or, not_lt, not_lt] at hi
      rw [hD_zero_of_le i hi, norm_zero]
      positivity
  have hD_sum : ‖∑ i : Fin N, D i‖ ≤ 2 * (T / N) * X := by
    by_cases hex : ∃ k : Fin N, a k < t ∧ t < a (k + 1)
    · obtain ⟨k, hk⟩ := hex
      have hother : ∀ i : Fin N, i ≠ k → D i = 0 := fun i hik ↦ by
        refine hD_zero_of_le i ?_
        rcases lt_or_gt_of_ne hik with hlt | hgt
        · right
          have h1 : (i : ℕ) + 1 ≤ k := Nat.succ_le_of_lt hlt
          have ha_le : a (i + 1) ≤ a k := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) hh_pos.le
          exact ha_le.trans hk.1.le
        · left
          have h1 : (k : ℕ) + 1 ≤ i := Nat.succ_le_of_lt hgt
          have ha_le : a (k + 1) ≤ a i := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) hh_pos.le
          exact hk.2.le.trans ha_le
      rw [Finset.sum_eq_single k (fun i _ hik ↦ hother i hik)
        (fun hk_not ↦ absurd (Finset.mem_univ k) hk_not)]
      exact hD_bnd_partial k
    · push Not at hex
      have hall : ∀ i : Fin N, D i = 0 := fun i ↦
        hD_zero_of_le i (by
          by_contra hnot
          rw [not_or, not_le, not_le] at hnot
          exact (hex i hnot.1).not_gt hnot.2)
      simp only [hall, Finset.sum_const_zero, norm_zero]
      positivity
  have hE₁_piece : ∀ i : Fin N, ‖E₁ i‖ ≤ Ktilde * X * (h ^ 2 / 4) := fun i ↦ by
    by_cases hi : a i < t
    · have hui : u i = a i := min_eq_left hi.le
      have huip_le : u (i + 1) ≤ a (i + 1) := min_le_left _ _
      have hle_u : u i ≤ u (i + 1) := hu_mono i
      have hnorm : ‖E₁ i‖ ≤ ∫ s in (u i)..(u (i + 1)), Ktilde * X * |s - mid i| := by
        refine intervalIntegral.norm_integral_le_of_norm_le hle_u ?_
          ((Continuous.intervalIntegrable (by fun_prop) _ _))
        refine Eventually.of_forall fun s hs ↦ ?_
        have hs_mem : s ∈ Icc 0 T := by
          have hs0 : 0 ≤ u i := (hu_mem i i.isLt.le).1
          have hsT : u (i + 1) ≤ T := (hu_mem (i + 1) i.isLt).2
          exact ⟨hs0.trans hs.1.le, hs.2.trans hsT⟩
        calc ‖switchingField σ A W b N T s (z s) - switchingField σ A W b N T s (z (mid i))‖
            ≤ Ktilde * ‖z s - z (mid i)‖ :=
              norm_switchingField_sub_le
                (fun u v ↦ by simpa [Real.dist_eq] using hσ.dist_le_mul u v)
                A W b N T s (z s) (z (mid i))
          _ ≤ Ktilde * (X * |s - mid i|) :=
              mul_le_mul_of_nonneg_left (hz_lip s hs_mem (mid i) (hmid_Icc i)) hK
          _ = Ktilde * X * |s - mid i| := by ring
      have hmono : (∫ s in (u i)..(u (i + 1)), Ktilde * X * |s - mid i|) ≤
          ∫ s in (a i)..(a (i + 1)), Ktilde * X * |s - mid i| :=
        intervalIntegral.integral_mono_interval hui.symm.le hle_u huip_le
          (Eventually.of_forall fun _ ↦ by positivity)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
      have heval :
          (∫ s in (a i)..(a (i + 1)), Ktilde * X * |s - mid i|) = Ktilde * X * (h ^ 2 / 4) := by
        rw [intervalIntegral.integral_const_mul, integral_abs_sub_midpoint (ha_mono i)]
        have hdiff : a (i + 1) - a i = h := by
          simp only [a, Nat.cast_add, Nat.cast_one]; ring
        rw [hdiff]
      exact hnorm.trans (hmono.trans_eq heval)
    · have hti : t ≤ a i := not_lt.mp hi
      have hui : u i = t := min_eq_right hti
      have huip : u (i + 1) = t := min_eq_right (hti.trans (ha_mono i))
      simp only [E₁, hui, huip, intervalIntegral.integral_same, norm_zero]
      positivity
  have hE₂_piece : ∀ i : Fin N, ‖E₂ i‖ ≤ Ktilde * X * (h ^ 2 / 4) := fun i ↦ by
    by_cases hi : a i < t
    · have hui : u i = a i := min_eq_left hi.le
      have huip_le : u (i + 1) ≤ a (i + 1) := min_le_left _ _
      have hle_u : u i ≤ u (i + 1) := hu_mono i
      have hnorm : ‖E₂ i‖ ≤ ∫ s in (u i)..(u (i + 1)), Ktilde * X * |s - mid i| := by
        refine intervalIntegral.norm_integral_le_of_norm_le hle_u ?_
          (Continuous.intervalIntegrable (by fun_prop) _ _)
        refine Eventually.of_forall fun s hs ↦ ?_
        have hs_mem : s ∈ Icc 0 T := by
          have hs0 : 0 ≤ u i := (hu_mem i i.isLt.le).1
          have hsT : u (i + 1) ≤ T := (hu_mem (i + 1) i.isLt).2
          exact ⟨hs0.trans hs.1.le, hs.2.trans hsT⟩
        calc ‖wideField σ A W b (z (mid i)) - wideField σ A W b (z s)‖
            ≤ Ktilde * ‖z (mid i) - z s‖ :=
              norm_wideField_sub_le (fun u v ↦ by simpa [Real.dist_eq] using hσ.dist_le_mul u v)
                A W b (z (mid i)) (z s)
          _ ≤ Ktilde * (X * |mid i - s|) :=
              mul_le_mul_of_nonneg_left (hz_lip (mid i) (hmid_Icc i) s hs_mem) hK
          _ = Ktilde * X * |s - mid i| := by rw [abs_sub_comm]; ring
      have hmono : (∫ s in (u i)..(u (i + 1)), Ktilde * X * |s - mid i|) ≤
          ∫ s in (a i)..(a (i + 1)), Ktilde * X * |s - mid i| :=
        intervalIntegral.integral_mono_interval hui.symm.le hle_u huip_le
          (Eventually.of_forall fun _ ↦ by positivity)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
      have heval :
          (∫ s in (a i)..(a (i + 1)), Ktilde * X * |s - mid i|) = Ktilde * X * (h ^ 2 / 4) := by
        rw [intervalIntegral.integral_const_mul, integral_abs_sub_midpoint (ha_mono i)]
        have hdiff : a (i + 1) - a i = h := by
          simp only [a, Nat.cast_add, Nat.cast_one]; ring
        rw [hdiff]
      exact hnorm.trans (hmono.trans_eq heval)
    · have hti : t ≤ a i := not_lt.mp hi
      have hui : u i = t := min_eq_right hti
      have huip : u (i + 1) = t := min_eq_right (hti.trans (ha_mono i))
      simp only [E₂, hui, huip, intervalIntegral.integral_same, norm_zero]
      positivity
  have hE₁_sum : ‖∑ i : Fin N, E₁ i‖ ≤ (N : ℝ) * (Ktilde * X * (h ^ 2 / 4)) := by
    calc ‖∑ i : Fin N, E₁ i‖
        ≤ ∑ i : Fin N, ‖E₁ i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, (Ktilde * X * (h ^ 2 / 4)) := Finset.sum_le_sum fun i _ ↦ hE₁_piece i
      _ = (N : ℝ) * (Ktilde * X * (h ^ 2 / 4)) := by simp
  have hE₂_sum : ‖∑ i : Fin N, E₂ i‖ ≤ (N : ℝ) * (Ktilde * X * (h ^ 2 / 4)) := by
    calc ‖∑ i : Fin N, E₂ i‖
        ≤ ∑ i : Fin N, ‖E₂ i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, (Ktilde * X * (h ^ 2 / 4)) := Finset.sum_le_sum fun i _ ↦ hE₂_piece i
      _ = (N : ℝ) * (Ktilde * X * (h ^ 2 / 4)) := by simp
  have hE_alg : (N : ℝ) * (Ktilde * X * (h ^ 2 / 4)) + (N : ℝ) * (Ktilde * X * (h ^ 2 / 4)) =
      Ktilde * X * T ^ 2 / (2 * N) := by
    dsimp [h]
    field_simp [hN0]
    ring
  calc ‖(∑ i : Fin N, D i) + (∑ i : Fin N, E₁ i) + (∑ i : Fin N, E₂ i)‖
      ≤ ‖∑ i : Fin N, D i‖ + ‖∑ i : Fin N, E₁ i‖ + ‖∑ i : Fin N, E₂ i‖ := by
        linarith [norm_add_le (∑ i : Fin N, D i + ∑ i : Fin N, E₁ i) (∑ i : Fin N, E₂ i),
          norm_add_le (∑ i : Fin N, D i) (∑ i : Fin N, E₁ i)]
    _ ≤ 2 * (T / N) * X + (N : ℝ) * (Ktilde * X * (h ^ 2 / 4)) +
          (N : ℝ) * (Ktilde * X * (h ^ 2 / 4)) :=
        add_le_add (add_le_add hD_sum hE₁_sum) hE₂_sum
    _ = 2 * (T / N) * X + Ktilde * X * T ^ 2 / (2 * N) := by linarith

/-- **Repaired quantitative flow approximation bound (arbitrary integral solutions, distinct initial
states).**
If `z` and `y` are continuous integral solutions on `[0, T]` of the `(T / N)`-periodic switching
neural ODE and the averaged wide neural ODE respectively, with `z 0 ∈ Metric.ball 0 r`, then for
every `t ∈ [0, T]`, `‖z t - y t‖` is bounded by
`(‖z 0 - y 0‖ + (2 * (T / N) * X + Ktilde * X * T ^ 2 / (2 * N))) * exp (Ktilde * T)`. -/
theorem integralSol_switchingField_sub_wideField_le {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {N : ℕ} (hN : 0 < N) {T r : ℝ} (hT : 0 < T) {z y : ℝ → L1Vec d}
    (hz_cont : ContinuousOn z (Icc 0 T)) (hz_init : z 0 ∈ Metric.ball 0 r)
    (hz_eq : ∀ t ∈ Icc 0 T, z t = z 0 + ∫ s in (0 : ℝ)..t, switchingField σ A W b N T s (z s))
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_eq : ∀ t ∈ Icc 0 T, y t = y 0 + ∫ s in (0 : ℝ)..t, wideField σ A W b (y s)) :
    let c := wideGrowthConst σ A b
    let Ktilde := wideLipConst (K : ℝ) A W
    let X := c + Ktilde * (r + c * T) * Real.exp (Ktilde * T)
    ∀ t ∈ Icc 0 T,
      ‖z t - y t‖ ≤
        (‖z 0 - y 0‖ + (2 * (T / N) * X + Ktilde * X * T ^ 2 / (2 * N))) *
          Real.exp (Ktilde * T) := by
  intro c Ktilde X t ht
  have hK : 0 ≤ Ktilde := wideLipConst_nonneg (K : ℝ) A W
  have hQ_int := integrableOn_switching_comp hσ A W b N hT.le hz_cont
  have hQtz_int := integrableOn_wide_comp hσ A W b hT.le hz_cont
  have hQty_int := integrableOn_wide_comp hσ A W b hT.le hy_cont
  have havg := norm_integral_switchingField_sub_wideField_le hσ A W b hN hT hz_cont hz_init hz_eq
  let C : ℝ := ‖z 0 - y 0‖ + (2 * (T / N) * X + Ktilde * X * T ^ 2 / (2 * N))
  have hgr : ∀ τ ∈ Icc 0 T, ‖z τ - y τ‖ ≤ C + Ktilde * ∫ s in (0 : ℝ)..τ, ‖z s - y s‖ := by
    intro τ hτ
    have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
    have hQ_ii := intervalIntegrable_sub_Icc hQ_int h0 hτ
    have hQtz_ii := intervalIntegrable_sub_Icc hQtz_int h0 hτ
    have hQty_ii := intervalIntegrable_sub_Icc hQty_int h0 hτ
    have hdiff_eq : z τ - y τ =
        (z 0 - y 0) +
          ((∫ s in (0 : ℝ)..τ, switchingField σ A W b N T s (z s)) -
            (∫ s in (0 : ℝ)..τ, wideField σ A W b (z s))) +
          ∫ s in (0 : ℝ)..τ, (wideField σ A W b (z s) - wideField σ A W b (y s)) := by
      rw [hz_eq τ hτ, hy_eq τ hτ, intervalIntegral.integral_sub hQtz_ii hQty_ii]
      abel
    have hu_ii : IntervalIntegrable (fun s ↦ ‖z s - y s‖) volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1).mpr
        ((hz_cont.sub hy_cont).norm.mono (Icc_subset_Icc_right hτ.2)).integrableOn_Icc
    have hlip_int : ‖∫ s in (0 : ℝ)..τ, (wideField σ A W b (z s) - wideField σ A W b (y s))‖ ≤
        Ktilde * ∫ s in (0 : ℝ)..τ, ‖z s - y s‖ := by
      have hpt : ∀ᵐ s, s ∈ Ioc 0 τ →
          ‖wideField σ A W b (z s) - wideField σ A W b (y s)‖ ≤ Ktilde * ‖z s - y s‖ :=
        Eventually.of_forall fun s _ ↦
          norm_wideField_sub_le (fun u v ↦ by simpa [Real.dist_eq] using hσ.dist_le_mul u v)
            A W b (z s) (y s)
      have hint := intervalIntegral.norm_integral_le_of_norm_le hτ.1 hpt (hu_ii.const_mul Ktilde)
      simpa [intervalIntegral.integral_const_mul] using hint
    calc ‖z τ - y τ‖
        ≤ ‖z 0 - y 0‖ +
            ‖(∫ s in (0 : ℝ)..τ, switchingField σ A W b N T s (z s)) -
              (∫ s in (0 : ℝ)..τ, wideField σ A W b (z s))‖ +
            ‖∫ s in (0 : ℝ)..τ, (wideField σ A W b (z s) - wideField σ A W b (y s))‖ := by
          rw [hdiff_eq]
          linarith [norm_add_le (z 0 - y 0 +
              ((∫ s in (0 : ℝ)..τ, switchingField σ A W b N T s (z s)) -
                (∫ s in (0 : ℝ)..τ, wideField σ A W b (z s))))
              (∫ s in (0 : ℝ)..τ, (wideField σ A W b (z s) - wideField σ A W b (y s))),
            norm_add_le (z 0 - y 0)
              ((∫ s in (0 : ℝ)..τ, switchingField σ A W b N T s (z s)) -
                (∫ s in (0 : ℝ)..τ, wideField σ A W b (z s)))]
      _ ≤ C + Ktilde * ∫ s in (0 : ℝ)..τ, ‖z s - y s‖ := by
          linarith [havg τ hτ, hlip_int]
  have hres := TauCeti.le_mul_exp_of_le_add_mul_integral (hz_cont.sub hy_cont).norm hK hgr t ht
  rw [sub_zero] at hres
  have hX : 0 ≤ X := (z_traj_and_lip_bounds hσ A W b hT.le hz_cont hz_init hz_eq).1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  exact hres.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK)) hC)

/-- **Repaired quantitative flow approximation bound for canonical flows (distinct initial
states).** Specializes `integralSol_switchingField_sub_wideField_le` to `switchingFlow` and
`wideFlow`. -/
theorem switchingFlow_sub_wideFlow_le {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {N : ℕ} (hN : 0 < N) {T r : ℝ} (hT : 0 < T)
    {z₀ y₀ : L1Vec d} (hz₀ : z₀ ∈ Metric.ball 0 r) :
    let c := wideGrowthConst σ A b
    let Ktilde := wideLipConst (K : ℝ) A W
    let X := c + Ktilde * (r + c * T) * Real.exp (Ktilde * T)
    ∀ t ∈ Icc 0 T,
      ‖switchingFlow hσ A W b N hT.le z₀ t - wideFlow σ A W b T y₀ t‖ ≤
        (‖z₀ - y₀‖ + (2 * (T / N) * X + Ktilde * X * T ^ 2 / (2 * N))) * Real.exp (Ktilde * T) := by
  intro c Ktilde X t ht
  have hres := integralSol_switchingField_sub_wideField_le hσ A W b hN hT
    (continuousOn_switchingFlow hσ A W b N hT.le z₀)
    (by simpa [switchingFlow_initial] using hz₀)
    (fun s hs ↦ by
      rw [switchingFlow_initial]
      exact switchingFlow_eq_integral hσ A W b N hT.le z₀ s hs)
    (continuousOn_wideFlow hσ A W b hT.le y₀)
    (fun s hs ↦ by
      rw [wideFlow_initial σ A W b hT.le]
      exact wideFlow_eq_integral hσ A W b hT.le y₀ s hs) t ht
  simpa [switchingFlow_initial, wideFlow_initial σ A W b hT.le] using hres

/-- **Repaired quantitative flow approximation bound (shared initial state `z₀ ∈ ball 0 r`).**
Exact repaired version of the `O(1 / N)` uniform trajectory estimate between the switching narrow
neural ODE and the wide neural ODE starting from the same initial condition `z₀`. -/
theorem switchingFlow_sub_wideFlow_le_of_eq_init {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {N : ℕ} (hN : 0 < N) {T r : ℝ} (hT : 0 < T)
    {z₀ : L1Vec d} (hz₀ : z₀ ∈ Metric.ball 0 r) :
    let c := wideGrowthConst σ A b
    let Ktilde := wideLipConst (K : ℝ) A W
    let X := c + Ktilde * (r + c * T) * Real.exp (Ktilde * T)
    ∀ t ∈ Icc 0 T,
      ‖switchingFlow hσ A W b N hT.le z₀ t - wideFlow σ A W b T z₀ t‖ ≤
        (2 * (T / N) * X + Ktilde * X * T ^ 2 / (2 * N)) * Real.exp (Ktilde * T) := by
  intro c Ktilde X t ht
  have h := switchingFlow_sub_wideFlow_le hσ A W b hN hT (y₀ := z₀) hz₀ t ht
  simpa only [sub_self, norm_zero, zero_add] using h

/-- Explicit switching-count threshold ensuring uniform `ε`-approximation of `wideFlow` by
`switchingFlow` on `Metric.ball 0 r × [0, T]`. -/
theorem switchingFlow_sub_wideFlow_lt_of_nat_gt {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {T r ε : ℝ} (hT : 0 < T) (hε : 0 < ε) {N : ℕ} (hN : 0 < N)
    (hN_gt :
      let c := wideGrowthConst σ A b
      let Ktilde := wideLipConst (K : ℝ) A W
      let X := c + Ktilde * (r + c * T) * Real.exp (Ktilde * T)
      ((2 * T * X + Ktilde * X * T ^ 2 / 2) * Real.exp (Ktilde * T)) / ε < (N : ℝ)) :
    ∀ z₀ ∈ Metric.ball 0 r, ∀ t ∈ Icc 0 T,
      ‖switchingFlow hσ A W b N hT.le z₀ t - wideFlow σ A W b T z₀ t‖ < ε := by
  intro z₀ hz₀ t ht
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c := wideGrowthConst σ A b
  let Ktilde := wideLipConst (K : ℝ) A W
  let X := c + Ktilde * (r + c * T) * Real.exp (Ktilde * T)
  have hbound := switchingFlow_sub_wideFlow_le_of_eq_init hσ A W b hN hT hz₀ t ht
  have halg : (2 * (T / N) * X + Ktilde * X * T ^ 2 / (2 * N)) * Real.exp (Ktilde * T) =
      ((2 * T * X + Ktilde * X * T ^ 2 / 2) * Real.exp (Ktilde * T)) / (N : ℝ) := by
    field_simp [hNpos.ne']
  rw [halg] at hbound
  have hlt : ((2 * T * X + Ktilde * X * T ^ 2 / 2) * Real.exp (Ktilde * T)) / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hε] at hN_gt
    linarith
  exact hbound.trans_lt hlt

/-- **Quantitative switching-count convergence**: for every `ε > 0`, there exists a positive
switching count `N` such that `switchingFlow` uniformly approximates `wideFlow` within `ε` on
`Metric.ball 0 r × [0, T]`. -/
theorem exists_numSwitches_switchingFlow_sub_wideFlow_lt {m d : ℕ} [NeZero m] {σ : ℝ → ℝ}
    {K : ℝ≥0} (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {T r ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ z₀ ∈ Metric.ball 0 r, ∀ t ∈ Icc 0 T,
      ‖switchingFlow hσ A W b N hT.le z₀ t - wideFlow σ A W b T z₀ t‖ < ε := by
  let c := wideGrowthConst σ A b
  let Ktilde := wideLipConst (K : ℝ) A W
  let X := c + Ktilde * (r + c * T) * Real.exp (Ktilde * T)
  let M : ℝ := ((2 * T * X + Ktilde * X * T ^ 2 / 2) * Real.exp (Ktilde * T)) / ε
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max 0 M)
  have hN : 0 < N := by
    have : (0 : ℝ) < N := (le_max_left 0 M).trans_lt hN_gt
    exact Nat.cast_pos.mp this
  refine ⟨N, hN, switchingFlow_sub_wideFlow_lt_of_nat_gt hσ A W b hT hε hN ?_⟩
  exact (le_max_right 0 M).trans_lt hN_gt

/-- **Quantitative approximation of the wide time-one flow map by the narrow switching time-one
flow map** on `Metric.ball 0 r`. -/
theorem switchingTimeOneMap_sub_wideTimeOneMap_le {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {N : ℕ} (hN : 0 < N) {r : ℝ} {z₀ : L1Vec d}
    (hz₀ : z₀ ∈ Metric.ball 0 r) :
    let c := wideGrowthConst σ A b
    let Ktilde := wideLipConst (K : ℝ) A W
    let X := c + Ktilde * (r + c) * Real.exp Ktilde
    ‖switchingTimeOneMap hσ A W b N z₀ - wideTimeOneMap σ A W b z₀‖ ≤
      (2 * X / N + Ktilde * X / (2 * N)) * Real.exp Ktilde := by
  have h := switchingFlow_sub_wideFlow_le_of_eq_init hσ A W b hN zero_lt_one hz₀ 1
    (right_mem_Icc.mpr zero_le_one)
  simp only [mul_one, one_pow] at h
  rw [switchingTimeOneMap_def, wideTimeOneMap_def]
  refine h.trans_eq ?_
  ring

/-- Uniform `ε`-approximation of `wideTimeOneMap` by `switchingTimeOneMap` on `Metric.ball 0 r`. -/
theorem exists_numSwitches_switchingTimeOneMap_sub_wideTimeOneMap_lt {m d : ℕ} [NeZero m]
    {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) {r ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ z₀ ∈ Metric.ball 0 r,
      ‖switchingTimeOneMap hσ A W b N z₀ - wideTimeOneMap σ A W b z₀‖ < ε := by
  obtain ⟨N, hN, h⟩ := exists_numSwitches_switchingFlow_sub_wideFlow_lt hσ A W b zero_lt_one hε
  exact ⟨N, hN, fun z₀ hz₀ ↦ h z₀ hz₀ 1 (right_mem_Icc.mpr zero_le_one)⟩

end FlowAveraging

/-! ### Intended-domain non-vacuity witness -/

section NonvacuityWitness

/-- Non-commuting outer weight matrices for the 2-piece, 2-dimensional ReLU witness. -/
def witnessA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | ⟨0, _⟩ => Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0
  | ⟨1, _⟩ => Matrix.of fun i j ↦ if i = 1 ∨ j = 0 then 1 else 0

/-- Definitional expansion of `witnessA`. -/
theorem witnessA_def (k : Fin 2) :
    witnessA k = match k with
      | ⟨0, _⟩ => Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then (1 : ℝ) else 0
      | ⟨1, _⟩ => Matrix.of fun i j ↦ if i = 1 ∨ j = 0 then (1 : ℝ) else 0 := by
  fin_cases k <;> rfl

/-- Non-commuting inner weight matrices for the 2-piece, 2-dimensional ReLU witness. -/
def witnessW : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | ⟨0, _⟩ => Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 0 else 1
  | ⟨1, _⟩ => Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 2 else if i = 1 ∧ j = 0 then 0 else 1

/-- Definitional expansion of `witnessW`. -/
theorem witnessW_def (k : Fin 2) :
    witnessW k = match k with
      | ⟨0, _⟩ =>
          Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (2 : ℝ) else if i = 0 ∧ j = 1 then 0 else 1
      | ⟨1, _⟩ =>
          Matrix.of fun i j ↦
            if i = 1 ∧ j = 1 then (2 : ℝ) else if i = 1 ∧ j = 0 then 0 else 1 := by
  fin_cases k <;> rfl

/-- Nonzero bias vectors for the 2-piece, 2-dimensional ReLU witness. -/
def witnessb : Fin 2 → L1Vec 2
  | ⟨0, _⟩ => WithLp.toLp 1 ![1, 0]
  | ⟨1, _⟩ => WithLp.toLp 1 ![0, 1]

/-- Definitional expansion of `witnessb`. -/
theorem witnessb_def (k : Fin 2) :
    witnessb k = match k with
      | ⟨0, _⟩ => WithLp.toLp 1 ![1, 0]
      | ⟨1, _⟩ => WithLp.toLp 1 ![0, 1] := by
  fin_cases k <;> rfl

/-- Initial state in `Metric.ball 0 2` for the 2-dimensional ReLU witness. -/
def witnessInit : L1Vec 2 :=
  WithLp.toLp 1 ![1, 0]

/-- Definitional expansion of `witnessInit`. -/
theorem witnessInit_def : witnessInit = WithLp.toLp 1 ![1, 0] := rfl

/-- **Intended-domain non-vacuity witness**: a concrete 2-dimensional, 2-piece ReLU neural ODE
with non-commuting matrices `A`, `W`, nonzero biases `b`, initial state `z₀ ∈ Metric.ball 0 2`,
strictly positive `wideGrowthConst` and `wideLipConst`, and a nontrivial quantitative bound from
`switchingFlow_sub_wideFlow_le_of_eq_init`. -/
theorem flowAveragingWitness_nonvacuous :
    (witnessA 0 * witnessA 1 ≠ witnessA 1 * witnessA 0) ∧
    (witnessW 0 * witnessW 1 ≠ witnessW 1 * witnessW 0) ∧
    (witnessb 0 ≠ 0 ∧ witnessb 1 ≠ 0) ∧
    (0 < wideGrowthConst relu witnessA witnessb) ∧
    (0 < wideLipConst (1 : ℝ) witnessA witnessW) ∧
    (witnessInit ∈ Metric.ball 0 2) ∧
    (∀ N : ℕ, 0 < N → ∀ t ∈ Icc (0 : ℝ) 1,
      let c := wideGrowthConst relu witnessA witnessb
      let Ktilde := wideLipConst (1 : ℝ) witnessA witnessW
      let X := c + Ktilde * (2 + c * 1) * Real.exp (Ktilde * 1)
      ‖switchingFlow lipschitzWith_relu witnessA witnessW witnessb N zero_le_one witnessInit t -
          wideFlow relu witnessA witnessW witnessb 1 witnessInit t‖ ≤
        (2 * ((1 : ℝ) / (N : ℝ)) * X + Ktilde * X * 1 ^ 2 / (2 * (N : ℝ))) *
          Real.exp (Ktilde * 1)) := by
  have hA_nc : witnessA 0 * witnessA 1 ≠ witnessA 1 * witnessA 0 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [witnessA, Matrix.mul_apply] at h00
  have hW_nc : witnessW 0 * witnessW 1 ≠ witnessW 1 * witnessW 0 := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h
    simp [witnessW, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hb0 : witnessb 0 ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : L1Vec 2 ↦ v 0) h
    simp [witnessb] at h0
  have hb1 : witnessb 1 ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : L1Vec 2 ↦ v 1) h
    simp [witnessb] at h1
  have hnorm_A0 : 0 < Matrix.maxColL1Norm (witnessA 0) := by
    refine lt_of_lt_of_le (b := Matrix.colL1Norm (witnessA 0) 0) ?_
      (Matrix.colL1Norm_le_maxColL1Norm _ 0)
    rw [Matrix.colL1Norm_def, Fin.sum_univ_two]
    simp [witnessA]
  have hnorm_W0 : 0 < Matrix.maxColL1Norm (witnessW 0) := by
    refine lt_of_lt_of_le (b := Matrix.colL1Norm (witnessW 0) 0) ?_
      (Matrix.colL1Norm_le_maxColL1Norm _ 0)
    rw [Matrix.colL1Norm_def, Fin.sum_univ_two]
    simp [witnessW]
    norm_num
  have hnorm_b0 : 0 < ‖vecAct relu (witnessb 0)‖ := by
    rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, vecAct_apply, vecAct_apply]
    simp [witnessb, relu_def]
  have hc_pos : 0 < wideGrowthConst relu witnessA witnessb := by
    rw [wideGrowthConst_def]
    refine mul_pos (by norm_num) ?_
    let f : Fin 2 → ℝ≥0 := fun i ↦
      (Matrix.maxColL1Norm (witnessA i) * ‖vecAct relu (witnessb i)‖).toNNReal
    have hterm : 0 < f 0 := Real.toNNReal_pos.mpr (mul_pos hnorm_A0 hnorm_b0)
    exact hterm.trans_le (Finset.le_sup (f := f) (Finset.mem_univ (0 : Fin 2)))
  have hK_pos : 0 < wideLipConst (1 : ℝ) witnessA witnessW := by
    rw [wideLipConst_def]
    refine mul_pos (by norm_num) ?_
    let f : Fin 2 → ℝ≥0 := fun i ↦
      (1 * Matrix.maxColL1Norm (witnessA i) * Matrix.maxColL1Norm (witnessW i)).toNNReal
    have hterm : 0 < f 0 := Real.toNNReal_pos.mpr (mul_pos (mul_pos one_pos hnorm_A0) hnorm_W0)
    exact hterm.trans_le (Finset.le_sup (f := f) (Finset.mem_univ (0 : Fin 2)))
  have hinit : witnessInit ∈ Metric.ball 0 2 := by
    rw [mem_ball_zero_iff, PiLp.norm_eq_of_L1, Fin.sum_univ_two]
    simp [witnessInit]
  refine ⟨hA_nc, hW_nc, ⟨hb0, hb1⟩, hc_pos, hK_pos, hinit, fun N hN t ht ↦ ?_⟩
  exact switchingFlow_sub_wideFlow_le_of_eq_init lipschitzWith_relu witnessA witnessW witnessb
    hN zero_lt_one hinit t ht

end NonvacuityWitness

end Papers.arxiv_2503_04068
