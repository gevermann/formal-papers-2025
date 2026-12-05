/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satish Vedula, Koto Omiloli, Ayobami
   Olajube, Olugbenga Anubi, "Predictive Energy Management for Mitigating Load Altering Attacks
   for Islanded Microgrids Using Battery Energy Storage Systems", arXiv:2507.01852,
   https://arxiv.org/abs/2507.01852. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.FilippovSignum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_01852.Preliminaries

import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# AC Power Load Sliding Mode Control for Islanded Microgrids

Formalization of Section 3.2 of Vedula–Omiloli–Olajube–Anubi (`arXiv:2507.01852`): the dq-frame
AC power load model, disturbance decomposition, coordinatewise Filippov sliding mode differential
inclusion, global solution existence, Lyapunov dissipation, global asymptotic stability, and
finite-time reaching analysis.

## Main declarations

- `Papers.arxiv_2507_01852.LoadParams`, `Papers.arxiv_2507_01852.IsPosLoadParams`:
  AC power load electrical parameters `(rL, lL)` and positivity predicate.
- `Papers.arxiv_2507_01852.loadDisturbance`,
  `Papers.arxiv_2507_01852.hasDerivAt_load_dynamics_iff`: dq-frame load disturbance
  decomposition and equivalence of the two load ODE formulations.
- `Papers.arxiv_2507_01852.loadSlidingManifold`,
  `Papers.arxiv_2507_01852.loadSlidingFeedback`,
  `Papers.arxiv_2507_01852.loadSlidingField`: sliding manifold, discontinuous feedback law,
  and Filippov set-valued differential inclusion field.
- `Papers.arxiv_2507_01852.exists_loadSlidingSolFrom`: global Filippov solution existence on
  `[0, ∞)` for measurable locally essentially bounded disturbances.
- `Papers.arxiv_2507_01852.loadLyapunov`, `Papers.arxiv_2507_01852.loadReachingTime`,
  `Papers.arxiv_2507_01852.loadReachingTime_log_arg_mem_Ioo`,
  `Papers.arxiv_2507_01852.loadLyapunov_le_exp_of_loadSlidingSol`,
  `Papers.arxiv_2507_01852.load_sliding_mode_stability`,
  `Papers.arxiv_2507_01852.exists_loadSlidingSolFrom_of_bound`: Lyapunov dissipation,
  Remark 2 ratio containment in `(0, 1)`, global asymptotic stability, exponential decay,
  finite-time reaching, and bounded-disturbance existence with reaching guarantees.
- `Papers.arxiv_2507_01852.load_dissipation_strict_slack_witness`,
  `Papers.arxiv_2507_01852.load_benchmark_witness`: strict $\ell^1 / \ell^2$ slack and
  modified IEEE 9-bus load parameter non-vacuity witnesses.

## Source correspondence

- `main.tex` (`arXiv:2507.01852`, Section 3.2, lines 201–276):
  - Equations `\eqref{ac_powerload_dynamics}`–`\eqref{ac_powerload_bounded_dynamics}`
    (lines 203–209): `LoadParams`, `IsPosLoadParams`, `loadDisturbance`,
    `load_rhs_eq_loadDisturbance_add`, `hasDerivAt_load_dynamics_iff`.
  - Lines 210–229 and equation `\eqref{ac_pl_controllaw}`: `loadSlidingManifold`,
    `loadSlidingFeedback`, `loadSlidingField`, `mem_loadSlidingField_iff_smul`,
    `exists_loadSlidingSolFrom`. Note that the prose at line 214 mentions an unused scalar
    `\alpha > 0`, and lines 219–225 implicitly treat the reference current `\mathbf{i}_{L_r}` as
    constant so that `\dot{\boldsymbol{\sigma}} = \dot{\mathbf{i}}_L`.
  - Proposition 2 and `\eqref{slifding_reaching_cond}` (lines 232–273): `loadLyapunov`,
    `loadReachingTime`, `loadLyapunov_ae_deriv_le`, `load_sliding_mode_stability`,
    `exists_loadSlidingSolFrom_of_bound`. Here `\rho > \overline{L}` together with the
    nonnegativity `0 \le \overline{L}` implied by `\|f_L(t)\| \le \overline{L}` ensures
    `0 < \rho`, and coordinatewise `ODE.euclideanSetValuedSgn` yields the tight pairing bound
    `⟪\sigma, \eta⟫ = \|\sigma\|_1 \ge \|\sigma\|_2` (with strict slack whenever both dq
    components are nonzero).
  - Remark 2 (lines 274–276): `loadReachingTime_log_arg_mem_Ioo` (for `\sigma(0) \ne 0`,
    matching Proposition 2's `\|\sigma(0)\| \ne 0` side condition) and `loadReachingTime_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2507_01852

/-! ### 1. AC Power Load Model and Disturbance Decomposition -/

section LoadModel

/-- Electrical parameters of a single dq-frame AC power load: resistance `rL` and inductance `lL`.
-/
@[ext]
structure LoadParams where
  /-- Load resistance `r_L`. -/
  rL : ℝ
  /-- Load inductance `l_L`. -/
  lL : ℝ

/-- Positivity predicate for AC power load electrical parameters: `0 < rL` and `0 < lL`. -/
def IsPosLoadParams (p : LoadParams) : Prop :=
  0 < p.rL ∧ 0 < p.lL

/-- Definitional unfolding of `IsPosLoadParams`. -/
theorem isPosLoadParams_def (p : LoadParams) :
    IsPosLoadParams p = (0 < p.rL ∧ 0 < p.lL) := rfl

/-- Characterization of `IsPosLoadParams`. -/
@[simp, grind =]
theorem isPosLoadParams_iff {p : LoadParams} :
    IsPosLoadParams p ↔ 0 < p.rL ∧ 0 < p.lL := Iff.rfl

/-- Positive resistance extracted from `IsPosLoadParams`. -/
theorem IsPosLoadParams.rL_pos {p : LoadParams} (hp : IsPosLoadParams p) : 0 < p.rL := hp.1

/-- Positive inductance extracted from `IsPosLoadParams`. -/
theorem IsPosLoadParams.lL_pos {p : LoadParams} (hp : IsPosLoadParams p) : 0 < p.lL := hp.2

/-- Nonzero inductance extracted from `IsPosLoadParams`. -/
theorem IsPosLoadParams.lL_ne_zero {p : LoadParams} (hp : IsPosLoadParams p) : p.lL ≠ 0 :=
  hp.2.ne'

/-- Lumped dq-frame AC power load disturbance `f_L(i_L, v_g) = -(r_L I - l_L ω_e J) i_L - v_g`
combining resistive drop, rotational cross-coupling, and grid voltage. -/
noncomputable def loadDisturbance (p : LoadParams) (ωe : ℝ)
    (iL vg : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -((p.rL • iL - (p.lL * ωe) • skewJCLM iL) + vg)

/-- Definitional unfolding of `loadDisturbance`. -/
theorem loadDisturbance_def (p : LoadParams) (ωe : ℝ) (iL vg : EuclideanSpace ℝ (Fin 2)) :
    loadDisturbance p ωe iL vg = -((p.rL • iL - (p.lL * ωe) • skewJCLM iL) + vg) := rfl

/-- Expanded vector expression for `loadDisturbance`. -/
@[simp, grind =]
theorem loadDisturbance_eq (p : LoadParams) (ωe : ℝ) (iL vg : EuclideanSpace ℝ (Fin 2)) :
    loadDisturbance p ωe iL vg = -(p.rL • iL) + (p.lL * ωe) • skewJCLM iL - vg := by
  rw [loadDisturbance_def]
  abel

/-- Continuous linear operator form `-(r_L I - l_L ω_e J) i_L - v_g` of `loadDisturbance`. -/
theorem loadDisturbance_eq_clm (p : LoadParams) (ωe : ℝ) (iL vg : EuclideanSpace ℝ (Fin 2)) :
    loadDisturbance p ωe iL vg =
      -((p.rL • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        (p.lL * ωe) • skewJCLM) iL) - vg := by
  rw [loadDisturbance_def]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  abel

/-- Algebraic equivalence between the full dq-frame AC power load right-hand side and
`loadDisturbance p ωe iL vg + vL`. -/
theorem load_rhs_eq_loadDisturbance_add (p : LoadParams) (ωe : ℝ)
    (iL vL vg : EuclideanSpace ℝ (Fin 2)) :
    -((p.rL • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
        (p.lL * ωe) • skewJCLM) iL) + vL - vg =
      loadDisturbance p ωe iL vg + vL := by
  rw [loadDisturbance_eq_clm]
  abel

/-- Equivalence between the expanded AC power load ODE and the lumped-disturbance load ODE at
time `t`. -/
theorem hasDerivAt_load_dynamics_iff (p : LoadParams) {ωe : ℝ → ℝ}
    {iL vL vg : ℝ → EuclideanSpace ℝ (Fin 2)} {iL' : EuclideanSpace ℝ (Fin 2)} {t : ℝ} :
    p.lL • iL' =
        -((p.rL • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
          (p.lL * ωe t) • skewJCLM) (iL t)) + vL t - vg t ↔
      p.lL • iL' = loadDisturbance p (ωe t) (iL t) (vg t) + vL t := by
  rw [load_rhs_eq_loadDisturbance_add]

/-- Power pairing identity for `loadDisturbance`: rotational quadrature cross-coupling drops out
by skew-symmetry of `skewJCLM`. -/
theorem inner_loadDisturbance (p : LoadParams) (ωe : ℝ) (iL vg : EuclideanSpace ℝ (Fin 2)) :
    ⟪iL, loadDisturbance p ωe iL vg⟫_ℝ = -p.rL * ‖iL‖ ^ 2 - ⟪iL, vg⟫_ℝ := by
  rw [loadDisturbance_eq, sub_eq_add_neg, inner_add_right, inner_add_right, inner_neg_right,
    inner_neg_right, inner_smul_right, inner_smul_right, skewJ_inner_self, mul_zero, add_zero,
    real_inner_self_eq_norm_sq]
  ring

end LoadModel

/-! ### 2. Sliding Manifold and Filippov Differential Inclusion -/

section SlidingInclusion

/-- Load current sliding manifold variable `σ = iL - iLr`. -/
def loadSlidingManifold (iL iLr : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  iL - iLr

/-- Definitional unfolding of `loadSlidingManifold`. -/
theorem loadSlidingManifold_def (iL iLr : EuclideanSpace ℝ (Fin 2)) :
    loadSlidingManifold iL iLr = iL - iLr := rfl

/-- Vector subtraction form of `loadSlidingManifold`. -/
@[simp, grind =]
theorem loadSlidingManifold_eq (iL iLr : EuclideanSpace ℝ (Fin 2)) :
    loadSlidingManifold iL iLr = iL - iLr := rfl

/-- For a constant reference current `iLr`, any derivative of `iL` is also the derivative of
`loadSlidingManifold (iL ·) iLr`. -/
theorem hasDerivAt_loadSlidingManifold_const {iL : ℝ → EuclideanSpace ℝ (Fin 2)}
    (iLr : EuclideanSpace ℝ (Fin 2)) {iL' : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h : HasDerivAt iL iL' t) :
    HasDerivAt (fun s ↦ loadSlidingManifold (iL s) iLr) iL' t :=
  h.sub_const iLr

/-- For a constant reference current `iLr`, `deriv (fun s ↦ loadSlidingManifold (iL s) iLr) t`
equals `deriv iL t`. -/
theorem deriv_loadSlidingManifold_const {iL : ℝ → EuclideanSpace ℝ (Fin 2)}
    (iLr : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    deriv (fun s ↦ loadSlidingManifold (iL s) iLr) t = deriv iL t :=
  deriv_sub_const iLr

/-- Set-valued Filippov sliding mode control law `v_L ∈ -ρ · sgn(σ) - k · σ`. -/
def loadSlidingFeedback (k ρ : ℝ) (σ : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {vL | ∃ η ∈ ODE.euclideanSetValuedSgn σ, vL = -(ρ • η) - k • σ}

/-- Definitional unfolding of `loadSlidingFeedback`. -/
theorem loadSlidingFeedback_def (k ρ : ℝ) (σ : EuclideanSpace ℝ (Fin 2)) :
    loadSlidingFeedback k ρ σ =
      {vL | ∃ η ∈ ODE.euclideanSetValuedSgn σ, vL = -(ρ • η) - k • σ} := rfl

/-- Membership characterization for `loadSlidingFeedback`. -/
@[simp, grind =]
theorem mem_loadSlidingFeedback_iff {k ρ : ℝ} {σ vL : EuclideanSpace ℝ (Fin 2)} :
    vL ∈ loadSlidingFeedback k ρ σ ↔
      ∃ η ∈ ODE.euclideanSetValuedSgn σ, vL = -(ρ • η) - k • σ := Iff.rfl

/-- Filippov set-valued vector field for the closed-loop AC power load sliding mode dynamics
`\dot{σ}(t) ∈ (-k / lL) • σ + (1 / lL) • fL(t) + (-ρ / lL) • sgn(σ)`. -/
def loadSlidingField (lL k ρ : ℝ) (fL : ℝ → EuclideanSpace ℝ (Fin 2)) :
    ℝ → EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
  fun t x ↦ {y | ∃ η ∈ ODE.euclideanSetValuedSgn x,
    y = (-k / lL) • x + (1 / lL) • fL t + (-ρ / lL) • η}

/-- Definitional unfolding of `loadSlidingField`. -/
theorem loadSlidingField_def (lL k ρ : ℝ) (fL : ℝ → EuclideanSpace ℝ (Fin 2)) :
    loadSlidingField lL k ρ fL =
      fun t x ↦ {y | ∃ η ∈ ODE.euclideanSetValuedSgn x,
        y = (-k / lL) • x + (1 / lL) • fL t + (-ρ / lL) • η} := rfl

/-- Membership characterization for `loadSlidingField`. -/
@[simp, grind =]
theorem mem_loadSlidingField_iff {lL k ρ : ℝ} {fL : ℝ → EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} {x y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ loadSlidingField lL k ρ fL t x ↔
      ∃ η ∈ ODE.euclideanSetValuedSgn x,
        y = (-k / lL) • x + (1 / lL) • fL t + (-ρ / lL) • η := Iff.rfl

/-- Scaled membership characterization `lL • y = fL t - ρ • η - k • x` for `loadSlidingField`
whenever `lL ≠ 0`. -/
theorem mem_loadSlidingField_iff_smul {lL k ρ : ℝ} (hlL : lL ≠ 0)
    (fL : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ loadSlidingField lL k ρ fL t x ↔
      ∃ η ∈ ODE.euclideanSetValuedSgn x, lL • y = fL t - ρ • η - k • x := by
  rw [mem_loadSlidingField_iff]
  refine exists_congr fun η ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hy
    calc lL • y
        = lL • ((-k / lL) • x + (1 / lL) • fL t + (-ρ / lL) • η) := by rw [hy]
      _ = (lL * (-k / lL)) • x + (lL * (1 / lL)) • fL t + (lL * (-ρ / lL)) • η := by
          simp only [smul_add, smul_smul]
      _ = (-k) • x + (1 : ℝ) • fL t + (-ρ) • η := by
          rw [mul_div_cancel₀ _ hlL, mul_div_cancel₀ _ hlL, mul_div_cancel₀ _ hlL]
      _ = fL t - ρ • η - k • x := by
          simp only [one_smul, neg_smul]
          abel
  · intro hsmul
    have hinv : (1 / lL) • (lL • y) = y := by
      rw [smul_smul, one_div_mul_cancel hlL, one_smul]
    calc y
        = (1 / lL) • (lL • y) := hinv.symm
      _ = (1 / lL) • (fL t - ρ • η - k • x) := by rw [hsmul]
      _ = (1 / lL) • fL t + (-ρ / lL) • η + (-k / lL) • x := by
          simp only [sub_eq_add_neg, smul_add, smul_neg, smul_smul]
          rw [show (1 / lL) * ρ = ρ / lL by ring, show (1 / lL) * k = k / lL by ring]
          simp only [neg_div, neg_smul]
      _ = (-k / lL) • x + (1 / lL) • fL t + (-ρ / lL) • η := by abel

/-- Equivalent feedback characterization of `loadSlidingField` via `loadSlidingFeedback`. -/
theorem mem_loadSlidingField_iff_feedback {lL k ρ : ℝ} (hlL : lL ≠ 0)
    (fL : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    y ∈ loadSlidingField lL k ρ fL t x ↔
      ∃ vL ∈ loadSlidingFeedback k ρ x, lL • y = fL t + vL := by
  rw [mem_loadSlidingField_iff_smul hlL]
  constructor
  · rintro ⟨η, hη, hEq⟩
    refine ⟨-(ρ • η) - k • x, ⟨η, hη, rfl⟩, ?_⟩
    rw [hEq]
    abel
  · rintro ⟨vL, ⟨η, hη, rfl⟩, hEq⟩
    refine ⟨η, hη, ?_⟩
    rw [hEq]
    abel

/-- Along any global Filippov solution of `loadSlidingField` for the sliding error
`σ(t) = iL(t) - iLr` with constant reference current `iLr` and disturbance
`fL(t) = loadDisturbance p (ωe t) (iL t) (vg t)`, the load current `iL` satisfies the closed-loop
dq-frame load inclusion almost everywhere on every finite horizon `[0, T]`. -/
theorem ae_loadCurrent_dynamics_of_slidingSol {p : LoadParams} (hp : IsPosLoadParams p)
    {k ρ : ℝ} {ωe : ℝ → ℝ} {iL vg : ℝ → EuclideanSpace ℝ (Fin 2)}
    (iLr : EuclideanSpace ℝ (Fin 2))
    (hσ : ODE.IsNonautDiffInclusionSolFrom
      (loadSlidingField p.lL k ρ (fun t ↦ loadDisturbance p (ωe t) (iL t) (vg t)))
      0 (fun t ↦ loadSlidingManifold (iL t) iLr))
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      ∃ vL ∈ loadSlidingFeedback k ρ (loadSlidingManifold (iL t) iLr),
        p.lL • deriv iL t =
          -((p.rL • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) -
            (p.lL * ωe t) • skewJCLM) (iL t)) + vL - vg t := by
  filter_upwards [hσ.ae_hasDerivAt_mem hT] with t ⟨_, hmem⟩
  rw [deriv_loadSlidingManifold_const] at hmem
  obtain ⟨vL, hvL, hEq⟩ := (mem_loadSlidingField_iff_feedback hp.lL_ne_zero _ t _ _).mp hmem
  refine ⟨vL, hvL, ?_⟩
  rwa [load_rhs_eq_loadDisturbance_add]

end SlidingInclusion

/-! ### 3. Global Filippov Existence -/

section GlobalExistence

private theorem card_fin_two : Fintype.card (Fin 2) = 2 := by simp

/-- Global Filippov solution existence on `[0, ∞)` for `loadSlidingField lL k ρ fL` whenever
`0 < lL` and the disturbance `fL` is `AEStronglyMeasurable` and locally essentially bounded on
every `[0, T]` (`T > 0`). -/
theorem exists_loadSlidingSolFrom {lL k ρ : ℝ} (hlL : 0 < lL)
    {fL : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hfL_meas : ∀ T > (0 : ℝ), AEStronglyMeasurable fL (volume.restrict (Set.Icc 0 T)))
    (hfL_bdd : ∀ T > (0 : ℝ),
      ∃ Mf ≥ (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖fL t‖ ≤ Mf)
    (σ₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ σ : ℝ → EuclideanSpace ℝ (Fin 2), σ 0 = σ₀ ∧
      ODE.IsNonautDiffInclusionSolFrom (loadSlidingField lL k ρ fL) 0 σ ∧
      ∀ T ≥ 0, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        ∃ η ∈ ODE.euclideanSetValuedSgn (σ t), lL • deriv σ t = fL t - ρ • η - k • σ t := by
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (-k / lL) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (-ρ / lL) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let K : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun x ↦ B '' ODE.euclideanSetValuedSgn x
  have hK : ODE.IsMarchaudMap K :=
    ODE.isMarchaudMap_image_clm ODE.isMarchaudMap_euclideanSetValuedSgn B
  let R : ℝ := (|ρ| / lL) * Real.sqrt 2
  have hR : 0 ≤ R :=
    mul_nonneg (div_nonneg (abs_nonneg ρ) hlL.le) (Real.sqrt_nonneg 2)
  have hK_bdd : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ w ∈ K x, ‖w‖ ≤ R := by
    rintro x _ ⟨η, hη, rfl⟩
    have hη_norm : ‖η‖ ≤ Real.sqrt 2 := by
      simpa only [card_fin_two, Nat.cast_ofNat] using
        ODE.norm_le_sqrt_card_of_mem_euclideanSetValuedSgn hη
    have hBη : B η = (-ρ / lL) • η := rfl
    rw [hBη, norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos hlL]
    exact mul_le_mul_of_nonneg_left hη_norm (div_nonneg (abs_nonneg ρ) hlL.le)
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 / lL) • fL t
  have hg_meas : ∀ T > (0 : ℝ), AEStronglyMeasurable g (volume.restrict (Set.Icc 0 T)) :=
    fun T hT ↦ (hfL_meas T hT).const_smul (1 / lL)
  have hg_bdd : ∀ T > (0 : ℝ),
      ∃ Mg ≥ (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖g t‖ ≤ Mg := fun T hT ↦ by
    obtain ⟨Mf, hMf, hfb⟩ := hfL_bdd T hT
    refine ⟨(1 / lL) * Mf, mul_nonneg (div_nonneg zero_le_one hlL.le) hMf, ?_⟩
    filter_upwards [hfb] with t ht
    have hinv_pos : 0 ≤ 1 / lL := div_nonneg zero_le_one hlL.le
    simpa only [g, norm_smul, Real.norm_eq_abs, abs_of_nonneg hinv_pos] using
      mul_le_mul_of_nonneg_left ht hinv_pos
  obtain ⟨σ, hσ0, hσ_sol⟩ :=
    ODE.exists_isNonautDiffInclusionSolFrom_affine_marchaud A hK hR hK_bdd hg_meas hg_bdd σ₀
  have hF_sub : ∀ t ≥ (0 : ℝ), ∀ x,
      {y | ∃ w ∈ K x, y = A x + g t + w} ⊆ loadSlidingField lL k ρ fL t x := by
    rintro t _ x _ ⟨w, ⟨η, hη, rfl⟩, rfl⟩
    refine (mem_loadSlidingField_iff).mpr ⟨η, hη, ?_⟩
    rfl
  have hσ_load : ODE.IsNonautDiffInclusionSolFrom (loadSlidingField lL k ρ fL) 0 σ :=
    hσ_sol.mono_field hF_sub
  refine ⟨σ, hσ0, hσ_load, fun T hT ↦ ?_⟩
  filter_upwards [hσ_load.ae_hasDerivAt_mem hT] with t ⟨_, hmem⟩
  exact (mem_loadSlidingField_iff_smul hlL.ne' fL t (σ t) (deriv σ t)).mp hmem

end GlobalExistence

/-! ### 4. Lyapunov Dissipation, Asymptotic Stability, and Finite-Time Reaching -/

section StabilityAndReaching

/-- Quadratic Lyapunov candidate `V(σ) = (l_L / 2) * ‖σ‖²` for the AC power load sliding mode. -/
noncomputable def loadLyapunov (lL : ℝ) (σ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (lL / 2) * ‖σ‖ ^ 2

/-- Definitional unfolding of `loadLyapunov`. -/
theorem loadLyapunov_def (lL : ℝ) (σ : EuclideanSpace ℝ (Fin 2)) :
    loadLyapunov lL σ = (lL / 2) * ‖σ‖ ^ 2 := rfl

/-- Algebraic evaluation of `loadLyapunov`. -/
@[simp, grind =]
theorem loadLyapunov_eq (lL : ℝ) (σ : EuclideanSpace ℝ (Fin 2)) :
    loadLyapunov lL σ = (lL / 2) * ‖σ‖ ^ 2 := rfl

/-- Nonnegativity of `loadLyapunov` when `0 ≤ lL`. -/
theorem loadLyapunov_nonneg {lL : ℝ} (hlL : 0 ≤ lL) (σ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ loadLyapunov lL σ :=
  mul_nonneg (div_nonneg hlL zero_le_two) (sq_nonneg _)

/-- Positive definiteness of `loadLyapunov` when `0 < lL`. -/
theorem loadLyapunov_eq_zero_iff {lL : ℝ} (hlL : 0 < lL) {σ : EuclideanSpace ℝ (Fin 2)} :
    loadLyapunov lL σ = 0 ↔ σ = 0 := by
  rw [loadLyapunov_def, mul_eq_zero, or_iff_right (div_pos hlL zero_lt_two).ne', sq_eq_zero_iff,
    norm_eq_zero]

/-- Finite-time sliding-mode reaching time
`t_r = -(lL / k) * Real.log (((ρ - Lbar) / k) / (‖σ₀‖ + (ρ - Lbar) / k))`. -/
noncomputable def loadReachingTime (lL k ρ Lbar : ℝ)
    (σ₀ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(lL / k) * Real.log (((ρ - Lbar) / k) / (‖σ₀‖ + (ρ - Lbar) / k))

/-- Definitional unfolding of `loadReachingTime`. -/
theorem loadReachingTime_def (lL k ρ Lbar : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 2)) :
    loadReachingTime lL k ρ Lbar σ₀ =
      -(lL / k) * Real.log (((ρ - Lbar) / k) / (‖σ₀‖ + (ρ - Lbar) / k)) := rfl

/-- Equivalence of `loadReachingTime` with `finiteTimeReachingTime` at `m = k / lL`,
`c = (ρ - Lbar) / lL`, and `r₀ = ‖σ₀‖` whenever `lL ≠ 0`. -/
theorem loadReachingTime_eq_finiteTimeReachingTime {lL : ℝ} (hlL : lL ≠ 0)
    (k ρ Lbar : ℝ) (σ₀ : EuclideanSpace ℝ (Fin 2)) :
    loadReachingTime lL k ρ Lbar σ₀ =
      finiteTimeReachingTime (k / lL) ((ρ - Lbar) / lL) ‖σ₀‖ := by
  rw [loadReachingTime_def, finiteTimeReachingTime_def]
  have hcm : ((ρ - Lbar) / lL) / (k / lL) = (ρ - Lbar) / k := by
    field_simp [hlL]
  have hm : -(1 / (k / lL)) = -(lL / k) := by
    field_simp [hlL]
  rw [hcm, hm]

/-- At the origin `σ₀ = 0` (`0 < k`, `Lbar < ρ`), the logarithmic argument in `loadReachingTime`
equals `1`. -/
theorem loadReachingTime_log_arg_zero {k ρ Lbar : ℝ} (hk : 0 < k) (hLbar_lt : Lbar < ρ) :
    ((ρ - Lbar) / k) / (‖(0 : EuclideanSpace ℝ (Fin 2))‖ + (ρ - Lbar) / k) = 1 := by
  have hpos : 0 < (ρ - Lbar) / k := div_pos (sub_pos.mpr hLbar_lt) hk
  rw [norm_zero, zero_add, div_self hpos.ne']

/-- At the origin `σ₀ = 0` (`0 < k`, `Lbar < ρ`), the reaching time vanishes:
`loadReachingTime lL k ρ Lbar 0 = 0`. -/
theorem loadReachingTime_zero (lL : ℝ) {k ρ Lbar : ℝ} (hk : 0 < k) (hLbar_lt : Lbar < ρ) :
    loadReachingTime lL k ρ Lbar 0 = 0 := by
  rw [loadReachingTime_def, loadReachingTime_log_arg_zero hk hLbar_lt, Real.log_one, mul_zero]

/-- Under `0 < k`, `Lbar < ρ`, and `σ₀ ≠ 0`, the logarithmic argument in `loadReachingTime` lies
strictly inside `(0, 1)`. -/
theorem loadReachingTime_log_arg_mem_Ioo {k ρ Lbar : ℝ} (hk : 0 < k) (hLbar_lt : Lbar < ρ)
    {σ₀ : EuclideanSpace ℝ (Fin 2)} (hσ₀ : σ₀ ≠ 0) :
    ((ρ - Lbar) / k) / (‖σ₀‖ + (ρ - Lbar) / k) ∈ Set.Ioo (0 : ℝ) 1 :=
  finiteTimeReaching_ratio_mem_Ioo hk (sub_pos.mpr hLbar_lt) (norm_pos_iff.mpr hσ₀)

/-- Nonnegativity of `loadReachingTime` for `0 < lL`, `0 < k`, and `Lbar < ρ`. -/
theorem loadReachingTime_nonneg {lL k ρ Lbar : ℝ} (hlL : 0 < lL) (hk : 0 < k)
    (hLbar_lt : Lbar < ρ) (σ₀ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ loadReachingTime lL k ρ Lbar σ₀ := by
  rw [loadReachingTime_eq_finiteTimeReachingTime hlL.ne']
  exact finiteTimeReachingTime_nonneg (div_pos hk hlL) (div_pos (sub_pos.mpr hLbar_lt) hlL)
    (norm_nonneg σ₀)

/-- Strict positivity of `loadReachingTime` whenever `0 < lL`, `0 < k`, `Lbar < ρ`, and
`σ₀ ≠ 0`. -/
theorem loadReachingTime_pos {lL k ρ Lbar : ℝ} (hlL : 0 < lL) (hk : 0 < k)
    (hLbar_lt : Lbar < ρ) {σ₀ : EuclideanSpace ℝ (Fin 2)} (hσ₀ : σ₀ ≠ 0) :
    0 < loadReachingTime lL k ρ Lbar σ₀ := by
  rw [loadReachingTime_def]
  obtain ⟨h0, h1⟩ := loadReachingTime_log_arg_mem_Ioo hk hLbar_lt hσ₀
  have hlog_neg : Real.log (((ρ - Lbar) / k) / (‖σ₀‖ + (ρ - Lbar) / k)) < 0 :=
    Real.log_neg h0 h1
  have hcoeff_neg : -(lL / k) < 0 := neg_lt_zero.mpr (div_pos hlL hk)
  exact mul_pos_of_neg_of_neg hcoeff_neg hlog_neg

private theorem ae_restrict_Ici_of_ae_restrict_Icc_nat {P : ℝ → Prop}
    (h : ∀ N : ℕ, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) (N : ℝ)), P t) :
    ∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), P t := by
  rw [ae_iff]
  let S : Set ℝ := {t | ¬P t}
  have hIci_eq : Set.Ici (0 : ℝ) = ⋃ N : ℕ, Set.Icc (0 : ℝ) (N : ℝ) := by
    ext t
    simp only [Set.mem_Ici, Set.mem_iUnion, Set.mem_Icc]
    constructor
    · intro ht
      obtain ⟨N, hN⟩ := exists_nat_ge t
      exact ⟨N, ht, hN⟩
    · rintro ⟨N, ht, _⟩
      exact ht
  have hnull_each : ∀ N : ℕ, volume (S ∩ Set.Icc (0 : ℝ) (N : ℝ)) = 0 := fun N ↦ by
    have hN := h N
    rw [ae_iff, Measure.restrict_apply' measurableSet_Icc] at hN
    exact hN
  rw [Measure.restrict_apply' measurableSet_Ici, hIci_eq, Set.inter_iUnion]
  exact measure_iUnion_null hnull_each

/-- Almost-everywhere differential dissipation inequality for `t ↦ ‖σ t‖ ^ 2` on `[0, T]` along
any global Filippov solution of `loadSlidingField lL k ρ fL`. -/
theorem norm_sq_ae_deriv_le_Icc {lL k ρ Lbar : ℝ} (hlL : 0 < lL) (hLbar_le : Lbar ≤ ρ)
    {fL : ℝ → EuclideanSpace ℝ (Fin 2)} (hfL : ∀ t ≥ 0, ‖fL t‖ ≤ Lbar)
    {σ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hσ : ODE.IsNonautDiffInclusionSolFrom (loadSlidingField lL k ρ fL) 0 σ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      (1 / 2) * deriv (fun s ↦ ‖σ s‖ ^ 2) t ≤
        -(k / lL) * ‖σ t‖ ^ 2 - ((ρ - Lbar) / lL) * Real.sqrt (‖σ t‖ ^ 2) := by
  have hLbar_nn : 0 ≤ Lbar := (norm_nonneg (fL 0)).trans (hfL 0 le_rfl)
  have hρ_nn : 0 ≤ ρ := hLbar_nn.trans hLbar_le
  have hρ_div_nn : 0 ≤ ρ / lL := div_nonneg hρ_nn hlL.le
  have hinv_nn : 0 ≤ 1 / lL := div_nonneg zero_le_one hlL.le
  have hσ_ac : ODE.IsAbsolutelyContinuousOn σ 0 T := hσ.isAbsolutelyContinuousOn hT
  filter_upwards [ae_restrict_mem measurableSet_Icc, hσ.ae_hasDerivAt_mem hT,
    ODE.ae_deriv_norm_sq hT hσ_ac] with t ht ⟨_, hmem⟩ hderiv_sq
  obtain ⟨η, hη, hEq⟩ := (mem_loadSlidingField_iff).mp hmem
  have hinner_id : (1 / 2 : ℝ) * deriv (fun s ↦ ‖σ s‖ ^ 2) t = ⟪σ t, deriv σ t⟫_ℝ := by
    rw [hderiv_sq]
    ring
  have hinner_expand :
      ⟪σ t, deriv σ t⟫_ℝ =
        -(k / lL) * ‖σ t‖ ^ 2 + (1 / lL) * ⟪σ t, fL t⟫_ℝ - (ρ / lL) * ⟪σ t, η⟫_ℝ := by
    rw [hEq, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hfL_bound : ⟪σ t, fL t⟫_ℝ ≤ ‖σ t‖ * Lbar :=
    (real_inner_le_norm (σ t) (fL t)).trans
      (mul_le_mul_of_nonneg_left (hfL t ht.1) (norm_nonneg (σ t)))
  have hterm_fL : (1 / lL) * ⟪σ t, fL t⟫_ℝ ≤ (Lbar / lL) * ‖σ t‖ := by
    have hmul := mul_le_mul_of_nonneg_left hfL_bound hinv_nn
    rw [show (1 / lL) * (‖σ t‖ * Lbar) = (Lbar / lL) * ‖σ t‖ by ring] at hmul
    exact hmul
  have hη_inner : ‖σ t‖ ≤ ⟪σ t, η⟫_ℝ := by
    have hsum : ⟪σ t, η⟫_ℝ = ∑ i : Fin 2, |(σ t) i| :=
      ODE.inner_of_mem_euclideanSetValuedSgn hη
    have hnorm := norm_le_sum_abs (σ t)
    exact hnorm.trans_eq hsum.symm
  have hterm_sgn : -((ρ / lL) * ⟪σ t, η⟫_ℝ) ≤ -((ρ / lL) * ‖σ t‖) :=
    neg_le_neg (mul_le_mul_of_nonneg_left hη_inner hρ_div_nn)
  have hsqrt_eq : Real.sqrt (‖σ t‖ ^ 2) = ‖σ t‖ := Real.sqrt_sq (norm_nonneg (σ t))
  rw [hinner_id, hinner_expand, hsqrt_eq]
  have hcombine :
      -(k / lL) * ‖σ t‖ ^ 2 + (1 / lL) * ⟪σ t, fL t⟫_ℝ - (ρ / lL) * ⟪σ t, η⟫_ℝ ≤
        -(k / lL) * ‖σ t‖ ^ 2 + (Lbar / lL) * ‖σ t‖ - (ρ / lL) * ‖σ t‖ := by
    linarith [hterm_fL, hterm_sgn]
  have halg :
      -(k / lL) * ‖σ t‖ ^ 2 + (Lbar / lL) * ‖σ t‖ - (ρ / lL) * ‖σ t‖ =
        -(k / lL) * ‖σ t‖ ^ 2 - ((ρ - Lbar) / lL) * ‖σ t‖ := by
    ring
  exact hcombine.trans_eq halg

/-- Half-line `[0, ∞)` almost-everywhere differential dissipation inequality for `t ↦ ‖σ t‖ ^ 2`
along any global Filippov solution of `loadSlidingField lL k ρ fL`. -/
theorem norm_sq_ae_deriv_le {lL k ρ Lbar : ℝ} (hlL : 0 < lL) (hLbar_le : Lbar ≤ ρ)
    {fL : ℝ → EuclideanSpace ℝ (Fin 2)} (hfL : ∀ t ≥ 0, ‖fL t‖ ≤ Lbar)
    {σ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hσ : ODE.IsNonautDiffInclusionSolFrom (loadSlidingField lL k ρ fL) 0 σ) :
    ∀ᵐ t ∂volume.restrict (Set.Ici 0),
      (1 / 2) * deriv (fun s ↦ ‖σ s‖ ^ 2) t ≤
        -(k / lL) * ‖σ t‖ ^ 2 - ((ρ - Lbar) / lL) * Real.sqrt (‖σ t‖ ^ 2) :=
  ae_restrict_Ici_of_ae_restrict_Icc_nat fun N ↦
    norm_sq_ae_deriv_le_Icc hlL hLbar_le hfL hσ (Nat.cast_nonneg N)

/-- Almost-everywhere differential dissipation inequality for `t ↦ loadLyapunov lL (σ t)` on
`[0, ∞)` along any global Filippov solution of `loadSlidingField lL k ρ fL`. -/
theorem loadLyapunov_ae_deriv_le {lL k ρ Lbar : ℝ} (hlL : 0 < lL) (hLbar_le : Lbar ≤ ρ)
    {fL : ℝ → EuclideanSpace ℝ (Fin 2)} (hfL : ∀ t ≥ 0, ‖fL t‖ ≤ Lbar)
    {σ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hσ : ODE.IsNonautDiffInclusionSolFrom (loadSlidingField lL k ρ fL) 0 σ) :
    ∀ᵐ t ∂volume.restrict (Set.Ici 0),
      deriv (fun s ↦ loadLyapunov lL (σ s)) t ≤
        -(ρ - Lbar) * Real.sqrt (2 * loadLyapunov lL (σ t) / lL) -
          (2 * k / lL) * loadLyapunov lL (σ t) := by
  have hae_hd : ∀ᵐ t ∂volume.restrict (Set.Ici 0),
      HasDerivAt (fun s ↦ ‖σ s‖ ^ 2) (deriv (fun s ↦ ‖σ s‖ ^ 2) t) t :=
    ae_restrict_Ici_of_ae_restrict_Icc_nat fun N ↦ by
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      filter_upwards [ODE.ae_hasDerivAt_norm_sq hN (hσ.isAbsolutelyContinuousOn hN)] with
        t hdt
      rwa [hdt.deriv]
  filter_upwards [norm_sq_ae_deriv_le hlL hLbar_le hfL hσ, hae_hd] with t hineq hdt
  have hdV : HasDerivAt (fun s ↦ loadLyapunov lL (σ s))
      ((lL / 2) * deriv (fun s ↦ ‖σ s‖ ^ 2) t) t := by
    simpa only [loadLyapunov_def] using hdt.const_mul (lL / 2)
  have hmul : lL * ((1 / 2 : ℝ) * deriv (fun s ↦ ‖σ s‖ ^ 2) t) ≤
      lL * (-(k / lL) * ‖σ t‖ ^ 2 - ((ρ - Lbar) / lL) * Real.sqrt (‖σ t‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left hineq hlL.le
  have hlhs : deriv (fun s ↦ loadLyapunov lL (σ s)) t =
      lL * ((1 / 2 : ℝ) * deriv (fun s ↦ ‖σ s‖ ^ 2) t) := by
    rw [hdV.deriv]
    ring
  have h2V : 2 * loadLyapunov lL (σ t) / lL = ‖σ t‖ ^ 2 := by
    rw [loadLyapunov_def]
    field_simp [hlL.ne']
  have hrhs : lL * (-(k / lL) * ‖σ t‖ ^ 2 - ((ρ - Lbar) / lL) * Real.sqrt (‖σ t‖ ^ 2)) =
      -(ρ - Lbar) * Real.sqrt (2 * loadLyapunov lL (σ t) / lL) -
        (2 * k / lL) * loadLyapunov lL (σ t) := by
    rw [h2V, loadLyapunov_def]
    field_simp [hlL.ne']
    ring
  linarith [hlhs, hrhs]

/-- Lyapunov monotonicity (`AntitoneOn`) of `t ↦ ‖σ t‖` on `[0, ∞)` along any global Filippov
solution of `loadSlidingField lL k ρ fL` when `0 < lL`, `0 ≤ k`, and `Lbar ≤ ρ`. -/
theorem norm_antitoneOn_of_loadSlidingSol {lL k ρ Lbar : ℝ} (hlL : 0 < lL) (hk : 0 ≤ k)
    (hLbar_le : Lbar ≤ ρ) {fL : ℝ → EuclideanSpace ℝ (Fin 2)} (hfL : ∀ t ≥ 0, ‖fL t‖ ≤ Lbar)
    {σ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hσ : ODE.IsNonautDiffInclusionSolFrom (loadSlidingField lL k ρ fL) 0 σ) :
    AntitoneOn (fun t ↦ ‖σ t‖) (Set.Ici 0) := by
  intro s hs t ht hst
  have hs0 : 0 ≤ s := Set.mem_Ici.mp hs
  have ht0 : 0 ≤ t := Set.mem_Ici.mp ht
  have hsub : Set.Icc s t ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_left hs0
  have hσ_ac : ODE.IsAbsolutelyContinuousOn (fun u ↦ ‖σ u‖ ^ 2) s t :=
    (ODE.isAbsolutelyContinuousOn_norm_sq ht0 (hσ.isAbsolutelyContinuousOn ht0)).mono
      hs0 hst le_rfl
  have hderiv_nonpos : ∀ᵐ u ∂volume.restrict (Set.Icc s t),
      deriv (fun r ↦ ‖σ r‖ ^ 2) u ≤ 0 := by
    have hae := ae_restrict_of_ae_restrict_of_subset hsub
      (norm_sq_ae_deriv_le_Icc hlL hLbar_le hfL hσ ht0)
    filter_upwards [hae] with u hu
    have hm : 0 ≤ k / lL := div_nonneg hk hlL.le
    have hc : 0 ≤ (ρ - Lbar) / lL := div_nonneg (sub_nonneg.mpr hLbar_le) hlL.le
    nlinarith [sq_nonneg ‖σ u‖, Real.sqrt_nonneg (‖σ u‖ ^ 2)]
  have hsq_le : ‖σ t‖ ^ 2 ≤ ‖σ s‖ ^ 2 :=
    ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hst hσ_ac hderiv_nonpos
  exact le_of_sq_le_sq hsq_le (norm_nonneg (σ s))

/-- Lyapunov monotonicity (`AntitoneOn`) of `t ↦ loadLyapunov lL (σ t)` on `[0, ∞)`. -/
theorem loadLyapunov_antitoneOn_of_loadSlidingSol {lL k ρ Lbar : ℝ} (hlL : 0 < lL) (hk : 0 ≤ k)
    (hLbar_le : Lbar ≤ ρ) {fL : ℝ → EuclideanSpace ℝ (Fin 2)} (hfL : ∀ t ≥ 0, ‖fL t‖ ≤ Lbar)
    {σ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hσ : ODE.IsNonautDiffInclusionSolFrom (loadSlidingField lL k ρ fL) 0 σ) :
    AntitoneOn (fun t ↦ loadLyapunov lL (σ t)) (Set.Ici 0) := by
  intro s hs t ht hst
  have hnorm := norm_antitoneOn_of_loadSlidingSol hlL hk hLbar_le hfL hσ hs ht hst
  dsimp only
  rw [loadLyapunov_def, loadLyapunov_def]
  exact mul_le_mul_of_nonneg_left
    (sq_le_sq' (by linarith [norm_nonneg (σ t), norm_nonneg (σ s)]) hnorm)
    (div_nonneg hlL.le zero_le_two)

/-- Tight clamped exponential reaching envelope on `[0, ∞)` for `‖σ t‖`. -/
theorem norm_le_max_zero_exp_of_loadSlidingSol {lL k ρ Lbar : ℝ}
    (hlL : 0 < lL) (hk : 0 < k) (hLbar_le : Lbar ≤ ρ)
    {fL : ℝ → EuclideanSpace ℝ (Fin 2)} (hfL : ∀ t ≥ 0, ‖fL t‖ ≤ Lbar)
    {σ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hσ : ODE.IsNonautDiffInclusionSolFrom (loadSlidingField lL k ρ fL) 0 σ) :
    ∀ t ≥ 0,
      ‖σ t‖ ≤ max 0
        (Real.exp (-(k / lL) * t) * (‖σ 0‖ + (ρ - Lbar) / k) - (ρ - Lbar) / k) := by
  have hm : 0 < k / lL := div_pos hk hlL
  have hc : 0 ≤ (ρ - Lbar) / lL := div_nonneg (sub_nonneg.mpr hLbar_le) hlL.le
  have hV_ac : ∀ T ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn (fun t ↦ ‖σ t‖ ^ 2) 0 T :=
    fun T hT ↦ ODE.isAbsolutelyContinuousOn_norm_sq hT (hσ.isAbsolutelyContinuousOn hT)
  have hbound := sqrt_le_max_zero_exp_sub_div_of_local_ac_deriv_le hm hc
    (fun t _ ↦ sq_nonneg ‖σ t‖) hV_ac (norm_sq_ae_deriv_le hlL hLbar_le hfL hσ)
  intro t ht
  have hcm : ((ρ - Lbar) / lL) / (k / lL) = (ρ - Lbar) / k := by
    field_simp [hlL.ne']
  simpa only [Real.sqrt_sq (norm_nonneg _), hcm] using hbound t ht

/-- Global exponential decay bound `‖σ t‖ ≤ Real.exp (-(k / lL) * t) * ‖σ 0‖` for all `t ≥ 0`.
-/
theorem norm_le_exp_mul_norm_zero_of_loadSlidingSol {lL k ρ Lbar : ℝ}
    (hlL : 0 < lL) (hk : 0 < k) (hLbar_le : Lbar ≤ ρ)
    {fL : ℝ → EuclideanSpace ℝ (Fin 2)} (hfL : ∀ t ≥ 0, ‖fL t‖ ≤ Lbar)
    {σ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hσ : ODE.IsNonautDiffInclusionSolFrom (loadSlidingField lL k ρ fL) 0 σ) :
    ∀ t ≥ 0, ‖σ t‖ ≤ Real.exp (-(k / lL) * t) * ‖σ 0‖ := by
  intro t ht
  have henv := norm_le_max_zero_exp_of_loadSlidingSol hlL hk hLbar_le hfL hσ t ht
  have hexp_le1 : Real.exp (-(k / lL) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hk.le hlL.le)) ht
  have hgap_nn : 0 ≤ (ρ - Lbar) / k := div_nonneg (sub_nonneg.mpr hLbar_le) hk.le
  have hrhs_nn : 0 ≤ Real.exp (-(k / lL) * t) * ‖σ 0‖ :=
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hdiff_le :
      Real.exp (-(k / lL) * t) * (‖σ 0‖ + (ρ - Lbar) / k) - (ρ - Lbar) / k ≤
        Real.exp (-(k / lL) * t) * ‖σ 0‖ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hexp_le1) hgap_nn]
  exact henv.trans (max_le hrhs_nn hdiff_le)

/-- Exponential decay bound
`loadLyapunov lL (σ t) ≤ Real.exp (-(2 * k / lL) * t) * loadLyapunov lL (σ 0)` for all `t ≥ 0`. -/
theorem loadLyapunov_le_exp_of_loadSlidingSol {lL k ρ Lbar : ℝ}
    (hlL : 0 < lL) (hk : 0 < k) (hLbar_le : Lbar ≤ ρ)
    {fL : ℝ → EuclideanSpace ℝ (Fin 2)} (hfL : ∀ t ≥ 0, ‖fL t‖ ≤ Lbar)
    {σ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hσ : ODE.IsNonautDiffInclusionSolFrom (loadSlidingField lL k ρ fL) 0 σ) :
    ∀ t ≥ 0,
      loadLyapunov lL (σ t) ≤ Real.exp (-(2 * k / lL) * t) * loadLyapunov lL (σ 0) := by
  intro t ht
  have hnorm := norm_le_exp_mul_norm_zero_of_loadSlidingSol hlL hk hLbar_le hfL hσ t ht
  have hsq : ‖σ t‖ ^ 2 ≤ (Real.exp (-(k / lL) * t) * ‖σ 0‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (σ t), Real.exp_nonneg (-(k / lL) * t), norm_nonneg (σ 0)])
      hnorm
  have hexp_sq : (Real.exp (-(k / lL) * t)) ^ 2 = Real.exp (-(2 * k / lL) * t) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hsq' : ‖σ t‖ ^ 2 ≤ Real.exp (-(2 * k / lL) * t) * ‖σ 0‖ ^ 2 := by
    calc ‖σ t‖ ^ 2 ≤ (Real.exp (-(k / lL) * t) * ‖σ 0‖) ^ 2 := hsq
      _ = (Real.exp (-(k / lL) * t)) ^ 2 * ‖σ 0‖ ^ 2 := by ring
      _ = Real.exp (-(2 * k / lL) * t) * ‖σ 0‖ ^ 2 := by rw [hexp_sq]
  rw [loadLyapunov_def, loadLyapunov_def]
  have hmul := mul_le_mul_of_nonneg_left hsq' (div_nonneg hlL.le zero_le_two)
  linarith [hmul]

/-- Global asymptotic convergence `Tendsto σ atTop (𝓝 0)` along any Filippov solution of
`loadSlidingField lL k ρ fL` when `0 < lL`, `0 < k`, `Lbar ≤ ρ`, and `‖fL t‖ ≤ Lbar`. -/
theorem tendsto_zero_of_loadSlidingSol {lL k ρ Lbar : ℝ}
    (hlL : 0 < lL) (hk : 0 < k) (hLbar_le : Lbar ≤ ρ)
    {fL : ℝ → EuclideanSpace ℝ (Fin 2)} (hfL : ∀ t ≥ 0, ‖fL t‖ ≤ Lbar)
    {σ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hσ : ODE.IsNonautDiffInclusionSolFrom (loadSlidingField lL k ρ fL) 0 σ) :
    Tendsto σ atTop (𝓝 0) := by
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(k / lL) * t) * ‖σ 0‖) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ (k / lL) * t) atTop atTop :=
      Tendsto.const_mul_atTop (div_pos hk hlL) tendsto_id
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(k / lL) * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
    simpa only [zero_mul] using hexp0.mul_const ‖σ 0‖
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact norm_le_exp_mul_norm_zero_of_loadSlidingSol hlL hk hLbar_le hfL hσ t ht

/-- Finite-time reaching and forward invariance at the origin: for `0 < lL`, `0 < k`, and
`Lbar < ρ`, any Filippov solution `σ` vanishes identically for all
`t ≥ loadReachingTime lL k ρ Lbar (σ 0)`. -/
theorem eq_zero_of_loadSlidingSol_of_ge_reachingTime {lL k ρ Lbar : ℝ}
    (hlL : 0 < lL) (hk : 0 < k) (hLbar_lt : Lbar < ρ)
    {fL : ℝ → EuclideanSpace ℝ (Fin 2)} (hfL : ∀ t ≥ 0, ‖fL t‖ ≤ Lbar)
    {σ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hσ : ODE.IsNonautDiffInclusionSolFrom (loadSlidingField lL k ρ fL) 0 σ) :
    ∀ t ≥ loadReachingTime lL k ρ Lbar (σ 0), σ t = 0 := by
  have hm : 0 < k / lL := div_pos hk hlL
  have hc : 0 < (ρ - Lbar) / lL := div_pos (sub_pos.mpr hLbar_lt) hlL
  have hV_ac : ∀ T ≥ (0 : ℝ), ODE.IsAbsolutelyContinuousOn (fun t ↦ ‖σ t‖ ^ 2) 0 T :=
    fun T hT ↦ ODE.isAbsolutelyContinuousOn_norm_sq hT (hσ.isAbsolutelyContinuousOn hT)
  have hzero := eq_zero_of_finiteTimeReaching hm hc (fun t _ ↦ sq_nonneg ‖σ t‖) hV_ac
    (norm_sq_ae_deriv_le hlL hLbar_lt.le hfL hσ)
  intro t ht
  rw [loadReachingTime_eq_finiteTimeReachingTime hlL.ne',
    ← Real.sqrt_sq (norm_nonneg (σ 0))] at ht
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero t ht))

/-- Global asymptotic stability, exponential decay, and finite-time reaching of the sliding
manifold origin for any Filippov solution of the AC power load sliding mode differential
inclusion. -/
theorem load_sliding_mode_stability {lL k ρ Lbar : ℝ}
    (hlL : 0 < lL) (hk : 0 < k) (hLbar_lt : Lbar < ρ)
    {fL : ℝ → EuclideanSpace ℝ (Fin 2)} (hfL : ∀ t ≥ 0, ‖fL t‖ ≤ Lbar)
    {σ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hσ : ODE.IsNonautDiffInclusionSolFrom (loadSlidingField lL k ρ fL) 0 σ) :
    AntitoneOn (fun t ↦ ‖σ t‖) (Set.Ici 0) ∧
      (∀ t ≥ 0, ‖σ t‖ ≤ Real.exp (-(k / lL) * t) * ‖σ 0‖) ∧
      Tendsto σ atTop (𝓝 0) ∧
      (∀ t ≥ loadReachingTime lL k ρ Lbar (σ 0), σ t = 0) :=
  ⟨norm_antitoneOn_of_loadSlidingSol hlL hk.le hLbar_lt.le hfL hσ,
    norm_le_exp_mul_norm_zero_of_loadSlidingSol hlL hk hLbar_lt.le hfL hσ,
    tendsto_zero_of_loadSlidingSol hlL hk hLbar_lt.le hfL hσ,
    eq_zero_of_loadSlidingSol_of_ge_reachingTime hlL hk hLbar_lt hfL hσ⟩

/-- Combined Filippov existence and finite-time stability guarantee for globally bounded
`AEStronglyMeasurable` disturbances `‖fL t‖ ≤ Lbar` with `0 < lL`, `0 < k`, and `Lbar < ρ`. -/
theorem exists_loadSlidingSolFrom_of_bound {lL k ρ Lbar : ℝ}
    (hlL : 0 < lL) (hk : 0 < k) (hLbar_lt : Lbar < ρ)
    {fL : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hfL_meas : ∀ T > (0 : ℝ), AEStronglyMeasurable fL (volume.restrict (Set.Icc 0 T)))
    (hfL_bdd : ∀ t ≥ 0, ‖fL t‖ ≤ Lbar)
    (σ₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃ σ : ℝ → EuclideanSpace ℝ (Fin 2), σ 0 = σ₀ ∧
      ODE.IsNonautDiffInclusionSolFrom (loadSlidingField lL k ρ fL) 0 σ ∧
      AntitoneOn (fun t ↦ ‖σ t‖) (Set.Ici 0) ∧
      (∀ t ≥ 0, ‖σ t‖ ≤ Real.exp (-(k / lL) * t) * ‖σ 0‖) ∧
      Tendsto σ atTop (𝓝 0) ∧
      (∀ t ≥ loadReachingTime lL k ρ Lbar σ₀, σ t = 0) := by
  have hLbar_nn : 0 ≤ Lbar := (norm_nonneg (fL 0)).trans (hfL_bdd 0 le_rfl)
  have hfL_loc : ∀ T > (0 : ℝ),
      ∃ Mf ≥ (0 : ℝ), ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖fL t‖ ≤ Mf := fun T _ ↦
    ⟨Lbar, hLbar_nn, (ae_restrict_iff' measurableSet_Icc).mpr
      (Eventually.of_forall fun t ht ↦ hfL_bdd t ht.1)⟩
  obtain ⟨σ, hσ0, hσ_sol, _⟩ := exists_loadSlidingSolFrom hlL hfL_meas hfL_loc σ₀
  obtain ⟨hanti, hexp, htend, hreach⟩ :=
    load_sliding_mode_stability hlL hk hLbar_lt hfL_bdd hσ_sol
  refine ⟨σ, hσ0, hσ_sol, hanti, hexp, htend, ?_⟩
  simpa only [hσ0] using hreach

end StabilityAndReaching

/-! ### 5. Tight $\ell^1 / \ell^2$ Dissipation Slack and Benchmark Witnesses -/

section Witnesses

/-- For every `η ∈ ODE.euclideanSetValuedSgn z`, the Euclidean inner product satisfies
`‖z‖ ≤ ⟪z, η⟫_ℝ`. -/
theorem norm_le_inner_of_mem_euclideanSetValuedSgn {z η : EuclideanSpace ℝ (Fin 2)}
    (hη : η ∈ ODE.euclideanSetValuedSgn z) :
    ‖z‖ ≤ ⟪z, η⟫_ℝ := by
  have hsum : ⟪z, η⟫_ℝ = ∑ i : Fin 2, |z i| :=
    ODE.inner_of_mem_euclideanSetValuedSgn hη
  exact (norm_le_sum_abs z).trans_eq hsum.symm

/-- Whenever both dq components of `z` are nonzero, the coordinatewise Filippov signum pairing
yields strict inequality `‖z‖ < ⟪z, η⟫_ℝ`. -/
theorem norm_lt_inner_of_mem_euclideanSetValuedSgn {z η : EuclideanSpace ℝ (Fin 2)}
    (hz0 : z.ofLp 0 ≠ 0) (hz1 : z.ofLp 1 ≠ 0) (hη : η ∈ ODE.euclideanSetValuedSgn z) :
    ‖z‖ < ⟪z, η⟫_ℝ := by
  have hsum : ⟪z, η⟫_ℝ = |z.ofLp 0| + |z.ofLp 1| := by
    rw [ODE.inner_of_mem_euclideanSetValuedSgn hη, Fin.sum_univ_two]
  have hprod_pos : 0 < 2 * |z.ofLp 0| * |z.ofLp 1| :=
    mul_pos (mul_pos zero_lt_two (abs_pos.mpr hz0)) (abs_pos.mpr hz1)
  have hnorm_sq : ‖z‖ ^ 2 = |z.ofLp 0| ^ 2 + |z.ofLp 1| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsq_lt : ‖z‖ ^ 2 < ⟪z, η⟫_ℝ ^ 2 := by
    rw [hsum, hnorm_sq]
    linarith [hprod_pos, show (|z.ofLp 0| + |z.ofLp 1|) ^ 2 =
      |z.ofLp 0| ^ 2 + |z.ofLp 1| ^ 2 + 2 * |z.ofLp 0| * |z.ofLp 1| by ring]
  have hinner_nn : 0 ≤ ⟪z, η⟫_ℝ := by
    rw [hsum]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  exact lt_of_pow_lt_pow_left₀ 2 hinner_nn hsq_lt

/-- Strict $\ell^1 / \ell^2$ pairing slack witness at `σ₀ = ![1, 1]`: `‖σ₀‖ = √2 < 2 = ⟪σ₀, η⟫_ℝ`
for every `η ∈ ODE.euclideanSetValuedSgn σ₀`. -/
theorem load_dissipation_strict_slack_witness :
    let σ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    ∀ η ∈ ODE.euclideanSetValuedSgn σ₀,
      ‖σ₀‖ = Real.sqrt 2 ∧ ⟪σ₀, η⟫_ℝ = 2 ∧ ‖σ₀‖ < ⟪σ₀, η⟫_ℝ := by
  intro σ₀ η hη
  have hnorm_sq : ‖σ₀‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [σ₀]
  have hnorm : ‖σ₀‖ = Real.sqrt 2 := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg σ₀)]
  have hinner : ⟪σ₀, η⟫_ℝ = 2 := by
    rw [ODE.inner_of_mem_euclideanSetValuedSgn hη, Fin.sum_univ_two]
    norm_num [σ₀]
  have hz0 : σ₀.ofLp 0 ≠ 0 := by norm_num [σ₀]
  have hz1 : σ₀.ofLp 1 ≠ 0 := by norm_num [σ₀]
  exact ⟨hnorm, hinner, norm_lt_inner_of_mem_euclideanSetValuedSgn hz0 hz1 hη⟩

/-- Non-vacuity witness instantiating the modified IEEE 9-bus load parameters (`rL = 0.3`,
`lL = 0.03`), reference current `[6, 0]`, nonzero initial sliding state, logarithmic ratio
containment in `(0, 1)`, positive reaching time, and a global Filippov solution reaching the
origin in finite time. -/
theorem load_benchmark_witness :
    let p : LoadParams := ⟨0.3, 0.03⟩
    let iLr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![6, 0]
    let iL₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7, 1]
    let σ₀ : EuclideanSpace ℝ (Fin 2) := loadSlidingManifold iL₀ iLr
    let fL : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![0.6, 0.8]
    IsPosLoadParams p ∧
      ((2 - 1 : ℝ) / 1) / (‖σ₀‖ + (2 - 1 : ℝ) / 1) ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < loadReachingTime p.lL 1 2 1 σ₀ ∧
      ∃ σ : ℝ → EuclideanSpace ℝ (Fin 2), σ 0 = σ₀ ∧
        ODE.IsNonautDiffInclusionSolFrom (loadSlidingField p.lL 1 2 fL) 0 σ ∧
        (∀ t ≥ loadReachingTime p.lL 1 2 1 σ₀, σ t = 0) := by
  intro p iLr iL₀ σ₀ fL
  have hp : IsPosLoadParams p := by
    rw [isPosLoadParams_iff]
    norm_num [p]
  have hσ₀_ne : σ₀ ≠ 0 := by
    intro h0
    have h0' := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h0
    norm_num [σ₀, loadSlidingManifold_def, iL₀, iLr] at h0'
  have hratio : ((2 - 1 : ℝ) / 1) / (‖σ₀‖ + (2 - 1 : ℝ) / 1) ∈ Set.Ioo (0 : ℝ) 1 :=
    loadReachingTime_log_arg_mem_Ioo zero_lt_one (by norm_num) hσ₀_ne
  have htr_pos : 0 < loadReachingTime p.lL 1 2 1 σ₀ :=
    loadReachingTime_pos hp.lL_pos zero_lt_one (by norm_num) hσ₀_ne
  have hfL_meas : ∀ T > (0 : ℝ), AEStronglyMeasurable fL (volume.restrict (Set.Icc 0 T)) :=
    fun _ _ ↦ aestronglyMeasurable_const
  have hfL_bdd : ∀ t ≥ (0 : ℝ), ‖fL t‖ ≤ 1 := fun t _ ↦ by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num [fL]
  obtain ⟨σ, hσ0, hσ_sol, _, _, _, hreach⟩ :=
    exists_loadSlidingSolFrom_of_bound (Lbar := 1) (ρ := 2)
      hp.lL_pos zero_lt_one (by norm_num) hfL_meas hfL_bdd σ₀
  exact ⟨hp, hratio, htr_pos, σ, hσ0, hσ_sol, hreach⟩

end Witnesses

end Papers.arxiv_2507_01852
