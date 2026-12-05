module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.BrownianFunctionals
public import Papers.arxiv_2508_16485.PhiFunctions
import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.PathwiseFlow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise Linear Brownian Path and Shifted ODE Approximation of ULD

This module formalizes the piecewise linear Brownian path `pwLinearBrownian` (`def:W_path`), the
shifted Langevin ODE approximation (`eq:langevin_ode`), global existence and uniqueness on
`[t_n, t_{n+1}]` under `(A.2)`, and the exact variation-of-constants integral representation
(lines 331–332 of `arXiv:2508.16485v1`), together with the Fubini identity for the double
exponential integral (lines 340–341), all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.16485».pwLinearBrownianPiece`, `Papers.«arxiv-2508.16485».pwLinearBrownian`:
  piecewise linear path `𝒲` matching `W_n` and `H_n` (`def:W_path`).
* `Papers.«arxiv-2508.16485».SolvesShiftedLangevinODE`: classical ODE solution predicate on
  `[t₀, t₁]` for `eq:langevin_ode`.
* `Papers.«arxiv-2508.16485».shiftedODEUpdate`: post-step update `(X_{n+1}, V_{n+1})` of the
  shifted ODE scheme (`eq:langevin_ode`).
* `Papers.«arxiv-2508.16485».existsUnique_solvesShiftedLangevinODE_on`: global existence and
  uniqueness on `[t₀, t₁]` under `(A.2)`.
* `Papers.«arxiv-2508.16485».SolvesShiftedLangevinODE.variation_of_constants`: exact variation-of-
  constants integral identities for `(x̃_{t₁}, ṽ_{t₁})` (noting the stray extra `σ` factor in the
  compiled display at lines 327, 331–332 when `C_n = σ (W_n - 12 K_n)`).

## Source correspondence

* `def:W_path` and `eq:langevin_ode` (Section 2.4–2.5) in `arXiv:2508.16485v1`.

## Formalization notes

None (only routine display-typographical remark on lines 327, 331–332 where `C_n` already includes
`σ`; the ODE `eq:langevin_ode` itself has a single factor `σ (W_n - 12 K_n) / h_n` per unit time,
or `C_n / h_n` when parameterized on `[t_n, t_{n+1}]`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

/-! ### Piecewise Linear Brownian Path (`def:W_path`) -/

/-- Single-interval piece of the piecewise linear path `𝒲_t` on `[t₀, t₁]` (`def:W_path`), shifted
by `W(t₀)` on `(t₀, t₁)`: equals `W(t)` at endpoints `{t₀, t₁}` and
`W(t₀) + (H_n + 6 K_n) + ((t - t₀) / (t₁ - t₀)) • (W_n - 12 K_n)` on `(t₀, t₁)`. In
`def:W_path` the display writes `(H_n + 6 K_n) + (W_n - 12 K_n) (t - t_n) / h_n` for the
increment relative to `W_{t_n}`. -/
def pwLinearBrownianPiece {d : ℕ} (w : ℝ → EuclideanSpace ℝ (Fin d)) (t₀ t₁ t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  if t ∈ Ioo t₀ t₁ then
    w t₀ + (pathH w t₀ t₁ + (6 : ℝ) • pathK w t₀ t₁) +
      ((t - t₀) / (t₁ - t₀)) • (pathW w t₀ t₁ - (12 : ℝ) • pathK w t₀ t₁)
  else
    w t

/-- Increment form of `pwLinearBrownianPiece` relative to `w t₀` on `(t₀, t₁)`, matching the
literal display in `def:W_path`. -/
def pwLinearBrownianInc {d : ℕ} (w : ℝ → EuclideanSpace ℝ (Fin d)) (t₀ t₁ t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  if t ∈ Ioo t₀ t₁ then
    (pathH w t₀ t₁ + (6 : ℝ) • pathK w t₀ t₁) +
      ((t - t₀) / (t₁ - t₀)) • (pathW w t₀ t₁ - (12 : ℝ) • pathK w t₀ t₁)
  else
    w t - w t₀

/-- Global piecewise linear path `𝒲` (`def:W_path`) associated to a strictly increasing sequence
of times `t : ℕ → ℝ` with `t 0 = 0`: on `(t n, t (n + 1))` it evaluates the `n`-th linear piece,
and at grid points (or outside covered open intervals) it agrees with `W_t`. -/
def pwLinearBrownian {Ω : Type*} {d : ℕ} (W : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    (grid : ℕ → ℝ) (s : ℝ) (ω : Ω) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact if h : ∃ n : ℕ, s ∈ Ioo (grid n) (grid (n + 1)) then
    let n := Classical.choose h
    pwLinearBrownianPiece (fun r ↦ W r ω) (grid n) (grid (n + 1)) s
  else
    W s ω

@[simp]
theorem pwLinearBrownianPiece_left {d : ℕ} (w : ℝ → EuclideanSpace ℝ (Fin d)) (t₀ t₁ : ℝ) :
    pwLinearBrownianPiece w t₀ t₁ t₀ = w t₀ := by
  simp [pwLinearBrownianPiece]

@[simp]
theorem pwLinearBrownianPiece_right {d : ℕ} (w : ℝ → EuclideanSpace ℝ (Fin d)) (t₀ t₁ : ℝ) :
    pwLinearBrownianPiece w t₀ t₁ t₁ = w t₁ := by
  simp [pwLinearBrownianPiece]

/-- At grid points `grid k`, `pwLinearBrownian` agrees with `W (grid k)`. -/
theorem pwLinearBrownian_grid {Ω : Type*} {d : ℕ} (W : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    {grid : ℕ → ℝ} (hgrid : StrictMono grid) (k : ℕ) (ω : Ω) :
    pwLinearBrownian W grid (grid k) ω = W (grid k) ω := by
  classical
  have hnot : ¬ ∃ n : ℕ, grid k ∈ Ioo (grid n) (grid (n + 1)) := by
    rintro ⟨n, hn1, hn2⟩
    have hlt1 : n < k := hgrid.lt_iff_lt.mp hn1
    have hlt2 : k < n + 1 := hgrid.lt_iff_lt.mp hn2
    omega
  rw [pwLinearBrownian, dite_eq_right_of_eq_false (eq_false hnot)]

/-- On each open grid interval `(grid n, grid (n + 1))`, `pwLinearBrownian` evaluates the `n`-th
piecewise linear interpolation `pwLinearBrownianPiece`. -/
theorem pwLinearBrownian_mem_Ioo {Ω : Type*} {d : ℕ} (W : ℝ → Ω → EuclideanSpace ℝ (Fin d))
    {grid : ℕ → ℝ} (hgrid : StrictMono grid) {n : ℕ} {s : ℝ}
    (hs : s ∈ Ioo (grid n) (grid (n + 1))) (ω : Ω) :
    pwLinearBrownian W grid s ω =
      pwLinearBrownianPiece (fun r ↦ W r ω) (grid n) (grid (n + 1)) s := by
  classical
  have hex : ∃ m : ℕ, s ∈ Ioo (grid m) (grid (m + 1)) := ⟨n, hs⟩
  rw [pwLinearBrownian, dite_eq_left_of_eq_true (eq_true hex)]
  have hm := Classical.choose_spec hex
  have heq : Classical.choose hex = n := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : grid (Classical.choose hex + 1) ≤ grid n := hgrid.monotone (by omega)
      linarith [hm.2, hs.1]
    · have hle : grid (n + 1) ≤ grid (Classical.choose hex) := hgrid.monotone (by omega)
      linarith [hs.2, hm.1]
  rw [heq]

/-- The piecewise linear increment `pwLinearBrownianInc` on `(t₀, t₁)` matches the first space-time
integral of `w` (`def:W_path`, L286):
`∫ r in t₀..t₁, pwLinearBrownianInc w t₀ t₁ r = (t₁ - t₀) / 2 • W_n + (t₁ - t₀) • H_n`. -/
theorem integral_pwLinearBrownianInc_eq {d : ℕ} (w : ℝ → EuclideanSpace ℝ (Fin d))
    {t₀ t₁ : ℝ} (hlt : t₀ < t₁) :
    ∫ r in t₀..t₁, pwLinearBrownianInc w t₀ t₁ r =
      ((1 / 2 : ℝ) * (t₁ - t₀)) • pathW w t₀ t₁ + (t₁ - t₀) • pathH w t₀ t₁ := by
  have hpos : 0 < t₁ - t₀ := sub_pos.mpr hlt
  have hne : t₁ - t₀ ≠ 0 := hpos.ne'
  let a := pathH w t₀ t₁ + (6 : ℝ) • pathK w t₀ t₁
  let b := pathW w t₀ t₁ - (12 : ℝ) • pathK w t₀ t₁
  have hae : EqOn (pwLinearBrownianInc w t₀ t₁)
      (fun r ↦ a + ((r - t₀) / (t₁ - t₀)) • b) (Ioo t₀ t₁) := by
    intro r hr
    simp [pwLinearBrownianInc, hr, a, b]
  have hint_eq : ∫ r in t₀..t₁, pwLinearBrownianInc w t₀ t₁ r =
      ∫ r in t₀..t₁, (a + ((r - t₀) / (t₁ - t₀)) • b) := by
    rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hae
  rw [hint_eq]
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ a) volume t₀ t₁ :=
    continuous_const.intervalIntegrable t₀ t₁
  have h2 : IntervalIntegrable (fun r : ℝ ↦ ((r - t₀) / (t₁ - t₀)) • b) volume t₀ t₁ :=
    (((continuous_id.sub continuous_const).div_const _).smul continuous_const).intervalIntegrable
      t₀ t₁
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
    intervalIntegral.integral_smul_const]
  have hlin : ∫ r in t₀..t₁, (r - t₀) / (t₁ - t₀) = (t₁ - t₀) / 2 := by
    have hd : ∀ r ∈ Set.uIcc t₀ t₁,
        HasDerivAt (fun s : ℝ ↦ (s - t₀) ^ 2 / (2 * (t₁ - t₀)))
          ((r - t₀) / (t₁ - t₀)) r := by
      intro r _
      have h := (((hasDerivAt_id r).sub_const t₀).pow 2).div_const (2 * (t₁ - t₀))
      refine h.congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((continuous_id.sub continuous_const).div_const _).intervalIntegrable t₀ t₁)]
    field_simp
    ring
  rw [hlin]
  dsimp only [a, b]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### Shifted Langevin ODE (`eq:langevin_ode`) and Variation of Constants -/

/-- Noise scale `σ = √(2 γ u)` of underdamped Langevin dynamics (`eq:ULD`, `def:QUICSORT`). -/
def uldSigma (γ u : ℝ) : ℝ := Real.sqrt (2 * γ * u)

theorem uldSigma_def (γ u : ℝ) : uldSigma γ u = Real.sqrt (2 * γ * u) := by rw [uldSigma]

theorem uldSigma_nonneg {γ u : ℝ} : 0 ≤ uldSigma γ u := by
  rw [uldSigma_def]; exact Real.sqrt_nonneg _

theorem uldSigma_sq {γ u : ℝ} (hγ : 0 ≤ γ) (hu : 0 ≤ u) : uldSigma γ u ^ 2 = 2 * γ * u := by
  rw [uldSigma_def]; exact Real.sq_sqrt (by positivity)

/-- Drift vector field of the shifted Langevin ODE on `Euc(d) × Euc(d)` with constant momentum
forcing `F` (`eq:langevin_ode`; in Section 2.5 `F = C_n / h_n` when parameterized over
`[t_n, t_{n+1}]`, or `F = C_n` in unit-rescaled variables):
`(x, v) ↦ (v, -γ v - u ∇f(x) + F)`. -/
def shiftedLangevinDrift {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (F : EuclideanSpace ℝ (Fin d)) (q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (q.2, -γ • q.2 - u • gradient f q.1 + F)

/-- Classical solution predicate on `[t₀, t₁]` for the shifted Langevin ODE (`eq:langevin_ode`)
with forcing vector `F` (where `F = h_n⁻¹ • C_n` gives the exact variation-of-constants formula
on lines 331–332, and `F = C_n` gives the literal display `eq:langevin_ode`). -/
structure SolvesShiftedLangevinODE {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (F : EuclideanSpace ℝ (Fin d)) (t₀ t₁ : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (q : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : Prop where
  /-- Initial condition `(x̃_{t₀}, ṽ_{t₀}) = q₀`. -/
  init : q t₀ = q₀
  /-- Continuity on `[t₀, t₁]`. -/
  continuousOn : ContinuousOn q (Icc t₀ t₁)
  /-- Pointwise derivative on `[t₀, t₁]`. -/
  hasDerivAt : ∀ t ∈ Icc t₀ t₁, HasDerivAt q (shiftedLangevinDrift f γ u F (q t)) t

/-- Initial state `(x̃_{t_n}, ṽ_{t_n}) = (X_n, V_n + σ (H_n + 6 K_n))` of `eq:langevin_ode`
(line 320). -/
def shiftedLangevinInit {d : ℕ} (γ u : ℝ)
    (X V H K : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (X, V + uldSigma γ u • (H + (6 : ℝ) • K))

/-- Terminal unshift `(x̃_{t_{n+1}}, ṽ_{t_{n+1}}) ↦ (x̃_{t_{n+1}}, ṽ_{t_{n+1}} - σ (H_n - 6 K_n))`
of `eq:langevin_ode` (line 312). -/
def shiftedLangevinFinish {d : ℕ} (γ u : ℝ)
    (qEnd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (H K : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  (qEnd.1, qEnd.2 - uldSigma γ u • (H - (6 : ℝ) • K))

private lemma lipschitzWith_shiftedLangevinDrift {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₁ : ℝ} (hA2 : HasPotentialA2 M₁ f) (γ u : ℝ) (F : EuclideanSpace ℝ (Fin d)) :
    ∃ K : ℝ≥0, LipschitzWith K (shiftedLangevinDrift f γ u F) := by
  have hM0 : 0 ≤ M₁ := hA2.nonneg
  let L : ℝ := 1 + |γ| + |u| * M₁
  have hL : 0 ≤ L := by positivity
  refine ⟨⟨L, hL⟩, LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_⟩
  simp only [dist_eq_norm]
  change ‖shiftedLangevinDrift f γ u F q₁ - shiftedLangevinDrift f γ u F q₂‖ ≤ L * ‖q₁ - q₂‖
  rw [Prod.norm_def]
  have hx : ‖q₁.1 - q₂.1‖ ≤ ‖q₁ - q₂‖ := norm_fst_le (q₁ - q₂)
  have hv : ‖q₁.2 - q₂.2‖ ≤ ‖q₁ - q₂‖ := norm_snd_le (q₁ - q₂)
  have hfst : ‖(shiftedLangevinDrift f γ u F q₁ - shiftedLangevinDrift f γ u F q₂).1‖ ≤
      L * ‖q₁ - q₂‖ := by
    change ‖q₁.2 - q₂.2‖ ≤ L * ‖q₁ - q₂‖
    have h1L : 1 ≤ L := by
      dsimp [L]
      linarith [abs_nonneg γ, mul_nonneg (abs_nonneg u) hM0]
    exact hv.trans (by nlinarith [norm_nonneg (q₁ - q₂)])
  have hsnd : ‖(shiftedLangevinDrift f γ u F q₁ - shiftedLangevinDrift f γ u F q₂).2‖ ≤
      L * ‖q₁ - q₂‖ := by
    have heq : (shiftedLangevinDrift f γ u F q₁ - shiftedLangevinDrift f γ u F q₂).2 =
        (-γ) • (q₁.2 - q₂.2) - u • (gradient f q₁.1 - gradient f q₂.1) := by
      dsimp [shiftedLangevinDrift]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    calc ‖(-γ) • (q₁.2 - q₂.2) - u • (gradient f q₁.1 - gradient f q₂.1)‖
        ≤ ‖(-γ) • (q₁.2 - q₂.2)‖ + ‖u • (gradient f q₁.1 - gradient f q₂.1)‖ := norm_sub_le _ _
      _ = |γ| * ‖q₁.2 - q₂.2‖ + |u| * ‖gradient f q₁.1 - gradient f q₂.1‖ := by
          simp [norm_smul]
      _ ≤ |γ| * ‖q₁ - q₂‖ + |u| * (M₁ * ‖q₁.1 - q₂.1‖) := by
          gcongr
          exact hA2.lipschitz q₁.1 q₂.1
      _ ≤ |γ| * ‖q₁ - q₂‖ + (|u| * M₁) * ‖q₁ - q₂‖ := by
          have hmul : |u| * (M₁ * ‖q₁.1 - q₂.1‖) = (|u| * M₁) * ‖q₁.1 - q₂.1‖ := by ring
          rw [hmul]
          gcongr
      _ ≤ L * ‖q₁ - q₂‖ := by
          dsimp [L]
          nlinarith [norm_nonneg (q₁ - q₂)]
  exact max_le hfst hsnd

/-- Global existence and uniqueness on `[t₀, t₁]` of the shifted Langevin ODE (`eq:langevin_ode`)
under the gradient Lipschitz assumption `(A.2)`. -/
theorem existsUnique_solvesShiftedLangevinODE_on {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {M₁ : ℝ} (hA2 : HasPotentialA2 M₁ f) (γ u : ℝ) (F : EuclideanSpace ℝ (Fin d))
    (t₀ t₁ : ℝ) (q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ∃ q : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      SolvesShiftedLangevinODE f γ u F t₀ t₁ q₀ q ∧
      ∀ q' : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        SolvesShiftedLangevinODE f γ u F t₀ t₁ q₀ q' → EqOn q' q (Icc t₀ t₁) := by
  obtain ⟨K, hlip⟩ := lipschitzWith_shiftedLangevinDrift hA2 γ u F
  let z : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    pathwiseFlow (shiftedLangevinDrift f γ u F) (fun _ ↦ 0) q₀
  let q : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun t ↦ z (t - t₀)
  have hz_cont : Continuous z := continuous_pathwiseFlow _ continuous_const q₀
  have hq_cont : Continuous q := hz_cont.comp (continuous_id.sub continuous_const)
  have hz_eq : ∀ s : ℝ, z s = q₀ + ∫ r in (0 : ℝ)..s, shiftedLangevinDrift f γ u F (z r) := by
    intro s
    simpa using pathwiseFlow_eq_integral hlip continuous_const q₀ s
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (shiftedLangevinDrift f γ u F (z s)) s := by
    intro s
    have hcont_d : Continuous (fun r ↦ shiftedLangevinDrift f γ u F (z r)) :=
      hlip.continuous.comp hz_cont
    have hftc := (intervalIntegral.integral_hasDerivAt_right
      (hcont_d.intervalIntegrable 0 s)
      (hcont_d.stronglyMeasurableAtFilter volume (nhds s)) hcont_d.continuousAt).const_add q₀
    exact hftc.congr_of_eventuallyEq (Filter.Eventually.of_forall hz_eq)
  have hq_sol : SolvesShiftedLangevinODE f γ u F t₀ t₁ q₀ q :=
    { init := by simp [q, z, pathwiseFlow_zero]
      continuousOn := hq_cont.continuousOn
      hasDerivAt := fun t _ ↦ by
        have hlin : HasDerivAt (fun τ : ℝ ↦ τ - t₀) 1 t := by
          simpa using (hasDerivAt_id t).sub_const t₀
        have h := (hz_deriv (t - t₀)).scomp t hlin
        rw [one_smul] at h
        exact h }
  refine ⟨q, hq_sol, fun q' hq' ↦ ?_⟩
  have hz'_sol : SolvesAdditiveIntegralEqOn (t₁ - t₀) (shiftedLangevinDrift f γ u F)
      (fun _ ↦ 0) q₀ (fun s ↦ q' (t₀ + s)) := by
    rw [solvesAdditiveIntegralEqOn_iff]
    have hmaps : MapsTo (fun s : ℝ ↦ t₀ + s) (Icc 0 (t₁ - t₀)) (Icc t₀ t₁) := by
      intro s hs
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨hq'.continuousOn.comp (continuous_const.add continuous_id).continuousOn hmaps, ?_⟩
    intro s hs
    have huIcc : uIcc 0 s ⊆ Icc 0 (t₁ - t₀) := by
      rw [uIcc_of_le hs.1]
      exact fun r hr ↦ ⟨hr.1, hr.2.trans hs.2⟩
    have hd_sub : ∀ r ∈ uIcc 0 s,
        HasDerivAt (fun τ ↦ q' (t₀ + τ)) (shiftedLangevinDrift f γ u F (q' (t₀ + r))) r := by
      intro r hr
      have ht_mem : t₀ + r ∈ Icc t₀ t₁ := hmaps (huIcc hr)
      have hlin : HasDerivAt (fun τ : ℝ ↦ t₀ + τ) 1 r := by
        simpa using (hasDerivAt_id r).const_add t₀
      have h := (hq'.hasDerivAt (t₀ + r) ht_mem).scomp r hlin
      rw [one_smul] at h
      exact h
    have hcont_sub : ContinuousOn (fun r ↦ shiftedLangevinDrift f γ u F (q' (t₀ + r)))
        (uIcc 0 s) :=
      hlip.continuous.comp_continuousOn
        (hq'.continuousOn.comp (continuous_const.add continuous_id).continuousOn
          (hmaps.mono_left huIcc))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_sub
      (hcont_sub.intervalIntegrable)
    have h0 : q' (t₀ + 0) = q₀ := by simpa using hq'.init
    rw [sub_zero, add_zero, hftc, h0, add_sub_cancel]
  have heq_z := eqOn_pathwiseFlow_of_solvesAdditiveIntegralEqOn hlip continuous_const hz'_sol
  intro t ht
  have hs : t - t₀ ∈ Icc 0 (t₁ - t₀) := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 t₀⟩
  have h1 := heq_z hs
  simpa [q, z, add_sub_cancel] using h1

/-- Concrete solution path of the shifted Langevin ODE (`eq:langevin_ode`) starting at `q₀` at
time `t₀`, constructed via `ProbabilityTheory.pathwiseFlow`. -/
def shiftedLangevinFlow {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u : ℝ)
    (F : EuclideanSpace ℝ (Fin d)) (t₀ : ℝ)
    (q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  pathwiseFlow (shiftedLangevinDrift f γ u F) (fun _ ↦ 0) q₀ (t - t₀)

/-- One step of the shifted ODE scheme (`eq:langevin_ode`, Definition at lines 309–322) over
`[t₀, t₁]` with Brownian functionals `W_n, H_n, K_n` and forcing convention `F` (where
`F = (t₁ - t₀)⁻¹ • (σ • (W_n - 12 K_n))` corresponds to `d𝒲_t/dt` on `(t₀, t₁)`). -/
def shiftedODEUpdate {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (γ u t₀ t₁ : ℝ)
    (X V W_n H_n K_n : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  let F := ((t₁ - t₀)⁻¹ * uldSigma γ u) • (W_n - (12 : ℝ) • K_n)
  let q₀ := shiftedLangevinInit γ u X V H_n K_n
  shiftedLangevinFinish γ u (shiftedLangevinFlow f γ u F t₀ q₀ t₁) H_n K_n

/-- **Variation-of-constants integral representation** for any solution `(x̃_t, ṽ_t)` of the
shifted Langevin ODE (`eq:langevin_ode`, lines 325–333 of `arXiv:2508.16485v1`):
setting `h = t₁ - t₀` and constant forcing `F` (so `F = h⁻¹ • C_n` reproduces the `C_n / h`
factor in lines 331–332 without the stray duplicate `σ`), we have
* `ṽ_{t₁} = e^{-γ h} ṽ_{t₀} - u ∫_{t₀}^{t₁} e^{-γ (t₁ - r₁)} ∇f(x̃_{r₁}) dr₁`
  `+ ((1 - e^{-γ h}) / γ) • F`,
* `x̃_{t₁} = x̃_{t₀} + ((1 - e^{-γ h}) / γ) • ṽ_{t₀}`
  `- u ∫_{t₀}^{t₁} ∫_{t₀}^{r₁} e^{-γ (r₁ - r₂)} ∇f(x̃_{r₂}) dr₂ dr₁`
  `+ ((e^{-γ h} + γ h - 1) / γ²) • F`. -/
theorem SolvesShiftedLangevinODE.variation_of_constants {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {M₁ : ℝ} (hA2 : HasPotentialA2 M₁ f)
    {γ u : ℝ} (hγ : γ ≠ 0) {F : EuclideanSpace ℝ (Fin d)} {t₀ t₁ : ℝ} (hle : t₀ ≤ t₁)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {q : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hsol : SolvesShiftedLangevinODE f γ u F t₀ t₁ q₀ q) :
    let h := t₁ - t₀
    (q t₁).2 = Real.exp (-γ * h) • q₀.2 -
        u • (∫ r₁ in t₀..t₁, Real.exp (-γ * (t₁ - r₁)) • gradient f (q r₁).1) +
        ((1 - Real.exp (-γ * h)) / γ) • F ∧
    (q t₁).1 = q₀.1 + ((1 - Real.exp (-γ * h)) / γ) • q₀.2 -
        u • (∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁,
          Real.exp (-γ * (r₁ - r₂)) • gradient f (q r₂).1) +
        ((Real.exp (-γ * h) + γ * h - 1) / γ ^ 2) • F := by
  have hgrad_cont : Continuous (gradient f) :=
    (LipschitzWith.of_dist_le_mul fun a b ↦ by
      simp_rw [dist_eq_norm]
      rw [Real.coe_toNNReal M₁ hA2.nonneg]
      exact hA2.lipschitz a b).continuous
  have hx_cont : ContinuousOn (fun r ↦ (q r).1) (Icc t₀ t₁) := continuous_fst.comp_continuousOn
    hsol.continuousOn
  have hv_cont : ContinuousOn (fun r ↦ (q r).2) (Icc t₀ t₁) := continuous_snd.comp_continuousOn
    hsol.continuousOn
  have hv_for_all : ∀ r₁ ∈ Icc t₀ t₁,
      (q r₁).2 = Real.exp (-γ * (r₁ - t₀)) • q₀.2 -
        u • (∫ r₂ in t₀..r₁, Real.exp (-γ * (r₁ - r₂)) • gradient f (q r₂).1) +
        ((1 - Real.exp (-γ * (r₁ - t₀))) / γ) • F := by
    intro r₁ hr₁
    have hsub_Icc : uIcc t₀ r₁ ⊆ Icc t₀ t₁ := by
      rw [uIcc_of_le hr₁.1]
      exact fun r hr ↦ ⟨hr.1, hr.2.trans hr₁.2⟩
    let w : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ Real.exp (γ * (r - t₀)) • (q r).2
    let dw : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦
      Real.exp (γ * (r - t₀)) • (-u • gradient f (q r).1 + F)
    have hdw_deriv : ∀ r ∈ uIcc t₀ r₁, HasDerivAt w (dw r) r := by
      intro r hr
      have hmem := hsub_Icc hr
      have hq_d := (hsol.hasDerivAt r hmem).snd
      have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (γ * (s - t₀)))
          (Real.exp (γ * (r - t₀)) * γ) r := by
        have hlin : HasDerivAt (fun s : ℝ ↦ γ * (s - t₀)) γ r := by
          simpa using ((hasDerivAt_id r).sub_const t₀).const_mul γ
        simpa [mul_comm] using hlin.exp
      have hsmul := hexp_d.smul hq_d
      refine hsmul.congr_deriv ?_
      dsimp only [dw, shiftedLangevinDrift]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hdw_cont : ContinuousOn dw (uIcc t₀ r₁) := by
      refine ContinuousOn.smul
        ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub
          continuous_const))).continuousOn) ?_
      exact ((hgrad_cont.comp_continuousOn (hx_cont.mono hsub_Icc)).const_smul (-u)).add
        continuousOn_const
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdw_deriv
      hdw_cont.intervalIntegrable
    have hw0 : w t₀ = q₀.2 := by simp [w, hsol.init]
    have hw1 : (q r₁).2 = Real.exp (-γ * (r₁ - t₀)) • w r₁ := by
      dsimp [w]
      rw [smul_smul, ← Real.exp_add]
      have : -γ * (r₁ - t₀) + γ * (r₁ - t₀) = 0 := by ring
      rw [this, Real.exp_zero, one_smul]
    have hw_eq : w r₁ = q₀.2 + ∫ r₂ in t₀..r₁, dw r₂ := by
      rw [← hw0, hftc, add_sub_cancel]
    rw [hw1, hw_eq, smul_add, ← intervalIntegral.integral_smul]
    have hint1 : ContinuousOn (fun r₂ ↦ (-u) • (Real.exp (-γ * (r₁ - r₂)) • gradient f (q r₂).1))
        (uIcc t₀ r₁) :=
      (((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
        continuous_id))).continuousOn).smul
        (hgrad_cont.comp_continuousOn (hx_cont.mono hsub_Icc))).const_smul (-u)
    have hint2 : ContinuousOn (fun r₂ ↦ Real.exp (-γ * (r₁ - r₂)) • F) (uIcc t₀ r₁) :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub
        continuous_id))).continuousOn).smul continuousOn_const
    have hcomb : (fun r₂ ↦ Real.exp (-γ * (r₁ - t₀)) • dw r₂) =
        fun r₂ ↦ (-u) • (Real.exp (-γ * (r₁ - r₂)) • gradient f (q r₂).1) +
          Real.exp (-γ * (r₁ - r₂)) • F := by
      ext r₂ i
      change Real.exp (-γ * (r₁ - t₀)) *
          (Real.exp (γ * (r₂ - t₀)) * (-u * gradient f (q r₂).1 i + F i)) =
        -u * (Real.exp (-γ * (r₁ - r₂)) * gradient f (q r₂).1 i) +
          Real.exp (-γ * (r₁ - r₂)) * F i
      have hexp_eq : Real.exp (-γ * (r₁ - t₀)) * Real.exp (γ * (r₂ - t₀)) =
          Real.exp (-γ * (r₁ - r₂)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc Real.exp (-γ * (r₁ - t₀)) *
              (Real.exp (γ * (r₂ - t₀)) * (-u * gradient f (q r₂).1 i + F i))
          = (Real.exp (-γ * (r₁ - t₀)) * Real.exp (γ * (r₂ - t₀))) *
              (-u * gradient f (q r₂).1 i + F i) := by ring
        _ = Real.exp (-γ * (r₁ - r₂)) * (-u * gradient f (q r₂).1 i + F i) := by rw [hexp_eq]
        _ = -u * (Real.exp (-γ * (r₁ - r₂)) * gradient f (q r₂).1 i) +
              Real.exp (-γ * (r₁ - r₂)) * F i := by ring
    rw [intervalIntegral.integral_congr fun r₂ _ ↦ congr_fun hcomb r₂,
      intervalIntegral.integral_add hint1.intervalIntegrable hint2.intervalIntegrable,
      intervalIntegral.integral_smul, intervalIntegral.integral_smul_const]
    have hexp_int : ∫ r₂ in t₀..r₁, Real.exp (-γ * (r₁ - r₂)) =
        (1 - Real.exp (-γ * (r₁ - t₀))) / γ := by
      have hd_e : ∀ r₂ ∈ uIcc t₀ r₁,
          HasDerivAt (fun s ↦ Real.exp (-γ * (r₁ - s)) / γ)
            (Real.exp (-γ * (r₁ - r₂))) r₂ := by
        intro r₂ _
        have hlin : HasDerivAt (fun s : ℝ ↦ -γ * (r₁ - s)) γ r₂ := by
          have h1 := ((hasDerivAt_const r₂ r₁).sub (hasDerivAt_id r₂)).const_mul (-γ)
          refine h1.congr_deriv ?_
          ring
        have h2 := hlin.exp.div_const γ
        refine h2.congr_deriv ?_
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_e
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).intervalIntegrable t₀ r₁)]
      simp [sub_self]
      ring
    rw [hexp_int]
    ext i
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, neg_mul]
    ring
  refine ⟨hv_for_all t₁ ⟨hle, le_rfl⟩, ?_⟩
  have hx_ftc : (q t₁).1 - q₀.1 = ∫ r₁ in t₀..t₁, (q r₁).2 := by
    rw [← hsol.init]
    have hd_x : ∀ r₁ ∈ uIcc t₀ t₁, HasDerivAt (fun s ↦ (q s).1) (q r₁).2 r₁ := by
      intro r₁ hr₁
      rw [uIcc_of_le hle] at hr₁
      exact (hsol.hasDerivAt r₁ hr₁).fst
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd_x
      (hv_cont.mono (by rw [uIcc_of_le hle])).intervalIntegrable).symm
  have h_eq_on : EqOn (fun r₁ ↦ (q r₁).2)
      (fun r₁ ↦ Real.exp (-γ * (r₁ - t₀)) • q₀.2 -
        u • (∫ r₂ in t₀..r₁, Real.exp (-γ * (r₁ - r₂)) • gradient f (q r₂).1) +
        ((1 - Real.exp (-γ * (r₁ - t₀))) / γ) • F) (uIcc t₀ t₁) := by
    rw [uIcc_of_le hle]
    exact hv_for_all
  have hterm1_cont : Continuous (fun r₁ : ℝ ↦ Real.exp (-γ * (r₁ - t₀)) • q₀.2) :=
    (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).smul continuous_const
  have hterm3_cont : Continuous (fun r₁ : ℝ ↦ ((1 - Real.exp (-γ * (r₁ - t₀))) / γ) • F) :=
    (((continuous_const.sub (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const)))).div_const γ)).smul continuous_const
  let J : ℝ → EuclideanSpace ℝ (Fin d) := fun r₁ ↦
    ∫ r₂ in t₀..r₁, Real.exp (-γ * (r₁ - r₂)) • gradient f (q r₂).1
  have hJ_eq : EqOn J (fun r₁ ↦ Real.exp (-γ * (r₁ - t₀)) •
      ∫ r₂ in t₀..r₁, Real.exp (γ * (r₂ - t₀)) • gradient f (q r₂).1) (Icc t₀ t₁) := by
    intro r₁ _
    dsimp [J]
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun r₂ _ ↦ ?_
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  have hJ_cont : ContinuousOn J (Icc t₀ t₁) := by
    refine ContinuousOn.congr ?_ hJ_eq
    refine ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).continuousOn).smul ?_
    have hg_cont : ContinuousOn
        (fun r₂ ↦ Real.exp (γ * (r₂ - t₀)) • gradient f (q r₂).1) (uIcc t₀ t₁) := by
      rw [uIcc_of_le hle]
      exact ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const))).continuousOn).smul
        (hgrad_cont.comp_continuousOn hx_cont)
    exact (intervalIntegral.continuousOn_primitive_interval' hg_cont.intervalIntegrable
      left_mem_uIcc).mono (by rw [uIcc_of_le hle])
  have hint_J : IntervalIntegrable (fun r₁ ↦ u • J r₁) volume t₀ t₁ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hle]
    exact hJ_cont.const_smul u
  have hint_sub : IntervalIntegrable
      (fun r₁ ↦ Real.exp (-γ * (r₁ - t₀)) • q₀.2 - u • J r₁) volume t₀ t₁ :=
    (hterm1_cont.intervalIntegrable t₀ t₁).sub hint_J
  have hx_int : ∫ r₁ in t₀..t₁, (q r₁).2 =
      (∫ r₁ in t₀..t₁, Real.exp (-γ * (r₁ - t₀)) • q₀.2) -
        u • (∫ r₁ in t₀..t₁, J r₁) +
        (∫ r₁ in t₀..t₁, ((1 - Real.exp (-γ * (r₁ - t₀))) / γ) • F) := by
    rw [intervalIntegral.integral_congr h_eq_on,
      intervalIntegral.integral_add hint_sub (hterm3_cont.intervalIntegrable t₀ t₁),
      intervalIntegral.integral_sub (hterm1_cont.intervalIntegrable t₀ t₁) hint_J,
      intervalIntegral.integral_smul]
  have hI1 : ∫ r₁ in t₀..t₁, Real.exp (-γ * (r₁ - t₀)) =
      (1 - Real.exp (-γ * (t₁ - t₀))) / γ := by
    have hd1 : ∀ r₁ ∈ uIcc t₀ t₁,
        HasDerivAt (fun s ↦ -Real.exp (-γ * (s - t₀)) / γ)
          (Real.exp (-γ * (r₁ - t₀))) r₁ := by
      intro r₁ _
      have hlin : HasDerivAt (fun s : ℝ ↦ -γ * (s - t₀)) (-γ) r₁ := by
        simpa using ((hasDerivAt_id r₁).sub_const t₀).const_mul (-γ)
      have h2 := hlin.exp.neg.div_const γ
      refine h2.congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const))).intervalIntegrable t₀ t₁)]
    simp [sub_self]
    ring
  have hI3 : ∫ r₁ in t₀..t₁, (1 - Real.exp (-γ * (r₁ - t₀))) / γ =
      (Real.exp (-γ * (t₁ - t₀)) + γ * (t₁ - t₀) - 1) / γ ^ 2 := by
    rw [intervalIntegral.integral_div]
    have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume t₀ t₁ :=
      continuous_const.intervalIntegrable t₀ t₁
    have hc2 : IntervalIntegrable (fun r₁ : ℝ ↦ Real.exp (-γ * (r₁ - t₀))) volume t₀ t₁ :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_id.sub continuous_const))).intervalIntegrable t₀ t₁
    rw [intervalIntegral.integral_sub hc1 hc2, intervalIntegral.integral_const, hI1]
    simp only [smul_eq_mul, mul_one]
    field_simp
    ring
  rw [eq_add_of_sub_eq hx_ftc, hx_int, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, hI1, hI3]
  ext i
  simp only [J, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Fubini identity for the double exponential integral in the QUICSORT derivation
(lines 340–341 of `arXiv:2508.16485v1`):
`∫_{t₀}^{t₁} ∫_{t₀}^{r₁} e^{-γ (r₁ - r₂)} g(r₂) dr₂ dr₁`
`= ∫_{t₀}^{t₁} ((1 - e^{-γ (t₁ - r₂)}) / γ) • g(r₂) dr₂`. -/
theorem double_exp_integral_fubini {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)}
    {t₀ t₁ γ : ℝ} (hle : t₀ ≤ t₁) (hγ : γ ≠ 0) (hg : ContinuousOn g (Icc t₀ t₁)) :
    ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, Real.exp (-γ * (r₁ - r₂)) • g r₂ =
      ∫ r₂ in t₀..t₁, ((1 - Real.exp (-γ * (t₁ - r₂))) / γ) • g r₂ := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioc t₀ t₁ ∧ p.2 ∈ Ioc t₀ p.1}
  have hS : MeasurableSet S := by
    change MeasurableSet {p : ℝ × ℝ | (t₀ < p.1 ∧ p.1 ≤ t₁) ∧ (t₀ < p.2 ∧ p.2 ≤ p.1)}
    exact (measurableSet_lt measurable_const measurable_fst |>.inter
      (measurableSet_le measurable_fst measurable_const)).inter
      (measurableSet_lt measurable_const measurable_snd |>.inter
        (measurableSet_le measurable_snd measurable_fst))
  let G : ℝ → ℝ → EuclideanSpace ℝ (Fin d) := fun r₁ r₂ ↦
    S.indicator (fun p : ℝ × ℝ ↦ Real.exp (-γ * (p.1 - p.2)) • g p.2) (r₁, r₂)
  have hG_int : Integrable (Function.uncurry G)
      ((volume.restrict (Ioc t₀ t₁)).prod (volume.restrict (Ioc t₀ t₁))) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-γ * (p.1 - p.2)) • g p.2)
        (Icc t₀ t₁ ×ˢ Icc t₀ t₁) :=
      ((Real.continuous_exp.comp (continuous_const.mul
        (continuous_fst.sub continuous_snd))).continuousOn).smul
        (hg.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
    have hmeas_g : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2)
        ((volume.restrict (Ioc t₀ t₁)).prod (volume.restrict (Ioc t₀ t₁))) := by
      have hg_m : AEStronglyMeasurable g (volume.restrict (Ioc t₀ t₁)) :=
        (hg.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      exact hg_m.comp_snd
    have hmeas : AEStronglyMeasurable (Function.uncurry G)
        ((volume.restrict (Ioc t₀ t₁)).prod (volume.restrict (Ioc t₀ t₁))) :=
      (((Real.continuous_exp.comp (continuous_const.mul
        (continuous_fst.sub continuous_snd))).aestronglyMeasurable).smul hmeas_g).indicator hS
    refine Integrable.of_bound hmeas (max M 0) (.of_forall fun p ↦ ?_)
    change ‖S.indicator (fun p : ℝ × ℝ ↦ Real.exp (-γ * (p.1 - p.2)) • g p.2) p‖ ≤ max M 0
    by_cases hps : p ∈ S
    · rw [Set.indicator_of_mem hps]
      exact (hM p ⟨Ioc_subset_Icc_self hps.1,
        Ioc_subset_Icc_self ⟨hps.2.1, hps.2.2.trans hps.1.2⟩⟩).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hps, norm_zero]
      exact le_max_right _ _
  have hL : ∫ r₁ in t₀..t₁, ∫ r₂ in t₀..r₁, Real.exp (-γ * (r₁ - r₂)) • g r₂ =
      ∫ r₁ in Ioc t₀ t₁, ∫ r₂ in Ioc t₀ t₁, G r₁ r₂ := by
    rw [intervalIntegral.integral_of_le hle]
    refine setIntegral_congr_fun measurableSet_Ioc fun r₁ hr₁ ↦ ?_
    rw [intervalIntegral.integral_of_le hr₁.1.le,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
    congr 1 with r₂
    by_cases hr₂ : r₂ ∈ Ioc t₀ r₁
    · have hp : (r₁, r₂) ∈ S := ⟨hr₁, hr₂⟩
      have hr₂' : r₂ ∈ Ioc t₀ t₁ := ⟨hr₂.1, hr₂.2.trans hr₁.2⟩
      simp only [G, Set.indicator_of_mem hr₂, Set.indicator_of_mem hr₂', Set.indicator_of_mem hp]
    · have hp : (r₁, r₂) ∉ S := fun h ↦ hr₂ h.2
      rw [Set.indicator_of_notMem hr₂]
      by_cases hr₂' : r₂ ∈ Ioc t₀ t₁
      · simp only [G, Set.indicator_of_mem hr₂', Set.indicator_of_notMem hp]
      · rw [Set.indicator_of_notMem hr₂']
  have hR : ∫ r₂ in t₀..t₁, ((1 - Real.exp (-γ * (t₁ - r₂))) / γ) • g r₂ =
      ∫ r₂ in Ioc t₀ t₁, ∫ r₁ in Ioc t₀ t₁, G r₁ r₂ := by
    rw [intervalIntegral.integral_of_le hle]
    refine setIntegral_congr_fun measurableSet_Ioc fun r₂ hr₂ ↦ ?_
    have hIcc : ∫ r₁ in Ioc t₀ t₁, G r₁ r₂ =
        ∫ r₁ in Icc r₂ t₁, Real.exp (-γ * (r₁ - r₂)) • g r₂ := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Icc]
      congr 1 with r₁
      by_cases h1 : r₁ ∈ Icc r₂ t₁
      · have hr₁ : r₁ ∈ Ioc t₀ t₁ := ⟨hr₂.1.trans_le h1.1, h1.2⟩
        have hp : (r₁, r₂) ∈ S := ⟨hr₁, ⟨hr₂.1, h1.1⟩⟩
        simp only [G, Set.indicator_of_mem hr₁, Set.indicator_of_mem hp, Set.indicator_of_mem h1]
      · have hp : (r₁, r₂) ∉ S := fun h ↦ h1 ⟨h.2.2, h.1.2⟩
        rw [Set.indicator_of_notMem h1]
        by_cases hr₁ : r₁ ∈ Ioc t₀ t₁
        · simp only [G, Set.indicator_of_mem hr₁, Set.indicator_of_notMem hp]
        · rw [Set.indicator_of_notMem hr₁]
    have hIoc : ∫ r₁ in Ioc t₀ t₁, G r₁ r₂ =
        ∫ r₁ in r₂..t₁, Real.exp (-γ * (r₁ - r₂)) • g r₂ := by
      rw [hIcc, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hr₂.2]
    rw [hIoc, intervalIntegral.integral_smul_const]
    have hscalar : ∫ r₁ in r₂..t₁, Real.exp (-γ * (r₁ - r₂)) =
        (1 - Real.exp (-γ * (t₁ - r₂))) / γ := by
      have hd1 : ∀ r₁ ∈ uIcc r₂ t₁,
          HasDerivAt (fun s ↦ -Real.exp (-γ * (s - r₂)) / γ)
            (Real.exp (-γ * (r₁ - r₂))) r₁ := by
        intro r₁ _
        have hlin : HasDerivAt (fun s : ℝ ↦ -γ * (s - r₂)) (-γ) r₁ := by
          simpa using ((hasDerivAt_id r₁).sub_const r₂).const_mul (-γ)
        have h2 := hlin.exp.neg.div_const γ
        refine h2.congr_deriv ?_
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_id.sub continuous_const))).intervalIntegrable r₂ t₁)]
      simp [sub_self]
      ring
    rw [hscalar]
  rw [hL, hR, integral_integral_swap hG_int]

end Papers.arxiv_2508_16485

end
