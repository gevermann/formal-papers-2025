/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Indranil Ghosh, Hammed Olawale Fatoyinbo,
   "Fractional order induced bifurcations in Caputo-type denatured Morris-Lecar neurons",
   arXiv:2502.17798, https://arxiv.org/abs/2502.17798. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Papers.arxiv_2502_17798.Model

import PaperLib.Analysis.Bifurcation.ScalarNormalForm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Single-Cell 2D Caputo-Type Denatured Morris–Lecar Model

Formalizes Section 4 of `arXiv:2502.17798` (see `Papers.arxiv_2502_17798.SingleCellBenchmarks`
for the numerical benchmark proofs under `\eqref{eq:param}`):

1. **Derivatives and global shape of `IInf p`** (`\eqref{eq:dinftydx}`): first, second, third,
   and higher derivatives, strict convexity on `ℝ` (`IInf''' > 0`), asymptotic limits `±∞`, and
   exact extrema classification (`x_max < x_min`, `I_min < I_max`) yielding the 1 / 2 / 3
   equilibrium count trichotomy.
2. **Matignon stability, saddles, saddle-node, Hopf threshold `β*`, and
   `\eqref{eq:linearization}`**:
   - Repaired `thm:EqStab2D` via `Matrix.isMatignonStable_fin_two_iff` (`τ2D p x* < ...`);
   - Repaired `thm:EqUnstab2D`: equilibria on the middle decreasing branch `(x_max, x_min)` have
     `delta2D p x* < 0` (Matignon saddle for all `β ∈ (0, 1]`, plus nonlinear Lyapunov instability
     at `β = 1` via `ODE.not_isLyapunovStable_finTwo_of_contDiffAt_det_neg`);
   - `thm:saddleNode`: at `I = I_max` or `I = I_min` (`dI_∞/dx = 0`), `delta2D = 0`, Matignon
     stability fails, and `Bifurcation.exists_saddleNode_branch` yields the fold branch;
   - `thm:betaStar2D` (`\eqref{eq:betaStar}`): outer-branch theorem (`betaStar2D_outer_branch`),
     critical Hopf fractional order `betaStar2D p x*`, and exact `β < betaStar2D p x*` threshold;
   - Linearized Caputo trajectory theorems (`IsCaputoLinearSol`): asymptotic Mittag-Leffler decay
     `O((1 + t)^(-r))` in the Matignon-stable sector and unboundedness along a causal
     Mittag-Leffler eigenvector in the negative-determinant saddle regime.

## Source correspondence

* `main.tex` (`arXiv:2502.17798`, Section 4):
  - Eq. `\eqref{eq:linearization}`, `\eqref{eq:dinftydx}`, `\eqref{eq:betaStar}`
  - `thm:EqStab2D`, `thm:EqUnstab2D`, `thm:saddleNode`, `thm:betaStar2D`.

## Formalization notes

See `Papers/arxiv_2502_17798/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2502_17798.ErrataWitnesses` for `thm:EqStab2D` and `thm:EqUnstab2D`
(`main.tex:312-337`).
-/

public section

namespace Papers.arxiv_2502_17798

open Filter Matrix Set Topology
open scoped ContDiff

/-! ### 1. Derivatives, Convexity, Extrema, and Equilibrium Count of `IInf` -/

section NullclineCalculus

/-- First derivative formula `dI_∞/dx = (α A / γ) exp (α x) - x (2 - 3 x)` (`\eqref{eq:dinftydx}`).
-/
noncomputable def IInfDeriv (p : DMLParams) (x : ℝ) : ℝ :=
  p.α * p.A / p.γ * Real.exp (p.α * x) - x * (2 - 3 * x)

/-- Explicit defining formula for `IInfDeriv`. -/
theorem IInfDeriv_def (p : DMLParams) (x : ℝ) :
    IInfDeriv p x = p.α * p.A / p.γ * Real.exp (p.α * x) - x * (2 - 3 * x) := by rfl

/-- Second derivative formula `d²I_∞/dx² = (α² A / γ) exp (α x) - 2 (1 - 3 x)`. -/
noncomputable def IInfDeriv2 (p : DMLParams) (x : ℝ) : ℝ :=
  p.α ^ 2 * p.A / p.γ * Real.exp (p.α * x) - 2 * (1 - 3 * x)

/-- Explicit defining formula for `IInfDeriv2`. -/
theorem IInfDeriv2_def (p : DMLParams) (x : ℝ) :
    IInfDeriv2 p x = p.α ^ 2 * p.A / p.γ * Real.exp (p.α * x) - 2 * (1 - 3 * x) := by rfl

/-- Third derivative formula `d³I_∞/dx³ = (α³ A / γ) exp (α x) + 6`. -/
noncomputable def IInfDeriv3 (p : DMLParams) (x : ℝ) : ℝ :=
  p.α ^ 3 * p.A / p.γ * Real.exp (p.α * x) + 6

/-- Explicit defining formula for `IInfDeriv3`. -/
theorem IInfDeriv3_def (p : DMLParams) (x : ℝ) :
    IInfDeriv3 p x = p.α ^ 3 * p.A / p.γ * Real.exp (p.α * x) + 6 := by rfl

/-- `IInf p` is everywhere differentiable with derivative `IInfDeriv p`. -/
theorem hasDerivAt_IInf (p : DMLParams) (x : ℝ) :
    HasDerivAt (IInf p) (IInfDeriv p x) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ p.A * Real.exp (p.α * t) / p.γ)
      (p.α * p.A / p.γ * Real.exp (p.α * x)) x := by
    have h1 := ((hasDerivAt_id x).const_mul p.α).exp
    have h2 := (h1.const_mul p.A).div_const p.γ
    exact h2.congr_deriv (by simp only [id_eq]; ring)
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
    simpa [pow_one] using (hasDerivAt_id x).fun_pow 2
  have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hpoly : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (1 - t)) (x * (2 - 3 * x)) x :=
    (hsq.mul hsub).congr_deriv (by ring)
  exact (hexp.fun_sub hpoly).congr_deriv (by simp [IInfDeriv])

/-- Derivative of `IInf p` at `x` equals `IInfDeriv p x`. -/
theorem deriv_IInf (p : DMLParams) (x : ℝ) :
    deriv (IInf p) x = IInfDeriv p x :=
  (hasDerivAt_IInf p x).deriv

/-- `IInfDeriv p` is everywhere differentiable with derivative `IInfDeriv2 p`. -/
theorem hasDerivAt_IInfDeriv (p : DMLParams) (x : ℝ) :
    HasDerivAt (IInfDeriv p) (IInfDeriv2 p x) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ p.α * p.A / p.γ * Real.exp (p.α * t))
      (p.α ^ 2 * p.A / p.γ * Real.exp (p.α * x)) x := by
    have h1 := ((hasDerivAt_id x).const_mul p.α).exp.const_mul (p.α * p.A / p.γ)
    exact h1.congr_deriv (by simp only [id_eq]; ring)
  have hpoly : HasDerivAt (fun t : ℝ ↦ t * (2 - 3 * t)) (2 * (1 - 3 * x)) x := by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 - 3 * t) (-3) x := by
      simpa using (hasDerivAt_const x (2 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul 3)
    exact ((hasDerivAt_id x).mul h2).congr_deriv (by simp only [id_eq]; ring)
  exact hexp.fun_sub hpoly

/-- Second derivative of `IInf p` (derivative of `IInfDeriv p`) equals `IInfDeriv2 p x`. -/
theorem deriv_IInfDeriv (p : DMLParams) (x : ℝ) :
    deriv (IInfDeriv p) x = IInfDeriv2 p x :=
  (hasDerivAt_IInfDeriv p x).deriv

/-- `IInfDeriv2 p` is everywhere differentiable with derivative `IInfDeriv3 p`. -/
theorem hasDerivAt_IInfDeriv2 (p : DMLParams) (x : ℝ) :
    HasDerivAt (IInfDeriv2 p) (IInfDeriv3 p x) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ p.α ^ 2 * p.A / p.γ * Real.exp (p.α * t))
      (p.α ^ 3 * p.A / p.γ * Real.exp (p.α * x)) x := by
    have h1 := ((hasDerivAt_id x).const_mul p.α).exp.const_mul (p.α ^ 2 * p.A / p.γ)
    exact h1.congr_deriv (by simp only [id_eq]; ring)
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (1 - 3 * t)) (-6) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - 3 * t) (-3) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul 3)
    exact (h1.const_mul 2).congr_deriv (by ring)
  exact (hexp.fun_sub hlin).congr_deriv (by simp [IInfDeriv3, sub_neg_eq_add])

/-- Higher derivatives (`m > 3`) of `IInf p`: `dᵐI_∞/dxᵐ = (αᵐ A / γ) exp (α x)`. -/
theorem iteratedDeriv_IInf_gt_three (p : DMLParams) {m : ℕ} (hm : 3 < m) (x : ℝ) :
    iteratedDeriv m (IInf p) x = p.α ^ m * p.A / p.γ * Real.exp (p.α * x) := by
  have hdiff : ∀ n : ℕ, 3 < n → ∀ t : ℝ,
      iteratedDeriv n (IInf p) t = p.α ^ n * p.A / p.γ * Real.exp (p.α * t) := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    clear hn
    induction k with
    | zero =>
      intro t
      have h1 : deriv (IInf p) = IInfDeriv p := funext (deriv_IInf p)
      have h2 : deriv (IInfDeriv p) = IInfDeriv2 p := funext (deriv_IInfDeriv p)
      have h3 : deriv (IInfDeriv2 p) = IInfDeriv3 p :=
        funext fun s ↦ (hasDerivAt_IInfDeriv2 p s).deriv
      have hd4 : HasDerivAt (IInfDeriv3 p)
          (p.α ^ 4 * p.A / p.γ * Real.exp (p.α * t)) t := by
        have h := (((hasDerivAt_id t).const_mul p.α).exp.const_mul
          (p.α ^ 3 * p.A / p.γ)).fun_add (hasDerivAt_const t (6 : ℝ))
        exact h.congr_deriv (by simp only [id_eq]; ring)
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
        h1, h2, h3, hd4.deriv]
    | succ k ih =>
      intro t
      have hfun : iteratedDeriv (k + 4) (IInf p) =
          fun s : ℝ ↦ p.α ^ (k + 4) * p.A / p.γ * Real.exp (p.α * s) :=
        funext ih
      have hd : HasDerivAt (fun s : ℝ ↦ p.α ^ (k + 4) * p.A / p.γ * Real.exp (p.α * s))
          (p.α ^ (k + 1 + 4) * p.A / p.γ * Real.exp (p.α * t)) t := by
        have h := ((hasDerivAt_id t).const_mul p.α).exp.const_mul (p.α ^ (k + 4) * p.A / p.γ)
        exact h.congr_deriv (by simp only [id_eq]; ring)
      rw [iteratedDeriv_succ, hfun, hd.deriv]
  exact hdiff m hm x

/-- Smoothness (`C^∞`) of the equilibrium current curve `IInf p`. -/
theorem contDiff_IInf (p : DMLParams) : ContDiff ℝ (⊤ : ℕ∞) (IInf p) := by
  have hfun : IInf p = fun x ↦ p.A * Real.exp (p.α * x) / p.γ - x ^ 2 * (1 - x) := by
    ext x
    exact IInf_def p x
  rw [hfun]
  fun_prop

/-- Continuity of `IInf p` on `ℝ`. -/
theorem continuous_IInf (p : DMLParams) : Continuous (IInf p) :=
  (contDiff_IInf p).continuous

/-- Continuity of `IInfDeriv p` on `ℝ`. -/
theorem continuous_IInfDeriv (p : DMLParams) : Continuous (IInfDeriv p) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_IInfDeriv p x).continuousAt

/-- Exact identity relating `delta2D p x` and `dI_∞/dx = IInfDeriv p x`. -/
theorem delta2D_eq_gamma_mul_IInfDeriv {p : DMLParams} (hγ : p.γ ≠ 0) (x : ℝ) :
    delta2D p x = p.γ * IInfDeriv p x := by
  rw [delta2D_def, IInfDeriv]
  field_simp [hγ]
  ring

/-- Positivity equivalence `delta2D p x > 0 ↔ IInfDeriv p x > 0` when `γ > 0`. -/
theorem delta2D_pos_iff_IInfDeriv_pos {p : DMLParams} (hγ : 0 < p.γ) (x : ℝ) :
    0 < delta2D p x ↔ 0 < IInfDeriv p x := by
  rw [delta2D_eq_gamma_mul_IInfDeriv hγ.ne']
  exact mul_pos_iff_of_pos_left hγ

/-- Negativity equivalence `delta2D p x < 0 ↔ IInfDeriv p x < 0` when `γ > 0`. -/
theorem delta2D_neg_iff_IInfDeriv_neg {p : DMLParams} (hγ : 0 < p.γ) (x : ℝ) :
    delta2D p x < 0 ↔ IInfDeriv p x < 0 := by
  rw [delta2D_eq_gamma_mul_IInfDeriv hγ.ne']
  constructor <;> intro h <;> nlinarith

/-- Vanishing equivalence `delta2D p x = 0 ↔ IInfDeriv p x = 0` when `γ ≠ 0`. -/
theorem delta2D_eq_zero_iff_IInfDeriv_eq_zero {p : DMLParams} (hγ : p.γ ≠ 0) (x : ℝ) :
    delta2D p x = 0 ↔ IInfDeriv p x = 0 := by
  rw [delta2D_eq_gamma_mul_IInfDeriv hγ, mul_eq_zero, or_iff_right hγ]

/-- Strictly positive third derivative `IInfDeriv3 p x > 0` for positive parameters. -/
theorem IInfDeriv3_pos {p : DMLParams} (hp : p.Positive) (x : ℝ) :
    0 < IInfDeriv3 p x := by
  rcases hp with ⟨hA, hα, hγ⟩
  have h1 : 0 < p.α ^ 3 * p.A / p.γ * Real.exp (p.α * x) := by positivity
  rw [IInfDeriv3]
  linarith

/-- Strict monotonicity of `IInfDeriv2 p` on `ℝ` for positive parameters. -/
theorem strictMono_IInfDeriv2 {p : DMLParams} (hp : p.Positive) :
    StrictMono (IInfDeriv2 p) :=
  strictMono_of_deriv_pos fun x ↦ by
    rw [(hasDerivAt_IInfDeriv2 p x).deriv]
    exact IInfDeriv3_pos hp x

/-- Strict convexity of `IInfDeriv p` on `ℝ` for positive parameters. -/
theorem strictConvex_IInfDeriv {p : DMLParams} (hp : p.Positive) :
    StrictConvexOn ℝ univ (IInfDeriv p) :=
  StrictMono.strictConvexOn_univ_of_deriv (continuous_IInfDeriv p) fun x y hxy ↦ by
    rw [deriv_IInfDeriv, deriv_IInfDeriv]
    exact strictMono_IInfDeriv2 hp hxy

/-- Lower asymptotic limit `IInf p x → -∞` as `x → -∞` for positive parameters. -/
theorem tendsto_IInf_atBot {p : DMLParams} (hp : p.Positive) :
    Tendsto (IInf p) atBot atBot := by
  rcases hp with ⟨hA, hα, hγ⟩
  have hexp : Tendsto (fun x : ℝ ↦ p.A * Real.exp (p.α * x) / p.γ) atBot (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ p.α * x) atBot atBot :=
      Tendsto.const_mul_atBot hα tendsto_id
    have h2 : Tendsto (fun x : ℝ ↦ Real.exp (p.α * x)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using (h2.const_mul p.A).div_const p.γ
  have hpoly : Tendsto (fun x : ℝ ↦ -(x ^ 2 * (1 - x))) atBot atBot := by
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atBot atTop := by
      have habs : Tendsto (fun x : ℝ ↦ |x|) atBot atTop := tendsto_abs_atBot_atTop
      refine (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp habs |>.congr fun x ↦ ?_
      simp [sq_abs]
    have hlin : Tendsto (fun x : ℝ ↦ 1 - x) atBot atTop := by
      refine tendsto_atTop_mono (fun x ↦ show -x ≤ 1 - x by linarith) ?_
      exact tendsto_neg_atBot_atTop
    exact tendsto_neg_atTop_atBot.comp (hsq.atTop_mul_atTop₀ hlin)
  have hfun : IInf p = fun x ↦ p.A * Real.exp (p.α * x) / p.γ + -(x ^ 2 * (1 - x)) := by
    ext x
    rw [IInf_def, sub_eq_add_neg]
  rw [hfun]
  exact hexp.add_atBot hpoly

/-- Upper asymptotic limit `IInf p x → +∞` as `x → +∞` for positive parameters. -/
theorem tendsto_IInf_atTop {p : DMLParams} (hp : p.Positive) :
    Tendsto (IInf p) atTop atTop := by
  rcases hp with ⟨hA, hα, hγ⟩
  have hcomp : Tendsto (fun x : ℝ ↦ p.A * Real.exp (p.α * x) / p.γ / x ^ 3) atTop atTop := by
    have h1 : Tendsto (fun y : ℝ ↦ Real.exp y / y ^ 3) atTop atTop :=
      Real.tendsto_exp_div_pow_atTop 3
    have h2 : Tendsto (fun x : ℝ ↦ Real.exp (p.α * x) / (p.α * x) ^ 3) atTop atTop :=
      h1.comp (Tendsto.const_mul_atTop hα tendsto_id)
    have hc : 0 < p.A * p.α ^ 3 / p.γ := by positivity
    have h3 : Tendsto (fun x : ℝ ↦ (p.A * p.α ^ 3 / p.γ) *
        (Real.exp (p.α * x) / (p.α * x) ^ 3)) atTop atTop :=
      h2.const_mul_atTop hc
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hα.ne', hx.ne', hγ.ne']
  have hrat : Tendsto (fun x : ℝ ↦ (p.A * Real.exp (p.α * x) / p.γ - x ^ 2 * (1 - x)) / x ^ 3)
      atTop atTop := by
    have hpoly : Tendsto (fun x : ℝ ↦ 1 - 1 / x) atTop (𝓝 1) := by
      have hinv : Tendsto (fun x : ℝ ↦ 1 / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using tendsto_const_nhds.sub hinv
    have hadd := hcomp.atTop_add hpoly
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    field_simp [hx.ne', hγ.ne']
    ring
  have hmul : Tendsto (fun x : ℝ ↦
      ((p.A * Real.exp (p.α * x) / p.γ - x ^ 2 * (1 - x)) / x ^ 3) * x ^ 3) atTop atTop :=
    hrat.atTop_mul_atTop₀ ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_id)
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [IInf_def]
  field_simp [hx.ne']

/-- Two-extrema structural property of `IInf p` matching Section 4 items `(i)`–`(iii)`. -/
@[ext]
structure TwoExtremaData (p : DMLParams) where
  /-- Left critical point (local maximum of `IInf p`). -/
  xMax : ℝ
  /-- Right critical point (local minimum of `IInf p`). -/
  xMin : ℝ
  /-- Ordering `xMax < xMin`. -/
  xMax_lt_xMin : xMax < xMin
  /-- First-derivative vanishing `IInfDeriv p xMax = 0`. -/
  deriv_xMax : IInfDeriv p xMax = 0
  /-- First-derivative vanishing `IInfDeriv p xMin = 0`. -/
  deriv_xMin : IInfDeriv p xMin = 0

/-- Strict convexity of `IInfDeriv p` implies `IInfDeriv p x < 0` on `(x_max, x_min)`. -/
theorem TwoExtremaData.IInfDeriv_neg_between {p : DMLParams} (hp : p.Positive)
    (e : TwoExtremaData p) {x : ℝ} (hx : x ∈ Ioo e.xMax e.xMin) :
    IInfDeriv p x < 0 := by
  have hconv := strictConvex_IInfDeriv hp
  have hpos : e.xMax < e.xMin := e.xMax_lt_xMin
  set t : ℝ := (e.xMin - x) / (e.xMin - e.xMax)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hx.2) (sub_pos.mpr hpos)
  have ht1 : 0 < 1 - t := by
    rw [show 1 - t = (x - e.xMax) / (e.xMin - e.xMax) by
      dsimp [t]; field_simp [(sub_pos.mpr hpos).ne']; ring]
    exact div_pos (sub_pos.mpr hx.1) (sub_pos.mpr hpos)
  have hsum : t + (1 - t) = 1 := by ring
  have hcomb : t * e.xMax + (1 - t) * e.xMin = x := by
    dsimp [t]
    field_simp [(sub_pos.mpr hpos).ne']
    ring
  have hlt := hconv.2 (mem_univ e.xMax) (mem_univ e.xMin) hpos.ne ht0 ht1 hsum
  simp only [smul_eq_mul, hcomb, e.deriv_xMax, e.deriv_xMin, mul_zero, add_zero] at hlt
  exact hlt

/-- Strict convexity of `IInfDeriv p` implies `IInfDeriv p x > 0` for `x < x_max`. -/
theorem TwoExtremaData.IInfDeriv_pos_left {p : DMLParams} (hp : p.Positive)
    (e : TwoExtremaData p) {x : ℝ} (hx : x < e.xMax) :
    0 < IInfDeriv p x := by
  have hconv := strictConvex_IInfDeriv hp
  set t : ℝ := (e.xMin - e.xMax) / (e.xMin - x)
  have hx_lt_min : x < e.xMin := hx.trans e.xMax_lt_xMin
  have ht0 : 0 < t := div_pos (sub_pos.mpr e.xMax_lt_xMin) (sub_pos.mpr hx_lt_min)
  have ht1 : 0 < 1 - t := by
    rw [show 1 - t = (e.xMax - x) / (e.xMin - x) by
      dsimp [t]; field_simp [(sub_pos.mpr hx_lt_min).ne']; ring]
    exact div_pos (sub_pos.mpr hx) (sub_pos.mpr hx_lt_min)
  have hsum : t + (1 - t) = 1 := by ring
  have hcomb : t * x + (1 - t) * e.xMin = e.xMax := by
    dsimp [t]
    field_simp [(sub_pos.mpr hx_lt_min).ne']
    ring
  have hlt := hconv.2 (mem_univ x) (mem_univ e.xMin) hx_lt_min.ne ht0 ht1 hsum
  simp only [smul_eq_mul, hcomb, e.deriv_xMax, e.deriv_xMin, mul_zero, add_zero] at hlt
  by_contra hle
  have hle' : IInfDeriv p x ≤ 0 := not_lt.mp hle
  nlinarith

/-- Strict convexity of `IInfDeriv p` implies `IInfDeriv p x > 0` for `x_min < x`. -/
theorem TwoExtremaData.IInfDeriv_pos_right {p : DMLParams} (hp : p.Positive)
    (e : TwoExtremaData p) {x : ℝ} (hx : e.xMin < x) :
    0 < IInfDeriv p x := by
  have hconv := strictConvex_IInfDeriv hp
  have hmax_lt_x : e.xMax < x := e.xMax_lt_xMin.trans hx
  set t : ℝ := (x - e.xMin) / (x - e.xMax)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hx) (sub_pos.mpr hmax_lt_x)
  have ht1 : 0 < 1 - t := by
    rw [show 1 - t = (e.xMin - e.xMax) / (x - e.xMax) by
      dsimp [t]; field_simp [(sub_pos.mpr hmax_lt_x).ne']; ring]
    exact div_pos (sub_pos.mpr e.xMax_lt_xMin) (sub_pos.mpr hmax_lt_x)
  have hsum : t + (1 - t) = 1 := by ring
  have hcomb : t * e.xMax + (1 - t) * x = e.xMin := by
    dsimp [t]
    field_simp [(sub_pos.mpr hmax_lt_x).ne']
    ring
  have hlt := hconv.2 (mem_univ e.xMax) (mem_univ x) hmax_lt_x.ne ht0 ht1 hsum
  simp only [smul_eq_mul, hcomb, e.deriv_xMax, e.deriv_xMin, mul_zero] at hlt
  by_contra hle
  have hle' : IInfDeriv p x ≤ 0 := not_lt.mp hle
  nlinarith

/-- `IInf p` is strictly increasing on the left outer branch `(-∞, x_max]`. -/
theorem TwoExtremaData.strictMonoOn_IInf_left {p : DMLParams} (hp : p.Positive)
    (e : TwoExtremaData p) : StrictMonoOn (IInf p) (Iic e.xMax) :=
  strictMonoOn_of_deriv_pos (convex_Iic _) (continuous_IInf p).continuousOn fun x hx ↦ by
    rw [deriv_IInf]
    rw [interior_Iic] at hx
    exact e.IInfDeriv_pos_left hp hx

/-- `IInf p` is strictly decreasing on the middle branch `[x_max, x_min]`. -/
theorem TwoExtremaData.strictAntiOn_IInf_middle {p : DMLParams} (hp : p.Positive)
    (e : TwoExtremaData p) : StrictAntiOn (IInf p) (Icc e.xMax e.xMin) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_IInf p).continuousOn fun x hx ↦ by
    rw [deriv_IInf]
    rw [interior_Icc] at hx
    exact e.IInfDeriv_neg_between hp hx

/-- `IInf p` is strictly increasing on the right outer branch `[x_min, +∞)`. -/
theorem TwoExtremaData.strictMonoOn_IInf_right {p : DMLParams} (hp : p.Positive)
    (e : TwoExtremaData p) : StrictMonoOn (IInf p) (Ici e.xMin) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) (continuous_IInf p).continuousOn fun x hx ↦ by
    rw [deriv_IInf]
    rw [interior_Ici] at hx
    exact e.IInfDeriv_pos_right hp hx

/-- Strict ordering `IInf p e.xMin < IInf p e.xMax` between the minimum and maximum values. -/
theorem TwoExtremaData.IMin_lt_IMax {p : DMLParams} (hp : p.Positive) (e : TwoExtremaData p) :
    IInf p e.xMin < IInf p e.xMax :=
  e.strictAntiOn_IInf_middle hp ⟨le_rfl, e.xMax_lt_xMin.le⟩ ⟨e.xMax_lt_xMin.le, le_rfl⟩
    e.xMax_lt_xMin

/-- Trichotomy on the equilibrium count `u : Fin 2 → ℝ` of `\eqref{eq:DML_2D}` (`1`, `2`, or `3`
equilibria) according to `I` relative to `I_min = IInf p e.xMin` and `I_max = IInf p e.xMax`. -/
theorem TwoExtremaData.eq2D_branch_trichotomy {p : DMLParams} (hp : p.Positive)
    (e : TwoExtremaData p) (I : ℝ) :
    (I < IInf p e.xMin → ∃! u : Fin 2 → ℝ, IsEq2D p I u) ∧
    (IInf p e.xMax < I → ∃! u : Fin 2 → ℝ, IsEq2D p I u) ∧
    (I = IInf p e.xMin → ∃ u₁ u₂ : Fin 2 → ℝ, u₁ ≠ u₂ ∧
      {u : Fin 2 → ℝ | IsEq2D p I u} = {u₁, u₂}) ∧
    (I = IInf p e.xMax → ∃ u₁ u₂ : Fin 2 → ℝ, u₁ ≠ u₂ ∧
      {u : Fin 2 → ℝ | IsEq2D p I u} = {u₁, u₂}) ∧
    (I ∈ Ioo (IInf p e.xMin) (IInf p e.xMax) → ∃ u₁ u₂ u₃ : Fin 2 → ℝ,
      u₁ 0 < e.xMax ∧ e.xMax < u₂ 0 ∧ u₂ 0 < e.xMin ∧ e.xMin < u₃ 0 ∧
      {u : Fin 2 → ℝ | IsEq2D p I u} = {u₁, u₂, u₃}) := by
  have hγ : p.γ ≠ 0 := hp.2.2.ne'
  have hL := e.strictMonoOn_IInf_left hp
  have hM := e.strictAntiOn_IInf_middle hp
  have hR := e.strictMonoOn_IInf_right hp
  have hmin_lt_max : IInf p e.xMin < IInf p e.xMax := e.IMin_lt_IMax hp
  have hbot := tendsto_IInf_atBot hp
  have htop := tendsto_IInf_atTop hp
  have exL : ∀ y ≤ IInf p e.xMax, ∃ x ≤ e.xMax, IInf p x = y := fun y hy ↦ by
    obtain ⟨a, ha, ha_le⟩ := ((hbot.eventually (eventually_le_atBot y)).and
      (eventually_le_atBot e.xMax)).exists
    obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc ha_le
      (continuous_IInf p).continuousOn ⟨ha, hy⟩
    exact ⟨x, hxIcc.2, hfx⟩
  have exR : ∀ y ≥ IInf p e.xMin, ∃ x ≥ e.xMin, IInf p x = y := fun y hy ↦ by
    obtain ⟨b, hb, hb_ge⟩ := ((htop.eventually (eventually_ge_atTop y)).and
      (eventually_ge_atTop e.xMin)).exists
    obtain ⟨x, hxIcc, hfx⟩ := intermediate_value_Icc hb_ge
      (continuous_IInf p).continuousOn ⟨hy, hb⟩
    exact ⟨x, hxIcc.1, hfx⟩
  have lift : ∀ u v : Fin 2 → ℝ, IsEq2D p I u → IsEq2D p I v → u 0 = v 0 → u = v := by
    intro u v hu hv h0
    rw [isEq2D_iff_IInf hγ] at hu hv
    ext i
    fin_cases i
    · exact h0
    · change u 1 = v 1
      rw [hu.1, hv.1, h0]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hlt
    obtain ⟨x₀, hx₀_le, hx₀_eq⟩ := exL I (by linarith)
    refine ⟨![x₀, yInf p x₀], (isEq2D_iff_IInf hγ I _).mpr ⟨rfl, hx₀_eq⟩, fun u hu ↦ ?_⟩
    have hu' := (isEq2D_iff_IInf hγ I u).mp hu
    apply lift u ![x₀, yInf p x₀] hu ((isEq2D_iff_IInf hγ I _).mpr ⟨rfl, hx₀_eq⟩)
    rcases le_or_gt (u 0) e.xMax with h1 | h1
    · exact hL.injOn h1 hx₀_le (hu'.2.trans hx₀_eq.symm)
    · rcases le_or_gt (u 0) e.xMin with h2 | h2
      · have hle : IInf p e.xMin ≤ IInf p (u 0) :=
          hM.antitoneOn ⟨h1.le, h2⟩ ⟨e.xMax_lt_xMin.le, le_rfl⟩ h2
        linarith [hu'.2]
      · have hlt' : IInf p e.xMin < IInf p (u 0) :=
          hR (mem_Ici.mpr le_rfl) (mem_Ici.mpr h2.le) h2
        linarith [hu'.2]
  · intro hgt
    obtain ⟨x₀, hx₀_ge, hx₀_eq⟩ := exR I (by linarith)
    refine ⟨![x₀, yInf p x₀], (isEq2D_iff_IInf hγ I _).mpr ⟨rfl, hx₀_eq⟩, fun u hu ↦ ?_⟩
    have hu' := (isEq2D_iff_IInf hγ I u).mp hu
    apply lift u ![x₀, yInf p x₀] hu ((isEq2D_iff_IInf hγ I _).mpr ⟨rfl, hx₀_eq⟩)
    rcases le_or_gt e.xMin (u 0) with h1 | h1
    · exact hR.injOn h1 hx₀_ge (hu'.2.trans hx₀_eq.symm)
    · rcases le_or_gt e.xMax (u 0) with h2 | h2
      · have hle : IInf p (u 0) ≤ IInf p e.xMax :=
          hM.antitoneOn ⟨le_rfl, e.xMax_lt_xMin.le⟩ ⟨h2, h1.le⟩ h2
        linarith [hu'.2]
      · have hlt' : IInf p (u 0) < IInf p e.xMax :=
          hL (mem_Iic.mpr h2.le) (mem_Iic.mpr le_rfl) h2
        linarith [hu'.2]
  · intro heq
    obtain ⟨x₁, hx₁_le, hx₁_eq⟩ := exL I (by linarith)
    have hx₁_lt : x₁ < e.xMax := lt_of_le_of_ne hx₁_le fun h ↦ by linarith [h ▸ hx₁_eq]
    refine ⟨![x₁, yInf p x₁], ![e.xMin, yInf p e.xMin], fun h ↦ ?_, ?_⟩
    · have h0 := congrFun h 0
      simp only [Matrix.cons_val_zero] at h0
      linarith [e.xMax_lt_xMin]
    · ext u
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, isEq2D_iff_IInf hγ]
      constructor
      · rintro ⟨hy, hI⟩
        rcases le_or_gt (u 0) e.xMax with h1 | h1
        · left
          apply lift u ![x₁, yInf p x₁] ((isEq2D_iff_IInf hγ I u).mpr ⟨hy, hI⟩)
            ((isEq2D_iff_IInf hγ I _).mpr ⟨rfl, hx₁_eq⟩)
          exact hL.injOn h1 hx₁_le (hI.trans hx₁_eq.symm)
        · rcases lt_trichotomy (u 0) e.xMin with h2 | h2 | h2
          · have hlt' : IInf p e.xMin < IInf p (u 0) :=
              hM ⟨h1.le, h2.le⟩ ⟨e.xMax_lt_xMin.le, le_rfl⟩ h2
            linarith
          · right
            exact lift u ![e.xMin, yInf p e.xMin] ((isEq2D_iff_IInf hγ I u).mpr ⟨hy, hI⟩)
              ((isEq2D_iff_IInf hγ I _).mpr ⟨rfl, heq.symm⟩) h2
          · have hlt' : IInf p e.xMin < IInf p (u 0) :=
              hR (mem_Ici.mpr le_rfl) (mem_Ici.mpr h2.le) h2
            linarith
      · rintro (rfl | rfl)
        · exact ⟨rfl, hx₁_eq⟩
        · exact ⟨rfl, heq.symm⟩
  · intro heq
    obtain ⟨x₂, hx₂_ge, hx₂_eq⟩ := exR I (by linarith)
    have hx₂_gt : e.xMin < x₂ := lt_of_le_of_ne hx₂_ge fun h ↦ by linarith [h ▸ hx₂_eq]
    refine ⟨![e.xMax, yInf p e.xMax], ![x₂, yInf p x₂], fun h ↦ ?_, ?_⟩
    · have h0 := congrFun h 0
      simp only [Matrix.cons_val_zero] at h0
      linarith [e.xMax_lt_xMin]
    · ext u
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, isEq2D_iff_IInf hγ]
      constructor
      · rintro ⟨hy, hI⟩
        rcases lt_trichotomy (u 0) e.xMax with h1 | h1 | h1
        · have hlt' : IInf p (u 0) < IInf p e.xMax :=
            hL (mem_Iic.mpr h1.le) (mem_Iic.mpr le_rfl) h1
          linarith
        · left
          exact lift u ![e.xMax, yInf p e.xMax] ((isEq2D_iff_IInf hγ I u).mpr ⟨hy, hI⟩)
            ((isEq2D_iff_IInf hγ I _).mpr ⟨rfl, heq.symm⟩) h1
        · rcases le_or_gt (u 0) e.xMin with h2 | h2
          · have hlt' : IInf p (u 0) < IInf p e.xMax :=
              hM ⟨le_rfl, e.xMax_lt_xMin.le⟩ ⟨h1.le, h2⟩ h1
            linarith
          · right
            apply lift u ![x₂, yInf p x₂] ((isEq2D_iff_IInf hγ I u).mpr ⟨hy, hI⟩)
              ((isEq2D_iff_IInf hγ I _).mpr ⟨rfl, hx₂_eq⟩)
            exact hR.injOn h2.le hx₂_ge (hI.trans hx₂_eq.symm)
      · rintro (rfl | rfl)
        · exact ⟨rfl, heq.symm⟩
        · exact ⟨rfl, hx₂_eq⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨x₁, hx₁_le, hx₁_eq⟩ := exL I hhi.le
    have hx₁_lt : x₁ < e.xMax := lt_of_le_of_ne hx₁_le fun h ↦ by linarith [h ▸ hx₁_eq]
    obtain ⟨x₂, hx₂_Icc, hx₂_eq⟩ := intermediate_value_Icc' e.xMax_lt_xMin.le
      (continuous_IInf p).continuousOn ⟨hlo.le, hhi.le⟩
    have hx₂_Ioo : x₂ ∈ Ioo e.xMax e.xMin :=
      ⟨lt_of_le_of_ne hx₂_Icc.1 fun h ↦ by linarith [h ▸ hx₂_eq],
       lt_of_le_of_ne hx₂_Icc.2 fun h ↦ by linarith [h ▸ hx₂_eq]⟩
    obtain ⟨x₃, hx₃_ge, hx₃_eq⟩ := exR I hlo.le
    have hx₃_gt : e.xMin < x₃ := lt_of_le_of_ne hx₃_ge fun h ↦ by linarith [h ▸ hx₃_eq]
    refine ⟨![x₁, yInf p x₁], ![x₂, yInf p x₂], ![x₃, yInf p x₃],
      hx₁_lt, hx₂_Ioo.1, hx₂_Ioo.2, hx₃_gt, ?_⟩
    ext u
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, isEq2D_iff_IInf hγ]
    constructor
    · rintro ⟨hy, hI⟩
      rcases le_or_gt (u 0) e.xMax with h1 | h1
      · left
        exact lift u ![x₁, yInf p x₁] ((isEq2D_iff_IInf hγ I u).mpr ⟨hy, hI⟩)
          ((isEq2D_iff_IInf hγ I _).mpr ⟨rfl, hx₁_eq⟩)
          (hL.injOn h1 hx₁_le (hI.trans hx₁_eq.symm))
      · rcases le_or_gt (u 0) e.xMin with h2 | h2
        · right; left
          exact lift u ![x₂, yInf p x₂] ((isEq2D_iff_IInf hγ I u).mpr ⟨hy, hI⟩)
            ((isEq2D_iff_IInf hγ I _).mpr ⟨rfl, hx₂_eq⟩)
            (hM.injOn ⟨h1.le, h2⟩ hx₂_Icc (hI.trans hx₂_eq.symm))
        · right; right
          exact lift u ![x₃, yInf p x₃] ((isEq2D_iff_IInf hγ I u).mpr ⟨hy, hI⟩)
            ((isEq2D_iff_IInf hγ I _).mpr ⟨rfl, hx₃_eq⟩)
            (hR.injOn h2.le hx₃_ge (hI.trans hx₃_eq.symm))
    · rintro (rfl | rfl | rfl)
      · exact ⟨rfl, hx₁_eq⟩
      · exact ⟨rfl, hx₂_eq⟩
      · exact ⟨rfl, hx₃_eq⟩

end NullclineCalculus

/-! ### 2. Repaired Stability, Saddle, Saddle-Node, and Critical Order Theorems -/

section StabilityAndBifurcations

/-- Exact critical fractional order `β*(x*)` for the 2D single-cell system (`\eqref{eq:betaStar}`).
-/
noncomputable def betaStar2D (p : DMLParams) (x : ℝ) : ℝ :=
  matignonCriticalOrder (tau2D p x) (delta2D p x)

/-- Explicit defining formula for `betaStar2D`. -/
theorem betaStar2D_def (p : DMLParams) (x : ℝ) :
    betaStar2D p x = matignonCriticalOrder (tau2D p x) (delta2D p x) := by rfl

/-- Explicit algebraic formula `\eqref{eq:betaStar}` for `betaStar2D`. -/
theorem betaStar2D_eq (p : DMLParams) (x : ℝ) :
    betaStar2D p x =
      (2 / Real.pi) * Real.arccos
        (min 1 ((-p.γ + x * (2 - 3 * x)) /
          (2 * Real.sqrt (p.α * p.A * Real.exp (p.α * x) - p.γ * x * (2 - 3 * x))))) := by
  rw [betaStar2D, matignonCriticalOrder_def, tau2D_def, delta2D_def]
  have h1 : x * (2 - 3 * x) - p.γ = -p.γ + x * (2 - 3 * x) := by ring
  have h2 : -p.γ * (x * (2 - 3 * x)) + p.α * p.A * Real.exp (p.α * x) =
      p.α * p.A * Real.exp (p.α * x) - p.γ * x * (2 - 3 * x) := by ring
  rw [h1, h2]

/-- **Repaired Theorem `thm:EqStab2D` (`main.tex:312-324`)**: an equilibrium `(x*, y*)` of
`\eqref{eq:DML_2D}` is linearly Matignon-stable of order `β ∈ [0, 1]` if and only if
`delta2D p x* > 0` and `tau2D p x* < 2 √(delta2D p x*) cos (β π / 2)` (replacing the typo
`τ(x*) > 0` and flipped-sign radicand `-γ - x*(2-3x*)` in the printed theorem). -/
theorem eqStab2D_iff {p : DMLParams} {β : ℝ} (hβ : β ∈ Set.Icc 0 1) (x : ℝ) :
    (dml2DJacobian p x).IsMatignonStable β ↔
      0 < delta2D p x ∧ tau2D p x < 2 * Real.sqrt (delta2D p x) * Real.cos (β * Real.pi / 2) := by
  rw [Matrix.isMatignonStable_fin_two_iff (dml2DJacobian p x) hβ, trace_dml2DJacobian,
    det_dml2DJacobian]

/-- Sufficient Matignon stability criterion matching the positive-trace Hopf regime of
`thm:EqStab2D` (when `0 < tau2D p x` and `tau2D p x < 2 √(delta2D p x) cos (β π / 2)`). -/
theorem isMatignonStable_of_tau_pos_of_lt_two_sqrt_delta_cos {p : DMLParams} {β : ℝ}
    (hβ : β ∈ Set.Icc 0 1) {x : ℝ} (hτ : 0 < tau2D p x)
    (hlt : tau2D p x < 2 * Real.sqrt (delta2D p x) * Real.cos (β * Real.pi / 2)) :
    (dml2DJacobian p x).IsMatignonStable β := by
  have hcos : 0 ≤ Real.cos (β * Real.pi / 2) :=
    Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [div_nonneg (mul_nonneg hβ.1 Real.pi_pos.le) zero_le_two, Real.pi_pos],
       by nlinarith [hβ.2, Real.pi_pos]⟩
  have hsqrt_pos : 0 < Real.sqrt (delta2D p x) := by
    by_contra hle
    have h0 : Real.sqrt (delta2D p x) = 0 :=
      le_antisymm (not_lt.mp hle) (Real.sqrt_nonneg _)
    rw [h0] at hlt
    have hnn : 0 ≤ (2 : ℝ) * 0 * Real.cos (β * Real.pi / 2) := by simp
    linarith [hτ, hlt, hnn]
  have hδ : 0 < delta2D p x := Real.sqrt_pos.mp hsqrt_pos
  exact (eqStab2D_iff hβ x).mpr ⟨hδ, hlt⟩

/-- **Integer-order (`β = 1`) nonlinear asymptotic stability bridge**: when `tau2D p x* < 0` and
`0 < delta2D p x*`, `(x*, y*)` is locally asymptotically stable for the full nonlinear vector field
`dml2DField p I`. -/
theorem isLocallyAsymptoticallyStable_dml2DField {p : DMLParams} {I : ℝ} {u : Fin 2 → ℝ}
    (heq : IsEq2D p I u) (hτ : tau2D p (u 0) < 0) (hδ : 0 < delta2D p (u 0)) :
    ODE.IsLocallyAsymptoticallyStable (dml2DField p I) u :=
  ODE.isLocallyAsymptoticallyStable_finTwo_of_hasFDerivAt_hurwitz heq
    (hasFDerivAt_dml2DField p I u)
    (by simpa [trace_dml2DJacobian] using hτ)
    (by simpa [det_dml2DJacobian] using hδ)

/-- **Repaired Theorem `thm:EqUnstab2D` (`main.tex:326-337`)**: on the middle decreasing branch
`x* ∈ (x_max, x_min)` (with `I = IInf p x* ∈ (I_min, I_max)`), `IInfDeriv p x* < 0`, so
`delta2D p x* < 0` and `(x*, y*)` is a Matignon saddle for all `β ∈ (0, 1]`, and at `β = 1`
is nonlinearly Lyapunov-unstable for `dml2DField p I`. -/
theorem eqUnstab2D_middle_branch {p : DMLParams} (hp : p.Positive) (e : TwoExtremaData p)
    {I : ℝ} {u : Fin 2 → ℝ} (heq : IsEq2D p I u) (hmid : u 0 ∈ Ioo e.xMax e.xMin) :
    IInfDeriv p (u 0) < 0 ∧ delta2D p (u 0) < 0 ∧
      (∀ β > 0, (dml2DJacobian p (u 0)).IsMatignonSaddle β ∧
        ¬ (dml2DJacobian p (u 0)).IsMatignonStable β) ∧
      ¬ ODE.IsLyapunovStable (dml2DField p I) u := by
  have hd_neg : IInfDeriv p (u 0) < 0 := e.IInfDeriv_neg_between hp hmid
  have hδ_neg : delta2D p (u 0) < 0 := (delta2D_neg_iff_IInfDeriv_neg hp.2.2 (u 0)).mpr hd_neg
  have hc1 : ContDiffAt ℝ 1 (dml2DField p I) u := by
    have hpi : ContDiff ℝ 1 (fun v : Fin 2 → ℝ ↦ fun i : Fin 2 ↦ dml2DField p I v i) := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · change ContDiff ℝ 1 (fun v : Fin 2 → ℝ ↦ dml2DField p I v 0)
        simp only [dml2DField_zero]; fun_prop
      · change ContDiff ℝ 1 (fun v : Fin 2 → ℝ ↦ dml2DField p I v 1)
        simp only [dml2DField_one]; fun_prop
    exact hpi.contDiffAt
  have hdet_neg : (dml2DJacobian p (u 0)).det < 0 := by rwa [det_dml2DJacobian]
  refine ⟨hd_neg, hδ_neg, fun β hβ ↦ ?_, ?_⟩
  · have hsad := Matrix.isMatignonSaddle_fin_two_of_det_neg hdet_neg hβ
    exact ⟨hsad, hsad.not_isMatignonStable⟩
  · exact ODE.not_isLyapunovStable_finTwo_of_contDiffAt_det_neg heq hc1
      (hasFDerivAt_dml2DField p I u) hdet_neg

/-- **Theorem `thm:saddleNode` (`main.tex:341-348`)**: at the turning points `x₀ = e.xMax`
(`I = I_max`) or `x₀ = e.xMin` (`I = I_min`), `IInfDeriv p x₀ = 0`, `delta2D p x₀ = 0`,
Matignon stability fails for every `β ≥ 0`, and `dml2D` undergoes a genuine `C^∞` saddle-node
fold bifurcation in `(-I, x)`. -/
theorem saddleNode2D_at_extremum {p : DMLParams} (hp : p.Positive) (e : TwoExtremaData p)
    {x₀ : ℝ} (hx₀ : x₀ = e.xMax ∨ x₀ = e.xMin) :
    let I₀ : ℝ := IInf p x₀
    IInfDeriv p x₀ = 0 ∧ delta2D p x₀ = 0 ∧
      (∀ β ≥ 0, ¬ (dml2DJacobian p x₀).IsMatignonStable β) ∧
      ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ ICurve : ℝ → ℝ,
        ContDiffOn ℝ 2 ICurve (Ioo (x₀ - ε) (x₀ + ε)) ∧ ICurve x₀ = I₀ ∧
        (∀ I ∈ Ioo (I₀ - η) (I₀ + η), ∀ x ∈ Ioo (x₀ - ε) (x₀ + ε),
          IsEq2D p I ![x, yInf p x] ↔ I = ICurve x) ∧
        deriv ICurve x₀ = 0 ∧ deriv (deriv ICurve) x₀ ≠ 0 := by
  intro I₀
  have hd0 : IInfDeriv p x₀ = 0 := by
    rcases hx₀ with rfl | rfl
    · exact e.deriv_xMax
    · exact e.deriv_xMin
  have hδ0 : delta2D p x₀ = 0 := (delta2D_eq_zero_iff_IInfDeriv_eq_zero hp.2.2.ne' x₀).mpr hd0
  have hnot_stab : ∀ β ≥ 0, ¬ (dml2DJacobian p x₀).IsMatignonStable β := fun β hβ ↦
    Matrix.not_isMatignonStable_of_det_eq_zero hβ (by simpa [det_dml2DJacobian] using hδ0)
  let f : ℝ × ℝ → ℝ := fun q ↦ IInf p q.2 - q.1
  have hΩ : IsOpen (univ : Set (ℝ × ℝ)) := isOpen_univ
  have hf_cd : ContDiffOn ℝ (2 : ℕ∞) f univ := by
    have hcont : ContDiff ℝ (⊤ : ℕ∞) f :=
      ((contDiff_IInf p).comp contDiff_snd).sub contDiff_fst
    exact (hcont.of_le (mod_cast (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffOn
  have hf0 : f (I₀, x₀) = 0 := sub_self (IInf p x₀)
  have hfx0 : deriv (fun x ↦ f (I₀, x)) x₀ = 0 := by
    have hd : HasDerivAt (fun x ↦ f (I₀, x)) (IInfDeriv p x₀) x₀ :=
      (hasDerivAt_IInf p x₀).sub_const I₀
    rw [hd.deriv, hd0]
  have hfμ : deriv (fun μ ↦ f (μ, x₀)) I₀ ≠ 0 := by
    have hd : HasDerivAt (fun μ ↦ f (μ, x₀)) (-1) I₀ := by
      simpa using (hasDerivAt_const I₀ (IInf p x₀)).fun_sub (hasDerivAt_id I₀)
    rw [hd.deriv]
    norm_num
  have hI2_ne : IInfDeriv2 p x₀ ≠ 0 := by
    rcases hx₀ with rfl | rfl
    · have hzero : IInfDeriv2 p e.xMax < 0 := by
        by_contra hge
        have hge' : 0 ≤ IInfDeriv2 p e.xMax := not_lt.mp hge
        have hpos_int : ∀ x ∈ Ioo e.xMax e.xMin, 0 < IInfDeriv2 p x := fun x hx ↦
          lt_of_le_of_lt hge' (strictMono_IInfDeriv2 hp hx.1)
        have hm : StrictMonoOn (IInfDeriv p) (Icc e.xMax e.xMin) :=
          strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_IInfDeriv p).continuousOn
            fun x hx ↦ by
              rw [(hasDerivAt_IInfDeriv p x).deriv]
              rw [interior_Icc] at hx
              exact hpos_int x hx
        have hlt := hm ⟨le_rfl, e.xMax_lt_xMin.le⟩ ⟨e.xMax_lt_xMin.le, le_rfl⟩ e.xMax_lt_xMin
        linarith [e.deriv_xMax, e.deriv_xMin]
      exact hzero.ne
    · have hpos : 0 < IInfDeriv2 p e.xMin := by
        by_contra hle
        have hle' : IInfDeriv2 p e.xMin ≤ 0 := not_lt.mp hle
        have hneg_int : ∀ x ∈ Ioo e.xMax e.xMin, IInfDeriv2 p x < 0 := fun x hx ↦
          lt_of_lt_of_le (strictMono_IInfDeriv2 hp hx.2) hle'
        have ha : StrictAntiOn (IInfDeriv p) (Icc e.xMax e.xMin) :=
          strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_IInfDeriv p).continuousOn
            fun x hx ↦ by
              rw [(hasDerivAt_IInfDeriv p x).deriv]
              rw [interior_Icc] at hx
              exact hneg_int x hx
        have hlt := ha ⟨le_rfl, e.xMax_lt_xMin.le⟩ ⟨e.xMax_lt_xMin.le, le_rfl⟩ e.xMax_lt_xMin
        linarith [e.deriv_xMax, e.deriv_xMin]
      exact hpos.ne'
  have hfxx : deriv (deriv (fun x ↦ f (I₀, x))) x₀ ≠ 0 := by
    have hfn : deriv (fun x ↦ f (I₀, x)) = IInfDeriv p := funext fun x ↦
      ((hasDerivAt_IInf p x).sub_const I₀).deriv
    rw [hfn, deriv_IInfDeriv]
    exact hI2_ne
  obtain ⟨ε, hε, η, hη, _, ICurve, hIC, hIC0, _, hiff, hd1, _, hd2_ne, _⟩ :=
    Bifurcation.exists_saddleNode_branch hΩ (mem_univ _) le_rfl hf_cd hf0 hfx0 hfμ hfxx
  refine ⟨hd0, hδ0, hnot_stab, ε, hε, η, hη, ICurve, hIC, hIC0, fun I hI x hx ↦ ?_, hd1, hd2_ne⟩
  rw [isEq2D_iff_IInf hp.2.2.ne']
  have heq_f := hiff I hI x hx
  simp only [f, sub_eq_zero] at heq_f
  have k0 : (![x, yInf p x] : Fin 2 → ℝ) 0 = x := rfl
  have k1 : (![x, yInf p x] : Fin 2 → ℝ) 1 = yInf p x := rfl
  simp only [k0, k1, true_and]
  exact heq_f

/-- **Theorem `thm:betaStar2D` (`main.tex:352-375`, `\eqref{eq:betaStar}`)**: whenever
`0 < delta2D p x*` (in particular for equilibria on the outer branches `I < I_min` or `I > I_max`),
1. if `tau2D p x* < 0`, `(x*, y*)` is Matignon-stable for every `β ∈ (0, 1]`;
2. if `0 ≤ tau2D p x*`, `(x*, y*)` is Matignon-stable at `β ∈ (0, 1]` if and only if
   `β < betaStar2D p x*` (note: at `tau2D p x* = 0`, `betaStar2D = 1`, so stability holds iff
   `β < 1`, i.e., `β ∈ (0, 1)`). -/
theorem betaStar2D_classification {p : DMLParams} {x : ℝ} (hδ : 0 < delta2D p x) :
    (tau2D p x < 0 → ∀ β ∈ Set.Ioc 0 1, (dml2DJacobian p x).IsMatignonStable β) ∧
    (0 ≤ tau2D p x →
      betaStar2D p x ≤ 1 ∧
      ∀ β ∈ Set.Ioc 0 1, (dml2DJacobian p x).IsMatignonStable β ↔ β < betaStar2D p x) := by
  constructor
  · intro hτ β hβ
    exact Matrix.isMatignonStable_fin_two_of_trace_neg_of_det_pos
      (by simpa [det_dml2DJacobian] using hδ) (by simpa [trace_dml2DJacobian] using hτ)
      ⟨hβ.1.le, hβ.2⟩
  · intro hτ
    refine ⟨?_, fun β hβ ↦ ?_⟩
    · rw [betaStar2D]
      exact Matrix.matignonCriticalOrder_le_one_of_nonneg hτ (delta2D p x)
    · rw [betaStar2D, ← trace_dml2DJacobian p x, ← det_dml2DJacobian p x]
      exact Matrix.isMatignonStable_fin_two_iff_lt_criticalOrder (dml2DJacobian p x) hβ
        (by simpa [det_dml2DJacobian] using hδ)

/-- Outer-branch hypothesis (`I < IInf p e.xMin ∨ IInf p e.xMax < I`) implies `0 < delta2D p (u 0)`
at any equilibrium `IsEq2D p I u`, discharging `betaStar2D_classification`. -/
theorem delta2D_pos_of_eq2D_outer {p : DMLParams} (hp : p.Positive) (e : TwoExtremaData p)
    {I : ℝ} {u : Fin 2 → ℝ} (heq : IsEq2D p I u)
    (hI : I < IInf p e.xMin ∨ IInf p e.xMax < I) :
    0 < delta2D p (u 0) := by
  rw [isEq2D_iff_IInf hp.2.2.ne'] at heq
  rw [delta2D_pos_iff_IInfDeriv_pos hp.2.2]
  have hM := e.strictAntiOn_IInf_middle hp
  rcases hI with hlo | hhi
  · by_cases h1 : u 0 < e.xMax
    · exact e.IInfDeriv_pos_left hp h1
    · have h1' : e.xMax ≤ u 0 := not_lt.mp h1
      by_cases h2 : u 0 ≤ e.xMin
      · have : IInf p e.xMin ≤ IInf p (u 0) :=
          hM.antitoneOn ⟨h1', h2⟩ ⟨e.xMax_lt_xMin.le, le_rfl⟩ h2
        linarith [heq.2]
      · exact e.IInfDeriv_pos_right hp (not_le.mp h2)
  · by_cases h2 : e.xMin < u 0
    · exact e.IInfDeriv_pos_right hp h2
    · have h2' : u 0 ≤ e.xMin := not_lt.mp h2
      by_cases h1 : u 0 < e.xMax
      · have : IInf p (u 0) < IInf p e.xMax :=
          (e.strictMonoOn_IInf_left hp) (mem_Iic.mpr h1.le) (mem_Iic.mpr le_rfl) h1
        linarith [heq.2]
      · have hle : IInf p (u 0) ≤ IInf p e.xMax :=
          hM.antitoneOn ⟨le_rfl, e.xMax_lt_xMin.le⟩ ⟨not_lt.mp h1, h2'⟩ (not_lt.mp h1)
        linarith [heq.2]

/-- **Theorem `thm:betaStar2D` (`main.tex:352-375`) on outer branches**: at any equilibrium
`IsEq2D p I u` lying on `I < I_min` or `I > I_max` (`p.Positive`), `delta2D p (u 0) > 0`, so:
1. if `tau2D p (u 0) ≤ 0`, `dml2DJacobian p (u 0)` is Matignon-stable for all `β ∈ (0, 1)`;
2. if `tau2D p (u 0) < 0`, it is Matignon-stable for all `β ∈ (0, 1]` and `u` is nonlinearly
   locally asymptotically stable for `dml2DField p I` at `β = 1`;
3. if `0 ≤ tau2D p (u 0)`, `betaStar2D p (u 0) ≤ 1` and stability on `(0, 1]` holds iff
   `β < betaStar2D p (u 0)`. -/
theorem betaStar2D_outer_branch {p : DMLParams} (hp : p.Positive) (e : TwoExtremaData p)
    {I : ℝ} {u : Fin 2 → ℝ} (heq : IsEq2D p I u)
    (hI : I < IInf p e.xMin ∨ IInf p e.xMax < I) :
    (tau2D p (u 0) ≤ 0 →
      ∀ β ∈ Set.Ioo (0 : ℝ) 1, (dml2DJacobian p (u 0)).IsMatignonStable β) ∧
    (tau2D p (u 0) < 0 →
      (∀ β ∈ Set.Ioc (0 : ℝ) 1, (dml2DJacobian p (u 0)).IsMatignonStable β) ∧
      ODE.IsLocallyAsymptoticallyStable (dml2DField p I) u) ∧
    (0 ≤ tau2D p (u 0) →
      betaStar2D p (u 0) ≤ 1 ∧
      ∀ β ∈ Set.Ioc (0 : ℝ) 1,
        (dml2DJacobian p (u 0)).IsMatignonStable β ↔ β < betaStar2D p (u 0)) := by
  have hδ := delta2D_pos_of_eq2D_outer hp e heq hI
  have hcl := betaStar2D_classification hδ
  refine ⟨fun _ β hβ ↦ ?_, fun hτ ↦ ⟨hcl.1 hτ, ?_⟩, hcl.2⟩
  · rw [eqStab2D_iff ⟨hβ.1.le, hβ.2.le⟩]
    refine ⟨hδ, ?_⟩
    have hcos_pos : 0 < Real.cos (β * Real.pi / 2) :=
      Real.cos_pos_of_mem_Ioo
        ⟨by linarith [mul_pos hβ.1 Real.pi_pos, Real.pi_pos], by nlinarith [hβ.2, Real.pi_pos]⟩
    have hpos : 0 < 2 * Real.sqrt (delta2D p (u 0)) * Real.cos (β * Real.pi / 2) := by
      positivity
    linarith
  · exact isLocallyAsymptoticallyStable_dml2DField heq hτ hδ

/-- **Linearized Caputo trajectory decay (`\eqref{eq:linearization}`)**: when `β ∈ (0, 1)`,
`0 < delta2D p x`, and `tau2D p x < 2 √(delta2D p x) cos (β π / 2)`, every trajectory `y` of
`D^β y = (dml2DJacobian p x) y` satisfies `y t → 0` as `t → +∞` with `O((1 + t)^(-r))` decay
for every `r ∈ (0, β)`. -/
theorem isCaputoLinearSol_dml2DJacobian_tendsto_zero {p : DMLParams} {β x : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < delta2D p x)
    (hτ : tau2D p x < 2 * Real.sqrt (delta2D p x) * Real.cos (β * Real.pi / 2))
    {y : ℝ → Fin 2 → ℝ} (hy : (dml2DJacobian p x).IsCaputoLinearSol β 0 y) :
    Tendsto y atTop (𝓝 0) ∧
      ∀ r ∈ Set.Ioo (0 : ℝ) β, ∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ), ‖y t‖ ≤ C * (1 + t) ^ (-r) := by
  have hM : (dml2DJacobian p x).IsMatignonStable β :=
    (eqStab2D_iff ⟨hβ.1.le, hβ.2.le⟩ x).mpr ⟨hδ, hτ⟩
  refine ⟨hM.tendsto_atTop_zero hβ.1 hβ.2 hy, fun r hr ↦ ?_⟩
  obtain ⟨C, hC0, hCb⟩ := hM.exists_rpow_decay hβ.1 hβ.2 hr.1 hr.2 hy
  exact ⟨C, hC0, fun t ht ↦ by simpa only [sub_zero] using hCb t ht⟩

/-- **Linearized Caputo saddle blowup (`\eqref{eq:linearization}`)**: when `β ∈ (0, 1)` and
`delta2D p x < 0`, `dml2DJacobian p x` admits a positive eigenvalue `r > 0` whose causal
Mittag-Leffler eigenvector trajectory `y t = E_β(r t^β) • v` satisfies `y 0 ≠ 0`, solves the
linearized Caputo system on `[0, ∞)`, satisfies `‖y t‖ → +∞` as `t → +∞`, and does not converge
to `0`. -/
theorem exists_isCaputoLinearSol_dml2DJacobian_saddle_unbounded {p : DMLParams} {β x : ℝ}
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : delta2D p x < 0) :
    ∃ y : ℝ → Fin 2 → ℝ,
      y 0 ≠ 0 ∧ (dml2DJacobian p x).IsCaputoLinearSol β 0 y ∧
        Tendsto (fun t ↦ ‖y t‖) atTop atTop ∧ ¬ Tendsto y atTop (𝓝 0) := by
  have hdet_neg : (dml2DJacobian p x).det < 0 := by rwa [det_dml2DJacobian]
  have hdet_entries :
      (dml2DJacobian p x 0 0) * (dml2DJacobian p x 1 1) -
        (dml2DJacobian p x 0 1) * (dml2DJacobian p x 1 0) < 0 := by
    simpa [Matrix.det_fin_two] using hdet_neg
  obtain ⟨r, hr0, hr_root⟩ := ODE.exists_pos_of_isPlanarCharRoot_of_det_neg hdet_entries
  have hr_complex := ODE.isPlanarCharRoot_iff.mp hr_root
  have hr_real :
      r ^ 2 - (x * (2 - 3 * x) + -p.γ) * r + delta2D p x = 0 := by
    norm_cast at hr_complex
    have hdet_eq :
        (dml2DJacobian p x 0 0) * (dml2DJacobian p x 1 1) -
          (dml2DJacobian p x 0 1) * (dml2DJacobian p x 1 0) = delta2D p x := by
      simpa [Matrix.det_fin_two] using det_dml2DJacobian p x
    have htr_eq :
        dml2DJacobian p x 0 0 + dml2DJacobian p x 1 1 = x * (2 - 3 * x) + -p.γ := by
      rw [← Matrix.trace_fin_two, trace_dml2DJacobian, tau2D_def, sub_eq_add_neg]
    rwa [← htr_eq, ← hdet_eq]
  let v : Fin 2 → ℝ := ![1, x * (2 - 3 * x) - r]
  have hv0 : v ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [v] at h0
  have hmv : dml2DJacobian p x *ᵥ v = r • v := by
    ext i
    fin_cases i <;>
      simp [dml2DJacobian_def, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [delta2D_def] at hr_real
    linarith
  let y : ℝ → Fin 2 → ℝ := fun t ↦ Real.causalMittagLeffler β r 0 t • v
  have hy0 : y 0 ≠ 0 := by
    simpa [y, Real.causalMittagLeffler_same hβ.1] using hv0
  have hysol : (dml2DJacobian p x).IsCaputoLinearSol β 0 y :=
    Matrix.isCaputoLinearSol_smul_eigenvector hβ.1 hβ.2 hmv
  have htop : Tendsto (fun t ↦ ‖y t‖) atTop atTop :=
    Matrix.tendsto_norm_causalMittagLeffler_smul_atTop_of_pos hβ.1 hr0 hv0
  have hnot : ¬ Tendsto y atTop (𝓝 0) := by
    intro hzero
    have hnorm : Tendsto (fun t ↦ ‖y t‖) atTop (𝓝 0) := by
      rw [← norm_zero (E := Fin 2 → ℝ)]
      exact (continuous_norm.tendsto 0).comp hzero
    obtain ⟨t, ht_ge, ht_lt⟩ := ((htop.eventually (eventually_ge_atTop (1 : ℝ))).and
      (hnorm.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
    linarith
  exact ⟨y, hy0, hysol, htop, hnot⟩

end StabilityAndBifurcations

end Papers.arxiv_2502_17798
