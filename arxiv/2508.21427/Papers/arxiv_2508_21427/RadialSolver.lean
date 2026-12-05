module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Thein, Hendrik Ranocha,
   "Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
   Entropy-Stable Discontinuous Galerkin Methods", arXiv:2508.21427,
   https://arxiv.org/abs/2508.21427, DOI: https://doi.org/10.1016/j.jcp.2026.114959. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21427.ConservativeSystem
public import Papers.arxiv_2508_21427.RadialStateSpace

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The `RadSymS` Staggered Radial Solver and Admissibility Preservation

Formalization of the `RadSymS` staggered scheme (`lines 861–1101`, `Steps (I)–(IV)`,
Definition `\ref{eulerfunction}` / `\eqref{euler_solve}`, and stationary preservation) and
repair of positivity theorem `\label{apbp}` (`lines 1006–1037`) of Ferdinand Thein and Hendrik
Ranocha, *Computing Radially-Symmetric Solutions of the Ultra-Relativistic Euler Equations with
Entropy-Stable Discontinuous Galerkin Methods* (`arXiv:2508.21427`,
`manuscript_thein_ranocha_rev1.tex`).

## Main declarations

* **Discretization grid, `Euler` step, and `RadSymS` scheme**: `radDeltaT`, `radM`, `radDeltaX`,
  `radLambda`, `radDomain`, `one_le_radM`, `one_le_radLambda`, `radQtilde`, `radNu`,
  `radEulerA`, `radXi`, `eulerStep`, `radQtilde_lt_one_dim3`, `radQtilde_le_one_of_half_dx_le`,
  `not_radQtilde_lt_one_at_half_dx`, `not_abs_eulerStep_snd_lt_fst_small_x`,
  `strictMonoOn_radMomentumBalance`, `eulerStep_snd_root_eq`, `eulerStep_mem_radConsSet`,
  `radTimeNode`, `radSpatialNode`, `radStaggeredNode`, `radStaggeredNode_mem_radDomain`,
  `radSymsStep`, `radSymsState`, `radSymsState_mem_radConsSet`, `radSymsState_odd_zero_snd`,
  `radSymsState_grid_mem_radConsSet`, `eulerStep_stationary`, `radSymsState_stationary`.

## Source correspondence

* `manuscript_thein_ranocha_rev1.tex`, Section 4.2 (`lines 861–1101`), with 0-based indices
  `n_paper = n + 1` (`0 ≤ n ≤ 2 * N`), `j_paper = j + 1`:
  - `lines 861–880` (`items 1)–4)`): `radDeltaT`, `radM`, `radDeltaX`, `radLambda`, `radDomain`,
    `one_le_radM`, `one_le_radLambda`.
  - `lines 1006–1043` (Theorem `\label{apbp}`, Definition `\label{eulerfunction}`): `radQtilde`,
    `radNu`, `radEulerA`, `radXi`, `eulerStep`, `eulerStep_snd_root_eq`,
    `eulerStep_mem_radConsSet`.
  - `lines 1050–1101` (`Steps (I)–(IV)`, stationary remark): `radTimeNode`, `radSpatialNode`,
    `radStaggeredNode`, `radStaggeredNode_mem_radDomain`, `radSymsStep`, `radSymsState`,
    `radSymsState_mem_radConsSet`, `radSymsState_odd_zero_snd`, `eulerStep_stationary`,
    `radSymsState_stationary`.

## Formalization Notes

* `manuscript_thein_ranocha_rev1.tex` (`arXiv:2508.21427`), positivity theorem `\label{apbp}`
  (`lines 1006–1037`): assuming only `0 ≤ \overline{x}` (splitting on `0 < \overline{x}` vs
  `\overline{x} = 0`), it claims `\tilde{q} < 1` and `|b'| < a'`. For `d = 2`,
  `\tilde{q} = \Delta x / (2 \overline{x})`: at `\overline{x} = \Delta x / 2` (Step `(IV)`,
  even `n_paper`, `j_paper = 1`), `\tilde{q} = 1` (`not_radQtilde_lt_one_at_half_dx`); and for
  `0 < \overline{x} < \Delta x / 2` (e.g. `\overline{x} = 1/4`, `\Delta x = 1`, `\lambda = 1`,
  `(10, 0)`, `(1, 0)`), `a' = -7/2 < 0` (`not_abs_eulerStep_snd_lt_fst_small_x`). Guarding
  with `\overline{x} = 0 \vee (d = 2 \to \Delta x / 2 \le \overline{x})` repairs `|b'| < a'`
  (`eulerStep_mem_radConsSet`), with `\tilde{q} \le 1` for `d = 2` and
  `\tilde{q} \le \sqrt{3}/2 < 1` for `d = 3`. All Steps `(III)–(IV)` calls satisfy this
  (`radSymsState_mem_radConsSet`).
-/

@[expose] public section

namespace Papers.arxiv_2508_21427

open scoped BigOperators Topology

/-! ### 3. Discretization Grid, `Euler` Function, Theorem `apbp`, and `RadSymS` -/

section RadSymSScheme

/-- Time step size `Δt = t_* / (2 N)` (`item 2)`). -/
noncomputable def radDeltaT (tStar : ℝ) (N : ℕ) : ℝ := tStar / (2 * N)
theorem radDeltaT_def : radDeltaT = fun (tStar : ℝ) (N : ℕ) ↦ tStar / (2 * N) := rfl
@[simp, grind =] theorem radDeltaT_apply (tStar : ℝ) (N : ℕ) :
    radDeltaT tStar N = tStar / (2 * N) := rfl

/-- Spatial cell count `M = ⌊(x_* / t_*) N⌋` (`item 3)`). -/
noncomputable def radM (tStar xStar : ℝ) (N : ℕ) : ℕ := Nat.floor ((xStar / tStar) * N)
theorem radM_def : radM = fun (tStar xStar : ℝ) (N : ℕ) ↦ Nat.floor ((xStar / tStar) * N) := rfl
@[simp, grind =] theorem radM_apply (tStar xStar : ℝ) (N : ℕ) :
    radM tStar xStar N = Nat.floor ((xStar / tStar) * N) := rfl

/-- Spatial mesh size `Δx = x_* / M` (`item 3)`). -/
noncomputable def radDeltaX (tStar xStar : ℝ) (N : ℕ) : ℝ := xStar / radM tStar xStar N
theorem radDeltaX_def : radDeltaX = fun tStar xStar (N : ℕ) ↦ xStar / radM tStar xStar N := rfl
@[simp, grind =] theorem radDeltaX_apply (tStar xStar : ℝ) (N : ℕ) :
    radDeltaX tStar xStar N = xStar / radM tStar xStar N := rfl

/-- CFL parameter `λ = Δx / (2 Δt)` (`item 4)`). -/
noncomputable def radLambda (tStar xStar : ℝ) (N : ℕ) : ℝ :=
  radDeltaX tStar xStar N / (2 * radDeltaT tStar N)
theorem radLambda_def :
    radLambda = fun tStar xStar (N : ℕ) ↦ radDeltaX tStar xStar N / (2 * radDeltaT tStar N) := rfl
@[simp, grind =] theorem radLambda_apply (tStar xStar : ℝ) (N : ℕ) :
    radLambda tStar xStar N = radDeltaX tStar xStar N / (2 * radDeltaT tStar N) := rfl

/-- Trapezoidal computational domain `𝒟` (`item 4)`). -/
def radDomain (tStar xStar : ℝ) (N : ℕ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ z.1 ≤ tStar ∧ 0 ≤ z.2 ∧ z.2 ≤ xStar + radLambda tStar xStar N * (tStar - z.1)}
theorem radDomain_def (tStar xStar : ℝ) (N : ℕ) : radDomain tStar xStar N =
    {z | 0 ≤ z.1 ∧ z.1 ≤ tStar ∧ 0 ≤ z.2 ∧
      z.2 ≤ xStar + radLambda tStar xStar N * (tStar - z.1)} := rfl
@[simp, grind =] theorem mem_radDomain {tStar xStar : ℝ} {N : ℕ} {z : ℝ × ℝ} :
    z ∈ radDomain tStar xStar N ↔ 0 ≤ z.1 ∧ z.1 ≤ tStar ∧ 0 ≤ z.2 ∧
      z.2 ≤ xStar + radLambda tStar xStar N * (tStar - z.1) := Iff.rfl

private lemma nat_pos_of_le_mul {tStar xStar : ℝ} {N : ℕ} (ht : 0 < tStar)
    (hN : tStar ≤ N * xStar) : 0 < N := by
  by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero, zero_mul] at hN; linarith

/-- Lower bound `1 ≤ M` when `0 < t_*` and `t_* ≤ N x_*` (`item 3)`). -/
theorem one_le_radM {tStar xStar : ℝ} {N : ℕ} (ht : 0 < tStar) (hN : tStar ≤ N * xStar) :
    1 ≤ radM tStar xStar N := by
  rw [radM_apply, Nat.one_le_floor_iff, show (xStar / tStar) * N = (N * xStar) / tStar by ring]
  exact (one_le_div ht).mpr hN

/-- Strict positivity `0 < Δt` when `0 < t_*` and `0 < N`. -/
theorem radDeltaT_pos {tStar : ℝ} {N : ℕ} (ht : 0 < tStar) (hN : 0 < N) :
    0 < radDeltaT tStar N := by rw [radDeltaT_apply]; positivity

/-- Strict positivity `0 < Δx` when `0 < t_*`, `0 < x_*`, and `t_* ≤ N x_*`. -/
theorem radDeltaX_pos {tStar xStar : ℝ} {N : ℕ} (ht : 0 < tStar) (hx : 0 < xStar)
    (hN : tStar ≤ N * xStar) : 0 < radDeltaX tStar xStar N := by
  have hM : 0 < (radM tStar xStar N : ℝ) := by exact_mod_cast one_le_radM ht hN
  rw [radDeltaX_apply]; positivity

/-- CFL bound `1 ≤ λ` when `0 < t_*`, `0 < x_*`, and `t_* ≤ N x_*` (`item 4)`). -/
theorem one_le_radLambda {tStar xStar : ℝ} {N : ℕ} (ht : 0 < tStar) (hx : 0 < xStar)
    (hN : tStar ≤ N * xStar) : 1 ≤ radLambda tStar xStar N := by
  have hMpos : (0 : ℝ) < radM tStar xStar N := by exact_mod_cast one_le_radM ht hN
  have hlam : radLambda tStar xStar N = ((xStar / tStar) * N) / radM tStar xStar N := by
    rw [radLambda_apply, radDeltaX_apply, radDeltaT_apply]
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (nat_pos_of_le_mul ht hN).ne'
    field_simp [ht.ne', hMpos.ne', hN0]
  rw [hlam]; exact (one_le_div hMpos).mpr (Nat.floor_le (by positivity))

/-- The target rectangle `[0, t_*] × [0, x_*]` lies inside `radDomain` (`item 3)`). -/
theorem rect_subset_radDomain {tStar xStar : ℝ} {N : ℕ} (ht : 0 < tStar) (hx : 0 < xStar)
    (hN : tStar ≤ N * xStar) : Set.Icc 0 tStar ×ˢ Set.Icc 0 xStar ⊆ radDomain tStar xStar N := by
  rintro ⟨t, x⟩ ⟨⟨ht0, htt⟩, ⟨hx0, hxx⟩⟩
  have hlam : 0 ≤ radLambda tStar xStar N := le_trans zero_le_one (one_le_radLambda ht hx hN)
  exact ⟨ht0, htt, hx0, by nlinarith [sub_nonneg.mpr htt]⟩

/-- Dimension-dependent quadrature parameter `q̃` in the `Euler` update. -/
noncomputable def radQtilde (d : ℕ) (xbar dx : ℝ) : ℝ :=
  ((d : ℝ) - 1) * xbar ^ (d - 2) * dx / (2 * (xbar ^ (d - 1) + ((d : ℝ) - 2) / 3 * dx ^ 2))
theorem radQtilde_def : radQtilde = fun (d : ℕ) xbar dx ↦
    ((d : ℝ) - 1) * xbar ^ (d - 2) * dx / (2 * (xbar ^ (d - 1) + ((d : ℝ) - 2) / 3 * dx ^ 2)) :=
  rfl
@[simp, grind =] theorem radQtilde_apply (d : ℕ) (xbar dx : ℝ) : radQtilde d xbar dx =
    ((d : ℝ) - 1) * xbar ^ (d - 2) * dx / (2 * (xbar ^ (d - 1) + ((d : ℝ) - 2) / 3 * dx ^ 2)) :=
  rfl

/-- Auxiliary parameter `ν = q̃ / (3 (d - 1) λ)` in the `Euler` update. -/
noncomputable def radNu (d : ℕ) (xbar dx lam : ℝ) : ℝ :=
  radQtilde d xbar dx / (3 * ((d : ℝ) - 1) * lam)
theorem radNu_def :
    radNu = fun (d : ℕ) xbar dx lam ↦ radQtilde d xbar dx / (3 * ((d : ℝ) - 1) * lam) := rfl
@[simp, grind =] theorem radNu_apply (d : ℕ) (xbar dx lam : ℝ) :
    radNu d xbar dx lam = radQtilde d xbar dx / (3 * ((d : ℝ) - 1) * lam) := rfl

/-- Next-step conserved energy `a'` in the `Euler` update. -/
noncomputable def radEulerA (d : ℕ) (am bm ap bp xbar dx lam : ℝ) : ℝ :=
  if 0 < xbar then (1 / 2 : ℝ) * (am + bm / lam) * (1 - radQtilde d xbar dx / ((d : ℝ) - 1)) +
      (1 / 2 : ℝ) * (ap - bp / lam) * (1 + radQtilde d xbar dx / ((d : ℝ) - 1))
  else ap - bp / lam
theorem radEulerA_def : radEulerA = fun (d : ℕ) am bm ap bp xbar dx lam ↦
    if 0 < xbar then (1 / 2 : ℝ) * (am + bm / lam) * (1 - radQtilde d xbar dx / ((d : ℝ) - 1)) +
        (1 / 2 : ℝ) * (ap - bp / lam) * (1 + radQtilde d xbar dx / ((d : ℝ) - 1))
    else ap - bp / lam := rfl
theorem radEulerA_apply (d : ℕ) (am bm ap bp xbar dx lam : ℝ) :
    radEulerA d am bm ap bp xbar dx lam =
      if 0 < xbar then (1 / 2 : ℝ) * (am + bm / lam) * (1 - radQtilde d xbar dx / ((d : ℝ) - 1)) +
          (1 / 2 : ℝ) * (ap - bp / lam) * (1 + radQtilde d xbar dx / ((d : ℝ) - 1))
      else ap - bp / lam := rfl

/-- Auxiliary quantity `ξ` in the `Euler` update for `0 < x̄`. -/
noncomputable def radXi (d : ℕ) (am bm ap bp xbar dx lam : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (bm + radMomentumFluxC am bm / lam) * (1 - radQtilde d xbar dx / ((d : ℝ) - 1)) +
    (1 / 2 : ℝ) * (bp - radMomentumFluxC ap bp / lam) * (1 + radQtilde d xbar dx / ((d : ℝ) - 1)) -
    radEulerA d am bm ap bp xbar dx lam * radNu d xbar dx lam
theorem radXi_def : radXi = fun (d : ℕ) am bm ap bp xbar dx lam ↦
    (1 / 2 : ℝ) * (bm + radMomentumFluxC am bm / lam) * (1 - radQtilde d xbar dx / ((d : ℝ) - 1)) +
      (1 / 2 : ℝ) * (bp - radMomentumFluxC ap bp / lam) *
        (1 + radQtilde d xbar dx / ((d : ℝ) - 1)) -
      radEulerA d am bm ap bp xbar dx lam * radNu d xbar dx lam := rfl
theorem radXi_apply (d : ℕ) (am bm ap bp xbar dx lam : ℝ) : radXi d am bm ap bp xbar dx lam =
    (1 / 2 : ℝ) * (bm + radMomentumFluxC am bm / lam) * (1 - radQtilde d xbar dx / ((d : ℝ) - 1)) +
      (1 / 2 : ℝ) * (bp - radMomentumFluxC ap bp / lam) *
        (1 + radQtilde d xbar dx / ((d : ℝ) - 1)) -
      radEulerA d am bm ap bp xbar dx lam * radNu d xbar dx lam := rfl

/-- The `Euler` update `\eqref{euler_solve}` computing `(a', b')`. -/
noncomputable def eulerStep (d : ℕ) (am bm ap bp xbar dx lam : ℝ) : ℝ × ℝ :=
  let a' := radEulerA d am bm ap bp xbar dx lam
  if 0 < xbar then
    let nu := radNu d xbar dx lam; let xi := radXi d am bm ap bp xbar dx lam
    (a', (xi + nu * Real.sqrt (4 * a' ^ 2 * (1 + 3 * nu ^ 2) - 3 * xi ^ 2)) / (1 + 3 * nu ^ 2))
  else (a', 0)
theorem eulerStep_def : eulerStep = fun (d : ℕ) am bm ap bp xbar dx lam ↦
    let a' := radEulerA d am bm ap bp xbar dx lam
    if 0 < xbar then
      let nu := radNu d xbar dx lam; let xi := radXi d am bm ap bp xbar dx lam
      (a', (xi + nu * Real.sqrt (4 * a' ^ 2 * (1 + 3 * nu ^ 2) - 3 * xi ^ 2)) / (1 + 3 * nu ^ 2))
    else (a', 0) := rfl
theorem eulerStep_apply (d : ℕ) (am bm ap bp xbar dx lam : ℝ) :
    eulerStep d am bm ap bp xbar dx lam =
      let a' := radEulerA d am bm ap bp xbar dx lam
      if 0 < xbar then
        let nu := radNu d xbar dx lam; let xi := radXi d am bm ap bp xbar dx lam
        (a', (xi + nu * Real.sqrt (4 * a' ^ 2 * (1 + 3 * nu ^ 2) - 3 * xi ^ 2)) / (1 + 3 * nu ^ 2))
      else (a', 0) := rfl

/-- First component of `eulerStep` equals `radEulerA`. -/
theorem eulerStep_fst (d : ℕ) (am bm ap bp xbar dx lam : ℝ) :
    (eulerStep d am bm ap bp xbar dx lam).1 = radEulerA d am bm ap bp xbar dx lam := by
  rw [eulerStep_apply]; split_ifs <;> rfl

/-- Boundary evaluation `eulerStep` at `x̄ = 0`. -/
theorem eulerStep_zero (d : ℕ) (am bm ap bp dx lam : ℝ) :
    eulerStep d am bm ap bp 0 dx lam = (ap - bp / lam, 0) := by
  simp [eulerStep_apply, radEulerA_apply]

/-- Simplified formula `radQtilde 2 x̄ Δx = Δx / (2 x̄)` in two spatial dimensions. -/
theorem radQtilde_two (xbar dx : ℝ) : radQtilde 2 xbar dx = dx / (2 * xbar) := by
  rw [radQtilde_apply]; norm_num

/-- Simplified formula `radQtilde 3 x̄ Δx = x̄ Δx / (x̄² + Δx² / 3)` in three spatial dimensions. -/
theorem radQtilde_three (xbar dx : ℝ) :
    radQtilde 3 xbar dx = xbar * dx / (xbar ^ 2 + dx ^ 2 / 3) := by
  rw [radQtilde_apply, show (3 - 2 : ℕ) = 1 by rfl, show (3 - 1 : ℕ) = 2 by rfl]
  norm_num; field_simp

/-- Sharp upper bound `radQtilde 3 x̄ Δx ≤ √3 / 2` in 3D for `0 < x̄`. -/
theorem radQtilde_dim3_le_sqrt_three_div_two {xbar : ℝ} (hx : 0 < xbar) (dx : ℝ) :
    radQtilde 3 xbar dx ≤ Real.sqrt 3 / 2 := by
  rw [radQtilde_three, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  have hs3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (Real.sqrt 3 * xbar - dx), hs3] :
    2 * Real.sqrt 3 * xbar * dx ≤ 3 * xbar ^ 2 + dx ^ 2) (Real.sqrt_nonneg 3)
  linarith [hmul, show Real.sqrt 3 * (2 * Real.sqrt 3 * xbar * dx) = 6 * xbar * dx by
    calc Real.sqrt 3 * (2 * Real.sqrt 3 * xbar * dx) = 2 * (Real.sqrt 3) ^ 2 * xbar * dx := by ring
      _ = 6 * xbar * dx := by rw [hs3]; ring]

/-- Unconditional bound `radQtilde 3 x̄ Δx < 1` in 3D for `0 < x̄`. -/
theorem radQtilde_lt_one_dim3 {xbar : ℝ} (hx : 0 < xbar) (dx : ℝ) : radQtilde 3 xbar dx < 1 := by
  have hlt : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith [radQtilde_dim3_le_sqrt_three_div_two hx dx]

/-- Sharp bound `radQtilde 2 x̄ Δx ≤ 1` in 2D under `0 < Δx` and `Δx / 2 ≤ x̄`. -/
theorem radQtilde_le_one_of_half_dx_le {xbar dx : ℝ} (hdx : 0 < dx) (hx : dx / 2 ≤ xbar) :
    radQtilde 2 xbar dx ≤ 1 := by
  have hx0 : 0 < xbar := by linarith
  rw [radQtilde_two, div_le_one (by positivity)]; linarith

/-- Strict bound equivalence `radQtilde 2 x̄ Δx < 1 ↔ Δx / 2 < x̄` for `0 < x̄`. -/
theorem radQtilde_lt_one_iff_dim2 {xbar : ℝ} (dx : ℝ) (hx : 0 < xbar) :
    radQtilde 2 xbar dx < 1 ↔ dx / 2 < xbar := by
  rw [radQtilde_two, div_lt_one (by positivity)]; constructor <;> intro h <;> linarith

/-- Counterexample to `q̃ < 1` at `d = 2` and `x̄ = Δx / 2`. -/
theorem not_radQtilde_lt_one_at_half_dx {dx : ℝ} (hdx : 0 < dx) :
    radQtilde 2 (dx / 2) dx = 1 ∧ ¬ radQtilde 2 (dx / 2) dx < 1 := by
  have heq : radQtilde 2 (dx / 2) dx = 1 := by rw [radQtilde_two]; field_simp [hdx.ne']
  exact ⟨heq, by rw [heq]; exact lt_irrefl 1⟩

/-- Counterexample to `|b'| < a'` for `d = 2` and `0 < x̄ < Δx / 2` (`x̄ = 1/4, Δx = 1, λ = 1`). -/
theorem not_abs_eulerStep_snd_lt_fst_small_x :
    ValidSpaceDim 2 ∧ (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
      ((10 : ℝ), (0 : ℝ)) ∈ radConsSet ∧ ((1 : ℝ), (0 : ℝ)) ∈ radConsSet ∧
      (eulerStep 2 10 0 1 0 (1 / 4) 1 1).1 = -7 / 2 ∧
      ¬ |(eulerStep 2 10 0 1 0 (1 / 4) 1 1).2| < (eulerStep 2 10 0 1 0 (1 / 4) 1 1).1 := by
  have ha : (eulerStep 2 10 0 1 0 (1 / 4) 1 1).1 = -7 / 2 := by
    rw [eulerStep_fst, radEulerA_apply]
    simp only [show (0 : ℝ) < 1 / 4 by norm_num, ↓reduceIte, radQtilde_two]; norm_num
  refine ⟨validSpaceDim_two, by norm_num, by norm_num, le_rfl, by simp, by simp, ha, ?_⟩
  rw [ha]; linarith [abs_nonneg (eulerStep 2 10 0 1 0 (1 / 4) 1 1).2]

/-- Strict monotonicity of `b ↦ b - ν √(4 a'² - 3 b²)` on `[-a', a']` for `0 < a'`,
`0 ≤ ν ≤ 1/3`. -/
theorem strictMonoOn_radMomentumBalance {a' nu : ℝ} (ha : 0 < a') (hnu0 : 0 ≤ nu)
    (hnu3 : nu ≤ 1 / 3) :
    StrictMonoOn (fun b ↦ b - nu * Real.sqrt (4 * a' ^ 2 - 3 * b ^ 2)) (Set.Icc (-a') a') := by
  intro b₁ hb₁ b₂ hb₂ hlt
  have hsq₁ : b₁ ^ 2 ≤ a' ^ 2 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg b₁) ha.le).mpr (abs_le.mpr ⟨hb₁.1, hb₁.2⟩)
  have hsq₂ : b₂ ^ 2 ≤ a' ^ 2 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg b₂) ha.le).mpr (abs_le.mpr ⟨hb₂.1, hb₂.2⟩)
  set r₁ := Real.sqrt (4 * a' ^ 2 - 3 * b₁ ^ 2); set r₂ := Real.sqrt (4 * a' ^ 2 - 3 * b₂ ^ 2)
  have hr₁_ge : a' ≤ r₁ := Real.le_sqrt_of_sq_le (by linarith)
  have hr₂_ge : a' ≤ r₂ := Real.le_sqrt_of_sq_le (by linarith)
  have hr₁_sq : r₁ ^ 2 = 4 * a' ^ 2 - 3 * b₁ ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg a'])
  have hr₂_sq : r₂ ^ 2 = 4 * a' ^ 2 - 3 * b₂ ^ 2 := Real.sq_sqrt (by linarith [sq_nonneg a'])
  have hden : 0 < r₁ + r₂ := by linarith
  have hdiff_sq : (r₂ - r₁) * (r₁ + r₂) = -3 * (b₂ - b₁) * (b₁ + b₂) := by
    calc (r₂ - r₁) * (r₁ + r₂) = r₂ ^ 2 - r₁ ^ 2 := by ring
      _ = -3 * (b₂ - b₁) * (b₁ + b₂) := by rw [hr₁_sq, hr₂_sq]; ring
  have hnum : 0 < r₁ + r₂ + 3 * nu * (b₁ + b₂) := by
    by_cases hsum : 0 ≤ b₁ + b₂
    · nlinarith
    · have hmul := mul_le_mul_of_nonneg_right (by linarith : 3 * nu ≤ 1)
        (by linarith : 0 ≤ -(b₁ + b₂))
      linarith [hb₁.1, hb₂.1]
  have hid : (b₂ - nu * r₂) - (b₁ - nu * r₁) =
      (b₂ - b₁) * (r₁ + r₂ + 3 * nu * (b₁ + b₂)) / (r₁ + r₂) := by
    field_simp [hden.ne']; nlinarith [hdiff_sq]
  linarith [div_pos (mul_pos (sub_pos.mpr hlt) hnum) hden]

private lemma radMomentum_root_mem_Ioo {a' nu xi : ℝ} (ha : 0 < a') (hnu0 : 0 ≤ nu)
    (hlo : -(1 + nu) * a' < xi) (hhi : xi < (1 - nu) * a') :
    |(xi + nu * Real.sqrt (4 * a' ^ 2 * (1 + 3 * nu ^ 2) - 3 * xi ^ 2)) /
      (1 + 3 * nu ^ 2)| < a' := by
  set S := Real.sqrt (4 * a' ^ 2 * (1 + 3 * nu ^ 2) - 3 * xi ^ 2)
  have hdisc_pos : 0 < 4 * a' ^ 2 * (1 + 3 * nu ^ 2) - 3 * xi ^ 2 := by
    have hxi_sq : xi ^ 2 < ((1 + nu) * a') ^ 2 := by
      simpa [sq_abs] using (sq_lt_sq₀ (abs_nonneg xi) (by positivity)).mpr
        (abs_lt.mpr ⟨by linarith, lt_of_lt_of_le hhi (by nlinarith [ha, hnu0])⟩)
    nlinarith [sq_nonneg (a' * (1 - 3 * nu)),
      show 4 * a' ^ 2 * (1 + 3 * nu ^ 2) - 3 * ((1 + nu) * a') ^ 2 = a' ^ 2 * (1 - 3 * nu) ^ 2 by
        ring]
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hdisc_pos
  have hS_sq : S ^ 2 = 4 * a' ^ 2 * (1 + 3 * nu ^ 2) - 3 * xi ^ 2 := Real.sq_sqrt hdisc_pos.le
  have h13 : 0 < 1 + 3 * nu ^ 2 := by positivity
  refine abs_lt.mpr ⟨?_, ?_⟩
  · rw [lt_div_iff₀ h13]
    by_cases hsum : 0 < a' * (1 + 3 * nu ^ 2) + xi
    · linarith [mul_nonneg hnu0 hS_pos.le]
    · push Not at hsum
      have hnu_pos : 0 < nu := by
        by_contra hle; rw [le_antisymm (not_lt.mp hle) hnu0] at hsum hlo; linarith
      have hneg2 : xi + (1 - nu) * a' < 0 := by
        nlinarith [mul_pos ha hnu_pos,
          show (1 - nu) * a' - a' * (1 + 3 * nu ^ 2) = -a' * nu * (1 + 3 * nu) by ring]
      have hsq_lt : (a' * (1 + 3 * nu ^ 2) + xi) ^ 2 < (nu * S) ^ 2 := by
        have hid : (nu * S) ^ 2 - (a' * (1 + 3 * nu ^ 2) + xi) ^ 2 =
            -(1 + 3 * nu ^ 2) * ((xi + (1 + nu) * a') * (xi + (1 - nu) * a')) := by
          rw [mul_pow, hS_sq]; ring
        nlinarith [mul_pos h13 (neg_pos.mpr (mul_neg_of_pos_of_neg (by linarith) hneg2))]
      have hlt_abs : -(a' * (1 + 3 * nu ^ 2) + xi) < nu * S :=
        (sq_lt_sq₀ (by linarith) (mul_nonneg hnu0 hS_pos.le)).mp (by nlinarith)
      linarith
  · have hdiff_pos : 0 < a' * (1 + 3 * nu ^ 2) - xi := by
      nlinarith [show a' * (1 + 3 * nu ^ 2) - (1 - nu) * a' = a' * nu * (1 + 3 * nu) by ring]
    have hsq_lt : (nu * S) ^ 2 < (a' * (1 + 3 * nu ^ 2) - xi) ^ 2 := by
      have hid : (a' * (1 + 3 * nu ^ 2) - xi) ^ 2 - (nu * S) ^ 2 =
          (1 + 3 * nu ^ 2) * (((1 - nu) * a' - xi) * ((1 + nu) * a' - xi)) := by
        rw [mul_pow, hS_sq]; ring
      nlinarith [mul_pos h13 (mul_pos (by linarith : 0 < (1 - nu) * a' - xi)
        (by linarith [mul_nonneg hnu0 ha.le] : 0 < (1 + nu) * a' - xi))]
    rw [div_lt_iff₀ h13]; linarith [(sq_lt_sq₀ (mul_nonneg hnu0 hS_pos.le) hdiff_pos.le).mp hsq_lt]


/-- Sharp repaired admissibility theorem for `eulerStep`: for `d ∈ {2, 3}`, `0 ≤ x̄`, `0 < Δx`,
`1 ≤ λ`, `(a_±, b_±) ∈ radConsSet`, and `x̄ = 0 ∨ (d = 2 → Δx / 2 ≤ x̄)`, the updated state
lies in `radConsSet`. -/
theorem eulerStep_mem_radConsSet {d : ℕ} (hd : ValidSpaceDim d) {am bm ap bp xbar dx lam : ℝ}
    (hx : 0 ≤ xbar) (hdx : 0 < dx) (hlam : 1 ≤ lam)
    (hm : (am, bm) ∈ radConsSet) (hp : (ap, bp) ∈ radConsSet)
    (hx_sharp : xbar = 0 ∨ (d = 2 → dx / 2 ≤ xbar)) :
    eulerStep d am bm ap bp xbar dx lam ∈ radConsSet := by
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hcp_pos : 0 < ap - bp / lam := by
    have hlt : |bp / lam| < ap := by
      rw [abs_div, abs_of_pos hlam0]
      exact lt_of_le_of_lt (div_le_self (abs_nonneg bp) hlam) (mem_radConsSet.mp hp)
    linarith [le_abs_self (bp / lam)]
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [eulerStep_zero, mem_radConsSet, abs_zero]; exact hcp_pos
  · have hcm_pos : 0 < am + bm / lam := by
      have hlt : |bm / lam| < am := by
        rw [abs_div, abs_of_pos hlam0]
        exact lt_of_le_of_lt (div_le_self (abs_nonneg bm) hlam) (mem_radConsSet.mp hm)
      linarith [neg_abs_le (bm / lam)]
    have hq_bounds : 0 < radQtilde d xbar dx ∧ radQtilde d xbar dx ≤ (d : ℝ) - 1 := by
      rcases validSpaceDim_iff d |>.mp hd with rfl | rfl
      · exact ⟨by rw [radQtilde_two]; positivity, by
          rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num]
          exact radQtilde_le_one_of_half_dx_le hdx (hx_sharp.resolve_left hxpos.ne' rfl)⟩
      · exact ⟨by rw [radQtilde_three]; positivity,
          by linarith [radQtilde_lt_one_dim3 hxpos dx, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num]⟩
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
      rcases validSpaceDim_iff d |>.mp hd with rfl | rfl <;> norm_num
    set qd := radQtilde d xbar dx / ((d : ℝ) - 1)
    have hqd_le : qd ≤ 1 := (div_le_one hd1).mpr hq_bounds.2
    have hqd_pos : 0 < qd := div_pos hq_bounds.1 hd1
    let w₁ := (1 / 2 : ℝ) * (1 - qd); let w₂ := (1 / 2 : ℝ) * (1 + qd)
    have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; linarith
    have hw₂ : 0 < w₂ := by dsimp [w₂]; linarith
    have ha'_eq : radEulerA d am bm ap bp xbar dx lam =
        w₁ * (am + bm / lam) + w₂ * (ap - bp / lam) := by
      rw [radEulerA_apply]; simp only [hxpos, ↓reduceIte]; dsimp only [w₁, w₂, qd]
      field_simp [hd1.ne']
    have ha'_pos : 0 < radEulerA d am bm ap bp xbar dx lam := by rw [ha'_eq]; nlinarith
    have hnu0 : 0 ≤ radNu d xbar dx lam := by
      rw [radNu_apply]; exact div_nonneg hq_bounds.1.le (by positivity)
    have hxi_eq : radXi d am bm ap bp xbar dx lam +
        radEulerA d am bm ap bp xbar dx lam * radNu d xbar dx lam =
        w₁ * (bm + radMomentumFluxC am bm / lam) + w₂ * (bp - radMomentumFluxC ap bp / lam) := by
      rw [radXi_apply]; dsimp only [w₁, w₂, qd]; field_simp [hd1.ne']; ring
    have hxi_b : |radXi d am bm ap bp xbar dx lam +
        radEulerA d am bm ap bp xbar dx lam * radNu d xbar dx lam| <
        radEulerA d am bm ap bp xbar dx lam := by
      rw [hxi_eq, ha'_eq]
      have htri : |w₁ * (bm + radMomentumFluxC am bm / lam) +
            w₂ * (bp - radMomentumFluxC ap bp / lam)| ≤
          w₁ * |bm + radMomentumFluxC am bm / lam| + w₂ * |bp - radMomentumFluxC ap bp / lam| :=
        (abs_add_le _ _).trans <| by
          rw [abs_mul w₁ _, abs_mul w₂ _, abs_of_nonneg hw₁, abs_of_pos hw₂]
      linarith [mul_le_mul_of_nonneg_left (abs_add_radMomentumFluxC_div_lt hm hlam).le hw₁,
        mul_lt_mul_of_pos_left (abs_sub_radMomentumFluxC_div_lt hp hlam) hw₂]
    obtain ⟨hlo', hhi'⟩ := abs_lt.mp hxi_b
    rw [mem_radConsSet, eulerStep_apply]; simp only [hxpos, ↓reduceIte]
    exact radMomentum_root_mem_Ioo ha'_pos hnu0 (by linarith) (by linarith)

/-- Exact root verification for `eulerStep`: for `0 < x̄`, `(a', b') = eulerStep ...` solves the
nonlinear radial momentum balance equation `b' - ν √(4 a'² - 3 b'²) = ξ` (`\eqref{euler_solve}`).
-/
theorem eulerStep_snd_root_eq {d : ℕ} (hd : ValidSpaceDim d) {am bm ap bp xbar dx lam : ℝ}
    (hx : 0 < xbar) (hdx : 0 < dx) (hlam : 1 ≤ lam)
    (hm : (am, bm) ∈ radConsSet) (hp : (ap, bp) ∈ radConsSet)
    (hx_sharp : d = 2 → dx / 2 ≤ xbar) :
    let w' := eulerStep d am bm ap bp xbar dx lam
    w'.2 - radNu d xbar dx lam * Real.sqrt (4 * w'.1 ^ 2 - 3 * w'.2 ^ 2) =
      radXi d am bm ap bp xbar dx lam := by
  intro w'
  have hadm := eulerStep_mem_radConsSet hd hx.le hdx hlam hm hp (Or.inr hx_sharp)
  have ha'_pos : 0 < w'.1 := fst_pos_of_mem_radConsSet hadm
  have ha'_eq : w'.1 = radEulerA d am bm ap bp xbar dx lam :=
    eulerStep_fst d am bm ap bp xbar dx lam
  set nu := radNu d xbar dx lam
  set xi := radXi d am bm ap bp xbar dx lam
  set D := 1 + 3 * nu ^ 2
  have hD_pos : 0 < D := by positivity
  have hnu0 : 0 ≤ nu := by
    rw [show nu = radNu d xbar dx lam from rfl, radNu_apply]
    rcases validSpaceDim_iff d |>.mp hd with rfl | rfl
    · rw [radQtilde_two]; positivity
    · rw [radQtilde_three]; positivity
  have hq_le : radQtilde d xbar dx ≤ (d : ℝ) - 1 := by
    rcases validSpaceDim_iff d |>.mp hd with rfl | rfl
    · rw [show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num]
      exact radQtilde_le_one_of_half_dx_le hdx (hx_sharp rfl)
    · linarith [radQtilde_lt_one_dim3 hx dx, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num]
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
    rcases validSpaceDim_iff d |>.mp hd with rfl | rfl <;> norm_num
  have hqd_le : radQtilde d xbar dx / ((d : ℝ) - 1) ≤ 1 := (div_le_one hd1).mpr hq_le
  have hqd0 : 0 ≤ radQtilde d xbar dx / ((d : ℝ) - 1) := by
    rcases validSpaceDim_iff d |>.mp hd with rfl | rfl
    · rw [radQtilde_two]; positivity
    · rw [radQtilde_three]; positivity
  let w₁ := (1 / 2 : ℝ) * (1 - radQtilde d xbar dx / ((d : ℝ) - 1))
  let w₂ := (1 / 2 : ℝ) * (1 + radQtilde d xbar dx / ((d : ℝ) - 1))
  have hlam0 : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have ha'_rad : radEulerA d am bm ap bp xbar dx lam =
      w₁ * (am + bm / lam) + w₂ * (ap - bp / lam) := by
    rw [radEulerA_apply]; simp only [hx, ↓reduceIte]; dsimp only [w₁, w₂]; field_simp [hd1.ne']
  have hxi_rad : xi + radEulerA d am bm ap bp xbar dx lam * nu =
      w₁ * (bm + radMomentumFluxC am bm / lam) + w₂ * (bp - radMomentumFluxC ap bp / lam) := by
    dsimp only [xi, nu]; rw [radXi_apply]; dsimp only [w₁, w₂]; field_simp [hd1.ne']; ring
  have hxi_bd : |xi + radEulerA d am bm ap bp xbar dx lam * nu| <
      radEulerA d am bm ap bp xbar dx lam := by
    rw [hxi_rad, ha'_rad]
    have hw₁ : 0 ≤ w₁ := by dsimp only [w₁]; linarith
    have hw₂ : 0 < w₂ := by dsimp only [w₂]; linarith
    have htri : |w₁ * (bm + radMomentumFluxC am bm / lam) +
          w₂ * (bp - radMomentumFluxC ap bp / lam)| ≤
        w₁ * |bm + radMomentumFluxC am bm / lam| + w₂ * |bp - radMomentumFluxC ap bp / lam| :=
      (abs_add_le _ _).trans <| by
        rw [abs_mul w₁ _, abs_mul w₂ _, abs_of_nonneg hw₁, abs_of_pos hw₂]
    linarith [mul_le_mul_of_nonneg_left (abs_add_radMomentumFluxC_div_lt hm hlam).le hw₁,
      mul_lt_mul_of_pos_left (abs_sub_radMomentumFluxC_div_lt hp hlam) hw₂]
  have hxi_lt : xi < w'.1 := by
    rw [ha'_eq]
    have := (abs_lt.mp hxi_bd).2
    nlinarith [mul_nonneg (ha'_eq ▸ ha'_pos).le hnu0]
  have hxi_gt : -(1 + nu) * w'.1 < xi := by
    rw [ha'_eq]; linarith [(abs_lt.mp hxi_bd).1]
  have hdisc_pos : 0 < 4 * w'.1 ^ 2 * D - 3 * xi ^ 2 := by
    have hxi_sq : xi ^ 2 < ((1 + nu) * w'.1) ^ 2 := by
      simpa [sq_abs] using (sq_lt_sq₀ (abs_nonneg xi) (by positivity)).mpr
        (abs_lt.mpr ⟨by linarith, lt_of_lt_of_le hxi_lt (by nlinarith [ha'_pos, hnu0])⟩)
    nlinarith [sq_nonneg (w'.1 * (1 - 3 * nu)),
      show 4 * w'.1 ^ 2 * D - 3 * ((1 + nu) * w'.1) ^ 2 = w'.1 ^ 2 * (1 - 3 * nu) ^ 2 by
        dsimp [D]; ring]
  set S := Real.sqrt (4 * w'.1 ^ 2 * D - 3 * xi ^ 2)
  have hS_sq : S ^ 2 = 4 * w'.1 ^ 2 * D - 3 * xi ^ 2 := Real.sq_sqrt hdisc_pos.le
  have hS_ge : 3 * nu * xi ≤ S := by
    by_cases hxi0 : xi ≤ 0
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hxi0) (Real.sqrt_nonneg _)
    · have h3sq : (3 * nu * xi) ^ 2 ≤ S ^ 2 := by
        rw [hS_sq]
        have hdiff : 4 * w'.1 ^ 2 * D - 3 * xi ^ 2 - (3 * nu * xi) ^ 2 =
            D * (4 * w'.1 ^ 2 - 3 * xi ^ 2) := by dsimp [D]; ring
        have hpos : 0 < 4 * w'.1 ^ 2 - 3 * xi ^ 2 := by
          have : xi ^ 2 < w'.1 ^ 2 := sq_lt_sq' (by linarith) hxi_lt
          linarith [sq_nonneg w'.1]
        nlinarith [mul_pos hD_pos hpos]
      exact le_of_sq_le_sq h3sq (Real.sqrt_nonneg _)
  have hb'_eq : w'.2 = (xi + nu * S) / D := by
    dsimp only [w']; rw [eulerStep_apply]; simp only [hx, ↓reduceIte]; rw [← ha'_eq]
  have hrad_eq : 4 * w'.1 ^ 2 - 3 * w'.2 ^ 2 = ((S - 3 * nu * xi) / D) ^ 2 := by
    rw [hb'_eq]; field_simp [hD_pos.ne']
    have hD_eq : D = 1 + 3 * nu ^ 2 := rfl
    have hmul : 4 * w'.1 ^ 2 * D ^ 2 - 3 * (xi + nu * S) ^ 2 = (S - 3 * nu * xi) ^ 2 := by
      have h1 : 4 * w'.1 ^ 2 * D = S ^ 2 + 3 * xi ^ 2 := by linarith
      calc 4 * w'.1 ^ 2 * D ^ 2 - 3 * (xi + nu * S) ^ 2
          = (4 * w'.1 ^ 2 * D) * (1 + 3 * nu ^ 2) - 3 * (xi + nu * S) ^ 2 := by dsimp [D]; ring
        _ = (S ^ 2 + 3 * xi ^ 2) * (1 + 3 * nu ^ 2) - 3 * (xi + nu * S) ^ 2 := by rw [h1]
        _ = (S - 3 * nu * xi) ^ 2 := by ring
    linarith
  have hsqrt_eq : Real.sqrt (4 * w'.1 ^ 2 - 3 * w'.2 ^ 2) = (S - 3 * nu * xi) / D := by
    rw [hrad_eq, Real.sqrt_sq (div_nonneg (sub_nonneg.mpr hS_ge) hD_pos.le)]
  rw [hsqrt_eq, hb'_eq]; field_simp [hD_pos.ne']; dsimp [D]; ring

/-- Time node `t_n = n Δt` (0-based `n`, corresponding to `t_{n+1}` in the source). -/
noncomputable def radTimeNode (tStar : ℝ) (N n : ℕ) : ℝ := (n : ℝ) * radDeltaT tStar N
theorem radTimeNode_def : radTimeNode = fun tStar (N n : ℕ) ↦ (n : ℝ) * radDeltaT tStar N := rfl
@[simp, grind =] theorem radTimeNode_apply (tStar : ℝ) (N n : ℕ) :
    radTimeNode tStar N n = (n : ℝ) * radDeltaT tStar N := rfl

/-- Spatial node `x_j = j Δx` (0-based `j`, corresponding to `x_{j+1}` in the source). -/
noncomputable def radSpatialNode (tStar xStar : ℝ) (N j : ℕ) : ℝ :=
  (j : ℝ) * radDeltaX tStar xStar N
theorem radSpatialNode_def :
    radSpatialNode = fun tStar xStar (N j : ℕ) ↦ (j : ℝ) * radDeltaX tStar xStar N := rfl
@[simp, grind =] theorem radSpatialNode_apply (tStar xStar : ℝ) (N j : ℕ) :
    radSpatialNode tStar xStar N j = (j : ℝ) * radDeltaX tStar xStar N := rfl

/-- Staggered spatial grid point `x_{n,j}` (`Step (I)`). -/
noncomputable def radStaggeredNode (tStar xStar : ℝ) (N n j : ℕ) : ℝ :=
  if Even n then (radSpatialNode tStar xStar N j + radSpatialNode tStar xStar N (j + 1)) / 2
  else radSpatialNode tStar xStar N j
theorem radStaggeredNode_def : radStaggeredNode = fun tStar xStar (N n j : ℕ) ↦
    if Even n then (radSpatialNode tStar xStar N j + radSpatialNode tStar xStar N (j + 1)) / 2
    else radSpatialNode tStar xStar N j := rfl
theorem radStaggeredNode_apply (tStar xStar : ℝ) (N n j : ℕ) :
    radStaggeredNode tStar xStar N n j =
      if Even n then (radSpatialNode tStar xStar N j + radSpatialNode tStar xStar N (j + 1)) / 2
      else radSpatialNode tStar xStar N j := rfl

/-- Staggered node formula for `Even n`: `((j : ℝ) + 1/2) Δx`. -/
theorem radStaggeredNode_even (tStar xStar : ℝ) (N n j : ℕ) (hn : Even n) :
    radStaggeredNode tStar xStar N n j = ((j : ℝ) + 1 / 2) * radDeltaX tStar xStar N := by
  rw [radStaggeredNode_apply]
  simp only [hn, ↓reduceIte, radSpatialNode_apply, Nat.cast_add, Nat.cast_one]; ring

/-- Staggered node formula for `Odd n`: `j Δx`. -/
theorem radStaggeredNode_odd (tStar xStar : ℝ) (N n j : ℕ) (hn : Odd n) :
    radStaggeredNode tStar xStar N n j = (j : ℝ) * radDeltaX tStar xStar N := by
  rw [radStaggeredNode_apply]
  simp only [Nat.not_even_iff_odd.mpr hn, ↓reduceIte, radSpatialNode_apply]

/-- Every staggered grid point `(t_n, x_{n,j})` (`n ≤ 2 N`, `j < M + N - n / 2`) lies in
`radDomain` (`Step (I)`). -/
theorem radStaggeredNode_mem_radDomain {tStar xStar : ℝ} {N n j : ℕ}
    (ht : 0 < tStar) (hx : 0 < xStar) (hN : tStar ≤ N * xStar)
    (hn : n ≤ 2 * N) (hj : j < radM tStar xStar N + N - n / 2) :
    (radTimeNode tStar N n, radStaggeredNode tStar xStar N n j) ∈ radDomain tStar xStar N := by
  have hNpos := nat_pos_of_le_mul ht hN
  have hMpos : (0 : ℝ) < radM tStar xStar N := by exact_mod_cast one_le_radM ht hN
  have hdt := radDeltaT_pos ht hNpos; have hdx := radDeltaX_pos ht hx hN
  have ht_eq : (2 * N : ℕ) * radDeltaT tStar N = tStar := by
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
    rw [radDeltaT_apply, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hN0]
  have hx_eq : (radM tStar xStar N : ℝ) * radDeltaX tStar xStar N = xStar := by
    rw [radDeltaX_apply]; field_simp [hMpos.ne']
  have hlam_dx : 2 * radLambda tStar xStar N * radDeltaT tStar N = radDeltaX tStar xStar N := by
    rw [radLambda_apply]; field_simp [hdt.ne']
  have ht_le : radTimeNode tStar N n ≤ tStar := by
    have hle := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hn) hdt.le
    rw [radTimeNode_apply]; linarith [ht_eq]
  have hle_real : ((j : ℝ) + 1) ≤ (radM tStar xStar N : ℝ) + (N : ℝ) - (n / 2 : ℕ) := by
    have hcast : ((j + 1 : ℕ) : ℝ) ≤ ((radM tStar xStar N + N - n / 2 : ℕ) : ℝ) := by
      exact_mod_cast (hj : j + 1 ≤ radM tStar xStar N + N - n / 2)
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_add, Nat.cast_one] at hcast; exact hcast
  refine ⟨by rw [radTimeNode_apply]; positivity, ht_le, ?_, ?_⟩
  · rcases Nat.even_or_odd n with he | ho
    · rw [radStaggeredNode_even _ _ _ _ _ he]; positivity
    · rw [radStaggeredNode_odd _ _ _ _ _ ho]; positivity
  · have h2N : (2 * N : ℕ) * radDeltaT tStar N = 2 * (N : ℝ) * radDeltaT tStar N := by
      push_cast; ring
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [radStaggeredNode_even _ _ _ _ _ ⟨k, rfl⟩, radTimeNode_apply]; dsimp only
      have hsub : tStar - ((k + k : ℕ) : ℝ) * radDeltaT tStar N =
          2 * ((N : ℝ) - k) * radDeltaT tStar N := by rw [Nat.cast_add]; linarith [ht_eq, h2N]
      have hrhs : radLambda tStar xStar N * (tStar - ((k + k : ℕ) : ℝ) * radDeltaT tStar N) =
          ((N : ℝ) - k) * radDeltaX tStar xStar N := by
        rw [hsub, show radLambda tStar xStar N * (2 * ((N : ℝ) - k) * radDeltaT tStar N) =
            ((N : ℝ) - k) * (2 * radLambda tStar xStar N * radDeltaT tStar N) by ring, hlam_dx]
      rw [show (k + k) / 2 = k by omega] at hle_real; rw [hrhs]; nlinarith [hx_eq, hdx]
    · rw [radStaggeredNode_odd _ _ _ _ _ ⟨k, rfl⟩, radTimeNode_apply]; dsimp only
      have hsub : tStar - ((2 * k + 1 : ℕ) : ℝ) * radDeltaT tStar N =
          (2 * ((N : ℝ) - k) - 1) * radDeltaT tStar N := by push_cast; linarith [ht_eq, h2N]
      have hrhs : radLambda tStar xStar N * (tStar - ((2 * k + 1 : ℕ) : ℝ) * radDeltaT tStar N) =
          ((N : ℝ) - k - 1 / 2) * radDeltaX tStar xStar N := by
        rw [hsub, show radLambda tStar xStar N * ((2 * ((N : ℝ) - k) - 1) * radDeltaT tStar N) =
            ((N : ℝ) - k - 1 / 2) * (2 * radLambda tStar xStar N * radDeltaT tStar N) by ring,
          hlam_dx]
      rw [show (2 * k + 1) / 2 = k by omega] at hle_real; rw [hrhs]; nlinarith [hx_eq, hdx]

/-- Single time step update of the `RadSymS` scheme (`Steps (III)–(IV)`). -/
noncomputable def radSymsStep (d : ℕ) (dx lam : ℝ) (n : ℕ) (prev : ℕ → ℝ × ℝ) (j : ℕ) : ℝ × ℝ :=
  if Even n then match j with
    | 0 => eulerStep d (prev 0).1 (-(prev 0).2) (prev 0).1 (prev 0).2 0 dx lam
    | k + 1 => eulerStep d (prev k).1 (prev k).2 (prev (k + 1)).1 (prev (k + 1)).2
        (((k + 1 : ℕ) : ℝ) * dx) dx lam
  else eulerStep d (prev j).1 (prev j).2 (prev (j + 1)).1 (prev (j + 1)).2
      (((j : ℝ) + 1 / 2) * dx) dx lam
theorem radSymsStep_def : radSymsStep = fun (d : ℕ) dx lam (n : ℕ) (prev : ℕ → ℝ × ℝ) (j : ℕ) ↦
    if Even n then match j with
      | 0 => eulerStep d (prev 0).1 (-(prev 0).2) (prev 0).1 (prev 0).2 0 dx lam
      | k + 1 => eulerStep d (prev k).1 (prev k).2 (prev (k + 1)).1 (prev (k + 1)).2
          (((k + 1 : ℕ) : ℝ) * dx) dx lam
    else eulerStep d (prev j).1 (prev j).2 (prev (j + 1)).1 (prev (j + 1)).2
        (((j : ℝ) + 1 / 2) * dx) dx lam := rfl
theorem radSymsStep_apply (d : ℕ) (dx lam : ℝ) (n : ℕ) (prev : ℕ → ℝ × ℝ) (j : ℕ) :
    radSymsStep d dx lam n prev j = if Even n then match j with
        | 0 => eulerStep d (prev 0).1 (-(prev 0).2) (prev 0).1 (prev 0).2 0 dx lam
        | k + 1 => eulerStep d (prev k).1 (prev k).2 (prev (k + 1)).1 (prev (k + 1)).2
            (((k + 1 : ℕ) : ℝ) * dx) dx lam
      else eulerStep d (prev j).1 (prev j).2 (prev (j + 1)).1 (prev (j + 1)).2
          (((j : ℝ) + 1 / 2) * dx) dx lam := rfl

/-- Full discrete solution `(a_{n,j}, b_{n,j})` generated inductively by `RadSymS`. -/
noncomputable def radSymsState (d : ℕ) (dx lam : ℝ) (w0 : ℝ → ℝ × ℝ) : ℕ → ℕ → ℝ × ℝ
  | 0, j => w0 (((j : ℝ) + 1 / 2) * dx)
  | n + 1, j => radSymsStep d dx lam n (radSymsState d dx lam w0 n) j
@[simp, grind =] theorem radSymsState_zero (d : ℕ) (dx lam : ℝ) (w0 : ℝ → ℝ × ℝ) (j : ℕ) :
    radSymsState d dx lam w0 0 j = w0 (((j : ℝ) + 1 / 2) * dx) := rfl
@[simp, grind =] theorem radSymsState_succ (d : ℕ) (dx lam : ℝ) (w0 : ℝ → ℝ × ℝ) (n j : ℕ) :
    radSymsState d dx lam w0 (n + 1) j =
      radSymsStep d dx lam n (radSymsState d dx lam w0 n) j := rfl

/-- Positivity / admissibility preservation `|b_{n,j}| < a_{n,j}` at all time steps `n ≤ 2 N`. -/
theorem radSymsState_mem_radConsSet {d : ℕ} (hd : ValidSpaceDim d) {dx lam : ℝ} (hdx : 0 < dx)
    (hlam : 1 ≤ lam) (w0 : ℝ → ℝ × ℝ) (M N : ℕ)
    (hw0 : ∀ j < M + N, w0 (((j : ℝ) + 1 / 2) * dx) ∈ radConsSet) :
    ∀ {n j : ℕ}, n ≤ 2 * N → j < M + N - n / 2 →
      radSymsState d dx lam w0 n j ∈ radConsSet := by
  intro n; induction n with
  | zero => intro j _ hj; simpa [radSymsState_zero] using hw0 j (by omega)
  | succ n ih =>
    intro j hn hj; rw [radSymsState_succ, radSymsStep_apply]; have hn' : n ≤ 2 * N := by omega
    rcases Nat.even_or_odd n with he | ho
    · simp only [he, ↓reduceIte]; rcases he with ⟨k, rfl⟩
      cases j with
      | zero =>
        have h0 := ih (j := 0) hn' (by omega)
        exact eulerStep_mem_radConsSet hd le_rfl hdx hlam (by simpa [mem_radConsSet] using h0) h0
          (Or.inl rfl)
      | succ m =>
        have hm_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        exact eulerStep_mem_radConsSet hd (by positivity) hdx hlam
          (ih (j := m) hn' (by omega)) (ih (j := m + 1) hn' (by omega))
          (Or.inr fun _ ↦ by nlinarith)
    · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte]; rcases ho with ⟨k, rfl⟩
      exact eulerStep_mem_radConsSet hd (by positivity) hdx hlam (ih hn' (by omega))
        (ih hn' (by omega)) (Or.inr fun _ ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) j])


/-- Odd-step symmetry condition in `RadSymS`: at every odd step `Odd n`, the boundary radial
momentum `b_{n,0}` vanishes (`(radSymsState d dx lam w0 n 0).2 = 0`). -/
theorem radSymsState_odd_zero_snd (d : ℕ) (dx lam : ℝ) (w0 : ℝ → ℝ × ℝ) {n : ℕ}
    (hn : Odd n) : (radSymsState d dx lam w0 n 0).2 = 0 := by
  obtain ⟨m, rfl⟩ := hn
  rw [radSymsState_succ, radSymsStep_apply]
  simp only [show Even (2 * m) from by simp, ↓reduceIte, eulerStep_zero]

/-- Grid-specialized admissibility preservation for `RadSymS` on `radDomain` (`Steps (I)–(IV)`). -/
theorem radSymsState_grid_mem_radConsSet {d : ℕ} (hd : ValidSpaceDim d) {tStar xStar : ℝ}
    {N : ℕ} (ht : 0 < tStar) (hx : 0 < xStar) (hN : tStar ≤ N * xStar) (w0 : ℝ → ℝ × ℝ)
    (hw0 : ∀ j < radM tStar xStar N + N, w0 (radStaggeredNode tStar xStar N 0 j) ∈ radConsSet)
    {n j : ℕ} (hn : n ≤ 2 * N) (hj : j < radM tStar xStar N + N - n / 2) :
    radSymsState d (radDeltaX tStar xStar N) (radLambda tStar xStar N) w0 n j ∈ radConsSet :=
  radSymsState_mem_radConsSet hd (radDeltaX_pos ht hx hN) (one_le_radLambda ht hx hN)
    w0 (radM tStar xStar N) N (fun i hi ↦ by
      rw [← radStaggeredNode_even tStar xStar N 0 i (by simp : Even 0)]; exact hw0 i hi) hn hj

/-- Stationary preservation of `eulerStep`: a constant rest state `(3 p₀, 0)` (`p₀ ≥ 0`) maps
to `(3 p₀, 0)` identically (`line 1100`). -/
theorem eulerStep_stationary {d : ℕ} (hd : ValidSpaceDim d) {xbar dx lam p₀ : ℝ}
    (hx : 0 ≤ xbar) (hlam : 1 ≤ lam) (hp₀ : 0 ≤ p₀) :
    eulerStep d (3 * p₀) 0 (3 * p₀) 0 xbar dx lam = (3 * p₀, 0) := by
  have hc : radMomentumFluxC (3 * p₀) 0 = p₀ := by
    have hθ : radTheta (p₀, 0) = (3 * p₀, 0) := by ext <;> simp [radTheta_fst, radTheta_snd]; ring
    simpa [hθ] using radMomentumFluxC_eq_prim hp₀ 0
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [eulerStep_zero]; simp
  · have hd_ne : (d : ℝ) - 1 ≠ 0 := by
      rcases validSpaceDim_iff d |>.mp hd with rfl | rfl <;> norm_num
    have hlam0 : lam ≠ 0 := (by linarith : 0 < lam).ne'
    have ha' : radEulerA d (3 * p₀) 0 (3 * p₀) 0 xbar dx lam = 3 * p₀ := by
      rw [radEulerA_apply]; simp only [hxpos, ↓reduceIte]; ring
    have hnu_q : radQtilde d xbar dx / ((d : ℝ) - 1) = 3 * lam * radNu d xbar dx lam := by
      rw [radNu_apply]; field_simp [hd_ne, hlam0]
    have hxi : radXi d (3 * p₀) 0 (3 * p₀) 0 xbar dx lam = -2 * (3 * p₀) * radNu d xbar dx lam := by
      rw [radXi_apply, hc, ha']
      rw [show (1 / 2 : ℝ) * (0 + p₀ / lam) * (1 - radQtilde d xbar dx / (↑d - 1)) +
            1 / 2 * (0 - p₀ / lam) * (1 + radQtilde d xbar dx / (↑d - 1)) -
            3 * p₀ * radNu d xbar dx lam =
          -(p₀ / lam) * (radQtilde d xbar dx / (↑d - 1)) - 3 * p₀ * radNu d xbar dx lam by ring,
        hnu_q]
      field_simp [hlam0]; ring
    have hrad : 4 * (3 * p₀) ^ 2 * (1 + 3 * radNu d xbar dx lam ^ 2) -
        3 * (-2 * (3 * p₀) * radNu d xbar dx lam) ^ 2 = (6 * p₀) ^ 2 := by ring
    rw [eulerStep_apply]; simp only [hxpos, ↓reduceIte]
    rw [ha', hxi, hrad, Real.sqrt_sq (by positivity)]
    ext <;> [rfl; (change (-2 * (3 * p₀) * radNu d xbar dx lam + radNu d xbar dx lam * (6 * p₀)) /
      (1 + 3 * radNu d xbar dx lam ^ 2) = 0; ring)]

/-- Stationary preservation for `RadSymS`: constant pressure `p₀ > 0` and zero velocity `v₀ = 0`
(`(a₀, b₀) = Θ(p₀, radUFromV 0) = (3 p₀, 0)`) are preserved at all steps (`line 1100`). -/
theorem radSymsState_stationary {d : ℕ} (hd : ValidSpaceDim d) {dx lam p₀ : ℝ}
    (hdx : 0 < dx) (hlam : 1 ≤ lam) (hp₀ : 0 < p₀) (w0 : ℝ → ℝ × ℝ)
    (hw0 : ∀ x, w0 x = radTheta (p₀, radUFromV 0)) :
    ∀ n j : ℕ, radSymsState d dx lam w0 n j = radTheta (p₀, radUFromV 0) := by
  have hconst : radTheta (p₀, radUFromV 0) = (3 * p₀, 0) := by
    ext <;> simp [radTheta_fst, radTheta_snd, radUFromV_apply]; ring
  intro n; induction n with
  | zero => intro j; rw [radSymsState_zero, hw0]
  | succ n ih =>
    intro j; rw [radSymsState_succ, radSymsStep_apply]
    rcases Nat.even_or_odd n with he | ho
    · simp only [he, ↓reduceIte]
      cases j with
      | zero =>
        dsimp only; rw [ih 0, hconst]
        simpa [hconst] using eulerStep_stationary hd le_rfl hlam hp₀.le
      | succ m =>
        dsimp only; rw [ih m, ih (m + 1), hconst]
        simpa [hconst] using eulerStep_stationary hd (by positivity) hlam hp₀.le
    · simp only [Nat.not_even_iff_odd.mpr ho, ↓reduceIte]; rw [ih j, ih (j + 1), hconst]
      simpa [hconst] using eulerStep_stationary hd (by positivity) hlam hp₀.le

end RadSymSScheme

end Papers.arxiv_2508_21427
