module

/- Source paper attribution (adapted work):
   Title: A Front Fixing Crank-Nicolson Finite Deference for the American Put Options Model
   Creators: Z. I. Ali, M. A. Abebe
   Source: arXiv:2512.06214 (2025-12-05), https://arxiv.org/abs/2512.06214
   Copyright: Copyright © 2025 Z. I. Ali, M. A. Abebe
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Set.Prod
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2512_06214.CrankNicolsonScheme
public import Papers.arxiv_2512_06214.FrontFixingModel
public import Papers.arxiv_2512_06214.TaylorTruncation

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Continuous
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.Basic

/-!
# Consistency and Local Truncation Error Analysis (Section 4.1)

Formalization of Section 4.1 (Definition 4.1 and Theorem 4.1) of Z. I. Ali and M. A. Abebe,
*A Front Fixing Crank-Nicolson Finite Deference for the American Put Options Model*
(`arXiv:2512.06214`, `cranck_Minyahil_30_07_2023_Final.tex`,
lines 571–674), using the finite-difference Taylor truncation bounds from
`Papers.arxiv_2512_06214.TaylorTruncation`:

1. **Interior Crank–Nicolson residual and consistency (Definition 4.1 & Theorem 4.1)**:
   - `interiorSchemeResidual`, `interiorSchemeResidual_def`: interior difference operator
     `F(V^{m+1}_n, X^{n+1}_f)` at `(y_m, τ_{n+1})`.
   - `cnInterior_consistency`, `cnInterior_consistency_of_solution`,
     `cnInterior_consistency_tendsto`: explicit `O(Δτ) + O(Δy^2)` local truncation error bound
     and convergence of `interiorSchemeResidual - cfFixedDomainOp` to `0` as `(Δτ, Δy) → (0, 0)`.
2. **Boundary Crank–Nicolson residual and consistency (`\eqref{tr12a}`–`\eqref{13}`)**:
   - `boundarySchemeResidual`, `boundarySchemeResidual_def`: ghost-eliminated boundary operator
     at `m = 0` derived from `cfFixedDomainOp_at_zero_eq`.
   - `boundaryScheme_consistency`, `boundaryScheme_consistency_of_solution`,
     `boundaryScheme_consistency_tendsto`: explicit `O(Δτ) + O(Δy)` bound (with ghost remainder
     `|(σ² / 6) * Δy * ∂³_y v(0)|`) and convergence of
     `boundarySchemeResidual - cfFixedDomainOp` to `0` as `(Δτ, Δy) → (0, 0)`.
3. **Unconditional non-degenerate witnesses**:
   - `consistency_witness`, `consistency_tendsto_witness`: instantiate both pointwise bounds and
     `(Δτ, Δy) → (0, 0)` convergence theorems on `paperBenchmarkParams` and smooth non-trivial
     `(v, Xf)`.

## Formalization Notes

- In Section 4.1 (lines 629–637 and 651–658), `(Δτ)^2 (d²X_f/dτ²)` is written for the first-order
  forward difference `O(Δτ)` of `X_f'`, the `r` term of `\eqref{eq4}` is omitted in lines 584–589
  and 640 (`v_n^{m+1}` vs `v_{n+1}^m`), and `\eqref{tr12a}`–`\eqref{12}` carry the boundary sign
  reversal from `\eqref{14}`–`\eqref{eq15}`; substituting `\eqref{eq16}` into `\eqref{12}` leaves
  an `O(Δy)` term `(σ²/6) Δy ∂³_y v(0)` unless the `(Δy/3) ∂³_y v(0)` truncation term in `T_2^0`
  is accounted for (`boundaryScheme_consistency`).
  See `Papers/arxiv_2512_06214/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2512_06214

open Filter Set
open scoped Topology

noncomputable section

/-! ### 1. Interior Crank–Nicolson Residual and Consistency (Definition 4.1, Theorem 4.1) -/

/-- Interior Crank–Nicolson difference operator `F(V^{m+1}_n, X^{n+1}_f)` approximating
`cfFixedDomainOp` at `(y_m, τ_{n+1})` (Definition 4.1, Section 4.1, lines 574–590). -/
def interiorSchemeResidual (p : BlackScholesParams) (α Δy Δτ : ℝ)
    (v : ℝ → ℝ → ℝ) (Xf : ℝ → ℝ) (n m : ℕ) : ℝ :=
  correctedCNWeightedLHS α Δτ (fun k j ↦ v (j * Δy) (k * Δτ)) n m *
      ((Real.exp ((α / (1 - α)) * Δτ) - 1) / (Δτ * α)) -
    cnSpatialHalfAvg p Δy Δτ (Xf (n * Δτ)) (Xf (((n + 1 : ℕ) : ℝ) * Δτ))
      (fun k j ↦ v (j * Δy) (k * Δτ)) n m

theorem interiorSchemeResidual_def (p : BlackScholesParams) (α Δy Δτ : ℝ)
    (v : ℝ → ℝ → ℝ) (Xf : ℝ → ℝ) (n m : ℕ) :
    interiorSchemeResidual p α Δy Δτ v Xf n m =
      correctedCNWeightedLHS α Δτ (fun k j ↦ v (j * Δy) (k * Δτ)) n m *
          ((Real.exp ((α / (1 - α)) * Δτ) - 1) / (Δτ * α)) -
        cnSpatialHalfAvg p Δy Δτ (Xf (n * Δτ)) (Xf (((n + 1 : ℕ) : ℝ) * Δτ))
          (fun k j ↦ v (j * Δy) (k * Δτ)) n m := by
  rw [interiorSchemeResidual]

/-- **Interior local truncation error bound (Theorem 4.1, Section 4.1, lines 592–646)**:
for any valid `p : BlackScholesParams`, `α ∈ (0, 1)`, smooth solution candidate `v : ℝ → ℝ → ℝ`
and positive free boundary `Xf : ℝ → ℝ` evaluated at interior grid point `(m, n)` with `1 ≤ m`
and `(y_m, τ_{n+1})` (`τ_{n+1} = (n + 1) * Δτ`, `y_m = m * Δy`), the interior local truncation
error comparing the Crank–Nicolson difference operator (with the Caputo–Fabrizio quadrature at
`τ_{n+1}` and spatial averaging between `n` and `n + 1`) against
`cfFixedDomainOp p α Xf v y_m τ_{n+1}` is bounded explicitly by `C_τ * Δτ + C_y * Δy ^ 2`, i.e.,
`O(Δτ) + O(Δy^2)`.

Here the grid values are `vg k j = v (j * Δy) (k * Δτ)` and `xfg k = Xf (k * Δτ)`. -/
theorem cnInterior_consistency (p : BlackScholesParams) {α Δy Δτ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ)
    (v : ℝ → ℝ → ℝ) (Xf : ℝ → ℝ)
    (hv_t : ∀ y, ContDiff ℝ 2 (fun t ↦ v y t))
    (hv_y : ∀ t, ContDiff ℝ 4 (fun y ↦ v y t))
    (hXf_c2 : ContDiff ℝ 2 Xf)
    (n m : ℕ) (hm : 1 ≤ m)
    {M₂t M₁t M₂x M₃y M₄y M₁y XfMin XfMax1 XfMax2 : ℝ}
    (hXf_low : ∀ t ∈ Icc (n * Δτ : ℝ) ((n + 1 : ℕ) * Δτ), XfMin ≤ Xf t)
    (hXf_min : 0 < XfMin)
    (hM₂t : ∀ t ∈ Icc (0 : ℝ) ((n + 1 : ℕ) * Δτ),
      |iteratedDeriv 2 (fun s ↦ v (m * Δy) s) t| ≤ M₂t)
    (hM₁t : ∀ t ∈ Icc (n * Δτ : ℝ) ((n + 1 : ℕ) * Δτ),
      |deriv (fun s ↦ v (m * Δy) s) t| ≤ M₁t)
    (hXf1 : ∀ t ∈ Icc (n * Δτ : ℝ) ((n + 1 : ℕ) * Δτ), |deriv Xf t| ≤ XfMax1)
    (hXf2 : ∀ t ∈ Icc (n * Δτ : ℝ) ((n + 1 : ℕ) * Δτ), |iteratedDeriv 2 Xf t| ≤ XfMax2)
    (hM₁y : ∀ k ∈ ({n, n + 1} : Finset ℕ),
      ∀ ξ ∈ Icc (((m - 1 : ℕ) : ℝ) * Δy) (((m + 1 : ℕ) : ℝ) * Δy),
        |deriv (fun u ↦ v u (k * Δτ)) ξ| ≤ M₁y)
    (hM₃y : ∀ k ∈ ({n, n + 1} : Finset ℕ),
      ∀ ξ ∈ Icc (((m - 1 : ℕ) : ℝ) * Δy) (((m + 1 : ℕ) : ℝ) * Δy),
        |iteratedDeriv 3 (fun u ↦ v u (k * Δτ)) ξ| ≤ M₃y)
    (hM₄y : ∀ k ∈ ({n, n + 1} : Finset ℕ),
      ∀ ξ ∈ Icc (((m - 1 : ℕ) : ℝ) * Δy) (((m + 1 : ℕ) : ℝ) * Δy),
        |iteratedDeriv 4 (fun u ↦ v u (k * Δτ)) ξ| ≤ M₄y)
    (hM_avg : ∀ t ∈ Icc (n * Δτ : ℝ) ((n + 1 : ℕ) * Δτ),
      |deriv (fun s ↦ (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u s) (m * Δy) +
        (p.r - p.σ ^ 2 / 2) * deriv (fun u ↦ v u s) (m * Δy) +
        (deriv Xf ((n + 1 : ℕ) * Δτ) / Xf ((n + 1 : ℕ) * Δτ)) * deriv (fun u ↦ v u s) (m * Δy))
      t| ≤ M₂x)
    (hv_t_sp : ContDiff ℝ 1 (fun t ↦
      (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u t) (m * Δy) +
      (p.r - p.σ ^ 2 / 2) * deriv (fun u ↦ v u t) (m * Δy) +
      (deriv Xf ((n + 1 : ℕ) * Δτ) / Xf ((n + 1 : ℕ) * Δτ)) * deriv (fun u ↦ v u t) (m * Δy))) :
    let vg : ℕ → ℕ → ℝ := fun k j ↦ v (j * Δy) (k * Δτ)
    let xfg : ℕ → ℝ := fun k ↦ Xf (k * Δτ)
    let tau1 := ((n + 1 : ℕ) : ℝ) * Δτ
    let ym := (m : ℝ) * Δy
    |(correctedCNWeightedLHS α Δτ vg n m * ((Real.exp ((α / (1 - α)) * Δτ) - 1) / (Δτ * α)) -
        cnSpatialHalfAvg p Δy Δτ (xfg n) (xfg (n + 1)) vg n m) -
      cfFixedDomainOp p α Xf v ym tau1| ≤
      ((1 / α) * M₂t + (p.r / 2) * M₁t + (M₂x / 2) +
        ((XfMax2 / 2) / XfMin + XfMax1 * XfMax1 / XfMin ^ 2) * M₁y) * Δτ +
      ((p.σ ^ 2 / 24) * M₄y +
        ((|p.r - p.σ ^ 2 / 2| + XfMax1 / XfMin) / 6) * M₃y) * Δy ^ 2 := by
  dsimp only
  set tau1 := ((n + 1 : ℕ) : ℝ) * Δτ
  set tau0 := (n : ℝ) * Δτ
  set ym := (m : ℝ) * Δy
  have htau_sub : tau1 - Δτ = tau0 := by dsimp only [tau1, tau0]; push_cast; ring
  have htau_icc : tau0 ∈ Icc tau0 tau1 := ⟨le_rfl, by rw [← htau_sub]; linarith⟩
  have htau1_icc : tau1 ∈ Icc tau0 tau1 := ⟨by rw [← htau_sub]; linarith, le_rfl⟩
  have hXfMax1_nn : 0 ≤ XfMax1 := le_trans (abs_nonneg _) (hXf1 tau1 htau1_icc)
  have hXfMax2_nn : 0 ≤ XfMax2 := le_trans (abs_nonneg _) (hXf2 tau1 htau1_icc)
  have h_cf_eq : correctedCNWeightedLHS α Δτ (fun k j ↦ v (j * Δy) (k * Δτ)) n m *
      ((Real.exp ((α / (1 - α)) * Δτ) - 1) / (Δτ * α)) =
      cfQuadrature α Δτ (fun t ↦ v ym t) (n + 1) := by
    rw [correctedCNWeightedLHS_def, cfQuadrature_def, mul_comm]
  have h_cf_err : |cfQuadrature α Δτ (fun t ↦ v ym t) (n + 1) -
      caputoFabrizioDeriv α (fun t ↦ v ym t) tau1| ≤ (1 / α) * M₂t * Δτ :=
    abs_cfQuadrature_sub_caputoFabrizioDeriv_le hα0 hα1 hΔτ (hv_t ym).contDiffOn hM₂t
  have h_rv_err : |((v ym tau1 + v ym tau0) / 2) - v ym tau1| ≤ (M₁t / 2) * Δτ := by
    have h := timeAvg_sub_eval_le hΔτ ((hv_t ym).of_le (by norm_num))
      (fun ξ hξ ↦ hM₁t ξ (htau_sub ▸ hξ))
    rwa [htau_sub] at h
  have hXf_n_pos : 0 < Xf tau0 := hXf_min.trans_le (hXf_low tau0 htau_icc)
  have hXf_n1_pos : 0 < Xf tau1 := hXf_min.trans_le (hXf_low tau1 htau1_icc)
  have hXf_diff_bound : |(Xf tau1 - Xf tau0) / Δτ - deriv Xf tau1| ≤ (XfMax2 / 2) * Δτ := by
    have h := backwardDiff_sub_deriv_le hΔτ hXf_c2 (fun ξ hξ ↦ hXf2 ξ (htau_sub ▸ hξ))
    rwa [htau_sub] at h
  have hXf_lip : |Xf tau1 - Xf tau0| ≤ XfMax1 * Δτ := by
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope Xf (deriv Xf)
      (by rw [← htau_sub]; linarith : tau0 < tau1) hXf_c2.continuous.continuousOn
      (fun ξ _ ↦ (hXf_c2.differentiable (by norm_num) ξ).hasDerivAt)
    rw [show tau1 - tau0 = Δτ by rw [← htau_sub]; ring, eq_div_iff hΔτ.ne'] at hξ_eq
    rw [← hξ_eq, abs_mul, abs_of_pos hΔτ]
    exact mul_le_mul_of_nonneg_right (hXf1 ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩) hΔτ.le
  have h_drift_err : |(Xf tau1 - Xf tau0) / (Δτ * Xf tau0) - deriv Xf tau1 / Xf tau1| ≤
      ((XfMax2 / 2) / XfMin + XfMax1 * XfMax1 / XfMin ^ 2) * Δτ := by
    have hsplit : (Xf tau1 - Xf tau0) / (Δτ * Xf tau0) - deriv Xf tau1 / Xf tau1 =
        ((Xf tau1 - Xf tau0) / Δτ - deriv Xf tau1) / Xf tau0 +
          deriv Xf tau1 * (Xf tau1 - Xf tau0) / (Xf tau0 * Xf tau1) := by
      field_simp [hΔτ.ne', hXf_n_pos.ne', hXf_n1_pos.ne']; ring
    have h1 : |((Xf tau1 - Xf tau0) / Δτ - deriv Xf tau1) / Xf tau0| ≤
        (XfMax2 / 2) * Δτ / XfMin := by
      rw [abs_div, abs_of_pos hXf_n_pos]
      exact div_le_div₀ (by positivity) hXf_diff_bound hXf_min (hXf_low tau0 htau_icc)
    have h2 : |deriv Xf tau1 * (Xf tau1 - Xf tau0) / (Xf tau0 * Xf tau1)| ≤
        XfMax1 * (XfMax1 * Δτ) / XfMin ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hXf_n_pos hXf_n1_pos)]
      have hden : XfMin ^ 2 ≤ Xf tau0 * Xf tau1 := by
        nlinarith [hXf_low tau0 htau_icc, hXf_low tau1 htau1_icc, sq_nonneg XfMin]
      exact div_le_div₀ (by positivity)
        (mul_le_mul (hXf1 tau1 htau1_icc) hXf_lip (abs_nonneg _) hXfMax1_nn)
        (sq_pos_of_pos hXf_min) hden
    rw [hsplit]
    linarith [abs_add_le (((Xf tau1 - Xf tau0) / Δτ - deriv Xf tau1) / Xf tau0)
      (deriv Xf tau1 * (Xf tau1 - Xf tau0) / (Xf tau0 * Xf tau1)),
      show (XfMax2 / 2) * Δτ / XfMin + XfMax1 * (XfMax1 * Δτ) / XfMin ^ 2 =
        ((XfMax2 / 2) / XfMin + XfMax1 * XfMax1 / XfMin ^ 2) * Δτ from by ring]
  have hm_plus : ((m + 1 : ℕ) : ℝ) * Δy = ym + Δy := by push_cast; ring
  have hm_minus : ((m - 1 : ℕ) : ℝ) * Δy = ym - Δy := by
    rw [Nat.cast_sub hm]; dsimp only [ym]; push_cast; ring
  have hy_icc : Icc (ym - Δy) (ym + Δy) =
      Icc (((m - 1 : ℕ) : ℝ) * Δy) (((m + 1 : ℕ) : ℝ) * Δy) := by rw [hm_plus, hm_minus]
  have hM₃y_nn : 0 ≤ M₃y := le_trans (abs_nonneg _) (hM₃y n (by simp) ym
    ⟨by rw [hm_minus]; linarith, by rw [hm_plus]; linarith⟩)
  have h_d2 : ∀ k ∈ ({n, n + 1} : Finset ℕ),
      |((v ((m + 1 : ℕ) * Δy) (k * Δτ) - 2 * v ym (k * Δτ) + v ((m - 1 : ℕ) * Δy) (k * Δτ)) /
          Δy ^ 2) - iteratedDeriv 2 (fun u ↦ v u (k * Δτ)) ym| ≤ (M₄y / 12) * Δy ^ 2 := by
    intro k hk; rw [hm_plus, hm_minus]
    exact centralSecondDiff_sub_iteratedDeriv2_le hΔy (hv_y (k * Δτ))
      (fun ξ hξ ↦ hM₄y k hk ξ (hy_icc ▸ hξ))
  have h_d1 : ∀ k ∈ ({n, n + 1} : Finset ℕ),
      |((v ((m + 1 : ℕ) * Δy) (k * Δτ) - v ((m - 1 : ℕ) * Δy) (k * Δτ)) / (2 * Δy)) -
          deriv (fun u ↦ v u (k * Δτ)) ym| ≤ (M₃y / 6) * Δy ^ 2 := by
    intro k hk; rw [hm_plus, hm_minus]
    exact centralFirstDiff_sub_deriv_le hΔy ((hv_y (k * Δτ)).of_le (by norm_num))
      (fun ξ hξ ↦ hM₃y k hk ξ (hy_icc ▸ hξ))
  have h_d1_bound : ∀ k ∈ ({n, n + 1} : Finset ℕ),
      |((v ((m + 1 : ℕ) * Δy) (k * Δτ) - v ((m - 1 : ℕ) * Δy) (k * Δτ)) / (2 * Δy))| ≤ M₁y := by
    intro k hk
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ v u (k * Δτ))
      (deriv (fun u ↦ v u (k * Δτ))) (by linarith : ym - Δy < ym + Δy)
      (hv_y (k * Δτ)).continuous.continuousOn
      (fun ξ _ ↦ ((hv_y (k * Δτ)).differentiable (by norm_num) ξ).hasDerivAt)
    rw [show ym + Δy - (ym - Δy) = 2 * Δy by ring] at hξ_eq
    rw [hm_plus, hm_minus, ← hξ_eq]
    exact hM₁y k hk ξ (hy_icc ▸ ⟨hξ_mem.1.le, hξ_mem.2.le⟩)
  set G : ℝ → ℝ := fun t ↦
    (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u t) ym +
    (p.r - p.σ ^ 2 / 2) * deriv (fun u ↦ v u t) ym +
    (deriv Xf tau1 / Xf tau1) * deriv (fun u ↦ v u t) ym
  have hG_avg : |(G tau1 + G tau0) / 2 - G tau1| ≤ (M₂x / 2) * Δτ := by
    have h := timeAvg_sub_eval_le hΔτ hv_t_sp (fun ξ hξ ↦ hM_avg ξ (htau_sub ▸ hξ))
    rwa [htau_sub] at h
  set d := (Xf tau1 - Xf tau0) / (Δτ * Xf tau0) - deriv Xf tau1 / Xf tau1
  set D2_1 := (v ((m + 1 : ℕ) * Δy) tau1 - 2 * v ym tau1 + v ((m - 1 : ℕ) * Δy) tau1) / Δy ^ 2
  set D2_0 := (v ((m + 1 : ℕ) * Δy) tau0 - 2 * v ym tau0 + v ((m - 1 : ℕ) * Δy) tau0) / Δy ^ 2
  set D1_1 := (v ((m + 1 : ℕ) * Δy) tau1 - v ((m - 1 : ℕ) * Δy) tau1) / (2 * Δy)
  set D1_0 := (v ((m + 1 : ℕ) * Δy) tau0 - v ((m - 1 : ℕ) * Δy) tau0) / (2 * Δy)
  have h_split_id :
      (correctedCNWeightedLHS α Δτ (fun k j ↦ v (j * Δy) (k * Δτ)) n m *
          ((Real.exp ((α / (1 - α)) * Δτ) - 1) / (Δτ * α)) -
        cnSpatialHalfAvg p Δy Δτ (Xf tau0) (Xf tau1) (fun k j ↦ v (j * Δy) (k * Δτ)) n m) -
        cfFixedDomainOp p α Xf v ym tau1 =
      (cfQuadrature α Δτ (fun t ↦ v ym t) (n + 1) - caputoFabrizioDeriv α (fun t ↦ v ym t) tau1) +
      p.r * ((v ym tau1 + v ym tau0) / 2 - v ym tau1) - d * ((D1_1 + D1_0) / 2) -
      (1 / 2) * p.σ ^ 2 * ((D2_1 - iteratedDeriv 2 (fun u ↦ v u tau1) ym +
          (D2_0 - iteratedDeriv 2 (fun u ↦ v u tau0) ym)) / 2) -
      (p.r - p.σ ^ 2 / 2 + deriv Xf tau1 / Xf tau1) *
        ((D1_1 - deriv (fun u ↦ v u tau1) ym + (D1_0 - deriv (fun u ↦ v u tau0) ym)) / 2) -
      ((G tau1 + G tau0) / 2 - G tau1) := by
    rw [h_cf_eq, cnSpatialHalfAvg_def, cfFixedDomainOp_def]
    dsimp only [D2_1, D2_0, D1_1, D1_0, d, G, ym, tau1, tau0]; push_cast; ring
  have hD1_avg : |(D1_1 + D1_0) / 2| ≤ M₁y := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le D1_1 D1_0, h_d1_bound (n + 1) (by simp), h_d1_bound n (by simp)]
  have hd_prod : |d * ((D1_1 + D1_0) / 2)| ≤
      ((XfMax2 / 2) / XfMin + XfMax1 * XfMax1 / XfMin ^ 2) * M₁y * Δτ := by
    rw [abs_mul]; linarith [mul_le_mul h_drift_err hD1_avg (abs_nonneg _) (by positivity)]
  have hD2_err : |(1 / 2) * p.σ ^ 2 * ((D2_1 - iteratedDeriv 2 (fun u ↦ v u tau1) ym +
      (D2_0 - iteratedDeriv 2 (fun u ↦ v u tau0) ym)) / 2)| ≤ (p.σ ^ 2 / 24) * M₄y * Δy ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * p.σ ^ 2),
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hdiv : |D2_1 - iteratedDeriv 2 (fun u ↦ v u tau1) ym +
        (D2_0 - iteratedDeriv 2 (fun u ↦ v u tau0) ym)| / 2 ≤ (M₄y / 12) * Δy ^ 2 := by
      linarith [(abs_add_le _ _).trans (add_le_add (h_d2 (n + 1) (by simp)) (h_d2 n (by simp)))]
    linarith [mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ (1 / 2) * p.σ ^ 2)]
  have hD1_err : |(p.r - p.σ ^ 2 / 2 + deriv Xf tau1 / Xf tau1) *
      ((D1_1 - deriv (fun u ↦ v u tau1) ym + (D1_0 - deriv (fun u ↦ v u tau0) ym)) / 2)| ≤
      ((|p.r - p.σ ^ 2 / 2| + XfMax1 / XfMin) / 6) * M₃y * Δy ^ 2 := by
    have hcoef : |p.r - p.σ ^ 2 / 2 + deriv Xf tau1 / Xf tau1| ≤
        |p.r - p.σ ^ 2 / 2| + XfMax1 / XfMin := by
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_div, abs_of_pos hXf_n1_pos]
      exact div_le_div₀ hXfMax1_nn (hXf1 tau1 htau1_icc) hXf_min (hXf_low tau1 htau1_icc)
    have hadd : |(D1_1 - deriv (fun u ↦ v u tau1) ym +
        (D1_0 - deriv (fun u ↦ v u tau0) ym)) / 2| ≤ (M₃y / 6) * Δy ^ 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [(abs_add_le _ _).trans (add_le_add (h_d1 (n + 1) (by simp)) (h_d1 n (by simp)))]
    rw [abs_mul]; linarith [mul_le_mul hcoef hadd (abs_nonneg _) (by positivity)]
  have hrv : |p.r * ((v ym tau1 + v ym tau0) / 2 - v ym tau1)| ≤ (p.r / 2) * M₁t * Δτ := by
    rw [abs_mul, abs_of_nonneg p.hr]; linarith [mul_le_mul_of_nonneg_left h_rv_err p.hr]
  have htri1 : ∀ a b c d e f : ℝ,
      |a + b - c - d - e - f| ≤ |a| + |b| + |c| + |d| + |e| + |f| := fun a b c d e f ↦ by
    linarith [abs_sub (a + b - c - d - e) f, abs_sub (a + b - c - d) e,
      abs_sub (a + b - c) d, abs_sub (a + b) c, abs_add_le a b]
  rw [h_split_id]
  exact (htri1 _ _ _ _ _ _).trans (by linarith [h_cf_err, hrv, hd_prod, hD2_err, hD1_err, hG_avg])

/-- **Interior local truncation error on an exact PDE solution (Definition 4.1 & Theorem 4.1)**:
when `(v, Xf)` satisfies `cfFixedDomainOp p α Xf v (m * Δy) ((n + 1) * Δτ) = 0`, the interior
scheme residual `interiorSchemeResidual p α Δy Δτ v Xf n m` satisfies the explicit
`O(Δτ) + O(Δy^2)` local truncation error bound. -/
theorem cnInterior_consistency_of_solution (p : BlackScholesParams) {α Δy Δτ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ)
    (v : ℝ → ℝ → ℝ) (Xf : ℝ → ℝ)
    (hv_t : ∀ y, ContDiff ℝ 2 (fun t ↦ v y t))
    (hv_y : ∀ t, ContDiff ℝ 4 (fun y ↦ v y t))
    (hXf_c2 : ContDiff ℝ 2 Xf)
    (n m : ℕ) (hm : 1 ≤ m)
    (hpde : cfFixedDomainOp p α Xf v ((m : ℝ) * Δy) (((n + 1 : ℕ) : ℝ) * Δτ) = 0)
    {M₂t M₁t M₂x M₃y M₄y M₁y XfMin XfMax1 XfMax2 : ℝ}
    (hXf_low : ∀ t ∈ Icc (n * Δτ : ℝ) ((n + 1 : ℕ) * Δτ), XfMin ≤ Xf t)
    (hXf_min : 0 < XfMin)
    (hM₂t : ∀ t ∈ Icc (0 : ℝ) ((n + 1 : ℕ) * Δτ),
      |iteratedDeriv 2 (fun s ↦ v (m * Δy) s) t| ≤ M₂t)
    (hM₁t : ∀ t ∈ Icc (n * Δτ : ℝ) ((n + 1 : ℕ) * Δτ),
      |deriv (fun s ↦ v (m * Δy) s) t| ≤ M₁t)
    (hXf1 : ∀ t ∈ Icc (n * Δτ : ℝ) ((n + 1 : ℕ) * Δτ), |deriv Xf t| ≤ XfMax1)
    (hXf2 : ∀ t ∈ Icc (n * Δτ : ℝ) ((n + 1 : ℕ) * Δτ), |iteratedDeriv 2 Xf t| ≤ XfMax2)
    (hM₁y : ∀ k ∈ ({n, n + 1} : Finset ℕ),
      ∀ ξ ∈ Icc (((m - 1 : ℕ) : ℝ) * Δy) (((m + 1 : ℕ) : ℝ) * Δy),
        |deriv (fun u ↦ v u (k * Δτ)) ξ| ≤ M₁y)
    (hM₃y : ∀ k ∈ ({n, n + 1} : Finset ℕ),
      ∀ ξ ∈ Icc (((m - 1 : ℕ) : ℝ) * Δy) (((m + 1 : ℕ) : ℝ) * Δy),
        |iteratedDeriv 3 (fun u ↦ v u (k * Δτ)) ξ| ≤ M₃y)
    (hM₄y : ∀ k ∈ ({n, n + 1} : Finset ℕ),
      ∀ ξ ∈ Icc (((m - 1 : ℕ) : ℝ) * Δy) (((m + 1 : ℕ) : ℝ) * Δy),
        |iteratedDeriv 4 (fun u ↦ v u (k * Δτ)) ξ| ≤ M₄y)
    (hM_avg : ∀ t ∈ Icc (n * Δτ : ℝ) ((n + 1 : ℕ) * Δτ),
      |deriv (fun s ↦ (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u s) (m * Δy) +
        (p.r - p.σ ^ 2 / 2) * deriv (fun u ↦ v u s) (m * Δy) +
        (deriv Xf ((n + 1 : ℕ) * Δτ) / Xf ((n + 1 : ℕ) * Δτ)) * deriv (fun u ↦ v u s) (m * Δy))
      t| ≤ M₂x)
    (hv_t_sp : ContDiff ℝ 1 (fun t ↦
      (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u t) (m * Δy) +
      (p.r - p.σ ^ 2 / 2) * deriv (fun u ↦ v u t) (m * Δy) +
      (deriv Xf ((n + 1 : ℕ) * Δτ) / Xf ((n + 1 : ℕ) * Δτ)) * deriv (fun u ↦ v u t) (m * Δy))) :
    |interiorSchemeResidual p α Δy Δτ v Xf n m| ≤
      ((1 / α) * M₂t + (p.r / 2) * M₁t + (M₂x / 2) +
        ((XfMax2 / 2) / XfMin + XfMax1 * XfMax1 / XfMin ^ 2) * M₁y) * Δτ +
      ((p.σ ^ 2 / 24) * M₄y +
        ((|p.r - p.σ ^ 2 / 2| + XfMax1 / XfMin) / 6) * M₃y) * Δy ^ 2 := by
  have h := cnInterior_consistency p hα0 hα1 hΔy hΔτ v Xf hv_t hv_y hXf_c2 n m hm
    hXf_low hXf_min hM₂t hM₁t hXf1 hXf2 hM₁y hM₃y hM₄y hM_avg hv_t_sp
  dsimp only at h
  rw [hpde, sub_zero] at h
  rw [interiorSchemeResidual_def]
  exact h

/-- Convergence of the interior local truncation error to `0` as `(Δτ, Δy) → (0, 0)` on positive
step sizes with uniform derivative bounds on `[0, Y] × [0, T]` (`\eqref{tr2121}`, line 580). -/
theorem cnInterior_consistency_tendsto (p : BlackScholesParams) {α T Y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (v : ℝ → ℝ → ℝ) (Xf : ℝ → ℝ)
    (hv_t : ∀ y, ContDiff ℝ 2 (fun t ↦ v y t))
    (hv_y : ∀ t, ContDiff ℝ 4 (fun y ↦ v y t))
    (hXf_c2 : ContDiff ℝ 2 Xf)
    (hv_ty_c1 : ∀ y ∈ Icc 0 Y, ContDiff ℝ 1 (fun t ↦ deriv (fun u ↦ v u t) y))
    (hv_tyy_c1 : ∀ y ∈ Icc 0 Y, ContDiff ℝ 1 (fun t ↦ iteratedDeriv 2 (fun u ↦ v u t) y))
    {M₂t M₁t Mty Mtyy M₃y M₄y M₁y XfMin XfMax1 XfMax2 : ℝ}
    (hXf_low : ∀ t ∈ Icc 0 T, XfMin ≤ Xf t)
    (hXf_min : 0 < XfMin)
    (hM₂t : ∀ y ∈ Icc 0 Y, ∀ t ∈ Icc 0 T, |iteratedDeriv 2 (fun s ↦ v y s) t| ≤ M₂t)
    (hM₁t : ∀ y ∈ Icc 0 Y, ∀ t ∈ Icc 0 T, |deriv (fun s ↦ v y s) t| ≤ M₁t)
    (hXf1 : ∀ t ∈ Icc 0 T, |deriv Xf t| ≤ XfMax1)
    (hXf2 : ∀ t ∈ Icc 0 T, |iteratedDeriv 2 Xf t| ≤ XfMax2)
    (hM₁y : ∀ t ∈ Icc 0 T, ∀ ξ ∈ Icc 0 Y, |deriv (fun u ↦ v u t) ξ| ≤ M₁y)
    (hM₃y : ∀ t ∈ Icc 0 T, ∀ ξ ∈ Icc 0 Y, |iteratedDeriv 3 (fun u ↦ v u t) ξ| ≤ M₃y)
    (hM₄y : ∀ t ∈ Icc 0 T, ∀ ξ ∈ Icc 0 Y, |iteratedDeriv 4 (fun u ↦ v u t) ξ| ≤ M₄y)
    (hMty : ∀ y ∈ Icc 0 Y, ∀ t ∈ Icc 0 T,
      |deriv (fun s ↦ deriv (fun u ↦ v u s) y) t| ≤ Mty)
    (hMtyy : ∀ y ∈ Icc 0 Y, ∀ t ∈ Icc 0 T,
      |deriv (fun s ↦ iteratedDeriv 2 (fun u ↦ v u s) y) t| ≤ Mtyy)
    (n m : ℝ × ℝ → ℕ)
    (hgrid : ∀ᶠ q in 𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0),
      1 ≤ m q ∧ ((m q + 1 : ℕ) : ℝ) * q.2 ≤ Y ∧ ((n q + 1 : ℕ) : ℝ) * q.1 ≤ T) :
    Tendsto
      (fun q : ℝ × ℝ ↦ interiorSchemeResidual p α q.2 q.1 v Xf (n q) (m q) -
        cfFixedDomainOp p α Xf v ((m q : ℝ) * q.2) (((n q + 1 : ℕ) : ℝ) * q.1))
      (𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0)) (𝓝 0) := by
  set M₂x : ℝ := (1 / 2) * p.σ ^ 2 * Mtyy + (|p.r - p.σ ^ 2 / 2| + XfMax1 / XfMin) * Mty
  set Cτ : ℝ := (1 / α) * M₂t + (p.r / 2) * M₁t + (M₂x / 2) +
    ((XfMax2 / 2) / XfMin + XfMax1 * XfMax1 / XfMin ^ 2) * M₁y
  set Cy : ℝ := (p.σ ^ 2 / 24) * M₄y + ((|p.r - p.σ ^ 2 / 2| + XfMax1 / XfMin) / 6) * M₃y
  set l : Filter (ℝ × ℝ) := 𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0)
  have hB_cont : Continuous (fun q : ℝ × ℝ ↦ Cτ * q.1 + Cy * q.2 ^ 2) := by fun_prop
  have hB_tendsto : Tendsto (fun q : ℝ × ℝ ↦ Cτ * q.1 + Cy * q.2 ^ 2) l (𝓝 0) := by
    have h0 : Tendsto (fun q : ℝ × ℝ ↦ Cτ * q.1 + Cy * q.2 ^ 2) (𝓝 (0, 0)) (𝓝 0) := by
      simpa using hB_cont.tendsto (0, 0)
    exact h0.mono_left nhdsWithin_le_nhds
  have h_bound : ∀ᶠ q : ℝ × ℝ in l,
      |interiorSchemeResidual p α q.2 q.1 v Xf (n q) (m q) -
        cfFixedDomainOp p α Xf v ((m q : ℝ) * q.2) (((n q + 1 : ℕ) : ℝ) * q.1)| ≤
        Cτ * q.1 + Cy * q.2 ^ 2 := by
    filter_upwards [eventually_mem_nhdsWithin, hgrid] with q hq ⟨hm, hmY, hnT⟩
    have hq1 : 0 < q.1 := hq.1
    have hq2 : 0 < q.2 := hq.2
    have hy_mem : (m q : ℝ) * q.2 ∈ Icc 0 Y := ⟨by positivity, by
      calc (m q : ℝ) * q.2 ≤ ((m q + 1 : ℕ) : ℝ) * q.2 := by
            gcongr; exact_mod_cast Nat.le_succ (m q)
        _ ≤ Y := hmY⟩
    have htau1_mem : ((n q + 1 : ℕ) : ℝ) * q.1 ∈ Icc 0 T := ⟨by positivity, hnT⟩
    have htau_sub :
        ∀ t ∈ Icc ((n q : ℝ) * q.1) (((n q + 1 : ℕ) : ℝ) * q.1), t ∈ Icc 0 T :=
      fun t ht ↦ ⟨le_trans (by positivity) ht.1, ht.2.trans hnT⟩
    have htau0_sub :
        ∀ t ∈ Icc (0 : ℝ) (((n q + 1 : ℕ) : ℝ) * q.1), t ∈ Icc 0 T :=
      fun t ht ↦ ⟨ht.1, ht.2.trans hnT⟩
    have hk_mem : ∀ k ∈ ({n q, n q + 1} : Finset ℕ), (k : ℝ) * q.1 ∈ Icc 0 T := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk1
      · exact htau_sub _ ⟨le_rfl, by gcongr; exact_mod_cast Nat.le_succ (n q)⟩
      · rw [Finset.mem_singleton.mp hk1]
        exact htau1_mem
    have hxi_mem :
        ∀ ξ ∈ Icc (((m q - 1 : ℕ) : ℝ) * q.2) (((m q + 1 : ℕ) : ℝ) * q.2), ξ ∈ Icc 0 Y :=
      fun ξ hξ ↦ ⟨le_trans (by positivity) hξ.1, hξ.2.trans hmY⟩
    have hv_t_sp : ContDiff ℝ 1 (fun t ↦
        (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u t) ((m q : ℝ) * q.2) +
        (p.r - p.σ ^ 2 / 2) * deriv (fun u ↦ v u t) ((m q : ℝ) * q.2) +
        (deriv Xf (((n q + 1 : ℕ) : ℝ) * q.1) / Xf (((n q + 1 : ℕ) : ℝ) * q.1)) *
          deriv (fun u ↦ v u t) ((m q : ℝ) * q.2)) :=
      ((contDiff_const.mul (hv_tyy_c1 _ hy_mem)).add
        (contDiff_const.mul (hv_ty_c1 _ hy_mem))).add
        (contDiff_const.mul (hv_ty_c1 _ hy_mem))
    have hM_avg : ∀ t ∈ Icc ((n q : ℝ) * q.1) (((n q + 1 : ℕ) : ℝ) * q.1),
        |deriv (fun s ↦
          (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u s) ((m q : ℝ) * q.2) +
          (p.r - p.σ ^ 2 / 2) * deriv (fun u ↦ v u s) ((m q : ℝ) * q.2) +
          (deriv Xf (((n q + 1 : ℕ) : ℝ) * q.1) / Xf (((n q + 1 : ℕ) : ℝ) * q.1)) *
            deriv (fun u ↦ v u s) ((m q : ℝ) * q.2)) t| ≤ M₂x := by
      intro t ht
      have ht' : t ∈ Icc 0 T := htau_sub t ht
      set d2 := deriv (fun s ↦ iteratedDeriv 2 (fun u ↦ v u s) ((m q : ℝ) * q.2)) t
      set d1 := deriv (fun s ↦ deriv (fun u ↦ v u s) ((m q : ℝ) * q.2)) t
      set c := deriv Xf (((n q + 1 : ℕ) : ℝ) * q.1) / Xf (((n q + 1 : ℕ) : ℝ) * q.1)
      have hd1 : HasDerivAt (fun s ↦ iteratedDeriv 2 (fun u ↦ v u s) ((m q : ℝ) * q.2)) d2 t :=
        ((hv_tyy_c1 _ hy_mem).differentiable_one t).hasDerivAt
      have hd2 : HasDerivAt (fun s ↦ deriv (fun u ↦ v u s) ((m q : ℝ) * q.2)) d1 t :=
        ((hv_ty_c1 _ hy_mem).differentiable_one t).hasDerivAt
      have hcomb : HasDerivAt (fun s ↦
          (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u s) ((m q : ℝ) * q.2) +
          (p.r - p.σ ^ 2 / 2) * deriv (fun u ↦ v u s) ((m q : ℝ) * q.2) +
          c * deriv (fun u ↦ v u s) ((m q : ℝ) * q.2))
          ((1 / 2) * p.σ ^ 2 * d2 + (p.r - p.σ ^ 2 / 2) * d1 + c * d1) t :=
        ((hd1.const_mul _).add (hd2.const_mul _)).add (hd2.const_mul _)
      rw [hcomb.deriv]
      have hsplit : (1 / 2) * p.σ ^ 2 * d2 + (p.r - p.σ ^ 2 / 2) * d1 + c * d1 =
          (1 / 2) * p.σ ^ 2 * d2 + (p.r - p.σ ^ 2 / 2 + c) * d1 := by ring
      rw [hsplit]
      have hXf_pos : 0 < Xf (((n q + 1 : ℕ) : ℝ) * q.1) :=
        hXf_min.trans_le (hXf_low _ htau1_mem)
      have hXf1_bd : |deriv Xf (((n q + 1 : ℕ) : ℝ) * q.1)| ≤ XfMax1 := hXf1 _ htau1_mem
      have hXfMax1_nn : 0 ≤ XfMax1 := le_trans (abs_nonneg _) hXf1_bd
      have hc_bd : |c| ≤ XfMax1 / XfMin := by
        dsimp only [c]
        rw [abs_div, abs_of_pos hXf_pos]
        exact div_le_div₀ hXfMax1_nn hXf1_bd hXf_min (hXf_low _ htau1_mem)
      have hcoeff : |p.r - p.σ ^ 2 / 2 + c| ≤ |p.r - p.σ ^ 2 / 2| + XfMax1 / XfMin :=
        (abs_add_le _ _).trans (add_le_add_right hc_bd _)
      have hd2_bd : |d2| ≤ Mtyy := hMtyy _ hy_mem t ht'
      have hd1_bd : |d1| ≤ Mty := hMty _ hy_mem t ht'
      have h1 : |(1 / 2) * p.σ ^ 2 * d2| ≤ (1 / 2) * p.σ ^ 2 * Mtyy := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hd2_bd (by positivity)
      have h2 : |(p.r - p.σ ^ 2 / 2 + c) * d1| ≤
          (|p.r - p.σ ^ 2 / 2| + XfMax1 / XfMin) * Mty := by
        rw [abs_mul]
        exact mul_le_mul hcoeff hd1_bd (abs_nonneg _) (by positivity)
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
    have hcons := cnInterior_consistency p hα0 hα1 hq2 hq1 v Xf hv_t hv_y hXf_c2
      (n q) (m q) hm
      (fun t ht ↦ hXf_low t (htau_sub t ht))
      hXf_min
      (fun t ht ↦ hM₂t _ hy_mem t (htau0_sub t ht))
      (fun t ht ↦ hM₁t _ hy_mem t (htau_sub t ht))
      (fun t ht ↦ hXf1 t (htau_sub t ht))
      (fun t ht ↦ hXf2 t (htau_sub t ht))
      (fun k hk ξ hξ ↦ hM₁y _ (hk_mem k hk) ξ (hxi_mem ξ hξ))
      (fun k hk ξ hξ ↦ hM₃y _ (hk_mem k hk) ξ (hxi_mem ξ hξ))
      (fun k hk ξ hξ ↦ hM₄y _ (hk_mem k hk) ξ (hxi_mem ξ hξ))
      hM_avg hv_t_sp
    dsimp only at hcons
    rw [interiorSchemeResidual_def]
    exact hcons
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [neg_zero] using hB_tendsto.neg) hB_tendsto ?_ ?_
  · exact h_bound.mono fun _ h ↦ (abs_le.mp h).1
  · exact h_bound.mono fun _ h ↦ (abs_le.mp h).2

/-! ### 2. Boundary Crank–Nicolson Residual and Consistency (`\eqref{tr12a}`–`\eqref{13}`) -/

/-- Consistent boundary operator `F_3` at `m = 0` after eliminating the ghost node `v^{-1}`
using `v(0, t) = 1 - X_f(t)` and `∂_y v(0, t) = -X_f(t)` (`cfFixedDomainOp_at_zero_eq`). -/
def boundarySchemeResidual (p : BlackScholesParams) (α Δy Δτ : ℝ)
    (v : ℝ → ℝ → ℝ) (Xf : ℝ → ℝ) (n : ℕ) : ℝ :=
  cfQuadrature α Δτ (fun s ↦ 1 - Xf s) (n + 1) -
    (1 / 2) * p.σ ^ 2 *
      (((v Δy ((n + 1 : ℕ) * Δτ) - (1 - Xf ((n + 1 : ℕ) * Δτ)) +
          Δy * Xf ((n + 1 : ℕ) * Δτ)) / Δy ^ 2) +
        ((v Δy (n * Δτ) - (1 - Xf (n * Δτ)) + Δy * Xf (n * Δτ)) / Δy ^ 2)) -
    (p.σ ^ 2 / 2) * ((Xf ((n + 1 : ℕ) * Δτ) + Xf (n * Δτ)) / 2) +
    (Xf ((n + 1 : ℕ) * Δτ) - Xf (n * Δτ)) / Δτ + p.r

theorem boundarySchemeResidual_def (p : BlackScholesParams) (α Δy Δτ : ℝ)
    (v : ℝ → ℝ → ℝ) (Xf : ℝ → ℝ) (n : ℕ) :
    boundarySchemeResidual p α Δy Δτ v Xf n =
      cfQuadrature α Δτ (fun s ↦ 1 - Xf s) (n + 1) -
        (1 / 2) * p.σ ^ 2 *
          (((v Δy ((n + 1 : ℕ) * Δτ) - (1 - Xf ((n + 1 : ℕ) * Δτ)) +
              Δy * Xf ((n + 1 : ℕ) * Δτ)) / Δy ^ 2) +
            ((v Δy (n * Δτ) - (1 - Xf (n * Δτ)) + Δy * Xf (n * Δτ)) / Δy ^ 2)) -
        (p.σ ^ 2 / 2) * ((Xf ((n + 1 : ℕ) * Δτ) + Xf (n * Δτ)) / 2) +
        (Xf ((n + 1 : ℕ) * Δτ) - Xf (n * Δτ)) / Δτ + p.r := by
  rw [boundarySchemeResidual]

/-- **Boundary local truncation error bound (`\eqref{tr12a}`–`\eqref{13}`, lines 647–674)**:
for the consistent ghost-eliminated boundary operator `boundarySchemeResidual`, when
`v(0, t) = 1 - X_f(t)` and `∂_y v(0, t) = -X_f(t)`, the local truncation error relative to
`cfFixedDomainOp p α Xf v 0 ((n + 1) * Δτ)` has explicit first-order spatial and temporal bound
`C_τ * Δτ + C_y * Δy`. -/
theorem boundaryScheme_consistency (p : BlackScholesParams) {α Δy Δτ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ)
    (v : ℝ → ℝ → ℝ) (Xf : ℝ → ℝ)
    (hv_bdry : ∀ t, v 0 t = 1 - Xf t)
    (hvy_bdry : ∀ t, deriv (fun u ↦ v u t) 0 = -Xf t)
    (hv_y : ∀ t, ContDiff ℝ 3 (fun u ↦ v u t))
    (hXf_c2 : ContDiff ℝ 2 Xf)
    (n : ℕ) (hXf_ne : Xf ((n + 1 : ℕ) * Δτ) ≠ 0)
    {M₂xf M₁xf M₂vyy M₃y : ℝ}
    (hM₂xf : ∀ t ∈ Icc (0 : ℝ) ((n + 1 : ℕ) * Δτ), |iteratedDeriv 2 Xf t| ≤ M₂xf)
    (hM₁xf : ∀ t ∈ Icc (n * Δτ : ℝ) ((n + 1 : ℕ) * Δτ), |deriv Xf t| ≤ M₁xf)
    (hM₂vyy : ∀ t ∈ Icc (n * Δτ : ℝ) ((n + 1 : ℕ) * Δτ),
      |deriv (fun s ↦ iteratedDeriv 2 (fun u ↦ v u s) 0) t| ≤ M₂vyy)
    (hvyy_c1 : ContDiff ℝ 1 (fun s ↦ iteratedDeriv 2 (fun u ↦ v u s) 0))
    (hM₃y : ∀ k ∈ ({n, n + 1} : Finset ℕ), ∀ ξ ∈ Icc (0 : ℝ) Δy,
      |iteratedDeriv 3 (fun u ↦ v u (k * Δτ)) ξ| ≤ M₃y) :
    |boundarySchemeResidual p α Δy Δτ v Xf n -
        cfFixedDomainOp p α Xf v 0 ((n + 1 : ℕ) * Δτ)| ≤
      ((1 / α) * M₂xf + ((p.σ ^ 2 / 4) * M₁xf + (p.σ ^ 2 / 4) * M₂vyy + M₂xf / 2)) * Δτ +
        ((p.σ ^ 2 / 6) * M₃y) * Δy := by
  set tau1 := ((n + 1 : ℕ) : ℝ) * Δτ
  set tau0 := (n : ℝ) * Δτ
  have htau_sub : tau1 - Δτ = tau0 := by dsimp only [tau1, tau0]; push_cast; ring
  have h_cf_err : |cfQuadrature α Δτ (fun s ↦ 1 - Xf s) (n + 1) -
      caputoFabrizioDeriv α (fun s ↦ 1 - Xf s) tau1| ≤ (1 / α) * M₂xf * Δτ := by
    refine abs_cfQuadrature_sub_caputoFabrizioDeriv_le hα0 hα1 hΔτ
      (contDiff_const.sub hXf_c2).contDiffOn fun t ht ↦ ?_
    have hd1 : deriv (fun s : ℝ ↦ 1 - Xf s) = fun s ↦ -deriv Xf s := by ext s; simp
    rw [iteratedDeriv_succ', iteratedDeriv_one, hd1,
      show deriv (fun s : ℝ ↦ -deriv Xf s) t = -deriv (deriv Xf) t by simp,
      abs_neg, ← iteratedDeriv_one, ← iteratedDeriv_succ']
    exact hM₂xf t ht
  have h_vyy_avg :
      |(iteratedDeriv 2 (fun u ↦ v u tau1) 0 + iteratedDeriv 2 (fun u ↦ v u tau0) 0) / 2 -
          iteratedDeriv 2 (fun u ↦ v u tau1) 0| ≤ (M₂vyy / 2) * Δτ := by
    simpa [htau_sub] using timeAvg_sub_eval_le hΔτ hvyy_c1 (fun ξ hξ ↦ hM₂vyy ξ (htau_sub ▸ hξ))
  have h_xf_avg : |(Xf tau1 + Xf tau0) / 2 - Xf tau1| ≤ (M₁xf / 2) * Δτ := by
    simpa [htau_sub] using timeAvg_sub_eval_le hΔτ (hXf_c2.of_le (by norm_num))
      (fun ξ hξ ↦ hM₁xf ξ (htau_sub ▸ hξ))
  have h_xf_diff : |(Xf tau1 - Xf tau0) / Δτ - deriv Xf tau1| ≤ (M₂xf / 2) * Δτ := by
    have h := backwardDiff_sub_deriv_le hΔτ hXf_c2 (fun ξ hξ ↦
      hM₂xf ξ ⟨(mul_nonneg (Nat.cast_nonneg n) hΔτ.le).trans (htau_sub ▸ hξ).1, (htau_sub ▸ hξ).2⟩)
    rwa [htau_sub] at h
  have h_ghost : ∀ k ∈ ({n, n + 1} : Finset ℕ),
      |(v Δy (k * Δτ) - (1 - Xf (k * Δτ)) + Δy * Xf (k * Δτ)) / Δy ^ 2 -
          (1 / 2) * iteratedDeriv 2 (fun u ↦ v u (k * Δτ)) 0| ≤ (M₃y / 6) * Δy := by
    intro k hk
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_order2_uIcc 0 Δy hΔy.ne' (hv_y (k * Δτ))
    rw [zero_add] at hξ_mem hξ_eq; rw [hv_bdry, hvy_bdry] at hξ_eq; rw [uIoo_of_le hΔy.le] at hξ_mem
    have hdiff : (v Δy (k * Δτ) - (1 - Xf (k * Δτ)) + Δy * Xf (k * Δτ)) / Δy ^ 2 -
        (1 / 2) * iteratedDeriv 2 (fun u ↦ v u (k * Δτ)) 0 =
        iteratedDeriv 3 (fun u ↦ v u (k * Δτ)) ξ * Δy / 6 := by
      have h1 : v Δy (k * Δτ) - (1 - Xf (k * Δτ)) + Δy * Xf (k * Δτ) =
          (Δy ^ 2 / 2) * iteratedDeriv 2 (fun u ↦ v u (k * Δτ)) 0 +
            iteratedDeriv 3 (fun u ↦ v u (k * Δτ)) ξ * Δy ^ 3 / 6 := by linarith
      rw [h1]; field_simp [hΔy.ne']; ring
    rw [hdiff, abs_div, abs_mul, abs_of_pos hΔy, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith [mul_le_mul_of_nonneg_right (hM₃y k hk ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩) hΔy.le]
  have hcf0 := cfFixedDomainOp_at_zero_eq p (α := α)
    (mul_nonneg (Nat.cast_nonneg _) hΔτ.le) hXf_ne (fun s _ ↦ hv_bdry s) (hvy_bdry tau1)
  rw [boundarySchemeResidual_def, hcf0]
  set G1 := (v Δy tau1 - (1 - Xf tau1) + Δy * Xf tau1) / Δy ^ 2
  set G0 := (v Δy tau0 - (1 - Xf tau0) + Δy * Xf tau0) / Δy ^ 2
  have hsplit_id :
      (cfQuadrature α Δτ (fun s ↦ 1 - Xf s) (n + 1) - (1 / 2) * p.σ ^ 2 * (G1 + G0) -
          (p.σ ^ 2 / 2) * ((Xf tau1 + Xf tau0) / 2) + (Xf tau1 - Xf tau0) / Δτ + p.r) -
        (caputoFabrizioDeriv α (fun s ↦ 1 - Xf s) tau1 -
          (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u tau1) 0 -
          (p.σ ^ 2 / 2) * Xf tau1 + deriv Xf tau1 + p.r) =
      (cfQuadrature α Δτ (fun s ↦ 1 - Xf s) (n + 1) -
          caputoFabrizioDeriv α (fun s ↦ 1 - Xf s) tau1) -
      (1 / 2) * p.σ ^ 2 * ((G1 - (1 / 2) * iteratedDeriv 2 (fun u ↦ v u tau1) 0) +
          (G0 - (1 / 2) * iteratedDeriv 2 (fun u ↦ v u tau0) 0)) -
      (1 / 2) * p.σ ^ 2 *
        ((iteratedDeriv 2 (fun u ↦ v u tau1) 0 + iteratedDeriv 2 (fun u ↦ v u tau0) 0) / 2 -
          iteratedDeriv 2 (fun u ↦ v u tau1) 0) -
      (p.σ ^ 2 / 2) * ((Xf tau1 + Xf tau0) / 2 - Xf tau1) +
      ((Xf tau1 - Xf tau0) / Δτ - deriv Xf tau1) := by ring
  have h_g_term : |(1 / 2) * p.σ ^ 2 *
      ((G1 - (1 / 2) * iteratedDeriv 2 (fun u ↦ v u tau1) 0) +
        (G0 - (1 / 2) * iteratedDeriv 2 (fun u ↦ v u tau0) 0))| ≤ ((p.σ ^ 2 / 6) * M₃y) * Δy := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * p.σ ^ 2)]
    have hadd :=
      (abs_add_le _ _).trans (add_le_add (h_ghost (n + 1) (by simp)) (h_ghost n (by simp)))
    linarith [mul_le_mul_of_nonneg_left hadd (by positivity : (0 : ℝ) ≤ (1 / 2) * p.σ ^ 2)]
  have h_vyy_term : |(1 / 2) * p.σ ^ 2 *
      ((iteratedDeriv 2 (fun u ↦ v u tau1) 0 + iteratedDeriv 2 (fun u ↦ v u tau0) 0) / 2 -
        iteratedDeriv 2 (fun u ↦ v u tau1) 0)| ≤ (p.σ ^ 2 / 4) * M₂vyy * Δτ := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2) * p.σ ^ 2)]
    linarith [mul_le_mul_of_nonneg_left h_vyy_avg (by positivity : (0 : ℝ) ≤ (1 / 2) * p.σ ^ 2)]
  have h_xf_term : |(p.σ ^ 2 / 2) * ((Xf tau1 + Xf tau0) / 2 - Xf tau1)| ≤
      (p.σ ^ 2 / 4) * M₁xf * Δτ := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ p.σ ^ 2 / 2)]
    linarith [mul_le_mul_of_nonneg_left h_xf_avg (by positivity : (0 : ℝ) ≤ p.σ ^ 2 / 2)]
  have htri : ∀ a b c d e : ℝ, |a - b - c - d + e| ≤ |a| + |b| + |c| + |d| + |e| :=
    fun a b c d e ↦ by
      linarith [abs_add_le (a - b - c - d) e, abs_sub (a - b - c) d, abs_sub (a - b) c, abs_sub a b]
  change |(cfQuadrature α Δτ (fun s ↦ 1 - Xf s) (n + 1) - (1 / 2) * p.σ ^ 2 * (G1 + G0) -
      (p.σ ^ 2 / 2) * ((Xf tau1 + Xf tau0) / 2) + (Xf tau1 - Xf tau0) / Δτ + p.r) -
      (caputoFabrizioDeriv α (fun s ↦ 1 - Xf s) tau1 -
        (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u tau1) 0 -
        (p.σ ^ 2 / 2) * Xf tau1 + deriv Xf tau1 + p.r)| ≤ _
  rw [hsplit_id]
  exact (htri _ _ _ _ _).trans (by linarith [h_cf_err, h_g_term, h_vyy_term, h_xf_term, h_xf_diff])

/-- **Boundary local truncation error on an exact PDE solution (`\eqref{tr12a}`–`\eqref{13}`)**:
when `(v, Xf)` satisfies `v(0, t) = 1 - X_f(t)`, `∂_y v(0, t) = -X_f(t)`, and the boundary
PDE `cfFixedDomainOp p α Xf v 0 ((n + 1) * Δτ) = 0`, `boundarySchemeResidual` satisfies the
explicit `O(Δτ) + O(Δy)` local truncation error bound. -/
theorem boundaryScheme_consistency_of_solution (p : BlackScholesParams) {α Δy Δτ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hΔy : 0 < Δy) (hΔτ : 0 < Δτ)
    (v : ℝ → ℝ → ℝ) (Xf : ℝ → ℝ)
    (hv_bdry : ∀ t, v 0 t = 1 - Xf t)
    (hvy_bdry : ∀ t, deriv (fun u ↦ v u t) 0 = -Xf t)
    (hv_y : ∀ t, ContDiff ℝ 3 (fun u ↦ v u t))
    (hXf_c2 : ContDiff ℝ 2 Xf)
    (n : ℕ) (hXf_ne : Xf ((n + 1 : ℕ) * Δτ) ≠ 0)
    (hpde0 : cfFixedDomainOp p α Xf v 0 (((n + 1 : ℕ) : ℝ) * Δτ) = 0)
    {M₂xf M₁xf M₂vyy M₃y : ℝ}
    (hM₂xf : ∀ t ∈ Icc (0 : ℝ) ((n + 1 : ℕ) * Δτ), |iteratedDeriv 2 Xf t| ≤ M₂xf)
    (hM₁xf : ∀ t ∈ Icc (n * Δτ : ℝ) ((n + 1 : ℕ) * Δτ), |deriv Xf t| ≤ M₁xf)
    (hM₂vyy : ∀ t ∈ Icc (n * Δτ : ℝ) ((n + 1 : ℕ) * Δτ),
      |deriv (fun s ↦ iteratedDeriv 2 (fun u ↦ v u s) 0) t| ≤ M₂vyy)
    (hvyy_c1 : ContDiff ℝ 1 (fun s ↦ iteratedDeriv 2 (fun u ↦ v u s) 0))
    (hM₃y : ∀ k ∈ ({n, n + 1} : Finset ℕ), ∀ ξ ∈ Icc (0 : ℝ) Δy,
      |iteratedDeriv 3 (fun u ↦ v u (k * Δτ)) ξ| ≤ M₃y) :
    |boundarySchemeResidual p α Δy Δτ v Xf n| ≤
      ((1 / α) * M₂xf + ((p.σ ^ 2 / 4) * M₁xf + (p.σ ^ 2 / 4) * M₂vyy + M₂xf / 2)) * Δτ +
        ((p.σ ^ 2 / 6) * M₃y) * Δy := by
  have h := boundaryScheme_consistency p hα0 hα1 hΔy hΔτ v Xf hv_bdry hvy_bdry hv_y hXf_c2 n
    hXf_ne hM₂xf hM₁xf hM₂vyy hvyy_c1 hM₃y
  rw [hpde0, sub_zero] at h
  exact h

/-- Convergence of the boundary local truncation error to `0` as `(Δτ, Δy) → (0, 0)` on positive
step sizes with uniform derivative bounds on `[0, Y] × [0, T]` (`\eqref{13}`, line 662). -/
theorem boundaryScheme_consistency_tendsto (p : BlackScholesParams) {α T Y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hY : 0 < Y)
    (v : ℝ → ℝ → ℝ) (Xf : ℝ → ℝ)
    (hv_bdry : ∀ t, v 0 t = 1 - Xf t)
    (hvy_bdry : ∀ t, deriv (fun u ↦ v u t) 0 = -Xf t)
    (hv_y : ∀ t, ContDiff ℝ 3 (fun u ↦ v u t))
    (hXf_c2 : ContDiff ℝ 2 Xf)
    (hXf_ne : ∀ t ∈ Icc 0 T, Xf t ≠ 0)
    {M₂xf M₁xf M₂vyy M₃y : ℝ}
    (hM₂xf : ∀ t ∈ Icc 0 T, |iteratedDeriv 2 Xf t| ≤ M₂xf)
    (hM₁xf : ∀ t ∈ Icc 0 T, |deriv Xf t| ≤ M₁xf)
    (hM₂vyy : ∀ t ∈ Icc 0 T, |deriv (fun s ↦ iteratedDeriv 2 (fun u ↦ v u s) 0) t| ≤ M₂vyy)
    (hvyy_c1 : ContDiff ℝ 1 (fun s ↦ iteratedDeriv 2 (fun u ↦ v u s) 0))
    (hM₃y : ∀ t ∈ Icc 0 T, ∀ ξ ∈ Icc 0 Y, |iteratedDeriv 3 (fun u ↦ v u t) ξ| ≤ M₃y)
    (n : ℝ × ℝ → ℕ)
    (hgrid : ∀ᶠ q in 𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0),
      ((n q + 1 : ℕ) : ℝ) * q.1 ≤ T) :
    Tendsto
      (fun q : ℝ × ℝ ↦ boundarySchemeResidual p α q.2 q.1 v Xf (n q) -
        cfFixedDomainOp p α Xf v 0 (((n q + 1 : ℕ) : ℝ) * q.1))
      (𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0)) (𝓝 0) := by
  set Cτ : ℝ := (1 / α) * M₂xf + ((p.σ ^ 2 / 4) * M₁xf + (p.σ ^ 2 / 4) * M₂vyy + M₂xf / 2)
  set Cy : ℝ := (p.σ ^ 2 / 6) * M₃y
  set l : Filter (ℝ × ℝ) := 𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0)
  have hB_cont : Continuous (fun q : ℝ × ℝ ↦ Cτ * q.1 + Cy * q.2) := by fun_prop
  have hB_tendsto : Tendsto (fun q : ℝ × ℝ ↦ Cτ * q.1 + Cy * q.2) l (𝓝 0) := by
    have h0 : Tendsto (fun q : ℝ × ℝ ↦ Cτ * q.1 + Cy * q.2) (𝓝 (0, 0)) (𝓝 0) := by
      simpa using hB_cont.tendsto (0, 0)
    exact h0.mono_left nhdsWithin_le_nhds
  have hq2_le : ∀ᶠ q : ℝ × ℝ in l, q.2 ≤ Y := by
    have hsnd : Tendsto (fun q : ℝ × ℝ ↦ q.2) l (𝓝 0) :=
      (continuous_snd.tendsto (0, 0)).mono_left nhdsWithin_le_nhds
    exact (hsnd.eventually (Iio_mem_nhds hY)).mono fun _ h ↦ h.le
  have h_bound : ∀ᶠ q : ℝ × ℝ in l,
      |boundarySchemeResidual p α q.2 q.1 v Xf (n q) -
        cfFixedDomainOp p α Xf v 0 (((n q + 1 : ℕ) : ℝ) * q.1)| ≤
        Cτ * q.1 + Cy * q.2 := by
    filter_upwards [eventually_mem_nhdsWithin, hgrid, hq2_le] with q hq hnT hq2Y
    have hq1 : 0 < q.1 := hq.1
    have hq2 : 0 < q.2 := hq.2
    have htau1_mem : ((n q + 1 : ℕ) : ℝ) * q.1 ∈ Icc 0 T := ⟨by positivity, hnT⟩
    have htau_sub :
        ∀ t ∈ Icc ((n q : ℝ) * q.1) (((n q + 1 : ℕ) : ℝ) * q.1), t ∈ Icc 0 T :=
      fun t ht ↦ ⟨le_trans (by positivity) ht.1, ht.2.trans hnT⟩
    have htau0_sub :
        ∀ t ∈ Icc (0 : ℝ) (((n q + 1 : ℕ) : ℝ) * q.1), t ∈ Icc 0 T :=
      fun t ht ↦ ⟨ht.1, ht.2.trans hnT⟩
    have hk_mem : ∀ k ∈ ({n q, n q + 1} : Finset ℕ), (k : ℝ) * q.1 ∈ Icc 0 T := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk1
      · exact htau_sub _ ⟨le_rfl, by gcongr; exact_mod_cast Nat.le_succ (n q)⟩
      · rw [Finset.mem_singleton.mp hk1]
        exact htau1_mem
    have hxi_sub : ∀ ξ ∈ Icc (0 : ℝ) q.2, ξ ∈ Icc 0 Y :=
      fun ξ hξ ↦ ⟨hξ.1, hξ.2.trans hq2Y⟩
    exact boundaryScheme_consistency p hα0 hα1 hq2 hq1 v Xf hv_bdry hvy_bdry hv_y hXf_c2
      (n q) (hXf_ne _ htau1_mem)
      (fun t ht ↦ hM₂xf t (htau0_sub t ht))
      (fun t ht ↦ hM₁xf t (htau_sub t ht))
      (fun t ht ↦ hM₂vyy t (htau_sub t ht))
      hvyy_c1
      (fun k hk ξ hξ ↦ hM₃y _ (hk_mem k hk) ξ (hxi_sub ξ hξ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [neg_zero] using hB_tendsto.neg) hB_tendsto ?_ ?_
  · exact h_bound.mono fun _ h ↦ (abs_le.mp h).1
  · exact h_bound.mono fun _ h ↦ (abs_le.mp h).2

/-! ### 3. Unconditional Non-Degenerate Witness -/

private lemma deriv_affine_exp_neg (a b : ℝ) :
    deriv (fun u : ℝ ↦ (a + b * u) * Real.exp (-u)) =
      fun u : ℝ ↦ ((b - a) + (-b) * u) * Real.exp (-u) := by
  ext u
  have h1 : HasDerivAt (fun x : ℝ ↦ a + b * x) b u := by
    simpa using ((hasDerivAt_id u).const_mul b).const_add a
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
    simpa using (hasDerivAt_id u).neg.exp
  exact (h1.mul h2).deriv.trans (by ring)

private lemma iteratedDeriv_affine_exp_neg (a b : ℝ) :
    (iteratedDeriv 2 (fun u : ℝ ↦ (a + b * u) * Real.exp (-u)) =
      fun u : ℝ ↦ ((a - 2 * b) + b * u) * Real.exp (-u)) ∧
    (iteratedDeriv 3 (fun u : ℝ ↦ (a + b * u) * Real.exp (-u)) =
      fun u : ℝ ↦ ((3 * b - a) + (-b) * u) * Real.exp (-u)) ∧
    (iteratedDeriv 4 (fun u : ℝ ↦ (a + b * u) * Real.exp (-u)) =
      fun u : ℝ ↦ ((a - 4 * b) + b * u) * Real.exp (-u)) := by
  have h2 : iteratedDeriv 2 (fun u : ℝ ↦ (a + b * u) * Real.exp (-u)) =
      fun u : ℝ ↦ ((a - 2 * b) + b * u) * Real.exp (-u) := by
    ext u; rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_affine_exp_neg, deriv_affine_exp_neg]
    ring
  have h3 : iteratedDeriv 3 (fun u : ℝ ↦ (a + b * u) * Real.exp (-u)) =
      fun u : ℝ ↦ ((3 * b - a) + (-b) * u) * Real.exp (-u) := by
    ext u; rw [iteratedDeriv_succ, h2, deriv_affine_exp_neg]; ring
  refine ⟨h2, h3, ?_⟩
  ext u; rw [iteratedDeriv_succ, h3, deriv_affine_exp_neg]; ring

private lemma deriv_const_add_exp_neg (c d : ℝ) :
    deriv (fun t : ℝ ↦ c + d * Real.exp (-t)) = fun t : ℝ ↦ -d * Real.exp (-t) := by
  ext t
  have h : HasDerivAt (fun s : ℝ ↦ c + d * Real.exp (-s)) (-d * Real.exp (-t)) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).neg.exp).const_mul d).const_add c
  exact h.deriv

private lemma iteratedDeriv2_const_add_exp_neg (c d : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ c + d * Real.exp (-t)) = fun t : ℝ ↦ d * Real.exp (-t) := by
  ext t
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_const_add_exp_neg]
  have h : HasDerivAt (fun s : ℝ ↦ -d * Real.exp (-s)) (d * Real.exp (-t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).neg.exp).const_mul (-d)
  exact h.deriv

private lemma abs_affine_exp_neg_le {a b x M : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hM : |a| + |b| ≤ M) : |(a + b * x) * Real.exp (-x)| ≤ M := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 : |a + b * x| ≤ |a| + |b| := by
    calc |a + b * x| ≤ |a| + |b * x| := abs_add_le _ _
      _ = |a| + |b| * |x| := by rw [abs_mul]
      _ ≤ |a| + |b| * 1 := by gcongr; rwa [abs_of_nonneg hx0]
      _ = |a| + |b| := by ring
  calc |a + b * x| * Real.exp (-x) ≤ M * 1 :=
        mul_le_mul (h1.trans hM) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx0))
          (Real.exp_pos _).le (le_trans (by positivity) hM)
    _ = M := mul_one _

private lemma abs_const_mul_exp_neg_le {c x M : ℝ} (hx0 : 0 ≤ x) (hc : |c| ≤ M) :
    |c * Real.exp (-x)| ≤ M := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |c| * Real.exp (-x) ≤ M * 1 :=
        mul_le_mul hc (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx0))
          (Real.exp_pos _).le (le_trans (abs_nonneg _) hc)
    _ = M := mul_one _

/-- Unconditional non-degenerate witness instantiating both `cnInterior_consistency` and
`boundaryScheme_consistency` on `paperBenchmarkParams` and smooth non-trivial `(v, Xf)`. -/
theorem consistency_witness :
    let p := paperBenchmarkParams
    let α : ℝ := 1 / 2
    let dy : ℝ := 1 / 10
    let dt : ℝ := 1 / 10
    let Xf : ℝ → ℝ := fun τ ↦ Real.exp (-τ)
    let v : ℝ → ℝ → ℝ := fun y τ ↦ (1 - Xf τ + (1 - 2 * Xf τ) * y) * Real.exp (-y)
    let vg : ℕ → ℕ → ℝ := fun k j ↦ v (j * dy) (k * dt)
    let xfg : ℕ → ℝ := fun k ↦ Xf (k * dt)
    |(correctedCNWeightedLHS α dt vg 0 1 *
          ((Real.exp ((α / (1 - α)) * dt) - 1) / (dt * α)) -
        cnSpatialHalfAvg p dy dt (xfg 0) (xfg 1) vg 0 1) -
      cfFixedDomainOp p α Xf v dy dt| ≤
      ((1 / α) * 2 + (p.r / 2) * 2 + (2 / 2) +
        ((1 / 2) / (9 / 10) + 1 * 1 / (9 / 10) ^ 2) * 3) * dt +
      ((p.σ ^ 2 / 24) * 6 +
        ((|p.r - p.σ ^ 2 / 2| + 1 / (9 / 10)) / 6) * 5) * dy ^ 2 ∧
    |boundarySchemeResidual p α dy dt v Xf 0 -
        cfFixedDomainOp p α Xf v 0 dt| ≤
      ((1 / α) * 1 + ((p.σ ^ 2 / 4) * 1 + (p.σ ^ 2 / 4) * 3 + 1 / 2)) * dt +
        ((p.σ ^ 2 / 6) * 5) * dy := by
  intro p α dy dt Xf v vg xfg
  have hXf_eq : Xf = fun t : ℝ ↦ 0 + 1 * Real.exp (-t) := by ext t; simp [Xf]
  have hXf_low : ∀ t ∈ Icc ((0 : ℕ) * dt : ℝ) ((0 + 1 : ℕ) * dt), (9 / 10 : ℝ) ≤ Xf t := by
    intro t ht; simp only [CharP.cast_eq_zero, zero_mul, zero_add, Nat.cast_one, one_mul] at ht
    dsimp only [Xf, dt] at ht ⊢; linarith [Real.add_one_le_exp (-t), ht.2]
  have hXf1 : ∀ t ∈ Icc ((0 : ℕ) * dt : ℝ) ((0 + 1 : ℕ) * dt), |deriv Xf t| ≤ (1 : ℝ) := by
    intro t ht; simp only [CharP.cast_eq_zero, zero_mul, zero_add, Nat.cast_one, one_mul] at ht
    rw [hXf_eq, deriv_const_add_exp_neg]; exact abs_const_mul_exp_neg_le ht.1 (by norm_num)
  have hXf2 : ∀ t ∈ Icc (0 : ℝ) ((0 + 1 : ℕ) * dt), |iteratedDeriv 2 Xf t| ≤ (1 : ℝ) := by
    intro t ht; simp only [zero_add, Nat.cast_one, one_mul] at ht
    rw [hXf_eq, iteratedDeriv2_const_add_exp_neg]; exact abs_const_mul_exp_neg_le ht.1 (by norm_num)
  have hv_fn_t : (fun s ↦ v ((1 : ℕ) * dy) s) =
      fun s ↦ (1 + dy) * Real.exp (-dy) + (-(1 + 2 * dy) * Real.exp (-dy)) * Real.exp (-s) := by
    ext s; dsimp only [v, Xf]; simp only [Nat.cast_one, one_mul]; ring
  have hc_t : |-(1 + 2 * dy) * Real.exp (-dy)| ≤ (2 : ℝ) := by
    rw [neg_mul, abs_neg]; exact abs_const_mul_exp_neg_le (by norm_num [dy]) (by norm_num [dy])
  have hM₂t : ∀ t ∈ Icc (0 : ℝ) ((0 + 1 : ℕ) * dt),
      |iteratedDeriv 2 (fun s ↦ v ((1 : ℕ) * dy) s) t| ≤ (2 : ℝ) := by
    intro t ht; simp only [zero_add, Nat.cast_one, one_mul] at ht
    rw [hv_fn_t, iteratedDeriv2_const_add_exp_neg]; exact abs_const_mul_exp_neg_le ht.1 hc_t
  have hM₁t : ∀ t ∈ Icc ((0 : ℕ) * dt : ℝ) ((0 + 1 : ℕ) * dt),
      |deriv (fun s ↦ v ((1 : ℕ) * dy) s) t| ≤ (2 : ℝ) := by
    intro t ht; simp only [CharP.cast_eq_zero, zero_mul, zero_add, Nat.cast_one, one_mul] at ht
    rw [hv_fn_t, deriv_const_add_exp_neg]; dsimp only; rw [neg_mul, abs_neg]
    exact abs_const_mul_exp_neg_le ht.1 hc_t
  have hk_bd : ∀ k ∈ ({0, 0 + 1} : Finset ℕ),
      0 < Xf ((k : ℝ) * dt) ∧ Xf ((k : ℝ) * dt) ≤ 1 := by
    intro k hk; dsimp only [Xf]
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
    rcases Finset.mem_insert.mp hk with rfl | hk1
    · simp
    · rw [Finset.mem_singleton.mp hk1]; norm_num [dt]
  have hM₁y : ∀ k ∈ ({0, 0 + 1} : Finset ℕ),
      ∀ ξ ∈ Icc (((1 - 1 : ℕ) : ℝ) * dy) (((1 + 1 : ℕ) : ℝ) * dy),
        |deriv (fun u ↦ v u ((k : ℝ) * dt)) ξ| ≤ (3 : ℝ) := by
    intro k hk ξ hξ
    simp only [Nat.sub_self, CharP.cast_eq_zero, zero_mul, Nat.cast_add, Nat.cast_one] at hξ
    obtain ⟨hx_pos, hx_le⟩ := hk_bd k hk
    change |deriv (fun u ↦ (1 - Xf (k * dt) + (1 - 2 * Xf (k * dt)) * u) * Real.exp (-u)) ξ| ≤ 3
    rw [deriv_affine_exp_neg]
    refine abs_affine_exp_neg_le hξ.1 (by dsimp only [dy] at hξ; linarith [hξ.2]) ?_
    have ha : |1 - 2 * Xf (k * dt) - (1 - Xf (k * dt))| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have hb : |-(1 - 2 * Xf (k * dt))| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith
  have hM₃y : ∀ k ∈ ({0, 0 + 1} : Finset ℕ),
      ∀ ξ ∈ Icc (((1 - 1 : ℕ) : ℝ) * dy) (((1 + 1 : ℕ) : ℝ) * dy),
        |iteratedDeriv 3 (fun u ↦ v u ((k : ℝ) * dt)) ξ| ≤ (5 : ℝ) := by
    intro k hk ξ hξ
    simp only [Nat.sub_self, CharP.cast_eq_zero, zero_mul, Nat.cast_add, Nat.cast_one] at hξ
    obtain ⟨hx_pos, hx_le⟩ := hk_bd k hk
    change |iteratedDeriv 3
      (fun u ↦ (1 - Xf (k * dt) + (1 - 2 * Xf (k * dt)) * u) * Real.exp (-u)) ξ| ≤ 5
    rw [(iteratedDeriv_affine_exp_neg _ _).2.1]
    refine abs_affine_exp_neg_le hξ.1 (by dsimp only [dy] at hξ; linarith [hξ.2]) ?_
    have ha : |3 * (1 - 2 * Xf (k * dt)) - (1 - Xf (k * dt))| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith
    have hb : |-(1 - 2 * Xf (k * dt))| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith
  have hM₄y : ∀ k ∈ ({0, 0 + 1} : Finset ℕ),
      ∀ ξ ∈ Icc (((1 - 1 : ℕ) : ℝ) * dy) (((1 + 1 : ℕ) : ℝ) * dy),
        |iteratedDeriv 4 (fun u ↦ v u ((k : ℝ) * dt)) ξ| ≤ (6 : ℝ) := by
    intro k hk ξ hξ
    simp only [Nat.sub_self, CharP.cast_eq_zero, zero_mul, Nat.cast_add, Nat.cast_one] at hξ
    obtain ⟨hx_pos, hx_le⟩ := hk_bd k hk
    change |iteratedDeriv 4
      (fun u ↦ (1 - Xf (k * dt) + (1 - 2 * Xf (k * dt)) * u) * Real.exp (-u)) ξ| ≤ 6
    rw [(iteratedDeriv_affine_exp_neg _ _).2.2]
    refine abs_affine_exp_neg_le hξ.1 (by dsimp only [dy] at hξ; linarith [hξ.2]) ?_
    have ha : |1 - Xf (k * dt) - 4 * (1 - 2 * Xf (k * dt))| ≤ 4 := by
      rw [abs_le]; constructor <;> linarith
    have hb : |1 - 2 * Xf (k * dt)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith
  have hG_fn : (fun t : ℝ ↦
      (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u t) ((1 : ℕ) * dy) +
      (p.r - p.σ ^ 2 / 2) * deriv (fun u ↦ v u t) ((1 : ℕ) * dy) +
      (deriv Xf ((0 + 1 : ℕ) * dt) / Xf ((0 + 1 : ℕ) * dt)) *
        deriv (fun u ↦ v u t) ((1 : ℕ) * dy)) =
      fun t : ℝ ↦ ((1 / 2) * p.σ ^ 2 * (-1 + dy) + (p.r - p.σ ^ 2 / 2 - 1) * (-dy)) *
          Real.exp (-dy) +
        (((1 / 2) * p.σ ^ 2 * (3 - 2 * dy) + (p.r - p.σ ^ 2 / 2 - 1) * (-1 + 2 * dy)) *
          Real.exp (-dy)) * Real.exp (-t) := by
    have hratio : deriv Xf (((0 + 1 : ℕ) : ℝ) * dt) / Xf (((0 + 1 : ℕ) : ℝ) * dt) = -1 := by
      rw [hXf_eq, deriv_const_add_exp_neg]
      have hne : Real.exp (-(((0 + 1 : ℕ) : ℝ) * dt)) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hne]; ring
    ext t; rw [hratio]
    have h1 : deriv (fun u ↦ v u t) ((1 : ℕ) * dy) =
        (-Xf t - (1 - 2 * Xf t) * dy) * Real.exp (-dy) := by
      change deriv (fun u ↦ (1 - Xf t + (1 - 2 * Xf t) * u) * Real.exp (-u)) ((1 : ℕ) * dy) = _
      rw [deriv_affine_exp_neg]; simp only [Nat.cast_one, one_mul]; ring
    have h2 : iteratedDeriv 2 (fun u ↦ v u t) ((1 : ℕ) * dy) =
        (-1 + dy + (3 - 2 * dy) * Xf t) * Real.exp (-dy) := by
      change iteratedDeriv 2
        (fun u ↦ (1 - Xf t + (1 - 2 * Xf t) * u) * Real.exp (-u)) ((1 : ℕ) * dy) = _
      rw [(iteratedDeriv_affine_exp_neg _ _).1]; simp only [Nat.cast_one, one_mul]; ring
    rw [h1, h2]; dsimp only [Xf]; ring
  have hM_avg : ∀ t ∈ Icc ((0 : ℕ) * dt : ℝ) ((0 + 1 : ℕ) * dt),
      |deriv (fun s ↦ (1 / 2) * p.σ ^ 2 * iteratedDeriv 2 (fun u ↦ v u s) ((1 : ℕ) * dy) +
        (p.r - p.σ ^ 2 / 2) * deriv (fun u ↦ v u s) ((1 : ℕ) * dy) +
        (deriv Xf ((0 + 1 : ℕ) * dt) / Xf ((0 + 1 : ℕ) * dt)) *
          deriv (fun u ↦ v u s) ((1 : ℕ) * dy)) t| ≤ (2 : ℝ) := by
    intro t ht; simp only [CharP.cast_eq_zero, zero_mul, zero_add, Nat.cast_one, one_mul] at ht
    rw [hG_fn, deriv_const_add_exp_neg]; dsimp only; rw [neg_mul, abs_neg]
    refine abs_const_mul_exp_neg_le ht.1 (abs_const_mul_exp_neg_le (by norm_num [dy]) ?_)
    dsimp only [p, dy]; simp only [paperBenchmarkParams_σ, paperBenchmarkParams_r]; norm_num
  have hv_bdry : ∀ t, v 0 t = 1 - Xf t := fun t ↦ by simp [v]
  have hvy_bdry : ∀ t, deriv (fun u ↦ v u t) 0 = -Xf t := fun t ↦ by
    change deriv (fun u ↦ (1 - Xf t + (1 - 2 * Xf t) * u) * Real.exp (-u)) 0 = -Xf t
    rw [deriv_affine_exp_neg]; simp; ring
  have hvyy_fn : (fun s ↦ iteratedDeriv 2 (fun u ↦ v u s) 0) =
      fun s ↦ (-1 : ℝ) + 3 * Real.exp (-s) := by
    ext s
    change iteratedDeriv 2 (fun u ↦ (1 - Xf s + (1 - 2 * Xf s) * u) * Real.exp (-u)) 0 = _
    rw [(iteratedDeriv_affine_exp_neg _ _).1]
    simp only [mul_zero, add_zero, neg_zero, Real.exp_zero, mul_one]; dsimp only [Xf]; ring
  have hM₂vyy : ∀ t ∈ Icc ((0 : ℕ) * dt : ℝ) ((0 + 1 : ℕ) * dt),
      |deriv (fun s ↦ iteratedDeriv 2 (fun u ↦ v u s) 0) t| ≤ (3 : ℝ) := by
    intro t ht; simp only [CharP.cast_eq_zero, zero_mul, zero_add, Nat.cast_one, one_mul] at ht
    rw [hvyy_fn, deriv_const_add_exp_neg]; exact abs_const_mul_exp_neg_le ht.1 (by norm_num)
  have hint := cnInterior_consistency p (α := α) (Δy := dy) (Δτ := dt)
    (by norm_num [α]) (by norm_num [α]) (by norm_num [dy]) (by norm_num [dt]) v Xf
    (fun y ↦ by dsimp only [v, Xf]; fun_prop) (fun t ↦ by dsimp only [v, Xf]; fun_prop)
    (by dsimp only [Xf]; fun_prop) 0 1 le_rfl hXf_low (by norm_num) hM₂t hM₁t hXf1
    (fun t ht ↦ hXf2 t (by simpa using ht)) hM₁y hM₃y hM₄y hM_avg (by rw [hG_fn]; fun_prop)
  have hbdry := boundaryScheme_consistency p (α := α) (Δy := dy) (Δτ := dt)
    (by norm_num [α]) (by norm_num [α]) (by norm_num [dy]) (by norm_num [dt]) v Xf hv_bdry hvy_bdry
    (fun t ↦ by dsimp only [v, Xf]; fun_prop) (by dsimp only [Xf]; fun_prop)
    0 (by dsimp only [Xf]; exact (Real.exp_pos _).ne') hXf2 hXf1 hM₂vyy
    (by rw [hvyy_fn]; fun_prop) (fun k hk ξ hξ ↦ hM₃y k hk ξ (by
      simp only [Nat.sub_self, CharP.cast_eq_zero, zero_mul, Nat.cast_add, Nat.cast_one]
      exact ⟨hξ.1, hξ.2.trans (by norm_num [dy])⟩))
  refine ⟨?_, ?_⟩
  · dsimp only [vg, xfg]
    simpa only [Nat.cast_one, one_mul, zero_add] using hint
  · simpa only [zero_add, Nat.cast_one, one_mul] using hbdry

/-- Unconditional non-degenerate convergence witness instantiating both
`cnInterior_consistency_tendsto` and `boundaryScheme_consistency_tendsto` on
`paperBenchmarkParams`, smooth non-trivial `(v, Xf)`, and refined grid indices tracking
`(y, τ) = (1 / 2, 1 / 2)`. -/
theorem consistency_tendsto_witness :
    let p := paperBenchmarkParams
    let α : ℝ := 1 / 2
    let Xf : ℝ → ℝ := fun τ ↦ Real.exp (-τ)
    let v : ℝ → ℝ → ℝ := fun y τ ↦ (1 - Xf τ + (1 - 2 * Xf τ) * y) * Real.exp (-y)
    let n : ℝ × ℝ → ℕ := fun q ↦ Nat.floor ((1 / 2 : ℝ) / q.1)
    let m : ℝ × ℝ → ℕ := fun q ↦ Nat.floor ((1 / 2 : ℝ) / q.2)
    Tendsto
        (fun q : ℝ × ℝ ↦ interiorSchemeResidual p α q.2 q.1 v Xf (n q) (m q) -
          cfFixedDomainOp p α Xf v ((m q : ℝ) * q.2) (((n q + 1 : ℕ) : ℝ) * q.1))
        (𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0)) (𝓝 0) ∧
      Tendsto
        (fun q : ℝ × ℝ ↦ boundarySchemeResidual p α q.2 q.1 v Xf (n q) -
          cfFixedDomainOp p α Xf v 0 (((n q + 1 : ℕ) : ℝ) * q.1))
        (𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0)) (𝓝 0) := by
  intro p α Xf v n m
  have hXf_eq : Xf = fun t : ℝ ↦ 0 + 1 * Real.exp (-t) := by ext t; simp [Xf]
  have hXf_low : ∀ t ∈ Icc (0 : ℝ) 1, Real.exp (-1) ≤ Xf t := fun t ht ↦
    Real.exp_le_exp.mpr (by linarith [ht.2])
  have hXf_bd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Xf t ∧ Xf t ≤ 1 := fun t ht ↦
    ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1)⟩
  have hXf1 : ∀ t ∈ Icc (0 : ℝ) 1, |deriv Xf t| ≤ (1 : ℝ) := fun t ht ↦ by
    rw [hXf_eq, deriv_const_add_exp_neg]
    exact abs_const_mul_exp_neg_le ht.1 (by norm_num)
  have hXf2 : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv 2 Xf t| ≤ (1 : ℝ) := fun t ht ↦ by
    rw [hXf_eq, iteratedDeriv2_const_add_exp_neg]
    exact abs_const_mul_exp_neg_le ht.1 (by norm_num)
  have hv_fn_t : ∀ y, (fun s ↦ v y s) =
      fun s ↦ (1 + y) * Real.exp (-y) + (-(1 + 2 * y) * Real.exp (-y)) * Real.exp (-s) := by
    intro y; ext s; dsimp only [v, Xf]; ring
  have hc_t : ∀ y ∈ Icc (0 : ℝ) 1, |-(1 + 2 * y) * Real.exp (-y)| ≤ (3 : ℝ) := by
    intro y hy; rw [neg_mul, abs_neg]
    exact abs_affine_exp_neg_le hy.1 hy.2 (by norm_num)
  have hM₂t : ∀ y ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv 2 (fun s ↦ v y s) t| ≤ (3 : ℝ) := by
    intro y hy t ht; rw [hv_fn_t, iteratedDeriv2_const_add_exp_neg]
    exact abs_const_mul_exp_neg_le ht.1 (hc_t y hy)
  have hM₁t : ∀ y ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |deriv (fun s ↦ v y s) t| ≤ (3 : ℝ) := by
    intro y hy t ht; rw [hv_fn_t, deriv_const_add_exp_neg]; dsimp only; rw [neg_mul, abs_neg]
    exact abs_const_mul_exp_neg_le ht.1 (hc_t y hy)
  have hM₁y : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ξ ∈ Icc (0 : ℝ) 1,
      |deriv (fun u ↦ v u t) ξ| ≤ (3 : ℝ) := by
    intro t ht ξ hξ; obtain ⟨hx_pos, hx_le⟩ := hXf_bd t ht
    change |deriv (fun u ↦ (1 - Xf t + (1 - 2 * Xf t) * u) * Real.exp (-u)) ξ| ≤ 3
    rw [deriv_affine_exp_neg]
    refine abs_affine_exp_neg_le hξ.1 hξ.2 ?_
    have ha : |1 - 2 * Xf t - (1 - Xf t)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hb : |-(1 - 2 * Xf t)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith
  have hM₃y : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ξ ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv 3 (fun u ↦ v u t) ξ| ≤ (5 : ℝ) := by
    intro t ht ξ hξ; obtain ⟨hx_pos, hx_le⟩ := hXf_bd t ht
    change |iteratedDeriv 3 (fun u ↦ (1 - Xf t + (1 - 2 * Xf t) * u) * Real.exp (-u)) ξ| ≤ 5
    rw [(iteratedDeriv_affine_exp_neg _ _).2.1]
    refine abs_affine_exp_neg_le hξ.1 hξ.2 ?_
    have ha : |3 * (1 - 2 * Xf t) - (1 - Xf t)| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    have hb : |-(1 - 2 * Xf t)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith
  have hM₄y : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ξ ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv 4 (fun u ↦ v u t) ξ| ≤ (6 : ℝ) := by
    intro t ht ξ hξ; obtain ⟨hx_pos, hx_le⟩ := hXf_bd t ht
    change |iteratedDeriv 4 (fun u ↦ (1 - Xf t + (1 - 2 * Xf t) * u) * Real.exp (-u)) ξ| ≤ 6
    rw [(iteratedDeriv_affine_exp_neg _ _).2.2]
    refine abs_affine_exp_neg_le hξ.1 hξ.2 ?_
    have ha : |1 - Xf t - 4 * (1 - 2 * Xf t)| ≤ 4 := by rw [abs_le]; constructor <;> linarith
    have hb : |1 - 2 * Xf t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith
  have hvy_fn : ∀ y, (fun s ↦ deriv (fun u ↦ v u s) y) =
      fun s ↦ (-y) * Real.exp (-y) + (-(1 - 2 * y) * Real.exp (-y)) * Real.exp (-s) := by
    intro y; ext s
    change deriv (fun u ↦ (1 - Xf s + (1 - 2 * Xf s) * u) * Real.exp (-u)) y = _
    rw [deriv_affine_exp_neg]; dsimp only [Xf]; ring
  have hvyy_fn : ∀ y, (fun s ↦ iteratedDeriv 2 (fun u ↦ v u s) y) =
      fun s ↦ (-1 + y) * Real.exp (-y) + ((3 - 2 * y) * Real.exp (-y)) * Real.exp (-s) := by
    intro y; ext s
    change iteratedDeriv 2 (fun u ↦ (1 - Xf s + (1 - 2 * Xf s) * u) * Real.exp (-u)) y = _
    rw [(iteratedDeriv_affine_exp_neg _ _).1]; dsimp only [Xf]; ring
  have hMty : ∀ y ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |deriv (fun s ↦ deriv (fun u ↦ v u s) y) t| ≤ (3 : ℝ) := by
    intro y hy t ht; rw [hvy_fn, deriv_const_add_exp_neg]; dsimp only; rw [neg_mul, abs_neg]
    refine abs_const_mul_exp_neg_le ht.1 ?_
    rw [neg_mul, abs_neg, show (1 - 2 * y) = 1 + (-2) * y by ring]
    exact abs_affine_exp_neg_le hy.1 hy.2 (by norm_num)
  have hMtyy : ∀ y ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |deriv (fun s ↦ iteratedDeriv 2 (fun u ↦ v u s) y) t| ≤ (5 : ℝ) := by
    intro y hy t ht; rw [hvyy_fn, deriv_const_add_exp_neg]; dsimp only; rw [neg_mul, abs_neg]
    refine abs_const_mul_exp_neg_le ht.1 ?_
    rw [show (3 - 2 * y) = 3 + (-2) * y by ring]
    exact abs_affine_exp_neg_le hy.1 hy.2 (by norm_num)
  have hv_bdry : ∀ t, v 0 t = 1 - Xf t := fun t ↦ by simp [v]
  have hvy_bdry : ∀ t, deriv (fun u ↦ v u t) 0 = -Xf t := fun t ↦ by
    change deriv (fun u ↦ (1 - Xf t + (1 - 2 * Xf t) * u) * Real.exp (-u)) 0 = -Xf t
    rw [deriv_affine_exp_neg]; simp; ring
  have hM₂vyy : ∀ t ∈ Icc (0 : ℝ) 1,
      |deriv (fun s ↦ iteratedDeriv 2 (fun u ↦ v u s) 0) t| ≤ (5 : ℝ) :=
    hMtyy 0 ⟨le_rfl, zero_le_one⟩
  have hgrid : ∀ᶠ q : ℝ × ℝ in 𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0),
      1 ≤ m q ∧ ((m q + 1 : ℕ) : ℝ) * q.2 ≤ 1 ∧ ((n q + 1 : ℕ) : ℝ) * q.1 ≤ 1 := by
    set l : Filter (ℝ × ℝ) := 𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] (0, 0)
    have hq1_lt : ∀ᶠ q : ℝ × ℝ in l, q.1 < 1 / 2 :=
      ((continuous_fst.tendsto (0, 0)).mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by norm_num))
    have hq2_lt : ∀ᶠ q : ℝ × ℝ in l, q.2 < 1 / 2 :=
      ((continuous_snd.tendsto (0, 0)).mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by norm_num))
    filter_upwards [eventually_mem_nhdsWithin, hq1_lt, hq2_lt] with q hq hq1 hq2
    refine ⟨Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hq.2]; linarith), ?_, ?_⟩
    · calc ((m q + 1 : ℕ) : ℝ) * q.2 = ((m q : ℝ) + 1) * q.2 := by push_cast; ring
        _ ≤ ((1 / 2 : ℝ) / q.2 + 1) * q.2 := mul_le_mul_of_nonneg_right (add_le_add
            (Nat.floor_le (R := ℝ) (a := (1 / 2 : ℝ) / q.2) (div_nonneg (by norm_num) hq.2.le))
            le_rfl) hq.2.le
        _ = 1 / 2 + q.2 := by field_simp [hq.2.ne']
        _ ≤ 1 := by linarith
    · calc ((n q + 1 : ℕ) : ℝ) * q.1 = ((n q : ℝ) + 1) * q.1 := by push_cast; ring
        _ ≤ ((1 / 2 : ℝ) / q.1 + 1) * q.1 := mul_le_mul_of_nonneg_right (add_le_add
            (Nat.floor_le (R := ℝ) (a := (1 / 2 : ℝ) / q.1) (div_nonneg (by norm_num) hq.1.le))
            le_rfl) hq.1.le
        _ = 1 / 2 + q.1 := by field_simp [hq.1.ne']
        _ ≤ 1 := by linarith
  refine ⟨?_, ?_⟩
  · exact cnInterior_consistency_tendsto p (by norm_num [α]) (by norm_num [α])
      v Xf (fun y ↦ by dsimp only [v, Xf]; fun_prop)
      (fun t ↦ by dsimp only [v, Xf]; fun_prop) (by dsimp only [Xf]; fun_prop)
      (fun y _ ↦ by rw [hvy_fn]; fun_prop) (fun y _ ↦ by rw [hvyy_fn]; fun_prop)
      hXf_low (Real.exp_pos _) hM₂t hM₁t hXf1 hXf2 hM₁y hM₃y hM₄y hMty hMtyy n m hgrid
  · exact boundaryScheme_consistency_tendsto p (by norm_num [α]) (by norm_num [α])
      one_pos v Xf hv_bdry hvy_bdry (fun t ↦ by dsimp only [v, Xf]; fun_prop)
      (by dsimp only [Xf]; fun_prop) (fun t _ ↦ (Real.exp_pos _).ne') hXf2 hXf1 hM₂vyy
      (by rw [hvyy_fn]; fun_prop) hM₃y n (hgrid.mono fun _ h ↦ h.2.2)

end

end Papers.arxiv_2512_06214
