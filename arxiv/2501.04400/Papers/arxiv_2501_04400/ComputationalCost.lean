module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonidas Gkimisis, Nicole Aretz, Marco
   Tezzele, Thomas Richter, Peter Benner, Karen E. Willcox, "Non-intrusive reduced-order
   modeling for dynamical systems with spatially localized features", arXiv:2501.04400,
   https://arxiv.org/abs/2501.04400, DOI: https://doi.org/10.1016/j.cma.2025.118115. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import TauCeti.Analysis.SpecialFunctions.Choose

/-!
# Offline and Online Computational Cost Analysis for Coupled OpInf–sFOM

Parametric offline least-squares and online matrix–vector computational cost scaling, exact cost
ratios, Cartesian codimension-1 interface degree-of-freedom scaling, monotonicity and speedup
criteria, and benchmark speedup evaluations for domain-decomposed Operator Inference coupled with
sparse Full-Order Model inference.

## Main declarations

- **Polynomial unknown-count leading asymptotics**:
  - `Papers.«arxiv-2501.04400».tendsto_choose_add_one_div_pow_div_factorial`,
    `Papers.«arxiv-2501.04400».tendsto_choose_add_self_div_pow_div_factorial`.
- **Asymptotic offline cost functions and algebraic properties**:
  - `Papers.«arxiv-2501.04400».offlineCostSfom`, `Papers.«arxiv-2501.04400».offlineCostOpInf`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled`,
    `Papers.«arxiv-2501.04400».offlineCostGlobalOpInf`,
    `Papers.«arxiv-2501.04400».offlineCostGlobalSfom`.
  - `Papers.«arxiv-2501.04400».offlineCostSfom_def`,
    `Papers.«arxiv-2501.04400».offlineCostOpInf_def`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_def`,
    `Papers.«arxiv-2501.04400».offlineCostGlobalOpInf_def`,
    `Papers.«arxiv-2501.04400».offlineCostGlobalSfom_def`.
  - `Papers.«arxiv-2501.04400».offlineCostSfom_natCast`,
    `Papers.«arxiv-2501.04400».offlineCostOpInf_natCast`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_natCast`,
    `Papers.«arxiv-2501.04400».offlineCostGlobalOpInf_natCast`,
    `Papers.«arxiv-2501.04400».offlineCostGlobalSfom_natCast`.
  - `Papers.«arxiv-2501.04400».tendsto_lsCost_choose_add_one_div_offlineCostSfom`,
    `Papers.«arxiv-2501.04400».tendsto_lsCost_choose_add_self_div_offlineCostSfom`.
- **Exact offline cost ratios, monotonicity, and speedup criteria**:
  - `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalOpInf`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalOpInf_eq_div`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalSfom`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalSfom_eq_div`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalSfom_eq`.
  - `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalOpInf_mono_nF`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalOpInf_strictMono_nF`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalOpInf_mono_nI`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalOpInf_strictMono_nI`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalOpInf_mono_r`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalOpInf_strictMono_r`.
  - `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalSfom_mono_nF`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalSfom_strictMono_nF`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalSfom_mono_nI`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalSfom_strictMono_nI`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalSfom_mono_r`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalSfom_strictMono_r`.
  - `Papers.«arxiv-2501.04400».offlineCostCoupled_lt_offlineCostGlobalSfom_iff`,
    `Papers.«arxiv-2501.04400».one_lt_offlineCostGlobalSfom_div_offlineCostCoupled_iff`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_lt_offlineCostGlobalOpInf_iff`.
- **Cartesian codimension-1 interface and stencil scaling**:
  - `Papers.«arxiv-2501.04400».cartesianBoundarySliceEquiv`,
    `Papers.«arxiv-2501.04400».card_cartesianGrid`,
    `Papers.«arxiv-2501.04400».card_cartesianStencilThree`,
    `Papers.«arxiv-2501.04400».card_cartesianBoundarySlice`,
    `Papers.«arxiv-2501.04400».natCast_pow_pred_eq_rpow_div`,
    `Papers.«arxiv-2501.04400».card_cartesianBoundarySlice_eq_rpow_card_grid`,
    `Papers.«arxiv-2501.04400».pow_pred_div_pow_eq_one_div`,
    `Papers.«arxiv-2501.04400».tendsto_pow_pred_div_pow_atTop`,
    `Papers.«arxiv-2501.04400».pow_pred_le_pow_pow_pred`.
- **Online cost functions, exact ratio, qualitative behavior, and numerical benchmarks**:
  - `Papers.«arxiv-2501.04400».onlineCostSfom`, `Papers.«arxiv-2501.04400».onlineCostOpInf`,
    `Papers.«arxiv-2501.04400».onlineCostCoupled`, `Papers.«arxiv-2501.04400».onlineCostFom`,
    `Papers.«arxiv-2501.04400».offlineCostSfom_eq_onlineCostSfom_mul`,
    `Papers.«arxiv-2501.04400».offlineCostOpInf_eq_onlineCostOpInf_mul`.
  - `Papers.«arxiv-2501.04400».onlineCostCoupled_div_onlineCostFom`,
    `Papers.«arxiv-2501.04400».onlineCostCoupled_lt_onlineCostFom_iff`,
    `Papers.«arxiv-2501.04400».onlineCostCoupled_div_onlineCostFom_mono_nF`,
    `Papers.«arxiv-2501.04400».onlineCostCoupled_div_onlineCostFom_strictMono_nF`,
    `Papers.«arxiv-2501.04400».onlineCostCoupled_div_onlineCostFom_mono_r`,
    `Papers.«arxiv-2501.04400».onlineCostCoupled_div_onlineCostFom_strictMono_r`,
    `Papers.«arxiv-2501.04400».onlineCostCoupled_div_onlineCostFom_mono_nI`,
    `Papers.«arxiv-2501.04400».onlineCostCoupled_div_onlineCostFom_strictMono_nI`,
    `Papers.«arxiv-2501.04400».tendsto_onlineCostCoupled_div_onlineCostFom_one`,
    `Papers.«arxiv-2501.04400».tendsto_onlineCostFom_div_onlineCostCoupled_one`.
  - `Papers.«arxiv-2501.04400».burgers_onlineCostRatio_eq`,
    `Papers.«arxiv-2501.04400».burgers_onlineSpeedup_eq`,
    `Papers.«arxiv-2501.04400».burgers_onlineSpeedup_bounds`,
    `Papers.«arxiv-2501.04400».pineIslandGlacier_onlineSpeedup_gt_of_interface_le`,
    `Papers.«arxiv-2501.04400».pineIslandGlacier_speedup_tight_bounds`,
    `Papers.«arxiv-2501.04400».pineIslandGlacier_stencilNine_speedup_bounds`,
    `Papers.«arxiv-2501.04400».pineIslandGlacier_stencilNine_globalOpInf_ratio_bounds`.

## Source correspondence

- `sfom_opinf.tex` (`\label{sec:cost}`, lines 677–769, 816, 920):
  - Polynomial unknown-count leading asymptotics (`lines 686–696`):
    `Papers.«arxiv-2501.04400».tendsto_choose_add_one_div_pow_div_factorial`,
    `Papers.«arxiv-2501.04400».tendsto_choose_add_self_div_pow_div_factorial`,
    `Papers.«arxiv-2501.04400».tendsto_lsCost_choose_add_one_div_offlineCostSfom`,
    `Papers.«arxiv-2501.04400».tendsto_lsCost_choose_add_self_div_offlineCostSfom`.
  - Offline cost definitions (`\label{offline_cost}`, `\label{sfom_cost_1}`, `\label{op_cost_2}`,
    `\label{op_glob_1}`, `lines 681–713`): `Papers.«arxiv-2501.04400».offlineCostSfom`,
    `Papers.«arxiv-2501.04400».offlineCostOpInf`, `Papers.«arxiv-2501.04400».offlineCostCoupled`,
    `Papers.«arxiv-2501.04400».offlineCostGlobalOpInf`,
    `Papers.«arxiv-2501.04400».offlineCostGlobalSfom`.
  - Exact offline cost ratios and monotonicity (`\label{ratio_opg}`, `\label{ratio_sfomg}`,
    `\label{fig:cost}`, `lines 714–740`):
    `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalOpInf`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalSfom`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_div_offlineCostGlobalSfom_eq`,
    `Papers.«arxiv-2501.04400».offlineCostCoupled_lt_offlineCostGlobalSfom_iff`, and monotonicity
    theorems.
  - Cartesian codimension-1 interface and $3^d$ stencil scaling (`line 728`):
    `Papers.«arxiv-2501.04400».cartesianBoundarySliceEquiv`,
    `Papers.«arxiv-2501.04400».card_cartesianBoundarySlice`,
    `Papers.«arxiv-2501.04400».natCast_pow_pred_eq_rpow_div`,
    `Papers.«arxiv-2501.04400».tendsto_pow_pred_div_pow_atTop`,
    `Papers.«arxiv-2501.04400».pow_pred_le_pow_pow_pred`,
    `Papers.«arxiv-2501.04400».card_cartesianStencilThree`.
  - Online cost definitions, exact ratio, and speedup curves (`\label{online_cost_pred}`,
    `\label{online_sFOM_OpInf}`, `\label{online_cost_ratio}`, `\label{fig:online}`,
    `lines 741–769`): `Papers.«arxiv-2501.04400».onlineCostSfom`,
    `Papers.«arxiv-2501.04400».onlineCostOpInf`,
    `Papers.«arxiv-2501.04400».onlineCostCoupled`, `Papers.«arxiv-2501.04400».onlineCostFom`,
    `Papers.«arxiv-2501.04400».onlineCostCoupled_div_onlineCostFom`,
    `Papers.«arxiv-2501.04400».tendsto_onlineCostCoupled_div_onlineCostFom_one`,
    `Papers.«arxiv-2501.04400».tendsto_onlineCostFom_div_onlineCostCoupled_one`.
  - Numerical benchmark speedup evaluations (`lines 816, 920`):
    `Papers.«arxiv-2501.04400».burgers_onlineCostRatio_eq`,
    `Papers.«arxiv-2501.04400».burgers_onlineSpeedup_eq`,
    `Papers.«arxiv-2501.04400».burgers_onlineSpeedup_bounds`,
    `Papers.«arxiv-2501.04400».pineIslandGlacier_onlineSpeedup_gt_of_interface_le`,
    `Papers.«arxiv-2501.04400».pineIslandGlacier_speedup_tight_bounds`,
    `Papers.«arxiv-2501.04400».pineIslandGlacier_stencilNine_speedup_bounds`,
    `Papers.«arxiv-2501.04400».pineIslandGlacier_stencilNine_globalOpInf_ratio_bounds`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2501_04400

/-! ### Polynomial unknown-count leading asymptotics -/

private lemma tendsto_choose_add_div_pow_div_factorial (m k : ℕ) :
    Tendsto (fun s : ℕ ↦ (Nat.choose (s + m) k : ℝ) / ((s : ℝ) ^ k / (Nat.factorial k : ℝ)))
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun s : ℕ ↦ ((s : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have hrat : Tendsto (fun s : ℕ ↦ ((s + m : ℕ) : ℝ) / (s : ℝ)) atTop (𝓝 1) := by
    have hshift : Tendsto (fun s : ℕ ↦ (1 : ℝ) + (m : ℝ) * ((s : ℝ))⁻¹) atTop
        (𝓝 (1 + (m : ℝ) * 0)) :=
      tendsto_const_nhds.add (hinv.const_mul (m : ℝ))
    rw [mul_zero, add_zero] at hshift
    refine hshift.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    rw [add_div, div_self hs0, div_eq_mul_inv]
  have hchoose := TauCeti.tendsto_choose_div_pow_of_tendsto_div hrat hinv k
  rw [one_pow] at hchoose
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmul : Tendsto
      (fun s : ℕ ↦ ((Nat.choose (s + m) k : ℝ) / (s : ℝ) ^ k) * (Nat.factorial k : ℝ))
      atTop (𝓝 ((1 / (Nat.factorial k : ℝ)) * (Nat.factorial k : ℝ))) :=
    hchoose.mul_const (Nat.factorial k : ℝ)
  rw [one_div_mul_cancel hfac] at hmul
  refine hmul.congr fun s ↦ ?_
  rw [div_div_eq_mul_div, mul_div_right_comm]

/-- For every fixed degree `k`, the ratio of the binomial unknown count `Nat.choose (s + 1) k`
to its leading polynomial term `s ^ k / k!` tends to `1` as `s → ∞`. -/
theorem tendsto_choose_add_one_div_pow_div_factorial (k : ℕ) :
    Tendsto (fun s : ℕ ↦ (Nat.choose (s + 1) k : ℝ) / ((s : ℝ) ^ k / (Nat.factorial k : ℝ)))
      atTop (𝓝 1) :=
  tendsto_choose_add_div_pow_div_factorial 1 k

/-- For every fixed degree `k`, the ratio of the multiset monomial count `Nat.choose (s + k) k`
of polynomials of degree at most `k` in `s` variables to `s ^ k / k!` tends to `1` as `s → ∞`. -/
theorem tendsto_choose_add_self_div_pow_div_factorial (k : ℕ) :
    Tendsto (fun s : ℕ ↦ (Nat.choose (s + k) k : ℝ) / ((s : ℝ) ^ k / (Nat.factorial k : ℝ)))
      atTop (𝓝 1) :=
  tendsto_choose_add_div_pow_div_factorial k k

/-! ### Asymptotic offline computational cost models -/

/-- Leading-order offline least-squares cost `nF * (s ^ k / k!) ^ 2 * nT` for inferring a
sparse full-order model on `nF` degrees of freedom with stencil size `s`, polynomial order `k`,
and `nT` training snapshots. -/
noncomputable def offlineCostSfom (nF s nT : ℝ) (k : ℕ) : ℝ :=
  nF * (s ^ k / (k.factorial : ℝ)) ^ 2 * nT

/-- Definitional expansion of `offlineCostSfom`. -/
theorem offlineCostSfom_def (nF s nT : ℝ) (k : ℕ) :
    offlineCostSfom nF s nT k = nF * (s ^ k / (k.factorial : ℝ)) ^ 2 * nT := rfl

/-- When `nF = 0`, the sparse full-order offline cost vanishes. -/
@[simp, grind =] theorem offlineCostSfom_zero_left (s nT : ℝ) (k : ℕ) :
    offlineCostSfom 0 s nT k = 0 := by
  simp [offlineCostSfom]

/-- When `nT = 0`, the sparse full-order offline cost vanishes. -/
@[simp, grind =] theorem offlineCostSfom_zero_right (nF s : ℝ) (k : ℕ) :
    offlineCostSfom nF s 0 k = 0 := by
  simp [offlineCostSfom]

/-- Constant-order (`k = 0`) specialization of `offlineCostSfom`. -/
@[simp, grind =] theorem offlineCostSfom_zero (nF s nT : ℝ) :
    offlineCostSfom nF s nT 0 = nF * nT := by
  simp [offlineCostSfom]

/-- Linear-order (`k = 1`) specialization of `offlineCostSfom`. -/
@[simp, grind =] theorem offlineCostSfom_one (nF s nT : ℝ) :
    offlineCostSfom nF s nT 1 = nF * s ^ 2 * nT := by
  simp [offlineCostSfom]

/-- Quadratic-order (`k = 2`) specialization of `offlineCostSfom`. -/
@[simp, grind =] theorem offlineCostSfom_two (nF s nT : ℝ) :
    offlineCostSfom nF s nT 2 = nF * (s ^ 2 / 2) ^ 2 * nT := by
  simp [offlineCostSfom, Nat.factorial]

/-- Nonnegativity of `offlineCostSfom` for nonnegative `nF` and `nT`. -/
theorem offlineCostSfom_nonneg {nF nT : ℝ} (hnF : 0 ≤ nF) (s : ℝ) (hnT : 0 ≤ nT) (k : ℕ) :
    0 ≤ offlineCostSfom nF s nT k := by
  rw [offlineCostSfom_def]
  positivity

/-- Strict positivity of `offlineCostSfom` for positive `nF`, `s`, and `nT`. -/
theorem offlineCostSfom_pos {nF s nT : ℝ} (hnF : 0 < nF) (hs : 0 < s) (hnT : 0 < nT) (k : ℕ) :
    0 < offlineCostSfom nF s nT k := by
  rw [offlineCostSfom_def]
  positivity

/-- Exact `ℕ`-cast bridge for `offlineCostSfom`. -/
theorem offlineCostSfom_natCast (nF s nT k : ℕ) :
    offlineCostSfom (nF : ℝ) (s : ℝ) (nT : ℝ) k =
      ((nF * s ^ (2 * k) * nT : ℕ) : ℝ) / ((k.factorial ^ 2 : ℕ) : ℝ) := by
  rw [offlineCostSfom_def, div_pow, ← pow_mul, mul_comm k 2]
  push_cast
  ring

/-- The ratio of the exact `nF * (Nat.choose (s + 1) k) ^ 2 * nT` least-squares operation count
to `offlineCostSfom nF s nT k` tends to `1` as `s → ∞` for `0 < nF` and `0 < nT`. -/
theorem tendsto_lsCost_choose_add_one_div_offlineCostSfom {nF nT : ℝ} (hnF : 0 < nF)
    (hnT : 0 < nT) (k : ℕ) :
    Tendsto (fun s : ℕ ↦
        (nF * (Nat.choose (s + 1) k : ℝ) ^ 2 * nT) / offlineCostSfom nF (s : ℝ) nT k)
      atTop (𝓝 1) := by
  have hsq : Tendsto
      (fun s : ℕ ↦ ((Nat.choose (s + 1) k : ℝ) / ((s : ℝ) ^ k / (Nat.factorial k : ℝ))) ^ 2)
      atTop (𝓝 (1 ^ 2)) :=
    (tendsto_choose_add_one_div_pow_div_factorial k).pow 2
  rw [one_pow] at hsq
  refine hsq.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hnF0 : nF ≠ 0 := hnF.ne'
  have hnT0 : nT ≠ 0 := hnT.ne'
  rw [offlineCostSfom_def, div_pow]
  field_simp

/-- The ratio of the multiset least-squares operation count `nF * (Nat.choose (s + k) k) ^ 2 * nT`
to `offlineCostSfom nF s nT k` tends to `1` as `s → ∞` for `0 < nF` and `0 < nT`. -/
theorem tendsto_lsCost_choose_add_self_div_offlineCostSfom {nF nT : ℝ} (hnF : 0 < nF)
    (hnT : 0 < nT) (k : ℕ) :
    Tendsto (fun s : ℕ ↦
        (nF * (Nat.choose (s + k) k : ℝ) ^ 2 * nT) / offlineCostSfom nF (s : ℝ) nT k)
      atTop (𝓝 1) := by
  have hsq : Tendsto
      (fun s : ℕ ↦ ((Nat.choose (s + k) k : ℝ) / ((s : ℝ) ^ k / (Nat.factorial k : ℝ))) ^ 2)
      atTop (𝓝 (1 ^ 2)) :=
    (tendsto_choose_add_self_div_pow_div_factorial k).pow 2
  rw [one_pow] at hsq
  refine hsq.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hnF0 : nF ≠ 0 := hnF.ne'
  have hnT0 : nT ≠ 0 := hnT.ne'
  rw [offlineCostSfom_def, div_pow]
  field_simp

/-- Leading-order offline least-squares cost `r * ((r + nI) ^ k / k!) ^ 2 * nT` for Operator
Inference of reduced dimension `r` coupled to `nI` interface degrees of freedom with polynomial
order `k` and `nT` training snapshots. -/
noncomputable def offlineCostOpInf (r nI nT : ℝ) (k : ℕ) : ℝ :=
  r * ((r + nI) ^ k / (k.factorial : ℝ)) ^ 2 * nT

/-- Definitional expansion of `offlineCostOpInf`. -/
theorem offlineCostOpInf_def (r nI nT : ℝ) (k : ℕ) :
    offlineCostOpInf r nI nT k = r * ((r + nI) ^ k / (k.factorial : ℝ)) ^ 2 * nT := rfl

/-- When `r = 0`, the Operator Inference offline cost vanishes. -/
@[simp, grind =] theorem offlineCostOpInf_zero_left (nI nT : ℝ) (k : ℕ) :
    offlineCostOpInf 0 nI nT k = 0 := by
  simp [offlineCostOpInf]

/-- When `nT = 0`, the Operator Inference offline cost vanishes. -/
@[simp, grind =] theorem offlineCostOpInf_zero_right (r nI : ℝ) (k : ℕ) :
    offlineCostOpInf r nI 0 k = 0 := by
  simp [offlineCostOpInf]

/-- Constant-order (`k = 0`) specialization of `offlineCostOpInf`. -/
@[simp, grind =] theorem offlineCostOpInf_zero (r nI nT : ℝ) :
    offlineCostOpInf r nI nT 0 = r * nT := by
  simp [offlineCostOpInf]

/-- Linear-order (`k = 1`) specialization of `offlineCostOpInf`. -/
@[simp, grind =] theorem offlineCostOpInf_one (r nI nT : ℝ) :
    offlineCostOpInf r nI nT 1 = r * (r + nI) ^ 2 * nT := by
  simp [offlineCostOpInf]

/-- Quadratic-order (`k = 2`) specialization of `offlineCostOpInf`. -/
@[simp, grind =] theorem offlineCostOpInf_two (r nI nT : ℝ) :
    offlineCostOpInf r nI nT 2 = r * ((r + nI) ^ 2 / 2) ^ 2 * nT := by
  simp [offlineCostOpInf, Nat.factorial]

/-- Nonnegativity of `offlineCostOpInf` for nonnegative `r` and `nT`. -/
theorem offlineCostOpInf_nonneg {r nT : ℝ} (hr : 0 ≤ r) (nI : ℝ) (hnT : 0 ≤ nT) (k : ℕ) :
    0 ≤ offlineCostOpInf r nI nT k := by
  rw [offlineCostOpInf_def]
  positivity

/-- Strict positivity of `offlineCostOpInf` when `0 < r`, `0 ≤ nI`, and `0 < nT`. -/
theorem offlineCostOpInf_pos {r nI nT : ℝ} (hr : 0 < r) (hnI : 0 ≤ nI) (hnT : 0 < nT) (k : ℕ) :
    0 < offlineCostOpInf r nI nT k := by
  rw [offlineCostOpInf_def]
  have hrnI : 0 < r + nI := by linarith
  positivity

/-- Exact `ℕ`-cast bridge for `offlineCostOpInf`. -/
theorem offlineCostOpInf_natCast (r nI nT k : ℕ) :
    offlineCostOpInf (r : ℝ) (nI : ℝ) (nT : ℝ) k =
      ((r * (r + nI) ^ (2 * k) * nT : ℕ) : ℝ) / ((k.factorial ^ 2 : ℕ) : ℝ) := by
  rw [offlineCostOpInf_def, div_pow, ← pow_mul, mul_comm k 2]
  push_cast
  ring

/-- Combined leading-order offline least-squares cost of the coupled OpInf–sFOM method. -/
noncomputable def offlineCostCoupled (nF r nI s nT : ℝ) (k : ℕ) : ℝ :=
  offlineCostSfom nF s nT k + offlineCostOpInf r nI nT k

/-- Definitional expansion of `offlineCostCoupled`. -/
theorem offlineCostCoupled_def (nF r nI s nT : ℝ) (k : ℕ) :
    offlineCostCoupled nF r nI s nT k =
      offlineCostSfom nF s nT k + offlineCostOpInf r nI nT k := rfl

/-- When `nT = 0`, the coupled offline cost vanishes. -/
@[simp, grind =] theorem offlineCostCoupled_zero_right (nF r nI s : ℝ) (k : ℕ) :
    offlineCostCoupled nF r nI s 0 k = 0 := by
  simp [offlineCostCoupled]

/-- Constant-order (`k = 0`) specialization of `offlineCostCoupled`. -/
@[simp, grind =] theorem offlineCostCoupled_zero (nF r nI s nT : ℝ) :
    offlineCostCoupled nF r nI s nT 0 = nF * nT + r * nT := by
  simp [offlineCostCoupled]

/-- Linear-order (`k = 1`) specialization of `offlineCostCoupled`. -/
@[simp, grind =] theorem offlineCostCoupled_one (nF r nI s nT : ℝ) :
    offlineCostCoupled nF r nI s nT 1 = nF * s ^ 2 * nT + r * (r + nI) ^ 2 * nT := by
  simp [offlineCostCoupled]

/-- Quadratic-order (`k = 2`) specialization of `offlineCostCoupled`. -/
@[simp, grind =] theorem offlineCostCoupled_two (nF r nI s nT : ℝ) :
    offlineCostCoupled nF r nI s nT 2 =
      nF * (s ^ 2 / 2) ^ 2 * nT + r * ((r + nI) ^ 2 / 2) ^ 2 * nT := by
  simp [offlineCostCoupled]

/-- Nonnegativity of `offlineCostCoupled` when `0 ≤ nF`, `0 ≤ r`, and `0 ≤ nT`. -/
theorem offlineCostCoupled_nonneg {nF r nT : ℝ} (hnF : 0 ≤ nF) (hr : 0 ≤ r) (nI s : ℝ)
    (hnT : 0 ≤ nT) (k : ℕ) :
    0 ≤ offlineCostCoupled nF r nI s nT k :=
  add_nonneg (offlineCostSfom_nonneg hnF s hnT k) (offlineCostOpInf_nonneg hr nI hnT k)

/-- Strict positivity of `offlineCostCoupled` when the sFOM subdomain has positive dimension. -/
theorem offlineCostCoupled_pos_of_sfom {nF r s nT : ℝ} (hnF : 0 < nF) (hr : 0 ≤ r) (nI : ℝ)
    (hs : 0 < s) (hnT : 0 < nT) (k : ℕ) :
    0 < offlineCostCoupled nF r nI s nT k :=
  add_pos_of_pos_of_nonneg (offlineCostSfom_pos hnF hs hnT k)
    (offlineCostOpInf_nonneg hr nI hnT.le k)

/-- Strict positivity of `offlineCostCoupled` when the OpInf subdomain has positive dimension. -/
theorem offlineCostCoupled_pos_of_opInf {nF r nI nT : ℝ} (hnF : 0 ≤ nF) (hr : 0 < r)
    (hnI : 0 ≤ nI) (s : ℝ) (hnT : 0 < nT) (k : ℕ) :
    0 < offlineCostCoupled nF r nI s nT k :=
  add_pos_of_nonneg_of_pos (offlineCostSfom_nonneg hnF s hnT.le k)
    (offlineCostOpInf_pos hr hnI hnT k)

/-- Exact `ℕ`-cast bridge for `offlineCostCoupled`. -/
theorem offlineCostCoupled_natCast (nF r nI s nT k : ℕ) :
    offlineCostCoupled (nF : ℝ) (r : ℝ) (nI : ℝ) (s : ℝ) (nT : ℝ) k =
      (((nF * s ^ (2 * k) + r * (r + nI) ^ (2 * k)) * nT : ℕ) : ℝ) /
        ((k.factorial ^ 2 : ℕ) : ℝ) := by
  rw [offlineCostCoupled_def, offlineCostSfom_natCast, offlineCostOpInf_natCast]
  push_cast
  ring

/-- Leading-order offline least-squares cost `rg ^ (2 * k + 1) / (k!) ^ 2 * nT` for an uncoupled
global Operator Inference model of dimension `rg` with polynomial order `k` and `nT` snapshots. -/
noncomputable def offlineCostGlobalOpInf (rg nT : ℝ) (k : ℕ) : ℝ :=
  rg ^ (2 * k + 1) / (k.factorial : ℝ) ^ 2 * nT

/-- Definitional expansion of `offlineCostGlobalOpInf`. -/
theorem offlineCostGlobalOpInf_def (rg nT : ℝ) (k : ℕ) :
    offlineCostGlobalOpInf rg nT k = rg ^ (2 * k + 1) / (k.factorial : ℝ) ^ 2 * nT := rfl

/-- When `rg = 0`, the global Operator Inference offline cost vanishes. -/
@[simp, grind =] theorem offlineCostGlobalOpInf_zero_left (nT : ℝ) (k : ℕ) :
    offlineCostGlobalOpInf 0 nT k = 0 := by
  simp [offlineCostGlobalOpInf]

/-- When `nT = 0`, the global Operator Inference offline cost vanishes. -/
@[simp, grind =] theorem offlineCostGlobalOpInf_zero_right (rg : ℝ) (k : ℕ) :
    offlineCostGlobalOpInf rg 0 k = 0 := by
  simp [offlineCostGlobalOpInf]

/-- Constant-order (`k = 0`) specialization of `offlineCostGlobalOpInf`. -/
@[simp, grind =] theorem offlineCostGlobalOpInf_zero (rg nT : ℝ) :
    offlineCostGlobalOpInf rg nT 0 = rg * nT := by
  simp [offlineCostGlobalOpInf]

/-- Linear-order (`k = 1`) specialization of `offlineCostGlobalOpInf`. -/
@[simp, grind =] theorem offlineCostGlobalOpInf_one (rg nT : ℝ) :
    offlineCostGlobalOpInf rg nT 1 = rg ^ 3 * nT := by
  simp [offlineCostGlobalOpInf]

/-- Quadratic-order (`k = 2`) specialization of `offlineCostGlobalOpInf`. -/
@[simp, grind =] theorem offlineCostGlobalOpInf_two (rg nT : ℝ) :
    offlineCostGlobalOpInf rg nT 2 = rg ^ 5 / 4 * nT := by
  rw [offlineCostGlobalOpInf_def]
  norm_num [Nat.factorial]

/-- Global Operator Inference cost agrees with `offlineCostOpInf` when the interface count is
zero (`nI = 0`). -/
theorem offlineCostGlobalOpInf_eq_offlineCostOpInf_zero (rg nT : ℝ) (k : ℕ) :
    offlineCostGlobalOpInf rg nT k = offlineCostOpInf rg 0 nT k := by
  rw [offlineCostGlobalOpInf_def, offlineCostOpInf_def, add_zero, div_pow, ← pow_mul, mul_comm k 2,
    pow_succ']
  ring

/-- Nonnegativity of `offlineCostGlobalOpInf` for nonnegative `rg` and `nT`. -/
theorem offlineCostGlobalOpInf_nonneg {rg nT : ℝ} (hrg : 0 ≤ rg) (hnT : 0 ≤ nT) (k : ℕ) :
    0 ≤ offlineCostGlobalOpInf rg nT k := by
  rw [offlineCostGlobalOpInf_def]
  positivity

/-- Strict positivity of `offlineCostGlobalOpInf` for positive `rg` and `nT`. -/
theorem offlineCostGlobalOpInf_pos {rg nT : ℝ} (hrg : 0 < rg) (hnT : 0 < nT) (k : ℕ) :
    0 < offlineCostGlobalOpInf rg nT k := by
  rw [offlineCostGlobalOpInf_def]
  positivity

/-- Exact `ℕ`-cast bridge for `offlineCostGlobalOpInf`. -/
theorem offlineCostGlobalOpInf_natCast (rg nT k : ℕ) :
    offlineCostGlobalOpInf (rg : ℝ) (nT : ℝ) k =
      ((rg ^ (2 * k + 1) * nT : ℕ) : ℝ) / ((k.factorial ^ 2 : ℕ) : ℝ) := by
  rw [offlineCostGlobalOpInf_def]
  push_cast
  ring

/-- Leading-order offline least-squares cost `n * (s ^ k / k!) ^ 2 * nT` for a global sparse
full-order model across all `n` degrees of freedom. -/
noncomputable def offlineCostGlobalSfom (n s nT : ℝ) (k : ℕ) : ℝ :=
  n * (s ^ k / (k.factorial : ℝ)) ^ 2 * nT

/-- Definitional expansion of `offlineCostGlobalSfom`. -/
theorem offlineCostGlobalSfom_def (n s nT : ℝ) (k : ℕ) :
    offlineCostGlobalSfom n s nT k = n * (s ^ k / (k.factorial : ℝ)) ^ 2 * nT := rfl

/-- When `n = 0`, the global sparse full-order offline cost vanishes. -/
@[simp, grind =] theorem offlineCostGlobalSfom_zero_left (s nT : ℝ) (k : ℕ) :
    offlineCostGlobalSfom 0 s nT k = 0 := by
  simp [offlineCostGlobalSfom]

/-- When `nT = 0`, the global sparse full-order offline cost vanishes. -/
@[simp, grind =] theorem offlineCostGlobalSfom_zero_right (n s : ℝ) (k : ℕ) :
    offlineCostGlobalSfom n s 0 k = 0 := by
  simp [offlineCostGlobalSfom]

/-- Constant-order (`k = 0`) specialization of `offlineCostGlobalSfom`. -/
@[simp, grind =] theorem offlineCostGlobalSfom_zero (n s nT : ℝ) :
    offlineCostGlobalSfom n s nT 0 = n * nT := by
  simp [offlineCostGlobalSfom]

/-- Linear-order (`k = 1`) specialization of `offlineCostGlobalSfom`. -/
@[simp, grind =] theorem offlineCostGlobalSfom_one (n s nT : ℝ) :
    offlineCostGlobalSfom n s nT 1 = n * s ^ 2 * nT := by
  simp [offlineCostGlobalSfom]

/-- Quadratic-order (`k = 2`) specialization of `offlineCostGlobalSfom`. -/
@[simp, grind =] theorem offlineCostGlobalSfom_two (n s nT : ℝ) :
    offlineCostGlobalSfom n s nT 2 = n * (s ^ 2 / 2) ^ 2 * nT := by
  simp [offlineCostGlobalSfom, Nat.factorial]

/-- Global sFOM offline cost agrees with `offlineCostSfom` evaluated on the full dimension `n`. -/
theorem offlineCostGlobalSfom_eq_offlineCostSfom (n s nT : ℝ) (k : ℕ) :
    offlineCostGlobalSfom n s nT k = offlineCostSfom n s nT k := rfl

/-- Nonnegativity of `offlineCostGlobalSfom` for nonnegative `n` and `nT`. -/
theorem offlineCostGlobalSfom_nonneg {n nT : ℝ} (hn : 0 ≤ n) (s : ℝ) (hnT : 0 ≤ nT) (k : ℕ) :
    0 ≤ offlineCostGlobalSfom n s nT k :=
  offlineCostSfom_nonneg hn s hnT k

/-- Strict positivity of `offlineCostGlobalSfom` for positive `n`, `s`, and `nT`. -/
theorem offlineCostGlobalSfom_pos {n s nT : ℝ} (hn : 0 < n) (hs : 0 < s) (hnT : 0 < nT) (k : ℕ) :
    0 < offlineCostGlobalSfom n s nT k :=
  offlineCostSfom_pos hn hs hnT k

/-- Exact `ℕ`-cast bridge for `offlineCostGlobalSfom`. -/
theorem offlineCostGlobalSfom_natCast (n s nT k : ℕ) :
    offlineCostGlobalSfom (n : ℝ) (s : ℝ) (nT : ℝ) k =
      ((n * s ^ (2 * k) * nT : ℕ) : ℝ) / ((k.factorial ^ 2 : ℕ) : ℝ) :=
  offlineCostSfom_natCast n s nT k

/-! ### Exact offline cost ratio identities, monotonicity, and speedup criteria -/

/-- Positive-power division form of the offline cost ratio between coupled OpInf–sFOM and global
OpInf for `0 < r`, `0 < rg`, and `0 < nT`. -/
theorem offlineCostCoupled_div_offlineCostGlobalOpInf_eq_div (nF r nI s rg nT : ℝ) (k : ℕ)
    (hr : 0 < r) (hrg : 0 < rg) (hnT : 0 < nT) :
    offlineCostCoupled nF r nI s nT k / offlineCostGlobalOpInf rg nT k =
      ((nF / r) * (s / r) ^ (2 * k) + (1 + nI / r) ^ (2 * k)) / (rg / r) ^ (2 * k + 1) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hrg0 : rg ≠ 0 := hrg.ne'
  have hnT0 : nT ≠ 0 := hnT.ne'
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [offlineCostCoupled_def, offlineCostSfom_def, offlineCostOpInf_def, offlineCostGlobalOpInf_def,
    one_add_div hr0, div_pow, div_pow, div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul,
    mul_comm k 2, pow_succ]
  field_simp
  ring

/-- Exact offline cost ratio between coupled OpInf–sFOM and global OpInf expressed with negative
integer power `^ (-(2 * (k : ℤ) + 1))` for `0 < r`, `0 < rg`, and `0 < nT`. -/
theorem offlineCostCoupled_div_offlineCostGlobalOpInf (nF r nI s rg nT : ℝ) (k : ℕ)
    (hr : 0 < r) (hrg : 0 < rg) (hnT : 0 < nT) :
    offlineCostCoupled nF r nI s nT k / offlineCostGlobalOpInf rg nT k =
      ((nF / r) * (s / r) ^ (2 * k) + (1 + nI / r) ^ (2 * k)) *
        (rg / r) ^ (-(2 * (k : ℤ) + 1)) := by
  rw [offlineCostCoupled_div_offlineCostGlobalOpInf_eq_div nF r nI s rg nT k hr hrg hnT]
  have hz : (-(2 * (k : ℤ) + 1) : ℤ) = -((2 * k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [hz, zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- Simplified offline cost ratio between coupled OpInf–sFOM and global sFOM for `0 < n`, `0 < s`,
and `0 < nT`. -/
theorem offlineCostCoupled_div_offlineCostGlobalSfom_eq (nF r nI s n nT : ℝ) (k : ℕ)
    (hn : 0 < n) (hs : 0 < s) (hnT : 0 < nT) :
    offlineCostCoupled nF r nI s nT k / offlineCostGlobalSfom n s nT k =
      nF / n + (r / n) * ((r + nI) / s) ^ (2 * k) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hnT0 : nT ≠ 0 := hnT.ne'
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [offlineCostCoupled_def, offlineCostSfom_def, offlineCostOpInf_def, offlineCostGlobalSfom_def,
    div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  field_simp

/-- Positive-power division form of the offline cost ratio between coupled OpInf–sFOM and global
sFOM for `0 < r`, `0 < n`, `0 < s`, and `0 < nT`. -/
theorem offlineCostCoupled_div_offlineCostGlobalSfom_eq_div (nF r nI s n nT : ℝ) (k : ℕ)
    (hr : 0 < r) (hn : 0 < n) (hs : 0 < s) (hnT : 0 < nT) :
    offlineCostCoupled nF r nI s nT k / offlineCostGlobalSfom n s nT k =
      nF / n + (r / n) * (1 + nI / r) ^ (2 * k) / (s / r) ^ (2 * k) := by
  rw [offlineCostCoupled_div_offlineCostGlobalSfom_eq nF r nI s n nT k hn hs hnT]
  have hr0 : r ≠ 0 := hr.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hn0 : n ≠ 0 := hn.ne'
  rw [one_add_div hr0, div_pow, div_pow, div_pow]
  field_simp

/-- Exact offline cost ratio between coupled OpInf–sFOM and global sFOM expressed with negative
integer power `^ (-(2 * (k : ℤ)))` for `0 < r`, `0 < n`, `0 < s`, and `0 < nT`. -/
theorem offlineCostCoupled_div_offlineCostGlobalSfom (nF r nI s n nT : ℝ) (k : ℕ)
    (hr : 0 < r) (hn : 0 < n) (hs : 0 < s) (hnT : 0 < nT) :
    offlineCostCoupled nF r nI s nT k / offlineCostGlobalSfom n s nT k =
      nF / n + (r / n) * (1 + nI / r) ^ (2 * k) * (s / r) ^ (-(2 * (k : ℤ))) := by
  rw [offlineCostCoupled_div_offlineCostGlobalSfom_eq_div nF r nI s n nT k hr hn hs hnT]
  have hz : (-(2 * (k : ℤ)) : ℤ) = -((2 * k : ℕ) : ℤ) := by push_cast; ring
  rw [hz, zpow_neg, zpow_natCast]
  ring

private lemma offlineCostCoupled_mono_nF {nF₁ nF₂ : ℝ} (hnF : nF₁ ≤ nF₂) (r nI s : ℝ)
    {nT : ℝ} (hnT : 0 ≤ nT) (k : ℕ) :
    offlineCostCoupled nF₁ r nI s nT k ≤ offlineCostCoupled nF₂ r nI s nT k := by
  rw [offlineCostCoupled_def, offlineCostCoupled_def, add_le_add_iff_right, offlineCostSfom_def,
    offlineCostSfom_def]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnF (sq_nonneg _)) hnT

private lemma offlineCostCoupled_strictMono_nF {nF₁ nF₂ s nT : ℝ} (hnF : nF₁ < nF₂) (r nI : ℝ)
    (hs : 0 < s) (hnT : 0 < nT) (k : ℕ) :
    offlineCostCoupled nF₁ r nI s nT k < offlineCostCoupled nF₂ r nI s nT k := by
  rw [offlineCostCoupled_def, offlineCostCoupled_def, add_lt_add_iff_right, offlineCostSfom_def,
    offlineCostSfom_def]
  have hsq : 0 < (s ^ k / (k.factorial : ℝ)) ^ 2 := by positivity
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hnF hsq) hnT

private lemma offlineCostCoupled_mono_nI (nF : ℝ) {r nI₁ nI₂ nT : ℝ} (hr : 0 ≤ r)
    (hnI₁ : 0 ≤ nI₁) (hnI : nI₁ ≤ nI₂) (s : ℝ) (hnT : 0 ≤ nT) (k : ℕ) :
    offlineCostCoupled nF r nI₁ s nT k ≤ offlineCostCoupled nF r nI₂ s nT k := by
  rw [offlineCostCoupled_def, offlineCostCoupled_def, add_le_add_iff_left, offlineCostOpInf_def,
    offlineCostOpInf_def]
  have hpow : (r + nI₁) ^ k ≤ (r + nI₂) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith) k
  have hdiv : (r + nI₁) ^ k / (k.factorial : ℝ) ≤ (r + nI₂) ^ k / (k.factorial : ℝ) :=
    div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
  have hsq : ((r + nI₁) ^ k / (k.factorial : ℝ)) ^ 2 ≤ ((r + nI₂) ^ k / (k.factorial : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiv 2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hr) hnT

private lemma offlineCostCoupled_strictMono_nI (nF : ℝ) {r nI₁ nI₂ nT : ℝ} (hr : 0 < r)
    (hnI₁ : 0 ≤ nI₁) (hnI : nI₁ < nI₂) (s : ℝ) (hnT : 0 < nT) {k : ℕ} (hk : 1 ≤ k) :
    offlineCostCoupled nF r nI₁ s nT k < offlineCostCoupled nF r nI₂ s nT k := by
  rw [offlineCostCoupled_def, offlineCostCoupled_def, add_lt_add_iff_left, offlineCostOpInf_def,
    offlineCostOpInf_def]
  have hbase : 0 ≤ r + nI₁ := by linarith
  have hpow : (r + nI₁) ^ k < (r + nI₂) ^ k :=
    pow_lt_pow_left₀ (by linarith) hbase (by omega)
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdiv : (r + nI₁) ^ k / (k.factorial : ℝ) < (r + nI₂) ^ k / (k.factorial : ℝ) :=
    div_lt_div_of_pos_right hpow hfac
  have hsq : ((r + nI₁) ^ k / (k.factorial : ℝ)) ^ 2 < ((r + nI₂) ^ k / (k.factorial : ℝ)) ^ 2 :=
    pow_lt_pow_left₀ hdiv (by positivity) (by decide)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsq hr) hnT

private lemma offlineCostCoupled_mono_r (nF : ℝ) {r₁ r₂ nI nT : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    (hnI : 0 ≤ nI) (s : ℝ) (hnT : 0 ≤ nT) (k : ℕ) :
    offlineCostCoupled nF r₁ nI s nT k ≤ offlineCostCoupled nF r₂ nI s nT k := by
  rw [offlineCostCoupled_def, offlineCostCoupled_def, add_le_add_iff_left, offlineCostOpInf_def,
    offlineCostOpInf_def]
  have hpow : (r₁ + nI) ^ k ≤ (r₂ + nI) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith) k
  have hdiv : (r₁ + nI) ^ k / (k.factorial : ℝ) ≤ (r₂ + nI) ^ k / (k.factorial : ℝ) :=
    div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
  have hsq : ((r₁ + nI) ^ k / (k.factorial : ℝ)) ^ 2 ≤ ((r₂ + nI) ^ k / (k.factorial : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiv 2
  have hmul : r₁ * ((r₁ + nI) ^ k / (k.factorial : ℝ)) ^ 2 ≤
      r₂ * ((r₂ + nI) ^ k / (k.factorial : ℝ)) ^ 2 :=
    mul_le_mul hr hsq (sq_nonneg _) (by linarith)
  exact mul_le_mul_of_nonneg_right hmul hnT

private lemma offlineCostCoupled_strictMono_r (nF : ℝ) {r₁ r₂ nI nT : ℝ} (hr₁ : 0 ≤ r₁)
    (hr : r₁ < r₂) (hnI : 0 ≤ nI) (s : ℝ) (hnT : 0 < nT) (k : ℕ) :
    offlineCostCoupled nF r₁ nI s nT k < offlineCostCoupled nF r₂ nI s nT k := by
  rw [offlineCostCoupled_def, offlineCostCoupled_def, add_lt_add_iff_left, offlineCostOpInf_def,
    offlineCostOpInf_def]
  have hr₂nI : 0 < r₂ + nI := by linarith
  have hpow : (r₁ + nI) ^ k ≤ (r₂ + nI) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith) k
  have hdiv : (r₁ + nI) ^ k / (k.factorial : ℝ) ≤ (r₂ + nI) ^ k / (k.factorial : ℝ) :=
    div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
  have hsq : ((r₁ + nI) ^ k / (k.factorial : ℝ)) ^ 2 ≤ ((r₂ + nI) ^ k / (k.factorial : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdiv 2
  have hsq_pos : 0 < ((r₂ + nI) ^ k / (k.factorial : ℝ)) ^ 2 := by positivity
  have hmul : r₁ * ((r₁ + nI) ^ k / (k.factorial : ℝ)) ^ 2 <
      r₂ * ((r₂ + nI) ^ k / (k.factorial : ℝ)) ^ 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsq hr₁) (mul_lt_mul_of_pos_right hr hsq_pos)
  exact mul_lt_mul_of_pos_right hmul hnT

/-- The coupled-to-global-OpInf offline cost ratio is monotone increasing in `nF`. -/
theorem offlineCostCoupled_div_offlineCostGlobalOpInf_mono_nF {nF₁ nF₂ rg nT : ℝ}
    (hnF : nF₁ ≤ nF₂) (r nI s : ℝ) (hrg : 0 < rg) (hnT : 0 < nT) (k : ℕ) :
    offlineCostCoupled nF₁ r nI s nT k / offlineCostGlobalOpInf rg nT k ≤
      offlineCostCoupled nF₂ r nI s nT k / offlineCostGlobalOpInf rg nT k :=
  div_le_div_of_nonneg_right (offlineCostCoupled_mono_nF hnF r nI s hnT.le k)
    (offlineCostGlobalOpInf_pos hrg hnT k).le

/-- The coupled-to-global-OpInf offline cost ratio is strictly increasing in `nF` when `0 < s`,
`0 < rg`, and `0 < nT`. -/
theorem offlineCostCoupled_div_offlineCostGlobalOpInf_strictMono_nF {nF₁ nF₂ s rg nT : ℝ}
    (hnF : nF₁ < nF₂) (r nI : ℝ) (hs : 0 < s) (hrg : 0 < rg) (hnT : 0 < nT) (k : ℕ) :
    offlineCostCoupled nF₁ r nI s nT k / offlineCostGlobalOpInf rg nT k <
      offlineCostCoupled nF₂ r nI s nT k / offlineCostGlobalOpInf rg nT k :=
  div_lt_div_of_pos_right (offlineCostCoupled_strictMono_nF hnF r nI hs hnT k)
    (offlineCostGlobalOpInf_pos hrg hnT k)

/-- The coupled-to-global-OpInf offline cost ratio is monotone increasing in `nI` for `0 ≤ r` and
`0 ≤ nI₁`. -/
theorem offlineCostCoupled_div_offlineCostGlobalOpInf_mono_nI (nF : ℝ) {r nI₁ nI₂ rg nT : ℝ}
    (hr : 0 ≤ r) (hnI₁ : 0 ≤ nI₁) (hnI : nI₁ ≤ nI₂) (s : ℝ) (hrg : 0 < rg) (hnT : 0 < nT)
    (k : ℕ) :
    offlineCostCoupled nF r nI₁ s nT k / offlineCostGlobalOpInf rg nT k ≤
      offlineCostCoupled nF r nI₂ s nT k / offlineCostGlobalOpInf rg nT k :=
  div_le_div_of_nonneg_right (offlineCostCoupled_mono_nI nF hr hnI₁ hnI s hnT.le k)
    (offlineCostGlobalOpInf_pos hrg hnT k).le

/-- The coupled-to-global-OpInf offline cost ratio is strictly increasing in `nI` for `0 < r`,
`0 ≤ nI₁`, and `1 ≤ k`. -/
theorem offlineCostCoupled_div_offlineCostGlobalOpInf_strictMono_nI (nF : ℝ) {r nI₁ nI₂ rg nT : ℝ}
    (hr : 0 < r) (hnI₁ : 0 ≤ nI₁) (hnI : nI₁ < nI₂) (s : ℝ) (hrg : 0 < rg) (hnT : 0 < nT)
    {k : ℕ} (hk : 1 ≤ k) :
    offlineCostCoupled nF r nI₁ s nT k / offlineCostGlobalOpInf rg nT k <
      offlineCostCoupled nF r nI₂ s nT k / offlineCostGlobalOpInf rg nT k :=
  div_lt_div_of_pos_right (offlineCostCoupled_strictMono_nI nF hr hnI₁ hnI s hnT hk)
    (offlineCostGlobalOpInf_pos hrg hnT k)

/-- The coupled-to-global-OpInf offline cost ratio is monotone increasing in `r` for `0 ≤ r₁` and
`0 ≤ nI`. -/
theorem offlineCostCoupled_div_offlineCostGlobalOpInf_mono_r (nF : ℝ) {r₁ r₂ nI rg nT : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (hnI : 0 ≤ nI) (s : ℝ) (hrg : 0 < rg) (hnT : 0 < nT) (k : ℕ) :
    offlineCostCoupled nF r₁ nI s nT k / offlineCostGlobalOpInf rg nT k ≤
      offlineCostCoupled nF r₂ nI s nT k / offlineCostGlobalOpInf rg nT k :=
  div_le_div_of_nonneg_right (offlineCostCoupled_mono_r nF hr₁ hr hnI s hnT.le k)
    (offlineCostGlobalOpInf_pos hrg hnT k).le

/-- The coupled-to-global-OpInf offline cost ratio is strictly increasing in `r` for `0 ≤ r₁ < r₂`
and `0 ≤ nI`. -/
theorem offlineCostCoupled_div_offlineCostGlobalOpInf_strictMono_r (nF : ℝ) {r₁ r₂ nI rg nT : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) (hnI : 0 ≤ nI) (s : ℝ) (hrg : 0 < rg) (hnT : 0 < nT) (k : ℕ) :
    offlineCostCoupled nF r₁ nI s nT k / offlineCostGlobalOpInf rg nT k <
      offlineCostCoupled nF r₂ nI s nT k / offlineCostGlobalOpInf rg nT k :=
  div_lt_div_of_pos_right (offlineCostCoupled_strictMono_r nF hr₁ hr hnI s hnT k)
    (offlineCostGlobalOpInf_pos hrg hnT k)

/-- The coupled-to-global-sFOM offline cost ratio is monotone increasing in `nF`. -/
theorem offlineCostCoupled_div_offlineCostGlobalSfom_mono_nF {nF₁ nF₂ n s nT : ℝ}
    (hnF : nF₁ ≤ nF₂) (r nI : ℝ) (hn : 0 < n) (hs : 0 < s) (hnT : 0 < nT) (k : ℕ) :
    offlineCostCoupled nF₁ r nI s nT k / offlineCostGlobalSfom n s nT k ≤
      offlineCostCoupled nF₂ r nI s nT k / offlineCostGlobalSfom n s nT k :=
  div_le_div_of_nonneg_right (offlineCostCoupled_mono_nF hnF r nI s hnT.le k)
    (offlineCostGlobalSfom_pos hn hs hnT k).le

/-- The coupled-to-global-sFOM offline cost ratio is strictly increasing in `nF` for `0 < n`,
`0 < s`, and `0 < nT`. -/
theorem offlineCostCoupled_div_offlineCostGlobalSfom_strictMono_nF {nF₁ nF₂ n s nT : ℝ}
    (hnF : nF₁ < nF₂) (r nI : ℝ) (hn : 0 < n) (hs : 0 < s) (hnT : 0 < nT) (k : ℕ) :
    offlineCostCoupled nF₁ r nI s nT k / offlineCostGlobalSfom n s nT k <
      offlineCostCoupled nF₂ r nI s nT k / offlineCostGlobalSfom n s nT k :=
  div_lt_div_of_pos_right (offlineCostCoupled_strictMono_nF hnF r nI hs hnT k)
    (offlineCostGlobalSfom_pos hn hs hnT k)

/-- The coupled-to-global-sFOM offline cost ratio is monotone increasing in `nI` for `0 ≤ r` and
`0 ≤ nI₁`. -/
theorem offlineCostCoupled_div_offlineCostGlobalSfom_mono_nI (nF : ℝ) {r nI₁ nI₂ n s nT : ℝ}
    (hr : 0 ≤ r) (hnI₁ : 0 ≤ nI₁) (hnI : nI₁ ≤ nI₂) (hn : 0 < n) (hs : 0 < s) (hnT : 0 < nT)
    (k : ℕ) :
    offlineCostCoupled nF r nI₁ s nT k / offlineCostGlobalSfom n s nT k ≤
      offlineCostCoupled nF r nI₂ s nT k / offlineCostGlobalSfom n s nT k :=
  div_le_div_of_nonneg_right (offlineCostCoupled_mono_nI nF hr hnI₁ hnI s hnT.le k)
    (offlineCostGlobalSfom_pos hn hs hnT k).le

/-- The coupled-to-global-sFOM offline cost ratio is strictly increasing in `nI` for `0 < r`,
`0 ≤ nI₁`, and `1 ≤ k`. -/
theorem offlineCostCoupled_div_offlineCostGlobalSfom_strictMono_nI (nF : ℝ) {r nI₁ nI₂ n s nT : ℝ}
    (hr : 0 < r) (hnI₁ : 0 ≤ nI₁) (hnI : nI₁ < nI₂) (hn : 0 < n) (hs : 0 < s) (hnT : 0 < nT)
    {k : ℕ} (hk : 1 ≤ k) :
    offlineCostCoupled nF r nI₁ s nT k / offlineCostGlobalSfom n s nT k <
      offlineCostCoupled nF r nI₂ s nT k / offlineCostGlobalSfom n s nT k :=
  div_lt_div_of_pos_right (offlineCostCoupled_strictMono_nI nF hr hnI₁ hnI s hnT hk)
    (offlineCostGlobalSfom_pos hn hs hnT k)

/-- The coupled-to-global-sFOM offline cost ratio is monotone increasing in `r` for `0 ≤ r₁` and
`0 ≤ nI`. -/
theorem offlineCostCoupled_div_offlineCostGlobalSfom_mono_r (nF : ℝ) {r₁ r₂ nI n s nT : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (hnI : 0 ≤ nI) (hn : 0 < n) (hs : 0 < s) (hnT : 0 < nT)
    (k : ℕ) :
    offlineCostCoupled nF r₁ nI s nT k / offlineCostGlobalSfom n s nT k ≤
      offlineCostCoupled nF r₂ nI s nT k / offlineCostGlobalSfom n s nT k :=
  div_le_div_of_nonneg_right (offlineCostCoupled_mono_r nF hr₁ hr hnI s hnT.le k)
    (offlineCostGlobalSfom_pos hn hs hnT k).le

/-- The coupled-to-global-sFOM offline cost ratio is strictly increasing in `r` for `0 ≤ r₁ < r₂`
and `0 ≤ nI`. -/
theorem offlineCostCoupled_div_offlineCostGlobalSfom_strictMono_r (nF : ℝ) {r₁ r₂ nI n s nT : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) (hnI : 0 ≤ nI) (hn : 0 < n) (hs : 0 < s) (hnT : 0 < nT)
    (k : ℕ) :
    offlineCostCoupled nF r₁ nI s nT k / offlineCostGlobalSfom n s nT k <
      offlineCostCoupled nF r₂ nI s nT k / offlineCostGlobalSfom n s nT k :=
  div_lt_div_of_pos_right (offlineCostCoupled_strictMono_r nF hr₁ hr hnI s hnT k)
    (offlineCostGlobalSfom_pos hn hs hnT k)

/-- Necessary and sufficient criterion for coupled OpInf–sFOM to have strictly smaller offline
cost than a global sFOM when `0 < s` and `0 < nT`. -/
theorem offlineCostCoupled_lt_offlineCostGlobalSfom_iff (nF r nI s n nT : ℝ) (k : ℕ)
    (hs : 0 < s) (hnT : 0 < nT) :
    offlineCostCoupled nF r nI s nT k < offlineCostGlobalSfom n s nT k ↔
      nF + r * ((r + nI) / s) ^ (2 * k) < n := by
  have hs0 : s ≠ 0 := hs.ne'
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hunit : 0 < (s ^ k / (k.factorial : ℝ)) ^ 2 * nT := by positivity
  have hlhs : offlineCostCoupled nF r nI s nT k =
      (nF + r * ((r + nI) / s) ^ (2 * k)) * ((s ^ k / (k.factorial : ℝ)) ^ 2 * nT) := by
    rw [offlineCostCoupled_def, offlineCostSfom_def, offlineCostOpInf_def, div_pow, div_pow,
      div_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
    field_simp
  have hrhs : offlineCostGlobalSfom n s nT k = n * ((s ^ k / (k.factorial : ℝ)) ^ 2 * nT) := by
    rw [offlineCostGlobalSfom_def, mul_assoc]
  rw [hlhs, hrhs, mul_lt_mul_iff_left₀ hunit]

/-- Offline speedup over global sFOM strictly exceeds `1` if and only if the ROM-subdomain DOF
count `n - nF` exceeds `r * ((r + nI) / s) ^ (2 * k)`. -/
theorem one_lt_offlineCostGlobalSfom_div_offlineCostCoupled_iff (nF r nI s n nT : ℝ) (k : ℕ)
    (hs : 0 < s) (hnT : 0 < nT) (hc : 0 < offlineCostCoupled nF r nI s nT k) :
    1 < offlineCostGlobalSfom n s nT k / offlineCostCoupled nF r nI s nT k ↔
      r * ((r + nI) / s) ^ (2 * k) < n - nF := by
  rw [one_lt_div hc, offlineCostCoupled_lt_offlineCostGlobalSfom_iff nF r nI s n nT k hs hnT]
  constructor <;> intro h <;> linarith

/-- Necessary and sufficient criterion for coupled OpInf–sFOM to have strictly smaller offline
cost than an uncoupled global OpInf of dimension `rg` when `0 < nT`. -/
theorem offlineCostCoupled_lt_offlineCostGlobalOpInf_iff (nF r nI s rg nT : ℝ) (k : ℕ)
    (hnT : 0 < nT) :
    offlineCostCoupled nF r nI s nT k < offlineCostGlobalOpInf rg nT k ↔
      nF * s ^ (2 * k) + r * (r + nI) ^ (2 * k) < rg ^ (2 * k + 1) := by
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hscale : 0 < nT / (k.factorial : ℝ) ^ 2 := by positivity
  have hlhs : offlineCostCoupled nF r nI s nT k =
      (nF * s ^ (2 * k) + r * (r + nI) ^ (2 * k)) * (nT / (k.factorial : ℝ) ^ 2) := by
    rw [offlineCostCoupled_def, offlineCostSfom_def, offlineCostOpInf_def, div_pow, div_pow,
      ← pow_mul, ← pow_mul, mul_comm k 2]
    ring
  have hrhs : offlineCostGlobalOpInf rg nT k =
      rg ^ (2 * k + 1) * (nT / (k.factorial : ℝ) ^ 2) := by
    rw [offlineCostGlobalOpInf_def]
    ring
  rw [hlhs, hrhs, mul_lt_mul_iff_left₀ hscale]

/-! ### Cartesian codimension-1 interface and stencil DOF scaling -/

/-- Equivalence between the codimension-`1` boundary slice
`{x : Fin d → Fin M | x ⟨0, hd⟩ = ⟨0, hM⟩}` of a `d`-dimensional `M`-point hypercube grid and
the `(d - 1)`-dimensional hypercube grid `Fin (d - 1) → Fin M`. -/
def cartesianBoundarySliceEquiv {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) :
    {x : Fin d → Fin M | x ⟨0, hd⟩ = ⟨0, hM⟩} ≃ (Fin (d - 1) → Fin M) where
  toFun x j := x.1 ⟨j.1 + 1, by omega⟩
  invFun y :=
    ⟨fun i ↦ if h0 : i.1 = 0 then ⟨0, hM⟩ else y ⟨i.1 - 1, by omega⟩, by simp⟩
  left_inv x := by
    ext i
    by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, hd⟩ := Fin.ext hi
      subst hi0
      have hx0 : x.1 ⟨0, hd⟩ = ⟨0, hM⟩ := x.2
      simp [hx0]
    · simp [hi, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)]
  right_inv y := by
    ext j
    simp

/-- Forward evaluation of `cartesianBoundarySliceEquiv` drops the initial coordinate. -/
@[simp, grind =] theorem cartesianBoundarySliceEquiv_apply {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (x : {x : Fin d → Fin M | x ⟨0, hd⟩ = ⟨0, hM⟩}) (j : Fin (d - 1)) :
    cartesianBoundarySliceEquiv hd hM x j = x.1 ⟨j.1 + 1, by omega⟩ := rfl

/-- Inverse of `cartesianBoundarySliceEquiv` evaluates to `⟨0, hM⟩` at coordinate `0`. -/
@[simp, grind =] theorem cartesianBoundarySliceEquiv_symm_apply_zero {d M : ℕ} (hd : 1 ≤ d)
    (hM : 1 ≤ M) (y : Fin (d - 1) → Fin M) :
    ((cartesianBoundarySliceEquiv hd hM).symm y : Fin d → Fin M) ⟨0, hd⟩ = ⟨0, hM⟩ := by
  simp [cartesianBoundarySliceEquiv]

/-- Inverse of `cartesianBoundarySliceEquiv` shifts remaining coordinates by `1`. -/
@[simp, grind =] theorem cartesianBoundarySliceEquiv_symm_apply_succ {d M : ℕ} (hd : 1 ≤ d)
    (hM : 1 ≤ M) (y : Fin (d - 1) → Fin M) (j : Fin (d - 1)) :
    ((cartesianBoundarySliceEquiv hd hM).symm y : Fin d → Fin M) ⟨j.1 + 1, by omega⟩ = y j := by
  simp [cartesianBoundarySliceEquiv]

/-- Total degree-of-freedom count of a `d`-dimensional Cartesian grid with `M` nodes per axis. -/
theorem card_cartesianGrid (d M : ℕ) : Fintype.card (Fin d → Fin M) = M ^ d := by
  simp

/-- Cardinality `3 ^ d` of a `3`-point Cartesian tensor-product stencil in `d` spatial
dimensions. -/
theorem card_cartesianStencilThree (d : ℕ) : Fintype.card (Fin d → Fin 3) = 3 ^ d := by
  simp

/-- Exact cardinality `M ^ (d - 1)` of a codimension-`1` Cartesian boundary slice for `1 ≤ d` and
`1 ≤ M`. -/
theorem card_cartesianBoundarySlice {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) :
    Fintype.card {x : Fin d → Fin M | x ⟨0, hd⟩ = ⟨0, hM⟩} = M ^ (d - 1) := by
  rw [Fintype.card_congr (cartesianBoundarySliceEquiv hd hM), card_cartesianGrid]

/-- Exact fractional power law expressing `M ^ (d - 1)` as `(M ^ d) ^ ((d - 1) / d)` via
`Real.rpow` for `1 ≤ d`. -/
theorem natCast_pow_pred_eq_rpow_div {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    ((M ^ (d - 1) : ℕ) : ℝ) = ((M ^ d : ℕ) : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) d,
    ← Real.rpow_mul (Nat.cast_nonneg M), mul_div_cancel₀ _ hd0, Real.rpow_natCast]

/-- Exact fractional power law relating the codimension-`1` boundary slice DOF count to the
total `d`-dimensional hypercube DOF count. -/
theorem card_cartesianBoundarySlice_eq_rpow_card_grid {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) :
    (Fintype.card {x : Fin d → Fin M | x ⟨0, hd⟩ = ⟨0, hM⟩} : ℝ) =
      (Fintype.card (Fin d → Fin M) : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) := by
  rw [card_cartesianBoundarySlice hd hM, card_cartesianGrid, natCast_pow_pred_eq_rpow_div hd M]

/-- Exact relative interface fraction `(M ^ (d - 1)) / (M ^ d) = 1 / M` for `1 ≤ d` and `1 ≤ M`. -/
theorem pow_pred_div_pow_eq_one_div {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) :
    ((M : ℝ) ^ (d - 1)) / ((M : ℝ) ^ d) = 1 / (M : ℝ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
  conv_lhs => rw [hd_eq, pow_succ]
  exact mul_div_mul_left 1 (M : ℝ) (pow_ne_zero (d - 1) hM0) |>.symm.trans (by simp) |>.symm

/-- Vanishing relative interface fraction `(M ^ (d - 1)) / (M ^ d) → 0` as grid resolution
`M → ∞` in any positive spatial dimension `1 ≤ d`. -/
theorem tendsto_pow_pred_div_pow_atTop {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun M : ℕ ↦ ((M : ℝ) ^ (d - 1)) / ((M : ℝ) ^ d)) atTop (𝓝 0) := by
  refine tendsto_inv_atTop_nhds_zero_nat.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  rw [pow_pred_div_pow_eq_one_div hd hM, one_div]

/-- Coarse polynomial upper-bound comparison `M ^ (d - 1) ≤ (M ^ d) ^ (d - 1)` for `1 ≤ d`. -/
theorem pow_pred_le_pow_pow_pred {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    M ^ (d - 1) ≤ (M ^ d) ^ (d - 1) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rcases eq_or_lt_of_le hd with rfl | hd2
    · simp
    · rw [zero_pow (by omega), zero_pow (by omega), zero_pow (by omega)]
  · exact Nat.pow_le_pow_left (Nat.le_self_pow (by omega) M) (d - 1)

/-! ### Online computational cost models, exact ratio, and benchmark speedups -/

/-- Leading-order online matrix–vector evaluation cost `nF * (s ^ k / k!) * nt` of the sparse
full-order subdomain model over `nt` time-integration steps. -/
noncomputable def onlineCostSfom (nF s nt : ℝ) (k : ℕ) : ℝ :=
  nF * (s ^ k / (k.factorial : ℝ)) * nt

/-- Definitional expansion of `onlineCostSfom`. -/
theorem onlineCostSfom_def (nF s nt : ℝ) (k : ℕ) :
    onlineCostSfom nF s nt k = nF * (s ^ k / (k.factorial : ℝ)) * nt := rfl

/-- When `nF = 0`, the online sFOM cost vanishes. -/
@[simp, grind =] theorem onlineCostSfom_zero_left (s nt : ℝ) (k : ℕ) :
    onlineCostSfom 0 s nt k = 0 := by
  simp [onlineCostSfom]

/-- When `nt = 0`, the online sFOM cost vanishes. -/
@[simp, grind =] theorem onlineCostSfom_zero_right (nF s : ℝ) (k : ℕ) :
    onlineCostSfom nF s 0 k = 0 := by
  simp [onlineCostSfom]

/-- Constant-order (`k = 0`) specialization of `onlineCostSfom`. -/
@[simp, grind =] theorem onlineCostSfom_zero (nF s nt : ℝ) :
    onlineCostSfom nF s nt 0 = nF * nt := by
  simp [onlineCostSfom]

/-- Linear-order (`k = 1`) specialization of `onlineCostSfom`. -/
@[simp, grind =] theorem onlineCostSfom_one (nF s nt : ℝ) :
    onlineCostSfom nF s nt 1 = nF * s * nt := by
  simp [onlineCostSfom]

/-- Quadratic-order (`k = 2`) specialization of `onlineCostSfom`. -/
@[simp, grind =] theorem onlineCostSfom_two (nF s nt : ℝ) :
    onlineCostSfom nF s nt 2 = nF * (s ^ 2 / 2) * nt := by
  simp [onlineCostSfom, Nat.factorial]

/-- Nonnegativity of `onlineCostSfom` for nonnegative `nF`, `s`, and `nt`. -/
theorem onlineCostSfom_nonneg {nF s nt : ℝ} (hnF : 0 ≤ nF) (hs : 0 ≤ s) (hnt : 0 ≤ nt) (k : ℕ) :
    0 ≤ onlineCostSfom nF s nt k := by
  rw [onlineCostSfom_def]
  positivity

/-- Strict positivity of `onlineCostSfom` for positive `nF`, `s`, and `nt`. -/
theorem onlineCostSfom_pos {nF s nt : ℝ} (hnF : 0 < nF) (hs : 0 < s) (hnt : 0 < nt) (k : ℕ) :
    0 < onlineCostSfom nF s nt k := by
  rw [onlineCostSfom_def]
  positivity

/-- Exact `ℕ`-cast bridge for `onlineCostSfom`. -/
theorem onlineCostSfom_natCast (nF s nt k : ℕ) :
    onlineCostSfom (nF : ℝ) (s : ℝ) (nt : ℝ) k =
      ((nF * s ^ k * nt : ℕ) : ℝ) / (k.factorial : ℝ) := by
  rw [onlineCostSfom_def]
  push_cast
  ring

/-- Leading-order online matrix–vector evaluation cost `r * ((r + nI) ^ k / k!) * nt` of the
coupled Operator Inference model over `nt` time-integration steps. -/
noncomputable def onlineCostOpInf (r nI nt : ℝ) (k : ℕ) : ℝ :=
  r * ((r + nI) ^ k / (k.factorial : ℝ)) * nt

/-- Definitional expansion of `onlineCostOpInf`. -/
theorem onlineCostOpInf_def (r nI nt : ℝ) (k : ℕ) :
    onlineCostOpInf r nI nt k = r * ((r + nI) ^ k / (k.factorial : ℝ)) * nt := rfl

/-- When `r = 0`, the online OpInf cost vanishes. -/
@[simp, grind =] theorem onlineCostOpInf_zero_left (nI nt : ℝ) (k : ℕ) :
    onlineCostOpInf 0 nI nt k = 0 := by
  simp [onlineCostOpInf]

/-- When `nt = 0`, the online OpInf cost vanishes. -/
@[simp, grind =] theorem onlineCostOpInf_zero_right (r nI : ℝ) (k : ℕ) :
    onlineCostOpInf r nI 0 k = 0 := by
  simp [onlineCostOpInf]

/-- Constant-order (`k = 0`) specialization of `onlineCostOpInf`. -/
@[simp, grind =] theorem onlineCostOpInf_zero (r nI nt : ℝ) :
    onlineCostOpInf r nI nt 0 = r * nt := by
  simp [onlineCostOpInf]

/-- Linear-order (`k = 1`) specialization of `onlineCostOpInf`. -/
@[simp, grind =] theorem onlineCostOpInf_one (r nI nt : ℝ) :
    onlineCostOpInf r nI nt 1 = r * (r + nI) * nt := by
  simp [onlineCostOpInf]

/-- Quadratic-order (`k = 2`) specialization of `onlineCostOpInf`. -/
@[simp, grind =] theorem onlineCostOpInf_two (r nI nt : ℝ) :
    onlineCostOpInf r nI nt 2 = r * ((r + nI) ^ 2 / 2) * nt := by
  simp [onlineCostOpInf, Nat.factorial]

/-- Nonnegativity of `onlineCostOpInf` for nonnegative `r`, `nI`, and `nt`. -/
theorem onlineCostOpInf_nonneg {r nI nt : ℝ} (hr : 0 ≤ r) (hnI : 0 ≤ nI) (hnt : 0 ≤ nt) (k : ℕ) :
    0 ≤ onlineCostOpInf r nI nt k := by
  rw [onlineCostOpInf_def]
  have hrnI : 0 ≤ r + nI := by linarith
  positivity

/-- Strict positivity of `onlineCostOpInf` when `0 < r`, `0 ≤ nI`, and `0 < nt`. -/
theorem onlineCostOpInf_pos {r nI nt : ℝ} (hr : 0 < r) (hnI : 0 ≤ nI) (hnt : 0 < nt) (k : ℕ) :
    0 < onlineCostOpInf r nI nt k := by
  rw [onlineCostOpInf_def]
  have hrnI : 0 < r + nI := by linarith
  positivity

/-- Exact `ℕ`-cast bridge for `onlineCostOpInf`. -/
theorem onlineCostOpInf_natCast (r nI nt k : ℕ) :
    onlineCostOpInf (r : ℝ) (nI : ℝ) (nt : ℝ) k =
      ((r * (r + nI) ^ k * nt : ℕ) : ℝ) / (k.factorial : ℝ) := by
  rw [onlineCostOpInf_def]
  push_cast
  ring

/-- Combined leading-order online evaluation cost of the coupled OpInf–sFOM method. -/
noncomputable def onlineCostCoupled (nF r nI s nt : ℝ) (k : ℕ) : ℝ :=
  onlineCostSfom nF s nt k + onlineCostOpInf r nI nt k

/-- Definitional expansion of `onlineCostCoupled`. -/
theorem onlineCostCoupled_def (nF r nI s nt : ℝ) (k : ℕ) :
    onlineCostCoupled nF r nI s nt k =
      onlineCostSfom nF s nt k + onlineCostOpInf r nI nt k := rfl

/-- When `nt = 0`, the coupled online cost vanishes. -/
@[simp, grind =] theorem onlineCostCoupled_zero_right (nF r nI s : ℝ) (k : ℕ) :
    onlineCostCoupled nF r nI s 0 k = 0 := by
  simp [onlineCostCoupled]

/-- Constant-order (`k = 0`) specialization of `onlineCostCoupled`. -/
@[simp, grind =] theorem onlineCostCoupled_zero (nF r nI s nt : ℝ) :
    onlineCostCoupled nF r nI s nt 0 = nF * nt + r * nt := by
  simp [onlineCostCoupled]

/-- Linear-order (`k = 1`) specialization of `onlineCostCoupled`. -/
@[simp, grind =] theorem onlineCostCoupled_one (nF r nI s nt : ℝ) :
    onlineCostCoupled nF r nI s nt 1 = nF * s * nt + r * (r + nI) * nt := by
  simp [onlineCostCoupled]

/-- Quadratic-order (`k = 2`) specialization of `onlineCostCoupled`. -/
@[simp, grind =] theorem onlineCostCoupled_two (nF r nI s nt : ℝ) :
    onlineCostCoupled nF r nI s nt 2 =
      nF * (s ^ 2 / 2) * nt + r * ((r + nI) ^ 2 / 2) * nt := by
  simp [onlineCostCoupled]

/-- Nonnegativity of `onlineCostCoupled` when `0 ≤ nF`, `0 ≤ r`, `0 ≤ nI`, `0 ≤ s`, and
`0 ≤ nt`. -/
theorem onlineCostCoupled_nonneg {nF r nI s nt : ℝ} (hnF : 0 ≤ nF) (hr : 0 ≤ r) (hnI : 0 ≤ nI)
    (hs : 0 ≤ s) (hnt : 0 ≤ nt) (k : ℕ) :
    0 ≤ onlineCostCoupled nF r nI s nt k :=
  add_nonneg (onlineCostSfom_nonneg hnF hs hnt k) (onlineCostOpInf_nonneg hr hnI hnt k)

/-- Strict positivity of `onlineCostCoupled` when `0 < nF`, `0 ≤ r`, `0 ≤ nI`, `0 < s`, and
`0 < nt`. -/
theorem onlineCostCoupled_pos_of_sfom {nF r nI s nt : ℝ} (hnF : 0 < nF) (hr : 0 ≤ r)
    (hnI : 0 ≤ nI) (hs : 0 < s) (hnt : 0 < nt) (k : ℕ) :
    0 < onlineCostCoupled nF r nI s nt k :=
  add_pos_of_pos_of_nonneg (onlineCostSfom_pos hnF hs hnt k)
    (onlineCostOpInf_nonneg hr hnI hnt.le k)

/-- Exact `ℕ`-cast bridge for `onlineCostCoupled`. -/
theorem onlineCostCoupled_natCast (nF r nI s nt k : ℕ) :
    onlineCostCoupled (nF : ℝ) (r : ℝ) (nI : ℝ) (s : ℝ) (nt : ℝ) k =
      (((nF * s ^ k + r * (r + nI) ^ k) * nt : ℕ) : ℝ) / (k.factorial : ℝ) := by
  rw [onlineCostCoupled_def, onlineCostSfom_natCast, onlineCostOpInf_natCast]
  push_cast
  ring

/-- Leading-order online matrix–vector evaluation cost `n * (s ^ k / k!) * nt` of a sparse
full-order model across all `n` degrees of freedom over `nt` time steps. -/
noncomputable def onlineCostFom (n s nt : ℝ) (k : ℕ) : ℝ :=
  n * (s ^ k / (k.factorial : ℝ)) * nt

/-- Definitional expansion of `onlineCostFom`. -/
theorem onlineCostFom_def (n s nt : ℝ) (k : ℕ) :
    onlineCostFom n s nt k = n * (s ^ k / (k.factorial : ℝ)) * nt := rfl

/-- When `n = 0`, the full-order online cost vanishes. -/
@[simp, grind =] theorem onlineCostFom_zero_left (s nt : ℝ) (k : ℕ) :
    onlineCostFom 0 s nt k = 0 := by
  simp [onlineCostFom]

/-- When `nt = 0`, the full-order online cost vanishes. -/
@[simp, grind =] theorem onlineCostFom_zero_right (n s : ℝ) (k : ℕ) :
    onlineCostFom n s 0 k = 0 := by
  simp [onlineCostFom]

/-- Constant-order (`k = 0`) specialization of `onlineCostFom`. -/
@[simp, grind =] theorem onlineCostFom_zero (n s nt : ℝ) :
    onlineCostFom n s nt 0 = n * nt := by
  simp [onlineCostFom]

/-- Linear-order (`k = 1`) specialization of `onlineCostFom`. -/
@[simp, grind =] theorem onlineCostFom_one (n s nt : ℝ) :
    onlineCostFom n s nt 1 = n * s * nt := by
  simp [onlineCostFom]

/-- Quadratic-order (`k = 2`) specialization of `onlineCostFom`. -/
@[simp, grind =] theorem onlineCostFom_two (n s nt : ℝ) :
    onlineCostFom n s nt 2 = n * (s ^ 2 / 2) * nt := by
  simp [onlineCostFom, Nat.factorial]

/-- Nonnegativity of `onlineCostFom` for nonnegative `n`, `s`, and `nt`. -/
theorem onlineCostFom_nonneg {n s nt : ℝ} (hn : 0 ≤ n) (hs : 0 ≤ s) (hnt : 0 ≤ nt) (k : ℕ) :
    0 ≤ onlineCostFom n s nt k :=
  onlineCostSfom_nonneg hn hs hnt k

/-- Strict positivity of `onlineCostFom` for positive `n`, `s`, and `nt`. -/
theorem onlineCostFom_pos {n s nt : ℝ} (hn : 0 < n) (hs : 0 < s) (hnt : 0 < nt) (k : ℕ) :
    0 < onlineCostFom n s nt k :=
  onlineCostSfom_pos hn hs hnt k

/-- Exact `ℕ`-cast bridge for `onlineCostFom`. -/
theorem onlineCostFom_natCast (n s nt k : ℕ) :
    onlineCostFom (n : ℝ) (s : ℝ) (nt : ℝ) k =
      ((n * s ^ k * nt : ℕ) : ℝ) / (k.factorial : ℝ) :=
  onlineCostSfom_natCast n s nt k

/-- Exact online cost ratio between coupled OpInf–sFOM and the full-order baseline for `0 < n`,
`0 < s`, and `0 < nt`. -/
theorem onlineCostCoupled_div_onlineCostFom (nF r nI s n nt : ℝ) (k : ℕ)
    (hn : 0 < n) (hs : 0 < s) (hnt : 0 < nt) :
    onlineCostCoupled nF r nI s nt k / onlineCostFom n s nt k =
      (r / n) * ((r + nI) / s) ^ k + nF / n := by
  have hn0 : n ≠ 0 := hn.ne'
  have hs0 : s ≠ 0 := hs.ne'
  have hnt0 : nt ≠ 0 := hnt.ne'
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [onlineCostCoupled_def, onlineCostSfom_def, onlineCostOpInf_def, onlineCostFom_def, div_pow]
  field_simp
  ring

/-- Necessary and sufficient criterion for coupled OpInf–sFOM to achieve strictly lower online
cost than the full-order baseline when `0 < s` and `0 < nt`. -/
theorem onlineCostCoupled_lt_onlineCostFom_iff (nF r nI s n nt : ℝ) (k : ℕ)
    (hs : 0 < s) (hnt : 0 < nt) :
    onlineCostCoupled nF r nI s nt k < onlineCostFom n s nt k ↔
      nF + r * ((r + nI) / s) ^ k < n := by
  have hs0 : s ≠ 0 := hs.ne'
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hunit : 0 < (s ^ k / (k.factorial : ℝ)) * nt := by positivity
  have hlhs : onlineCostCoupled nF r nI s nt k =
      (nF + r * ((r + nI) / s) ^ k) * ((s ^ k / (k.factorial : ℝ)) * nt) := by
    rw [onlineCostCoupled_def, onlineCostSfom_def, onlineCostOpInf_def, div_pow]
    field_simp
  have hrhs : onlineCostFom n s nt k = n * ((s ^ k / (k.factorial : ℝ)) * nt) := by
    rw [onlineCostFom_def, mul_assoc]
  rw [hlhs, hrhs, mul_lt_mul_iff_left₀ hunit]

/-- Monotonicity of the online cost ratio in the sFOM subdomain size `nF`. -/
theorem onlineCostCoupled_div_onlineCostFom_mono_nF {nF₁ nF₂ n s nt : ℝ} (hnF : nF₁ ≤ nF₂)
    (r nI : ℝ) (hn : 0 < n) (hs : 0 < s) (hnt : 0 < nt) (k : ℕ) :
    onlineCostCoupled nF₁ r nI s nt k / onlineCostFom n s nt k ≤
      onlineCostCoupled nF₂ r nI s nt k / onlineCostFom n s nt k := by
  rw [onlineCostCoupled_div_onlineCostFom nF₁ r nI s n nt k hn hs hnt,
    onlineCostCoupled_div_onlineCostFom nF₂ r nI s n nt k hn hs hnt]
  exact add_le_add_right (div_le_div_of_nonneg_right hnF hn.le) _

/-- Strict monotonicity of the online cost ratio in the sFOM subdomain size `nF`. -/
theorem onlineCostCoupled_div_onlineCostFom_strictMono_nF {nF₁ nF₂ n s nt : ℝ} (hnF : nF₁ < nF₂)
    (r nI : ℝ) (hn : 0 < n) (hs : 0 < s) (hnt : 0 < nt) (k : ℕ) :
    onlineCostCoupled nF₁ r nI s nt k / onlineCostFom n s nt k <
      onlineCostCoupled nF₂ r nI s nt k / onlineCostFom n s nt k := by
  rw [onlineCostCoupled_div_onlineCostFom nF₁ r nI s n nt k hn hs hnt,
    onlineCostCoupled_div_onlineCostFom nF₂ r nI s n nt k hn hs hnt]
  exact add_lt_add_right (div_lt_div_of_pos_right hnF hn) _

/-- Monotonicity of the online cost ratio in the reduced dimension `r` for `0 ≤ r₁` and
`0 ≤ nI`. -/
theorem onlineCostCoupled_div_onlineCostFom_mono_r (nF : ℝ) {r₁ r₂ nI n s nt : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (hnI : 0 ≤ nI) (hn : 0 < n) (hs : 0 < s) (hnt : 0 < nt)
    (k : ℕ) :
    onlineCostCoupled nF r₁ nI s nt k / onlineCostFom n s nt k ≤
      onlineCostCoupled nF r₂ nI s nt k / onlineCostFom n s nt k := by
  rw [onlineCostCoupled_div_onlineCostFom nF r₁ nI s n nt k hn hs hnt,
    onlineCostCoupled_div_onlineCostFom nF r₂ nI s n nt k hn hs hnt]
  have hbase : 0 ≤ (r₁ + nI) / s := div_nonneg (by linarith) hs.le
  have hpow : ((r₁ + nI) / s) ^ k ≤ ((r₂ + nI) / s) ^ k :=
    pow_le_pow_left₀ hbase (div_le_div_of_nonneg_right (by linarith) hs.le) k
  have hmul : (r₁ / n) * ((r₁ + nI) / s) ^ k ≤ (r₂ / n) * ((r₂ + nI) / s) ^ k :=
    mul_le_mul (div_le_div_of_nonneg_right hr hn.le) hpow (pow_nonneg hbase k)
      (div_nonneg (by linarith) hn.le)
  exact add_le_add_left hmul _

/-- Strict monotonicity of the online cost ratio in the reduced dimension `r` for `0 ≤ r₁ < r₂`
and `0 ≤ nI`. -/
theorem onlineCostCoupled_div_onlineCostFom_strictMono_r (nF : ℝ) {r₁ r₂ nI n s nt : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) (hnI : 0 ≤ nI) (hn : 0 < n) (hs : 0 < s) (hnt : 0 < nt)
    (k : ℕ) :
    onlineCostCoupled nF r₁ nI s nt k / onlineCostFom n s nt k <
      onlineCostCoupled nF r₂ nI s nt k / onlineCostFom n s nt k := by
  rw [onlineCostCoupled_div_onlineCostFom nF r₁ nI s n nt k hn hs hnt,
    onlineCostCoupled_div_onlineCostFom nF r₂ nI s n nt k hn hs hnt]
  have hbase₁ : 0 ≤ (r₁ + nI) / s := div_nonneg (by linarith) hs.le
  have hbase₂ : 0 < (r₂ + nI) / s := div_pos (by linarith) hs
  have hpow : ((r₁ + nI) / s) ^ k ≤ ((r₂ + nI) / s) ^ k :=
    pow_le_pow_left₀ hbase₁ (div_le_div_of_nonneg_right (by linarith) hs.le) k
  have hpow_pos : 0 < ((r₂ + nI) / s) ^ k := pow_pos hbase₂ k
  have hmul : (r₁ / n) * ((r₁ + nI) / s) ^ k < (r₂ / n) * ((r₂ + nI) / s) ^ k :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow (div_nonneg hr₁ hn.le))
      (mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hr hn) hpow_pos)
  exact add_lt_add_left hmul _

/-- Monotonicity of the online cost ratio in the interface DOF count `nI` for `0 ≤ r` and
`0 ≤ nI₁`. -/
theorem onlineCostCoupled_div_onlineCostFom_mono_nI (nF : ℝ) {r nI₁ nI₂ n s nt : ℝ}
    (hr : 0 ≤ r) (hnI₁ : 0 ≤ nI₁) (hnI : nI₁ ≤ nI₂) (hn : 0 < n) (hs : 0 < s) (hnt : 0 < nt)
    (k : ℕ) :
    onlineCostCoupled nF r nI₁ s nt k / onlineCostFom n s nt k ≤
      onlineCostCoupled nF r nI₂ s nt k / onlineCostFom n s nt k := by
  rw [onlineCostCoupled_div_onlineCostFom nF r nI₁ s n nt k hn hs hnt,
    onlineCostCoupled_div_onlineCostFom nF r nI₂ s n nt k hn hs hnt]
  have hbase : 0 ≤ (r + nI₁) / s := div_nonneg (by linarith) hs.le
  have hpow : ((r + nI₁) / s) ^ k ≤ ((r + nI₂) / s) ^ k :=
    pow_le_pow_left₀ hbase (div_le_div_of_nonneg_right (by linarith) hs.le) k
  exact add_le_add_left (mul_le_mul_of_nonneg_left hpow (div_nonneg hr hn.le)) _

/-- Strict monotonicity of the online cost ratio in `nI` for `0 < r`, `0 ≤ nI₁`, and `1 ≤ k`. -/
theorem onlineCostCoupled_div_onlineCostFom_strictMono_nI (nF : ℝ) {r nI₁ nI₂ n s nt : ℝ}
    (hr : 0 < r) (hnI₁ : 0 ≤ nI₁) (hnI : nI₁ < nI₂) (hn : 0 < n) (hs : 0 < s) (hnt : 0 < nt)
    {k : ℕ} (hk : 1 ≤ k) :
    onlineCostCoupled nF r nI₁ s nt k / onlineCostFom n s nt k <
      onlineCostCoupled nF r nI₂ s nt k / onlineCostFom n s nt k := by
  rw [onlineCostCoupled_div_onlineCostFom nF r nI₁ s n nt k hn hs hnt,
    onlineCostCoupled_div_onlineCostFom nF r nI₂ s n nt k hn hs hnt]
  have hbase : 0 ≤ (r + nI₁) / s := div_nonneg (by linarith) hs.le
  have hpow : ((r + nI₁) / s) ^ k < ((r + nI₂) / s) ^ k :=
    pow_lt_pow_left₀ (div_lt_div_of_pos_right (by linarith) hs) hbase (by omega)
  exact add_lt_add_left (mul_lt_mul_of_pos_left hpow (div_pos hr hn)) _

/-- As the sFOM subdomain dimension approaches the full dimension (`nF → n`) and the ROM dimension
shrinks (`r → 0`), the online cost ratio converges to `1`. -/
theorem tendsto_onlineCostCoupled_div_onlineCostFom_one {α : Type*} {l : Filter α}
    {nF r : α → ℝ} (nI : ℝ) {s n nt : ℝ} (k : ℕ) (hn : 0 < n) (hs : 0 < s) (hnt : 0 < nt)
    (hnF : Tendsto nF l (𝓝 n)) (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i ↦ onlineCostCoupled (nF i) (r i) nI s nt k / onlineCostFom n s nt k)
      l (𝓝 1) := by
  have hpow : Tendsto (fun i ↦ ((r i + nI) / s) ^ k) l (𝓝 (((0 + nI) / s) ^ k)) :=
    (((hr.add tendsto_const_nhds).div_const s).pow k)
  have hrom : Tendsto (fun i ↦ (r i / n) * ((r i + nI) / s) ^ k) l
      (𝓝 ((0 / n) * ((0 + nI) / s) ^ k)) :=
    (hr.div_const n).mul hpow
  have hsfom : Tendsto (fun i ↦ nF i / n) l (𝓝 (n / n)) := hnF.div_const n
  have hsum := hrom.add hsfom
  rw [zero_div, zero_mul, zero_add, div_self hn.ne'] at hsum
  exact hsum.congr fun i ↦
    (onlineCostCoupled_div_onlineCostFom (nF i) (r i) nI s n nt k hn hs hnt).symm

/-- As `nF → n` and `r → 0`, the online speedup `onlineCostFom / onlineCostCoupled` converges to
`1`. -/
theorem tendsto_onlineCostFom_div_onlineCostCoupled_one {α : Type*} {l : Filter α}
    {nF r : α → ℝ} (nI : ℝ) {s n nt : ℝ} (k : ℕ) (hn : 0 < n) (hs : 0 < s) (hnt : 0 < nt)
    (hnF : Tendsto nF l (𝓝 n)) (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i ↦ onlineCostFom n s nt k / onlineCostCoupled (nF i) (r i) nI s nt k)
      l (𝓝 1) := by
  have hinv :=
    (tendsto_onlineCostCoupled_div_onlineCostFom_one nI k hn hs hnt hnF hr).inv₀ one_ne_zero
  rw [inv_one] at hinv
  exact hinv.congr fun i ↦ inv_div _ _

/-! ### Quantitative verification of numerical benchmark regimes -/

/-- Exact online cost ratio `41 / 50` for the quadratic 1D Burgers benchmark parameters
(`n = 500`, `nF = 250`, `r = 10`, `nI = 2`, `s = 3`, `k = 2`) for any `0 < nt`. -/
theorem burgers_onlineCostRatio_eq {nt : ℝ} (hnt : 0 < nt) :
    onlineCostCoupled 250 10 2 3 nt 2 / onlineCostFom 500 3 nt 2 = 41 / 50 := by
  rw [onlineCostCoupled_div_onlineCostFom 250 10 2 3 500 nt 2 (by norm_num) (by norm_num) hnt]
  norm_num

/-- Exact online speedup factor `50 / 41` for the quadratic 1D Burgers benchmark parameters
(`n = 500`, `nF = 250`, `r = 10`, `nI = 2`, `s = 3`, `k = 2`) for any `0 < nt`. -/
theorem burgers_onlineSpeedup_eq {nt : ℝ} (hnt : 0 < nt) :
    onlineCostFom 500 3 nt 2 / onlineCostCoupled 250 10 2 3 nt 2 = 50 / 41 := by
  rw [← inv_div, burgers_onlineCostRatio_eq hnt]
  norm_num

/-- Tight decimal bounds `1.219 < 50 / 41 < 1.22` for the 1D Burgers online speedup factor. -/
theorem burgers_onlineSpeedup_bounds {nt : ℝ} (hnt : 0 < nt) :
    (1.219 : ℝ) < onlineCostFom 500 3 nt 2 / onlineCostCoupled 250 10 2 3 nt 2 ∧
      onlineCostFom 500 3 nt 2 / onlineCostCoupled 250 10 2 3 nt 2 < (1.22 : ℝ) := by
  rw [burgers_onlineSpeedup_eq hnt]
  constructor <;> norm_num

/-- For the 2D Pine Island Glacier mesh dimensions (`n = 12494`, `nF = 4585`, `r = 10`), whenever
`0 ≤ nI` and `((10 + nI) / s) ^ k ≤ 22`, the theoretical online speedup lies strictly above `2.6`
and at most `12494 / 4585`. -/
theorem pineIslandGlacier_onlineSpeedup_gt_of_interface_le {nI s nt : ℝ} (k : ℕ)
    (hnI : 0 ≤ nI) (hs : 0 < s) (hnt : 0 < nt) (hrho : ((10 + nI) / s) ^ k ≤ 22) :
    (2.6 : ℝ) < onlineCostFom 12494 s nt k / onlineCostCoupled 4585 10 nI s nt k ∧
      onlineCostFom 12494 s nt k / onlineCostCoupled 4585 10 nI s nt k ≤ 12494 / 4585 := by
  have hrho_nn : 0 ≤ ((10 + nI) / s) ^ k := pow_nonneg (div_nonneg (by linarith) hs.le) k
  have hrat := onlineCostCoupled_div_onlineCostFom 4585 10 nI s 12494 nt k
    (by norm_num) hs hnt
  have hpos : 0 < onlineCostCoupled 4585 10 nI s nt k / onlineCostFom 12494 s nt k := by
    rw [hrat]
    linarith
  rw [← one_div_div]
  constructor
  · rw [lt_div_iff₀ hpos, hrat]
    linarith
  · rw [div_le_iff₀ hpos, hrat]
    linarith

/-- Simultaneous tight bounds around `2.67` (online speedup) and `2.27` (offline speedup over
global sFOM) for the 2D Pine Island Glacier dimensions (`n = 12494`, `nF = 4585`, `r = 10`)
whenever the interface-to-stencil ratio satisfies `9.5 ≤ ((10 + nI) / s) ^ k ≤ 9.6`. -/
theorem pineIslandGlacier_speedup_tight_bounds {nI s nt nT : ℝ} (k : ℕ)
    (hs : 0 < s) (hnt : 0 < nt) (hnT : 0 < nT)
    (hlo : (9.5 : ℝ) ≤ ((10 + nI) / s) ^ k) (hhi : ((10 + nI) / s) ^ k ≤ (9.6 : ℝ)) :
    (2.668 : ℝ) < onlineCostFom 12494 s nt k / onlineCostCoupled 4585 10 nI s nt k ∧
      onlineCostFom 12494 s nt k / onlineCostCoupled 4585 10 nI s nt k < (2.671 : ℝ) ∧
      (2.268 : ℝ) < offlineCostGlobalSfom 12494 s nT k / offlineCostCoupled 4585 10 nI s nT k ∧
      offlineCostGlobalSfom 12494 s nT k / offlineCostCoupled 4585 10 nI s nT k < (2.277 : ℝ) := by
  set ρ : ℝ := ((10 + nI) / s) ^ k
  have hsq_lo : (90.25 : ℝ) ≤ ρ ^ 2 := by nlinarith
  have hsq_hi : ρ ^ 2 ≤ (92.16 : ℝ) := by nlinarith
  have hrho2 : ((10 + nI) / s) ^ (2 * k) = ρ ^ 2 := by
    rw [mul_comm 2 k, pow_mul]
  have hon := onlineCostCoupled_div_onlineCostFom 4585 10 nI s 12494 nt k
    (by norm_num) hs hnt
  have hoff := offlineCostCoupled_div_offlineCostGlobalSfom_eq 4585 10 nI s 12494 nT k
    (by norm_num) hs hnT
  rw [hrho2] at hoff
  have hon_pos : 0 < onlineCostCoupled 4585 10 nI s nt k / onlineCostFom 12494 s nt k := by
    rw [hon]; linarith
  have hoff_pos :
      0 < offlineCostCoupled 4585 10 nI s nT k / offlineCostGlobalSfom 12494 s nT k := by
    rw [hoff]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← one_div_div, lt_div_iff₀ hon_pos, hon]
    linarith
  · rw [← one_div_div, div_lt_iff₀ hon_pos, hon]
    linarith
  · rw [← one_div_div, lt_div_iff₀ hoff_pos, hoff]
    linarith
  · rw [← one_div_div, div_lt_iff₀ hoff_pos, hoff]
    linarith

/-- Concrete evaluation on the 2D `3 × 3` stencil (`s = 9`, `nI = 76`, `k = 1`) for the Pine
Island Glacier dimensions (`n = 12494`, `nF = 4585`, `r = 10`), yielding online speedup in
`(2.669, 2.67)` and offline global-sFOM speedup in `(2.272, 2.273)`. -/
theorem pineIslandGlacier_stencilNine_speedup_bounds {nt nT : ℝ} (hnt : 0 < nt) (hnT : 0 < nT) :
    (2.669 : ℝ) < onlineCostFom 12494 9 nt 1 / onlineCostCoupled 4585 10 76 9 nt 1 ∧
      onlineCostFom 12494 9 nt 1 / onlineCostCoupled 4585 10 76 9 nt 1 < (2.67 : ℝ) ∧
      (2.272 : ℝ) < offlineCostGlobalSfom 12494 9 nT 1 / offlineCostCoupled 4585 10 76 9 nT 1 ∧
      offlineCostGlobalSfom 12494 9 nT 1 / offlineCostCoupled 4585 10 76 9 nT 1 < (2.273 : ℝ) := by
  have hon : onlineCostFom 12494 9 nt 1 / onlineCostCoupled 4585 10 76 9 nt 1 = 112446 / 42125 := by
    rw [← inv_div,
      onlineCostCoupled_div_onlineCostFom 4585 10 76 9 12494 nt 1 (by norm_num) (by norm_num) hnt]
    norm_num
  have hoff : offlineCostGlobalSfom 12494 9 nT 1 / offlineCostCoupled 4585 10 76 9 nT 1 =
      1012014 / 445345 := by
    rw [← inv_div,
      offlineCostCoupled_div_offlineCostGlobalSfom_eq 4585 10 76 9 12494 nT 1
        (by norm_num) (by norm_num) hnT]
    norm_num
  rw [hon, hoff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Factorization of `offlineCostSfom` as `onlineCostSfom` multiplied by the per-DOF unknown
scaling `s ^ k / k!` when the snapshot count matches the step count. -/
theorem offlineCostSfom_eq_onlineCostSfom_mul (nF s nT : ℝ) (k : ℕ) :
    offlineCostSfom nF s nT k = onlineCostSfom nF s nT k * (s ^ k / (k.factorial : ℝ)) := by
  rw [offlineCostSfom_def, onlineCostSfom_def]
  ring

/-- Factorization of `offlineCostOpInf` as `onlineCostOpInf` multiplied by the coupled ROM
unknown scaling `(r + nI) ^ k / k!` when the snapshot count matches the step count. -/
theorem offlineCostOpInf_eq_onlineCostOpInf_mul (r nI nT : ℝ) (k : ℕ) :
    offlineCostOpInf r nI nT k =
      onlineCostOpInf r nI nT k * ((r + nI) ^ k / (k.factorial : ℝ)) := by
  rw [offlineCostOpInf_def, onlineCostOpInf_def]
  ring

/-- Concrete evaluation of the coupled-to-global-OpInf offline cost ratio (`rg = 32`, `s = 9`,
`nI = 76`, `k = 1`) for the Pine Island Glacier dimensions (`nF = 4585`, `r = 10`), showing a
ratio in `(13, 14)`. -/
theorem pineIslandGlacier_stencilNine_globalOpInf_ratio_bounds {nT : ℝ} (hnT : 0 < nT) :
    offlineCostCoupled 4585 10 76 9 nT 1 / offlineCostGlobalOpInf 32 nT 1 = 445345 / 32768 ∧
      (13 : ℝ) < offlineCostCoupled 4585 10 76 9 nT 1 / offlineCostGlobalOpInf 32 nT 1 ∧
      offlineCostCoupled 4585 10 76 9 nT 1 / offlineCostGlobalOpInf 32 nT 1 < (14 : ℝ) := by
  have hrat : offlineCostCoupled 4585 10 76 9 nT 1 / offlineCostGlobalOpInf 32 nT 1 =
      445345 / 32768 := by
    rw [offlineCostCoupled_div_offlineCostGlobalOpInf_eq_div 4585 10 76 9 32 nT 1
      (by norm_num) (by norm_num) hnT]
    norm_num
  rw [hrat]
  refine ⟨rfl, by norm_num, by norm_num⟩

end Papers.arxiv_2501_04400
