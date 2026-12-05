module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qipan Wang, Tianxiang Zhu, Tianyu Jia,
   Yibo Lin, Runsheng Wang, and Ru Huang,
   "ATMPlace: Analytical Thermo-Mechanical-Aware Placement Framework for 2.5D-IC",
   arXiv:2511.17319 (v1), https://arxiv.org/abs/2511.17319v1.
   Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.NhdsWithin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth Orientation Projection, Wirelength, and Density (`arXiv:2511.17319`)

Self-contained Lean 4 formalization of the smooth chiplet orientation projection, bell-shaped
orientation kernel `R_z`, softmax orientation probability `B_z`, and projected wirelength (`WL'`)
and bin density (`D_b'`) from Section III-D-1 of Wang–Zhu–Jia–Lin–Wang–Huang (*ATMPlace*,
`Doc/algo.tex`, lines 175–203).

## Main declarations

* **Discrete orientation angles and angular deviation (`algo.tex` line 186)**:
  `ChipletPlacement.orientDeg`, `ChipletPlacement.angularDev`,
  `ChipletPlacement.angularDev_nonneg`, `ChipletPlacement.angularDev_self`,
  `ChipletPlacement.angularDev_symm`, `ChipletPlacement.angularDev_eq_of_abs_le_180`,
  `ChipletPlacement.angularDev_eq_of_abs_mem_Icc_180_360`,
  `ChipletPlacement.angularDev_orientDeg_self`, `ChipletPlacement.angularDev_orientDeg_ne`.
* **Bell-shaped orientation kernel `R_z` (`algo.tex` lines 187–196)**:
  `ChipletPlacement.bellKernel`, `ChipletPlacement.literalBellKernel`,
  `ChipletPlacement.orientKernel`, `ChipletPlacement.literalOrientKernel`,
  `ChipletPlacement.bellKernel_zero`, `ChipletPlacement.bellKernel_midpoint`,
  `ChipletPlacement.bellKernel_inv`, `ChipletPlacement.bellKernel_nonneg`,
  `ChipletPlacement.bellKernel_le_one`, `ChipletPlacement.hasDerivAt_bellKernel_abs`,
  `ChipletPlacement.bellKernel_four_partition_of_unity`,
  `ChipletPlacement.orientKernel_orientDeg_self`, `ChipletPlacement.orientKernel_orientDeg_ne`,
  `ChipletPlacement.differentiable_orientKernel`,
  `ChipletPlacement.literalBellKernel_zero`,
  `ChipletPlacement.tendsto_literalBellKernel_nhdsGT_zero`,
  `ChipletPlacement.literalOrientKernel_orientDeg_eq_zero`.
* **Softmax orientation probability `B_z` (`algo.tex` lines 178–181)**:
  `ChipletPlacement.orientProb`, `ChipletPlacement.literalOrientProb`,
  `ChipletPlacement.orientProb_pos`, `ChipletPlacement.sum_orientProb_eq_one`,
  `ChipletPlacement.orientProb_lt_one`, `ChipletPlacement.differentiable_orientProb`,
  `ChipletPlacement.orientProb_orientDeg_self`, `ChipletPlacement.orientProb_orientDeg_ne`,
  `ChipletPlacement.orientProb_orientDeg_lt_self`,
  `ChipletPlacement.tendsto_orientProb_self_nhdsGT_zero`,
  `ChipletPlacement.tendsto_orientProb_ne_nhdsGT_zero`, `ChipletPlacement.tendsto_orientProb_atTop`,
  `ChipletPlacement.literalOrientProb_orientDeg_eq_quarter`.
* **Projected wirelength and bin density (`algo.tex` lines 199–202)**:
  `ChipletPlacement.projectedNetWL`, `ChipletPlacement.projectedBinDensity`,
  `ChipletPlacement.projectedNetWL_nonneg`, `ChipletPlacement.projectedNetWL_le_max`,
  `ChipletPlacement.min_le_projectedNetWL`,
  `ChipletPlacement.tendsto_projectedNetWL_nhdsGT_zero`,
  `ChipletPlacement.tendsto_projectedBinDensity_nhdsGT_zero`.

## Source correspondence

* `Doc/algo.tex` line 186: `orientDeg` and `angularDev`.
* `Doc/algo.tex` lines 187–196: repaired `bellKernel` /
  `orientKernel` and literal `literalBellKernel` / `literalOrientKernel`.
* `Doc/algo.tex` lines 178–181: `orientProb` and
  `literalOrientProb`.
* `Doc/algo.tex` lines 199–202: `projectedNetWL` and
  `projectedBinDensity`.

## Formalization Notes

* `Doc/algo.tex` line 190 prints a strict lower bound
  `0 < Δθ_i^k ≤ 1 / (2 |Θ|)` in the first branch of `R_z`, leaving `Δθ_i^k = 0` to fall into
  the `otherwise` branch `0`. Consequently, the literal piecewise formula `literalBellKernel` has
  a jump discontinuity from `0` (`literalBellKernel_zero`) to right-hand limit `1`
  (`tendsto_literalBellKernel_nhdsGT_zero`) at `d = 0`, vanishes at every legal discrete
  orientation (`literalOrientKernel_orientDeg_eq_zero`), and collapses the literal softmax
  projection `literalOrientProb` to the constant `1 / 4` at every legal orientation regardless of
  the sharpness parameter `η` (`literalOrientProb_orientDeg_eq_quarter`). Replacing the lower
  bound with `0 ≤ d` (`bellKernel`) restores `C^1` smoothness everywhere and sharp convergence to
  the exact discrete orientation as `η → 0⁺`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace ChipletPlacement

/-! ### 1. Discrete Angles and Angular Deviation -/

section AngularDeviation

/-- Legal rotation angles in degrees (`0`, `90`, `180`, `270`) indexed by `Fin 4`. -/
def orientDeg (k : Fin 4) : ℝ :=
  90 * (k : ℝ)

/-- Definitional equality for `ChipletPlacement.orientDeg`. -/
theorem orientDeg_def (k : Fin 4) : orientDeg k = 90 * (k : ℝ) := rfl

/-- Evaluation of `orientDeg` at `0 : Fin 4`. -/
@[simp]
theorem orientDeg_zero : orientDeg 0 = 0 := by
  simp [orientDeg_def]

/-- Evaluation of `orientDeg` at `1 : Fin 4`. -/
@[simp]
theorem orientDeg_one : orientDeg 1 = 90 := by
  norm_num [orientDeg_def]

/-- Evaluation of `orientDeg` at `2 : Fin 4`. -/
@[simp]
theorem orientDeg_two : orientDeg 2 = 180 := by
  norm_num [orientDeg_def]

/-- Evaluation of `orientDeg` at `3 : Fin 4`. -/
@[simp]
theorem orientDeg_three : orientDeg 3 = 270 := by
  norm_num [orientDeg_def]

/-- Normalized angular deviation `|1 / 2 - |1 / 2 - |θ - θk| / 360||` measuring the 360°-periodic
distance between angles `θ` and `θk` in `[0, 1 / 2]`. -/
def angularDev (θk θ : ℝ) : ℝ :=
  abs (1 / 2 - abs (1 / 2 - |θ - θk| / 360))

/-- Definitional equality for `ChipletPlacement.angularDev`. -/
theorem angularDev_def (θk θ : ℝ) :
    angularDev θk θ = abs (1 / 2 - abs (1 / 2 - |θ - θk| / 360)) := rfl

/-- Angular deviation is always nonnegative. -/
theorem angularDev_nonneg (θk θ : ℝ) : 0 ≤ angularDev θk θ :=
  abs_nonneg _

/-- Angular deviation vanishes when `θ = θk`. -/
@[simp]
theorem angularDev_self (θ : ℝ) : angularDev θ θ = 0 := by
  rw [angularDev_def]
  norm_num

/-- Angular deviation is symmetric in its two arguments. -/
theorem angularDev_symm (θk θ : ℝ) : angularDev θk θ = angularDev θ θk := by
  rw [angularDev_def, angularDev_def, abs_sub_comm θ θk]

/-- When `|θ - θk| ≤ 180`, `angularDev θk θ` simplifies to `|θ - θk| / 360`. -/
theorem angularDev_eq_of_abs_le_180 {θk θ : ℝ} (h : |θ - θk| ≤ 180) :
    angularDev θk θ = |θ - θk| / 360 := by
  rw [angularDev_def]
  have h1 : 0 ≤ 1 / 2 - |θ - θk| / 360 := by linarith
  rw [abs_of_nonneg h1]
  have h2 : 1 / 2 - (1 / 2 - |θ - θk| / 360) = |θ - θk| / 360 := by ring
  rw [h2, abs_of_nonneg (div_nonneg (abs_nonneg _) (by norm_num))]

/-- When `180 ≤ |θ - θk| ≤ 360`, `angularDev θk θ` simplifies to `1 - |θ - θk| / 360`. -/
theorem angularDev_eq_of_abs_mem_Icc_180_360 {θk θ : ℝ}
    (h : |θ - θk| ∈ Set.Icc (180 : ℝ) 360) :
    angularDev θk θ = 1 - |θ - θk| / 360 := by
  rw [angularDev_def]
  have h1 : 1 / 2 - |θ - θk| / 360 ≤ 0 := by linarith [h.1]
  rw [abs_of_nonpos h1]
  have h2 : 1 / 2 - -(1 / 2 - |θ - θk| / 360) = 1 - |θ - θk| / 360 := by ring
  rw [h2, abs_of_nonneg (by linarith [h.2])]

/-- Angular deviation between identical legal orientations is `0`. -/
theorem angularDev_orientDeg_self (k : Fin 4) :
    angularDev (orientDeg k) (orientDeg k) = 0 :=
  angularDev_self _

/-- Angular deviation between two distinct legal orientations in `Fin 4` equals `1 / 4` or
`1 / 2`, and is in particular at least `1 / 4`. -/
theorem angularDev_orientDeg_ne {j k : Fin 4} (hjk : j ≠ k) :
    (angularDev (orientDeg j) (orientDeg k) = 1 / 4 ∨
      angularDev (orientDeg j) (orientDeg k) = 1 / 2) ∧
      1 / 4 ≤ angularDev (orientDeg j) (orientDeg k) := by
  have hdisj : angularDev (orientDeg j) (orientDeg k) = 1 / 4 ∨
      angularDev (orientDeg j) (orientDeg k) = 1 / 2 := by
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · left; rw [angularDev_def, orientDeg_def, orientDeg_def]; norm_num
    · right; rw [angularDev_def, orientDeg_def, orientDeg_def]; norm_num
    · left; rw [angularDev_def, orientDeg_def, orientDeg_def]; norm_num
    · left; rw [angularDev_def, orientDeg_def, orientDeg_def]; norm_num
    · exact absurd rfl hjk
    · left; rw [angularDev_def, orientDeg_def, orientDeg_def]; norm_num
    · right; rw [angularDev_def, orientDeg_def, orientDeg_def]; norm_num
    · right; rw [angularDev_def, orientDeg_def, orientDeg_def]; norm_num
    · left; rw [angularDev_def, orientDeg_def, orientDeg_def]; norm_num
    · exact absurd rfl hjk
    · left; rw [angularDev_def, orientDeg_def, orientDeg_def]; norm_num
    · left; rw [angularDev_def, orientDeg_def, orientDeg_def]; norm_num
    · right; rw [angularDev_def, orientDeg_def, orientDeg_def]; norm_num
    · left; rw [angularDev_def, orientDeg_def, orientDeg_def]; norm_num
    · exact absurd rfl hjk
  refine ⟨hdisj, ?_⟩
  rcases hdisj with h | h <;> linarith

end AngularDeviation

/-! ### 2. Bell-Shaped Kernel `R_z`: Repaired vs. Literal -/

section BellKernel

/-- Repaired smooth bell-shaped kernel `R_z` with closed lower endpoint `0 ≤ d` on the inner
quadratic cap. -/
def bellKernel (n : ℕ) (d : ℝ) : ℝ :=
  if 0 ≤ d ∧ d ≤ 1 / (2 * (n : ℝ)) then 1 - 2 * (n : ℝ) ^ 2 * d ^ 2
  else if 1 / (2 * (n : ℝ)) < d ∧ d ≤ 1 / (n : ℝ) then 2 * (n : ℝ) ^ 2 * (d - 1 / (n : ℝ)) ^ 2
  else 0

/-- Definitional equality for `ChipletPlacement.bellKernel`. -/
theorem bellKernel_def (n : ℕ) (d : ℝ) :
    bellKernel n d =
      if 0 ≤ d ∧ d ≤ 1 / (2 * (n : ℝ)) then 1 - 2 * (n : ℝ) ^ 2 * d ^ 2
      else if 1 / (2 * (n : ℝ)) < d ∧ d ≤ 1 / (n : ℝ) then
        2 * (n : ℝ) ^ 2 * (d - 1 / (n : ℝ)) ^ 2
      else 0 := rfl

/-- Piecewise quadratic bell-shaped kernel with strict lower inequality `0 < d` on the inner
quadratic cap. -/
def literalBellKernel (n : ℕ) (d : ℝ) : ℝ :=
  if 0 < d ∧ d ≤ 1 / (2 * (n : ℝ)) then 1 - 2 * (n : ℝ) ^ 2 * d ^ 2
  else if 1 / (2 * (n : ℝ)) < d ∧ d ≤ 1 / (n : ℝ) then 2 * (n : ℝ) ^ 2 * (d - 1 / (n : ℝ)) ^ 2
  else 0

/-- Definitional equality for `ChipletPlacement.literalBellKernel`. -/
theorem literalBellKernel_def (n : ℕ) (d : ℝ) :
    literalBellKernel n d =
      if 0 < d ∧ d ≤ 1 / (2 * (n : ℝ)) then 1 - 2 * (n : ℝ) ^ 2 * d ^ 2
      else if 1 / (2 * (n : ℝ)) < d ∧ d ≤ 1 / (n : ℝ) then
        2 * (n : ℝ) ^ 2 * (d - 1 / (n : ℝ)) ^ 2
      else 0 := rfl

/-- Smooth orientation kernel `R_z(θ_k, θ)` (`|Θ| = 4`) using `bellKernel`. -/
def orientKernel (θk θ : ℝ) : ℝ :=
  bellKernel 4 (angularDev θk θ)

/-- Definitional equality for `ChipletPlacement.orientKernel`. -/
theorem orientKernel_def (θk θ : ℝ) :
    orientKernel θk θ = bellKernel 4 (angularDev θk θ) := rfl

/-- Orientation kernel (`|Θ| = 4`) defined via `literalBellKernel` with strict `0 < d`. -/
def literalOrientKernel (θk θ : ℝ) : ℝ :=
  literalBellKernel 4 (angularDev θk θ)

/-- Definitional equality for `ChipletPlacement.literalOrientKernel`. -/
theorem literalOrientKernel_def (θk θ : ℝ) :
    literalOrientKernel θk θ = literalBellKernel 4 (angularDev θk θ) := rfl

/-- At `d = 0`, the repaired bell kernel equals `1` for every `n : ℕ`. -/
@[simp]
theorem bellKernel_zero (n : ℕ) : bellKernel n 0 = 1 := by
  rw [bellKernel_def]
  have hn : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
  rw [ite_eq_left ⟨le_rfl, hn⟩]
  ring

/-- At the midpoint `d = 1 / (2n)` (`0 < n`), the repaired bell kernel equals `1 / 2`. -/
theorem bellKernel_midpoint {n : ℕ} (hn : 0 < n) :
    bellKernel n (1 / (2 * (n : ℝ))) = 1 / 2 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0 : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
  rw [bellKernel_def, ite_eq_left ⟨h0, le_rfl⟩]
  field_simp [hnR.ne']
  norm_num

/-- At the support boundary `d = 1 / n` (`0 < n`), the repaired bell kernel equals `0`. -/
theorem bellKernel_inv {n : ℕ} (hn : 0 < n) :
    bellKernel n (1 / (n : ℝ)) = 0 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlt : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hnR]
    linarith
  rw [bellKernel_def, ite_eq_right (fun h => hlt.not_ge h.2), ite_eq_left ⟨hlt, le_rfl⟩]
  ring

/-- The repaired bell kernel is nonnegative everywhere. -/
theorem bellKernel_nonneg {n : ℕ} (hn : 0 < n) (d : ℝ) : 0 ≤ bellKernel n d := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [bellKernel_def]
  split_ifs with h1 h2
  · have hd2 : d ^ 2 ≤ (1 / (2 * (n : ℝ))) ^ 2 :=
      sq_le_sq' (by linarith [h1.1]) h1.2
    have hmul : 2 * (n : ℝ) ^ 2 * d ^ 2 ≤ 2 * (n : ℝ) ^ 2 * (1 / (2 * (n : ℝ))) ^ 2 :=
      mul_le_mul_of_nonneg_left hd2 (by positivity)
    have hval : 2 * (n : ℝ) ^ 2 * (1 / (2 * (n : ℝ))) ^ 2 = 1 / 2 := by
      field_simp [hnR.ne']
    linarith
  · positivity
  · exact le_rfl

/-- The repaired bell kernel is bounded above by `1` everywhere. -/
theorem bellKernel_le_one {n : ℕ} (hn : 0 < n) (d : ℝ) : bellKernel n d ≤ 1 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [bellKernel_def]
  split_ifs with h1 h2
  · have hnonneg : 0 ≤ 2 * (n : ℝ) ^ 2 * d ^ 2 := by positivity
    linarith
  · have hd : |d - 1 / (n : ℝ)| ≤ 1 / (2 * (n : ℝ)) := by
      rw [abs_le]
      have hhalf : 1 / (2 * (n : ℝ)) - 1 / (n : ℝ) = -(1 / (2 * (n : ℝ))) := by
        field_simp [hnR.ne']
        norm_num
      constructor
      · linarith [h2.1]
      · have hpos : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
        linarith [h2.2]
    have hsq : (d - 1 / (n : ℝ)) ^ 2 ≤ (1 / (2 * (n : ℝ))) ^ 2 := by
      rw [← sq_abs (d - 1 / (n : ℝ))]
      exact sq_le_sq' (by linarith [abs_nonneg (d - 1 / (n : ℝ))]) hd
    have hmul : 2 * (n : ℝ) ^ 2 * (d - 1 / (n : ℝ)) ^ 2 ≤
        2 * (n : ℝ) ^ 2 * (1 / (2 * (n : ℝ))) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hval : 2 * (n : ℝ) ^ 2 * (1 / (2 * (n : ℝ))) ^ 2 = 1 / 2 := by
      field_simp [hnR.ne']
    linarith
  · norm_num

private lemma bellKernel_of_le_neg_inv {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : t ≤ -(1 / (n : ℝ))) : bellKernel n |t| = 0 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : 1 / (n : ℝ) ≤ |t| := by
    rw [abs_of_nonpos (by linarith [show (0 : ℝ) < 1 / (n : ℝ) from by positivity])]
    linarith
  have h2 : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hnR]
    linarith
  rcases eq_or_lt_of_le h1 with heq | hgt
  · rw [← heq, bellKernel_inv hn]
  · rw [bellKernel_def, ite_eq_right (fun h => (h2.trans hgt).not_ge h.2),
      ite_eq_right (fun h => hgt.not_ge h.2)]

private lemma bellKernel_of_ge_inv {n : ℕ} (hn : 0 < n) {t : ℝ}
    (ht : 1 / (n : ℝ) ≤ t) : bellKernel n |t| = 0 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h0 : 0 ≤ t := le_trans (by positivity) ht
  have h2 : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hnR]
    linarith
  rw [abs_of_nonneg h0]
  rcases eq_or_lt_of_le ht with rfl | hgt
  · exact bellKernel_inv hn
  · rw [bellKernel_def, ite_eq_right (fun h => (h2.trans hgt).not_ge h.2),
      ite_eq_right (fun h => hgt.not_ge h.2)]

private def bellKernelAbsDeriv (n : ℕ) (t : ℝ) : ℝ :=
  if |t| ≤ 1 / (2 * (n : ℝ)) then -4 * (n : ℝ) ^ 2 * t
  else if |t| ≤ 1 / (n : ℝ) then
    4 * (n : ℝ) ^ 2 * (t - SignType.sign t * (1 / (n : ℝ)))
  else 0

private lemma continuous_bellKernelAbsDeriv {n : ℕ} (hn : 0 < n) :
    Continuous (bellKernelAbsDeriv n) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hhalf_pos : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hinv_pos : 0 < 1 / (n : ℝ) := by positivity
  have hhalf_lt : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hnR]
    linarith
  let gNeg : ℝ → ℝ := fun _ => 0
  let gL2 : ℝ → ℝ := fun t => 4 * (n : ℝ) ^ 2 * (t + 1 / (n : ℝ))
  let gC : ℝ → ℝ := fun t => -4 * (n : ℝ) ^ 2 * t
  let gR2 : ℝ → ℝ := fun t => 4 * (n : ℝ) ^ 2 * (t - 1 / (n : ℝ))
  let gPos : ℝ → ℝ := fun _ => 0
  have h1 : Continuous (fun t => if t ≤ -(1 / (n : ℝ)) then gNeg t else gL2 t) :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht => by
      dsimp [gNeg, gL2]; rw [ht]; ring
  have h2 : Continuous (fun t => if t ≤ -(1 / (2 * (n : ℝ))) then
      (if t ≤ -(1 / (n : ℝ)) then gNeg t else gL2 t) else gC t) :=
    Continuous.if_le h1 (by fun_prop) continuous_id continuous_const fun t ht => by
      have hnot : ¬ t ≤ -(1 / (n : ℝ)) := by linarith
      rw [ite_eq_right hnot]
      dsimp [gL2, gC]
      rw [ht]
      field_simp [hnR.ne']
      ring
  have h3 : Continuous (fun t => if t ≤ 1 / (2 * (n : ℝ)) then
      (if t ≤ -(1 / (2 * (n : ℝ))) then
        (if t ≤ -(1 / (n : ℝ)) then gNeg t else gL2 t) else gC t)
      else gR2 t) :=
    Continuous.if_le h2 (by fun_prop) continuous_id continuous_const fun t ht => by
      have hnot1 : ¬ t ≤ -(1 / (2 * (n : ℝ))) := by linarith
      rw [ite_eq_right hnot1]
      dsimp [gC, gR2]
      rw [ht]
      field_simp [hnR.ne']
      ring
  have h4 : Continuous (fun t => if t ≤ 1 / (n : ℝ) then
      (if t ≤ 1 / (2 * (n : ℝ)) then
        (if t ≤ -(1 / (2 * (n : ℝ))) then
          (if t ≤ -(1 / (n : ℝ)) then gNeg t else gL2 t) else gC t)
        else gR2 t)
      else gPos t) :=
    Continuous.if_le h3 (by fun_prop) continuous_id continuous_const fun t ht => by
      have hnot1 : ¬ t ≤ 1 / (2 * (n : ℝ)) := by linarith
      rw [ite_eq_right hnot1]
      dsimp [gR2, gPos]
      rw [ht]
      ring
  refine h4.congr fun t => ?_
  dsimp [bellKernelAbsDeriv]
  by_cases hA : t ≤ -(1 / (n : ℝ))
  · have ht_neg : t < 0 := by linarith
    have hA1 : ¬ |t| ≤ 1 / (2 * (n : ℝ)) := by
      rw [abs_of_neg ht_neg]; linarith
    have hsign : (SignType.sign t : ℝ) = -1 := by simp [ht_neg]
    rw [ite_eq_left (by linarith : t ≤ 1 / (n : ℝ)),
      ite_eq_left (by linarith : t ≤ 1 / (2 * (n : ℝ))),
      ite_eq_left (by linarith : t ≤ -(1 / (2 * (n : ℝ)))),
      ite_eq_left hA, ite_eq_right hA1]
    rcases eq_or_lt_of_le hA with rfl | hAlt
    · have hle_inv : |-(1 / (n : ℝ))| ≤ 1 / (n : ℝ) := by
        rw [abs_neg, abs_of_pos hinv_pos]
      rw [ite_eq_left hle_inv]
      dsimp [gNeg]
      rw [hsign]
      ring
    · have hA2 : ¬ |t| ≤ 1 / (n : ℝ) := by
        rw [abs_of_neg ht_neg]; linarith
      rw [ite_eq_right hA2]
  · by_cases hB : t ≤ -(1 / (2 * (n : ℝ)))
    · have ht_neg : t < 0 := by linarith
      have hB2 : |t| ≤ 1 / (n : ℝ) := by rw [abs_of_neg ht_neg]; linarith
      have hsign : (SignType.sign t : ℝ) = -1 := by simp [ht_neg]
      rw [ite_eq_left (by linarith : t ≤ 1 / (n : ℝ)),
        ite_eq_left (by linarith : t ≤ 1 / (2 * (n : ℝ))),
        ite_eq_left hB, ite_eq_right hA]
      rcases eq_or_lt_of_le hB with rfl | hBlt
      · have hle_half : |-(1 / (2 * (n : ℝ)))| ≤ 1 / (2 * (n : ℝ)) := by
          rw [abs_neg, abs_of_pos hhalf_pos]
        rw [ite_eq_left hle_half]
        dsimp [gL2]
        field_simp [hnR.ne']
        ring
      · have hB1 : ¬ |t| ≤ 1 / (2 * (n : ℝ)) := by
          rw [abs_of_neg ht_neg]; linarith
        rw [ite_eq_right hB1, ite_eq_left hB2, hsign]
        dsimp [gL2]
        ring
    · by_cases hC : t ≤ 1 / (2 * (n : ℝ))
      · have hC1 : |t| ≤ 1 / (2 * (n : ℝ)) := abs_le.mpr ⟨by linarith, hC⟩
        rw [ite_eq_left (by linarith : t ≤ 1 / (n : ℝ)), ite_eq_left hC, ite_eq_right hB,
          ite_eq_left hC1]
      · by_cases hD : t ≤ 1 / (n : ℝ)
        · have ht_pos : 0 < t := by linarith
          have hD1 : ¬ |t| ≤ 1 / (2 * (n : ℝ)) := by
            rw [abs_of_pos ht_pos]; linarith
          have hD2 : |t| ≤ 1 / (n : ℝ) := by
            rw [abs_of_pos ht_pos]; exact hD
          have hsign : (SignType.sign t : ℝ) = 1 := by simp [ht_pos]
          rw [ite_eq_left hD, ite_eq_right hC, ite_eq_right hD1, ite_eq_left hD2, hsign]
          dsimp [gR2]
          ring
        · have ht_pos : 0 < t := by linarith
          have hE1 : ¬ |t| ≤ 1 / (2 * (n : ℝ)) := by
            rw [abs_of_pos ht_pos]; linarith
          have hE2 : ¬ |t| ≤ 1 / (n : ℝ) := by
            rw [abs_of_pos ht_pos]; linarith
          rw [ite_eq_right hD, ite_eq_right hE1, ite_eq_right hE2]

private lemma hasDerivAt_bellKernel_abs_core {n : ℕ} (hn : 0 < n) (t : ℝ) :
    HasDerivAt (fun u => bellKernel n |u|) (bellKernelAbsDeriv n t) t := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hhalf_pos : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have hinv_pos : 0 < 1 / (n : ℝ) := by positivity
  have hhalf_lt : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hnR]
    linarith
  have hf_cont : Continuous (fun u => bellKernel n |u|) := by
    have hpiece1 : Continuous (fun d =>
        if d ≤ 1 / (2 * (n : ℝ)) then 1 - 2 * (n : ℝ) ^ 2 * d ^ 2
        else 2 * (n : ℝ) ^ 2 * (d - 1 / (n : ℝ)) ^ 2) :=
      Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun d hd => by
        rw [hd]
        field_simp [hnR.ne']
        ring
    have hpiece2 : Continuous (fun d =>
        if d ≤ 1 / (n : ℝ) then
          (if d ≤ 1 / (2 * (n : ℝ)) then 1 - 2 * (n : ℝ) ^ 2 * d ^ 2
          else 2 * (n : ℝ) ^ 2 * (d - 1 / (n : ℝ)) ^ 2)
        else 0) :=
      Continuous.if_le hpiece1 (by fun_prop) continuous_id continuous_const fun d hd => by
        have hnot : ¬ d ≤ 1 / (2 * (n : ℝ)) := by linarith
        rw [ite_eq_right hnot, hd, sub_self]
        ring
    have hf_eq : (fun u => bellKernel n |u|) = fun u =>
        if |u| ≤ 1 / (n : ℝ) then
          (if |u| ≤ 1 / (2 * (n : ℝ)) then 1 - 2 * (n : ℝ) ^ 2 * |u| ^ 2
          else 2 * (n : ℝ) ^ 2 * (|u| - 1 / (n : ℝ)) ^ 2)
        else 0 := by
      ext u
      rw [bellKernel_def]
      by_cases hd1 : |u| ≤ 1 / (2 * (n : ℝ))
      · rw [ite_eq_left (hd1.trans hhalf_lt.le), ite_eq_left hd1,
          ite_eq_left ⟨abs_nonneg u, hd1⟩]
      · by_cases hd2 : |u| ≤ 1 / (n : ℝ)
        · rw [ite_eq_left hd2, ite_eq_right hd1, ite_eq_right (fun h => hd1 h.2),
            ite_eq_left ⟨lt_of_not_ge hd1, hd2⟩]
        · rw [ite_eq_right hd2, ite_eq_right (fun h => hd1 h.2),
            ite_eq_right (fun h => hd2 h.2)]
    rw [hf_eq]
    exact hpiece2.comp continuous_abs
  have h_open : ∀ u : ℝ,
      u ≠ -(1 / (n : ℝ)) → u ≠ -(1 / (2 * (n : ℝ))) →
      u ≠ 1 / (2 * (n : ℝ)) → u ≠ 1 / (n : ℝ) →
      HasDerivAt (fun v => bellKernel n |v|) (bellKernelAbsDeriv n u) u := by
    intro u hu1 hu2 hu3 hu4
    rcases lt_or_gt_of_ne hu1 with hlt1 | hgt1
    · have hmem : Iio (-(1 / (n : ℝ))) ∈ 𝓝 u := Iio_mem_nhds hlt1
      have hnot1 : ¬ |u| ≤ 1 / (2 * (n : ℝ)) := by
        rw [abs_of_neg (by linarith)]; linarith
      have hnot2 : ¬ |u| ≤ 1 / (n : ℝ) := by
        rw [abs_of_neg (by linarith)]; linarith
      have hderiv0 : bellKernelAbsDeriv n u = 0 := by
        rw [bellKernelAbsDeriv, ite_eq_right hnot1, ite_eq_right hnot2]
      have hderiv : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (bellKernelAbsDeriv n u) u := by
        rw [hderiv0]
        exact hasDerivAt_const u 0
      refine hderiv.congr_of_eventuallyEq ?_
      filter_upwards [hmem] with v hv
      exact bellKernel_of_le_neg_inv hn hv.le
    · rcases lt_or_gt_of_ne hu2 with hlt2 | hgt2
      · have hmem : Ioo (-(1 / (n : ℝ))) (-(1 / (2 * (n : ℝ)))) ∈ 𝓝 u :=
          Ioo_mem_nhds hgt1 hlt2
        have hu_neg : u < 0 := by linarith
        have hsign : (SignType.sign u : ℝ) = -1 := by simp [hu_neg]
        have hnot1 : ¬ |u| ≤ 1 / (2 * (n : ℝ)) := by
          rw [abs_of_neg hu_neg]; linarith
        have h2 : |u| ≤ 1 / (n : ℝ) := by
          rw [abs_of_neg hu_neg]; linarith
        have hderiv : HasDerivAt (fun v : ℝ => 2 * (n : ℝ) ^ 2 * (-v - 1 / (n : ℝ)) ^ 2)
            (bellKernelAbsDeriv n u) u := by
          have hlin : HasDerivAt (fun v : ℝ => -v - 1 / (n : ℝ)) (-1) u :=
            (hasDerivAt_id u).neg.sub_const _
          have hpow := hlin.pow 2
          have hmul := hpow.const_mul (2 * (n : ℝ) ^ 2)
          refine hmul.congr_deriv ?_
          rw [bellKernelAbsDeriv, ite_eq_right hnot1, ite_eq_left h2, hsign]
          ring
        refine hderiv.congr_of_eventuallyEq ?_
        filter_upwards [hmem] with v hv
        have hv_neg : v < 0 := by linarith [hv.2]
        have hv1 : 1 / (2 * (n : ℝ)) < |v| := by rw [abs_of_neg hv_neg]; linarith [hv.2]
        have hv2 : |v| ≤ 1 / (n : ℝ) := by rw [abs_of_neg hv_neg]; linarith [hv.1]
        rw [bellKernel_def, ite_eq_right (fun h => hv1.not_ge h.2),
          ite_eq_left ⟨hv1, hv2⟩, abs_of_neg hv_neg]
      · rcases lt_or_gt_of_ne hu3 with hlt3 | hgt3
        · have hmem : Ioo (-(1 / (2 * (n : ℝ)))) (1 / (2 * (n : ℝ))) ∈ 𝓝 u :=
            Ioo_mem_nhds hgt2 hlt3
          have hu1 : |u| ≤ 1 / (2 * (n : ℝ)) := abs_le.mpr ⟨by linarith, by linarith⟩
          have hderiv : HasDerivAt (fun v : ℝ => 1 - 2 * (n : ℝ) ^ 2 * v ^ 2)
              (bellKernelAbsDeriv n u) u := by
            have hpow := (hasDerivAt_id u).pow 2
            have hmul := (hpow.const_mul (2 * (n : ℝ) ^ 2)).const_sub 1
            refine hmul.congr_deriv ?_
            rw [bellKernelAbsDeriv, ite_eq_left hu1]
            dsimp
            ring
          refine hderiv.congr_of_eventuallyEq ?_
          filter_upwards [hmem] with v hv
          have hv1 : |v| ≤ 1 / (2 * (n : ℝ)) := abs_le.mpr ⟨hv.1.le, hv.2.le⟩
          rw [bellKernel_def, ite_eq_left ⟨abs_nonneg v, hv1⟩, sq_abs]
        · rcases lt_or_gt_of_ne hu4 with hlt4 | hgt4
          · have hmem : Ioo (1 / (2 * (n : ℝ))) (1 / (n : ℝ)) ∈ 𝓝 u :=
              Ioo_mem_nhds hgt3 hlt4
            have hu_pos : 0 < u := by linarith
            have hsign : (SignType.sign u : ℝ) = 1 := by simp [hu_pos]
            have hnot1 : ¬ |u| ≤ 1 / (2 * (n : ℝ)) := by
              rw [abs_of_pos hu_pos]; linarith
            have h2 : |u| ≤ 1 / (n : ℝ) := by
              rw [abs_of_pos hu_pos]; linarith
            have hderiv : HasDerivAt (fun v : ℝ => 2 * (n : ℝ) ^ 2 * (v - 1 / (n : ℝ)) ^ 2)
                (bellKernelAbsDeriv n u) u := by
              have hlin : HasDerivAt (fun v : ℝ => v - 1 / (n : ℝ)) 1 u :=
                (hasDerivAt_id u).sub_const _
              have hpow := hlin.pow 2
              have hmul := hpow.const_mul (2 * (n : ℝ) ^ 2)
              refine hmul.congr_deriv ?_
              rw [bellKernelAbsDeriv, ite_eq_right hnot1, ite_eq_left h2, hsign]
              ring
            refine hderiv.congr_of_eventuallyEq ?_
            filter_upwards [hmem] with v hv
            have hv_pos : 0 < v := by linarith [hv.1]
            have hv1 : 1 / (2 * (n : ℝ)) < |v| := by rw [abs_of_pos hv_pos]; exact hv.1
            have hv2 : |v| ≤ 1 / (n : ℝ) := by rw [abs_of_pos hv_pos]; exact hv.2.le
            rw [bellKernel_def, ite_eq_right (fun h => hv1.not_ge h.2),
              ite_eq_left ⟨hv1, hv2⟩, abs_of_pos hv_pos]
          · have hmem : Ioi (1 / (n : ℝ)) ∈ 𝓝 u := Ioi_mem_nhds hgt4
            have hnot1 : ¬ |u| ≤ 1 / (2 * (n : ℝ)) := by
              rw [abs_of_pos (by linarith)]; linarith
            have hnot2 : ¬ |u| ≤ 1 / (n : ℝ) := by
              rw [abs_of_pos (by linarith)]; linarith
            have hderiv0 : bellKernelAbsDeriv n u = 0 := by
              rw [bellKernelAbsDeriv, ite_eq_right hnot1, ite_eq_right hnot2]
            have hderiv : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (bellKernelAbsDeriv n u) u := by
              rw [hderiv0]
              exact hasDerivAt_const u 0
            refine hderiv.congr_of_eventuallyEq ?_
            filter_upwards [hmem] with v hv
            exact bellKernel_of_ge_inv hn hv.le
  have hcont_g : Continuous (bellKernelAbsDeriv n) := continuous_bellKernelAbsDeriv hn
  have h_pt_neg_inv : HasDerivAt (fun v => bellKernel n |v|)
      (bellKernelAbsDeriv n (-(1 / (n : ℝ)))) (-(1 / (n : ℝ))) := by
    let fL : ℝ → ℝ := fun _ => 0
    let fR : ℝ → ℝ := fun v => 2 * (n : ℝ) ^ 2 * (-v - 1 / (n : ℝ)) ^ 2
    have hval_neg_inv : bellKernelAbsDeriv n (-(1 / (n : ℝ))) = 0 := by
      have hnot1 : ¬ |-(1 / (n : ℝ))| ≤ 1 / (2 * (n : ℝ)) := by
        rw [abs_neg, abs_of_pos hinv_pos]; linarith
      have hle2 : |-(1 / (n : ℝ))| ≤ 1 / (n : ℝ) := by rw [abs_neg, abs_of_pos hinv_pos]
      have hneg : -(1 / (n : ℝ)) < 0 := neg_lt_zero.mpr hinv_pos
      have hsign : (SignType.sign (-(1 / (n : ℝ))) : ℝ) = -1 := by
        rw [sign_neg hneg]; norm_num
      rw [bellKernelAbsDeriv, ite_eq_right hnot1, ite_eq_left hle2]
      rw [show (SignType.sign (-(1 / (n : ℝ))) : ℝ) = -1 from hsign]
      ring
    have hdL : HasDerivWithinAt (fun v => bellKernel n |v|)
        (bellKernelAbsDeriv n (-(1 / (n : ℝ)))) (Iic (-(1 / (n : ℝ)))) (-(1 / (n : ℝ))) := by
      have hconst : HasDerivWithinAt fL (bellKernelAbsDeriv n (-(1 / (n : ℝ))))
          (Iic (-(1 / (n : ℝ)))) (-(1 / (n : ℝ))) := by
        rw [hval_neg_inv]
        exact (hasDerivAt_const (-(1 / (n : ℝ))) 0).hasDerivWithinAt
      exact hconst.congr (fun v hv => bellKernel_of_le_neg_inv hn hv)
        (bellKernel_of_le_neg_inv hn le_rfl)
    have hdR : HasDerivWithinAt (fun v => bellKernel n |v|)
        (bellKernelAbsDeriv n (-(1 / (n : ℝ)))) (Ici (-(1 / (n : ℝ)))) (-(1 / (n : ℝ))) := by
      have hpoly : HasDerivWithinAt fR (bellKernelAbsDeriv n (-(1 / (n : ℝ))))
          (Ici (-(1 / (n : ℝ)))) (-(1 / (n : ℝ))) := by
        have hlin : HasDerivAt (fun v : ℝ => -v - 1 / (n : ℝ)) (-1) (-(1 / (n : ℝ))) :=
          (hasDerivAt_id (-(1 / (n : ℝ)))).neg.sub_const _
        have hpow := hlin.pow 2
        have hmul := hpow.const_mul (2 * (n : ℝ) ^ 2)
        refine hmul.hasDerivWithinAt.congr_deriv ?_
        rw [hval_neg_inv]
        ring
      have hmem : Ico (-(1 / (n : ℝ))) (-(1 / (2 * (n : ℝ)))) ∈ 𝓝[Ici (-(1 / (n : ℝ)))]
          (-(1 / (n : ℝ))) :=
        Ico_mem_nhdsGE (neg_lt_neg hhalf_lt)
      refine hpoly.congr_of_eventuallyEq_of_mem ?_ le_rfl
      filter_upwards [hmem] with v hv
      have hv_neg : v < 0 := by linarith [hv.2]
      rw [abs_of_neg hv_neg, bellKernel_def]
      rcases eq_or_lt_of_le hv.1 with rfl | hgt
      · have hnot1 : ¬ (0 ≤ -(-(1 / (n : ℝ))) ∧ -(-(1 / (n : ℝ))) ≤ 1 / (2 * (n : ℝ))) := by
          intro h; linarith [h.2]
        have h12 : 1 / (2 * (n : ℝ)) < -(-(1 / (n : ℝ))) ∧ -(-(1 / (n : ℝ))) ≤ 1 / (n : ℝ) := by
          constructor <;> linarith
        rw [ite_eq_right hnot1, ite_eq_left h12]
      · have hv1 : 1 / (2 * (n : ℝ)) < -v := by linarith [hv.2]
        have hv2 : -v ≤ 1 / (n : ℝ) := by linarith [hv.1]
        rw [ite_eq_right (fun h => hv1.not_ge h.2), ite_eq_left ⟨hv1, hv2⟩]
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := -(1 / (n : ℝ)))]
    exact hdL.union hdR
  have h_pt_neg_half : HasDerivAt (fun v => bellKernel n |v|)
      (bellKernelAbsDeriv n (-(1 / (2 * (n : ℝ))))) (-(1 / (2 * (n : ℝ)))) := by
    let fL : ℝ → ℝ := fun v => 2 * (n : ℝ) ^ 2 * (-v - 1 / (n : ℝ)) ^ 2
    let fR : ℝ → ℝ := fun v => 1 - 2 * (n : ℝ) ^ 2 * v ^ 2
    have hval_half : bellKernelAbsDeriv n (-(1 / (2 * (n : ℝ)))) = 2 * (n : ℝ) := by
      have hle1 : |-(1 / (2 * (n : ℝ)))| ≤ 1 / (2 * (n : ℝ)) := by
        rw [abs_neg, abs_of_pos hhalf_pos]
      rw [bellKernelAbsDeriv, ite_eq_left hle1]
      field_simp [hnR.ne']
      ring
    have hdL : HasDerivWithinAt (fun v => bellKernel n |v|)
        (bellKernelAbsDeriv n (-(1 / (2 * (n : ℝ)))))
        (Iic (-(1 / (2 * (n : ℝ))))) (-(1 / (2 * (n : ℝ)))) := by
      have hpoly : HasDerivWithinAt fL (bellKernelAbsDeriv n (-(1 / (2 * (n : ℝ)))))
          (Iic (-(1 / (2 * (n : ℝ))))) (-(1 / (2 * (n : ℝ)))) := by
        have hlin : HasDerivAt (fun v : ℝ => -v - 1 / (n : ℝ)) (-1) (-(1 / (2 * (n : ℝ)))) :=
          (hasDerivAt_id _).neg.sub_const _
        have hpow := hlin.pow 2
        have hmul := hpow.const_mul (2 * (n : ℝ) ^ 2)
        refine hmul.hasDerivWithinAt.congr_deriv ?_
        rw [hval_half]
        norm_num
        field_simp [hnR.ne']
        ring
      have hmem : Ioc (-(1 / (n : ℝ))) (-(1 / (2 * (n : ℝ)))) ∈ 𝓝[Iic (-(1 / (2 * (n : ℝ))))]
          (-(1 / (2 * (n : ℝ)))) :=
        Ioc_mem_nhdsLE (neg_lt_neg hhalf_lt)
      refine hpoly.congr_of_eventuallyEq_of_mem ?_ le_rfl
      filter_upwards [hmem] with v hv
      have hv_neg : v < 0 := by linarith [hv.2]
      rw [abs_of_neg hv_neg, bellKernel_def]
      rcases eq_or_lt_of_le hv.2 with rfl | hlt
      · have hle1 : 0 ≤ -(-(1 / (2 * (n : ℝ)))) ∧
            -(-(1 / (2 * (n : ℝ)))) ≤ 1 / (2 * (n : ℝ)) := by
          constructor <;> linarith
        rw [ite_eq_left hle1]
        dsimp [fL]
        field_simp [hnR.ne']
        ring
      · have hv1 : 1 / (2 * (n : ℝ)) < -v := by linarith [hv.2]
        have hv2 : -v ≤ 1 / (n : ℝ) := by linarith [hv.1]
        rw [ite_eq_right (fun h => hv1.not_ge h.2), ite_eq_left ⟨hv1, hv2⟩]
    have hdR : HasDerivWithinAt (fun v => bellKernel n |v|)
        (bellKernelAbsDeriv n (-(1 / (2 * (n : ℝ)))))
        (Ici (-(1 / (2 * (n : ℝ))))) (-(1 / (2 * (n : ℝ)))) := by
      have hpoly : HasDerivWithinAt fR (bellKernelAbsDeriv n (-(1 / (2 * (n : ℝ)))))
          (Ici (-(1 / (2 * (n : ℝ))))) (-(1 / (2 * (n : ℝ)))) := by
        have hpow := (hasDerivAt_id (-(1 / (2 * (n : ℝ))))).pow 2
        have hmul := (hpow.const_mul (2 * (n : ℝ) ^ 2)).const_sub 1
        refine hmul.hasDerivWithinAt.congr_deriv ?_
        rw [hval_half]
        dsimp
        field_simp [hnR.ne']
      have hmem : Ico (-(1 / (2 * (n : ℝ)))) (1 / (2 * (n : ℝ))) ∈ 𝓝[Ici (-(1 / (2 * (n : ℝ))))]
          (-(1 / (2 * (n : ℝ)))) :=
        Ico_mem_nhdsGE (by linarith)
      refine hpoly.congr_of_eventuallyEq_of_mem ?_ le_rfl
      filter_upwards [hmem] with v hv
      have hv1 : |v| ≤ 1 / (2 * (n : ℝ)) := abs_le.mpr ⟨hv.1, hv.2.le⟩
      rw [bellKernel_def, ite_eq_left ⟨abs_nonneg v, hv1⟩, sq_abs]
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := -(1 / (2 * (n : ℝ))))]
    exact hdL.union hdR
  have h_pt_pos_half : HasDerivAt (fun v => bellKernel n |v|)
      (bellKernelAbsDeriv n (1 / (2 * (n : ℝ)))) (1 / (2 * (n : ℝ))) := by
    let fL : ℝ → ℝ := fun v => 1 - 2 * (n : ℝ) ^ 2 * v ^ 2
    let fR : ℝ → ℝ := fun v => 2 * (n : ℝ) ^ 2 * (v - 1 / (n : ℝ)) ^ 2
    have hval_half : bellKernelAbsDeriv n (1 / (2 * (n : ℝ))) = -(2 * (n : ℝ)) := by
      have hle1 : |1 / (2 * (n : ℝ))| ≤ 1 / (2 * (n : ℝ)) := by rw [abs_of_pos hhalf_pos]
      rw [bellKernelAbsDeriv, ite_eq_left hle1]
      field_simp [hnR.ne']
      ring
    have hdL : HasDerivWithinAt (fun v => bellKernel n |v|)
        (bellKernelAbsDeriv n (1 / (2 * (n : ℝ))))
        (Iic (1 / (2 * (n : ℝ)))) (1 / (2 * (n : ℝ))) := by
      have hpoly : HasDerivWithinAt fL (bellKernelAbsDeriv n (1 / (2 * (n : ℝ))))
          (Iic (1 / (2 * (n : ℝ)))) (1 / (2 * (n : ℝ))) := by
        have hpow := (hasDerivAt_id (1 / (2 * (n : ℝ)))).pow 2
        have hmul := (hpow.const_mul (2 * (n : ℝ) ^ 2)).const_sub 1
        refine hmul.hasDerivWithinAt.congr_deriv ?_
        rw [hval_half]
        dsimp
        field_simp [hnR.ne']
      have hmem : Ioc (-(1 / (2 * (n : ℝ)))) (1 / (2 * (n : ℝ))) ∈ 𝓝[Iic (1 / (2 * (n : ℝ)))]
          (1 / (2 * (n : ℝ))) :=
        Ioc_mem_nhdsLE (by linarith)
      refine hpoly.congr_of_eventuallyEq_of_mem ?_ le_rfl
      filter_upwards [hmem] with v hv
      have hv1 : |v| ≤ 1 / (2 * (n : ℝ)) := abs_le.mpr ⟨hv.1.le, hv.2⟩
      rw [bellKernel_def, ite_eq_left ⟨abs_nonneg v, hv1⟩, sq_abs]
    have hdR : HasDerivWithinAt (fun v => bellKernel n |v|)
        (bellKernelAbsDeriv n (1 / (2 * (n : ℝ))))
        (Ici (1 / (2 * (n : ℝ)))) (1 / (2 * (n : ℝ))) := by
      have hpoly : HasDerivWithinAt fR (bellKernelAbsDeriv n (1 / (2 * (n : ℝ))))
          (Ici (1 / (2 * (n : ℝ)))) (1 / (2 * (n : ℝ))) := by
        have hlin : HasDerivAt (fun v : ℝ => v - 1 / (n : ℝ)) 1 (1 / (2 * (n : ℝ))) :=
          (hasDerivAt_id _).sub_const _
        have hpow := hlin.pow 2
        have hmul := hpow.const_mul (2 * (n : ℝ) ^ 2)
        refine hmul.hasDerivWithinAt.congr_deriv ?_
        rw [hval_half]
        norm_num
        field_simp [hnR.ne']
        ring
      have hmem : Ico (1 / (2 * (n : ℝ))) (1 / (n : ℝ)) ∈ 𝓝[Ici (1 / (2 * (n : ℝ)))]
          (1 / (2 * (n : ℝ))) :=
        Ico_mem_nhdsGE hhalf_lt
      refine hpoly.congr_of_eventuallyEq_of_mem ?_ le_rfl
      filter_upwards [hmem] with v hv
      have hv_pos : 0 < v := by linarith [hv.1]
      rw [abs_of_pos hv_pos, bellKernel_def]
      rcases eq_or_lt_of_le hv.1 with rfl | hgt
      · have hle1 : 0 ≤ 1 / (2 * (n : ℝ)) ∧ 1 / (2 * (n : ℝ)) ≤ 1 / (2 * (n : ℝ)) :=
          ⟨hhalf_pos.le, le_rfl⟩
        rw [ite_eq_left hle1]
        dsimp [fR]
        field_simp [hnR.ne']
        ring
      · have hv1 : 1 / (2 * (n : ℝ)) < v := hgt
        have hv2 : v ≤ 1 / (n : ℝ) := hv.2.le
        rw [ite_eq_right (fun h => hv1.not_ge h.2), ite_eq_left ⟨hv1, hv2⟩]
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := 1 / (2 * (n : ℝ)))]
    exact hdL.union hdR
  have h_pt_pos_inv : HasDerivAt (fun v => bellKernel n |v|)
      (bellKernelAbsDeriv n (1 / (n : ℝ))) (1 / (n : ℝ)) := by
    let fL : ℝ → ℝ := fun v => 2 * (n : ℝ) ^ 2 * (v - 1 / (n : ℝ)) ^ 2
    let fR : ℝ → ℝ := fun _ => 0
    have hval_inv : bellKernelAbsDeriv n (1 / (n : ℝ)) = 0 := by
      have hnot1 : ¬ |1 / (n : ℝ)| ≤ 1 / (2 * (n : ℝ)) := by rw [abs_of_pos hinv_pos]; linarith
      have hle2 : |1 / (n : ℝ)| ≤ 1 / (n : ℝ) := by rw [abs_of_pos hinv_pos]
      have hsign : (SignType.sign (1 / (n : ℝ)) : ℝ) = 1 := by
        rw [sign_pos hinv_pos]; norm_num
      rw [bellKernelAbsDeriv, ite_eq_right hnot1, ite_eq_left hle2]
      rw [show (SignType.sign (1 / (n : ℝ)) : ℝ) = 1 from hsign]
      ring
    have hdL : HasDerivWithinAt (fun v => bellKernel n |v|)
        (bellKernelAbsDeriv n (1 / (n : ℝ)))
        (Iic (1 / (n : ℝ))) (1 / (n : ℝ)) := by
      have hpoly : HasDerivWithinAt fL (bellKernelAbsDeriv n (1 / (n : ℝ)))
          (Iic (1 / (n : ℝ))) (1 / (n : ℝ)) := by
        have hlin : HasDerivAt (fun v : ℝ => v - 1 / (n : ℝ)) 1 (1 / (n : ℝ)) :=
          (hasDerivAt_id _).sub_const _
        have hpow := hlin.pow 2
        have hmul := hpow.const_mul (2 * (n : ℝ) ^ 2)
        refine hmul.hasDerivWithinAt.congr_deriv ?_
        rw [hval_inv]
        ring
      have hmem : Ioc (1 / (2 * (n : ℝ))) (1 / (n : ℝ)) ∈ 𝓝[Iic (1 / (n : ℝ))] (1 / (n : ℝ)) :=
        Ioc_mem_nhdsLE hhalf_lt
      refine hpoly.congr_of_eventuallyEq_of_mem ?_ le_rfl
      filter_upwards [hmem] with v hv
      have hv_pos : 0 < v := by linarith [hv.1]
      rw [abs_of_pos hv_pos, bellKernel_def]
      rw [ite_eq_right (fun h => hv.1.not_ge h.2), ite_eq_left ⟨hv.1, hv.2⟩]
    have hdR : HasDerivWithinAt (fun v => bellKernel n |v|)
        (bellKernelAbsDeriv n (1 / (n : ℝ)))
        (Ici (1 / (n : ℝ))) (1 / (n : ℝ)) := by
      have hconst : HasDerivWithinAt fR (bellKernelAbsDeriv n (1 / (n : ℝ)))
          (Ici (1 / (n : ℝ))) (1 / (n : ℝ)) := by
        rw [hval_inv]
        exact (hasDerivAt_const (1 / (n : ℝ)) 0).hasDerivWithinAt
      exact hconst.congr (fun v hv => bellKernel_of_ge_inv hn hv)
        (bellKernel_of_ge_inv hn le_rfl)
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := 1 / (n : ℝ))]
    exact hdL.union hdR
  by_cases ht1 : t = -(1 / (n : ℝ))
  · subst ht1; exact h_pt_neg_inv
  · by_cases ht2 : t = -(1 / (2 * (n : ℝ)))
    · subst ht2; exact h_pt_neg_half
    · by_cases ht3 : t = 1 / (2 * (n : ℝ))
      · subst ht3; exact h_pt_pos_half
      · by_cases ht4 : t = 1 / (n : ℝ)
        · subst ht4; exact h_pt_pos_inv
        · exact h_open t ht1 ht2 ht3 ht4

/-- For `0 < n`, the even radial kernel `t ↦ bellKernel n |t|` is differentiable everywhere on
`ℝ` with explicit continuous piecewise derivative: `0` at `t = 0` and for `|t| ≥ 1 / n`,
`-4 n^2 t` on `|t| ≤ 1 / (2n)`, and `4 n^2 (t - sign(t) / n)` on `1 / (2n) < |t| ≤ 1 / n`
(in particular `-2n` at `t = 1 / (2n)` and `2n` at `t = -1 / (2n)`). -/
theorem hasDerivAt_bellKernel_abs {n : ℕ} (hn : 0 < n) (t : ℝ) :
    HasDerivAt (fun u => bellKernel n |u|)
      (if |t| ≤ 1 / (2 * (n : ℝ)) then -4 * (n : ℝ) ^ 2 * t
       else if |t| ≤ 1 / (n : ℝ) then
         4 * (n : ℝ) ^ 2 * (t - SignType.sign t * (1 / (n : ℝ)))
       else 0) t :=
  hasDerivAt_bellKernel_abs_core hn t

/-- Partition of unity for `orientKernel` on `[0, 90]`: `orientKernel 0 θ + orientKernel 90 θ = 1`
for every `θ ∈ Set.Icc (0 : ℝ) 90`. -/
theorem bellKernel_four_partition_of_unity {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 90) :
    orientKernel 0 θ + orientKernel 90 θ = 1 := by
  have hd0 : angularDev 0 θ = θ / 360 := by
    rw [angularDev_eq_of_abs_le_180, sub_zero, abs_of_nonneg hθ.1]
    rw [sub_zero, abs_of_nonneg hθ.1]
    linarith [hθ.2]
  have hd90 : angularDev 90 θ = (90 - θ) / 360 := by
    rw [angularDev_eq_of_abs_le_180]
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [hθ.2])]
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [hθ.2])]
      linarith [hθ.1]
  rw [orientKernel_def, orientKernel_def, hd0, hd90]
  by_cases hmid : θ ≤ 45
  · have h1a : 0 ≤ θ / 360 := by linarith [hθ.1]
    have h1b : θ / 360 ≤ 1 / (2 * ((4 : ℕ) : ℝ)) := by norm_num; linarith
    have h2b : (90 - θ) / 360 ≤ 1 / ((4 : ℕ) : ℝ) := by norm_num; linarith [hθ.1]
    rcases eq_or_lt_of_le hmid with rfl | hlt
    · rw [bellKernel_def, ite_eq_left ⟨h1a, h1b⟩,
        bellKernel_def, ite_eq_left ⟨by linarith, by norm_num⟩]
      norm_num
    · have h2a' : 1 / (2 * ((4 : ℕ) : ℝ)) < (90 - θ) / 360 := by norm_num; linarith
      rw [bellKernel_def, ite_eq_left ⟨h1a, h1b⟩,
        bellKernel_def, ite_eq_right (fun h => h2a'.not_ge h.2), ite_eq_left ⟨h2a', h2b⟩]
      norm_num
      ring
  · have hgt : 45 < θ := lt_of_not_ge hmid
    have h1a : 1 / (2 * ((4 : ℕ) : ℝ)) < θ / 360 := by norm_num; linarith
    have h1b : θ / 360 ≤ 1 / ((4 : ℕ) : ℝ) := by norm_num; linarith [hθ.2]
    have h2a : 0 ≤ (90 - θ) / 360 := by linarith [hθ.2]
    have h2b : (90 - θ) / 360 ≤ 1 / (2 * ((4 : ℕ) : ℝ)) := by norm_num; linarith
    rw [bellKernel_def, ite_eq_right (fun h => h1a.not_ge h.2), ite_eq_left ⟨h1a, h1b⟩,
      bellKernel_def, ite_eq_left ⟨h2a, h2b⟩]
    norm_num
    ring

/-- At a legal orientation `orientDeg k`, `orientKernel (orientDeg k) (orientDeg k) = 1`. -/
@[simp]
theorem orientKernel_orientDeg_self (k : Fin 4) :
    orientKernel (orientDeg k) (orientDeg k) = 1 := by
  rw [orientKernel_def, angularDev_orientDeg_self, bellKernel_zero]

/-- For distinct legal orientations `j ≠ k`, `orientKernel (orientDeg j) (orientDeg k) = 0`. -/
theorem orientKernel_orientDeg_ne {j k : Fin 4} (hjk : j ≠ k) :
    orientKernel (orientDeg j) (orientDeg k) = 0 := by
  have hdev := (angularDev_orientDeg_ne hjk).2
  have hgt1 : (1 / (2 * ((4 : ℕ) : ℝ))) < angularDev (orientDeg j) (orientDeg k) := by
    norm_num; linarith
  rcases eq_or_lt_of_le hdev with heq | hgt2
  · rw [orientKernel_def, ← heq]
    exact bellKernel_inv (n := 4) (by decide)
  · have hgt2' : 1 / ((4 : ℕ) : ℝ) < angularDev (orientDeg j) (orientDeg k) := by
      norm_num; linarith
    rw [orientKernel_def, bellKernel_def, ite_eq_right (fun h => hgt1.not_ge h.2),
      ite_eq_right (fun h => hgt2'.not_ge h.2)]

/-- `orientKernel θk` is globally differentiable on all of `ℝ`. -/
theorem differentiable_orientKernel (θk : ℝ) : Differentiable ℝ (orientKernel θk) := by
  intro θ₀
  let r : ℝ → ℝ := fun θ => bellKernel 4 |θ|
  have hr : ∀ u : ℝ, DifferentiableAt ℝ r u := fun u =>
    (hasDerivAt_bellKernel_abs (by decide : 0 < 4) u).differentiableAt
  have hnear : ∀ θ : ℝ, |θ - θk| ≤ 180 →
      orientKernel θk θ = r ((θ - θk) / 360) := by
    intro θ hθ
    rw [orientKernel_def, angularDev_eq_of_abs_le_180 hθ]
    dsimp [r]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 360)]
  have hfar : ∀ θ : ℝ, 180 ≤ |θ - θk| → |θ - θk| ≤ 540 →
      orientKernel θk θ = r (1 - |θ - θk| / 360) := by
    intro θ hlo hhi
    rw [orientKernel_def, angularDev_def]
    have h1 : 1 / 2 - |θ - θk| / 360 ≤ 0 := by linarith
    rw [abs_of_nonpos h1]
    have h2 : 1 / 2 - -(1 / 2 - |θ - θk| / 360) = 1 - |θ - θk| / 360 := by ring
    rw [h2]
  have hveryfar : ∀ θ : ℝ, 540 ≤ |θ - θk| → orientKernel θk θ = 0 := by
    intro θ h540
    have hdev : 1 / 2 ≤ angularDev θk θ := by
      rw [angularDev_def]
      have h1 : 1 / 2 - |θ - θk| / 360 ≤ 0 := by linarith
      rw [abs_of_nonpos h1]
      have h2 : 1 / 2 - -(1 / 2 - |θ - θk| / 360) = 1 - |θ - θk| / 360 := by ring
      rw [h2, abs_of_nonpos (by linarith)]
      linarith
    have hgt1 : 1 / (2 * ((4 : ℕ) : ℝ)) < angularDev θk θ := by norm_num; linarith
    have hgt2 : 1 / ((4 : ℕ) : ℝ) < angularDev θk θ := by norm_num; linarith
    rw [orientKernel_def, bellKernel_def, ite_eq_right (fun h => hgt1.not_ge h.2),
      ite_eq_right (fun h => hgt2.not_ge h.2)]
  rcases lt_trichotomy |θ₀ - θk| 180 with hA | hA | hA
  · have hmem : {θ : ℝ | |θ - θk| < 180} ∈ 𝓝 θ₀ :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
        |>.mem_nhds hA
    have hd : DifferentiableAt ℝ (fun θ => r ((θ - θk) / 360)) θ₀ :=
      (hr _).comp θ₀ (by fun_prop)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with θ hθ
    exact hnear θ hθ.le
  · have hzero : (fun θ : ℝ => (0 : ℝ)) =ᶠ[𝓝 θ₀] orientKernel θk := by
      have hmem : {θ : ℝ | 90 < |θ - θk| ∧ |θ - θk| < 270} ∈ 𝓝 θ₀ := by
        refine (IsOpen.inter
          (isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
          (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
            continuous_const)).mem_nhds ?_
        change 90 < |θ₀ - θk| ∧ |θ₀ - θk| < 270
        rw [hA]
        norm_num
      filter_upwards [hmem] with θ hθ
      have hdev : 1 / 4 < angularDev θk θ := by
        rcases le_or_gt |θ - θk| 180 with hle | hgt
        · rw [angularDev_eq_of_abs_le_180 hle]; linarith [hθ.1]
        · rw [angularDev_eq_of_abs_mem_Icc_180_360 ⟨hgt.le, by linarith [hθ.2]⟩]
          linarith [hθ.2]
      have hgt1 : 1 / (2 * ((4 : ℕ) : ℝ)) < angularDev θk θ := by norm_num; linarith
      have hgt2 : 1 / ((4 : ℕ) : ℝ) < angularDev θk θ := by norm_num; linarith
      rw [orientKernel_def, bellKernel_def, ite_eq_right (fun h => hgt1.not_ge h.2),
        ite_eq_right (fun h => hgt2.not_ge h.2)]
    exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hzero.symm
  · rcases lt_trichotomy |θ₀ - θk| 540 with hB | hB | hB
    · have hmem : {θ : ℝ | 180 < |θ - θk| ∧ |θ - θk| < 540} ∈ 𝓝 θ₀ :=
        (IsOpen.inter
          (isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
          (isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const))
            continuous_const)).mem_nhds ⟨hA, hB⟩
      have hd_abs : DifferentiableAt ℝ (fun θ => 1 - |θ - θk| / 360) θ₀ := by
        have hne : θ₀ - θk ≠ 0 := fun heq => by
          rw [heq, abs_zero] at hA
          linarith
        exact (differentiableAt_const 1).sub
          (((differentiableAt_abs hne).comp θ₀
            ((differentiableAt_id).sub_const θk)).div_const 360)
      have hd : DifferentiableAt ℝ (fun θ => r (1 - |θ - θk| / 360)) θ₀ :=
        (hr _).comp θ₀ hd_abs
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hmem] with θ hθ
      exact hfar θ hθ.1.le hθ.2.le
    · have hzero : (fun θ : ℝ => (0 : ℝ)) =ᶠ[𝓝 θ₀] orientKernel θk := by
        have hmem : {θ : ℝ | 450 < |θ - θk|} ∈ 𝓝 θ₀ := by
          refine (isOpen_lt continuous_const
            (continuous_abs.comp (continuous_id.sub continuous_const))).mem_nhds ?_
          change 450 < |θ₀ - θk|
          rw [hB]
          norm_num
        filter_upwards [hmem] with θ hθ
        rcases le_or_gt |θ - θk| 540 with hle | hgt
        · have hdev : 1 / 4 < angularDev θk θ := by
            rw [angularDev_def]
            have h1 : 1 / 2 - |θ - θk| / 360 ≤ 0 := by linarith
            rw [abs_of_nonpos h1]
            have h2 : 1 / 2 - -(1 / 2 - |θ - θk| / 360) = 1 - |θ - θk| / 360 := by ring
            rw [h2, abs_of_neg (by linarith)]
            linarith
          have hgt1 : 1 / (2 * ((4 : ℕ) : ℝ)) < angularDev θk θ := by norm_num; linarith
          have hgt2 : 1 / ((4 : ℕ) : ℝ) < angularDev θk θ := by norm_num; linarith
          rw [orientKernel_def, bellKernel_def, ite_eq_right (fun h => hgt1.not_ge h.2),
            ite_eq_right (fun h => hgt2.not_ge h.2)]
        · exact (hveryfar θ hgt.le).symm
      exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hzero.symm
    · have hmem : {θ : ℝ | 540 < |θ - θk|} ∈ 𝓝 θ₀ :=
        isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
          |>.mem_nhds hB
      have hzero : (fun θ : ℝ => (0 : ℝ)) =ᶠ[𝓝 θ₀] orientKernel θk := by
        filter_upwards [hmem] with θ hθ
        exact (hveryfar θ hθ.le).symm
      exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hzero.symm

/-- At `d = 0`, `literalBellKernel n 0` evaluates to `0` because `0 < 0` is false. -/
@[simp]
theorem literalBellKernel_zero (n : ℕ) : literalBellKernel n 0 = 0 := by
  rw [literalBellKernel_def]
  simp

/-- For `0 < n`, `literalBellKernel n d → 1` as `d → 0⁺`, exhibiting a jump discontinuity from
`literalBellKernel n 0 = 0` to `1`. -/
theorem tendsto_literalBellKernel_nhdsGT_zero {n : ℕ} (hn : 0 < n) :
    Tendsto (literalBellKernel n) (𝓝[>] 0) (𝓝 1) := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hhalf_pos : 0 < 1 / (2 * (n : ℝ)) := by positivity
  have ht : Tendsto (fun d : ℝ => 1 - 2 * (n : ℝ) ^ 2 * d ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun d : ℝ => 1 - 2 * (n : ℝ) ^ 2 * d ^ 2) := by fun_prop
    have hlim :=
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using hlim
  refine ht.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hhalf_pos] with d hd
  rw [literalBellKernel_def, ite_eq_left ⟨hd.1, hd.2.le⟩]

/-- At every pair of legal discrete orientations `j, k : Fin 4`, `literalOrientKernel` vanishes
identically. -/
theorem literalOrientKernel_orientDeg_eq_zero (j k : Fin 4) :
    literalOrientKernel (orientDeg j) (orientDeg k) = 0 := by
  rw [literalOrientKernel_def]
  by_cases hjk : j = k
  · subst hjk
    rw [angularDev_orientDeg_self, literalBellKernel_zero]
  · have hdev := (angularDev_orientDeg_ne hjk).2
    have hgt1 : 1 / (2 * ((4 : ℕ) : ℝ)) < angularDev (orientDeg j) (orientDeg k) := by
      norm_num; linarith
    rcases eq_or_lt_of_le hdev with heq | hgt2
    · rw [← heq, literalBellKernel_def, ite_eq_right (fun h => by norm_num at h),
        ite_eq_left (by norm_num)]
      norm_num
    · have hgt2' : 1 / ((4 : ℕ) : ℝ) < angularDev (orientDeg j) (orientDeg k) := by
        norm_num; linarith
      rw [literalBellKernel_def, ite_eq_right (fun h => hgt1.not_ge h.2),
        ite_eq_right (fun h => hgt2'.not_ge h.2)]

end BellKernel

/-! ### 3. Softmax Orientation Probability `B_z` -/

section SoftmaxProb

/-- Softmax orientation probability `B_z(θ^k, θ)` over the four legal orientations `Fin 4`. -/
def orientProb (η : ℝ) (k : Fin 4) (θ : ℝ) : ℝ :=
  Real.exp (orientKernel (orientDeg k) θ / η) /
    ∑ j : Fin 4, Real.exp (orientKernel (orientDeg j) θ / η)

/-- Definitional equality for `ChipletPlacement.orientProb`. -/
theorem orientProb_def (η : ℝ) (k : Fin 4) (θ : ℝ) :
    orientProb η k θ =
      Real.exp (orientKernel (orientDeg k) θ / η) /
        ∑ j : Fin 4, Real.exp (orientKernel (orientDeg j) θ / η) := rfl

/-- Softmax orientation probability defined via `literalOrientKernel`. -/
def literalOrientProb (η : ℝ) (k : Fin 4) (θ : ℝ) : ℝ :=
  Real.exp (literalOrientKernel (orientDeg k) θ / η) /
    ∑ j : Fin 4, Real.exp (literalOrientKernel (orientDeg j) θ / η)

/-- Definitional equality for `ChipletPlacement.literalOrientProb`. -/
theorem literalOrientProb_def (η : ℝ) (k : Fin 4) (θ : ℝ) :
    literalOrientProb η k θ =
      Real.exp (literalOrientKernel (orientDeg k) θ / η) /
        ∑ j : Fin 4, Real.exp (literalOrientKernel (orientDeg j) θ / η) := rfl

private lemma orientProb_denom_pos (η θ : ℝ) :
    0 < ∑ j : Fin 4, Real.exp (orientKernel (orientDeg j) θ / η) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Every softmax orientation probability `orientProb η k θ` is strictly positive. -/
theorem orientProb_pos (η : ℝ) (k : Fin 4) (θ : ℝ) : 0 < orientProb η k θ :=
  div_pos (Real.exp_pos _) (orientProb_denom_pos η θ)

/-- The four softmax orientation probabilities `orientProb η k θ` sum to `1`. -/
@[simp]
theorem sum_orientProb_eq_one (η θ : ℝ) :
    ∑ k : Fin 4, orientProb η k θ = 1 := by
  simp only [orientProb_def, ← Finset.sum_div]
  exact div_self (orientProb_denom_pos η θ).ne'

/-- Every softmax orientation probability `orientProb η k θ` is strictly less than `1`. -/
theorem orientProb_lt_one (η : ℝ) (k : Fin 4) (θ : ℝ) : orientProb η k θ < 1 := by
  have hden : Real.exp (orientKernel (orientDeg k) θ / η) <
      ∑ j : Fin 4, Real.exp (orientKernel (orientDeg j) θ / η) := by
    have hk : k ∈ (Finset.univ : Finset (Fin 4)) := Finset.mem_univ k
    have hother : ∃ j ∈ (Finset.univ : Finset (Fin 4)), j ≠ k := by
      fin_cases k
      · exact ⟨1, Finset.mem_univ _, by decide⟩
      · exact ⟨0, Finset.mem_univ _, by decide⟩
      · exact ⟨0, Finset.mem_univ _, by decide⟩
      · exact ⟨0, Finset.mem_univ _, by decide⟩
    rcases hother with ⟨j0, hj0, hjk⟩
    have hk_eq := Finset.add_sum_erase (Finset.univ : Finset (Fin 4))
      (fun j => Real.exp (orientKernel (orientDeg j) θ / η)) hk
    have hj_le : Real.exp (orientKernel (orientDeg j0) θ / η) ≤
        ∑ x ∈ Finset.univ.erase k, Real.exp (orientKernel (orientDeg x) θ / η) :=
      Finset.single_le_sum (f := fun j => Real.exp (orientKernel (orientDeg j) θ / η))
        (fun j _ => (Real.exp_pos _).le) (Finset.mem_erase.mpr ⟨hjk, hj0⟩)
    have hpos_j0 : 0 < Real.exp (orientKernel (orientDeg j0) θ / η) := Real.exp_pos _
    linarith
  rw [orientProb_def]
  exact (div_lt_one (orientProb_denom_pos η θ)).mpr hden

/-- For every sharpness parameter `η : ℝ`, `θ ↦ orientProb η k θ` is differentiable on all
of `ℝ`. -/
theorem differentiable_orientProb (η : ℝ) (k : Fin 4) :
    Differentiable ℝ (orientProb η k) := by
  have hterm : ∀ j : Fin 4,
      Differentiable ℝ (fun θ => Real.exp (orientKernel (orientDeg j) θ / η)) :=
    fun j => ((differentiable_orientKernel (orientDeg j)).div_const η).exp
  have hden : Differentiable ℝ
      (fun θ => ∑ j : Fin 4, Real.exp (orientKernel (orientDeg j) θ / η)) :=
    Differentiable.fun_sum fun j _ => hterm j
  refine Differentiable.fun_div (hterm k) hden fun θ => (orientProb_denom_pos η θ).ne'

/-- At a matching legal orientation `orientDeg k`, `orientProb η k (orientDeg k)` equals
`Real.exp (1 / η) / (Real.exp (1 / η) + 3)`. -/
theorem orientProb_orientDeg_self (η : ℝ) (k : Fin 4) :
    orientProb η k (orientDeg k) = Real.exp (1 / η) / (Real.exp (1 / η) + 3) := by
  rw [orientProb_def, orientKernel_orientDeg_self]
  have hsum : ∑ j : Fin 4, Real.exp (orientKernel (orientDeg j) (orientDeg k) / η) =
      Real.exp (1 / η) + 3 := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 4))
      (fun j => Real.exp (orientKernel (orientDeg j) (orientDeg k) / η)) (Finset.mem_univ k)
    rw [← hsplit, orientKernel_orientDeg_self]
    have hrest : ∑ j ∈ Finset.univ.erase k,
        Real.exp (orientKernel (orientDeg j) (orientDeg k) / η) = 3 := by
      have hconst : ∀ j ∈ Finset.univ.erase k,
          Real.exp (orientKernel (orientDeg j) (orientDeg k) / η) = 1 := by
        intro j hj
        rw [orientKernel_orientDeg_ne (Finset.mem_erase.mp hj).1, zero_div, Real.exp_zero]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ k)]
      norm_num
    rw [hrest]
  rw [hsum]

/-- At a mismatching legal orientation `orientDeg k` (`j ≠ k`), `orientProb η j (orientDeg k)`
equals `1 / (Real.exp (1 / η) + 3)`. -/
theorem orientProb_orientDeg_ne (η : ℝ) {j k : Fin 4} (hjk : j ≠ k) :
    orientProb η j (orientDeg k) = 1 / (Real.exp (1 / η) + 3) := by
  have hden : ∑ m : Fin 4, Real.exp (orientKernel (orientDeg m) (orientDeg k) / η) =
      Real.exp (1 / η) + 3 := by
    have hnum : orientProb η k (orientDeg k) =
        Real.exp (1 / η) /
          ∑ m : Fin 4, Real.exp (orientKernel (orientDeg m) (orientDeg k) / η) := by
      rw [orientProb_def, orientKernel_orientDeg_self]
    have hself := orientProb_orientDeg_self η k
    rw [hnum] at hself
    have hexp_ne : Real.exp (1 / η) ≠ 0 := (Real.exp_pos _).ne'
    have hdiv := mul_left_cancel₀ hexp_ne (by
      simpa only [div_eq_mul_inv] using hself)
    have hinv : (∑ m : Fin 4, Real.exp (orientKernel (orientDeg m) (orientDeg k) / η))⁻¹ =
        (Real.exp (1 / η) + 3)⁻¹ := by
      simpa only [one_div, div_eq_mul_inv] using hdiv
    exact inv_injective hinv
  rw [orientProb_def, orientKernel_orientDeg_ne hjk, zero_div, Real.exp_zero, hden]

/-- For `η > 0` and `j ≠ k`, the mismatched orientation probability is strictly smaller than the
matched orientation probability at `orientDeg k`. -/
theorem orientProb_orientDeg_lt_self {η : ℝ} (hη : 0 < η) {j k : Fin 4} (hjk : j ≠ k) :
    orientProb η j (orientDeg k) < orientProb η k (orientDeg k) := by
  rw [orientProb_orientDeg_ne η hjk, orientProb_orientDeg_self η k]
  refine div_lt_div_of_pos_right ?_ (by positivity)
  exact Real.one_lt_exp_iff.mpr (one_div_pos.mpr hη)

/-- As `η → 0⁺`, the probability assigned to the matching legal orientation `orientDeg k`
converges to `1`. -/
theorem tendsto_orientProb_self_nhdsGT_zero (k : Fin 4) :
    Tendsto (fun η => orientProb η k (orientDeg k)) (𝓝[>] 0) (𝓝 1) := by
  have hfn : (fun η => orientProb η k (orientDeg k)) =
      fun η => 1 / (1 + 3 / Real.exp (1 / η)) := by
    ext η
    rw [orientProb_orientDeg_self]
    have hexp : Real.exp (1 / η) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hexp]
  rw [hfn]
  have hexp_top : Tendsto (fun η : ℝ => Real.exp (1 / η)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun η : ℝ => η⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    exact (Real.tendsto_exp_atTop.comp hinv).congr fun η => by simp [one_div]
  have hdiv0 : Tendsto (fun η : ℝ => 3 / Real.exp (1 / η)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hexp_top
  have hden : Tendsto (fun η : ℝ => 1 + 3 / Real.exp (1 / η)) (𝓝[>] 0) (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hdiv0
  have hlim : Tendsto (fun η : ℝ => (1 : ℝ) / (1 + 3 / Real.exp (1 / η)))
      (𝓝[>] 0) (𝓝 ((1 : ℝ) / (1 + 0))) :=
    tendsto_const_nhds.div hden (by norm_num)
  simpa using hlim

/-- As `η → 0⁺`, the probability assigned to any mismatching legal orientation `j ≠ k` at
`orientDeg k` converges to `0`. -/
theorem tendsto_orientProb_ne_nhdsGT_zero {j k : Fin 4} (hjk : j ≠ k) :
    Tendsto (fun η => orientProb η j (orientDeg k)) (𝓝[>] 0) (𝓝 0) := by
  have hfn : (fun η => orientProb η j (orientDeg k)) =
      fun η => 1 / (Real.exp (1 / η) + 3) := by
    ext η
    exact orientProb_orientDeg_ne η hjk
  rw [hfn]
  have hexp_top : Tendsto (fun η : ℝ => Real.exp (1 / η)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun η : ℝ => η⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    exact (Real.tendsto_exp_atTop.comp hinv).congr fun η => by simp [one_div]
  have hden_top : Tendsto (fun η : ℝ => Real.exp (1 / η) + 3) (𝓝[>] 0) atTop :=
    hexp_top.atTop_add tendsto_const_nhds
  exact tendsto_const_nhds.div_atTop hden_top

/-- As `η → ∞`, `orientProb η k θ` converges to the uniform distribution `1 / 4` for every
`k : Fin 4` and `θ : ℝ`. -/
theorem tendsto_orientProb_atTop (k : Fin 4) (θ : ℝ) :
    Tendsto (fun η => orientProb η k θ) atTop (𝓝 (1 / 4)) := by
  have hterm : ∀ j : Fin 4,
      Tendsto (fun η => Real.exp (orientKernel (orientDeg j) θ / η)) atTop (𝓝 1) := by
    intro j
    have hdiv : Tendsto (fun η => orientKernel (orientDeg j) θ / η) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hexp : Tendsto (fun η => Real.exp (orientKernel (orientDeg j) θ / η)) atTop
        (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.continuousAt).tendsto.comp hdiv
    simpa [Real.exp_zero] using hexp
  have hsum : Tendsto (fun η => ∑ j : Fin 4, Real.exp (orientKernel (orientDeg j) θ / η))
      atTop (𝓝 4) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun j _ => hterm j
  have hq : Tendsto (fun η => Real.exp (orientKernel (orientDeg k) θ / η) /
      ∑ j : Fin 4, Real.exp (orientKernel (orientDeg j) θ / η)) atTop (𝓝 (1 / 4)) :=
    (hterm k).div hsum (by norm_num)
  simpa [orientProb_def] using hq

/-- At every legal orientation `orientDeg k`, `literalOrientProb η j (orientDeg k)` equals `1 / 4`
identically for all `η : ℝ` and all `j, k : Fin 4`, remaining uniform rather than concentrating on
`k` as `η → 0⁺`. -/
theorem literalOrientProb_orientDeg_eq_quarter (η : ℝ) (j k : Fin 4) :
    literalOrientProb η j (orientDeg k) = 1 / 4 := by
  rw [literalOrientProb_def, literalOrientKernel_orientDeg_eq_zero]
  simp only [literalOrientKernel_orientDeg_eq_zero, zero_div, Real.exp_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_num

end SoftmaxProb

/-! ### 4. Projected Wirelength `WL'` and Projected Density `D_b'` -/

section ProjectedObjectives

/-- Smooth orientation-aware projected half-perimeter wirelength for a two-pin connection. -/
def projectedNetWL (η θ₁ θ₂ : ℝ) (hpwl : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ k : Fin 4, ∑ ℓ : Fin 4, orientProb η k θ₁ * orientProb η ℓ θ₂ * hpwl k ℓ

/-- Definitional equality for `ChipletPlacement.projectedNetWL`. -/
theorem projectedNetWL_def (η θ₁ θ₂ : ℝ) (hpwl : Fin 4 → Fin 4 → ℝ) :
    projectedNetWL η θ₁ θ₂ hpwl =
      ∑ k : Fin 4, ∑ ℓ : Fin 4, orientProb η k θ₁ * orientProb η ℓ θ₂ * hpwl k ℓ := rfl

/-- Smooth orientation-aware projected bin density. -/
def projectedBinDensity {ι : Type*} (s : Finset ι) (η : ℝ) (θ : ι → ℝ)
    (area : ι → Fin 4 → ℝ) : ℝ :=
  ∑ i ∈ s, ∑ k : Fin 4, orientProb η k (θ i) * area i k

/-- Definitional equality for `ChipletPlacement.projectedBinDensity`. -/
theorem projectedBinDensity_def {ι : Type*} (s : Finset ι) (η : ℝ) (θ : ι → ℝ)
    (area : ι → Fin 4 → ℝ) :
    projectedBinDensity s η θ area =
      ∑ i ∈ s, ∑ k : Fin 4, orientProb η k (θ i) * area i k := rfl

/-- Projected density over an empty chiplet set is `0`. -/
@[simp]
theorem projectedBinDensity_empty {ι : Type*} (η : ℝ) (θ : ι → ℝ) (area : ι → Fin 4 → ℝ) :
    projectedBinDensity (∅ : Finset ι) η θ area = 0 := by
  simp [projectedBinDensity_def]

/-- Projected net wirelength is nonnegative whenever every discrete `hpwl k ℓ ≥ 0`. -/
theorem projectedNetWL_nonneg (η θ₁ θ₂ : ℝ) {hpwl : Fin 4 → Fin 4 → ℝ}
    (hnonneg : ∀ k ℓ : Fin 4, 0 ≤ hpwl k ℓ) :
    0 ≤ projectedNetWL η θ₁ θ₂ hpwl := by
  rw [projectedNetWL_def]
  refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun ℓ _ => ?_
  exact mul_nonneg
    (mul_nonneg (orientProb_pos η k θ₁).le (orientProb_pos η ℓ θ₂).le)
    (hnonneg k ℓ)

private lemma sum_pair_orientProb_eq_one (η θ₁ θ₂ : ℝ) :
    ∑ k : Fin 4, ∑ ℓ : Fin 4, orientProb η k θ₁ * orientProb η ℓ θ₂ = 1 := by
  simp_rw [← Finset.mul_sum, sum_orientProb_eq_one, mul_one, sum_orientProb_eq_one]

/-- Projected net wirelength is bounded above by every upper bound `M` on `hpwl k ℓ`. -/
theorem projectedNetWL_le_max (η θ₁ θ₂ : ℝ) {hpwl : Fin 4 → Fin 4 → ℝ} {M : ℝ}
    (hle : ∀ k ℓ : Fin 4, hpwl k ℓ ≤ M) :
    projectedNetWL η θ₁ θ₂ hpwl ≤ M := by
  rw [projectedNetWL_def]
  calc ∑ k : Fin 4, ∑ ℓ : Fin 4, orientProb η k θ₁ * orientProb η ℓ θ₂ * hpwl k ℓ
      ≤ ∑ k : Fin 4, ∑ ℓ : Fin 4, orientProb η k θ₁ * orientProb η ℓ θ₂ * M := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun ℓ _ => ?_
        exact mul_le_mul_of_nonneg_left (hle k ℓ)
          (mul_nonneg (orientProb_pos η k θ₁).le (orientProb_pos η ℓ θ₂).le)
    _ = (∑ k : Fin 4, ∑ ℓ : Fin 4, orientProb η k θ₁ * orientProb η ℓ θ₂) * M := by
        simp_rw [← Finset.sum_mul]
    _ = M := by
        rw [sum_pair_orientProb_eq_one, one_mul]

/-- Projected net wirelength is bounded below by every lower bound `m` on `hpwl k ℓ`. -/
theorem min_le_projectedNetWL (η θ₁ θ₂ : ℝ) {hpwl : Fin 4 → Fin 4 → ℝ} {m : ℝ}
    (hle : ∀ k ℓ : Fin 4, m ≤ hpwl k ℓ) :
    m ≤ projectedNetWL η θ₁ θ₂ hpwl := by
  rw [projectedNetWL_def]
  calc m = (∑ k : Fin 4, ∑ ℓ : Fin 4, orientProb η k θ₁ * orientProb η ℓ θ₂) * m := by
        rw [sum_pair_orientProb_eq_one, one_mul]
    _ ≤ ∑ k : Fin 4, ∑ ℓ : Fin 4, orientProb η k θ₁ * orientProb η ℓ θ₂ * hpwl k ℓ := by
        simp_rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun ℓ _ => ?_
        exact mul_le_mul_of_nonneg_left (hle k ℓ)
          (mul_nonneg (orientProb_pos η k θ₁).le (orientProb_pos η ℓ θ₂).le)

/-- At legal discrete orientations `(orientDeg k₀, orientDeg ℓ₀)`, the projected wirelength
`projectedNetWL η (orientDeg k₀) (orientDeg ℓ₀) hpwl` converges to `hpwl k₀ ℓ₀` as `η → 0⁺`. -/
theorem tendsto_projectedNetWL_nhdsGT_zero (k₀ ℓ₀ : Fin 4) (hpwl : Fin 4 → Fin 4 → ℝ) :
    Tendsto (fun η => projectedNetWL η (orientDeg k₀) (orientDeg ℓ₀) hpwl)
      (𝓝[>] 0) (𝓝 (hpwl k₀ ℓ₀)) := by
  have hterm : ∀ k ℓ : Fin 4,
      Tendsto (fun η => orientProb η k (orientDeg k₀) *
        orientProb η ℓ (orientDeg ℓ₀) * hpwl k ℓ)
        (𝓝[>] 0) (𝓝 (if k = k₀ ∧ ℓ = ℓ₀ then hpwl k₀ ℓ₀ else 0)) := by
    intro k ℓ
    by_cases hk : k = k₀
    · subst hk
      by_cases hℓ : ℓ = ℓ₀
      · subst hℓ
        have h1 := tendsto_orientProb_self_nhdsGT_zero k
        have h2 := tendsto_orientProb_self_nhdsGT_zero ℓ
        simpa using ((h1.mul h2).mul_const (hpwl k ℓ))
      · have h1 := tendsto_orientProb_self_nhdsGT_zero k
        have h2 := tendsto_orientProb_ne_nhdsGT_zero hℓ
        simpa [hℓ] using ((h1.mul h2).mul_const (hpwl k ℓ))
    · have h1 := tendsto_orientProb_ne_nhdsGT_zero hk
      have h2 : Tendsto (fun η => orientProb η ℓ (orientDeg ℓ₀)) (𝓝[>] 0)
          (𝓝 (if ℓ = ℓ₀ then 1 else 0)) := by
        by_cases hℓ : ℓ = ℓ₀
        · subst hℓ; simpa using tendsto_orientProb_self_nhdsGT_zero ℓ
        · simpa [hℓ] using tendsto_orientProb_ne_nhdsGT_zero hℓ
      simpa [hk] using ((h1.mul h2).mul_const (hpwl k ℓ))
  have hsum : Tendsto
      (fun η => ∑ k : Fin 4, ∑ ℓ : Fin 4,
        orientProb η k (orientDeg k₀) * orientProb η ℓ (orientDeg ℓ₀) * hpwl k ℓ)
      (𝓝[>] 0)
      (𝓝 (∑ k : Fin 4, ∑ ℓ : Fin 4, if k = k₀ ∧ ℓ = ℓ₀ then hpwl k₀ ℓ₀ else 0)) :=
    tendsto_finsetSum Finset.univ fun k _ =>
      tendsto_finsetSum Finset.univ fun ℓ _ => hterm k ℓ
  have heval : (∑ k : Fin 4, ∑ ℓ : Fin 4,
      (if k = k₀ ∧ ℓ = ℓ₀ then hpwl k₀ ℓ₀ else 0)) = hpwl k₀ ℓ₀ := by
    fin_cases k₀ <;> fin_cases ℓ₀ <;> simp [Fin.sum_univ_four]
  simpa [projectedNetWL_def, heval] using hsum

/-- At discrete legal orientations `θ i = orientDeg (o i)`, the projected bin density
`projectedBinDensity s η (fun i => orientDeg (o i)) area` converges to `∑ i ∈ s, area i (o i)`
as `η → 0⁺`. -/
theorem tendsto_projectedBinDensity_nhdsGT_zero {ι : Type*} (s : Finset ι) (o : ι → Fin 4)
    (area : ι → Fin 4 → ℝ) :
    Tendsto (fun η => projectedBinDensity s η (fun i => orientDeg (o i)) area)
      (𝓝[>] 0) (𝓝 (∑ i ∈ s, area i (o i))) := by
  have hchip : ∀ i ∈ s,
      Tendsto (fun η => ∑ k : Fin 4, orientProb η k (orientDeg (o i)) * area i k)
        (𝓝[>] 0) (𝓝 (area i (o i))) := by
    intro i _
    have hterm : ∀ k : Fin 4,
        Tendsto (fun η => orientProb η k (orientDeg (o i)) * area i k)
          (𝓝[>] 0) (𝓝 (if k = o i then area i (o i) else 0)) := by
      intro k
      by_cases hk : k = o i
      · subst hk
        simpa using (tendsto_orientProb_self_nhdsGT_zero (o i)).mul_const (area i (o i))
      · simpa [hk] using (tendsto_orientProb_ne_nhdsGT_zero hk).mul_const (area i k)
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun k _ => hterm k
    have heval : (∑ k : Fin 4, if k = o i then area i (o i) else 0) = area i (o i) := by
      simp
    simpa [heval] using hsum
  simpa [projectedBinDensity_def] using tendsto_finsetSum s hchip

end ProjectedObjectives

end ChipletPlacement

end

end
