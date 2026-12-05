module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyad AlSharawi, Jose S. Cánovas,
   "Increasing delay as a strategy to prove stability", arXiv:2505.11372v2,
   https://arxiv.org/abs/2505.11372, DOI: https://doi.org/10.1080/10236198.2025.2508263.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.DifferenceEquation.DelayExpansion
public import PaperLib.Dynamics.DifferenceEquation.MixedMonotoneDelay
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Delay Expansion Strategy, Spurious Fixed Points, and Monotonicity Invariance

This module formalizes Section 2 of Ziyad AlSharawi and Jose S. Cánovas,
*Increasing delay as a strategy to prove stability* (`arXiv:2505.11372v2`), in Lean under standard
Lean axioms on top of `PaperLib.Dynamics.DifferenceEquation.DelayExpansion` and
`PaperLib.Dynamics.DifferenceEquation.MixedMonotoneDelay`:

1. **General expansion recurrence and fixed-point preservation**: connects lag-ordered solutions
   `Dynamics.IsLagDelaySolution F₀ x` and `Dynamics.IsLagDelaySolution (delayExpandPadded F₀ m) y`,
   establishes constant-history fixed-point preservation (`delayExpand_const_preserving`), embeds
   every solution of `F₀` into every expanded equation
   (`isLagDelaySolution_delayExpandPadded_of_isLagDelaySolution`), and relates initial-condition
   calibration (`lagDelayOrbit_delayExpandPadded_calibrated`).
2. **Nonlinear example creating spurious fixed points**: defines `spuriousFixedPtExampleOp`,
   derives its one-step delay expansion `delayExpand_spuriousFixedPtExampleOp_one`, proves
   existence and uniqueness of its nonnegative fixed point $\bar{x}_1 \in (2.508, 2.510)$
   (`existsUnique_scalarFixedPt_spuriousFixedPtExampleOp`), and constructs the positive spurious
   fixed point $\bar{x}_2 \in (1.236, 1.238)$ of the first expansion
   (`exists_spuriousScalarFixedPt_spuriousFixedPtExampleOp`).
3. **Failure of the converse for solutions and fixed points**: gives both a constant positive
   spurious equilibrium trajectory and a nonconstant positive initial-condition trajectory solving
   `delayExpandPadded spuriousFixedPtExampleOp 1` that do not solve `spuriousFixedPtExampleOp`.
4. **Invariance of fixed points under first-argument monotonicity**: proves fixed-point equivalence
   between $F_m$, $F_{m+1}$, and $F_0$ both on the whole order (`Monotone` / `StrictMono`) and on
   any invariant subset $V$ (`MonotoneOn` / `StrictMonoOn`), including `Set.Ici 0`.

## Main declarations

- `Papers.«arxiv-2505.11372».delayExpand_const_preserving`,
  `Papers.«arxiv-2505.11372».isLagDelaySolution_delayExpandPadded_of_isLagDelaySolution`,
  `Papers.«arxiv-2505.11372».lagDelayOrbit_delayExpandPadded_calibrated`.
- `Papers.«arxiv-2505.11372».spuriousFixedPtExampleOp`,
  `Papers.«arxiv-2505.11372».delayExpand_spuriousFixedPtExampleOp_one`,
  `Papers.«arxiv-2505.11372».existsUnique_scalarFixedPt_spuriousFixedPtExampleOp`,
  `Papers.«arxiv-2505.11372».exists_spuriousScalarFixedPt_spuriousFixedPtExampleOp`.
- `Papers.«arxiv-2505.11372».exists_const_positive_solution_delayExpandPadded_not_solution`,
  `Papers.«arxiv-2505.11372».exists_nonconst_positive_solution_delayExpandPadded_not_solution`,
  `Papers.«arxiv-2505.11372».exists_positive_spuriousScalarFixedPt`.
- `Papers.«arxiv-2505.11372».isScalarFixedPt_delayExpand_succ_iff_on`,
  `Papers.«arxiv-2505.11372».isScalarFixedPt_delayExpand_succ_iff_on_strictMonoOn`,
  `Papers.«arxiv-2505.11372».isScalarFixedPt_delayExpand_succ_iff_of_monotone`,
  `Papers.«arxiv-2505.11372».isScalarFixedPt_delayExpand_succ_iff_of_strictMono`.

## Source correspondence

Corresponds to `DelayAndStabilityV4RevisedV2.tex`, Section 2: Eqs. (1.1)–(1.2), Eqs. (2.1)–(2.3),
Proposition 2.1, and Proposition 2.2.
-/

@[expose] public section

namespace Papers.arxiv_2505_11372

/-! ### 1. General expansion recurrence, fixed-point preservation, and solution embedding -/

section GeneralExpansion

variable {α : Type*} {k : ℕ}

/-- One-step delay expansion evaluated at a padded `(k + 2)`-tuple `u`: the newest coordinate `u 0`
is skipped and `F₀` is applied to `(F₀ (u₁, ..., u_{k+1}), u₁, ..., u_k)`. -/
theorem delayExpandPadded_one_apply (F₀ : (Fin (k + 1) → α) → α) (u : Fin (k + 1 + 1) → α) :
    Dynamics.delayExpandPadded F₀ 1 u =
      F₀ (Fin.cons (F₀ (fun j : Fin (k + 1) ↦ u ⟨1 + j.1, by omega⟩))
        (fun j : Fin k ↦ u ⟨1 + j.1, by omega⟩)) := by
  rw [Dynamics.delayExpandPadded_apply, Dynamics.delayExpand_one]; rfl

/-- Constant-history preservation of scalar fixed points along delay expansions: whenever `x` is a
scalar fixed point of `F₀`, `F_{m+1}(x, ..., x) = F_m(F₀(x, ..., x), x, ..., x)` and
`F_m(x, ..., x) = x` for every `m : ℕ`. -/
theorem delayExpand_const_preserving {F₀ : (Fin (k + 1) → α) → α} {x : α}
    (hx : Dynamics.IsScalarFixedPt F₀ x) (m : ℕ) :
    Dynamics.delayExpand F₀ (m + 1) (fun _ ↦ x) =
      Dynamics.delayExpand F₀ m (Fin.cons (F₀ (fun _ ↦ x)) (fun _ ↦ x)) ∧
    Dynamics.delayExpand F₀ m (fun _ ↦ x) = x :=
  ⟨Dynamics.delayExpand_const_succ F₀ m x,
    Dynamics.isScalarFixedPt_delayExpand_of_isScalarFixedPt hx m⟩

/-- Every scalar fixed point of `F₀` is also a scalar fixed point of `delayExpandPadded F₀ m` for
every `m : ℕ`. -/
theorem isScalarFixedPt_delayExpandPadded_of_isScalarFixedPt {F₀ : (Fin (k + 1) → α) → α} {x : α}
    (hx : Dynamics.IsScalarFixedPt F₀ x) (m : ℕ) :
    Dynamics.IsScalarFixedPt (Dynamics.delayExpandPadded F₀ m) x :=
  (Dynamics.isScalarFixedPt_delayExpandPadded_iff F₀ m x).mpr
    (Dynamics.isScalarFixedPt_delayExpand_of_isScalarFixedPt hx m)

/-- Every lag-ordered solution `x : ℕ → α` of `F₀` is also a lag-ordered solution of the
expanded operator `delayExpandPadded F₀ m` for every `m : ℕ`. -/
theorem isLagDelaySolution_delayExpandPadded_of_isLagDelaySolution
    {F₀ : (Fin (k + 1) → α) → α} {x : ℕ → α} (hx : Dynamics.IsLagDelaySolution F₀ x) (m : ℕ) :
    Dynamics.IsLagDelaySolution (Dynamics.delayExpandPadded F₀ m) x := by
  intro n
  have h := Dynamics.delayExpandPadded_solution_of_rec
    (fun r ↦ by simpa only [Nat.add_sub_cancel] using hx r) m n
  rw [h]; congr 1; ext i; congr 2; omega

/-- Calibrating the `(k + 1 + m)`-element initial history of `delayExpandPadded F₀ m` to the first
`k + 1 + m` terms of `lagDelayOrbit F₀ init₀` reproduces the exact same trajectory. -/
theorem lagDelayOrbit_delayExpandPadded_calibrated (F₀ : (Fin (k + 1) → α) → α) (m : ℕ)
    (init₀ : Fin (k + 1) → α) :
    Dynamics.lagDelayOrbit (Dynamics.delayExpandPadded F₀ m)
        (fun i : Fin (k + 1 + m) ↦ Dynamics.lagDelayOrbit F₀ init₀ (k + m - i.1)) =
      Dynamics.lagDelayOrbit F₀ init₀ := by
  have hsol :
      Dynamics.IsLagDelaySolution (Dynamics.delayExpandPadded F₀ m)
        (Dynamics.lagDelayOrbit F₀ init₀) :=
    isLagDelaySolution_delayExpandPadded_of_isLagDelaySolution
      (Dynamics.isLagDelaySolution_lagDelayOrbit F₀ init₀) m
  have hfn :
      (fun i : Fin (k + 1 + m) ↦ Dynamics.lagDelayOrbit F₀ init₀ (k + 1 + m - 1 - i.1)) =
        fun i : Fin (k + 1 + m) ↦ Dynamics.lagDelayOrbit F₀ init₀ (k + m - i.1) :=
    funext fun i ↦ by congr 1; omega
  rw [← hfn]; exact (Dynamics.eq_lagDelayOrbit_of_isLagDelaySolution hsol).symm

end GeneralExpansion

/-! ### 2. Nonlinear example creating spurious fixed points -/

section SpuriousFixedPointExample

/-- Two-delay nonlinear step operator $F_0(x_n, x_{n-1}) = x_{n-1} \exp(2 - x_n) + 1$
(`u 0 = x_n`, `u 1 = x_{n-1}`). -/
noncomputable def spuriousFixedPtExampleOp (u : Fin 2 → ℝ) : ℝ :=
  u 1 * Real.exp (2 - u 0) + 1

/-- Definitional equality for `spuriousFixedPtExampleOp`. -/
theorem spuriousFixedPtExampleOp_def (u : Fin 2 → ℝ) :
    spuriousFixedPtExampleOp u = u 1 * Real.exp (2 - u 0) + 1 := rfl

/-- Evaluation formula for `spuriousFixedPtExampleOp`. -/
@[simp, grind =] theorem spuriousFixedPtExampleOp_apply (u : Fin 2 → ℝ) :
    spuriousFixedPtExampleOp u = u 1 * Real.exp (2 - u 0) + 1 := rfl

/-- `spuriousFixedPtExampleOp` maps the nonnegative quadrant `[0, ∞)^2` into `[0, ∞)`. -/
theorem spuriousFixedPtExampleOp_mapsTo_nonneg :
    Set.MapsTo spuriousFixedPtExampleOp (Set.univ.pi fun _ : Fin 2 ↦ Set.Ici (0 : ℝ))
      (Set.Ici 0) := by
  intro u hu
  have hexp : 0 ≤ u 1 * Real.exp (2 - u 0) := mul_nonneg (hu 1 trivial) (Real.exp_pos _).le
  change 0 ≤ spuriousFixedPtExampleOp u; rw [spuriousFixedPtExampleOp_apply]; linarith

/-- Explicit formula for the one-step delay expansion `delayExpand spuriousFixedPtExampleOp 1`. -/
theorem delayExpand_spuriousFixedPtExampleOp_one (u : Fin 2 → ℝ) :
    Dynamics.delayExpand spuriousFixedPtExampleOp 1 u =
      u 0 * Real.exp (2 - (u 1 * Real.exp (2 - u 0) + 1)) + 1 := by
  rw [Dynamics.delayExpand_one]; simp [spuriousFixedPtExampleOp_apply, Fin.init]

/-- Constant-history formula for `delayExpand spuriousFixedPtExampleOp 1`. -/
theorem delayExpand_spuriousFixedPtExampleOp_one_const (x : ℝ) :
    Dynamics.delayExpand spuriousFixedPtExampleOp 1 (fun _ ↦ x) =
      x * Real.exp (2 - (x * Real.exp (2 - x) + 1)) + 1 :=
  delayExpand_spuriousFixedPtExampleOp_one (fun _ ↦ x)

private noncomputable def taylorExp7 (t : ℝ) : ℝ :=
  1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 + t ^ 6 / 720

private lemma abs_exp_sub_taylorExp7_le {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - taylorExp7 t| ≤ 1 / 4410 := by
  have hb := Real.exp_bound (x := t) ht (n := 7) (by omega)
  have hsum : (∑ m ∈ Finset.range 7, t ^ m / m.factorial) = taylorExp7 t := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial]
    norm_num [taylorExp7]
  have hpow : |t| ^ 7 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
  norm_num [Nat.factorial] at hb
  rw [hsum] at hb
  exact hb.trans (by linarith)

private lemma taylorExp7_sub_le_exp {t : ℝ} (ht : |t| ≤ 1) :
    taylorExp7 t - 1 / 4410 ≤ Real.exp t := by
  linarith [(abs_sub_le_iff.mp (abs_exp_sub_taylorExp7_le ht)).2]

private lemma exp_le_taylorExp7_add {t : ℝ} (ht : |t| ≤ 1) :
    Real.exp t ≤ taylorExp7 t + 1 / 4410 := by
  linarith [(abs_sub_le_iff.mp (abs_exp_sub_taylorExp7_le ht)).1]

private noncomputable def gapF0 (x : ℝ) : ℝ := x * Real.exp (2 - x) + 1 - x

private noncomputable def gapF1 (x : ℝ) : ℝ :=
  x * Real.exp (2 - (x * Real.exp (2 - x) + 1)) + 1 - x

private lemma gapF0_pos_of_Icc_zero_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 < gapF0 x := by
  by_cases h1 : x = 1
  · subst h1; simp only [gapF0]; norm_num; exact Real.exp_pos 1
  · have hxlt : x < 1 := lt_of_le_of_ne hx1 h1
    have hmul : 0 ≤ x * Real.exp (2 - x) := mul_nonneg hx0 (Real.exp_pos _).le
    rw [gapF0]; linarith

private lemma gapF0_strictAntiOn_Ici_one : StrictAntiOn gapF0 (Set.Ici (1 : ℝ)) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := hx
  have hexp : y - x + 1 < Real.exp (y - x) := Real.add_one_lt_exp (sub_ne_zero.mpr hxy.ne')
  have hmul : x * (y - x + 1) < x * Real.exp (y - x) :=
    mul_lt_mul_of_pos_left hexp (lt_of_lt_of_le zero_lt_one hx1)
  have hpoly : 0 ≤ (x - 1) * (y - x) := mul_nonneg (sub_nonneg.mpr hx1) (sub_pos.mpr hxy).le
  have hy_lt : y < x * Real.exp (y - x) := by linarith
  have hterm : y * Real.exp (2 - y) < x * Real.exp (2 - x) := by
    calc y * Real.exp (2 - y)
        < (x * Real.exp (y - x)) * Real.exp (2 - y) :=
            mul_lt_mul_of_pos_right hy_lt (Real.exp_pos _)
      _ = x * (Real.exp (y - x) * Real.exp (2 - y)) := mul_assoc _ _ _
      _ = x * Real.exp ((y - x) + (2 - y)) := by rw [← Real.exp_add]
      _ = x * Real.exp (2 - x) := by congr 2; ring
  rw [gapF0, gapF0]; linarith

private lemma gapF0_lower_val_pos : 0 < gapF0 ((2508 : ℝ) / 1000) := by
  have hle := taylorExp7_sub_le_exp (by norm_num : |(2 : ℝ) - 2508 / 1000| ≤ 1)
  have hnum : 0 < ((2508 : ℝ) / 1000) * (taylorExp7 (2 - 2508 / 1000) - 1 / 4410) +
      1 - 2508 / 1000 := by norm_num [taylorExp7]
  rw [gapF0]; nlinarith

private lemma gapF0_upper_val_neg : gapF0 ((2510 : ℝ) / 1000) < 0 := by
  have hle := exp_le_taylorExp7_add (by norm_num : |(2 : ℝ) - 2510 / 1000| ≤ 1)
  have hnum : ((2510 : ℝ) / 1000) * (taylorExp7 (2 - 2510 / 1000) + 1 / 4410) +
      1 - 2510 / 1000 < 0 := by norm_num [taylorExp7]
  rw [gapF0]; nlinarith

/-- Any nonnegative scalar fixed point of `spuriousFixedPtExampleOp` lies in the open interval
`(2.508, 2.510)`. -/
theorem scalarFixedPt_spuriousFixedPtExampleOp_mem_Ioo {x : ℝ} (hx0 : 0 ≤ x)
    (hx : Dynamics.IsScalarFixedPt spuriousFixedPtExampleOp x) :
    x ∈ Set.Ioo ((2508 : ℝ) / 1000) (2510 / 1000) := by
  have hgap : gapF0 x = 0 := by
    rw [gapF0, sub_eq_zero]; exact (Dynamics.isScalarFixedPt_iff.mp hx)
  have hx1 : 1 ≤ x := by
    by_contra hlt; push Not at hlt
    exact (gapF0_pos_of_Icc_zero_one hx0 hlt.le).ne' hgap
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact gapF0_lower_val_pos.ne' hgap
    · have hanti := gapF0_strictAntiOn_Ici_one hx1 (by norm_num) hlt
      linarith [gapF0_lower_val_pos]
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact gapF0_upper_val_neg.ne hgap
    · have hanti := gapF0_strictAntiOn_Ici_one (by norm_num) hx1 hlt
      linarith [gapF0_upper_val_neg]

/-- `spuriousFixedPtExampleOp` has a unique nonnegative scalar fixed point $\bar{x}_1$
($\bar{x}_1 \approx 2.509$). -/
theorem existsUnique_scalarFixedPt_spuriousFixedPtExampleOp :
    ∃! x : ℝ, 0 ≤ x ∧ Dynamics.IsScalarFixedPt spuriousFixedPtExampleOp x := by
  have hcont : ContinuousOn gapF0 (Set.Icc ((2508 : ℝ) / 1000) (2510 / 1000)) :=
    (by unfold gapF0; fun_prop : Continuous gapF0).continuousOn
  have hivt := intermediate_value_Icc' (by norm_num : ((2508 : ℝ) / 1000) ≤ 2510 / 1000) hcont
  obtain ⟨x, hxIcc, hxgap⟩ := hivt ⟨gapF0_upper_val_neg.le, gapF0_lower_val_pos.le⟩
  have hx0 : 0 ≤ x := le_trans (by norm_num) hxIcc.1
  have hfix : Dynamics.IsScalarFixedPt spuriousFixedPtExampleOp x := by
    rw [Dynamics.isScalarFixedPt_iff, spuriousFixedPtExampleOp_apply]; exact sub_eq_zero.mp hxgap
  refine ⟨x, ⟨hx0, hfix⟩, fun y ⟨hy0, hyfix⟩ ↦ ?_⟩
  have hx1 : 1 ≤ x :=
    (scalarFixedPt_spuriousFixedPtExampleOp_mem_Ioo hx0 hfix).1.le.trans' (by norm_num)
  have hy1 : 1 ≤ y :=
    (scalarFixedPt_spuriousFixedPtExampleOp_mem_Ioo hy0 hyfix).1.le.trans' (by norm_num)
  have hygap : gapF0 y = 0 := by
    rw [gapF0, sub_eq_zero]; exact Dynamics.isScalarFixedPt_iff.mp hyfix
  exact gapF0_strictAntiOn_Ici_one.injOn hy1 hx1 (hygap.trans hxgap.symm)

private lemma gapF1_lower_val_pos : 0 < gapF1 ((1236 : ℝ) / 1000) := by
  have he1 := exp_le_taylorExp7_add (by norm_num : |(2 : ℝ) - 1236 / 1000| ≤ 1)
  have hnum1 : (1236 : ℝ) / 1000 * (taylorExp7 (2 - 1236 / 1000) + 1 / 4410) +
      1 < 3654 / 1000 := by norm_num [taylorExp7]
  have harg : (-1654 : ℝ) / 1000 <
      2 - ((1236 : ℝ) / 1000 * Real.exp (2 - 1236 / 1000) + 1) := by nlinarith
  have hexp_split : Real.exp ((-1654 : ℝ) / 1000) = Real.exp (-1) * Real.exp (-654 / 1000) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have he2 := taylorExp7_sub_le_exp (by norm_num : |(-654 : ℝ) / 1000| ≤ 1)
  have hprod : 0.36787944116 * (taylorExp7 (-654 / 1000) - 1 / 4410) <
      Real.exp (2 - ((1236 : ℝ) / 1000 * Real.exp (2 - 1236 / 1000) + 1)) := by
    calc 0.36787944116 * (taylorExp7 (-654 / 1000) - 1 / 4410)
        ≤ 0.36787944116 * Real.exp (-654 / 1000) := mul_le_mul_of_nonneg_left he2 (by norm_num)
      _ < Real.exp (-1) * Real.exp (-654 / 1000) :=
          mul_lt_mul_of_pos_right Real.exp_neg_one_gt_d9 (Real.exp_pos _)
      _ = Real.exp (-1654 / 1000) := hexp_split.symm
      _ < Real.exp (2 - ((1236 : ℝ) / 1000 * Real.exp (2 - 1236 / 1000) + 1)) :=
          Real.exp_lt_exp.mpr harg
  have hnum2 : 0 < (1236 : ℝ) / 1000 *
      (0.36787944116 * (taylorExp7 (-654 / 1000) - 1 / 4410)) + 1 - 1236 / 1000 := by
    norm_num [taylorExp7]
  rw [gapF1]; nlinarith

private lemma gapF1_upper_val_neg : gapF1 ((1238 : ℝ) / 1000) < 0 := by
  have he1 := taylorExp7_sub_le_exp (by norm_num : |(2 : ℝ) - 1238 / 1000| ≤ 1)
  have hnum1 : (3652 : ℝ) / 1000 <
      (1238 : ℝ) / 1000 * (taylorExp7 (2 - 1238 / 1000) - 1 / 4410) + 1 := by
    norm_num [taylorExp7]
  have harg : 2 - ((1238 : ℝ) / 1000 * Real.exp (2 - 1238 / 1000) + 1) <
      -1652 / 1000 := by nlinarith
  have hexp_split : Real.exp ((-1652 : ℝ) / 1000) = Real.exp (-1) * Real.exp (-652 / 1000) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have he2 := exp_le_taylorExp7_add (by norm_num : |(-652 : ℝ) / 1000| ≤ 1)
  have hprod : Real.exp (2 - ((1238 : ℝ) / 1000 * Real.exp (2 - 1238 / 1000) + 1)) <
      0.3678794412 * (taylorExp7 (-652 / 1000) + 1 / 4410) := by
    calc Real.exp (2 - ((1238 : ℝ) / 1000 * Real.exp (2 - 1238 / 1000) + 1))
        < Real.exp (-1652 / 1000) := Real.exp_lt_exp.mpr harg
      _ = Real.exp (-1) * Real.exp (-652 / 1000) := hexp_split
      _ ≤ Real.exp (-1) * (taylorExp7 (-652 / 1000) + 1 / 4410) :=
          mul_le_mul_of_nonneg_left he2 (Real.exp_pos _).le
      _ < 0.3678794412 * (taylorExp7 (-652 / 1000) + 1 / 4410) :=
          mul_lt_mul_of_pos_right Real.exp_neg_one_lt_d9 (by norm_num [taylorExp7])
  have hnum2 : (1238 : ℝ) / 1000 * (0.3678794412 * (taylorExp7 (-652 / 1000) + 1 / 4410)) +
      1 - 1238 / 1000 < 0 := by norm_num [taylorExp7]
  rw [gapF1]; nlinarith

/-- There exists a positive spurious scalar fixed point $\bar{x}_2 \in (1.236, 1.238)$ of the
one-step expansion `delayExpand spuriousFixedPtExampleOp 1` that is not a scalar fixed point of
`spuriousFixedPtExampleOp`. -/
theorem exists_spuriousScalarFixedPt_spuriousFixedPtExampleOp :
    ∃ x : ℝ, x ∈ Set.Ioo ((1236 : ℝ) / 1000) (1238 / 1000) ∧
      Dynamics.IsScalarFixedPt (Dynamics.delayExpand spuriousFixedPtExampleOp 1) x ∧
      ¬ Dynamics.IsScalarFixedPt spuriousFixedPtExampleOp x := by
  have hcont : ContinuousOn gapF1 (Set.Icc ((1236 : ℝ) / 1000) (1238 / 1000)) :=
    (by unfold gapF1; fun_prop : Continuous gapF1).continuousOn
  have hivt := intermediate_value_Icc' (by norm_num : ((1236 : ℝ) / 1000) ≤ 1238 / 1000) hcont
  obtain ⟨x, hxIcc, hxgap⟩ := hivt ⟨gapF1_upper_val_neg.le, gapF1_lower_val_pos.le⟩
  have hx_ne_lo : x ≠ 1236 / 1000 := fun h ↦ by
    rw [h] at hxgap; exact gapF1_lower_val_pos.ne' hxgap
  have hx_ne_hi : x ≠ 1238 / 1000 := fun h ↦ by
    rw [h] at hxgap; exact gapF1_upper_val_neg.ne hxgap
  have hxIoo : x ∈ Set.Ioo ((1236 : ℝ) / 1000) (1238 / 1000) :=
    ⟨lt_of_le_of_ne hxIcc.1 hx_ne_lo.symm, lt_of_le_of_ne hxIcc.2 hx_ne_hi⟩
  have hfix1 : Dynamics.IsScalarFixedPt (Dynamics.delayExpand spuriousFixedPtExampleOp 1) x := by
    rw [Dynamics.isScalarFixedPt_iff, delayExpand_spuriousFixedPtExampleOp_one_const]
    exact sub_eq_zero.mp hxgap
  have hnot0 : ¬ Dynamics.IsScalarFixedPt spuriousFixedPtExampleOp x := fun h0 ↦ by
    have h0' := scalarFixedPt_spuriousFixedPtExampleOp_mem_Ioo
      (le_trans (by norm_num) hxIoo.1.le) h0
    linarith [hxIoo.2, h0'.1]
  exact ⟨x, hxIoo, hfix1, hnot0⟩

end SpuriousFixedPointExample

/-! ### 3. Failure of the converse for solutions and fixed points -/

section ConverseFailure

/-- There exist a nonnegative-cone preserving operator `F₀ : (Fin 2 → ℝ) → ℝ` and a strictly
positive constant sequence `y : ℕ → ℝ` solving `delayExpandPadded F₀ 1` that does not solve `F₀`.
-/
theorem exists_const_positive_solution_delayExpandPadded_not_solution :
    ∃ (F₀ : (Fin 2 → ℝ) → ℝ) (y : ℕ → ℝ),
      Set.MapsTo F₀ (Set.univ.pi fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) (Set.Ici 0) ∧
      (∀ n : ℕ, 0 < y n) ∧
      Dynamics.IsLagDelaySolution (Dynamics.delayExpandPadded F₀ 1) y ∧
      ¬ Dynamics.IsLagDelaySolution F₀ y := by
  obtain ⟨x, hxIoo, hfix1, hnot0⟩ := exists_spuriousScalarFixedPt_spuriousFixedPtExampleOp
  have hfix1' : Dynamics.IsScalarFixedPt
      (Dynamics.delayExpandPadded spuriousFixedPtExampleOp 1) x :=
    (Dynamics.isScalarFixedPt_delayExpandPadded_iff spuriousFixedPtExampleOp 1 x).mpr hfix1
  refine ⟨spuriousFixedPtExampleOp, fun _ ↦ x, spuriousFixedPtExampleOp_mapsTo_nonneg,
    fun _ ↦ lt_trans (by norm_num) hxIoo.1,
    Dynamics.isLagDelaySolution_const_iff.mpr hfix1', ?_⟩
  simpa only [Dynamics.isLagDelaySolution_const_iff, Dynamics.isScalarFixedPt_iff] using hnot0

/-- There exist a nonnegative-cone preserving operator `F₀ : (Fin 2 → ℝ) → ℝ` and a nonconstant
nonnegative sequence `y : ℕ → ℝ` solving `delayExpandPadded F₀ 1` that does not solve `F₀`. -/
theorem exists_nonconst_positive_solution_delayExpandPadded_not_solution :
    ∃ (F₀ : (Fin 2 → ℝ) → ℝ) (y : ℕ → ℝ),
      Set.MapsTo F₀ (Set.univ.pi fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) (Set.Ici 0) ∧
      (∀ n : ℕ, 0 ≤ y n) ∧
      y 0 ≠ y 1 ∧
      Dynamics.IsLagDelaySolution (Dynamics.delayExpandPadded F₀ 1) y ∧
      ¬ Dynamics.IsLagDelaySolution F₀ y := by
  let init₁ : Fin 3 → ℝ := ![0, 1, 2]
  let y : ℕ → ℝ := Dynamics.lagDelayOrbit (Dynamics.delayExpandPadded spuriousFixedPtExampleOp 1)
    init₁
  have hmaps1 : Set.MapsTo (Dynamics.delayExpandPadded spuriousFixedPtExampleOp 1)
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Ici (0 : ℝ)) (Set.Ici 0) := by
    intro u hu
    change 0 ≤ Dynamics.delayExpandPadded spuriousFixedPtExampleOp 1 u
    rw [Dynamics.delayExpandPadded_apply, delayExpand_spuriousFixedPtExampleOp_one]
    exact add_nonneg (mul_nonneg (hu _ trivial) (Real.exp_pos _).le) zero_le_one
  have hy_nonneg : ∀ n : ℕ, 0 ≤ y n := fun n ↦
    Dynamics.lagDelayOrbit_mem_of_mapsTo hmaps1 (fun i ↦ by fin_cases i <;> norm_num [init₁]) n
  have hy0 : y 0 = 2 := by simp [y, init₁]
  have hy1 : y 1 = 1 := by simp [y, init₁]
  have hy2 : y 2 = 0 := by simp [y, init₁]
  refine ⟨spuriousFixedPtExampleOp, y, spuriousFixedPtExampleOp_mapsTo_nonneg, hy_nonneg,
    by rw [hy0, hy1]; norm_num, Dynamics.isLagDelaySolution_lagDelayOrbit _ init₁, fun hsol ↦ ?_⟩
  have h0 := hsol 0
  have heval : spuriousFixedPtExampleOp (fun i : Fin 2 ↦ y (0 + (2 - 1 - i.1))) =
      2 * Real.exp 1 + 1 := by
    rw [spuriousFixedPtExampleOp_apply]
    have hidx0 : y (0 + (2 - 1 - (0 : Fin 2).1)) = 1 := by simpa using hy1
    have hidx1 : y (0 + (2 - 1 - (1 : Fin 2).1)) = 2 := by simpa using hy0
    rw [hidx0, hidx1]; norm_num
  rw [zero_add, hy2, heval] at h0
  linarith [Real.exp_pos 1]

/-- Existence of a positive scalar fixed point of `delayExpand F₀ 1` that is not a scalar fixed
point of `F₀`, for a nonnegative-cone preserving operator `F₀ : (Fin 2 → ℝ) → ℝ`. -/
theorem exists_positive_spuriousScalarFixedPt :
    ∃ (F₀ : (Fin 2 → ℝ) → ℝ) (x : ℝ),
      Set.MapsTo F₀ (Set.univ.pi fun _ : Fin 2 ↦ Set.Ici (0 : ℝ)) (Set.Ici 0) ∧
      0 < x ∧
      Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ 1) x ∧
      ¬ Dynamics.IsScalarFixedPt F₀ x := by
  obtain ⟨x, hxIoo, hfix1, hnot0⟩ := exists_spuriousScalarFixedPt_spuriousFixedPtExampleOp
  exact ⟨spuriousFixedPtExampleOp, x, spuriousFixedPtExampleOp_mapsTo_nonneg,
    lt_trans (by norm_num) hxIoo.1, hfix1, hnot0⟩

end ConverseFailure

/-! ### 4. Equilibrium invariance under first-argument monotonicity -/

section MonotoneEquilibriumInvariance

variable {α : Type*} [LinearOrder α] {k : ℕ}

omit [LinearOrder α] in
private lemma fin_cons_const (x : α) :
    Fin.cons x (fun _ : Fin k ↦ x) = (fun _ : Fin (k + 1) ↦ x) := by
  ext i; cases i using Fin.cases <;> rfl

/-- Invariant-domain fixed-point collapse: if `F₀` maps `V^{k+1}` into `V`, `x ∈ V` is a scalar
fixed point of `delayExpand F₀ (m + 1)`, and `t ↦ delayExpand F₀ j (Fin.cons t (fun _ ↦ x))` is
monotone nondecreasing on `V` for all `j ≤ m`, then `x` is a scalar fixed point of `F₀`. -/
theorem isScalarFixedPt_of_isScalarFixedPt_delayExpand_succ_on
    {F₀ : (Fin (k + 1) → α) → α} {V : Set α}
    (hmaps : Set.MapsTo F₀ (Set.univ.pi fun _ ↦ V) V)
    {m : ℕ} {x : α} (hx : x ∈ V)
    (hmono : ∀ j ≤ m,
      MonotoneOn (fun t ↦ Dynamics.delayExpand F₀ j (Fin.cons t (fun _ ↦ x))) V)
    (hfix : Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ (m + 1)) x) :
    Dynamics.IsScalarFixedPt F₀ x := by
  rw [Dynamics.isScalarFixedPt_iff] at hfix ⊢
  set y : α := F₀ (fun _ ↦ x)
  have hy : y ∈ V := hmaps fun _ _ ↦ hx
  rcases le_total x y with hxy | hyx
  · have hge : ∀ j ≤ m + 1, y ≤ Dynamics.delayExpand F₀ j (fun _ ↦ x) := by
      intro j; induction j with
      | zero => intro _; exact le_rfl
      | succ j ih =>
        intro hj
        calc y ≤ Dynamics.delayExpand F₀ j (fun _ ↦ x) := ih (Nat.le_of_succ_le hj)
          _ = Dynamics.delayExpand F₀ j (Fin.cons x (fun _ ↦ x)) := by rw [fin_cons_const]
          _ ≤ Dynamics.delayExpand F₀ j (Fin.cons y (fun _ ↦ x)) :=
              hmono j (Nat.le_of_succ_le_succ hj) hx hy hxy
          _ = Dynamics.delayExpand F₀ (j + 1) (fun _ ↦ x) :=
              (Dynamics.delayExpand_const_succ F₀ j x).symm
    exact le_antisymm ((hge (m + 1) le_rfl).trans_eq hfix) hxy
  · have hle : ∀ j ≤ m + 1, Dynamics.delayExpand F₀ j (fun _ ↦ x) ≤ y := by
      intro j; induction j with
      | zero => intro _; exact le_rfl
      | succ j ih =>
        intro hj
        calc Dynamics.delayExpand F₀ (j + 1) (fun _ ↦ x)
            = Dynamics.delayExpand F₀ j (Fin.cons y (fun _ ↦ x)) :=
                Dynamics.delayExpand_const_succ F₀ j x
          _ ≤ Dynamics.delayExpand F₀ j (Fin.cons x (fun _ ↦ x)) :=
              hmono j (Nat.le_of_succ_le_succ hj) hy hx hyx
          _ = Dynamics.delayExpand F₀ j (fun _ ↦ x) := by rw [fin_cons_const]
          _ ≤ y := ih (Nat.le_of_succ_le hj)
    exact le_antisymm hyx (hfix.symm.trans_le (hle (m + 1) le_rfl))

/-- Invariant-domain equilibrium equivalence under weak first-argument monotonicity: if `F₀` maps
`V^{k+1}` into `V`, `x ∈ V`, and `t ↦ delayExpand F₀ j (Fin.cons t (fun _ ↦ x))` is `MonotoneOn`
on `V` for all `j ≤ m`, then scalar fixed points of `delayExpand F₀ m`, `delayExpand F₀ (m + 1)`,
and `F₀` coincide at `x`. -/
theorem isScalarFixedPt_delayExpand_succ_iff_on
    {F₀ : (Fin (k + 1) → α) → α} {V : Set α}
    (hmaps : Set.MapsTo F₀ (Set.univ.pi fun _ ↦ V) V)
    {m : ℕ} {x : α} (hx : x ∈ V)
    (hmono : ∀ j ≤ m,
      MonotoneOn (fun t ↦ Dynamics.delayExpand F₀ j (Fin.cons t (fun _ ↦ x))) V) :
    (Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ m) x ↔
      Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ (m + 1)) x) ∧
    (Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ (m + 1)) x ↔
      Dynamics.IsScalarFixedPt F₀ x) := by
  have hiff₀ : Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ (m + 1)) x ↔
      Dynamics.IsScalarFixedPt F₀ x :=
    ⟨isScalarFixedPt_of_isScalarFixedPt_delayExpand_succ_on hmaps hx hmono,
      fun h ↦ Dynamics.isScalarFixedPt_delayExpand_of_isScalarFixedPt h (m + 1)⟩
  refine ⟨⟨fun hm ↦ ?_, fun hm1 ↦ ?_⟩, hiff₀⟩
  · cases m with
    | zero => exact Dynamics.isScalarFixedPt_delayExpand_of_isScalarFixedPt hm 1
    | succ m' =>
      have h0 : Dynamics.IsScalarFixedPt F₀ x :=
        isScalarFixedPt_of_isScalarFixedPt_delayExpand_succ_on hmaps hx
          (fun j hj ↦ hmono j (Nat.le_succ_of_le hj)) hm
      exact Dynamics.isScalarFixedPt_delayExpand_of_isScalarFixedPt h0 (m' + 2)
  · exact Dynamics.isScalarFixedPt_delayExpand_of_isScalarFixedPt (hiff₀.mp hm1) m

/-- Invariant-domain equilibrium equivalence for `delayExpandPadded` under weak first-argument
monotonicity. -/
theorem isScalarFixedPt_delayExpandPadded_succ_iff_on
    {F₀ : (Fin (k + 1) → α) → α} {V : Set α}
    (hmaps : Set.MapsTo F₀ (Set.univ.pi fun _ ↦ V) V)
    {m : ℕ} {x : α} (hx : x ∈ V)
    (hmono : ∀ j ≤ m,
      MonotoneOn (fun t ↦ Dynamics.delayExpand F₀ j (Fin.cons t (fun _ ↦ x))) V) :
    (Dynamics.IsScalarFixedPt (Dynamics.delayExpandPadded F₀ m) x ↔
      Dynamics.IsScalarFixedPt (Dynamics.delayExpandPadded F₀ (m + 1)) x) ∧
    (Dynamics.IsScalarFixedPt (Dynamics.delayExpandPadded F₀ (m + 1)) x ↔
      Dynamics.IsScalarFixedPt F₀ x) := by
  simpa only [Dynamics.isScalarFixedPt_delayExpandPadded_iff] using
    isScalarFixedPt_delayExpand_succ_iff_on hmaps hx hmono

/-- Invariant-domain equilibrium equivalence when every expansion `delayExpand F₀ j` (`j ≤ m`) is
weakly increasing in its first argument across all slices `Fin.init u` with `u ∈ V^{k+1}`. -/
theorem isScalarFixedPt_delayExpand_succ_iff_on_init
    {F₀ : (Fin (k + 1) → α) → α} {V : Set α}
    (hmaps : Set.MapsTo F₀ (Set.univ.pi fun _ ↦ V) V) {m : ℕ}
    (hmono : ∀ j ≤ m, ∀ u ∈ Set.univ.pi (fun _ : Fin (k + 1) ↦ V),
      MonotoneOn (fun t ↦ Dynamics.delayExpand F₀ j (Fin.cons t (Fin.init u))) V)
    {x : α} (hx : x ∈ V) :
    (Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ m) x ↔
      Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ (m + 1)) x) ∧
    (Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ (m + 1)) x ↔
      Dynamics.IsScalarFixedPt F₀ x) :=
  isScalarFixedPt_delayExpand_succ_iff_on hmaps hx fun j hj ↦
    hmono j hj (fun _ ↦ x) fun _ _ ↦ hx

/-- Invariant-domain equilibrium equivalence under strict first-argument monotonicity
(`StrictMonoOn`) at constant tail `fun _ ↦ x`. -/
theorem isScalarFixedPt_delayExpand_succ_iff_on_strictMonoOn
    {F₀ : (Fin (k + 1) → α) → α} {V : Set α}
    (hmaps : Set.MapsTo F₀ (Set.univ.pi fun _ ↦ V) V)
    {m : ℕ} {x : α} (hx : x ∈ V)
    (hmono : ∀ j ≤ m,
      StrictMonoOn (fun t ↦ Dynamics.delayExpand F₀ j (Fin.cons t (fun _ ↦ x))) V) :
    (Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ m) x ↔
      Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ (m + 1)) x) ∧
    (Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ (m + 1)) x ↔
      Dynamics.IsScalarFixedPt F₀ x) :=
  isScalarFixedPt_delayExpand_succ_iff_on hmaps hx fun j hj ↦ (hmono j hj).monotoneOn

/-- Invariant-domain equilibrium equivalence under strict first-argument monotonicity
(`StrictMonoOn`) across all slices `Fin.init u` with `u ∈ V^{k+1}`. -/
theorem isScalarFixedPt_delayExpand_succ_iff_on_strictMonoOn_init
    {F₀ : (Fin (k + 1) → α) → α} {V : Set α}
    (hmaps : Set.MapsTo F₀ (Set.univ.pi fun _ ↦ V) V) {m : ℕ}
    (hmono : ∀ j ≤ m, ∀ u ∈ Set.univ.pi (fun _ : Fin (k + 1) ↦ V),
      StrictMonoOn (fun t ↦ Dynamics.delayExpand F₀ j (Fin.cons t (Fin.init u))) V)
    {x : α} (hx : x ∈ V) :
    (Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ m) x ↔
      Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ (m + 1)) x) ∧
    (Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ (m + 1)) x ↔
      Dynamics.IsScalarFixedPt F₀ x) :=
  isScalarFixedPt_delayExpand_succ_iff_on_init hmaps
    (fun j hj u hu ↦ (hmono j hj u hu).monotoneOn) hx

/-- Full-space equilibrium equivalence under weak first-argument monotonicity (`Monotone`). -/
theorem isScalarFixedPt_delayExpand_succ_iff_of_monotone
    {F₀ : (Fin (k + 1) → α) → α} {m : ℕ}
    (hmono : ∀ j ≤ m, ∀ u : Fin (k + 1) → α,
      Monotone (fun t ↦ Dynamics.delayExpand F₀ j (Fin.cons t (Fin.init u))))
    (x : α) :
    (Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ m) x ↔
      Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ (m + 1)) x) ∧
    (Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ (m + 1)) x ↔
      Dynamics.IsScalarFixedPt F₀ x) := by
  have h := Dynamics.isScalarFixedPt_delayExpand_succ_iff_of_monotone_first (F₀ := F₀) (x := x)
    (m := m) fun j hj ↦ hmono j hj (fun _ ↦ x)
  exact ⟨h.2.symm, h.1⟩

/-- Full-space equilibrium equivalence under strict first-argument monotonicity (`StrictMono`). -/
theorem isScalarFixedPt_delayExpand_succ_iff_of_strictMono
    {F₀ : (Fin (k + 1) → α) → α} {m : ℕ}
    (hmono : ∀ j ≤ m, ∀ u : Fin (k + 1) → α,
      StrictMono (fun t ↦ Dynamics.delayExpand F₀ j (Fin.cons t (Fin.init u))))
    (x : α) :
    (Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ m) x ↔
      Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ (m + 1)) x) ∧
    (Dynamics.IsScalarFixedPt (Dynamics.delayExpand F₀ (m + 1)) x ↔
      Dynamics.IsScalarFixedPt F₀ x) :=
  isScalarFixedPt_delayExpand_succ_iff_of_monotone (fun j hj u ↦ (hmono j hj u).monotone) x

end MonotoneEquilibriumInvariance

end Papers.arxiv_2505_11372
