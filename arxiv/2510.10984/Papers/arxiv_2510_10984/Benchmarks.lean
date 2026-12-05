module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang, Nai-Yuan Chiang, Tucker
   Hartland, J. Luc Peterson, Jerome Solberg, Cosmin G. Petra, "A Constrained Multi-Fidelity
   Bayesian Optimization Method", arXiv:2510.10984, https://arxiv.org/abs/2510.10984. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10984.GaussianProcess
public import Papers.arxiv_2510_10984.AcquisitionCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Constrained Multi-Fidelity Benchmarks, Engineering Design Formulations, and End-to-End Non-Vacuity

This module formalizes under standard Lean axioms the synthetic constrained multi-fidelity test
benchmarks, application-based physics and engineering design formulations, and end-to-end
intended-domain non-vacuity properties on `EuclideanSpace ℝ (Fin n)`:

1. **Constrained multi-fidelity Branin benchmarks**: compact box domain `braninBox`, high-fidelity
   and low-fidelity objectives `braninHF` and `braninLF`, circular and linear constraint families
   `braninConstraintHF12`, `braninConstraintLF12`, `braninConstraintHF34`, `braninConstraintLF34`,
   global lower bound $5 / (4\pi) \le f_h(x)$ and strict positivity $0 < f_h(x)$, exact evaluation
   and six-digit numerical accuracy $|5 / (4\pi) - 0.397887| < 10^{-6}$ at
   `braninOptPt` $= (-\pi, 12.275)$, constrained global optimality (`IsLeast`) and uniqueness on
   both high-fidelity feasible sets, and opposite low-fidelity feasibility signs at `braninOptPt`.
2. **Constrained multi-fidelity two-dimensional Rosenbrock benchmarks**: `rosenbrockHF`,
   `rosenbrockLF`, `rosenbrockConstraintHF`, `rosenbrockConstraintLF`, constrained global
   optimality (`IsLeast`) and uniqueness at `rosenbrockOptPt` $= (1, 1)$ with minimum value $0$ in
   both fidelities, strict feasibility in both fidelities, and strict feasible-set inclusion
   $\{x \in B \mid c_l(x) \ge 0\} \subset \{x \in B \mid c_h(x) \ge 0\}$.
3. **Constrained multi-fidelity six-dimensional Hartmann benchmarks**: `hartmannBox`, parameter
   matrices `hartmannA` and `hartmannP`, weight vectors `hartmannAlpha`, `hartmannAlphaLF`, and
   `hartmannBeta`, objectives `hartmannHF` and `hartmannLF`, exponential surrogate
   `hartmannExpApprox` with first-order Taylor tangency at $\nu = -4$, constraints
   `hartmannConstraintHF` and `hartmannConstraintLF`, compactness of `hartmannBox`, and strict
   high- and low-fidelity feasibility at `hartmannRefPt`.
4. **Inertial confinement fusion (ICF) and high-current wedge joint design formulations**: ICF
   adiabat and implosion-velocity constraint equivalence `isFeasible_icfConstraints_iff`; convex
   compact three-dimensional design domain `wedgeBoundSet` containing both `wedgeInitDesign` and
   `wedgeReportedOpt`; continuous nonnegative piecewise-linear preload schedules `wedgePreload1`
   and `wedgePreload2`; and 11-segment contact-pressure constraints with 22-element fine-mesh
   pairwise averaging `wedgeFineToSegmentPressure`.
5. **End-to-end intended-domain non-vacuity**: joint verification on the constrained Branin
   benchmark starting from two strictly infeasible samples `braninInfeasPts` under `seKernel 1` and
   observation noise $\sigma = 1$, establishing empty `feasibleSampleIndices` (so ECI's
   feasible-sample precondition is false), positive-definite `gpNoisyCov` and strictly positive
   `gpPosteriorVar`, reduction of `aeci` under `aeciBetaRule 0 2` to `emi`, continuity and global
   maximizer attainment on `braninBox` for both `aeci` and `cucbMin`, and strict penalty scaling
   from $\alpha_0 = 1$ to $1.1$ under `penaltyUpdate`.

## Main declarations

* `Papers.arxiv_2510_10984.braninBox`, `Papers.arxiv_2510_10984.braninHF`,
  `Papers.arxiv_2510_10984.braninLF`, `Papers.arxiv_2510_10984.braninConstraintHF12`,
  `Papers.arxiv_2510_10984.braninConstraintLF12`,
  `Papers.arxiv_2510_10984.braninConstraintHF34`,
  `Papers.arxiv_2510_10984.braninConstraintLF34`, `Papers.arxiv_2510_10984.braninOptPt`
* `Papers.arxiv_2510_10984.rosenbrockHF`, `Papers.arxiv_2510_10984.rosenbrockLF`,
  `Papers.arxiv_2510_10984.rosenbrockConstraintHF`,
  `Papers.arxiv_2510_10984.rosenbrockConstraintLF`, `Papers.arxiv_2510_10984.rosenbrockOptPt`
* `Papers.arxiv_2510_10984.hartmannBox`, `Papers.arxiv_2510_10984.hartmannA`,
  `Papers.arxiv_2510_10984.hartmannP`, `Papers.arxiv_2510_10984.hartmannHF`,
  `Papers.arxiv_2510_10984.hartmannExpApprox`, `Papers.arxiv_2510_10984.hartmannLF`,
  `Papers.arxiv_2510_10984.hartmannConstraintHF`,
  `Papers.arxiv_2510_10984.hartmannConstraintLF`, `Papers.arxiv_2510_10984.hartmannRefPt`
* `Papers.arxiv_2510_10984.icfConstraints`, `Papers.arxiv_2510_10984.wedgeBoundSet`,
  `Papers.arxiv_2510_10984.wedgeInitDesign`, `Papers.arxiv_2510_10984.wedgeReportedOpt`,
  `Papers.arxiv_2510_10984.wedgePreload1`, `Papers.arxiv_2510_10984.wedgePreload2`,
  `Papers.arxiv_2510_10984.wedgeFineToSegmentPressure`,
  `Papers.arxiv_2510_10984.wedgeStepPressureConstraints`,
  `Papers.arxiv_2510_10984.wedgePressureConstraints`
* `Papers.arxiv_2510_10984.braninInfeasPts`,
  `Papers.arxiv_2510_10984.branin_cmfbo_infeasible_start_nonvacuity`

## Source correspondence

* `Examples.tex` Section 4.1 & `Appendix.tex`.
* `Examples.tex` Section 4.2 & Section 4.3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_10984

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology RealInnerProductSpace BigOperators

section PrivateEuclideanHelpers

private lemma continuous_ofLp_coord {n : ℕ} (j : Fin n) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp j) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp j) =
      fun x ↦ ⟪EuclideanSpace.single j (1 : ℝ), x⟫ := by
    ext x; simp [PiLp.inner_apply]
  exact heq ▸ continuous_const.inner continuous_id

private lemma toLp_eq_sum_single {n : ℕ} (v : Fin n → ℝ) :
    (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)) =
      ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := by
  ext k; simp [Pi.single_apply]

private lemma continuous_toLp_fin (n : ℕ) :
    Continuous (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
  have heq : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) =
      fun v ↦ ∑ j : Fin n, v j • EuclideanSpace.single j (1 : ℝ) := funext toLp_eq_sum_single
  rw [heq]; fun_prop

private lemma isCompact_euclideanBox {n : ℕ} (lo hi : Fin n → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, x.ofLp j ∈ Icc (lo j) (hi j)} := by
  let S : Set (Fin n → ℝ) := Set.univ.pi fun j ↦ Icc (lo j) (hi j)
  have hS : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have himg : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' S =
      {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, x.ofLp j ∈ Icc (lo j) (hi j)} := by
    ext x
    exact ⟨fun ⟨v, hv, hxv⟩ j ↦ hxv ▸ hv j (mem_univ j), fun hx ↦ ⟨x.ofLp, fun j _ ↦ hx j, rfl⟩⟩
  exact himg ▸ hS.image (continuous_toLp_fin n)

private lemma norm_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ = Real.sqrt ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg x), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

end PrivateEuclideanHelpers

/-! ## Section 1: Constrained Multi-Fidelity Branin Benchmarks -/

section BraninBenchmarks

/-- Two-dimensional rectangular design domain $[-5, 10] \times [0, 15] \subseteq \mathbb{R}^2$
shared by the Branin and Rosenbrock benchmark families. -/
def braninBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x.ofLp 0 ∈ Set.Icc (-5) 10 ∧ x.ofLp 1 ∈ Set.Icc 0 15}

/-- Unfolding equation for `braninBox`. -/
lemma braninBox_def :
    braninBox = {x | x.ofLp 0 ∈ Set.Icc (-5) 10 ∧ x.ofLp 1 ∈ Set.Icc 0 15} := rfl

/-- Coordinatewise membership characterization for `braninBox`. -/
@[simp, grind =] theorem mem_braninBox_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ braninBox ↔ x.ofLp 0 ∈ Set.Icc (-5) 10 ∧ x.ofLp 1 ∈ Set.Icc 0 15 := Iff.rfl

/-- Nonemptiness of `braninBox`. -/
theorem braninBox_nonempty : braninBox.Nonempty := ⟨0, by simp [braninBox_def]⟩

/-- Compactness of `braninBox` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_braninBox : IsCompact braninBox := by
  have heq : braninBox = {x : EuclideanSpace ℝ (Fin 2) |
      ∀ j : Fin 2, x.ofLp j ∈ Icc (![-5, 0] j) (![10, 15] j)} := by
    ext x; simp [braninBox_def, Fin.forall_fin_two]
  exact heq ▸ isCompact_euclideanBox ![-5, 0] ![10, 15]

/-- High-fidelity Branin objective function on $\mathbb{R}^2$:
$f_h(x_1, x_2) = (x_2 - \frac{5.1}{4\pi^2} x_1^2 + \frac{5}{\pi} x_1 - 6)^2
+ 10(1 - \frac{1}{8\pi})\cos(x_1) + 10$. -/
noncomputable def braninHF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x.ofLp 1 - (5.1 / (4 * Real.pi ^ 2)) * (x.ofLp 0) ^ 2 + (5 / Real.pi) * x.ofLp 0 - 6) ^ 2 +
    10 * (1 - 1 / (8 * Real.pi)) * Real.cos (x.ofLp 0) + 10

/-- Unfolding equation for `braninHF`. -/
lemma braninHF_def (x : EuclideanSpace ℝ (Fin 2)) : braninHF x =
    (x.ofLp 1 - (5.1 / (4 * Real.pi ^ 2)) * (x.ofLp 0) ^ 2 + (5 / Real.pi) * x.ofLp 0 - 6) ^ 2 +
      10 * (1 - 1 / (8 * Real.pi)) * Real.cos (x.ofLp 0) + 10 := rfl

/-- High-fidelity circular constraint function
$c_h(x_1, x_2) = 1.8 - \sqrt{(x_1 + 2)^2 + (x_2 - 12)^2}$ for the correlated Branin benchmarks. -/
noncomputable def braninConstraintHF12 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1.8 - Real.sqrt ((x.ofLp 0 + 2) ^ 2 + (x.ofLp 1 - 12) ^ 2)

/-- Unfolding equation for `braninConstraintHF12`. -/
lemma braninConstraintHF12_def (x : EuclideanSpace ℝ (Fin 2)) :
    braninConstraintHF12 x = 1.8 - Real.sqrt ((x.ofLp 0 + 2) ^ 2 + (x.ofLp 1 - 12) ^ 2) := rfl

/-- Low-fidelity Branin objective function
$f_l(x_1, x_2) = 10\sqrt{f_h(x_1 - 2, x_2 - 2)} + 2(x_1 - 2.5) - 3(3 x_2 - 7) - 1$. -/
noncomputable def braninLF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  10 * Real.sqrt (braninHF (WithLp.toLp 2 ![x.ofLp 0 - 2, x.ofLp 1 - 2])) +
    2 * (x.ofLp 0 - 2.5) - 3 * (3 * x.ofLp 1 - 7) - 1

/-- Unfolding equation for `braninLF`. -/
lemma braninLF_def (x : EuclideanSpace ℝ (Fin 2)) : braninLF x =
    10 * Real.sqrt (braninHF (WithLp.toLp 2 ![x.ofLp 0 - 2, x.ofLp 1 - 2])) +
      2 * (x.ofLp 0 - 2.5) - 3 * (3 * x.ofLp 1 - 7) - 1 := rfl

/-- Low-fidelity circular constraint function
$c_l(x_1, x_2) = 1 - \sqrt{(x_1 + 3)^2 + (x_2 - 12.5)^2}$ for the correlated Branin benchmarks. -/
noncomputable def braninConstraintLF12 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - Real.sqrt ((x.ofLp 0 + 3) ^ 2 + (x.ofLp 1 - 12.5) ^ 2)

/-- Unfolding equation for `braninConstraintLF12`. -/
lemma braninConstraintLF12_def (x : EuclideanSpace ℝ (Fin 2)) :
    braninConstraintLF12 x = 1 - Real.sqrt ((x.ofLp 0 + 3) ^ 2 + (x.ofLp 1 - 12.5) ^ 2) := rfl

/-- High-fidelity circular constraint function
$c_h(x_1, x_2) = 6 - \sqrt{x_1^2 + (x_2 - 14)^2}$ for the uncorrelated Branin benchmarks. -/
noncomputable def braninConstraintHF34 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  6 - Real.sqrt ((x.ofLp 0) ^ 2 + (x.ofLp 1 - 14) ^ 2)

/-- Unfolding equation for `braninConstraintHF34`. -/
lemma braninConstraintHF34_def (x : EuclideanSpace ℝ (Fin 2)) :
    braninConstraintHF34 x = 6 - Real.sqrt ((x.ofLp 0) ^ 2 + (x.ofLp 1 - 14) ^ 2) := rfl

/-- Low-fidelity affine constraint function $c_l(x_1, x_2) = 10 + x_1 - x_2$ for the uncorrelated
Branin benchmarks. -/
def braninConstraintLF34 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  10 + x.ofLp 0 - x.ofLp 1

/-- Unfolding equation for `braninConstraintLF34`. -/
lemma braninConstraintLF34_def (x : EuclideanSpace ℝ (Fin 2)) :
    braninConstraintLF34 x = 10 + x.ofLp 0 - x.ofLp 1 := rfl

/-- Constrained global minimizer $(-\pi, 12.275) \in \mathbb{R}^2$ of the high-fidelity Branin
benchmark problems. -/
noncomputable def braninOptPt : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.pi, 12.275]

/-- Unfolding equation for `braninOptPt`. -/
lemma braninOptPt_def : braninOptPt = WithLp.toLp 2 ![-Real.pi, 12.275] := rfl

/-- First coordinate of `braninOptPt`. -/
@[simp, grind =] lemma braninOptPt_ofLp_zero : braninOptPt.ofLp 0 = -Real.pi := rfl

/-- Second coordinate of `braninOptPt`. -/
@[simp, grind =] lemma braninOptPt_ofLp_one : braninOptPt.ofLp 1 = 12.275 := rfl

private noncomputable def braninParabola (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x.ofLp 1 - (5.1 / (4 * Real.pi ^ 2)) * (x.ofLp 0) ^ 2 + (5 / Real.pi) * x.ofLp 0 - 6

private lemma branin_cos_coeff_pos : 0 < 10 * (1 - 1 / (8 * Real.pi)) := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hdiv : 1 / (8 * Real.pi) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  linarith

private lemma braninHF_sub_min_eq (x : EuclideanSpace ℝ (Fin 2)) :
    braninHF x - 5 / (4 * Real.pi) =
      (braninParabola x) ^ 2 + 10 * (1 - 1 / (8 * Real.pi)) * (Real.cos (x.ofLp 0) + 1) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [braninHF_def]
  change (braninParabola x) ^ 2 + 10 * (1 - 1 / (8 * Real.pi)) * Real.cos (x.ofLp 0) + 10 -
      5 / (4 * Real.pi) =
    (braninParabola x) ^ 2 + 10 * (1 - 1 / (8 * Real.pi)) * (Real.cos (x.ofLp 0) + 1)
  field_simp [hpi]; ring

/-- Global unconstrained lower bound $5 / (4\pi) \le f_h(x)$ for the high-fidelity Branin
objective across all $x \in \mathbb{R}^2$. -/
theorem le_braninHF (x : EuclideanSpace ℝ (Fin 2)) : 5 / (4 * Real.pi) ≤ braninHF x := by
  have hcos : 0 ≤ Real.cos (x.ofLp 0) + 1 := by linarith [Real.neg_one_le_cos (x.ofLp 0)]
  linarith [braninHF_sub_min_eq x, sq_nonneg (braninParabola x),
    mul_nonneg branin_cos_coeff_pos.le hcos]

/-- Strict positivity $0 < f_h(x)$ of `braninHF` on all of $\mathbb{R}^2$, ensuring that the
square-root argument inside `braninLF` is strictly positive everywhere. -/
theorem braninHF_pos (x : EuclideanSpace ℝ (Fin 2)) : 0 < braninHF x :=
  lt_of_lt_of_le (by positivity) (le_braninHF x)

/-- Strict positivity of the shifted `braninHF` argument inside `braninLF` for every
$x \in \mathbb{R}^2$. -/
theorem braninHF_shift_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < braninHF (WithLp.toLp 2 ![x.ofLp 0 - 2, x.ofLp 1 - 2]) := braninHF_pos _

/-- Exact evaluation $f_h(-\pi, 12.275) = 5 / (4\pi)$ of `braninHF` at `braninOptPt`. -/
@[simp, grind =] theorem braninHF_braninOptPt : braninHF braninOptPt = 5 / (4 * Real.pi) := by
  have hpar : braninParabola braninOptPt = 0 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    dsimp [braninParabola]; field_simp [hpi]; norm_num
  have hcos : Real.cos (braninOptPt.ofLp 0) + 1 = 0 := by
    rw [braninOptPt_ofLp_zero, Real.cos_neg, Real.cos_pi]; ring
  have hsub := braninHF_sub_min_eq braninOptPt
  rw [hpar, hcos] at hsub; linarith

/-- Six-digit numerical accuracy $|f_h(-\pi, 12.275) - 0.397887| < 10^{-6}$ matching the reported
minimum value $0.397887$. -/
theorem abs_braninHF_braninOptPt_sub_lt : |braninHF braninOptPt - 0.397887| < 1e-6 := by
  rw [braninHF_braninOptPt, abs_sub_lt_iff]
  have h4pi : 0 < 4 * Real.pi := by positivity
  constructor
  · rw [sub_lt_iff_lt_add', div_lt_iff₀ h4pi]; linarith [Real.pi_gt_d6]
  · rw [sub_lt_comm, lt_div_iff₀ h4pi]; linarith [Real.pi_lt_d6]

/-- Membership of `braninOptPt` in `braninBox`. -/
theorem braninOptPt_mem_braninBox : braninOptPt ∈ braninBox := by
  rw [mem_braninBox_iff, braninOptPt_ofLp_zero, braninOptPt_ofLp_one]
  exact ⟨⟨by linarith [Real.pi_lt_d6], by linarith [Real.pi_gt_d6]⟩, by norm_num⟩

/-- Strict high-fidelity feasibility $0 < c_h(-\pi, 12.275)$ for `braninConstraintHF12`. -/
theorem braninConstraintHF12_braninOptPt_pos : 0 < braninConstraintHF12 braninOptPt := by
  rw [braninConstraintHF12_def, braninOptPt_ofLp_zero, braninOptPt_ofLp_one, sub_pos]
  exact (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith [Real.pi_gt_d6, Real.pi_lt_d6])

/-- Strict high-fidelity feasibility $0 < c_h(-\pi, 12.275)$ for `braninConstraintHF34`. -/
theorem braninConstraintHF34_braninOptPt_pos : 0 < braninConstraintHF34 braninOptPt := by
  rw [braninConstraintHF34_def, braninOptPt_ofLp_zero, braninOptPt_ofLp_one, sub_pos]
  exact (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith [Real.pi_gt_d6, Real.pi_lt_d6])

/-- Low-fidelity feasibility correlation (`Y`): `braninOptPt` lies strictly inside the low-fidelity
feasible disk of `braninConstraintLF12`. -/
theorem braninConstraintLF12_braninOptPt_pos : 0 < braninConstraintLF12 braninOptPt := by
  rw [braninConstraintLF12_def, braninOptPt_ofLp_zero, braninOptPt_ofLp_one, sub_pos]
  exact (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith [Real.pi_gt_d6, Real.pi_lt_d6])

/-- Low-fidelity feasibility anti-correlation (`N`): `braninOptPt` strictly violates the
low-fidelity constraint `braninConstraintLF34`. -/
theorem braninConstraintLF34_braninOptPt_neg : braninConstraintLF34 braninOptPt < 0 := by
  rw [braninConstraintLF34_def, braninOptPt_ofLp_zero, braninOptPt_ofLp_one]
  linarith [Real.pi_pos]

private lemma braninHF_eq_min_iff (x : EuclideanSpace ℝ (Fin 2)) :
    braninHF x = 5 / (4 * Real.pi) ↔
      braninParabola x = 0 ∧ Real.cos (x.ofLp 0) = -1 := by
  constructor
  · intro heq
    have hsub : braninHF x - 5 / (4 * Real.pi) = 0 := sub_eq_zero.mpr heq
    rw [braninHF_sub_min_eq] at hsub
    have hcos_nn : 0 ≤ Real.cos (x.ofLp 0) + 1 := by linarith [Real.neg_one_le_cos (x.ofLp 0)]
    have hterm_nn : 0 ≤ 10 * (1 - 1 / (8 * Real.pi)) * (Real.cos (x.ofLp 0) + 1) :=
      mul_nonneg branin_cos_coeff_pos.le hcos_nn
    have hsq_zero : (braninParabola x) ^ 2 = 0 := by linarith [sq_nonneg (braninParabola x)]
    have hmul_zero : 10 * (1 - 1 / (8 * Real.pi)) * (Real.cos (x.ofLp 0) + 1) = 0 := by
      linarith [sq_nonneg (braninParabola x)]
    have hcos_zero := (mul_eq_zero.mp hmul_zero).resolve_left branin_cos_coeff_pos.ne'
    exact ⟨sq_eq_zero_iff.mp hsq_zero, by linarith⟩
  · rintro ⟨hpar, hcos⟩
    have hsub := braninHF_sub_min_eq x; rw [hpar, hcos] at hsub; linarith

private lemma braninBox_minimizer_three_candidates {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ braninBox) (hmin : braninHF x = 5 / (4 * Real.pi)) :
    x = braninOptPt ∨ x.ofLp 1 = 2.275 ∨ x.ofLp 1 = 2.475 := by
  obtain ⟨hpar, hcos⟩ := (braninHF_eq_min_iff x).mp hmin
  have hcos1 : Real.cos (x.ofLp 0 - Real.pi) = 1 := by rw [Real.cos_sub_pi, hcos, neg_neg]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff (x.ofLp 0 - Real.pi)).mp hcos1
  have hx0_eq : x.ofLp 0 = Real.pi + (k : ℝ) * (2 * Real.pi) := by linarith
  obtain ⟨⟨hx0_lo, hx0_hi⟩, _⟩ := (mem_braninBox_iff x).mp hx
  have hgt := Real.pi_gt_d6; have hlt := Real.pi_lt_d6
  have hk_ge : (-1 : ℤ) ≤ k := by
    by_contra hlt_k; push Not at hlt_k
    have hk_le : (k : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hlt_k
    nlinarith
  have hk_le : k ≤ 1 := by
    by_contra hgt_k; push Not at hgt_k
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt_k
    nlinarith
  have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp [braninParabola] at hpar
  rcases hk_cases with rfl | rfl | rfl
  · left
    have hx0 : x.ofLp 0 = -Real.pi := by push_cast at hx0_eq; linarith
    rw [hx0] at hpar
    have hx1 : x.ofLp 1 = 12.275 := by field_simp [hpi] at hpar; linarith
    ext i; fin_cases i <;> [simpa using hx0; simpa using hx1]
  · right; left
    have hx0 : x.ofLp 0 = Real.pi := by push_cast at hx0_eq; linarith
    rw [hx0] at hpar; field_simp [hpi] at hpar; linarith
  · right; right
    have hx0 : x.ofLp 0 = 3 * Real.pi := by push_cast at hx0_eq; linarith
    rw [hx0] at hpar; field_simp [hpi] at hpar; linarith

/-- Uniqueness of `braninOptPt` as the minimizer of `braninHF` on the correlated high-fidelity
feasible set `{x ∈ braninBox | 0 ≤ braninConstraintHF12 x}`. -/
theorem braninHF_eq_min_iff_on_feasibleHF12 {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ {z ∈ braninBox | 0 ≤ braninConstraintHF12 z}) :
    braninHF x = 5 / (4 * Real.pi) ↔ x = braninOptPt := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ braninHF_braninOptPt⟩
  rcases braninBox_minimizer_three_candidates hx.1 hmin with rfl | hx1 | hx1
  · rfl
  · exfalso
    have hcon := hx.2; rw [braninConstraintHF12_def, hx1] at hcon
    have hlt : 1.8 < Real.sqrt ((x.ofLp 0 + 2) ^ 2 + ((2.275 : ℝ) - 12) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith [sq_nonneg (x.ofLp 0 + 2)])
    linarith
  · exfalso
    have hcon := hx.2; rw [braninConstraintHF12_def, hx1] at hcon
    have hlt : 1.8 < Real.sqrt ((x.ofLp 0 + 2) ^ 2 + ((2.475 : ℝ) - 12) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith [sq_nonneg (x.ofLp 0 + 2)])
    linarith

/-- Constrained global optimality (`IsLeast`) of $5 / (4\pi)$ for `braninHF` over the correlated
high-fidelity feasible region `{x ∈ braninBox | 0 ≤ braninConstraintHF12 x}`. -/
theorem isLeast_braninHF_feasibleHF12 :
    IsLeast (braninHF '' {x ∈ braninBox | 0 ≤ braninConstraintHF12 x}) (5 / (4 * Real.pi)) :=
  ⟨⟨braninOptPt, ⟨braninOptPt_mem_braninBox, braninConstraintHF12_braninOptPt_pos.le⟩,
    braninHF_braninOptPt⟩, by rintro _ ⟨x, _, rfl⟩; exact le_braninHF x⟩

/-- Uniqueness of `braninOptPt` as the minimizer of `braninHF` on the uncorrelated high-fidelity
feasible set `{x ∈ braninBox | 0 ≤ braninConstraintHF34 x}`. -/
theorem braninHF_eq_min_iff_on_feasibleHF34 {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ {z ∈ braninBox | 0 ≤ braninConstraintHF34 z}) :
    braninHF x = 5 / (4 * Real.pi) ↔ x = braninOptPt := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ h ▸ braninHF_braninOptPt⟩
  rcases braninBox_minimizer_three_candidates hx.1 hmin with rfl | hx1 | hx1
  · rfl
  · exfalso
    have hcon := hx.2; rw [braninConstraintHF34_def, hx1] at hcon
    have hlt : 6 < Real.sqrt ((x.ofLp 0) ^ 2 + ((2.275 : ℝ) - 14) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith [sq_nonneg (x.ofLp 0)])
    linarith
  · exfalso
    have hcon := hx.2; rw [braninConstraintHF34_def, hx1] at hcon
    have hlt : 6 < Real.sqrt ((x.ofLp 0) ^ 2 + ((2.475 : ℝ) - 14) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by nlinarith [sq_nonneg (x.ofLp 0)])
    linarith

/-- Constrained global optimality (`IsLeast`) of $5 / (4\pi)$ for `braninHF` over the uncorrelated
high-fidelity feasible region `{x ∈ braninBox | 0 ≤ braninConstraintHF34 x}`. -/
theorem isLeast_braninHF_feasibleHF34 :
    IsLeast (braninHF '' {x ∈ braninBox | 0 ≤ braninConstraintHF34 x}) (5 / (4 * Real.pi)) :=
  ⟨⟨braninOptPt, ⟨braninOptPt_mem_braninBox, braninConstraintHF34_braninOptPt_pos.le⟩,
    braninHF_braninOptPt⟩, by rintro _ ⟨x, _, rfl⟩; exact le_braninHF x⟩

end BraninBenchmarks

/-! ## Section 2: Constrained Multi-Fidelity 2D Rosenbrock Benchmarks -/

section RosenbrockBenchmarks

/-- High-fidelity 2D Rosenbrock (banana) objective function
$f_h(x_1, x_2) = 100(x_2 - x_1^2)^2 + (1 - x_1)^2$. -/
def rosenbrockHF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  100 * (x.ofLp 1 - (x.ofLp 0) ^ 2) ^ 2 + (1 - x.ofLp 0) ^ 2

/-- Unfolding equation for `rosenbrockHF`. -/
lemma rosenbrockHF_def (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrockHF x = 100 * (x.ofLp 1 - (x.ofLp 0) ^ 2) ^ 2 + (1 - x.ofLp 0) ^ 2 := rfl

/-- High-fidelity Rosenbrock constraint function
$c_h(x_1, x_2) = 4 - \sqrt{x_1^2 + x_2^2}$. -/
noncomputable def rosenbrockConstraintHF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 - Real.sqrt ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2)

/-- Unfolding equation for `rosenbrockConstraintHF`. -/
lemma rosenbrockConstraintHF_def (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrockConstraintHF x = 4 - Real.sqrt ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) := rfl

/-- Low-fidelity 2D Rosenbrock objective function
$f_l(x_1, x_2) = 50(x_2 - x_1^2)^2 + (1 - x_1)^2$. -/
def rosenbrockLF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  50 * (x.ofLp 1 - (x.ofLp 0) ^ 2) ^ 2 + (1 - x.ofLp 0) ^ 2

/-- Unfolding equation for `rosenbrockLF`. -/
lemma rosenbrockLF_def (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrockLF x = 50 * (x.ofLp 1 - (x.ofLp 0) ^ 2) ^ 2 + (1 - x.ofLp 0) ^ 2 := rfl

/-- Low-fidelity Rosenbrock constraint function
$c_l(x_1, x_2) = 2 - \sqrt{(x_1 - 1)^2 + (x_2 - 1)^2}$. -/
noncomputable def rosenbrockConstraintLF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 - Real.sqrt ((x.ofLp 0 - 1) ^ 2 + (x.ofLp 1 - 1) ^ 2)

/-- Unfolding equation for `rosenbrockConstraintLF`. -/
lemma rosenbrockConstraintLF_def (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrockConstraintLF x = 2 - Real.sqrt ((x.ofLp 0 - 1) ^ 2 + (x.ofLp 1 - 1) ^ 2) := rfl

/-- Shared global minimizer $(1, 1) \in \mathbb{R}^2$ of the high- and low-fidelity Rosenbrock
benchmarks. -/
def rosenbrockOptPt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

/-- Unfolding equation for `rosenbrockOptPt`. -/
lemma rosenbrockOptPt_def : rosenbrockOptPt = WithLp.toLp 2 ![1, 1] := rfl

/-- First coordinate of `rosenbrockOptPt`. -/
@[simp, grind =] lemma rosenbrockOptPt_ofLp_zero : rosenbrockOptPt.ofLp 0 = 1 := rfl

/-- Second coordinate of `rosenbrockOptPt`. -/
@[simp, grind =] lemma rosenbrockOptPt_ofLp_one : rosenbrockOptPt.ofLp 1 = 1 := rfl

/-- Nonnegativity of `rosenbrockHF`. -/
theorem rosenbrockHF_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ rosenbrockHF x := by
  rw [rosenbrockHF_def]; positivity

/-- Nonnegativity of `rosenbrockLF`. -/
theorem rosenbrockLF_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ rosenbrockLF x := by
  rw [rosenbrockLF_def]; positivity

/-- Evaluation of `rosenbrockHF` at `rosenbrockOptPt` is $0$. -/
@[simp, grind =] theorem rosenbrockHF_rosenbrockOptPt : rosenbrockHF rosenbrockOptPt = 0 := by
  simp [rosenbrockHF_def]

/-- Evaluation of `rosenbrockLF` at `rosenbrockOptPt` is $0$. -/
@[simp, grind =] theorem rosenbrockLF_rosenbrockOptPt : rosenbrockLF rosenbrockOptPt = 0 := by
  simp [rosenbrockLF_def]

/-- Unconstrained zero-locus characterization `rosenbrockHF x = 0 ↔ x = rosenbrockOptPt`. -/
theorem rosenbrockHF_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrockHF x = 0 ↔ x = rosenbrockOptPt := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rosenbrockHF_rosenbrockOptPt⟩
  rw [rosenbrockHF_def] at h
  have hx0_sq : (1 - x.ofLp 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x.ofLp 1 - (x.ofLp 0) ^ 2), sq_nonneg (1 - x.ofLp 0)]
  have hx1_sq : (x.ofLp 1 - (x.ofLp 0) ^ 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x.ofLp 1 - (x.ofLp 0) ^ 2)]
  have hx0 : x.ofLp 0 = 1 := by linarith [sq_eq_zero_iff.mp hx0_sq]
  have hx1 : x.ofLp 1 = 1 := by
    have h1 := sq_eq_zero_iff.mp hx1_sq; rw [hx0] at h1; linarith
  ext i; fin_cases i <;> [simpa using hx0; simpa using hx1]

/-- Unconstrained zero-locus characterization `rosenbrockLF x = 0 ↔ x = rosenbrockOptPt`. -/
theorem rosenbrockLF_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    rosenbrockLF x = 0 ↔ x = rosenbrockOptPt := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rosenbrockLF_rosenbrockOptPt⟩
  rw [rosenbrockLF_def] at h
  have hx0_sq : (1 - x.ofLp 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x.ofLp 1 - (x.ofLp 0) ^ 2), sq_nonneg (1 - x.ofLp 0)]
  have hx1_sq : (x.ofLp 1 - (x.ofLp 0) ^ 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x.ofLp 1 - (x.ofLp 0) ^ 2)]
  have hx0 : x.ofLp 0 = 1 := by linarith [sq_eq_zero_iff.mp hx0_sq]
  have hx1 : x.ofLp 1 = 1 := by
    have h1 := sq_eq_zero_iff.mp hx1_sq; rw [hx0] at h1; linarith
  ext i; fin_cases i <;> [simpa using hx0; simpa using hx1]

/-- Membership of `rosenbrockOptPt` in `braninBox`. -/
theorem rosenbrockOptPt_mem_braninBox : rosenbrockOptPt ∈ braninBox := by
  simp [braninBox_def]; norm_num

/-- Strict high-fidelity feasibility $0 < c_h(1, 1)$ at `rosenbrockOptPt`. -/
theorem rosenbrockConstraintHF_rosenbrockOptPt_pos :
    0 < rosenbrockConstraintHF rosenbrockOptPt := by
  rw [rosenbrockConstraintHF_def, rosenbrockOptPt_ofLp_zero, rosenbrockOptPt_ofLp_one, sub_pos]
  exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Strict low-fidelity feasibility $0 < c_l(1, 1)$ at `rosenbrockOptPt` (`Y` feasibility
correlation). -/
theorem rosenbrockConstraintLF_rosenbrockOptPt_pos :
    0 < rosenbrockConstraintLF rosenbrockOptPt := by
  rw [rosenbrockConstraintLF_def, rosenbrockOptPt_ofLp_zero, rosenbrockOptPt_ofLp_one]; norm_num

/-- Constrained global optimality (`IsLeast`) of $0$ for `rosenbrockHF` on
`{x ∈ braninBox | 0 ≤ rosenbrockConstraintHF x}`. -/
theorem isLeast_rosenbrockHF_feasibleHF :
    IsLeast (rosenbrockHF '' {x ∈ braninBox | 0 ≤ rosenbrockConstraintHF x}) 0 :=
  ⟨⟨rosenbrockOptPt, ⟨rosenbrockOptPt_mem_braninBox,
    rosenbrockConstraintHF_rosenbrockOptPt_pos.le⟩, rosenbrockHF_rosenbrockOptPt⟩,
    by rintro _ ⟨x, _, rfl⟩; exact rosenbrockHF_nonneg x⟩

/-- Uniqueness of `rosenbrockOptPt` as the constrained minimizer of `rosenbrockHF`. -/
theorem rosenbrockHF_eq_zero_iff_on_feasibleHF {x : EuclideanSpace ℝ (Fin 2)}
    (_hx : x ∈ {z ∈ braninBox | 0 ≤ rosenbrockConstraintHF z}) :
    rosenbrockHF x = 0 ↔ x = rosenbrockOptPt := rosenbrockHF_eq_zero_iff x

/-- Constrained global optimality (`IsLeast`) of $0$ for `rosenbrockLF` on
`{x ∈ braninBox | 0 ≤ rosenbrockConstraintLF x}`. -/
theorem isLeast_rosenbrockLF_feasibleLF :
    IsLeast (rosenbrockLF '' {x ∈ braninBox | 0 ≤ rosenbrockConstraintLF x}) 0 :=
  ⟨⟨rosenbrockOptPt, ⟨rosenbrockOptPt_mem_braninBox,
    rosenbrockConstraintLF_rosenbrockOptPt_pos.le⟩, rosenbrockLF_rosenbrockOptPt⟩,
    by rintro _ ⟨x, _, rfl⟩; exact rosenbrockLF_nonneg x⟩

/-- Uniqueness of `rosenbrockOptPt` as the constrained minimizer of `rosenbrockLF`. -/
theorem rosenbrockLF_eq_zero_iff_on_feasibleLF {x : EuclideanSpace ℝ (Fin 2)}
    (_hx : x ∈ {z ∈ braninBox | 0 ≤ rosenbrockConstraintLF z}) :
    rosenbrockLF x = 0 ↔ x = rosenbrockOptPt := rosenbrockLF_eq_zero_iff x

/-- Strict inclusion of the low-fidelity Rosenbrock feasible set inside the high-fidelity
Rosenbrock feasible set:
$\{x \in \mathrm{braninBox} \mid c_l(x) \ge 0\} \subset
\{x \in \mathrm{braninBox} \mid c_h(x) \ge 0\}$. -/
theorem rosenbrock_feasibleLF_ssubset_feasibleHF :
    {x ∈ braninBox | 0 ≤ rosenbrockConstraintLF x} ⊂
      {x ∈ braninBox | 0 ≤ rosenbrockConstraintHF x} := by
  refine ⟨fun x hx ↦ ⟨hx.1, ?_⟩, fun hsub ↦ ?_⟩
  · have hdist : ‖x - rosenbrockOptPt‖ ≤ 2 := by
      have hlf := hx.2; rw [rosenbrockConstraintLF_def] at hlf
      have hnorm_sub : ‖x - rosenbrockOptPt‖ =
          Real.sqrt ((x.ofLp 0 - 1) ^ 2 + (x.ofLp 1 - 1) ^ 2) := by
        simpa [PiLp.sub_apply] using norm_fin_two (x - rosenbrockOptPt)
      linarith
    have hopt : ‖rosenbrockOptPt‖ < 2 := by
      rw [norm_fin_two, rosenbrockOptPt_ofLp_zero, rosenbrockOptPt_ofLp_one]
      exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have htri : ‖x‖ ≤ ‖rosenbrockOptPt‖ + ‖x - rosenbrockOptPt‖ :=
      norm_le_insert' x rosenbrockOptPt
    rw [rosenbrockConstraintHF_def, ← norm_fin_two]; linarith
  · let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3.5]
    have hw_box : w ∈ braninBox := by
      simp only [mem_braninBox_iff, w, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc]
      norm_num
    have hw_hf : 0 ≤ rosenbrockConstraintHF w := by
      rw [rosenbrockConstraintHF_def]
      have hrt : Real.sqrt ((w.ofLp 0) ^ 2 + (w.ofLp 1) ^ 2) ≤ 4 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by
          simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num⟩
      linarith
    have hw_lf := (hsub ⟨hw_box, hw_hf⟩).2
    rw [rosenbrockConstraintLF_def] at hw_lf
    have hgt : 2 < Real.sqrt ((w.ofLp 0 - 1) ^ 2 + (w.ofLp 1 - 1) ^ 2) := by
      apply Real.lt_sqrt_of_sq_lt
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
    linarith

end RosenbrockBenchmarks

/-! ## Section 3: Constrained Multi-Fidelity 6D Hartmann Benchmarks -/

section HartmannBenchmarks

/-- Six-dimensional hypercube domain $[0.1, 1]^6 \subseteq \mathbb{R}^6$ for the Hartmann
benchmarks. -/
def hartmannBox : Set (EuclideanSpace ℝ (Fin 6)) :=
  {x | ∀ j : Fin 6, x.ofLp j ∈ Set.Icc 0.1 1}

/-- Unfolding equation for `hartmannBox`. -/
lemma hartmannBox_def : hartmannBox = {x | ∀ j : Fin 6, x.ofLp j ∈ Set.Icc 0.1 1} := rfl

/-- Coordinatewise membership characterization for `hartmannBox`. -/
@[simp, grind =] theorem mem_hartmannBox_iff (x : EuclideanSpace ℝ (Fin 6)) :
    x ∈ hartmannBox ↔ ∀ j : Fin 6, x.ofLp j ∈ Set.Icc 0.1 1 := Iff.rfl

/-- Compactness of `hartmannBox` in `EuclideanSpace ℝ (Fin 6)`. -/
theorem isCompact_hartmannBox : IsCompact hartmannBox :=
  isCompact_euclideanBox (fun _ ↦ 0.1) (fun _ ↦ 1)

/-- High-fidelity outer weight vector $\alpha = (1.0, 1.2, 3.0, 3.2)^\top$ of the 6D Hartmann
benchmark. -/
def hartmannAlpha : Fin 4 → ℝ := ![1.0, 1.2, 3.0, 3.2]

/-- Unfolding equation for `hartmannAlpha`. -/
lemma hartmannAlpha_def : hartmannAlpha = ![1.0, 1.2, 3.0, 3.2] := rfl

/-- Low-fidelity outer weight vector $\alpha' = (0.5, 0.5, 2.0, 4.0)^\top$ of the 6D Hartmann
benchmark. -/
def hartmannAlphaLF : Fin 4 → ℝ := ![0.5, 0.5, 2.0, 4.0]

/-- Unfolding equation for `hartmannAlphaLF`. -/
lemma hartmannAlphaLF_def : hartmannAlphaLF = ![0.5, 0.5, 2.0, 4.0] := rfl

/-- Exponent-scaling matrix $A \in \mathbb{R}^{4 \times 6}$ of the 6D Hartmann benchmark. -/
def hartmannA : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of fun i ↦
    match i with
    | 0 => ![10, 3, 17, 3.5, 1.7, 8]
    | 1 => ![0.05, 10, 17, 0.1, 8, 14]
    | 2 => ![3, 3.5, 1.7, 10, 17, 8]
    | 3 => ![17, 8, 0.05, 10, 0.1, 14]

/-- Unfolding equation for `hartmannA`. -/
lemma hartmannA_def : hartmannA = Matrix.of fun i ↦
    match i with
    | 0 => ![10, 3, 17, 3.5, 1.7, 8]
    | 1 => ![0.05, 10, 17, 0.1, 8, 14]
    | 2 => ![3, 3.5, 1.7, 10, 17, 8]
    | 3 => ![17, 8, 0.05, 10, 0.1, 14] := rfl

/-- Anchor-point matrix $P \in \mathbb{R}^{4 \times 6}$ of the 6D Hartmann benchmark. -/
def hartmannP : Matrix (Fin 4) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    (1e-4 : ℝ) *
      (match i with
      | 0 => ![1312, 1696, 5569, 124, 8283, 5886]
      | 1 => ![2329, 4135, 8307, 3736, 1004, 9991]
      | 2 => ![2348, 1451, 3522, 2883, 3047, 6650]
      | 3 => ![4047, 8828, 8732, 5743, 1091, 381]) j

/-- Unfolding equation for `hartmannP`. -/
lemma hartmannP_def : hartmannP = Matrix.of fun i j ↦
    (1e-4 : ℝ) *
      (match i with
      | 0 => ![1312, 1696, 5569, 124, 8283, 5886]
      | 1 => ![2329, 4135, 8307, 3736, 1004, 9991]
      | 2 => ![2348, 1451, 3522, 2883, 3047, 6650]
      | 3 => ![4047, 8828, 8732, 5743, 1091, 381]) j := rfl

/-- Linear low-fidelity constraint coefficient vector
$\beta = (0.1, 0.15, -0.17, 0.03, -0.01, -0.35)^\top$. -/
def hartmannBeta : Fin 6 → ℝ := ![0.1, 0.15, -0.17, 0.03, -0.01, -0.35]

/-- Unfolding equation for `hartmannBeta`. -/
lemma hartmannBeta_def : hartmannBeta = ![0.1, 0.15, -0.17, 0.03, -0.01, -0.35] := rfl

/-- High-fidelity 6D Hartmann objective function
$f(x) = -\frac{1}{1.94}(2.58 + \sum_{i=1}^4 \alpha_i \exp(-\sum_{j=1}^6 A_{ij}(x_j - P_{ij})^2))$.
-/
noncomputable def hartmannHF (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  -(1 / 1.94) * (2.58 + ∑ i : Fin 4,
    hartmannAlpha i * Real.exp (-∑ j : Fin 6, hartmannA i j * (x.ofLp j - hartmannP i j) ^ 2))

/-- Unfolding equation for `hartmannHF`. -/
lemma hartmannHF_def (x : EuclideanSpace ℝ (Fin 6)) : hartmannHF x =
  -(1 / 1.94) * (2.58 + ∑ i : Fin 4,
    hartmannAlpha i *
      Real.exp (-∑ j : Fin 6, hartmannA i j * (x.ofLp j - hartmannP i j) ^ 2)) := rfl

/-- Ninth-power polynomial surrogate
$f_{\mathrm{exp}}(\nu) = (\exp(-4 / 9) + \exp(-4 / 9) \frac{\nu + 4}{9})^9$ for $\exp(\nu)$ near
$\nu = -4$. -/
noncomputable def hartmannExpApprox (ν : ℝ) : ℝ :=
  (Real.exp (-4 / 9) + Real.exp (-4 / 9) * ((ν + 4) / 9)) ^ 9

/-- Unfolding equation for `hartmannExpApprox`. -/
lemma hartmannExpApprox_def (ν : ℝ) :
    hartmannExpApprox ν = (Real.exp (-4 / 9) + Real.exp (-4 / 9) * ((ν + 4) / 9)) ^ 9 := rfl

/-- Low-fidelity 6D Hartmann objective function replacing $\exp(\nu_i)$ with `hartmannExpApprox`
and $\alpha$ with `hartmannAlphaLF`. -/
noncomputable def hartmannLF (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  -(1 / 1.94) * (2.58 + ∑ i : Fin 4,
    hartmannAlphaLF i *
      hartmannExpApprox (-∑ j : Fin 6, hartmannA i j * (x.ofLp j - hartmannP i j) ^ 2))

/-- Unfolding equation for `hartmannLF`. -/
lemma hartmannLF_def (x : EuclideanSpace ℝ (Fin 6)) : hartmannLF x =
  -(1 / 1.94) * (2.58 + ∑ i : Fin 4,
    hartmannAlphaLF i *
      hartmannExpApprox (-∑ j : Fin 6, hartmannA i j * (x.ofLp j - hartmannP i j) ^ 2)) := rfl

/-- High-fidelity quadratic ball constraint $c_h(x) = 0.25 - \sum_{j=1}^6 (0.3 - x_j)^2$ for the
6D Hartmann benchmark. -/
def hartmannConstraintHF (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  0.25 - ∑ j : Fin 6, (0.3 - x.ofLp j) ^ 2

/-- Unfolding equation for `hartmannConstraintHF`. -/
lemma hartmannConstraintHF_def (x : EuclideanSpace ℝ (Fin 6)) :
    hartmannConstraintHF x = 0.25 - ∑ j : Fin 6, (0.3 - x.ofLp j) ^ 2 := rfl

/-- Low-fidelity linear constraint $c_l(x) = 0.25 - \sum_{j=1}^6 \beta_j x_j$ for the 6D Hartmann
benchmark. -/
def hartmannConstraintLF (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  0.25 - ∑ j : Fin 6, hartmannBeta j * x.ofLp j

/-- Unfolding equation for `hartmannConstraintLF`. -/
lemma hartmannConstraintLF_def (x : EuclideanSpace ℝ (Fin 6)) :
    hartmannConstraintLF x = 0.25 - ∑ j : Fin 6, hartmannBeta j * x.ofLp j := rfl

/-- Reference optimal point
$x^* = (0.20169, 0.150011, 0.476874, 0.275332, 0.311652, 0.6573) \in [0.1, 1]^6$ of the 6D
Hartmann benchmark. -/
def hartmannRefPt : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![0.20169, 0.150011, 0.476874, 0.275332, 0.311652, 0.6573]

/-- Unfolding equation for `hartmannRefPt`. -/
lemma hartmannRefPt_def :
    hartmannRefPt = WithLp.toLp 2 ![0.20169, 0.150011, 0.476874, 0.275332, 0.311652, 0.6573] := rfl

/-- Exact zeroth-order agreement `hartmannExpApprox (-4) = Real.exp (-4)` at $\nu = -4$. -/
@[simp, grind =] theorem hartmannExpApprox_neg_four : hartmannExpApprox (-4) = Real.exp (-4) := by
  rw [hartmannExpApprox_def]
  have h0 : ((-4 : ℝ) + 4) / 9 = 0 := by norm_num
  rw [h0, mul_zero, add_zero, ← Real.exp_nat_mul]; congr 1; norm_num

/-- Exact first-order Taylor tangency `HasDerivAt hartmannExpApprox (Real.exp (-4)) (-4)` of the
low-fidelity exponential surrogate at $\nu = -4$. -/
theorem hasDerivAt_hartmannExpApprox_neg_four :
    HasDerivAt hartmannExpApprox (Real.exp (-4)) (-4) := by
  have hlin : HasDerivAt (fun ν : ℝ ↦ Real.exp (-4 / 9) + Real.exp (-4 / 9) * ((ν + 4) / 9))
      (Real.exp (-4 / 9) * (1 / 9)) (-4) := by
    have h1 : HasDerivAt (fun ν : ℝ ↦ (ν + 4) / 9) (1 / 9) (-4) := by
      simpa using ((hasDerivAt_id (-4 : ℝ)).add_const (4 : ℝ)).div_const (9 : ℝ)
    simpa using (h1.const_mul (Real.exp (-4 / 9))).const_add (Real.exp (-4 / 9))
  have hpow : HasDerivAt hartmannExpApprox
      (↑9 * (Real.exp (-4 / 9) + Real.exp (-4 / 9) * (((-4 : ℝ) + 4) / 9)) ^ (9 - 1) *
        (Real.exp (-4 / 9) * (1 / 9))) (-4) := hlin.pow 9
  have hderiv_eq :
      ↑9 * (Real.exp (-4 / 9) + Real.exp (-4 / 9) * (((-4 : ℝ) + 4) / 9)) ^ (9 - 1) *
        (Real.exp (-4 / 9) * (1 / 9)) = Real.exp (-4) := by
    have hbase : Real.exp (-4 / 9) + Real.exp (-4 / 9) * (((-4 : ℝ) + 4) / 9) =
        Real.exp (-4 / 9) := by norm_num
    have hexp9 : (Real.exp (-4 / 9)) ^ 9 = Real.exp (-4) := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hbase, ← hexp9]; push_cast; ring
  exact hderiv_eq ▸ hpow

/-- Membership of `hartmannRefPt` in `hartmannBox`. -/
theorem hartmannRefPt_mem_hartmannBox : hartmannRefPt ∈ hartmannBox := by
  rw [mem_hartmannBox_iff]; intro j; fin_cases j <;> simp [hartmannRefPt_def] <;> norm_num

/-- Strict high-fidelity feasibility $0 < c_h(x^*)$ at `hartmannRefPt`. -/
theorem hartmannConstraintHF_hartmannRefPt_pos : 0 < hartmannConstraintHF hartmannRefPt := by
  rw [hartmannConstraintHF_def, Fin.sum_univ_six]; simp only [hartmannRefPt_def]
  change 0 < 0.25 - ((0.3 - 0.20169) ^ 2 + (0.3 - 0.150011) ^ 2 + (0.3 - 0.476874) ^ 2 +
    (0.3 - 0.275332) ^ 2 + (0.3 - 0.311652) ^ 2 + (0.3 - 0.6573) ^ 2)
  norm_num

/-- Strict low-fidelity feasibility $0 < c_l(x^*)$ at `hartmannRefPt` (`Y` feasibility
correlation). -/
theorem hartmannConstraintLF_hartmannRefPt_pos : 0 < hartmannConstraintLF hartmannRefPt := by
  rw [hartmannConstraintLF_def, Fin.sum_univ_six]; simp only [hartmannBeta_def, hartmannRefPt_def]
  change 0 < 0.25 - (0.1 * 0.20169 + 0.15 * 0.150011 + (-0.17) * 0.476874 +
    0.03 * 0.275332 + (-0.01) * 0.311652 + (-0.35) * 0.6573)
  norm_num

end HartmannBenchmarks

/-! ## Section 4: ICF Design Constraints and High-Current Wedge Joint Design -/

section ICFAndWedgeDesign

/-- Two-component ICF constraint vector enforcing the fuel adiabat lower bound
$\mathrm{adiabat}(x) \ge 4.25$ and implosion-velocity upper bound
$\mathrm{vImp}(x) \le 350\,\mathrm{km/s}$. -/
def icfConstraints {X : Type*} (adiabat vImp : X → ℝ) : Fin 2 → X → ℝ :=
  ![fun x ↦ adiabat x - 4.25, fun x ↦ 350 - vImp x]

/-- Unfolding equation for `icfConstraints`. -/
lemma icfConstraints_def {X : Type*} (adiabat vImp : X → ℝ) :
    icfConstraints adiabat vImp = ![fun x ↦ adiabat x - 4.25, fun x ↦ 350 - vImp x] := rfl

/-- First ICF constraint component (`adiabat x - 4.25`). -/
@[simp, grind =] lemma icfConstraints_zero {X : Type*} (adiabat vImp : X → ℝ) (x : X) :
    icfConstraints adiabat vImp 0 x = adiabat x - 4.25 := rfl

/-- Second ICF constraint component (`350 - vImp x`). -/
@[simp, grind =] lemma icfConstraints_one {X : Type*} (adiabat vImp : X → ℝ) (x : X) :
    icfConstraints adiabat vImp 1 x = 350 - vImp x := rfl

/-- Exact equivalence between `IsFeasible (icfConstraints adiabat vImp) x` and the physical
operating window $4.25 \le \mathrm{adiabat}(x) \wedge \mathrm{vImp}(x) \le 350$. -/
@[grind =] theorem isFeasible_icfConstraints_iff {X : Type*} (adiabat vImp : X → ℝ) (x : X) :
    IsFeasible (icfConstraints adiabat vImp) x ↔ 4.25 ≤ adiabat x ∧ vImp x ≤ 350 := by
  rw [isFeasible_iff, Fin.forall_fin_two, icfConstraints_zero, icfConstraints_one]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Wedge joint design objective $P_1 = x_3$ for $x = (\theta_1, \theta_2, P_1) \in \mathbb{R}^3$.
-/
def wedgeObjective (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x.ofLp 2

/-- Unfolding equation for `wedgeObjective`. -/
lemma wedgeObjective_def (x : EuclideanSpace ℝ (Fin 3)) : wedgeObjective x = x.ofLp 2 := rfl

/-- Evaluation of `wedgeObjective`. -/
@[simp, grind =] lemma wedgeObjective_apply (x : EuclideanSpace ℝ (Fin 3)) :
    wedgeObjective x = x.ofLp 2 := rfl

/-- Three-dimensional affine bound constraint polytope for the high-current wedge joint design
problem: $30 \le \theta_1, \theta_2 \le 60$, $0.5 \le P_1 \le 1.5$, and
$\theta_1 \le \theta_2 \le \theta_1 + 8$. -/
def wedgeBoundSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x.ofLp 0 ∈ Set.Icc 30 60 ∧ x.ofLp 1 ∈ Set.Icc 30 60 ∧
    x.ofLp 2 ∈ Set.Icc 0.5 1.5 ∧ x.ofLp 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ x.ofLp 0 + 8}

/-- Unfolding equation for `wedgeBoundSet`. -/
lemma wedgeBoundSet_def : wedgeBoundSet =
    {x | x.ofLp 0 ∈ Set.Icc 30 60 ∧ x.ofLp 1 ∈ Set.Icc 30 60 ∧
      x.ofLp 2 ∈ Set.Icc 0.5 1.5 ∧ x.ofLp 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ x.ofLp 0 + 8} := rfl

/-- Membership characterization for `wedgeBoundSet`. -/
@[simp, grind =] theorem mem_wedgeBoundSet_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ wedgeBoundSet ↔ x.ofLp 0 ∈ Set.Icc 30 60 ∧ x.ofLp 1 ∈ Set.Icc 30 60 ∧
      x.ofLp 2 ∈ Set.Icc 0.5 1.5 ∧ x.ofLp 0 ≤ x.ofLp 1 ∧ x.ofLp 1 ≤ x.ofLp 0 + 8 := Iff.rfl

/-- Eight-component affine constraint vector $c(x) \ge 0$ encoding `wedgeBoundSet`. -/
def wedgeAffineConstraints : Fin 8 → EuclideanSpace ℝ (Fin 3) → ℝ :=
  ![fun x ↦ x.ofLp 0 - 30, fun x ↦ 60 - x.ofLp 0,
    fun x ↦ x.ofLp 1 - 30, fun x ↦ 60 - x.ofLp 1,
    fun x ↦ x.ofLp 2 - 0.5, fun x ↦ 1.5 - x.ofLp 2,
    fun x ↦ x.ofLp 1 - x.ofLp 0, fun x ↦ x.ofLp 0 + 8 - x.ofLp 1]

/-- Unfolding equation for `wedgeAffineConstraints`. -/
lemma wedgeAffineConstraints_def : wedgeAffineConstraints =
    ![fun x ↦ x.ofLp 0 - 30, fun x ↦ 60 - x.ofLp 0,
      fun x ↦ x.ofLp 1 - 30, fun x ↦ 60 - x.ofLp 1,
      fun x ↦ x.ofLp 2 - 0.5, fun x ↦ 1.5 - x.ofLp 2,
      fun x ↦ x.ofLp 1 - x.ofLp 0, fun x ↦ x.ofLp 0 + 8 - x.ofLp 1] := rfl

/-- Equivalence between `IsFeasible wedgeAffineConstraints x` and `x ∈ wedgeBoundSet`. -/
theorem isFeasible_wedgeAffineConstraints_iff (x : EuclideanSpace ℝ (Fin 3)) :
    IsFeasible wedgeAffineConstraints x ↔ x ∈ wedgeBoundSet := by
  rw [isFeasible_iff, mem_wedgeBoundSet_iff]
  constructor
  · intro h
    have h0 : 0 ≤ x.ofLp 0 - 30 := h 0
    have h1 : 0 ≤ 60 - x.ofLp 0 := h 1
    have h2 : 0 ≤ x.ofLp 1 - 30 := h 2
    have h3 : 0 ≤ 60 - x.ofLp 1 := h 3
    have h4 : 0 ≤ x.ofLp 2 - 0.5 := h 4
    have h5 : 0 ≤ 1.5 - x.ofLp 2 := h 5
    have h6 : 0 ≤ x.ofLp 1 - x.ofLp 0 := h 6
    have h7 : 0 ≤ x.ofLp 0 + 8 - x.ofLp 1 := h 7
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩, ⟨hx2a, hx2b⟩, hle1, hle2⟩ j
    fin_cases j <;> simp only [wedgeAffineConstraints_def] <;> dsimp <;> linarith

/-- Initial design configuration $(\theta_1, \theta_2, P_1) = (45, 45, 0.75)$ for the wedge joint
optimization problem. -/
def wedgeInitDesign : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![45, 45, 0.75]

/-- Unfolding equation for `wedgeInitDesign`. -/
lemma wedgeInitDesign_def : wedgeInitDesign = WithLp.toLp 2 ![45, 45, 0.75] := rfl

/-- Reported optimal design $(\theta_1, \theta_2, P_1) = (30, 31.9583, 0.7527)$ for the wedge joint
optimization problem. -/
def wedgeReportedOpt : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![30, 31.9583, 0.7527]

/-- Unfolding equation for `wedgeReportedOpt`. -/
lemma wedgeReportedOpt_def : wedgeReportedOpt = WithLp.toLp 2 ![30, 31.9583, 0.7527] := rfl

/-- Membership of `wedgeInitDesign` in `wedgeBoundSet`. -/
theorem wedgeInitDesign_mem_wedgeBoundSet : wedgeInitDesign ∈ wedgeBoundSet := by
  rw [mem_wedgeBoundSet_iff]; simp only [wedgeInitDesign_def, Set.mem_Icc]
  change (30 ≤ (45 : ℝ) ∧ (45 : ℝ) ≤ 60) ∧ (30 ≤ (45 : ℝ) ∧ (45 : ℝ) ≤ 60) ∧
    (0.5 ≤ (0.75 : ℝ) ∧ (0.75 : ℝ) ≤ 1.5) ∧ (45 : ℝ) ≤ 45 ∧ (45 : ℝ) ≤ 45 + 8
  norm_num

/-- Membership of `wedgeReportedOpt` in `wedgeBoundSet`. -/
theorem wedgeReportedOpt_mem_wedgeBoundSet : wedgeReportedOpt ∈ wedgeBoundSet := by
  rw [mem_wedgeBoundSet_iff]; simp only [wedgeReportedOpt_def, Set.mem_Icc]
  change (30 ≤ (30 : ℝ) ∧ (30 : ℝ) ≤ 60) ∧ (30 ≤ (31.9583 : ℝ) ∧ (31.9583 : ℝ) ≤ 60) ∧
    (0.5 ≤ (0.7527 : ℝ) ∧ (0.7527 : ℝ) ≤ 1.5) ∧ (30 : ℝ) ≤ 31.9583 ∧ (31.9583 : ℝ) ≤ 30 + 8
  norm_num

/-- Convexity of the affine wedge design polytope `wedgeBoundSet` over `ℝ`. -/
theorem convex_wedgeBoundSet : Convex ℝ wedgeBoundSet := by
  rintro x ⟨⟨hx0a, hx0b⟩, ⟨hx1a, hx1b⟩, ⟨hx2a, hx2b⟩, hxle1, hxle2⟩
    y ⟨⟨hy0a, hy0b⟩, ⟨hy1a, hy1b⟩, ⟨hy2a, hy2b⟩, hyle1, hyle2⟩ a b ha hb hab
  rw [mem_wedgeBoundSet_iff]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
  exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩,
    ⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩

/-- Compactness of `wedgeBoundSet` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_wedgeBoundSet : IsCompact wedgeBoundSet := by
  let B : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | ∀ j : Fin 3, x.ofLp j ∈ Icc (![30, 30, 0.5] j) (![60, 60, 1.5] j)}
  have hB : IsCompact B := isCompact_euclideanBox ![30, 30, 0.5] ![60, 60, 1.5]
  have hsub : wedgeBoundSet ⊆ B := fun x hx j ↦ by
    rcases (mem_wedgeBoundSet_iff x).mp hx with ⟨h0, h1, h2, _, _⟩
    fin_cases j <;> assumption
  have hc0 := continuous_ofLp_coord (n := 3) 0
  have hc1 := continuous_ofLp_coord (n := 3) 1
  have hc2 := continuous_ofLp_coord (n := 3) 2
  have hclosed : IsClosed wedgeBoundSet := by
    have heq : wedgeBoundSet =
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 0) ⁻¹' Icc 30 60 ∩
        ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 1) ⁻¹' Icc 30 60 ∩
        ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 2) ⁻¹' Icc 0.5 1.5 ∩
        ({x | x.ofLp 0 ≤ x.ofLp 1} ∩ {x | x.ofLp 1 ≤ x.ofLp 0 + 8}))) := by
      ext x; simp [wedgeBoundSet_def]
    exact heq ▸ (isClosed_Icc.preimage hc0).inter ((isClosed_Icc.preimage hc1).inter
      ((isClosed_Icc.preimage hc2).inter
        ((isClosed_le hc0 hc1).inter (isClosed_le hc1 (hc0.add continuous_const)))))
  exact hB.of_isClosed_subset hclosed hsub

/-- Piecewise-linear bolt preload schedule $p_1(t)$ ramping linearly from $0$ to $P_1$ over
$t \in [0, 5]$ and holding constant at $P_1$ for $t \ge 5$. -/
noncomputable def wedgePreload1 (P₁ t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 5 then (P₁ / 5) * t else P₁

/-- Unfolding equation for `wedgePreload1`. -/
lemma wedgePreload1_def (P₁ t : ℝ) :
    wedgePreload1 P₁ t = if t ≤ 0 then 0 else if t ≤ 5 then (P₁ / 5) * t else P₁ := rfl

/-- Piecewise-linear magnetic pressure schedule $p_2(t)$ remaining $0$ for $t \le 5$, ramping
linearly from $0$ to $2$ over $t \in [5, 10]$, and holding constant at $2$ for $t \ge 10$. -/
noncomputable def wedgePreload2 (t : ℝ) : ℝ :=
  if t ≤ 5 then 0 else if t ≤ 10 then (2 / 5) * (t - 5) else 2

/-- Unfolding equation for `wedgePreload2`. -/
lemma wedgePreload2_def (t : ℝ) :
    wedgePreload2 t = if t ≤ 5 then 0 else if t ≤ 10 then (2 / 5) * (t - 5) else 2 := rfl

private lemma wedgePreload1_eq_clamp (P₁ t : ℝ) :
    wedgePreload1 P₁ t = P₁ * max 0 (min (t / 5) 1) := by
  rw [wedgePreload1_def]; split_ifs with ht0 ht5
  · rw [min_eq_left (by linarith), max_eq_left (by linarith), mul_zero]
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith), max_eq_right zero_le_one, mul_one]

private lemma wedgePreload2_eq_clamp (t : ℝ) :
    wedgePreload2 t = 2 * max 0 (min ((t - 5) / 5) 1) := by
  rw [wedgePreload2_def]; split_ifs with ht5 ht10
  · rw [min_eq_left (by linarith), max_eq_left (by linarith), mul_zero]
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith), max_eq_right zero_le_one, mul_one]

/-- Continuity of `wedgePreload1 P₁` in time $t \in \mathbb{R}$. -/
theorem continuous_wedgePreload1 (P₁ : ℝ) : Continuous (wedgePreload1 P₁) := by
  rw [show wedgePreload1 P₁ = fun t ↦ P₁ * max 0 (min (t / 5) 1) from
    funext (wedgePreload1_eq_clamp P₁)]; fun_prop

/-- Continuity of `wedgePreload2` in time $t \in \mathbb{R}$. -/
theorem continuous_wedgePreload2 : Continuous wedgePreload2 := by
  rw [show wedgePreload2 = fun t ↦ 2 * max 0 (min ((t - 5) / 5) 1) from
    funext wedgePreload2_eq_clamp]; fun_prop

/-- Nonnegativity of `wedgePreload1 P₁ t` whenever $0 \le P_1$. -/
theorem wedgePreload1_nonneg {P₁ : ℝ} (hP₁ : 0 ≤ P₁) (t : ℝ) : 0 ≤ wedgePreload1 P₁ t := by
  rw [wedgePreload1_eq_clamp]; exact mul_nonneg hP₁ (le_max_left 0 _)

/-- Nonnegativity of `wedgePreload2 t` for all $t \in \mathbb{R}$. -/
theorem wedgePreload2_nonneg (t : ℝ) : 0 ≤ wedgePreload2 t := by
  rw [wedgePreload2_eq_clamp]; exact mul_nonneg zero_le_two (le_max_left 0 _)

/-- Exact evaluation of `wedgePreload1` on $[0, 5]$. -/
theorem wedgePreload1_of_mem_Icc (P₁ : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 5) :
    wedgePreload1 P₁ t = (P₁ / 5) * t := by
  rcases ht with ⟨ht0, ht5⟩; rw [wedgePreload1_def]; split_ifs with h0
  · rw [le_antisymm h0 ht0]; ring
  · rfl

/-- Exact evaluation of `wedgePreload2` on $[5, 10]$. -/
theorem wedgePreload2_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc 5 10) :
    wedgePreload2 t = (2 / 5) * (t - 5) := by
  rcases ht with ⟨ht5, ht10⟩; rw [wedgePreload2_def]; split_ifs with h5
  · rw [le_antisymm h5 ht5]; ring
  · rfl

/-- At $t = 0$, `wedgePreload1 P₁ 0 = 0`. -/
@[simp, grind =] theorem wedgePreload1_zero (P₁ : ℝ) : wedgePreload1 P₁ 0 = 0 := by
  simp [wedgePreload1_def]

/-- At $t = 5$, `wedgePreload1 P₁ 5 = P₁`. -/
@[simp, grind =] theorem wedgePreload1_five (P₁ : ℝ) : wedgePreload1 P₁ 5 = P₁ := by
  rw [wedgePreload1_def]; norm_num

/-- At $t = 10$, `wedgePreload1 P₁ 10 = P₁`. -/
@[simp, grind =] theorem wedgePreload1_ten (P₁ : ℝ) : wedgePreload1 P₁ 10 = P₁ := by
  rw [wedgePreload1_def]; norm_num

/-- At $t = 0$, `wedgePreload2 0 = 0`. -/
@[simp, grind =] theorem wedgePreload2_zero : wedgePreload2 0 = 0 := by
  rw [wedgePreload2_def]; norm_num

/-- At $t = 5$, `wedgePreload2 5 = 0`. -/
@[simp, grind =] theorem wedgePreload2_five : wedgePreload2 5 = 0 := by
  rw [wedgePreload2_def]; norm_num

/-- At $t = 10$, `wedgePreload2 10 = 2`. -/
@[simp, grind =] theorem wedgePreload2_ten : wedgePreload2 10 = 2 := by
  rw [wedgePreload2_def]; norm_num

/-- Fine-to-segment contact pressure averaging operator grouping the $22$ refined-mesh contact
elements pairwise into $11$ element segments on $\gamma_c^{(2)}$. -/
noncomputable def wedgeFineToSegmentPressure (fineElem : Fin 22 → ℝ) (seg : Fin 11) : ℝ :=
  (fineElem ⟨2 * seg.val, by omega⟩ + fineElem ⟨2 * seg.val + 1, by omega⟩) / 2

/-- Unfolding equation for `wedgeFineToSegmentPressure`. -/
lemma wedgeFineToSegmentPressure_def (fineElem : Fin 22 → ℝ) (seg : Fin 11) :
    wedgeFineToSegmentPressure fineElem seg =
      (fineElem ⟨2 * seg.val, by omega⟩ + fineElem ⟨2 * seg.val + 1, by omega⟩) / 2 := rfl

/-- Evaluation of `wedgeFineToSegmentPressure`. -/
@[simp, grind =] lemma wedgeFineToSegmentPressure_apply (fineElem : Fin 22 → ℝ) (seg : Fin 11) :
    wedgeFineToSegmentPressure fineElem seg =
      (fineElem ⟨2 * seg.val, by omega⟩ + fineElem ⟨2 * seg.val + 1, by omega⟩) / 2 := rfl

/-- Constant-field preservation under `wedgeFineToSegmentPressure`. -/
theorem wedgeFineToSegmentPressure_const (p : ℝ) (seg : Fin 11) :
    wedgeFineToSegmentPressure (fun _ ↦ p) seg = p := by
  rw [wedgeFineToSegmentPressure_def]; ring

/-- Mean-pressure conservation between the $22$-element fine contact discretization and the
$11$-segment representation. -/
theorem sum_wedgeFineToSegmentPressure (fineElem : Fin 22 → ℝ) :
    2 * (∑ seg : Fin 11, wedgeFineToSegmentPressure fineElem seg) =
      ∑ e : Fin 22, fineElem e := by
  let hequiv : Fin 11 × Fin 2 ≃ Fin 22 :=
    { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun e ↦ (⟨e.val / 2, by omega⟩, ⟨e.val % 2, by omega⟩)
      left_inv := fun ⟨s, b⟩ ↦ by ext <;> dsimp <;> omega
      right_inv := fun e ↦ by ext; dsimp; omega }
  rw [← hequiv.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun seg _ ↦ ?_
  rw [Fin.sum_univ_two, wedgeFineToSegmentPressure_def]
  dsimp [hequiv]; ring

/-- Fine-mesh bound transfer: lower bounds $1 \le p_e$ on the first $8$ fine elements
($s \in [0, 0.4 D]$) and upper bounds $p_e \le 20$ on all $22$ fine elements imply the $11$-segment
pressure bounds. -/
theorem wedgeFineToSegmentPressure_bounds {fineElem : Fin 22 → ℝ}
    (hlo : ∀ e : Fin 22, e.val < 8 → 1 ≤ fineElem e)
    (hhi : ∀ e : Fin 22, fineElem e ≤ 20) :
    (∀ seg : Fin 11, seg.val < 4 → 1 ≤ wedgeFineToSegmentPressure fineElem seg) ∧
      (∀ seg : Fin 11, wedgeFineToSegmentPressure fineElem seg ≤ 20) := by
  refine ⟨fun seg hseg ↦ ?_, fun seg ↦ ?_⟩
  · rw [wedgeFineToSegmentPressure_def]
    linarith [hlo ⟨2 * seg.val, by omega⟩ (by dsimp; omega),
      hlo ⟨2 * seg.val + 1, by omega⟩ (by dsimp; omega)]
  · rw [wedgeFineToSegmentPressure_def]
    linarith [hhi ⟨2 * seg.val, by omega⟩, hhi ⟨2 * seg.val + 1, by omega⟩]

/-- Single-time-step 15-component element-segment contact pressure constraint vector:
indices $0, \dots, 3$ enforce $\lambda_i^e \ge 1$ on the first $4$ segments ($s \in [0, 0.4 D]$),
and indices $4, \dots, 14$ enforce $\lambda_i^e \le 20$ across all $11$ segments. -/
def wedgeStepPressureConstraints {X : Type*} (pSeg : X → Fin 11 → ℝ) : Fin 15 → X → ℝ :=
  fun k x ↦
    if hk : k.val < 4 then pSeg x ⟨k.val, by omega⟩ - 1 else 20 - pSeg x ⟨k.val - 4, by omega⟩

/-- Unfolding equation for `wedgeStepPressureConstraints`. -/
lemma wedgeStepPressureConstraints_def {X : Type*} (pSeg : X → Fin 11 → ℝ) (k : Fin 15) (x : X) :
    wedgeStepPressureConstraints pSeg k x =
      if hk : k.val < 4 then
        pSeg x ⟨k.val, by omega⟩ - 1
      else
        20 - pSeg x ⟨k.val - 4, by omega⟩ := rfl

/-- Characterization of single-step contact-pressure feasibility in terms of the lower bound
$p_l = 1$ on the first $4$ segments and upper bound $p_u = 20$ on all $11$ segments. -/
theorem isFeasible_wedgeStepPressureConstraints_iff {X : Type*} (pSeg : X → Fin 11 → ℝ) (x : X) :
    IsFeasible (wedgeStepPressureConstraints pSeg) x ↔
      (∀ seg : Fin 11, seg.val < 4 → 1 ≤ pSeg x seg) ∧ (∀ seg : Fin 11, pSeg x seg ≤ 20) := by
  rw [isFeasible_iff]
  constructor
  · intro h
    refine ⟨fun seg hseg ↦ ?_, fun seg ↦ ?_⟩
    · have hk := h ⟨seg.val, by omega⟩
      rw [wedgeStepPressureConstraints_def, dite_eq_left hseg] at hk; linarith
    · have hk := h ⟨seg.val + 4, by omega⟩
      have hnot : ¬seg.val + 4 < 4 := by omega
      rw [wedgeStepPressureConstraints_def, dite_eq_right hnot] at hk
      have hidx : (⟨seg.val + 4 - 4, by omega⟩ : Fin 11) = seg := by ext; dsimp; omega
      rw [hidx] at hk; linarith
  · rintro ⟨hlo, hhi⟩ k
    rw [wedgeStepPressureConstraints_def]
    split_ifs with hk
    · linarith [hlo ⟨k.val, by omega⟩ hk]
    · linarith [hhi ⟨k.val - 4, by omega⟩]

/-- Two-step ($t \in \{5, 10\}$) 30-component element-segment contact pressure constraint vector
combining `wedgeStepPressureConstraints` at $t = 5$ and $t = 10$. -/
def wedgePressureConstraints {X : Type*} (p5 p10 : X → Fin 11 → ℝ) : Fin 30 → X → ℝ :=
  fun k x ↦
    if hk : k.val < 15 then
      wedgeStepPressureConstraints p5 ⟨k.val, hk⟩ x
    else
      wedgeStepPressureConstraints p10 ⟨k.val - 15, by omega⟩ x

/-- Unfolding equation for `wedgePressureConstraints`. -/
lemma wedgePressureConstraints_def {X : Type*} (p5 p10 : X → Fin 11 → ℝ) (k : Fin 30) (x : X) :
    wedgePressureConstraints p5 p10 k x =
      if hk : k.val < 15 then
        wedgeStepPressureConstraints p5 ⟨k.val, hk⟩ x
      else
        wedgeStepPressureConstraints p10 ⟨k.val - 15, by omega⟩ x := rfl

/-- Exact characterization of two-step ($t = 5$ and $t = 10$) element-segment contact pressure
feasibility. -/
theorem isFeasible_wedgePressureConstraints_iff {X : Type*} (p5 p10 : X → Fin 11 → ℝ) (x : X) :
    IsFeasible (wedgePressureConstraints p5 p10) x ↔
      ((∀ seg : Fin 11, seg.val < 4 → 1 ≤ p5 x seg) ∧ (∀ seg : Fin 11, p5 x seg ≤ 20)) ∧
        ((∀ seg : Fin 11, seg.val < 4 → 1 ≤ p10 x seg) ∧ (∀ seg : Fin 11, p10 x seg ≤ 20)) := by
  rw [← isFeasible_wedgeStepPressureConstraints_iff p5 x,
    ← isFeasible_wedgeStepPressureConstraints_iff p10 x,
    isFeasible_iff, isFeasible_iff, isFeasible_iff]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
    · simpa [wedgePressureConstraints_def, j.isLt] using h ⟨j.val, by omega⟩
    · have hnot : ¬j.val + 15 < 15 := by omega
      have hk := h ⟨j.val + 15, by omega⟩
      rw [wedgePressureConstraints_def, dite_eq_right hnot] at hk
      have hidx : (⟨j.val + 15 - 15, by omega⟩ : Fin 15) = j := by ext; dsimp; omega
      rwa [hidx] at hk
  · rintro ⟨h5, h10⟩ k
    rw [wedgePressureConstraints_def]; split_ifs with hk
    · exact h5 ⟨k.val, hk⟩
    · exact h10 ⟨k.val - 15, by omega⟩

end ICFAndWedgeDesign

/-! ## Section 5: End-to-End Intended-Domain Non-Vacuity on Constrained Branin -/

section EndToEndNonVacuity

private lemma continuous_expectedViolation_comp {X : Type*} [TopologicalSpace X] {μcj σcj : X → ℝ}
    (hμ : Continuous μcj) (hσ : Continuous σcj) (hσ_pos : ∀ x, 0 < σcj x) :
    Continuous (fun x ↦ expectedViolation (μcj x) (σcj x)) := by
  have heq : (fun x ↦ expectedViolation (μcj x) (σcj x)) =
      fun x ↦ expectedImprovement 0 (μcj x) (max (σcj x) 0) := by
    ext x
    rw [expectedViolation_eq_expectedImprovement (μcj x) (hσ_pos x), max_eq_left (hσ_pos x).le]
  exact heq ▸ (continuous_expectedImprovement_max_zero 0).comp (hμ.prodMk hσ)

private lemma continuous_emi_comp {X : Type*} [TopologicalSpace X] {m : ℕ}
    (yRef : ℝ) (cRef : Fin m → ℝ) (α : ℝ) {μf σf : X → ℝ} {μc σc : X → Fin m → ℝ}
    (hμf : Continuous μf) (hσf : Continuous σf) (hσf_nn : ∀ x, 0 ≤ σf x)
    (hμc : ∀ j, Continuous fun x ↦ μc x j) (hσc : ∀ j, Continuous fun x ↦ σc x j)
    (hσc_pos : ∀ x j, 0 < σc x j) :
    Continuous (fun x ↦ emi yRef cRef α (μf x) (σf x) (μc x) (σc x)) := by
  have heq : (fun x ↦ emi yRef cRef α (μf x) (σf x) (μc x) (σc x)) =
      fun x ↦ expectedImprovement yRef (μf x) (max (σf x) 0) + α * (∑ j : Fin m, cRef j) +
        α * ∑ j : Fin m, -expectedViolation (μc x j) (σc x j) := by
    ext x; rw [emi_def, max_eq_left (hσf_nn x)]; congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [expectedViolation_def]; ring
  rw [heq]
  have hei : Continuous (fun x ↦ expectedImprovement yRef (μf x) (max (σf x) 0)) :=
    (continuous_expectedImprovement_max_zero yRef).comp (hμf.prodMk hσf)
  have hviol : ∀ j : Fin m, Continuous (fun x ↦ expectedViolation (μc x j) (σc x j)) :=
    fun j ↦ continuous_expectedViolation_comp (hμc j) (hσc j) fun x ↦ hσc_pos x j
  have hsum : Continuous (fun x ↦ ∑ j : Fin m, -expectedViolation (μc x j) (σc x j)) := by
    fun_prop
  exact (hei.add continuous_const).add (continuous_const.mul hsum)

private lemma continuous_cucbMin_comp {X : Type*} [TopologicalSpace X] {m : ℕ}
    (α β : ℝ) {μf σf : X → ℝ} {μc σc : X → Fin m → ℝ}
    (hμf : Continuous μf) (hσf : Continuous σf)
    (hμc : ∀ j, Continuous fun x ↦ μc x j) (hσc : ∀ j, Continuous fun x ↦ σc x j)
    (hσc_pos : ∀ x j, 0 < σc x j) :
    Continuous (fun x ↦ cucbMin α β (μf x) (σf x) (μc x) (σc x)) := by
  have heq : (fun x ↦ cucbMin α β (μf x) (σf x) (μc x) (σc x)) =
      fun x ↦ -(μf x + α * ∑ j : Fin m, expectedViolation (μc x j) (σc x j)) +
        Real.sqrt β * (σf x + α * ∑ j : Fin m, σc x j) :=
    funext fun x ↦ cucbMin_def α β (μf x) (σf x) (μc x) (σc x)
  rw [heq]
  have hv : ∀ j : Fin m, Continuous (fun x ↦ expectedViolation (μc x j) (σc x j)) :=
    fun j ↦ continuous_expectedViolation_comp (hμc j) (hσc j) fun x ↦ hσc_pos x j
  have hviol : Continuous (fun x ↦ ∑ j : Fin m, expectedViolation (μc x j) (σc x j)) := by
    fun_prop
  have hstd : Continuous (fun x ↦ ∑ j : Fin m, σc x j) := by fun_prop
  exact (hμf.add (continuous_const.mul hviol)).neg.add
    (continuous_const.mul (hσf.add (continuous_const.mul hstd)))

/-- Two strictly infeasible initial corner samples $(-5, 0)$ and $(10, 0)$ in `braninBox` for the
correlated constrained Branin benchmark. -/
def braninInfeasPts : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-5, 0], WithLp.toLp 2 ![10, 0]]

/-- Unfolding equation for `braninInfeasPts`. -/
lemma braninInfeasPts_def :
    braninInfeasPts = ![WithLp.toLp 2 ![-5, 0], WithLp.toLp 2 ![10, 0]] := rfl

/-- First infeasible initial sample `(-5, 0)`. -/
@[simp, grind =] lemma braninInfeasPts_zero : braninInfeasPts 0 = WithLp.toLp 2 ![-5, 0] := rfl

/-- Second infeasible initial sample `(10, 0)`. -/
@[simp, grind =] lemma braninInfeasPts_one : braninInfeasPts 1 = WithLp.toLp 2 ![10, 0] := rfl

/-- Initial high-fidelity Branin objective observations on `braninInfeasPts`. -/
noncomputable def braninInitObjObs : Fin 2 → ℝ := fun i ↦ braninHF (braninInfeasPts i)

/-- Unfolding equation for `braninInitObjObs`. -/
lemma braninInitObjObs_def : braninInitObjObs = fun i ↦ braninHF (braninInfeasPts i) := rfl

/-- Initial high-fidelity Branin constraint observations (`m = 1`) on `braninInfeasPts`. -/
noncomputable def braninInitConObs : Fin 2 → Fin 1 → ℝ :=
  fun i _ ↦ braninConstraintHF12 (braninInfeasPts i)

/-- Unfolding equation for `braninInitConObs`. -/
lemma braninInitConObs_def :
    braninInitConObs = fun i _ ↦ braninConstraintHF12 (braninInfeasPts i) := rfl

private lemma braninConstraintHF12_infeasPts_neg (i : Fin 2) :
    braninConstraintHF12 (braninInfeasPts i) < 0 := by
  fin_cases i
  · dsimp; rw [braninConstraintHF12_def]
    have hgt : 1.8 < Real.sqrt (((-5 : ℝ) + 2) ^ 2 + ((0 : ℝ) - 12) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    change 1.8 - Real.sqrt (((-5 : ℝ) + 2) ^ 2 + ((0 : ℝ) - 12) ^ 2) < 0; linarith
  · dsimp; rw [braninConstraintHF12_def]
    have hgt : 1.8 < Real.sqrt (((10 : ℝ) + 2) ^ 2 + ((0 : ℝ) - 12) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    change 1.8 - Real.sqrt (((10 : ℝ) + 2) ^ 2 + ((0 : ℝ) - 12) ^ 2) < 0; linarith

/-- End-to-end intended-domain non-vacuity theorem on the constrained Branin benchmark
(`braninBox`, `braninHF`, `braninConstraintHF12`) with initial samples `braninInfeasPts`, kernel
`seKernel 1`, observation noise $\sigma = 1$, initial penalty $\alpha_0 = 1$, penalty growth ratio
$c_\alpha = 1.1$, feasibility switching threshold $N_f = 2$, and exploration weight $\beta_1 = 1$:
1. Both initial samples lie in `braninBox` and are strictly infeasible, so
   `feasibleSampleIndices braninInitConObs = ∅` and ECI's feasible-sample precondition is false.
2. `gpNoisyCov (seKernel 1) braninInfeasPts 1` is positive definite and
   `0 < gpPosteriorVar (seKernel 1) braninInfeasPts 1 x` holds for every $x \in \mathbb{R}^2$.
3. Under `aeciBetaRule 0 2` (matching `(feasibleSampleIndices braninInitConObs).card = 0`), the
   AECI acquisition function equals `emi` identically, is continuous on `braninBox`, and attains a
   global maximum on `braninBox`.
4. The minimization CUCB acquisition function `cucbMin` is continuous on `braninBox` and attains a
   global maximum on `braninBox`.
5. Selecting a merit-minimizing sample index from the initial dataset and applying `penaltyUpdate`
   (and `penaltyUpdateLoop`) strictly increases $\alpha_0 = 1$ to $1.1$. -/
theorem branin_cmfbo_infeasible_start_nonvacuity :
    let μf : EuclideanSpace ℝ (Fin 2) → ℝ :=
      gpPosteriorMean (seKernel 1) braninInfeasPts 1 braninInitObjObs
    let σf : EuclideanSpace ℝ (Fin 2) → ℝ :=
      gpPosteriorStd (seKernel 1) braninInfeasPts 1
    let μc : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ :=
      fun x j ↦ gpPosteriorMean (seKernel 1) braninInfeasPts 1 (fun i ↦ braninInitConObs i j) x
    let σc : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ :=
      fun x _ ↦ gpPosteriorStd (seKernel 1) braninInfeasPts 1 x
    ((∀ i : Fin 2,
        braninInfeasPts i ∈ braninBox ∧
          ¬IsFeasible (fun _ : Fin 1 ↦ braninConstraintHF12) (braninInfeasPts i)) ∧
      feasibleSampleIndices braninInitConObs = ∅ ∧
      ¬(feasibleSampleIndices braninInitConObs).Nonempty) ∧
    ((gpNoisyCov (seKernel 1) braninInfeasPts 1).PosDef ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), 0 < gpPosteriorVar (seKernel 1) braninInfeasPts 1 x) ∧
    (∀ (yPlus : ℝ) (iRef : Fin 2),
      (∀ x : EuclideanSpace ℝ (Fin 2),
        aeci (aeciBetaRule 0 2) yPlus (braninInitObjObs iRef) (braninInitConObs iRef) 1
            (μf x) (σf x) (μc x) (σc x) =
          emi (braninInitObjObs iRef) (braninInitConObs iRef) 1 (μf x) (σf x) (μc x) (σc x)) ∧
      ContinuousOn
        (fun x ↦ aeci (aeciBetaRule 0 2) yPlus (braninInitObjObs iRef) (braninInitConObs iRef) 1
          (μf x) (σf x) (μc x) (σc x))
        braninBox ∧
      ∃ xNext ∈ braninBox,
        IsMaxOn
          (fun x ↦ aeci (aeciBetaRule 0 2) yPlus (braninInitObjObs iRef) (braninInitConObs iRef) 1
            (μf x) (σf x) (μc x) (σc x))
          braninBox xNext) ∧
    (ContinuousOn (fun x ↦ cucbMin 1 1 (μf x) (σf x) (μc x) (σc x)) braninBox ∧
      ∃ xNext ∈ braninBox,
        IsMaxOn (fun x ↦ cucbMin 1 1 (μf x) (σf x) (μc x) (σc x)) braninBox xNext) ∧
    (∃ iMin : Fin 2,
      (∀ i : Fin 2,
        observedMerit braninInitObjObs braninInitConObs 1 iMin ≤
          observedMerit braninInitObjObs braninInitConObs 1 i) ∧
      penaltyUpdate (braninInitConObs iMin) 1.1 1 = 1.1 ∧
      penaltyUpdateLoop (braninInitConObs iMin) 1.1 1 = 1.1 ∧
      1 < penaltyUpdate (braninInitConObs iMin) 1.1 1) := by
  dsimp only
  have hk : IsPosSemidefKernel (seKernel (n := 2) 1) := isPosSemidefKernel_seKernel one_ne_zero
  have hvar_pos :
      ∀ x : EuclideanSpace ℝ (Fin 2), 0 < gpPosteriorVar (seKernel 1) braninInfeasPts 1 x :=
    fun x ↦ (gpPosteriorVar_seKernel_strict_bounds one_ne_zero braninInfeasPts one_ne_zero x).1
  have hstd_pos :
      ∀ x : EuclideanSpace ℝ (Fin 2), 0 < gpPosteriorStd (seKernel 1) braninInfeasPts 1 x :=
    fun x ↦ gpPosteriorStd_def (seKernel 1) braninInfeasPts 1 x ▸ Real.sqrt_pos.mpr (hvar_pos x)
  have hμf_cont : Continuous (gpPosteriorMean (seKernel 1) braninInfeasPts 1 braninInitObjObs) :=
    continuous_gpPosteriorMean_seKernel 1 braninInfeasPts 1 braninInitObjObs
  have hσf_cont : Continuous (gpPosteriorStd (seKernel 1) braninInfeasPts 1) :=
    continuous_gpPosteriorStd_seKernel 1 braninInfeasPts 1
  have hμc_cont : ∀ j : Fin 1, Continuous fun x ↦
      gpPosteriorMean (seKernel 1) braninInfeasPts 1 (fun i ↦ braninInitConObs i j) x :=
    fun j ↦ continuous_gpPosteriorMean_seKernel 1 braninInfeasPts 1
      (fun i ↦ braninInitConObs i j)
  have hσc_cont :
      ∀ _ : Fin 1, Continuous fun x ↦ gpPosteriorStd (seKernel 1) braninInfeasPts 1 x :=
    fun _ ↦ hσf_cont
  have hinfeas_obs : ∀ i : Fin 2, ¬∀ j : Fin 1, 0 ≤ braninInitConObs i j := fun i hall ↦ by
    have h0 := hall 0
    rw [braninInitConObs_def] at h0
    linarith [braninConstraintHF12_infeasPts_neg i]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hpts : ∀ i : Fin 2, braninInfeasPts i ∈ braninBox ∧
        ¬IsFeasible (fun _ : Fin 1 ↦ braninConstraintHF12) (braninInfeasPts i) := fun i ↦
      ⟨by fin_cases i <;> simp [braninInfeasPts_def, braninBox_def] <;> norm_num,
        fun hf ↦ by linarith [(isFeasible_iff _ _).mp hf 0, braninConstraintHF12_infeasPts_neg i]⟩
    have hempty : feasibleSampleIndices braninInitConObs = ∅ := by
      ext i; simp only [mem_feasibleSampleIndices_iff, Finset.notMem_empty, iff_false]
      exact hinfeas_obs i
    exact ⟨hpts, hempty, by simp [hempty]⟩
  · exact ⟨posDef_gpNoisyCov_of_ne_zero hk braninInfeasPts one_ne_zero, hvar_pos⟩
  · intro yPlus iRef
    have haeci_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
        aeci (aeciBetaRule 0 2) yPlus (braninInitObjObs iRef) (braninInitConObs iRef) 1
            (gpPosteriorMean (seKernel 1) braninInfeasPts 1 braninInitObjObs x)
            (gpPosteriorStd (seKernel 1) braninInfeasPts 1 x)
            (fun j ↦ gpPosteriorMean (seKernel 1) braninInfeasPts 1
              (fun i ↦ braninInitConObs i j) x)
            (fun _ ↦ gpPosteriorStd (seKernel 1) braninInfeasPts 1 x) =
          emi (braninInitObjObs iRef) (braninInitConObs iRef) 1
            (gpPosteriorMean (seKernel 1) braninInfeasPts 1 braninInitObjObs x)
            (gpPosteriorStd (seKernel 1) braninInfeasPts 1 x)
            (fun j ↦ gpPosteriorMean (seKernel 1) braninInfeasPts 1
              (fun i ↦ braninInitConObs i j) x)
            (fun _ ↦ gpPosteriorStd (seKernel 1) braninInfeasPts 1 x) :=
      fun _ ↦ aeci_betaRule_zero_feasible (by omega) yPlus _ _ 1 _ _ _ _
    have hemi_cont := continuous_emi_comp (braninInitObjObs iRef) (braninInitConObs iRef) 1
      hμf_cont hσf_cont (fun x ↦ (hstd_pos x).le) hμc_cont hσc_cont (fun x _ ↦ hstd_pos x)
    have haeci_cont : ContinuousOn
        (fun x ↦ aeci (aeciBetaRule 0 2) yPlus (braninInitObjObs iRef) (braninInitConObs iRef) 1
          (gpPosteriorMean (seKernel 1) braninInfeasPts 1 braninInitObjObs x)
          (gpPosteriorStd (seKernel 1) braninInfeasPts 1 x)
          (fun j ↦ gpPosteriorMean (seKernel 1) braninInfeasPts 1
            (fun i ↦ braninInitConObs i j) x)
          (fun _ ↦ gpPosteriorStd (seKernel 1) braninInfeasPts 1 x))
        braninBox := ((funext haeci_eq).symm ▸ hemi_cont).continuousOn
    exact ⟨haeci_eq, haeci_cont, isCompact_braninBox.exists_isMaxOn braninBox_nonempty haeci_cont⟩
  · have hcucb_cont : ContinuousOn
        (fun x ↦ cucbMin 1 1
          (gpPosteriorMean (seKernel 1) braninInfeasPts 1 braninInitObjObs x)
          (gpPosteriorStd (seKernel 1) braninInfeasPts 1 x)
          (fun j ↦ gpPosteriorMean (seKernel 1) braninInfeasPts 1
            (fun i ↦ braninInitConObs i j) x)
          (fun _ ↦ gpPosteriorStd (seKernel 1) braninInfeasPts 1 x))
        braninBox :=
      (continuous_cucbMin_comp 1 1 hμf_cont hσf_cont hμc_cont hσc_cont
        (fun x _ ↦ hstd_pos x)).continuousOn
    exact ⟨hcucb_cont, isCompact_braninBox.exists_isMaxOn braninBox_nonempty hcucb_cont⟩
  · let ψ := observedMerit braninInitObjObs braninInitConObs 1
    let iMin : Fin 2 := if ψ 0 ≤ ψ 1 then 0 else 1
    have hiMin : ∀ i : Fin 2, ψ iMin ≤ ψ i := fun i ↦ by
      fin_cases i <;> dsimp [iMin] <;> split_ifs with hle <;> linarith
    have hpen : penaltyUpdate (braninInitConObs iMin) 1.1 1 = 1.1 := by
      rw [penaltyUpdate_of_not_forall_nonneg (hinfeas_obs iMin)]; norm_num
    have hloop : penaltyUpdateLoop (braninInitConObs iMin) 1.1 1 = 1.1 := by
      rw [penaltyUpdateLoop_eq_penaltyUpdate, hpen]
    exact ⟨iMin, hiMin, hpen, hloop, by linarith⟩

end EndToEndNonVacuity

end Papers.arxiv_2510_10984
