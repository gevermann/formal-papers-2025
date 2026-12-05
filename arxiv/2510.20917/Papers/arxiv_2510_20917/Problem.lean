module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Russell Gabrys, Stefan Sremac, "A Convex
   Optimization Approach to the Discrete Hanging Chain Problem", arXiv:2510.20917,
   https://arxiv.org/abs/2510.20917v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.OrderClosed

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Hanging Chain Problem: Formulation and Optimization Models

Formalizes the physical setup, potential-energy reduction, non-convex equality-constrained
program, and relaxed convex inequality-constrained program from Sections 2 and 3 of Gabrys
and Sremac, *A Convex Optimization Approach to the Discrete Hanging Chain Problem*
(`arXiv:2510.20917v1`).

## Main declarations

- `Papers.arxiv_2510_20917.ChainParams`: parameters `(mass, len, dist)` of an `n`-link discrete
  hanging chain suspended between endpoints at horizontal separation `dist`.
- `Papers.arxiv_2510_20917.ChainParams.IsValid`: `2 ≤ n`, positivity of all
  masses and link lengths, and strict span feasibility `∀ i, len i < dist` and `dist < ∑ i, len i`.
- `Papers.arxiv_2510_20917.ChainParams.coeff`: cumulative downstream mass weights
  `c_i = m_i / 2 + ∑_{j > i} m_j` and potential energy identity.
- `Papers.arxiv_2510_20917.ChainParams.mainProgram`,
  `Papers.arxiv_2510_20917.ChainParams.convProgram`: canonical `Optimization.NonlinearProgram`
  models for the non-convex and convex formulations,
  together with box-guarded feasibility (`IsFeasibleMain`, `IsFeasibleConv`) and global optimality
  (`IsOptimalMain`, `IsOptimalConv`).

## Source correspondence

- `\label{prob1}` (`24HangingChain.tex:80-83`): `ChainParams`, `potentialEnergy`, `IsOptimalMain`.
- `\label{eq:ci}` (`24HangingChain.tex:122-130`): `ChainParams.coeff`, `coeff_eq_ite`,
  `potentialEnergy_eq`.
- `\label{eq:main}` (`24HangingChain.tex:142-145`): `ChainParams.mainProgram`, `IsFeasibleMain`,
  `IsOptimalMain`.
- `\label{eq:conv}`, `\label{eq:gfun}` (`24HangingChain.tex:154-162`): `ChainParams.convProgram`,
  `ChainParams.ineqConstraint`, `IsFeasibleConv`, `IsOptimalConv`.
- `\label{assump:main}` (`24HangingChain.tex:165-168`): `ChainParams.IsValid`.

## Formalization Notes

None. The domain constraint `∀ i, |y i| ≤ len i` (noted in `24HangingChain.tex:153`) is included
explicitly in `IsFeasibleMain` and `IsFeasibleConv` so the radical `√(len i ^ 2 - y i ^ 2)` stays
within its real domain `[0, ∞)`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2510_20917

/-! ### 1. Chain Parameters and Validity Assumptions -/

/-- Parameters of an `n`-link discrete hanging chain with link masses `mass i`, link lengths
`len i`, and horizontal endpoint separation `dist`. -/
@[ext]
structure ChainParams (n : ℕ) where
  /-- Mass `m_i` of the `i`-th link. -/
  mass : Fin n → ℝ
  /-- Length `ℓ_i` of the `i`-th link. -/
  len : Fin n → ℝ
  /-- Horizontal distance `d` between the two suspension points on the beam. -/
  dist : ℝ

namespace ChainParams

section Validity
variable {n : ℕ}

/-- Standing validity assumption (`\label{prob1}` and `\label{assump:main}`): the chain has
`2 ≤ n` links, every mass and link length is strictly positive, and the horizontal separation
`dist` lies strictly between `max_i len i` (strictly above every individual link length) and
`∑ i, len i`. -/
def IsValid (p : ChainParams n) : Prop :=
  2 ≤ n ∧ (∀ i, 0 < p.mass i) ∧ (∀ i, 0 < p.len i) ∧
    (∀ i, p.len i < p.dist) ∧ p.dist < ∑ i, p.len i

/-- Definitional unfolding of `ChainParams.IsValid`. -/
theorem isValid_def (p : ChainParams n) :
    p.IsValid = (2 ≤ n ∧ (∀ i, 0 < p.mass i) ∧ (∀ i, 0 < p.len i) ∧
      (∀ i, p.len i < p.dist) ∧ p.dist < ∑ i, p.len i) := rfl

@[simp, grind =] theorem isValid_iff (p : ChainParams n) :
    p.IsValid ↔ 2 ≤ n ∧ (∀ i, 0 < p.mass i) ∧ (∀ i, 0 < p.len i) ∧
      (∀ i, p.len i < p.dist) ∧ p.dist < ∑ i, p.len i := Iff.rfl

theorem IsValid.two_le {p : ChainParams n} (hp : p.IsValid) : 2 ≤ n := hp.1

theorem IsValid.mass_pos {p : ChainParams n} (hp : p.IsValid) (i : Fin n) : 0 < p.mass i :=
  hp.2.1 i

theorem IsValid.len_pos {p : ChainParams n} (hp : p.IsValid) (i : Fin n) : 0 < p.len i :=
  hp.2.2.1 i

theorem IsValid.len_lt_dist {p : ChainParams n} (hp : p.IsValid) (i : Fin n) : p.len i < p.dist :=
  hp.2.2.2.1 i

theorem IsValid.dist_lt_sum_len {p : ChainParams n} (hp : p.IsValid) : p.dist < ∑ i, p.len i :=
  hp.2.2.2.2

theorem IsValid.dist_pos {p : ChainParams n} (hp : p.IsValid) : 0 < p.dist := by
  have hn : 0 < n := by linarith [hp.two_le]
  exact (hp.len_pos ⟨0, hn⟩).trans (hp.len_lt_dist ⟨0, hn⟩)

/-- Equivalence between `ChainParams.IsValid` and the explicit `sup'` interval condition
`sup' univ _ len < dist ∧ dist < ∑ i, len i` when `0 < n`. -/
theorem isValid_iff_sup' [NeZero n] (p : ChainParams n) :
    p.IsValid ↔ 2 ≤ n ∧ (∀ i, 0 < p.mass i) ∧ (∀ i, 0 < p.len i) ∧
      Finset.univ.sup' Finset.univ_nonempty p.len < p.dist ∧ p.dist < ∑ i, p.len i := by
  simp only [isValid_iff, Finset.sup'_lt_iff, Finset.mem_univ, forall_true_left]

/-- For a chain with `0 < n` links of positive length, `max_i ℓ_i < d < ∑_i ℓ_i` automatically
implies `2 ≤ n`. -/
theorem two_le_of_span_bounds [NeZero n] {p : ChainParams n}
    (hlen : ∀ i, 0 < p.len i) (hlt : ∀ i, p.len i < p.dist) (hsum : p.dist < ∑ i, p.len i) :
    2 ≤ n := by
  by_contra hlt2
  have hn0 : 0 < n := NeZero.pos n
  have hn1 : n = 1 := by omega
  subst hn1
  have hsum1 : ∑ i : Fin 1, p.len i = p.len 0 := Fin.sum_univ_one p.len
  linarith [hlt 0]

end Validity

/-! ### 2. Potential Energy and Cumulative Mass Weights -/

section PotentialEnergy
variable {n : ℕ}

/-- Cumulative downstream mass weight `c_i = m_i / 2 + ∑_{j > i} m_j`. -/
noncomputable def coeff (p : ChainParams n) (i : Fin n) : ℝ :=
  (1 / 2 : ℝ) * p.mass i + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), p.mass j

/-- Definitional unfolding of `ChainParams.coeff`. -/
theorem coeff_def (p : ChainParams n) (i : Fin n) :
    p.coeff i = (1 / 2 : ℝ) * p.mass i +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), p.mass j := rfl

/-- Piecewise characterization of `ChainParams.coeff` matching `\label{eq:ci}`. -/
theorem coeff_eq_ite (p : ChainParams n) (i : Fin n) :
    p.coeff i = if (i : ℕ) + 1 < n then
      (1 / 2 : ℝ) * p.mass i + ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), p.mass j
    else (1 / 2 : ℝ) * p.mass i := by
  rw [coeff_def]
  split_ifs with h
  · rfl
  · have hempty : Finset.univ.filter (fun j : Fin n ↦ i < j) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        Fin.lt_def]
      omega
    rw [hempty, Finset.sum_empty, add_zero]

/-- Strict antitonicity of the weights `c_0 > c_1 > ⋯ > c_{n-1}` when all masses are positive. -/
theorem coeff_strictAnti {p : ChainParams n} (hmass : ∀ i, 0 < p.mass i) :
    StrictAnti p.coeff := by
  intro i j hij
  have hsub : insert j (Finset.univ.filter (fun k : Fin n ↦ j < k)) ⊆
      Finset.univ.filter (fun k : Fin n ↦ i < k) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hjk
    · exact hij
    · exact hij.trans hjk
  have hj_not_mem : j ∉ Finset.univ.filter (fun k : Fin n ↦ j < k) := by simp
  have hsum : p.mass j + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ j < k), p.mass k ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k), p.mass k := by
    rw [← Finset.sum_insert hj_not_mem]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (hmass k).le
  rw [coeff_def, coeff_def]
  have hmi := hmass i
  have hmj := hmass j
  linarith

/-- Total gravitational potential energy `∑_{i=1}^n m_i g (h + ∑_{j < i} y_j + y_i / 2)`
of a chain configuration `y` suspended from beam height `h` under gravity `g`. -/
noncomputable def potentialEnergy (p : ChainParams n) (g h : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, p.mass i * g *
    (h + (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), y j) + (1 / 2 : ℝ) * y i)

/-- Definitional unfolding of `ChainParams.potentialEnergy`. -/
theorem potentialEnergy_def (p : ChainParams n) (g h : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    p.potentialEnergy g h y = ∑ i : Fin n, p.mass i * g *
      (h + (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), y j) + (1 / 2 : ℝ) * y i) := rfl

/-- Reduction of total gravitational potential energy to `g * h * ∑ m_i + g * ∑ c_i y_i`
(`24HangingChain.tex:116-134`). -/
theorem potentialEnergy_eq (p : ChainParams n) (g h : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    p.potentialEnergy g h y =
      g * h * (∑ i : Fin n, p.mass i) + g * (∑ i : Fin n, p.coeff i * y i) := by
  rw [potentialEnergy_def]
  have hswap :
      (∑ i : Fin n, p.mass i * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), y j) =
      ∑ j : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j < i), p.mass i) * y j := by
    calc
      (∑ i : Fin n, p.mass i * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), y j)
        = ∑ i : Fin n, ∑ j : Fin n, if j < i then p.mass i * y j else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_filter]
      _ = ∑ j : Fin n, ∑ i : Fin n, if j < i then p.mass i * y j else 0 := Finset.sum_comm
      _ = ∑ j : Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ j < i), p.mass i) * y j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, Finset.sum_filter]
  calc
    (∑ i : Fin n, p.mass i * g *
        (h + (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), y j) + (1 / 2 : ℝ) * y i))
      = g * h * (∑ i : Fin n, p.mass i) +
          g * ((∑ i : Fin n, p.mass i * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i), y j) +
            ∑ i : Fin n, (1 / 2 : ℝ) * p.mass i * y i) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [add_assoc]
        refine congr_arg₂ (· + ·) ?_ (congr_arg₂ (· + ·) ?_ ?_)
        · exact Finset.sum_congr rfl fun i _ ↦ by ring
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        · exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = g * h * (∑ i : Fin n, p.mass i) + g * (∑ i : Fin n, p.coeff i * y i) := by
        rw [hswap, ← Finset.sum_add_distrib]
        congr 2
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coeff_def]
        ring

end PotentialEnergy

/-! ### 3. Non-Convex and Convex Optimization Models -/

section OptimizationModels
variable {n : ℕ}

/-- Linear objective function `f(y) = ∑_{i=1}^n c_i y_i` of `\label{eq:main}` and
`\label{eq:conv}`. -/
noncomputable def objective (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, p.coeff i * y i

/-- Definitional unfolding of `ChainParams.objective`. -/
theorem objective_def (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.objective y = ∑ i : Fin n, p.coeff i * y i := rfl

/-- Horizontal distance `x_i = √(ℓ_i^2 - y_i^2)` spanned by link `i`
(`24HangingChain.tex:84, 99-101`). -/
noncomputable def linkHorizontalSpan (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : ℝ :=
  Real.sqrt (p.len i ^ 2 - y i ^ 2)

/-- Definitional unfolding of `ChainParams.linkHorizontalSpan`. -/
theorem linkHorizontalSpan_def (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    p.linkHorizontalSpan y i = Real.sqrt (p.len i ^ 2 - y i ^ 2) := rfl

/-- Nonnegativity `0 ≤ x_i` of the horizontal span of each link. -/
theorem linkHorizontalSpan_nonneg (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 ≤ p.linkHorizontalSpan y i := Real.sqrt_nonneg _

/-- Total horizontal span `∑_{i=1}^n √(ℓ_i^2 - y_i^2)` of the chain links. -/
noncomputable def horizontalSpan (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, Real.sqrt (p.len i ^ 2 - y i ^ 2)

/-- Definitional unfolding of `ChainParams.horizontalSpan`. -/
theorem horizontalSpan_def (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.horizontalSpan y = ∑ i : Fin n, Real.sqrt (p.len i ^ 2 - y i ^ 2) := rfl

/-- The total horizontal span is the sum of the individual link horizontal spans `∑ i, x_i`. -/
theorem horizontalSpan_eq_sum_linkHorizontalSpan (p : ChainParams n)
    (y : EuclideanSpace ℝ (Fin n)) :
    p.horizontalSpan y = ∑ i : Fin n, p.linkHorizontalSpan y i := rfl

/-- Convex inequality constraint function `g(y) = d - ∑_{i=1}^n √(ℓ_i^2 - y_i^2)`. -/
noncomputable def ineqConstraint (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  p.dist - p.horizontalSpan y

/-- Definitional unfolding of `ChainParams.ineqConstraint`. -/
theorem ineqConstraint_def (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.ineqConstraint y = p.dist - ∑ i : Fin n, Real.sqrt (p.len i ^ 2 - y i ^ 2) := rfl

/-- Box domain predicate `∀ i, |y i| ≤ len i` (`24HangingChain.tex:153`) keeping every radicand
`len i ^ 2 - y i ^ 2` nonnegative. -/
def InBox (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n, |y i| ≤ p.len i

/-- Definitional unfolding of `ChainParams.InBox`. -/
theorem inBox_def (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.InBox y = ∀ i : Fin n, |y i| ≤ p.len i := rfl

@[simp, grind =] theorem inBox_iff (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.InBox y ↔ ∀ i : Fin n, |y i| ≤ p.len i := Iff.rfl

/-- Pythagorean identity `x_i^2 + y_i^2 = ℓ_i^2` on the box domain `|y_i| ≤ ℓ_i`. -/
theorem linkHorizontalSpan_sq_add_sq {p : ChainParams n} {y : EuclideanSpace ℝ (Fin n)}
    (hy : p.InBox y) (i : Fin n) :
    p.linkHorizontalSpan y i ^ 2 + y i ^ 2 = p.len i ^ 2 := by
  have hsq : y i ^ 2 ≤ p.len i ^ 2 := by
    nlinarith [abs_nonneg (y i), hy i, sq_abs (y i)]
  rw [linkHorizontalSpan_def, Real.sq_sqrt (sub_nonneg.mpr hsq)]
  ring

/-- Box domain `{y | ∀ i, |y i| ≤ len i}` as a subset of `EuclideanSpace ℝ (Fin n)`. -/
def boxSet (p : ChainParams n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | p.InBox y}

@[simp, grind =] theorem mem_boxSet_iff (p : ChainParams n) {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ p.boxSet ↔ p.InBox y := Iff.rfl

/-- Canonical `Optimization.NonlinearProgram` representation of the non-convex equality-constrained
problem `\label{eq:main}` with equality constraints `∑ i, y i = 0` and `g(y) = 0`. -/
noncomputable def mainProgram (p : ChainParams n) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin 2) Empty where
  obj := p.objective
  eqCon j y := if j = 0 then ∑ i : Fin n, y i else p.ineqConstraint y
  ineqCon j := Empty.elim j

/-- Canonical `Optimization.NonlinearProgram` representation of the convex optimization problem
`\label{eq:conv}` with equality constraint `∑ i, y i = 0` and lower-bounded inequality constraint
`0 ≤ -g(y)` (equivalently `g(y) ≤ 0`). -/
noncomputable def convProgram (p : ChainParams n) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin 1) (Fin 1) where
  obj := p.objective
  eqCon _ y := ∑ i : Fin n, y i
  ineqCon _ y := -p.ineqConstraint y

@[simp] theorem convProgram_obj (p : ChainParams n) :
    p.convProgram.obj = p.objective := rfl

@[simp] theorem convProgram_eqCon (p : ChainParams n) (j : Fin 1) (y : EuclideanSpace ℝ (Fin n)) :
    p.convProgram.eqCon j y = ∑ i : Fin n, y i := rfl

@[simp] theorem convProgram_ineqCon (p : ChainParams n) (j : Fin 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    p.convProgram.ineqCon j y = -p.ineqConstraint y := rfl

/-- Feasibility predicate for `\label{eq:main}`: box bounds `|y_i| ≤ ℓ_i`, vertical closure
`∑ i, y i = 0`, and horizontal span equality `d - ∑ i, √(ℓ_i^2 - y_i^2) = 0`. -/
def IsFeasibleMain (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  p.InBox y ∧ (∑ i : Fin n, y i) = 0 ∧ p.ineqConstraint y = 0

/-- Definitional unfolding of `ChainParams.IsFeasibleMain`. -/
theorem isFeasibleMain_def (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.IsFeasibleMain y = (p.InBox y ∧ (∑ i : Fin n, y i) = 0 ∧ p.ineqConstraint y = 0) := rfl

@[simp, grind =] theorem isFeasibleMain_iff (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.IsFeasibleMain y ↔ p.InBox y ∧ (∑ i : Fin n, y i) = 0 ∧ p.ineqConstraint y = 0 := Iff.rfl

/-- Characterization of `IsFeasibleMain` via `mainProgram.IsFeasible` and box bounds. -/
theorem isFeasibleMain_iff_program (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.IsFeasibleMain y ↔ p.InBox y ∧ p.mainProgram.IsFeasible y := by
  simp only [isFeasibleMain_iff, Optimization.NonlinearProgram.isFeasible_iff, mainProgram,
    IsEmpty.forall_iff, and_true, Fin.forall_fin_two, ↓reduceIte, Fin.one_eq_zero_iff]
  constructor
  · rintro ⟨hbox, h1, h2⟩
    refine ⟨hbox, h1, ?_⟩
    split_ifs <;> assumption
  · rintro ⟨hbox, h1, h2⟩
    refine ⟨hbox, h1, ?_⟩
    by_cases hn : (1 : Fin 2) = 0
    · exact absurd hn (by decide)
    · simpa [hn] using h2

/-- Feasible set of `\label{eq:main}`. -/
def feasibleMainSet (p : ChainParams n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | p.IsFeasibleMain y}

@[simp, grind =] theorem mem_feasibleMainSet_iff (p : ChainParams n)
    {y : EuclideanSpace ℝ (Fin n)} : y ∈ p.feasibleMainSet ↔ p.IsFeasibleMain y := Iff.rfl

/-- Feasibility predicate for `\label{eq:conv}`: box bounds `|y_i| ≤ ℓ_i`, vertical closure
`∑ i, y i = 0`, and convex span inequality `d - ∑ i, √(ℓ_i^2 - y_i^2) ≤ 0`. -/
def IsFeasibleConv (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  p.InBox y ∧ (∑ i : Fin n, y i) = 0 ∧ p.ineqConstraint y ≤ 0

/-- Definitional unfolding of `ChainParams.IsFeasibleConv`. -/
theorem isFeasibleConv_def (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.IsFeasibleConv y = (p.InBox y ∧ (∑ i : Fin n, y i) = 0 ∧ p.ineqConstraint y ≤ 0) := rfl

@[simp, grind =] theorem isFeasibleConv_iff (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.IsFeasibleConv y ↔ p.InBox y ∧ (∑ i : Fin n, y i) = 0 ∧ p.ineqConstraint y ≤ 0 := Iff.rfl

/-- Characterization of `IsFeasibleConv` via `convProgram.IsFeasible` and box bounds. -/
theorem isFeasibleConv_iff_program (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.IsFeasibleConv y ↔ p.InBox y ∧ p.convProgram.IsFeasible y := by
  simp [isFeasibleConv_iff, Optimization.NonlinearProgram.isFeasible_iff, convProgram]

/-- Feasible set of `\label{eq:conv}`. -/
def feasibleConvSet (p : ChainParams n) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | p.IsFeasibleConv y}

@[simp, grind =] theorem mem_feasibleConvSet_iff (p : ChainParams n)
    {y : EuclideanSpace ℝ (Fin n)} : y ∈ p.feasibleConvSet ↔ p.IsFeasibleConv y := Iff.rfl

/-- Every feasible configuration of `\label{eq:main}` is feasible for `\label{eq:conv}`. -/
theorem IsFeasibleMain.isFeasibleConv {p : ChainParams n} {y : EuclideanSpace ℝ (Fin n)}
    (hy : p.IsFeasibleMain y) : p.IsFeasibleConv y :=
  ⟨hy.1, hy.2.1, hy.2.2.le⟩

/-- The origin `0` is strictly feasible (`g(0) < 0`) for `\label{eq:conv}` under `IsValid`. -/
theorem zero_isFeasibleConv {p : ChainParams n} (hp : p.IsValid) :
    p.IsFeasibleConv 0 := by
  refine ⟨fun i ↦ by simp [(hp.len_pos i).le], by simp, ?_⟩
  rw [ineqConstraint_def]
  have hsqrt : (∑ i : Fin n, Real.sqrt (p.len i ^ 2 - (0 : EuclideanSpace ℝ (Fin n)) i ^ 2)) =
      ∑ i : Fin n, p.len i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.sqrt_sq (hp.len_pos i).le]
  rw [hsqrt]
  linarith [hp.dist_lt_sum_len]

/-- Global optimality predicate for the non-convex problem `\label{eq:main}`. -/
def IsOptimalMain (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  p.IsFeasibleMain y ∧ IsMinOn p.objective p.feasibleMainSet y

/-- Definitional unfolding of `ChainParams.IsOptimalMain`. -/
theorem isOptimalMain_def (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.IsOptimalMain y = (p.IsFeasibleMain y ∧ IsMinOn p.objective p.feasibleMainSet y) := rfl

@[simp, grind =] theorem isOptimalMain_iff (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.IsOptimalMain y ↔ p.IsFeasibleMain y ∧ IsMinOn p.objective p.feasibleMainSet y := Iff.rfl

/-- Characterization of `IsOptimalMain` in terms of `mainProgram.obj` and
`boxSet ∩ mainProgram.feasibleSet`. -/
theorem isOptimalMain_iff_program (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.IsOptimalMain y ↔
      y ∈ p.boxSet ∩ p.mainProgram.feasibleSet ∧
        IsMinOn p.mainProgram.obj (p.boxSet ∩ p.mainProgram.feasibleSet) y := by
  have hset : p.feasibleMainSet = p.boxSet ∩ p.mainProgram.feasibleSet := by
    ext z
    simp only [Set.mem_inter_iff, mem_feasibleMainSet_iff, mem_boxSet_iff,
      Optimization.NonlinearProgram.mem_feasibleSet_iff, isFeasibleMain_iff_program]
  rw [isOptimalMain_iff, ← mem_feasibleMainSet_iff, hset]
  rfl

/-- Global optimality predicate for the convex problem `\label{eq:conv}`. -/
def IsOptimalConv (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  p.IsFeasibleConv y ∧ IsMinOn p.objective p.feasibleConvSet y

/-- Definitional unfolding of `ChainParams.IsOptimalConv`. -/
theorem isOptimalConv_def (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.IsOptimalConv y = (p.IsFeasibleConv y ∧ IsMinOn p.objective p.feasibleConvSet y) := rfl

@[simp, grind =] theorem isOptimalConv_iff (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.IsOptimalConv y ↔ p.IsFeasibleConv y ∧ IsMinOn p.objective p.feasibleConvSet y := Iff.rfl

/-- Characterization of `IsOptimalConv` in terms of `convProgram.obj` and
`boxSet ∩ convProgram.feasibleSet`. -/
theorem isOptimalConv_iff_program (p : ChainParams n) (y : EuclideanSpace ℝ (Fin n)) :
    p.IsOptimalConv y ↔
      y ∈ p.boxSet ∩ p.convProgram.feasibleSet ∧
        IsMinOn p.convProgram.obj (p.boxSet ∩ p.convProgram.feasibleSet) y := by
  have hset : p.feasibleConvSet = p.boxSet ∩ p.convProgram.feasibleSet := by
    ext z
    simp only [Set.mem_inter_iff, mem_feasibleConvSet_iff, mem_boxSet_iff,
      Optimization.NonlinearProgram.mem_feasibleSet_iff, isFeasibleConv_iff_program]
  rw [isOptimalConv_iff, ← mem_feasibleConvSet_iff, hset]
  rfl

end OptimizationModels

end ChainParams

end Papers.arxiv_2510_20917
