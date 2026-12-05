module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Hewitt, Giovanni Pantuso, "Production
   Planning Under Demand and Endogenous Supply Uncertainty", arXiv:2506.23780 (v1),
   https://arxiv.org/abs/2506.23780v1, DOI: https://doi.org/10.1287/ijoc.2023.0067. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# PP-DESUP Core Definitions and Model Formulation

Core problem carrier, standing regularity hypotheses, and two-stage stochastic mixed-integer
programming formulation of the *Production Planning under Demand and Endogenous Supply Uncertainty
Problem* (PP-DESUP), formalized under standard Lean axioms.

## Main declarations

- **Problem parameters & regularity**: `Papers.arxiv_2506_23780.PPDesup`,
  `Papers.arxiv_2506_23780.PPDesup.Regular`,
  `Papers.arxiv_2506_23780.PPDesup.DisjointLevelIntervals`.
- **Feasible sets, objective, and optimal value**:
  `Papers.arxiv_2506_23780.PPDesup.inventory`,
  `Papers.arxiv_2506_23780.PPDesup.obj`,
  `Papers.arxiv_2506_23780.PPDesup.IsFirstStageFeasible`,
  `Papers.arxiv_2506_23780.PPDesup.IsFeasible`,
  `Papers.arxiv_2506_23780.PPDesup.IsTightenedFeasible`,
  `Papers.arxiv_2506_23780.PPDesup.isTightenedFeasible_iff_isFeasible`,
  `Papers.arxiv_2506_23780.PPDesup.feasibleObjSet`,
  `Papers.arxiv_2506_23780.PPDesup.optVal`,
  `Papers.arxiv_2506_23780.PPDesup.bddAbove_feasibleObjSet`.

## Source correspondence

Corresponds to `preprint.tex` (`arXiv:2506.23780v1`), Section 3, Objective
`\eqref{eq:model:obj}`, Constraints
`\eqref{eq:model:c0}`–`\eqref{eq:model:ss_dvs}`, and the tightened upper-bound remark at the end
of Section 3.2.

## Formalization Notes

None for Section 3.
-/

public section

namespace Papers.arxiv_2506_23780

open Optimization

/-- An instance of the *Production Planning under Demand and Endogenous Supply Uncertainty Problem*
(PP-DESUP) over index types of products `P`, facilities `F`, production levels `L p f`,
distributions `D p`, and scenarios `S p d`. -/
@[ext]
structure PPDesup (P F : Type*) (L : P → F → Type*) (D : P → Type*)
    (S : ∀ p : P, D p → Type*) where
  /-- Production volume capacity `B_f` of facility `f`. -/
  cap : F → ℝ
  /-- Unit manufacturing cost `C_{pf}` of product `p` at facility `f`. -/
  cost : P → F → ℝ
  /-- Full selling price `P_p` of product `p`. -/
  price : P → ℝ
  /-- Discounted salvage price `O_p` of excess product `p`. -/
  discountPrice : P → ℝ
  /-- Lower volume limit `L_{pfl}` for level `l` of product `p` at facility `f`. -/
  lower : ∀ p f, L p f → ℝ
  /-- Upper volume limit `U_{pfl}` for level `l` of product `p` at facility `f`. -/
  upper : ∀ p f, L p f → ℝ
  /-- Production level `l(p, f, d)` required at facility `f` for product `p` under `d`. -/
  levelOf : ∀ p (f : F), D p → L p f
  /-- Scenario occurrence probability `\pi_{sd}` (indexed as `prob p d s`). -/
  prob : ∀ p (d : D p), S p d → ℝ
  /-- Realized production yield `Y_{pfds}` for product `p` at facility `f` in scenario `s`. -/
  yield : ∀ p, F → ∀ d : D p, S p d → ℝ
  /-- Realized customer demand `D_{pds}` for product `p` under distribution `d`, scenario `s`. -/
  demand : ∀ p (d : D p), S p d → ℝ

namespace PPDesup

section Regularity

variable {P F : Type*} {L : P → F → Type*} {D : P → Type*} {S : ∀ p : P, D p → Type*}

/-- Standing economic and structural assumptions of PP-DESUP: nonnegative capacities, normalized
nonnegative scenario probabilities, nonnegative yields and demands, `0 ≤ O_p < P_p`,
`O_p < C_{pf}`, valid level intervals `L_{pfl} ≤ U_{pfl}` containing a zero-production level
`(0, 0)`, and a bijective correspondence between facility-level tuples and distributions `D p`. -/
def Regular [∀ p d, Fintype (S p d)] (I : PPDesup P F L D S) : Prop :=
  (∀ f : F, 0 ≤ I.cap f) ∧
  (∀ (p : P) (d : D p) (s : S p d), 0 ≤ I.prob p d s) ∧
  (∀ (p : P) (d : D p), ∑ s : S p d, I.prob p d s = 1) ∧
  (∀ (p : P) (f : F) (d : D p) (s : S p d), 0 ≤ I.yield p f d s) ∧
  (∀ (p : P) (d : D p) (s : S p d), 0 ≤ I.demand p d s) ∧
  (∀ p : P, 0 ≤ I.discountPrice p) ∧
  (∀ p : P, I.discountPrice p < I.price p) ∧
  (∀ (p : P) (f : F), I.discountPrice p < I.cost p f) ∧
  (∀ (p : P) (f : F) (l : L p f), I.lower p f l ≤ I.upper p f l) ∧
  (∀ (p : P) (f : F), ∃ l : L p f, I.lower p f l = 0 ∧ I.upper p f l = 0) ∧
  (∀ p : P, Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d))

lemma regular_def [∀ p d, Fintype (S p d)] (I : PPDesup P F L D S) :
    I.Regular =
      ((∀ f : F, 0 ≤ I.cap f) ∧
       (∀ (p : P) (d : D p) (s : S p d), 0 ≤ I.prob p d s) ∧
       (∀ (p : P) (d : D p), ∑ s : S p d, I.prob p d s = 1) ∧
       (∀ (p : P) (f : F) (d : D p) (s : S p d), 0 ≤ I.yield p f d s) ∧
       (∀ (p : P) (d : D p) (s : S p d), 0 ≤ I.demand p d s) ∧
       (∀ p : P, 0 ≤ I.discountPrice p) ∧
       (∀ p : P, I.discountPrice p < I.price p) ∧
       (∀ (p : P) (f : F), I.discountPrice p < I.cost p f) ∧
       (∀ (p : P) (f : F) (l : L p f), I.lower p f l ≤ I.upper p f l) ∧
       (∀ (p : P) (f : F), ∃ l : L p f, I.lower p f l = 0 ∧ I.upper p f l = 0) ∧
       (∀ p : P, Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d))) := by
  rfl

@[simp, grind =]
lemma regular_iff [∀ p d, Fintype (S p d)] {I : PPDesup P F L D S} :
    I.Regular ↔
      (∀ f : F, 0 ≤ I.cap f) ∧
      (∀ (p : P) (d : D p) (s : S p d), 0 ≤ I.prob p d s) ∧
      (∀ (p : P) (d : D p), ∑ s : S p d, I.prob p d s = 1) ∧
      (∀ (p : P) (f : F) (d : D p) (s : S p d), 0 ≤ I.yield p f d s) ∧
      (∀ (p : P) (d : D p) (s : S p d), 0 ≤ I.demand p d s) ∧
      (∀ p : P, 0 ≤ I.discountPrice p) ∧
      (∀ p : P, I.discountPrice p < I.price p) ∧
      (∀ (p : P) (f : F), I.discountPrice p < I.cost p f) ∧
      (∀ (p : P) (f : F) (l : L p f), I.lower p f l ≤ I.upper p f l) ∧
      (∀ (p : P) (f : F), ∃ l : L p f, I.lower p f l = 0 ∧ I.upper p f l = 0) ∧
      (∀ p : P, Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d)) := by
  rfl

/-- Pairwise disjointness condition on production level intervals: distinct production levels
`l ≠ l'` induce disjoint closed volume intervals `[L_{pfl}, U_{pfl}] ∩ [L_{pfl'}, U_{pfl'}] = ∅`. -/
def DisjointLevelIntervals (I : PPDesup P F L D S) : Prop :=
  ∀ (p : P) (f : F) {l l' : L p f}, l ≠ l' →
    Disjoint (Set.Icc (I.lower p f l) (I.upper p f l))
      (Set.Icc (I.lower p f l') (I.upper p f l'))

lemma disjointLevelIntervals_def (I : PPDesup P F L D S) :
    I.DisjointLevelIntervals =
      (∀ (p : P) (f : F) {l l' : L p f}, l ≠ l' →
        Disjoint (Set.Icc (I.lower p f l) (I.upper p f l))
          (Set.Icc (I.lower p f l') (I.upper p f l'))) := by
  rfl

@[simp, grind =]
lemma disjointLevelIntervals_iff {I : PPDesup P F L D S} :
    I.DisjointLevelIntervals ↔
      ∀ (p : P) (f : F) {l l' : L p f}, l ≠ l' →
        Disjoint (Set.Icc (I.lower p f l) (I.upper p f l))
          (Set.Icc (I.lower p f l') (I.upper p f l')) := by
  rfl

section RegularAccessors

variable [∀ p d, Fintype (S p d)] {I : PPDesup P F L D S}

/-- Under `Regular`, facility capacity `B_f` is nonnegative. -/
theorem Regular.cap_nonneg (h : I.Regular) (f : F) : 0 ≤ I.cap f := h.1 f

/-- Under `Regular`, scenario probability `\pi_{sd}` is nonnegative. -/
theorem Regular.prob_nonneg (h : I.Regular) (p : P) (d : D p) (s : S p d) :
    0 ≤ I.prob p d s := h.2.1 p d s

/-- Under `Regular`, scenario probabilities sum to `1` for every `(p, d)`. -/
theorem Regular.prob_sum_eq_one (h : I.Regular) (p : P) (d : D p) :
    ∑ s : S p d, I.prob p d s = 1 := h.2.2.1 p d

/-- Under `Regular`, production yields `Y_{pfds}` are nonnegative. -/
theorem Regular.yield_nonneg (h : I.Regular) (p : P) (f : F) (d : D p) (s : S p d) :
    0 ≤ I.yield p f d s := h.2.2.2.1 p f d s

/-- Under `Regular`, customer demands `D_{pds}` are nonnegative. -/
theorem Regular.demand_nonneg (h : I.Regular) (p : P) (d : D p) (s : S p d) :
    0 ≤ I.demand p d s := h.2.2.2.2.1 p d s

/-- Under `Regular`, discounted salvage price `O_p` is nonnegative. -/
theorem Regular.discountPrice_nonneg (h : I.Regular) (p : P) :
    0 ≤ I.discountPrice p := h.2.2.2.2.2.1 p

/-- Under `Regular`, discounted salvage price `O_p` is strictly below full price `P_p`. -/
theorem Regular.discountPrice_lt_price (h : I.Regular) (p : P) :
    I.discountPrice p < I.price p := h.2.2.2.2.2.2.1 p

/-- Under `Regular`, discounted salvage price `O_p` is strictly below unit manufacturing cost
`C_{pf}`. -/
theorem Regular.discountPrice_lt_cost (h : I.Regular) (p : P) (f : F) :
    I.discountPrice p < I.cost p f := h.2.2.2.2.2.2.2.1 p f

/-- Under `Regular`, lower volume limit `L_{pfl}` is at most upper volume limit `U_{pfl}`. -/
theorem Regular.lower_le_upper (h : I.Regular) (p : P) (f : F) (l : L p f) :
    I.lower p f l ≤ I.upper p f l := h.2.2.2.2.2.2.2.2.1 p f l

/-- Under `Regular`, every `(p, f)` admits a zero-production level `L_{pfl} = U_{pfl} = 0`. -/
theorem Regular.zero_level (h : I.Regular) (p : P) (f : F) :
    ∃ l : L p f, I.lower p f l = 0 ∧ I.upper p f l = 0 := h.2.2.2.2.2.2.2.2.2.1 p f

/-- Under `Regular`, `d ↦ (f ↦ l(p, f, d))` is bijective for each product `p`. -/
theorem Regular.level_bijective (h : I.Regular) (p : P) :
    Function.Bijective (fun (d : D p) (f : F) ↦ I.levelOf p f d) :=
  h.2.2.2.2.2.2.2.2.2.2 p

/-- Under `Regular`, full price `P_p` is strictly positive. -/
theorem Regular.price_pos (h : I.Regular) (p : P) : 0 < I.price p :=
  lt_of_le_of_lt (h.discountPrice_nonneg p) (h.discountPrice_lt_price p)

/-- Under `Regular`, manufacturing cost `C_{pf}` is strictly positive. -/
theorem Regular.cost_pos (h : I.Regular) (p : P) (f : F) : 0 < I.cost p f :=
  lt_of_le_of_lt (h.discountPrice_nonneg p) (h.discountPrice_lt_cost p f)

/-- Under `Regular`, each production level set `L p f` is nonempty. -/
theorem Regular.nonempty_L (h : I.Regular) (p : P) (f : F) : Nonempty (L p f) :=
  let ⟨l, _⟩ := h.zero_level p f
  ⟨l⟩

/-- Under `Regular`, each distribution set `D p` is nonempty. -/
theorem Regular.nonempty_D (h : I.Regular) (p : P) : Nonempty (D p) := by
  classical
  have hTuple : ∀ f : F, L p f := fun f ↦ Classical.choice (h.nonempty_L p f)
  obtain ⟨d, _⟩ := (h.level_bijective p).surjective hTuple
  exact ⟨d⟩

/-- Under `Regular`, each scenario set `S p d` is nonempty. -/
theorem Regular.nonempty_S (h : I.Regular) (p : P) (d : D p) : Nonempty (S p d) := by
  by_contra hEmpty
  have hUni : (Finset.univ : Finset (S p d)) = ∅ :=
    Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hEmpty)
  have hOne := h.prob_sum_eq_one p d
  change ∑ s ∈ (Finset.univ : Finset (S p d)), I.prob p d s = 1 at hOne
  rw [hUni, Finset.sum_empty] at hOne
  exact one_ne_zero hOne.symm

end RegularAccessors

end Regularity

section BinarySimplexHelpers

/-- In any finite family of binary variables summing to `1`, there is a unique index equal to
`1`. -/
theorem existsUnique_eq_one_of_sum_eq_one_of_isBinary {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hSum : ∑ i : ι, v i = 1) (hBin : ∀ i : ι, IsBinary (v i)) :
    ∃! i : ι, v i = 1 := by
  classical
  have hEx : ∃ i : ι, v i = 1 := by
    by_contra hAllZero
    push Not at hAllZero
    have hZeroSum : ∑ i : ι, v i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ (hBin i).eq_zero_of_ne_one (hAllZero i)
    linarith
  rcases hEx with ⟨i₀, hi₀⟩
  refine ⟨i₀, hi₀, fun j hj ↦ ?_⟩
  by_contra hne
  have hNonneg : ∀ i ∈ Finset.univ, 0 ≤ v i := fun i _ ↦ (hBin i).nonneg
  have hMem : ({i₀, j} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
  have hSumTwo : v i₀ + v j ≤ ∑ i : ι, v i := by
    have hPair : ∑ i ∈ ({i₀, j} : Finset ι), v i = v i₀ + v j := by
      rw [Finset.sum_pair (Ne.symm hne)]
    rw [← hPair]
    exact Finset.sum_le_sum_of_subset_of_nonneg hMem fun i _ _ ↦ hNonneg i (Finset.mem_univ i)
  linarith

/-- If a binary simplex vector `v : ι → ℝ` equals `1` at `i₀`, then `v i = 0` for all `i ≠ i₀`. -/
theorem eq_zero_of_ne_of_eq_one_of_sum_eq_one_of_isBinary {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hSum : ∑ i : ι, v i = 1) (hBin : ∀ i : ι, IsBinary (v i)) {i₀ i : ι}
    (hi₀ : v i₀ = 1) (hne : i ≠ i₀) : v i = 0 :=
  (hBin i).eq_zero_of_ne_one fun hi1 ↦
    hne ((existsUnique_eq_one_of_sum_eq_one_of_isBinary hSum hBin).unique hi1 hi₀)

/-- Weighted sum against a binary simplex vector picks out `f i₀` when `v i₀ = 1`. -/
theorem sum_mul_eq_of_eq_one_of_sum_eq_one_of_isBinary {ι : Type*} [Fintype ι]
    (f : ι → ℝ) {v : ι → ℝ} (hSum : ∑ i : ι, v i = 1) (hBin : ∀ i : ι, IsBinary (v i))
    {i₀ : ι} (hi₀ : v i₀ = 1) :
    ∑ i : ι, f i * v i = f i₀ := by
  rw [Finset.sum_eq_single i₀]
  · rw [hi₀, mul_one]
  · intro i _ hne
    rw [eq_zero_of_ne_of_eq_one_of_sum_eq_one_of_isBinary hSum hBin hi₀ hne, mul_zero]
  · intro hNotMem
    exact False.elim (hNotMem (Finset.mem_univ i₀))

end BinarySimplexHelpers

section Formulation

variable {P F : Type*} {L : P → F → Type*} {D : P → Type*} {S : ∀ p : P, D p → Type*}
variable (I : PPDesup P F L D S)

/-- Available inventory `z_{pds} = ∑ f, Y_{pfds} x_{pf}` from allocation `x`. -/
def inventory [Fintype F] (x : P → F → ℝ) (p : P) (d : D p) (s : S p d) : ℝ :=
  ∑ f : F, I.yield p f d s * x p f

lemma inventory_def [Fintype F] (x : P → F → ℝ) (p : P) (d : D p) (s : S p d) :
    I.inventory x p d s = ∑ f : F, I.yield p f d s * x p f := by
  rfl

@[simp, grind =]
lemma inventory_apply [Fintype F] (x : P → F → ℝ) (p : P) (d : D p) (s : S p d) :
    I.inventory x p d s = ∑ f : F, I.yield p f d s * x p f := by
  rfl

/-- Inventory `z_{pds}` is nonnegative whenever yields and allocations are nonnegative. -/
theorem inventory_nonneg [Fintype F] {x : P → F → ℝ} {p : P} {d : D p} {s : S p d}
    (hY : ∀ f : F, 0 ≤ I.yield p f d s) (hx : ∀ f : F, 0 ≤ x p f) :
    0 ≤ I.inventory x p d s :=
  Finset.sum_nonneg fun f _ ↦ mul_nonneg (hY f) (hx f)

/-- Expected profit objective of PP-DESUP:
`- ∑_{p,f} C_{pf} x_{pf} + ∑_{p,d} \delta_{pd} ∑_s \pi_{sd} (P_p w_{pds} + O_p o_{pds})`. -/
def obj [Fintype P] [Fintype F] [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)]
    (x : P → F → ℝ) (δ : ∀ p, D p → ℝ) (w o : ∀ p (d : D p), S p d → ℝ) : ℝ :=
  -(∑ p : P, ∑ f : F, I.cost p f * x p f) +
    ∑ p : P, ∑ d : D p, δ p d *
      ∑ s : S p d, I.prob p d s * (I.price p * w p d s + I.discountPrice p * o p d s)

lemma obj_def [Fintype P] [Fintype F] [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)]
    (x : P → F → ℝ) (δ : ∀ p, D p → ℝ) (w o : ∀ p (d : D p), S p d → ℝ) :
    I.obj x δ w o =
      -(∑ p : P, ∑ f : F, I.cost p f * x p f) +
        ∑ p : P, ∑ d : D p, δ p d *
          ∑ s : S p d, I.prob p d s * (I.price p * w p d s + I.discountPrice p * o p d s) := by
  rfl

@[simp, grind =]
lemma obj_apply [Fintype P] [Fintype F] [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)]
    (x : P → F → ℝ) (δ : ∀ p, D p → ℝ) (w o : ∀ p (d : D p), S p d → ℝ) :
    I.obj x δ w o =
      -(∑ p : P, ∑ f : F, I.cost p f * x p f) +
        ∑ p : P, ∑ d : D p, δ p d *
          ∑ s : S p d, I.prob p d s * (I.price p * w p d s + I.discountPrice p * o p d s) := by
  rfl

/-- Zero allocations and zero sales give zero objective value. -/
theorem obj_zero [Fintype P] [Fintype F] [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)]
    (δ : ∀ p, D p → ℝ) :
    I.obj 0 δ 0 0 = 0 := by
  simp [obj_apply]

/-- First-stage feasibility constraints on `(x, y)`: facility capacities, simplex level selection,
level-bound intervals, nonnegativity of `x`, and binary integrality of `y`. -/
def IsFirstStageFeasible [Fintype P] [∀ p f, Fintype (L p f)]
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) : Prop :=
  (∀ f : F, ∑ p : P, x p f ≤ I.cap f) ∧
  (∀ (p : P) (f : F), ∑ l : L p f, y p f l = 1) ∧
  (∀ (p : P) (f : F),
    ∑ l : L p f, I.lower p f l * y p f l ≤ x p f ∧
    x p f ≤ ∑ l : L p f, I.upper p f l * y p f l) ∧
  (∀ (p : P) (f : F), 0 ≤ x p f) ∧
  (∀ (p : P) (f : F) (l : L p f), IsBinary (y p f l))

lemma isFirstStageFeasible_def [Fintype P] [∀ p f, Fintype (L p f)]
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) :
    I.IsFirstStageFeasible x y =
      ((∀ f : F, ∑ p : P, x p f ≤ I.cap f) ∧
       (∀ (p : P) (f : F), ∑ l : L p f, y p f l = 1) ∧
       (∀ (p : P) (f : F),
         ∑ l : L p f, I.lower p f l * y p f l ≤ x p f ∧
         x p f ≤ ∑ l : L p f, I.upper p f l * y p f l) ∧
       (∀ (p : P) (f : F), 0 ≤ x p f) ∧
       (∀ (p : P) (f : F) (l : L p f), IsBinary (y p f l))) := by
  rfl

@[simp, grind =]
lemma isFirstStageFeasible_iff [Fintype P] [∀ p f, Fintype (L p f)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} :
    I.IsFirstStageFeasible x y ↔
      (∀ f : F, ∑ p : P, x p f ≤ I.cap f) ∧
      (∀ (p : P) (f : F), ∑ l : L p f, y p f l = 1) ∧
      (∀ (p : P) (f : F),
        ∑ l : L p f, I.lower p f l * y p f l ≤ x p f ∧
        x p f ≤ ∑ l : L p f, I.upper p f l * y p f l) ∧
      (∀ (p : P) (f : F), 0 ≤ x p f) ∧
      (∀ (p : P) (f : F) (l : L p f), IsBinary (y p f l)) := by
  rfl

section FirstStageAccessors

variable [Fintype P] [∀ p f, Fintype (L p f)] {I} {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ}

/-- Facility capacity constraint `∑ p, x_{pf} ≤ B_f`. -/
theorem IsFirstStageFeasible.cap_le (h : I.IsFirstStageFeasible x y) (f : F) :
    ∑ p : P, x p f ≤ I.cap f := h.1 f

/-- Production-level selection constraint `∑ l, y_{pfl} = 1`. -/
theorem IsFirstStageFeasible.level_sum_eq_one (h : I.IsFirstStageFeasible x y) (p : P) (f : F) :
    ∑ l : L p f, y p f l = 1 := h.2.1 p f

/-- Lower production-level volume bound `∑ l, L_{pfl} y_{pfl} ≤ x_{pf}`. -/
theorem IsFirstStageFeasible.lower_le_x (h : I.IsFirstStageFeasible x y) (p : P) (f : F) :
    ∑ l : L p f, I.lower p f l * y p f l ≤ x p f := (h.2.2.1 p f).1

/-- Upper production-level volume bound `x_{pf} ≤ ∑ l, U_{pfl} y_{pfl}`. -/
theorem IsFirstStageFeasible.x_le_upper (h : I.IsFirstStageFeasible x y) (p : P) (f : F) :
    x p f ≤ ∑ l : L p f, I.upper p f l * y p f l := (h.2.2.1 p f).2

/-- Allocation nonnegativity `0 ≤ x_{pf}`. -/
theorem IsFirstStageFeasible.x_nonneg (h : I.IsFirstStageFeasible x y) (p : P) (f : F) :
    0 ≤ x p f := h.2.2.2.1 p f

/-- Binary integrality `y_{pfl} ∈ {0, 1}`. -/
theorem IsFirstStageFeasible.y_binary (h : I.IsFirstStageFeasible x y)
    (p : P) (f : F) (l : L p f) :
    IsBinary (y p f l) := h.2.2.2.2 p f l

/-- Under first-stage feasibility, each individual allocation satisfies `x_{pf} ≤ B_f`. -/
theorem IsFirstStageFeasible.x_le_cap (h : I.IsFirstStageFeasible x y) (p : P) (f : F) :
    x p f ≤ I.cap f := by
  have hSingle : x p f ≤ ∑ p' : P, x p' f :=
    Finset.single_le_sum (f := fun p' : P ↦ x p' f)
      (fun p' _ ↦ h.x_nonneg p' f) (Finset.mem_univ p)
  exact le_trans hSingle (h.cap_le f)

/-- Under first-stage feasibility, each allocation satisfies the tightened upper bound
`x_{pf} ≤ ∑ l, min B_f U_{pfl} y_{pfl}`. -/
theorem IsFirstStageFeasible.x_le_min_cap_upper (h : I.IsFirstStageFeasible x y)
    (p : P) (f : F) :
    x p f ≤ ∑ l : L p f, min (I.cap f) (I.upper p f l) * y p f l := by
  classical
  have hEx : ∃ l₀ : L p f, y p f l₀ = 1 :=
    (existsUnique_eq_one_of_sum_eq_one_of_isBinary (h.level_sum_eq_one p f)
      (h.y_binary p f)).exists
  rcases hEx with ⟨l₀, hl₀⟩
  have hUp : ∑ l : L p f, I.upper p f l * y p f l = I.upper p f l₀ :=
    sum_mul_eq_of_eq_one_of_sum_eq_one_of_isBinary (I.upper p f)
      (h.level_sum_eq_one p f) (h.y_binary p f) hl₀
  have hMin : ∑ l : L p f, min (I.cap f) (I.upper p f l) * y p f l =
      min (I.cap f) (I.upper p f l₀) :=
    sum_mul_eq_of_eq_one_of_sum_eq_one_of_isBinary (fun l ↦ min (I.cap f) (I.upper p f l))
      (h.level_sum_eq_one p f) (h.y_binary p f) hl₀
  rw [hMin]
  exact le_min (h.x_le_cap p f) (hUp ▸ h.x_le_upper p f)

end FirstStageAccessors

/-- Full feasibility predicate for PP-DESUP on `(x, y, δ, z, w, o)`. -/
def IsFeasible [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)] [∀ p, Fintype (D p)]
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (δ : ∀ p, D p → ℝ)
    (z w o : ∀ p (d : D p), S p d → ℝ) : Prop :=
  (∀ f : F, ∑ p : P, x p f ≤ I.cap f) ∧
  (∀ (p : P) (f : F), ∑ l : L p f, y p f l = 1) ∧
  (∀ (p : P) (f : F),
    ∑ l : L p f, I.lower p f l * y p f l ≤ x p f ∧
    x p f ≤ ∑ l : L p f, I.upper p f l * y p f l) ∧
  (∀ p : P, ∑ d : D p, δ p d = 1) ∧
  (∀ (p : P) (d : D p),
    (Fintype.card F : ℝ) * δ p d ≤ ∑ f : F, y p f (I.levelOf p f d)) ∧
  (∀ (p : P) (d : D p) (s : S p d), z p d s = ∑ f : F, I.yield p f d s * x p f) ∧
  (∀ (p : P) (d : D p) (s : S p d), w p d s ≤ I.demand p d s) ∧
  (∀ (p : P) (d : D p) (s : S p d), w p d s + o p d s = z p d s) ∧
  (∀ (p : P) (f : F), 0 ≤ x p f) ∧
  (∀ (p : P) (f : F) (l : L p f), IsBinary (y p f l)) ∧
  (∀ (p : P) (d : D p), IsBinary (δ p d)) ∧
  (∀ (p : P) (d : D p) (s : S p d), 0 ≤ z p d s ∧ 0 ≤ w p d s ∧ 0 ≤ o p d s)

lemma isFeasible_def [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)] [∀ p, Fintype (D p)]
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (δ : ∀ p, D p → ℝ)
    (z w o : ∀ p (d : D p), S p d → ℝ) :
    I.IsFeasible x y δ z w o =
      ((∀ f : F, ∑ p : P, x p f ≤ I.cap f) ∧
       (∀ (p : P) (f : F), ∑ l : L p f, y p f l = 1) ∧
       (∀ (p : P) (f : F),
         ∑ l : L p f, I.lower p f l * y p f l ≤ x p f ∧
         x p f ≤ ∑ l : L p f, I.upper p f l * y p f l) ∧
       (∀ p : P, ∑ d : D p, δ p d = 1) ∧
       (∀ (p : P) (d : D p),
         (Fintype.card F : ℝ) * δ p d ≤ ∑ f : F, y p f (I.levelOf p f d)) ∧
       (∀ (p : P) (d : D p) (s : S p d), z p d s = ∑ f : F, I.yield p f d s * x p f) ∧
       (∀ (p : P) (d : D p) (s : S p d), w p d s ≤ I.demand p d s) ∧
       (∀ (p : P) (d : D p) (s : S p d), w p d s + o p d s = z p d s) ∧
       (∀ (p : P) (f : F), 0 ≤ x p f) ∧
       (∀ (p : P) (f : F) (l : L p f), IsBinary (y p f l)) ∧
       (∀ (p : P) (d : D p), IsBinary (δ p d)) ∧
       (∀ (p : P) (d : D p) (s : S p d), 0 ≤ z p d s ∧ 0 ≤ w p d s ∧ 0 ≤ o p d s)) := by
  rfl

@[simp, grind =]
lemma isFeasible_iff [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)] [∀ p, Fintype (D p)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {δ : ∀ p, D p → ℝ}
    {z w o : ∀ p (d : D p), S p d → ℝ} :
    I.IsFeasible x y δ z w o ↔
      (∀ f : F, ∑ p : P, x p f ≤ I.cap f) ∧
      (∀ (p : P) (f : F), ∑ l : L p f, y p f l = 1) ∧
      (∀ (p : P) (f : F),
        ∑ l : L p f, I.lower p f l * y p f l ≤ x p f ∧
        x p f ≤ ∑ l : L p f, I.upper p f l * y p f l) ∧
      (∀ p : P, ∑ d : D p, δ p d = 1) ∧
      (∀ (p : P) (d : D p),
        (Fintype.card F : ℝ) * δ p d ≤ ∑ f : F, y p f (I.levelOf p f d)) ∧
      (∀ (p : P) (d : D p) (s : S p d), z p d s = ∑ f : F, I.yield p f d s * x p f) ∧
      (∀ (p : P) (d : D p) (s : S p d), w p d s ≤ I.demand p d s) ∧
      (∀ (p : P) (d : D p) (s : S p d), w p d s + o p d s = z p d s) ∧
      (∀ (p : P) (f : F), 0 ≤ x p f) ∧
      (∀ (p : P) (f : F) (l : L p f), IsBinary (y p f l)) ∧
      (∀ (p : P) (d : D p), IsBinary (δ p d)) ∧
      (∀ (p : P) (d : D p) (s : S p d), 0 ≤ z p d s ∧ 0 ≤ w p d s ∧ 0 ≤ o p d s) := by
  rfl

/-- Characterization of `IsFeasible` separating `IsFirstStageFeasible` from distribution and
recourse constraints. -/
theorem isFeasible_iff_firstStage [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {δ : ∀ p, D p → ℝ}
    {z w o : ∀ p (d : D p), S p d → ℝ} :
    I.IsFeasible x y δ z w o ↔
      I.IsFirstStageFeasible x y ∧
      (∀ p : P, ∑ d : D p, δ p d = 1) ∧
      (∀ (p : P) (d : D p),
        (Fintype.card F : ℝ) * δ p d ≤ ∑ f : F, y p f (I.levelOf p f d)) ∧
      (∀ (p : P) (d : D p) (s : S p d), z p d s = I.inventory x p d s) ∧
      (∀ (p : P) (d : D p) (s : S p d), w p d s ≤ I.demand p d s) ∧
      (∀ (p : P) (d : D p) (s : S p d), w p d s + o p d s = z p d s) ∧
      (∀ (p : P) (d : D p), IsBinary (δ p d)) ∧
      (∀ (p : P) (d : D p) (s : S p d), 0 ≤ z p d s ∧ 0 ≤ w p d s ∧ 0 ≤ o p d s) := by
  simp only [isFeasible_iff, isFirstStageFeasible_iff, inventory_apply]
  tauto

section FeasibleAccessors

variable [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)] [∀ p, Fintype (D p)] {I}
  {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {δ : ∀ p, D p → ℝ}
  {z w o : ∀ p (d : D p), S p d → ℝ}

/-- Every full PP-DESUP feasible solution has a feasible first-stage component `(x, y)`. -/
theorem IsFeasible.isFirstStageFeasible (h : I.IsFeasible x y δ z w o) :
    I.IsFirstStageFeasible x y :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

/-- Distribution simplex constraint `∑ d, \delta_{pd} = 1`. -/
theorem IsFeasible.delta_sum_eq_one (h : I.IsFeasible x y δ z w o) (p : P) :
    ∑ d : D p, δ p d = 1 := h.2.2.2.1 p

/-- Linking constraint `|F| \delta_{pd} ≤ ∑ f, y_{p, f, l(p, f, d)}`. -/
theorem IsFeasible.level_card_delta_le (h : I.IsFeasible x y δ z w o) (p : P) (d : D p) :
    (Fintype.card F : ℝ) * δ p d ≤ ∑ f : F, y p f (I.levelOf p f d) :=
  h.2.2.2.2.1 p d

/-- Inventory identity `z_{pds} = ∑ f, Y_{pfds} x_{pf}`. -/
theorem IsFeasible.z_eq_inventory (h : I.IsFeasible x y δ z w o) (p : P) (d : D p) (s : S p d) :
    z p d s = I.inventory x p d s :=
  h.2.2.2.2.2.1 p d s

/-- Demand cap `w_{pds} ≤ D_{pds}`. -/
theorem IsFeasible.w_le_demand (h : I.IsFeasible x y δ z w o) (p : P) (d : D p) (s : S p d) :
    w p d s ≤ I.demand p d s :=
  h.2.2.2.2.2.2.1 p d s

/-- Inventory balance `w_{pds} + o_{pds} = z_{pds}`. -/
theorem IsFeasible.w_add_o_eq_z (h : I.IsFeasible x y δ z w o) (p : P) (d : D p) (s : S p d) :
    w p d s + o p d s = z p d s :=
  h.2.2.2.2.2.2.2.1 p d s

/-- Binary integrality `\delta_{pd} ∈ {0, 1}`. -/
theorem IsFeasible.delta_binary (h : I.IsFeasible x y δ z w o) (p : P) (d : D p) :
    IsBinary (δ p d) :=
  h.2.2.2.2.2.2.2.2.2.2.1 p d

/-- Inventory nonnegativity `0 ≤ z_{pds}`. -/
theorem IsFeasible.z_nonneg (h : I.IsFeasible x y δ z w o) (p : P) (d : D p) (s : S p d) :
    0 ≤ z p d s := (h.2.2.2.2.2.2.2.2.2.2.2 p d s).1

/-- Full-price sales nonnegativity `0 ≤ w_{pds}`. -/
theorem IsFeasible.w_nonneg (h : I.IsFeasible x y δ z w o) (p : P) (d : D p) (s : S p d) :
    0 ≤ w p d s := (h.2.2.2.2.2.2.2.2.2.2.2 p d s).2.1

/-- Discounted excess sales nonnegativity `0 ≤ o_{pds}`. -/
theorem IsFeasible.o_nonneg (h : I.IsFeasible x y δ z w o) (p : P) (d : D p) (s : S p d) :
    0 ≤ o p d s := (h.2.2.2.2.2.2.2.2.2.2.2 p d s).2.2

/-- Full-price sales cannot exceed available inventory (`w_{pds} ≤ z_{pds}`). -/
theorem IsFeasible.w_le_z (h : I.IsFeasible x y δ z w o) (p : P) (d : D p) (s : S p d) :
    w p d s ≤ z p d s := by
  linarith [h.w_add_o_eq_z p d s, h.o_nonneg p d s]

/-- Discounted excess sales cannot exceed available inventory (`o_{pds} ≤ z_{pds}`). -/
theorem IsFeasible.o_le_z (h : I.IsFeasible x y δ z w o) (p : P) (d : D p) (s : S p d) :
    o p d s ≤ z p d s := by
  linarith [h.w_add_o_eq_z p d s, h.w_nonneg p d s]

end FeasibleAccessors

/-- Tightened PP-DESUP feasibility obtained by replacing `U_{pfl}` with `\min\{B_f, U_{pfl}\}`. -/
def IsTightenedFeasible [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)] [∀ p, Fintype (D p)]
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (δ : ∀ p, D p → ℝ)
    (z w o : ∀ p (d : D p), S p d → ℝ) : Prop :=
  (∀ f : F, ∑ p : P, x p f ≤ I.cap f) ∧
  (∀ (p : P) (f : F), ∑ l : L p f, y p f l = 1) ∧
  (∀ (p : P) (f : F),
    ∑ l : L p f, I.lower p f l * y p f l ≤ x p f ∧
    x p f ≤ ∑ l : L p f, min (I.cap f) (I.upper p f l) * y p f l) ∧
  (∀ p : P, ∑ d : D p, δ p d = 1) ∧
  (∀ (p : P) (d : D p),
    (Fintype.card F : ℝ) * δ p d ≤ ∑ f : F, y p f (I.levelOf p f d)) ∧
  (∀ (p : P) (d : D p) (s : S p d), z p d s = ∑ f : F, I.yield p f d s * x p f) ∧
  (∀ (p : P) (d : D p) (s : S p d), w p d s ≤ I.demand p d s) ∧
  (∀ (p : P) (d : D p) (s : S p d), w p d s + o p d s = z p d s) ∧
  (∀ (p : P) (f : F), 0 ≤ x p f) ∧
  (∀ (p : P) (f : F) (l : L p f), IsBinary (y p f l)) ∧
  (∀ (p : P) (d : D p), IsBinary (δ p d)) ∧
  (∀ (p : P) (d : D p) (s : S p d), 0 ≤ z p d s ∧ 0 ≤ w p d s ∧ 0 ≤ o p d s)

lemma isTightenedFeasible_def [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (δ : ∀ p, D p → ℝ)
    (z w o : ∀ p (d : D p), S p d → ℝ) :
    I.IsTightenedFeasible x y δ z w o =
      ((∀ f : F, ∑ p : P, x p f ≤ I.cap f) ∧
       (∀ (p : P) (f : F), ∑ l : L p f, y p f l = 1) ∧
       (∀ (p : P) (f : F),
         ∑ l : L p f, I.lower p f l * y p f l ≤ x p f ∧
         x p f ≤ ∑ l : L p f, min (I.cap f) (I.upper p f l) * y p f l) ∧
       (∀ p : P, ∑ d : D p, δ p d = 1) ∧
       (∀ (p : P) (d : D p),
         (Fintype.card F : ℝ) * δ p d ≤ ∑ f : F, y p f (I.levelOf p f d)) ∧
       (∀ (p : P) (d : D p) (s : S p d), z p d s = ∑ f : F, I.yield p f d s * x p f) ∧
       (∀ (p : P) (d : D p) (s : S p d), w p d s ≤ I.demand p d s) ∧
       (∀ (p : P) (d : D p) (s : S p d), w p d s + o p d s = z p d s) ∧
       (∀ (p : P) (f : F), 0 ≤ x p f) ∧
       (∀ (p : P) (f : F) (l : L p f), IsBinary (y p f l)) ∧
       (∀ (p : P) (d : D p), IsBinary (δ p d)) ∧
       (∀ (p : P) (d : D p) (s : S p d), 0 ≤ z p d s ∧ 0 ≤ w p d s ∧ 0 ≤ o p d s)) := by
  rfl

@[simp, grind =]
lemma isTightenedFeasible_iff [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {δ : ∀ p, D p → ℝ}
    {z w o : ∀ p (d : D p), S p d → ℝ} :
    I.IsTightenedFeasible x y δ z w o ↔
      (∀ f : F, ∑ p : P, x p f ≤ I.cap f) ∧
      (∀ (p : P) (f : F), ∑ l : L p f, y p f l = 1) ∧
      (∀ (p : P) (f : F),
        ∑ l : L p f, I.lower p f l * y p f l ≤ x p f ∧
        x p f ≤ ∑ l : L p f, min (I.cap f) (I.upper p f l) * y p f l) ∧
      (∀ p : P, ∑ d : D p, δ p d = 1) ∧
      (∀ (p : P) (d : D p),
        (Fintype.card F : ℝ) * δ p d ≤ ∑ f : F, y p f (I.levelOf p f d)) ∧
      (∀ (p : P) (d : D p) (s : S p d), z p d s = ∑ f : F, I.yield p f d s * x p f) ∧
      (∀ (p : P) (d : D p) (s : S p d), w p d s ≤ I.demand p d s) ∧
      (∀ (p : P) (d : D p) (s : S p d), w p d s + o p d s = z p d s) ∧
      (∀ (p : P) (f : F), 0 ≤ x p f) ∧
      (∀ (p : P) (f : F) (l : L p f), IsBinary (y p f l)) ∧
      (∀ (p : P) (d : D p), IsBinary (δ p d)) ∧
      (∀ (p : P) (d : D p) (s : S p d), 0 ≤ z p d s ∧ 0 ≤ w p d s ∧ 0 ≤ o p d s) := by
  rfl

/-- Exact equivalence between tightened feasibility (`min B_f U_{pfl}`) and PP-DESUP feasibility. -/
theorem isTightenedFeasible_iff_isFeasible [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {δ : ∀ p, D p → ℝ}
    {z w o : ∀ p (d : D p), S p d → ℝ} :
    I.IsTightenedFeasible x y δ z w o ↔ I.IsFeasible x y δ z w o := by
  constructor
  · intro h
    refine ⟨h.1, h.2.1, fun p f ↦ ⟨(h.2.2.1 p f).1, ?_⟩, h.2.2.2⟩
    refine le_trans (h.2.2.1 p f).2 (Finset.sum_le_sum fun l _ ↦ ?_)
    exact mul_le_mul_of_nonneg_right (min_le_right _ _)
      (h.2.2.2.2.2.2.2.2.2.1 p f l).nonneg
  · intro h
    refine ⟨h.1, h.2.1, fun p f ↦ ⟨(h.2.2.1 p f).1, ?_⟩, h.2.2.2⟩
    exact h.isFirstStageFeasible.x_le_min_cap_upper p f

/-- Set of achievable objective values of feasible PP-DESUP solutions. -/
def feasibleObjSet [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)] : Set ℝ :=
  {v : ℝ | ∃ x y δ z w o, I.IsFeasible x y δ z w o ∧ v = I.obj x δ w o}

lemma feasibleObjSet_def [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)] :
    I.feasibleObjSet =
      {v : ℝ | ∃ x y δ z w o, I.IsFeasible x y δ z w o ∧ v = I.obj x δ w o} := by
  rfl

@[simp, grind =]
lemma mem_feasibleObjSet_iff [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)] {v : ℝ} :
    v ∈ I.feasibleObjSet ↔ ∃ x y δ z w o, I.IsFeasible x y δ z w o ∧ v = I.obj x δ w o := by
  rfl

/-- Optimal objective value `v^*_{PP-DESUP} = \sup I.feasibleObjSet`. -/
noncomputable def optVal [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)] : ℝ :=
  sSup I.feasibleObjSet

lemma optVal_def [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)] :
    I.optVal = sSup I.feasibleObjSet := by
  rfl

/-- Boundedness above of the feasible PP-DESUP objective set holds unconditionally. -/
theorem bddAbove_feasibleObjSet [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)] :
    BddAbove I.feasibleObjSet := by
  let Bnd (p : P) (d : D p) (s : S p d) : ℝ :=
    ∑ f : F, |I.yield p f d s| * max (I.cap f) 0
  let M : ℝ :=
    (∑ p : P, ∑ f : F, |I.cost p f| * max (I.cap f) 0) +
      ∑ p : P, ∑ d : D p, ∑ s : S p d,
        |I.prob p d s| * ((|I.price p| + |I.discountPrice p|) * Bnd p d s)
  refine ⟨M, ?_⟩
  rintro _ ⟨x, y, δ, z, w, o, hFeas, rfl⟩
  have hxBound (p : P) (f : F) : |x p f| ≤ max (I.cap f) 0 := by
    rw [abs_of_nonneg (hFeas.isFirstStageFeasible.x_nonneg p f)]
    exact le_trans (hFeas.isFirstStageFeasible.x_le_cap p f) (le_max_left _ _)
  have hzBound (p : P) (d : D p) (s : S p d) : |z p d s| ≤ Bnd p d s := by
    rw [hFeas.z_eq_inventory p d s, inventory_apply]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun f _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hxBound p f) (abs_nonneg _)
  have hCost : -(∑ p : P, ∑ f : F, I.cost p f * x p f) ≤
      ∑ p : P, ∑ f : F, |I.cost p f| * max (I.cap f) 0 := by
    refine le_trans (neg_le_abs _) (le_trans (Finset.abs_sum_le_sum_abs _ _) ?_)
    refine Finset.sum_le_sum fun p _ ↦ le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun f _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hxBound p f) (abs_nonneg _)
  have hRev : ∑ p : P, ∑ d : D p, δ p d *
        ∑ s : S p d, I.prob p d s * (I.price p * w p d s + I.discountPrice p * o p d s) ≤
      ∑ p : P, ∑ d : D p, ∑ s : S p d,
        |I.prob p d s| * ((|I.price p| + |I.discountPrice p|) * Bnd p d s) := by
    refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    have hδ : |δ p d| ≤ 1 := by
      rw [abs_of_nonneg (hFeas.delta_binary p d).nonneg]
      exact (hFeas.delta_binary p d).le_one
    have hInner :
        |∑ s : S p d, I.prob p d s * (I.price p * w p d s + I.discountPrice p * o p d s)| ≤
          ∑ s : S p d, |I.prob p d s| * ((|I.price p| + |I.discountPrice p|) * Bnd p d s) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hw : |w p d s| ≤ Bnd p d s := by
        rw [abs_of_nonneg (hFeas.w_nonneg p d s)]
        exact le_trans (hFeas.w_le_z p d s) (le_trans (le_abs_self _) (hzBound p d s))
      have ho : |o p d s| ≤ Bnd p d s := by
        rw [abs_of_nonneg (hFeas.o_nonneg p d s)]
        exact le_trans (hFeas.o_le_z p d s) (le_trans (le_abs_self _) (hzBound p d s))
      calc
        |I.price p * w p d s + I.discountPrice p * o p d s| ≤
            |I.price p * w p d s| + |I.discountPrice p * o p d s| := abs_add_le _ _
        _ = |I.price p| * |w p d s| + |I.discountPrice p| * |o p d s| := by simp only [abs_mul]
        _ ≤ |I.price p| * Bnd p d s + |I.discountPrice p| * Bnd p d s :=
            add_le_add (mul_le_mul_of_nonneg_left hw (abs_nonneg _))
              (mul_le_mul_of_nonneg_left ho (abs_nonneg _))
        _ = (|I.price p| + |I.discountPrice p|) * Bnd p d s := (add_mul _ _ _).symm
    calc
      |δ p d| *
          |∑ s : S p d, I.prob p d s * (I.price p * w p d s + I.discountPrice p * o p d s)| ≤
          1 * ∑ s : S p d, |I.prob p d s| * ((|I.price p| + |I.discountPrice p|) * Bnd p d s) :=
        mul_le_mul hδ hInner (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [obj_apply]
  exact add_le_add hCost hRev

/-- Any feasible PP-DESUP solution satisfies `I.obj x δ w o ≤ I.optVal`. -/
theorem obj_le_optVal [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {δ : ∀ p, D p → ℝ}
    {z w o : ∀ p (d : D p), S p d → ℝ}
    (hFeas : I.IsFeasible x y δ z w o) :
    I.obj x δ w o ≤ I.optVal :=
  le_csSup I.bddAbove_feasibleObjSet ⟨x, y, δ, z, w, o, hFeas, rfl⟩

/-- Upper bound criterion for `I.optVal`: if `(I.feasibleObjSet).Nonempty` and every feasible
solution has objective at most `M`, then `I.optVal ≤ M`. -/
theorem optVal_le_of_forall [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)]
    {M : ℝ} (hNe : I.feasibleObjSet.Nonempty)
    (hLe : ∀ x y δ z w o, I.IsFeasible x y δ z w o → I.obj x δ w o ≤ M) :
    I.optVal ≤ M :=
  csSup_le hNe (by rintro _ ⟨x, y, δ, z, w, o, hFeas, rfl⟩; exact hLe x y δ z w o hFeas)

end Formulation

end PPDesup

end Papers.arxiv_2506_23780
