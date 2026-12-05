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

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2506_23780.Model

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# McCormick Linearization of PP-DESUP (Appendix A)

Formalizes the exact mixed-integer linear programming reformulation of PP-DESUP from Section 3.2
and Appendix A of `arXiv:2506.23780v1`, together with general
binary-continuous McCormick envelope properties, the excess-inventory upper bound `N_{pds}`, the
tightened capacity-level upper bound identity, and the exact optimal-value equivalence
`v^*_{Lin} = v^*_{PP-DESUP}`, under standard Lean axioms.

## Main declarations

- **Binary-continuous McCormick envelope**:
  `Papers.arxiv_2506_23780.PPDesup.SatisfiesMcCormick`,
  `Papers.arxiv_2506_23780.PPDesup.satisfiesMcCormick_one_iff`,
  `Papers.arxiv_2506_23780.PPDesup.satisfiesMcCormick_zero_iff`,
  `Papers.arxiv_2506_23780.PPDesup.SatisfiesMcCormick.le_mul`,
  `Papers.arxiv_2506_23780.PPDesup.satisfiesMcCormick_mul`,
  `Papers.arxiv_2506_23780.PPDesup.nonneg_and_satisfiesMcCormick_iff_eq_mul`.
- **Excess-inventory bound & tightened level bound**:
  `Papers.arxiv_2506_23780.PPDesup.maxUpper`,
  `Papers.arxiv_2506_23780.PPDesup.excessBound`,
  `Papers.arxiv_2506_23780.PPDesup.IsFeasible.o_le_excessBound`,
  `Papers.arxiv_2506_23780.PPDesup.sum_min_cap_upper_mul_eq`.
- **Linearized PP-DESUP formulation & equivalence**:
  `Papers.arxiv_2506_23780.PPDesup.linearizedObj`,
  `Papers.arxiv_2506_23780.PPDesup.IsLinearizedFeasible`,
  `Papers.arxiv_2506_23780.PPDesup.isLinearizedFeasible_literal_iff`,
  `Papers.arxiv_2506_23780.PPDesup.linearizedObj_le_obj_of_isLinearizedFeasible`,
  `Papers.arxiv_2506_23780.PPDesup.isLinearizedFeasible_of_isFeasible`,
  `Papers.arxiv_2506_23780.PPDesup.linearizedFeasibleObjSet`,
  `Papers.arxiv_2506_23780.PPDesup.linearizedOptVal`,
  `Papers.arxiv_2506_23780.PPDesup.linearizedOptVal_eq_optVal`,
  `Papers.arxiv_2506_23780.linearizedOptVal_fig1Example`.

## Source correspondence

Corresponds to `preprint.tex` (`arXiv:2506.23780v1`), Section 3.2
(tightened upper bound `\min\{B_f, U_{pfl}\}` and McCormick linearization remark) and Appendix A
(`\label{app:linearized_pp_desup}`, excess-inventory upper bound `N_{pds}`, and linearized model
`\eqref{eq:fullmodel}`).

## Formalization Notes

None for Appendix A.
-/

public section

namespace Papers.arxiv_2506_23780

open Optimization

namespace PPDesup

section McCormickEnvelope

/-- Three-inequality McCormick linearization predicate enforcing `m = δ * u` in maximization
objectives for a binary variable `δ ∈ {0, 1}` and a continuous variable `u ∈ [0, U]`:
`m ≤ u`, `m ≤ U * δ`, and `u - U * (1 - δ) ≤ m`. -/
def SatisfiesMcCormick (δ u U m : ℝ) : Prop :=
  m ≤ u ∧ m ≤ U * δ ∧ u - U * (1 - δ) ≤ m

lemma satisfiesMcCormick_def (δ u U m : ℝ) :
    SatisfiesMcCormick δ u U m = (m ≤ u ∧ m ≤ U * δ ∧ u - U * (1 - δ) ≤ m) := by
  rfl

@[simp, grind =]
lemma satisfiesMcCormick_iff {δ u U m : ℝ} :
    SatisfiesMcCormick δ u U m ↔ m ≤ u ∧ m ≤ U * δ ∧ u - U * (1 - δ) ≤ m := by
  rfl

/-- Upper-bound inequality `m ≤ u` of `SatisfiesMcCormick`. -/
theorem SatisfiesMcCormick.le_var {δ u U m : ℝ} (h : SatisfiesMcCormick δ u U m) : m ≤ u :=
  h.1

/-- Binary-scaled upper-bound inequality `m ≤ U * δ` of `SatisfiesMcCormick`. -/
theorem SatisfiesMcCormick.le_bound_mul {δ u U m : ℝ} (h : SatisfiesMcCormick δ u U m) :
    m ≤ U * δ :=
  h.2.1

/-- Lower-bound inequality `u - U * (1 - δ) ≤ m` of `SatisfiesMcCormick`. -/
theorem SatisfiesMcCormick.sub_bound_le {δ u U m : ℝ} (h : SatisfiesMcCormick δ u U m) :
    u - U * (1 - δ) ≤ m :=
  h.2.2

/-- When `δ = 1` and `u ≤ U`, `SatisfiesMcCormick 1 u U m` forces `m = u`. -/
theorem satisfiesMcCormick_one_iff {u U m : ℝ} (huU : u ≤ U) :
    SatisfiesMcCormick 1 u U m ↔ m = u := by
  rw [satisfiesMcCormick_iff]
  constructor
  · intro h
    linarith [h.1, h.2.2]
  · rintro rfl
    refine ⟨le_rfl, ?_, ?_⟩ <;> linarith

/-- When `δ = 0` and `0 ≤ u`, `SatisfiesMcCormick 0 u U m` reduces to `u - U ≤ m ∧ m ≤ 0`. -/
theorem satisfiesMcCormick_zero_iff {u U m : ℝ} (hu0 : 0 ≤ u) :
    SatisfiesMcCormick 0 u U m ↔ u - U ≤ m ∧ m ≤ 0 := by
  rw [satisfiesMcCormick_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩ <;> linarith [h.2.1, h.2.2]
  · rintro ⟨hLo, hHi⟩
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- For any binary `δ` and `0 ≤ u ≤ U`, every solution to `SatisfiesMcCormick δ u U m` satisfies
the upper bound `m ≤ δ * u`. -/
theorem SatisfiesMcCormick.le_mul {δ u U m : ℝ} (hδ : IsBinary δ) (hu0 : 0 ≤ u) (huU : u ≤ U)
    (h : SatisfiesMcCormick δ u U m) :
    m ≤ δ * u := by
  rcases (isBinary_iff δ).mp hδ with rfl | rfl
  · have hZero := ((satisfiesMcCormick_zero_iff hu0).mp h).2
    linarith
  · have hOne := (satisfiesMcCormick_one_iff huU).mp h
    linarith

/-- For any binary `δ` and `0 ≤ u ≤ U`, the product `m = δ * u` satisfies `SatisfiesMcCormick`. -/
theorem satisfiesMcCormick_mul {δ u U : ℝ} (hδ : IsBinary δ) (hu0 : 0 ≤ u) (huU : u ≤ U) :
    SatisfiesMcCormick δ u U (δ * u) := by
  rcases (isBinary_iff δ).mp hδ with rfl | rfl
  · exact (satisfiesMcCormick_zero_iff hu0).mpr ⟨by linarith, by linarith⟩
  · exact (satisfiesMcCormick_one_iff huU).mpr (one_mul u)

/-- Standard four-inequality McCormick characterization: for binary `δ` and `0 ≤ u ≤ U`,
`0 ≤ m ∧ SatisfiesMcCormick δ u U m` holds if and only if `m = δ * u`. -/
theorem nonneg_and_satisfiesMcCormick_iff_eq_mul {δ u U m : ℝ} (hδ : IsBinary δ) (hu0 : 0 ≤ u)
    (huU : u ≤ U) :
    0 ≤ m ∧ SatisfiesMcCormick δ u U m ↔ m = δ * u := by
  constructor
  · rintro ⟨hm0, hMc⟩
    rcases (isBinary_iff δ).mp hδ with rfl | rfl
    · have hZero := ((satisfiesMcCormick_zero_iff hu0).mp hMc).2
      linarith
    · rw [one_mul]
      exact (satisfiesMcCormick_one_iff huU).mp hMc
  · rintro rfl
    refine ⟨?_, satisfiesMcCormick_mul hδ hu0 huU⟩
    rcases (isBinary_iff δ).mp hδ with rfl | rfl
    · simp
    · simpa using hu0

end McCormickEnvelope

section ExcessInventoryBound

variable {P F : Type*} {L : P → F → Type*} {D : P → Type*} {S : ∀ p : P, D p → Type*}
variable (I : PPDesup P F L D S)

/-- Maximum upper volume limit `\max_{l \in \mathcal{L}_{pf}} U_{pfl}` across production levels
for product `p` at facility `f`. -/
def maxUpper [∀ p f, Fintype (L p f)] (p : P) (f : F) [Nonempty (L p f)] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (I.upper p f)

lemma maxUpper_def [∀ p f, Fintype (L p f)] (p : P) (f : F) [Nonempty (L p f)] :
    I.maxUpper p f = Finset.univ.sup' Finset.univ_nonempty (I.upper p f) := by
  rfl

@[simp, grind =]
lemma maxUpper_apply [∀ p f, Fintype (L p f)] (p : P) (f : F) [Nonempty (L p f)] :
    I.maxUpper p f = Finset.univ.sup' Finset.univ_nonempty (I.upper p f) := by
  rfl

/-- Every level upper bound `U_{pfl}` is at most `I.maxUpper p f`. -/
theorem upper_le_maxUpper [∀ p f, Fintype (L p f)] (p : P) (f : F) [Nonempty (L p f)]
    (l : L p f) :
    I.upper p f l ≤ I.maxUpper p f :=
  Finset.le_sup' (I.upper p f) (Finset.mem_univ l)

/-- Scenario excess-inventory upper bound
`N_{pds} = \sum_{f \in \mathcal{F}} Y_{pfds} \min\{B_f, \max_{l \in \mathcal{L}_{pf}} U_{pfl}\}`. -/
def excessBound [Fintype F] [∀ p f, Fintype (L p f)] [∀ p f, Nonempty (L p f)]
    (p : P) (d : D p) (s : S p d) : ℝ :=
  ∑ f : F, I.yield p f d s * min (I.cap f) (I.maxUpper p f)

lemma excessBound_def [Fintype F] [∀ p f, Fintype (L p f)] [∀ p f, Nonempty (L p f)]
    (p : P) (d : D p) (s : S p d) :
    I.excessBound p d s = ∑ f : F, I.yield p f d s * min (I.cap f) (I.maxUpper p f) := by
  rfl

@[simp, grind =]
lemma excessBound_apply [Fintype F] [∀ p f, Fintype (L p f)] [∀ p f, Nonempty (L p f)]
    (p : P) (d : D p) (s : S p d) :
    I.excessBound p d s = ∑ f : F, I.yield p f d s * min (I.cap f) (I.maxUpper p f) := by
  rfl

/-- Under first-stage feasibility, each allocation satisfies
`x_{pf} ≤ \min\{B_f, \max_{l \in \mathcal{L}_{pf}} U_{pfl}\}`. -/
theorem x_le_min_cap_maxUpper [Fintype P] [∀ p f, Fintype (L p f)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ}
    (hFeas : I.IsFirstStageFeasible x y) (p : P) (f : F) [Nonempty (L p f)] :
    x p f ≤ min (I.cap f) (I.maxUpper p f) := by
  refine le_min (hFeas.x_le_cap p f) ?_
  have hSumLe : ∑ l : L p f, I.upper p f l * y p f l ≤ I.maxUpper p f := by
    calc
      ∑ l : L p f, I.upper p f l * y p f l ≤ ∑ l : L p f, I.maxUpper p f * y p f l :=
        Finset.sum_le_sum fun l _ ↦
          mul_le_mul_of_nonneg_right (I.upper_le_maxUpper p f l) (hFeas.y_binary p f l).nonneg
      _ = I.maxUpper p f * ∑ l : L p f, y p f l := (Finset.mul_sum _ _ _).symm
      _ = I.maxUpper p f * 1 := by rw [hFeas.level_sum_eq_one p f]
      _ = I.maxUpper p f := mul_one _
  exact le_trans (hFeas.x_le_upper p f) hSumLe

/-- Under first-stage feasibility and nonnegative yields, scenario inventory is bounded above by
`N_{pds}` (`I.inventory x p d s ≤ I.excessBound p d s`). -/
theorem inventory_le_excessBound [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p f, Nonempty (L p f)] {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ}
    (hFeas : I.IsFirstStageFeasible x y) {p : P} {d : D p} {s : S p d}
    (hY : ∀ f : F, 0 ≤ I.yield p f d s) :
    I.inventory x p d s ≤ I.excessBound p d s := by
  rw [inventory_apply, excessBound_apply]
  exact Finset.sum_le_sum fun f _ ↦
    mul_le_mul_of_nonneg_left (I.x_le_min_cap_maxUpper hFeas p f) (hY f)

/-- Under full PP-DESUP feasibility and nonnegative yields, discounted excess sales satisfy
`o_{pds} ≤ N_{pds}` (`o p d s ≤ I.excessBound p d s`). -/
theorem IsFeasible.o_le_excessBound [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)] {I : PPDesup P F L D S}
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {δ : ∀ p, D p → ℝ}
    {z w o : ∀ p (d : D p), S p d → ℝ}
    (hFeas : I.IsFeasible x y δ z w o) {p : P} {d : D p} {s : S p d}
    (hY : ∀ f : F, 0 ≤ I.yield p f d s) :
    o p d s ≤ I.excessBound p d s := by
  calc
    o p d s ≤ z p d s := hFeas.o_le_z p d s
    _ = I.inventory x p d s := hFeas.z_eq_inventory p d s
    _ ≤ I.excessBound p d s := I.inventory_le_excessBound hFeas.isFirstStageFeasible hY

/-- On any binary simplex vector `v : ι → ℝ` and nonnegative capacity `0 ≤ B`,
`\sum_i \min\{B, U_i v_i\} = \sum_i \min\{B, U_i\} v_i`. -/
theorem sum_min_cap_upper_mul_eq {ι : Type*} [Fintype ι] (B : ℝ) (U : ι → ℝ) {v : ι → ℝ}
    (hB : 0 ≤ B) (hSum : ∑ i : ι, v i = 1) (hBin : ∀ i : ι, IsBinary (v i)) :
    ∑ i : ι, min B (U i * v i) = ∑ i : ι, min B (U i) * v i := by
  obtain ⟨i₀, hi₀⟩ := (existsUnique_eq_one_of_sum_eq_one_of_isBinary hSum hBin).exists
  have hRhs : ∑ i : ι, min B (U i) * v i = min B (U i₀) :=
    sum_mul_eq_of_eq_one_of_sum_eq_one_of_isBinary (fun i ↦ min B (U i)) hSum hBin hi₀
  rw [hRhs, Finset.sum_eq_single i₀]
  · rw [hi₀, mul_one]
  · intro i _ hne
    rw [eq_zero_of_ne_of_eq_one_of_sum_eq_one_of_isBinary hSum hBin hi₀ hne, mul_zero,
      min_eq_right hB]
  · intro hNotMem
    exact False.elim (hNotMem (Finset.mem_univ i₀))

end ExcessInventoryBound

section LinearizedFormulation

variable {P F : Type*} {L : P → F → Type*} {D : P → Type*} {S : ∀ p : P, D p → Type*}
variable (I : PPDesup P F L D S)

/-- Linearized expected profit objective
`-\sum_{p,f} C_{pf} x_{pf} + \sum_{p,d,s} \pi_{sd} (P_p \mu_{pds} + O_p \rho_{pds})`. -/
def linearizedObj [Fintype P] [Fintype F] [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)]
    (x : P → F → ℝ) (μ ρ : ∀ p (d : D p), S p d → ℝ) : ℝ :=
  -(∑ p : P, ∑ f : F, I.cost p f * x p f) +
    ∑ p : P, ∑ d : D p, ∑ s : S p d,
      I.prob p d s * (I.price p * μ p d s + I.discountPrice p * ρ p d s)

lemma linearizedObj_def [Fintype P] [Fintype F] [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)]
    (x : P → F → ℝ) (μ ρ : ∀ p (d : D p), S p d → ℝ) :
    I.linearizedObj x μ ρ =
      -(∑ p : P, ∑ f : F, I.cost p f * x p f) +
        ∑ p : P, ∑ d : D p, ∑ s : S p d,
          I.prob p d s * (I.price p * μ p d s + I.discountPrice p * ρ p d s) := by
  rfl

@[simp, grind =]
lemma linearizedObj_apply [Fintype P] [Fintype F] [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)]
    (x : P → F → ℝ) (μ ρ : ∀ p (d : D p), S p d → ℝ) :
    I.linearizedObj x μ ρ =
      -(∑ p : P, ∑ f : F, I.cost p f * x p f) +
        ∑ p : P, ∑ d : D p, ∑ s : S p d,
          I.prob p d s * (I.price p * μ p d s + I.discountPrice p * ρ p d s) := by
  rfl

/-- Zero allocations and zero linearized revenue variables give zero objective value. -/
theorem linearizedObj_zero [Fintype P] [Fintype F] [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)] :
    I.linearizedObj 0 0 0 = 0 := by
  simp [linearizedObj_apply]

/-- Feasibility predicate for the McCormick linearized PP-DESUP formulation on
`(x, y, δ, z, w, o, μ, ρ)`. -/
def IsLinearizedFeasible [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)]
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (δ : ∀ p, D p → ℝ)
    (z w o μ ρ : ∀ p (d : D p), S p d → ℝ) : Prop :=
  I.IsTightenedFeasible x y δ z w o ∧
  (∀ (p : P) (d : D p) (s : S p d),
    SatisfiesMcCormick (δ p d) (w p d s) (I.demand p d s) (μ p d s)) ∧
  (∀ (p : P) (d : D p) (s : S p d),
    SatisfiesMcCormick (δ p d) (o p d s) (I.excessBound p d s) (ρ p d s))

lemma isLinearizedFeasible_def [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)]
    (x : P → F → ℝ) (y : ∀ p f, L p f → ℝ) (δ : ∀ p, D p → ℝ)
    (z w o μ ρ : ∀ p (d : D p), S p d → ℝ) :
    I.IsLinearizedFeasible x y δ z w o μ ρ =
      (I.IsTightenedFeasible x y δ z w o ∧
       (∀ (p : P) (d : D p) (s : S p d),
         SatisfiesMcCormick (δ p d) (w p d s) (I.demand p d s) (μ p d s)) ∧
       (∀ (p : P) (d : D p) (s : S p d),
         SatisfiesMcCormick (δ p d) (o p d s) (I.excessBound p d s) (ρ p d s))) := by
  rfl

@[simp, grind =]
lemma isLinearizedFeasible_iff [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {δ : ∀ p, D p → ℝ}
    {z w o μ ρ : ∀ p (d : D p), S p d → ℝ} :
    I.IsLinearizedFeasible x y δ z w o μ ρ ↔
      I.IsTightenedFeasible x y δ z w o ∧
      (∀ (p : P) (d : D p) (s : S p d),
        SatisfiesMcCormick (δ p d) (w p d s) (I.demand p d s) (μ p d s)) ∧
      (∀ (p : P) (d : D p) (s : S p d),
        SatisfiesMcCormick (δ p d) (o p d s) (I.excessBound p d s) (ρ p d s)) := by
  rfl

/-- Characterization of `IsLinearizedFeasible` in terms of `IsFeasible` and the two families of
McCormick envelope constraints. -/
theorem isLinearizedFeasible_iff_isFeasible [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {δ : ∀ p, D p → ℝ}
    {z w o μ ρ : ∀ p (d : D p), S p d → ℝ} :
    I.IsLinearizedFeasible x y δ z w o μ ρ ↔
      I.IsFeasible x y δ z w o ∧
      (∀ (p : P) (d : D p) (s : S p d),
        SatisfiesMcCormick (δ p d) (w p d s) (I.demand p d s) (μ p d s)) ∧
      (∀ (p : P) (d : D p) (s : S p d),
        SatisfiesMcCormick (δ p d) (o p d s) (I.excessBound p d s) (ρ p d s)) := by
  simp only [isLinearizedFeasible_iff, I.isTightenedFeasible_iff_isFeasible]

/-- Every feasible solution `(x, y, δ, z, w, o, μ, ρ)` to the linearized model projects to a
feasible PP-DESUP solution `(x, y, δ, z, w, o)`. -/
theorem IsLinearizedFeasible.isFeasible [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)]
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {δ : ∀ p, D p → ℝ}
    {z w o μ ρ : ∀ p (d : D p), S p d → ℝ}
    (h : I.IsLinearizedFeasible x y δ z w o μ ρ) :
    I.IsFeasible x y δ z w o :=
  (I.isLinearizedFeasible_iff_isFeasible.mp h).1

/-- Under nonnegative facility capacities `0 ≤ B_f`, `IsLinearizedFeasible` is equivalent to the
expanded constraint system with upper level bound
`x_{pf} ≤ \sum_{l \in \mathcal{L}_{pf}} \min\{B_f, U_{pfl} y_{pfl}\}`. -/
theorem isLinearizedFeasible_literal_iff [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)]
    (hCap : ∀ f : F, 0 ≤ I.cap f)
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {δ : ∀ p, D p → ℝ}
    {z w o μ ρ : ∀ p (d : D p), S p d → ℝ} :
    I.IsLinearizedFeasible x y δ z w o μ ρ ↔
      (∀ f : F, ∑ p : P, x p f ≤ I.cap f) ∧
      (∀ (p : P) (f : F), ∑ l : L p f, y p f l = 1) ∧
      (∀ (p : P) (f : F),
        ∑ l : L p f, I.lower p f l * y p f l ≤ x p f ∧
        x p f ≤ ∑ l : L p f, min (I.cap f) (I.upper p f l * y p f l)) ∧
      (∀ p : P, ∑ d : D p, δ p d = 1) ∧
      (∀ (p : P) (d : D p),
        (Fintype.card F : ℝ) * δ p d ≤ ∑ f : F, y p f (I.levelOf p f d)) ∧
      (∀ (p : P) (d : D p) (s : S p d), z p d s = ∑ f : F, I.yield p f d s * x p f) ∧
      (∀ (p : P) (d : D p) (s : S p d), w p d s ≤ I.demand p d s) ∧
      (∀ (p : P) (d : D p) (s : S p d), w p d s + o p d s = z p d s) ∧
      (∀ (p : P) (f : F), 0 ≤ x p f) ∧
      (∀ (p : P) (f : F) (l : L p f), IsBinary (y p f l)) ∧
      (∀ (p : P) (d : D p), IsBinary (δ p d)) ∧
      (∀ (p : P) (d : D p) (s : S p d), 0 ≤ z p d s ∧ 0 ≤ w p d s ∧ 0 ≤ o p d s) ∧
      (∀ (p : P) (d : D p) (s : S p d),
        SatisfiesMcCormick (δ p d) (w p d s) (I.demand p d s) (μ p d s)) ∧
      (∀ (p : P) (d : D p) (s : S p d),
        SatisfiesMcCormick (δ p d) (o p d s) (I.excessBound p d s) (ρ p d s)) := by
  rw [isLinearizedFeasible_iff, isTightenedFeasible_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, hMcW, hMcO⟩
    refine ⟨h1, h2, fun p f ↦ ⟨(h3 p f).1, ?_⟩, h4, h5, h6, h7, h8, h9, h10, h11, h12, hMcW, hMcO⟩
    rw [sum_min_cap_upper_mul_eq (I.cap f) (I.upper p f) (hCap f) (h2 p f) (h10 p f)]
    exact (h3 p f).2
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hMcW, hMcO⟩
    refine ⟨⟨h1, h2, fun p f ↦ ⟨(h3 p f).1, ?_⟩, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, hMcW, hMcO⟩
    rw [← sum_min_cap_upper_mul_eq (I.cap f) (I.upper p f) (hCap f) (h2 p f) (h10 p f)]
    exact (h3 p f).2

/-- Substituting exact products `\mu_{pds} = \delta_{pd} w_{pds}` and
`\rho_{pds} = \delta_{pd} o_{pds}` recovers `I.obj x δ w o` identically. -/
theorem linearizedObj_mul_eq_obj [Fintype P] [Fintype F] [∀ p, Fintype (D p)]
    [∀ p d, Fintype (S p d)]
    (x : P → F → ℝ) (δ : ∀ p, D p → ℝ) (w o : ∀ p (d : D p), S p d → ℝ) :
    I.linearizedObj x (fun p d s ↦ δ p d * w p d s) (fun p d s ↦ δ p d * o p d s) =
      I.obj x δ w o := by
  rw [linearizedObj_apply, obj_apply]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Any feasible PP-DESUP solution `(x, y, δ, z, w, o)` lifts via `\mu_{pds} = \delta_{pd} w_{pds}`
and `\rho_{pds} = \delta_{pd} o_{pds}` to a feasible solution of the linearized model. -/
theorem isLinearizedFeasible_of_isFeasible [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)]
    (hYield : ∀ (p : P) (f : F) (d : D p) (s : S p d), 0 ≤ I.yield p f d s)
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {δ : ∀ p, D p → ℝ}
    {z w o : ∀ p (d : D p), S p d → ℝ}
    (hFeas : I.IsFeasible x y δ z w o) :
    I.IsLinearizedFeasible x y δ z w o
      (fun p d s ↦ δ p d * w p d s) (fun p d s ↦ δ p d * o p d s) := by
  rw [isLinearizedFeasible_iff_isFeasible]
  refine ⟨hFeas, fun p d s ↦ ?_, fun p d s ↦ ?_⟩
  · exact satisfiesMcCormick_mul (hFeas.delta_binary p d)
      (hFeas.w_nonneg p d s) (hFeas.w_le_demand p d s)
  · exact satisfiesMcCormick_mul (hFeas.delta_binary p d)
      (hFeas.o_nonneg p d s) (hFeas.o_le_excessBound fun f ↦ hYield p f d s)

/-- Under nonnegative probabilities, prices, salvage prices, and yields, every linearized feasible
solution has linearized objective bounded above by the true PP-DESUP objective `I.obj x δ w o`. -/
theorem linearizedObj_le_obj_of_isLinearizedFeasible [Fintype P] [Fintype F]
    [∀ p f, Fintype (L p f)] [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)]
    [∀ p d, Fintype (S p d)]
    (hProb : ∀ (p : P) (d : D p) (s : S p d), 0 ≤ I.prob p d s)
    (hPrice : ∀ p : P, 0 ≤ I.price p)
    (hDisc : ∀ p : P, 0 ≤ I.discountPrice p)
    (hYield : ∀ (p : P) (f : F) (d : D p) (s : S p d), 0 ≤ I.yield p f d s)
    {x : P → F → ℝ} {y : ∀ p f, L p f → ℝ} {δ : ∀ p, D p → ℝ}
    {z w o μ ρ : ∀ p (d : D p), S p d → ℝ}
    (hFeas : I.IsLinearizedFeasible x y δ z w o μ ρ) :
    I.linearizedObj x μ ρ ≤ I.obj x δ w o := by
  have hOrig : I.IsFeasible x y δ z w o := hFeas.isFeasible
  rw [linearizedObj_apply, obj_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun d _ ↦ ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hμ : μ p d s ≤ δ p d * w p d s :=
    (hFeas.2.1 p d s).le_mul (hOrig.delta_binary p d)
      (hOrig.w_nonneg p d s) (hOrig.w_le_demand p d s)
  have hρ : ρ p d s ≤ δ p d * o p d s :=
    (hFeas.2.2 p d s).le_mul (hOrig.delta_binary p d)
      (hOrig.o_nonneg p d s) (hOrig.o_le_excessBound fun f ↦ hYield p f d s)
  have hTerm :
      I.price p * μ p d s + I.discountPrice p * ρ p d s ≤
        I.price p * (δ p d * w p d s) + I.discountPrice p * (δ p d * o p d s) :=
    add_le_add (mul_le_mul_of_nonneg_left hμ (hPrice p))
      (mul_le_mul_of_nonneg_left hρ (hDisc p))
  calc
    I.prob p d s * (I.price p * μ p d s + I.discountPrice p * ρ p d s) ≤
        I.prob p d s *
          (I.price p * (δ p d * w p d s) + I.discountPrice p * (δ p d * o p d s)) :=
      mul_le_mul_of_nonneg_left hTerm (hProb p d s)
    _ = δ p d * (I.prob p d s * (I.price p * w p d s + I.discountPrice p * o p d s)) := by
      ring

/-- Set of achievable objective values of the McCormick linearized PP-DESUP formulation. -/
def linearizedFeasibleObjSet [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)] : Set ℝ :=
  {v : ℝ | ∃ x y δ z w o μ ρ,
    I.IsLinearizedFeasible x y δ z w o μ ρ ∧ v = I.linearizedObj x μ ρ}

lemma linearizedFeasibleObjSet_def [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)] :
    I.linearizedFeasibleObjSet =
      {v : ℝ | ∃ x y δ z w o μ ρ,
        I.IsLinearizedFeasible x y δ z w o μ ρ ∧ v = I.linearizedObj x μ ρ} := by
  rfl

@[simp, grind =]
lemma mem_linearizedFeasibleObjSet_iff [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)] {v : ℝ} :
    v ∈ I.linearizedFeasibleObjSet ↔
      ∃ x y δ z w o μ ρ, I.IsLinearizedFeasible x y δ z w o μ ρ ∧ v = I.linearizedObj x μ ρ := by
  rfl

/-- Optimal objective value `v^*_{Lin} = \sup I.linearizedFeasibleObjSet` of the linearized
PP-DESUP model. -/
noncomputable def linearizedOptVal [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)] : ℝ :=
  sSup I.linearizedFeasibleObjSet

lemma linearizedOptVal_def [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)] :
    I.linearizedOptVal = sSup I.linearizedFeasibleObjSet := by
  rfl

/-- Every achievable PP-DESUP objective value is also achievable in the McCormick linearization
whenever yields are nonnegative. -/
theorem feasibleObjSet_subset_linearizedFeasibleObjSet [Fintype P] [Fintype F]
    [∀ p f, Fintype (L p f)] [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)]
    [∀ p d, Fintype (S p d)]
    (hYield : ∀ (p : P) (f : F) (d : D p) (s : S p d), 0 ≤ I.yield p f d s) :
    I.feasibleObjSet ⊆ I.linearizedFeasibleObjSet := by
  rintro v hv
  rw [mem_feasibleObjSet_iff] at hv
  rcases hv with ⟨x, y, δ, z, w, o, hFeas, rfl⟩
  rw [mem_linearizedFeasibleObjSet_iff]
  refine ⟨x, y, δ, z, w, o,
    fun p d s ↦ δ p d * w p d s, fun p d s ↦ δ p d * o p d s,
    I.isLinearizedFeasible_of_isFeasible hYield hFeas, ?_⟩
  exact (I.linearizedObj_mul_eq_obj x δ w o).symm

/-- Under `Regular`, `0 ∈ I.linearizedFeasibleObjSet` and `I.linearizedFeasibleObjSet.Nonempty`. -/
theorem nonempty_linearizedFeasibleObjSet [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)]
    (hReg : I.Regular) :
    I.linearizedFeasibleObjSet.Nonempty :=
  ⟨0, I.feasibleObjSet_subset_linearizedFeasibleObjSet hReg.yield_nonneg
    (zero_mem_feasibleObjSet hReg.cap_nonneg hReg.demand_nonneg hReg.zero_level
      hReg.level_bijective)⟩

/-- Under `Regular`, `I.linearizedFeasibleObjSet` is bounded above by `I.optVal`. -/
theorem bddAbove_linearizedFeasibleObjSet [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)]
    (hReg : I.Regular) :
    BddAbove I.linearizedFeasibleObjSet := by
  refine ⟨I.optVal, ?_⟩
  rintro v hv
  rw [mem_linearizedFeasibleObjSet_iff] at hv
  rcases hv with ⟨x, y, δ, z, w, o, μ, ρ, hFeas, rfl⟩
  exact le_trans
    (I.linearizedObj_le_obj_of_isLinearizedFeasible hReg.prob_nonneg
      (fun p ↦ le_of_lt (hReg.price_pos p)) hReg.discountPrice_nonneg hReg.yield_nonneg hFeas)
    (I.obj_le_optVal hFeas.isFeasible)

/-- Exactness of the McCormick linearization: under `Regular`, the optimal objective value of the
linearized MILP equals `v^*_{PP-DESUP}` (`I.optVal`). -/
theorem linearizedOptVal_eq_optVal [Fintype P] [Fintype F] [∀ p f, Fintype (L p f)]
    [∀ p f, Nonempty (L p f)] [∀ p, Fintype (D p)] [∀ p d, Fintype (S p d)]
    (hReg : I.Regular) :
    I.linearizedOptVal = I.optVal := by
  apply le_antisymm
  · rw [linearizedOptVal_def]
    refine csSup_le (I.nonempty_linearizedFeasibleObjSet hReg) ?_
    rintro v hv
    rw [mem_linearizedFeasibleObjSet_iff] at hv
    rcases hv with ⟨x, y, δ, z, w, o, μ, ρ, hFeas, rfl⟩
    exact le_trans
      (I.linearizedObj_le_obj_of_isLinearizedFeasible hReg.prob_nonneg
        (fun p ↦ le_of_lt (hReg.price_pos p)) hReg.discountPrice_nonneg hReg.yield_nonneg hFeas)
      (I.obj_le_optVal hFeas.isFeasible)
  · rw [optVal_def, linearizedOptVal_def]
    refine csSup_le_csSup (I.bddAbove_linearizedFeasibleObjSet hReg) ?_
      (I.feasibleObjSet_subset_linearizedFeasibleObjSet hReg.yield_nonneg)
    exact ⟨0, zero_mem_feasibleObjSet hReg.cap_nonneg hReg.demand_nonneg hReg.zero_level
      hReg.level_bijective⟩

end LinearizedFormulation

end PPDesup

section Fig1ExampleLinearization

/-- On the concrete instance `fig1Example`, the linearized optimal value equals
`fig1Example.optVal`. -/
theorem linearizedOptVal_fig1Example :
    fig1Example.linearizedOptVal = fig1Example.optVal :=
  fig1Example.linearizedOptVal_eq_optVal regular_fig1Example

end Fig1ExampleLinearization

end Papers.arxiv_2506_23780
