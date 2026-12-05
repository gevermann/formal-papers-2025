module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Tianchun Li, Mengshi Lu, Pengyi
   Shi, "Dynamic Redeployment of Nurses Across Hospitals: A Sample Robust Optimization
   Approach", arXiv:2509.07387, https://arxiv.org/abs/2509.07387v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07387.Defs
public import PaperLib.Optimization.LinearProgramming.RobustDuality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sample-Centered Uncertainty Sets, SRO Model, and Proposition 1 (`arXiv:2509.07387`)

Formalization of Sections 4.1–4.2 and Appendix B.1 of
Wei Liu, Tianchun Li, Mengshi Lu, and Pengyi Shi, *Dynamic Redeployment of Nurses Across Hospitals:
A Sample Robust Optimization Approach* (`arXiv:2509.07387`,
`Nurse_transshipment_problem_2.tex`):

1. **Sample-centered $\ell_\infty$ uncertainty sets**: nonnegative
   infinity-norm ball
   `sroUncertaintySet ξ₀ ε = {ζ | IsNonnegDemand ζ ∧ ∀ t i, |ζ t i - ξ₀ t i| ≤ ε}`, exact
   coordinatewise box bounds `boxLower ξ₀ ε t i = max (ξ₀ t i - ε) 0` and
   `boxUpper ξ₀ ε t i = ξ₀ t i + ε`, Sample Average Approximation (SAA) singleton limit at `ε = 0`
   (`sroUncertaintySet_zero_eq_singleton`), and exact `Matrix.matrixPolyhedron` characterization
   (`sroUncertaintySet_eq_matrixPolyhedron`).
2. **Sample robust optimization problem**: worst-case sample cost
   `worstCaseSampleCost`, sample robust objective `sroPolicyObj`, and exact SAA specialization
   `sroPolicyObj_zero_eq_stochasticObj`.
3. **Epigraph linearization Proposition 1**: auxiliary epigraph cost
   `dailyEpigraphDeployCost` / `epigraphDeployCost`, feasibility `IsPointEpigraphFeasible` /
   `IsEpigraphPolicyFeasible`, exact lift `(exactEpigraphX, exactEpigraphY)`, upper bound
   `deployCost_le_epigraphDeployCost`, single-policy inequality `prop_reformulation_policy_le`,
   exact lifting `prop_reformulation_exact_lift`, and optimal-value equivalence
   `prop_reformulation_inf_eq`.

## Main declarations

- `Papers.arxiv_2509_07387.boxLower`, `Papers.arxiv_2509_07387.boxUpper`,
  `Papers.arxiv_2509_07387.sroUncertaintySet`,
  `Papers.arxiv_2509_07387.mem_sroUncertaintySet_iff`,
  `Papers.arxiv_2509_07387.sroUncertaintySet_zero_eq_singleton`,
  `Papers.arxiv_2509_07387.boxConstraintMatrix`,
  `Papers.arxiv_2509_07387.sroUncertaintySet_eq_matrixPolyhedron`.
- `Papers.arxiv_2509_07387.worstCaseSampleCost`, `Papers.arxiv_2509_07387.sroPolicyObj`,
  `Papers.arxiv_2509_07387.sroPolicyObj_zero_eq_stochasticObj`.
- `Papers.arxiv_2509_07387.dailyEpigraphDeployCost`,
  `Papers.arxiv_2509_07387.epigraphDeployCost`,
  `Papers.arxiv_2509_07387.IsPointEpigraphFeasible`,
  `Papers.arxiv_2509_07387.exactEpigraphX`, `Papers.arxiv_2509_07387.exactEpigraphY`,
  `Papers.arxiv_2509_07387.deployCost_le_epigraphDeployCost`,
  `Papers.arxiv_2509_07387.IsEpigraphPolicyFeasible`,
  `Papers.arxiv_2509_07387.sroEpigraphObj`,
  `Papers.arxiv_2509_07387.prop_reformulation_policy_le`,
  `Papers.arxiv_2509_07387.prop_reformulation_exact_lift`,
  `Papers.arxiv_2509_07387.prop_reformulation_inf_eq`.

## Source correspondence

- `Nurse_transshipment_problem_2.tex`, Sections 4.1–4.2 and
  Appendix B.1:
  - Uncertainty set `\label{uncertaintyset}` (L1002–1065): `sroUncertaintySet`,
    `mem_sroUncertaintySet_iff`, `sroUncertaintySet_zero_eq_singleton`.
  - SRO model `\label{eq:DRO}` (L1076–1086): `worstCaseSampleCost`, `sroPolicyObj`,
    `sroPolicyObj_zero_eq_stochasticObj`.
  - Proposition 1 `\label{prop:reformulation}` (L1130–1150, proof L2477–2542):
    `deployCost_le_epigraphDeployCost`, `prop_reformulation_policy_le`,
    `prop_reformulation_exact_lift`, `prop_reformulation_inf_eq`.

## Formalization Notes

- For `\label{uncertaintyset}` (L1059–1062, L2490), the interval rewrite omits the nonnegativity
  constraint `ζ ∈ Ξ` (`max (ξ - ε) 0 ≤ ζ`) and swaps `\bar ζ` / `\underline ζ` in L2490 (see
  `Discrepancies.lean` and `README.md#formalization-notes`).

Zero `sorry`s, standard Lean axioms only.
-/

@[expose] public section

namespace Papers.arxiv_2509_07387

/-! ### 1. Sample-Centered Infinity-Norm Uncertainty Sets and Polyhedron Characterization -/

section UncertaintySet

variable {L T : ℕ}

/-- Lower coordinate bound `max (ξ_t^{i,n} - ε_N) 0` of the nonnegative `\ell_\infty` ball
`sroUncertaintySet`. -/
def boxLower (ξ₀ : DemandMatrix L T) (ε : ℝ) (t : Fin T) (i : Fin L) : ℝ :=
  max (ξ₀ t i - ε) 0

/-- Definitional unfolding lemma for `boxLower`. -/
lemma boxLower_def (ξ₀ : DemandMatrix L T) (ε : ℝ) (t : Fin T) (i : Fin L) :
    boxLower ξ₀ ε t i = max (ξ₀ t i - ε) 0 := rfl

/-- Upper coordinate bound `ξ_t^{i,n} + ε_N` of `sroUncertaintySet`. -/
def boxUpper (ξ₀ : DemandMatrix L T) (ε : ℝ) (t : Fin T) (i : Fin L) : ℝ :=
  ξ₀ t i + ε

/-- Definitional unfolding lemma for `boxUpper`. -/
lemma boxUpper_def (ξ₀ : DemandMatrix L T) (ε : ℝ) (t : Fin T) (i : Fin L) :
    boxUpper ξ₀ ε t i = ξ₀ t i + ε := rfl

/-- Lower bound `boxLower` is always nonnegative. -/
lemma zero_le_boxLower (ξ₀ : DemandMatrix L T) (ε : ℝ) (t : Fin T) (i : Fin L) :
    0 ≤ boxLower ξ₀ ε t i :=
  le_max_right _ _

/-- When `IsNonnegDemand ξ₀` and `0 ≤ ε`, `boxLower ξ₀ ε t i ≤ boxUpper ξ₀ ε t i`. -/
lemma boxLower_le_boxUpper {ξ₀ : DemandMatrix L T} (hξ₀ : IsNonnegDemand ξ₀)
    {ε : ℝ} (hε : 0 ≤ ε) (t : Fin T) (i : Fin L) :
    boxLower ξ₀ ε t i ≤ boxUpper ξ₀ ε t i := by
  rw [boxLower_def, boxUpper_def]
  exact max_le (by linarith) (by linarith [hξ₀ t i])

/-- Sample-centered `\ell_\infty` uncertainty set
`\mathcal{U}_N^n = { ζ ∈ Ξ | ‖ζ - ξ^n‖_∞ ≤ ε_N }`. -/
def sroUncertaintySet (ξ₀ : DemandMatrix L T) (ε : ℝ) : Set (DemandMatrix L T) :=
  {ζ : DemandMatrix L T | IsNonnegDemand ζ ∧ ∀ t i, |ζ t i - ξ₀ t i| ≤ ε}

/-- Definitional unfolding lemma for `sroUncertaintySet`. -/
lemma sroUncertaintySet_def (ξ₀ : DemandMatrix L T) (ε : ℝ) :
    sroUncertaintySet ξ₀ ε =
      {ζ : DemandMatrix L T | IsNonnegDemand ζ ∧ ∀ t i, |ζ t i - ξ₀ t i| ≤ ε} := rfl

/-- Exact coordinatewise interval characterization of `\mathcal{U}_N^n`:
`ζ ∈ sroUncertaintySet ξ₀ ε ↔ ∀ t i, boxLower ξ₀ ε t i ≤ ζ t i ∧ ζ t i ≤ boxUpper ξ₀ ε t i`. -/
@[simp, grind =]
theorem mem_sroUncertaintySet_iff {ξ₀ : DemandMatrix L T} {ε : ℝ} {ζ : DemandMatrix L T} :
    ζ ∈ sroUncertaintySet ξ₀ ε ↔
      ∀ t i, boxLower ξ₀ ε t i ≤ ζ t i ∧ ζ t i ≤ boxUpper ξ₀ ε t i := by
  simp only [sroUncertaintySet, Set.mem_ofPred_eq, isNonnegDemand_iff, boxLower, boxUpper, abs_le,
    max_le_iff]
  constructor
  · intro ⟨h0, hdiff⟩ t i
    exact ⟨⟨by linarith [(hdiff t i).1], h0 t i⟩, by linarith [(hdiff t i).2]⟩
  · intro h
    refine ⟨fun t i ↦ (h t i).1.2, fun t i ↦ ⟨?_, ?_⟩⟩
    · linarith [(h t i).1.1]
    · linarith [(h t i).2]

/-- The sample path `ξ₀` itself lies in `sroUncertaintySet ξ₀ ε` whenever `IsNonnegDemand ξ₀`
and `0 ≤ ε`. -/
lemma self_mem_sroUncertaintySet {ξ₀ : DemandMatrix L T} (hξ₀ : IsNonnegDemand ξ₀)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ξ₀ ∈ sroUncertaintySet ξ₀ ε :=
  ⟨hξ₀, fun _ _ ↦ by simpa using hε⟩

/-- `sroUncertaintySet ξ₀ ε` is nonempty whenever `IsNonnegDemand ξ₀` and `0 ≤ ε`. -/
lemma sroUncertaintySet_nonempty {ξ₀ : DemandMatrix L T} (hξ₀ : IsNonnegDemand ξ₀)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (sroUncertaintySet ξ₀ ε).Nonempty :=
  ⟨ξ₀, self_mem_sroUncertaintySet hξ₀ hε⟩

/-- When `ε = 0` and `IsNonnegDemand ξ₀`, the uncertainty set reduces to `{ξ₀}`, yielding the
Sample Average Approximation (SAA) baseline. -/
theorem sroUncertaintySet_zero_eq_singleton {ξ₀ : DemandMatrix L T} (hξ₀ : IsNonnegDemand ξ₀) :
    sroUncertaintySet ξ₀ 0 = {ξ₀} := by
  ext ζ
  rw [mem_sroUncertaintySet_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    ext t i
    have hti := h t i
    simp only [boxLower_def, boxUpper_def, sub_zero, add_zero, max_eq_left (hξ₀ t i)] at hti
    exact le_antisymm hti.2 hti.1
  · rintro rfl t i
    simp only [boxLower_def, boxUpper_def, sub_zero, add_zero, max_eq_left (hξ₀ t i)]
    exact ⟨le_rfl, le_rfl⟩

/-- The upper-corner matrix `boxUpper ξ₀ ε` lies in `sroUncertaintySet ξ₀ ε` whenever
`IsNonnegDemand ξ₀` and `0 ≤ ε`. -/
lemma boxUpper_mem_sroUncertaintySet {ξ₀ : DemandMatrix L T} (hξ₀ : IsNonnegDemand ξ₀)
    {ε : ℝ} (hε : 0 ≤ ε) :
    boxUpper ξ₀ ε ∈ sroUncertaintySet ξ₀ ε :=
  mem_sroUncertaintySet_iff.mpr fun t i ↦ ⟨boxLower_le_boxUpper hξ₀ hε t i, le_rfl⟩

/-- Every matrix in `sroUncertaintySet ξ₀ ε` is componentwise bounded above by `boxUpper ξ₀ ε`. -/
lemma le_boxUpper_of_mem {ξ₀ : DemandMatrix L T} {ε : ℝ} {ζ : DemandMatrix L T}
    (hζ : ζ ∈ sroUncertaintySet ξ₀ ε) (t : Fin T) (i : Fin L) :
    ζ t i ≤ boxUpper ξ₀ ε t i :=
  (mem_sroUncertaintySet_iff.mp hζ t i).2

/-- Monotonicity of uncertainty sets with respect to the robust radius `ε`. -/
lemma sroUncertaintySet_mono {ξ₀ : DemandMatrix L T} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    sroUncertaintySet ξ₀ ε₁ ⊆ sroUncertaintySet ξ₀ ε₂ := fun _ hζ ↦
  ⟨hζ.1, fun t i ↦ (hζ.2 t i).trans hε⟩

/-- Box constraint matrix `[I; -I]` for representing `sroUncertaintySet` as a
`Matrix.matrixPolyhedron`. -/
def boxConstraintMatrix (L T : ℕ) :
    Matrix ((Fin T × Fin L) ⊕ (Fin T × Fin L)) (Fin T × Fin L) ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl p => if p = c then 1 else 0
    | Sum.inr p => if p = c then -1 else 0

/-- Left block entry of `boxConstraintMatrix`. -/
@[simp]
lemma boxConstraintMatrix_apply_inl (L T : ℕ) (p c : Fin T × Fin L) :
    boxConstraintMatrix L T (Sum.inl p) c = if p = c then 1 else 0 := rfl

/-- Right block entry of `boxConstraintMatrix`. -/
@[simp]
lemma boxConstraintMatrix_apply_inr (L T : ℕ) (p c : Fin T × Fin L) :
    boxConstraintMatrix L T (Sum.inr p) c = if p = c then -1 else 0 := rfl

/-- Connection to `Matrix.matrixPolyhedron`: viewing `DemandMatrix L T` as `(Fin T × Fin L) → ℝ`
via `Matrix.stackVec`, `sroUncertaintySet ξ₀ ε` equals the box polyhedron determined by upper and
lower half-spaces. -/
theorem sroUncertaintySet_eq_matrixPolyhedron (ξ₀ : DemandMatrix L T) (ε : ℝ) :
    sroUncertaintySet ξ₀ ε =
      {ζ : DemandMatrix L T |
        Matrix.stackVec ζ ∈ Matrix.matrixPolyhedron (boxConstraintMatrix L T)
          (Sum.elim (Matrix.stackVec (boxUpper ξ₀ ε)) (-Matrix.stackVec (boxLower ξ₀ ε)))} := by
  ext ζ
  rw [mem_sroUncertaintySet_iff]
  simp only [Set.mem_ofPred_eq, Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Prod.forall, Matrix.stackVec_apply]
  have hmul (t : Fin T) (i : Fin L) :
      Matrix.mulVec (boxConstraintMatrix L T) (Matrix.stackVec ζ) (Sum.inl (t, i)) = ζ t i ∧
      Matrix.mulVec (boxConstraintMatrix L T) (Matrix.stackVec ζ) (Sum.inr (t, i)) = -ζ t i := by
    simp only [Matrix.mulVec, dotProduct, boxConstraintMatrix_apply_inl,
      boxConstraintMatrix_apply_inr, Matrix.stackVec_apply]
    constructor
    · rw [Finset.sum_eq_single (t, i)]
      · simp
      · intro p _ hp
        simp [Ne.symm hp]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
    · rw [Finset.sum_eq_single (t, i)]
      · simp
      · intro p _ hp
        simp [Ne.symm hp]
      · intro h
        exact False.elim (h (Finset.mem_univ _))
  constructor
  · intro h
    refine ⟨fun t i ↦ ?_, fun t i ↦ ?_⟩
    · rw [(hmul t i).1]; exact (h t i).2
    · rw [(hmul t i).2]; exact neg_le_neg (h t i).1
  · intro ⟨h1, h2⟩ t i
    have hu := h1 t i
    have hl := h2 t i
    rw [(hmul t i).1] at hu
    rw [(hmul t i).2, neg_le_neg_iff] at hl
    exact ⟨hl, hu⟩

end UncertaintySet

/-! ### 2. Sample Robust Optimization Model and Proposition 1 Epigraph Reformulation -/

section SampleRobustAndProp1

variable {L T : ℕ}

/-- Worst-case second-stage cost `sSup_{ζ ∈ U_N^n} deployCost spec a (b ζ) ζ` for sample `ξ₀`. -/
noncomputable def worstCaseSampleCost (spec : NetworkSpec L T) (ξ₀ : DemandMatrix L T) (ε : ℝ)
    (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T) : ℝ :=
  sSup ((fun ζ ↦ deployCost spec a (b ζ) ζ) '' sroUncertaintySet ξ₀ ε)

/-- Definitional unfolding lemma for `worstCaseSampleCost`. -/
lemma worstCaseSampleCost_def (spec : NetworkSpec L T) (ξ₀ : DemandMatrix L T) (ε : ℝ)
    (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T) :
    worstCaseSampleCost spec ξ₀ ε a b =
      sSup ((fun ζ ↦ deployCost spec a (b ζ) ζ) '' sroUncertaintySet ξ₀ ε) := rfl

/-- Sample Robust Optimization (SRO) objective `\label{eq:DRO}` over `N` samples with empirical
weight `N⁻¹`. -/
noncomputable def sroPolicyObj {N : ℕ} (spec : NetworkSpec L T) (ξ : Fin N → DemandMatrix L T)
    (ε : ℝ) (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T) : ℝ :=
  plannedCost spec a +
    (N : ℝ)⁻¹ * ∑ n : Fin N, worstCaseSampleCost spec (ξ n) ε a b

/-- Definitional unfolding lemma for `sroPolicyObj`. -/
lemma sroPolicyObj_def {N : ℕ} (spec : NetworkSpec L T) (ξ : Fin N → DemandMatrix L T)
    (ε : ℝ) (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T) :
    sroPolicyObj spec ξ ε a b =
      plannedCost spec a +
        (N : ℝ)⁻¹ * ∑ n : Fin N, worstCaseSampleCost spec (ξ n) ε a b := rfl

/-- When `ε = 0` and all sample trajectories are nonnegative, `sroPolicyObj` specializes exactly to
the uniform-weight Sample Average Approximation (SAA) stochastic objective `stochasticObj`. -/
theorem sroPolicyObj_zero_eq_stochasticObj {N : ℕ} (spec : NetworkSpec L T)
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n, IsNonnegDemand (ξ n))
    (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T) :
    sroPolicyObj spec ξ 0 a b = stochasticObj spec (fun _ ↦ (N : ℝ)⁻¹) ξ a b := by
  rw [sroPolicyObj_def, stochasticObj_def]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [worstCaseSampleCost_def, sroUncertaintySet_zero_eq_singleton (hξ n), Set.image_singleton,
    csSup_singleton]

/-- Linearized second-stage epigraph cost (`\label{eq:ldr_singlepolicy1}` inside supremum) using
auxiliary variables `x` and `y`. -/
def dailyEpigraphDeployCost (spec : NetworkSpec L T) (a b : TransferSchedule L T)
    (x : TransferSchedule L T) (y : DemandMatrix L T) (t : Fin T) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin L,
    (emergencyUnitCost spec t i j * x t i j +
      cancelAdjUnitCost spec t i j * (x t i j - b t i j + a t i j)) +
    ∑ i : Fin L, spec.shortageCost t i * y t i

/-- Definitional unfolding lemma for `dailyEpigraphDeployCost`. -/
lemma dailyEpigraphDeployCost_def (spec : NetworkSpec L T) (a b : TransferSchedule L T)
    (x : TransferSchedule L T) (y : DemandMatrix L T) (t : Fin T) :
    dailyEpigraphDeployCost spec a b x y t =
      ∑ i : Fin L, ∑ j : Fin L,
        (emergencyUnitCost spec t i j * x t i j +
          cancelAdjUnitCost spec t i j * (x t i j - b t i j + a t i j)) +
        ∑ i : Fin L, spec.shortageCost t i * y t i := rfl

/-- Total linearized second-stage epigraph cost across `t : Fin T`. -/
def epigraphDeployCost (spec : NetworkSpec L T) (a b : TransferSchedule L T)
    (x : TransferSchedule L T) (y : DemandMatrix L T) : ℝ :=
  ∑ t : Fin T, dailyEpigraphDeployCost spec a b x y t

/-- Definitional unfolding lemma for `epigraphDeployCost`. -/
lemma epigraphDeployCost_def (spec : NetworkSpec L T) (a b : TransferSchedule L T)
    (x : TransferSchedule L T) (y : DemandMatrix L T) :
    epigraphDeployCost spec a b x y = ∑ t : Fin T, dailyEpigraphDeployCost spec a b x y t := rfl

/-- Pointwise epigraph constraint predicate for auxiliary `(x, y)` on a demand matrix `ζ`
(`\label{eq:ldr_singlepolicy4}`–`\label{eq:ldr_singlepolicy7}`). -/
def IsPointEpigraphFeasible (spec : NetworkSpec L T) (a b x : TransferSchedule L T)
    (y ζ : DemandMatrix L T) : Prop :=
  (∀ t i, staffingImbalance spec b ζ t i ≤ y t i) ∧
  (∀ t i j, b t i j - a t i j ≤ x t i j) ∧
  (∀ t i j, 0 ≤ x t i j) ∧
  (∀ t i, 0 ≤ y t i)

/-- Definitional unfolding lemma for `IsPointEpigraphFeasible`. -/
lemma isPointEpigraphFeasible_def (spec : NetworkSpec L T) (a b x : TransferSchedule L T)
    (y ζ : DemandMatrix L T) :
    IsPointEpigraphFeasible spec a b x y ζ =
      ((∀ t i, staffingImbalance spec b ζ t i ≤ y t i) ∧
        (∀ t i j, b t i j - a t i j ≤ x t i j) ∧
        (∀ t i j, 0 ≤ x t i j) ∧
        (∀ t i, 0 ≤ y t i)) := rfl

@[simp, grind =]
lemma isPointEpigraphFeasible_iff (spec : NetworkSpec L T) (a b x : TransferSchedule L T)
    (y ζ : DemandMatrix L T) :
    IsPointEpigraphFeasible spec a b x y ζ ↔
      (∀ t i, staffingImbalance spec b ζ t i ≤ y t i) ∧
      (∀ t i j, b t i j - a t i j ≤ x t i j) ∧
      (∀ t i j, 0 ≤ x t i j) ∧
      (∀ t i, 0 ≤ y t i) := Iff.rfl

/-- Canonical exact choice of auxiliary variable `x`: `(b - a)⁺`. -/
def exactEpigraphX (a b : TransferSchedule L T) : TransferSchedule L T :=
  fun t i j ↦ max (b t i j - a t i j) 0

/-- Definitional unfolding lemma for `exactEpigraphX`. -/
lemma exactEpigraphX_def (a b : TransferSchedule L T) (t : Fin T) (i j : Fin L) :
    exactEpigraphX a b t i j = max (b t i j - a t i j) 0 := rfl

/-- Canonical exact choice of auxiliary variable `y`: `(δ(b, ζ))⁺`. -/
def exactEpigraphY (spec : NetworkSpec L T) (b : TransferSchedule L T)
    (ζ : DemandMatrix L T) : DemandMatrix L T :=
  fun t i ↦ max (staffingImbalance spec b ζ t i) 0

/-- Definitional unfolding lemma for `exactEpigraphY`. -/
lemma exactEpigraphY_def (spec : NetworkSpec L T) (b : TransferSchedule L T)
    (ζ : DemandMatrix L T) (t : Fin T) (i : Fin L) :
    exactEpigraphY spec b ζ t i = max (staffingImbalance spec b ζ t i) 0 := rfl

/-- Under exact choices `exactEpigraphX` and `exactEpigraphY`, `IsPointEpigraphFeasible` holds
identically. -/
lemma exactEpigraph_isPointEpigraphFeasible (spec : NetworkSpec L T)
    (a b : TransferSchedule L T) (ζ : DemandMatrix L T) :
    IsPointEpigraphFeasible spec a b (exactEpigraphX a b) (exactEpigraphY spec b ζ) ζ :=
  ⟨fun _ _ ↦ le_max_left _ _, fun _ _ _ ↦ le_max_left _ _,
    fun _ _ _ ↦ le_max_right _ _, fun _ _ ↦ le_max_right _ _⟩

/-- Under `exactEpigraphX` and `exactEpigraphY`, `epigraphDeployCost` equals `deployCost`
identically (with `(a - b)⁺ = x - b + a`). -/
theorem epigraphDeployCost_exact_eq_deployCost (spec : NetworkSpec L T)
    (a b : TransferSchedule L T) (ζ : DemandMatrix L T) :
    epigraphDeployCost spec a b (exactEpigraphX a b) (exactEpigraphY spec b ζ) =
      deployCost spec a b ζ := by
  rw [epigraphDeployCost_def, deployCost_def]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [dailyEpigraphDeployCost_def, dailyDeployCost_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [exactEpigraphX]
  congr 2
  rcases le_total (b t i j) (a t i j) with hba | hab
  · rw [max_eq_right (sub_nonpos.mpr hba), max_eq_left (sub_nonneg.mpr hba)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr hab), max_eq_right (sub_nonpos.mpr hab)]
    ring

/-- Monotonicity / upper bound in Proposition 1: when shortage costs `0 ≤ spec.shortageCost t i`
and emergency-plus-cancellation unit cost coefficients
`0 ≤ emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j` are nonnegative, any
epigraph-feasible `(x, y)` upper-bounds `deployCost spec a b ζ`. -/
theorem deployCost_le_epigraphDeployCost (spec : NetworkSpec L T)
    (hs : ∀ t i, 0 ≤ spec.shortageCost t i)
    (hec : ∀ t i j, 0 ≤ emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j)
    {a b x : TransferSchedule L T} {y ζ : DemandMatrix L T}
    (hfeas : IsPointEpigraphFeasible spec a b x y ζ) :
    deployCost spec a b ζ ≤ epigraphDeployCost spec a b x y := by
  rw [← epigraphDeployCost_exact_eq_deployCost spec a b ζ, epigraphDeployCost_def,
    epigraphDeployCost_def]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  simp only [dailyEpigraphDeployCost_def]
  refine add_le_add
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    (Finset.sum_le_sum fun i _ ↦ ?_)
  · have hx_ge : exactEpigraphX a b t i j ≤ x t i j :=
      max_le (hfeas.2.1 t i j) (hfeas.2.2.1 t i j)
    have hcoeff := hec t i j
    have hlin : emergencyUnitCost spec t i j * x t i j +
        cancelAdjUnitCost spec t i j * (x t i j - b t i j + a t i j) -
      (emergencyUnitCost spec t i j * exactEpigraphX a b t i j +
        cancelAdjUnitCost spec t i j * (exactEpigraphX a b t i j - b t i j + a t i j)) =
      (emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j) *
        (x t i j - exactEpigraphX a b t i j) := by
      ring
    have hd : 0 ≤ (emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j) *
        (x t i j - exactEpigraphX a b t i j) :=
      mul_nonneg hcoeff (sub_nonneg.mpr hx_ge)
    linarith
  · have hy_ge : exactEpigraphY spec b ζ t i ≤ y t i :=
      max_le (hfeas.1 t i) (hfeas.2.2.2 t i)
    exact mul_le_mul_of_nonneg_left hy_ge (hs t i)

/-- Sample-wise policy epigraph feasibility across union of sample uncertainty sets. -/
def IsEpigraphPolicyFeasible {N : ℕ} (spec : NetworkSpec L T) (ξ : Fin N → DemandMatrix L T)
    (ε : ℝ) (a : TransferSchedule L T)
    (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T) :
    Prop :=
  IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b ∧
  (∀ t : Fin T, ∀ ζ₁ ζ₂ : DemandMatrix L T, DemandPrefixEq t ζ₁ ζ₂ → x ζ₁ t = x ζ₂ t) ∧
  (∀ t : Fin T, ∀ ζ₁ ζ₂ : DemandMatrix L T, DemandPrefixEq t ζ₁ ζ₂ → y ζ₁ t = y ζ₂ t) ∧
  ∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
    IsPointEpigraphFeasible spec a (b ζ) (x ζ) (y ζ) ζ

/-- Definitional unfolding lemma for `IsEpigraphPolicyFeasible`. -/
lemma isEpigraphPolicyFeasible_def {N : ℕ} (spec : NetworkSpec L T) (ξ : Fin N → DemandMatrix L T)
    (ε : ℝ) (a : TransferSchedule L T)
    (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T) :
    IsEpigraphPolicyFeasible spec ξ ε a b x y =
      (IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b ∧
        (∀ t : Fin T, ∀ ζ₁ ζ₂ : DemandMatrix L T, DemandPrefixEq t ζ₁ ζ₂ → x ζ₁ t = x ζ₂ t) ∧
        (∀ t : Fin T, ∀ ζ₁ ζ₂ : DemandMatrix L T, DemandPrefixEq t ζ₁ ζ₂ → y ζ₁ t = y ζ₂ t) ∧
        ∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
          IsPointEpigraphFeasible spec a (b ζ) (x ζ) (y ζ) ζ) := rfl

@[simp, grind =]
lemma isEpigraphPolicyFeasible_iff {N : ℕ} {spec : NetworkSpec L T}
    {ξ : Fin N → DemandMatrix L T} {ε : ℝ} {a : TransferSchedule L T}
    {b x : DemandMatrix L T → TransferSchedule L T} {y : DemandMatrix L T → DemandMatrix L T} :
    IsEpigraphPolicyFeasible spec ξ ε a b x y ↔
      IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b ∧
      (∀ t : Fin T, ∀ ζ₁ ζ₂ : DemandMatrix L T, DemandPrefixEq t ζ₁ ζ₂ → x ζ₁ t = x ζ₂ t) ∧
      (∀ t : Fin T, ∀ ζ₁ ζ₂ : DemandMatrix L T, DemandPrefixEq t ζ₁ ζ₂ → y ζ₁ t = y ζ₂ t) ∧
      ∀ n : Fin N, ∀ ζ ∈ sroUncertaintySet (ξ n) ε,
        IsPointEpigraphFeasible spec a (b ζ) (x ζ) (y ζ) ζ := Iff.rfl

/-- Epigraph SRO objective `\label{eq:ldr_singlepolicy1}` across `N` samples. -/
noncomputable def sroEpigraphObj {N : ℕ} (spec : NetworkSpec L T) (ξ : Fin N → DemandMatrix L T)
    (ε : ℝ) (a : TransferSchedule L T)
    (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T) :
    ℝ :=
  plannedCost spec a +
    (N : ℝ)⁻¹ * ∑ n : Fin N,
      sSup ((fun ζ ↦ epigraphDeployCost spec a (b ζ) (x ζ) (y ζ)) ''
        sroUncertaintySet (ξ n) ε)

/-- Definitional unfolding lemma for `sroEpigraphObj`. -/
lemma sroEpigraphObj_def {N : ℕ} (spec : NetworkSpec L T) (ξ : Fin N → DemandMatrix L T)
    (ε : ℝ) (a : TransferSchedule L T)
    (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T) :
    sroEpigraphObj spec ξ ε a b x y =
      plannedCost spec a +
        (N : ℝ)⁻¹ * ∑ n : Fin N,
          sSup ((fun ζ ↦ epigraphDeployCost spec a (b ζ) (x ζ) (y ζ)) ''
            sroUncertaintySet (ξ n) ε) := rfl

/-- Non-anticipativity of `exactEpigraphY` whenever `b` is non-anticipative. -/
lemma exactEpigraphY_nonanticipative (spec : NetworkSpec L T)
    {b : DemandMatrix L T → TransferSchedule L T} (hb : IsNonanticipative b) :
    ∀ t : Fin T, ∀ ζ₁ ζ₂ : DemandMatrix L T, DemandPrefixEq t ζ₁ ζ₂ →
      exactEpigraphY spec (b ζ₁) ζ₁ t = exactEpigraphY spec (b ζ₂) ζ₂ t := by
  intro t ζ₁ ζ₂ hpref
  ext i
  simp only [exactEpigraphY, staffingImbalance_def]
  have hζt : ζ₁ t i = ζ₂ t i := congrFun (hpref t le_rfl) i
  have hOut : activeOut spec (b ζ₁) t i = activeOut spec (b ζ₂) t i := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le := activeWindow_le hk
    have hprefk : DemandPrefixEq k ζ₁ ζ₂ := fun s hs ↦ hpref s (hs.trans hk_le)
    rw [hb k ζ₁ ζ₂ hprefk]
  have hIn : activeIn spec (b ζ₁) t i = activeIn spec (b ζ₂) t i := by
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le := activeWindow_le hk
    have hprefk : DemandPrefixEq k ζ₁ ζ₂ := fun s hs ↦ hpref s (hs.trans hk_le)
    rw [hb k ζ₁ ζ₂ hprefk]
  rw [hζt, hOut, hIn]

/-- Non-anticipativity of `fun ζ ↦ exactEpigraphX a (b ζ)` whenever `b` is non-anticipative. -/
lemma exactEpigraphX_nonanticipative (a : TransferSchedule L T)
    {b : DemandMatrix L T → TransferSchedule L T} (hb : IsNonanticipative b) :
    ∀ t : Fin T, ∀ ζ₁ ζ₂ : DemandMatrix L T, DemandPrefixEq t ζ₁ ζ₂ →
      exactEpigraphX a (b ζ₁) t = exactEpigraphX a (b ζ₂) t := by
  intro t ζ₁ ζ₂ hpref
  ext i j
  simp only [exactEpigraphX, hb t ζ₁ ζ₂ hpref]

/-- **Proposition 1 — Forward inequality**: for any planned schedule
`a`, non-anticipative feasible `(b, x, y)` on `⋃ n, U_N^n`, and nonnegative cost coefficients
`hs` and `hec`, `sroPolicyObj spec ξ ε a b ≤ sroEpigraphObj spec ξ ε a b x y`. -/
theorem prop_reformulation_policy_le {N : ℕ} (spec : NetworkSpec L T)
    (hs : ∀ t i, 0 ≤ spec.shortageCost t i)
    (hec : ∀ t i j, 0 ≤ emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j)
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n, IsNonnegDemand (ξ n))
    {ε : ℝ} (hε : 0 ≤ ε)
    (a : TransferSchedule L T)
    (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T)
    (hfeas : IsEpigraphPolicyFeasible spec ξ ε a b x y)
    (hbdd : ∀ n : Fin N, BddAbove ((fun ζ ↦ epigraphDeployCost spec a (b ζ) (x ζ) (y ζ)) ''
      sroUncertaintySet (ξ n) ε)) :
    sroPolicyObj spec ξ ε a b ≤ sroEpigraphObj spec ξ ε a b x y := by
  rw [sroPolicyObj_def, sroEpigraphObj_def]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N)))
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [worstCaseSampleCost_def]
  have hne : ((fun ζ ↦ deployCost spec a (b ζ) ζ) '' sroUncertaintySet (ξ n) ε).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (self_mem_sroUncertaintySet (hξ n) hε)⟩
  refine csSup_le hne ?_
  rintro _ ⟨ζ, hζ, rfl⟩
  have hle : deployCost spec a (b ζ) ζ ≤ epigraphDeployCost spec a (b ζ) (x ζ) (y ζ) :=
    deployCost_le_epigraphDeployCost spec hs hec (hfeas.2.2.2 n ζ hζ)
  exact hle.trans (le_csSup (hbdd n) (Set.mem_image_of_mem _ hζ))

/-- **Proposition 1 — Exact lift**: for any feasible `(a, b)`, the
canonical non-anticipative epigraph lift `(exactEpigraphX a ∘ b, exactEpigraphY spec ∘ b)` is
epigraph-feasible and attains exact objective equality `sroEpigraphObj = sroPolicyObj`. -/
theorem prop_reformulation_exact_lift {N : ℕ} (spec : NetworkSpec L T)
    (ξ : Fin N → DemandMatrix L T) (ε : ℝ)
    (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T)
    (hb : IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b) :
    IsEpigraphPolicyFeasible spec ξ ε a b (fun ζ ↦ exactEpigraphX a (b ζ))
      (fun ζ ↦ exactEpigraphY spec (b ζ) ζ) ∧
    sroEpigraphObj spec ξ ε a b (fun ζ ↦ exactEpigraphX a (b ζ))
      (fun ζ ↦ exactEpigraphY spec (b ζ) ζ) = sroPolicyObj spec ξ ε a b := by
  refine ⟨⟨hb, exactEpigraphX_nonanticipative a hb.1, exactEpigraphY_nonanticipative spec hb.1,
    fun _ ζ _ ↦ exactEpigraph_isPointEpigraphFeasible spec a (b ζ) ζ⟩, ?_⟩
  rw [sroEpigraphObj_def, sroPolicyObj_def]
  congr 2
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [worstCaseSampleCost_def]
  congr 1
  ext v
  simp only [Set.mem_image]
  exact exists_congr fun ζ ↦ and_congr_right fun _ ↦ by
    rw [epigraphDeployCost_exact_eq_deployCost]

/-- **Proposition 1 — Optimal value equivalence between
`\label{eq:DRO}` and `\label{eq:reformulation}`**: when shortage costs `0 ≤ s_t^i` and
emergency-plus-cancellation unit costs `0 ≤ (θ_t + η - 1) p μ + η τ` are nonnegative, the infimal
objective value over feasible `(a, b)` of `\label{eq:DRO}` equals the infimal objective value over
feasible `(a, b, x, y)` of `\label{eq:reformulation}`. -/
theorem prop_reformulation_inf_eq {N : ℕ} (spec : NetworkSpec L T)
    (hs : ∀ t i, 0 ≤ spec.shortageCost t i)
    (hec : ∀ t i j, 0 ≤ emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j)
    (ξ : Fin N → DemandMatrix L T) (hξ : ∀ n, IsNonnegDemand (ξ n))
    {ε : ℝ} (hε : 0 ≤ ε) :
    sInf {v : ℝ | ∃ (a : TransferSchedule L T) (b : DemandMatrix L T → TransferSchedule L T),
      IsPlannedFeasible spec a ∧
      IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b ∧
      (∀ n : Fin N, BddAbove ((fun ζ ↦ deployCost spec a (b ζ) ζ) ''
        sroUncertaintySet (ξ n) ε)) ∧
      v = sroPolicyObj spec ξ ε a b} =
    sInf {v : ℝ | ∃ (a : TransferSchedule L T)
      (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T),
      IsPlannedFeasible spec a ∧
      IsEpigraphPolicyFeasible spec ξ ε a b x y ∧
      (∀ n : Fin N, BddAbove ((fun ζ ↦ epigraphDeployCost spec a (b ζ) (x ζ) (y ζ)) ''
        sroUncertaintySet (ξ n) ε)) ∧
      v = sroEpigraphObj spec ξ ε a b x y} := by
  let S₁ : Set ℝ := {v : ℝ | ∃ (a : TransferSchedule L T)
      (b : DemandMatrix L T → TransferSchedule L T),
      IsPlannedFeasible spec a ∧
      IsPolicyFeasible spec (⋃ n : Fin N, sroUncertaintySet (ξ n) ε) b ∧
      (∀ n : Fin N, BddAbove ((fun ζ ↦ deployCost spec a (b ζ) ζ) ''
        sroUncertaintySet (ξ n) ε)) ∧
      v = sroPolicyObj spec ξ ε a b}
  let S₂ : Set ℝ := {v : ℝ | ∃ (a : TransferSchedule L T)
      (b x : DemandMatrix L T → TransferSchedule L T) (y : DemandMatrix L T → DemandMatrix L T),
      IsPlannedFeasible spec a ∧
      IsEpigraphPolicyFeasible spec ξ ε a b x y ∧
      (∀ n : Fin N, BddAbove ((fun ζ ↦ epigraphDeployCost spec a (b ζ) (x ζ) (y ζ)) ''
        sroUncertaintySet (ξ n) ε)) ∧
      v = sroEpigraphObj spec ξ ε a b x y}
  have hsub : S₁ ⊆ S₂ := by
    rintro v ⟨a, b, ha, hb, hbdd, rfl⟩
    obtain ⟨hepi, heq⟩ := prop_reformulation_exact_lift spec ξ ε a b hb
    refine ⟨a, b, fun ζ ↦ exactEpigraphX a (b ζ), fun ζ ↦ exactEpigraphY spec (b ζ) ζ,
      ha, hepi, fun n ↦ ?_, heq.symm⟩
    have himg : ((fun ζ ↦ epigraphDeployCost spec a (b ζ) (exactEpigraphX a (b ζ))
        (exactEpigraphY spec (b ζ) ζ)) '' sroUncertaintySet (ξ n) ε) =
        ((fun ζ ↦ deployCost spec a (b ζ) ζ) '' sroUncertaintySet (ξ n) ε) := by
      ext v'
      simp only [Set.mem_image]
      exact exists_congr fun ζ ↦ and_congr_right fun _ ↦ by
        rw [epigraphDeployCost_exact_eq_deployCost]
    rw [himg]
    exact hbdd n
  have hS2_le : ∀ v₂ ∈ S₂, ∃ v₁ ∈ S₁, v₁ ≤ v₂ := by
    rintro v₂ ⟨a, b, x, y, ha, hepi, hbdd2, rfl⟩
    have hbdd1 : ∀ n : Fin N, BddAbove ((fun ζ ↦ deployCost spec a (b ζ) ζ) ''
        sroUncertaintySet (ξ n) ε) := by
      intro n
      obtain ⟨M, hM⟩ := hbdd2 n
      refine ⟨M, ?_⟩
      rintro _ ⟨ζ, hζ, rfl⟩
      exact (deployCost_le_epigraphDeployCost spec hs hec (hepi.2.2.2 n ζ hζ)).trans
        (hM (Set.mem_image_of_mem _ hζ))
    refine ⟨sroPolicyObj spec ξ ε a b, ⟨a, b, ha, hepi.1, hbdd1, rfl⟩, ?_⟩
    exact prop_reformulation_policy_le spec hs hec ξ hξ hε a b x y hepi hbdd2
  change sInf S₁ = sInf S₂
  by_cases hne1 : S₁.Nonempty
  · have hne2 : S₂.Nonempty := hne1.mono hsub
    by_cases hbdd1 : BddBelow S₁
    · have hbdd2 : BddBelow S₂ := by
        obtain ⟨m, hm⟩ := hbdd1
        refine ⟨m, fun v₂ hv₂ ↦ ?_⟩
        obtain ⟨v₁, hv₁, hv₁₂⟩ := hS2_le v₂ hv₂
        exact (hm hv₁).trans hv₁₂
      refine le_antisymm ?_ (csInf_le_csInf hbdd2 hne1 hsub)
      exact le_csInf hne2 fun v₂ hv₂ ↦ by
        obtain ⟨v₁, hv₁, hv₁₂⟩ := hS2_le v₂ hv₂
        exact (csInf_le hbdd1 hv₁).trans hv₁₂
    · have hbdd2 : ¬ BddBelow S₂ := fun h2 ↦ hbdd1 (h2.mono hsub)
      rw [Real.sInf_of_not_bddBelow hbdd1, Real.sInf_of_not_bddBelow hbdd2]
  · have hne2 : ¬ S₂.Nonempty := by
      rintro ⟨v₂, hv₂⟩
      obtain ⟨v₁, hv₁, _⟩ := hS2_le v₂ hv₂
      exact hne1 ⟨v₁, hv₁⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne1, Set.not_nonempty_iff_eq_empty.mp hne2]

end SampleRobustAndProp1

end Papers.arxiv_2509_07387
