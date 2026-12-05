module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon,
   Jérôme Malick, "Knapsack with compactness: a semidefinite approach", arXiv:2504.17543,
   https://arxiv.org/abs/2504.17543. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17543.SemidefiniteRelaxation
public import Papers.arxiv_2504_17543.ValidInequalities

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation Problem, Greedy Maximality Correction, and Cutting-Plane Procedure

Formalization under standard Lean axioms of the maximal insufficient subset cut separation
procedure from Section 3.2 of Villuendas, Besançon, and Malick,
"Knapsack with compactness: a semidefinite approach" (`arXiv:2504.17543`).

## Main declarations

- **Separation predicate and indicator bridge**: `SeparatesMISCSDP`, `subsetIndicator`,
  `supportSet`, `sum_compl_eq_sum_one_sub_indicator`, `sum_compl_supportSet_eq_of_isBinaryVec`,
  `exists_pos_eps_insufficient_iff_le`, and `exists_pos_eps_lt_of_pos`.
- **Separation problem and max-knapsack equivalence**: `sepProblemObj`, `IsSepProblemFeasible`,
  `IsSepProblemOptimal`, `sepProblemFeasibleSet`, `sepProblemOptVal`,
  `isSepProblemOptimal_iff_isMaxKnapsackOptimal`, and `exists_isSepProblemOptimal_of_feasible`.
- **Greedy maximality correction and Proposition 4**: `lightestRemaining`,
  `greedyMaximalStep`, `greedyCorrect`, `subset_greedyCorrect`, `greedyCorrect_insufficient`,
  `greedyCorrect_maximal`, `prop4_part_i`, `prop4_part_ii`, `prop4_part_iii`,
  `no_separating_misc_of_one_le_sepProblemOptVal`, and `proposition4`.
- **Linear separation relaxation and Algorithm 2**: `IsSepLPFeasible`, `IsSepLPOptimal`,
  `sepLPFeasibleSet`, `sepLPOptVal`, `isCompact_sepLPFeasibleSet`, `convex_sepLPFeasibleSet`,
  `sepLPOptVal_le_sepProblemOptVal`, `no_separating_misc_of_one_le_sepLPOptVal`, `IsModelOptimal`,
  `cutModel`, `SeparationOutcome`, `separationProcedure`, `separationProcedure_spec`,
  `separationProcedure_strengthenedSDP_spec`, `separationProcedure_strengthenedPenalizedSDP_spec`,
  `isMinKnapsackFeasible_not_separatesMISCSDP`, and concrete `Fin 3` witnesses.

## Source correspondence

Corresponds to Section 3.2 of
`Knapsack_with_compactness,_a_semidefinite_approach.tex`:

- Separation predicate, indicator reformulation, exact `ε > 0` equivalence, and separation
  problem: `SeparatesMISCSDP`, `sepProblemObj`,
  `IsSepProblemFeasible`, `IsSepProblemOptimal`, `exists_pos_eps_insufficient_iff_le`, and
  `isSepProblemOptimal_iff_isMaxKnapsackOptimal`.
- Greedy correction: `lightestRemaining`,
  `greedyMaximalStep`, and `greedyCorrect`.
- Separation correctness: `prop4_part_i`, `prop4_part_ii`,
  `prop4_part_iii`, `proposition4`, and `proposition4_of_posSemidef` (making explicit the
  knapsack feasibility condition $\sum_{i=1}^n w_i \ge q$ and diagonal nonnegativity
  $X_{ii} \ge 0$ from the paper's SDP models, and proving (iii) universally over all insufficient
  subsets $S$).
- Linear separation relaxation and one-round cutting-plane separation procedure:
  `IsSepLPFeasible`, `sepLPOptVal`,
  `no_separating_misc_of_one_le_sepLPOptVal`, `separationProcedure`, and
  `separationProcedure_spec`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2504_17543

open PaperLib

/-! ### Separation predicate, indicator equivalence, and exact `ε > 0` gap -/

section SeparationPredicate

variable {n : ℕ}

/-- Separation predicate for the semidefinite maximal insufficient subset cut `(MISC)_SDP`:
matrix `X` violates the cut `1 ≤ ∑ i ∈ Sᶜ, X i i` associated to `S`. -/
def SeparatesMISCSDP (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∑ i ∈ Sᶜ, X i i < 1

/-- Definitional equality for `SeparatesMISCSDP`. -/
lemma separatesMISCSDP_def (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    SeparatesMISCSDP S X = (∑ i ∈ Sᶜ, X i i < 1) := rfl

/-- Characterization of `SeparatesMISCSDP`. -/
@[simp, grind =]
lemma separatesMISCSDP_iff (S : Finset (Fin n)) (X : Matrix (Fin n) (Fin n) ℝ) :
    SeparatesMISCSDP S X ↔ ∑ i ∈ Sᶜ, X i i < 1 := Iff.rfl

/-- Indicator vector `i ↦ if i ∈ S then 1 else 0` of a subset `S : Finset (Fin n)`. -/
def subsetIndicator (S : Finset (Fin n)) : Fin n → ℝ :=
  fun i ↦ if i ∈ S then 1 else 0

/-- Definitional equality for `subsetIndicator`. -/
lemma subsetIndicator_def (S : Finset (Fin n)) :
    subsetIndicator S = fun i ↦ if i ∈ S then 1 else 0 := rfl

/-- Coordinate evaluation of `subsetIndicator`. -/
@[simp, grind =]
lemma subsetIndicator_apply (S : Finset (Fin n)) (i : Fin n) :
    subsetIndicator S i = if i ∈ S then 1 else 0 := rfl

/-- Every `subsetIndicator S` is a binary vector. -/
theorem isBinaryVec_subsetIndicator (S : Finset (Fin n)) :
    UnitCommitment.IsBinaryVec (subsetIndicator S) := by
  rw [UnitCommitment.isBinaryVec_iff]
  intro i
  rw [subsetIndicator_apply]
  split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Support set `{i | α i = 1}` associated to a vector `α : Fin n → ℝ`. -/
noncomputable def supportSet (α : Fin n → ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ α i = 1) (Classical.decPred _) Finset.univ

/-- Definitional equality for `supportSet`. -/
lemma supportSet_def (α : Fin n → ℝ) :
    supportSet α =
      @Finset.filter (Fin n) (fun i ↦ α i = 1) (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `supportSet`. -/
@[simp, grind =]
lemma mem_supportSet_iff (α : Fin n → ℝ) (i : Fin n) :
    i ∈ supportSet α ↔ α i = 1 := by
  simp [supportSet]

/-- On a binary vector, non-membership in `supportSet α` is equivalent to `α i = 0`. -/
lemma notMem_supportSet_iff_eq_zero_of_isBinaryVec {α : Fin n → ℝ}
    (hα : UnitCommitment.IsBinaryVec α) (i : Fin n) :
    i ∉ supportSet α ↔ α i = 0 := by
  rw [mem_supportSet_iff]
  rcases (UnitCommitment.isBinaryVec_iff α).mp hα i with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For a binary vector `α`, `subsetIndicator (supportSet α)` recovers `α`. -/
theorem subsetIndicator_supportSet_of_isBinaryVec {α : Fin n → ℝ}
    (hα : UnitCommitment.IsBinaryVec α) :
    subsetIndicator (supportSet α) = α := by
  ext i
  rw [subsetIndicator_apply]
  split_ifs with hi
  · exact ((mem_supportSet_iff α i).mp hi).symm
  · exact ((notMem_supportSet_iff_eq_zero_of_isBinaryVec hα i).mp hi).symm

/-- `supportSet (subsetIndicator S)` recovers `S`. -/
@[simp]
theorem supportSet_subsetIndicator (S : Finset (Fin n)) :
    supportSet (subsetIndicator S) = S := by
  ext i
  rw [mem_supportSet_iff, subsetIndicator_apply]
  split_ifs with hi <;> simp [hi]

/-- Dot product of `w` with `subsetIndicator S` equals `∑ i ∈ S, w i`. -/
theorem dotProduct_subsetIndicator (w : Fin n → ℝ) (S : Finset (Fin n)) :
    w ⬝ᵥ subsetIndicator S = ∑ i ∈ S, w i := by
  simp only [dotProduct, subsetIndicator_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_mem, Finset.univ_inter]

/-- On any binary vector `α`, `w ⬝ᵥ α = ∑ i ∈ supportSet α, w i`. -/
theorem dotProduct_eq_sum_supportSet_of_isBinaryVec (w : Fin n → ℝ) {α : Fin n → ℝ}
    (hα : UnitCommitment.IsBinaryVec α) :
    w ⬝ᵥ α = ∑ i ∈ supportSet α, w i := by
  conv_lhs => rw [← subsetIndicator_supportSet_of_isBinaryVec hα]
  exact dotProduct_subsetIndicator w (supportSet α)

/-- Indicator reformulation of the left-hand side of `(MISC)_SDP`:
`∑ i ∈ Sᶜ, X i i = ∑ i : Fin n, (1 - subsetIndicator S i) * X i i`. -/
theorem sum_compl_eq_sum_one_sub_indicator (S : Finset (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i ∈ Sᶜ, X i i = ∑ i : Fin n, (1 - subsetIndicator S i) * X i i := by
  have hterm : ∀ i : Fin n,
      (1 - subsetIndicator S i) * X i i = if i ∈ Sᶜ then X i i else 0 := fun i ↦ by
    by_cases hi : i ∈ S <;> simp [subsetIndicator_apply, hi]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_mem, Finset.univ_inter]

/-- On any binary vector `α`, `∑ i ∈ (supportSet α)ᶜ, X i i = ∑ i, (1 - α i) * X i i`. -/
theorem sum_compl_supportSet_eq_of_isBinaryVec {α : Fin n → ℝ}
    (hα : UnitCommitment.IsBinaryVec α) (X : Matrix (Fin n) (Fin n) ℝ) :
    ∑ i ∈ (supportSet α)ᶜ, X i i = ∑ i : Fin n, (1 - α i) * X i i := by
  rw [sum_compl_eq_sum_one_sub_indicator, subsetIndicator_supportSet_of_isBinaryVec hα]

/-- Existence of a small enough gap `ε > 0` converting the strict insufficient-subset condition
`w ⬝ᵥ α < q` into the closed inequality `w ⬝ᵥ α ≤ q - ε` over all binary vectors `α`. -/
theorem exists_pos_eps_insufficient_iff_le (w : Fin n → ℝ) (q : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ α : Fin n → ℝ, UnitCommitment.IsBinaryVec α → (w ⬝ᵥ α < q ↔ w ⬝ᵥ α ≤ q - ε) := by
  classical
  let B : Set (Fin n → ℝ) := {α | UnitCommitment.IsBinaryVec α ∧ w ⬝ᵥ α < q}
  have hfin : B.Finite := UnitCommitment.finite_isBinaryVec.subset fun _ h ↦ h.1
  by_cases hne : hfin.toFinset.Nonempty
  · obtain ⟨α₀, hα₀, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun α ↦ w ⬝ᵥ α) hne
    have hlt : w ⬝ᵥ α₀ < q := (hfin.mem_toFinset.mp hα₀).2
    refine ⟨(q - w ⬝ᵥ α₀) / 2, by linarith, fun α hα ↦ ⟨fun hq ↦ ?_, fun hle ↦ by linarith⟩⟩
    have hmem : α ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hα, hq⟩
    have hleM := hmax α hmem
    linarith
  · refine ⟨1, zero_lt_one, fun α hα ↦ ⟨fun hq ↦ ?_, fun hle ↦ by linarith⟩⟩
    exfalso
    exact hne ⟨α, hfin.mem_toFinset.mpr ⟨hα, hq⟩⟩

/-- When `0 < q`, the exact separation gap `ε` can additionally be chosen with `0 < ε < q`,
ensuring `0 ≤ q - ε` so that `α = 0` is feasible for the separation problem. -/
theorem exists_pos_eps_lt_of_pos (w : Fin n → ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ ε : ℝ, 0 < ε ∧ ε < q ∧
      ∀ α : Fin n → ℝ, UnitCommitment.IsBinaryVec α → (w ⬝ᵥ α < q ↔ w ⬝ᵥ α ≤ q - ε) := by
  obtain ⟨ε₀, hε₀_pos, hε₀_iff⟩ := exists_pos_eps_insufficient_iff_le w q
  let ε := min ε₀ (q / 2)
  have hε_pos : 0 < ε := lt_min hε₀_pos (by linarith)
  have hε_lt : ε < q := (min_le_right ε₀ (q / 2)).trans_lt (by linarith)
  refine ⟨ε, hε_pos, hε_lt, fun α hα ↦ ?_⟩
  constructor
  · intro hlt
    have hle₀ := (hε₀_iff α hα).mp hlt
    have hmin : ε ≤ ε₀ := min_le_left ε₀ (q / 2)
    linarith
  · intro hle
    linarith

end SeparationPredicate

/-! ### Separation problem (Eq. (15)) and max-knapsack equivalence -/

section SeparationProblem

variable {n : ℕ}

/-- Objective function of the binary separation problem: `∑ i, (1 - α i) * X i i`. -/
def sepProblemObj (X : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (1 - α i) * X i i

/-- Definitional equality for `sepProblemObj`. -/
lemma sepProblemObj_def (X : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → ℝ) :
    sepProblemObj X α = ∑ i : Fin n, (1 - α i) * X i i := rfl

/-- Evaluation of `sepProblemObj`. -/
@[simp, grind =]
lemma sepProblemObj_apply (X : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → ℝ) :
    sepProblemObj X α = ∑ i : Fin n, (1 - α i) * X i i := rfl

/-- On indicator vectors `subsetIndicator S`, `sepProblemObj X` equals `∑ i ∈ Sᶜ, X i i`. -/
theorem sepProblemObj_subsetIndicator (X : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n)) :
    sepProblemObj X (subsetIndicator S) = ∑ i ∈ Sᶜ, X i i :=
  (sum_compl_eq_sum_one_sub_indicator S X).symm

/-- On binary vectors `α`, `sepProblemObj X α` equals `∑ i ∈ (supportSet α)ᶜ, X i i`. -/
theorem sepProblemObj_supportSet {α : Fin n → ℝ} (hα : UnitCommitment.IsBinaryVec α)
    (X : Matrix (Fin n) (Fin n) ℝ) :
    sepProblemObj X α = ∑ i ∈ (supportSet α)ᶜ, X i i :=
  (sum_compl_supportSet_eq_of_isBinaryVec hα X).symm

/-- Rewriting the separation minimization objective as diagonal trace minus a maximization
objective: `sepProblemObj X α = (∑ i, X i i) - Matrix.diag X ⬝ᵥ α`. -/
theorem sepProblemObj_eq_sum_diag_sub (X : Matrix (Fin n) (Fin n) ℝ) (α : Fin n → ℝ) :
    sepProblemObj X α = (∑ i : Fin n, X i i) - Matrix.diag X ⬝ᵥ α := by
  simp only [sepProblemObj_apply, dotProduct, Matrix.diag_apply, sub_mul, one_mul,
    Finset.sum_sub_distrib]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun i _ ↦ mul_comm (α i) (X i i))

/-- Feasibility predicate for the binary separation problem: `α ∈ {0, 1}^n` and
`w ⬝ᵥ α ≤ q - ε`. -/
def IsSepProblemFeasible (w : Fin n → ℝ) (q ε : ℝ) (α : Fin n → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec α ∧ w ⬝ᵥ α ≤ q - ε

/-- Definitional equality for `IsSepProblemFeasible`. -/
lemma isSepProblemFeasible_def (w : Fin n → ℝ) (q ε : ℝ) (α : Fin n → ℝ) :
    IsSepProblemFeasible w q ε α = (UnitCommitment.IsBinaryVec α ∧ w ⬝ᵥ α ≤ q - ε) := rfl

/-- Characterization of `IsSepProblemFeasible`. -/
@[simp, grind =]
lemma isSepProblemFeasible_iff (w : Fin n → ℝ) (q ε : ℝ) (α : Fin n → ℝ) :
    IsSepProblemFeasible w q ε α ↔ UnitCommitment.IsBinaryVec α ∧ w ⬝ᵥ α ≤ q - ε := Iff.rfl

/-- Feasibility of the binary separation problem coincides with classical max-knapsack
feasibility at capacity `q - ε`. -/
theorem isSepProblemFeasible_iff_isMaxKnapsackFeasible (w : Fin n → ℝ) (q ε : ℝ)
    (α : Fin n → ℝ) :
    IsSepProblemFeasible w q ε α ↔ IsMaxKnapsackFeasible w (q - ε) α := by
  rw [isSepProblemFeasible_iff, isMaxKnapsackFeasible_iff]

/-- Under an exact gap `ε`, `subsetIndicator S` is feasible for the separation problem if and
only if `S` is an insufficient subset (`∑ i ∈ S, w i < q`). -/
theorem isSepProblemFeasible_subsetIndicator_iff {w : Fin n → ℝ} {q ε : ℝ}
    (hε : ∀ β : Fin n → ℝ, UnitCommitment.IsBinaryVec β → (w ⬝ᵥ β < q ↔ w ⬝ᵥ β ≤ q - ε))
    (S : Finset (Fin n)) :
    IsSepProblemFeasible w q ε (subsetIndicator S) ↔ ∑ i ∈ S, w i < q := by
  rw [isSepProblemFeasible_iff, ← dotProduct_subsetIndicator w S,
    ← hε (subsetIndicator S) (isBinaryVec_subsetIndicator S)]
  exact and_iff_right (isBinaryVec_subsetIndicator S)

/-- Under an exact gap `ε`, every feasible binary vector `α` of the separation problem defines
an insufficient subset `supportSet α`. -/
theorem sum_supportSet_lt_of_isSepProblemFeasible {w : Fin n → ℝ} {q ε : ℝ}
    (hε : ∀ β : Fin n → ℝ, UnitCommitment.IsBinaryVec β → (w ⬝ᵥ β < q ↔ w ⬝ᵥ β ≤ q - ε))
    {α : Fin n → ℝ} (hα : IsSepProblemFeasible w q ε α) :
    ∑ i ∈ supportSet α, w i < q := by
  rw [← dotProduct_eq_sum_supportSet_of_isBinaryVec w hα.1]
  exact (hε α hα.1).mpr hα.2

/-- Optimality predicate for the binary separation problem. -/
def IsSepProblemOptimal (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (q ε : ℝ)
    (α : Fin n → ℝ) : Prop :=
  IsSepProblemFeasible w q ε α ∧
    ∀ β, IsSepProblemFeasible w q ε β → sepProblemObj X α ≤ sepProblemObj X β

/-- Definitional equality for `IsSepProblemOptimal`. -/
lemma isSepProblemOptimal_def (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (q ε : ℝ)
    (α : Fin n → ℝ) :
    IsSepProblemOptimal X w q ε α = (IsSepProblemFeasible w q ε α ∧
      ∀ β, IsSepProblemFeasible w q ε β → sepProblemObj X α ≤ sepProblemObj X β) := rfl

/-- Characterization of `IsSepProblemOptimal`. -/
@[simp, grind =]
lemma isSepProblemOptimal_iff (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (q ε : ℝ)
    (α : Fin n → ℝ) :
    IsSepProblemOptimal X w q ε α ↔ IsSepProblemFeasible w q ε α ∧
      ∀ β, IsSepProblemFeasible w q ε β → sepProblemObj X α ≤ sepProblemObj X β := Iff.rfl

/-- Exact equivalence between the binary separation problem and the classical maximization
knapsack problem with profits `Matrix.diag X`, weights `w`, and capacity `q - ε`. -/
theorem isSepProblemOptimal_iff_isMaxKnapsackOptimal (X : Matrix (Fin n) (Fin n) ℝ)
    (w : Fin n → ℝ) (q ε : ℝ) (α : Fin n → ℝ) :
    IsSepProblemOptimal X w q ε α ↔ IsMaxKnapsackOptimal (Matrix.diag X) w (q - ε) α := by
  rw [isSepProblemOptimal_iff, isMaxKnapsackOptimal_iff,
    isSepProblemFeasible_iff_isMaxKnapsackFeasible]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hopt u hu
    have hle := hopt u ((isSepProblemFeasible_iff_isMaxKnapsackFeasible w q ε u).mpr hu)
    rw [sepProblemObj_eq_sum_diag_sub, sepProblemObj_eq_sum_diag_sub] at hle
    linarith
  · intro hopt β hβ
    have hle := hopt β ((isSepProblemFeasible_iff_isMaxKnapsackFeasible w q ε β).mp hβ)
    rw [sepProblemObj_eq_sum_diag_sub, sepProblemObj_eq_sum_diag_sub]
    linarith

/-- Feasible set of the binary separation problem. -/
def sepProblemFeasibleSet (w : Fin n → ℝ) (q ε : ℝ) : Set (Fin n → ℝ) :=
  {α | IsSepProblemFeasible w q ε α}

/-- Membership characterization for `sepProblemFeasibleSet`. -/
@[simp, grind =]
lemma mem_sepProblemFeasibleSet_iff (w : Fin n → ℝ) (q ε : ℝ) (α : Fin n → ℝ) :
    α ∈ sepProblemFeasibleSet w q ε ↔ IsSepProblemFeasible w q ε α := Iff.rfl

/-- Optimal objective value of the binary separation problem via `sInf`. -/
noncomputable def sepProblemOptVal (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (q ε : ℝ) : ℝ :=
  sInf (sepProblemObj X '' sepProblemFeasibleSet w q ε)

/-- Definitional equality for `sepProblemOptVal`. -/
lemma sepProblemOptVal_def (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (q ε : ℝ) :
    sepProblemOptVal X w q ε = sInf (sepProblemObj X '' sepProblemFeasibleSet w q ε) := rfl

/-- Objective values on `sepProblemFeasibleSet` are bounded below. -/
theorem bddBelow_sepProblemFeasibleSet_image (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (q ε : ℝ) : BddBelow (sepProblemObj X '' sepProblemFeasibleSet w q ε) := by
  refine ⟨∑ i : Fin n, -|X i i|, ?_⟩
  rintro _ ⟨α, hα, rfl⟩
  rw [mem_sepProblemFeasibleSet_iff, isSepProblemFeasible_iff] at hα
  rw [sepProblemObj_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rcases (UnitCommitment.isBinaryVec_iff α).mp hα.1 i with h0 | h1
  · simp [h0, neg_abs_le]
  · simp [h1]

/-- An optimal solution of the binary separation problem achieves `sepProblemOptVal`. -/
theorem IsSepProblemOptimal.eq_sepProblemOptVal {X : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ}
    {q ε : ℝ} {α : Fin n → ℝ} (hα : IsSepProblemOptimal X w q ε α) :
    sepProblemObj X α = sepProblemOptVal X w q ε :=
  le_antisymm (le_csInf ⟨_, α, hα.1, rfl⟩ fun _ ⟨β, hβ, heq⟩ ↦ heq ▸ hα.2 β hβ)
    (csInf_le (bddBelow_sepProblemFeasibleSet_image X w q ε) ⟨α, hα.1, rfl⟩)

/-- Every nonempty binary separation problem attains an optimal binary solution. -/
theorem exists_isSepProblemOptimal_of_feasible (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (q ε : ℝ) (hne : ∃ α₀, IsSepProblemFeasible w q ε α₀) :
    ∃ α, IsSepProblemOptimal X w q ε α := by
  classical
  have hfin : {α : Fin n → ℝ | IsSepProblemFeasible w q ε α}.Finite :=
    UnitCommitment.finite_isBinaryVec.subset fun _ h ↦ h.1
  obtain ⟨α₀, hα₀⟩ := hne
  obtain ⟨αStar, hαStar, hmin⟩ :=
    Finset.exists_min_image hfin.toFinset (sepProblemObj X)
      (hfin.toFinset_nonempty.mpr ⟨α₀, hα₀⟩)
  exact ⟨αStar, hfin.mem_toFinset.mp hαStar, fun β hβ ↦ hmin β (hfin.mem_toFinset.mpr hβ)⟩

/-- Whenever `ε ≤ q` (for instance via `exists_pos_eps_lt_of_pos` when `0 < q`), `0` is feasible
and the binary separation problem attains an optimal binary solution. -/
theorem exists_isSepProblemOptimal_of_pos (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    {q ε : ℝ} (hε : ε ≤ q) :
    ∃ α, IsSepProblemOptimal X w q ε α :=
  exists_isSepProblemOptimal_of_feasible X w q ε
    ⟨0, UnitCommitment.isBinaryVec_zero, by simp only [dotProduct_zero]; linarith⟩

end SeparationProblem

/-! ### Algorithm 1: Greedy correction to maximal insufficient subset & Proposition 4 -/

section GreedyMaximality

variable {n : ℕ}

/-- Candidate indices in `Sᶜ` attaining the minimum weight `w j`. -/
noncomputable def lightestCandidates (w : Fin n → ℝ) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j ↦ j ∈ Sᶜ ∧ ∀ k ∈ Sᶜ, w j ≤ w k) (Classical.decPred _) Finset.univ

/-- Definitional equality for `lightestCandidates`. -/
lemma lightestCandidates_def (w : Fin n → ℝ) (S : Finset (Fin n)) :
    lightestCandidates w S =
      @Finset.filter (Fin n) (fun j ↦ j ∈ Sᶜ ∧ ∀ k ∈ Sᶜ, w j ≤ w k) (Classical.decPred _)
        Finset.univ := rfl

/-- Membership characterization for `lightestCandidates`. -/
@[simp, grind =]
lemma mem_lightestCandidates_iff (w : Fin n → ℝ) (S : Finset (Fin n)) (j : Fin n) :
    j ∈ lightestCandidates w S ↔ j ∈ Sᶜ ∧ ∀ k ∈ Sᶜ, w j ≤ w k := by
  simp [lightestCandidates]

/-- Whenever `Sᶜ` is nonempty, `lightestCandidates w S` is nonempty. -/
lemma lightestCandidates_nonempty (w : Fin n → ℝ) (S : Finset (Fin n))
    (h : Sᶜ.Nonempty) : (lightestCandidates w S).Nonempty := by
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image Sᶜ w h
  exact ⟨j₀, (mem_lightestCandidates_iff w S j₀).mpr ⟨hj₀, hmin⟩⟩

/-- Canonical lightest remaining item in `Sᶜ`: the minimum index (in `Fin n`) among elements of
`Sᶜ` attaining the minimum weight `w j`. -/
noncomputable def lightestRemaining (w : Fin n → ℝ) (S : Finset (Fin n))
    (h : Sᶜ.Nonempty) : Fin n :=
  (lightestCandidates w S).min' (lightestCandidates_nonempty w S h)

/-- Definitional equality for `lightestRemaining`. -/
lemma lightestRemaining_def (w : Fin n → ℝ) (S : Finset (Fin n)) (h : Sᶜ.Nonempty) :
    lightestRemaining w S h =
      (lightestCandidates w S).min' (lightestCandidates_nonempty w S h) := rfl

private lemma lightestRemaining_spec (w : Fin n → ℝ) (S : Finset (Fin n)) (h : Sᶜ.Nonempty) :
    lightestRemaining w S h ∈ Sᶜ ∧ ∀ k ∈ Sᶜ, w (lightestRemaining w S h) ≤ w k := by
  have hmem := Finset.min'_mem (lightestCandidates w S) (lightestCandidates_nonempty w S h)
  change lightestRemaining w S h ∈ lightestCandidates w S at hmem
  exact (mem_lightestCandidates_iff w S (lightestRemaining w S h)).mp hmem

/-- `lightestRemaining w S h` belongs to `Sᶜ`. -/
theorem lightestRemaining_mem_compl (w : Fin n → ℝ) (S : Finset (Fin n)) (h : Sᶜ.Nonempty) :
    lightestRemaining w S h ∈ Sᶜ :=
  (lightestRemaining_spec w S h).1

/-- `lightestRemaining w S h` does not belong to `S`. -/
theorem lightestRemaining_notMem (w : Fin n → ℝ) (S : Finset (Fin n)) (h : Sᶜ.Nonempty) :
    lightestRemaining w S h ∉ S :=
  Finset.mem_compl.mp (lightestRemaining_mem_compl w S h)

/-- `lightestRemaining w S h` has minimum weight among all remaining items in `Sᶜ`. -/
theorem lightestRemaining_le (w : Fin n → ℝ) (S : Finset (Fin n)) (h : Sᶜ.Nonempty)
    {j : Fin n} (hj : j ∈ Sᶜ) :
    w (lightestRemaining w S h) ≤ w j :=
  (lightestRemaining_spec w S h).2 j hj

/-- One greedy insertion step adding the canonical lightest remaining item from `Sᶜ` to `S`. -/
noncomputable def greedyMaximalStep (w : Fin n → ℝ) (S : Finset (Fin n))
    (h : Sᶜ.Nonempty) : Finset (Fin n) :=
  insert (lightestRemaining w S h) S

/-- Definitional equality for `greedyMaximalStep`. -/
lemma greedyMaximalStep_def (w : Fin n → ℝ) (S : Finset (Fin n)) (h : Sᶜ.Nonempty) :
    greedyMaximalStep w S h = insert (lightestRemaining w S h) S := rfl

/-- Weight sum after one greedy insertion step increases by `w (lightestRemaining w S h)`. -/
theorem sum_greedyMaximalStep (w : Fin n → ℝ) (S : Finset (Fin n)) (h : Sᶜ.Nonempty) :
    ∑ i ∈ greedyMaximalStep w S h, w i =
      w (lightestRemaining w S h) + ∑ i ∈ S, w i := by
  rw [greedyMaximalStep_def, Finset.sum_insert (lightestRemaining_notMem w S h)]

/-- Greedy maximality correction: starting from an insufficient subset `S`, repeatedly inserts
the lightest remaining item while the weight sum stays strictly below `q`, stopping immediately
before the insertion that reaches or exceeds `q`. -/
noncomputable def greedyCorrect (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) : Finset (Fin n) :=
  if h : ∑ i ∈ S, w i < q ∧ Sᶜ.Nonempty then
    let S' := greedyMaximalStep w S h.2
    if ∑ i ∈ S', w i < q then
      greedyCorrect w q S'
    else
      S
  else
    S
termination_by Sᶜ.card
decreasing_by
  have hj_not : lightestRemaining w S h.2 ∉ S := lightestRemaining_notMem w S h.2
  have hS'_sub : S ⊆ S' := by
    dsimp only [S']
    rw [greedyMaximalStep_def]
    exact Finset.subset_insert _ _
  have hsub : S'ᶜ ⊂ Sᶜ := by
    rw [Finset.ssubset_iff_of_subset (Finset.compl_subset_compl.mpr hS'_sub)]
    exact ⟨lightestRemaining w S h.2, Finset.mem_compl.mpr hj_not,
      by simp [S', greedyMaximalStep_def]⟩
  exact Finset.card_lt_card hsub

/-- Every element of `S` remains in `greedyCorrect w q S`. -/
theorem subset_greedyCorrect (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n)) :
    S ⊆ greedyCorrect w q S := by
  fun_induction greedyCorrect w q S with
  | case1 S h S' h' ih =>
    exact (Finset.subset_insert (lightestRemaining w S h.2) S).trans ih
  | case2 S h S' h' =>
    exact Finset.Subset.rfl
  | case3 S h =>
    exact Finset.Subset.rfl

/-- If the input `S` is insufficient (`∑ i ∈ S, w i < q`), then `greedyCorrect w q S` remains
insufficient. -/
theorem greedyCorrect_insufficient (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n))
    (hS : ∑ i ∈ S, w i < q) : ∑ i ∈ greedyCorrect w q S, w i < q := by
  fun_induction greedyCorrect w q S with
  | case1 S h S' h' ih =>
    exact ih h'
  | case2 S h S' h' =>
    exact hS
  | case3 S h =>
    exact hS

/-- If `S` is insufficient (`∑ i ∈ S, w i < q`) and total item weight satisfies `q ≤ ∑ i, w i`,
then `greedyCorrect w q S` is maximal insufficient: adding any `j ∉ greedyCorrect w q S` reaches
at least `q`. -/
theorem greedyCorrect_maximal (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n))
    (hS : ∑ i ∈ S, w i < q) (htot : q ≤ ∑ i : Fin n, w i) :
    ∀ j : Fin n, j ∉ greedyCorrect w q S → q ≤ w j + ∑ i ∈ greedyCorrect w q S, w i := by
  fun_induction greedyCorrect w q S with
  | case1 S h S' h' ih =>
    exact ih h'
  | case2 S h S' h' =>
    intro j hj
    push Not at h'
    rw [sum_greedyMaximalStep] at h'
    have hle := lightestRemaining_le w S h.2 (Finset.mem_compl.mpr hj)
    linarith
  | case3 S h =>
    exfalso
    have hne : Sᶜ.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hempty
      rw [hempty] at hS
      linarith
    exact h ⟨hS, hne⟩

/-- Since `S ⊆ greedyCorrect w q S` and diagonal entries `X i i` are nonnegative, the cut sum
over `(greedyCorrect w q S)ᶜ` is at most the cut sum over `Sᶜ`. -/
theorem sum_compl_greedyCorrect_le (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : ∀ i, 0 ≤ X i i) :
    ∑ i ∈ (greedyCorrect w q S)ᶜ, X i i ≤ ∑ i ∈ Sᶜ, X i i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.compl_subset_compl.mpr (subset_greedyCorrect w q S))
    fun i _ _ ↦ hX i

/-- If `(MISC)_SDP` associated to `S` already separates `X` and `∀ i, 0 ≤ X i i`, then `(MISC)_SDP`
associated to `greedyCorrect w q S` also separates `X`. -/
theorem separatesMISCSDP_greedyCorrect_of_separates (w : Fin n → ℝ) (q : ℝ) (S : Finset (Fin n))
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : ∀ i, 0 ≤ X i i) (hsep : SeparatesMISCSDP S X) :
    SeparatesMISCSDP (greedyCorrect w q S) X := by
  rw [separatesMISCSDP_iff] at hsep ⊢
  exact (sum_compl_greedyCorrect_le w q S hX).trans_lt hsep

/-- Starting from an optimal solution `α` of the binary separation problem under an exact gap `ε`
and knapsack feasibility `q ≤ ∑ i, w i`, `S̄ := greedyCorrect w q (supportSet α)` is a maximal
insufficient subset. -/
theorem prop4_part_i {X : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} {q ε : ℝ} {α : Fin n → ℝ}
    (hε : ∀ β : Fin n → ℝ, UnitCommitment.IsBinaryVec β → (w ⬝ᵥ β < q ↔ w ⬝ᵥ β ≤ q - ε))
    (htot : q ≤ ∑ i : Fin n, w i) (hα : IsSepProblemOptimal X w q ε α) :
    ∑ i ∈ greedyCorrect w q (supportSet α), w i < q ∧
      ∀ j : Fin n, j ∉ greedyCorrect w q (supportSet α) →
        q ≤ w j + ∑ i ∈ greedyCorrect w q (supportSet α), w i :=
  let hS := sum_supportSet_lt_of_isSepProblemFeasible hε hα.1
  ⟨greedyCorrect_insufficient w q (supportSet α) hS,
    greedyCorrect_maximal w q (supportSet α) hS htot⟩

/-- If `sepProblemOptVal X w q ε < 1` and `∀ i, 0 ≤ X i i`, then the `(MISC)_SDP` inequality
associated to `S̄ := greedyCorrect w q (supportSet α)` separates `X`. -/
theorem prop4_part_ii {X : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} {q ε : ℝ} {α : Fin n → ℝ}
    (hX : ∀ i, 0 ≤ X i i) (hα : IsSepProblemOptimal X w q ε α)
    (hlt : sepProblemOptVal X w q ε < 1) :
    SeparatesMISCSDP (greedyCorrect w q (supportSet α)) X := by
  have hobj : sepProblemObj X α < 1 := by rwa [hα.eq_sepProblemOptVal]
  have hsep : SeparatesMISCSDP (supportSet α) X := by
    rw [separatesMISCSDP_iff, sum_compl_supportSet_eq_of_isBinaryVec hα.1.1]
    exact hobj
  exact separatesMISCSDP_greedyCorrect_of_separates w q (supportSet α) hX hsep

/-- Standalone non-separation certificate: if `1 ≤ sepProblemOptVal X w q ε` under an exact gap
`ε`, then no insufficient subset `S` (and hence no maximal insufficient subset) has a `(MISC)_SDP`
cut separating `X`. -/
theorem no_separating_misc_of_one_le_sepProblemOptVal {X : Matrix (Fin n) (Fin n) ℝ}
    {w : Fin n → ℝ} {q ε : ℝ}
    (hε : ∀ β : Fin n → ℝ, UnitCommitment.IsBinaryVec β → (w ⬝ᵥ β < q ↔ w ⬝ᵥ β ≤ q - ε))
    (hge : 1 ≤ sepProblemOptVal X w q ε) :
    ∀ S : Finset (Fin n), ∑ i ∈ S, w i < q → ¬ SeparatesMISCSDP S X := by
  intro S hS hsep
  have hfeas : IsSepProblemFeasible w q ε (subsetIndicator S) :=
    (isSepProblemFeasible_subsetIndicator_iff hε S).mpr hS
  have hle : sepProblemOptVal X w q ε ≤ sepProblemObj X (subsetIndicator S) :=
    csInf_le (bddBelow_sepProblemFeasibleSet_image X w q ε) ⟨subsetIndicator S, hfeas, rfl⟩
  rw [sepProblemObj_subsetIndicator] at hle
  rw [separatesMISCSDP_iff] at hsep
  linarith

/-- Given an optimal solution `α` of the binary separation problem with
`1 ≤ sepProblemOptVal X w q ε`, no insufficient subset `S` (in particular, no maximal insufficient
subset `S`, nor `greedyCorrect w q (supportSet α)`) yields a `(MISC)_SDP` cut separating `X`. -/
theorem prop4_part_iii {X : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} {q ε : ℝ} {α : Fin n → ℝ}
    (hε : ∀ β : Fin n → ℝ, UnitCommitment.IsBinaryVec β → (w ⬝ᵥ β < q ↔ w ⬝ᵥ β ≤ q - ε))
    (hα : IsSepProblemOptimal X w q ε α) (hge : 1 ≤ sepProblemOptVal X w q ε) :
    (∀ S : Finset (Fin n), ∑ i ∈ S, w i < q → ¬ SeparatesMISCSDP S X) ∧
      ¬ SeparatesMISCSDP (greedyCorrect w q (supportSet α)) X := by
  have hno := no_separating_misc_of_one_le_sepProblemOptVal hε hge
  exact ⟨hno, hno _ (greedyCorrect_insufficient w q (supportSet α)
    (sum_supportSet_lt_of_isSepProblemFeasible hε hα.1))⟩

/-- Combined separation correctness theorem: for an optimal solution `α` of the binary separation
problem under an exact gap `ε`, knapsack feasibility `q ≤ ∑ i, w i`, and nonnegative diagonal
`0 ≤ X i i`:
(i) `S̄ := greedyCorrect w q (supportSet α)` is a maximal insufficient subset;
(ii) if `sepProblemOptVal X w q ε < 1`, then `(MISC)_SDP` for `S̄` separates `X`;
(iii) if `1 ≤ sepProblemOptVal X w q ε`, then no insufficient (hence no maximal insufficient)
subset yields a `(MISC)_SDP` cut separating `X`. -/
theorem proposition4 {X : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} {q ε : ℝ} {α : Fin n → ℝ}
    (hε : ∀ β : Fin n → ℝ, UnitCommitment.IsBinaryVec β → (w ⬝ᵥ β < q ↔ w ⬝ᵥ β ≤ q - ε))
    (htot : q ≤ ∑ i : Fin n, w i) (hX : ∀ i, 0 ≤ X i i)
    (hα : IsSepProblemOptimal X w q ε α) :
    (∑ i ∈ greedyCorrect w q (supportSet α), w i < q ∧
      ∀ j : Fin n, j ∉ greedyCorrect w q (supportSet α) →
        q ≤ w j + ∑ i ∈ greedyCorrect w q (supportSet α), w i) ∧
    (sepProblemOptVal X w q ε < 1 → SeparatesMISCSDP (greedyCorrect w q (supportSet α)) X) ∧
    (1 ≤ sepProblemOptVal X w q ε →
      ∀ S : Finset (Fin n), ∑ i ∈ S, w i < q → ¬ SeparatesMISCSDP S X) :=
  ⟨prop4_part_i hε htot hα, fun hlt ↦ prop4_part_ii hX hα hlt,
    fun hge ↦ (prop4_part_iii hε hα hge).1⟩

/-- Specialization of `proposition4` when `X.PosSemidef` (giving `0 ≤ X i i` automatically). -/
theorem proposition4_of_posSemidef {X : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ} {q ε : ℝ}
    {α : Fin n → ℝ} (hε : ∀ β : Fin n → ℝ, UnitCommitment.IsBinaryVec β →
      (w ⬝ᵥ β < q ↔ w ⬝ᵥ β ≤ q - ε))
    (htot : q ≤ ∑ i : Fin n, w i) (hpsd : X.PosSemidef)
    (hα : IsSepProblemOptimal X w q ε α) :
    (∑ i ∈ greedyCorrect w q (supportSet α), w i < q ∧
      ∀ j : Fin n, j ∉ greedyCorrect w q (supportSet α) →
        q ≤ w j + ∑ i ∈ greedyCorrect w q (supportSet α), w i) ∧
    (sepProblemOptVal X w q ε < 1 → SeparatesMISCSDP (greedyCorrect w q (supportSet α)) X) ∧
    (1 ≤ sepProblemOptVal X w q ε →
      ∀ S : Finset (Fin n), ∑ i ∈ S, w i < q → ¬ SeparatesMISCSDP S X) :=
  proposition4 hε htot (fun _ ↦ hpsd.diag_nonneg) hα

end GreedyMaximality

/-! ### Linear separation relaxation and one-round separation procedure -/

section LinearSeparationAndAlgorithm2

variable {n : ℕ}

/-- Feasibility predicate for the linear programming relaxation of the separation problem:
`α ∈ [0, 1]^n` and `w ⬝ᵥ α ≤ q - ε`. -/
def IsSepLPFeasible (w : Fin n → ℝ) (q ε : ℝ) (α : Fin n → ℝ) : Prop :=
  UnitCommitment.IsUnitBoxVec α ∧ w ⬝ᵥ α ≤ q - ε

/-- Definitional equality for `IsSepLPFeasible`. -/
lemma isSepLPFeasible_def (w : Fin n → ℝ) (q ε : ℝ) (α : Fin n → ℝ) :
    IsSepLPFeasible w q ε α = (UnitCommitment.IsUnitBoxVec α ∧ w ⬝ᵥ α ≤ q - ε) := rfl

/-- Characterization of `IsSepLPFeasible`. -/
@[simp, grind =]
lemma isSepLPFeasible_iff (w : Fin n → ℝ) (q ε : ℝ) (α : Fin n → ℝ) :
    IsSepLPFeasible w q ε α ↔ UnitCommitment.IsUnitBoxVec α ∧ w ⬝ᵥ α ≤ q - ε := Iff.rfl

/-- Every binary feasible vector of the separation problem is feasible for its LP relaxation. -/
theorem IsSepProblemFeasible.isSepLPFeasible {w : Fin n → ℝ} {q ε : ℝ} {α : Fin n → ℝ}
    (hα : IsSepProblemFeasible w q ε α) : IsSepLPFeasible w q ε α :=
  ⟨hα.1.isUnitBoxVec, hα.2⟩

/-- Optimality predicate for the LP relaxation of the separation problem. -/
def IsSepLPOptimal (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (q ε : ℝ)
    (α : Fin n → ℝ) : Prop :=
  IsSepLPFeasible w q ε α ∧
    ∀ β, IsSepLPFeasible w q ε β → sepProblemObj X α ≤ sepProblemObj X β

/-- Definitional equality for `IsSepLPOptimal`. -/
lemma isSepLPOptimal_def (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (q ε : ℝ)
    (α : Fin n → ℝ) :
    IsSepLPOptimal X w q ε α = (IsSepLPFeasible w q ε α ∧
      ∀ β, IsSepLPFeasible w q ε β → sepProblemObj X α ≤ sepProblemObj X β) := rfl

/-- Characterization of `IsSepLPOptimal`. -/
@[simp, grind =]
lemma isSepLPOptimal_iff (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (q ε : ℝ)
    (α : Fin n → ℝ) :
    IsSepLPOptimal X w q ε α ↔ IsSepLPFeasible w q ε α ∧
      ∀ β, IsSepLPFeasible w q ε β → sepProblemObj X α ≤ sepProblemObj X β := Iff.rfl

/-- Feasible set of the LP relaxation of the separation problem. -/
def sepLPFeasibleSet (w : Fin n → ℝ) (q ε : ℝ) : Set (Fin n → ℝ) :=
  {α | IsSepLPFeasible w q ε α}

/-- Membership characterization for `sepLPFeasibleSet`. -/
@[simp, grind =]
lemma mem_sepLPFeasibleSet_iff (w : Fin n → ℝ) (q ε : ℝ) (α : Fin n → ℝ) :
    α ∈ sepLPFeasibleSet w q ε ↔ IsSepLPFeasible w q ε α := Iff.rfl

/-- Optimal objective value of the LP relaxation of the separation problem via `sInf`. -/
noncomputable def sepLPOptVal (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (q ε : ℝ) : ℝ :=
  sInf (sepProblemObj X '' sepLPFeasibleSet w q ε)

/-- Definitional equality for `sepLPOptVal`. -/
lemma sepLPOptVal_def (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) (q ε : ℝ) :
    sepLPOptVal X w q ε = sInf (sepProblemObj X '' sepLPFeasibleSet w q ε) := rfl

private lemma continuous_sepProblemObj (X : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (sepProblemObj X) := by
  have heq : sepProblemObj X = fun α ↦ ∑ i : Fin n, (1 - α i) * X i i :=
    funext (sepProblemObj_def X)
  rw [heq]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    ((continuous_const.sub (continuous_apply i)).mul continuous_const)

private lemma continuous_dotProduct_left (w : Fin n → ℝ) :
    Continuous (fun α : Fin n → ℝ ↦ w ⬝ᵥ α) := by
  simp only [dotProduct]
  fun_prop

/-- The feasible set `sepLPFeasibleSet w q ε` is compact in `Fin n → ℝ`. -/
theorem isCompact_sepLPFeasibleSet (w : Fin n → ℝ) (q ε : ℝ) :
    IsCompact (sepLPFeasibleSet w q ε) := by
  have hbox : IsCompact {α : Fin n → ℝ | UnitCommitment.IsUnitBoxVec α} := by
    have hEq : {α : Fin n → ℝ | UnitCommitment.IsUnitBoxVec α} =
        Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 := by
      ext α
      simp only [Set.mem_ofPred_eq, UnitCommitment.isUnitBoxVec_iff, Set.mem_pi, Set.mem_univ,
        Set.mem_Icc, forall_true_left]
    rw [hEq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hknap : IsClosed {α : Fin n → ℝ | w ⬝ᵥ α ≤ q - ε} :=
    isClosed_Iic.preimage (continuous_dotProduct_left w)
  have hset : sepLPFeasibleSet w q ε =
      {α : Fin n → ℝ | UnitCommitment.IsUnitBoxVec α} ∩ {α : Fin n → ℝ | w ⬝ᵥ α ≤ q - ε} := by
    ext α
    simp [sepLPFeasibleSet, IsSepLPFeasible]
  rw [hset]
  exact hbox.inter_right hknap

/-- The feasible set `sepLPFeasibleSet w q ε` is convex. -/
theorem convex_sepLPFeasibleSet (w : Fin n → ℝ) (q ε : ℝ) :
    Convex ℝ (sepLPFeasibleSet w q ε) := by
  intro α hα β hβ a b ha hb hab
  refine ⟨UnitCommitment.convex_isUnitBoxVec hα.1 hβ.1 ha hb hab, ?_⟩
  have hdot : w ⬝ᵥ (a • α + b • β) = a * (w ⬝ᵥ α) + b * (w ⬝ᵥ β) := by
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_ <;>
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
  calc
    w ⬝ᵥ (a • α + b • β) = a * (w ⬝ᵥ α) + b * (w ⬝ᵥ β) := hdot
    _ ≤ a * (q - ε) + b * (q - ε) :=
        add_le_add (mul_le_mul_of_nonneg_left hα.2 ha) (mul_le_mul_of_nonneg_left hβ.2 hb)
    _ = (a + b) * (q - ε) := by ring
    _ = q - ε := by rw [hab, one_mul]

/-- Objective values on `sepLPFeasibleSet` are bounded below. -/
theorem bddBelow_sepLPFeasibleSet_image (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (q ε : ℝ) : BddBelow (sepProblemObj X '' sepLPFeasibleSet w q ε) :=
  ((isCompact_sepLPFeasibleSet w q ε).image (continuous_sepProblemObj X)).bddBelow

/-- Every nonempty separation LP relaxation attains an optimal solution. -/
theorem exists_isSepLPOptimal_of_feasible (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (q ε : ℝ) (hne : ∃ α₀, IsSepLPFeasible w q ε α₀) :
    ∃ α, IsSepLPOptimal X w q ε α := by
  obtain ⟨αStar, hαStar, hmin⟩ := (isCompact_sepLPFeasibleSet w q ε).exists_isMinOn hne
    (continuous_sepProblemObj X).continuousOn
  exact ⟨αStar, hαStar, fun β hβ ↦ hmin hβ⟩

/-- Whenever `ε ≤ q`, `0` is LP-feasible and the separation LP relaxation attains an optimum. -/
theorem exists_isSepLPOptimal_of_pos (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    {q ε : ℝ} (hε : ε ≤ q) :
    ∃ α, IsSepLPOptimal X w q ε α :=
  exists_isSepLPOptimal_of_feasible X w q ε
    ⟨0, UnitCommitment.isBinaryVec_zero.isUnitBoxVec, by simp only [dotProduct_zero]; linarith⟩

/-- An optimal solution of the separation LP relaxation achieves `sepLPOptVal`. -/
theorem IsSepLPOptimal.eq_sepLPOptVal {X : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ}
    {q ε : ℝ} {α : Fin n → ℝ} (hα : IsSepLPOptimal X w q ε α) :
    sepProblemObj X α = sepLPOptVal X w q ε :=
  le_antisymm (le_csInf ⟨_, α, hα.1, rfl⟩ fun _ ⟨β, hβ, heq⟩ ↦ heq ▸ hα.2 β hβ)
    (csInf_le (bddBelow_sepLPFeasibleSet_image X w q ε) ⟨α, hα.1, rfl⟩)

/-- Every binary feasible vector of the separation problem belongs to `sepLPFeasibleSet`. -/
theorem sepProblemFeasibleSet_subset_sepLPFeasibleSet (w : Fin n → ℝ) (q ε : ℝ) :
    sepProblemFeasibleSet w q ε ⊆ sepLPFeasibleSet w q ε :=
  fun _ h ↦ h.isSepLPFeasible

/-- Under feasibility of the binary separation problem, the LP relaxation value is a lower bound
on the binary separation optimal value: `sepLPOptVal ≤ sepProblemOptVal`. -/
theorem sepLPOptVal_le_sepProblemOptVal (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    (q ε : ℝ) (hne : ∃ α₀, IsSepProblemFeasible w q ε α₀) :
    sepLPOptVal X w q ε ≤ sepProblemOptVal X w q ε := by
  obtain ⟨α₀, hα₀⟩ := hne
  exact csInf_le_csInf (bddBelow_sepLPFeasibleSet_image X w q ε)
    ⟨sepProblemObj X α₀, α₀, hα₀, rfl⟩
    (Set.image_mono (sepProblemFeasibleSet_subset_sepLPFeasibleSet w q ε))

/-- Early-exit integer bound: under feasibility of the binary separation problem,
`1 ≤ sepLPOptVal X w q ε` implies `1 ≤ sepProblemOptVal X w q ε`. -/
theorem one_le_sepProblemOptVal_of_one_le_sepLPOptVal {X : Matrix (Fin n) (Fin n) ℝ}
    {w : Fin n → ℝ} {q ε : ℝ} (hne : ∃ α₀, IsSepProblemFeasible w q ε α₀)
    (hge : 1 ≤ sepLPOptVal X w q ε) :
    1 ≤ sepProblemOptVal X w q ε :=
  hge.trans (sepLPOptVal_le_sepProblemOptVal X w q ε hne)

/-- LP early-exit soundness certificate: if `1 ≤ sepLPOptVal X w q ε` under an exact gap `ε`,
then no insufficient subset `S` (in particular, no maximal insufficient subset) yields a
`(MISC)_SDP` cut separating `X`. -/
theorem no_separating_misc_of_one_le_sepLPOptVal {X : Matrix (Fin n) (Fin n) ℝ}
    {w : Fin n → ℝ} {q ε : ℝ}
    (hε : ∀ β : Fin n → ℝ, UnitCommitment.IsBinaryVec β → (w ⬝ᵥ β < q ↔ w ⬝ᵥ β ≤ q - ε))
    (hge : 1 ≤ sepLPOptVal X w q ε) :
    ∀ S : Finset (Fin n), ∑ i ∈ S, w i < q → ¬ SeparatesMISCSDP S X := by
  intro S hS hsep
  have hfeas : IsSepProblemFeasible w q ε (subsetIndicator S) :=
    (isSepProblemFeasible_subsetIndicator_iff hε S).mpr hS
  have hle : sepLPOptVal X w q ε ≤ sepProblemObj X (subsetIndicator S) :=
    csInf_le (bddBelow_sepLPFeasibleSet_image X w q ε)
      ⟨subsetIndicator S, hfeas.isSepLPFeasible, rfl⟩
  rw [sepProblemObj_subsetIndicator] at hle
  rw [separatesMISCSDP_iff] at hsep
  linarith

/-- Optimality predicate for a general matrix optimization model `(M, obj)`. -/
def IsModelOptimal (M : Set (Matrix (Fin n) (Fin n) ℝ))
    (obj : Matrix (Fin n) (Fin n) ℝ → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X ∈ M ∧ ∀ Y ∈ M, obj X ≤ obj Y

/-- Definitional equality for `IsModelOptimal`. -/
lemma isModelOptimal_def (M : Set (Matrix (Fin n) (Fin n) ℝ))
    (obj : Matrix (Fin n) (Fin n) ℝ → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsModelOptimal M obj X = (X ∈ M ∧ ∀ Y ∈ M, obj X ≤ obj Y) := rfl

/-- Characterization of `IsModelOptimal`. -/
@[simp, grind =]
lemma isModelOptimal_iff (M : Set (Matrix (Fin n) (Fin n) ℝ))
    (obj : Matrix (Fin n) (Fin n) ℝ → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    IsModelOptimal M obj X ↔ X ∈ M ∧ ∀ Y ∈ M, obj X ≤ obj Y := Iff.rfl

/-- Tightened SDP feasible set obtained by adjoining the cut `¬ SeparatesMISCSDP S X` (that is,
`1 ≤ ∑ i ∈ Sᶜ, X i i`) to `M`. -/
def cutModel (M : Set (Matrix (Fin n) (Fin n) ℝ)) (S : Finset (Fin n)) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  M ∩ {X | ¬ SeparatesMISCSDP S X}

/-- Definitional equality for `cutModel`. -/
lemma cutModel_def (M : Set (Matrix (Fin n) (Fin n) ℝ)) (S : Finset (Fin n)) :
    cutModel M S = M ∩ {X | ¬ SeparatesMISCSDP S X} := rfl

/-- Membership characterization for `cutModel`. -/
@[simp, grind =]
lemma mem_cutModel_iff (M : Set (Matrix (Fin n) (Fin n) ℝ)) (S : Finset (Fin n))
    (X : Matrix (Fin n) (Fin n) ℝ) :
    X ∈ cutModel M S ↔ X ∈ M ∧ 1 ≤ ∑ i ∈ Sᶜ, X i i := by
  simp only [cutModel_def, Set.mem_inter_iff, Set.mem_ofPred_eq, separatesMISCSDP_iff, not_lt]

/-- Adjoining a cut does not decrease the infimum objective value when the cut model remains
nonempty and the base model objective is bounded below. -/
theorem sInf_model_le_sInf_cutModel (M : Set (Matrix (Fin n) (Fin n) ℝ))
    (obj : Matrix (Fin n) (Fin n) ℝ → ℝ) (S : Finset (Fin n))
    (hbdd : BddBelow (obj '' M)) (hne : (cutModel M S).Nonempty) :
    sInf (obj '' M) ≤ sInf (obj '' cutModel M S) := by
  obtain ⟨X₀, hX₀⟩ := hne
  exact csInf_le_csInf hbdd ⟨obj X₀, X₀, hX₀, rfl⟩
    (Set.image_mono fun _ hX ↦ (mem_cutModel_iff M S _).mp hX |>.1)

/-- Under nonnegative weights `w ≥ 0`, every lifted binary solution `vecMulVec x x` of classical
min-knapsack satisfies the `(MISC)_SDP` cut `1 ≤ ∑ i ∈ Sᶜ, (vecMulVec x x) i i` for any
insufficient subset `S`. -/
theorem isMinKnapsackFeasible_not_separatesMISCSDP {w : Fin n → ℝ} {q : ℝ}
    (hw : ∀ i, 0 ≤ w i) {S : Finset (Fin n)} (hS : ∑ i ∈ S, w i < q)
    {x : Fin n → ℝ} (hx : IsMinKnapsackFeasible w q x) :
    ¬ SeparatesMISCSDP S (Matrix.vecMulVec x x) := by
  rw [isMinKnapsackFeasible_iff] at hx
  rw [separatesMISCSDP_iff, not_lt]
  by_contra hlt
  have hzero : ∀ i ∈ Sᶜ, x i = 0 := fun i hi ↦ by
    have hdiag : ∀ k : Fin n, (Matrix.vecMulVec x x) k k = x k := fun k ↦ by
      rw [Matrix.vecMulVec_apply, ← sq, hx.1.sq_eq k]
    have hle : (Matrix.vecMulVec x x) i i ≤ ∑ k ∈ Sᶜ, (Matrix.vecMulVec x x) k k :=
      Finset.single_le_sum (f := fun k ↦ Matrix.vecMulVec x x k k)
        (fun k _ ↦ by rw [hdiag k]; exact hx.1.nonneg k) hi
    rw [hdiag i] at hle
    rcases (UnitCommitment.isBinaryVec_iff x).mp hx.1 i with h0 | h1
    · exact h0
    · linarith
  have hsum_compl : ∑ i ∈ Sᶜ, w i * x i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by rw [hzero i hi, mul_zero]
  have hsum_S : ∑ i ∈ S, w i * x i ≤ ∑ i ∈ S, w i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hw i) (hx.1.le_one i)
  have hpart : w ⬝ᵥ x = (∑ i ∈ S, w i * x i) + ∑ i ∈ Sᶜ, w i * x i := by
    rw [dotProduct, ← Finset.sum_add_sum_compl S fun i ↦ w i * x i]
  linarith [hx.2]

/-- Lifting any `(mKPC)` feasible vector `x` whose outer product lies in `M` remains feasible in
the tightened model `cutModel M S` for every insufficient subset `S` when `w ≥ 0`. -/
theorem isMKPCFeasible_mem_cutModel {M : Set (Matrix (Fin n) (Fin n) ℝ)}
    {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ} (hw : ∀ i, 0 ≤ w i) {S : Finset (Fin n)}
    (hS : ∑ i ∈ S, w i < q) {x : Fin n → ℝ} (hx : IsMKPCFeasible w q Δ x)
    (hM : Matrix.vecMulVec x x ∈ M) :
    Matrix.vecMulVec x x ∈ cutModel M S := by
  rw [mem_cutModel_iff]
  have hmk : IsMinKnapsackFeasible w q x := by
    rw [isMKPCFeasible_iff] at hx
    exact (isMinKnapsackFeasible_iff w q x).mpr ⟨hx.1, hx.2.1⟩
  have hnot := isMinKnapsackFeasible_not_separatesMISCSDP hw hS hmk
  rw [separatesMISCSDP_iff, not_lt] at hnot
  exact ⟨hM, hnot⟩

/-- Outcome of one round of the cutting-plane separation procedure: either a certificate that
no `(MISC)_SDP` cut separates an optimal matrix `XStar`, or a separating maximal insufficient
subset `SBar` cutting off `XStar`. -/
inductive SeparationOutcome (n : ℕ) : Type
  | certifiedNoCut (XStar : Matrix (Fin n) (Fin n) ℝ) : SeparationOutcome n
  | separatedWithCut (XStar : Matrix (Fin n) (Fin n) ℝ) (SBar : Finset (Fin n)) :
      SeparationOutcome n

/-- One-round separation procedure solving `(M, obj)`, testing the LP separation bound
`1 ≤ sepLPOptVal`, then the binary separation bound `1 ≤ sepProblemOptVal`, and otherwise
returning the greedy-corrected maximal insufficient subset cut. -/
noncomputable def separationProcedure (M : Set (Matrix (Fin n) (Fin n) ℝ))
    (obj : Matrix (Fin n) (Fin n) ℝ → ℝ) (w : Fin n → ℝ) (q ε : ℝ)
    (hopt : ∃ X, IsModelOptimal M obj X)
    (hfeas : ∃ α, IsSepProblemFeasible w q ε α) : SeparationOutcome n :=
  let XStar := Classical.choose hopt
  if 1 ≤ sepLPOptVal XStar w q ε then
    SeparationOutcome.certifiedNoCut XStar
  else if 1 ≤ sepProblemOptVal XStar w q ε then
    SeparationOutcome.certifiedNoCut XStar
  else
    let αStar := Classical.choose (exists_isSepProblemOptimal_of_feasible XStar w q ε hfeas)
    SeparationOutcome.separatedWithCut XStar (greedyCorrect w q (supportSet αStar))

/-- Complete correctness specification of `separationProcedure`:
- In `certifiedNoCut XStar`, `XStar` is optimal for `(M, obj)` and no insufficient subset `S`
  yields a separating `(MISC)_SDP` cut for `XStar`.
- In `separatedWithCut XStar SBar`, `XStar` is optimal for `(M, obj)`, `SBar` is a maximal
  insufficient subset, `(MISC)_SDP` for `SBar` separates `XStar`, and `XStar ∉ cutModel M SBar`. -/
theorem separationProcedure_spec (M : Set (Matrix (Fin n) (Fin n) ℝ))
    (obj : Matrix (Fin n) (Fin n) ℝ → ℝ) (w : Fin n → ℝ) (q ε : ℝ)
    (hopt : ∃ X, IsModelOptimal M obj X)
    (hfeas : ∃ α, IsSepProblemFeasible w q ε α)
    (hε : ∀ β : Fin n → ℝ, UnitCommitment.IsBinaryVec β → (w ⬝ᵥ β < q ↔ w ⬝ᵥ β ≤ q - ε))
    (htot : q ≤ ∑ i : Fin n, w i) (hdiag : ∀ X ∈ M, ∀ i, 0 ≤ X i i) :
    match separationProcedure M obj w q ε hopt hfeas with
    | SeparationOutcome.certifiedNoCut XStar =>
        IsModelOptimal M obj XStar ∧
          ∀ S : Finset (Fin n), ∑ i ∈ S, w i < q → ¬ SeparatesMISCSDP S XStar
    | SeparationOutcome.separatedWithCut XStar SBar =>
        IsModelOptimal M obj XStar ∧
          (∑ i ∈ SBar, w i < q ∧ ∀ j : Fin n, j ∉ SBar → q ≤ w j + ∑ i ∈ SBar, w i) ∧
          SeparatesMISCSDP SBar XStar ∧ XStar ∉ cutModel M SBar := by
  dsimp only [separationProcedure]
  have hXStar : IsModelOptimal M obj (Classical.choose hopt) := Classical.choose_spec hopt
  split_ifs with hlp hip
  · exact ⟨hXStar, no_separating_misc_of_one_le_sepLPOptVal hε hlp⟩
  · exact ⟨hXStar, no_separating_misc_of_one_le_sepProblemOptVal hε hip⟩
  · have hαStar : IsSepProblemOptimal (Classical.choose hopt) w q ε
        (Classical.choose (exists_isSepProblemOptimal_of_feasible
          (Classical.choose hopt) w q ε hfeas)) :=
      Classical.choose_spec
        (exists_isSepProblemOptimal_of_feasible (Classical.choose hopt) w q ε hfeas)
    have hlt : sepProblemOptVal (Classical.choose hopt) w q ε < 1 := lt_of_not_ge hip
    have hsep : SeparatesMISCSDP
        (greedyCorrect w q (supportSet (Classical.choose
          (exists_isSepProblemOptimal_of_feasible (Classical.choose hopt) w q ε hfeas))))
        (Classical.choose hopt) :=
      prop4_part_ii (hdiag (Classical.choose hopt) hXStar.1) hαStar hlt
    have hnotin : Classical.choose hopt ∉
        cutModel M (greedyCorrect w q (supportSet (Classical.choose
          (exists_isSepProblemOptimal_of_feasible (Classical.choose hopt) w q ε hfeas)))) := by
      rw [mem_cutModel_iff]
      intro ⟨_, hge⟩
      rw [separatesMISCSDP_iff] at hsep
      linarith
    exact ⟨hXStar, prop4_part_i hε htot hαStar, hsep, hnotin⟩

private lemma sum_weights_ge_of_exists_isMKPCFeasible {w : Fin n → ℝ} {q : ℝ} {Δ : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hne : ∃ x₀, IsMKPCFeasible w q Δ x₀) : q ≤ ∑ i : Fin n, w i := by
  obtain ⟨x₀, hx₀⟩ := hne
  rw [isMKPCFeasible_iff] at hx₀
  have hle : w ⬝ᵥ x₀ ≤ ∑ i : Fin n, w i :=
    Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hw i) (hx₀.1.le_one i)
  linarith [hx₀.2.1]

/-- Specialization of `separationProcedure_spec` to the strengthened semidefinite relaxation
`(mKPC)^+_SDP`, proving optimal attainment, nonnegativity of the diagonal, cut separation, and
preservation of all lifted binary `(mKPC)` solutions in `cutModel`. -/
theorem separationProcedure_strengthenedSDP_spec (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ) (ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hne : ∃ x₀, IsMKPCFeasible w q Δ x₀)
    (hfeas : ∃ α, IsSepProblemFeasible w q ε α)
    (hε : ∀ β : Fin n → ℝ, UnitCommitment.IsBinaryVec β → (w ⬝ᵥ β < q ↔ w ⬝ᵥ β ≤ q - ε)) :
    let M := strengthenedSDPFeasibleSet w q Δ
    let obj : Matrix (Fin n) (Fin n) ℝ → ℝ := fun X ↦ c ⬝ᵥ Matrix.diag X
    let hopt : ∃ X, IsModelOptimal M obj X :=
      let ⟨x₀, hx₀⟩ := hne
      let ⟨X, hX⟩ := exists_isStrengthenedSDPOptimal_of_feasible c w q Δ
        ⟨Matrix.vecMulVec x₀ x₀, isStrengthenedSDPFeasible_vecMulVec_of_isMKPCFeasible hx₀⟩
      ⟨X, hX.1, hX.2⟩
    match separationProcedure M obj w q ε hopt hfeas with
    | SeparationOutcome.certifiedNoCut XStar =>
        IsStrengthenedSDPOptimal c w q Δ XStar ∧
          ∀ S : Finset (Fin n), ∑ i ∈ S, w i < q → ¬ SeparatesMISCSDP S XStar
    | SeparationOutcome.separatedWithCut XStar SBar =>
        IsStrengthenedSDPOptimal c w q Δ XStar ∧
          (∑ i ∈ SBar, w i < q ∧ ∀ j : Fin n, j ∉ SBar → q ≤ w j + ∑ i ∈ SBar, w i) ∧
          SeparatesMISCSDP SBar XStar ∧ XStar ∉ cutModel M SBar ∧
          ∀ x, IsMKPCFeasible w q Δ x → Matrix.vecMulVec x x ∈ cutModel M SBar := by
  intro M obj hopt
  have hspec := separationProcedure_spec M obj w q ε hopt hfeas hε
    (sum_weights_ge_of_exists_isMKPCFeasible hw hne) fun X hX i ↦ by
      rw [mem_strengthenedSDPFeasibleSet_iff, isStrengthenedSDPFeasible_iff] at hX
      exact (posSemidef_of_posSemidef_sdpLiftMatrix hX.2.2.1).diag_nonneg
  cases hres : separationProcedure M obj w q ε hopt hfeas with
  | certifiedNoCut XStar =>
    rw [hres] at hspec
    exact ⟨⟨hspec.1.1, hspec.1.2⟩, hspec.2⟩
  | separatedWithCut XStar SBar =>
    rw [hres] at hspec
    refine ⟨⟨hspec.1.1, hspec.1.2⟩, hspec.2.1, hspec.2.2.1, hspec.2.2.2, fun x hx ↦ ?_⟩
    exact isMKPCFeasible_mem_cutModel hw hspec.2.1.1 hx
      (isStrengthenedSDPFeasible_vecMulVec_of_isMKPCFeasible hx)

/-- Specialization of `separationProcedure_spec` to the strengthened penalized semidefinite model
`(PmKPC)^+`, proving optimal attainment, nonnegativity of the diagonal, cut separation, and
preservation of all lifted binary `(mKPC)` solutions in `cutModel`. -/
theorem separationProcedure_strengthenedPenalizedSDP_spec (c w : Fin n → ℝ) (q : ℝ) (Δ : ℕ)
    (lam ε : ℝ) (hw : ∀ i, 0 ≤ w i) (hne : ∃ x₀, IsMKPCFeasible w q Δ x₀)
    (hfeas : ∃ α, IsSepProblemFeasible w q ε α)
    (hε : ∀ β : Fin n → ℝ, UnitCommitment.IsBinaryVec β → (w ⬝ᵥ β < q ↔ w ⬝ᵥ β ≤ q - ε)) :
    let M := strengthenedPenalizedSDPFeasibleSet w q
    let obj : Matrix (Fin n) (Fin n) ℝ → ℝ := strengthenedPenalizedSDPObj c Δ lam
    let hopt : ∃ X, IsModelOptimal M obj X :=
      let ⟨x₀, hx₀⟩ := hne
      let ⟨X, hX⟩ := exists_isStrengthenedPenalizedSDPOptimal_of_feasible c w q Δ lam
        ⟨Matrix.vecMulVec x₀ x₀,
          isStrengthenedPenalizedSDPFeasible_vecMulVec_of_isMKPCFeasible hx₀⟩
      ⟨X, hX.1, hX.2⟩
    match separationProcedure M obj w q ε hopt hfeas with
    | SeparationOutcome.certifiedNoCut XStar =>
        IsStrengthenedPenalizedSDPOptimal c w q Δ lam XStar ∧
          ∀ S : Finset (Fin n), ∑ i ∈ S, w i < q → ¬ SeparatesMISCSDP S XStar
    | SeparationOutcome.separatedWithCut XStar SBar =>
        IsStrengthenedPenalizedSDPOptimal c w q Δ lam XStar ∧
          (∑ i ∈ SBar, w i < q ∧ ∀ j : Fin n, j ∉ SBar → q ≤ w j + ∑ i ∈ SBar, w i) ∧
          SeparatesMISCSDP SBar XStar ∧ XStar ∉ cutModel M SBar ∧
          ∀ x, IsMKPCFeasible w q Δ x → Matrix.vecMulVec x x ∈ cutModel M SBar := by
  intro M obj hopt
  have hspec := separationProcedure_spec M obj w q ε hopt hfeas hε
    (sum_weights_ge_of_exists_isMKPCFeasible hw hne) fun X hX i ↦ by
      rw [mem_strengthenedPenalizedSDPFeasibleSet_iff, isStrengthenedPenalizedSDPFeasible_iff] at hX
      exact (posSemidef_of_posSemidef_sdpLiftMatrix hX.2.1).diag_nonneg
  cases hres : separationProcedure M obj w q ε hopt hfeas with
  | certifiedNoCut XStar =>
    rw [hres] at hspec
    exact ⟨⟨hspec.1.1, hspec.1.2⟩, hspec.2⟩
  | separatedWithCut XStar SBar =>
    rw [hres] at hspec
    refine ⟨⟨hspec.1.1, hspec.1.2⟩, hspec.2.1, hspec.2.2.1, hspec.2.2.2, fun x hx ↦ ?_⟩
    exact isMKPCFeasible_mem_cutModel hw hspec.2.1.1 hx
      (isStrengthenedPenalizedSDPFeasible_vecMulVec_of_isMKPCFeasible hx)

end LinearSeparationAndAlgorithm2

/-! ### Concrete `Fin 3` separation and LP early-exit witnesses -/

section SeparationWitnesses

/-- Non-degenerate `Fin 3` witness exhibiting strict cut separation and strict greedy enlargement:
for `w = ![1, 3, 3]`, `q = 5`, `ε = 1 / 2`, `Δ = 1`, and fractional ROAD matrix
`X* = roadMatrix ![0, 1, 2 / 3]`, `X*` is `(mKPC)_SDP`-feasible, `α* = ![0, 1, 0]` is optimal
for the separation problem with value `2 / 3 < 1`, `greedyCorrect` strictly enlarges
`supportSet α* = {1}` to the maximal insufficient subset `{0, 1}`, and `(MISC)_SDP` for `{0, 1}`
separates `X*`. -/
theorem fin3_separation_witness :
    let w : Fin 3 → ℝ := ![1, 3, 3]
    let xStar : Fin 3 → ℝ := ![0, 1, 2 / 3]
    let XStar : Matrix (Fin 3) (Fin 3) ℝ := roadMatrix xStar
    let αStar : Fin 3 → ℝ := ![0, 1, 0]
    IsNaiveSDPFeasible w 5 1 XStar ∧
      ¬ UnitCommitment.IsBinaryVec (Matrix.diag XStar) ∧
      (∀ β : Fin 3 → ℝ, UnitCommitment.IsBinaryVec β → (w ⬝ᵥ β < 5 ↔ w ⬝ᵥ β ≤ 5 - 1 / 2)) ∧
      IsSepProblemOptimal XStar w 5 (1 / 2) αStar ∧
      sepProblemOptVal XStar w 5 (1 / 2) = 2 / 3 ∧
      supportSet αStar = {1} ∧
      greedyCorrect w 5 (supportSet αStar) = {0, 1} ∧
      (∑ i ∈ ({0, 1} : Finset (Fin 3)), w i < 5 ∧
        ∀ j : Fin 3, j ∉ ({0, 1} : Finset (Fin 3)) →
          5 ≤ w j + ∑ i ∈ ({0, 1} : Finset (Fin 3)), w i) ∧
      SeparatesMISCSDP {0, 1} XStar ∧
      XStar ∉ cutModel (naiveSDPFeasibleSet w 5 1) {0, 1} := by
  let w : Fin 3 → ℝ := ![1, 3, 3]
  let xStar : Fin 3 → ℝ := ![0, 1, 2 / 3]
  let XStar : Matrix (Fin 3) (Fin 3) ℝ := roadMatrix xStar
  let αStar : Fin 3 → ℝ := ![0, 1, 0]
  have hx_box : UnitCommitment.IsUnitBoxVec xStar := fun i ↦ by
    fin_cases i <;> simp [xStar]; norm_num
  have hx_knap : 5 ≤ w ⬝ᵥ xStar := by
    simp [w, xStar, dotProduct, Fin.sum_univ_three]
    norm_num
  have hIoo : Finset.Ioo (0 : Fin 3) 2 = {1} := by decide
  have hx_comp : IsMatrixQuadCompact 1 XStar := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij
    dsimp [XStar]
    rw [roadMatrix_apply_of_ne _ (by decide : (0 : Fin 3) ≠ 2), hIoo, Finset.sum_singleton,
      roadMatrix_apply_self]
    norm_num [xStar, compactnessCoeff_apply]
  have hnaive : IsNaiveSDPFeasible w 5 1 XStar := by
    refine ⟨?_, hx_comp, posSemidef_sdpLiftMatrix_roadMatrix hx_box⟩
    rwa [diag_roadMatrix]
  have hnonbin : ¬ UnitCommitment.IsBinaryVec (Matrix.diag XStar) := fun hbin ↦ by
    rw [diag_roadMatrix] at hbin
    rcases (UnitCommitment.isBinaryVec_iff xStar).mp hbin 2 with h0 | h1
    · norm_num [xStar] at h0
    · norm_num [xStar] at h1
  have hε : ∀ β : Fin 3 → ℝ, UnitCommitment.IsBinaryVec β →
      (w ⬝ᵥ β < 5 ↔ w ⬝ᵥ β ≤ 5 - 1 / 2) := by
    intro β hβ
    have hdot : w ⬝ᵥ β = β 0 + 3 * β 1 + 3 * β 2 := by
      simp [w, dotProduct, Fin.sum_univ_three]
    rcases (UnitCommitment.isBinaryVec_iff β).mp hβ 0 with h0 | h0 <;>
      rcases (UnitCommitment.isBinaryVec_iff β).mp hβ 1 with h1 | h1 <;>
      rcases (UnitCommitment.isBinaryVec_iff β).mp hβ 2 with h2 | h2 <;>
      constructor <;> intro h <;> linarith
  have hα_bin : UnitCommitment.IsBinaryVec αStar := fun i ↦ by
    fin_cases i <;> simp [αStar]
  have hα_feas : IsSepProblemFeasible w 5 (1 / 2) αStar := by
    refine ⟨hα_bin, ?_⟩
    simp [w, αStar, dotProduct, Fin.sum_univ_three]
    norm_num
  have hα_obj : sepProblemObj XStar αStar = 2 / 3 := by
    simp [sepProblemObj_apply, XStar, roadMatrix_apply_self, Fin.sum_univ_three, αStar, xStar]
  have hα_opt : IsSepProblemOptimal XStar w 5 (1 / 2) αStar := by
    refine ⟨hα_feas, fun β hβ ↦ ?_⟩
    rw [hα_obj, sepProblemObj_apply]
    have hdiag : ∀ i : Fin 3, XStar i i = xStar i := fun i ↦ roadMatrix_apply_self xStar i
    simp only [Fin.sum_univ_three, hdiag]
    have hβ_w := hβ.2
    simp only [w, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hβ_w
    have hx0 : xStar 0 = 0 := by norm_num [xStar]
    have hx1 : xStar 1 = 1 := by norm_num [xStar]
    have hx2 : xStar 2 = 2 / 3 := by norm_num [xStar]
    rw [hx0, hx1, hx2]
    have h0_nn : 0 ≤ β 0 := hβ.1.nonneg 0
    have h1_le : β 1 ≤ 1 := hβ.1.le_one 1
    have h2_le : β 2 ≤ 1 := hβ.1.le_one 2
    rcases (UnitCommitment.isBinaryVec_iff β).mp hβ.1 1 with h1 | h1
    · rw [h1]; nlinarith
    · rcases (UnitCommitment.isBinaryVec_iff β).mp hβ.1 2 with h2 | h2
      · rw [h2]; nlinarith
      · exfalso; rw [h1, h2] at hβ_w; linarith
  have hopt_val : sepProblemOptVal XStar w 5 (1 / 2) = 2 / 3 := by
    rw [← hα_opt.eq_sepProblemOptVal, hα_obj]
  have hsupp : supportSet αStar = {1} := by
    ext i
    rw [mem_supportSet_iff]
    fin_cases i <;> simp [αStar]
  have hgreedy1 : greedyCorrect w 5 ({1} : Finset (Fin 3)) =
      greedyCorrect w 5 ({0, 1} : Finset (Fin 3)) := by
    have hsum1 : ∑ i ∈ ({1} : Finset (Fin 3)), w i < 5 := by norm_num [w]
    have hne1 : (({1} : Finset (Fin 3))ᶜ).Nonempty := ⟨0, by decide⟩
    have hr0 : lightestRemaining w ({1} : Finset (Fin 3)) hne1 = 0 := by
      have hmem := lightestRemaining_mem_compl w ({1} : Finset (Fin 3)) hne1
      have hle := lightestRemaining_le w ({1} : Finset (Fin 3)) hne1 (j := 0) (by decide)
      generalize lightestRemaining w ({1} : Finset (Fin 3)) hne1 = r at hmem hle ⊢
      fin_cases r
      · rfl
      · simp at hmem
      · norm_num [w] at hle
    have hstep1 : greedyMaximalStep w ({1} : Finset (Fin 3)) hne1 = {0, 1} := by
      rw [greedyMaximalStep_def, hr0]
    have hsum01 : ∑ i ∈ ({0, 1} : Finset (Fin 3)), w i < 5 := by
      rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      norm_num [w]
    rw [greedyCorrect]
    split_ifs with hcond
    · dsimp only
      split_ifs with hinner
      · rw [hstep1]
      · exact absurd (by rw [hstep1]; exact hsum01) hinner
    · exact absurd ⟨hsum1, hne1⟩ hcond
  have hgreedy01 : greedyCorrect w 5 ({0, 1} : Finset (Fin 3)) = {0, 1} := by
    have hsum01 : ∑ i ∈ ({0, 1} : Finset (Fin 3)), w i < 5 := by
      rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
      norm_num [w]
    have hne01 : (({0, 1} : Finset (Fin 3))ᶜ).Nonempty := ⟨2, by decide⟩
    have hr2 : lightestRemaining w ({0, 1} : Finset (Fin 3)) hne01 = 2 := by
      have hmem := lightestRemaining_mem_compl w ({0, 1} : Finset (Fin 3)) hne01
      generalize lightestRemaining w ({0, 1} : Finset (Fin 3)) hne01 = r at hmem ⊢
      fin_cases r <;> simp at hmem ⊢
    have hstep2 : greedyMaximalStep w ({0, 1} : Finset (Fin 3)) hne01 = Finset.univ := by
      rw [greedyMaximalStep_def, hr2]
      decide
    have hnot_lt : ¬ ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i < 5 := by
      rw [Fin.sum_univ_three]
      norm_num [w]
    rw [greedyCorrect]
    split_ifs with hcond
    · dsimp only
      split_ifs with hinner
      · rw [hstep2] at hinner
        exact absurd hinner hnot_lt
      · rfl
    · rfl
  have hgreedy : greedyCorrect w 5 (supportSet αStar) = {0, 1} := by
    rw [hsupp, hgreedy1, hgreedy01]
  have hmax01 : ∑ i ∈ ({0, 1} : Finset (Fin 3)), w i < 5 ∧
      ∀ j : Fin 3, j ∉ ({0, 1} : Finset (Fin 3)) →
        5 ≤ w j + ∑ i ∈ ({0, 1} : Finset (Fin 3)), w i := by
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    refine ⟨by norm_num [w], fun j hj ↦ ?_⟩
    fin_cases j <;> simp at hj; norm_num [w]
  have hsep : SeparatesMISCSDP {0, 1} XStar := by
    rw [separatesMISCSDP_iff, show ({0, 1} : Finset (Fin 3))ᶜ = {2} by decide,
      Finset.sum_singleton]
    dsimp [XStar]
    rw [roadMatrix_apply_self]
    norm_num [xStar]
  have hnotin : XStar ∉ cutModel (naiveSDPFeasibleSet w 5 1) {0, 1} := by
    rw [mem_cutModel_iff]
    intro ⟨_, hge⟩
    rw [separatesMISCSDP_iff] at hsep
    linarith
  exact ⟨hnaive, hnonbin, hε, hα_opt, hopt_val, hsupp, hgreedy, hmax01, hsep, hnotin⟩

/-- Concrete `Fin 3` LP early-exit witness: for `w = ![1, 1, 1]`, `q = 2`, `ε = 1 / 2`, `Δ = 1`,
and fractional ROAD matrix `X* = roadMatrix ![2 / 3, 2 / 3, 2 / 3]`, `X*` is
`(mKPC)_SDP`-feasible and fractional, yet `1 ≤ sepLPOptVal X* w 2 (1 / 2)`, certifying that no
insufficient subset yields a separating `(MISC)_SDP` cut. -/
theorem fin3_lp_no_cut_witness :
    let w : Fin 3 → ℝ := ![1, 1, 1]
    let xStar : Fin 3 → ℝ := ![2 / 3, 2 / 3, 2 / 3]
    let XStar : Matrix (Fin 3) (Fin 3) ℝ := roadMatrix xStar
    IsNaiveSDPFeasible w 2 1 XStar ∧
      ¬ UnitCommitment.IsBinaryVec (Matrix.diag XStar) ∧
      (∀ β : Fin 3 → ℝ, UnitCommitment.IsBinaryVec β → (w ⬝ᵥ β < 2 ↔ w ⬝ᵥ β ≤ 2 - 1 / 2)) ∧
      1 ≤ sepLPOptVal XStar w 2 (1 / 2) ∧
      ∀ S : Finset (Fin 3), ∑ i ∈ S, w i < 2 → ¬ SeparatesMISCSDP S XStar := by
  let w : Fin 3 → ℝ := ![1, 1, 1]
  let xStar : Fin 3 → ℝ := ![2 / 3, 2 / 3, 2 / 3]
  let XStar : Matrix (Fin 3) (Fin 3) ℝ := roadMatrix xStar
  have hx_box : UnitCommitment.IsUnitBoxVec xStar := fun i ↦ by
    fin_cases i <;> simp [xStar] <;> norm_num
  have hIoo : Finset.Ioo (0 : Fin 3) 2 = {1} := by decide
  have hx_comp : IsMatrixQuadCompact 1 XStar := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij
    dsimp [XStar]
    rw [roadMatrix_apply_of_ne _ (by decide : (0 : Fin 3) ≠ 2), hIoo, Finset.sum_singleton,
      roadMatrix_apply_self]
    norm_num [xStar, compactnessCoeff_apply]
  have hnaive : IsNaiveSDPFeasible w 2 1 XStar := by
    refine ⟨?_, hx_comp, posSemidef_sdpLiftMatrix_roadMatrix hx_box⟩
    rw [diag_roadMatrix]
    simp [w, xStar, dotProduct, Fin.sum_univ_three]
    norm_num
  have hnonbin : ¬ UnitCommitment.IsBinaryVec (Matrix.diag XStar) := fun hbin ↦ by
    rw [diag_roadMatrix] at hbin
    rcases (UnitCommitment.isBinaryVec_iff xStar).mp hbin 0 with h0 | h1
    · norm_num [xStar] at h0
    · norm_num [xStar] at h1
  have hε : ∀ β : Fin 3 → ℝ, UnitCommitment.IsBinaryVec β →
      (w ⬝ᵥ β < 2 ↔ w ⬝ᵥ β ≤ 2 - 1 / 2) := by
    intro β hβ
    have hdot : w ⬝ᵥ β = β 0 + β 1 + β 2 := by
      simp [w, dotProduct, Fin.sum_univ_three]
    rcases (UnitCommitment.isBinaryVec_iff β).mp hβ 0 with h0 | h0 <;>
      rcases (UnitCommitment.isBinaryVec_iff β).mp hβ 1 with h1 | h1 <;>
      rcases (UnitCommitment.isBinaryVec_iff β).mp hβ 2 with h2 | h2 <;>
      constructor <;> intro h <;> linarith
  have hlp_ge : 1 ≤ sepLPOptVal XStar w 2 (1 / 2) := by
    rw [sepLPOptVal_def]
    refine le_csInf ⟨sepProblemObj XStar 0, 0,
      ⟨UnitCommitment.isBinaryVec_zero.isUnitBoxVec, by simp; norm_num⟩, rfl⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    rw [mem_sepLPFeasibleSet_iff, isSepLPFeasible_iff] at hα
    have hdot := hα.2
    simp only [w, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, one_mul] at hdot
    rw [sepProblemObj_apply, Fin.sum_univ_three]
    have hdiag : ∀ i : Fin 3, XStar i i = 2 / 3 := fun i ↦ by
      dsimp [XStar]; rw [roadMatrix_apply_self]; fin_cases i <;> norm_num [xStar]
    rw [hdiag 0, hdiag 1, hdiag 2]
    linarith
  exact ⟨hnaive, hnonbin, hε, hlp_ge, no_separating_misc_of_one_le_sepLPOptVal hε hlp_ge⟩

end SeparationWitnesses

end Papers.arxiv_2504_17543

