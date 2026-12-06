module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangli Ge, Xiaojie Yang, Jinyu Chen,
   Francesco Flammini, and Noboru Koshizuka, "A Traffic Evacuation Model for Enhancing Resilience
   During Railway Disruption", arXiv:2503.05078v1, https://arxiv.org/abs/2503.05078v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_05078.Constraints
public import Papers.arxiv_2503_05078.CostMatrix

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Evacuation Optimization, Linear Reduction, and Evaluation Metrics

This module formalizes the evacuation optimization objective, exact reduction from fractional to
linear minimization, duration-thresholded and greedy single-origin optimality theory, experimental
passenger scaling, evaluation metrics, and Greater Tokyo benchmark witnesses from Sections III-E,
IV, and V of Ge, Yang, Chen, Flammini, and Koshizuka (`arXiv:2503.05078v1`) in Lean with standard
axioms:

1. **Bilinear aggregations, regularized objective, and flow invariance (Section III-E)**: the
   regularization parameter `defaultEpsilon` (`10⁻⁶`), bilinear travel cost `sumAK`, total
   evacuated flow `sumK`, regularized objective `evacuationObj`, double-sum and trace identities,
   bipartite blocked-to-normal sum reduction `sumAK_eq_blocked_sum`, and exact flow invariance
   `sumK_eq_affectedVolume` proving that `sumK K` is constant across all flow-conserved matrices.
2. **Exact linear reduction and global minimum attainment (Equation 14)**: the optimality predicate
   `IsEvacuationOptimal`, the equivalence `isEvacuationOptimal_iff_isMinOn_sumAK` reducing the
   nonlinear program to linear minimization of `sumAK` over `evacuationFeasibleSet` independently
   of `ε > 0` (`isEvacuationOptimal_iff_of_eps_pos`), continuity `continuousOn_evacuationObj`,
   compactness-based global attainment `exists_evacuationOptimal_of_nonempty` and supply-capacity
   characterization `exists_evacuationOptimal_iff`, and convexity `convex_evacuationOptimalSet`.
3. **Duration-bounded feasibility and greedy single-origin optimality (Sections III-B & V-B)**:
   the `T_lm`-thresholded polytope `durationFeasibleSet`, compactness
   `isCompact_durationFeasibleSet`, exact single-origin feasibility criterion
   `nonempty_durationFeasibleSet_of_singleton_blocked`, minimum attainment
   `exists_isMinOn_durationFeasibleSet`, single-target cheapest-neighbor optimality
   `isEvacuationOptimal_single_cheapest`, and two-tier capacity-saturation optimality
   `isEvacuationOptimal_of_saturates_cheaper_set` and `isEvacuationOptimal_twoTierGreedyMatrix`
   explaining the neighbor-saturation phenomenon observed in Section V-B.
4. **Experimental scaling and evaluation metrics (Sections IV-B & V-A)**: disruption passenger
   scaling `affectedCountFromDaily` (`affectedCountFromDaily_thirty_twenty`), evacuated passenger
   flow `epf` and `totalEPF`, passenger travel time `ptt`, average travel time `att`, the
   resilience bound `att_le_Tlm_of_isWithinDuration` (`att Acost K ≤ Tlm`), and exact
   `ε`-regularization error bounds (`att_sub_evacuationObj_eq`, `abs_att_sub_evacuationObj_le`,
   `tendsto_evacuationObj_nhds_zero`).
5. **Intended-domain Greater Tokyo railway hub witnesses (Sections IV & V-B)**: concrete
   non-degenerate `4`-station Greater Tokyo witnesses (`exists_greaterTokyo_hub_evacuation_witness`
   and `exists_multiStation_evacuation_witness`) with real approximate station coordinates,
   strictly positive off-diagonal Haversine distances, rail and walking cost fusion, duration
   thresholding at `T_lm = 30` minutes, single- and multi-station disruptions, capacity saturation,
   and provably globally optimal evacuation plans satisfying `0 < att Acost K ≤ 30`.

## Main declarations

* `Papers.arxiv_2503_05078.defaultEpsilon`, `Papers.arxiv_2503_05078.sumAK`,
  `Papers.arxiv_2503_05078.sumK`, `Papers.arxiv_2503_05078.evacuationObj`,
  `Papers.arxiv_2503_05078.affectedVolume`: regularized objective quantities from Section III-E
  (Equations 10–13).
* `Papers.arxiv_2503_05078.sumAK_eq_sum`, `Papers.arxiv_2503_05078.sumAK_eq_trace`,
  `Papers.arxiv_2503_05078.sumK_eq_sum`, `Papers.arxiv_2503_05078.sumAK_eq_blocked_sum`,
  `Papers.arxiv_2503_05078.toReal_extendedTotalCost_eq_sumAK`,
  `Papers.arxiv_2503_05078.sumK_eq_affectedVolume`, `Papers.arxiv_2503_05078.sumK_add_eps_pos`,
  `Papers.arxiv_2503_05078.evacuationObj_eq_const_denom`: algebraic, bipartite-support, and
  flow-invariance identities.
* `Papers.arxiv_2503_05078.IsEvacuationOptimal`,
  `Papers.arxiv_2503_05078.isEvacuationOptimal_iff_isMinOn_sumAK`,
  `Papers.arxiv_2503_05078.isEvacuationOptimal_iff_of_eps_pos`,
  `Papers.arxiv_2503_05078.continuousOn_evacuationObj`,
  `Papers.arxiv_2503_05078.exists_evacuationOptimal_of_nonempty`,
  `Papers.arxiv_2503_05078.exists_evacuationOptimal_iff`,
  `Papers.arxiv_2503_05078.convex_evacuationOptimalSet`: exact linear reduction, `ε`-invariance,
  existence, and convexity of optimal solutions to Equation (14).
* `Papers.arxiv_2503_05078.durationFeasibleSet`,
  `Papers.arxiv_2503_05078.isCompact_durationFeasibleSet`,
  `Papers.arxiv_2503_05078.nonempty_durationFeasibleSet_of_singleton_blocked`,
  `Papers.arxiv_2503_05078.exists_isMinOn_durationFeasibleSet`,
  `Papers.arxiv_2503_05078.sumAK_ge_of_cheapest_target`,
  `Papers.arxiv_2503_05078.isEvacuationOptimal_single_cheapest`,
  `Papers.arxiv_2503_05078.isEvacuationOptimal_of_saturates_cheaper_set`,
  `Papers.arxiv_2503_05078.twoTierGreedyMatrix`,
  `Papers.arxiv_2503_05078.isEvacuationOptimal_twoTierGreedyMatrix`: duration-bounded polytope and
  closed-form greedy optimality theorems.
* `Papers.arxiv_2503_05078.affectedCountFromDaily`,
  `Papers.arxiv_2503_05078.affectedCountFromDaily_thirty_twenty`, `Papers.arxiv_2503_05078.epf`,
  `Papers.arxiv_2503_05078.totalEPF`, `Papers.arxiv_2503_05078.ptt`,
  `Papers.arxiv_2503_05078.att`, `Papers.arxiv_2503_05078.att_nonneg`,
  `Papers.arxiv_2503_05078.att_le_Tlm_of_isWithinDuration`,
  `Papers.arxiv_2503_05078.evacuationObj_le_att`,
  `Papers.arxiv_2503_05078.att_sub_evacuationObj_eq`,
  `Papers.arxiv_2503_05078.abs_att_sub_evacuationObj_le`,
  `Papers.arxiv_2503_05078.tendsto_evacuationObj_nhds_zero`: experimental scaling and evaluation
  metric guarantees.
* `Papers.arxiv_2503_05078.exists_greaterTokyo_hub_evacuation_witness`,
  `Papers.arxiv_2503_05078.exists_multiStation_evacuation_witness`: non-degenerate `4`-station
  Greater Tokyo evacuation witnesses for single-hub saturation and simultaneous multi-station
  disruptions.

## Source correspondence

* `conference_101719.tex`, Section III-E ("Optimization",
  lines 359–395):
  - Equations 10–13 (lines 363–384): `defaultEpsilon`, `sumAK`, `sumK`, `evacuationObj`,
    `sumAK_eq_sum`, `sumAK_eq_blocked_sum`, `sumK_eq_affectedVolume`, `sumK_add_eps_pos`,
    `evacuationObj_eq_const_denom`.
  - Equation (14) (lines 385–395): `IsEvacuationOptimal`,
    `isEvacuationOptimal_iff_isMinOn_sumAK`, `isEvacuationOptimal_iff_of_eps_pos`,
    `exists_evacuationOptimal_of_nonempty`, `exists_evacuationOptimal_iff`,
    `convex_evacuationOptimalSet`.
* `conference_101719.tex`, Section IV-B ("Experimental Setting",
  lines 435–442): `affectedCountFromDaily`, `affectedCountFromDaily_thirty_twenty`.
* `conference_101719.tex`, Section V-A ("Evaluation Metrics",
  lines 454–462) and Section V-B ("Results", lines 463–521, Table I,
  Figure 4): `epf`, `totalEPF`, `ptt`, `att`,
  `att_le_Tlm_of_isWithinDuration`, `att_sub_evacuationObj_eq`,
  `abs_att_sub_evacuationObj_le`, `isEvacuationOptimal_single_cheapest`,
  `isEvacuationOptimal_twoTierGreedyMatrix`, `exists_greaterTokyo_hub_evacuation_witness`,
  `exists_multiStation_evacuation_witness`.
-/

public section

open scoped Matrix ENNReal

namespace Papers.arxiv_2503_05078

/-! ### Section III-E: Bilinear Aggregations, Regularized Objective, and Flow Invariance -/

/-- Default positive regularization constant `ε = 10⁻⁶` preventing division by zero in the
evacuation objective (`conference_101719.tex`, Section III-E, line 383). -/
noncomputable def defaultEpsilon : ℝ := 1e-6

/-- Definitional value of `Papers.arxiv_2503_05078.defaultEpsilon`. -/
theorem defaultEpsilon_def : defaultEpsilon = 1e-6 := by rfl

/-- The regularization constant `defaultEpsilon` is strictly positive. -/
theorem defaultEpsilon_pos : 0 < defaultEpsilon := by
  norm_num [defaultEpsilon_def]

/-- Total travel cost scalar `sum_{AK} = (J^T (Acost ⊙ K) J)_{0,0}` aggregating entrywise products
of travel cost `Acost` and passenger evacuation flow `K` (`conference_101719.tex`, Section III-E,
line 369). -/
def sumAK {n : ℕ} (Acost K : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((onesCol n)ᵀ * (Acost ⊙ K) * onesCol n) 0 0

/-- Definitional formula for `Papers.arxiv_2503_05078.sumAK`. -/
theorem sumAK_def {n : ℕ} (Acost K : Matrix (Fin n) (Fin n) ℝ) :
    sumAK Acost K = ((onesCol n)ᵀ * (Acost ⊙ K) * onesCol n) 0 0 := by rfl

/-- Total evacuated passenger flow scalar `sum_K = (J^T K J)_{0,0}` (`conference_101719.tex`,
Section III-E, line 373). -/
def sumK {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ((onesCol n)ᵀ * K * onesCol n) 0 0

/-- Definitional formula for `Papers.arxiv_2503_05078.sumK`. -/
theorem sumK_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    sumK K = ((onesCol n)ᵀ * K * onesCol n) 0 0 := by rfl

/-- Regularized evacuation objective `obj(K) = sumAK Acost K / (sumK K + ε)`
(`conference_101719.tex`, Section III-E, lines 379–381). -/
noncomputable def evacuationObj {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sumAK Acost K / (sumK K + ε)

/-- Definitional formula for `Papers.arxiv_2503_05078.evacuationObj`. -/
theorem evacuationObj_def {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    evacuationObj Acost ε K = sumAK Acost K / (sumK K + ε) := by rfl

/-- Matrix-product expansion of `evacuationObj` matching the displayed quotient
in Section III-E (line 381). -/
@[grind =]
theorem evacuationObj_apply {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    evacuationObj Acost ε K =
      ((onesCol n)ᵀ * (Acost ⊙ K) * onesCol n) 0 0 /
        (((onesCol n)ᵀ * K * onesCol n) 0 0 + ε) := by rfl

/-- Double-sum expansion `sumAK Acost K = ∑ i, ∑ j, Acost i j * K i j`. -/
@[simp, grind =]
theorem sumAK_eq_sum {n : ℕ} (Acost K : Matrix (Fin n) (Fin n) ℝ) :
    sumAK Acost K = ∑ i, ∑ j, Acost i j * K i j := by
  rw [sumAK_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, onesCol_apply, Matrix.hadamard_apply,
    one_mul, mul_one]
  exact Finset.sum_comm

/-- Frobenius inner-product trace identity `sumAK Acost K = Matrix.trace (Acost * Kᵀ)`. -/
theorem sumAK_eq_trace {n : ℕ} (Acost K : Matrix (Fin n) (Fin n) ℝ) :
    sumAK Acost K = Matrix.trace (Acost * Kᵀ) := by
  rw [sumAK_eq_sum, Matrix.trace]
  simp [Matrix.mul_apply]

/-- Double-sum expansion `sumK K = ∑ i, ∑ j, K i j`. -/
@[simp, grind =]
theorem sumK_eq_sum {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    sumK K = ∑ i, ∑ j, K i j := by
  rw [sumK_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, onesCol_apply, one_mul, mul_one]
  exact Finset.sum_comm

/-- Additivity of `sumAK Acost` in the passenger flow matrix. -/
theorem sumAK_add_right {n : ℕ} (Acost K₁ K₂ : Matrix (Fin n) (Fin n) ℝ) :
    sumAK Acost (K₁ + K₂) = sumAK Acost K₁ + sumAK Acost K₂ := by
  simp only [sumAK_eq_sum, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `sumAK Acost` in the passenger flow matrix. -/
theorem sumAK_smul_right {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) :
    sumAK Acost (c • K) = c * sumAK Acost K := by
  simp only [sumAK_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Continuity of the linear travel-cost functional `sumAK Acost`. -/
theorem continuous_sumAK {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (sumAK Acost) := by
  have h_eq : sumAK Acost = fun K : Matrix (Fin n) (Fin n) ℝ ↦ ∑ i, ∑ j, Acost i j * K i j := by
    ext K
    exact sumAK_eq_sum Acost K
  rw [h_eq]
  exact continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_id.matrix_elem i j)

/-- Continuity of the total-flow functional `sumK`. -/
theorem continuous_sumK {n : ℕ} : Continuous (sumK : Matrix (Fin n) (Fin n) ℝ → ℝ) := by
  have h_eq : (sumK : Matrix (Fin n) (Fin n) ℝ → ℝ) = fun K ↦ ∑ i, ∑ j, K i j := by
    ext K
    exact sumK_eq_sum K
  rw [h_eq]
  exact continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦ continuous_id.matrix_elem i j

/-- Under binary station status and Constraints (3)–(4), `sumAK Acost K` restricts to blocked
origin stations (`Jhat i 0 = 1`) and normal destination stations (`Jhat j 0 = 0`), reconciling
Equations 10 and 11 (`conference_101719.tex`, lines 364–370). -/
theorem sumAK_eq_blocked_sum {n : ℕ} {Jhat : Matrix (Fin n) (Fin 1) ℝ}
    {Acost K : Matrix (Fin n) (Fin n) ℝ} (hJ : IsBinaryCol Jhat) (hD : IsZeroDiag K)
    (hS : IsStatusConsistent Jhat K) :
    sumAK Acost K =
      ∑ i with Jhat i 0 = 1, ∑ j with Jhat j 0 = 0, Acost i j * K i j := by
  rw [sumAK_eq_sum]
  have houter :
      (∑ i, ∑ j, Acost i j * K i j) =
        ∑ i with Jhat i 0 = 1, ∑ j, Acost i j * K i j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    rw [Finset.mem_filter] at hi
    rcases (isBinaryCol_def Jhat).mp hJ i with hi0 | hi1
    · exact Finset.sum_eq_zero fun j _ ↦ by
        rw [apply_eq_zero_of_normal_left hD hS hi0 j, mul_zero]
    · exact absurd ⟨Finset.mem_univ i, hi1⟩ hi
  rw [houter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
  rw [Finset.mem_filter] at hj
  rcases (isBinaryCol_def Jhat).mp hJ j with hj0 | hj1
  · exact absurd ⟨Finset.mem_univ j, hj0⟩ hj
  · rw [apply_eq_zero_of_blocked_right hD hS i hj1, mul_zero]

/-- Bridge to the extended-real thresholded cost in `CostMatrix.lean`: for nonnegative `Acost` and
`K` satisfying `IsWithinDuration Acost Tlm K`, `extendedTotalCost Acost Tlm K` is finite and its
real projection `.toReal` equals `sumAK Acost K`. -/
theorem toReal_extendedTotalCost_eq_sumAK {n : ℕ} {Acost : Matrix (Fin n) (Fin n) ℝ} {Tlm : ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ Acost i j) (hK : ∀ i j, 0 ≤ K i j)
    (hW : IsWithinDuration Acost Tlm K) :
    extendedTotalCost Acost Tlm K ≠ ⊤ ∧
      (extendedTotalCost Acost Tlm K).toReal = sumAK Acost K :=
  ⟨(extendedTotalCost_ne_top_iff hK).mpr hW,
    (toReal_extendedTotalCost_eq hA hK hW).trans (sumAK_eq_sum Acost K).symm⟩

/-- Total affected passenger demand `∑ i, Jhat i 0 * Y i 0` requiring evacuation across disrupted
stations. -/
def affectedVolume {n : ℕ} (Jhat Y : Matrix (Fin n) (Fin 1) ℝ) : ℝ :=
  ∑ i, Jhat i 0 * Y i 0

/-- Definitional formula for `Papers.arxiv_2503_05078.affectedVolume`. -/
theorem affectedVolume_def {n : ℕ} (Jhat Y : Matrix (Fin n) (Fin 1) ℝ) :
    affectedVolume Jhat Y = ∑ i, Jhat i 0 * Y i 0 := by rfl

/-- For binary station status `Jhat`, `affectedVolume Jhat Y` equals the sum of passenger demands
`Y i 0` over blocked stations (`Jhat i 0 = 1`). -/
theorem affectedVolume_eq_blocked_sum {n : ℕ} {Jhat : Matrix (Fin n) (Fin 1) ℝ}
    (Y : Matrix (Fin n) (Fin 1) ℝ) (hJ : IsBinaryCol Jhat) :
    affectedVolume Jhat Y = ∑ i with Jhat i 0 = 1, Y i 0 := by
  rw [affectedVolume_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases (isBinaryCol_def Jhat).mp hJ i with hi0 | hi1
  · simp [hi0]
  · simp [hi1]

/-- Nonnegativity of `affectedVolume Jhat Y` for binary `Jhat` and nonnegative passenger counts. -/
theorem affectedVolume_nonneg {n : ℕ} {Jhat Y : Matrix (Fin n) (Fin 1) ℝ}
    (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0) :
    0 ≤ affectedVolume Jhat Y := by
  rw [affectedVolume_eq_blocked_sum Y hJ]
  exact Finset.sum_nonneg fun i _ ↦ hY i

/-- Flow-invariance theorem: under Constraint (1) (`IsFlowConserved Jhat Y K`), total evacuated
flow `sumK K` equals `affectedVolume Jhat Y` independently of the decision matrix `K`. -/
theorem sumK_eq_affectedVolume {n : ℕ} {Jhat Y : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hF : IsFlowConserved Jhat Y K) :
    sumK K = affectedVolume Jhat Y := by
  rw [sumK_eq_sum, affectedVolume_def]
  exact Finset.sum_congr rfl fun i _ ↦ (isFlowConserved_iff_row_sum Jhat Y K).mp hF i

/-- Division-by-zero guard: under binary `Jhat`, nonnegative passenger demand `Y`, `0 < ε`, and
flow conservation `IsFlowConserved Jhat Y K`, the denominator `sumK K + ε` is strictly positive. -/
theorem sumK_add_eps_pos {n : ℕ} {Jhat Y : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0)
    (hε : 0 < ε) (hF : IsFlowConserved Jhat Y K) :
    0 < sumK K + ε := by
  rw [sumK_eq_affectedVolume hF]
  linarith [affectedVolume_nonneg hJ hY]

/-- On every flow-conserved matrix `K`, the regularized fractional objective `evacuationObj`
reduces to `(affectedVolume Jhat Y + ε)⁻¹ * sumAK Acost K` with constant denominator. -/
theorem evacuationObj_eq_const_denom {n : ℕ} {Jhat Y : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (Acost : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (hF : IsFlowConserved Jhat Y K) :
    evacuationObj Acost ε K = (affectedVolume Jhat Y + ε)⁻¹ * sumAK Acost K := by
  rw [evacuationObj_def, sumK_eq_affectedVolume hF, div_eq_inv_mul]

/-! ### Section III-E (Equation 14): Exact Linear Reduction and Global Attainment -/

/-- Global optimality predicate for the unthresholded real-cost version of Equation (14)
(`conference_101719.tex`, lines 385–392): `K` minimizes `evacuationObj Acost ε` across
`evacuationFeasibleSet Jhat Y X`. See `IsThresholdedEvacuationOptimal` in
`Papers.arxiv_2503_05078.ThresholdedOptimization` for direct `ℝ≥0∞` evaluation on
`thresholdedCostMatrix Acost Tlm`. -/
def IsEvacuationOptimal {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ)
    (Acost : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsMinOn (evacuationObj Acost ε) (evacuationFeasibleSet Jhat Y X) K

/-- Definitional unfolding of `Papers.arxiv_2503_05078.IsEvacuationOptimal`. -/
theorem isEvacuationOptimal_def {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ)
    (Acost : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    IsEvacuationOptimal Jhat Y X Acost ε K ↔
      IsMinOn (evacuationObj Acost ε) (evacuationFeasibleSet Jhat Y X) K := Iff.rfl

/-- For a feasible matrix `K ∈ evacuationFeasibleSet Jhat Y X` under binary `Jhat`, nonnegative
passenger counts `Y`, and `0 < ε`, minimizing `evacuationObj Acost ε` is equivalent to minimizing
the linear cost `sumAK Acost`. -/
theorem isEvacuationOptimal_iff_isMinOn_sumAK_of_mem {n : ℕ}
    {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ} {Acost : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0) (hε : 0 < ε)
    (hK : K ∈ evacuationFeasibleSet Jhat Y X) :
    IsEvacuationOptimal Jhat Y X Acost ε K ↔
      IsMinOn (sumAK Acost) (evacuationFeasibleSet Jhat Y X) K := by
  rw [isEvacuationOptimal_def, isMinOn_iff, isMinOn_iff]
  have hFK : IsFlowConserved Jhat Y K :=
    ((isEvacuationFeasible_def Jhat Y X K).mp
      ((mem_evacuationFeasibleSet_iff Jhat Y X K).mp hK)).1
  have hpos : 0 < (affectedVolume Jhat Y + ε)⁻¹ :=
    inv_pos.mpr (by linarith [affectedVolume_nonneg hJ hY])
  refine forall_congr' fun K' ↦ imp_congr_right fun hK' ↦ ?_
  have hFK' : IsFlowConserved Jhat Y K' :=
    ((isEvacuationFeasible_def Jhat Y X K').mp
      ((mem_evacuationFeasibleSet_iff Jhat Y X K').mp hK')).1
  rw [evacuationObj_eq_const_denom Acost ε hFK, evacuationObj_eq_const_denom Acost ε hFK',
    mul_le_mul_iff_right₀ hpos]

/-- Exact linear reduction theorem for Equation (14): under binary `Jhat`, nonnegative
passenger demand `Y`, and `0 < ε`, feasible optimal solutions of the fractional program coincide
exactly with feasible linear minimizers of `sumAK Acost`. -/
theorem isEvacuationOptimal_iff_isMinOn_sumAK {n : ℕ}
    {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ} (Acost : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ}
    (K : Matrix (Fin n) (Fin n) ℝ) (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0) (hε : 0 < ε) :
    K ∈ evacuationFeasibleSet Jhat Y X ∧ IsEvacuationOptimal Jhat Y X Acost ε K ↔
      K ∈ evacuationFeasibleSet Jhat Y X ∧
        IsMinOn (sumAK Acost) (evacuationFeasibleSet Jhat Y X) K :=
  and_congr_right fun hK ↦ isEvacuationOptimal_iff_isMinOn_sumAK_of_mem hJ hY hε hK

/-- Regularization `ε`-invariance: for any two positive parameters `0 < ε₁` and `0 < ε₂`, optimal
evacuation plans on `evacuationFeasibleSet Jhat Y X` are identical. -/
theorem isEvacuationOptimal_iff_of_eps_pos {n : ℕ}
    {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ} (Acost : Matrix (Fin n) (Fin n) ℝ) {ε₁ ε₂ : ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hK : K ∈ evacuationFeasibleSet Jhat Y X) :
    IsEvacuationOptimal Jhat Y X Acost ε₁ K ↔ IsEvacuationOptimal Jhat Y X Acost ε₂ K := by
  rw [isEvacuationOptimal_iff_isMinOn_sumAK_of_mem hJ hY hε₁ hK,
    isEvacuationOptimal_iff_isMinOn_sumAK_of_mem hJ hY hε₂ hK]

/-- Continuity of `evacuationObj Acost ε` on `evacuationFeasibleSet Jhat Y X` whenever `Jhat` is
binary, `Y` is nonnegative, and `0 < ε`. -/
theorem continuousOn_evacuationObj {n : ℕ} {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ}
    (Acost : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0)
    (hε : 0 < ε) :
    ContinuousOn (evacuationObj Acost ε) (evacuationFeasibleSet Jhat Y X) := by
  have h_eq : evacuationObj Acost ε = fun K ↦ sumAK Acost K / (sumK K + ε) := by
    ext K
    exact evacuationObj_def Acost ε K
  rw [h_eq]
  refine ContinuousOn.div (continuous_sumAK Acost).continuousOn
    (continuous_sumK.add continuous_const).continuousOn fun K hK ↦ ?_
  have hF : IsFlowConserved Jhat Y K :=
    ((isEvacuationFeasible_def Jhat Y X K).mp
      ((mem_evacuationFeasibleSet_iff Jhat Y X K).mp hK)).1
  exact (sumK_add_eps_pos hJ hY hε hF).ne'

/-- Global minimum attainment: whenever `evacuationFeasibleSet Jhat Y X` is nonempty, `Jhat` is
binary, `Y` is nonnegative, and `0 < ε`, Equation (14) attains a global minimum on the
feasible polytope. -/
theorem exists_evacuationOptimal_of_nonempty {n : ℕ} {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ}
    (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0) (Acost : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ}
    (hε : 0 < ε) (hne : (evacuationFeasibleSet Jhat Y X).Nonempty) :
    ∃ K ∈ evacuationFeasibleSet Jhat Y X, IsEvacuationOptimal Jhat Y X Acost ε K := by
  obtain ⟨K, hK, hmin⟩ :=
    (isCompact_evacuationFeasibleSet hJ hY).exists_isMinOn hne
      (continuousOn_evacuationObj Acost hJ hY hε)
  exact ⟨K, hK, (isEvacuationOptimal_def Jhat Y X Acost ε K).mpr hmin⟩

/-- Necessary and sufficient supply-capacity criterion for existence of a globally optimal
evacuation matrix: when `Jhat` is binary, `0 ≤ Y i 0`, `1 ≤ X j 0`, and `0 < ε`, an optimal
feasible solution exists if and only if total disrupted demand does not exceed total normal spare
capacity. -/
theorem exists_evacuationOptimal_iff {n : ℕ} {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ}
    (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0) (hX : ∀ j, 1 ≤ X j 0)
    (Acost : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∃ K ∈ evacuationFeasibleSet Jhat Y X, IsEvacuationOptimal Jhat Y X Acost ε K) ↔
      (∑ i with Jhat i 0 = 1, Y i 0) ≤
        ∑ j with Jhat j 0 = 0, (X j 0 - 1) * Y j 0 := by
  rw [← nonempty_evacuationFeasibleSet_iff hJ hY hX]
  exact ⟨fun ⟨K, hK, _⟩ ↦ ⟨K, hK⟩, exists_evacuationOptimal_of_nonempty hJ hY Acost hε⟩

/-- Convexity of the set of globally optimal evacuation matrices for any binary `Jhat`,
nonnegative `Y`, and `0 < ε`. -/
theorem convex_evacuationOptimalSet {n : ℕ} {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ}
    (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0) (Acost : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    Convex ℝ {K ∈ evacuationFeasibleSet Jhat Y X | IsEvacuationOptimal Jhat Y X Acost ε K} := by
  have hset :
      {K ∈ evacuationFeasibleSet Jhat Y X | IsEvacuationOptimal Jhat Y X Acost ε K} =
        {K ∈ evacuationFeasibleSet Jhat Y X |
          IsMinOn (sumAK Acost) (evacuationFeasibleSet Jhat Y X) K} := by
    ext K
    exact isEvacuationOptimal_iff_isMinOn_sumAK Acost K hJ hY hε
  rw [hset]
  intro K₁ hK₁ K₂ hK₂ a b ha hb hab
  refine ⟨convex_evacuationFeasibleSet hJ hK₁.1 hK₂.1 ha hb hab, ?_⟩
  rw [isMinOn_iff]
  intro K' hK'
  have h1 : sumAK Acost K₁ ≤ sumAK Acost K' := isMinOn_iff.mp hK₁.2 K' hK'
  have h2 : sumAK Acost K₂ ≤ sumAK Acost K' := isMinOn_iff.mp hK₂.2 K' hK'
  rw [sumAK_add_right, sumAK_smul_right, sumAK_smul_right]
  calc
    a * sumAK Acost K₁ + b * sumAK Acost K₂
      ≤ a * sumAK Acost K' + b * sumAK Acost K' :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = (a + b) * sumAK Acost K' := by ring
    _ = sumAK Acost K' := by rw [hab, one_mul]

/-! ### Duration-Bounded Feasibility and Single-Origin Greedy Optimality (Section V-B) -/

/-- Polyhedral subset of `evacuationFeasibleSet Jhat Y X` restricting passenger flows to pairs
within the disruption duration threshold `Tlm` (`IsWithinDuration Acost Tlm K`). -/
def durationFeasibleSet {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ)
    (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm : ℝ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {K ∈ evacuationFeasibleSet Jhat Y X | IsWithinDuration Acost Tlm K}

/-- Definitional unfolding of `Papers.arxiv_2503_05078.durationFeasibleSet`. -/
theorem durationFeasibleSet_def {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ)
    (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm : ℝ) :
    durationFeasibleSet Jhat Y X Acost Tlm =
      {K ∈ evacuationFeasibleSet Jhat Y X | IsWithinDuration Acost Tlm K} := by rfl

/-- Membership characterization for `Papers.arxiv_2503_05078.durationFeasibleSet`. -/
@[simp, grind =]
theorem mem_durationFeasibleSet_iff {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ)
    (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm : ℝ) (K : Matrix (Fin n) (Fin n) ℝ) :
    K ∈ durationFeasibleSet Jhat Y X Acost Tlm ↔
      IsEvacuationFeasible Jhat Y X K ∧ IsWithinDuration Acost Tlm K := by
  simp [durationFeasibleSet_def]

/-- Convexity of `durationFeasibleSet Jhat Y X Acost Tlm` for binary `Jhat`. -/
theorem convex_durationFeasibleSet {n : ℕ} {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ}
    (hJ : IsBinaryCol Jhat) (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm : ℝ) :
    Convex ℝ (durationFeasibleSet Jhat Y X Acost Tlm) := by
  intro K₁ hK₁ K₂ hK₂ a b ha hb hab
  rw [durationFeasibleSet_def] at hK₁ hK₂ ⊢
  refine ⟨convex_evacuationFeasibleSet hJ hK₁.1 hK₂.1 ha hb hab, ?_⟩
  rw [isWithinDuration_iff]
  intro i j hij
  simp [isWithinDuration_iff.mp hK₁.2 i j hij, isWithinDuration_iff.mp hK₂.2 i j hij]

/-- Closedness of `durationFeasibleSet Jhat Y X Acost Tlm` in `Matrix (Fin n) (Fin n) ℝ`. -/
theorem isClosed_durationFeasibleSet {n : ℕ} (Jhat Y X : Matrix (Fin n) (Fin 1) ℝ)
    (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm : ℝ) :
    IsClosed (durationFeasibleSet Jhat Y X Acost Tlm) := by
  have h_eq : durationFeasibleSet Jhat Y X Acost Tlm =
      evacuationFeasibleSet Jhat Y X ∩
        ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : Tlm < Acost i j), {K | K i j = 0} := by
    ext K
    simp [durationFeasibleSet_def]
  rw [h_eq]
  refine (isClosed_evacuationFeasibleSet Jhat Y X).inter ?_
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_id.matrix_elem i j) continuous_const

/-- Compactness of `durationFeasibleSet Jhat Y X Acost Tlm` for binary `Jhat` and nonnegative `Y`.
-/
theorem isCompact_durationFeasibleSet {n : ℕ} {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ}
    (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0) (Acost : Matrix (Fin n) (Fin n) ℝ)
    (Tlm : ℝ) :
    IsCompact (durationFeasibleSet Jhat Y X Acost Tlm) :=
  (isCompact_evacuationFeasibleSet hJ hY).of_isClosed_subset
    (isClosed_durationFeasibleSet Jhat Y X Acost Tlm) fun _ hK ↦
      (durationFeasibleSet_def Jhat Y X Acost Tlm ▸ hK).1

/-- Minimum attainment on `durationFeasibleSet`: whenever nonempty, `evacuationObj Acost ε` (and
equivalently `sumAK Acost`) attains a minimum on `durationFeasibleSet Jhat Y X Acost Tlm`. -/
theorem exists_isMinOn_durationFeasibleSet {n : ℕ} {Jhat Y X : Matrix (Fin n) (Fin 1) ℝ}
    (hJ : IsBinaryCol Jhat) (hY : ∀ i, 0 ≤ Y i 0) (Acost : Matrix (Fin n) (Fin n) ℝ)
    (Tlm : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hne : (durationFeasibleSet Jhat Y X Acost Tlm).Nonempty) :
    ∃ K ∈ durationFeasibleSet Jhat Y X Acost Tlm,
      IsMinOn (evacuationObj Acost ε) (durationFeasibleSet Jhat Y X Acost Tlm) K ∧
      IsMinOn (sumAK Acost) (durationFeasibleSet Jhat Y X Acost Tlm) K := by
  have hsub : durationFeasibleSet Jhat Y X Acost Tlm ⊆ evacuationFeasibleSet Jhat Y X := by
    intro K hK
    rw [durationFeasibleSet_def] at hK
    exact hK.1
  obtain ⟨K, hK, hmin⟩ :=
    (isCompact_durationFeasibleSet hJ hY Acost Tlm).exists_isMinOn hne
      ((continuousOn_evacuationObj Acost hJ hY hε).mono hsub)
  refine ⟨K, hK, hmin, ?_⟩
  rw [isMinOn_iff] at hmin ⊢
  have hFK : IsFlowConserved Jhat Y K :=
    ((isEvacuationFeasible_def Jhat Y X K).mp ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hK).1).1
  have hpos : 0 < (affectedVolume Jhat Y + ε)⁻¹ :=
    inv_pos.mpr (by linarith [affectedVolume_nonneg hJ hY])
  intro K' hK'
  have hFK' : IsFlowConserved Jhat Y K' :=
    ((isEvacuationFeasible_def Jhat Y X K').mp
      ((mem_durationFeasibleSet_iff _ _ _ _ _ _).mp hK').1).1
  have hle := hmin K' hK'
  rwa [evacuationObj_eq_const_denom Acost ε hFK, evacuationObj_eq_const_denom Acost ε hFK',
    mul_le_mul_iff_right₀ hpos] at hle

/-- Exact single-origin duration-bounded feasibility criterion: when a single station `s` is
disrupted (`Jhat = blockedCol {s}`), `0 ≤ Y j 0`, and `1 ≤ X j 0`, a duration-feasible evacuation
matrix exists if and only if `Y s 0` does not exceed the total spare capacity of stations `j ≠ s`
reachable within cost `Tlm`. -/
theorem nonempty_durationFeasibleSet_of_singleton_blocked {n : ℕ} (s : Fin n)
    {Y X : Matrix (Fin n) (Fin 1) ℝ} (Acost : Matrix (Fin n) (Fin n) ℝ) (Tlm : ℝ)
    (hY : ∀ j, 0 ≤ Y j 0) (hX : ∀ j, 1 ≤ X j 0) :
    (durationFeasibleSet (blockedCol {s}) Y X Acost Tlm).Nonempty ↔
      Y s 0 ≤ ∑ j with j ≠ s ∧ Acost s j ≤ Tlm, (X j 0 - 1) * Y j 0 := by
  classical
  set C : Finset (Fin n) := Finset.univ.filter fun j ↦ j ≠ s ∧ Acost s j ≤ Tlm
  set S : ℝ := ∑ j ∈ C, (X j 0 - 1) * Y j 0
  have hJ : IsBinaryCol (blockedCol {s}) := isBinaryCol_blockedCol {s}
  have hspare : ∀ j, 0 ≤ (X j 0 - 1) * Y j 0 := fun j ↦
    mul_nonneg (sub_nonneg.mpr (hX j)) (hY j)
  constructor
  · rintro ⟨K, hKmem⟩
    rw [mem_durationFeasibleSet_iff, isEvacuationFeasible_def] at hKmem
    rcases hKmem with ⟨⟨hF, hCap, hD, hScons⟩, hW⟩
    have hnonneg : ∀ i j, 0 ≤ K i j := apply_nonneg_of_status hJ hD hScons
    have hrow : Y s 0 = ∑ j ∈ C, K s j := by
      rw [← row_sum_eq_of_blocked hF (by simp)]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
      rw [Finset.mem_filter] at hj
      by_cases hjs : j = s
      · subst hjs
        exact (isZeroDiag_def K).mp hD j
      · have hgt : Tlm < Acost s j := lt_of_not_ge fun hle ↦ hj ⟨Finset.mem_univ j, hjs, hle⟩
        exact isWithinDuration_iff.mp hW s j hgt
    rw [hrow]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjs : j ≠ s := (Finset.mem_filter.mp hj).2.1
    have hj0 : blockedCol {s} j 0 = 0 := by simp [hjs]
    calc
      K s j ≤ ∑ i, K i j := Finset.single_le_sum (fun i _ ↦ hnonneg i j) (Finset.mem_univ s)
      _ ≤ (X j 0 - 1) * Y j 0 :=
        (isCapacityFeasible_iff_inflow_le_spare hJ hD hScons).mp hCap j hj0
  · intro hle
    rcases (hY s).eq_or_lt with hYs0 | hYs_pos
    · refine ⟨0, ?_⟩
      rw [mem_durationFeasibleSet_iff, isEvacuationFeasible_def]
      have hDS0 : IsZeroDiag (0 : Matrix (Fin n) (Fin n) ℝ) ∧
          IsStatusConsistent (blockedCol {s}) (0 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [isZeroDiag_and_isStatusConsistent_iff hJ]
        simp
      refine ⟨⟨?_, ?_, hDS0.1, hDS0.2⟩, by simp⟩
      · rw [isFlowConserved_iff_row_sum]
        intro i
        by_cases his : i = s <;> simp [his, ← hYs0]
      · rw [isCapacityFeasible_iff_inflow_le_spare hJ hDS0.1 hDS0.2]
        intro j _
        simpa using hspare j
    · have hSpos : 0 < S := lt_of_lt_of_le hYs_pos hle
      let K : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j ↦ if i = s ∧ j ∈ C then Y s 0 * ((X j 0 - 1) * Y j 0) / S else 0
      refine ⟨K, ?_⟩
      rw [mem_durationFeasibleSet_iff, isEvacuationFeasible_def]
      have hDS : IsZeroDiag K ∧ IsStatusConsistent (blockedCol {s}) K := by
        rw [isZeroDiag_and_isStatusConsistent_iff hJ]
        refine ⟨fun i j ↦ ?_, fun i j hi0 ↦ ?_, fun i j hj1 ↦ ?_⟩
        · dsimp [K]; split_ifs
          · exact div_nonneg (mul_nonneg (hY s) (hspare j)) hSpos.le
          · exact le_rfl
        · have his : i ≠ s := by rintro rfl; simp at hi0
          simp [K, his]
        · rcases eq_or_ne j s with rfl | hne
          · have hsC : j ∉ C := fun hm ↦ (Finset.mem_filter.mp hm).2.1 rfl
            simp [K, hsC]
          · simp [hne] at hj1
      refine ⟨⟨?_, ?_, hDS.1, hDS.2⟩, ?_⟩
      · rw [isFlowConserved_iff_row_sum]
        intro i
        by_cases his : i = s
        · subst his
          have h1 : (∑ j, K i j) = ∑ j ∈ C, K i j := by
            symm
            exact Finset.sum_subset (Finset.subset_univ C) fun j _ hj ↦ by simp [K, hj]
          have hsum' : (∑ j, K i j) = (Y i 0 / S) * ∑ j ∈ C, (X j 0 - 1) * Y j 0 := by
            rw [h1, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [K, Matrix.of_apply, true_and, hj, ↓reduceIte]; ring
          rw [hsum']
          change (Y i 0 / S) * S = blockedCol {i} i 0 * Y i 0
          rw [blockedCol_apply, ite_eq_left (Finset.mem_singleton_self i), one_mul,
            div_mul_cancel₀ _ hSpos.ne']
        · simp [K, his]
      · rw [isCapacityFeasible_iff_inflow_le_spare hJ hDS.1 hDS.2]
        intro j _
        by_cases hjC : j ∈ C
        · have hcol : (∑ i, K i j) = Y s 0 * ((X j 0 - 1) * Y j 0) / S := by
            rw [Finset.sum_eq_single s]
            · simp [K, hjC]
            · intro i _ his; simp [K, his]
            · intro hs; exact absurd (Finset.mem_univ s) hs
          have hfrac : Y s 0 / S ≤ 1 := (div_le_one hSpos).mpr hle
          have hrew : Y s 0 * ((X j 0 - 1) * Y j 0) / S = (Y s 0 / S) * ((X j 0 - 1) * Y j 0) :=
            by ring
          rw [hcol, hrew]; nlinarith [hspare j]
        · rw [Finset.sum_eq_zero fun i _ ↦ by simp [K, hjC]]; exact hspare j
      · rw [isWithinDuration_iff]
        intro i j hij
        by_cases his : i = s
        · subst his
          have hjC : j ∉ C := fun hm ↦ not_lt_of_ge (Finset.mem_filter.mp hm).2.2 hij
          simp [K, hjC]
        · simp [K, his]

/-- Single-origin row-sum reduction of `sumAK`: when `Jhat = blockedCol {s}` and `K` satisfies
Constraints (3) and (4), `sumAK Acost K = ∑ j with j ≠ s, Acost s j * K s j`. -/
theorem sumAK_eq_row_sum_of_singleton_blocked {n : ℕ} (s : Fin n)
    (Acost : Matrix (Fin n) (Fin n) ℝ) {K : Matrix (Fin n) (Fin n) ℝ} (hD : IsZeroDiag K)
    (hS : IsStatusConsistent (blockedCol {s}) K) :
    sumAK Acost K = ∑ j with j ≠ s, Acost s j * K s j := by
  rw [sumAK_eq_blocked_sum (isBinaryCol_blockedCol {s}) hD hS]
  have hB : (Finset.univ.filter fun i : Fin n ↦ blockedCol {s} i 0 = 1) = {s} := by
    ext i
    by_cases his : i = s <;> simp [his]
  have hN : (Finset.univ.filter fun j : Fin n ↦ blockedCol {s} j 0 = 0) =
      Finset.univ.filter (· ≠ s) := by
    ext j
    by_cases hjs : j = s <;> simp [hjs]
  rw [hB, hN, Finset.sum_singleton]

/-- Entrywise evaluation of `sumAK Acost` on a single-entry matrix `Matrix.single s t v`. -/
theorem sumAK_single {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (s t : Fin n) (v : ℝ) :
    sumAK Acost (Matrix.single s t v) = Acost s t * v := by
  rw [sumAK_eq_sum, Finset.sum_eq_single s]
  · rw [Finset.sum_eq_single t]
    · simp
    · intro j _ hjt
      simp [hjt.symm]
    · intro ht
      exact absurd (Finset.mem_univ t) ht
  · intro i _ his
    exact Finset.sum_eq_zero fun j _ ↦ by simp [his.symm]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Single-origin cheapest-neighbor lower bound: if station `s` is disrupted and `t` minimizes
`Acost s j` across all `j ≠ s`, then every feasible `K` satisfies
`Acost s t * Y s 0 ≤ sumAK Acost K`. -/
theorem sumAK_ge_of_cheapest_target {n : ℕ} {s t : Fin n}
    {Y X : Matrix (Fin n) (Fin 1) ℝ} {Acost K : Matrix (Fin n) (Fin n) ℝ}
    (hmin : ∀ j, j ≠ s → Acost s t ≤ Acost s j)
    (hK : K ∈ evacuationFeasibleSet (blockedCol {s}) Y X) :
    Acost s t * Y s 0 ≤ sumAK Acost K := by
  rcases (isEvacuationFeasible_def (blockedCol {s}) Y X K).mp
    ((mem_evacuationFeasibleSet_iff (blockedCol {s}) Y X K).mp hK) with ⟨hF, _, hD, hS⟩
  have hJ : IsBinaryCol (blockedCol {s}) := isBinaryCol_blockedCol {s}
  have hnonneg : ∀ j, 0 ≤ K s j := fun j ↦ apply_nonneg_of_status hJ hD hS s j
  have hsum : (∑ j with j ≠ s, K s j) = Y s 0 := by
    have hN : (Finset.univ.filter fun j : Fin n ↦ blockedCol {s} j 0 = 0) =
        Finset.univ.filter (· ≠ s) := by
      ext j
      by_cases hjs : j = s <;> simp [hjs]
    rw [← hN]
    exact sum_normal_eq_of_blocked hJ hF hD hS (by simp)
  rw [sumAK_eq_row_sum_of_singleton_blocked s Acost hD hS, ← hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj ↦
    mul_le_mul_of_nonneg_right (hmin j (Finset.mem_filter.mp hj).2) (hnonneg j)

/-- Single-target cheapest-neighbor optimality: when a single station `s` is disrupted and a lowest-
cost normal station `t ≠ s` (`∀ j ≠ s, Acost s t ≤ Acost s j`) has sufficient spare capacity
`Y s 0 ≤ (X t 0 - 1) * Y t 0`, routing all `Y s 0` passengers to `t` via `Matrix.single s t (Y s 0)`
is feasible and globally optimal for every `0 < ε`. -/
theorem isEvacuationOptimal_single_cheapest {n : ℕ} {s t : Fin n} (hst : t ≠ s)
    {Y X : Matrix (Fin n) (Fin 1) ℝ} {Acost : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hY : ∀ j, 0 ≤ Y j 0) (hX : ∀ j, 1 ≤ X j 0) (hcap : Y s 0 ≤ (X t 0 - 1) * Y t 0)
    (hmin : ∀ j, j ≠ s → Acost s t ≤ Acost s j) (hε : 0 < ε) :
    Matrix.single s t (Y s 0) ∈ evacuationFeasibleSet (blockedCol {s}) Y X ∧
      IsEvacuationOptimal (blockedCol {s}) Y X Acost ε (Matrix.single s t (Y s 0)) ∧
      sumAK Acost (Matrix.single s t (Y s 0)) = Acost s t * Y s 0 := by
  let K₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.single s t (Y s 0)
  have hJ : IsBinaryCol (blockedCol {s}) := isBinaryCol_blockedCol {s}
  have hspare : ∀ j, 0 ≤ (X j 0 - 1) * Y j 0 := fun j ↦
    mul_nonneg (sub_nonneg.mpr (hX j)) (hY j)
  have hDS : IsZeroDiag K₀ ∧ IsStatusConsistent (blockedCol {s}) K₀ := by
    rw [isZeroDiag_and_isStatusConsistent_iff hJ]
    refine ⟨fun i j ↦ ?_, fun i j hi0 ↦ ?_, fun i j hj1 ↦ ?_⟩
    · simp only [K₀, Matrix.single_apply]; split_ifs
      · exact hY s
      · exact le_rfl
    · have his : s ≠ i := by rintro rfl; simp at hi0
      exact Matrix.single_apply_of_row_ne his t j (Y s 0)
    · rcases eq_or_ne j s with rfl | hne
      · exact Matrix.single_apply_of_col_ne j i hst (Y j 0)
      · simp [hne] at hj1
  have hF : IsFlowConserved (blockedCol {s}) Y K₀ := by
    rw [isFlowConserved_iff_row_sum]
    intro i
    by_cases his : i = s
    · subst his
      rw [Finset.sum_eq_single t]
      · simp [K₀]
      · intro j _ hjt; exact Matrix.single_apply_of_col_ne i i hjt.symm (Y i 0)
      · intro ht; exact absurd (Finset.mem_univ t) ht
    · rw [Finset.sum_eq_zero fun j _ ↦ Matrix.single_apply_of_row_ne (Ne.symm his) t j (Y s 0)]
      simp [his]
  have hCap : IsCapacityFeasible (blockedCol {s}) Y X K₀ := by
    rw [isCapacityFeasible_iff_inflow_le_spare hJ hDS.1 hDS.2]
    intro j _
    by_cases hjt : j = t
    · subst hjt
      rw [Finset.sum_eq_single s]
      · simpa [K₀] using hcap
      · intro i _ his; exact Matrix.single_apply_of_row_ne his.symm j j (Y s 0)
      · intro hs; exact absurd (Finset.mem_univ s) hs
    · rw [Finset.sum_eq_zero fun i _ ↦ Matrix.single_apply_of_col_ne s i (Ne.symm hjt) (Y s 0)]
      exact hspare j
  have hmem : K₀ ∈ evacuationFeasibleSet (blockedCol {s}) Y X :=
    (mem_evacuationFeasibleSet_iff _ _ _ _).mpr
      ((isEvacuationFeasible_def _ _ _ _).mpr ⟨hF, hCap, hDS.1, hDS.2⟩)
  have hmin_sum : IsMinOn (sumAK Acost) (evacuationFeasibleSet (blockedCol {s}) Y X) K₀ := by
    rw [isMinOn_iff]; intro K hK; rw [sumAK_single]; exact sumAK_ge_of_cheapest_target hmin hK
  exact ⟨hmem, (isEvacuationOptimal_iff_isMinOn_sumAK_of_mem hJ hY hε hmem).mpr hmin_sum,
    sumAK_single Acost s t (Y s 0)⟩

/-- Two-tier partitioned greedy saturation optimality (explaining the neighbor-saturation behavior
in Section V-B, line 521): when station `s` is disrupted (`Jhat = blockedCol {s}`), `S` (`s ∉ S`)
is a set of first-tier stations with `∀ j ∈ S, Acost s j ≤ Acost s t`, and `t ∉ insert s S`
minimizes `Acost s j` over remaining stations `j ∉ insert s S`, any feasible matrix `Kstar` that
saturates every station in `S` (`Kstar s j = (X j 0 - 1) * Y j 0`) and routes all remaining flow to
`t` minimizes `sumAK Acost` and `evacuationObj Acost ε` globally over `evacuationFeasibleSet`. -/
theorem isEvacuationOptimal_of_saturates_cheaper_set {n : ℕ} {s : Fin n} {S : Finset (Fin n)}
    (hsS : s ∉ S) {t : Fin n} (ht : t ∉ insert s S)
    {Y X : Matrix (Fin n) (Fin 1) ℝ} {Acost : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hY : ∀ j, 0 ≤ Y j 0) (hε : 0 < ε)
    (hS_le : ∀ j ∈ S, Acost s j ≤ Acost s t)
    (ht_min : ∀ j, j ∉ insert s S → Acost s t ≤ Acost s j)
    {Kstar : Matrix (Fin n) (Fin n) ℝ}
    (hKstar : Kstar ∈ evacuationFeasibleSet (blockedCol {s}) Y X)
    (hsat : ∀ j ∈ S, Kstar s j = (X j 0 - 1) * Y j 0)
    (hsupp : ∀ j, j ∉ insert t (insert s S) → Kstar s j = 0) :
    IsMinOn (sumAK Acost) (evacuationFeasibleSet (blockedCol {s}) Y X) Kstar ∧
      IsEvacuationOptimal (blockedCol {s}) Y X Acost ε Kstar := by
  have hJ : IsBinaryCol (blockedCol {s}) := isBinaryCol_blockedCol {s}
  have hmin_sum : IsMinOn (sumAK Acost) (evacuationFeasibleSet (blockedCol {s}) Y X) Kstar := by
    rw [isMinOn_iff]
    intro K hK
    rcases (isEvacuationFeasible_def _ _ _ _).mp
      ((mem_evacuationFeasibleSet_iff _ _ _ _).mp hKstar) with ⟨hF_st, _, hD_st, hS_st⟩
    rcases (isEvacuationFeasible_def _ _ _ _).mp
      ((mem_evacuationFeasibleSet_iff _ _ _ _).mp hK) with ⟨hF, hCap, hD, hScons⟩
    set N : Finset (Fin n) := Finset.univ.filter (· ≠ s)
    set R : Finset (Fin n) := N \ S
    have hSN : S ⊆ N := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hjs ↦ hsS (hjs ▸ hj)⟩
    have hmem_R : ∀ j, j ∈ R ↔ j ∉ insert s S := fun j ↦ by
      simp [R, N, Finset.mem_sdiff, Finset.mem_insert, not_or]
    have htR : t ∈ R := (hmem_R t).mpr ht
    have hN_eq : (Finset.univ.filter fun j : Fin n ↦ blockedCol {s} j 0 = 0) = N := by
      ext j
      by_cases hjs : j = s <;> simp [N, hjs]
    have hsum_st : (∑ j ∈ S, Kstar s j) + Kstar s t = Y s 0 := by
      have htot := sum_normal_eq_of_blocked hJ hF_st hD_st hS_st (i := s) (by simp)
      rw [hN_eq, ← Finset.sum_sdiff hSN] at htot
      have hR_st : (∑ j ∈ R, Kstar s j) = Kstar s t := by
        rw [Finset.sum_eq_single t]
        · intro j hjR hjt
          exact hsupp j (by simp [Finset.mem_insert, hjt, (hmem_R j).mp hjR])
        · intro ht_not
          exact absurd htR ht_not
      linarith
    have hsum_K : (∑ j ∈ S, K s j) + (∑ j ∈ R, K s j) = Y s 0 := by
      have htot := sum_normal_eq_of_blocked hJ hF hD hScons (i := s) (by simp)
      rw [hN_eq, ← Finset.sum_sdiff hSN] at htot
      linarith
    have hcost_st :
        sumAK Acost Kstar = (∑ j ∈ S, Acost s j * Kstar s j) + Acost s t * Kstar s t := by
      rw [sumAK_eq_row_sum_of_singleton_blocked s Acost hD_st hS_st, ← Finset.sum_sdiff hSN]
      have hR_cost : (∑ j ∈ R, Acost s j * Kstar s j) = Acost s t * Kstar s t := by
        rw [Finset.sum_eq_single t]
        · intro j hjR hjt
          rw [hsupp j (by simp [Finset.mem_insert, hjt, (hmem_R j).mp hjR]), mul_zero]
        · intro ht_not
          exact absurd htR ht_not
      linarith
    have hcost_K :
        (∑ j ∈ S, Acost s j * K s j) + Acost s t * (∑ j ∈ R, K s j) ≤ sumAK Acost K := by
      rw [sumAK_eq_row_sum_of_singleton_blocked s Acost hD hScons, ← Finset.sum_sdiff hSN]
      have hR_le : Acost s t * (∑ j ∈ R, K s j) ≤ ∑ j ∈ R, Acost s j * K s j := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hjR ↦ ?_
        exact mul_le_mul_of_nonneg_right (ht_min j ((hmem_R j).mp hjR))
          (apply_nonneg_of_status hJ hD hScons s j)
      linarith
    have hdiff_nonneg :
        0 ≤ ∑ j ∈ S, (Acost s t - Acost s j) * (Kstar s j - K s j) := by
      refine Finset.sum_nonneg fun j hjS ↦ ?_
      have hjs : j ≠ s := fun h ↦ hsS (h ▸ hjS)
      have hj0 : blockedCol {s} j 0 = 0 := by simp [hjs]
      have hKj_le : K s j ≤ Kstar s j := by
        rw [hsat j hjS]
        calc
          K s j ≤ ∑ i, K i j := Finset.single_le_sum
            (fun i _ ↦ apply_nonneg_of_status hJ hD hScons i j) (Finset.mem_univ s)
          _ ≤ (X j 0 - 1) * Y j 0 :=
            (isCapacityFeasible_iff_inflow_le_spare hJ hD hScons).mp hCap j hj0
      exact mul_nonneg (sub_nonneg.mpr (hS_le j hjS)) (sub_nonneg.mpr hKj_le)
    have halg :
        ((∑ j ∈ S, Acost s j * K s j) + Acost s t * (∑ j ∈ R, K s j)) -
          ((∑ j ∈ S, Acost s j * Kstar s j) + Acost s t * Kstar s t) =
          ∑ j ∈ S, (Acost s t - Acost s j) * (Kstar s j - K s j) := by
      have hbal : ∑ j ∈ R, K s j - Kstar s t = ∑ j ∈ S, (Kstar s j - K s j) := by
        rw [Finset.sum_sub_distrib]
        linarith
      have h1 :
          ∑ j ∈ S, (Acost s t - Acost s j) * (Kstar s j - K s j) =
            Acost s t * (∑ j ∈ S, (Kstar s j - K s j)) -
              ((∑ j ∈ S, Acost s j * Kstar s j) - (∑ j ∈ S, Acost s j * K s j)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [h1, ← hbal]
      ring
    linarith
  exact ⟨hmin_sum, (isEvacuationOptimal_iff_isMinOn_sumAK_of_mem hJ hY hε hKstar).mpr hmin_sum⟩

/-- Explicit two-tier greedy passenger evacuation matrix saturating every first-tier candidate
station `j ∈ S` at spare capacity `(X j 0 - 1) * Y j 0` and routing the residual demand
`Y s 0 - ∑ k ∈ S, (X k 0 - 1) * Y k 0` to a secondary station `t`. -/
def twoTierGreedyMatrix {n : ℕ} (s : Fin n) (S : Finset (Fin n)) (t : Fin n)
    (Y X : Matrix (Fin n) (Fin 1) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = s then
      if j ∈ S then (X j 0 - 1) * Y j 0
      else if j = t then Y s 0 - ∑ k ∈ S, (X k 0 - 1) * Y k 0
      else 0
    else 0

/-- Definitional formula for `Papers.arxiv_2503_05078.twoTierGreedyMatrix`. -/
theorem twoTierGreedyMatrix_def {n : ℕ} (s : Fin n) (S : Finset (Fin n)) (t : Fin n)
    (Y X : Matrix (Fin n) (Fin 1) ℝ) :
    twoTierGreedyMatrix s S t Y X =
      Matrix.of fun i j ↦
        if i = s then
          if j ∈ S then (X j 0 - 1) * Y j 0
          else if j = t then Y s 0 - ∑ k ∈ S, (X k 0 - 1) * Y k 0
          else 0
        else 0 := by rfl

/-- Entrywise evaluation of `Papers.arxiv_2503_05078.twoTierGreedyMatrix`. -/
@[simp, grind =]
theorem twoTierGreedyMatrix_apply {n : ℕ} (s : Fin n) (S : Finset (Fin n)) (t : Fin n)
    (Y X : Matrix (Fin n) (Fin 1) ℝ) (i j : Fin n) :
    twoTierGreedyMatrix s S t Y X i j =
      if i = s then
        if j ∈ S then (X j 0 - 1) * Y j 0
        else if j = t then Y s 0 - ∑ k ∈ S, (X k 0 - 1) * Y k 0
        else 0
      else 0 := by rfl

/-- Closed-form feasibility, global optimality, and minimum travel cost of `twoTierGreedyMatrix`
when `Y s 0` exceeds the combined spare capacity of `S` (`s ∉ S`) and fits within `S ∪ {t}`
(`t ∉ insert s S`), with `∀ j ∈ S, Acost s j ≤ Acost s t` and
`∀ j ∉ insert s S, Acost s t ≤ Acost s j`. -/
theorem isEvacuationOptimal_twoTierGreedyMatrix {n : ℕ} {s : Fin n} {S : Finset (Fin n)}
    (hsS : s ∉ S) {t : Fin n} (ht : t ∉ insert s S)
    {Y X : Matrix (Fin n) (Fin 1) ℝ} {Acost : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hY : ∀ j, 0 ≤ Y j 0) (hX : ∀ j, 1 ≤ X j 0)
    (hlo : (∑ j ∈ S, (X j 0 - 1) * Y j 0) ≤ Y s 0)
    (hhi : Y s 0 ≤ (∑ j ∈ S, (X j 0 - 1) * Y j 0) + (X t 0 - 1) * Y t 0)
    (hS_le : ∀ j ∈ S, Acost s j ≤ Acost s t)
    (ht_min : ∀ j, j ∉ insert s S → Acost s t ≤ Acost s j) (hε : 0 < ε) :
    twoTierGreedyMatrix s S t Y X ∈ evacuationFeasibleSet (blockedCol {s}) Y X ∧
      IsEvacuationOptimal (blockedCol {s}) Y X Acost ε (twoTierGreedyMatrix s S t Y X) ∧
      sumAK Acost (twoTierGreedyMatrix s S t Y X) =
        (∑ j ∈ S, Acost s j * ((X j 0 - 1) * Y j 0)) +
          Acost s t * (Y s 0 - ∑ j ∈ S, (X j 0 - 1) * Y j 0) := by
  let Kstar := twoTierGreedyMatrix s S t Y X
  have hts : t ≠ s := fun h ↦ ht (Finset.mem_insert.mpr (Or.inl h))
  have htS : t ∉ S := fun h ↦ ht (Finset.mem_insert.mpr (Or.inr h))
  have hJ : IsBinaryCol (blockedCol {s}) := isBinaryCol_blockedCol {s}
  have hspare : ∀ j, 0 ≤ (X j 0 - 1) * Y j 0 := fun j ↦
    mul_nonneg (sub_nonneg.mpr (hX j)) (hY j)
  have hDS : IsZeroDiag Kstar ∧ IsStatusConsistent (blockedCol {s}) Kstar := by
    rw [isZeroDiag_and_isStatusConsistent_iff hJ]
    refine ⟨fun i j ↦ ?_, fun i j hi0 ↦ ?_, fun i j hj1 ↦ ?_⟩
    · simp only [Kstar, twoTierGreedyMatrix_apply]; split_ifs
      · exact hspare j
      · linarith
      · exact le_rfl
      · exact le_rfl
    · have his : i ≠ s := by rintro rfl; simp at hi0
      simp [Kstar, his]
    · rcases eq_or_ne j s with rfl | hne
      · simp [Kstar, hsS, hts.symm]
      · simp [hne] at hj1
  have hF : IsFlowConserved (blockedCol {s}) Y Kstar := by
    rw [isFlowConserved_iff_row_sum]
    intro i
    by_cases his : i = s
    · subst his
      have hsum : (∑ j, Kstar i j) = (∑ j ∈ insert t S, Kstar i j) := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        rw [Finset.mem_insert, not_or] at hj; simp [Kstar, hj.1, hj.2]
      have hSt_val : Kstar i t = Y i 0 - ∑ k ∈ S, (X k 0 - 1) * Y k 0 := by simp [Kstar, htS]
      have hSS_val : (∑ j ∈ S, Kstar i j) = ∑ j ∈ S, (X j 0 - 1) * Y j 0 :=
        Finset.sum_congr rfl fun j hj ↦ by simp [Kstar, hj]
      rw [hsum, Finset.sum_insert htS, hSt_val, hSS_val]; simp
    · simp [Kstar, his]
  have hCap : IsCapacityFeasible (blockedCol {s}) Y X Kstar := by
    rw [isCapacityFeasible_iff_inflow_le_spare hJ hDS.1 hDS.2]
    intro j _
    have hcol : (∑ i, Kstar i j) = Kstar s j := by
      rw [Finset.sum_eq_single s]
      · intro i _ his; simp [Kstar, his]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [hcol]
    by_cases hjS : j ∈ S
    · simp [Kstar, hjS]
    · by_cases hjt : j = t
      · subst hjt; simp only [Kstar, twoTierGreedyMatrix_apply, ↓reduceIte, hjS]; linarith
      · simp [Kstar, hjS, hjt, hspare j]
  have hmem : Kstar ∈ evacuationFeasibleSet (blockedCol {s}) Y X :=
    (mem_evacuationFeasibleSet_iff _ _ _ _).mpr
      ((isEvacuationFeasible_def _ _ _ _).mpr ⟨hF, hCap, hDS.1, hDS.2⟩)
  have hopt := isEvacuationOptimal_of_saturates_cheaper_set hsS ht hY hε hS_le ht_min hmem
    (fun j hj ↦ by simp [Kstar, hj])
    (fun j hj ↦ by
      have h1 : j ≠ t := fun h ↦ hj (Finset.mem_insert.mpr (Or.inl h))
      have h2 : j ∉ S := fun h ↦
        hj (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr h))))
      simp [Kstar, h1, h2])
  have hcost :
      sumAK Acost Kstar =
        (∑ j ∈ S, Acost s j * ((X j 0 - 1) * Y j 0)) +
          Acost s t * (Y s 0 - ∑ j ∈ S, (X j 0 - 1) * Y j 0) := by
    rw [sumAK_eq_row_sum_of_singleton_blocked s Acost hDS.1 hDS.2]
    have hsub : insert t S ⊆ Finset.univ.filter (· ≠ s) := fun j hj ↦ by
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hts⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h ↦ hsS (h ▸ hjS)⟩
    have h1 :
        (∑ j with j ≠ s, Acost s j * Kstar s j) = ∑ j ∈ insert t S, Acost s j * Kstar s j := by
      symm; refine Finset.sum_subset hsub fun j _ hj ↦ ?_
      rw [Finset.mem_insert, not_or] at hj; simp [Kstar, hj.1, hj.2]
    have hSt_val : Kstar s t = Y s 0 - ∑ k ∈ S, (X k 0 - 1) * Y k 0 := by simp [Kstar, htS]
    have hSS_val :
        (∑ j ∈ S, Acost s j * Kstar s j) = ∑ j ∈ S, Acost s j * ((X j 0 - 1) * Y j 0) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [Kstar, hj]
    rw [h1, Finset.sum_insert htS, hSt_val, hSS_val, add_comm]
  exact ⟨hmem, hopt.2, hcost⟩

/-! ### Sections IV-B & V-A: Experimental Passenger Scaling and Evaluation Metrics -/

/-- Affected passenger count `dailyAvg * (Tlm / (60 * operationHours))` during a disruption of
`Tlm` minutes over a daily railway operation window of `operationHours` hours
(`conference_101719.tex`, Section IV-B, line 441). -/
noncomputable def affectedCountFromDaily (dailyAvg operationHours Tlm : ℝ) : ℝ :=
  dailyAvg * (Tlm / (60 * operationHours))

/-- Definitional formula for `Papers.arxiv_2503_05078.affectedCountFromDaily`. -/
theorem affectedCountFromDaily_def (dailyAvg operationHours Tlm : ℝ) :
    affectedCountFromDaily dailyAvg operationHours Tlm =
      dailyAvg * (Tlm / (60 * operationHours)) := by rfl

/-- For the paper's simulation setting `operationHours = 20` and `Tlm = 30` minutes, the affected
passenger count equals `dailyAvg / (20 * 2)` (`conference_101719.tex`, Section IV-B, line 441). -/
theorem affectedCountFromDaily_thirty_twenty (dailyAvg : ℝ) :
    affectedCountFromDaily dailyAvg 20 30 = dailyAvg / (20 * 2) := by
  rw [affectedCountFromDaily_def]
  ring

/-- Station-pair Evacuated Passenger Flow (`EPF`) metric `K i j` from origin station `i` to target
station `j` (`conference_101719.tex`, Section V-A, line 458). -/
def epf {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  K i j

/-- Definitional formula for `Papers.arxiv_2503_05078.epf`. -/
theorem epf_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    epf K i j = K i j := by rfl

/-- Simp evaluation of `Papers.arxiv_2503_05078.epf`. -/
@[simp, grind =]
theorem epf_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    epf K i j = K i j := by rfl

/-- Total Evacuated Passenger Flow (`totalEPF`) across all origin-destination pairs, defined as
`sumK K` (`conference_101719.tex`, Section V-A, lines 458 & 460). -/
def totalEPF {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sumK K

/-- Definitional formula for `Papers.arxiv_2503_05078.totalEPF`. -/
theorem totalEPF_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    totalEPF K = sumK K := by rfl

/-- Under Constraint (1) (`IsFlowConserved Jhat Y K`), `totalEPF K` equals `affectedVolume Jhat Y`.
-/
theorem totalEPF_eq_affectedVolume {n : ℕ} {Jhat Y : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hF : IsFlowConserved Jhat Y K) :
    totalEPF K = affectedVolume Jhat Y := by
  rw [totalEPF_def, sumK_eq_affectedVolume hF]

/-- Station-pair Passenger Travel Time (`PTT`) metric `Acost i j` from origin `i` to destination
`j` (`conference_101719.tex`, Section V-A, line 459). -/
def ptt {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  Acost i j

/-- Definitional formula for `Papers.arxiv_2503_05078.ptt`. -/
theorem ptt_def {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ptt Acost i j = Acost i j := by rfl

/-- Simp evaluation of `Papers.arxiv_2503_05078.ptt`. -/
@[simp, grind =]
theorem ptt_apply {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ptt Acost i j = Acost i j := by rfl

/-- Average Travel Time (`ATT`) metric `sumAK Acost K / sumK K` measuring mean evacuation travel
cost per evacuated passenger (`conference_101719.tex`, Section V-A, line 460). -/
noncomputable def att {n : ℕ} (Acost K : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sumAK Acost K / sumK K

/-- Definitional formula for `Papers.arxiv_2503_05078.att`. -/
theorem att_def {n : ℕ} (Acost K : Matrix (Fin n) (Fin n) ℝ) :
    att Acost K = sumAK Acost K / sumK K := by rfl

/-- Nonnegativity of `att Acost K` for entrywise nonnegative travel costs and passenger flows. -/
theorem att_nonneg {n : ℕ} {Acost K : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ Acost i j) (hK : ∀ i j, 0 ≤ K i j) :
    0 ≤ att Acost K := by
  rw [att_def, sumAK_eq_sum, sumK_eq_sum]
  exact div_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hK i j))
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hK i j)

/-- Headline duration-resilience guarantee: for any nonnegative flow matrix `K` with positive
evacuated volume `0 < sumK K` satisfying `IsWithinDuration Acost Tlm K`, the average travel time
`att Acost K` never exceeds the disruption duration `Tlm`. -/
theorem att_le_Tlm_of_isWithinDuration {n : ℕ} {Acost K : Matrix (Fin n) (Fin n) ℝ} {Tlm : ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (hsum : 0 < sumK K) (hW : IsWithinDuration Acost Tlm K) :
    att Acost K ≤ Tlm := by
  rw [att_def, div_le_iff₀ hsum, sumAK_eq_sum, sumK_eq_sum, mul_comm Tlm, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hij : Tlm < Acost i j
  · simp [isWithinDuration_iff.mp hW i j hij]
  · rw [mul_comm (K i j) Tlm]
    exact mul_le_mul_of_nonneg_right (not_lt.mp hij) (hK i j)

/-- When `0 ≤ sumAK Acost K`, `0 < sumK K`, and `0 < ε`, the regularized objective underestimates
the exact average travel time: `evacuationObj Acost ε K ≤ att Acost K`. -/
theorem evacuationObj_le_att {n : ℕ} {Acost K : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    (hAK : 0 ≤ sumAK Acost K) (hK : 0 < sumK K) (hε : 0 < ε) :
    evacuationObj Acost ε K ≤ att Acost K := by
  rw [evacuationObj_def, att_def]
  exact div_le_div_of_nonneg_left hAK hK (by linarith)

/-- Exact regularization discrepancy identity: for `0 < sumK K` and `0 < ε`,
`att Acost K - evacuationObj Acost ε K = ε * att Acost K / (sumK K + ε)`. -/
theorem att_sub_evacuationObj_eq {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ)
    {K : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hK : 0 < sumK K) (hε : 0 < ε) :
    att Acost K - evacuationObj Acost ε K = ε * att Acost K / (sumK K + ε) := by
  have hK0 : sumK K ≠ 0 := hK.ne'
  have hKε0 : sumK K + ε ≠ 0 := (add_pos hK hε).ne'
  rw [att_def, evacuationObj_def]
  field_simp
  ring

/-- Relative error bound between `att` and `evacuationObj`: for `0 < sumK K` and `0 < ε`,
`|att Acost K - evacuationObj Acost ε K| ≤ (ε / sumK K) * |att Acost K|`. -/
theorem abs_att_sub_evacuationObj_le {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ)
    {K : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ} (hK : 0 < sumK K) (hε : 0 < ε) :
    |att Acost K - evacuationObj Acost ε K| ≤ (ε / sumK K) * |att Acost K| := by
  have hKε : 0 < sumK K + ε := add_pos hK hε
  rw [att_sub_evacuationObj_eq Acost hK hε, abs_div, abs_mul, abs_of_pos hε, abs_of_pos hKε,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg hε.le (abs_nonneg _)) hK (by linarith)

/-- Zero-regularization limit: when `sumK K ≠ 0`, `evacuationObj Acost ε K` converges to
`att Acost K` as `ε → 0`. -/
theorem tendsto_evacuationObj_nhds_zero {n : ℕ} (Acost : Matrix (Fin n) (Fin n) ℝ)
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : sumK K ≠ 0) :
    Filter.Tendsto (fun ε ↦ evacuationObj Acost ε K) (nhds 0) (nhds (att Acost K)) := by
  have h_eq : (fun ε ↦ evacuationObj Acost ε K) = fun ε ↦ sumAK Acost K / (sumK K + ε) := by
    ext ε
    exact evacuationObj_def Acost ε K
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ sumAK Acost K / (sumK K + ε)) (nhds 0)
      (nhds (sumAK Acost K / (sumK K + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add Filter.tendsto_id) (by simpa using hK)
  simpa [h_eq, att_def] using hlim

/-! ### Section V-B: Intended-Domain Greater Tokyo Multi-Station Benchmark Witnesses -/

private lemma three_le_pi : (3 : ℝ) ≤ Real.pi := by
  have h := Real.sin_le (div_nonneg Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 6))
  rw [Real.sin_pi_div_six] at h
  linarith

private lemma meridional_half_bounds {lat₁ lat₂ : ℝ}
    (hlat₁ : lat₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hlat₂ : lat₂ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    Real.sin ((lat₁ - lat₂) / 2) ^ 2 = Real.sin (|lat₁ - lat₂| / 2) ^ 2 ∧
      0 ≤ Real.sin (|lat₁ - lat₂| / 2) ∧
      Real.arcsin (Real.sin (|lat₁ - lat₂| / 2)) = |lat₁ - lat₂| / 2 := by
  have hlo : 0 ≤ |lat₁ - lat₂| / 2 := div_nonneg (abs_nonneg _) zero_le_two
  have hhi : |lat₁ - lat₂| / 2 ≤ Real.pi / 2 := by
    rw [div_le_div_iff_of_pos_right zero_lt_two, abs_le]
    exact ⟨by linarith [hlat₁.1, hlat₂.2], by linarith [hlat₁.2, hlat₂.1]⟩
  refine ⟨?_, Real.sin_nonneg_of_nonneg_of_le_pi hlo (by linarith [Real.pi_pos]),
    Real.arcsin_sin (by linarith [Real.pi_pos]) hhi⟩
  rcases le_total 0 (lat₁ - lat₂) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_div, Real.sin_neg, neg_sq]

private lemma mul_abs_sub_le_haversineDist {R lat₁ lon₁ lat₂ lon₂ : ℝ} (hR : 0 ≤ R)
    (hlat₁ : lat₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hlat₂ : lat₂ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    R * |lat₁ - lat₂| ≤ haversineDist R lat₁ lon₁ lat₂ lon₂ := by
  obtain ⟨hsin_sq, hsin_nn, harcsin⟩ := meridional_half_bounds hlat₁ hlat₂
  have hcos₁ : 0 < Real.cos lat₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hlat₁.1], hlat₁.2⟩
  have hcos₂ : 0 < Real.cos lat₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hlat₂.1], hlat₂.2⟩
  have hrad : Real.sin (|lat₁ - lat₂| / 2) ^ 2 ≤ haversineRadicand lat₁ lon₁ lat₂ lon₂ := by
    rw [← hsin_sq, haversineRadicand_def]
    linarith [mul_nonneg (mul_pos hcos₁ hcos₂).le (sq_nonneg (Real.sin ((lon₁ - lon₂) / 2)))]
  have harc : |lat₁ - lat₂| / 2 ≤
      Real.arcsin (Real.sqrt (haversineRadicand lat₁ lon₁ lat₂ lon₂)) := by
    rw [← harcsin]
    exact Real.arcsin_le_arcsin (Real.sqrt_sq hsin_nn ▸ Real.sqrt_le_sqrt hrad)
  rw [haversineDist_def]; nlinarith

private lemma haversineDist_eq_mul_abs_sub_of_lon_eq {R lat₁ lat₂ lon : ℝ}
    (hlat₁ : lat₁ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hlat₂ : lat₂ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    haversineDist R lat₁ lon lat₂ lon = R * |lat₁ - lat₂| := by
  obtain ⟨hsin_sq, hsin_nn, harcsin⟩ := meridional_half_bounds hlat₁ hlat₂
  have hrad : haversineRadicand lat₁ lon lat₂ lon = Real.sin (|lat₁ - lat₂| / 2) ^ 2 := by
    rw [haversineRadicand_def, sub_self, zero_div, Real.sin_zero, sq (0 : ℝ), mul_zero, mul_zero,
      add_zero, hsin_sq]
  rw [haversineDist_def, hrad, Real.sqrt_sq hsin_nn, harcsin]; ring

private lemma isSymm_fusedCostRaw {n : ℕ} {Acon Ttrain Adis : Matrix (Fin n) (Fin n) ℝ} (s : ℝ)
    (hAcon : Acon.IsSymm) (hT : Ttrain.IsSymm) (hD : Adis.IsSymm) :
    (fusedCostRaw Acon Ttrain Adis s).IsSymm := by
  ext i j
  simp [Matrix.IsSymm.apply hAcon i j, Matrix.IsSymm.apply hT i j, Matrix.IsSymm.apply hD i j]

private noncomputable def tokyoLat : Fin 4 → ℝ :=
  ![6228 / 10000, 6229 / 10000, 6223 / 10000, 6226 / 10000]

private noncomputable def tokyoLon : Fin 4 → ℝ :=
  ![24394 / 10000, 24382 / 10000, 24383 / 10000, 24383 / 10000]

private lemma tokyoLat_mem_Ioo (i : Fin 4) :
    tokyoLat i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hpi := three_le_pi
  fin_cases i <;> rw [Set.mem_Ioo] <;>
    exact ⟨by norm_num [tokyoLat]; linarith, by norm_num [tokyoLat]; linarith⟩

private lemma tokyoLon_mem_Ioc (i : Fin 4) : tokyoLon i ∈ Set.Ioc (-Real.pi) Real.pi := by
  have hpi := three_le_pi
  fin_cases i <;> rw [Set.mem_Ioc] <;>
    exact ⟨by norm_num [tokyoLon]; linarith, by norm_num [tokyoLon]; linarith⟩

private lemma tokyoCoords_injective : Function.Injective (fun i ↦ (tokyoLat i, tokyoLon i)) := by
  intro i j hij
  have h1 : tokyoLat i = tokyoLat j := congrArg Prod.fst hij
  have h2 : tokyoLon i = tokyoLon j := congrArg Prod.snd hij
  fin_cases i <;> fin_cases j <;> simp [tokyoLat, tokyoLon] at h1 h2 ⊢

private lemma tokyoWalkTime_ge (i j : Fin 4) :
    earthRadiusKm * |tokyoLat i - tokyoLat j| / defaultWalkSpeedKmPerMin ≤
      distMatrix earthRadiusKm tokyoLat tokyoLon i j / defaultWalkSpeedKmPerMin := by
  rw [distMatrix_apply]
  exact div_le_div_of_nonneg_right
    (mul_abs_sub_le_haversineDist earthRadiusKm_pos.le (tokyoLat_mem_Ioo i) (tokyoLat_mem_Ioo j))
    defaultWalkSpeedKmPerMin_pos.le

/-- Concrete `4`-station Greater Tokyo railway hub witness (`0`: Tokyo, `1`: Shinjuku, `2`:
Shibuya, `3`: Meiji-Jingumae/Harajuku) using approximate WGS84 radian coordinates in
`(-π / 2, π / 2) × (-π, π]`, `earthRadiusKm = 6371`, `defaultWalkSpeedKmPerMin = 5 / 60`,
`Tlm = 30` minutes, `ε = defaultEpsilon`, capacity ratio `1.5`, and actual disrupted passenger
counts (`33488`, `81639`, `67609`) from Section V-B (Table I, line 483):
1. All station coordinates are distinct and every off-diagonal Haversine distance is strictly
   positive;
2. The fused travel cost matrix `Acost` is symmetric and entrywise nonnegative;
3. Under a Shibuya disruption (`Jhat = blockedCol {2}`), there exists a provably globally optimal
   evacuation matrix `Kstar ∈ durationFeasibleSet Jhat Y X Acost 30` saturating the rail-linked
   neighbor Shinjuku (`Kstar 2 1 = (X 1 0 - 1) * Y 1 0`) and routing residual flow by pedestrian
   evacuation to Meiji-Jingumae (`22.9356 ≤ 30` minutes), with `0 < sumK Kstar`,
   `0 < att Acost Kstar`, and `att Acost Kstar ≤ 30`. -/
theorem exists_greaterTokyo_hub_evacuation_witness :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj)
      (lat lon : Fin 4 → ℝ) (Ttrain : Matrix (Fin 4) (Fin 4) ℝ)
      (Jhat Y X : Matrix (Fin 4) (Fin 1) ℝ) (Kstar : Matrix (Fin 4) (Fin 4) ℝ),
      let Acost := fusedCostRaw (connMatrix G) Ttrain
        (distMatrix earthRadiusKm lat lon) defaultWalkSpeedKmPerMin
      (∀ i, lat i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      (∀ i, lon i ∈ Set.Ioc (-Real.pi) Real.pi) ∧
      Function.Injective (fun i ↦ (lat i, lon i)) ∧
      (∀ i j, i ≠ j → 0 < distMatrix earthRadiusKm lat lon i j) ∧
      G.Adj 0 1 ∧ G.Adj 1 2 ∧ (∀ i j, Ttrain i j = 2) ∧
      X = colOfVec (fun _ ↦ 1.5) ∧ (∀ i, 0 < Y i 0) ∧
      Jhat = blockedCol {2} ∧
      Acost.IsSymm ∧ (∀ i j, 0 ≤ Acost i j) ∧
      Kstar ∈ durationFeasibleSet Jhat Y X Acost 30 ∧
      IsEvacuationOptimal Jhat Y X Acost defaultEpsilon Kstar ∧
      Kstar 2 1 = (X 1 0 - 1) * Y 1 0 ∧
      0 < sumK Kstar ∧ 0 < att Acost Kstar ∧ att Acost Kstar ≤ 30 := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
      symm := ⟨by intro i j h; omega⟩
      loopless := ⟨by intro i h; omega⟩ }
  let Ttrain : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun _ _ ↦ 2
  let Jhat : Matrix (Fin 4) (Fin 1) ℝ := blockedCol {2}
  let Y : Matrix (Fin 4) (Fin 1) ℝ := colOfVec ![33488, 81639, 67609, 60000]
  let X : Matrix (Fin 4) (Fin 1) ℝ := colOfVec fun _ ↦ 1.5
  let Kstar : Matrix (Fin 4) (Fin 4) ℝ := twoTierGreedyMatrix 2 {1} 3 Y X
  let Acost : Matrix (Fin 4) (Fin 4) ℝ :=
    fusedCostRaw (connMatrix G) Ttrain (distMatrix earthRadiusKm tokyoLat tokyoLon)
      defaultWalkSpeedKmPerMin
  have hdist_pos : ∀ i j, i ≠ j → 0 < distMatrix earthRadiusKm tokyoLat tokyoLon i j :=
    fun i j hij ↦ distMatrix_pos_of_ne earthRadiusKm_pos (tokyoLat_mem_Ioo i) (tokyoLat_mem_Ioo j)
      (tokyoLon_mem_Ioc i) (tokyoLon_mem_Ioc j) (tokyoCoords_injective.ne hij)
  have hAcost_symm : Acost.IsSymm :=
    isSymm_fusedCostRaw defaultWalkSpeedKmPerMin (isSymm_connMatrix G) (by ext i j; rfl)
      (isSymm_distMatrix earthRadiusKm tokyoLat tokyoLon)
  have hAcost_nonneg : ∀ i j, 0 ≤ Acost i j :=
    fusedCostRaw_connMatrix_nonneg G defaultWalkSpeedKmPerMin_pos (fun _ _ ↦ by norm_num [Ttrain])
      (distMatrix_nonneg earthRadiusKm_pos.le tokyoLat tokyoLon)
  have hcost21 : Acost 2 1 = 2 :=
    fusedCostRaw_connMatrix_of_adj Ttrain _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hcost23 : Acost 2 3 = 114678 / 5000 := by
    have h1 : Acost 2 3 =
        distMatrix earthRadiusKm tokyoLat tokyoLon 2 3 / defaultWalkSpeedKmPerMin :=
      fusedCostRaw_connMatrix_of_not_adj Ttrain _ _ (by decide)
    have hlon23 : tokyoLon 2 = tokyoLon 3 := rfl
    have hd23 : distMatrix earthRadiusKm tokyoLat tokyoLon 2 3 = 19113 / 10000 := by
      rw [distMatrix_apply, hlon23,
        haversineDist_eq_mul_abs_sub_of_lon_eq (tokyoLat_mem_Ioo 2) (tokyoLat_mem_Ioo 3),
        earthRadiusKm_def]
      norm_num [tokyoLat]
    rw [h1, hd23, defaultWalkSpeedKmPerMin_def]
    norm_num
  have hcost20 : 30 < Acost 2 0 := by
    have h1 : Acost 2 0 =
        distMatrix earthRadiusKm tokyoLat tokyoLon 2 0 / defaultWalkSpeedKmPerMin :=
      fusedCostRaw_connMatrix_of_not_adj Ttrain _ _ (by decide)
    have h2 := tokyoWalkTime_ge 2 0
    have h3 : (30 : ℝ) <
        earthRadiusKm * |tokyoLat 2 - tokyoLat 0| / defaultWalkSpeedKmPerMin := by
      norm_num [earthRadiusKm_def, defaultWalkSpeedKmPerMin_def, tokyoLat]
    linarith
  have hY_pos : ∀ i, 0 < Y i 0 := by intro i; fin_cases i <;> norm_num [Y]
  have hopt_pack := isEvacuationOptimal_twoTierGreedyMatrix (s := (2 : Fin 4))
    (S := ({1} : Finset (Fin 4))) (t := (3 : Fin 4)) (Y := Y) (X := X) (Acost := Acost)
    (ε := defaultEpsilon) (by decide) (by decide) (fun i ↦ (hY_pos i).le)
    (fun _ ↦ by norm_num [X]) (by norm_num [Y, X]) (by norm_num [Y, X])
    (by
      intro j hj
      rcases Finset.mem_singleton.mp hj with rfl
      rw [hcost21, hcost23]; norm_num)
    (by
      intro j hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · linarith
      · exact absurd (by decide) hj
      · exact absurd (by decide) hj
      · exact le_rfl)
    defaultEpsilon_pos
  have hdur : IsWithinDuration Acost 30 Kstar := by
    rw [isWithinDuration_iff]
    intro i j hij
    by_cases hi2 : i = 2
    · subst hi2
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
      · simp [Kstar]
      · linarith
      · simp [Kstar]
      · linarith
    · simp [Kstar, hi2]
  have hmem_dur : Kstar ∈ durationFeasibleSet Jhat Y X Acost 30 :=
    (mem_durationFeasibleSet_iff _ _ _ _ _ _).mpr
      ⟨(mem_evacuationFeasibleSet_iff _ _ _ _).mp hopt_pack.1, hdur⟩
  rcases (isEvacuationFeasible_def _ _ _ _).mp
    ((mem_evacuationFeasibleSet_iff _ _ _ _).mp hopt_pack.1) with ⟨hFK, _, hDK, hSK⟩
  have hsumK : sumK Kstar = 67609 := by
    rw [sumK_eq_affectedVolume hFK, affectedVolume_def]
    norm_num [Fin.sum_univ_four, Jhat, Y]
  have hsumK_pos : 0 < sumK Kstar := by linarith
  have hatt_pos : 0 < att Acost Kstar := by
    rw [att_def]
    refine div_pos ?_ hsumK_pos
    change 0 < sumAK Acost (twoTierGreedyMatrix 2 {1} 3 Y X)
    rw [hopt_pack.2.2, Finset.sum_singleton, hcost21, hcost23]
    norm_num [Y, X]
  have hatt_le : att Acost Kstar ≤ 30 :=
    att_le_Tlm_of_isWithinDuration
      (apply_nonneg_of_status (isBinaryCol_blockedCol {2}) hDK hSK) hsumK_pos hdur
  exact ⟨G, inferInstance, tokyoLat, tokyoLon, Ttrain, Jhat, Y, X, Kstar, tokyoLat_mem_Ioo,
    tokyoLon_mem_Ioc, tokyoCoords_injective, hdist_pos, Or.inl ⟨rfl, rfl⟩,
    Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun _ _ ↦ rfl, rfl, hY_pos, rfl, hAcost_symm,
    hAcost_nonneg, hmem_dur, hopt_pack.2.1, by simp [Kstar], hsumK_pos, hatt_pos, hatt_le⟩

/-- Concrete multi-station disruption witness on the `4`-station Greater Tokyo network with two
simultaneously disrupted stations (`Jhat = blockedCol {0, 2}`, Tokyo and Shibuya, so at least `2`
stations are blocked simultaneously), verifying global optimality, duration feasibility within
`Tlm = 30` minutes, positive evacuated passenger flow, and `0 < att Acost Kstar ≤ 30`. -/
theorem exists_multiStation_evacuation_witness :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj)
      (lat lon : Fin 4 → ℝ) (Ttrain : Matrix (Fin 4) (Fin 4) ℝ)
      (Jhat Y X : Matrix (Fin 4) (Fin 1) ℝ) (Kstar : Matrix (Fin 4) (Fin 4) ℝ),
      let Acost := fusedCostRaw (connMatrix G) Ttrain
        (distMatrix earthRadiusKm lat lon) defaultWalkSpeedKmPerMin
      (∀ i, lat i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      (∀ i, lon i ∈ Set.Ioc (-Real.pi) Real.pi) ∧
      Function.Injective (fun i ↦ (lat i, lon i)) ∧
      2 ≤ (Finset.univ.filter fun i : Fin 4 ↦ Jhat i 0 = 1).card ∧
      X = colOfVec (fun _ ↦ 1.5) ∧ (∀ i, 0 < Y i 0) ∧
      Kstar ∈ durationFeasibleSet Jhat Y X Acost 30 ∧
      IsEvacuationOptimal Jhat Y X Acost defaultEpsilon Kstar ∧
      0 < sumK Kstar ∧ 0 < att Acost Kstar ∧ att Acost Kstar ≤ 30 := by
  let G : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
      symm := ⟨by intro i j h; omega⟩
      loopless := ⟨by intro i h; omega⟩ }
  let Ttrain : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun _ _ ↦ 2
  let Jhat : Matrix (Fin 4) (Fin 1) ℝ := blockedCol {0, 2}
  let Y : Matrix (Fin 4) (Fin 1) ℝ := colOfVec ![33488, 81639, 25000, 60000]
  let X : Matrix (Fin 4) (Fin 1) ℝ := colOfVec fun _ ↦ 1.5
  let Kstar : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 33488 else if i = 2 ∧ j = 3 then 25000 else 0
  let Acost : Matrix (Fin 4) (Fin 4) ℝ :=
    fusedCostRaw (connMatrix G) Ttrain (distMatrix earthRadiusKm tokyoLat tokyoLon)
      defaultWalkSpeedKmPerMin
  have hcard : 2 ≤ (Finset.univ.filter fun i : Fin 4 ↦ Jhat i 0 = 1).card := by
    have hflt : (Finset.univ.filter fun i : Fin 4 ↦ Jhat i 0 = 1) = {0, 2} := by
      ext i; fin_cases i <;> simp [Jhat]
    rw [hflt]; decide
  have hJ : IsBinaryCol Jhat := isBinaryCol_blockedCol {0, 2}
  have hY_pos : ∀ i, 0 < Y i 0 := by intro i; fin_cases i <;> norm_num [Y]
  have hDS : IsZeroDiag Kstar ∧ IsStatusConsistent Jhat Kstar := by
    rw [isZeroDiag_and_isStatusConsistent_iff hJ]
    refine ⟨fun i j ↦ ?_, fun i j hi0 ↦ ?_, fun i j hj1 ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [Kstar]
    · fin_cases i <;> fin_cases j <;> simp_all [Jhat, Kstar]
    · fin_cases i <;> fin_cases j <;> simp_all [Jhat, Kstar]
  have hF : IsFlowConserved Jhat Y Kstar := by
    rw [isFlowConserved_iff_row_sum]
    intro i; fin_cases i <;> norm_num [Fin.sum_univ_four, Jhat, Y, Kstar]
  have hCap : IsCapacityFeasible Jhat Y X Kstar := by
    rw [isCapacityFeasible_iff_inflow_le_spare hJ hDS.1 hDS.2]
    intro j hj0
    fin_cases j
    · simp [Jhat] at hj0
    · norm_num [Fin.sum_univ_four, Y, X, Kstar]
    · simp [Jhat] at hj0
    · norm_num [Fin.sum_univ_four, Y, X, Kstar]
  have hcost01 : Acost 0 1 = 2 :=
    fusedCostRaw_connMatrix_of_adj Ttrain _ _ (Or.inl ⟨rfl, rfl⟩)
  have hcost23 : Acost 2 3 = 2 :=
    fusedCostRaw_connMatrix_of_adj Ttrain _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hcost03 : 2 ≤ Acost 0 3 := by
    have h1 : Acost 0 3 =
        distMatrix earthRadiusKm tokyoLat tokyoLon 0 3 / defaultWalkSpeedKmPerMin :=
      fusedCostRaw_connMatrix_of_not_adj Ttrain _ _ (by decide)
    have h2 := tokyoWalkTime_ge 0 3
    have h3 : (2 : ℝ) ≤
        earthRadiusKm * |tokyoLat 0 - tokyoLat 3| / defaultWalkSpeedKmPerMin := by
      norm_num [earthRadiusKm_def, defaultWalkSpeedKmPerMin_def, tokyoLat]
    linarith
  have hcost21 : 2 ≤ Acost 2 1 := by
    have h1 : Acost 2 1 =
        distMatrix earthRadiusKm tokyoLat tokyoLon 2 1 / defaultWalkSpeedKmPerMin :=
      fusedCostRaw_connMatrix_of_not_adj Ttrain _ _ (by decide)
    have h2 := tokyoWalkTime_ge 2 1
    have h3 : (2 : ℝ) ≤
        earthRadiusKm * |tokyoLat 2 - tokyoLat 1| / defaultWalkSpeedKmPerMin := by
      norm_num [earthRadiusKm_def, defaultWalkSpeedKmPerMin_def, tokyoLat]
    linarith
  have hdur : IsWithinDuration Acost 30 Kstar := by
    rw [isWithinDuration_iff]
    intro i j hij
    by_cases h01 : i = 0 ∧ j = 1
    · rcases h01 with ⟨rfl, rfl⟩; linarith
    · by_cases h23 : i = 2 ∧ j = 3
      · rcases h23 with ⟨rfl, rfl⟩; linarith
      · simp [Kstar, h01, h23]
  have hmem_feas : Kstar ∈ evacuationFeasibleSet Jhat Y X :=
    (mem_evacuationFeasibleSet_iff _ _ _ _).mpr
      ((isEvacuationFeasible_def _ _ _ _).mpr ⟨hF, hCap, hDS.1, hDS.2⟩)
  have hmem_dur : Kstar ∈ durationFeasibleSet Jhat Y X Acost 30 :=
    (mem_durationFeasibleSet_iff _ _ _ _ _ _).mpr
      ⟨(mem_evacuationFeasibleSet_iff _ _ _ _).mp hmem_feas, hdur⟩
  have hsumAK_star : sumAK Acost Kstar = 116976 := by
    rw [sumAK_eq_sum]; norm_num [Fin.sum_univ_four, Kstar, hcost01, hcost23]
  have hmin_sum : IsMinOn (sumAK Acost) (evacuationFeasibleSet Jhat Y X) Kstar := by
    rw [isMinOn_iff]
    intro K hK
    rcases (isEvacuationFeasible_def _ _ _ _).mp
      ((mem_evacuationFeasibleSet_iff _ _ _ _).mp hK) with ⟨hFK, _, hDK, hSK⟩
    have hnn : ∀ i j, 0 ≤ K i j := apply_nonneg_of_status hJ hDK hSK
    have h2le : ∀ i, Jhat i 0 = 1 → ∀ j, Jhat j 0 = 0 → 2 * K i j ≤ Acost i j * K i j := by
      intro i hi j hj
      refine mul_le_mul_of_nonneg_right ?_ (hnn i j)
      fin_cases i <;> fin_cases j <;> dsimp only at * <;> simp [Jhat] at hi hj
      · exact hcost01.ge
      · exact hcost03
      · exact hcost21
      · exact hcost23.ge
    have htotK : sumK K = 58488 := by
      rw [sumK_eq_affectedVolume hFK, affectedVolume_def]
      norm_num [Fin.sum_univ_four, Jhat, Y]
    have hsum_blk : (∑ i with Jhat i 0 = 1, ∑ j with Jhat j 0 = 0, K i j) = 58488 := by
      have h1 := sumAK_eq_blocked_sum (Acost := Matrix.of 1) hJ hDK hSK
      have h2 : sumAK (Matrix.of 1) K = sumK K := by simp
      rw [h2, htotK] at h1
      simpa using h1.symm
    rw [hsumAK_star, sumAK_eq_blocked_sum hJ hDK hSK]
    have hcalc :
        2 * (∑ i with Jhat i 0 = 1, ∑ j with Jhat j 0 = 0, K i j) ≤
          ∑ i with Jhat i 0 = 1, ∑ j with Jhat j 0 = 0, Acost i j * K i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj ↦
        h2le i (Finset.mem_filter.mp hi).2 j (Finset.mem_filter.mp hj).2
    linarith
  have hopt : IsEvacuationOptimal Jhat Y X Acost defaultEpsilon Kstar :=
    (isEvacuationOptimal_iff_isMinOn_sumAK_of_mem hJ (fun i ↦ (hY_pos i).le) defaultEpsilon_pos
      hmem_feas).mpr hmin_sum
  have hsumK : sumK Kstar = 58488 := by
    rw [sumK_eq_affectedVolume hF, affectedVolume_def]
    norm_num [Fin.sum_univ_four, Jhat, Y]
  have hsumK_pos : 0 < sumK Kstar := by linarith
  have hatt_pos : 0 < att Acost Kstar := by rw [att_def, hsumAK_star, hsumK]; norm_num
  have hatt_le : att Acost Kstar ≤ 30 :=
    att_le_Tlm_of_isWithinDuration (apply_nonneg_of_status hJ hDS.1 hDS.2) hsumK_pos hdur
  exact ⟨G, inferInstance, tokyoLat, tokyoLon, Ttrain, Jhat, Y, X, Kstar, tokyoLat_mem_Ioo,
    tokyoLon_mem_Ioc, tokyoCoords_injective, hcard, rfl, hY_pos, hmem_dur, hopt, hsumK_pos,
    hatt_pos, hatt_le⟩

end Papers.arxiv_2503_05078

end
