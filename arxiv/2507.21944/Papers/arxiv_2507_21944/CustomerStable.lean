module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Concepción Domínguez, Juan de Dios
   Jaime-Alcántara, "Stable formulations for the Capacitated Facility Location Problem with
   Customer Preferences", arXiv:2507.21944 (arXiv:2507.21944v1),
   https://arxiv.org/abs/2507.21944. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21944.Defs
public import PaperLib.Optimization.IntegerProgramming.RowPartitionTU

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Customer Stable Formulations for the CFLCP

Formalizes Section 4 (and the root LP relaxation comparison in Section 7.1) of Domínguez and
Jaime-Alcántara (`arXiv:2507.21944v1`):
- Model `(CFLCP)_CS` (`IsCFLCPCSRelaxedFeasible`, `IsCFLCPCSFeasible`) and Proposition 1
  (`isCFLCPCSFeasible_iff_isCustomerStableSol`, `IsCFLCPCSFeasible.isCustomerStableSol`).
- Table 2 (`table2Costs`, `table2PrefMat`, `table2Pref`, `table2CSWitnessY`, `table2CSWitnessX`,
  `table2IntOptAssign`) and Proposition 2 (`table2_cs_int_obj_ge_19`, `table2_cs_relaxed_obj_ge`,
  `table2_cs_integrality_gap`).
- Reduced model `(CFLCP)_CS^R` (`IsCFLCPCSRRelaxedFeasible`, `IsCFLCPCSRFeasible`,
  `table2IntOptU`, `table2IntOpt_csr_feasible`), stability equivalence
  (`exists_isCFLCPCSRFeasible_iff_isCustomerStableSol`, `IsCFLCPCSRFeasible.isCustomerStableSol`),
  Proposition 3 (`isCFLCPCSR_x_relaxation_integral`, `exists_isCFLCPCSRFeasible_le_of_relaxed`),
  and full LP relaxation comparison (`IsCFLCPCSFullRelaxedFeasible`,
  `IsCFLCPCSRelaxedFeasible.isCFLCPCSFullRelaxedFeasible`, `table2CSWitness_fullRelaxed_feasible`,
  `IsCFLCPCSRFullRelaxedFeasible`, `exists_fullRelaxed_csr_of_cs`,
  `l716_csr_fullRelaxed_counterexample`).

## Source correspondence

`CFLP_with_preferences-FINAL.tex`, Section 4 (`L283-425`) and
Section 7.1 (`L716`): `\eqref{CFLCP_CS}`, Proposition 1 (`L300-305`), Table 2, Proposition 2
(`L352-357`), `\eqref{CFLCP_CSR}`, and Proposition 3
(`\label{pro: 3}`, `L384-419`).

## Formalization notes

In Section 7.1 (`CFLP_with_preferences-FINAL.tex:716`, `arXiv:2507.21944v1`), the paper remarks that
setting `u_j = (∑_i x_{ij}) / c_j` yields a one-to-one correspondence between the full continuous
linear relaxations of `(CFLCP)_CS` and `(CFLCP)_CS^R` and hence the same root LP relaxation
bound. While every full-LP-relaxed solution of `(CFLCP)_CS` indeed extends to a full-LP-relaxed
solution of `(CFLCP)_CS^R` with `(c_j : ℝ) * u_j = ∑_i x_{ij}` (`exists_fullRelaxed_csr_of_cs`),
the converse fails (`l716_csr_fullRelaxed_counterexample`): a `(CFLCP)_CS^R` full-LP-relaxed
solution satisfying `(c_j : ℝ) * u_j = ∑_i x_{ij}` can violate the `(CFLCP)_CS` preference
constraints (for any `y'`), giving a strictly smaller root LP objective (`39 / 4 < 34 / 3`).
-/

public section

namespace Papers.arxiv_2507_21944

open Optimization

/-! ### Model `(CFLCP)_CS` and Proposition 1 -/

section ModelCS

/-- Rewrites a sum over `Finset.univ.erase i` as the full sum minus the `i`-th term. -/
@[scoped simp]
lemma sum_erase_eq_sum_sub {ι G : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup G]
    (f : ι → G) (i : ι) :
    (∑ i' ∈ Finset.univ.erase i, f i') = (∑ i' : ι, f i') - f i :=
  Finset.sum_erase_eq_sub (Finset.mem_univ i)

private lemma sum_eq_card_fiber_of_assign {I J : Type*} [Fintype I] [DecidableEq J]
    {assign : I → J} {x : I → J → ℝ} (h : assignIndicator (R := ℝ) assign = x) (j : J) :
    (∑ i : I, x i j) = ((Finset.univ.filter fun i : I ↦ assign i = j).card : ℝ) := by
  rw [← h]; simp [assignIndicator_apply, Finset.sum_boole]

private lemma sum_filter_le_assignIndicator_eq_zero {I J : Type*} [Fintype J] [DecidableEq J]
    (pref : I → LinearOrder J) {assign : I → J} {x : I → J → ℝ}
    (h : assignIndicator (R := ℝ) assign = x) {i : I} {j' : J}
    (hlt : (pref i).lt j' (assign i)) :
    (let _ := pref i; ∑ j'' with j'' ≤ j', x i j'') = 0 := by
  let _ := pref i; rw [← h]
  exact Finset.sum_eq_zero fun j'' hj'' ↦ assignIndicator_apply_ne
    (ne_of_lt (lt_of_le_of_lt (Finset.mem_filter.mp hj'').2 hlt)).symm

private lemma sum_filter_le_assignIndicator_eq_one {I J : Type*} [Fintype J] [DecidableEq J]
    (pref : I → LinearOrder J) {assign : I → J} {x : I → J → ℝ}
    (h : assignIndicator (R := ℝ) assign = x) {i : I} {j : J}
    (hle : (pref i).le (assign i) j) :
    (let _ := pref i; ∑ j' with j' ≤ j, x i j') = 1 := by
  let _ := pref i; rw [← h, Finset.sum_eq_single (assign i)]
  · exact assignIndicator_apply_self assign i
  · intro j' _ hj'; exact assignIndicator_apply_ne hj'.symm
  · intro hn; exact False.elim (hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Partial linear relaxation of `(CFLCP)_CS` (`\eqref{CFLCP_CS}`). -/
def IsCFLCPCSRelaxedFeasible (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (x : I → J → ℝ) : Prop :=
  IsBinaryVec y ∧ (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i, ∑ j, x i j = 1) ∧
    (∀ j, ∑ i, x i j ≤ (c j : ℝ) * y j) ∧ (∀ i j, x i j ≤ y j) ∧
    ∀ i j, (c j : ℝ) * y j ≤
      (c j : ℝ) * (let _ := pref i; ∑ j' with j' ≤ j, x i j') + ((∑ i', x i' j) - x i j)

lemma isCFLCPCSRelaxedFeasible_def (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (x : I → J → ℝ) :
    IsCFLCPCSRelaxedFeasible c pref y x = (IsBinaryVec y ∧ (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧
      (∀ i, ∑ j, x i j = 1) ∧ (∀ j, ∑ i, x i j ≤ (c j : ℝ) * y j) ∧ (∀ i j, x i j ≤ y j) ∧
      ∀ i j, (c j : ℝ) * y j ≤ (c j : ℝ) * (let _ := pref i; ∑ j' with j' ≤ j, x i j') +
        ((∑ i', x i' j) - x i j)) := by rfl

@[simp, grind =]
lemma isCFLCPCSRelaxedFeasible_iff {c : J → ℕ} {pref : I → LinearOrder J}
    {y : J → ℝ} {x : I → J → ℝ} :
    IsCFLCPCSRelaxedFeasible c pref y x ↔ IsBinaryVec y ∧ (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧
      (∀ i, ∑ j, x i j = 1) ∧ (∀ j, ∑ i, x i j ≤ (c j : ℝ) * y j) ∧ (∀ i j, x i j ≤ y j) ∧
      ∀ i j, (c j : ℝ) * y j ≤ (c j : ℝ) * (let _ := pref i; ∑ j' with j' ≤ j, x i j') +
        ((∑ i', x i' j) - x i j) := by exact Iff.rfl

/-- Full binary feasibility for `(CFLCP)_CS` (`\eqref{CFLCP_CS}`). -/
def IsCFLCPCSFeasible (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (x : I → J → ℝ) : Prop :=
  (∀ i, IsBinaryVec (x i)) ∧ IsCFLCPCSRelaxedFeasible c pref y x

lemma isCFLCPCSFeasible_def (c : J → ℕ) (pref : I → LinearOrder J) (y : J → ℝ) (x : I → J → ℝ) :
    IsCFLCPCSFeasible c pref y x =
      ((∀ i, IsBinaryVec (x i)) ∧ IsCFLCPCSRelaxedFeasible c pref y x) := by rfl

@[simp, grind =]
lemma isCFLCPCSFeasible_iff {c : J → ℕ} {pref : I → LinearOrder J} {y : J → ℝ} {x : I → J → ℝ} :
    IsCFLCPCSFeasible c pref y x ↔
      (∀ i, IsBinaryVec (x i)) ∧ IsCFLCPCSRelaxedFeasible c pref y x := by exact Iff.rfl

/-- Every feasible solution to `(CFLCP)_CS` satisfies `IsBinaryLocAlloc`. -/
theorem IsCFLCPCSFeasible.isBinaryLocAlloc {c : J → ℕ} {pref : I → LinearOrder J}
    {y : J → ℝ} {x : I → J → ℝ} (h : IsCFLCPCSFeasible c pref y x) :
    IsBinaryLocAlloc c y x := by
  rw [isCFLCPCSFeasible_iff, isCFLCPCSRelaxedFeasible_iff] at h
  exact isBinaryLocAlloc_iff.mpr ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- **Proposition 1:** A binary vector `(y, x)` is feasible for `(CFLCP)_CS` if and only if it
represents a customer stable allocation. -/
theorem isCFLCPCSFeasible_iff_isCustomerStableSol [DecidableEq J] {c : J → ℕ}
    {pref : I → LinearOrder J} {y : J → ℝ} {x : I → J → ℝ} :
    IsCFLCPCSFeasible c pref y x ↔ IsCustomerStableSol c pref y x := by
  constructor
  · intro h
    have hloc := h.isBinaryLocAlloc
    obtain ⟨assign, ⟨hassign, hfeas⟩, -⟩ := existsUnique_assign_of_isBinaryLocAlloc hloc
    refine isCustomerStableSol_iff.mpr
      ⟨assign, hassign, hloc, isCustomerStable_iff.mpr ⟨hfeas, fun i hblk ↦ ?_⟩⟩
    obtain ⟨j', hlt, hyj', hcard⟩ := isBlockingCustomer_iff.mp hblk
    have hpref := (isCFLCPCSRelaxedFeasible_iff.mp (isCFLCPCSFeasible_iff.mp h).2).2.2.2.2.2 i j'
    rw [← hassign, hyj', mul_one] at hpref; let _ := pref i
    have hprefSum := sum_filter_le_assignIndicator_eq_zero pref rfl hlt
    have hcol := sum_eq_card_fiber_of_assign (assign := assign) rfl j'
    have hcardR : ((Finset.univ.filter fun i' : I ↦ assign i' = j').card : ℝ) < (c j' : ℝ) :=
      Nat.cast_lt.mpr hcard
    rw [hprefSum, mul_zero, zero_add, assignIndicator_apply_ne (ne_of_lt hlt).symm, sub_zero,
      hcol] at hpref
    linarith
  · intro h
    obtain ⟨assign, hassign, hloc, hcs⟩ := isCustomerStableSol_iff.mp h
    obtain ⟨-, hnocust⟩ := isCustomerStable_iff.mp hcs
    obtain ⟨hy, hxbin, hrow, hcap, hopen⟩ := isBinaryLocAlloc_iff.mp hloc
    refine isCFLCPCSFeasible_iff.mpr ⟨hxbin, isCFLCPCSRelaxedFeasible_iff.mpr
      ⟨hy, fun i j ↦ ⟨(hxbin i j).nonneg, (hxbin i j).le_one⟩, hrow, hcap, hopen, fun i j ↦ ?_⟩⟩
    have hsub : 0 ≤ (∑ i' : I, x i' j) - x i j :=
      sub_nonneg.mpr (Finset.single_le_sum (fun i' _ ↦ (hxbin i' j).nonneg) (Finset.mem_univ i))
    let _ := pref i
    rcases hy j with hy0 | hy1
    · rw [hy0, mul_zero]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun j' _ ↦ (hxbin i j').nonneg)) hsub
    · rw [hy1, mul_one]
      by_cases hle : assign i ≤ j
      · rw [sum_filter_le_assignIndicator_eq_one pref hassign hle, mul_one]; linarith
      · have hlt : j < assign i := lt_of_not_ge hle
        have hnot := hnocust i; rw [isBlockingCustomer_iff] at hnot; push Not at hnot
        have hcol := sum_eq_card_fiber_of_assign hassign j
        have hx0 : x i j = 0 := hassign ▸ assignIndicator_apply_ne (ne_of_lt hlt).symm
        have hc : (c j : ℝ) ≤ ∑ i' : I, x i' j := hcol ▸ Nat.cast_le.mpr (hnot j hlt hy1)
        have hpn : 0 ≤ (c j : ℝ) * (∑ j' with j' ≤ j, x i j') :=
          mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j' _ ↦ (hxbin i j').nonneg)
        linarith

/-- Corollary of Proposition 1: every `(CFLCP)_CS`-feasible `(y, x)` is customer stable. -/
theorem IsCFLCPCSFeasible.isCustomerStableSol [DecidableEq J] {c : J → ℕ}
    {pref : I → LinearOrder J} {y : J → ℝ} {x : I → J → ℝ}
    (h : IsCFLCPCSFeasible c pref y x) : IsCustomerStableSol c pref y x :=
  isCFLCPCSFeasible_iff_isCustomerStableSol.mp h

end ModelCS

/-! ### Table 2 integrality-gap counterexample and Proposition 2 -/

section Table2Counterexample

/-- Customer-by-plant allocation cost matrix `(g_{ij})` from Table 2. -/
def table2Costs : Fin 8 → Fin 4 → ℝ :=
  ![![3, 3, 3, 3], ![3, 3, 3, 3], ![3, 3, 1, 1], ![1, 2, 1, 3],
    ![3, 2, 1, 3], ![1, 3, 1, 2], ![3, 1, 2, 1], ![1, 2, 3, 1]]

lemma table2Costs_def : table2Costs =
    (![![3, 3, 3, 3], ![3, 3, 3, 3], ![3, 3, 1, 1], ![1, 2, 1, 3],
      ![3, 2, 1, 3], ![1, 3, 1, 2], ![3, 1, 2, 1], ![1, 2, 3, 1]] : Fin 8 → Fin 4 → ℝ) := by rfl

/-- Customer-by-plant preference matrix `(p_{ij})` from Table 2. -/
def table2PrefMat : Fin 8 → Fin 4 → ℝ :=
  ![![3, 4, 2, 1], ![3, 2, 4, 1], ![2, 3, 4, 1], ![1, 2, 3, 4],
    ![4, 1, 3, 2], ![3, 1, 2, 4], ![2, 3, 1, 4], ![4, 1, 3, 2]]

lemma table2PrefMat_def : table2PrefMat =
    (![![3, 4, 2, 1], ![3, 2, 4, 1], ![2, 3, 4, 1], ![1, 2, 3, 4],
      ![4, 1, 3, 2], ![3, 1, 2, 4], ![2, 3, 1, 4], ![4, 1, 3, 2]] : Fin 8 → Fin 4 → ℝ) := by rfl

/-- Every customer's row in `table2PrefMat` is injective (strict preference ranking). -/
theorem table2PrefMat_injective (i : Fin 8) : Function.Injective (table2PrefMat i) := by
  intro a b hab
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    first | rfl | (simp only [table2PrefMat_def] at hab; norm_num at hab)

/-- Strict customer preferences induced by `table2PrefMat` via `LinearOrder.lift'`. -/
@[instance_reducible]
noncomputable def table2Pref (i : Fin 8) : LinearOrder (Fin 4) :=
  LinearOrder.lift' (table2PrefMat i) (table2PrefMat_injective i)

lemma table2Pref_def (i : Fin 8) :
    table2Pref i = LinearOrder.lift' (table2PrefMat i) (table2PrefMat_injective i) := by rfl

/-- `table2PrefMat` faithfully represents `table2Pref`. -/
theorem isPrefMatrix_table2Pref : IsPrefMatrix table2Pref table2PrefMat := by
  rw [isPrefMatrix_iff]; intro i j j'; rw [table2Pref_def]; rfl

/-- Facility capacities `c_j = 3` in Table 2. -/
def table2Cap : Fin 4 → ℕ := fun _ ↦ 3

@[simp] lemma table2Cap_apply (j : Fin 4) : table2Cap j = 3 := by rfl

/-- Facility opening costs `f_j = 2` in Table 2. -/
def table2OpenCost : Fin 4 → ℝ := fun _ ↦ 2

@[simp] lemma table2OpenCost_apply (j : Fin 4) : table2OpenCost j = 2 := by rfl

/-- Fractional LP location witness `y = (1, 0, 1, 1)` for `(CFLCP)_CS` on Table 2. -/
def table2CSWitnessY : Fin 4 → ℝ := ![1, 0, 1, 1]

lemma table2CSWitnessY_def : table2CSWitnessY = (![1, 0, 1, 1] : Fin 4 → ℝ) := by rfl

/-- Fractional LP allocation witness `x` achieving objective value `91 / 5 = 18.2`. -/
noncomputable def table2CSWitnessX : Fin 8 → Fin 4 → ℝ :=
  ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 0, 1], ![3 / 5, 0, 2 / 5, 0],
    ![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, 1 / 5, 4 / 5], ![4 / 5, 0, 0, 1 / 5]]

lemma table2CSWitnessX_def : table2CSWitnessX =
    (![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 0, 0, 1], ![3 / 5, 0, 2 / 5, 0],
      ![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, 1 / 5, 4 / 5],
      ![4 / 5, 0, 0, 1 / 5]] : Fin 8 → Fin 4 → ℝ) := by rfl

private lemma table2Pref_le_iff (i : Fin 8) (j' j : Fin 4) :
    (table2Pref i).le j' j ↔ table2PrefMat i j' ≤ table2PrefMat i j := by
  rw [table2Pref_def]; rfl

/-- `(table2CSWitnessY, table2CSWitnessX)` is feasible for the `x`-relaxation of `(CFLCP)_CS`. -/
theorem table2CSWitness_relaxed_feasible :
    IsCFLCPCSRelaxedFeasible table2Cap table2Pref table2CSWitnessY table2CSWitnessX := by
  rw [isCFLCPCSRelaxedFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; rw [isBinary_iff]; fin_cases j <;> simp [table2CSWitnessY_def]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [table2CSWitnessX_def] <;> norm_num
  · intro i; rw [Fin.sum_univ_four]; fin_cases i <;> simp [table2CSWitnessX_def] <;> norm_num
  · intro j; rw [Fin.sum_univ_eight]
    fin_cases j <;> simp [table2Cap_apply, table2CSWitnessY_def, table2CSWitnessX_def] <;> norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [table2CSWitnessY_def, table2CSWitnessX_def] <;> norm_num
  · intro i j; dsimp only; rw [Finset.sum_filter, Fin.sum_univ_four, Fin.sum_univ_eight]
    simp only [table2Pref_le_iff, table2Cap_apply]
    fin_cases j <;> fin_cases i <;>
      simp [table2CSWitnessY_def, table2CSWitnessX_def, table2PrefMat_def] <;> norm_num

/-- The fractional LP witness achieves objective value `91 / 5` (`18.2`). -/
theorem table2CSWitness_obj :
    cflcpObj table2OpenCost table2Costs table2CSWitnessY table2CSWitnessX = 91 / 5 := by
  rw [cflcpObj_def, Fin.sum_univ_four, Fin.sum_univ_eight]
  simp only [Fin.sum_univ_four, table2OpenCost_apply, table2Costs_def, table2CSWitnessY_def,
    table2CSWitnessX_def]
  norm_num

/-- Integer optimal location vector `y = (1, 0, 1, 1)` for Table 2. -/
def table2IntOptY : Fin 4 → ℝ := table2CSWitnessY

lemma table2IntOptY_def : table2IntOptY = table2CSWitnessY := by rfl

/-- Integer optimal customer assignment `![0, 3, 3, 0, 2, 2, 2, 3]` for Table 2. -/
def table2IntOptAssign : Fin 8 → Fin 4 := ![0, 3, 3, 0, 2, 2, 2, 3]

lemma table2IntOptAssign_def :
    table2IntOptAssign = (![0, 3, 3, 0, 2, 2, 2, 3] : Fin 8 → Fin 4) := by rfl

/-- `(table2IntOptY, assignIndicator table2IntOptAssign)` is binary feasible for `(CFLCP)_CS`. -/
theorem table2IntOpt_feasible :
    IsCFLCPCSFeasible table2Cap table2Pref table2IntOptY
      (assignIndicator (R := ℝ) table2IntOptAssign) := by
  let x : Fin 8 → Fin 4 → ℝ := assignIndicator (R := ℝ) table2IntOptAssign
  change IsCFLCPCSFeasible table2Cap table2Pref table2IntOptY x
  rw [isCFLCPCSFeasible_iff_isCustomerStableSol, isCustomerStableSol_iff]
  have hy : IsBinaryVec table2IntOptY := fun j ↦ by
    rw [isBinary_iff]; fin_cases j <;> simp [table2IntOptY_def, table2CSWitnessY_def]
  have hfeas : IsFeasibleAlloc table2Cap (fun j ↦ table2IntOptY j = 1) table2IntOptAssign := by
    rw [isFeasibleAlloc_iff]; refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> simp [table2IntOptY_def, table2CSWitnessY_def, table2IntOptAssign_def]
    · fin_cases j <;> rw [table2Cap_apply, table2IntOptAssign_def] <;> decide
  refine ⟨table2IntOptAssign, rfl,
    (isBinaryLocAlloc_assignIndicator_iff table2IntOptAssign).mpr ⟨hy, hfeas⟩,
    isCustomerStable_iff.mpr ⟨hfeas, fun i hblk ↦ ?_⟩⟩
  obtain ⟨j', hlt, hyj', hcard⟩ := isBlockingCustomer_iff.mp hblk
  have hj'0 : j' = 0 := by
    fin_cases j'
    · rfl
    · simp [table2IntOptY_def, table2CSWitnessY_def] at hyj'
    all_goals dsimp at hcard; rw [table2Cap_apply, table2IntOptAssign_def] at hcard
    all_goals revert hcard; decide
  subst hj'0
  have hlt_mat := (isPrefMatrix_iff.mp isPrefMatrix_table2Pref i 0 (table2IntOptAssign i)).mpr hlt
  fin_cases i <;>
    simp [table2PrefMat_def, table2IntOptAssign_def] at hlt_mat <;> norm_num at hlt_mat

/-- The integer optimal solution achieves objective value `19`. -/
theorem table2IntOpt_obj :
    cflcpObj table2OpenCost table2Costs table2IntOptY
      (assignIndicator (R := ℝ) table2IntOptAssign) = 19 := by
  let x : Fin 8 → Fin 4 → ℝ := assignIndicator (R := ℝ) table2IntOptAssign
  change cflcpObj table2OpenCost table2Costs table2IntOptY x = 19
  rw [cflcpObj_def, Fin.sum_univ_four, Fin.sum_univ_eight]
  simp only [Fin.sum_univ_four, x, assignIndicator_apply, table2OpenCost_apply, table2Costs_def,
    table2IntOptY_def, table2CSWitnessY_def, table2IntOptAssign_def]
  norm_num

private def table2MinCost : Fin 8 → ℝ := ![3, 3, 1, 1, 1, 1, 1, 1]

private lemma table2Costs_ge_min (i : Fin 8) (j : Fin 4) :
    table2MinCost i ≤ table2Costs i j ∧
      (table2Costs i j = table2MinCost i ∨ table2MinCost i + 1 ≤ table2Costs i j) := by
  fin_cases i <;> fin_cases j <;> simp [table2MinCost, table2Costs_def] <;> norm_num

private lemma t2_full {y : Fin 4 → ℝ} {assign : Fin 8 → Fin 4}
    (hcs : IsCustomerStable table2Cap table2Pref (fun j ↦ y j = 1) assign)
    {j : Fin 4} (hyj : y j = 1) (i : Fin 8)
    (hpref : table2PrefMat i j < table2PrefMat i (assign i)) :
    (Finset.univ.filter fun i' : Fin 8 ↦ assign i' = j).card = 3 := by
  rw [isCustomerStable_iff] at hcs
  have hle : (Finset.univ.filter fun i' : Fin 8 ↦ assign i' = j).card ≤ 3 := by
    simpa [table2Cap_apply] using (isFeasibleAlloc_iff.mp hcs.1).2 j
  have hnot_lt : ¬ (Finset.univ.filter fun i' : Fin 8 ↦ assign i' = j).card < 3 := fun hlt ↦
    hcs.2 i (isBlockingCustomer_iff.mpr
      ⟨j, (isPrefMatrix_iff.mp isPrefMatrix_table2Pref i j (assign i)).mp hpref, hyj, hlt⟩)
  omega

private lemma t2_three (assign : Fin 8 → Fin 4) {j₁ j₂ j₃ : Fin 4}
    (h12 : j₁ ≠ j₂) (h13 : j₁ ≠ j₃) (h23 : j₂ ≠ j₃)
    (hc₁ : (Finset.univ.filter fun i : Fin 8 ↦ assign i = j₁).card = 3)
    (hc₂ : (Finset.univ.filter fun i : Fin 8 ↦ assign i = j₂).card = 3)
    (hc₃ : (Finset.univ.filter fun i : Fin 8 ↦ assign i = j₃).card = 3) : False := by
  have hsum : ∑ j : Fin 4, (Finset.univ.filter fun i : Fin 8 ↦ assign i = j).card = 8 := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := assign)
      (s := (Finset.univ : Finset (Fin 8))) (t := (Finset.univ : Finset (Fin 4)))
      (fun _ _ ↦ Finset.mem_univ _)).symm
  have hle : ∑ j ∈ ({j₁, j₂, j₃} : Finset (Fin 4)),
      (Finset.univ.filter fun i : Fin 8 ↦ assign i = j).card ≤
        ∑ j : Fin 4, (Finset.univ.filter fun i : Fin 8 ↦ assign i = j).card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton, hc₁, hc₂, hc₃, hsum] at hle; omega

private lemma t2_assign {y : Fin 4 → ℝ} {assign : Fin 8 → Fin 4}
    (hfeas : IsFeasibleAlloc table2Cap (fun j ↦ y j = 1) assign)
    (hmin : ∀ i, table2Costs i (assign i) = table2MinCost i) {i : Fin 8} {j₀ j₁ : Fin 4}
    (hy0 : y j₀ = 0)
    (huniq : ∀ j, j ≠ j₀ → table2Costs i j = table2MinCost i → j = j₁) : assign i = j₁ :=
  huniq _ (fun h ↦ by
    have ho := (isFeasibleAlloc_iff.mp hfeas).1 i; rw [h, hy0] at ho; norm_num at ho) (hmin i)

/-- Every binary feasible solution of `(CFLCP)_CS` on Table 2 has objective value at least `19`. -/
theorem table2_cs_int_obj_ge_19 (y : Fin 4 → ℝ) (x : Fin 8 → Fin 4 → ℝ)
    (h : IsCFLCPCSFeasible table2Cap table2Pref y x) :
    19 ≤ cflcpObj table2OpenCost table2Costs y x := by
  by_contra hlt; push Not at hlt
  obtain ⟨assign, hassign, hloc, hcs⟩ := isCustomerStableSol_iff.mp h.isCustomerStableSol
  have hy : IsBinaryVec y := (isBinaryLocAlloc_iff.mp hloc).1
  have hfeas := (isCustomerStable_iff.mp hcs).1
  rw [← hassign, cflcpObj_assignIndicator table2OpenCost table2Costs y hy assign,
    cflcpAllocObj_def] at hlt
  have hopen : (∑ j ∈ Finset.univ.filter (fun j ↦ y j = 1), table2OpenCost j) =
      2 * ((Finset.univ.filter fun j ↦ y j = 1).card : ℝ) := by
    simp [table2OpenCost_apply, mul_comm]
  have hcap_ge : 8 ≤ (Finset.univ.filter fun j ↦ y j = 1).card * 3 := by
    simpa [table2Cap_apply] using sum_c_ge_card_of_isFeasibleAlloc hfeas
  have hcard_le : (Finset.univ.filter fun j ↦ y j = 1).card ≤ 4 := by
    simpa using Finset.card_le_univ (Finset.univ.filter fun j ↦ y j = 1)
  have hmin_sum : (∑ i : Fin 8, table2MinCost i) = 12 := by
    rw [Fin.sum_univ_eight]; simp [table2MinCost]; norm_num
  have halloc_ge : 12 ≤ ∑ i : Fin 8, table2Costs i (assign i) := by
    rw [← hmin_sum]; exact Finset.sum_le_sum fun i _ ↦ (table2Costs_ge_min i (assign i)).1
  have hcard3 : (Finset.univ.filter fun j ↦ y j = 1).card = 3 := by
    by_contra hne3
    have h4 : (Finset.univ.filter fun j ↦ y j = 1).card = 4 := by omega
    rw [hopen, h4] at hlt; norm_num at hlt; linarith
  rw [hopen, hcard3] at hlt; norm_num at hlt
  have hall_min : ∀ i : Fin 8, table2Costs i (assign i) = table2MinCost i := fun i₀ ↦ by
    rcases (table2Costs_ge_min i₀ (assign i₀)).2 with heq | hstep
    · exact heq
    · exfalso
      linarith [Finset.sum_le_sum (s := Finset.univ.erase i₀) fun i _ ↦
        (table2Costs_ge_min i (assign i)).1,
        Finset.add_sum_erase Finset.univ table2MinCost (Finset.mem_univ i₀),
        Finset.add_sum_erase Finset.univ (fun i ↦ table2Costs i (assign i)) (Finset.mem_univ i₀)]
  have ha4_2 : assign 4 = 2 := by
    have h4 := hall_min 4; generalize ha4 : assign 4 = a4 at h4
    fin_cases a4 <;> first | rfl | norm_num [table2Costs_def, table2MinCost] at h4
  have hy2 : y 2 = 1 := by simpa [ha4_2] using (isFeasibleAlloc_iff.mp hfeas).1 4
  have hy013 : (y 0 = 0 ∧ y 1 = 1 ∧ y 3 = 1) ∨ (y 0 = 1 ∧ y 1 = 0 ∧ y 3 = 1) ∨
      (y 0 = 1 ∧ y 1 = 1 ∧ y 3 = 0) := by
    have hsum_ind : (∑ j : Fin 4, if y j = 1 then (1 : ℝ) else 0) = 3 := by
      simpa [Finset.sum_boole] using (Nat.cast_inj (R := ℝ)).mpr hcard3
    rw [Fin.sum_univ_four] at hsum_ind
    rcases hy 0 with h0 | h0 <;> rcases hy 1 with h1 | h1 <;> rcases hy 3 with h3 | h3
    all_goals simp [h0, h1, hy2, h3] at hsum_ind ⊢
    all_goals norm_num at hsum_ind
  rcases hy013 with ⟨hy0, hy1, hy3⟩ | ⟨hy0, hy1, hy3⟩ | ⟨hy0, hy1, hy3⟩
  · have ha3 : assign 3 = 2 := t2_assign hfeas hall_min hy0 fun j hj hc ↦ by
      fin_cases j <;> first
        | rfl | exact absurd rfl hj | norm_num [table2Costs_def, table2MinCost] at hc
    have ha5 : assign 5 = 2 := t2_assign hfeas hall_min hy0 fun j hj hc ↦ by
      fin_cases j <;> first
        | rfl | exact absurd rfl hj | norm_num [table2Costs_def, table2MinCost] at hc
    have hc1 := t2_full hcs hy1 3 (by simp [ha3, table2PrefMat_def]; norm_num)
    have hc3 := t2_full hcs hy3 4 (by simp [ha4_2, table2PrefMat_def]; norm_num)
    have hc2 : (Finset.univ.filter fun i : Fin 8 ↦ assign i = 2).card = 3 := by
      have hsub : ({3, 4, 5} : Finset (Fin 8)) ⊆
          Finset.univ.filter fun i : Fin 8 ↦ assign i = 2 := by
        intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> simp [ha3, ha4_2, ha5]
      exact le_antisymm (by simpa [table2Cap_apply] using (isFeasibleAlloc_iff.mp hfeas).2 2)
        (le_trans (by decide) (Finset.card_le_card hsub))
    exact t2_three assign (by decide) (by decide) (by decide) hc1 hc2 hc3
  · have ha6 : assign 6 = 3 := t2_assign hfeas hall_min hy1 fun j hj hc ↦ by
      fin_cases j <;> first
        | rfl | exact absurd rfl hj | norm_num [table2Costs_def, table2MinCost] at hc
    have hc0 := t2_full hcs hy0 6 (by simp [ha6, table2PrefMat_def]; norm_num)
    have hc2 := t2_full hcs hy2 6 (by simp [ha6, table2PrefMat_def])
    have hc3 := t2_full hcs hy3 4 (by simp [ha4_2, table2PrefMat_def]; norm_num)
    exact t2_three assign (by decide) (by decide) (by decide) hc0 hc2 hc3
  · have ha2 : assign 2 = 2 := t2_assign hfeas hall_min hy3 fun j hj hc ↦ by
      fin_cases j <;> first
        | rfl | exact absurd rfl hj | norm_num [table2Costs_def, table2MinCost] at hc
    have ha7 : assign 7 = 0 := t2_assign hfeas hall_min hy3 fun j hj hc ↦ by
      fin_cases j <;> first
        | rfl | exact absurd rfl hj | norm_num [table2Costs_def, table2MinCost] at hc
    have hc0 := t2_full hcs hy0 2 (by simp [ha2, table2PrefMat_def]; norm_num)
    have hc1 := t2_full hcs hy1 2 (by simp [ha2, table2PrefMat_def]; norm_num)
    have hc2 := t2_full hcs hy2 7 (by simp [ha7, table2PrefMat_def]; norm_num)
    exact t2_three assign (by decide) (by decide) (by decide) hc0 hc1 hc2

private lemma cs_table2_pref_le {y : Fin 4 → ℝ} {x : Fin 8 → Fin 4 → ℝ}
    (h : IsCFLCPCSRelaxedFeasible table2Cap table2Pref y x) (i : Fin 8) (j : Fin 4) :
    3 * y j ≤
      3 * (∑ j' : Fin 4, if table2PrefMat i j' ≤ table2PrefMat i j then x i j' else 0) +
        ((∑ i' : Fin 8, x i' j) - x i j) := by
  have hcs := (isCFLCPCSRelaxedFeasible_iff.mp h).2.2.2.2.2 i j
  rw [table2Cap_apply, Finset.sum_filter] at hcs
  simpa only [table2Pref_le_iff, Nat.cast_ofNat] using hcs

/-- Every `x`-relaxed feasible solution of `(CFLCP)_CS` on Table 2 has objective value at least
`91 / 5` (`18.2`), proving that `table2CSWitness` attains the exact LP minimum. -/
theorem table2_cs_relaxed_obj_ge (y : Fin 4 → ℝ) (x : Fin 8 → Fin 4 → ℝ)
    (h : IsCFLCPCSRelaxedFeasible table2Cap table2Pref y x) :
    91 / 5 ≤ cflcpObj table2OpenCost table2Costs y x := by
  obtain ⟨hy, hx01, hrow, hcap, hopen, -⟩ := isCFLCPCSRelaxedFeasible_iff.mp h
  have hn : ∀ i j, 0 ≤ x i j := fun i j ↦ (hx01 i j).1
  have hr : ∀ i : Fin 8, x i 0 + x i 1 + x i 2 + x i 3 = 1 := fun i ↦ by
    simpa [Fin.sum_univ_four] using hrow i
  have hobj : cflcpObj table2OpenCost table2Costs y x = 2 * (y 0 + y 1 + y 2 + y 3) + 12 +
      (2 * x 2 0 + 2 * x 2 1 + x 3 1 + 2 * x 3 3 + 2 * x 4 0 + x 4 1 + 2 * x 4 3 + 2 * x 5 1 +
        x 5 3 + 2 * x 6 0 + x 6 2 + x 7 1 + 2 * x 7 2) := by
    rw [cflcpObj_def, Fin.sum_univ_four, Fin.sum_univ_eight]
    simp [Fin.sum_univ_four, table2OpenCost_apply, table2Costs_def]
    linarith [hr 0, hr 1, hr 2, hr 3, hr 4, hr 5, hr 6, hr 7]
  have hsum_y : 8 ≤ 3 * (y 0 + y 1 + y 2 + y 3) := by
    have h8 : (8 : ℝ) = ∑ i : Fin 8, ∑ j : Fin 4, x i j := by simp [hrow]
    rw [Finset.sum_comm] at h8; have hle := h8.le.trans (Finset.sum_le_sum fun j _ ↦ hcap j)
    norm_num [Fin.sum_univ_four, table2Cap_apply] at hle; linarith
  have halloc_ex : 0 ≤ 2 * x 2 0 + 2 * x 2 1 + x 3 1 + 2 * x 3 3 + 2 * x 4 0 + x 4 1 +
      2 * x 4 3 + 2 * x 5 1 + x 5 3 + 2 * x 6 0 + x 6 2 + x 7 1 + 2 * x 7 2 := by
    linarith [hn 2 0, hn 2 1, hn 3 1, hn 3 3, hn 4 0, hn 4 1, hn 4 3,
      hn 5 1, hn 5 3, hn 6 0, hn 6 2, hn 7 1, hn 7 2]
  rw [hobj]
  rcases hy 0 with hy0 | hy0 <;> rcases hy 1 with hy1 | hy1 <;> rcases hy 2 with hy2 | hy2 <;>
    rcases hy 3 with hy3 | hy3 <;> try linarith
  · -- (0, 1, 1, 1)
    have hx0 : ∀ i : Fin 8, x i 0 ≤ 0 := fun i ↦ (hopen i 0).trans (le_of_eq hy0)
    have ho61 : x 6 1 ≤ y 1 := hopen 6 1
    have hcs03 := cs_table2_pref_le h 0 3
    have hcs13 := cs_table2_pref_le h 1 3
    have hcs31 := cs_table2_pref_le h 3 1
    have hcs43 := cs_table2_pref_le h 4 3
    have hcs51 := cs_table2_pref_le h 5 1
    have hcs62 := cs_table2_pref_le h 6 2
    have hcs71 := cs_table2_pref_le h 7 1
    simp [Fin.sum_univ_four, Fin.sum_univ_eight, table2PrefMat_def] at hcs03 hcs13 hcs31 hcs43
    simp [Fin.sum_univ_four, Fin.sum_univ_eight, table2PrefMat_def] at hcs51 hcs62 hcs71
    norm_num at hcs03 hcs13 hcs31 hcs43 hcs51 hcs62 hcs71
    linarith [hx0 0, hx0 1, hx0 2, hx0 3, hx0 4, hx0 5, hx0 6, hx0 7, ho61,
      hr 0, hr 1, hr 2, hr 3, hr 4, hr 5, hr 6, hr 7,
      hn 0 0, hn 0 1, hn 0 2, hn 0 3, hn 1 0, hn 1 1, hn 1 2, hn 1 3,
      hn 2 0, hn 2 1, hn 2 2, hn 2 3, hn 3 0, hn 3 1, hn 3 2, hn 3 3,
      hn 4 0, hn 4 1, hn 4 2, hn 4 3, hn 5 0, hn 5 1, hn 5 2, hn 5 3,
      hn 6 0, hn 6 1, hn 6 2, hn 6 3, hn 7 0, hn 7 1, hn 7 2, hn 7 3]
  · -- (1, 0, 1, 1)
    have hx1 : ∀ i : Fin 8, x i 1 ≤ 0 := fun i ↦ (hopen i 1).trans (le_of_eq hy1)
    have hcs62 := cs_table2_pref_le h 6 2
    have hcs60 := cs_table2_pref_le h 6 0
    have hcs43 := cs_table2_pref_le h 4 3
    simp [Fin.sum_univ_four, Fin.sum_univ_eight, table2PrefMat_def] at hcs62 hcs60 hcs43
    norm_num at hcs62 hcs60 hcs43
    linarith [hx1 0, hx1 1, hx1 2, hx1 3, hx1 4, hx1 5, hx1 6, hx1 7,
      hr 0, hr 1, hr 2, hr 3, hr 4, hr 5, hr 6, hr 7,
      hn 0 0, hn 0 1, hn 0 2, hn 0 3, hn 1 0, hn 1 1, hn 1 2, hn 1 3,
      hn 2 0, hn 2 1, hn 2 2, hn 2 3, hn 3 0, hn 3 1, hn 3 2, hn 3 3,
      hn 4 0, hn 4 1, hn 4 2, hn 4 3, hn 5 0, hn 5 1, hn 5 2, hn 5 3,
      hn 6 0, hn 6 1, hn 6 2, hn 6 3, hn 7 0, hn 7 1, hn 7 2, hn 7 3]
  · -- (1, 1, 0, 1)
    have hx42 : x 4 2 ≤ 0 := (hopen 4 2).trans (le_of_eq hy2)
    linarith [hx42, hr 4, hn 2 0, hn 2 1, hn 3 1, hn 3 3, hn 4 0, hn 4 1, hn 4 3,
      hn 5 1, hn 5 3, hn 6 0, hn 6 2, hn 7 1, hn 7 2]
  · -- (1, 1, 1, 0)
    have hx3 : ∀ i : Fin 8, x i 3 ≤ 0 := fun i ↦ (hopen i 3).trans (le_of_eq hy3)
    have hc3 : x 0 3 + x 1 3 + x 2 3 + x 3 3 + x 4 3 + x 5 3 + x 6 3 + x 7 3 ≤ 3 * y 3 := by
      simpa [Fin.sum_univ_eight, table2Cap_apply] using hcap 3
    have hcs02 := cs_table2_pref_le h 0 2
    have hcs20 := cs_table2_pref_le h 2 0
    have hcs41 := cs_table2_pref_le h 4 1
    have hcs51 := cs_table2_pref_le h 5 1
    have hcs62 := cs_table2_pref_le h 6 2
    have hcs72 := cs_table2_pref_le h 7 2
    simp [Fin.sum_univ_four, Fin.sum_univ_eight, table2PrefMat_def] at hcs02 hcs20 hcs41 hcs51
    simp [Fin.sum_univ_four, Fin.sum_univ_eight, table2PrefMat_def] at hcs62 hcs72
    norm_num at hcs02 hcs20 hcs41 hcs51 hcs62 hcs72
    linarith [hx3 0, hx3 1, hx3 2, hx3 3, hx3 4, hx3 5, hx3 6, hx3 7, hc3,
      hr 0, hr 1, hr 2, hr 3, hr 4, hr 5, hr 6, hr 7,
      hn 0 0, hn 0 1, hn 0 2, hn 0 3, hn 1 0, hn 1 1, hn 1 2, hn 1 3,
      hn 2 0, hn 2 1, hn 2 2, hn 2 3, hn 3 0, hn 3 1, hn 3 2, hn 3 3,
      hn 4 0, hn 4 1, hn 4 2, hn 4 3, hn 5 0, hn 5 1, hn 5 2, hn 5 3,
      hn 6 0, hn 6 1, hn 6 2, hn 6 3, hn 7 0, hn 7 1, hn 7 2, hn 7 3]

/-- **Proposition 2:** The integrality constraints on the `x`-variables cannot be relaxed in
`(CFLCP)_CS`: on Table 2, the `x`-relaxed model achieves minimum objective value `91 / 5 = 18.2`,
strictly below the integer minimum `19`. -/
theorem table2_cs_integrality_gap :
    IsCFLCPCSRelaxedFeasible table2Cap table2Pref table2CSWitnessY table2CSWitnessX ∧
      cflcpObj table2OpenCost table2Costs table2CSWitnessY table2CSWitnessX = 91 / 5 ∧
      IsCFLCPCSFeasible table2Cap table2Pref table2IntOptY
        (assignIndicator (R := ℝ) table2IntOptAssign) ∧
      cflcpObj table2OpenCost table2Costs table2IntOptY
        (assignIndicator (R := ℝ) table2IntOptAssign) = 19 ∧
      (∀ y x, IsCFLCPCSFeasible table2Cap table2Pref y x →
        19 ≤ cflcpObj table2OpenCost table2Costs y x) ∧
      (∀ y x, IsCFLCPCSFeasible table2Cap table2Pref y x →
        cflcpObj table2OpenCost table2Costs table2CSWitnessY table2CSWitnessX <
          cflcpObj table2OpenCost table2Costs y x) ∧
      (∀ y x, IsCFLCPCSRelaxedFeasible table2Cap table2Pref y x →
        91 / 5 ≤ cflcpObj table2OpenCost table2Costs y x) := by
  refine ⟨table2CSWitness_relaxed_feasible, table2CSWitness_obj, table2IntOpt_feasible,
    table2IntOpt_obj, table2_cs_int_obj_ge_19, fun y x hx ↦ ?_, table2_cs_relaxed_obj_ge⟩
  rw [table2CSWitness_obj]; have h19 := table2_cs_int_obj_ge_19 y x hx; linarith

end Table2Counterexample

/-! ### Reduced model `(CFLCP)_CS^R` and Proposition 3 -/

section ModelCSR

open scoped Matrix

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Partial linear relaxation of `(CFLCP)_CS^R` (`\eqref{CFLCP_CSR}`). -/
def IsCFLCPCSRRelaxedFeasible (c : J → ℕ) (pref : I → LinearOrder J)
    (y u : J → ℝ) (x : I → J → ℝ) : Prop :=
  IsBinaryVec y ∧ IsBinaryVec u ∧ (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i, ∑ j, x i j = 1) ∧
    (∀ j, ∑ i, x i j ≤ ((c j : ℝ) - 1) * y j + u j) ∧
    (∀ j, (c j : ℝ) * u j ≤ ∑ i, x i j) ∧ (∀ i j, x i j ≤ y j) ∧
    ∀ i j, y j ≤ u j + (let _ := pref i; ∑ j' with j' ≤ j, x i j')

lemma isCFLCPCSRRelaxedFeasible_def (c : J → ℕ) (pref : I → LinearOrder J)
    (y u : J → ℝ) (x : I → J → ℝ) :
    IsCFLCPCSRRelaxedFeasible c pref y u x = (IsBinaryVec y ∧ IsBinaryVec u ∧
      (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i, ∑ j, x i j = 1) ∧
      (∀ j, ∑ i, x i j ≤ ((c j : ℝ) - 1) * y j + u j) ∧ (∀ j, (c j : ℝ) * u j ≤ ∑ i, x i j) ∧
      (∀ i j, x i j ≤ y j) ∧
      ∀ i j, y j ≤ u j + (let _ := pref i; ∑ j' with j' ≤ j, x i j')) :=
  by rfl

@[simp, grind =]
lemma isCFLCPCSRRelaxedFeasible_iff {c : J → ℕ} {pref : I → LinearOrder J}
    {y u : J → ℝ} {x : I → J → ℝ} :
    IsCFLCPCSRRelaxedFeasible c pref y u x ↔ IsBinaryVec y ∧ IsBinaryVec u ∧
      (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i, ∑ j, x i j = 1) ∧
      (∀ j, ∑ i, x i j ≤ ((c j : ℝ) - 1) * y j + u j) ∧ (∀ j, (c j : ℝ) * u j ≤ ∑ i, x i j) ∧
      (∀ i j, x i j ≤ y j) ∧
      ∀ i j, y j ≤ u j + (let _ := pref i; ∑ j' with j' ≤ j, x i j') :=
  by exact Iff.rfl

/-- Full binary feasibility for `(CFLCP)_CS^R` (`\eqref{CFLCP_CSR}`). -/
def IsCFLCPCSRFeasible (c : J → ℕ) (pref : I → LinearOrder J)
    (y u : J → ℝ) (x : I → J → ℝ) : Prop :=
  (∀ i, IsBinaryVec (x i)) ∧ IsCFLCPCSRRelaxedFeasible c pref y u x

lemma isCFLCPCSRFeasible_def (c : J → ℕ) (pref : I → LinearOrder J)
    (y u : J → ℝ) (x : I → J → ℝ) : IsCFLCPCSRFeasible c pref y u x =
      ((∀ i, IsBinaryVec (x i)) ∧ IsCFLCPCSRRelaxedFeasible c pref y u x) := by rfl

@[simp, grind =]
lemma isCFLCPCSRFeasible_iff {c : J → ℕ} {pref : I → LinearOrder J}
    {y u : J → ℝ} {x : I → J → ℝ} : IsCFLCPCSRFeasible c pref y u x ↔
      (∀ i, IsBinaryVec (x i)) ∧ IsCFLCPCSRRelaxedFeasible c pref y u x := by exact Iff.rfl

/-- Every feasible solution to `(CFLCP)_CS^R` satisfies `IsBinaryLocAlloc`. -/
theorem IsCFLCPCSRFeasible.isBinaryLocAlloc {c : J → ℕ} {pref : I → LinearOrder J}
    {y u : J → ℝ} {x : I → J → ℝ} (h : IsCFLCPCSRFeasible c pref y u x) :
    IsBinaryLocAlloc c y x := by
  obtain ⟨hxbin, hy, hu, hx01, hrow, hcap1, -, hopen, -⟩ := isCFLCPCSRFeasible_iff.mp h
  refine isBinaryLocAlloc_iff.mpr ⟨hy, hxbin, hrow, fun j ↦ ?_, hopen⟩
  rcases hy j with hy0 | hy1
  · have h0 : ∑ i : I, x i j = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm ((hopen i j).trans (le_of_eq hy0)) (hx01 i j).1
    rw [h0, hy0, mul_zero]
  · have hu1 := (hu j).le_one; have hle := hcap1 j; rw [hy1, mul_one] at hle ⊢; linarith

/-- Binary `(y, x)` admits a full-plant indicator `u` making `(y, u, x)` feasible for
`(CFLCP)_CS^R` if and only if `(y, x)` represents a customer stable allocation. -/
theorem exists_isCFLCPCSRFeasible_iff_isCustomerStableSol [DecidableEq J] {c : J → ℕ}
    {pref : I → LinearOrder J} {y : J → ℝ} {x : I → J → ℝ} :
    (∃ u : J → ℝ, IsCFLCPCSRFeasible c pref y u x) ↔ IsCustomerStableSol c pref y x := by
  constructor
  · rintro ⟨u, h⟩
    have hloc := h.isBinaryLocAlloc
    obtain ⟨assign, ⟨hassign, hfeas⟩, -⟩ := existsUnique_assign_of_isBinaryLocAlloc hloc
    obtain ⟨-, hu, -, -, -, hcap0, -, hpref⟩ :=
      isCFLCPCSRRelaxedFeasible_iff.mp (isCFLCPCSRFeasible_iff.mp h).2
    refine isCustomerStableSol_iff.mpr
      ⟨assign, hassign, hloc, isCustomerStable_iff.mpr ⟨hfeas, fun i hblk ↦ ?_⟩⟩
    obtain ⟨j', hlt, hyj', hcard⟩ := isBlockingCustomer_iff.mp hblk
    have hcol := sum_eq_card_fiber_of_assign hassign j'
    have hcardR : ((Finset.univ.filter fun i' : I ↦ assign i' = j').card : ℝ) < (c j' : ℝ) :=
      Nat.cast_lt.mpr hcard
    have hu0 : u j' = 0 := by
      rcases hu j' with h0 | h1
      · exact h0
      · have hle := hcap0 j'; rw [h1, mul_one, hcol] at hle; linarith
    have hpi := hpref i j'; rw [hyj', hu0, zero_add] at hpi
    have hprefSum := sum_filter_le_assignIndicator_eq_zero pref hassign hlt
    linarith
  · intro h
    obtain ⟨assign, hassign, hloc, hcs⟩ := isCustomerStableSol_iff.mp h
    obtain ⟨hfeas, hnocust⟩ := isCustomerStable_iff.mp hcs
    obtain ⟨hy, hxbin, hrow, -, hopen⟩ := isBinaryLocAlloc_iff.mp hloc
    classical
    let u : J → ℝ := fun j ↦ if y j = 1 ∧ ∑ i : I, x i j = (c j : ℝ) then 1 else 0
    refine ⟨u, hxbin, hy, fun j ↦ isBinary_ite _, fun i j ↦ ⟨(hxbin i j).nonneg,
      (hxbin i j).le_one⟩, hrow, ?_, ?_, hopen, ?_⟩
    · intro j; have hcol := sum_eq_card_fiber_of_assign hassign j
      rcases hy j with hy0 | hy1
      · have h0 : ∑ i : I, x i j = 0 := Finset.sum_eq_zero fun i _ ↦
          le_antisymm ((hopen i j).trans (le_of_eq hy0)) (hxbin i j).nonneg
        rw [h0, hy0, show u j = 0 by simp [u, hy0]]; norm_num
      · by_cases hfull : ∑ i : I, x i j = (c j : ℝ)
        · rw [hfull, hy1, show u j = 1 by simp [u, hy1, hfull]]; linarith
        · have hlt := Nat.lt_of_le_of_ne ((isFeasibleAlloc_iff.mp hfeas).2 j)
            fun heq ↦ hfull (by rw [hcol]; exact_mod_cast heq)
          have hle : ((Finset.univ.filter fun i : I ↦ assign i = j).card : ℝ) + 1 ≤ (c j : ℝ) :=
            by exact_mod_cast hlt
          rw [hcol, hy1, show u j = 0 by simp [u, hy1, hfull], mul_one, add_zero]; linarith
    · intro j
      by_cases hfull : y j = 1 ∧ ∑ i : I, x i j = (c j : ℝ)
      · rw [show u j = 1 by simp [u, hfull], mul_one, hfull.2]
      · rw [show u j = 0 by simp [u, hfull], mul_zero]
        exact Finset.sum_nonneg fun i _ ↦ (hxbin i j).nonneg
    · intro i j; let _ := pref i
      rcases hy j with hy0 | hy1
      · rw [hy0, show u j = 0 by simp [u, hy0], zero_add]
        exact Finset.sum_nonneg fun j' _ ↦ (hxbin i j').nonneg
      · by_cases hfull : ∑ i' : I, x i' j = (c j : ℝ)
        · rw [hy1, show u j = 1 by simp [u, hy1, hfull]]
          linarith [show 0 ≤ ∑ j' with j' ≤ j, x i j' from
            Finset.sum_nonneg fun j' _ ↦ (hxbin i j').nonneg]
        · have hcol := sum_eq_card_fiber_of_assign hassign j
          have hlt := Nat.lt_of_le_of_ne ((isFeasibleAlloc_iff.mp hfeas).2 j)
            fun heq ↦ hfull (by rw [hcol]; exact_mod_cast heq)
          have hle : assign i ≤ j := le_of_not_gt fun hgt ↦
            hnocust i (isBlockingCustomer_iff.mpr ⟨j, hgt, hy1, hlt⟩)
          rw [hy1, show u j = 0 by simp [u, hy1, hfull], zero_add]
          exact (sum_filter_le_assignIndicator_eq_one pref hassign hle).ge

/-- Corollary: every `(CFLCP)_CS^R`-feasible `(y, u, x)` represents a customer stable
allocation. -/
theorem IsCFLCPCSRFeasible.isCustomerStableSol [DecidableEq J] {c : J → ℕ}
    {pref : I → LinearOrder J} {y u : J → ℝ} {x : I → J → ℝ}
    (h : IsCFLCPCSRFeasible c pref y u x) : IsCustomerStableSol c pref y x :=
  exists_isCFLCPCSRFeasible_iff_isCustomerStableSol.mp ⟨u, h⟩

/-- **Proposition 3:** For fixed binary `(y, u)` admitting at least one relaxed
feasible allocation, the `x`-relaxation of `(CFLCP)_CS^R` attains its minimum over `cflcpObj f g y`
at a binary allocation `x` satisfying `IsCFLCPCSRFeasible c pref y u x`. -/
theorem isCFLCPCSR_x_relaxation_integral {c : J → ℕ} {pref : I → LinearOrder J} {y u : J → ℝ}
    (hy : IsBinaryVec y) (hu : IsBinaryVec u)
    (hne : ∃ x₀ : I → J → ℝ, IsCFLCPCSRRelaxedFeasible c pref y u x₀)
    (f : J → ℝ) (g : I → J → ℝ) :
    ∃ x : I → J → ℝ,
      IsCFLCPCSRFeasible c pref y u x ∧
        ∀ x' : I → J → ℝ, IsCFLCPCSRRelaxedFeasible c pref y u x' →
          cflcpObj f g y x ≤ cflcpObj f g y x' := by
  classical
  let J₂ : Finset J := Finset.univ.filter fun j ↦ y j = 1 ∧ u j = 0
  let fav : ∀ (i : I) (hJ₂ : J₂.Nonempty), J := fun i hJ₂ ↦ let _ := pref i; J₂.min' hJ₂
  have fav_mem (i : I) (hJ₂ : J₂.Nonempty) : fav i hJ₂ ∈ J₂ :=
    let _ := pref i; J₂.min'_mem hJ₂
  have fav_le (i : I) (hJ₂ : J₂.Nonempty) {j : J} (hj : j ∈ J₂) : (pref i).le (fav i hJ₂) j :=
    let _ := pref i; J₂.min'_le j hj
  let u_box : I × J → ℤ := fun e ↦
    if y e.2 = 1 ∧ ∀ hJ₂ : J₂.Nonempty, (pref e.1).le e.2 (fav e.1 hJ₂) then 1 else 0
  let A₁ : Matrix I (I × J) ℤ := Matrix.of fun i e ↦ if i = e.1 then 1 else 0
  let A₂ : Matrix J (I × J) ℤ := Matrix.of fun j e ↦ if j = e.2 then 1 else 0
  let A : Matrix (I ⊕ J) (I × J) ℤ := Matrix.fromRows A₁ A₂
  let b₁ : I ⊕ J → ℤ := Sum.elim (fun _ ↦ 1) (fun j ↦ if u j = 1 then (c j : ℤ) else 0)
  let b₂ : I ⊕ J → ℤ := Sum.elim (fun _ ↦ 1)
    (fun j ↦ (if y j = 1 then (c j : ℤ) - 1 else 0) + (if u j = 1 then 1 else 0))
  have hA_TU : A.IsTotallyUnimodular := by
    refine Matrix.isTotallyUnimodular_fromRows_of_colUnique
      (fun i e ↦ by by_cases h : i = e.1 <;> simp [A₁, h])
      (fun j e ↦ by by_cases h : j = e.2 <;> simp [A₂, h])
      (fun e i₁ i₂ h₁ h₂ ↦ ?_) (fun e j₁ j₂ h₁ h₂ ↦ ?_)
    · exact (by by_contra h; simp [A₁, h] at h₁ : i₁ = e.1).trans
        (by by_contra h; simp [A₁, h] at h₂ : i₂ = e.1).symm
    · exact (by by_contra h; simp [A₂, h] at h₁ : j₁ = e.2).trans
        (by by_contra h; simp [A₂, h] at h₂ : j₂ = e.2).symm
  have hmul_row (v : I × J → ℝ) (i : I) :
      (A.map (Int.cast : ℤ → ℝ) *ᵥ v) (Sum.inl i) = ∑ j : J, v (i, j) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; simp [A, A₁, apply_ite]
  have hmul_col (v : I × J → ℝ) (j : J) :
      (A.map (Int.cast : ℤ → ℝ) *ᵥ v) (Sum.inr j) = ∑ i : I, v (i, j) := by
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]; simp [A, A₂, apply_ite]
  have hb₁_inr (j : J) : (b₁ (Sum.inr j) : ℝ) = (c j : ℝ) * u j := by
    rcases hu j with h0 | h1 <;> [simp [b₁, h0]; simp [b₁, h1]]
  have hb₂_inr (j : J) : (b₂ (Sum.inr j) : ℝ) = ((c j : ℝ) - 1) * y j + u j := by
    rcases hy j with hy' | hy' <;> rcases hu j with hu' | hu' <;> simp [b₂, hy', hu']
  have hu_le1 (e : I × J) : (u_box e : ℝ) ≤ 1 := by dsimp only [u_box]; split_ifs <;> norm_num
  have hiff (v : I × J → ℝ) : IsCFLCPCSRRelaxedFeasible c pref y u (Function.curry v) ↔
      (fun _ : I × J ↦ ((0 : ℤ) : ℝ)) ≤ v ∧ v ≤ (fun e ↦ (u_box e : ℝ)) ∧
        (fun r ↦ (b₁ r : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ v ∧
        A.map (Int.cast : ℤ → ℝ) *ᵥ v ≤ (fun r ↦ (b₂ r : ℝ)) := by
    rw [isCFLCPCSRRelaxedFeasible_iff]
    constructor
    · rintro ⟨-, -, hv01, hrow, hcap1, hcap0, hopen, hpref⟩
      refine ⟨fun e ↦ by simpa using (hv01 e.1 e.2).1, fun e ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
      · by_cases hcond : y e.2 = 1 ∧ ∀ hJ₂ : J₂.Nonempty, (pref e.1).le e.2 (fav e.1 hJ₂)
        · simpa [u_box, hcond] using (hv01 e.1 e.2).2
        · dsimp only; rw [show u_box e = 0 by simp [u_box, hcond], Int.cast_zero]
          by_cases hy1 : y e.2 = 1
          · obtain ⟨hJ₂, hnot_le⟩ : ∃ hJ₂ : J₂.Nonempty, ¬ (pref e.1).le e.2 (fav e.1 hJ₂) := by
              by_contra hall; push Not at hall; exact hcond ⟨hy1, hall⟩
            have hmem := fav_mem e.1 hJ₂; have hpi := hpref e.1 (fav e.1 hJ₂)
            rw [(Finset.mem_filter.mp hmem).2.1, (Finset.mem_filter.mp hmem).2.2, zero_add] at hpi
            dsimp only [Function.curry] at hpi; let _ := pref e.1
            have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun j' : J ↦ j' ≤ fav e.1 hJ₂) (fun j' ↦ v (e.1, j'))
            have hrow_i : ∑ j : J, v (e.1, j) = 1 := hrow e.1
            have hle0 : ∑ j' with ¬ j' ≤ fav e.1 hJ₂, v (e.1, j') ≤ 0 := by linarith
            exact (Finset.single_le_sum (fun j' _ ↦ (hv01 e.1 j').1)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_le⟩)).trans hle0
          · exact (hopen e.1 e.2).trans (le_of_eq ((hy e.2).resolve_right hy1))
      · rcases r with i | j
        · dsimp only; rw [hmul_row]; simpa [b₁] using (hrow i).ge
        · dsimp only; rw [hmul_col, hb₁_inr]; exact hcap0 j
      · rcases r with i | j
        · dsimp only; rw [hmul_row]; simpa [b₂] using (hrow i).le
        · dsimp only; rw [hmul_col, hb₂_inr]; exact hcap1 j
    · rintro ⟨hv0, hv_box, hlo, hhi⟩
      have hv0_pt : ∀ i j, 0 ≤ v (i, j) := fun i j ↦ by simpa using hv0 (i, j)
      have hrow_eq : ∀ i, ∑ j : J, v (i, j) = 1 := fun i ↦ le_antisymm
        (by simpa [b₂, hmul_row] using hhi (Sum.inl i))
        (by simpa [b₁, hmul_row] using hlo (Sum.inl i))
      refine ⟨hy, hu, fun i j ↦ ⟨hv0_pt i j, (hv_box (i, j)).trans (hu_le1 (i, j))⟩,
        hrow_eq, fun j ↦ by simpa [hmul_col, hb₂_inr] using hhi (Sum.inr j),
        fun j ↦ by simpa [hmul_col, hb₁_inr] using hlo (Sum.inr j), fun i j ↦ ?_, fun i j ↦ ?_⟩
      · rcases hy j with hy0 | hy1
        · have hle : v (i, j) ≤ (u_box (i, j) : ℝ) := hv_box (i, j)
          rw [show u_box (i, j) = 0 by simp [u_box, hy0], Int.cast_zero] at hle
          exact hle.trans (le_of_eq hy0.symm)
        · rw [hy1]; exact (hv_box (i, j)).trans (hu_le1 (i, j))
      · dsimp only [Function.curry]; let _ := pref i
        rcases hy j with hy0 | hy1
        · rw [hy0]; exact add_nonneg (hu j).nonneg (Finset.sum_nonneg fun j' _ ↦ hv0_pt i j')
        · rcases hu j with hu0 | hu1
          · rw [hy1, hu0, zero_add]
            have hj_mem : j ∈ J₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1, hu0⟩
            have hJ₂ : J₂.Nonempty := ⟨j, hj_mem⟩
            have hfav_le := fav_le i hJ₂ hj_mem
            have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun j' : J ↦ j' ≤ j) (fun j' ↦ v (i, j'))
            have hother0 : ∑ j' with ¬ j' ≤ j, v (i, j') = 0 := Finset.sum_eq_zero fun j' hj' ↦ by
              have hnf : ¬ j' ≤ fav i hJ₂ := fun hle ↦
                (Finset.mem_filter.mp hj').2 (le_trans hle hfav_le)
              have hle0 : v (i, j') ≤ (u_box (i, j') : ℝ) := hv_box (i, j')
              rw [show u_box (i, j') = 0 by
                simp only [u_box, ite_eq_right_iff]; exact fun hc ↦ False.elim (hnf (hc.2 hJ₂)),
                Int.cast_zero] at hle0
              exact le_antisymm hle0 (hv0_pt i j')
            have hrow_i := hrow_eq i; linarith
          · rw [hy1, hu1]; linarith [show 0 ≤ ∑ j' with j' ≤ j, v (i, j') from
              Finset.sum_nonneg fun j' _ ↦ hv0_pt i j']
  have hneP : {v : I × J → ℝ | (fun _ : I × J ↦ ((0 : ℤ) : ℝ)) ≤ v ∧
      v ≤ (fun e ↦ (u_box e : ℝ)) ∧ (fun r ↦ (b₁ r : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ v ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ v ≤ (fun r ↦ (b₂ r : ℝ))}.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨Function.uncurry x₀, (hiff (Function.uncurry x₀)).mp (by simpa [Function.curry_uncurry])⟩
  obtain ⟨v, hvP, hvInt, hvMin⟩ :=
    exists_int_isMinOn_box_inter hA_TU 0 u_box b₁ b₂ hneP (Function.uncurry g)
  have hx_bin : ∀ i, IsBinaryVec (Function.curry v i) := fun i j ↦ by
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hvInt (i, j)
    have hz0 : 0 ≤ z := by
      exact_mod_cast hz.symm ▸ (by simpa using hvP.1 (i, j) : (0 : ℝ) ≤ v (i, j))
    have hz1 : z ≤ 1 := by exact_mod_cast hz.symm ▸ (hvP.2.1 (i, j)).trans (hu_le1 (i, j))
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl
    · left; exact hz.symm.trans Int.cast_zero
    · right; exact hz.symm.trans Int.cast_one
  refine ⟨Function.curry v, ⟨hx_bin, (hiff v).mpr hvP⟩, fun x' hx' ↦ ?_⟩
  have hdot : Function.uncurry g ⬝ᵥ v ≤ Function.uncurry g ⬝ᵥ Function.uncurry x' :=
    hvMin ((hiff (Function.uncurry x')).mp hx')
  have hobj (w : I → J → ℝ) :
      cflcpObj f g y w = (∑ j : J, f j * y j) + Function.uncurry g ⬝ᵥ Function.uncurry w := by
    rw [cflcpObj_def]; congr 1; rw [dotProduct, Fintype.sum_prod_type]; rfl
  rw [hobj (Function.curry v), hobj x', Function.uncurry_curry]; linarith

/-- Corollary of Proposition 3: any relaxed feasible `(y, u, x')` of `(CFLCP)_CS^R` is dominated
in objective value by a binary feasible `(y, u, x)`. -/
theorem exists_isCFLCPCSRFeasible_le_of_relaxed {c : J → ℕ} {pref : I → LinearOrder J}
    {y u : J → ℝ} {x' : I → J → ℝ}
    (h : IsCFLCPCSRRelaxedFeasible c pref y u x') (f : J → ℝ) (g : I → J → ℝ) :
    ∃ x : I → J → ℝ,
      IsCFLCPCSRFeasible c pref y u x ∧ cflcpObj f g y x ≤ cflcpObj f g y x' := by
  obtain ⟨x, hx, hmin⟩ :=
    isCFLCPCSR_x_relaxation_integral (c := c) (pref := pref) h.1 h.2.1 ⟨x', h⟩ f g
  exact ⟨x, hx, hmin x' h⟩

/-- Full-plant indicator `u = (0, 0, 1, 1)` for the Table 2 integer optimal solution. -/
def table2IntOptU : Fin 4 → ℝ := ![0, 0, 1, 1]

lemma table2IntOptU_def : table2IntOptU = (![0, 0, 1, 1] : Fin 4 → ℝ) := by rfl

@[simp, grind =]
lemma table2IntOptU_apply (j : Fin 4) : table2IntOptU j = (![0, 0, 1, 1] : Fin 4 → ℝ) j := by rfl

/-- Explicit non-vacuity witness for `(CFLCP)_CS^R`: the Table 2 integer optimal allocation
`(table2IntOptY, table2IntOptU, assignIndicator table2IntOptAssign)` is binary feasible. -/
theorem table2IntOpt_csr_feasible :
    IsCFLCPCSRFeasible table2Cap table2Pref table2IntOptY table2IntOptU
      (assignIndicator (R := ℝ) table2IntOptAssign) := by
  let x : Fin 8 → Fin 4 → ℝ := assignIndicator (R := ℝ) table2IntOptAssign
  have hxbin : ∀ i, IsBinaryVec (x i) := fun i j ↦ by
    by_cases hij : table2IntOptAssign i = j <;> simp [x, assignIndicator_apply, hij]
  refine ⟨hxbin, fun j ↦ by rw [isBinary_iff]; fin_cases j <;>
      simp [table2IntOptY_def, table2CSWitnessY_def],
    fun j ↦ by rw [isBinary_iff]; fin_cases j <;> simp [table2IntOptU_def],
    fun i j ↦ ⟨(hxbin i j).nonneg, (hxbin i j).le_one⟩, fun i ↦ by simp, ?_, ?_, ?_, ?_⟩
  · intro j; rw [Fin.sum_univ_eight]
    fin_cases j <;> simp [assignIndicator_apply, table2Cap_apply, table2IntOptY_def,
      table2CSWitnessY_def, table2IntOptU_def, table2IntOptAssign_def] <;> norm_num
  · intro j; rw [Fin.sum_univ_eight]
    fin_cases j <;> simp [assignIndicator_apply, table2Cap_apply, table2IntOptU_def,
      table2IntOptAssign_def] <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> simp [assignIndicator_apply,
      table2IntOptY_def, table2CSWitnessY_def, table2IntOptAssign_def]
  · intro i j; dsimp only; rw [Finset.sum_filter, Fin.sum_univ_four]; simp only [table2Pref_le_iff]
    fin_cases j <;> fin_cases i <;> simp [assignIndicator_apply, table2IntOptY_def,
      table2CSWitnessY_def, table2IntOptU_def, table2IntOptAssign_def, table2PrefMat_def] <;>
      norm_num

/-- Full continuous linear relaxation of `(CFLCP)_CS` (`0 ≤ y_j ≤ 1`, `0 ≤ x_{ij} ≤ 1`). -/
def IsCFLCPCSFullRelaxedFeasible (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (x : I → J → ℝ) : Prop :=
  (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧ (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i, ∑ j, x i j = 1) ∧
    (∀ j, ∑ i, x i j ≤ (c j : ℝ) * y j) ∧ (∀ i j, x i j ≤ y j) ∧
    ∀ i j, (c j : ℝ) * y j ≤
      (c j : ℝ) * (let _ := pref i; ∑ j' with j' ≤ j, x i j') + ((∑ i', x i' j) - x i j)

lemma isCFLCPCSFullRelaxedFeasible_def (c : J → ℕ) (pref : I → LinearOrder J)
    (y : J → ℝ) (x : I → J → ℝ) : IsCFLCPCSFullRelaxedFeasible c pref y x =
    ((∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧ (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i, ∑ j, x i j = 1) ∧
      (∀ j, ∑ i, x i j ≤ (c j : ℝ) * y j) ∧ (∀ i j, x i j ≤ y j) ∧
      ∀ i j, (c j : ℝ) * y j ≤ (c j : ℝ) * (let _ := pref i; ∑ j' with j' ≤ j, x i j') +
        ((∑ i', x i' j) - x i j)) := by rfl

@[simp, grind =]
lemma isCFLCPCSFullRelaxedFeasible_iff {c : J → ℕ} {pref : I → LinearOrder J}
    {y : J → ℝ} {x : I → J → ℝ} : IsCFLCPCSFullRelaxedFeasible c pref y x ↔
    (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧ (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i, ∑ j, x i j = 1) ∧
      (∀ j, ∑ i, x i j ≤ (c j : ℝ) * y j) ∧ (∀ i j, x i j ≤ y j) ∧
      ∀ i j, (c j : ℝ) * y j ≤ (c j : ℝ) * (let _ := pref i; ∑ j' with j' ≤ j, x i j') +
        ((∑ i', x i' j) - x i j) := by exact Iff.rfl

/-- Full continuous linear relaxation of `(CFLCP)_CS^R` (`0 ≤ y_j, u_j ≤ 1`,
`0 ≤ x_{ij} ≤ 1`). -/
def IsCFLCPCSRFullRelaxedFeasible (c : J → ℕ) (pref : I → LinearOrder J)
    (y u : J → ℝ) (x : I → J → ℝ) : Prop :=
  (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧ (∀ j, 0 ≤ u j ∧ u j ≤ 1) ∧
    (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i, ∑ j, x i j = 1) ∧
    (∀ j, ∑ i, x i j ≤ ((c j : ℝ) - 1) * y j + u j) ∧
    (∀ j, (c j : ℝ) * u j ≤ ∑ i, x i j) ∧ (∀ i j, x i j ≤ y j) ∧
    ∀ i j, y j ≤ u j + (let _ := pref i; ∑ j' with j' ≤ j, x i j')

lemma isCFLCPCSRFullRelaxedFeasible_def (c : J → ℕ) (pref : I → LinearOrder J)
    (y u : J → ℝ) (x : I → J → ℝ) : IsCFLCPCSRFullRelaxedFeasible c pref y u x =
    ((∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧ (∀ j, 0 ≤ u j ∧ u j ≤ 1) ∧
      (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i, ∑ j, x i j = 1) ∧
      (∀ j, ∑ i, x i j ≤ ((c j : ℝ) - 1) * y j + u j) ∧
      (∀ j, (c j : ℝ) * u j ≤ ∑ i, x i j) ∧ (∀ i j, x i j ≤ y j) ∧
      ∀ i j, y j ≤ u j + (let _ := pref i; ∑ j' with j' ≤ j, x i j')) := by rfl

@[simp, grind =]
lemma isCFLCPCSRFullRelaxedFeasible_iff {c : J → ℕ} {pref : I → LinearOrder J}
    {y u : J → ℝ} {x : I → J → ℝ} : IsCFLCPCSRFullRelaxedFeasible c pref y u x ↔
    (∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧ (∀ j, 0 ≤ u j ∧ u j ≤ 1) ∧
      (∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) ∧ (∀ i, ∑ j, x i j = 1) ∧
      (∀ j, ∑ i, x i j ≤ ((c j : ℝ) - 1) * y j + u j) ∧
      (∀ j, (c j : ℝ) * u j ≤ ∑ i, x i j) ∧ (∀ i j, x i j ≤ y j) ∧
      ∀ i j, y j ≤ u j + (let _ := pref i; ∑ j' with j' ≤ j, x i j') := by exact Iff.rfl

/-- Every partial-LP-relaxed feasible `(y, x)` of `(CFLCP)_CS` is also full-LP-relaxed
feasible. -/
theorem IsCFLCPCSRelaxedFeasible.isCFLCPCSFullRelaxedFeasible {c : J → ℕ}
    {pref : I → LinearOrder J} {y : J → ℝ} {x : I → J → ℝ}
    (h : IsCFLCPCSRelaxedFeasible c pref y x) : IsCFLCPCSFullRelaxedFeasible c pref y x := by
  obtain ⟨hy, hx01, hrow, hcap, hopen, hpref⟩ := isCFLCPCSRelaxedFeasible_iff.mp h
  exact isCFLCPCSFullRelaxedFeasible_iff.mpr
    ⟨fun j ↦ ⟨(hy j).nonneg, (hy j).le_one⟩, hx01, hrow, hcap, hopen, hpref⟩

/-- Non-vacuity witness: `table2CSWitness` is full-LP-relaxed feasible for `(CFLCP)_CS`. -/
theorem table2CSWitness_fullRelaxed_feasible :
    IsCFLCPCSFullRelaxedFeasible table2Cap table2Pref table2CSWitnessY table2CSWitnessX :=
  table2CSWitness_relaxed_feasible.isCFLCPCSFullRelaxedFeasible

/-- Every full-LP-relaxed feasible `(y, x)` of `(CFLCP)_CS` extends (via
`u j = (∑ i, x i j) / c j` when `c j ≠ 0` and `u j = y j` when `c j = 0`) to a
full-LP-relaxed feasible solution `(y, u, x)` of `(CFLCP)_CS^R` satisfying
`(c j : ℝ) * u j = ∑ i, x i j` and having the same `cflcpObj`. -/
theorem exists_fullRelaxed_csr_of_cs {c : J → ℕ} {pref : I → LinearOrder J}
    {y : J → ℝ} {x : I → J → ℝ} (h : IsCFLCPCSFullRelaxedFeasible c pref y x) :
    ∃ u : J → ℝ, IsCFLCPCSRFullRelaxedFeasible c pref y u x ∧
      ∀ j, (c j : ℝ) * u j = ∑ i, x i j := by
  obtain ⟨hy01, hx01, hrow, hcap, hopen, hpref⟩ := isCFLCPCSFullRelaxedFeasible_iff.mp h
  let u : J → ℝ := fun j ↦ if c j = 0 then y j else (∑ i : I, x i j) / (c j : ℝ)
  have hu_mul : ∀ j, (c j : ℝ) * u j = ∑ i : I, x i j := fun j ↦ by
    by_cases hc0 : c j = 0
    · have h0 : ∑ i : I, x i j = 0 := by
        have hnonneg : 0 ≤ ∑ i : I, x i j := Finset.sum_nonneg fun i _ ↦ (hx01 i j).1
        have hle0 : ∑ i : I, x i j ≤ 0 := by simpa [hc0] using hcap j
        linarith
      simp [u, hc0, h0]
    · have hne : (c j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
      simp [u, hc0, mul_div_cancel₀ _ hne]
  refine ⟨u, isCFLCPCSRFullRelaxedFeasible_iff.mpr
    ⟨hy01, fun j ↦ ?_, hx01, hrow, fun j ↦ ?_, fun j ↦ le_of_eq (hu_mul j), hopen, fun i j ↦ ?_⟩,
    hu_mul⟩
  · by_cases hc0 : c j = 0
    · simpa [u, hc0] using hy01 j
    · have hcpos : (0 : ℝ) < (c j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
      have hsum_le : ∑ i : I, x i j ≤ (c j : ℝ) := by
        nlinarith [hcap j, (hy01 j).2, hcpos]
      simpa [u, hc0] using
        ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (hx01 i j).1) (le_of_lt hcpos),
          (div_le_one hcpos).mpr hsum_le⟩
  · by_cases hc0 : c j = 0
    · have h0 : ∑ i : I, x i j = 0 := by simpa [hc0] using (hu_mul j).symm
      simp [u, hc0, h0]
    · have hcpos : (0 : ℝ) < (c j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
      have huy : u j ≤ y j := le_of_mul_le_mul_left ((hu_mul j).le.trans (hcap j)) hcpos
      have hc1 : (0 : ℝ) ≤ (c j : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (c j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc0
        linarith
      nlinarith [hu_mul j]
  · by_cases hc0 : c j = 0
    · have hpn : 0 ≤ (let _ := pref i; ∑ j' with j' ≤ j, x i j') :=
        Finset.sum_nonneg fun j' _ ↦ (hx01 i j').1
      simp only [u, hc0, ↓reduceIte]; linarith
    · have hcpos : (0 : ℝ) < (c j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
      exact le_of_mul_le_mul_left (by linarith [hpref i j, (hx01 i j).1, hu_mul j]) hcpos

/-- Counterexample refuting the Section 6 (`CFLP_with_preferences-FINAL.tex:716`,
`arXiv:2507.21944v1`) claim that every `(CFLCP)_CS^R` full-LP-relaxed solution with
`(c_j : ℝ) * u_j = ∑_i x_{ij}` is full-LP-relaxed feasible for `(CFLCP)_CS` and that both models
share the same root LP relaxation bound. On `I = Fin 3`, `J = Fin 2` with `c_j = 2`, the
`(CFLCP)_CS^R` LP witness attains objective `39 / 4`, whereas `(y', xR)` is infeasible for
`(CFLCP)_CS` for every `y'` and every `(CFLCP)_CS` full-LP-relaxed solution has objective at
least `34 / 3 > 39 / 4`. -/
theorem l716_csr_fullRelaxed_counterexample :
    ∃ (c : Fin 2 → ℕ) (pref : Fin 3 → LinearOrder (Fin 2)) (f : Fin 2 → ℝ)
      (g : Fin 3 → Fin 2 → ℝ) (yR uR : Fin 2 → ℝ) (xR : Fin 3 → Fin 2 → ℝ),
      (∀ j, 0 < c j ∧ c j < Fintype.card (Fin 3)) ∧
      (∀ j, 0 < f j) ∧ (∀ i j, 0 < g i j) ∧
      IsCFLCPCSRFullRelaxedFeasible c pref yR uR xR ∧
      (∀ j, (c j : ℝ) * uR j = ∑ i, xR i j) ∧
      ¬ IsCFLCPCSFullRelaxedFeasible c pref yR xR ∧
      (∀ y', ¬ IsCFLCPCSFullRelaxedFeasible c pref y' xR) ∧
      cflcpObj f g yR xR = 39 / 4 ∧
      (∀ yS xS, IsCFLCPCSFullRelaxedFeasible c pref yS xS → 34 / 3 ≤ cflcpObj f g yS xS) ∧
      (∀ yS xS, IsCFLCPCSFullRelaxedFeasible c pref yS xS →
        cflcpObj f g yR xR < cflcpObj f g yS xS) := by
  let c : Fin 2 → ℕ := fun _ ↦ 2
  let pref : Fin 3 → LinearOrder (Fin 2) := fun _ ↦ inferInstance
  let f : Fin 2 → ℝ := ![1, 1]
  let g : Fin 3 → Fin 2 → ℝ := ![![1, 100], ![11, 1], ![11, 1]]
  let yR : Fin 2 → ℝ := ![1, 3 / 4]
  let uR : Fin 2 → ℝ := ![3 / 4, 3 / 4]
  let xR : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![1 / 4, 3 / 4], ![1 / 4, 3 / 4]]
  have hcsr : IsCFLCPCSRFullRelaxedFeasible c pref yR uR xR := by
    rw [isCFLCPCSRFullRelaxedFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; fin_cases j <;> simp [yR]; norm_num
    · intro j; fin_cases j <;> simp [uR] <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> simp [xR] <;> norm_num
    · intro i; rw [Fin.sum_univ_two]; fin_cases i <;> simp [xR] <;> norm_num
    · intro j; rw [Fin.sum_univ_three]; fin_cases j <;> simp [c, yR, uR, xR] <;> norm_num
    · intro j; rw [Fin.sum_univ_three]; fin_cases j <;> simp [c, uR, xR] <;> norm_num
    · intro i j; fin_cases i <;> fin_cases j <;> simp [yR, xR] <;> norm_num
    · intro i j; dsimp only; rw [Finset.sum_filter, Fin.sum_univ_two]
      fin_cases j <;> fin_cases i <;> simp [pref, yR, uR, xR] <;> norm_num
  have hu_eq : ∀ j, (c j : ℝ) * uR j = ∑ i, xR i j := fun j ↦ by
    rw [Fin.sum_univ_three]; fin_cases j <;> simp [c, uR, xR] <;> norm_num
  have hno_cs : ∀ y', ¬ IsCFLCPCSFullRelaxedFeasible c pref y' xR := fun y' hy' ↦ by
    obtain ⟨hy01, -, -, -, hopen, hpref⟩ := isCFLCPCSFullRelaxedFeasible_iff.mp hy'
    have hy0_ge : 1 ≤ y' 0 := by simpa [xR] using hopen 0 0
    have hy0_le : y' 0 ≤ 1 := (hy01 0).2
    have hp := hpref 1 0
    dsimp only at hp
    rw [Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_three] at hp
    simp only [pref, c, xR] at hp
    norm_num at hp
    linarith
  have hobjR : cflcpObj f g yR xR = 39 / 4 := by
    rw [cflcpObj_def, Fin.sum_univ_two, Fin.sum_univ_three]
    simp [Fin.sum_univ_two, f, g, yR, xR]
    norm_num
  have hcs_lb : ∀ yS xS, IsCFLCPCSFullRelaxedFeasible c pref yS xS →
      34 / 3 ≤ cflcpObj f g yS xS := fun yS xS hS ↦ by
    obtain ⟨hy01, -, hrow, hcap, hopen, hpref⟩ := isCFLCPCSFullRelaxedFeasible_iff.mp hS
    have hrow0 : xS 0 0 + xS 0 1 = 1 := by simpa [Fin.sum_univ_two] using hrow 0
    have hrow1 : xS 1 0 + xS 1 1 = 1 := by simpa [Fin.sum_univ_two] using hrow 1
    have hrow2 : xS 2 0 + xS 2 1 = 1 := by simpa [Fin.sum_univ_two] using hrow 2
    have hcap1 : xS 0 1 + xS 1 1 + xS 2 1 ≤ 2 * yS 1 := by
      simpa [Fin.sum_univ_three, c] using hcap 1
    have hpref10 : 2 * yS 0 ≤ 2 * xS 1 0 + (xS 0 0 + xS 1 0 + xS 2 0 - xS 1 0) := by
      have hp := hpref 1 0; dsimp only at hp
      rw [Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_three] at hp
      simpa [pref, c] using hp
    have hpref20 : 2 * yS 0 ≤ 2 * xS 2 0 + (xS 0 0 + xS 1 0 + xS 2 0 - xS 2 0) := by
      have hp := hpref 2 0; dsimp only at hp
      rw [Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_three] at hp
      simpa [pref, c] using hp
    have hopen00 : xS 0 0 ≤ yS 0 := hopen 0 0
    have hy0_le1 : yS 0 ≤ 1 := (hy01 0).2
    rw [cflcpObj_def, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [Fin.sum_univ_two, f, g, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith
  refine ⟨c, pref, f, g, yR, uR, xR, fun j ↦ by fin_cases j <;> simp [c],
    fun j ↦ by fin_cases j <;> simp [f], fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [g],
    hcsr, hu_eq, hno_cs yR, hno_cs, hobjR, hcs_lb, fun yS xS hS ↦ by linarith [hcs_lb yS xS hS]⟩

end ModelCSR

end Papers.arxiv_2507_21944
