module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Armbruster, Lars Rohwedder,
   Stefan Weltge, Andreas Wiese, Ruilong Zhang, "Multiplicative assignment with upgrades",
   arXiv:2504.07663 (v1), https://arxiv.org/abs/2504.07663v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07663.VertexDecomposition
public import Papers.arxiv_2504_07663.Redistribution
public import Papers.arxiv_2504_07663.CycleContraction

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Multiplicative Assignment with Upgrades: Integrality of All Optimal Vertices

Formalizes the sufficient condition under which every optimal extreme point (vertex) of the LP
relaxation `P(k)` is integral — namely, pairwise distinctness of all supplier unit costs
`(b_i)_{i ∈ I}` and `(c_i)_{i ∈ I}` together with pairwise distinctness of all customer demands
`(d_j)_{j ∈ J}` — as well as the `3 × 3` sharpness witness showing that distinct demands alone do
not prevent fractional optimal vertices, from Section 3.2 of Alexander Armbruster, Lars Rohwedder,
Stefan Weltge, Andreas Wiese, and Ruilong Zhang, *Multiplicative assignment with upgrades*
(`arXiv:2504.07663v1`).

## Main declarations

* `Papers.arxiv_2504_07663.fig4Inst`, `Papers.arxiv_2504_07663.fig4FracVec`,
  `Papers.arxiv_2504_07663.fig4FracVec_not_isIntegralVec`,
  `Papers.arxiv_2504_07663.isOptimalLP_fig4FracVec`,
  `Papers.arxiv_2504_07663.fig4FracVec_mem_extremePoints`: concrete `3 × 3` instance with
  pairwise distinct customer demands `d = ![3, 2, 1]` and repeated supplier unit costs admitting a
  fractional optimal extreme point of `P(1)`.
* `Papers.arxiv_2504_07663.isSimpleSet_of_isOptimalPair_of_injective`,
  `Papers.arxiv_2504_07663.isCleanPair_of_isOptimalPair_of_injective`: under pairwise distinct
  supplier unit costs and customer demands, both sets in any optimal pair `(A, B)` are simple and
  `(A, B)` is clean.
* `Papers.arxiv_2504_07663.zeroDemandNonUnivUpgradeInst`,
  `Papers.arxiv_2504_07663.zeroDemandNonUnivUpgradeCounterexample`: counterexample to the
  intermediate universal claim for arbitrary subsets `S ⊆ I` in the presence of a unique
  zero-demand customer.
* `Papers.arxiv_2504_07663.redistribution_cost_add_eq`,
  `Papers.arxiv_2504_07663.abs_card_straddling_sub_le_one`: equality
  `cost(A') + cost(B') = cost(A) + cost(B)` for alternating redistributions of optimal pairs, and
  the resulting bound `||straddle_A(t)| - |straddle_B(t)|| ≤ 1` at every non-threshold `t`.
* `Papers.arxiv_2504_07663.optMatching_rank_eq_card_lt`,
  `Papers.arxiv_2504_07663.satisfiesCycleContractionHyp_of_isOptimalPair`,
  `Papers.arxiv_2504_07663.difference_of_one_per_cycle`: exact rank formula for optimal
  matchings, verification of the three bipartite cycle-contraction invariants, and the per-cycle
  upgrade balance `||A ∩ C| - |B ∩ C|| ≤ 1`.
* `Papers.arxiv_2504_07663.allOptimalVertices_integral`: when `Sum.elim inst.b inst.c` and
  `inst.d` are both injective, every optimal extreme point of `lpPolytope inst` is
  `{0, 1}`-integral.

## Source correspondence

* `main.tex`, Section 3 (`\label{thm:AllOptimalVerticesAreInteger}`,
  lines 397–402) and Section 3.2 (`\label{secAllIntegral}`, lines 750–926):
  * Sharpness example without distinct supplier costs (`\Cref{fig:fractional-opt-2}`,
    lines 759–773): `fig4Inst`, `fig4Perm0`, `fig4Perm2`, `fig4FracVec`, `fig4IntVec0`,
    `fig4IntVec2`, `fig4FracVec_not_isIntegralVec`, `isOptimalLP_fig4FracVec`,
    `isOptimalLP_fig4IntVec0`, `isOptimalLP_fig4IntVec2`, `fig4FracVec_mem_extremePoints`.
  * Redistribution cost equality `\label{lem:InequalityNotStrict}` (lines 783–798):
    `redistribution_cost_add_eq`.
  * Straddling-interval count bound `\label{Lemt}` (lines 799–811):
    `abs_card_straddling_sub_le_one`.
  * Simplicity and cleanliness of `(A, B)` (lines 872–885):
    `isSimpleSet_of_isOptimalPair_of_injective`, `isCleanPair_of_isOptimalPair_of_injective`.
  * Verification of `\label{lem:DifferenceOfOnePerCycleInductionHypothesis}` and proof of
    `\label{lem:DifferenceOfOnePerCycle}` (lines 816–818, 844–926):
    `optMatching_rank_eq_card_lt`, `satisfiesCycleContractionHyp_of_isOptimalPair`,
    `difference_of_one_per_cycle`.
  * Proof of `\label{thm:AllOptimalVerticesAreInteger}` (lines 820–826):
    `allOptimalVertices_integral`.

## Formalization Notes

* In `main.tex` (line 874), when arguing that `A` and `B` are simple
  in the presence of a unique zero-demand customer `j̄`, an intermediate sentence states for an
  arbitrary subset `S ⊆ I` that an optimal assignment upgrading `S` assigns `j̄` to an upgraded
  supplier only if all suppliers are upgraded (`S = I`). For arbitrary `S ⊆ I`, this intermediate
  statement does not hold (`zeroDemandNonUnivUpgradeCounterexample` on `Fin 2` with
  `b = ![2, 0]`, `c = ![3, 1]`, `d = ![1, 0]`, `k = 1`, and `S = {0} ≠ Finset.univ`, where every
  optimal matching for `S` assigns upgraded supplier `0 ∈ S` to zero-demand customer `1`). However,
  for every optimal pair `(A, B)`, upgrading one non-upgraded positive-demand supplier outside `A`
  establishes `cost(B) < optLPVal < cost(A)` directly, which forces `A' = A` and `B' = B` under
  simplification (`isSimpleSet_of_isOptimalPair_of_injective`), so both `A` and `B` are indeed
  simple without any change to the hypotheses or conclusion. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_07663

open Finset Function

/-! ### Fractional optimal vertex witness without distinct supplier costs -/

section Fig4SharpnessWitness

/-- Concrete `3 × 3` assignment instance with pairwise distinct customer demands `d = ![3, 2, 1]`,
upgrade budget `k = 1`, and repeated supplier unit costs `b = ![0, 1, 1]`, `c = ![1, 1, 4]`. -/
def fig4Inst : AssignmentInstance (Fin 3) (Fin 3) where
  b := ![0, 1, 1]
  c := ![1, 1, 4]
  d := ![3, 2, 1]
  k := 1
  b_nonneg := fun i ↦ by fin_cases i <;> norm_num
  b_le_c := fun i ↦ by fin_cases i <;> norm_num
  d_nonneg := fun j ↦ by fin_cases j <;> norm_num
  k_le_card := by decide

/-- In `fig4Inst`, all customer demands are pairwise distinct. -/
theorem fig4Inst_d_injective : Function.Injective fig4Inst.d := by
  intro j₁ j₂ h
  fin_cases j₁ <;> fin_cases j₂ <;> simp [fig4Inst] at h ⊢

/-- In `fig4Inst`, the combined family of upgraded and regular supplier unit costs is not pairwise
distinct (`b 1 = 1 = c 0`). -/
theorem fig4Inst_bc_not_injective : ¬ Function.Injective (Sum.elim fig4Inst.b fig4Inst.c) := by
  intro hinj
  have h : Sum.elim fig4Inst.b fig4Inst.c (Sum.inl 1) =
      Sum.elim fig4Inst.b fig4Inst.c (Sum.inr 0) := by simp [fig4Inst]
  exact absurd (hinj h) (by decide)

/-- Perfect matching `0 ↦ 1, 1 ↦ 0, 2 ↦ 2` on `Fin 3` used for the `0`-upgrade endpoint in
`fig4FracVec`. -/
def fig4Perm0 : Fin 3 ≃ Fin 3 :=
  Equiv.swap 0 1

/-- Perfect matching `0 ↦ 0, 1 ↦ 2, 2 ↦ 1` on `Fin 3` used for the `2`-upgrade endpoint in
`fig4FracVec`. -/
def fig4Perm2 : Fin 3 ≃ Fin 3 :=
  Equiv.swap 1 2

/-- Fractional edge vector on `Fin 3 × Fin 3` equal to the midpoint of `chiMatching ∅ fig4Perm0`
and `chiMatching {0, 2} fig4Perm2`, supported on a single alternating six-cycle with weight `1 / 2`
on each cycle edge. -/
noncomputable def fig4FracVec : AssignEdge (Fin 3) (Fin 3) → ℝ :=
  (1 / 2 : ℝ) • chiMatching ∅ fig4Perm0 +
    (1 / 2 : ℝ) • chiMatching ({0, 2} : Finset (Fin 3)) fig4Perm2

/-- Integral edge vector on `Fin 3 × Fin 3` upgrading supplier `0` and matching `i ↦ i`. -/
def fig4IntVec0 : AssignEdge (Fin 3) (Fin 3) → ℝ :=
  chiMatching ({0} : Finset (Fin 3)) (Equiv.refl (Fin 3))

/-- Integral edge vector on `Fin 3 × Fin 3` upgrading supplier `2` under `fig4Perm2`. -/
def fig4IntVec2 : AssignEdge (Fin 3) (Fin 3) → ℝ :=
  chiMatching ({2} : Finset (Fin 3)) fig4Perm2

private lemma fig4FracVec_mem_lpPolytope : fig4FracVec ∈ lpPolytope fig4Inst := by
  rw [mem_lpPolytope_iff]
  refine ⟨convex_matchingPolytope (chiMatching_mem_matchingPolytope ∅ fig4Perm0)
    (chiMatching_mem_matchingPolytope ({0, 2} : Finset (Fin 3)) fig4Perm2)
    (by norm_num) (by norm_num) (by norm_num), ?_⟩
  rw [fig4FracVec, redWeight_add, redWeight_smul, redWeight_smul,
    redWeight_chiMatching, redWeight_chiMatching]
  have hcard : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  simp only [Finset.card_empty, hcard, Nat.cast_zero, Nat.cast_ofNat, fig4Inst]
  norm_num

private lemma lpObj_fig4FracVec : lpObj fig4Inst fig4FracVec = 6 := by
  rw [fig4FracVec, lpObj_add, lpObj_smul, lpObj_smul, lpObj_chiMatching, lpObj_chiMatching,
    AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def]
  simp [fig4Inst, fig4Perm0, fig4Perm2, Equiv.swap_apply_def, Fin.sum_univ_three]
  norm_num

/-- The fractional edge vector `fig4FracVec` is not `{0, 1}`-integral. -/
theorem fig4FracVec_not_isIntegralVec : ¬ isIntegralVec fig4FracVec := by
  rw [isIntegralVec_iff]
  intro hint
  have hval : fig4FracVec (redEdge 0 0) = 1 / 2 := by
    simp [fig4FracVec, fig4Perm0, fig4Perm2, Equiv.swap_apply_def]
  rcases hint (redEdge 0 0) with h0 | h1 <;> linarith

/-- The fractional edge vector `fig4FracVec` is an optimal LP solution for `fig4Inst` (achieving
objective value `6`). -/
theorem isOptimalLP_fig4FracVec : IsOptimalLP fig4Inst fig4FracVec := by
  rw [isOptimalLP_iff]
  refine ⟨fig4FracVec_mem_lpPolytope, fun w hw ↦ ?_⟩
  rw [lpObj_fig4FracVec]
  obtain ⟨hw_mp, hw_red⟩ := mem_lpPolytope_iff.mp hw
  obtain ⟨hw_nn, hw_col, hw_row⟩ := mem_matchingPolytope_iff.mp hw_mp
  let u : Fin 3 → ℝ := ![1, 1, 4]
  let v : Fin 3 → ℝ := ![2, 1, 0]
  have hred_dual : ∀ i j : Fin 3, u i + v j - 3 ≤ fig4Inst.b i * fig4Inst.d j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [u, v, fig4Inst] <;> norm_num
  have hblue_dual : ∀ i j : Fin 3, u i + v j ≤ fig4Inst.c i * fig4Inst.d j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [u, v, fig4Inst] <;> norm_num
  have hterm : ∀ i j : Fin 3,
      u i * (w (redEdge i j) + w (blueEdge i j)) +
        v j * (w (redEdge i j) + w (blueEdge i j)) - 3 * w (redEdge i j) ≤
      fig4Inst.b i * fig4Inst.d j * w (redEdge i j) +
        fig4Inst.c i * fig4Inst.d j * w (blueEdge i j) := by
    intro i j
    have h1 := mul_le_mul_of_nonneg_right (hred_dual i j) (hw_nn (redEdge i j))
    have h2 := mul_le_mul_of_nonneg_right (hblue_dual i j) (hw_nn (blueEdge i j))
    linarith
  have hsum_le :
      ∑ i : Fin 3, ∑ j : Fin 3,
        (u i * (w (redEdge i j) + w (blueEdge i j)) +
          v j * (w (redEdge i j) + w (blueEdge i j)) - 3 * w (redEdge i j)) ≤
      lpObj fig4Inst w := by
    rw [lpObj_def]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
  have hlhs :
      ∑ i : Fin 3, ∑ j : Fin 3,
        (u i * (w (redEdge i j) + w (blueEdge i j)) +
          v j * (w (redEdge i j) + w (blueEdge i j)) - 3 * w (redEdge i j)) =
      (∑ i : Fin 3, u i * ∑ j : Fin 3, (w (redEdge i j) + w (blueEdge i j))) +
        (∑ j : Fin 3, v j * ∑ i : Fin 3, (w (redEdge i j) + w (blueEdge i j))) -
        3 * redWeight w := by
    rw [redWeight_def]
    simp only [Fin.sum_univ_three]
    ring
  have hu_sum : ∑ i : Fin 3, u i * ∑ j : Fin 3, (w (redEdge i j) + w (blueEdge i j)) = 6 := by
    simp_rw [hw_row, mul_one]; simp [u, Fin.sum_univ_three]; norm_num
  have hv_sum : ∑ j : Fin 3, v j * ∑ i : Fin 3, (w (redEdge i j) + w (blueEdge i j)) = 3 := by
    simp_rw [hw_col, mul_one]; simp [v, Fin.sum_univ_three]; norm_num
  have hred_le1 : redWeight w ≤ 1 := by simpa [fig4Inst] using hw_red
  linarith

/-- Upgrading supplier `0` alone yields an integral optimal LP solution of cost `6` for
`fig4Inst`. -/
theorem isOptimalLP_fig4IntVec0 : IsOptimalLP fig4Inst fig4IntVec0 := by
  rw [isOptimalLP_iff]
  refine ⟨(chiMatching_mem_lpPolytope_iff fig4Inst {0} (Equiv.refl (Fin 3))).mpr (by decide),
    fun w hw ↦ ?_⟩
  have hobj : lpObj fig4Inst fig4IntVec0 = 6 := by
    rw [fig4IntVec0, lpObj_chiMatching, AssignmentInstance.matchingObj_def]
    simp [fig4Inst, Fin.sum_univ_three]; norm_num
  rw [hobj, ← lpObj_fig4FracVec]
  exact ((isOptimalLP_iff fig4Inst fig4FracVec).mp isOptimalLP_fig4FracVec).2 w hw

/-- Upgrading supplier `2` alone under `fig4Perm2` also yields an integral optimal LP solution of
cost `6` for `fig4Inst`. -/
theorem isOptimalLP_fig4IntVec2 : IsOptimalLP fig4Inst fig4IntVec2 := by
  rw [isOptimalLP_iff]
  refine ⟨(chiMatching_mem_lpPolytope_iff fig4Inst {2} fig4Perm2).mpr (by decide),
    fun w hw ↦ ?_⟩
  have hobj : lpObj fig4Inst fig4IntVec2 = 6 := by
    rw [fig4IntVec2, lpObj_chiMatching, AssignmentInstance.matchingObj_def]
    simp [fig4Inst, fig4Perm2, Equiv.swap_apply_def, Fin.sum_univ_three]; norm_num
  rw [hobj, ← lpObj_fig4FracVec]
  exact ((isOptimalLP_iff fig4Inst fig4FracVec).mp isOptimalLP_fig4FracVec).2 w hw

/-- The fractional optimal solution `fig4FracVec` is an extreme point (vertex) of
`lpPolytope fig4Inst`, showing that distinct customer demands alone do not force all optimal
vertices to be integral. -/
theorem fig4FracVec_mem_extremePoints :
    fig4FracVec ∈ Set.extremePoints ℝ (lpPolytope fig4Inst) := by
  refine ⟨fig4FracVec_mem_lpPolytope, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hxy
  obtain ⟨hx_mp, hx_red⟩ := mem_lpPolytope_iff.mp hx
  obtain ⟨hy_mp, hy_red⟩ := mem_lpPolytope_iff.mp hy
  obtain ⟨hx_nn, hx_col, hx_row⟩ := mem_matchingPolytope_iff.mp hx_mp
  obtain ⟨hy_nn, _, _⟩ := mem_matchingPolytope_iff.mp hy_mp
  have hzero : ∀ e, fig4FracVec e = 0 → x e = 0 := by
    intro e he
    have hcomb_e : a * x e + b * y e = 0 := by simpa [he] using congrFun hcomb e
    nlinarith [hx_nn e, hy_nn e]
  have hred_fig4 : redWeight fig4FracVec = 1 := by
    rw [fig4FracVec, redWeight_add, redWeight_smul, redWeight_smul,
      redWeight_chiMatching, redWeight_chiMatching]
    have hcard : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
    simp only [Finset.card_empty, hcard, Nat.cast_zero, Nat.cast_ofNat]; norm_num
  have hred_x : redWeight x = 1 := by
    have h1 : redWeight (a • x + b • y) = redWeight fig4FracVec := congrArg redWeight hcomb
    rw [redWeight_add, redWeight_smul, redWeight_smul, hred_fig4] at h1
    have hle_x : redWeight x ≤ 1 := by simpa [fig4Inst] using hx_red
    have hle_y : redWeight y ≤ 1 := by simpa [fig4Inst] using hy_red
    have ha_le : a * redWeight x ≤ a * 1 := mul_le_mul_of_nonneg_left hle_x ha.le
    have hb_le : b * redWeight y ≤ b * 1 := mul_le_mul_of_nonneg_left hle_y hb.le
    exact mul_left_cancel₀ ha.ne' (by linarith)
  have hz_r01 : x (Sum.inl (0, 1)) = 0 :=
    hzero _ (by simp [fig4FracVec, fig4Perm0, fig4Perm2, Equiv.swap_apply_def])
  have hz_r02 : x (Sum.inl (0, 2)) = 0 :=
    hzero _ (by simp [fig4FracVec, fig4Perm0, fig4Perm2, Equiv.swap_apply_def])
  have hz_r10 : x (Sum.inl (1, 0)) = 0 :=
    hzero _ (by simp [fig4FracVec, fig4Perm0, fig4Perm2])
  have hz_r11 : x (Sum.inl (1, 1)) = 0 :=
    hzero _ (by simp [fig4FracVec, fig4Perm0, fig4Perm2])
  have hz_r12 : x (Sum.inl (1, 2)) = 0 :=
    hzero _ (by simp [fig4FracVec, fig4Perm0, fig4Perm2])
  have hz_r20 : x (Sum.inl (2, 0)) = 0 :=
    hzero _ (by simp [fig4FracVec, fig4Perm0, fig4Perm2, Equiv.swap_apply_def])
  have hz_r22 : x (Sum.inl (2, 2)) = 0 :=
    hzero _ (by simp [fig4FracVec, fig4Perm0, fig4Perm2, Equiv.swap_apply_def])
  have hz_b00 : x (Sum.inr (0, 0)) = 0 :=
    hzero _ (by simp [fig4FracVec, fig4Perm0, fig4Perm2, Equiv.swap_apply_def])
  have hz_b02 : x (Sum.inr (0, 2)) = 0 :=
    hzero _ (by simp [fig4FracVec, fig4Perm0, fig4Perm2, Equiv.swap_apply_def])
  have hz_b11 : x (Sum.inr (1, 1)) = 0 :=
    hzero _ (by simp [fig4FracVec, fig4Perm0, fig4Perm2])
  have hz_b20 : x (Sum.inr (2, 0)) = 0 :=
    hzero _ (by simp [fig4FracVec, fig4Perm0, fig4Perm2, Equiv.swap_apply_def])
  have hz_b21 : x (Sum.inr (2, 1)) = 0 :=
    hzero _ (by simp [fig4FracVec, fig4Perm0, fig4Perm2, Equiv.swap_apply_def])
  have hr0 : x (Sum.inl (0, 0)) + x (Sum.inr (0, 1)) = 1 := by
    simpa [Fin.sum_univ_three, hz_b00, hz_r01, hz_r02, hz_b02] using hx_row 0
  have hr1 : x (Sum.inr (1, 0)) + x (Sum.inr (1, 2)) = 1 := by
    simpa [Fin.sum_univ_three, hz_r10, hz_r11, hz_b11, hz_r12] using hx_row 1
  have hr2 : x (Sum.inl (2, 1)) + x (Sum.inr (2, 2)) = 1 := by
    simpa [Fin.sum_univ_three, hz_r20, hz_b20, hz_b21, hz_r22] using hx_row 2
  have hc0 : x (Sum.inl (0, 0)) + x (Sum.inr (1, 0)) = 1 := by
    simpa [Fin.sum_univ_three, hz_b00, hz_r10, hz_r20, hz_b20] using hx_col 0
  have hc2 : x (Sum.inr (1, 2)) + x (Sum.inr (2, 2)) = 1 := by
    simpa [Fin.sum_univ_three, hz_r02, hz_b02, hz_r12, hz_r22] using hx_col 2
  have hred_eq : x (Sum.inl (0, 0)) + x (Sum.inl (2, 1)) = 1 := by
    rw [redWeight_def] at hred_x
    simpa [Fin.sum_univ_three, hz_r01, hz_r02, hz_r10, hz_r11, hz_r12,
      hz_r20, hz_r22] using hred_x
  ext e
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j <;>
    simp [fig4FracVec, fig4Perm0, fig4Perm2, Equiv.swap_apply_def] <;> linarith

end Fig4SharpnessWitness

/-! ### Simplicity and cleanliness under distinct supplier costs and customer demands -/

section SimplicityAndCleanliness

private lemma pairInterpCost_sub_left {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) {A B : Finset I} (hBA : (B.card : ℝ) - A.card ≠ 0) (m : ℕ) :
    pairInterpCost inst A B m - inst.cost A =
      (((m : ℝ) - A.card) / ((B.card : ℝ) - A.card)) * (inst.cost B - inst.cost A) := by
  rw [pairInterpCost_def]; field_simp; ring

private lemma pairInterpCost_sub_right {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) {A B : Finset I} (hBA : (B.card : ℝ) - A.card ≠ 0) (m : ℕ) :
    pairInterpCost inst A B m - inst.cost B =
      (((B.card : ℝ) - m) / ((B.card : ℝ) - A.card)) * (inst.cost A - inst.cost B) := by
  rw [pairInterpCost_def]; field_simp; ring

private lemma b_lt_c_of_injective {I J : Type*} [Fintype I] [Fintype J]
    (inst : AssignmentInstance I J) (hbc_inj : Function.Injective (Sum.elim inst.b inst.c))
    (i : I) : inst.b i < inst.c i :=
  lt_of_le_of_ne (inst.b_le_c i) fun heq ↦
    Sum.inl_ne_inr (hbc_inj (show Sum.elim inst.b inst.c (Sum.inl i) =
      Sum.elim inst.b inst.c (Sum.inr i) by simp [heq]))

private lemma cost_lt_optLPVal_lt_cost {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) (hcard : Fintype.card I = Fintype.card J)
    (hbc_inj : Function.Injective (Sum.elim inst.b inst.c))
    (hd_inj : Function.Injective inst.d) {A B : Finset I} (hopt : IsOptimalPair inst A B) :
    inst.cost B < optLPVal inst ∧ optLPVal inst < inst.cost A := by
  obtain ⟨hAk, hkB, hAB_eq⟩ := (isOptimalPair_iff inst A B).mp hopt
  have hB_le : B.card ≤ Fintype.card I := Finset.card_le_univ B
  have hcompl_gt : 1 < (Finset.univ \ A).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ]; omega
  obtain ⟨i₁, hi₁, i₂, hi₂, hi12⟩ := Finset.one_lt_card.mp hcompl_gt
  let M_A : I ≃ J := inst.optMatching hcard A
  have hMA_cost : inst.matchingObj A M_A = inst.cost A := inst.matchingObj_optMatching hcard A
  have hd_ne : inst.d (M_A i₁) ≠ inst.d (M_A i₂) :=
    fun heq ↦ hi12 (M_A.injective (hd_inj heq))
  obtain ⟨i₀, hi₀_notA, hi₀_pos⟩ : ∃ i₀ : I, i₀ ∉ A ∧ 0 < inst.d (M_A i₀) := by
    rcases eq_or_lt_of_le (inst.d_nonneg (M_A i₁)) with hd1_zero | hd1_pos
    · exact ⟨i₂, (Finset.mem_sdiff.mp hi₂).2,
        lt_of_le_of_ne (inst.d_nonneg (M_A i₂)) (hd1_zero ▸ hd_ne)⟩
    · exact ⟨i₁, (Finset.mem_sdiff.mp hi₁).2, hd1_pos⟩
  let A₁ : Finset I := insert i₀ A
  have hA₁_card : A₁.card ≤ inst.k := by rw [Finset.card_insert_of_notMem hi₀_notA]; omega
  have hopt_le_A₁ : optLPVal inst ≤ inst.cost A₁ := optLPVal_le_cost inst hcard hA₁_card
  have hcost_le_obj : inst.cost A₁ ≤ inst.matchingObj A₁ M_A := inst.cost_le A₁ M_A
  have hobj_diff : inst.matchingObj A M_A - inst.matchingObj A₁ M_A =
      (inst.c i₀ - inst.b i₀) * inst.d (M_A i₀) := by
    rw [AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def,
      ← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · simp only [A₁, Finset.mem_insert_self, AssignmentInstance.effCost_of_mem,
        AssignmentInstance.effCost_of_notMem inst hi₀_notA]; ring
    · intro i _ hi_ne
      rw [AssignmentInstance.effCost_def, AssignmentInstance.effCost_def]
      simp [A₁, hi_ne]
    · exact fun h ↦ absurd (Finset.mem_univ i₀) h
  have hprod_pos : 0 < (inst.c i₀ - inst.b i₀) * inst.d (M_A i₀) :=
    mul_pos (sub_pos.mpr (b_lt_c_of_injective inst hbc_inj i₀)) hi₀_pos
  have hopt_lt_A : optLPVal inst < inst.cost A := by linarith
  refine ⟨?_, hopt_lt_A⟩
  have hden : (0 : ℝ) < (B.card : ℝ) - A.card := by
    have : (A.card : ℝ) < B.card := Nat.cast_lt.mpr (lt_trans hAk hkB); linarith
  have hBk_pos : (0 : ℝ) < (B.card : ℝ) - inst.k := by
    have : (inst.k : ℝ) < B.card := Nat.cast_lt.mpr hkB; linarith
  have hkA_pos : (0 : ℝ) < (inst.k : ℝ) - A.card := by
    have : (A.card : ℝ) < inst.k := Nat.cast_lt.mpr hAk; linarith
  have hid1 := pairInterpCost_sub_left inst hden.ne' inst.k
  have hid2 := pairInterpCost_sub_right inst hden.ne' inst.k
  have hB_lt_A : inst.cost B < inst.cost A := by
    have hfrac_pos : 0 < ((inst.k : ℝ) - A.card) / ((B.card : ℝ) - A.card) := div_pos hkA_pos hden
    nlinarith [hAB_eq, hid1]
  have hpos_diff : 0 < pairInterpCost inst A B inst.k - inst.cost B := by
    rw [hid2]; exact mul_pos (div_pos hBk_pos hden) (sub_pos.mpr hB_lt_A)
  linarith [hAB_eq]

/-- When all supplier unit costs `(b_i, c_i)` are pairwise distinct and all customer demands `d_j`
are pairwise distinct, both sets in any optimal pair `(A, B)` are simple. -/
theorem isSimpleSet_of_isOptimalPair_of_injective {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (inst : AssignmentInstance I J) (hcard : Fintype.card I = Fintype.card J)
    (hbc_inj : Function.Injective (Sum.elim inst.b inst.c))
    (hd_inj : Function.Injective inst.d) {A B : Finset I} (hopt : IsOptimalPair inst A B) :
    IsSimpleSet inst hcard A ∧ IsSimpleSet inst hcard B := by
  obtain ⟨hB_lt_opt, hopt_lt_A⟩ := cost_lt_optLPVal_lt_cost inst hcard hbc_inj hd_inj hopt
  obtain ⟨hAk, hkB, hAB_eq⟩ := (isOptimalPair_iff inst A B).mp hopt
  obtain ⟨A', hA'A, hA'simp, hA'cost⟩ := exists_simple_subset_eq_cost inst hcard A
  obtain ⟨B', hB'B, hB'simp, hB'cost⟩ := exists_simple_subset_eq_cost inst hcard B
  have hA'k : A'.card < inst.k := lt_of_le_of_lt (Finset.card_le_card hA'A) hAk
  have hkB' : inst.k < B'.card := by
    by_contra! hle; linarith [optLPVal_le_cost inst hcard hle, hB'cost]
  have hopt_le_interp := optLPVal_le_pairInterpCost inst hcard hA'k hkB'
  have hΔ : 0 < inst.cost A - inst.cost B := by linarith
  have hdenA'B' : (0 : ℝ) < (B'.card : ℝ) - A'.card := by
    have : (A'.card : ℝ) < B'.card := Nat.cast_lt.mpr (lt_trans hA'k hkB'); linarith
  have hdenAB' : (0 : ℝ) < (B'.card : ℝ) - A.card := by
    have : (A.card : ℝ) < B'.card := Nat.cast_lt.mpr (lt_trans hAk hkB'); linarith
  have hdenAB : (0 : ℝ) < (B.card : ℝ) - A.card := by
    have : (A.card : ℝ) < B.card := Nat.cast_lt.mpr (lt_trans hAk hkB); linarith
  have hB'k_pos : (0 : ℝ) < (B'.card : ℝ) - inst.k := by
    have : (inst.k : ℝ) < B'.card := Nat.cast_lt.mpr hkB'; linarith
  have hkA_pos : (0 : ℝ) < (inst.k : ℝ) - A.card := by
    have : (A.card : ℝ) < inst.k := Nat.cast_lt.mpr hAk; linarith
  have hid1 := pairInterpCost_sub_right inst hdenA'B'.ne' inst.k
  have hid2 := pairInterpCost_sub_right inst hdenAB'.ne' inst.k
  have hid3 := pairInterpCost_sub_left inst hdenAB'.ne' inst.k
  have hid4 := pairInterpCost_sub_left inst hdenAB.ne' inst.k
  rw [hA'cost, hB'cost] at hid1
  rw [hB'cost] at hid2 hid3
  have hA'leA : (A'.card : ℝ) ≤ A.card := Nat.cast_le.mpr (Finset.card_le_card hA'A)
  have hB'leB : (B'.card : ℝ) ≤ B.card := Nat.cast_le.mpr (Finset.card_le_card hB'B)
  have hle1 : pairInterpCost inst A' B' inst.k ≤ pairInterpCost inst A B' inst.k := by
    have hdiv : ((B'.card : ℝ) - inst.k) / ((B'.card : ℝ) - A'.card) ≤
        ((B'.card : ℝ) - inst.k) / ((B'.card : ℝ) - A.card) :=
      div_le_div_of_nonneg_left hB'k_pos.le hdenAB' (by linarith)
    nlinarith
  have hle2 : pairInterpCost inst A B' inst.k ≤ pairInterpCost inst A B inst.k := by
    have hdiv : ((inst.k : ℝ) - A.card) / ((B.card : ℝ) - A.card) ≤
        ((inst.k : ℝ) - A.card) / ((B'.card : ℝ) - A.card) :=
      div_le_div_of_nonneg_left hkA_pos.le hdenAB' (by linarith)
    nlinarith
  have hA'eq : A' = A := by
    refine Finset.eq_of_subset_of_card_le hA'A ?_
    by_contra! hlt
    have hlt_r : (A'.card : ℝ) < A.card := Nat.cast_lt.mpr hlt
    have hdiv_lt : ((B'.card : ℝ) - inst.k) / ((B'.card : ℝ) - A'.card) <
        ((B'.card : ℝ) - inst.k) / ((B'.card : ℝ) - A.card) :=
      div_lt_div_of_pos_left hB'k_pos hdenAB' (by linarith)
    nlinarith [hAB_eq]
  have hB'eq : B' = B := by
    refine Finset.eq_of_subset_of_card_le hB'B ?_
    by_contra! hlt
    have hlt_r : (B'.card : ℝ) < B.card := Nat.cast_lt.mpr hlt
    have hdiv_lt : ((inst.k : ℝ) - A.card) / ((B.card : ℝ) - A.card) <
        ((inst.k : ℝ) - A.card) / ((B'.card : ℝ) - A.card) :=
      div_lt_div_of_pos_left hkA_pos hdenAB' (by linarith)
    nlinarith [hAB_eq]
  exact ⟨hA'eq ▸ hA'simp, hB'eq ▸ hB'simp⟩

/-- Under pairwise distinct supplier unit costs and customer demands, every optimal pair `(A, B)`
is clean. -/
theorem isCleanPair_of_isOptimalPair_of_injective {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (inst : AssignmentInstance I J) (hcard : Fintype.card I = Fintype.card J)
    (hbc_inj : Function.Injective (Sum.elim inst.b inst.c))
    (hd_inj : Function.Injective inst.d) {A B : Finset I} (hopt : IsOptimalPair inst A B) :
    IsCleanPair inst A B := by
  obtain ⟨hA, hB⟩ := isSimpleSet_of_isOptimalPair_of_injective inst hcard hbc_inj hd_inj hopt
  exact isCleanPair_of_isOptimalPair_of_isSimpleSet inst hcard hopt hA hB

/-- Concrete `2 × 2` instance with pairwise distinct supplier costs `b = ![2, 0]`, `c = ![3, 1]`,
pairwise distinct customer demands `d = ![1, 0]` (unique zero-demand customer `1`), and `k = 1`. -/
def zeroDemandNonUnivUpgradeInst : AssignmentInstance (Fin 2) (Fin 2) where
  b := ![2, 0]
  c := ![3, 1]
  d := ![1, 0]
  k := 1
  b_nonneg := fun i ↦ by fin_cases i <;> norm_num
  b_le_c := fun i ↦ by fin_cases i <;> norm_num
  d_nonneg := fun j ↦ by fin_cases j <;> norm_num
  k_le_card := by decide

/-- Counterexample showing that for an arbitrary proper subset `S ⊆ I` (`S = {0} ≠ Finset.univ`),
even when all `(b_i, c_i)` are pairwise distinct and all `d_j` are pairwise distinct with a unique
zero-demand customer, every optimal perfect matching for `S` can assign an upgraded supplier in `S`
to the zero-demand customer. -/
theorem zeroDemandNonUnivUpgradeCounterexample :
    let inst := zeroDemandNonUnivUpgradeInst
    let S : Finset (Fin 2) := {0}
    Function.Injective (Sum.elim inst.b inst.c) ∧
      Function.Injective inst.d ∧
      inst.d 1 = 0 ∧
      S ≠ Finset.univ ∧
      inst.matchingObj S (Equiv.swap 0 1) = inst.cost S ∧
      ∀ M : Fin 2 ≃ Fin 2, inst.matchingObj S M = inst.cost S →
        ∃ i ∈ S, inst.d (M i) = 0 := by
  dsimp only
  let inst := zeroDemandNonUnivUpgradeInst
  let S : Finset (Fin 2) := {0}
  have hbc_inj : Function.Injective (Sum.elim inst.b inst.c) := by
    rintro (i₁ | i₁) (i₂ | i₂) h <;> fin_cases i₁ <;> fin_cases i₂ <;>
      simp [inst, zeroDemandNonUnivUpgradeInst] at h ⊢
  have hd_inj : Function.Injective inst.d := by
    intro j₁ j₂ h
    fin_cases j₁ <;> fin_cases j₂ <;> simp [inst, zeroDemandNonUnivUpgradeInst] at h ⊢
  have hfin2 : ∀ y : Fin 2, y = 0 ∨ y = 1 := by decide
  have hswap_obj : inst.matchingObj S (Equiv.swap 0 1) = 1 := by
    rw [AssignmentInstance.matchingObj_def]
    simp [inst, zeroDemandNonUnivUpgradeInst, S, Fin.sum_univ_two]
  have hall_cases : ∀ M : Fin 2 ≃ Fin 2,
      (M 0 = 0 ∧ inst.matchingObj S M = 2) ∨ (M 0 = 1 ∧ inst.matchingObj S M = 1) := by
    intro M
    have hne : M 1 ≠ M 0 := fun h ↦ (by decide : (1 : Fin 2) ≠ 0) (M.injective h)
    rcases hfin2 (M 0) with hM0 | hM0 <;> rcases hfin2 (M 1) with hM1 | hM1
    · exact absurd (hM1.trans hM0.symm) hne
    · left; refine ⟨hM0, ?_⟩
      rw [AssignmentInstance.matchingObj_def]
      simp [inst, zeroDemandNonUnivUpgradeInst, S, Fin.sum_univ_two, hM0, hM1]
    · right; refine ⟨hM0, ?_⟩
      rw [AssignmentInstance.matchingObj_def]
      simp [inst, zeroDemandNonUnivUpgradeInst, S, Fin.sum_univ_two, hM0, hM1]
    · exact absurd (hM1.trans hM0.symm) hne
  have hcost_eq : inst.cost S = 1 := by
    refine le_antisymm (hswap_obj ▸ inst.cost_le S (Equiv.swap 0 1))
      ((inst.le_cost_iff rfl S 1).mpr fun M ↦ ?_)
    rcases hall_cases M with ⟨_, h2⟩ | ⟨_, h1⟩ <;> linarith
  refine ⟨hbc_inj, hd_inj, by simp [zeroDemandNonUnivUpgradeInst], by decide,
    hswap_obj.trans hcost_eq.symm, fun M hM ↦ ⟨0, by simp, ?_⟩⟩
  rcases hall_cases M with ⟨_, h2⟩ | ⟨hM0, _⟩
  · linarith
  · simp [hM0, zeroDemandNonUnivUpgradeInst]

end SimplicityAndCleanliness

/-! ### Redistribution cost equality and straddling-interval count bound -/

section RedistributionEqualityAndStraddle

private lemma not_cost_lt_pairInterpCost_of_isOptimalPair {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (inst : AssignmentInstance I J) (hcard : Fintype.card I = Fintype.card J)
    {A B S : Finset I} (hopt : IsOptimalPair inst A B)
    (hAS : A.card < S.card) (hSB : S.card < B.card) :
    ¬ inst.cost S < pairInterpCost inst A B S.card := by
  intro hlt
  obtain ⟨hAk, hkB, hAB_eq⟩ := (isOptimalPair_iff inst A B).mp hopt
  have hdenAB : (0 : ℝ) < (B.card : ℝ) - A.card := by
    have : (A.card : ℝ) < B.card := Nat.cast_lt.mpr (lt_trans hAk hkB); linarith
  rcases lt_trichotomy S.card inst.k with hSk | hSeq | hkS
  · have hopt_le := optLPVal_le_pairInterpCost inst hcard hSk hkB
    have hdenSB : (0 : ℝ) < (B.card : ℝ) - S.card := by
      have : (S.card : ℝ) < B.card := Nat.cast_lt.mpr hSB; linarith
    have hBk_pos : (0 : ℝ) < (B.card : ℝ) - inst.k := by
      have : (inst.k : ℝ) < B.card := Nat.cast_lt.mpr hkB; linarith
    have hidS := pairInterpCost_sub_right inst hdenAB.ne' S.card
    have hid1 := pairInterpCost_sub_right inst hdenSB.ne' inst.k
    have hid2 := pairInterpCost_sub_right inst hdenAB.ne' inst.k
    have hslope : (inst.cost S - inst.cost B) / ((B.card : ℝ) - S.card) <
        (inst.cost A - inst.cost B) / ((B.card : ℝ) - A.card) := by
      rw [div_lt_div_iff₀ hdenSB hdenAB]
      have hmul := mul_lt_mul_of_pos_right (show inst.cost S - inst.cost B <
        pairInterpCost inst A B S.card - inst.cost B by linarith) hdenAB
      have hrhs : (pairInterpCost inst A B S.card - inst.cost B) * ((B.card : ℝ) - A.card) =
          (inst.cost A - inst.cost B) * ((B.card : ℝ) - S.card) := by
        rw [hidS]; field_simp
      linarith
    have hmul_k := mul_lt_mul_of_pos_left hslope hBk_pos
    have h1 : pairInterpCost inst S B inst.k < pairInterpCost inst A B inst.k := by
      have hrewrite1 : (((B.card : ℝ) - inst.k) / ((B.card : ℝ) - S.card)) *
          (inst.cost S - inst.cost B) =
          ((B.card : ℝ) - inst.k) * ((inst.cost S - inst.cost B) / ((B.card : ℝ) - S.card)) := by
        ring
      have hrewrite2 : (((B.card : ℝ) - inst.k) / ((B.card : ℝ) - A.card)) *
          (inst.cost A - inst.cost B) =
          ((B.card : ℝ) - inst.k) * ((inst.cost A - inst.cost B) / ((B.card : ℝ) - A.card)) := by
        ring
      linarith
    linarith [hAB_eq]
  · linarith [optLPVal_le_cost inst hcard hSeq.le, hSeq ▸ hAB_eq]
  · have hopt_le := optLPVal_le_pairInterpCost inst hcard hAk hkS
    have hdenAS : (0 : ℝ) < (S.card : ℝ) - A.card := by
      have : (A.card : ℝ) < S.card := Nat.cast_lt.mpr hAS; linarith
    have hkA_pos : (0 : ℝ) < (inst.k : ℝ) - A.card := by
      have : (A.card : ℝ) < inst.k := Nat.cast_lt.mpr hAk; linarith
    have hidS := pairInterpCost_sub_left inst hdenAB.ne' S.card
    have hid1 := pairInterpCost_sub_left inst hdenAS.ne' inst.k
    have hid2 := pairInterpCost_sub_left inst hdenAB.ne' inst.k
    have hslope : (inst.cost S - inst.cost A) / ((S.card : ℝ) - A.card) <
        (inst.cost B - inst.cost A) / ((B.card : ℝ) - A.card) := by
      rw [div_lt_div_iff₀ hdenAS hdenAB]
      have hmul := mul_lt_mul_of_pos_right (show inst.cost S - inst.cost A <
        pairInterpCost inst A B S.card - inst.cost A by linarith) hdenAB
      have hrhs : (pairInterpCost inst A B S.card - inst.cost A) * ((B.card : ℝ) - A.card) =
          (inst.cost B - inst.cost A) * ((S.card : ℝ) - A.card) := by
        rw [hidS]; field_simp
      linarith
    have hmul_k := mul_lt_mul_of_pos_left hslope hkA_pos
    have h1 : pairInterpCost inst A S inst.k < pairInterpCost inst A B inst.k := by
      have hrewrite1 : (((inst.k : ℝ) - A.card) / ((S.card : ℝ) - A.card)) *
          (inst.cost S - inst.cost A) =
          ((inst.k : ℝ) - A.card) * ((inst.cost S - inst.cost A) / ((S.card : ℝ) - A.card)) := by
        ring
      have hrewrite2 : (((inst.k : ℝ) - A.card) / ((B.card : ℝ) - A.card)) *
          (inst.cost B - inst.cost A) =
          ((inst.k : ℝ) - A.card) * ((inst.cost B - inst.cost A) / ((B.card : ℝ) - A.card)) := by
        ring
      linarith
    linarith [hAB_eq]

/-- For any optimal pair `(A, B)` in a balanced instance and any alternating redistribution
`(A', B')` of `(A, B)`, the redistribution cost inequality holds with equality:
`inst.cost A' + inst.cost B' = inst.cost A + inst.cost B`. -/
theorem redistribution_cost_add_eq {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) (hcard : Fintype.card I = Fintype.card J)
    {A B A' B' : Finset I} (hopt : IsOptimalPair inst A B)
    (hred : IsRedistribution inst A B A' B') :
    inst.cost A' + inst.cost B' = inst.cost A + inst.cost B := by
  obtain ⟨hAA', hA'B', hB'B, hcost_le⟩ := redistribution_card_and_cost inst hcard hopt hred
  refine le_antisymm hcost_le ?_
  by_contra! hlt
  obtain ⟨hAk, hkB, _⟩ := (isOptimalPair_iff inst A B).mp hopt
  have hden : (B.card : ℝ) - A.card ≠ 0 := by
    have : (A.card : ℝ) < B.card := Nat.cast_lt.mpr (lt_trans hAk hkB); linarith
  have hcard_sum : (A'.card : ℝ) + B'.card = (A.card : ℝ) + B.card := by
    exact_mod_cast hred.card_add_card
  have hinterp_sum :
      pairInterpCost inst A B A'.card + pairInterpCost inst A B B'.card =
        inst.cost A + inst.cost B := by
    rw [pairInterpCost_def, pairInterpCost_def]
    field_simp
    linear_combination (inst.cost B - inst.cost A) * hcard_sum
  have hnotA' := not_cost_lt_pairInterpCost_of_isOptimalPair inst hcard hopt hAA'
    (lt_of_le_of_lt hA'B' hB'B)
  have hnotB' := not_cost_lt_pairInterpCost_of_isOptimalPair inst hcard hopt
    (lt_of_lt_of_le hAA' hA'B') hB'B
  linarith

/-- If all customer demands are pairwise distinct, then for every clean optimal pair `(A, B)` and
every real threshold `t` distinct from all `inst.b i` and `inst.c i`, the numbers of suppliers in
`A` and in `B` whose cost intervals `(b_i, c_i)` strictly straddle `t` differ by at most `1`. -/
theorem abs_card_straddling_sub_le_one {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) (hcard : Fintype.card I = Fintype.card J)
    (hd_inj : Function.Injective inst.d) {A B : Finset I}
    (hopt : IsOptimalPair inst A B) (hclean : IsCleanPair inst A B)
    {t : ℝ} (ht_b : ∀ i : I, t ≠ inst.b i) (ht_c : ∀ i : I, t ≠ inst.c i) :
    |((A.filter (fun i ↦ inst.b i < t ∧ t < inst.c i)).card : ℤ) -
      ((B.filter (fun i ↦ inst.b i < t ∧ t < inst.c i)).card : ℤ)| ≤ 1 := by
  by_contra! hgt
  have hred := isRedistribution_redistributePair inst hclean
  have hlt := redistribution_cost_lt_of_straddle_diff_gt_one inst hcard hred hd_inj ht_b ht_c hgt
  have heq := redistribution_cost_add_eq inst hcard hopt hred
  linarith

end RedistributionEqualityAndStraddle

/-! ### Rank characterization, cycle-contraction verification, and main integrality theorem -/

section CycleBalanceAndAllIntegral

/-- When `Sum.elim inst.b inst.c` is injective, the effective supplier cost `inst.effCost S` is
injective for every upgrade subset `S ⊆ I`. -/
lemma effCost_injective_of_injective {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) (hbc_inj : Function.Injective (Sum.elim inst.b inst.c))
    (S : Finset I) :
    Function.Injective (inst.effCost S) := by
  intro i₁ i₂ heq
  by_cases h1 : i₁ ∈ S <;> by_cases h2 : i₂ ∈ S
  · simp only [AssignmentInstance.effCost_of_mem inst h1,
      AssignmentInstance.effCost_of_mem inst h2] at heq
    exact Sum.inl.inj (hbc_inj (by simpa using heq))
  · simp only [AssignmentInstance.effCost_of_mem inst h1,
      AssignmentInstance.effCost_of_notMem inst h2] at heq
    exact absurd (hbc_inj (show Sum.elim inst.b inst.c (Sum.inl i₁) =
      Sum.elim inst.b inst.c (Sum.inr i₂) by simpa using heq)) Sum.inl_ne_inr
  · simp only [AssignmentInstance.effCost_of_notMem inst h1,
      AssignmentInstance.effCost_of_mem inst h2] at heq
    exact absurd (hbc_inj (show Sum.elim inst.b inst.c (Sum.inr i₁) =
      Sum.elim inst.b inst.c (Sum.inl i₂) by simpa using heq)) Sum.inr_ne_inl
  · simp only [AssignmentInstance.effCost_of_notMem inst h1,
      AssignmentInstance.effCost_of_notMem inst h2] at heq
    exact Sum.inr.inj (hbc_inj (by simpa using heq))

private lemma strictMono_effCost_of_optMatching {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (inst : AssignmentInstance I J)
    (hbc_inj : Function.Injective (Sum.elim inst.b inst.c))
    (hd_inj : Function.Injective inst.d) {S : Finset I} {M : I ≃ J}
    (hM : inst.matchingObj S M = inst.cost S)
    {τ : Fin (Fintype.card I) ≃ J} (hτ : Antitone (inst.d ∘ τ)) :
    StrictMono (inst.effCost S ∘ (M.trans τ.symm).symm) := by
  have hτ_strict : StrictAnti (inst.d ∘ τ) := hτ.strictAnti_of_injective (hd_inj.comp τ.injective)
  have heff_inj := effCost_injective_of_injective inst hbc_inj S
  let μ : I ≃ Fin (Fintype.card I) := M.trans τ.symm
  intro r₁ r₂ hr
  change inst.effCost S (μ.symm r₁) < inst.effCost S (μ.symm r₂)
  let u₁ : I := μ.symm r₁
  let u₂ : I := μ.symm r₂
  have hu_ne : u₁ ≠ u₂ := μ.symm.injective.ne hr.ne
  have heff_ne : inst.effCost S u₁ ≠ inst.effCost S u₂ := heff_inj.ne hu_ne
  by_contra! hle
  have heff_gt : inst.effCost S u₂ < inst.effCost S u₁ := lt_of_le_of_ne hle heff_ne.symm
  have hMu₁ : M u₁ = τ r₁ := M.apply_symm_apply (τ r₁)
  have hMu₂ : M u₂ = τ r₂ := M.apply_symm_apply (τ r₂)
  have hd_lt : inst.d (M u₂) < inst.d (M u₁) := hMu₁ ▸ hMu₂ ▸ hτ_strict hr
  let M' : I ≃ J := (Equiv.swap u₁ u₂).trans M
  have hcost_le : inst.cost S ≤ inst.matchingObj S M' := inst.cost_le S M'
  have hdiff : inst.matchingObj S M' - inst.matchingObj S M =
      (inst.effCost S u₁ - inst.effCost S u₂) * (inst.d (M u₂) - inst.d (M u₁)) := by
    rw [AssignmentInstance.matchingObj_def, AssignmentInstance.matchingObj_def,
      ← Finset.sum_sub_distrib]
    have hrest : ∀ u ∈ (Finset.univ : Finset I), u ∉ ({u₁, u₂} : Finset I) →
        inst.effCost S u * inst.d (M' u) - inst.effCost S u * inst.d (M u) = 0 := by
      intro u _ hu
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      have hMu : M' u = M u := by dsimp [M']; rw [Equiv.swap_apply_of_ne_of_ne hu.1 hu.2]
      rw [hMu, sub_self]
    rw [← Finset.sum_subset (Finset.subset_univ ({u₁, u₂} : Finset I)) hrest,
      Finset.sum_pair hu_ne]
    have hM'1 : M' u₁ = M u₂ := by simp [M']
    have hM'2 : M' u₂ = M u₁ := by simp [M']
    rw [hM'1, hM'2]; ring
  have hprod_neg :
      (inst.effCost S u₁ - inst.effCost S u₂) * (inst.d (M u₂) - inst.d (M u₁)) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.mpr heff_gt) (sub_neg.mpr hd_lt)
  linarith

/-- Under distinct supplier unit costs and distinct customer demands sorted decreasingly by `τ`,
every optimal matching `M` for `S` assigns supplier `v` to the customer whose `0`-based index
equals the number of suppliers strictly cheaper than `v` under `inst.effCost S`. -/
theorem optMatching_rank_eq_card_lt {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J)
    (hbc_inj : Function.Injective (Sum.elim inst.b inst.c))
    (hd_inj : Function.Injective inst.d) {S : Finset I} {M : I ≃ J}
    (hM : inst.matchingObj S M = inst.cost S)
    {τ : Fin (Fintype.card I) ≃ J} (hτ : Antitone (inst.d ∘ τ)) (v : I) :
    ((τ.symm (M v) : Fin (Fintype.card I)) : ℕ) =
      (Finset.univ.filter (fun v' : I ↦ inst.effCost S v' < inst.effCost S v)).card := by
  let μ : I ≃ Fin (Fintype.card I) := M.trans τ.symm
  have hstrict := strictMono_effCost_of_optMatching inst hbc_inj hd_inj hM hτ
  have hlt_iff : ∀ v' : I, inst.effCost S v' < inst.effCost S v ↔ μ v' < μ v := by
    intro v'
    have h1 : inst.effCost S v' = (inst.effCost S ∘ μ.symm) (μ v') := by simp [μ]
    have h2 : inst.effCost S v = (inst.effCost S ∘ μ.symm) (μ v) := by simp [μ]
    rw [h1, h2]; exact hstrict.lt_iff_lt
  have hfilter_eq :
      Finset.univ.filter (fun v' : I ↦ inst.effCost S v' < inst.effCost S v) =
        Finset.univ.filter (fun v' : I ↦ μ v' < μ v) := by
    ext v'; simp [hlt_iff v']
  rw [hfilter_eq]
  have himg :
      ((Finset.univ.filter (fun v' : I ↦ μ v' < μ v)).map μ.toEmbedding).image Fin.val =
        Finset.range (μ v).1 := by
    ext m
    simp only [Finset.mem_image, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, Finset.mem_range]
    refine ⟨?_, fun hm ↦ ?_⟩
    · rintro ⟨r, ⟨v', hlt, rfl⟩, rfl⟩; exact Fin.lt_def.mp hlt
    · let r : Fin (Fintype.card I) := ⟨m, lt_trans hm (μ v).2⟩
      have hr : μ (μ.symm r) < μ v := by rw [μ.apply_symm_apply]; exact Fin.lt_def.mpr hm
      exact ⟨r, ⟨μ.symm r, hr, μ.apply_symm_apply r⟩, rfl⟩
  change (μ v).1 = _
  rw [← Finset.card_range (μ v).1, ← himg, Finset.card_image_of_injective _ Fin.val_injective,
    Finset.card_map]

private lemma card_effCost_lt_of_notMem {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) (hbc_inj : Function.Injective (Sum.elim inst.b inst.c))
    {S : Finset I} {v : I} (hv : v ∉ S) :
    (Finset.univ.filter (fun v' : I ↦ inst.effCost S v' < inst.effCost S v)).card =
      (Finset.univ.filter (fun v' : I ↦ inst.c v' < inst.c v)).card +
        (S.filter (fun v' : I ↦ inst.b v' < inst.c v ∧ inst.c v < inst.c v')).card := by
  have hdisj : Disjoint (Finset.univ.filter (fun v' : I ↦ inst.c v' < inst.c v))
      (S.filter (fun v' : I ↦ inst.b v' < inst.c v ∧ inst.c v < inst.c v')) := by
    rw [Finset.disjoint_left]
    intro v' hv1 hv2; linarith [(Finset.mem_filter.mp hv1).2, (Finset.mem_filter.mp hv2).2.2]
  rw [← Finset.card_union_of_disjoint hdisj]
  refine congrArg Finset.card ?_
  ext v'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    AssignmentInstance.effCost_of_notMem inst hv]
  refine ⟨fun hlt ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_or_ge (inst.c v') (inst.c v) with hc_lt | hc_ge
    · exact Or.inl hc_lt
    · right
      have hv'S : v' ∈ S := by
        by_contra hv'notS; rw [AssignmentInstance.effCost_of_notMem inst hv'notS] at hlt; linarith
      have hne : v' ≠ v := fun heq ↦ hv (heq ▸ hv'S)
      have hc_ne : inst.c v ≠ inst.c v' :=
        fun heq ↦ hne (Sum.inr.inj (hbc_inj (by simpa using heq.symm)))
      rw [AssignmentInstance.effCost_of_mem inst hv'S] at hlt
      exact ⟨hv'S, hlt, lt_of_le_of_ne hc_ge hc_ne⟩
  · rcases h with hc_lt | ⟨hv'S, hb_lt, _⟩
    · exact lt_of_le_of_lt (inst.effCost_le_c S v') hc_lt
    · rwa [AssignmentInstance.effCost_of_mem inst hv'S]

private lemma card_effCost_lt_of_mem {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J) (hbc_inj : Function.Injective (Sum.elim inst.b inst.c))
    {S : Finset I} {v : I} (hv : v ∈ S) :
    (Finset.univ.filter (fun v' : I ↦ inst.effCost S v' < inst.effCost S v)).card =
      (Finset.univ.filter (fun v' : I ↦ inst.c v' < inst.b v)).card +
        (S.filter (fun v' : I ↦ inst.b v' < inst.b v ∧ inst.b v < inst.c v')).card := by
  have hdisj : Disjoint (Finset.univ.filter (fun v' : I ↦ inst.c v' < inst.b v))
      (S.filter (fun v' : I ↦ inst.b v' < inst.b v ∧ inst.b v < inst.c v')) := by
    rw [Finset.disjoint_left]
    intro v' hv1 hv2; linarith [(Finset.mem_filter.mp hv1).2, (Finset.mem_filter.mp hv2).2.2]
  rw [← Finset.card_union_of_disjoint hdisj]
  refine congrArg Finset.card ?_
  ext v'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    AssignmentInstance.effCost_of_mem inst hv]
  refine ⟨fun hlt ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_or_ge (inst.c v') (inst.b v) with hc_lt | hc_ge
    · exact Or.inl hc_lt
    · right
      have hc_ne : inst.b v ≠ inst.c v' := fun heq ↦
        Sum.inl_ne_inr (hbc_inj (show Sum.elim inst.b inst.c (Sum.inl v) =
          Sum.elim inst.b inst.c (Sum.inr v') by simpa using heq))
      have hb_lt_c : inst.b v < inst.c v' := lt_of_le_of_ne hc_ge hc_ne
      have hv'S : v' ∈ S := by
        by_contra hv'notS; rw [AssignmentInstance.effCost_of_notMem inst hv'notS] at hlt; linarith
      rw [AssignmentInstance.effCost_of_mem inst hv'S] at hlt
      exact ⟨hv'S, hlt, hb_lt_c⟩
  · rcases h with hc_lt | ⟨hv'S, hb_lt, _⟩
    · exact lt_of_le_of_lt (inst.effCost_le_c S v') hc_lt
    · rwa [AssignmentInstance.effCost_of_mem inst hv'S]

private lemma exists_pos_gap_isolating {I J : Type*} [Fintype I] [Fintype J]
    (inst : AssignmentInstance I J) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c,
        ∀ y ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c,
          x ≠ y → 2 * δ < |x - y| := by
  classical
  let V : Finset ℝ := Finset.univ.image inst.b ∪ Finset.univ.image inst.c
  let P : Finset (ℝ × ℝ) := (V ×ˢ V).filter (fun p ↦ p.1 ≠ p.2)
  by_cases hP : P.Nonempty
  · let m : ℝ := P.inf' hP (fun p ↦ |p.1 - p.2|)
    have hm_pos : 0 < m :=
      (Finset.lt_inf'_iff hP).mpr fun p hp ↦ abs_sub_pos.mpr (Finset.mem_filter.mp hp).2
    refine ⟨m / 3, by linarith, fun x hx y hy hxy ↦ ?_⟩
    have hmem : (x, y) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
    have hle : m ≤ |x - y| := Finset.inf'_le (fun p : ℝ × ℝ ↦ |p.1 - p.2|) hmem
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    refine ⟨1, zero_lt_one, fun x hx y hy hxy ↦ ?_⟩
    have hmem : (x, y) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy⟩
    exact absurd (hP ▸ hmem) (Finset.notMem_empty _)

private lemma shift_sub_props {I J : Type*} [Fintype I] [Fintype J]
    (inst : AssignmentInstance I J) {δ x : ℝ} (hδ : 0 < δ)
    (hx : x ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c)
    (hgap : ∀ u ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c,
      ∀ w ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c, u ≠ w → 2 * δ < |u - w|) :
    (∀ i : I, x - δ ≠ inst.b i) ∧ (∀ i : I, x - δ ≠ inst.c i) ∧
    (∀ i : I, inst.b i < x - δ ↔ inst.b i < x) ∧ (∀ i : I, x - δ < inst.c i ↔ x ≤ inst.c i) := by
  have hb_mem : ∀ i : I, inst.b i ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c :=
    fun i ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hc_mem : ∀ i : I, inst.c i ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c :=
    fun i ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hne : ∀ y ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c, x - δ ≠ y := by
    intro y hy heq
    have hg := hgap x hx y hy (by linarith)
    rw [show x - y = δ by linarith, abs_of_pos hδ] at hg; linarith
  refine ⟨fun i ↦ hne _ (hb_mem i), fun i ↦ hne _ (hc_mem i),
    fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ ?_⟩, fun i ↦ ⟨fun h ↦ ?_, fun h ↦ by linarith⟩⟩
  · have hg := hgap x hx (inst.b i) (hb_mem i) (by linarith)
    rw [abs_of_pos (by linarith)] at hg; linarith
  · by_contra! hlt
    have hg := hgap x hx (inst.c i) (hc_mem i) (by linarith)
    rw [abs_of_pos (by linarith)] at hg; linarith

private lemma shift_add_props {I J : Type*} [Fintype I] [Fintype J]
    (inst : AssignmentInstance I J) {δ x : ℝ} (hδ : 0 < δ)
    (hx : x ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c)
    (hgap : ∀ u ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c,
      ∀ w ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c, u ≠ w → 2 * δ < |u - w|) :
    (∀ i : I, x + δ ≠ inst.b i) ∧ (∀ i : I, x + δ ≠ inst.c i) ∧
    (∀ i : I, inst.b i < x + δ ↔ inst.b i ≤ x) ∧ (∀ i : I, x + δ < inst.c i ↔ x < inst.c i) := by
  have hb_mem : ∀ i : I, inst.b i ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c :=
    fun i ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hc_mem : ∀ i : I, inst.c i ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c :=
    fun i ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hne : ∀ y ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c, x + δ ≠ y := by
    intro y hy heq
    have hg := hgap x hx y hy (by linarith)
    rw [show x - y = -δ by linarith, abs_neg, abs_of_pos hδ] at hg; linarith
  refine ⟨fun i ↦ hne _ (hb_mem i), fun i ↦ hne _ (hc_mem i),
    fun i ↦ ⟨fun h ↦ ?_, fun h ↦ by linarith⟩, fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ ?_⟩⟩
  · by_contra! hgt
    have hg := hgap (inst.b i) (hb_mem i) x hx (by linarith)
    rw [abs_of_pos (by linarith)] at hg; linarith
  · have hg := hgap (inst.c i) (hc_mem i) x hx (by linarith)
    rw [abs_of_pos (by linarith)] at hg; linarith

private lemma card_straddle_add_b_of_mem {I J : Type*} [Fintype I] [Fintype J]
    (inst : AssignmentInstance I J) (hbc_inj : Function.Injective (Sum.elim inst.b inst.c))
    {δ : ℝ} {v : I} {S : Finset I} (hvS : v ∈ S)
    (hbt_iff : ∀ i : I, inst.b i < inst.b v + δ ↔ inst.b i ≤ inst.b v)
    (htc_iff : ∀ i : I, inst.b v + δ < inst.c i ↔ inst.b v < inst.c i) :
    (S.filter (fun v' ↦ inst.b v' < inst.b v + δ ∧ inst.b v + δ < inst.c v')).card =
      (S.filter (fun v' ↦ inst.b v' < inst.b v ∧ inst.b v < inst.c v')).card + 1 := by
  classical
  have hv_not : v ∉ S.filter (fun v' ↦ inst.b v' < inst.b v ∧ inst.b v < inst.c v') := by simp
  rw [← Finset.card_insert_of_notMem hv_not]
  refine congrArg Finset.card ?_
  ext v'
  simp only [Finset.mem_filter, Finset.mem_insert, hbt_iff v', htc_iff v']
  refine ⟨fun ⟨hv'S, hble, hclt⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases heq : v' = v
    · exact Or.inl heq
    · have hbne : inst.b v' ≠ inst.b v :=
        fun hb ↦ heq (Sum.inl.inj (hbc_inj (by simpa using hb)))
      exact Or.inr ⟨hv'S, lt_of_le_of_ne hble hbne, hclt⟩
  · rcases h with rfl | ⟨hv'S, hblt, hclt⟩
    · exact ⟨hvS, le_rfl, b_lt_c_of_injective inst hbc_inj v'⟩
    · exact ⟨hv'S, hblt.le, hclt⟩

private lemma rank_le_of_mem_sdiff {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J)
    (hbc_inj : Function.Injective (Sum.elim inst.b inst.c))
    (hd_inj : Function.Injective inst.d) {X Y : Finset I}
    (hclean : IsCleanPair inst X Y) {M_X M_Y : I ≃ J}
    (hMX : inst.matchingObj X M_X = inst.cost X)
    (hMY : inst.matchingObj Y M_Y = inst.cost Y)
    {τ : Fin (Fintype.card I) ≃ J} (hτ : Antitone (inst.d ∘ τ))
    {v : I} (hv : v ∈ X \ Y) :
    (M_X.trans τ.symm) v ≤ (M_Y.trans τ.symm) v := by
  obtain ⟨hvX, hvY⟩ := Finset.mem_sdiff.mp hv
  rw [Fin.le_def]
  change ((τ.symm (M_X v) : Fin (Fintype.card I)) : ℕ) ≤
    ((τ.symm (M_Y v) : Fin (Fintype.card I)) : ℕ)
  rw [optMatching_rank_eq_card_lt inst hbc_inj hd_inj hMX hτ v,
    optMatching_rank_eq_card_lt inst hbc_inj hd_inj hMY hτ v]
  refine Finset.card_le_card fun v' hv' ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    AssignmentInstance.effCost_of_mem inst hvX,
    AssignmentInstance.effCost_of_notMem inst hvY] at hv' ⊢
  by_cases hv'Y : v' ∈ Y
  · rw [AssignmentInstance.effCost_of_mem inst hv'Y]
    exact lt_of_le_of_lt (inst.b_le_effCost X v') (lt_of_lt_of_le hv' (inst.b_le_c v))
  · rw [AssignmentInstance.effCost_of_notMem inst hv'Y]
    by_cases hv'X : v' ∈ X
    · rw [AssignmentInstance.effCost_of_mem inst hv'X] at hv'
      have hv'_sd : v' ∈ symmDiff X Y := Finset.mem_symmDiff.mpr (Or.inl ⟨hv'X, hv'Y⟩)
      have hv_sd : v ∈ symmDiff X Y := Finset.mem_symmDiff.mpr (Or.inl ⟨hvX, hvY⟩)
      have hc_le : inst.c v' ≤ inst.c v := by
        by_contra! hc_gt
        exact (isCleanPair_iff inst X Y).mp hclean ⟨v', hv'_sd, v, hv_sd, hv', hc_gt⟩
      have hne : v' ≠ v := fun heq ↦ (heq ▸ hv').false
      have hc_ne : inst.c v' ≠ inst.c v :=
        fun heq ↦ hne (Sum.inr.inj (hbc_inj (by simpa using heq)))
      exact lt_of_le_of_ne hc_le hc_ne
    · rw [AssignmentInstance.effCost_of_notMem inst hv'X] at hv'
      exact lt_of_lt_of_le hv' (inst.b_le_c v)

private lemma cross_rank_disj_of_sdiff {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J)
    (hbc_inj : Function.Injective (Sum.elim inst.b inst.c))
    (hd_inj : Function.Injective inst.d) {X Y : Finset I}
    (hclean : IsCleanPair inst X Y)
    (hstrad : ∀ t : ℝ, (∀ i : I, t ≠ inst.b i) → (∀ i : I, t ≠ inst.c i) →
      |((X.filter (fun i ↦ inst.b i < t ∧ t < inst.c i)).card : ℤ) -
        ((Y.filter (fun i ↦ inst.b i < t ∧ t < inst.c i)).card : ℤ)| ≤ 1)
    {M_X M_Y : I ≃ J}
    (hMX : inst.matchingObj X M_X = inst.cost X)
    (hMY : inst.matchingObj Y M_Y = inst.cost Y)
    {τ : Fin (Fintype.card I) ≃ J} (hτ : Antitone (inst.d ∘ τ))
    {v₁ v₂ : I} (hv₁ : v₁ ∈ X \ Y) (hv₂ : v₂ ∈ Y \ X) :
    (M_Y.trans τ.symm) v₁ ≤ (M_X.trans τ.symm) v₂ ∨
      (M_Y.trans τ.symm) v₂ ≤ (M_X.trans τ.symm) v₁ := by
  classical
  obtain ⟨hv₁X, hv₁Y⟩ := Finset.mem_sdiff.mp hv₁
  obtain ⟨hv₂Y, hv₂X⟩ := Finset.mem_sdiff.mp hv₂
  have hv₁₂_ne : v₁ ≠ v₂ := fun heq ↦ hv₂X (heq ▸ hv₁X)
  have hb_ne : inst.b v₁ ≠ inst.b v₂ :=
    fun heq ↦ hv₁₂_ne (Sum.inl.inj (hbc_inj (by simpa using heq)))
  obtain ⟨δ, hδ, hgap⟩ := exists_pos_gap_isolating inst
  rcases lt_or_gt_of_ne hb_ne with hb_lt | hb_gt
  · left
    rw [Fin.le_def]
    change ((τ.symm (M_Y v₁) : Fin (Fintype.card I)) : ℕ) ≤
      ((τ.symm (M_X v₂) : Fin (Fintype.card I)) : ℕ)
    rw [optMatching_rank_eq_card_lt inst hbc_inj hd_inj hMY hτ v₁,
      card_effCost_lt_of_notMem inst hbc_inj hv₁Y,
      optMatching_rank_eq_card_lt inst hbc_inj hd_inj hMX hτ v₂]
    have hv₁_sd : v₁ ∈ symmDiff X Y := Finset.mem_symmDiff.mpr (Or.inl ⟨hv₁X, hv₁Y⟩)
    have hv₂_sd : v₂ ∈ symmDiff X Y := Finset.mem_symmDiff.mpr (Or.inr ⟨hv₂Y, hv₂X⟩)
    have hc_le : inst.c v₁ ≤ inst.c v₂ := by
      by_contra! hc_gt
      exact (isCleanPair_iff inst X Y).mp hclean ⟨v₁, hv₁_sd, v₂, hv₂_sd, hb_lt, hc_gt⟩
    have hc_lt : inst.c v₁ < inst.c v₂ := lt_of_le_of_ne hc_le
      (fun heq ↦ hv₁₂_ne (Sum.inr.inj (hbc_inj (by simpa using heq))))
    have hcv₁_mem : inst.c v₁ ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v₁))
    obtain ⟨ht_b, ht_c, hbt_iff, htc_iff⟩ := shift_add_props inst hδ hcv₁_mem hgap
    let t : ℝ := inst.c v₁ + δ
    have hY_eq :
        Y.filter (fun v ↦ inst.b v < inst.c v₁ ∧ inst.c v₁ < inst.c v) =
          Y.filter (fun v ↦ inst.b v < t ∧ t < inst.c v) := by
      ext v
      simp only [Finset.mem_filter, t, hbt_iff v, htc_iff v]
      have hbc_ne : inst.b v ≠ inst.c v₁ := fun heq ↦
        Sum.inl_ne_inr (hbc_inj (show Sum.elim inst.b inst.c (Sum.inl v) =
          Sum.elim inst.b inst.c (Sum.inr v₁) by simpa using heq))
      exact and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 hbc_ne, h2⟩⟩
    let L₁ : Finset I := Finset.univ.filter (fun v ↦ inst.c v < inst.c v₁)
    let L₂ : Finset I := X.filter (fun v ↦ inst.b v < t ∧ t < inst.c v)
    let R : Finset I := Finset.univ.filter (fun v ↦ inst.effCost X v < inst.effCost X v₂)
    have hY_le_X1 : (Y.filter (fun v ↦ inst.b v < t ∧ t < inst.c v)).card ≤ L₂.card + 1 := by
      have hstrad_t := hstrad t ht_b ht_c
      dsimp only [L₂]
      rw [abs_le] at hstrad_t; omega
    have hdisj : Disjoint L₁ L₂ := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      linarith [(Finset.mem_filter.mp hv1).2, (htc_iff v).mp (Finset.mem_filter.mp hv2).2.2]
    have hv₁_notMem : v₁ ∉ L₁ ∪ L₂ := by
      simp only [Finset.mem_union, L₁, L₂, Finset.mem_filter, t, htc_iff v₁]
      rintro (⟨_, h1⟩ | ⟨_, _, h2⟩) <;> exact lt_irrefl _ (by assumption)
    have hins_sub : insert v₁ (L₁ ∪ L₂) ⊆ R := by
      intro v hv
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and,
        AssignmentInstance.effCost_of_notMem inst hv₂X]
      rcases Finset.mem_insert.mp hv with hv_eq | hv_u
      · rw [hv_eq]; exact lt_of_le_of_lt (inst.effCost_le_c X v₁) hc_lt
      · rcases Finset.mem_union.mp hv_u with hvL₁ | hvL₂
        · exact lt_of_le_of_lt (inst.effCost_le_c X v)
            (lt_trans (Finset.mem_filter.mp hvL₁).2 hc_lt)
        · obtain ⟨hvX, hbt, _⟩ := Finset.mem_filter.mp hvL₂
          rw [AssignmentInstance.effCost_of_mem inst hvX]
          exact lt_of_le_of_lt ((hbt_iff v).mp hbt) hc_lt
    have hcard_le : L₁.card + L₂.card + 1 ≤ R.card := by
      have h := Finset.card_le_card hins_sub
      rw [Finset.card_insert_of_notMem hv₁_notMem, Finset.card_union_of_disjoint hdisj] at h
      omega
    rw [hY_eq]
    change L₁.card + (Y.filter (fun v ↦ inst.b v < t ∧ t < inst.c v)).card ≤ R.card
    omega
  · right
    rw [Fin.le_def]
    change ((τ.symm (M_Y v₂) : Fin (Fintype.card I)) : ℕ) ≤
      ((τ.symm (M_X v₁) : Fin (Fintype.card I)) : ℕ)
    rw [optMatching_rank_eq_card_lt inst hbc_inj hd_inj hMY hτ v₂,
      card_effCost_lt_of_mem inst hbc_inj hv₂Y,
      optMatching_rank_eq_card_lt inst hbc_inj hd_inj hMX hτ v₁]
    have hbv₂_mem : inst.b v₂ ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v₂))
    obtain ⟨ht_b, ht_c, hbt_iff, htc_iff⟩ := shift_add_props inst hδ hbv₂_mem hgap
    let t : ℝ := inst.b v₂ + δ
    let L₁ : Finset I := Finset.univ.filter (fun v ↦ inst.c v < inst.b v₂)
    let L₂ : Finset I := X.filter (fun v ↦ inst.b v < t ∧ t < inst.c v)
    let R : Finset I := Finset.univ.filter (fun v ↦ inst.effCost X v < inst.effCost X v₁)
    have hY_le_X :
        (Y.filter (fun v ↦ inst.b v < inst.b v₂ ∧ inst.b v₂ < inst.c v)).card ≤ L₂.card := by
      have hcard_ins := card_straddle_add_b_of_mem inst hbc_inj hv₂Y hbt_iff htc_iff
      have hstrad_t := hstrad t ht_b ht_c
      dsimp only [L₂, t] at hstrad_t ⊢
      rw [abs_le] at hstrad_t; omega
    have hdisj : Disjoint L₁ L₂ := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      linarith [(Finset.mem_filter.mp hv1).2, (htc_iff v).mp (Finset.mem_filter.mp hv2).2.2]
    have hunion_sub : L₁ ∪ L₂ ⊆ R := by
      intro v hv
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and,
        AssignmentInstance.effCost_of_mem inst hv₁X]
      rcases Finset.mem_union.mp hv with hvL₁ | hvL₂
      · exact lt_of_le_of_lt (inst.effCost_le_c X v)
          (lt_trans (Finset.mem_filter.mp hvL₁).2 hb_gt)
      · obtain ⟨hvX, hbt, _⟩ := Finset.mem_filter.mp hvL₂
        rw [AssignmentInstance.effCost_of_mem inst hvX]
        exact lt_of_le_of_lt ((hbt_iff v).mp hbt) hb_gt
    have hcard_le : L₁.card + L₂.card ≤ R.card := by
      have h := Finset.card_le_card hunion_sub
      rwa [Finset.card_union_of_disjoint hdisj] at h
    change L₁.card + (Y.filter (fun v ↦ inst.b v < inst.b v₂ ∧ inst.b v₂ < inst.c v)).card ≤
      R.card
    omega

/-- Under pairwise distinct supplier unit costs and pairwise distinct customer demands sorted
decreasingly by `τ`, any optimal pair `(A, B)` and optimal matchings `M_A, M_B` satisfy the three
bipartite cycle-contraction invariants `SatisfiesCycleContractionHyp`. -/
theorem satisfiesCycleContractionHyp_of_isOptimalPair {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (inst : AssignmentInstance I J)
    (hbc_inj : Function.Injective (Sum.elim inst.b inst.c))
    (hd_inj : Function.Injective inst.d) {A B : Finset I}
    (hopt : IsOptimalPair inst A B) {M_A M_B : I ≃ J}
    (hMA : inst.matchingObj A M_A = inst.cost A)
    (hMB : inst.matchingObj B M_B = inst.cost B)
    {τ : Fin (Fintype.card I) ≃ J} (hτ : Antitone (inst.d ∘ τ)) :
    SatisfiesCycleContractionHyp A B (M_A.trans τ.symm) (M_B.trans τ.symm) := by
  classical
  have hcard : Fintype.card I = Fintype.card J := by simpa using Fintype.card_congr τ
  have hclean : IsCleanPair inst A B :=
    isCleanPair_of_isOptimalPair_of_injective inst hcard hbc_inj hd_inj hopt
  have hclean_symm : IsCleanPair inst B A := by
    rw [isCleanPair_iff] at hclean ⊢; rwa [symmDiff_comm]
  let μ_A : I ≃ Fin (Fintype.card I) := M_A.trans τ.symm
  let μ_B : I ≃ Fin (Fintype.card I) := M_B.trans τ.symm
  obtain ⟨δ, hδ, hgap⟩ := exists_pos_gap_isolating inst
  have hprop_a : ∀ v : I, v ∉ symmDiff A B → |((μ_A v : ℕ) : ℤ) - ((μ_B v : ℕ) : ℤ)| ≤ 1 := by
    intro v hv_not_sd
    have hAB_iff : v ∈ A ↔ v ∈ B := by
      rw [Finset.mem_symmDiff] at hv_not_sd; tauto
    by_cases hvA : v ∈ A
    · have hvB : v ∈ B := hAB_iff.mp hvA
      have hbv_mem : inst.b v ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
      obtain ⟨ht_b, ht_c, hbt_iff, htc_iff⟩ := shift_add_props inst hδ hbv_mem hgap
      let t : ℝ := inst.b v + δ
      have hrA : (μ_A v : ℕ) + 1 =
          (Finset.univ.filter (fun v' : I ↦ inst.c v' < inst.b v)).card +
            (A.filter (fun v' ↦ inst.b v' < t ∧ t < inst.c v')).card := by
        change ((τ.symm (M_A v) : Fin (Fintype.card I)) : ℕ) + 1 = _
        rw [optMatching_rank_eq_card_lt inst hbc_inj hd_inj hMA hτ v,
          card_effCost_lt_of_mem inst hbc_inj hvA, add_assoc]
        exact congrArg _ (card_straddle_add_b_of_mem inst hbc_inj hvA hbt_iff htc_iff).symm
      have hrB : (μ_B v : ℕ) + 1 =
          (Finset.univ.filter (fun v' : I ↦ inst.c v' < inst.b v)).card +
            (B.filter (fun v' ↦ inst.b v' < t ∧ t < inst.c v')).card := by
        change ((τ.symm (M_B v) : Fin (Fintype.card I)) : ℕ) + 1 = _
        rw [optMatching_rank_eq_card_lt inst hbc_inj hd_inj hMB hτ v,
          card_effCost_lt_of_mem inst hbc_inj hvB, add_assoc]
        exact congrArg _ (card_straddle_add_b_of_mem inst hbc_inj hvB hbt_iff htc_iff).symm
      have hdiff_eq : ((μ_A v : ℕ) : ℤ) - ((μ_B v : ℕ) : ℤ) =
          ((A.filter (fun v' ↦ inst.b v' < t ∧ t < inst.c v')).card : ℤ) -
            ((B.filter (fun v' ↦ inst.b v' < t ∧ t < inst.c v')).card : ℤ) := by omega
      rw [hdiff_eq]
      exact abs_card_straddling_sub_le_one inst hcard hd_inj hopt hclean ht_b ht_c
    · have hvB : v ∉ B := mt hAB_iff.mpr hvA
      have hcv_mem : inst.c v ∈ Finset.univ.image inst.b ∪ Finset.univ.image inst.c :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
      obtain ⟨ht_b, ht_c, hbt_iff, htc_iff⟩ := shift_sub_props inst hδ hcv_mem hgap
      let t : ℝ := inst.c v - δ
      have hfilter_eq : ∀ {S : Finset I}, v ∉ S →
          S.filter (fun v' ↦ inst.b v' < inst.c v ∧ inst.c v < inst.c v') =
            S.filter (fun v' ↦ inst.b v' < t ∧ t < inst.c v') := by
        intro S hvS; ext v'
        simp only [Finset.mem_filter, t, hbt_iff v', htc_iff v']
        refine ⟨fun ⟨hv'S, hblt, hclt⟩ ↦ ⟨hv'S, hblt, hclt.le⟩,
          fun ⟨hv'S, hblt, hcle⟩ ↦ ⟨hv'S, hblt, lt_of_le_of_ne hcle ?_⟩⟩
        have hne : v' ≠ v := fun heq ↦ hvS (heq ▸ hv'S)
        exact fun hc ↦ hne (Sum.inr.inj (hbc_inj (by simpa using hc.symm)))
      have hrA : (μ_A v : ℕ) =
          (Finset.univ.filter (fun v' : I ↦ inst.c v' < inst.c v)).card +
            (A.filter (fun v' ↦ inst.b v' < t ∧ t < inst.c v')).card := by
        change ((τ.symm (M_A v) : Fin (Fintype.card I)) : ℕ) = _
        rw [optMatching_rank_eq_card_lt inst hbc_inj hd_inj hMA hτ v,
          card_effCost_lt_of_notMem inst hbc_inj hvA, hfilter_eq hvA]
      have hrB : (μ_B v : ℕ) =
          (Finset.univ.filter (fun v' : I ↦ inst.c v' < inst.c v)).card +
            (B.filter (fun v' ↦ inst.b v' < t ∧ t < inst.c v')).card := by
        change ((τ.symm (M_B v) : Fin (Fintype.card I)) : ℕ) = _
        rw [optMatching_rank_eq_card_lt inst hbc_inj hd_inj hMB hτ v,
          card_effCost_lt_of_notMem inst hbc_inj hvB, hfilter_eq hvB]
      have hdiff_eq : ((μ_A v : ℕ) : ℤ) - ((μ_B v : ℕ) : ℤ) =
          ((A.filter (fun v' ↦ inst.b v' < t ∧ t < inst.c v')).card : ℤ) -
            ((B.filter (fun v' ↦ inst.b v' < t ∧ t < inst.c v')).card : ℤ) := by omega
      rw [hdiff_eq]
      exact abs_card_straddling_sub_le_one inst hcard hd_inj hopt hclean ht_b ht_c
  have hprop_b1 : ∀ v ∈ A \ B, μ_A v ≤ μ_B v :=
    fun v hv ↦ rank_le_of_mem_sdiff inst hbc_inj hd_inj hclean hMA hMB hτ hv
  have hprop_b2 : ∀ v ∈ B \ A, μ_B v ≤ μ_A v :=
    fun v hv ↦ rank_le_of_mem_sdiff inst hbc_inj hd_inj hclean_symm hMB hMA hτ hv
  rw [satisfiesCycleContractionHyp_iff]
  refine ⟨hprop_a, ⟨hprop_b1, hprop_b2⟩, ?_⟩
  rintro ⟨v₁, hv₁, v₂, hv₂, hmin, hmax⟩
  have hstrictA := strictMono_effCost_of_optMatching inst hbc_inj hd_inj hMA hτ
  have hstrictB := strictMono_effCost_of_optMatching inst hbc_inj hd_inj hMB hτ
  have hsame_side : ∀ {X Y : Finset I} (μ_X μ_Y : I ≃ Fin (Fintype.card I)),
      IsCleanPair inst X Y → StrictMono (inst.effCost X ∘ μ_X.symm) →
      StrictMono (inst.effCost Y ∘ μ_Y.symm) → (∀ v ∈ X \ Y, μ_X v ≤ μ_Y v) →
      v₁ ∈ X \ Y → v₂ ∈ X \ Y →
      min (μ_X v₁) (μ_Y v₁) < min (μ_X v₂) (μ_Y v₂) →
      max (μ_X v₂) (μ_Y v₂) < max (μ_X v₁) (μ_Y v₁) → False := by
    intro X Y μ_X μ_Y hcl hstX hstY hleXY hu₁ hu₂ hmn hmx
    rw [min_eq_left (hleXY v₁ hu₁), min_eq_left (hleXY v₂ hu₂)] at hmn
    rw [max_eq_right (hleXY v₂ hu₂), max_eq_right (hleXY v₁ hu₁)] at hmx
    obtain ⟨hu₁X, hu₁Y⟩ := Finset.mem_sdiff.mp hu₁
    obtain ⟨hu₂X, hu₂Y⟩ := Finset.mem_sdiff.mp hu₂
    have hb_lt : inst.b v₁ < inst.b v₂ := by
      simpa [Function.comp_apply, AssignmentInstance.effCost_of_mem inst hu₁X,
        AssignmentInstance.effCost_of_mem inst hu₂X] using hstX hmn
    have hc_lt : inst.c v₂ < inst.c v₁ := by
      simpa [Function.comp_apply, AssignmentInstance.effCost_of_notMem inst hu₂Y,
        AssignmentInstance.effCost_of_notMem inst hu₁Y] using hstY hmx
    exact (isCleanPair_iff inst X Y).mp hcl
      ⟨v₁, Finset.mem_symmDiff.mpr (Or.inl ⟨hu₁X, hu₁Y⟩),
       v₂, Finset.mem_symmDiff.mpr (Or.inl ⟨hu₂X, hu₂Y⟩), hb_lt, hc_lt⟩
  have hstrad_AB : ∀ t : ℝ, (∀ i : I, t ≠ inst.b i) → (∀ i : I, t ≠ inst.c i) →
      |((A.filter (fun i ↦ inst.b i < t ∧ t < inst.c i)).card : ℤ) -
        ((B.filter (fun i ↦ inst.b i < t ∧ t < inst.c i)).card : ℤ)| ≤ 1 :=
    fun t htb htc ↦ abs_card_straddling_sub_le_one inst hcard hd_inj hopt hclean htb htc
  have hstrad_BA : ∀ t : ℝ, (∀ i : I, t ≠ inst.b i) → (∀ i : I, t ≠ inst.c i) →
      |((B.filter (fun i ↦ inst.b i < t ∧ t < inst.c i)).card : ℤ) -
        ((A.filter (fun i ↦ inst.b i < t ∧ t < inst.c i)).card : ℤ)| ≤ 1 := by
    intro t htb htc; rw [abs_sub_comm]; exact hstrad_AB t htb htc
  rcases Finset.mem_symmDiff.mp hv₁ with hv₁AB | hv₁BA <;>
    rcases Finset.mem_symmDiff.mp hv₂ with hv₂AB | hv₂BA
  · exact hsame_side μ_A μ_B hclean hstrictA hstrictB hprop_b1
      (Finset.mem_sdiff.mpr hv₁AB) (Finset.mem_sdiff.mpr hv₂AB) hmin hmax
  · rw [min_eq_left (hprop_b1 v₁ (Finset.mem_sdiff.mpr hv₁AB)),
      min_eq_right (hprop_b2 v₂ (Finset.mem_sdiff.mpr hv₂BA))] at hmin
    rw [max_eq_left (hprop_b2 v₂ (Finset.mem_sdiff.mpr hv₂BA)),
      max_eq_right (hprop_b1 v₁ (Finset.mem_sdiff.mpr hv₁AB))] at hmax
    rcases cross_rank_disj_of_sdiff inst hbc_inj hd_inj hclean hstrad_AB hMA hMB hτ
      (Finset.mem_sdiff.mpr hv₁AB) (Finset.mem_sdiff.mpr hv₂BA) with h1 | h2
    · exact not_lt_of_ge h1 hmax
    · exact not_lt_of_ge h2 hmin
  · rw [min_eq_right (hprop_b2 v₁ (Finset.mem_sdiff.mpr hv₁BA)),
      min_eq_left (hprop_b1 v₂ (Finset.mem_sdiff.mpr hv₂AB))] at hmin
    rw [max_eq_right (hprop_b1 v₂ (Finset.mem_sdiff.mpr hv₂AB)),
      max_eq_left (hprop_b2 v₁ (Finset.mem_sdiff.mpr hv₁BA))] at hmax
    rcases cross_rank_disj_of_sdiff inst hbc_inj hd_inj hclean_symm hstrad_BA hMB hMA hτ
      (Finset.mem_sdiff.mpr hv₁BA) (Finset.mem_sdiff.mpr hv₂AB) with h1 | h2
    · exact not_lt_of_ge h1 hmax
    · exact not_lt_of_ge h2 hmin
  · rw [min_comm (μ_A v₁) (μ_B v₁), min_comm (μ_A v₂) (μ_B v₂)] at hmin
    rw [max_comm (μ_A v₂) (μ_B v₂), max_comm (μ_A v₁) (μ_B v₁)] at hmax
    exact hsame_side μ_B μ_A hclean_symm hstrictB hstrictA hprop_b2
      (Finset.mem_sdiff.mpr hv₁BA) (Finset.mem_sdiff.mpr hv₂BA) hmin hmax

/-- Under pairwise distinct supplier unit costs and pairwise distinct customer demands, for any
optimal pair `(A, B)` and optimal matchings `M_A, M_B`, every alternating cycle `C` of
`M_A.trans M_B.symm` contains within `1` as many elements of `A` as of `B`:
`||A ∩ C| - |B ∩ C|| ≤ 1`. -/
theorem difference_of_one_per_cycle {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (inst : AssignmentInstance I J)
    (hbc_inj : Function.Injective (Sum.elim inst.b inst.c))
    (hd_inj : Function.Injective inst.d) {A B C : Finset I}
    (hopt : IsOptimalPair inst A B) {M_A M_B : I ≃ J}
    (hMA : inst.matchingObj A M_A = inst.cost A)
    (hMB : inst.matchingObj B M_B = inst.cost B)
    {v₀ : I} (hC : ∀ v : I, v ∈ C ↔ Equiv.Perm.SameCycle (M_A.trans M_B.symm) v₀ v) :
    |((A ∩ C).card : ℤ) - ((B ∩ C).card : ℤ)| ≤ 1 := by
  have hcard : Fintype.card I = Fintype.card J := Fintype.card_congr M_A
  obtain ⟨τ₀, hτ₀⟩ := exists_antitone_equiv inst.d
  let τ : Fin (Fintype.card I) ≃ J := (finCongr hcard).trans τ₀
  have hτ : Antitone (inst.d ∘ τ) := fun r₁ r₂ hr ↦ hτ₀ (by simpa using hr)
  have hH := satisfiesCycleContractionHyp_of_isOptimalPair inst hbc_inj hd_inj hopt hMA hMB hτ
  have hperm_eq : (M_A.trans τ.symm).trans (M_B.trans τ.symm).symm = M_A.trans M_B.symm := by
    ext v; simp
  exact abs_card_inter_sameCycle_sub_le_one hH (fun v ↦ by rw [hperm_eq]; exact hC v)

private lemma sameCycle_eq_of_fix {I : Type*} {σ : Equiv.Perm I} {v₀ v : I}
    (hsc : Equiv.Perm.SameCycle σ v₀ v) (hfix : σ v = v) :
    v₀ = v := by
  obtain ⟨k, hk⟩ := hsc.symm
  have hnat : ∀ n : ℕ, (σ ^ n) v = v := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
  have hzpow : (σ ^ k) v = v := by
    rcases k with n | n
    · rw [Int.ofNat_eq_natCast, zpow_natCast, hnat n]
    · apply (σ ^ (n + 1)).injective
      have h1 : (σ ^ (n + 1)) ((σ ^ Int.negSucc n) v) = v := by
        rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
        have hz : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
        rw [hz, zpow_zero, Equiv.Perm.one_apply]
      rw [h1, hnat (n + 1)]
  rw [← hk, hzpow]

/-- If all supplier unit costs `(b_i)_{i ∈ I}` and `(c_i)_{i ∈ I}` are pairwise distinct and all
customer demands `(d_j)_{j ∈ J}` are pairwise distinct in a balanced instance, then every optimal
extreme point (vertex) of `lpPolytope inst` is `{0, 1}`-integral. -/
theorem allOptimalVertices_integral {I J : Type*} [Fintype I] [Fintype J]
    (inst : AssignmentInstance I J) (hcard : Fintype.card I = Fintype.card J)
    (hbc_inj : Function.Injective (Sum.elim inst.b inst.c))
    (hd_inj : Function.Injective inst.d)
    {z : AssignEdge I J → ℝ} (hz_ext : z ∈ Set.extremePoints ℝ (lpPolytope inst))
    (hz_opt : IsOptimalLP inst z) :
    isIntegralVec z := by
  classical
  by_contra hz_nonint
  obtain ⟨A, B, M_A, M_B, t, hAk, hkB, _, ht_eq, hzt, hMA, hMB, hno_fix, hsame_cyc⟩ :=
    vertex_edge_matchings inst hcard hz_ext hz_nonint hz_opt
  have hopt : IsOptimalPair inst A B :=
    isOptimalPair_of_vertex_edge_matchings inst hcard hz_opt hAk hkB ht_eq hzt hMA hMB
  have hsd_ne : (symmDiff A B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hcard_eq := congrArg Finset.card (symmDiff_eq_bot.mp hemp)
    omega
  obtain ⟨v₀, hv₀⟩ := hsd_ne
  have hv₀_ne : M_A v₀ ≠ M_B v₀ := hno_fix v₀ hv₀
  let C : Finset I := Finset.univ.filter (fun v : I ↦ M_A v ≠ M_B v)
  have hC : ∀ v : I, v ∈ C ↔ Equiv.Perm.SameCycle (M_A.trans M_B.symm) v₀ v := by
    intro v
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun hv_ne ↦ hsame_cyc v₀ v hv₀_ne hv_ne, fun hsc hv_eq ↦ ?_⟩
    have hv₀v : v₀ = v := sameCycle_eq_of_fix hsc (by simp [hv_eq])
    exact hv₀_ne (hv₀v ▸ hv_eq)
  have hcyc_le := difference_of_one_per_cycle inst hbc_inj hd_inj hopt hMA hMB hC
  have hsdiff_eq : A \ C = B \ C := by
    ext v
    simp only [Finset.mem_sdiff, C, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    refine ⟨fun ⟨hvA, hv_eq⟩ ↦ ⟨?_, hv_eq⟩, fun ⟨hvB, hv_eq⟩ ↦ ⟨?_, hv_eq⟩⟩
    · by_contra hvB; exact hno_fix v (Finset.mem_symmDiff.mpr (Or.inl ⟨hvA, hvB⟩)) hv_eq
    · by_contra hvA; exact hno_fix v (Finset.mem_symmDiff.mpr (Or.inr ⟨hvB, hvA⟩)) hv_eq
  have hA_split : A.card = (A ∩ C).card + (A \ C).card :=
    (Finset.card_inter_add_card_sdiff A C).symm
  have hB_split : B.card = (B ∩ C).card + (B \ C).card :=
    (Finset.card_inter_add_card_sdiff B C).symm
  have hdiff_eq : ((A.card : ℤ) - (B.card : ℤ)) =
      ((A ∩ C).card : ℤ) - ((B ∩ C).card : ℤ) := by
    rw [hA_split, hB_split, hsdiff_eq]; omega
  rw [← hdiff_eq, abs_le] at hcyc_le
  omega

/-! ### Non-vacuity witness for `allOptimalVertices_integral` -/

/-- Concrete `3 × 3` assignment instance with pairwise distinct supplier unit costs
`b = ![0, 2, 5]`, `c = ![1, 4, 7]`, pairwise distinct customer demands `d = ![3, 2, 1]`, and
upgrade budget `k = 1`. -/
def distinctOptInst : AssignmentInstance (Fin 3) (Fin 3) where
  b := ![0, 2, 5]
  c := ![1, 4, 7]
  d := ![3, 2, 1]
  k := 1
  b_nonneg := fun i ↦ by fin_cases i <;> norm_num
  b_le_c := fun i ↦ by fin_cases i <;> norm_num
  d_nonneg := fun j ↦ by fin_cases j <;> norm_num
  k_le_card := by decide

/-- Joint non-vacuity witness on `distinctOptInst`: all hypotheses of
`allOptimalVertices_integral` are satisfied simultaneously, an optimal extreme point of
`lpPolytope distinctOptInst` exists, and every optimal extreme point is `{0, 1}`-integral. -/
theorem distinctOptInst_optimalVertices_nonempty_and_integral :
    Function.Injective (Sum.elim distinctOptInst.b distinctOptInst.c) ∧
      Function.Injective distinctOptInst.d ∧
      (∃ z ∈ Set.extremePoints ℝ (lpPolytope distinctOptInst),
        IsOptimalLP distinctOptInst z) ∧
      (∀ z ∈ Set.extremePoints ℝ (lpPolytope distinctOptInst),
        IsOptimalLP distinctOptInst z → isIntegralVec z) := by
  have hbc_inj : Function.Injective (Sum.elim distinctOptInst.b distinctOptInst.c) := by
    rintro (i₁ | i₁) (i₂ | i₂) h <;> fin_cases i₁ <;> fin_cases i₂ <;>
      simp [distinctOptInst] at h ⊢
  have hd_inj : Function.Injective distinctOptInst.d := by
    intro j₁ j₂ h; fin_cases j₁ <;> fin_cases j₂ <;> simp [distinctOptInst] at h ⊢
  refine ⟨hbc_inj, hd_inj, exists_isOptimalLP_extremePoint distinctOptInst rfl, fun z hz ho ↦
    allOptimalVertices_integral distinctOptInst rfl hbc_inj hd_inj hz ho⟩

end CycleBalanceAndAllIntegral

end Papers.arxiv_2504_07663
