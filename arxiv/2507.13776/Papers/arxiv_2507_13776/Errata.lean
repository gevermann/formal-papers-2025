module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Hou, Tianyun Tang, Kim-Chuan Toh,
   "RiNNAL+: a Riemannian ALM Solver for SDP-RLT Relaxations of Mixed-Binary Quadratic
   Programs", arXiv:2507.13776 (v1), https://arxiv.org/abs/2507.13776. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_13776.ALMFramework
public import Papers.arxiv_2507_13776.Benchmarks
public import Papers.arxiv_2507_13776.ConvexLifting
public import Papers.arxiv_2507_13776.Examples
public import Papers.arxiv_2507_13776.Relaxations

/-!
# Counterexamples for Printed Statement Discrepancies

Formalization of concrete counterexamples on canonical carriers satisfying all standing
assumptions for four printed display discrepancies in Di Hou, Tianyun Tang, and Kim-Chuan Toh,
"RiNNAL+: a Riemannian ALM Solver for SDP-RLT Relaxations of Mixed-Binary Quadratic Programs"
(`arXiv:2507.13776v1`, `main.tex`), under standard Lean axioms.

## Counterexamples

1. **Complementarity set $\mathcal{E}_C$ in `\eqref{COMP}` (`Example~\ref{example-SMBQP}`)**:
   `erratumCompProblem1` (strict gap $v^{\mathrm{DNN}} \le v^{P_1} \le -2 < -1 \le
   v^{\mathrm{COMP}}_{\mathrm{lit}}$ with both feasible sets nonempty) and `erratumCompProblem2`
   ($v^{\mathrm{DNN}} = 0$ while the literal Cartesian-product complementarity feasible set is
   empty).
2. **Complementarity reformulation `\eqref{prob-sstqp-v3}` (`Subsection~\ref{subsec-SStQP}`)**:
   `erratumSStQPEye` ($Q = I_2, \rho = 1$, where the omitted simplex constraints lower the value
   from $1$ to $0$) and `-erratumSStQPEye` ($Q = -I_2, \rho = 1$, where the value drops from $-1$
   to $-\infty$).
3. **Cone $\mathcal{K}$ intermediate display (`Subsection~\ref{subsec-CVX-phase}`)**:
   `erratumConeA`, `erratumConeB`, and both `0` and the nonzero PSD matrix `erratumConeY` in
   `subspacePsdCone (rltConeMatrix erratumConeA erratumConeB)` satisfying $Ax = z b$ while
   $Ax \ne b$.
4. **Relative dual residual $\mathrm{R}_d$ (`Subsection~\ref{subsec-experiments}`)**:
   `erratumDualSDP` with KKT tuple `(erratumDualY, 0, 0, 0, erratumDualS)` where
   `relDualRes erratumDualS = 0` and `relMaxRes = 0` while `relDualResLiteral erratumDualS = 1/2`,
   together with the dual-infeasible matrix `-erratumDualS` where `relDualResLiteral = 0` while
   `relDualRes = 1/2`.
-/

namespace Papers.arxiv_2507_13776

@[expose] public section

open Matrix

/-! ### Discrepancy 1: Cartesian-product vs matched-pair complementarity in `(COMP)` -/

section ErratumComp

private lemma compLiteral_blockMat_inl_inl {m n : ℕ} (prob : EqualityMBQPProblem m n)
    {Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin prob.B.card))}
    (hY' : Y' ∈ compLiteralFeasible prob) (k j : Fin prob.B.card) :
    (blockMat Y').toMatrix (.inl (prob.B.orderEmbOfFin rfl k))
      (.inl (prob.B.orderEmbOfFin rfl j)) =
      blockVec Y' (.inl (prob.B.orderEmbOfFin rfl j)) := by
  rcases (mem_compLiteralFeasible_iff prob Y').mp hY' with ⟨⟨_, hAX, h3, _⟩, _, _⟩
  have h := congrFun (congrFun hAX (.inr k)) (.inl (prob.B.orderEmbOfFin rfl j))
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, dnnEqMatrix_inr_inl, smbqpToMBQP_G_apply,
    ite_mul, one_mul, zero_mul, dnnEqMatrix_inr_inr, Matrix.vecMulVec_apply, dnnRhsVec_inr,
    smbqpToMBQP_d, Pi.one_apply] at h
  rw [Finset.sum_eq_single (prob.B.orderEmbOfFin rfl k) (fun a _ ha ↦ by simp [ha])
    (fun hk ↦ False.elim (hk (Finset.mem_univ _))),
    Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb.symm])
    (fun hk ↦ False.elim (hk (Finset.mem_univ k)))] at h
  simp only [↓reduceIte] at h
  rw [Matrix.SymmFrobenius.toMatrix_apply_comm (blockMat Y') (.inr k)
    (.inl (prob.B.orderEmbOfFin rfl j)), h3 j k, add_zero] at h
  exact h

private lemma compLiteral_blockVec_eq {m n : ℕ} (prob : EqualityMBQPProblem m n)
    {Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin n ⊕ Fin prob.B.card))}
    (hY' : Y' ∈ compLiteralFeasible prob) (k j : Fin prob.B.card) :
    blockVec Y' (.inl (prob.B.orderEmbOfFin rfl k)) =
      blockVec Y' (.inl (prob.B.orderEmbOfFin rfl j)) := by
  rw [← compLiteral_blockMat_inl_inl prob hY' j k,
    Matrix.SymmFrobenius.toMatrix_apply_comm, compLiteral_blockMat_inl_inl prob hY' k j]

private lemma exists_orderEmb_eq {n : ℕ} {B : Finset (Fin n)} {i : Fin n} (hi : i ∈ B) :
    ∃ k : Fin B.card, B.orderEmbOfFin rfl k = i := by
  have hmem : i ∈ Set.range (B.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact hi
  exact hmem

private lemma rank_ones_row_eq_one {n : ℕ} (hn : 0 < n) :
    (Matrix.of fun (_ : Fin 1) (_ : Fin n) ↦ (1 : ℝ)).rank = 1 := by
  refine le_antisymm (by simpa using (Matrix.of fun (_ : Fin 1) (_ : Fin n) ↦
    (1 : ℝ)).rank_le_card_height) ?_
  rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
  refine ⟨Function.Embedding.refl (Fin 1),
    ⟨fun _ ↦ ⟨0, hn⟩, fun a b _ ↦ Subsingleton.elim a b⟩, ?_⟩
  simp only [Matrix.det_unique, Fin.default_eq_zero, Matrix.submatrix_apply, Matrix.of_apply,
    ne_eq, one_ne_zero, not_false_eq_true]

/-- Concrete `(MBQP-E)` instance with $n = 3$, $m = 1$, $A = [1, 1, 1]$, $b = [1]$, $B = \{0, 1\}$,
$Q = 0$, and $c = (-1, 0, 0)^\top$ separating `(DNN)` from the literal Cartesian-product
complementarity set while both remain feasible. -/
def erratumCompProblem1 : EqualityMBQPProblem 1 3 where
  Q := 0
  c := ![-1, 0, 0]
  A := Matrix.of fun _ _ ↦ 1
  b := fun _ ↦ 1
  B := insert 0 {1}

/-- `erratumCompProblem1` satisfies the standing full-row-rank and nonnegative-RHS assumptions. -/
theorem erratumCompProblem1_hasStandardAssumptions :
    erratumCompProblem1.HasStandardAssumptions := by
  rw [EqualityMBQPProblem.hasStandardAssumptions_iff]
  exact ⟨rank_ones_row_eq_one (by omega), fun _ ↦ zero_le_one⟩

private lemma erratumCompProblem1_inner_eq
    (Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin 3 ⊕ Fin erratumCompProblem1.B.card))) :
    inner ℝ (dnnCostMatrix (smbqpToMBQP erratumCompProblem1)) Y' =
      -2 * blockVec Y' (.inl 0) := by
  have hQ : erratumCompProblem1.Q = 0 := rfl
  have hc : erratumCompProblem1.c = ![-1, 0, 0] := rfl
  have hQ0 : blockMat (dnnCostMatrix (smbqpToMBQP erratumCompProblem1)) = 0 := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    rw [toMatrix_blockMat_dnnCostMatrix, smbqpToMBQP_Q, hQ, map_zero, map_zero,
      Matrix.fromBlocks_zero]
  conv_lhs => rw [← blockSymm_eta (dnnCostMatrix (smbqpToMBQP erratumCompProblem1)),
    ← blockSymm_eta Y']
  rw [inner_blockSymm, blockZ_dnnCostMatrix, blockVec_dnnCostMatrix, hQ0, inner_zero_left,
    zero_mul, zero_add, add_zero, dotProduct, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, smbqpToMBQP_c, hc, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma erratumCompProblem1_rowSum_eq
    {Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin 3 ⊕ Fin erratumCompProblem1.B.card))}
    (h1 : dnnEqMatrix (smbqpToMBQP erratumCompProblem1) *ᵥ blockVec Y' =
      dnnRhsVec (smbqpToMBQP erratumCompProblem1)) :
    blockVec Y' (.inl 0) + blockVec Y' (.inl 1) + blockVec Y' (.inl 2) = 1 := by
  have h := congrFun h1 (.inl 0)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at h
  simp only [dnnEqMatrix_inl_inl, dnnEqMatrix_inl_inr, smbqpToMBQP_A, smbqpToMBQP_b,
    dnnRhsVec_inl, erratumCompProblem1, Matrix.of_apply, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.sum_univ_three] at h
  exact h

/-- Both `dnnFeasible (smbqpToMBQP erratumCompProblem1)` and
`compLiteralFeasible erratumCompProblem1` are nonempty. -/
theorem erratumCompProblem1_feasible_nonempty :
    (dnnFeasible (smbqpToMBQP erratumCompProblem1)).Nonempty ∧
    (compLiteralFeasible erratumCompProblem1).Nonempty := by
  set P := smbqpToMBQP erratumCompProblem1
  let x : Fin 3 → ℝ := ![0, 0, 1]
  have hx : x ∈ mbqpFeasible P := by
    rw [← smbqpFeasible_eq_mbqpFeasible, mem_smbqpFeasible_iff]
    refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i ↦ by fin_cases i <;> norm_num [x]⟩
    · ext i; fin_cases i
      simp [erratumCompProblem1, Matrix.mulVec, dotProduct, Fin.sum_univ_three, x]
    · simp only [erratumCompProblem1, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> norm_num [x]
    · simp only [erratumCompProblem1, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [x]
  set Y := blockSymm 1 x (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 x))
  have hY : Y ∈ sdpRltFeasible P := outerSelf_mem_sdpRltFeasible P hx
  have hY' : phiLinearMap P.G P.d Y ∈ dnnFeasible P := (lemma_F1_F2 P).1 hY
  refine ⟨⟨_, hY'⟩, ⟨phiLinearMap P.G P.d Y, ?_⟩⟩
  rw [mem_compLiteralFeasible_iff]
  rcases (mem_dnnFeasible_iff P _).mp hY' with ⟨hEq, hPsd, hNN⟩
  rcases (mem_dnnEqSet_iff P _).mp hEq with ⟨hAx, hAX, _, hZ⟩
  refine ⟨⟨hAx, hAX, fun i j ↦ ?_, hZ⟩, hPsd, hNN⟩
  have hmem : erratumCompProblem1.B.orderEmbOfFin rfl i ∈ erratumCompProblem1.B :=
    Finset.orderEmbOfFin_mem _ rfl i
  have hxi : x (erratumCompProblem1.B.orderEmbOfFin rfl i) = 0 := by
    have hmem' : erratumCompProblem1.B.orderEmbOfFin rfl i = 0 ∨
        erratumCompProblem1.B.orderEmbOfFin rfl i = 1 := by
      simpa [erratumCompProblem1] using hmem
    rcases hmem' with h | h <;> simp [h, x]
  have hentry := congrFun (congrFun (toMatrix_phiLinearMap P.G P.d Y)
    (.inr (.inl (erratumCompProblem1.B.orderEmbOfFin rfl i)))) (.inr (.inr j))
  rw [toMatrix_blockMat_apply, hentry]
  dsimp only [Y]
  simp only [toMatrix_blockSymm_inr_inr, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
    Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
    Matrix.mul_apply, blockVec_blockSymm, blockMat_blockSymm,
    Matrix.SymmFrobenius.toMatrix_outerSelf_apply, hxi, mul_zero,
    Finset.sum_const_zero, sub_self]

/-- Every point `Y' ∈ compLiteralFeasible erratumCompProblem1` has equal first two coordinates,
satisfies `blockVec Y' (.inl 0) ≤ 1 / 2`, and has objective value at least `-1`. -/
theorem erratumCompProblem1_literal_bounds
    {Y' : Matrix.SymmFrobenius (Unit ⊕ (Fin 3 ⊕ Fin erratumCompProblem1.B.card))}
    (hY' : Y' ∈ compLiteralFeasible erratumCompProblem1) :
    blockVec Y' (.inl 0) = blockVec Y' (.inl 1) ∧
    blockVec Y' (.inl 0) ≤ 1 / 2 ∧
    -1 ≤ inner ℝ (dnnCostMatrix (smbqpToMBQP erratumCompProblem1)) Y' := by
  obtain ⟨k₀, hk₀⟩ := exists_orderEmb_eq (show (0 : Fin 3) ∈ erratumCompProblem1.B by
    simp [erratumCompProblem1])
  obtain ⟨k₁, hk₁⟩ := exists_orderEmb_eq (show (1 : Fin 3) ∈ erratumCompProblem1.B by
    simp [erratumCompProblem1])
  have heq : blockVec Y' (.inl 0) = blockVec Y' (.inl 1) := by
    have h := compLiteral_blockVec_eq erratumCompProblem1 hY' k₀ k₁
    rwa [hk₀, hk₁] at h
  rcases (mem_compLiteralFeasible_iff erratumCompProblem1 Y').mp hY' with ⟨⟨h1, _, _, _⟩, _, hNN⟩
  have hsum := erratumCompProblem1_rowSum_eq h1
  have hx2 : 0 ≤ blockVec Y' (.inl 2) := hNN (.inr (.inl 2)) (.inl ())
  have hle : blockVec Y' (.inl 0) ≤ 1 / 2 := by linarith
  refine ⟨heq, hle, ?_⟩
  rw [erratumCompProblem1_inner_eq]; linarith

private lemma erratumCompProblem1_basis0_mem : ![1, 0, 0] ∈ smbqpFeasible erratumCompProblem1 := by
  rw [mem_smbqpFeasible_iff]
  refine ⟨?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i ↦ by fin_cases i <;> norm_num⟩
  · ext i; fin_cases i
    simp [erratumCompProblem1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp only [erratumCompProblem1, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> norm_num
  · simp only [erratumCompProblem1, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp

private lemma erratumCompProblem1_basis0_obj :
    equalityMbqpObj erratumCompProblem1 ![1, 0, 0] = -2 := by
  simp [erratumCompProblem1, dotProduct, Fin.sum_univ_three]

/-- The primal optimal value of `erratumCompProblem1` is at most `-2` (attained at `![1, 0, 0]`). -/
theorem erratumCompProblem1_smbqpOptVal_le :
    smbqpOptVal erratumCompProblem1 ≤ ((-2 : ℝ) : EReal) := by
  rw [smbqpOptVal_def, ← erratumCompProblem1_basis0_obj]
  exact sInf_le ⟨![1, 0, 0], erratumCompProblem1_basis0_mem, rfl⟩

/-- Strict extended-real gap showing that the literal Cartesian-product complementarity value
strictly exceeds both `dnnOptVal` and `smbqpOptVal` on `erratumCompProblem1`. -/
theorem erratumCompProblem1_strict_gap :
    dnnOptVal (smbqpToMBQP erratumCompProblem1) < compLiteralOptVal erratumCompProblem1 ∧
    smbqpOptVal erratumCompProblem1 < compLiteralOptVal erratumCompProblem1 := by
  have hlit : ((-1 : ℝ) : EReal) ≤ compLiteralOptVal erratumCompProblem1 := by
    rw [compLiteralOptVal_def]
    refine le_sInf ?_
    rintro _ ⟨Y', hY', rfl⟩
    exact EReal.coe_le_coe_iff.mpr (erratumCompProblem1_literal_bounds hY').2.2
  have hlt : ((-2 : ℝ) : EReal) < ((-1 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by norm_num)
  have hgap2 : smbqpOptVal erratumCompProblem1 < compLiteralOptVal erratumCompProblem1 :=
    (erratumCompProblem1_smbqpOptVal_le.trans_lt hlt).trans_le hlit
  obtain ⟨_, _, hDnnComp, hCompSmbqp, _, _⟩ := thm_tightness_SMBQP erratumCompProblem1
  exact ⟨(hDnnComp.trans_le hCompSmbqp).trans_lt hgap2, hgap2⟩

/-- Strict real-valued gap showing that `compLiteralRealOptVal` strictly exceeds both
`dnnRealOptVal` and `smbqpRealOptVal` on `erratumCompProblem1`. -/
theorem erratumCompProblem1_real_strict_gap :
    dnnRealOptVal (smbqpToMBQP erratumCompProblem1) < compLiteralRealOptVal erratumCompProblem1 ∧
    smbqpRealOptVal erratumCompProblem1 < compLiteralRealOptVal erratumCompProblem1 := by
  set P := smbqpToMBQP erratumCompProblem1
  have hlit : (-1 : ℝ) ≤ compLiteralRealOptVal erratumCompProblem1 := by
    rw [compLiteralRealOptVal_def]
    refine le_csInf (erratumCompProblem1_feasible_nonempty.2.image _) ?_
    rintro _ ⟨Y', hY', rfl⟩
    exact (erratumCompProblem1_literal_bounds hY').2.2
  have hx := erratumCompProblem1_basis0_mem
  have hval := erratumCompProblem1_basis0_obj
  have hbdd_smbqp : BddBelow (equalityMbqpObj erratumCompProblem1 ''
      smbqpFeasible erratumCompProblem1) := by
    refine ⟨-2, ?_⟩
    rintro _ ⟨x, hx', rfl⟩
    have hsum : x 0 + x 1 + x 2 = 1 := by
      have h := congrFun hx'.1 0
      simpa [erratumCompProblem1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
    have hx0 : x 0 ≤ 1 := by linarith [hx'.2.2.2 1, hx'.2.2.2 2]
    have hobj : equalityMbqpObj erratumCompProblem1 x = -2 * x 0 := by
      simp [erratumCompProblem1, dotProduct, Fin.sum_univ_three]
    linarith
  have hsmbqp_le : smbqpRealOptVal erratumCompProblem1 ≤ -2 := by
    rw [smbqpRealOptVal_def]
    exact csInf_le hbdd_smbqp ⟨![1, 0, 0], hx, hval⟩
  have hbdd_dnn : BddBelow ((fun Y' ↦ inner ℝ (dnnCostMatrix P) Y') '' dnnFeasible P) := by
    refine ⟨-2, ?_⟩
    rintro _ ⟨Y', hY', rfl⟩
    rcases (mem_dnnFeasible_iff P Y').mp hY' with ⟨hEq, _, hNN⟩
    rcases (mem_dnnEqSet_iff P Y').mp hEq with ⟨h1, _, _, _⟩
    have hsum := erratumCompProblem1_rowSum_eq h1
    have h1nn : 0 ≤ blockVec Y' (.inl 1) := hNN (.inr (.inl 1)) (.inl ())
    have h2nn : 0 ≤ blockVec Y' (.inl 2) := hNN (.inr (.inl 2)) (.inl ())
    dsimp only; rw [erratumCompProblem1_inner_eq]; linarith
  have hY1 : phiLinearMap P.G P.d
      (blockSymm 1 ![1, 0, 0] (Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 ![1, 0, 0]))) ∈
      dnnFeasible P :=
    (lemma_F1_F2 P).1 (outerSelf_mem_sdpRltFeasible P
      (smbqpFeasible_eq_mbqpFeasible erratumCompProblem1 ▸ hx))
  have hdnn_le : dnnRealOptVal P ≤ -2 := by
    rw [dnnRealOptVal_def]
    refine csInf_le hbdd_dnn ⟨_, hY1, ?_⟩
    dsimp only
    rw [inner_dnnCostMatrix_phiLinearMap, inner_mbqpCostMatrix_outerSelf, mbqpObj_smbqpToMBQP, hval]
  exact ⟨by linarith, by linarith⟩

/-- Concrete `(MBQP-E)` instance with $n = 2$, $m = 1$, $A = [1, 1]$, $b = [1]$, $B = \{0, 1\}$,
$Q = 0$, and $c = 0$ where `(DNN)` is feasible with optimal value `0` while the literal
Cartesian-product complementarity feasible set is empty. -/
def erratumCompProblem2 : EqualityMBQPProblem 1 2 where
  Q := 0
  c := 0
  A := Matrix.of fun _ _ ↦ 1
  b := fun _ ↦ 1
  B := Finset.univ

/-- `erratumCompProblem2` satisfies the standing full-row-rank and nonnegative-RHS assumptions. -/
theorem erratumCompProblem2_hasStandardAssumptions :
    erratumCompProblem2.HasStandardAssumptions := by
  rw [EqualityMBQPProblem.hasStandardAssumptions_iff]
  exact ⟨rank_ones_row_eq_one (by omega), fun _ ↦ zero_le_one⟩

/-- The `(DNN)` feasible set of `smbqpToMBQP erratumCompProblem2` is nonempty. -/
theorem erratumCompProblem2_dnnFeasible_nonempty :
    (dnnFeasible (smbqpToMBQP erratumCompProblem2)).Nonempty := by
  set P := smbqpToMBQP erratumCompProblem2
  have hx : ![1, 0] ∈ mbqpFeasible P := by
    rw [← smbqpFeasible_eq_mbqpFeasible, mem_smbqpFeasible_iff]
    refine ⟨?_, fun i _ ↦ by fin_cases i <;> norm_num,
      fun i _ ↦ by fin_cases i <;> simp, fun i ↦ by fin_cases i <;> norm_num⟩
    ext i; fin_cases i
    simp [erratumCompProblem2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ⟨_, (lemma_F1_F2 P).1 (outerSelf_mem_sdpRltFeasible P hx)⟩

/-- The literal Cartesian-product complementarity feasible set of `erratumCompProblem2` is
empty. -/
theorem erratumCompProblem2_compLiteralFeasible_empty :
    compLiteralFeasible erratumCompProblem2 = ∅ := by
  ext Y'; simp only [Set.mem_empty_iff_false, iff_false]; intro hY'
  have hA : erratumCompProblem2.A = Matrix.of fun _ _ ↦ 1 := rfl
  have hb : erratumCompProblem2.b = fun _ ↦ 1 := rfl
  obtain ⟨k₀, hk₀⟩ := exists_orderEmb_eq (show (0 : Fin 2) ∈ erratumCompProblem2.B by
    simp [erratumCompProblem2])
  obtain ⟨k₁, hk₁⟩ := exists_orderEmb_eq (show (1 : Fin 2) ∈ erratumCompProblem2.B by
    simp [erratumCompProblem2])
  have h00 : (blockMat Y').toMatrix (.inl 0) (.inl 0) = blockVec Y' (.inl 0) := by
    have h := compLiteral_blockMat_inl_inl erratumCompProblem2 hY' k₀ k₀
    rwa [hk₀] at h
  have h10 : (blockMat Y').toMatrix (.inl 1) (.inl 0) = blockVec Y' (.inl 0) := by
    have h := compLiteral_blockMat_inl_inl erratumCompProblem2 hY' k₁ k₀
    rwa [hk₀, hk₁] at h
  have hxeq : blockVec Y' (.inl 0) = blockVec Y' (.inl 1) := by
    have h := compLiteral_blockVec_eq erratumCompProblem2 hY' k₀ k₁
    rwa [hk₀, hk₁] at h
  rcases (mem_compLiteralFeasible_iff erratumCompProblem2 Y').mp hY' with ⟨⟨h1, h2, _, _⟩, _, _⟩
  have hrowX := congrFun (congrFun h2 (.inl 0)) (.inl 0)
  rw [Matrix.mul_apply, Fintype.sum_sum_type] at hrowX
  simp only [dnnEqMatrix_inl_inl, dnnEqMatrix_inl_inr, smbqpToMBQP_A, smbqpToMBQP_b,
    dnnRhsVec_inl, hA, hb, Matrix.of_apply, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.vecMulVec_apply, Fin.sum_univ_two] at hrowX
  have hrowx := congrFun h1 (.inl 0)
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at hrowx
  simp only [dnnEqMatrix_inl_inl, dnnEqMatrix_inl_inr, smbqpToMBQP_A, smbqpToMBQP_b,
    dnnRhsVec_inl, hA, hb, Matrix.of_apply, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.sum_univ_two] at hrowx
  rw [h00, h10] at hrowX
  linarith

/-- On `erratumCompProblem2`, `dnnOptVal` equals `0` whereas `compLiteralOptVal` equals `⊤`, so
they are unequal. -/
theorem erratumCompProblem2_optVal_ne :
    dnnOptVal (smbqpToMBQP erratumCompProblem2) = (0 : ℝ) ∧
    compLiteralOptVal erratumCompProblem2 = ⊤ ∧
    dnnOptVal (smbqpToMBQP erratumCompProblem2) ≠ compLiteralOptVal erratumCompProblem2 := by
  have hQ : erratumCompProblem2.Q = 0 := rfl
  have hc : erratumCompProblem2.c = 0 := rfl
  have hQ0 : blockMat (dnnCostMatrix (smbqpToMBQP erratumCompProblem2)) = 0 := by
    apply Matrix.SymmFrobenius.toMatrix_injective
    rw [toMatrix_blockMat_dnnCostMatrix, smbqpToMBQP_Q, hQ, map_zero, map_zero,
      Matrix.fromBlocks_zero]
  have hinner0 : ∀ Z, inner ℝ (dnnCostMatrix (smbqpToMBQP erratumCompProblem2)) Z = 0 := by
    intro Z
    conv_lhs => rw [← blockSymm_eta (dnnCostMatrix (smbqpToMBQP erratumCompProblem2)),
      ← blockSymm_eta Z]
    rw [inner_blockSymm, blockZ_dnnCostMatrix, blockVec_dnnCostMatrix, hQ0, inner_zero_left,
      smbqpToMBQP_c, hc, zero_mul, zero_add, add_zero, dotProduct, Fintype.sum_sum_type]
    simp
  have hdnn : dnnOptVal (smbqpToMBQP erratumCompProblem2) = (0 : ℝ) := by
    rw [dnnOptVal_def]
    obtain ⟨Y', hY'⟩ := erratumCompProblem2_dnnFeasible_nonempty
    refine le_antisymm (sInf_le ⟨Y', hY', by dsimp only; rw [hinner0]⟩) (le_sInf ?_)
    rintro _ ⟨Z, _, rfl⟩; simp [hinner0]
  have hlit : compLiteralOptVal erratumCompProblem2 = ⊤ := by
    rw [compLiteralOptVal_def, erratumCompProblem2_compLiteralFeasible_empty, Set.image_empty,
      sInf_empty]
  refine ⟨hdnn, hlit, ?_⟩
  rw [hdnn, hlit]
  exact EReal.coe_ne_top 0

end ErratumComp

/-! ### Discrepancy 2: Omitted simplex constraints in complementarity `(SStQP)` -/

section ErratumSStQP

/-- Two-dimensional identity matrix $I_2 \in \mathbb{S}^2$ used to separate `sstqpFeasible₁`
from `sstqpLiteralFeasible₃`. -/
def erratumSStQPEye : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one

private lemma sstqpObj_eye (x : Fin 2 → ℝ) :
    sstqpObj erratumSStQPEye x = x 0 * x 0 + x 1 * x 1 := by
  rw [sstqpObj_apply, erratumSStQPEye, Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.one_mulVec,
    dotProduct, Fin.sum_univ_two]

private lemma sstqpFeasible₁_two_one_obj_eye {x : Fin 2 → ℝ} (hx : x ∈ sstqpFeasible₁ 2 1) :
    sstqpObj erratumSStQPEye x = 1 := by
  classical
  rcases (mem_sstqpFeasible₁_iff 2 1 x).mp hx with ⟨hsum, hl0, _⟩
  rw [Fin.sum_univ_two] at hsum
  have hzero : x 0 = 0 ∨ x 1 = 0 := by
    by_contra h
    push Not at h
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ 0) = Finset.univ := by
      ext i; fin_cases i <;> simp [h.1, h.2]
    have hcard : l0Norm x = 2 := by
      change (Finset.univ.filter fun i : Fin 2 ↦ x i ≠ 0).card = 2
      rw [hfilt]; simp
    omega
  rw [sstqpObj_eye]
  rcases hzero with h0 | h1
  · have : x 1 = 1 := by linarith
    rw [h0, this]; ring
  · have : x 0 = 1 := by linarith
    rw [h1, this]; ring

private lemma basis0_mem_sstqpFeasible₁ : (![1, 0] : Fin 2 → ℝ) ∈ sstqpFeasible₁ 2 1 := by
  classical
  rw [mem_sstqpFeasible₁_iff]
  refine ⟨by simp [Fin.sum_univ_two], ?_, fun i ↦ by fin_cases i <;> norm_num⟩
  change (Finset.univ.filter fun i : Fin 2 ↦ (![1, 0] : Fin 2 → ℝ) i ≠ 0).card ≤ 1
  have hsub : (Finset.univ.filter fun i : Fin 2 ↦ (![1, 0] : Fin 2 → ℝ) i ≠ 0) ⊆ {0} := by
    intro i hi; fin_cases i <;> simp_all
  exact (Finset.card_le_card hsub).trans (by simp)

/-- On `Q = I₂` with `m = 2, ρ = 1`, `sstqpOptVal₁` equals `1` in `EReal` and `sstqpRealOptVal₁`
equals `1` in `ℝ`. -/
theorem erratumSStQP_eye_optVal₁ :
    sstqpOptVal₁ erratumSStQPEye 1 = (1 : ℝ) ∧ sstqpRealOptVal₁ erratumSStQPEye 1 = 1 := by
  have h1 := sstqpFeasible₁_two_one_obj_eye basis0_mem_sstqpFeasible₁
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact sInf_le ⟨![1, 0], basis0_mem_sstqpFeasible₁, by dsimp only; rw [h1]⟩
  · refine le_sInf ?_; rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [sstqpFeasible₁_two_one_obj_eye hx]
  · exact csInf_le ⟨1, by rintro _ ⟨x, hx, rfl⟩; rw [sstqpFeasible₁_two_one_obj_eye hx]⟩
      ⟨![1, 0], basis0_mem_sstqpFeasible₁, h1⟩
  · exact le_csInf ⟨1, ![1, 0], basis0_mem_sstqpFeasible₁, h1⟩
      (by rintro _ ⟨x, hx, rfl⟩; rw [sstqpFeasible₁_two_one_obj_eye hx])

/-- On `Q = I₂` with `m = 2, ρ = 1`, `sstqpLiteralOptVal₃` equals `0` in `EReal` and
`sstqpLiteralRealOptVal₃` equals `0` in `ℝ`. -/
theorem erratumSStQP_eye_literalOptVal₃ :
    sstqpLiteralOptVal₃ erratumSStQPEye 1 = (0 : ℝ) ∧
    sstqpLiteralRealOptVal₃ erratumSStQPEye 1 = 0 := by
  have hmem : ((![0, 0] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)) ∈ sstqpLiteralFeasible₃ 2 1 := by
    rw [mem_sstqpLiteralFeasible₃_iff]
    refine ⟨by simp [dotProduct, Fin.sum_univ_two], by norm_num [Fin.sum_univ_two],
      fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
      fun i ↦ by fin_cases i <;> simp⟩
  have hval0 : sstqpObj erratumSStQPEye ![0, 0] = 0 := by simp
  have hnn : ∀ xv : (Fin 2 → ℝ) × (Fin 2 → ℝ), 0 ≤ sstqpObj erratumSStQPEye xv.1 :=
    fun xv ↦ by rw [sstqpObj_eye]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  refine ⟨le_antisymm (sInf_le ⟨(![0, 0], ![1, 0]), hmem, by dsimp only; rw [hval0]⟩)
    (le_sInf <| by rintro _ ⟨xv, _, rfl⟩; exact EReal.coe_le_coe_iff.mpr (hnn xv)),
    le_antisymm (csInf_le ⟨0, by rintro _ ⟨xv, _, rfl⟩; exact hnn xv⟩
      ⟨(![0, 0], ![1, 0]), hmem, hval0⟩)
    (le_csInf ⟨0, (![0, 0], ![1, 0]), hmem, hval0⟩ <| by rintro _ ⟨xv, _, rfl⟩; exact hnn xv)⟩

/-- Strict gap on `Q = I₂, m = 2, ρ = 1`: omitting the simplex constraints strictly decreases the
minimum from `1` to `0` in both `EReal` and `ℝ`. -/
theorem erratumSStQP_eye_strict_gap :
    sstqpLiteralOptVal₃ erratumSStQPEye 1 < sstqpOptVal₁ erratumSStQPEye 1 ∧
    sstqpLiteralRealOptVal₃ erratumSStQPEye 1 < sstqpRealOptVal₁ erratumSStQPEye 1 := by
  rw [erratumSStQP_eye_literalOptVal₃.1, erratumSStQP_eye_optVal₁.1,
    erratumSStQP_eye_literalOptVal₃.2, erratumSStQP_eye_optVal₁.2]
  exact ⟨by norm_num, zero_lt_one⟩

/-- On `Q = -I₂` with `m = 2, ρ = 1`, `sstqpOptVal₁` equals `-1` whereas `sstqpLiteralOptVal₃`
is unbounded below (`⊥`). -/
theorem erratumSStQP_negEye_unbounded :
    sstqpOptVal₁ (-erratumSStQPEye) 1 = (-1 : ℝ) ∧
    sstqpLiteralOptVal₃ (-erratumSStQPEye) 1 = ⊥ := by
  have hnegObj : ∀ x : Fin 2 → ℝ, sstqpObj (-erratumSStQPEye) x = -sstqpObj erratumSStQPEye x := by
    intro x; simp [sstqpObj_apply, Matrix.neg_mulVec, dotProduct_neg]
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · exact sInf_le ⟨![1, 0], basis0_mem_sstqpFeasible₁, by
      dsimp only; rw [hnegObj, sstqpFeasible₁_two_one_obj_eye basis0_mem_sstqpFeasible₁]⟩
  · refine le_sInf ?_; rintro _ ⟨x, hx, rfl⟩
    dsimp only; rw [hnegObj, sstqpFeasible₁_two_one_obj_eye hx]
  · rw [eq_bot_iff]
    refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    induction y using EReal.rec with
    | bot => exact absurd hy (lt_irrefl ⊥)
    | top => exact le_top
    | coe r =>
      let t : ℝ := max 0 (|r| + 1)
      have ht0 : 0 ≤ t := le_max_left 0 _
      have htr : |r| + 1 ≤ t := le_max_right 0 _
      have hmem : ((![0, -t] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)) ∈
          sstqpLiteralFeasible₃ 2 1 := by
        rw [mem_sstqpLiteralFeasible₃_iff]
        refine ⟨by simp [dotProduct, Fin.sum_univ_two], by norm_num [Fin.sum_univ_two],
          fun i ↦ ?_, fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> simp⟩
        fin_cases i
        · norm_num
        · simp; linarith
      have hobj : sstqpObj (-erratumSStQPEye) ![0, -t] = -(t * t) := by
        rw [hnegObj, sstqpObj_eye]; simp
      have hle : sstqpLiteralOptVal₃ (-erratumSStQPEye) 1 ≤ ((-(t * t) : ℝ) : EReal) :=
        sInf_le ⟨(![0, -t], ![1, 0]), hmem, by dsimp only; rw [hobj]⟩
      have h1 : 1 ≤ t := by linarith [abs_nonneg r]
      have h2 : t ≤ t * t := by nlinarith
      exact hle.trans (EReal.coe_le_coe_iff.mpr (by linarith [neg_le_abs r]))

end ErratumSStQP

/-! ### Discrepancy 3: Unhomogenized `Ax = b` vs homogenized `Ax = z b` in cone $\mathcal{K}$ -/

section ErratumConeK

/-- Equality constraint matrix $A = [1, 1]$ for the cone-homogenization counterexample. -/
def erratumConeA : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Equality right-hand side vector $b = [1]$ for the cone-homogenization counterexample. -/
def erratumConeB : Fin 1 → ℝ :=
  fun _ ↦ 1

/-- `(erratumConeA, erratumConeB)` satisfies the standing full-row-rank and nonnegativity
assumptions. -/
theorem erratumCone_hasStandardAssumptions :
    erratumConeA.rank = 1 ∧ ∀ i, 0 ≤ erratumConeB i :=
  ⟨rank_ones_row_eq_one (by omega), fun _ ↦ zero_le_one⟩

/-- Nonzero PSD witness $Y = 2 [1, 1, 0]^\top [1, 1, 0]$ in
`subspacePsdCone (rltConeMatrix erratumConeA erratumConeB)` with `blockZ Y = 2`. -/
noncomputable def erratumConeY : Matrix.SymmFrobenius (Unit ⊕ Fin 2) :=
  (2 : ℝ) • Matrix.SymmFrobenius.outerSelf
    (WithLp.toLp 2 (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) ![1, 0]))

/-- The zero matrix lies in `subspacePsdCone (rltConeMatrix erratumConeA erratumConeB)` and
satisfies `A x = z b` while violating `A x = b`. -/
theorem erratumCone_zero_counterexample :
    (0 : Matrix.SymmFrobenius (Unit ⊕ Fin 2)) ∈
      subspacePsdCone (rltConeMatrix erratumConeA erratumConeB) ∧
    erratumConeA *ᵥ blockVec (0 : Matrix.SymmFrobenius (Unit ⊕ Fin 2)) =
      blockZ (0 : Matrix.SymmFrobenius (Unit ⊕ Fin 2)) • erratumConeB ∧
    erratumConeA *ᵥ blockVec (0 : Matrix.SymmFrobenius (Unit ⊕ Fin 2)) ≠ erratumConeB := by
  refine ⟨(subspacePsdCone _).zero_mem, ?_, ?_⟩
  · ext i; simp [blockVec_zero, blockZ_zero]
  · intro h
    have h0 := congrFun h 0
    simp [blockVec_zero, erratumConeB] at h0

/-- The nonzero PSD matrix `erratumConeY` lies in
`subspacePsdCone (rltConeMatrix erratumConeA erratumConeB)` and satisfies `A x = z b`, while
violating the unhomogenized relation `A x = b`. -/
theorem erratumCone_nonzero_counterexample :
    erratumConeY ∈ subspacePsdCone (rltConeMatrix erratumConeA erratumConeB) ∧
    erratumConeY ≠ 0 ∧
    erratumConeA *ᵥ blockVec erratumConeY = blockZ erratumConeY • erratumConeB ∧
    erratumConeA *ᵥ blockVec erratumConeY ≠ erratumConeB := by
  have hpsd : erratumConeY ∈ ProperCone.psdCone (Unit ⊕ Fin 2) :=
    (ProperCone.psdCone _).smul_mem (ProperCone.outerSelf_mem_psdCone _) (by norm_num : (0 : ℝ) ≤ 2)
  have hz : blockZ erratumConeY = 2 := by
    simp [blockZ_def, erratumConeY, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
  have hvec : blockVec erratumConeY = ![2, 0] := by
    ext i; fin_cases i <;>
      simp [erratumConeY, Matrix.SymmFrobenius.toMatrix_outerSelf_apply]
  have hAx : erratumConeA *ᵥ blockVec erratumConeY = blockZ erratumConeY • erratumConeB := by
    ext i; fin_cases i
    rw [hz, hvec]
    simp [erratumConeA, erratumConeB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hAX : erratumConeA * (blockMat erratumConeY).toMatrix =
      Matrix.vecMulVec erratumConeB (blockVec erratumConeY) := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [erratumConeA, erratumConeB, erratumConeY, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Fin.sum_univ_two]
  have hmem : erratumConeY ∈ subspacePsdCone (rltConeMatrix erratumConeA erratumConeB) :=
    (mem_subspacePsdCone_rltConeMatrix_iff erratumConeA erratumConeB erratumConeY).mpr
      ⟨hpsd, hAx, hAX⟩
  refine ⟨hmem, fun h0 ↦ by rw [h0, blockZ_zero] at hz; norm_num at hz, hAx, fun hEq ↦ ?_⟩
  have h0 := congrFun (hAx.symm.trans hEq) 0
  rw [hz] at h0
  simp [erratumConeB] at h0

end ErratumConeK

/-! ### Discrepancy 4: Sign inside projection of the relative dual residual $\mathrm{R}_d$ -/

section ErratumDualRes

/-- Concrete `GeneralSDP (Unit ⊕ Fin 1) 1 0 0` minimizing `Y_{1,1}` subject to `Y_{0,0} = 1`
and `Y ≽ 0`. -/
noncomputable def erratumDualSDP : GeneralSDP (Unit ⊕ Fin 1) 1 0 0 where
  C := Matrix.SymmFrobenius.symmSingle (.inr 0) (.inr 0)
  A :=
    let L : Matrix.SymmFrobenius (Unit ⊕ Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toFun := fun Y ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ Y.toMatrix (.inl ()) (.inl ()))
        map_add' := fun _ _ ↦ by ext i; simp
        map_smul' := fun _ _ ↦ by ext i; simp }
    ⟨L, LinearMap.continuous_of_finiteDimensional L⟩
  d := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  B := 0
  g := 0
  C_ineq := 0
  h := 0

/-- Primal optimal solution $Y = E_{00} \in \mathbb{S}_+^2$ for `erratumDualSDP`. -/
noncomputable def erratumDualY : Matrix.SymmFrobenius (Unit ⊕ Fin 1) :=
  Matrix.SymmFrobenius.symmSingle (.inl ()) (.inl ())

/-- Dual optimal slack $S = E_{11} \in \mathbb{S}_+^2$ for `erratumDualSDP`. -/
noncomputable def erratumDualS : Matrix.SymmFrobenius (Unit ⊕ Fin 1) :=
  Matrix.SymmFrobenius.symmSingle (.inr 0) (.inr 0)

private lemma norm_erratumDualS : ‖erratumDualS‖ = 1 := by
  have hsq : ‖erratumDualS‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, erratumDualS,
      Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left]
  nlinarith [norm_nonneg erratumDualS]

/-- At the exact KKT point `(erratumDualY, 0, 0, 0, erratumDualS)` of `erratumDualSDP`,
`relDualRes` and `relMaxRes` both vanish, whereas the printed formula `relDualResLiteral`
evaluates to `1 / 2 > 0`. -/
theorem erratumDual_kkt_counterexample :
    IsKKTPoint erratumDualSDP erratumDualY 0 0 0 erratumDualS ∧
    erratumDualS ∈ ProperCone.psdCone (Unit ⊕ Fin 1) ∧
    erratumDualS ≠ 0 ∧
    relDualRes erratumDualS = 0 ∧
    relMaxRes erratumDualSDP erratumDualY erratumDualS = 0 ∧
    relDualResLiteral erratumDualS = 1 / 2 ∧
    0 < relDualResLiteral erratumDualS := by
  have hYpsd : erratumDualY ∈ ProperCone.psdCone (Unit ⊕ Fin 1) :=
    ProperCone.symmSingle_self_mem_psdCone (Sum.inl ())
  have hSpsd : erratumDualS ∈ ProperCone.psdCone (Unit ⊕ Fin 1) :=
    ProperCone.symmSingle_self_mem_psdCone (Sum.inr (0 : Fin 1))
  have hSne : erratumDualS ≠ 0 :=
    Matrix.SymmFrobenius.symmSingle_ne_zero (Sum.inr (0 : Fin 1)) (Sum.inr (0 : Fin 1))
  have hAY : erratumDualSDP.A erratumDualY = erratumDualSDP.d := by
    ext i
    simp [erratumDualSDP, erratumDualY, Matrix.SymmFrobenius.toMatrix_symmSingle_apply_left]
  have hYS : inner ℝ erratumDualY erratumDualS = 0 := by
    rw [erratumDualY, Matrix.SymmFrobenius.inner_symmSingle_self_left, erratumDualS]
    exact Matrix.SymmFrobenius.toMatrix_symmSingle_apply_of_ne (Or.inl (by simp)) (Or.inl (by simp))
  have hKKT : IsKKTPoint erratumDualSDP erratumDualY 0 0 0 erratumDualS := by
    rw [isKKTPoint_iff]
    refine ⟨hAY, rfl, ?_, hYpsd, inner_zero_right _, hYS, ?_, hSpsd,
      (ProperCone.nonnegOrthant (Fin 0)).zero_mem⟩
    · simp only [erratumDualSDP, zero_apply, sub_self]
      exact (ProperCone.nonnegOrthant (Fin 0)).zero_mem
    · simp [erratumDualSDP, erratumDualS]
  have hRd : relDualRes erratumDualS = 0 := (relDualRes_eq_zero_iff erratumDualS).mpr hSpsd
  have hRp : relPrimalRes erratumDualSDP erratumDualY = 0 := by
    rw [relPrimalRes_eq_zero_iff, mem_generalEqF_iff, mem_generalEqE_iff, mem_generalIneqI_iff]
    exact ⟨hAY, rfl, hKKT.2.2.1⟩
  have hRc : relCompRes erratumDualY erratumDualS = 0 :=
    (relCompRes_eq_zero_iff erratumDualY erratumDualS).mpr hYS
  have hRmax : relMaxRes erratumDualSDP erratumDualY erratumDualS = 0 := by
    rw [relMaxRes_apply, hRp, hRd, hRc, max_self, max_self]
  have hlit : relDualResLiteral erratumDualS = 1 / 2 := by
    rw [relDualResLiteral_apply, ProperCone.proj_of_mem hSpsd, norm_erratumDualS]
    norm_num
  exact ⟨hKKT, hSpsd, hSne, hRd, hRmax, hlit, by rw [hlit]; norm_num⟩

/-- Conversely, the dual-infeasible matrix `-erratumDualS ∉ ProperCone.psdCone (Unit ⊕ Fin 1)`
has `relDualResLiteral (-erratumDualS) = 0` while `relDualRes (-erratumDualS) = 1 / 2 > 0`. -/
theorem erratumDual_infeasible_counterexample :
    -erratumDualS ∉ ProperCone.psdCone (Unit ⊕ Fin 1) ∧
    relDualResLiteral (-erratumDualS) = 0 ∧
    relDualRes (-erratumDualS) = 1 / 2 ∧
    0 < relDualRes (-erratumDualS) := by
  have hSpsd : erratumDualS ∈ ProperCone.psdCone (Unit ⊕ Fin 1) :=
    ProperCone.symmSingle_self_mem_psdCone (Sum.inr (0 : Fin 1))
  have hSne : erratumDualS ≠ 0 :=
    Matrix.SymmFrobenius.symmSingle_ne_zero (Sum.inr (0 : Fin 1)) (Sum.inr (0 : Fin 1))
  have hnotpsd : -erratumDualS ∉ ProperCone.psdCone (Unit ⊕ Fin 1) := fun hneg ↦
    hSne (ProperCone.isSalient_iff.mp (ProperCone.isSalient_psdCone (Unit ⊕ Fin 1)) hSpsd hneg)
  have hlit : relDualResLiteral (-erratumDualS) = 0 := by
    rw [relDualResLiteral_eq_zero_iff, neg_neg]; exact hSpsd
  have hRd : relDualRes (-erratumDualS) = 1 / 2 := by
    rw [relDualRes_apply, neg_neg, ProperCone.proj_of_mem hSpsd, norm_neg, norm_erratumDualS]
    norm_num
  exact ⟨hnotpsd, hlit, hRd, by rw [hRd]; norm_num⟩

end ErratumDualRes

end

end Papers.arxiv_2507_13776
