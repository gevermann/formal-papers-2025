module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianchao Xiu, Anning Yang, Chenyi Huang,
   Xinrong Li, Wanquan Liu, "Enhancing Unsupervised Feature Selection via Double Sparsity
   Constrained Optimization", arXiv:2501.00726 (v1), https://arxiv.org/abs/2501.00726v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Papers.arxiv_2501_00726.Defs
public import Papers.arxiv_2501_00726.ExactPenalty
public import Papers.arxiv_2501_00726.Subproblems

/-!
# Explicit Counterexamples for Source Discrepancies

Formalization of explicit genuine-carrier counterexamples demonstrating the mathematical
discrepancies in `arXiv:2501.00726v1` (`PR.tex`):
1. `erratum1_missing_penalty_scaling_counterexample`: missing $\mu_1, \mu_2$ factors on the
   $Y$- and $Z$-proximal terms in `\eqref{fxyz-x}` and `\eqref{fxyz-xyz}` (`PR.tex:1432-1433,
   1439`).
2. `erratum2_missing_cross_terms_inclusion_counterexample`: missing
   $2\mu_1(Y^{k+1}-Y^k) + 2\mu_2(Z^{k+1}-Z^k)$ coupling terms in the Step 1 $X$-block normal-cone
   inclusion (`PR.tex:1515, 1539`).
3. `erratum3_not_strictly_decreasing_counterexample`: the "strictly nonincreasing" wording in
   Theorem 1(a) and Remark 2 (`PR.tex:485, 495, 1443`) fails to be strictly decreasing at a
   stationary sequence.
4. `erratum4_not_globally_coercive_counterexample`: the global coercivity claim for $f(X,Y,Z)$
   without the Stiefel constraint $X \in \mathcal{M}$ in Theorem 1(b) (`PR.tex:1453`) fails along
   diagonal rays even on centered nonzero data (`PR.tex:182`).
5. `erratum5_exactPenalty_stationary_not_stiefel_counterexample`: the claim in `PR.tex:1555-1562`
   that every stationary point of `\eqref{penc-x}` solves `\eqref{sub-x}` without assuming
   $X^* \in \mathcal{M}$ or a proximity qualification fails universally in $\beta \in \mathbb{R}$
   at interior stationary points such as $X^* = 0 \notin \mathcal{M}$.

Note: the tie-breaking discrepancy in `\eqref{yk}` (`PR.tex:391-398`) is formalized in
`Papers.arxiv_2501_00726.not_mem_entrySparseSet_of_ge_threshold_tie` in
`Papers/arxiv_2501_00726/Subproblems.lean`. All proofs hold under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_00726

open Filter Topology
open scoped Matrix Matrix.Norms.Frobenius

/-! ### 1. Erratum 1: Missing `μ₁, μ₂` Scaling in `\eqref{fxyz-x}` and `\eqref{fxyz-xyz}` -/

section Erratum1

private noncomputable def err1Coeff : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 + err1Coeff k) / 2

private lemma err1Coeff_nonneg (k : ℕ) : 0 ≤ err1Coeff k := by
  induction k with
  | zero => norm_num [err1Coeff]
  | succ k ih =>
    change 0 ≤ (1 + err1Coeff k) / 2
    linarith

private def err1E0 : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]

private lemma err1E0_mem_stiefel : err1E0 ∈ stiefelSet 2 1 := by
  rw [mem_stiefelSet_iff]
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.transpose_apply]
  simp [err1E0]

private lemma err1E0_mem_rowSparse : err1E0 ∈ rowSparseSet 2 1 2 := by
  rw [mem_rowSparseSet_iff]
  exact l20Norm_le err1E0

private lemma err1Coeff_smul_mem_entrySparse (c : ℝ) :
    c • err1E0 ∈ entrySparseSet 2 1 1 := by
  classical
  rw [mem_entrySparseSet_iff, l0Norm_def]
  have hsub :
      (Finset.univ.filter fun p : Fin 2 × Fin 1 ↦ (c • err1E0) p.1 p.2 ≠ 0) ⊆ {(0, 0)} := by
    intro p hp
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Matrix.smul_apply,
        smul_eq_mul] at hp
      have h0 : err1E0 1 0 = 0 := by simp [err1E0]
      simp [h0] at hp
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma stiefel21_entry_sq_sum {W : Matrix (Fin 2) (Fin 1) ℝ}
    (hW : W ∈ stiefelSet 2 1) : W 0 0 ^ 2 + W 1 0 ^ 2 = 1 := by
  rw [mem_stiefelSet_iff] at hW
  have h := congrFun (congrFun hW 0) 0
  simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using h

private lemma stiefel21_entry_le_one {W : Matrix (Fin 2) (Fin 1) ℝ}
    (hW : W ∈ stiefelSet 2 1) : W 0 0 ≤ 1 := by
  have hsq := stiefel21_entry_sq_sum hW
  nlinarith [sq_nonneg (W 1 0), sq_nonneg (W 0 0 - 1)]

/-- Explicit counterexample to the unscaled descent inequalities `\eqref{fxyz-x}` (line 2) and
`\eqref{fxyz-xyz}` (`PR.tex:1432-1433, 1439`). With `μ₁ = 1/4` and `τ₂ = 1`, the Algorithm 1
sequence satisfies `f(X¹, Y¹, Z⁰) + τ₂ ‖Y¹ - Y⁰‖² = 5/16 > 1/4 = f(X¹, Y⁰, Z⁰)` and
`f(X¹, Y¹, Z¹) + τ₁ ‖ΔX‖² + τ₂ ‖ΔY‖² + τ₃ ‖ΔZ‖² = 5/16 > 1/4 = f(X⁰, Y⁰, Z⁰)`. -/
theorem erratum1_missing_penalty_scaling_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (X Y Z : ℕ → Matrix (Fin 2) (Fin 1) ℝ),
      IsDscofsAmaSeq A 1 2 (1 / 4) 1 1 1 1 X Y Z ∧
        dscofsPenaltyObj A (1 / 4) 1 (X 1) (Y 0) (Z 0) <
          dscofsPenaltyObj A (1 / 4) 1 (X 1) (Y 1) (Z 0) + 1 * ‖Y 1 - Y 0‖ ^ 2 ∧
        dscofsPenaltyObj A (1 / 4) 1 (X 0) (Y 0) (Z 0) <
          dscofsPenaltyObj A (1 / 4) 1 (X 1) (Y 1) (Z 1) +
            1 * ‖X 1 - X 0‖ ^ 2 + 1 * ‖Y 1 - Y 0‖ ^ 2 + 1 * ‖Z 1 - Z 0‖ ^ 2 := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := 0
  let X : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ err1E0
  let Y : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun k ↦ err1Coeff k • err1E0
  let Z : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun _ ↦ err1E0
  have hseq : IsDscofsAmaSeq A 1 2 (1 / 4) 1 1 1 1 X Y Z := by
    rw [isDscofsAmaSeq_iff]
    refine ⟨⟨err1E0_mem_stiefel, err1Coeff_smul_mem_entrySparse 0, err1E0_mem_rowSparse⟩,
      fun k ↦ ?_⟩
    refine ⟨⟨err1E0_mem_stiefel, fun W hW ↦ ?_⟩,
      ⟨err1Coeff_smul_mem_entrySparse _, fun W _ ↦ ?_⟩,
      ⟨err1E0_mem_rowSparse, fun W _ ↦ ?_⟩⟩
    · change subproblemXObj A (1 / 4) 1 1 (X k) (Y k) (Z k) err1E0 ≤
        subproblemXObj A (1 / 4) 1 1 (X k) (Y k) (Z k) W
      have hsq := stiefel21_entry_sq_sum hW
      have hle1 := stiefel21_entry_le_one hW
      have hck := err1Coeff_nonneg k
      have hobjW :
          subproblemXObj A (1 / 4) 1 1 (X k) (Y k) (Z k) W =
            (1 / 4 : ℝ) * (1 - err1Coeff k) ^ 2 + (err1Coeff k / 2 + 4) * (1 - W 0 0) := by
        rw [subproblemXObj_def, dscofsPenaltyObj_def, pcaObj_def]
        have hpca0 : (Wᵀ * (A * Aᵀ) * W).trace = 0 := by simp [A]
        rw [hpca0]
        simp_rw [frobenius_norm_sq_eq_sum_sq]
        simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul, X, Y, Z]
        have he00 : err1E0 0 0 = 1 := by simp [err1E0]
        have he10 : err1E0 1 0 = 0 := by simp [err1E0]
        rw [he00, he10]
        nlinarith [hsq]
      have hobj0 :
          subproblemXObj A (1 / 4) 1 1 (X k) (Y k) (Z k) err1E0 =
            (1 / 4 : ℝ) * (1 - err1Coeff k) ^ 2 := by
        rw [subproblemXObj_def, dscofsPenaltyObj_def, pcaObj_def]
        have hpca0 : (err1E0ᵀ * (A * Aᵀ) * err1E0).trace = 0 := by simp [A]
        rw [hpca0]
        simp_rw [frobenius_norm_sq_eq_sum_sq]
        simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul, X, Y, Z]
        have he00 : err1E0 0 0 = 1 := by simp [err1E0]
        have he10 : err1E0 1 0 = 0 := by simp [err1E0]
        rw [he00, he10]
        ring
      rw [hobjW, hobj0]
      have hprod : 0 ≤ (err1Coeff k / 2 + 4) * (1 - W 0 0) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    · change subproblemYObj 1 (X (k + 1)) (Y k) (Y (k + 1)) ≤
        subproblemYObj 1 (X (k + 1)) (Y k) W
      rw [subproblemYObj_def, subproblemYObj_def]
      simp_rw [frobenius_norm_sq_eq_sum_sq]
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, X, Y]
      have he00 : err1E0 0 0 = 1 := by simp [err1E0]
      have he10 : err1E0 1 0 = 0 := by simp [err1E0]
      rw [he00, he10]
      have hc1 : err1Coeff (k + 1) = (1 + err1Coeff k) / 2 := rfl
      rw [hc1]
      nlinarith [sq_nonneg (W 0 0 - (1 + err1Coeff k) / 2), sq_nonneg (W 1 0)]
    · change subproblemZObj 1 (X (k + 1)) (Z k) (Z (k + 1)) ≤
        subproblemZObj 1 (X (k + 1)) (Z k) W
      rw [subproblemZObj_def, subproblemZObj_def]
      simp only [Z, X, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, add_zero]
      positivity
  have hY0 : Y 0 = 0 := by
    ext i j
    simp [Y, err1Coeff]
  have hY1 : Y 1 = (1 / 2 : ℝ) • err1E0 := by
    ext i j
    simp [Y, err1Coeff]
  have hf0 : dscofsPenaltyObj A (1 / 4) 1 (X 0) (Y 0) (Z 0) = 1 / 4 := by
    rw [dscofsPenaltyObj_def, pcaObj_def]
    have hpca0 : ((X 0)ᵀ * (A * Aᵀ) * X 0).trace = 0 := by simp [A]
    rw [hpca0, hY0]
    simp_rw [frobenius_norm_sq_eq_sum_sq]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply, Matrix.zero_apply, X, Z]
    have he00 : err1E0 0 0 = 1 := by simp [err1E0]
    have he10 : err1E0 1 0 = 0 := by simp [err1E0]
    rw [he00, he10]
    norm_num
  have hf10 : dscofsPenaltyObj A (1 / 4) 1 (X 1) (Y 0) (Z 0) = 1 / 4 := by
    simpa [X, Z] using hf0
  have hf1 : dscofsPenaltyObj A (1 / 4) 1 (X 1) (Y 1) (Z 1) = 1 / 16 := by
    rw [dscofsPenaltyObj_def, pcaObj_def]
    have hpca0 : ((X 1)ᵀ * (A * Aᵀ) * X 1).trace = 0 := by simp [A]
    rw [hpca0, hY1]
    simp_rw [frobenius_norm_sq_eq_sum_sq]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, X, Z]
    have he00 : err1E0 0 0 = 1 := by simp [err1E0]
    have he10 : err1E0 1 0 = 0 := by simp [err1E0]
    rw [he00, he10]
    norm_num
  have hf110 : dscofsPenaltyObj A (1 / 4) 1 (X 1) (Y 1) (Z 0) = 1 / 16 := by
    simpa [Z] using hf1
  have hnormY : ‖Y 1 - Y 0‖ ^ 2 = 1 / 4 := by
    rw [hY1, hY0, sub_zero, frobenius_norm_sq_eq_sum_sq]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.smul_apply, smul_eq_mul]
    have he00 : err1E0 0 0 = 1 := by simp [err1E0]
    have he10 : err1E0 1 0 = 0 := by simp [err1E0]
    rw [he00, he10]
    norm_num
  have hnormX : ‖X 1 - X 0‖ ^ 2 = 0 := by simp [X]
  refine ⟨A, X, Y, Z, hseq, ?_, ?_⟩
  · rw [hf10, hf110, hnormY]
    norm_num
  · rw [hf0, hf1, hnormX, hnormY]
    norm_num

end Erratum1

/-! ### 2. Erratum 2: Missing Cross Terms in Step 1 `X`-Block Inclusion -/

section Erratum2

private def err2Tan (u : Matrix (Fin 2) (Fin 1) ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  ![![-(u 1 0)], ![u 0 0]]

private lemma err2Tan_sub (u v : Matrix (Fin 2) (Fin 1) ℝ) :
    err2Tan (u - v) = err2Tan u - err2Tan v := by
  ext i j
  fin_cases i <;> fin_cases j
  · change -(u 1 0 - v 1 0) = -u 1 0 - -v 1 0
    ring
  · change u 0 0 - v 0 0 = u 0 0 - v 0 0
    rfl

private lemma err2Tan_norm (u : Matrix (Fin 2) (Fin 1) ℝ) : ‖err2Tan u‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  simp only [Fin.sum_univ_two, Fin.sum_univ_one]
  have h0 : err2Tan u 0 0 = -u 1 0 := rfl
  have h1 : err2Tan u 1 0 = u 0 0 := rfl
  rw [h0, h1]
  ring

private lemma norm_eq_one_of_mem_stiefel21 {u : Matrix (Fin 2) (Fin 1) ℝ}
    (hu : u ∈ stiefelSet 2 1) : ‖u‖ = 1 := by
  have hsq : ‖u‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_sum_sq]
    simpa [Fin.sum_univ_two] using stiefel21_entry_sq_sum hu
  nlinarith [norm_nonneg u]

private lemma frechetNormalCone_stiefel21_apply_tan_eq_zero {u : Matrix (Fin 2) (Fin 1) ℝ}
    (hu : u ∈ stiefelSet 2 1) {η : FrobeniusDualSpace (Matrix (Fin 2) (Fin 1) ℝ)}
    (hη : η ∈ VariationalAnalysis.frechetNormalCone (stiefelSet 2 1) u) :
    η (err2Tan u) = 0 := by
  rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at hη
  have hη_bound := hη.2
  have hu_sq : u 0 0 ^ 2 + u 1 0 ^ 2 = 1 := stiefel21_entry_sq_sum hu
  have hu_norm : ‖u‖ = 1 := norm_eq_one_of_mem_stiefel21 hu
  have htu_norm : ‖err2Tan u‖ = 1 := by rw [err2Tan_norm, hu_norm]
  have hy_mem : ∀ t : ℝ,
      (1 / Real.sqrt (1 + t ^ 2)) • (u + t • err2Tan u) ∈ stiefelSet 2 1 := by
    intro t
    have hpos : 0 < 1 + t ^ 2 := by positivity
    rw [mem_stiefelSet_iff]
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
      smul_eq_mul, Fin.sum_univ_two, Matrix.one_apply, ↓reduceIte, err2Tan]
    have ht0 : (![![-u 1 0], ![u 0 0]] : Matrix (Fin 2) (Fin 1) ℝ) 0 0 = -u 1 0 := rfl
    have ht1 : (![![-u 1 0], ![u 0 0]] : Matrix (Fin 2) (Fin 1) ℝ) 1 0 = u 0 0 := rfl
    change (1 / Real.sqrt (1 + t ^ 2) * (u 0 0 + t * (![![-u 1 0], ![u 0 0]] :
        Matrix (Fin 2) (Fin 1) ℝ) 0 0)) *
      (1 / Real.sqrt (1 + t ^ 2) * (u 0 0 + t * (![![-u 1 0], ![u 0 0]] :
        Matrix (Fin 2) (Fin 1) ℝ) 0 0)) +
      (1 / Real.sqrt (1 + t ^ 2) * (u 1 0 + t * (![![-u 1 0], ![u 0 0]] :
        Matrix (Fin 2) (Fin 1) ℝ) 1 0)) *
      (1 / Real.sqrt (1 + t ^ 2) * (u 1 0 + t * (![![-u 1 0], ![u 0 0]] :
        Matrix (Fin 2) (Fin 1) ℝ) 1 0)) = 1
    rw [ht0, ht1]
    have hsqrt_sq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos.le
    have hsqrt_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hsqrt_ne]
    nlinarith [hu_sq, hsqrt_sq]
  have hone_side : ∀ (w : Matrix (Fin 2) (Fin 1) ℝ),
      (∀ t : ℝ, (1 / Real.sqrt (1 + t ^ 2)) • (u + t • w) ∈ stiefelSet 2 1) →
      ‖w‖ = 1 →
      η w ≤ 0 := by
    intro w hw_mem hw_norm
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨δ, hδ, hstep⟩ := hη_bound (ε / 8) (by positivity)
    let t : ℝ := min (1 / 2) (min (δ / 4) (ε / (4 * (|η u| + 1))))
    have ht_pos : 0 < t := by positivity
    have ht_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_delta : t ≤ δ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have ht_eps : t ≤ ε / (4 * (|η u| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    set s : ℝ := Real.sqrt (1 + t ^ 2)
    have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by nlinarith)
    have hs2 : s ≤ 2 := by
      have hle4 : 1 + t ^ 2 ≤ 2 ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt hle4).trans_eq (Real.sqrt_sq (by norm_num))
    have hs_pos : 0 < s := by linarith
    have hs_diff : 0 ≤ 1 - 1 / s ∧ 1 - 1 / s ≤ t ^ 2 := by
      have heq : 1 - 1 / s = t ^ 2 / (s * (s + 1)) := by
        have hsq : s ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
        field_simp [hs_pos.ne']
        nlinarith [hsq]
      rw [heq]
      refine ⟨div_nonneg (sq_nonneg t) (by positivity), ?_⟩
      exact div_le_self (sq_nonneg t) (by nlinarith)
    let y : Matrix (Fin 2) (Fin 1) ℝ := (1 / s) • (u + t • w)
    have hy_diff : y - u = (1 / s - 1) • u + (t / s) • w := by
      ext i j
      simp only [y, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    have hy_norm : ‖y - u‖ ≤ 2 * t := by
      rw [hy_diff]
      have h1 : ‖(1 / s - 1) • u‖ = 1 - 1 / s := by
        rw [norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
          abs_of_nonpos (by linarith [hs_diff.1])]
        ring
      have h2 : ‖(t / s) • w‖ = t / s := by
        rw [norm_smul, hw_norm, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg ht_pos.le hs_pos.le)]
      have hts : t / s ≤ t := div_le_self ht_pos.le hs1
      have ht2 : t ^ 2 ≤ t := by nlinarith
      calc
        ‖(1 / s - 1) • u + (t / s) • w‖ ≤ ‖(1 / s - 1) • u‖ + ‖(t / s) • w‖ :=
            norm_add_le _ _
        _ = (1 - 1 / s) + t / s := by rw [h1, h2]
        _ ≤ t ^ 2 + t := add_le_add hs_diff.2 hts
        _ ≤ t + t := add_le_add ht2 le_rfl
        _ = 2 * t := by ring
    have hy_lt : ‖y - u‖ < δ := hy_norm.trans_lt (by linarith)
    have hcone := hstep y (hw_mem t) hy_lt
    have heval : η (y - u) = (1 / s - 1) * η u + (t / s) * η w := by
      rw [hy_diff, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hrem_le : -(t ^ 2 * |η u|) ≤ (1 / s - 1) * η u := by
      have h1 : |1 / s - 1| = 1 - 1 / s := by
        rw [abs_of_nonpos (by linarith [hs_diff.1])]; ring
      have h2 : |(1 / s - 1) * η u| ≤ t ^ 2 * |η u| := by
        rw [abs_mul, h1]
        exact mul_le_mul_of_nonneg_right hs_diff.2 (abs_nonneg _)
      linarith [neg_abs_le ((1 / s - 1) * η u)]
    have hts_w : (t / s) * η w ≤ t ^ 2 * |η u| + (ε / 8) * (2 * t) := by
      have he1 : (t / s) * η w = η (y - u) - (1 / s - 1) * η u := by linarith
      have he2 : η (y - u) ≤ (ε / 8) * (2 * t) :=
        hcone.trans (mul_le_mul_of_nonneg_left hy_norm (by positivity))
      linarith
    have hdiv : η w / s ≤ t * |η u| + ε / 4 := by
      have hprod : t * (η w / s) ≤ t * (t * |η u| + ε / 4) := by
        calc
          t * (η w / s) = (t / s) * η w := by ring
          _ ≤ t ^ 2 * |η u| + (ε / 8) * (2 * t) := hts_w
          _ = t * (t * |η u| + ε / 4) := by ring
      exact le_of_mul_le_mul_left hprod ht_pos
    have hmul_s : η w ≤ s * (t * |η u| + ε / 4) := by
      calc
        η w = s * (η w / s) := by field_simp [hs_pos.ne']
        _ ≤ s * (t * |η u| + ε / 4) := mul_le_mul_of_nonneg_left hdiv hs_pos.le
    have ht_u_bound : t * |η u| ≤ ε / 4 := by
      have hm1 : 0 < |η u| + 1 := by positivity
      calc
        t * |η u| ≤ (ε / (4 * (|η u| + 1))) * |η u| :=
            mul_le_mul_of_nonneg_right ht_eps (abs_nonneg _)
        _ = (ε / 4) * (|η u| / (|η u| + 1)) := by
            field_simp [hm1.ne']
        _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hm1).2 (by linarith))
            (by positivity)
        _ = ε / 4 := mul_one _
    have hrhs_nn : 0 ≤ t * |η u| + ε / 4 := by positivity
    calc
      η w ≤ s * (t * |η u| + ε / 4) := hmul_s
      _ ≤ 2 * (t * |η u| + ε / 4) := mul_le_mul_of_nonneg_right hs2 hrhs_nn
      _ ≤ 2 * (ε / 4 + ε / 4) := by linarith
      _ = ε := by ring
  have hle : η (err2Tan u) ≤ 0 := hone_side (err2Tan u) hy_mem htu_norm
  have hge : η (-err2Tan u) ≤ 0 := by
    refine hone_side (-err2Tan u) (fun t ↦ ?_) (by rw [norm_neg, htu_norm])
    have heq : (1 / Real.sqrt (1 + t ^ 2)) • (u + t • (-err2Tan u)) =
        (1 / Real.sqrt (1 + (-t) ^ 2)) • (u + (-t) • err2Tan u) := by
      simp [neg_smul, smul_neg]
    rw [heq]
    exact hy_mem (-t)
  rw [map_neg] at hge
  linarith

private lemma limitingNormalCone_stiefel21_apply_tan_eq_zero {u : Matrix (Fin 2) (Fin 1) ℝ}
    {ξ : FrobeniusDualSpace (Matrix (Fin 2) (Fin 1) ℝ)}
    (hξ : ξ ∈ VariationalAnalysis.limitingNormalCone (stiefelSet 2 1) u) :
    ξ (err2Tan u) = 0 := by
  by_contra hne
  have hpos : 0 < |ξ (err2Tan u)| := abs_pos.mpr hne
  rw [VariationalAnalysis.mem_limitingNormalCone_iff] at hξ
  obtain ⟨u_seq, η_seq, hη, hu_lim, hη_lim⟩ := hξ
  let M : ℝ := ‖err2Tan u‖ + ‖ξ‖ + 1
  have hM : 0 < M := by positivity
  let δ₁ : ℝ := min 1 (|ξ (err2Tan u)| / (4 * M))
  let δ₂ : ℝ := |ξ (err2Tan u)| / (4 * M)
  have hη_ev : ∀ᶠ k in atTop, dist (η_seq k) ξ < δ₁ :=
    hη_lim.eventually (Metric.ball_mem_nhds ξ (by positivity))
  have hu_ev : ∀ᶠ k in atTop, dist (u_seq k) u < δ₂ :=
    hu_lim.eventually (Metric.ball_mem_nhds u (by positivity))
  obtain ⟨k, hk1, hk2⟩ := (hη_ev.and hu_ev).exists
  have hηk_mem : u_seq k ∈ stiefelSet 2 1 := by
    have hk := hη k
    rw [VariationalAnalysis.mem_frechetNormalCone_iff_exists_pos] at hk
    exact hk.1
  have hzero : η_seq k (err2Tan (u_seq k)) = 0 :=
    frechetNormalCone_stiefel21_apply_tan_eq_zero hηk_mem (hη k)
  rw [dist_eq_norm] at hk1 hk2
  have hnorm_diff : ‖ξ - η_seq k‖ ≤ |ξ (err2Tan u)| / (4 * M) := by
    rw [norm_sub_rev]
    exact hk1.le.trans (min_le_right _ _)
  have hnorm_ηk : ‖η_seq k‖ ≤ M := by
    have hle1 : ‖η_seq k - ξ‖ ≤ 1 := hk1.le.trans (min_le_left _ _)
    calc
      ‖η_seq k‖ = ‖(η_seq k - ξ) + ξ‖ := by congr 1; abel
      _ ≤ ‖η_seq k - ξ‖ + ‖ξ‖ := norm_add_le _ _
      _ ≤ 1 + ‖ξ‖ := add_le_add hle1 le_rfl
      _ ≤ M := by dsimp [M]; linarith [norm_nonneg (err2Tan u)]
  have heq : ξ (err2Tan u) = (ξ - η_seq k) (err2Tan u) + η_seq k (err2Tan (u - u_seq k)) := by
    rw [err2Tan_sub, map_sub, sub_apply]
    linarith [hzero]
  have hb1 : |(ξ - η_seq k) (err2Tan u)| ≤ |ξ (err2Tan u)| / 4 := by
    have hop : |(ξ - η_seq k) (err2Tan u)| ≤ ‖ξ - η_seq k‖ * ‖err2Tan u‖ :=
      (ξ - η_seq k).le_opNorm (err2Tan u)
    have htu_M : ‖err2Tan u‖ ≤ M := by dsimp [M]; linarith [norm_nonneg ξ]
    calc
      |(ξ - η_seq k) (err2Tan u)| ≤ ‖ξ - η_seq k‖ * ‖err2Tan u‖ := hop
      _ ≤ (|ξ (err2Tan u)| / (4 * M)) * M :=
          mul_le_mul hnorm_diff htu_M (norm_nonneg _) (by positivity)
      _ = |ξ (err2Tan u)| / 4 := by field_simp [hM.ne']
  have hb2 : |η_seq k (err2Tan (u - u_seq k))| ≤ |ξ (err2Tan u)| / 4 := by
    have hop : |η_seq k (err2Tan (u - u_seq k))| ≤ ‖η_seq k‖ * ‖err2Tan (u - u_seq k)‖ :=
      (η_seq k).le_opNorm _
    rw [err2Tan_norm, norm_sub_rev] at hop
    calc
      |η_seq k (err2Tan (u - u_seq k))| ≤ ‖η_seq k‖ * ‖u_seq k - u‖ := hop
      _ ≤ M * (|ξ (err2Tan u)| / (4 * M)) :=
          mul_le_mul hnorm_ηk hk2.le (norm_nonneg _) hM.le
      _ = |ξ (err2Tan u)| / 4 := by field_simp [hM.ne']
  have htri : |ξ (err2Tan u)| ≤ |(ξ - η_seq k) (err2Tan u)| + |η_seq k (err2Tan (u - u_seq k))| :=
    heq ▸ abs_add_le _ _
  linarith

private def err2X0 : Matrix (Fin 2) (Fin 1) ℝ := ![![1], ![0]]

private def err2Y0 : Matrix (Fin 2) (Fin 1) ℝ := ![![0], ![1]]

private noncomputable def err2X1 : Matrix (Fin 2) (Fin 1) ℝ :=
  ![![1 / Real.sqrt 5], ![2 / Real.sqrt 5]]

private noncomputable def err2Y1 : Matrix (Fin 2) (Fin 1) ℝ :=
  (1 / 2 : ℝ) • (err2X1 + err2Y0)

private lemma err2X0_mem_stiefel : err2X0 ∈ stiefelSet 2 1 := err1E0_mem_stiefel

private lemma err2X1_mem_stiefel : err2X1 ∈ stiefelSet 2 1 := by
  rw [mem_stiefelSet_iff]
  ext i j
  rw [Fin.eq_zero i, Fin.eq_zero j]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte,
    Fin.sum_univ_two]
  have h0 : err2X1 0 0 = 1 / Real.sqrt 5 := rfl
  have h1 : err2X1 1 0 = 2 / Real.sqrt 5 := rfl
  rw [h0, h1]
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]
  linarith [hsq]

private lemma mem_entrySparseSet_2_1_2 (W : Matrix (Fin 2) (Fin 1) ℝ) :
    W ∈ entrySparseSet 2 1 2 := by
  rw [mem_entrySparseSet_iff]
  exact (l0Norm_le_mul W).trans_eq (by norm_num)

private lemma mem_rowSparseSet_2_1_2 (W : Matrix (Fin 2) (Fin 1) ℝ) :
    W ∈ rowSparseSet 2 1 2 := by
  rw [mem_rowSparseSet_iff]
  exact l20Norm_le W

private lemma err2X1_isMinOn_step0 :
    IsMinOn (subproblemXObj (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 1 1 err2X0 err2Y0 err2Y0)
      (stiefelSet 2 1) err2X1 := by
  intro W hW
  change subproblemXObj 0 1 1 1 err2X0 err2Y0 err2Y0 err2X1 ≤
    subproblemXObj 0 1 1 1 err2X0 err2Y0 err2Y0 W
  have hW_sq : W 0 0 ^ 2 + W 1 0 ^ 2 = 1 := stiefel21_entry_sq_sum hW
  have hcs : W 0 0 + 2 * W 1 0 ≤ Real.sqrt 5 := by
    by_contra hlt
    push Not at hlt
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq_pos : Real.sqrt 5 ^ 2 < (W 0 0 + 2 * W 1 0) ^ 2 := by
      nlinarith [Real.sqrt_nonneg 5]
    nlinarith [sq_nonneg (2 * W 0 0 - W 1 0), hW_sq, hsq5]
  have hX00 : err2X0 0 0 = 1 := rfl
  have hX01 : err2X0 1 0 = 0 := rfl
  have hY00 : err2Y0 0 0 = 0 := rfl
  have hY01 : err2Y0 1 0 = 1 := rfl
  have hX10 : err2X1 0 0 = 1 / Real.sqrt 5 := rfl
  have hX11 : err2X1 1 0 = 2 / Real.sqrt 5 := rfl
  have hobjW :
      subproblemXObj (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 1 1 err2X0 err2Y0 err2Y0 W =
        6 - 2 * (W 0 0 + 2 * W 1 0) := by
    rw [subproblemXObj_def, dscofsPenaltyObj_def, pcaObj_def]
    have hpca0 : (Wᵀ * ((0 : Matrix (Fin 2) (Fin 1) ℝ) * 0ᵀ) * W).trace = 0 := by simp
    rw [hpca0]
    simp_rw [frobenius_norm_sq_eq_sum_sq]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply]
    rw [hX00, hX01, hY00, hY01]
    nlinarith [hW_sq]
  have hobj1 :
      subproblemXObj (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 1 1 err2X0 err2Y0 err2Y0 err2X1 =
        6 - 2 * Real.sqrt 5 := by
    rw [subproblemXObj_def, dscofsPenaltyObj_def, pcaObj_def]
    have hpca0 : (err2X1ᵀ * ((0 : Matrix (Fin 2) (Fin 1) ℝ) * 0ᵀ) * err2X1).trace = 0 := by simp
    rw [hpca0]
    simp_rw [frobenius_norm_sq_eq_sum_sq]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Matrix.sub_apply]
    rw [hX00, hX01, hY00, hY01, hX10, hX11]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    nlinarith [hsq5]
  rw [hobjW, hobj1]
  linarith

private noncomputable def err2Step (X_cur Y_cur Z_cur : Matrix (Fin 2) (Fin 1) ℝ) :
    Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 2) (Fin 1) ℝ :=
  let hex : ∃ X_next ∈ stiefelSet 2 1,
      IsMinOn (subproblemXObj (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 1 1 X_cur Y_cur Z_cur)
        (stiefelSet 2 1) X_next := by
    have hcont :
        Continuous (subproblemXObj (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 1 1 X_cur Y_cur Z_cur) := by
      have hfun :
          subproblemXObj (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 1 1 X_cur Y_cur Z_cur =
            fun X ↦ ‖X - Y_cur‖ ^ 2 + ‖X - Z_cur‖ ^ 2 + ‖X - X_cur‖ ^ 2 := by
        ext X
        rw [subproblemXObj_def, dscofsPenaltyObj_def, pcaObj_def]
        simp
      rw [hfun]
      fun_prop
    exact (isCompact_stiefelSet 2 1).exists_isMinOn ⟨err2X0, err2X0_mem_stiefel⟩ hcont.continuousOn
  let X_next := hex.choose
  (X_next, proxCenterY 1 X_next Y_cur, proxCenterZ 1 X_next Z_cur)

private noncomputable def err2Seq :
    ℕ → Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 2) (Fin 1) ℝ
  | 0 => (err2X0, err2Y0, err2Y0)
  | 1 => (err2X1, err2Y1, err2Y1)
  | k + 2 => err2Step (err2Seq (k + 1)).1 (err2Seq (k + 1)).2.1 (err2Seq (k + 1)).2.2

/-- Explicit counterexample to the Step 1 normal-cone inclusion (`PR.tex:1515, 1539`) when the
coupling terms `2μ₁(Y^{k+1} - Y^k) + 2μ₂(Z^{k+1} - Z^k)` are omitted: at `k = 0`,
`-frobeniusDual (gradX A μ₁ μ₂ X¹ Y¹ Z¹ + (2 * τ₁) • (X¹ - X⁰)) ∉ N_M(X¹)`. -/
theorem erratum2_missing_cross_terms_inclusion_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℝ) (X Y Z : ℕ → Matrix (Fin 2) (Fin 1) ℝ),
      IsDscofsAmaSeq A 2 2 1 1 1 1 1 X Y Z ∧
        -frobeniusDual (gradX A 1 1 (X 1) (Y 1) (Z 1) + (2 * 1 : ℝ) • (X 1 - X 0)) ∉
          VariationalAnalysis.limitingNormalCone (stiefelSet 2 1) (X 1) := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := 0
  let X : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun k ↦ (err2Seq k).1
  let Y : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun k ↦ (err2Seq k).2.1
  let Z : ℕ → Matrix (Fin 2) (Fin 1) ℝ := fun k ↦ (err2Seq k).2.2
  have hseq : IsDscofsAmaSeq A 2 2 1 1 1 1 1 X Y Z := by
    rw [isDscofsAmaSeq_iff]
    refine ⟨⟨err2X0_mem_stiefel, mem_entrySparseSet_2_1_2 _, mem_rowSparseSet_2_1_2 _⟩,
      fun k ↦ ?_⟩
    cases k with
    | zero =>
      refine ⟨⟨err2X1_mem_stiefel, err2X1_isMinOn_step0⟩,
        ⟨mem_entrySparseSet_2_1_2 _, fun W _ ↦ ?_⟩,
        ⟨mem_rowSparseSet_2_1_2 _, fun W _ ↦ ?_⟩⟩
      · change subproblemYObj 1 err2X1 err2Y0 err2Y1 ≤ subproblemYObj 1 err2X1 err2Y0 W
        rw [subproblemYObj_eq_sq_dist_proxCenterY (by norm_num : (1 : ℝ) ≠ -1),
          subproblemYObj_eq_sq_dist_proxCenterY (by norm_num : (1 : ℝ) ≠ -1)]
        have hpc : proxCenterY 1 err2X1 err2Y0 = err2Y1 := by
          rw [proxCenterY_def, err2Y1]
          ext i j
          simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
          ring
        rw [hpc, sub_self, norm_zero, zero_pow (by norm_num), mul_zero, zero_add]
        linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1)
          (sq_nonneg ‖W - err2Y1‖)]
      · change subproblemZObj 1 err2X1 err2Y0 err2Y1 ≤ subproblemZObj 1 err2X1 err2Y0 W
        rw [subproblemZObj_eq_sq_dist_proxCenterZ (by norm_num : (1 : ℝ) ≠ -1),
          subproblemZObj_eq_sq_dist_proxCenterZ (by norm_num : (1 : ℝ) ≠ -1)]
        have hpc : proxCenterZ 1 err2X1 err2Y0 = err2Y1 := by
          rw [proxCenterZ_def, err2Y1]
          ext i j
          simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
          ring
        rw [hpc, sub_self, norm_zero, zero_pow (by norm_num), mul_zero, zero_add]
        linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1)
          (sq_nonneg ‖W - err2Y1‖)]
    | succ k' =>
      have hex_spec := (show ∃ X_next ∈ stiefelSet 2 1,
          IsMinOn (subproblemXObj (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 1 1
            (X (k' + 1)) (Y (k' + 1)) (Z (k' + 1))) (stiefelSet 2 1) X_next by
        have hcont : Continuous (subproblemXObj (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 1 1
            (X (k' + 1)) (Y (k' + 1)) (Z (k' + 1))) := by
          have hfun : subproblemXObj (0 : Matrix (Fin 2) (Fin 1) ℝ) 1 1 1
                (X (k' + 1)) (Y (k' + 1)) (Z (k' + 1)) =
              fun W ↦ ‖W - Y (k' + 1)‖ ^ 2 + ‖W - Z (k' + 1)‖ ^ 2 +
                ‖W - X (k' + 1)‖ ^ 2 := by
            ext W
            rw [subproblemXObj_def, dscofsPenaltyObj_def, pcaObj_def]
            simp
          rw [hfun]
          fun_prop
        exact (isCompact_stiefelSet 2 1).exists_isMinOn ⟨err2X0, err2X0_mem_stiefel⟩
          hcont.continuousOn).choose_spec
      refine ⟨⟨hex_spec.1, hex_spec.2⟩,
        ⟨mem_entrySparseSet_2_1_2 _, fun W _ ↦ ?_⟩,
        ⟨mem_rowSparseSet_2_1_2 _, fun W _ ↦ ?_⟩⟩
      · change subproblemYObj 1 (X (k' + 2)) (Y (k' + 1))
            (proxCenterY 1 (X (k' + 2)) (Y (k' + 1))) ≤
          subproblemYObj 1 (X (k' + 2)) (Y (k' + 1)) W
        rw [subproblemYObj_eq_sq_dist_proxCenterY (by norm_num : (1 : ℝ) ≠ -1),
          subproblemYObj_eq_sq_dist_proxCenterY (by norm_num : (1 : ℝ) ≠ -1),
          sub_self, norm_zero, zero_pow (by norm_num), mul_zero, zero_add]
        linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1)
          (sq_nonneg ‖W - proxCenterY 1 (X (k' + 2)) (Y (k' + 1))‖)]
      · change subproblemZObj 1 (X (k' + 2)) (Z (k' + 1))
            (proxCenterZ 1 (X (k' + 2)) (Z (k' + 1))) ≤
          subproblemZObj 1 (X (k' + 2)) (Z (k' + 1)) W
        rw [subproblemZObj_eq_sq_dist_proxCenterZ (by norm_num : (1 : ℝ) ≠ -1),
          subproblemZObj_eq_sq_dist_proxCenterZ (by norm_num : (1 : ℝ) ≠ -1),
          sub_self, norm_zero, zero_pow (by norm_num), mul_zero, zero_add]
        linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1)
          (sq_nonneg ‖W - proxCenterZ 1 (X (k' + 2)) (Z (k' + 1))‖)]
  refine ⟨A, X, Y, Z, hseq, fun hcone ↦ ?_⟩
  have hzero := limitingNormalCone_stiefel21_apply_tan_eq_zero hcone
  have hX0_eq : X 0 = err2X0 := rfl
  have hX1_eq : X 1 = err2X1 := rfl
  have hY1_eq : Y 1 = err2Y1 := rfl
  have hZ1_eq : Z 1 = err2Y1 := rfl
  have hX00 : err2X0 0 0 = 1 := rfl
  have hX01 : err2X0 1 0 = 0 := rfl
  have hY00 : err2Y0 0 0 = 0 := rfl
  have hY01 : err2Y0 1 0 = 1 := rfl
  have hX10 : err2X1 0 0 = 1 / Real.sqrt 5 := rfl
  have hX11 : err2X1 1 0 = 2 / Real.sqrt 5 := rfl
  have hT0 : err2Tan err2X1 0 0 = -(2 / Real.sqrt 5) := rfl
  have hT1 : err2Tan err2X1 1 0 = 1 / Real.sqrt 5 := rfl
  have heval :
      (-frobeniusDual (gradX A 1 1 (X 1) (Y 1) (Z 1) + (2 * 1 : ℝ) • (X 1 - X 0)))
          (err2Tan (X 1)) =
        -2 / Real.sqrt 5 := by
    rw [hX0_eq, hX1_eq, hY1_eq, hZ1_eq]
    change -(frobeniusDual (gradX A 1 1 err2X1 err2Y1 err2Y1 +
        (2 * 1 : ℝ) • (err2X1 - err2X0)) (err2Tan err2X1)) = -2 / Real.sqrt 5
    rw [frobeniusDual_apply, gradX_def]
    simp only [A, Matrix.zero_mul, zero_sub, err2Y1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Fin.sum_univ_one]
    rw [hX00, hX01, hY00, hY01, hX10, hX11, hT0, hT1]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    nlinarith [hsq5]
  rw [heval] at hzero
  have hne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hzero' : (-2 : ℝ) = 0 := by
    calc
      (-2 : ℝ) = (-2 / Real.sqrt 5) * Real.sqrt 5 := by field_simp [hne]
      _ = 0 := by rw [hzero, zero_mul]
  norm_num at hzero'

end Erratum2

/-! ### 3. Erratum 3: "Strictly Nonincreasing" Fails for Stationary Sequences -/

section Erratum3

/-- Explicit counterexample to the "strictly nonincreasing" wording in Theorem 1(a) and Remark 2
(`PR.tex:485, 495, 1443`): the constant stationary sequence `(1, 1, 1)` is a valid Algorithm 1
sequence with `A = 0` and all parameters positive, yet `f(X^k, Y^k, Z^k) = 0` for all `k`. -/
theorem erratum3_not_strictly_decreasing_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let X : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Y : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let Z : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    IsDscofsAmaSeq A 1 1 1 1 1 1 1 X Y Z ∧
      ¬ StrictAnti fun k ↦ dscofsPenaltyObj A 1 1 (X k) (Y k) (Z k) := by
  extract_lets A X Y Z
  have h1_stiefel : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ stiefelSet 1 1 := by
    rw [mem_stiefelSet_iff]
    simp
  have h1_entry : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ entrySparseSet 1 1 1 := by
    rw [mem_entrySparseSet_iff]
    exact (l0Norm_le_mul _).trans_eq (by norm_num)
  have h1_row : (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ rowSparseSet 1 1 1 := by
    rw [mem_rowSparseSet_iff]
    exact l20Norm_le _
  have hseq : IsDscofsAmaSeq A 1 1 1 1 1 1 1 X Y Z := by
    rw [isDscofsAmaSeq_iff]
    refine ⟨⟨h1_stiefel, h1_entry, h1_row⟩, fun k ↦ ?_⟩
    refine ⟨⟨h1_stiefel, fun W _ ↦ ?_⟩, ⟨h1_entry, fun W _ ↦ ?_⟩, ⟨h1_row, fun W _ ↦ ?_⟩⟩
    · change subproblemXObj A 1 1 1 1 1 1 1 ≤ subproblemXObj A 1 1 1 1 1 1 W
      rw [subproblemXObj_def, subproblemXObj_def, dscofsPenaltyObj_def, dscofsPenaltyObj_def,
        pcaObj_def, pcaObj_def]
      simp only [A, Matrix.zero_mul, Matrix.trace_zero, neg_zero, zero_add,
        sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        add_zero]
      positivity
    · change subproblemYObj 1 1 1 1 ≤ subproblemYObj 1 1 1 W
      rw [subproblemYObj_def, subproblemYObj_def]
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero]
      positivity
    · change subproblemZObj 1 1 1 1 ≤ subproblemZObj 1 1 1 W
      rw [subproblemZObj_def, subproblemZObj_def]
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero]
      positivity
  refine ⟨hseq, fun hstrict ↦ ?_⟩
  have hlt : dscofsPenaltyObj A 1 1 (X 1) (Y 1) (Z 1) <
      dscofsPenaltyObj A 1 1 (X 0) (Y 0) (Z 0) := hstrict Nat.zero_lt_one
  have heq : dscofsPenaltyObj A 1 1 (X 1) (Y 1) (Z 1) =
      dscofsPenaltyObj A 1 1 (X 0) (Y 0) (Z 0) := rfl
  rw [heq] at hlt
  exact lt_irrefl _ hlt

end Erratum3

/-! ### 4. Erratum 4: Failure of Global Coercivity of `f(X, Y, Z)` off `\mathcal{M}` -/

section Erratum4

/-- Explicit counterexample to the unconditioned coercivity claim for $f(X, Y, Z)$ in the proof of
Theorem 1(b) (`PR.tex:1453`): on centered nonzero data
$A = \begin{pmatrix} 1 & -1 \\ 0 & 0 \end{pmatrix}$ ($\sum_{j=1}^2 A_{:j} = 0$, $A \neq 0$) and the
diagonal ray $X_k = Y_k = Z_k = k (1, 0)^\top$ with $\mu_1 = \mu_2 = 1$, the norm diverges to
$+\infty$ while $f(X_k, Y_k, Z_k) = -2k^2 \to -\infty$. -/
theorem erratum4_not_globally_coercive_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ)
      (seq : ℕ → Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 2) (Fin 1) ℝ ×
        Matrix (Fin 2) (Fin 1) ℝ),
      (∀ i : Fin 2, ∑ j : Fin 2, A i j = 0) ∧
      A ≠ 0 ∧
      Tendsto (fun k ↦ ‖seq k‖) atTop atTop ∧
      Tendsto (fun k ↦ dscofsPenaltyObj A 1 1 (seq k).1 (seq k).2.1 (seq k).2.2)
        atTop atBot ∧
      ¬ Tendsto (fun k ↦ dscofsPenaltyObj A 1 1 (seq k).1 (seq k).2.1 (seq k).2.2)
        atTop atTop := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (1 : ℝ) else -1) else 0
  let e0 : Matrix (Fin 2) (Fin 1) ℝ := err1E0
  let seq : ℕ → Matrix (Fin 2) (Fin 1) ℝ × Matrix (Fin 2) (Fin 1) ℝ ×
      Matrix (Fin 2) (Fin 1) ℝ := fun k ↦ ((k : ℝ) • e0, (k : ℝ) • e0, (k : ℝ) • e0)
  have hcenter : ∀ i : Fin 2, ∑ j : Fin 2, A i j = 0 := fun i ↦ by
    fin_cases i <;> simp [A, Fin.sum_univ_two]
  have hAne : A ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [A] at h00
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [frobenius_norm_sq_eq_sum_sq]
      simp [e0, err1E0]
    nlinarith [norm_nonneg e0]
  have hnorm_seq : ∀ k : ℕ, ‖seq k‖ = (k : ℝ) := fun k ↦ by
    have hsingle : ‖(k : ℝ) • e0‖ = (k : ℝ) := by
      rw [norm_smul, he0_norm, mul_one, Real.norm_of_nonneg (Nat.cast_nonneg k)]
    change max ‖(k : ℝ) • e0‖ (max ‖(k : ℝ) • e0‖ ‖(k : ℝ) • e0‖) = (k : ℝ)
    simp [hsingle]
  have hf_seq : ∀ k : ℕ,
      dscofsPenaltyObj A 1 1 (seq k).1 (seq k).2.1 (seq k).2.2 = -(2 * (k : ℝ) ^ 2) := fun k ↦ by
    dsimp only [seq]
    rw [dscofsPenaltyObj_self, pcaObj_def]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.sum_univ_one]
    have hA00 : A 0 0 = 1 := by simp [A]
    have hA01 : A 0 1 = -1 := by simp [A]
    have hA10 : A 1 0 = 0 := by simp [A]
    have hA11 : A 1 1 = 0 := by simp [A]
    have he00 : e0 0 0 = 1 := by simp [e0, err1E0]
    have he10 : e0 1 0 = 0 := by simp [e0, err1E0]
    rw [hA00, hA01, hA10, hA11, he00, he10]
    ring
  have hnorm_top : Tendsto (fun k : ℕ ↦ ‖seq k‖) atTop atTop := by
    simp_rw [hnorm_seq]
    exact tendsto_natCast_atTop_atTop
  have hf_bot : Tendsto (fun k : ℕ ↦ dscofsPenaltyObj A 1 1 (seq k).1 (seq k).2.1 (seq k).2.2)
      atTop atBot := by
    simp_rw [hf_seq]
    have ht2 : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact tendsto_neg_atTop_atBot.comp (ht2.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  refine ⟨A, seq, hcenter, hAne, hnorm_top, hf_bot, fun hf_top ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := tendsto_atTop_atBot.mp hf_bot (-1)
  obtain ⟨k₂, hk₂⟩ := tendsto_atTop_atTop.mp hf_top 0
  have h1 := hk₁ (max k₁ k₂) (le_max_left _ _)
  have h2 := hk₂ (max k₁ k₂) (le_max_right _ _)
  linarith

end Erratum4

/-! ### 5. Erratum 5: Unqualified Exact-Penalty Stationarity Transfer off `\mathcal{M}` -/

section Erratum5

/-- Explicit counterexample to the unqualified exact-penalty stationarity transfer claimed in the
Appendix (`PR.tex:1555-1562`): on centered nonzero data
$A = \begin{pmatrix} 1 & -1 \\ 0 & 0 \end{pmatrix}$ with feasible iterates $X_{\mathrm{cur}} =
(1, 0)^\top \in \mathcal{M}$, $Y_{\mathrm{cur}} = (-1, 0)^\top \in \mathcal{S}$,
$Z_{\mathrm{cur}} = 0 \in \mathcal{R}$ ($s = r = 1$), $\mu_1 = \mu_2 = \tau_1 = 1$, and
$\rho = 2 > \sqrt{1}$, **every** penalty weight $\beta \in \mathbb{R}$ admits the interior
stationary point $X^* = 0 \in \mathcal{B}_2$ satisfying $\nabla h(0) = 0$, $D(0) = 0$, and
$-D(0) \in \mathrm{N}_{\mathcal{B}_2}(0)$, yet $0 \notin \mathcal{M}$. -/
theorem erratum5_exactPenalty_stationary_not_stiefel_counterexample :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (X_cur Y_cur Z_cur : Matrix (Fin 2) (Fin 1) ℝ),
      (∀ i : Fin 2, ∑ j : Fin 2, A i j = 0) ∧
      A ≠ 0 ∧
      X_cur ∈ stiefelSet 2 1 ∧
      Y_cur ∈ entrySparseSet 2 1 1 ∧
      Z_cur ∈ rowSparseSet 2 1 1 ∧
      ∀ β : ℝ,
        let l := stiefelSubObj A 1 1 1 X_cur Y_cur Z_cur
        let gradL := gradStiefelSubObj A 1 1 1 X_cur Y_cur Z_cur
        let X_star : Matrix (Fin 2) (Fin 1) ℝ := 0
        Real.sqrt 1 < (2 : ℝ) ∧
        X_star ∈ frobBall 2 1 2 ∧
        HasFDerivAt (exactPenaltyObj l gradL β)
          (0 : FrobeniusDualSpace (Matrix (Fin 2) (Fin 1) ℝ)) X_star ∧
        (0 : FrobeniusDualSpace (Matrix (Fin 2) (Fin 1) ℝ)) ∈
          VariationalAnalysis.limitingNormalCone (frobBall 2 1 2) X_star ∧
        approxPenaltyGrad β (gradL X_star) X_star = 0 ∧
        -frobeniusDual (approxPenaltyGrad β (gradL X_star) X_star) ∈
          VariationalAnalysis.limitingNormalCone (frobBall 2 1 2) X_star ∧
        X_star ∉ stiefelSet 2 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then (1 : ℝ) else -1) else 0
  let X_cur : Matrix (Fin 2) (Fin 1) ℝ := err1E0
  let Y_cur : Matrix (Fin 2) (Fin 1) ℝ := (-1 : ℝ) • err1E0
  let Z_cur : Matrix (Fin 2) (Fin 1) ℝ := 0
  have hcenter : ∀ i : Fin 2, ∑ j : Fin 2, A i j = 0 := fun i ↦ by
    fin_cases i <;> simp [A, Fin.sum_univ_two]
  have hAne : A ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [A] at h00
  refine ⟨A, X_cur, Y_cur, Z_cur, hcenter, hAne, err1E0_mem_stiefel,
    err1Coeff_smul_mem_entrySparse (-1), zero_mem_rowSparseSet 1, fun β ↦ ?_⟩
  dsimp only
  set l := stiefelSubObj A 1 1 1 X_cur Y_cur Z_cur
  set gradL := gradStiefelSubObj A 1 1 1 X_cur Y_cur Z_cur
  have hA00 : A 0 0 = 1 := by simp [A]
  have hA01 : A 0 1 = -1 := by simp [A]
  have hA10 : A 1 0 = 0 := by simp [A]
  have hA11 : A 1 1 = 0 := by simp [A]
  have he00 : err1E0 0 0 = 1 := by simp [err1E0]
  have he10 : err1E0 1 0 = 0 := by simp [err1E0]
  have hgradH : ∀ H : Matrix (Fin 2) (Fin 1) ℝ,
      gradL H 0 0 = 2 * H 0 0 ∧ gradL H 1 0 = 6 * H 1 0 := fun H ↦ by
    dsimp only [gradL, X_cur, Y_cur, Z_cur]
    rw [gradStiefelSubObj_def, gradX_def]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    rw [hA00, hA01, hA10, hA11, he00, he10]
    constructor <;> ring
  have hgrad0 : gradL 0 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [(hgradH 0).1, (hgradH 0).2]
  have hl0 : HasFDerivAt l (0 : FrobeniusDualSpace (Matrix (Fin 2) (Fin 1) ℝ)) 0 := by
    have h := hasFDerivAt_stiefelSubObj A 1 1 1 X_cur Y_cur Z_cur 0
    change HasFDerivAt l (frobeniusDual (gradL 0)) 0 at h
    rwa [hgrad0, frobeniusDual_zero] at h
  have hterm_val : ∀ H : Matrix (Fin 2) (Fin 1) ℝ,
      exactPenaltyTerm β (gradL H) H =
        -(H 0 0 ^ 2 + 3 * H 1 0 ^ 2) * (H 0 0 ^ 2 + H 1 0 ^ 2 - 1) +
          (β / 4) * (H 0 0 ^ 2 + H 1 0 ^ 2 - 1) ^ 2 := fun H ↦ by
    rw [exactPenaltyTerm_def, symmMultiplier_transpose, symmMultiplier_def,
      frobenius_norm_sq_eq_sum_sq]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, ↓reduceIte,
      smul_eq_mul, Fin.sum_univ_two, Fin.sum_univ_one]
    rw [(hgradH H).1, (hgradH H).2]
    ring
  have hterm_0 : exactPenaltyTerm β (gradL 0) 0 = β / 4 := by
    rw [hterm_val 0]
    simp
  have hterm0 : HasFDerivAt (fun X ↦ exactPenaltyTerm β (gradL X) X)
      (0 : FrobeniusDualSpace (Matrix (Fin 2) (Fin 1) ℝ)) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hbigO :
        (fun H : Matrix (Fin 2) (Fin 1) ℝ ↦
          exactPenaltyTerm β (gradL (0 + H)) (0 + H) -
            exactPenaltyTerm β (gradL 0) 0 - (0 : FrobeniusDualSpace _) H) =O[nhds 0]
          fun H ↦ ‖H‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (4 + |β|) ?_
      refine Filter.Eventually.mono
        (Metric.ball_mem_nhds (0 : Matrix (Fin 2) (Fin 1) ℝ) zero_lt_one) fun H hH ↦ ?_
      rw [dist_zero_right] at hH
      have hnorm_le : ‖H‖ ≤ 1 := hH.le
      have hnorm_sq : H 0 0 ^ 2 + H 1 0 ^ 2 = ‖H‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_sum_sq]
        simp [Fin.sum_univ_two]
      have h0_sq : H 0 0 ^ 2 ≤ ‖H‖ ^ 2 := by
        nlinarith [sq_nonneg (H 1 0), hnorm_sq]
      have h1_sq : H 1 0 ^ 2 ≤ ‖H‖ ^ 2 := by
        nlinarith [sq_nonneg (H 0 0), hnorm_sq]
      have hnorm_sq_le1 : ‖H‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg H]
      have hdiff_eq :
          exactPenaltyTerm β (gradL (0 + H)) (0 + H) -
              exactPenaltyTerm β (gradL 0) 0 - (0 : FrobeniusDualSpace _) H =
            -(H 0 0 ^ 2 + 3 * H 1 0 ^ 2) * (‖H‖ ^ 2 - 1) +
              (β / 4) * (‖H‖ ^ 2 * (‖H‖ ^ 2 - 2)) := by
        rw [zero_add, hterm_val H, hterm_0, zero_apply, sub_zero, hnorm_sq]
        ring
      have hb1 : |-(H 0 0 ^ 2 + 3 * H 1 0 ^ 2) * (‖H‖ ^ 2 - 1)| ≤ 4 * ‖H‖ ^ 2 := by
        rw [abs_mul, abs_neg]
        have ha1 : |H 0 0 ^ 2 + 3 * H 1 0 ^ 2| ≤ 4 * ‖H‖ ^ 2 := by
          rw [abs_of_nonneg (by positivity)]
          linarith
        have ha2 : |‖H‖ ^ 2 - 1| ≤ 1 := abs_le.mpr ⟨by linarith [sq_nonneg ‖H‖], by linarith⟩
        calc
          |H 0 0 ^ 2 + 3 * H 1 0 ^ 2| * |‖H‖ ^ 2 - 1| ≤ (4 * ‖H‖ ^ 2) * 1 :=
              mul_le_mul ha1 ha2 (abs_nonneg _) (by positivity)
          _ = 4 * ‖H‖ ^ 2 := mul_one _
      have hb2 : |(β / 4) * (‖H‖ ^ 2 * (‖H‖ ^ 2 - 2))| ≤ |β| * ‖H‖ ^ 2 := by
        rw [abs_mul, abs_mul, abs_div, show |(4 : ℝ)| = 4 by norm_num,
          abs_of_nonneg (sq_nonneg ‖H‖)]
        have ha2 : |‖H‖ ^ 2 - 2| ≤ 2 := abs_le.mpr ⟨by linarith [sq_nonneg ‖H‖], by linarith⟩
        calc
          (|β| / 4) * (‖H‖ ^ 2 * |‖H‖ ^ 2 - 2|) ≤ (|β| / 4) * (‖H‖ ^ 2 * 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ha2 (sq_nonneg _)) (by positivity)
          _ = (|β| / 2) * ‖H‖ ^ 2 := by ring
          _ ≤ |β| * ‖H‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith [abs_nonneg β]) (sq_nonneg _)
      rw [hdiff_eq, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖H‖)]
      exact (abs_add_le _ _).trans (by linarith)
    have hsq_littleO : (fun H : Matrix (Fin 2) (Fin 1) ℝ ↦ ‖H‖ ^ 2) =o[nhds 0] fun H ↦ H := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      refine Filter.Eventually.mono
        (Metric.ball_mem_nhds (0 : Matrix (Fin 2) (Fin 1) ℝ) hc) fun H hH ↦ ?_
      rw [dist_zero_right] at hH
      rw [Real.norm_of_nonneg (sq_nonneg ‖H‖), sq]
      exact mul_le_mul_of_nonneg_right hH.le (norm_nonneg H)
    exact hbigO.trans_isLittleO hsq_littleO
  have hh0 : HasFDerivAt (exactPenaltyObj l gradL β)
      (0 : FrobeniusDualSpace (Matrix (Fin 2) (Fin 1) ℝ)) 0 := by
    have hfun : exactPenaltyObj l gradL β = fun X ↦ l X + exactPenaltyTerm β (gradL X) X :=
      funext (exactPenaltyObj_def l gradL β)
    rw [hfun]
    convert hl0.add hterm0 using 1
    exact (add_zero _).symm
  have hball_mem : (0 : Matrix (Fin 2) (Fin 1) ℝ) ∈ frobBall 2 1 2 := by
    simp [mem_frobBall_iff]
  have hnhds : frobBall 2 1 2 ∈ nhds (0 : Matrix (Fin 2) (Fin 1) ℝ) := by
    rw [frobBall_eq_closedBall]
    exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (by simp))
      Metric.ball_subset_closedBall
  have hcone0 : VariationalAnalysis.limitingNormalCone (frobBall 2 1 2) 0 = {0} := by
    rw [VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex
        (convex_frobBall 2 1 2) hball_mem,
      VariationalAnalysis.frechetNormalCone_eq_singleton_zero_of_mem_nhds hnhds]
  have happrox0 : approxPenaltyGrad β (gradL 0) 0 = 0 := by
    simp [approxPenaltyGrad_def, hgrad0]
  have hnot_stiefel : (0 : Matrix (Fin 2) (Fin 1) ℝ) ∉ stiefelSet 2 1 := by
    rw [mem_stiefelSet_iff]
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp at h00
  refine ⟨by norm_num, hball_mem, hh0, ?_, happrox0, ?_, hnot_stiefel⟩
  · rw [hcone0]
    exact Set.mem_singleton _
  · rw [happrox0, frobeniusDual_zero, neg_zero, hcone0]
    exact Set.mem_singleton _

end Erratum5

end Papers.arxiv_2501_00726
