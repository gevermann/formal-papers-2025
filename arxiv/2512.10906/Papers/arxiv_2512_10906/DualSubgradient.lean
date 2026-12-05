module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feras Al Taha, Eilyan Bitar,
   "Distributionally Robust Regret Optimal Control Under Moment-Based Ambiguity Sets",
   arXiv:2512.10906, https://arxiv.org/abs/2512.10906. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10906.ConvexReformulation
public import PaperLib.Analysis.Matrix.SchattenProjection
import PaperLib.Optimization.Minimax.SionMinimax
import PaperLib.Optimization.Minimax.DanskinEnvelope

/-!
# Dual Reformulation, Differentiability, and Projected Subgradient Method

Formalization of Section 4 (`Computation.tex`) and Appendices A.3–A.4 and C (`Appendix.tex`) of
Feras Al Taha and Eilyan Bitar, *Distributionally Robust Regret Optimal Control Under
Moment-Based Ambiguity Sets* (`arXiv:2512.10906`) under standard Lean axioms:

1. **Dual Feasible Set, Lagrangian, Dual Function, and Strong Duality (`Computation.tex` §4.1)**:
   `dualFeasibleSet`, `dualFeasibleSet_nonempty`, `isClosed_dualFeasibleSet`,
   `isCompact_dualFeasibleSet`, `convex_dualFeasibleSet`, `dualLagrangeFn`, `dualObj`,
   `dualMinimizerSet`, `primalRegularizedObj_eq_sSup_dualLagrangeFn`,
   `weakDuality_dualObj_le_primalRegularizedObj`, `exists_primal_dual_saddle_value`,
   `minimax_primal_eq_maximin_dual`.
2. **Concavity, Subdifferential, and Fréchet Differentiability (`Theorem 3`, `Appendix.tex` A.3)**:
   `concaveOn_dualObj`, `nonempty_dualMinimizerSet`, `dualSubgrad`, `superdifferentialOn`,
   `convexHull_dualSubgrad_subset_superdifferential`,
   `existsUnique_dualMinimizer_of_posDef_add`, `uniqueDualMinimizer`, `dualGradFDeriv`,
   `hasFDerivAt_dualObj_of_posDef_add`.
3. **Dual Projected Subgradient Method, Projection Reduction, and Stopping Criterion
   (`Algorithm 1`, `Theorem 4`, `Theorem 5`, `Appendix.tex` A.4, C)**:
   `projDualFeasibleSet`, `projDualFeasibleSet_mem`, `projDualFeasibleSet_update_eq`,
   `projSymmSchattenBall_eigendecomp`, `IsDualSubgradSequence`,
   `dualIterates_mem_dualFeasibleSet`, `dualIterates_snd_sub_posSemidef`,
   `hasFDerivAt_dualObj_at_dualIterates`, `relDualityGap`, `relOptGap_le_relDualityGap`,
   `algorithm1_stopping_suboptimality`, and `finTwo_dualSubgradient_nonvacuity`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2512_10906

/-! ### Internal Spectral and Matrix Helpers -/

section Helpers

private lemma isHermitian_eq_eigenvectorUnitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] at h
  simpa only [Function.comp_def, RCLike.ofReal_real_eq_id, id_eq] using h

private lemma posSemidef_trace_mul_nonneg {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  let U : Matrix n n ℝ := hA.isHermitian.eigenvectorUnitary
  let d : n → ℝ := hA.isHermitian.eigenvalues
  have hB' : (Uᵀ * B * U).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
      hB.mul_mul_conjTranspose_same Uᵀ
  have htr : (A * B).trace = ∑ i : n, d i * (Uᵀ * B * U) i i := by
    calc (A * B).trace
        = ((U * Matrix.diagonal d * Uᵀ) * B).trace := by
          rw [isHermitian_eq_eigenvectorUnitary_conj hA.isHermitian]
      _ = (B * (U * Matrix.diagonal d * Uᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (Uᵀ * (B * (U * Matrix.diagonal d))).trace := by
          simpa only [← Matrix.mul_assoc] using Matrix.trace_mul_comm (B * U * Matrix.diagonal d) Uᵀ
      _ = ((Uᵀ * B * U) * Matrix.diagonal d).trace := by simp only [Matrix.mul_assoc]
      _ = ∑ i : n, d i * (Uᵀ * B * U) i i := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal, mul_comm]
  rw [htr]; refine Finset.sum_nonneg fun i _ ↦ ?_
  let ei : n → ℝ := fun k ↦ if k = i then 1 else 0
  have hdiag : (Uᵀ * B * U) i i = star ei ⬝ᵥ ((Uᵀ * B * U) *ᵥ ei) := by
    simp [ei, dotProduct, Matrix.mulVec]
  rw [hdiag]; exact mul_nonneg (hA.eigenvalues_nonneg i) (hB'.dotProduct_mulVec_nonneg ei)

private lemma posDef_quad_lower_bound {m : Type*} [Fintype m]
    {D : Matrix m m ℝ} (hD : D.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ u : EuclideanSpace ℝ m, c * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (D *ᵥ u.ofLp) := by
  classical
  rcases isEmpty_or_nonempty m with _ | _
  · refine ⟨1, zero_lt_one, fun u ↦ ?_⟩; have hu : u = 0 := Subsingleton.elim _ _; simp [hu]
  · let e₀ : EuclideanSpace ℝ m :=
      WithLp.toLp 2 (fun k : m ↦ if k = Classical.arbitrary m then (1 : ℝ) else 0)
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ m) 1).exists_isMinOn
      ⟨e₀, by simp [e₀, EuclideanSpace.norm_eq]⟩
      (continuous_id.inner (𝕜 := ℝ) D.toEuclideanLin.toContinuousLinearMap.continuous).continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀_mem
    have hu₀_ne : u₀.ofLp ≠ 0 := fun h ↦ by
      have : u₀ = 0 := WithLp.ofLp_injective 2 h; simp [this] at hu₀_norm
    have hinner_eq (u : EuclideanSpace ℝ m) :
        ⟪u, D.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ (D *ᵥ u.ofLp) := by
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct, mul_comm]
    refine ⟨⟪u₀, D.toEuclideanLin u₀⟫_ℝ,
      by rw [hinner_eq]; simpa using hD.dotProduct_mulVec_pos hu₀_ne, fun u ↦ ?_⟩
    rw [← hinner_eq]; rcases eq_or_ne u 0 with rfl | hu_ne
    · simp
    · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      let v : EuclideanSpace ℝ m := (1 / ‖u‖) • u
      have hmin : ⟪u₀, D.toEuclideanLin u₀⟫_ℝ ≤ ⟪v, D.toEuclideanLin v⟫_ℝ :=
        hu₀_min (by simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne'])
      have hscale : ⟪v, D.toEuclideanLin v⟫_ℝ = (1 / ‖u‖ ^ 2) * ⟪u, D.toEuclideanLin u⟫_ℝ := by
        dsimp only [v]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      rw [hscale, one_div, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hnorm_pos)] at hmin
      exact hmin

private lemma frobenius_norm_sq_eq_sum_col {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    open scoped Matrix.Norms.Frobenius in
    ‖A‖ ^ 2 = ∑ j : n, ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hnn : 0 ≤ ∑ i : m, ∑ j : n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num; simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]; rw [Finset.sum_comm]

private lemma abs_entry_le_frobenius {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) :
    open scoped Matrix.Norms.Frobenius in
    |A i j| ≤ ‖A‖ := by
  open scoped Matrix.Norms.Frobenius in
  have hsq : |A i j| ^ 2 ≤ ‖A‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_col]
    have h1 : |A i j| ^ 2 ≤ ‖WithLp.toLp 2 (fun r : m ↦ A r j)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa [Real.norm_eq_abs] using
        Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖A r j‖) (Finset.mem_univ i)
    exact h1.trans (Finset.single_le_sum
      (fun k _ ↦ sq_nonneg ‖WithLp.toLp 2 (fun r : m ↦ A r k)‖) (Finset.mem_univ j))
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg A) hsq

private lemma eventually_cocompact_of_quad_lower_bound {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] (f : E → ℝ) (x₀ : E) (L : Set E) {alpha : ℝ} (halpha : 0 < alpha)
    (hlower : ∀ x : E, alpha * ‖x - x₀‖ ^ 2 ≤ f x) :
    ∀ᶠ x in Filter.cocompact E ⊓ Filter.principal L, f 0 ≤ f x := by
  rw [Filter.eventually_inf_principal]; let B : ℝ := max 0 (f 0)
  refine Filter.mem_of_superset
    (isCompact_closedBall (0 : E) (‖x₀‖ + Real.sqrt (B / alpha) + 1)).compl_mem_cocompact
    fun x hx_compl _ ↦ ?_
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx_compl
  have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (x - x₀) x₀
  have hsq_lt : B / alpha < ‖x - x₀‖ ^ 2 := by
    have h1 := pow_lt_pow_left₀ (by linarith : Real.sqrt (B / alpha) < ‖x - x₀‖)
      (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (div_nonneg (le_max_left _ _) halpha.le)] at h1
  have h1 : B < alpha * ‖x - x₀‖ ^ 2 := by rwa [div_lt_iff₀ halpha, mul_comm] at hsq_lt
  exact (le_max_right 0 (f 0)).trans (h1.le.trans (hlower x))

private lemma continuous_regretMatrix {m n : Type*} [Fintype m]
    (D : Matrix m m ℝ) (Ko : Matrix m n ℝ) :
    Continuous (fun K : Matrix m n ℝ ↦ regretMatrix D Ko K) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [regretMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]; fun_prop

private lemma exists_isMinOn_trace_quad_submodule {m n : Type*} [Fintype m] [Fintype n]
    {D : Matrix m m ℝ} (hD : D.PosDef) (KoS : Matrix m n ℝ)
    (L' : Submodule ℝ (Matrix m n ℝ)) :
    ∃ MStar ∈ L', IsMinOn
      (fun M : Matrix m n ℝ ↦ ((M - KoS)ᵀ * D * (M - KoS)).trace) L' MStar := by
  open scoped Matrix.Norms.Frobenius in
  let obj : Matrix m n ℝ → ℝ := fun M ↦ ((M - KoS)ᵀ * D * (M - KoS)).trace
  have htr : Continuous (fun X : Matrix n n ℝ ↦ X.trace) := by
    simp only [Matrix.trace, Matrix.diag]; fun_prop
  obtain ⟨c, hc_pos, hc_bound⟩ := posDef_quad_lower_bound hD
  refine (htr.comp (continuous_regretMatrix D KoS)).continuousOn.exists_isMinOn'
    L'.isClosed_of_finiteDimensional L'.zero_mem
    (eventually_cocompact_of_quad_lower_bound obj KoS L' hc_pos fun M ↦ ?_)
  rw [frobenius_norm_sq_eq_sum_col, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦
    (hc_bound (WithLp.toLp 2 (fun i : m ↦ (M - KoS) i j))).trans (le_of_eq ?_)
  simp only [dotProduct, Matrix.mulVec, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma psd_sqrt_factor {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    ∃ S : Matrix n n ℝ, Sᵀ = S ∧ S * S = M := by
  classical
  let U : Matrix n n ℝ := hM.isHermitian.eigenvectorUnitary
  let d : n → ℝ := hM.isHermitian.eigenvalues
  let S : Matrix n n ℝ := U * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * Uᵀ
  refine ⟨S, ?_, ?_⟩
  · simp [S, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · have hUl : Uᵀ * U = 1 :=
      (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hM.isHermitian.eigenvectorUnitary.2
    have hdiag_sq : Matrix.diagonal (fun i ↦ Real.sqrt (d i)) *
        Matrix.diagonal (fun i ↦ Real.sqrt (d i)) = Matrix.diagonal d := by
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext i
      exact Real.mul_self_sqrt (hM.eigenvalues_nonneg i)
    dsimp only [S]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ, hUl, Matrix.one_mul, ← Matrix.mul_assoc (Matrix.diagonal _),
      hdiag_sq, ← Matrix.mul_assoc U]
    exact (isHermitian_eq_eigenvectorUnitary_conj hM.isHermitian).symm

private lemma trace_mul_regretMatrix_eq_sqrt {m n : Type*} [Fintype m] [Fintype n]
    (D : Matrix m m ℝ) (Ko K : Matrix m n ℝ) (S : Matrix n n ℝ) (hSt : Sᵀ = S) :
    ((S * S) * regretMatrix D Ko K).trace = ((K * S - Ko * S)ᵀ * D * (K * S - Ko * S)).trace := by
  calc ((S * S) * regretMatrix D Ko K).trace
      = (S * (S * ((K - Ko)ᵀ * D * (K - Ko)))).trace := by rw [regretMatrix_def, Matrix.mul_assoc]
    _ = ((S * ((K - Ko)ᵀ * D * (K - Ko))) * S).trace := Matrix.trace_mul_comm _ _
    _ = ((K * S - Ko * S)ᵀ * D * (K * S - Ko * S)).trace := by
        simp only [← Matrix.mul_assoc]
        rw [← Matrix.sub_mul, Matrix.transpose_mul, hSt, Matrix.mul_assoc]

private lemma trace_quad_convex_comb {m n : Type*} [Fintype m] [Fintype n]
    {D : Matrix m m ℝ} (hD : D.IsSymm) {M : Matrix n n ℝ} (hM : M.IsSymm)
    (Ko K₁ K₂ : Matrix m n ℝ) {a b : ℝ} (hab : a + b = 1) :
    (M * regretMatrix D Ko (a • K₁ + b • K₂)).trace =
      a * (M * regretMatrix D Ko K₁).trace + b * (M * regretMatrix D Ko K₂).trace -
        a * b * (M * ((K₁ - K₂)ᵀ * D * (K₁ - K₂))).trace := by
  let A := K₁ - Ko; let B := K₂ - Ko
  have hcomb : a • K₁ + b • K₂ - Ko = a • A + b • B := by
    calc a • K₁ + b • K₂ - Ko = a • K₁ + b • K₂ - (a + b) • Ko := by rw [hab, one_smul]
      _ = a • A + b • B := by dsimp only [A, B]; rw [add_smul, smul_sub, smul_sub]; abel
  have hdiff : A - B = K₁ - K₂ := by dsimp only [A, B]; abel
  have ha2 : a * a = a - a * b := by linear_combination a * hab
  have hb2 : b * b = b - a * b := by linear_combination b * hab
  have hcross : (M * (Bᵀ * D * A)).trace = (M * (Aᵀ * D * B)).trace := by
    calc (M * (Bᵀ * D * A)).trace = ((M * (Bᵀ * D * A))ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Aᵀ * D * B * M).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
            hD.eq, hM.eq, Matrix.mul_assoc]
      _ = (M * (Aᵀ * D * B)).trace := Matrix.trace_mul_comm _ _
  have hLHS : (M * regretMatrix D Ko (a • K₁ + b • K₂)).trace =
      a * a * (M * (Aᵀ * D * A)).trace + 2 * (a * b) * (M * (Aᵀ * D * B)).trace +
        b * b * (M * (Bᵀ * D * B)).trace := by
    rw [regretMatrix_def, hcomb, Matrix.transpose_add, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul, hcross]; ring
  have hRHS_diff : (M * ((K₁ - K₂)ᵀ * D * (K₁ - K₂))).trace =
      (M * (Aᵀ * D * A)).trace - 2 * (M * (Aᵀ * D * B)).trace + (M * (Bᵀ * D * B)).trace := by
    rw [← hdiff, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    simp only [Matrix.sub_mul]
    simp only [Matrix.mul_sub, Matrix.trace_sub, hcross]; ring
  rw [hLHS, hRHS_diff, ha2, hb2]; simp only [regretMatrix_def, A, B]; ring

private noncomputable def symPart {n : Type*} (M : Matrix n n ℝ) : Matrix n n ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

private lemma isSymm_symPart {n : Type*} (M : Matrix n n ℝ) : (symPart M).IsSymm := by
  ext i j; simp [symPart]; ring

private lemma trace_symPart_mul_of_isSymm {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    {C : Matrix n n ℝ} (hC : C.IsSymm) : (symPart M * C).trace = (M * C).trace := by
  have ht : (Mᵀ * C).trace = (M * C).trace := by
    calc (Mᵀ * C).trace = ((Mᵀ * C)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (C * M).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, hC.eq]
      _ = (M * C).trace := Matrix.trace_mul_comm _ _
  simp only [symPart, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add,
    smul_eq_mul, ht]; ring

private def toMat {m n : Type*}
    (v : EuclideanSpace ℝ (m × n)) : Matrix m n ℝ := Matrix.of fun i j ↦ v.ofLp (i, j)

private def ofMat {m n : Type*}
    (K : Matrix m n ℝ) : EuclideanSpace ℝ (m × n) := WithLp.toLp 2 fun p ↦ K p.1 p.2

private lemma toMat_ofMat {m n : Type*} (K : Matrix m n ℝ) :
    toMat (ofMat K) = K := rfl

private lemma inner_ofMat {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    ⟪ofMat A, ofMat B⟫_ℝ = (Aᵀ * B).trace := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ofMat, Fintype.sum_prod_type,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma col_quad_eq_diag {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (D : Matrix m m ℝ) (i : n) :
    (Aᵀ * D * A) i i =
      (WithLp.toLp 2 fun k : m ↦ A k i).ofLp ⬝ᵥ
        (D *ᵥ (WithLp.toLp 2 fun k : m ↦ A k i).ofLp) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

private lemma trace_quad_bounds_of_symm {m n : Type*} [Fintype m] [Fintype n]
    {D : Matrix m m ℝ} (hD : D.PosDef) {M : Matrix n n ℝ} (hM : M.IsSymm)
    {α β c : ℝ} (hα : 0 ≤ α) (hc : 0 < c)
    (hc_bound : ∀ u : EuclideanSpace ℝ m, c * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (D *ᵥ u.ofLp))
    (hquad : ∀ x : EuclideanSpace ℝ n,
      α * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) ∧ x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) ≤ β * ‖x‖ ^ 2)
    (H : Matrix m n ℝ) :
    (α * c) * ‖ofMat H‖ ^ 2 ≤ (M * (Hᵀ * D * H)).trace ∧
      (M * (Hᵀ * D * H)).trace ≤ β * (Hᵀ * D * H).trace := by
  classical
  let hH := Matrix.isHermitian_iff_isSymm.mpr hM
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  let d : n → ℝ := hH.eigenvalues
  have hUl : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hH.eigenvectorUnitary.2
  have hUr : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff n ℝ).mp hH.eigenvectorUnitary.2
  have hd (i : n) : α ≤ d i ∧ d i ≤ β := by
    let ui : EuclideanSpace ℝ n := WithLp.toLp 2 fun k ↦ U k i
    have hui_norm : ‖ui‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : (Uᵀ * U) i i = 1 := by rw [hUl, Matrix.one_apply_eq]
      simpa [ui, Real.norm_eq_abs, sq_abs, sq, Matrix.mul_apply] using h1
    have hui_quad : ui.ofLp ⬝ᵥ (M *ᵥ ui.ofLp) = d i := by
      have hdiag_eq : Uᵀ * M * U = Matrix.diagonal d := by
        rw [isHermitian_eq_eigenvectorUnitary_conj hH]
        dsimp only [U, d]; simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᵀ, hUl, Matrix.one_mul, Matrix.mul_one]
      have h1 : (Uᵀ * M * U) i i = d i := by rw [hdiag_eq, Matrix.diagonal_apply_eq]
      rw [← h1]
      simp only [ui, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    obtain ⟨hlo, hhi⟩ := hquad ui; rw [hui_norm, mul_one, hui_quad] at hlo hhi; exact ⟨hlo, hhi⟩
  have htr : (M * (Hᵀ * D * H)).trace = ∑ i : n, d i * ((H * U)ᵀ * D * (H * U)) i i := by
    calc (M * (Hᵀ * D * H)).trace
        = ((U * Matrix.diagonal d * Uᵀ) * (Hᵀ * D * H)).trace := by
          rw [isHermitian_eq_eigenvectorUnitary_conj hH]
      _ = ((Hᵀ * D * H) * (U * Matrix.diagonal d * Uᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (Uᵀ * ((Hᵀ * D * H) * (U * Matrix.diagonal d))).trace := by
          simpa only [← Matrix.mul_assoc] using
            Matrix.trace_mul_comm ((Hᵀ * D * H) * U * Matrix.diagonal d) Uᵀ
      _ = (((H * U)ᵀ * D * (H * U)) * Matrix.diagonal d).trace := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ∑ i : n, d i * ((H * U)ᵀ * D * (H * U)) i i := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal, mul_comm]
  have hcol_quad (i : n) :
      c * ‖WithLp.toLp 2 (fun k : m ↦ (H * U) k i)‖ ^ 2 ≤ ((H * U)ᵀ * D * (H * U)) i i ∧
        0 ≤ ((H * U)ᵀ * D * (H * U)) i i := by
    let vi : EuclideanSpace ℝ m := WithLp.toLp 2 fun k : m ↦ (H * U) k i
    rw [col_quad_eq_diag (H * U) D i]
    exact ⟨hc_bound vi, hD.posSemidef.dotProduct_mulVec_nonneg vi.ofLp⟩
  have hsum_HU : (∑ i : n, ((H * U)ᵀ * D * (H * U)) i i) = (Hᵀ * D * H).trace := by
    calc (∑ i : n, ((H * U)ᵀ * D * (H * U)) i i)
        = (Uᵀ * (Hᵀ * D * H) * U).trace := by
          simp only [Matrix.trace, Matrix.diag, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((Hᵀ * D * H * U) * Uᵀ).trace := by
          simpa only [← Matrix.mul_assoc] using Matrix.trace_mul_comm Uᵀ (Hᵀ * D * H * U)
      _ = (Hᵀ * D * H).trace := by rw [Matrix.mul_assoc (Hᵀ * D * H) U Uᵀ, hUr, Matrix.mul_one]
  have hnorm_HU : (∑ i : n, ‖WithLp.toLp 2 (fun k : m ↦ (H * U) k i)‖ ^ 2) = ‖ofMat H‖ ^ 2 := by
    have h1 : (∑ i : n, ‖WithLp.toLp 2 (fun k : m ↦ (H * U) k i)‖ ^ 2) =
        ((H * U)ᵀ * (H * U)).trace := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Matrix.trace,
        Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      simp only [sq]
    rw [h1]
    calc ((H * U)ᵀ * (H * U)).trace
        = (Uᵀ * (Hᵀ * H * U)).trace := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = ((Hᵀ * H * U) * Uᵀ).trace := Matrix.trace_mul_comm _ _
      _ = (Hᵀ * H).trace := by rw [Matrix.mul_assoc (Hᵀ * H) U Uᵀ, hUr, Matrix.mul_one]
      _ = ‖ofMat H‖ ^ 2 := by
          simp only [ofMat, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Real.norm_eq_abs,
            sq_abs, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
          simp only [sq]; rw [Finset.sum_comm]
  rw [htr]; refine ⟨?_, ?_⟩
  · calc (α * c) * ‖ofMat H‖ ^ 2
        = ∑ i : n, α * (c * ‖WithLp.toLp 2 (fun k : m ↦ (H * U) k i)‖ ^ 2) := by
          rw [← hnorm_HU, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : n, d i * ((H * U)ᵀ * D * (H * U)) i i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul (hd i).1 (hcol_quad i).1 (by positivity) (hα.trans (hd i).1)
  · calc (∑ i : n, d i * ((H * U)ᵀ * D * (H * U)) i i)
        ≤ ∑ i : n, β * ((H * U)ᵀ * D * (H * U)) i i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hd i).2 (hcol_quad i).2
      _ = β * (Hᵀ * D * H).trace := by rw [← Finset.mul_sum, hsum_HU]

private lemma abs_dotProduct_mulVec_le_frobenius {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    open scoped Matrix.Norms.Frobenius in
    |x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)| ≤ (Fintype.card n : ℝ) ^ 2 * ‖A‖ * ‖x‖ ^ 2 := by
  open scoped Matrix.Norms.Frobenius in
  have hcoord (i : n) : |x.ofLp i| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  calc |x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)|
      = |∑ i : n, ∑ j : n, x.ofLp i * A i j * x.ofLp j| := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    _ ≤ ∑ _i : n, ∑ _j : n, ‖A‖ * ‖x‖ ^ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul, abs_mul]
        have h1 : |x.ofLp i| * |x.ofLp j| ≤ ‖x‖ ^ 2 := by
          rw [sq]; exact mul_le_mul (hcoord i) (hcoord j) (abs_nonneg _) (norm_nonneg _)
        have h2 : |x.ofLp i| * |A i j| * |x.ofLp j| = |A i j| * (|x.ofLp i| * |x.ofLp j|) := by ring
        rw [h2]; exact mul_le_mul (abs_entry_le_frobenius A i j) h1 (by positivity) (norm_nonneg A)
    _ = (Fintype.card n : ℝ) ^ 2 * ‖A‖ * ‖x‖ ^ 2 := by simp [sq]; ring

end Helpers

/-! ### Part 1: Dual Feasible Set, Lagrangian, Dual Function, and Strong Duality -/

section DualReformulation

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Dual feasible set `𝒞 = {Λ₁ ⪰ 0 : ‖Λ₁‖₁ ≤ r₁} × {Λ₂ ⪰ 0 : ‖Λ₂ - SHat‖_p ≤ r₂}`
(`Computation.tex` Section 4.1, line 11). -/
@[expose] def dualFeasibleSet [DecidableEq n] (SHat : Matrix n n ℝ) (p : ℝ≥0∞) (r₁ r₂ : ℝ) :
    Set (Matrix n n ℝ × Matrix n n ℝ) :=
  Matrix.psdSchattenBall 1 r₁ ×ˢ Matrix.shiftedPsdSchattenBall SHat p r₂

theorem dualFeasibleSet_def [DecidableEq n] (SHat : Matrix n n ℝ) (p : ℝ≥0∞) (r₁ r₂ : ℝ) :
    dualFeasibleSet SHat p r₁ r₂ =
      Matrix.psdSchattenBall 1 r₁ ×ˢ Matrix.shiftedPsdSchattenBall SHat p r₂ := rfl

@[simp, grind =]
theorem mem_dualFeasibleSet_iff [DecidableEq n] {SHat : Matrix n n ℝ} {p : ℝ≥0∞} {r₁ r₂ : ℝ}
    {Λ : Matrix n n ℝ × Matrix n n ℝ} :
    Λ ∈ dualFeasibleSet SHat p r₁ r₂ ↔
      Λ.1 ∈ Matrix.psdSchattenBall 1 r₁ ∧
        Λ.2 ∈ Matrix.shiftedPsdSchattenBall SHat p r₂ := Iff.rfl

/-- Nonemptiness of `dualFeasibleSet SHat p r₁ r₂` when `SHat.PosSemidef`, `0 ≤ r₁`, `0 ≤ r₂`. -/
theorem dualFeasibleSet_nonempty [DecidableEq n] {SHat : Matrix n n ℝ} (hSHat : SHat.PosSemidef)
    (p : ℝ≥0∞) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    (dualFeasibleSet SHat p r₁ r₂).Nonempty :=
  (Matrix.psdSchattenBall_nonempty 1 hr₁).prod
    (Matrix.shiftedPsdSchattenBall_nonempty hSHat p hr₂)

/-- Closedness of `dualFeasibleSet SHat p r₁ r₂` for `1 ≤ p`. -/
theorem isClosed_dualFeasibleSet [DecidableEq n] (SHat : Matrix n n ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (r₁ r₂ : ℝ) :
    IsClosed (dualFeasibleSet SHat p r₁ r₂) :=
  (Matrix.isClosed_psdSchattenBall le_rfl r₁).prod
    (Matrix.isClosed_shiftedPsdSchattenBall SHat hp r₂)

/-- Compactness of `dualFeasibleSet SHat p r₁ r₂` for `1 ≤ p`. -/
theorem isCompact_dualFeasibleSet [DecidableEq n] (SHat : Matrix n n ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (r₁ r₂ : ℝ) :
    IsCompact (dualFeasibleSet SHat p r₁ r₂) :=
  (Matrix.isCompact_psdSchattenBall le_rfl r₁).prod
    (Matrix.isCompact_shiftedPsdSchattenBall SHat hp r₂)

/-- Convexity of `dualFeasibleSet SHat p r₁ r₂` for `1 ≤ p`. -/
theorem convex_dualFeasibleSet [DecidableEq n] (SHat : Matrix n n ℝ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (r₁ r₂ : ℝ) :
    Convex ℝ (dualFeasibleSet SHat p r₁ r₂) :=
  (Matrix.convex_psdSchattenBall le_rfl r₁).prod
    (Matrix.convex_shiftedPsdSchattenBall SHat hp r₂)

/-- Lagrangian `Tr(G(K)ᵀ Λ) = Tr((Λ₁ + Λ₂) C(K))` (`Computation.tex` line 12). -/
@[expose] def dualLagrangeFn (D : Matrix m m ℝ) (Ko : Matrix m n ℝ)
    (Λ : Matrix n n ℝ × Matrix n n ℝ) (K : Matrix m n ℝ) : ℝ :=
  ((Λ.1 + Λ.2) * regretMatrix D Ko K).trace

theorem dualLagrangeFn_def (D : Matrix m m ℝ) (Ko : Matrix m n ℝ)
    (Λ : Matrix n n ℝ × Matrix n n ℝ) (K : Matrix m n ℝ) :
    dualLagrangeFn D Ko Λ K = ((Λ.1 + Λ.2) * regretMatrix D Ko K).trace := rfl

/-- Dual objective `g(Λ) = inf_{K ∈ L} Tr((Λ₁ + Λ₂) C(K))` (`Computation.tex`, eq. (17)). -/
@[expose] noncomputable def dualObj (D : Matrix m m ℝ) (Ko : Matrix m n ℝ)
    (L : Submodule ℝ (Matrix m n ℝ)) (Λ : Matrix n n ℝ × Matrix n n ℝ) : ℝ :=
  sInf ((dualLagrangeFn D Ko Λ) '' (L : Set (Matrix m n ℝ)))

theorem dualObj_def (D : Matrix m m ℝ) (Ko : Matrix m n ℝ)
    (L : Submodule ℝ (Matrix m n ℝ)) (Λ : Matrix n n ℝ × Matrix n n ℝ) :
    dualObj D Ko L Λ = sInf ((dualLagrangeFn D Ko Λ) '' (L : Set (Matrix m n ℝ))) := rfl

/-- Dual minimizer set `𝒦⋆(Λ) = argmin_{K ∈ L} Tr((Λ₁ + Λ₂) C(K))`
(`Computation.tex` line 28). -/
@[expose] def dualMinimizerSet (D : Matrix m m ℝ) (Ko : Matrix m n ℝ)
    (L : Submodule ℝ (Matrix m n ℝ)) (Λ : Matrix n n ℝ × Matrix n n ℝ) :
    Set (Matrix m n ℝ) :=
  {K | K ∈ L ∧ IsMinOn (dualLagrangeFn D Ko Λ) (L : Set (Matrix m n ℝ)) K}

theorem dualMinimizerSet_def (D : Matrix m m ℝ) (Ko : Matrix m n ℝ)
    (L : Submodule ℝ (Matrix m n ℝ)) (Λ : Matrix n n ℝ × Matrix n n ℝ) :
    dualMinimizerSet D Ko L Λ =
      {K | K ∈ L ∧ IsMinOn (dualLagrangeFn D Ko Λ) (L : Set (Matrix m n ℝ)) K} := rfl

@[simp, grind =]
theorem mem_dualMinimizerSet_iff {D : Matrix m m ℝ} {Ko : Matrix m n ℝ}
    {L : Submodule ℝ (Matrix m n ℝ)} {Λ : Matrix n n ℝ × Matrix n n ℝ} {K : Matrix m n ℝ} :
    K ∈ dualMinimizerSet D Ko L Λ ↔
      K ∈ L ∧ IsMinOn (dualLagrangeFn D Ko Λ) (L : Set (Matrix m n ℝ)) K := Iff.rfl

private lemma dualLagrangeFn_nonneg {D : Matrix m m ℝ} (hD : D.PosDef) (Ko : Matrix m n ℝ)
    {Λ : Matrix n n ℝ × Matrix n n ℝ} (hΛ : (Λ.1 + Λ.2).PosSemidef) (K : Matrix m n ℝ) :
    0 ≤ dualLagrangeFn D Ko Λ K :=
  posSemidef_trace_mul_nonneg hΛ (posSemidef_regretMatrix_of_posDef hD Ko K)

private lemma bddBelow_dualLagrangeFn_image {D : Matrix m m ℝ} (hD : D.PosDef) (Ko : Matrix m n ℝ)
    (L : Submodule ℝ (Matrix m n ℝ)) {Λ : Matrix n n ℝ × Matrix n n ℝ}
    (hΛ : (Λ.1 + Λ.2).PosSemidef) :
    BddBelow ((dualLagrangeFn D Ko Λ) '' (L : Set (Matrix m n ℝ))) :=
  ⟨0, by rintro _ ⟨K, _, rfl⟩; exact dualLagrangeFn_nonneg hD Ko hΛ K⟩

private lemma continuous_dualLagrangeFn_right (D : Matrix m m ℝ) (Ko : Matrix m n ℝ)
    (Λ : Matrix n n ℝ × Matrix n n ℝ) :
    Continuous (fun K : Matrix m n ℝ ↦ dualLagrangeFn D Ko Λ K) := by
  have htr : Continuous (fun M : Matrix n n ℝ ↦ ((Λ.1 + Λ.2) * M).trace) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]; fun_prop
  exact htr.comp (continuous_regretMatrix D Ko)

private lemma continuous_dualLagrangeFn_left (D : Matrix m m ℝ) (Ko : Matrix m n ℝ)
    (K : Matrix m n ℝ) :
    Continuous (fun Λ : Matrix n n ℝ × Matrix n n ℝ ↦ dualLagrangeFn D Ko Λ K) := by
  simp only [dualLagrangeFn_def, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply]
  fun_prop

private lemma convexOn_dualLagrangeFn_right {D : Matrix m m ℝ} (hD : D.PosDef) (Ko : Matrix m n ℝ)
    {Λ : Matrix n n ℝ × Matrix n n ℝ} (hΛ : (Λ.1 + Λ.2).PosSemidef) :
    ConvexOn ℝ Set.univ (fun K : Matrix m n ℝ ↦ dualLagrangeFn D Ko Λ K) := by
  classical
  refine ⟨convex_univ, fun K₁ _ K₂ _ a b ha hb hab ↦ ?_⟩
  have hM : (Λ.1 + Λ.2).IsSymm := Matrix.isHermitian_iff_isSymm.mp hΛ.isHermitian
  have hDs : D.IsSymm := Matrix.isHermitian_iff_isSymm.mp hD.isHermitian
  simp only [dualLagrangeFn_def, smul_eq_mul]
  rw [trace_quad_convex_comb hDs hM Ko K₁ K₂ hab]
  have hnn : 0 ≤ a * b * ((Λ.1 + Λ.2) * ((K₁ - K₂)ᵀ * D * (K₁ - K₂))).trace :=
    mul_nonneg (mul_nonneg ha hb)
      (posSemidef_trace_mul_nonneg hΛ (posSemidef_regretMatrix_of_posDef hD K₂ K₁))
  linarith

private lemma concaveOn_dualLagrangeFn_left (D : Matrix m m ℝ) (Ko : Matrix m n ℝ)
    (K : Matrix m n ℝ) :
    ConcaveOn ℝ Set.univ (fun Λ : Matrix n n ℝ × Matrix n n ℝ ↦ dualLagrangeFn D Ko Λ K) := by
  refine ⟨convex_univ, fun Λ₁ _ Λ₂ _ a b _ _ _ ↦ ?_⟩
  have hlin : dualLagrangeFn D Ko (a • Λ₁ + b • Λ₂) K =
      a * dualLagrangeFn D Ko Λ₁ K + b * dualLagrangeFn D Ko Λ₂ K := by
    simp only [dualLagrangeFn_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      ← add_add_add_comm, ← smul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
  exact le_of_eq hlin.symm

/-- **Saddle representation of the primal regularized objective** (`Computation.tex` line 12):
`f(K) = sup_{Λ ∈ 𝒞} Tr((Λ₁ + Λ₂) C(K))`. -/
theorem primalRegularizedObj_eq_sSup_dualLagrangeFn [DecidableEq n] [DecidableEq m]
    {F : Matrix n m ℝ} {G : Matrix n n ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) {SHat : Matrix n n ℝ} (hSHat : SHat.PosSemidef)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (K : Matrix m n ℝ) :
    primalRegularizedObj F G Q R SHat q r₁ r₂ K =
      sSup ((fun Λ ↦ dualLagrangeFn (regretWeight F Q R) (noncausalGain F G Q R) Λ K) ''
        dualFeasibleSet SHat p r₁ r₂) := by
  let C := regretMatrix (regretWeight F Q R) (noncausalGain F G Q R) K
  have hC : C.PosSemidef :=
    posSemidef_regretMatrix_of_posDef (posDef_regretWeight F hQ hR) _ K
  obtain ⟨⟨Λ₁Star, hΛ₁Star_mem, hΛ₁Star_val⟩, hΛ₁_ub⟩ :=
    Matrix.isGreatest_trace_mul_psdNuclearBall hC hr₁
  obtain ⟨⟨Λ₂Star, hΛ₂Star_mem, hΛ₂Star_val⟩, hΛ₂_ub⟩ :=
    Matrix.isGreatest_trace_mul_shiftedPsdSchattenBall hSHat hC hpq hr₂
  dsimp only at hΛ₁Star_val hΛ₂Star_val
  symm
  refine IsGreatest.csSup_eq ⟨⟨(Λ₁Star, Λ₂Star), ⟨hΛ₁Star_mem, hΛ₂Star_mem⟩, ?_⟩, ?_⟩
  · dsimp only [dualLagrangeFn, C]
    rw [Matrix.add_mul, Matrix.trace_add, hΛ₁Star_val, hΛ₂Star_val, primalRegularizedObj_def]; ring
  · rintro _ ⟨Λ, ⟨hΛ₁, hΛ₂⟩, rfl⟩
    dsimp only [dualLagrangeFn, C]
    rw [Matrix.add_mul, Matrix.trace_add, primalRegularizedObj_def]
    have h1 := hΛ₁_ub ⟨Λ.1, hΛ₁, rfl⟩; have h2 := hΛ₂_ub ⟨Λ.2, hΛ₂, rfl⟩
    dsimp only at h1 h2; linarith

/-- **Weak duality**: `g(Λ) ≤ f(K)` for all `K ∈ L` and `Λ ∈ 𝒞`. -/
theorem weakDuality_dualObj_le_primalRegularizedObj [DecidableEq n] [DecidableEq m]
    {F : Matrix n m ℝ} {G : Matrix n n ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) {SHat : Matrix n n ℝ} (hSHat : SHat.PosSemidef)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    {L : Submodule ℝ (Matrix m n ℝ)} {K : Matrix m n ℝ} (hK : K ∈ L)
    {Λ : Matrix n n ℝ × Matrix n n ℝ} (hΛ : Λ ∈ dualFeasibleSet SHat p r₁ r₂) :
    dualObj (regretWeight F Q R) (noncausalGain F G Q R) L Λ ≤
      primalRegularizedObj F G Q R SHat q r₁ r₂ K := by
  have hD := posDef_regretWeight F hQ hR
  have hbdd := bddBelow_dualLagrangeFn_image hD (noncausalGain F G Q R) L (hΛ.1.1.add hΛ.2.1)
  have hle_lag : dualObj (regretWeight F Q R) (noncausalGain F G Q R) L Λ ≤
      dualLagrangeFn (regretWeight F Q R) (noncausalGain F G Q R) Λ K :=
    csInf_le hbdd ⟨K, hK, rfl⟩
  rw [primalRegularizedObj_eq_sSup_dualLagrangeFn hQ hR hSHat hpq hr₁ hr₂ K]
  have hbdd_above := (isCompact_dualFeasibleSet SHat hpq.one_le r₁ r₂).bddAbove_image
    (continuous_dualLagrangeFn_left (regretWeight F Q R) (noncausalGain F G Q R) K).continuousOn
  exact hle_lag.trans (le_csSup hbdd_above ⟨Λ, hΛ, rfl⟩)

/-- **Strong duality and primal-dual saddle value attainment** (`Computation.tex`, eq. (14)):
`inf_{K ∈ L} f(K) = sup_{Λ ∈ 𝒞} g(Λ)` and both extrema are attained. -/
theorem exists_primal_dual_saddle_value [DecidableEq n] [DecidableEq m]
    {F : Matrix n m ℝ} {G : Matrix n n ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) {SHat : Matrix n n ℝ} (hSHat : SHat.PosSemidef)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (L : Submodule ℝ (Matrix m n ℝ)) :
    ∃ KStar ∈ L, ∃ ΛStar ∈ dualFeasibleSet SHat p r₁ r₂,
      IsMinOn (primalRegularizedObj F G Q R SHat q r₁ r₂) L KStar ∧
        IsMaxOn (dualObj (regretWeight F Q R) (noncausalGain F G Q R) L)
          (dualFeasibleSet SHat p r₁ r₂) ΛStar ∧
        primalRegularizedObj F G Q R SHat q r₁ r₂ KStar =
          dualObj (regretWeight F Q R) (noncausalGain F G Q R) L ΛStar := by
  let D := regretWeight F Q R
  let Ko := noncausalGain F G Q R
  let 𝒞 := dualFeasibleSet SHat p r₁ r₂
  let L_set := (L : Set (Matrix m n ℝ))
  let Φ : Matrix m n ℝ → Matrix n n ℝ × Matrix n n ℝ → ℝ := fun K Λ ↦ dualLagrangeFn D Ko Λ K
  have hD : D.PosDef := posDef_regretWeight F hQ hR
  obtain ⟨KStar, hKStar_mem, hKStar_min⟩ :=
    exists_isMinOn_primalRegularizedObj (F := F) (G := G) hQ hR hSHat hpq.symm.one_le hr₁ hr₂ L
  obtain ⟨ΛStar, hΛStar_mem, hΛStar_eq, _⟩ :=
    Optimization.exists_sInf_eq_minimaxValue_of_quasiconvexOn
      (X := L_set) (Y := 𝒞) (L := Φ)
      ⟨0, L.zero_mem⟩
      (dualFeasibleSet_nonempty hSHat p hr₁ hr₂)
      (isCompact_dualFeasibleSet SHat hpq.one_le r₁ r₂)
      (fun Λ hΛ ↦ bddBelow_dualLagrangeFn_image hD Ko L (hΛ.1.1.add hΛ.2.1))
      (fun Λ _ ↦ (continuous_dualLagrangeFn_right D Ko Λ).continuousOn.lowerSemicontinuousOn)
      (fun Λ hΛ r x hx y hy a b ha hb hab ↦
        ⟨L.convex hx.1 hy.1 ha hb hab,
          ((convexOn_dualLagrangeFn_right hD Ko (hΛ.1.1.add hΛ.2.1)).quasiconvexOn r
            ⟨trivial, hx.2⟩ ⟨trivial, hy.2⟩ ha hb hab).2⟩)
      (fun K _ ↦ (continuous_dualLagrangeFn_left D Ko K).continuousOn.upperSemicontinuousOn)
      (fun K _ r x hx y hy a b ha hb hab ↦
        ⟨(convex_dualFeasibleSet SHat hpq.one_le r₁ r₂) hx.1 hy.1 ha hb hab,
          ((concaveOn_dualLagrangeFn_left D Ko K).quasiconcaveOn r
            ⟨trivial, hx.2⟩ ⟨trivial, hy.2⟩ ha hb hab).2⟩)
  have hminimax_eq_primal : GameTheory.minimaxValue L_set 𝒞 Φ =
      primalRegularizedObj F G Q R SHat q r₁ r₂ KStar := by
    have hfun : ((fun K ↦ sSup ((fun Λ ↦ Φ K Λ) '' 𝒞)) '' L_set) =
        ((primalRegularizedObj F G Q R SHat q r₁ r₂) '' L_set) := by
      ext y; dsimp only [Φ, 𝒞, D, Ko]; constructor
      · rintro ⟨K, hK, rfl⟩
        exact ⟨K, hK, primalRegularizedObj_eq_sSup_dualLagrangeFn
          (F := F) (G := G) hQ hR hSHat hpq hr₁ hr₂ K⟩
      · rintro ⟨K, hK, rfl⟩
        exact ⟨K, hK, (primalRegularizedObj_eq_sSup_dualLagrangeFn
          (F := F) (G := G) hQ hR hSHat hpq hr₁ hr₂ K).symm⟩
    rw [GameTheory.minimaxValue_def, hfun]
    exact IsLeast.csInf_eq ⟨⟨KStar, hKStar_mem, rfl⟩,
      by rintro _ ⟨K, hK, rfl⟩; exact hKStar_min hK⟩
  have hval_eq : primalRegularizedObj F G Q R SHat q r₁ r₂ KStar = dualObj D Ko L ΛStar := by
    rw [← hminimax_eq_primal, ← hΛStar_eq]; rfl
  refine ⟨KStar, hKStar_mem, ΛStar, hΛStar_mem, hKStar_min, ?_, hval_eq⟩
  intro Λ hΛ
  change dualObj D Ko L Λ ≤ dualObj D Ko L ΛStar
  rw [← hval_eq]
  exact weakDuality_dualObj_le_primalRegularizedObj hQ hR hSHat hpq hr₁ hr₂ hKStar_mem hΛ

/-- **Minimax dual reformulation** (`Computation.tex`, eq. (14)):
`inf_{K ∈ L} f(K) = sup_{Λ ∈ 𝒞} g(Λ)`. -/
theorem minimax_primal_eq_maximin_dual [DecidableEq n] [DecidableEq m]
    {F : Matrix n m ℝ} {G : Matrix n n ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) {SHat : Matrix n n ℝ} (hSHat : SHat.PosSemidef)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (L : Submodule ℝ (Matrix m n ℝ)) :
    sInf ((primalRegularizedObj F G Q R SHat q r₁ r₂) '' (L : Set (Matrix m n ℝ))) =
      sSup ((dualObj (regretWeight F Q R) (noncausalGain F G Q R) L) ''
        dualFeasibleSet SHat p r₁ r₂) := by
  obtain ⟨KStar, hKStar_mem, ΛStar, hΛStar_mem, hKStar_min, hΛStar_max, hval⟩ :=
    exists_primal_dual_saddle_value hQ hR hSHat hpq hr₁ hr₂ L
  have h1 : sInf ((primalRegularizedObj F G Q R SHat q r₁ r₂) '' (L : Set (Matrix m n ℝ))) =
      primalRegularizedObj F G Q R SHat q r₁ r₂ KStar :=
    IsLeast.csInf_eq ⟨⟨KStar, hKStar_mem, rfl⟩,
      by rintro _ ⟨K, hK, rfl⟩; exact hKStar_min hK⟩
  have h2 : sSup ((dualObj (regretWeight F Q R) (noncausalGain F G Q R) L) ''
      dualFeasibleSet SHat p r₁ r₂) =
      dualObj (regretWeight F Q R) (noncausalGain F G Q R) L ΛStar :=
    IsGreatest.csSup_eq ⟨⟨ΛStar, hΛStar_mem, rfl⟩,
      by rintro _ ⟨Λ, hΛ, rfl⟩; exact hΛStar_max hΛ⟩
  rw [h1, h2, hval]

end DualReformulation

/-! ### Part 2: Theorem 3 — Concavity, Superdifferential, and Fréchet Differentiability -/

section DualProperties

variable {n m : Type*} [Fintype n] [Fintype m]

/-- **Theorem 3(i) (`cor:max_sigma`)**: the dual objective `g` is concave on
`{Λ | Λ.1.PosSemidef ∧ Λ.2.PosSemidef}`. -/
theorem concaveOn_dualObj {D : Matrix m m ℝ} (hD : D.PosDef)
    (Ko : Matrix m n ℝ) (L : Submodule ℝ (Matrix m n ℝ)) :
    ConcaveOn ℝ {Λ : Matrix n n ℝ × Matrix n n ℝ | Λ.1.PosSemidef ∧ Λ.2.PosSemidef}
      (dualObj D Ko L) := by
  refine ⟨fun Λ₁ ⟨h1a, h1b⟩ Λ₂ ⟨h2a, h2b⟩ a b ha hb _ ↦
    ⟨(h1a.smul ha).add (h2a.smul hb), (h1b.smul ha).add (h2b.smul hb)⟩, ?_⟩
  intro Λ₁ ⟨h1a, h1b⟩ Λ₂ ⟨h2a, h2b⟩ a b ha hb _
  have hbdd1 := bddBelow_dualLagrangeFn_image hD Ko L (h1a.add h1b)
  have hbdd2 := bddBelow_dualLagrangeFn_image hD Ko L (h2a.add h2b)
  refine le_csInf ⟨dualLagrangeFn D Ko (a • Λ₁ + b • Λ₂) 0, ⟨0, L.zero_mem, rfl⟩⟩ ?_
  rintro _ ⟨K, hK, rfl⟩
  have hlin : dualLagrangeFn D Ko (a • Λ₁ + b • Λ₂) K =
      a * dualLagrangeFn D Ko Λ₁ K + b * dualLagrangeFn D Ko Λ₂ K := by
    simp only [dualLagrangeFn_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      ← add_add_add_comm, ← smul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
  rw [hlin]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (csInf_le hbdd1 ⟨K, hK, rfl⟩) ha)
    (mul_le_mul_of_nonneg_left (csInf_le hbdd2 ⟨K, hK, rfl⟩) hb)

private lemma nonempty_dualMinimizerSet_of_posSemidef_add {D : Matrix m m ℝ} (hD : D.PosDef)
    (Ko : Matrix m n ℝ) (L : Submodule ℝ (Matrix m n ℝ))
    {Λ : Matrix n n ℝ × Matrix n n ℝ} (hΛ : (Λ.1 + Λ.2).PosSemidef) :
    (dualMinimizerSet D Ko L Λ).Nonempty := by
  obtain ⟨S, hSt, hSS⟩ := psd_sqrt_factor hΛ
  let Φ : L →ₗ[ℝ] Matrix m n ℝ :=
    { toFun := fun K ↦ (K : Matrix m n ℝ) * S
      map_add' := fun K₁ K₂ ↦ Matrix.add_mul _ _ _
      map_smul' := fun c K ↦ Matrix.smul_mul _ _ _ }
  obtain ⟨XStar, ⟨KStar, rfl⟩, hXStar_min⟩ :=
    exists_isMinOn_trace_quad_submodule hD (Ko * S) (LinearMap.range Φ)
  refine ⟨KStar.1, KStar.2, fun K hK ↦ ?_⟩
  change dualLagrangeFn D Ko Λ KStar.1 ≤ dualLagrangeFn D Ko Λ K
  simp only [dualLagrangeFn_def, ← hSS]
  rw [trace_mul_regretMatrix_eq_sqrt D Ko KStar.1 S hSt,
    trace_mul_regretMatrix_eq_sqrt D Ko K S hSt]
  exact hXStar_min ⟨⟨K, hK⟩, rfl⟩

/-- **Theorem 3(ii), part 1 (`cor:max_sigma`)**: the minimizer set `𝒦⋆(ΛBar)` is nonempty
whenever `ΛBar.1.PosSemidef` and `ΛBar.2.PosSemidef`. -/
theorem nonempty_dualMinimizerSet {D : Matrix m m ℝ} (hD : D.PosDef)
    (Ko : Matrix m n ℝ) (L : Submodule ℝ (Matrix m n ℝ))
    {ΛBar : Matrix n n ℝ × Matrix n n ℝ} (hΛ₁ : ΛBar.1.PosSemidef) (hΛ₂ : ΛBar.2.PosSemidef) :
    (dualMinimizerSet D Ko L ΛBar).Nonempty :=
  nonempty_dualMinimizerSet_of_posSemidef_add hD Ko L (hΛ₁.add hΛ₂)

/-- Dual subgradient map `G(K) = (C(K), C(K))` (`Computation.tex` line 12). -/
@[expose] def dualSubgrad (D : Matrix m m ℝ) (Ko K : Matrix m n ℝ) :
    Matrix n n ℝ × Matrix n n ℝ :=
  (regretMatrix D Ko K, regretMatrix D Ko K)

omit [Fintype n] in
theorem dualSubgrad_def (D : Matrix m m ℝ) (Ko K : Matrix m n ℝ) :
    dualSubgrad D Ko K = (regretMatrix D Ko K, regretMatrix D Ko K) := rfl

/-- Superdifferential `∂g(ΛBar)` of a concave function `g` on `S` (`Computation.tex`, eq. (26)). -/
@[expose] def superdifferentialOn (S : Set (Matrix n n ℝ × Matrix n n ℝ))
    (g : Matrix n n ℝ × Matrix n n ℝ → ℝ) (ΛBar : Matrix n n ℝ × Matrix n n ℝ) :
    Set (Matrix n n ℝ × Matrix n n ℝ) :=
  {G | ∀ Λ ∈ S,
    g Λ ≤ g ΛBar + (G.1 * (Λ.1 - ΛBar.1)).trace + (G.2 * (Λ.2 - ΛBar.2)).trace}

theorem superdifferentialOn_def (S : Set (Matrix n n ℝ × Matrix n n ℝ))
    (g : Matrix n n ℝ × Matrix n n ℝ → ℝ) (ΛBar : Matrix n n ℝ × Matrix n n ℝ) :
    superdifferentialOn S g ΛBar =
      {G | ∀ Λ ∈ S,
        g Λ ≤ g ΛBar + (G.1 * (Λ.1 - ΛBar.1)).trace + (G.2 * (Λ.2 - ΛBar.2)).trace} := rfl

@[simp, grind =]
theorem mem_superdifferentialOn_iff {S : Set (Matrix n n ℝ × Matrix n n ℝ)}
    {g : Matrix n n ℝ × Matrix n n ℝ → ℝ} {ΛBar G : Matrix n n ℝ × Matrix n n ℝ} :
    G ∈ superdifferentialOn S g ΛBar ↔
      ∀ Λ ∈ S,
        g Λ ≤ g ΛBar + (G.1 * (Λ.1 - ΛBar.1)).trace + (G.2 * (Λ.2 - ΛBar.2)).trace := Iff.rfl

private lemma convex_superdifferentialOn (S : Set (Matrix n n ℝ × Matrix n n ℝ))
    (g : Matrix n n ℝ × Matrix n n ℝ → ℝ) (ΛBar : Matrix n n ℝ × Matrix n n ℝ) :
    Convex ℝ (superdifferentialOn S g ΛBar) := by
  intro G₁ hG₁ G₂ hG₂ a b ha hb hab Λ hΛ
  have h1 := hG₁ Λ hΛ; have h2 := hG₂ Λ hΛ
  have hlin1 : ((a • G₁ + b • G₂).1 * (Λ.1 - ΛBar.1)).trace =
      a * (G₁.1 * (Λ.1 - ΛBar.1)).trace + b * (G₂.1 * (Λ.1 - ΛBar.1)).trace := by
    simp only [Prod.fst_add, Prod.smul_fst, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
  have hlin2 : ((a • G₁ + b • G₂).2 * (Λ.2 - ΛBar.2)).trace =
      a * (G₁.2 * (Λ.2 - ΛBar.2)).trace + b * (G₂.2 * (Λ.2 - ΛBar.2)).trace := by
    simp only [Prod.snd_add, Prod.smul_snd, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul]
  rw [hlin1, hlin2]
  have hg_split : g Λ = a * g Λ + b * g Λ := by linear_combination -g Λ * hab
  have hbar_split : g ΛBar = a * g ΛBar + b * g ΛBar := by linear_combination -g ΛBar * hab
  nlinarith

/-- **Theorem 3(ii), part 2 (`cor:max_sigma`, eq. (26))**:
`conv {G(K) | K ∈ 𝒦⋆(ΛBar)} ⊆ ∂g(ΛBar)` over `{Λ | Λ.1.PosSemidef ∧ Λ.2.PosSemidef}`. -/
theorem convexHull_dualSubgrad_subset_superdifferential
    {D : Matrix m m ℝ} (hD : D.PosDef) (Ko : Matrix m n ℝ) (L : Submodule ℝ (Matrix m n ℝ))
    {ΛBar : Matrix n n ℝ × Matrix n n ℝ}
    (_hΛ₁ : ΛBar.1.PosSemidef) (_hΛ₂ : ΛBar.2.PosSemidef) :
    convexHull ℝ (dualSubgrad D Ko '' dualMinimizerSet D Ko L ΛBar) ⊆
      superdifferentialOn {Λ | Λ.1.PosSemidef ∧ Λ.2.PosSemidef} (dualObj D Ko L) ΛBar := by
  refine convexHull_min ?_ (convex_superdifferentialOn _ _ _)
  rintro _ ⟨KBar, ⟨hKBar_mem, hKBar_min⟩, rfl⟩ Λ ⟨hΛ₁', hΛ₂'⟩
  have hbar_eq : dualObj D Ko L ΛBar = dualLagrangeFn D Ko ΛBar KBar :=
    IsLeast.csInf_eq ⟨⟨KBar, hKBar_mem, rfl⟩,
      by rintro _ ⟨K, hK, rfl⟩; exact hKBar_min hK⟩
  have hle : dualObj D Ko L Λ ≤ dualLagrangeFn D Ko Λ KBar :=
    csInf_le (bddBelow_dualLagrangeFn_image hD Ko L (hΛ₁'.add hΛ₂')) ⟨KBar, hKBar_mem, rfl⟩
  have hdiff : dualLagrangeFn D Ko Λ KBar =
      dualLagrangeFn D Ko ΛBar KBar +
        ((dualSubgrad D Ko KBar).1 * (Λ.1 - ΛBar.1)).trace +
        ((dualSubgrad D Ko KBar).2 * (Λ.2 - ΛBar.2)).trace := by
    let C := regretMatrix D Ko KBar
    have hsplit : Λ.1 + Λ.2 = (ΛBar.1 + ΛBar.2) + (Λ.1 - ΛBar.1) + (Λ.2 - ΛBar.2) := by abel
    simp only [dualLagrangeFn_def, dualSubgrad_def]
    rw [hsplit, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_mul_comm (Λ.1 - ΛBar.1) C, Matrix.trace_mul_comm (Λ.2 - ΛBar.2) C]
  linarith

/-- **Theorem 3(iii), uniqueness (`cor:max_sigma`, Step 1)**: when `D.PosDef` and
`(Λ.1 + Λ.2).PosDef`, `dualMinimizerSet D Ko L Λ` is a singleton. -/
theorem existsUnique_dualMinimizer_of_posDef_add
    {D : Matrix m m ℝ} (hD : D.PosDef) (Ko : Matrix m n ℝ) (L : Submodule ℝ (Matrix m n ℝ))
    {Λ : Matrix n n ℝ × Matrix n n ℝ} (hΛ_pos : (Λ.1 + Λ.2).PosDef) :
    ∃! K, K ∈ dualMinimizerSet D Ko L Λ := by
  classical
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨KStar, hKStar⟩ := nonempty_dualMinimizerSet_of_posSemidef_add hD Ko L hΛ_pos.posSemidef
  refine ⟨KStar, hKStar, fun K hK ↦ ?_⟩
  let M := Λ.1 + Λ.2
  have hMs : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hΛ_pos.isHermitian
  have hDs : D.IsSymm := Matrix.isHermitian_iff_isSymm.mp hD.isHermitian
  let KMid := (1 / 2 : ℝ) • K + (1 / 2 : ℝ) • KStar
  have hKMid_mem : KMid ∈ L := L.add_mem (L.smul_mem _ hK.1) (L.smul_mem _ hKStar.1)
  have hmid := trace_quad_convex_comb hDs hMs Ko K KStar (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hle1 : (M * regretMatrix D Ko K).trace ≤ (M * regretMatrix D Ko KMid).trace :=
    hK.2 hKMid_mem
  have hle2 : (M * regretMatrix D Ko KStar).trace ≤ (M * regretMatrix D Ko KMid).trace :=
    hKStar.2 hKMid_mem
  have hquad_le : (M * ((K - KStar)ᵀ * D * (K - KStar))).trace ≤ 0 := by linarith
  obtain ⟨α, hα, hM_bound⟩ := posDef_quad_lower_bound hΛ_pos
  obtain ⟨c, hc, hD_bound⟩ := posDef_quad_lower_bound hD
  have hαc : 0 < α * c := mul_pos hα hc
  have hlb := (trace_quad_bounds_of_symm hD hMs hα.le hc hD_bound
    (fun x ↦ ⟨hM_bound x, (le_abs_self _).trans (abs_dotProduct_mulVec_le_frobenius M x)⟩)
    (K - KStar)).1
  have hnorm0 : ‖ofMat (K - KStar)‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖ofMat (K - KStar)‖]
  have hof0 : ofMat (K - KStar) = 0 :=
    norm_le_zero_iff.mp (by nlinarith [norm_nonneg (ofMat (K - KStar))])
  have hsub0 : K - KStar = 0 := by
    ext i j; exact congr_fun (congr_arg WithLp.ofLp hof0) (i, j)
  exact sub_eq_zero.mp hsub0

/-- Canonical selector for the unique dual minimizer `𝒦⋆(Λ)`. -/
@[expose] noncomputable def uniqueDualMinimizer (D : Matrix m m ℝ) (Ko : Matrix m n ℝ)
    (L : Submodule ℝ (Matrix m n ℝ)) (Λ : Matrix n n ℝ × Matrix n n ℝ) : Matrix m n ℝ := by
  classical
  exact if h : (dualMinimizerSet D Ko L Λ).Nonempty then h.choose else 0

theorem uniqueDualMinimizer_mem {D : Matrix m m ℝ} {Ko : Matrix m n ℝ}
    {L : Submodule ℝ (Matrix m n ℝ)} {Λ : Matrix n n ℝ × Matrix n n ℝ}
    (hne : (dualMinimizerSet D Ko L Λ).Nonempty) :
    uniqueDualMinimizer D Ko L Λ ∈ dualMinimizerSet D Ko L Λ := by
  classical
  have heq : uniqueDualMinimizer D Ko L Λ = hne.choose := by
    dsimp only [uniqueDualMinimizer]
    split_ifs
    rfl
  rw [heq]; exact hne.choose_spec

theorem eq_uniqueDualMinimizer {D : Matrix m m ℝ} (hD : D.PosDef) {Ko : Matrix m n ℝ}
    {L : Submodule ℝ (Matrix m n ℝ)} {Λ : Matrix n n ℝ × Matrix n n ℝ}
    (hΛ_pos : (Λ.1 + Λ.2).PosDef) {K : Matrix m n ℝ} (hK : K ∈ dualMinimizerSet D Ko L Λ) :
    K = uniqueDualMinimizer D Ko L Λ := by
  obtain ⟨KStar, _, huniq⟩ := existsUnique_dualMinimizer_of_posDef_add hD Ko L hΛ_pos
  exact (huniq K hK).trans
    (huniq _ (uniqueDualMinimizer_mem ⟨K, hK⟩)).symm

/-- Fréchet derivative `dΛ ↦ Tr(C(𝒦⋆(ΛBar)) (dΛ₁ + dΛ₂))` of `dualObj D Ko L` at `ΛBar`
(`Appendix.tex` line 123). -/
@[expose] noncomputable def dualGradFDeriv (D : Matrix m m ℝ) (Ko : Matrix m n ℝ)
    (L : Submodule ℝ (Matrix m n ℝ)) (ΛBar : Matrix n n ℝ × Matrix n n ℝ) :
    (Matrix n n ℝ × Matrix n n ℝ) →L[ℝ] ℝ :=
  { toFun := fun dΛ ↦
      (regretMatrix D Ko (uniqueDualMinimizer D Ko L ΛBar) * (dΛ.1 + dΛ.2)).trace
    map_add' := fun dΛ₁ dΛ₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, ← add_add_add_comm, Matrix.mul_add, Matrix.trace_add]
    map_smul' := fun c dΛ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, ← smul_add, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, RingHom.id_apply]
    cont := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply]; fun_prop }

@[simp, grind =]
theorem dualGradFDeriv_apply (D : Matrix m m ℝ) (Ko : Matrix m n ℝ)
    (L : Submodule ℝ (Matrix m n ℝ)) (ΛBar dΛ : Matrix n n ℝ × Matrix n n ℝ) :
    dualGradFDeriv D Ko L ΛBar dΛ =
      (regretMatrix D Ko (uniqueDualMinimizer D Ko L ΛBar) * (dΛ.1 + dΛ.2)).trace := rfl

private lemma hasFDerivAt_neg_dualLagrangeFn_right {D : Matrix m m ℝ} (hD : D.PosDef)
    (Ko : Matrix m n ℝ) (Λ : Matrix n n ℝ × Matrix n n ℝ) (v : EuclideanSpace ℝ (m × n)) :
    let M := symPart (Λ.1 + Λ.2)
    let gy := ofMat ((-2 : ℝ) • (D * (toMat v - Ko) * M))
    HasFDerivAt (fun w : EuclideanSpace ℝ (m × n) ↦ -dualLagrangeFn D Ko Λ (toMat w))
      (innerSL ℝ gy) v := by
  classical
  intro M gy
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hDs : D.IsSymm := Matrix.isHermitian_iff_isSymm.mp hD.isHermitian
  have hMs : M.IsSymm := isSymm_symPart _
  let C_bound : ℝ := ∑ i : n, ∑ j : n, ∑ q : m, ∑ p : m, |M i j| * |D p q|
  have hrem (h : EuclideanSpace ℝ (m × n)) :
      |-dualLagrangeFn D Ko Λ (toMat (v + h)) - (-dualLagrangeFn D Ko Λ (toMat v)) -
        innerSL ℝ gy h| ≤ C_bound * ‖h‖ ^ 2 := by
    let K := toMat v; let H := toMat h
    have hexp : regretMatrix D Ko (K + H) =
        regretMatrix D Ko K + (K - Ko)ᵀ * D * H + Hᵀ * D * (K - Ko) + Hᵀ * D * H := by
      simp only [regretMatrix_def, show K + H - Ko = (K - Ko) + H by abel,
        Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
    have hcross : (M * (Hᵀ * D * (K - Ko))).trace = (M * ((K - Ko)ᵀ * D * H)).trace := by
      calc (M * (Hᵀ * D * (K - Ko))).trace
          = ((M * (Hᵀ * D * (K - Ko)))ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = ((K - Ko)ᵀ * D * H * M).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hDs.eq, hMs.eq,
              Matrix.mul_assoc]
        _ = (M * ((K - Ko)ᵀ * D * H)).trace := Matrix.trace_mul_comm _ _
    have hlin_term : innerSL ℝ gy h = -2 * (M * ((K - Ko)ᵀ * D * H)).trace := by
      rw [innerSL_apply_apply, show h = ofMat H from rfl, inner_ofMat]
      simp only [Matrix.transpose_smul, Matrix.transpose_mul, hDs.eq, hMs.eq,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm M ((K - Ko)ᵀ * (D * H)), Matrix.mul_assoc]
    have hdiff_eq : -dualLagrangeFn D Ko Λ (toMat (v + h)) -
        (-dualLagrangeFn D Ko Λ (toMat v)) - innerSL ℝ gy h = -(M * (Hᵀ * D * H)).trace := by
      rw [show toMat (v + h) = K + H from rfl, dualLagrangeFn_def, dualLagrangeFn_def,
        ← trace_symPart_mul_of_isSymm _ (isSymm_regretMatrix hDs Ko (K + H)),
        ← trace_symPart_mul_of_isSymm _ (isSymm_regretMatrix hDs Ko K)]
      change -(M * regretMatrix D Ko (K + H)).trace -
        (-(M * regretMatrix D Ko K).trace) - innerSL ℝ gy h = _
      rw [hexp, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, hcross, hlin_term]; ring
    rw [hdiff_eq, abs_neg]
    have hcoord (p : m) (q : n) : |H p q| ≤ ‖h‖ := by
      simpa [H, toMat, Real.norm_eq_abs] using PiLp.norm_apply_le h (p, q)
    calc |(M * (Hᵀ * D * H)).trace|
        = |∑ i : n, ∑ j : n, ∑ q : m, ∑ p : m, M i j * ((H p j * D p q) * H q i)| := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
            Finset.mul_sum, Finset.sum_mul]
      _ ≤ ∑ i : n, ∑ j : n, ∑ q : m, ∑ p : m, (|M i j| * |D p q|) * ‖h‖ ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
          rw [abs_mul, abs_mul, abs_mul]
          have h1 : |H p j| * |H q i| ≤ ‖h‖ ^ 2 := by
            rw [sq]; exact mul_le_mul (hcoord p j) (hcoord q i) (abs_nonneg _) (norm_nonneg _)
          have h2 : |M i j| * (|H p j| * |D p q| * |H q i|) =
              (|M i j| * |D p q|) * (|H p j| * |H q i|) := by ring
          rw [h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C_bound * ‖h‖ ^ 2 := by simp only [C_bound, Finset.sum_mul]
  have hO : (fun h : EuclideanSpace ℝ (m × n) ↦
      -dualLagrangeFn D Ko Λ (toMat (v + h)) - (-dualLagrangeFn D Ko Λ (toMat v)) -
        innerSL ℝ gy h) =O[nhds 0] fun h ↦ ‖h‖ ^ 2 :=
    Asymptotics.isBigO_iff.mpr ⟨C_bound, Filter.Eventually.of_forall fun h ↦ by
      simpa [Real.norm_eq_abs, abs_pow] using hrem h⟩
  have hlo : (fun h : EuclideanSpace ℝ (m × n) ↦ ‖h‖ ^ 2) =o[nhds 0] fun h ↦ h :=
    (Asymptotics.isLittleO_norm_right (g' := fun h : EuclideanSpace ℝ (m × n) ↦ h)).mp
      ((Asymptotics.isLittleO_pow_id one_lt_two).comp_tendsto tendsto_norm_zero)
  exact hO.trans_isLittleO hlo

/-- **Theorem 3(iii) (`cor:max_sigma`)**: the dual objective `dualObj D Ko L` is Fréchet
differentiable at every `ΛBar` satisfying `ΛBar.1.PosSemidef`, `ΛBar.2.PosSemidef`, and
`(ΛBar.1 + ΛBar.2).PosDef`, with derivative `dualGradFDeriv D Ko L ΛBar`. -/
theorem hasFDerivAt_dualObj_of_posDef_add
    {D : Matrix m m ℝ} (hD : D.PosDef) (Ko : Matrix m n ℝ) (L : Submodule ℝ (Matrix m n ℝ))
    {ΛBar : Matrix n n ℝ × Matrix n n ℝ}
    (_hΛBar₁ : ΛBar.1.PosSemidef) (_hΛBar₂ : ΛBar.2.PosSemidef)
    (hΛBar_pos : (ΛBar.1 + ΛBar.2).PosDef) :
    HasFDerivAt (dualObj D Ko L) (dualGradFDeriv D Ko L ΛBar) ΛBar := by
  classical
  open scoped Matrix.Norms.Frobenius in
  have hDs : D.IsSymm := Matrix.isHermitian_iff_isSymm.mp hD.isHermitian
  obtain ⟨c, hc, hD_bound⟩ := posDef_quad_lower_bound hD
  obtain ⟨α₀, hα₀, hM₀_lo⟩ := posDef_quad_lower_bound hΛBar_pos
  let M₀ := symPart (ΛBar.1 + ΛBar.2)
  have hM₀_eq : M₀ = ΛBar.1 + ΛBar.2 := by
    ext i j
    have hij : (ΛBar.1 + ΛBar.2) j i = (ΛBar.1 + ΛBar.2) i j := by
      simpa using congr_fun
        (congr_fun (Matrix.isHermitian_iff_isSymm.mp hΛBar_pos.isHermitian) i) j
    change (1 / 2 : ℝ) * ((ΛBar.1 + ΛBar.2) i j + (ΛBar.1 + ΛBar.2) j i) = (ΛBar.1 + ΛBar.2) i j
    rw [hij]; ring
  let N_card : ℝ := (Fintype.card n : ℝ) + 1
  let β₀ : ℝ := N_card ^ 2 * ‖M₀‖ + 1
  let α : ℝ := α₀ / 2; let β : ℝ := β₀ + α₀ / 2
  have hα : 0 < α := half_pos hα₀; have hβ : 0 < β := by positivity
  let δ : ℝ := α / (N_card ^ 2)
  have hδ : 0 < δ := div_pos hα (sq_pos_of_pos (by positivity))
  let N : Set (Matrix n n ℝ × Matrix n n ℝ) := {Λ | ‖symPart (Λ.1 + Λ.2) - M₀‖ < δ}
  have hcont_sym : Continuous (fun Λ : Matrix n n ℝ × Matrix n n ℝ ↦ symPart (Λ.1 + Λ.2) - M₀) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [symPart, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul]; fun_prop
  have hN_nhds : N ∈ nhds ΛBar :=
    (isOpen_lt (continuous_norm.comp hcont_sym) continuous_const).mem_nhds (by simp [M₀, hδ])
  have hquad_N (Λ : Matrix n n ℝ × Matrix n n ℝ) (hΛ : Λ ∈ N) (x : EuclideanSpace ℝ n) :
      α * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (symPart (Λ.1 + Λ.2) *ᵥ x.ofLp) ∧
        x.ofLp ⬝ᵥ (symPart (Λ.1 + Λ.2) *ᵥ x.ofLp) ≤ β * ‖x‖ ^ 2 := by
    have hc_le : (Fintype.card n : ℝ) ^ 2 ≤ N_card ^ 2 := by
      dsimp only [N_card]; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card n)]
    have hpert : |x.ofLp ⬝ᵥ ((symPart (Λ.1 + Λ.2) - M₀) *ᵥ x.ofLp)| ≤ α * ‖x‖ ^ 2 := by
      refine (abs_dotProduct_mulVec_le_frobenius _ x).trans
        (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      calc (Fintype.card n : ℝ) ^ 2 * ‖symPart (Λ.1 + Λ.2) - M₀‖
          ≤ N_card ^ 2 * δ := mul_le_mul hc_le (le_of_lt hΛ) (norm_nonneg _) (sq_nonneg _)
        _ = α := by dsimp only [δ]; exact mul_div_cancel₀ _ (sq_pos_of_pos (by positivity)).ne'
    have hM₀_hi : x.ofLp ⬝ᵥ (M₀ *ᵥ x.ofLp) ≤ β₀ * ‖x‖ ^ 2 := by
      refine (le_abs_self _).trans ((abs_dotProduct_mulVec_le_frobenius M₀ x).trans
        (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
      dsimp only [β₀]; nlinarith [norm_nonneg M₀]
    have hsplit : x.ofLp ⬝ᵥ (symPart (Λ.1 + Λ.2) *ᵥ x.ofLp) =
        x.ofLp ⬝ᵥ (M₀ *ᵥ x.ofLp) + x.ofLp ⬝ᵥ ((symPart (Λ.1 + Λ.2) - M₀) *ᵥ x.ofLp) := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, sub_mul, mul_sub]
    have hlo0 := hM₀_lo x; rw [← hM₀_eq] at hlo0; obtain ⟨hp1, hp2⟩ := abs_le.mp hpert
    have hα_expand : α * ‖x‖ ^ 2 = α₀ * ‖x‖ ^ 2 - α * ‖x‖ ^ 2 := by dsimp only [α]; ring
    have hβ_expand : β * ‖x‖ ^ 2 = β₀ * ‖x‖ ^ 2 + α * ‖x‖ ^ 2 := by dsimp only [β, α]; ring
    rw [hsplit]; exact ⟨by linarith, by linarith⟩
  have hposDef_N (Λ : Matrix n n ℝ × Matrix n n ℝ) (hΛ : Λ ∈ N) :
      (symPart (Λ.1 + Λ.2)).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_symPart _)) fun x hx ↦ ?_
    rw [star_trivial]; let vx : EuclideanSpace ℝ n := WithLp.toLp 2 x
    have hvx : vx ≠ 0 := fun h ↦ hx (congr_arg WithLp.ofLp h)
    exact (mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hvx))).trans_le (hquad_N Λ hΛ vx).1
  let R_rad : ℝ := ‖ofMat Ko‖ + Real.sqrt ((max 0 (β * (Koᵀ * D * Ko).trace)) / (α * c)) + 1
  let C : Set (EuclideanSpace ℝ (m × n)) := {v | toMat v ∈ L ∧ ‖ofMat (toMat v - Ko)‖ ≤ R_rad}
  have hC_conv : Convex ℝ C := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    refine ⟨L.add_mem (L.smul_mem a hv₁.1) (L.smul_mem b hv₂.1), ?_⟩
    have hmat : toMat (a • v₁ + b • v₂) - Ko = a • (toMat v₁ - Ko) + b • (toMat v₂ - Ko) := by
      ext i j; simp only [toMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.of_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination Ko i j * hab
    have hsub : ofMat (toMat (a • v₁ + b • v₂) - Ko) =
        a • ofMat (toMat v₁ - Ko) + b • ofMat (toMat v₂ - Ko) := congr_arg ofMat hmat
    rw [hsub]
    calc ‖a • ofMat (toMat v₁ - Ko) + b • ofMat (toMat v₂ - Ko)‖
        ≤ ‖a • ofMat (toMat v₁ - Ko)‖ + ‖b • ofMat (toMat v₂ - Ko)‖ := norm_add_le _ _
      _ = a * ‖ofMat (toMat v₁ - Ko)‖ + b * ‖ofMat (toMat v₂ - Ko)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * R_rad + b * R_rad :=
          add_le_add (mul_le_mul_of_nonneg_left hv₁.2 ha) (mul_le_mul_of_nonneg_left hv₂.2 hb)
      _ = R_rad := by rw [← add_mul, hab, one_mul]
  let φ : (Matrix n n ℝ × Matrix n n ℝ) → EuclideanSpace ℝ (m × n) → ℝ :=
    fun Λ v ↦ -dualLagrangeFn D Ko Λ (toMat v)
  let u : (Matrix n n ℝ × Matrix n n ℝ) → EuclideanSpace ℝ (m × n) :=
    fun Λ ↦ ofMat (uniqueDualMinimizer D Ko L Λ)
  have huniq_N (Λ : Matrix n n ℝ × Matrix n n ℝ) (hΛ : Λ ∈ N) :
      u Λ ∈ C ∧ IsMaxOn (φ Λ) C (u Λ) ∧ dualObj D Ko L Λ = -sSup ((φ Λ) '' C) := by
    have hM_pd := hposDef_N Λ hΛ
    have hlag_eq (K : Matrix m n ℝ) :
        dualLagrangeFn D Ko Λ K = (symPart (Λ.1 + Λ.2) * regretMatrix D Ko K).trace :=
      (trace_symPart_mul_of_isSymm _ (isSymm_regretMatrix hDs Ko K)).symm
    have hminset_eq : dualMinimizerSet D Ko L Λ =
        dualMinimizerSet D Ko L (symPart (Λ.1 + Λ.2), (0 : Matrix n n ℝ)) := by
      refine Set.ext fun K ↦ and_congr_right fun _ ↦ ?_
      simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, hlag_eq,
        dualLagrangeFn_def, add_zero]
    obtain ⟨KStar, hKStar_mem⟩ :=
      nonempty_dualMinimizerSet_of_posSemidef_add (Λ := (symPart (Λ.1 + Λ.2), 0)) hD Ko L
        (by rw [add_zero]; exact hM_pd.posSemidef)
    rw [← hminset_eq] at hKStar_mem
    have hu_mem : uniqueDualMinimizer D Ko L Λ ∈ dualMinimizerSet D Ko L Λ :=
      uniqueDualMinimizer_mem ⟨KStar, hKStar_mem⟩
    have hbounds := trace_quad_bounds_of_symm hD (isSymm_symPart _) hα.le hc hD_bound (hquad_N Λ hΛ)
    have h0_ub : dualLagrangeFn D Ko Λ 0 ≤ β * (Koᵀ * D * Ko).trace := by
      rw [hlag_eq 0]; simpa [regretMatrix_def] using (hbounds Ko).2
    have hu_lb : (α * c) * ‖ofMat (uniqueDualMinimizer D Ko L Λ - Ko)‖ ^ 2 ≤
        dualLagrangeFn D Ko Λ (uniqueDualMinimizer D Ko L Λ) := by
      rw [hlag_eq]; exact (hbounds _).1
    have hu_le0 : dualLagrangeFn D Ko Λ (uniqueDualMinimizer D Ko L Λ) ≤
        dualLagrangeFn D Ko Λ 0 := hu_mem.2 L.zero_mem
    have hnorm_le : ‖ofMat (uniqueDualMinimizer D Ko L Λ - Ko)‖ ≤ R_rad := by
      have hsq : ‖ofMat (uniqueDualMinimizer D Ko L Λ - Ko)‖ ^ 2 ≤
          (max 0 (β * (Koᵀ * D * Ko).trace)) / (α * c) := by
        rw [le_div_iff₀ (mul_pos hα hc), mul_comm]
        exact hu_lb.trans (hu_le0.trans (h0_ub.trans (le_max_right _ _)))
      have h1 : ‖ofMat (uniqueDualMinimizer D Ko L Λ - Ko)‖ ≤
          Real.sqrt ((max 0 (β * (Koᵀ * D * Ko).trace)) / (α * c)) :=
        Real.le_sqrt_of_sq_le hsq
      dsimp only [R_rad]; linarith [norm_nonneg (ofMat Ko)]
    have huC : u Λ ∈ C := ⟨hu_mem.1, hnorm_le⟩
    have huMax : IsMaxOn (φ Λ) C (u Λ) := fun v hv ↦ neg_le_neg (hu_mem.2 hv.1)
    have hdual_val : dualObj D Ko L Λ = dualLagrangeFn D Ko Λ (uniqueDualMinimizer D Ko L Λ) :=
      IsLeast.csInf_eq ⟨⟨_, hu_mem.1, rfl⟩,
        by rintro _ ⟨K, hK, rfl⟩; exact hu_mem.2 hK⟩
    refine ⟨huC, huMax, ?_⟩
    rw [hdual_val, Optimization.sSup_image_eq_of_isMaxOn huC huMax]
    dsimp only [φ, u]; rw [toMat_ofMat]; ring
  have hconc_N : ∀ᶠ Λ in nhds ΛBar, StrongConcaveOn C (2 * α * c) (φ Λ) := by
    filter_upwards [hN_nhds] with Λ hΛ
    refine ⟨hC_conv, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
    have hMs := isSymm_symPart (Λ.1 + Λ.2)
    have hlag_eq (K : Matrix m n ℝ) :
        dualLagrangeFn D Ko Λ K = (symPart (Λ.1 + Λ.2) * regretMatrix D Ko K).trace :=
      (trace_symPart_mul_of_isSymm _ (isSymm_regretMatrix hDs Ko K)).symm
    dsimp only [φ]
    rw [hlag_eq (toMat (a • v₁ + b • v₂)), hlag_eq (toMat v₁), hlag_eq (toMat v₂),
      show toMat (a • v₁ + b • v₂) = a • toMat v₁ + b • toMat v₂ from rfl,
      trace_quad_convex_comb hDs hMs Ko (toMat v₁) (toMat v₂) hab]
    have hlb := (trace_quad_bounds_of_symm hD hMs hα.le hc hD_bound (hquad_N Λ hΛ)
      (toMat v₁ - toMat v₂)).1
    have hmul : a * b * ((α * c) * ‖v₁ - v₂‖ ^ 2) ≤
        a * b *
          (symPart (Λ.1 + Λ.2) * ((toMat v₁ - toMat v₂)ᵀ * D * (toMat v₁ - toMat v₂))).trace :=
      mul_le_mul_of_nonneg_left hlb (mul_nonneg ha hb)
    simp only [smul_eq_mul]; linarith
  let gy : (Matrix n n ℝ × Matrix n n ℝ) → EuclideanSpace ℝ (m × n) →
      EuclideanSpace ℝ (m × n) :=
    fun Λ v ↦ ofMat ((-2 : ℝ) • (D * (toMat v - Ko) * symPart (Λ.1 + Λ.2)))
  have hu_cont : ContinuousAt u ΛBar := by
    refine Optimization.continuousAt_argmax_of_strongConcaveOn
      (C := C) (μ := 2 * α * c) (φ := φ) (gy := gy) (u := u) (x₀ := ΛBar)
      (by positivity)
      (by filter_upwards [hN_nhds] with Λ hΛ; exact ⟨(huniq_N Λ hΛ).1, (huniq_N Λ hΛ).2.1⟩)
      hconc_N
      (Filter.Eventually.of_forall fun Λ ↦
        ⟨hasFDerivAt_neg_dualLagrangeFn_right hD Ko Λ (u Λ),
         hasFDerivAt_neg_dualLagrangeFn_right hD Ko Λ (u ΛBar)⟩)
      (Continuous.continuousAt ((PiLp.continuous_toLp 2 (fun _ : m × n ↦ ℝ)).comp
        (continuous_pi fun ⟨i, j⟩ ↦ by
          simp only [toMat, symPart, Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply,
            Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]; fun_prop)))
  let toCLM : Matrix n n ℝ →ₗ[ℝ] ((Matrix n n ℝ × Matrix n n ℝ) →L[ℝ] ℝ) :=
    { toFun := fun C ↦
        { toFun := fun dΛ ↦ -(C * (dΛ.1 + dΛ.2)).trace
          map_add' := fun dΛ₁ dΛ₂ ↦ by
            simp only [Prod.fst_add, Prod.snd_add, ← add_add_add_comm, Matrix.mul_add,
              Matrix.trace_add, neg_add]
          map_smul' := fun r dΛ ↦ by
            simp only [Prod.smul_fst, Prod.smul_snd, ← smul_add, Matrix.mul_smul,
              Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, mul_neg]
          cont := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply]; fun_prop }
      map_add' := fun C₁ C₂ ↦ by
        refine ContinuousLinearMap.ext fun dΛ ↦ ?_
        change -((C₁ + C₂) * (dΛ.1 + dΛ.2)).trace =
          -(C₁ * (dΛ.1 + dΛ.2)).trace + -(C₂ * (dΛ.1 + dΛ.2)).trace
        simp only [Matrix.add_mul, Matrix.trace_add]; ring
      map_smul' := fun r C ↦ by
        refine ContinuousLinearMap.ext fun dΛ ↦ ?_
        change -((r • C) * (dΛ.1 + dΛ.2)).trace =
          r * -(C * (dΛ.1 + dΛ.2)).trace
        simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring }
  let dx : EuclideanSpace ℝ (m × n) → (Matrix n n ℝ × Matrix n n ℝ) →L[ℝ] ℝ :=
    fun v ↦ toCLM (regretMatrix D Ko (toMat v))
  have hdx_cont : Continuous dx :=
    (LinearMap.continuous_of_finiteDimensional toCLM).comp
      ((continuous_regretMatrix D Ko).comp (continuous_matrix fun i j ↦
        (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 _)))
  have hdanskin : HasFDerivAt (fun Λ ↦ sSup ((φ Λ) '' C)) (dx (u ΛBar)) ΛBar := by
    refine Optimization.hasFDerivAt_sSup_of_isMaxOn
      (C := C) (φ := φ) (dx := fun _ v ↦ dx v) (u := u) (x₀ := ΛBar)
      (by filter_upwards [hN_nhds] with Λ hΛ; exact ⟨(huniq_N Λ hΛ).1, (huniq_N Λ hΛ).2.1⟩)
      hu_cont
      (Filter.Eventually.of_forall fun p ↦ ?_)
      (hdx_cont.comp continuous_snd).continuousAt
    have hlin_eq : (fun Λ' ↦ φ Λ' p.2) = fun Λ' ↦ dx p.2 Λ' := by
      ext Λ'
      change -((Λ'.1 + Λ'.2) * regretMatrix D Ko (toMat p.2)).trace =
        -(regretMatrix D Ko (toMat p.2) * (Λ'.1 + Λ'.2)).trace
      rw [Matrix.trace_mul_comm (Λ'.1 + Λ'.2) (regretMatrix D Ko (toMat p.2))]
    rw [hlin_eq]; exact (dx p.2).hasFDerivAt
  have heq_dual : dualObj D Ko L =ᶠ[nhds ΛBar] fun Λ ↦ -sSup ((φ Λ) '' C) := by
    filter_upwards [hN_nhds] with Λ hΛ; exact (huniq_N Λ hΛ).2.2
  have hneg_deriv : -dx (u ΛBar) = dualGradFDeriv D Ko L ΛBar := by
    refine ContinuousLinearMap.ext fun dΛ ↦ ?_; simp [dx, toCLM, dualGradFDeriv, u, toMat_ofMat]
  rw [← hneg_deriv]; exact hdanskin.neg.congr_of_eventuallyEq heq_dual

end DualProperties

/-! ### Part 3: Dual Projected Subgradient Method, Projection Reduction, and Stopping Criterion -/

section ProjectedSubgradient

variable {n m : Type*} [Fintype n] [Fintype m]

/-- Euclidean/Frobenius projection onto `dualFeasibleSet SHat p r₁ r₂`
(`Computation.tex`, eq. (38); `Appendix.tex`, Line 7 of Algorithm 1). -/
@[expose] noncomputable def projDualFeasibleSet [DecidableEq n]
    (SHat : Matrix n n ℝ) (hSHat : SHat.PosSemidef)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (r₁ : ℝ) (hr₁ : 0 ≤ r₁) (r₂ : ℝ) (hr₂ : 0 ≤ r₂)
    (Λ : Matrix n n ℝ × Matrix n n ℝ) : Matrix n n ℝ × Matrix n n ℝ :=
  (Matrix.projPsdSchattenBall 1 le_rfl r₁ hr₁ Λ.1,
    Matrix.projShiftedPsdSchattenBall SHat hSHat p hp r₂ hr₂ Λ.2)

theorem projDualFeasibleSet_def [DecidableEq n]
    (SHat : Matrix n n ℝ) (hSHat : SHat.PosSemidef)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (r₁ : ℝ) (hr₁ : 0 ≤ r₁) (r₂ : ℝ) (hr₂ : 0 ≤ r₂)
    (Λ : Matrix n n ℝ × Matrix n n ℝ) :
    projDualFeasibleSet SHat hSHat p hp r₁ hr₁ r₂ hr₂ Λ =
      (Matrix.projPsdSchattenBall 1 le_rfl r₁ hr₁ Λ.1,
        Matrix.projShiftedPsdSchattenBall SHat hSHat p hp r₂ hr₂ Λ.2) := rfl

/-- Feasibility of `projDualFeasibleSet ... Λ` in `dualFeasibleSet SHat p r₁ r₂`. -/
theorem projDualFeasibleSet_mem [DecidableEq n]
    (SHat : Matrix n n ℝ) (hSHat : SHat.PosSemidef)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (r₁ : ℝ) (hr₁ : 0 ≤ r₁) (r₂ : ℝ) (hr₂ : 0 ≤ r₂)
    (Λ : Matrix n n ℝ × Matrix n n ℝ) :
    projDualFeasibleSet SHat hSHat p hp r₁ hr₁ r₂ hr₂ Λ ∈ dualFeasibleSet SHat p r₁ r₂ :=
  ⟨Matrix.projPsdSchattenBall_mem 1 le_rfl r₁ hr₁ Λ.1,
    Matrix.projShiftedPsdSchattenBall_mem SHat hSHat p hp r₂ hr₂ Λ.2⟩

/-- **Simplified dual projection update (`Appendix.tex`, eq. (215))**: when `Λ₁ ⪰ 0`,
`Λ₂ ⪰ SHat`, `D ≻ 0`, and `η ≥ 0`, the projections onto the PSD and shifted PSD Schatten
balls reduce to unconstrained symmetric Schatten ball projections. -/
theorem projDualFeasibleSet_update_eq [DecidableEq n]
    {SHat : Matrix n n ℝ} (hSHat : SHat.PosSemidef)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {r₁ : ℝ} (hr₁ : 0 ≤ r₁) {r₂ : ℝ} (hr₂ : 0 ≤ r₂)
    {D : Matrix m m ℝ} (hD : D.PosDef) (Ko K : Matrix m n ℝ)
    {Λ : Matrix n n ℝ × Matrix n n ℝ} (hΛ₁ : Λ.1.PosSemidef) (hΛ₂ : (Λ.2 - SHat).PosSemidef)
    {η : ℝ} (hη : 0 ≤ η) :
    projDualFeasibleSet SHat hSHat p hp r₁ hr₁ r₂ hr₂
        (Λ.1 + η • regretMatrix D Ko K, Λ.2 + η • regretMatrix D Ko K) =
      (Matrix.projSymmSchattenBall 1 le_rfl r₁ hr₁ (Λ.1 + η • regretMatrix D Ko K),
        SHat + Matrix.projSymmSchattenBall p hp r₂ hr₂
          (Λ.2 + η • regretMatrix D Ko K - SHat)) := by
  have hstep : (η • regretMatrix D Ko K).PosSemidef :=
    (posSemidef_regretMatrix_of_posDef hD Ko K).smul hη
  have h1 : (Λ.1 + η • regretMatrix D Ko K).PosSemidef := hΛ₁.add hstep
  have h2 : (Λ.2 + η • regretMatrix D Ko K - SHat).PosSemidef := by
    rw [add_sub_right_comm]; exact hΛ₂.add hstep
  simp only [projDualFeasibleSet,
    Matrix.projPsdSchattenBall_eq_projSymmSchattenBall_of_posSemidef le_rfl hr₁ h1,
    Matrix.projShiftedPsdSchattenBall_eq_add_projSymmSchattenBall hSHat h2 p hp r₂ hr₂]

/-- **Theorem 5 (`thm:proj`, `Appendix.tex`, eq. (204))**: projection of an orthogonally
diagonalized symmetric matrix `U * diag(lam) * Uᵀ` onto the symmetric Schatten `p`-norm ball
reduces to `ℓ_p`-ball projection of the eigenvalues `lam`. -/
theorem projSymmSchattenBall_eigendecomp [DecidableEq n]
    {U : Matrix n n ℝ} (hU : U ∈ Matrix.orthogonalGroup n ℝ) (lam : EuclideanSpace ℝ n)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (r : ℝ) (hr : 0 ≤ r) :
    Matrix.projSymmSchattenBall p hp r hr
        ((U : Matrix n n ℝ) * Matrix.diagonal lam.ofLp * (U : Matrix n n ℝ)ᵀ) =
      (U : Matrix n n ℝ) * Matrix.diagonal (Matrix.projLpClosedBall p hp r hr lam).ofLp *
        (U : Matrix n n ℝ)ᵀ :=
  Matrix.projSymmSchattenBall_orthogonal_conj_diagonal hU lam p hp r hr

/-- Sequence predicate for the Dual Projected Subgradient Method (`Algorithm 1`,
`Computation.tex` eqs. (37)–(38)). -/
@[expose] def IsDualSubgradSequence [DecidableEq n] (D : Matrix m m ℝ) (Ko : Matrix m n ℝ)
    (L : Submodule ℝ (Matrix m n ℝ)) (SHat : Matrix n n ℝ) (hSHat : SHat.PosSemidef)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (r₁ : ℝ) (hr₁ : 0 ≤ r₁) (r₂ : ℝ) (hr₂ : 0 ≤ r₂)
    (Λ : ℕ → Matrix n n ℝ × Matrix n n ℝ) (K : ℕ → Matrix m n ℝ) (η : ℕ → ℝ) : Prop :=
  Λ 0 = (0, SHat) ∧
    ∀ i : ℕ, 0 < η i ∧ K i ∈ dualMinimizerSet D Ko L (Λ i) ∧
      Λ (i + 1) = projDualFeasibleSet SHat hSHat p hp r₁ hr₁ r₂ hr₂
        (Λ i + η i • dualSubgrad D Ko (K i))

/-- Every iterate `Λ i` of Algorithm 1 remains in `dualFeasibleSet SHat p r₁ r₂`. -/
theorem dualIterates_mem_dualFeasibleSet [DecidableEq n]
    {D : Matrix m m ℝ} {Ko : Matrix m n ℝ}
    {L : Submodule ℝ (Matrix m n ℝ)} {SHat : Matrix n n ℝ} {hSHat : SHat.PosSemidef}
    {p : ℝ≥0∞} {hp : 1 ≤ p} {r₁ : ℝ} (hr₁ : 0 ≤ r₁) {r₂ : ℝ} (hr₂ : 0 ≤ r₂)
    {Λ : ℕ → Matrix n n ℝ × Matrix n n ℝ} {K : ℕ → Matrix m n ℝ} {η : ℕ → ℝ}
    (hseq : IsDualSubgradSequence D Ko L SHat hSHat p hp r₁ hr₁ r₂ hr₂ Λ K η) (i : ℕ) :
    Λ i ∈ dualFeasibleSet SHat p r₁ r₂ := by
  cases i with
  | zero =>
      rw [hseq.1]
      exact ⟨⟨Matrix.PosSemidef.zero, by simpa only [Matrix.schattenLPNorm_zero] using hr₁⟩,
        ⟨hSHat, by simpa only [sub_self, Matrix.schattenLPNorm_zero] using hr₂⟩⟩
  | succ i =>
      rw [(hseq.2 i).2.2]
      exact projDualFeasibleSet_mem SHat hSHat p hp r₁ hr₁ r₂ hr₂ _

/-- **Theorem 4(a) (`thm:pd_iterates`)**: every iterate `Λ i = (Λ₁ⁱ, Λ₂ⁱ)` of the dual
projected subgradient method satisfies `Λ₂ⁱ ⪰ SHat`. -/
theorem dualIterates_snd_sub_posSemidef [DecidableEq n] {D : Matrix m m ℝ} (hD : D.PosDef)
    {Ko : Matrix m n ℝ} {L : Submodule ℝ (Matrix m n ℝ)}
    {SHat : Matrix n n ℝ} {hSHat : SHat.PosSemidef}
    {p : ℝ≥0∞} {hp : 1 ≤ p} {r₁ : ℝ} {hr₁ : 0 ≤ r₁} {r₂ : ℝ} {hr₂ : 0 ≤ r₂}
    {Λ : ℕ → Matrix n n ℝ × Matrix n n ℝ} {K : ℕ → Matrix m n ℝ} {η : ℕ → ℝ}
    (hseq : IsDualSubgradSequence D Ko L SHat hSHat p hp r₁ hr₁ r₂ hr₂ Λ K η) (i : ℕ) :
    ((Λ i).2 - SHat).PosSemidef := by
  induction i with
  | zero => rw [hseq.1]; simp only [sub_self]; exact Matrix.PosSemidef.zero
  | succ i ih =>
      rw [(hseq.2 i).2.2]
      dsimp only [projDualFeasibleSet, Prod.snd_add, Prod.smul_snd, dualSubgrad]
      have hstep : (η i • regretMatrix D Ko (K i)).PosSemidef :=
        (posSemidef_regretMatrix_of_posDef hD Ko (K i)).smul (hseq.2 i).1.le
      have hsum : ((Λ i).2 + η i • regretMatrix D Ko (K i) - SHat).PosSemidef := by
        rw [add_sub_right_comm]; exact ih.add hstep
      exact Matrix.posSemidef_projShiftedPsdSchattenBall_sub hSHat hsum p hp r₂ hr₂

/-- **Theorem 4(b) (`thm:pd_iterates`)**: when `SHat.PosDef`, the dual objective `g` is
Fréchet differentiable at every iterate `Λ i` of Algorithm 1, so the projected subgradient
method reduces to projected gradient ascent. -/
theorem hasFDerivAt_dualObj_at_dualIterates [DecidableEq n] {D : Matrix m m ℝ} (hD : D.PosDef)
    {Ko : Matrix m n ℝ} {L : Submodule ℝ (Matrix m n ℝ)}
    {SHat : Matrix n n ℝ} (hSHat_pos : SHat.PosDef)
    {p : ℝ≥0∞} {hp : 1 ≤ p} {r₁ : ℝ} (hr₁ : 0 ≤ r₁) {r₂ : ℝ} (hr₂ : 0 ≤ r₂)
    {Λ : ℕ → Matrix n n ℝ × Matrix n n ℝ} {K : ℕ → Matrix m n ℝ} {η : ℕ → ℝ}
    (hseq : IsDualSubgradSequence D Ko L SHat hSHat_pos.posSemidef p hp r₁ hr₁ r₂ hr₂ Λ K η)
    (i : ℕ) :
    HasFDerivAt (dualObj D Ko L) (dualGradFDeriv D Ko L (Λ i)) (Λ i) := by
  have hmem := dualIterates_mem_dualFeasibleSet hr₁ hr₂ hseq i
  have hsub := dualIterates_snd_sub_posSemidef hD hseq i
  have hadd_pos : ((Λ i).1 + (Λ i).2).PosDef := by
    have hsplit : (Λ i).1 + (Λ i).2 = SHat + ((Λ i).1 + ((Λ i).2 - SHat)) := by abel
    rw [hsplit]; exact hSHat_pos.add_posSemidef (hmem.1.1.add hsub)
  exact hasFDerivAt_dualObj_of_posDef_add hD Ko L hmem.1.1 hmem.2.1 hadd_pos

/-- Relative duality gap `RelGap(K, Λ) = (f(K) - g(Λ)) / g(Λ)` (`Appendix.tex`, eq. (228)). -/
@[expose] noncomputable def relDualityGap (fVal gVal : ℝ) : ℝ := (fVal - gVal) / gVal

theorem relDualityGap_def (fVal gVal : ℝ) : relDualityGap fVal gVal = (fVal - gVal) / gVal := rfl

/-- **Relative optimality gap upper bound (`Appendix.tex`, eq. (232))**:
when `0 < g(Λ)`, `(f(K) - f(K⋆)) / f(K⋆) ≤ RelGap(K, Λ)`. -/
theorem relOptGap_le_relDualityGap [DecidableEq n] [DecidableEq m]
    {F : Matrix n m ℝ} {G : Matrix n n ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) {SHat : Matrix n n ℝ} (hSHat : SHat.PosSemidef)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    {L : Submodule ℝ (Matrix m n ℝ)} {K KStar : Matrix m n ℝ} (hK : K ∈ L)
    (hKStar_mem : KStar ∈ L)
    (hKStar : IsMinOn (primalRegularizedObj F G Q R SHat q r₁ r₂) L KStar)
    {Λ : Matrix n n ℝ × Matrix n n ℝ} (hΛ : Λ ∈ dualFeasibleSet SHat p r₁ r₂)
    (hg_pos : 0 < dualObj (regretWeight F Q R) (noncausalGain F G Q R) L Λ) :
    (primalRegularizedObj F G Q R SHat q r₁ r₂ K -
        primalRegularizedObj F G Q R SHat q r₁ r₂ KStar) /
      primalRegularizedObj F G Q R SHat q r₁ r₂ KStar ≤
      relDualityGap (primalRegularizedObj F G Q R SHat q r₁ r₂ K)
        (dualObj (regretWeight F Q R) (noncausalGain F G Q R) L Λ) := by
  let fVal := primalRegularizedObj F G Q R SHat q r₁ r₂ K
  let fStar := primalRegularizedObj F G Q R SHat q r₁ r₂ KStar
  let gVal := dualObj (regretWeight F Q R) (noncausalGain F G Q R) L Λ
  have hg_le_fStar : gVal ≤ fStar :=
    weakDuality_dualObj_le_primalRegularizedObj hQ hR hSHat hpq hr₁ hr₂ hKStar_mem hΛ
  have hfStar_le_fVal : fStar ≤ fVal := hKStar hK
  have hfStar_pos : 0 < fStar := hg_pos.trans_le hg_le_fStar
  calc (fVal - fStar) / fStar ≤ (fVal - gVal) / fStar :=
        div_le_div_of_nonneg_right (by linarith) hfStar_pos.le
    _ ≤ (fVal - gVal) / gVal := div_le_div_of_nonneg_left (by linarith) hg_pos hg_le_fStar

/-- **Algorithm 1 stopping criterion guarantee (`alg:pga`, Lines 2, 6, 12; `Appendix.tex`
eq. (237))**: once `min_{0 ≤ j, k ≤ N} RelGap(Kʲ, Λᵏ) ≤ ε`, the best primal iterate
`K^{j⋆}` satisfies `f(K^{j⋆}) ≤ (1 + ε) f(K⋆)`. -/
theorem algorithm1_stopping_suboptimality [DecidableEq n] [DecidableEq m]
    {F : Matrix n m ℝ} {G : Matrix n n ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) {SHat : Matrix n n ℝ} (hSHat : SHat.PosSemidef)
    {p q : ℝ≥0∞} (hpq : p.HolderConjugate q) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    {L : Submodule ℝ (Matrix m n ℝ)} {KStar : Matrix m n ℝ}
    (hKStar_mem : KStar ∈ L)
    (hKStar : IsMinOn (primalRegularizedObj F G Q R SHat q r₁ r₂) L KStar)
    {Λ : ℕ → Matrix n n ℝ × Matrix n n ℝ} {K : ℕ → Matrix m n ℝ} {N jStar : ℕ} {ε : ℝ}
    (hK_mem : ∀ i ≤ N, K i ∈ L)
    (hΛ_mem : ∀ i ≤ N, Λ i ∈ dualFeasibleSet SHat p r₁ r₂)
    (hstop : ∃ j ≤ N, ∃ k ≤ N,
      0 < dualObj (regretWeight F Q R) (noncausalGain F G Q R) L (Λ k) ∧
        relDualityGap (primalRegularizedObj F G Q R SHat q r₁ r₂ (K j))
          (dualObj (regretWeight F Q R) (noncausalGain F G Q R) L (Λ k)) ≤ ε)
    (_hjStar_le : jStar ≤ N)
    (hjStar_min : ∀ j ≤ N,
      primalRegularizedObj F G Q R SHat q r₁ r₂ (K jStar) ≤
        primalRegularizedObj F G Q R SHat q r₁ r₂ (K j)) :
    primalRegularizedObj F G Q R SHat q r₁ r₂ (K jStar) ≤
      (1 + ε) * primalRegularizedObj F G Q R SHat q r₁ r₂ KStar := by
  obtain ⟨j, hjN, k, hkN, hg_pos, hgap⟩ := hstop
  let fStar := primalRegularizedObj F G Q R SHat q r₁ r₂ KStar
  have hg_le_fStar :
      dualObj (regretWeight F Q R) (noncausalGain F G Q R) L (Λ k) ≤ fStar :=
    weakDuality_dualObj_le_primalRegularizedObj hQ hR hSHat hpq hr₁ hr₂ hKStar_mem (hΛ_mem k hkN)
  have hfStar_pos : 0 < fStar := hg_pos.trans_le hg_le_fStar
  have hrel_j := (relOptGap_le_relDualityGap hQ hR hSHat hpq hr₁ hr₂
    (hK_mem j hjN) hKStar_mem hKStar (hΛ_mem k hkN) hg_pos).trans hgap
  have hrel_jStar :
      (primalRegularizedObj F G Q R SHat q r₁ r₂ (K jStar) - fStar) / fStar ≤ ε :=
    (div_le_div_of_nonneg_right (sub_le_sub_right (hjStar_min j hjN) fStar)
      hfStar_pos.le).trans hrel_j
  rw [div_le_iff₀ hfStar_pos] at hrel_jStar; linarith

end ProjectedSubgradient

/-! ### Concrete `Fin 2` Non-Vacuity Verification -/

section NonVacuity

private lemma posDef_one_finTwo : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx; rw [Matrix.one_mulVec, star_trivial, dotProduct]
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i))

/-- Concrete `Fin 2` non-vacuity witness jointly instantiating strong duality (`eq:max_sigma`),
Theorem 3 (`cor:max_sigma`), Theorem 4 (`thm:pd_iterates`), and primal attainment. -/
theorem finTwo_dualSubgradient_nonvacuity :
    ∃ (F G Q R SHat : Matrix (Fin 2) (Fin 2) ℝ)
      (hSHat : Matrix.PosSemidef SHat)
      (L : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ))
      (KStar : Matrix (Fin 2) (Fin 2) ℝ)
      (Λ : ℕ → Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ)
      (K : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (η : ℕ → ℝ),
      Q.PosSemidef ∧ R.PosDef ∧ SHat.PosDef ∧
      sInf ((primalRegularizedObj F G Q R SHat 2 1 1) '' (L : Set (Matrix (Fin 2) (Fin 2) ℝ))) =
        sSup ((dualObj (regretWeight F Q R) (noncausalGain F G Q R) L) ''
          dualFeasibleSet SHat 2 1 1) ∧
      ConcaveOn ℝ {M : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ |
        M.1.PosSemidef ∧ M.2.PosSemidef}
        (dualObj (regretWeight F Q R) (noncausalGain F G Q R) L) ∧
      IsDualSubgradSequence (regretWeight F Q R) (noncausalGain F G Q R) L
        SHat hSHat 2 (by norm_num) 1 zero_le_one 1 zero_le_one Λ K η ∧
      (∀ i : ℕ, HasFDerivAt (dualObj (regretWeight F Q R) (noncausalGain F G Q R) L)
        (dualGradFDeriv (regretWeight F Q R) (noncausalGain F G Q R) L (Λ i)) (Λ i)) ∧
      IsMinOn (primalRegularizedObj F G Q R SHat 2 1 1) L KStar := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hR : I₂.PosDef := posDef_one_finTwo
  have hQ : I₂.PosSemidef := hR.posSemidef
  have hD : (regretWeight I₂ I₂ I₂).PosDef := posDef_regretWeight I₂ hQ hR
  have hpq : (2 : ℝ≥0∞).HolderConjugate 2 := by
    rw [ENNReal.holderConjugate_iff]; exact ENNReal.inv_two_add_inv_two
  let D := regretWeight I₂ I₂ I₂
  let Ko := noncausalGain I₂ I₂ I₂ I₂
  let L : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ) := ⊤
  obtain ⟨KStar, _, hKStar_min⟩ :=
    exists_isMinOn_primalRegularizedObj (F := I₂) (G := I₂) hQ hR hQ (q := 2) (by norm_num)
      zero_le_one zero_le_one L
  let step : (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) →
      (Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) :=
    fun M ↦ projDualFeasibleSet I₂ hQ 2 (by norm_num) 1 zero_le_one 1 zero_le_one
      (M + (1 : ℝ) • dualSubgrad D Ko (uniqueDualMinimizer D Ko L M))
  let Λ : ℕ → Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ :=
    Nat.rec (0, I₂) (fun _ M ↦ step M)
  let K : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun i ↦ uniqueDualMinimizer D Ko L (Λ i)
  let η : ℕ → ℝ := fun _ ↦ 1
  have hseq :
      IsDualSubgradSequence D Ko L I₂ hQ 2 (by norm_num) 1 zero_le_one 1 zero_le_one Λ K η := by
    refine ⟨rfl, fun i ↦ ⟨zero_lt_one, ?_, rfl⟩⟩
    have hmem : Λ i ∈ dualFeasibleSet I₂ 2 1 1 := by
      cases i with
      | zero =>
          refine ⟨⟨Matrix.PosSemidef.zero, ?_⟩, ⟨hQ, ?_⟩⟩
          · change Matrix.schattenLPNorm 1 0 ≤ 1
            rw [Matrix.schattenLPNorm_zero]; exact zero_le_one
          · change Matrix.schattenLPNorm 2 (I₂ - I₂) ≤ 1
            rw [sub_self, Matrix.schattenLPNorm_zero]; exact zero_le_one
      | succ i =>
          exact projDualFeasibleSet_mem I₂ hQ 2 (by norm_num) 1 zero_le_one 1 zero_le_one _
    exact uniqueDualMinimizer_mem (nonempty_dualMinimizerSet hD Ko L hmem.1.1 hmem.2.1)
  exact ⟨I₂, I₂, I₂, I₂, I₂, hQ, L, KStar, Λ, K, η, hQ, hR, hR,
    minimax_primal_eq_maximin_dual hQ hR hQ hpq zero_le_one zero_le_one L,
    concaveOn_dualObj hD Ko L,
    hseq,
    hasFDerivAt_dualObj_at_dualIterates hD hR zero_le_one zero_le_one hseq,
    hKStar_min⟩

end NonVacuity

end Papers.arxiv_2512_10906
