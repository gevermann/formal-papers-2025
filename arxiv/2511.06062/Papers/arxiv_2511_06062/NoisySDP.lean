module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cifuentes, Zhuorui Li, "Solving exact
   and noisy rank-one tensor completion with semidefinite programming", arXiv:2511.06062,
   https://arxiv.org/abs/2511.06062v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06062.Propagation
public import Papers.arxiv_2511_06062.SOSCertificates
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Stability of the Noisy SDP Relaxation, Greedy Low-Rank Updates, and Symmetry Averaging

Existence of optimal solutions of `(SDP-N)`, dual feasibility bounds, Frobenius stability of
optimal noisy SDP solutions with respect to the growth map `chiMap`, iterative greedy residual
updates, mode-swap symmetry averaging invariance, and joint non-vacuity on `[2]^3`.

## Main declarations

* `Papers.arxiv_2511_06062.exists_isOptimalSDPN`: existence of optimal solutions of `(SDP-N)`.
* `Papers.arxiv_2511_06062.exists_dual_feasible_sdpn_bound`: dual feasible matrix `Q_eps ⪰ Q_bar`
  with controlled inner product against `completedLiftMatrix T` and `X_opt`.
* `Papers.arxiv_2511_06062.frobenius_sub_le_chiMap_of_isOptimalSDPN`,
  `Papers.arxiv_2511_06062.frobenius_sub_le_sqrt_of_penalty_inv_norm`: Frobenius stability of
  `(SDP-N)` under square-restricted propagation.
* `Papers.arxiv_2511_06062.greedyLowRankStep_eq_sum`,
  `Papers.arxiv_2511_06062.avgSymMatrix_eq_self_of_isSquare_invariant`: greedy residual sum
  identity and symmetry-averaging invariance.
* `Papers.arxiv_2511_06062.noisySDP_joint_nonvacuity_example`: joint non-vacuity on `![2, 2, 2]`.

## Source correspondence

* Section 5, Lemma `\label{lem:dual_bound}` and Theorem
  `\label{thm:sdpp_stable}`; Appendix `\label{append:lem:dual_bound}`.
* Section 6 Algorithm `\label{alg:low-rank}` and Appendix B.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2511_06062

open MvPolynomial Matrix
open scoped BigOperators Matrix.Norms.Frobenius

/-! ### 1. PSD trace, norm, and entry bounds and existence of optimal `(SDP-N)` solutions -/

private lemma two_mul_abs_le_diag_add {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (i j : ι) : 2 * |M i j| ≤ M i i + M j j := by
  have hW := hM.submatrix ![i, j]
  have hsym : M j i = M i j := by simpa using hM.isHermitian.apply i j
  have h1 := hW.dotProduct_mulVec_nonneg ![1, 1]
  have h2 := hW.dotProduct_mulVec_nonneg ![1, -1]
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, hsym] at h1 h2
  rcases abs_cases (M i j) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

private lemma trace_noisyPenaltyMatrix_mul {d : ℕ} {n : Fin d → ℕ} (t_val : ℝ)
    (α : TensorGrid n) {M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ}
    (hSymm : M.IsSymm) :
    (noisyPenaltyMatrix t_val α * M).trace =
      M (.inr α) (.inr α) - 2 * t_val * M (.inr α) (.inl ()) +
        t_val ^ 2 * M (.inl ()) (.inl ()) := by
  classical
  let v : Unit ⊕ TensorGrid n → ℝ := Sum.elim (fun _ ↦ -t_val) (Pi.single α 1)
  have hv : noisyPenaltyMatrix t_val α = Matrix.vecMulVec v v :=
    noisyPenaltyMatrix_def t_val α
  rw [hv]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit, v, Sum.elim_inl,
    Sum.elim_inr, Pi.single_apply]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsym : M (.inl ()) (.inr α) = M (.inr α) (.inl ()) :=
    (hSymm.apply (.inl ()) (.inr α)).symm
  rw [show M (.inl PUnit.unit) (.inr α) = M (.inl ()) (.inr α) from rfl, hsym]
  ring

private lemma noisyPenalty_term_nonneg {d : ℕ} {n : Fin d → ℕ} (t_val : ℝ) (α : TensorGrid n)
    {M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ} (hM : M.PosSemidef)
    (h00 : M (.inl ()) (.inl ()) = 1) :
    0 ≤ M (.inr α) (.inr α) - 2 * t_val * M (.inr α) (.inl ()) + t_val ^ 2 := by
  have hP : (noisyPenaltyMatrix t_val α).PosSemidef := by
    rw [noisyPenaltyMatrix_def]
    let v : Unit ⊕ TensorGrid n → ℝ := Sum.elim (fun _ ↦ -t_val) (Pi.single α 1)
    have hst : star v = v := funext fun _ ↦ star_trivial _
    simpa only [hst] using Matrix.posSemidef_vecMulVec_self_star v
  have htr := hP.trace_mul_nonneg hM
  rw [trace_noisyPenaltyMatrix_mul t_val α (isHermitian_iff_isSymm.mp hM.isHermitian), h00,
    mul_one] at htr
  exact htr

private lemma lowerRightBlock_trace_le_sdpNoisyObj {d : ℕ} {n : Fin d → ℕ}
    {Ω : Finset (TensorGrid n)} {T_eps : Ω → ℝ} {C_pen : ℝ} (hC : 0 < C_pen)
    {M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ} (hfeas : IsFeasibleSDPN M) :
    (lowerRightBlock M).trace ≤ sdpNoisyObj T_eps C_pen M := by
  obtain ⟨hM, h00, _⟩ := isFeasibleSDPN_iff.mp hfeas
  rw [sdpNoisyObj_apply]
  exact le_add_of_nonneg_right <| mul_nonneg hC.le <| Finset.sum_nonneg fun α _ ↦
    noisyPenalty_term_nonneg (T_eps α) α.1 hM h00

private lemma diag_nonneg_of_posSemidef {ι : Type*} {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (i : ι) : 0 ≤ M i i := by
  have h := hM.diag_nonneg (i := i); simpa using h

private lemma entry_abs_le_trace_of_posSemidef {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (i j : ι) : |M i j| ≤ M.trace := by
  classical
  have h2 := two_mul_abs_le_diag_add hM i j
  have htr : M.trace = ∑ k : ι, M k k := rfl
  by_cases hij : i = j
  · subst hij
    have hd := Finset.single_le_sum (f := fun k ↦ M k k)
      (fun k _ ↦ diag_nonneg_of_posSemidef hM k) (Finset.mem_univ i)
    rw [← htr] at hd; linarith
  · have hd := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({i, j} : Finset ι) ⊆ Finset.univ by simp)
      (fun k _ _ ↦ diag_nonneg_of_posSemidef hM k)
    rw [Finset.sum_pair hij, ← htr] at hd; linarith [abs_nonneg (M i j)]

private lemma continuous_sum_local {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The penalized noisy SDP relaxation `(SDP-N)` admits an optimal solution for every positive
penalty parameter `0 < C_pen`. -/
theorem exists_isOptimalSDPN {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    (T_eps : Ω → ℝ) {C_pen : ℝ} (hC : 0 < C_pen) :
    ∃ X_opt : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ,
      IsOptimalSDPN T_eps C_pen X_opt := by
  classical
  let v₀ : Unit ⊕ TensorGrid n → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  let M₀ : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ := Matrix.vecMulVec v₀ v₀
  have hM₀_feas : IsFeasibleSDPN M₀ := isFeasibleSDPN_iff.mpr
    ⟨by simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star v₀,
      by simp [M₀, v₀, Matrix.vecMulVec_apply],
      fun _ _ _ _ _ ↦ by simp [M₀, v₀, Matrix.vecMulVec_apply]⟩
  let B : ℝ := sdpNoisyObj T_eps C_pen M₀
  let S : Set (Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) :=
    {M | IsFeasibleSDPN M ∧ sdpNoisyObj T_eps C_pen M ≤ B}
  have hcont_entry : ∀ i j,
      Continuous fun M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ ↦ M i j :=
    fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  have hcont_obj : Continuous (sdpNoisyObj T_eps C_pen) := by
    have hfun : sdpNoisyObj T_eps C_pen = fun M ↦
        (∑ α : TensorGrid n, M (.inr α) (.inr α)) + C_pen * ∑ α : Ω,
          (M (.inr α.1) (.inr α.1) - 2 * T_eps α * M (.inr α.1) (.inl ()) + T_eps α ^ 2) :=
      funext fun M ↦ by
        simp only [sdpNoisyObj_apply, Matrix.trace, Matrix.diag_apply, lowerRightBlock_apply]
    rw [hfun]
    refine Continuous.add (continuous_sum_local _ _ fun α _ ↦ hcont_entry (.inr α) (.inr α)) ?_
    refine Continuous.mul continuous_const (continuous_sum_local _ _ fun α _ ↦ ?_)
    exact ((hcont_entry (.inr α.1) (.inr α.1)).sub
      (continuous_const.mul (hcont_entry (.inr α.1) (.inl ())))).add continuous_const
  have hS_closed : IsClosed S := by
    have hpsd : IsClosed {M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ |
        M.PosSemidef} := by
      have hset : {M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ | M.PosSemidef} =
          {M | Mᴴ = M} ∩ ⋂ v : Unit ⊕ TensorGrid n → ℝ,
            {M | 0 ≤ star v ⬝ᵥ M.mulVec v} := by
        ext M
        rw [Set.mem_ofPred_eq, Matrix.posSemidef_iff_dotProduct_mulVec, Set.mem_inter_iff,
          Set.mem_ofPred_eq, Set.mem_iInter]
        simp only [Set.mem_ofPred_eq, Matrix.IsHermitian]
      rw [hset]
      refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
        (isClosed_iInter fun v ↦ ?_)
      have hdv : Continuous fun M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ ↦
          star v ⬝ᵥ M.mulVec v :=
        continuous_sum_local _ _ fun i _ ↦ continuous_const.mul
          (continuous_sum_local _ _ fun j _ ↦ (hcont_entry i j).mul continuous_const)
      exact isClosed_le continuous_const hdv
    have h00 : IsClosed {M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ |
        M (.inl ()) (.inl ()) = 1} := isClosed_eq (hcont_entry (.inl ()) (.inl ())) continuous_const
    have hsq : IsClosed {M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ |
        ∀ α₁ α₂ α₃ α₄, IsSquare α₁ α₂ α₃ α₄ → M (.inr α₁) (.inr α₂) = M (.inr α₃) (.inr α₄)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun α₁ ↦ isClosed_iInter fun α₂ ↦ isClosed_iInter fun α₃ ↦
        isClosed_iInter fun α₄ ↦ isClosed_iInter fun _ ↦
          isClosed_eq (hcont_entry (.inr α₁) (.inr α₂)) (hcont_entry (.inr α₃) (.inr α₄))
    have hS_eq : S = ({M | M.PosSemidef} ∩ ({M | M (.inl ()) (.inl ()) = 1} ∩
        {M | ∀ α₁ α₂ α₃ α₄, IsSquare α₁ α₂ α₃ α₄ →
          M (.inr α₁) (.inr α₂) = M (.inr α₃) (.inr α₄)})) ∩
        {M | sdpNoisyObj T_eps C_pen M ≤ B} := by
      ext M
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, isFeasibleSDPN_iff, and_assoc]
    rw [hS_eq]
    exact ((hpsd.inter (h00.inter hsq)).inter (isClosed_le hcont_obj continuous_const))
  let R : ℝ := Fintype.card (Unit ⊕ TensorGrid n) * (1 + |B|)
  have hS_sub : S ⊆ Metric.closedBall 0 R := fun M ⟨hfeas, hobj⟩ ↦ by
    have hM := (isFeasibleSDPN_iff.mp hfeas).1
    have h00 := (isFeasibleSDPN_iff.mp hfeas).2.1
    have htr : M.trace ≤ 1 + |B| := by
      have htr_lr : (lowerRightBlock M).trace ≤ |B| :=
        (lowerRightBlock_trace_le_sdpNoisyObj hC hfeas).trans (hobj.trans (le_abs_self B))
      rw [show M.trace = 1 + (lowerRightBlock M).trace by
        simp [Matrix.trace, Fintype.sum_sum_type, PUnit.default_eq_unit,
          h00, lowerRightBlock_apply]]
      linarith
    rw [Metric.mem_closedBall, dist_zero_right, Matrix.frobenius_norm_def]
    have hcell : ∀ i j, ‖M i j‖ ^ (2 : ℝ) ≤ (1 + |B|) ^ 2 := fun i j ↦ by
      have hij : |M i j| ≤ 1 + |B| := (entry_abs_le_trace_of_posSemidef hM i j).trans htr
      simpa only [Real.norm_eq_abs, Real.rpow_two] using
        pow_le_pow_left₀ (abs_nonneg _) hij 2
    have hsq : ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ) ≤ R ^ 2 := by
      calc ∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ)
          ≤ ∑ _i : Unit ⊕ TensorGrid n, ∑ _j : Unit ⊕ TensorGrid n, (1 + |B|) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcell i j
        _ = R ^ 2 := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, R]; ring
    calc (∑ i, ∑ j, ‖M i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (R ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hsq (by norm_num)
      _ = R := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (by positivity))]
  have hS_comp : IsCompact S := (isCompact_closedBall 0 R).of_isClosed_subset hS_closed hS_sub
  obtain ⟨X_opt, hX_in, hX_min⟩ := hS_comp.exists_isMinOn ⟨M₀, hM₀_feas, le_rfl⟩
    hcont_obj.continuousOn
  refine ⟨X_opt, isOptimalSDPN_iff.mpr ⟨hX_in.1, fun M' hM' ↦ ?_⟩⟩
  by_cases hle : sdpNoisyObj T_eps C_pen M' ≤ B
  · exact hX_min ⟨hM', hle⟩
  · exact hX_in.2.trans (not_le.mp hle).le

/-! ### 2. Dual feasibility and gap bound for `(dSDP-N)` -/

/-- Dual feasibility and objective-gap bound for `(dSDP-N)`: under SR-propagation, exact
completion `T` of nonzero observations `T_hat`, and full-rank Gram certificate `Q_bar`, there exist
constants `C₀ > 0` and `K > 0` such that for all `C_pen ≥ C₀`, noise `ε : Ω → ℝ`, and optimal
`X_opt` of `(SDP-N)`, there exists a dual feasible `(Q_eps, ρ_eps)` satisfying `Q_eps ⪰ Q_bar`
and trace bounds `O(‖ε‖ + ‖ε‖ ^ 2 * C_pen + 1 / C_pen)`. -/
theorem exists_dual_feasible_sdpn_bound {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    {T_hat : Ω → ℝ} {T : TensorGrid n → ℝ} (hSR : SatisfiesSRProp Ω)
    (hT : IsExactCompletion Ω T_hat T) (hT_ne : ∀ α : Ω, T_hat α ≠ 0) :
    ∃ (Q_bar : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ),
      Q_bar.PosSemidef ∧ Q_bar.rank = gridSize n ∧ Q_bar.mulVec (liftedVec T) = 0 ∧
      ∃ (C₀ K : ℝ), 0 < C₀ ∧ 0 < K ∧ ∀ ⦃C_pen : ℝ⦄, C₀ ≤ C_pen → ∀ (ε : Ω → ℝ)
        (X_opt : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ),
        IsOptimalSDPN (noisyObs T_hat ε) C_pen X_opt →
        ∃ (Q_eps : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ) (ρ_eps : ℝ),
          IsDualFeasibleSDPN (noisyObs T_hat ε) C_pen Q_eps ρ_eps ∧
          (Q_eps - Q_bar).PosSemidef ∧
          (Q_eps * completedLiftMatrix T).trace ≤ K * (‖ε‖ + ‖ε‖ ^ 2 * C_pen + 1 / C_pen) ∧
          (Q_eps * X_opt).trace ≤ K * (‖ε‖ + ‖ε‖ ^ 2 * C_pen + 1 / C_pen) := by
  obtain ⟨_, _, _, Q_bar, _, _, hQ_psd, hQ_rank, hQ_ker, _, hmod⟩ :=
    exists_sos_gram_rank_gridSize_of_satisfiesSRProp hSR hT hT_ne
      (ξ := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos) (half_pos one_pos)
  simp only [map_one, one_mul] at hmod
  obtain ⟨g₁, hg₁, g₂, hg₂, hg12⟩ := Submodule.mem_sup.mp (modEqSubspace_iff_sub_mem.mp hmod)
  obtain ⟨C₀, K, hC0_pos, hK_pos, happrox⟩ :=
    exists_sos_noisy_penalty_approx (neg_mem hg₁)
  refine ⟨Q_bar, hQ_psd, hQ_rank, hQ_ker, max C₀ 1, K, lt_max_of_lt_left hC0_pos, hK_pos,
    fun C_pen hC ε X_opt hOpt ↦ ?_⟩
  have hC0_le : C₀ ≤ C_pen := (le_max_left C₀ 1).trans hC
  have hC1_le : 1 ≤ C_pen := (le_max_right C₀ 1).trans hC
  obtain ⟨p_tilde, rem, hp_sos, hpeq, _, _, hpt_eval⟩ := happrox hC0_le ε
  obtain ⟨Q_p, hQp_psd, hQp_poly⟩ :=
    isBoundedDegreeSOS_one_iff_exists_posSemidef_quadGramPoly.mp hp_sos
  let Q_eps := Q_bar + Q_p
  let ρ_eps := (∑ β : TensorGrid n, T β ^ 2) + rem
  have hdual : IsDualFeasibleSDPN (noisyObs T_hat ε) C_pen Q_eps ρ_eps := by
    refine isDualFeasibleSDPN_iff.mpr ⟨hQ_psd.add hQp_psd, modEqSubspace_iff_sub_mem.mpr ?_⟩
    have hqb : quadGramPoly Q_bar - ∑ β : TensorGrid n, gPoly T β = g₁ + g₂ := hg12.symm
    have heq_sub : ((∑ β : TensorGrid n, X β ^ 2) - C ρ_eps +
          C C_pen * ∑ α : Ω, (X α.1 - C (noisyObs T_hat ε α)) ^ 2) - quadGramPoly Q_eps = -g₂ := by
      have hgsum : (∑ β : TensorGrid n, X β ^ 2) - C (∑ β : TensorGrid n, T β ^ 2) =
          ∑ β : TensorGrid n, gPoly T β := by
        simp only [gPoly_def, Finset.sum_sub_distrib, map_sum]
      rw [show Q_eps = Q_bar + Q_p from rfl, quadGramPoly_add, hQp_poly]
      have hg₁' : quadGramPoly Q_bar = (∑ β : TensorGrid n, gPoly T β) + g₁ + g₂ := by
        linear_combination hqb
      have hpeq' : p_tilde = -g₁ + C C_pen * ∑ α : Ω, (X α.1 - C (noisyObs T_hat ε α)) ^ 2 -
          C rem := by linear_combination -hpeq
      rw [hg₁', hpeq', show C ρ_eps = C (∑ β : TensorGrid n, T β ^ 2) + C rem by
        simp [ρ_eps, map_add]]
      linear_combination hgsum
    rw [heq_sub]; exact neg_mem hg₂
  have hobsT : ∀ α : Ω, T α.1 = T_hat α := (isExactCompletion_iff.mp hT).2
  have htrT : (Q_eps * completedLiftMatrix T).trace ≤
      K * (‖ε‖ + ‖ε‖ ^ 2 * C_pen + 1 / C_pen) := by
    rw [trace_mul_completedLiftMatrix, show Q_eps = Q_bar + Q_p from rfl, quadGramPoly_add,
      map_add, eval_quadGramPoly, hQ_ker, dotProduct_zero, zero_add, hQp_poly]
    exact (le_abs_self _).trans (hpt_eval T hobsT)
  have hfeasT : IsFeasibleSDPN (completedLiftMatrix T) :=
    isFeasibleSDPN_completedLiftMatrix (isRankOneTensor_def T ▸ (isExactCompletion_iff.mp hT).1).2
  have htrX : (Q_eps * X_opt).trace ≤ K * (‖ε‖ + ‖ε‖ ^ 2 * C_pen + 1 / C_pen) := by
    have hx1 := trace_mul_eq_sdpNoisyObj_sub hdual (isOptimalSDPN_iff.mp hOpt).1
    have hx2 := trace_mul_eq_sdpNoisyObj_sub hdual hfeasT
    have hle := (isOptimalSDPN_iff.mp hOpt).2 _ hfeasT
    linarith [htrT]
  exact ⟨Q_eps, ρ_eps, hdual, by simpa [Q_eps] using hQp_psd, htrT, htrX⟩

/-! ### 3. Frobenius stability of `(SDP-N)` -/

private lemma frobenius_norm_vecMulVec {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ‖Matrix.vecMulVec a b‖ = ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  rw [Matrix.frobenius_norm_def, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp only [Matrix.vecMulVec_apply, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hprod : (∑ i, ∑ j, a i ^ 2 * b j ^ 2) = (∑ i, a i ^ 2) * (∑ j, b j ^ 2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  have hs : ∀ i j, (a i * b j) ^ 2 = a i ^ 2 * b j ^ 2 := fun i j ↦ by ring
  simp_rw [hs, hprod, ← Real.sqrt_eq_rpow]
  exact Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _

private lemma posSemidef_eq_sum_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    M = ∑ j : ι, hM.isHermitian.eigenvalues j •
      Matrix.vecMulVec ⇑(hM.isHermitian.eigenvectorBasis j)
        ⇑(hM.isHermitian.eigenvectorBasis j) := by
  have hspec := hM.isHermitian.spectral_theorem
  ext p q
  conv_lhs => rw [hspec]
  simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply,
    RCLike.ofReal_real_eq_id, id_eq, Matrix.star_apply, star_trivial,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma posSemidef_eigenvalues_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (i : ι) : 0 ≤ hM.isHermitian.eigenvalues i := by
  rw [Matrix.IsHermitian.eigenvalues_eq, RCLike.re_to_real]
  simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg _

private lemma spectral_gap_basis_of_rank_gridSize {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ k : Fin d, 0 < n k) {T : TensorGrid n → ℝ}
    {Q_bar : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ} (hQ : Q_bar.PosSemidef)
    (hrank : Q_bar.rank = gridSize n) (hker : Q_bar.mulVec (liftedVec T) = 0) :
    ∃ (τ_bar : ℝ) (i₀ : Unit ⊕ TensorGrid n), 0 < τ_bar ∧
      hQ.isHermitian.eigenvalues i₀ = 0 ∧
      (∀ i ≠ i₀, τ_bar ≤ hQ.isHermitian.eigenvalues i) ∧
      ∃ s₀ : ℝ, s₀ ≠ 0 ∧
        liftedVec T = s₀ • ⇑(hQ.isHermitian.eigenvectorBasis i₀) ∧
        1 / s₀ ^ 2 = ⇑(hQ.isHermitian.eigenvectorBasis i₀) (.inl ()) ^ 2 := by
  classical
  let hH := hQ.isHermitian
  let S_pos : Finset (Unit ⊕ TensorGrid n) := Finset.univ.filter fun i ↦ hH.eigenvalues i ≠ 0
  have hS_card : S_pos.card = gridSize n := by
    rw [← hrank, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hZ_card : (Finset.univ \ S_pos).card = 1 := by
    have hsub := Finset.card_sdiff_add_card_inter Finset.univ S_pos
    rw [Finset.univ_inter, Finset.card_univ, Fintype.card_sum, Fintype.card_unique,
      card_tensorGrid, hS_card] at hsub
    omega
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hZ_card
  have hi₀_mem : i₀ ∈ Finset.univ \ S_pos := hi₀_eq ▸ Finset.mem_singleton_self i₀
  have hi₀_eig : hH.eigenvalues i₀ = 0 := by
    simpa [S_pos] using (Finset.mem_sdiff.mp hi₀_mem).2
  have hgrid_pos : 0 < gridSize n := by
    rw [gridSize_def]; exact Finset.prod_pos fun k _ ↦ hn k
  have hS_ne : S_pos.Nonempty := Finset.card_pos.mp (hS_card.symm ▸ hgrid_pos)
  let τ_bar := S_pos.inf' hS_ne hH.eigenvalues
  have hτ_pos : 0 < τ_bar := (Finset.lt_inf'_iff hS_ne).mpr fun i hi ↦
    lt_of_le_of_ne (posSemidef_eigenvalues_nonneg hQ i)
      ((Finset.mem_filter.mp hi).2).symm
  have hτ_le : ∀ i ≠ i₀, τ_bar ≤ hH.eigenvalues i := fun i hi ↦ by
    refine Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h0 ↦ hi ?_⟩)
    have him : i ∈ Finset.univ \ S_pos :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, by simp [S_pos, h0]⟩
    rw [hi₀_eq, Finset.mem_singleton] at him; exact him
  have hrank_null := LinearMap.finrank_range_add_finrank_ker Q_bar.mulVecLin
  change Q_bar.rank + Module.finrank ℝ (LinearMap.ker Q_bar.mulVecLin) = _ at hrank_null
  rw [hrank, Module.finrank_pi, Fintype.card_sum, Fintype.card_unique, card_tensorGrid]
    at hrank_null
  let b0 : Unit ⊕ TensorGrid n → ℝ := ⇑(hH.eigenvectorBasis i₀)
  have hb0_ker : b0 ∈ LinearMap.ker Q_bar.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hH.mulVec_eigenvectorBasis i₀, hi₀_eig,
      zero_smul]
  have hb0_ne : b0 ≠ 0 := by
    intro h0
    have hn1 := hH.eigenvectorBasis.orthonormal.1 i₀
    have hz : hH.eigenvectorBasis i₀ = 0 := by ext i; exact congrFun h0 i
    rw [hz, norm_zero] at hn1
    norm_num at hn1
  have hkeq : Submodule.span ℝ {b0} = LinearMap.ker Q_bar.mulVecLin :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hb0_ker)
      (by rw [finrank_span_singleton hb0_ne]; omega)
  obtain ⟨s₀, hs₀⟩ := Submodule.mem_span_singleton.mp (hkeq ▸ LinearMap.mem_ker.mpr hker)
  have hs0_ne : s₀ ≠ 0 := by
    intro h0; subst h0; simp only [zero_smul] at hs₀
    simpa using congrFun hs₀ (.inl ())
  have hs0_inl : s₀ * b0 (.inl ()) = 1 := by
    have h1 := congrFun hs₀ (.inl ()); simpa [liftedVec_inl] using h1
  refine ⟨τ_bar, i₀, hτ_pos, hi₀_eig, hτ_le, s₀, hs0_ne, hs₀.symm, ?_⟩
  have hb0_inl_ne : b0 (.inl ()) ≠ 0 := right_ne_zero_of_mul_eq_one hs0_inl
  rw [show 1 / s₀ ^ 2 = (1 / s₀) ^ 2 by ring,
    show 1 / s₀ = b0 (.inl ()) by field_simp [hs0_ne, hb0_inl_ne]; linarith]

private lemma abs_entry_le_frobenius_norm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (i j : ι) :
    |M i j| ≤ ‖M‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have h1 : |M i j| ^ 2 ≤ ∑ b : ι, ‖M i b‖ ^ (2 : ℝ) := by
    have := Finset.single_le_sum (f := fun b : ι ↦ ‖M i b‖ ^ (2 : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_univ j)
    simpa only [Real.norm_eq_abs, Real.rpow_two] using this
  have h2 : (∑ b : ι, ‖M i b‖ ^ (2 : ℝ)) ≤ ∑ a : ι, ∑ b : ι, ‖M a b‖ ^ (2 : ℝ) :=
    Finset.single_le_sum (f := fun a : ι ↦ ∑ b : ι, ‖M a b‖ ^ (2 : ℝ))
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)
  exact Real.le_sqrt_of_sq_le (h1.trans h2)

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩

private lemma trace_posSemidef_mul_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace = ∑ j, hB.isHermitian.eigenvalues j *
      ∑ i, hA.isHermitian.eigenvalues i *
        (hA.isHermitian.eigenvectorBasis.repr (hB.isHermitian.eigenvectorBasis j) i) ^ 2 := by
  let b := hA.isHermitian.eigenvectorBasis
  let bX := hB.isHermitian.eigenvectorBasis
  conv_lhs => rw [posSemidef_eq_sum_vecMulVec hB]
  rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; congr 1
  conv_lhs => rw [posSemidef_eq_sum_vecMulVec hA]
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; congr 1
  have htr_vv : (Matrix.vecMulVec ⇑(b i) ⇑(b i) *
      Matrix.vecMulVec ⇑(bX j) ⇑(bX j)).trace = (inner ℝ (b i) (bX j)) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, sq]
    calc ∑ a, ∑ c, (b i a * b i c) * (bX j c * bX j a)
        = ∑ a, (b i a * bX j a) * ∑ c, b i c * bX j c := Finset.sum_congr rfl fun a _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
      _ = (∑ a, b i a * bX j a) * ∑ c, b i c * bX j c := (Finset.sum_mul _ _ _).symm
      _ = (∑ a, bX j a * b i a) * ∑ c, bX j c * b i c := by
            congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [htr_vv, b.repr_apply_apply]

private lemma frobenius_norm_sub_le_of_rank_gridSize_bound {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ k : Fin d, 0 < n k) {T : TensorGrid n → ℝ}
    {Q_bar : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ} (hQ : Q_bar.PosSemidef)
    (hrank : Q_bar.rank = gridSize n) (hker : Q_bar.mulVec (liftedVec T) = 0)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) :
    ∃ K_Q : ℝ, 0 < K_Q ∧ ∀ (X_opt : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ)
      {δ : ℝ}, 0 ≤ δ → X_opt.PosSemidef → X_opt (.inl ()) (.inl ()) = 1 →
      (Q_bar * X_opt).trace ≤ M₁ * δ →
      X_opt.trace ≤ (completedLiftMatrix T).trace + M₁ * δ →
      ‖completedLiftMatrix T - X_opt‖ ≤ K_Q * chiMap δ := by
  classical
  obtain ⟨τ_bar, i₀, hτ_pos, hi₀_eig, hτ_le, s₀, hs0_ne, hs0_eq, _⟩ :=
    spectral_gap_basis_of_rank_gridSize hn hQ hrank hker
  let b := hQ.isHermitian.eigenvectorBasis
  let trT : ℝ := (completedLiftMatrix T).trace
  have htrT_nn : 0 ≤ trT := (posSemidef_completedLiftMatrix T).trace_nonneg
  let c₂ : ℝ := 2 * Real.sqrt (M₁ / τ_bar) * (Real.sqrt trT + Real.sqrt M₁)
  let c₃ : ℝ := M₁ / τ_bar
  let K_Q : ℝ := (c₂ + c₃) * (‖completedLiftMatrix T‖ + 1) + 1
  have hc₂_nn : 0 ≤ c₂ := by positivity
  have hc₃_nn : 0 ≤ c₃ := by positivity
  refine ⟨K_Q, by positivity, fun X_opt δ hδ hX_psd hX_00 hQX_tr hX_tr ↦ ?_⟩
  let bX := hX_psd.isHermitian.eigenvectorBasis
  let lam := hX_psd.isHermitian.eigenvalues
  have hlam_nn : ∀ j, 0 ≤ lam j := posSemidef_eigenvalues_nonneg hX_psd
  let S_pos := Finset.univ.erase i₀
  let p₀ : (Unit ⊕ TensorGrid n) → (Unit ⊕ TensorGrid n → ℝ) :=
    fun j ↦ (b.repr (bX j) i₀) • (⇑(b i₀) : Unit ⊕ TensorGrid n → ℝ)
  let p_perp : (Unit ⊕ TensorGrid n) → (Unit ⊕ TensorGrid n → ℝ) :=
    fun j ↦ ∑ i ∈ S_pos, (b.repr (bX j) i) • (⇑(b i) : Unit ⊕ TensorGrid n → ℝ)
  have hu_split : ∀ j, (⇑(bX j) : Unit ⊕ TensorGrid n → ℝ) = p₀ j + p_perp j := fun j ↦ by
    have hrepr : bX j = (b.repr (bX j) i₀) • b i₀ + ∑ i ∈ S_pos, (b.repr (bX j) i) • b i := by
      have hs := b.sum_repr (bX j)
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at hs
      exact hs.symm
    have hof := congrArg WithLp.ofLp hrepr
    simpa [p₀, p_perp, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum] using hof
  have hnorm_p0 : ∀ j, ‖WithLp.toLp 2 (p₀ j)‖ ≤ 1 := fun j ↦ by
    have hnorm1 : ‖bX j‖ = 1 := bX.orthonormal.1 j
    have hnorm_sq : ∑ i, (b.repr (bX j) i) ^ 2 = 1 := by
      have := congrArg (· ^ 2) (b.repr.norm_map (bX j))
      rw [hnorm1, one_pow, EuclideanSpace.norm_sq_eq] at this
      simpa [Real.norm_eq_abs, sq_abs] using this
    have hsingle : (b.repr (bX j) i₀) ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun i ↦ (b.repr (bX j) i) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ i₀)).trans_eq hnorm_sq
    have hp0_norm : ‖WithLp.toLp 2 (p₀ j)‖ = |b.repr (bX j) i₀| := by
      rw [show WithLp.toLp 2 (p₀ j) = (b.repr (bX j) i₀) • b i₀ by rfl,
        norm_smul, Real.norm_eq_abs, b.orthonormal.1 i₀, mul_one]
    rw [hp0_norm, ← abs_one]; exact sq_le_sq.mp (by simpa using hsingle)
  have hnorm_pp_sq : ∀ j, ‖WithLp.toLp 2 (p_perp j)‖ ^ 2 = ∑ i ∈ S_pos, (b.repr (bX j) i) ^ 2 :=
    fun j ↦ by
      have hlp : WithLp.toLp 2 (p_perp j) = ∑ i ∈ S_pos, (b.repr (bX j) i) • b i := by
        ext x; simp [p_perp, WithLp.ofLp_sum, WithLp.ofLp_smul]
      rw [hlp, ← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
      simp [sq]
  have hQX_expand : (Q_bar * X_opt).trace =
      ∑ j, lam j * ∑ i, hQ.isHermitian.eigenvalues i * (b.repr (bX j) i) ^ 2 :=
    trace_posSemidef_mul_posSemidef hQ hX_psd
  have hE_le : ∑ j, lam j * ‖WithLp.toLp 2 (p_perp j)‖ ^ 2 ≤ (Q_bar * X_opt).trace / τ_bar := by
    rw [le_div_iff₀ hτ_pos, Finset.sum_mul, hQX_expand]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [mul_assoc, mul_comm _ τ_bar]
    refine mul_le_mul_of_nonneg_left ?_ (hlam_nn j)
    rw [hnorm_pp_sq, Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    rw [hi₀_eig, zero_mul, zero_add]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
      (hτ_le i (Finset.ne_of_mem_erase hi)) (sq_nonneg _)
  let E : ℝ := ∑ j, lam j * ‖WithLp.toLp 2 (p_perp j)‖ ^ 2
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hlam_nn j) (sq_nonneg _)
  have hE_bound : E ≤ c₃ * δ :=
    hE_le.trans ((div_le_div_of_nonneg_right hQX_tr hτ_pos.le).trans_eq (by dsimp [c₃]; ring))
  let U₁ := ∑ j, lam j • Matrix.vecMulVec (p₀ j) (p₀ j)
  let U₂ := ∑ j, lam j • (Matrix.vecMulVec (p₀ j) (p_perp j) +
    Matrix.vecMulVec (p_perp j) (p₀ j))
  let U₃ := ∑ j, lam j • Matrix.vecMulVec (p_perp j) (p_perp j)
  have hX_split : X_opt = U₁ + U₂ + U₃ := by
    conv_lhs => rw [posSemidef_eq_sum_vecMulVec hX_psd]
    simp only [U₁, U₂, U₃, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_add, ← smul_add]; congr 1
    ext x y
    have hsp : (hX_psd.isHermitian.eigenvectorBasis j).ofLp = p₀ j + p_perp j := hu_split j
    simp only [Matrix.vecMulVec_apply, Matrix.add_apply, hsp, Pi.add_apply]
    ring
  let lam_tilde : ℝ := ∑ j, lam j * (b.repr (bX j) i₀) ^ 2 / s₀ ^ 2
  have hU₁_eq : U₁ = lam_tilde • completedLiftMatrix T := by
    have hvv : Matrix.vecMulVec (⇑(b i₀) : Unit ⊕ TensorGrid n → ℝ) ⇑(b i₀) =
        (1 / s₀ ^ 2) • completedLiftMatrix T := by
      have hb_eq : (⇑(b i₀) : Unit ⊕ TensorGrid n → ℝ) = (1 / s₀) • liftedVec T := by
        rw [hs0_eq, smul_smul, one_div_mul_cancel hs0_ne, one_smul]
      ext x y
      simp [hb_eq, completedLiftMatrix_apply, Matrix.vecMulVec_apply]; ring
    simp only [U₁, lam_tilde, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp0_vv : Matrix.vecMulVec (p₀ j) (p₀ j) =
        ((b.repr (bX j) i₀) ^ 2 / s₀ ^ 2) • completedLiftMatrix T := by
      ext x y
      have hxy := congrFun (congrFun hvv x) y
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply] at hxy
      simp only [p₀, Pi.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.smul_apply]
      calc (b.repr (bX j) i₀ * b i₀ x) * (b.repr (bX j) i₀ * b i₀ y)
          = (b.repr (bX j) i₀) ^ 2 * (b i₀ x * b i₀ y) := by ring
        _ = (b.repr (bX j) i₀) ^ 2 * ((1 / s₀ ^ 2) * completedLiftMatrix T x y) := by rw [hxy]
        _ = (b.repr (bX j) i₀) ^ 2 / s₀ ^ 2 * completedLiftMatrix T x y := by ring
    rw [hp0_vv, smul_smul]; congr 1; ring
  have hU₃_norm : ‖U₃‖ ≤ E := (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hlam_nn j),
      frobenius_norm_vecMulVec, ← sq]
  have hX_tr_sum : X_opt.trace = ∑ j, lam j := by
    simpa using hX_psd.isHermitian.trace_eq_sum_eigenvalues
  have hU₂_cs : (∑ j, lam j * ‖WithLp.toLp 2 (p_perp j)‖) ^ 2 ≤ (∑ j, lam j) * E := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Unit ⊕ TensorGrid n))
      (fun j ↦ Real.sqrt (lam j)) (fun j ↦ Real.sqrt (lam j) * ‖WithLp.toLp 2 (p_perp j)‖)
    have hl : (∑ j, Real.sqrt (lam j) * (Real.sqrt (lam j) * ‖WithLp.toLp 2 (p_perp j)‖)) =
        ∑ j, lam j * ‖WithLp.toLp 2 (p_perp j)‖ := Finset.sum_congr rfl fun j _ ↦ by
      rw [← mul_assoc, Real.mul_self_sqrt (hlam_nn j)]
    have hr1 : (∑ j, Real.sqrt (lam j) ^ 2) = ∑ j, lam j := Finset.sum_congr rfl fun j _ ↦
      Real.sq_sqrt (hlam_nn j)
    have hr2 : (∑ j, (Real.sqrt (lam j) * ‖WithLp.toLp 2 (p_perp j)‖) ^ 2) = E :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hlam_nn j)]
    rwa [hl, hr1, hr2] at hcs
  have hU₂_norm : ‖U₂‖ ≤ 2 * Real.sqrt ((∑ j, lam j) * E) := by
    have h1 : ‖U₂‖ ≤ 2 * ∑ j, lam j * ‖WithLp.toLp 2 (p_perp j)‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hlam_nn j)]
      have hadd : ‖Matrix.vecMulVec (p₀ j) (p_perp j) + Matrix.vecMulVec (p_perp j) (p₀ j)‖ ≤
          2 * ‖WithLp.toLp 2 (p_perp j)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [frobenius_norm_vecMulVec, frobenius_norm_vecMulVec,
          mul_comm (‖WithLp.toLp 2 (p_perp j)‖)]
        have hle := mul_le_mul_of_nonneg_right (hnorm_p0 j) (norm_nonneg (WithLp.toLp 2 (p_perp j)))
        linarith
      calc lam j * ‖Matrix.vecMulVec (p₀ j) (p_perp j) + Matrix.vecMulVec (p_perp j) (p₀ j)‖
          ≤ lam j * (2 * ‖WithLp.toLp 2 (p_perp j)‖) :=
            mul_le_mul_of_nonneg_left hadd (hlam_nn j)
        _ = 2 * (lam j * ‖WithLp.toLp 2 (p_perp j)‖) := by ring
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hU₂_cs) two_pos.le)
  have htr_le' : ∑ j, lam j ≤ trT + M₁ * δ := hX_tr_sum ▸ hX_tr
  have hchi_nn : 0 ≤ chiMap δ := by
    rw [chiMap_apply]; exact add_nonneg hδ (Real.sqrt_nonneg δ)
  have hU₃_chi : ‖U₃‖ ≤ c₃ * chiMap δ := hU₃_norm.trans <| hE_bound.trans <|
    mul_le_mul_of_nonneg_left (by rw [chiMap_apply]; linarith [Real.sqrt_nonneg δ]) hc₃_nn
  have hU₂_chi : ‖U₂‖ ≤ c₂ * chiMap δ := by
    have hs1 : (∑ j, lam j) * E ≤ (trT + M₁ * δ) * (c₃ * δ) :=
      mul_le_mul htr_le' hE_bound hE_nn (by positivity)
    have hs2 : Real.sqrt ((trT + M₁ * δ) * (c₃ * δ)) ≤
        Real.sqrt c₃ * (Real.sqrt trT + Real.sqrt M₁) * chiMap δ := by
      have hsplit : (trT + M₁ * δ) * (c₃ * δ) = (c₃ * trT) * δ + (c₃ * M₁) * δ ^ 2 := by ring
      rw [hsplit]
      refine (sqrt_add_le (by positivity) (by positivity)).trans ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hδ]
      have h1 : Real.sqrt c₃ * Real.sqrt trT * Real.sqrt δ ≤
          Real.sqrt c₃ * Real.sqrt trT * chiMap δ :=
        mul_le_mul_of_nonneg_left (by rw [chiMap_apply]; linarith [hδ]) (by positivity)
      have h2 : Real.sqrt c₃ * Real.sqrt M₁ * δ ≤ Real.sqrt c₃ * Real.sqrt M₁ * chiMap δ :=
        mul_le_mul_of_nonneg_left (by rw [chiMap_apply]; linarith [Real.sqrt_nonneg δ])
          (by positivity)
      linarith
    have hs0 := (Real.sqrt_le_sqrt hs1).trans hs2
    dsimp only [c₂, c₃] at hs0 ⊢
    linarith [hU₂_norm]
  have hlam_diff : |1 - lam_tilde| ≤ (c₂ + c₃) * chiMap δ := by
    have h00 := congrFun (congrFun hX_split (.inl ())) (.inl ())
    rw [hX_00, Matrix.add_apply, Matrix.add_apply, hU₁_eq, Matrix.smul_apply, smul_eq_mul,
      completedLiftMatrix_apply, liftedVec_inl, mul_one, mul_one] at h00
    have hsub : 1 - lam_tilde = U₂ (.inl ()) (.inl ()) + U₃ (.inl ()) (.inl ()) := by linarith
    rw [hsub]
    refine (abs_add_le _ _).trans ?_
    have h2 := (abs_entry_le_frobenius_norm U₂ (.inl ()) (.inl ())).trans hU₂_chi
    have h3 := (abs_entry_le_frobenius_norm U₃ (.inl ()) (.inl ())).trans hU₃_chi
    linarith
  have hdiff_eq : completedLiftMatrix T - X_opt =
      (1 - lam_tilde) • completedLiftMatrix T - U₂ - U₃ := by
    rw [hX_split, hU₁_eq, sub_smul, one_smul]; abel
  rw [hdiff_eq]
  have htri : ‖(1 - lam_tilde) • completedLiftMatrix T - U₂ - U₃‖ ≤
      |1 - lam_tilde| * ‖completedLiftMatrix T‖ + ‖U₂‖ + ‖U₃‖ := by
    have h1 := norm_sub_le ((1 - lam_tilde) • completedLiftMatrix T - U₂) U₃
    have h2 := norm_sub_le ((1 - lam_tilde) • completedLiftMatrix T) U₂
    rw [norm_smul, Real.norm_eq_abs] at h2
    linarith
  refine htri.trans ?_
  have hmul := mul_le_mul_of_nonneg_right hlam_diff (norm_nonneg (completedLiftMatrix T))
  dsimp only [K_Q]
  calc |1 - lam_tilde| * ‖completedLiftMatrix T‖ + ‖U₂‖ + ‖U₃‖
      ≤ (c₂ + c₃) * chiMap δ * ‖completedLiftMatrix T‖ + c₂ * chiMap δ + c₃ * chiMap δ := by
        linarith [hmul, hU₂_chi, hU₃_chi]
    _ = (c₂ + c₃) * (‖completedLiftMatrix T‖ + 1) * chiMap δ := by ring
    _ ≤ (c₂ + c₃) * (‖completedLiftMatrix T‖ + 1) * chiMap δ + chiMap δ :=
        le_add_of_nonneg_right hchi_nn
    _ = ((c₂ + c₃) * (‖completedLiftMatrix T‖ + 1) + 1) * chiMap δ := by ring

/-- Stability of the penalized noisy SDP relaxation `(SDP-N)` under square-restricted propagation
(Theorem 6, `thm:sdpp_stable`): there exist `C₀ > 0` and `K > 0` depending only on the noiseless
instance such that for every `C_pen ≥ C₀`, noise vector `ε : Ω → ℝ`, and optimal solution `X_opt`
of `(SDP-N)`, the Frobenius error satisfies
`‖completedLiftMatrix T - X_opt‖ ≤ K * chiMap (‖ε‖ + ‖ε‖ ^ 2 * C_pen + 1 / C_pen)`. -/
theorem frobenius_sub_le_chiMap_of_isOptimalSDPN {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ k : Fin d, 0 < n k) {Ω : Finset (TensorGrid n)} {T_hat : Ω → ℝ}
    {T : TensorGrid n → ℝ} (hSR : SatisfiesSRProp Ω)
    (hT : IsExactCompletion Ω T_hat T) (hT_ne : ∀ α : Ω, T_hat α ≠ 0) :
    ∃ (C₀ K : ℝ), 0 < C₀ ∧ 0 < K ∧ ∀ ⦃C_pen : ℝ⦄, C₀ ≤ C_pen → ∀ (ε : Ω → ℝ)
      (X_opt : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ),
      IsOptimalSDPN (noisyObs T_hat ε) C_pen X_opt →
      ‖completedLiftMatrix T - X_opt‖ ≤ K * chiMap (‖ε‖ + ‖ε‖ ^ 2 * C_pen + 1 / C_pen) := by
  obtain ⟨Q_bar, hQ_psd, hQ_rank, hQ_ker, C₀, K_d, hC0_pos, hKd_pos, hdual⟩ :=
    exists_dual_feasible_sdpn_bound hSR hT hT_ne
  let M₁ : ℝ := max K_d (Ω.card : ℝ)
  have hM₁_nn : 0 ≤ M₁ := le_trans hKd_pos.le (le_max_left _ _)
  obtain ⟨K_Q, hKQ_pos, hstab⟩ :=
    frobenius_norm_sub_le_of_rank_gridSize_bound hn hQ_psd hQ_rank hQ_ker hM₁_nn
  refine ⟨C₀, K_Q, hC0_pos, hKQ_pos, fun C_pen hC ε X_opt hOpt ↦ ?_⟩
  have hC_pos : 0 < C_pen := lt_of_lt_of_le hC0_pos hC
  obtain ⟨Q_eps, _, _, hQ_diff, _, hQeps_tr⟩ := hdual hC ε X_opt hOpt
  obtain ⟨hX_feas, hX_min⟩ := isOptimalSDPN_iff.mp hOpt
  obtain ⟨hX_psd, hX_00, _⟩ := isFeasibleSDPN_iff.mp hX_feas
  let δ : ℝ := ‖ε‖ + ‖ε‖ ^ 2 * C_pen + 1 / C_pen
  have hδ_nn : 0 ≤ δ := by positivity
  have hQbar_tr : (Q_bar * X_opt).trace ≤ M₁ * δ := by
    have hdiff_nn : 0 ≤ ((Q_eps - Q_bar) * X_opt).trace := hQ_diff.trace_mul_nonneg hX_psd
    rw [Matrix.sub_mul, Matrix.trace_sub, sub_nonneg] at hdiff_nn
    exact hdiff_nn.trans (hQeps_tr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ_nn))
  have hfeasT : IsFeasibleSDPN (completedLiftMatrix T) :=
    isFeasibleSDPN_completedLiftMatrix (isRankOneTensor_def T ▸ (isExactCompletion_iff.mp hT).1).2
  have hX_tr : X_opt.trace ≤ (completedLiftMatrix T).trace + M₁ * δ := by
    have htr_eq : ∀ M : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ,
        M (.inl ()) (.inl ()) = 1 → M.trace = 1 + (lowerRightBlock M).trace := fun M h00 ↦ by
      simp [Matrix.trace, Fintype.sum_sum_type, PUnit.default_eq_unit, h00, lowerRightBlock_apply]
    have hT00 : completedLiftMatrix T (.inl ()) (.inl ()) = 1 := by simp
    have hobj_T : sdpNoisyObj (noisyObs T_hat ε) C_pen (completedLiftMatrix T) ≤
        (lowerRightBlock (completedLiftMatrix T)).trace + (Ω.card : ℝ) * (‖ε‖ ^ 2 * C_pen) := by
      rw [sdpNoisyObj_apply]
      have hobsT : ∀ α : Ω, T α.1 = T_hat α := (isExactCompletion_iff.mp hT).2
      have hsum : ∑ α : Ω, (completedLiftMatrix T (.inr α.1) (.inr α.1) -
          2 * noisyObs T_hat ε α * completedLiftMatrix T (.inr α.1) (.inl ()) +
          noisyObs T_hat ε α ^ 2) ≤ (Ω.card : ℝ) * ‖ε‖ ^ 2 := by
        refine (Finset.sum_le_sum (g := fun _ : Ω ↦ ‖ε‖ ^ 2) fun α _ ↦ ?_).trans_eq (by simp)
        simp only [completedLiftMatrix_apply, liftedVec_inr, liftedVec_inl, mul_one,
          noisyObs_apply, hobsT α]
        have he : |ε α| ≤ ‖ε‖ := norm_le_pi_norm ε α
        have hsq : T_hat α * T_hat α - 2 * (T_hat α + ε α) * T_hat α + (T_hat α + ε α) ^ 2 =
            ε α ^ 2 := by ring
        rw [hsq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) he 2
      have := mul_le_mul_of_nonneg_left hsum hC_pos.le
      linarith
    have hlr_le : (lowerRightBlock X_opt).trace ≤
        (lowerRightBlock (completedLiftMatrix T)).trace + (Ω.card : ℝ) * (‖ε‖ ^ 2 * C_pen) :=
      (lowerRightBlock_trace_le_sdpNoisyObj hC_pos hX_feas).trans
        ((hX_min _ hfeasT).trans hobj_T)
    have hcard_le : (Ω.card : ℝ) * (‖ε‖ ^ 2 * C_pen) ≤ M₁ * δ := by
      have h1 : ‖ε‖ ^ 2 * C_pen ≤ δ := by
        dsimp [δ]; linarith [norm_nonneg ε, one_div_nonneg.mpr hC_pos.le]
      exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ_nn)
    rw [htr_eq X_opt hX_00, htr_eq (completedLiftMatrix T) hT00]
    linarith
  exact hstab X_opt hδ_nn hX_psd hX_00 hQbar_tr hX_tr

/-- Specialization of Theorem 6 (`thm:sdpp_stable`) to penalty `C = 1 / ‖ε‖`: for sufficiently
small nonzero noise `0 < ‖ε‖ ≤ δ₀`, the Frobenius error of any optimal solution of `(SDP-N)` is
`O(√‖ε‖)`. -/
theorem frobenius_sub_le_sqrt_of_penalty_inv_norm {d : ℕ} {n : Fin d → ℕ}
    (hn : ∀ k : Fin d, 0 < n k) {Ω : Finset (TensorGrid n)} {T_hat : Ω → ℝ}
    {T : TensorGrid n → ℝ} (hSR : SatisfiesSRProp Ω)
    (hT : IsExactCompletion Ω T_hat T) (hT_ne : ∀ α : Ω, T_hat α ≠ 0) :
    ∃ (δ₀ K : ℝ), 0 < δ₀ ∧ 0 < K ∧ ∀ (ε : Ω → ℝ), 0 < ‖ε‖ → ‖ε‖ ≤ δ₀ →
      ∀ (X_opt : Matrix (Unit ⊕ TensorGrid n) (Unit ⊕ TensorGrid n) ℝ),
        IsOptimalSDPN (noisyObs T_hat ε) (1 / ‖ε‖) X_opt →
        ‖completedLiftMatrix T - X_opt‖ ≤ K * Real.sqrt ‖ε‖ := by
  obtain ⟨C₀, K₀, hC0_pos, hK0_pos, hstab⟩ :=
    frobenius_sub_le_chiMap_of_isOptimalSDPN hn hSR hT hT_ne
  refine ⟨min 1 (1 / C₀), K₀ * (3 + Real.sqrt 3), lt_min one_pos (one_div_pos.mpr hC0_pos),
    by positivity, fun ε hε_pos hε_le X_opt hOpt ↦ ?_⟩
  have hε_le1 : ‖ε‖ ≤ 1 := hε_le.trans (min_le_left _ _)
  have hC0_le : C₀ ≤ 1 / ‖ε‖ := by
    rw [le_div_iff₀ hε_pos]
    have h1 := hε_le.trans (min_le_right _ _)
    rw [le_div_iff₀ hC0_pos] at h1
    linarith
  have h1 := hstab hC0_le ε X_opt hOpt
  have harg : ‖ε‖ + ‖ε‖ ^ 2 * (1 / ‖ε‖) + 1 / (1 / ‖ε‖) = 3 * ‖ε‖ := by
    field_simp [hε_pos.ne']; ring
  rw [harg, chiMap_apply] at h1
  have hle_sq : ‖ε‖ ^ 2 ≤ ‖ε‖ := by
    simpa only [sq] using mul_le_of_le_one_right hε_pos.le hε_le1
  have hle_sqrt : ‖ε‖ ≤ Real.sqrt ‖ε‖ := by
    calc ‖ε‖ = Real.sqrt (‖ε‖ ^ 2) := (Real.sqrt_sq hε_pos.le).symm
      _ ≤ Real.sqrt ‖ε‖ := Real.sqrt_le_sqrt hle_sq
  have hchi_le : 3 * ‖ε‖ + Real.sqrt (3 * ‖ε‖) ≤ (3 + Real.sqrt 3) * Real.sqrt ‖ε‖ := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; linarith
  exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hchi_le hK0_pos.le)

/-! ### 4. Greedy low-rank updates (Algorithm 2) and symmetry averaging (Appendix B) -/

/-- Exact cumulative sum representation of Algorithm 2 (`alg:low-rank`): after `k` greedy steps,
`greedyLowRankStep solver T_hat k` equals the sum of the `k` rank-one residual reconstructions. -/
theorem greedyLowRankStep_eq_sum {d : ℕ} {n : Fin d → ℕ} {Ω : Finset (TensorGrid n)}
    (solver : (Ω → ℝ) → (TensorGrid n → ℝ)) (T_hat : Ω → ℝ) (k : ℕ) :
    greedyLowRankStep solver T_hat k =
      ∑ j : Fin k, solver (fun α ↦ T_hat α - greedyLowRankStep solver T_hat j.1 α.1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [greedyLowRankStep_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]

/-- Symmetry averaging invariance (Appendix B, `eq:relaxed_sym_cons`): every symmetric matrix `X`
satisfying the exact square constraints $X_{\alpha_1,\alpha_2} = X_{\alpha_3,\alpha_4}$ is a fixed
point of the mode-swap averaging operator `avgSymMatrix` whenever `0 < d`. -/
theorem avgSymMatrix_eq_self_of_isSquare_invariant {d : ℕ} (hd : 0 < d) {n : Fin d → ℕ}
    {X : Matrix (TensorGrid n) (TensorGrid n) ℝ} (hSymm : X.IsSymm)
    (hSq : ∀ α₁ α₂ α₃ α₄ : TensorGrid n, IsSquare α₁ α₂ α₃ α₄ → X α₁ α₂ = X α₃ α₄) :
    avgSymMatrix X = X := by
  classical
  ext α β
  rw [avgSymMatrix_apply]
  have hterm : ∀ i : Fin d, X (swapModePair i α β).1 (swapModePair i α β).2 = X α β := fun i ↦ by
    simp only [swapModePair_fst, swapModePair_snd]
    let α' : TensorGrid n := Function.update α i (β i)
    let β' : TensorGrid n := Function.update β i (α i)
    change X α' β' = X α β
    by_cases hi : α i = β i
    · have h1 : α' = α := by simp [α', ← hi]
      have h2 : β' = β := by simp [β', hi]
      rw [h1, h2]
    · by_cases hother : ∀ m : Fin d, m ≠ i → α m = β m
      · have h1 : α' = β := funext fun m ↦ by
          by_cases hm : m = i
          · subst hm; simp [α']
          · simp [α', hm, hother m hm]
        have h2 : β' = α := funext fun m ↦ by
          by_cases hm : m = i
          · subst hm; simp [β']
          · simp [β', hm, (hother m hm).symm]
        rw [h1, h2]; exact hSymm.apply α β
      · push Not at hother
        obtain ⟨j, hj_ne, hj_diff⟩ := hother
        have hsq : IsSquare α β α' β' := by
          refine isSquare_iff.mpr ⟨?_, fun m ↦ ?_, fun m ↦ ?_⟩
          · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
              or_false, not_false_eq_true, and_self, and_true, not_or]
            refine ⟨⟨fun h ↦ hi (congrFun h i), fun h ↦ hi (by simpa [α'] using congrFun h i),
              fun h ↦ hj_diff (by simpa [β', hj_ne] using congrFun h j)⟩,
              ⟨fun h ↦ hj_diff (by simpa [α', hj_ne] using (congrFun h j).symm),
                fun h ↦ hi (by simpa [β'] using (congrFun h i).symm)⟩,
              fun h ↦ hj_diff (by simpa [α', β', hj_ne] using congrFun h j)⟩
          · by_cases hm : m = i
            · subst hm; simp [α', β', max_comm]
            · simp [α', β', hm]
          · by_cases hm : m = i
            · subst hm; simp [α', β', min_comm]
            · simp [α', β', hm]
        exact (hSq α β α' β' hsq).symm
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  field_simp [hd0]

/-! ### 5. Joint non-vacuity of the noisy SDP stability hypotheses on `[2]^3` -/

/-- Joint non-vacuity witness for Theorem 6 (`thm:sdpp_stable`) on `![2, 2, 2]` with `example1Mask`,
`example1Obs`, and `example1Tensor`: all hypotheses hold jointly, an optimal solution of `(SDP-N)`
exists for every `C_pen > 0`, and the stability bound applies cleanly. -/
theorem noisySDP_joint_nonvacuity_example :
    ∃ (C₀ K : ℝ), 0 < C₀ ∧ 0 < K ∧ ∀ ⦃C_pen : ℝ⦄, C₀ ≤ C_pen → ∀ (ε : example1Mask → ℝ),
      ∃ X_opt : Matrix (Unit ⊕ TensorGrid ![2, 2, 2]) (Unit ⊕ TensorGrid ![2, 2, 2]) ℝ,
        IsOptimalSDPN (noisyObs example1Obs ε) C_pen X_opt ∧
        ‖completedLiftMatrix example1Tensor - X_opt‖ ≤
          K * chiMap (‖ε‖ + ‖ε‖ ^ 2 * C_pen + 1 / C_pen) := by
  have hn : ∀ k : Fin 3, 0 < (![2, 2, 2] : Fin 3 → ℕ) k := by decide
  obtain ⟨C₀, K, hC0, hK, hstab⟩ := frobenius_sub_le_chiMap_of_isOptimalSDPN hn
    satisfiesSRProp_example1Mask isExactCompletion_example1Tensor example1Obs_ne_zero
  refine ⟨C₀, K, hC0, hK, fun C_pen hC ε ↦ ?_⟩
  obtain ⟨X_opt, hOpt⟩ := exists_isOptimalSDPN (noisyObs example1Obs ε) (lt_of_lt_of_le hC0 hC)
  exact ⟨X_opt, hOpt, hstab hC ε X_opt hOpt⟩

end Papers.arxiv_2511_06062

