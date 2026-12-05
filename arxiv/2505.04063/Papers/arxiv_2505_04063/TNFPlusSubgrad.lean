module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiwen Zheng, Yifei Lou, Guoliang Tian,
   Chao Wang, "Tensor robust principal component analysis via the tensor nuclear over Frobenius
   norm", arXiv:2505.04063 (v1), https://arxiv.org/abs/2505.04063, DOI:
   https://doi.org/10.1007/s10915-025-02944-8. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_04063/README.md.
-/

public import Papers.arxiv_2505_04063.TNFPlusDescent

/-!
# Limiting Subgradient Estimate for TNF+-ADMM (`arXiv:2505.04063v1`, §4.2 & §C.2)

This module establishes Lemma 6 (`lem:partialTRPCA2`, eq. (29)) for the seven-block
TNF+-ADMM algorithm: at every iterate `C (k + 1)`, there exists a limiting subgradient
`W ∈ ∂L₂(C (k + 1))` with `‖W‖^2 ≤ κ₂ ‖C (k + 1) - C k‖^2` for a uniform constant `κ₂ > 0`.
-/

public section

namespace Papers.arxiv_2505_04063

open scoped BigOperators InnerProductSpace Matrix Topology
open Matrix

/-! ### Lemma 6 (`lem:partialTRPCA2`, eq. (29)) -/

private lemma tnfPlusLagrangian_step_Q_S {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Tensor3 n₁ n₂ n₃} {lam μ₁ μ₂ μ₃ : ℝ}
    (hlam : 0 ≤ lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    {C : ℕ → TNFPlusState n₁ n₂ n₃} (hseq : IsTNFPlusADMMSeq X lam μ₁ μ₂ μ₃ C)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (_hδ₂ : 0 < δ₂)
    (hA4H : ∀ k : ℕ, δ₁ ≤ ‖C k 1‖) (_hA4D : ∀ k : ℕ, δ₂ ≤ ‖C k 3‖) (k : ℕ) :
    ∃ (Q S : Tensor3 n₁ n₂ n₃),
      tensorSpectralNorm Q ≤ 1 ∧
      tFrobInner Q (ofVec (C (k + 1) 0)) = tensorNuclearNorm (ofVec (C (k + 1) 0)) ∧
      ‖C k 1‖⁻¹ • toVec Q + μ₁ • (C (k + 1) 0 - C k 1) + C k 4 +
        μ₂ • (C (k + 1) 0 + C k 2 - toVec X) + C k 5 = 0 ∧
      tFrobNorm S ≤ Real.sqrt (n₁ * n₂ * n₃ : ℝ) ∧
      toVec S ∈ VariationalAnalysis.frechetGrad
        (fun v : Tensor3Vec n₁ n₂ n₃ ↦ tensorL1Norm (ofVec v)) (C (k + 1) 2) ∧
      (lam * ‖C k 3‖⁻¹) • toVec S + μ₂ • (C (k + 1) 0 + C (k + 1) 2 - toVec X) + C k 5 +
        μ₃ • (C (k + 1) 2 - C k 3) + C k 6 = 0 := by
  rcases (isTNFPlusADMMSeq_def _ _ _ _ _ _).mp hseq k with
    ⟨hLmin, -, -, hEmin, -, -, -, -, -⟩
  have hCk1_ne : C k 1 ≠ 0 := norm_ne_zero_iff.mp (lt_of_lt_of_le hδ₁ (hA4H k)).ne'
  set x := C (k + 1)
  have hL_eq := (tnfPlusLagrangian_L_subproblem_eq_tSVT X lam μ₁ μ₂ μ₃ hμ₁ hμ₂ hCk1_ne
    (C k 2) (C k 3) (C k 4) (C k 5) (C k 6) (x 0)).mp hLmin
  set τ : ℝ := (μ₁ + μ₂)⁻¹ * ‖C k 1‖⁻¹
  set A_L : Tensor3 n₁ n₂ n₃ :=
    (μ₁ + μ₂)⁻¹ • (μ₁ • ofVec (C k 1) + μ₂ • (X - ofVec (C k 2)) -
      ofVec (C k 4) - ofVec (C k 5))
  have hτ : 0 < τ :=
    mul_pos (inv_pos.mpr (add_pos hμ₁ hμ₂)) (inv_pos.mpr (norm_pos_iff.mpr hCk1_ne))
  have hwQ := tSVT_dual_witness hτ A_L
  set Q : Tensor3 n₁ n₂ n₃ := τ⁻¹ • (A_L - tSVT τ A_L)
  have hQ_inn : tFrobInner Q (ofVec (x 0)) = tensorNuclearNorm (ofVec (x 0)) := by
    rw [hL_eq, ofVec_toVec]; exact hwQ.2.1
  have hQ_eq : ‖C k 1‖⁻¹ • toVec Q + μ₁ • (x 0 - C k 1) + C k 4 +
      μ₂ • (x 0 + C k 2 - toVec X) + C k 5 = 0 := by
    have h1 : toVec Q = ((μ₁ + μ₂) * ‖C k 1‖) • (toVec A_L - x 0) := by
      dsimp [Q]; rw [toVec_smul, toVec_sub, ← hL_eq]
      congr 1; dsimp [τ]; field_simp [(add_pos hμ₁ hμ₂).ne', (norm_pos_iff.mpr hCk1_ne).ne']
    have h2 : toVec A_L =
        (μ₁ + μ₂)⁻¹ • (μ₁ • C k 1 + μ₂ • (toVec X - C k 2) - C k 4 - C k 5) := by
      simp [A_L, toVec_add, toVec_sub, toVec_ofVec]
    have h3 : (μ₁ + μ₂) • (toVec A_L - x 0) =
        μ₁ • C k 1 + μ₂ • (toVec X - C k 2) - C k 4 - C k 5 - (μ₁ + μ₂) • x 0 := by
      rw [smul_sub, h2, smul_smul, mul_inv_cancel₀ (add_pos hμ₁ hμ₂).ne', one_smul]
    calc ‖C k 1‖⁻¹ • toVec Q + μ₁ • (x 0 - C k 1) + C k 4 +
          μ₂ • (x 0 + C k 2 - toVec X) + C k 5
        = ‖C k 1‖⁻¹ • (‖C k 1‖ • ((μ₁ + μ₂) • (toVec A_L - x 0))) +
            μ₁ • (x 0 - C k 1) + C k 4 + μ₂ • (x 0 + C k 2 - toVec X) + C k 5 := by
          rw [h1, mul_comm (μ₁ + μ₂) ‖C k 1‖, mul_smul]
      _ = ((μ₁ + μ₂) • (toVec A_L - x 0)) +
            μ₁ • (x 0 - C k 1) + C k 4 + μ₂ • (x 0 + C k 2 - toVec X) + C k 5 := by
          rw [smul_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hCk1_ne).ne', one_smul]
      _ = 0 := by rw [h3]; module
  have hE_eq := (tnfPlusLagrangian_E_subproblem_eq_tensorShrink X hlam μ₁ hμ₂ hμ₃
    (x 0) (x 1) (C k 3) (C k 4) (C k 5) (C k 6) (x 2)).mp hEmin
  set cE : ℝ := lam / ‖C k 3‖
  set μE : ℝ := μ₂ + μ₃
  set B_E : Tensor3 n₁ n₂ n₃ :=
    (μ₂ + μ₃)⁻¹ • (μ₂ • (X - ofVec (x 0)) + μ₃ • ofVec (C k 3) - ofVec (C k 5) - ofVec (C k 6))
  have hcE : 0 ≤ cE := div_nonneg hlam (norm_nonneg _)
  have hμE : 0 < μE := add_pos hμ₂ hμ₃
  obtain ⟨S, -, hS_frob, hS_grad, hS_bal⟩ := exists_frechetGrad_tensorL1Norm_of_min hcE hμE B_E
  have hdivE : cE / μE = lam / (μE * ‖C k 3‖) := by
    dsimp [cE]; rw [div_div, mul_comm ‖C k 3‖ μE]
  rw [hdivE] at hS_grad hS_bal
  have hS_grad' : toVec S ∈ VariationalAnalysis.frechetGrad
      (fun v : Tensor3Vec n₁ n₂ n₃ ↦ tensorL1Norm (ofVec v)) (x 2) := by
    rwa [hE_eq]
  have hS_eq : (lam * ‖C k 3‖⁻¹) • toVec S + μ₂ • (x 0 + x 2 - toVec X) + C k 5 +
      μ₃ • (x 2 - C k 3) + C k 6 = 0 := by
    have hbal := congrArg toVec hS_bal
    rw [toVec_smul, toVec_smul, toVec_sub, ← hE_eq] at hbal
    have hBE : toVec B_E = (μ₂ + μ₃)⁻¹ •
        (μ₂ • (toVec X - x 0) + μ₃ • C k 3 - C k 5 - C k 6) := by
      simp [B_E, toVec_add, toVec_sub, toVec_ofVec]
    have hmuE : μE • (toVec B_E - x 2) =
        μ₂ • (toVec X - x 0) + μ₃ • C k 3 - C k 5 - C k 6 - (μ₂ + μ₃) • x 2 := by
      dsimp [μE]; rw [smul_sub, hBE, smul_smul, mul_inv_cancel₀ hμE.ne', one_smul]
    rw [hmuE] at hbal
    calc (lam * ‖C k 3‖⁻¹) • toVec S + μ₂ • (x 0 + x 2 - toVec X) + C k 5 +
          μ₃ • (x 2 - C k 3) + C k 6
        = cE • toVec S + μ₂ • (x 0 + x 2 - toVec X) + C k 5 +
            μ₃ • (x 2 - C k 3) + C k 6 := by rfl
      _ = (μ₂ • (toVec X - x 0) + μ₃ • C k 3 - C k 5 - C k 6 - (μ₂ + μ₃) • x 2) +
            μ₂ • (x 0 + x 2 - toVec X) + C k 5 + μ₃ • (x 2 - C k 3) + C k 6 := by rw [hbal]
      _ = 0 := by module
  exact ⟨Q, S, hwQ.1, hQ_inn, hQ_eq, hS_frob, hS_grad', hS_eq⟩

private lemma tnfPlusLagrangian_nuc_ratio_ge {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {x : TNFPlusState n₁ n₂ n₃} {Q : Tensor3 n₁ n₂ n₃}
    (hx1 : x 1 ≠ 0) (hQ_spec : tensorSpectralNorm Q ≤ 1)
    (hQ_inn : tFrobInner Q (ofVec (x 0)) = tensorNuclearNorm (ofVec (x 0)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x,
      tensorNuclearNorm (ofVec (y 0)) / ‖y 1‖ - tensorNuclearNorm (ofVec (x 0)) / ‖x 1‖ -
        ⟪‖x 1‖⁻¹ • toVec Q, y 0 - x 0⟫_ℝ -
        ⟪-(tensorNuclearNorm (ofVec (x 0)) * ‖x 1‖⁻¹ ^ 3) • x 1, y 1 - x 1⟫_ℝ ≥
        -(ε / 3) * ‖y - x‖ := by
  have hx1_pos : 0 < ‖x 1‖ := norm_pos_iff.mpr hx1
  have hcont1 : ContinuousAt (fun y : TNFPlusState n₁ n₂ n₃ ↦ ‖y 1‖⁻¹) x :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 7 ↦ Tensor3Vec n₁ n₂ n₃) 1).continuousAt).norm).inv₀
      hx1_pos.ne'
  have hev_hpos : ∀ᶠ y : TNFPlusState n₁ n₂ n₃ in 𝓝 x, 0 < ‖y 1‖ :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 7 ↦ Tensor3Vec n₁ n₂ n₃) 1).continuousAt.norm).eventually
      (Ioi_mem_nhds hx1_pos)
  have hev_qinv : ∀ᶠ y : TNFPlusState n₁ n₂ n₃ in 𝓝 x,
      |‖y 1‖⁻¹ - ‖x 1‖⁻¹| * (‖toVec Q‖ + 1) ≤ ε / 6 := by
    have hε' : 0 < ε / (6 * (‖toVec Q‖ + 1)) := by positivity
    filter_upwards [hcont1.eventually (Metric.ball_mem_nhds (‖x 1‖⁻¹) hε')] with y hy
    rw [Real.dist_eq] at hy
    calc |‖y 1‖⁻¹ - ‖x 1‖⁻¹| * (‖toVec Q‖ + 1)
        ≤ (ε / (6 * (‖toVec Q‖ + 1))) * (‖toVec Q‖ + 1) :=
          mul_le_mul_of_nonneg_right hy.le (by positivity)
      _ = ε / 6 := by field_simp [(by positivity : ‖toVec Q‖ + 1 ≠ 0)]
  have hev_hinv : ∀ᶠ y : TNFPlusState n₁ n₂ n₃ in 𝓝 x,
      tensorNuclearNorm (ofVec (x 0)) * (‖y 1‖⁻¹ - ‖x 1‖⁻¹) -
        ⟪-(tensorNuclearNorm (ofVec (x 0)) * ‖x 1‖⁻¹ ^ 3) • x 1, y 1 - x 1⟫_ℝ ≥
        -(ε / 6) * ‖y - x‖ := by
    set c := tensorNuclearNorm (ofVec (x 0))
    have hc_nn : 0 ≤ c := tensorNuclearNorm_nonneg _
    have hε' : 0 < ε / (6 * (c + 1)) := by positivity
    have hlit := (hasFDerivAt_inv_norm hx1).isLittleO.bound hε'
    have hev1 : ∀ᶠ y : TNFPlusState n₁ n₂ n₃ in 𝓝 x,
        ‖‖y 1‖⁻¹ - ‖x 1‖⁻¹ -
          (InnerProductSpace.toDual ℝ (Tensor3Vec n₁ n₂ n₃) (-(‖x 1‖⁻¹ ^ 3 • x 1))) (y 1 - x 1)‖ ≤
          (ε / (6 * (c + 1))) * ‖y 1 - x 1‖ :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 7 ↦ Tensor3Vec n₁ n₂ n₃) 1).continuousAt).eventually
        hlit
    refine hev1.mono fun y hy ↦ ?_
    rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_le] at hy
    have hyn : ‖y 1 - x 1‖ ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) 1
    have h1 : ‖y 1‖⁻¹ - ‖x 1‖⁻¹ - ⟪-(‖x 1‖⁻¹ ^ 3 • x 1), y 1 - x 1⟫_ℝ ≥
        -(ε / (6 * (c + 1))) * ‖y - x‖ := by
      have hmul : (ε / (6 * (c + 1))) * ‖y 1 - x 1‖ ≤ (ε / (6 * (c + 1))) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_left hyn hε'.le
      linarith [hy.1]
    have hmul' : c * (ε / (6 * (c + 1))) ≤ ε / 6 := by
      have hdiv : c / (c + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have heq : c * (ε / (6 * (c + 1))) = (c / (c + 1)) * (ε / 6) := by
        field_simp [(by positivity : c + 1 ≠ 0)]
      rw [heq]; linarith [mul_le_mul_of_nonneg_right hdiv (show 0 ≤ ε / 6 by positivity)]
    have hid : c * (‖y 1‖⁻¹ - ‖x 1‖⁻¹) - ⟪-(c * ‖x 1‖⁻¹ ^ 3) • x 1, y 1 - x 1⟫_ℝ =
        c * (‖y 1‖⁻¹ - ‖x 1‖⁻¹ - ⟪-(‖x 1‖⁻¹ ^ 3 • x 1), y 1 - x 1⟫_ℝ) := by
      rw [show -(c * ‖x 1‖⁻¹ ^ 3) • x 1 = c • (-(‖x 1‖⁻¹ ^ 3 • x 1)) by module,
        inner_smul_left, starRingEnd_apply, star_trivial]
      ring
    rw [hid]
    nlinarith [mul_le_mul_of_nonneg_left h1 hc_nn, norm_nonneg (y - x)]
  filter_upwards [hev_hpos, hev_qinv, hev_hinv] with y hy_hpos hy_qinv hy_hinv
  have hdual : tensorNuclearNorm (ofVec (x 0)) + ⟪toVec Q, y 0 - x 0⟫_ℝ ≤
      tensorNuclearNorm (ofVec (y 0)) := by
    have h := tensorNuclearNorm_ge_of_dual hQ_spec hQ_inn (ofVec (y 0))
    have hinn : tFrobInner Q (ofVec (y 0) - ofVec (x 0)) = ⟪toVec Q, y 0 - x 0⟫_ℝ := by
      rw [← ofVec_sub]
      have hq : tFrobInner Q (ofVec (y 0 - x 0)) =
          tFrobInner (ofVec (toVec Q)) (ofVec (y 0 - x 0)) := by rw [ofVec_toVec]
      rw [hq, inner_ofVec]
    linarith [h, hinn]
  have hdiv1 : (tensorNuclearNorm (ofVec (y 0)) - tensorNuclearNorm (ofVec (x 0))) / ‖y 1‖ ≥
      ⟪toVec Q, y 0 - x 0⟫_ℝ / ‖y 1‖ :=
    div_le_div_of_nonneg_right (by linarith) hy_hpos.le
  have hsplit : ⟪toVec Q, y 0 - x 0⟫_ℝ / ‖y 1‖ - ⟪‖x 1‖⁻¹ • toVec Q, y 0 - x 0⟫_ℝ =
      (‖y 1‖⁻¹ - ‖x 1‖⁻¹) * ⟪toVec Q, y 0 - x 0⟫_ℝ := by
    rw [inner_smul_left, starRingEnd_apply, star_trivial]; ring
  have hcs1 : |(‖y 1‖⁻¹ - ‖x 1‖⁻¹) * ⟪toVec Q, y 0 - x 0⟫_ℝ| ≤ (ε / 6) * ‖y - x‖ := by
    rw [abs_mul]
    calc |‖y 1‖⁻¹ - ‖x 1‖⁻¹| * |⟪toVec Q, y 0 - x 0⟫_ℝ|
        ≤ |‖y 1‖⁻¹ - ‖x 1‖⁻¹| * (‖toVec Q‖ * ‖y 0 - x 0‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ ≤ |‖y 1‖⁻¹ - ‖x 1‖⁻¹| * ((‖toVec Q‖ + 1) * ‖y - x‖) := by
          gcongr
          · linarith
          · exact PiLp.norm_apply_le (y - x) 0
      _ = (|‖y 1‖⁻¹ - ‖x 1‖⁻¹| * (‖toVec Q‖ + 1)) * ‖y - x‖ := by ring
      _ ≤ (ε / 6) * ‖y - x‖ := mul_le_mul_of_nonneg_right hy_qinv (norm_nonneg _)
  have hid : tensorNuclearNorm (ofVec (y 0)) / ‖y 1‖ -
      tensorNuclearNorm (ofVec (x 0)) / ‖x 1‖ -
      ⟪‖x 1‖⁻¹ • toVec Q, y 0 - x 0⟫_ℝ -
      ⟪-(tensorNuclearNorm (ofVec (x 0)) * ‖x 1‖⁻¹ ^ 3) • x 1, y 1 - x 1⟫_ℝ =
      ((tensorNuclearNorm (ofVec (y 0)) - tensorNuclearNorm (ofVec (x 0))) / ‖y 1‖ -
        ⟪‖x 1‖⁻¹ • toVec Q, y 0 - x 0⟫_ℝ) +
      (tensorNuclearNorm (ofVec (x 0)) * (‖y 1‖⁻¹ - ‖x 1‖⁻¹) -
        ⟪-(tensorNuclearNorm (ofVec (x 0)) * ‖x 1‖⁻¹ ^ 3) • x 1, y 1 - x 1⟫_ℝ) := by
    ring
  linarith [hid, hdiv1, hsplit, (abs_le.mp hcs1).1, hy_hinv]

private lemma tnfPlusLagrangian_l1_ratio_ge {n₁ n₂ n₃ : ℕ}
    {lam δ₂ : ℝ} (hlam : 0 ≤ lam) (hδ₂ : 0 < δ₂)
    {x : TNFPlusState n₁ n₂ n₃} (hx3_ge : δ₂ ≤ ‖x 3‖)
    {S : Tensor3 n₁ n₂ n₃}
    (hS_grad : toVec S ∈ VariationalAnalysis.frechetGrad
      (fun v : Tensor3Vec n₁ n₂ n₃ ↦ tensorL1Norm (ofVec v)) (x 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x,
      lam * (tensorL1Norm (ofVec (y 2)) / ‖y 3‖) - lam * (tensorL1Norm (ofVec (x 2)) / ‖x 3‖) -
        ⟪(lam * ‖x 3‖⁻¹) • toVec S, y 2 - x 2⟫_ℝ -
        ⟪-(lam * tensorL1Norm (ofVec (x 2)) * ‖x 3‖⁻¹ ^ 3) • x 3, y 3 - x 3⟫_ℝ ≥
        -(ε / 3) * ‖y - x‖ := by
  have hx3_pos : 0 < ‖x 3‖ := lt_of_lt_of_le hδ₂ hx3_ge
  have hx3 : x 3 ≠ 0 := norm_ne_zero_iff.mp hx3_pos.ne'
  have hcont3 : ContinuousAt (fun y : TNFPlusState n₁ n₂ n₃ ↦ ‖y 3‖⁻¹) x :=
    (((PiLp.continuous_apply 2 (fun _ : Fin 7 ↦ Tensor3Vec n₁ n₂ n₃) 3).continuousAt).norm).inv₀
      hx3_pos.ne'
  have hev_dpos : ∀ᶠ y : TNFPlusState n₁ n₂ n₃ in 𝓝 x, δ₂ / 2 ≤ ‖y 3‖ :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 7 ↦ Tensor3Vec n₁ n₂ n₃) 3).continuousAt.norm).eventually
      (Ici_mem_nhds (by linarith))
  have hev_sinv : ∀ᶠ y : TNFPlusState n₁ n₂ n₃ in 𝓝 x,
      lam * |‖y 3‖⁻¹ - ‖x 3‖⁻¹| * (‖toVec S‖ + 1) ≤ ε / 12 := by
    have hε' : 0 < ε / (12 * (lam + 1) * (‖toVec S‖ + 1)) := by positivity
    filter_upwards [hcont3.eventually (Metric.ball_mem_nhds (‖x 3‖⁻¹) hε')] with y hy
    rw [Real.dist_eq] at hy
    calc lam * |‖y 3‖⁻¹ - ‖x 3‖⁻¹| * (‖toVec S‖ + 1)
        ≤ (lam + 1) * |‖y 3‖⁻¹ - ‖x 3‖⁻¹| * (‖toVec S‖ + 1) := by gcongr; linarith
      _ ≤ (lam + 1) * (ε / (12 * (lam + 1) * (‖toVec S‖ + 1))) * (‖toVec S‖ + 1) := by
          gcongr
      _ = ε / 12 := by field_simp [(by positivity : lam + 1 ≠ 0), (by positivity : ‖toVec S‖ + 1 ≠
        0)]
  have hev_dinv : ∀ᶠ y : TNFPlusState n₁ n₂ n₃ in 𝓝 x,
      lam * tensorL1Norm (ofVec (x 2)) * (‖y 3‖⁻¹ - ‖x 3‖⁻¹) -
        ⟪-(lam * tensorL1Norm (ofVec (x 2)) * ‖x 3‖⁻¹ ^ 3) • x 3, y 3 - x 3⟫_ℝ ≥
        -(ε / 6) * ‖y - x‖ := by
    set c := lam * tensorL1Norm (ofVec (x 2))
    have hc_nn : 0 ≤ c := mul_nonneg hlam (tensorL1Norm_nonneg _)
    have hε' : 0 < ε / (6 * (c + 1)) := by positivity
    have hlit := (hasFDerivAt_inv_norm hx3).isLittleO.bound hε'
    have hev3 : ∀ᶠ y : TNFPlusState n₁ n₂ n₃ in 𝓝 x,
        ‖‖y 3‖⁻¹ - ‖x 3‖⁻¹ -
          (InnerProductSpace.toDual ℝ (Tensor3Vec n₁ n₂ n₃) (-(‖x 3‖⁻¹ ^ 3 • x 3))) (y 3 - x 3)‖ ≤
          (ε / (6 * (c + 1))) * ‖y 3 - x 3‖ :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 7 ↦ Tensor3Vec n₁ n₂ n₃) 3).continuousAt).eventually
        hlit
    refine hev3.mono fun y hy ↦ ?_
    rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_le] at hy
    have hyn : ‖y 3 - x 3‖ ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) 3
    have h1 : ‖y 3‖⁻¹ - ‖x 3‖⁻¹ - ⟪-(‖x 3‖⁻¹ ^ 3 • x 3), y 3 - x 3⟫_ℝ ≥
        -(ε / (6 * (c + 1))) * ‖y - x‖ := by
      have hmul : (ε / (6 * (c + 1))) * ‖y 3 - x 3‖ ≤ (ε / (6 * (c + 1))) * ‖y - x‖ :=
        mul_le_mul_of_nonneg_left hyn hε'.le
      linarith [hy.1]
    have hmul' : c * (ε / (6 * (c + 1))) ≤ ε / 6 := by
      have hdiv : c / (c + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have heq : c * (ε / (6 * (c + 1))) = (c / (c + 1)) * (ε / 6) := by
        field_simp [(by positivity : c + 1 ≠ 0)]
      rw [heq]; linarith [mul_le_mul_of_nonneg_right hdiv (show 0 ≤ ε / 6 by positivity)]
    have hid : c * (‖y 3‖⁻¹ - ‖x 3‖⁻¹) - ⟪-(c * ‖x 3‖⁻¹ ^ 3) • x 3, y 3 - x 3⟫_ℝ =
        c * (‖y 3‖⁻¹ - ‖x 3‖⁻¹ - ⟪-(‖x 3‖⁻¹ ^ 3 • x 3), y 3 - x 3⟫_ℝ) := by
      rw [show -(c * ‖x 3‖⁻¹ ^ 3) • x 3 = c • (-(‖x 3‖⁻¹ ^ 3 • x 3)) by module,
        inner_smul_left, starRingEnd_apply, star_trivial]
      ring
    rw [hid]
    nlinarith [mul_le_mul_of_nonneg_left h1 hc_nn, norm_nonneg (y - x)]
  have hev_l1 : ∀ᶠ y : TNFPlusState n₁ n₂ n₃ in 𝓝 x,
      tensorL1Norm (ofVec (x 2)) + ⟪toVec S, y 2 - x 2⟫_ℝ -
        (ε * δ₂ / (24 * (lam + 1))) * ‖y 2 - x 2‖ ≤ tensorL1Norm (ofVec (y 2)) := by
    have hε' : 0 < ε * δ₂ / (24 * (lam + 1)) := by positivity
    have hfg := VariationalAnalysis.mem_frechetGrad_iff_eventually.mp hS_grad _ hε'
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 7 ↦ Tensor3Vec n₁ n₂ n₃) 2).continuousAt.eventually
      hfg)
  filter_upwards [hev_dpos, hev_sinv, hev_dinv, hev_l1] with y hy_dpos hy_sinv hy_dinv hy_l1
  have hy3_pos : 0 < ‖y 3‖ := by linarith
  have hsub1 : ⟪toVec S, y 2 - x 2⟫_ℝ - (ε * δ₂ / (24 * (lam + 1))) * ‖y 2 - x 2‖ ≤
      tensorL1Norm (ofVec (y 2)) - tensorL1Norm (ofVec (x 2)) := by
    change tensorL1Norm (ofVec (x 2)) + ⟪toVec S, y 2 - x 2⟫_ℝ -
      (ε * δ₂ / (24 * (lam + 1))) * ‖y 2 - x 2‖ ≤ tensorL1Norm (ofVec (y 2)) at hy_l1
    linarith
  have hdiv1 : lam * (tensorL1Norm (ofVec (y 2)) - tensorL1Norm (ofVec (x 2))) / ‖y 3‖ ≥
      lam * (⟪toVec S, y 2 - x 2⟫_ℝ - (ε * δ₂ / (24 * (lam + 1))) * ‖y 2 - x 2‖) / ‖y 3‖ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub1 hlam) hy3_pos.le
  have hrem : lam * ((ε * δ₂ / (24 * (lam + 1))) * ‖y 2 - x 2‖) / ‖y 3‖ ≤ (ε / 12) * ‖y - x‖ := by
    have hlam_ratio : lam / (lam + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc lam * ((ε * δ₂ / (24 * (lam + 1))) * ‖y 2 - x 2‖) / ‖y 3‖
        ≤ lam * ((ε * δ₂ / (24 * (lam + 1))) * ‖y - x‖) / (δ₂ / 2) := by
          gcongr; exact PiLp.norm_apply_le (y - x) 2
      _ = (lam / (lam + 1)) * ((ε / 12) * ‖y - x‖) := by
          field_simp [hδ₂.ne', (by positivity : lam + 1 ≠ 0)]; ring
      _ ≤ 1 * ((ε / 12) * ‖y - x‖) := mul_le_mul_of_nonneg_right hlam_ratio (by positivity)
      _ = (ε / 12) * ‖y - x‖ := one_mul _
  have hsplit : lam * ⟪toVec S, y 2 - x 2⟫_ℝ / ‖y 3‖ -
      ⟪(lam * ‖x 3‖⁻¹) • toVec S, y 2 - x 2⟫_ℝ =
      lam * (‖y 3‖⁻¹ - ‖x 3‖⁻¹) * ⟪toVec S, y 2 - x 2⟫_ℝ := by
    rw [inner_smul_left, starRingEnd_apply, star_trivial]; ring
  have hcs2 : |lam * (‖y 3‖⁻¹ - ‖x 3‖⁻¹) * ⟪toVec S, y 2 - x 2⟫_ℝ| ≤ (ε / 12) * ‖y - x‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hlam]
    calc lam * |‖y 3‖⁻¹ - ‖x 3‖⁻¹| * |⟪toVec S, y 2 - x 2⟫_ℝ|
        ≤ lam * |‖y 3‖⁻¹ - ‖x 3‖⁻¹| * (‖toVec S‖ * ‖y 2 - x 2‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
      _ ≤ lam * |‖y 3‖⁻¹ - ‖x 3‖⁻¹| * ((‖toVec S‖ + 1) * ‖y - x‖) := by
          gcongr
          · linarith
          · exact PiLp.norm_apply_le (y - x) 2
      _ = (lam * |‖y 3‖⁻¹ - ‖x 3‖⁻¹| * (‖toVec S‖ + 1)) * ‖y - x‖ := by ring
      _ ≤ (ε / 12) * ‖y - x‖ := mul_le_mul_of_nonneg_right hy_sinv (norm_nonneg _)
  have hid : lam * (tensorL1Norm (ofVec (y 2)) / ‖y 3‖) -
      lam * (tensorL1Norm (ofVec (x 2)) / ‖x 3‖) -
      ⟪(lam * ‖x 3‖⁻¹) • toVec S, y 2 - x 2⟫_ℝ -
      ⟪-(lam * tensorL1Norm (ofVec (x 2)) * ‖x 3‖⁻¹ ^ 3) • x 3, y 3 - x 3⟫_ℝ =
      (lam * (tensorL1Norm (ofVec (y 2)) - tensorL1Norm (ofVec (x 2))) / ‖y 3‖ -
        ⟪(lam * ‖x 3‖⁻¹) • toVec S, y 2 - x 2⟫_ℝ) +
      (lam * tensorL1Norm (ofVec (x 2)) * (‖y 3‖⁻¹ - ‖x 3‖⁻¹) -
        ⟪-(lam * tensorL1Norm (ofVec (x 2)) * ‖x 3‖⁻¹ ^ 3) • x 3, y 3 - x 3⟫_ℝ) := by
    ring
  have hdiv_dist :
      lam * (⟪toVec S, y 2 - x 2⟫_ℝ - (ε * δ₂ / (24 * (lam + 1))) * ‖y 2 - x 2‖) / ‖y 3‖ =
      lam * ⟪toVec S, y 2 - x 2⟫_ℝ / ‖y 3‖ -
      lam * ((ε * δ₂ / (24 * (lam + 1))) * ‖y 2 - x 2‖) / ‖y 3‖ := by
    ring
  linarith [hid, hdiv1, hdiv_dist, hrem, hsplit, (abs_le.mp hcs2).1, hy_dinv]

private lemma tnfPlusLagrangian_smooth_part_ge {n₁ n₂ n₃ : ℕ}
    (X : Tensor3 n₁ n₂ n₃) {μ₁ μ₂ μ₃ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (x y : TNFPlusState n₁ n₂ n₃) {ε : ℝ} (_hε : 0 < ε) (hball : ‖y - x‖ ≤ ε / 18) :
    ((μ₁ / 2) * ‖y 0 - y 1‖ ^ 2 + ⟪y 4, y 0 - y 1⟫_ℝ +
      (μ₂ / 2) * ‖y 0 + y 2 - toVec X‖ ^ 2 + ⟪y 5, y 0 + y 2 - toVec X⟫_ℝ +
      (μ₃ / 2) * ‖y 2 - y 3‖ ^ 2 + ⟪y 6, y 2 - y 3⟫_ℝ) -
    ((μ₁ / 2) * ‖x 0 - x 1‖ ^ 2 + ⟪x 4, x 0 - x 1⟫_ℝ +
      (μ₂ / 2) * ‖x 0 + x 2 - toVec X‖ ^ 2 + ⟪x 5, x 0 + x 2 - toVec X⟫_ℝ +
      (μ₃ / 2) * ‖x 2 - x 3‖ ^ 2 + ⟪x 6, x 2 - x 3⟫_ℝ) -
    (⟪μ₁ • (x 0 - x 1) + x 4 + μ₂ • (x 0 + x 2 - toVec X) + x 5, y 0 - x 0⟫_ℝ +
      ⟪-μ₁ • (x 0 - x 1) - x 4, y 1 - x 1⟫_ℝ +
      ⟪μ₂ • (x 0 + x 2 - toVec X) + x 5 + μ₃ • (x 2 - x 3) + x 6, y 2 - x 2⟫_ℝ +
      ⟪-μ₃ • (x 2 - x 3) - x 6, y 3 - x 3⟫_ℝ +
      ⟪x 0 - x 1, y 4 - x 4⟫_ℝ + ⟪x 0 + x 2 - toVec X, y 5 - x 5⟫_ℝ +
      ⟪x 2 - x 3, y 6 - x 6⟫_ℝ) ≥
    -(ε / 3) * ‖y - x‖ := by
  set Δ := y - x
  have hΔi : ∀ i : Fin 7, ‖Δ i‖ ≤ ‖Δ‖ := fun i ↦ PiLp.norm_apply_le Δ i
  have hy_eq : ∀ i : Fin 7, y i = x i + Δ i := fun i ↦ (add_sub_cancel (x i) (y i)).symm
  have hq1 : (μ₁ / 2) * ‖y 0 - y 1‖ ^ 2 + ⟪y 4, y 0 - y 1⟫_ℝ -
      ((μ₁ / 2) * ‖x 0 - x 1‖ ^ 2 + ⟪x 4, x 0 - x 1⟫_ℝ) -
      (⟪μ₁ • (x 0 - x 1) + x 4, Δ 0 - Δ 1⟫_ℝ + ⟪Δ 4, x 0 - x 1⟫_ℝ) =
      (μ₁ / 2) * ‖Δ 0 - Δ 1‖ ^ 2 + ⟪Δ 4, Δ 0 - Δ 1⟫_ℝ := by
    rw [hy_eq 0, hy_eq 1, hy_eq 4,
      show (x 0 + Δ 0) - (x 1 + Δ 1) = (x 0 - x 1) + (Δ 0 - Δ 1) by abel,
      norm_add_sq_real]
    simp only [inner_add_left, inner_add_right, inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  have hq2 : (μ₂ / 2) * ‖y 0 + y 2 - toVec X‖ ^ 2 + ⟪y 5, y 0 + y 2 - toVec X⟫_ℝ -
      ((μ₂ / 2) * ‖x 0 + x 2 - toVec X‖ ^ 2 + ⟪x 5, x 0 + x 2 - toVec X⟫_ℝ) -
      (⟪μ₂ • (x 0 + x 2 - toVec X) + x 5, Δ 0 + Δ 2⟫_ℝ + ⟪Δ 5, x 0 + x 2 - toVec X⟫_ℝ) =
      (μ₂ / 2) * ‖Δ 0 + Δ 2‖ ^ 2 + ⟪Δ 5, Δ 0 + Δ 2⟫_ℝ := by
    rw [hy_eq 0, hy_eq 2, hy_eq 5,
      show (x 0 + Δ 0) + (x 2 + Δ 2) - toVec X =
        (x 0 + x 2 - toVec X) + (Δ 0 + Δ 2) by abel,
      norm_add_sq_real]
    simp only [inner_add_left, inner_add_right, inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  have hq3 : (μ₃ / 2) * ‖y 2 - y 3‖ ^ 2 + ⟪y 6, y 2 - y 3⟫_ℝ -
      ((μ₃ / 2) * ‖x 2 - x 3‖ ^ 2 + ⟪x 6, x 2 - x 3⟫_ℝ) -
      (⟪μ₃ • (x 2 - x 3) + x 6, Δ 2 - Δ 3⟫_ℝ + ⟪Δ 6, x 2 - x 3⟫_ℝ) =
      (μ₃ / 2) * ‖Δ 2 - Δ 3‖ ^ 2 + ⟪Δ 6, Δ 2 - Δ 3⟫_ℝ := by
    rw [hy_eq 2, hy_eq 3, hy_eq 6,
      show (x 2 + Δ 2) - (x 3 + Δ 3) = (x 2 - x 3) + (Δ 2 - Δ 3) by abel,
      norm_add_sq_real]
    simp only [inner_add_left, inner_add_right, inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  have hbil1 : |⟪Δ 4, Δ 0 - Δ 1⟫_ℝ| ≤ 2 * ‖Δ‖ ^ 2 := by
    calc |⟪Δ 4, Δ 0 - Δ 1⟫_ℝ|
        ≤ ‖Δ 4‖ * ‖Δ 0 - Δ 1‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Δ‖ * (‖Δ 0‖ + ‖Δ 1‖) := mul_le_mul (hΔi 4) (norm_sub_le _ _) (norm_nonneg _)
          (norm_nonneg _)
      _ ≤ ‖Δ‖ * (‖Δ‖ + ‖Δ‖) := by
          gcongr
          · exact hΔi 0
          · exact hΔi 1
      _ = 2 * ‖Δ‖ ^ 2 := by ring
  have hbil2 : |⟪Δ 5, Δ 0 + Δ 2⟫_ℝ| ≤ 2 * ‖Δ‖ ^ 2 := by
    calc |⟪Δ 5, Δ 0 + Δ 2⟫_ℝ|
        ≤ ‖Δ 5‖ * ‖Δ 0 + Δ 2‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Δ‖ * (‖Δ 0‖ + ‖Δ 2‖) := mul_le_mul (hΔi 5) (norm_add_le _ _) (norm_nonneg _)
          (norm_nonneg _)
      _ ≤ ‖Δ‖ * (‖Δ‖ + ‖Δ‖) := by
          gcongr
          · exact hΔi 0
          · exact hΔi 2
      _ = 2 * ‖Δ‖ ^ 2 := by ring
  have hbil3 : |⟪Δ 6, Δ 2 - Δ 3⟫_ℝ| ≤ 2 * ‖Δ‖ ^ 2 := by
    calc |⟪Δ 6, Δ 2 - Δ 3⟫_ℝ|
        ≤ ‖Δ 6‖ * ‖Δ 2 - Δ 3‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Δ‖ * (‖Δ 2‖ + ‖Δ 3‖) := mul_le_mul (hΔi 6) (norm_sub_le _ _) (norm_nonneg _)
          (norm_nonneg _)
      _ ≤ ‖Δ‖ * (‖Δ‖ + ‖Δ‖) := by
          gcongr
          · exact hΔi 2
          · exact hΔi 3
      _ = 2 * ‖Δ‖ ^ 2 := by ring
  have h6sq : 6 * ‖Δ‖ ^ 2 ≤ (ε / 3) * ‖Δ‖ := by nlinarith [hball, norm_nonneg Δ]
  have hlin : ⟪μ₁ • (x 0 - x 1) + x 4 + μ₂ • (x 0 + x 2 - toVec X) + x 5, Δ 0⟫_ℝ +
        ⟪-μ₁ • (x 0 - x 1) - x 4, Δ 1⟫_ℝ +
        ⟪μ₂ • (x 0 + x 2 - toVec X) + x 5 + μ₃ • (x 2 - x 3) + x 6, Δ 2⟫_ℝ +
        ⟪-μ₃ • (x 2 - x 3) - x 6, Δ 3⟫_ℝ +
        ⟪x 0 - x 1, Δ 4⟫_ℝ + ⟪x 0 + x 2 - toVec X, Δ 5⟫_ℝ + ⟪x 2 - x 3, Δ 6⟫_ℝ =
      (⟪μ₁ • (x 0 - x 1) + x 4, Δ 0 - Δ 1⟫_ℝ + ⟪Δ 4, x 0 - x 1⟫_ℝ) +
      (⟪μ₂ • (x 0 + x 2 - toVec X) + x 5, Δ 0 + Δ 2⟫_ℝ + ⟪Δ 5, x 0 + x 2 - toVec X⟫_ℝ) +
      (⟪μ₃ • (x 2 - x 3) + x 6, Δ 2 - Δ 3⟫_ℝ + ⟪Δ 6, x 2 - x 3⟫_ℝ) := by
    simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
      inner_smul_left, starRingEnd_apply, star_trivial,
      real_inner_comm (Δ 4), real_inner_comm (Δ 5), real_inner_comm (Δ 6)]
    ring
  have hnn1 : 0 ≤ (μ₁ / 2) * ‖Δ 0 - Δ 1‖ ^ 2 := by positivity
  have hnn2 : 0 ≤ (μ₂ / 2) * ‖Δ 0 + Δ 2‖ ^ 2 := by positivity
  have hnn3 : 0 ≤ (μ₃ / 2) * ‖Δ 2 - Δ 3‖ ^ 2 := by positivity
  have hyx : ∀ i : Fin 7, y i - x i = Δ i := fun _ ↦ rfl
  simp only [hyx]
  linarith [hq1, hq2, hq3, hlin, (abs_le.mp hbil1).1, (abs_le.mp hbil2).1, (abs_le.mp hbil3).1,
    h6sq, hnn1, hnn2, hnn3]

private lemma tnfPlusLagrangian_mem_frechetGrad_at_step {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Tensor3 n₁ n₂ n₃} {lam μ₁ μ₂ μ₃ : ℝ}
    (hlam : 0 ≤ lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    {C : ℕ → TNFPlusState n₁ n₂ n₃} (hseq : IsTNFPlusADMMSeq X lam μ₁ μ₂ μ₃ C)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hA4H : ∀ k : ℕ, δ₁ ≤ ‖C k 1‖) (hA4D : ∀ k : ℕ, δ₂ ≤ ‖C k 3‖) (k : ℕ) :
    ∃ (Q S : Tensor3 n₁ n₂ n₃),
      tensorSpectralNorm Q ≤ 1 ∧ tFrobNorm S ≤ Real.sqrt (n₁ * n₂ * n₃ : ℝ) ∧
      (let x := C (k + 1)
       let W₀ := (‖x 1‖⁻¹ - ‖C k 1‖⁻¹) • toVec Q + μ₁ • (C k 1 - x 1) + (x 4 - C k 4) +
         μ₂ • (x 2 - C k 2) + (x 5 - C k 5)
       let W₁ := C k 4 - x 4
       let W₂ := (lam * (‖x 3‖⁻¹ - ‖C k 3‖⁻¹)) • toVec S + (x 5 - C k 5) +
         μ₃ • (C k 3 - x 3) + (x 6 - C k 6)
       let W₃ := C k 6 - x 6
       let W₄ := μ₁⁻¹ • (x 4 - C k 4)
       let W₅ := μ₂⁻¹ • (x 5 - C k 5)
       let W₆ := μ₃⁻¹ • (x 6 - C k 6)
       mkTNFPlusStateVec W₀ W₁ W₂ W₃ W₄ W₅ W₆ ∈
         VariationalAnalysis.frechetGrad (tnfPlusLagrangian X lam μ₁ μ₂ μ₃) (C (k + 1))) := by
  obtain ⟨Q, S, hQ_spec, hQ_inn, hQ_eq, hS_frob, hS_grad, hS_eq⟩ :=
    tnfPlusLagrangian_step_Q_S hlam hμ₁ hμ₂ hμ₃ hseq hδ₁ hδ₂ hA4H hA4D k
  rcases (isTNFPlusADMMSeq_def _ _ _ _ _ _).mp hseq k with ⟨-, hHne, -, -, -, -, hY, hZ, hU⟩
  have hY_eq := isTNFPlusADMMSeq_Y_eq hseq k
  have hU_eq := isTNFPlusADMMSeq_U_eq hseq k
  set x := C (k + 1)
  refine ⟨Q, S, hQ_spec, hS_frob, ?_⟩
  let W₀ := (‖x 1‖⁻¹ - ‖C k 1‖⁻¹) • toVec Q + μ₁ • (C k 1 - x 1) + (x 4 - C k 4) +
    μ₂ • (x 2 - C k 2) + (x 5 - C k 5)
  let W₁ := C k 4 - x 4
  let W₂ := (lam * (‖x 3‖⁻¹ - ‖C k 3‖⁻¹)) • toVec S + (x 5 - C k 5) +
    μ₃ • (C k 3 - x 3) + (x 6 - C k 6)
  let W₃ := C k 6 - x 6
  let W₄ := μ₁⁻¹ • (x 4 - C k 4)
  let W₅ := μ₂⁻¹ • (x 5 - C k 5)
  let W₆ := μ₃⁻¹ • (x 6 - C k 6)
  let W := mkTNFPlusStateVec W₀ W₁ W₂ W₃ W₄ W₅ W₆
  have hW₀_id : W₀ = ‖x 1‖⁻¹ • toVec Q + μ₁ • (x 0 - x 1) + x 4 +
      μ₂ • (x 0 + x 2 - toVec X) + x 5 := by
    have h1 := congrArg (fun v ↦ W₀ + v) hQ_eq
    simp only [add_zero] at h1
    rw [← h1]
    dsimp [W₀, x]
    simp only [sub_smul]
    module
  have hW₁_id : W₁ = -(tensorNuclearNorm (ofVec (x 0)) * ‖x 1‖⁻¹ ^ 3) • x 1 -
      μ₁ • (x 0 - x 1) - x 4 := by
    have h1 : x 4 - C k 4 = μ₁ • (x 0 - x 1) := by rw [hY]; module
    have h2 : C k 4 - x 4 = -(x 4 - C k 4) := by module
    dsimp [W₁]
    rw [h2, h1, hY_eq]
    module
  have hW₂_id : W₂ = (lam * ‖x 3‖⁻¹) • toVec S + μ₂ • (x 0 + x 2 - toVec X) + x 5 +
      μ₃ • (x 2 - x 3) + x 6 := by
    have h1 := congrArg (fun v ↦ W₂ + v) hS_eq
    simp only [add_zero] at h1
    rw [← h1]
    dsimp [W₂, x]
    simp only [mul_sub, sub_smul]
    module
  have hW₃_id : W₃ = -(lam * tensorL1Norm (ofVec (x 2)) * ‖x 3‖⁻¹ ^ 3) • x 3 -
      μ₃ • (x 2 - x 3) - x 6 := by
    have h1 : x 6 - C k 6 = μ₃ • (x 2 - x 3) := by rw [hU]; module
    have h2 : C k 6 - x 6 = -(x 6 - C k 6) := by module
    dsimp [W₃]
    rw [h2, h1, hU_eq]
    module
  have hW₄_id : W₄ = x 0 - x 1 := by
    dsimp [W₄, x]; rw [hY, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ₁.ne', one_smul]
  have hW₅_id : W₅ = x 0 + x 2 - toVec X := by
    dsimp [W₅, x]; rw [hZ, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ₂.ne', one_smul]
  have hW₆_id : W₆ = x 2 - x 3 := by
    dsimp [W₆, x]; rw [hU, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ₃.ne', one_smul]
  rw [VariationalAnalysis.mem_frechetGrad_iff_eventually]
  intro ε hε
  have hev_nuc := tnfPlusLagrangian_nuc_ratio_ge hHne hQ_spec hQ_inn hε
  have hev_l1 : ∀ᶠ y in 𝓝 x,
      lam * (tensorL1Norm (ofVec (y 2)) / ‖y 3‖) - lam * (tensorL1Norm (ofVec (x 2)) / ‖x 3‖) -
        ⟪(lam * ‖x 3‖⁻¹) • toVec S, y 2 - x 2⟫_ℝ -
        ⟪-(lam * tensorL1Norm (ofVec (x 2)) * ‖x 3‖⁻¹ ^ 3) • x 3, y 3 - x 3⟫_ℝ ≥
        -(ε / 3) * ‖y - x‖ :=
    tnfPlusLagrangian_l1_ratio_ge hlam hδ₂ (hA4D (k + 1)) hS_grad hε
  have hev_ball : ∀ᶠ y : TNFPlusState n₁ n₂ n₃ in 𝓝 x, ‖y - x‖ ≤ ε / 18 := by
    have hε' : 0 < ε / 18 := by positivity
    filter_upwards [Metric.ball_mem_nhds x hε'] with y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact hy.le
  filter_upwards [hev_nuc, hev_l1, hev_ball] with y hnuc hl1 hball
  have hsm := tnfPlusLagrangian_smooth_part_ge X hμ₁ hμ₂ hμ₃ x y hε hball
  have hW_inner : ⟪W, y - x⟫_ℝ =
      ⟪W₀, y 0 - x 0⟫_ℝ + ⟪W₁, y 1 - x 1⟫_ℝ + ⟪W₂, y 2 - x 2⟫_ℝ + ⟪W₃, y 3 - x 3⟫_ℝ +
        ⟪W₄, y 4 - x 4⟫_ℝ + ⟪W₅, y 5 - x 5⟫_ℝ + ⟪W₆, y 6 - x 6⟫_ℝ := by
    rw [PiLp.inner_apply, Fin.sum_univ_seven]
    simp only [W, PiLp.sub_apply, mkTNFPlusStateVec_0, mkTNFPlusStateVec_1, mkTNFPlusStateVec_2,
      mkTNFPlusStateVec_3, mkTNFPlusStateVec_4, mkTNFPlusStateVec_5, mkTNFPlusStateVec_6]
  have hW_split : ⟪W, y - x⟫_ℝ =
      (⟪‖x 1‖⁻¹ • toVec Q, y 0 - x 0⟫_ℝ +
        ⟪-(tensorNuclearNorm (ofVec (x 0)) * ‖x 1‖⁻¹ ^ 3) • x 1, y 1 - x 1⟫_ℝ) +
      (⟪(lam * ‖x 3‖⁻¹) • toVec S, y 2 - x 2⟫_ℝ +
        ⟪-(lam * tensorL1Norm (ofVec (x 2)) * ‖x 3‖⁻¹ ^ 3) • x 3, y 3 - x 3⟫_ℝ) +
      (⟪μ₁ • (x 0 - x 1) + x 4 + μ₂ • (x 0 + x 2 - toVec X) + x 5, y 0 - x 0⟫_ℝ +
        ⟪-μ₁ • (x 0 - x 1) - x 4, y 1 - x 1⟫_ℝ +
        ⟪μ₂ • (x 0 + x 2 - toVec X) + x 5 + μ₃ • (x 2 - x 3) + x 6, y 2 - x 2⟫_ℝ +
        ⟪-μ₃ • (x 2 - x 3) - x 6, y 3 - x 3⟫_ℝ +
        ⟪x 0 - x 1, y 4 - x 4⟫_ℝ + ⟪x 0 + x 2 - toVec X, y 5 - x 5⟫_ℝ +
        ⟪x 2 - x 3, y 6 - x 6⟫_ℝ) := by
    rw [hW_inner, hW₀_id, hW₁_id, hW₂_id, hW₃_id, hW₄_id, hW₅_id, hW₆_id]
    simp only [inner_add_left, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  change tnfPlusLagrangian X lam μ₁ μ₂ μ₃ x + ⟪W, y - x⟫_ℝ - ε * ‖y - x‖ ≤
    tnfPlusLagrangian X lam μ₁ μ₂ μ₃ y
  rw [tnfPlusLagrangian_def, tnfPlusLagrangian_def]
  have hsum_eps : -((ε / 3) * ‖y - x‖) + -((ε / 3) * ‖y - x‖) + -((ε / 3) * ‖y - x‖) =
      -(ε * ‖y - x‖) := by ring
  rw [neg_mul] at hnuc hl1 hsm
  linarith [hnuc, hl1, hsm, hW_split, hsum_eps]

/-- Lemma 6 (`lem:partialTRPCA2`, eq. (29)): at every iterate `C (k + 1)`, there exists a
limiting subgradient `W ∈ ∂L₂(C (k + 1))` with `‖W‖^2 ≤ κ₂ ‖C (k + 1) - C k‖^2` for a
uniform constant `κ₂ > 0`. -/
theorem lemma_6_tnfPlusLagrangian_subgrad_bound {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Tensor3 n₁ n₂ n₃} {lam μ₁ μ₂ μ₃ : ℝ}
    (hlam : 0 ≤ lam) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    {C : ℕ → TNFPlusState n₁ n₂ n₃} (hseq : IsTNFPlusADMMSeq X lam μ₁ μ₂ μ₃ C)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hA4H : ∀ k : ℕ, δ₁ ≤ ‖C k 1‖) (hA4D : ∀ k : ℕ, δ₂ ≤ ‖C k 3‖) :
    ∃ κ₂ : ℝ, 0 < κ₂ ∧ ∀ k : ℕ, ∃ W : TNFPlusState n₁ n₂ n₃,
      W ∈ VariationalAnalysis.limitingGrad (tnfPlusLagrangian X lam μ₁ μ₂ μ₃) (C (k + 1)) ∧
      ‖W‖ ^ 2 ≤ κ₂ * ‖C (k + 1) - C k‖ ^ 2 := by
  let c₀ : ℝ := Real.sqrt (min n₁ n₂ : ℝ) / δ₁ ^ 2 + μ₁ + μ₂ + 2
  let c₂ : ℝ := lam * Real.sqrt (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 2 + μ₃ + 2
  let κ₂ : ℝ := 1 + c₀ ^ 2 + 1 + c₂ ^ 2 + 1 + μ₁⁻¹ ^ 2 + μ₂⁻¹ ^ 2 + μ₃⁻¹ ^ 2
  refine ⟨κ₂, by positivity, fun k ↦ ?_⟩
  obtain ⟨Q, S, hQ_spec, hS_frob, hW_mem⟩ := tnfPlusLagrangian_mem_frechetGrad_at_step
    hlam hμ₁ hμ₂ hμ₃ hseq hδ₁ hδ₂ hA4H hA4D k
  set x := C (k + 1)
  let W₀ := (‖x 1‖⁻¹ - ‖C k 1‖⁻¹) • toVec Q + μ₁ • (C k 1 - x 1) + (x 4 - C k 4) +
    μ₂ • (x 2 - C k 2) + (x 5 - C k 5)
  let W₁ := C k 4 - x 4
  let W₂ := (lam * (‖x 3‖⁻¹ - ‖C k 3‖⁻¹)) • toVec S + (x 5 - C k 5) +
    μ₃ • (C k 3 - x 3) + (x 6 - C k 6)
  let W₃ := C k 6 - x 6
  let W₄ := μ₁⁻¹ • (x 4 - C k 4)
  let W₅ := μ₂⁻¹ • (x 5 - C k 5)
  let W₆ := μ₃⁻¹ • (x 6 - C k 6)
  let W := mkTNFPlusStateVec W₀ W₁ W₂ W₃ W₄ W₅ W₆
  refine ⟨W, VariationalAnalysis.frechetGrad_subset_limitingGrad _ _ hW_mem, ?_⟩
  set d := ‖C (k + 1) - C k‖
  have hd_le : ∀ i : Fin 7, ‖C (k + 1) i - C k i‖ ≤ d := fun i ↦ by
    simpa using PiLp.norm_apply_le (C (k + 1) - C k) i
  have hQ_norm : ‖toVec Q‖ ≤ Real.sqrt (min n₁ n₂ : ℝ) := by
    rw [norm_toVec]
    calc tFrobNorm Q ≤ Real.sqrt (min n₁ n₂ : ℝ) * tensorSpectralNorm Q :=
          tFrobNorm_le_sqrt_min_mul_tensorSpectralNorm Q
      _ ≤ Real.sqrt (min n₁ n₂ : ℝ) * 1 := mul_le_mul_of_nonneg_left hQ_spec (Real.sqrt_nonneg _)
      _ = Real.sqrt (min n₁ n₂ : ℝ) := mul_one _
  have hS_norm : ‖toVec S‖ ≤ Real.sqrt (n₁ * n₂ * n₃ : ℝ) := by
    rwa [norm_toVec]
  have hinv1 : |‖x 1‖⁻¹ - ‖C k 1‖⁻¹| ≤ ‖x 1 - C k 1‖ / δ₁ ^ 2 := by
    have h1 := hA4H (k + 1)
    have h0 := hA4H k
    have h1pos : 0 < ‖x 1‖ := lt_of_lt_of_le hδ₁ h1
    have h0pos : 0 < ‖C k 1‖ := lt_of_lt_of_le hδ₁ h0
    rw [show ‖x 1‖⁻¹ - ‖C k 1‖⁻¹ = (‖C k 1‖ - ‖x 1‖) / (‖x 1‖ * ‖C k 1‖) by
      field_simp [h1pos.ne', h0pos.ne'], abs_div, abs_of_pos (mul_pos h1pos h0pos)]
    calc |‖C k 1‖ - ‖x 1‖| / (‖x 1‖ * ‖C k 1‖)
        ≤ ‖C k 1 - x 1‖ / (‖x 1‖ * ‖C k 1‖) :=
          div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
      _ = ‖x 1 - C k 1‖ / (‖x 1‖ * ‖C k 1‖) := by rw [norm_sub_rev]
      _ ≤ ‖x 1 - C k 1‖ / δ₁ ^ 2 :=
          div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hδ₁) (by nlinarith)
  have hinv3 : |‖x 3‖⁻¹ - ‖C k 3‖⁻¹| ≤ ‖x 3 - C k 3‖ / δ₂ ^ 2 := by
    have h1 := hA4D (k + 1)
    have h0 := hA4D k
    have h1pos : 0 < ‖x 3‖ := lt_of_lt_of_le hδ₂ h1
    have h0pos : 0 < ‖C k 3‖ := lt_of_lt_of_le hδ₂ h0
    rw [show ‖x 3‖⁻¹ - ‖C k 3‖⁻¹ = (‖C k 3‖ - ‖x 3‖) / (‖x 3‖ * ‖C k 3‖) by
      field_simp [h1pos.ne', h0pos.ne'], abs_div, abs_of_pos (mul_pos h1pos h0pos)]
    calc |‖C k 3‖ - ‖x 3‖| / (‖x 3‖ * ‖C k 3‖)
        ≤ ‖C k 3 - x 3‖ / (‖x 3‖ * ‖C k 3‖) :=
          div_le_div_of_nonneg_right (abs_norm_sub_norm_le _ _) (by positivity)
      _ = ‖x 3 - C k 3‖ / (‖x 3‖ * ‖C k 3‖) := by rw [norm_sub_rev]
      _ ≤ ‖x 3 - C k 3‖ / δ₂ ^ 2 :=
          div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hδ₂) (by nlinarith)
  have hW₀_le : ‖W₀‖ ≤ c₀ * d := by
    have h0 : ‖(‖x 1‖⁻¹ - ‖C k 1‖⁻¹) • toVec Q‖ ≤ (Real.sqrt (min n₁ n₂ : ℝ) / δ₁ ^ 2) * d := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |‖x 1‖⁻¹ - ‖C k 1‖⁻¹| * ‖toVec Q‖
          ≤ (d / δ₁ ^ 2) * Real.sqrt (min n₁ n₂ : ℝ) :=
            mul_le_mul (hinv1.trans (div_le_div_of_nonneg_right (hd_le 1) (sq_pos_of_pos hδ₁).le))
              hQ_norm (norm_nonneg _) (by positivity)
        _ = (Real.sqrt (min n₁ n₂ : ℝ) / δ₁ ^ 2) * d := by ring
    have h1 : ‖μ₁ • (C k 1 - x 1)‖ ≤ μ₁ * d := by
      rw [norm_smul, Real.norm_of_nonneg hμ₁.le,
        norm_sub_rev]; exact mul_le_mul_of_nonneg_left (hd_le 1) hμ₁.le
    have h2 : ‖μ₂ • (x 2 - C k 2)‖ ≤ μ₂ * d := by
      rw [norm_smul, Real.norm_of_nonneg hμ₂.le]; exact mul_le_mul_of_nonneg_left (hd_le 2) hμ₂.le
    calc ‖W₀‖
        ≤ ‖(‖x 1‖⁻¹ - ‖C k 1‖⁻¹) • toVec Q‖ + ‖μ₁ • (C k 1 - x 1)‖ + ‖x 4 - C k 4‖ +
            ‖μ₂ • (x 2 - C k 2)‖ + ‖x 5 - C k 5‖ := by
          dsimp [W₀]
          exact (((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
              le_rfl)) le_rfl)))
      _ ≤ (Real.sqrt (min n₁ n₂ : ℝ) / δ₁ ^ 2) * d + μ₁ * d + d + μ₂ * d + d := by
          gcongr
          · exact hd_le 4
          · exact hd_le 5
      _ = c₀ * d := by dsimp [c₀]; ring
  have hW₁_le : ‖W₁‖ ≤ d := by dsimp [W₁]; rw [norm_sub_rev]; exact hd_le 4
  have hW₂_le : ‖W₂‖ ≤ c₂ * d := by
    have h0 : ‖(lam * (‖x 3‖⁻¹ - ‖C k 3‖⁻¹)) • toVec S‖ ≤
        (lam * Real.sqrt (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 2) * d := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hlam]
      calc lam * |‖x 3‖⁻¹ - ‖C k 3‖⁻¹| * ‖toVec S‖
          ≤ lam * (d / δ₂ ^ 2) * Real.sqrt (n₁ * n₂ * n₃ : ℝ) := by
            gcongr
            exact hinv3.trans (div_le_div_of_nonneg_right (hd_le 3) (sq_pos_of_pos hδ₂).le)
        _ = (lam * Real.sqrt (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 2) * d := by ring
    have h3 : ‖μ₃ • (C k 3 - x 3)‖ ≤ μ₃ * d := by
      rw [norm_smul, Real.norm_of_nonneg hμ₃.le,
        norm_sub_rev]; exact mul_le_mul_of_nonneg_left (hd_le 3) hμ₃.le
    calc ‖W₂‖
        ≤ ‖(lam * (‖x 3‖⁻¹ - ‖C k 3‖⁻¹)) • toVec S‖ + ‖x 5 - C k 5‖ +
            ‖μ₃ • (C k 3 - x 3)‖ + ‖x 6 - C k 6‖ := by
          dsimp [W₂]
          exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) le_rfl))
      _ ≤ (lam * Real.sqrt (n₁ * n₂ * n₃ : ℝ) / δ₂ ^ 2) * d + d + μ₃ * d + d := by
          gcongr
          · exact hd_le 5
          · exact hd_le 6
      _ = c₂ * d := by dsimp [c₂]; ring
  have hW₃_le : ‖W₃‖ ≤ d := by dsimp [W₃]; rw [norm_sub_rev]; exact hd_le 6
  have hW₄_le : ‖W₄‖ ≤ μ₁⁻¹ * d := by
    dsimp [W₄]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ₁.le)]
    exact mul_le_mul_of_nonneg_left (hd_le 4) (inv_nonneg.mpr hμ₁.le)
  have hW₅_le : ‖W₅‖ ≤ μ₂⁻¹ * d := by
    dsimp [W₅]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ₂.le)]
    exact mul_le_mul_of_nonneg_left (hd_le 5) (inv_nonneg.mpr hμ₂.le)
  have hW₆_le : ‖W₆‖ ≤ μ₃⁻¹ * d := by
    dsimp [W₆]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hμ₃.le)]
    exact mul_le_mul_of_nonneg_left (hd_le 6) (inv_nonneg.mpr hμ₃.le)
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_seven]
  simp only [W, mkTNFPlusStateVec_0, mkTNFPlusStateVec_1, mkTNFPlusStateVec_2,
    mkTNFPlusStateVec_3, mkTNFPlusStateVec_4, mkTNFPlusStateVec_5, mkTNFPlusStateVec_6]
  have hs0 : ‖W₀‖ ^ 2 ≤ c₀ ^ 2 * d ^ 2 := by
    calc ‖W₀‖ ^ 2 ≤ (c₀ * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW₀_le 2
      _ = c₀ ^ 2 * d ^ 2 := by ring
  have hs1 : ‖W₁‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW₁_le 2
  have hs2 : ‖W₂‖ ^ 2 ≤ c₂ ^ 2 * d ^ 2 := by
    calc ‖W₂‖ ^ 2 ≤ (c₂ * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW₂_le 2
      _ = c₂ ^ 2 * d ^ 2 := by ring
  have hs3 : ‖W₃‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW₃_le 2
  have hs4 : ‖W₄‖ ^ 2 ≤ μ₁⁻¹ ^ 2 * d ^ 2 := by
    calc ‖W₄‖ ^ 2 ≤ (μ₁⁻¹ * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW₄_le 2
      _ = μ₁⁻¹ ^ 2 * d ^ 2 := by ring
  have hs5 : ‖W₅‖ ^ 2 ≤ μ₂⁻¹ ^ 2 * d ^ 2 := by
    calc ‖W₅‖ ^ 2 ≤ (μ₂⁻¹ * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW₅_le 2
      _ = μ₂⁻¹ ^ 2 * d ^ 2 := by ring
  have hs6 : ‖W₆‖ ^ 2 ≤ μ₃⁻¹ ^ 2 * d ^ 2 := by
    calc ‖W₆‖ ^ 2 ≤ (μ₃⁻¹ * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW₆_le 2
      _ = μ₃⁻¹ ^ 2 * d ^ 2 := by ring
  calc ‖W₀‖ ^ 2 + ‖W₁‖ ^ 2 + ‖W₂‖ ^ 2 + ‖W₃‖ ^ 2 + ‖W₄‖ ^ 2 + ‖W₅‖ ^ 2 + ‖W₆‖ ^ 2
      ≤ c₀ ^ 2 * d ^ 2 + d ^ 2 + c₂ ^ 2 * d ^ 2 + d ^ 2 +
          μ₁⁻¹ ^ 2 * d ^ 2 + μ₂⁻¹ ^ 2 * d ^ 2 + μ₃⁻¹ ^ 2 * d ^ 2 := by gcongr
    _ ≤ κ₂ * d ^ 2 := by
        have hle : c₀ ^ 2 + 1 + c₂ ^ 2 + 1 + μ₁⁻¹ ^ 2 + μ₂⁻¹ ^ 2 + μ₃⁻¹ ^ 2 ≤ κ₂ := by
          dsimp [κ₂]; linarith
        calc c₀ ^ 2 * d ^ 2 + d ^ 2 + c₂ ^ 2 * d ^ 2 + d ^ 2 +
              μ₁⁻¹ ^ 2 * d ^ 2 + μ₂⁻¹ ^ 2 * d ^ 2 + μ₃⁻¹ ^ 2 * d ^ 2
            = (c₀ ^ 2 + 1 + c₂ ^ 2 + 1 + μ₁⁻¹ ^ 2 + μ₂⁻¹ ^ 2 + μ₃⁻¹ ^ 2) * d ^ 2 := by ring
          _ ≤ κ₂ * d ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg d)

end Papers.arxiv_2505_04063
