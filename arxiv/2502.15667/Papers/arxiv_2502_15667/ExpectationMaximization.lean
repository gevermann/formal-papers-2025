module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyou Liu, Mohammad Khosravi,
   "Probabilistic Formulations for System Identification of Linear Dynamics with Bilinear
   Observation Models", arXiv:2502.15667 (v1), https://arxiv.org/abs/2502.15667. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Invex
public import Papers.arxiv_2502_15667.EMObjective
public import Papers.arxiv_2502_15667.EMUpdates

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosDef

/-!
# EM Stationarity, Invexity, Coercivity, Recursive Feasibility, and Witnesses (`arXiv:2502.15667v1`)

Missing output-excitation sharpness counterexample, Proposition 3, Corollary 4 (Hanson invexity,
unique local/global optimality), Appendix E coercivity, Proposition 5 iterative EM trajectory
(`emSequence`) monotonicity, Section 4.2 Remark 2 non-convexity (`not_convexOn_mlCost_witness`),
and joint intended-domain `Fin 2` witness (`joint_intended_domain_fin2_witness`) for Diyou Liu
and Mohammad Khosravi (`arXiv:2502.15667v1`), proved under standard Lean axioms.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2502_15667

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix Kronecker Matrix.Norms.Elementwise RealInnerProductSpace

private lemma selfAdjoint_smul_one_fin {m : ℕ} (c : ℝ) :
    IsSelfAdjoint (c • (1 : Matrix (Fin m) (Fin m) ℝ)) :=
  isSelfAdjoint_of_transpose_eq (by rw [Matrix.transpose_smul, Matrix.transpose_one])

private lemma trace_transpose_mul_single_eq {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (W : Matrix α β ℝ) (i : α) (j : β) :
    (Wᵀ * Matrix.single i j (1 : ℝ)).trace = W i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.single_apply]
  rw [Finset.sum_eq_single j _ (by simp), Finset.sum_eq_single i _ (by simp)] <;>
    [simp; (intro r _ hr; simp [hr.symm]); (intro c _ hc; simp [hc.symm])]

/-! ### 3. Missing Output-Excitation Counterexample (Proposition 3 & Corollary 4 Sharpness) -/

section MissingOutputExcitationCounterexample

private lemma fin2_inputExcitation (u : Fin 2 → Fin 1 → ℝ) (h0 : u 0 0 = 0) (h1 : u 1 0 = 1) :
    InputExcitation u := by
  rw [inputExcitation_iff_transpose_mulVec_eq_zero]; intro z hz
  have hz0 := congrFun hz 0; have hz1 := congrFun hz 1
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, inputAugMatrix_apply,
    Fintype.sum_sum_type, Fintype.sum_unique, Fin.default_eq_zero, PUnit.default_eq_unit,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, h0, h1, zero_mul, one_mul, add_zero] at hz0 hz1
  ext (a | i); · cases a; exact hz0
  · rw [Subsingleton.elim i 0]; change z (Sum.inr 0) = 0; linarith

/-- **Sharpness Counterexample for `OutputExcitation` in Surrogate Minimization**: on `Fin 1` with
$n_D = 2$, $u = (0, 1)$, and $y = (0, 0)$, `θhat ∈ FeasibleParams` and `InputExcitation u` hold
while `OutputExcitation u y` fails; `emUpdateCovV θhat u y = 0`,
`emNextParams θhat u y ∉ FeasibleParams`, and `emJk θhat u y` has no stationary point and is
unbounded below on `FeasibleParams`. -/
theorem emJk_missing_outputExcitation_counterexample :
    let u : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ (0 : ℝ), fun _ ↦ 1]
    let y : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ (0 : ℝ), fun _ ↦ 0]
    let θhat : ParamSpace (Fin 1) (Fin 1) (Fin 1) :=
      ParamSpace.mk' 1 0 0 (fun _ ↦ 0) 0 0
        ⟨1, isSelfAdjoint_of_transpose_eq Matrix.transpose_one⟩
        ⟨1, isSelfAdjoint_of_transpose_eq Matrix.transpose_one⟩
        ⟨1, isSelfAdjoint_of_transpose_eq Matrix.transpose_one⟩
    θhat ∈ FeasibleParams (Fin 1) (Fin 1) (Fin 1) ∧ InputExcitation u ∧ ¬ OutputExcitation u y ∧
      emUpdateCovV θhat u y = 0 ∧ emNextParams θhat u y ∉ FeasibleParams (Fin 1) (Fin 1) (Fin 1) ∧
      (∀ θ ∈ FeasibleParams (Fin 1) (Fin 1) (Fin 1), fderiv ℝ (emJk θhat u y) θ ≠ 0) ∧
      ∀ B : ℝ, ∃ θ ∈ FeasibleParams (Fin 1) (Fin 1) (Fin 1), emJk θhat u y θ < B := by
  intro u y θhat
  have hθhat : θhat ∈ FeasibleParams (Fin 1) (Fin 1) (Fin 1) := by
    rw [mem_feasibleParams_iff]
    exact ⟨by simpa [θhat] using Matrix.PosDef.one, by simpa [θhat] using Matrix.PosDef.one,
      by simpa [θhat] using Matrix.PosDef.one⟩
  have hu : InputExcitation u := fin2_inputExcitation u rfl rfl
  have hny : ¬ OutputExcitation u y := by
    rw [outputExcitation_iff_transpose_mulVec_eq_zero]; intro h
    have h0 := h (Sum.elim 0 (fun _ ↦ 1)) (by
      ext t; fin_cases t <;> simp [Matrix.mulVec, dotProduct, ioDataMatrix_apply,
        Fintype.sum_sum_type, y])
    have h1 := congrFun h0 (Sum.inr 0); simp at h1
  have hy0 : ∀ t : Fin 2, y t = 0 := fun t ↦ by fin_cases t <;> ext <;> rfl
  have hY0 : emOutputMoment y = 0 := by
    rw [emOutputMoment_def]; exact Finset.sum_eq_zero fun t _ ↦ by ext; simp [hy0 t]
  have hCN0 : emCrossN θhat u y = 0 := by
    rw [emCrossN_def]; exact Finset.sum_eq_zero fun t _ ↦ by ext; simp [hy0 t]
  have hSv0 : emUpdateCovV θhat u y = 0 := by simp [emUpdateCovV_def, hY0, hCN0]
  have hnotFeas : emNextParams θhat u y ∉ FeasibleParams (Fin 1) (Fin 1) (Fin 1) := fun hmem ↦ by
    have hpd := FeasibleParams.covV_posDef hmem; rw [covV_emNextParams, hSv0] at hpd
    simpa using hpd.dotProduct_mulVec_pos (x := fun _ ↦ (1 : ℝ))
      fun h0 ↦ one_ne_zero (congrFun h0 0)
  have hnoStat : ∀ θ ∈ FeasibleParams (Fin 1) (Fin 1) (Fin 1),
      fderiv ℝ (emJk θhat u y) θ ≠ 0 := by
    intro θ hθ hstat
    have hN0 : θ.covV⁻¹ * (-emCrossN θhat u y + θ.matN * posteriorPsi θhat u y) = 0 := by
      ext i j
      have hd0 : fderiv ℝ (emJk θhat u y) θ ((paramPackedCLE (Fin 1) (Fin 1) (Fin 1)).symm
          (0, Matrix.single i j 1, 0, 0, 0, 0)) = 0 := by rw [hstat]; rfl
      rw [fderiv_emJk_dir hθhat hθ u y] at hd0
      simpa only [ZeroMemClass.coe_zero, dotProduct_zero, Matrix.mul_zero, Matrix.trace_zero,
        mul_zero, zero_add, add_zero, trace_transpose_mul_single_eq, Matrix.zero_apply] using hd0
    rw [hCN0, neg_zero, zero_add] at hN0
    have hSvU := (Matrix.isUnit_iff_isUnit_det θ.covV).mp (FeasibleParams.covV_posDef hθ).isUnit
    have hPsiU := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_posteriorPsi hθhat hu y).isUnit
    have hNzero : θ.matN = 0 := by
      have h1 : θ.matN * posteriorPsi θhat u y = 0 := by
        have := congrArg (θ.covV * ·) hN0
        rwa [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSvU, Matrix.one_mul,
          Matrix.mul_zero] at this
      have := congrArg (· * (posteriorPsi θhat u y)⁻¹) h1
      rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPsiU,
        Matrix.mul_one, Matrix.zero_mul] at this
    have hGk0 : emGk θhat u y θ.matN = 0 := by rw [emGk_eq_quad hθhat u y, hNzero, hCN0, hY0]; simp
    let H : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) :=
      ⟨1, isSelfAdjoint_of_transpose_eq Matrix.transpose_one⟩
    have hV0 : fderiv ℝ (emJk θhat u y) θ
        ((paramPackedCLE (Fin 1) (Fin 1) (Fin 1)).symm (0, 0, 0, 0, 0, H)) = 0 := by
      rw [hstat]; rfl
    rw [fderiv_emJk_dir hθhat hθ u y] at hV0
    simp only [H, ZeroMemClass.coe_zero, dotProduct_zero, Matrix.mul_zero, Matrix.trace_zero,
      mul_zero, zero_add, add_zero, hGk0, Matrix.zero_mul, sub_zero, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul, Nat.cast_ofNat] at hV0
    have htr_pos : 0 < θ.covV⁻¹.trace := by
      simpa [Matrix.trace, Matrix.diag_apply, dotProduct, Matrix.mulVec] using
        (FeasibleParams.covV_posDef hθ).inv.dotProduct_mulVec_pos (x := fun _ ↦ (1 : ℝ))
          fun h0 ↦ one_ne_zero (congrFun h0 0)
    linarith
  have hunbdd : ∀ B : ℝ, ∃ θ ∈ FeasibleParams (Fin 1) (Fin 1) (Fin 1), emJk θhat u y θ < B := by
    intro B; let c₀ := (1 / 2) * (emFk θhat u y 0).trace + (1 / 2) * (emHk θhat u y 0).trace
    let ε := Real.exp (B - c₀ - 1)
    let θ : ParamSpace (Fin 1) (Fin 1) (Fin 1) := ParamSpace.mk' 0 0 0 (fun _ ↦ 0) 0 0
      ⟨1, isSelfAdjoint_of_transpose_eq Matrix.transpose_one⟩
      ⟨1, isSelfAdjoint_of_transpose_eq Matrix.transpose_one⟩ ⟨ε • 1, selfAdjoint_smul_one_fin ε⟩
    refine ⟨θ, ⟨by simpa [θ] using Matrix.PosDef.one, by simpa [θ] using Matrix.PosDef.one,
      by simpa [θ] using Matrix.PosDef.one.smul (Real.exp_pos _)⟩, ?_⟩
    have hm0 : θ.matM = 0 := by ext _ (_ | _) <;> rfl
    have hn0 : θ.matN = 0 := by ext _ ((_ | ⟨_, _⟩) | _) <;> rfl
    have hGk0 : emGk θhat u y θ.matN = 0 := by rw [emGk_eq_quad hθhat u y, hn0, hCN0, hY0]; simp
    rw [emJk_def, hm0, hGk0]
    simp only [θ, ParamSpace.covX0_mk', ParamSpace.covW_mk', ParamSpace.covV_mk',
      ParamSpace.meanX0_mk', Matrix.det_one, Real.log_one,
      Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix (Fin 1) (Fin 1) ℝ)), Matrix.one_mul,
      Matrix.trace_zero, mul_zero, add_zero, Matrix.det_smul, Fintype.card_fin, pow_one, mul_one,
      Nat.cast_ofNat]
    rw [Real.log_exp]; dsimp only [c₀]; linarith
  exact ⟨hθhat, hu, hny, hSv0, hnotFeas, hnoStat, hunbdd⟩

end MissingOutputExcitationCounterexample

/-! ### 4. Proposition 3, Corollary 4 (Invexity, Coercivity) & Proposition 5 (Iterative EM) -/

section MainEMTheorems

private lemma posSemidef_trace_mul_nonneg {α : Type*} [Fintype α]
    {A B : Matrix α α ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  classical
  let U : Matrix α α ℝ := hB.isHermitian.eigenvectorUnitary
  obtain ⟨lam, hlam, hBspec⟩ : ∃ lam : α → ℝ, (∀ i, 0 ≤ lam i) ∧ B = U * Matrix.diagonal lam * Uᵀ :=
    ⟨hB.isHermitian.eigenvalues, hB.eigenvalues_nonneg, by
      simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hB.isHermitian.spectral_theorem⟩
  have htr : (A * B).trace = ∑ i : α, (Uᵀ * A * U) i i * lam i := by
    calc (A * B).trace = ((A * U * Matrix.diagonal lam) * Uᵀ).trace := by
          rw [hBspec]; simp [Matrix.mul_assoc]
      _ = (Uᵀ * (A * U * Matrix.diagonal lam)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᵀ * A * U) * Matrix.diagonal lam).trace := by simp [Matrix.mul_assoc]
      _ = ∑ i : α, (Uᵀ * A * U) i i * lam i := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  rw [htr]; refine Finset.sum_nonneg fun i _ ↦ mul_nonneg ?_ (hlam i)
  have hdiag : (Uᵀ * A * U) i i = U.col i ⬝ᵥ (A *ᵥ U.col i) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Matrix.col_apply, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdiag]; simpa using hA.re_dotProduct_nonneg (U.col i)

private lemma sym_grad_eq_zero_of_trace_eq_zero {α : Type*} [Fintype α] {G : Matrix α α ℝ}
    (hGsym : Gᵀ = G) (h0 : ∀ H : selfAdjoint (Matrix α α ℝ), (G * H.1).trace = 0) : G = 0 := by
  have htr := h0 ⟨G, isSelfAdjoint_of_transpose_eq hGsym⟩
  have hsq : ∑ i : α, ∑ j : α, G i j ^ 2 = 0 := by
    have h1 : (G * G).trace = ∑ i : α, ∑ j : α, G i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← congrFun (congrFun hGsym i) j, Matrix.transpose_apply]
    linarith
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦
    sq_nonneg (G r c)).mp hsq i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
    sq_nonneg (G i c)).mp hi j (Finset.mem_univ j))

private lemma mat_right_solve {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {S : Matrix α α ℝ} {B X : Matrix α β ℝ} {A : Matrix β β ℝ}
    (hSu : IsUnit S.det) (hAu : IsUnit A.det) (hG : S⁻¹ * (-B + X * A) = 0) : X = B * A⁻¹ := by
  have h1 := congrArg (S * ·) hG
  rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSu, Matrix.one_mul, Matrix.mul_zero] at h1
  have h2 : X * A = B := by simpa using eq_neg_of_add_eq_zero_right h1
  have h3 := congrArg (· * A⁻¹) h2
  rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hAu, Matrix.mul_one] at h3

private lemma cov_sandwich_solve {α : Type*} [Fintype α] [DecidableEq α] {c : ℝ}
    {S Q : Matrix α α ℝ} (hSu : IsUnit S.det) (hSt : Sᵀ = S) (hQt : Qᵀ = Q)
    (h0 : ∀ H : selfAdjoint (Matrix α α ℝ), ((c • S⁻¹ - S⁻¹ * Q * S⁻¹) * H.1).trace = 0) :
    c • S = Q := by
  have hG0 := sym_grad_eq_zero_of_trace_eq_zero
    (by simp [hSt, hQt, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]) h0
  have hmul : S * (c • S⁻¹ - S⁻¹ * Q * S⁻¹) * S = c • S - Q := by
    calc S * (c • S⁻¹ - S⁻¹ * Q * S⁻¹) * S
        = c • ((S * S⁻¹) * S) - (S * S⁻¹) * Q * (S⁻¹ * S) := by
          simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = c • S - Q := by
          rw [Matrix.mul_nonsing_inv _ hSu, Matrix.nonsing_inv_mul _ hSu, Matrix.one_mul,
            Matrix.one_mul, Matrix.mul_one]
  rw [hG0, Matrix.mul_zero, Matrix.zero_mul] at hmul; exact sub_eq_zero.mp hmul.symm

variable {nx nu ny : Type*} [Fintype nx] [DecidableEq nx] [Fintype nu] [Fintype ny] [DecidableEq ny]

section DecidableNuMain
variable [DecidableEq nu]

/-- **Stationarity Equivalence on `FeasibleParams`**: for $\hat{\theta}, \theta \in \Theta$ and
`InputExcitation u`, $\nabla J_k(\theta) = 0 \iff \theta = \hat{\theta}_{k+1}$. -/
theorem emJk_stationary_iff_eq_emNextParams {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    {u : Fin nD → nu → ℝ} (hu : InputExcitation u) {y : Fin nD → ny → ℝ} :
    fderiv ℝ (emJk θhat u y) θ = 0 ↔ θ = emNextParams θhat u y := by
  have hnD : (nD : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hu.one_le_horizon)
  have hPhiU := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_posteriorPhi hθhat hu y).isUnit
  have hPsiU := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_posteriorPsi hθhat hu y).isUnit
  have hX0U := (Matrix.isUnit_iff_isUnit_det _).mp (FeasibleParams.covX0_posDef hθ).isUnit
  have hWU := (Matrix.isUnit_iff_isUnit_det _).mp (FeasibleParams.covW_posDef hθ).isUnit
  have hVU := (Matrix.isUnit_iff_isUnit_det _).mp (FeasibleParams.covV_posDef hθ).isUnit
  refine ⟨fun hstat ↦ ?_, fun heq ↦ ?_⟩
  · have hdir (q : PackedParam nx nu ny) :
        fderiv ℝ (emJk θhat u y) θ ((paramPackedCLE nx nu ny).symm q) = 0 := by rw [hstat]; rfl
    have hmean : θ.meanX0 = emUpdateMeanX0 θhat u y := by
      have hv : θ.covX0⁻¹ *ᵥ (θ.meanX0 - rtsMean θhat u y 0) = 0 := by
        ext i; have hd0 := hdir (0, 0, Pi.single i 1, 0, 0, 0)
        rw [fderiv_emJk_dir hθhat hθ u y] at hd0; simpa [dotProduct_single] using hd0
      have hsub := congrArg (θ.covX0 *ᵥ ·) hv
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hX0U, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hsub; exact sub_eq_zero.mp hsub
    have hM : θ.matM = emUpdateM θhat u y := mat_right_solve hWU hPhiU <| by
      ext i j; have hd0 := hdir (Matrix.single i j 1, 0, 0, 0, 0, 0)
      rw [fderiv_emJk_dir hθhat hθ u y] at hd0
      simpa only [ZeroMemClass.coe_zero, dotProduct_zero, Matrix.mul_zero, Matrix.trace_zero,
        mul_zero, zero_add, add_zero, trace_transpose_mul_single_eq, Matrix.zero_apply] using hd0
    have hN : θ.matN = emUpdateN θhat u y := mat_right_solve hVU hPsiU <| by
      ext i j; have hd0 := hdir (0, Matrix.single i j 1, 0, 0, 0, 0)
      rw [fderiv_emJk_dir hθhat hθ u y] at hd0
      simpa only [ZeroMemClass.coe_zero, dotProduct_zero, Matrix.mul_zero, Matrix.trace_zero,
        mul_zero, zero_add, add_zero, trace_transpose_mul_single_eq, Matrix.zero_apply] using hd0
    have hSx0 : θ.covX0 = emUpdateCovX0 θhat u y := by
      have h1 := cov_sandwich_solve (c := 1) hX0U θ.covX0_transpose
        (emFk_transpose θhat u y _) fun H ↦ by
          have hd0 := hdir (0, 0, 0, H, 0, 0); rw [fderiv_emJk_dir hθhat hθ u y] at hd0
          simp only [ZeroMemClass.coe_zero, dotProduct_zero, Matrix.mul_zero, Matrix.trace_zero,
            mul_zero, zero_add, add_zero] at hd0
          rw [one_smul]; exact mul_eq_zero.mp hd0 |>.resolve_left (by norm_num)
      rw [one_smul] at h1; rw [h1, hmean, ← emUpdateCovX0_eq_emFk hθhat u y]
    have hSw : θ.covW = emUpdateCovW θhat u y := by
      have h1 := cov_sandwich_solve (c := (nD : ℝ)) hWU θ.covW_transpose
        (emHk_transpose θhat u y _) fun H ↦ by
          have hd0 := hdir (0, 0, 0, 0, H, 0); rw [fderiv_emJk_dir hθhat hθ u y] at hd0
          simp only [ZeroMemClass.coe_zero, dotProduct_zero, Matrix.mul_zero, Matrix.trace_zero,
            mul_zero, zero_add, add_zero] at hd0
          exact mul_eq_zero.mp hd0 |>.resolve_left (by norm_num)
      rw [emUpdateCovW_eq_smul_emHk hθhat hu y, ← hM, ← h1, one_div, inv_smul_smul₀ hnD]
    have hSv : θ.covV = emUpdateCovV θhat u y := by
      have h1 := cov_sandwich_solve (c := (nD : ℝ)) hVU θ.covV_transpose
        (emGk_transpose θhat u y _) fun H ↦ by
          have hd0 := hdir (0, 0, 0, 0, 0, H); rw [fderiv_emJk_dir hθhat hθ u y] at hd0
          simp only [ZeroMemClass.coe_zero, dotProduct_zero, Matrix.mul_zero, Matrix.trace_zero,
            mul_zero, zero_add, add_zero] at hd0
          exact mul_eq_zero.mp hd0 |>.resolve_left (by norm_num)
      rw [emUpdateCovV_eq_smul_emGk hθhat hu y, ← hN, ← h1, one_div, inv_smul_smul₀ hnD]
    have hAB := congrArg packMatMEquiv.symm (hM.trans (matM_emNextParams θhat u y).symm)
    rw [ParamSpace.matM_def, ParamSpace.matM_def, ← packMatMEquiv_apply (θ.matA, θ.matB),
      ← packMatMEquiv_apply ((emNextParams θhat u y).matA, (emNextParams θhat u y).matB),
      packMatMEquiv.symm_apply_apply, packMatMEquiv.symm_apply_apply] at hAB
    have hCD := congrArg packMatNEquiv.symm (hN.trans (matN_emNextParams θhat u y).symm)
    rw [ParamSpace.matN_def, ParamSpace.matN_def,
      ← packMatNEquiv_apply (θ.matC0, θ.matC, θ.matD),
      ← packMatNEquiv_apply ((emNextParams θhat u y).matC0, (emNextParams θhat u y).matC,
        (emNextParams θhat u y).matD),
      packMatNEquiv.symm_apply_apply, packMatNEquiv.symm_apply_apply] at hCD
    have hA : θ.matA = (emNextParams θhat u y).matA := (Prod.mk.inj hAB).1
    have hB : θ.matB = (emNextParams θhat u y).matB := (Prod.mk.inj hAB).2
    have hC0 : θ.matC0 = (emNextParams θhat u y).matC0 := (Prod.mk.inj hCD).1
    have hCD2 := (Prod.mk.inj hCD).2
    have hC : θ.matC = (emNextParams θhat u y).matC := (Prod.mk.inj hCD2).1
    have hD : θ.matD = (emNextParams θhat u y).matD := (Prod.mk.inj hCD2).2
    exact ParamSpace.ext hA hB hC0 hC hD hmean
      (Subtype.ext hSx0) (Subtype.ext hSw) (Subtype.ext hSv)
  · subst heq; refine ContinuousLinearMap.ext fun dθ ↦ ?_
    change fderiv ℝ (emJk θhat u y) (emNextParams θhat u y) dθ = 0
    have hHsc : emHk θhat u y (emUpdateM θhat u y) = (nD : ℝ) • (emNextParams θhat u y).covW := by
      rw [covW_emNextParams, emUpdateCovW_eq_smul_emHk hθhat hu y, smul_smul,
        mul_one_div_cancel hnD, one_smul]
    have hGsc : emGk θhat u y (emUpdateN θhat u y) = (nD : ℝ) • (emNextParams θhat u y).covV := by
      rw [covV_emNextParams, emUpdateCovV_eq_smul_emGk hθhat hu y, smul_smul,
        mul_one_div_cancel hnD, one_smul]
    rw [(fderiv_emJk_apply hθhat hθ u y).2 dθ, meanX0_emNextParams, emUpdateMeanX0_def, sub_self,
      matM_emNextParams, matN_emNextParams, hHsc, hGsc, emUpdateM_def, emUpdateN_def,
      Matrix.mul_assoc (emCrossM θhat u y), Matrix.nonsing_inv_mul _ hPhiU, Matrix.mul_one,
      Matrix.mul_assoc (emCrossN θhat u y), Matrix.nonsing_inv_mul _ hPsiU, Matrix.mul_one,
      neg_add_cancel, neg_add_cancel, ← emUpdateMeanX0_def θhat u y,
      ← emUpdateCovX0_eq_emFk hθhat u y, ← covX0_emNextParams,
      Matrix.nonsing_inv_mul _ hX0U, Matrix.one_mul, sub_self,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.nonsing_inv_mul _ hWU, Matrix.nonsing_inv_mul _ hVU, Matrix.one_mul, Matrix.one_mul,
      sub_self, sub_self]; simp

private noncomputable def spdOptConst (α : Type*) [Fintype α] [DecidableEq α] (a b : ℝ)
    (P : Matrix α α ℝ) : ℝ := a * Real.log ((b / a) • P).det + a * Fintype.card α

private lemma spdLogDetTraceInv_ge_const {α : Type*} [Fintype α] [DecidableEq α] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {P : Matrix α α ℝ} (hP : P.PosDef)
    {X : selfAdjoint (Matrix α α ℝ)} (hX : X ∈ Optimization.spdCone α) :
    spdOptConst α a b P ≤ Optimization.spdLogDetTraceInv a b P X := by
  obtain ⟨hX₀, hmin⟩ := Optimization.isMinOn_spdLogDetTraceInv ha hb hP
  have hle := hmin hX; dsimp only [spdOptConst]
  rwa [Optimization.spdLogDetTraceInv_opt_val ha hb hP hX₀ rfl] at hle

/-- **Global Optimality of the Closed-Form M-Step Update (`emJk_isMinOn`)**. -/
theorem emJk_isMinOn {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y) :
    IsMinOn (emJk θhat u y) (FeasibleParams nx nu ny) (emNextParams θhat u y) := by
  intro θ hθ; have hnD : (0 : ℝ) < (nD : ℝ) := Nat.cast_pos.mpr hu.one_le_horizon
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hnD2 : (0 : ℝ) < (nD : ℝ) / 2 := half_pos hnD
  set θ1 := emNextParams θhat u y
  have hθ1 : θ1 ∈ FeasibleParams nx nu ny := emNextParams_mem_feasibleParams hθhat hu hy
  have hF_le : (θ.covX0⁻¹ * emFk θhat u y θ1.meanX0).trace ≤
      (θ.covX0⁻¹ * emFk θhat u y θ.meanX0).trace := by
    rw [emFk_eq_rtsCov_add hθhat u y θ.meanX0, meanX0_emNextParams,
      ← emUpdateCovX0_eq_emFk hθhat u y, emUpdateCovX0_def, Matrix.mul_add, Matrix.trace_add]
    have hvpsd := Matrix.posSemidef_vecMulVec_self_star (rtsMean θhat u y 0 - θ.meanX0)
    rw [star_trivial] at hvpsd
    linarith [posSemidef_trace_mul_nonneg (FeasibleParams.covX0_posDef hθ).inv.posSemidef hvpsd]
  have hH_le : (θ.covW⁻¹ * emHk θhat u y θ1.matM).trace ≤
      (θ.covW⁻¹ * emHk θhat u y θ.matM).trace := by
    have hq := emHk_eq_opt_add hθhat hu y θ.matM
    rw [matM_emNextParams, emUpdateM_def, hq.2.1, Matrix.mul_add, Matrix.trace_add]
    linarith [posSemidef_trace_mul_nonneg (FeasibleParams.covW_posDef hθ).inv.posSemidef
      (by simpa only [hq.2.1, add_sub_cancel_left] using hq.2.2)]
  have hG_le : (θ.covV⁻¹ * emGk θhat u y θ1.matN).trace ≤
      (θ.covV⁻¹ * emGk θhat u y θ.matN).trace := by
    have hq := emGk_eq_opt_add hθhat hu y θ.matN
    rw [matN_emNextParams, emUpdateN_def, hq.2.1, Matrix.mul_add, Matrix.trace_add]
    linarith [posSemidef_trace_mul_nonneg (FeasibleParams.covV_posDef hθ).inv.posSemidef
      (by simpa only [hq.2.1, add_sub_cancel_left] using hq.2.2)]
  have hoptF := Optimization.spdLogDetTraceInv_opt_val h12 h12
    (emFk_posDef hθhat u y θ1.meanX0).1 (symCovX0_spd hθ1) (by
      rw [div_self h12.ne', one_smul, ← ParamSpace.covX0_def, covX0_emNextParams,
        meanX0_emNextParams, emUpdateCovX0_eq_emFk hθhat u y])
  have hminF :=
    spdLogDetTraceInv_ge_const h12 h12 (emFk_posDef hθhat u y θ1.meanX0).1 (symCovX0_spd hθ)
  have hoptH := Optimization.spdLogDetTraceInv_opt_val hnD2 h12
    ((emHk_posDef hθhat hu y).2.1 θ1.matM) (symCovW_spd hθ1) (by
      rw [show (1 / 2 : ℝ) / ((nD : ℝ) / 2) = 1 / (nD : ℝ) by field_simp [hnD.ne'],
        ← ParamSpace.covW_def, covW_emNextParams, matM_emNextParams,
        emUpdateCovW_eq_smul_emHk hθhat hu y])
  have hminH := spdLogDetTraceInv_ge_const hnD2 h12 ((emHk_posDef hθhat hu y).2.1 θ1.matM)
    (symCovW_spd hθ)
  have hoptG := Optimization.spdLogDetTraceInv_opt_val hnD2 h12
    ((emGk_posDef hθhat hu hy).1 θ1.matN) (symCovV_spd hθ1) (by
      rw [show (1 / 2 : ℝ) / ((nD : ℝ) / 2) = 1 / (nD : ℝ) by field_simp [hnD.ne'],
        ← ParamSpace.covV_def, covV_emNextParams, matN_emNextParams,
        emUpdateCovV_eq_smul_emGk hθhat hu y])
  have hminG := spdLogDetTraceInv_ge_const hnD2 h12 ((emGk_posDef hθhat hu hy).1 θ1.matN)
    (symCovV_spd hθ)
  dsimp only [spdOptConst] at hminF hminH hminG
  simp only [Optimization.spdLogDetTraceInv_apply, ← ParamSpace.covX0_def, ← ParamSpace.covW_def,
    ← ParamSpace.covV_def] at hoptF hminF hoptH hminH hoptG hminG
  change emJk θhat u y θ1 ≤ emJk θhat u y θ; rw [emJk_def, emJk_def]; linarith

/-- **Invexity, Unique Local Optimality, and Strict Global Optimality of $J_k$**: under
$\hat{\theta} \in \Theta$, `InputExcitation u`, and `OutputExcitation u y`, `emJk θhat u y` is
differentiable invex on $\Theta$ with unique local and strict global minimizer
`emNextParams θhat u y`. -/
theorem emJk_invex_unique_local_and_strict_min {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y) :
    Optimization.IsInvexOn (FeasibleParams nx nu ny) (emJk θhat u y) ∧
      (∀ θ ∈ FeasibleParams nx nu ny,
        IsLocalMin (emJk θhat u y) θ ↔ θ = emNextParams θhat u y) ∧
      ∀ θ ∈ FeasibleParams nx nu ny, θ ≠ emNextParams θhat u y →
        emJk θhat u y (emNextParams θhat u y) < emJk θhat u y θ :=
  Optimization.unique_isLocalMin_and_strict_min_of_unique_stationary_isMinOn isOpen_feasibleParams
    (fun _ hθ ↦ differentiableAt_emJk hθhat hθ u y)
    (emNextParams_mem_feasibleParams hθhat hu hy) (emJk_isMinOn hθhat hu hy)
    fun _ hθ h0 ↦ (emJk_stationary_iff_eq_emNextParams hθhat hθ hu).mp h0

/-- **Unique Local Minimizer Characterization**: for $\hat{\theta}, \theta \in \Theta$,
`InputExcitation u`, and `OutputExcitation u y`, `θ` is a local minimizer of `emJk θhat u y`
iff `θ = emNextParams θhat u y`. -/
theorem emJk_isLocalMin_iff_eq_emNextParams {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    {u : Fin nD → nu → ℝ} (hu : InputExcitation u) {y : Fin nD → ny → ℝ}
    (hy : OutputExcitation u y) : IsLocalMin (emJk θhat u y) θ ↔ θ = emNextParams θhat u y :=
  (emJk_invex_unique_local_and_strict_min hθhat hu hy).2.1 θ hθ

/-- **Strict Global Minimizer**: under $\hat{\theta}, \theta \in \Theta$, `InputExcitation u`, and
`OutputExcitation u y`, `emNextParams θhat u y` strictly minimizes `emJk θhat u y` over $\Theta$.
-/
theorem emJk_strict_global_min {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    {u : Fin nD → nu → ℝ} (hu : InputExcitation u) {y : Fin nD → ny → ℝ}
    (hy : OutputExcitation u y) (hne : θ ≠ emNextParams θhat u y) :
    emJk θhat u y (emNextParams θhat u y) < emJk θhat u y θ :=
  (emJk_invex_unique_local_and_strict_min hθhat hu hy).2.2 θ hθ hne

/-- Dual global optimality of `emNextParams θhat u y` for $Q(\cdot \mid \hat{\theta})$. -/
theorem emQ_isMaxOn {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y) :
    IsMaxOn (emQ θhat u y) (FeasibleParams nx nu ny) (emNextParams θhat u y) :=
  (isMaxOn_emQ_iff_isMinOn_emJk θhat (emNextParams_mem_feasibleParams hθhat hu hy) u y).mpr
    (emJk_isMinOn hθhat hu hy)

/-- Strict global maximality of `emNextParams θhat u y` for $Q(\cdot \mid \hat{\theta})$. -/
theorem emQ_strict_global_max {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    {u : Fin nD → nu → ℝ} (hu : InputExcitation u) {y : Fin nD → ny → ℝ}
    (hy : OutputExcitation u y) (hne : θ ≠ emNextParams θhat u y) :
    emQ θhat u y θ < emQ θhat u y (emNextParams θhat u y) := by
  linarith [emQ_sub_eq_neg_emJk_sub θhat hθ (emNextParams_mem_feasibleParams hθhat hu hy) u y,
    emJk_strict_global_min hθhat hθ hu hy hne]

/-! #### Proposition 5 Iterative EM Sequence & Log-Likelihood Monotonicity -/

/-- Iterative EM parameter sequence $\hat{\theta}_0, \hat{\theta}_1, \dots$ generated by iterating
`emNextParams`. -/
def emSequence {nD : ℕ} (θ₀ : ParamSpace nx nu ny) (u : Fin nD → nu → ℝ)
    (y : Fin nD → ny → ℝ) : ℕ → ParamSpace nx nu ny
  | 0 => θ₀
  | k + 1 => emNextParams (emSequence θ₀ u y k) u y

@[simp, grind =] theorem emSequence_zero {nD : ℕ} (θ₀ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) : emSequence θ₀ u y 0 = θ₀ := rfl
@[simp, grind =] theorem emSequence_succ {nD : ℕ} (θ₀ : ParamSpace nx nu ny)
    (u : Fin nD → nu → ℝ) (y : Fin nD → ny → ℝ) (k : ℕ) :
    emSequence θ₀ u y (k + 1) = emNextParams (emSequence θ₀ u y k) u y := rfl

/-- **Recursive Feasibility of the EM Sequence**: under $\theta_0 \in \Theta$, `InputExcitation u`,
and `OutputExcitation u y`, every iterate `emSequence θ₀ u y k` remains in
`FeasibleParams nx nu ny`. -/
theorem emSequence_mem_feasibleParams {nD : ℕ} {θ₀ : ParamSpace nx nu ny}
    (hθ₀ : θ₀ ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y) (k : ℕ) :
    emSequence θ₀ u y k ∈ FeasibleParams nx nu ny := by
  induction k with
  | zero => exact hθ₀
  | succ _ ih => exact emNextParams_mem_feasibleParams ih hu hy

/-- Each iterate `emSequence θ₀ u y (k + 1)` minimizes $J_k$ over $\Theta$. -/
theorem emSequence_succ_isMinOn_emJk {nD : ℕ} {θ₀ : ParamSpace nx nu ny}
    (hθ₀ : θ₀ ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y) (k : ℕ) :
    IsMinOn (emJk (emSequence θ₀ u y k) u y) (FeasibleParams nx nu ny)
      (emSequence θ₀ u y (k + 1)) :=
  emJk_isMinOn (emSequence_mem_feasibleParams hθ₀ hu hy k) hu hy

/-- Each iterate `emSequence θ₀ u y (k + 1)` maximizes $Q(\cdot \mid \hat{\theta}_k)$
over $\Theta$. -/
theorem emSequence_succ_isMaxOn_emQ {nD : ℕ} {θ₀ : ParamSpace nx nu ny}
    (hθ₀ : θ₀ ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y) (k : ℕ) :
    IsMaxOn (emQ (emSequence θ₀ u y k) u y) (FeasibleParams nx nu ny)
      (emSequence θ₀ u y (k + 1)) :=
  emQ_isMaxOn (emSequence_mem_feasibleParams hθ₀ hu hy k) hu hy

/-- **EM Log-Likelihood Monotonicity**: along `emSequence θ₀ u y` with $\theta_0 \in \Theta$,
`InputExcitation u`, and `OutputExcitation u y`, $\log p(\mathbf{y} \mid \hat{\theta}_k,
\mathbf{u})$ is nondecreasing. -/
theorem log_marginalLikelihood_emSequence_mono {nD : ℕ} {θ₀ : ParamSpace nx nu ny}
    (hθ₀ : θ₀ ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y) (k : ℕ) :
    Real.log (marginalLikelihood (emSequence θ₀ u y k) u y) ≤
      Real.log (marginalLikelihood (emSequence θ₀ u y (k + 1)) u y) := by
  have hk := emSequence_mem_feasibleParams hθ₀ hu hy k
  have hk1 := emSequence_mem_feasibleParams hθ₀ hu hy (k + 1)
  have hQ : emQ (emSequence θ₀ u y k) u y (emSequence θ₀ u y k) ≤
      emQ (emSequence θ₀ u y k) u y (emSequence θ₀ u y (k + 1)) :=
    emSequence_succ_isMaxOn_emQ hθ₀ hu hy k hk
  linarith [hQ, emQ_sub_le_log_marginalLikelihood_sub hk hk1 u y]

/-- **Strict EM Log-Likelihood Increase** whenever $\hat{\theta}_{k+1} \ne \hat{\theta}_k$. -/
theorem log_marginalLikelihood_emSequence_strict_mono {nD : ℕ} {θ₀ : ParamSpace nx nu ny}
    (hθ₀ : θ₀ ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y) (k : ℕ)
    (hne : emSequence θ₀ u y (k + 1) ≠ emSequence θ₀ u y k) :
    Real.log (marginalLikelihood (emSequence θ₀ u y k) u y) <
      Real.log (marginalLikelihood (emSequence θ₀ u y (k + 1)) u y) := by
  have hk := emSequence_mem_feasibleParams hθ₀ hu hy k
  have hk1 := emSequence_mem_feasibleParams hθ₀ hu hy (k + 1)
  have hQ := emQ_strict_global_max hk hk hu hy hne.symm
  rw [← emSequence_succ] at hQ; linarith [emQ_sub_le_log_marginalLikelihood_sub hk hk1 u y]

/-- **EM Marginal Likelihood Monotonicity**. -/
theorem marginalLikelihood_emSequence_mono {nD : ℕ} {θ₀ : ParamSpace nx nu ny}
    (hθ₀ : θ₀ ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y) (k : ℕ) :
    marginalLikelihood (emSequence θ₀ u y k) u y ≤
      marginalLikelihood (emSequence θ₀ u y (k + 1)) u y :=
  (Real.log_le_log_iff (marginalLikelihood_pos (emSequence_mem_feasibleParams hθ₀ hu hy k) u y)
    (marginalLikelihood_pos (emSequence_mem_feasibleParams hθ₀ hu hy (k + 1)) u y)).mp
    (log_marginalLikelihood_emSequence_mono hθ₀ hu hy k)

/-- **EM Maximum Likelihood Cost Monotonicity**: $J(\hat{\theta}_{k+1}) \le J(\hat{\theta}_k)$. -/
theorem mlCost_emSequence_antitone {nD : ℕ} {θ₀ : ParamSpace nx nu ny}
    (hθ₀ : θ₀ ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y) (k : ℕ) :
    mlCost u y (emSequence θ₀ u y (k + 1)) ≤ mlCost u y (emSequence θ₀ u y k) :=
  (marginalLikelihood_le_iff_mlCost_le (emSequence_mem_feasibleParams hθ₀ hu hy k)
    (emSequence_mem_feasibleParams hθ₀ hu hy (k + 1)) u y).mp
    (marginalLikelihood_emSequence_mono hθ₀ hu hy k)

end DecidableNuMain

/-- **Unique Stationary Point in `FeasibleParams`**: under $\hat{\theta} \in \Theta$,
`InputExcitation u`, and `OutputExcitation u y`, `emJk θhat u y` has a unique stationary point
in $\Theta$. -/
theorem existsUnique_emJk_stationary {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y) :
    ∃! θ, θ ∈ FeasibleParams nx nu ny ∧ fderiv ℝ (emJk θhat u y) θ = 0 := by
  classical
  exact ⟨emNextParams θhat u y,
    ⟨emNextParams_mem_feasibleParams hθhat hu hy,
      (emJk_stationary_iff_eq_emNextParams hθhat (emNextParams_mem_feasibleParams hθhat hu hy)
        hu).mpr rfl⟩,
    fun _ ⟨hθ, h0⟩ ↦ (emJk_stationary_iff_eq_emNextParams hθhat hθ hu).mp h0⟩

/-- **Differentiable Invexity of $J_k$**: under $\hat{\theta} \in \Theta$, `InputExcitation u`,
and `OutputExcitation u y`, `emJk θhat u y` is invex on `FeasibleParams nx nu ny`. -/
theorem isInvexOn_emJk {nD : ℕ} {θhat : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) {u : Fin nD → nu → ℝ} (hu : InputExcitation u)
    {y : Fin nD → ny → ℝ} (hy : OutputExcitation u y) :
    Optimization.IsInvexOn (FeasibleParams nx nu ny) (emJk θhat u y) := by
  classical exact (emJk_invex_unique_local_and_strict_min hθhat hu hy).1

/-! #### Appendix E Boundary and Radial Coercivity of $J_k$ -/

private lemma spdLogDetTraceInv_norm_radius {α : Type*} [Fintype α] [DecidableEq α] {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {P : Matrix α α ℝ} (hP : P.PosDef) (T : ℝ) :
    ∃ R ≥ (1 : ℝ), ∀ X ∈ Optimization.spdCone α, R ≤ ‖X‖ →
      T ≤ Optimization.spdLogDetTraceInv a b P X := by
  by_contra hno; push Not at hno
  choose X hX_cone hX_norm hX_lt using fun n : ℕ ↦ hno (n + 1 : ℝ) (by linarith)
  have ht := Optimization.tendsto_spdLogDetTraceInv_atTop_of_norm_atTop ha hb hP
    (tendsto_atTop_mono (fun n ↦ hX_norm n)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)) (Eventually.of_forall hX_cone)
  obtain ⟨n, hn⟩ := (ht.eventually_ge_atTop T).exists; linarith [hX_lt n]

private lemma emJk_ge_spd_lower_sum [DecidableEq nu] {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    {u : Fin nD → nu → ℝ} (hu : InputExcitation u) {y : Fin nD → ny → ℝ}
    (hy : OutputExcitation u y) :
    Optimization.spdLogDetTraceInv (1 / 2) (1 / 2) (rtsCov θhat u 0) θ.symCovX0 +
      Optimization.spdLogDetTraceInv ((nD : ℝ) / 2) (1 / 2) (emHkLowerBound θhat u) θ.symCovW +
      Optimization.spdLogDetTraceInv ((nD : ℝ) / 2) (1 / 2)
        (emGk θhat u y (emUpdateN θhat u y)) θ.symCovV ≤ emJk θhat u y θ := by
  have hF := posSemidef_trace_mul_nonneg (FeasibleParams.covX0_posDef hθ).inv.posSemidef
    (emFk_posDef hθhat u y θ.meanX0).2.2
  have hH := posSemidef_trace_mul_nonneg (FeasibleParams.covW_posDef hθ).inv.posSemidef
    ((emHk_posDef hθhat hu y).2.2 θ.matM)
  have hG := posSemidef_trace_mul_nonneg (FeasibleParams.covV_posDef hθ).inv.posSemidef
    ((emGk_posDef hθhat hu hy).2.2 θ.matN)
  simp only [Matrix.mul_sub, Matrix.trace_sub, sub_nonneg] at hF hH hG
  rw [emJk_def]; simp only [Optimization.spdLogDetTraceInv_apply, emUpdateN_def,
    ← ParamSpace.covX0_def, ← ParamSpace.covW_def, ← ParamSpace.covV_def]; linarith

private lemma tendsto_boundary_branch {ι α : Type*} [Fintype α] [DecidableEq α] {l : Filter ι}
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) {P : Matrix α α ℝ} (hP : P.PosDef)
    {proj : ι → selfAdjoint (Matrix α α ℝ)} {S₀ : selfAdjoint (Matrix α α ℝ)}
    {g : ι → ℝ} (hproj : Tendsto proj l (𝓝 S₀)) (hcone : ∀ᶠ z in l, proj z ∈ Optimization.spdCone α)
    (hnot : ¬ (S₀ : Matrix α α ℝ).PosDef)
    (hmono : ∀ᶠ z in l, Optimization.spdLogDetTraceInv a b P (proj z) + c ≤ g z) :
    Tendsto g l atTop :=
  tendsto_atTop_mono' _ hmono
    ((Optimization.tendsto_spdLogDetTraceInv_atTop_of_not_posDef ha hb hP hproj hcone
      (by rw [Optimization.mem_spdCone_iff]; exact hnot)).atTop_add (tendsto_const_nhds (x := c)))

/-- **Boundary Blow-Up of $J_k$**: under $\hat{\theta} \in \Theta$, `InputExcitation u`, and
`OutputExcitation u y`, $J_k(f(z)) \to +\infty$ along any net in $\Theta$ converging to a point
$\theta_0 \notin \Theta$. -/
theorem tendsto_emJk_atTop_of_boundary {ι : Type*} {l : Filter ι} {nD : ℕ}
    {θhat θ₀ : ParamSpace nx nu ny} (hθhat : θhat ∈ FeasibleParams nx nu ny)
    {u : Fin nD → nu → ℝ} (hu : InputExcitation u) {y : Fin nD → ny → ℝ}
    (hy : OutputExcitation u y) {f : ι → ParamSpace nx nu ny} (hf : Tendsto f l (𝓝 θ₀))
    (hfeas : ∀ᶠ z in l, f z ∈ FeasibleParams nx nu ny) (hθ₀ : θ₀ ∉ FeasibleParams nx nu ny) :
    Tendsto (fun z ↦ emJk θhat u y (f z)) l atTop := by
  classical
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hnD2 : (0 : ℝ) < (nD : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hu.one_le_horizon)
  have hPF := (emFk_posDef hθhat u y 0).2.1; have hPH := (emHk_posDef hθhat hu y).1
  have hPG : (emGk θhat u y (emUpdateN θhat u y)).PosDef := (emGk_posDef hθhat hu hy).2.1
  have hpc : Continuous fun z : ParamSpace nx nu ny ↦ z.2.2.2.2.2.2 :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  have hcX0 : Continuous fun z : ParamSpace nx nu ny ↦ z.symCovX0 := continuous_fst.comp hpc
  have hcW : Continuous fun z : ParamSpace nx nu ny ↦ z.symCovW :=
    continuous_fst.comp (continuous_snd.comp hpc)
  have hcV : Continuous fun z : ParamSpace nx nu ny ↦ z.symCovV :=
    continuous_snd.comp (continuous_snd.comp hpc)
  let cF := spdOptConst nx (1 / 2) (1 / 2) (rtsCov θhat u 0)
  let cH := spdOptConst nx ((nD : ℝ) / 2) (1 / 2) (emHkLowerBound θhat u)
  let cG := spdOptConst ny ((nD : ℝ) / 2) (1 / 2) (emGk θhat u y (emUpdateN θhat u y))
  rw [mem_feasibleParams_iff] at hθ₀; push Not at hθ₀
  by_cases hX0 : θ₀.covX0.PosDef
  · by_cases hW : θ₀.covW.PosDef
    · exact tendsto_boundary_branch (c := cF + cH) hnD2 h12 hPG
        (hcV.continuousAt.tendsto.comp hf)
        (hfeas.mono fun _ ↦ symCovV_spd) (hθ₀ hX0 hW) <| hfeas.mono fun z hz ↦ by
          have h1 := spdLogDetTraceInv_ge_const h12 h12 hPF (symCovX0_spd hz)
          have h2 := spdLogDetTraceInv_ge_const hnD2 h12 hPH (symCovW_spd hz)
          dsimp only [Function.comp_apply, cF, cH] at h1 h2 ⊢
          linarith [emJk_ge_spd_lower_sum hθhat hz hu hy]
    · exact tendsto_boundary_branch (c := cF + cG) hnD2 h12 hPH
        (hcW.continuousAt.tendsto.comp hf)
        (hfeas.mono fun _ ↦ symCovW_spd) hW <| hfeas.mono fun z hz ↦ by
          have h1 := spdLogDetTraceInv_ge_const h12 h12 hPF (symCovX0_spd hz)
          have h2 := spdLogDetTraceInv_ge_const hnD2 h12 hPG (symCovV_spd hz)
          dsimp only [Function.comp_apply, cF, cG] at h1 h2 ⊢
          linarith [emJk_ge_spd_lower_sum hθhat hz hu hy]
  · exact tendsto_boundary_branch (c := cH + cG) h12 h12 hPF
      (hcX0.continuousAt.tendsto.comp hf)
      (hfeas.mono fun _ ↦ symCovX0_spd) hX0 <| hfeas.mono fun z hz ↦ by
        have h1 := spdLogDetTraceInv_ge_const hnD2 h12 hPH (symCovW_spd hz)
        have h2 := spdLogDetTraceInv_ge_const hnD2 h12 hPG (symCovV_spd hz)
        dsimp only [Function.comp_apply, cH, cG] at h1 h2 ⊢
        linarith [emJk_ge_spd_lower_sum hθhat hz hu hy]

private lemma isHermitian_sub_smul_one {α : Type*} [DecidableEq α] {A : Matrix α α ℝ}
    (hA : A.IsHermitian) (c : ℝ) : (A - c • (1 : Matrix α α ℝ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_one, hA.isSymm.eq]

private lemma min_eig_mul_sq_le_quad {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {A : Matrix α α ℝ} (hA : A.PosDef) (v : α → ℝ) :
    (Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues) * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (A *ᵥ v) := by
  let lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
  have hpsd : (A - lmin • (1 : Matrix α α ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_sub_smul_one hA.isHermitian lmin) fun x ↦ ?_
    let hU := hA.isHermitian.eigenvectorUnitary; let w := (star (hU : Matrix α α ℝ)) *ᵥ x
    have hUw : x ᵥ* (hU : Matrix α α ℝ) = w := by
      simp [w, Matrix.mulVec_transpose, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    have hquad : x ⬝ᵥ (A *ᵥ x) = ∑ i : α, hA.isHermitian.eigenvalues i * (w i) ^ 2 := by
      have hAx : A *ᵥ x = (hU : Matrix α α ℝ) *ᵥ
          (Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) *ᵥ w) := by
        conv_lhs => rw [hA.isHermitian.spectral_theorem]
        simp [hU, w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hAx, Matrix.dotProduct_mulVec, hUw]
      simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply, RCLike.ofReal_real_eq_id,
        id_eq, sq]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hnorm : x ⬝ᵥ x = ∑ i : α, (w i) ^ 2 := by
      calc x ⬝ᵥ x = x ⬝ᵥ (((hU : Matrix α α ℝ) * star (hU : Matrix α α ℝ)) *ᵥ x) := by
            rw [Matrix.mem_unitaryGroup_iff.mp hU.2, Matrix.one_mulVec]
        _ = (x ᵥ* (hU : Matrix α α ℝ)) ⬝ᵥ w := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = ∑ i : α, (w i) ^ 2 := by rw [hUw]; simp [dotProduct, sq]
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hquad, hnorm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun i _ ↦ by
      nlinarith [Finset.inf'_le hA.isHermitian.eigenvalues (Finset.mem_univ i), sq_nonneg (w i)]
  have hnn := hpsd.dotProduct_mulVec_nonneg v
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at hnn; linarith

private lemma trace_inv_mul_mat_quad_lower {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Nonempty α] [Nonempty β] {S : Matrix α α ℝ} {A : Matrix β β ℝ}
    (hS : S.PosDef) (hA : A.PosDef) (D : Matrix α β ℝ) :
    let lA := Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
    (lA / (Fintype.card α * max ‖S‖ 1)) * ‖D‖ ^ 2 ≤ (S⁻¹ * (D * A * Dᵀ)).trace := by
  intro lA
  have hlA_pos : 0 < lA := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hA.eigenvalues_pos i
  set c : ℝ := (Fintype.card α : ℝ) * max ‖S‖ 1
  have hc_pos : 0 < c :=
    mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have hS_ub (x : α → ℝ) : x ⬝ᵥ (S *ᵥ x) ≤ c * (x ⬝ᵥ x) := by
    have h1 : x ⬝ᵥ (S *ᵥ x) = ∑ i : α, ∑ j : α, S i j * (x i * x j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpt (i j : α) : S i j * (x i * x j) ≤ max ‖S‖ 1 * ((x i ^ 2 + x j ^ 2) / 2) := by
      have hS_ij : |S i j| ≤ max ‖S‖ 1 :=
        (by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_norm S (i := i) (j := j) :
          |S i j| ≤ ‖S‖).trans (le_max_left _ _)
      have hab : S i j * (x i * x j) ≤ |S i j| * |x i * x j| := by
        simpa [abs_mul] using le_abs_self (S i j * (x i * x j))
      have ham : |x i * x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      exact hab.trans
        (mul_le_mul hS_ij ham (abs_nonneg _) (le_trans zero_le_one (le_max_right _ _)))
    rw [h1]; calc ∑ i : α, ∑ j : α, S i j * (x i * x j)
        ≤ ∑ i : α, ∑ j : α, max ‖S‖ 1 * ((x i ^ 2 + x j ^ 2) / 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt i j
      _ = max ‖S‖ 1 * ∑ i : α, ((Fintype.card α : ℝ) * x i ^ 2 + ∑ j : α, x j ^ 2) / 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
      _ = c * (x ⬝ᵥ x) := by
          simp only [c, dotProduct, sq, add_div, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hSinv_lb : (S⁻¹ - c⁻¹ • (1 : Matrix α α ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_sub_smul_one hS.inv.isHermitian c⁻¹) fun y ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, sub_nonneg, inv_mul_le_iff₀ hc_pos]
    let x := S⁻¹ *ᵥ y
    have hSx : S *ᵥ x = y := by
      dsimp only [x]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit), Matrix.one_mulVec]
    have hsub : 0 ≤ (y - c • x) ⬝ᵥ (S *ᵥ (y - c • x)) := by
      simpa using hS.posSemidef.re_dotProduct_nonneg (y - c • x)
    have hsym : x ⬝ᵥ (S *ᵥ y) = y ⬝ᵥ y := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.isHermitian.isSymm.eq, hSx]
    have hexp : (y - c • x) ⬝ᵥ (S *ᵥ (y - c • x)) =
        y ⬝ᵥ (S *ᵥ y) - c * (y ⬝ᵥ (S *ᵥ x)) - (c * (x ⬝ᵥ (S *ᵥ y)) - c ^ 2 * (x ⬝ᵥ (S *ᵥ x))) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    rw [hexp, hsym, hSx, dotProduct_comm x y] at hsub; nlinarith [hS_ub y]
  have htr1 : c⁻¹ * (D * A * Dᵀ).trace ≤ (S⁻¹ * (D * A * Dᵀ)).trace := by
    have hnn := posSemidef_trace_mul_nonneg hSinv_lb (show (D * A * Dᵀ).PosSemidef by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hA.posSemidef.mul_mul_conjTranspose_same D)
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul] at hnn; linarith
  have htr2 : lA * ‖D‖ ^ 2 ≤ (D * A * Dᵀ).trace := by
    have htr_sum : (D * A * Dᵀ).trace = ∑ i : α, D i ⬝ᵥ (A *ᵥ D i) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [htr_sum]; refine le_trans (mul_le_mul_of_nonneg_left ?_ hlA_pos.le)
      (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ min_eig_mul_sq_le_quad hA (D i))
    let S2 : ℝ := ∑ i : α, D i ⬝ᵥ D i
    have hS2_nn : 0 ≤ S2 :=
      Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦ mul_self_nonneg (D r c)
    have hnorm_le : ‖D‖ ≤ Real.sqrt S2 := by
      rw [Matrix.norm_le_iff (Real.sqrt_nonneg _)]; intro i j
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
      have hj : D i j ^ 2 ≤ D i ⬝ᵥ D i := by
        simpa [dotProduct, sq] using Finset.single_le_sum (fun k _ ↦ mul_self_nonneg (D i k))
          (Finset.mem_univ j)
      exact hj.trans (Finset.single_le_sum
        (fun r _ ↦ Finset.sum_nonneg fun c _ ↦ mul_self_nonneg (D r c)) (Finset.mem_univ i))
    have hsq := mul_self_le_mul_self (norm_nonneg D) hnorm_le
    rwa [← sq, ← sq, Real.sq_sqrt hS2_nn] at hsq
  calc (lA / c) * ‖D‖ ^ 2 = c⁻¹ * (lA * ‖D‖ ^ 2) := by ring
    _ ≤ c⁻¹ * (D * A * Dᵀ).trace := mul_le_mul_of_nonneg_left htr2 (inv_pos.mpr hc_pos).le
    _ ≤ (S⁻¹ * (D * A * Dᵀ)).trace := htr1

private lemma quad_trace_coercive_radius {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {A : Matrix β β ℝ} (hA : A.PosDef) (X₀ : Matrix α β ℝ) {RS : ℝ} (hRS : 1 ≤ RS) (T : ℝ) :
    ∃ R ≥ (1 : ℝ), ∀ (S : Matrix α α ℝ) (X : Matrix α β ℝ),
      S.PosDef → ‖S‖ ≤ RS → R ≤ ‖X‖ →
      T ≤ (1 / 2) * (S⁻¹ * ((X - X₀) * A * (X - X₀)ᵀ)).trace := by
  classical
  by_cases hα : Nonempty α
  · by_cases hβ : Nonempty β
    · let lA := Finset.univ.inf' Finset.univ_nonempty hA.isHermitian.eigenvalues
      have hlA : 0 < lA := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hA.eigenvalues_pos i
      let κ : ℝ := (1 / 2) * (lA / (Fintype.card α * RS))
      have hκ : 0 < κ := mul_pos (by norm_num) (div_pos hlA (mul_pos
        (Nat.cast_pos.mpr Fintype.card_pos) (lt_of_lt_of_le zero_lt_one hRS)))
      refine ⟨max 1 (‖X₀‖ + Real.sqrt (max 0 (T / κ))), le_max_left _ _, fun S X hS hSle hXge ↦ ?_⟩
      have hD_norm : Real.sqrt (max 0 (T / κ)) ≤ ‖X - X₀‖ := by
        linarith [norm_sub_norm_le X X₀, le_max_right (1 : ℝ) (‖X₀‖ + Real.sqrt (max 0 (T / κ)))]
      have hD_sq : T / κ ≤ ‖X - X₀‖ ^ 2 := by
        have h1 := mul_self_le_mul_self (Real.sqrt_nonneg _) hD_norm
        rw [← sq, ← sq, Real.sq_sqrt (le_max_left _ _)] at h1; exact (le_max_right 0 _).trans h1
      have hκ_le : κ ≤ (1 / 2) * (lA / (Fintype.card α * max ‖S‖ 1)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hlA.le (mul_pos
          (Nat.cast_pos.mpr Fintype.card_pos) (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))
          (mul_le_mul_of_nonneg_left (max_le hSle hRS) (Nat.cast_nonneg _))) (by norm_num)
      calc T = κ * (T / κ) := by field_simp [hκ.ne']
        _ ≤ κ * ‖X - X₀‖ ^ 2 := mul_le_mul_of_nonneg_left hD_sq hκ.le
        _ ≤ ((1 / 2) * (lA / (Fintype.card α * max ‖S‖ 1))) * ‖X - X₀‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hκ_le (sq_nonneg _)
        _ ≤ (1 / 2) * (S⁻¹ * ((X - X₀) * A * (X - X₀)ᵀ)).trace := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (trace_inv_mul_mat_quad_lower hS hA (X - X₀)) (by norm_num)
    · refine ⟨1, le_rfl, fun _ X _ _ hXge ↦ ?_⟩; have : IsEmpty β := not_nonempty_iff.mp hβ
      linarith [le_antisymm
        ((Matrix.norm_le_iff le_rfl).mpr fun _ j ↦ isEmptyElim j) (norm_nonneg X)]
  · refine ⟨1, le_rfl, fun _ X _ _ hXge ↦ ?_⟩; have : IsEmpty α := not_nonempty_iff.mp hα
    linarith [le_antisymm
      ((Matrix.norm_le_iff le_rfl).mpr fun i ↦ isEmptyElim i) (norm_nonneg X)]

private lemma emJk_ge_quad_add_spd [DecidableEq nu] {nD : ℕ} {θhat θ : ParamSpace nx nu ny}
    (hθhat : θhat ∈ FeasibleParams nx nu ny) (hθ : θ ∈ FeasibleParams nx nu ny)
    {u : Fin nD → nu → ℝ} (hu : InputExcitation u) {y : Fin nD → ny → ℝ}
    (hy : OutputExcitation u y) :
    (Optimization.spdLogDetTraceInv (1 / 2) (1 / 2) (rtsCov θhat u 0) θ.symCovX0 +
      Optimization.spdLogDetTraceInv ((nD : ℝ) / 2) (1 / 2) (emHk θhat u y (emUpdateM θhat u y))
        θ.symCovW + Optimization.spdLogDetTraceInv ((nD : ℝ) / 2) (1 / 2)
        (emGk θhat u y (emUpdateN θhat u y)) θ.symCovV + (1 / 2) * (θ.covW⁻¹ *
        ((θ.matM - emUpdateM θhat u y) * posteriorPhi θhat u y *
          (θ.matM - emUpdateM θhat u y)ᵀ)).trace ≤ emJk θhat u y θ) ∧
    (Optimization.spdLogDetTraceInv (1 / 2) (1 / 2) (rtsCov θhat u 0) θ.symCovX0 +
      Optimization.spdLogDetTraceInv ((nD : ℝ) / 2) (1 / 2) (emHkLowerBound θhat u) θ.symCovW +
      Optimization.spdLogDetTraceInv ((nD : ℝ) / 2) (1 / 2) (emGk θhat u y (emUpdateN θhat u y))
        θ.symCovV + (1 / 2) * (θ.covV⁻¹ * ((θ.matN - emUpdateN θhat u y) *
          posteriorPsi θhat u y * (θ.matN - emUpdateN θhat u y)ᵀ)).trace ≤ emJk θhat u y θ) ∧
    (Optimization.spdLogDetTraceInv (1 / 2) (1 / 2) (rtsCov θhat u 0) θ.symCovX0 +
      Optimization.spdLogDetTraceInv ((nD : ℝ) / 2) (1 / 2) (emHkLowerBound θhat u) θ.symCovW +
      Optimization.spdLogDetTraceInv ((nD : ℝ) / 2) (1 / 2) (emGk θhat u y (emUpdateN θhat u y))
        θ.symCovV + (1 / 2) * (θ.covX0⁻¹ * Matrix.vecMulVec (rtsMean θhat u y 0 - θ.meanX0)
          (rtsMean θhat u y 0 - θ.meanX0)).trace ≤ emJk θhat u y θ) := by
  have hF := posSemidef_trace_mul_nonneg (FeasibleParams.covX0_posDef hθ).inv.posSemidef
    (emFk_posDef hθhat u y θ.meanX0).2.2
  have hH := posSemidef_trace_mul_nonneg (FeasibleParams.covW_posDef hθ).inv.posSemidef
    ((emHk_posDef hθhat hu y).2.2 θ.matM)
  have hG := posSemidef_trace_mul_nonneg (FeasibleParams.covV_posDef hθ).inv.posSemidef
    ((emGk_posDef hθhat hu hy).2.2 θ.matN)
  simp only [Matrix.mul_sub, Matrix.trace_sub, sub_nonneg, ← emUpdateN_def] at hF hH hG
  refine ⟨?_, ?_, ?_⟩ <;> [
    (rw [emJk_def, (emHk_eq_opt_add hθhat hu y θ.matM).2.1, Matrix.mul_add, Matrix.trace_add,
      ← emUpdateM_def]);
    (rw [emJk_def, (emGk_eq_opt_add hθhat hu y θ.matN).2.1, Matrix.mul_add, Matrix.trace_add,
      ← emUpdateN_def]);
    (rw [emJk_def, emFk_eq_rtsCov_add hθhat u y θ.meanX0, Matrix.mul_add, Matrix.trace_add])] <;>
  · simp only [Optimization.spdLogDetTraceInv_apply, ← ParamSpace.covX0_def,
      ← ParamSpace.covW_def, ← ParamSpace.covV_def]; linarith

/-- **Radial Unboundedness of $J_k$**: under $\hat{\theta} \in \Theta$, `InputExcitation u`, and
`OutputExcitation u y`, $J_k(f(z)) \to +\infty$ along any net in $\Theta$ with
$\|f(z)\| \to +\infty$. -/
theorem tendsto_emJk_atTop_of_norm_atTop {ι : Type*} {l : Filter ι} {nD : ℕ}
    {θhat : ParamSpace nx nu ny} (hθhat : θhat ∈ FeasibleParams nx nu ny)
    {u : Fin nD → nu → ℝ} (hu : InputExcitation u) {y : Fin nD → ny → ℝ}
    (hy : OutputExcitation u y) {f : ι → ParamSpace nx nu ny}
    (hnorm : Tendsto (fun z ↦ ‖f z‖) l atTop)
    (hfeas : ∀ᶠ z in l, f z ∈ FeasibleParams nx nu ny) :
    Tendsto (fun z ↦ emJk θhat u y (f z)) l atTop := by
  classical
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hnD2 : (0 : ℝ) < (nD : ℝ) / 2 := half_pos (Nat.cast_pos.mpr hu.one_le_horizon)
  have hPF := (emFk_posDef hθhat u y 0).2.1; have hPH := (emHk_posDef hθhat hu y).1
  have hPHopt := (emHk_posDef hθhat hu y).2.1 (emUpdateM θhat u y)
  have hPG : (emGk θhat u y (emUpdateN θhat u y)).PosDef := (emGk_posDef hθhat hu hy).2.1
  let cF := spdOptConst nx (1 / 2) (1 / 2) (rtsCov θhat u 0)
  let cH := spdOptConst nx ((nD : ℝ) / 2) (1 / 2) (emHkLowerBound θhat u)
  let cHopt := spdOptConst nx ((nD : ℝ) / 2) (1 / 2) (emHk θhat u y (emUpdateM θhat u y))
  let cG := spdOptConst ny ((nD : ℝ) / 2) (1 / 2) (emGk θhat u y (emUpdateN θhat u y))
  rw [tendsto_atTop]; intro B
  obtain ⟨RX0, hRX0_ge, hRX0⟩ := spdLogDetTraceInv_norm_radius h12 h12 hPF (B - cH - cG)
  obtain ⟨RW, _, hRW⟩ := spdLogDetTraceInv_norm_radius hnD2 h12 hPH (B - cF - cG)
  obtain ⟨RV, _, hRV⟩ := spdLogDetTraceInv_norm_radius hnD2 h12 hPG (B - cF - cH)
  let RS : ℝ := max (max RX0 RW) RV
  have hRS_ge : 1 ≤ RS := le_trans hRX0_ge (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨RM, _, hRM⟩ := quad_trace_coercive_radius (posDef_posteriorPhi hθhat hu y)
    (emUpdateM θhat u y) hRS_ge (B - cF - cHopt - cG)
  obtain ⟨RN, _, hRN⟩ := quad_trace_coercive_radius (posDef_posteriorPsi hθhat hu y)
    (emUpdateN θhat u y) hRS_ge (B - cF - cH - cG)
  obtain ⟨Rm, _, hRm⟩ := quad_trace_coercive_radius (Matrix.PosDef.one (n := Unit) (R := ℝ))
    (Matrix.of fun i (_ : Unit) ↦ rtsMean θhat u y 0 i) hRS_ge (B - cF - cH - cG)
  let Rall : ℝ := max (max (max RM RN) Rm) RS
  obtain ⟨K, _, hK⟩ := (paramPackedCLE nx nu ny).symm.toContinuousLinearMap.bound
  filter_upwards [hfeas, hnorm.eventually_ge_atTop (K * Rall + 1)] with z hz hznorm
  have he_gt : Rall < ‖paramPackedCLE nx nu ny (f z)‖ := by
    have hle := hK (paramPackedCLE nx nu ny (f z))
    change ‖(paramPackedCLE nx nu ny).symm (paramPackedCLE nx nu ny (f z))‖ ≤ _ at hle
    rw [(paramPackedCLE nx nu ny).symm_apply_apply] at hle; nlinarith
  have hcomp_gt : RM < ‖(f z).matM‖ ∨ RN < ‖(f z).matN‖ ∨ Rm < ‖(f z).meanX0‖ ∨
      RS < ‖(f z).symCovX0‖ ∨ RS < ‖(f z).symCovW‖ ∨ RS < ‖(f z).symCovV‖ := by
    by_contra hall; push Not at hall; obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hall
    have hR : ‖paramPackedCLE nx nu ny (f z)‖ ≤ Rall := by
      change ‖((f z).matM, (f z).matN, (f z).meanX0, (f z).symCovX0, (f z).symCovW,
        (f z).symCovV)‖ ≤ Rall
      simp only [Prod.norm_def, max_le_iff]
      exact ⟨h1.trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
        h2.trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
        h3.trans (le_trans (le_max_right _ _) (le_max_left _ _)),
        h4.trans (le_max_right _ _), h5.trans (le_max_right _ _), h6.trans (le_max_right _ _)⟩
    linarith
  have hFge := spdLogDetTraceInv_ge_const h12 h12 hPF (symCovX0_spd hz)
  have hHge := spdLogDetTraceInv_ge_const hnD2 h12 hPH (symCovW_spd hz)
  have hGge := spdLogDetTraceInv_ge_const hnD2 h12 hPG (symCovV_spd hz)
  have hlow := emJk_ge_spd_lower_sum hθhat hz hu hy
  dsimp only [cF, cH, cHopt, cG] at *
  by_cases hX0 : RX0 ≤ ‖(f z).symCovX0‖
  · linarith [hRX0 _ (symCovX0_spd hz) hX0]
  · by_cases hW : RW ≤ ‖(f z).symCovW‖
    · linarith [hRW _ (symCovW_spd hz) hW]
    · by_cases hV : RV ≤ ‖(f z).symCovV‖
      · linarith [hRV _ (symCovV_spd hz) hV]
      · have hX0le : ‖(f z).covX0‖ ≤ RS :=
          le_trans (not_le.mp hX0).le (le_trans (le_max_left _ _) (le_max_left _ _))
        have hWle : ‖(f z).covW‖ ≤ RS :=
          le_trans (not_le.mp hW).le (le_trans (le_max_right _ _) (le_max_left _ _))
        have hVle : ‖(f z).covV‖ ≤ RS := le_trans (not_le.mp hV).le (le_max_right _ _)
        obtain ⟨hbM, hbN, hbm⟩ := emJk_ge_quad_add_spd hθhat hz hu hy
        rcases hcomp_gt with hM | hN | hm | h4 | h5 | h6
        · have hHo := spdLogDetTraceInv_ge_const hnD2 h12 hPHopt (symCovW_spd hz)
          have hqM := hRM (f z).covW (f z).matM (FeasibleParams.covW_posDef hz) hWle hM.le
          dsimp only [spdOptConst] at hFge hHo hGge hqM; linarith
        · have hqN := hRN (f z).covV (f z).matN (FeasibleParams.covV_posDef hz) hVle hN.le
          dsimp only [spdOptConst] at hFge hHge hGge hqN; linarith
        · let Xm : Matrix nx Unit ℝ := Matrix.of fun i _ ↦ (f z).meanX0 i
          let Xm0 : Matrix nx Unit ℝ := Matrix.of fun i _ ↦ rtsMean θhat u y 0 i
          have hXm_norm : ‖Xm‖ = ‖(f z).meanX0‖ := le_antisymm
            ((Matrix.norm_le_iff (norm_nonneg _)).mpr fun i _ ↦ norm_le_pi_norm _ i)
            ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
              Matrix.norm_apply_le_norm Xm (i := i) (j := ()))
          have hqm := hRm (f z).covX0 Xm (FeasibleParams.covX0_posDef hz) hX0le (hXm_norm ▸ hm.le)
          rw [show (Xm - Xm0) * (1 : Matrix Unit Unit ℝ) * (Xm - Xm0)ᵀ =
              Matrix.vecMulVec (rtsMean θhat u y 0 - (f z).meanX0)
                (rtsMean θhat u y 0 - (f z).meanX0) by
            ext i j
            simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
              Xm, Xm0, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Fintype.sum_unique]
            ring] at hqm
          dsimp only [spdOptConst] at hFge hHge hGge hqm; linarith
        · exact absurd h4 (not_lt.mpr hX0le)
        · exact absurd h5 (not_lt.mpr hWle)
        · exact absurd h6 (not_lt.mpr hVle)

end MainEMTheorems

/-! ### 5. Section 4.2 Remark 2 Non-Convexity of $J$ & Joint `Fin 2` Witness -/

section Witnesses

/-- **Genuine Non-Convexity of `mlCost`**: exhibits explicit data on `Fin 1` where `mlCost u y`
is not convex on `FeasibleParams (Fin 1) (Fin 1) (Fin 1)`. -/
theorem not_convexOn_mlCost_witness :
    ∃ (u y : Fin 1 → Fin 1 → ℝ),
      ¬ ConvexOn ℝ (FeasibleParams (Fin 1) (Fin 1) (Fin 1)) (mlCost u y) := by
  let u : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0; let y : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
  refine ⟨u, y, fun hconv ↦ ?_⟩
  let S1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) :=
    ⟨1, isSelfAdjoint_of_transpose_eq Matrix.transpose_one⟩
  let γ : ℝ → ParamSpace (Fin 1) (Fin 1) (Fin 1) := fun s ↦
    ParamSpace.mk' 0 0 0 (fun _ ↦ 0) 0 0 S1 S1 ⟨s • 1, selfAdjoint_smul_one_fin s⟩
  have hγ_mem {s : ℝ} (hs : 0 < s) : γ s ∈ FeasibleParams (Fin 1) (Fin 1) (Fin 1) := by
    rw [mem_feasibleParams_iff]
    exact ⟨by simpa [γ, S1] using Matrix.PosDef.one, by simpa [γ, S1] using Matrix.PosDef.one,
      by simpa [γ] using Matrix.PosDef.one.smul hs⟩
  have hγ_aff {s t a b : ℝ} (hab : a + b = 1) : γ (a * s + b * t) = a • γ s + b • γ t := by
    have h1 : S1 = a • S1 + b • S1 := by ext i j; simp [S1, ← add_mul, hab]
    have hs : (⟨(a * s + b * t) • (1 : Matrix (Fin 1) (Fin 1) ℝ), selfAdjoint_smul_one_fin _⟩ :
        selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ)) =
        a • ⟨s • 1, selfAdjoint_smul_one_fin s⟩ + b • ⟨t • 1, selfAdjoint_smul_one_fin t⟩ := by
      ext i j; simp [add_mul, mul_assoc]
    exact ParamSpace.ext (by change 0 = a • 0 + b • 0; simp) (by change 0 = a • 0 + b • 0; simp)
      (by change 0 = a • 0 + b • 0; simp)
      (funext fun _ ↦ by ext _ _; change (0 : ℝ) = a • 0 + b • 0; simp)
      (by change 0 = a • 0 + b • 0; simp) (by change 0 = a • 0 + b • 0; simp) h1 h1 hs
  have hml {s : ℝ} (hs : 0 < s) : mlCost u y (γ s) = 1 * Real.log s + 1 / s := by
    have hXi0 : obsBlockDiag (γ s) u = 0 := by
      ext ⟨t, i⟩ ⟨r, j⟩; simp [obsBlockDiag_apply, ParamSpace.xiAt_def, obsMatrix_def, γ, u]
    have hD0 : feedthroughBlockDiag (γ s) 1 = 0 := by
      ext ⟨t, i⟩ ⟨r, j⟩; simp [feedthroughBlockDiag_def, γ]
    have hSx1 : trajCovX (γ s) 1 = 1 := by
      ext ⟨t, i⟩ ⟨r, j⟩
      rw [Subsingleton.elim t 0, Subsingleton.elim r 0, Subsingleton.elim i 0,
        Subsingleton.elim j 0, trajCovX_apply, stateCovBlock_def]; simp [γ, S1]
    have hSy : trajCovY (γ s) 1 = s • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
      ext ⟨t, i⟩ ⟨r, j⟩
      rw [Subsingleton.elim t 0, Subsingleton.elim r 0, Subsingleton.elim i 0,
        Subsingleton.elim j 0]; simp [trajCovY_def, γ]
    have hPrec1 : postPrecisionX (γ s) u = 1 := by
      rw [postPrecisionX_def, hXi0, hSx1,
        Matrix.inv_eq_right_inv (Matrix.one_mul (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ))]
      simp
    have hMargInv : (marginalCovY (γ s) u)⁻¹ =
        s⁻¹ • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℝ) := by
      rw [marginalCovY_def, hXi0, hSy]; simp only [Matrix.zero_mul, zero_add]
      exact Matrix.inv_eq_right_inv (by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
          Matrix.one_mul])
    rw [mlCost_def]; dsimp only; rw [hD0, hXi0, hPrec1, hSx1, hSy, hMargInv]
    simp only [Matrix.zero_mulVec, zero_sub, add_zero, Matrix.det_one, Real.log_one, zero_add,
      Matrix.det_smul, Fintype.card_prod, Fintype.card_fin, mul_one, pow_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, neg_dotProduct, dotProduct_smul, dotProduct_neg, neg_neg, smul_eq_mul,
      one_mul, div_eq_inv_mul]
    rw [show stackVec y ⬝ᵥ stackVec y = 1 by
      simp [dotProduct, Fintype.sum_prod_type, stackVec_apply, y], mul_one]
  refine Optimization.not_convexOn_log_add_div_Ioi zero_lt_one zero_lt_one
    ⟨convex_Ioi (0 : ℝ), fun x hx y' hy' a b ha hb hab ↦ ?_⟩
  have hpt : 0 < a * x + b * y' := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy'.le)
  have hineq := hconv.2 (hγ_mem hx) (hγ_mem hy') ha hb hab
  simp only [smul_eq_mul] at hineq ⊢
  rwa [← hγ_aff hab, hml hpt, hml hx, hml hy'] at hineq

/-- **Joint Intended-Domain `Fin 2` Witness**: concrete non-degenerate 2D state system
(`nx = Fin 2, nu = Fin 1, ny = Fin 1, nD = 3`) simultaneously satisfying `θ₀ ∈ FeasibleParams`,
`InputExcitation u`, `OutputExcitation u y`, `emNextParams ∈ FeasibleParams`, invexity of `emJk`,
and all-iterate EM feasibility and `mlCost` descent. -/
theorem joint_intended_domain_fin2_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -7 / 25], ![1 / 4, 9 / 20]]
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1 / 2]]
    let C0 : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 0]]
    let C : Fin 1 → Matrix (Fin 1) (Fin 2) ℝ := fun _ ↦ Matrix.of ![![0, 1]]
    let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1 / 3]]
    let S2 : selfAdjoint (Matrix (Fin 2) (Fin 2) ℝ) :=
      ⟨1, isSelfAdjoint_of_transpose_eq Matrix.transpose_one⟩
    let S1 : selfAdjoint (Matrix (Fin 1) (Fin 1) ℝ) :=
      ⟨1, isSelfAdjoint_of_transpose_eq Matrix.transpose_one⟩
    let θ₀ : ParamSpace (Fin 2) (Fin 1) (Fin 1) := ParamSpace.mk' A B C0 C D 0 S2 S2 S1
    let u : Fin 3 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 0]
    let y : Fin 3 → Fin 1 → ℝ := ![fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0]
    θ₀ ∈ FeasibleParams (Fin 2) (Fin 1) (Fin 1) ∧ InputExcitation u ∧ OutputExcitation u y ∧
      θ₀.matC 0 ≠ 0 ∧ ¬ θ₀.matA.IsSymm ∧ θ₀.matD ≠ 0 ∧
      emNextParams θ₀ u y ∈ FeasibleParams (Fin 2) (Fin 1) (Fin 1) ∧
      Optimization.IsInvexOn (FeasibleParams (Fin 2) (Fin 1) (Fin 1)) (emJk θ₀ u y) ∧
      ∀ k : ℕ, emSequence θ₀ u y k ∈ FeasibleParams (Fin 2) (Fin 1) (Fin 1) ∧
        mlCost u y (emSequence θ₀ u y (k + 1)) ≤ mlCost u y (emSequence θ₀ u y k) := by
  intro A B C0 C D S2 S1 θ₀ u y
  have hθ₀ : θ₀ ∈ FeasibleParams (Fin 2) (Fin 1) (Fin 1) := by
    rw [mem_feasibleParams_iff]
    exact ⟨by simpa [θ₀, S2] using Matrix.PosDef.one, by simpa [θ₀, S2] using Matrix.PosDef.one,
      by simpa [θ₀, S1] using Matrix.PosDef.one⟩
  have hu : InputExcitation u := by
    rw [inputExcitation_iff_transpose_mulVec_eq_zero]; intro z hz
    have h0 := congrFun hz 0; have h1 := congrFun hz 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, inputAugMatrix_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, Fin.default_eq_zero, PUnit.default_eq_unit,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, u, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, one_mul, add_zero] at h0 h1
    ext (a | i); · cases a; exact h0
    · rw [Subsingleton.elim i 0]; change z (Sum.inr 0) = 0; linarith
  have hy : OutputExcitation u y := by
    rw [outputExcitation_iff_transpose_mulVec_eq_zero]; intro z hz
    have h0 := congrFun hz 0; have h1 := congrFun hz 1
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ioDataMatrix_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, Fin.default_eq_zero, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, u, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, one_mul, add_zero, zero_add] at h0 h1
    ext (i | j); · rw [Subsingleton.elim i 0]; exact h1
    · rw [Subsingleton.elim j 0]; exact h0
  have hCne : θ₀.matC 0 ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun h0 0) 1; norm_num [θ₀, C] at h
  have hAnotsym : ¬ θ₀.matA.IsSymm := fun hs ↦ by
    have h := congrFun (congrFun hs.eq 0) 1; norm_num [θ₀, A] at h
  have hDne : θ₀.matD ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun h0 0) 0; norm_num [θ₀, D] at h
  exact ⟨hθ₀, hu, hy, hCne, hAnotsym, hDne, emNextParams_mem_feasibleParams hθ₀ hu hy,
    isInvexOn_emJk hθ₀ hu hy, fun k ↦ ⟨emSequence_mem_feasibleParams hθ₀ hu hy k,
      mlCost_emSequence_antitone hθ₀ hu hy k⟩⟩

end Witnesses

end Papers.arxiv_2502_15667
