/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Inoue, Òscar Jordà, Guido M.
   Kuersteiner, "Uniform Validity of the Subset Anderson-Rubin Test under Heteroskedasticity and
   Nonlinearity", arXiv:2507.01167 (v1), https://arxiv.org/abs/2507.01167. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01167.Defs
public import Papers.arxiv_2507_01167.MatrixPerturbation
public import Papers.arxiv_2507_01167.StochasticOrder
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Instances.Matrix

/-!
# Regularized Perturbation Asymptotics and Quadratic Decomposition (`lem:gamma-conv`, `lem:LemA1`)

Formalizes the TSVD-regularized nuisance perturbation asymptotics of Lemma 1 (`lem:gamma-conv`,
Appendix B.1) and the subset Anderson–Rubin quadratic-form upper bound and projection
approximations of Lemma 2 (`lem:LemA1`, Appendix B.2) for `arXiv:2507.01167v1` under standard Lean
axioms, building on `StochasticOrder` and `MatrixPerturbation`.

## Main declarations

* `omega_posDef_of_holdsOmegaConv`, `quadForm_posDef_cfc_proj`: positive definiteness of the
  limiting long-run covariance and quadratic-form reduction for symmetric idempotent projectors.
* `orthJacMatrix_sub_barA_O_p`, `orthJacMatrix_sub_barA_o_p`, `perturbedGamma_sub_O_p`,
  `perturbedGamma_not_mem_Θ_tendsto_zero`, `pseudo_cue_foc_perturbedGamma_o_p`,
  `orthJacMatrix_transpose_mul_colSpaceProj_sub_tsvd_o_p`,
  `colSpaceProj_sub_tsvd_o_p_of_full_rank`: Lemma 1 (`lem:gamma-conv`, L859–881, L1413–1572).
* `subsetARStat_le_decomp`, `hacLongRunVar_eval_sub_o_p`, `orthProjected_eval_eq_hat_o_p`,
  `orthProjected_tilde_eq_hat_o_p`, `remainder_o_p_of_full_rank`: Lemma 2 (`lem:LemA1`,
  L1575–1690), proving `(iii)` unconditionally for all `0 ≤ r ≤ d_γ` and arbitrary `O_p(n^{-1/2})`
  nuisance estimators `γEst` via `orthAnnihilator Ahat * Ahat = 0`, and `(ii)` under
  `Function.Injective gGammaLim.mulVec`.

-/

public section

noncomputable section

open ContinuousLinearMap Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

/-! ### 1. Lemma 1 (`lem:gamma-conv`) and Lemma 2 (`lem:LemA1`) -/

section LemmaOneAndTwo

variable {Ω : Type*} [MeasurableSpace Ω] {d d_β d_γ : ℕ} {P : ℕ → Measure Ω}
  {Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ))} {k : ℝ → ℝ} {a : ℕ → ℝ}
  {g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
  {gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ}
  {β₀ : ℕ → Fin d_β → ℝ} {γ₀ : ℕ → Fin d_γ → ℝ} {subseq : ℕ → ℕ}
  {βLim : Fin d_β → ℝ} {γLim : Fin d_γ → ℝ}
  {ΩLim : (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d) ℝ}
  {gGammaLim : Matrix (Fin d) (Fin d_γ) ℝ} {ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ}

private lemma continuousAt_matrix_inv_posDef {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) : ContinuousAt Inv.inv M := by
  apply continuousAt_matrix_inv M; rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hM.det_pos.ne'

private lemma hasFDerivAt_pi_of_partial {f : (Fin d_γ → ℝ) → ℝ} {γ v : Fin d_γ → ℝ}
    (hdiff : DifferentiableAt ℝ f γ)
    (hpart : ∀ j : Fin d_γ, fderiv ℝ f γ (Pi.single j 1) = v j) :
    HasFDerivAt f
      (∑ j : Fin d_γ, v j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j) γ := by
  have hfd : fderiv ℝ f γ =
      ∑ j : Fin d_γ, v j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) j := by
    ext h; conv_lhs => rw [show h = ∑ j : Fin d_γ, h j • Pi.single j (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, hpart]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact hfd ▸ hdiff.hasFDerivAt

private lemma isLittleOInProb_one_of_tendsto_const {E : Type*} [NormedAddCommGroup E]
    (P : ℕ → Measure Ω) {f : ℕ → E} {c : E} (hf : Tendsto f atTop (𝓝 c)) :
    IsLittleOInProb P (fun m _ ↦ f m - c) 1 := by
  rw [isLittleOInProb_one_iff]; intro ε hε
  refine tendsto_const_nhds.congr'
    (((tendsto_order.mp (tendsto_iff_norm_sub_tendsto_zero.mp hf)).2 ε hε).mono fun m hm ↦ ?_)
  dsimp only; rw [show {ω : Ω | ε ≤ ‖f m - c‖} = ∅ from by ext _; simp [not_le.mpr hm],
    measureReal_empty]

private lemma isBigOInProb_matrix_mul_one {l m n : ℕ} [∀ k, IsFiniteMeasure (P k)]
    {A : ℕ → Ω → Matrix (Fin l) (Fin m) ℝ} {B : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ}
    (hA : IsBigOInProb P A 1) (hB : IsBigOInProb P B 1) :
    IsBigOInProb P (fun k ω ↦ A k ω * B k ω) 1 :=
  (isBigOInProb_of_norm_le_mul_bigO_bigO hA hB
    (Eventually.of_forall fun _ _ ↦ l2_opNorm_mul _ _)).congr_rate (funext fun _ ↦ one_mul 1)

private lemma isLittleOInProb_matrix_mul_lim {ι₁ ι₂ ι₃ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [DecidableEq ι₂] [DecidableEq ι₃]
    [∀ k, IsFiniteMeasure (P k)]
    {A : ℕ → Ω → Matrix ι₁ ι₂ ℝ} {B : ℕ → Ω → Matrix ι₂ ι₃ ℝ}
    {A₀ : Matrix ι₁ ι₂ ℝ} {B₀ : Matrix ι₂ ι₃ ℝ}
    (hA : IsLittleOInProb P (fun k ω ↦ A k ω - A₀) 1)
    (hB : IsLittleOInProb P (fun k ω ↦ B k ω - B₀) 1) :
    IsLittleOInProb P (fun k ω ↦ A k ω * B k ω - A₀ * B₀) 1 := by
  have h1 := (isLittleOInProb_of_norm_le_mul_littleO_bigO hA (isBigOInProb_one_of_tendsto hB)
    (Eventually.of_forall fun _ _ ↦ l2_opNorm_mul _ _)).congr_rate (funext fun _ ↦ one_mul 1)
  have h2 := (isLittleOInProb_of_norm_le_mul_littleO_bigO hB
    (isBigOInProb_one_of_eventually_le P (norm_nonneg A₀) (Eventually.of_forall fun _ _ ↦ le_rfl))
    (Eventually.of_forall fun _ _ ↦ (l2_opNorm_mul _ _).trans_eq (mul_comm _ _))).congr_rate
    (funext fun _ ↦ one_mul 1)
  exact (h1.add h2).congr_fun fun k ω ↦ by rw [Matrix.sub_mul, Matrix.mul_sub]; abel

private lemma IsLittleOInProb.transpose {m n : ℕ}
    {A : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {A₀ : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsLittleOInProb P (fun k ω ↦ A k ω - A₀) 1) :
    IsLittleOInProb P (fun k ω ↦ (A k ω)ᵀ - A₀ᵀ) 1 := fun ε hε ↦ by
  have heq : ∀ k ω, ‖(A k ω)ᵀ - A₀ᵀ‖ = ‖A k ω - A₀‖ := fun k ω ↦ by
    rw [← Matrix.transpose_sub, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.l2_opNorm_conjTranspose]
  simpa only [heq] using hA ε hε

private lemma gram_isHermitian {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    (J : Matrix ι₁ ι₂ ℝ) {M : Matrix ι₁ ι₁ ℝ} (hM : M.IsHermitian) :
    (Jᵀ * M⁻¹ * J).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose]
  have htr : M⁻¹ᵀ = M⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, (matrix_inv_isHermitian hM).eq]
  rw [htr, Matrix.mul_assoc]

/-- Under `HoldsOmegaConv` at `(βLim, γLim) ∈ Θ`, the limiting covariance matrix `ΩLim βLim γLim`
is positive definite. -/
theorem omega_posDef_of_holdsOmegaConv [NeZero d] (hmem : (βLim, γLim) ∈ Θ)
    (hΩ : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim) : (ΩLim βLim γLim).PosDef := by
  obtain ⟨K_Ω, hK, _, hpos, _, _, _⟩ := hΩ
  exact (hpos _ hmem).1.posDef_iff_minEigenvalue_pos.mpr (lt_of_lt_of_le hK (hpos _ hmem).2)

private lemma jac_sub_lim_o_p [∀ n, IsFiniteMeasure (P n)]
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim) :
    IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω - gGammaLim) 1 := by
  simpa only [sub_add_sub_cancel] using ((isLittleOInProb_one_iff _ _).mpr hJ.2.1).add
    (isLittleOInProb_one_of_tendsto_const (fun m ↦ P (subseq m)) hJ.1)

private lemma lambdaHatTwo_bigO_one [∀ n, IsFiniteMeasure (P n)]
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim)
    (hL : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim) :
    IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ lambdaHatTwo k a g gJac β₀ (subseq m) (γ₀ (subseq m)) ω) 1 := by
  have hZ : IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ lambdaHatZ k a g β₀ γ₀ (subseq m) ω - 0) 1 := by
    simpa only [sub_zero] using (isLittleOInProb_one_iff _ _).mpr hL.1
  have hZPi := (isLittleOInProb_matrix_mul_lim hZ
    (isLittleOInProb_one_of_tendsto_const (fun m ↦ P (subseq m)) hJ.1)).congr_fun
    fun _ _ ↦ by rw [Matrix.zero_mul, sub_zero]
  exact isBigOInProb_one_of_tendsto ((hZPi.add ((isLittleOInProb_one_iff _ _).mpr hL.2.1)).congr_fun
    fun m ω ↦ by rw [lambdaHatTwo_eq_lambdaHatZ_mul_piGamma_add_lambdaHatV P, add_sub_assoc])

private lemma inv_cfc_sqrt_hac_sub_o_p [NeZero d] [∀ n, IsFiniteMeasure (P n)]
    (hk_even : ∀ x : ℝ, k x = k (-x)) (hmem : (βLim, γLim) ∈ Θ)
    (hΩ : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim) :
    IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω))⁻¹ -
        (CFC.sqrt (ΩLim βLim γLim))⁻¹) 1 :=
  inv_cfc_sqrt_sub_o_p_of_isHermitian (omega_posDef_of_holdsOmegaConv hmem hΩ)
    (fun _ ω ↦ hacLongRunVar_isHermitian_of_even hk_even a g _ _ _ ω)
    ((isLittleOInProb_one_iff _ _).mpr hΩ.choose_spec.2.2.2.2.1)

/-- Approximation `Â_{n_k} - Ω̂_{n_k,0}^{-1/2} ĝ_{n_k,γ} = O_p(n_k^{-1/2})` (`eq:A_approx`,
L1515): the HAC-derivative correction term in `orthJacMatrix` is `O_p(n_k^{-1/2})`. -/
theorem orthJacMatrix_sub_barA_O_p [NeZero d] [∀ n, IsFiniteMeasure (P n)]
    (hk_even : ∀ x : ℝ, k x = k (-x)) (hmem : (βLim, γLim) ∈ Θ)
    (hΩ : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim)
    (hL : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hg0 : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω -
        (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω))⁻¹ *
          empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hΩinv_O := isBigOInProb_one_of_tendsto (((isLittleOInProb_one_iff _ _).mpr
    hΩ.choose_spec.2.2.2.2.1).continuousAt_comp
    (continuousAt_matrix_inv_posDef (omega_posDef_of_holdsOmegaConv hmem hΩ)))
  have hΩhalf_O := isBigOInProb_one_of_tendsto (inv_cfc_sqrt_hac_sub_o_p hk_even hmem hΩ)
  have hkron_O := (isBigOInProb_of_norm_le_const_mul
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d)))
    (isBigOInProb_mulVec_one hΩinv_O hg0) (lambdaHatTwo_bigO_one hJ hL)
    fun _ _ ↦ norm_kronRowContract_le _ _).congr_rate (funext fun _ ↦ mul_one _)
  refine (isBigOInProb_of_norm_le_const_mul zero_lt_one hΩhalf_O hkron_O fun m ω ↦ ?_).congr_rate
    (funext fun _ ↦ one_mul _)
  rw [show orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω -
      (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω))⁻¹ *
        empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω =
      -((CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω))⁻¹ *
        kronRowContract ((hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)⁻¹
          *ᵥ empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)
          (lambdaHatTwo k a g gJac β₀ (subseq m) (γ₀ (subseq m)) ω)) by
    rw [orthJacMatrix_def, Matrix.mul_sub]; abel, norm_neg, one_mul]
  exact Matrix.l2_opNorm_mul _ _

/-- Convergence in probability `Â_{n_k} →_p Ω_0^{-1/2} g_γ` (`eq:A_bar`, `eq:A_approx`,
L1473–1515). -/
theorem orthJacMatrix_sub_barA_o_p [NeZero d] [∀ n, IsFiniteMeasure (P n)]
    (hk_even : ∀ x : ℝ, k x = k (-x)) (hsub : StrictMono subseq) (hmem : (βLim, γLim) ∈ Θ)
    (hΩ : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim)
    (hL : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hg0 : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω -
        (CFC.sqrt (ΩLim βLim γLim))⁻¹ * gGammaLim) 1 := by
  have hbarAn_o := isLittleOInProb_matrix_mul_lim (P := fun m ↦ P (subseq m))
    (inv_cfc_sqrt_hac_sub_o_p hk_even hmem hΩ) (jac_sub_lim_o_p hJ)
  have hdiff_o := isLittleOInProb_one_of_bigO_rpow_neg_half hsub
    (orthJacMatrix_sub_barA_O_p hk_even hmem hΩ hJ hL hg0)
  simpa only [sub_add_sub_cancel] using hdiff_o.add hbarAn_o

/-- Lemma 1(i) (`lem:gamma-conv`(i), L864–867, L1447–1461): for any positive TSVD threshold `ε > 0`,
the regularized perturbation satisfies `γ̃_{n_k,0} - γ_{n_k,0} = O_p(n_k^{-1/2})`. -/
theorem perturbedGamma_sub_O_p [NeZero d] [∀ n, IsFiniteMeasure (P n)]
    (hk_even : ∀ x : ℝ, k x = k (-x)) {ε : ℝ} (hε : 0 < ε) (hsub : StrictMono subseq)
    (hmem : (βLim, γLim) ∈ Θ)
    (hΩ : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim)
    (hL : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hg0 : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω - γ₀ (subseq m))
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hΩhalf_O := isBigOInProb_one_of_tendsto (inv_cfc_sqrt_hac_sub_o_p hk_even hmem hΩ)
  have hAT_O := isBigOInProb_one_of_tendsto
    (orthJacMatrix_sub_barA_o_p hk_even hsub hmem hΩ hJ hL hg0).transpose
  have hΓpinv_O : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ (tsvdGram ((empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω)ᵀ *
        (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)⁻¹ *
        empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω) ε).hermitianPseudoInverse) 1 :=
    isBigOInProb_one_of_eventually_le _ (inv_nonneg.mpr hε.le)
      (Eventually.of_forall fun m ω ↦ l2_opNorm_tsvdGram_pinv_le
        (gram_isHermitian _ (hacLongRunVar_isHermitian_of_even hk_even a g _ _ _ ω)) hε)
  have hM_O := isBigOInProb_matrix_mul_one (isBigOInProb_matrix_mul_one hΓpinv_O hAT_O) hΩhalf_O
  exact (isBigOInProb_mulVec_one hM_O hg0).neg.congr_fun fun m ω ↦ by
    rw [perturbedGamma_def, sub_sub_cancel_left, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Interior-membership corollary of Lemma 1(i): when `(βLim, γLim) ∈ interior Θ` and
`(β₀ (subseq m), γ₀ (subseq m)) → (βLim, γLim)`, the probability that `(β₀ (subseq m),
perturbedGamma ... (subseq m) ω) ∉ Θ` tends to `0`. -/
theorem perturbedGamma_not_mem_Θ_tendsto_zero [NeZero d] [∀ n, IsFiniteMeasure (P n)]
    (hk_even : ∀ x : ℝ, k x = k (-x)) {ε : ℝ} (hε : 0 < ε) (hsub : StrictMono subseq)
    (htend : Tendsto (fun m ↦ (β₀ (subseq m), γ₀ (subseq m))) atTop (𝓝 (βLim, γLim)))
    (hint : (βLim, γLim) ∈ interior Θ)
    (hΩ : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim)
    (hL : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hg0 : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    Tendsto (fun m ↦ (P (subseq m)).real
      {ω | (β₀ (subseq m), perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ∉ Θ})
      atTop (𝓝 0) := by
  have hγ_o := isLittleOInProb_one_of_bigO_rpow_neg_half hsub
    (perturbedGamma_sub_O_p hk_even hε hsub (interior_subset hint) hΩ hJ hL hg0)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((isLittleOInProb_one_iff _ _).mp hγ_o (r / 2) (half_pos hr_pos))
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    ((Metric.tendsto_nhds.mp htend (r / 2) (half_pos hr_pos)).mono fun m hmlim ↦
      measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  simp only [Set.mem_ofPred_eq] at hω ⊢; by_contra! hlt
  have hd1 : dist (β₀ (subseq m), perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω)
      (β₀ (subseq m), γ₀ (subseq m)) < r / 2 := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]; exact hlt
  exact hω (hr_ball ((dist_triangle _ _ _).trans_lt (by linarith)))

omit [MeasurableSpace Ω] in
private lemma coord_mvt_empiricalMoment (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (n : ℕ) (γ₀ γ₁ : Fin d_γ → ℝ) (ω : Ω)
    (hdiff : ∀ t ∈ Finset.Icc 1 n, ∀ γ : Fin d_γ → ℝ,
      DifferentiableAt ℝ (fun γ' ↦ g n t (β₀ n) γ' ω) γ)
    (hjac : ∀ t ∈ Finset.Icc 1 n, ∀ γ : Fin d_γ → ℝ, ∀ i : Fin d, ∀ j : Fin d_γ,
      fderiv ℝ (fun γ' ↦ g n t (β₀ n) γ' ω i) γ (Pi.single j 1) = gJac n t (β₀ n) γ ω i j)
    (i : Fin d) :
    ∃ τ ∈ Set.Icc (0 : ℝ) 1,
      empiricalMoment g n (β₀ n) γ₁ ω i - empiricalMoment g n (β₀ n) γ₀ ω i =
        (empiricalMomentJac gJac β₀ n (γ₀ + τ • (γ₁ - γ₀)) ω *ᵥ (γ₁ - γ₀)) i := by
  let φ : ℝ → ℝ := fun s ↦ empiricalMoment g n (β₀ n) (γ₀ + s • (γ₁ - γ₀)) ω i
  let φ' : ℝ → ℝ := fun s ↦
    (empiricalMomentJac gJac β₀ n (γ₀ + s • (γ₁ - γ₀)) ω *ᵥ (γ₁ - γ₀)) i
  have hderiv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
    have hline : HasDerivAt (fun u : ℝ ↦ γ₀ + u • (γ₁ - γ₀)) (γ₁ - γ₀) s :=
      ((hasDerivAt_const s γ₀).add ((hasDerivAt_id s).smul_const (γ₁ - γ₀))).congr_deriv
        (by simp)
    have hf : HasFDerivAt (fun γ' ↦ empiricalMoment g n (β₀ n) γ' ω i)
        ((n : ℝ)⁻¹ • ∑ t ∈ Finset.Icc 1 n, ∑ j : Fin d_γ,
          gJac n t (β₀ n) (γ₀ + s • (γ₁ - γ₀)) ω i j •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d_γ ↦ ℝ) j)
        (γ₀ + s • (γ₁ - γ₀)) :=
      ((HasFDerivAt.sum fun t ht ↦ hasFDerivAt_pi_of_partial
        ((differentiableAt_pi.mp (hdiff t ht _)) i) (hjac t ht _ i)).const_smul
        (n : ℝ)⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
          simp [empiricalMoment_apply, Finset.sum_apply])
    refine (hf.comp_hasDerivAt s hline).congr_deriv ?_
    simp only [φ', smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, empiricalMomentJac_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨τ, hτ_oo, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt) (fun s _ ↦ hderiv s)
  refine ⟨τ, Set.Ioo_subset_Icc_self hτ_oo, ?_⟩
  have hφ0 : φ 0 = empiricalMoment g n (β₀ n) γ₀ ω i := by simp [φ]
  have hφ1 : φ 1 = empiricalMoment g n (β₀ n) γ₁ ω i := by simp [φ]
  rw [hφ0, hφ1, sub_zero, div_one] at hslope; exact hslope.symm

private lemma empiricalMoment_mvt_o_p [∀ n, IsFiniteMeasure (P n)]
    {γTilde : ℕ → Ω → Fin d_γ → ℝ}
    (hH0 : HoldsNullMomentCond P Θ g gJac β₀ γ₀ subseq βLim γLim)
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim)
    (hγO : IsBigOInProb (fun m ↦ P (subseq m)) (fun m ω ↦ γTilde (subseq m) ω - γ₀ (subseq m))
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ empiricalMoment g (subseq m) (β₀ (subseq m)) (γTilde (subseq m) ω) ω -
        empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω -
        empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω *ᵥ
          (γTilde (subseq m) ω - γ₀ (subseq m)))
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨_, hC2, hjac, _, _, hsub, _, _⟩ := hH0
  have hdiff : ∀ n t ω γ, DifferentiableAt ℝ (fun γ' ↦ g n t (β₀ n) γ' ω) γ := fun n t ω γ ↦
    ((hC2 n t ω (β₀ n)).differentiable (by norm_num)).differentiableAt
  let τ : Fin d → ℕ → Ω → ℝ := fun i n ω ↦
    (coord_mvt_empiricalMoment g gJac β₀ n (γ₀ n) (γTilde n ω) ω
      (fun t _ γ ↦ hdiff n t ω γ) (fun t _ γ i' j' ↦ hjac n t ω (β₀ n) γ i' j') i).choose
  have hτ_spec : ∀ i n ω, τ i n ω ∈ Set.Icc (0 : ℝ) 1 ∧
      empiricalMoment g n (β₀ n) (γTilde n ω) ω i - empiricalMoment g n (β₀ n) (γ₀ n) ω i =
        (empiricalMomentJac gJac β₀ n (γ₀ n + τ i n ω • (γTilde n ω - γ₀ n)) ω *ᵥ
          (γTilde n ω - γ₀ n)) i := fun i n ω ↦
    (coord_mvt_empiricalMoment g gJac β₀ n (γ₀ n) (γTilde n ω) ω
      (fun t _ γ ↦ hdiff n t ω γ) (fun t _ γ i' j' ↦ hjac n t ω (β₀ n) γ i' j') i).choose_spec
  let γCheck : Fin d → ℕ → Ω → Fin d_γ → ℝ := fun i n ω ↦ γ₀ n + τ i n ω • (γTilde n ω - γ₀ n)
  have hdiff_jac_i : ∀ i : Fin d, IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ empiricalMomentJac gJac β₀ (subseq m) (γCheck i (subseq m) ω) ω -
        empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω) 1 := fun i ↦ by
    have hcheck_O : ∀ η : ℝ, 0 < η → ∃ M : ℝ, 0 < M ∧ ∀ᶠ m in atTop,
        (P (subseq m)).real {ω | M ≤ ((subseq m : ℝ) ^ (1 / 2 : ℝ)) *
          ‖γCheck i (subseq m) ω - γ₀ (subseq m)‖} ≤ η := fun η hη ↦ by
      obtain ⟨M, hM, hev⟩ := hγO η hη
      refine ⟨M, hM, (hev.and (Filter.eventually_ge_atTop 1)).mono fun m ⟨hm, hm1⟩ ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (subseq m : ℝ) := by exact_mod_cast (hm1.trans (hsub.id_le m))
      refine (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _)).trans hm
      simp only [Set.mem_ofPred_eq] at hω ⊢; have hτ01 := (hτ_spec i (subseq m) ω).1
      have hnorm_le : ‖γCheck i (subseq m) ω - γ₀ (subseq m)‖ ≤
          ‖γTilde (subseq m) ω - γ₀ (subseq m)‖ := by
        dsimp only [γCheck]
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hτ01.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hτ01.2
      have hmul_inv : (subseq m : ℝ) ^ (-(1 / 2 : ℝ)) * (subseq m : ℝ) ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have hpos_rpow : 0 < (subseq m : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
      rw [abs_of_pos hpos_rpow]
      calc M * (subseq m : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ ((subseq m : ℝ) ^ (1 / 2 : ℝ) * ‖γCheck i (subseq m) ω - γ₀ (subseq m)‖) *
              (subseq m : ℝ) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right hω hpos_rpow.le
        _ = ((subseq m : ℝ) ^ (-(1 / 2 : ℝ)) * (subseq m : ℝ) ^ (1 / 2 : ℝ)) *
              ‖γCheck i (subseq m) ω - γ₀ (subseq m)‖ := by ring
        _ ≤ ‖γTilde (subseq m) ω - γ₀ (subseq m)‖ := by rw [hmul_inv, one_mul]; exact hnorm_le
    simpa only [sub_sub_sub_cancel_right] using ((isLittleOInProb_one_iff _ _).mpr
      (hJ.2.2 (γCheck i) hcheck_O)).sub ((isLittleOInProb_one_iff _ _).mpr hJ.2.1)
  have hcoord_o : ∀ i : Fin d, IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ (empiricalMoment g (subseq m) (β₀ (subseq m)) (γTilde (subseq m) ω) ω -
        empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω -
        empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω *ᵥ
          (γTilde (subseq m) ω - γ₀ (subseq m))) i)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ))) := fun i ↦ by
    refine (isLittleOInProb_mulVec_left (hdiff_jac_i i) hγO).of_norm_le_prob zero_lt_one
      ⟨fun _ ↦ Set.univ, by simp, Eventually.of_forall fun m ω _ ↦ ?_⟩
    rw [one_mul]; have hc : (empiricalMoment g (subseq m) (β₀ (subseq m)) (γTilde (subseq m) ω) ω -
          empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω -
          empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω *ᵥ
            (γTilde (subseq m) ω - γ₀ (subseq m))) i =
        ((empiricalMomentJac gJac β₀ (subseq m) (γCheck i (subseq m) ω) ω -
          empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω) *ᵥ
            (γTilde (subseq m) ω - γ₀ (subseq m))) i := by
      simp only [Pi.sub_apply, Matrix.sub_mulVec]; rw [(hτ_spec i (subseq m) ω).2]
    rw [hc]; exact norm_le_pi_norm _ i
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    ((Filter.eventually_ge_atTop 1).mono fun m hm1 ↦ (measureReal_mono (fun ω hω ↦ ?_)
      (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le (s := Finset.univ)
      (f := fun i : Fin d ↦ {ω | ε * |(subseq m : ℝ) ^ (-(1 / 2 : ℝ))| ≤
        ‖(empiricalMoment g (subseq m) (β₀ (subseq m)) (γTilde (subseq m) ω) ω -
          empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω -
          empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω *ᵥ
            (γTilde (subseq m) ω - γ₀ (subseq m))) i‖})))
    (by simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun i _ ↦ hcoord_o i ε hε)
  have hn_pos : (0 : ℝ) < (subseq m : ℝ) := by exact_mod_cast (hm1.trans (hsub.id_le m))
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢; by_contra! hall
  exact absurd ((pi_norm_lt_iff (by positivity)).mpr fun i ↦ hall i (Finset.mem_univ i))
    (not_lt.mpr hω)

private lemma tsvdGram_pinv_sub_lim_o_p [NeZero d] [∀ n, IsFiniteMeasure (P n)]
    (hk_even : ∀ x : ℝ, k x = k (-x)) {ε : ℝ} (hε : 0 < ε) (hmem : (βLim, γLim) ∈ Θ)
    (hspec : spectrum ℝ (gGammaLimᵀ * (ΩLim βLim γLim)⁻¹ * gGammaLim) ⊆ {0} ∪ Set.Ici (2 * ε))
    (hΩ : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim) :
    IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ (tsvdGram ((empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω)ᵀ *
          (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)⁻¹ *
          empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω) ε).hermitianPseudoInverse -
        (gGammaLimᵀ * (ΩLim βLim γLim)⁻¹ * gGammaLim).hermitianPseudoInverse) 1 := by
  have hΩ_pd := omega_posDef_of_holdsOmegaConv hmem hΩ
  have hΩinv_o := ((isLittleOInProb_one_iff _ _).mpr hΩ.choose_spec.2.2.2.2.1).continuousAt_comp
    (continuousAt_matrix_inv_posDef hΩ_pd)
  have hJ_o := jac_sub_lim_o_p hJ
  have hΓ_o := isLittleOInProb_matrix_mul_lim
    (isLittleOInProb_matrix_mul_lim (P := fun m ↦ P (subseq m)) hJ_o.transpose hΩinv_o) hJ_o
  refine hΓ_o.of_norm_le_prob (show 0 < 6 / (2 * ε) ^ 2 by positivity)
    ⟨fun m ↦ {ω | ‖(empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω)ᵀ *
        (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)⁻¹ *
        empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω -
      gGammaLimᵀ * (ΩLim βLim γLim)⁻¹ * gGammaLim‖ < ε}, ?_, Eventually.of_forall fun m ω hω ↦ ?_⟩
  · simpa only [Set.compl_ofPred, not_lt] using (isLittleOInProb_one_iff _ _).mp hΓ_o ε hε
  · rw [norm_sub_rev]
    simpa only [norm_sub_rev] using tsvdGram_pinv_sub_norm_le_six_div
      (gram_isHermitian _ hΩ_pd.isHermitian)
      (gram_isHermitian _ (hacLongRunVar_isHermitian_of_even hk_even a g _ _ _ ω))
      hε le_rfl hspec (by rw [norm_sub_rev]; exact hω)

private lemma barA_gram_eq {Ω₀ : Matrix (Fin d) (Fin d) ℝ} (hΩ₀ : Ω₀.PosDef)
    (gGammaLim : Matrix (Fin d) (Fin d_γ) ℝ) :
    ((CFC.sqrt Ω₀)⁻¹ * gGammaLim)ᵀ * ((CFC.sqrt Ω₀)⁻¹ * gGammaLim) =
      gGammaLimᵀ * Ω₀⁻¹ * gGammaLim := by
  rw [Matrix.transpose_mul, inv_cfc_sqrt_transpose_real hΩ₀, Matrix.mul_assoc,
    ← Matrix.mul_assoc (CFC.sqrt Ω₀)⁻¹ (CFC.sqrt Ω₀)⁻¹, inv_cfc_sqrt_mul_self_real hΩ₀,
    ← Matrix.mul_assoc]

private lemma orthJacMatrix_tsvd_proj_error_o_p [NeZero d] [∀ n, IsFiniteMeasure (P n)]
    (hk_even : ∀ x : ℝ, k x = k (-x)) {ε : ℝ} (hε : 0 < ε) (hsub : StrictMono subseq)
    (hmem : (βLim, γLim) ∈ Θ)
    (hspec : spectrum ℝ (gGammaLimᵀ * (ΩLim βLim γLim)⁻¹ * gGammaLim) ⊆ {0} ∪ Set.Ici (2 * ε))
    (hΩ : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim)
    (hL : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hg0 : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ (orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω)ᵀ -
        (orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω)ᵀ *
          orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω *
          (tsvdGram ((empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω)ᵀ *
            (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)⁻¹ *
            empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω) ε).hermitianPseudoInverse *
          (orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω)ᵀ) 1 := by
  let barA := (CFC.sqrt (ΩLim βLim γLim))⁻¹ * gGammaLim
  let Γ := gGammaLimᵀ * (ΩLim βLim γLim)⁻¹ * gGammaLim
  have hA_o := orthJacMatrix_sub_barA_o_p hk_even hsub hmem hΩ hJ hL hg0
  have hprod_o := isLittleOInProb_matrix_mul_lim (P := fun m ↦ P (subseq m))
    (isLittleOInProb_matrix_mul_lim (P := fun m ↦ P (subseq m))
      (isLittleOInProb_matrix_mul_lim (P := fun m ↦ P (subseq m)) hA_o.transpose hA_o)
      (tsvdGram_pinv_sub_lim_o_p hk_even hε hmem hspec hΩ hJ)) hA_o.transpose
  have hsub0 : barAᵀ - barAᵀ * barA * Γ.hermitianPseudoInverse * barAᵀ = 0 := by
    have hG : barAᵀ * barA = Γ := barA_gram_eq (omega_posDef_of_holdsOmegaConv hmem hΩ) gGammaLim
    have hproj : barAᵀ * barA * Γ.hermitianPseudoInverse * barAᵀ = barAᵀ * colSpaceProj barA := by
      rw [colSpaceProj_def]; simp only [Matrix.mul_assoc]; rw [← hG]
    rw [hproj, transpose_mul_colSpaceProj, sub_self]
  refine (hA_o.transpose.sub hprod_o).congr_fun fun m ω ↦ ?_
  dsimp only [barA, Γ] at hsub0; rw [sub_sub_sub_comm, hsub0, sub_zero]

/-- Lemma 1(ii) (`lem:gamma-conv`(ii), L870–874, L1463–1552): when the TSVD threshold `ε > 0`
separates the nonzero spectrum of `Γ = g_γ' Ω_0^{-1} g_γ` (`spectrum ℝ Γ ⊆ {0} ∪ [2 ε, ∞)`,
which holds for all `ε > 0` when `r = 0` and for `0 < ε ≤ Δ_r / 2` when `r ≥ 1`), the pseudo-CUE
first-order condition evaluated at `γ̃_{n_k,0}` satisfies
`Â_{n_k}' Ω̂_{n_k,0}^{-1/2} ĝ_{n_k}(γ̃_{n_k,0}) = o_p(n_k^{-1/2})`. -/
theorem pseudo_cue_foc_perturbedGamma_o_p [NeZero d] [∀ n, IsFiniteMeasure (P n)]
    (hk_even : ∀ x : ℝ, k x = k (-x)) {ε : ℝ} (hε : 0 < ε)
    (hspec : spectrum ℝ (gGammaLimᵀ * (ΩLim βLim γLim)⁻¹ * gGammaLim) ⊆ {0} ∪ Set.Ici (2 * ε))
    (hH0 : HoldsNullMomentCond P Θ g gJac β₀ γ₀ subseq βLim γLim)
    (hΩ : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim)
    (hL : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hg0 : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ (orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω)ᵀ *ᵥ
        ((CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω))⁻¹ *ᵥ
          empiricalMoment g (subseq m) (β₀ (subseq m))
            (perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ω))
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hsub := hH0.2.2.2.2.2.1; have hmem := interior_subset hH0.2.2.2.2.2.2.2
  have hΩhalf_O := isBigOInProb_one_of_tendsto (inv_cfc_sqrt_hac_sub_o_p hk_even hmem hΩ)
  have hAT_O := isBigOInProb_one_of_tendsto
    (orthJacMatrix_sub_barA_o_p hk_even hsub hmem hΩ hJ hL hg0).transpose
  have hγO := perturbedGamma_sub_O_p hk_even hε hsub hmem hΩ hJ hL hg0
  have hAdiff_o := (isLittleOInProb_one_of_bigO_rpow_neg_half hsub
    (orthJacMatrix_sub_barA_O_p hk_even hmem hΩ hJ hL hg0).neg).congr_fun
    fun _ _ ↦ neg_sub _ _
  have hrem1_o := isLittleOInProb_mulVec_right hAT_O
    (isLittleOInProb_mulVec_right hΩhalf_O (empiricalMoment_mvt_o_p hH0 hJ hγO))
  have hM2_o := (isLittleOInProb_of_norm_le_mul_littleO_bigO hAdiff_o hAT_O
    (Eventually.of_forall fun _ _ ↦ (l2_opNorm_mul _ _).trans_eq (mul_comm _ _))).congr_rate
    (funext fun _ ↦ one_mul 1)
  have hmain_o := isLittleOInProb_mulVec_left
    (orthJacMatrix_tsvd_proj_error_o_p hk_even hε hsub hmem hspec hΩ hJ hL hg0)
    (isBigOInProb_mulVec_one hΩhalf_O hg0)
  refine ((hmain_o.add (isLittleOInProb_mulVec_left hM2_o hγO)).add hrem1_o).congr_fun fun m ω ↦ ?_
  let A := orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω
  let omH := (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω))⁻¹
  let J := empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω
  let g0 := empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω
  let gT := empiricalMoment g (subseq m) (β₀ (subseq m))
    (perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ω
  let dγ := perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω - γ₀ (subseq m)
  let Pplus := (tsvdGram (Jᵀ * (hacLongRunVar k a g (subseq m) (β₀ (subseq m))
    (γ₀ (subseq m)) ω)⁻¹ * J) ε).hermitianPseudoInverse
  have hγeq : dγ = -(Pplus *ᵥ (Aᵀ *ᵥ (omH *ᵥ g0))) := by
    dsimp only [dγ, Pplus, J, A, omH, g0]; rw [perturbedGamma_def, sub_sub_cancel_left]
  have ht1 : (Aᵀ - Aᵀ * A * Pplus * Aᵀ) *ᵥ (omH *ᵥ g0) = Aᵀ *ᵥ (omH *ᵥ g0) + Aᵀ *ᵥ (A *ᵥ dγ) := by
    rw [Matrix.sub_mulVec, hγeq, Matrix.mulVec_neg, Matrix.mulVec_neg, ← sub_eq_add_neg]
    congr 1; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have ht2 : (Aᵀ * (omH * J - A)) *ᵥ dγ = Aᵀ *ᵥ (omH *ᵥ (J *ᵥ dγ)) - Aᵀ *ᵥ (A *ᵥ dγ) := by
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
  have ht3 : Aᵀ *ᵥ (omH *ᵥ (gT - g0 - J *ᵥ dγ)) =
      Aᵀ *ᵥ (omH *ᵥ gT) - Aᵀ *ᵥ (omH *ᵥ g0) - Aᵀ *ᵥ (omH *ᵥ (J *ᵥ dγ)) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_sub]
  change ((Aᵀ - Aᵀ * A * Pplus * Aᵀ) *ᵥ (omH *ᵥ g0) + (Aᵀ * (omH * J - A)) *ᵥ dγ) +
      Aᵀ *ᵥ (omH *ᵥ (gT - g0 - J *ᵥ dγ)) = Aᵀ *ᵥ (omH *ᵥ gT)
  rw [ht1, ht2, ht3]; abel

/-- Unconditional pre-multiplied projector identity (`eq:Lem-gc-5`, L1557): for every limit rank
`0 ≤ r ≤ d_γ` with spectral separation `spectrum ℝ Γ ⊆ {0} ∪ [2 ε, ∞)`,
`Â_{n_k}' (P_{Â_{n_k}} - Â_{n_k} Γ̊_{n_k}^+ Â_{n_k}') →_p 0`. -/
theorem orthJacMatrix_transpose_mul_colSpaceProj_sub_tsvd_o_p [NeZero d]
    [∀ n, IsFiniteMeasure (P n)] (hk_even : ∀ x : ℝ, k x = k (-x)) {ε : ℝ} (hε : 0 < ε)
    (hsub : StrictMono subseq) (hmem : (βLim, γLim) ∈ Θ)
    (hspec : spectrum ℝ (gGammaLimᵀ * (ΩLim βLim γLim)⁻¹ * gGammaLim) ⊆ {0} ∪ Set.Ici (2 * ε))
    (hΩ : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim)
    (hL : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hg0 : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ (orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω)ᵀ *
        (colSpaceProj (orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω) -
          orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω *
            (tsvdGram ((empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω)ᵀ *
              (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)⁻¹ *
              empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω) ε).hermitianPseudoInverse *
            (orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω)ᵀ)) 1 :=
  (orthJacMatrix_tsvd_proj_error_o_p hk_even hε hsub hmem hspec hΩ hJ hL hg0).congr_fun fun _ _ ↦ by
    rw [Matrix.mul_sub, transpose_mul_colSpaceProj, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- Lemma 1(iii) repaired under strong nuisance identification (`lem:gamma-conv`(iii), L876–880;
repaired with `Function.Injective gGammaLim.mulVec` since `Refutations.lean` exhibits failure at
`r = 0`): `P_{Â_{n_k}} - Â_{n_k} Γ̊_{n_k}^+ Â_{n_k}' →_p 0`. -/
theorem colSpaceProj_sub_tsvd_o_p_of_full_rank [NeZero d] [∀ n, IsFiniteMeasure (P n)]
    (hk_even : ∀ x : ℝ, k x = k (-x)) {ε : ℝ} (hε : 0 < ε) (hsub : StrictMono subseq)
    (hmem : (βLim, γLim) ∈ Θ)
    (hspec : spectrum ℝ (gGammaLimᵀ * (ΩLim βLim γLim)⁻¹ * gGammaLim) ⊆ {0} ∪ Set.Ici (2 * ε))
    (hfull : Function.Injective gGammaLim.mulVec)
    (hΩ : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim)
    (hL : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hg0 : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ colSpaceProj (orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω) -
        orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω *
          (tsvdGram ((empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω)ᵀ *
            (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)⁻¹ *
            empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω) ε).hermitianPseudoInverse *
          (orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω)ᵀ) 1 := by
  have hΩ_pd := omega_posDef_of_holdsOmegaConv hmem hΩ
  let barA := (CFC.sqrt (ΩLim βLim γLim))⁻¹ * gGammaLim
  have hbarA_inj : Function.Injective barA.mulVec := fun x y hxy ↦ by
    have hmul := congrArg (CFC.sqrt (ΩLim βLim γLim)).mulVec hxy
    have hid : CFC.sqrt (ΩLim βLim γLim) * barA = gGammaLim := by
      dsimp only [barA]
      rw [← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (posDef_cfc_sqrt hΩ_pd).det_pos.ne'),
        Matrix.one_mul]
    simp only [Matrix.mulVec_mulVec, hid] at hmul
    exact hfull hmul
  have hA_o := orthJacMatrix_sub_barA_o_p hk_even hsub hmem hΩ hJ hL hg0
  have hP_o := hA_o.continuousAt_comp (continuousAt_colSpaceProj_of_rank_eq hbarA_inj)
  have htsvd_o := isLittleOInProb_matrix_mul_lim (P := fun m ↦ P (subseq m))
    (isLittleOInProb_matrix_mul_lim (P := fun m ↦ P (subseq m)) hA_o
      (tsvdGram_pinv_sub_lim_o_p hk_even hε hmem hspec hΩ hJ)) hA_o.transpose
  have hlim : colSpaceProj barA -
      barA * (gGammaLimᵀ * (ΩLim βLim γLim)⁻¹ * gGammaLim).hermitianPseudoInverse * barAᵀ = 0 := by
    rw [colSpaceProj_def, barA_gram_eq hΩ_pd gGammaLim, sub_self]
  refine (hP_o.sub htsvd_o).congr_fun fun m ω ↦ ?_
  dsimp only [barA] at hlim; rw [sub_sub_sub_comm, hlim, sub_zero]

/-- Lemma 2(i) (`lem:LemA1`(i), `eq:up-bound`, L1590, L1608–1619): for any perturbation `γTilde`
with `(β₀ n, γTilde) ∈ Θ`, whenever `cueCriterion` is nonnegative on the `β₀ n`-slice and
`Ω̃ = hacLongRunVar k a g n (β₀ n) γTilde ω` is positive definite,
`subsetARStat Θ k a g n (β₀ n) ω` is bounded above by the sum of the `orthAnnihilator Ahat` and
`colSpaceProj Ahat` quadratic forms. -/
theorem subsetARStat_le_decomp {Ω₀ : Type*} {n : ℕ}
    {Θ₀ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ))} {k : ℝ → ℝ} {a : ℕ → ℝ}
    {g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω₀ → Fin d → ℝ}
    {β₀ : ℕ → Fin d_β → ℝ} {γTilde : Fin d_γ → ℝ} {ω : Ω₀}
    (Ahat : Matrix (Fin d) (Fin d_γ) ℝ) (hmem : (β₀ n, γTilde) ∈ Θ₀)
    (hnonneg : ∀ γ' : Fin d_γ → ℝ, (β₀ n, γ') ∈ Θ₀ → 0 ≤ cueCriterion k a g n (β₀ n) γ' ω)
    (hΩtilde_pd : (hacLongRunVar k a g n (β₀ n) γTilde ω).PosDef) :
    let gTilde := empiricalMoment g n (β₀ n) γTilde ω
    let omTildeHalfInv := (CFC.sqrt (hacLongRunVar k a g n (β₀ n) γTilde ω))⁻¹
    subsetARStat Θ₀ k a g n (β₀ n) ω ≤
      (n : ℝ) * (gTilde ⬝ᵥ (omTildeHalfInv *ᵥ (orthAnnihilator Ahat *ᵥ
        (omTildeHalfInv *ᵥ gTilde)))) +
      (n : ℝ) * (gTilde ⬝ᵥ (omTildeHalfInv *ᵥ (colSpaceProj Ahat *ᵥ
        (omTildeHalfInv *ᵥ gTilde)))) := by
  dsimp only; refine (subsetARStat_le_cueCriterion hmem hnonneg).trans_eq ?_
  rw [cueCriterion_def, ← mul_add, ← dotProduct_add, ← Matrix.mulVec_add, ← Matrix.add_mulVec,
    add_comm (orthAnnihilator Ahat), colSpaceProj_add_orthAnnihilator, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, inv_cfc_sqrt_mul_self_real hΩtilde_pd]

private lemma quadForm_sub_o_p [NeZero d] [∀ n, IsFiniteMeasure (P n)] (hsub : StrictMono subseq)
    {u v : ℕ → Ω → Fin d → ℝ}
    (hu_O : IsBigOInProb (fun m ↦ P (subseq m)) u (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ))))
    (hdiff_o : IsLittleOInProb (fun m ↦ P (subseq m)) (fun m ω ↦ u m ω - v m ω)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ (subseq m : ℝ) * (u m ω ⬝ᵥ u m ω - v m ω ⬝ᵥ v m ω)) 1 := by
  have hv_O : IsBigOInProb (fun m ↦ P (subseq m)) v
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ))) :=
    (hu_O.add hdiff_o.neg.isBigOInProb).congr_fun fun _ _ ↦ by abel
  have hprod := isLittleOInProb_of_norm_le_const_mul
    (Z := fun m ω ↦ u m ω ⬝ᵥ u m ω - v m ω ⬝ᵥ v m ω)
    (Nat.cast_pos.mpr (NeZero.pos d)) hdiff_o (hu_O.add hv_O) fun m ω ↦ by
    have hdiff_eq : u m ω ⬝ᵥ u m ω - v m ω ⬝ᵥ v m ω = (u m ω - v m ω) ⬝ᵥ (u m ω + v m ω) := by
      simp only [dotProduct, Pi.sub_apply, Pi.add_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiff_eq, Real.norm_eq_abs]
    calc |∑ i : Fin d, (u m ω - v m ω) i * (u m ω + v m ω) i|
        ≤ ∑ i : Fin d, |(u m ω - v m ω) i * (u m ω + v m ω) i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, ‖u m ω - v m ω‖ * ‖u m ω + v m ω‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u m ω - v m ω) i)
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u m ω + v m ω) i)
            (abs_nonneg _) (norm_nonneg _)
      _ = (d : ℝ) * ‖u m ω - v m ω‖ * ‖u m ω + v m ω‖ := by simp [mul_assoc]
  rw [isLittleOInProb_one_iff]; intro ε hε
  refine (hprod ε hε).congr' ((Filter.eventually_ge_atTop 1).mono fun m hm1 ↦ ?_)
  have hn_pos : (0 : ℝ) < (subseq m : ℝ) := by exact_mod_cast (hm1.trans (hsub.id_le m))
  dsimp only; congr 1; ext ω
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_mul, abs_of_pos hn_pos,
    abs_of_pos (Real.rpow_pos_of_pos hn_pos _)]
  have hsq : (subseq m : ℝ) ^ (-(1 / 2 : ℝ)) * (subseq m : ℝ) ^ (-(1 / 2 : ℝ)) =
      (subseq m : ℝ)⁻¹ := by rw [← Real.rpow_add hn_pos]; norm_num; exact Real.rpow_neg_one _
  rw [hsq, ← div_eq_mul_inv, div_le_iff₀ hn_pos, mul_comm]

/-- Along a converging subsequence satisfying `HoldsNullMomentCond` and `HoldsOmegaConv`,
`hacLongRunVar` evaluated at any `γEst` with `γEst_{n_k} - γ_{n_k,0} = O_p(n_k^{-1/2})`
converges in probability to `ΩLim βLim γLim`. -/
theorem hacLongRunVar_eval_sub_o_p [NeZero d] [∀ n, IsFiniteMeasure (P n)]
    (hH0 : HoldsNullMomentCond P Θ g gJac β₀ γ₀ subseq βLim γLim)
    (hΩ : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    {γEst : ℕ → Ω → Fin d_γ → ℝ}
    (hγO : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ γEst (subseq m) ω - γ₀ (subseq m))
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γEst (subseq m) ω) ω -
        ΩLim βLim γLim) 1 := by
  have hsub := hH0.2.2.2.2.2.1
  have hγdiff_o := isLittleOInProb_one_of_bigO_rpow_neg_half hsub hγO
  have hpair_o : IsLittleOInProb (fun m ↦ P (subseq m)) (fun m ω ↦
      (β₀ (subseq m), γEst (subseq m) ω) - (βLim, γLim)) 1 := by
    have hβ :=
      tendsto_iff_norm_sub_tendsto_zero.mp (continuousAt_fst.tendsto.comp hH0.2.2.2.2.2.2.1)
    have hγ := (isLittleOInProb_one_iff _ _).mp (hγdiff_o.add (isLittleOInProb_one_of_tendsto_const
      (fun m ↦ P (subseq m)) (continuousAt_snd.tendsto.comp hH0.2.2.2.2.2.2.1)))
    rw [isLittleOInProb_one_iff]; intro δ hδ
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (((tendsto_order.mp hβ).2 δ hδ).mono fun m hm ↦ measureReal_mono (fun ω hω ↦ ?_)
        (measure_ne_top _ _)) (hγ δ hδ)
    simp only [Set.mem_ofPred_eq, Prod.norm_def, Prod.fst_sub, Prod.snd_sub] at hω ⊢
    rcases le_max_iff.mp hω with h1 | h2
    · exact absurd (lt_of_lt_of_le hm h1) (lt_irrefl _)
    · simpa only [Function.comp_apply, sub_add_sub_cancel] using h2
  exact (isLittleOInProb_one_iff _ _).mpr
    (hΩ.choose_spec.2.2.2.2.2 (fun n _ ↦ β₀ n) γEst ((isLittleOInProb_one_iff _ _).mp hpair_o))

private lemma eval_moment_linear_approx_o_p [NeZero d] [∀ n, IsFiniteMeasure (P n)]
    (hk_even : ∀ x : ℝ, k x = k (-x))
    (hH0 : HoldsNullMomentCond P Θ g gJac β₀ γ₀ subseq βLim γLim)
    (hΩ : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim)
    (hL : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hg0 : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ))))
    {γEst : ℕ → Ω → Fin d_γ → ℝ}
    (hγO : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ γEst (subseq m) ω - γ₀ (subseq m))
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦
        (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γEst (subseq m) ω) ω))⁻¹ *ᵥ
          empiricalMoment g (subseq m) (β₀ (subseq m)) (γEst (subseq m) ω) ω -
        ((CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω))⁻¹ *ᵥ
          empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω +
        orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω *ᵥ
          (γEst (subseq m) ω - γ₀ (subseq m))))
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hsub := hH0.2.2.2.2.2.1; have hmem := interior_subset hH0.2.2.2.2.2.2.2
  have hΩhalf_o := inv_cfc_sqrt_hac_sub_o_p hk_even hmem hΩ
  have hΩhalf_O := isBigOInProb_one_of_tendsto hΩhalf_o
  have hmvt_o := empiricalMoment_mvt_o_p hH0 hJ hγO
  have hΩdiff_o : IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m))
          (γEst (subseq m) ω) ω))⁻¹ -
        (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω))⁻¹) 1 := by
    simpa only [sub_sub_sub_cancel_right] using (inv_cfc_sqrt_sub_o_p_of_isHermitian
      (omega_posDef_of_holdsOmegaConv hmem hΩ)
      (fun _ ω ↦ hacLongRunVar_isHermitian_of_even hk_even a g _ _ _ ω)
      (hacLongRunVar_eval_sub_o_p hH0 hΩ hγO)).sub hΩhalf_o
  have hgtilde_O : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ empiricalMoment g (subseq m) (β₀ (subseq m)) (γEst (subseq m) ω) ω)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ))) :=
    ((hg0.add (isBigOInProb_mulVec_one (isBigOInProb_one_of_tendsto (jac_sub_lim_o_p hJ))
      hγO)).add hmvt_o.isBigOInProb).congr_fun fun _ _ ↦ by abel
  have hAdiff_o := (isLittleOInProb_one_of_bigO_rpow_neg_half hsub
    (orthJacMatrix_sub_barA_O_p hk_even hmem hΩ hJ hL hg0).neg).congr_fun
    fun _ _ ↦ neg_sub _ _
  refine (((isLittleOInProb_mulVec_left hΩdiff_o hgtilde_O).add
    (isLittleOInProb_mulVec_right hΩhalf_O hmvt_o)).add
    (isLittleOInProb_mulVec_left hAdiff_o hγO)).congr_fun fun _ _ ↦ ?_
  simp only [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]; abel

private lemma l2_opNorm_hermitian_proj_le_one {P Q : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.IsHermitian) (hPQ : P * Q = 0) (hsum : P + Q = 1) : ‖P‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM (𝕜 := ℝ)]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul, Matrix.toEuclideanCLM_apply]
  have hu : P.toEuclideanLin u + Q.toEuclideanLin u = u := by
    rw [← LinearMap.add_apply, ← map_add, hsum, Matrix.toLpLin_one, LinearMap.id_apply]
  have horth : ⟪P.toEuclideanLin u, Q.toEuclideanLin u⟫_ℝ = 0 := by
    have hadj := ContinuousLinearMap.adjoint_inner_right
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P) u (Q.toEuclideanLin u)
    rw [Matrix.adjoint_toEuclideanCLM, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hP.eq, hPQ, map_zero,
      LinearMap.zero_apply, inner_zero_right] at hadj
    exact hadj.symm
  have hpyth := norm_add_sq_real (P.toEuclideanLin u) (Q.toEuclideanLin u)
  rw [hu, horth, mul_zero, add_zero] at hpyth
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [sq_nonneg ‖Q.toEuclideanLin u‖])

/-- For any positive-definite `Ω₀` and symmetric idempotent `Pmat`, the whitened quadratic form
`v' Ω₀^{-1/2} Pmat Ω₀^{-1/2} v` equals `‖Pmat Ω₀^{-1/2} v‖_2^2`. -/
theorem quadForm_posDef_cfc_proj {Ω₀ : Matrix (Fin d) (Fin d) ℝ}
    {Pmat : Matrix (Fin d) (Fin d) ℝ} (hΩ₀ : Ω₀.PosDef) (hP : Pmat.IsHermitian)
    (hidem : Pmat * Pmat = Pmat) (v : Fin d → ℝ) :
    v ⬝ᵥ ((CFC.sqrt Ω₀)⁻¹ *ᵥ (Pmat *ᵥ ((CFC.sqrt Ω₀)⁻¹ *ᵥ v))) =
      (Pmat *ᵥ ((CFC.sqrt Ω₀)⁻¹ *ᵥ v)) ⬝ᵥ (Pmat *ᵥ ((CFC.sqrt Ω₀)⁻¹ *ᵥ v)) := by
  have htr : Pmatᵀ = Pmat := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hP.eq]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, inv_cfc_sqrt_transpose_real hΩ₀]
  conv_lhs => rw [← hidem, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, htr]

/-- Generalization of Lemma 2(iii) (`lem:LemA1`(iii), `eq:Lemma2_Res2`): for **every**
identification rank `0 ≤ r ≤ d_γ` and any nuisance estimator `γEst` satisfying
`γEst_{n_k} - γ_{n_k,0} = O_p(n_k^{-1/2})`,
`n_k ĝ(γEst)' Ω̂(γEst)^{-1/2} M_{Â} Ω̂(γEst)^{-1/2} ĝ(γEst) -
  n_k ĝ' Ω̂^{-1/2} M_{Â} Ω̂^{-1/2} ĝ = o_p(1)`. -/
theorem orthProjected_eval_eq_hat_o_p [NeZero d] [∀ n, IsFiniteMeasure (P n)]
    (hk_even : ∀ x : ℝ, k x = k (-x)) {γEst : ℕ → Ω → Fin d_γ → ℝ}
    (hH0 : HoldsNullMomentCond P Θ g gJac β₀ γ₀ subseq βLim γLim)
    (hΩ : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim)
    (hL : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hg0 : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ))))
    (hγO : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ γEst (subseq m) ω - γ₀ (subseq m))
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦
        let Ahat := orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω
        let γHat := γEst (subseq m) ω
        let gHat := empiricalMoment g (subseq m) (β₀ (subseq m)) γHat ω
        let g0 := empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω
        let omHatHalfInv := (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) γHat ω))⁻¹
        let om0HalfInv := (CFC.sqrt (hacLongRunVar k a g (subseq m)
          (β₀ (subseq m)) (γ₀ (subseq m)) ω))⁻¹
        (subseq m : ℝ) *
          (gHat ⬝ᵥ (omHatHalfInv *ᵥ (orthAnnihilator Ahat *ᵥ (omHatHalfInv *ᵥ gHat)))) -
        (subseq m : ℝ) *
          (g0 ⬝ᵥ (om0HalfInv *ᵥ (orthAnnihilator Ahat *ᵥ (om0HalfInv *ᵥ g0))))) 1 := by
  have hsub := hH0.2.2.2.2.2.1; have hmem := interior_subset hH0.2.2.2.2.2.2.2
  have hΩ_pd := omega_posDef_of_holdsOmegaConv hmem hΩ
  have hΩ_o := (isLittleOInProb_one_iff _ _).mpr hΩ.choose_spec.2.2.2.2.1
  have hΩhalf_O := isBigOInProb_one_of_tendsto (inv_cfc_sqrt_hac_sub_o_p hk_even hmem hΩ)
  have hM_O : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ orthAnnihilator (orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω)) 1 :=
    isBigOInProb_one_of_eventually_le _ zero_le_one (Eventually.of_forall fun m ω ↦
      l2_opNorm_hermitian_proj_le_one (orthAnnihilator_isHermitian _)
        (orthAnnihilator_mul_colSpaceProj _)
        ((add_comm _ _).trans (colSpaceProj_add_orthAnnihilator _)))
  let u : ℕ → Ω → Fin d → ℝ := fun m ω ↦
    orthAnnihilator (orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω) *ᵥ
      ((CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω))⁻¹ *ᵥ
        empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)
  let v : ℕ → Ω → Fin d → ℝ := fun m ω ↦
    orthAnnihilator (orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω) *ᵥ
      ((CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γEst (subseq m) ω) ω))⁻¹ *ᵥ
        empiricalMoment g (subseq m) (β₀ (subseq m)) (γEst (subseq m) ω) ω)
  have hdiff_o : IsLittleOInProb (fun m ↦ P (subseq m)) (fun m ω ↦ u m ω - v m ω)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ))) :=
    (isLittleOInProb_mulVec_right hM_O
      (eval_moment_linear_approx_o_p hk_even hH0 hΩ hJ hL hg0 hγO)).neg.congr_fun
      fun m ω ↦ by
        have hkill : orthAnnihilator (orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω) *ᵥ
            (orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω *ᵥ
              (γEst (subseq m) ω - γ₀ (subseq m))) = 0 := by
          rw [Matrix.mulVec_mulVec, orthAnnihilator_mul_self, Matrix.zero_mulVec]
        dsimp only [u, v]; rw [Matrix.mulVec_sub, Matrix.mulVec_add, hkill, add_zero, neg_sub]
  have hnp0 := prob_not_posDef_tendsto_zero hΩ_pd
    (fun m ω ↦ hacLongRunVar_isHermitian_of_even hk_even a g (subseq m) (β₀ (subseq m))
      (γ₀ (subseq m)) ω) hΩ_o
  have hnpT := prob_not_posDef_tendsto_zero hΩ_pd
    (fun m ω ↦ hacLongRunVar_isHermitian_of_even hk_even a g (subseq m) (β₀ (subseq m))
      (γEst (subseq m) ω) ω)
    (hacLongRunVar_eval_sub_o_p hH0 hΩ hγO)
  have hu_O := isBigOInProb_mulVec_one hM_O (isBigOInProb_mulVec_one hΩhalf_O hg0)
  refine (quadForm_sub_o_p hsub hu_O hdiff_o).neg.of_norm_le_prob zero_lt_one ⟨fun m ↦
    {ω | (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω).PosDef ∧
      (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γEst (subseq m) ω) ω).PosDef}, ?_,
    Eventually.of_forall fun m ω ⟨hpd0, hpdT⟩ ↦ ?_⟩
  · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ (measureReal_mono (fun ω hω ↦ ?_)
      (measure_ne_top _ _)).trans (measureReal_union_le _ _)) (by simpa using hnp0.add hnpT)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, Set.mem_union] at hω ⊢
    exact hω
  · rw [one_mul]; dsimp only
    rw [quadForm_posDef_cfc_proj hpdT (orthAnnihilator_isHermitian _)
        (orthAnnihilator_idempotent _),
      quadForm_posDef_cfc_proj hpd0 (orthAnnihilator_isHermitian _)
        (orthAnnihilator_idempotent _)]
    exact le_of_eq (congrArg norm (by dsimp only [u, v]; ring))

/-- Lemma 2(iii) (`lem:LemA1`(iii), `eq:Lemma2_Res2`, L1598): holds unconditionally for **every**
identification rank `0 ≤ r ≤ d_γ` and every `ε > 0` without relying on `lem:gamma-conv`(iii),
because `orthAnnihilator Ahat * Ahat = 0` identically annihilates the linear perturbation term
`Â_n (γ̃_{n_k,0} - γ_{n_k,0})`:
`n_k g̃' Ω̃^{-1/2} M_{Â} Ω̃^{-1/2} g̃ - n_k ĝ' Ω̂^{-1/2} M_{Â} Ω̂^{-1/2} ĝ = o_p(1)`. -/
theorem orthProjected_tilde_eq_hat_o_p [NeZero d] [∀ n, IsFiniteMeasure (P n)]
    (hk_even : ∀ x : ℝ, k x = k (-x)) {ε : ℝ} (hε : 0 < ε)
    (hH0 : HoldsNullMomentCond P Θ g gJac β₀ γ₀ subseq βLim γLim)
    (hΩ : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim)
    (hL : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hg0 : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦
        let Ahat := orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω
        let γTilde := perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω
        let gTilde := empiricalMoment g (subseq m) (β₀ (subseq m)) γTilde ω
        let g0 := empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω
        let omTildeHalfInv := (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) γTilde ω))⁻¹
        let om0HalfInv := (CFC.sqrt (hacLongRunVar k a g (subseq m)
          (β₀ (subseq m)) (γ₀ (subseq m)) ω))⁻¹
        (subseq m : ℝ) *
          (gTilde ⬝ᵥ (omTildeHalfInv *ᵥ (orthAnnihilator Ahat *ᵥ (omTildeHalfInv *ᵥ gTilde)))) -
        (subseq m : ℝ) *
          (g0 ⬝ᵥ (om0HalfInv *ᵥ (orthAnnihilator Ahat *ᵥ (om0HalfInv *ᵥ g0))))) 1 :=
  orthProjected_eval_eq_hat_o_p hk_even hH0 hΩ hJ hL hg0
    (perturbedGamma_sub_O_p hk_even hε hH0.2.2.2.2.2.1 (interior_subset hH0.2.2.2.2.2.2.2)
      hΩ hJ hL hg0)

/-- Lemma 2(ii) repaired under strong nuisance identification (`lem:LemA1`(ii), `eq:Lemma2_Res1`,
L1594; repaired with `Function.Injective gGammaLim.mulVec` since `Refutations.lean` shows
`ϖ_n ∼ χ^2_1` at `r = 0`): the column-space projection remainder
`ϖ_{n_k} = n_k g̃' Ω̃^{-1/2} P_{Â} Ω̃^{-1/2} g̃` converges in probability to `0`. -/
theorem remainder_o_p_of_full_rank [NeZero d] [∀ n, IsFiniteMeasure (P n)]
    (hk_even : ∀ x : ℝ, k x = k (-x)) {ε : ℝ} (hε : 0 < ε)
    (hspec : spectrum ℝ (gGammaLimᵀ * (ΩLim βLim γLim)⁻¹ * gGammaLim) ⊆ {0} ∪ Set.Ici (2 * ε))
    (hfull : Function.Injective gGammaLim.mulVec)
    (hH0 : HoldsNullMomentCond P Θ g gJac β₀ γ₀ subseq βLim γLim)
    (hΩ : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim)
    (hL : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hg0 : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω)
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ)))) :
    IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦
        let Ahat := orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω
        let γTilde := perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω
        let gTilde := empiricalMoment g (subseq m) (β₀ (subseq m)) γTilde ω
        let omTildeHalfInv := (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) γTilde ω))⁻¹
        (subseq m : ℝ) *
          (gTilde ⬝ᵥ (omTildeHalfInv *ᵥ (colSpaceProj Ahat *ᵥ (omTildeHalfInv *ᵥ gTilde))))) 1 := by
  have hsub := hH0.2.2.2.2.2.1; have hmem := interior_subset hH0.2.2.2.2.2.2.2
  have hΩ_pd := omega_posDef_of_holdsOmegaConv hmem hΩ
  have hΩhalf_O := isBigOInProb_one_of_tendsto (inv_cfc_sqrt_hac_sub_o_p hk_even hmem hΩ)
  have hP_O : IsBigOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ colSpaceProj (orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω)) 1 :=
    isBigOInProb_one_of_eventually_le _ zero_le_one (Eventually.of_forall fun m ω ↦
      l2_opNorm_hermitian_proj_le_one (colSpaceProj_isHermitian _)
        (colSpaceProj_mul_orthAnnihilator _) (colSpaceProj_add_orthAnnihilator _))
  let w : ℕ → Ω → Fin d → ℝ := fun m ω ↦
    colSpaceProj (orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω) *ᵥ
      ((CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m))
        (perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ω))⁻¹ *ᵥ
        empiricalMoment g (subseq m) (β₀ (subseq m))
          (perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ω)
  have hw_o : IsLittleOInProb (fun m ↦ P (subseq m)) w
      (fun m ↦ (subseq m : ℝ) ^ (-(1 / 2 : ℝ))) := by
    have hp1 := isLittleOInProb_mulVec_left
      (colSpaceProj_sub_tsvd_o_p_of_full_rank hk_even hε hsub hmem hspec hfull hΩ hJ hL hg0)
      (isBigOInProb_mulVec_one hΩhalf_O hg0)
    have hp2 := isLittleOInProb_mulVec_right hP_O
      (eval_moment_linear_approx_o_p hk_even hH0 hΩ hJ hL hg0
        (perturbedGamma_sub_O_p hk_even hε hsub hmem hΩ hJ hL hg0))
    refine (hp1.add hp2).congr_fun fun m ω ↦ ?_
    let A := orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω
    let om0 := (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω))⁻¹
    let g0v := empiricalMoment g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) ω
    let J := empiricalMomentJac gJac β₀ (subseq m) (γ₀ (subseq m)) ω
    let Pplus := (tsvdGram (Jᵀ * (hacLongRunVar k a g (subseq m) (β₀ (subseq m))
      (γ₀ (subseq m)) ω)⁻¹ * J) ε).hermitianPseudoInverse
    have hkill : colSpaceProj A *ᵥ (A *ᵥ (perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω -
        γ₀ (subseq m))) = -((A * Pplus * Aᵀ) *ᵥ (om0 *ᵥ g0v)) := by
      rw [Matrix.mulVec_mulVec, colSpaceProj_mul_self, perturbedGamma_def, sub_sub_cancel_left,
        Matrix.mulVec_neg]
      simp only [A, Pplus, om0, g0v, J, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    dsimp only [w]
    change (colSpaceProj A - A * Pplus * Aᵀ) *ᵥ (om0 *ᵥ g0v) +
        colSpaceProj A *ᵥ (_ - (om0 *ᵥ g0v + A *ᵥ (perturbedGamma k a g gJac β₀ γ₀ ε
          (subseq m) ω - γ₀ (subseq m)))) = _
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add, hkill]; abel
  have hw_quad_o : IsLittleOInProb (fun m ↦ P (subseq m))
      (fun m ω ↦ (subseq m : ℝ) * (w m ω ⬝ᵥ w m ω)) 1 := by
    simpa only [dotProduct_zero, sub_zero] using quadForm_sub_o_p hsub hw_o.isBigOInProb
      (by simpa only [sub_zero] using hw_o :
        IsLittleOInProb (fun m ↦ P (subseq m)) (fun m ω ↦ w m ω - 0) _)
  refine hw_quad_o.of_norm_le_prob zero_lt_one ⟨fun m ↦ {ω | (hacLongRunVar k a g (subseq m)
      (β₀ (subseq m)) (perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ω).PosDef},
    prob_not_posDef_tendsto_zero hΩ_pd
      (fun m ω ↦ hacLongRunVar_isHermitian_of_even hk_even a g (subseq m) (β₀ (subseq m))
        (perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω) ω)
      (hacLongRunVar_eval_sub_o_p hH0 hΩ
        (perturbedGamma_sub_O_p hk_even hε hsub hmem hΩ hJ hL hg0)),
    Eventually.of_forall fun m ω hpdT ↦ ?_⟩
  rw [one_mul]; dsimp only
  rw [quadForm_posDef_cfc_proj hpdT (colSpaceProj_isHermitian _) (colSpaceProj_idempotent _)]

end LemmaOneAndTwo

end Papers.arxiv_2507_01167
