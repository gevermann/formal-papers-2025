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

public import Papers.arxiv_2507_01167.GaussianFullRank
public import Papers.arxiv_2507_01167.SchurGaussian
public import Papers.arxiv_2507_01167.StochasticOrder
public import Papers.arxiv_2507_01167.SubsequenceSVD
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Topology.Instances.Matrix

/-!
# Joint Weak Limit and Full Column Rank of Scaled Orthogonalized Jacobians (`lem:LemA2`)

Combines block-covariance Schur residualization (`SchurGaussian`), almost-sure full column rank
of non-degenerate shifted Gaussian matrices (`GaussianFullRank`), and rectangular SVD
subsequence stabilization (`SubsequenceSVD`) to establish Lemma 3 (`lem:LemA2`, Appendix B.5 of
`arXiv:2507.01167v1`) under standard Lean axioms.

## Main declarations

* `scaled_orthJacMatrix_tendstoInDistribution_fullRank`: along any SVD-stabilized subsequence
  `subseq ∘ τ`, the whitened empirical score and the rotated/rescaled orthogonalized Jacobian
  `n_k^{1/2} \hat{A}_{n_k} T_k L_k` converge jointly in distribution to `(Z_\varepsilon, A_{\lim})`
  with `Z_\varepsilon ~ N(0, I_d)`, `Z_\varepsilon ⊥ A_{\lim}`, and `A_{\lim}` full column rank
  almost surely (`eq:A_conv`).
* `exists_subseq_scaled_orthJacMatrix_tendstoInDistribution_fullRank`: subsequence-extraction form
  of `lem:LemA2` from an arbitrary converging subsequence `subseq`.

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex` (`arXiv:2507.01167v1`):
  * Appendix B.5, `lem:LemA2`, `eq:A_conv` (L1771–1978):
    `scaled_orthJacMatrix_tendstoInDistribution_fullRank`,
    `exists_subseq_scaled_orthJacMatrix_tendstoInDistribution_fullRank`.

-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

section SubsequenceSVDScaling

variable {Ω : Type*} [MeasurableSpace Ω] {d d_β d_γ : ℕ}

private lemma measurable_matrix_inv {m : ℕ} :
    Measurable (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M⁻¹) := by
  rw [show (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate from
    funext fun M ↦ by ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

/-- Along an SVD-stabilized subsequence `subseq ∘ τ`, the whitened empirical score and the
rotated/rescaled orthogonalized Jacobian `√n_k • orthJacMatrix ... * T_k * L_k` converge jointly in
distribution to `(Z_ε, svdLimJac ... ∘ ω_V_res)` where `Z_ε` is standard Gaussian, independent of
the limiting Jacobian `A`, and `A` has full column rank almost surely (`lem:LemA2`). -/
theorem scaled_orthJacMatrix_tendstoInDistribution_fullRank [NeZero d]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ)))
    {k : ℝ → ℝ} (hk : IsStandardHACKernel k) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ)
    (subseq : ℕ → ℕ) (βLim : Fin d_β → ℝ) (γLim : Fin d_γ → ℝ)
    (ΩLim : (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ)
    (SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (hd : d_γ ≤ d) (hsub : StrictMono subseq)
    (hMeas : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      Measurable (g n t (β₀ n) (γ₀ n)) ∧ Measurable (gJac n t (β₀ n) (γ₀ n)))
    (hLp : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      (∀ i, MemLp (fun ω ↦ pseudoResidual g β₀ γ₀ n t ω i) 2 (P n)) ∧
      (∀ i j, MemLp (fun ω ↦ jacResidual (P n) gJac β₀ γ₀ n t ω i j) 2 (P n)))
    (hOmega : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hLambda : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hCLT : HoldsJointCLT P g gJac β₀ γ₀ subseq SigmaSeq SigmaLim)
    {R_seq : ℕ → Matrix (Fin d) (Fin d) ℝ} {T_seq : ℕ → Matrix (Fin d_γ) (Fin d_γ) ℝ}
    {σ_seq : ℕ → Fin d_γ → ℝ} {R_lim : Matrix (Fin d) (Fin d) ℝ}
    {T_lim : Matrix (Fin d_γ) (Fin d_γ) ℝ} {s_lim : Fin d_γ → ℝ} {τ : ℕ → ℕ}
    (hsvd : ∀ n, (R_seq n)ᵀ * R_seq n = 1 ∧ (T_seq n)ᵀ * T_seq n = 1 ∧ (∀ j, 0 ≤ σ_seq n j) ∧
      (n : ℝ) ^ (1 / 2 : ℝ) • piGamma (P n) gJac β₀ γ₀ n =
        R_seq n * (Matrix.of fun i j ↦ if i = Fin.castLE hd j then σ_seq n j else 0) *
          (T_seq n)ᵀ)
    (hR_lim : R_limᵀ * R_lim = 1) (hT_lim : T_limᵀ * T_lim = 1)
    (hs_mem : ∀ j, s_lim j ∈ Set.Icc (0 : ℝ) 1) (hτ : StrictMono τ)
    (hR_conv : Tendsto (fun m ↦ R_seq (subseq (τ m))) atTop (𝓝 R_lim))
    (hT_conv : Tendsto (fun m ↦ T_seq (subseq (τ m))) atTop (𝓝 T_lim))
    (hs_conv : Tendsto (fun m j ↦ σ_seq (subseq (τ m)) j / (1 + σ_seq (subseq (τ m)) j))
      atTop (𝓝 s_lim)) :
    let S_fin : Set (Fin d_γ) := {j | s_lim j < 1}
    let μ : Fin d_γ → ℝ := fun j ↦ s_lim j / (1 - s_lim j)
    let Ω₀ : Matrix (Fin d) (Fin d) ℝ := ΩLim βLim γLim
    let Z_lim : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) →
        EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) :=
      Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt SigmaLim)
    let Z_ε : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ (CFC.sqrt Ω₀)⁻¹.toEuclideanLin (WithLp.toLp 2 fun i ↦ Z_lim z (Sum.inl i))
    let ω_V_res : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) → Matrix (Fin d) (Fin d_γ) ℝ :=
      fun z ↦ schurResidualMatrix Ω₀ ΛVLim (fun i ↦ Z_lim z (Sum.inl i))
        (Matrix.of fun p j ↦ Z_lim z (Sum.inr (j, p)))
    let A_lim : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) → Matrix (Fin d) (Fin d_γ) ℝ :=
      fun z ↦ svdLimJac hd Ω₀ R_lim T_lim S_fin μ (ω_V_res z)
    (∀ m, IsUnit (T_seq (subseq (τ m))) ∧
      IsUnit (svdScaleDiag S_fin (σ_seq (subseq (τ m))))) ∧
    HasLaw Z_ε (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))) ∧
    IndepFun Z_ε A_lim (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))) ∧
    (∀ᵐ z ∂(stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))),
      Function.Injective (A_lim z).mulVec) ∧
    TendstoInDistribution
      (fun m ω ↦
        (WithLp.toLp 2 ((CFC.sqrt (hacLongRunVar k a g (subseq (τ m)) (β₀ (subseq (τ m)))
            (γ₀ (subseq (τ m))) ω))⁻¹ *ᵥ
          ((subseq (τ m) : ℝ) ^ (1 / 2 : ℝ) •
            empiricalMoment g (subseq (τ m)) (β₀ (subseq (τ m))) (γ₀ (subseq (τ m))) ω)),
          ((subseq (τ m) : ℝ) ^ (1 / 2 : ℝ) •
            orthJacMatrix k a g gJac β₀ γ₀ (subseq (τ m)) ω) *
            T_seq (subseq (τ m)) * svdScaleDiag S_fin (σ_seq (subseq (τ m)))))
      atTop (fun z ↦ (Z_ε z, A_lim z))
      (fun m ↦ P (subseq (τ m)))
      (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))) := by
  classical
  intro S_fin μ Ω₀ Z_lim Z_ε ω_V_res A_lim
  have hCLT₀ := hCLT
  have hSig_inl : SigmaLim.submatrix Sum.inl Sum.inl = Ω₀ :=
    sigmaLim_inl_inl_eq_omegaLim P Θ k a g gJac β₀ γ₀ subseq βLim γLim ΩLim SigmaSeq SigmaLim
      hsub hLp hOmega hCLT
  have hCross : ∀ p q j, SigmaLim (Sum.inl q) (Sum.inr (j, p)) = ΛVLim (p, q) j :=
    sigmaLim_inl_inr_eq_lambdaVLim P k a g gJac β₀ γ₀ subseq ΛVLim SigmaSeq SigmaLim
      hsub hLp hLambda hCLT
  obtain ⟨_, _, _, hSigPos, _, _⟩ := hCLT
  have hΩ₀_pos : Ω₀.PosDef := hSig_inl ▸ hSigPos.submatrix Sum.inl_injective
  have hZ_law : HasLaw Z_lim (multivariateGaussian 0 SigmaLim)
      (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))) :=
    ⟨(Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt SigmaLim)).continuous.measurable.aemeasurable,
      (TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt SigmaLim).symm⟩
  obtain ⟨_, hind_base, hLaw_ε_raw, hLaw_V_res, hSchur_pos⟩ :=
    indepFun_score_schurResidual_and_hasLaw hSigPos hCross hZ_law
  have hω_res_eq : (fun z ↦ schurResidualMatrix (SigmaLim.submatrix Sum.inl Sum.inl) ΛVLim
      (fun i ↦ Z_lim z (Sum.inl i)) (Matrix.of fun p j ↦ Z_lim z (Sum.inr (j, p)))) = ω_V_res := by
    rw [hSig_inl]
  rw [hω_res_eq] at hind_base hLaw_V_res
  rw [hSig_inl] at hLaw_ε_raw
  have hsqrt_Ω₀_mul : CFC.sqrt Ω₀ * CFC.sqrt Ω₀ = Ω₀ :=
    CFC.sqrt_mul_sqrt_self Ω₀ (nonneg_iff_posSemidef.mpr hΩ₀_pos.posSemidef)
  have hsqrt_Ω₀_unit : IsUnit (CFC.sqrt Ω₀).det := isUnit_of_mul_isUnit_left
    (by rw [← Matrix.det_mul, hsqrt_Ω₀_mul]; exact hΩ₀_pos.det_pos.ne'.isUnit)
  have hsqrt_Ω₀_inv : (CFC.sqrt Ω₀)⁻¹ * CFC.sqrt Ω₀ = 1 := Matrix.nonsing_inv_mul _ hsqrt_Ω₀_unit
  have hsqrt_Ω₀_symm : (CFC.sqrt Ω₀)ᵀ = CFC.sqrt Ω₀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Ω₀)).isHermitian.eq
  have hZε_law : HasLaw Z_ε (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))) := by
    have hcomp : Z_ε = (fun x ↦ (CFC.sqrt Ω₀)⁻¹.toEuclideanLin x + 0) ∘
        fun z ↦ WithLp.toLp 2 fun i ↦ Z_lim z (Sum.inl i) := by
      funext z; simp [Z_ε]
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (CFC.sqrt Ω₀)⁻¹.toEuclideanLin x + 0) :=
      ((CFC.sqrt Ω₀)⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.add
        continuous_const).measurable
    rw [hcomp]; refine ⟨hm.comp_aemeasurable hLaw_ε_raw.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hLaw_ε_raw.aemeasurable,
      hLaw_ε_raw.map_eq, TauCeti.Probability.map_affine_multivariateGaussian 0 hΩ₀_pos.posSemidef,
      map_zero, add_zero, Matrix.transpose_nonsing_inv, hsqrt_Ω₀_symm]
    have hid : (CFC.sqrt Ω₀)⁻¹ * Ω₀ * (CFC.sqrt Ω₀)⁻¹ = 1 := by
      calc (CFC.sqrt Ω₀)⁻¹ * Ω₀ * (CFC.sqrt Ω₀)⁻¹
          = ((CFC.sqrt Ω₀)⁻¹ * (CFC.sqrt Ω₀ * CFC.sqrt Ω₀)) * (CFC.sqrt Ω₀)⁻¹ := by
              rw [hsqrt_Ω₀_mul]
        _ = ((CFC.sqrt Ω₀)⁻¹ * CFC.sqrt Ω₀) * CFC.sqrt Ω₀ * (CFC.sqrt Ω₀)⁻¹ := by
              simp only [Matrix.mul_assoc]
        _ = CFC.sqrt Ω₀ * (CFC.sqrt Ω₀)⁻¹ := by rw [hsqrt_Ω₀_inv, Matrix.one_mul]
        _ = 1 := Matrix.mul_nonsing_inv _ hsqrt_Ω₀_unit
    rw [hid, multivariateGaussian_zero_one]
  have hind_ZA :
      IndepFun Z_ε A_lim (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))) := by
    have hm₁ : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (CFC.sqrt Ω₀)⁻¹.toEuclideanLin x) :=
      (CFC.sqrt Ω₀)⁻¹.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    have hm₂ : Measurable (svdLimJac hd Ω₀ R_lim T_lim S_fin μ) := by
      have heq : svdLimJac hd Ω₀ R_lim T_lim S_fin μ = fun W ↦
          (CFC.sqrt Ω₀)⁻¹ * (R_lim * svdLimDiag hd S_fin μ +
            W * T_lim * Matrix.diagonal (S_fin.indicator 1)) :=
        funext fun _ ↦ svdLimJac_def hd Ω₀ R_lim T_lim S_fin μ _
      rw [heq]
      exact (continuous_const.matrix_mul (continuous_const.add
        ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_const))).measurable
    exact hind_base.comp hm₁ hm₂
  have hinj_A : ∀ᵐ z ∂(stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))),
      Function.Injective (A_lim z).mulVec :=
    ae_injective_mulVec_svdLimJac hd hΩ₀_pos hR_lim hT_lim S_fin μ hSchur_pos hLaw_V_res
  have hUnits : ∀ m, IsUnit (T_seq (subseq (τ m))) ∧
      IsUnit (svdScaleDiag S_fin (σ_seq (subseq (τ m)))) := fun m ↦ by
    have hdet_one : ((T_seq (subseq (τ m)))ᵀ * T_seq (subseq (τ m))).det = 1 := by
      rw [(hsvd (subseq (τ m))).2.1, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose] at hdet_one
    exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_of_mul_isUnit_right (hdet_one ▸ isUnit_one)), isUnit_svdScaleDiag _ _⟩
  refine ⟨hUnits, hZε_law, hind_ZA, hinj_A, ?_⟩
  let ns := fun m ↦ subseq (τ m)
  have hns_mono : StrictMono ns := hsub.comp hτ
  have hUnw_sub := tendstoInDistribution_unwhitened_stackedScoreSum hsub hCLT₀
  have hUnw : TendstoInDistribution (fun m ω ↦ stackedScoreSum P g gJac β₀ γ₀ (ns m) ω) atTop
      Z_lim (fun m ↦ P (ns m))
      (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))) :=
    ⟨fun m ↦ hUnw_sub.forall_aemeasurable (τ m), hUnw_sub.aemeasurable_limit,
      hUnw_sub.tendsto.comp hτ.tendsto_atTop⟩
  obtain ⟨hΛL_conv, hTL_conv⟩ := svd_scaled_tendsto_limits hd hs_mem
    (fun m j ↦ (hsvd (ns m)).2.2.1 j) hT_conv hs_conv
  have hQL_conv : Tendsto (fun m ↦ ((ns m : ℝ) ^ (1 / 2 : ℝ) •
      piGamma (P (ns m)) gJac β₀ γ₀ (ns m)) * T_seq (ns m) * svdScaleDiag S_fin (σ_seq (ns m)))
      atTop (𝓝 (R_lim * svdLimDiag hd S_fin μ)) := by
    have heq (m : ℕ) : ((ns m : ℝ) ^ (1 / 2 : ℝ) • piGamma (P (ns m)) gJac β₀ γ₀ (ns m)) *
        T_seq (ns m) * svdScaleDiag S_fin (σ_seq (ns m)) =
        R_seq (ns m) * ((Matrix.of fun i j ↦ if i = Fin.castLE hd j then σ_seq (ns m) j else 0) *
          svdScaleDiag S_fin (σ_seq (ns m))) := by
      rw [(hsvd (ns m)).2.2.2]
      calc (R_seq (ns m) * (Matrix.of fun i j ↦ if i = Fin.castLE hd j then σ_seq (ns m) j else 0) *
            (T_seq (ns m))ᵀ) * T_seq (ns m) * svdScaleDiag S_fin (σ_seq (ns m))
          = R_seq (ns m) *
              (Matrix.of fun i j ↦ if i = Fin.castLE hd j then σ_seq (ns m) j else 0) *
              ((T_seq (ns m))ᵀ * T_seq (ns m)) * svdScaleDiag S_fin (σ_seq (ns m)) := by
            simp only [Matrix.mul_assoc]
        _ = R_seq (ns m) *
              ((Matrix.of fun i j ↦ if i = Fin.castLE hd j then σ_seq (ns m) j else 0) *
                svdScaleDiag S_fin (σ_seq (ns m))) := by
            rw [(hsvd (ns m)).2.1, Matrix.mul_one, Matrix.mul_assoc]
    simp_rw [heq]
    exact (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp
      (hR_conv.prodMk_nhds hΛL_conv)
  let κ := (Fin d × Fin d) ⊕ (Fin d × Fin d) ⊕ (Fin d × Fin d) ⊕
    ((Fin d × Fin d) × Fin d_γ) ⊕ (Fin d × Fin d_γ) ⊕ (Fin d_γ × Fin d_γ)
  let packW : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ →
      Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d × Fin d) (Fin d_γ) ℝ →
      Matrix (Fin d) (Fin d_γ) ℝ → Matrix (Fin d_γ) (Fin d_γ) ℝ → EuclideanSpace ℝ κ :=
    fun M1 M2 M3 M4 M5 M6 ↦ WithLp.toLp 2 fun idx ↦ match idx with
      | Sum.inl p => M1 p.1 p.2
      | Sum.inr (Sum.inl p) => M2 p.1 p.2
      | Sum.inr (Sum.inr (Sum.inl p)) => M3 p.1 p.2
      | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => M4 p.1 p.2
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) => M5 p.1 p.2
      | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))) => M6 p.1 p.2
  let W_seq : ℕ → Ω → EuclideanSpace ℝ κ := fun m ω ↦
    let om := hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω
    let g0 := empiricalMoment g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω
    packW (CFC.sqrt om)⁻¹ om⁻¹
      (kronRowContract (om⁻¹ *ᵥ g0) (lambdaHatZ k a g β₀ γ₀ (ns m) ω))
      (lambdaHatV (P (ns m)) k a g gJac β₀ γ₀ (ns m) ω)
      (((ns m : ℝ) ^ (1 / 2 : ℝ) • piGamma (P (ns m)) gJac β₀ γ₀ (ns m)) *
        T_seq (ns m) * svdScaleDiag S_fin (σ_seq (ns m)))
      (T_seq (ns m) * svdScaleDiag S_fin (σ_seq (ns m)))
  let W_lim : EuclideanSpace ℝ κ :=
    packW (CFC.sqrt Ω₀)⁻¹ Ω₀⁻¹ 0 ΛVLim
      (R_lim * svdLimDiag hd S_fin μ) (T_lim * Matrix.diagonal (S_fin.indicator 1))
  have hMeas_LZ (n : ℕ) : Measurable (lambdaHatZ k a g β₀ γ₀ n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hc : lambdaHatZ k a g β₀ γ₀ 0 = fun _ ↦ 0 := by
        funext ω; ext pq j; simp [lambdaHatZ_def]
      rw [hc]; exact measurable_const
    · refine Measurable.of_eval_matrix _ fun pq j ↦ ?_
      simp only [lambdaHatZ_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply,
        smul_eq_mul, pseudoResidual_def]
      exact measurable_const.mul (Finset.measurable_sum _ fun t ht ↦
        Finset.measurable_sum _ fun _ _ ↦
          measurable_const.mul (measurable_const.mul ((measurable_pi_apply pq.2).comp
            (hMeas n t hn ht).1)))
  have hMeas_LV (n : ℕ) : Measurable (lambdaHatV (P n) k a g gJac β₀ γ₀ n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hc : lambdaHatV (P 0) k a g gJac β₀ γ₀ 0 = fun _ ↦ 0 := by
        funext ω; ext pq j; simp [lambdaHatV_def]
      rw [hc]; exact measurable_const
    · refine Measurable.of_eval_matrix _ fun pq j ↦ ?_
      simp only [lambdaHatV_def, Matrix.of_apply, jacResidual_def, Matrix.sub_apply,
        pseudoResidual_def]
      exact measurable_const.mul (Finset.measurable_sum _ fun t ht ↦
        Finset.measurable_sum _ fun s hs ↦
          (measurable_const.mul (((hMeas n s hn hs).2.eval_matrix).sub measurable_const)).mul
            ((measurable_pi_apply pq.2).comp (hMeas n t hn ht).1))
  have hW_meas (m : ℕ) : AEMeasurable (W_seq m) (P (ns m)) := by
    refine ((PiLp.continuous_toLp 2 _).measurable.comp
      (measurable_pi_iff.mpr fun idx ↦ ?_)).aemeasurable
    rcases idx with p | p | p | p | p | p
    · exact (measurable_matrix_inv.comp (Matrix.measurable_cfc_sqrt.comp
        (measurable_hacLongRunVar hMeas (ns m)))).eval_matrix
    · exact (measurable_matrix_inv.comp (measurable_hacLongRunVar hMeas (ns m))).eval_matrix
    · simp only [kronRowContract_apply, mulVec, dotProduct]
      exact Finset.measurable_sum _ fun q _ ↦ (Finset.measurable_sum _ fun r _ ↦
        ((measurable_matrix_inv.comp (measurable_hacLongRunVar hMeas (ns m))).eval_matrix).mul
          ((measurable_pi_apply r).comp (measurable_empiricalMoment hMeas (ns m)))).mul
          ((hMeas_LZ (ns m)).eval_matrix)
    · exact (hMeas_LV (ns m)).eval_matrix
    · exact measurable_const
    · exact measurable_const
  obtain ⟨_, _, _, _, _, hOm_sub, _⟩ := hOmega
  obtain ⟨hLZ_sub, hLV_sub, _⟩ := hLambda
  have hOm_ns : ∀ ε, 0 < ε → Tendsto (fun m ↦ (P (ns m)).real {ω | ε ≤
      ‖hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω - Ω₀‖}) atTop (𝓝 0) :=
    fun ε hε ↦ (hOm_sub ε hε).comp hτ.tendsto_atTop
  obtain ⟨hInv_ns, hInvSqrt_ns⟩ :=
    tendsto_measureReal_inv_and_inv_sqrt_hacLongRunVar hk hΩ₀_pos hOm_ns
  have hkrZ_ns : ∀ i j : Fin d, ∀ ε : ℝ, 0 < ε → Tendsto (fun m ↦ (P (ns m)).real {ω | ε ≤
      |kronRowContract ((hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ *ᵥ
        empiricalMoment g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)
        (lambdaHatZ k a g β₀ γ₀ (ns m) ω) i j|}) atTop (𝓝 0) := by
    intro i j ε hε
    rw [Metric.tendsto_nhds]; intro η hη
    obtain ⟨R, hR1, hevR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ m in atTop,
        (P (ns m)).real {ω | R ≤ ‖stackedScoreSum P g gJac β₀ γ₀ (ns m) ω‖} < η / 2 := by
      let E_s := EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d))
      let μZ : ProbabilityMeasure E_s :=
        ⟨(stdGaussian E_s).map Z_lim, (Measure.isProbabilityMeasure_map_iff
          hUnw.aemeasurable_limit).mpr inferInstance⟩
      let C : ℕ → Set E_s := fun M ↦ {x : E_s | ((M : ℝ) + 1) ≤ ‖x‖}
      have hC_closed (M : ℕ) : IsClosed (C M) := isClosed_le continuous_const continuous_norm
      have hC_anti : Antitone C := fun a b hab x (hx : ((b : ℝ) + 1) ≤ ‖x‖) ↦
        show ((a : ℝ) + 1) ≤ ‖x‖ by linarith [(Nat.cast_le (α := ℝ)).mpr hab]
      have hC_inter : (⋂ M : ℕ, C M) = ∅ := by
        ext x; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall, C,
          Set.mem_ofPred_eq, not_le]
        obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
        exact ⟨M, by linarith⟩
      have htend : Tendsto (fun M : ℕ ↦ (μZ : Measure E_s) (C M)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, hC_inter, measure_empty] using
          tendsto_measure_iInter_atTop (fun M ↦ (hC_closed M).nullMeasurableSet) hC_anti
            ⟨0, measure_ne_top (μZ : Measure E_s) _⟩
      obtain ⟨M, hM⟩ := (htend.eventually (gt_mem_nhds
        (ENNReal.ofReal_pos.mpr (half_pos (half_pos hη))))).exists
      let R : ℝ := (M : ℝ) + 1
      have hlimsup :=
        ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hUnw.tendsto (hC_closed M)
      have hlt : (atTop.limsup fun m ↦ ((P (ns m)).map (stackedScoreSum P g gJac β₀ γ₀ (ns m)))
          (C M)) < ENNReal.ofReal (η / 2) :=
        hlimsup.trans_lt (hM.trans ((ENNReal.ofReal_lt_ofReal_iff (half_pos hη)).mpr
          (half_lt_self (half_pos hη))))
      refine ⟨R, le_add_of_nonneg_left (Nat.cast_nonneg M), ?_⟩
      filter_upwards [eventually_lt_of_limsup_lt hlt] with m hm
      rw [Measure.map_apply_of_aemeasurable (hUnw.forall_aemeasurable m)
        (hC_closed M).measurableSet] at hm
      exact ENNReal.toReal_lt_of_lt_ofReal hm
    have hR_pos : 0 < R := zero_lt_one.trans_le hR1
    let M_inv : ℝ := 2 * hΩ₀_pos.isHermitian.minEigenvalue⁻¹ + 1
    have hMinv_pos : 0 < M_inv := by have := hΩ₀_pos.minEigenvalue_pos; positivity
    let C_bd : ℝ := ((d : ℝ) + 1) ^ 2 * M_inv * R
    let δ_Z : ℝ := ε / (2 * C_bd)
    let δ_om : ℝ := (1 / 2 : ℝ) * hΩ₀_pos.isHermitian.minEigenvalue
    have hC_pos : 0 < C_bd := by positivity
    have hδZ_pos : 0 < δ_Z := div_pos hε (by positivity)
    have hδom_pos : 0 < δ_om := mul_pos (by norm_num) hΩ₀_pos.minEigenvalue_pos
    have hsum_tend := (hOm_ns δ_om hδom_pos).add ((hLZ_sub δ_Z hδZ_pos).comp hτ.tendsto_atTop)
    rw [add_zero] at hsum_tend
    filter_upwards [eventually_ge_atTop 1, hevR,
      hsum_tend.eventually (gt_mem_nhds (half_pos hη))] with m hm1 hiR hiOZ
    have hn1 : 1 ≤ ns m := le_trans hm1 (hns_mono.id_le m)
    have hsub_ev : {ω : Ω | ε ≤ |kronRowContract
        ((hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ *ᵥ
          empiricalMoment g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)
        (lambdaHatZ k a g β₀ γ₀ (ns m) ω) i j|} ⊆
        {ω : Ω | R ≤ ‖stackedScoreSum P g gJac β₀ γ₀ (ns m) ω‖} ∪
          ({ω : Ω | δ_om ≤ ‖hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω - Ω₀‖} ∪
            {ω : Ω | δ_Z ≤ ‖lambdaHatZ k a g β₀ γ₀ (ns m) ω‖}) := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra! hnot; rcases hnot with ⟨hS_lt, hOm_lt, hZ_lt⟩
      have hinv_bd : ‖(hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹‖ ≤ M_inv := by
        have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
        have hle := hΩ₀_pos.l2_opNorm_inv_le_of_l2_opNorm_sub_le
          (hacLongRunVar_isHermitian_of_even hk.2.2.1 a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)
          (b := (1 / 2 : ℝ)) (by norm_num) (by rw [norm_sub_rev]; exact hOm_lt.le)
        rw [mul_inv, show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num] at hle
        dsimp [M_inv]; linarith
      have hg0_bd (r : Fin d) : |empiricalMoment g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω r| ≤ R := by
        have h1 : (1 : ℝ) ≤ (ns m : ℝ) ^ (1 / 2 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
        have hmul_eq := empiricalMoment_smul_sqrt_eq P g gJac β₀ γ₀ hn1 ω r
        simp only [Pi.smul_apply, smul_eq_mul] at hmul_eq
        have habs_s : |stackedScoreSum P g gJac β₀ γ₀ (ns m) ω (Sum.inl r)| ≤ R := le_trans
          (by simpa only [Real.norm_eq_abs] using
            PiLp.norm_apply_le (stackedScoreSum P g gJac β₀ γ₀ (ns m) ω) (Sum.inl r)) hS_lt.le
        have hprod_le := mul_le_mul_of_nonneg_right h1
          (abs_nonneg (empiricalMoment g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω r))
        rw [one_mul, ← abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ns m : ℝ) ^ (1 / 2 : ℝ)),
          ← abs_mul, hmul_eq] at hprod_le
        exact le_trans hprod_le habs_s
      have hu_bd (q : Fin d) : |((hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ *ᵥ
          empiricalMoment g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω) q| ≤ (d : ℝ) * M_inv * R := by
        simp only [mulVec, dotProduct]
        have hsum_le : ∑ r : Fin d,
            |(hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ q r *
              empiricalMoment g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω r| ≤
            ∑ _r : Fin d, M_inv * R := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [abs_mul]
          have h1 : |(hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ q r| ≤ M_inv := by
            have hna := Matrix.norm_apply_le_l2_opNorm
              ((hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹) q r
            rw [Real.norm_eq_abs] at hna
            exact hna.trans hinv_bd
          exact mul_le_mul h1 (hg0_bd r) (abs_nonneg _) hMinv_pos.le
        refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum_le.trans_eq ?_)
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]
      have hkr_le : |kronRowContract ((hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ *ᵥ
          empiricalMoment g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)
          (lambdaHatZ k a g β₀ γ₀ (ns m) ω) i j| ≤ ((d : ℝ) ^ 2 * M_inv * R) * δ_Z := by
        rw [kronRowContract_apply]
        have hsum_le : ∑ q : Fin d,
            |((hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ *ᵥ
                empiricalMoment g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω) q *
              lambdaHatZ k a g β₀ γ₀ (ns m) ω (i, q) j| ≤
            ∑ _q : Fin d, ((d : ℝ) * M_inv * R) * δ_Z := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [abs_mul]
          have hna := Matrix.norm_apply_le_l2_opNorm (lambdaHatZ k a g β₀ γ₀ (ns m) ω) (i, q) j
          rw [Real.norm_eq_abs] at hna
          exact mul_le_mul (hu_bd q) (hna.trans hZ_lt.le) (abs_nonneg _) (by positivity)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum_le.trans_eq ?_)
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
      have hlt_eps : ((d : ℝ) ^ 2 * M_inv * R) * δ_Z < ε := calc
        ((d : ℝ) ^ 2 * M_inv * R) * δ_Z < C_bd * δ_Z := mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
            (by nlinarith [Nat.cast_nonneg (α := ℝ) d]) hMinv_pos) hR_pos) hδZ_pos
        _ = ε / 2 := by dsimp [δ_Z]; field_simp [hC_pos.ne']
        _ < ε := half_lt_self hε
      exact not_le_of_gt (lt_of_le_of_lt hkr_le hlt_eps) hω
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    have hm_mono := measureReal_mono (μ := P (ns m)) hsub_ev
    have hm_u1 := measureReal_union_le (μ := P (ns m))
      {ω | R ≤ ‖stackedScoreSum P g gJac β₀ γ₀ (ns m) ω‖}
      ({ω | δ_om ≤ ‖hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω - Ω₀‖} ∪
        {ω | δ_Z ≤ ‖lambdaHatZ k a g β₀ γ₀ (ns m) ω‖})
    have hm_u2 := measureReal_union_le (μ := P (ns m))
      {ω | δ_om ≤ ‖hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω - Ω₀‖}
      {ω | δ_Z ≤ ‖lambdaHatZ k a g β₀ γ₀ (ns m) ω‖}
    change (P (ns m)).real
        {ω | δ_om ≤ ‖hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω - Ω₀‖} +
      (P (ns m)).real {ω | δ_Z ≤ ‖lambdaHatZ k a g β₀ γ₀ (ns m) ω‖} < η / 2 at hiOZ
    linarith
  have hW_dist : ∀ ε, 0 < ε →
      Tendsto (fun m ↦ (P (ns m)).real {ω | ε ≤ dist (W_seq m ω) W_lim}) atTop (𝓝 0) := by
    refine tendsto_measureReal_dist_toLp_of_coord fun idx ε hε ↦ ?_
    rcases idx with ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨pq, j⟩ | ⟨i, j⟩ | ⟨j₁, j₂⟩
    · exact hInvSqrt_ns i j ε hε
    · exact hInv_ns i j ε hε
    · simpa only [W_seq, W_lim, packW, Matrix.zero_apply, sub_zero] using hkrZ_ns i j ε hε
    · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun m ↦ measureReal_mono fun ω hω ↦ ?_)
        ((hLV_sub ε hε).comp hτ.tendsto_atTop)
      simp only [Set.mem_ofPred_eq, W_seq, W_lim, packW] at hω ⊢
      have hna := Matrix.norm_apply_le_l2_opNorm
        (lambdaHatV (P (ns m)) k a g gJac β₀ γ₀ (ns m) ω - ΛVLim) pq j
      rw [Matrix.sub_apply, Real.norm_eq_abs] at hna
      exact hω.trans hna
    · refine tendsto_const_nhds.congr' (((tendsto_iff_norm_sub_tendsto_zero.mp
          ((continuous_apply_apply i j).continuousAt.tendsto.comp hQL_conv)).eventually
          (gt_mem_nhds hε)).mono fun m hm ↦ ?_)
      have hemp :
          {ω : Ω | ε ≤ |W_seq m ω (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))) -
            W_lim (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))))|} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [← Real.norm_eq_abs]; exact hm
      simp [hemp]
    · refine tendsto_const_nhds.congr' (((tendsto_iff_norm_sub_tendsto_zero.mp
          ((continuous_apply_apply j₁ j₂).continuousAt.tendsto.comp hTL_conv)).eventually
          (gt_mem_nhds hε)).mono fun m hm ↦ ?_)
      have hemp :
          {ω : Ω | ε ≤ |W_seq m ω (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j₁, j₂)))))) -
            W_lim (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j₁, j₂))))))|} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [← Real.norm_eq_abs]; exact hm
      simp [hemp]
  let Φ : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) × EuclideanSpace ℝ κ →
      EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d_γ) ℝ := fun ⟨s, w⟩ ↦
    let M1 : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ w (Sum.inl (i, j))
    let M2 : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ w (Sum.inr (Sum.inl (i, j)))
    let M3 : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ w (Sum.inr (Sum.inr (Sum.inl (i, j))))
    let M4 : Matrix (Fin d × Fin d) (Fin d_γ) ℝ :=
      Matrix.of fun pq j ↦ w (Sum.inr (Sum.inr (Sum.inr (Sum.inl (pq, j)))))
    let M5 : Matrix (Fin d) (Fin d_γ) ℝ :=
      Matrix.of fun i j ↦ w (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))))
    let M6 : Matrix (Fin d_γ) (Fin d_γ) ℝ :=
      Matrix.of fun i j ↦ w (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j))))))
    let s_ε : Fin d → ℝ := fun i ↦ s (Sum.inl i)
    let S_V : Matrix (Fin d) (Fin d_γ) ℝ := Matrix.of fun i j ↦ s (Sum.inr (j, i))
    (WithLp.toLp 2 (M1 *ᵥ s_ε),
      M1 * (M5 + S_V * M6 - M3 * M5 - kronRowContract (M2 *ᵥ s_ε) M4 * M6))
  have hΦ_cont : Continuous Φ := by
    have hfst : Continuous (fun p : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ×
        EuclideanSpace ℝ κ ↦ p.1.ofLp) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin d ⊕ (Fin d_γ × Fin d) ↦ ℝ)).comp continuous_fst
    have hsnd : Continuous (fun p : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ×
        EuclideanSpace ℝ κ ↦ p.2.ofLp) :=
      (PiLp.continuous_ofLp 2 (fun _ : κ ↦ ℝ)).comp continuous_snd
    have hc_sε : Continuous (fun p : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ×
        EuclideanSpace ℝ κ ↦ fun i : Fin d ↦ p.1 (Sum.inl i)) :=
      continuous_pi fun i ↦ (continuous_apply (Sum.inl i)).comp hfst
    have hc_SV : Continuous (fun p : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ×
        EuclideanSpace ℝ κ ↦ Matrix.of fun i j ↦ p.1 (Sum.inr (j, i))) :=
      continuous_matrix fun i j ↦ (continuous_apply (Sum.inr (j, i))).comp hfst
    have hc_M1 : Continuous (fun p : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ×
        EuclideanSpace ℝ κ ↦ Matrix.of fun i j ↦ p.2 (Sum.inl (i, j))) :=
      continuous_matrix fun i j ↦ (continuous_apply (Sum.inl (i, j))).comp hsnd
    have hc_M2 : Continuous (fun p : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ×
        EuclideanSpace ℝ κ ↦ Matrix.of fun i j ↦ p.2 (Sum.inr (Sum.inl (i, j)))) :=
      continuous_matrix fun i j ↦ (continuous_apply (Sum.inr (Sum.inl (i, j)))).comp hsnd
    have hc_M3 : Continuous (fun p : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ×
        EuclideanSpace ℝ κ ↦ Matrix.of fun i j ↦ p.2 (Sum.inr (Sum.inr (Sum.inl (i, j))))) :=
      continuous_matrix fun i j ↦ (continuous_apply (Sum.inr (Sum.inr (Sum.inl (i, j))))).comp hsnd
    have hc_M4 : Continuous (fun p : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ×
        EuclideanSpace ℝ κ ↦ Matrix.of fun pq j ↦
          p.2 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (pq, j)))))) :=
      continuous_matrix fun pq j ↦
        (continuous_apply (Sum.inr (Sum.inr (Sum.inr (Sum.inl (pq, j)))))).comp hsnd
    have hc_M5 : Continuous (fun p : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ×
        EuclideanSpace ℝ κ ↦ Matrix.of fun i j ↦
          p.2 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))))) :=
      continuous_matrix fun i j ↦
        (continuous_apply (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))))).comp hsnd
    have hc_M6 : Continuous (fun p : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ×
        EuclideanSpace ℝ κ ↦ Matrix.of fun i j ↦
          p.2 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j))))))) :=
      continuous_matrix fun i j ↦
        (continuous_apply (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j))))))).comp hsnd
    have hc_u := hc_M2.matrix_mulVec hc_sε
    have hc_kr4 : Continuous (fun p : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ×
        EuclideanSpace ℝ κ ↦ kronRowContract
          ((Matrix.of fun i j ↦ p.2 (Sum.inr (Sum.inl (i, j)))) *ᵥ fun i ↦ p.1 (Sum.inl i))
          (Matrix.of fun pq j ↦ p.2 (Sum.inr (Sum.inr (Sum.inr (Sum.inl (pq, j))))))) :=
      continuous_matrix fun i j ↦ by
        change Continuous fun p ↦ ∑ q : Fin d, _ * _
        exact continuous_finsetSum _ fun q _ ↦ ((continuous_apply q).comp hc_u).mul
          (hc_M4.matrix_elem (i, q) j)
    exact Continuous.prodMk ((PiLp.continuous_toLp 2 _).comp (hc_M1.matrix_mulVec hc_sε))
      (hc_M1.matrix_mul ((((hc_M5.add (hc_SV.matrix_mul hc_M6)).sub
        (hc_M3.matrix_mul hc_M5)).sub (hc_kr4.matrix_mul hc_M6))))
  have hJoint := hUnw.continuous_comp_prodMk_of_tendsto_measure_dist_ge hΦ_cont hW_meas hW_dist
  have hLim_ident : (fun z ↦ Φ (Z_lim z, W_lim)) = fun z ↦ (Z_ε z, A_lim z) := by
    funext z; refine Prod.ext (by ext i; rfl) ?_
    have hm1 : (Matrix.of fun i j ↦ W_lim (Sum.inl (i, j))) = (CFC.sqrt Ω₀)⁻¹ := by ext _ _; rfl
    have hm2 : (Matrix.of fun i j ↦ W_lim (Sum.inr (Sum.inl (i, j)))) = Ω₀⁻¹ := by ext _ _; rfl
    have hm3 : (Matrix.of fun i j ↦ W_lim (Sum.inr (Sum.inr (Sum.inl (i, j))))) = 0 := by
      ext _ _; rfl
    have hm4 : (Matrix.of fun pq j ↦ W_lim (Sum.inr (Sum.inr (Sum.inr (Sum.inl (pq, j)))))) =
        ΛVLim := by ext _ _; rfl
    have hm5 : (Matrix.of fun i j ↦
        W_lim (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))))) =
        R_lim * svdLimDiag hd S_fin μ := by ext _ _; rfl
    have hm6 : (Matrix.of fun i j ↦
        W_lim (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j))))))) =
        T_lim * Matrix.diagonal (S_fin.indicator 1) := by ext _ _; rfl
    change (Matrix.of fun i j ↦ W_lim (Sum.inl (i, j))) * _ = A_lim z
    rw [hm1, hm2, hm3, hm4, hm5, hm6, Matrix.zero_mul, sub_zero]
    simp only [A_lim, svdLimJac_def, ω_V_res, schurResidualMatrix_def]
    congr 1; simp only [Matrix.sub_mul, Matrix.mul_assoc]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, add_sub_assoc]
  rw [hLim_ident] at hJoint
  refine hJoint.congr (fun m ↦ Filter.Eventually.of_forall fun ω ↦ ?_) Filter.EventuallyEq.rfl
  change Φ (stackedScoreSum P g gJac β₀ γ₀ (ns m) ω, W_seq m ω) =
    (WithLp.toLp 2 ((CFC.sqrt (hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω))⁻¹ *ᵥ
      ((ns m : ℝ) ^ (1 / 2 : ℝ) • empiricalMoment g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)),
      ((ns m : ℝ) ^ (1 / 2 : ℝ) • orthJacMatrix k a g gJac β₀ γ₀ (ns m) ω) *
        T_seq (ns m) * svdScaleDiag S_fin (σ_seq (ns m)))
  rcases Nat.eq_zero_or_pos (ns m) with h0 | hpos
  · have hstack0 : stackedScoreSum P g gJac β₀ γ₀ (ns m) ω = 0 := by
      ext idx; rw [h0]; change _ * ∑ t ∈ Finset.Icc 1 0, _ = 0; simp
    have hsqrt0 : (ns m : ℝ) ^ (1 / 2 : ℝ) = 0 := by rw [h0]; norm_num
    have hpi0 : piGamma (P (ns m)) gJac β₀ γ₀ (ns m) = 0 := by ext i j; simp [piGamma_def, h0]
    have hsε0 : (fun i : Fin d ↦ stackedScoreSum P g gJac β₀ γ₀ (ns m) ω (Sum.inl i)) = 0 := by
      funext i; rw [hstack0]; rfl
    have hSV0 : (Matrix.of fun i j ↦
        stackedScoreSum P g gJac β₀ γ₀ (ns m) ω (Sum.inr (j, i))) = 0 := by
      ext i j; rw [hstack0]; rfl
    have hm5_0 : (Matrix.of fun i j ↦
        (W_seq m ω) (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))))) = 0 := by
      ext i j; simp [W_seq, packW, hpi0]
    have hkr_zero : ∀ {r : ℕ} (M : Matrix (Fin d × Fin d) (Fin r) ℝ),
        kronRowContract 0 M = 0 := fun M ↦ by ext i j; simp [kronRowContract_apply]
    refine Prod.ext (by ext i; simp [Φ, h0, mulVec, dotProduct]) ?_
    simp only [Φ, hsε0, hSV0, hm5_0, mulVec_zero, hkr_zero, Matrix.zero_mul, add_zero, sub_zero,
      Matrix.mul_zero, hsqrt0, zero_smul]
  · have hg0 : (ns m : ℝ) ^ (1 / 2 : ℝ) • empiricalMoment g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω =
        fun i ↦ stackedScoreSum P g gJac β₀ γ₀ (ns m) ω (Sum.inl i) :=
      funext (empiricalMoment_smul_sqrt_eq P g gJac β₀ γ₀ hpos ω)
    have hgJ := empiricalMomentJac_smul_sqrt_eq P g gJac β₀ γ₀ hpos ω
    have hL2 := lambdaHatTwo_eq_lambdaHatZ_mul_piGamma_add_lambdaHatV P k a g gJac β₀ γ₀ (ns m) ω
    have hm1 : (Matrix.of fun i j ↦ (W_seq m ω) (Sum.inl (i, j))) =
        (CFC.sqrt (hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω))⁻¹ := by ext _ _; rfl
    have hm2 : (Matrix.of fun i j ↦ (W_seq m ω) (Sum.inr (Sum.inl (i, j)))) =
        (hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ := by ext _ _; rfl
    have hm3 : (Matrix.of fun i j ↦ (W_seq m ω) (Sum.inr (Sum.inr (Sum.inl (i, j))))) =
        kronRowContract ((hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ *ᵥ
          empiricalMoment g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)
          (lambdaHatZ k a g β₀ γ₀ (ns m) ω) := by ext _ _; rfl
    have hm4 : (Matrix.of fun pq j ↦ (W_seq m ω) (Sum.inr (Sum.inr (Sum.inr (Sum.inl (pq, j)))))) =
        lambdaHatV (P (ns m)) k a g gJac β₀ γ₀ (ns m) ω := by ext _ _; rfl
    have hm5 : (Matrix.of fun i j ↦
        (W_seq m ω) (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))))) =
        ((ns m : ℝ) ^ (1 / 2 : ℝ) • piGamma (P (ns m)) gJac β₀ γ₀ (ns m)) *
          T_seq (ns m) * svdScaleDiag S_fin (σ_seq (ns m)) := by ext _ _; rfl
    have hm6 : (Matrix.of fun i j ↦
        (W_seq m ω) (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j))))))) =
        T_seq (ns m) * svdScaleDiag S_fin (σ_seq (ns m)) := by ext _ _; rfl
    refine Prod.ext (by ext i; simp only [Φ, hm1, hg0]) ?_
    simp only [Φ, hm1, hm2, hm3, hm4, hm5, hm6]
    rw [← hg0]
    have hrhs : ((ns m : ℝ) ^ (1 / 2 : ℝ) • orthJacMatrix k a g gJac β₀ γ₀ (ns m) ω) *
        T_seq (ns m) * svdScaleDiag S_fin (σ_seq (ns m)) =
        (CFC.sqrt (hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω))⁻¹ *
          (((ns m : ℝ) ^ (1 / 2 : ℝ) •
              (empiricalMomentJac gJac β₀ (ns m) (γ₀ (ns m)) ω -
                kronRowContract ((hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ *ᵥ
                  empiricalMoment g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)
                  (lambdaHatTwo k a g gJac β₀ (ns m) (γ₀ (ns m)) ω))) *
            (T_seq (ns m) * svdScaleDiag S_fin (σ_seq (ns m)))) := by
      rw [orthJacMatrix_def, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_assoc (CFC.sqrt _)⁻¹,
        ← Matrix.mul_smul, Matrix.smul_mul]
    have hlhs :
        ((ns m : ℝ) ^ (1 / 2 : ℝ) • piGamma (P (ns m)) gJac β₀ γ₀ (ns m) * T_seq (ns m) *
          svdScaleDiag S_fin (σ_seq (ns m))) +
        (Matrix.of fun i j ↦ (stackedScoreSum P g gJac β₀ γ₀ (ns m) ω).ofLp (Sum.inr (j, i))) *
          (T_seq (ns m) * svdScaleDiag S_fin (σ_seq (ns m))) -
        kronRowContract ((hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ *ᵥ
          empiricalMoment g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)
          (lambdaHatZ k a g β₀ γ₀ (ns m) ω) *
          ((ns m : ℝ) ^ (1 / 2 : ℝ) • piGamma (P (ns m)) gJac β₀ γ₀ (ns m) * T_seq (ns m) *
            svdScaleDiag S_fin (σ_seq (ns m))) -
        kronRowContract ((hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ *ᵥ
          ((ns m : ℝ) ^ (1 / 2 : ℝ) • empiricalMoment g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω))
          (lambdaHatV (P (ns m)) k a g gJac β₀ γ₀ (ns m) ω) *
          (T_seq (ns m) * svdScaleDiag S_fin (σ_seq (ns m))) =
        (((ns m : ℝ) ^ (1 / 2 : ℝ) • piGamma (P (ns m)) gJac β₀ γ₀ (ns m)) +
          (Matrix.of fun i j ↦ (stackedScoreSum P g gJac β₀ γ₀ (ns m) ω).ofLp (Sum.inr (j, i))) -
          kronRowContract ((hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ *ᵥ
            empiricalMoment g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)
            (lambdaHatZ k a g β₀ γ₀ (ns m) ω) *
            ((ns m : ℝ) ^ (1 / 2 : ℝ) • piGamma (P (ns m)) gJac β₀ γ₀ (ns m)) -
          kronRowContract ((hacLongRunVar k a g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω)⁻¹ *ᵥ
            ((ns m : ℝ) ^ (1 / 2 : ℝ) • empiricalMoment g (ns m) (β₀ (ns m)) (γ₀ (ns m)) ω))
            (lambdaHatV (P (ns m)) k a g gJac β₀ γ₀ (ns m) ω)) *
        (T_seq (ns m) * svdScaleDiag S_fin (σ_seq (ns m))) := by
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hrhs]; congr 1; rw [hlhs]; congr 1
    have hkr_smul : ∀ (c : ℝ) (v : Fin d → ℝ) (Λ : Matrix (Fin d × Fin d) (Fin d_γ) ℝ),
        c • kronRowContract v Λ = kronRowContract (c • v) Λ := fun c v Λ ↦ by
      ext i j; simp [kronRowContract_apply, Finset.mul_sum, mul_assoc]
    have hkr_add : ∀ (v : Fin d → ℝ) (A B : Matrix (Fin d × Fin d) (Fin d_γ) ℝ),
        kronRowContract v (A + B) = kronRowContract v A + kronRowContract v B := fun v A B ↦ by
      ext i j; simp [kronRowContract_apply, mul_add, Finset.sum_add_distrib]
    have hkr_mul_pi : ∀ (v : Fin d → ℝ) (LZ : Matrix (Fin d × Fin d) (Fin d) ℝ)
        (Pmat : Matrix (Fin d) (Fin d_γ) ℝ),
        kronRowContract v (LZ * Pmat) = kronRowContract v LZ * Pmat :=
      fun v LZ Pmat ↦ by
        ext i j; simp only [kronRowContract_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [smul_sub, hgJ, hL2, hkr_add, hkr_mul_pi, smul_add, hkr_smul, Matrix.mul_smul,
      ← Matrix.mulVec_smul]
    abel

/-- Subsequence-extraction form of Lemma 3 (`lem:LemA2`): every converging subsequence `subseq`
admits a further strictly increasing subsequence `τ` and invertible `(d_γ × d_γ)` rotation/scaling
matrices `(T_k, L_k)` along which the whitened empirical score and rescaled orthogonalized Jacobian
converge jointly in distribution to `(Z_ε, A_lim)` with `Z_ε` standard Gaussian, `IndepFun Z_ε
A_lim`, and `A_lim` full column rank almost surely. -/
theorem exists_subseq_scaled_orthJacMatrix_tendstoInDistribution_fullRank [NeZero d]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ)))
    {k : ℝ → ℝ} (hk : IsStandardHACKernel k) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ)
    (subseq : ℕ → ℕ) (βLim : Fin d_β → ℝ) (γLim : Fin d_γ → ℝ)
    (ΩLim : (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ)
    (SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (hd : d_γ ≤ d) (hsub : StrictMono subseq)
    (hMeas : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      Measurable (g n t (β₀ n) (γ₀ n)) ∧ Measurable (gJac n t (β₀ n) (γ₀ n)))
    (hLp : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      (∀ i, MemLp (fun ω ↦ pseudoResidual g β₀ γ₀ n t ω i) 2 (P n)) ∧
      (∀ i j, MemLp (fun ω ↦ jacResidual (P n) gJac β₀ γ₀ n t ω i j) 2 (P n)))
    (hOmega : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hLambda : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hCLT : HoldsJointCLT P g gJac β₀ γ₀ subseq SigmaSeq SigmaLim) :
    ∃ (τ : ℕ → ℕ) (T_k L_k : ℕ → Matrix (Fin d_γ) (Fin d_γ) ℝ)
      (Z_ε : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) → EuclideanSpace ℝ (Fin d))
      (A_lim : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) → Matrix (Fin d) (Fin d_γ) ℝ),
      StrictMono τ ∧ (∀ m, IsUnit (T_k m) ∧ IsUnit (L_k m)) ∧
      HasLaw Z_ε (stdGaussian (EuclideanSpace ℝ (Fin d)))
        (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))) ∧
      IndepFun Z_ε A_lim (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))) ∧
      (∀ᵐ z ∂(stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))),
        Function.Injective (A_lim z).mulVec) ∧
      TendstoInDistribution
        (fun m ω ↦
          (WithLp.toLp 2 ((CFC.sqrt (hacLongRunVar k a g (subseq (τ m)) (β₀ (subseq (τ m)))
              (γ₀ (subseq (τ m))) ω))⁻¹ *ᵥ
            ((subseq (τ m) : ℝ) ^ (1 / 2 : ℝ) •
              empiricalMoment g (subseq (τ m)) (β₀ (subseq (τ m))) (γ₀ (subseq (τ m))) ω)),
            ((subseq (τ m) : ℝ) ^ (1 / 2 : ℝ) •
              orthJacMatrix k a g gJac β₀ γ₀ (subseq (τ m)) ω) * T_k m * L_k m))
        atTop (fun z ↦ (Z_ε z, A_lim z)) (fun m ↦ P (subseq (τ m)))
        (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)))) := by
  obtain ⟨R_seq, T_seq, σ_seq, R_lim, T_lim, s_lim, τ, hsvd, hR_lim, hT_lim, hs_mem, hτ,
    hR_conv, hT_conv, hs_conv⟩ :=
    exists_svd_stabilized_subseq (fun n ↦ (n : ℝ) ^ (1 / 2 : ℝ) • piGamma (P n) gJac β₀ γ₀ n)
      hd subseq
  obtain ⟨hUnits, hZε, hind, hinj, hconv⟩ :=
    scaled_orthJacMatrix_tendstoInDistribution_fullRank P Θ hk a g gJac β₀ γ₀ subseq βLim γLim
      ΩLim ΛVLim SigmaSeq SigmaLim hd hsub hMeas hLp hOmega hLambda hCLT hsvd hR_lim hT_lim hs_mem
      hτ hR_conv hT_conv hs_conv
  exact ⟨τ, fun m ↦ T_seq (subseq (τ m)),
    fun m ↦ svdScaleDiag {j | s_lim j < 1} (σ_seq (subseq (τ m))), _, _, hτ, hUnits, hZε, hind,
    hinj, hconv⟩

end SubsequenceSVDScaling

end Papers.arxiv_2507_01167
