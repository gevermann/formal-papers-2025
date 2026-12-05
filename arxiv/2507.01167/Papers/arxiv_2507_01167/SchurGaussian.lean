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

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Papers.arxiv_2507_01167.Defs
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Block Covariance Consistency and Gaussian Schur-Complement Independence

Identifies the limiting score-score covariance block `\Sigma_\varepsilon = \Omega_0` and
cross-covariance block `\Sigma_{\varepsilon V}` with `\Lambda_{V,0}` along converging subsequences,
and establishes joint Gaussianity, independence, and positive-definite covariance
`\Sigma_{V.\varepsilon}` of the Schur-complement residualized Jacobian `\omega_{V.\varepsilon}`
(`lem:LemA2`, Appendix B.5 of `arXiv:2507.01167v1`, under standard Lean axioms).

## Main declarations

* `sigmaSeq_inl_inl_eq_popLongRunVar`, `sigmaLim_inl_inl_eq_omegaLim`,
  `sigmaLim_inl_inr_eq_lambdaVLim`: identification of `\Sigma_\varepsilon = \Omega_0` and
  `\Sigma_{\varepsilon V}` with `\Lambda_{V,0}`.
* `schurResidualMatrix`, `schurComplementCov`, `schurComplementCov_posDef`,
  `covariance_score_schurResidual_eq_zero`, `indepFun_score_schurResidual_and_hasLaw`:
  Gaussian Schur-complement residualization `\omega_{V.\varepsilon}`, independence from
  `\omega_\varepsilon`, and positive-definite covariance `\Sigma_{V.\varepsilon}`.

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex` (`arXiv:2507.01167v1`):
  * Appendix B.5, `lem:LemA2`, `eq:Sig_part`, `eq:E_veps_omegaVeps`, `eq:omega_e_omega_V.e_corr`
    (L1797–1956): `sigmaLim_inl_inl_eq_omegaLim`, `sigmaLim_inl_inr_eq_lambdaVLim`,
    `schurResidualMatrix`, `schurComplementCov`, `schurComplementCov_posDef`,
    `covariance_score_schurResidual_eq_zero`, `indepFun_score_schurResidual_and_hasLaw`.

-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

section BlockCovarianceAndSchur

variable {Ω : Type*} [MeasurableSpace Ω] {d d_β d_γ : ℕ}

private lemma rpow_neg_half_mul_self {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) = (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [← Real.rpow_add hn_pos]
  norm_num
  exact Real.rpow_neg_one (n : ℝ)

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) {μ : Measure Ω}
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hsum, integral_add hfa (integrable_finsetSum s hfs), Finset.sum_insert ha, ih hfs]

/-- Under second-moment `L²` integrability of the pseudo-residuals, the `(Sum.inl, Sum.inl)`
score block of any covariance matrix matching the second moment of `stackedScoreSum` equals
`popLongRunVar`. -/
theorem sigmaSeq_inl_inl_eq_popLongRunVar
    (P : ℕ → Measure Ω)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ)
    (SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    {n : ℕ} (hn : 1 ≤ n)
    (hLp : ∀ t ∈ Finset.Icc 1 n, ∀ i, MemLp (fun ω ↦ pseudoResidual g β₀ γ₀ n t ω i) 2 (P n))
    (hS : ∀ idx₁ idx₂, SigmaSeq n idx₁ idx₂ =
      ∫ ω, stackedScoreSum P g gJac β₀ γ₀ n ω idx₁ *
        stackedScoreSum P g gJac β₀ γ₀ n ω idx₂ ∂P n) :
    (SigmaSeq n).submatrix Sum.inl Sum.inl = popLongRunVar (P n) g n (β₀ n) (γ₀ n) := by
  ext i j
  rw [Matrix.submatrix_apply, hS (Sum.inl i) (Sum.inl j), popLongRunVar_apply]
  have hprod : (fun ω ↦ stackedScoreSum P g gJac β₀ γ₀ n ω (Sum.inl i) *
      stackedScoreSum P g gJac β₀ γ₀ n ω (Sum.inl j)) =
      fun ω ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
        pseudoResidual g β₀ γ₀ n t ω i * pseudoResidual g β₀ γ₀ n s ω j := by
    funext ω
    change ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, pseudoResidual g β₀ γ₀ n t ω i) *
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ s ∈ Finset.Icc 1 n, pseudoResidual g β₀ γ₀ n s ω j) = _
    rw [mul_mul_mul_comm, rpow_neg_half_mul_self hn, Finset.sum_mul_sum]
  rw [hprod, integral_const_mul, integral_finset_sum_real]
  · congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hsum_int : (∫ ω, ∑ s ∈ Finset.Icc 1 n, pseudoResidual g β₀ γ₀ n t ω i *
          pseudoResidual g β₀ γ₀ n s ω j ∂P n) =
        ∑ s ∈ Finset.Icc 1 n, ∫ ω, pseudoResidual g β₀ γ₀ n t ω i *
          pseudoResidual g β₀ γ₀ n s ω j ∂P n :=
      integral_finset_sum_real _ fun s hs ↦ (hLp t ht i).integrable_mul (hLp s hs j)
    rw [hsum_int]
    exact Finset.sum_congr rfl fun s _ ↦ by simp only [pseudoResidual_def]
  · exact fun t ht ↦ integrable_finsetSum _ fun s hs ↦ (hLp t ht i).integrable_mul (hLp s hs j)

/-- Along a strictly increasing subsequence satisfying `HoldsOmegaConv` and `HoldsJointCLT`,
the limiting score covariance block `SigmaLim.submatrix Sum.inl Sum.inl` equals
`ΩLim βLim γLim`. -/
theorem sigmaLim_inl_inl_eq_omegaLim [NeZero d]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ))) (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ)
    (subseq : ℕ → ℕ) (βLim : Fin d_β → ℝ) (γLim : Fin d_γ → ℝ)
    (ΩLim : (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (hsub : StrictMono subseq)
    (hLp : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      (∀ i, MemLp (fun ω ↦ pseudoResidual g β₀ γ₀ n t ω i) 2 (P n)) ∧
      (∀ i j, MemLp (fun ω ↦ jacResidual (P n) gJac β₀ γ₀ n t ω i j) 2 (P n)))
    (hOmega : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hCLT : HoldsJointCLT P g gJac β₀ γ₀ subseq SigmaSeq SigmaLim) :
    SigmaLim.submatrix Sum.inl Sum.inl = ΩLim βLim γLim := by
  obtain ⟨_, _, _, _, hPopConv, _, _⟩ := hOmega
  obtain ⟨_, _, hS_mom, _, hSigConv, _⟩ := hCLT
  have hSubConv : Tendsto (fun m ↦ (SigmaSeq (subseq m)).submatrix Sum.inl Sum.inl) atTop
      (𝓝 (SigmaLim.submatrix Sum.inl Sum.inl)) :=
    ((continuous_matrix fun i j ↦
      continuous_id.matrix_elem (Sum.inl i) (Sum.inl j)).continuousAt.tendsto).comp hSigConv
  have hev : (fun m ↦ (SigmaSeq (subseq m)).submatrix Sum.inl Sum.inl) =ᶠ[atTop]
      fun m ↦ popLongRunVar (P (subseq m)) g (subseq m) (β₀ (subseq m)) (γ₀ (subseq m)) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hn : 1 ≤ subseq m := le_trans hm (hsub.id_le m)
    obtain ⟨_, _, hSm⟩ := hS_mom (subseq m) hn
    exact sigmaSeq_inl_inl_eq_popLongRunVar P g gJac β₀ γ₀ SigmaSeq hn
      (fun t ht i ↦ (hLp (subseq m) t hn ht).1 i) hSm
  exact tendsto_nhds_unique hSubConv (hPopConv.congr' hev.symm)

/-- Along a strictly increasing subsequence satisfying `HoldsLambdaConv` and `HoldsJointCLT`,
the `(Sum.inl q, Sum.inr (j, p))` cross-covariance entry of `SigmaLim` equals
`ΛVLim (p, q) j`. -/
theorem sigmaLim_inl_inr_eq_lambdaVLim [NeZero d]
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (k : ℝ → ℝ) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ)
    (subseq : ℕ → ℕ) (ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ)
    (SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (hsub : StrictMono subseq)
    (hLp : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      (∀ i, MemLp (fun ω ↦ pseudoResidual g β₀ γ₀ n t ω i) 2 (P n)) ∧
      (∀ i j, MemLp (fun ω ↦ jacResidual (P n) gJac β₀ γ₀ n t ω i j) 2 (P n)))
    (hLambda : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hCLT : HoldsJointCLT P g gJac β₀ γ₀ subseq SigmaSeq SigmaLim)
    (p q : Fin d) (j : Fin d_γ) :
    SigmaLim (Sum.inl q) (Sum.inr (j, p)) = ΛVLim (p, q) j := by
  obtain ⟨_, _, hLamExp⟩ := hLambda
  obtain ⟨_, _, hS_mom, _, hSigConv, _⟩ := hCLT
  have h1 : Tendsto (fun m ↦ SigmaSeq (subseq m) (Sum.inl q) (Sum.inr (j, p))) atTop
      (𝓝 (SigmaLim (Sum.inl q) (Sum.inr (j, p)))) :=
    (continuous_apply_apply (Sum.inl q) (Sum.inr (j, p))).continuousAt.tendsto.comp hSigConv
  have h2 : Tendsto (fun m ↦ ((subseq m : ℝ))⁻¹ *
      ∑ t ∈ Finset.Icc 1 (subseq m), ∑ s ∈ Finset.Icc 1 (subseq m),
        ∫ ω, jacResidual (P (subseq m)) gJac β₀ γ₀ (subseq m) s ω p j *
          pseudoResidual g β₀ γ₀ (subseq m) t ω q ∂P (subseq m))
      atTop (𝓝 (ΛVLim (p, q) j)) :=
    (continuous_apply_apply (p, q) j).continuousAt.tendsto.comp hLamExp
  have hev : (fun m ↦ SigmaSeq (subseq m) (Sum.inl q) (Sum.inr (j, p))) =ᶠ[atTop]
      fun m ↦ ((subseq m : ℝ))⁻¹ *
        ∑ t ∈ Finset.Icc 1 (subseq m), ∑ s ∈ Finset.Icc 1 (subseq m),
          ∫ ω, jacResidual (P (subseq m)) gJac β₀ γ₀ (subseq m) s ω p j *
            pseudoResidual g β₀ γ₀ (subseq m) t ω q ∂P (subseq m) := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    set n := subseq m
    have hn : 1 ≤ n := le_trans hm (hsub.id_le m)
    obtain ⟨_, _, hSn⟩ := hS_mom n hn
    rw [hSn (Sum.inl q) (Sum.inr (j, p))]
    have hprod : (fun ω ↦ stackedScoreSum P g gJac β₀ γ₀ n ω (Sum.inl q) *
        stackedScoreSum P g gJac β₀ γ₀ n ω (Sum.inr (j, p))) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
          jacResidual (P n) gJac β₀ γ₀ n s ω p j * pseudoResidual g β₀ γ₀ n t ω q := by
      funext ω
      change ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, pseudoResidual g β₀ γ₀ n t ω q) *
          ((n : ℝ) ^ (-(1 / 2 : ℝ)) *
            ∑ s ∈ Finset.Icc 1 n, jacResidual (P n) gJac β₀ γ₀ n s ω p j) = _
      rw [mul_mul_mul_comm, rpow_neg_half_mul_self hn, Finset.sum_mul_sum]
      exact congrArg ((n : ℝ)⁻¹ * ·)
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
    rw [hprod, integral_const_mul, integral_finset_sum_real]
    · exact congrArg ((n : ℝ)⁻¹ * ·) <| Finset.sum_congr rfl fun t ht ↦
        integral_finset_sum_real _ fun s hs ↦
          ((hLp n s hn hs).2 p j).integrable_mul ((hLp n t hn ht).1 q)
    · exact fun t ht ↦ integrable_finsetSum _ fun s hs ↦
        ((hLp n s hn hs).2 p j).integrable_mul ((hLp n t hn ht).1 q)
  exact tendsto_nhds_unique h1 (h2.congr' hev.symm)

/-- Residualized Gaussian Jacobian matrix `\omega_{V.\varepsilon} = \omega_V -
(I_d \otimes \omega_\varepsilon' \Sigma_\varepsilon^{-1}) \Lambda_{V,0}` obtained by projecting out
`\omega_\varepsilon`. -/
def schurResidualMatrix (Sigma_ε : Matrix (Fin d) (Fin d) ℝ)
    (ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ)
    (ω_ε : Fin d → ℝ) (ω_V : Matrix (Fin d) (Fin d_γ) ℝ) : Matrix (Fin d) (Fin d_γ) ℝ :=
  ω_V - kronRowContract (Sigma_ε⁻¹ *ᵥ ω_ε) ΛVLim

theorem schurResidualMatrix_def (Sigma_ε : Matrix (Fin d) (Fin d) ℝ)
    (ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ)
    (ω_ε : Fin d → ℝ) (ω_V : Matrix (Fin d) (Fin d_γ) ℝ) :
    schurResidualMatrix Sigma_ε ΛVLim ω_ε ω_V =
      ω_V - kronRowContract (Sigma_ε⁻¹ *ᵥ ω_ε) ΛVLim := by
  rfl

@[simp]
theorem schurResidualMatrix_apply (Sigma_ε : Matrix (Fin d) (Fin d) ℝ)
    (ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ)
    (ω_ε : Fin d → ℝ) (ω_V : Matrix (Fin d) (Fin d_γ) ℝ) (i : Fin d) (j : Fin d_γ) :
    schurResidualMatrix Sigma_ε ΛVLim ω_ε ω_V i j =
      ω_V i j - ∑ q : Fin d, (Sigma_ε⁻¹ *ᵥ ω_ε) q * ΛVLim (i, q) j := by
  rfl

/-- Schur-complement covariance matrix `\Sigma_{V.\varepsilon} = \Sigma_V - \Sigma_{V\varepsilon}
\Sigma_\varepsilon^{-1} \Sigma_{\varepsilon V}` of `\mathrm{vec}(\omega_{V.\varepsilon})`. -/
def schurComplementCov
    (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ) :
    Matrix (Fin d_γ × Fin d) (Fin d_γ × Fin d) ℝ :=
  SigmaLim.submatrix Sum.inr Sum.inr -
    SigmaLim.submatrix Sum.inr Sum.inl * (SigmaLim.submatrix Sum.inl Sum.inl)⁻¹ *
      SigmaLim.submatrix Sum.inl Sum.inr

theorem schurComplementCov_def
    (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ) :
    schurComplementCov SigmaLim =
      SigmaLim.submatrix Sum.inr Sum.inr -
        SigmaLim.submatrix Sum.inr Sum.inl * (SigmaLim.submatrix Sum.inl Sum.inl)⁻¹ *
          SigmaLim.submatrix Sum.inl Sum.inr := by
  rfl

private def schurElimMatrix
    (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ) :
    Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ :=
  Matrix.fromBlocks 1 0
    (-(SigmaLim.submatrix Sum.inr Sum.inl * (SigmaLim.submatrix Sum.inl Sum.inl)⁻¹)) 1

private lemma schurElimMatrix_conj_eq
    {SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ}
    (hSymm : SigmaLim.IsHermitian)
    (hInv : SigmaLim.submatrix Sum.inl Sum.inl * (SigmaLim.submatrix Sum.inl Sum.inl)⁻¹ = 1) :
    schurElimMatrix SigmaLim * SigmaLim * (schurElimMatrix SigmaLim)ᵀ =
      Matrix.fromBlocks (SigmaLim.submatrix Sum.inl Sum.inl) 0 0
        (schurComplementCov SigmaLim) := by
  let A := SigmaLim.submatrix Sum.inl Sum.inl
  let B := SigmaLim.submatrix Sum.inl Sum.inr
  let C := SigmaLim.submatrix Sum.inr Sum.inl
  let D := SigmaLim.submatrix Sum.inr Sum.inr
  have hSig : SigmaLim = Matrix.fromBlocks A B C D := (Matrix.fromBlocks_toBlocks SigmaLim).symm
  have hA_symm : Aᵀ = A := by
    ext i j; simpa [A] using congrArg (fun M ↦ M (Sum.inl i) (Sum.inl j)) hSymm.eq
  have hCB : Cᵀ = B := by
    ext i jp; simpa [B, C] using congrArg (fun M ↦ M (Sum.inl i) (Sum.inr jp)) hSymm.eq
  have hLT : (schurElimMatrix SigmaLim)ᵀ = Matrix.fromBlocks 1 (-(A⁻¹ * B)) 0 1 := by
    rw [schurElimMatrix, Matrix.fromBlocks_transpose, transpose_one, transpose_zero,
      Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hA_symm, hCB,
      transpose_one]
  have hInv' : A⁻¹ * A = 1 := mul_eq_one_comm.mp hInv
  rw [hLT]
  change Matrix.fromBlocks 1 0 (-(C * A⁻¹)) 1 * SigmaLim * Matrix.fromBlocks 1 (-(A⁻¹ * B)) 0 1 = _
  conv_lhs => arg 1; arg 2; rw [hSig]
  calc (Matrix.fromBlocks 1 0 (-(C * A⁻¹)) 1 * Matrix.fromBlocks A B C D) *
          Matrix.fromBlocks 1 (-(A⁻¹ * B)) 0 1
      = Matrix.fromBlocks A B (-(C * A⁻¹ * A) + C) (-(C * A⁻¹ * B) + D) *
          Matrix.fromBlocks 1 (-(A⁻¹ * B)) 0 1 := by
        simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc]
    _ = Matrix.fromBlocks A B 0 (D - C * A⁻¹ * B) * Matrix.fromBlocks 1 (-(A⁻¹ * B)) 0 1 := by
        rw [Matrix.mul_assoc C A⁻¹ A, hInv', Matrix.mul_one, neg_add_cancel, neg_add_eq_sub]
    _ = Matrix.fromBlocks A (-(A * (A⁻¹ * B)) + B) 0 (D - C * A⁻¹ * B) := by
        simp [Matrix.fromBlocks_multiply, Matrix.mul_assoc]
    _ = Matrix.fromBlocks A 0 0 (schurComplementCov SigmaLim) := by
        rw [← Matrix.mul_assoc A A⁻¹ B, hInv, Matrix.one_mul, neg_add_cancel,
          schurComplementCov_def]

private lemma posDef_conj_of_mulVec_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {L : Matrix κ ι ℝ} (hL : Function.Injective Lᵀ.mulVec) :
    (L * S * Lᵀ).PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
      transpose_transpose, ← conjTranspose_eq_transpose_of_trivial S, hS.isHermitian.eq,
      Matrix.mul_assoc]
  · have hLx : Lᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx (hL (h0.trans (mulVec_zero Lᵀ).symm))
    rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simpa only [star_trivial, transpose_transpose] using hS.dotProduct_mulVec_pos hLx

/-- When `SigmaLim` is positive definite, the Schur-complement covariance matrix
`schurComplementCov SigmaLim` is positive definite. -/
theorem schurComplementCov_posDef
    {SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ}
    (hSig : SigmaLim.PosDef) : (schurComplementCov SigmaLim).PosDef := by
  have hA : (SigmaLim.submatrix Sum.inl Sum.inl).PosDef := hSig.submatrix Sum.inl_injective
  have hInv : SigmaLim.submatrix Sum.inl Sum.inl *
      (SigmaLim.submatrix Sum.inl Sum.inl)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit
  have hinj : Function.Injective (schurElimMatrix SigmaLim)ᵀ.mulVec := by
    intro u v huv
    let R_inv := Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) 0
      (SigmaLim.submatrix Sum.inr Sum.inl * (SigmaLim.submatrix Sum.inl Sum.inl)⁻¹)
      (1 : Matrix (Fin d_γ × Fin d) (Fin d_γ × Fin d) ℝ)
    have hmul : R_invᵀ * (schurElimMatrix SigmaLim)ᵀ = 1 := by
      rw [← Matrix.transpose_mul]
      have hprod : schurElimMatrix SigmaLim * R_inv = 1 := by
        simp [schurElimMatrix, R_inv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
      rw [hprod, transpose_one]
    simpa only [mulVec_mulVec, hmul, one_mulVec] using congrArg R_invᵀ.mulVec huv
  have hPos := posDef_conj_of_mulVec_injective hSig hinj
  rw [schurElimMatrix_conj_eq hSig.isHermitian hInv] at hPos
  exact hPos.submatrix Sum.inr_injective

private lemma schurElimMatrix_toEuclideanLin_apply
    {SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ}
    {ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ} (hSymm : SigmaLim.IsHermitian)
    (hCross : ∀ p q j, SigmaLim (Sum.inl q) (Sum.inr (j, p)) = ΛVLim (p, q) j)
    (z : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d))) :
    (schurElimMatrix SigmaLim).toEuclideanLin z =
      WithLp.toLp 2 fun idx ↦ match idx with
        | Sum.inl i => z (Sum.inl i)
        | Sum.inr jp =>
            (schurResidualMatrix (SigmaLim.submatrix Sum.inl Sum.inl) ΛVLim
              (fun i ↦ z (Sum.inl i)) (Matrix.of fun p j ↦ z (Sum.inr (j, p)))).vec jp := by
  ext idx
  have happ := congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) (schurElimMatrix SigmaLim) z) idx
  rcases idx with i | ⟨j, p⟩
  · rw [happ]; simp [schurElimMatrix, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  · rw [happ, Matrix.toLin'_apply]
    simp only [schurElimMatrix, mulVec, dotProduct, Matrix.vec, schurResidualMatrix_apply,
      Matrix.of_apply, sub_eq_add_neg, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.mul_apply, Matrix.submatrix_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
    rw [add_comm]; congr 2; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hsr : SigmaLim (Sum.inr (j, p)) (Sum.inl r) = ΛVLim (p, r) j := by
      simpa [conjTranspose_eq_transpose_of_trivial, hCross p r j] using
        congrArg (fun M ↦ M (Sum.inl r) (Sum.inr (j, p))) hSymm.eq
    rw [hsr]; ring

private lemma hasLaw_stacked_schurResidual {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ}
    {ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ} (hSig : SigmaLim.PosDef)
    (hCross : ∀ p q j, SigmaLim (Sum.inl q) (Sum.inr (j, p)) = ΛVLim (p, q) j)
    {Z : Ω' → EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d))}
    (hZ : HasLaw Z (multivariateGaussian 0 SigmaLim) P') :
    HasLaw (fun ω' ↦ WithLp.toLp 2 fun idx ↦ match idx with
        | Sum.inl i => Z ω' (Sum.inl i)
        | Sum.inr jp =>
            (schurResidualMatrix (SigmaLim.submatrix Sum.inl Sum.inl) ΛVLim
              (fun i ↦ Z ω' (Sum.inl i))
              (Matrix.of fun p j ↦ Z ω' (Sum.inr (j, p)))) jp.2 jp.1)
      (multivariateGaussian 0 (Matrix.fromBlocks (SigmaLim.submatrix Sum.inl Sum.inl) 0 0
        (schurComplementCov SigmaLim))) P' := by
  have hA : (SigmaLim.submatrix Sum.inl Sum.inl).PosDef := hSig.submatrix Sum.inl_injective
  have hInv : SigmaLim.submatrix Sum.inl Sum.inl *
      (SigmaLim.submatrix Sum.inl Sum.inl)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit
  have hfun : (fun ω' ↦ WithLp.toLp 2 fun idx ↦ match idx with
      | Sum.inl i => Z ω' (Sum.inl i)
      | Sum.inr jp =>
          (schurResidualMatrix (SigmaLim.submatrix Sum.inl Sum.inl) ΛVLim
            (fun i ↦ Z ω' (Sum.inl i)) (Matrix.of fun p j ↦ Z ω' (Sum.inr (j, p)))) jp.2 jp.1) =
      (fun z ↦ (schurElimMatrix SigmaLim).toEuclideanLin z + 0) ∘ Z := by
    funext ω'; rw [Function.comp_apply, add_zero,
      schurElimMatrix_toEuclideanLin_apply hSig.isHermitian hCross]; rfl
  rw [hfun]
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ↦
      (schurElimMatrix SigmaLim).toEuclideanLin z + 0) :=
    ((schurElimMatrix SigmaLim).toEuclideanLin.toContinuousLinearMap.continuous.add
      continuous_const).measurable
  refine ⟨hmeas.comp_aemeasurable hZ.aemeasurable, ?_⟩
  change Measure.map ((fun z ↦ (schurElimMatrix SigmaLim).toEuclideanLin z + 0) ∘ Z) P' = _
  rw [← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hZ.aemeasurable, hZ.map_eq,
    TauCeti.Probability.map_affine_multivariateGaussian 0 hSig.posSemidef, map_zero, add_zero,
    schurElimMatrix_conj_eq hSig.isHermitian hInv]

/-- Under joint Gaussianity `(ω_ε, vec(ω_V)) ~ N(0, SigmaLim)` and cross-covariance identity
`SigmaLim (Sum.inl q) (Sum.inr (j, p)) = ΛVLim (p, q) j`, every entry of `\omega_\varepsilon` has
zero covariance with every entry of the Schur-residualized matrix `\omega_{V.\varepsilon}`. -/
theorem covariance_score_schurResidual_eq_zero {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'}
    {SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ}
    {ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ}
    (hSig : SigmaLim.PosDef)
    (hCross : ∀ p q j, SigmaLim (Sum.inl q) (Sum.inr (j, p)) = ΛVLim (p, q) j)
    {Z : Ω' → EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d))}
    (hZ : HasLaw Z (multivariateGaussian 0 SigmaLim) P')
    (i p : Fin d) (j : Fin d_γ) :
    cov[fun ω' ↦ Z ω' (Sum.inl i),
      fun ω' ↦ schurResidualMatrix (SigmaLim.submatrix Sum.inl Sum.inl) ΛVLim
        (fun q ↦ Z ω' (Sum.inl q)) (Matrix.of fun r l ↦ Z ω' (Sum.inr (l, r))) p j; P'] = 0 := by
  have hLaw := hasLaw_stacked_schurResidual hSig hCross hZ
  have hS_psd : (Matrix.fromBlocks (SigmaLim.submatrix Sum.inl Sum.inl) 0 0
      (schurComplementCov SigmaLim)).PosSemidef :=
    Matrix.posSemidef_fromBlocks_zero_iff.mpr
      ⟨(hSig.submatrix Sum.inl_injective).posSemidef, (schurComplementCov_posDef hSig).posSemidef⟩
  have hcov_map := covariance_map (μ := P')
    (X := fun w : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ↦ w (Sum.inl i))
    (Y := fun w : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ↦ w (Sum.inr (j, p)))
    (by fun_prop) (by fun_prop) hLaw.aemeasurable
  rw [hLaw.map_eq, covariance_eval_multivariateGaussian hS_psd (Sum.inl i) (Sum.inr (j, p))]
    at hcov_map
  exact hcov_map.symm

/-- Under joint Gaussianity `(ω_ε, vec(ω_V)) ~ N(0, SigmaLim)`, the score component
`\omega_\varepsilon` and the Schur-residualized Jacobian `\omega_{V.\varepsilon}` are jointly
Gaussian and independent, `\omega_\varepsilon` has law `N(0, \Sigma_\varepsilon)`, and
`\mathrm{vec}(\omega_{V.\varepsilon})` has law `N(0, \Sigma_{V.\varepsilon})` with
`\Sigma_{V.\varepsilon}` positive definite. -/
theorem indepFun_score_schurResidual_and_hasLaw {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ}
    {ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ}
    (hSig : SigmaLim.PosDef)
    (hCross : ∀ p q j, SigmaLim (Sum.inl q) (Sum.inr (j, p)) = ΛVLim (p, q) j)
    {Z : Ω' → EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d))}
    (hZ : HasLaw Z (multivariateGaussian 0 SigmaLim) P') :
    let ω_ε : Ω' → EuclideanSpace ℝ (Fin d) := fun ω' ↦ WithLp.toLp 2 fun i ↦ Z ω' (Sum.inl i)
    let ω_V_res : Ω' → Matrix (Fin d) (Fin d_γ) ℝ :=
      fun ω' ↦ schurResidualMatrix (SigmaLim.submatrix Sum.inl Sum.inl) ΛVLim
        (fun i ↦ Z ω' (Sum.inl i)) (Matrix.of fun p j ↦ Z ω' (Sum.inr (j, p)))
    HasGaussianLaw (fun ω' ↦ (ω_ε ω', WithLp.toLp 2 (ω_V_res ω').vec)) P' ∧
      IndepFun ω_ε ω_V_res P' ∧
      HasLaw ω_ε (multivariateGaussian 0 (SigmaLim.submatrix Sum.inl Sum.inl)) P' ∧
      HasLaw (fun ω' ↦ WithLp.toLp 2 (ω_V_res ω').vec)
        (multivariateGaussian 0 (schurComplementCov SigmaLim)) P' ∧
      (schurComplementCov SigmaLim).PosDef := by
  intro ω_ε ω_V_res
  let W : Ω' → EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) :=
    fun ω' ↦ WithLp.toLp 2 fun idx ↦ match idx with
      | Sum.inl i => Z ω' (Sum.inl i)
      | Sum.inr jp => ω_V_res ω' jp.2 jp.1
  let S_blk := Matrix.fromBlocks (SigmaLim.submatrix Sum.inl Sum.inl) 0 0
    (schurComplementCov SigmaLim)
  have hLaw : HasLaw W (multivariateGaussian 0 S_blk) P' :=
    hasLaw_stacked_schurResidual hSig hCross hZ
  have hD_pos : (schurComplementCov SigmaLim).PosDef := schurComplementCov_posDef hSig
  have hS_psd : S_blk.PosSemidef :=
    Matrix.posSemidef_fromBlocks_zero_iff.mpr
      ⟨(hSig.submatrix Sum.inl_injective).posSemidef, hD_pos.posSemidef⟩
  have hW_gauss : HasGaussianLaw W P' := ⟨hLaw.aemeasurable, by rw [hLaw.map_eq]; infer_instance⟩
  have hPair_gauss : HasGaussianLaw (fun ω' ↦ (ω_ε ω', WithLp.toLp 2 (ω_V_res ω').vec)) P' := by
    have hcomp : (fun ω' ↦ (ω_ε ω', WithLp.toLp 2 (ω_V_res ω').vec)) =
        (EuclideanSpace.sumEquivProd : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ≃L[ℝ]
          EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d_γ × Fin d)).toContinuousLinearMap ∘
          W :=
      funext fun _ ↦ Prod.ext (by ext _; rfl) (by ext _; rfl)
    rw [hcomp]
    exact hW_gauss.map _
  have hind_W : IndepFun ω_ε (fun ω' ↦ WithLp.toLp 2 (ω_V_res ω').vec) P' := by
    have hind_c :=
      (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0 hS_psd).mpr rfl
    have hmap_prod := (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hind_c
    rw [← hLaw.map_eq,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) hLaw.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) hLaw.aemeasurable,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop) hLaw.aemeasurable] at hmap_prod
    have h1 : (fun x : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ↦
        (EuclideanSpace.sumEquivProd x).1) ∘ W = ω_ε := by ext _ _; rfl
    have h2 : (fun x : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ↦
        (EuclideanSpace.sumEquivProd x).2) ∘ W = fun ω' ↦ WithLp.toLp 2 (ω_V_res ω').vec := by
      ext _ ⟨_, _⟩; rfl
    have h12 : (fun x ↦ ((EuclideanSpace.sumEquivProd x).1,
        (EuclideanSpace.sumEquivProd x).2)) ∘ W =
        fun ω' ↦ (ω_ε ω', WithLp.toLp 2 (ω_V_res ω').vec) := by
      funext ω'; exact Prod.ext (congrFun h1 ω') (congrFun h2 ω')
    rw [h1, h2, h12] at hmap_prod
    have hp1 : AEMeasurable ω_ε P' := h1 ▸ ((by fun_prop : Measurable fun x :
        EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ↦
        (EuclideanSpace.sumEquivProd x).1).comp_aemeasurable hLaw.aemeasurable)
    have hp2 : AEMeasurable (fun ω' ↦ WithLp.toLp 2 (ω_V_res ω').vec) P' := h2 ▸
      ((by fun_prop : Measurable fun x :
        EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) ↦
        (EuclideanSpace.sumEquivProd x).2).comp_aemeasurable hLaw.aemeasurable)
    exact (indepFun_iff_map_prod_eq_prod_map_map hp1 hp2).mpr hmap_prod
  have hLaw_ε : HasLaw ω_ε (multivariateGaussian 0 (SigmaLim.submatrix Sum.inl Sum.inl)) P' := by
    let p₁ : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ WithLp.toLp 2 fun i ↦ x (Sum.inl i)
    have hωε_eq : p₁ ∘ W = ω_ε := by ext _ _; rfl
    rw [← hωε_eq]
    refine ⟨(by fun_prop : Measurable p₁).comp_aemeasurable hLaw.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hLaw.aemeasurable, hLaw.map_eq,
      TauCeti.Probability.map_comp_multivariateGaussian 0 hS_psd Sum.inl]
    congr 1
  have hLaw_V : HasLaw (fun ω' ↦ WithLp.toLp 2 (ω_V_res ω').vec)
      (multivariateGaussian 0 (schurComplementCov SigmaLim)) P' := by
    let p₂ : EuclideanSpace ℝ (Fin d ⊕ (Fin d_γ × Fin d)) → EuclideanSpace ℝ (Fin d_γ × Fin d) :=
      fun x ↦ WithLp.toLp 2 fun jp ↦ x (Sum.inr jp)
    have hV_vec_eq : p₂ ∘ W = fun ω' ↦ WithLp.toLp 2 (ω_V_res ω').vec := by ext _ ⟨_, _⟩; rfl
    rw [← hV_vec_eq]
    refine ⟨(by fun_prop : Measurable p₂).comp_aemeasurable hLaw.aemeasurable, ?_⟩
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hLaw.aemeasurable, hLaw.map_eq,
      TauCeti.Probability.map_comp_multivariateGaussian 0 hS_psd Sum.inr]
    congr 1
  have hV_eq : ω_V_res = (fun x : EuclideanSpace ℝ (Fin d_γ × Fin d) ↦
      Matrix.of fun i j ↦ x (j, i)) ∘ (fun ω' ↦ WithLp.toLp 2 (ω_V_res ω').vec) := by
    ext _ _ _; rfl
  have hV_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d_γ × Fin d) ↦
      Matrix.of fun i j ↦ x (j, i)) := by
    rw [Matrix.measurable_iff]; intro i j; fun_prop
  exact ⟨hPair_gauss, hV_eq ▸ hind_W.comp measurable_id hV_meas, hLaw_ε, hLaw_V, hD_pos⟩

end BlockCovarianceAndSchur

end Papers.arxiv_2507_01167
