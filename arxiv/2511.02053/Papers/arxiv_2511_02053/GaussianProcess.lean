module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Charles Kulick, Sui Tang,
   "Data-driven Learning of Interaction Laws in Multispecies Particle Systems with Gaussian
   Processes: Convergence Theory and Applications", arXiv:2511.02053 (v1),
   https://arxiv.org/abs/2511.02053. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02053.ModelSetup
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.Deriv.Inv

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Gaussian Process Regression and Marginal Likelihood for Interaction Kernels

Formalizes Section 3 and Appendix C Lemma C.1 of Jinchao Feng, Charles Kulick, and Sui Tang
(`arXiv:2511.02053v1`), under standard Lean axioms.

## Main declarations

* `forceCovBlock`, `datasetForceCov`, `datasetNoisyCov`, `forceKernelCrossCov`,
  `jointKernelForceCov`: prior, dataset, noisy, cross, and joint GP covariance matrices with RKHS
  positive semidefiniteness and strict positive definiteness.
* `hasLaw_fst_jointGaussian`, `condDistrib_jointGaussian_of_posDef`,
  `jointGaussian_marginal_and_condDistrib_of_posDef`, `gpPosteriorMean`, `gpPosteriorVar`,
  `condDistrib_gpKernelValue`: Gaussian marginal/conditional laws and GP posterior mean/variance.
* `negLogMarginalLikelihood`, `gpNegLogMarginalLikelihood`, `hasDerivAt_log_det_linearCovFamily`,
  `hasDerivAt_neg_negLogMarginalLikelihood_linearCovFamily`,
  `hasDerivAt_neg_negLogMarginalLikelihood_of_hasDerivAt`,
  `hasDerivAt_neg_gpNegLogMarginalLikelihood_theta`,
  `hasDerivAt_neg_gpNegLogMarginalLikelihood_sigma`: negative log marginal likelihood and exact
  `HasDerivAt` trace gradient formulas.

## Source correspondence

* Section 3.1, `\eqref{eqSigma2}`, `\eqref{eq:estimated phie}`,
  `\eqref{eq:estimated var phie}`: `forceCovBlock`, `gpPosteriorMean`, `gpPosteriorVar`,
  `condDistrib_gpKernelValue`.
* Section 3.2, `\eqref{eq:likelihood}`, `\eqref{eqtheta}`, `\eqref{eqsigma}`:
  `negLogMarginalLikelihood`, `gpNegLogMarginalLikelihood`,
  `hasDerivAt_neg_gpNegLogMarginalLikelihood_theta`,
  `hasDerivAt_neg_gpNegLogMarginalLikelihood_sigma`.
* Appendix C, Lemma C.1: `hasLaw_fst_jointGaussian`,
  `condDistrib_jointGaussian_of_posDef`, `jointGaussian_marginal_and_condDistrib_of_posDef`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2511_02053

/-! ### Prior covariance block matrix (`\eqref{eqSigma2}`) -/

/-- Diagonal species-block entry of $K_{\boldsymbol{\phi}}(\mathbf{X}, \mathbf{X}')$ for row
species `s : Fin 2` (`\eqref{eqSigma2}`). -/
noncomputable def speciesForceCov {d N₁ N₂ : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (X X' : StateVec d N₁ N₂) (s : Fin 2) (i j : AgentIdx N₁ N₂) (α β : Fin d) : ℝ :=
  (1 / (totalAgents N₁ N₂ : ℝ) ^ 2) *
    (∑ k₁ : Fin N₁, ∑ k₁' : Fin N₁, K (s, 0) (pairDist X i (Sum.inl k₁))
        (pairDist X' j (Sum.inl k₁')) *
        (dispVec X i (Sum.inl k₁) α * dispVec X' j (Sum.inl k₁') β) +
      ∑ k₂ : Fin N₂, ∑ k₂' : Fin N₂, K (s, 1) (pairDist X i (Sum.inr k₂))
        (pairDist X' j (Sum.inr k₂')) *
        (dispVec X i (Sum.inr k₂) α * dispVec X' j (Sum.inr k₂') β))

/-- Unfolding equation for `speciesForceCov`. -/
theorem speciesForceCov_def {d N₁ N₂ : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (X X' : StateVec d N₁ N₂) (s : Fin 2) (i j : AgentIdx N₁ N₂) (α β : Fin d) :
    speciesForceCov K X X' s i j α β = (1 / (totalAgents N₁ N₂ : ℝ) ^ 2) *
      (∑ k₁ : Fin N₁, ∑ k₁' : Fin N₁, K (s, 0) (pairDist X i (Sum.inl k₁))
          (pairDist X' j (Sum.inl k₁')) *
          (dispVec X i (Sum.inl k₁) α * dispVec X' j (Sum.inl k₁') β) +
        ∑ k₂ : Fin N₂, ∑ k₂' : Fin N₂, K (s, 1) (pairDist X i (Sum.inr k₂))
          (pairDist X' j (Sum.inr k₂')) *
          (dispVec X i (Sum.inr k₂) α * dispVec X' j (Sum.inr k₂') β)) := by
  unfold speciesForceCov; rfl

/-- Prior covariance matrix $K_{\boldsymbol{\phi}}(\mathbf{X}, \mathbf{X}')$ of the two-species
interaction force field (`\eqref{eqSigma2}`). Cross-species blocks vanish. -/
noncomputable def forceCovBlock {d N₁ N₂ : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (X X' : StateVec d N₁ N₂) : Matrix (AgentIdx N₁ N₂ × Fin d) (AgentIdx N₁ N₂ × Fin d) ℝ :=
  Matrix.of fun ⟨i, α⟩ ⟨j, β⟩ ↦ match i, j with
    | Sum.inl i₁, Sum.inl j₁ => speciesForceCov K X X' 0 (Sum.inl i₁) (Sum.inl j₁) α β
    | Sum.inr i₂, Sum.inr j₂ => speciesForceCov K X X' 1 (Sum.inr i₂) (Sum.inr j₂) α β
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr _, Sum.inl _ => 0

/-- Unfolding equation for `forceCovBlock`. -/
theorem forceCovBlock_def {d N₁ N₂ : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ) (X X' : StateVec d N₁ N₂) :
    forceCovBlock K X X' = Matrix.of fun ⟨i, α⟩ ⟨j, β⟩ ↦ match i, j with
      | Sum.inl i₁, Sum.inl j₁ => speciesForceCov K X X' 0 (Sum.inl i₁) (Sum.inl j₁) α β
      | Sum.inr i₂, Sum.inr j₂ => speciesForceCov K X X' 1 (Sum.inr i₂) (Sum.inr j₂) α β
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr _, Sum.inl _ => 0 := by unfold forceCovBlock; rfl

/-- Species-(1, 1) entry of `forceCovBlock`. -/
theorem forceCovBlock_inl_inl {d N₁ N₂ : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (X X' : StateVec d N₁ N₂) (i₁ j₁ : Fin N₁) (α β : Fin d) :
    forceCovBlock K X X' (Sum.inl i₁, α) (Sum.inl j₁, β) =
      speciesForceCov K X X' 0 (Sum.inl i₁) (Sum.inl j₁) α β := by unfold forceCovBlock; rfl

/-- Species-(2, 2) entry of `forceCovBlock`. -/
theorem forceCovBlock_inr_inr {d N₁ N₂ : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (X X' : StateVec d N₁ N₂) (i₂ j₂ : Fin N₂) (α β : Fin d) :
    forceCovBlock K X X' (Sum.inr i₂, α) (Sum.inr j₂, β) =
      speciesForceCov K X X' 1 (Sum.inr i₂) (Sum.inr j₂) α β := by unfold forceCovBlock; rfl

@[simp, grind =]
theorem forceCovBlock_inl_inr {d N₁ N₂ : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (X X' : StateVec d N₁ N₂) (i₁ : Fin N₁) (j₂ : Fin N₂) (α β : Fin d) :
    forceCovBlock K X X' (Sum.inl i₁, α) (Sum.inr j₂, β) = 0 := by unfold forceCovBlock; rfl

@[simp, grind =]
theorem forceCovBlock_inr_inl {d N₁ N₂ : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (X X' : StateVec d N₁ N₂) (i₂ : Fin N₂) (j₁ : Fin N₁) (α β : Fin d) :
    forceCovBlock K X X' (Sum.inr i₂, α) (Sum.inl j₁, β) = 0 := by unfold forceCovBlock; rfl

/-- Symmetry of `forceCovBlock` under swapping `X` and `X'` when `K pq` is symmetric. -/
theorem forceCovBlock_transpose {d N₁ N₂ : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    (hK : ∀ pq r r', K pq r r' = K pq r' r) (X X' : StateVec d N₁ N₂) :
    (forceCovBlock K X X')ᵀ = forceCovBlock K X' X := by
  ext ⟨i, α⟩ ⟨j, β⟩
  cases i <;> cases j <;> simp only [Matrix.transpose_apply, forceCovBlock_inl_inl,
    forceCovBlock_inr_inr, forceCovBlock_inl_inr, forceCovBlock_inr_inl, speciesForceCov]
  · congr 1; congr 1 <;> (rw [Finset.sum_comm]; congr 1; funext a; congr 1; funext b; rw [hK]; ring)
  · congr 1; congr 1 <;> (rw [Finset.sum_comm]; congr 1; funext a; congr 1; funext b; rw [hK]; ring)

/-- Self-block `forceCovBlock K X X` is Hermitian when each scalar kernel is symmetric. -/
theorem isHermitian_forceCovBlock {d N₁ N₂ : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    (hK : ∀ pq r r', K pq r r' = K pq r' r) (X : StateVec d N₁ N₂) :
    (forceCovBlock K X X).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact forceCovBlock_transpose hK X X

/-- Cross-species block orthogonality for `forceCovBlock K X X'`. -/
theorem forceCovBlock_dotProduct_mulVec_eq_zero_of_disjoint_species {d N₁ N₂ : ℕ}
    (K : SpeciesPair → ℝ → ℝ → ℝ) (X X' : StateVec d N₁ N₂)
    {v w : AgentIdx N₁ N₂ × Fin d → ℝ}
    (hv : ∀ i₂ α, v (Sum.inr i₂, α) = 0) (hw : ∀ i₁ α, w (Sum.inl i₁, α) = 0) :
    v ⬝ᵥ (forceCovBlock K X X' *ᵥ w) = 0 := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_sum_type, hv, hw]; simp

/-! ### RKHS Gram representation and positive semidefiniteness -/

private noncomputable def gramEntry (H : SpeciesPair → Type*)
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    {ι : Type*} (v : ι → (pq : SpeciesPair) → H pq) (i j : ι) : ℝ :=
  ∑ pq : SpeciesPair, ⟪v i pq, v j pq⟫_ℝ

private theorem posSemidef_sum_gram (H : SpeciesPair → Type*)
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    {ι : Type*} [Finite ι] (v : ι → (pq : SpeciesPair) → H pq) :
    ((Matrix.of (gramEntry H v) : Matrix ι ι ℝ)).PosSemidef := by
  let _ := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun c ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, gramEntry]
    congr 1; funext pq; exact real_inner_comm _ _
  · have hquad : star c ⬝ᵥ ((Matrix.of (gramEntry H v) : Matrix ι ι ℝ) *ᵥ c) =
        ∑ pq : SpeciesPair, ‖∑ i : ι, c i • v i pq‖ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, gramEntry, star_trivial,
        Finset.mul_sum, Finset.sum_mul]
      calc ∑ x : ι, ∑ y : ι, ∑ pq : SpeciesPair, c x * (⟪v x pq, v y pq⟫_ℝ * c y)
          = ∑ x : ι, ∑ pq : SpeciesPair, ∑ y : ι, c x * (⟪v x pq, v y pq⟫_ℝ * c y) := by
            congr 1; funext x; exact Finset.sum_comm
        _ = ∑ pq : SpeciesPair, ∑ x : ι, ∑ y : ι, c x * (⟪v x pq, v y pq⟫_ℝ * c y) :=
            Finset.sum_comm
        _ = ∑ pq : SpeciesPair, ‖∑ i : ι, c i • v i pq‖ ^ 2 := by
            congr 1; funext pq; rw [← real_inner_self_eq_norm_sq (∑ i : ι, c i • v i pq)]
            simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
              Finset.mul_sum]
            congr 1; funext i; congr 1; funext j; rw [real_inner_comm (v i pq) (v j pq)]; ring
    rw [hquad]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

section RKHSGram

variable {R : ℝ} (H : SpeciesPair → Type*)
  [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]

/-- Reproducing kernel feature map $r \mapsto K_r^{pq}$ extended by zero outside $[0, R]$. -/
noncomputable def rkhsFeature (pq : SpeciesPair) (r : ℝ) : H pq :=
  if hr : r ∈ Set.Icc (0 : ℝ) R then rkhsKer H pq ⟨r, hr⟩ else 0

/-- Unfolding equation for `rkhsFeature`. -/
theorem rkhsFeature_def (pq : SpeciesPair) (r : ℝ) :
    rkhsFeature H pq r = if hr : r ∈ Set.Icc (0 : ℝ) R then rkhsKer H pq ⟨r, hr⟩ else 0 := by
  unfold rkhsFeature; rfl

@[simp, grind =]
theorem rkhsFeature_of_mem (pq : SpeciesPair) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) R) :
    rkhsFeature H pq r = rkhsKer H pq ⟨r, hr⟩ := by simp [rkhsFeature, hr]

@[simp]
theorem rkhsFeature_of_notMem (pq : SpeciesPair) {r : ℝ} (hr : r ∉ Set.Icc (0 : ℝ) R) :
    rkhsFeature H pq r = 0 := by simp [rkhsFeature, hr]

/-- Scalar Mercer kernel extended by zero outside $[0, R] \times [0, R]$. -/
noncomputable def rkhsKernelExtendZero (pq : SpeciesPair) (r r' : ℝ) : ℝ :=
  ⟪rkhsFeature H pq r, rkhsFeature H pq r'⟫_ℝ

/-- Unfolding equation for `rkhsKernelExtendZero`. -/
theorem rkhsKernelExtendZero_def (pq : SpeciesPair) (r r' : ℝ) :
    rkhsKernelExtendZero H pq r r' = ⟪rkhsFeature H pq r, rkhsFeature H pq r'⟫_ℝ := by
  unfold rkhsKernelExtendZero; rfl

/-- Symmetry of `rkhsKernelExtendZero`. -/
theorem rkhsKernelExtendZero_symm (pq : SpeciesPair) (r r' : ℝ) :
    rkhsKernelExtendZero H pq r r' = rkhsKernelExtendZero H pq r' r := by
  rw [rkhsKernelExtendZero_def, rkhsKernelExtendZero_def, real_inner_comm]

@[simp, grind =]
theorem rkhsKernelExtendZero_of_mem (pq : SpeciesPair) {r r' : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) R) (hr' : r' ∈ Set.Icc (0 : ℝ) R) :
    rkhsKernelExtendZero H pq r r' = rkhsKernel H pq ⟨r, hr⟩ ⟨r', hr'⟩ := by
  simp [rkhsKernelExtendZero, rkhsFeature, hr, hr', rkhsKernel_def]

/-- RKHS feature vector in $\mathcal{H}_{K^{pq}}$ for agent coordinate `(i, α)` at `X`. -/
noncomputable def forceFeatureVec {d N₁ N₂ : ℕ} (X : StateVec d N₁ N₂)
    (ia : AgentIdx N₁ N₂ × Fin d) (pq : SpeciesPair) : H pq :=
  if agentSpecies ia.1 = pq.1 then ((totalAgents N₁ N₂ : ℝ)⁻¹) • ∑ k : AgentIdx N₁ N₂,
    if agentSpecies k = pq.2 then dispVec X ia.1 k ia.2 • rkhsFeature H pq (pairDist X ia.1 k)
    else 0 else 0

/-- Unfolding equation for `forceFeatureVec`. -/
theorem forceFeatureVec_def {d N₁ N₂ : ℕ} (X : StateVec d N₁ N₂)
    (ia : AgentIdx N₁ N₂ × Fin d) (pq : SpeciesPair) :
    forceFeatureVec H X ia pq = if agentSpecies ia.1 = pq.1 then
      ((totalAgents N₁ N₂ : ℝ)⁻¹) • ∑ k : AgentIdx N₁ N₂, if agentSpecies k = pq.2 then
        dispVec X ia.1 k ia.2 • rkhsFeature H pq (pairDist X ia.1 k) else 0 else 0 := by
  unfold forceFeatureVec; rfl

/-- Gram inner-product representation of `forceCovBlock (rkhsKernelExtendZero H) X X'`. -/
theorem forceCovBlock_rkhsKernelExtendZero_eq_sum_inner {d N₁ N₂ : ℕ}
    (X X' : StateVec d N₁ N₂) (ia jb : AgentIdx N₁ N₂ × Fin d) :
    forceCovBlock (rkhsKernelExtendZero H) X X' ia jb =
      ∑ pq : SpeciesPair, ⟪forceFeatureVec H X ia pq, forceFeatureVec H X' jb pq⟫_ℝ := by
  rcases ia with ⟨i, α⟩; rcases jb with ⟨j, β⟩
  have hscale {A B : Type} [Fintype A] [Fintype B] (g₁ : A → ℝ) (g₂ : B → ℝ) (k : A → B → ℝ) :
      (1 / (totalAgents N₁ N₂ : ℝ) ^ 2) * (∑ a : A, ∑ b : B, k a b * (g₁ a * g₂ b)) =
        ((totalAgents N₁ N₂ : ℝ)⁻¹) *
          ∑ b : B, g₂ b * (((totalAgents N₁ N₂ : ℝ)⁻¹) * ∑ a : A, g₁ a * k a b) := by
    rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    congr 1; funext b; congr 1; funext a; rw [one_div, sq, mul_inv]; ring
  cases i <;> cases j
  · simp only [forceCovBlock_inl_inl, speciesForceCov, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.isValue, forceFeatureVec, agentSpecies_inl, ↓reduceIte, zero_ne_one, inner_zero_left,
      add_zero, zero_add, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      Fintype.sum_sum_type, agentSpecies_inr, one_ne_zero, sum_const_zero, inner_sum, sum_inner,
      rkhsKernelExtendZero]
    rw [mul_add]; congr 1 <;> exact hscale _ _ _
  · simp [Fintype.sum_prod_type, Fin.sum_univ_two, forceFeatureVec]
  · simp [Fintype.sum_prod_type, Fin.sum_univ_two, forceFeatureVec]
  · simp only [forceCovBlock_inr_inr, speciesForceCov, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.isValue, forceFeatureVec, agentSpecies_inr, ↓reduceIte, one_ne_zero, inner_zero_left,
      zero_add, add_zero, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      Fintype.sum_sum_type, agentSpecies_inl, zero_ne_one, sum_const_zero, inner_sum, sum_inner,
      rkhsKernelExtendZero]
    rw [mul_add]; congr 1 <;> exact hscale _ _ _

/-- Positive semidefiniteness of `forceCovBlock (rkhsKernelExtendZero H) X X`. -/
theorem posSemidef_forceCovBlock_rkhsKernel {d N₁ N₂ : ℕ} (X : StateVec d N₁ N₂) :
    (forceCovBlock (rkhsKernelExtendZero H) X X).PosSemidef := by
  convert posSemidef_sum_gram H (fun ia pq ↦ forceFeatureVec H X ia pq) using 1
  ext ia jb; exact forceCovBlock_rkhsKernelExtendZero_eq_sum_inner H X X ia jb

end RKHSGram

/-! ### Dataset-level covariance and noisy observation covariance (`\eqref{eq:likelihood}`) -/

/-- Flattened observation index $((m, \ell), (i, \alpha))$ of total size $d N M L$. -/
abbrev ObsIdx (d N₁ N₂ M L : ℕ) : Type := (Fin M × Fin L) × (AgentIdx N₁ N₂ × Fin d)

/-- Total observation dimension $|\mathrm{ObsIdx}| = d N M L$. -/
theorem card_obsIdx (d N₁ N₂ M L : ℕ) :
    Fintype.card (ObsIdx d N₁ N₂ M L) = d * totalAgents N₁ N₂ * M * L := by
  simp only [ObsIdx, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, totalAgents_def]; ring

/-- Dataset-level covariance matrix $K_{\boldsymbol{\phi}}(\mathbb{X}, \mathbb{X};
\boldsymbol{\theta})$ (`\eqref{eq:likelihood}`). -/
noncomputable def datasetForceCov {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    Matrix (ObsIdx d N₁ N₂ M L) (ObsIdx d N₁ N₂ M L) ℝ :=
  Matrix.of fun ⟨⟨m, l⟩, ia⟩ ⟨⟨m', l'⟩, jb⟩ ↦ forceCovBlock K (Xdata m l) (Xdata m' l') ia jb

/-- Unfolding equation for `datasetForceCov`. -/
theorem datasetForceCov_def {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    datasetForceCov K Xdata = Matrix.of fun ⟨⟨m, l⟩, ia⟩ ⟨⟨m', l'⟩, jb⟩ ↦
      forceCovBlock K (Xdata m l) (Xdata m' l') ia jb := by unfold datasetForceCov; rfl

@[simp, grind =]
theorem datasetForceCov_apply {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (ml ml' : Fin M × Fin L)
    (ia jb : AgentIdx N₁ N₂ × Fin d) :
    datasetForceCov K Xdata ⟨ml, ia⟩ ⟨ml', jb⟩ =
      forceCovBlock K (Xdata ml.1 ml.2) (Xdata ml'.1 ml'.2) ia jb := by unfold datasetForceCov; rfl

/-- Positive semidefiniteness of `datasetForceCov (rkhsKernelExtendZero H) Xdata`. -/
theorem posSemidef_datasetForceCov_rkhsKernel {d N₁ N₂ M L : ℕ} {R : ℝ} (H : SpeciesPair → Type*)
    [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
    [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) :
    (datasetForceCov (rkhsKernelExtendZero H) Xdata).PosSemidef := by
  convert posSemidef_sum_gram H
    (fun (idx : ObsIdx d N₁ N₂ M L) pq ↦ forceFeatureVec H (Xdata idx.1.1 idx.1.2) idx.2 pq) using 1
  ext idx idx'; exact forceCovBlock_rkhsKernelExtendZero_eq_sum_inner H
    (Xdata idx.1.1 idx.1.2) (Xdata idx'.1.1 idx'.1.2) idx.2 idx'.2

/-- Noisy observation covariance $K_{\boldsymbol{\phi}}(\mathbb{X}, \mathbb{X}; \boldsymbol{\theta})
+ \sigma^2 I_{dNML}$ (`\eqref{eq:likelihood}`). -/
noncomputable def datasetNoisyCov {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (σ : ℝ) :
    Matrix (ObsIdx d N₁ N₂ M L) (ObsIdx d N₁ N₂ M L) ℝ := datasetForceCov K Xdata + (σ ^ 2) • 1

/-- Unfolding equation for `datasetNoisyCov`. -/
theorem datasetNoisyCov_def {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (σ : ℝ) :
    datasetNoisyCov K Xdata σ = datasetForceCov K Xdata + (σ ^ 2) • 1 := by
  unfold datasetNoisyCov; rfl

@[simp, grind =]
theorem datasetNoisyCov_apply {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (σ : ℝ) (idx idx' : ObsIdx d N₁ N₂ M L) :
    datasetNoisyCov K Xdata σ idx idx' =
      datasetForceCov K Xdata idx idx' + σ ^ 2 * (if idx = idx' then 1 else 0) := by
  simp [datasetNoisyCov, Matrix.one_apply]

/-- Positive semidefiniteness of `datasetNoisyCov` for any noise level `σ : ℝ`. -/
theorem posSemidef_datasetNoisyCov {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂}
    (hK : (datasetForceCov K Xdata).PosSemidef) (σ : ℝ) :
    (datasetNoisyCov K Xdata σ).PosSemidef := hK.add (Matrix.PosSemidef.one.smul (sq_nonneg σ))

/-- Strict positive definiteness of `datasetNoisyCov` when `datasetForceCov K Xdata` is PSD and
`σ ≠ 0`. -/
theorem posDef_datasetNoisyCov {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂}
    (hK : (datasetForceCov K Xdata).PosSemidef) {σ : ℝ} (hσ : σ ≠ 0) :
    (datasetNoisyCov K Xdata σ).PosDef :=
  Matrix.PosDef.posSemidef_add hK (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ))

/-! ### Cross-covariance vector and joint prior covariance -/

/-- Cross-covariance vector $K_{\boldsymbol{\phi}, \phi^{pq}}(\mathbb{X}, r^*)$ between
$\mathcal{F}_{\boldsymbol{\phi}}(\mathbb{X})$ and $\phi^{pq}(r^*)$ (`\eqref{eq:estimated phie}`). -/
noncomputable def forceKernelCrossCov {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) (rStar : ℝ) :
    ObsIdx d N₁ N₂ M L → ℝ := fun ⟨⟨m, l⟩, ⟨i, α⟩⟩ ↦ if agentSpecies i = pq.1 then
  (1 / (totalAgents N₁ N₂ : ℝ)) * ∑ k : AgentIdx N₁ N₂, if agentSpecies k = pq.2 then
    K pq (pairDist (Xdata m l) i k) rStar * dispVec (Xdata m l) i k α else 0 else 0

/-- Unfolding equation for `forceKernelCrossCov`. -/
theorem forceKernelCrossCov_def {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) (rStar : ℝ) :
    forceKernelCrossCov K Xdata pq rStar = fun ⟨⟨m, l⟩, ⟨i, α⟩⟩ ↦ if agentSpecies i = pq.1 then
      (1 / (totalAgents N₁ N₂ : ℝ)) * ∑ k : AgentIdx N₁ N₂, if agentSpecies k = pq.2 then
        K pq (pairDist (Xdata m l) i k) rStar * dispVec (Xdata m l) i k α else 0 else 0 := by
  unfold forceKernelCrossCov; rfl

/-- Pointwise evaluation of `forceKernelCrossCov`. -/
theorem forceKernelCrossCov_apply {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) (rStar : ℝ)
    (m : Fin M) (l : Fin L) (i : AgentIdx N₁ N₂) (α : Fin d) :
    forceKernelCrossCov K Xdata pq rStar ⟨⟨m, l⟩, ⟨i, α⟩⟩ = if agentSpecies i = pq.1 then
      (1 / (totalAgents N₁ N₂ : ℝ)) * ∑ k : AgentIdx N₁ N₂, if agentSpecies k = pq.2 then
        K pq (pairDist (Xdata m l) i k) rStar * dispVec (Xdata m l) i k α else 0 else 0 := by
  unfold forceKernelCrossCov; rfl

/-- Evaluation of `forceKernelCrossCov` when `agentSpecies i = pq.1`. -/
theorem forceKernelCrossCov_apply_eq {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) (rStar : ℝ) (m : Fin M)
    (l : Fin L) {i : AgentIdx N₁ N₂} (hi : agentSpecies i = pq.1) (α : Fin d) :
    forceKernelCrossCov K Xdata pq rStar ⟨⟨m, l⟩, ⟨i, α⟩⟩ = (1 / (totalAgents N₁ N₂ : ℝ)) *
      ∑ k : AgentIdx N₁ N₂, if agentSpecies k = pq.2 then
        K pq (pairDist (Xdata m l) i k) rStar * dispVec (Xdata m l) i k α else 0 := by
  simp [forceKernelCrossCov, hi]

@[simp, grind =]
theorem forceKernelCrossCov_apply_ne {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) (rStar : ℝ) (m : Fin M)
    (l : Fin L) {i : AgentIdx N₁ N₂} (hi : agentSpecies i ≠ pq.1) (α : Fin d) :
    forceKernelCrossCov K Xdata pq rStar ⟨⟨m, l⟩, ⟨i, α⟩⟩ = 0 := by simp [forceKernelCrossCov, hi]

/-- Joint covariance matrix of $(\phi^{pq}(r^*), \mathcal{F}_{\boldsymbol{\phi}}(\mathbb{X}) +
\boldsymbol{\varepsilon})$ indexed by `Unit ⊕ ObsIdx d N₁ N₂ M L` (`\eqref{eq:estimated phie}`). -/
noncomputable def jointKernelForceCov {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (σ : ℝ) (pq : SpeciesPair) (rStar : ℝ) :
    Matrix (Unit ⊕ ObsIdx d N₁ N₂ M L) (Unit ⊕ ObsIdx d N₁ N₂ M L) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ K pq rStar rStar)
    (Matrix.of fun _ idx ↦ forceKernelCrossCov K Xdata pq rStar idx)
    (Matrix.of fun idx _ ↦ forceKernelCrossCov K Xdata pq rStar idx) (datasetNoisyCov K Xdata σ)

/-- Unfolding equation for `jointKernelForceCov`. -/
theorem jointKernelForceCov_def {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (σ : ℝ) (pq : SpeciesPair) (rStar : ℝ) :
    jointKernelForceCov K Xdata σ pq rStar = Matrix.fromBlocks
      (Matrix.of fun _ _ ↦ K pq rStar rStar)
      (Matrix.of fun _ idx ↦ forceKernelCrossCov K Xdata pq rStar idx)
      (Matrix.of fun idx _ ↦ forceKernelCrossCov K Xdata pq rStar idx)
      (datasetNoisyCov K Xdata σ) := by unfold jointKernelForceCov; rfl

private theorem jointKernelForceCov_submatrix_inr {d N₁ N₂ M L : ℕ}
    (K : SpeciesPair → ℝ → ℝ → ℝ) (Xdata : Fin M → Fin L → StateVec d N₁ N₂)
    (σ : ℝ) (pq : SpeciesPair) (rStar : ℝ) :
    (jointKernelForceCov K Xdata σ pq rStar).submatrix Sum.inr Sum.inr =
      datasetNoisyCov K Xdata σ := by unfold jointKernelForceCov; rfl

section JointRKHS

variable {R : ℝ} (H : SpeciesPair → Type*)
  [∀ pq, NormedAddCommGroup (H pq)] [∀ pq, InnerProductSpace ℝ (H pq)]
  [∀ pq, CompleteSpace (H pq)] [∀ pq, RKHS ℝ (H pq) (Set.Icc (0 : ℝ) R) ℝ]

/-- RKHS inner-product representation of `forceKernelCrossCov (rkhsKernelExtendZero H)`. -/
theorem forceKernelCrossCov_rkhsKernelExtendZero_eq_inner {d N₁ N₂ M L : ℕ}
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (pq : SpeciesPair) (rStar : ℝ)
    (idx : ObsIdx d N₁ N₂ M L) :
    forceKernelCrossCov (rkhsKernelExtendZero H) Xdata pq rStar idx =
      ⟪forceFeatureVec H (Xdata idx.1.1 idx.1.2) idx.2 pq, rkhsFeature H pq rStar⟫_ℝ := by
  rcases idx with ⟨⟨m, l⟩, ⟨i, α⟩⟩
  by_cases hi : agentSpecies i = pq.1
  · simp only [forceKernelCrossCov_apply_eq _ _ _ _ _ _ hi, forceFeatureVec, hi, ↓reduceIte,
      inner_smul_left, RCLike.conj_to_real, one_div]
    rw [sum_inner]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rw [inner_smul_left, RCLike.conj_to_real, rkhsKernelExtendZero, mul_comm]
    · simp
  · simp [hi, forceFeatureVec]

/-- Positive semidefiniteness of `jointKernelForceCov (rkhsKernelExtendZero H)`. -/
theorem posSemidef_jointKernelForceCov_rkhsKernel {d N₁ N₂ M L : ℕ}
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (σ : ℝ) (pq : SpeciesPair) (rStar : ℝ) :
    (jointKernelForceCov (rkhsKernelExtendZero H) Xdata σ pq rStar).PosSemidef := by
  let feat (u : Unit ⊕ ObsIdx d N₁ N₂ M L) (pq' : SpeciesPair) : H pq' := match u with
    | Sum.inl () => if h : pq' = pq then h ▸ rkhsFeature H pq rStar else 0
    | Sum.inr idx => forceFeatureVec H (Xdata idx.1.1 idx.1.2) idx.2 pq'
  have hsingle (idx : ObsIdx d N₁ N₂ M L) : gramEntry H feat (Sum.inr idx) (Sum.inl ()) =
      forceKernelCrossCov (rkhsKernelExtendZero H) Xdata pq rStar idx := by
    simp only [gramEntry]; rw [Finset.sum_eq_single pq]
    · simpa [feat] using
        (forceKernelCrossCov_rkhsKernelExtendZero_eq_inner H Xdata pq rStar idx).symm
    · intro pq' _ hpq'; simp [feat, hpq']
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hgram : jointKernelForceCov (rkhsKernelExtendZero H) Xdata 0 pq rStar =
      Matrix.of (gramEntry H feat) := by
    ext u v; cases u with
    | inl _ => cases v with
      | inl _ =>
        simp only [jointKernelForceCov, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
          rkhsKernelExtendZero, gramEntry]
        rw [Finset.sum_eq_single pq]; · simp [feat]
        · intro pq' _ hpq'; simp [feat, hpq']
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      | inr idx' =>
        simp only [jointKernelForceCov, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, gramEntry]
        rw [Finset.sum_congr rfl fun _ _ ↦ real_inner_comm _ _]; exact (hsingle idx').symm
    | inr idx => cases v with
      | inl _ => simpa [jointKernelForceCov] using (hsingle idx).symm
      | inr idx' =>
        simp only [jointKernelForceCov, Matrix.fromBlocks_apply₂₂, datasetNoisyCov, Matrix.of_apply,
          gramEntry, feat, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul,
          add_zero]
        exact forceCovBlock_rkhsKernelExtendZero_eq_sum_inner H
          (Xdata idx.1.1 idx.1.2) (Xdata idx'.1.1 idx'.1.2) idx.2 idx'.2
  have hnoise : (Matrix.fromBlocks (0 : Matrix Unit Unit ℝ) 0 0
      ((σ ^ 2) • (1 : Matrix (ObsIdx d N₁ N₂ M L) (ObsIdx d N₁ N₂ M L) ℝ))).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun w ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext u v; cases u <;> cases v <;> simp [Matrix.one_apply, eq_comm]
    · simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
        add_zero, zero_add, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one]
      refine Finset.sum_nonneg fun (idx : ObsIdx d N₁ N₂ M L) _ ↦ ?_
      rw [Finset.sum_eq_single idx]
      · simp only [↓reduceIte]; nlinarith [sq_nonneg (w (Sum.inr idx)), sq_nonneg σ]
      · intro x _ hne; simp [Ne.symm hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hsplit : jointKernelForceCov (rkhsKernelExtendZero H) Xdata σ pq rStar =
      jointKernelForceCov (rkhsKernelExtendZero H) Xdata 0 pq rStar + Matrix.fromBlocks
        (0 : Matrix Unit Unit ℝ) 0 0 ((σ ^ 2) • (1 : Matrix (ObsIdx d N₁ N₂ M L) _ ℝ)) := by
    ext u v; cases u <;> cases v <;> simp [jointKernelForceCov, datasetNoisyCov]
  rw [hsplit, hgram]; exact (posSemidef_sum_gram H feat).add hnoise

end JointRKHS

/-! ### Gaussian conditioning and GP posterior -/

/-- Marginal Gaussian law of the first block component: for jointly Gaussian $(\mathbf{x},
\mathbf{y})$ with PSD covariance $S$, $\mathbf{x} \sim \mathcal{N}(\mu_{\mathbf{x}}, S_{11})$. -/
theorem hasLaw_fst_jointGaussian {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [MeasurableSpace Ω] {P : Measure Ω} (W : Ω → EuclideanSpace ℝ (ι ⊕ κ))
    (m : EuclideanSpace ℝ (ι ⊕ κ)) {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef)
    (hW : HasLaw W (multivariateGaussian m S) P) :
    HasLaw (fun ω ↦ (EuclideanSpace.sumEquivProd (W ω)).1)
      (multivariateGaussian ((EuclideanSpace.sumEquivProd m).1)
        (S.submatrix Sum.inl Sum.inl)) P := by
  have hfst (x : EuclideanSpace ℝ (ι ⊕ κ)) :
      (EuclideanSpace.sumEquivProd x).1 = WithLp.toLp 2 fun i ↦ x.ofLp (Sum.inl i) := by ext i; simp
  have hlaw : HasLaw (fun x : EuclideanSpace ℝ (ι ⊕ κ) ↦ (EuclideanSpace.sumEquivProd x).1)
      (multivariateGaussian ((EuclideanSpace.sumEquivProd m).1) (S.submatrix Sum.inl Sum.inl))
      (multivariateGaussian m S) :=
    ⟨by fun_prop, by simpa [hfst] using TauCeti.Probability.map_comp_multivariateGaussian m hS _⟩
  exact hlaw.comp hW

/-- Conditional Gaussian law of the first block given the second: for jointly Gaussian
$(\mathbf{x}, \mathbf{y})$ with PSD covariance $S$ and $S_{22} \succ 0$, $\mathbf{x} \mid \mathbf{y}
\sim \mathcal{N}(\mu_{\mathbf{x}} + S_{12} S_{22}^{-1} (\mathbf{y} - \mu_{\mathbf{y}}),
S_{11} - S_{12} S_{22}^{-1} S_{21})$. -/
theorem condDistrib_jointGaussian_of_posDef {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (X : Ω → EuclideanSpace ℝ (ι ⊕ κ)) (m : EuclideanSpace ℝ (ι ⊕ κ))
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef)
    (hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef) (hX : HasLaw X (multivariateGaussian m S) P) :
    condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) P =ᵐ[
      P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2)]
      (fun y ↦ multivariateGaussian ((EuclideanSpace.sumEquivProd m).1 +
        (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
          (y - (EuclideanSpace.sumEquivProd m).2)) (S.submatrix Sum.inl Sum.inl -
        S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹ *
          S.submatrix Sum.inr Sum.inl)) := by
  filter_upwards [TauCeti.Probability.condDistrib_multivariateGaussian X m hX hS] with y hy
  rw [hy, EuclideanSpace.gaussianCondKernel_apply,
    EuclideanSpace.gaussianCondMean_of_posDef m hS₂₂ y, Matrix.gaussianCondCov_of_posDef hS₂₂]

/-- Combined marginal and conditional Gaussian laws for a partitioned multivariate Gaussian vector
with positive semidefinite joint covariance $S$ and strictly positive definite block $S_{22}$. -/
theorem jointGaussian_marginal_and_condDistrib_of_posDef {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (X : Ω → EuclideanSpace ℝ (ι ⊕ κ)) (m : EuclideanSpace ℝ (ι ⊕ κ))
    {S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hS : S.PosSemidef)
    (hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef) (hX : HasLaw X (multivariateGaussian m S) P) :
    HasLaw (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1)
        (multivariateGaussian ((EuclideanSpace.sumEquivProd m).1) (S.submatrix Sum.inl Sum.inl)) P ∧
      condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).1)
          (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2) P =ᵐ[
        P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (X ω)).2)]
        (fun y ↦ multivariateGaussian ((EuclideanSpace.sumEquivProd m).1 +
          (S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin
            (y - (EuclideanSpace.sumEquivProd m).2)) (S.submatrix Sum.inl Sum.inl -
          S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹ *
            S.submatrix Sum.inr Sum.inl)) :=
  ⟨hasLaw_fst_jointGaussian X m hS hX, condDistrib_jointGaussian_of_posDef X m hS hS₂₂ hX⟩

/-- Gaussian process posterior mean $\bar{\phi}^{pq}(r^*)$ (`\eqref{eq:estimated phie}`). -/
noncomputable def gpPosteriorMean {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (σ : ℝ) (Zdata : ObsIdx d N₁ N₂ M L → ℝ)
    (pq : SpeciesPair) (rStar : ℝ) : ℝ :=
  forceKernelCrossCov K Xdata pq rStar ⬝ᵥ ((datasetNoisyCov K Xdata σ)⁻¹ *ᵥ Zdata)

/-- Unfolding equation for `gpPosteriorMean`. -/
theorem gpPosteriorMean_def {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (σ : ℝ) (Zdata : ObsIdx d N₁ N₂ M L → ℝ)
    (pq : SpeciesPair) (rStar : ℝ) :
    gpPosteriorMean K Xdata σ Zdata pq rStar =
      forceKernelCrossCov K Xdata pq rStar ⬝ᵥ ((datasetNoisyCov K Xdata σ)⁻¹ *ᵥ Zdata) := by
  unfold gpPosteriorMean; rfl

/-- Gaussian process posterior variance $\mathrm{var}(\phi^{pq}(r^*))$
(`\eqref{eq:estimated var phie}`). -/
noncomputable def gpPosteriorVar {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (σ : ℝ) (pq : SpeciesPair) (rStar : ℝ) : ℝ :=
  K pq rStar rStar - forceKernelCrossCov K Xdata pq rStar ⬝ᵥ
    ((datasetNoisyCov K Xdata σ)⁻¹ *ᵥ forceKernelCrossCov K Xdata pq rStar)

/-- Unfolding equation for `gpPosteriorVar`. -/
theorem gpPosteriorVar_def {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (σ : ℝ) (pq : SpeciesPair) (rStar : ℝ) :
    gpPosteriorVar K Xdata σ pq rStar = K pq rStar rStar - forceKernelCrossCov K Xdata pq rStar ⬝ᵥ
      ((datasetNoisyCov K Xdata σ)⁻¹ *ᵥ forceKernelCrossCov K Xdata pq rStar) := by
  unfold gpPosteriorVar; rfl

/-- Identification of `EuclideanSpace.gaussianCondMean` on `jointKernelForceCov` with
`gpPosteriorMean`. -/
theorem gaussianCondMean_jointKernelForceCov_eq_gpPosteriorMean {d N₁ N₂ M L : ℕ}
    {K : SpeciesPair → ℝ → ℝ → ℝ} {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef)
    (Zdata : ObsIdx d N₁ N₂ M L → ℝ) (pq : SpeciesPair) (rStar : ℝ) :
    ((0 : EuclideanSpace ℝ (Unit ⊕ ObsIdx d N₁ N₂ M L)).gaussianCondMean
      (jointKernelForceCov K Xdata σ pq rStar) (WithLp.toLp 2 Zdata)).ofLp () =
      gpPosteriorMean K Xdata σ Zdata pq rStar := by
  let S := jointKernelForceCov K Xdata σ pq rStar
  let A := S.submatrix Sum.inl Sum.inr * (S.submatrix Sum.inr Sum.inr)⁻¹
  let z₀ := WithLp.toLp 2 Zdata -
    (EuclideanSpace.sumEquivProd (0 : EuclideanSpace ℝ (Unit ⊕ ObsIdx d N₁ N₂ M L))).2
  have hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef := hcov
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂]
  have happly : (A.toEuclideanLin z₀).ofLp = A *ᵥ Zdata := by simp [z₀, Matrix.toLin'_apply]
  change 0 + (A.toEuclideanLin z₀).ofLp () = _
  rw [zero_add, happly]; dsimp only [A, S]; rw [jointKernelForceCov_submatrix_inr]
  simp only [jointKernelForceCov, gpPosteriorMean, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Identification of `Matrix.gaussianCondCov` on `jointKernelForceCov` with `gpPosteriorVar`. -/
theorem gaussianCondCov_jointKernelForceCov_eq_gpPosteriorVar {d N₁ N₂ M L : ℕ}
    {K : SpeciesPair → ℝ → ℝ → ℝ} {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) (pq : SpeciesPair) (rStar : ℝ) :
    (jointKernelForceCov K Xdata σ pq rStar).gaussianCondCov () () =
      gpPosteriorVar K Xdata σ pq rStar := by
  let S := jointKernelForceCov K Xdata σ pq rStar
  have hS₂₂ : (S.submatrix Sum.inr Sum.inr).PosDef := hcov
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂, jointKernelForceCov_submatrix_inr]
  simp only [S, jointKernelForceCov, gpPosteriorVar, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Nonnegativity of `gpPosteriorVar` (`0 ≤ gpPosteriorVar`). -/
theorem gpPosteriorVar_nonneg {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ} {pq : SpeciesPair} {rStar : ℝ}
    (hjoint : (jointKernelForceCov K Xdata σ pq rStar).PosSemidef)
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) : 0 ≤ gpPosteriorVar K Xdata σ pq rStar := by
  rw [← gaussianCondCov_jointKernelForceCov_eq_gpPosteriorVar hcov]
  exact hjoint.gaussianCondCov.diag_nonneg

/-- Posterior variance does not exceed the prior variance $K_{\theta_{pq}}(r^*, r^*)$. -/
theorem gpPosteriorVar_le_prior {d N₁ N₂ M L : ℕ} {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hcov : (datasetNoisyCov K Xdata σ).PosDef) (pq : SpeciesPair) (rStar : ℝ) :
    gpPosteriorVar K Xdata σ pq rStar ≤ K pq rStar rStar := by
  have hquad : 0 ≤ forceKernelCrossCov K Xdata pq rStar ⬝ᵥ
      ((datasetNoisyCov K Xdata σ)⁻¹ *ᵥ forceKernelCrossCov K Xdata pq rStar) := by
    simpa using hcov.inv.posSemidef.dotProduct_mulVec_nonneg (forceKernelCrossCov K Xdata pq rStar)
  linarith [gpPosteriorVar_def K Xdata σ pq rStar]

/-- Conditional distribution of $\phi^{pq}(r^*)$ given noisy trajectory observations
$\mathbb{Z}$ (`\eqref{eq:estimated phie}`–`\eqref{eq:estimated var phie}`). -/
theorem condDistrib_gpKernelValue {d N₁ N₂ M L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {K : SpeciesPair → ℝ → ℝ → ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ} {pq : SpeciesPair} {rStar : ℝ}
    (hjoint : (jointKernelForceCov K Xdata σ pq rStar).PosSemidef)
    (hcov : (datasetNoisyCov K Xdata σ).PosDef)
    (W : Ω → EuclideanSpace ℝ (Unit ⊕ ObsIdx d N₁ N₂ M L))
    (hW : HasLaw W (multivariateGaussian 0 (jointKernelForceCov K Xdata σ pq rStar)) P) :
    condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (W ω)).1)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (W ω)).2) P =ᵐ[
      P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (W ω)).2)]
      (fun z ↦ multivariateGaussian
        (WithLp.toLp 2 fun _ : Unit ↦ gpPosteriorMean K Xdata σ z.ofLp pq rStar)
        (Matrix.of fun _ _ ↦ gpPosteriorVar K Xdata σ pq rStar)) := by
  filter_upwards [TauCeti.Probability.condDistrib_multivariateGaussian W 0 hW hjoint] with z hz
  rw [hz, EuclideanSpace.gaussianCondKernel_apply]; congr 1
  · ext ⟨⟩; exact gaussianCondMean_jointKernelForceCov_eq_gpPosteriorMean hcov z.ofLp pq rStar
  · ext ⟨⟩ ⟨⟩; exact gaussianCondCov_jointKernelForceCov_eq_gpPosteriorVar hcov pq rStar

/-! ### Negative log marginal likelihood (`\eqref{eq:likelihood}`) and trace gradients -/

/-- Negative log marginal likelihood $\frac{1}{2}\mathbf{z}^T C^{-1} \mathbf{z} +
\frac{1}{2}\log\det C + \frac{|n|}{2}\log(2\pi)$ (`\eqref{eq:likelihood}`). -/
noncomputable def negLogMarginalLikelihood {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) (z : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z ⬝ᵥ (C⁻¹ *ᵥ z)) + (1 / 2 : ℝ) * Real.log C.det +
    ((Fintype.card n : ℝ) / 2) * Real.log (2 * Real.pi)

/-- Unfolding equation for `negLogMarginalLikelihood`. -/
theorem negLogMarginalLikelihood_def {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) (z : n → ℝ) :
    negLogMarginalLikelihood C z = (1 / 2 : ℝ) * (z ⬝ᵥ (C⁻¹ *ᵥ z)) +
      (1 / 2 : ℝ) * Real.log C.det + ((Fintype.card n : ℝ) / 2) * Real.log (2 * Real.pi) := by
  unfold negLogMarginalLikelihood; rfl

/-- GP negative log marginal likelihood $-\log p(\mathbb{Z} \mid \mathbb{X}, \boldsymbol{\theta},
\sigma^2)$ (`\eqref{eq:likelihood}`). -/
noncomputable def gpNegLogMarginalLikelihood {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (σ : ℝ) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) : ℝ :=
  negLogMarginalLikelihood (datasetNoisyCov K Xdata σ) Zdata

/-- Unfolding equation for `gpNegLogMarginalLikelihood`. -/
theorem gpNegLogMarginalLikelihood_def {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (σ : ℝ) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    gpNegLogMarginalLikelihood K Xdata σ Zdata =
      negLogMarginalLikelihood (datasetNoisyCov K Xdata σ) Zdata := by
  unfold gpNegLogMarginalLikelihood; rfl

/-- Explicit expansion of `gpNegLogMarginalLikelihood` with dimension factor $d N M L / 2$. -/
theorem gpNegLogMarginalLikelihood_eq {d N₁ N₂ M L : ℕ} (K : SpeciesPair → ℝ → ℝ → ℝ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (σ : ℝ) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    gpNegLogMarginalLikelihood K Xdata σ Zdata =
      (1 / 2 : ℝ) * (Zdata ⬝ᵥ ((datasetNoisyCov K Xdata σ)⁻¹ *ᵥ Zdata)) +
        (1 / 2 : ℝ) * Real.log (datasetNoisyCov K Xdata σ).det +
        (((d * totalAgents N₁ N₂ * M * L : ℕ) : ℝ) / 2) * Real.log (2 * Real.pi) := by
  rw [gpNegLogMarginalLikelihood_def, negLogMarginalLikelihood_def, card_obsIdx]

/-- Quadratic-form trace identity: for symmetric $C$ and $\boldsymbol{\gamma} = C^{-1}\mathbf{z}$,
$\mathbf{z}^T C^{-1} (dC) C^{-1} \mathbf{z} =
\mathrm{Tr}((\boldsymbol{\gamma}\boldsymbol{\gamma}^T)\, dC)$. -/
theorem dataFit_quadForm_eq_trace_outerProduct {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.IsHermitian) (dC : Matrix n n ℝ) (z : n → ℝ) :
    z ⬝ᵥ ((C⁻¹ * dC * C⁻¹) *ᵥ z) =
      Matrix.trace (Matrix.vecMulVec (C⁻¹ *ᵥ z) (C⁻¹ *ᵥ z) * dC) := by
  have hCT : Cᵀ = C := by simpa [Matrix.IsHermitian] using hC
  have hinvT : (C⁻¹)ᵀ = C⁻¹ := by rw [Matrix.transpose_nonsing_inv, hCT]
  have hsym (w : n → ℝ) : z ⬝ᵥ (C⁻¹ *ᵥ w) = (C⁻¹ *ᵥ z) ⬝ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinvT]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hsym]
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]; congr 1; ext i; congr 1; ext j
  rw [Finset.sum_comm]; congr 1; ext x; congr 1; ext y; ring

/-- Affine one-parameter covariance family $C(\theta) = C_0 + \theta \, dC$. -/
def linearCovFamily {n : Type*} (C₀ dC : Matrix n n ℝ) (θ : ℝ) : Matrix n n ℝ := C₀ + θ • dC

/-- Unfolding equation for `linearCovFamily`. -/
theorem linearCovFamily_def {n : Type*} (C₀ dC : Matrix n n ℝ) (θ : ℝ) :
    linearCovFamily C₀ dC θ = C₀ + θ • dC := by unfold linearCovFamily; rfl

private theorem hasDerivAt_linearCovFamily {n : Type*} (C₀ dC : Matrix n n ℝ) (θ : ℝ) (i j : n) :
    HasDerivAt (fun t ↦ linearCovFamily C₀ dC t i j) (dC i j) θ := by
  simpa [linearCovFamily_def] using ((hasDerivAt_id θ).smul_const (dC i j)).const_add (C₀ i j)

private theorem hasDerivAt_dataFit_of_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    {C : ℝ → Matrix n n ℝ} {dC : Matrix n n ℝ} {θ : ℝ}
    (hC : (C θ).PosDef) (hdC : ∀ i j, HasDerivAt (fun t ↦ C t i j) (dC i j) θ) (z : n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * (z ⬝ᵥ ((C t)⁻¹ *ᵥ z)))
      ((1 / 2 : ℝ) * Matrix.trace (Matrix.vecMulVec ((C θ)⁻¹ *ᵥ z) ((C θ)⁻¹ *ᵥ z) * dC)) θ := by
  rw [← dataFit_quadForm_eq_trace_outerProduct hC.isHermitian dC z]
  let Cθ := C θ
  let idCont : Continuous (id : Matrix n n ℝ → Matrix n n ℝ) := continuous_id
  have hcont_C : ContinuousAt C θ :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ (hdC i j).continuousAt
  have hdet_cont : ContinuousAt (fun t : ℝ ↦ (C t).det) θ :=
    idCont.matrix_det.continuousAt.comp hcont_C
  have hdet0 : Cθ.det ≠ 0 := hC.det_pos.ne'
  have hev_det : ∀ᶠ t in 𝓝 θ, (C t).det ≠ 0 := hdet_cont.eventually_ne hdet0
  have hinv_cont (i j : n) : ContinuousAt (fun t : ℝ ↦ (C t)⁻¹ i j) θ := by
    have hadj : ContinuousAt (fun t : ℝ ↦ (C t).adjugate i j) θ :=
      ((continuous_apply j).comp ((continuous_apply i).comp
        idCont.matrix_adjugate)).continuousAt.comp hcont_C
    have heq : (fun t : ℝ ↦ (C t)⁻¹ i j) = fun t ↦ (C t).det⁻¹ * (C t).adjugate i j := by
      funext t; simp [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]; exact (hdet_cont.inv₀ hdet0).mul hadj
  have hadd0 : Tendsto (fun h : ℝ ↦ θ + h) (𝓝[≠] 0) (𝓝 θ) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_id.const_add θ).tendsto (0 : ℝ))
  let diffQ (h : ℝ) : Matrix n n ℝ := Matrix.of fun i j ↦ h⁻¹ * (C (θ + h) i j - Cθ i j)
  have hslope (i j : n) : Tendsto (fun h : ℝ ↦ diffQ h i j) (𝓝[≠] 0) (𝓝 (dC i j)) := by
    simpa [diffQ, Cθ, smul_eq_mul] using hasDerivAt_iff_tendsto_slope_zero.mp (hdC i j)
  have hinv_tend (a j : n) : Tendsto (fun h : ℝ ↦ (C (θ + h))⁻¹ a j) (𝓝[≠] 0) (𝓝 (Cθ⁻¹ a j)) :=
    (hinv_cont a j).tendsto.comp hadd0
  have htend_sum (s : Finset n) (g : n → ℝ → ℝ) (g₀ : n → ℝ)
      (hg : ∀ i ∈ s, Tendsto (g i) (𝓝[≠] 0) (𝓝 (g₀ i))) :
      Tendsto (fun h ↦ ∑ i ∈ s, g i h) (𝓝[≠] 0) (𝓝 (∑ i ∈ s, g₀ i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simpa only [Finset.sum_insert ha] using
        (hg a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  have htend_quad : Tendsto (fun h : ℝ ↦
      (1 / 2 : ℝ) * (z ⬝ᵥ (((C (θ + h))⁻¹ * diffQ h * Cθ⁻¹) *ᵥ z))) (𝓝[≠] 0)
      (𝓝 ((1 / 2 : ℝ) * (z ⬝ᵥ ((Cθ⁻¹ * dC * Cθ⁻¹) *ᵥ z)))) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply]
    exact tendsto_const_nhds.mul (htend_sum Finset.univ _ _ fun a _ ↦
      tendsto_const_nhds.mul (htend_sum Finset.univ _ _ fun b _ ↦
        (htend_sum Finset.univ _ _ fun i _ ↦ (htend_sum Finset.univ _ _ fun j _ ↦
          (hinv_tend a j).mul (hslope j i)).mul tendsto_const_nhds).mul tendsto_const_nhds))
  rw [hasDerivAt_iff_tendsto_slope_zero]; refine htend_quad.congr' ?_
  filter_upwards [(hadd0.eventually hev_det).and self_mem_nhdsWithin] with h ⟨hdet_h, hh⟩
  let Ch := C (θ + h)
  have hCh_sub : Cθ - Ch = -(h • diffQ h) := by
    ext i j; simp only [Cθ, Ch, diffQ, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, mul_inv_cancel_left₀ hh]; ring
  have hdiff : Ch⁻¹ - Cθ⁻¹ = -(h • (Ch⁻¹ * diffQ h * Cθ⁻¹)) := by
    calc Ch⁻¹ - Cθ⁻¹ = Ch⁻¹ * (Cθ * Cθ⁻¹) - (Ch⁻¹ * Ch) * Cθ⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hdet0),
            Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hdet_h), Matrix.mul_one, Matrix.one_mul]
      _ = -(h • (Ch⁻¹ * diffQ h * Cθ⁻¹)) := by
          rw [← Matrix.mul_assoc, ← Matrix.sub_mul, ← Matrix.mul_sub, hCh_sub, Matrix.mul_neg,
            Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hq : -(1 / 2 : ℝ) * (z ⬝ᵥ (Ch⁻¹ *ᵥ z)) - -(1 / 2 : ℝ) * (z ⬝ᵥ (Cθ⁻¹ *ᵥ z)) =
      h * ((1 / 2 : ℝ) * (z ⬝ᵥ ((Ch⁻¹ * diffQ h * Cθ⁻¹) *ᵥ z))) := by
    calc -(1 / 2 : ℝ) * (z ⬝ᵥ (Ch⁻¹ *ᵥ z)) - -(1 / 2 : ℝ) * (z ⬝ᵥ (Cθ⁻¹ *ᵥ z))
        = -(1 / 2 : ℝ) * (z ⬝ᵥ ((Ch⁻¹ - Cθ⁻¹) *ᵥ z)) := by
          simp only [Matrix.sub_mulVec, dotProduct_sub]; ring
      _ = h * ((1 / 2 : ℝ) * (z ⬝ᵥ ((Ch⁻¹ * diffQ h * Cθ⁻¹) *ᵥ z))) := by
          rw [hdiff]; simp only [Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_neg,
            dotProduct_smul, smul_eq_mul]; ring
  rw [smul_eq_mul, hq, inv_mul_cancel_left₀ hh]

/-- Directional derivative of $-\frac{1}{2}\mathbf{z}^T (C_0 + t \, dC)^{-1} \mathbf{z}$ along an
affine covariance family (`\eqref{eqtheta}`). -/
theorem hasDerivAt_dataFit_linearCovFamily {n : Type*} [Fintype n] [DecidableEq n]
    (C₀ dC : Matrix n n ℝ) {θ : ℝ} (hC : (linearCovFamily C₀ dC θ).PosDef) (z : n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(1 / 2 : ℝ) * (z ⬝ᵥ ((linearCovFamily C₀ dC t)⁻¹ *ᵥ z)))
      ((1 / 2 : ℝ) * Matrix.trace (Matrix.vecMulVec ((linearCovFamily C₀ dC θ)⁻¹ *ᵥ z)
        ((linearCovFamily C₀ dC θ)⁻¹ *ᵥ z) * dC)) θ :=
  hasDerivAt_dataFit_of_hasDerivAt hC (hasDerivAt_linearCovFamily C₀ dC θ) z

section LogDetDeriv
open scoped Matrix.Norms.Operator

private theorem hasDerivAt_log_det_of_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    {C : ℝ → Matrix n n ℝ} {dC : Matrix n n ℝ} {θ : ℝ}
    (hC : (C θ).PosDef) (hdC : ∀ i j, HasDerivAt (fun t ↦ C t i j) (dC i j) θ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (C t).det) (Matrix.trace ((C θ)⁻¹ * dC)) θ := by
  let rowsToMatrix : (n → n → ℝ) →L[ℝ] Matrix n n ℝ :=
    ⟨(Matrix.ofLinearEquiv ℝ).toLinearMap, by simpa only [LinearMap.toFun_eq_coe,
      LinearEquiv.coe_toLinearMap, Matrix.coe_ofLinearEquiv, id_eq] using
      (continuous_id : Continuous (fun M : n → n → ℝ ↦ M)).matrixOf⟩
  have rowsToMatrix_apply (M : n → n → ℝ) : rowsToMatrix M = Matrix.of M := by
    simpa only [LinearEquiv.coe_toLinearMap, Matrix.coe_ofLinearEquiv] using
      congrFun (ContinuousLinearMap.coe_mk' (Matrix.ofLinearEquiv ℝ).toLinearMap _) M
  let D : ℝ →L[ℝ] n → n → ℝ := ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dC i j)
  have hC_pi : HasFDerivAt (fun t : ℝ ↦ fun i j ↦ C t i j) D θ :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_pi.mpr fun j ↦ (hdC i j).hasFDerivAt
  have hC_mat : HasDerivAt C dC θ := by
    have hD1 : rowsToMatrix (D 1) = dC := by rw [rowsToMatrix_apply]; ext i j; simp [D]
    rw [← hD1]; exact (rowsToMatrix.hasFDerivAt.comp θ hC_pi).hasDerivAt
  have hlog : HasFDerivAt (fun M : Matrix n n ℝ ↦ Real.log M.det)
      ((⟨Matrix.traceLinearMap n ℝ ℝ, continuous_id.matrix_trace⟩ : Matrix n n ℝ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.mul ℝ (Matrix n n ℝ) (C θ)⁻¹)) (C θ) := by
    have h := (Matrix.hasFDerivAt_det (IsUnit.mk0 _ hC.det_pos.ne')).log hC.det_pos.ne'
    rwa [smul_smul, inv_mul_cancel₀ hC.det_pos.ne', one_smul] at h
  exact hlog.comp_hasDerivAt θ hC_mat

end LogDetDeriv

/-- Derivative of $\log\det(C_0 + t \, dC)$ at $\theta$ where $C_0 + \theta \, dC \succ 0$, equal
to $\mathrm{Tr}((C_0 + \theta \, dC)^{-1} dC)$. -/
theorem hasDerivAt_log_det_linearCovFamily {n : Type*} [Fintype n] [DecidableEq n]
    (C₀ dC : Matrix n n ℝ) {θ : ℝ} (hC : (linearCovFamily C₀ dC θ).PosDef) :
    HasDerivAt (fun t : ℝ ↦ Real.log (linearCovFamily C₀ dC t).det)
      (Matrix.trace ((linearCovFamily C₀ dC θ)⁻¹ * dC)) θ :=
  hasDerivAt_log_det_of_hasDerivAt hC (hasDerivAt_linearCovFamily C₀ dC θ)

private theorem nlml_trace_gradient_theta {n : Type*} [Fintype n] [DecidableEq n]
    (C dC : Matrix n n ℝ) (z : n → ℝ) :
    (1 / 2 : ℝ) * Matrix.trace (Matrix.vecMulVec (C⁻¹ *ᵥ z) (C⁻¹ *ᵥ z) * dC) -
      (1 / 2 : ℝ) * Matrix.trace (C⁻¹ * dC) =
      (1 / 2 : ℝ) * Matrix.trace ((Matrix.vecMulVec (C⁻¹ *ᵥ z) (C⁻¹ *ᵥ z) - C⁻¹) * dC) := by
  rw [Matrix.sub_mul, Matrix.trace_sub]; ring

private theorem nlml_trace_gradient_sigma {n : Type*} [Fintype n] [DecidableEq n]
    (C : Matrix n n ℝ) (σ : ℝ) (z : n → ℝ) :
    (1 / 2 : ℝ) * Matrix.trace
        ((Matrix.vecMulVec (C⁻¹ *ᵥ z) (C⁻¹ *ᵥ z) - C⁻¹) * ((2 * σ) • (1 : Matrix n n ℝ))) =
      Matrix.trace (Matrix.vecMulVec (C⁻¹ *ᵥ z) (C⁻¹ *ᵥ z) - C⁻¹) * σ := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]; ring

/-- Derivative of `-negLogMarginalLikelihood (C t) z` along any entrywise differentiable covariance
family `C : ℝ → Matrix n n ℝ` at `θ` with `(C θ).PosDef` (`\eqref{eqtheta}`). -/
theorem hasDerivAt_neg_negLogMarginalLikelihood_of_hasDerivAt {n : Type*}
    [Fintype n] [DecidableEq n] {C : ℝ → Matrix n n ℝ} {dC : Matrix n n ℝ} {θ : ℝ}
    (hC : (C θ).PosDef) (hdC : ∀ i j, HasDerivAt (fun t ↦ C t i j) (dC i j) θ) (z : n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ -negLogMarginalLikelihood (C t) z) ((1 / 2 : ℝ) *
      Matrix.trace ((Matrix.vecMulVec ((C θ)⁻¹ *ᵥ z) ((C θ)⁻¹ *ᵥ z) - (C θ)⁻¹) * dC)) θ := by
  rw [← nlml_trace_gradient_theta (C θ) dC z]
  have hfit := hasDerivAt_dataFit_of_hasDerivAt hC hdC z
  have hlog := (hasDerivAt_log_det_of_hasDerivAt hC hdC).const_mul (1 / 2 : ℝ)
  refine ((hfit.sub hlog).sub_const
    (((Fintype.card n : ℝ) / 2) * Real.log (2 * Real.pi))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [negLogMarginalLikelihood_def, Pi.sub_apply]; ring

/-- Derivative of `-negLogMarginalLikelihood (linearCovFamily C₀ dC t) z` along an affine
covariance family at `θ` with `(linearCovFamily C₀ dC θ).PosDef`. -/
theorem hasDerivAt_neg_negLogMarginalLikelihood_linearCovFamily {n : Type*}
    [Fintype n] [DecidableEq n] (C₀ dC : Matrix n n ℝ) {θ : ℝ}
    (hC : (linearCovFamily C₀ dC θ).PosDef) (z : n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ -negLogMarginalLikelihood (linearCovFamily C₀ dC t) z)
      ((1 / 2 : ℝ) * Matrix.trace ((Matrix.vecMulVec ((linearCovFamily C₀ dC θ)⁻¹ *ᵥ z)
        ((linearCovFamily C₀ dC θ)⁻¹ *ᵥ z) - (linearCovFamily C₀ dC θ)⁻¹) * dC)) θ :=
  hasDerivAt_neg_negLogMarginalLikelihood_of_hasDerivAt hC (hasDerivAt_linearCovFamily C₀ dC θ) z

/-- Entrywise derivative of `datasetForceCov (K t) Xdata` with respect to hyperparameter `t`. -/
theorem hasDerivAt_datasetForceCov {d N₁ N₂ M L : ℕ} {K : ℝ → SpeciesPair → ℝ → ℝ → ℝ}
    {dK : SpeciesPair → ℝ → ℝ → ℝ} {θ : ℝ}
    (hdK : ∀ pq r r', HasDerivAt (fun t ↦ K t pq r r') (dK pq r r') θ)
    (Xdata : Fin M → Fin L → StateVec d N₁ N₂) (idx idx' : ObsIdx d N₁ N₂ M L) :
    HasDerivAt (fun t ↦ datasetForceCov (K t) Xdata idx idx')
      (datasetForceCov dK Xdata idx idx') θ := by
  rcases idx with ⟨⟨m, l⟩, ⟨i, α⟩⟩; rcases idx' with ⟨⟨m', l'⟩, ⟨j, β⟩⟩
  have hspec (s : Fin 2) (i₀ j₀ : AgentIdx N₁ N₂) :
      HasDerivAt (fun t ↦ speciesForceCov (K t) (Xdata m l) (Xdata m' l') s i₀ j₀ α β)
        (speciesForceCov dK (Xdata m l) (Xdata m' l') s i₀ j₀ α β) θ := by
    simp only [speciesForceCov_def]
    exact HasDerivAt.const_mul _ ((HasDerivAt.fun_sum fun k₁ _ ↦
      HasDerivAt.fun_sum fun k₁' _ ↦ (hdK (s, 0) _ _).mul_const _).add
      (HasDerivAt.fun_sum fun k₂ _ ↦ HasDerivAt.fun_sum fun k₂' _ ↦ (hdK (s, 1) _ _).mul_const _))
  cases i <;> cases j
  · simpa only [datasetForceCov_apply, forceCovBlock_inl_inl] using hspec 0 _ _
  · simp only [datasetForceCov_apply, forceCovBlock_inl_inr]; exact hasDerivAt_const θ 0
  · simp only [datasetForceCov_apply, forceCovBlock_inr_inl]; exact hasDerivAt_const θ 0
  · simpa only [datasetForceCov_apply, forceCovBlock_inr_inr] using hspec 1 _ _

/-- Kernel-hyperparameter log marginal likelihood gradient (`\eqref{eqtheta}`): for a parameterized
kernel family `K : ℝ → SpeciesPair → ℝ → ℝ → ℝ` with derivative `dK` at `θ` and
`(datasetNoisyCov (K θ) Xdata σ).PosDef`, the derivative of `-gpNegLogMarginalLikelihood` is
$\frac{1}{2}\mathrm{Tr}((\boldsymbol{\gamma}\boldsymbol{\gamma}^T - C^{-1})\,
\partial_\theta K_{\boldsymbol{\phi}}(\mathbb{X}, \mathbb{X}; \boldsymbol{\theta}))$. -/
theorem hasDerivAt_neg_gpNegLogMarginalLikelihood_theta {d N₁ N₂ M L : ℕ}
    {K : ℝ → SpeciesPair → ℝ → ℝ → ℝ} {dK : SpeciesPair → ℝ → ℝ → ℝ} {θ : ℝ}
    {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hC : (datasetNoisyCov (K θ) Xdata σ).PosDef)
    (hdK : ∀ pq r r', HasDerivAt (fun t ↦ K t pq r r') (dK pq r r') θ)
    (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    HasDerivAt (fun t : ℝ ↦ -gpNegLogMarginalLikelihood (K t) Xdata σ Zdata)
      ((1 / 2 : ℝ) * Matrix.trace ((Matrix.vecMulVec ((datasetNoisyCov (K θ) Xdata σ)⁻¹ *ᵥ Zdata)
        ((datasetNoisyCov (K θ) Xdata σ)⁻¹ *ᵥ Zdata) - (datasetNoisyCov (K θ) Xdata σ)⁻¹) *
        datasetForceCov dK Xdata)) θ := by
  simp only [gpNegLogMarginalLikelihood_def]
  refine hasDerivAt_neg_negLogMarginalLikelihood_of_hasDerivAt
    (C := fun t ↦ datasetNoisyCov (K t) Xdata σ) hC (fun idx idx' ↦ ?_) Zdata
  simpa only [datasetNoisyCov_apply, add_zero] using (hasDerivAt_datasetForceCov hdK Xdata idx
    idx').add_const (σ ^ 2 * if idx = idx' then (1 : ℝ) else 0)

/-- Noise-parameter log marginal likelihood gradient (`\eqref{eqsigma}`): when
`(datasetNoisyCov K Xdata σ).PosDef`, the derivative of
`s ↦ -gpNegLogMarginalLikelihood K Xdata s Zdata` at `σ` is
$\mathrm{Tr}(\boldsymbol{\gamma}\boldsymbol{\gamma}^T - C^{-1}) \sigma$. -/
theorem hasDerivAt_neg_gpNegLogMarginalLikelihood_sigma {d N₁ N₂ M L : ℕ}
    {K : SpeciesPair → ℝ → ℝ → ℝ} {Xdata : Fin M → Fin L → StateVec d N₁ N₂} {σ : ℝ}
    (hC : (datasetNoisyCov K Xdata σ).PosDef) (Zdata : ObsIdx d N₁ N₂ M L → ℝ) :
    HasDerivAt (fun s : ℝ ↦ -gpNegLogMarginalLikelihood K Xdata s Zdata)
      (Matrix.trace (Matrix.vecMulVec ((datasetNoisyCov K Xdata σ)⁻¹ *ᵥ Zdata)
        ((datasetNoisyCov K Xdata σ)⁻¹ *ᵥ Zdata) - (datasetNoisyCov K Xdata σ)⁻¹) * σ) σ := by
  rw [← nlml_trace_gradient_sigma (datasetNoisyCov K Xdata σ) σ Zdata]
  simp only [gpNegLogMarginalLikelihood_def]
  refine hasDerivAt_neg_negLogMarginalLikelihood_of_hasDerivAt
    (C := fun s ↦ datasetNoisyCov K Xdata s) hC (fun idx idx' ↦ ?_) Zdata
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * σ) σ := by simpa using hasDerivAt_pow 2 σ
  simpa only [datasetNoisyCov_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using
    (hsq.mul_const (if idx = idx' then (1 : ℝ) else 0)).const_add (datasetForceCov K Xdata idx idx')

end Papers.arxiv_2511_02053
