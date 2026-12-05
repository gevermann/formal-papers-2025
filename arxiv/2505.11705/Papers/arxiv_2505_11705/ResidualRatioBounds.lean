module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elías Moreno, J. J. Serrano-Pérez, F.
   Torres-Ruiz, "Consistency of Bayes factors for linear models", arXiv:2505.11705 (v1),
   https://arxiv.org/abs/2505.11705, DOI: https://doi.org/10.1007/s13398-024-01685-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11705.Defs
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Statistics.LinearModel.GaussianProjection
import PaperLib.Probability.Concentration.JohnsonLindenstrauss

/-!
# Canonical Linear Models, Exact Distributions, and Null-Model Tail Bounds

Canonical infinite-product probability spaces, full-rank canonical designs, exact chi-squared and
Gaussian inner-product laws, orthogonal projection decompositions of $\mathcal{B}_{p0}$, and
finite-sample null-model tail bounds (proved under standard Lean axioms) for `arXiv:2505.11705v1`.

## Main declarations

- **Canonical sequence models**: `seqLaw`, `seqMeasure`, `nullSeqLaw`, `nullSeqMeasure`,
  `canonicalDesignMatrix`, `canonicalBeta`, and `noncentralityPseudoDistance` evaluations.
- **Exact distribution theory**: `hasLaw_standardized_linearModel`,
  `hasLaw_norm_sq_designSubspace_orthogonal_linearModel`,
  `hasLaw_norm_sq_centered_designSubspace_inf_linearModel`, `hasLaw_inner_linearModel`,
  `measureReal_abs_inner_linearModel_ge_le`, and `exists_beta_nullModelLaw_eq_linearModelLaw`.
- **Finite-sample null bounds**: `residualRatioStat_eq_decomp`,
  `measureReal_ge_le_of_hasLaw_chiSquared`,
  `measureReal_one_sub_residualRatioStat_ge_le_null`,
  `measureReal_card_mul_one_sub_residualRatioStat_ge_le_null`,
  `measureReal_residualRatioStat_neg_half_pow_ge_le_null`,
  `measureReal_scaled_one_sub_residualRatioStat_two_sided_le_null`, and
  `measureReal_scaled_one_sub_residualRatioStat_eps_le_null`.

## Source correspondence

From `Consistency_of_Bayes_factors_for_linear_models.tex`
(`arXiv:2505.11705v1`): Section 2 (`\label{mod}`), Lemma 1 (`\label{AdistrBp0}`), and
Appendix A.2 (`\label{secA2}`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2505_11705
/-! ### Section 1: Canonical Sequence Spaces and Full-Rank Designs -/

section CanonicalModels

section SeqMeasureDefs
variable (nSeq : ℕ → ℕ) {κSeq : ℕ → Type*} [∀ k, Fintype (κSeq k)]
  (XSeq : ∀ k, Matrix (Fin (nSeq k)) (κSeq k) ℝ) (βSeq : ∀ k, κSeq k → ℝ) (σSeq : ℕ → ℝ)

/-- Coordinate sampling law $\mathcal{N}_{n_k}(X_k \beta_k, \sigma_k^2 I_{n_k})$ at `k`. -/
def seqLaw (k : ℕ) : Measure (EuclideanSpace ℝ (Fin (nSeq k))) :=
  linearModelLaw (XSeq k) (βSeq k) (σSeq k)
lemma seqLaw_def (k : ℕ) :
    seqLaw nSeq XSeq βSeq σSeq k = linearModelLaw (XSeq k) (βSeq k) (σSeq k) := by rfl
/-- Each coordinate law `seqLaw nSeq XSeq βSeq σSeq k` is a probability measure. -/
instance instIsProbabilityMeasureSeqLaw (k : ℕ) :
    IsProbabilityMeasure (seqLaw nSeq XSeq βSeq σSeq k) := by rw [seqLaw_def]; infer_instance

/-- Canonical infinite-product probability measure on `(k : ℕ) → EuclideanSpace ℝ (Fin (nSeq k))`
for a sequence of normal linear regression models. -/
def seqMeasure : Measure ((k : ℕ) → EuclideanSpace ℝ (Fin (nSeq k))) :=
  Measure.infinitePi (seqLaw nSeq XSeq βSeq σSeq)
lemma seqMeasure_def :
    seqMeasure nSeq XSeq βSeq σSeq = Measure.infinitePi (seqLaw nSeq XSeq βSeq σSeq) := by rfl
/-- `seqMeasure nSeq XSeq βSeq σSeq` is a probability measure. -/
instance instIsProbabilityMeasureSeqMeasure : IsProbabilityMeasure
    (seqMeasure nSeq XSeq βSeq σSeq) := by rw [seqMeasure_def]; infer_instance

/-- Coordinate evaluation `ω ↦ ω k` under `seqMeasure` has exact law
`linearModelLaw (XSeq k) (βSeq k) (σSeq k)`. -/
theorem hasLaw_eval_seqMeasure (k : ℕ) :
    HasLaw (fun ω : (j : ℕ) → EuclideanSpace ℝ (Fin (nSeq j)) ↦ ω k)
      (linearModelLaw (XSeq k) (βSeq k) (σSeq k)) (seqMeasure nSeq XSeq βSeq σSeq) := by
  rw [seqMeasure_def, ← seqLaw_def]
  exact ⟨(measurable_pi_apply k).aemeasurable,
    (measurePreserving_eval_infinitePi (seqLaw nSeq XSeq βSeq σSeq) k).map_eq⟩
end SeqMeasureDefs

section NullSeqMeasureDefs
variable (nSeq : ℕ → ℕ) (αSeq σSeq : ℕ → ℝ)

/-- Coordinate intercept-only null sampling law $\mathcal{N}_{n_k}(\alpha_k \mathbf{1},
\sigma_k^2 I_{n_k})$ at index `k`. -/
def nullSeqLaw (k : ℕ) : Measure (EuclideanSpace ℝ (Fin (nSeq k))) :=
  nullModelLaw (Fin (nSeq k)) (αSeq k) (σSeq k)
lemma nullSeqLaw_def (k : ℕ) :
    nullSeqLaw nSeq αSeq σSeq k = nullModelLaw (Fin (nSeq k)) (αSeq k) (σSeq k) := by rfl
/-- Each coordinate law `nullSeqLaw nSeq αSeq σSeq k` is a probability measure. -/
instance instIsProbabilityMeasureNullSeqLaw (k : ℕ) :
    IsProbabilityMeasure (nullSeqLaw nSeq αSeq σSeq k) := by rw [nullSeqLaw_def]; infer_instance

/-- Canonical infinite-product probability measure on `(k : ℕ) → EuclideanSpace ℝ (Fin (nSeq k))`
for a sequence of intercept-only null models. -/
def nullSeqMeasure : Measure ((k : ℕ) → EuclideanSpace ℝ (Fin (nSeq k))) :=
  Measure.infinitePi (nullSeqLaw nSeq αSeq σSeq)
lemma nullSeqMeasure_def :
    nullSeqMeasure nSeq αSeq σSeq = Measure.infinitePi (nullSeqLaw nSeq αSeq σSeq) := by rfl
/-- `nullSeqMeasure nSeq αSeq σSeq` is a probability measure. -/
instance instIsProbabilityMeasureNullSeqMeasure : IsProbabilityMeasure
    (nullSeqMeasure nSeq αSeq σSeq) := by rw [nullSeqMeasure_def]; infer_instance

/-- Coordinate evaluation `ω ↦ ω k` under `nullSeqMeasure` has exact law
`nullModelLaw (Fin (nSeq k)) (αSeq k) (σSeq k)`. -/
theorem hasLaw_eval_nullSeqMeasure (k : ℕ) :
    HasLaw (fun ω : (j : ℕ) → EuclideanSpace ℝ (Fin (nSeq j)) ↦ ω k)
      (nullModelLaw (Fin (nSeq k)) (αSeq k) (σSeq k)) (nullSeqMeasure nSeq αSeq σSeq) := by
  rw [nullSeqMeasure_def, ← nullSeqLaw_def]
  exact ⟨(measurable_pi_apply k).aemeasurable,
    (measurePreserving_eval_infinitePi (nullSeqLaw nSeq αSeq σSeq) k).map_eq⟩
end NullSeqMeasureDefs

/-- Canonical `n × (p + 1)` design matrix whose column `0` is all ones and whose columns `1..p`
are standard basis vectors `e_1, ..., e_p`. -/
def canonicalDesignMatrix (n p : ℕ) : Matrix (Fin n) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then 1 else if i.1 = j.1 then 1 else 0
lemma canonicalDesignMatrix_def (n p : ℕ) : canonicalDesignMatrix n p =
    Matrix.of fun i j ↦ if j = 0 then 1 else if i.1 = j.1 then 1 else 0 := by rfl
@[simp, grind =] lemma canonicalDesignMatrix_apply (n p : ℕ) (i : Fin n) (j : Fin (p + 1)) :
    canonicalDesignMatrix n p i j = if j = 0 then 1 else if i.1 = j.1 then 1 else 0 := by rfl

/-- The all-ones vector always lies in `designSubspace (canonicalDesignMatrix n p)`. -/
theorem onesVec_mem_designSubspace_canonicalDesignMatrix (n p : ℕ) :
    onesVec (Fin n) ∈ designSubspace (canonicalDesignMatrix n p) :=
  onesVec_mem_designSubspace_of_intercept_col ⟨0, fun _ ↦ by simp⟩

/-- Whenever `p + 1 ≤ n`, `canonicalDesignMatrix n p` has full column rank. -/
theorem injective_mulVec_canonicalDesignMatrix {n p : ℕ} (hpn : p + 1 ≤ n) :
    Function.Injective (canonicalDesignMatrix n p).mulVec := by
  intro u v huv
  suffices h0 : ∀ w : Fin (p + 1) → ℝ, canonicalDesignMatrix n p *ᵥ w = 0 → w = 0 from
    sub_eq_zero.mp (h0 (u - v) (by rw [Matrix.mulVec_sub, huv, sub_self]))
  intro w hw
  have hmul : ∀ i : Fin n, w 0 + ∑ k : Fin p,
      (if i.1 = k.1 + 1 then (1 : ℝ) else 0) * w k.succ = 0 := fun i ↦ by
    have hi := congrFun hw i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at hi
    simpa [canonicalDesignMatrix_apply] using hi
  have hw0 : w 0 = 0 := by simpa using hmul ⟨0, by omega⟩
  ext j; induction j using Fin.cases with
  | zero => exact hw0
  | succ k =>
    have hk := hmul ⟨k.1 + 1, by omega⟩
    rw [hw0, zero_add, Finset.sum_eq_single k
      (fun m _ hm ↦ by simp [show k.1 ≠ m.1 from fun h ↦ hm (Fin.ext h.symm)])
      (fun h ↦ absurd (Finset.mem_univ k) h)] at hk
    simpa using hk

/-- Canonical sparse coefficient vector placing `a` in coordinate `1` (when `1 ≤ p`) and `0`
elsewhere. -/
def canonicalBeta (p : ℕ) (a : ℝ) : Fin (p + 1) → ℝ := fun j ↦ if j.1 = 1 then a else 0
lemma canonicalBeta_def (p : ℕ) (a : ℝ) :
    canonicalBeta p a = fun j ↦ if j.1 = 1 then a else 0 := by rfl
@[simp, grind =] lemma canonicalBeta_apply (p : ℕ) (a : ℝ) (j : Fin (p + 1)) :
    canonicalBeta p a j = if j.1 = 1 then a else 0 := by rfl

/-- Explicit image of `canonicalBeta p a` under `canonicalDesignMatrix n p` when `1 ≤ p`. -/
theorem canonicalDesignMatrix_mulVec_canonicalBeta {n p : ℕ} (hp : 1 ≤ p) (a : ℝ) (i : Fin n) :
    (canonicalDesignMatrix n p *ᵥ canonicalBeta p a) i = if i.1 = 1 then a else 0 := by
  let j₁ : Fin (p + 1) := ⟨1, by omega⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₁
    (fun j _ hj ↦ by simp [canonicalBeta_apply, show j.1 ≠ 1 from fun h ↦ hj (Fin.ext h)])
    (fun h ↦ absurd (Finset.mem_univ j₁) h)]
  simp [canonicalDesignMatrix_apply, canonicalBeta_apply, j₁,
    show j₁ ≠ 0 from fun h ↦ absurd (congrArg Fin.val h) (by simp [j₁])]

private lemma mulVec_mem_designSubspace {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (β : κ → ℝ) : WithLp.toLp 2 (X *ᵥ β) ∈ designSubspace X :=
  (mem_designSubspace_iff X _).mpr ⟨WithLp.toLp 2 β, WithLp.ofLp_injective 2 (by
    rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp])⟩

/-- Exact formula for `noncentralityPseudoDistance` on `(canonicalDesignMatrix n p,
canonicalBeta p a)` when `1 ≤ p` and `p + 1 ≤ n`. -/
theorem noncentralityPseudoDistance_canonicalDesignMatrix_canonicalBeta {n p : ℕ}
    (hp : 1 ≤ p) (hpn : p + 1 ≤ n) (a σ : ℝ) :
    noncentralityPseudoDistance (canonicalDesignMatrix n p) (canonicalBeta p a) σ =
      a ^ 2 * ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * σ ^ 2) := by
  set X := canonicalDesignMatrix n p; set β := canonicalBeta p a
  set y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (X *ᵥ β); let i₁ : Fin n := ⟨1, by omega⟩
  have hhat : (hatMatrix X).toEuclideanLin y = y := by
    rw [toEuclideanLin_hatMatrix_apply (injective_mulVec_canonicalDesignMatrix hpn),
      Submodule.starProjection_eq_self_iff.mpr (mulVec_mem_designSubspace X β)]
  have hy_val : ∀ i : Fin n, y i = if i = i₁ then a else 0 := fun i ↦ by
    change (X *ᵥ β) i = _
    rw [canonicalDesignMatrix_mulVec_canonicalBeta hp a i]; simp [i₁, Fin.ext_iff]
  have hsum : ∀ f : Fin n → ℝ, ∑ j, y j * f j = a * f i₁ := fun f ↦
    (Finset.sum_eq_single i₁ (fun j _ hj ↦ by simp [hy_val j, hj])
      (fun h ↦ absurd (Finset.mem_univ i₁) h)).trans (by simp [hy_val])
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hproj : ((interceptProjMatrix (Fin n)).toEuclideanLin y) i₁ = (n : ℝ)⁻¹ * a := by
    have hi := congrFun (Matrix.ofLp_toLpLin 2 2 (interceptProjMatrix (Fin n)) y) i₁
    rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] at hi
    simpa [← Finset.mul_sum, show ∑ j, y j = a by simpa using hsum (fun _ ↦ 1)] using hi
  have hy_sq : ⟪y, y⟫ = a ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, hsum y.ofLp, hy_val i₁]
    simp [sq]
  have hy_proj : ⟪y, (interceptProjMatrix (Fin n)).toEuclideanLin y⟫ = a ^ 2 / (n : ℝ) := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      hsum _, hproj]
    ring
  rw [noncentralityPseudoDistance_def, map_sub, LinearMap.sub_apply, hhat, inner_sub_right,
    hy_sq, hy_proj, Fintype.card_fin]
  field_simp [hn_pos.ne']

/-- Exact formula for `paperPseudoDistance` on `(canonicalDesignMatrix n p, canonicalBeta p a)`
when `1 ≤ p` and `p + 1 ≤ n`. -/
theorem paperPseudoDistance_canonicalDesignMatrix_canonicalBeta {n p : ℕ}
    (hp : 1 ≤ p) (hpn : p + 1 ≤ n) (a σ : ℝ) :
    paperPseudoDistance (canonicalDesignMatrix n p) (canonicalBeta p a) σ =
      a ^ 2 * ((n : ℝ) - 1) / (2 * (n : ℝ) ^ 2 * σ ^ 2) := by
  have h := noncentralityPseudoDistance_canonicalDesignMatrix_canonicalBeta hp hpn a σ
  rw [noncentralityPseudoDistance_eq_two_mul_paperPseudoDistance] at h
  linarith only [h, show a ^ 2 * ((n : ℝ) - 1) / ((n : ℝ) ^ 2 * σ ^ 2) =
      2 * (a ^ 2 * ((n : ℝ) - 1) / (2 * (n : ℝ) ^ 2 * σ ^ 2)) by ring]

end CanonicalModels

/-! ### Section 2: Exact Chi-Squared and Gaussian Inner-Product Laws -/

section ExactDistributions

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace Ω] {P : Measure Ω}

/-- Standardizing `Y ~ linearModelLaw X β σ` via `ω ↦ σ⁻¹ • (Y ω - WithLp.toLp 2 (X *ᵥ β))`
yields a standard isotropic Gaussian vector `stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem hasLaw_standardized_linearModel [DecidableEq ι] {X : Matrix ι κ ℝ} {β : κ → ℝ} {σ : ℝ}
    {Y : Ω → EuclideanSpace ℝ ι} (hY : HasLaw Y (linearModelLaw X β σ) P) (hσ : σ ≠ 0) :
    HasLaw (fun ω ↦ σ⁻¹ • (Y ω - WithLp.toLp 2 (X *ᵥ β)))
      (stdGaussian (EuclideanSpace ℝ ι)) P := by
  let μ := WithLp.toLp 2 (X *ᵥ β); let g := fun y : EuclideanSpace ℝ ι ↦ σ⁻¹ • (y - μ)
  have hg : Measurable g := by fun_prop
  have hmap : (linearModelLaw X β σ).map g = stdGaussian (EuclideanSpace ℝ ι) := by
    rw [← linearModelLaw_eq_map_stdGaussian, Measure.map_map hg (by fun_prop),
      show g ∘ (fun z : EuclideanSpace ℝ ι ↦ μ + σ • z) = id by
        ext z i; simp [g, μ, smul_eq_mul, inv_mul_cancel_left₀ hσ], Measure.map_id]
  exact (HasLaw.mk hg.aemeasurable hmap).comp hY

private lemma hasLaw_norm_sq_starProjection_linearModel [DecidableEq ι] {X : Matrix ι κ ℝ}
    {β : κ → ℝ} {σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι} (hY : HasLaw Y (linearModelLaw X β σ) P)
    (hσ : σ ≠ 0) (W : Submodule ℝ (EuclideanSpace ℝ ι)) :
    HasLaw (fun ω ↦ ‖W.starProjection (Y ω - WithLp.toLp 2 (X *ᵥ β))‖ ^ 2 / σ ^ 2)
      (chiSquaredMeasure (Module.finrank ℝ ↥W)) P := by
  have h := (HasLaw.mk (by fun_prop) (Submodule.map_norm_sq_starProjection_stdGaussian W)).comp
    (hasLaw_standardized_linearModel hY hσ)
  rwa [show (fun ω ↦ ‖W.starProjection (Y ω - WithLp.toLp 2 (X *ᵥ β))‖ ^ 2 / σ ^ 2) =
      (fun x ↦ ‖W.starProjection x‖ ^ 2) ∘ fun ω ↦ σ⁻¹ • (Y ω - WithLp.toLp 2 (X *ᵥ β)) from
    funext fun ω ↦ by simp [map_smul, norm_smul, mul_pow, inv_pow, div_eq_inv_mul]]

/-- Under `HasLaw Y (linearModelLaw X β σ) P` with full column rank and `σ ≠ 0`, the scaled
residual sum of squares has exact law `chiSquaredMeasure (Fintype.card ι - Fintype.card κ)`. -/
theorem hasLaw_norm_sq_designSubspace_orthogonal_linearModel [DecidableEq ι] [DecidableEq κ]
    {X : Matrix ι κ ℝ} {β : κ → ℝ} {σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (linearModelLaw X β σ) P) (hX : Function.Injective X.mulVec) (hσ : σ ≠ 0) :
    HasLaw (fun ω ↦ ‖(designSubspace X)ᗮ.starProjection (Y ω)‖ ^ 2 / σ ^ 2)
      (chiSquaredMeasure ((Fintype.card ι - Fintype.card κ : ℕ) : ℝ)) P := by
  have h := hasLaw_norm_sq_starProjection_linearModel hY hσ (designSubspace X)ᗮ
  rw [finrank_designSubspace_orthogonal hX] at h
  rwa [show (fun ω ↦ ‖(designSubspace X)ᗮ.starProjection (Y ω)‖ ^ 2 / σ ^ 2) = fun ω ↦
      ‖(designSubspace X)ᗮ.starProjection (Y ω - WithLp.toLp 2 (X *ᵥ β))‖ ^ 2 / σ ^ 2 from
    funext fun ω ↦ by rw [map_sub, Submodule.starProjection_orthogonal_apply_eq_zero
      (mulVec_mem_designSubspace X β), sub_zero]]

/-- Under `HasLaw Y (linearModelLaw X β σ) P` with `[Nonempty ι]`, full column rank,
`onesVec ι ∈ designSubspace X`, and `σ ≠ 0`, the centered between-model sum of squares has exact
law `chiSquaredMeasure (Fintype.card κ - 1)`. -/
theorem hasLaw_norm_sq_centered_designSubspace_inf_linearModel [DecidableEq ι] [DecidableEq κ]
    [Nonempty ι] {X : Matrix ι κ ℝ} {β : κ → ℝ} {σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (linearModelLaw X β σ) P) (hX : Function.Injective X.mulVec)
    (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0) :
    HasLaw (fun ω ↦ ‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection
        (Y ω - WithLp.toLp 2 (X *ᵥ β))‖ ^ 2 / σ ^ 2)
      (chiSquaredMeasure ((Fintype.card κ - 1 : ℕ) : ℝ)) P := by
  have h :=
    hasLaw_norm_sq_starProjection_linearModel hY hσ (designSubspace X ⊓ (interceptSubspace ι)ᗮ)
  rwa [finrank_designSubspace_inf_interceptSubspace_orthogonal hX h1] at h

/-- Under the null-mean condition `(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection
(WithLp.toLp 2 (X *ᵥ β)) = 0`, the uncentered between-model sum of squares has exact law
`chiSquaredMeasure (Fintype.card κ - 1)`. -/
theorem hasLaw_norm_sq_designSubspace_inf_linearModel_null [DecidableEq ι] [DecidableEq κ]
    [Nonempty ι] {X : Matrix ι κ ℝ} {β : κ → ℝ} {σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (linearModelLaw X β σ) P) (hX : Function.Injective X.mulVec)
    (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0)
    (h0 : (designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection
      (WithLp.toLp 2 (X *ᵥ β)) = 0) :
    HasLaw (fun ω ↦ ‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection (Y ω)‖ ^ 2 /
        σ ^ 2)
      (chiSquaredMeasure ((Fintype.card κ - 1 : ℕ) : ℝ)) P := by
  have h := hasLaw_norm_sq_centered_designSubspace_inf_linearModel hY hX h1 hσ
  rwa [show (fun ω ↦
        ‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection (Y ω)‖ ^ 2 / σ ^ 2) =
      fun ω ↦ ‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection
        (Y ω - WithLp.toLp 2 (X *ᵥ β))‖ ^ 2 / σ ^ 2 from
    funext fun ω ↦ by rw [map_sub, h0, sub_zero]]

/-- Under `stdGaussian (EuclideanSpace ℝ ι)`, the inner product `u ↦ ⟪u, v⟫` has law
`gaussianReal 0 (‖v‖₊ ^ 2)`. -/
theorem hasLaw_inner_stdGaussian (v : EuclideanSpace ℝ ι) :
    HasLaw (fun u : EuclideanSpace ℝ ι ↦ ⟪u, v⟫) (gaussianReal 0 (‖v‖₊ ^ 2))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hm : Measurable (fun u : EuclideanSpace ℝ ι ↦ ⟪u, v⟫) :=
    (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).measurable
  refine ⟨hm.aemeasurable, ?_⟩
  rw [← map_pi_eq_stdGaussian,
    Measure.map_map hm (PiLp.continuous_toLp 2 fun _ : ι ↦ ℝ).measurable,
    show ((fun u : EuclideanSpace ℝ ι ↦ ⟪u, v⟫) ∘ WithLp.toLp 2) =
        fun g : ι → ℝ ↦ ∑ j : ι, g j * v j from funext fun g ↦ by
      simp only [Function.comp_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _,
    (hasLaw_dotProduct_pi_gaussianReal v).map_eq]

/-- For `U ~ stdGaussian (EuclideanSpace ℝ ι)` and any submodule `W`,
`ω ↦ ⟪W.starProjection (U ω), v⟫` has law `gaussianReal 0 (‖W.starProjection v‖₊ ^ 2)`. -/
theorem hasLaw_inner_starProjection_stdGaussian {U : Ω → EuclideanSpace ℝ ι}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P)
    (W : Submodule ℝ (EuclideanSpace ℝ ι)) (v : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ ⟪W.starProjection (U ω), v⟫)
      (gaussianReal 0 (‖W.starProjection v‖₊ ^ 2)) P := by
  rw [show (fun ω ↦ ⟪W.starProjection (U ω), v⟫) = (fun u ↦ ⟪u, W.starProjection v⟫) ∘ U from
    funext fun ω ↦ Submodule.inner_starProjection_left_eq_right W (U ω) v]
  exact (hasLaw_inner_stdGaussian (W.starProjection v)).comp hU

/-- Exponential two-sided tail bound for a centered real Gaussian random variable. -/
theorem measureReal_abs_ge_le_exp_of_hasLaw_gaussianReal_zero {Z : Ω → ℝ} {v₀ : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal 0 v₀) P) {ε V : ℝ} (hε : 0 ≤ ε) (hvV : (v₀ : ℝ) ≤ V)
    (hV : 0 < V) : P.real {ω | ε ≤ |Z ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * V)) := by
  let _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hb1 : ∀ {W : Ω → ℝ}, HasLaw W (gaussianReal 0 v₀) P →
      P.real {ω | ε ≤ W ω} ≤ Real.exp (-ε ^ 2 / (2 * V)) := fun {W} hW ↦ by
    set t : ℝ := ε / V
    have hmgf : mgf W P t = Real.exp ((v₀ : ℝ) * t ^ 2 / 2) := by simpa using mgf_gaussianReal hW t
    refine ((measure_ge_le_exp_mul_mgf ε (div_nonneg hε hV.le)
      (mgf_pos_iff.mp (hmgf ▸ Real.exp_pos _))).trans_eq (by rw [hmgf, ← Real.exp_add])).trans
      (Real.exp_le_exp.mpr ((show -t * ε + (v₀ : ℝ) * t ^ 2 / 2 ≤ -t * ε + V * t ^ 2 / 2 by
        gcongr).trans_eq (by dsimp [t]; field_simp [hV.ne']; ring)))
  have hsub : {ω | ε ≤ |Z ω|} ⊆ {ω | ε ≤ Z ω} ∪ {ω | ε ≤ (-Z) ω} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq, mem_union, Pi.neg_apply] at hω ⊢
    rcases abs_cases (Z ω) with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact Or.inl (h ▸ hω); exact Or.inr (h ▸ hω)]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (by linarith only [hb1 hZ, hb1 (by simpa using gaussianReal_neg hZ)]))

/-- Exponential Gaussian inner-product tail bound for `⟪W.starProjection (U ω), v⟫` when
`U ~ stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem measureReal_abs_inner_starProjection_ge_le {U : Ω → EuclideanSpace ℝ ι}
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ ι)) P) (W : Submodule ℝ (EuclideanSpace ℝ ι))
    (v : EuclideanSpace ℝ ι) {ε V : ℝ} (hε : 0 ≤ ε) (hvV : ‖W.starProjection v‖ ^ 2 ≤ V)
    (hV : 0 < V) :
    P.real {ω | ε ≤ |⟪W.starProjection (U ω), v⟫|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * V)) :=
  measureReal_abs_ge_le_exp_of_hasLaw_gaussianReal_zero
    (hasLaw_inner_starProjection_stdGaussian hU W v) hε (by simpa using hvV) hV

/-- Under `HasLaw Y (linearModelLaw X β σ) P` and `σ ≠ 0`, `⟪Y ω - WithLp.toLp 2 (X *ᵥ β), v⟫`
has law `gaussianReal 0 (NNReal.mk (σ ^ 2) _ * ‖v‖₊ ^ 2)`. -/
theorem hasLaw_inner_linearModel [DecidableEq ι] {X : Matrix ι κ ℝ} {β : κ → ℝ} {σ : ℝ}
    {Y : Ω → EuclideanSpace ℝ ι} (hY : HasLaw Y (linearModelLaw X β σ) P) (hσ : σ ≠ 0)
    (v : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ ⟪Y ω - WithLp.toLp 2 (X *ᵥ β), v⟫)
      (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ) * ‖v‖₊ ^ 2)) P := by
  simpa [show (fun ω ↦ ⟪(fun ω' ↦ σ⁻¹ • (Y ω' - WithLp.toLp 2 (X *ᵥ β))) ω, v⟫ * σ) =
      fun ω ↦ ⟪Y ω - WithLp.toLp 2 (X *ᵥ β), v⟫ from
    funext fun ω ↦ by rw [real_inner_smul_left, mul_right_comm, inv_mul_cancel₀ hσ, one_mul],
    mul_zero] using gaussianReal_mul_const
      ((hasLaw_inner_stdGaussian v).comp (hasLaw_standardized_linearModel hY hσ)) σ

/-- Exponential Gaussian inner-product tail bound in `linearModelLaw X β σ`. -/
theorem measureReal_abs_inner_linearModel_ge_le [DecidableEq ι] {X : Matrix ι κ ℝ}
    {β : κ → ℝ} {σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι} (hY : HasLaw Y (linearModelLaw X β σ) P)
    (hσ : σ ≠ 0) (v : EuclideanSpace ℝ ι) {ε V : ℝ} (hε : 0 ≤ ε) (hvV : σ ^ 2 * ‖v‖ ^ 2 ≤ V)
    (hV : 0 < V) :
    P.real {ω | ε ≤ |⟪Y ω - WithLp.toLp 2 (X *ᵥ β), v⟫|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * V)) :=
  measureReal_abs_ge_le_exp_of_hasLaw_gaussianReal_zero (hasLaw_inner_linearModel hY hσ v) hε
    (by simpa using hvV) hV

/-- Whenever `onesVec ι ∈ designSubspace X`, `nullModelLaw ι α₀ σ` agrees with
`linearModelLaw X β₀ σ` for a coefficient vector `β₀` satisfying zero noncentrality. -/
theorem exists_beta_nullModelLaw_eq_linearModelLaw [DecidableEq ι] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (h1 : onesVec ι ∈ designSubspace X)
    (α₀ σ : ℝ) :
    ∃ β₀ : κ → ℝ, nullModelLaw ι α₀ σ = linearModelLaw X β₀ σ ∧
      (designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection (WithLp.toLp 2 (X *ᵥ β₀)) = 0 ∧
      noncentralityPseudoDistance X β₀ σ = 0 := by
  obtain ⟨u, hu⟩ := (mem_designSubspace_iff X (onesVec ι)).mp h1
  have hu_val : ∀ i : ι, (X *ᵥ u.ofLp) i = 1 := fun i ↦ by
    have hi := congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hu
    rwa [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, onesVec_apply] at hi
  have hproj : (designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection
      (WithLp.toLp 2 (X *ᵥ (α₀ • u.ofLp))) = 0 := by
    rw [show WithLp.toLp 2 (X *ᵥ (α₀ • u.ofLp)) = α₀ • onesVec ι from
        WithLp.ofLp_injective 2 (by ext i; simp [Matrix.mulVec_smul, hu_val i]),
      Submodule.starProjection_apply_eq_zero_iff]
    exact fun z hz ↦ real_inner_comm (α₀ • onesVec ι) z ▸
      (Submodule.mem_orthogonal _ z).mp hz.2 _ ((mem_interceptSubspace_iff _).mpr ⟨α₀, rfl⟩)
  refine ⟨α₀ • u.ofLp,
    nullModelLaw_eq_linearModelLaw (by ext i; simp [Matrix.mulVec_smul, hu_val i]) σ, hproj, ?_⟩
  simp [noncentralityPseudoDistance_eq_proj_norm_sq hX h1, hproj]

end ExactDistributions


section ChiSquaredTail

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Markov tail inequality for a random variable distributed as `chiSquaredMeasure d`. -/
theorem measureReal_ge_le_of_hasLaw_chiSquared {Q : Ω → ℝ} {d : ℝ}
    (hQ : HasLaw Q (chiSquaredMeasure d) P) (hd : 0 ≤ d) {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ Q ω} ≤ d / c := by
  have : IsProbabilityMeasure (chiSquaredMeasure d) := isProbabilityMeasure_chiSquaredMeasure hd
  let _ : IsProbabilityMeasure P := hQ.isProbabilityMeasure
  have hs : MeasurableSet {x : ℝ | c ≤ x} := measurableSet_le measurable_const measurable_id
  rcases hd.eq_or_lt' with rfl | hd_pos
  · rw [hQ.measureReal_eq hs, chiSquaredMeasure_zero, measureReal_def,
      Measure.dirac_apply' (0 : ℝ) hs, Set.indicator_of_notMem (by simp [not_le_of_gt hc]),
      ENNReal.toReal_zero]; positivity
  · have hint : Integrable (fun x : ℝ ↦ x) (chiSquaredMeasure d) := by
      simpa [Real.rpow_one] using (integrable_rpow_chiSquaredMeasure_iff hd_pos 1).mpr (by linarith)
    have hm := mul_meas_ge_le_integral_of_nonneg (ae_nonneg_chiSquaredMeasure d) hint c
    rw [integral_id_chiSquaredMeasure hd] at hm
    rw [hQ.measureReal_eq hs]; exact (le_div_iff₀' hc).mpr hm

end ChiSquaredTail

/-! ### Section 3: Finite-Sample Null-Model Tail Bounds -/

section FiniteSampleNullBounds

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private def nullQW {Ω : Type*} (X : Matrix ι κ ℝ) (σ : ℝ) (Y : Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    ℝ := ‖(designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection (Y ω)‖ ^ 2 / σ ^ 2

private def nullQR {Ω : Type*} (X : Matrix ι κ ℝ) (σ : ℝ) (Y : Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    ℝ := ‖(designSubspace X)ᗮ.starProjection (Y ω)‖ ^ 2 / σ ^ 2

private lemma residualRatioStat_eq_null_chiSq {Ω : Type*} {X : Matrix ι κ ℝ} {σ : ℝ}
    (hX : Function.Injective X.mulVec) (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0)
    (Y : Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    residualRatioStat X (Y ω) = nullQR X σ Y ω / (nullQW X σ Y ω + nullQR X σ Y ω) := by
  simp only [nullQW, nullQR, residualRatioStat_eq_proj_ratio hX h1, ← add_div,
    div_div_div_cancel_right₀ (pow_ne_zero 2 hσ)]

private lemma one_sub_div_add_self {a b : ℝ} (hb : 0 < b) (ha : 0 ≤ a) :
    1 - b / (a + b) = a / (a + b) := by
  field_simp [(by linarith only [ha, hb] : a + b ≠ 0)]; ring

/-- Orthogonal projection decomposition of `residualRatioStat X y` under `M_p`. -/
theorem residualRatioStat_eq_decomp [Nonempty ι] {X : Matrix ι κ ℝ} {β : κ → ℝ} {σ : ℝ}
    (hX : Function.Injective X.mulVec) (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0)
    (y : EuclideanSpace ℝ ι) :
    let μ := WithLp.toLp 2 (X *ᵥ β); let R := (designSubspace X)ᗮ
    let W := designSubspace X ⊓ (interceptSubspace ι)ᗮ; let v := W.starProjection μ
    let u := σ⁻¹ • (y - μ); let n := (Fintype.card ι : ℝ)
    residualRatioStat X y = (‖R.starProjection u‖ ^ 2 / n) /
      ((noncentralityPseudoDistance X β σ + (2 / (n * σ)) * ⟪u, v⟫ +
          ‖W.starProjection u‖ ^ 2 / n) + ‖R.starProjection u‖ ^ 2 / n) := by
  intro μ R W v u n
  have hden : 0 < n * σ ^ 2 := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (sq_pos_of_ne_zero hσ)
  have hy : y = μ + σ • u := by simp [u, smul_smul, mul_inv_cancel₀ hσ]
  have hR : ‖R.starProjection y‖ ^ 2 / (n * σ ^ 2) = ‖R.starProjection u‖ ^ 2 / n := by
    have h0 := Submodule.starProjection_orthogonal_apply_eq_zero (mulVec_mem_designSubspace X β)
    rw [show R.starProjection y = σ • R.starProjection u by
      (conv_lhs => rw [hy]); rw [map_add, map_smul, h0, zero_add], norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]; field_simp [hden.ne']
  have hW : ‖W.starProjection y‖ ^ 2 / (n * σ ^ 2) = noncentralityPseudoDistance X β σ +
      (2 / (n * σ)) * ⟪u, v⟫ + ‖W.starProjection u‖ ^ 2 / n := by
    (conv_lhs => rw [hy, map_add, map_smul])
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      real_inner_comm (W.starProjection u) v, Submodule.inner_starProjection_left_eq_right W u v,
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem W μ),
      noncentralityPseudoDistance_eq_proj_norm_sq hX h1]
    dsimp [v, μ, n]; field_simp [hden.ne']; ring
  rw [residualRatioStat_eq_proj_ratio hX h1, ← div_div_div_cancel_right₀ hden.ne', add_div, hR,
    hW]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma measureReal_null_chiSq_union [Nonempty ι]
    {X : Matrix ι κ ℝ} {β : κ → ℝ} {σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (linearModelLaw X β σ) P) (hX : Function.Injective X.mulVec)
    (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0)
    (h0 : (designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection
      (WithLp.toLp 2 (X *ᵥ β)) = 0)
    {E : Set Ω} {PW PR : ℝ → Prop} {bW bR : ℝ}
    (hsub : ∀ ω, ω ∈ E → ¬ PW (nullQW X σ Y ω) → ¬ PR (nullQR X σ Y ω) → False)
    (hbW : HasLaw (nullQW X σ Y) (chiSquaredMeasure ((Fintype.card κ - 1 : ℕ) : ℝ)) P →
      P.real {ω | PW (nullQW X σ Y ω)} ≤ bW)
    (hbR : HasLaw (nullQR X σ Y)
        (chiSquaredMeasure ((Fintype.card ι - Fintype.card κ : ℕ) : ℝ)) P →
      P.real {ω | PR (nullQR X σ Y ω)} ≤ bR) : P.real E ≤ bW + bR := by
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  refine (measureReal_mono (fun ω hω ↦ ?_)).trans ((measureReal_union_le _ _).trans (add_le_add
    (hbW (hasLaw_norm_sq_designSubspace_inf_linearModel_null hY hX h1 hσ h0))
    (hbR (hasLaw_norm_sq_designSubspace_orthogonal_linearModel hY hX hσ))))
  by_contra hnot; simp only [Set.mem_ofPred_eq, mem_union, not_or] at hnot
  exact hsub ω hω hnot.1 hnot.2

/-- Under `M_0`, finite-sample tail bound for `1 - residualRatioStat X (Y ω)` combining Markov's
inequality on the numerator `χ²_p` and a lower exponential chi-squared tail on the residual
`χ²_{n - p - 1}`. -/
theorem measureReal_one_sub_residualRatioStat_ge_le_null [Nonempty ι]
    {X : Matrix ι κ ℝ} {β : κ → ℝ} {σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (linearModelLaw X β σ) P) (hX : Function.Injective X.mulVec)
    (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0)
    (h0 : (designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection
      (WithLp.toLp 2 (X *ᵥ β)) = 0)
    (hcard : Fintype.card κ < Fintype.card ι) {c η : ℝ} (hc : 0 < c)
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    P.real {ω | c / ((1 - η) * ((Fintype.card ι - Fintype.card κ : ℕ) : ℝ)) ≤
        1 - residualRatioStat X (Y ω)} ≤
      ((Fintype.card κ - 1 : ℕ) : ℝ) / c +
        Real.exp (-((Fintype.card ι - Fintype.card κ : ℕ) : ℝ) * η ^ 2 / 4) := by
  set dR : ℕ := Fintype.card ι - Fintype.card κ
  have hdR_pos : (0 : ℝ) < (dR : ℝ) := Nat.cast_pos.mpr (by omega)
  refine measureReal_null_chiSq_union (PW := fun q ↦ c ≤ q) (PR := fun q ↦ q / (dR : ℝ) ≤ 1 - η)
    hY hX h1 hσ h0 (fun ω hω hW hR ↦ ?_)
    (fun hQW ↦ measureReal_ge_le_of_hasLaw_chiSquared hQW (Nat.cast_nonneg _) hc)
    (fun hQR ↦ hQR.chiSquared_div_le_le_exp_sq hdR_pos hη0 hη1)
  simp only [Set.mem_ofPred_eq, not_le] at hω hW hR
  have hden_pos : (1 - η) * (dR : ℝ) < nullQR X σ Y ω := (lt_div_iff₀ hdR_pos).mp hR
  have hQR_pos : 0 < nullQR X σ Y ω := lt_trans (mul_pos (sub_pos.mpr hη1) hdR_pos) hden_pos
  have hQW_nn : 0 ≤ nullQW X σ Y ω := by dsimp [nullQW]; positivity
  have hstat : 1 - residualRatioStat X (Y ω) =
      nullQW X σ Y ω / (nullQW X σ Y ω + nullQR X σ Y ω) :=
    by rw [residualRatioStat_eq_null_chiSq hX h1 hσ, one_sub_div_add_self hQR_pos hQW_nn]
  have hle1 : nullQW X σ Y ω / (nullQW X σ Y ω + nullQR X σ Y ω) ≤
      nullQW X σ Y ω / nullQR X σ Y ω :=
    div_le_div_of_nonneg_left hQW_nn hQR_pos (by linarith only [hQW_nn])
  have hle2 := (div_lt_div_of_pos_right hW hQR_pos).trans_le
    (div_le_div_of_nonneg_left hc.le (mul_pos (sub_pos.mpr hη1) hdR_pos) hden_pos.le)
  linarith only [hω, hstat, hle1, hle2]

/-- Null-model finite-sample tail bound for
`(Fintype.card ι : ℝ) * (1 - residualRatioStat X (Y ω))` when
`2 * Fintype.card κ ≤ Fintype.card ι`. -/
theorem measureReal_card_mul_one_sub_residualRatioStat_ge_le_null [Nonempty ι]
    {X : Matrix ι κ ℝ} {β : κ → ℝ} {σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (linearModelLaw X β σ) P) (hX : Function.Injective X.mulVec)
    (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0)
    (h0 : (designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection
      (WithLp.toLp 2 (X *ᵥ β)) = 0)
    (hcard2 : 2 * Fintype.card κ ≤ Fintype.card ι) {K : ℝ} (hK : 0 < K) :
    P.real {ω | K ≤ (Fintype.card ι : ℝ) * (1 - residualRatioStat X (Y ω))} ≤
      4 * ((Fintype.card κ - 1 : ℕ) : ℝ) / K +
        Real.exp (-((Fintype.card ι - Fintype.card κ : ℕ) : ℝ) / 16) := by
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hk_ge : 1 ≤ Fintype.card κ := one_le_card_of_onesVec_mem_designSubspace h1
  set dR : ℕ := Fintype.card ι - Fintype.card κ
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h2dR : (Fintype.card ι : ℝ) ≤ 2 * (dR : ℝ) :=
    by exact_mod_cast (show Fintype.card ι ≤ 2 * dR by dsimp [dR]; omega)
  have hsub : {ω | K ≤ (Fintype.card ι : ℝ) * (1 - residualRatioStat X (Y ω))} ⊆
      {ω | (K / 4) / ((1 - 1 / 2 : ℝ) * (dR : ℝ)) ≤
        1 - residualRatioStat X (Y ω)} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq,
      show (K / 4) / ((1 - 1 / 2 : ℝ) * (dR : ℝ)) = K / (2 * (dR : ℝ)) by ring]
    exact (div_le_div_of_nonneg_left hK.le hn_pos h2dR).trans ((div_le_iff₀' hn_pos).mpr hω)
  refine (measureReal_mono hsub).trans ((measureReal_one_sub_residualRatioStat_ge_le_null hY hX h1
    hσ h0 (by omega) (c := K / 4) (η := 1 / 2) (by positivity) (by norm_num)
    (by norm_num)).trans_eq (by rw [div_div_eq_mul_div, mul_comm _ 4]; congr 2; ring))

/-- Null-model finite-sample tail bound for `(residualRatioStat X (Y ω)) ^ (-((n - 1 : ℝ) / 2))`
when `2 * Fintype.card κ ≤ Fintype.card ι` and `1 < M`. -/
theorem measureReal_residualRatioStat_neg_half_pow_ge_le_null [Nonempty ι]
    {X : Matrix ι κ ℝ} {β : κ → ℝ} {σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (linearModelLaw X β σ) P) (hX : Function.Injective X.mulVec)
    (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0)
    (h0 : (designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection
      (WithLp.toLp 2 (X *ᵥ β)) = 0)
    (hcard2 : 2 * Fintype.card κ ≤ Fintype.card ι) {M : ℝ} (hM : 1 < M) :
    P.real {ω | M ≤ (residualRatioStat X (Y ω)) ^ (-(((Fintype.card ι : ℝ) - 1) / 2))} ≤
      2 * ((Fintype.card κ - 1 : ℕ) : ℝ) / Real.log M +
        Real.exp (-((Fintype.card ι - Fintype.card κ : ℕ) : ℝ) / 16) := by
  have hk_ge : 1 ≤ Fintype.card κ := one_le_card_of_onesVec_mem_designSubspace h1
  set dR : ℕ := Fintype.card ι - Fintype.card κ; set c : ℝ := Real.log M / 2
  have hdR_pos : (0 : ℝ) < (dR : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogM : 0 < Real.log M := Real.log_pos hM; have hc : 0 < c := by positivity
  have h2dR : (Fintype.card ι : ℝ) - 1 ≤ 2 * (dR : ℝ) := by
    have : (Fintype.card ι : ℝ) ≤ 2 * (dR : ℝ) :=
      by exact_mod_cast (show Fintype.card ι ≤ 2 * dR by dsimp [dR]; omega)
    linarith only [this]
  refine measureReal_null_chiSq_union (PW := fun q ↦ c ≤ q)
    (PR := fun q ↦ q / (dR : ℝ) ≤ 1 - (1 / 2 : ℝ)) hY hX h1 hσ h0 (fun ω hω hW hR ↦ ?_)
    (fun hQW ↦ (measureReal_ge_le_of_hasLaw_chiSquared hQW (Nat.cast_nonneg _) hc).trans_eq
      (by dsimp [c]; ring)) (fun hQR ↦ (hQR.chiSquared_div_le_le_exp_sq hdR_pos
      (by norm_num) (by norm_num)).trans_eq (by congr 1; ring))
  simp only [Set.mem_ofPred_eq, not_le] at hω hW hR
  have hQR_lb : (1 / 2 : ℝ) * (dR : ℝ) < nullQR X σ Y ω :=
    by linarith only [(lt_div_iff₀ hdR_pos).mp hR]
  have hQR_pos : 0 < nullQR X σ Y ω := lt_trans (by positivity) hQR_lb
  have hQW_nn : 0 ≤ nullQW X σ Y ω := by dsimp [nullQW]; positivity
  have hstat := residualRatioStat_eq_null_chiSq hX h1 hσ Y ω
  have hb_pos : 0 < residualRatioStat X (Y ω) :=
    by rw [hstat]; exact div_pos hQR_pos (by linarith only [hQW_nn, hQR_pos])
  have hinv : (residualRatioStat X (Y ω))⁻¹ = 1 + nullQW X σ Y ω / nullQR X σ Y ω :=
    by rw [hstat, inv_div]; field_simp [hQR_pos.ne']; ring
  have hexp_pos : 0 < ((Fintype.card ι : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast (show 2 ≤ Fintype.card ι by omega)
    linarith only [this]
  have hratio : nullQW X σ Y ω / nullQR X σ Y ω < Real.log M / (dR : ℝ) :=
    (div_lt_div_of_pos_right hW hQR_pos).trans_le
      ((div_le_div_of_nonneg_left hc.le (by positivity) hQR_lb.le).trans_eq (by dsimp [c]; ring))
  have hexp_le : 1 + nullQW X σ Y ω / nullQR X σ Y ω ≤
      Real.exp (nullQW X σ Y ω / nullQR X σ Y ω) :=
    by linarith only [Real.add_one_le_exp (nullQW X σ Y ω / nullQR X σ Y ω)]
  have hpow : (residualRatioStat X (Y ω)) ^ (-(((Fintype.card ι : ℝ) - 1) / 2)) < M := by
    rw [Real.rpow_neg hb_pos.le, ← Real.inv_rpow hb_pos.le, hinv]
    refine (Real.rpow_le_rpow (by positivity) hexp_le hexp_pos.le).trans_lt ?_
    rw [← Real.exp_mul]; (conv_rhs => rw [← Real.exp_log (zero_lt_one.trans hM)])
    exact Real.exp_lt_exp.mpr ((mul_lt_mul_of_pos_right hratio hexp_pos).trans_le
      ((mul_le_mul_of_nonneg_left (by linarith only [h2dR]) (by positivity)).trans_eq
        (div_mul_cancel₀ _ hdR_pos.ne')))
  linarith only [hω, hpow]

/-- Specialization of `measureReal_card_mul_one_sub_residualRatioStat_ge_le_null` to
`nullModelLaw`. -/
theorem measureReal_card_mul_one_sub_residualRatioStat_ge_le_nullModel [Nonempty ι]
    {X : Matrix ι κ ℝ} {α₀ σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (nullModelLaw ι α₀ σ) P) (hX : Function.Injective X.mulVec)
    (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0)
    (hcard2 : 2 * Fintype.card κ ≤ Fintype.card ι) {K : ℝ} (hK : 0 < K) :
    P.real {ω | K ≤ (Fintype.card ι : ℝ) * (1 - residualRatioStat X (Y ω))} ≤
      4 * ((Fintype.card κ - 1 : ℕ) : ℝ) / K +
        Real.exp (-((Fintype.card ι - Fintype.card κ : ℕ) : ℝ) / 16) :=
  let ⟨_, hlaw, h0, _⟩ := exists_beta_nullModelLaw_eq_linearModelLaw hX h1 α₀ σ
  measureReal_card_mul_one_sub_residualRatioStat_ge_le_null (hlaw ▸ hY) hX h1 hσ h0 hcard2 hK

/-- Specialization of `measureReal_residualRatioStat_neg_half_pow_ge_le_null` to
`nullModelLaw`. -/
theorem measureReal_residualRatioStat_neg_half_pow_ge_le_nullModel [Nonempty ι]
    {X : Matrix ι κ ℝ} {α₀ σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (nullModelLaw ι α₀ σ) P) (hX : Function.Injective X.mulVec)
    (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0)
    (hcard2 : 2 * Fintype.card κ ≤ Fintype.card ι) {M : ℝ} (hM : 1 < M) :
    P.real {ω | M ≤ (residualRatioStat X (Y ω)) ^ (-(((Fintype.card ι : ℝ) - 1) / 2))} ≤
      2 * ((Fintype.card κ - 1 : ℕ) : ℝ) / Real.log M +
        Real.exp (-((Fintype.card ι - Fintype.card κ : ℕ) : ℝ) / 16) :=
  let ⟨_, hlaw, h0, _⟩ := exists_beta_nullModelLaw_eq_linearModelLaw hX h1 α₀ σ
  measureReal_residualRatioStat_neg_half_pow_ge_le_null (hlaw ▸ hY) hX h1 hσ h0 hcard2 hM

/-- Two-sided exponential concentration of `((n - 1) / p) * (1 - residualRatioStat X (Y ω))`
around `1` under `M_0` when `1 ≤ p` and `p + 2 ≤ n`. -/
theorem measureReal_scaled_one_sub_residualRatioStat_two_sided_le_null [Nonempty ι]
    {X : Matrix ι κ ℝ} {β : κ → ℝ} {σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (linearModelLaw X β σ) P) (hX : Function.Injective X.mulVec)
    (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0)
    (h0 : (designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection
      (WithLp.toLp 2 (X *ᵥ β)) = 0)
    (hp : 2 ≤ Fintype.card κ) (hcard : Fintype.card κ < Fintype.card ι)
    {η₁ η₂ : ℝ} (hη₁0 : 0 ≤ η₁) (hη₁1 : η₁ < 1) (hη₂0 : 0 ≤ η₂) (hη₂1 : η₂ < 1) :
    P.real {ω | ((Fintype.card ι : ℝ) - 1) * (1 - residualRatioStat X (Y ω)) /
          ((Fintype.card κ - 1 : ℕ) : ℝ) < (1 - η₁) / (1 + η₂) ∨
        (1 + η₁) / (1 - η₂) < ((Fintype.card ι : ℝ) - 1) * (1 - residualRatioStat X (Y ω)) /
          ((Fintype.card κ - 1 : ℕ) : ℝ)} ≤
      2 * Real.exp (-((Fintype.card κ - 1 : ℕ) : ℝ) * (η₁ ^ 2 / 2 - η₁ ^ 3 / 3) / 2) +
        2 * Real.exp (-((Fintype.card ι - Fintype.card κ : ℕ) : ℝ) *
          (η₂ ^ 2 / 2 - η₂ ^ 3 / 3) / 2) := by
  set p : ℕ := Fintype.card κ - 1; set dR : ℕ := Fintype.card ι - Fintype.card κ
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdR_pos : (0 : ℝ) < (dR : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_deg : (p : ℝ) + (dR : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    have hr : ((p + dR + 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) :=
      by exact_mod_cast (show p + dR + 1 = Fintype.card ι by dsimp [p, dR]; omega)
    push_cast at hr; linarith only [hr]
  refine measureReal_null_chiSq_union (PW := fun q ↦ q / (p : ℝ) < 1 - η₁ ∨ 1 + η₁ < q / (p : ℝ))
    (PR := fun q ↦ q / (dR : ℝ) < 1 - η₂ ∨ 1 + η₂ < q / (dR : ℝ)) hY hX h1 hσ h0
    (fun ω hω hW hR ↦ ?_) (fun hQW ↦ hQW.chiSquared_div_two_sided_le_exp hp_pos hη₁0 hη₁1)
    (fun hQR ↦ hQR.chiSquared_div_two_sided_le_exp hdR_pos hη₂0 hη₂1)
  simp only [Set.mem_ofPred_eq, not_or, not_lt] at hω hW hR
  have hQW_lo := (le_div_iff₀ hp_pos).mp hW.1; have hQW_hi := (div_le_iff₀ hp_pos).mp hW.2
  have hQR_lo := (le_div_iff₀ hdR_pos).mp hR.1; have hQR_hi := (div_le_iff₀ hdR_pos).mp hR.2
  have hQR_pos : 0 < nullQR X σ Y ω := lt_of_lt_of_le (mul_pos (sub_pos.mpr hη₂1) hdR_pos) hQR_lo
  have hQW_nn : 0 ≤ nullQW X σ Y ω :=
    le_trans (mul_nonneg (sub_nonneg.mpr hη₁1.le) hp_pos.le) hQW_lo
  have hden : 0 < nullQW X σ Y ω + nullQR X σ Y ω := by linarith only [hQW_nn, hQR_pos]
  have hstat : 1 - residualRatioStat X (Y ω) =
      nullQW X σ Y ω / (nullQW X σ Y ω + nullQR X σ Y ω) :=
    by rw [residualRatioStat_eq_null_chiSq hX h1 hσ, one_sub_div_add_self hQR_pos hQW_nn]
  have hmul : ∀ c : ℝ, ((Fintype.card ι : ℝ) - 1) *
      (nullQW X σ Y ω / (nullQW X σ Y ω + nullQR X σ Y ω)) * c =
      (c * ((p : ℝ) + (dR : ℝ)) * nullQW X σ Y ω) / (nullQW X σ Y ω + nullQR X σ Y ω) :=
    fun c ↦ by rw [hsum_deg]; ring
  have hlb : (1 - η₁) / (1 + η₂) ≤
      ((Fintype.card ι : ℝ) - 1) * (1 - residualRatioStat X (Y ω)) / (p : ℝ) := by
    rw [hstat, div_le_div_iff₀ (by linarith only [hη₂0]) hp_pos, hmul, le_div_iff₀ hden]
    nlinarith only [mul_le_mul hQW_lo hQR_hi hQR_pos.le hQW_nn, mul_le_mul_of_nonneg_right
      (show (1 - η₁) * (p : ℝ) ≤ (1 + η₂) * (p : ℝ) by nlinarith only [hη₁0, hη₂0, hp_pos])
      hQW_nn]
  have hub : ((Fintype.card ι : ℝ) - 1) * (1 - residualRatioStat X (Y ω)) / (p : ℝ) ≤
      (1 + η₁) / (1 - η₂) := by
    rw [hstat, div_le_div_iff₀ hp_pos (sub_pos.mpr hη₂1), hmul, div_le_iff₀ hden]
    nlinarith only [mul_le_mul hQW_hi hQR_lo (mul_nonneg (sub_nonneg.mpr hη₂1.le) hdR_pos.le)
      (by positivity), mul_le_mul_of_nonneg_right
      (show (1 - η₂) * (p : ℝ) ≤ (1 + η₁) * (p : ℝ) by nlinarith only [hη₁0, hη₂0, hp_pos])
      hQW_nn]
  exact hω.elim (fun h ↦ absurd h (not_lt.mpr hlb)) (fun h ↦ absurd h (not_lt.mpr hub))

/-- Additive-window `[1 - ε, 1 + ε]` specialization of
`measureReal_scaled_one_sub_residualRatioStat_two_sided_le_null` for `0 ≤ ε ≤ 1`. -/
theorem measureReal_scaled_one_sub_residualRatioStat_eps_le_null [Nonempty ι]
    {X : Matrix ι κ ℝ} {β : κ → ℝ} {σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (linearModelLaw X β σ) P) (hX : Function.Injective X.mulVec)
    (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0)
    (h0 : (designSubspace X ⊓ (interceptSubspace ι)ᗮ).starProjection
      (WithLp.toLp 2 (X *ᵥ β)) = 0)
    (hp : 2 ≤ Fintype.card κ) (hcard : Fintype.card κ < Fintype.card ι)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    P.real {ω | ((Fintype.card ι : ℝ) - 1) * (1 - residualRatioStat X (Y ω)) /
          ((Fintype.card κ - 1 : ℕ) : ℝ) < 1 - ε ∨
        1 + ε < ((Fintype.card ι : ℝ) - 1) * (1 - residualRatioStat X (Y ω)) /
          ((Fintype.card κ - 1 : ℕ) : ℝ)} ≤
      2 * Real.exp (-((Fintype.card κ - 1 : ℕ) : ℝ) *
          ((ε / 3) ^ 2 / 2 - (ε / 3) ^ 3 / 3) / 2) +
        2 * Real.exp (-((Fintype.card ι - Fintype.card κ : ℕ) : ℝ) *
          ((ε / 3) ^ 2 / 2 - (ε / 3) ^ 3 / 3) / 2) := by
  let _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let S : Ω → ℝ := fun ω ↦ ((Fintype.card ι : ℝ) - 1) * (1 - residualRatioStat X (Y ω)) /
    ((Fintype.card κ - 1 : ℕ) : ℝ)
  have hlo : 1 - ε ≤ (1 - ε / 3) / (1 + ε / 3) :=
    (le_div_iff₀ (by linarith only [hε0])).mpr (by nlinarith only [hε0, hε1])
  have hhi : (1 + ε / 3) / (1 - ε / 3) ≤ 1 + ε :=
    (div_le_iff₀ (by linarith only [hε1])).mpr (by nlinarith only [sq_nonneg ε, hε0, hε1])
  have hsub : {ω | S ω < 1 - ε ∨ 1 + ε < S ω} ⊆
      {ω | S ω < (1 - ε / 3) / (1 + ε / 3) ∨ (1 + ε / 3) / (1 - ε / 3) < S ω} :=
    fun _ hω ↦ hω.elim (fun h ↦ Or.inl (lt_of_lt_of_le h hlo))
      (fun h ↦ Or.inr (lt_of_le_of_lt hhi h))
  exact (measureReal_mono hsub).trans
    (measureReal_scaled_one_sub_residualRatioStat_two_sided_le_null hY hX h1 hσ h0 hp hcard
      (by linarith only [hε0]) (by linarith only [hε1]) (by linarith only [hε0])
      (by linarith only [hε1]))

/-- Specialization of `measureReal_scaled_one_sub_residualRatioStat_two_sided_le_null` to
`nullModelLaw`. -/
theorem measureReal_scaled_one_sub_residualRatioStat_two_sided_le_nullModel [Nonempty ι]
    {X : Matrix ι κ ℝ} {α₀ σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (nullModelLaw ι α₀ σ) P) (hX : Function.Injective X.mulVec)
    (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0) (hp : 2 ≤ Fintype.card κ)
    (hcard : Fintype.card κ < Fintype.card ι) {η₁ η₂ : ℝ} (hη₁0 : 0 ≤ η₁) (hη₁1 : η₁ < 1)
    (hη₂0 : 0 ≤ η₂) (hη₂1 : η₂ < 1) :
    P.real {ω | ((Fintype.card ι : ℝ) - 1) * (1 - residualRatioStat X (Y ω)) /
          ((Fintype.card κ - 1 : ℕ) : ℝ) < (1 - η₁) / (1 + η₂) ∨
        (1 + η₁) / (1 - η₂) < ((Fintype.card ι : ℝ) - 1) * (1 - residualRatioStat X (Y ω)) /
          ((Fintype.card κ - 1 : ℕ) : ℝ)} ≤
      2 * Real.exp (-((Fintype.card κ - 1 : ℕ) : ℝ) * (η₁ ^ 2 / 2 - η₁ ^ 3 / 3) / 2) +
        2 * Real.exp (-((Fintype.card ι - Fintype.card κ : ℕ) : ℝ) *
          (η₂ ^ 2 / 2 - η₂ ^ 3 / 3) / 2) :=
  let ⟨_, hlaw, h0, _⟩ := exists_beta_nullModelLaw_eq_linearModelLaw hX h1 α₀ σ
  measureReal_scaled_one_sub_residualRatioStat_two_sided_le_null (hlaw ▸ hY)
    hX h1 hσ h0 hp hcard hη₁0 hη₁1 hη₂0 hη₂1

/-- Specialization of `measureReal_scaled_one_sub_residualRatioStat_eps_le_null` to
`nullModelLaw`. -/
theorem measureReal_scaled_one_sub_residualRatioStat_eps_le_nullModel [Nonempty ι]
    {X : Matrix ι κ ℝ} {α₀ σ : ℝ} {Y : Ω → EuclideanSpace ℝ ι}
    (hY : HasLaw Y (nullModelLaw ι α₀ σ) P) (hX : Function.Injective X.mulVec)
    (h1 : onesVec ι ∈ designSubspace X) (hσ : σ ≠ 0) (hp : 2 ≤ Fintype.card κ)
    (hcard : Fintype.card κ < Fintype.card ι) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    P.real {ω | ((Fintype.card ι : ℝ) - 1) * (1 - residualRatioStat X (Y ω)) /
          ((Fintype.card κ - 1 : ℕ) : ℝ) < 1 - ε ∨
        1 + ε < ((Fintype.card ι : ℝ) - 1) * (1 - residualRatioStat X (Y ω)) /
          ((Fintype.card κ - 1 : ℕ) : ℝ)} ≤
      2 * Real.exp (-((Fintype.card κ - 1 : ℕ) : ℝ) *
          ((ε / 3) ^ 2 / 2 - (ε / 3) ^ 3 / 3) / 2) +
        2 * Real.exp (-((Fintype.card ι - Fintype.card κ : ℕ) : ℝ) *
          ((ε / 3) ^ 2 / 2 - (ε / 3) ^ 3 / 3) / 2) :=
  let ⟨_, hlaw, h0, _⟩ := exists_beta_nullModelLaw_eq_linearModelLaw hX h1 α₀ σ
  measureReal_scaled_one_sub_residualRatioStat_eps_le_null (hlaw ▸ hY)
    hX h1 hσ h0 hp hcard hε0 hε1

end FiniteSampleNullBounds

end Papers.arxiv_2505_11705

end
