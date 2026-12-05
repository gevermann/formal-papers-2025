module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02412.WhiteningLinearization

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Orthogonal-Basis Rotations and Univariate Moment Integrals

This module develops whitening decomposition for i.i.d. Gaussian location mixtures, Gaussian
variance uniqueness from convergence in distribution, and orthonormal-basis Fubini moment
computations on `EuclideanSpace ℝ (Fin p)` used by `UnivariateMixtureVariance.lean`.

## Main declarations

* `IsIIDGaussianLocationMixture.whiten`: standardizes an i.i.d. two-component Gaussian location
  mixture sample $\mathbf{x}_k$ to $\mathbf{z}_k = \boldsymbol{\Sigma}^{-1/2}(\mathbf{x}_k -
  (\alpha_1\boldsymbol{\mu}_1 + \alpha_2\boldsymbol{\mu}_2))$.
* `tendstoInDistribution_gaussianReal_unique_var`: uniqueness of variance for centered univariate
  Gaussian limits in distribution.
* `orthComplProjMatrix_eq_zero_of_le_one`, `exists_orthonormalBasis_zero_eq`,
  `orth_basis_rotation_props`: orthonormal extension and orthogonal rotation splitting along a
  nonzero direction $\mathbf{m}$.
* `integrable_orthComplProj_poly_gaussianLocationMixture`, `integral_pi_orth_mean_zero`,
  `integral_pi_orth_offdiag_zero`, `integral_pi_orth_diag`: product-Gaussian Fubini moment
  integrals along rotated coordinates.

## Source correspondence

Supports Sections 4, 5, and 6 and Appendix A (`lines 1365–1470`, `1647–1660`, `1930–1940`) of
`main.tex` (`arXiv:2508.02412v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal Matrix.Norms.Frobenius MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Standardized Sample Decomposition & Gaussian Variance Uniqueness -/

section WhitenAndUniqueness

private lemma toEuclideanLin_ofLp_local {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v

private lemma toEuclideanLin_one_local {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin v = v := by
  simp [Matrix.toEuclideanLin]

private lemma inner_eq_dotProduct_local {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma dotProduct_ofLp_self_local {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) :
    v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
  rw [← inner_eq_dotProduct_local, real_inner_self_eq_norm_sq]

/-- Standardized decomposition of an i.i.d. two-component Gaussian location mixture: setting
$\mathbf{z}_k := \boldsymbol{\Sigma}^{-1/2}(\mathbf{x}_k - (\alpha_1 \boldsymbol{\mu}_1 +
\alpha_2 \boldsymbol{\mu}_2))$ gives an i.i.d. standardized mixture with
$\mathbf{x}_k = \boldsymbol{\Sigma}^{1/2}\mathbf{z}_k + (\alpha_1\boldsymbol{\mu}_1 +
\alpha_2\boldsymbol{\mu}_2)$. -/
theorem IsIIDGaussianLocationMixture.whiten {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α₁ α₂ : ℝ} (hsum : α₁ + α₂ = 1)
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X) :
    let m : EuclideanSpace ℝ (Fin p) := (posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)
    let z : ℕ → Ω → EuclideanSpace ℝ (Fin p) :=
      fun k ω ↦ (posDefInvSqrt S).toEuclideanLin (X k ω - (α₁ • μ₁ + α₂ • μ₂))
    IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z ∧
      ∀ k ω, X k ω = (covSqrt S).toEuclideanLin (z k ω) + (α₁ • μ₁ + α₂ • μ₂) := by
  dsimp only
  set m : EuclideanSpace ℝ (Fin p) := (posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)
  set μbar : EuclideanSpace ℝ (Fin p) := α₁ • μ₁ + α₂ • μ₂
  set A : Matrix (Fin p) (Fin p) ℝ := posDefInvSqrt S
  set z : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun k ω ↦ A.toEuclideanLin (X k ω - μbar)
  obtain ⟨hX_indep, hX_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hX
  let L : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun v ↦ A.toEuclideanLin v + -(A.toEuclideanLin μbar)
  have hL_meas : Measurable L := by fun_prop
  have hL_eq (v : EuclideanSpace ℝ (Fin p)) : A.toEuclideanLin (v - μbar) = L v := by
    dsimp only [L]; rw [map_sub, sub_eq_add_neg]
  have hASAt : A * S * Aᵀ = 1 := by
    have hS_sq : covSqrt S * covSqrt S = S := hS.posSemidef.covSqrt_mul_self
    have hA_sq1 : A * covSqrt S = 1 := hS.posDefInvSqrt_mul_covSqrt
    have hA_sq2 : covSqrt S * A = 1 := hS.covSqrt_mul_posDefInvSqrt
    rw [show Aᵀ = A from hS.isSymm_posDefInvSqrt.eq]
    calc A * S * A
        = A * (covSqrt S * covSqrt S) * A := by rw [hS_sq]
      _ = (A * covSqrt S) * (covSqrt S * A) := by simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [hA_sq1, hA_sq2]
      _ = 1 := Matrix.mul_one 1
  have hm₁ : A.toEuclideanLin μ₁ + -(A.toEuclideanLin μbar) = (-α₂) • m := by
    rw [← sub_eq_add_neg, ← map_sub, ← map_smul]
    congr 1; ext i
    simp only [μbar, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -μ₁ i * hsum
  have hm₂ : A.toEuclideanLin μ₂ + -(A.toEuclideanLin μbar) = α₁ • m := by
    rw [← sub_eq_add_neg, ← map_sub, ← map_smul]
    congr 1; ext i
    simp only [μbar, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -μ₂ i * hsum
  refine ⟨?_, fun k ω ↦ ?_⟩
  · rw [isIIDGaussianLocationMixture_iff]
    refine ⟨?_, fun k ↦ ?_⟩
    · have hz_eq : z = fun k ω ↦ L (X k ω) := funext fun k ↦ funext fun ω ↦ hL_eq (X k ω)
      rw [hz_eq]
      exact hX_indep.comp (fun _ ↦ L) (fun _ ↦ hL_meas)
    · have hz_k : z k = L ∘ X k := funext fun ω ↦ hL_eq (X k ω)
      rw [hz_k]
      refine ⟨hL_meas.comp_aemeasurable (hX_law k).aemeasurable, ?_⟩
      rw [← AEMeasurable.map_map_of_aemeasurable hL_meas.aemeasurable
        (hX_law k).aemeasurable, (hX_law k).map_eq]
      have hmap := map_affine_gaussianLocationMixture α₁ α₂ μ₁ μ₂ hS.posSemidef A
        (-(A.toEuclideanLin μbar))
      simpa only [L, hm₁, hm₂, neg_smul, hASAt] using hmap
  · dsimp only [z, A]
    rw [← toEuclideanLin_mul_apply, hS.covSqrt_mul_posDefInvSqrt, toEuclideanLin_one_local,
      sub_add_cancel]

/-- Two centered univariate Gaussian laws that are both limits in distribution of the same
real-valued sequence have equal variance parameters. -/
theorem tendstoInDistribution_gaussianReal_unique_var
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : (n : ℕ) → Ω n → ℝ} {v₁ v₂ : ℝ≥0}
    (h1 : TendstoInDistribution X atTop id P (gaussianReal 0 v₁))
    (h2 : TendstoInDistribution X atTop id P (gaussianReal 0 v₂)) :
    v₁ = v₂ := by
  let μ₁ : ProbabilityMeasure ℝ := ⟨Measure.map id (gaussianReal 0 v₁), inferInstance⟩
  let μ₂ : ProbabilityMeasure ℝ := ⟨Measure.map id (gaussianReal 0 v₂), inferInstance⟩
  have hpm : μ₁ = μ₂ := tendsto_nhds_unique h1.tendsto h2.tendsto
  have hmeas : Measure.map id (gaussianReal 0 v₁) = Measure.map id (gaussianReal 0 v₂) :=
    congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ)) hpm
  have hvar := congrArg (fun ν : Measure ℝ ↦ Var[id; ν]) hmeas
  simp only [Measure.map_id, variance_id_gaussianReal] at hvar
  exact NNReal.coe_injective hvar

end WhitenAndUniqueness

/-! ### 2. Orthonormal-Basis Rotation & Product-Gaussian Fubini Integrals -/

section GaussianProductIntegrals

lemma orthComplProjMatrix_eq_zero_of_le_one {p : ℕ} (hp : p ≤ 1)
    {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) :
    orthComplProjMatrix m = 0 := by
  have hm_norm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  ext i j
  have hij : i = j := by omega
  subst hij
  have hm_i : m i ^ 2 = ‖m‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i]
    · rw [Real.norm_eq_abs, sq_abs]
    · intro b _ hb; exact False.elim (hb (by omega))
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  simp only [orthComplProjMatrix_def, lineProjMatrix_def, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, ↓reduceIte, Matrix.zero_apply]
  have h1 : (‖m‖ ^ 2)⁻¹ * (m i * m i) = 1 := by
    rw [← sq, hm_i, inv_mul_cancel₀ (pow_ne_zero 2 hm_norm)]
  linarith

lemma exists_orthonormalBasis_zero_eq {p : ℕ} (hp : 0 < p)
    {w : EuclideanSpace ℝ (Fin p)} (hw : ‖w‖ = 1) :
    ∃ b : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)), b ⟨0, hp⟩ = w := by
  let i₀ : Fin p := ⟨0, hp⟩
  let v : Fin p → EuclideanSpace ℝ (Fin p) := fun i ↦ if i = i₀ then w else 0
  have hv_orth : Orthonormal ℝ (({i₀} : Set (Fin p)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro a b
    have ha : a.1 = i₀ := Set.mem_singleton_iff.mp a.2
    have hb : b.1 = i₀ := Set.mem_singleton_iff.mp b.2
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    simp only [Set.domRestrict_apply, v, hb, ↓reduceIte, hab, real_inner_self_eq_norm_sq, hw,
      one_pow]
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = Fintype.card (Fin p) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv_orth.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨b, ?_⟩
  simpa [v] using hb i₀ (Set.mem_singleton i₀)

private lemma integrable_pow_zero_gaussianReal (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) := by
  have hLp : MemLp (fun x : ℝ ↦ x) (k : ℝ≥0) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ℝ≥0) ENNReal.coe_ne_top
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h0 : MemLp (fun x : ℝ ↦ |x| ^ k) (((k : ℝ≥0) : ℝ≥0∞) / k) (gaussianReal 0 1) := by
      simpa using hLp.norm_rpow_div (k : ℝ≥0)
    have hdiv : (((k : ℝ≥0) : ℝ≥0∞) / k) = 1 :=
      ENNReal.div_self (Nat.cast_ne_zero.mpr hk) (ENNReal.natCast_ne_top k)
    rw [hdiv] at h0
    exact (memLp_one_iff_integrable.mp h0).mono (by fun_prop) (.of_forall fun x ↦ by simp)

private lemma integral_pow_odd_gaussianReal_one (n : ℕ) :
    ∫ x : ℝ, x ^ (2 * n + 1) ∂(gaussianReal 0 1) = 0 := by
  simpa [centralMoment, integral_id_gaussianReal] using
    TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 1 n

private lemma integral_sq_gaussianReal_one :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1

private lemma integral_pow_four_gaussianReal_one :
    ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1

private lemma integral_pow_six_gaussianReal_one :
    ∫ x : ℝ, x ^ 6 ∂(gaussianReal 0 1) = 15 := by
  have h15 : (Nat.doubleFactorial (2 * 3 - 1) : ℝ) = 15 := by norm_num [Nat.doubleFactorial]
  simpa [centralMoment, integral_id_gaussianReal, h15] using
    TauCeti.Probability.centralMoment_id_two_mul_gaussianReal 0 1 3

private lemma integral_pi_gaussian_single_factor {p : ℕ} (μ₀ : ℝ) (i₀ : Fin p) (g₀ : ℝ → ℝ)
    (d : Fin p → ℕ) :
    ∫ x : Fin p → ℝ, (g₀ (x i₀) * ∏ j ∈ Finset.univ.erase i₀, x j ^ d j) ∂(Measure.pi fun i ↦
      gaussianReal (if i = i₀ then μ₀ else 0) 1) =
      (∫ t : ℝ, g₀ t ∂(gaussianReal μ₀ 1)) *
        ∏ j ∈ Finset.univ.erase i₀, ∫ t : ℝ, t ^ d j ∂(gaussianReal 0 1) := by
  let f : Fin p → ℝ → ℝ := fun i t ↦ if i = i₀ then g₀ t else t ^ d i
  have hrew : (fun x : Fin p → ℝ ↦ g₀ (x i₀) * ∏ j ∈ Finset.univ.erase i₀, x j ^ d j) =
      fun x ↦ ∏ i : Fin p, f i (x i) := by
    ext x
    rw [← Finset.mul_prod_erase (s := Finset.univ) (fun i ↦ f i (x i)) (Finset.mem_univ i₀)]
    dsimp only [f]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp [(Finset.mem_erase.mp hj).1]
  rw [hrew, MeasureTheory.integral_fintype_prod_eq_prod,
    ← Finset.mul_prod_erase (s := Finset.univ)
      (fun i ↦ ∫ t : ℝ, f i t ∂(gaussianReal (if i = i₀ then μ₀ else 0) 1))
      (Finset.mem_univ i₀)]
  dsimp only [f]
  simp only [↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
  simp [hj_ne]

private lemma integrable_pi_gaussian_g₀_mul_prod {p : ℕ} (μ₀ : ℝ) (i₀ : Fin p) (g₀ : ℝ → ℝ)
    (hg₀ : Integrable g₀ (gaussianReal μ₀ 1)) (d : Fin p → ℕ) :
    Integrable (fun x : Fin p → ℝ ↦ g₀ (x i₀) * ∏ j ∈ Finset.univ.erase i₀, x j ^ d j)
      (Measure.pi fun i ↦ gaussianReal (if i = i₀ then μ₀ else 0) 1) := by
  let μ : Fin p → Measure ℝ := fun i ↦ gaussianReal (if i = i₀ then μ₀ else 0) 1
  have hint : ∀ i : Fin p, Integrable (fun t : ℝ ↦ if i = i₀ then g₀ t else t ^ d i) (μ i) := by
    intro i
    by_cases hi : i = i₀
    · subst hi; simpa [μ] using hg₀
    · simpa [μ, hi] using integrable_pow_zero_gaussianReal (d i)
  refine (MeasureTheory.Integrable.fintype_prod hint).congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← Finset.mul_prod_erase (s := Finset.univ)
    (fun i ↦ if i = i₀ then g₀ (x i) else x i ^ d i) (Finset.mem_univ i₀)]
  simp only [↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  simp [(Finset.mem_erase.mp hj).1]

private lemma prod_single_pow_eq {p : ℕ} {s : Finset (Fin p)} {j : Fin p} (hj : j ∈ s)
    (x : Fin p → ℝ) (e : ℕ) : ∏ i ∈ s, x i ^ (if i = j then e else 0) = x j ^ e := by
  rw [Finset.prod_eq_single j]
  · simp
  · intro r _ hrj; simp [hrj]
  · intro hjm; exact absurd hj hjm

private lemma prod_two_pows_eq {p : ℕ} {s : Finset (Fin p)} {a b : Fin p} (ha : a ∈ s)
    (hb : b ∈ s) (x : Fin p → ℝ) (ea eb : ℕ) :
    ∏ i ∈ s, x i ^ ((if i = a then ea else 0) + (if i = b then eb else 0)) =
      x a ^ ea * x b ^ eb := by
  have hsp : (∏ i ∈ s, x i ^ ((if i = a then ea else 0) + (if i = b then eb else 0))) =
      (∏ i ∈ s, x i ^ (if i = a then ea else 0)) *
        (∏ i ∈ s, x i ^ (if i = b then eb else 0)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ pow_add _ _ _
  rw [hsp, prod_single_pow_eq ha, prod_single_pow_eq hb]

private lemma integral_gaussianReal_zero_even {a b c : ℕ} (ha : a = 0 ∨ a = 2) (hb : b = 0 ∨ b = 2)
    (hc : c = 0 ∨ c = 2) :
    ∫ t : ℝ, t ^ (a + b + c) ∂(gaussianReal 0 1) =
      if a + b + c = 0 then (1 : ℝ)
      else if a + b + c = 2 then 1
      else if a + b + c = 4 then 3 else 15 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · simp
  · simpa using integral_sq_gaussianReal_one
  · simpa using integral_sq_gaussianReal_one
  · simpa using integral_pow_four_gaussianReal_one
  · simpa using integral_sq_gaussianReal_one
  · simpa using integral_pow_four_gaussianReal_one
  · simpa using integral_pow_four_gaussianReal_one
  · simpa using integral_pow_six_gaussianReal_one

private lemma prod_even_sq_eval {p : ℕ} {s : Finset (Fin p)} {j l k : Fin p} (hj : j ∈ s)
    (hl : l ∈ s) (hk : k ∈ s) :
    (∏ i ∈ s, ∫ t : ℝ, t ^ ((if i = j then 2 else 0) + (if i = l then 2 else 0) +
      (if i = k then 2 else 0)) ∂(gaussianReal 0 1)) =
      if j = k ∧ l = k then (15 : ℝ)
      else if j = k ∨ l = k ∨ j = l then (3 : ℝ)
      else (1 : ℝ) := by
  have hint (i : Fin p) :
      ∫ t : ℝ, t ^ ((if i = j then 2 else 0) + (if i = l then 2 else 0) +
        (if i = k then 2 else 0)) ∂(gaussianReal 0 1) =
        if (if i = j then 2 else 0) + (if i = l then 2 else 0) +
            (if i = k then 2 else 0) = 0 then (1 : ℝ)
        else if (if i = j then 2 else 0) + (if i = l then 2 else 0) +
            (if i = k then 2 else 0) = 2 then 1
        else if (if i = j then 2 else 0) + (if i = l then 2 else 0) +
            (if i = k then 2 else 0) = 4 then 3 else 15 :=
    integral_gaussianReal_zero_even (by split_ifs <;> simp) (by split_ifs <;> simp)
      (by split_ifs <;> simp)
  simp_rw [hint]
  by_cases hjk : j = k <;> by_cases hlk : l = k <;> by_cases hjl : j = l
  · rw [Finset.prod_eq_single k (fun r _ hrk ↦ by simp [hjk ▸ hrk, hlk ▸ hrk, hrk])
      (fun hm ↦ absurd hk hm)]
    simp [hjk, hlk]
  · exact absurd (hjk.trans hlk.symm) hjl
  · exact absurd (hjl.symm.trans hjk) hlk
  · rw [← Finset.mul_prod_erase s _ hk,
      ← Finset.mul_prod_erase (s.erase k) _ (Finset.mem_erase.mpr ⟨hlk, hl⟩),
      Finset.prod_eq_one (fun r hr ↦ by
        have hr1 : r ≠ l := (Finset.mem_erase.mp hr).1
        have hr2 : r ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [hjk ▸ hr2, hr1, hr2])]
    simp [hjk, hlk, Ne.symm hlk]
  · exact absurd (hjl.trans hlk) hjk
  · rw [← Finset.mul_prod_erase s _ hk,
      ← Finset.mul_prod_erase (s.erase k) _ (Finset.mem_erase.mpr ⟨hjk, hj⟩),
      Finset.prod_eq_one (fun r hr ↦ by
        have hr1 : r ≠ j := (Finset.mem_erase.mp hr).1
        have hr2 : r ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [hr1, hlk ▸ hr2, hr2])]
    simp [hlk, hjk, Ne.symm hjk]
  · rw [← Finset.mul_prod_erase s _ hk,
      ← Finset.mul_prod_erase (s.erase k) _ (Finset.mem_erase.mpr ⟨hjk, hj⟩),
      Finset.prod_eq_one (fun r hr ↦ by
        have hr1 : r ≠ j := (Finset.mem_erase.mp hr).1
        have hr2 : r ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [hr1, hjl ▸ hr1, hr2])]
    simp [hjl, hlk, Ne.symm hlk]
  · rw [← Finset.mul_prod_erase s _ hk,
      ← Finset.mul_prod_erase (s.erase k) _ (Finset.mem_erase.mpr ⟨hjk, hj⟩),
      ← Finset.mul_prod_erase ((s.erase k).erase j) _
        (Finset.mem_erase.mpr ⟨Ne.symm hjl, Finset.mem_erase.mpr ⟨hlk, hl⟩⟩),
      Finset.prod_eq_one (fun r hr ↦ by
        have hr1 : r ≠ l := (Finset.mem_erase.mp hr).1
        have hr2 : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        have hr3 : r ≠ k :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2).1
        simp [hr1, hr2, hr3])]
    simp [hjk, Ne.symm hjk, hlk, Ne.symm hlk, hjl, Ne.symm hjl]

lemma integral_pi_orth_mean_zero {p : ℕ} (μ₀ : ℝ) (i₀ k : Fin p) (hk : k ≠ i₀)
    (g₀ : ℝ → ℝ) (hg₀ : Integrable g₀ (gaussianReal μ₀ 1)) (c : ℝ) :
    ∫ x : Fin p → ℝ, (g₀ (x i₀) + c * ∑ j ∈ Finset.univ.erase i₀, x j ^ 2) * x k
      ∂(Measure.pi fun i ↦ gaussianReal (if i = i₀ then μ₀ else 0) 1) = 0 := by
  let μpi : Measure (Fin p → ℝ) := Measure.pi fun i ↦ gaussianReal (if i = i₀ then μ₀ else 0) 1
  let s := Finset.univ.erase i₀
  have hk_s : k ∈ s := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
  have h1_int : Integrable (fun x : Fin p → ℝ ↦ g₀ (x i₀) * x k) μpi := by
    refine (integrable_pi_gaussian_g₀_mul_prod μ₀ i₀ g₀ hg₀
      (fun i ↦ if i = k then 1 else 0)).congr (.of_forall fun x ↦ ?_)
    dsimp only; rw [prod_single_pow_eq hk_s, pow_one]
  have hterm (j : Fin p) (hj : j ∈ s) :
      Integrable (fun x : Fin p → ℝ ↦ c * (x j ^ 2 * x k)) μpi := by
    refine (integrable_pi_gaussian_g₀_mul_prod μ₀ i₀ (fun _ ↦ c) (integrable_const c)
      (fun i ↦ (if i = j then 2 else 0) + (if i = k then 1 else 0))).congr
      (.of_forall fun x ↦ ?_)
    dsimp only; rw [prod_two_pows_eq hj hk_s, pow_one]
  have hint_sum : Integrable (fun x : Fin p → ℝ ↦ ∑ j ∈ s, c * (x j ^ 2 * x k)) μpi :=
    integrable_finsetSum s hterm
  have hrew : (fun x : Fin p → ℝ ↦ (g₀ (x i₀) + c * ∑ j ∈ s, x j ^ 2) * x k) =
      fun x ↦ g₀ (x i₀) * x k + ∑ j ∈ s, c * (x j ^ 2 * x k) := by
    ext x; rw [add_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, integral_add h1_int hint_sum, integral_finsetSum s hterm]
  have hi1 : ∫ x : Fin p → ℝ, g₀ (x i₀) * x k ∂μpi = 0 := by
    have heq : (fun x : Fin p → ℝ ↦ g₀ (x i₀) * x k) =
        fun x ↦ g₀ (x i₀) * ∏ j ∈ s, x j ^ (if j = k then 1 else 0) := by
      ext x; rw [prod_single_pow_eq hk_s, pow_one]
    rw [heq, integral_pi_gaussian_single_factor, ← Finset.mul_prod_erase s _ hk_s]
    simp
  have hi2 (j : Fin p) (hj : j ∈ s) : ∫ x : Fin p → ℝ, c * (x j ^ 2 * x k) ∂μpi = 0 := by
    let d : Fin p → ℕ := fun i ↦ (if i = j then 2 else 0) + (if i = k then 1 else 0)
    have heq : (fun x : Fin p → ℝ ↦ c * (x j ^ 2 * x k)) =
        fun x ↦ c * ∏ i ∈ s, x i ^ d i := by
      ext x; rw [prod_two_pows_eq hj hk_s, pow_one]
    rw [heq, integral_pi_gaussian_single_factor μ₀ i₀ (fun _ ↦ c),
      ← Finset.mul_prod_erase s _ hk_s]
    by_cases hjk : j = k
    · subst hjk; have : d j = 3 := by simp [d]
      rw [this, integral_pow_odd_gaussianReal_one 1]; simp
    · have : d k = 1 := by simp [d, Ne.symm hjk]
      rw [this]; simp
  rw [hi1, Finset.sum_eq_zero hi2, add_zero]

lemma integral_pi_orth_offdiag_zero {p : ℕ} (μ₀ : ℝ) (i₀ a b : Fin p)
    (ha : a ≠ i₀) (hb : b ≠ i₀) (hab : a ≠ b) (g₀ : ℝ → ℝ)
    (hg₀1 : Integrable g₀ (gaussianReal μ₀ 1))
    (hg₀2 : Integrable (fun t ↦ g₀ t ^ 2) (gaussianReal μ₀ 1)) (c : ℝ) :
    ∫ x : Fin p → ℝ, (g₀ (x i₀) + c * ∑ j ∈ Finset.univ.erase i₀, x j ^ 2) ^ 2 * x a * x b
      ∂(Measure.pi fun i ↦ gaussianReal (if i = i₀ then μ₀ else 0) 1) = 0 := by
  let μpi : Measure (Fin p → ℝ) := Measure.pi fun i ↦ gaussianReal (if i = i₀ then μ₀ else 0) 1
  let s := Finset.univ.erase i₀
  have ha_s : a ∈ s := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
  have hb_s : b ∈ s := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩
  have hodd_mon (h : ℝ → ℝ) (hh : Integrable h (gaussianReal μ₀ 1)) (d : Fin p → ℕ)
      (hodd : Odd (d a)) :
      Integrable (fun x : Fin p → ℝ ↦ h (x i₀) * ∏ i ∈ s, x i ^ d i) μpi ∧
        ∫ x : Fin p → ℝ, (h (x i₀) * ∏ i ∈ s, x i ^ d i) ∂μpi = 0 := by
    refine ⟨integrable_pi_gaussian_g₀_mul_prod μ₀ i₀ h hh d, ?_⟩
    rw [integral_pi_gaussian_single_factor, ← Finset.mul_prod_erase s _ ha_s]
    obtain ⟨m, hm⟩ := hodd
    rw [hm, integral_pow_odd_gaussianReal_one m, zero_mul, mul_zero]
  have h1 := hodd_mon (fun t ↦ g₀ t ^ 2) hg₀2
    (fun i ↦ (if i = a then 1 else 0) + if i = b then 1 else 0) (by simp [hab])
  have h2 (j : Fin p) (_ : j ∈ s) :=
    hodd_mon (fun t ↦ 2 * c * g₀ t) (hg₀1.const_mul (2 * c))
      (fun i ↦ (if i = j then 2 else 0) + (if i = a then 1 else 0) + (if i = b then 1 else 0))
      (by rcases eq_or_ne a j with hja | hja
          · rw [show (if a = j then 2 else 0) + (if a = a then 1 else 0) +
              (if a = b then 1 else 0) = 3 by simp [← hja, hab]]; decide
          · simp [hja, hab])
  have h3 (j l : Fin p) (_ : j ∈ s) (_ : l ∈ s) :=
    hodd_mon (fun _ ↦ c ^ 2) (integrable_const (c ^ 2))
      (fun i ↦ (if i = j then 2 else 0) + (if i = l then 2 else 0) +
        (if i = a then 1 else 0) + (if i = b then 1 else 0))
      (by rcases eq_or_ne a j with hja | hja <;> rcases eq_or_ne a l with hla | hla
          · rw [show (if a = j then 2 else 0) + (if a = l then 2 else 0) +
              (if a = a then 1 else 0) + (if a = b then 1 else 0) = 5 by
              simp [← hja, ← hla, hab]]; decide
          · rw [show (if a = j then 2 else 0) + (if a = l then 2 else 0) +
              (if a = a then 1 else 0) + (if a = b then 1 else 0) = 3 by
              simp [← hja, hla, hab]]; decide
          · rw [show (if a = j then 2 else 0) + (if a = l then 2 else 0) +
              (if a = a then 1 else 0) + (if a = b then 1 else 0) = 3 by
              simp [hja, ← hla, hab]]; decide
          · simp [hja, hla, hab])
  have hint2 : Integrable (fun x : Fin p → ℝ ↦
      ∑ j ∈ s, (2 * c * g₀ (x i₀)) * ∏ i ∈ s, x i ^
        ((if i = j then 2 else 0) + (if i = a then 1 else 0) + (if i = b then 1 else 0))) μpi :=
    integrable_finsetSum s fun j hj ↦ (h2 j hj).1
  have hint3 : Integrable (fun x : Fin p → ℝ ↦
      ∑ j ∈ s, ∑ l ∈ s, c ^ 2 * ∏ i ∈ s, x i ^
        ((if i = j then 2 else 0) + (if i = l then 2 else 0) +
          (if i = a then 1 else 0) + (if i = b then 1 else 0))) μpi :=
    integrable_finsetSum s fun j hj ↦ integrable_finsetSum s fun l hl ↦ (h3 j l hj hl).1
  have hprod_id (d : Fin p → ℕ) (x : Fin p → ℝ) :
      ∏ i ∈ s, x i ^ (d i + (if i = a then 1 else 0) + if i = b then 1 else 0) =
        (∏ i ∈ s, x i ^ d i) * (x a * x b) := by
    have hsp : (∏ i ∈ s, x i ^ (d i + (if i = a then 1 else 0) + if i = b then 1 else 0)) =
        (∏ i ∈ s, x i ^ d i) *
          ∏ i ∈ s, x i ^ ((if i = a then 1 else 0) + if i = b then 1 else 0) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [add_assoc, pow_add]
    rw [hsp, prod_two_pows_eq ha_s hb_s, pow_one, pow_one]
  have hrew : (fun x : Fin p → ℝ ↦ (g₀ (x i₀) + c * ∑ j ∈ s, x j ^ 2) ^ 2 * x a * x b) =
      fun x ↦
        (g₀ (x i₀) ^ 2 * ∏ i ∈ s, x i ^ ((if i = a then 1 else 0) + if i = b then 1 else 0)) +
        (∑ j ∈ s, (2 * c * g₀ (x i₀)) * ∏ i ∈ s, x i ^
          ((if i = j then 2 else 0) + (if i = a then 1 else 0) + if i = b then 1 else 0)) +
        (∑ j ∈ s, ∑ l ∈ s, c ^ 2 * ∏ i ∈ s, x i ^
          ((if i = j then 2 else 0) + (if i = l then 2 else 0) +
            (if i = a then 1 else 0) + if i = b then 1 else 0)) := by
    ext x
    rw [prod_two_pows_eq ha_s hb_s, pow_one, pow_one]
    have ht2 (j : Fin p) (hj : j ∈ s) :
        (2 * c * g₀ (x i₀)) * ∏ i ∈ s, x i ^
          ((if i = j then 2 else 0) + (if i = a then 1 else 0) + if i = b then 1 else 0) =
          (2 * c * g₀ (x i₀)) * x j ^ 2 * x a * x b := by
      rw [hprod_id _ x, prod_single_pow_eq hj]; ring
    have ht3 (j l : Fin p) (hj : j ∈ s) (hl : l ∈ s) :
        c ^ 2 * ∏ i ∈ s, x i ^
          ((if i = j then 2 else 0) + (if i = l then 2 else 0) +
            (if i = a then 1 else 0) + if i = b then 1 else 0) =
          ((c ^ 2 * x a * x b) * x j ^ 2) * x l ^ 2 := by
      rw [hprod_id _ x, prod_two_pows_eq hj hl]; ring
    have hs2 : ∑ j ∈ s, (2 * c * g₀ (x i₀)) * ∏ i ∈ s, x i ^
          ((if i = j then 2 else 0) + (if i = a then 1 else 0) + if i = b then 1 else 0) =
        2 * c * g₀ (x i₀) * (∑ j ∈ s, x j ^ 2) * x a * x b := by
      rw [Finset.sum_congr rfl fun j hj ↦ ht2 j hj]
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hs3 : ∑ j ∈ s, ∑ l ∈ s, c ^ 2 * ∏ i ∈ s, x i ^
          ((if i = j then 2 else 0) + (if i = l then 2 else 0) +
            (if i = a then 1 else 0) + if i = b then 1 else 0) =
        c ^ 2 * (∑ j ∈ s, x j ^ 2) ^ 2 * x a * x b := by
      calc ∑ j ∈ s, ∑ l ∈ s, c ^ 2 * ∏ i ∈ s, x i ^
            ((if i = j then 2 else 0) + (if i = l then 2 else 0) +
              (if i = a then 1 else 0) + if i = b then 1 else 0)
          = ∑ j ∈ s, ∑ l ∈ s, ((c ^ 2 * x a * x b) * x j ^ 2) * x l ^ 2 :=
            Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun l hl ↦ ht3 j l hj hl
        _ = c ^ 2 * (∑ j ∈ s, x j ^ 2) ^ 2 * x a * x b := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rw [← Finset.mul_sum]; ring
    rw [hs2, hs3]; ring
  have hint12 : Integrable (fun x : Fin p → ℝ ↦
      (g₀ (x i₀) ^ 2 * ∏ i ∈ s, x i ^ ((if i = a then 1 else 0) + if i = b then 1 else 0)) +
      (∑ j ∈ s, (2 * c * g₀ (x i₀)) * ∏ i ∈ s, x i ^
        ((if i = j then 2 else 0) + (if i = a then 1 else 0) + if i = b then 1 else 0))) μpi :=
    h1.1.add hint2
  have hint3_inner (j : Fin p) (hj : j ∈ s) :
      ∫ x : Fin p → ℝ, ∑ l ∈ s, c ^ 2 * ∏ i ∈ s, x i ^
        ((if i = j then 2 else 0) + (if i = l then 2 else 0) +
          (if i = a then 1 else 0) + (if i = b then 1 else 0)) ∂μpi =
      ∑ l ∈ s, ∫ x : Fin p → ℝ, c ^ 2 * ∏ i ∈ s, x i ^
        ((if i = j then 2 else 0) + (if i = l then 2 else 0) +
          (if i = a then 1 else 0) + (if i = b then 1 else 0)) ∂μpi :=
    integral_finsetSum s fun l hl ↦ (h3 j l hj hl).1
  rw [hrew, integral_add hint12 hint3, integral_add h1.1 hint2, h1.2,
    integral_finsetSum s fun j hj ↦ (h2 j hj).1,
    integral_finsetSum s fun j hj ↦ integrable_finsetSum s fun l hl ↦ (h3 j l hj hl).1,
    Finset.sum_congr rfl hint3_inner]
  simp only [Finset.sum_congr rfl fun j hj ↦ (h2 j hj).2,
    Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun l hl ↦ (h3 j l hj hl).2,
    Finset.sum_const_zero, add_zero]

lemma integral_pi_orth_diag {p : ℕ} (hp2 : 2 ≤ p) (μ₀ : ℝ) (i₀ k : Fin p)
    (hk : k ≠ i₀) (g₀ : ℝ → ℝ) (hg₀1 : Integrable g₀ (gaussianReal μ₀ 1))
    (hg₀2 : Integrable (fun t ↦ g₀ t ^ 2) (gaussianReal μ₀ 1)) (c : ℝ) :
    ∫ x : Fin p → ℝ, (g₀ (x i₀) + c * ∑ j ∈ Finset.univ.erase i₀, x j ^ 2) ^ 2 * x k ^ 2
      ∂(Measure.pi fun i ↦ gaussianReal (if i = i₀ then μ₀ else 0) 1) =
      (∫ t : ℝ, g₀ t ^ 2 ∂(gaussianReal μ₀ 1)) +
        2 * c * ((p : ℝ) + 1) * (∫ t : ℝ, g₀ t ∂(gaussianReal μ₀ 1)) +
        c ^ 2 * (((p : ℝ) + 1) * ((p : ℝ) + 3)) := by
  let μpi : Measure (Fin p → ℝ) := Measure.pi fun i ↦ gaussianReal (if i = i₀ then μ₀ else 0) 1
  let s := Finset.univ.erase i₀
  let s' := s.erase k
  have hk_s : k ∈ s := Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
  have hs'_card : (s'.card : ℝ) = (p : ℝ) - 2 := by
    have hs : s.card = p - 1 := by
      simp [s, Finset.card_erase_of_mem (Finset.mem_univ i₀), Fintype.card_fin]
    have hs' : s'.card = p - 2 := by rw [Finset.card_erase_of_mem hk_s, hs]; omega
    rw [hs', Nat.cast_sub hp2, Nat.cast_ofNat]
  have h1_int : Integrable (fun x : Fin p → ℝ ↦
      g₀ (x i₀) ^ 2 * ∏ i ∈ s, x i ^ (if i = k then 2 else 0)) μpi :=
    integrable_pi_gaussian_g₀_mul_prod μ₀ i₀ (fun t ↦ g₀ t ^ 2) hg₀2
      (fun i ↦ if i = k then 2 else 0)
  have h2_int (j : Fin p) (_ : j ∈ s) := integrable_pi_gaussian_g₀_mul_prod μ₀ i₀
    (fun t ↦ 2 * c * g₀ t) (hg₀1.const_mul (2 * c))
    (fun i ↦ (if i = j then 2 else 0) + (if i = k then 2 else 0))
  have h3_int (j l : Fin p) (_ : j ∈ s) (_ : l ∈ s) := integrable_pi_gaussian_g₀_mul_prod μ₀ i₀
    (fun _ ↦ c ^ 2) (integrable_const (c ^ 2))
    (fun i ↦ (if i = j then 2 else 0) + (if i = l then 2 else 0) + (if i = k then 2 else 0))
  have hint2 : Integrable (fun x : Fin p → ℝ ↦
      ∑ j ∈ s, (2 * c * g₀ (x i₀)) * ∏ i ∈ s, x i ^
        ((if i = j then 2 else 0) + (if i = k then 2 else 0))) μpi :=
    integrable_finsetSum s h2_int
  have hint3 : Integrable (fun x : Fin p → ℝ ↦
      ∑ j ∈ s, ∑ l ∈ s, c ^ 2 * ∏ i ∈ s, x i ^
        ((if i = j then 2 else 0) + (if i = l then 2 else 0) + (if i = k then 2 else 0))) μpi :=
    integrable_finsetSum s fun j hj ↦ integrable_finsetSum s fun l hl ↦ h3_int j l hj hl
  have hrew : (fun x : Fin p → ℝ ↦ (g₀ (x i₀) + c * ∑ j ∈ s, x j ^ 2) ^ 2 * x k ^ 2) =
      fun x ↦
        (g₀ (x i₀) ^ 2 * ∏ i ∈ s, x i ^ (if i = k then 2 else 0)) +
        (∑ j ∈ s, (2 * c * g₀ (x i₀)) * ∏ i ∈ s, x i ^
          ((if i = j then 2 else 0) + (if i = k then 2 else 0))) +
        (∑ j ∈ s, ∑ l ∈ s, c ^ 2 * ∏ i ∈ s, x i ^
          ((if i = j then 2 else 0) + (if i = l then 2 else 0) + (if i = k then 2 else 0))) := by
    ext x
    rw [prod_single_pow_eq hk_s]
    have hs2 : ∑ j ∈ s, (2 * c * g₀ (x i₀)) * ∏ i ∈ s, x i ^
          ((if i = j then 2 else 0) + (if i = k then 2 else 0)) =
        2 * c * g₀ (x i₀) * (∑ j ∈ s, x j ^ 2) * x k ^ 2 := by
      have ht (j : Fin p) (hj : j ∈ s) :
          (2 * c * g₀ (x i₀)) * ∏ i ∈ s, x i ^
            ((if i = j then 2 else 0) + (if i = k then 2 else 0)) =
            (2 * c * g₀ (x i₀)) * x j ^ 2 * x k ^ 2 := by
        rw [prod_two_pows_eq hj hk_s]; ring
      rw [Finset.sum_congr rfl ht]
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hs3 : ∑ j ∈ s, ∑ l ∈ s, c ^ 2 * ∏ i ∈ s, x i ^
          ((if i = j then 2 else 0) + (if i = l then 2 else 0) + (if i = k then 2 else 0)) =
        c ^ 2 * (∑ j ∈ s, x j ^ 2) ^ 2 * x k ^ 2 := by
      have ht (j : Fin p) (hj : j ∈ s) (l : Fin p) (hl : l ∈ s) :
          c ^ 2 * ∏ i ∈ s, x i ^
            ((if i = j then 2 else 0) + (if i = l then 2 else 0) + (if i = k then 2 else 0)) =
            ((c ^ 2 * x k ^ 2) * x j ^ 2) * x l ^ 2 := by
        have hsp : (∏ i ∈ s, x i ^ ((if i = j then 2 else 0) + (if i = l then 2 else 0) +
              (if i = k then 2 else 0))) =
            (∏ i ∈ s, x i ^ ((if i = j then 2 else 0) + (if i = l then 2 else 0))) *
              (∏ i ∈ s, x i ^ (if i = k then 2 else 0)) := by
          rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ pow_add _ _ _
        rw [hsp, prod_two_pows_eq hj hl, prod_single_pow_eq hk_s]; ring
      calc ∑ j ∈ s, ∑ l ∈ s, c ^ 2 * ∏ i ∈ s, x i ^
            ((if i = j then 2 else 0) + (if i = l then 2 else 0) + (if i = k then 2 else 0))
          = ∑ j ∈ s, ∑ l ∈ s, ((c ^ 2 * x k ^ 2) * x j ^ 2) * x l ^ 2 :=
            Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun l hl ↦ ht j hj l hl
        _ = c ^ 2 * (∑ j ∈ s, x j ^ 2) ^ 2 * x k ^ 2 := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rw [← Finset.mul_sum]; ring
    rw [hs2, hs3]; ring
  have hint12 : Integrable (fun x : Fin p → ℝ ↦
      (g₀ (x i₀) ^ 2 * ∏ i ∈ s, x i ^ (if i = k then 2 else 0)) +
      (∑ j ∈ s, (2 * c * g₀ (x i₀)) * ∏ i ∈ s, x i ^
        ((if i = j then 2 else 0) + (if i = k then 2 else 0)))) μpi :=
    h1_int.add hint2
  have hint3_inner (j : Fin p) (hj : j ∈ s) :
      ∫ x : Fin p → ℝ, ∑ l ∈ s, c ^ 2 * ∏ i ∈ s, x i ^
        ((if i = j then 2 else 0) + (if i = l then 2 else 0) + (if i = k then 2 else 0)) ∂μpi =
      ∑ l ∈ s, ∫ x : Fin p → ℝ, c ^ 2 * ∏ i ∈ s, x i ^
        ((if i = j then 2 else 0) + (if i = l then 2 else 0) + (if i = k then 2 else 0)) ∂μpi :=
    integral_finsetSum s fun l hl ↦ h3_int j l hj hl
  rw [hrew, integral_add hint12 hint3, integral_add h1_int hint2,
    integral_pi_gaussian_single_factor μ₀ i₀ (fun t ↦ g₀ t ^ 2),
    integral_finsetSum s h2_int,
    integral_finsetSum s fun j hj ↦ integrable_finsetSum s fun l hl ↦ h3_int j l hj hl,
    Finset.sum_congr rfl hint3_inner]
  have hv1 : (∏ i ∈ s, ∫ t : ℝ, t ^ (if i = k then 2 else 0) ∂(gaussianReal 0 1)) = 1 := by
    rw [Finset.prod_eq_single k]
    · simp [integral_sq_gaussianReal_one]
    · intro i _ hik; simp [hik]
    · intro hm; exact absurd hk_s hm
  have hv2 : (∑ j ∈ s, ∏ i ∈ s, ∫ t : ℝ,
      t ^ ((if i = j then 2 else 0) + (if i = k then 2 else 0)) ∂(gaussianReal 0 1)) =
      (p : ℝ) + 1 := by
    rw [← Finset.add_sum_erase s _ hk_s]
    have hk_term : (∏ i ∈ s, ∫ t : ℝ,
        t ^ ((if i = k then 2 else 0) + (if i = k then 2 else 0)) ∂(gaussianReal 0 1)) = 3 := by
      rw [Finset.prod_eq_single k]
      · simp [integral_pow_four_gaussianReal_one]
      · intro i _ hik; simp [hik]
      · intro hm; exact absurd hk_s hm
    have hj_term (j : Fin p) (hj : j ∈ s') : (∏ i ∈ s, ∫ t : ℝ,
        t ^ ((if i = j then 2 else 0) + (if i = k then 2 else 0)) ∂(gaussianReal 0 1)) = 1 := by
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      have hj_s : j ∈ s := (Finset.mem_erase.mp hj).2
      rw [← Finset.mul_prod_erase s _ hk_s,
        ← Finset.mul_prod_erase (s.erase k) _ (Finset.mem_erase.mpr ⟨hjk, hj_s⟩),
        Finset.prod_eq_one (fun r hr ↦ by
          have hr1 : r ≠ j := (Finset.mem_erase.mp hr).1
          have hr2 : r ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [hr1, hr2])]
      simp [hjk, hjk.symm, integral_sq_gaussianReal_one]
    rw [hk_term, Finset.sum_congr rfl hj_term, Finset.sum_const, nsmul_eq_mul, mul_one, hs'_card]
    ring
  have hv3 : (∑ j ∈ s, ∑ l ∈ s, ∏ i ∈ s, ∫ t : ℝ,
      t ^ ((if i = j then 2 else 0) + (if i = l then 2 else 0) + (if i = k then 2 else 0))
        ∂(gaussianReal 0 1)) =
      ((p : ℝ) + 1) * ((p : ℝ) + 3) := by
    let f : Fin p → Fin p → ℝ := fun j l ↦
      if j = k ∧ l = k then 15 else if j = k ∨ l = k ∨ j = l then 3 else 1
    have hfg : ∑ j ∈ s, ∑ l ∈ s, ∏ i ∈ s, ∫ t : ℝ,
        t ^ ((if i = j then 2 else 0) + (if i = l then 2 else 0) + (if i = k then 2 else 0))
          ∂(gaussianReal 0 1) = ∑ j ∈ s, ∑ l ∈ s, f j l :=
      Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun l hl ↦ prod_even_sq_eval hj hl hk_s
    rw [hfg, ← Finset.add_sum_erase s _ hk_s]
    have hfirst : ∑ l ∈ s, f k l = 15 + 3 * ((p : ℝ) - 2) := by
      rw [← Finset.add_sum_erase s _ hk_s]
      have hfkk : f k k = 15 := by simp [f]
      have hfkj (l : Fin p) (hl : l ∈ s') : f k l = 3 := by
        have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
        simp [f, hlk]
      rw [hfkk, Finset.sum_congr rfl hfkj, Finset.sum_const, nsmul_eq_mul, hs'_card]; ring
    have hrest (j : Fin p) (hj : j ∈ s') :
        ∑ l ∈ s, f j l = 3 + (3 + ((p : ℝ) - 3)) := by
      have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
      rw [← Finset.add_sum_erase s _ hk_s]
      have hfjk : f j k = 3 := by simp [f, hjk]
      rw [hfjk]
      congr 1
      rw [← Finset.add_sum_erase s' _ hj]
      have hfjj : f j j = 3 := by simp [f, hjk]
      have hfjl (l : Fin p) (hl : l ∈ s'.erase j) : f j l = 1 := by
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hlk : l ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        simp [f, hjk, hlk, hlj.symm]
      have hs''_card : ((s'.erase j).card : ℝ) = (p : ℝ) - 3 := by
        have h1 : (s'.erase j).card = s'.card - 1 := Finset.card_erase_of_mem hj
        have hpos : 0 < s'.card := Finset.card_pos.mpr ⟨j, hj⟩
        rw [h1, Nat.cast_sub hpos, Nat.cast_one, hs'_card]; ring
      rw [hfjj, Finset.sum_congr rfl hfjl, Finset.sum_const, nsmul_eq_mul, mul_one, hs''_card]
    rw [hfirst, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hs'_card]; ring
  have hsum2_eq : ∑ j ∈ s, ∫ x : Fin p → ℝ, (2 * c * g₀ (x i₀)) * ∏ i ∈ s, x i ^
        ((if i = j then 2 else 0) + (if i = k then 2 else 0)) ∂μpi =
      2 * c * ((p : ℝ) + 1) * (∫ t : ℝ, g₀ t ∂(gaussianReal μ₀ 1)) := by
    have hstep (j : Fin p) (_ : j ∈ s) :
        ∫ x : Fin p → ℝ, (2 * c * g₀ (x i₀)) * ∏ i ∈ s, x i ^
          ((if i = j then 2 else 0) + (if i = k then 2 else 0)) ∂μpi =
        (∫ t : ℝ, 2 * c * g₀ t ∂(gaussianReal μ₀ 1)) * ∏ i ∈ s, ∫ t : ℝ,
          t ^ ((if i = j then 2 else 0) + (if i = k then 2 else 0)) ∂(gaussianReal 0 1) :=
      integral_pi_gaussian_single_factor μ₀ i₀ (fun t ↦ 2 * c * g₀ t) _
    rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum, hv2, integral_const_mul]
    ring
  have hsum3_eq : ∑ j ∈ s, ∑ l ∈ s, ∫ x : Fin p → ℝ, c ^ 2 * ∏ i ∈ s, x i ^
        ((if i = j then 2 else 0) + (if i = l then 2 else 0) + (if i = k then 2 else 0)) ∂μpi =
      c ^ 2 * (((p : ℝ) + 1) * ((p : ℝ) + 3)) := by
    have hstep (j l : Fin p) :
        ∫ x : Fin p → ℝ, c ^ 2 * ∏ i ∈ s, x i ^
          ((if i = j then 2 else 0) + (if i = l then 2 else 0) + (if i = k then 2 else 0)) ∂μpi =
        c ^ 2 * ∏ i ∈ s, ∫ t : ℝ,
          t ^ ((if i = j then 2 else 0) + (if i = l then 2 else 0) +
            (if i = k then 2 else 0)) ∂(gaussianReal 0 1) := by
      have h0 := integral_pi_gaussian_single_factor μ₀ i₀ (fun _ ↦ c ^ 2)
        (fun i ↦ (if i = j then 2 else 0) + (if i = l then 2 else 0) + (if i = k then 2 else 0))
      simpa only [integral_const, probReal_univ, one_smul] using h0
    simp_rw [hstep, ← Finset.mul_sum, hv3]
  rw [hv1, mul_one, hsum2_eq, hsum3_eq]

lemma integrable_orthComplProj_poly_gaussianLocationMixture {p : ℕ}
    {α₁ α₂ : ℝ} (_hα₁ : 0 ≤ α₁) (_hα₂ : 0 ≤ α₂) (m : EuclideanSpace ℝ (Fin p))
    (a₀ a₁ a₂ c : ℝ) :
    let μ_z := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
    let w := ‖m‖⁻¹ • m
    let Q := orthComplProjMatrix m
    let G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
      fun z ↦ (a₀ + a₁ * ⟪w, z⟫ + a₂ * ⟪w, z⟫ ^ 2 + c * ‖Q.toEuclideanLin z‖ ^ 2) •
        Q.toEuclideanLin z
    Continuous G ∧ MemLp G 2 μ_z := by
  dsimp only
  set w := ‖m‖⁻¹ • m
  set Q := orthComplProjMatrix m
  let G : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun z ↦ (a₀ + a₁ * ⟪w, z⟫ + a₂ * ⟪w, z⟫ ^ 2 + c * ‖Q.toEuclideanLin z‖ ^ 2) •
      Q.toEuclideanLin z
  have hQ_cont : Continuous fun z : EuclideanSpace ℝ (Fin p) ↦ Q.toEuclideanLin z :=
    Q.toEuclideanLin.toContinuousLinearMap.continuous
  have hw_cont : Continuous fun z : EuclideanSpace ℝ (Fin p) ↦ ⟪w, z⟫ :=
    continuous_const.inner continuous_id
  have hG_cont : Continuous G :=
    (((continuous_const.add (continuous_const.mul hw_cont)).add
      (continuous_const.mul (hw_cont.pow 2))).add
      (continuous_const.mul (hQ_cont.norm.pow 2))).smul hQ_cont
  let C : ℝ := (|a₀| + |a₁| * ‖w‖ + |a₂| * ‖w‖ ^ 2 + |c| * ‖Q‖ ^ 2 + 1) * (‖Q‖ + 1)
  have hmem : MemLp G 2 (gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1) := by
    refine memLp_of_norm_le_pow_gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1 2
      hG_cont.measurable (C := C) (d := 3) fun z ↦ ?_
    have hQz : ‖Q.toEuclideanLin z‖ ≤ ‖Q‖ * ‖z‖ := norm_toEuclideanLin_le Q z
    have hwz : |⟪w, z⟫| ≤ ‖w‖ * ‖z‖ := abs_real_inner_le_norm w z
    have htri : |a₀ + a₁ * ⟪w, z⟫ + a₂ * ⟪w, z⟫ ^ 2 + c * ‖Q.toEuclideanLin z‖ ^ 2| ≤
        (|a₀| + |a₁| * ‖w‖ + |a₂| * ‖w‖ ^ 2 + |c| * ‖Q‖ ^ 2 + 1) * (1 + ‖z‖) ^ 2 := by
      have h1 : |a₀ + a₁ * ⟪w, z⟫ + a₂ * ⟪w, z⟫ ^ 2 + c * ‖Q.toEuclideanLin z‖ ^ 2| ≤
          |a₀| + |a₁| * |⟪w, z⟫| + |a₂| * |⟪w, z⟫| ^ 2 + |c| * ‖Q.toEuclideanLin z‖ ^ 2 := by
        have t1 := (abs_add_le (a₀ + a₁ * ⟪w, z⟫ + a₂ * ⟪w, z⟫ ^ 2)
          (c * ‖Q.toEuclideanLin z‖ ^ 2)).trans
          (add_le_add ((abs_add_le (a₀ + a₁ * ⟪w, z⟫) (a₂ * ⟪w, z⟫ ^ 2)).trans
            (add_le_add (abs_add_le a₀ (a₁ * ⟪w, z⟫)) le_rfl)) le_rfl)
        simpa only [abs_mul, abs_pow, abs_of_nonneg (sq_nonneg ‖Q.toEuclideanLin z‖)] using t1
      have ha1 : |a₁| * |⟪w, z⟫| ≤ |a₁| * (‖w‖ * ‖z‖) :=
        mul_le_mul_of_nonneg_left hwz (abs_nonneg a₁)
      have ha2 : |a₂| * |⟪w, z⟫| ^ 2 ≤ |a₂| * (‖w‖ * ‖z‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hwz 2) (abs_nonneg a₂)
      have hc : |c| * ‖Q.toEuclideanLin z‖ ^ 2 ≤ |c| * (‖Q‖ * ‖z‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hQz 2) (abs_nonneg c)
      have hz0 : (1 : ℝ) ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
      have hz1 : ‖z‖ ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
      have hz2 : ‖z‖ ^ 2 ≤ (1 + ‖z‖) ^ 2 := by nlinarith [norm_nonneg z]
      have hbd : |a₀| + |a₁| * (‖w‖ * ‖z‖) + |a₂| * (‖w‖ * ‖z‖) ^ 2 + |c| * (‖Q‖ * ‖z‖) ^ 2 ≤
          (|a₀| + |a₁| * ‖w‖ + |a₂| * ‖w‖ ^ 2 + |c| * ‖Q‖ ^ 2 + 1) * (1 + ‖z‖) ^ 2 := by
        nlinarith [abs_nonneg a₀, mul_nonneg (abs_nonneg a₁) (norm_nonneg w),
          mul_nonneg (abs_nonneg a₂) (sq_nonneg ‖w‖),
          mul_nonneg (abs_nonneg c) (sq_nonneg ‖Q‖)]
      linarith
    rw [norm_smul, Real.norm_eq_abs]
    have hnn1 : 0 ≤ |a₀| + |a₁| * ‖w‖ + |a₂| * ‖w‖ ^ 2 + |c| * ‖Q‖ ^ 2 + 1 := by positivity
    have hnn2 : 0 ≤ (1 + ‖z‖) ^ 2 := sq_nonneg _
    calc |a₀ + a₁ * ⟪w, z⟫ + a₂ * ⟪w, z⟫ ^ 2 + c * ‖Q.toEuclideanLin z‖ ^ 2| *
          ‖Q.toEuclideanLin z‖
        ≤ ((|a₀| + |a₁| * ‖w‖ + |a₂| * ‖w‖ ^ 2 + |c| * ‖Q‖ ^ 2 + 1) * (1 + ‖z‖) ^ 2) *
            ((‖Q‖ + 1) * (1 + ‖z‖)) :=
          mul_le_mul htri (by nlinarith [norm_nonneg Q, norm_nonneg z]) (norm_nonneg _)
            (mul_nonneg hnn1 hnn2)
      _ = C * (1 + ‖z‖) ^ 3 := by dsimp only [C]; ring
  exact ⟨hG_cont, hmem⟩

lemma orth_basis_rotation_props {p : ℕ} (hp : 0 < p) {m : EuclideanSpace ℝ (Fin p)}
    (hm : m ≠ 0) (b : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)))
    (hb0 : b ⟨0, hp⟩ = ‖m‖⁻¹ • m) :
    let O : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦ (b i).ofLp j
    O ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧
      (∀ i z, (O.toEuclideanLin z).ofLp i = ⟪b i, z⟫) ∧
      (∀ z, orthComplProjMatrix m *ᵥ z.ofLp =
        (∑ j ∈ Finset.univ.erase ⟨0, hp⟩, ⟪b j, z⟫ • b j).ofLp) ∧
      (∀ z, ‖(orthComplProjMatrix m).toEuclideanLin z‖ ^ 2 =
        ∑ j ∈ Finset.univ.erase ⟨0, hp⟩, ⟪b j, z⟫ ^ 2) ∧
      O.toEuclideanLin m = √(‖m‖ ^ 2) • EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ) := by
  dsimp only
  let O : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦ (b i).ofLp j
  have hOOt : O * Oᵀ = 1 := by
    ext i j
    simp only [O, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have hi : ∑ k : Fin p, (b i).ofLp k * (b j).ofLp k = ⟪b i, b j⟫ := by
      simp [PiLp.inner_apply, mul_comm]
    rw [hi, orthonormal_iff_ite.mp b.orthonormal i j]
  have hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ := (Matrix.mem_orthogonalGroup_iff _ _).mpr hOOt
  have hOz (i : Fin p) (z : EuclideanSpace ℝ (Fin p)) : (O.toEuclideanLin z).ofLp i = ⟪b i, z⟫ := by
    simp [O, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      PiLp.inner_apply, mul_comm]
  have hw_orth (z : EuclideanSpace ℝ (Fin p)) :
      ((orthComplProjMatrix m).toEuclideanLin z) = z - ⟪‖m‖⁻¹ • m, z⟫ • (‖m‖⁻¹ • m) := by
    ext r
    simp only [toEuclideanLin_ofLp_local, orthComplProjMatrix_def, lineProjMatrix_def,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      inner_eq_dotProduct_local, WithLp.ofLp_smul, smul_dotProduct]
    have hm_ne : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
    field_simp [hm_ne]
  have hQz (z : EuclideanSpace ℝ (Fin p)) :
      (orthComplProjMatrix m).toEuclideanLin z =
        ∑ j ∈ Finset.univ.erase ⟨0, hp⟩, ⟪b j, z⟫ • b j := by
    rw [hw_orth, ← hb0]
    conv_lhs =>
      arg 1
      rw [← b.sum_repr z, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hp⟩)]
    simp_rw [b.repr_apply_apply]; abel
  have hQz_sq (z : EuclideanSpace ℝ (Fin p)) :
      ‖(orthComplProjMatrix m).toEuclideanLin z‖ ^ 2 =
        ∑ j ∈ Finset.univ.erase ⟨0, hp⟩, ⟪b j, z⟫ ^ 2 := by
    rw [hQz, ← real_inner_self_eq_norm_sq]
    simp_rw [inner_sum, sum_inner, inner_smul_left, inner_smul_right, starRingEnd_apply,
      star_trivial, orthonormal_iff_ite.mp b.orthonormal]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp [sq]
    · intro r _ hrj; simp [hrj]
    · intro hjm; exact absurd hj hjm
  have hsing (i : Fin p) : (EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ)) i =
      if i = ⟨0, hp⟩ then 1 else 0 := by
    have h1 := EuclideanSpace.inner_single_left i (1 : ℝ) (EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ))
    simp only [starRingEnd_apply, star_trivial, one_mul] at h1
    rw [← h1, orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin p))]
  have hOm : O.toEuclideanLin m = √(‖m‖ ^ 2) • EuclideanSpace.single ⟨0, hp⟩ (1 : ℝ) := by
    ext i
    rw [hOz]
    by_cases hi : i = ⟨0, hp⟩
    · subst hi
      simp only [hb0, PiLp.smul_apply, hsing, ↓reduceIte, smul_eq_mul, mul_one,
        real_inner_smul_left, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg m)]
      have hm_ne : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
      field_simp [hm_ne]
    · have hi' : ⟪b i, b ⟨0, hp⟩⟫ = 0 := by
        rw [orthonormal_iff_ite.mp b.orthonormal]; simp [hi]
      have hm_eq : m = ‖m‖ • b ⟨0, hp⟩ := by
        rw [hb0, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hm), one_smul]
      simp only [PiLp.smul_apply, hsing, hi, ↓reduceIte, smul_eq_mul, mul_zero]
      rw [hm_eq, inner_smul_right, hi', mul_zero]
  refine ⟨hO, hOz, fun z ↦ ?_, hQz_sq, hOm⟩
  rw [← toEuclideanLin_ofLp_local, hQz]

end GaussianProductIntegrals

end Papers.arxiv_2508_02412
