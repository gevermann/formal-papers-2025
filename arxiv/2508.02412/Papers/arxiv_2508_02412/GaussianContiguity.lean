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

public import Papers.arxiv_2508_02412.AffineEquivariance
public import Papers.arxiv_2508_02412.MethodOfMomentsJointLimit

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Orthogonal Contiguity Lower Bound and Parameter Invariance for Affine Equivariant Estimators

This module establishes the finite-sample Gaussian mixture contiguity obstruction and orthogonal
transitivity infrastructure needed for the strict positivity $C > 0$ and parameter invariance in
Theorems 2 and 3 of Una
Radojičić, Klaus Nordhausen, and Joni Virta, *Unsupervised linear discrimination using skewness*,
`arXiv:2508.02412v1`:

1. `isLittleOInProb_of_tendstoInDistribution_zero`: distributional convergence to
   `multivariateGaussian 0 0` implies `o_P(1)`.
2. `exists_orthogonal_toEuclideanLin_eq_of_norm_eq`: Householder reflection mapping any vector
   $\mathbf{m}_1 \in \mathbb{R}^p$ to any $\mathbf{m}_2 \in \mathbb{R}^p$ of equal Euclidean norm.
3. `not_isLittleOInProb_sqrt_norm_inv_smul_of_sampleAffineEquivariant`: when $p \ge 2$, no
   measurable sample affine equivariant estimator can achieve $\sqrt{n}$-superconsistency
   $\sqrt{n}(\|\hat{\boldsymbol{\theta}}(\mathbf{z}_i)\|^{-1}
   \hat{\boldsymbol{\theta}}(\mathbf{z}_i) - \|\mathbf{m}\|^{-1}\mathbf{m}) = o_P(1)$ on the
   standardized Gaussian location mixture, proved via local $O(n^{-1/2})$ rational planar rotations
   and a division-free second-moment Gaussian mixture density bound.
4. `limiting_cov_const_invariant_of_same_tau`: when $p \ge 2$, the limiting covariance constant $C$
   of a measurable sample affine equivariant estimator depends on
   $(\boldsymbol{\mu}_1, \boldsymbol{\mu}_2, \boldsymbol{\Sigma})$ solely through $\tau$.

## Source correspondence

Supports Section 3 (`\label{theo:form_of_the_limiting_cov}`, `main.tex`
lines 158–186) of `main.tex` (`arXiv:2508.02412v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Degenerate Gaussian Limit and Householder Orthogonal Transitivity -/

section OrthogonalHelpers

private lemma toEuclideanLin_ofLp_gc {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) :
    (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v

private lemma toEuclideanLin_mul_gc {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin r)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  have h := congr_fun (Matrix.mulVec_mulVec v.ofLp A B) i
  simpa only [toEuclideanLin_ofLp_gc] using h.symm

private lemma inner_eq_dotProduct_gc {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma norm_orthogonal_toEuclideanLin_gc {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖O.toEuclideanLin v‖ = ‖v‖ := by
  have hOtO : Oᵀ * O = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hO
  have hsq : ‖O.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_dotProduct_gc,
      inner_eq_dotProduct_gc, toEuclideanLin_ofLp_gc, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hOtO, Matrix.one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Distributional convergence to `multivariateGaussian 0 0` implies `o_P(1)`. -/
theorem isLittleOInProb_of_tendstoInDistribution_zero {p : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin p)}
    (hX : TendstoInDistribution X atTop id P
      (multivariateGaussian 0 (0 : Matrix (Fin p) (Fin p) ℝ))) :
    IsLittleOInProb P X := by
  rw [isLittleOInProb_def]
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro η hη
  let F : Set (EuclideanSpace ℝ (Fin p)) := {x | ε ≤ ‖x‖}
  have hF_closed : IsClosed F := isClosed_le continuous_const continuous_norm
  have hμF : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p))
      (0 : Matrix (Fin p) (Fin p) ℝ)) F = 0 := by
    rw [TauCeti.Probability.multivariateGaussian_zero_right,
      Measure.dirac_apply' _ hF_closed.measurableSet]
    have h0 : (0 : EuclideanSpace ℝ (Fin p)) ∉ F := by simp [F, not_le.mpr hε]
    simp [h0]
  have hlimsup :
      (atTop.limsup fun n ↦ ((⟨(P n).map (X n), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) :
        Measure (EuclideanSpace ℝ (Fin p))) F) ≤
      ((⟨Measure.map id (multivariateGaussian 0 0), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin p))) :
        Measure (EuclideanSpace ℝ (Fin p))) F :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hX.tendsto hF_closed
  simp only [Measure.map_id, hμF] at hlimsup
  have hlt : (atTop.limsup fun n ↦ ((P n).map (X n)) F) < ENNReal.ofReal η :=
    hlimsup.trans_lt (ENNReal.ofReal_pos.mpr hη)
  filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
  have hmap : ((P n).map (X n)) F = (P n) {ω | ε ≤ ‖X n ω‖} :=
    Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable n) hF_closed.measurableSet
  rw [hmap] at hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact ENNReal.toReal_lt_of_lt_ofReal hn

/-- Householder orthogonal reflection mapping `m₁` to `m₂` whenever `‖m₁‖ = ‖m₂‖`. -/
theorem exists_orthogonal_toEuclideanLin_eq_of_norm_eq {p : ℕ}
    {m₁ m₂ : EuclideanSpace ℝ (Fin p)} (hnorm : ‖m₁‖ = ‖m₂‖) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin p) ℝ, O.toEuclideanLin m₁ = m₂ := by
  by_cases hEq : m₁ = m₂
  · refine ⟨1, Submonoid.one_mem _, ?_⟩
    simp [hEq, Matrix.toEuclideanLin]
  · set d : EuclideanSpace ℝ (Fin p) := m₁ - m₂
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hEq
    have hd_norm : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd_ne
    set v : EuclideanSpace ℝ (Fin p) := ‖d‖⁻¹ • d
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      rw [← inner_eq_dotProduct_gc, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg d)), inv_mul_cancel₀ hd_norm, one_pow]
    set O : Matrix (Fin p) (Fin p) ℝ :=
      (1 : Matrix (Fin p) (Fin p) ℝ) - (2 : ℝ) • Matrix.vecMulVec v.ofLp v.ofLp
    have hO_symm : Oᵀ = O := by
      dsimp only [O]
      rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
    have hvv_mul : Matrix.vecMulVec v.ofLp v.ofLp * Matrix.vecMulVec v.ofLp v.ofLp =
        Matrix.vecMulVec v.ofLp v.ofLp := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
      calc ∑ x : Fin p, v.ofLp i * v.ofLp x * (v.ofLp x * v.ofLp j)
          = (v.ofLp i * v.ofLp j) * ∑ x : Fin p, v.ofLp x * v.ofLp x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = v.ofLp i * v.ofLp j := by
              have h1 : (∑ x : Fin p, v.ofLp x * v.ofLp x) = 1 := hv_dot
              rw [h1, mul_one]
    have hO_orth : O ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff', hO_symm]
      dsimp only [O]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hvv_mul]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have h2dm : 2 * ⟪d, m₁⟫ = ‖d‖ ^ 2 := by
      have hsub : ‖d‖ ^ 2 = ‖m₁‖ ^ 2 - 2 * ⟪m₁, m₂⟫ + ‖m₂‖ ^ 2 :=
        norm_sub_sq_real m₁ m₂
      have hin : ⟪d, m₁⟫ = ‖m₁‖ ^ 2 - ⟪m₁, m₂⟫ := by
        dsimp only [d]; rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm m₂ m₁]
      rw [hsub, hin, hnorm]; ring
    refine ⟨O, hO_orth, ?_⟩
    ext i
    rw [toEuclideanLin_ofLp_gc]
    dsimp only [O]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    have hvm : Matrix.vecMulVec v.ofLp v.ofLp *ᵥ m₁.ofLp = (v.ofLp ⬝ᵥ m₁.ofLp) • v.ofLp := by
      ext j
      simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hvm, ← inner_eq_dotProduct_gc]
    have hvm_in : ⟪v, m₁⟫ = ‖d‖⁻¹ * ⟪d, m₁⟫ := by dsimp only [v]; rw [real_inner_smul_left]
    rw [hvm_in]
    simp only [v, d, Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hscale : 2 * ((‖d‖⁻¹ * ⟪d, m₁⟫) * (‖d‖⁻¹ * (m₁ i - m₂ i))) = m₁ i - m₂ i := by
      have h1 : 2 * ((‖d‖⁻¹ * ⟪d, m₁⟫) * ‖d‖⁻¹) = (2 * ⟪d, m₁⟫) / ‖d‖ ^ 2 := by ring
      have h2 : 2 * ((‖d‖⁻¹ * ⟪d, m₁⟫) * (‖d‖⁻¹ * (m₁ i - m₂ i))) =
          (2 * ((‖d‖⁻¹ * ⟪d, m₁⟫) * ‖d‖⁻¹)) * (m₁ i - m₂ i) := by ring
      rw [h2, h1, h2dm, div_self (pow_ne_zero 2 hd_norm), one_mul]
    linarith

private lemma exists_unit_orth_gc {p : ℕ} (hp : 2 ≤ p)
    {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0) :
    ∃ t : EuclideanSpace ℝ (Fin p), ‖t‖ = 1 ∧ ⟪m, t⟫ = 0 := by
  have hex : ∃ i₀ : Fin p, m i₀ ≠ 0 := by
    by_contra! hall
    exact hm (by ext i; exact hall i)
  obtain ⟨i₀, hi₀⟩ := hex
  let i₁ : Fin p := ⟨(i₀.1 + 1) % p, Nat.mod_lt _ (by omega)⟩
  have hi₁_ne : i₁ ≠ i₀ := by
    intro hEq
    have hval := congrArg Fin.val hEq
    dsimp only [i₁] at hval
    have hmod : (i₀.1 + 1) % p = if i₀.1 + 1 < p then i₀.1 + 1 else 0 := by
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have heq_p : i₀.1 + 1 = p := by omega
        rw [heq_p, Nat.mod_self]
    rw [hmod] at hval
    split_ifs at hval <;> omega
  let v : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 ((Pi.single i₁ (m i₀) : Fin p → ℝ) - (Pi.single i₀ (m i₁) : Fin p → ℝ))
  have hv_ne : v ≠ 0 := by
    intro h0
    have hv1 := congrArg (fun x : EuclideanSpace ℝ (Fin p) ↦ x i₁) h0
    simp [v, hi₁_ne, hi₀] at hv1
  have hmv : ⟪m, v⟫ = 0 := by
    simp only [v, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
  · rw [inner_smul_right, hmv, mul_zero]

/-- Rational planar rotation in the 2-plane spanned by orthonormal `w, t` with Cayley parameter
`u : ℝ` (`cos φ = (1 - u^2)/(1 + u^2)`, `sin φ = 2u/(1 + u^2)`). -/
private noncomputable def rationalPlanarRot {p : ℕ}
    (w t : EuclideanSpace ℝ (Fin p)) (u : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  let c := (1 - u ^ 2) / (1 + u ^ 2)
  let s := (2 * u) / (1 + u ^ 2)
  (1 : Matrix (Fin p) (Fin p) ℝ) +
    (c - 1) • (Matrix.vecMulVec w.ofLp w.ofLp + Matrix.vecMulVec t.ofLp t.ofLp) +
    s • (Matrix.vecMulVec t.ofLp w.ofLp - Matrix.vecMulVec w.ofLp t.ofLp)

private lemma rationalPlanarRot_props {p : ℕ} {w t : EuclideanSpace ℝ (Fin p)}
    (hw : ‖w‖ = 1) (ht : ‖t‖ = 1) (hwt : ⟪w, t⟫ = 0) (u : ℝ) :
    let O := rationalPlanarRot w t u
    O ∈ Matrix.orthogonalGroup (Fin p) ℝ ∧
      ‖O.toEuclideanLin w - w‖ ^ 2 = 4 * u ^ 2 / (1 + u ^ 2) := by
  dsimp only
  set c : ℝ := (1 - u ^ 2) / (1 + u ^ 2)
  set s : ℝ := (2 * u) / (1 + u ^ 2)
  have h1u : 0 < 1 + u ^ 2 := by positivity
  have hcs : c ^ 2 + s ^ 2 = 1 := by dsimp only [c, s]; field_simp [h1u.ne']; ring
  have hc1s : (c - 1) ^ 2 + s ^ 2 = 4 * u ^ 2 / (1 + u ^ 2) := by
    dsimp only [c, s]; field_simp [h1u.ne']; ring
  have hww : w.ofLp ⬝ᵥ w.ofLp = 1 := by
    rw [← inner_eq_dotProduct_gc, real_inner_self_eq_norm_sq, hw, one_pow]
  have htt : t.ofLp ⬝ᵥ t.ofLp = 1 := by
    rw [← inner_eq_dotProduct_gc, real_inner_self_eq_norm_sq, ht, one_pow]
  have hwt_d : w.ofLp ⬝ᵥ t.ofLp = 0 := by rwa [← inner_eq_dotProduct_gc]
  have htw_d : t.ofLp ⬝ᵥ w.ofLp = 0 := by rw [dotProduct_comm, hwt_d]
  have hv_mul (a b x y : Fin p → ℝ) :
      Matrix.vecMulVec a b * Matrix.vecMulVec x y = (b ⬝ᵥ x) • Matrix.vecMulVec a y := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, dotProduct,
      smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  set P₂ : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.vecMulVec w.ofLp w.ofLp + Matrix.vecMulVec t.ofLp t.ofLp
  set J₂ : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.vecMulVec t.ofLp w.ofLp - Matrix.vecMulVec w.ofLp t.ofLp
  have hP₂_symm : P₂ᵀ = P₂ := by
    dsimp only [P₂]; rw [transpose_add, transpose_vecMulVec, transpose_vecMulVec]
  have hJ₂_skew : J₂ᵀ = -J₂ := by
    dsimp only [J₂]; rw [transpose_sub, transpose_vecMulVec, transpose_vecMulVec, neg_sub]
  have hPP : P₂ * P₂ = P₂ := by
    dsimp only [P₂]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hv_mul, hv_mul, hv_mul, hv_mul,
      hww, htt, hwt_d, htw_d]
    simp
  have hJJ : J₂ * J₂ = -P₂ := by
    dsimp only [J₂, P₂]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hv_mul, hv_mul, hv_mul, hv_mul,
      hww, htt, hwt_d, htw_d]
    ext i j; simp; ring
  have hPJ : P₂ * J₂ = J₂ := by
    dsimp only [P₂, J₂]
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, hv_mul, hv_mul, hv_mul, hv_mul,
      hww, htt, hwt_d, htw_d]
    ext i j; simp; ring
  have hJP : J₂ * P₂ = J₂ := by
    dsimp only [P₂, J₂]
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hv_mul, hv_mul, hv_mul, hv_mul,
      hww, htt, hwt_d, htw_d]
    ext i j; simp
  set O : Matrix (Fin p) (Fin p) ℝ := 1 + (c - 1) • P₂ + s • J₂
  have hO_eq : rationalPlanarRot w t u = O := rfl
  rw [hO_eq]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']
    have hOt : Oᵀ = 1 + (c - 1) • P₂ - s • J₂ := by
      dsimp only [O]
      rw [transpose_add, transpose_add, transpose_one, transpose_smul, transpose_smul,
        hP₂_symm, hJ₂_skew, smul_neg, ← sub_eq_add_neg]
    rw [hOt]
    dsimp only [O]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, hPP, hJJ, hPJ, hJP, smul_neg]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul]
    linear_combination P₂ i j * hcs
  · have hOw : O.toEuclideanLin w - w = (c - 1) • w + s • t := by
      have hv_ap (a b : Fin p → ℝ) :
          Matrix.vecMulVec a b *ᵥ w.ofLp = (b ⬝ᵥ w.ofLp) • a := by
        ext i; simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, mul_assoc,
          ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_comm]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, toEuclideanLin_ofLp_gc]
      dsimp only [O, P₂, J₂]
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.sub_mulVec, hv_ap, hv_ap, hv_ap, hv_ap,
        hww, htw_d]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hOw, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hw, ht, mul_one, mul_one, sq_abs, sq_abs, inner_smul_left, inner_smul_right, hwt]
    simp [hc1s]

end OrthogonalHelpers

/-! ### 2. Division-Free Gaussian Mixture Density Contiguity and $\sqrt{n}$-Lower Bound -/

section ContiguityLowerBound

private lemma two_term_sq_le_mul {α₁ α₂ u₁ u₂ v₁ v₂ w₁ w₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (h1 : u₁ ^ 2 ≤ v₁ * w₁) (h2 : u₂ ^ 2 ≤ v₂ * w₂) :
    (α₁ * u₁ + α₂ * u₂) ^ 2 ≤ (α₁ * v₁ + α₂ * v₂) * (α₁ * w₁ + α₂ * w₂) := by
  have hprod : (2 * (u₁ * u₂)) ^ 2 ≤ (v₁ * w₂ + v₂ * w₁) ^ 2 := by
    have hmul : u₁ ^ 2 * u₂ ^ 2 ≤ (v₁ * w₁) * (v₂ * w₂) :=
      mul_le_mul h1 h2 (sq_nonneg u₂) (mul_nonneg hv₁ hw₁)
    nlinarith [sq_nonneg (v₁ * w₂ - v₂ * w₁)]
  have hcross : 2 * (u₁ * u₂) ≤ v₁ * w₂ + v₂ * w₁ :=
    (abs_le_of_sq_le_sq' hprod (by positivity)).2
  nlinarith [mul_nonneg (sq_nonneg α₁) (sub_nonneg.mpr h1),
    mul_nonneg (sq_nonneg α₂) (sub_nonneg.mpr h2),
    mul_nonneg (mul_nonneg hα₁ hα₂) (sub_nonneg.mpr hcross)]

private lemma two_mul_le_add_of_sq_le_mul {a b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a ^ 2 ≤ b * c) :
    2 * a ≤ b + c := by
  have hsq : (2 * a) ^ 2 ≤ (b + c) ^ 2 := by nlinarith [sq_nonneg (b - c)]
  exact (abs_le_of_sq_le_sq' hsq (add_nonneg hb hc)).2

private noncomputable def stdMixPDFReal {p : ℕ} (α₁ α₂ : ℝ)
    (μ₁ μ₂ x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  α₁ * TauCeti.Probability.multivariateGaussianPDFReal μ₁ 1 x +
    α₂ * TauCeti.Probability.multivariateGaussianPDFReal μ₂ 1 x

private lemma stdMixPDFReal_nonneg {p : ℕ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (μ₁ μ₂ x : EuclideanSpace ℝ (Fin p)) :
    0 ≤ stdMixPDFReal α₁ α₂ μ₁ μ₂ x :=
  add_nonneg
    (mul_nonneg hα₁ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ₁ 1 x))
    (mul_nonneg hα₂ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ₂ 1 x))

private lemma measurable_stdMixPDFReal {p : ℕ} (α₁ α₂ : ℝ)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) :
    Measurable (stdMixPDFReal α₁ α₂ μ₁ μ₂) :=
  (measurable_const.mul (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ₁ 1)).add
    (measurable_const.mul (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ₂ 1))

private lemma gaussianLocationMixture_one_eq_withDensity {p : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) :
    gaussianLocationMixture α₁ α₂ μ₁ μ₂ 1 =
      volume.withDensity (fun x ↦ ENNReal.ofReal (stdMixPDFReal α₁ α₂ μ₁ μ₂ x)) := by
  ext s hs
  rw [gaussianLocationMixture_apply,
    TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one μ₁,
    TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one μ₂,
    withDensity_apply _ hs, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul _ (TauCeti.Probability.measurable_multivariateGaussianPDF μ₁ 1),
    ← lintegral_const_mul _ (TauCeti.Probability.measurable_multivariateGaussianPDF μ₂ 1),
    ← lintegral_add_left
      ((TauCeti.Probability.measurable_multivariateGaussianPDF μ₁ 1).const_mul _)]
  refine lintegral_congr fun x ↦ ?_
  simp only [TauCeti.Probability.multivariateGaussianPDF_def, stdMixPDFReal]
  rw [← ENNReal.ofReal_mul hα₁, ← ENNReal.ofReal_mul hα₂,
    ← ENNReal.ofReal_add
      (mul_nonneg hα₁ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ₁ 1 x))
      (mul_nonneg hα₂ (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ₂ 1 x))]

private lemma multivariateGaussianPDFReal_one_sq_eq {p : ℕ}
    (a b x : EuclideanSpace ℝ (Fin p)) :
    TauCeti.Probability.multivariateGaussianPDFReal a 1 x ^ 2 =
      Real.exp (‖a - b‖ ^ 2) *
        TauCeti.Probability.multivariateGaussianPDFReal b 1 x *
        TauCeti.Probability.multivariateGaussianPDFReal ((2 : ℝ) • a - b) 1 x := by
  have h1 : ∀ y : EuclideanSpace ℝ (Fin p),
      ⟪y, (1 : Matrix (Fin p) (Fin p) ℝ)⁻¹.toEuclideanLin y⟫ = ‖y‖ ^ 2 := fun y ↦ by
    simp [Matrix.toEuclideanLin]
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, Matrix.det_one,
    Real.one_rpow, mul_one, h1]
  set c_p : ℝ := (2 * π) ^ (-(Fintype.card (Fin p) : ℝ) / 2)
  have hexp_eq :
      2 * (-‖x - a‖ ^ 2 / 2) =
        ‖a - b‖ ^ 2 + (-‖x - b‖ ^ 2 / 2) + (-‖x - ((2 : ℝ) • a - b)‖ ^ 2 / 2) := by
    let u := x - a
    let v := a - b
    have hxb : x - b = u + v := by dsimp only [u, v]; abel
    have hx2 : x - ((2 : ℝ) • a - b) = u - v := by
      dsimp only [u, v]; ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real u v, norm_sub_sq_real u v]; ring
    rw [hxb, hx2]
    change 2 * (-‖u‖ ^ 2 / 2) = ‖v‖ ^ 2 + (-‖u + v‖ ^ 2 / 2) + (-‖u - v‖ ^ 2 / 2)
    linarith [hpar]
  calc (c_p * Real.exp (-‖x - a‖ ^ 2 / 2)) ^ 2
      = c_p ^ 2 * Real.exp (2 * (-‖x - a‖ ^ 2 / 2)) := by
          rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    _ = c_p ^ 2 * (Real.exp (‖a - b‖ ^ 2) * Real.exp (-‖x - b‖ ^ 2 / 2) *
          Real.exp (-‖x - ((2 : ℝ) • a - b)‖ ^ 2 / 2)) := by
          rw [hexp_eq, Real.exp_add, Real.exp_add]
    _ = Real.exp (‖a - b‖ ^ 2) * (c_p * Real.exp (-‖x - b‖ ^ 2 / 2)) *
          (c_p * Real.exp (-‖x - ((2 : ℝ) • a - b)‖ ^ 2 / 2)) := by ring

private lemma pi_gaussianLocationMixture_contiguity_bound {p n : ℕ} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    (m m' : EuclideanSpace ℝ (Fin p))
    {E : Set (Fin n → EuclideanSpace ℝ (Fin p))} (hE : MeasurableSet E) :
    let Q₀ := Measure.pi (fun _ : Fin n ↦
      gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1)
    let Q₁ := Measure.pi (fun _ : Fin n ↦
      gaussianLocationMixture α₁ α₂ (-α₂ • m') (α₁ • m') 1)
    2 * Q₀.real E ≤ Real.exp ((n : ℝ) * ‖m - m'‖ ^ 2) * Q₁.real E + 1 := by
  dsimp only
  set a₁ : EuclideanSpace ℝ (Fin p) := -α₂ • m
  set a₂ : EuclideanSpace ℝ (Fin p) := α₁ • m
  set b₁ : EuclideanSpace ℝ (Fin p) := -α₂ • m'
  set b₂ : EuclideanSpace ℝ (Fin p) := α₁ • m'
  set c₁ : EuclideanSpace ℝ (Fin p) := (2 : ℝ) • a₁ - b₁
  set c₂ : EuclideanSpace ℝ (Fin p) := (2 : ℝ) • a₂ - b₂
  set μ₀ := gaussianLocationMixture α₁ α₂ a₁ a₂ 1
  set μ₁ := gaussianLocationMixture α₁ α₂ b₁ b₂ 1
  set μ₂ := gaussianLocationMixture α₁ α₂ c₁ c₂ 1
  have : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum a₁ a₂ 1
  have : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum b₁ b₂ 1
  have : IsProbabilityMeasure μ₂ :=
    isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum c₁ c₂ 1
  set f₀ := stdMixPDFReal α₁ α₂ a₁ a₂
  set f₁ := stdMixPDFReal α₁ α₂ b₁ b₂
  set g := stdMixPDFReal α₁ α₂ c₁ c₂
  have hμ₀_wd : μ₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)) :=
    gaussianLocationMixture_one_eq_withDensity hα₁ hα₂ a₁ a₂
  have hμ₁_wd : μ₁ = volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) :=
    gaussianLocationMixture_one_eq_withDensity hα₁ hα₂ b₁ b₂
  have hμ₂_wd : μ₂ = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) :=
    gaussianLocationMixture_one_eq_withDensity hα₁ hα₂ c₁ c₂
  have : SigmaFinite (volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x))) := by
    rw [← hμ₀_wd]; infer_instance
  have : SigmaFinite (volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x))) := by
    rw [← hμ₁_wd]; infer_instance
  have : SigmaFinite (volume.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
    rw [← hμ₂_wd]; infer_instance
  set Q₀ := Measure.pi (fun _ : Fin n ↦ μ₀)
  set Q₁ := Measure.pi (fun _ : Fin n ↦ μ₁)
  set Q₂ := Measure.pi (fun _ : Fin n ↦ μ₂)
  let volPi : Measure (Fin n → EuclideanSpace ℝ (Fin p)) :=
    Measure.pi fun _ : Fin n ↦ (volume : Measure (EuclideanSpace ℝ (Fin p)))
  have hQ₀_wd : Q₀ = volPi.withDensity (fun y ↦ ENNReal.ofReal (∏ i : Fin n, f₀ (y i))) := by
    dsimp only [Q₀, volPi]
    rw [show (fun _ : Fin n ↦ μ₀) =
        fun _ : Fin n ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)) from
        funext fun _ ↦ hμ₀_wd,
      TauCeti.pi_withDensity _ fun _ ↦ (measurable_stdMixPDFReal α₁ α₂ a₁ a₂).ennreal_ofReal]
    refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ stdMixPDFReal_nonneg hα₁ hα₂ a₁ a₂ (y i)).symm
  have hQ₁_wd : Q₁ = volPi.withDensity (fun y ↦ ENNReal.ofReal (∏ i : Fin n, f₁ (y i))) := by
    dsimp only [Q₁, volPi]
    rw [show (fun _ : Fin n ↦ μ₁) =
        fun _ : Fin n ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) from
        funext fun _ ↦ hμ₁_wd,
      TauCeti.pi_withDensity _ fun _ ↦ (measurable_stdMixPDFReal α₁ α₂ b₁ b₂).ennreal_ofReal]
    refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ stdMixPDFReal_nonneg hα₁ hα₂ b₁ b₂ (y i)).symm
  have hQ₂_wd : Q₂ = volPi.withDensity (fun y ↦ ENNReal.ofReal (∏ i : Fin n, g (y i))) := by
    dsimp only [Q₂, volPi]
    rw [show (fun _ : Fin n ↦ μ₂) =
        fun _ : Fin n ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) from
        funext fun _ ↦ hμ₂_wd,
      TauCeti.pi_withDensity _ fun _ ↦ (measurable_stdMixPDFReal α₁ α₂ c₁ c₂).ennreal_ofReal]
    refine withDensity_congr_ae (.of_forall fun y ↦ ?_)
    exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ stdMixPDFReal_nonneg hα₁ hα₂ c₁ c₂ (y i)).symm
  have hα₁_le : α₁ ≤ 1 := by linarith
  have hα₂_le : α₂ ≤ 1 := by linarith
  have hpt_1 (x : EuclideanSpace ℝ (Fin p)) :
      f₀ x ^ 2 ≤ (Real.exp (‖m - m'‖ ^ 2) * f₁ x) * g x := by
    have hd1 : ‖a₁ - b₁‖ ^ 2 ≤ ‖m - m'‖ ^ 2 := by
      have heq : a₁ - b₁ = (-α₂) • (m - m') := by dsimp only [a₁, b₁]; ext i; simp; ring
      rw [heq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hsq1 : α₂ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖m - m'‖]
    have hd2 : ‖a₂ - b₂‖ ^ 2 ≤ ‖m - m'‖ ^ 2 := by
      have heq : a₂ - b₂ = α₁ • (m - m') := by dsimp only [a₂, b₂]; ext i; simp; ring
      rw [heq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hsq1 : α₁ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖m - m'‖]
    have hq1 : TauCeti.Probability.multivariateGaussianPDFReal a₁ 1 x ^ 2 ≤
        (Real.exp (‖m - m'‖ ^ 2) * TauCeti.Probability.multivariateGaussianPDFReal b₁ 1 x) *
          TauCeti.Probability.multivariateGaussianPDFReal c₁ 1 x := by
      rw [multivariateGaussianPDFReal_one_sq_eq a₁ b₁ x]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd1)
          (TauCeti.Probability.multivariateGaussianPDFReal_nonneg b₁ 1 x))
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg c₁ 1 x)
    have hq2 : TauCeti.Probability.multivariateGaussianPDFReal a₂ 1 x ^ 2 ≤
        (Real.exp (‖m - m'‖ ^ 2) * TauCeti.Probability.multivariateGaussianPDFReal b₂ 1 x) *
          TauCeti.Probability.multivariateGaussianPDFReal c₂ 1 x := by
      rw [multivariateGaussianPDFReal_one_sq_eq a₂ b₂ x]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hd2)
          (TauCeti.Probability.multivariateGaussianPDFReal_nonneg b₂ 1 x))
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg c₂ 1 x)
    have hcs := two_term_sq_le_mul hα₁ hα₂
      (mul_nonneg (Real.exp_nonneg _)
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg b₁ 1 x))
      (mul_nonneg (Real.exp_nonneg _)
        (TauCeti.Probability.multivariateGaussianPDFReal_nonneg b₂ 1 x))
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg c₁ 1 x)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg c₂ 1 x) hq1 hq2
    dsimp only [f₀, f₁, g, stdMixPDFReal]
    linarith
  set M_n : ℝ := Real.exp ((n : ℝ) * ‖m - m'‖ ^ 2)
  have hpt_prod (y : Fin n → EuclideanSpace ℝ (Fin p)) :
      2 * (∏ i : Fin n, f₀ (y i)) ≤ M_n * (∏ i : Fin n, f₁ (y i)) + (∏ i : Fin n, g (y i)) := by
    have hsq_prod : (∏ i : Fin n, f₀ (y i)) ^ 2 ≤
        (M_n * ∏ i : Fin n, f₁ (y i)) * (∏ i : Fin n, g (y i)) := by
      have h1 : (∏ i : Fin n, f₀ (y i)) ^ 2 = ∏ i : Fin n, f₀ (y i) ^ 2 :=
        (Finset.prod_pow _ _ _).symm
      have h2 : ∏ i : Fin n, f₀ (y i) ^ 2 ≤
          ∏ i : Fin n, ((Real.exp (‖m - m'‖ ^ 2) * f₁ (y i)) * g (y i)) := by
        gcongr with i
        exact hpt_1 (y i)
      have h3 : (∏ i : Fin n, ((Real.exp (‖m - m'‖ ^ 2) * f₁ (y i)) * g (y i))) =
          (M_n * ∏ i : Fin n, f₁ (y i)) * (∏ i : Fin n, g (y i)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← Real.exp_nat_mul]
      exact (h1.trans_le h2).trans_eq h3
    exact two_mul_le_add_of_sq_le_mul
      (mul_nonneg (Real.exp_nonneg _)
        (Finset.prod_nonneg fun i _ ↦ stdMixPDFReal_nonneg hα₁ hα₂ b₁ b₂ (y i)))
      (Finset.prod_nonneg fun i _ ↦ stdMixPDFReal_nonneg hα₁ hα₂ c₁ c₂ (y i)) hsq_prod
  have henn : ENNReal.ofReal 2 * Q₀ E ≤ ENNReal.ofReal M_n * Q₁ E + Q₂ E := by
    let ν := volPi.restrict E
    have h0E : Q₀ E = ∫⁻ y, ENNReal.ofReal (∏ i : Fin n, f₀ (y i)) ∂ν := by
      rw [hQ₀_wd, withDensity_apply _ hE]
    have h1E : Q₁ E = ∫⁻ y, ENNReal.ofReal (∏ i : Fin n, f₁ (y i)) ∂ν := by
      rw [hQ₁_wd, withDensity_apply _ hE]
    have h2E : Q₂ E = ∫⁻ y, ENNReal.ofReal (∏ i : Fin n, g (y i)) ∂ν := by
      rw [hQ₂_wd, withDensity_apply _ hE]
    have hm1 : Measurable (fun y : Fin n → EuclideanSpace ℝ (Fin p) ↦
        ENNReal.ofReal (∏ i : Fin n, f₁ (y i))) :=
      (Finset.measurable_prod _ fun i _ ↦
        (measurable_stdMixPDFReal α₁ α₂ b₁ b₂).comp (measurable_pi_apply i)).ennreal_ofReal
    rw [h0E, h1E, h2E, ← lintegral_const_mul _ (by
        exact (Finset.measurable_prod _ fun i _ ↦
          (measurable_stdMixPDFReal α₁ α₂ a₁ a₂).comp (measurable_pi_apply i)).ennreal_ofReal),
      ← lintegral_const_mul _ hm1, ← lintegral_add_left (hm1.const_mul _)]
    refine lintegral_mono fun y ↦ ?_
    have hf₀_nn : 0 ≤ ∏ i : Fin n, f₀ (y i) :=
      Finset.prod_nonneg fun i _ ↦ stdMixPDFReal_nonneg hα₁ hα₂ a₁ a₂ (y i)
    have hf₁_nn : 0 ≤ ∏ i : Fin n, f₁ (y i) :=
      Finset.prod_nonneg fun i _ ↦ stdMixPDFReal_nonneg hα₁ hα₂ b₁ b₂ (y i)
    have hg_nn : 0 ≤ ∏ i : Fin n, g (y i) :=
      Finset.prod_nonneg fun i _ ↦ stdMixPDFReal_nonneg hα₁ hα₂ c₁ c₂ (y i)
    rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Real.exp_nonneg _) hf₁_nn) hg_nn]
    exact ENNReal.ofReal_le_ofReal (hpt_prod y)
  have hQ₂_le : Q₂ E ≤ 1 := (measure_mono (Set.subset_univ E)).trans_eq measure_univ
  have henn' : ENNReal.ofReal 2 * Q₀ E ≤ ENNReal.ofReal M_n * Q₁ E + 1 :=
    henn.trans (add_le_add le_rfl hQ₂_le)
  have hfin_rhs : ENNReal.ofReal M_n * Q₁ E + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q₁ E), ENNReal.one_ne_top⟩
  have htoReal := (ENNReal.toReal_le_toReal
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q₀ E)) hfin_rhs).mpr henn'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal zero_le_two,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q₁ E))
      ENNReal.one_ne_top,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _), ENNReal.toReal_one] at htoReal
  exact htoReal

/-- **Orthogonal-contiguity $\sqrt{n}$-lower bound**: when $p \ge 2$, no measurable sample affine
equivariant estimator can satisfy
$\sqrt{n}(\|\hat{\boldsymbol{\theta}}(\mathbf{z}_i)\|^{-1}
\hat{\boldsymbol{\theta}}(\mathbf{z}_i) - \|\mathbf{m}\|^{-1}\mathbf{m}) = o_P(1)$
under the i.i.d. standardized Gaussian location mixture (`m ≠ 0`). -/
theorem not_isLittleOInProb_sqrt_norm_inv_smul_of_sampleAffineEquivariant
    {p : ℕ} (hp : 2 ≤ p) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0)
    {θhat : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)}
    (hθhat_meas : ∀ n, Measurable (θhat n))
    (hae : ∀ n, IsSampleAffineEquivariant (θhat n))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z) :
    ¬ IsLittleOInProb (fun _ : ℕ ↦ P)
      (fun (n : ℕ) ω ↦ Real.sqrt n •
        (‖θhat n (fun i : Fin n ↦ z i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z i.1 ω) -
          ‖m‖⁻¹ • m)) := by
  intro ho
  obtain ⟨hz_indep, hz_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hz
  have hm_norm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  let w : EuclideanSpace ℝ (Fin p) := ‖m‖⁻¹ • m
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg m)), inv_mul_cancel₀ hm_norm]
  obtain ⟨t, ht, hmt⟩ := exists_unit_orth_gc hp hm
  have hwt : ⟪w, t⟫ = 0 := by
    dsimp only [w]; rw [inner_smul_left, RCLike.conj_to_real, hmt, mul_zero]
  set M : ℝ := Real.exp (4 * ‖m‖ ^ 2)
  have hM_pos : 0 < M := Real.exp_pos _
  let η : ℝ := 1 / (4 * (M + 1))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have htend := (isLittleOInProb_def _ _).mp ho (1 / 2) (by positivity)
  obtain ⟨n, hn1, hn_small⟩ :=
    ((eventually_ge_atTop 1).and (htend.eventually (gt_mem_nhds hη_pos))).exists
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  set u_n : ℝ := (Real.sqrt n)⁻¹
  obtain ⟨hO_orth, hOw_sq⟩ := rationalPlanarRot_props hw ht hwt u_n
  set O_n : Matrix (Fin p) (Fin p) ℝ := rationalPlanarRot w t u_n
  set m' : EuclideanSpace ℝ (Fin p) := O_n.toEuclideanLin m
  have hm_eq : m = ‖m‖ • w := by dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hm_norm, one_smul]
  have hm_diff_sq : (n : ℝ) * ‖m - m'‖ ^ 2 ≤ 4 * ‖m‖ ^ 2 := by
    have hdiff : m - m' = -(‖m‖ • (O_n.toEuclideanLin w - w)) := by
      have hOm : m' = ‖m‖ • O_n.toEuclideanLin w := by
        dsimp only [m']; conv_lhs => rw [hm_eq, map_smul]
      rw [hOm]
      nth_rw 1 [hm_eq]
      rw [← smul_sub, ← neg_sub (O_n.toEuclideanLin w) w, smul_neg]
    rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (norm_nonneg m), mul_pow, hOw_sq]
    have hu_sq : u_n ^ 2 = (n : ℝ)⁻¹ := by
      dsimp only [u_n]; rw [inv_pow, Real.sq_sqrt hn_pos.le]
    rw [hu_sq]
    have h1u : 1 ≤ 1 + (n : ℝ)⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr hn_pos.le)
    have hdiv : 4 * (n : ℝ)⁻¹ / (1 + (n : ℝ)⁻¹) ≤ 4 * (n : ℝ)⁻¹ :=
      div_le_self (by positivity) h1u
    calc (n : ℝ) * (‖m‖ ^ 2 * (4 * (n : ℝ)⁻¹ / (1 + (n : ℝ)⁻¹)))
        ≤ (n : ℝ) * (‖m‖ ^ 2 * (4 * (n : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdiv (sq_nonneg ‖m‖)) hn_pos.le
      _ = 4 * ‖m‖ ^ 2 := by field_simp [hn_pos.ne']
  set δ_n : ℝ := ‖O_n.toEuclideanLin w - w‖
  have hδ_ge : (Real.sqrt n)⁻¹ ≤ δ_n := by
    have hu_sq : u_n ^ 2 = (n : ℝ)⁻¹ := by
      dsimp only [u_n]; rw [inv_pow, Real.sq_sqrt hn_pos.le]
    have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    have hu_le1 : u_n ^ 2 ≤ 1 := by rw [hu_sq]; exact inv_le_one_of_one_le₀ hn_ge1
    have hsq_ge : u_n ^ 2 ≤ δ_n ^ 2 := by
      dsimp only [δ_n]
      rw [hOw_sq, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg u_n]
    exact (abs_le_of_sq_le_sq' hsq_ge (norm_nonneg _)).2
  let normEst : (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p) :=
    fun y ↦ ‖θhat n y‖⁻¹ • θhat n y
  have hnormEst_meas : Measurable normEst :=
    ((continuous_norm.measurable.comp (hθhat_meas n)).inv).smul (hθhat_meas n)
  let E_n : Set (Fin n → EuclideanSpace ℝ (Fin p)) := {y | ‖normEst y - w‖ < δ_n / 2}
  have hE_meas : MeasurableSet E_n :=
    (isOpen_lt ((continuous_id.sub continuous_const).norm) continuous_const).measurableSet.preimage
      hnormEst_meas
  let μ₀ := gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m) 1
  let μ₁ := gaussianLocationMixture α₁ α₂ (-α₂ • m') (α₁ • m') 1
  have : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • m) (α₁ • m) 1
  have : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • m') (α₁ • m') 1
  let Q₀ := Measure.pi (fun _ : Fin n ↦ μ₀)
  let Q₁ := Measure.pi (fun _ : Fin n ↦ μ₁)
  have hsample_meas : AEMeasurable (fun ω (i : Fin n) ↦ z i.1 ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hz_law i.1).aemeasurable
  have hmap_Q₀ : P.map (fun ω (i : Fin n) ↦ z i.1 ω) = Q₀ := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply_of_aemeasurable hsample_meas (MeasurableSet.univ_pi hs)]
    have hpre : (fun ω (i : Fin n) ↦ z i.1 ω) ⁻¹' Set.univ.pi s =
        ⋂ i ∈ (Finset.univ : Finset (Fin n)), (z i.1) ⁻¹' s i := by ext ω; simp
    rw [hpre]
    have hind : iIndepFun (fun i : Fin n ↦ z i.1) P := hz_indep.precomp Fin.val_injective
    rw [hind.measure_inter_preimage_eq_mul Finset.univ fun i _ ↦ hs i]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.map_apply_of_aemeasurable (hz_law i.1).aemeasurable (hs i), (hz_law i.1).map_eq]
  let rotSample : (Fin n → EuclideanSpace ℝ (Fin p)) → (Fin n → EuclideanSpace ℝ (Fin p)) :=
    fun y i ↦ O_n.toEuclideanLin (y i)
  have hrot_meas : Measurable rotSample :=
    Measurable.of_eval fun i ↦
      O_n.toEuclideanLin.toContinuousLinearMap.measurable.comp (measurable_pi_apply i)
  have hmap_Q₁ : Q₀.map rotSample = Q₁ := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hrot_meas (MeasurableSet.univ_pi hs)]
    have hpre : rotSample ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i : Fin n ↦ O_n.toEuclideanLin ⁻¹' s i := by ext y; simp [rotSample]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hOOt : O_n * 1 * O_nᵀ = 1 := by
      rw [Matrix.mul_one]; exact (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hO_orth
    have hμ_map : μ₀.map O_n.toEuclideanLin = μ₁ := by
      have h0 := map_affine_gaussianLocationMixture α₁ α₂ (-α₂ • m) (α₁ • m)
        Matrix.PosSemidef.one O_n 0
      simpa only [μ₀, μ₁, m', add_zero, map_smul, hOOt] using h0
    have hOn_meas : Measurable
        (O_n.toEuclideanLin : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :=
      O_n.toEuclideanLin.toContinuousLinearMap.measurable
    rw [← hμ_map, Measure.map_apply hOn_meas (hs i)]
  have hO_unit : IsUnit O_n := (Matrix.isUnit_iff_isUnit_det O_n).mpr
    (IsUnit.of_mul_eq_one (O_nᵀ.det) (by
      rw [← Matrix.det_mul, (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hO_orth,
        Matrix.det_one]))
  have hOt_unit : IsUnit O_nᵀ := (Matrix.isUnit_iff_isUnit_det O_nᵀ).mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det O_n).mp hO_unit)
  have hOt_inv : (O_nᵀ)⁻¹ = O_n :=
    inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hO_orth)
  have hnormEst_orth (y : Fin n → EuclideanSpace ℝ (Fin p)) :
      normEst (rotSample y) = O_n.toEuclideanLin (normEst y) := by
    have hae_O : θhat n (rotSample y) = O_n.toEuclideanLin (θhat n y) := by
      have h0 := hae n y O_nᵀ hOt_unit 0
      simpa only [rotSample, transpose_transpose, add_zero, hOt_inv] using h0
    dsimp only [normEst]
    rw [hae_O, norm_orthogonal_toEuclideanLin_gc hO_orth, map_smul]
  have hdisj : rotSample ⁻¹' E_n ⊆ E_nᶜ := by
    intro y hy_rot hy
    simp only [E_n, Set.mem_preimage, Set.mem_ofPred_eq, hnormEst_orth] at hy_rot hy
    have h1 : ‖O_n.toEuclideanLin (normEst y) - O_n.toEuclideanLin w‖ < δ_n / 2 := by
      rw [← map_sub, norm_orthogonal_toEuclideanLin_gc hO_orth]
      exact hy
    have htri : δ_n ≤ ‖O_n.toEuclideanLin (normEst y) - O_n.toEuclideanLin w‖ +
        ‖O_n.toEuclideanLin (normEst y) - w‖ := by
      calc δ_n = ‖(O_n.toEuclideanLin w - O_n.toEuclideanLin (normEst y)) +
            (O_n.toEuclideanLin (normEst y) - w)‖ := by rw [sub_add_sub_cancel]
        _ ≤ ‖O_n.toEuclideanLin w - O_n.toEuclideanLin (normEst y)‖ +
            ‖O_n.toEuclideanLin (normEst y) - w‖ := norm_add_le _ _
        _ = ‖O_n.toEuclideanLin (normEst y) - O_n.toEuclideanLin w‖ +
            ‖O_n.toEuclideanLin (normEst y) - w‖ := by rw [norm_sub_rev]
    linarith
  have hQ₀_compl_lt : Q₀.real E_nᶜ < η := by
    have hmap_c : Q₀ E_nᶜ = P {ω | (fun i : Fin n ↦ z i.1 ω) ∈ E_nᶜ} := by
      rw [← hmap_Q₀]
      exact Measure.map_apply_of_aemeasurable hsample_meas hE_meas.compl
    have hsub_ω : {ω | (fun i : Fin n ↦ z i.1 ω) ∈ E_nᶜ} ⊆
        {ω | (1 / 2 : ℝ) ≤ ‖Real.sqrt n • (normEst (fun i : Fin n ↦ z i.1 ω) - w)‖} := by
      intro ω hω
      simp only [E_n, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω ⊢
      rw [norm_smul, Real.norm_of_nonneg hsqrt_pos.le]
      have h1 : (1 / 2 : ℝ) = Real.sqrt n * ((Real.sqrt n)⁻¹ / 2) := by
        field_simp [hsqrt_pos.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_left ((div_le_div_iff_of_pos_right two_pos).mpr hδ_ge |>.trans hω)
        hsqrt_pos.le
    have hle_real : Q₀.real E_nᶜ ≤
        P.real {ω | (1 / 2 : ℝ) ≤ ‖Real.sqrt n • (normEst (fun i : Fin n ↦ z i.1 ω) - w)‖} := by
      rw [Measure.real, hmap_c]
      exact measureReal_mono hsub_ω (measure_ne_top P _)
    exact hle_real.trans_lt hn_small
  have hQ₁_le : Q₁.real E_n ≤ Q₀.real E_nᶜ := by
    have henn_le : Q₁ E_n ≤ Q₀ E_nᶜ := by
      rw [← hmap_Q₁, Measure.map_apply hrot_meas hE_meas]
      exact measure_mono hdisj
    exact (ENNReal.toReal_le_toReal (measure_ne_top Q₁ E_n) (measure_ne_top Q₀ E_nᶜ)).mpr henn_le
  have hQ₀_sum : Q₀.real E_n + Q₀.real E_nᶜ = 1 := by
    have hd : Disjoint E_n E_nᶜ := Set.disjoint_left.mpr fun _ hx hxc ↦ hxc hx
    rw [← measureReal_union hd hE_meas.compl, Set.union_compl_self, probReal_univ]
  have hcont := pi_gaussianLocationMixture_contiguity_bound hα₁ hα₂ hsum m m' hE_meas
  have hexp_le : Real.exp ((n : ℝ) * ‖m - m'‖ ^ 2) ≤ M := Real.exp_le_exp.mpr hm_diff_sq
  have hcont' : 2 * Q₀.real E_n ≤ Real.exp ((n : ℝ) * ‖m - m'‖ ^ 2) * Q₁.real E_n + 1 := hcont
  have hexp_q1 : Real.exp ((n : ℝ) * ‖m - m'‖ ^ 2) * Q₁.real E_n ≤ M * Q₁.real E_n :=
    mul_le_mul_of_nonneg_right hexp_le measureReal_nonneg
  have hbound : 2 * Q₀.real E_n ≤ M * Q₁.real E_n + 1 := by linarith
  have hM_eta : M * Q₁.real E_n < 1 / 4 := by
    calc M * Q₁.real E_n ≤ M * Q₀.real E_nᶜ := mul_le_mul_of_nonneg_left hQ₁_le hM_pos.le
      _ < M * η := mul_lt_mul_of_pos_left hQ₀_compl_lt hM_pos
      _ = M / (4 * (M + 1)) := by dsimp only [η]; ring
      _ < 1 / 4 := by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  have hη_lt : η < 1 / 4 := by
    dsimp only [η]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

/-- **Parameter invariance of $C$ (`\label{theo:form_of_the_limiting_cov}`, `main.tex` line 161)**:
when $p \ge 2$, the limiting covariance constant $C$ of a measurable sample affine equivariant
estimator depends on $(\boldsymbol{\mu}_1, \boldsymbol{\mu}_2, \boldsymbol{\Sigma})$ solely through
the squared Mahalanobis distance
$\tau = (\boldsymbol{\mu}_2 - \boldsymbol{\mu}_1)^\top \boldsymbol{\Sigma}^{-1}
(\boldsymbol{\mu}_2 - \boldsymbol{\mu}_1)$. -/
theorem limiting_cov_const_invariant_of_same_tau {p : ℕ} (hp : 2 ≤ p)
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    {θhat : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)}
    (hθhat_meas : ∀ n, Measurable (θhat n))
    (hae : ∀ n, IsSampleAffineEquivariant (θhat n))
    {μ₁ μ₂ μ₁' μ₂' : EuclideanSpace ℝ (Fin p)} (hμ : μ₁ ≠ μ₂)
    {S S' : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hS' : S'.PosDef)
    (hτ : mahalanobisTau (μ₂ - μ₁) S = mahalanobisTau (μ₂' - μ₁') S')
    {z₁ : ℕ → Ω₁ → EuclideanSpace ℝ (Fin p)}
    (hz₁ : IsIIDGaussianLocationMixture P₁ α₁ α₂
      (-α₂ • ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)))
      (α₁ • ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁))) 1 z₁)
    {z₂ : ℕ → Ω₂ → EuclideanSpace ℝ (Fin p)}
    (hz₂ : IsIIDGaussianLocationMixture P₂ α₁ α₂
      (-α₂ • ((posDefInvSqrt S').toEuclideanLin (μ₂' - μ₁')))
      (α₁ • ((posDefInvSqrt S').toEuclideanLin (μ₂' - μ₁'))) 1 z₂)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hlim₁ : ∀ t : EuclideanSpace ℝ (Fin p),
      ‖t‖ = 1 → ⟪(posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁), t⟫ = 0 →
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ ⟪t, Real.sqrt n •
          (‖θhat n (fun i : Fin n ↦ z₁ i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z₁ i.1 ω) -
            ‖(posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)‖⁻¹ •
              ((posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)))⟫)
        atTop id (fun _ : ℕ ↦ P₁) (gaussianReal 0 (Real.toNNReal C₁)))
    (hlim₂ : ∀ t : EuclideanSpace ℝ (Fin p),
      ‖t‖ = 1 → ⟪(posDefInvSqrt S').toEuclideanLin (μ₂' - μ₁'), t⟫ = 0 →
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ ⟪t, Real.sqrt n •
          (‖θhat n (fun i : Fin n ↦ z₂ i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z₂ i.1 ω) -
            ‖(posDefInvSqrt S').toEuclideanLin (μ₂' - μ₁')‖⁻¹ •
              ((posDefInvSqrt S').toEuclideanLin (μ₂' - μ₁')))⟫)
        atTop id (fun _ : ℕ ↦ P₂) (gaussianReal 0 (Real.toNNReal C₂))) :
    C₁ = C₂ := by
  set m₁ : EuclideanSpace ℝ (Fin p) := (posDefInvSqrt S).toEuclideanLin (μ₂ - μ₁)
  set m₂ : EuclideanSpace ℝ (Fin p) := (posDefInvSqrt S').toEuclideanLin (μ₂' - μ₁')
  have hm₁ : m₁ ≠ 0 := by
    intro h0
    have hmul : posDefInvSqrt S *ᵥ (μ₂ - μ₁).ofLp = 0 := congrArg WithLp.ofLp h0
    have hcov : (μ₂ - μ₁).ofLp = 0 := by
      calc (μ₂ - μ₁).ofLp = (covSqrt S * posDefInvSqrt S) *ᵥ (μ₂ - μ₁).ofLp := by
            rw [hS.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]
        _ = covSqrt S *ᵥ (posDefInvSqrt S *ᵥ (μ₂ - μ₁).ofLp) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    exact sub_ne_zero.mpr hμ.symm (WithLp.ofLp_injective 2 hcov)
  have hm_tau {S₀ : Matrix (Fin p) (Fin p) ℝ} (hS₀ : S₀.PosDef) (v : EuclideanSpace ℝ (Fin p)) :
      ‖(posDefInvSqrt S₀).toEuclideanLin v‖ ^ 2 = mahalanobisTau v S₀ := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_dotProduct_gc, toEuclideanLin_ofLp_gc,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS₀.isSymm_posDefInvSqrt.eq,
      Matrix.mulVec_mulVec, hS₀.posDefInvSqrt_mul_self, mahalanobisTau_eq_inner_discriminantDir,
      discriminantDir_def, inner_eq_dotProduct_gc, toEuclideanLin_ofLp_gc, dotProduct_comm]
  have hm₁_sq : ‖m₁‖ ^ 2 = mahalanobisTau (μ₂ - μ₁) S := hm_tau hS (μ₂ - μ₁)
  have hm₂_sq : ‖m₂‖ ^ 2 = mahalanobisTau (μ₂' - μ₁') S' := hm_tau hS' (μ₂' - μ₁')
  have hnorm : ‖m₁‖ = ‖m₂‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hm₁_sq, hm₂_sq, hτ])
  obtain ⟨O, hO, hOm⟩ := exists_orthogonal_toEuclideanLin_eq_of_norm_eq hnorm
  obtain ⟨t₁, ht₁, hmt₁⟩ := exists_unit_orth_gc hp hm₁
  set t₂ : EuclideanSpace ℝ (Fin p) := O.toEuclideanLin t₁
  have ht₂ : ‖t₂‖ = 1 := by dsimp only [t₂]; rw [norm_orthogonal_toEuclideanLin_gc hO, ht₁]
  have hinner_O (u v : EuclideanSpace ℝ (Fin p)) :
      ⟪O.toEuclideanLin u, O.toEuclideanLin v⟫ = ⟪u, v⟫ := by
    rw [inner_eq_dotProduct_gc, inner_eq_dotProduct_gc, toEuclideanLin_ofLp_gc,
      toEuclideanLin_ofLp_gc, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hO, Matrix.one_mulVec]
  have hmt₂ : ⟪m₂, t₂⟫ = 0 := by rw [← hOm]; dsimp only [t₂]; rw [hinner_O, hmt₁]
  have hO_unit : IsUnit O := (Matrix.isUnit_iff_isUnit_det O).mpr
    (IsUnit.of_mul_eq_one (Oᵀ.det) (by
      rw [← Matrix.det_mul, (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hO, Matrix.det_one]))
  have hOt_unit : IsUnit Oᵀ := (Matrix.isUnit_iff_isUnit_det Oᵀ).mpr
    (by rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det O).mp hO_unit)
  have hOt_inv : (Oᵀ)⁻¹ = O :=
    inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hO)
  obtain ⟨hz₁_indep, hz₁_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hz₁
  obtain ⟨hz₂_indep, hz₂_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hz₂
  have heq_pm (n : ℕ) :
      (⟨Measure.map (fun ω ↦ ⟪t₁, Real.sqrt n •
          (‖θhat n (fun i : Fin n ↦ z₁ i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z₁ i.1 ω) -
            ‖m₁‖⁻¹ • m₁)⟫) P₁, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨Measure.map (fun ω ↦ ⟪t₂, Real.sqrt n •
          (‖θhat n (fun i : Fin n ↦ z₂ i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z₂ i.1 ω) -
            ‖m₂‖⁻¹ • m₂)⟫) P₂, inferInstance⟩ := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.coe_mk]
    let ν₁ := gaussianLocationMixture α₁ α₂ (-α₂ • m₁) (α₁ • m₁) 1
    let ν₂ := gaussianLocationMixture α₁ α₂ (-α₂ • m₂) (α₁ • m₂) 1
    have : IsProbabilityMeasure ν₁ :=
      isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • m₁) (α₁ • m₁) 1
    have : IsProbabilityMeasure ν₂ :=
      isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum (-α₂ • m₂) (α₁ • m₂) 1
    let Q₁ := Measure.pi (fun _ : Fin n ↦ ν₁)
    let Q₂ := Measure.pi (fun _ : Fin n ↦ ν₂)
    have hs₁ : AEMeasurable (fun ω (i : Fin n) ↦ z₁ i.1 ω) P₁ :=
      aemeasurable_pi_iff.mpr fun i ↦ (hz₁_law i.1).aemeasurable
    have hs₂ : AEMeasurable (fun ω (i : Fin n) ↦ z₂ i.1 ω) P₂ :=
      aemeasurable_pi_iff.mpr fun i ↦ (hz₂_law i.1).aemeasurable
    have hmap₁ : P₁.map (fun ω (i : Fin n) ↦ z₁ i.1 ω) = Q₁ := by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply_of_aemeasurable hs₁ (MeasurableSet.univ_pi hs)]
      have hpre : (fun ω (i : Fin n) ↦ z₁ i.1 ω) ⁻¹' Set.univ.pi s =
          ⋂ i ∈ (Finset.univ : Finset (Fin n)), (z₁ i.1) ⁻¹' s i := by ext ω; simp
      rw [hpre, (hz₁_indep.precomp Fin.val_injective).measure_inter_preimage_eq_mul Finset.univ
        fun i _ ↦ hs i]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Measure.map_apply_of_aemeasurable (hz₁_law i.1).aemeasurable (hs i),
        (hz₁_law i.1).map_eq]
    have hmap₂ : P₂.map (fun ω (i : Fin n) ↦ z₂ i.1 ω) = Q₂ := by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply_of_aemeasurable hs₂ (MeasurableSet.univ_pi hs)]
      have hpre : (fun ω (i : Fin n) ↦ z₂ i.1 ω) ⁻¹' Set.univ.pi s =
          ⋂ i ∈ (Finset.univ : Finset (Fin n)), (z₂ i.1) ⁻¹' s i := by ext ω; simp
      rw [hpre, (hz₂_indep.precomp Fin.val_injective).measure_inter_preimage_eq_mul Finset.univ
        fun i _ ↦ hs i]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Measure.map_apply_of_aemeasurable (hz₂_law i.1).aemeasurable (hs i),
        (hz₂_law i.1).map_eq]
    let rotSample : (Fin n → EuclideanSpace ℝ (Fin p)) → (Fin n → EuclideanSpace ℝ (Fin p)) :=
      fun y i ↦ O.toEuclideanLin (y i)
    have hrot_m : Measurable rotSample :=
      Measurable.of_eval fun i ↦
        O.toEuclideanLin.toContinuousLinearMap.measurable.comp (measurable_pi_apply i)
    have hQ_rot : Q₁.map rotSample = Q₂ := by
      refine (Measure.pi_eq fun s hs ↦ ?_).symm
      rw [Measure.map_apply hrot_m (MeasurableSet.univ_pi hs)]
      have hpre : rotSample ⁻¹' Set.univ.pi s =
          Set.univ.pi fun i : Fin n ↦ O.toEuclideanLin ⁻¹' s i := by ext y; simp [rotSample]
      rw [hpre, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hOOt : O * 1 * Oᵀ = 1 := by
        rw [Matrix.mul_one]; exact (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hO
      have hν_map : ν₁.map O.toEuclideanLin = ν₂ := by
        have h0 := map_affine_gaussianLocationMixture α₁ α₂ (-α₂ • m₁) (α₁ • m₁)
          Matrix.PosSemidef.one O 0
        simpa only [ν₁, ν₂, add_zero, map_smul, hOm, hOOt] using h0
      have hOm_m : Measurable
          (O.toEuclideanLin : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) :=
        O.toEuclideanLin.toContinuousLinearMap.measurable
      rw [← hν_map, Measure.map_apply hOm_m (hs i)]
    let f₁ : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ := fun y ↦
      ⟪t₁, Real.sqrt n • (‖θhat n y‖⁻¹ • θhat n y - ‖m₁‖⁻¹ • m₁)⟫
    let f₂ : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ := fun y ↦
      ⟪t₂, Real.sqrt n • (‖θhat n y‖⁻¹ • θhat n y - ‖m₂‖⁻¹ • m₂)⟫
    have hn_m : Measurable (fun y : Fin n → EuclideanSpace ℝ (Fin p) ↦ ‖θhat n y‖⁻¹ • θhat n y) :=
      ((continuous_norm.measurable.comp (hθhat_meas n)).inv).smul (hθhat_meas n)
    have hf₁_m : Measurable f₁ :=
      (continuous_const.inner continuous_id).measurable.comp
        ((hn_m.sub measurable_const).const_smul (Real.sqrt n))
    have hf₂_m : Measurable f₂ :=
      (continuous_const.inner continuous_id).measurable.comp
        ((hn_m.sub measurable_const).const_smul (Real.sqrt n))
    have hf_comp : f₂ ∘ rotSample = f₁ := by
      ext y
      have hae_O : θhat n (rotSample y) = O.toEuclideanLin (θhat n y) := by
        have h0 := hae n y Oᵀ hOt_unit 0
        simpa only [rotSample, transpose_transpose, add_zero, hOt_inv] using h0
      dsimp only [Function.comp_def, f₁, f₂, t₂]
      rw [hae_O, norm_orthogonal_toEuclideanLin_gc hO, ← hnorm, ← hOm,
        ← map_smul, ← map_smul, ← map_sub, ← map_smul, hinner_O]
    change P₁.map (f₁ ∘ fun ω (i : Fin n) ↦ z₁ i.1 ω) =
      P₂.map (f₂ ∘ fun ω (i : Fin n) ↦ z₂ i.1 ω)
    rw [← AEMeasurable.map_map_of_aemeasurable hf₁_m.aemeasurable hs₁,
      ← AEMeasurable.map_map_of_aemeasurable hf₂_m.aemeasurable hs₂, hmap₁, hmap₂,
      ← hQ_rot, Measure.map_map hf₂_m hrot_m, hf_comp]
  have ht₁_lim := (hlim₁ t₁ ht₁ hmt₁).tendsto
  have ht₂_lim := (hlim₂ t₂ ht₂ hmt₂).tendsto
  have hcongr : (fun n : ℕ ↦ (⟨Measure.map (fun ω ↦ ⟪t₁, Real.sqrt n •
      (‖θhat n (fun i : Fin n ↦ z₁ i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z₁ i.1 ω) -
        ‖m₁‖⁻¹ • m₁)⟫) P₁, inferInstance⟩ : ProbabilityMeasure ℝ)) =
      fun n ↦ ⟨Measure.map (fun ω ↦ ⟪t₂, Real.sqrt n •
      (‖θhat n (fun i : Fin n ↦ z₂ i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z₂ i.1 ω) -
        ‖m₂‖⁻¹ • m₂)⟫) P₂, inferInstance⟩ := funext heq_pm
  rw [hcongr] at ht₁_lim
  have hpm := tendsto_nhds_unique ht₁_lim ht₂_lim
  have hvar := congrArg (fun ν : ProbabilityMeasure ℝ ↦ Var[id; (ν : Measure ℝ)]) hpm
  simpa only [ProbabilityMeasure.coe_mk, Measure.map_id, variance_id_gaussianReal,
    Real.coe_toNNReal C₁ hC₁, Real.coe_toNNReal C₂ hC₂] using hvar

end ContiguityLowerBound

end Papers.arxiv_2508_02412
