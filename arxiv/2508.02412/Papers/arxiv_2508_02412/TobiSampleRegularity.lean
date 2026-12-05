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

public import Papers.arxiv_2508_02412.TobiCore
public import Papers.arxiv_2508_02412.MethodOfMomentsJointLimit

import PaperLib.Geometry.RealAlgebraic.LebesgueZero
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Sample Regularity and Minimal Sample-Size Boundary for TOBI

This module establishes the finite-sample measure-theoretic regularity of
$\hat{\mathbf{C}}_2(\mathbf{x})$ and the sharp $n = p + 1$ ($p \ge 2$) regular-simplex degeneracy
of the sample TOBI matrix $\hat{\mathbf{T}}(\hat{\mathbf{x}}_w)$ under i.i.d. two-component
Gaussian location mixtures:

1. `sampleCovMatrix_posDef_ae`: $\hat{\mathbf{C}}_2(\mathbf{X})$ is almost surely positive
   definite whenever $p = 0$ or $n \ge p + 1$.
2. `sampleTobiMatrix_whitenSample_eq_of_succ`, `not_separable_charpoly_sampleTobiMatrix_of_succ`,
   `tobiSampleEstimator_not_ae_affineEquivariant_of_succ`: sharp $n = p + 1$ ($p \ge 2$) regular-
   simplex degeneracy proving that $\hat{\mathbf{T}}(\hat{\mathbf{x}}_w) = (p - 1)\mathbf{I}_p$
   identically whenever $\hat{\mathbf{C}}_2(\mathbf{x}) > \mathbf{0}$, so `lem:tobi_ae` fails for
   an invertible orthogonal rotation at $n = p + 1$ (Erratum #2).

Almost-sure simple spectrum for $n \ge p + 2$ ($p \ge 2$) and the resulting almost-sure simple
leading eigenvector theorem are proved in `TobiGenericSimplicity`.

## Source correspondence

Formalizes the finite-sample covariance regularity and $n = p + 1$ counterexample to
`\label{lem:tobi_ae}` (Section 5 and Appendix A, `main.tex` lines 356–363 and 1530–1534 of
`arXiv:2508.02412v1`).

## Formalization Notes

In `main.tex` (`arXiv:2508.02412v1`), `\label{lem:tobi_ae}` asserts
almost-sure affine equivariance for general $p$ and $n$ without assuming $n \ge p + 2$. When
$p \ge 2$ and $n = p + 1$, the whitened sample forms a centered regular $p$-simplex in
$\mathbb{R}^p$ whose empirical TOBI matrix identically equals $(p - 1)\mathbf{I}_p$ whenever
$\hat{\mathbf{C}}_2 > \mathbf{0}$, causing almost-sure affine equivariance to fail on a
positive-probability neighborhood of whitened samples
(`tobiSampleEstimator_not_ae_affineEquivariant_of_succ`).
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal Matrix.Norms.Frobenius MatrixOrder NNReal Polynomial
  RealInnerProductSpace

/-! ### 1. Gaussian Mixture Absolute Continuity and Open-Set Positivity -/

section MeasureInfrastructure

private lemma map_iidGaussianLocationMixture_absolutelyContinuous {p n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ}
    {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X) :
    P.map (fun ω (i : Fin n) (r : Fin p) ↦ (X i.1 ω).ofLp r) ≪ volume := by
  obtain ⟨hX_indep, hX_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hX
  let Y : Fin n → Ω → (Fin p → ℝ) := fun i ω ↦ (X i.1 ω).ofLp
  have hofLp_meas : Measurable (@WithLp.ofLp 2 (Fin p → ℝ)) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)).measurable
  have hY_indep : iIndepFun Y P :=
    (hX_indep.precomp Fin.val_injective).comp (fun _ ↦ @WithLp.ofLp 2 (Fin p → ℝ))
      (fun _ ↦ hofLp_meas)
  have hY_meas (i : Fin n) : AEMeasurable (Y i) P :=
    hofLp_meas.comp_aemeasurable (hX_law i.1).aemeasurable
  have hmap : P.map (fun ω i ↦ Y i ω) = Measure.pi (fun i ↦ P.map (Y i)) :=
    hY_indep.map_fun_eq_pi_map hY_meas
  have hmarg (i : Fin n) : P.map (Y i) ≪ volume := by
    have h1 : P.map (Y i) =
        ((gaussianLocationMixture α₁ α₂ μ₁ μ₂ S).map (@WithLp.ofLp 2 (Fin p → ℝ))) := by
      rw [show Y i = (@WithLp.ofLp 2 (Fin p → ℝ)) ∘ (X i.1) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hofLp_meas.aemeasurable
          (hX_law i.1).aemeasurable, (hX_law i.1).map_eq]
    rw [h1, ← (PiLp.volume_preserving_ofLp (Fin p)).map_eq]
    exact (gaussianLocationMixture_absolutelyContinuous_volume α₁ α₂ μ₁ μ₂ hS).map hofLp_meas
  rw [show (fun ω (i : Fin n) (r : Fin p) ↦ (X i.1 ω).ofLp r) = fun ω i ↦ Y i ω from rfl,
    hmap, MeasureTheory.volume_pi]
  exact Measure.AbsolutelyContinuous.pi hmarg

/-- Almost-sure nonvanishing of any nonzero polynomial in i.i.d. Gaussian-mixture coordinates. -/
theorem ae_eval_ne_zero_iid {p n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α₁ α₂ : ℝ} {μ₁ μ₂ : EuclideanSpace ℝ (Fin p)}
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X)
    {Q : MvPolynomial (Fin n × Fin p) ℝ} (hQ : Q ≠ 0) :
    ∀ᵐ ω ∂P, MvPolynomial.eval (Function.uncurry fun (i : Fin n) (r : Fin p) ↦
      (X i.1 ω).ofLp r) Q ≠ 0 := by
  have hAC := map_iidGaussianLocationMixture_absolutelyContinuous (n := n) hS hX
  have hvol :
      volume {A : Fin n → Fin p → ℝ | MvPolynomial.eval (Function.uncurry A) Q = 0} = 0 :=
    MvPolynomial.volume_curried_setOf_eval_eq_zero hQ
  have hmap_zero : P.map (fun ω (i : Fin n) (r : Fin p) ↦ (X i.1 ω).ofLp r)
      {A : Fin n → Fin p → ℝ | MvPolynomial.eval (Function.uncurry A) Q = 0} = 0 :=
    hAC hvol
  have hcont : Continuous (fun A : Fin n → Fin p → ℝ ↦
      MvPolynomial.eval (Function.uncurry A) Q) :=
    (MvPolynomial.continuous_eval Q).comp
      (continuous_pi fun ip ↦ (continuous_apply ip.2).comp (continuous_apply ip.1))
  have hmeas : MeasurableSet
      {A : Fin n → Fin p → ℝ | MvPolynomial.eval (Function.uncurry A) Q = 0} :=
    (isClosed_singleton.preimage hcont).measurableSet
  have hofLp_meas : Measurable (@WithLp.ofLp 2 (Fin p → ℝ)) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)).measurable
  have hφ_meas : AEMeasurable (fun ω (i : Fin n) (r : Fin p) ↦ (X i.1 ω).ofLp r) P := by
    obtain ⟨_, hX_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hX
    exact aemeasurable_pi_iff.mpr fun i : Fin n ↦
      hofLp_meas.comp_aemeasurable (hX_law i.1).aemeasurable
  rw [Measure.map_apply_of_aemeasurable hφ_meas hmeas] at hmap_zero
  rw [ae_iff]
  have hpre : {ω | ¬ MvPolynomial.eval (Function.uncurry fun (i : Fin n) (r : Fin p) ↦
      (X i.1 ω).ofLp r) Q ≠ 0} =
      (fun ω (i : Fin n) (r : Fin p) ↦ (X i.1 ω).ofLp r) ⁻¹'
        {A : Fin n → Fin p → ℝ | MvPolynomial.eval (Function.uncurry A) Q = 0} := by
    ext ω; simp
  rw [hpre]
  exact hmap_zero

private lemma gaussianLocationMixture_pos_of_isOpen {p : ℕ} {α₁ α₂ : ℝ} (_hα₁ : 0 ≤ α₁)
    (_hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) (μ₁ μ₂ : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) {U : Set (EuclideanSpace ℝ (Fin p))}
    (hUo : IsOpen U) (hUne : U.Nonempty) :
    0 < gaussianLocationMixture α₁ α₂ μ₁ μ₂ S U := by
  have hmg (μ : EuclideanSpace ℝ (Fin p)) : 0 < multivariateGaussian μ S U := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS μ,
      withDensity_apply _ hUo.measurableSet]
    by_contra! h0
    have hzero : ∫⁻ x in U, TauCeti.Probability.multivariateGaussianPDF μ S x ∂volume = 0 :=
      le_antisymm h0 bot_le
    have hae := (lintegral_eq_zero_iff'
      (TauCeti.Probability.measurable_multivariateGaussianPDF μ S).aemeasurable).mp hzero
    have hvol_pos : 0 < volume.restrict U U := by
      rw [Measure.restrict_apply hUo.measurableSet, Set.inter_self]
      exact hUo.measure_pos volume hUne
    have : (ae (volume.restrict U)).NeBot := ae_neBot.mpr (by intro h; simp [h] at hvol_pos)
    have hex : ∃ x ∈ U, TauCeti.Probability.multivariateGaussianPDF μ S x = 0 := by
      have hae' : ∀ᵐ x ∂volume.restrict U,
          x ∈ U ∧ TauCeti.Probability.multivariateGaussianPDF μ S x = 0 :=
        (ae_restrict_mem hUo.measurableSet).and hae
      exact hae'.exists
    obtain ⟨x, _, hx⟩ := hex
    exact (TauCeti.Probability.multivariateGaussianPDF_pos hS.det_pos μ x).ne' hx
  rw [gaussianLocationMixture_apply]
  rcases lt_or_ge 0 α₁ with h1 | h1
  · exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h1).ne' (hmg μ₁).ne')
      le_self_add
  · have h2 : 0 < α₂ := by linarith
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h2).ne' (hmg μ₂).ne')
      le_add_self

private lemma prob_pi_pos_of_isOpen {p n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X)
    {U : Set (Fin n → EuclideanSpace ℝ (Fin p))} (hUo : IsOpen U) (hUne : U.Nonempty) :
    0 < P {ω | (fun i : Fin n ↦ X i.1 ω) ∈ U} := by
  obtain ⟨hX_indep, hX_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hX
  obtain ⟨x₀, hx₀⟩ := hUne
  rw [isOpen_pi_iff] at hUo
  obtain ⟨J, F, hFo, hF_sub⟩ := hUo x₀ hx₀
  let G : Fin n → Set (EuclideanSpace ℝ (Fin p)) := fun i ↦ if i ∈ J then F i else Set.univ
  have hpi : Set.pi Set.univ G ⊆ U := by
    refine Set.Subset.trans ?_ hF_sub
    intro f hf i hi
    have hfi := hf i (Set.mem_univ i)
    dsimp only [G] at hfi
    split_ifs at hfi with hij
    · exact hfi
    · exact absurd (Finset.mem_coe.mp hi) hij
  have hG_open (i : Fin n) : IsOpen (G i) := by
    dsimp only [G]
    split_ifs with hi
    · exact (hFo i hi).1
    · exact isOpen_univ
  have hG_ne (i : Fin n) : (G i).Nonempty := by
    dsimp only [G]
    split_ifs with hi
    · exact ⟨x₀ i, (hFo i hi).2⟩
    · exact ⟨x₀ i, Set.mem_univ _⟩
  have hG_meas : MeasurableSet (Set.pi Set.univ G) :=
    MeasurableSet.univ_pi fun i ↦ (hG_open i).measurableSet
  have hΦ_meas : AEMeasurable (fun ω (i : Fin n) ↦ X i.1 ω) P :=
    aemeasurable_pi_iff.mpr fun i : Fin n ↦ (hX_law i.1).aemeasurable
  have hmap : P.map (fun ω (i : Fin n) ↦ X i.1 ω) =
      Measure.pi (fun _ : Fin n ↦ gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) := by
    have hcomp : iIndepFun (fun i : Fin n ↦ X i.1) P := hX_indep.precomp Fin.val_injective
    rw [hcomp.map_fun_eq_pi_map (fun i : Fin n ↦ (hX_law i.1).aemeasurable)]
    congr 1; funext i; exact (hX_law i.1).map_eq
  have : ∀ _ : Fin n, IsProbabilityMeasure (gaussianLocationMixture α₁ α₂ μ₁ μ₂ S) :=
    fun _ ↦ isProbabilityMeasure_gaussianLocationMixture hα₁ hα₂ hsum μ₁ μ₂ S
  have hpos_prod :
      0 < (Measure.pi (fun _ : Fin n ↦ gaussianLocationMixture α₁ α₂ μ₁ μ₂ S))
        (Set.pi Set.univ G) := by
    rw [Measure.pi_pi, pos_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      (gaussianLocationMixture_pos_of_isOpen hα₁ hα₂ hsum μ₁ μ₂ hS (hG_open i) (hG_ne i)).ne'
  rw [← hmap, Measure.map_apply_of_aemeasurable hΦ_meas hG_meas] at hpos_prod
  exact hpos_prod.trans_le (measure_mono fun ω hω ↦ hpi (by simpa using hω))

end MeasureInfrastructure

/-! ### 2. Almost-Sure Positive Definiteness of `sampleCovMatrix` -/

section SampleCovRegularity

/-- Numerator polynomial `n * x_{i,r} - ∑_j x_{j,r}` for the centered observation matrix. -/
@[expose] noncomputable def xcPoly (p n : ℕ) (i : Fin n) (r : Fin p) :
    MvPolynomial (Fin n × Fin p) ℝ :=
  MvPolynomial.C (n : ℝ) * MvPolynomial.X (i, r) - ∑ j : Fin n, MvPolynomial.X (j, r)

/-- Numerator polynomial matrix `n^3 • sampleCovMatrix x` in sample coordinates. -/
@[expose] noncomputable def covNumPoly (p n : ℕ) :
    Matrix (Fin p) (Fin p) (MvPolynomial (Fin n × Fin p) ℝ) :=
  ∑ i : Fin n, Matrix.vecMulVec (xcPoly p n i) (xcPoly p n i)

/-- Evaluation of `xcPoly` on sample vectors equals `n • (x i - sampleMeanVec x)`. -/
theorem eval_xcPoly {p n : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin p))
    (i : Fin n) (r : Fin p) :
    MvPolynomial.eval (Function.uncurry fun j s ↦ (x j).ofLp s) (xcPoly p n i r) =
      (n : ℝ) * ((x i).ofLp r - (sampleMeanVec x).ofLp r) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp only [xcPoly, map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_sum,
    Function.uncurry_apply_pair, sampleMeanVec_apply]
  change (n : ℝ) * (x i).ofLp r - ∑ j : Fin n, (x j).ofLp r =
    (n : ℝ) * ((x i).ofLp r - (n : ℝ)⁻¹ * ∑ j : Fin n, (x j).ofLp r)
  field_simp [hn_ne]

/-- Evaluation of `covNumPoly` on sample vectors equals `n^3 • sampleCovMatrix x`. -/
theorem eval_covNumPoly {p n : ℕ} (hn : 0 < n) (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    (covNumPoly p n).map (MvPolynomial.eval (Function.uncurry fun j s ↦ (x j).ofLp s)) =
      (n : ℝ) ^ 3 • sampleCovMatrix x := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  ext r s
  simp only [covNumPoly, Matrix.map_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Matrix.smul_apply, sampleCovMatrix_def, smul_eq_mul, map_sum, map_mul,
    eval_xcPoly hn x, PiLp.sub_apply]
  have hterm (i : Fin n) :
      ((n : ℝ) * ((x i).ofLp r - (sampleMeanVec x).ofLp r)) *
        ((n : ℝ) * ((x i).ofLp s - (sampleMeanVec x).ofLp s)) =
      (n : ℝ) ^ 2 *
        (((x i).ofLp r - (sampleMeanVec x).ofLp r) *
          ((x i).ofLp s - (sampleMeanVec x).ofLp s)) := by ring
  simp_rw [hterm, ← Finset.mul_sum]
  field_simp [hn_ne]

private lemma sampleCovMatrix_posDef_of_simplexWitness {p n : ℕ} (hpn : p + 1 ≤ n) :
    let x₀ : Fin n → EuclideanSpace ℝ (Fin p) := fun i ↦
      if h : (i : ℕ) < p then EuclideanSpace.single ⟨i, h⟩ 1 else 0
    (sampleCovMatrix x₀).PosDef := by
  intro x₀
  have hn : 0 < n := by omega
  have hsymm : (sampleCovMatrix x₀).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_sampleCovMatrix x₀)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hquad : star v ⬝ᵥ ((sampleCovMatrix x₀) *ᵥ v) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (v ⬝ᵥ (x₀ i - sampleMeanVec x₀).ofLp) ^ 2 := by
    simp only [star_trivial, sampleCovMatrix_def, Matrix.smul_mulVec, Matrix.sum_mulVec,
      dotProduct_smul, dotProduct_sum, smul_eq_mul, Matrix.vecMulVec_mulVec]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_eq_mul, op_smul_eq_smul,
      dotProduct_comm (x₀ i - sampleMeanVec x₀).ofLp v, sq]
  rw [hquad]
  refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) ?_
  have hsum_nn : ∀ i ∈ Finset.univ, 0 ≤ (v ⬝ᵥ (x₀ i - sampleMeanVec x₀).ofLp) ^ 2 :=
    fun _ _ ↦ sq_nonneg _
  refine lt_of_le_of_ne (Finset.sum_nonneg hsum_nn) (fun hzero ↦ ?_)
  have hall (i : Fin n) : v ⬝ᵥ (x₀ i - sampleMeanVec x₀).ofLp = 0 := by
    have hle := Finset.single_le_sum hsum_nn (Finset.mem_univ i)
    rw [← hzero] at hle
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have hmean0 : v ⬝ᵥ (sampleMeanVec x₀).ofLp = 0 := by
    have h0 := hall ⟨p, by omega⟩
    have hx : x₀ ⟨p, by omega⟩ = 0 := by simp [x₀]
    rw [hx, zero_sub, WithLp.ofLp_neg, dotProduct_neg, neg_eq_zero] at h0
    exact h0
  have hv0 : v = 0 := by
    ext r
    have hr := hall ⟨r.1, by omega⟩
    have hx : x₀ ⟨r.1, by omega⟩ = EuclideanSpace.single r 1 := by simp [x₀, r.isLt]
    rw [hx, WithLp.ofLp_sub, dotProduct_sub, hmean0, sub_zero] at hr
    have hdot : v ⬝ᵥ (EuclideanSpace.single r (1 : ℝ)).ofLp = v r := by
      simp [dotProduct, PiLp.single_apply]
    simpa [hdot] using hr
  exact hv hv0

/-- Almost-sure positive definiteness of `sampleCovMatrix` under any nondegenerate
two-component Gaussian location mixture when $p = 0$ or $n \ge p + 1$. -/
theorem sampleCovMatrix_posDef_ae {p n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (_hα₁ : 0 ≤ α₁) (_hα₂ : 0 ≤ α₂) (_hsum : α₁ + α₂ = 1)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin p)) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (hpn : p = 0 ∨ p + 1 ≤ n) {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X) :
    ∀ᵐ ω ∂P, (sampleCovMatrix (fun i : Fin n ↦ X i.1 ω)).PosDef := by
  rcases hpn with rfl | hpn
  · refine ae_of_all P fun ω ↦ ?_
    refine (posSemidef_sampleCovMatrix _).posDef_iff_det_ne_zero.mpr ?_
    rw [Subsingleton.elim (sampleCovMatrix (fun i : Fin n ↦ X i.1 ω)) 1, Matrix.det_one]
    exact one_ne_zero
  · have hn : 0 < n := by omega
    let x₀ : Fin n → EuclideanSpace ℝ (Fin p) := fun i ↦
      if h : (i : ℕ) < p then EuclideanSpace.single ⟨i, h⟩ 1 else 0
    have hC₀_pd : (sampleCovMatrix x₀).PosDef := sampleCovMatrix_posDef_of_simplexWitness hpn
    let Q : MvPolynomial (Fin n × Fin p) ℝ := (covNumPoly p n).det
    have hQ_ne : Q ≠ 0 := by
      refine MvPolynomial.ne_zero_of_exists_eval_ne_zero
        ⟨Function.uncurry fun j s ↦ (x₀ j).ofLp s, ?_⟩
      dsimp only [Q]
      rw [RingHom.map_det, RingHom.mapMatrix_apply, eval_covNumPoly hn x₀, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr hn.ne')))
        hC₀_pd.det_pos.ne'
    filter_upwards [ae_eval_ne_zero_iid hS hX hQ_ne] with ω hω
    refine (posSemidef_sampleCovMatrix _).posDef_iff_det_ne_zero.mpr ?_
    dsimp only [Q] at hω
    rw [RingHom.map_det, RingHom.mapMatrix_apply, eval_covNumPoly hn, Matrix.det_smul] at hω
    exact right_ne_zero_of_mul hω

end SampleCovRegularity

/-! ### 3. Sharp $n = p + 1$ ($p \ge 2$) Regular-Simplex Degeneracy (Erratum #2) -/

section SimplexCounterexample

private lemma sum_whitenSample_eq_zero {p n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    ∑ i : Fin n, whitenSample x i = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [whitenSample_def]
  rw [← map_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ i : Fin n, x i = (n : ℝ) • sampleMeanVec x := by
    rw [sampleMeanVec_def, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
  rw [hsum, Nat.cast_smul_eq_nsmul, sub_self, map_zero]

private lemma sampleCovMatrix_whitenSample_eq_one {p n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin p)} (hC : (sampleCovMatrix x).PosDef) :
    sampleCovMatrix (whitenSample x) = 1 := by
  set W := posDefInvSqrt (sampleCovMatrix x)
  have hW_symm : Wᵀ = W := hC.isSymm_posDefInvSqrt.eq
  have hWW : Wᵀ * W = (sampleCovMatrix x)⁻¹ := by
    rw [hW_symm]; exact hC.posDefInvSqrt_mul_self
  have hwh : Matrix.IsWhiteningMatrix (sampleCovMatrix x) W :=
    (hC.isWhiteningMatrix_iff_transpose_mul_self_eq_inv).mpr hWW
  rw [whitenSample_def]
  have heq : (fun i : Fin n ↦ W.toEuclideanLin (x i - sampleMeanVec x)) =
      fun i ↦ Wᵀ.toEuclideanLin (x i) + (-(W.toEuclideanLin (sampleMeanVec x))) := by
    funext i; rw [hW_symm, map_sub, sub_eq_add_neg]
  rw [heq, sampleCovMatrix_affine]
  simpa [hW_symm] using Matrix.isWhiteningMatrix_iff.mp hwh

private lemma sum_vecMulVec_whitenSample_eq {p n : ℕ} (hn : 0 < n)
    {x : Fin n → EuclideanSpace ℝ (Fin p)} (hC : (sampleCovMatrix x).PosDef) :
    ∑ i : Fin n, Matrix.vecMulVec (whitenSample x i).ofLp (whitenSample x i).ofLp =
      (n : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hmean0 : sampleMeanVec (whitenSample x) = 0 := by
    rw [sampleMeanVec_def, sum_whitenSample_eq_zero hn x, smul_zero]
  have hcov := sampleCovMatrix_whitenSample_eq_one hC
  rw [sampleCovMatrix_def] at hcov
  simp_rw [hmean0, sub_zero] at hcov
  calc ∑ i : Fin n, Matrix.vecMulVec (whitenSample x i).ofLp (whitenSample x i).ofLp
      = (n : ℝ) • ((n : ℝ)⁻¹ •
          ∑ i : Fin n, Matrix.vecMulVec (whitenSample x i).ofLp (whitenSample x i).ofLp) := by
        rw [smul_smul, mul_inv_cancel₀ hn_ne, one_smul]
    _ = (n : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by rw [hcov]

private lemma whitenSample_dotProduct_of_succ {p : ℕ}
    (x : Fin (p + 1) → EuclideanSpace ℝ (Fin p)) (hC : (sampleCovMatrix x).PosDef)
    (i j : Fin (p + 1)) :
    (whitenSample x i).ofLp ⬝ᵥ (whitenSample x j).ofLp = if i = j then (p : ℝ) else -1 := by
  let z := whitenSample x
  have hn : 0 < p + 1 := Nat.succ_pos p
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  let c : ℝ := (Real.sqrt ((p : ℝ) + 1))⁻¹
  have hc_sq : c ^ 2 = ((p : ℝ) + 1)⁻¹ := by
    dsimp only [c]; rw [inv_pow, Real.sq_sqrt hp1_pos.le]
  let U : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ := Matrix.of fun r s ↦
    if h : (s : ℕ) < p then c * (z r).ofLp ⟨s, h⟩ else c
  have hsum_z : ∀ k : Fin p, ∑ r : Fin (p + 1), (z r).ofLp k = 0 := fun k ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp k)
      (sum_whitenSample_eq_zero hn x)
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply] using h
  have hsum_z2 : ∀ k l : Fin p, ∑ r : Fin (p + 1), (z r).ofLp k * (z r).ofLp l =
      if k = l then (p : ℝ) + 1 else 0 := fun k l ↦ by
    have h := congrFun (congrFun (sum_vecMulVec_whitenSample_eq hn hC) k) l
    simpa only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_one, mul_ite, mul_one, mul_zero] using h
  have hUtU : Uᵀ * U = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [U, Matrix.transpose_apply, Matrix.of_apply]
    by_cases ha : (a : ℕ) < p <;> by_cases hb : (b : ℕ) < p
    · simp only [dite_eq_left ha, dite_eq_left hb]
      have hterm (r : Fin (p + 1)) :
          c * (z r).ofLp ⟨a, ha⟩ * (c * (z r).ofLp ⟨b, hb⟩) =
            c ^ 2 * ((z r).ofLp ⟨a, ha⟩ * (z r).ofLp ⟨b, hb⟩) := by ring
      simp_rw [hterm, ← Finset.mul_sum, hsum_z2 ⟨a, ha⟩ ⟨b, hb⟩, hc_sq]
      by_cases hab : a = b
      · subst hab; simp [inv_mul_cancel₀ hp1_pos.ne']
      · have hne : (⟨a.1, ha⟩ : Fin p) ≠ ⟨b.1, hb⟩ :=
          fun h ↦ hab (Fin.ext (congrArg (Fin.val : Fin p → ℕ) h))
        simp [hab, hne]
    · simp only [dite_eq_left ha, dite_eq_right hb]
      have hne : a ≠ b := fun h ↦ hb (h ▸ ha)
      have hterm (r : Fin (p + 1)) : c * (z r).ofLp ⟨a, ha⟩ * c = c ^ 2 * (z r).ofLp ⟨a, ha⟩ := by
        ring
      simp_rw [hterm, ← Finset.mul_sum, hsum_z ⟨a, ha⟩, mul_zero]
      simp [hne]
    · simp only [dite_eq_right ha, dite_eq_left hb]
      have hne : a ≠ b := fun h ↦ ha (h.symm ▸ hb)
      have hterm (r : Fin (p + 1)) : c * (c * (z r).ofLp ⟨b, hb⟩) = c ^ 2 * (z r).ofLp ⟨b, hb⟩ := by
        ring
      simp_rw [hterm, ← Finset.mul_sum, hsum_z ⟨b, hb⟩, mul_zero]
      simp [hne]
    · simp only [dite_eq_right ha, dite_eq_right hb]
      have ha_eq : (a : ℕ) = p := by omega
      have hb_eq : (b : ℕ) = p := by omega
      have hab : a = b := Fin.ext (ha_eq.trans hb_eq.symm)
      simp only [hab, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← sq]
      rw [hc_sq]
      exact mul_inv_cancel₀ hp1_pos.ne'
  have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
  have hij := congrFun (congrFun hUUt i) j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_castSucc] at hij
  have hsum_cast : ∑ k : Fin p, U i k.castSucc * Uᵀ k.castSucc j =
      c ^ 2 * (z i).ofLp ⬝ᵥ (z j).ofLp := by
    simp only [U, Matrix.transpose_apply, Matrix.of_apply, Fin.val_castSucc, Fin.is_lt,
      ↓reduceDIte, Fin.eta]
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hlast : U i (Fin.last p) * Uᵀ (Fin.last p) j = c ^ 2 := by
    simp [U, sq]
  rw [hsum_cast, hlast, hc_sq] at hij
  have hmul := congrArg (((p : ℝ) + 1) * ·) hij
  rw [mul_add, mul_inv_cancel₀ hp1_pos.ne', ← mul_assoc, mul_inv_cancel₀ hp1_pos.ne', one_mul]
    at hmul
  by_cases h_eq : i = j
  · simp only [h_eq, ↓reduceIte] at hmul ⊢; linarith
  · simp only [h_eq, ↓reduceIte] at hmul ⊢; linarith

/-- **Exact $n = p + 1$ regular-simplex degeneracy of sample TOBI (`Erratum #2`)**:
for any $n = p + 1$ observations in $\mathbb{R}^p$ with $\hat{\mathbf{C}}_2(\mathbf{x}) > 0$,
$\hat{\mathbf{T}}(\hat{\mathbf{x}}_w) = (p - 1)\mathbf{I}_p$. -/
theorem sampleTobiMatrix_whitenSample_eq_of_succ {p : ℕ}
    (x : Fin (p + 1) → EuclideanSpace ℝ (Fin p)) (hC : (sampleCovMatrix x).PosDef) :
    sampleTobiMatrix (whitenSample x) = ((p : ℝ) - 1) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
  let z := whitenSample x
  have hn : 0 < p + 1 := Nat.succ_pos p
  have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
  have hsum_z : ∀ r : Fin p, ∑ i : Fin (p + 1), (z i).ofLp r = 0 := fun r ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp r)
      (sum_whitenSample_eq_zero hn x)
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_zero, Pi.zero_apply] using h
  have hsum_z2 : ∀ r s : Fin p, ∑ i : Fin (p + 1), (z i).ofLp r * (z i).ofLp s =
      if r = s then (p : ℝ) + 1 else 0 := fun r s ↦ by
    have h := congrFun (congrFun (sum_vecMulVec_whitenSample_eq hn hC) r) s
    simpa only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Nat.cast_add, Nat.cast_one, mul_ite, mul_one, mul_zero] using h
  ext r s
  rw [sampleTobiMatrix_def]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one,
    Fintype.sum_prod_type]
  have hpull :
      ∑ a : Fin p, ∑ b : Fin p,
        (((p : ℝ) + 1)⁻¹ * ∑ i : Fin (p + 1), (z i).ofLp a * (z i).ofLp b * (z i).ofLp r) *
        (((p : ℝ) + 1)⁻¹ * ∑ j : Fin (p + 1), (z j).ofLp a * (z j).ofLp b * (z j).ofLp s) =
      (((p : ℝ) + 1)⁻¹) ^ 2 * ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        ((z i).ofLp ⬝ᵥ (z j).ofLp) ^ 2 * ((z i).ofLp r * (z j).ofLp s) := by
    have hexpand (i j : Fin (p + 1)) :
        ((z i).ofLp ⬝ᵥ (z j).ofLp) ^ 2 * ((z i).ofLp r * (z j).ofLp s) =
          ∑ a : Fin p, ∑ b : Fin p,
            ((z i).ofLp a * (z i).ofLp b * (z i).ofLp r) *
              ((z j).ofLp a * (z j).ofLp b * (z j).ofLp s) := by
      simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hexpand]
    rw [Finset.mul_sum]; conv_rhs => enter [2, i]; rw [Finset.mul_sum]
    have hL :
        ∑ a : Fin p, ∑ b : Fin p,
          (((p : ℝ) + 1)⁻¹ * ∑ i : Fin (p + 1), (z i).ofLp a * (z i).ofLp b * (z i).ofLp r) *
          (((p : ℝ) + 1)⁻¹ * ∑ j : Fin (p + 1), (z j).ofLp a * (z j).ofLp b * (z j).ofLp s) =
        ∑ a : Fin p, ∑ b : Fin p, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          (((p : ℝ) + 1)⁻¹) ^ 2 *
            (((z i).ofLp a * (z i).ofLp b * (z i).ofLp r) *
              ((z j).ofLp a * (z j).ofLp b * (z j).ofLp s)) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [show (((p : ℝ) + 1)⁻¹ * ∑ i : Fin (p + 1), (z i).ofLp a * (z i).ofLp b * (z i).ofLp r) *
            (((p : ℝ) + 1)⁻¹ * ∑ j : Fin (p + 1), (z j).ofLp a * (z j).ofLp b * (z j).ofLp s) =
          (((p : ℝ) + 1)⁻¹) ^ 2 *
            ((∑ i : Fin (p + 1), (z i).ofLp a * (z i).ofLp b * (z i).ofLp r) *
             (∑ j : Fin (p + 1), (z j).ofLp a * (z j).ofLp b * (z j).ofLp s)) by ring]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [hL]
    calc ∑ a : Fin p, ∑ b : Fin p, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            (((p : ℝ) + 1)⁻¹) ^ 2 *
              (((z i).ofLp a * (z i).ofLp b * (z i).ofLp r) *
                ((z j).ofLp a * (z j).ofLp b * (z j).ofLp s))
        = ∑ a : Fin p, ∑ i : Fin (p + 1), ∑ b : Fin p, ∑ j : Fin (p + 1),
            (((p : ℝ) + 1)⁻¹) ^ 2 *
              (((z i).ofLp a * (z i).ofLp b * (z i).ofLp r) *
                ((z j).ofLp a * (z j).ofLp b * (z j).ofLp s)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin (p + 1), ∑ a : Fin p, ∑ b : Fin p, ∑ j : Fin (p + 1),
            (((p : ℝ) + 1)⁻¹) ^ 2 *
              (((z i).ofLp a * (z i).ofLp b * (z i).ofLp r) *
                ((z j).ofLp a * (z j).ofLp b * (z j).ofLp s)) := Finset.sum_comm
      _ = ∑ i : Fin (p + 1), ∑ a : Fin p, ∑ j : Fin (p + 1), ∑ b : Fin p,
            (((p : ℝ) + 1)⁻¹) ^ 2 *
              (((z i).ofLp a * (z i).ofLp b * (z i).ofLp r) *
                ((z j).ofLp a * (z j).ofLp b * (z j).ofLp s)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), ∑ a : Fin p, ∑ b : Fin p,
            (((p : ℝ) + 1)⁻¹) ^ 2 *
              (((z i).ofLp a * (z i).ofLp b * (z i).ofLp r) *
                ((z j).ofLp a * (z j).ofLp b * (z j).ofLp s)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), (((p : ℝ) + 1)⁻¹) ^ 2 *
            ∑ a : Fin p, ∑ b : Fin p,
              ((z i).ofLp a * (z i).ofLp b * (z i).ofLp r) *
                ((z j).ofLp a * (z j).ofLp b * (z j).ofLp s) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          simp only [← Finset.mul_sum]
  rw [hpull]
  have hsq_dot (i j : Fin (p + 1)) :
      ((z i).ofLp ⬝ᵥ (z j).ofLp) ^ 2 = 1 + if i = j then (p : ℝ) ^ 2 - 1 else 0 := by
    rw [whitenSample_dotProduct_of_succ x hC i j]; split_ifs <;> ring
  simp_rw [hsq_dot, add_mul, Finset.sum_add_distrib]
  have hcross : ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), 1 * ((z i).ofLp r * (z j).ofLp s) = 0 := by
    simp only [one_mul, ← Finset.mul_sum, hsum_z s, mul_zero, Finset.sum_const_zero]
  have hdiag :
      ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
        (if i = j then (p : ℝ) ^ 2 - 1 else 0) * ((z i).ofLp r * (z j).ofLp s) =
      ((p : ℝ) ^ 2 - 1) * (if r = s then (p : ℝ) + 1 else 0) := by
    have hinner (i : Fin (p + 1)) :
        ∑ j : Fin (p + 1),
          (if i = j then (p : ℝ) ^ 2 - 1 else 0) * ((z i).ofLp r * (z j).ofLp s) =
        ((p : ℝ) ^ 2 - 1) * ((z i).ofLp r * (z i).ofLp s) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner, ← Finset.mul_sum, hsum_z2 r s]
  rw [hcross, zero_add, hdiag]
  by_cases hrs : r = s
  · simp only [hrs, ↓reduceIte, mul_one]; field_simp [hp1_ne]; ring
  · simp [hrs]

private lemma toEuclideanLin_mul_local {p q r : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (B : Matrix (Fin q) (Fin r) ℝ) (v : EuclideanSpace ℝ (Fin r)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i
  change ((A * B) *ᵥ v.ofLp) i = (A *ᵥ (B *ᵥ v.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma frobenius_norm_sq_local {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin p, ∑ j : Fin q, |M i j| ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [Real.norm_eq_abs]

private lemma norm_toEuclideanLin_le_local {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
  set w : EuclideanSpace ℝ (Fin p) := M.toEuclideanLin v
  by_cases hw : w = 0
  · rw [hw, norm_zero]; exact mul_nonneg (norm_nonneg M) (norm_nonneg v)
  · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hw_sq : ‖w‖ ^ 2 = ∑ i : Fin p, w.ofLp i * (M *ᵥ v.ofLp) i := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      rw [mul_comm]
      rfl
    have hcs : (∑ i : Fin p, w.ofLp i * ∑ j : Fin q, M i j * v.ofLp j) ^ 2 ≤
        (∑ i : Fin p, ∑ j : Fin q, |M i j| ^ 2) *
          (∑ i : Fin p, |w.ofLp i| ^ 2) * (∑ j : Fin q, |v.ofLp j| ^ 2) := by
      have h1 : (∑ i : Fin p, ∑ j : Fin q, M i j * (w.ofLp i * v.ofLp j)) ^ 2 ≤
          (∑ i : Fin p, ∑ j : Fin q, M i j ^ 2) *
            (∑ i : Fin p, ∑ j : Fin q, (w.ofLp i * v.ofLp j) ^ 2) := by
        simpa only [Fintype.sum_prod_type] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p × Fin q))
            (fun ij ↦ M ij.1 ij.2) (fun ij ↦ w.ofLp ij.1 * v.ofLp ij.2)
      have hL : ∑ i : Fin p, w.ofLp i * ∑ j : Fin q, M i j * v.ofLp j =
          ∑ i : Fin p, ∑ j : Fin q, M i j * (w.ofLp i * v.ofLp j) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_; ring
      have hW : ∑ i : Fin p, ∑ j : Fin q, (w.ofLp i * v.ofLp j) ^ 2 =
          (∑ i : Fin p, |w.ofLp i| ^ 2) * (∑ j : Fin q, |v.ofLp j| ^ 2) := by
        simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, sq_abs]
      rw [← hL, hW] at h1
      simp_rw [sq_abs] at h1 ⊢
      linarith
    have hW_norm : ∑ i : Fin p, |w.ofLp i| ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    have hV_norm : ∑ j : Fin q, |v.ofLp j| ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    have hfin : (‖w‖ ^ 2) ^ 2 ≤ (‖M‖ * ‖v‖ * ‖w‖) ^ 2 := by
      calc (‖w‖ ^ 2) ^ 2 = (∑ i : Fin p, w.ofLp i * (M *ᵥ v.ofLp) i) ^ 2 := by rw [hw_sq]
        _ ≤ (∑ i : Fin p, ∑ j : Fin q, |M i j| ^ 2) *
              (∑ i : Fin p, |w.ofLp i| ^ 2) * (∑ j : Fin q, |v.ofLp j| ^ 2) := by
            simpa only [Matrix.mulVec, dotProduct] using hcs
        _ = (‖M‖ * ‖v‖ * ‖w‖) ^ 2 := by
            rw [← frobenius_norm_sq_local, hW_norm, hV_norm]; ring
    have hsq2 : ‖w‖ ^ 2 ≤ ‖M‖ * ‖v‖ * ‖w‖ :=
      (sq_le_sq₀ (sq_nonneg _) (by positivity)).mp hfin
    rw [sq] at hsq2
    exact le_of_mul_le_mul_right hsq2 hw_pos

private lemma norm_orthogonal_transpose_local {p : ℕ} {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖Vᵀ.toEuclideanLin v‖ = ‖v‖ := by
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV
  have hdot (x : EuclideanSpace ℝ (Fin p)) : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    simp [Real.norm_eq_abs, sq]
  have hsq : ‖Vᵀ.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← hdot, ← hdot]
    change (Vᵀ *ᵥ v.ofLp) ⬝ᵥ (Vᵀ *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_transpose,
      dotProduct_comm, Matrix.mulVec_mulVec, hVVt, Matrix.one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For $2 \le p$ and $n = p + 1$, whenever $\hat{\mathbf{C}}_2(\mathbf{x}) > 0$, the
characteristic polynomial of $\hat{\mathbf{T}}(\hat{\mathbf{x}}_w)$ is never separable. -/
theorem not_separable_charpoly_sampleTobiMatrix_of_succ {p : ℕ} (hp : 2 ≤ p)
    (x : Fin (p + 1) → EuclideanSpace ℝ (Fin p)) (hC : (sampleCovMatrix x).PosDef) :
    ¬ (sampleTobiMatrix (whitenSample x)).charpoly.Separable := by
  rw [sampleTobiMatrix_whitenSample_eq_of_succ x hC]
  let c : ℝ := (p : ℝ) - 1
  have hchar : (c • (1 : Matrix (Fin p) (Fin p) ℝ)).charpoly =
      (Polynomial.X - Polynomial.C c) ^ p := by
    have hdiag : c • (1 : Matrix (Fin p) (Fin p) ℝ) = Matrix.diagonal (fun _ ↦ c) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hchar]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p = k + 2 := ⟨p - 2, by omega⟩
  rw [hk, pow_add, pow_two]
  intro hsep
  have hmul : ((Polynomial.X - Polynomial.C c) * (Polynomial.X - Polynomial.C c)).Separable :=
    hsep.of_dvd (dvd_mul_left _ _)
  have hder : Polynomial.derivative ((Polynomial.X - Polynomial.C c) *
      (Polynomial.X - Polynomial.C c)) = 2 * (Polynomial.X - Polynomial.C c) := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, mul_one]; ring
  rw [Polynomial.separable_def'] at hmul
  obtain ⟨a, b, hab⟩ := hmul
  rw [hder] at hab
  have hev := congrArg (Polynomial.eval c) hab
  simp at hev

private lemma posDef_of_norm_one_sub_lt {p : ℕ} {C : Matrix (Fin p) (Fin p) ℝ}
    (hSymm : C.IsSymm) (hC : ‖1 - C‖ < 1 / 2) : C.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hSymm)
    fun v hv ↦ ?_
  let ve : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 v
  have hve : ve ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
  have hve_pos : 0 < ‖ve‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hve)
  have hv_sq : v ⬝ᵥ v = ‖ve‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    simp [ve, Real.norm_eq_abs, sq]
  have hsub : |v ⬝ᵥ ((1 - C) *ᵥ v)| ≤ ‖1 - C‖ * ‖ve‖ ^ 2 := by
    have h1 : v ⬝ᵥ ((1 - C) *ᵥ v) = ⟪ve, (1 - C).toEuclideanLin ve⟫ := by
      simp only [ve, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [h1]
    calc |⟪ve, (1 - C).toEuclideanLin ve⟫|
        ≤ ‖ve‖ * ‖(1 - C).toEuclideanLin ve‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ve‖ * (‖1 - C‖ * ‖ve‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_local (1 - C) ve) (norm_nonneg _)
      _ = ‖1 - C‖ * ‖ve‖ ^ 2 := by ring
  have hsplit : star v ⬝ᵥ (C *ᵥ v) = v ⬝ᵥ v - v ⬝ᵥ ((1 - C) *ᵥ v) := by
    simp [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
  rw [hsplit, hv_sq]
  have hle := (abs_le.mp hsub).2
  nlinarith

private lemma norm_posDefInvSqrt_mulVec_sub_le {p : ℕ} {C : Matrix (Fin p) (Fin p) ℝ}
    (hC : C.PosDef) (hbd : ‖1 - C‖ ≤ 1 / 2) (u : EuclideanSpace ℝ (Fin p)) :
    ‖(posDefInvSqrt C).toEuclideanLin u - u‖ ≤ 2 * ‖1 - C‖ * ‖u‖ := by
  let M := posDefInvSqrt C
  have hM_psd : M.PosSemidef := hC.posDef_posDefInvSqrt.posSemidef
  have hMM : M * M = C⁻¹ := hC.posDefInvSqrt_mul_self
  let w : EuclideanSpace ℝ (Fin p) := M.toEuclideanLin u - u
  let z : EuclideanSpace ℝ (Fin p) := (C⁻¹ - 1).toEuclideanLin u
  have hMw_nn : 0 ≤ ⟪w, M.toEuclideanLin w⟫ := by
    have h := hM_psd.dotProduct_mulVec_nonneg w.ofLp
    simp only [star_trivial, dotProduct] at h
    simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec] using h
  have hMw_id : (M + 1).toEuclideanLin w = z := by
    have hprod : (M + 1) * (M - 1) = C⁻¹ - 1 := by
      rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hMM]
      abel
    have hw_eq : w = (M - 1).toEuclideanLin u := by
      ext i; simp [w, M, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hw_eq, ← toEuclideanLin_mul_local, hprod]
  have hw_le_z : ‖w‖ ≤ ‖z‖ := by
    have hsq : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← hMw_id]
      have hadd : (M + 1).toEuclideanLin w = M.toEuclideanLin w + w := by
        ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      have hcomm : ⟪M.toEuclideanLin w, w⟫ = ⟪w, M.toEuclideanLin w⟫ := real_inner_comm _ _
      rw [hadd, norm_add_sq_real]
      linarith [sq_nonneg ‖M.toEuclideanLin w‖, hcomm, hMw_nn]
    exact (sq_le_sq₀ (norm_nonneg w) (norm_nonneg z)).mp hsq
  have hz_eq : C.toEuclideanLin z = (1 - C).toEuclideanLin u := by
    have hprod : C * (C⁻¹ - 1) = 1 - C := by
      rw [Matrix.mul_sub, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC.det_pos.ne'),
        Matrix.mul_one]
    rw [← toEuclideanLin_mul_local, hprod]
  have hz_le : ‖z‖ ≤ 2 * ‖1 - C‖ * ‖u‖ := by
    have h1 : ‖z‖ ^ 2 = ⟪z, C.toEuclideanLin z⟫ + ⟪z, (1 - C).toEuclideanLin z⟫ := by
      rw [← inner_add_right, ← real_inner_self_eq_norm_sq]
      congr 1; ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    rw [hz_eq] at h1
    have ht1 : ⟪z, (1 - C).toEuclideanLin u⟫ ≤ ‖z‖ * (‖1 - C‖ * ‖u‖) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_local (1 - C) u) (norm_nonneg z))
    have ht2 : ⟪z, (1 - C).toEuclideanLin z⟫ ≤ ‖1 - C‖ * ‖z‖ ^ 2 := by
      calc ⟪z, (1 - C).toEuclideanLin z⟫ ≤ ‖z‖ * ‖(1 - C).toEuclideanLin z‖ :=
            real_inner_le_norm _ _
        _ ≤ ‖z‖ * (‖1 - C‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le_local (1 - C) z) (norm_nonneg z)
        _ = ‖1 - C‖ * ‖z‖ ^ 2 := by ring
    have hhalf : (1 / 2 : ℝ) * ‖z‖ ^ 2 ≤ ‖z‖ * (‖1 - C‖ * ‖u‖) := by nlinarith [sq_nonneg ‖z‖]
    rcases eq_or_ne ‖z‖ 0 with hz0 | hz_pos
    · rw [hz0]; positivity
    · have hz_p : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) hz_pos.symm
      nlinarith
  exact hw_le_z.trans hz_le

/-- **Failure of almost-sure affine equivariance for sample TOBI at $n = p + 1$ (`Erratum #2`)**:
for $p \ge 2$ and $n = p + 1$, there exists an invertible $p \times p$ orthogonal rotation
$\mathbf{A}$ such that $\hat{\boldsymbol{\theta}}_{\mathrm{L}}(\mathbf{A}^\top \mathbf{X}_i)
= \pm \mathbf{A}^{-1}\hat{\boldsymbol{\theta}}_{\mathrm{L}}(\mathbf{X}_i)$ fails on a
positive-probability event. -/
theorem tobiSampleEstimator_not_ae_affineEquivariant_of_succ {p : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1) (μ₁ μ₂ : EuclideanSpace ℝ (Fin p))
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) (hp : 2 ≤ p)
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hX : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S X) :
    ∃ A : Matrix (Fin p) (Fin p) ℝ, IsUnit A ∧
      ¬ ∀ᵐ ω ∂P, ∃ s ∈ ({-1, 1} : Set ℝ),
        tobiSampleEstimator (fun i : Fin (p + 1) ↦ Aᵀ.toEuclideanLin (X i.1 ω)) =
          s • A⁻¹.toEuclideanLin (tobiSampleEstimator (fun i : Fin (p + 1) ↦ X i.1 ω)) := by
  let u₀ : EuclideanSpace ℝ (Fin p) :=
    measurableLeadingEigenvector (((p : ℝ) - 1) • (1 : Matrix (Fin p) (Fin p) ℝ))
  have : NeZero p := ⟨by omega⟩
  have hu₀_norm : ‖u₀‖ = 1 :=
    ((isLeadingUnitEigenvector_iff _ _).mp
      (isLeadingUnitEigenvector_measurableLeadingEigenvector _)).1
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin p, u₀.ofLp r₀ ≠ 0 := by
    by_contra! hall; exact hu₀_ne (WithLp.ofLp_injective 2 (funext hall))
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : Fin p, r₁ ≠ r₀ := by
    by_cases hr0 : r₀ = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [hr0, Fin.ext_iff] at h⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm hr0⟩
  let col : Fin p → Fin p → ℝ := fun j ↦
    if j = r₀ then Pi.single r₁ (1 : ℝ)
    else if j = r₁ then Pi.single r₀ (-1 : ℝ)
    else Pi.single j (1 : ℝ)
  let A : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦ col j i
  have hsingle_dot (a b : Fin p) (x y : ℝ) :
      (Pi.single a x : Fin p → ℝ) ⬝ᵥ Pi.single b y = if a = b then x * y else 0 := by
    rw [dotProduct, Finset.sum_eq_single a]
    · rw [Pi.single_apply, Pi.single_apply]; split_ifs <;> simp_all
    · intro k _ hk; simp [hk]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hsingle_dot_vec (a : Fin p) (x : ℝ) (v : Fin p → ℝ) :
      (Pi.single a x : Fin p → ℝ) ⬝ᵥ v = x * v a := by
    rw [dotProduct, Finset.sum_eq_single a]
    · simp
    · intro k _ hk; simp [hk]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hcol_r₀ : col r₀ = Pi.single r₁ (1 : ℝ) := by simp [col]
  have hcol_r₁ : col r₁ = Pi.single r₀ (-1 : ℝ) := by simp [col, hr₁]
  have hcol_other {k : Fin p} (hk0 : k ≠ r₀) (hk1 : k ≠ r₁) : col k = Pi.single k (1 : ℝ) := by
    simp [col, hk0, hk1]
  have hAtA : Aᵀ * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change col i ⬝ᵥ col j = if i = j then 1 else 0
    by_cases hi0 : i = r₀
    · rw [hi0, hcol_r₀]
      by_cases hj0 : j = r₀
      · rw [hj0, hcol_r₀, hsingle_dot]; simp
      · by_cases hj1 : j = r₁
        · rw [hj1, hcol_r₁, hsingle_dot]; simp [hr₁, hr₁.symm]
        · rw [hcol_other hj0 hj1, hsingle_dot]; simp [Ne.symm hj1, Ne.symm hj0]
    · by_cases hi1 : i = r₁
      · rw [hi1, hcol_r₁]
        by_cases hj0 : j = r₀
        · rw [hj0, hcol_r₀, hsingle_dot]; simp [hr₁, hr₁.symm]
        · by_cases hj1 : j = r₁
          · rw [hj1, hcol_r₁, hsingle_dot]; simp
          · rw [hcol_other hj0 hj1, hsingle_dot]; simp [Ne.symm hj0, Ne.symm hj1]
      · rw [hcol_other hi0 hi1]
        by_cases hj0 : j = r₀
        · rw [hj0, hcol_r₀, hsingle_dot]; simp [hi1, hi0]
        · by_cases hj1 : j = r₁
          · rw [hj1, hcol_r₁, hsingle_dot]; simp [hi0, hi1]
          · rw [hcol_other hj0 hj1, hsingle_dot]; simp
  have hA_unit : IsUnit A := IsUnit.of_mul_eq_one_right Aᵀ hAtA
  have hA_inv : A⁻¹ = Aᵀ := Matrix.inv_eq_left_inv hAtA
  have hA_orth : A ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mpr hAtA
  have hA_norm_sq : ‖A‖ ^ 2 = p := by
    rw [frobenius_norm_sq_local]
    have htr : ∑ i : Fin p, ∑ j : Fin p, |A i j| ^ 2 = (Aᵀ * A).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [sq_abs, sq]
    rw [htr, hAtA, Matrix.trace_one, Fintype.card_fin]
  have hA_inv_u₀ : (A⁻¹.toEuclideanLin u₀).ofLp r₀ = u₀.ofLp r₁ ∧
      (A⁻¹.toEuclideanLin u₀).ofLp r₁ = -u₀.ofLp r₀ := by
    rw [hA_inv]
    change (Aᵀ *ᵥ u₀.ofLp) r₀ = u₀.ofLp r₁ ∧ (Aᵀ *ᵥ u₀.ofLp) r₁ = -u₀.ofLp r₀
    have hrow (i : Fin p) : (Aᵀ *ᵥ u₀.ofLp) i = col i ⬝ᵥ u₀.ofLp := by
      simp [Matrix.mulVec, dotProduct, A]
    rw [hrow r₀, hrow r₁]
    simp [col, hr₁, hsingle_dot_vec]
  have hgap : ∀ s : ℝ, s = -1 ∨ s = 1 → |u₀.ofLp r₀| ≤ ‖u₀ - s • A⁻¹.toEuclideanLin u₀‖ := by
    intro s hs
    have hsq : |u₀.ofLp r₀| ^ 2 ≤ ‖u₀ - s • A⁻¹.toEuclideanLin u₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hr0_le : ‖(u₀ - s • A⁻¹.toEuclideanLin u₀).ofLp r₀‖ ^ 2 +
          ‖(u₀ - s • A⁻¹.toEuclideanLin u₀).ofLp r₁‖ ^ 2 ≤
          ∑ k : Fin p, ‖(u₀ - s • A⁻¹.toEuclideanLin u₀) k‖ ^ 2 := by
        have hp_pair := Finset.add_sum_erase (Finset.univ : Finset (Fin p))
          (fun k ↦ ‖(u₀ - s • A⁻¹.toEuclideanLin u₀) k‖ ^ 2) (Finset.mem_univ r₀)
        have hr1_mem : r₁ ∈ Finset.univ.erase r₀ := Finset.mem_erase.mpr ⟨hr₁, Finset.mem_univ r₁⟩
        have hle := Finset.single_le_sum (f := fun k ↦ ‖(u₀ - s • A⁻¹.toEuclideanLin u₀) k‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) hr1_mem
        linarith
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs,
        hA_inv_u₀.1, hA_inv_u₀.2] at hr0_le ⊢
      rcases hs with rfl | rfl <;> nlinarith [sq_nonneg (u₀.ofLp r₁)]
    exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
  let δ : ℝ := min (1 / (4 * ((p : ℝ) + 1))) (|u₀.ofLp r₀| / (4 * ((p : ℝ) + 1)))
  have hδ_pos : 0 < δ := by
    have h1 : 0 < |u₀.ofLp r₀| := abs_pos.mpr hr₀
    positivity
  let U : Set (Fin (p + 1) → EuclideanSpace ℝ (Fin p)) :=
    {x | ‖(1 : Matrix (Fin p) (Fin p) ℝ) - sampleCovMatrix x‖ < δ}
  have hUo : IsOpen U := isOpen_lt
    ((continuous_const.sub continuous_sampleCovMatrix).norm) continuous_const
  have hUne : U.Nonempty := by
    let x₁ : Fin (p + 1) → EuclideanSpace ℝ (Fin p) := fun i ↦
      if h : (i : ℕ) < p then EuclideanSpace.single ⟨i, h⟩ 1 else 0
    have hC₁ : (sampleCovMatrix x₁).PosDef := sampleCovMatrix_posDef_of_simplexWitness (le_refl _)
    refine ⟨whitenSample x₁, ?_⟩
    simp only [U, Set.mem_ofPred_eq, sampleCovMatrix_whitenSample_eq_one hC₁, sub_self, norm_zero,
      hδ_pos]
  have hP_pos : 0 < P {ω | (fun i : Fin (p + 1) ↦ X i.1 ω) ∈ U} :=
    prob_pi_pos_of_isOpen hα₁ hα₂ hsum μ₁ μ₂ hS hX hUo hUne
  refine ⟨A, hA_unit, fun hae ↦ ?_⟩
  have hzero : P {ω | (fun i : Fin (p + 1) ↦ X i.1 ω) ∈ U} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
    simp only [Set.mem_ofPred_eq, U] at hω
    set x : Fin (p + 1) → EuclideanSpace ℝ (Fin p) := fun i ↦ X i.1 ω
    set C := sampleCovMatrix x
    have hC_bd1 : ‖1 - C‖ < 1 / 2 := by
      have h1 : δ ≤ 1 / (4 * ((p : ℝ) + 1)) := min_le_left _ _
      have h2 : (1 : ℝ) ≤ (p : ℝ) + 1 := by linarith
      have h3 : 1 / (4 * ((p : ℝ) + 1)) ≤ 1 / 4 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
      linarith
    have hC_pd : C.PosDef := posDef_of_norm_one_sub_lt (isSymm_sampleCovMatrix x) hC_bd1
    have hAC_norm : ‖1 - Aᵀ * C * A‖ ≤ (p : ℝ) * ‖1 - C‖ := by
      have hid : 1 - Aᵀ * C * A = Aᵀ * (1 - C) * A := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hAtA]
      rw [hid]
      calc ‖Aᵀ * (1 - C) * A‖ ≤ ‖Aᵀ * (1 - C)‖ * ‖A‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖Aᵀ‖ * ‖1 - C‖) * ‖A‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ = ‖A‖ ^ 2 * ‖1 - C‖ := by rw [Matrix.frobenius_norm_transpose]; ring
        _ = (p : ℝ) * ‖1 - C‖ := by rw [hA_norm_sq]
    have hAC_bd : ‖1 - Aᵀ * C * A‖ < 1 / 2 := by
      have h1 : δ ≤ 1 / (4 * ((p : ℝ) + 1)) := min_le_left _ _
      have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      have hp1 : (p : ℝ) ≤ (p : ℝ) + 1 := by linarith
      have hmul : (p : ℝ) * ‖1 - C‖ ≤ ((p : ℝ) + 1) * δ :=
        mul_le_mul hp1 hω.le (norm_nonneg _) (by positivity)
      have hlt : ((p : ℝ) + 1) * δ ≤ 1 / 4 := by
        calc ((p : ℝ) + 1) * δ ≤ ((p : ℝ) + 1) * (1 / (4 * ((p : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 / 4 := by field_simp
      linarith
    have hAC_pd : (Aᵀ * C * A).PosDef := by
      have hSymm : (Aᵀ * C * A).IsSymm := by
        rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose,
          (isSymm_sampleCovMatrix x).eq, Matrix.mul_assoc]
      exact posDef_of_norm_one_sub_lt hSymm hAC_bd
    have hCy : sampleCovMatrix (fun i ↦ Aᵀ.toEuclideanLin (x i)) = Aᵀ * C * A := by
      simpa using sampleCovMatrix_affine x A 0
    have hC_pos_y : (sampleCovMatrix (fun i ↦ Aᵀ.toEuclideanLin (x i))).PosDef := hCy ▸ hAC_pd
    have hx_est : tobiSampleEstimator x = (posDefInvSqrt C).toEuclideanLin u₀ := by
      rw [tobiSampleEstimator_def, sampleTobiMatrix_whitenSample_eq_of_succ x hC_pd]
    have hy_est : tobiSampleEstimator (fun i ↦ Aᵀ.toEuclideanLin (x i)) =
        (posDefInvSqrt (Aᵀ * C * A)).toEuclideanLin u₀ := by
      rw [tobiSampleEstimator_def,
        sampleTobiMatrix_whitenSample_eq_of_succ _ hC_pos_y, hCy]
    have hd1 : ‖tobiSampleEstimator x - u₀‖ ≤ 2 * ‖1 - C‖ := by
      rw [hx_est]
      simpa only [hu₀_norm, mul_one] using norm_posDefInvSqrt_mulVec_sub_le hC_pd hC_bd1.le u₀
    have hd2 : ‖tobiSampleEstimator (fun i ↦ Aᵀ.toEuclideanLin (x i)) - u₀‖ ≤
        2 * (p : ℝ) * ‖1 - C‖ := by
      rw [hy_est]
      have hle := norm_posDefInvSqrt_mulVec_sub_le hAC_pd hAC_bd.le u₀
      rw [hu₀_norm, mul_one] at hle
      nlinarith
    intro ⟨s, hs, heq⟩
    have hAinv_diff : ‖s • A⁻¹.toEuclideanLin (tobiSampleEstimator x) - s • A⁻¹.toEuclideanLin u₀‖ =
        ‖tobiSampleEstimator x - u₀‖ := by
      rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, hA_inv,
        norm_orthogonal_transpose_local hA_orth]
      rcases hs with rfl | rfl <;> simp
    have htri : ‖u₀ - s • A⁻¹.toEuclideanLin u₀‖ ≤
        ‖tobiSampleEstimator (fun i ↦ Aᵀ.toEuclideanLin (x i)) - u₀‖ +
          ‖s • A⁻¹.toEuclideanLin (tobiSampleEstimator x) - s • A⁻¹.toEuclideanLin u₀‖ := by
      have hid : u₀ - s • A⁻¹.toEuclideanLin u₀ =
          (u₀ - tobiSampleEstimator (fun i ↦ Aᵀ.toEuclideanLin (x i))) +
            (s • A⁻¹.toEuclideanLin (tobiSampleEstimator x) - s • A⁻¹.toEuclideanLin u₀) := by
        rw [heq]; abel
      rw [hid]
      calc ‖(u₀ - tobiSampleEstimator fun i ↦ Aᵀ.toEuclideanLin (x i)) +
              (s • A⁻¹.toEuclideanLin (tobiSampleEstimator x) - s • A⁻¹.toEuclideanLin u₀)‖
          ≤ ‖u₀ - tobiSampleEstimator fun i ↦ Aᵀ.toEuclideanLin (x i)‖ +
              ‖s • A⁻¹.toEuclideanLin (tobiSampleEstimator x) - s • A⁻¹.toEuclideanLin u₀‖ :=
            norm_add_le _ _
        _ = ‖tobiSampleEstimator (fun i ↦ Aᵀ.toEuclideanLin (x i)) - u₀‖ +
              ‖s • A⁻¹.toEuclideanLin (tobiSampleEstimator x) - s • A⁻¹.toEuclideanLin u₀‖ := by
            rw [norm_sub_rev]
    have hs' : s = -1 ∨ s = 1 := by simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hs
    have hlow := hgap s hs'
    have h2 : 2 * (p : ℝ) * ‖1 - C‖ + 2 * ‖1 - C‖ < |u₀.ofLp r₀| := by
      have h_eq : 2 * (p : ℝ) * ‖1 - C‖ + 2 * ‖1 - C‖ = 2 * ((p : ℝ) + 1) * ‖1 - C‖ := by ring
      have h_le : δ ≤ |u₀.ofLp r₀| / (4 * ((p : ℝ) + 1)) := min_le_right _ _
      have h_lt : 2 * ((p : ℝ) + 1) * ‖1 - C‖ < 2 * ((p : ℝ) + 1) * δ :=
        mul_lt_mul_of_pos_left hω (by positivity)
      have h_r : 2 * ((p : ℝ) + 1) * δ ≤ |u₀.ofLp r₀| / 2 := by
        calc 2 * ((p : ℝ) + 1) * δ ≤ 2 * ((p : ℝ) + 1) * (|u₀.ofLp r₀| / (4 * ((p : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_left h_le (by positivity)
          _ = |u₀.ofLp r₀| / 2 := by field_simp; norm_num
      have h_pos : 0 < |u₀.ofLp r₀| := abs_pos.mpr hr₀
      linarith
    linarith [hAinv_diff ▸ hd1]
  rw [hzero] at hP_pos
  exact lt_irrefl 0 hP_pos

end SimplexCounterexample

end Papers.arxiv_2508_02412
