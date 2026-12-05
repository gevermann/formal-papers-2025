module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jerry Liu, Yasa Baig, Denise Hui Jean Lee, Rajat Vadiraj Dwaraknath, Atri Rudra, and Chris Ré,
"BWLer: Barycentric Weight Layer Elucidates a Precision-Conditioning Tradeoff for PINNs",
arXiv:2506.23024 (v1), https://arxiv.org/abs/2506.23024v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.NumericalAnalysis.Approximation.LeastSquares
public import Papers.arxiv_2506_23024.Spectral
public import Papers.arxiv_2506_23024.SpectralConvergence
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.PopulationSampling.Finite

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef

/-!
# Interpolation Gram Matrices, Concentration, and BWLer Convergence

Formalizes Section 4.2 and Appendix D.1 of `arXiv:2506.23024v1` (Definition D.1,
Definition D.2, repaired Lemma D.3, repaired Theorem D.4, Theorem 4.1, repaired Corollary D.5),
plus concrete `N = 2` non-degenerate joint-satisfiability witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2506_23024

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator Polynomial RealInnerProductSpace

/-! ### Section 1: Interpolation Matrix and Empirical Gram Matrix -/

section InterpAndGram

/-- Feature vector `(ℓ_0(x), ..., ℓ_N(x))` of CGL Lagrange basis functions at `x : ℝ`. -/
noncomputable def interpRow (N : ℕ) (x : ℝ) : Fin (N + 1) → ℝ := fun j ↦ barycentricBasis N j x

theorem interpRow_def (N : ℕ) (x : ℝ) : interpRow N x = fun j ↦ barycentricBasis N j x := rfl

@[simp, grind =]
theorem interpRow_apply (N : ℕ) (x : ℝ) (j : Fin (N + 1)) :
    interpRow N x j = barycentricBasis N j x := rfl

/-- Continuity of each CGL barycentric basis function `barycentricBasis N j` on `ℝ`. -/
theorem continuous_barycentricBasis (N : ℕ) (j : Fin (N + 1)) :
    Continuous (barycentricBasis N j) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · obtain rfl : j = 0 := Fin.eq_zero j
    rw [show barycentricBasis 0 0 = fun _ ↦ (1 : ℝ) from
      _root_.funext fun x ↦ by simpa using barycentricBasis_sum_eq_one 0 x]; exact continuous_const
  · rw [show barycentricBasis N j = fun x ↦ (Lagrange.basis Finset.univ (cglNode N) j).eval x
      from _root_.funext (barycentricBasis_eq_eval_basis hN j)]; exact Polynomial.continuous _

/-- Continuity of `interpRow N : ℝ → Fin (N + 1) → ℝ`. -/
theorem continuous_interpRow (N : ℕ) : Continuous (interpRow N) :=
  continuous_pi fun j ↦ continuous_barycentricBasis N j

/-- Interpolation matrix `L ∈ ℝ^{M × (N+1)}` with entries `L_{i,j} = ℓ_j(x̃_i)`. -/
noncomputable def interpMatrix (N M : ℕ) (xTilde : Fin M → ℝ) :
    Matrix (Fin M) (Fin (N + 1)) ℝ := Matrix.of fun i j ↦ barycentricBasis N j (xTilde i)

theorem interpMatrix_def (N M : ℕ) (xTilde : Fin M → ℝ) :
    interpMatrix N M xTilde = Matrix.of fun i j ↦ barycentricBasis N j (xTilde i) := rfl

@[simp, grind =]
theorem interpMatrix_apply (N M : ℕ) (xTilde : Fin M → ℝ) (i : Fin M) (j : Fin (N + 1)) :
    interpMatrix N M xTilde i j = barycentricBasis N j (xTilde i) := rfl

/-- Evaluating `L *ᵥ θ` at coordinate `i` recovers `barycentricEval N θ (x̃_i)`. -/
theorem interpMatrix_mulVec_eq_barycentricEval (N M : ℕ) (xTilde : Fin M → ℝ)
    (θ : Fin (N + 1) → ℝ) (i : Fin M) :
    (interpMatrix N M xTilde *ᵥ θ) i = barycentricEval N θ (xTilde i) := by
  simp only [Matrix.mulVec, dotProduct, interpMatrix_apply, barycentricEval_eq_sum]

/-- Empirical value Gram matrix `G^M_emp = (1 / M) Lᵀ L`. -/
noncomputable def empiricalGram (N M : ℕ) (xTilde : Fin M → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (1 / (M : ℝ)) • ((interpMatrix N M xTilde)ᵀ * interpMatrix N M xTilde)

theorem empiricalGram_def (N M : ℕ) (xTilde : Fin M → ℝ) :
    empiricalGram N M xTilde =
      (1 / (M : ℝ)) • ((interpMatrix N M xTilde)ᵀ * interpMatrix N M xTilde) := rfl

theorem empiricalGram_apply (N M : ℕ) (xTilde : Fin M → ℝ) (j k : Fin (N + 1)) :
    empiricalGram N M xTilde j k = (1 / (M : ℝ)) *
      ∑ i : Fin M, barycentricBasis N j (xTilde i) * barycentricBasis N k (xTilde i) := by
  simp [empiricalGram_def, Matrix.mul_apply]

/-- Symmetry of `empiricalGram N M xTilde`. -/
theorem empiricalGram_isSymm (N M : ℕ) (xTilde : Fin M → ℝ) :
    (empiricalGram N M xTilde).IsSymm := by
  rw [empiricalGram_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- Positive semidefiniteness of `empiricalGram N M xTilde`. -/
theorem empiricalGram_posSemidef (N M : ℕ) (xTilde : Fin M → ℝ) :
    (empiricalGram N M xTilde).PosSemidef := by
  rw [empiricalGram_def]
  have h := Matrix.posSemidef_conjTranspose_mul_self (interpMatrix N M xTilde)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h; exact h.smul (by positivity)

/-- Bridge identifying `empiricalGram` with `Matrix.sampleCovariance` of `Lᵀ`. -/
theorem empiricalGram_eq_sampleCovariance (N M : ℕ) (xTilde : Fin M → ℝ) :
    empiricalGram N M xTilde = Matrix.sampleCovariance (interpMatrix N M xTilde)ᵀ := by
  rw [empiricalGram_def, Matrix.sampleCovariance_def, Fintype.card_fin,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]

/-- Bridge identifying `empiricalGram` with `TauCeti.sampleSecondMoment` of the rows. -/
theorem empiricalGram_eq_sampleSecondMoment (N M : ℕ) (xTilde : Fin M → ℝ) :
    empiricalGram N M xTilde = TauCeti.sampleSecondMoment (fun i ↦ interpRow N (xTilde i)) := by
  rw [empiricalGram_eq_sampleCovariance, Matrix.sampleCovariance_eq_sampleSecondMoment]; rfl

/-- Sum-of-rank-ones representation `G^M_emp = M⁻¹ • ∑ i, vecMulVec (interpRow N (x̃_i)) ...`. -/
theorem empiricalGram_eq_inv_smul_sum_vecMulVec (N M : ℕ) (xTilde : Fin M → ℝ) :
    empiricalGram N M xTilde = (M : ℝ)⁻¹ •
      ∑ i : Fin M, Matrix.vecMulVec (interpRow N (xTilde i)) (interpRow N (xTilde i)) := by
  ext j k; simp [empiricalGram_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, one_div]

/-- For `1 ≤ M`, `empiricalGram` is positive definite iff `Lᵀ * L` is positive definite. -/
theorem empiricalGram_posDef_iff_transpose_mul_self (N : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (xTilde : Fin M → ℝ) :
    (empiricalGram N M xTilde).PosDef ↔
      ((interpMatrix N M xTilde)ᵀ * interpMatrix N M xTilde).PosDef := by
  rw [empiricalGram_def]; refine ⟨fun h ↦ ?_, fun h ↦ h.smul (by positivity)⟩
  rw [show (interpMatrix N M xTilde)ᵀ * interpMatrix N M xTilde =
      (M : ℝ) • ((1 / (M : ℝ)) • ((interpMatrix N M xTilde)ᵀ * interpMatrix N M xTilde)) by
    rw [smul_smul, one_div, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]]
  exact h.smul (Nat.cast_pos.mpr hM)

end InterpAndGram

/-! ### Section 2: Population Gram Matrix and Uniform Measure Expectation -/

section PopulationGram

/-- Population value Gram matrix `G_pop = (1 / 2) • gramMatrix (-1) 1 (barycentricBasis N)`. -/
noncomputable def populationGram (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (1 / 2 : ℝ) • MeasureTheory.gramMatrix (-1) 1 (barycentricBasis N)

theorem populationGram_def (N : ℕ) :
    populationGram N = (1 / 2 : ℝ) • MeasureTheory.gramMatrix (-1) 1 (barycentricBasis N) := rfl

theorem populationGram_apply (N : ℕ) (j k : Fin (N + 1)) :
    populationGram N j k =
      (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1, barycentricBasis N j x * barycentricBasis N k x := by
  simp [populationGram_def, MeasureTheory.gramMatrix_apply]

/-- Symmetry of `populationGram N`. -/
theorem populationGram_isSymm (N : ℕ) : (populationGram N).IsSymm := by
  rw [populationGram_def, Matrix.IsSymm, Matrix.transpose_smul,
    MeasureTheory.gramMatrix_transpose]

/-- Linear independence of the CGL barycentric basis restricted to `[-1, 1]`. -/
theorem barycentricBasis_linearIndependent_Icc (N : ℕ) :
    LinearIndependent ℝ (fun j (x : Set.Icc (-1 : ℝ) 1) ↦ barycentricBasis N j x.1) := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  simpa [barycentricBasis_node] using congrFun hc ⟨cglNode N k, cglNode_mem_Icc N k⟩

/-- Positive definiteness of `populationGram N` for every `N : ℕ`. -/
theorem populationGram_posDef (N : ℕ) : (populationGram N).PosDef := by
  rw [populationGram_def]
  exact ((MeasureTheory.posDef_gramMatrix_iff_linearIndependent (by norm_num : (-1 : ℝ) < 1)
    fun j ↦ (continuous_barycentricBasis N j).continuousOn).mpr
    (barycentricBasis_linearIndependent_Icc N)).smul (by positivity)

/-- The symmetric square root `CFC.sqrt (populationGram N)` is a unit. -/
theorem isUnit_cfcSqrt_populationGram (N : ℕ) : IsUnit (CFC.sqrt (populationGram N)) :=
  (populationGram_posDef N).isStrictlyPositive.isUnit_cfcSqrt _

/-- The uniform probability measure `(1 / 2) • volume.restrict [-1, 1]` on `ℝ`. -/
noncomputable def uniformIccMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)

theorem uniformIccMeasure_def :
    uniformIccMeasure = (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1) := rfl

/-- `uniformIccMeasure` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_uniformIccMeasure : IsProbabilityMeasure uniformIccMeasure := by
  refine ⟨?_⟩
  rw [uniformIccMeasure_def, smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc, smul_eq_mul,
    show ENNReal.ofReal (1 - (-1 : ℝ)) = 2 by norm_num, one_div]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma continuous_vecMulVec_interpRow (N : ℕ) :
    Continuous fun x ↦ Matrix.vecMulVec (interpRow N x) (interpRow N x) :=
  continuous_matrix fun j k ↦
    (continuous_barycentricBasis N j).mul (continuous_barycentricBasis N k)

private lemma integrable_vecMulVec_interpRow (N : ℕ) :
    Integrable (fun x ↦ Matrix.vecMulVec (interpRow N x) (interpRow N x)) uniformIccMeasure := by
  rw [uniformIccMeasure_def]
  exact ((continuous_vecMulVec_interpRow N).continuousOn.integrableOn_compact
    isCompact_Icc).smul_measure (by norm_num)

private lemma whitened_self_mul_eq_one {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    CFC.sqrt S⁻¹ * S * CFC.sqrt S⁻¹ = 1 := by
  let C := CFC.sqrt S; have hsq : C * C = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  let _ : Invertible C := (hS.isStrictlyPositive.isUnit_cfcSqrt S).invertible
  rw [← hS.posSemidef.inv_sqrt]
  calc C⁻¹ * S * C⁻¹ = C⁻¹ * (C * (C * C⁻¹)) := by rw [← hsq]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.inv_mul_of_invertible]

/-- Uniform expectation of `u(x) u(x)ᵀ` over `[-1, 1]` equals `populationGram N`. -/
theorem integral_vecMulVec_interpRow_uniformIcc (N : ℕ) :
    ∫ x, Matrix.vecMulVec (interpRow N x) (interpRow N x) ∂uniformIccMeasure =
      populationGram N := by
  have _ : IsProbabilityMeasure uniformIccMeasure := isProbabilityMeasure_uniformIccMeasure
  ext j k
  let proj : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M j k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hproj := (proj.integral_comp_comm (integrable_vecMulVec_interpRow N)).symm
  change (∫ x, Matrix.vecMulVec (interpRow N x) (interpRow N x) ∂uniformIccMeasure) j k =
    ∫ x, Matrix.vecMulVec (interpRow N x) (interpRow N x) j k ∂uniformIccMeasure at hproj
  rw [hproj, uniformIccMeasure_def, integral_smul_measure,
    show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num, smul_eq_mul,
    show (∫ x in Set.Icc (-1 : ℝ) 1, Matrix.vecMulVec (interpRow N x) (interpRow N x) j k) =
      ∫ x in (-1 : ℝ)..1, Matrix.vecMulVec (interpRow N x) (interpRow N x) j k by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)],
    populationGram_apply]; rfl

/-- Whitening `u(x) u(x)ᵀ` by `CFC.sqrt (populationGram N)⁻¹` yields expectation `1`. -/
theorem integral_whitened_interpRow_uniformIcc (N : ℕ) :
    ∫ x, CFC.sqrt (populationGram N)⁻¹ *
        Matrix.vecMulVec (interpRow N x) (interpRow N x) *
        CFC.sqrt (populationGram N)⁻¹ ∂uniformIccMeasure = 1 := by
  have _ : IsProbabilityMeasure uniformIccMeasure := isProbabilityMeasure_uniformIccMeasure
  let W := CFC.sqrt (populationGram N)⁻¹
  let sand : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ →L[ℝ]
      Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ W * M * W, map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul],
      map_smul' := fun _ _ ↦ by simp }
  have hcomm := sand.integral_comp_comm (integrable_vecMulVec_interpRow N)
  change ∫ x, W * _ * W ∂uniformIccMeasure = W * (∫ x, _ ∂uniformIccMeasure) * W at hcomm
  rw [hcomm, integral_vecMulVec_interpRow_uniformIcc N]
  exact whitened_self_mul_eq_one (populationGram_posDef N)

end PopulationGram

/-! ### Section 3: Condition Number and Whitened Loewner Stability -/

section ConditionAndLoewner

/-- Squared spectral condition number `κ²(G) = λ_max(G) / λ_min(G)` for square `G`. -/
noncomputable def condNumSq {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  G.lambdaMax / G.lambdaMin

theorem condNumSq_def {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ) :
    condNumSq G = G.lambdaMax / G.lambdaMin := rfl

/-- Squared condition number `κ²(A) = condNumSq (Aᵀ * A)` for rectangular `A`. -/
noncomputable def matCondSq {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) : ℝ := condNumSq (Aᵀ * A)

theorem matCondSq_def {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) :
    matCondSq A = condNumSq (Aᵀ * A) := rfl

/-- Scaling `G^M_emp = (1 / M) • (Lᵀ L)` preserves the squared condition number for `1 ≤ M`. -/
theorem matCondSq_eq_condNumSq_empiricalGram (N : ℕ) {M : ℕ} (hM : 1 ≤ M)
    (xTilde : Fin M → ℝ) :
    matCondSq (interpMatrix N M xTilde) = condNumSq (empiricalGram N M xTilde) := by
  have hc : (0 : ℝ) < 1 / (M : ℝ) := by positivity
  have hsym : ((interpMatrix N M xTilde)ᵀ * interpMatrix N M xTilde).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [condNumSq_def, empiricalGram_def, hsym.lambdaMax_smul hc.le, hsym.lambdaMin_smul hc.le,
    mul_div_mul_left _ _ hc.ne', ← condNumSq_def, ← matCondSq_def]

/-- For `1 ≤ p` and positive-definite `G`, `0 < G.lambdaMin` and `1 ≤ condNumSq G`. -/
theorem one_le_condNumSq_of_posDef {p : ℕ} (hp : 1 ≤ p) {G : Matrix (Fin p) (Fin p) ℝ}
    (hG : G.PosDef) : 0 < G.lambdaMin ∧ 1 ≤ condNumSq G := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, hi⟩ := hG.isHermitian.exists_eigenvalues_eq_lambdaMin
  have hmin : 0 < G.lambdaMin := hi ▸ hG.eigenvalues_pos i
  exact ⟨hmin, (one_le_div hmin).mpr
    (Matrix.isHermitian_iff_isSymm.mp hG.isHermitian).lambdaMin_le_lambdaMax⟩

/-- A symmetric matrix bounded below by `(1 - ε) • S` (`S > 0`, `ε < 1`) is positive definite. -/
theorem posDef_of_loewner_sandwich {p : ℕ} {S G : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hG : G.IsSymm) {ε : ℝ} (hε : ε < 1) (hlo : (1 - ε) • S ≤ G) :
    G.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hG)
    fun x hx ↦ ?_
  have hq := (Matrix.le_iff.mp hlo).re_dotProduct_nonneg x; have hs := hS.dotProduct_mulVec_pos hx
  simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at hq hs ⊢
  linarith [mul_pos (sub_pos.mpr hε) hs]

/-- Two-sided Loewner sandwich `(1 - ε) • S ≤ G ≤ (1 + ε) • S` preserves positive definiteness
and bounds `condNumSq G ≤ ((1 + ε) / (1 - ε)) * condNumSq S`. -/
theorem kappaSq_le_of_loewner_sandwich {p : ℕ} (hp : 1 ≤ p) {S G : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hG : G.IsSymm) {ε : ℝ} (_hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hlo : (1 - ε) • S ≤ G) (hhi : G ≤ (1 + ε) • S) :
    G.PosDef ∧ (1 - ε) * S.lambdaMin ≤ G.lambdaMin ∧
      condNumSq G ≤ ((1 + ε) / (1 - ε)) * condNumSq S := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  have hGp := posDef_of_loewner_sandwich hS hG hε1 hlo
  have hSs := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1; have h1p : 0 < 1 + ε := by linarith
  have hGmax : G.lambdaMax ≤ (1 + ε) * S.lambdaMax := by
    rw [hG.lambdaMax_le_iff_le_smul_one]; refine hhi.trans ?_
    rw [Matrix.le_iff, mul_smul, ← smul_sub]
    exact (Matrix.le_iff.mp ((hSs.lambdaMax_le_iff_le_smul_one _).mp le_rfl)).smul h1p.le
  have hGmin : (1 - ε) * S.lambdaMin ≤ G.lambdaMin := by
    rw [hG.le_lambdaMin_iff_smul_one_le]
    refine (?_ : ((1 - ε) * S.lambdaMin) • 1 ≤ (1 - ε) • S).trans hlo
    rw [Matrix.le_iff, mul_smul, ← smul_sub]
    exact (Matrix.le_iff.mp ((hSs.le_lambdaMin_iff_smul_one_le _).mp le_rfl)).smul h1ε.le
  refine ⟨hGp, hGmin, ?_⟩; rw [condNumSq_def, condNumSq_def, div_mul_div_comm]
  exact div_le_div₀ (mul_nonneg h1p.le hS.posSemidef.lambdaMax_nonneg) hGmax
    (mul_pos h1ε (one_le_condNumSq_of_posDef hp hS).1) hGmin

/-- Inverse Loewner sandwich for `(1 - ε) • S ≤ G ≤ (1 + ε) • S`. -/
theorem inv_loewner_sandwich {p : ℕ} {S G : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hG : G.IsSymm) {ε : ℝ} (_hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hlo : (1 - ε) • S ≤ G) (hhi : G ≤ (1 + ε) • S) :
    (1 + ε)⁻¹ • S⁻¹ ≤ G⁻¹ ∧ G⁻¹ ≤ (1 - ε)⁻¹ • S⁻¹ := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1; have h1p : 0 < 1 + ε := by linarith
  have hGp := posDef_of_loewner_sandwich hS hG hε1 hlo
  have hinv (c : ℝ) (hc : 0 < c) : (c • S)⁻¹ = c⁻¹ • S⁻¹ := by
    let _ : Invertible S := hS.isUnit.invertible; let _ : Invertible c := invertibleOfNonzero hc.ne'
    exact Matrix.inv_smul S c ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit)
  exact ⟨hinv (1 + ε) h1p ▸ hGp.inv_le_inv hhi, hinv (1 - ε) h1ε ▸ (hS.smul h1ε).inv_le_inv hlo⟩

private lemma loewner_congr_symm {p : ℕ} {A B C : Matrix (Fin p) (Fin p) ℝ}
    (hC : C.IsSymm) (hab : A ≤ B) : C * A * C ≤ C * B * C := by
  rw [Matrix.le_iff] at hab ⊢
  rw [show C * B * C - C * A * C = Cᴴ * (B - A) * C by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hC.eq, ← Matrix.sub_mul, ← Matrix.mul_sub]]
  exact hab.conjTranspose_mul_mul_same C

/-- Whitened spectral norm bound `‖CFC.sqrt S⁻¹ * G * CFC.sqrt S⁻¹ - 1‖ ≤ ε` implies the
two-sided Loewner sandwich `(1 - ε) • S ≤ G ∧ G ≤ (1 + ε) • S`. -/
theorem loewner_sandwich_of_whitened_norm_le {p : ℕ} (hp : 1 ≤ p) {S G : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hG : G.IsSymm) {ε : ℝ}
    (hnorm : ‖CFC.sqrt S⁻¹ * G * CFC.sqrt S⁻¹ - 1‖ ≤ ε) :
    (1 - ε) • S ≤ G ∧ G ≤ (1 + ε) • S := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩; let C := CFC.sqrt S
  have hC_symm : C.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian
  have hW_eq : CFC.sqrt S⁻¹ = C⁻¹ := hS.posSemidef.inv_sqrt.symm
  have hW_symm : (CFC.sqrt S⁻¹).IsSymm := hW_eq.symm ▸ hC_symm.inv
  have hX_symm : (CFC.sqrt S⁻¹ * G * CFC.sqrt S⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hW_symm.eq, hG.eq,
      Matrix.mul_assoc]
  obtain ⟨hlo, hhi⟩ := (hX_symm.norm_sub_one_le_iff_loewner ε).mp hnorm
  let _ : Invertible C := (hS.isStrictlyPositive.isUnit_cfcSqrt S).invertible
  have hC1 : C * (1 : Matrix (Fin p) (Fin p) ℝ) * C = S := by
    rw [Matrix.mul_one]; exact CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hCX : C * (CFC.sqrt S⁻¹ * G * CFC.sqrt S⁻¹) * C = G := by
    rw [hW_eq]; simp only [Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
  exact ⟨by have hc := loewner_congr_symm hC_symm hlo; rwa [Matrix.mul_smul, Matrix.smul_mul,
      hC1, hCX] at hc,
    by have hc := loewner_congr_symm hC_symm hhi; rwa [Matrix.mul_smul, Matrix.smul_mul,
      hC1, hCX] at hc⟩

/-- Additive norm bound `‖G - S‖ ≤ ε * S.lambdaMin` implies the two-sided Loewner sandwich
`(1 - ε) • S ≤ G ∧ G ≤ (1 + ε) • S`. -/
theorem loewner_sandwich_of_norm_sub_le {p : ℕ} (hp : 1 ≤ p) {S G : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosDef) (hG : G.IsSymm) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hnorm : ‖G - S‖ ≤ ε * S.lambdaMin) : (1 - ε) • S ≤ G ∧ G ≤ (1 + ε) • S := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  have hSs := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hGS : (G - S).IsSymm := hG.sub hSs
  obtain ⟨hpos, hneg⟩ := (hGS.norm_le_iff_lambdaMax_le _).mp hnorm
  rw [hGS.lambdaMax_le_iff_le_smul_one] at hpos; rw [hGS.neg.lambdaMax_le_iff_le_smul_one] at hneg
  have hεS : (ε * S.lambdaMin) • (1 : Matrix (Fin p) (Fin p) ℝ) ≤ ε • S := by
    rw [Matrix.le_iff, mul_smul, ← smul_sub]
    exact (Matrix.le_iff.mp ((hSs.le_lambdaMin_iff_smul_one_le _).mp le_rfl)).smul hε0
  refine ⟨?_, ?_⟩
  · have hsub := (show S - G ≤ (ε * S.lambdaMin) • 1 by
      rw [Matrix.le_iff] at hneg ⊢; convert hneg using 1; module).trans hεS
    rw [Matrix.le_iff] at hsub ⊢; convert hsub using 1; module
  · have hsub := hpos.trans hεS; rw [Matrix.le_iff] at hsub ⊢; convert hsub using 1; module

end ConditionAndLoewner

/-! ### Section 4: Empirical Gram Concentration (Lemma D.3 Repaired) -/

section GramConcentration

/-- On `[-1, 1]`, the Lebesgue function is bounded by `lebesgueConstant N`. -/
theorem lebesgueFunction_le_lebesgueConstant (N : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    lebesgueFunction N x ≤ lebesgueConstant N := by
  rw [lebesgueConstant_def]
  exact le_csSup (isCompact_Icc.image (continuous_finsetSum _ fun j _ ↦
    (continuous_barycentricBasis N j).abs)).bddAbove ⟨x, hx, rfl⟩

private lemma lebesgueConstant_pos (N : ℕ) : 0 < lebesgueConstant N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hb : barycentricBasis 0 0 0 = 1 := by simpa using barycentricBasis_sum_eq_one 0 0
    have h0 : lebesgueFunction 0 0 = 1 := by simp [lebesgueFunction_def, hb]
    linarith [h0 ▸ lebesgueFunction_le_lebesgueConstant 0 ⟨by norm_num, by norm_num⟩]
  · exact zero_lt_one.trans_le (one_le_lebesgueConstant hN)

private lemma lebesgueConstant_le_mul_log {N : ℕ} (hN : 1 ≤ N) :
    lebesgueConstant N ≤ 25 * Real.log (N + 1) := by
  have h1 := lebesgueConstant_le_log hN; have hpi := Real.pi_lt_four
  have hlogN : Real.log N ≤ Real.log (N + 1) := Real.log_le_log (Nat.cast_pos.mpr hN) (by linarith)
  have hlogN1 : (69 / 100 : ℝ) < Real.log (N + 1) :=
    (by linarith [Real.log_two_gt_d9] : (69 / 100 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log (by norm_num) (by norm_cast; omega))
  nlinarith

/-- Row Euclidean norm-squared bounds on `[-1, 1]`: `‖u(x)‖₂² ≤ Λ_N² ≤ (N + 1) Λ_N²`. -/
theorem norm_sq_interpRow_le (N : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖WithLp.toLp 2 (interpRow N x)‖ ^ 2 ≤ (lebesgueConstant N) ^ 2 ∧
      ‖WithLp.toLp 2 (interpRow N x)‖ ^ 2 ≤ (N + 1 : ℝ) * (lebesgueConstant N) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsq_le : ∑ j : Fin (N + 1), (interpRow N x j) ^ 2 ≤ (lebesgueFunction N x) ^ 2 := by
    rw [lebesgueFunction_def, sq, Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [interpRow_apply, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun k : Fin (N + 1) ↦ |barycentricBasis N k x|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)) (abs_nonneg _)
  have h1 := hsq_le.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (lebesgueFunction_le_lebesgueConstant N hx) 2)
  exact ⟨h1, h1.trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_cast; omega))⟩

/-- Logarithmic row-norm bound for `1 ≤ N` and `x ∈ [-1, 1]`. -/
theorem norm_sq_interpRow_le_log {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖WithLp.toLp 2 (interpRow N x)‖ ^ 2 ≤
      (N + 1 : ℝ) * (2 * Real.pi + 6 + 3 * Real.log N) ^ 2 :=
  (norm_sq_interpRow_le N hx).2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (one_le_lebesgueConstant hN))
      (lebesgueConstant_le_log hN) 2) (by positivity))

/-- Euclidean operator norm of a symmetric rank-one matrix `u uᵀ` is at most `‖u‖₂²`. -/
theorem l2_opNorm_vecMulVec_self_le {p : ℕ} (u : Fin p → ℝ) :
    ‖Matrix.vecMulVec u u‖ ≤ ‖WithLp.toLp 2 u‖ ^ 2 := by
  have hpsd : (Matrix.vecMulVec u u).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u
  rw [← hpsd.lambdaMax_eq_norm]; by_cases hp : Nonempty (Fin p)
  · obtain ⟨i, hi⟩ := hpsd.isHermitian.exists_eigenvalues_eq_lambdaMax
    refine hi ▸ (hpsd.isHermitian.trace_eq_sum_eigenvalues ▸ Finset.single_le_sum
      (fun j _ ↦ hpsd.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq ?_
    rw [Matrix.trace_vecMulVec, dotProduct, EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ (sq (u j)).symm
  · have : IsEmpty (Fin p) := not_nonempty_iff.mp hp; simp

private lemma posSemidef_rankOne_sq_le {p : ℕ} (u : Fin p → ℝ) {R : ℝ}
    (hu : ‖WithLp.toLp 2 u‖ ^ 2 ≤ R) :
    (Matrix.vecMulVec u u) ^ 2 ≤ R • Matrix.vecMulVec u u := by
  have hpsd : (Matrix.vecMulVec u u).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u
  have hsq : (Matrix.vecMulVec u u) ^ 2 = ‖WithLp.toLp 2 u‖ ^ 2 • Matrix.vecMulVec u u := by
    rw [sq, EuclideanSpace.real_norm_sq_eq]; ext i k
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq, Matrix.le_iff, ← sub_smul]; exact hpsd.smul (sub_nonneg.mpr hu)

/-- **Additive Matrix Bernstein without-replacement bound** (Lemma D.3
repaired): tail probability of `‖G^M_emp - G^n_pop‖ ≥ ε` under uniform without-replacement draws
from a finite population `pop : Fin n → ℝ` in `[-1, 1]`. -/
theorem empiricalGram_withoutReplacement_bernstein_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N M n : ℕ} (hM : 1 ≤ M)
    (e : Fin M ↪ Fin n) (pop : Fin n → ℝ) (hpop : ∀ j : Fin n, pop j ∈ Set.Icc (-1 : ℝ) 1)
    {π : Ω → Equiv.Perm (Fin n)} (hπ : IsUniformFintype π μ) {ε : ℝ} (hε : 0 < ε) :
    let Gpop := empiricalGram N n pop; let R := (lebesgueConstant N) ^ 2
    let V := (R / (M : ℝ)) • Gpop
    μ.real {ω | ε ≤ ‖empiricalGram N M (fun i ↦ pop (π ω (e i))) - Gpop‖} ≤
      4 * V.intrinsicDim * Real.exp (-(ε ^ 2 / 2) / (‖V‖ + (R / (M : ℝ)) * ε / 3)) ∧
        V.PosSemidef ∧ V.intrinsicDim ≤ (N + 1 : ℝ) ∧ ‖V‖ ≤ R ^ 2 / (M : ℝ) := by
  have hn : 1 ≤ n := hM.trans (by simpa using Fintype.card_le_of_injective e e.injective)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let A : Fin n → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    fun j ↦ Matrix.vecMulVec (interpRow N (pop j)) (interpRow N (pop j))
  let Gpop := empiricalGram N n pop; let R := (lebesgueConstant N) ^ 2
  let V := (R / (M : ℝ)) • Gpop
  have hA_psd : ∀ j, (A j).PosSemidef := fun j ↦ by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (interpRow N (pop j))
  have hA_norm : ∀ j, ‖A j‖ ≤ R := fun j ↦
    (l2_opNorm_vecMulVec_self_le _).trans (norm_sq_interpRow_le N (hpop j)).1
  have hG_psd := empiricalGram_posSemidef N n pop; have hG_symm := empiricalGram_isSymm N n pop
  have hA_symm : ∀ j, (A j).IsSymm := fun j ↦
    Matrix.isHermitian_iff_isSymm.mp (hA_psd j).isHermitian
  have hG_norm : ‖Gpop‖ ≤ R := by
    rw [show Gpop = (n : ℝ)⁻¹ • ∑ j : Fin n, A j from
      empiricalGram_eq_inv_smul_sum_vecMulVec N n pop,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnpos.le)]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      hA_norm j)) (by positivity)).trans_eq (by simp [hnpos.ne'])
  have hsumA : ∑ j : Fin n, A j = (n : ℝ) • Gpop := by
    rw [show Gpop = (n : ℝ)⁻¹ • ∑ j : Fin n, A j from
      empiricalGram_eq_inv_smul_sum_vecMulVec N n pop,
      smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul]
  let X : Fin n → Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun j ↦ (M : ℝ)⁻¹ • (A j - Gpop)
  have hX_sum : ∑ j : Fin n, X j = 0 := by
    simp only [X, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_smul_eq_nsmul, hsumA, sub_self, smul_zero]
  have hX_bdd : ∀ j, ‖X j‖ ≤ R / (M : ℝ) := fun j ↦ by
    have hAG := (hA_symm j).sub hG_symm
    have h1 : A j - Gpop ≤ A j := by rw [Matrix.le_iff, sub_sub_cancel]; exact hG_psd
    have h2 : -(A j - Gpop) ≤ Gpop := by rw [Matrix.le_iff, neg_sub, sub_sub_cancel]; exact hA_psd j
    rw [show X j = (M : ℝ)⁻¹ • (A j - Gpop) from rfl, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((hAG.norm_le_iff_lambdaMax_le _).mpr
      ⟨(hAG.lambdaMax_le_iff_le_smul_one _).mpr (h1.trans
        (((hA_symm j).lambdaMax_le_iff_le_smul_one _).mp
          ((hA_psd j).lambdaMax_eq_norm ▸ hA_norm j))),
       (hAG.neg.lambdaMax_le_iff_le_smul_one _).mpr (h2.trans
        ((hG_symm.lambdaMax_le_iff_le_smul_one _).mp (hG_psd.lambdaMax_eq_norm ▸ hG_norm)))⟩)
      (inv_nonneg.mpr hMpos.le)
  have hV_psd : V.PosSemidef := hG_psd.smul (by positivity)
  have hV_le : ((M : ℝ) / (n : ℝ)) • ∑ j : Fin n, (X j) ^ 2 ≤ V := by
    have hsq_id :
        ∑ j : Fin n, (A j - Gpop) ^ 2 = (∑ j : Fin n, (A j) ^ 2) - (n : ℝ) • Gpop ^ 2 := by
      simp_rw [fun j : Fin n ↦ (by simp only [sq, Matrix.sub_mul, Matrix.mul_sub]; abel :
        (A j - Gpop) ^ 2 = (A j) ^ 2 - (A j * Gpop + Gpop * A j) + Gpop ^ 2),
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Nat.cast_smul_eq_nsmul, hsumA, Matrix.smul_mul, Matrix.mul_smul, ← sq]; module
    have hsum_le1 : ∑ j : Fin n, (A j - Gpop) ^ 2 ≤ ∑ j : Fin n, (A j) ^ 2 := by
      rw [Matrix.le_iff, hsq_id, sub_sub_cancel]
      have hG2 : (Gpop ^ 2).PosSemidef := by
        have h := Matrix.posSemidef_conjTranspose_mul_self Gpop
        rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hG_symm.eq, ← sq] at h
      exact hG2.smul hnpos.le
    have hsum_le2 : ∑ j : Fin n, (A j) ^ 2 ≤ ((n : ℝ) * R) • Gpop :=
      (Finset.sum_le_sum fun j _ ↦ posSemidef_rankOne_sq_le _
        (norm_sq_interpRow_le N (hpop j)).1).trans_eq
        (by rw [← Finset.smul_sum, hsumA, smul_smul, mul_comm])
    have hX_sq : ∀ j : Fin n, (X j) ^ 2 = ((M : ℝ)⁻¹ * (M : ℝ)⁻¹) • (A j - Gpop) ^ 2 := fun j ↦ by
      simp only [X, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    simp_rw [hX_sq, ← Finset.smul_sum, smul_smul]
    calc ((M : ℝ) / (n : ℝ) * ((M : ℝ)⁻¹ * (M : ℝ)⁻¹)) • ∑ j : Fin n, (A j - Gpop) ^ 2
        ≤ ((M : ℝ) / (n : ℝ) * ((M : ℝ)⁻¹ * (M : ℝ)⁻¹)) • (((n : ℝ) * R) • Gpop) := by
          rw [Matrix.le_iff, ← smul_sub]
          exact (Matrix.le_iff.mp (hsum_le1.trans hsum_le2)).smul (by positivity)
      _ = V := by rw [smul_smul]; congr 1; field_simp [hMpos.ne', hnpos.ne']
  have htail := Matrix.probReal_norm_sum_withoutReplacement_ge_le e hπ
    (by positivity : 0 ≤ R / (M : ℝ)) X (fun j ↦ ((hA_symm j).sub hG_symm).smul _)
    hX_sum hX_bdd hV_psd hV_le hε.le (Or.inl hε)
  have hev : ∀ ω, empiricalGram N M (fun i ↦ pop (π ω (e i))) - Gpop =
      ∑ i : Fin M, X (π ω (e i)) := fun ω ↦ by
    rw [empiricalGram_eq_inv_smul_sum_vecMulVec]
    simp only [X, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hMpos.ne', one_smul]
  simp_rw [← hev] at htail
  refine ⟨htail, hV_psd, hV_psd.intrinsicDim_le_card.trans_eq (by simp), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hG_norm (by positivity)).trans_eq (by ring)

/-- Explicit `O((N+1) log²(N+1) log((N+1)/δ) / ε²)` sample-complexity corollary of
`empiricalGram_withoutReplacement_bernstein_tail`. -/
theorem empiricalGram_withoutReplacement_bernstein_sample_complexity :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N M n : ℕ}
      (_hN : 1 ≤ N) (_hM : 1 ≤ M) (e : Fin M ↪ Fin n) (pop : Fin n → ℝ)
      (_hpop : ∀ j : Fin n, pop j ∈ Set.Icc (-1 : ℝ) 1) {π : Ω → Equiv.Perm (Fin n)}
      (_hπ : IsUniformFintype π μ) {ε δ : ℝ} (_hε0 : 0 < ε) (_hε1 : ε < 1)
      (_hδ0 : 0 < δ) (_hδ1 : δ < 1),
      C * (N + 1 : ℝ) * (Real.log (N + 1)) ^ 2 * Real.log ((N + 1 : ℝ) / δ) / ε ^ 2 ≤ (M : ℝ) →
      μ.real {ω | ε ≤ ‖empiricalGram N M (fun i ↦ pop (π ω (e i))) - empiricalGram N n pop‖} ≤
        δ := by
  refine ⟨24000000, by norm_num, ?_⟩
  intro Ω _ μ N M n hN hM e pop hpop π hπ ε δ hε0 hε1 hδ0 _ hM_ge
  obtain ⟨htail, -, hdim_le, hV_le⟩ :=
    empiricalGram_withoutReplacement_bernstein_tail hM e pop hpop hπ hε0
  set R := (lebesgueConstant N) ^ 2; set V := (R / (M : ℝ)) • empiricalGram N n pop
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hN1_ge : (2 : ℝ) ≤ (N + 1 : ℝ) := by norm_cast; omega
  have hlog_pos : 0 < Real.log (N + 1) := Real.log_pos (by linarith)
  have hR_ge : 1 ≤ R := one_le_pow₀ (one_le_lebesgueConstant hN)
  have hR_le : R ≤ 625 * (Real.log (N + 1)) ^ 2 :=
    (pow_le_pow_left₀ (lebesgueConstant_pos N).le (lebesgueConstant_le_mul_log hN) 2).trans_eq
      (by ring)
  have hlog_sq : (Real.log (N + 1)) ^ 2 ≤ 4 * (N + 1 : ℝ) := by
    have hsq : Real.log (N + 1) = (2 : ℕ) * Real.log (Real.sqrt (N + 1)) := by
      rw [← Real.log_pow, Real.sq_sqrt (by positivity)]
    have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < N + 1))
    push_cast at hsq
    exact (pow_le_pow_left₀ hlog_pos.le (by linarith : Real.log (N + 1) ≤ 2 * Real.sqrt (N + 1))
      2).trans_eq (by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num)
  have hR2 : R ^ 2 ≤ 1562500 * (N + 1 : ℝ) * (Real.log (N + 1)) ^ 2 := by
    have hR_lin : R ≤ 2500 * (N + 1 : ℝ) :=
      hR_le.trans ((mul_le_mul_of_nonneg_left hlog_sq (by norm_num)).trans_eq (by ring))
    calc R ^ 2 = R * R := sq R
      _ ≤ (2500 * (N + 1 : ℝ)) * (625 * (Real.log (N + 1)) ^ 2) :=
          mul_le_mul hR_lin hR_le (by positivity) (by positivity)
      _ = 1562500 * (N + 1 : ℝ) * (Real.log (N + 1)) ^ 2 := by ring
  have hR_eps : (R / (M : ℝ)) * ε / 3 ≤ R ^ 2 / (M : ℝ) := by
    rw [show (R / (M : ℝ)) * ε / 3 = (R * ε / 3) / (M : ℝ) by ring]
    exact div_le_div_of_nonneg_right (by nlinarith) hMpos.le
  have hnonneg : 0 ≤ (N + 1 : ℝ) * (Real.log (N + 1)) ^ 2 / (M : ℝ) := by positivity
  have hdenom : ‖V‖ + (R / (M : ℝ)) * ε / 3 ≤
      4000000 * (N + 1 : ℝ) * (Real.log (N + 1)) ^ 2 / (M : ℝ) := by
    calc ‖V‖ + (R / (M : ℝ)) * ε / 3 ≤ R ^ 2 / (M : ℝ) + R ^ 2 / (M : ℝ) := add_le_add hV_le hR_eps
      _ = 2 * R ^ 2 / (M : ℝ) := by ring
      _ ≤ (2 * (1562500 * (N + 1 : ℝ) * (Real.log (N + 1)) ^ 2)) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [hR2]) hMpos.le
      _ ≤ 4000000 * (N + 1 : ℝ) * (Real.log (N + 1)) ^ 2 / (M : ℝ) :=
          div_le_div_of_nonneg_right (by nlinarith) hMpos.le
  have hden_pos : 0 < ‖V‖ + (R / (M : ℝ)) * ε / 3 := by positivity
  have hlog3 : Real.log (4 * (N + 1 : ℝ) / δ) ≤ 3 * Real.log ((N + 1 : ℝ) / δ) := by
    rw [show 3 * Real.log ((N + 1 : ℝ) / δ) = Real.log (((N + 1 : ℝ) / δ) ^ (3 : ℕ)) by
      rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    have hN2 : (2 : ℝ) ≤ (N + 1 : ℝ) / δ := by rw [le_div_iff₀ hδ0]; nlinarith
    have h4 : (4 : ℝ) ≤ ((N + 1 : ℝ) / δ) ^ 2 := by nlinarith
    calc 4 * (N + 1 : ℝ) / δ = 4 * ((N + 1 : ℝ) / δ) := by ring
      _ ≤ ((N + 1 : ℝ) / δ) ^ 2 * ((N + 1 : ℝ) / δ) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = ((N + 1 : ℝ) / δ) ^ (3 : ℕ) := by ring
  have hM_mul : 24000000 * (N + 1 : ℝ) * (Real.log (N + 1)) ^ 2 *
      Real.log ((N + 1 : ℝ) / δ) ≤ (M : ℝ) * ε ^ 2 := by
    rwa [div_le_iff₀ (sq_pos_of_pos hε0)] at hM_ge
  have hexp_ge : 3 * Real.log ((N + 1 : ℝ) / δ) ≤
      (ε ^ 2 / 2) / (4000000 * (N + 1 : ℝ) * (Real.log (N + 1)) ^ 2 / (M : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    calc 3 * Real.log ((N + 1 : ℝ) / δ) *
          (4000000 * (N + 1 : ℝ) * (Real.log (N + 1)) ^ 2 / (M : ℝ))
        = (12000000 * (N + 1 : ℝ) * (Real.log (N + 1)) ^ 2 *
            Real.log ((N + 1 : ℝ) / δ)) / (M : ℝ) := by ring
      _ ≤ ((M : ℝ) * (ε ^ 2 / 2)) / (M : ℝ) := div_le_div_of_nonneg_right (by linarith) hMpos.le
      _ = ε ^ 2 / 2 := mul_div_cancel_left₀ _ hMpos.ne'
  have hexp_le : Real.exp (-(ε ^ 2 / 2) / (‖V‖ + (R / (M : ℝ)) * ε / 3)) ≤
      δ / (4 * (N + 1 : ℝ)) := by
    rw [neg_div, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div,
      ← Real.exp_log (by positivity : 0 < 4 * (N + 1 : ℝ) / δ)]
    exact Real.exp_le_exp.mpr (hlog3.trans (hexp_ge.trans
      (div_le_div_of_nonneg_left (by positivity) hden_pos hdenom)))
  calc μ.real {ω | ε ≤ ‖empiricalGram N M (fun i ↦ pop (π ω (e i))) - empiricalGram N n pop‖}
      ≤ 4 * V.intrinsicDim * Real.exp (-(ε ^ 2 / 2) / (‖V‖ + (R / (M : ℝ)) * ε / 3)) := htail
    _ ≤ (4 * (N + 1 : ℝ)) * (δ / (4 * (N + 1 : ℝ))) :=
        mul_le_mul (by linarith) hexp_le (Real.exp_nonneg _) (by positivity)
    _ = δ := by field_simp

/-- Whitened rank-one outer product `CFC.sqrt S⁻¹ * (u(x) u(x)ᵀ) * CFC.sqrt S⁻¹`. -/
noncomputable def whitenedRankOne (N : ℕ) (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (x : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  CFC.sqrt S⁻¹ * Matrix.vecMulVec (interpRow N x) (interpRow N x) * CFC.sqrt S⁻¹

theorem whitenedRankOne_def (N : ℕ) (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (x : ℝ) :
    whitenedRankOne N S x =
      CFC.sqrt S⁻¹ * Matrix.vecMulVec (interpRow N x) (interpRow N x) * CFC.sqrt S⁻¹ := rfl

private lemma continuous_whitenedRankOne (N : ℕ) (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    Continuous (whitenedRankOne N S) :=
  (continuous_const.mul (continuous_vecMulVec_interpRow N)).mul continuous_const

theorem whitenedRankOne_posSemidef (N : ℕ) (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (x : ℝ) :
    (whitenedRankOne N S x).PosSemidef := by
  have hA : (Matrix.vecMulVec (interpRow N x) (interpRow N x)).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (interpRow N x)
  have hW : (CFC.sqrt S⁻¹).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S⁻¹)).isHermitian
  rw [whitenedRankOne_def]; nth_rewrite 1 [← hW.eq]; exact hA.conjTranspose_mul_mul_same _

/-- Operator norm bound `‖whitenedRankOne N S x‖ ≤ S.lambdaMin⁻¹ * (lebesgueConstant N) ^ 2`
for `S.PosDef` and `x ∈ [-1, 1]`. -/
theorem l2_opNorm_whitenedRankOne_le (N : ℕ) {S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hS : S.PosDef) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    ‖whitenedRankOne N S x‖ ≤ S.lambdaMin⁻¹ * (lebesgueConstant N) ^ 2 := by
  let W := CFC.sqrt S⁻¹
  have hW_herm : W.IsHermitian := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S⁻¹)).isHermitian
  have hW_norm_sq : ‖W‖ * ‖W‖ = ‖S⁻¹‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self W, hW_herm.eq,
      CFC.sqrt_mul_sqrt_self S⁻¹ hS.inv.posSemidef.nonneg]
  have hSmin_pos := (one_le_condNumSq_of_posDef (Nat.succ_pos N) hS).1
  have hSinv_norm : ‖S⁻¹‖ ≤ S.lambdaMin⁻¹ := by
    rw [← hS.inv.posSemidef.lambdaMax_eq_norm,
      (Matrix.isHermitian_iff_isSymm.mp hS.inv.isHermitian).lambdaMax_le_iff_le_smul_one]
    have hmin : S.lambdaMin • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) ≤ S :=
      ((Matrix.isHermitian_iff_isSymm.mp hS.isHermitian).le_lambdaMin_iff_smul_one_le _).mp le_rfl
    have heq : (S.lambdaMin • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ))⁻¹ =
        S.lambdaMin⁻¹ • 1 := by
      let _ : Invertible S.lambdaMin := invertibleOfNonzero hSmin_pos.ne'
      simpa using Matrix.inv_smul (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) S.lambdaMin (by simp)
    exact heq ▸ (Matrix.PosDef.one.smul hSmin_pos).inv_le_inv hmin
  calc ‖whitenedRankOne N S x‖
      ≤ ‖W * Matrix.vecMulVec (interpRow N x) (interpRow N x)‖ * ‖W‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖W‖ * ‖Matrix.vecMulVec (interpRow N x) (interpRow N x)‖) * ‖W‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖S⁻¹‖ * ‖Matrix.vecMulVec (interpRow N x) (interpRow N x)‖ := by
        rw [mul_assoc, mul_comm _ ‖W‖, ← mul_assoc, hW_norm_sq]
    _ ≤ S.lambdaMin⁻¹ * (lebesgueConstant N) ^ 2 :=
        mul_le_mul hSinv_norm ((l2_opNorm_vecMulVec_self_le _).trans
          (norm_sq_interpRow_le N hx).1) (norm_nonneg _) (inv_nonneg.mpr hSmin_pos.le)

/-- Average of `whitenedRankOne` equals the whitened `empiricalGram`. -/
theorem avg_whitenedRankOne_eq (N M : ℕ) (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (xTilde : Fin M → ℝ) :
    (M : ℝ)⁻¹ • ∑ i : Fin M, whitenedRankOne N S (xTilde i) =
      CFC.sqrt S⁻¹ * empiricalGram N M xTilde * CFC.sqrt S⁻¹ := by
  rw [empiricalGram_eq_inv_smul_sum_vecMulVec, Matrix.mul_smul, Matrix.smul_mul]
  congr 1; simp only [whitenedRankOne_def, Finset.mul_sum, Finset.sum_mul]

/-- Quadratic lower bound `ε ^ 2 / 3 ≤ Matrix.chernoffUpperRate ε` for `0 ≤ ε ≤ 1`. -/
theorem chernoffUpperRate_ge_sq_div_three {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ε ^ 2 / 3 ≤ Matrix.chernoffUpperRate ε := by
  rw [Matrix.chernoffUpperRate_eq_bennettRate]
  exact (div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity) (by linarith)).trans
    (ProbabilityTheory.bernstein_rate_le_bennettRate hε0)

private lemma isClosed_posSemidef {p : ℕ} :
    IsClosed {A : Matrix (Fin p) (Fin p) ℝ | A.PosSemidef} := by
  rw [show {A : Matrix (Fin p) (Fin p) ℝ | A.PosSemidef} =
      {A : Matrix (Fin p) (Fin p) ℝ | A.IsHermitian} ∩
        ⋂ v : Fin p → ℝ, {A : Matrix (Fin p) (Fin p) ℝ | 0 ≤ star v ⬝ᵥ A *ᵥ v} by
    ext A; simp [Matrix.posSemidef_iff_dotProduct_mulVec]]
  refine (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
    (isClosed_iInter fun v ↦ ?_)
  let φ : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ v ⬝ᵥ A *ᵥ v
      map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  simpa [φ] using isClosed_le continuous_const φ.toContinuousLinearMap.continuous

private lemma measurableSet_loewner_sandwich (N M : ℕ)
    (S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (ε : ℝ) :
    MeasurableSet {ω : Fin M → ℝ | (1 - ε) • S ≤ empiricalGram N M ω ∧
      empiricalGram N M ω ≤ (1 + ε) • S} := by
  have hcont : Continuous (empiricalGram N M) := continuous_matrix fun j k ↦ by
    simp only [empiricalGram_apply]
    exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      ((continuous_barycentricBasis N j).comp (continuous_apply i)).mul
        ((continuous_barycentricBasis N k).comp (continuous_apply i)))
  exact ((isClosed_posSemidef.preimage (continuous_id.sub continuous_const)).inter
    (isClosed_posSemidef.preimage (continuous_const.sub continuous_id))).measurableSet.preimage
    hcont.measurable

/-- **Repaired Multiplicative Matrix Chernoff bound for independent isotropic draws**. -/
theorem empiricalGram_chernoff_loewner_of_indep
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N M : ℕ} (hM : 1 ≤ M) {S : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hS : S.PosDef)
    {X_pts : Fin M → Ω → ℝ} (hX_ind : iIndepFun X_pts μ)
    (hX_meas : ∀ i, AEMeasurable (X_pts i) μ) {K : ℝ} (hK : 0 < K)
    (hX_bdd : ∀ i, ∀ᵐ ω ∂μ, ‖whitenedRankOne N S (X_pts i ω)‖ ≤ K)
    (hX_mean : ∀ i, ∫ ω, whitenedRankOne N S (X_pts i ω) ∂μ = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    1 - 2 * ((N + 1 : ℕ) : ℝ) * Real.exp (-(M : ℝ) * Matrix.chernoffUpperRate ε / K) ≤
      μ.real {ω | (1 - ε) • S ≤ empiricalGram N M (fun i ↦ X_pts i ω) ∧
        empiricalGram N M (fun i ↦ X_pts i ω) ≤ (1 + ε) • S ∧
        condNumSq (empiricalGram N M (fun i ↦ X_pts i ω)) ≤
          ((1 + ε) / (1 - ε)) * condNumSq S} := by
  have hW_cont := continuous_whitenedRankOne N S
  have hcher := Matrix.matrix_chernoff_loewner_avg (d := Fin (N + 1)) hM
    (hX_ind.comp (fun _ ↦ whitenedRankOne N S) fun _ ↦ hW_cont.measurable)
    (fun i ↦ hW_cont.measurable.comp_aemeasurable (hX_meas i))
    (fun i ↦ Filter.Eventually.of_forall fun ω ↦ whitenedRankOne_posSemidef N S (X_pts i ω))
    hK hX_bdd hX_mean hε0 hε1
  rw [Fintype.card_fin] at hcher; refine hcher.trans (measureReal_mono fun ω ⟨hlo, hhi⟩ ↦ ?_)
  have hG_symm := empiricalGram_isSymm N M (fun i ↦ X_pts i ω)
  have havg := avg_whitenedRankOne_eq N M S (fun i ↦ X_pts i ω)
  have hW_symm : (CFC.sqrt S⁻¹).IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S⁻¹)).isHermitian
  have hX_symm : ((M : ℝ)⁻¹ • ∑ i : Fin M, whitenedRankOne N S (X_pts i ω)).IsSymm := by
    rw [havg, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hW_symm.eq, hG_symm.eq,
      Matrix.mul_assoc]
  obtain ⟨hs1, hs2⟩ := loewner_sandwich_of_whitened_norm_le (Nat.succ_pos N) hS hG_symm
    (havg ▸ (hX_symm.loewner_iff_norm_sub_one_le ε).mp ⟨hlo, hhi⟩)
  exact ⟨hs1, hs2,
    (kappaSq_le_of_loewner_sandwich (Nat.succ_pos N) hS hG_symm hε0.le hε1 hs1 hs2).2.2⟩

/-- **Continuous uniform `[-1, 1]` Matrix Chernoff Loewner sandwich & sample complexity**. -/
theorem empiricalGram_uniformIcc_chernoff_sample_complexity {N M : ℕ} (hM : 1 ≤ M)
    {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    (hM_ge : 3 * ((populationGram N).lambdaMin⁻¹ * (lebesgueConstant N) ^ 2) *
      Real.log (2 * ((N + 1 : ℕ) : ℝ) / δ) / ε ^ 2 ≤ (M : ℝ)) :
    let S := populationGram N
    let μM : Measure (Fin M → ℝ) := Measure.pi fun _ ↦ uniformIccMeasure
    1 - δ ≤ μM.real {ω | (∀ i, ω i ∈ Set.Icc (-1 : ℝ) 1) ∧
      (1 - ε) • S ≤ empiricalGram N M ω ∧ empiricalGram N M ω ≤ (1 + ε) • S ∧
      condNumSq (empiricalGram N M ω) ≤ ((1 + ε) / (1 - ε)) * condNumSq S} := by
  dsimp only
  have _ : IsProbabilityMeasure uniformIccMeasure := isProbabilityMeasure_uniformIccMeasure
  let S := populationGram N; have hS := populationGram_posDef N
  let μM : Measure (Fin M → ℝ) := Measure.pi fun _ ↦ uniformIccMeasure
  have _ : IsProbabilityMeasure μM := inferInstance
  let K := S.lambdaMin⁻¹ * (lebesgueConstant N) ^ 2
  have hK : 0 < K := mul_pos (inv_pos.mpr (one_le_condNumSq_of_posDef (Nat.succ_pos N) hS).1)
    (sq_pos_of_pos (lebesgueConstant_pos N))
  have hae_icc : ∀ i, ∀ᵐ ω ∂μM, ω i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    refine (measurePreserving_eval (fun _ : Fin M ↦ uniformIccMeasure)
      i).quasiMeasurePreserving.ae ?_
    rw [ae_iff, uniformIccMeasure_def, smul_apply,
      show {a : ℝ | ¬ a ∈ Set.Icc (-1 : ℝ) 1} = (Set.Icc (-1 : ℝ) 1)ᶜ from rfl,
      Measure.restrict_apply' measurableSet_Icc, Set.compl_inter_self, measure_empty, smul_zero]
  have hX_bdd : ∀ i, ∀ᵐ ω ∂μM, ‖whitenedRankOne N S (ω i)‖ ≤ K := fun i ↦ by
    filter_upwards [hae_icc i] with ω hω; exact l2_opNorm_whitenedRankOne_le N hS hω
  have hX_mean : ∀ i, ∫ ω, whitenedRankOne N S (ω i) ∂μM = 1 := fun i ↦ by
    calc ∫ ω, whitenedRankOne N S (ω i) ∂μM
        = ∫ x, whitenedRankOne N S x ∂(μM.map (Function.eval i)) :=
          (integral_map (measurable_pi_apply i).aemeasurable
            (continuous_whitenedRankOne N S).aestronglyMeasurable).symm
      _ = ∫ x, whitenedRankOne N S x ∂uniformIccMeasure := by
          rw [(measurePreserving_eval (fun _ : Fin M ↦ uniformIccMeasure) i).map_eq]
      _ = 1 := integral_whitened_interpRow_uniformIcc N
  have hcher := empiricalGram_chernoff_loewner_of_indep hM hS
    (iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun i ↦ (measurable_pi_apply i).aemeasurable) hK hX_bdd hX_mean hε0 hε1
  dsimp only [id] at hcher
  have hsame : μM.real {ω | (1 - ε) • S ≤ empiricalGram N M ω ∧
      empiricalGram N M ω ≤ (1 + ε) • S ∧
      condNumSq (empiricalGram N M ω) ≤ ((1 + ε) / (1 - ε)) * condNumSq S} =
      μM.real {ω | (∀ i, ω i ∈ Set.Icc (-1 : ℝ) 1) ∧ (1 - ε) • S ≤ empiricalGram N M ω ∧
        empiricalGram N M ω ≤ (1 + ε) • S ∧
        condNumSq (empiricalGram N M ω) ≤ ((1 + ε) / (1 - ε)) * condNumSq S} :=
    measureReal_congr ((ae_all_iff.mpr hae_icc).mono fun _ hω ↦ ⟨fun h ↦ ⟨hω, h⟩, fun h ↦ h.2⟩)
  rw [← hsame]
  have hratio : Real.log (2 * ((N + 1 : ℕ) : ℝ) / δ) ≤
      (M : ℝ) * Matrix.chernoffUpperRate ε / K := by
    have hM' : 3 * K * Real.log (2 * ((N + 1 : ℕ) : ℝ) / δ) ≤ (M : ℝ) * ε ^ 2 := by
      rwa [div_le_iff₀ (sq_pos_of_pos hε0)] at hM_ge
    refine le_trans (by rw [le_div_iff₀ hK]; linarith) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (chernoffUpperRate_ge_sq_div_three hε0.le hε1.le)
        (Nat.cast_nonneg _)) hK.le)
  have hinv : Real.exp (-(M : ℝ) * Matrix.chernoffUpperRate ε / K) ≤
      δ / (2 * ((N + 1 : ℕ) : ℝ)) := by
    rw [show -(M : ℝ) * Matrix.chernoffUpperRate ε / K =
          -((M : ℝ) * Matrix.chernoffUpperRate ε / K) by ring,
      Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div,
      ← Real.exp_log (by positivity : 0 < 2 * ((N + 1 : ℕ) : ℝ) / δ)]
    exact Real.exp_le_exp.mpr hratio
  have hexp_le : 2 * ((N + 1 : ℕ) : ℝ) * Real.exp (-(M : ℝ) * Matrix.chernoffUpperRate ε / K) ≤
      δ := (mul_le_mul_of_nonneg_left hinv (by positivity)).trans_eq (by field_simp)
  linarith

/-- **Without-replacement finite-population Matrix Chernoff Loewner sandwich** via
`TauCeti.Probability.PopulationSampling.Finite`. -/
theorem empiricalGram_withoutReplacement_chernoff_loewner
    {N M n : ℕ} (hM : 1 ≤ M) (e : Fin M ↪ Fin n) (pop : Fin n → ℝ)
    (hpop : ∀ j : Fin n, pop j ∈ Set.Icc (-1 : ℝ) 1)
    (hS : (empiricalGram N n pop).PosDef) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let S := empiricalGram N n pop; let K := S.lambdaMin⁻¹ * (lebesgueConstant N) ^ 2
    let ν_wo := TauCeti.Probability.sampleWithoutReplacement (ι := Fin M) (Measure.dirac pop)
    1 - (2 * ((N + 1 : ℕ) : ℝ) * Real.exp (-(M : ℝ) * Matrix.chernoffUpperRate ε / K) +
        (M.choose 2 : ℝ) / (n : ℝ)) ≤
      ν_wo.real {ω | (1 - ε) • S ≤ empiricalGram N M ω ∧ empiricalGram N M ω ≤ (1 + ε) • S ∧
        condNumSq (empiricalGram N M ω) ≤ ((1 + ε) / (1 - ε)) * condNumSq S} := by
  have hn : 1 ≤ n := hM.trans (by simpa using Fintype.card_le_of_injective e e.injective)
  have _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; have _ : Nonempty (Fin M → Fin n) := ⟨e⟩
  let S := empiricalGram N n pop; let K := S.lambdaMin⁻¹ * (lebesgueConstant N) ^ 2
  have hK : 0 < K := mul_pos (inv_pos.mpr (one_le_condNumSq_of_posDef (Nat.succ_pos N) hS).1)
    (sq_pos_of_pos (lebesgueConstant_pos N))
  let ν_wo := TauCeti.Probability.sampleWithoutReplacement (ι := Fin M) (Measure.dirac pop)
  let ν_with := TauCeti.Probability.sampleWithReplacement (ι := Fin M) (Measure.dirac pop)
  have _ : IsProbabilityMeasure ν_wo :=
    TauCeti.Probability.isProbabilityMeasure_sampleWithoutReplacement (Measure.dirac pop) e
  have _ : IsProbabilityMeasure ν_with :=
    TauCeti.Probability.isProbabilityMeasure_sampleWithReplacement (Measure.dirac pop)
  let empM : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype pop : Measure ℝ)
  have hν_with_eq : ν_with = Measure.pi fun _ : Fin M ↦ empM := by
    simp only [ν_with, empM, TauCeti.Probability.sampleWithReplacement_dirac,
      ← TauCeti.Probability.pi_empiricalMeasureOfFintype_eq_map_uniformOn,
      ProbabilityMeasure.toMeasure_pi]
  have hemp : empM = (TauCeti.Probability.empiricalFiniteMeasure pop : Measure ℝ) := by
    simp [empM]
  have hae_emp : ∀ᵐ y ∂empM, y ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [ae_iff, ← measureReal_eq_zero_iff,
      show {a : ℝ | a ∉ Set.Icc (-1) 1} = (Set.Icc (-1 : ℝ) 1)ᶜ from rfl,
      ← integral_indicator_one measurableSet_Icc.compl,
      show ∫ x, (Set.Icc (-1 : ℝ) 1)ᶜ.indicator (1 : ℝ → ℝ) x ∂empM =
        ∫ x, (Set.Icc (-1 : ℝ) 1)ᶜ.indicator (fun _ ↦ (1 : ℝ)) x ∂empM from rfl,
      hemp, TauCeti.Probability.integral_empiricalFiniteMeasure
        ((stronglyMeasurable_const (b := (1 : ℝ))).indicator measurableSet_Icc.compl)]
    simp [Set.indicator_of_notMem, hpop]
  have hX_bdd : ∀ i, ∀ᵐ ω ∂ν_with, ‖whitenedRankOne N S (ω i)‖ ≤ K := fun i ↦ by
    rw [hν_with_eq]
    filter_upwards [(measurePreserving_eval (fun _ : Fin M ↦ empM) i).quasiMeasurePreserving.ae
      hae_emp] with ω hω
    exact l2_opNorm_whitenedRankOne_le N hS hω
  have hX_mean : ∀ i, ∫ ω, whitenedRankOne N S (ω i) ∂ν_with = 1 := fun i ↦ by
    rw [hν_with_eq]
    calc ∫ ω, whitenedRankOne N S (ω i) ∂(Measure.pi fun _ : Fin M ↦ empM)
        = ∫ x, whitenedRankOne N S x ∂((Measure.pi fun _ : Fin M ↦ empM).map (Function.eval i)) :=
          (integral_map (measurable_pi_apply i).aemeasurable
            (continuous_whitenedRankOne N S).aestronglyMeasurable).symm
      _ = ∫ x, whitenedRankOne N S x ∂empM := by
          rw [(measurePreserving_eval (fun _ : Fin M ↦ empM) i).map_eq]
      _ = (n : ℝ)⁻¹ • ∑ j : Fin n, whitenedRankOne N S (pop j) := by
          rw [hemp, TauCeti.Probability.integral_empiricalFiniteMeasure
            (continuous_whitenedRankOne N S).stronglyMeasurable, Fintype.card_fin]
      _ = 1 := by rw [avg_whitenedRankOne_eq N n S pop]; exact whitened_self_mul_eq_one hS
  have hwith_good := empiricalGram_chernoff_loewner_of_indep hM hS
    (hν_with_eq ▸ iIndepFun_pi fun _ ↦ aemeasurable_id)
    (fun i ↦ (measurable_pi_apply i).aemeasurable) hK hX_bdd hX_mean hε0 hε1
  let G_ev : Set (Fin M → ℝ) :=
    {ω | (1 - ε) • S ≤ empiricalGram N M ω ∧ empiricalGram N M ω ≤ (1 + ε) • S}
  have hG_meas := measurableSet_loewner_sandwich N M S ε
  have hcoll := TauCeti.Probability.sampleWithoutReplacement_le_sampleWithReplacement_add
    (ι := Fin M) (κ := Fin n) (ρ := Measure.dirac pop) G_evᶜ
  simp only [Fintype.card_fin] at hcoll
  have hcoll_real : ν_wo.real G_evᶜ ≤ ν_with.real G_evᶜ + (M.choose 2 : ℝ) / (n : ℝ) := by
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
      ENNReal.div_ne_top (by simp) (Nat.cast_ne_zero.mpr (by omega))⟩) hcoll
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.div_ne_top (by simp)
      (Nat.cast_ne_zero.mpr (by omega))), ENNReal.toReal_div, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast] at hto
  have hwith_bad : ν_with.real G_evᶜ ≤
      2 * ((N + 1 : ℕ) : ℝ) * Real.exp (-(M : ℝ) * Matrix.chernoffUpperRate ε / K) := by
    rw [probReal_compl_eq_one_sub hG_meas]
    have hsub : {ω | (1 - ε) • S ≤ empiricalGram N M ω ∧ empiricalGram N M ω ≤ (1 + ε) • S ∧
        condNumSq (empiricalGram N M ω) ≤ ((1 + ε) / (1 - ε)) * condNumSq S} ⊆ G_ev :=
      fun _ hω ↦ ⟨hω.1, hω.2.1⟩
    linarith [hwith_good.trans (measureReal_mono hsub)]
  have hwo_good : 1 - (2 * ((N + 1 : ℕ) : ℝ) *
      Real.exp (-(M : ℝ) * Matrix.chernoffUpperRate ε / K) + (M.choose 2 : ℝ) / (n : ℝ)) ≤
      ν_wo.real G_ev := by
    rw [← sub_le_iff_le_add] at *; have := probReal_compl_eq_one_sub (μ := ν_wo) hG_meas; linarith
  exact hwo_good.trans (measureReal_mono fun ω ⟨h1, h2⟩ ↦ ⟨h1, h2,
    (kappaSq_le_of_loewner_sandwich (Nat.succ_pos N) hS (empiricalGram_isSymm N M ω)
      hε0.le hε1 h1 h2).2.2⟩)

end GramConcentration

/-! ### Section 5: Repaired BWLer Interpolation Theorems -/

section InterpolationConvergence

/-- Bridge identifying `barycentricEval N (fun j ↦ f (cglNode N j))` with
`(chebyshevCGLInterpolant N f).eval`. -/
theorem barycentricEval_cgl_eq_eval_chebyshevCGLInterpolant (N : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    barycentricEval N (fun j ↦ f (cglNode N j)) x = (chebyshevCGLInterpolant N f).eval x := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [chebyshevCGLInterpolant_def, Lagrange.interpolate_apply, Fin.sum_univ_one,
      barycentricEval_eq_sum, Fin.sum_univ_one]
    have hb : barycentricBasis 0 0 x = 1 := by simpa using barycentricBasis_sum_eq_one 0 x
    simp [hb, cglNode_eq_clenshawCurtisNode, Lagrange.basis]
  · rw [barycentricEval_def, chebyshevCGLInterpolant_def,
      show cglNode N = Polynomial.Chebyshev.clenshawCurtisNode N from
        _root_.funext (cglNode_eq_clenshawCurtisNode N),
      show salzerWeight N = Polynomial.Chebyshev.clenshawCurtisBarycentricWeight N from
        _root_.funext (salzerWeight_eq_clenshawCurtisBarycentricWeight hN)]
    exact Polynomial.Chebyshev.barycentricInterpolate_clenshawCurtisNode_eq_eval_interpolate
      hN _ x

/-- Stability of `barycentricEval` on `[-1, 1]` with respect to parameter Euclidean distance. -/
theorem abs_barycentricEval_sub_le (N : ℕ) (u v : Fin (N + 1) → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |barycentricEval N u x - barycentricEval N v x| ≤
      lebesgueConstant N * ‖WithLp.toLp 2 (u - v)‖ := by
  rw [show barycentricEval N u x - barycentricEval N v x =
      ∑ j : Fin (N + 1), barycentricBasis N j x * (u j - v j) by
    rw [barycentricEval_eq_sum, barycentricEval_eq_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring]
  calc |∑ j : Fin (N + 1), barycentricBasis N j x * (u j - v j)|
      ≤ ∑ j : Fin (N + 1), |barycentricBasis N j x| * |u j - v j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ j : Fin (N + 1), |barycentricBasis N j x| * ‖WithLp.toLp 2 (u - v)‖ :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (u - v)) j)
          (abs_nonneg _)
    _ = lebesgueFunction N x * ‖WithLp.toLp 2 (u - v)‖ := by
        rw [← Finset.sum_mul, lebesgueFunction_def]
    _ ≤ lebesgueConstant N * ‖WithLp.toLp 2 (u - v)‖ :=
        mul_le_mul_of_nonneg_right (lebesgueFunction_le_lebesgueConstant N hx) (norm_nonneg _)

/-- Unique normal-equation minimizer `θHat = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)`. -/
noncomputable def normalEqMinimizer {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ)
    (b : Fin m → ℝ) : Fin p → ℝ := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)

theorem normalEqMinimizer_def {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) (b : Fin m → ℝ) :
    normalEqMinimizer A b = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b) := rfl

/-- When `(Aᵀ * A).PosDef`, `normalEqMinimizer A b` satisfies the normal equations. -/
theorem normalEqMinimizer_spec {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hPosDef : (Aᵀ * A).PosDef) (b : Fin m → ℝ) :
    Aᵀ *ᵥ (A *ᵥ normalEqMinimizer A b) = Aᵀ *ᵥ b := by
  let _ : Invertible (Aᵀ * A) := hPosDef.isUnit.invertible
  rw [normalEqMinimizer_def, Matrix.mulVec_mulVec _ Aᵀ A,
    Matrix.mulVec_mulVec (Aᵀ *ᵥ b) (Aᵀ * A) (Aᵀ * A)⁻¹, Matrix.mul_inv_of_invertible,
    Matrix.one_mulVec]

/-- When `(Aᵀ * A).PosDef` and `A *ᵥ θ = b`, `normalEqMinimizer A b = θ`. -/
theorem normalEqMinimizer_eq_of_mulVec_eq {m p : ℕ} {A : Matrix (Fin m) (Fin p) ℝ}
    (hPosDef : (Aᵀ * A).PosDef) {b : Fin m → ℝ} {θ : Fin p → ℝ} (h : A *ᵥ θ = b) :
    normalEqMinimizer A b = θ := by
  obtain ⟨θ₀, -, huniq⟩ := existsUnique_leastSquares_normalEq hPosDef b
  exact (huniq _ (normalEqMinimizer_spec hPosDef b)).trans (huniq _ (by dsimp; rw [h])).symm

/-- `M`-independent analytic bias bound on `‖θHat - θ⋆‖₂` when `xTilde i ∈ [-1, 1]`. -/
theorem norm_normalEqMinimizer_sub_cgl_le {ρ M_f : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M_f)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = (F (x : ℂ)).re)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (xTilde : Fin M → ℝ)
    (hxTilde : ∀ i, xTilde i ∈ Set.Icc (-1 : ℝ) 1)
    (hPosDef : ((interpMatrix N M xTilde)ᵀ * interpMatrix N M xTilde).PosDef) :
    let L := interpMatrix N M xTilde; let yTilde := fun i ↦ f (xTilde i)
    let θHat := normalEqMinimizer L yTilde; let θStar := fun j ↦ f (cglNode N j)
    ‖WithLp.toLp 2 (θHat - θStar)‖ ≤ (4 * M_f * ρ ^ (-(N : ℤ)) / (ρ - 1)) /
      Real.sqrt ((empiricalGram N M xTilde).lambdaMin) := by
  let L := interpMatrix N M xTilde; let yTilde := fun i ↦ f (xTilde i)
  let θHat := normalEqMinimizer L yTilde; let θStar := fun j ↦ f (cglNode N j)
  let Δ := θHat - θStar; let r := yTilde - L *ᵥ θStar
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hG_pd := (empiricalGram_posDef_iff_transpose_mul_self N hM xTilde).mpr hPosDef
  have hGmin_pos := (one_le_condNumSq_of_posDef (Nat.succ_pos N) hG_pd).1
  have hE_nn : 0 ≤ 4 * M_f * ρ ^ (-(N : ℤ)) / (ρ - 1) := by
    have hM_nn : 0 ≤ M_f :=
      (norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))
    have hρ1 : 0 < ρ - 1 := sub_pos.mpr hρ; have hρ0 : 0 < ρ := zero_lt_one.trans hρ; positivity
  have hnorm_eq : (Lᵀ * L) *ᵥ Δ = Lᵀ *ᵥ r := by
    have h1 : (Lᵀ * L) *ᵥ θHat = Lᵀ *ᵥ yTilde := by
      rw [← Matrix.mulVec_mulVec, normalEqMinimizer_spec hPosDef]
    dsimp [Δ, r]; rw [Matrix.mulVec_sub, Matrix.mulVec_sub, h1, ← Matrix.mulVec_mulVec]
  have hLΔ_le : ‖WithLp.toLp 2 (L *ᵥ Δ)‖ ≤ ‖WithLp.toLp 2 r‖ := by
    have hsq : ‖WithLp.toLp 2 (L *ᵥ Δ)‖ ^ 2 ≤ ‖WithLp.toLp 2 (L *ᵥ Δ)‖ * ‖WithLp.toLp 2 r‖ := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hid : ∑ i : Fin M, ((L *ᵥ Δ) i) ^ 2 = ⟪WithLp.toLp 2 (L *ᵥ Δ), WithLp.toLp 2 r⟫ := by
        calc ∑ i : Fin M, ((L *ᵥ Δ) i) ^ 2 = (L *ᵥ Δ) ⬝ᵥ (L *ᵥ Δ) := by simp [dotProduct, sq]
          _ = ((L *ᵥ Δ) ᵥ* L) ⬝ᵥ Δ := Matrix.dotProduct_mulVec (L *ᵥ Δ) L Δ
          _ = (Lᵀ *ᵥ (L *ᵥ Δ)) ⬝ᵥ Δ := by rw [Matrix.mulVec_transpose]
          _ = ((Lᵀ * L) *ᵥ Δ) ⬝ᵥ Δ := by rw [Matrix.mulVec_mulVec]
          _ = (Lᵀ *ᵥ r) ⬝ᵥ Δ := by rw [hnorm_eq]
          _ = Δ ⬝ᵥ (Lᵀ *ᵥ r) := dotProduct_comm _ _
          _ = (L *ᵥ Δ) ⬝ᵥ r := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          _ = ⟪WithLp.toLp 2 (L *ᵥ Δ), WithLp.toLp 2 r⟫ := by
              simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [hid]; exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    by_cases h0 : ‖WithLp.toLp 2 (L *ᵥ Δ)‖ = 0
    · rw [h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_left (by linarith) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  have hr_sq : ‖WithLp.toLp 2 r‖ ^ 2 ≤ (M : ℝ) * (4 * M_f * ρ ^ (-(N : ℤ)) / (ρ - 1)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ i : Fin M, (r i) ^ 2 ≤ ∑ _i : Fin M, (4 * M_f * ρ ^ (-(N : ℤ)) / (ρ - 1)) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have heval : (L *ᵥ θStar) i = (chebyshevCGLInterpolant N f).eval (xTilde i) := by
            rw [interpMatrix_mulVec_eq_barycentricEval,
              barycentricEval_cgl_eq_eval_chebyshevCGLInterpolant]
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by
            simpa [r, yTilde, heval] using
              chebyshevCGLInterpolant_sub_norm_le hρ hF_diff hF_real hF_bound hf hN (hxTilde i)) 2
      _ = (M : ℝ) * (4 * M_f * ρ ^ (-(N : ℤ)) / (ρ - 1)) ^ 2 := by simp
  have hlam_eq : (Lᵀ * L).lambdaMin = (M : ℝ) * (empiricalGram N M xTilde).lambdaMin := by
    rw [show Lᵀ * L = (M : ℝ) • empiricalGram N M xTilde by
      rw [empiricalGram_def, smul_smul, one_div, mul_inv_cancel₀ hMpos.ne', one_smul],
      (empiricalGram_isSymm N M xTilde).lambdaMin_smul hMpos.le]
  have hquad : (Lᵀ * L).lambdaMin * ‖WithLp.toLp 2 Δ‖ ^ 2 ≤ ‖WithLp.toLp 2 (L *ᵥ Δ)‖ ^ 2 := by
    have hsym : (Lᵀ * L).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hmin := (Matrix.le_iff.mp ((hsym.le_lambdaMin_iff_smul_one_le _).mp
      le_rfl)).re_dotProduct_nonneg Δ
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hmin
    rw [show Δ ⬝ᵥ ((Lᵀ * L) *ᵥ Δ) = ‖WithLp.toLp 2 (L *ᵥ Δ)‖ ^ 2 by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        EuclideanSpace.real_norm_sq_eq, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm,
      show Δ ⬝ᵥ Δ = ‖WithLp.toLp 2 Δ‖ ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm] at hmin
    exact hmin
  have hbound_sq : (empiricalGram N M xTilde).lambdaMin * ‖WithLp.toLp 2 Δ‖ ^ 2 ≤
      (4 * M_f * ρ ^ (-(N : ℤ)) / (ρ - 1)) ^ 2 := by
    have hcomb : (M : ℝ) * ((empiricalGram N M xTilde).lambdaMin * ‖WithLp.toLp 2 Δ‖ ^ 2) ≤
        (M : ℝ) * (4 * M_f * ρ ^ (-(N : ℤ)) / (ρ - 1)) ^ 2 := by
      calc (M : ℝ) * ((empiricalGram N M xTilde).lambdaMin * ‖WithLp.toLp 2 Δ‖ ^ 2)
          = (Lᵀ * L).lambdaMin * ‖WithLp.toLp 2 Δ‖ ^ 2 := by rw [hlam_eq]; ring
        _ ≤ ‖WithLp.toLp 2 (L *ᵥ Δ)‖ ^ 2 := hquad
        _ ≤ ‖WithLp.toLp 2 r‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hLΔ_le 2
        _ ≤ (M : ℝ) * (4 * M_f * ρ ^ (-(N : ℤ)) / (ρ - 1)) ^ 2 := hr_sq
    exact le_of_mul_le_mul_left hcomb hMpos
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hGmin_pos), ← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_le_iff]; exact ⟨hE_nn, by nlinarith [hbound_sq]⟩

/-- **Repaired Formal BWLer Interpolation Theorem** (Theorem D.4, Note 3
repaired): three-term expressivity–bias–optimization decomposition with optimal GD step size
`η = M / (2 * λ_max(Lᵀ L))`. -/
theorem bwler_interpolation_formal_repaired {ρ M_f : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M_f)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = (F (x : ℂ)).re)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (xTilde : Fin M → ℝ)
    (hPosDef : ((interpMatrix N M xTilde)ᵀ * interpMatrix N M xTilde).PosDef)
    (t : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let L := interpMatrix N M xTilde; let yTilde := fun i ↦ f (xTilde i)
    let θHat := normalEqMinimizer L yTilde; let θStar := fun j ↦ f (cglNode N j)
    let η := (M : ℝ) / (2 * (Lᵀ * L).lambdaMax)
    |f x - barycentricEval N (leastSquaresGD M L yTilde η 0 t) x| ≤
      4 * M_f * ρ ^ (-(N : ℤ)) / (ρ - 1) +
        lebesgueConstant N * ‖WithLp.toLp 2 (θHat - θStar)‖ +
        lebesgueConstant N * ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / matCondSq L) := by
  let L := interpMatrix N M xTilde; let yTilde := fun i ↦ f (xTilde i)
  let θHat := normalEqMinimizer L yTilde; let θStar := fun j ↦ f (cglNode N j)
  let η := (M : ℝ) / (2 * (Lᵀ * L).lambdaMax)
  have hexpr : |f x - barycentricEval N θStar x| ≤ 4 * M_f * ρ ^ (-(N : ℤ)) / (ρ - 1) := by
    rw [barycentricEval_cgl_eq_eval_chebyshevCGLInterpolant]
    exact chebyshevCGLInterpolant_sub_norm_le hρ hF_diff hF_real hF_bound hf hN hx
  have hbias : |barycentricEval N θStar x - barycentricEval N θHat x| ≤
      lebesgueConstant N * ‖WithLp.toLp 2 (θHat - θStar)‖ := by
    rw [abs_sub_comm]; exact abs_barycentricEval_sub_le N θHat θStar hx
  have hopt_pair := leastSquaresGD_norm_sub_le_optimal hM (Nat.succ_pos N) L hPosDef yTilde 0 θHat
    (normalEqMinimizer_spec hPosDef yTilde) t
  have h0_norm : ‖WithLp.toLp 2 ((0 : Fin (N + 1) → ℝ) - θHat)‖ = ‖WithLp.toLp 2 θHat‖ := by
    rw [zero_sub, WithLp.toLp_neg, norm_neg]
  have hopt : |barycentricEval N θHat x - barycentricEval N (leastSquaresGD M L yTilde η 0 t) x| ≤
      lebesgueConstant N * ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / matCondSq L) := by
    have h1 := abs_barycentricEval_sub_le N (leastSquaresGD M L yTilde η 0 t) θHat hx
    rw [abs_sub_comm] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (h0_norm ▸ (hopt_pair.1.trans hopt_pair.2))
      (lebesgueConstant_pos N).le).trans_eq ?_)
    rw [← condNumSq_def, ← matCondSq_def]; ring
  linarith [abs_sub_le (f x) (barycentricEval N θStar x)
    (barycentricEval N (leastSquaresGD M L yTilde η 0 t) x),
    abs_sub_le (barycentricEval N θStar x) (barycentricEval N θHat x)
    (barycentricEval N (leastSquaresGD M L yTilde η 0 t) x)]

/-- Zero-bias specialization of `bwler_interpolation_formal_repaired` when `L *ᵥ θ⋆ = ỹ`. -/
theorem bwler_interpolation_formal_interpolatory {ρ M_f : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M_f)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = (F (x : ℂ)).re)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (xTilde : Fin M → ℝ)
    (hPosDef : ((interpMatrix N M xTilde)ᵀ * interpMatrix N M xTilde).PosDef)
    (hExact : interpMatrix N M xTilde *ᵥ (fun j ↦ f (cglNode N j)) = fun i ↦ f (xTilde i))
    (t : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let L := interpMatrix N M xTilde; let yTilde := fun i ↦ f (xTilde i)
    let θStar := fun j ↦ f (cglNode N j); let η := (M : ℝ) / (2 * (Lᵀ * L).lambdaMax)
    |f x - barycentricEval N (leastSquaresGD M L yTilde η 0 t) x| ≤
      4 * M_f * ρ ^ (-(N : ℤ)) / (ρ - 1) +
        lebesgueConstant N * ‖WithLp.toLp 2 θStar‖ * Real.exp (-(t : ℝ) / matCondSq L) := by
  have hθ := normalEqMinimizer_eq_of_mulVec_eq hPosDef hExact
  simpa [hθ] using bwler_interpolation_formal_repaired hρ hF_diff hF_real hF_bound hf hN hM
    xTilde hPosDef t hx

/-- **Informal BWLer Interpolation Theorem** (Theorem 4.1 repaired):
asymptotic `O(ρ^(-N)) + O(log(N + 1) * (‖θHat - θStar‖₂ + ‖θHat‖₂ * exp(-t / κ²)))` bound with
constants `C₁, C₂, C₃ > 0` independent of `N`, `M`, the training grid `xTilde`, `t`, and `x`. -/
theorem bwler_interpolation_informal {ρ M_f : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M_f)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = (F (x : ℂ)).re) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
      ∀ {N M : ℕ}, 1 ≤ N → 1 ≤ M → ∀ (xTilde : Fin M → ℝ),
        ((interpMatrix N M xTilde)ᵀ * interpMatrix N M xTilde).PosDef →
        ∀ (t : ℕ) {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
        let L := interpMatrix N M xTilde; let yTilde := fun i ↦ f (xTilde i)
        let θHat := normalEqMinimizer L yTilde; let θStar := fun j ↦ f (cglNode N j)
        let η := (M : ℝ) / (2 * (Lᵀ * L).lambdaMax)
        |f x - barycentricEval N (leastSquaresGD M L yTilde η 0 t) x| ≤
          C₁ * ρ ^ (-(N : ℤ)) + C₂ * Real.log (N + 1) * ‖WithLp.toLp 2 (θHat - θStar)‖ +
            C₃ * Real.log (N + 1) * ‖WithLp.toLp 2 θHat‖ *
              Real.exp (-(t : ℝ) / matCondSq L) := by
  refine ⟨4 * max M_f 1 / (ρ - 1), by positivity, 25, by norm_num, 25, by norm_num, ?_⟩
  intro N M hN hM xTilde hPosDef t x hx L yTilde θHat θStar η
  have hlam_log := lebesgueConstant_le_mul_log hN
  have hmain := bwler_interpolation_formal_repaired hρ hF_diff hF_real hF_bound hf hN hM xTilde
    hPosDef t hx
  have h1 : 4 * M_f * ρ ^ (-(N : ℤ)) / (ρ - 1) ≤
      (4 * max M_f 1 / (ρ - 1)) * ρ ^ (-(N : ℤ)) := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) (sub_pos.mpr hρ).le)
      (zpow_nonneg (zero_lt_one.trans hρ).le _)
  have h2 := mul_le_mul_of_nonneg_right hlam_log (norm_nonneg (WithLp.toLp 2 (θHat - θStar)))
  have h3 : lebesgueConstant N * ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / matCondSq L) ≤
      25 * Real.log (N + 1) * ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / matCondSq L) := by
    gcongr
  linarith

/-- **Repaired Uniform Sampling Corollary** (Corollary D.5 repaired): high-probability
BWLer convergence under i.i.d. uniform nodes on `[-1, 1]` with `κ²(L) ≤ ((1+ε)/(1-ε)) κ²(G_pop)`.
-/
theorem bwler_interpolation_uniform_cor {ρ M_f : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_real : ∀ x ∈ Set.Icc (-1 : ℝ) 1, (F (x : ℂ)).im = 0)
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M_f)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc (-1 : ℝ) 1, f x = (F (x : ℂ)).re)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hM_ge : 3 * ((populationGram N).lambdaMin⁻¹ * (lebesgueConstant N) ^ 2) *
      Real.log (2 * ((N + 1 : ℕ) : ℝ) / δ) / ε ^ 2 ≤ (M : ℝ)) :
    let S := populationGram N
    let μM : Measure (Fin M → ℝ) := Measure.pi fun _ ↦ uniformIccMeasure
    1 - δ ≤ μM.real {ω | (empiricalGram N M ω).PosDef ∧
      matCondSq (interpMatrix N M ω) ≤ ((1 + ε) / (1 - ε)) * condNumSq S ∧
      ∀ (t : ℕ) {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
        let L := interpMatrix N M ω; let yTilde := fun i ↦ f (ω i)
        let θHat := normalEqMinimizer L yTilde; let η := (M : ℝ) / (2 * (Lᵀ * L).lambdaMax)
        |f x - barycentricEval N (leastSquaresGD M L yTilde η 0 t) x| ≤
          4 * M_f * ρ ^ (-(N : ℤ)) / (ρ - 1) + lebesgueConstant N *
            ((4 * M_f * ρ ^ (-(N : ℤ)) / (ρ - 1)) / Real.sqrt ((1 - ε) * S.lambdaMin)) +
            lebesgueConstant N * ‖WithLp.toLp 2 θHat‖ *
              Real.exp (-(t : ℝ) / (((1 + ε) / (1 - ε)) * condNumSq S))} := by
  have _ : IsProbabilityMeasure uniformIccMeasure := isProbabilityMeasure_uniformIccMeasure
  have _ : IsProbabilityMeasure (Measure.pi fun _ : Fin M ↦ uniformIccMeasure) := inferInstance
  refine (empiricalGram_uniformIcc_chernoff_sample_complexity hM hε0 hε1 hδ0 hδ1 hM_ge).trans
    (measureReal_mono fun ω ⟨hω_icc, hlo, hhi, hκ⟩ ↦ ?_)
  have hS := populationGram_posDef N
  obtain ⟨hG_pd, hGmin_ge, _⟩ := kappaSq_le_of_loewner_sandwich (Nat.succ_pos N) hS
    (empiricalGram_isSymm N M ω) hε0.le hε1 hlo hhi
  have hLTL_pd := (empiricalGram_posDef_iff_transpose_mul_self N hM ω).mp hG_pd
  have hcond_eq := matCondSq_eq_condNumSq_empiricalGram N hM ω
  refine ⟨hG_pd, hcond_eq ▸ hκ, fun t x hx ↦ ?_⟩
  have hmain := bwler_interpolation_formal_repaired hρ hF_diff hF_real hF_bound hf hN hM ω
    hLTL_pd t hx
  have hbias := norm_normalEqMinimizer_sub_cgl_le hρ hF_diff hF_real hF_bound hf hN hM ω
    hω_icc hLTL_pd
  have hlam_nn := (lebesgueConstant_pos N).le
  have hSmin_pos := (one_le_condNumSq_of_posDef (Nat.succ_pos N) hS).1
  have hE_nn : 0 ≤ 4 * M_f * ρ ^ (-(N : ℤ)) / (ρ - 1) := by
    have hM_nn : 0 ≤ M_f :=
      (norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))
    have hρ1 : 0 < ρ - 1 := sub_pos.mpr hρ; have hρ0 : 0 < ρ := zero_lt_one.trans hρ; positivity
  have hbias_sqrt := mul_le_mul_of_nonneg_left (hbias.trans (div_le_div_of_nonneg_left hE_nn
    (Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hε1) hSmin_pos))
    (Real.sqrt_le_sqrt hGmin_ge))) hlam_nn
  have hcond_pos : 0 < matCondSq (interpMatrix N M ω) := by
    rw [hcond_eq]; linarith [(one_le_condNumSq_of_posDef (Nat.succ_pos N) hG_pd).2]
  have hexp_le : Real.exp (-(t : ℝ) / matCondSq (interpMatrix N M ω)) ≤
      Real.exp (-(t : ℝ) / (((1 + ε) / (1 - ε)) * condNumSq (populationGram N))) := by
    refine Real.exp_le_exp.mpr ?_; rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg t) hcond_pos (hcond_eq ▸ hκ)
  have hopt_le := mul_le_mul_of_nonneg_left hexp_le
    (mul_nonneg hlam_nn (norm_nonneg (WithLp.toLp 2 (normalEqMinimizer (interpMatrix N M ω)
      (fun i ↦ f (ω i))))))
  linarith

end InterpolationConvergence

/-! ### Section 6: Joint Non-Vacuity Witnesses (`N = 2`, `M = 3`) -/

section NonVacuityWitnesses

private lemma bernsteinEllipse_two_norm_le {z : ℂ} (hz : z ∈ Complex.bernsteinEllipse 2) :
    ‖z ^ 3 + z‖ ≤ (10 : ℝ) := by
  rw [Complex.bernsteinEllipse_def] at hz; rcases hz with ⟨w, ⟨hw1, hw2⟩, rfl⟩
  have hinv_lt : ‖w⁻¹‖ < 2 := by
    rw [norm_inv]; exact (inv_lt_comm₀ (by norm_num) (lt_trans (by norm_num) hw1)).mp hw1
  have hj : ‖Complex.joukowsky w‖ ≤ 2 := by
    rw [Complex.joukowsky_def, norm_div, Complex.norm_ofNat]; linarith [norm_add_le w w⁻¹]
  calc ‖Complex.joukowsky w ^ 3 + Complex.joukowsky w‖
      ≤ ‖Complex.joukowsky w‖ ^ 3 + ‖Complex.joukowsky w‖ :=
        (norm_add_le _ _).trans (by rw [norm_pow])
    _ ≤ 2 ^ 3 + 2 := by gcongr
    _ = 10 := by norm_num

private lemma analytic_cubic_bernstein :
    DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 3 + z) (Complex.bernsteinEllipse 2) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, (((y : ℂ) ^ 3 + (y : ℂ)).im = 0)) ∧
      (∀ z ∈ Complex.bernsteinEllipse 2, ‖z ^ 3 + z‖ ≤ (10 : ℝ)) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, y ^ 3 + y = (((y : ℂ) ^ 3 + (y : ℂ)).re)) :=
  ⟨fun _ _ ↦ ((differentiableAt_id.pow 3).add differentiableAt_id).differentiableWithinAt,
   fun y _ ↦ by rw [show (y : ℂ) ^ 3 + (y : ℂ) = ((y ^ 3 + y : ℝ) : ℂ) by push_cast; rfl,
     Complex.ofReal_im],
   fun _ hz ↦ bernsteinEllipse_two_norm_le hz,
   fun y _ ↦ by rw [show (y : ℂ) ^ 3 + (y : ℂ) = ((y ^ 3 + y : ℝ) : ℂ) by push_cast; rfl,
     Complex.ofReal_re]⟩

/-- **CGL-node joint non-vacuity witness (`N = 2, M = 3`)**: `F z = z ^ 3 + z` on `E_2`,
`x̃ = cglNode 2`, giving `L = 1`, `matCondSq L = 1`, `θHat = θ⋆`, and the exact two-term bound. -/
theorem bwler_interpolation_witness_cgl_two :
    let L := interpMatrix 2 3 (cglNode 2); let f : ℝ → ℝ := fun x ↦ x ^ 3 + x
    let yTilde := fun i ↦ f (cglNode 2 i); let θStar := fun j ↦ f (cglNode 2 j)
    L = 1 ∧ (Lᵀ * L).PosDef ∧ matCondSq L = 1 ∧ L *ᵥ θStar = yTilde ∧
      normalEqMinimizer L yTilde = θStar ∧
      ∀ (t : ℕ) {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
        |f x - barycentricEval 2 (leastSquaresGD 3 L yTilde (3 / (2 * (Lᵀ * L).lambdaMax)) 0 t)
          x| ≤ 4 * 10 * (2 : ℝ) ^ (-(2 : ℤ)) / (2 - 1) +
            lebesgueConstant 2 * ‖WithLp.toLp 2 θStar‖ * Real.exp (-(t : ℝ) / matCondSq L) := by
  let L := interpMatrix 2 3 (cglNode 2); let f : ℝ → ℝ := fun x ↦ x ^ 3 + x
  have hL1 : L = 1 := by
    ext i j; simp [L, interpMatrix_apply, barycentricBasis_node, Matrix.one_apply, eq_comm]
  have hPD : (Lᵀ * L).PosDef := by
    rw [hL1, Matrix.transpose_one, Matrix.one_mul]; exact Matrix.PosDef.one
  have hκ : matCondSq L = 1 := by
    rw [matCondSq_def, hL1, Matrix.transpose_one, Matrix.one_mul, condNumSq_def,
      Matrix.lambdaMax_one, Matrix.lambdaMin_one, div_one]
  have hEx : L *ᵥ (fun j ↦ f (cglNode 2 j)) = fun i ↦ f (cglNode 2 i) := by
    rw [hL1, Matrix.one_mulVec]
  obtain ⟨hd, him, hb, hre⟩ := analytic_cubic_bernstein
  exact ⟨hL1, hPD, hκ, hEx, normalEqMinimizer_eq_of_mulVec_eq hPD hEx, fun t x hx ↦
    bwler_interpolation_formal_interpolatory (by norm_num : (1 : ℝ) < 2) hd him hb hre
      (by omega) (by omega) (cglNode 2) hPD hEx t hx⟩

/-- **Non-CGL joint non-vacuity witness (`N = 2, M = 3`)**: `F z = z ^ 3 + z` on `E_2` with
non-CGL nodes `x̃ = ![-1/2, 0, 1/2]`, witnessing `(Lᵀ L).PosDef`, nonzero bias `θHat ≠ θ⋆`, and
the full repaired formal theorem. -/
theorem bwler_interpolation_witness_non_cgl_two :
    let xTilde : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]; let L := interpMatrix 2 3 xTilde
    let f : ℝ → ℝ := fun x ↦ x ^ 3 + x; let yTilde := fun i ↦ f (xTilde i)
    let θStar := fun j ↦ f (cglNode 2 j); let θHat := normalEqMinimizer L yTilde
    (∀ i, xTilde i ∈ Set.Icc (-1 : ℝ) 1) ∧ (Lᵀ * L).PosDef ∧ L *ᵥ θStar ≠ yTilde ∧
      θHat ≠ θStar ∧
      ∀ (t : ℕ) {x : ℝ}, x ∈ Set.Icc (-1 : ℝ) 1 →
        |f x - barycentricEval 2 (leastSquaresGD 3 L yTilde (3 / (2 * (Lᵀ * L).lambdaMax)) 0 t)
          x| ≤ 4 * 10 * (2 : ℝ) ^ (-(2 : ℤ)) / (2 - 1) +
            lebesgueConstant 2 * ‖WithLp.toLp 2 (θHat - θStar)‖ +
            lebesgueConstant 2 * ‖WithLp.toLp 2 θHat‖ * Real.exp (-(t : ℝ) / matCondSq L) := by
  let xTilde : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]; let L := interpMatrix 2 3 xTilde
  let f : ℝ → ℝ := fun x ↦ x ^ 3 + x
  have hxIcc : ∀ i, xTilde i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> simp [xTilde] <;> norm_num
  have hInj : Function.Injective L.mulVec := by
    intro u v huv
    let p : ℝ[X] := Lagrange.interpolate Finset.univ (cglNode 2) (u - v)
    have hdeg_lt := Lagrange.degree_interpolate_lt (s := Finset.univ) (u - v)
      (injective_cglNode 2).injOn
    have hnat : p.natDegree < 3 := by
      by_cases hp0 : p = 0
      · simp [hp0]
      · rw [Polynomial.degree_eq_natDegree hp0, Finset.card_univ, Fintype.card_fin] at hdeg_lt
        exact WithBot.coe_lt_coe.mp hdeg_lt
    have hx_inj : Function.Injective xTilde := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp_all [xTilde] <;> norm_num at hab
    have hroots : p = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hx_inj
      (fun i ↦ by
        have hp_eq : p.eval (xTilde i) = barycentricEval 2 (u - v) (xTilde i) := by
          dsimp [p]
          rw [barycentricEval_def, show cglNode 2 = Polynomial.Chebyshev.clenshawCurtisNode 2
            from _root_.funext (cglNode_eq_clenshawCurtisNode 2),
            show salzerWeight 2 = Polynomial.Chebyshev.clenshawCurtisBarycentricWeight 2
            from _root_.funext (salzerWeight_eq_clenshawCurtisBarycentricWeight (by omega)),
            Polynomial.Chebyshev.barycentricInterpolate_clenshawCurtisNode_eq_eval_interpolate
              (by omega)]
        rw [hp_eq, ← interpMatrix_mulVec_eq_barycentricEval, Matrix.mulVec_sub, huv, sub_self,
          Pi.zero_apply]) (by simpa using hnat)
    ext j
    have h0 := congrArg (fun q : ℝ[X] ↦ q.eval (cglNode 2 j)) hroots
    have hev := Lagrange.eval_interpolate_at_node (u - v) (injective_cglNode 2).injOn
      (Finset.mem_univ j)
    rw [hev, Polynomial.eval_zero, Pi.sub_apply, sub_eq_zero] at h0; exact h0
  have hPD : (Lᵀ * L).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self L hInj
  have hNeq : L *ᵥ (fun j ↦ f (cglNode 2 j)) ≠ fun i ↦ f (xTilde i) := by
    intro heq; have h2 := congrFun heq 2
    rw [interpMatrix_mulVec_eq_barycentricEval,
      barycentricEval_cgl_eq_eval_chebyshevCGLInterpolant] at h2
    have hpoly : chebyshevCGLInterpolant 2 f = 2 * Polynomial.X := by
      rw [← chebyshevCGLInterpolant_poly 2 (p := 2 * Polynomial.X)
        ((Polynomial.degree_C_mul_X (by norm_num : (2 : ℝ) ≠ 0)).le.trans (by norm_num))]
      refine chebyshevCGLInterpolant_eq_of_eq_on_nodes 2 fun j ↦ ?_
      rw [← cglNode_eq_clenshawCurtisNode]; fin_cases j
      · simp [f, cglNode_zero]; norm_num
      · simp [f, cglNode_def]
      · dsimp; rw [show (2 : Fin 3) = ⟨2, by omega⟩ from rfl, cglNode_last (by omega)]
        simp [f]; norm_num
    rw [hpoly] at h2; simp [xTilde, f] at h2; norm_num at h2
  have hθNeq : normalEqMinimizer L (fun i ↦ f (xTilde i)) ≠ fun j ↦ f (cglNode 2 j) := by
    intro h; have hspec := normalEqMinimizer_spec hPD (fun i ↦ f (xTilde i)); rw [h] at hspec
    have hsurj : Function.Surjective (Matrix.toLin' L) :=
      LinearMap.injective_iff_surjective.mp fun u v huv ↦
        hInj (by simpa only [Matrix.toLin'_apply] using huv)
    obtain ⟨v, hv⟩ := hsurj (L *ᵥ (fun j ↦ f (cglNode 2 j)) - fun i ↦ f (xTilde i))
    rw [Matrix.toLin'_apply] at hv
    have hr0 : (L *ᵥ (fun j ↦ f (cglNode 2 j)) - fun i ↦ f (xTilde i)) ⬝ᵥ
        (L *ᵥ (fun j ↦ f (cglNode 2 j)) - fun i ↦ f (xTilde i)) = 0 := by
      calc _ = (L *ᵥ v) ⬝ᵥ _ := by rw [hv]
        _ = v ⬝ᵥ (Lᵀ *ᵥ _) := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = v ⬝ᵥ 0 := by simp [Matrix.mulVec_sub, hspec]
        _ = 0 := dotProduct_zero v
    exact hNeq (sub_eq_zero.mp (dotProduct_self_eq_zero.mp hr0))
  obtain ⟨hd, him, hb, hre⟩ := analytic_cubic_bernstein
  exact ⟨hxIcc, hPD, hNeq, hθNeq, fun t x hx ↦
    bwler_interpolation_formal_repaired (by norm_num : (1 : ℝ) < 2) hd him hb hre
      (by omega) (by omega) xTilde hPD t hx⟩

/-- **Concentration non-vacuity witness (`N = 2`)**: `populationGram 2` is positive definite with
`1 ≤ condNumSq (populationGram 2)`, `empiricalGram 2 3 pop` is positive definite for
`pop = ![-1/2, 0, 1/2]`, and both Matrix Bernstein and Matrix Chernoff without-replacement bounds
apply simultaneously. -/
theorem empiricalGram_concentration_witness_two :
    let pop : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]
    let e : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)
    let S := empiricalGram 2 3 pop
    let K := S.lambdaMin⁻¹ * (lebesgueConstant 2) ^ 2
    let ν_wo := TauCeti.Probability.sampleWithoutReplacement (ι := Fin 2) (Measure.dirac pop)
    (populationGram 2).PosDef ∧ 1 ≤ condNumSq (populationGram 2) ∧ S.PosDef ∧
      1 - (2 * ((2 + 1 : ℕ) : ℝ) * Real.exp (-(2 : ℝ) * Matrix.chernoffUpperRate (1 / 2) / K) +
          (Nat.choose 2 2 : ℝ) / (3 : ℝ)) ≤
        ν_wo.real {ω | (1 - 1 / 2 : ℝ) • S ≤ empiricalGram 2 2 ω ∧
          empiricalGram 2 2 ω ≤ (1 + 1 / 2 : ℝ) • S ∧
          condNumSq (empiricalGram 2 2 ω) ≤ ((1 + 1 / 2 : ℝ) / (1 - 1 / 2 : ℝ)) * condNumSq S} ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (π : Ω → Equiv.Perm (Fin 3)),
        IsUniformFintype π μ ∧
        μ.real {ω | (1 / 2 : ℝ) ≤ ‖empiricalGram 2 2 (fun i ↦ pop (π ω (e i))) - S‖} ≤
          4 * ((lebesgueConstant 2 ^ 2 / 2) • S).intrinsicDim *
            Real.exp (-((1 / 2 : ℝ) ^ 2 / 2) /
              (‖(lebesgueConstant 2 ^ 2 / 2) • S‖ +
                (lebesgueConstant 2 ^ 2 / 2) * (1 / 2 : ℝ) / 3)) := by
  dsimp only
  let pop : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]
  let e : Fin 2 ↪ Fin 3 := Fin.castLEEmb (by decide)
  have hpop : ∀ j : Fin 3, pop j ∈ Set.Icc (-1 : ℝ) 1 := fun j ↦ by
    fin_cases j <;> simp [pop] <;> norm_num
  have hG_pd := (empiricalGram_posDef_iff_transpose_mul_self 2 (by omega) pop).mpr
    bwler_interpolation_witness_non_cgl_two.2.1
  have hcher := empiricalGram_withoutReplacement_chernoff_loewner (N := 2) (M := 2) (n := 3)
    (by omega) e pop hpop hG_pd (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
  obtain ⟨μ, -, hμ⟩ := exists_isUniformFintype (Equiv.Perm (Fin 3))
  have hbern := (empiricalGram_withoutReplacement_bernstein_tail (N := 2) (M := 2) (n := 3)
    (by omega) e pop hpop hμ (by norm_num : (0 : ℝ) < 1 / 2)).1
  exact ⟨populationGram_posDef 2,
    (one_le_condNumSq_of_posDef (by omega) (populationGram_posDef 2)).2,
    hG_pd, hcher, Equiv.Perm (Fin 3), _, μ, id, hμ, hbern⟩

end NonVacuityWitnesses

end Papers.arxiv_2506_23024
