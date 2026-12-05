module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangyu Zhang, Sara Algeri, "A New Class of
   Asymptotically Distribution-Free Smooth Tests", arXiv:2508.01973,
   https://arxiv.org/abs/2508.01973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Papers.arxiv_2508_01973.KhmaladzeOperators

/-!
# Khmaladze-2 Orthonormal Bases and Asymptotically Distribution-Free Smooth Tests

Construction of the Khmaladze-2 (K2) orthonormal basis, resolution of the ambient $L^2$ versus
mean-zero subspace $\mathcal{L}$ discrepancy, asymptotic Gaussian equivalence of empirical
processes and data-driven smooth test statistics across mutually absolutely continuous probability
models, and lower-dimensional reference score extension (Sections 4 and 4.1 of Xiangyu Zhang and
Sara Algeri, *A New Class of Asymptotically Distribution-Free Smooth Tests*, `arXiv:2508.01973`).

## Main declarations

- `Papers.arxiv_2508_01973.not_exists_hilbertBasis_lp_of_zeroMean_gaussian`,
  `Papers.arxiv_2508_01973.k2_zeroMean_basis_and_residuals`,
  `Papers.arxiv_2508_01973.k2_lp_basis_and_residuals`: non-existence of a mean-zero ambient
  Hilbert basis of $L^2(\mathcal{N}(0, 1))$, paired with both the mean-zero (`zeroMeanL2` plus
  `Option`-augmented) and ambient $L^2$ K2 basis theorems.
- `Papers.arxiv_2508_01973.k2ResidualCovMatrix`,
  `Papers.arxiv_2508_01973.k2ResidualCovMatrix_khmaladze2Iso`,
  `Papers.arxiv_2508_01973.k2_empiricalProcess_same_limiting_distribution`,
  `Papers.arxiv_2508_01973.k2_selection_stats_same_limiting_distribution`: common residual
  covariance matrix, invariance under `MeasureTheory.khmaladze2Iso`, and asymptotic multivariate
  Gaussian equivalence of K2 and reference empirical processes and smooth selection statistics.
- `Papers.arxiv_2508_01973.extendOrthonormalZeroMeanFrame`,
  `Papers.arxiv_2508_01973.extendOrthonormalZeroMeanFrame_properties`,
  `Papers.arxiv_2508_01973.khmaladze2Iso_apply_extended_score`: extension of an $s$-dimensional
  orthonormal zero-mean reference score frame to dimension $p$ ($s \le p$).

## Source correspondence

Source: `main.tex` (`arXiv:2508.01973`):

- `\label{sec:4}`, `\eqref{eqn:vF}`, `\eqref{eqn:meanvar}`, `\eqref{eqn:K2st2}`,
  `\label{prop:6}`: `not_exists_hilbertBasis_lp_of_zeroMean_gaussian`,
  `orthResidual_mem_zeroMeanL2`, `k2_zeroMean_basis_and_residuals`, `k2_lp_basis_and_residuals`,
  `k2ResidualCovMatrix`, `k2ResidualCovMatrix_def`, `k2ResidualCovMatrix_apply`,
  `posSemidef_k2ResidualCovMatrix`, `k2ResidualCovMatrix_apply_of_mem_zeroMeanL2`,
  `k2ResidualCovMatrix_khmaladze2Iso`,
  `tendstoInDistribution_funcEmpiricalProcess_orthResidual`,
  `k2_empiricalProcess_same_limiting_distribution`,
  `k2_selection_stats_same_limiting_distribution`.
- Lower-dimensional reference score extension (`main.tex`, line 655):
  `extendOrthonormalZeroMeanFrame`, `extendOrthonormalZeroMeanFrame_def`,
  `extendOrthonormalZeroMeanFrame_castLE`, `extendOrthonormalZeroMeanFrame_natAdd`,
  `orthonormal_extendOrthonormalZeroMeanFrame`, `extendOrthonormalZeroMeanFrame_mem_zeroMeanL2`,
  `extendOrthonormalZeroMeanFrame_properties`, `khmaladze2Iso_apply_extended_score`.

## Formalization Notes

1. **Ambient $L^2$ vs. mean-zero subspace $\mathcal{L}$ in the K2 orthonormal basis (`main.tex`,
   lines 475, 573, 638)**: Lines 475 and 638 describe $\{\phi_{j\boldsymbol{\gamma}}\}_{j=1}^\infty$
   and $\{\boldsymbol{U}_p K l_{\boldsymbol{\gamma}, \boldsymbol{\beta}}
   \phi_{j\boldsymbol{\gamma}}\}_{j=1}^\infty$ both as orthonormal bases of ambient $L^2$ and as
   having mean zero (`\eqref{eqn:U_meanvar}`). Since $\mathbf{1}_G \ne 0$ is orthogonal to
   $L^2_0(G)$, no mean-zero family spans $L^2(G)$
   (`not_exists_hilbertBasis_lp_of_zeroMean_gaussian`). Both consistent formulations are
   established in `k2_zeroMean_basis_and_residuals` and `k2_lp_basis_and_residuals`.
-/

@[expose] public section

namespace Papers.arxiv_2508_01973

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### Section 4.1: K2 Orthonormal Bases, Empirical-Process Equivalence, and Score Extension -/

section KhmaladzeBasisAndAsymptotics

section BasisAndErratum2

private lemma not_exists_hilbertBasis_lp_of_zeroMean {𝒳 ι : Type*} [MeasurableSpace 𝒳]
    {G : Measure 𝒳} [IsProbabilityMeasure G] {h : ι → Lp ℝ 2 G} (hh : ∀ j, h j ∈ zeroMeanL2 G) :
    ¬ ∃ B : HilbertBasis ι ℝ (Lp ℝ 2 G), ∀ j, B j = h j := by
  rintro ⟨B, hB⟩
  have hrepr : B.repr (constOneL2 G) = 0 := by
    ext j; rw [lp.coeFn_zero, Pi.zero_apply, B.repr_apply_apply, hB j]
    exact mem_zeroMeanL2_iff_inner_constOneL2.mp (hh j)
  have hone_eq_zero : constOneL2 G = 0 := B.repr.injective (hrepr.trans (map_zero B.repr).symm)
  have hnorm : ‖constOneL2 G‖ = 1 := norm_constOneL2_of_isProbabilityMeasure G
  rw [hone_eq_zero, norm_zero] at hnorm; exact zero_ne_one hnorm

/-- On the standard Gaussian law $G = \mathcal{N}(0, 1)$, no sequence $h : \mathbb{N} \to L^2(G)$
with $h_j \in L^2_0(G)$ for all $j \in \mathbb{N}$ forms a `HilbertBasis` of $L^2(G)$, since
`MeasureTheory.constOneL2 G` has unit norm and is orthogonal to every mean-zero element. -/
theorem not_exists_hilbertBasis_lp_of_zeroMean_gaussian {h : ℕ → Lp ℝ 2 (gaussianReal 0 1)}
    (hh : ∀ j, h j ∈ zeroMeanL2 (gaussianReal 0 1)) :
    ¬ ∃ B : HilbertBasis ℕ ℝ (Lp ℝ 2 (gaussianReal 0 1)), ∀ j, B j = h j :=
  not_exists_hilbertBasis_lp_of_zeroMean hh

/-- Projecting a mean-zero element $\psi \in L^2_0(F)$ orthogonal to zero-mean functions
$a_k \in L^2_0(F)$ preserves membership in `MeasureTheory.zeroMeanL2 F`. -/
theorem orthResidual_mem_zeroMeanL2 {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    {F : Measure 𝒳} [IsFiniteMeasure F] {a : ι → Lp ℝ 2 F} (ha0 : ∀ k, a k ∈ zeroMeanL2 F)
    {ψ : Lp ℝ 2 F} (hψ0 : ψ ∈ zeroMeanL2 F) : Statistics.orthResidual a ψ ∈ zeroMeanL2 F := by
  rw [mem_zeroMeanL2_iff_inner_constOneL2,
    Statistics.inner_orthResidual_of_orthogonal
      (fun k ↦ mem_zeroMeanL2_iff_inner_constOneL2.mp (ha0 k))]
  exact mem_zeroMeanL2_iff_inner_constOneL2.mp hψ0

section BasisTransport
variable {𝒳 ι : Type*} [MeasurableSpace 𝒳] {F G : Measure 𝒳}
  [IsProbabilityMeasure F] [IsProbabilityMeasure G] {p : ℕ}

/-- Mean-zero K2 Hilbert basis and residual structure: transporting any
`v : HilbertBasis ι ℝ (zeroMeanL2 F)` via `MeasureTheory.khmaladze2BasisZeroMean` yields a complete
orthonormal basis of $L^2_0(G)$ (whose `Option`-augmentation by $\mathbf{1}_G$ via
`MeasureTheory.khmaladze2AugmentedBasis` spans $L^2(G)$) whose score residuals have zero mean and
identical $L^2$ inner products to the reference score residuals. -/
theorem k2_zeroMean_basis_and_residuals (hFG : F ≪ G) (hGF : G ≪ F)
    {a : Fin p → Lp ℝ 2 F} {b : Fin p → Lp ℝ 2 G}
    (ha : Orthonormal ℝ a) (ha0 : ∀ k, a k ∈ zeroMeanL2 F)
    (hb : Orthonormal ℝ b) (hb0 : ∀ k, b k ∈ zeroMeanL2 G)
    (v : HilbertBasis ι ℝ (zeroMeanL2 F)) :
    let B₀ := khmaladze2BasisZeroMean hFG hGF ha0 hb0 v
    let B_aug := khmaladze2AugmentedBasis hFG hGF ha0 hb0 v
    (∀ j : ι, (B₀ j : Lp ℝ 2 G) = k2ScoreAlignOp hFG hGF a b
        (khmaladzeCenterOp hFG hGF (rnSqrtIso hFG hGF (v j).1))) ∧
      (B_aug none = constOneL2 G ∧ ∀ j : ι, B_aug (some j) = (B₀ j : Lp ℝ 2 G)) ∧
      (∀ j : ι, ⟪Statistics.orthResidual b (B₀ j : Lp ℝ 2 G), constOneL2 G⟫_ℝ = 0 ∧
        ⟪Statistics.orthResidual a (v j).1, constOneL2 F⟫_ℝ = 0) ∧
      ∀ j s : ι,
        ⟪Statistics.orthResidual b (B₀ j : Lp ℝ 2 G),
          Statistics.orthResidual b (B₀ s : Lp ℝ 2 G)⟫_ℝ =
        ⟪Statistics.orthResidual a (v j).1, Statistics.orthResidual a (v s).1⟫_ℝ := by
  refine ⟨fun j ↦ ?_, ⟨khmaladze2AugmentedBasis_none hFG hGF ha0 hb0 v, fun j ↦ ?_⟩,
    fun j ↦ ⟨?_, ?_⟩, fun j s ↦ ?_⟩
  · rw [khmaladze2BasisZeroMean_apply, coe_khmaladze2ZeroMeanIso_apply,
      ← k2ScoreAlignOp_khmaladzeMeanZeroIso, khmaladzeMeanZeroIso_def,
      LinearIsometryEquiv.trans_apply]
  · rw [khmaladze2AugmentedBasis_some, khmaladze2BasisZeroMean_apply,
      coe_khmaladze2ZeroMeanIso_apply]
  · exact mem_zeroMeanL2_iff_inner_constOneL2.mp
      (orthResidual_mem_zeroMeanL2 hb0 (khmaladze2BasisZeroMean hFG hGF ha0 hb0 v j).2)
  · exact mem_zeroMeanL2_iff_inner_constOneL2.mp (orthResidual_mem_zeroMeanL2 ha0 (v j).2)
  · rw [khmaladze2BasisZeroMean_apply, coe_khmaladze2ZeroMeanIso_apply,
      khmaladze2BasisZeroMean_apply, coe_khmaladze2ZeroMeanIso_apply]
    exact inner_orthResidual_khmaladze2Iso hFG hGF ha hb (v j).1 (v s).1

/-- Ambient $L^2$ K2 Hilbert basis and residual structure: transporting any
`v : HilbertBasis ι ℝ (Lp ℝ 2 F)` via `MeasureTheory.khmaladze2BasisLp` yields a complete
orthonormal basis of $L^2(G)$ intertwining score residuals and preserving all residual inner
products and expectations. -/
theorem k2_lp_basis_and_residuals (hFG : F ≪ G) (hGF : G ≪ F)
    {a : Fin p → Lp ℝ 2 F} {b : Fin p → Lp ℝ 2 G}
    (ha : Orthonormal ℝ a) (ha0 : ∀ k, a k ∈ zeroMeanL2 F)
    (hb : Orthonormal ℝ b) (hb0 : ∀ k, b k ∈ zeroMeanL2 G) (v : HilbertBasis ι ℝ (Lp ℝ 2 F)) :
    let B := khmaladze2BasisLp hFG hGF a b v
    (∀ j : ι, B j = k2ScoreAlignOp hFG hGF a b
        (khmaladzeCenterOp hFG hGF (rnSqrtIso hFG hGF (v j)))) ∧
      (∀ j : ι, Statistics.orthResidual b (B j) =
        khmaladze2Iso hFG hGF a b (Statistics.orthResidual a (v j))) ∧
      (∀ j s : ι, ⟪Statistics.orthResidual b (B j), Statistics.orthResidual b (B s)⟫_ℝ =
        ⟪Statistics.orthResidual a (v j), Statistics.orthResidual a (v s)⟫_ℝ) ∧
      ∀ j : ι, ∫ x, Statistics.orthResidual b (B j) x ∂G =
        ∫ x, Statistics.orthResidual a (v j) x ∂F := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j s ↦ ?_, fun j ↦ ?_⟩
  · rw [khmaladze2BasisLp_apply, ← k2ScoreAlignOp_khmaladzeMeanZeroIso, khmaladzeMeanZeroIso_def,
      LinearIsometryEquiv.trans_apply]
  · rw [khmaladze2BasisLp_apply, khmaladze2Iso_orthResidual hFG hGF ha hb (v j)]
  · rw [khmaladze2BasisLp_apply, khmaladze2BasisLp_apply]
    exact inner_orthResidual_khmaladze2Iso hFG hGF ha hb (v j) (v s)
  · rw [khmaladze2BasisLp_apply, ← khmaladze2Iso_orthResidual hFG hGF ha hb (v j),
      integral_khmaladze2Iso hFG hGF ha0 hb0]

end BasisTransport
end BasisAndErratum2

section AsymptoticEquivalence
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {p M : ℕ}

/-- The $M \times M$ covariance matrix of score-projected residuals
$\widetilde{\varphi}_i = \Pi_a^\perp \varphi_i$ under a measure $F$, with $(i, j)$ entry
$\langle \widetilde{\varphi}_i, \widetilde{\varphi}_j\rangle_{L^2(F)} -
(\int \widetilde{\varphi}_i\,\mathrm{d}F)(\int \widetilde{\varphi}_j\,\mathrm{d}F)$. -/
noncomputable def k2ResidualCovMatrix (F : Measure 𝒳) (a : Fin p → Lp ℝ 2 F)
    (φ : Fin M → Lp ℝ 2 F) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j ↦
    ⟪Statistics.orthResidual a (φ i), Statistics.orthResidual a (φ j)⟫_ℝ -
      (∫ x, Statistics.orthResidual a (φ i) x ∂F) * (∫ x, Statistics.orthResidual a (φ j) x ∂F)

lemma k2ResidualCovMatrix_def (F : Measure 𝒳) (a : Fin p → Lp ℝ 2 F) (φ : Fin M → Lp ℝ 2 F) :
    k2ResidualCovMatrix F a φ = Matrix.of fun i j ↦
      ⟪Statistics.orthResidual a (φ i), Statistics.orthResidual a (φ j)⟫_ℝ -
        (∫ x, Statistics.orthResidual a (φ i) x ∂F) *
          (∫ x, Statistics.orthResidual a (φ j) x ∂F) := rfl

@[simp, grind =] theorem k2ResidualCovMatrix_apply (F : Measure 𝒳) (a : Fin p → Lp ℝ 2 F)
    (φ : Fin M → Lp ℝ 2 F) (i j : Fin M) :
    k2ResidualCovMatrix F a φ i j =
      ⟪Statistics.orthResidual a (φ i), Statistics.orthResidual a (φ j)⟫_ℝ -
        (∫ x, Statistics.orthResidual a (φ i) x ∂F) *
          (∫ x, Statistics.orthResidual a (φ j) x ∂F) := rfl

/-- Under a probability measure $F$, `k2ResidualCovMatrix F a φ` coincides with the $L^2(F)$ Gram
matrix of the centered residuals and is symmetric positive semidefinite. -/
theorem posSemidef_k2ResidualCovMatrix (F : Measure 𝒳) [IsProbabilityMeasure F]
    (a : Fin p → Lp ℝ 2 F) (φ : Fin M → Lp ℝ 2 F) : (k2ResidualCovMatrix F a φ).PosSemidef := by
  let u : Fin M → Lp ℝ 2 F := fun i ↦
    Statistics.orthResidual a (φ i) - (∫ x, Statistics.orthResidual a (φ i) x ∂F) • constOneL2 F
  have hgram : k2ResidualCovMatrix F a φ = Matrix.gram ℝ u := by
    ext i j; rw [k2ResidualCovMatrix_apply, Matrix.gram_apply]; dsimp only [u]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_constOneL2_right, inner_constOneL2_left,
      real_inner_self_eq_norm_sq, norm_constOneL2_of_isProbabilityMeasure]
    simp only [RCLike.conj_to_real]; ring
  rw [hgram]; exact Matrix.posSemidef_gram ℝ u

/-- When all score functions $a_k \in L^2_0(F)$ and all basis functions $\varphi_j \in L^2_0(F)$
have zero expectation, the $(i, j)$ entry of `k2ResidualCovMatrix` simplifies to
$\langle \Pi_a^\perp \varphi_i, \Pi_a^\perp \varphi_j\rangle_{L^2(F)}$. -/
theorem k2ResidualCovMatrix_apply_of_mem_zeroMeanL2 {F : Measure 𝒳} [IsFiniteMeasure F]
    {a : Fin p → Lp ℝ 2 F} {φ : Fin M → Lp ℝ 2 F} (ha0 : ∀ k, a k ∈ zeroMeanL2 F)
    (hφ0 : ∀ j, φ j ∈ zeroMeanL2 F) (i j : Fin M) :
    k2ResidualCovMatrix F a φ i j =
      ⟪Statistics.orthResidual a (φ i), Statistics.orthResidual a (φ j)⟫_ℝ := by
  have hi0 : ∫ x, Statistics.orthResidual a (φ i) x ∂F = 0 :=
    mem_zeroMeanL2_iff.mp (orthResidual_mem_zeroMeanL2 ha0 (hφ0 i))
  rw [k2ResidualCovMatrix_apply, hi0, zero_mul, sub_zero]

/-- Exact invariance of `k2ResidualCovMatrix` under `MeasureTheory.khmaladze2Iso` for
orthonormal zero-mean score frames $a$ and $b$. -/
theorem k2ResidualCovMatrix_khmaladze2Iso {F G : Measure 𝒳}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hFG : F ≪ G) (hGF : G ≪ F)
    {a : Fin p → Lp ℝ 2 F} {b : Fin p → Lp ℝ 2 G}
    (ha : Orthonormal ℝ a) (ha0 : ∀ k, a k ∈ zeroMeanL2 F)
    (hb : Orthonormal ℝ b) (hb0 : ∀ k, b k ∈ zeroMeanL2 G) (φ : Fin M → Lp ℝ 2 F) :
    k2ResidualCovMatrix G b (fun j ↦ khmaladze2Iso hFG hGF a b (φ j)) =
      k2ResidualCovMatrix F a φ := by
  ext i j
  rw [k2ResidualCovMatrix_apply, k2ResidualCovMatrix_apply,
    inner_orthResidual_khmaladze2Iso hFG hGF ha hb (φ i) (φ j),
    ← khmaladze2Iso_orthResidual hFG hGF ha hb (φ i),
    ← khmaladze2Iso_orthResidual hFG hGF ha hb (φ j),
    integral_khmaladze2Iso hFG hGF ha0 hb0, integral_khmaladze2Iso hFG hGF ha0 hb0]

/-- Multivariate central limit theorem for the vector of empirical processes evaluated at any $M$
score-projected residuals under i.i.d. observations from $F$. -/
theorem tendstoInDistribution_funcEmpiricalProcess_orthResidual {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {F : Measure 𝒳}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (a : Fin p → Lp ℝ 2 F) (φ : Fin M → Lp ℝ 2 F)
    {φRep : Fin M → 𝒳 → ℝ} (hφ_meas : ∀ j, Measurable (φRep j))
    (hφ_ae : ∀ j, φRep j =ᵐ[F] ⇑(Statistics.orthResidual a (φ j)))
    {Y : ℕ → Ω → 𝒳} (hY_indep : iIndepFun Y P) (hY_law : ∀ i, HasLaw (Y i) F P)
    {Z : Ω' → EuclideanSpace ℝ (Fin M)}
    (hZ : HasLaw Z (multivariateGaussian 0 (k2ResidualCovMatrix F a φ)) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        (EuclideanSpace.equiv (Fin M) ℝ).symm (fun j ↦ funcEmpiricalProcess Y F n (φRep j) ω))
      atTop Z (fun _ ↦ P) P' := by
  let g : 𝒳 → EuclideanSpace ℝ (Fin M) := fun x ↦
    (EuclideanSpace.equiv (Fin M) ℝ).symm (fun j ↦ φRep j x)
  have hg_meas : Measurable g :=
    (EuclideanSpace.equiv (Fin M) ℝ).symm.continuous.measurable.comp (measurable_pi_iff.mpr hφ_meas)
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin M) := fun k ω ↦ g (Y k ω)
  have hV_indep : iIndepFun V P := hY_indep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hV_ident (k : ℕ) : IdentDistrib (V k) (V 0) P P := by
    have hY_id : IdentDistrib (Y k) (Y 0) P P := ⟨(hY_law k).aemeasurable, (hY_law 0).aemeasurable,
      (hY_law k).map_eq.trans (hY_law 0).map_eq.symm⟩
    exact hY_id.comp hg_meas
  have hφRep_lp (j : Fin M) : MemLp (φRep j) 2 F :=
    (Lp.memLp (Statistics.orthResidual a (φ j))).ae_eq (hφ_ae j).symm
  have hcoord_lp (j : Fin M) : MemLp (fun ω ↦ φRep j (Y 0 ω)) 2 P :=
    (memLp_map_measure_iff (hφ_meas j).aestronglyMeasurable (hY_law 0).aemeasurable).mp
      (by rw [(hY_law 0).map_eq]; exact hφRep_lp j)
  have hV_lp : MemLp (V 0) 2 P := by
    have hsum_eq : V 0 = fun ω ↦
        ∑ j : Fin M, (φRep j (Y 0 ω)) • EuclideanSpace.basisFun (Fin M) ℝ j := by
      ext1 ω; exact ((EuclideanSpace.basisFun (Fin M) ℝ).sum_repr (V 0 ω)).symm
    rw [hsum_eq]; refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
    exact (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (EuclideanSpace.basisFun (Fin M) ℝ j)).comp_memLp' (hcoord_lp j)
  have hcoord_mean (j : Fin M) : ∫ ω', V 0 ω' j ∂P = ∫ x, φRep j x ∂F := by
    change ∫ ω', φRep j (Y 0 ω') ∂P = ∫ x, φRep j x ∂F
    rw [← integral_map (hY_law 0).aemeasurable (hφ_meas j).aestronglyMeasurable, (hY_law 0).map_eq]
  have hV_mean_coord (j : Fin M) : (∫ ω', V 0 ω' ∂P) j = ∫ x, φRep j x ∂F := by
    have hproj := (innerSL ℝ (EuclideanSpace.basisFun (Fin M) ℝ j)).integral_comp_comm
      (hV_lp.integrable one_le_two)
    simp only [innerSL_apply_apply, EuclideanSpace.basisFun_inner] at hproj
    exact hproj.symm.trans (hcoord_mean j)
  have hcov_eq : TauCeti.covMatrix (P.map (V 0)) = k2ResidualCovMatrix F a φ := by
    ext i j; rw [ProbabilityTheory.covMatrix_map_apply hV_lp i j]
    change cov[fun ω ↦ φRep i (Y 0 ω), fun ω ↦ φRep j (Y 0 ω); P] = _
    rw [ProbabilityTheory.covariance_eq_sub (hcoord_lp i) (hcoord_lp j)]; simp only [Pi.mul_apply]
    have hmul_int :
        ∫ ω, φRep i (Y 0 ω) * φRep j (Y 0 ω) ∂P = ∫ x, φRep i x * φRep j x ∂F := by
      have hprod := (integral_map (hY_law 0).aemeasurable
        ((hφ_meas i).mul (hφ_meas j)).aestronglyMeasurable).symm
      rwa [(hY_law 0).map_eq] at hprod
    have hmul_inner :
        ∫ x, φRep i x * φRep j x ∂F =
          ⟪Statistics.orthResidual a (φ i), Statistics.orthResidual a (φ j)⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hφ_ae i, hφ_ae j] with x hxi hxj; simp [hxi, hxj, mul_comm]
    rw [hmul_int, hmul_inner]
    change _ - (∫ ω', V 0 ω' i ∂P) * (∫ ω', V 0 ω' j ∂P) = _
    rw [hcoord_mean i, hcoord_mean j, integral_congr_ae (hφ_ae i), integral_congr_ae (hφ_ae j),
      k2ResidualCovMatrix_apply]
  have hclt := ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum_sub_multivariateGaussian
    hV_indep hV_ident hV_lp (hcov_eq.symm ▸ hZ)
  have hvec_eq (n : ℕ) (ω : Ω) :
      (√(n : ℝ))⁻¹ • (∑ k ∈ Finset.range n, V k ω - (n : ℝ) • ∫ ω', V 0 ω' ∂P) =
        (EuclideanSpace.equiv (Fin M) ℝ).symm
          (fun j ↦ funcEmpiricalProcess Y F n (φRep j) ω) := by
    ext j
    change (√(n : ℝ))⁻¹ * ((∑ k ∈ Finset.range n, V k ω) j - (n : ℝ) * (∫ ω', V 0 ω' ∂P) j) =
      funcEmpiricalProcess Y F n (φRep j) ω
    have hsum_j : (∑ k ∈ Finset.range n, V k ω) j = ∑ k ∈ Finset.range n, φRep j (Y k ω) := by
      have hs := map_sum (innerSL ℝ (EuclideanSpace.basisFun (Fin M) ℝ j)) (fun k ↦ V k ω)
        (Finset.range n)
      simp only [innerSL_apply_apply, EuclideanSpace.basisFun_inner] at hs; exact hs
    rw [hsum_j, hV_mean_coord j, funcEmpiricalProcess_def, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simpa only [hvec_eq] using hclt

section TwoSampleEquivalence
variable {Ω_F Ω_G Ω' : Type*} [MeasurableSpace Ω_F] [MeasurableSpace Ω_G] [MeasurableSpace Ω']
  {F G : Measure 𝒳} [IsProbabilityMeasure F] [IsProbabilityMeasure G]
  {P_F : Measure Ω_F} [IsProbabilityMeasure P_F] {P_G : Measure Ω_G} [IsProbabilityMeasure P_G]
  {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- Asymptotic Gaussian equivalence of K2 and reference empirical processes: for mutually
absolutely continuous probability laws $F$ and $G$, orthonormal zero-mean score frames
$a : \mathrm{Fin}\,p \to L^2(F)$ and $b : \mathrm{Fin}\,p \to L^2(G)$, any $M$-tuple
$\varphi : \mathrm{Fin}\,M \to L^2(F)$ with K2 images $h_j = \mathrm{khmaladze2Iso}\,\varphi_j$,
measurable representatives $\varphi_{\mathrm{rep}, j} = \Pi_a^\perp \varphi_j$ ($F$-a.e.) and
$h_{\mathrm{rep}, j} = \Pi_b^\perp h_j$ ($G$-a.e.), and i.i.d. samples $X_i \sim G$ (under $P_G$)
and $Y_i \sim F$ (under $P_F$), **both** $M$-dimensional empirical-process vectors converge in
distribution to any $Z \sim \mathcal{N}(0, \Sigma_{F, a, \varphi})$ and converge weakly to the
exact same Gaussian `MeasureTheory.ProbabilityMeasure` on `EuclideanSpace ℝ (Fin M)`. -/
theorem k2_empiricalProcess_same_limiting_distribution (hFG : F ≪ G) (hGF : G ≪ F)
    {a : Fin p → Lp ℝ 2 F} {b : Fin p → Lp ℝ 2 G}
    (ha : Orthonormal ℝ a) (ha0 : ∀ k, a k ∈ zeroMeanL2 F)
    (hb : Orthonormal ℝ b) (hb0 : ∀ k, b k ∈ zeroMeanL2 G)
    (φ : Fin M → Lp ℝ 2 F) {φRep hRep : Fin M → 𝒳 → ℝ}
    (hφ_meas : ∀ j, Measurable (φRep j))
    (hφ_ae : ∀ j, φRep j =ᵐ[F] ⇑(Statistics.orthResidual a (φ j)))
    (hh_meas : ∀ j, Measurable (hRep j))
    (hh_ae : ∀ j, hRep j =ᵐ[G] ⇑(Statistics.orthResidual b (khmaladze2Iso hFG hGF a b (φ j))))
    {Y : ℕ → Ω_F → 𝒳} (hY_indep : iIndepFun Y P_F) (hY_law : ∀ i, HasLaw (Y i) F P_F)
    {X : ℕ → Ω_G → 𝒳} (hX_indep : iIndepFun X P_G) (hX_law : ∀ i, HasLaw (X i) G P_G)
    {Z : Ω' → EuclideanSpace ℝ (Fin M)}
    (hZ : HasLaw Z (multivariateGaussian 0 (k2ResidualCovMatrix F a φ)) P') :
    let vG : ℕ → Ω_G → EuclideanSpace ℝ (Fin M) := fun n ω ↦
      (EuclideanSpace.equiv (Fin M) ℝ).symm (fun j ↦ funcEmpiricalProcess X G n (hRep j) ω)
    let vF : ℕ → Ω_F → EuclideanSpace ℝ (Fin M) := fun n ω ↦
      (EuclideanSpace.equiv (Fin M) ℝ).symm (fun j ↦ funcEmpiricalProcess Y F n (φRep j) ω)
    TendstoInDistribution vG atTop Z (fun _ ↦ P_G) P' ∧
      TendstoInDistribution vF atTop Z (fun _ ↦ P_F) P' ∧
      Tendsto (fun n ↦ (P_G.map (vG n)).toProbabilityMeasure) atTop
        (𝓝 (multivariateGaussian 0 (k2ResidualCovMatrix F a φ)).toProbabilityMeasure) ∧
      Tendsto (fun n ↦ (P_F.map (vF n)).toProbabilityMeasure) atTop
        (𝓝 (multivariateGaussian 0 (k2ResidualCovMatrix F a φ)).toProbabilityMeasure) := by
  let h : Fin M → Lp ℝ 2 G := fun j ↦ khmaladze2Iso hFG hGF a b (φ j)
  have hcov : k2ResidualCovMatrix G b h = k2ResidualCovMatrix F a φ :=
    k2ResidualCovMatrix_khmaladze2Iso hFG hGF ha ha0 hb hb0 φ
  have htG := tendstoInDistribution_funcEmpiricalProcess_orthResidual b h hh_meas hh_ae hX_indep
    hX_law (hcov.symm ▸ hZ)
  have htF := tendstoInDistribution_funcEmpiricalProcess_orthResidual a φ hφ_meas hφ_ae hY_indep
    hY_law hZ
  have hlim_eq : (P'.map Z).toProbabilityMeasure =
      (multivariateGaussian 0 (k2ResidualCovMatrix F a φ)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective hZ.map_eq
  exact ⟨htG, htF, hlim_eq ▸ htG.tendsto, hlim_eq ▸ htF.tendsto⟩

/-- Asymptotic distribution-freeness of the unnormalized order-selection and subset-selection
smooth test statistics built from K2 residuals under $G$ and reference residuals under $F$,
converging in distribution to the same Gaussian quadratic-maximum functionals. -/
theorem k2_selection_stats_same_limiting_distribution (hFG : F ≪ G) (hGF : G ≪ F)
    {a : Fin p → Lp ℝ 2 F} {b : Fin p → Lp ℝ 2 G}
    (ha : Orthonormal ℝ a) (ha0 : ∀ k, a k ∈ zeroMeanL2 F)
    (hb : Orthonormal ℝ b) (hb0 : ∀ k, b k ∈ zeroMeanL2 G)
    (φ : Fin M → Lp ℝ 2 F) {φRep hRep : Fin M → 𝒳 → ℝ}
    (hφ_meas : ∀ j, Measurable (φRep j))
    (hφ_ae : ∀ j, φRep j =ᵐ[F] ⇑(Statistics.orthResidual a (φ j)))
    (hh_meas : ∀ j, Measurable (hRep j))
    (hh_ae : ∀ j, hRep j =ᵐ[G] ⇑(Statistics.orthResidual b (khmaladze2Iso hFG hGF a b (φ j))))
    {Y : ℕ → Ω_F → 𝒳} (hY_indep : iIndepFun Y P_F) (hY_law : ∀ i, HasLaw (Y i) F P_F)
    {X : ℕ → Ω_G → 𝒳} (hX_indep : iIndepFun X P_G) (hX_law : ∀ i, HasLaw (X i) G P_G)
    {Z : Ω' → EuclideanSpace ℝ (Fin M)}
    (hZ : HasLaw Z (multivariateGaussian 0 (k2ResidualCovMatrix F a φ)) P') :
    let T_ord : EuclideanSpace ℝ (Fin M) → ℝ := fun w ↦
      orderSelectionStat M (fun m ↦ ∑ j : Fin M, if j.val < m then (w j) ^ 2 else 0)
    let T_sub : EuclideanSpace ℝ (Fin M) → ℝ := fun w ↦
      subsetSelectionStat M (fun B ↦ ∑ j : Fin M, if j.val ∈ B then (w j) ^ 2 else 0)
    (TendstoInDistribution (fun (n : ℕ) ω ↦ T_ord ((EuclideanSpace.equiv (Fin M) ℝ).symm
          (fun j ↦ funcEmpiricalProcess X G n (hRep j) ω)))
        atTop (fun ω' ↦ T_ord (Z ω')) (fun _ ↦ P_G) P' ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ T_ord ((EuclideanSpace.equiv (Fin M) ℝ).symm
          (fun j ↦ funcEmpiricalProcess Y F n (φRep j) ω)))
        atTop (fun ω' ↦ T_ord (Z ω')) (fun _ ↦ P_F) P') ∧
    (TendstoInDistribution (fun (n : ℕ) ω ↦ T_sub ((EuclideanSpace.equiv (Fin M) ℝ).symm
          (fun j ↦ funcEmpiricalProcess X G n (hRep j) ω)))
        atTop (fun ω' ↦ T_sub (Z ω')) (fun _ ↦ P_G) P' ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ T_sub ((EuclideanSpace.equiv (Fin M) ℝ).symm
          (fun j ↦ funcEmpiricalProcess Y F n (φRep j) ω)))
        atTop (fun ω' ↦ T_sub (Z ω')) (fun _ ↦ P_F) P') := by
  obtain ⟨htG, htF, _⟩ := k2_empiricalProcess_same_limiting_distribution hFG hGF ha ha0 hb hb0 φ
    hφ_meas hφ_ae hh_meas hh_ae hY_indep hY_law hX_indep hX_law hZ
  exact ⟨⟨htG.continuous_comp (continuous_orderSelectionStat_euclidean M),
      htF.continuous_comp (continuous_orderSelectionStat_euclidean M)⟩,
    ⟨htG.continuous_comp (continuous_subsetSelectionStat_euclidean M),
      htF.continuous_comp (continuous_subsetSelectionStat_euclidean M)⟩⟩

end TwoSampleEquivalence
end AsymptoticEquivalence

section LowerDimScoreExtension
variable {𝒳 : Type*} [MeasurableSpace 𝒳] {F : Measure 𝒳} {s p : ℕ}

/-- Extension of an $s$-dimensional reference score tuple $a_0 : \mathrm{Fin}\,s \to L^2(F)$
($s \le p$) to a $p$-tuple by appending $p - s$ supplemental directions
$a_{\mathrm{ext}} : \mathrm{Fin}\,(p - s) \to L^2(F)$ along `Fin.append` and
`Fin.cast (Nat.add_sub_of_le hsp)`. -/
def extendOrthonormalZeroMeanFrame (hsp : s ≤ p)
    (a₀ : Fin s → Lp ℝ 2 F) (aExt : Fin (p - s) → Lp ℝ 2 F) (k : Fin p) : Lp ℝ 2 F :=
  Fin.append a₀ aExt (Fin.cast (Nat.add_sub_of_le hsp).symm k)

lemma extendOrthonormalZeroMeanFrame_def (hsp : s ≤ p)
    (a₀ : Fin s → Lp ℝ 2 F) (aExt : Fin (p - s) → Lp ℝ 2 F) (k : Fin p) :
    extendOrthonormalZeroMeanFrame hsp a₀ aExt k =
      Fin.append a₀ aExt (Fin.cast (Nat.add_sub_of_le hsp).symm k) := rfl

@[simp, grind =] theorem extendOrthonormalZeroMeanFrame_castLE (hsp : s ≤ p)
    (a₀ : Fin s → Lp ℝ 2 F) (aExt : Fin (p - s) → Lp ℝ 2 F) (i : Fin s) :
    extendOrthonormalZeroMeanFrame hsp a₀ aExt (Fin.castLE hsp i) = a₀ i := by
  rw [extendOrthonormalZeroMeanFrame_def]
  have hidx : Fin.cast (Nat.add_sub_of_le hsp).symm (Fin.castLE hsp i) = Fin.castAdd (p - s) i :=
    Fin.ext rfl
  rw [hidx, Fin.append_left]

@[simp, grind =] theorem extendOrthonormalZeroMeanFrame_natAdd (hsp : s ≤ p)
    (a₀ : Fin s → Lp ℝ 2 F) (aExt : Fin (p - s) → Lp ℝ 2 F) (j : Fin (p - s)) :
    extendOrthonormalZeroMeanFrame hsp a₀ aExt
      (Fin.cast (Nat.add_sub_of_le hsp) (Fin.natAdd s j)) = aExt j := by
  rw [extendOrthonormalZeroMeanFrame_def]
  have hidx : Fin.cast (Nat.add_sub_of_le hsp).symm
      (Fin.cast (Nat.add_sub_of_le hsp) (Fin.natAdd s j)) = Fin.natAdd s j := Fin.ext rfl
  rw [hidx, Fin.append_right]

/-- Orthonormality of `extendOrthonormalZeroMeanFrame hsp a₀ aExt` when $a_0$ and
$a_{\mathrm{ext}}$ are mutually orthogonal orthonormal tuples in $L^2(F)$. -/
theorem orthonormal_extendOrthonormalZeroMeanFrame (hsp : s ≤ p)
    {a₀ : Fin s → Lp ℝ 2 F} {aExt : Fin (p - s) → Lp ℝ 2 F}
    (ha₀ : Orthonormal ℝ a₀) (haExt : Orthonormal ℝ aExt) (horth : ∀ i j, ⟪a₀ i, aExt j⟫_ℝ = 0) :
    Orthonormal ℝ (extendOrthonormalZeroMeanFrame hsp a₀ aExt) := by
  have happ : Orthonormal ℝ (Fin.append a₀ aExt) := by
    refine ⟨?_, ?_⟩
    · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
      · rw [Fin.append_left]; exact ha₀.norm_eq_one i
      · rw [Fin.append_right]; exact haExt.norm_eq_one j
    · intro x y
      refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) x
      · refine Fin.addCases (fun i₂ hne ↦ ?_) (fun j₂ _ ↦ ?_) y
        · dsimp only; rw [Fin.append_left, Fin.append_left]
          exact ha₀.inner_eq_zero fun h ↦ hne (congrArg (Fin.castAdd (p - s)) h)
        · dsimp only; rw [Fin.append_left, Fin.append_right]; exact horth i₁ j₂
      · refine Fin.addCases (fun i₂ _ ↦ ?_) (fun j₂ hne ↦ ?_) y
        · dsimp only; rw [Fin.append_right, Fin.append_left, real_inner_comm]; exact horth i₂ j₁
        · dsimp only; rw [Fin.append_right, Fin.append_right]
          exact haExt.inner_eq_zero fun h ↦ hne (congrArg (Fin.natAdd s) h)
  exact happ.comp (Fin.cast (Nat.add_sub_of_le hsp).symm) (Fin.cast_injective _)

/-- Zero-mean preservation of `extendOrthonormalZeroMeanFrame` under a finite measure $F$ when
both $a_0$ and $a_{\mathrm{ext}}$ lie in `MeasureTheory.zeroMeanL2 F`. -/
theorem extendOrthonormalZeroMeanFrame_mem_zeroMeanL2 [IsFiniteMeasure F] (hsp : s ≤ p)
    {a₀ : Fin s → Lp ℝ 2 F} {aExt : Fin (p - s) → Lp ℝ 2 F}
    (ha₀_zero : ∀ i, a₀ i ∈ zeroMeanL2 F) (haExt_zero : ∀ j, aExt j ∈ zeroMeanL2 F) (k : Fin p) :
    extendOrthonormalZeroMeanFrame hsp a₀ aExt k ∈ zeroMeanL2 F := by
  rw [extendOrthonormalZeroMeanFrame_def]
  exact Fin.addCases (fun i ↦ by rw [Fin.append_left]; exact ha₀_zero i)
    (fun j ↦ by rw [Fin.append_right]; exact haExt_zero j)
    (Fin.cast (Nat.add_sub_of_le hsp).symm k)

/-- Complete verification of lower-dimensional reference score extension ($s \le p$): extending an
orthonormal zero-mean $s$-frame $a_0$ by a mutually orthogonal orthonormal zero-mean
$(p - s)$-frame $a_{\mathrm{ext}}$ produces an orthonormal $p$-frame in `MeasureTheory.zeroMeanL2 F`
agreeing with $a_0$ on the first $s$ coordinates. -/
theorem extendOrthonormalZeroMeanFrame_properties [IsFiniteMeasure F] (hsp : s ≤ p)
    {a₀ : Fin s → Lp ℝ 2 F} {aExt : Fin (p - s) → Lp ℝ 2 F}
    (ha₀ : Orthonormal ℝ a₀) (ha₀_zero : ∀ i, a₀ i ∈ zeroMeanL2 F)
    (haExt : Orthonormal ℝ aExt) (haExt_zero : ∀ j, aExt j ∈ zeroMeanL2 F)
    (horth : ∀ i j, ⟪a₀ i, aExt j⟫_ℝ = 0) :
    Orthonormal ℝ (extendOrthonormalZeroMeanFrame hsp a₀ aExt) ∧
      (∀ k : Fin p, extendOrthonormalZeroMeanFrame hsp a₀ aExt k ∈ zeroMeanL2 F) ∧
      ∀ i : Fin s, extendOrthonormalZeroMeanFrame hsp a₀ aExt (Fin.castLE hsp i) = a₀ i :=
  ⟨orthonormal_extendOrthonormalZeroMeanFrame hsp ha₀ haExt horth,
    extendOrthonormalZeroMeanFrame_mem_zeroMeanL2 hsp ha₀_zero haExt_zero,
    extendOrthonormalZeroMeanFrame_castLE hsp a₀ aExt⟩

/-- Applying `MeasureTheory.khmaladze2Iso` with an extended reference score frame
`extendOrthonormalZeroMeanFrame hsp a₀ aExt` maps every original reference score $a_{0, i}$
($i < s$) to $b_i$. -/
theorem khmaladze2Iso_apply_extended_score {G : Measure 𝒳}
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hFG : F ≪ G) (hGF : G ≪ F) (hsp : s ≤ p)
    {a₀ : Fin s → Lp ℝ 2 F} {aExt : Fin (p - s) → Lp ℝ 2 F} {b : Fin p → Lp ℝ 2 G}
    (ha₀ : Orthonormal ℝ a₀) (haExt : Orthonormal ℝ aExt)
    (horth : ∀ i j, ⟪a₀ i, aExt j⟫_ℝ = 0) (hb : Orthonormal ℝ b) (i : Fin s) :
    khmaladze2Iso hFG hGF (extendOrthonormalZeroMeanFrame hsp a₀ aExt) b (a₀ i) =
      b (Fin.castLE hsp i) := by
  have h_ext := orthonormal_extendOrthonormalZeroMeanFrame hsp ha₀ haExt horth
  conv_lhs => rw [← extendOrthonormalZeroMeanFrame_castLE hsp a₀ aExt i]
  exact khmaladze2Iso_apply_score hFG hGF h_ext hb (Fin.castLE hsp i)

end LowerDimScoreExtension
end KhmaladzeBasisAndAsymptotics

end Papers.arxiv_2508_01973
