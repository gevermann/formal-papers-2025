module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip S. Chodrow, "Equivalence of
   Informations Characterizes Bregman Divergences", arXiv:2501.02104 (v1),
   https://arxiv.org/abs/2501.02104. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Papers.arxiv_2501_02104.Main

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Examples, Centroid Loss, Joint Witnesses, and Source Discrepancy Counterexamples

This module formalizes the canonical examples, mutual-information identities, clustering
discussion, intended-domain joint hypothesis witnesses, uniqueness specializations of the main
characterization theorem, and compiling source-errata counterexamples from Philip S. Chodrow's
preprint *Equivalence of Informations Characterizes Bregman Divergences* (`arXiv:2501.02104v1`).

## Main declarations

- **Mahalanobis and squared Euclidean divergences**:
  `Papers.arxiv_2501_02104.mahalanobisPotential`,
  `Papers.arxiv_2501_02104.mahalanobisDiv`,
  `Papers.arxiv_2501_02104.hasFDerivAt_mahalanobisPotential`,
  `Papers.arxiv_2501_02104.differentiable_mahalanobisPotential`,
  `Papers.arxiv_2501_02104.bregmanDivergence_mahalanobisPotential`,
  `Papers.arxiv_2501_02104.bregmanDivOn_mahalanobisPotential`,
  `Papers.arxiv_2501_02104.strictConvexOn_mahalanobisPotential`,
  `Papers.arxiv_2501_02104.isDivergenceOn_mahalanobisDiv`,
  `Papers.arxiv_2501_02104.informationEquivalence_mahalanobisDiv`,
  `Papers.arxiv_2501_02104.mahalanobisDiv_unique_of_informationEquivalence`,
  `Papers.arxiv_2501_02104.mahalanobisPotential_one`,
  `Papers.arxiv_2501_02104.mahalanobisDiv_one_eq_half_norm_sq`,
  `Papers.arxiv_2501_02104.euclidean_information_agreement`,
  `Papers.arxiv_2501_02104.euclideanSpace_information_agreement`.
- **Negative entropy, KL divergence, and mutual information on the probability simplex**:
  `Papers.arxiv_2501_02104.probSimplex`,
  `Papers.arxiv_2501_02104.convex_probSimplex`,
  `Papers.arxiv_2501_02104.interior_probSimplex_eq_empty`,
  `Papers.arxiv_2501_02104.intrinsicInterior_probSimplex`,
  `Papers.arxiv_2501_02104.negEntropy`,
  `Papers.arxiv_2501_02104.klSimplexDiv`,
  `Papers.arxiv_2501_02104.klSimplexDiv_self`,
  `Papers.arxiv_2501_02104.strictConvexOn_negEntropy`,
  `Papers.arxiv_2501_02104.hasFDerivAt_negEntropy`,
  `Papers.arxiv_2501_02104.bregmanDivOn_negEntropy`,
  `Papers.arxiv_2501_02104.isRelIntDivergenceOn_klSimplexDiv`,
  `Papers.arxiv_2501_02104.informationEquivalence_klSimplexDiv`,
  `Papers.arxiv_2501_02104.klSimplexDiv_unique_of_informationEquivalence`,
  `Papers.arxiv_2501_02104.jointPMF`,
  `Papers.arxiv_2501_02104.jointMeasure`,
  `Papers.arxiv_2501_02104.prodMarginalMeasure`,
  `Papers.arxiv_2501_02104.jensenGapInfo_negEntropy_eq_conditionalEntropy_sub`,
  `Papers.arxiv_2501_02104.klDiv_jointMeasure_prodMarginalMeasure_eq_ofReal_jensenGapInfo`,
  `Papers.arxiv_2501_02104.klDiv_jointMeasure_prodMarginalMeasure_eq_ofReal_divergenceInfo`.
- **Centroid loss**:
  `Papers.arxiv_2501_02104.centroidLoss`,
  `Papers.arxiv_2501_02104.centroidLoss_pairwise_merge_lt_iff_strictConvexOn`,
  `Papers.arxiv_2501_02104.centroidLoss_eq_jensenGapInfo_of_const_zero`.
- **Joint hypothesis witnesses and compiling errata counterexamples**:
  `Papers.arxiv_2501_02104.exists_mahalanobis_joint_hypotheses`,
  `Papers.arxiv_2501_02104.exists_probSimplex_kl_joint_hypotheses`,
  `Papers.arxiv_2501_02104.erratum_mahalanobis_half_factor_counterexample`,
  `Papers.arxiv_2501_02104.erratum_probSimplex_empty_interior`,
  `Papers.arxiv_2501_02104.erratum_section3_domain_omission_counterexamples`.

## Source correspondence

- `content.tex` (`arXiv:2501.02104v1`):
  - Section 1, Mahalanobis & Euclidean examples (`content.tex:9–12`):
    `mahalanobisPotential`, `mahalanobisDiv`, `bregmanDivergence_mahalanobisPotential`,
    `mahalanobisPotential_one`, `mahalanobisDiv_one_eq_half_norm_sq`.
  - Section 1, KL & probability simplex (`content.tex:13–18`):
    `probSimplex`, `intrinsicInterior_probSimplex`, `negEntropy`, `klSimplexDiv`,
    `bregmanDivOn_negEntropy`, `isRelIntDivergenceOn_klSimplexDiv`,
    `informationEquivalence_klSimplexDiv`.
  - Section 2, Eq. `\label{eq:euclidean-agreement}` (`content.tex:90–95`):
    `euclidean_information_agreement`, `euclideanSpace_information_agreement`.
  - Section 2, mutual information formulas (`content.tex:97–111`):
    `jensenGapInfo_negEntropy_eq_conditionalEntropy_sub`,
    `klDiv_jointMeasure_prodMarginalMeasure_eq_ofReal_jensenGapInfo`,
    `klDiv_jointMeasure_prodMarginalMeasure_eq_ofReal_divergenceInfo`.
  - Section 4, clustering/quantization centroid loss (`content.tex:291–298`):
    `centroidLoss`, `centroidLoss_pairwise_merge_lt_iff_strictConvexOn`,
    `centroidLoss_eq_jensenGapInfo_of_const_zero`.

## Formalization Notes

- `content.tex` (`arXiv:2501.02104v1`):
  1. Lines 9–10 write $\phi(\mathbf{x}) = \frac{1}{2}\mathbf{x}^T \mathbf{W} \mathbf{x}$ while
     omitting the $\frac{1}{2}$ factor in $d_\phi(\mathbf{x}_1, \mathbf{x}_2) =
     (\mathbf{x}_1 - \mathbf{x}_2)^T \mathbf{W} (\mathbf{x}_1 - \mathbf{x}_2)$ (witnessed in
     `erratum_mahalanobis_half_factor_counterexample`).
  2. Line 127 writes $\mathbf{y} \in \mathrm{int}\;\mathcal{C}$ instead of the relative interior
     $\mathcal{C}_*$; for $\mathcal{C} = \Delta^2$ (`probSimplex 2`), the ambient interior is
     empty while the relative interior is nonempty (witnessed in
     `erratum_probSimplex_empty_interior`).
  3. Lines 156–244 omit domain-membership / neighborhood restrictions for
     $g_{\mathbf{y}}(\mathbf{v}) = f(\mathbf{v} + \mathbf{y}, \mathbf{y})$ when $\mathcal{C}
     \subsetneq \mathbb{R}^\ell$ (witnessed on $\mathcal{C} = [0, 1]$ in
     `erratum_section3_domain_omission_counterexamples`).
-/

@[expose] public section

open Set Finset MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2501_02104

section Mahalanobis

variable {ℓ : ℕ}

/-- The quadratic Mahalanobis potential
`(1 / 2 : ℝ) * dotProduct x.ofLp (W *ᵥ x.ofLp)` on `EuclideanSpace ℝ (Fin ℓ)`. -/
noncomputable def mahalanobisPotential (W : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (x : EuclideanSpace ℝ (Fin ℓ)) : ℝ :=
  (1 / 2 : ℝ) * dotProduct x.ofLp (W *ᵥ x.ofLp)

/-- Definitional unfolding of `mahalanobisPotential`. -/
theorem mahalanobisPotential_def (W : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    mahalanobisPotential W = fun x ↦ (1 / 2 : ℝ) * dotProduct x.ofLp (W *ᵥ x.ofLp) :=
  rfl

/-- Pointwise evaluation of `mahalanobisPotential`. -/
theorem mahalanobisPotential_apply (W : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (x : EuclideanSpace ℝ (Fin ℓ)) :
    mahalanobisPotential W x = (1 / 2 : ℝ) * dotProduct x.ofLp (W *ᵥ x.ofLp) :=
  rfl

/-- Half the squared Mahalanobis distance
`(1 / 2 : ℝ) * dotProduct (x - y).ofLp (W *ᵥ (x - y).ofLp)` on `EuclideanSpace ℝ (Fin ℓ)`. -/
noncomputable def mahalanobisDiv (W : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (x y : EuclideanSpace ℝ (Fin ℓ)) : ℝ :=
  (1 / 2 : ℝ) * dotProduct (x - y).ofLp (W *ᵥ (x - y).ofLp)

/-- Definitional unfolding of `mahalanobisDiv`. -/
theorem mahalanobisDiv_def (W : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    mahalanobisDiv W = fun x y ↦ (1 / 2 : ℝ) * dotProduct (x - y).ofLp (W *ᵥ (x - y).ofLp) :=
  rfl

/-- Pointwise evaluation of `mahalanobisDiv`. -/
theorem mahalanobisDiv_apply (W : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (x y : EuclideanSpace ℝ (Fin ℓ)) :
    mahalanobisDiv W x y = (1 / 2 : ℝ) * dotProduct (x - y).ofLp (W *ᵥ (x - y).ofLp) :=
  rfl

/-- The Mahalanobis divergence vanishes identically on the diagonal. -/
@[simp, grind =]
theorem mahalanobisDiv_self (W : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (x : EuclideanSpace ℝ (Fin ℓ)) :
    mahalanobisDiv W x x = 0 := by
  simp [mahalanobisDiv_apply]

private lemma dotProduct_mulVec_comm_of_isHermitian {W : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hW : W.IsHermitian) (u v : Fin ℓ → ℝ) :
    dotProduct u (W *ᵥ v) = dotProduct (W *ᵥ u) v := by
  simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : W j i = W i j := by
    have h := congrFun (congrFun hW.eq i) j
    simpa [Matrix.conjTranspose_apply] using h
  rw [hsym]
  ring

private lemma hasFDerivAt_mahalanobisPotential_aux (W : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (y : EuclideanSpace ℝ (Fin ℓ)) :
    HasFDerivAt (mahalanobisPotential W)
      ((1 / 2 : ℝ) • ∑ i : Fin ℓ,
        (y i • (∑ j : Fin ℓ, W i j • EuclideanSpace.proj (𝕜 := ℝ) j) +
          (∑ j : Fin ℓ, W i j * y j) • EuclideanSpace.proj (𝕜 := ℝ) i))
      y := by
  have hterm : ∀ i : Fin ℓ,
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin ℓ) ↦ x i * ∑ j : Fin ℓ, W i j * x j)
        (y i • (∑ j : Fin ℓ, W i j • EuclideanSpace.proj (𝕜 := ℝ) j) +
          (∑ j : Fin ℓ, W i j * y j) • EuclideanSpace.proj (𝕜 := ℝ) i)
        y := by
    intro i
    have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin ℓ) ↦ x i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have hrow : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin ℓ) ↦ ∑ j : Fin ℓ, W i j * x j)
        (∑ j : Fin ℓ, W i j • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hconst := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt (x := y)).const_smul (W i j)
      convert hconst using 1
      ext x
      simp [smul_eq_mul]
    exact hproj.mul hrow
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  have hsmul := hsum.const_smul (1 / 2 : ℝ)
  convert hsmul using 1
  ext x
  simp [mahalanobisPotential_apply, dotProduct, Matrix.mulVec_apply_eq_sum]

/-- For a positive definite matrix `W`, the Fréchet derivative of `mahalanobisPotential W` at `y`
is given by inner product with `WithLp.toLp 2 (W *ᵥ y.ofLp)`. -/
theorem hasFDerivAt_mahalanobisPotential {W : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hW : W.PosDef)
    (y : EuclideanSpace ℝ (Fin ℓ)) :
    HasFDerivAt (mahalanobisPotential W)
      (innerSL ℝ (WithLp.toLp 2 (W *ᵥ y.ofLp))) y := by
  refine (hasFDerivAt_mahalanobisPotential_aux W y).congr_fderiv ?_
  ext h
  simp only [smul_apply, sum_apply, add_apply, EuclideanSpace.coe_proj, innerSL_apply_apply,
    smul_eq_mul]
  have hsym := dotProduct_mulVec_comm_of_isHermitian hW.isHermitian y.ofLp h.ofLp
  have hL : dotProduct y.ofLp (W *ᵥ h.ofLp) =
      ∑ i : Fin ℓ, y i * ∑ j : Fin ℓ, W i j * h j := by
    simp [dotProduct, Matrix.mulVec_apply_eq_sum]
  have hR : dotProduct (W *ᵥ y.ofLp) h.ofLp =
      ∑ i : Fin ℓ, (∑ j : Fin ℓ, W i j * y j) * h i := by
    simp [dotProduct, Matrix.mulVec_apply_eq_sum]
  have hinner : ⟪WithLp.toLp 2 (W *ᵥ y.ofLp), h⟫_ℝ =
      ∑ i : Fin ℓ, (∑ j : Fin ℓ, W i j * y j) * h i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec_apply_eq_sum, mul_comm]
  rw [hinner, Finset.sum_add_distrib, ← hL, ← hR, hsym]
  ring

/-- `mahalanobisPotential W` is everywhere Fréchet differentiable for any matrix `W`. -/
theorem differentiable_mahalanobisPotential (W : Matrix (Fin ℓ) (Fin ℓ) ℝ) :
    Differentiable ℝ (mahalanobisPotential W) :=
  fun y ↦ (hasFDerivAt_mahalanobisPotential_aux W y).differentiableAt

/-- For positive definite `W`, the ambient Bregman divergence of `mahalanobisPotential W` equals
`mahalanobisDiv W`. -/
theorem bregmanDivergence_mahalanobisPotential {W : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hW : W.PosDef)
    (x y : EuclideanSpace ℝ (Fin ℓ)) :
    bregmanDivergence (mahalanobisPotential W) x y = mahalanobisDiv W x y := by
  rw [(hasFDerivAt_mahalanobisPotential hW y).bregmanDivergence_eq x,
    mahalanobisPotential_apply, mahalanobisPotential_apply, mahalanobisDiv_apply,
    innerSL_apply_apply]
  have hinner : ⟪WithLp.toLp 2 (W *ᵥ y.ofLp), x - y⟫_ℝ =
      dotProduct (W *ᵥ y.ofLp) (x - y).ofLp := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [hinner]
  have hsub : (x - y).ofLp = x.ofLp - y.ofLp := rfl
  have h1 : dotProduct (W *ᵥ y.ofLp) x.ofLp = dotProduct x.ofLp (W *ᵥ y.ofLp) :=
    dotProduct_comm _ _
  have h2 : dotProduct (W *ᵥ y.ofLp) y.ofLp = dotProduct y.ofLp (W *ᵥ y.ofLp) :=
    dotProduct_comm _ _
  have h3 : dotProduct y.ofLp (W *ᵥ x.ofLp) = dotProduct x.ofLp (W *ᵥ y.ofLp) := by
    rw [dotProduct_mulVec_comm_of_isHermitian hW.isHermitian, dotProduct_comm]
  rw [hsub, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    h1, h2, h3]
  ring

/-- On `Set.univ`, the intrinsic Bregman divergence `bregmanDivOn Set.univ (mahalanobisPotential W)`
equals `mahalanobisDiv W` when `W` is positive definite. -/
theorem bregmanDivOn_mahalanobisPotential {W : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hW : W.PosDef)
    (x y : EuclideanSpace ℝ (Fin ℓ)) :
    bregmanDivOn Set.univ (mahalanobisPotential W) x y = mahalanobisDiv W x y := by
  rw [bregmanDivOn_eq_bregmanDivergence (subset_affineSpan ℝ Set.univ (mem_univ x))
    (subset_affineSpan ℝ Set.univ (mem_univ y)) (differentiable_mahalanobisPotential W y),
    bregmanDivergence_mahalanobisPotential hW x y]

/-- For positive definite `W`, `mahalanobisPotential W` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_mahalanobisPotential {W : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hW : W.PosDef) :
    StrictConvexOn ℝ Set.univ (mahalanobisPotential W) := by
  rw [strictConvexOn_univ_iff_bregmanDivergence_pos (differentiable_mahalanobisPotential W)]
  intro x y hxy
  rw [bregmanDivergence_mahalanobisPotential hW x y, mahalanobisDiv_apply]
  have hne : (x - y).ofLp ≠ 0 := fun h ↦ hxy (sub_eq_zero.mp (WithLp.ofLp_injective _ h))
  have hpos := hW.dotProduct_mulVec_pos hne
  simpa using mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hpos

/-- For positive definite `W`, `mahalanobisDiv W` is a divergence on `Set.univ`. -/
theorem isDivergenceOn_mahalanobisDiv {W : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hW : W.PosDef) :
    IsDivergenceOn Set.univ (mahalanobisDiv W) := by
  rw [isDivergenceOn_iff]
  intro x _ y _
  by_cases hxy : x = y
  · subst hxy
    simp
  · have hne : (x - y).ofLp ≠ 0 := fun h ↦ hxy (sub_eq_zero.mp (WithLp.ofLp_injective _ h))
    have hpos : 0 < mahalanobisDiv W x y := by
      rw [mahalanobisDiv_apply]
      simpa using mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (hW.dotProduct_mulVec_pos hne)
    exact ⟨hpos.le, ⟨fun h ↦ absurd h hpos.ne', fun h ↦ absurd h hxy⟩⟩

/-- For positive definite `W`, the pair `(mahalanobisPotential W, mahalanobisDiv W)` satisfies
information equivalence on `Set.univ`. -/
theorem informationEquivalence_mahalanobisDiv {W : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hW : W.PosDef) :
    InformationEquivalence Set.univ (mahalanobisPotential W) (mahalanobisDiv W) := by
  rw [informationEquivalence_iff]
  intro n μ X hμ₀ hμ₁ hX hy
  have h := (informationEquivalence_bregmanDivergence
    (fun y _ ↦ differentiable_mahalanobisPotential W y)) μ X hμ₀ hμ₁ hX hy
  rw [h, divergenceInfo_def, divergenceInfo_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bregmanDivergence_mahalanobisPotential hW]

/-- Uniqueness characterization for `mahalanobisDiv W`: any divergence `d` on `Set.univ`
satisfying information equivalence with `mahalanobisPotential W` coincides everywhere with
`mahalanobisDiv W`. -/
theorem mahalanobisDiv_unique_of_informationEquivalence {W : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hW : W.PosDef) {d : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ) → ℝ}
    (hd : IsDivergenceOn Set.univ d)
    (hIE : InformationEquivalence Set.univ (mahalanobisPotential W) d) :
    ∀ x y : EuclideanSpace ℝ (Fin ℓ), d x y = mahalanobisDiv W x y := by
  intro x y
  rw [← bregmanDivOn_mahalanobisPotential hW x y]
  exact thm_main (strictConvexOn_mahalanobisPotential hW)
    (fun z _ ↦ (differentiable_mahalanobisPotential W z).differentiableWithinAt) hd hIE
    x (mem_univ x) y (by simp)

/-- For the identity matrix `W = 1`, `mahalanobisPotential 1 x` equals `(1 / 2 : ℝ) * ‖x‖ ^ 2`. -/
@[grind =]
theorem mahalanobisPotential_one (x : EuclideanSpace ℝ (Fin ℓ)) :
    mahalanobisPotential (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [mahalanobisPotential_apply, Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- For the identity matrix `W = 1`, `mahalanobisDiv 1 x y` equals
`(1 / 2 : ℝ) * ‖x - y‖ ^ 2`. -/
@[grind =]
theorem mahalanobisDiv_one_eq_half_norm_sq (x y : EuclideanSpace ℝ (Fin ℓ)) :
    mahalanobisDiv (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) x y = (1 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [mahalanobisDiv_apply, Matrix.one_mulVec, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- Squared Euclidean information-equivalence identity in any real inner product space `H` for
affine weights `∑ i, μ i = 1`. -/
theorem euclidean_information_agreement {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Fintype ι] {μ : ι → ℝ} (hμ₁ : ∑ i, μ i = 1) (X : ι → H) :
    (∑ i, μ i * ‖X i‖ ^ 2) - ‖∑ i, μ i • X i‖ ^ 2 =
      ∑ i, μ i * ‖X i - ∑ j, μ j • X j‖ ^ 2 := by
  have heq := jensenGapInfo_eq_divergenceInfo_bregmanDivOn
    (C := (Set.univ : Set H)) (φ := fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
    (fun y _ ↦ (hasFDerivAt_half_norm_sq y).differentiableAt.differentiableWithinAt)
    (X := X) hμ₁ (fun _ ↦ mem_univ _) (by simp)
  rw [jensenGapInfo_def, divergenceInfo_def] at heq
  have hrhs :
      (∑ i, μ i * bregmanDivOn Set.univ (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (X i)
          (∑ j, μ j • X j)) =
        ∑ i, μ i * ((1 / 2 : ℝ) * ‖X i - ∑ j, μ j • X j‖ ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bregmanDivOn_eq_bregmanDivergence (subset_affineSpan ℝ Set.univ (mem_univ (X i)))
      (subset_affineSpan ℝ Set.univ (mem_univ (∑ j, μ j • X j)))
      (hasFDerivAt_half_norm_sq _).differentiableAt, bregmanDivergence_half_norm_sq]
  rw [hrhs] at heq
  have h2 := congrArg (2 * ·) heq
  simp only [mul_sub, Finset.mul_sum] at h2
  convert h2 using 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · ring
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Squared Euclidean information-equivalence identity specialized to `EuclideanSpace ℝ (Fin ℓ)`. -/
theorem euclideanSpace_information_agreement {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    (hμ₁ : ∑ i, μ i = 1) (X : ι → EuclideanSpace ℝ (Fin ℓ)) :
    (∑ i, μ i * ‖X i‖ ^ 2) - ‖∑ i, μ i • X i‖ ^ 2 =
      ∑ i, μ i * ‖X i - ∑ j, μ j • X j‖ ^ 2 :=
  euclidean_information_agreement hμ₁ X

end Mahalanobis

section ProbSimplexKL

/-- The standard probability simplex of dimension `ℓ - 1` embedded in `EuclideanSpace ℝ (Fin ℓ)`. -/
def probSimplex (ℓ : ℕ) : Set (EuclideanSpace ℝ (Fin ℓ)) :=
  {p | ProbabilityTheory.IsProbDist p.ofLp}

/-- Definitional unfolding of `probSimplex`. -/
theorem probSimplex_def (ℓ : ℕ) :
    probSimplex ℓ = {p | ProbabilityTheory.IsProbDist p.ofLp} :=
  rfl

/-- Membership characterization for `probSimplex`. -/
@[simp, grind =]
theorem mem_probSimplex_iff {ℓ : ℕ} {p : EuclideanSpace ℝ (Fin ℓ)} :
    p ∈ probSimplex ℓ ↔ ProbabilityTheory.IsProbDist p.ofLp :=
  Iff.rfl

/-- The probability simplex `probSimplex ℓ` is convex. -/
theorem convex_probSimplex (ℓ : ℕ) : Convex ℝ (probSimplex ℓ) := by
  intro p hp q hq a b ha hb hab
  rw [mem_probSimplex_iff, ProbabilityTheory.isProbDist_iff] at hp hq ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

/-- The ambient topological interior of `probSimplex ℓ` is empty whenever `0 < ℓ`. -/
theorem interior_probSimplex_eq_empty {ℓ : ℕ} (hℓ : 0 < ℓ) :
    interior (probSimplex ℓ) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  have hp_mem : p ∈ probSimplex ℓ := interior_subset hp
  let i₀ : Fin ℓ := ⟨0, hℓ⟩
  let v : EuclideanSpace ℝ (Fin ℓ) := EuclideanSpace.single i₀ 1
  have hcont : Continuous fun t : ℝ ↦ p + t • v := by fun_prop
  have hev : ∀ᶠ t in nhds (0 : ℝ), p + t • v ∈ probSimplex ℓ := by
    refine (hcont.tendsto' 0 p (by simp)).eventually ?_
    exact Filter.mem_of_superset (isOpen_interior.mem_nhds hp) fun _ ht ↦ interior_subset ht
  obtain ⟨t, ht_mem, ht_pos⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  rw [mem_probSimplex_iff, ProbabilityTheory.isProbDist_iff] at hp_mem ht_mem
  have hsum : ∑ i : Fin ℓ, (p + t • v) i = (∑ i : Fin ℓ, p i) + t * ∑ i : Fin ℓ, v i := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
  have hvsum : ∑ i : Fin ℓ, v i = 1 := by
    simp [v, PiLp.single_apply]
  rw [hp_mem.2, ht_mem.2, hvsum, mul_one] at hsum
  have htz : t = 0 := by linarith
  exact (Set.mem_Ioi.mp ht_pos).ne' htz

private lemma sum_eq_one_of_mem_affineSpan_probSimplex {ℓ : ℕ} {q : EuclideanSpace ℝ (Fin ℓ)}
    (hq : q ∈ affineSpan ℝ (probSimplex ℓ)) :
    ∑ i : Fin ℓ, q i = 1 := by
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin ℓ)) :=
    { carrier := {x | ∑ i : Fin ℓ, x i = 1}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
        simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_sub_distrib] at hp₁ hp₂ hp₃ ⊢
        rw [hp₁, hp₂, hp₃]
        ring }
  have hsub : probSimplex ℓ ⊆ (H : Set (EuclideanSpace ℝ (Fin ℓ))) :=
    fun _ hx ↦ hx.sum_eq_one
  exact (affineSpan_le.mpr hsub) hq

/-- The intrinsic interior of `probSimplex ℓ` consists precisely of probability vectors with
strictly positive coordinates. -/
theorem intrinsicInterior_probSimplex (ℓ : ℕ) :
    intrinsicInterior ℝ (probSimplex ℓ) =
      {p | ProbabilityTheory.IsProbDist p.ofLp ∧ ∀ i, 0 < p i} := by
  ext p
  constructor
  · intro hp
    have hp_mem : p ∈ probSimplex ℓ := intrinsicInterior_subset hp
    refine ⟨hp_mem, fun i ↦ ?_⟩
    by_contra! hle
    have hpi0 : p i = 0 := le_antisymm hle (hp_mem.nonneg i)
    obtain ⟨k, hk_pos⟩ := hp_mem.exists_pos
    have hk_mem : EuclideanSpace.single k (1 : ℝ) ∈ probSimplex ℓ := by
      simpa [mem_probSimplex_iff] using ProbabilityTheory.isProbDist_pi_single k
    have hi_mem : EuclideanSpace.single i (1 : ℝ) ∈ probSimplex ℓ := by
      simpa [mem_probSimplex_iff] using ProbabilityTheory.isProbDist_pi_single i
    let v : EuclideanSpace ℝ (Fin ℓ) :=
      EuclideanSpace.single k 1 - EuclideanSpace.single i 1
    have hv_dir : v ∈ (affineSpan ℝ (probSimplex ℓ)).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hk_mem)
        (subset_affineSpan ℝ _ hi_mem)
    obtain ⟨ε, hε_mem, hε_pos⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hp hv_dir).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
    have hki : k ≠ i := fun h ↦ by subst h; linarith
    have hnonneg := hε_mem.nonneg i
    have hcoord : (p + ε • v) i = -ε := by
      simp [v, hpi0, hki]
    rw [hcoord] at hnonneg
    linarith [Set.mem_Ioi.mp hε_pos]
  · rintro ⟨hp, hpos⟩
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ _ hp, ?_⟩
    let U : Set (EuclideanSpace ℝ (Fin ℓ)) := ⋂ i : Fin ℓ, {q | 0 < q i}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    have hpU : p ∈ U := Set.mem_iInter.mpr hpos
    refine Filter.mem_of_superset (hU_open.mem_nhds hpU) fun q hqU hq_span ↦ ?_
    rw [mem_probSimplex_iff, ProbabilityTheory.isProbDist_iff]
    refine ⟨fun i ↦ (Set.mem_iInter.mp hqU i).le,
      sum_eq_one_of_mem_affineSpan_probSimplex hq_span⟩

/-- Negative Shannon entropy `∑ i, p i * Real.log (p i)` on `EuclideanSpace ℝ (Fin ℓ)`. -/
noncomputable def negEntropy {ℓ : ℕ} (p : EuclideanSpace ℝ (Fin ℓ)) : ℝ :=
  ∑ i : Fin ℓ, p i * Real.log (p i)

/-- Definitional unfolding of `negEntropy`. -/
theorem negEntropy_def {ℓ : ℕ} (p : EuclideanSpace ℝ (Fin ℓ)) :
    negEntropy p = ∑ i : Fin ℓ, p i * Real.log (p i) :=
  rfl

/-- Discrete Kullback–Leibler divergence `∑ i, p i * Real.log (p i / q i)` on
`EuclideanSpace ℝ (Fin ℓ)`. -/
noncomputable def klSimplexDiv {ℓ : ℕ} (p q : EuclideanSpace ℝ (Fin ℓ)) : ℝ :=
  ∑ i : Fin ℓ, p i * Real.log (p i / q i)

/-- Definitional unfolding of `klSimplexDiv`. -/
theorem klSimplexDiv_def {ℓ : ℕ} (p q : EuclideanSpace ℝ (Fin ℓ)) :
    klSimplexDiv p q = ∑ i : Fin ℓ, p i * Real.log (p i / q i) :=
  rfl

/-- The simplex KL divergence vanishes identically on the diagonal. -/
@[simp, grind =]
theorem klSimplexDiv_self {ℓ : ℕ} (p : EuclideanSpace ℝ (Fin ℓ)) :
    klSimplexDiv p p = 0 := by
  rw [klSimplexDiv_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hpi : p i = 0
  · simp [hpi]
  · simp [div_self hpi]

/-- `negEntropy` is strictly convex on `probSimplex ℓ`. -/
theorem strictConvexOn_negEntropy (ℓ : ℕ) :
    StrictConvexOn ℝ (probSimplex ℓ) negEntropy := by
  refine ⟨convex_probSimplex ℓ, fun p hp q hq hpq a b ha hb hab ↦ ?_⟩
  have hne : ∃ i₀ : Fin ℓ, p i₀ ≠ q i₀ := by
    by_contra! h
    exact hpq (WithLp.ofLp_injective _ (funext h))
  obtain ⟨i₀, hi₀⟩ := hne
  simp only [negEntropy_def, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (hp.nonneg i))
      (Set.mem_Ici.mpr (hq.nonneg i)) ha.le hb.le hab
    simpa [smul_eq_mul] using hconv
  · have hlt := Real.strictConvexOn_mul_log.2 (Set.mem_Ici.mpr (hp.nonneg i₀))
      (Set.mem_Ici.mpr (hq.nonneg i₀)) hi₀ ha hb hab
    simpa [smul_eq_mul] using hlt

/-- At any `y ∈ intrinsicInterior ℝ (probSimplex ℓ)`, `negEntropy` has Fréchet derivative
`∑ i, (Real.log (y i) + 1) • EuclideanSpace.proj i`. -/
theorem hasFDerivAt_negEntropy {ℓ : ℕ} {y : EuclideanSpace ℝ (Fin ℓ)}
    (hy : y ∈ intrinsicInterior ℝ (probSimplex ℓ)) :
    HasFDerivAt negEntropy
      (∑ i : Fin ℓ, (Real.log (y i) + 1) • EuclideanSpace.proj (𝕜 := ℝ) i) y := by
  rw [intrinsicInterior_probSimplex] at hy
  refine HasFDerivAt.fun_sum fun i _ ↦ ?_
  have hderiv := Real.hasDerivAt_mul_log (hy.2 i).ne'
  exact hderiv.comp_hasFDerivAt y (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

/-- `negEntropy` is Fréchet differentiable at every `y ∈ intrinsicInterior ℝ (probSimplex ℓ)`. -/
theorem differentiableAt_negEntropy {ℓ : ℕ} {y : EuclideanSpace ℝ (Fin ℓ)}
    (hy : y ∈ intrinsicInterior ℝ (probSimplex ℓ)) :
    DifferentiableAt ℝ negEntropy y :=
  (hasFDerivAt_negEntropy hy).differentiableAt

/-- `negEntropy` is differentiable within `probSimplex ℓ` at every
`y ∈ intrinsicInterior ℝ (probSimplex ℓ)`. -/
theorem differentiableWithinAt_negEntropy {ℓ : ℕ} {y : EuclideanSpace ℝ (Fin ℓ)}
    (hy : y ∈ intrinsicInterior ℝ (probSimplex ℓ)) :
    DifferentiableWithinAt ℝ negEntropy (probSimplex ℓ) y :=
  (differentiableAt_negEntropy hy).differentiableWithinAt

/-- On `probSimplex ℓ × intrinsicInterior ℝ (probSimplex ℓ)`, the intrinsic Bregman divergence
generated by `negEntropy` coincides with `klSimplexDiv`. -/
theorem bregmanDivOn_negEntropy {ℓ : ℕ} {x y : EuclideanSpace ℝ (Fin ℓ)}
    (hx : x ∈ probSimplex ℓ) (hy : y ∈ intrinsicInterior ℝ (probSimplex ℓ)) :
    bregmanDivOn (probSimplex ℓ) negEntropy x y = klSimplexDiv x y := by
  have hy_mem : y ∈ probSimplex ℓ := intrinsicInterior_subset hy
  have hy_pos : ∀ i : Fin ℓ, 0 < y i := by
    rw [intrinsicInterior_probSimplex] at hy
    exact hy.2
  rw [bregmanDivOn_eq_of_hasFDerivWithinAt hx hy (hasFDerivAt_negEntropy hy).hasFDerivWithinAt,
    negEntropy_def, negEntropy_def, klSimplexDiv_def]
  simp only [sum_apply, smul_apply, EuclideanSpace.coe_proj, PiLp.sub_apply, smul_eq_mul]
  have hsum_xy : ∑ i : Fin ℓ, (x i - y i) = 0 := by
    rw [Finset.sum_sub_distrib, hx.sum_eq_one, hy_mem.sum_eq_one, sub_self]
  rw [← add_zero ((∑ i : Fin ℓ, x i * Real.log (x i)) -
      (∑ i : Fin ℓ, y i * Real.log (y i)) -
      ∑ i : Fin ℓ, (Real.log (y i) + 1) * (x i - y i)),
    ← hsum_xy, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxi : x i = 0
  · simp [hxi]
    ring
  · rw [Real.log_div hxi (hy_pos i).ne']
    ring

/-- `klSimplexDiv` is a relative-interior divergence on `probSimplex ℓ`. -/
theorem isRelIntDivergenceOn_klSimplexDiv (ℓ : ℕ) :
    IsRelIntDivergenceOn (probSimplex ℓ) klSimplexDiv := by
  rw [isRelIntDivergenceOn_iff]
  intro x hx y hy
  rw [← bregmanDivOn_negEntropy hx hy]
  exact isRelIntDivergenceOn_bregmanDivOn (strictConvexOn_negEntropy ℓ)
    (fun _ hz ↦ differentiableWithinAt_negEntropy hz) x hx y hy

/-- `(negEntropy, klSimplexDiv)` satisfies information equivalence on `probSimplex ℓ`. -/
theorem informationEquivalence_klSimplexDiv (ℓ : ℕ) :
    InformationEquivalence (probSimplex ℓ) negEntropy klSimplexDiv :=
  (bregmanAgreement (strictConvexOn_negEntropy ℓ)
    (fun _ hz ↦ differentiableWithinAt_negEntropy hz)
    (fun _ hx _ hy ↦ (bregmanDivOn_negEntropy hx hy).symm)).2

/-- Uniqueness characterization for `klSimplexDiv`: any relative-interior divergence `d` on
`probSimplex ℓ` satisfying information equivalence with `negEntropy` coincides with `klSimplexDiv`
on `probSimplex ℓ × intrinsicInterior ℝ (probSimplex ℓ)`. -/
theorem klSimplexDiv_unique_of_informationEquivalence (ℓ : ℕ)
    {d : EuclideanSpace ℝ (Fin ℓ) → EuclideanSpace ℝ (Fin ℓ) → ℝ}
    (hd : IsRelIntDivergenceOn (probSimplex ℓ) d)
    (hIE : InformationEquivalence (probSimplex ℓ) negEntropy d) :
    ∀ x ∈ probSimplex ℓ, ∀ y ∈ intrinsicInterior ℝ (probSimplex ℓ),
      d x y = klSimplexDiv x y := by
  intro x hx y hy
  rw [← bregmanDivOn_negEntropy hx hy]
  exact thm_main_relInt (strictConvexOn_negEntropy ℓ)
    (fun _ hz ↦ differentiableWithinAt_negEntropy hz) hd hIE x hx y hy

section MutualInformation

/-- The joint probability mass function on `Fin k × Fin ℓ` with entries `μ i * X i j`. -/
noncomputable def jointPMF {k ℓ : ℕ} {μ : Fin k → ℝ} (hμ : ProbabilityTheory.IsProbDist μ)
    {X : Fin k → EuclideanSpace ℝ (Fin ℓ)} (hX : ∀ i, X i ∈ probSimplex ℓ) :
    PMF (Fin k × Fin ℓ) :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (μ z.1 * X z.1 z.2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦
        mul_nonneg (hμ.nonneg z.1) ((hX z.1).nonneg z.2),
      Fintype.sum_prod_type]
    have h1 : (∑ i : Fin k, ∑ j : Fin ℓ, μ i * X i j) = 1 := by
      simp_rw [← Finset.mul_sum, fun i ↦ (hX i).sum_eq_one, mul_one, hμ.sum_eq_one]
    rw [h1, ENNReal.ofReal_one])

/-- The joint probability measure on `Fin k × Fin ℓ` associated to `μ` and conditional
distributions `X`. -/
noncomputable def jointMeasure {k ℓ : ℕ} {μ : Fin k → ℝ} (hμ : ProbabilityTheory.IsProbDist μ)
    {X : Fin k → EuclideanSpace ℝ (Fin ℓ)} (hX : ∀ i, X i ∈ probSimplex ℓ) :
    Measure (Fin k × Fin ℓ) :=
  (jointPMF hμ hX).toMeasure

/-- The product of the coordinate marginals of `jointMeasure hμ hX` on `Fin k × Fin ℓ`. -/
noncomputable def prodMarginalMeasure {k ℓ : ℕ} {μ : Fin k → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {X : Fin k → EuclideanSpace ℝ (Fin ℓ)}
    (hX : ∀ i, X i ∈ probSimplex ℓ) : Measure (Fin k × Fin ℓ) :=
  (jointMeasure hμ hX).fst.prod (jointMeasure hμ hX).snd

/-- Pointwise evaluation of `jointPMF`. -/
@[simp, grind =]
theorem jointPMF_apply {k ℓ : ℕ} {μ : Fin k → ℝ} (hμ : ProbabilityTheory.IsProbDist μ)
    {X : Fin k → EuclideanSpace ℝ (Fin ℓ)} (hX : ∀ i, X i ∈ probSimplex ℓ)
    (z : Fin k × Fin ℓ) :
    jointPMF hμ hX z = ENNReal.ofReal (μ z.1 * X z.1 z.2) :=
  rfl

/-- Definitional unfolding of `jointMeasure`. -/
theorem jointMeasure_def {k ℓ : ℕ} {μ : Fin k → ℝ} (hμ : ProbabilityTheory.IsProbDist μ)
    {X : Fin k → EuclideanSpace ℝ (Fin ℓ)} (hX : ∀ i, X i ∈ probSimplex ℓ) :
    jointMeasure hμ hX = (jointPMF hμ hX).toMeasure :=
  rfl

/-- Definitional unfolding of `prodMarginalMeasure`. -/
theorem prodMarginalMeasure_def {k ℓ : ℕ} {μ : Fin k → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {X : Fin k → EuclideanSpace ℝ (Fin ℓ)}
    (hX : ∀ i, X i ∈ probSimplex ℓ) :
    prodMarginalMeasure hμ hX = (jointMeasure hμ hX).fst.prod (jointMeasure hμ hX).snd :=
  rfl

/-- `jointMeasure hμ hX` is a probability measure on `Fin k × Fin ℓ`. -/
instance instIsProbabilityMeasureJointMeasure {k ℓ : ℕ} {μ : Fin k → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {X : Fin k → EuclideanSpace ℝ (Fin ℓ)}
    (hX : ∀ i, X i ∈ probSimplex ℓ) :
    IsProbabilityMeasure (jointMeasure hμ hX) := by
  rw [jointMeasure_def]
  infer_instance

/-- `prodMarginalMeasure hμ hX` is a probability measure on `Fin k × Fin ℓ`. -/
instance instIsProbabilityMeasureProdMarginalMeasure {k ℓ : ℕ} {μ : Fin k → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {X : Fin k → EuclideanSpace ℝ (Fin ℓ)}
    (hX : ∀ i, X i ∈ probSimplex ℓ) :
    IsProbabilityMeasure (prodMarginalMeasure hμ hX) := by
  rw [prodMarginalMeasure_def]
  infer_instance

private lemma sum_smul_ofLp_apply {k ℓ : ℕ} (μ : Fin k → ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin ℓ)) (j : Fin ℓ) :
    (∑ i : Fin k, μ i • X i) j = ∑ i : Fin k, μ i * X i j := by
  simp [smul_eq_mul]

private lemma jointMeasure_real_singleton {k ℓ : ℕ} {μ : Fin k → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {X : Fin k → EuclideanSpace ℝ (Fin ℓ)}
    (hX : ∀ i, X i ∈ probSimplex ℓ) (i : Fin k) (j : Fin ℓ) :
    (jointMeasure hμ hX).real {(i, j)} = μ i * X i j := by
  rw [Measure.real, jointMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    jointPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (mul_nonneg (hμ.nonneg i) ((hX i).nonneg j))]

private lemma fst_jointMeasure_real_singleton {k ℓ : ℕ} {μ : Fin k → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {X : Fin k → EuclideanSpace ℝ (Fin ℓ)}
    (hX : ∀ i, X i ∈ probSimplex ℓ) (i : Fin k) :
    (jointMeasure hμ hX).fst.real {i} = μ i := by
  rw [Measure.real, Measure.fst_apply (measurableSet_singleton i)]
  have hpre : Prod.fst ⁻¹' ({i} : Set (Fin k)) =
      ((({i} : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin ℓ)) :
        Finset (Fin k × Fin ℓ)) : Set (Fin k × Fin ℓ)) := by
    ext ⟨i', j'⟩
    simp [eq_comm]
  rw [hpre, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top (jointMeasure hμ hX) _,
    Finset.sum_product, Finset.sum_singleton]
  have hsum : (∑ j : Fin ℓ, (jointMeasure hμ hX).real {(i, j)}) = ∑ j : Fin ℓ, μ i * X i j :=
    Finset.sum_congr rfl fun j _ ↦ jointMeasure_real_singleton hμ hX i j
  change (∑ j : Fin ℓ, (jointMeasure hμ hX).real {(i, j)}) = μ i
  rw [hsum, ← Finset.mul_sum, (hX i).sum_eq_one, mul_one]

private lemma snd_jointMeasure_real_singleton {k ℓ : ℕ} {μ : Fin k → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {X : Fin k → EuclideanSpace ℝ (Fin ℓ)}
    (hX : ∀ i, X i ∈ probSimplex ℓ) (j : Fin ℓ) :
    (jointMeasure hμ hX).snd.real {j} = (∑ i : Fin k, μ i • X i) j := by
  rw [Measure.real, Measure.snd_apply (measurableSet_singleton j)]
  have hpre : Prod.snd ⁻¹' ({j} : Set (Fin ℓ)) =
      (((Finset.univ : Finset (Fin k)) ×ˢ ({j} : Finset (Fin ℓ)) :
        Finset (Fin k × Fin ℓ)) : Set (Fin k × Fin ℓ)) := by
    ext ⟨i', j'⟩
    simp [eq_comm]
  rw [hpre, ← sum_measure_singleton,
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top (jointMeasure hμ hX) _,
    Finset.sum_product_right, Finset.sum_singleton]
  have hsum : (∑ i : Fin k, (jointMeasure hμ hX).real {(i, j)}) = ∑ i : Fin k, μ i * X i j :=
    Finset.sum_congr rfl fun i _ ↦ jointMeasure_real_singleton hμ hX i j
  change (∑ i : Fin k, (jointMeasure hμ hX).real {(i, j)}) = (∑ i : Fin k, μ i • X i) j
  rw [hsum, sum_smul_ofLp_apply]

private lemma prodMarginalMeasure_real_singleton {k ℓ : ℕ} {μ : Fin k → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {X : Fin k → EuclideanSpace ℝ (Fin ℓ)}
    (hX : ∀ i, X i ∈ probSimplex ℓ) (i : Fin k) (j : Fin ℓ) :
    (prodMarginalMeasure hμ hX).real {(i, j)} = μ i * (∑ i' : Fin k, μ i' • X i') j := by
  rw [prodMarginalMeasure, Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ENNReal.toReal_mul]
  change (jointMeasure hμ hX).fst.real {i} * (jointMeasure hμ hX).snd.real {j} = _
  rw [fst_jointMeasure_real_singleton hμ hX i, snd_jointMeasure_real_singleton hμ hX j]

/-- Entropy-reduction identity `I_φ(μ, X) = H(B) - H(B | A)` expressing the Jensen gap
information of `negEntropy` as marginal Shannon entropy minus conditional Shannon entropy. -/
theorem jensenGapInfo_negEntropy_eq_conditionalEntropy_sub {k ℓ : ℕ} {μ : Fin k → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {X : Fin k → EuclideanSpace ℝ (Fin ℓ)}
    (hX : ∀ i, X i ∈ probSimplex ℓ) :
    jensenGapInfo negEntropy μ X =
      InformationTheory.shannonEntropyReal (jointMeasure hμ hX).snd -
        InformationTheory.condEntropyReal ((jointMeasure hμ hX).map Prod.swap) := by
  rw [jensenGapInfo_def, InformationTheory.shannonEntropyReal_def,
    InformationTheory.condEntropyReal_def, Measure.snd_map_swap]
  have hH_B :
      ∑ j : Fin ℓ, Real.negMulLog ((jointMeasure hμ hX).snd.real {j}) =
        -negEntropy (∑ i : Fin k, μ i • X i) := by
    rw [negEntropy_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [snd_jointMeasure_real_singleton hμ hX j, Real.negMulLog_eq_neg]
  have hswap_sing : ∀ (j : Fin ℓ) (i : Fin k),
      ((jointMeasure hμ hX).map Prod.swap).real {(j, i)} = μ i * X i j := fun j i ↦ by
    rw [Measure.real, Measure.map_apply measurable_swap (measurableSet_singleton _),
      show Prod.swap ⁻¹' ({(j, i)} : Set (Fin ℓ × Fin k)) = {(i, j)} by
        ext ⟨a, b⟩; simp [and_comm],
      ← Measure.real, jointMeasure_real_singleton hμ hX i j]
  have hH_BA :
      ∑ i : Fin k, ∑ j : Fin ℓ,
          ((jointMeasure hμ hX).map Prod.swap).real {(j, i)} *
            Real.log
              ((jointMeasure hμ hX).fst.real {i} /
                ((jointMeasure hμ hX).map Prod.swap).real {(j, i)}) =
        -∑ i : Fin k, μ i * negEntropy (X i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [negEntropy_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hswap_sing j i, fst_jointMeasure_real_singleton hμ hX i]
    by_cases hμi : μ i = 0
    · simp [hμi]
    · by_cases hx : X i j = 0
      · simp [hx]
      · rw [Real.log_div hμi (mul_ne_zero hμi hx), Real.log_mul hμi hx]
        ring
  rw [hH_B, hH_BA]
  ring

private lemma relEntropy_joint_eq_jensenGapInfo {k ℓ : ℕ} {μ : Fin k → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {X : Fin k → EuclideanSpace ℝ (Fin ℓ)}
    (hX : ∀ i, X i ∈ probSimplex ℓ) :
    Matrix.relEntropy (Matrix.of fun i j ↦ μ i * X i j)
        (Matrix.of fun i j ↦ μ i * (∑ i' : Fin k, μ i' • X i') j) =
      jensenGapInfo negEntropy μ X := by
  rw [Matrix.relEntropy_def, jensenGapInfo_def]
  simp_rw [negEntropy_def]
  simp only [Matrix.of_apply]
  let y := ∑ i' : Fin k, μ i' • X i'
  have h1 :
      (∑ i : Fin k, ∑ j : Fin ℓ,
          ((μ i * X i j) * Real.log (μ i * X i j) - (μ i * X i j) * Real.log (μ i * y j))) =
        ∑ i : Fin k, ∑ j : Fin ℓ,
          (μ i * (X i j * Real.log (X i j)) - (μ i * X i j) * Real.log (y j)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hμi : μ i = 0
    · simp [hμi]
    · by_cases hx : X i j = 0
      · simp [hx]
      · have hμ_pos : 0 < μ i := lt_of_le_of_ne (hμ.nonneg i) (Ne.symm hμi)
        have hx_pos : 0 < X i j := lt_of_le_of_ne ((hX i).nonneg j) (Ne.symm hx)
        have hy_pos : 0 < y j := by
          have hterm : μ i * X i j ≤ y j := by
            change μ i * X i j ≤ (∑ i' : Fin k, μ i' • X i') j
            rw [sum_smul_ofLp_apply]
            exact Finset.single_le_sum
              (fun i' _ ↦ mul_nonneg (hμ.nonneg i') ((hX i').nonneg j))
              (Finset.mem_univ i)
          exact lt_of_lt_of_le (mul_pos hμ_pos hx_pos) hterm
        rw [Real.log_mul hμi hx, Real.log_mul hμi hy_pos.ne']
        ring
  rw [h1]
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j ↦ (μ i * X i j) * Real.log (y j))]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← sum_smul_ofLp_apply]

private lemma relEntropy_joint_eq_divergenceInfo {k ℓ : ℕ} {μ : Fin k → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {X : Fin k → EuclideanSpace ℝ (Fin ℓ)}
    (hX : ∀ i, X i ∈ probSimplex ℓ) :
    Matrix.relEntropy (Matrix.of fun i j ↦ μ i * X i j)
        (Matrix.of fun i j ↦ μ i * (∑ i' : Fin k, μ i' • X i') j) =
      divergenceInfo klSimplexDiv μ X := by
  rw [Matrix.relEntropy_def, divergenceInfo_def]
  simp only [Matrix.of_apply, klSimplexDiv_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  let y := ∑ i' : Fin k, μ i' • X i'
  by_cases hμi : μ i = 0
  · simp [hμi]
  · by_cases hx : X i j = 0
    · simp [hx]
    · have hμ_pos : 0 < μ i := lt_of_le_of_ne (hμ.nonneg i) (Ne.symm hμi)
      have hx_pos : 0 < X i j := lt_of_le_of_ne ((hX i).nonneg j) (Ne.symm hx)
      have hy_pos : 0 < y j := by
        have hterm : μ i * X i j ≤ y j := by
          change μ i * X i j ≤ (∑ i' : Fin k, μ i' • X i') j
          rw [sum_smul_ofLp_apply]
          exact Finset.single_le_sum
            (fun i' _ ↦ mul_nonneg (hμ.nonneg i') ((hX i').nonneg j))
            (Finset.mem_univ i)
        exact lt_of_lt_of_le (mul_pos hμ_pos hx_pos) hterm
      rw [Real.log_mul hμi hx, Real.log_mul hμi hy_pos.ne', Real.log_div hx hy_pos.ne']
      ring

/-- Measure-theoretic Kullback–Leibler bridge identifying the mutual information
`InformationTheory.klDiv (jointMeasure hμ hX) (prodMarginalMeasure hμ hX)` with
`ENNReal.ofReal (jensenGapInfo negEntropy μ X)`. -/
theorem klDiv_jointMeasure_prodMarginalMeasure_eq_ofReal_jensenGapInfo {k ℓ : ℕ} {μ : Fin k → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {X : Fin k → EuclideanSpace ℝ (Fin ℓ)}
    (hX : ∀ i, X i ∈ probSimplex ℓ) :
    InformationTheory.klDiv (jointMeasure hμ hX) (prodMarginalMeasure hμ hX) =
      ENNReal.ofReal (jensenGapInfo negEntropy μ X) := by
  let P : Matrix (Fin k) (Fin ℓ) ℝ := Matrix.of fun i j ↦ μ i * X i j
  let K : Matrix (Fin k) (Fin ℓ) ℝ := Matrix.of fun i j ↦ μ i * (∑ i' : Fin k, μ i' • X i') j
  have hPK : ∀ i j, K i j = 0 → P i j = 0 := by
    intro i j hK
    simp only [K, Matrix.of_apply, mul_eq_zero] at hK
    rcases hK with hμ0 | hy0
    · simp [P, hμ0]
    · rw [sum_smul_ofLp_apply] at hy0
      have hterm0 : μ i * X i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
          mul_nonneg (hμ.nonneg i') ((hX i').nonneg j)).mp hy0 i (Finset.mem_univ i)
      simpa [P] using hterm0
  have hkl := MeasureTheory.Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton
    (jointMeasure hμ hX) (prodMarginalMeasure hμ hX) P K
    (fun i j ↦ jointMeasure_real_singleton hμ hX i j)
    (fun i j ↦ prodMarginalMeasure_real_singleton hμ hX i j) hPK
  rw [hkl, probReal_univ, probReal_univ, add_sub_cancel_right,
    relEntropy_joint_eq_jensenGapInfo hμ hX]

/-- Measure-theoretic Kullback–Leibler bridge identifying
`InformationTheory.klDiv (jointMeasure hμ hX) (prodMarginalMeasure hμ hX)` with
`ENNReal.ofReal (divergenceInfo klSimplexDiv μ X)`. -/
theorem klDiv_jointMeasure_prodMarginalMeasure_eq_ofReal_divergenceInfo {k ℓ : ℕ} {μ : Fin k → ℝ}
    (hμ : ProbabilityTheory.IsProbDist μ) {X : Fin k → EuclideanSpace ℝ (Fin ℓ)}
    (hX : ∀ i, X i ∈ probSimplex ℓ) :
    InformationTheory.klDiv (jointMeasure hμ hX) (prodMarginalMeasure hμ hX) =
      ENNReal.ofReal (divergenceInfo klSimplexDiv μ X) := by
  let P : Matrix (Fin k) (Fin ℓ) ℝ := Matrix.of fun i j ↦ μ i * X i j
  let K : Matrix (Fin k) (Fin ℓ) ℝ := Matrix.of fun i j ↦ μ i * (∑ i' : Fin k, μ i' • X i') j
  have hPK : ∀ i j, K i j = 0 → P i j = 0 := by
    intro i j hK
    simp only [K, Matrix.of_apply, mul_eq_zero] at hK
    rcases hK with hμ0 | hy0
    · simp [P, hμ0]
    · rw [sum_smul_ofLp_apply] at hy0
      have hterm0 : μ i * X i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
          mul_nonneg (hμ.nonneg i') ((hX i').nonneg j)).mp hy0 i (Finset.mem_univ i)
      simpa [P] using hterm0
  have hkl := MeasureTheory.Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton
    (jointMeasure hμ hX) (prodMarginalMeasure hμ hX) P K
    (fun i j ↦ jointMeasure_real_singleton hμ hX i j)
    (fun i j ↦ prodMarginalMeasure_real_singleton hμ hX i j) hPK
  rw [hkl, probReal_univ, probReal_univ, add_sub_cancel_right,
    relEntropy_joint_eq_divergenceInfo hμ hX]

end MutualInformation

end ProbSimplexKL

section CentroidLoss

/-- Weighted per-observation loss plus a centroid-dependent term:
`centroidLoss ψ ρ μ X = (∑ i, μ i * ψ (X i)) + ρ (∑ i, μ i • X i)`. -/
def centroidLoss {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (ψ ρ : E → ℝ) (μ : ι → ℝ) (X : ι → E) : ℝ :=
  (∑ i, μ i * ψ (X i)) + ρ (∑ i, μ i • X i)

/-- Definitional unfolding of `centroidLoss`. -/
theorem centroidLoss_def {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (ψ ρ : E → ℝ) (μ : ι → ℝ) (X : ι → E) :
    centroidLoss ψ ρ μ X = (∑ i, μ i * ψ (X i)) + ρ (∑ i, μ i • X i) :=
  rfl

private lemma centroidLoss_pairwise_merge_sub {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] [DecidableEq ι] (ψ ρ : E → ℝ) (μ : ι → ℝ) (X : ι → E) {i₀ i₁ : ι}
    (hne : i₀ ≠ i₁) (hμ₀ : 0 < μ i₀) (hμ₁ : 0 < μ i₁) :
    let w := μ i₀ + μ i₁
    let m := (μ i₀ / w) • X i₀ + (μ i₁ / w) • X i₁
    let X' : ι → E := fun i ↦ if i = i₀ ∨ i = i₁ then m else X i
    centroidLoss ψ ρ μ X' - centroidLoss ψ ρ μ X =
      (μ i₀ + μ i₁) * ψ m - (μ i₀ * ψ (X i₀) + μ i₁ * ψ (X i₁)) := by
  intro w m X'
  have hw_pos : 0 < w := add_pos hμ₀ hμ₁
  have hcent : ∑ i : ι, μ i • X' i = ∑ i : ι, μ i • X i := by
    have hsplit : ∀ f : ι → E,
        ∑ i : ι, f i = f i₀ + f i₁ + ∑ i ∈ Finset.univ.erase i₀ |>.erase i₁, f i := by
      intro f
      have hi₀ : i₀ ∈ Finset.univ := Finset.mem_univ i₀
      have hi₁ : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
      rw [← Finset.add_sum_erase Finset.univ f hi₀,
        ← Finset.add_sum_erase (Finset.univ.erase i₀) f hi₁, add_assoc]
    rw [hsplit (fun i ↦ μ i • X' i), hsplit (fun i ↦ μ i • X i)]
    have hm_sum : μ i₀ • X' i₀ + μ i₁ • X' i₁ = μ i₀ • X i₀ + μ i₁ • X i₁ := by
      have hi₀' : X' i₀ = m := by simp [X']
      have hi₁' : X' i₁ = m := by simp [X']
      rw [hi₀', hi₁', ← add_smul]
      change w • ((μ i₀ / w) • X i₀ + (μ i₁ / w) • X i₁) = _
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw_pos.ne',
        mul_div_cancel₀ _ hw_pos.ne']
    have hrest :
        ∑ i ∈ (Finset.univ.erase i₀).erase i₁, μ i • X' i =
          ∑ i ∈ (Finset.univ.erase i₀).erase i₁, μ i • X i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi₁' : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      have hi₀' : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      have hX' : X' i = X i := by simp [X', hi₀', hi₁']
      rw [hX']
    rw [hm_sum, hrest]
  rw [centroidLoss_def, centroidLoss_def, hcent]
  have hsplitR : ∀ f : ι → ℝ,
      ∑ i : ι, f i = f i₀ + f i₁ + ∑ i ∈ (Finset.univ.erase i₀).erase i₁, f i := by
    intro f
    have hi₀ : i₀ ∈ Finset.univ := Finset.mem_univ i₀
    have hi₁ : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
    rw [← Finset.add_sum_erase Finset.univ f hi₀,
      ← Finset.add_sum_erase (Finset.univ.erase i₀) f hi₁, add_assoc]
  rw [hsplitR (fun i ↦ μ i * ψ (X' i)), hsplitR (fun i ↦ μ i * ψ (X i))]
  have hi₀' : X' i₀ = m := by simp [X']
  have hi₁' : X' i₁ = m := by simp [X']
  have hrestR :
      ∑ i ∈ (Finset.univ.erase i₀).erase i₁, μ i * ψ (X' i) =
        ∑ i ∈ (Finset.univ.erase i₀).erase i₁, μ i * ψ (X i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi₁'' : i ≠ i₁ := (Finset.mem_erase.mp hi).1
    have hi₀'' : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hX' : X' i = X i := by simp [X', hi₀'', hi₁'']
    rw [hX']
  rw [hi₀', hi₁', hrestR]
  ring

/-- Replacing two distinct data points `X i₀ ≠ X i₁` with positive weights by their weighted mean
strictly decreases `centroidLoss ψ ρ μ` if and only if `ψ` is strictly convex on the convex domain
`C`. -/
theorem centroidLoss_pairwise_merge_lt_iff_strictConvexOn {E : Type*} [AddCommGroup E]
    [Module ℝ E] {C : Set E} (hC : Convex ℝ C) (ψ ρ : E → ℝ) :
    StrictConvexOn ℝ C ψ ↔
      ∀ {n : ℕ} (μ : Fin n → ℝ) (X : Fin n → E) (i₀ i₁ : Fin n),
        (∀ i, 0 ≤ μ i) → (∑ i, μ i = 1) → (∀ i, X i ∈ C) →
        i₀ ≠ i₁ → 0 < μ i₀ → 0 < μ i₁ → X i₀ ≠ X i₁ →
        let w := μ i₀ + μ i₁
        let m := (μ i₀ / w) • X i₀ + (μ i₁ / w) • X i₁
        let X' : Fin n → E := fun i ↦ if i = i₀ ∨ i = i₁ then m else X i
        centroidLoss ψ ρ μ X' < centroidLoss ψ ρ μ X := by
  constructor
  · intro hψ n μ X i₀ i₁ _ _ hX hne hμ₀ hμ₁ hXne w m X'
    have hw_pos : 0 < w := add_pos hμ₀ hμ₁
    have ha : 0 < μ i₀ / w := div_pos hμ₀ hw_pos
    have hb : 0 < μ i₁ / w := div_pos hμ₁ hw_pos
    have hab : μ i₀ / w + μ i₁ / w = 1 := by
      rw [← add_div, div_self hw_pos.ne']
    have hlt := hψ.2 (hX i₀) (hX i₁) hXne ha hb hab
    simp only [smul_eq_mul] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hw_pos
    have hsub := centroidLoss_pairwise_merge_sub ψ ρ μ X hne hμ₀ hμ₁
    change centroidLoss ψ ρ μ X' - centroidLoss ψ ρ μ X =
      w * ψ m - (μ i₀ * ψ (X i₀) + μ i₁ * ψ (X i₁)) at hsub
    have hrhs : w * (μ i₀ / w * ψ (X i₀) + μ i₁ / w * ψ (X i₁)) =
        μ i₀ * ψ (X i₀) + μ i₁ * ψ (X i₁) := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hw_pos.ne',
        mul_div_cancel₀ _ hw_pos.ne']
    rw [hrhs] at hmul
    linarith
  · intro hmerge
    refine ⟨hC, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    let μ : Fin 2 → ℝ := ![a, b]
    let X : Fin 2 → E := ![x, y]
    have hμ₀ : ∀ i : Fin 2, 0 ≤ μ i := fun i ↦ by
      fin_cases i
      · exact ha.le
      · exact hb.le
    have hμ₁ : ∑ i : Fin 2, μ i = 1 := by
      rw [Fin.sum_univ_two]
      exact hab
    have hX : ∀ i : Fin 2, X i ∈ C := fun i ↦ by
      fin_cases i
      · exact hx
      · exact hy
    have hlt := hmerge μ X 0 1 hμ₀ hμ₁ hX (by decide) ha hb hxy
    have hsub := centroidLoss_pairwise_merge_sub ψ ρ μ X (by decide : (0 : Fin 2) ≠ 1) ha hb
    simp only [μ, X, Matrix.cons_val_zero, Matrix.cons_val_one] at hlt hsub
    rw [hab, div_one, div_one] at hlt
    rw [hab, div_one, div_one, one_mul] at hsub
    change ψ (a • x + b • y) < a • ψ x + b • ψ y
    simp only [smul_eq_mul]
    linarith

/-- If `centroidLoss ψ ρ μ` vanishes on constant sequences in `C` with `∑ i, μ i = 1`, then
`ρ y = -ψ y` on `C` and `centroidLoss ψ ρ μ X = jensenGapInfo ψ μ X` whenever the centroid lies
in `C`. -/
theorem centroidLoss_eq_jensenGapInfo_of_const_zero {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] {C : Set E} {ψ ρ : E → ℝ} {μ : ι → ℝ} (hμ₁ : ∑ i, μ i = 1)
    (hconst : ∀ y ∈ C, centroidLoss ψ ρ μ (fun _ ↦ y) = 0) :
    (∀ y ∈ C, ρ y = -ψ y) ∧
      ∀ X : ι → E, (∑ i, μ i • X i) ∈ C → centroidLoss ψ ρ μ X = jensenGapInfo ψ μ X := by
  have hρ : ∀ y ∈ C, ρ y = -ψ y := by
    intro y hy
    have hc := hconst y hy
    rw [centroidLoss_def, ← Finset.sum_mul, ← Finset.sum_smul, hμ₁, one_mul, one_smul] at hc
    linarith
  refine ⟨hρ, fun X hy ↦ ?_⟩
  rw [centroidLoss_def, jensenGapInfo_def, hρ (∑ i, μ i • X i) hy]
  ring

end CentroidLoss

section WitnessesAndErrata

/-- Joint intended-domain witness in dimension `ℓ = 2` for a non-diagonal positive definite matrix
`W`, verifying all hypotheses and conclusions of the Mahalanobis Bregman divergence example. -/
theorem exists_mahalanobis_joint_hypotheses :
    ∃ W : Matrix (Fin 2) (Fin 2) ℝ,
      W 0 1 ≠ 0 ∧
      W.PosDef ∧
      StrictConvexOn ℝ Set.univ (mahalanobisPotential W) ∧
      (∀ y ∈ intrinsicInterior ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        DifferentiableWithinAt ℝ (mahalanobisPotential W) Set.univ y) ∧
      IsDivergenceOn Set.univ (mahalanobisDiv W) ∧
      InformationEquivalence Set.univ (mahalanobisPotential W) (mahalanobisDiv W) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1
  have hsymm : W.IsHermitian := by
    ext i j
    by_cases h : i = j
    · subst h; simp [W]
    · simp [W, h, Ne.symm h]
  have hpos : W.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
    have hval : star x ⬝ᵥ (W *ᵥ x) = (x 0) ^ 2 + (x 1) ^ 2 + (x 0 + x 1) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, star_trivial,
        W, Matrix.of_apply]
      norm_num
      ring
    have hx_or : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! hzero
      apply hx
      ext i
      fin_cases i <;> simp [hzero]
    rw [hval]
    rcases hx_or with h0 | h1
    · positivity
    · positivity
  refine ⟨W, by simp [W], hpos, strictConvexOn_mahalanobisPotential hpos,
    fun y _ ↦ (differentiable_mahalanobisPotential W y).differentiableWithinAt,
    isDivergenceOn_mahalanobisDiv hpos, informationEquivalence_mahalanobisDiv hpos⟩

/-- Joint intended-domain witness on `probSimplex 3`: the ambient topological interior is empty,
the relative interior is nonempty, and `(negEntropy, klSimplexDiv)` jointly satisfies strict
convexity, relative-interior differentiability, the relative-interior divergence predicate, and
information equivalence. -/
theorem exists_probSimplex_kl_joint_hypotheses :
    let C := probSimplex 3
    interior C = ∅ ∧
      (intrinsicInterior ℝ C).Nonempty ∧
      StrictConvexOn ℝ C negEntropy ∧
      (∀ y ∈ intrinsicInterior ℝ C, DifferentiableWithinAt ℝ negEntropy C y) ∧
      IsRelIntDivergenceOn C klSimplexDiv ∧
      InformationEquivalence C negEntropy klSimplexDiv := by
  let C := probSimplex 3
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ : Fin 3 ↦ (1 / 3 : ℝ)
  have hc_dist : ProbabilityTheory.IsProbDist c.ofLp := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun i ↦ by norm_num [c], ?_⟩
    simp [c]
  have hc_int : c ∈ intrinsicInterior ℝ C := by
    rw [intrinsicInterior_probSimplex]
    exact ⟨hc_dist, fun _ ↦ by norm_num [c]⟩
  exact ⟨interior_probSimplex_eq_empty (by decide), ⟨c, hc_int⟩,
    strictConvexOn_negEntropy 3, fun _ hy ↦ differentiableWithinAt_negEntropy hy,
    isRelIntDivergenceOn_klSimplexDiv 3, informationEquivalence_klSimplexDiv 3⟩

/-- Compiling counterexample for the factor of `1 / 2` omitted in the squared Mahalanobis
distance formula of the source introduction (`content.tex:9–10`): with `W = 1`, `x₁ = e₀`, and
`x₂ = 0` in `ℝ²`, the Bregman divergence of `mahalanobisPotential 1` is `1 / 2` whereas
`(x₁ - x₂)ᵀ *ᵥ (x₁ - x₂)` is `1`. -/
theorem erratum_mahalanobis_half_factor_counterexample :
    ∃ x₁ x₂ : EuclideanSpace ℝ (Fin 2),
      bregmanDivergence (mahalanobisPotential (1 : Matrix (Fin 2) (Fin 2) ℝ)) x₁ x₂ = 1 / 2 ∧
      dotProduct (x₁ - x₂).ofLp ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (x₁ - x₂).ofLp) = 1 ∧
      bregmanDivergence (mahalanobisPotential (1 : Matrix (Fin 2) (Fin 2) ℝ)) x₁ x₂ ≠
        dotProduct (x₁ - x₂).ofLp ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (x₁ - x₂).ofLp) := by
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let x₂ : EuclideanSpace ℝ (Fin 2) := 0
  have hbreg : bregmanDivergence (mahalanobisPotential (1 : Matrix (Fin 2) (Fin 2) ℝ)) x₁ x₂ =
      1 / 2 := by
    rw [bregmanDivergence_mahalanobisPotential Matrix.PosDef.one,
      mahalanobisDiv_one_eq_half_norm_sq, sub_zero, EuclideanSpace.real_norm_sq_eq]
    simp [x₁, PiLp.single_apply]
  have hdot :
      dotProduct (x₁ - x₂).ofLp ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ (x₁ - x₂).ofLp) = 1 := by
    rw [sub_zero, Matrix.one_mulVec]
    simp [dotProduct, x₁, PiLp.single_apply]
  refine ⟨x₁, x₂, hbreg, hdot, ?_⟩
  rw [hbreg, hdot]
  norm_num

/-- Compiling counterexample showing that replacing the relative interior `intrinsicInterior ℝ C`
by the ambient topological interior `interior C` renders the simplex domain empty:
`interior (probSimplex 2) = ∅` while `(intrinsicInterior ℝ (probSimplex 2)).Nonempty`. -/
theorem erratum_probSimplex_empty_interior :
    interior (probSimplex 2) = ∅ ∧ (intrinsicInterior ℝ (probSimplex 2)).Nonempty := by
  let c : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 / 2 : ℝ)
  have hc_dist : ProbabilityTheory.IsProbDist c.ofLp := by
    rw [ProbabilityTheory.isProbDist_iff]
    refine ⟨fun i ↦ by norm_num [c], ?_⟩
    simp [c]
  have hc_int : c ∈ intrinsicInterior ℝ (probSimplex 2) := by
    rw [intrinsicInterior_probSimplex]
    exact ⟨hc_dist, fun _ ↦ by norm_num [c]⟩
  exact ⟨interior_probSimplex_eq_empty (by decide), ⟨c, hc_int⟩⟩

/-- Compiling counterexample for the omitted domain/neighborhood restrictions in the four
auxiliary linearity lemmas of Section 3: on `C = [0, 1] ⊆ ℝ` with `φ x = x ^ 2` and
`d x y = (x - y) ^ 2` on `C × C` (extended as `2 * (x - y) ^ 2` off `C × C`), all standing
hypotheses (`StrictConvexOn ℝ C φ`, `DifferentiableWithinAt ℝ φ C` on `intrinsicInterior ℝ C`,
`IsDivergenceOn C d`, and `InformationEquivalence C φ d`) hold, yet at `y = 1 / 3` the function
`g_y(v) = d(v + y, y) - (φ(v + y) - φ(y))` violates unrestricted oddness (`v = 2 / 3`),
homogeneity (`v = 2 / 3`, `c = 2`), and convex-combination/linear preservation (`v = ![2, 0]`,
`γ = ![1 / 2, 1 / 2]`). -/
theorem erratum_section3_domain_omission_counterexamples :
    let C : Set ℝ := Set.Icc 0 1
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    let d : ℝ → ℝ → ℝ := fun x y ↦
      if x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 then (x - y) ^ 2 else 2 * (x - y) ^ 2
    let y : ℝ := 1 / 3
    let v₀ : ℝ := 2 / 3
    let c : ℝ := 2
    let v : Fin 2 → ℝ := ![2, 0]
    let γ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    StrictConvexOn ℝ C φ ∧
      (∀ z ∈ intrinsicInterior ℝ C, DifferentiableWithinAt ℝ φ C z) ∧
      IsDivergenceOn C d ∧
      InformationEquivalence C φ d ∧
      y ∈ intrinsicInterior ℝ C ∧
      v₀ + y ∈ C ∧
      -v₀ + y ∉ C ∧
      c * v₀ + y ∉ C ∧
      shiftedResidual φ d y (-v₀) ≠ -shiftedResidual φ d y v₀ ∧
      shiftedResidual φ d y (c * v₀) ≠ c * shiftedResidual φ d y v₀ ∧
      (∀ i, 0 ≤ γ i) ∧
      (∑ i, γ i = 1) ∧
      shiftedResidual φ d y (∑ i, γ i * v i) ≠ ∑ i, γ i * shiftedResidual φ d y (v i) := by
  let C : Set ℝ := Set.Icc 0 1
  let φ : ℝ → ℝ := fun x ↦ x ^ 2
  let d : ℝ → ℝ → ℝ := fun x y ↦
    if x ∈ Set.Icc (0 : ℝ) 1 ∧ y ∈ Set.Icc (0 : ℝ) 1 then (x - y) ^ 2 else 2 * (x - y) ^ 2
  let y : ℝ := 1 / 3
  let v₀ : ℝ := 2 / 3
  let c : ℝ := 2
  let v : Fin 2 → ℝ := ![2, 0]
  let γ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hφ_strict : StrictConvexOn ℝ C φ := by
    refine ⟨convex_Icc 0 1, fun x _ z _ hxz a b ha hb hab ↦ ?_⟩
    simp only [φ, smul_eq_mul]
    have hdiff : (a * x ^ 2 + b * z ^ 2) - (a * x + b * z) ^ 2 =
        a * b * (x - z) ^ 2 := by
      have ha' : a = 1 - b := by linarith
      rw [ha']
      ring
    have hpos : 0 < a * b * (x - z) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxz))
    linarith
  have hφ_diff : ∀ z ∈ intrinsicInterior ℝ C, DifferentiableWithinAt ℝ φ C z :=
    fun z _ ↦ (differentiableAt_pow 2).differentiableWithinAt
  have hd_div : IsDivergenceOn C d := by
    rw [isDivergenceOn_iff]
    intro x hx z hz
    have hd_eq : d x z = (x - z) ^ 2 := by
      dsimp only [d]
      split_ifs with h
      · rfl
      · exact absurd ⟨hx, hz⟩ h
    rw [hd_eq]
    exact ⟨sq_nonneg _, by rw [sq_eq_zero_iff, sub_eq_zero]⟩
  have h_ieq : InformationEquivalence C φ d := by
    rw [informationEquivalence_iff]
    intro n μ X hμ₀ hμ₁ hX hy
    have h := (informationEquivalence_bregmanDivergence
      (C := C) (φ := φ) fun z _ ↦ differentiableAt_pow 2) μ X hμ₀ hμ₁ hX hy
    rw [h, divergenceInfo_def, divergenceInfo_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hyC : (∑ j, μ j • X j) ∈ C := intrinsicInterior_subset hy
    have hd_eq : d (X i) (∑ j, μ j • X j) = (X i - ∑ j, μ j • X j) ^ 2 := by
      dsimp only [d]
      split_ifs with hmem
      · rfl
      · exact absurd ⟨hX i, hyC⟩ hmem
    have hbreg_eq : bregmanDivergence φ (X i) (∑ j, μ j • X j) =
        (X i - ∑ j, μ j • X j) ^ 2 := by
      have hderiv : HasDerivAt φ (2 * ∑ j, μ j • X j) (∑ j, μ j • X j) := by
        simpa [φ] using hasDerivAt_pow 2 (∑ j, μ j • X j)
      rw [hderiv.hasFDerivAt.bregmanDivergence_eq]
      simp only [φ, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring
    rw [hd_eq, hbreg_eq]
  have hy_int : y ∈ intrinsicInterior ℝ C := by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ C (by norm_num [C, y]), ?_⟩
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhds y :=
      isOpen_Ioo.mem_nhds ⟨by norm_num [y], by norm_num [y]⟩
    exact Filter.mem_of_superset hIoo fun z hz _ ↦ Set.Ioo_subset_Icc_self hz
  have hvy : v₀ + y ∈ C := by norm_num [C, v₀, y]
  have hnvy : -v₀ + y ∉ C := by norm_num [C, v₀, y]
  have hcvy : c * v₀ + y ∉ C := by norm_num [C, c, v₀, y]
  have hgv₀ : shiftedResidual φ d y v₀ = -(4 / 9 : ℝ) := by
    rw [shiftedResidual_def, residualFn_def]
    dsimp only [d, φ]
    split_ifs with h
    · norm_num [v₀, y]
    · exfalso; norm_num [v₀, y] at h
  have hg_neg : shiftedResidual φ d y (-v₀) = 8 / 9 := by
    rw [shiftedResidual_def, residualFn_def]
    dsimp only [d, φ]
    split_ifs with h
    · exfalso; norm_num [v₀, y] at h
    · norm_num [v₀, y]
  have hodd : shiftedResidual φ d y (-v₀) ≠ -shiftedResidual φ d y v₀ := by
    rw [hg_neg, hgv₀]
    norm_num
  have hg_two : shiftedResidual φ d y (c * v₀) = 8 / 9 := by
    rw [shiftedResidual_def, residualFn_def]
    dsimp only [d, φ]
    split_ifs with h
    · exfalso; norm_num [c, v₀, y] at h
    · norm_num [c, v₀, y]
  have hhom : shiftedResidual φ d y (c * v₀) ≠ c * shiftedResidual φ d y v₀ := by
    rw [hg_two, hgv₀]
    norm_num [c]
  have hγ₀ : ∀ i, 0 ≤ γ i := fun i ↦ by fin_cases i <;> norm_num [γ]
  have hγ₁ : ∑ i, γ i = 1 := by simp [γ, Fin.sum_univ_two]; norm_num
  have hlin : shiftedResidual φ d y (∑ i, γ i * v i) ≠ ∑ i, γ i * shiftedResidual φ d y (v i) := by
    have hsum_v : ∑ i, γ i * v i = 1 := by
      simp [γ, v]
    have hg1 : shiftedResidual φ d y 1 = 1 / 3 := by
      rw [shiftedResidual_def, residualFn_def]
      dsimp only [d, φ]
      split_ifs with h
      · exfalso; norm_num [y] at h
      · norm_num [y]
    have hg2 : shiftedResidual φ d y 2 = 8 / 3 := by
      rw [shiftedResidual_def, residualFn_def]
      dsimp only [d, φ]
      split_ifs with h
      · exfalso; norm_num [y] at h
      · norm_num [y]
    have hg0 : shiftedResidual φ d y 0 = 0 := by
      rw [shiftedResidual_def, residualFn_def]
      dsimp only [d, φ]
      split_ifs with h
      · norm_num [y]
      · exfalso; norm_num [y] at h
    rw [hsum_v, hg1, Fin.sum_univ_two, show v 0 = 2 from rfl, show v 1 = 0 from rfl,
      show γ 0 = 1 / 2 from rfl, show γ 1 = 1 / 2 from rfl, hg2, hg0]
    norm_num
  exact ⟨hφ_strict, hφ_diff, hd_div, h_ieq, hy_int, hvy, hnvy, hcvy, hodd, hhom, hγ₀, hγ₁, hlin⟩

end WitnessesAndErrata

end Papers.arxiv_2501_02104
