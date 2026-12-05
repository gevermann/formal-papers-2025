module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Djalil Chafaï, Max Fathi, Nikita Simonov,
   "On the cutoff phenomenon for fast diffusion and porous medium equations", arXiv:2503.11770,
   https://arxiv.org/abs/2503.11770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11770.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic
public import TauCeti.Probability.Moments.Covariance

import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Normed.Lp.Matrix
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.OptimalTransport.Brenier

/-!
# Quadratic Wasserstein Distance for Affine Maps and Elliptic Families

Formalization of Section 2 (`le:wasposca` and `rk:wasell`) of Djalil Chafaï, Max Fathi, and
Nikita Simonov, *On the cutoff phenomenon for fast diffusion and porous medium equations*
(`arXiv:2503.11770`):

- `secondMomentMatrix` and `covMatrix_eq_secondMomentMatrix_sub`: the uncentred second-moment
  matrix $M_\mu = \int x x^\top\,d\mu(x)$ and its relation $\Sigma_\mu = M_\mu - m_\mu m_\mu^\top$
  to `TauCeti.covMatrix`.
- `wassersteinSq_map_affine_of_posSemidef`: closed-form quadratic Wasserstein distance
  $W_2^2(\mu, T_\# \mu)$ (`\eqref{eq:W2mom}` and `\eqref{eq:W2A}`) for positive semidefinite
  affine pushforwards $T(x) = A x + h$.
- `wassersteinSq_map_smul_add`: the scalar dilation-translation specialization
  $x \mapsto a x + h$ ($a \ge 0$) used in the fast-diffusion and porous-medium cutoff analysis.
- `wassersteinSq_ellipticFamily` and `wassersteinSq_ellipticFamily_of_commute`: the
  Bures–Wasserstein formula (`\eqref{eq:W2sig}`) and its commuting specialization for rotationally
  invariant location-scale (elliptic) families.

## References

- D. Chafaï, M. Fathi, and N. Simonov, *On the cutoff phenomenon for fast diffusion and porous
  medium equations*, Section 2, Lemma 2.1 (`le:wasposca`) and Lemma 2.2 (`rk:wasell`).
-/

@[expose] public section

public noncomputable section

open MeasureTheory ProbabilityTheory Ring
open scoped ENNReal Matrix MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2503_11770

/-! ### Uncentred second-moment matrix -/

/-- The uncentred second-moment matrix $M_\mu = \int x x^\top\,d\mu(x)$ of a measure $\mu$ on
`EuclideanSpace ℝ (Fin d)`, with entries $(M_\mu)_{ij} = \int x_i x_j\,d\mu(x)$. -/
def secondMomentMatrix {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ ∫ x, x i * x j ∂μ

/-- Entrywise formula for `secondMomentMatrix`. -/
@[simp]
theorem secondMomentMatrix_apply {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (i j : Fin d) :
    secondMomentMatrix μ i j = ∫ x, x i * x j ∂μ := rfl

private theorem secondMomentMatrix_transpose {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    (secondMomentMatrix μ)ᵀ = secondMomentMatrix μ := by
  ext i j
  simp only [Matrix.transpose_apply, secondMomentMatrix_apply, mul_comm]

private theorem memLp_coord_of_memLp_id {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : MemLp id 2 μ) (i : Fin d) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 μ := by
  simpa only [id_eq, EuclideanSpace.coe_proj] using
    hμ.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)

private theorem trace_secondMomentMatrix_eq_integral_norm_sq {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ : MemLp id 2 μ) :
    Matrix.trace (secondMomentMatrix μ) = ∫ x, ‖x‖ ^ 2 ∂μ := by
  have hint : ∀ i : Fin d, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x i) μ :=
    fun i ↦ (memLp_coord_of_memLp_id hμ i).integrable_mul (memLp_coord_of_memLp_id hμ i)
  simp only [Matrix.trace, Matrix.diag_apply, secondMomentMatrix_apply]
  rw [← integral_finsetSum _ (fun i _ ↦ hint i)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Relation $\Sigma_\mu = M_\mu - m_\mu m_\mu^\top$ between the covariance matrix
`TauCeti.covMatrix` and the uncentred second-moment matrix `secondMomentMatrix` for a
probability measure with finite second moment. -/
theorem covMatrix_eq_secondMomentMatrix_sub {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    TauCeti.covMatrix μ =
      secondMomentMatrix μ - Matrix.vecMulVec (∫ x, x ∂μ).ofLp (∫ x, x ∂μ).ofLp := by
  set m := ∫ x, x ∂μ
  have hcoord (i : Fin d) : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) 2 μ :=
    memLp_coord_of_memLp_id hμ i
  have hmean (i : Fin d) : m i = ∫ x, x i ∂μ :=
    eval_integral_piLp (q := 2) (fun j ↦ (hcoord j).integrable one_le_two) i
  ext i j
  rw [TauCeti.covMatrix_apply, Matrix.sub_apply, secondMomentMatrix_apply,
    Matrix.vecMulVec_apply, covariance]
  have hi : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) μ :=
    (hcoord i).integrable one_le_two
  have hj : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) μ :=
    (hcoord j).integrable one_le_two
  have hij : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j) μ :=
    (hcoord i).integrable_mul (hcoord j)
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i * x j - x i * m j) μ :=
    hij.sub (hi.mul_const (m j))
  have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ m i * x j - m i * m j) μ :=
    (hj.const_mul (m i)).sub (integrable_const _)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      (x i - ∫ z, z i ∂μ) * (x j - ∫ z, z j ∂μ) =
        (x i * x j - x i * m j) - (m i * x j - m i * m j) := by
    intro x
    rw [← hmean i, ← hmean j]
    ring
  simp_rw [hpt]
  rw [integral_sub h1 h2, integral_sub hij (hi.mul_const (m j)),
    integral_sub (hj.const_mul (m i)) (integrable_const _),
    integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul,
    ← hmean i, ← hmean j]
  change (∫ x, x i * x j ∂μ) - m i * m j - (m i * m j - m i * m j) =
    (∫ x, x i * x j ∂μ) - m i * m j
  ring

/-! ### Helper lemmas for affine pushforwards -/

private theorem memLp_two_affine {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] (hμ : MemLp id 2 μ)
    (A : Matrix (Fin d) (Fin d) ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ A.toEuclideanLin x + h) 2 μ := by
  have hlin : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A x) 2 μ :=
    hμ.continuousLinearMap_comp (Matrix.toEuclideanCLM (𝕜 := ℝ) A)
  have hlin' : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ A.toEuclideanLin x) 2 μ := by
    simpa only [Matrix.toEuclideanCLM_apply] using hlin
  exact hlin'.add (memLp_const h)

private theorem integral_affine {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (A : Matrix (Fin d) (Fin d) ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    ∫ x, (A.toEuclideanLin x + h) ∂μ = A.toEuclideanLin (∫ x, x ∂μ) + h := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x) μ := hμ.integrable one_le_two
  have hlin : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ A.toEuclideanLin x) μ := by
    simpa only [Matrix.toEuclideanCLM_apply] using
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).integrable_comp hint
  rw [integral_add hlin (integrable_const h), integral_const, probReal_univ, one_smul]
  congr 1
  simpa only [Matrix.toEuclideanCLM_apply] using
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).integral_comp_comm hint

private theorem integral_inner_toEuclideanLin_self_eq_trace_mul_secondMomentMatrix {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ : MemLp id 2 μ)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    ∫ x, ⟪x, B.toEuclideanLin x⟫ ∂μ = Matrix.trace (B * secondMomentMatrix μ) := by
  have hint (i j : Fin d) :
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ B i j * (x i * x j)) μ :=
    ((memLp_coord_of_memLp_id hμ i).integrable_mul (memLp_coord_of_memLp_id hμ j)).const_mul _
  have hpt (x : EuclideanSpace ℝ (Fin d)) :
      ⟪x, B.toEuclideanLin x⟫ = ∑ i, ∑ j, B i j * (x i * x j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, secondMomentMatrix_apply]
  congr 1
  exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)

private theorem covMatrix_map_affine {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    (A : Matrix (Fin d) (Fin d) ℝ) (h : EuclideanSpace ℝ (Fin d)) :
    TauCeti.covMatrix (μ.map (fun x ↦ A.toEuclideanLin x + h)) =
      A * TauCeti.covMatrix μ * Aᵀ := by
  set T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ A.toEuclideanLin x + h
  have hTm : AEMeasurable T μ := by fun_prop
  have hT_memLp : MemLp T 2 μ := memLp_two_affine hμ A h
  have hmap_memLp : MemLp id 2 (μ.map T) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hTm).2 hT_memLp
  have hmean : ∫ y, y ∂(μ.map T) = A.toEuclideanLin (∫ x, x ∂μ) + h := by
    rw [integral_map hTm (by fun_prop)]
    exact integral_affine μ hμ A h
  have htrace (C : Matrix (Fin d) (Fin d) ℝ) :
      Matrix.trace (C * TauCeti.covMatrix (μ.map T)) =
        Matrix.trace (C * (A * TauCeti.covMatrix μ * Aᵀ)) := by
    have h1 := TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix
      (μ.map T) hmap_memLp C
    rw [integral_map hTm (by fun_prop), hmean] at h1
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        ⟪C.toEuclideanLin (T x - (A.toEuclideanLin (∫ z, z ∂μ) + h)),
          T x - (A.toEuclideanLin (∫ z, z ∂μ) + h)⟫ =
          ⟪(Aᵀ * C * A).toEuclideanLin (x - ∫ z, z ∂μ), x - ∫ z, z ∂μ⟫ := by
      intro x
      have hdiff : T x - (A.toEuclideanLin (∫ z, z ∂μ) + h) =
          A.toEuclideanLin (x - ∫ z, z ∂μ) := by
        dsimp only [T]
        rw [map_sub]
        abel
      rw [hdiff, real_inner_comm,
        ← Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.inner_toEuclideanLin_toEuclideanLin A C (x - ∫ z, z ∂μ),
        real_inner_comm]
    simp_rw [hpt] at h1
    rw [TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix μ hμ
      (Aᵀ * C * A)] at h1
    rw [← h1]
    calc
      Matrix.trace (Aᵀ * C * A * TauCeti.covMatrix μ) =
          Matrix.trace (Aᵀ * (C * (A * TauCeti.covMatrix μ))) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.trace (C * (A * TauCeti.covMatrix μ) * Aᵀ) :=
        Matrix.trace_mul_comm Aᵀ _
      _ = Matrix.trace (C * (A * TauCeti.covMatrix μ * Aᵀ)) := by
        simp only [Matrix.mul_assoc]
  ext i j
  have hsingle := htrace (Matrix.single j i 1)
  simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply, ite_and]
    using hsingle

private theorem wassersteinSq_eq_integral_norm_sub_sq_of_posSemidef {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) (h : EuclideanSpace ℝ (Fin d)) :
    let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ A.toEuclideanLin x + h
    wassersteinSq μ (μ.map T) = ∫ x, ‖x - T x‖ ^ 2 ∂μ := by
  intro T
  let cHalf : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⟪A.toEuclideanLin x, x⟫ / 2 + ⟪h, x⟫
  have hTm : AEMeasurable T μ := by fun_prop
  have hmap_memLp : MemLp id 2 (μ.map T) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hTm).2 (memLp_two_affine hμ A h)
  have hlaw : HasLaw T (μ.map T) μ := { aemeasurable := hTm, map_eq := rfl }
  have hopt : TauCeti.IsKantorovichOptimalTransportMap cHalf μ (μ.map T) T := by
    refine TauCeti.isKantorovichOptimalTransportMap_of_ae_mem_subdifferential hμ hmap_memLp hlaw
      (u := fun x ↦ (q x : EReal)) (.of_forall fun x ↦ ?_)
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y
    have hpositive : A.toEuclideanLin.IsPositive :=
      Matrix.isPositive_toEuclideanLin_iff.mpr hA
    have hsym : A.toEuclideanLin.IsSymmetric := hpositive.isSymmetric
    have hnonneg : 0 ≤ ⟪A.toEuclideanLin (y - x), y - x⟫ := by
      simpa only [RCLike.re_to_real] using hpositive.re_inner_nonneg_left (y - x)
    dsimp only [q, T]
    simp only [LinearMap.sub_apply, innerₗ_apply_apply, inner_add_right, inner_sub_left,
      inner_sub_right, map_sub] at hnonneg ⊢
    nlinarith [hnonneg, hsym x y, hsym y x, real_inner_comm x (A.toEuclideanLin x),
      real_inner_comm y (A.toEuclideanLin x), real_inner_comm x (A.toEuclideanLin y),
      real_inner_comm h x, real_inner_comm h y]
  have hcost : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal) = fun z ↦ (2 : ℝ≥0∞) * cHalf z := by
    funext z
    rw [ENNReal.toReal_ofNat]
    exact TauCeti.edist_rpow_two_eq_two_mul_ofReal_norm_sub_sq_div_two z
  have hmem : MemLp (fun x ↦ x - T x) 2 μ := hμ.sub (memLp_two_affine hμ A h)
  have hint : Integrable (fun x ↦ ‖x - T x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hrpow : TauCeti.wassersteinEDist 2 μ (μ.map T) ^ (2 : ℝ) =
      ENNReal.ofReal (∫ x, ‖x - T x‖ ^ 2 ∂μ) := by
    rw [← ENNReal.toReal_ofNat 2,
      TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
        ENNReal.ofNat_ne_top,
      hcost, TauCeti.transportCost_const_mul (by norm_num) ENNReal.ofNat_ne_top,
      ← hopt.transportMapCost_eq, TauCeti.transportMapCost_def,
      ← lintegral_const_mul' 2 (fun x ↦ cHalf (x, T x)) ENNReal.ofNat_ne_top]
    calc
      ∫⁻ x, (2 : ℝ≥0∞) * cHalf (x, T x) ∂μ =
          ∫⁻ x, ENNReal.ofReal (‖x - T x‖ ^ 2) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        simpa only [ENNReal.toReal_ofNat, edist_dist, dist_eq_norm, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (norm_nonneg _)] using (congrFun hcost (x, T x)).symm
      _ = ENNReal.ofReal (∫ x, ‖x - T x‖ ^ 2 ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦ sq_nonneg _)).symm
  have hfin : TauCeti.wassersteinEDist 2 μ (μ.map T) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hrpow
    exact ENNReal.coe_ne_top hrpow.symm
  rw [wassersteinEDist_two_rpow_two_eq_ofReal hfin] at hrpow
  have hreal := congrArg ENNReal.toReal hrpow
  rwa [ENNReal.toReal_ofReal (wassersteinSq_nonneg _ _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hreal

/-! ### Lemma `le:wasposca`: Quadratic Wasserstein distance for positive semidefinite affine maps -/

/-- Closed-form quadratic Wasserstein distance formulas (`\eqref{eq:W2mom}` and `\eqref{eq:W2A}`)
for the pushforward of a probability measure $\mu$ with finite second moment under a positive
semidefinite affine transformation $T(x) = A x + h$. -/
theorem wassersteinSq_map_affine_of_posSemidef {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef) (h : EuclideanSpace ℝ (Fin d)) :
    let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ A.toEuclideanLin x + h
    wassersteinSq μ (μ.map T) =
        Matrix.trace ((A - 1) ^ 2 * secondMomentMatrix μ) +
          2 * ⟪(A - 1).toEuclideanLin (∫ x, x ∂μ), h⟫ + ‖h‖ ^ 2 ∧
      wassersteinSq μ (μ.map T) =
        Matrix.trace (TauCeti.covMatrix μ + TauCeti.covMatrix (μ.map T) -
          2 • A * TauCeti.covMatrix μ) + ‖(∫ x, x ∂μ) - (∫ x, x ∂(μ.map T))‖ ^ 2 := by
  intro T
  have hW := wassersteinSq_eq_integral_norm_sub_sq_of_posSemidef μ hμ hA h
  dsimp only at hW
  have hAsymm : Aᵀ = A := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.isHermitian.eq
  have hTm : AEMeasurable T μ := by fun_prop
  constructor
  · have hmem1 : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ (A - 1).toEuclideanLin x) 2 μ := by
      simpa only [add_zero] using memLp_two_affine hμ (A - 1) 0
    have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖(A - 1).toEuclideanLin x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm hmem1.aestronglyMeasurable).mp hmem1
    have hlin : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        2 * ⟪(A - 1).toEuclideanLin x, h⟫) μ :=
      ((hmem1.integrable one_le_two).inner_const h).const_mul 2
    have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖x - T x‖ ^ 2 = ‖(A - 1).toEuclideanLin x‖ ^ 2 +
          2 * ⟪(A - 1).toEuclideanLin x, h⟫ + ‖h‖ ^ 2 := by
      intro x
      have hx : x - T x = -((A - 1).toEuclideanLin x + h) := by
        dsimp only [T]
        rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply]
        abel
      rw [hx, norm_neg, norm_add_sq_real]
    have hquad : ∫ x, ‖(A - 1).toEuclideanLin x‖ ^ 2 ∂μ =
        Matrix.trace ((A - 1) ^ 2 * secondMomentMatrix μ) := by
      have hmat : (A - 1)ᴴ * 1 * (A - 1) = (A - 1) ^ 2 := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
          Matrix.transpose_one, hAsymm, Matrix.mul_one, sq]
      have hptq : ∀ x : EuclideanSpace ℝ (Fin d),
          ‖(A - 1).toEuclideanLin x‖ ^ 2 = ⟪x, ((A - 1) ^ 2).toEuclideanLin x⟫ := by
        intro x
        rw [← real_inner_self_eq_norm_sq]
        have hone : (A - 1).toEuclideanLin x =
            (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ((A - 1).toEuclideanLin x) := by
          simp
        nth_rw 2 [hone]
        rw [Matrix.inner_toEuclideanLin_toEuclideanLin (A - 1) 1 x, hmat]
      simp_rw [hptq]
      exact integral_inner_toEuclideanLin_self_eq_trace_mul_secondMomentMatrix μ hμ ((A - 1) ^ 2)
    have hcross : ∫ x, 2 * ⟪(A - 1).toEuclideanLin x, h⟫ ∂μ =
        2 * ⟪(A - 1).toEuclideanLin (∫ x, x ∂μ), h⟫ := by
      have hcomm_in : ∀ a : EuclideanSpace ℝ (Fin d),
          ⟪(A - 1).toEuclideanLin a, h⟫ = ⟪h, (A - 1).toEuclideanLin a⟫ :=
        fun a ↦ real_inner_comm _ _
      simp_rw [hcomm_in]
      rw [integral_const_mul, integral_inner (hmem1.integrable one_le_two)]
      congr 2
      simpa only [Matrix.toEuclideanCLM_apply, id_eq] using
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (A - 1)).integral_comp_comm (hμ.integrable one_le_two)
    rw [hW, integral_congr_ae (.of_forall hpt),
      integral_add (f := fun x ↦ ‖(A - 1).toEuclideanLin x‖ ^ 2 +
        2 * ⟪(A - 1).toEuclideanLin x, h⟫) (hsq.add hlin) (integrable_const _),
      integral_add hsq hlin, hquad, hcross, integral_const, probReal_univ, one_smul]
  · set Z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ (1 - A).toEuclideanLin x + (-h)
    have hZ_eq : ∀ x, x - T x = Z x := by
      intro x
      dsimp only [T, Z]
      rw [map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply]
      abel
    have hZm : AEMeasurable Z μ := by fun_prop
    have hZ_memLp : MemLp Z 2 μ := memLp_two_affine hμ (1 - A) (-h)
    have hZ_map_memLp : MemLp id 2 (μ.map Z) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hZm).2 hZ_memLp
    have hZ_prob : IsProbabilityMeasure (μ.map Z) :=
      ⟨by rw [Measure.map_apply_of_aemeasurable hZm MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hZ_int : ∫ z, z ∂(μ.map Z) = (∫ x, x ∂μ) - (∫ x, x ∂(μ.map T)) := by
      rw [integral_map hZm (by fun_prop), integral_map hTm (by fun_prop),
        integral_affine μ hμ (1 - A) (-h), integral_affine μ hμ A h,
        map_sub, LinearMap.sub_apply, Matrix.toLpLin_one, LinearMap.id_apply]
      abel
    have hZ_cov : TauCeti.covMatrix (μ.map Z) = (1 - A) * TauCeti.covMatrix μ * (1 - A)ᵀ :=
      covMatrix_map_affine μ hμ (1 - A) (-h)
    have hT_cov : TauCeti.covMatrix (μ.map T) = A * TauCeti.covMatrix μ * Aᵀ :=
      covMatrix_map_affine μ hμ A h
    have h2 := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (μ.map Z) hZ_map_memLp 0
    simp only [sub_zero] at h2
    rw [integral_map hZm (by fun_prop), hZ_int, hZ_cov] at h2
    have hZ_norm : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - (A.toEuclideanLin x + h)‖ ^ 2) =
        fun x ↦ ‖Z x‖ ^ 2 :=
      funext fun x ↦ congrArg (· ^ 2) (congrArg norm (hZ_eq x))
    rw [hW, hZ_norm, h2, add_comm]
    congr 1
    have h1Asymm : (1 - A)ᵀ = 1 - A := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, hAsymm]
    rw [h1Asymm, hT_cov, hAsymm]
    have hexpand : (1 - A) * TauCeti.covMatrix μ * (1 - A) =
        TauCeti.covMatrix μ - A * TauCeti.covMatrix μ -
          TauCeti.covMatrix μ * A + A * TauCeti.covMatrix μ * A := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      abel
    rw [hexpand, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul,
      nsmul_eq_mul, Nat.cast_ofNat, Matrix.trace_mul_comm (TauCeti.covMatrix μ) A]
    ring

/-! ### Scalar dilation-translation specialization -/

/-- Scalar dilation-translation specialization of `wassersteinSq_map_affine_of_posSemidef`:
for $a \ge 0$ and $h \in \mathbb{R}^d$,
$W_2^2(\mu, (x \mapsto a x + h)_\# \mu) =
(a - 1)^2 \int \|x\|^2\,d\mu + 2(a - 1)\langle m_\mu, h\rangle + \|h\|^2$. -/
theorem wassersteinSq_map_smul_add {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ)
    {a : ℝ} (ha : 0 ≤ a) (h : EuclideanSpace ℝ (Fin d)) :
    wassersteinSq μ (μ.map (fun x ↦ a • x + h)) =
      (a - 1) ^ 2 * (∫ x, ‖x‖ ^ 2 ∂μ) + 2 * (a - 1) * ⟪∫ x, x ∂μ, h⟫ + ‖h‖ ^ 2 := by
  let A : Matrix (Fin d) (Fin d) ℝ := a • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hA : A.PosSemidef := Matrix.PosSemidef.one.smul ha
  have hA_lin (x : EuclideanSpace ℝ (Fin d)) : A.toEuclideanLin x = a • x := by
    simp [A]
  have hsub_lin (x : EuclideanSpace ℝ (Fin d)) : (A - 1).toEuclideanLin x = (a - 1) • x := by
    rw [map_sub, LinearMap.sub_apply, hA_lin, Matrix.toLpLin_one, LinearMap.id_apply, sub_smul,
      one_smul]
  have hsub_sq : (A - 1) ^ 2 = ((a - 1) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hsubA : A - 1 = (a - 1) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      dsimp only [A]
      rw [sub_smul, one_smul]
    rw [hsubA, sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sq]
  have h1 := (wassersteinSq_map_affine_of_posSemidef μ hμ hA h).1
  simp only [hA_lin] at h1
  rw [h1, hsub_sq, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
    trace_secondMomentMatrix_eq_integral_norm_sq μ hμ, hsub_lin, inner_smul_left,
    RCLike.conj_to_real]
  ring

/-! ### Lemma `rk:wasell`: Quadratic Wasserstein distance for elliptic families -/

private def orthogonalLinearIsometryEquiv {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Qᵀ * Q = 1) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearMap := Q.toEuclideanLin
  invFun := Qᵀ.toEuclideanLin
  left_inv x := by
    change (Qᵀ.toEuclideanLin ∘ₗ Q.toEuclideanLin) x = x
    rw [← Matrix.toLpLin_mul_same, hQ, Matrix.toLpLin_one, LinearMap.id_apply]
  right_inv x := by
    change (Q.toEuclideanLin ∘ₗ Qᵀ.toEuclideanLin) x = x
    rw [← Matrix.toLpLin_mul_same, mul_eq_one_comm.mp hQ, Matrix.toLpLin_one,
      LinearMap.id_apply]
  norm_map' x := by
    have hsq : ‖Q.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      have hone : Q.toEuclideanLin x =
          (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (Q.toEuclideanLin x) := by simp
      nth_rw 2 [hone]
      rw [Matrix.inner_toEuclideanLin_toEuclideanLin Q 1 x,
        Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hQ,
        Matrix.toLpLin_one, LinearMap.id_apply]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Mean, covariance, and quadratic Wasserstein distance between two members of a rotationally
invariant location-scale (elliptic) family (`\eqref{eq:W2sig}`): when $\eta$ is isotropic with
mean $0$ and covariance $I_d$, and $S_1, S_2 \succeq 0$, the pushforwards $\mu, \nu$ have means
$m_1, m_2$, covariances $S_1, S_2$, and $W_2^2(\mu, \nu)$ coincides with the Bures–Wasserstein
formula `TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂`. -/
theorem wassersteinSq_ellipticFamily {d : ℕ}
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η] (hη : MemLp id 2 η)
    (hrot : ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), η.map U = η)
    (hmean : ∫ x, x ∂η = 0) (hcov : TauCeti.covMatrix η = 1)
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    let μ := η.map (fun x ↦ m₁ + (CFC.sqrt S₁).toEuclideanLin x)
    let ν := η.map (fun x ↦ m₂ + (CFC.sqrt S₂).toEuclideanLin x)
    (∫ x, x ∂μ = m₁) ∧ TauCeti.covMatrix μ = S₁ ∧
      (∫ x, x ∂ν = m₂) ∧ TauCeti.covMatrix ν = S₂ ∧
      wassersteinSq μ ν = TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ := by
  intro μ ν
  let L := CFC.sqrt S₁
  let M := CFC.sqrt S₂
  have hL : L * Lᵀ = S₁ := hS₁.sqrt_mul_transpose_sqrt
  have hM : M * Mᵀ = S₂ := hS₂.sqrt_mul_transpose_sqrt
  have hφ₁_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ m₁ + L.toEuclideanLin x) =
      fun x ↦ L.toEuclideanLin x + m₁ := funext fun _ ↦ add_comm _ _
  have hφ₂_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ m₂ + M.toEuclideanLin x) =
      fun x ↦ M.toEuclideanLin x + m₂ := funext fun _ ↦ add_comm _ _
  have hφ₁m : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ L.toEuclideanLin x + m₁) η := by
    fun_prop
  have hφ₂m : AEMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ M.toEuclideanLin x + m₂) η := by
    fun_prop
  have hμ_prob : IsProbabilityMeasure μ := by
    dsimp only [μ]; rw [hφ₁_eq]
    exact ⟨by rw [Measure.map_apply_of_aemeasurable hφ₁m MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hν_prob : IsProbabilityMeasure ν := by
    dsimp only [ν]; rw [hφ₂_eq]
    exact ⟨by rw [Measure.map_apply_of_aemeasurable hφ₂m MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hμ_memLp : MemLp id 2 μ := by
    dsimp only [μ]; rw [hφ₁_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hφ₁m).2 (memLp_two_affine hη L m₁)
  have hν_memLp : MemLp id 2 ν := by
    dsimp only [ν]; rw [hφ₂_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hφ₂m).2 (memLp_two_affine hη M m₂)
  have hμ_mean : ∫ y, y ∂μ = m₁ := by
    dsimp only [μ]; rw [hφ₁_eq, integral_map hφ₁m (by fun_prop),
      integral_affine η hη L m₁, hmean, map_zero, zero_add]
  have hν_mean : ∫ y, y ∂ν = m₂ := by
    dsimp only [ν]; rw [hφ₂_eq, integral_map hφ₂m (by fun_prop),
      integral_affine η hη M m₂, hmean, map_zero, zero_add]
  have hμ_cov : TauCeti.covMatrix μ = S₁ := by
    dsimp only [μ]; rw [hφ₁_eq, covMatrix_map_affine η hη L m₁, hcov, Matrix.mul_one, hL]
  have hν_cov : TauCeti.covMatrix ν = S₂ := by
    dsimp only [ν]; rw [hφ₂_eq, covMatrix_map_affine η hη M m₂, hcov, Matrix.mul_one, hM]
  refine ⟨hμ_mean, hμ_cov, hν_mean, hν_cov, ?_⟩
  have hgel : TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ ≤ wassersteinSq μ ν := by
    have h := MeasureTheory.gelbrich_le_wassersteinEDist_toReal_sq hμ_memLp hν_memLp
    rwa [hμ_mean, hν_mean, hμ_cov, hν_cov, ← wassersteinSq_def] at h
  obtain ⟨Q, hQ, hQmax⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet (Lᵀ * M)
  let U := orthogonalLinearIsometryEquiv hQ
  have hU_apply : ∀ x : EuclideanSpace ℝ (Fin d), U x = Q.toEuclideanLin x := fun _ ↦ rfl
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (m₁ + L.toEuclideanLin x, m₂ + M.toEuclideanLin (U x))
  let π := η.map Φ
  have hΦm : Measurable Φ := by fun_prop
  have hπ : TauCeti.IsCoupling π μ ν := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hΦm]; rfl
    · rw [Measure.snd, Measure.map_map measurable_snd hΦm]
      have hcomp : (Prod.snd ∘ Φ) =
          (fun y ↦ m₂ + M.toEuclideanLin y) ∘ U := funext fun x ↦ rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) U.continuous.measurable, hrot U]
  let B : Matrix (Fin d) (Fin d) ℝ := L - M * Q
  have hdiff_eq : ∀ x, (Φ x).1 - (Φ x).2 = B.toEuclideanLin x + (m₁ - m₂) := by
    intro x
    dsimp only [Φ, B]
    rw [hU_apply, map_sub, LinearMap.sub_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    abel
  have hB_mem : MemLp (fun x ↦ B.toEuclideanLin x + (m₁ - m₂)) 2 η :=
    memLp_two_affine hη B (m₁ - m₂)
  have hint_η : Integrable (fun x ↦ ‖B.toEuclideanLin x + (m₁ - m₂)‖ ^ 2) η :=
    (memLp_two_iff_integrable_sq_norm hB_mem.aestronglyMeasurable).mp hB_mem
  have hint_π : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖z.1 - z.2‖ ^ 2) π := by
    rw [integrable_map_measure (by fun_prop) hΦm.aemeasurable]
    exact hint_η.congr (.of_forall fun x ↦ by dsimp only [Function.comp_apply]; rw [hdiff_eq])
  have h2mom_η : secondMomentMatrix η = 1 := by
    have hc := covMatrix_eq_secondMomentMatrix_sub η hη
    rw [hcov, hmean] at hc
    simp only [WithLp.ofLp_zero, Matrix.vecMulVec_zero, sub_zero] at hc
    exact hc.symm
  have hB_mem' : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ B.toEuclideanLin x) 2 η := by
    simpa only [add_zero] using memLp_two_affine hη B 0
  have hquad_η : ∫ x, ‖B.toEuclideanLin x‖ ^ 2 ∂η = Matrix.trace (Bᵀ * B) := by
    have hptq : ∀ x : EuclideanSpace ℝ (Fin d),
        ‖B.toEuclideanLin x‖ ^ 2 = ⟪x, (Bᵀ * B).toEuclideanLin x⟫ := by
      intro x
      rw [← real_inner_self_eq_norm_sq]
      have hone : B.toEuclideanLin x =
          (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (B.toEuclideanLin x) := by simp
      nth_rw 2 [hone]
      rw [Matrix.inner_toEuclideanLin_toEuclideanLin B 1 x,
        ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one]
    simp_rw [hptq]
    rw [integral_inner_toEuclideanLin_self_eq_trace_mul_secondMomentMatrix η hη (Bᵀ * B),
      h2mom_η, Matrix.mul_one]
  have hcost_π : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π = TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ := by
    have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖B.toEuclideanLin x‖ ^ 2) η :=
      (memLp_two_iff_integrable_sq_norm hB_mem'.aestronglyMeasurable).mp hB_mem'
    have hlin : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        2 * ⟪B.toEuclideanLin x, m₁ - m₂⟫) η :=
      ((hB_mem'.integrable one_le_two).inner_const _).const_mul 2
    have hcross : ∫ x, 2 * ⟪B.toEuclideanLin x, m₁ - m₂⟫ ∂η = 0 := by
      have hcomm_in : ∀ x : EuclideanSpace ℝ (Fin d),
          ⟪B.toEuclideanLin x, m₁ - m₂⟫ = ⟪m₁ - m₂, B.toEuclideanLin x⟫ :=
        fun x ↦ real_inner_comm _ _
      simp_rw [hcomm_in]
      rw [integral_const_mul, integral_inner (hB_mem'.integrable one_le_two),
        show ∫ x, B.toEuclideanLin x ∂η = B.toEuclideanLin (∫ x, x ∂η) by
          simpa only [Matrix.toEuclideanCLM_apply, id_eq] using
            (Matrix.toEuclideanCLM (𝕜 := ℝ) B).integral_comp_comm (hη.integrable one_le_two),
        hmean, map_zero, inner_zero_right, mul_zero]
    have hpt : ∀ x, ‖B.toEuclideanLin x + (m₁ - m₂)‖ ^ 2 =
        ‖B.toEuclideanLin x‖ ^ 2 + 2 * ⟪B.toEuclideanLin x, m₁ - m₂⟫ + ‖m₁ - m₂‖ ^ 2 :=
      fun x ↦ norm_add_sq_real _ _
    open scoped Matrix.Norms.Frobenius in
    have hB_frob : Matrix.trace (Bᵀ * B) =
        ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * Matrix.nuclearNorm (Lᵀ * M) := by
      rw [← Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self B]
      exact (Matrix.frobenius_sub_mul_sq_eq_iff_mem_traceMaximizerSet L M hQ).mpr hQmax
    open scoped Matrix.Norms.Frobenius in
    calc
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂π =
          ∫ x, ‖B.toEuclideanLin x + (m₁ - m₂)‖ ^ 2 ∂η := by
        rw [integral_map hΦm.aemeasurable (by fun_prop)]
        exact integral_congr_ae (.of_forall fun x ↦ by
          dsimp only [Function.comp_apply]; rw [hdiff_eq])
      _ = ∫ x, (‖B.toEuclideanLin x‖ ^ 2 + 2 * ⟪B.toEuclideanLin x, m₁ - m₂⟫ +
            ‖m₁ - m₂‖ ^ 2) ∂η := integral_congr_ae (.of_forall hpt)
      _ = Matrix.trace (Bᵀ * B) + ‖m₁ - m₂‖ ^ 2 := by
        rw [integral_add
            (f := fun x ↦ ‖B.toEuclideanLin x‖ ^ 2 + 2 * ⟪B.toEuclideanLin x, m₁ - m₂⟫)
            (hsq.add hlin) (integrable_const _),
          integral_add hsq hlin, hquad_η, hcross, add_zero, integral_const,
          probReal_univ, one_smul]
      _ = ‖m₁ - m₂‖ ^ 2 + ‖L‖ ^ 2 + ‖M‖ ^ 2 - 2 * Matrix.nuclearNorm (Lᵀ * M) := by
        rw [hB_frob]; ring
      _ = TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ := by
        rw [← Matrix.gaussianWassersteinSq_eq_frobenius_sub_nuclearNorm m₁ m₂ L M, hL, hM]
  have hle_edist : TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) ≤
      ENNReal.ofReal (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) := by
    calc
      TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ) =
          TauCeti.wassersteinEDist 2 μ ν ^ (2 : ℝ≥0∞).toReal := by simp
      _ ≤ ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ≥0∞).toReal ∂π :=
          TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
            ENNReal.ofNat_ne_top hπ
      _ = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂π) := by
          simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
            TauCeti.lintegral_edist_sq_eq_ofReal_integral hint_π
      _ = ENNReal.ofReal (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) := by rw [hcost_π]
  have hfin : TauCeti.wassersteinEDist 2 μ ν ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hle_edist
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hle_edist)
  rw [wassersteinEDist_two_rpow_two_eq_ofReal hfin] at hle_edist
  have hle : wassersteinSq μ ν ≤ TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ :=
    (ENNReal.ofReal_le_ofReal_iff (MeasureTheory.gaussianWassersteinSq_nonneg_of_posSemidef
      hS₁ hS₂ m₁ m₂)).mp hle_edist
  exact le_antisymm hle hgel

/-- Specialization of `wassersteinSq_ellipticFamily` when the covariance matrices commute:
$W_2^2(\mu, \nu) = \mathrm{Tr}\bigl((\sqrt{S_1} - \sqrt{S_2})^2\bigr) + \|m_1 - m_2\|^2$. -/
theorem wassersteinSq_ellipticFamily_of_commute {d : ℕ}
    (η : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure η] (hη : MemLp id 2 η)
    (hrot : ∀ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), η.map U = η)
    (hmean : ∫ x, x ∂η = 0) (hcov : TauCeti.covMatrix η = 1)
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hcomm : Commute S₁ S₂) (m₁ m₂ : EuclideanSpace ℝ (Fin d)) :
    let μ := η.map (fun x ↦ m₁ + (CFC.sqrt S₁).toEuclideanLin x)
    let ν := η.map (fun x ↦ m₂ + (CFC.sqrt S₂).toEuclideanLin x)
    wassersteinSq μ ν = Matrix.trace ((CFC.sqrt S₁ - CFC.sqrt S₂) ^ 2) + ‖m₁ - m₂‖ ^ 2 := by
  intro μ ν
  have h1 := (wassersteinSq_ellipticFamily η hη hrot hmean hcov hS₁ hS₂ m₁ m₂).2.2.2.2
  have hS₁_nonneg : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ S₁ := hS₁.nonneg
  have hS₂_nonneg : (0 : Matrix (Fin d) (Fin d) ℝ) ≤ S₂ := hS₂.nonneg
  have hstar₁ : star S₁ = S₁ := hS₁.isHermitian.star_eq
  have hstar₂ : star S₂ = S₂ := hS₂.isHermitian.star_eq
  have hcomm_r1_S₂ : Commute (CFC.sqrt S₁) S₂ := by
    rw [CFC.sqrt_eq_real_sqrt S₁ hS₁_nonneg]
    exact hcomm.cfcₙ (hstar₁ ▸ hcomm) Real.sqrt
  have hcomm_r1_r2 : Commute (CFC.sqrt S₁) (CFC.sqrt S₂) := by
    rw [CFC.sqrt_eq_real_sqrt S₂ hS₂_nonneg]
    exact (hcomm_r1_S₂.symm.cfcₙ (hstar₂ ▸ hcomm_r1_S₂.symm) Real.sqrt).symm
  have hsqrt_sandwich :
      CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁) = CFC.sqrt S₁ * CFC.sqrt S₂ := by
    apply CFC.sqrt_unique
    · calc
        (CFC.sqrt S₁ * CFC.sqrt S₂) * (CFC.sqrt S₁ * CFC.sqrt S₂) =
            CFC.sqrt S₁ * (CFC.sqrt S₂ * CFC.sqrt S₁) * CFC.sqrt S₂ := by
          simp only [Matrix.mul_assoc]
        _ = CFC.sqrt S₁ * (CFC.sqrt S₁ * CFC.sqrt S₂) * CFC.sqrt S₂ := by
          rw [hcomm_r1_r2.eq]
        _ = (CFC.sqrt S₁ * CFC.sqrt S₁) * (CFC.sqrt S₂ * CFC.sqrt S₂) := by
          simp only [Matrix.mul_assoc]
        _ = S₁ * S₂ := by
          rw [CFC.sqrt_mul_sqrt_self S₁ hS₁_nonneg, CFC.sqrt_mul_sqrt_self S₂ hS₂_nonneg]
        _ = S₂ * S₁ := hcomm.eq
        _ = S₂ * (CFC.sqrt S₁ * CFC.sqrt S₁) := by
          rw [CFC.sqrt_mul_sqrt_self S₁ hS₁_nonneg]
        _ = (S₂ * CFC.sqrt S₁) * CFC.sqrt S₁ := (Matrix.mul_assoc _ _ _).symm
        _ = (CFC.sqrt S₁ * S₂) * CFC.sqrt S₁ := by
          rw [hcomm_r1_S₂.eq]
    · exact hcomm_r1_r2.mul_nonneg (CFC.sqrt_nonneg S₁) (CFC.sqrt_nonneg S₂)
  have hsq_expand : (CFC.sqrt S₁ - CFC.sqrt S₂) ^ 2 =
      S₁ + S₂ - 2 • (CFC.sqrt S₁ * CFC.sqrt S₂) := by
    calc
      (CFC.sqrt S₁ - CFC.sqrt S₂) ^ 2 =
          (CFC.sqrt S₁ - CFC.sqrt S₂) * (CFC.sqrt S₁ - CFC.sqrt S₂) := sq _
      _ = CFC.sqrt S₁ * CFC.sqrt S₁ - CFC.sqrt S₁ * CFC.sqrt S₂ -
            CFC.sqrt S₂ * CFC.sqrt S₁ + CFC.sqrt S₂ * CFC.sqrt S₂ := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
          abel
      _ = S₁ + S₂ - 2 • (CFC.sqrt S₁ * CFC.sqrt S₂) := by
          rw [CFC.sqrt_mul_sqrt_self S₁ hS₁_nonneg, CFC.sqrt_mul_sqrt_self S₂ hS₂_nonneg,
            ← hcomm_r1_r2.eq, two_smul]
          abel
  rw [h1, TauCeti.gaussianWassersteinSq_def, hsqrt_sandwich, hsq_expand,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

end Papers.arxiv_2503_11770
