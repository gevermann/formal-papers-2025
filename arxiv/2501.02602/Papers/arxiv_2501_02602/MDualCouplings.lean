module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Chen and Martin Schmoll,
   "Probabilistic frames and Wasserstein distances", arXiv:2501.02602 (2025-06-16),
   https://arxiv.org/abs/2501.02602. Original paper copyright (c) 2025 Dongwei Chen and
   Martin Schmoll, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2501_02602.CongruenceMatrix
public import Papers.arxiv_2501_02602.HyperplaneFrame

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# $\mathbf{M}$-Dual Couplings, Canonical Duals, Equivariance, Convexity, and Giry Mixtures

Theory of $\mathbf{M}$-dual couplings, transport duals, canonical dual frames, linear push-forward
bijections and equivariance, hyperplane $2$-Wasserstein non-degeneracy and uncertainty bounds,
Schur-complement Loewner bounds, convexity of dual sets, and generalized Giry convex mixtures of
couplings on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **$\mathbf{M}$-duals, transport duals & canonical dual**: `MeasureTheory.IsMDualCoupling`,
  `MeasureTheory.mDualPairs`, `MeasureTheory.mDualsOf`, `MeasureTheory.transportDualPairs`,
  `MeasureTheory.transportDuals`, `MeasureTheory.canonicalDual`,
  `MeasureTheory.isMDualCoupling_iff_fromBlocks`,
  `MeasureTheory.IsMDualCoupling.fromBlocks_secondMomentMatrix_eq`,
  `MeasureTheory.IsMDualCoupling.posSemidef_fromBlocks`,
  `MeasureTheory.IsMDualCoupling.integral_norm_sub_sq`,
  `MeasureTheory.IsMDualCoupling.swap`, `MeasureTheory.isMDualCoupling_map_swap_iff`,
  `MeasureTheory.mem_mDualPairs_comm`, `MeasureTheory.mem_transportDualPairs_comm`,
  `MeasureTheory.mem_transportDuals_comm`,
  `MeasureTheory.crossSecondMomentMatrix_graphPlan`,
  `MeasureTheory.crossSecondMomentMatrix_id_toEuclideanLin`,
  `MeasureTheory.isMDualCoupling_graphPlan_canonicalDual`,
  `MeasureTheory.canonicalDual_mem_transportDuals`,
  `MeasureTheory.probFrameMatrix_canonicalDual`, `MeasureTheory.isProbFrame_canonicalDual`.
- **Definite off-diagonal matrices, equivariance & Loewner bounds**:
  `MeasureTheory.IsQuadraticDefinite`, `MeasureTheory.IsQuadraticDefinite.isUnit`,
  `MeasureTheory.isQuadraticDefinite_one`,
  `MeasureTheory.abs_dotProduct_le_wasserstein_orthoProjCompl_mul`,
  `MeasureTheory.wasserstein_orthoProjCompl_mul_pos_of_mem_mDualPairs`,
  `MeasureTheory.isProbFrame_of_mem_mDualPairs`,
  `MeasureTheory.IsMDualCoupling.map_toEuclideanLin`, `MeasureTheory.map_mem_mDualPairs`,
  `MeasureTheory.transportDualToMDualEquiv`, `MeasureTheory.transportDualPairs_nonempty`,
  `MeasureTheory.mDualPairs_nonempty`, `MeasureTheory.map_diag_mem_mDualPairs`,
  `MeasureTheory.map_orthogonal_mem_transportDualPairs`,
  `MeasureTheory.map_contragredient_mem_transportDualPairs`,
  `MeasureTheory.probFrameMatrix_map_sqrt_conj_orthogonal`,
  `MeasureTheory.isProbFrame_of_mem_transportDualPairs`,
  `MeasureTheory.one_le_wasserstein_orthoProjCompl_mul_of_mem_transportDualPairs`,
  `MeasureTheory.posSemidef_probFrameMatrix_sub_mul_inv_mul_of_mem_mDualPairs`,
  `MeasureTheory.posSemidef_probFrameMatrix_sub_inv_of_mem_transportDualPairs`.
- **Convexity & generalized Giry mixtures of couplings**:
  `MeasureTheory.IsMDualCoupling.smul_add_smul`, `MeasureTheory.IsMDualCoupling.convex_comb`,
  `MeasureTheory.convex_mDualPairs`, `MeasureTheory.convex_mDualsOf`,
  `MeasureTheory.convex_transportDualPairs`, `MeasureTheory.convex_transportDuals`,
  `MeasureTheory.secondMomentCouplings`,
  `MeasureTheory.giryMixture_moments_and_mDualCoupling`,
  `MeasureTheory.giryMixture_mem_mDualPairs`,
  `MeasureTheory.exists_dirac_secondMomentCouplings_of_mem_mDualPairs`.

## Source correspondence

`Wasserstein2.tex` (`arXiv:2501.02602`, lines `215–239`,
`1003–1148`, `1167–1169`, `1252–1284`, `1422–1450`):
- `215–227`, `1005–1031`, `1148` (`\label{cond:fix_offdiagoal_coup}`, `\label{cond:transport_dual}`,
  `\label{cond:transport_dual_frame_op}`, `\label{M_frame_matrix}`): `IsMDualCoupling`,
  `mDualPairs`, `mDualsOf`, `transportDualPairs`, `transportDuals`, `canonicalDual`,
  `isMDualCoupling_iff_fromBlocks`, `canonicalDual_mem_transportDuals`,
  `probFrameMatrix_canonicalDual`.
- `231–236`, `1036–1144`, `1167–1169` (`\label{frame_off_identity}`): `IsQuadraticDefinite`,
  `wasserstein_orthoProjCompl_mul_pos_of_mem_mDualPairs`, `isProbFrame_of_mem_mDualPairs`,
  `transportDualToMDualEquiv`, `transportDualPairs_nonempty`, `mDualPairs_nonempty`,
  `map_diag_mem_mDualPairs`, `map_orthogonal_mem_transportDualPairs`,
  `map_contragredient_mem_transportDualPairs`, `probFrameMatrix_map_sqrt_conj_orthogonal`,
  `one_le_wasserstein_orthoProjCompl_mul_of_mem_transportDualPairs`,
  `posSemidef_probFrameMatrix_sub_inv_of_mem_transportDualPairs`,
  `IsMDualCoupling.integral_norm_sub_sq`.
- `228`, `1252–1284` (`\label{convexity_dual}`): `IsMDualCoupling.smul_add_smul`,
  `IsMDualCoupling.convex_comb`, `convex_mDualPairs`, `convex_mDualsOf`,
  `convex_transportDualPairs`, `convex_transportDuals`.
- `1422–1450`: `secondMomentCouplings`, `giryMixture_moments_and_mDualCoupling`,
  `giryMixture_mem_mDualPairs`, `exists_dirac_secondMomentCouplings_of_mem_mDualPairs`.
-/

@[expose] public section

noncomputable section

open Filter Matrix _root_.MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2501_02602

namespace MeasureTheory

section LinearHelpers
variable {n : ℕ}

private lemma measurable_toEuclideanLin (A : Matrix (Fin n) (Fin n) ℝ) :
    Measurable A.toEuclideanLin :=
  A.toEuclideanLin.toContinuousLinearMap.continuous.measurable

private lemma hasFiniteMoment_map_matrix {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : TauCeti.HasFiniteMoment 2 μ) (A : Matrix (Fin n) (Fin n) ℝ) :
    TauCeti.HasFiniteMoment 2 (μ.map A.toEuclideanLin) :=
  hasFiniteMoment_map_clm hμ A.toEuclideanLin.toContinuousLinearMap

private lemma map_map_toEuclideanLin (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    (μ.map B.toEuclideanLin).map A.toEuclideanLin = μ.map (A * B).toEuclideanLin := by
  rw [Measure.map_map (measurable_toEuclideanLin A) (measurable_toEuclideanLin B)]
  congr 1; ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one :
    ((1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin :
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = id := by
  ext x i; simp

private lemma hasFiniteMoment_two_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → EuclideanSpace ℝ (Fin n)} (hf : MemLp f 2 μ) :
    TauCeti.HasFiniteMoment 2 (μ.map f) := by
  refine TauCeti.hasFiniteMoment_def.mpr ⟨0, ?_⟩
  rw [memLp_map_measure_iff measurable_edist_right.aestronglyMeasurable
    hf.aestronglyMeasurable.aemeasurable]
  exact (memLp_congr_eNorm (measurable_edist_right.comp_aemeasurable
    hf.aestronglyMeasurable.aemeasurable).aestronglyMeasurable hf.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by simp [eDist_eq_eNorm_sub])).mpr hf

private lemma isProbFrame_stdGaussian :
    IsProbFrame (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine IsParsevalProbFrame.isProbFrame ⟨inferInstance, ?_, fun x ↦ ?_⟩
  · simpa only [Measure.map_id] using
      hasFiniteMoment_two_of_memLp (IsGaussian.memLp_two_id (μ := stdGaussian _))
  · let A : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec x.ofLp x.ofLp
    have hpt (g : EuclideanSpace ℝ (Fin n)) : ⟪x, g⟫_ℝ ^ 2 = ⟪g, A.toEuclideanLin g⟫_ℝ := by
      simp only [A, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have htr : A.trace = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Matrix.trace]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [A, Matrix.vecMulVec_apply, Real.norm_eq_abs, sq]
    simp_rw [hpt]; rw [ProbabilityTheory.integral_quadraticForm_stdGaussian A, htr]

end LinearHelpers

/-! ### 1. $\mathbf{M}$-Dual Couplings, Transport Duals, and the Canonical Dual -/

section MDuals
variable {n : ℕ}

/-- A measure `γ` on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` is an
**`M`-dual coupling** of `μ` and `ν` if `μ` and `ν` are probability measures with finite second
moments, `γ` couples `μ` and `ν`, and its cross-second-moment matrix `∫ x yᵀ dγ(x, y)` equals `M`.
-/
def IsMDualCoupling (M : Matrix (Fin n) (Fin n) ℝ)
    (γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    TauCeti.HasFiniteMoment 2 μ ∧ TauCeti.HasFiniteMoment 2 ν ∧
    TauCeti.IsCoupling γ μ ν ∧
    ProbabilityTheory.crossSecondMomentMatrix γ Prod.fst Prod.snd = M

/-- Definitional equation for `MeasureTheory.IsMDualCoupling`. -/
theorem isMDualCoupling_def (M : Matrix (Fin n) (Fin n) ℝ)
    (γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    IsMDualCoupling M γ μ ν =
      (IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
        TauCeti.HasFiniteMoment 2 μ ∧ TauCeti.HasFiniteMoment 2 ν ∧
        TauCeti.IsCoupling γ μ ν ∧
        ProbabilityTheory.crossSecondMomentMatrix γ Prod.fst Prod.snd = M) := rfl

@[simp, grind =] theorem isMDualCoupling_iff (M : Matrix (Fin n) (Fin n) ℝ)
    (γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    IsMDualCoupling M γ μ ν ↔
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      TauCeti.HasFiniteMoment 2 μ ∧ TauCeti.HasFiniteMoment 2 ν ∧
      TauCeti.IsCoupling γ μ ν ∧
      ProbabilityTheory.crossSecondMomentMatrix γ Prod.fst Prod.snd = M := Iff.rfl

/-- The set $D(\mathbf{M})$ of `M`-dual pairs `(μ, ν)` of probability measures with finite second
moments on `EuclideanSpace ℝ (Fin n)`. -/
def mDualPairs (M : Matrix (Fin n) (Fin n) ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin n)) × Measure (EuclideanSpace ℝ (Fin n))) :=
  {p | ∃ γ, IsMDualCoupling M γ p.1 p.2}

/-- Definitional equation for `MeasureTheory.mDualPairs`. -/
theorem mDualPairs_def (M : Matrix (Fin n) (Fin n) ℝ) :
    mDualPairs M = {p | ∃ γ, IsMDualCoupling M γ p.1 p.2} := rfl

@[simp, grind =] theorem mem_mDualPairs_iff (M : Matrix (Fin n) (Fin n) ℝ)
    (p : Measure (EuclideanSpace ℝ (Fin n)) × Measure (EuclideanSpace ℝ (Fin n))) :
    p ∈ mDualPairs M ↔ ∃ γ, IsMDualCoupling M γ p.1 p.2 := Iff.rfl

/-- The fiber $D_\mu(\mathbf{M})$ of `M`-duals of a fixed first marginal `μ`. -/
def mDualsOf (M : Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {ν | (μ, ν) ∈ mDualPairs M}

/-- Definitional equation for `MeasureTheory.mDualsOf`. -/
theorem mDualsOf_def (M : Matrix (Fin n) (Fin n) ℝ) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    mDualsOf M μ = {ν | (μ, ν) ∈ mDualPairs M} := rfl

@[simp, grind =] theorem mem_mDualsOf_iff (M : Matrix (Fin n) (Fin n) ℝ)
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    ν ∈ mDualsOf M μ ↔ (μ, ν) ∈ mDualPairs M := Iff.rfl

/-- The set $D(\mathbf{Id})$ of transport-dual pairs on `EuclideanSpace ℝ (Fin n)`. -/
def transportDualPairs (n : ℕ) :
    Set (Measure (EuclideanSpace ℝ (Fin n)) × Measure (EuclideanSpace ℝ (Fin n))) :=
  mDualPairs (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definitional equation for `MeasureTheory.transportDualPairs`. -/
theorem transportDualPairs_def (n : ℕ) :
    transportDualPairs n = mDualPairs (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

@[simp, grind =] theorem mem_transportDualPairs_iff
    (p : Measure (EuclideanSpace ℝ (Fin n)) × Measure (EuclideanSpace ℝ (Fin n))) :
    p ∈ transportDualPairs n ↔ p ∈ mDualPairs (1 : Matrix (Fin n) (Fin n) ℝ) := Iff.rfl

/-- The set $D_\mu = D_\mu(\mathbf{Id})$ of transport duals of `μ`. -/
def transportDuals (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  mDualsOf 1 μ

/-- Definitional equation for `MeasureTheory.transportDuals`. -/
theorem transportDuals_def (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    transportDuals μ = mDualsOf 1 μ := rfl

@[simp, grind =] theorem mem_transportDuals_iff (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    ν ∈ transportDuals μ ↔ ν ∈ mDualsOf 1 μ := Iff.rfl

/-- The **canonical dual** $\mu_c = (S_\mu^{-1})_\# \mu$ of `μ` on `EuclideanSpace ℝ (Fin n)`. -/
def canonicalDual (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  μ.map (probFrameMatrix μ)⁻¹.toEuclideanLin

/-- Definitional equation for `MeasureTheory.canonicalDual`. -/
theorem canonicalDual_def (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    canonicalDual μ = μ.map (probFrameMatrix μ)⁻¹.toEuclideanLin := rfl

section MDualAPI
variable {M : Matrix (Fin n) (Fin n) ℝ}
  {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
  {μ ν : Measure (EuclideanSpace ℝ (Fin n))}

/-- The first marginal of an `M`-dual coupling is a probability measure. -/
theorem IsMDualCoupling.isProbabilityMeasure_left (h : IsMDualCoupling M γ μ ν) :
    IsProbabilityMeasure μ := h.1

/-- The second marginal of an `M`-dual coupling is a probability measure. -/
theorem IsMDualCoupling.isProbabilityMeasure_right (h : IsMDualCoupling M γ μ ν) :
    IsProbabilityMeasure ν := h.2.1

/-- The first marginal of an `M`-dual coupling has finite second moment. -/
theorem IsMDualCoupling.hasFiniteMoment_left (h : IsMDualCoupling M γ μ ν) :
    TauCeti.HasFiniteMoment 2 μ := h.2.2.1

/-- The second marginal of an `M`-dual coupling has finite second moment. -/
theorem IsMDualCoupling.hasFiniteMoment_right (h : IsMDualCoupling M γ μ ν) :
    TauCeti.HasFiniteMoment 2 ν := h.2.2.2.1

/-- An `M`-dual coupling of `(μ, ν)` is a measure coupling of `μ` and `ν`. -/
theorem IsMDualCoupling.isCoupling (h : IsMDualCoupling M γ μ ν) :
    TauCeti.IsCoupling γ μ ν := h.2.2.2.2.1

/-- An `M`-dual coupling has cross-second-moment matrix equal to `M`. -/
theorem IsMDualCoupling.crossSecondMomentMatrix_eq (h : IsMDualCoupling M γ μ ν) :
    ProbabilityTheory.crossSecondMomentMatrix γ Prod.fst Prod.snd = M := h.2.2.2.2.2

/-- Every `M`-dual coupling is itself a probability measure on the product space. -/
theorem IsMDualCoupling.isProbabilityMeasure_coupling (h : IsMDualCoupling M γ μ ν) :
    IsProbabilityMeasure γ := by
  have := h.isProbabilityMeasure_left; exact h.isCoupling.isProbabilityMeasure

/-- The first coordinate projection belongs to `L²(γ)` for any `M`-dual coupling `γ`. -/
theorem IsMDualCoupling.memLp_fst (h : IsMDualCoupling M γ μ ν) : MemLp Prod.fst 2 γ := by
  have := h.isProbabilityMeasure_left
  exact h.hasFiniteMoment_left.memLp_id.comp_measurePreserving h.isCoupling.measurePreserving_fst

/-- The second coordinate projection belongs to `L²(γ)` for any `M`-dual coupling `γ`. -/
theorem IsMDualCoupling.memLp_snd (h : IsMDualCoupling M γ μ ν) : MemLp Prod.snd 2 γ := by
  have := h.isProbabilityMeasure_right
  exact h.hasFiniteMoment_right.memLp_id.comp_measurePreserving h.isCoupling.measurePreserving_snd

private lemma secondMomentMatrix_fst_of_isCoupling [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hγ : TauCeti.IsCoupling γ μ ν) :
    ProbabilityTheory.secondMomentMatrix γ Prod.fst = probFrameMatrix μ := by
  rw [probFrameMatrix_eq_secondMomentMatrix hμ]; ext i j
  exact hγ.integral_comp_fst (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j)
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable)

private lemma secondMomentMatrix_snd_of_isCoupling [IsFiniteMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν) (hγ : TauCeti.IsCoupling γ μ ν) :
    ProbabilityTheory.secondMomentMatrix γ Prod.snd = probFrameMatrix ν := by
  rw [probFrameMatrix_eq_secondMomentMatrix hν]; ext i j
  exact hγ.integral_comp_snd (f := fun y : EuclideanSpace ℝ (Fin n) ↦ y i * y j)
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable)

/-- Block second-moment matrix characterization of `MeasureTheory.IsMDualCoupling`. -/
theorem isMDualCoupling_iff_fromBlocks (M : Matrix (Fin n) (Fin n) ℝ)
    (γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (μ ν : Measure (EuclideanSpace ℝ (Fin n))) :
    IsMDualCoupling M γ μ ν ↔
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      TauCeti.HasFiniteMoment 2 μ ∧ TauCeti.HasFiniteMoment 2 ν ∧
      TauCeti.IsCoupling γ μ ν ∧
      Matrix.fromBlocks (ProbabilityTheory.secondMomentMatrix γ Prod.fst)
        (ProbabilityTheory.crossSecondMomentMatrix γ Prod.fst Prod.snd)
        (ProbabilityTheory.crossSecondMomentMatrix γ Prod.snd Prod.fst)
        (ProbabilityTheory.secondMomentMatrix γ Prod.snd) =
      Matrix.fromBlocks (probFrameMatrix μ) M Mᵀ (probFrameMatrix ν) := by
  rw [isMDualCoupling_iff]
  refine and_congr_right fun hprobμ ↦ and_congr_right fun hprobν ↦
    and_congr_right fun hmomμ ↦ and_congr_right fun hmomν ↦
      and_congr_right fun hγ ↦ ?_
  rw [Matrix.fromBlocks_inj, secondMomentMatrix_fst_of_isCoupling hmomμ hγ,
    secondMomentMatrix_snd_of_isCoupling hmomν hγ,
    ← ProbabilityTheory.crossSecondMomentMatrix_transpose γ Prod.fst Prod.snd]
  exact ⟨fun h ↦ ⟨rfl, h, congrArg Matrix.transpose h, rfl⟩, fun h ↦ h.2.1⟩

/-- The joint `2 × 2` block second-moment matrix of an `M`-dual coupling has blocks `S_μ`, `M`,
`Mᵀ`, and `S_ν`. -/
theorem IsMDualCoupling.fromBlocks_secondMomentMatrix_eq (h : IsMDualCoupling M γ μ ν) :
    Matrix.fromBlocks (ProbabilityTheory.secondMomentMatrix γ Prod.fst)
      (ProbabilityTheory.crossSecondMomentMatrix γ Prod.fst Prod.snd)
      (ProbabilityTheory.crossSecondMomentMatrix γ Prod.snd Prod.fst)
      (ProbabilityTheory.secondMomentMatrix γ Prod.snd) =
    Matrix.fromBlocks (probFrameMatrix μ) M Mᵀ (probFrameMatrix ν) :=
  ((isMDualCoupling_iff_fromBlocks M γ μ ν).mp h).2.2.2.2.2

/-- The block matrix `fromBlocks (probFrameMatrix μ) M Mᵀ (probFrameMatrix ν)` of any `M`-dual
coupling is positive semidefinite. -/
theorem IsMDualCoupling.posSemidef_fromBlocks (h : IsMDualCoupling M γ μ ν) :
    (Matrix.fromBlocks (probFrameMatrix μ) M Mᵀ (probFrameMatrix ν)).PosSemidef := by
  rw [← h.fromBlocks_secondMomentMatrix_eq]
  exact ProbabilityTheory.posSemidef_fromBlocks_secondMoment h.memLp_fst h.memLp_snd

/-- Squared displacement integral identity `∫ ‖x - y‖² dγ = tr S_μ + tr S_ν - 2 tr M` for any
`M`-dual coupling `γ`. -/
theorem IsMDualCoupling.integral_norm_sub_sq (h : IsMDualCoupling M γ μ ν) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ =
      (probFrameMatrix μ).trace + (probFrameMatrix ν).trace - 2 * M.trace := by
  have := h.isProbabilityMeasure_left; have := h.isProbabilityMeasure_right
  have hid := ProbabilityTheory.integral_norm_mulVec_sub_sq h.memLp_fst h.memLp_snd
    (1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
  simp only [toEuclideanLin_one, id_eq, transpose_one, Matrix.one_mul,
    secondMomentMatrix_fst_of_isCoupling h.hasFiniteMoment_left h.isCoupling,
    secondMomentMatrix_snd_of_isCoupling h.hasFiniteMoment_right h.isCoupling,
    ← ProbabilityTheory.crossSecondMomentMatrix_transpose γ Prod.fst Prod.snd,
    h.crossSecondMomentMatrix_eq, trace_transpose] at hid
  exact hid

/-- Coordinate swap sends an `M`-dual coupling of `(μ, ν)` to an `Mᵀ`-dual coupling of `(ν, μ)`. -/
theorem IsMDualCoupling.swap (h : IsMDualCoupling M γ μ ν) :
    IsMDualCoupling Mᵀ (γ.map Prod.swap) ν μ := by
  refine ⟨h.isProbabilityMeasure_right, h.isProbabilityMeasure_left,
    h.hasFiniteMoment_right, h.hasFiniteMoment_left, h.isCoupling.swap, ?_⟩
  ext i j
  have hmeas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1 i * z.2 j)
      (γ.map Prod.swap) :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd))).aestronglyMeasurable
  rw [ProbabilityTheory.crossSecondMomentMatrix_apply,
    integral_map measurable_swap.aemeasurable hmeas]
  simp only [Prod.fst_swap, Prod.snd_swap, mul_comm, ← h.crossSecondMomentMatrix_eq,
    transpose_apply, ProbabilityTheory.crossSecondMomentMatrix_apply]

/-- Swapping coordinates gives an equivalence between `M`-dual couplings of `(μ, ν)` and `Mᵀ`-dual
couplings of `(ν, μ)`. -/
@[grind =] theorem isMDualCoupling_map_swap_iff :
    IsMDualCoupling Mᵀ (γ.map Prod.swap) ν μ ↔ IsMDualCoupling M γ μ ν := by
  refine ⟨fun h ↦ ?_, IsMDualCoupling.swap⟩
  have h' := h.swap
  rwa [transpose_transpose, Measure.map_map measurable_swap measurable_swap,
    Prod.swap_swap_eq, Measure.map_id] at h'

/-- Symmetry of `MeasureTheory.mDualPairs`: `(μ, ν) ∈ mDualPairs M ↔ (ν, μ) ∈ mDualPairs Mᵀ`. -/
theorem mem_mDualPairs_comm : (μ, ν) ∈ mDualPairs M ↔ (ν, μ) ∈ mDualPairs Mᵀ :=
  ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ.map Prod.swap, hγ.swap⟩,
   fun ⟨γ, hγ⟩ ↦ ⟨γ.map Prod.swap, by simpa only [transpose_transpose] using hγ.swap⟩⟩

/-- Symmetry of `MeasureTheory.transportDualPairs`: `(μ, ν) ∈ transportDualPairs n ↔
(ν, μ) ∈ transportDualPairs n`. -/
theorem mem_transportDualPairs_comm :
    (μ, ν) ∈ transportDualPairs n ↔ (ν, μ) ∈ transportDualPairs n := by
  simpa only [mem_transportDualPairs_iff, transpose_one] using
    mem_mDualPairs_comm (M := (1 : Matrix (Fin n) (Fin n) ℝ)) (μ := μ) (ν := ν)

/-- Symmetry of `MeasureTheory.transportDuals`: `ν ∈ transportDuals μ ↔ μ ∈ transportDuals ν`. -/
theorem mem_transportDuals_comm :
    ν ∈ transportDuals μ ↔ μ ∈ transportDuals ν :=
  mem_transportDualPairs_comm

end MDualAPI

section CanonicalDual
variable {μ : Measure (EuclideanSpace ℝ (Fin n))}

/-- Cross-second-moment matrix of a deterministic graph plan `graphPlan f μ`. -/
theorem crossSecondMomentMatrix_graphPlan
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf : AEMeasurable f μ) :
    ProbabilityTheory.crossSecondMomentMatrix (TauCeti.graphPlan f μ) Prod.fst Prod.snd =
      ProbabilityTheory.crossSecondMomentMatrix μ id f := by
  ext i j
  have hmeas : AEStronglyMeasurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1 i * z.2 j)
      (TauCeti.graphPlan f μ) :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd))).aestronglyMeasurable
  rw [ProbabilityTheory.crossSecondMomentMatrix_apply, TauCeti.integral_graphPlan hf hmeas,
    ProbabilityTheory.crossSecondMomentMatrix_apply]
  rfl

/-- Under finite second moment on a finite measure,
`crossSecondMomentMatrix μ id A.toEuclideanLin = probFrameMatrix μ * Aᵀ`. -/
theorem crossSecondMomentMatrix_id_toEuclideanLin [IsFiniteMeasure μ]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (A : Matrix (Fin n) (Fin n) ℝ) :
    ProbabilityTheory.crossSecondMomentMatrix μ id A.toEuclideanLin =
      probFrameMatrix μ * Aᵀ := by
  rw [probFrameMatrix_eq_secondMomentMatrix hμ]; ext i j
  have hcoord (k : Fin n) : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ x k) 2 μ :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hμ.memLp_id
  have hint (k : Fin n) : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ A j k * (x i * x k)) μ :=
    ((hcoord i).integrable_mul (hcoord k)).const_mul (A j k)
  have hpt (x : EuclideanSpace ℝ (Fin n)) :
      x i * (A.toEuclideanLin x) j = ∑ k : Fin n, A j k * (x i * x k) := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [ProbabilityTheory.crossSecondMomentMatrix_apply]
  simp_rw [id_eq, hpt, integral_finsetSum _ fun k _ ↦ hint k, integral_const_mul]
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [ProbabilityTheory.secondMomentMatrix_apply, Matrix.transpose_apply]; exact mul_comm _ _

/-- For a probabilistic frame `μ`, the frame matrix of `canonicalDual μ` is `(probFrameMatrix μ)⁻¹`.
-/
theorem probFrameMatrix_canonicalDual (hμ : IsProbFrame μ) :
    probFrameMatrix (canonicalDual μ) = (probFrameMatrix μ)⁻¹ := by
  have hprob := hμ.isProbabilityMeasure; have hmom := hμ.hasFiniteMoment
  have hS : (probFrameMatrix μ).PosDef := (posDef_probFrameMatrix_iff hprob hmom).mpr hμ
  let _ : Invertible (probFrameMatrix μ) := hS.isUnit.invertible
  have hSt : ((probFrameMatrix μ)⁻¹)ᵀ = (probFrameMatrix μ)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.inv.isHermitian.eq
  rw [canonicalDual_def, probFrameMatrix_map_toEuclideanLin hmom, Matrix.inv_mul_of_invertible,
    Matrix.one_mul, hSt]

/-- The canonical dual of a probabilistic frame is again a probabilistic frame. -/
theorem isProbFrame_canonicalDual (hμ : IsProbFrame μ) :
    IsProbFrame (canonicalDual μ) := by
  have hprob := hμ.isProbabilityMeasure; have hmom := hμ.hasFiniteMoment
  have hS : (probFrameMatrix μ).PosDef := (posDef_probFrameMatrix_iff hprob hmom).mpr hμ
  have hprob_c : IsProbabilityMeasure (canonicalDual μ) := by
    rw [canonicalDual_def]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_toEuclideanLin _).aemeasurable).mpr
      hprob
  have hmom_c : TauCeti.HasFiniteMoment 2 (canonicalDual μ) := by
    rw [canonicalDual_def]; exact hasFiniteMoment_map_matrix hmom _
  exact (posDef_probFrameMatrix_iff hprob_c hmom_c).mp (probFrameMatrix_canonicalDual hμ ▸ hS.inv)

/-- For a probabilistic frame `μ`, the graph plan of `(probFrameMatrix μ)⁻¹.toEuclideanLin` is a
transport-dual coupling between `μ` and `canonicalDual μ`. -/
theorem isMDualCoupling_graphPlan_canonicalDual (hμ : IsProbFrame μ) :
    IsMDualCoupling 1 (TauCeti.graphPlan (probFrameMatrix μ)⁻¹.toEuclideanLin μ)
      μ (canonicalDual μ) := by
  have hprob := hμ.isProbabilityMeasure; have hmom := hμ.hasFiniteMoment
  have hS : (probFrameMatrix μ).PosDef := (posDef_probFrameMatrix_iff hprob hmom).mpr hμ
  let _ : Invertible (probFrameMatrix μ) := hS.isUnit.invertible
  have hSt : ((probFrameMatrix μ)⁻¹)ᵀ = (probFrameMatrix μ)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.inv.isHermitian.eq
  have hm := (measurable_toEuclideanLin (probFrameMatrix μ)⁻¹).aemeasurable (μ := μ)
  refine ⟨hprob, (isProbFrame_canonicalDual hμ).isProbabilityMeasure, hmom,
    (isProbFrame_canonicalDual hμ).hasFiniteMoment, ?_, ?_⟩
  · rw [canonicalDual_def]; exact TauCeti.isCoupling_graphPlan_map hm
  · rw [crossSecondMomentMatrix_graphPlan hm,
      crossSecondMomentMatrix_id_toEuclideanLin hmom, hSt, Matrix.mul_inv_of_invertible]

/-- For a probabilistic frame `μ`, `canonicalDual μ` belongs to `transportDuals μ`. -/
theorem canonicalDual_mem_transportDuals (hμ : IsProbFrame μ) :
    canonicalDual μ ∈ transportDuals μ :=
  ⟨_, isMDualCoupling_graphPlan_canonicalDual hμ⟩

end CanonicalDual
end MDuals

/-! ### 2. Quadratic-Definite Matrices, Push-Forward Equivariance, and Hyperplane Bounds -/

section DefiniteAndEquivariance
variable {n : ℕ}

/-- A real `n × n` matrix `M` is **quadratic-definite** if its quadratic form `z ↦ zᵀ M z` is
strictly positive on `EuclideanSpace ℝ (Fin n) \ {0}` or strictly negative on
`EuclideanSpace ℝ (Fin n) \ {0}` (without requiring `M` to be symmetric). -/
def IsQuadraticDefinite (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → 0 < z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)) ∨
    (∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) < 0)

/-- Definitional equation for `MeasureTheory.IsQuadraticDefinite`. -/
theorem isQuadraticDefinite_def (M : Matrix (Fin n) (Fin n) ℝ) :
    IsQuadraticDefinite M =
      ((∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → 0 < z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)) ∨
        (∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) < 0)) := rfl

@[simp, grind =] theorem isQuadraticDefinite_iff (M : Matrix (Fin n) (Fin n) ℝ) :
    IsQuadraticDefinite M ↔
      (∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → 0 < z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)) ∨
        (∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → z.ofLp ⬝ᵥ (M *ᵥ z.ofLp) < 0) := Iff.rfl

/-- For a quadratic-definite matrix `M` and `z ≠ 0`, `0 < |z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)|`. -/
theorem IsQuadraticDefinite.abs_dotProduct_mulVec_pos {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsQuadraticDefinite M) {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    0 < |z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)| :=
  hM.elim (fun hpos ↦ abs_pos.mpr (hpos z hz).ne') (fun hneg ↦ abs_pos.mpr (hneg z hz).ne)

/-- Every quadratic-definite `n × n` real matrix is invertible (`IsUnit`). -/
theorem IsQuadraticDefinite.isUnit {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsQuadraticDefinite M) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hpos := hM.abs_dotProduct_mulVec_pos (z := toLp 2 v)
    (fun h0 ↦ hv_ne (congrArg WithLp.ofLp h0))
  change 0 < |v ⬝ᵥ (M *ᵥ v)| at hpos
  rw [hv0, dotProduct_zero, abs_zero] at hpos; exact lt_irrefl 0 hpos

/-- The identity matrix is quadratic-definite on `EuclideanSpace ℝ (Fin n)`. -/
theorem isQuadraticDefinite_one : IsQuadraticDefinite (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine Or.inl fun z hz ↦ ?_
  have hsq : z.ofLp ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ z.ofLp) = ‖z‖ ^ 2 := by
    rw [one_mulVec, EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  exact hsq ▸ sq_pos_of_pos (norm_pos_iff.mpr hz)

/-- Cauchy–Schwarz hyperplane Wasserstein bound for any `(μ, ν) ∈ mDualPairs M` and unit vector `z`:
`|zᵀ M z| ≤ W_2(μ, (π_{z^⊥})_# μ) * W_2(ν, (π_{z^⊥})_# ν)`. -/
theorem abs_dotProduct_le_wasserstein_orthoProjCompl_mul {M : Matrix (Fin n) (Fin n) ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (h : (μ, ν) ∈ mDualPairs M)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    |z.ofLp ⬝ᵥ (M *ᵥ z.ofLp)| ≤
      (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl z))).toReal *
        (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl z))).toReal := by
  obtain ⟨γ, hγ⟩ := h
  have := hγ.isProbabilityMeasure_left; have := hγ.isProbabilityMeasure_right
  have hcs := ProbabilityTheory.abs_dotProduct_crossSecondMomentMatrix_mulVec_le
    hγ.memLp_fst hγ.memLp_snd z.ofLp z.ofLp
  rwa [hγ.crossSecondMomentMatrix_eq,
    secondMomentMatrix_fst_of_isCoupling hγ.hasFiniteMoment_left hγ.isCoupling,
    secondMomentMatrix_snd_of_isCoupling hγ.hasFiniteMoment_right hγ.isCoupling,
    ← wasserstein_two_orthoProjCompl_sq_eq_quadForm hγ.hasFiniteMoment_left hz,
    ← wasserstein_two_orthoProjCompl_sq_eq_quadForm hγ.hasFiniteMoment_right hz,
    Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_sq ENNReal.toReal_nonneg] at hcs

/-- If `M` is quadratic-definite and `(μ, ν) ∈ mDualPairs M`, then for every unit vector
`z ∈ S^{n-1}`, the product of hyperplane 2-Wasserstein distances is strictly positive. -/
theorem wasserstein_orthoProjCompl_mul_pos_of_mem_mDualPairs {M : Matrix (Fin n) (Fin n) ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hM : IsQuadraticDefinite M)
    (h : (μ, ν) ∈ mDualPairs M) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    0 < (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl z))).toReal *
      (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl z))).toReal := by
  have hz0 : z ≠ 0 := fun h0 ↦
    zero_ne_one (α := ℝ) (by simpa [h0] using mem_sphere_zero_iff_norm.mp hz)
  exact (hM.abs_dotProduct_mulVec_pos hz0).trans_le
    (abs_dotProduct_le_wasserstein_orthoProjCompl_mul h hz)

/-- If `M` is quadratic-definite and `(μ, ν) ∈ mDualPairs M`, then both `μ` and `ν` are
probabilistic frames. -/
theorem isProbFrame_of_mem_mDualPairs {M : Matrix (Fin n) (Fin n) ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (hM : IsQuadraticDefinite M)
    (h : (μ, ν) ∈ mDualPairs M) : IsProbFrame μ ∧ IsProbFrame ν := by
  obtain ⟨γ, hγ⟩ := h
  have := hγ.isProbabilityMeasure_left; have := hγ.isProbabilityMeasure_right
  have hof2 : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
  have hmomμ : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) μ := hof2.symm ▸ hγ.hasFiniteMoment_left
  have hmomν : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) ν := hof2.symm ▸ hγ.hasFiniteMoment_right
  have hpos (z : EuclideanSpace ℝ (Fin n))
      (hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      0 < (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl z))).toReal ∧
        0 < (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl z))).toReal := by
    have hp := wasserstein_orthoProjCompl_mul_pos_of_mem_mDualPairs hM ⟨γ, hγ⟩ hz
    refine ⟨?_, ?_⟩ <;> by_contra! hle
    · rw [le_antisymm hle ENNReal.toReal_nonneg, zero_mul] at hp; exact lt_irrefl 0 hp
    · rw [le_antisymm hle ENNReal.toReal_nonneg, mul_zero] at hp; exact lt_irrefl 0 hp
  refine ⟨(isProbPFrame_two_iff μ).mp ((isProbPFrame_iff_forall_sphere_wasserstein_pos
      (by norm_num) hmomμ).mpr fun z hz ↦ hof2.symm ▸ (hpos z hz).1),
    (isProbPFrame_two_iff ν).mp ((isProbPFrame_iff_forall_sphere_wasserstein_pos
      (by norm_num) hmomν).mpr fun z hz ↦ hof2.symm ▸ (hpos z hz).2)⟩

/-- Coordinatewise linear push-forward `(A × B)_# γ` sends an `M`-dual coupling of `(μ, ν)` to an
`(A * M * Bᵀ)`-dual coupling of `(A_# μ, B_# ν)`. -/
theorem IsMDualCoupling.map_toEuclideanLin {M : Matrix (Fin n) (Fin n) ℝ}
    {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (h : IsMDualCoupling M γ μ ν)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    IsMDualCoupling (A * M * Bᵀ)
      (γ.map (Prod.map A.toEuclideanLin B.toEuclideanLin))
      (μ.map A.toEuclideanLin) (ν.map B.toEuclideanLin) := by
  have := h.isProbabilityMeasure_left; have := h.isProbabilityMeasure_right
  refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_toEuclideanLin A).aemeasurable).mpr ‹_›,
    (Measure.isProbabilityMeasure_map_iff (measurable_toEuclideanLin B).aemeasurable).mpr ‹_›,
    hasFiniteMoment_map_matrix h.hasFiniteMoment_left A,
    hasFiniteMoment_map_matrix h.hasFiniteMoment_right B,
    h.isCoupling.map (measurable_toEuclideanLin A) (measurable_toEuclideanLin B), ?_⟩
  ext i j
  have hmeas : AEStronglyMeasurable
      (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.1 i * w.2 j)
      (γ.map (Prod.map A.toEuclideanLin B.toEuclideanLin)) :=
    ((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_snd))).aestronglyMeasurable
  rw [ProbabilityTheory.crossSecondMomentMatrix_apply,
    integral_map ((measurable_toEuclideanLin A).prodMap (measurable_toEuclideanLin B)).aemeasurable
      hmeas]
  simp_rw [Prod.map_fst, Prod.map_snd, show ∀ z : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n), (A.toEuclideanLin z.1) i * (B.toEuclideanLin z.2) j =
      ((fun k ↦ A i k) ⬝ᵥ z.1.ofLp) * ((fun l ↦ B j l) ⬝ᵥ z.2.ofLp) from fun z ↦ by
        simp [Matrix.toLpLin_apply, Matrix.mulVec]]
  rw [← ProbabilityTheory.dotProduct_crossSecondMomentMatrix_mulVec h.memLp_fst h.memLp_snd,
    h.crossSecondMomentMatrix_eq]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linear push-forward law on `mDualPairs`: `(μ, ν) ∈ mDualPairs M` implies
`(A_# μ, B_# ν) ∈ mDualPairs (A * M * Bᵀ)`. -/
theorem map_mem_mDualPairs {M : Matrix (Fin n) (Fin n) ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (h : (μ, ν) ∈ mDualPairs M)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    (μ.map A.toEuclideanLin, ν.map B.toEuclideanLin) ∈ mDualPairs (A * M * Bᵀ) := by
  rcases h with ⟨_, hγ⟩; exact ⟨_, hγ.map_toEuclideanLin A B⟩

/-- Explicit bijection $D(\mathbf{Id}) \simeq D(\mathbf{M})$ given by
`p ↦ (p.1, (Mᵀ)_# p.2)` for any invertible matrix `M`. -/
def transportDualToMDualEquiv {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    transportDualPairs n ≃ mDualPairs M where
  toFun p := ⟨(p.1.1, p.1.2.map Mᵀ.toEuclideanLin), by
    simpa only [toEuclideanLin_one, Measure.map_id, Matrix.one_mul, transpose_transpose] using
      map_mem_mDualPairs p.2 1 Mᵀ⟩
  invFun q := ⟨(q.1.1, q.1.2.map (M⁻¹)ᵀ.toEuclideanLin), by
    let _ : Invertible M := hM.invertible
    simpa only [mem_transportDualPairs_iff, toEuclideanLin_one, Measure.map_id, Matrix.one_mul,
      transpose_transpose, Matrix.mul_inv_of_invertible] using
      map_mem_mDualPairs q.2 1 (M⁻¹)ᵀ⟩
  left_inv p := Subtype.ext <| Prod.ext rfl <| by
    let _ : Invertible M := hM.invertible; dsimp only
    rw [map_map_toEuclideanLin, ← transpose_mul, Matrix.mul_inv_of_invertible, transpose_one,
      toEuclideanLin_one, Measure.map_id]
  right_inv q := Subtype.ext <| Prod.ext rfl <| by
    let _ : Invertible M := hM.invertible; dsimp only
    rw [map_map_toEuclideanLin, ← transpose_mul, Matrix.inv_mul_of_invertible, transpose_one,
      toEuclideanLin_one, Measure.map_id]

@[simp, grind =] theorem transportDualToMDualEquiv_apply {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) (p : transportDualPairs n) :
    (transportDualToMDualEquiv hM p).1 = (p.1.1, p.1.2.map Mᵀ.toEuclideanLin) := rfl

@[simp, grind =] theorem transportDualToMDualEquiv_symm_apply {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) (q : mDualPairs M) :
    ((transportDualToMDualEquiv hM).symm q).1 = (q.1.1, q.1.2.map (M⁻¹)ᵀ.toEuclideanLin) := rfl

/-- The set `transportDualPairs n` of transport-dual pairs is nonempty in every dimension `n`. -/
theorem transportDualPairs_nonempty (n : ℕ) : (transportDualPairs n).Nonempty :=
  ⟨(_, canonicalDual (stdGaussian (EuclideanSpace ℝ (Fin n)))),
    canonicalDual_mem_transportDuals isProbFrame_stdGaussian⟩

/-- For any invertible `n × n` real matrix `M`, `mDualPairs M` is nonempty. -/
theorem mDualPairs_nonempty {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    (mDualPairs M).Nonempty :=
  let ⟨p, hp⟩ := transportDualPairs_nonempty n
  ⟨(transportDualToMDualEquiv hM ⟨p, hp⟩).1, (transportDualToMDualEquiv hM ⟨p, hp⟩).2⟩

/-- For any quadratic-definite `n × n` real matrix `M`, `mDualPairs M` is nonempty. -/
theorem IsQuadraticDefinite.mDualPairs_nonempty {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsQuadraticDefinite M) : (mDualPairs M).Nonempty :=
  MeasureTheory.mDualPairs_nonempty hM.isUnit

/-- Diagonal push-forward of a transport-dual pair by `A` yields an `(A * Aᵀ)`-dual pair. -/
theorem map_diag_mem_mDualPairs {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (h : (μ, ν) ∈ transportDualPairs n) (A : Matrix (Fin n) (Fin n) ℝ) :
    (μ.map A.toEuclideanLin, ν.map A.toEuclideanLin) ∈ mDualPairs (A * Aᵀ) := by
  simpa only [Matrix.mul_one] using map_mem_mDualPairs h A A

/-- Orthogonal invariance of `transportDualPairs n` under diagonal push-forward by `O ∈ O(n)`. -/
theorem map_orthogonal_mem_transportDualPairs {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (O : Matrix.orthogonalGroup (Fin n) ℝ) (h : (μ, ν) ∈ transportDualPairs n) :
    (μ.map O.1.toEuclideanLin, ν.map O.1.toEuclideanLin) ∈ transportDualPairs n := by
  have hOO : O.1 * O.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp O.2
  simpa only [mem_transportDualPairs_iff, hOO] using map_diag_mem_mDualPairs h O.1

/-- Contragredient invariance of `transportDualPairs n`: if `A` is invertible and
`(μ, ν) ∈ transportDualPairs n`, then `((Aᵀ)_# μ, (A⁻¹)_# ν) ∈ transportDualPairs n`. -/
theorem map_contragredient_mem_transportDualPairs {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (h : (μ, ν) ∈ transportDualPairs n) :
    (μ.map Aᵀ.toEuclideanLin, ν.map A⁻¹.toEuclideanLin) ∈ transportDualPairs n := by
  let _ : Invertible A := hA.invertible
  have hprod : Aᵀ * 1 * (A⁻¹)ᵀ = 1 := by
    rw [Matrix.mul_one, ← transpose_mul, Matrix.inv_mul_of_invertible, transpose_one]
  simpa only [mem_transportDualPairs_iff, hprod] using map_mem_mDualPairs h Aᵀ A⁻¹

/-- For a probabilistic frame `μ` and orthogonal matrix `O ∈ O(n)`, pushing `μ` forward by the
transpose of `A = (CFC.sqrt S_μ)⁻¹ * O * CFC.sqrt S_μ` preserves both `probFrameMatrix μ` and
contragredient transport duality. -/
theorem probFrameMatrix_map_sqrt_conj_orthogonal {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsProbFrame μ) (O : Matrix.orthogonalGroup (Fin n) ℝ) :
    let R := CFC.sqrt (probFrameMatrix μ)
    let A := R⁻¹ * O.1 * R
    IsUnit A ∧ probFrameMatrix (μ.map Aᵀ.toEuclideanLin) = probFrameMatrix μ := by
  intro R A
  have hprob := hμ.isProbabilityMeasure; have hmom := hμ.hasFiniteMoment
  have hS : (probFrameMatrix μ).PosDef := (posDef_probFrameMatrix_iff hprob hmom).mpr hμ
  have hR_psd : R.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (probFrameMatrix μ))
  have hR_unit : IsUnit R := hS.isStrictlyPositive.isUnit_cfcSqrt (probFrameMatrix μ)
  have hR_pd : R.PosDef := hR_psd.posDef_iff_isUnit.mpr hR_unit
  let _ : Invertible R := hR_unit.invertible
  have hO_unit : IsUnit O.1 :=
    isUnit_iff_exists_inv.mpr ⟨O.1ᵀ, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp O.2⟩
  refine ⟨((isUnit_of_invertible R⁻¹).mul hO_unit).mul hR_unit, ?_⟩
  have hRt : Rᵀ = R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hR_pd.isHermitian.eq
  have hRinvt : (R⁻¹)ᵀ = R⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hR_pd.inv.isHermitian.eq
  have hRR : R * R = probFrameMatrix μ := CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg
  have hOtO : O.1ᵀ * O.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp O.2
  rw [probFrameMatrix_map_toEuclideanLin hmom Aᵀ, transpose_transpose]
  calc Aᵀ * probFrameMatrix μ * A
      = (R * O.1ᵀ * R⁻¹) * (R * R) * (R⁻¹ * O.1 * R) := by
          simp only [A, transpose_mul, hRt, hRinvt, hRR, Matrix.mul_assoc]
    _ = R * (O.1ᵀ * O.1) * R := by
          simp only [Matrix.mul_assoc, Matrix.inv_mul_cancel_left_of_invertible,
            Matrix.mul_inv_cancel_left_of_invertible]
    _ = probFrameMatrix μ := by rw [hOtO, Matrix.mul_one, hRR]

/-- Every transport-dual pair `(μ, ν) ∈ transportDualPairs n` consists of two probabilistic frames.
-/
theorem isProbFrame_of_mem_transportDualPairs {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (h : (μ, ν) ∈ transportDualPairs n) : IsProbFrame μ ∧ IsProbFrame ν :=
  isProbFrame_of_mem_mDualPairs isQuadraticDefinite_one h

/-- Hyperplane Wasserstein uncertainty bound for transport-dual pairs: for all `z ∈ S^{n-1}`,
`1 ≤ W_2(μ, (π_{z^⊥})_# μ) * W_2(ν, (π_{z^⊥})_# ν)`. -/
theorem one_le_wasserstein_orthoProjCompl_mul_of_mem_transportDualPairs
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (h : (μ, ν) ∈ transportDualPairs n)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    1 ≤ (TauCeti.wassersteinEDist 2 μ (μ.map (orthoProjCompl z))).toReal *
      (TauCeti.wassersteinEDist 2 ν (ν.map (orthoProjCompl z))).toReal := by
  have h1 : |z.ofLp ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ z.ofLp)| = 1 := by
    have hsq : z.ofLp ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ z.ofLp) = ‖z‖ ^ 2 := by
      rw [one_mulVec, EuclideanSpace.norm_sq_eq, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [hsq, mem_sphere_zero_iff_norm.mp hz, one_pow, abs_one]
  exact h1 ▸ abs_dotProduct_le_wasserstein_orthoProjCompl_mul h hz

/-- Schur-complement Loewner bound for `M`-dual pairs when `μ` is a probabilistic frame:
`probFrameMatrix ν - Mᵀ * (probFrameMatrix μ)⁻¹ * M` is positive semidefinite. -/
theorem posSemidef_probFrameMatrix_sub_mul_inv_mul_of_mem_mDualPairs
    {M : Matrix (Fin n) (Fin n) ℝ} {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsProbFrame μ) (h : (μ, ν) ∈ mDualPairs M) :
    (probFrameMatrix ν - Mᵀ * (probFrameMatrix μ)⁻¹ * M).PosSemidef := by
  obtain ⟨_, hγ⟩ := h
  have hS : (probFrameMatrix μ).PosDef :=
    (posDef_probFrameMatrix_iff hμ.isProbabilityMeasure hμ.hasFiniteMoment).mpr hμ
  exact (Matrix.posSemidef_fromBlocks_iff_schur_left hS M).mp hγ.posSemidef_fromBlocks

/-- Schur-complement Loewner bound for transport-dual pairs:
`(probFrameMatrix ν - (probFrameMatrix μ)⁻¹).PosSemidef`. -/
theorem posSemidef_probFrameMatrix_sub_inv_of_mem_transportDualPairs
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (h : (μ, ν) ∈ transportDualPairs n) :
    (probFrameMatrix ν - (probFrameMatrix μ)⁻¹).PosSemidef := by
  simpa only [transpose_one, Matrix.one_mul, Matrix.mul_one] using
    posSemidef_probFrameMatrix_sub_mul_inv_mul_of_mem_mDualPairs
      (isProbFrame_of_mem_transportDualPairs h).1 h

end DefiniteAndEquivariance

/-! ### 3. Convexity and Generalized Giry Mixtures of Couplings -/

section ConvexityAndGiryMixtures
variable {n : ℕ}

private lemma prob_and_moment_smul_add_smul {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    (hm₀ : TauCeti.HasFiniteMoment 2 μ₀) (hm₁ : TauCeti.HasFiniteMoment 2 μ₁)
    {a b : ℝ≥0} (hab : a + b = 1) :
    IsProbabilityMeasure (a • μ₀ + b • μ₁) ∧ TauCeti.HasFiniteMoment 2 (a • μ₀ + b • μ₁) := by
  have hab_enn : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast hab
  have := Measure.smul_finite μ₁ (c := (b : ℝ≥0∞)) ENNReal.coe_ne_top
  refine ⟨by simpa only [Measure.coe_nnreal_smul] using
      TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hab_enn μ₀ μ₁,
    by simpa only [Measure.coe_nnreal_smul] using
      (hm₀.smul_measure (c := (a : ℝ≥0∞)) ENNReal.coe_ne_top).add_measure
        (hm₁.smul_measure (c := (b : ℝ≥0∞)) ENNReal.coe_ne_top)⟩

/-- Convex combinations of `M`-dual couplings with `ℝ≥0` weights summing to `1` are `M`-dual
couplings of the corresponding marginal mixtures. -/
theorem IsMDualCoupling.smul_add_smul {M : Matrix (Fin n) (Fin n) ℝ}
    {γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {μ₀ ν₀ μ₁ ν₁ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₀ : IsMDualCoupling M γ₀ μ₀ ν₀) (h₁ : IsMDualCoupling M γ₁ μ₁ ν₁)
    {a b : ℝ≥0} (hab : a + b = 1) :
    IsMDualCoupling M (a • γ₀ + b • γ₁) (a • μ₀ + b • μ₁) (a • ν₀ + b • ν₁) := by
  have := h₀.isProbabilityMeasure_left; have := h₀.isProbabilityMeasure_right
  have := h₁.isProbabilityMeasure_left; have := h₁.isProbabilityMeasure_right
  obtain ⟨hpμ, hmμ⟩ := prob_and_moment_smul_add_smul h₀.hasFiniteMoment_left
    h₁.hasFiniteMoment_left hab
  obtain ⟨hpν, hmν⟩ := prob_and_moment_smul_add_smul h₀.hasFiniteMoment_right
    h₁.hasFiniteMoment_right hab
  refine ⟨hpμ, hpν, hmμ, hmν, by simpa only [Measure.coe_nnreal_smul] using
      (h₀.isCoupling.smul (a : ℝ≥0∞)).add (h₁.isCoupling.smul (b : ℝ≥0∞)), ?_⟩
  ext i j
  have hint_prod {γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
      (hfst : MemLp Prod.fst 2 γ) (hsnd : MemLp Prod.snd 2 γ) :
      Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ z.1 i * z.2 j) γ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hfst).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hsnd)
  have hi₀ : Integrable (fun z ↦ z.1 i * z.2 j) (a • γ₀) := by
    rw [← Measure.coe_nnreal_smul]
    exact (hint_prod h₀.memLp_fst h₀.memLp_snd).smul_measure ENNReal.coe_ne_top
  have hi₁ : Integrable (fun z ↦ z.1 i * z.2 j) (b • γ₁) := by
    rw [← Measure.coe_nnreal_smul]
    exact (hint_prod h₁.memLp_fst h₁.memLp_snd).smul_measure ENNReal.coe_ne_top
  rw [ProbabilityTheory.crossSecondMomentMatrix_apply, integral_add_measure hi₀ hi₁,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  change (a : ℝ) * ProbabilityTheory.crossSecondMomentMatrix γ₀ Prod.fst Prod.snd i j +
    (b : ℝ) * ProbabilityTheory.crossSecondMomentMatrix γ₁ Prod.fst Prod.snd i j = M i j
  rw [h₀.crossSecondMomentMatrix_eq, h₁.crossSecondMomentMatrix_eq, ← add_mul,
    show (a : ℝ) + (b : ℝ) = 1 by exact_mod_cast hab, one_mul]

/-- Real-parameter convex combination `(1 - t) γ₀ + t γ₁` (`t ∈ [0, 1]`) of `M`-dual couplings. -/
theorem IsMDualCoupling.convex_comb {M : Matrix (Fin n) (Fin n) ℝ}
    {γ₀ γ₁ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    {μ₀ ν₀ μ₁ ν₁ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₀ : IsMDualCoupling M γ₀ μ₀ ν₀) (h₁ : IsMDualCoupling M γ₁ μ₁ ν₁)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    IsMDualCoupling M
      (ENNReal.ofReal (1 - t) • γ₀ + ENNReal.ofReal t • γ₁)
      (ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁)
      (ENNReal.ofReal (1 - t) • ν₀ + ENNReal.ofReal t • ν₁) := by
  let a : ℝ≥0 := ⟨1 - t, sub_nonneg.mpr ht.2⟩
  let b : ℝ≥0 := ⟨t, ht.1⟩
  have hab : a + b = 1 := Subtype.ext (sub_add_cancel 1 t)
  have ha : ENNReal.ofReal (1 - t) = (a : ℝ≥0∞) :=
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr ht.2)
  have hb : ENNReal.ofReal t = (b : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal ht.1
  simpa only [ha, hb, Measure.coe_nnreal_smul] using h₀.smul_add_smul h₁ hab

/-- The set `mDualPairs M` is convex over `ℝ≥0`. -/
theorem convex_mDualPairs (M : Matrix (Fin n) (Fin n) ℝ) : Convex ℝ≥0 (mDualPairs M) := by
  rw [convex_iff_add_mem]
  intro p₀ ⟨γ₀, hγ₀⟩ p₁ ⟨γ₁, hγ₁⟩ a b _ _ hab
  exact ⟨a • γ₀ + b • γ₁, hγ₀.smul_add_smul hγ₁ hab⟩

/-- The fiber `mDualsOf M μ` of `M`-duals with fixed first marginal `μ` is convex over `ℝ≥0`. -/
theorem convex_mDualsOf (M : Matrix (Fin n) (Fin n) ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Convex ℝ≥0 (mDualsOf M μ) := by
  rw [convex_iff_add_mem]
  intro ν₀ ⟨γ₀, hγ₀⟩ ν₁ ⟨γ₁, hγ₁⟩ a b _ _ hab
  refine ⟨a • γ₀ + b • γ₁, ?_⟩
  have h := hγ₀.smul_add_smul hγ₁ hab
  rwa [← add_smul, hab, one_smul] at h

/-- The set `transportDualPairs n` of transport-dual pairs is convex over `ℝ≥0`. -/
theorem convex_transportDualPairs (n : ℕ) : Convex ℝ≥0 (transportDualPairs n) :=
  convex_mDualPairs 1

/-- The set `transportDuals μ` of transport duals of `μ` is convex over `ℝ≥0`. -/
theorem convex_transportDuals (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    Convex ℝ≥0 (transportDuals μ) :=
  convex_mDualsOf 1 μ

/-- The space $\mathcal{P}_c(\mathbb{R}^{2n})$ of probability couplings on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` whose two marginals have finite second
moments. -/
def secondMomentCouplings (n : ℕ) :
    Set (Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :=
  {γ | IsProbabilityMeasure γ ∧ TauCeti.HasFiniteMoment 2 γ.fst ∧
    TauCeti.HasFiniteMoment 2 γ.snd}

/-- Definitional equation for `MeasureTheory.secondMomentCouplings`. -/
theorem secondMomentCouplings_def (n : ℕ) :
    secondMomentCouplings n =
      {γ | IsProbabilityMeasure γ ∧ TauCeti.HasFiniteMoment 2 γ.fst ∧
        TauCeti.HasFiniteMoment 2 γ.snd} := rfl

@[simp, grind =] theorem mem_secondMomentCouplings_iff
    (γ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    γ ∈ secondMomentCouplings n ↔
      IsProbabilityMeasure γ ∧ TauCeti.HasFiniteMoment 2 γ.fst ∧
        TauCeti.HasFiniteMoment 2 γ.snd := Iff.rfl

private lemma crossSecondMomentMatrix_bind_eq (ξ : Measure (secondMomentCouplings n))
    (X Y : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hX : MemLp X 2 (ξ.bind Subtype.val)) (hY : MemLp Y 2 (ξ.bind Subtype.val)) :
    ProbabilityTheory.crossSecondMomentMatrix (ξ.bind Subtype.val) X Y =
      fun i j ↦ ∫ γ : secondMomentCouplings n,
        ProbabilityTheory.crossSecondMomentMatrix γ.1 X Y i j ∂ξ := by
  ext i j
  have hij : Integrable (fun z ↦ X z i * Y z j) (ξ.bind Subtype.val) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX).integrable_mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hY)
  rw [ProbabilityTheory.crossSecondMomentMatrix_apply,
    Measure.integral_bind measurable_subtype_coe.aemeasurable hij]
  rfl

/-- For any probability measure `ξ` on `secondMomentCouplings n` with integrable marginal second
moments, the Giry mixture `γ_ξ = ξ.bind Subtype.val` lies in `secondMomentCouplings n`, its
marginal frame matrices equal the entrywise `ξ`-expectations of the component second-moment
matrices, and its cross-second-moment matrix equals the entrywise `ξ`-expectation of the component
cross-second-moment matrices. -/
theorem giryMixture_moments_and_mDualCoupling (ξ : Measure (secondMomentCouplings n))
    [IsProbabilityMeasure ξ]
    (hU : Integrable (fun γ : secondMomentCouplings n ↦ ∫ z, ‖z.1‖ ^ 2 ∂γ.1) ξ)
    (hL : Integrable (fun γ : secondMomentCouplings n ↦ ∫ z, ‖z.2‖ ^ 2 ∂γ.1) ξ) :
    let γ_ξ := ξ.bind Subtype.val
    γ_ξ ∈ secondMomentCouplings n ∧
      probFrameMatrix γ_ξ.fst =
        (fun i j ↦ ∫ γ : secondMomentCouplings n,
          ProbabilityTheory.secondMomentMatrix γ.1 Prod.fst i j ∂ξ) ∧
      probFrameMatrix γ_ξ.snd =
        (fun i j ↦ ∫ γ : secondMomentCouplings n,
          ProbabilityTheory.secondMomentMatrix γ.1 Prod.snd i j ∂ξ) ∧
      ProbabilityTheory.crossSecondMomentMatrix γ_ξ Prod.fst Prod.snd =
        (fun i j ↦ ∫ γ : secondMomentCouplings n,
          ProbabilityTheory.crossSecondMomentMatrix γ.1 Prod.fst Prod.snd i j ∂ξ) ∧
      IsMDualCoupling
        (fun i j ↦ ∫ γ : secondMomentCouplings n,
          ProbabilityTheory.crossSecondMomentMatrix γ.1 Prod.fst Prod.snd i j ∂ξ)
        γ_ξ γ_ξ.fst γ_ξ.snd := by
  intro γ_ξ
  have hK : Measurable (Subtype.val : secondMomentCouplings n → _) := measurable_subtype_coe
  have hprob_γ : IsProbabilityMeasure γ_ξ := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
    have huniv (γ : secondMomentCouplings n) : γ.1 Set.univ = 1 := @measure_univ _ _ γ.1 γ.2.1
    simp_rw [huniv, lintegral_const, measure_univ, mul_one]⟩
  have hprob_fst : IsProbabilityMeasure γ_ξ.fst :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hprob_γ
  have hprob_snd : IsProbabilityMeasure γ_ξ.snd :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hprob_γ
  have hlp_fst : MemLp Prod.fst 2 γ_ξ :=
    (Measure.memLp_two_bind_iff hK continuous_fst.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun γ ↦ by
        have hp : IsProbabilityMeasure γ.1 := γ.2.1
        have : IsProbabilityMeasure γ.1.fst :=
          (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hp
        exact γ.2.2.1.memLp_id.comp_measurePreserving ⟨measurable_fst, rfl⟩, hU⟩
  have hlp_snd : MemLp Prod.snd 2 γ_ξ :=
    (Measure.memLp_two_bind_iff hK continuous_snd.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun γ ↦ by
        have hp : IsProbabilityMeasure γ.1 := γ.2.1
        have : IsProbabilityMeasure γ.1.snd :=
          (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hp
        exact γ.2.2.2.memLp_id.comp_measurePreserving ⟨measurable_snd, rfl⟩, hL⟩
  have hmom_fst : TauCeti.HasFiniteMoment 2 γ_ξ.fst := hasFiniteMoment_two_of_memLp hlp_fst
  have hmom_snd : TauCeti.HasFiniteMoment 2 γ_ξ.snd := hasFiniteMoment_two_of_memLp hlp_snd
  have hU_eq : probFrameMatrix γ_ξ.fst = fun i j ↦
      ∫ γ : secondMomentCouplings n, ProbabilityTheory.secondMomentMatrix γ.1 Prod.fst i j ∂ξ := by
    rw [← secondMomentMatrix_fst_of_isCoupling hmom_fst ⟨rfl, rfl⟩]
    exact crossSecondMomentMatrix_bind_eq ξ Prod.fst Prod.fst hlp_fst hlp_fst
  have hL_eq : probFrameMatrix γ_ξ.snd = fun i j ↦
      ∫ γ : secondMomentCouplings n, ProbabilityTheory.secondMomentMatrix γ.1 Prod.snd i j ∂ξ := by
    rw [← secondMomentMatrix_snd_of_isCoupling hmom_snd ⟨rfl, rfl⟩]
    exact crossSecondMomentMatrix_bind_eq ξ Prod.snd Prod.snd hlp_snd hlp_snd
  have hM_eq := crossSecondMomentMatrix_bind_eq ξ Prod.fst Prod.snd hlp_fst hlp_snd
  exact ⟨⟨hprob_γ, hmom_fst, hmom_snd⟩, hU_eq, hL_eq, hM_eq,
    ⟨hprob_fst, hprob_snd, hmom_fst, hmom_snd, ⟨rfl, rfl⟩, hM_eq⟩⟩

/-- If a Giry probability mixture `ξ` on `secondMomentCouplings n` with integrable marginal second
moments has expected off-diagonal moment matrix `M`, then its mixture marginals
`((ξ.bind Subtype.val).fst, (ξ.bind Subtype.val).snd)` belong to `mDualPairs M`. -/
theorem giryMixture_mem_mDualPairs {M : Matrix (Fin n) (Fin n) ℝ}
    (ξ : Measure (secondMomentCouplings n)) [IsProbabilityMeasure ξ]
    (hU : Integrable (fun γ : secondMomentCouplings n ↦ ∫ z, ‖z.1‖ ^ 2 ∂γ.1) ξ)
    (hL : Integrable (fun γ : secondMomentCouplings n ↦ ∫ z, ‖z.2‖ ^ 2 ∂γ.1) ξ)
    (hM : (fun i j ↦ ∫ γ : secondMomentCouplings n,
      ProbabilityTheory.crossSecondMomentMatrix γ.1 Prod.fst Prod.snd i j ∂ξ) = M) :
    ((ξ.bind Subtype.val).fst, (ξ.bind Subtype.val).snd) ∈ mDualPairs M :=
  ⟨ξ.bind Subtype.val, hM ▸ (giryMixture_moments_and_mDualCoupling ξ hU hL).2.2.2.2⟩

/-- Every `(μ, ν) ∈ mDualPairs M` is represented by a Dirac probability measure `Measure.dirac γ`
on `secondMomentCouplings n` whose Giry mixture recovers the witnessing `M`-dual coupling. -/
theorem exists_dirac_secondMomentCouplings_of_mem_mDualPairs {M : Matrix (Fin n) (Fin n) ℝ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} (h : (μ, ν) ∈ mDualPairs M) :
    ∃ γ : secondMomentCouplings n,
      ((Measure.dirac γ).bind Subtype.val).fst = μ ∧
      ((Measure.dirac γ).bind Subtype.val).snd = ν ∧
      IsMDualCoupling M ((Measure.dirac γ).bind Subtype.val) μ ν := by
  obtain ⟨γ₀, hγ₀⟩ := h
  refine ⟨⟨γ₀, hγ₀.isProbabilityMeasure_coupling,
      hγ₀.isCoupling.fst_eq ▸ hγ₀.hasFiniteMoment_left,
      hγ₀.isCoupling.snd_eq ▸ hγ₀.hasFiniteMoment_right⟩, ?_⟩
  rw [Measure.dirac_bind measurable_subtype_coe]
  exact ⟨hγ₀.isCoupling.fst_eq, hγ₀.isCoupling.snd_eq, hγ₀⟩

end ConvexityAndGiryMixtures

end MeasureTheory

end Papers.arxiv_2501_02602

end
