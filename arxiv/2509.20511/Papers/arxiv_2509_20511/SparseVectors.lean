module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Leong, Yann Traonmilin, "A Recovery
   Theory for Diffusion Priors: Deterministic Analysis of the Implicit Prior Algorithm",
   arXiv:2509.20511 (v1), https://arxiv.org/abs/2509.20511. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20511.Defs
public import Papers.arxiv_2509_20511.GeneralConvergence
public import Papers.arxiv_2509_20511.GaussianMixtureScore
public import Papers.arxiv_2509_20511.GaussianMixtureConvergence
public import Papers.arxiv_2509_20511.SingleSubspace
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import PaperLib.Optimization.SparseSphere.Basic
public import PaperLib.Optimization.VariationalAnalysis.RestrictedLipschitz
public import PaperLib.Statistics.Resampling.Bootstrap
public import Mathlib.Probability.Distributions.Gaussian.Real
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Random Sparse Vectors as Low-Rank Gaussian Mixture Models

Formalizes the random `s`-sparse vector specialization of `arXiv:2509.20511v1`
(`Remark (Random sparse vectors)`, `sec-theory.tex:178-182`, and `sec-theory.tex:58`):
- Combinatorial index type `SparseSupport d s` (`Fintype.card = Nat.choose d s`) and orthonormal
  coordinate-selection matrices `sparseBasisMatrix I`.
- Equivalence between the generative random `s`-sparse Gaussian law `sparseGenerativeMeasure` and
  the `binom(d, s)`-component uniform LR-GMM `∑_I (1 / binom(d, s)) N(0, U_I U_Iᵀ)`, together
  with almost-sure exact `s`-sparsity (`EuclideanSpace.l0Norm x = s`) and unique-subspace
  membership.
- Proof of the sharp restricted Lipschitz constant `β ≤ √((3 + √5) / 2)` for the `s`-sparse
  metric projection (`[traonmilin2024towards]`, Theorem 3.2, `sec-theory.tex:58`) and global and
  geometric GPGD-VP recovery corollaries (`sparse_convergence_gmm`,
  `sparse_convergence_gmm_geometric`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_20511

open Convexity MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

section SparseVectors

/-- Index type of all `s`-element subsets `I ⊆ Fin d` representing sparse supports. -/
abbrev SparseSupport (d s : ℕ) : Type := {I : Finset (Fin d) // I.card = s}

/-- There are `Nat.choose d s` sparse support subsets of size `s` in `Fin d`. -/
theorem card_sparseSupport (d s : ℕ) : Fintype.card (SparseSupport d s) = Nat.choose d s := by
  have heq : Fintype.card (SparseSupport d s) =
      ((Finset.univ : Finset (Fin d)).powersetCard s).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun I ↦ ⟨I.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, I.2⟩⟩
        invFun := fun I ↦ ⟨I.1, (Finset.mem_powersetCard.mp I.2).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private noncomputable def l0Support {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ x i ≠ 0

@[simp] private theorem mem_l0Support_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {i : Fin d} :
    i ∈ l0Support x ↔ x i ≠ 0 := by
  rw [l0Support, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ i, h⟩⟩

private theorem l0Norm_eq_card_l0Support {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace.l0Norm x = (l0Support x).card := by
  classical
  rw [EuclideanSpace.l0Norm_def]
  exact congr_arg Finset.card (by ext i; simp [l0Support])

/-- Orthonormal coordinate-selection matrix `U_S = [e_{i_1}, ..., e_{i_s}] ∈ ℝ^{d × s}` for
`S = {i_1 < ... < i_s}`. -/
def sparseBasisMatrix {d s : ℕ} (I : SparseSupport d s) : Matrix (Fin d) (Fin s) ℝ :=
  Matrix.of fun i j ↦ if i = I.1.orderEmbOfFin I.2 j then 1 else 0

/-- Definitional equation for `sparseBasisMatrix`. -/
theorem sparseBasisMatrix_def {d s : ℕ} (I : SparseSupport d s) :
    sparseBasisMatrix I = Matrix.of fun i j ↦ if i = I.1.orderEmbOfFin I.2 j then 1 else 0 := by
  rfl

/-- `sparseBasisMatrix I` has orthonormal columns (`U_Sᵀ U_S = I_s`). -/
theorem isOrthonormalCols_sparseBasisMatrix {d s : ℕ} (I : SparseSupport d s) :
    (sparseBasisMatrix I).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [sparseBasisMatrix_def, Matrix.transpose_apply, Matrix.of_apply]
  have he_inj := (I.1.orderEmbOfFin I.2).injective
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (he_inj (h1.symm.trans h2)) hj
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _

/-- Action of `(sparseBasisMatrix I).toEuclideanLin` on coordinates. -/
theorem sparseBasisMatrix_toEuclideanLin_apply {d s : ℕ} (I : SparseSupport d s)
    (z : EuclideanSpace ℝ (Fin s)) (j : Fin s) :
    (sparseBasisMatrix I).toEuclideanLin z (I.1.orderEmbOfFin I.2 j) = z j := by
  change ∑ k : Fin s, sparseBasisMatrix I (I.1.orderEmbOfFin I.2 j) k * z k = z j
  have he_inj := (I.1.orderEmbOfFin I.2).injective
  simp [sparseBasisMatrix_def, he_inj.eq_iff]

/-- Coordinates outside `I.1` vanish under `(sparseBasisMatrix I).toEuclideanLin`. -/
theorem sparseBasisMatrix_toEuclideanLin_eq_zero_of_notMem {d s : ℕ} (I : SparseSupport d s)
    (z : EuclideanSpace ℝ (Fin s)) {i : Fin d} (hi : i ∉ I.1) :
    (sparseBasisMatrix I).toEuclideanLin z i = 0 := by
  change ∑ k : Fin s, sparseBasisMatrix I i k * z k = 0
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp only [sparseBasisMatrix_def, Matrix.of_apply]
  have hne : i ≠ I.1.orderEmbOfFin I.2 k := fun h ↦ hi (h ▸ Finset.orderEmbOfFin_mem I.1 I.2 k)
  simp [hne]

/-- Membership in `range (sparseBasisMatrix I).toEuclideanLin` is equivalent to vanishing outside
`I.1`. -/
theorem mem_range_sparseBasisMatrix_iff {d s : ℕ} (I : SparseSupport d s)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ LinearMap.range (sparseBasisMatrix I).toEuclideanLin ↔ ∀ i ∉ I.1, x i = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ i hi
    exact sparseBasisMatrix_toEuclideanLin_eq_zero_of_notMem I z hi
  · intro hsub
    refine ⟨WithLp.toLp 2 (fun j : Fin s ↦ x (I.1.orderEmbOfFin I.2 j)), ?_⟩
    ext i
    by_cases hi : i ∈ I.1
    · have hmem : i ∈ Set.range (I.1.orderEmbOfFin I.2) := by
        rw [Finset.range_orderEmbOfFin]; exact hi
      obtain ⟨j, rfl⟩ := hmem
      exact sparseBasisMatrix_toEuclideanLin_apply I _ j
    · rw [sparseBasisMatrix_toEuclideanLin_eq_zero_of_notMem I _ hi, hsub i hi]

private theorem mem_range_sparseBasisMatrix_iff_l0Support {d s : ℕ} (I : SparseSupport d s)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ LinearMap.range (sparseBasisMatrix I).toEuclideanLin ↔ l0Support x ⊆ I.1 := by
  rw [mem_range_sparseBasisMatrix_iff]
  constructor
  · intro h i hi
    by_contra hiI
    exact (mem_l0Support_iff.mp hi) (h i hiI)
  · intro h i hiI
    by_contra hne
    exact hiI (h (mem_l0Support_iff.mpr hne))

/-- Union of the sparse subspaces equals `{x | EuclideanSpace.l0Norm x ≤ s}`
(`sec-theory.tex:181`). -/
theorem lrgmmSubspaceUnion_sparse_eq {d s : ℕ} (hsd : s ≤ d) :
    lrgmmSubspaceUnion (fun I : SparseSupport d s ↦
        LinearMap.range (sparseBasisMatrix I).toEuclideanLin) =
      {x : EuclideanSpace ℝ (Fin d) | EuclideanSpace.l0Norm x ≤ s} := by
  ext x
  simp only [mem_lrgmmSubspaceUnion_iff, mem_range_sparseBasisMatrix_iff_l0Support,
    Set.mem_ofPred_eq, l0Norm_eq_card_l0Support]
  constructor
  · rintro ⟨I, hsub⟩
    exact (Finset.card_le_card hsub).trans_eq I.2
  · intro hcard
    have hcard_univ : s ≤ Fintype.card (Fin d) := by simpa using hsd
    obtain ⟨J, hsub, hJ⟩ := Finset.exists_superset_card_eq hcard hcard_univ
    exact ⟨⟨J, hJ⟩, hsub⟩

/-- An exact `s`-sparse vector `EuclideanSpace.l0Norm x = s` belongs to a unique component
subspace. -/
theorem unique_sparseSupport_of_l0Norm_eq {d s : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : EuclideanSpace.l0Norm x = s) :
    ∃! I : SparseSupport d s, x ∈ LinearMap.range (sparseBasisMatrix I).toEuclideanLin := by
  have hx' : (l0Support x).card = s := by simpa [l0Norm_eq_card_l0Support] using hx
  refine ⟨⟨l0Support x, hx'⟩, (mem_range_sparseBasisMatrix_iff_l0Support _ _).mpr le_rfl, ?_⟩
  intro I hI
  rw [mem_range_sparseBasisMatrix_iff_l0Support] at hI
  exact Subtype.ext (Finset.eq_of_subset_of_card_le hI (I.2.trans hx'.symm).le).symm

/-- Pairwise distinctness of the `s`-sparse component subspaces for distinct supports `I₁ ≠ I₂`. -/
theorem sparseBasisMatrix_range_pairwise_ne (d s : ℕ) :
    Pairwise fun I₁ I₂ : SparseSupport d s ↦
      LinearMap.range (sparseBasisMatrix I₁).toEuclideanLin ≠
        LinearMap.range (sparseBasisMatrix I₂).toEuclideanLin := by
  intro I₁ I₂ hne heq
  have h12 : ¬ I₁.1 ⊆ I₂.1 := fun hsub ↦
    hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (I₂.2.trans I₁.2.symm).le))
  obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.mp h12
  set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i (1 : ℝ)
  have he_l0 : l0Support e ⊆ I₁.1 := by
    intro j hj
    rw [mem_l0Support_iff, PiLp.single_apply] at hj
    split_ifs at hj with hji
    · subst hji; exact hi1
    · exact absurd rfl hj
  have he_in1 : e ∈ LinearMap.range (sparseBasisMatrix I₁).toEuclideanLin :=
    (mem_range_sparseBasisMatrix_iff_l0Support I₁ e).mpr he_l0
  have he_in2 : e ∈ LinearMap.range (sparseBasisMatrix I₂).toEuclideanLin := heq ▸ he_in1
  have he_sub2 := (mem_range_sparseBasisMatrix_iff_l0Support I₂ e).mp he_in2
  exact hi2 (he_sub2 (mem_l0Support_iff.mpr (by simp [e])))

/-- Uniform simplex over `SparseSupport d s` when `s ≤ d`. -/
noncomputable def sparseUniformSimplex {d s : ℕ} (hsd : s ≤ d) :
    StdSimplex ℝ≥0 (SparseSupport d s) :=
  have : Nonempty (SparseSupport d s) := Fintype.card_pos_iff.mp (by
    rw [card_sparseSupport]; exact Nat.choose_pos hsd)
  ProbabilityTheory.uniformStdSimplex (SparseSupport d s)

/-- Every weight in `sparseUniformSimplex hsd` equals `(Nat.choose d s : ℝ≥0)⁻¹`. -/
@[simp] theorem sparseUniformSimplex_weights {d s : ℕ} (hsd : s ≤ d) (I : SparseSupport d s) :
    (sparseUniformSimplex hsd).weights I = (Nat.choose d s : ℝ≥0)⁻¹ := by
  have : Nonempty (SparseSupport d s) := Fintype.card_pos_iff.mp (by
    rw [card_sparseSupport]; exact Nat.choose_pos hsd)
  dsimp only [sparseUniformSimplex]
  rw [ProbabilityTheory.uniformStdSimplex_weights, card_sparseSupport]

/-- Coordinate embedding sending `z : Fin s → ℝ` to a sparse vector supported on `I.1`. -/
noncomputable def sparseCoordVec {d s : ℕ} (I : SparseSupport d s) (z : Fin s → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (sparseBasisMatrix I).toEuclideanLin (WithLp.toLp 2 z)

/-- Definitional equation for `sparseCoordVec`. -/
theorem sparseCoordVec_def {d s : ℕ} (I : SparseSupport d s) (z : Fin s → ℝ) :
    sparseCoordVec I z = (sparseBasisMatrix I).toEuclideanLin (WithLp.toLp 2 z) := by rfl

/-- Coordinate values of `sparseCoordVec`: `z j` on `I` and `0` outside `I`. -/
theorem sparseCoordVec_apply_orderEmb {d s : ℕ} (I : SparseSupport d s) (z : Fin s → ℝ)
    (j : Fin s) : sparseCoordVec I z (I.1.orderEmbOfFin I.2 j) = z j :=
  sparseBasisMatrix_toEuclideanLin_apply I (WithLp.toLp 2 z) j

/-- Coordinates outside `I.1` vanish under `sparseCoordVec`. -/
theorem sparseCoordVec_apply_of_notMem {d s : ℕ} (I : SparseSupport d s) (z : Fin s → ℝ)
    {i : Fin d} (hi : i ∉ I.1) : sparseCoordVec I z i = 0 :=
  sparseBasisMatrix_toEuclideanLin_eq_zero_of_notMem I (WithLp.toLp 2 z) hi

/-- Direct generative measure for random `s`-sparse vectors (`sec-theory.tex:178-179`): choose
a support `I : SparseSupport d s` uniformly and sample i.i.d. `N(0, 1)` entries on `I`. -/
noncomputable def sparseGenerativeMeasure {d s : ℕ} (hsd : s ≤ d) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (TauCeti.Probability.categoricalMeasure (sparseUniformSimplex hsd)).bind fun I ↦
    (Measure.pi fun _ : Fin s ↦ ProbabilityTheory.gaussianReal 0 1).map (sparseCoordVec I)

/-- Definitional equation for `sparseGenerativeMeasure`. -/
theorem sparseGenerativeMeasure_def {d s : ℕ} (hsd : s ≤ d) :
    sparseGenerativeMeasure hsd =
      (TauCeti.Probability.categoricalMeasure (sparseUniformSimplex hsd)).bind fun I ↦
        (Measure.pi fun _ : Fin s ↦ ProbabilityTheory.gaussianReal 0 1).map (sparseCoordVec I) := by
  rfl

/-- Equivalence between the generative random sparse vector measure and the uniform LR-GMM
`∑_{I ∈ S} (1 / binom(d, s)) N(0, U_I U_Iᵀ)` (`sec-theory.tex:180`). -/
theorem sparseGenerativeMeasure_eq_lrgmm {d s : ℕ} (hsd : s ≤ d) :
    sparseGenerativeMeasure hsd =
      TauCeti.Probability.multivariateGaussianMixtureMeasure (sparseUniformSimplex hsd) 0
        (fun I ↦ lrgmmCovMatrix (sparseBasisMatrix I)) := by
  classical
  rw [sparseGenerativeMeasure_def, TauCeti.Probability.multivariateGaussianMixtureMeasure_eq_bind]
  refine Measure.bind_congr_right (Filter.Eventually.of_forall fun I ↦ ?_)
  have hcomp : sparseCoordVec I = (sparseBasisMatrix I).toEuclideanLin ∘ WithLp.toLp 2 := by
    funext z; exact sparseCoordVec_def I z
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin s → ℝ) → EuclideanSpace ℝ (Fin s)) :=
    (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin s ↦ ℝ)).measurable
  dsimp only
  rw [Pi.zero_apply, hcomp, ← Measure.map_map
    (sparseBasisMatrix I).toEuclideanLin.continuous_of_finiteDimensional.measurable hmeas_toLp,
    ProbabilityTheory.map_pi_eq_stdGaussian, multivariateGaussian_lrgmmCovMatrix_eq_map]

/-- Almost every sample from `sparseGenerativeMeasure hsd` has exact `ℓ₀` support size `s`. -/
theorem ae_exactSparse_sparseGenerativeMeasure {d s : ℕ} (hsd : s ≤ d) :
    ∀ᵐ x ∂sparseGenerativeMeasure hsd, EuclideanSpace.l0Norm x = s := by
  rw [sparseGenerativeMeasure_eq_lrgmm hsd]
  have hcomp : ∀ I : SparseSupport d s,
      ∀ᵐ x ∂ProbabilityTheory.multivariateGaussian 0 (lrgmmCovMatrix (sparseBasisMatrix I)),
        EuclideanSpace.l0Norm x = s := fun I ↦ by
    rw [← multivariateGaussian_lrgmmCovMatrix_eq_map (sparseBasisMatrix I)]
    have hmeas_set :
        MeasurableSet {x : EuclideanSpace ℝ (Fin d) | EuclideanSpace.l0Norm x = s} := by
      simp_rw [l0Norm_eq_card_l0Support]
      have hcoord : ∀ i : Fin d, MeasurableSet {x : EuclideanSpace ℝ (Fin d) | x i ≠ 0} :=
        fun i ↦ (isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurableSet
      have hfin : ∀ T : Finset (Fin d),
          MeasurableSet {x : EuclideanSpace ℝ (Fin d) | l0Support x = T} := fun T ↦ by
        have heq : {x : EuclideanSpace ℝ (Fin d) | l0Support x = T} =
            (⋂ i ∈ T, {x : EuclideanSpace ℝ (Fin d) | x i ≠ 0}) ∩
              (⋂ i ∈ Tᶜ, {x : EuclideanSpace ℝ (Fin d) | x i = 0}) := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_compl]
          constructor
          · intro h; subst h; exact ⟨fun i hi ↦ mem_l0Support_iff.mp hi,
              fun i hi ↦ not_not.mp (fun h0 ↦ hi (mem_l0Support_iff.mpr h0))⟩
          · rintro ⟨h1, h2⟩; ext i
            rw [mem_l0Support_iff]
            exact ⟨fun hne ↦ by_contra fun hiT ↦ hne (h2 i hiT), fun hiT ↦ h1 i hiT⟩
        rw [heq]
        exact (MeasurableSet.biInter (Finset.countable_toSet T) fun i _ ↦ hcoord i).inter
          (MeasurableSet.biInter (Finset.countable_toSet Tᶜ) fun i _ ↦
            (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
              continuous_const).measurableSet)
      have hunion : {x : EuclideanSpace ℝ (Fin d) | (l0Support x).card = s} =
          ⋃ T ∈ (Finset.univ : Finset (Fin d)).powersetCard s,
            {x : EuclideanSpace ℝ (Fin d) | l0Support x = T} := by
        ext x; simp [Finset.mem_powersetCard]
      rw [hunion]
      exact MeasurableSet.biUnion
        (Finset.countable_toSet ((Finset.univ : Finset (Fin d)).powersetCard s)) fun T _ ↦ hfin T
    rw [ae_map_iff
      (sparseBasisMatrix I).toEuclideanLin.continuous_of_finiteDimensional.measurable.aemeasurable
      hmeas_set]
    have hker : ∀ j : Fin s,
        ∀ᵐ z ∂stdGaussian (EuclideanSpace ℝ (Fin s)), z j ≠ 0 := fun j ↦ by
      rw [ae_iff]; push Not
      have hker_ne : LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) j) ≠ ⊤ := by
        intro htop
        have hmem : EuclideanSpace.single j (1 : ℝ) ∈
            LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) j) := htop ▸ Submodule.mem_top
        simp [EuclideanSpace.projₗ] at hmem
      have hset : {a : EuclideanSpace ℝ (Fin s) | a j = 0} =
          ((LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) j) :
            Submodule ℝ (EuclideanSpace ℝ (Fin s))) : Set (EuclideanSpace ℝ (Fin s))) := by
        ext a; simp [EuclideanSpace.projₗ]
      rw [hset]
      exact stdGaussian_submodule_eq_zero _ hker_ne
    refine (ae_all_iff.mpr hker).mono fun z hz ↦ ?_
    have hl0 : l0Support ((sparseBasisMatrix I).toEuclideanLin z) = I.1 := by
      ext i; rw [mem_l0Support_iff]
      constructor
      · intro hne; by_contra hi
        exact hne (sparseBasisMatrix_toEuclideanLin_eq_zero_of_notMem I z hi)
      · intro hi
        have hmem : i ∈ Set.range (I.1.orderEmbOfFin I.2) := by
          rw [Finset.range_orderEmbOfFin]; exact hi
        obtain ⟨j, rfl⟩ := hmem
        rw [sparseBasisMatrix_toEuclideanLin_apply]; exact hz j
    rw [l0Norm_eq_card_l0Support, hl0, I.2]
  rw [ae_iff, TauCeti.Probability.multivariateGaussianMixtureMeasure_def, _root_.sum_apply]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Pi.zero_apply, ae_iff.mp (hcomp I), mul_zero]

/-- Almost every sample from `sparseGenerativeMeasure hsd` lies in a unique sparse subspace. -/
theorem ae_unique_subspace_sparseGenerativeMeasure {d s : ℕ} (hsd : s ≤ d) :
    let S : SparseSupport d s → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      fun I ↦ LinearMap.range (sparseBasisMatrix I).toEuclideanLin
    ∀ᵐ x ∂sparseGenerativeMeasure hsd,
      x ∈ lrgmmSubspaceUnion S ∧ ∃! I : SparseSupport d s, x ∈ S I := by
  intro S
  refine (ae_exactSparse_sparseGenerativeMeasure hsd).mono fun x hx ↦ ?_
  obtain ⟨I, hI, hI_uniq⟩ := unique_sparseSupport_of_l0Norm_eq hx
  exact ⟨mem_lrgmmSubspaceUnion_iff.mpr ⟨I, hI⟩, I, hI, hI_uniq⟩

private noncomputable def truncSparseVec {d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ if i ∈ I then z i else 0

private theorem l0Support_truncSparseVec_subset {d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) : l0Support (truncSparseVec z I) ⊆ I := by
  intro i hi
  rw [mem_l0Support_iff] at hi
  change (if i ∈ I then z i else 0) ≠ 0 at hi
  by_contra hiI
  simp [hiI] at hi

private theorem norm_sq_sub_truncSparseVec {d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (I : Finset (Fin d)) :
    ‖z - truncSparseVec z I‖ ^ 2 = ∑ i : Fin d, if i ∈ I then 0 else z i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖z i - (if i ∈ I then z i else 0)‖ ^ 2 = if i ∈ I then 0 else z i ^ 2
  split_ifs <;> simp

/-- **Sharp `s`-sparse restricted Lipschitz constant** (`[traonmilin2024towards]`, Theorem 3.2,
`sec-theory.tex:58`): the nearest-point projection onto `{x : ‖x‖₀ ≤ s}` is `β`-restricted
Lipschitz with `β = √((3 + √5) / 2)`. -/
theorem isRestrictedLipschitzOn_nearestPts_sparse (d s : ℕ) :
    let spSet := {x : EuclideanSpace ℝ (Fin d) | EuclideanSpace.l0Norm x ≤ s}
    VariationalAnalysis.IsRestrictedLipschitzOn spSet (VariationalAnalysis.nearestPts spSet)
      (Real.sqrt ((3 + Real.sqrt 5) / 2)) := by
  classical
  intro spSet
  refine VariationalAnalysis.isRestrictedLipschitzOn_iff.mpr
    ⟨Real.sqrt_nonneg _, VariationalAnalysis.nearestPts_subset spSet, fun z x hx y hy ↦ ?_⟩
  have hφ_ge1 : (1 : ℝ) ≤ (3 + Real.sqrt 5) / 2 := by
    have hsqrt5 : 1 ≤ Real.sqrt 5 :=
      (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num))
    linarith
  have hy_sp : (l0Support y).card ≤ s := by
    simpa [spSet, l0Norm_eq_card_l0Support] using (VariationalAnalysis.mem_nearestPts_iff.mp hy).1
  have hy_min : ∀ u ∈ spSet, ‖z - y‖ ^ 2 ≤ ‖z - u‖ ^ 2 := fun u hu ↦
    pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [dist_eq_norm] using (VariationalAnalysis.mem_nearestPts_iff.mp hy).2 u hu) 2
  have hy_eq_z : ∀ i ∈ l0Support y, y i = z i := by
    have hu_mem : truncSparseVec z (l0Support y) ∈ spSet := by
      rw [Set.mem_ofPred_eq, l0Norm_eq_card_l0Support]
      exact (Finset.card_le_card (l0Support_truncSparseVec_subset z (l0Support y))).trans hy_sp
    have hle := hy_min _ hu_mem
    rw [EuclideanSpace.norm_sq_eq, norm_sq_sub_truncSparseVec] at hle
    have hdiff : ∑ i : Fin d, (if i ∈ l0Support y then (z i - y i) ^ 2 else 0) ≤ 0 := by
      have hsplit : ∑ i : Fin d, ‖z i - y i‖ ^ 2 =
          ∑ i : Fin d, (if i ∈ l0Support y then (z i - y i) ^ 2 else 0) +
          ∑ i : Fin d, (if i ∈ l0Support y then 0 else z i ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ l0Support y
        · simp [hi, Real.norm_eq_abs, sq_abs]
        · have hyi : y i = 0 := not_not.mp fun h0 ↦ hi (mem_l0Support_iff.mpr h0)
          simp [hi, hyi, Real.norm_eq_abs, sq_abs]
      change ∑ i : Fin d, ‖z i - y i‖ ^ 2 ≤ _ at hle
      linarith
    have hle0 : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        (if i ∈ l0Support y then (z i - y i) ^ 2 else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by split_ifs <;> positivity).mp
        (le_antisymm hdiff (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity))
    intro i hi
    have hzi := hle0 i (Finset.mem_univ i)
    simp only [hi, ↓reduceIte, sq_eq_zero_iff] at hzi
    exact (sub_eq_zero.mp hzi).symm
  suffices hsq : ‖y - x‖ ^ 2 ≤ ((3 + Real.sqrt 5) / 2) * ‖z - x‖ ^ 2 by
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖y - x‖ = Real.sqrt (‖y - x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (((3 + Real.sqrt 5) / 2) * ‖z - x‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt ((3 + Real.sqrt 5) / 2) * ‖z - x‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  set Iy := l0Support y
  set Ix := l0Support x
  by_cases hlt : Iy.card < s
  · have hz_zero : ∀ j ∈ Ix \ Iy, z j = 0 := by
      intro j hj
      obtain ⟨hjx, hjy⟩ := Finset.mem_sdiff.mp hj
      have hcard : (insert j Iy).card ≤ s := by rw [Finset.card_insert_of_notMem hjy]; omega
      have hle := hy_min (truncSparseVec z (insert j Iy)) <| by
        rw [Set.mem_ofPred_eq, l0Norm_eq_card_l0Support]
        exact (Finset.card_le_card (l0Support_truncSparseVec_subset z _)).trans hcard
      rw [EuclideanSpace.norm_sq_eq, norm_sq_sub_truncSparseVec] at hle
      have hterm : ∑ i : Fin d, ‖z i - y i‖ ^ 2 ≥
          (z j) ^ 2 + ∑ i : Fin d, (if i ∈ insert j Iy then 0 else z i ^ 2) := by
        have hyj : y j = 0 := not_not.mp fun h0 ↦ hjy (mem_l0Support_iff.mpr h0)
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ ‖z i - y i‖ ^ 2) (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ (fun i ↦ if i ∈ insert j Iy then 0 else z i ^ 2)
            (Finset.mem_univ j)]
        simp only [Finset.mem_insert_self, ↓reduceIte, hyj, sub_zero, Real.norm_eq_abs, sq_abs,
          zero_add]
        refine add_le_add le_rfl (Finset.sum_le_sum fun i hi ↦ ?_)
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        simp only [Finset.mem_insert, hij, false_or]
        split_ifs with hiy
        · exact sq_nonneg _
        · have hyi : y i = 0 := not_not.mp fun h0 ↦ hiy (mem_l0Support_iff.mpr h0)
          simp [hyi]
      change ∑ i : Fin d, ‖z i - y i‖ ^ 2 ≤ _ at hle
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    have hpt : ‖y - x‖ ^ 2 ≤ ‖z - x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [PiLp.sub_apply, PiLp.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      by_cases hiy : i ∈ Iy
      · rw [hy_eq_z i hiy]
      · have hyi : y i = 0 := not_not.mp fun h0 ↦ hiy (mem_l0Support_iff.mpr h0)
        by_cases hix : i ∈ Ix
        · rw [hyi, hz_zero i (Finset.mem_sdiff.mpr ⟨hix, hiy⟩)]
        · have hxi : x i = 0 := not_not.mp fun h0 ↦ hix (mem_l0Support_iff.mpr h0)
          rw [hyi, hxi, sub_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    exact hpt.trans (le_mul_of_one_le_left (sq_nonneg _) hφ_ge1)
  · have hIy_eq : Iy.card = s := le_antisymm hy_sp (not_lt.mp hlt)
    set A := Iy \ Ix
    set B := Iy ∩ Ix
    set C := Ix \ Iy
    have hx_sp : Ix.card ≤ s := by simpa [spSet, l0Norm_eq_card_l0Support] using hx
    have hcard_CA : C.card ≤ A.card := by
      dsimp only [A, C]
      have h1 := Finset.card_sdiff_add_card_inter Iy Ix
      have h2 := Finset.card_sdiff_add_card_inter Ix Iy
      rw [Finset.inter_comm] at h2
      omega
    obtain ⟨A', hA'_sub, hA'_card⟩ := Finset.exists_subset_card_eq hcard_CA
    have hA'_Iy : A' ⊆ Iy := hA'_sub.trans Finset.sdiff_subset
    have hdisj : Disjoint (Iy \ A') C := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
      (Finset.mem_sdiff.mp hi2).2 (Finset.mem_sdiff.mp hi1).1
    set I' := (Iy \ A') ∪ C
    have hI'_card : I'.card ≤ s := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hA'_Iy, hIy_eq, hA'_card]
      have : C.card ≤ s := (Finset.card_le_card Finset.sdiff_subset).trans hx_sp
      omega
    have hle_min := hy_min (truncSparseVec z I') <| by
      rw [Set.mem_ofPred_eq, l0Norm_eq_card_l0Support]
      exact (Finset.card_le_card (l0Support_truncSparseVec_subset z I')).trans hI'_card
    rw [EuclideanSpace.norm_sq_eq, norm_sq_sub_truncSparseVec] at hle_min
    have hsum_z_Iy : ∑ i : Fin d, ‖z i - y i‖ ^ 2 =
        ∑ i : Fin d, z i ^ 2 - ∑ i ∈ Iy, z i ^ 2 := by
      rw [← Finset.sum_sdiff (Finset.subset_univ Iy)]
      have hsub1 : ∑ i ∈ Iy, ‖z i - y i‖ ^ 2 = 0 := Finset.sum_eq_zero fun i hi ↦ by
        simp [hy_eq_z i hi]
      have hsub2 : ∑ i ∈ Finset.univ \ Iy, ‖z i - y i‖ ^ 2 =
          ∑ i ∈ Finset.univ \ Iy, z i ^ 2 := Finset.sum_congr rfl fun i hi ↦ by
        have hyi : y i = 0 :=
          not_not.mp fun h0 ↦ (Finset.mem_sdiff.mp hi).2 (mem_l0Support_iff.mpr h0)
        simp [hyi]
      have hsplit2 := Finset.sum_sdiff (f := fun i ↦ z i ^ 2) (Finset.subset_univ Iy)
      linarith
    have hsum_z_I' : ∑ i : Fin d, (if i ∈ I' then 0 else z i ^ 2) =
        ∑ i : Fin d, z i ^ 2 - ∑ i ∈ I', z i ^ 2 := by
      have hite : ∑ i ∈ Finset.univ, (if i ∈ I' then z i ^ 2 else 0) = ∑ i ∈ I', z i ^ 2 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      have hadd : ∑ i : Fin d, (if i ∈ I' then z i ^ 2 else 0) +
          ∑ i : Fin d, (if i ∈ I' then 0 else z i ^ 2) = ∑ i : Fin d, z i ^ 2 := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      linarith
    change ∑ i : Fin d, ‖z i - y i‖ ^ 2 ≤ _ at hle_min
    rw [hsum_z_Iy, hsum_z_I'] at hle_min
    have hI'_le_Iy : ∑ i ∈ I', z i ^ 2 ≤ ∑ i ∈ Iy, z i ^ 2 := by linarith
    rw [Finset.sum_union hdisj, ← Finset.sum_sdiff hA'_Iy] at hI'_le_Iy
    have hC_le_A' : ∑ i ∈ C, z i ^ 2 ≤ ∑ i ∈ A', z i ^ 2 := by linarith
    have hC_le_A : ∑ i ∈ C, z i ^ 2 ≤ ∑ i ∈ A, z i ^ 2 :=
      hC_le_A'.trans (Finset.sum_le_sum_of_subset_of_nonneg hA'_sub fun _ _ _ ↦ sq_nonneg _)
    set α : ℝ := Real.sqrt (∑ i ∈ A, z i ^ 2)
    set γ : ℝ := Real.sqrt (∑ i ∈ C, z i ^ 2)
    set v : ℝ := Real.sqrt (∑ i ∈ C, (z i - x i) ^ 2)
    set w : ℝ := Real.sqrt (∑ i ∈ C, x i ^ 2)
    have hα_sq : α ^ 2 = ∑ i ∈ A, z i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hγ_sq : γ ^ 2 = ∑ i ∈ C, z i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hv_sq : v ^ 2 = ∑ i ∈ C, (z i - x i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hw_sq : w ^ 2 = ∑ i ∈ C, x i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hγ_le_α : γ ≤ α := Real.sqrt_le_sqrt hC_le_A
    have hcs : ∑ i ∈ C, z i * (x i - z i) ≤ γ * v := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq C (fun i ↦ z i) (fun i ↦ x i - z i)
      have h2 : ∑ i ∈ C, (x i - z i) ^ 2 = v ^ 2 := by
        rw [hv_sq]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [← hγ_sq, h2, ← mul_pow] at h1
      have h3 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))] at h3
      exact (le_abs_self _).trans (Real.sqrt_sq_eq_abs _ ▸ h3)
    have hw_sq_le : w ^ 2 ≤ (α + v) ^ 2 := by
      have hexp : ∑ i ∈ C, x i ^ 2 =
          ∑ i ∈ C, (z i ^ 2 + 2 * (z i * (x i - z i)) + (z i - x i) ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hw_sq, hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← hγ_sq, ← hv_sq]
      nlinarith [Real.sqrt_nonneg (∑ i ∈ C, (z i - x i) ^ 2)]
    set φ : ℝ := (3 + Real.sqrt 5) / 2
    have hkey : α ^ 2 + w ^ 2 ≤ φ * (α ^ 2 + v ^ 2) := by
      have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have hpos : 0 < 2 * (Real.sqrt 5 + 1) := by positivity
      have hid : 2 * (Real.sqrt 5 + 1) * (φ * (α ^ 2 + v ^ 2) - (α ^ 2 + (α + v) ^ 2)) =
          (2 * α - (Real.sqrt 5 + 1) * v) ^ 2 := by
        dsimp only [φ]
        nlinarith [sq_nonneg (2 * α - (Real.sqrt 5 + 1) * v), h5]
      have hdiff_nn : 0 ≤ φ * (α ^ 2 + v ^ 2) - (α ^ 2 + (α + v) ^ 2) :=
        nonneg_of_mul_nonneg_right (hid ▸ sq_nonneg _) hpos
      linarith
    have hAC_norm : ∑ i ∈ A, (y i - x i) ^ 2 + ∑ i ∈ C, (y i - x i) ^ 2 ≤
        φ * (∑ i ∈ A, (z i - x i) ^ 2 + ∑ i ∈ C, (z i - x i) ^ 2) := by
      have hAy : ∑ i ∈ A, (y i - x i) ^ 2 = α ^ 2 := by
        rw [hα_sq]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        obtain ⟨hiy, hix⟩ := Finset.mem_sdiff.mp hi
        have hxi : x i = 0 := not_not.mp fun h0 ↦ hix (mem_l0Support_iff.mpr h0)
        rw [hy_eq_z i hiy, hxi, sub_zero]
      have hAz : ∑ i ∈ A, (z i - x i) ^ 2 = α ^ 2 := by
        rw [hα_sq]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hix := (Finset.mem_sdiff.mp hi).2
        have hxi : x i = 0 := not_not.mp fun h0 ↦ hix (mem_l0Support_iff.mpr h0)
        rw [hxi, sub_zero]
      have hCy : ∑ i ∈ C, (y i - x i) ^ 2 = w ^ 2 := by
        rw [hw_sq]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiy := (Finset.mem_sdiff.mp hi).2
        have hyi : y i = 0 := not_not.mp fun h0 ↦ hiy (mem_l0Support_iff.mpr h0)
        rw [hyi, zero_sub, neg_sq]
      rw [hAy, hAz, hCy, ← hv_sq]; exact hkey
    have hdisj_ABC : Disjoint A C := Finset.disjoint_left.mpr fun i h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hdisj_AB : Disjoint (A ∪ C) B := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      rcases Finset.mem_union.mp hi1 with h | h
      · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hi2).2
      · exact (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp hi2).1
    have hsub_ABC : A ∪ C ∪ B ⊆ Finset.univ := Finset.subset_univ _
    have hyx_eq : ‖y - x‖ ^ 2 =
        ∑ i ∈ A, (y i - x i) ^ 2 + ∑ i ∈ C, (y i - x i) ^ 2 + ∑ i ∈ B, (y i - x i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_sdiff hsub_ABC,
        Finset.sum_union hdisj_AB, Finset.sum_union hdisj_ABC]
      simp_rw [PiLp.sub_apply]
      have hrest : ∑ i ∈ Finset.univ \ (A ∪ C ∪ B), ‖y i - x i‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hni := (Finset.mem_sdiff.mp hi).2
          have hiy : i ∉ Iy := fun h ↦ hni (Finset.mem_union.mpr (by
            by_cases hix : i ∈ Ix
            · exact Or.inr (Finset.mem_inter.mpr ⟨h, hix⟩)
            · exact Or.inl (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, hix⟩))))
          have hix : i ∉ Ix := fun h ↦ hni (Finset.mem_union.mpr (by
            by_cases hiy' : i ∈ Iy
            · exact Or.inr (Finset.mem_inter.mpr ⟨hiy', h⟩)
            · exact Or.inl (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, hiy'⟩))))
          have hyi : y i = 0 := not_not.mp fun h0 ↦ hiy (mem_l0Support_iff.mpr h0)
          have hxi : x i = 0 := not_not.mp fun h0 ↦ hix (mem_l0Support_iff.mpr h0)
          simp [hyi, hxi]
      rw [hrest, zero_add]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      · exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    have hzx_ge : ∑ i ∈ A, (z i - x i) ^ 2 + ∑ i ∈ C, (z i - x i) ^ 2 +
        ∑ i ∈ B, (z i - x i) ^ 2 ≤ ‖z - x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_sdiff hsub_ABC,
        Finset.sum_union hdisj_AB, Finset.sum_union hdisj_ABC]
      simp_rw [PiLp.sub_apply]
      have hrest : 0 ≤ ∑ i ∈ Finset.univ \ (A ∪ C ∪ B), ‖z i - x i‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have heq1 : ∑ i ∈ A, (z i - x i) ^ 2 = ∑ i ∈ A, ‖z i - x i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      have heq2 : ∑ i ∈ C, (z i - x i) ^ 2 = ∑ i ∈ C, ‖z i - x i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      have heq3 : ∑ i ∈ B, (z i - x i) ^ 2 = ∑ i ∈ B, ‖z i - x i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      linarith
    have hB_le : ∑ i ∈ B, (y i - x i) ^ 2 ≤ φ * ∑ i ∈ B, (z i - x i) ^ 2 := by
      have heq : ∑ i ∈ B, (y i - x i) ^ 2 = ∑ i ∈ B, (z i - x i) ^ 2 :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hy_eq_z i (Finset.mem_inter.mp hi).1]
      rw [heq]
      exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hφ_ge1
    calc ‖y - x‖ ^ 2
        = (∑ i ∈ A, (y i - x i) ^ 2 + ∑ i ∈ C, (y i - x i) ^ 2) + ∑ i ∈ B, (y i - x i) ^ 2 :=
          hyx_eq
      _ ≤ φ * (∑ i ∈ A, (z i - x i) ^ 2 + ∑ i ∈ C, (z i - x i) ^ 2) +
            φ * ∑ i ∈ B, (z i - x i) ^ 2 := add_le_add hAC_norm hB_le
      _ = φ * (∑ i ∈ A, (z i - x i) ^ 2 + ∑ i ∈ C, (z i - x i) ^ 2 + ∑ i ∈ B, (z i - x i) ^ 2) :=
          by ring
      _ ≤ φ * ‖z - x‖ ^ 2 := mul_le_mul_of_nonneg_left hzx_ge (by positivity)

/-- Global convergence of GPGD-VP for `s`-sparse signals (`Remark (Random sparse vectors)`,
`sec-theory.tex:178-182`) under `δ * √((3 + √5) / 2) < 1`. -/
theorem sparse_convergence_gmm {d m s : ℕ} (hsd : s ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) (μ : ℝ) {δ : ℝ}
    (hδ : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ)
      {x : EuclideanSpace ℝ (Fin d) | EuclideanSpace.l0Norm x ≤ s} δ)
    (hdb : δ * Real.sqrt ((3 + Real.sqrt 5) / 2) < 1)
    {xHat : EuclideanSpace ℝ (Fin d)} (hxHat : EuclideanSpace.l0Norm xHat = s)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {σ : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σ n) (hσ_lim : Tendsto σ atTop (𝓝 0)) :
    let π : SparseSupport d s → ℝ := fun I ↦ ((sparseUniformSimplex hsd).weights I : ℝ)
    let S : SparseSupport d s → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      fun I ↦ LinearMap.range (sparseBasisMatrix I).toEuclideanLin
    let x := gpgdVPIterates (fun n ↦ lrgmmProjOp π S (σ n ^ 2)) A μ (A xHat) x₀
    ∃ c > 0, ∃ C > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ‖x n - xHat‖ ≤
        C * ((δ * Real.sqrt ((3 + Real.sqrt 5) / 2)) ^ ((n : ℝ) / 2) +
          (Finset.Icc (n / 2) n).sup' (Finset.nonempty_Icc.mpr (Nat.div_le_self n 2))
            (fun l ↦ Real.exp (-c / σ l ^ 2) + σ l ^ 2)) := by
  intro π S x
  have hS_eq : lrgmmSubspaceUnion S =
      {x : EuclideanSpace ℝ (Fin d) | EuclideanSpace.l0Norm x ≤ s} :=
    lrgmmSubspaceUnion_sparse_eq hsd
  have : Nonempty (SparseSupport d s) := Fintype.card_pos_iff.mp (by
    rw [card_sparseSupport]; exact Nat.choose_pos hsd)
  have hclosed : IsClosed (lrgmmSubspaceUnion S) := isClosed_lrgmmSubspaceUnion fun I ↦
    (S I).isClosed_of_finiteDimensional
  obtain ⟨P_S, hP⟩ := VariationalAnalysis.exists_isMetricProj_of_isClosed
    ⟨0, zero_mem_lrgmmSubspaceUnion S⟩ hclosed
  have hrlOn : VariationalAnalysis.IsRestrictedLipschitzOn (lrgmmSubspaceUnion S)
      (VariationalAnalysis.nearestPts (lrgmmSubspaceUnion S))
      (Real.sqrt ((3 + Real.sqrt 5) / 2)) := by
    rw [hS_eq]; exact isRestrictedLipschitzOn_nearestPts_sparse d s
  have hP_lip : VariationalAnalysis.IsRestrictedLipschitz (lrgmmSubspaceUnion S) P_S
      (Real.sqrt ((3 + Real.sqrt 5) / 2)) :=
    VariationalAnalysis.isRestrictedLipschitz_iff.mpr
      ⟨hrlOn.nonneg, hP.apply_mem, fun z _ hx ↦ hrlOn.dist_le z hx (hP z)⟩
  have hπ_pos : ∀ I : SparseSupport d s, 0 < π I := fun I ↦ by
    dsimp only [π]; rw [sparseUniformSimplex_weights]; simp [Nat.choose_pos hsd]
  have hr : ∀ I : SparseSupport d s, Module.finrank ℝ (S I) = s := fun I ↦
    (LinearMap.finrank_range_of_inj
      (isOrthonormalCols_sparseBasisMatrix I).toLinearIsometry.injective).trans
      finrank_euclideanSpace_fin
  have hδ' : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) (lrgmmSubspaceUnion S) δ := by
    rwa [hS_eq]
  have hxHat_uniq : ∃! I : SparseSupport d s, xHat ∈ S I := unique_sparseSupport_of_l0Norm_eq hxHat
  have hxHat_mem : xHat ∈ lrgmmSubspaceUnion S :=
    mem_lrgmmSubspaceUnion_iff.mpr ⟨hxHat_uniq.exists.choose, hxHat_uniq.exists.choose_spec⟩
  exact global_convergence_gmm π hπ_pos S hr hP hP_lip A μ hδ' hdb hxHat_mem hxHat_uniq x₀
    hσ_pos hσ_lim

/-- Geometric schedule convergence rate for random `s`-sparse signals (`sec-theory.tex:174,
178-182`). -/
theorem sparse_convergence_gmm_geometric {d m s : ℕ} (hsd : s ≤ d)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) (μ : ℝ) {δ : ℝ}
    (hδ : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ)
      {x : EuclideanSpace ℝ (Fin d) | EuclideanSpace.l0Norm x ≤ s} δ)
    (hdb : δ * Real.sqrt ((3 + Real.sqrt 5) / 2) < 1)
    {xHat : EuclideanSpace ℝ (Fin d)} (hxHat : EuclideanSpace.l0Norm xHat = s)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {σ₀ q : ℝ} (hσ₀ : 0 < σ₀) (hq0 : 0 < q) (hq1 : q < 1) :
    let π : SparseSupport d s → ℝ := fun I ↦ ((sparseUniformSimplex hsd).weights I : ℝ)
    let S : SparseSupport d s → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      fun I ↦ LinearMap.range (sparseBasisMatrix I).toEuclideanLin
    let x := gpgdVPIterates (fun n ↦ lrgmmProjOp π S (infGeomSchedule σ₀ q n ^ 2)) A μ
      (A xHat) x₀
    max (Real.sqrt (δ * Real.sqrt ((3 + Real.sqrt 5) / 2))) q < 1 ∧
      ∃ C' ≥ 0, ∀ n : ℕ,
        ‖x n - xHat‖ ≤
          C' * (max (Real.sqrt (δ * Real.sqrt ((3 + Real.sqrt 5) / 2))) q) ^ n := by
  intro π S x
  have hS_eq : lrgmmSubspaceUnion S =
      {x : EuclideanSpace ℝ (Fin d) | EuclideanSpace.l0Norm x ≤ s} :=
    lrgmmSubspaceUnion_sparse_eq hsd
  have : Nonempty (SparseSupport d s) := Fintype.card_pos_iff.mp (by
    rw [card_sparseSupport]; exact Nat.choose_pos hsd)
  have hclosed : IsClosed (lrgmmSubspaceUnion S) := isClosed_lrgmmSubspaceUnion fun I ↦
    (S I).isClosed_of_finiteDimensional
  obtain ⟨P_S, hP⟩ := VariationalAnalysis.exists_isMetricProj_of_isClosed
    ⟨0, zero_mem_lrgmmSubspaceUnion S⟩ hclosed
  have hrlOn : VariationalAnalysis.IsRestrictedLipschitzOn (lrgmmSubspaceUnion S)
      (VariationalAnalysis.nearestPts (lrgmmSubspaceUnion S))
      (Real.sqrt ((3 + Real.sqrt 5) / 2)) := by
    rw [hS_eq]; exact isRestrictedLipschitzOn_nearestPts_sparse d s
  have hP_lip : VariationalAnalysis.IsRestrictedLipschitz (lrgmmSubspaceUnion S) P_S
      (Real.sqrt ((3 + Real.sqrt 5) / 2)) :=
    VariationalAnalysis.isRestrictedLipschitz_iff.mpr
      ⟨hrlOn.nonneg, hP.apply_mem, fun z _ hx ↦ hrlOn.dist_le z hx (hP z)⟩
  have hπ_pos : ∀ I : SparseSupport d s, 0 < π I := fun I ↦ by
    dsimp only [π]; rw [sparseUniformSimplex_weights]; simp [Nat.choose_pos hsd]
  have hr : ∀ I : SparseSupport d s, Module.finrank ℝ (S I) = s := fun I ↦
    (LinearMap.finrank_range_of_inj
      (isOrthonormalCols_sparseBasisMatrix I).toLinearIsometry.injective).trans
      finrank_euclideanSpace_fin
  have hδ' : VariationalAnalysis.HasSecantRIC (gpgdOperator A μ) (lrgmmSubspaceUnion S) δ := by
    rwa [hS_eq]
  have hxHat_uniq : ∃! I : SparseSupport d s, xHat ∈ S I := unique_sparseSupport_of_l0Norm_eq hxHat
  have hxHat_mem : xHat ∈ lrgmmSubspaceUnion S :=
    mem_lrgmmSubspaceUnion_iff.mpr ⟨hxHat_uniq.exists.choose, hxHat_uniq.exists.choose_spec⟩
  exact global_convergence_gmm_geometric π hπ_pos S hr hP hP_lip A μ hδ' hdb hxHat_mem
    hxHat_uniq x₀ hσ₀ hq0 hq1

end SparseVectors

end Papers.arxiv_2509_20511
