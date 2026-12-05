module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentio Iverson, Gautam Kamath, Argyris
   Mouzakis, "Optimal Differentially Private Sampling of Unbounded Gaussians", arXiv:2503.01766
   (v1), https://arxiv.org/abs/2503.01766v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Papers.arxiv_2503_01766.DivergenceAndPrivacy
public import Papers.arxiv_2503_01766.EstimatorDefs
public import Papers.arxiv_2503_01766.LinearAlgebra
public import Papers.arxiv_2503_01766.PTRMechanism
public import Papers.arxiv_2503_01766.UtilityAnalysis
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2503_01766.PrivacyCovBase
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Private Affine-Subspace Recovery for Degenerate Gaussians (Remark 4.2)

This module formalizes the preprocessing affine-subspace identification component of Remark 4.2
(`sampling_algo.tex`, lines 69–76) from *Optimal Differentially
Private Sampling of Unbounded Gaussians* (`arXiv:2503.01766v1`) under standard Lean axioms.

## Main declarations

- Subspace finder definitions: `subspaceFinderK`, `subspaceFinderNumBlocks`,
  `subspaceFinderSamples`, `blockAffineSubspace`, `blockDisagreementCount`,
  `subspaceDisagreementScore`, `modalAffineSubspace`, `subspaceRank`, `subspaceBasepoint`,
  `subspaceBasisMatrix`, `projectToSubspace`, `embedFromSubspace`.
- Sensitivity, orthonormal projection, and almost-sure recovery:
  `subspaceDisagreementScore_sensitivity`, `modalAffineSubspace_eq_of_adjacent_of_score_lt`,
  `modalAffineSubspace_eq_of_forall_eq`, `proj_cov_posDef`,
  `map_projectToSubspace_multivariateGaussian`, `map_embedFromSubspace_multivariateGaussian`,
  `measurable_projectToSubspace`, `subspaceFinder_dp_and_exact_recovery`.

## Source correspondence

- `sampling_algo.tex`: Remark 4.2 (lines 69–76).

## Formalization Notes

None.
-/

public section
noncomputable section

open InformationTheory Matrix MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2503_01766

/-! ### 1. Private Affine-Subspace Finder Definitions -/

section SubspaceFinderDefs

/-- Sensitivity-1 PTR threshold $k_0 = \lceil \frac{2 \log(1/\delta)}{\varepsilon} \rceil + 4$
for the preprocessing subspace-identification gate. -/
@[expose] def subspaceFinderK (ε δ : ℝ) : ℕ := Nat.ceil (2 * Real.log (1 / δ) / ε) + 4
/-- Unfolding identity for `subspaceFinderK`. -/
theorem subspaceFinderK_def (ε δ : ℝ) :
    subspaceFinderK ε δ = Nat.ceil (2 * Real.log (1 / δ) / ε) + 4 := rfl

/-- Number of disjoint $(d + 1)$-point blocks $m = 2 k_0 + 2$ used by the private subspace
finder. -/
@[expose] def subspaceFinderNumBlocks (ε δ : ℝ) : ℕ := 2 * subspaceFinderK ε δ + 2
/-- Unfolding identity for `subspaceFinderNumBlocks`. -/
theorem subspaceFinderNumBlocks_def (ε δ : ℝ) :
    subspaceFinderNumBlocks ε δ = 2 * subspaceFinderK ε δ + 2 := rfl

/-- Number of preprocessing samples $n_0 = m (d + 1)$ used for private subspace finding. -/
@[expose] def subspaceFinderSamples (d : ℕ) (ε δ : ℝ) : ℕ := subspaceFinderNumBlocks ε δ * (d + 1)
/-- Unfolding identity for `subspaceFinderSamples`. -/
theorem subspaceFinderSamples_def (d : ℕ) (ε δ : ℝ) :
    subspaceFinderSamples d ε δ = subspaceFinderNumBlocks ε δ * (d + 1) := rfl

/-- Affine subspace spanned by the $j$-th disjoint block of $d + 1$ points in
$X_0 \in (\mathbb{R}^d)^{m (d + 1)}$. -/
def blockAffineSubspace {m d : ℕ} (X₀ : Fin (m * (d + 1)) → EuclideanSpace ℝ (Fin d))
    (j : Fin m) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
  affineSpan ℝ (Set.range fun t : Fin (d + 1) ↦
    X₀ ⟨j.1 * (d + 1) + t.1, by have := j.2; have := t.2; nlinarith⟩)
/-- Unfolding identity for `blockAffineSubspace`. -/
theorem blockAffineSubspace_def {m d : ℕ} (X₀ : Fin (m * (d + 1)) → EuclideanSpace ℝ (Fin d))
    (j : Fin m) : blockAffineSubspace X₀ j =
      affineSpan ℝ (Set.range fun t : Fin (d + 1) ↦
        X₀ ⟨j.1 * (d + 1) + t.1, by have := j.2; have := t.2; nlinarith⟩) := by
  unfold blockAffineSubspace; rfl

/-- Number of blocks $j \in [m]$ whose affine span differs from $A$. -/
def blockDisagreementCount {m d : ℕ} (X₀ : Fin (m * (d + 1)) → EuclideanSpace ℝ (Fin d))
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) : ℕ := by
  classical exact (Finset.univ.filter fun j : Fin m ↦ blockAffineSubspace X₀ j ≠ A).card
/-- Unfolding identity for `blockDisagreementCount`. -/
theorem blockDisagreementCount_def {m d : ℕ} (X₀ : Fin (m * (d + 1)) → EuclideanSpace ℝ (Fin d))
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) : blockDisagreementCount X₀ A = by
      classical exact (Finset.univ.filter fun j : Fin m ↦ blockAffineSubspace X₀ j ≠ A).card := by
  unfold blockDisagreementCount; rfl

/-- Minimum number of blocks disagreeing with a single candidate block affine subspace
(equals $0$ when all blocks span the same subspace; returns $0$ vacuously when $m = 0$). -/
def subspaceDisagreementScore {m d : ℕ} (X₀ : Fin (m * (d + 1)) → EuclideanSpace ℝ (Fin d)) : ℕ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    Finset.univ.inf' h fun j ↦ blockDisagreementCount X₀ (blockAffineSubspace X₀ j)
  else 0
/-- Unfolding identity for `subspaceDisagreementScore`. -/
theorem subspaceDisagreementScore_def {m d : ℕ}
    (X₀ : Fin (m * (d + 1)) → EuclideanSpace ℝ (Fin d)) : subspaceDisagreementScore X₀ =
      if h : (Finset.univ : Finset (Fin m)).Nonempty then
        Finset.univ.inf' h fun j ↦ blockDisagreementCount X₀ (blockAffineSubspace X₀ j)
      else 0 := by
  unfold subspaceDisagreementScore; rfl

/-- Modal block affine subspace attaining `subspaceDisagreementScore X₀` (defaults to `⊤` if
$m = 0$). -/
def modalAffineSubspace {m d : ℕ} (X₀ : Fin (m * (d + 1)) → EuclideanSpace ℝ (Fin d)) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if h : (Finset.univ : Finset (Fin m)).Nonempty then
    blockAffineSubspace X₀ (Finset.exists_min_image Finset.univ
      (fun j ↦ blockDisagreementCount X₀ (blockAffineSubspace X₀ j)) h).choose
  else ⊤
/-- Unfolding identity for `modalAffineSubspace`. -/
theorem modalAffineSubspace_def {m d : ℕ} (X₀ : Fin (m * (d + 1)) → EuclideanSpace ℝ (Fin d)) :
    modalAffineSubspace X₀ = by
      classical
      exact if h : (Finset.univ : Finset (Fin m)).Nonempty then
        blockAffineSubspace X₀ (Finset.exists_min_image Finset.univ
          (fun j ↦ blockDisagreementCount X₀ (blockAffineSubspace X₀ j)) h).choose
      else ⊤ := by
  unfold modalAffineSubspace; rfl

/-- Dimension $r = \dim(A.\mathrm{direction}) \le d$ of an affine subspace $A \subseteq
\mathbb{R}^d$. -/
@[expose] def subspaceRank {d : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) : ℕ :=
  Module.finrank ℝ A.direction
/-- Unfolding identity for `subspaceRank`. -/
theorem subspaceRank_def {d : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    subspaceRank A = Module.finrank ℝ A.direction := rfl

/-- Deterministic basepoint in $A$ (or $0$ if $A$ is empty). -/
def subspaceBasepoint {d : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) := by
  classical exact if h : (A : Set (EuclideanSpace ℝ (Fin d))).Nonempty then h.some else 0
/-- Unfolding identity for `subspaceBasepoint`. -/
theorem subspaceBasepoint_def {d : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    subspaceBasepoint A = by
      classical exact if h : (A : Set (EuclideanSpace ℝ (Fin d))).Nonempty then h.some else 0 := by
  unfold subspaceBasepoint; rfl

/-- Orthonormal frame matrix $Q \in \mathbb{R}^{d \times r}$ whose columns form
`stdOrthonormalBasis ℝ A.direction`. -/
def subspaceBasisMatrix {d : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin d) (Fin (subspaceRank A)) ℝ :=
  fun a j ↦ ((stdOrthonormalBasis ℝ A.direction j : EuclideanSpace ℝ (Fin d)).ofLp a)
/-- Entrywise unfolding identity for `subspaceBasisMatrix`. -/
theorem subspaceBasisMatrix_apply {d : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (a : Fin d) (j : Fin (subspaceRank A)) :
    subspaceBasisMatrix A a j =
      ((stdOrthonormalBasis ℝ A.direction j : EuclideanSpace ℝ (Fin d)).ofLp a) := by
  unfold subspaceBasisMatrix; rfl

/-- Orthogonal coordinate projection $x \mapsto Q^\top (x - p_0) \in \mathbb{R}^r$ onto the
orthonormal frame of $A$. -/
def projectToSubspace {d : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (subspaceRank A)) :=
  (subspaceBasisMatrix A)ᵀ.toEuclideanLin (x - subspaceBasepoint A)
/-- Unfolding identity for `projectToSubspace`. -/
theorem projectToSubspace_def {d : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    projectToSubspace A x = (subspaceBasisMatrix A)ᵀ.toEuclideanLin (x - subspaceBasepoint A) := by
  unfold projectToSubspace; rfl

/-- Affine isometric embedding $z \mapsto Q z + p_0 \in A \subseteq \mathbb{R}^d$. -/
def embedFromSubspace {d : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin (subspaceRank A))) : EuclideanSpace ℝ (Fin d) :=
  (subspaceBasisMatrix A).toEuclideanLin z + subspaceBasepoint A
/-- Unfolding identity for `embedFromSubspace`. -/
theorem embedFromSubspace_def {d : ℕ} (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin (subspaceRank A))) :
    embedFromSubspace A z = (subspaceBasisMatrix A).toEuclideanLin z + subspaceBasepoint A := by
  unfold embedFromSubspace; rfl

end SubspaceFinderDefs

/-! ### 2. Combinatorial Sensitivity and Uniqueness of the Modal Subspace -/

section SubspaceFinderPrivacy

private lemma blockDisagreementCount_le_card_sub_one {m d : ℕ}
    (X₀ : Fin (m * (d + 1)) → EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    blockDisagreementCount X₀ (blockAffineSubspace X₀ j) ≤ m - 1 := by
  classical
  rw [blockDisagreementCount_def]
  have hsub : (Finset.univ.filter fun i : Fin m ↦
      blockAffineSubspace X₀ i ≠ blockAffineSubspace X₀ j) ⊆ Finset.univ.erase j := by
    intro i hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_erase.mpr ⟨fun h ↦ hi.2 (h ▸ rfl), Finset.mem_univ i⟩
  calc (Finset.univ.filter fun i : Fin m ↦
        blockAffineSubspace X₀ i ≠ blockAffineSubspace X₀ j).card
    _ ≤ (Finset.univ.erase j).card := Finset.card_le_card hsub
    _ = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin]

private lemma subspaceDisagreementScore_le_sub_one {m d : ℕ} (hm : 0 < m)
    (X₀ : Fin (m * (d + 1)) → EuclideanSpace ℝ (Fin d)) :
    subspaceDisagreementScore X₀ ≤ m - 1 := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rw [subspaceDisagreementScore_def]; split_ifs
  exact Nat.le_trans (Finset.inf'_le _ (Finset.mem_univ (⟨0, hm⟩ : Fin m)))
    (blockDisagreementCount_le_card_sub_one X₀ ⟨0, hm⟩)

private lemma exists_unique_diff_block_of_adjacent {m d : ℕ}
    {X₀ X₀' : Fin (m * (d + 1)) → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X₀ X₀') :
    ∃ j₀ : Fin m, ∀ j : Fin m, j ≠ j₀ → blockAffineSubspace X₀ j = blockAffineSubspace X₀' j := by
  rw [adjacentDatasets_iff] at hAdj; rcases hAdj with ⟨i_diff, hi_diff⟩
  have hdiv : i_diff.1 / (d + 1) < m := Nat.div_lt_of_lt_mul (by linarith [i_diff.2])
  refine ⟨⟨i_diff.1 / (d + 1), hdiv⟩, fun j hj ↦ ?_⟩
  have hne_idx : ∀ t : Fin (d + 1),
      (⟨j.1 * (d + 1) + t.1, by have := j.2; have := t.2; nlinarith⟩ : Fin (m * (d + 1))) ≠
        i_diff := fun t heq ↦ by
    have hval : j.1 * (d + 1) + t.1 = i_diff.1 := congrArg Fin.val heq
    apply hj; ext; dsimp
    rw [← hval, mul_comm j.1, Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt t.2, add_zero]
  rw [blockAffineSubspace_def, blockAffineSubspace_def]
  congr 1; ext y; simp only [Set.mem_range]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, (hi_diff _ (hne_idx t)).symm.trans ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, (hi_diff _ (hne_idx t)).trans ht⟩⟩

private lemma blockDisagreementCount_step {m d : ℕ}
    {X₀ X₀' : Fin (m * (d + 1)) → EuclideanSpace ℝ (Fin d)} {j₀ : Fin m}
    (hdiff : ∀ j : Fin m, j ≠ j₀ → blockAffineSubspace X₀ j = blockAffineSubspace X₀' j)
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    blockDisagreementCount X₀' A ≤ blockDisagreementCount X₀ A + 1 := by
  classical
  rw [blockDisagreementCount_def, blockDisagreementCount_def]
  have hsub : (Finset.univ.filter fun j : Fin m ↦ blockAffineSubspace X₀' j ≠ A) ⊆
      insert j₀ (Finset.univ.filter fun j : Fin m ↦ blockAffineSubspace X₀ j ≠ A) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    by_cases hjj : j = j₀
    · subst hjj; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, by rw [hdiff j hjj]; exact hj.2⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Sensitivity-1 property of `subspaceDisagreementScore` on adjacent datasets. -/
theorem subspaceDisagreementScore_sensitivity {m d : ℕ}
    {X₀ X₀' : Fin (m * (d + 1)) → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X₀ X₀') :
    |(subspaceDisagreementScore X₀ : ℝ) - (subspaceDisagreementScore X₀' : ℝ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [subspaceDisagreementScore_def]
  have hstep : ∀ Y Y' : Fin (m * (d + 1)) → EuclideanSpace ℝ (Fin d), AdjacentDatasets Y Y' →
      subspaceDisagreementScore Y' ≤ subspaceDisagreementScore Y + 1 := by
    intro Y Y' hA
    obtain ⟨j₀, hdiff⟩ := exists_unique_diff_block_of_adjacent hA
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hmem := Finset.exists_mem_eq_inf' hne
      (fun j : Fin m ↦ blockDisagreementCount Y (blockAffineSubspace Y j))
    rcases hmem with ⟨j_star, -, hstar⟩
    have hscoreY : subspaceDisagreementScore Y =
        blockDisagreementCount Y (blockAffineSubspace Y j_star) := by
      rw [subspaceDisagreementScore_def]; simp only [hne, ↓reduceDIte, hstar]
    by_cases hlt : blockDisagreementCount Y (blockAffineSubspace Y j_star) + 1 < m
    · classical
      let S_eq := Finset.univ.filter fun j : Fin m ↦
        blockAffineSubspace Y j = blockAffineSubspace Y j_star
      have hcard_eq : S_eq.card + blockDisagreementCount Y (blockAffineSubspace Y j_star) = m := by
        rw [blockDisagreementCount_def]
        have := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin m)))
          (p := fun j ↦ blockAffineSubspace Y j = blockAffineSubspace Y j_star)
        simpa [S_eq] using this
      have h2 : 2 ≤ S_eq.card := by omega
      have hex : ∃ j₁ ∈ S_eq, j₁ ≠ j₀ := by
        by_contra hno; push Not at hno
        have hsub : S_eq ⊆ {j₀} := fun j hj ↦ Finset.mem_singleton.mpr (hno j hj)
        have := Finset.card_le_card hsub; simp at this; omega
      rcases hex with ⟨j₁, hj₁_mem, hj₁_ne⟩
      have hj₁_eq : blockAffineSubspace Y j₁ = blockAffineSubspace Y j_star :=
        (Finset.mem_filter.mp hj₁_mem).2
      have hY'j₁ : blockAffineSubspace Y' j₁ = blockAffineSubspace Y j_star := by
        rw [← hdiff j₁ hj₁_ne, hj₁_eq]
      rw [subspaceDisagreementScore_def]; simp only [hne, ↓reduceDIte]
      calc Finset.univ.inf' hne (fun j ↦ blockDisagreementCount Y' (blockAffineSubspace Y' j))
        _ ≤ blockDisagreementCount Y' (blockAffineSubspace Y' j₁) :=
          Finset.inf'_le _ (Finset.mem_univ j₁)
        _ = blockDisagreementCount Y' (blockAffineSubspace Y j_star) := by rw [hY'j₁]
        _ ≤ blockDisagreementCount Y (blockAffineSubspace Y j_star) + 1 :=
          blockDisagreementCount_step hdiff _
        _ = subspaceDisagreementScore Y + 1 := by rw [hscoreY]
    · exact (subspaceDisagreementScore_le_sub_one hm Y').trans (by omega)
  have h1 : (subspaceDisagreementScore X₀' : ℝ) ≤ (subspaceDisagreementScore X₀ : ℝ) + 1 := by
    exact_mod_cast hstep X₀ X₀' hAdj
  have h2 : (subspaceDisagreementScore X₀ : ℝ) ≤ (subspaceDisagreementScore X₀' : ℝ) + 1 := by
    exact_mod_cast hstep X₀' X₀ hAdj.symm
  rw [abs_le]; constructor <;> linarith

private lemma modalAffineSubspace_disagreement_eq {m d : ℕ} (hm : 0 < m)
    (X₀ : Fin (m * (d + 1)) → EuclideanSpace ℝ (Fin d)) :
    blockDisagreementCount X₀ (modalAffineSubspace X₀) = subspaceDisagreementScore X₀ := by
  classical
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  rw [modalAffineSubspace_def, subspaceDisagreementScore_def]; simp only [hne, ↓reduceDIte]
  have hspec := (Finset.exists_min_image Finset.univ
    (fun j : Fin m ↦ blockDisagreementCount X₀ (blockAffineSubspace X₀ j)) hne).choose_spec
  exact le_antisymm (Finset.le_inf' hne _ fun j hj ↦ hspec.2 j hj) (Finset.inf'_le _ hspec.1)

/-- Whenever $m \ge 2 k + 2$ and two adjacent preprocessing datasets both have disagreement score
$< k$, their modal affine subspaces coincide identically. -/
theorem modalAffineSubspace_eq_of_adjacent_of_score_lt {m d k : ℕ} (hm : 2 * k + 2 ≤ m)
    {X₀ X₀' : Fin (m * (d + 1)) → EuclideanSpace ℝ (Fin d)} (hAdj : AdjacentDatasets X₀ X₀')
    (h1 : subspaceDisagreementScore X₀ < k) (h2 : subspaceDisagreementScore X₀' < k) :
    modalAffineSubspace X₀ = modalAffineSubspace X₀' := by
  classical
  have hm0 : 0 < m := by omega
  obtain ⟨j₀, hdiff⟩ := exists_unique_diff_block_of_adjacent hAdj
  let A := modalAffineSubspace X₀
  let A' := modalAffineSubspace X₀'
  let S₁ := Finset.univ.filter fun j : Fin m ↦ blockAffineSubspace X₀ j ≠ A
  let S₂ := Finset.univ.filter fun j : Fin m ↦ blockAffineSubspace X₀' j ≠ A'
  have hS₁ : S₁.card < k := by
    have h := modalAffineSubspace_disagreement_eq hm0 X₀
    rw [blockDisagreementCount_def] at h; change S₁.card = _ at h; omega
  have hS₂ : S₂.card < k := by
    have h := modalAffineSubspace_disagreement_eq hm0 X₀'
    rw [blockDisagreementCount_def] at h; change S₂.card = _ at h; omega
  have hbad : (S₁ ∪ S₂ ∪ {j₀}).card < m := by
    calc (S₁ ∪ S₂ ∪ {j₀}).card
      _ ≤ (S₁ ∪ S₂).card + ({j₀} : Finset (Fin m)).card := Finset.card_union_le _ _
      _ ≤ S₁.card + S₂.card + 1 := by
        linarith [Finset.card_union_le S₁ S₂, Finset.card_singleton j₀]
      _ < m := by omega
  have hex : ∃ j₁ : Fin m, j₁ ∉ S₁ ∪ S₂ ∪ {j₀} := by
    by_contra hno; push Not at hno
    have hsub : (Finset.univ : Finset (Fin m)) ⊆ S₁ ∪ S₂ ∪ {j₀} := fun j _ ↦ hno j
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at hle; omega
  rcases hex with ⟨j₁, hj₁⟩
  have hj₁_1 : j₁ ∉ S₁ := fun h ↦ hj₁ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hj₁_2 : j₁ ∉ S₂ := fun h ↦ hj₁ (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have hj₁_0 : j₁ ≠ j₀ := fun h ↦ hj₁ (Finset.mem_union_right _ (Finset.mem_singleton.mpr h))
  have hA : blockAffineSubspace X₀ j₁ = A := by
    by_contra hne; exact hj₁_1 (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hne⟩)
  have hA' : blockAffineSubspace X₀' j₁ = A' := by
    by_contra hne; exact hj₁_2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hne⟩)
  change A = A'; rw [← hA, hdiff j₁ hj₁_0, hA']

/-- If every block of $X_0$ spans the same affine subspace $A^*$ (with $m > 0$), then
`subspaceDisagreementScore X₀ = 0` and `modalAffineSubspace X₀ = A^*`. -/
theorem modalAffineSubspace_eq_of_forall_eq {m d : ℕ} (hm : 0 < m)
    {X₀ : Fin (m * (d + 1)) → EuclideanSpace ℝ (Fin d)}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hall : ∀ j : Fin m, blockAffineSubspace X₀ j = A) :
    subspaceDisagreementScore X₀ = 0 ∧ modalAffineSubspace X₀ = A := by
  classical
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hzero : ∀ j : Fin m, blockDisagreementCount X₀ (blockAffineSubspace X₀ j) = 0 := fun j ↦ by
    rw [blockDisagreementCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; rw [hall i, hall j]; exact not_not.mpr rfl
  have hscore : subspaceDisagreementScore X₀ = 0 := by
    rw [subspaceDisagreementScore_def]; simp only [hne, ↓reduceDIte]
    exact Nat.eq_zero_of_le_zero ((Finset.inf'_le _ (Finset.mem_univ ⟨0, hm⟩)).trans_eq (hzero _))
  have hmodal : modalAffineSubspace X₀ = A := by
    rw [modalAffineSubspace_def]; simp only [hne, ↓reduceDIte]; exact hall _
  exact ⟨hscore, hmodal⟩

end SubspaceFinderPrivacy

/-! ### 3. Orthonormal Frame Algebra and Gaussian Support Projection -/

section SubspaceProjectionAlgebra

private lemma subspaceBasisMatrix_transpose_mul_self {d : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    (subspaceBasisMatrix A)ᵀ * subspaceBasisMatrix A = 1 := by
  let b := stdOrthonormalBasis ℝ A.direction
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hinner : ⟪(b i : EuclideanSpace ℝ (Fin d)), (b j : EuclideanSpace ℝ (Fin d))⟫ =
      ∑ a : Fin d, ((b i : EuclideanSpace ℝ (Fin d)).ofLp a) *
        ((b j : EuclideanSpace ℝ (Fin d)).ofLp a) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun a _ ↦ by simp [mul_comm]
  have horth := (orthonormal_iff_ite.mp b.orthonormal) i j
  have hsub : ⟪b i, b j⟫ = ⟪(b i : EuclideanSpace ℝ (Fin d)), (b j : EuclideanSpace ℝ (Fin d))⟫ :=
    rfl
  rw [hsub, hinner] at horth
  exact (Finset.sum_congr rfl fun a _ ↦ by
    rw [Matrix.transpose_apply, subspaceBasisMatrix_apply, subspaceBasisMatrix_apply]).trans horth

private lemma subspaceBasisMatrix_toEuclideanLin_mem {d : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin (subspaceRank A))) :
    (subspaceBasisMatrix A).toEuclideanLin z ∈ A.direction := by
  let b := stdOrthonormalBasis ℝ A.direction
  have heq : (subspaceBasisMatrix A).toEuclideanLin z =
      ∑ j : Fin (subspaceRank A), (z j) • (b j : EuclideanSpace ℝ (Fin d)) := by
    ext a
    change (∑ j : Fin (subspaceRank A), subspaceBasisMatrix A a j * z.ofLp j) = _
    simp only [subspaceBasisMatrix_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul, b]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [heq]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (b j).2

private lemma subspaceBasisMatrix_proj_eq_self {d : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ A.direction) :
    (subspaceBasisMatrix A).toEuclideanLin ((subspaceBasisMatrix A)ᵀ.toEuclideanLin v) = v := by
  let b := stdOrthonormalBasis ℝ A.direction
  let u : A.direction := ⟨v, hv⟩
  have hcoord : ∀ j : Fin (subspaceRank A),
      ((subspaceBasisMatrix A)ᵀ.toEuclideanLin v).ofLp j = ⟪b j, u⟫ := fun j ↦ by
    change ∑ a : Fin d, subspaceBasisMatrix A a j * v.ofLp a = ⟪b j, u⟫
    have : ⟪b j, u⟫ = ⟪(b j : EuclideanSpace ℝ (Fin d)), v⟫ := rfl
    rw [this, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [subspaceBasisMatrix_apply]; simp [b, mul_comm]
  have hrepr := congrArg A.direction.subtype (b.sum_repr' u)
  simp only [map_sum, map_smul, Submodule.coe_subtype, u] at hrepr
  ext a
  have hsum := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp a) hrepr
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hsum
  change ∑ j : Fin (subspaceRank A),
      subspaceBasisMatrix A a j * ((subspaceBasisMatrix A)ᵀ.toEuclideanLin v).ofLp j = v.ofLp a
  rw [← hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcoord j, subspaceBasisMatrix_apply, mul_comm]

private lemma subspaceBasepoint_mem {d : ℕ} {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))}
    (hA : (A : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    subspaceBasepoint A ∈ A := by
  classical
  rw [subspaceBasepoint_def]; simp only [hA, ↓reduceDIte]; exact hA.some_mem

private lemma embedFromSubspace_projectToSubspace {d : ℕ}
    {A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ A) :
    embedFromSubspace A (projectToSubspace A x) = x := by
  have hp₀ : subspaceBasepoint A ∈ A := subspaceBasepoint_mem ⟨x, hx⟩
  have hmem : x - subspaceBasepoint A ∈ A.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hp₀
  rw [embedFromSubspace_def, projectToSubspace_def, subspaceBasisMatrix_proj_eq_self A hmem,
    sub_add_cancel]

/-- Orthonormal frame projection of a positive-semidefinite covariance `S_cov` onto its range is
positive definite and reconstructs `S_cov` via `Q * (Qᵀ * S_cov * Q) * Qᵀ = S_cov`. -/
theorem proj_cov_posDef {d : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} (hS : S_cov.PosSemidef) :
    let A := AffineSubspace.mk' μ (LinearMap.range S_cov.toEuclideanLin)
    let Q := subspaceBasisMatrix A
    (Qᵀ * S_cov * Q).PosDef ∧ Q * (Qᵀ * S_cov * Q) * Qᵀ = S_cov := by
  intro A Q
  have hdir : A.direction = LinearMap.range S_cov.toEuclideanLin := AffineSubspace.direction_mk' _ _
  have hQtQ : Qᵀ * Q = 1 := subspaceBasisMatrix_transpose_mul_self A
  have hQQtS : Q * Qᵀ * S_cov = S_cov := by
    ext a b
    let eb : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single b (1 : ℝ))
    have hx : S_cov.toEuclideanLin eb ∈ A.direction := hdir ▸ ⟨eb, rfl⟩
    have hproj := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp a)
      (subspaceBasisMatrix_proj_eq_self A hx)
    have hmul_eb : ∀ M : Matrix (Fin d) (Fin d) ℝ, (M *ᵥ eb.ofLp) a = M a b := fun M ↦ by
      simp [eb, Matrix.mulVec, dotProduct, Pi.single_apply]
    have hmul : (Q.toEuclideanLin (Qᵀ.toEuclideanLin (S_cov.toEuclideanLin eb))).ofLp a =
        ((Q * Qᵀ * S_cov) *ᵥ eb.ofLp) a := by
      change (Q *ᵥ (Qᵀ *ᵥ (S_cov *ᵥ eb.ofLp))) a = ((Q * Qᵀ * S_cov) *ᵥ eb.ofLp) a
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [← hmul_eb (Q * Qᵀ * S_cov), ← hmul_eb S_cov, ← hmul]; exact hproj
  have hS_symm : S_covᵀ = S_cov := hS.isHermitian
  have hrecon : Q * (Qᵀ * S_cov * Q) * Qᵀ = S_cov := by
    have hSQQt : S_cov * (Q * Qᵀ) = S_cov := by
      calc S_cov * (Q * Qᵀ) = (Q * Qᵀ * S_cov)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hS_symm]
        _ = S_covᵀ := by rw [hQQtS]
        _ = S_cov := hS_symm
    calc Q * (Qᵀ * S_cov * Q) * Qᵀ = (Q * Qᵀ * S_cov) * (Q * Qᵀ) := by simp [Matrix.mul_assoc]
      _ = S_cov * (Q * Qᵀ) := by rw [hQQtS]
      _ = S_cov := hSQQt
  have hpsd : (Qᵀ * S_cov * Q).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.conjTranspose_mul_mul_same Q
  have hpd : (Qᵀ * S_cov * Q).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hpsd.isHermitian, fun z hz ↦ ?_⟩
    have hnn : 0 ≤ star z ⬝ᵥ (Qᵀ * S_cov * Q) *ᵥ z :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 z
    rcases lt_or_eq_of_le hnn with hlt | heq
    · exact hlt
    · exfalso; apply hz
      let w : Fin d → ℝ := Q *ᵥ z
      have hw_dot : w ⬝ᵥ (S_cov *ᵥ w) = 0 := by
        have h1 : star z ⬝ᵥ (Qᵀ * S_cov * Q) *ᵥ z = w ⬝ᵥ (S_cov *ᵥ w) := by
          simp only [star_trivial, w, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        linarith
      let R := S_cov.covSqrt
      have hR_sq : R * R = S_cov := hS.covSqrt_mul_self
      have hR_symm : Rᵀ = R := (isSymm_covSqrt S_cov).eq
      have hRw_dot : (R *ᵥ w) ⬝ᵥ (R *ᵥ w) = 0 := by
        have h1 : (R *ᵥ w) ⬝ᵥ (R *ᵥ w) = w ⬝ᵥ (S_cov *ᵥ w) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hR_symm,
            Matrix.mulVec_mulVec, hR_sq, dotProduct_comm]
        linarith
      have hRw_zero : R *ᵥ w = 0 := by
        ext a
        have hsum : ∑ i : Fin d, (R *ᵥ w) i ^ 2 = 0 := by simpa [dotProduct, sq] using hRw_dot
        exact sq_eq_zero_iff.mp (le_antisymm ((Finset.single_le_sum (fun i _ ↦ sq_nonneg _)
          (Finset.mem_univ a)).trans_eq hsum) (sq_nonneg _))
      have hSw_zero : S_cov *ᵥ w = 0 := by
        rw [← hR_sq, ← Matrix.mulVec_mulVec, hRw_zero, Matrix.mulVec_zero]
      have hw_mem : WithLp.toLp 2 w ∈ LinearMap.range S_cov.toEuclideanLin := by
        rw [← hdir]; exact subspaceBasisMatrix_toEuclideanLin_mem A (WithLp.toLp 2 z)
      rcases hw_mem with ⟨u, hu⟩
      have hu_eq : S_cov *ᵥ u.ofLp = w := congrArg WithLp.ofLp hu
      have hw_sq : w ⬝ᵥ w = 0 := by
        calc w ⬝ᵥ w = (S_cov *ᵥ u.ofLp) ⬝ᵥ w := by rw [hu_eq]
          _ = u.ofLp ⬝ᵥ (S_covᵀ *ᵥ w) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              dotProduct_comm]
          _ = u.ofLp ⬝ᵥ (S_cov *ᵥ w) := by rw [hS_symm]
          _ = 0 := by rw [hSw_zero, dotProduct_zero]
      have hw_zero : w = 0 := by
        ext a
        have hsum : ∑ i : Fin d, w i ^ 2 = 0 := by simpa [dotProduct, sq] using hw_sq
        exact sq_eq_zero_iff.mp (le_antisymm ((Finset.single_le_sum (fun i _ ↦ sq_nonneg _)
          (Finset.mem_univ a)).trans_eq hsum) (sq_nonneg _))
      calc z = (1 : Matrix _ _ ℝ) *ᵥ z := (Matrix.one_mulVec z).symm
        _ = (Qᵀ * Q) *ᵥ z := by rw [hQtQ]
        _ = Qᵀ *ᵥ w := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hw_zero, Matrix.mulVec_zero]
  exact ⟨hpd, hrecon⟩

/-- Pushforward of `multivariateGaussian μ S_cov` under `projectToSubspace` onto the range
affine subspace. -/
theorem map_projectToSubspace_multivariateGaussian {d : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} (hS : S_cov.PosSemidef) :
    let A := AffineSubspace.mk' μ (LinearMap.range S_cov.toEuclideanLin)
    let Q := subspaceBasisMatrix A
    (multivariateGaussian μ S_cov).map (projectToSubspace A) =
      multivariateGaussian (projectToSubspace A μ) (Qᵀ * S_cov * Q) := by
  intro A Q
  have hfun : projectToSubspace A = fun x ↦ Qᵀ.toEuclideanLin x + (- Qᵀ.toEuclideanLin
      (subspaceBasepoint A)) := by
    ext x a; simp [projectToSubspace_def, sub_eq_add_neg, Q]
  rw [hfun, map_affine_multivariateGaussian μ hS Qᵀ (- Qᵀ.toEuclideanLin (subspaceBasepoint A)),
    Matrix.transpose_transpose]

/-- Pushforward of the reduced Gaussian `multivariateGaussian (projectToSubspace A μ)
(Qᵀ * S_cov * Q)` under `embedFromSubspace A` recovers `multivariateGaussian μ S_cov`. -/
theorem map_embedFromSubspace_multivariateGaussian {d : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} (hS : S_cov.PosSemidef) :
    let A := AffineSubspace.mk' μ (LinearMap.range S_cov.toEuclideanLin)
    let Q := subspaceBasisMatrix A
    (multivariateGaussian (projectToSubspace A μ) (Qᵀ * S_cov * Q)).map (embedFromSubspace A) =
      multivariateGaussian μ S_cov := by
  intro A Q
  have hproj := proj_cov_posDef (μ := μ) hS
  have hfun : embedFromSubspace A = fun z ↦ Q.toEuclideanLin z + subspaceBasepoint A := by
    funext z; exact embedFromSubspace_def A z
  rw [hfun, map_affine_multivariateGaussian _ hproj.1.posSemidef Q (subspaceBasepoint A),
    hproj.2, ← embedFromSubspace_def,
    embedFromSubspace_projectToSubspace (AffineSubspace.self_mem_mk' _ _)]

end SubspaceProjectionAlgebra

/-! ### 4. Almost-Sure Exact Subspace Recovery for Gaussian Blocks -/

section AlmostSureSubspaceRecovery

private def gramMatrix {k r : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin r)) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦ ⟪v i, v j⟫

private lemma linearIndependent_iff_gramMatrix_det_ne_zero {k r : ℕ}
    (v : Fin k → EuclideanSpace ℝ (Fin r)) :
    LinearIndependent ℝ v ↔ (gramMatrix v).det ≠ 0 := by
  let V : Matrix (Fin r) (Fin k) ℝ := Matrix.of fun a j ↦ (v j).ofLp a
  have hG : gramMatrix v = Vᵀ * V := by
    ext i j
    simp only [gramMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, V]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hmul_zero : ∀ c : Fin k → ℝ,
      (gramMatrix v) *ᵥ c = 0 ↔ ∑ j : Fin k, c j • v j = 0 := fun c ↦ by
    constructor
    · intro hc
      have hdot : (V *ᵥ c) ⬝ᵥ (V *ᵥ c) = 0 := by
        have h1 : c ⬝ᵥ ((Vᵀ * V) *ᵥ c) = (V *ᵥ c) ⬝ᵥ (V *ᵥ c) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [← h1, ← hG, hc, dotProduct_zero]
      ext a
      have hsum : ∑ b : Fin r, (V *ᵥ c) b ^ 2 = 0 := by simpa [dotProduct, sq] using hdot
      have hsq : (V *ᵥ c) a ^ 2 = 0 :=
        le_antisymm ((Finset.single_le_sum (fun b _ ↦ sq_nonneg ((V *ᵥ c) b))
          (Finset.mem_univ a)).trans_eq hsum) (sq_nonneg _)
      have ha : (V *ᵥ c) a = 0 := sq_eq_zero_iff.mp hsq
      simpa [V, Matrix.mulVec, dotProduct, mul_comm] using ha
    · intro hsum
      have hVc : V *ᵥ c = 0 := by
        ext a
        have ha := congrArg (fun x : EuclideanSpace ℝ (Fin r) ↦ x.ofLp a) hsum
        simpa [V, Matrix.mulVec, dotProduct, mul_comm] using ha
      rw [hG, ← Matrix.mulVec_mulVec, hVc, Matrix.mulVec_zero]
  rw [Fintype.linearIndependent_iff, ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
  push Not
  constructor
  · intro hli c hc0 hgc
    exact hc0 (funext fun j ↦ hli c ((hmul_zero c).mp hgc) j)
  · intro hdet c hsum j
    by_contra hcj
    exact hdet c (fun hc0 ↦ hcj (congrFun hc0 j)) ((hmul_zero c).mpr hsum)

private lemma isOpen_linearIndependent_diffs {r k : ℕ} (hk : k ≤ r) :
    IsOpen {Z : Fin (r + 1) → EuclideanSpace ℝ (Fin r) |
      LinearIndependent ℝ (fun j : Fin k ↦ Z ⟨j.1 + 1, by omega⟩ - Z 0)} := by
  have hset : {Z : Fin (r + 1) → EuclideanSpace ℝ (Fin r) |
      LinearIndependent ℝ (fun j : Fin k ↦ Z ⟨j.1 + 1, by omega⟩ - Z 0)} =
      (fun Z ↦ (gramMatrix fun j : Fin k ↦ Z ⟨j.1 + 1, by omega⟩ - Z 0).det) ⁻¹' {0}ᶜ := by
    ext Z; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
    exact linearIndependent_iff_gramMatrix_det_ne_zero _
  rw [hset]
  refine isOpen_compl_singleton.preimage (Continuous.matrix_det ?_)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  change Continuous fun Z : Fin (r + 1) → EuclideanSpace ℝ (Fin r) ↦
    ⟪Z ⟨i.1 + 1, by omega⟩ - Z 0, Z ⟨j.1 + 1, by omega⟩ - Z 0⟫
  exact ((continuous_apply (⟨i.1 + 1, by omega⟩ : Fin (r + 1))).sub (continuous_apply 0)).inner
    ((continuous_apply (⟨j.1 + 1, by omega⟩ : Fin (r + 1))).sub (continuous_apply 0))

private lemma linearIndependent_succ_iff {r k : ℕ} (hk : k < r)
    (Z : Fin (r + 1) → EuclideanSpace ℝ (Fin r))
    (hli : LinearIndependent ℝ (fun j : Fin k ↦ Z ⟨j.1 + 1, by omega⟩ - Z 0)) :
    LinearIndependent ℝ (fun j : Fin (k + 1) ↦ Z ⟨j.1 + 1, by omega⟩ - Z 0) ↔
      Z ⟨k + 1, by omega⟩ ∉
        AffineSubspace.mk' (Z 0)
          (Submodule.span ℝ (Set.range fun j : Fin k ↦ Z ⟨j.1 + 1, by omega⟩ - Z 0)) := by
  let v : Fin k → EuclideanSpace ℝ (Fin r) := fun j ↦ Z ⟨j.1 + 1, by omega⟩ - Z 0
  let w : EuclideanSpace ℝ (Fin r) := Z ⟨k + 1, by omega⟩ - Z 0
  have hmem_iff : Z ⟨k + 1, by omega⟩ ∈
      AffineSubspace.mk' (Z 0) (Submodule.span ℝ (Set.range v)) ↔
      w ∈ Submodule.span ℝ (Set.range v) := by
    rw [AffineSubspace.mem_mk', vsub_eq_sub]
  rw [hmem_iff]
  constructor
  · intro hli' hw
    rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw with ⟨c, hc⟩
    let c' : Fin (k + 1) → ℝ := Fin.snoc c (-1)
    have hsum : ∑ j : Fin (k + 1), c' j • (Z ⟨j.1 + 1, by omega⟩ - Z 0) = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [c', Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, neg_one_smul]
      change (∑ i : Fin k, c i • v i) + -w = 0
      rw [hc, add_neg_cancel]
    have hlast := (Fintype.linearIndependent_iff.mp hli') c' hsum (Fin.last k)
    simp [c'] at hlast
  · intro hnot
    rw [Fintype.linearIndependent_iff]
    intro c hsum j
    have hsplit : (∑ i : Fin k, c i.castSucc • v i) + c (Fin.last k) • w = 0 := by
      simpa [Fin.sum_univ_castSucc, v, w] using hsum
    have hlast : c (Fin.last k) = 0 := by
      by_contra hne
      apply hnot
      have hw_eq : w = ∑ i : Fin k, (-(c (Fin.last k))⁻¹ * c i.castSucc) • v i := by
        have h1 : c (Fin.last k) • w = -(∑ i : Fin k, c i.castSucc • v i) :=
          eq_neg_of_add_eq_zero_right hsplit
        calc w = (c (Fin.last k))⁻¹ • (c (Fin.last k) • w) := by
              rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (c (Fin.last k))⁻¹ • -(∑ i : Fin k, c i.castSucc • v i) := by rw [h1]
          _ = ∑ i : Fin k, (-(c (Fin.last k))⁻¹ * c i.castSucc) • v i := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [smul_smul, neg_mul, neg_smul]
      rw [hw_eq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨i, rfl⟩)
    rw [hlast, zero_smul, add_zero] at hsplit
    refine Fin.lastCases hlast (fun i ↦ Fintype.linearIndependent_iff.mp hli
      (fun l ↦ c l.castSucc) hsplit i) j

private lemma ae_affineSpan_eq_top_posDef {r : ℕ} {μ_r : EuclideanSpace ℝ (Fin r)}
    {S_r : Matrix (Fin r) (Fin r) ℝ} (hS : S_r.PosDef) :
    ∀ᵐ Z ∂gaussianDatasetMeasure (r + 1) r μ_r S_r,
      affineSpan ℝ (Set.range Z) = ⊤ := by
  let ν := multivariateGaussian μ_r S_r
  have hν_ac : ν ≪ volume := by
    rw [show ν = volume.withDensity (multivariateGaussianPDF μ_r S_r) from
      multivariateGaussian_eq_withDensity hS μ_r]
    exact withDensity_absolutelyContinuous _ _
  have hli_all : ∀ k : ℕ, (hk : k ≤ r) →
      ∀ᵐ Z ∂gaussianDatasetMeasure (r + 1) r μ_r S_r,
        LinearIndependent ℝ (fun j : Fin k ↦ Z ⟨j.1 + 1, by omega⟩ - Z 0) := by
    intro k
    induction k with
    | zero =>
      intro _; filter_upwards with Z; exact linearIndependent_empty_type
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      let i_next : Fin (r + 1) := ⟨k + 1, by omega⟩
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) ↦ EuclideanSpace ℝ (Fin r))
        i_next
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) ↦ ν) i_next
      let Bad : Set (Fin (r + 1) → EuclideanSpace ℝ (Fin r)) :=
        {Z | LinearIndependent ℝ (fun j : Fin k ↦ Z ⟨j.1 + 1, by omega⟩ - Z 0) ∧
          ¬ LinearIndependent ℝ (fun j : Fin (k + 1) ↦ Z ⟨j.1 + 1, by omega⟩ - Z 0)}
      have hBad_meas : MeasurableSet Bad :=
        (isOpen_linearIndependent_diffs (Nat.le_of_succ_le hk)).measurableSet.inter
          (isOpen_linearIndependent_diffs hk).measurableSet.compl
      let Bad' : Set (EuclideanSpace ℝ (Fin r) × (Fin r → EuclideanSpace ℝ (Fin r))) :=
        e.symm ⁻¹' Bad
      have hBad'_meas : MeasurableSet Bad' := hBad_meas.preimage e.symm.measurable
      have hBad_zero : gaussianDatasetMeasure (r + 1) r μ_r S_r Bad = 0 := by
        rw [gaussianDatasetMeasure_def]
        have hpre : (Measure.pi fun _ : Fin (r + 1) ↦ ν) Bad =
            (ν.prod (Measure.pi fun _ : Fin r ↦ ν)) Bad' :=
          ((hmp.symm e).measure_preimage hBad_meas.nullMeasurableSet).symm
        rw [hpre, Measure.prod_apply_symm hBad'_meas]
        refine lintegral_eq_zero_iff' (measurable_measure_prodMk_right hBad'_meas).aemeasurable
          |>.mpr (Filter.Eventually.of_forall fun Z' ↦ ?_)
        let ins : EuclideanSpace ℝ (Fin r) → Fin (r + 1) → EuclideanSpace ℝ (Fin r) :=
          fun x ↦ e.symm (x, Z')
        have hins_same : ∀ x, ins x i_next = x := fun x ↦
          Fin.insertNth_apply_same (α := fun _ ↦ EuclideanSpace ℝ (Fin r)) i_next x Z'
        have hins_ne : ∀ (x : EuclideanSpace ℝ (Fin r)) (t : Fin (r + 1)), t ≠ i_next →
            ins x t = ins 0 t := fun x t hne ↦ by
          rcases Fin.exists_succAbove_eq hne with ⟨j', rfl⟩
          change Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin r)) i_next x Z'
              (i_next.succAbove j') =
            Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin r)) i_next 0 Z'
              (i_next.succAbove j')
          rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        let z0 : EuclideanSpace ℝ (Fin r) := ins 0 0
        let v : Fin k → EuclideanSpace ℝ (Fin r) := fun j ↦ ins 0 ⟨j.1 + 1, by omega⟩ - z0
        have hcoord0 : ∀ x, ins x 0 = z0 := fun x ↦
          hins_ne x 0 (Fin.ne_of_val_ne (by dsimp [i_next]; omega))
        have hcoord_j : ∀ (x : EuclideanSpace ℝ (Fin r)) (j : Fin k),
            ins x ⟨j.1 + 1, by omega⟩ = ins 0 ⟨j.1 + 1, by omega⟩ := fun x j ↦
          hins_ne x ⟨j.1 + 1, by omega⟩ (Fin.ne_of_val_ne (by dsimp [i_next]; omega))
        by_cases hli : LinearIndependent ℝ v
        · have hsub : (Prod.mk · Z') ⁻¹' Bad' ⊆
              (AffineSubspace.mk' z0 (Submodule.span ℝ (Set.range v)) :
                Set (EuclideanSpace ℝ (Fin r))) := by
            intro x hx
            have hx' : ¬ LinearIndependent ℝ (fun j : Fin (k + 1) ↦
                ins x ⟨j.1 + 1, by omega⟩ - ins x 0) := hx.2
            have hli_x : LinearIndependent ℝ (fun j : Fin k ↦
                ins x ⟨j.1 + 1, by omega⟩ - ins x 0) := by
              simpa only [hcoord0, hcoord_j] using hli
            have hiff := linearIndependent_succ_iff (by omega : k < r) (ins x) hli_x
            have hmem : ins x i_next ∈
                AffineSubspace.mk' (ins x 0) (Submodule.span ℝ (Set.range fun j : Fin k ↦
                  ins x ⟨j.1 + 1, by omega⟩ - ins x 0)) := by
              by_contra hnm; exact hx' (hiff.mpr hnm)
            simp only [hins_same, hcoord0, hcoord_j] at hmem
            exact SetLike.mem_coe.mpr hmem
          have hne_top : AffineSubspace.mk' z0 (Submodule.span ℝ (Set.range v)) ≠ ⊤ := by
            intro htop
            have hdir := congrArg AffineSubspace.direction htop
            rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at hdir
            have hrank := congrArg
              (fun W : Submodule ℝ (EuclideanSpace ℝ (Fin r)) ↦ Module.finrank ℝ W) hdir
            rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_top,
              finrank_euclideanSpace_fin] at hrank; omega
          exact measure_mono_null hsub (hν_ac (Measure.addHaar_affineSubspace volume _ hne_top))
        · have hemp : (Prod.mk · Z') ⁻¹' Bad' = ∅ := by
            ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
            intro hx
            have hx1 : LinearIndependent ℝ (fun j : Fin k ↦
                ins x ⟨j.1 + 1, by omega⟩ - ins x 0) := hx.1
            simp only [hcoord0, hcoord_j] at hx1; exact hli hx1
          change ν ((Prod.mk · Z') ⁻¹' Bad') = 0; rw [hemp, measure_empty]
      have hnotBad : ∀ᵐ Z ∂gaussianDatasetMeasure (r + 1) r μ_r S_r, Z ∉ Bad :=
        compl_mem_ae_iff.mpr (by simpa [compl_compl] using hBad_zero)
      filter_upwards [hprev, hnotBad] with Z hZ1 hZ2
      by_contra hno; exact hZ2 ⟨hZ1, hno⟩
  filter_upwards [hli_all r le_rfl] with Z hli
  have hspan_top : Submodule.span ℝ (Set.range fun j : Fin r ↦ Z ⟨j.1 + 1, by omega⟩ - Z 0) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin])
  have hdir_top : (affineSpan ℝ (Set.range Z)).direction = ⊤ := by
    rw [eq_top_iff, ← hspan_top, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (Set.mem_range_self _) (Set.mem_range_self _)
  ext x; simp only [AffineSubspace.mem_top, iff_true]
  have hx : x -ᵥ Z 0 ∈ (affineSpan ℝ (Set.range Z)).direction := hdir_top.symm ▸ Submodule.mem_top
  simpa using AffineSubspace.vadd_mem_of_mem_direction hx
    (subset_affineSpan ℝ _ (Set.mem_range_self 0))

/-- Measurability of `projectToSubspace A`. -/
theorem measurable_projectToSubspace {d : ℕ}
    (A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    Measurable (projectToSubspace A) := by
  have h : projectToSubspace A = fun x ↦ (subspaceBasisMatrix A)ᵀ.toEuclideanLin
      (x - subspaceBasepoint A) := funext (projectToSubspace_def A)
  rw [h]
  exact ((subspaceBasisMatrix A)ᵀ.toEuclideanLin).continuous_of_finiteDimensional.measurable.comp
    (measurable_id.sub measurable_const)

private lemma ae_singleBlock_affineSpan_eq {d : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} (hS : S_cov.PosSemidef) :
    ∀ᵐ X ∂gaussianDatasetMeasure (d + 1) d μ S_cov,
      affineSpan ℝ (Set.range X) = AffineSubspace.mk' μ (LinearMap.range S_cov.toEuclideanLin) := by
  let A := AffineSubspace.mk' μ (LinearMap.range S_cov.toEuclideanLin)
  let r := subspaceRank A
  have hr_le : r ≤ d := by
    dsimp [r]; rw [subspaceRank_def]
    simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le A.direction
  have hproj := proj_cov_posDef (μ := μ) hS
  let μ_r := projectToSubspace A μ
  let S_r := (subspaceBasisMatrix A)ᵀ * S_cov * subspaceBasisMatrix A
  have hmem_all : ∀ᵐ X ∂gaussianDatasetMeasure (d + 1) d μ S_cov,
      ∀ t : Fin (d + 1), X t ∈ (A : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [ae_all_iff]; intro t; rw [gaussianDatasetMeasure_def]
    exact (measurePreserving_eval (fun _ : Fin (d + 1) ↦ multivariateGaussian μ S_cov)
      t).quasiMeasurePreserving.ae (ae_mem_affineRange_multivariateGaussian hS μ)
  have hp_meas := measurable_projectToSubspace A
  let π_proj : (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) →
      (Fin (r + 1) → EuclideanSpace ℝ (Fin r)) := fun X i ↦
    projectToSubspace A (X ⟨i.1, by omega⟩)
  have hπ_meas : Measurable π_proj :=
    measurable_pi_iff.mpr fun i ↦ hp_meas.comp (measurable_pi_apply (⟨i.1, by omega⟩ : Fin (d + 1)))
  have hπ_map : (gaussianDatasetMeasure (d + 1) d μ S_cov).map π_proj =
      gaussianDatasetMeasure (r + 1) r μ_r S_r := by
    let f : Fin (r + 1) ↪ Fin (d + 1) :=
      ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have h1 : (gaussianDatasetMeasure (d + 1) d μ S_cov).map (fun X i ↦ X (f i)) =
        gaussianDatasetMeasure (r + 1) d μ S_cov := by
      rw [gaussianDatasetMeasure_def, gaussianDatasetMeasure_def]
      exact (TauCeti.measurePreserving_pi_comp_embedding
        (fun _ : Fin (d + 1) ↦ multivariateGaussian μ S_cov) f).map_eq
    have hg : Measurable (fun Y : Fin (r + 1) → EuclideanSpace ℝ (Fin d) ↦
        fun i ↦ projectToSubspace A (Y i)) :=
      measurable_pi_iff.mpr fun i ↦ hp_meas.comp (measurable_pi_apply i)
    have hf : Measurable (fun X : Fin (d + 1) → EuclideanSpace ℝ (Fin d) ↦ fun i ↦ X (f i)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (f i)
    have hcomp : π_proj = (fun Y i ↦ projectToSubspace A (Y i)) ∘ (fun X i ↦ X (f i)) := rfl
    rw [hcomp, ← Measure.map_map hg hf, h1, gaussianDatasetMeasure_def, gaussianDatasetMeasure_def,
      Measure.pi_map_pi fun _ ↦ hp_meas.aemeasurable]
    congr 1; funext _; exact map_projectToSubspace_multivariateGaussian hS
  have htop : ∀ᵐ X ∂gaussianDatasetMeasure (d + 1) d μ S_cov,
      affineSpan ℝ (Set.range (π_proj X)) = ⊤ :=
    (⟨hπ_meas.aemeasurable, by rw [hπ_map]⟩ : QuasiMeasurePreserving π_proj _ _).ae
      (ae_affineSpan_eq_top_posDef hproj.1)
  filter_upwards [hmem_all, htop] with X hX_mem hX_top
  apply le_antisymm
  · rw [affineSpan_le]; rintro _ ⟨t, rfl⟩; exact hX_mem t
  · intro y hy
    let emb : EuclideanSpace ℝ (Fin r) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) :=
      { toFun := embedFromSubspace A, linear := (subspaceBasisMatrix A).toEuclideanLin,
        map_vadd' := fun p v ↦ by simp only [embedFromSubspace_def, vadd_eq_add, map_add]; abel }
    have himg : emb (projectToSubspace A y) ∈ (affineSpan ℝ (Set.range (π_proj X))).map emb :=
      AffineSubspace.mem_map_of_mem emb (by rw [hX_top]; trivial)
    rw [AffineSubspace.map_span,
      show emb (projectToSubspace A y) = y from embedFromSubspace_projectToSubspace hy] at himg
    refine affineSpan_mono ℝ ?_ himg
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨⟨i.1, by omega⟩, (embedFromSubspace_projectToSubspace (hX_mem ⟨i.1, by omega⟩)).symm⟩

private lemma ae_allBlocks_affineSpan_eq {m d : ℕ} {μ : EuclideanSpace ℝ (Fin d)}
    {S_cov : Matrix (Fin d) (Fin d) ℝ} (hS : S_cov.PosSemidef) :
    ∀ᵐ X₀ ∂gaussianDatasetMeasure (m * (d + 1)) d μ S_cov,
      ∀ j : Fin m, blockAffineSubspace X₀ j =
        AffineSubspace.mk' μ (LinearMap.range S_cov.toEuclideanLin) := by
  rw [ae_all_iff]; intro j
  let f : Fin (d + 1) ↪ Fin (m * (d + 1)) :=
    ⟨fun t ↦ ⟨j.1 * (d + 1) + t.1, by have := j.2; have := t.2; nlinarith⟩,
      fun t₁ t₂ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
  rw [gaussianDatasetMeasure_def]
  exact (TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin (m * (d + 1)) ↦ multivariateGaussian μ S_cov) f).quasiMeasurePreserving.ae (by
      simpa [gaussianDatasetMeasure_def, blockAffineSubspace_def, f] using
        ae_singleBlock_affineSpan_eq (μ := μ) hS)

/-- **Private Subspace-Finder Guarantee (Remark 4.2 preprocessing)**: using
$n_0 = \mathrm{subspaceFinderSamples}(d, \varepsilon, \delta) \le 11 (d + 1)
\frac{\log(1/\delta)}{\varepsilon}$ samples, the sensitivity-1 PTR gate is $(\varepsilon,
\delta)$-DP, halts deterministically at score $\ge k_0$, agrees identically on adjacent passing
datasets, and recovers the exact affine support $\mu + \mathrm{range}(\Sigma)$ with score $0$
almost surely on i.i.d. draws from $\mathcal{N}(\mu, \Sigma)$ for every $\Sigma \succeq 0$. -/
theorem subspaceFinder_dp_and_exact_recovery {d : ℕ} {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ0 : 0 < δ) (hδε : δ ≤ ε / 10) :
    let k₀ := subspaceFinderK ε δ
    let m := subspaceFinderNumBlocks ε δ
    let n₀ := subspaceFinderSamples d ε δ
    0 < m ∧
      (n₀ : ℝ) ≤ 11 * ((d : ℝ) + 1) * (Real.log (1 / δ) / ε) ∧
      IsDifferentiallyPrivate
        (fun X₀ : Fin n₀ → EuclideanSpace ℝ (Fin d) ↦
          bhsPTRGate 1 ε δ (subspaceDisagreementScore X₀ : ℝ)) ε δ ∧
      (∀ X₀ : Fin n₀ → EuclideanSpace ℝ (Fin d),
        k₀ ≤ subspaceDisagreementScore X₀ →
          bhsPTRGate 1 ε δ (subspaceDisagreementScore X₀ : ℝ) = Measure.dirac none) ∧
      (∀ X₀ X₀' : Fin n₀ → EuclideanSpace ℝ (Fin d),
        AdjacentDatasets X₀ X₀' →
        subspaceDisagreementScore X₀ < k₀ → subspaceDisagreementScore X₀' < k₀ →
          modalAffineSubspace X₀ = modalAffineSubspace X₀') ∧
      (∀ (μ : EuclideanSpace ℝ (Fin d)) (S_cov : Matrix (Fin d) (Fin d) ℝ),
        S_cov.PosSemidef →
        ∀ᵐ X₀ ∂gaussianDatasetMeasure n₀ d μ S_cov,
          subspaceDisagreementScore X₀ = 0 ∧
            modalAffineSubspace X₀ =
              AffineSubspace.mk' μ (LinearMap.range S_cov.toEuclideanLin)) := by
  intro k₀ m n₀
  have hm_pos : 0 < m := by dsimp [m]; rw [subspaceFinderNumBlocks_def]; omega
  have hlog2 : 2 ≤ Real.log (1 / δ) := (log_one_div_bounds_of_le_tenth hδ0 (by linarith)).1
  have hT2 : 2 ≤ Real.log (1 / δ) / ε := (le_div_iff₀ hε0).mpr (by nlinarith)
  have hm_ub : (m : ℝ) ≤ 11 * (Real.log (1 / δ) / ε) := by
    have hk_lt : (k₀ : ℝ) < 2 * Real.log (1 / δ) / ε + 5 := by
      dsimp [k₀]; rw [subspaceFinderK_def]; push_cast
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * Real.log (1 / δ) / ε by positivity)]
    have hm_eq : (m : ℝ) = 2 * (k₀ : ℝ) + 2 := by
      dsimp [m]; rw [subspaceFinderNumBlocks_def]; push_cast; ring
    have hmul : 2 * Real.log (1 / δ) / ε = 2 * (Real.log (1 / δ) / ε) := by ring
    linarith
  have hn₀_ub : (n₀ : ℝ) ≤ 11 * ((d : ℝ) + 1) * (Real.log (1 / δ) / ε) := by
    rw [show (n₀ : ℝ) = (m : ℝ) * ((d : ℝ) + 1) by
      dsimp [n₀]; rw [subspaceFinderSamples_def]; push_cast; ring]
    calc (m : ℝ) * ((d : ℝ) + 1)
      _ ≤ (11 * (Real.log (1 / δ) / ε)) * ((d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right hm_ub (by positivity)
      _ = 11 * ((d : ℝ) + 1) * (Real.log (1 / δ) / ε) := by ring
  refine ⟨hm_pos, hn₀_ub, isDifferentiallyPrivate_bhsPTRGate zero_lt_one hε0 hδ0
      fun _ _ hAdj ↦ subspaceDisagreementScore_sensitivity hAdj, ?_, ?_, ?_⟩
  · intro X₀ hge
    have hk_le : 2 * Real.log (1 / δ) / ε + 4 ≤ (k₀ : ℝ) := by
      dsimp [k₀]; rw [subspaceFinderK_def]; push_cast
      linarith [Nat.le_ceil (2 * Real.log (1 / δ) / ε)]
    rw [bhsPTRGate_def, (bhs_ptr_sensitivity_one.{0} hε0 hε1 hδ0 hδε).2.2 _
      (hk_le.trans (Nat.cast_le.mpr hge))]
    exact Measure.map_dirac' (measurable_of_finite _) PTRStatus.fail
  · intro X₀ X₀' hAdj h1 h2
    exact modalAffineSubspace_eq_of_adjacent_of_score_lt
      (by rw [subspaceFinderNumBlocks_def]) hAdj h1 h2
  · intro μ S_cov hS
    filter_upwards [ae_allBlocks_affineSpan_eq (m := m) (μ := μ) hS] with X₀ hX₀
    exact modalAffineSubspace_eq_of_forall_eq hm_pos hX₀

end AlmostSureSubspaceRecovery

end Papers.arxiv_2503_01766
end
