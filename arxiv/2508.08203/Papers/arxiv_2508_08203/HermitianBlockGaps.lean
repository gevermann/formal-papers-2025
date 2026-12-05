module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Kwong Li, Ren-Cang Li, "A Note on
   Eigenvalues of Perturbed Hermitian Matrices", arXiv:2508.08203,
   https://arxiv.org/abs/2508.08203, DOI: https://doi.org/10.1016/j.laa.2004.08.026. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BlockPerturbation
public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Gaps and Quadratic Bounds for Block Hermitian Matrices (`arXiv:2508.08203v1`)

Paper-specific setup and spectral-gap API for block-partitioned Hermitian matrices
$$A = \begin{pmatrix} H_1 & E^* \\ E & H_2 \end{pmatrix} \qquad\text{and}\qquad
\widetilde{A} = \begin{pmatrix} H_1 & 0 \\ 0 & H_2 \end{pmatrix}$$
over an `RCLike` scalar field (`ℝ` or `ℂ`), building on `Matrix.IsHermitian.blockEigenGap` and
`Matrix.liLiBound` from `PaperLib.Analysis.Matrix.BlockPerturbation`.

## Main declarations

* `Papers.arxiv_2508_08203.fromBlocks_conjTranspose_mul_fromBlocks_mul`,
  `Papers.arxiv_2508_08203.fromBlocks_mem_unitaryGroup`,
  `Papers.arxiv_2508_08203.l2_opNorm_conjTranspose_unitary_mul_mul_unitary`,
  `Papers.arxiv_2508_08203.l2_opNorm_submatrix_le`: unitary block conjugation and submatrix
  `ℓ²` operator-norm monotonicity.
* `Papers.arxiv_2508_08203.eigenvalues₀_conj_unitary`,
  `Papers.arxiv_2508_08203.eigenvalues₀_submatrix_equiv`,
  `Papers.arxiv_2508_08203.map_eigenvalues₀_eq_map_eigenvalues`,
  `Papers.arxiv_2508_08203.map_eigenvalues_fromBlocks_zero`,
  `Papers.arxiv_2508_08203.map_eigenvalues₀_fromBlocks_zero`,
  `Papers.arxiv_2508_08203.blockEigenvalues_mem_union`: spectral invariance and block-diagonal
  eigenvalue multisets.
* `Papers.arxiv_2508_08203.spectralDist`,
  `Papers.arxiv_2508_08203.spectralDist_eq_infDist_spectrum`,
  `Papers.arxiv_2508_08203.blockEigenGap_eq_ite_spectralDist`,
  `Papers.arxiv_2508_08203.blockEigenGap_eq_spectralDist_right`,
  `Papers.arxiv_2508_08203.blockEigenGap_eq_spectralDist_left`,
  `Papers.arxiv_2508_08203.spectralMinGap`,
  `Papers.arxiv_2508_08203.spectralMinGap_eq_inf_blockEigenGap`: spectral distance, piecewise
  per-eigenvalue gap characterization, and global spectral gap `η`.
* `Papers.arxiv_2508_08203.liLiBound_le_sq_div`,
  `Papers.arxiv_2508_08203.liLiBound_lt_sq_div`,
  `Papers.arxiv_2508_08203.tendsto_liLiBound_zero_right`: classical `‖E‖² / η` comparison and
  `η → 0⁺` limit of `Matrix.liLiBound`.
* `Papers.arxiv_2508_08203.list_ofFn_eigenvalues₀_eq`,
  `Papers.arxiv_2508_08203.eigenvalues₀_getElem_eq_of_list`: characteristic-polynomial root
  helpers for concrete Hermitian spectrum calculations.

## Source correspondence

* `lili4arXiv.tex` (`arXiv:2508.08203v1`, Sections 1 and 2):
  * Lines 161–169 (`\label{bd:classical-2}` and global gap `η`): `spectralMinGap`,
    `liLiBound_le_sq_div`, `liLiBound_lt_sq_div`.
  * Lines 177–180 (`η → 0⁺` asymptotic): `tendsto_liLiBound_zero_right`.
  * `\label{eq:eta-i}`: `blockEigenGap_eq_ite_spectralDist`,
    `blockEigenGap_eq_spectralDist_right`, `blockEigenGap_eq_spectralDist_left`.
  * `\label{eq:mineta-i}`: `spectralMinGap`, `spectralMinGap_eq_inf_blockEigenGap`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_08203

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Block Unitary Conjugation and Submatrix Operator Norms -/

section BlockSetup

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ]

/-- Two-sided unitary block conjugation of a block Hermitian matrix. -/
theorem fromBlocks_conjTranspose_mul_fromBlocks_mul
    (U : Matrix ι ι 𝕜) (V : Matrix κ κ 𝕜)
    (H₁ : Matrix ι ι 𝕜) (H₂ : Matrix κ κ 𝕜) (E : Matrix κ ι 𝕜) :
    (fromBlocks U (0 : Matrix ι κ 𝕜) (0 : Matrix κ ι 𝕜) V)ᴴ *
        fromBlocks H₁ Eᴴ E H₂ *
        fromBlocks U (0 : Matrix ι κ 𝕜) (0 : Matrix κ ι 𝕜) V =
      fromBlocks (Uᴴ * H₁ * U) (Vᴴ * E * U)ᴴ (Vᴴ * E * U) (Vᴴ * H₂ * V) := by
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

variable [DecidableEq ι] [DecidableEq κ]

/-- A block-diagonal matrix whose diagonal blocks are unitary is unitary. -/
theorem fromBlocks_mem_unitaryGroup
    {U : Matrix ι ι 𝕜} {V : Matrix κ κ 𝕜}
    (hU : U ∈ unitaryGroup ι 𝕜) (hV : V ∈ unitaryGroup κ 𝕜) :
    fromBlocks U (0 : Matrix ι κ 𝕜) (0 : Matrix κ ι 𝕜) V ∈ unitaryGroup (ι ⊕ κ) 𝕜 := by
  rw [mem_unitaryGroup_iff'] at hU hV ⊢
  rw [star_eq_conjTranspose] at hU hV ⊢
  simp only [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hU, hV, fromBlocks_one]

/-- Left and right multiplication by unitary matrices preserves the `ℓ²` operator norm of a
rectangular matrix. -/
theorem l2_opNorm_conjTranspose_unitary_mul_mul_unitary
    (U : unitaryGroup κ 𝕜) (V : unitaryGroup ι 𝕜) (E : Matrix κ ι 𝕜) :
    ‖(U : Matrix κ κ 𝕜)ᴴ * E * (V : Matrix ι ι 𝕜)‖ = ‖E‖ := by
  have hstar : (U : Matrix κ κ 𝕜)ᴴ = ((star U : unitaryGroup κ 𝕜) : Matrix κ κ 𝕜) := rfl
  rw [hstar, Matrix.l2_opNorm_mul_unitary, Matrix.l2_opNorm_unitary_mul]

omit [DecidableEq κ] in
/-- Restricting a rectangular matrix to an injective submatrix does not increase its `ℓ²`
operator norm. -/
theorem l2_opNorm_submatrix_le {ι' κ' : Type*} [Fintype ι'] [DecidableEq ι']
    [Fintype κ'] (E : Matrix κ ι 𝕜) (f : κ' ↪ κ) (g : ι' ↪ ι) :
    ‖E.submatrix f g‖ ≤ ‖E‖ := by
  classical
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg E) fun x ↦ ?_
  let y : EuclideanSpace 𝕜 ι := LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 g x
  have hy : ‖y‖ = ‖x‖ := LinearIsometry.norm_map _ x
  have hsq : ‖(toEuclideanLin.trans LinearMap.toContinuousLinearMap) (E.submatrix f g) x‖ ^ 2 ≤
      (‖E‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord (b' : κ') :
        ((toEuclideanLin.trans LinearMap.toContinuousLinearMap) (E.submatrix f g) x) b' =
          ((EuclideanSpace.equiv κ 𝕜).symm (E *ᵥ y.ofLp)) (f b') := by
      change ∑ j' : ι', E (f b') (g j') * x.ofLp j' = ∑ j : ι, E (f b') j * y.ofLp j
      exact (LinearIsometry.sum_mul_piLpExtendByZero g x (E (f b'))).symm
    calc ∑ b' : κ', ‖((toEuclideanLin.trans LinearMap.toContinuousLinearMap)
            (E.submatrix f g) x) b'‖ ^ 2
        = ∑ b' : κ', ‖((EuclideanSpace.equiv κ 𝕜).symm (E *ᵥ y.ofLp)) (f b')‖ ^ 2 := by
          simp_rw [hcoord]
      _ = ∑ b ∈ Finset.univ.image f,
            ‖((EuclideanSpace.equiv κ 𝕜).symm (E *ᵥ y.ofLp)) b‖ ^ 2 := by
          rw [Finset.sum_image (fun a _ b _ h ↦ f.injective h)]
      _ ≤ ∑ b : κ, ‖((EuclideanSpace.equiv κ 𝕜).symm (E *ᵥ y.ofLp)) b‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)
      _ = ‖(EuclideanSpace.equiv κ 𝕜).symm (E *ᵥ y.ofLp)‖ ^ 2 :=
          (EuclideanSpace.norm_sq_eq _).symm
      _ ≤ (‖E‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (E.l2_opNorm_mulVec y) 2
      _ = (‖E‖ * ‖x‖) ^ 2 := by rw [hy]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg E) (norm_nonneg x))).mp hsq

end BlockSetup

/-! ### 2. Eigenvalue Invariance and Block Multisets -/

section EigenvaluesAPI

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Unitary conjugation preserves the decreasing eigenvalue enumeration `eigenvalues₀`. -/
theorem eigenvalues₀_conj_unitary {B : Matrix ι ι 𝕜} (hB : B.IsHermitian)
    (U : unitaryGroup ι 𝕜)
    (hconj : ((U : Matrix ι ι 𝕜)ᴴ * B * (U : Matrix ι ι 𝕜)).IsHermitian) :
    hconj.eigenvalues₀ = hB.eigenvalues₀ := by
  have hU : (U : Matrix ι ι 𝕜)ᴴ * (U : Matrix ι ι 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.2
  funext i
  exact hB.eigenvalues₀_conjTranspose_mul_mul_of_unitary hU i

/-- Reindexing a Hermitian matrix along an equivalence `e : ι' ≃ ι` preserves its decreasing
eigenvalue enumeration up to `Fin.cast`. -/
theorem eigenvalues₀_submatrix_equiv {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) (e : ι' ≃ ι) (i : Fin (Fintype.card ι')) :
    (hB.submatrix e).eigenvalues₀ i =
      hB.eigenvalues₀ (Fin.cast (Fintype.card_congr e) i) :=
  (hB.eigenvalues₀_reindex e.symm i).trans (congrArg _ (Fin.ext rfl))

/-- The multiset of `eigenvalues₀` agrees with the multiset of `eigenvalues`. -/
theorem map_eigenvalues₀_eq_map_eigenvalues {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) :
    Finset.univ.val.map hB.eigenvalues₀ = Finset.univ.val.map hB.eigenvalues := by
  apply Multiset.map_injective (RCLike.ofReal_injective (K := 𝕜))
  rw [Multiset.map_map, Multiset.map_map, ← hB.roots_charpoly_eq_eigenvalues₀,
    ← hB.roots_charpoly_eq_eigenvalues]

section BlockMultisets

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The multiset of eigenvalues of `fromBlocks H₁ 0 0 H₂` is the sum of the eigenvalue multisets
of `H₁` and `H₂`. -/
theorem map_eigenvalues_fromBlocks_zero
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) :
    Finset.univ.val.map (hH₁.fromBlocks_zero hH₂).eigenvalues =
      Finset.univ.val.map hH₁.eigenvalues + Finset.univ.val.map hH₂.eigenvalues := by
  have hAtilde := hH₁.fromBlocks_zero hH₂
  apply Multiset.map_injective (RCLike.ofReal_injective (K := 𝕜))
  rw [Multiset.map_add, Multiset.map_map, Multiset.map_map, Multiset.map_map,
    ← hAtilde.roots_charpoly_eq_eigenvalues, ← hH₁.roots_charpoly_eq_eigenvalues,
    ← hH₂.roots_charpoly_eq_eigenvalues, charpoly_fromBlocks_zero₁₂,
    Polynomial.roots_mul (H₁.charpoly_monic.mul H₂.charpoly_monic).ne_zero]

/-- The multiset of decreasingly sorted eigenvalues of `fromBlocks H₁ 0 0 H₂` is the sum of the
sorted eigenvalue multisets of `H₁` and `H₂`. -/
theorem map_eigenvalues₀_fromBlocks_zero
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) :
    Finset.univ.val.map (hH₁.fromBlocks_zero hH₂).eigenvalues₀ =
      Finset.univ.val.map hH₁.eigenvalues₀ + Finset.univ.val.map hH₂.eigenvalues₀ := by
  simp_rw [map_eigenvalues₀_eq_map_eigenvalues]
  exact map_eigenvalues_fromBlocks_zero hH₁ hH₂

/-- Every eigenvalue of `fromBlocks H₁ 0 0 H₂` belongs to the spectrum of `H₁` or of `H₂`. -/
theorem blockEigenvalues_mem_union
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (i : Fin (Fintype.card (ι ⊕ κ))) :
    (hH₁.fromBlocks_zero hH₂).eigenvalues₀ i ∈
      Set.range hH₁.eigenvalues ∪ Set.range hH₂.eigenvalues :=
  hH₁.eigenvalues₀_fromBlocks_zero_mem hH₂ i

end BlockMultisets

end EigenvaluesAPI

/-! ### 3. Spectral Distance and Block Spectral Gaps -/

section SpectralDist

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Distance from a real number `μ` to the spectrum of a Hermitian matrix `B`. -/
noncomputable def spectralDist [Nonempty ι] {B : Matrix ι ι 𝕜} (μ : ℝ)
    (hB : B.IsHermitian) : ℝ :=
  (Finset.univ.image fun j ↦ |μ - hB.eigenvalues j|).min'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- Definitional expansion of `spectralDist`. -/
theorem spectralDist_def [Nonempty ι] {B : Matrix ι ι 𝕜} (μ : ℝ) (hB : B.IsHermitian) :
    spectralDist μ hB =
      (Finset.univ.image fun j ↦ |μ - hB.eigenvalues j|).min'
        (Finset.image_nonempty.mpr Finset.univ_nonempty) := by
  rfl

/-- Distance `spectralDist μ hB` is always nonnegative. -/
theorem spectralDist_nonneg [Nonempty ι] {B : Matrix ι ι 𝕜} (μ : ℝ) (hB : B.IsHermitian) :
    0 ≤ spectralDist μ hB := by
  refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy; exact abs_nonneg _

/-- `spectralDist μ hB` is at most `|μ - hB.eigenvalues j|` for every index `j`. -/
theorem spectralDist_le [Nonempty ι] {B : Matrix ι ι 𝕜} (μ : ℝ) (hB : B.IsHermitian) (j : ι) :
    spectralDist μ hB ≤ |μ - hB.eigenvalues j| :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- A uniform lower bound on `|μ - hB.eigenvalues j|` gives a lower bound on `spectralDist`. -/
theorem le_spectralDist [Nonempty ι] {B : Matrix ι ι 𝕜} {μ c : ℝ} (hB : B.IsHermitian)
    (h : ∀ j, c ≤ |μ - hB.eigenvalues j|) : c ≤ spectralDist μ hB := by
  refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy; exact h j

private lemma spectralDist_eq_inf' [Nonempty ι] {B : Matrix ι ι 𝕜} (μ : ℝ) (hB : B.IsHermitian) :
    spectralDist μ hB =
      (Finset.univ : Finset ι).inf' Finset.univ_nonempty fun j ↦ |μ - hB.eigenvalues j| :=
  le_antisymm (Finset.le_inf' _ _ fun j _ ↦ spectralDist_le μ hB j)
    (le_spectralDist hB fun j ↦ Finset.inf'_le _ (Finset.mem_univ j))

/-- `spectralDist μ hB = 0` if and only if `μ` lies in the spectrum of `B`. -/
@[simp, grind =]
theorem spectralDist_eq_zero_iff [Nonempty ι] {B : Matrix ι ι 𝕜} (μ : ℝ)
    (hB : B.IsHermitian) : spectralDist μ hB = 0 ↔ μ ∈ Set.range hB.eigenvalues := by
  constructor
  · intro h0
    have hmem := Finset.min'_mem (Finset.univ.image fun j ↦ |μ - hB.eigenvalues j|)
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
    rw [← spectralDist_def, h0] at hmem
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
    exact ⟨j, (sub_eq_zero.mp (abs_eq_zero.mp hj)).symm⟩
  · rintro ⟨j, rfl⟩
    exact le_antisymm (by simpa using spectralDist_le (hB.eigenvalues j) hB j)
      (spectralDist_nonneg _ hB)

/-- `spectralDist` depends only on the characteristic polynomial of `B`, even across distinct
index types. -/
theorem spectralDist_of_charpoly_eq {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    [Nonempty ι] [Nonempty ι'] {B : Matrix ι ι 𝕜} {C : Matrix ι' ι' 𝕜} (μ : ℝ)
    (hB : B.IsHermitian) (hC : C.IsHermitian) (hcp : B.charpoly = C.charpoly) :
    spectralDist μ hB = spectralDist μ hC := by
  have hms : Finset.univ.val.map hB.eigenvalues = Finset.univ.val.map hC.eigenvalues := by
    apply Multiset.map_injective (RCLike.ofReal_injective (K := 𝕜))
    rw [Multiset.map_map, Multiset.map_map, ← hB.roots_charpoly_eq_eigenvalues,
      ← hC.roots_charpoly_eq_eigenvalues, hcp]
  refine le_antisymm (le_spectralDist hC fun j ↦ ?_) (le_spectralDist hB fun j ↦ ?_)
  · have hmem : hC.eigenvalues j ∈ Finset.univ.val.map hB.eigenvalues := by
      rw [hms]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ j)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hmem
    rw [← hi]; exact spectralDist_le μ hB i
  · have hmem : hB.eigenvalues j ∈ Finset.univ.val.map hC.eigenvalues := by
      rw [← hms]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ j)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hmem
    rw [← hi]; exact spectralDist_le μ hC i

/-- `spectralDist` is invariant under unitary conjugation. -/
theorem spectralDist_conj_unitary [Nonempty ι] {B : Matrix ι ι 𝕜} (μ : ℝ)
    (hB : B.IsHermitian) (U : unitaryGroup ι 𝕜)
    (hconj : ((U : Matrix ι ι 𝕜)ᴴ * B * (U : Matrix ι ι 𝕜)).IsHermitian) :
    spectralDist μ hconj = spectralDist μ hB := by
  refine spectralDist_of_charpoly_eq μ hconj hB ?_
  have hU : (U : Matrix ι ι 𝕜) * (U : Matrix ι ι 𝕜)ᴴ = 1 := Unitary.mul_star_self_of_mem U.2
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- `spectralDist (-μ) hB.neg = spectralDist μ hB`. -/
theorem spectralDist_neg [Nonempty ι] {B : Matrix ι ι 𝕜} (μ : ℝ) (hB : B.IsHermitian) :
    spectralDist (-μ) hB.neg = spectralDist μ hB := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  refine le_antisymm (le_spectralDist hB fun j ↦ ?_) (le_spectralDist hB.neg fun j ↦ ?_)
  · have hj : -hB.eigenvalues j = hB.neg.eigenvalues (e (e.symm j).rev) := by
      rw [hB.neg.eigenvalues_apply_equivOfCardEq, hB.eigenvalues₀_neg, Fin.rev_rev]
      simp [IsHermitian.eigenvalues, e]
    calc spectralDist (-μ) hB.neg
        ≤ |-μ - hB.neg.eigenvalues (e (e.symm j).rev)| := spectralDist_le (-μ) hB.neg _
      _ = |μ - hB.eigenvalues j| := by
          rw [← hj, show -μ - -hB.eigenvalues j = -(μ - hB.eigenvalues j) by ring, abs_neg]
  · have hj : -hB.neg.eigenvalues j = hB.eigenvalues (e (e.symm j).rev) := by
      rw [hB.eigenvalues_apply_equivOfCardEq, ← neg_inj, neg_neg, ← hB.eigenvalues₀_neg]
      simp [IsHermitian.eigenvalues, e]
    calc spectralDist μ hB
        ≤ |μ - hB.eigenvalues (e (e.symm j).rev)| := spectralDist_le μ hB _
      _ = |-μ - hB.neg.eigenvalues j| := by
          rw [← hj, show μ - -hB.neg.eigenvalues j = -(-μ - hB.neg.eigenvalues j) by ring, abs_neg]

/-- `spectralDist μ hB` agrees with Mathlib's metric distance `Metric.infDist μ (spectrum ℝ B)`
from `μ` to the real spectrum of `B`. -/
theorem spectralDist_eq_infDist_spectrum [Nonempty ι] {B : Matrix ι ι 𝕜} (μ : ℝ)
    (hB : B.IsHermitian) : spectralDist μ hB = Metric.infDist μ (spectrum ℝ B) := by
  rw [hB.spectrum_real_eq_range_eigenvalues, Metric.infDist_eq_iInf]
  refine le_antisymm ?_ ?_
  · refine le_ciInf ?_
    rintro ⟨y, ⟨j, rfl⟩⟩
    exact (spectralDist_le μ hB j).trans_eq (Real.dist_eq μ _).symm
  · refine le_spectralDist hB fun j ↦ ?_
    exact (ciInf_le (f := fun y : Set.range hB.eigenvalues ↦ dist μ y.1)
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ dist_nonneg⟩
      ⟨hB.eigenvalues j, ⟨j, rfl⟩⟩).trans_eq (Real.dist_eq μ _)

end SpectralDist

section SpectralGapDefs

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- For every index `i`, `Matrix.IsHermitian.blockEigenGap hH₁ hH₂ i` agrees with the piecewise
spectral-distance formula `(2.2)` in Li–Li. -/
theorem blockEigenGap_eq_ite_spectralDist [Nonempty ι] [Nonempty κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (i : Fin (Fintype.card (ι ⊕ κ))) :
    hH₁.blockEigenGap hH₂ i =
      if (hH₁.fromBlocks_zero hH₂).eigenvalues₀ i ∈ Set.range hH₁.eigenvalues then
        spectralDist ((hH₁.fromBlocks_zero hH₂).eigenvalues₀ i) hH₂
      else spectralDist ((hH₁.fromBlocks_zero hH₂).eigenvalues₀ i) hH₁ := by
  classical
  split_ifs with hmem
  · rw [hH₁.blockEigenGap_eq_inf'_right_of_mem_left hH₂ hmem, spectralDist_eq_inf']
  · have hmem₂ : (hH₁.fromBlocks_zero hH₂).eigenvalues₀ i ∈ Set.range hH₂.eigenvalues :=
      (hH₁.eigenvalues₀_fromBlocks_zero_mem hH₂ i).resolve_left hmem
    rw [hH₁.blockEigenGap_eq_inf'_left_of_mem_right hH₂ hmem₂, spectralDist_eq_inf']

/-- When the `i`-th block-diagonal eigenvalue belongs to `H₁`, `hH₁.blockEigenGap hH₂ i` equals
its spectral distance to `H₂`. -/
theorem blockEigenGap_eq_spectralDist_right [Nonempty ι] [Nonempty κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    {i : Fin (Fintype.card (ι ⊕ κ))}
    (hmem : (hH₁.fromBlocks_zero hH₂).eigenvalues₀ i ∈ Set.range hH₁.eigenvalues) :
    hH₁.blockEigenGap hH₂ i =
      spectralDist ((hH₁.fromBlocks_zero hH₂).eigenvalues₀ i) hH₂ := by
  rw [hH₁.blockEigenGap_eq_inf'_right_of_mem_left hH₂ hmem, spectralDist_eq_inf']

/-- When the `i`-th block-diagonal eigenvalue belongs to `H₂`, `hH₁.blockEigenGap hH₂ i` equals
its spectral distance to `H₁`. -/
theorem blockEigenGap_eq_spectralDist_left [Nonempty ι] [Nonempty κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    {i : Fin (Fintype.card (ι ⊕ κ))}
    (hmem : (hH₁.fromBlocks_zero hH₂).eigenvalues₀ i ∈ Set.range hH₂.eigenvalues) :
    hH₁.blockEigenGap hH₂ i =
      spectralDist ((hH₁.fromBlocks_zero hH₂).eigenvalues₀ i) hH₁ := by
  rw [hH₁.blockEigenGap_eq_inf'_left_of_mem_right hH₂ hmem, spectralDist_eq_inf']

/-- The minimum gap `η` between the spectra of two Hermitian blocks `H₁` and `H₂`. -/
noncomputable def spectralMinGap [Nonempty ι] [Nonempty κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) : ℝ :=
  (Finset.univ.image fun p : ι × κ ↦ |hH₁.eigenvalues p.1 - hH₂.eigenvalues p.2|).min'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- Definitional expansion of `spectralMinGap`. -/
theorem spectralMinGap_def [Nonempty ι] [Nonempty κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) :
    spectralMinGap hH₁ hH₂ =
      (Finset.univ.image fun p : ι × κ ↦
        |hH₁.eigenvalues p.1 - hH₂.eigenvalues p.2|).min'
        (Finset.image_nonempty.mpr Finset.univ_nonempty) := by
  rfl

/-- `spectralMinGap hH₁ hH₂` is always nonnegative. -/
theorem spectralMinGap_nonneg [Nonempty ι] [Nonempty κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) :
    0 ≤ spectralMinGap hH₁ hH₂ := by
  refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy; exact abs_nonneg _

/-- `spectralMinGap hH₁ hH₂` is at most `|hH₁.eigenvalues a - hH₂.eigenvalues b|` for any
indices `a, b`. -/
theorem spectralMinGap_le [Nonempty ι] [Nonempty κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (a : ι) (b : κ) : spectralMinGap hH₁ hH₂ ≤ |hH₁.eigenvalues a - hH₂.eigenvalues b| :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, b)))

/-- A uniform lower bound on all pairwise eigenvalue differences bounds `spectralMinGap` from
below. -/
theorem le_spectralMinGap [Nonempty ι] [Nonempty κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    {c : ℝ} (hc : ∀ a b, c ≤ |hH₁.eigenvalues a - hH₂.eigenvalues b|) :
    c ≤ spectralMinGap hH₁ hH₂ := by
  refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hy; exact hc p.1 p.2

/-- `spectralMinGap hH₁ hH₂` is strictly positive if and only if `H₁` and `H₂` have disjoint
spectra. -/
theorem spectralMinGap_pos_iff [Nonempty ι] [Nonempty κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) :
    0 < spectralMinGap hH₁ hH₂ ↔ ∀ a b, hH₁.eigenvalues a ≠ hH₂.eigenvalues b := by
  constructor
  · intro hpos a b hab
    exact hpos.not_ge ((spectralMinGap_le hH₁ hH₂ a b).trans_eq (by rw [hab, sub_self, abs_zero]))
  · intro hne
    have hmem := Finset.min'_mem
      (Finset.univ.image fun p : ι × κ ↦ |hH₁.eigenvalues p.1 - hH₂.eigenvalues p.2|)
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hmem
    rw [← spectralMinGap_def] at hp; rw [← hp, abs_pos, sub_ne_zero]; exact hne p.1 p.2

/-- The global spectral gap `η` is at most every individual gap `η_i`. -/
theorem spectralMinGap_le_blockEigenGap [Nonempty ι] [Nonempty κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (i : Fin (Fintype.card (ι ⊕ κ))) :
    spectralMinGap hH₁ hH₂ ≤ hH₁.blockEigenGap hH₂ i := by
  classical
  rw [blockEigenGap_eq_ite_spectralDist]
  split_ifs with hmem
  · obtain ⟨a, ha⟩ := hmem
    refine le_spectralDist hH₂ fun b ↦ ?_
    rw [← ha]
    exact spectralMinGap_le hH₁ hH₂ a b
  · obtain ⟨b, hb⟩ := (hH₁.eigenvalues₀_fromBlocks_zero_mem hH₂ i).resolve_left hmem
    refine le_spectralDist hH₁ fun a ↦ ?_
    rw [← hb, abs_sub_comm]
    exact spectralMinGap_le hH₁ hH₂ a b

/-- The global spectral gap `η` equals the minimum of `hH₁.blockEigenGap hH₂ i` over all `i`. -/
theorem spectralMinGap_eq_inf_blockEigenGap [Nonempty ι] [Nonempty κ]
    {H₁ : Matrix ι ι 𝕜} {H₂ : Matrix κ κ 𝕜} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian) :
    spectralMinGap hH₁ hH₂ =
      (Finset.univ.image (hH₁.blockEigenGap hH₂)).min'
        (Finset.image_nonempty.mpr Finset.univ_nonempty) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    exact spectralMinGap_le_blockEigenGap hH₁ hH₂ i
  · have hmem := Finset.min'_mem
      (Finset.univ.image fun p : ι × κ ↦ |hH₁.eigenvalues p.1 - hH₂.eigenvalues p.2|)
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
    obtain ⟨⟨a₀, b₀⟩, -, hp⟩ := Finset.mem_image.mp hmem
    rw [← spectralMinGap_def] at hp
    obtain ⟨e, he⟩ := hH₁.eigenvalues₀_fromBlocks_zero_equiv hH₂
    let e₁ := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
    let i₀ := e.symm (Sum.inl (e₁.symm a₀))
    have hi₀ : (hH₁.fromBlocks_zero hH₂).eigenvalues₀ i₀ = hH₁.eigenvalues a₀ := by
      rw [he i₀, Equiv.apply_symm_apply, Sum.elim_inl, ← hH₁.eigenvalues_apply_equivOfCardEq,
        Equiv.apply_symm_apply]
    have hmem₁ : (hH₁.fromBlocks_zero hH₂).eigenvalues₀ i₀ ∈ Set.range hH₁.eigenvalues :=
      ⟨a₀, hi₀.symm⟩
    have hle : hH₁.blockEigenGap hH₂ i₀ ≤ spectralMinGap hH₁ hH₂ := by
      rw [hH₁.blockEigenGap_eq_inf'_right_of_mem_left hH₂ hmem₁, ← spectralDist_eq_inf', hi₀, ← hp]
      exact spectralDist_le (hH₁.eigenvalues a₀) hH₂ b₀
    exact (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i₀))).trans hle

end SpectralGapDefs

/-! ### 4. Quadratic Perturbation Bound Asymptotics and Classical Comparison -/

section LiLiBoundAsymptotics

/-- Classical disjoint-spectra comparison: `Matrix.liLiBound η normE ≤ normE ^ 2 / η` for
`0 < η`. -/
theorem liLiBound_le_sq_div {η : ℝ} (hη : 0 < η) (normE : ℝ) :
    Matrix.liLiBound η normE ≤ normE ^ 2 / η := by
  rw [Matrix.liLiBound_def]
  have hsqrt : η ≤ √(η ^ 2 + 4 * normE ^ 2) := by
    calc η = √(η ^ 2) := (Real.sqrt_sq hη.le).symm
      _ ≤ √(η ^ 2 + 4 * normE ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity : 0 ≤ 4 * normE ^ 2))
  calc 2 * normE ^ 2 / (η + √(η ^ 2 + 4 * normE ^ 2))
      ≤ 2 * normE ^ 2 / (2 * η) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = normE ^ 2 / η := by ring

/-- Strict classical disjoint-spectra comparison: `Matrix.liLiBound η normE < normE ^ 2 / η`
for `0 < η` and `normE ≠ 0`. -/
theorem liLiBound_lt_sq_div {η : ℝ} (hη : 0 < η) {normE : ℝ} (hne : normE ≠ 0) :
    Matrix.liLiBound η normE < normE ^ 2 / η := by
  rw [Matrix.liLiBound_def]
  have hsqrt : η < √(η ^ 2 + 4 * normE ^ 2) := by
    calc η = √(η ^ 2) := (Real.sqrt_sq hη.le).symm
      _ < √(η ^ 2 + 4 * normE ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg η) (lt_add_of_pos_right _ (by positivity))
  calc 2 * normE ^ 2 / (η + √(η ^ 2 + 4 * normE ^ 2))
      < 2 * normE ^ 2 / (2 * η) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
    _ = normE ^ 2 / η := by ring

/-- As the spectral gap `η → 0⁺`, `Matrix.liLiBound η normE` converges to `normE` (`0 ≤ normE`). -/
theorem tendsto_liLiBound_zero_right {normE : ℝ} (hn : 0 ≤ normE) :
    Filter.Tendsto (fun η ↦ Matrix.liLiBound η normE)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds normE) := by
  have hcont : Continuous fun η : ℝ ↦ (√(η ^ 2 + 4 * normE ^ 2) - η) / 2 := by fun_prop
  have h0 : (√((0 : ℝ) ^ 2 + 4 * normE ^ 2) - 0) / 2 = normE := by
    rw [← Matrix.liLiBound_eq_sqrt_sub_div le_rfl normE, Matrix.liLiBound_zero_left,
      abs_of_nonneg hn]
  have hlim : Filter.Tendsto (fun η ↦ (√(η ^ 2 + 4 * normE ^ 2) - η) / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds normE) :=
    (h0 ▸ hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (Matrix.liLiBound_eq_sqrt_sub_div (le_of_lt hη) normE).symm

end LiLiBoundAsymptotics

/-! ### 5. Concrete Characteristic-Polynomial Spectrum Helpers -/

section ConcreteSpectrumHelpers

private lemma roots_list_prod_linear {𝕜 : Type*} [Field 𝕜] (xs : List 𝕜) :
    (xs.map fun c ↦ Polynomial.X - Polynomial.C c).prod.roots = (xs : Multiset 𝕜) := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    have hne : (t.map fun c ↦ Polynomial.X - Polynomial.C c).prod ≠ 0 :=
      List.prod_ne_zero fun h0 ↦ by
        obtain ⟨c, -, hc⟩ := List.mem_map.mp h0
        exact Polynomial.X_sub_C_ne_zero c hc
    rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a) hne),
      Polynomial.roots_X_sub_C, ih, Multiset.singleton_add, Multiset.cons_coe]

/-- Recover `List.ofFn hB.eigenvalues₀` from a factored characteristic polynomial with
nonincreasing real roots `l`. -/
theorem list_ofFn_eigenvalues₀_eq {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) {l : List ℝ} (hl : l.Pairwise (· ≥ ·))
    (hcp : B.charpoly = (l.map fun r : ℝ ↦ Polynomial.X - Polynomial.C (r : 𝕜)).prod) :
    List.ofFn hB.eigenvalues₀ = l := by
  have hroots : B.charpoly.roots = ((l.map fun r : ℝ ↦ (r : 𝕜)) : Multiset 𝕜) := by
    have hcp' : B.charpoly =
        ((l.map fun r : ℝ ↦ (r : 𝕜)).map fun c : 𝕜 ↦ Polynomial.X - Polynomial.C c).prod := by
      simpa only [List.map_map, Function.comp_def] using hcp
    rw [hcp', roots_list_prod_linear]
  rw [← hB.sort_roots_charpoly_eq_eigenvalues₀, hroots]
  simp only [Multiset.map_coe, List.map_map, Function.comp_def, RCLike.ofReal_re,
    Multiset.coe_sort, List.map_id']
  exact List.mergeSort_of_pairwise (hl.imp fun {a b} hab ↦ decide_eq_true hab)

/-- Extract the `k`-th sorted eigenvalue `hB.eigenvalues₀ k` from
`List.ofFn hB.eigenvalues₀ = l`. -/
theorem eigenvalues₀_getElem_eq_of_list {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι 𝕜} {hB : B.IsHermitian} {l : List ℝ}
    (hl : List.ofFn hB.eigenvalues₀ = l) (k : Fin (Fintype.card ι)) (x : ℝ)
    (hx : l[k.val]? = some x) : hB.eigenvalues₀ k = x := by
  have hlen := congrArg (fun u : List ℝ ↦ u[k.val]?) hl
  simp only [List.getElem?_ofFn, k.isLt, dite_true, hx] at hlen
  exact Option.some.inj hlen

end ConcreteSpectrumHelpers

end Papers.arxiv_2508_08203
