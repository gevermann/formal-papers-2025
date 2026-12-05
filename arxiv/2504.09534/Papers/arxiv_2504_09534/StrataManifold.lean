module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily J. King, Dustin G. Mixon, "The
   impossibility of extending the Naimark complement", arXiv:2504.09534,
   https://arxiv.org/abs/2504.09534. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.Algebra.CentralSimple.Involution
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import PaperLib.LinearAlgebra.Matrix.SubmatrixCramer
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Calculus.ContDiff.Star
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Complex.Conjugation

/-!
# Fixed-Rank Positive-Semidefinite Strata, Smooth Charts, and Invariance of Domain

This module formalizes the fixed-rank positive-semidefinite strata geometry, real manifold
dimensions, and invariance-of-domain non-homeomorphism results under standard Lean axioms for
Emily J. King and Dustin G. Mixon, *The impossibility of extending the Naimark complement*,
`arXiv:2504.09534`.

## Main declarations

* `Papers.arxiv_2504_09534.psdSet`, `Papers.arxiv_2504_09534.psdRankDeficientSet`,
  `Papers.arxiv_2504_09534.psdRankStratum`: the set `\mathrm{S}(n)` of `n × n` rank-deficient
  nonzero positive-semidefinite matrices over `𝕜` (and over `ℝ`) and its rank-`d` strata, together
  with disjointness, nonemptiness criteria, finite-union stratification, and finite-frame Gram
  matrix characterizations (`mem_psdRankStratum_iff_exists_frame`,
  `mem_psdSet_iff_exists_frame`, `mem_psdRankDeficientSet_iff_exists_frame`).
* `Papers.arxiv_2504_09534.finrank_real_schurParam`,
  `Papers.arxiv_2504_09534.finrank_complex_schurParam`: real vector-space dimensions
  `d * n - d.choose 2` (over `ℝ`) and `2 * d * n - d ^ 2` (over `ℂ`) of the Schur-complement chart
  parameter spaces `selfAdjoint (Matrix (Fin d) (Fin d) 𝕜) × Matrix (Fin (n - d)) (Fin d) 𝕜`.
* `Papers.arxiv_2504_09534.instChartedSpacePsdRankStratumReal`,
  `Papers.arxiv_2504_09534.instIsManifoldPsdRankStratumReal`,
  `Papers.arxiv_2504_09534.instChartedSpacePsdRankStratumComplex`,
  `Papers.arxiv_2504_09534.instIsManifoldPsdRankStratumComplex`: smooth boundaryless manifold
  structures on `psdRankStratum ℝ n d` (modelled on
  `EuclideanSpace ℝ (Fin (d * n - d.choose 2))`) and `psdRankStratum ℂ n d` (modelled on
  `EuclideanSpace ℝ (Fin (2 * d * n - d ^ 2))`) constructed via permutation-indexed
  Schur-complement charts.
* `Papers.arxiv_2504_09534.finrank_tangentSpace_psdRankStratum_real`,
  `Papers.arxiv_2504_09534.finrank_tangentSpace_psdRankStratum_complex`,
  `Papers.arxiv_2504_09534.eq_dim_of_homeomorph_psdRankStratum_real`,
  `dim_psdRankStratum_real_one`,
  `Papers.arxiv_2504_09534.lt_dim_psdRankStratum_real_one_sub_one`,
  `Papers.arxiv_2504_09534.isEmpty_homeomorph_psdRankStratum_real_one_sub_one`,
  `Papers.arxiv_2504_09534.eq_dim_of_homeomorph_psdRankStratum_complex`,
  `dim_psdRankStratum_complex_one`,
  `Papers.arxiv_2504_09534.lt_dim_psdRankStratum_complex_one_sub_one`,
  `Papers.arxiv_2504_09534.isEmpty_homeomorph_psdRankStratum_complex_one_sub_one`: tangent-space
  dimensions, invariance of dimension for homeomorphic positive-semidefinite strata, and
  impossibility of a homeomorphism between the rank-`1` and rank-`(n - 1)` strata when `2 < n`.

## Source correspondence

* Section 3 (`NaimarkRev1.tex`, lines 164–172): definition of `\mathrm{S}(n)`, Gram-matrix
  characterization via finite frames of `n` vectors in `\mathbb{R}^d` (`n > d ≥ 1`), and rank
  stratification into `n - 1` smooth manifolds with the subspace topology.
* Proof of Main Theorem (`NaimarkRev1.tex`, lines 213–216): dimension `d n - \binom{d}{2}` of the
  real rank-`d` stratum and invariance-of-domain contradiction between the rank-`1` and
  rank-`(n - 1)` strata for `n > 2`.
* Section 4 (`NaimarkRev1.tex`, lines 304–305): real dimension `2 d n - d^2` of the complex
  rank-`d` stratum and corresponding invariance-of-domain non-homeomorphism for `n > 2`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder ContDiff Manifold Matrix

namespace Papers.arxiv_2504_09534

/-! ### 1. Rank-Deficient Nonzero PSD Sets, Fixed-Rank Strata, and Frame Gram Matrices -/

/-- The set `\mathrm{S}(n)` of `n × n` rank-deficient nonzero positive-semidefinite matrices over
`𝕜`. -/
def psdSet (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) : Set (Matrix (Fin n) (Fin n) 𝕜) :=
  {A | A.PosSemidef ∧ A ≠ 0 ∧ A.rank < n}

/-- Definitional equation for `psdSet`. -/
theorem psdSet_def (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    psdSet 𝕜 n = {A | A.PosSemidef ∧ A ≠ 0 ∧ A.rank < n} :=
  rfl

/-- Membership criterion for `psdSet`. -/
@[simp, grind =]
theorem mem_psdSet_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {A : Matrix (Fin n) (Fin n) 𝕜} :
    A ∈ psdSet 𝕜 n ↔ A.PosSemidef ∧ A ≠ 0 ∧ A.rank < n :=
  Iff.rfl

/-- The set `\mathrm{S}(n)` of real `n × n` rank-deficient nonzero positive-semidefinite
matrices. -/
abbrev psdRankDeficientSet (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  psdSet ℝ n

/-- The rank-`d` stratum of `n × n` positive-semidefinite matrices over `𝕜`. -/
def psdRankStratum (𝕜 : Type*) [RCLike 𝕜] (n d : ℕ) : Set (Matrix (Fin n) (Fin n) 𝕜) :=
  {A | A.PosSemidef ∧ A.rank = d}

/-- Definitional equation for `psdRankStratum`. -/
theorem psdRankStratum_def (𝕜 : Type*) [RCLike 𝕜] (n d : ℕ) :
    psdRankStratum 𝕜 n d = {A | A.PosSemidef ∧ A.rank = d} :=
  rfl

/-- Membership criterion for `psdRankStratum`. -/
@[simp, grind =]
theorem mem_psdRankStratum_iff {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} :
    A ∈ psdRankStratum 𝕜 n d ↔ A.PosSemidef ∧ A.rank = d :=
  Iff.rfl

private lemma matrix_rank_eq_zero_iff {K m n : Type*} [Field K] [Fintype n]
    {A : Matrix m n K} : A.rank = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Matrix.rank_zero⟩
  have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  classical
  ext i j
  have hj : A.mulVecLin (Pi.single j 1) = 0 :=
    (Submodule.mem_bot K).mp (hbot ▸ LinearMap.mem_range_self A.mulVecLin (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using congrFun hj i

/-- For `1 ≤ d < n`, the rank-`d` positive-semidefinite stratum is contained in `psdSet 𝕜 n`. -/
theorem psdRankStratum_subset_psdSet {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd1 : 1 ≤ d)
    (hdn : d < n) : psdRankStratum 𝕜 n d ⊆ psdSet 𝕜 n := by
  intro A hA
  rw [mem_psdRankStratum_iff] at hA
  refine ⟨hA.1, ?_, hA.2 ▸ hdn⟩
  rintro rfl
  rw [Matrix.rank_zero] at hA
  omega

/-- Stratification of `psdSet 𝕜 n` into the union of `psdRankStratum 𝕜 n d` over
`1 ≤ d < n`. -/
theorem psdSet_eq_biUnion_psdRankStratum (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    psdSet 𝕜 n = ⋃ d ∈ Finset.Ico 1 n, psdRankStratum 𝕜 n d := by
  ext A
  simp only [mem_psdSet_iff, Set.mem_iUnion, Finset.mem_Ico, mem_psdRankStratum_iff]
  refine ⟨fun ⟨hpsd, hne, hlt⟩ ↦ ?_, ?_⟩
  · have hr0 : A.rank ≠ 0 := mt matrix_rank_eq_zero_iff.mp hne
    exact ⟨A.rank, ⟨Nat.one_le_iff_ne_zero.mpr hr0, hlt⟩, hpsd, rfl⟩
  · rintro ⟨d, ⟨hd1, hdn⟩, hpsd, rfl⟩
    exact ⟨hpsd, mt matrix_rank_eq_zero_iff.mpr (by omega), hdn⟩

/-- Distinct rank strata `psdRankStratum 𝕜 n d₁` and `psdRankStratum 𝕜 n d₂` are disjoint. -/
theorem disjoint_psdRankStratum_of_ne {𝕜 : Type*} [RCLike 𝕜] {n d₁ d₂ : ℕ} (h : d₁ ≠ d₂) :
    Disjoint (psdRankStratum 𝕜 n d₁) (psdRankStratum 𝕜 n d₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h (h₁.2.symm.trans h₂.2)

/-- The family of rank strata `d ↦ psdRankStratum 𝕜 n d` is pairwise disjoint. -/
theorem pairwiseDisjoint_psdRankStratum (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Set.PairwiseDisjoint Set.univ (psdRankStratum 𝕜 n) :=
  fun _ _ _ _ h ↦ disjoint_psdRankStratum_of_ne h

/-- When `n < d`, the rank-`d` stratum of `n × n` positive-semidefinite matrices is empty. -/
theorem isEmpty_psdRankStratum_of_lt {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hnd : n < d) :
    IsEmpty (psdRankStratum 𝕜 n d) :=
  ⟨fun ⟨A, _, hr⟩ ↦ by
    have hle : A.rank ≤ n := by simpa using A.rank_le_card_width
    omega⟩

private def canonicalFactor (𝕜 : Type*) [RCLike 𝕜] {n d : ℕ} (_hd : d ≤ n) :
    Matrix (Fin d) (Fin n) 𝕜 :=
  Matrix.of fun a j ↦ if (a : ℕ) = (j : ℕ) then 1 else 0

private lemma rank_canonicalFactor (𝕜 : Type*) [RCLike 𝕜] {n d : ℕ} (hd : d ≤ n) :
    (canonicalFactor 𝕜 hd).rank = d := by
  refine le_antisymm (by simpa using (canonicalFactor 𝕜 hd).rank_le_card_height) ?_
  have hsub : (canonicalFactor 𝕜 hd).submatrix id (Fin.castLE hd) = 1 := by
    ext a b
    simp [canonicalFactor, Matrix.one_apply, Fin.ext_iff]
  calc d = (1 : Matrix (Fin d) (Fin d) 𝕜).rank := by simp
    _ = ((canonicalFactor 𝕜 hd).submatrix id (Fin.castLE hd)).rank := by rw [hsub]
    _ ≤ (canonicalFactor 𝕜 hd).rank := Matrix.rank_submatrix_le _ _ _

private def canonicalStratumElem (𝕜 : Type*) [RCLike 𝕜] {n d : ℕ} (hd : d ≤ n) :
    psdRankStratum 𝕜 n d :=
  ⟨(canonicalFactor 𝕜 hd)ᴴ * canonicalFactor 𝕜 hd,
    Matrix.posSemidef_conjTranspose_mul_self _,
    (Matrix.rank_conjTranspose_mul_self _).trans (rank_canonicalFactor 𝕜 hd)⟩

/-- The rank-`d` positive-semidefinite stratum of `n × n` matrices is nonempty if and only if
`d ≤ n`. -/
theorem nonempty_psdRankStratum_iff {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} :
    (psdRankStratum 𝕜 n d).Nonempty ↔ d ≤ n := by
  refine ⟨fun ⟨A, _, hr⟩ ↦ ?_,
    fun hd ↦ ⟨(canonicalStratumElem 𝕜 hd).1, (canonicalStratumElem 𝕜 hd).2⟩⟩
  have hle : A.rank ≤ n := by simpa using A.rank_le_card_width
  omega

/-- The set `psdSet 𝕜 n` of rank-deficient nonzero positive-semidefinite `n × n` matrices is
nonempty if and only if `2 ≤ n`. -/
theorem nonempty_psdSet_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} :
    (psdSet 𝕜 n).Nonempty ↔ 2 ≤ n := by
  refine ⟨fun ⟨A, _, hne, hlt⟩ ↦ ?_, fun hn ↦ ?_⟩
  · have hr0 : A.rank ≠ 0 := mt matrix_rank_eq_zero_iff.mp hne
    omega
  · obtain ⟨A, hA⟩ := nonempty_psdRankStratum_iff (𝕜 := 𝕜) (n := n) (d := 1).mpr (by omega)
    exact ⟨A, psdRankStratum_subset_psdSet le_rfl (by omega) hA⟩

/-- The real rank-deficient nonzero positive-semidefinite set `psdRankDeficientSet n` is nonempty
if and only if `2 ≤ n`. -/
theorem nonempty_psdRankDeficientSet_iff {n : ℕ} :
    (psdRankDeficientSet n).Nonempty ↔ 2 ≤ n :=
  nonempty_psdSet_iff

private lemma isFrame_frameCol_iff_rank_eq {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {F : Matrix (Fin d) (Fin n) 𝕜} :
    FiniteFrame.IsFrame 𝕜 (Matrix.frameCol F) ↔ F.rank = d := by
  rw [FiniteFrame.isFrame_iff_span_range_eq_top]
  let eL : EuclideanSpace 𝕜 (Fin d) ≃ₗ[𝕜] (Fin d → 𝕜) :=
    (EuclideanSpace.equiv (Fin d) 𝕜).toLinearEquiv
  have hcomp : (eL : EuclideanSpace 𝕜 (Fin d) →ₗ[𝕜] (Fin d → 𝕜)) ∘ Matrix.frameCol F = F.col :=
    rfl
  have hmap : (Submodule.span 𝕜 (Set.range (Matrix.frameCol F))).map (eL : _ →ₗ[𝕜] _) =
      Submodule.span 𝕜 (Set.range F.col) := by
    rw [LinearMap.map_span, ← Set.range_comp, hcomp]
  have htop : Submodule.span 𝕜 (Set.range (Matrix.frameCol F)) = ⊤ ↔
      Submodule.span 𝕜 (Set.range F.col) = ⊤ := by
    rw [← hmap]
    refine ⟨fun h ↦ by rw [h, Submodule.map_top, LinearEquiv.range], fun h ↦ ?_⟩
    apply Submodule.map_injective_of_injective eL.injective
    rw [h, Submodule.map_top, LinearEquiv.range]
  rw [htop, Submodule.eq_top_iff_finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    Matrix.rank_eq_finrank_span_cols]

/-- A matrix `A` belongs to `psdRankStratum 𝕜 n d` if and only if `A = Fᴴ * F` is the Gram matrix
of a `d × n` synthesis matrix `F` whose columns form a finite frame for
`EuclideanSpace 𝕜 (Fin d)`. -/
theorem mem_psdRankStratum_iff_exists_frame {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} :
    A ∈ psdRankStratum 𝕜 n d ↔
      ∃ F : Matrix (Fin d) (Fin n) 𝕜, FiniteFrame.IsFrame 𝕜 (Matrix.frameCol F) ∧ A = Fᴴ * F := by
  rw [mem_psdRankStratum_iff]
  refine ⟨fun ⟨hpsd, hr⟩ ↦ ?_, ?_⟩
  · obtain ⟨F, rfl⟩ := hpsd.exists_eq_conjTranspose_mul_self_of_rank_le (m := Fin d) (by simp [hr])
    rw [Matrix.rank_conjTranspose_mul_self] at hr
    exact ⟨F, isFrame_frameCol_iff_rank_eq.mpr hr, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨Matrix.posSemidef_conjTranspose_mul_self F,
      (Matrix.rank_conjTranspose_mul_self F).trans (isFrame_frameCol_iff_rank_eq.mp hF)⟩

/-- A matrix `A` belongs to `psdSet 𝕜 n` if and only if `A = Fᴴ * F` is the Gram matrix of a
finite frame of `n` vectors in `EuclideanSpace 𝕜 (Fin d)` for some `1 ≤ d < n`. -/
theorem mem_psdSet_iff_exists_frame {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) 𝕜} :
    A ∈ psdSet 𝕜 n ↔
      ∃ d : ℕ, 1 ≤ d ∧ d < n ∧
        ∃ F : Matrix (Fin d) (Fin n) 𝕜,
          FiniteFrame.IsFrame 𝕜 (Matrix.frameCol F) ∧ A = Fᴴ * F := by
  rw [psdSet_eq_biUnion_psdRankStratum]
  simp only [Set.mem_iUnion, Finset.mem_Ico, mem_psdRankStratum_iff_exists_frame, exists_prop,
    and_assoc]

/-- A real `n × n` matrix belongs to `psdRankDeficientSet n` if and only if it is the Gram matrix
`Fᵀ * F` of a finite frame of `n` vectors in `EuclideanSpace ℝ (Fin d)` with `1 ≤ d < n`. -/
theorem mem_psdRankDeficientSet_iff_exists_frame {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ psdRankDeficientSet n ↔
      ∃ d : ℕ, 1 ≤ d ∧ d < n ∧
        ∃ F : Matrix (Fin d) (Fin n) ℝ,
          FiniteFrame.IsFrame ℝ (Matrix.frameCol F) ∧ A = Fᵀ * F := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    mem_psdSet_iff_exists_frame (𝕜 := ℝ) (A := A)

/-! ### 2. Real Dimensions of the Schur-Complement Parameter Spaces -/

private lemma finrank_selfAdjoint_real (d : ℕ) :
    Module.finrank ℝ (selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) = d * (d + 1) / 2 := by
  let e : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) ≃ₗ[ℝ] ({p : Fin d × Fin d // p.1 ≤ p.2} → ℝ) :=
    { toFun := fun A p ↦ A.1 p.1.1 p.1.2
      invFun := fun f ↦
        ⟨Matrix.of (fun i j ↦ if h : i ≤ j then f ⟨(i, j), h⟩ else f ⟨(j, i), le_of_not_ge h⟩),
         by
           change star _ = _
           rw [Matrix.star_eq_conjTranspose]
           ext i j
           simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
           by_cases hij : i ≤ j <;> by_cases hji : j ≤ i
           · have heq : i = j := le_antisymm hij hji
             subst heq
             simp
           · simp [hij, hji]
           · simp [hij, hji]
           · exact absurd (le_of_not_ge hij) hji⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun A ↦ by
        refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
        simp only [Matrix.of_apply]
        split_ifs with hij
        · rfl
        · have hA : A.1ᴴ = A.1 := (Matrix.star_eq_conjTranspose A.1).symm.trans A.2
          have hji := congrFun (congrFun hA i) j
          simpa [Matrix.conjTranspose_apply] using hji
      right_inv := fun f ↦ by
        ext p
        simp [p.2] }
  have hcard : Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = d * (d + 1) / 2 := by
    let e₁ : {p : Fin d × Fin d // p.1 ≤ p.2} ≃ Σ j : Fin d, {i : Fin d // i ≤ j} :=
      { toFun := fun p ↦ ⟨p.1.2, ⟨p.1.1, p.2⟩⟩
        invFun := fun q ↦ ⟨(q.2.1, q.1), q.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hinner : ∀ j : Fin d, Fintype.card {i : Fin d // i ≤ j} = (j : ℕ) + 1 := fun j ↦ by
      let e₂ : {i : Fin d // i ≤ j} ≃ Fin ((j : ℕ) + 1) :=
        { toFun := fun i ↦ ⟨i.1, Nat.lt_succ_of_le i.2⟩
          invFun := fun k ↦ ⟨⟨k, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_of_lt j.2)⟩,
            Nat.le_of_lt_succ k.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr e₂, Fintype.card_fin]
    rw [Fintype.card_congr e₁, Fintype.card_sigma]
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ j + 1) d]
    have hsum := Finset.sum_range_id (d + 1)
    rw [Finset.sum_range_succ', add_zero, Nat.add_sub_cancel, mul_comm] at hsum
    exact hsum
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, hcard]

/-- For `d ≤ n`, the real Schur-complement parameter space
`selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin (n - d)) (Fin d) ℝ` has dimension
`d * n - d.choose 2`. -/
theorem finrank_real_schurParam {n d : ℕ} (hd : d ≤ n) :
    Module.finrank ℝ (selfAdjoint (Matrix (Fin d) (Fin d) ℝ) × Matrix (Fin (n - d)) (Fin d) ℝ) =
      d * n - d.choose 2 := by
  have _ : FiniteDimensional ℝ (selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :=
    inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)))
  rw [Module.finrank_prod, finrank_selfAdjoint_real d,
    Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one,
    Nat.choose_two_right]
  refine eq_tsub_of_add_eq ?_
  obtain ⟨k, hk⟩ := (Nat.even_mul_succ_self d).two_dvd
  obtain ⟨m, hm⟩ := (Nat.even_mul_pred_self d).two_dvd
  have hsum2 : 2 * (k + m) = 2 * (d * d) := by
    rcases d with _ | d
    · simp at hk hm; omega
    · simp only [Nat.add_sub_cancel] at hm
      linarith
  have hkm : k + m = d * d := by omega
  have hdiv1 : d * (d + 1) / 2 = k := by rw [hk]; omega
  have hdiv2 : d * (d - 1) / 2 = m := by rw [hm]; omega
  rw [hdiv1, hdiv2]
  calc k + (n - d) * d + m = (k + m) + (n - d) * d := by ring
    _ = d * d + (n - d) * d := by rw [hkm]
    _ = (d + (n - d)) * d := by ring
    _ = d * n := by rw [Nat.add_sub_of_le hd, mul_comm]

/-- For `d ≤ n`, the complex Schur-complement parameter space
`selfAdjoint (Matrix (Fin d) (Fin d) ℂ) × Matrix (Fin (n - d)) (Fin d) ℂ` has real dimension
`2 * d * n - d ^ 2`. -/
theorem finrank_complex_schurParam {n d : ℕ} (hd : d ≤ n) :
    Module.finrank ℝ (selfAdjoint (Matrix (Fin d) (Fin d) ℂ) × Matrix (Fin (n - d)) (Fin d) ℂ) =
      2 * d * n - d ^ 2 := by
  have _ : FiniteDimensional ℝ (selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) :=
    inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℂ)))
  have hself :
      Module.finrank ℝ (selfAdjoint (Matrix (Fin d) (Fin d) ℂ)) =
        Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℂ)) :=
    rfl
  rw [Module.finrank_prod, hself, TauCeti.finrank_selfAdjoint_submodule, Module.finrank_matrix,
    Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self,
    Complex.finrank_real_complex, mul_one]
  refine eq_tsub_of_add_eq ?_
  calc d * d + (n - d) * d * 2 + d ^ 2 = 2 * d * (d + (n - d)) := by ring
    _ = 2 * d * n := by rw [Nat.add_sub_of_le hd]

/-! ### 3. Permutation-Indexed Schur Charts and Smooth Manifold Instances -/

section SchurCharts

open scoped Matrix.Norms.Elementwise

private local instance instNormedSpaceSelfAdjoint {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} :
    NormedSpace ℝ (selfAdjoint (Matrix (Fin d) (Fin d) 𝕜)) where
  norm_smul_le r X := norm_smul_le r (X : Matrix (Fin d) (Fin d) 𝕜)

private local instance instContinuousSMulSelfAdjoint {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} :
    ContinuousSMul ℝ (selfAdjoint (Matrix (Fin d) (Fin d) 𝕜)) :=
  ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

private abbrev SchurParam (𝕜 : Type*) [RCLike 𝕜] (n d : ℕ) : Type _ :=
  selfAdjoint (Matrix (Fin d) (Fin d) 𝕜) × Matrix (Fin (n - d)) (Fin d) 𝕜

private def splitEquiv {n d : ℕ} (hd : d ≤ n) : Fin d ⊕ Fin (n - d) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hd))

private def chartIndexEquiv {n d : ℕ} (hd : d ≤ n) (σ : Equiv.Perm (Fin n)) :
    Fin d ⊕ Fin (n - d) ≃ Fin n :=
  (splitEquiv hd).trans σ

private def schurDomain (𝕜 : Type*) [RCLike 𝕜] (n d : ℕ) : Set (SchurParam 𝕜 n d) :=
  {X : selfAdjoint (Matrix (Fin d) (Fin d) 𝕜) | (X : Matrix (Fin d) (Fin d) 𝕜).PosDef} ×ˢ Set.univ

private lemma mem_schurDomain_iff {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} {p : SchurParam 𝕜 n d} :
    p ∈ schurDomain 𝕜 n d ↔ (p.1 : Matrix (Fin d) (Fin d) 𝕜).PosDef := by
  simp [schurDomain]

private lemma isOpen_schurDomain (𝕜 : Type*) [RCLike 𝕜] (n d : ℕ) :
    IsOpen (schurDomain 𝕜 n d) :=
  Matrix.isOpen_setOfPred_posDef_selfAdjoint.prod isOpen_univ

private def schurBlock {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    (X : Matrix (Fin d) (Fin d) 𝕜) (Y : Matrix (Fin (n - d)) (Fin d) 𝕜) :
    Matrix (Fin d ⊕ Fin (n - d)) (Fin d ⊕ Fin (n - d)) 𝕜 :=
  Matrix.fromBlocks X Yᴴ Y (Y * X⁻¹ * Yᴴ)

private lemma schurBlock_posSemidef {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {X : Matrix (Fin d) (Fin d) 𝕜} (hX : X.PosDef) (Y : Matrix (Fin (n - d)) (Fin d) 𝕜) :
    (schurBlock X Y).PosSemidef := by
  let _ := hX.isUnit.invertible
  have h := hX.fromBlocks₁₁ Yᴴ (Y * X⁻¹ * Yᴴ)
  rw [Matrix.conjTranspose_conjTranspose] at h
  exact h.mpr (by simpa using Matrix.PosSemidef.zero)

private lemma schurBlock_rank {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {X : Matrix (Fin d) (Fin d) 𝕜} (hX : X.PosDef) (Y : Matrix (Fin (n - d)) (Fin d) 𝕜) :
    (schurBlock X Y).rank = d := by
  rw [schurBlock, Matrix.rank_fromBlocks_eq_card_add_of_isUnit₁₁ _ _ _ hX.isUnit,
    Fintype.card_fin, sub_self, Matrix.rank_zero, add_zero]

private lemma eq_schurBlock_of_posSemidef_of_rank_eq {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ}
    {M : Matrix (Fin d ⊕ Fin (n - d)) (Fin d ⊕ Fin (n - d)) 𝕜}
    (hM : M.PosSemidef) (hr : M.rank = d) (hX : M.toBlocks₁₁.PosDef) :
    M = schurBlock M.toBlocks₁₁ M.toBlocks₂₁ := by
  have hblk : M = Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₂₁ᴴ M.toBlocks₂₁ M.toBlocks₂₂ := by
    have hH := Matrix.isHermitian_fromBlocks_iff.mp (M.fromBlocks_toBlocks ▸ hM.isHermitian)
    conv_lhs => rw [← M.fromBlocks_toBlocks]
    rw [← hH.2.1, Matrix.conjTranspose_conjTranspose]
  have hXrank : M.toBlocks₁₁.rank = d := by
    rw [Matrix.rank_of_isUnit _ hX.isUnit, Fintype.card_fin]
  have hD : M.toBlocks₂₂ = M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₂₁ᴴ := by
    apply (Matrix.rank_fromBlocks_eq_rank_iff_of_isUnit₁₁ hX.isUnit).mp
    rw [← hblk, hr, hXrank]
  conv_lhs => rw [hblk, hD]
  rfl

private def schurLift {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd : d ≤ n) (σ : Equiv.Perm (Fin n))
    (p : SchurParam 𝕜 n d) : Matrix (Fin n) (Fin n) 𝕜 :=
  (schurBlock (p.1 : Matrix (Fin d) (Fin d) 𝕜) p.2).submatrix
    (chartIndexEquiv hd σ).symm (chartIndexEquiv hd σ).symm

private lemma schurLift_mem_psdRankStratum {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd : d ≤ n)
    (σ : Equiv.Perm (Fin n)) {p : SchurParam 𝕜 n d} (hp : p ∈ schurDomain 𝕜 n d) :
    schurLift hd σ p ∈ psdRankStratum 𝕜 n d := by
  rw [mem_schurDomain_iff] at hp
  refine ⟨(schurBlock_posSemidef hp p.2).submatrix _, ?_⟩
  rw [schurLift, Matrix.rank_submatrix, schurBlock_rank hp p.2]

private def matrixEquivPi (𝕜 : Type*) [RCLike 𝕜] (m r : ℕ) :
    Matrix (Fin m) (Fin r) 𝕜 ≃L[ℝ] (Fin m → Fin r → 𝕜) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun M i j ↦ M i j
      invFun := fun f ↦ Matrix.of f
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private def matrixEntryCLM (𝕜 : Type*) [RCLike 𝕜] (m r : ℕ) (i : Fin m) (j : Fin r) :
    Matrix (Fin m) (Fin r) 𝕜 →L[ℝ] 𝕜 :=
  (ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.proj i).comp (matrixEquivPi 𝕜 m r).toContinuousLinearMap)

private lemma coe_matrixEntryCLM (𝕜 : Type*) [RCLike 𝕜] (m r : ℕ) (i : Fin m) (j : Fin r) :
    ⇑(matrixEntryCLM 𝕜 m r i j) = fun M ↦ M i j := by
  ext M
  simp only [matrixEntryCLM, matrixEquivPi, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
    LinearEquiv.coe_toContinuousLinearEquiv']
  rfl

private lemma contDiff_matrix_entry {𝕜 : Type*} [RCLike 𝕜] {m r : ℕ} (i : Fin m) (j : Fin r) :
    ContDiff ℝ ∞ (fun M : Matrix (Fin m) (Fin r) 𝕜 ↦ M i j) := by
  rw [← coe_matrixEntryCLM]
  exact (matrixEntryCLM 𝕜 m r i j).contDiff

private lemma contDiff_matrix_iff {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m r : ℕ}
    {f : E → Matrix (Fin m) (Fin r) 𝕜} :
    ContDiff ℝ ∞ f ↔ ∀ i j, ContDiff ℝ ∞ (fun x ↦ f x i j) := by
  refine ⟨fun hf i j ↦ (contDiff_matrix_entry i j).comp hf, fun h ↦ ?_⟩
  have hpi : ContDiff ℝ ∞ (fun x ↦ matrixEquivPi 𝕜 m r (f x)) := by
    have heq : (fun x ↦ matrixEquivPi 𝕜 m r (f x)) = fun x i j ↦ f x i j := by
      ext x i j
      simp only [matrixEquivPi, LinearEquiv.coe_toContinuousLinearEquiv']
      rfl
    rw [heq]
    exact contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ h i j
  have hback : ((matrixEquivPi 𝕜 m r).symm ∘ fun x ↦ matrixEquivPi 𝕜 m r (f x)) = f := by
    ext x i j
    simp
  rw [← hback]
  exact (matrixEquivPi 𝕜 m r).symm.contDiff.comp hpi

private lemma contDiffAt_matrix_iff {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m r : ℕ}
    {f : E → Matrix (Fin m) (Fin r) 𝕜} {x : E} :
    ContDiffAt ℝ ∞ f x ↔ ∀ i j, ContDiffAt ℝ ∞ (fun y ↦ f y i j) x := by
  refine ⟨fun hf i j ↦ (contDiff_matrix_entry i j).contDiffAt.comp x hf, fun h ↦ ?_⟩
  have hpi : ContDiffAt ℝ ∞ (fun y ↦ matrixEquivPi 𝕜 m r (f y)) x := by
    have heq : (fun y ↦ matrixEquivPi 𝕜 m r (f y)) = fun y i j ↦ f y i j := by
      ext y i j
      simp only [matrixEquivPi, LinearEquiv.coe_toContinuousLinearEquiv']
      rfl
    rw [heq]
    exact contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ h i j
  have hback : ((matrixEquivPi 𝕜 m r).symm ∘ fun y ↦ matrixEquivPi 𝕜 m r (f y)) = f := by
    ext y i j
    simp
  rw [← hback]
  exact (matrixEquivPi 𝕜 m r).symm.contDiff.contDiffAt.comp x hpi

private lemma contDiff_matrix_det {𝕜 : Type*} [RCLike 𝕜] (d : ℕ) :
    ContDiff ℝ ∞ (Matrix.det : Matrix (Fin d) (Fin d) 𝕜 → 𝕜) := by
  have hterm : ∀ s : Finset (Fin d), ∀ τ : Equiv.Perm (Fin d),
      ContDiff ℝ ∞ (fun M : Matrix (Fin d) (Fin d) 𝕜 ↦ ∏ i ∈ s, M (τ i) i) := by
    intro s τ
    classical
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert a s ha ih =>
      simpa only [Finset.prod_insert ha] using (contDiff_matrix_entry (τ a) a).mul ih
  have hdet_eq : (Matrix.det : Matrix (Fin d) (Fin d) 𝕜 → 𝕜) =
      fun M ↦ ∑ τ : Equiv.Perm (Fin d), (Equiv.Perm.sign τ : ℤ) • ∏ i : Fin d, M (τ i) i := by
    funext M
    exact Matrix.det_apply M
  rw [hdet_eq]
  refine ContDiff.sum fun τ _ ↦ ?_
  have hz : (fun M : Matrix (Fin d) (Fin d) 𝕜 ↦
      (Equiv.Perm.sign τ : ℤ) • ∏ i : Fin d, M (τ i) i) =
      fun M ↦ ((Equiv.Perm.sign τ : ℤ) : 𝕜) * ∏ i : Fin d, M (τ i) i := by
    funext M
    simp [zsmul_eq_mul]
  rw [hz]
  exact contDiff_const.mul (hterm Finset.univ τ)

private lemma contDiff_matrix_adjugate_apply {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} (i j : Fin d) :
    ContDiff ℝ ∞ (fun M : Matrix (Fin d) (Fin d) 𝕜 ↦ M.adjugate i j) := by
  have hupd : ContDiff ℝ ∞
      (fun M : Matrix (Fin d) (Fin d) 𝕜 ↦ M.updateRow j (Pi.single i 1)) := by
    rw [contDiff_matrix_iff]
    intro a b
    by_cases haj : a = j
    · subst haj
      simpa [Matrix.updateRow_self] using contDiff_const
    · simpa [Matrix.updateRow_ne haj] using contDiff_matrix_entry a b
  have heq : (fun M : Matrix (Fin d) (Fin d) 𝕜 ↦ M.adjugate i j) =
      fun M ↦ (M.updateRow j (Pi.single i 1)).det := by
    funext M
    exact Matrix.adjugate_apply M i j
  rw [heq]
  exact (contDiff_matrix_det d).comp hupd

private lemma contDiffAt_matrix_inv {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {f : E → Matrix (Fin d) (Fin d) 𝕜} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (hdet : (f x).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun y ↦ (f y)⁻¹) x := by
  rw [contDiffAt_matrix_iff]
  intro a b
  have heq : (fun y ↦ (f y)⁻¹ a b) = fun y ↦ ((f y).det)⁻¹ * (f y).adjugate a b := by
    funext y
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact (((contDiff_matrix_det d).contDiffAt.comp x hf).inv hdet).mul
    ((contDiff_matrix_adjugate_apply a b).contDiffAt.comp x hf)

private lemma contDiff_conjTranspose {𝕜 : Type*} [RCLike 𝕜] (m r : ℕ) :
    ContDiff ℝ ∞ (Matrix.conjTranspose : Matrix (Fin m) (Fin r) 𝕜 → Matrix (Fin r) (Fin m) 𝕜) := by
  rw [contDiff_matrix_iff]
  intro a b
  exact (starL' ℝ (A := 𝕜)).contDiff.comp (contDiff_matrix_entry b a)

private lemma contDiffAt_matrix_mul {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l m r : ℕ}
    {f : E → Matrix (Fin l) (Fin m) 𝕜} {g : E → Matrix (Fin m) (Fin r) 𝕜} {x : E}
    (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y ↦ f y * g y) x := by
  rw [contDiffAt_matrix_iff]
  intro a b
  have ha : ∀ k : Fin m, ContDiffAt ℝ ∞ (fun y ↦ f y a k) x := fun k ↦
    (contDiff_matrix_entry a k).contDiffAt.comp x hf
  have hb : ∀ k : Fin m, ContDiffAt ℝ ∞ (fun y ↦ g y k b) x := fun k ↦
    (contDiff_matrix_entry k b).contDiffAt.comp x hg
  simpa only [Matrix.mul_apply] using ContDiffAt.sum fun k _ ↦ (ha k).mul (hb k)

private lemma contDiffOn_schurLift {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd : d ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ContDiffOn ℝ ∞ (schurLift (𝕜 := 𝕜) hd σ) (schurDomain 𝕜 n d) := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have hX : ContDiffAt ℝ ∞ (fun q : SchurParam 𝕜 n d ↦ (q.1 : Matrix (Fin d) (Fin d) 𝕜)) p :=
    ((selfAdjoint.contDiff_subtype_val ℝ).comp contDiff_fst).contDiffAt
  have hY : ContDiffAt ℝ ∞ (fun q : SchurParam 𝕜 n d ↦ q.2) p := contDiff_snd.contDiffAt
  have hYh : ContDiffAt ℝ ∞ (fun q : SchurParam 𝕜 n d ↦ q.2ᴴ) p :=
    (contDiff_conjTranspose (n - d) d).contDiffAt.comp p hY
  have hp_pos : (p.1 : Matrix (Fin d) (Fin d) 𝕜).PosDef := mem_schurDomain_iff.mp hp
  have hdet : (p.1 : Matrix (Fin d) (Fin d) 𝕜).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hp_pos.isUnit).ne_zero
  have hXinv : ContDiffAt ℝ ∞ (fun q : SchurParam 𝕜 n d ↦ (q.1 : Matrix (Fin d) (Fin d) 𝕜)⁻¹) p :=
    contDiffAt_matrix_inv hX hdet
  have hZ : ContDiffAt ℝ ∞
      (fun q : SchurParam 𝕜 n d ↦ q.2 * (q.1 : Matrix (Fin d) (Fin d) 𝕜)⁻¹ * q.2ᴴ) p :=
    contDiffAt_matrix_mul (contDiffAt_matrix_mul hY hXinv) hYh
  rw [contDiffAt_matrix_iff]
  intro i j
  simp only [schurLift, schurBlock, Matrix.submatrix_apply]
  cases hi : (chartIndexEquiv hd σ).symm i <;> cases hj : (chartIndexEquiv hd σ).symm j
  · exact (contDiff_matrix_entry _ _).contDiffAt.comp p hX
  · exact (contDiff_matrix_entry _ _).contDiffAt.comp p hYh
  · exact (contDiff_matrix_entry _ _).contDiffAt.comp p hY
  · exact (contDiff_matrix_entry _ _).contDiffAt.comp p hZ

private def schurExtractCLM (𝕜 : Type*) [RCLike 𝕜] {n d : ℕ} (hd : d ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] SchurParam 𝕜 n d :=
  let e := chartIndexEquiv hd σ
  let l₁ : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] Matrix (Fin d) (Fin d) 𝕜 :=
    { toFun := fun A ↦ A.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let l₂ : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] Matrix (Fin (n - d)) (Fin d) 𝕜 :=
    { toFun := fun A ↦ A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ((selfAdjointPart ℝ).comp l₁).prod l₂ |>.toContinuousLinearMap

private lemma schurExtractCLM_fst {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd : d ≤ n)
    (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) 𝕜) :
    (schurExtractCLM 𝕜 hd σ A).1 =
      selfAdjointPart ℝ
        (A.submatrix (chartIndexEquiv hd σ ∘ Sum.inl) (chartIndexEquiv hd σ ∘ Sum.inl)) := by
  simp only [schurExtractCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.prod_apply]
  rfl

private lemma schurExtractCLM_fst_coe {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd : d ≤ n)
    (σ : Equiv.Perm (Fin n)) {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    ((schurExtractCLM 𝕜 hd σ A).1 : Matrix (Fin d) (Fin d) 𝕜) =
      A.submatrix (chartIndexEquiv hd σ ∘ Sum.inl) (chartIndexEquiv hd σ ∘ Sum.inl) := by
  have hsub :
      (A.submatrix (chartIndexEquiv hd σ ∘ Sum.inl) (chartIndexEquiv hd σ ∘ Sum.inl)).IsHermitian :=
    hA.submatrix _
  rw [schurExtractCLM_fst]
  exact congrArg Subtype.val
    ((Matrix.isHermitian_iff_isSelfAdjoint.mp hsub).selfAdjointPart_apply ℝ)

private lemma schurExtractCLM_snd {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd : d ≤ n)
    (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) 𝕜) :
    (schurExtractCLM 𝕜 hd σ A).2 =
      A.submatrix (chartIndexEquiv hd σ ∘ Sum.inr) (chartIndexEquiv hd σ ∘ Sum.inl) := by
  simp only [schurExtractCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.prod_apply]
  rfl

private lemma schurExtractCLM_schurLift {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd : d ≤ n)
    (σ : Equiv.Perm (Fin n)) (p : SchurParam 𝕜 n d) :
    schurExtractCLM 𝕜 hd σ (schurLift hd σ p) = p := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · have hblk :
        (schurLift hd σ p).submatrix
          (chartIndexEquiv hd σ ∘ Sum.inl) (chartIndexEquiv hd σ ∘ Sum.inl) =
          (p.1 : Matrix (Fin d) (Fin d) 𝕜) := by
      ext a b
      simp [schurLift, schurBlock]
    rw [schurExtractCLM_fst, hblk]
    exact congrArg Subtype.val (p.1.2.selfAdjointPart_apply ℝ)
  · ext a b
    simp [schurExtractCLM_snd, schurLift, schurBlock]

private lemma schurLift_schurExtractCLM {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd : d ≤ n)
    (σ : Equiv.Perm (Fin n)) {A : psdRankStratum 𝕜 n d}
    (hA : ((schurExtractCLM 𝕜 hd σ A.1).1 : Matrix (Fin d) (Fin d) 𝕜).PosDef) :
    schurLift hd σ (schurExtractCLM 𝕜 hd σ A.1) = A.1 := by
  set e := chartIndexEquiv hd σ
  set M := A.1.submatrix e e
  have hMpsd : M.PosSemidef := A.2.1.submatrix _
  have hMrank : M.rank = d := by rw [Matrix.rank_submatrix, A.2.2]
  have h11 : ((schurExtractCLM 𝕜 hd σ A.1).1 : Matrix (Fin d) (Fin d) 𝕜) = M.toBlocks₁₁ := by
    rw [schurExtractCLM_fst_coe hd σ A.2.1.isHermitian]
    rfl
  have h21 : (schurExtractCLM 𝕜 hd σ A.1).2 = M.toBlocks₂₁ := by
    rw [schurExtractCLM_snd]
    rfl
  have hMpos : M.toBlocks₁₁.PosDef := h11 ▸ hA
  have hMeq := eq_schurBlock_of_posSemidef_of_rank_eq hMpsd hMrank hMpos
  calc schurLift hd σ (schurExtractCLM 𝕜 hd σ A.1)
      = (schurBlock M.toBlocks₁₁ M.toBlocks₂₁).submatrix e.symm e.symm := by
          rw [schurLift, h11, h21]
    _ = M.submatrix e.symm e.symm := by rw [← hMeq]
    _ = A.1 := by
          ext i j
          simp [M]

private lemma exists_perm_mem_schurDomain {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd : d ≤ n)
    (A : psdRankStratum 𝕜 n d) :
    ∃ σ : Equiv.Perm (Fin n), schurExtractCLM 𝕜 hd σ A.1 ∈ schurDomain 𝕜 n d := by
  obtain ⟨F, _, hAF⟩ := mem_psdRankStratum_iff_exists_frame.mp A.2
  have hFrank : F.rank = d := by
    have hr := A.2.2
    rwa [hAF, Matrix.rank_conjTranspose_mul_self] at hr
  have hFsub : (F.submatrix id id).rank = Fintype.card (Fin d) := by
    simpa [Fintype.card_fin] using hFrank
  obtain ⟨T, hTdet⟩ := Matrix.exists_col_submatrix_isUnit_det_of_row_rank_eq hFsub
  have hcard : Fintype.card (Fin (n - d)) = Fintype.card {j : Fin n // j ∉ Set.range T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_fin,
      Set.card_range_of_injective T.injective, Fintype.card_fin]
  let cEquiv : Fin (n - d) ≃ {j : Fin n // j ∉ Set.range T} := Fintype.equivOfCardEq hcard
  let τ : Fin d ⊕ Fin (n - d) ≃ Fin n :=
    Equiv.ofBijective (Sum.elim T (Subtype.val ∘ cEquiv))
      ⟨by
        rintro (a | b) (a' | b') h
        · exact congrArg Sum.inl (T.injective h)
        · exact ((cEquiv b').2 ⟨a, h⟩).elim
        · exact ((cEquiv b).2 ⟨a', h.symm⟩).elim
        · exact congrArg Sum.inr (cEquiv.injective (Subtype.ext h)),
       fun j ↦ by
        by_cases hj : j ∈ Set.range T
        · obtain ⟨a, rfl⟩ := hj
          exact ⟨Sum.inl a, rfl⟩
        · exact ⟨Sum.inr (cEquiv.symm ⟨j, hj⟩), by simp⟩⟩
  have hτ : ∀ a : Fin d, τ (Sum.inl a) = T a := fun _ ↦ rfl
  let σ : Equiv.Perm (Fin n) := (splitEquiv hd).symm.trans τ
  have hchart : ∀ a : Fin d, chartIndexEquiv hd σ (Sum.inl a) = T a := fun a ↦ by
    simp [chartIndexEquiv, σ, hτ]
  refine ⟨σ, ?_⟩
  rw [mem_schurDomain_iff, schurExtractCLM_fst_coe hd σ A.2.1.isHermitian]
  have hsubEq :
      A.1.submatrix (chartIndexEquiv hd σ ∘ Sum.inl) (chartIndexEquiv hd σ ∘ Sum.inl) =
        (F.submatrix id T)ᴴ * (F.submatrix id T) := by
    rw [hAF]
    ext a b
    simp [Matrix.mul_apply, hchart]
  rw [hsubEq]
  have hFunit : IsUnit (F.submatrix id T) := (Matrix.isUnit_iff_isUnit_det _).mpr hTdet
  exact Matrix.PosDef.conjTranspose_mul_self _ (Matrix.mulVec_injective_of_isUnit hFunit)

private def schurInvFun (𝕜 : Type*) [RCLike 𝕜] {n d : ℕ} (hd : d ≤ n)
    (σ : Equiv.Perm (Fin n)) (p : SchurParam 𝕜 n d) : psdRankStratum 𝕜 n d := by
  classical
  exact if hp : p ∈ schurDomain 𝕜 n d then
    ⟨schurLift hd σ p, schurLift_mem_psdRankStratum hd σ hp⟩
  else
    canonicalStratumElem 𝕜 hd

private lemma schurInvFun_coe_of_mem {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hd : d ≤ n)
    (σ : Equiv.Perm (Fin n)) {p : SchurParam 𝕜 n d} (hp : p ∈ schurDomain 𝕜 n d) :
    (schurInvFun 𝕜 hd σ p).1 = schurLift hd σ p := by
  classical
  simp [schurInvFun, hp]

private def schurPartialHomeomorph (𝕜 : Type*) [RCLike 𝕜] {n d : ℕ} (hd : d ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    OpenPartialHomeomorph (psdRankStratum 𝕜 n d) (SchurParam 𝕜 n d) where
  toFun A := schurExtractCLM 𝕜 hd σ A.1
  invFun := schurInvFun 𝕜 hd σ
  source := (fun A : psdRankStratum 𝕜 n d ↦ schurExtractCLM 𝕜 hd σ A.1) ⁻¹' schurDomain 𝕜 n d
  target := schurDomain 𝕜 n d
  map_source' _ hA := hA
  map_target' p hp := by
    change schurExtractCLM 𝕜 hd σ (schurInvFun 𝕜 hd σ p).1 ∈ schurDomain 𝕜 n d
    rw [schurInvFun_coe_of_mem hd σ hp, schurExtractCLM_schurLift]
    exact hp
  left_inv' A hA := by
    apply Subtype.ext
    rw [schurInvFun_coe_of_mem hd σ hA]
    exact schurLift_schurExtractCLM hd σ (mem_schurDomain_iff.mp hA)
  right_inv' p hp := by
    rw [schurInvFun_coe_of_mem hd σ hp, schurExtractCLM_schurLift]
  open_source := (isOpen_schurDomain 𝕜 n d).preimage
    ((schurExtractCLM 𝕜 hd σ).continuous.comp continuous_subtype_val)
  open_target := isOpen_schurDomain 𝕜 n d
  continuousOn_toFun :=
    ((schurExtractCLM 𝕜 hd σ).continuous.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict, Topology.IsInducing.subtypeVal.continuous_iff]
    refine ((contDiffOn_schurLift hd σ).continuousOn.comp_continuous
      continuous_subtype_val fun p ↦ p.2).congr fun p ↦ ?_
    exact (schurInvFun_coe_of_mem hd σ p.2).symm

private def schurToEuclidCLE (𝕜 : Type*) [RCLike 𝕜] {n d N : ℕ}
    (hdim : Module.finrank ℝ (SchurParam 𝕜 n d) = N) :
    SchurParam 𝕜 n d ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
  let _ : FiniteDimensional ℝ (selfAdjoint (Matrix (Fin d) (Fin d) 𝕜)) :=
    inferInstanceAs (FiniteDimensional ℝ (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) 𝕜)))
  (LinearEquiv.ofFinrankEq (SchurParam 𝕜 n d) (EuclideanSpace ℝ (Fin N))
    (hdim.trans (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := N)).symm)).toContinuousLinearEquiv

private def euclidChart (𝕜 : Type*) [RCLike 𝕜] {n d N : ℕ} (hd : d ≤ n)
    (hdim : Module.finrank ℝ (SchurParam 𝕜 n d) = N) (σ : Equiv.Perm (Fin n)) :
    OpenPartialHomeomorph (psdRankStratum 𝕜 n d) (EuclideanSpace ℝ (Fin N)) :=
  (schurPartialHomeomorph 𝕜 hd σ).trans
    (schurToEuclidCLE 𝕜 hdim).toHomeomorph.toOpenPartialHomeomorph

private lemma contDiffOn_euclidChart_transition (𝕜 : Type*) [RCLike 𝕜] {n d N : ℕ} (hd : d ≤ n)
    (hdim : Module.finrank ℝ (SchurParam 𝕜 n d) = N) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    ContDiffOn ℝ ∞
      ((euclidChart 𝕜 hd hdim σ₁).symm ≫ₕ euclidChart 𝕜 hd hdim σ₂)
      ((euclidChart 𝕜 hd hdim σ₁).symm ≫ₕ euclidChart 𝕜 hd hdim σ₂).source := by
  let Φ := schurToEuclidCLE 𝕜 hdim
  let f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun v ↦ Φ (schurExtractCLM 𝕜 hd σ₂ (schurLift hd σ₁ (Φ.symm v)))
  have hf : ContDiffOn ℝ ∞ f (Φ.symm ⁻¹' schurDomain 𝕜 n d) :=
    (Φ.contDiff.comp (schurExtractCLM 𝕜 hd σ₂).contDiff).comp_contDiffOn
      ((contDiffOn_schurLift hd σ₁).comp Φ.symm.contDiff.contDiffOn fun _ hv ↦ hv)
  have hmem : ∀ w ∈ ((euclidChart 𝕜 hd hdim σ₁).symm ≫ₕ euclidChart 𝕜 hd hdim σ₂).source,
      Φ.symm w ∈ schurDomain 𝕜 n d := by
    intro w hw
    simpa [euclidChart, schurPartialHomeomorph, Φ] using hw.1
  refine (hf.mono hmem).congr fun v hv ↦ ?_
  have hv1 : Φ.symm v ∈ schurDomain 𝕜 n d := hmem v hv
  simp only [euclidChart, OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans_symm,
    Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.toOpenPartialHomeomorph_symm_apply,
    ContinuousLinearEquiv.coe_toHomeomorph, ContinuousLinearEquiv.coe_symm_toHomeomorph,
    Function.comp_apply, f]
  exact congrArg Φ (congrArg (schurExtractCLM 𝕜 hd σ₂) (schurInvFun_coe_of_mem hd σ₁ hv1))

private theorem exists_smoothManifold_psdRankStratum (𝕜 : Type*) [RCLike 𝕜] (n d N : ℕ)
    (hdim : d ≤ n → Module.finrank ℝ (SchurParam 𝕜 n d) = N) :
    ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin N)) (psdRankStratum 𝕜 n d),
      let _ := c
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ (psdRankStratum 𝕜 n d) := by
  classical
  by_cases hd : d ≤ n
  · let c : ChartedSpace (EuclideanSpace ℝ (Fin N)) (psdRankStratum 𝕜 n d) :=
      { atlas := Set.range (euclidChart 𝕜 hd (hdim hd))
        chartAt := fun A ↦
          euclidChart 𝕜 hd (hdim hd) (Classical.choose (exists_perm_mem_schurDomain hd A))
        mem_chart_source := fun A ↦ by
          simpa [euclidChart, schurPartialHomeomorph] using
            Classical.choose_spec (exists_perm_mem_schurDomain hd A)
        chart_mem_atlas := fun _ ↦ ⟨_, rfl⟩ }
    let _ := c
    refine ⟨c, { compatible := ?_ }⟩
    rintro e₁ e₂ ⟨σ₁, rfl⟩ ⟨σ₂, rfl⟩
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨?_, ?_⟩
    · simpa [contDiffPregroupoid] using contDiffOn_euclidChart_transition 𝕜 hd (hdim hd) σ₁ σ₂
    · have hsymm :
          ((euclidChart 𝕜 hd (hdim hd) σ₁).symm ≫ₕ euclidChart 𝕜 hd (hdim hd) σ₂).symm =
            (euclidChart 𝕜 hd (hdim hd) σ₂).symm ≫ₕ euclidChart 𝕜 hd (hdim hd) σ₁ := by
        ext <;> rfl
      have htgt :
          ((euclidChart 𝕜 hd (hdim hd) σ₁).symm ≫ₕ euclidChart 𝕜 hd (hdim hd) σ₂).target =
            ((euclidChart 𝕜 hd (hdim hd) σ₂).symm ≫ₕ euclidChart 𝕜 hd (hdim hd) σ₁).source :=
        rfl
      simpa [contDiffPregroupoid, hsymm, htgt] using
        contDiffOn_euclidChart_transition 𝕜 hd (hdim hd) σ₂ σ₁
  · have _ : IsEmpty (psdRankStratum 𝕜 n d) := isEmpty_psdRankStratum_of_lt (lt_of_not_ge hd)
    let c : ChartedSpace (EuclideanSpace ℝ (Fin N)) (psdRankStratum 𝕜 n d) :=
      ChartedSpace.empty (EuclideanSpace ℝ (Fin N)) (psdRankStratum 𝕜 n d)
    let _ := c
    exact ⟨c, { compatible := fun he₁ _ ↦ he₁.elim }⟩

/-- Smooth chart atlas on the rank-`d` real positive-semidefinite stratum `psdRankStratum ℝ n d`,
modelled on `EuclideanSpace ℝ (Fin (d * n - d.choose 2))`. -/
instance instChartedSpacePsdRankStratumReal (n d : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin (d * n - d.choose 2))) (psdRankStratum ℝ n d) :=
  Classical.choose
    (show ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin (d * n - d.choose 2))) (psdRankStratum ℝ n d),
        let _ := c
        IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (d * n - d.choose 2))) ∞ (psdRankStratum ℝ n d) from
      by
        exact exists_smoothManifold_psdRankStratum ℝ n d (d * n - d.choose 2)
          finrank_real_schurParam)

/-- Smooth boundaryless manifold structure on the rank-`d` real positive-semidefinite stratum
`psdRankStratum ℝ n d`. -/
instance instIsManifoldPsdRankStratumReal (n d : ℕ) :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (d * n - d.choose 2))) ∞ (psdRankStratum ℝ n d) :=
  Classical.choose_spec
    (show ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin (d * n - d.choose 2))) (psdRankStratum ℝ n d),
        let _ := c
        IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (d * n - d.choose 2))) ∞ (psdRankStratum ℝ n d) from
      by
        exact exists_smoothManifold_psdRankStratum ℝ n d (d * n - d.choose 2)
          finrank_real_schurParam)

/-- Smooth chart atlas on the rank-`d` complex positive-semidefinite stratum `psdRankStratum ℂ n d`,
modelled on `EuclideanSpace ℝ (Fin (2 * d * n - d ^ 2))`. -/
instance instChartedSpacePsdRankStratumComplex (n d : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin (2 * d * n - d ^ 2))) (psdRankStratum ℂ n d) :=
  Classical.choose
    (show ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin (2 * d * n - d ^ 2))) (psdRankStratum ℂ n d),
        let _ := c
        IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * d * n - d ^ 2))) ∞ (psdRankStratum ℂ n d) from
      by
        exact exists_smoothManifold_psdRankStratum ℂ n d (2 * d * n - d ^ 2)
          finrank_complex_schurParam)

/-- Smooth boundaryless manifold structure on the rank-`d` complex positive-semidefinite stratum
`psdRankStratum ℂ n d`. -/
instance instIsManifoldPsdRankStratumComplex (n d : ℕ) :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * d * n - d ^ 2))) ∞ (psdRankStratum ℂ n d) :=
  Classical.choose_spec
    (show ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin (2 * d * n - d ^ 2))) (psdRankStratum ℂ n d),
        let _ := c
        IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * d * n - d ^ 2))) ∞ (psdRankStratum ℂ n d) from
      by
        exact exists_smoothManifold_psdRankStratum ℂ n d (2 * d * n - d ^ 2)
          finrank_complex_schurParam)

end SchurCharts

/-! ### 4. Invariance of Domain and Non-Homeomorphism of Complementary Strata -/

private lemma le_dim_of_homeomorph_chartedSpace {M₁ M₂ : Type*} [TopologicalSpace M₁]
    [TopologicalSpace M₂] {N₁ N₂ : ℕ}
    [ChartedSpace (EuclideanSpace ℝ (Fin N₁)) M₁]
    [ChartedSpace (EuclideanSpace ℝ (Fin N₂)) M₂]
    [Nonempty M₁] (e : M₁ ≃ₜ M₂) : N₁ ≤ N₂ := by
  obtain ⟨x⟩ := ‹Nonempty M₁›
  set φ₁ := chartAt (EuclideanSpace ℝ (Fin N₁)) x
  set φ₂ := chartAt (EuclideanSpace ℝ (Fin N₂)) (e x)
  set U : Set M₁ := φ₁.source ∩ e ⁻¹' φ₂.source
  have hU : IsOpen U := φ₁.open_source.inter (φ₂.open_source.preimage e.continuous)
  have _ : Nonempty U := ⟨⟨x, mem_chart_source _ x, mem_chart_source _ (e x)⟩⟩
  have hf : Topology.IsOpenEmbedding (fun u : U ↦ φ₁ u.1) := by
    refine .of_continuous_injective_isOpenMap
      (φ₁.continuousOn.comp_continuous continuous_subtype_val fun u ↦ u.2.1)
      (fun u v huv ↦ Subtype.ext (φ₁.injOn u.2.1 v.2.1 huv)) fun s hs ↦ ?_
    have hsub : ((Subtype.val '' s : Set M₁)) ⊆ φ₁.source := by
      rintro _ ⟨u, _, rfl⟩
      exact u.2.1
    simpa only [Set.image_image] using
      φ₁.isOpen_image_of_subset_source (hU.isOpenMap_subtype_val s hs) hsub
  have hg : Topology.IsOpenEmbedding (fun u : U ↦ φ₂ (e u.1)) := by
    refine .of_continuous_injective_isOpenMap
      (φ₂.continuousOn.comp_continuous (e.continuous.comp continuous_subtype_val) fun u ↦ u.2.2)
      (fun u v huv ↦ Subtype.ext (e.injective (φ₂.injOn u.2.2 v.2.2 huv))) fun s hs ↦ ?_
    have hsub : e '' (Subtype.val '' s : Set M₁) ⊆ φ₂.source := by
      rintro _ ⟨_, ⟨u, _, rfl⟩, rfl⟩
      exact u.2.2
    simpa only [Set.image_image] using
      φ₂.isOpen_image_of_subset_source (e.isOpenMap _ (hU.isOpenMap_subtype_val s hs)) hsub
  have hle := hf.finrank_le_of_isEmbedding hg.isEmbedding
  simpa only [finrank_euclideanSpace_fin] using hle

/-- Tangent-space dimension `d * n - d.choose 2` of the real positive-semidefinite stratum
`psdRankStratum ℝ n d` at any point `A`. -/
theorem finrank_tangentSpace_psdRankStratum_real {n d : ℕ} (A : psdRankStratum ℝ n d) :
    Module.finrank ℝ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (d * n - d.choose 2))) A) =
      d * n - d.choose 2 :=
  finrank_euclideanSpace_fin

/-- Real tangent-space dimension `2 * d * n - d ^ 2` of the complex positive-semidefinite stratum
`psdRankStratum ℂ n d` at any point `A`. -/
theorem finrank_tangentSpace_psdRankStratum_complex {n d : ℕ} (A : psdRankStratum ℂ n d) :
    Module.finrank ℝ
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * d * n - d ^ 2))) A) =
      2 * d * n - d ^ 2 :=
  finrank_euclideanSpace_fin

/-- Homeomorphic nonempty real positive-semidefinite strata `psdRankStratum ℝ n d₁` and
`psdRankStratum ℝ n d₂` (`d₁ ≤ n`, `d₂ ≤ n`) have equal manifold dimensions
`d₁ * n - d₁.choose 2 = d₂ * n - d₂.choose 2`. -/
theorem eq_dim_of_homeomorph_psdRankStratum_real {n d₁ d₂ : ℕ} (hd₁ : d₁ ≤ n) (hd₂ : d₂ ≤ n)
    (e : psdRankStratum ℝ n d₁ ≃ₜ psdRankStratum ℝ n d₂) :
    d₁ * n - d₁.choose 2 = d₂ * n - d₂.choose 2 := by
  have _ : Nonempty (psdRankStratum ℝ n d₁) := (nonempty_psdRankStratum_iff.mpr hd₁).to_subtype
  have _ : Nonempty (psdRankStratum ℝ n d₂) := (nonempty_psdRankStratum_iff.mpr hd₂).to_subtype
  exact le_antisymm (le_dim_of_homeomorph_chartedSpace e)
    (le_dim_of_homeomorph_chartedSpace e.symm)

/-- The real dimension formula `d * n - d.choose 2` evaluates to `n` at rank `d = 1`. -/
theorem dim_psdRankStratum_real_one (n : ℕ) : 1 * n - (1 : ℕ).choose 2 = n := by
  simp

/-- For `2 < n`, the dimension `n` of the real rank-`1` stratum is strictly smaller than the
dimension `(n - 1) * n - (n - 1).choose 2` of the real rank-`(n - 1)` stratum. -/
theorem lt_dim_psdRankStratum_real_one_sub_one {n : ℕ} (hn : 2 < n) :
    n < (n - 1) * n - (n - 1).choose 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsub : m + 3 - 1 = m + 2 := by omega
  obtain ⟨k, hk⟩ := (Nat.even_mul_pred_self (m + 2)).two_dvd
  have hdiv : (m + 2) * (m + 2 - 1) / 2 = k := by rw [hk]; omega
  rw [hsub, Nat.choose_two_right, hdiv]
  have hk_eq : 2 * k = (m + 2) * (m + 1) := by simpa using hk.symm
  have hk_le : k ≤ (m + 2) * (m + 3) := by nlinarith
  zify [hk_le] at hk_eq ⊢
  nlinarith

/-- For `2 < n`, the rank-`1` and rank-`(n - 1)` real positive-semidefinite strata are not
homeomorphic. -/
theorem isEmpty_homeomorph_psdRankStratum_real_one_sub_one {n : ℕ} (hn : 2 < n) :
    IsEmpty (psdRankStratum ℝ n 1 ≃ₜ psdRankStratum ℝ n (n - 1)) :=
  ⟨fun e ↦ by
    have h := eq_dim_of_homeomorph_psdRankStratum_real (by omega) (by omega) e
    rw [dim_psdRankStratum_real_one] at h
    exact (lt_dim_psdRankStratum_real_one_sub_one hn).ne h⟩

/-- Homeomorphic nonempty complex positive-semidefinite strata `psdRankStratum ℂ n d₁` and
`psdRankStratum ℂ n d₂` (`d₁ ≤ n`, `d₂ ≤ n`) have equal real manifold dimensions
`2 * d₁ * n - d₁ ^ 2 = 2 * d₂ * n - d₂ ^ 2`. -/
theorem eq_dim_of_homeomorph_psdRankStratum_complex {n d₁ d₂ : ℕ} (hd₁ : d₁ ≤ n) (hd₂ : d₂ ≤ n)
    (e : psdRankStratum ℂ n d₁ ≃ₜ psdRankStratum ℂ n d₂) :
    2 * d₁ * n - d₁ ^ 2 = 2 * d₂ * n - d₂ ^ 2 := by
  have _ : Nonempty (psdRankStratum ℂ n d₁) := (nonempty_psdRankStratum_iff.mpr hd₁).to_subtype
  have _ : Nonempty (psdRankStratum ℂ n d₂) := (nonempty_psdRankStratum_iff.mpr hd₂).to_subtype
  exact le_antisymm (le_dim_of_homeomorph_chartedSpace e)
    (le_dim_of_homeomorph_chartedSpace e.symm)

/-- The real dimension formula `2 * d * n - d ^ 2` for complex strata evaluates to `2 * n - 1` at
rank `d = 1`. -/
theorem dim_psdRankStratum_complex_one (n : ℕ) : 2 * 1 * n - 1 ^ 2 = 2 * n - 1 := by
  simp

/-- For `2 < n`, the real dimension `2 * n - 1` of the complex rank-`1` stratum is strictly
smaller than the real dimension `2 * (n - 1) * n - (n - 1) ^ 2` of the complex rank-`(n - 1)`
stratum. -/
theorem lt_dim_psdRankStratum_complex_one_sub_one {n : ℕ} (hn : 2 < n) :
    2 * n - 1 < 2 * (n - 1) * n - (n - 1) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h1 : 2 * (m + 3) - 1 = 2 * m + 5 := by omega
  have hle : (m + 2) ^ 2 ≤ 2 * (m + 2) * (m + 3) := by nlinarith
  rw [h1, show m + 3 - 1 = m + 2 by omega]
  zify [hle]
  nlinarith

/-- For `2 < n`, the rank-`1` and rank-`(n - 1)` complex positive-semidefinite strata are not
homeomorphic. -/
theorem isEmpty_homeomorph_psdRankStratum_complex_one_sub_one {n : ℕ} (hn : 2 < n) :
    IsEmpty (psdRankStratum ℂ n 1 ≃ₜ psdRankStratum ℂ n (n - 1)) :=
  ⟨fun e ↦ by
    have h := eq_dim_of_homeomorph_psdRankStratum_complex (by omega) (by omega) e
    rw [dim_psdRankStratum_complex_one] at h
    exact (lt_dim_psdRankStratum_complex_one_sub_one hn).ne h⟩

end Papers.arxiv_2504_09534
