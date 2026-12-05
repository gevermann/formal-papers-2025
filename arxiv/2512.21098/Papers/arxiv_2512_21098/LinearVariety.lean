/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Guterman, Andrey Yurkov, "Linear
   varieties and matroids with applications to the Cullis' determinant", arXiv:2512.21098,
   https://arxiv.org/abs/2512.21098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear Varieties, Equational Representations, and Coordinate Projections

Formalization of Section 4 (`sec:prelimlinal`, lines 614–831) of Alexander Guterman and Andrey
Yurkov, *Linear varieties and matroids with applications to the Cullis' determinant*
(`arXiv:2512.21098`), built on Mathlib's `AffineSubspace`, `Matrix`, `LinearMap`, and `AffineMap`
and TauCeti's matrix rank and range factorization infrastructure.

Linear varieties are modeled directly as `K : AffineSubspace F W` equipped with
`(K : Set W).Nonempty`, with the associated subspace realized canonically as `K.direction`.

## Main declarations

All paper declarations below live inside `namespace Papers.arxiv_2512_21098`.

* **Linear varieties & associated subspaces**:
  `coe_mk'_eq_vadd`, `coe_mk'_eq_singleton_add`,
  `nonempty_iff_exists_mk'`, `mk'_eq_mk'_iff_mem`,
  `direction_eq_of_mk'_eq`, `direction_eq_of_eq_mk'`,
  `eq_mk'_iff_mem_and_direction_eq`.
* **Intersections**:
  `nonempty_iInf_affineSubspace`, `direction_iInf_of_nonempty`,
  `iInf_eq_mk'_iInf_direction`.
* **Dimension, codimension & containment**:
  `affineCodim`, `affineCodim_def`,
  `finrank_direction_add_affineCodim`, `affineCodim_top`,
  `affineCodim_bot`, `affineCodim_mk'`,
  `affineCodim_le_affineCodim_of_le`, `eq_of_le_of_affineCodim_eq`.
* **Linear systems & equational representations**:
  `solAffineSubspace`, `solAffineSubspace_def`, `coe_solAffineSubspace`,
  `mem_solAffineSubspace_iff`, `solAffineSubspace_nonempty_iff`,
  `solAffineSubspace_zero_eq_ker`, `direction_solAffineSubspace_zero`,
  `solAffineSubspace_eq_mk'_of_mem`, `direction_solAffineSubspace_of_nonempty`,
  `finrank_solAffineSubspace_zero`, `solAffineSubspace_nonempty_iff_rank_eq`,
  `solAffineSubspace_mul_left_of_isUnit`,
  `exists_fullRank_eq_solAffineSubspace`,
  `exists_eq_solAffineSubspace`,
  `rank_eq_affineCodim_of_eq_solAffineSubspace`,
  `exists_rowSubset_fullRank_solAffineSubspace`,
  `exists_nonempty_rowSubset_fullRank_solAffineSubspace`,
  `solAffineSubspace_eq_direction_eq`, `ker_mulVecLin_eq_of_solAffineSubspace_eq`,
  `solAffineSubspace_eq_rank_eq`, `exists_mul_eq_of_solAffineSubspace_eq`,
  `exists_isUnit_det_mul_eq_of_solAffineSubspace_eq`,
  `solAffineSubspace_submatrix_of_rank_eq`,
  `solAffineSubspace_submatrix_finset_of_rank_eq`,
  `cor_arbitraryFullRank_counterexample`.
* **Linear/affine images & coordinate projections**:
  `coe_map_toAffineMap`, `map_toAffineMap`,
  `direction_map_linearMap`, `nonempty_map_toAffineMap`,
  `solAffineSubspace_map_mulVecLin`, `affineCodim_map_mulVecLin`,
  `affineCodim_solAffineSubspace_mul_inv`, `linearCoordProj`,
  `linearCoordProj_def`, `linearCoordProj_apply`, `linearCoordProj_id`,
  `linearCoordProj_comp`, `linearCoordProj_surjective_of_injective`,
  `linearCoordProj_subtype_surjective`, `affineCoordProj`, `affineCoordProj_def`,
  `affineCoordProj_apply`, `affineCoordProj_linear`,
  `affineCoordProj_surjective_of_injective`, `coe_dualBasis_piBasisFun`.

## Source correspondence

`LinearSpacesCullistoArXiV.tex`, Section `\label{sec:prelimlinal}`
(lines 614–831):
* Definition `\label{def:linvty}` (lines 622–632): `coe_mk'_eq_vadd`,
  `coe_mk'_eq_singleton_add`, `nonempty_iff_exists_mk'`.
* Lemma `\label{lem:LinearVarietyShift}` (lines 637–642): `mk'_eq_mk'_iff_mem`.
* Lemma `\label{lem:LinearVarsEqual}` (line 644): `direction_eq_of_mk'_eq`.
* Definition `\label{def:SbelLV}` (lines 647–651): `direction_eq_of_eq_mk'`,
  `eq_mk'_iff_mem_and_direction_eq`.
* Lemma `\label{lem:ASIntersec}` (line 653): `nonempty_iInf_affineSubspace`.
* Lemma `\label{lem:ASIntersecVecBelong}` (line 655):
  `direction_iInf_of_nonempty`, `iInf_eq_mk'_iInf_direction`.
* Definitions of dimension and codimension (lines 658–662): `Module.finrank F K.direction`,
  `affineCodim`, `finrank_direction_add_affineCodim`,
  `affineCodim_top`, `affineCodim_mk'`.
* Lemma `\label{lem:ASSubAS}` (lines 665–670):
  `affineCodim_le_affineCodim_of_le`, `eq_of_le_of_affineCodim_eq`.
* Solution set definition (line 673): `solAffineSubspace`.
* Lemma `\label{lem:HomEqVecSpaceDim}` (line 676): `solAffineSubspace_zero_eq_ker`,
  `direction_solAffineSubspace_zero`, `finrank_solAffineSubspace_zero`.
* Lemma `\label{lem:NonHIsSumH}` (lines 679–683): `solAffineSubspace_eq_mk'_of_mem`.
* Corollary `\label{cor:SolSetLinVty}` (line 685): `solAffineSubspace_nonempty_iff`,
  `direction_solAffineSubspace_of_nonempty`.
* Lemma `\label{lem:KronCap}` (line 688): `solAffineSubspace_nonempty_iff_rank_eq`.
* Definition `\label{lem:InvMultEquiv}` (line 691) & left-invertible equivalence lemma (line 696):
  `solAffineSubspace_mul_left_of_isUnit`.
* Definition `\label{def:LinVarEqRepr}` (line 701) & Lemma `\label{lem:ForLinVarExistsEqRep}`
  (line 704): `exists_fullRank_eq_solAffineSubspace`,
  `exists_eq_solAffineSubspace`.
* Codimension-rank equality lemma (line 709):
  `rank_eq_affineCodim_of_eq_solAffineSubspace`.
* Lemma `\label{lem:ChooseFullRank}` (line 719):
  `exists_rowSubset_fullRank_solAffineSubspace`,
  `exists_nonempty_rowSubset_fullRank_solAffineSubspace`.
* Lemma `\label{lem:EqRepEqRank}` (lines 728–733): `solAffineSubspace_eq_direction_eq`,
  `ker_mulVecLin_eq_of_solAffineSubspace_eq`, `solAffineSubspace_eq_rank_eq`,
  `exists_mul_eq_of_solAffineSubspace_eq`,
  `exists_isUnit_det_mul_eq_of_solAffineSubspace_eq`.
* Corollary `\label{cor:ArbitraryFullRank}` (line 775, repaired):
  `solAffineSubspace_submatrix_of_rank_eq`,
  `solAffineSubspace_submatrix_finset_of_rank_eq`, and refutation
  `cor_arbitraryFullRank_counterexample`.
* Lemma `\label{lem:LinImageAS}` (line 779): `coe_map_toAffineMap`,
  `map_toAffineMap`, `direction_map_linearMap`,
  `nonempty_map_toAffineMap`.
* Lemma `\label{lem:InvertibleLDAS}` (lines 785–790): `solAffineSubspace_map_mulVecLin`,
  `affineCodim_map_mulVecLin`, `affineCodim_solAffineSubspace_mul_inv`.
* Coordinate spaces, standard projections `\label{def:projEEP}` (line 810), `$f$-projection`
  `\label{def:ProjectionMap}` (line 816), and coordinate dual basis (lines 824–830):
  `linearCoordProj`, `linearCoordProj_surjective_of_injective`,
  `linearCoordProj_subtype_surjective`, `affineCoordProj`,
  `affineCoordProj_surjective_of_injective`, `coe_dualBasis_piBasisFun`.

## Formalization Notes

* **Typographical dimension typos (`arXiv:2512.21098`, Section 4)**:
  For an $m \times n$ matrix $A \in \M_{m\,n}(\F)$, lines 673, 679, 685, 688, 701, and 775 write
  $\mathbf b \in \F^n$ rather than $\mathbf b \in \F^m$; line 796 writes $V_C = \{C\mathbf x \mid
  \mathbf x \in \K\}$ instead of $\mathbf x \in V$; and lines 801–808 write $S$ and $s$ in place of
  $E$ and $i$. The formalization uses $\mathbf b : m \to \F$ throughout.
* **Statement discrepancy in Corollary `\label{cor:ArbitraryFullRank}` (`arXiv:2512.21098`,
  line 775)**:
  The statement claims that for any nonempty $R \subseteq [m]$ such that $A[R|)$ has full rank,
  $\K = \AS(A[R|), \mathbf b[R|))$. Without the additional condition $|R| = \rk(A)$ (equivalently
  $\rk(A[R|)) = \rk(A)$), any proper nonempty subset of independent rows leaves a strictly larger
  solution variety; `cor_arbitraryFullRank_counterexample` refutes the literal statement at
  $m = n = 2$, $A = I_2$, $\mathbf b = 0$, $R = \{0\}$, and
  `solAffineSubspace_submatrix_of_rank_eq` proves the sharp repaired statement assuming
  `(A.submatrix r id).rank = A.rank`.
-/

@[expose] public section

namespace Papers.arxiv_2512_21098

open AffineSubspace Matrix Submodule
open scoped Affine Matrix


section LinearVariety

variable {k V W P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AffineSpace V P]
  [AddCommGroup W] [Module k W]

/-- A linear variety `mk' p d` coerced to a set is the translate of `d` by `p`. -/
theorem coe_mk'_eq_vadd (p : P) (d : Submodule k V) :
    (mk' p d : Set P) = (· +ᵥ p) '' (d : Set V) := by
  ext q
  simp only [SetLike.mem_coe, mem_mk', Set.mem_image]
  exact ⟨fun h ↦ ⟨q -ᵥ p, h, vsub_vadd q p⟩,
    fun ⟨v, hv, hvp⟩ ↦ hvp ▸ by simpa only [vadd_vsub] using hv⟩

open scoped Pointwise in
/-- In a vector space `W`, `mk' s d` coerced to a set equals the pointwise sum `{s} + d`. -/
theorem coe_mk'_eq_singleton_add (s : W) (d : Submodule k W) :
    (mk' s d : Set W) = ({s} : Set W) + (d : Set W) := by
  ext x
  simp only [SetLike.mem_coe, mem_mk', vsub_eq_sub, Set.mem_add, Set.mem_singleton_iff]
  exact ⟨fun h ↦ ⟨s, rfl, x - s, h, add_sub_cancel s x⟩,
    fun ⟨y, hy, v, hv, hyvx⟩ ↦ by subst hy hyvx; simpa only [add_sub_cancel_left] using hv⟩

/-- An affine subspace is nonempty if and only if it has the form `mk' s d` for some basepoint
`s` and direction submodule `d`. -/
theorem nonempty_iff_exists_mk' (K : AffineSubspace k P) :
    (K : Set P).Nonempty ↔ ∃ (s : P) (d : Submodule k V), K = mk' s d :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨s, K.direction, (mk'_eq hs).symm⟩,
    fun ⟨s, d, hK⟩ ↦ hK ▸ mk'_nonempty s d⟩

/-- Two translates of the same direction submodule coincide if and only if the second basepoint
belongs to the first translate. -/
theorem mk'_eq_mk'_iff_mem {s s' : P} {d : Submodule k V} :
    mk' s d = mk' s' d ↔ s' ∈ mk' s d := by
  rw [mk'_eq_mk'_iff, mem_mk', ← neg_vsub_eq_vsub_rev, Submodule.neg_mem_iff]

/-- If two linear varieties `mk' s d` and `mk' s' d'` are equal, then their direction submodules
`d` and `d'` coincide. -/
theorem direction_eq_of_mk'_eq {s s' : P} {d d' : Submodule k V} (h : mk' s d = mk' s' d') :
    d = d' := by
  simpa only [direction_mk'] using congrArg AffineSubspace.direction h

/-- If `K = mk' s d`, then the unique subspace belonging to `K` is `d = K.direction`. -/
theorem direction_eq_of_eq_mk' {K : AffineSubspace k P} {s : P} {d : Submodule k V}
    (h : K = mk' s d) : K.direction = d := by
  rw [h, direction_mk']

/-- `K = mk' s d` if and only if `s ∈ K` and `K.direction = d`. -/
theorem eq_mk'_iff_mem_and_direction_eq {K : AffineSubspace k P} {s : P} {d : Submodule k V} :
    K = mk' s d ↔ s ∈ K ∧ K.direction = d :=
  ⟨fun h ↦ by subst h; exact ⟨self_mem_mk' s d, direction_mk' s d⟩,
    fun ⟨hs, hd⟩ ↦ hd ▸ (mk'_eq hs).symm⟩

end LinearVariety

section Intersection

variable {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AffineSpace V P]

/-- A nonempty intersection of any family of affine subspaces is a nonempty affine subspace (a
linear variety). -/
theorem nonempty_iInf_affineSubspace {ι : Sort*} (K : ι → AffineSubspace k P)
    (hne : (⋂ i, (K i : Set P)).Nonempty) :
    ((iInf K : AffineSubspace k P) : Set P).Nonempty := by
  simpa only [AffineSubspace.coe_iInf] using hne

/-- The direction of a nonempty intersection of affine subspaces is the intersection of their
directions. -/
theorem direction_iInf_of_nonempty {ι : Sort*} (K : ι → AffineSubspace k P)
    (hne : ((iInf K : AffineSubspace k P) : Set P).Nonempty) :
    (iInf K).direction = ⨅ i, (K i).direction := by
  obtain ⟨p, hp⟩ := hne
  exact direction_iInf_of_mem_iInf K p hp

/-- Given a common point `s` of a family of affine subspaces `K i`, their intersection equals
`mk' s (⨅ i, (K i).direction)`. -/
theorem iInf_eq_mk'_iInf_direction {ι : Sort*} (K : ι → AffineSubspace k P)
    {s : P} (hs : ∀ i, s ∈ K i) :
    iInf K = mk' s (⨅ i, (K i).direction) := by
  rw [← direction_iInf_of_mem K s hs, mk'_eq ((mem_iInf_iff K s).mpr hs)]

end Intersection

section Codimension

/-- The codimension of an affine subspace `K` in an affine space `P` modeled on `V`, defined as
`Module.finrank F V - Module.finrank F K.direction`. -/
noncomputable def affineCodim {F V P : Type*} [Ring F] [AddCommGroup V] [Module F V]
    [AffineSpace V P] (K : AffineSubspace F P) : ℕ :=
  Module.finrank F V - Module.finrank F K.direction

/-- Definitional expansion of `affineCodim`. -/
theorem affineCodim_def {F V P : Type*} [Ring F] [AddCommGroup V] [Module F V]
    [AffineSpace V P] (K : AffineSubspace F P) :
    affineCodim K = Module.finrank F V - Module.finrank F K.direction :=
  rfl

/-- In a finite-dimensional affine space over a division ring, the dimension and codimension of
any affine subspace sum to the ambient dimension. -/
theorem finrank_direction_add_affineCodim {F V P : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [AffineSpace V P] [FiniteDimensional F V] (K : AffineSubspace F P) :
    Module.finrank F K.direction + affineCodim K = Module.finrank F V := by
  have hle : Module.finrank F K.direction ≤ Module.finrank F V :=
    Submodule.finrank_le K.direction
  rw [affineCodim_def]
  omega

/-- The top affine subspace has codimension `0`. -/
@[simp]
theorem affineCodim_top {F V P : Type*} [Ring F] [AddCommGroup V] [Module F V]
    [AffineSpace V P] : affineCodim (⊤ : AffineSubspace F P) = 0 := by
  rw [affineCodim_def, direction_top, finrank_top, Nat.sub_self]

/-- Over a nontrivial ring, the empty affine subspace has codimension equal to
`Module.finrank F V`. -/
@[simp]
theorem affineCodim_bot {F V P : Type*} [Ring F] [Nontrivial F]
    [AddCommGroup V] [Module F V] [AffineSpace V P] :
    affineCodim (⊥ : AffineSubspace F P) = Module.finrank F V := by
  rw [affineCodim_def, direction_bot, finrank_bot, Nat.sub_zero]

/-- The codimension of `mk' p d` is `Module.finrank F V - Module.finrank F d`. -/
@[simp]
theorem affineCodim_mk' {F V P : Type*} [Ring F] [AddCommGroup V] [Module F V]
    [AffineSpace V P] (p : P) (d : Submodule F V) :
    affineCodim (mk' p d) = Module.finrank F V - Module.finrank F d := by
  rw [affineCodim_def, direction_mk']

/-- Containment of affine subspaces reverses codimension: if `K ≤ K'`, then
`affineCodim K' ≤ affineCodim K`. -/
theorem affineCodim_le_affineCodim_of_le {F V P : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [AffineSpace V P] [FiniteDimensional F V] {K K' : AffineSubspace F P}
    (h : K ≤ K') : affineCodim K' ≤ affineCodim K := by
  have hdir : Module.finrank F K.direction ≤ Module.finrank F K'.direction :=
    Submodule.finrank_mono (direction_le h)
  rw [affineCodim_def, affineCodim_def]
  omega

/-- If a linear variety `K` (nonempty affine subspace) is contained in an affine subspace `K'` of
the same codimension, then `K = K'`. -/
theorem eq_of_le_of_affineCodim_eq {F V P : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [AffineSpace V P] [FiniteDimensional F V] {K K' : AffineSubspace F P}
    (hne : (K : Set P).Nonempty) (hle : K ≤ K')
    (hcodim : affineCodim K = affineCodim K') : K = K' := by
  have h1 := finrank_direction_add_affineCodim K
  have h2 := finrank_direction_add_affineCodim K'
  have hdir : K.direction = K'.direction :=
    Submodule.eq_of_le_of_finrank_eq (direction_le hle) (by omega)
  exact eq_of_direction_eq_of_nonempty_of_le hdir hne hle

end Codimension



section SolutionSpace

variable {m n F : Type*} [CommRing F] [Fintype n]

/-- The affine subspace of solutions to the linear system `A *ᵥ x = b`. -/
def solAffineSubspace (A : Matrix m n F) (b : m → F) : AffineSubspace F (n → F) where
  carrier := {x | A *ᵥ x = b}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add] at hp₁ hp₂ hp₃ ⊢
    rw [mulVec_add, mulVec_smul, mulVec_sub, hp₁, hp₂, hp₃, sub_self, smul_zero, zero_add]

/-- Definitional expansion of `solAffineSubspace`. -/
theorem solAffineSubspace_def (A : Matrix m n F) (b : m → F) :
    solAffineSubspace A b =
      { carrier := {x | A *ᵥ x = b}
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
          simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add] at hp₁ hp₂ hp₃ ⊢
          rw [mulVec_add, mulVec_smul, mulVec_sub, hp₁, hp₂, hp₃, sub_self, smul_zero,
            zero_add] } :=
  rfl

/-- Coercing `solAffineSubspace A b` to a set yields `{x | A *ᵥ x = b}`. -/
@[simp, grind =]
theorem coe_solAffineSubspace (A : Matrix m n F) (b : m → F) :
    (solAffineSubspace A b : Set (n → F)) = {x | A *ᵥ x = b} :=
  rfl

/-- A vector `x` lies in `solAffineSubspace A b` if and only if `A *ᵥ x = b`. -/
@[simp, grind =]
theorem mem_solAffineSubspace_iff (A : Matrix m n F) (b : m → F) (x : n → F) :
    x ∈ solAffineSubspace A b ↔ A *ᵥ x = b :=
  Iff.rfl

/-- The solution space `solAffineSubspace A b` is nonempty if and only if `b` belongs to the
column range of `A.mulVecLin`. -/
theorem solAffineSubspace_nonempty_iff (A : Matrix m n F) (b : m → F) :
    (solAffineSubspace A b : Set (n → F)).Nonempty ↔ b ∈ LinearMap.range A.mulVecLin :=
  Iff.rfl

/-- The solution space `solAffineSubspace A 0` of a homogeneous system coincides with the kernel
submodule `LinearMap.ker A.mulVecLin` coerced to an affine subspace. -/
theorem solAffineSubspace_zero_eq_ker (A : Matrix m n F) :
    solAffineSubspace A 0 =
      ((LinearMap.ker A.mulVecLin : Submodule F (n → F)) : AffineSubspace F (n → F)) := by
  ext x
  simp only [mem_solAffineSubspace_iff, Submodule.mem_toAffineSubspace, LinearMap.mem_ker,
    mulVecLin_apply]

/-- The direction of the homogeneous solution space `solAffineSubspace A 0` is
`LinearMap.ker A.mulVecLin`. -/
@[simp]
theorem direction_solAffineSubspace_zero (A : Matrix m n F) :
    (solAffineSubspace A 0).direction = LinearMap.ker A.mulVecLin := by
  rw [solAffineSubspace_zero_eq_ker, Submodule.toAffineSubspace_direction]

/-- For any particular solution `s ∈ solAffineSubspace A b`, the solution space equals
`AffineSubspace.mk' s (LinearMap.ker A.mulVecLin)`. -/
theorem solAffineSubspace_eq_mk'_of_mem (A : Matrix m n F) (b : m → F) {s : n → F}
    (hs : s ∈ solAffineSubspace A b) :
    solAffineSubspace A b = AffineSubspace.mk' s (LinearMap.ker A.mulVecLin) := by
  ext x
  simp only [mem_solAffineSubspace_iff, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
    mulVecLin_apply, mulVec_sub]
  refine ⟨fun hx ↦ by rw [hx, hs, sub_self], fun hx ↦ ?_⟩
  rw [sub_eq_zero] at hx
  rw [hx, hs]

/-- If `solAffineSubspace A b` is nonempty, then its direction is `LinearMap.ker A.mulVecLin`. -/
theorem direction_solAffineSubspace_of_nonempty (A : Matrix m n F) (b : m → F)
    (hne : (solAffineSubspace A b : Set (n → F)).Nonempty) :
    (solAffineSubspace A b).direction = LinearMap.ker A.mulVecLin := by
  obtain ⟨s, hs⟩ := hne
  rw [solAffineSubspace_eq_mk'_of_mem A b hs, AffineSubspace.direction_mk']

/-- Left multiplication by an invertible square matrix `C` preserves the solution space of a
linear system `A *ᵥ x = b`. -/
theorem solAffineSubspace_mul_left_of_isUnit [Fintype m] [DecidableEq m]
    {C : Matrix m m F} (hC : IsUnit C) (A : Matrix m n F) (b : m → F) :
    solAffineSubspace (C * A) (C *ᵥ b) = solAffineSubspace A b := by
  obtain ⟨u, rfl⟩ := hC
  ext x
  simp only [mem_solAffineSubspace_iff, ← mulVec_mulVec]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx]⟩
  have h := congrArg (fun v ↦ (u⁻¹ : (Matrix m m F)ˣ).val *ᵥ v) hx
  simpa only [mulVec_mulVec, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, one_mulVec] using h

/-- If two consistent systems have the same solution space, then their homogeneous solution spaces
are equal. -/
theorem solAffineSubspace_eq_direction_eq {m₂ : Type*}
    {A : Matrix m n F} {b : m → F} {A' : Matrix m₂ n F} {b' : m₂ → F}
    (hne : (solAffineSubspace A b : Set (n → F)).Nonempty)
    (heq : solAffineSubspace A b = solAffineSubspace A' b') :
    solAffineSubspace A 0 = solAffineSubspace A' 0 := by
  obtain ⟨s, hs⟩ := hne
  have hs' : s ∈ solAffineSubspace A' b' := heq ▸ hs
  have hmk : AffineSubspace.mk' s (LinearMap.ker A.mulVecLin) =
      AffineSubspace.mk' s (LinearMap.ker A'.mulVecLin) := by
    rw [← solAffineSubspace_eq_mk'_of_mem A b hs, heq, solAffineSubspace_eq_mk'_of_mem A' b' hs']
  have hker := direction_eq_of_mk'_eq hmk
  rw [solAffineSubspace_zero_eq_ker A, solAffineSubspace_zero_eq_ker A', hker]

/-- If two consistent systems have the same solution space, then the kernels of `A.mulVecLin` and
`A'.mulVecLin` coincide. -/
theorem ker_mulVecLin_eq_of_solAffineSubspace_eq {m₂ : Type*}
    {A : Matrix m n F} {b : m → F} {A' : Matrix m₂ n F} {b' : m₂ → F}
    (hne : (solAffineSubspace A b : Set (n → F)).Nonempty)
    (heq : solAffineSubspace A b = solAffineSubspace A' b') :
    LinearMap.ker A.mulVecLin = LinearMap.ker A'.mulVecLin := by
  have h0 := solAffineSubspace_eq_direction_eq hne heq
  simpa only [direction_solAffineSubspace_zero] using congrArg AffineSubspace.direction h0

end SolutionSpace

section FieldRank

variable {m n F : Type*} [Field F] [Fintype n]

/-- Over a field, the homogeneous solution space `solAffineSubspace A 0` has dimension
`Fintype.card n - A.rank`. -/
theorem finrank_solAffineSubspace_zero (A : Matrix m n F) :
    Module.finrank F (solAffineSubspace A 0).direction = Fintype.card n - A.rank := by
  rw [direction_solAffineSubspace_zero]
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at h
  omega

/-- **Kronecker–Capelli theorem**: `A *ᵥ x = b` has a solution if and only if `A` and the
augmented matrix `fromCols A (replicateCol (Fin 1) b)` have the same rank. -/
theorem solAffineSubspace_nonempty_iff_rank_eq (A : Matrix m n F) (b : m → F) :
    (solAffineSubspace A b : Set (n → F)).Nonempty ↔
      A.rank = (fromCols A (replicateCol (Fin 1) b)).rank := by
  classical
  let M : Matrix m (n ⊕ Fin 1) F := fromCols A (replicateCol (Fin 1) b)
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.range M.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨Sum.elim x 0, ?_⟩
    simp only [mulVecLin_apply, M, fromCols_mulVec_sumElim, mulVec_zero, add_zero]
  have hb_mem : b ∈ LinearMap.range M.mulVecLin := by
    refine ⟨Sum.elim 0 (fun _ ↦ (1 : F)), ?_⟩
    simp only [mulVecLin_apply, M, fromCols_mulVec_sumElim, mulVec_zero, zero_add]
    ext i
    simp [mulVec, dotProduct]
  have hle_sup : LinearMap.range M.mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ Submodule.span F {b} := by
    rintro _ ⟨y, rfl⟩
    have hsplit : M *ᵥ y = A *ᵥ (y ∘ Sum.inl) + y (Sum.inr 0) • b := by
      have h1 : M *ᵥ y = A *ᵥ (y ∘ Sum.inl) + replicateCol (Fin 1) b *ᵥ (y ∘ Sum.inr) := by
        simpa only [M] using fromCols_mulVec A (replicateCol (Fin 1) b) y
      have h2 : replicateCol (Fin 1) b *ᵥ (y ∘ Sum.inr) = y (Sum.inr 0) • b := by
        ext i
        simp [mulVec, dotProduct, mul_comm]
      rw [h1, h2]
    rw [mulVecLin_apply, hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨y ∘ Sum.inl, rfl⟩)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  rw [solAffineSubspace_nonempty_iff]
  refine ⟨fun hb ↦ ?_, fun hrank ↦ ?_⟩
  · have hsup : LinearMap.range A.mulVecLin ⊔ Submodule.span F {b} =
        LinearMap.range A.mulVecLin :=
      sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hb))
    have hrange : LinearMap.range A.mulVecLin = LinearMap.range M.mulVecLin :=
      le_antisymm hle (hle_sup.trans_eq hsup)
    rw [Matrix.rank, Matrix.rank, hrange]
  · have hrange : LinearMap.range A.mulVecLin = LinearMap.range M.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hle hrank
    rwa [hrange]

/-- If `(A, b)` is an equational representation of a linear variety `K`, then `A.rank` equals
`affineCodim K`. -/
theorem rank_eq_affineCodim_of_eq_solAffineSubspace {A : Matrix m n F} {b : m → F}
    {K : AffineSubspace F (n → F)} (hne : (K : Set (n → F)).Nonempty)
    (hK : K = solAffineSubspace A b) :
    A.rank = affineCodim K := by
  subst hK
  rw [affineCodim_def, direction_solAffineSubspace_of_nonempty A b hne,
    Module.finrank_fintype_fun_eq_card]
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at h
  omega

/-- If two consistent systems have the same solution space, then their coefficient matrices have
the same rank. -/
theorem solAffineSubspace_eq_rank_eq {m₂ : Type*}
    {A : Matrix m n F} {b : m → F} {A' : Matrix m₂ n F} {b' : m₂ → F}
    (hne : (solAffineSubspace A b : Set (n → F)).Nonempty)
    (heq : solAffineSubspace A b = solAffineSubspace A' b') :
    A.rank = A'.rank := by
  have h1 := rank_eq_affineCodim_of_eq_solAffineSubspace hne rfl
  have h2 := rank_eq_affineCodim_of_eq_solAffineSubspace (heq ▸ hne) rfl
  rw [h1, h2, heq]

/-- **Repaired equational submatrix reduction**: if `A *ᵥ x = b` is consistent and the row
restriction `A.submatrix r id` preserves the rank of `A`, then `A.submatrix r id *ᵥ x = b ∘ r`
has the exact same solution space as `A *ᵥ x = b`. -/
theorem solAffineSubspace_submatrix_of_rank_eq {κ : Type*} (A : Matrix m n F) (b : m → F)
    (r : κ → m) (hne : (solAffineSubspace A b : Set (n → F)).Nonempty)
    (hrank : (A.submatrix r id).rank = A.rank) :
    solAffineSubspace A b = solAffineSubspace (A.submatrix r id) (b ∘ r) := by
  have hle : solAffineSubspace A b ≤ solAffineSubspace (A.submatrix r id) (b ∘ r) := by
    intro x hx
    simp only [mem_solAffineSubspace_iff] at hx ⊢
    ext i
    simp only [mulVec, dotProduct, submatrix_apply, id_eq, Function.comp_apply]
    exact congrFun hx (r i)
  refine eq_of_le_of_affineCodim_eq hne hle ?_
  have hne' : (solAffineSubspace (A.submatrix r id) (b ∘ r) : Set (n → F)).Nonempty :=
    hne.mono hle
  rw [← rank_eq_affineCodim_of_eq_solAffineSubspace hne rfl,
    ← rank_eq_affineCodim_of_eq_solAffineSubspace hne' rfl, hrank]

/-- Finset-indexed specialization of `solAffineSubspace_submatrix_of_rank_eq`: if
`A *ᵥ x = b` is consistent and the rows indexed by `R : Finset m` satisfy
`(A.submatrix (fun i : R ↦ (i : m)) id).rank = A.rank`, then restricting the system to `R`
preserves the solution space. -/
theorem solAffineSubspace_submatrix_finset_of_rank_eq (A : Matrix m n F) (b : m → F)
    (R : Finset m) (hne : (solAffineSubspace A b : Set (n → F)).Nonempty)
    (hrank : (A.submatrix (fun i : R ↦ (i : m)) id).rank = A.rank) :
    solAffineSubspace A b =
      solAffineSubspace (A.submatrix (fun i : R ↦ (i : m)) id) (fun i : R ↦ b i) :=
  solAffineSubspace_submatrix_of_rank_eq A b (fun i : R ↦ (i : m)) hne hrank

/-- Counterexample showing that the literal statement of Corollary `cor:ArbitraryFullRank` does
not hold without the assumption `R.card = A.rank` (or `(A.submatrix ...).rank = A.rank`): for
`A = (1 : Matrix (Fin 2) (Fin 2) ℚ)`, `b = 0`, and `R = {0}`, `K = solAffineSubspace A b` is a
proper linear variety and `A[R|)` has full row rank `1`, yet
`solAffineSubspace A b ≠ solAffineSubspace (A.submatrix (fun i : R ↦ (i : Fin 2)) id) ...`. -/
theorem cor_arbitraryFullRank_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℚ := 1
    let b : Fin 2 → ℚ := 0
    let R : Finset (Fin 2) := {0}
    (solAffineSubspace A b : Set (Fin 2 → ℚ)).Nonempty ∧
      solAffineSubspace A b ≠ ⊤ ∧
      R.Nonempty ∧
      (A.submatrix (fun i : R ↦ (i : Fin 2)) id).rank = R.card ∧
      solAffineSubspace A b ≠
        solAffineSubspace (A.submatrix (fun i : R ↦ (i : Fin 2)) id) (fun i : R ↦ b i) := by
  intro A b R
  refine ⟨⟨0, by simp [A, b]⟩, ?_, ⟨0, by simp [R]⟩, ?_, ?_⟩
  · intro htop
    have hmem : (![1, 0] : Fin 2 → ℚ) ∈ solAffineSubspace A b := by
      rw [htop]
      exact AffineSubspace.mem_top ℚ (Fin 2 → ℚ) _
    simp only [mem_solAffineSubspace_iff, one_mulVec, A, b] at hmem
    have h0 := congrFun hmem 0
    simp at h0
  · have hli : LinearIndependent ℚ (A.submatrix (fun i : R ↦ (i : Fin 2)) id).row := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hi0 : (i : Fin 2) = 0 := Finset.mem_singleton.mp i.2
      have h0 := congrFun hg 0
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row_apply, submatrix_apply, id_eq,
        Pi.zero_apply] at h0
      have hsum : ∑ x : R, g x * A (x : Fin 2) 0 = g ⟨0, Finset.mem_singleton_self 0⟩ := by
        rw [Finset.univ_unique, Finset.sum_singleton]
        change g ⟨0, Finset.mem_singleton_self 0⟩ * (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = _
        simp
      rw [hsum] at h0
      have hsub : i = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext hi0
      simpa only [hsub] using h0
    rw [hli.rank_matrix, Fintype.card_coe]
  · intro heq
    have hmem : (![0, 1] : Fin 2 → ℚ) ∈
        solAffineSubspace (A.submatrix (fun i : R ↦ (i : Fin 2)) id) (fun i : R ↦ b i) := by
      simp only [mem_solAffineSubspace_iff]
      ext ⟨i, hi⟩
      have hi0 : i = 0 := Finset.mem_singleton.mp hi
      subst hi0
      simp [mulVec, dotProduct, A, b]
    rw [← heq, mem_solAffineSubspace_iff, one_mulVec] at hmem
    have h1 := congrFun hmem 1
    simp [b] at h1

/-- Every consistent system `A *ᵥ x = b` with finitely many rows admits a row subset `R` of size
`A.rank` such that `A[R|)` has full row rank and the restricted system has the exact same
solution space. -/
theorem exists_rowSubset_fullRank_solAffineSubspace [Finite m] (A : Matrix m n F) (b : m → F)
    (hne : (solAffineSubspace A b : Set (n → F)).Nonempty) :
    ∃ R : Finset m,
      R.card = A.rank ∧
      (A.submatrix (fun i : R ↦ (i : m)) id).rank = R.card ∧
      solAffineSubspace A b =
        solAffineSubspace (A.submatrix (fun i : R ↦ (i : m)) id) (fun i : R ↦ b i) := by
  classical
  have : Fintype m := Fintype.ofFinite m
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' F A.row
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let R : Finset m := Finset.univ.image a
  let e : κ ≃ R :=
    { toFun := fun k ↦ ⟨a k, Finset.mem_image_of_mem a (Finset.mem_univ k)⟩
      invFun := fun i ↦ (Finset.mem_image.mp i.2).choose
      left_inv := fun k ↦
        ha (Finset.mem_image.mp (Finset.mem_image_of_mem a (Finset.mem_univ k))).choose_spec.2
      right_inv := fun i ↦ Subtype.ext (Finset.mem_image.mp i.2).choose_spec.2 }
  have hli_R : LinearIndependent F (A.submatrix (fun i : R ↦ (i : m)) id).row :=
    (linearIndependent_equiv e).mp hli
  have hspan_R : Submodule.span F (Set.range fun i : R ↦ A i) =
      Submodule.span F (Set.range A.row) := by
    have hset : Set.range (fun i : R ↦ A i) = Set.range (A.row ∘ a) := by
      ext v
      exact ⟨fun ⟨i, hi⟩ ↦
          ⟨e.symm i, (congrArg (fun x : R ↦ A x.1) (e.apply_symm_apply i)).trans hi⟩,
        fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩⟩
    rw [hset]
    exact hspan
  have hrank_R : (A.submatrix (fun i : R ↦ (i : m)) id).rank = R.card := by
    simpa only [Fintype.card_coe] using hli_R.rank_matrix
  have hcard : R.card = A.rank := by
    have hfin : Module.finrank F (Submodule.span F (Set.range fun i : R ↦ A i)) = Fintype.card R :=
      (linearIndependent_iff_card_eq_finrank_span.mp (linearIndependent_equiv e |>.mp hli)).symm
    rw [A.rank_eq_finrank_span_row, ← hspan_R, Fintype.card_coe] at *
    exact hfin.symm
  exact ⟨R, hcard, hrank_R, solAffineSubspace_submatrix_finset_of_rank_eq A b R hne
    (hrank_R.trans hcard)⟩

/-- When `solAffineSubspace A b` is proper (`≠ ⊤`), the full-rank row subset `R` produced by
`exists_rowSubset_fullRank_solAffineSubspace` is nonempty. -/
theorem exists_nonempty_rowSubset_fullRank_solAffineSubspace [Finite m] (A : Matrix m n F)
    (b : m → F) (hne : (solAffineSubspace A b : Set (n → F)).Nonempty)
    (hne_top : solAffineSubspace A b ≠ ⊤) :
    ∃ R : Finset m,
      R.Nonempty ∧
      R.card = A.rank ∧
      (A.submatrix (fun i : R ↦ (i : m)) id).rank = R.card ∧
      solAffineSubspace A b =
        solAffineSubspace (A.submatrix (fun i : R ↦ (i : m)) id) (fun i : R ↦ b i) := by
  obtain ⟨R, hcard, hrank, hsol⟩ := exists_rowSubset_fullRank_solAffineSubspace A b hne
  have hpos : 0 < R.card := by
    rw [hcard, rank_eq_affineCodim_of_eq_solAffineSubspace hne rfl]
    by_contra h0
    have hcodim0 : affineCodim (solAffineSubspace A b) = 0 := by omega
    have htop := eq_of_le_of_affineCodim_eq hne le_top
      (hcodim0.trans affineCodim_top.symm)
    exact hne_top htop
  exact ⟨R, Finset.card_pos.mp hpos, hcard, hrank, hsol⟩

end FieldRank

section EquivFullRank

open Module

private lemma map_dotProductEquiv_range_transpose {m n F : Type*} [Field F]
    [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n F) :
    Submodule.map (dotProductEquiv F n).toLinearMap (LinearMap.range Mᵀ.mulVecLin) =
      (LinearMap.ker M.mulVecLin).dualAnnihilator := by
  let e : (n → F) ≃ₗ[F] Dual F (n → F) := dotProductEquiv F n
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, ⟨y, rfl⟩, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    rw [LinearMap.mem_ker, mulVecLin_apply] at hx
    change (Mᵀ *ᵥ y) ⬝ᵥ x = 0
    rw [mulVec_transpose, ← dotProduct_mulVec, hx, dotProduct_zero]
  · have h1 : finrank F (Submodule.map (dotProductEquiv F n).toLinearMap
        (LinearMap.range Mᵀ.mulVecLin)) = M.rank := by
      rw [(Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq.symm,
        ← Matrix.rank, rank_transpose]
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker M.mulVecLin)
    have h3 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [← Matrix.rank] at h3
    rw [h1]
    omega

private lemma range_transpose_mulVecLin_eq_of_ker_eq {m₁ m₂ n F : Type*} [Field F]
    [Fintype m₁] [Fintype m₂] [Fintype n]
    {A : Matrix m₁ n F} {A' : Matrix m₂ n F}
    (hker : LinearMap.ker A.mulVecLin = LinearMap.ker A'.mulVecLin) :
    LinearMap.range Aᵀ.mulVecLin = LinearMap.range A'ᵀ.mulVecLin := by
  classical
  let e : (n → F) ≃ₗ[F] Dual F (n → F) := dotProductEquiv F n
  have heq : Submodule.map e.toLinearMap (LinearMap.range Aᵀ.mulVecLin) =
      Submodule.map e.toLinearMap (LinearMap.range A'ᵀ.mulVecLin) := by
    rw [map_dotProductEquiv_range_transpose A, map_dotProductEquiv_range_transpose A', hker]
  exact Submodule.map_injective_of_injective e.injective heq

/-- General two-index-type form of invertible equivalence for full-row-rank equational
representations: if `∅ ≠ AS(A, b) = AS(A', b')` where `A` and `A'` have full row rank, then
there exist mutually inverse matrices `C : Matrix m₂ m₁ F` and `D : Matrix m₁ m₂ F` with
`C * A = A'` and `C *ᵥ b = b'`. -/
theorem exists_mul_eq_of_solAffineSubspace_eq {m₁ m₂ n F : Type*} [Field F]
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂] [Fintype n]
    {A : Matrix m₁ n F} {b : m₁ → F} {A' : Matrix m₂ n F} {b' : m₂ → F}
    (hne : (solAffineSubspace A b : Set (n → F)).Nonempty)
    (heq : solAffineSubspace A b = solAffineSubspace A' b')
    (hA : A.rank = Fintype.card m₁) (hA' : A'.rank = Fintype.card m₂) :
    ∃ (C : Matrix m₂ m₁ F) (D : Matrix m₁ m₂ F),
      C * D = 1 ∧ D * C = 1 ∧ C * A = A' ∧ C *ᵥ b = b' := by
  classical
  have hker := ker_mulVecLin_eq_of_solAffineSubspace_eq hne heq
  have hrange := range_transpose_mulVecLin_eq_of_ker_eq hker
  obtain ⟨G, hG⟩ := exists_mul_eq_of_range_le (L := Aᵀ) (L' := A'ᵀ) fun j ↦ by
    rw [hrange]
    exact col_mem_range_mulVecLin A'ᵀ j
  obtain ⟨H, hH⟩ := exists_mul_eq_of_range_le (L := A'ᵀ) (L' := Aᵀ) fun i ↦ by
    rw [← hrange]
    exact col_mem_range_mulVecLin Aᵀ i
  let C : Matrix m₂ m₁ F := Gᵀ
  let D : Matrix m₁ m₂ F := Hᵀ
  have hCA : C * A = A' := by
    rw [← transpose_inj, transpose_mul, transpose_transpose]
    exact hG
  have hDA' : D * A' = A := by
    rw [← transpose_inj, transpose_mul, transpose_transpose]
    exact hH
  have hCD : C * D = 1 := by
    have hinj : Function.Injective A'ᵀ.mulVec := by
      rw [← rank_eq_card_iff_mulVec_injective, rank_transpose, hA']
    have hmul : A'ᵀ * (C * D)ᵀ = A'ᵀ * (1 : Matrix m₂ m₂ F) := by
      rw [← transpose_mul, Matrix.mul_assoc, hDA', hCA, Matrix.mul_one]
    have ht := mul_left_cancel_of_mulVec_injective hinj hmul
    simpa only [transpose_transpose, transpose_one] using congrArg Matrix.transpose ht
  have hDC : D * C = 1 := by
    have hinj : Function.Injective Aᵀ.mulVec := by
      rw [← rank_eq_card_iff_mulVec_injective, rank_transpose, hA]
    have hmul : Aᵀ * (D * C)ᵀ = Aᵀ * (1 : Matrix m₁ m₁ F) := by
      rw [← transpose_mul, Matrix.mul_assoc, hCA, hDA', Matrix.mul_one]
    have ht := mul_left_cancel_of_mulVec_injective hinj hmul
    simpa only [transpose_transpose, transpose_one] using congrArg Matrix.transpose ht
  obtain ⟨s, hs⟩ := hne
  have hs' : s ∈ solAffineSubspace A' b' := heq ▸ hs
  have hCb : C *ᵥ b = b' := by
    rw [SetLike.mem_coe, mem_solAffineSubspace_iff] at hs
    rw [mem_solAffineSubspace_iff] at hs'
    rw [← hs, mulVec_mulVec, hCA, hs']
  exact ⟨C, D, hCD, hDC, hCA, hCb⟩

/-- If two full-row-rank systems `A *ᵥ x = b` and `A' *ᵥ x = b'` of the same row type `m` have
the same nonempty solution space, then there exists an invertible square matrix `C` with
`IsUnit C.det`, `C * A = A'`, and `C *ᵥ b = b'`. -/
theorem exists_isUnit_det_mul_eq_of_solAffineSubspace_eq {m n F : Type*} [Field F]
    [Fintype m] [DecidableEq m] [Fintype n]
    {A A' : Matrix m n F} {b b' : m → F}
    (hne : (solAffineSubspace A b : Set (n → F)).Nonempty)
    (heq : solAffineSubspace A b = solAffineSubspace A' b')
    (hA : A.rank = Fintype.card m) (hA' : A'.rank = Fintype.card m) :
    ∃ C : Matrix m m F, IsUnit C.det ∧ C * A = A' ∧ C *ᵥ b = b' := by
  obtain ⟨C, D, hCD, hDC, hCA, hCb⟩ :=
    exists_mul_eq_of_solAffineSubspace_eq hne heq hA hA'
  have hu : IsUnit C := ⟨⟨C, D, hCD, hDC⟩, rfl⟩
  exact ⟨C, (isUnit_iff_isUnit_det C).mp hu, hCA, hCb⟩

end EquivFullRank



section EquationalExistence

/-- Every nonempty affine subspace `K` of `n → F` (with `F` a field and `n` finite) admits a
full-row-rank equational representation `(A, b)` with `affineCodim K` rows and
`A.rank = affineCodim K`. -/
theorem exists_fullRank_eq_solAffineSubspace {n F : Type*} [Field F] [Fintype n]
    (K : AffineSubspace F (n → F)) (hne : (K : Set (n → F)).Nonempty) :
    ∃ (A : Matrix (Fin (affineCodim K)) n F) (b : Fin (affineCodim K) → F),
      K = solAffineSubspace A b ∧ A.rank = affineCodim K := by
  classical
  obtain ⟨s, hs⟩ := hne
  have hfin_dual : Module.finrank F K.direction.dualAnnihilator = affineCodim K := by
    have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq K.direction
    have h2 := finrank_direction_add_affineCodim K
    omega
  let bas : Module.Basis (Fin (affineCodim K)) F K.direction.dualAnnihilator :=
    Module.finBasisOfFinrankEq F K.direction.dualAnnihilator hfin_dual
  let A : Matrix (Fin (affineCodim K)) n F := Matrix.of fun i j ↦ (bas i).1 (Pi.single j 1)
  let b : Fin (affineCodim K) → F := A *ᵥ s
  have hmul : ∀ (i : Fin (affineCodim K)) (v : n → F), (A *ᵥ v) i = (bas i).1 v := by
    intro i v
    have hv : v = ∑ j : n, v j • Pi.single j (1 : F) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, A, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hker : LinearMap.ker A.mulVecLin = K.direction := by
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := K.direction)]
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_dualCoannihilator]
    refine ⟨fun hv φ hφ ↦ ?_, fun hv ↦ funext fun i ↦ (hmul i v).trans (hv _ (bas i).2)⟩
    have hrepr : (∑ i : Fin (affineCodim K), bas.repr ⟨φ, hφ⟩ i • (bas i).1) = φ := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congrArg Subtype.val (bas.sum_repr ⟨φ, hφ⟩)
    rw [← hrepr, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [LinearMap.smul_apply, smul_eq_mul, ← hmul i v]
    rw [Matrix.mulVecLin_apply] at hv
    rw [congrFun hv i, Pi.zero_apply, mul_zero]
  have hs_sol : s ∈ solAffineSubspace A b := rfl
  have hK : K = solAffineSubspace A b := by
    rw [solAffineSubspace_eq_mk'_of_mem A b hs_sol, hker, mk'_eq hs]
  refine ⟨A, b, hK, ?_⟩
  exact rank_eq_affineCodim_of_eq_solAffineSubspace ⟨s, hs⟩ hK

/-- Every linear variety `K` in `n → F` (`F` a field, `n` finite) has an equational
representation `(A, b)` with `K = solAffineSubspace A b`. -/
theorem exists_eq_solAffineSubspace {n F : Type*} [Field F] [Fintype n]
    (K : AffineSubspace F (n → F)) (hne : (K : Set (n → F)).Nonempty) :
    ∃ (m : ℕ) (A : Matrix (Fin m) n F) (b : Fin m → F), K = solAffineSubspace A b :=
  let ⟨A, b, hK, _⟩ := exists_fullRank_eq_solAffineSubspace K hne
  ⟨affineCodim K, A, b, hK⟩

end EquationalExistence

section LinearImages

variable {k W₁ W₂ : Type*} [Ring k] [AddCommGroup W₁] [Module k W₁]
  [AddCommGroup W₂] [Module k W₂]

/-- The image of an affine subspace `K` under `T.toAffineMap` coerced to a set equals `T '' K`. -/
theorem coe_map_toAffineMap (K : AffineSubspace k W₁) (T : W₁ →ₗ[k] W₂) :
    (K.map T.toAffineMap : Set W₂) = T '' (K : Set W₁) :=
  rfl

/-- Mapping a translated subspace `mk' s V` along `T.toAffineMap` yields `mk' (T s) (V.map T)`. -/
theorem map_toAffineMap (T : W₁ →ₗ[k] W₂) (s : W₁) (V : Submodule k W₁) :
    (mk' s V).map T.toAffineMap = mk' (T s) (V.map T) := by
  rw [map_mk', LinearMap.coe_toAffineMap, LinearMap.toAffineMap_linear]

/-- The direction of the image of `K` under a linear map `T` is `K.direction.map T`. -/
theorem direction_map_linearMap (K : AffineSubspace k W₁) (T : W₁ →ₗ[k] W₂) :
    (K.map T.toAffineMap).direction = K.direction.map T := by
  rw [map_direction, LinearMap.toAffineMap_linear]

/-- The image of a linear variety (nonempty affine subspace) under a linear map is a linear
variety. -/
theorem nonempty_map_toAffineMap (K : AffineSubspace k W₁) (T : W₁ →ₗ[k] W₂)
    (hne : (K : Set W₁).Nonempty) :
    ((K.map T.toAffineMap : AffineSubspace k W₂) : Set W₂).Nonempty := by
  rw [coe_map_toAffineMap]
  exact hne.image T

end LinearImages



section LinearChangeOfVariables

/-- Applying an invertible `n × n` matrix `C` transforms the solution space of `A *ᵥ x = b` into
the solution space of `(A * C⁻¹) *ᵥ y = b`. -/
theorem solAffineSubspace_map_mulVecLin {m n F : Type*} [CommRing F] [Fintype n] [DecidableEq n]
    (A : Matrix m n F) (b : m → F) {C : Matrix n n F} (hC : IsUnit C.det) :
    (solAffineSubspace A b).map C.mulVecLin.toAffineMap = solAffineSubspace (A * C⁻¹) b := by
  ext y
  rw [AffineSubspace.mem_map, mem_solAffineSubspace_iff]
  refine ⟨?_, fun hy ↦ ⟨C⁻¹ *ᵥ y, ?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_solAffineSubspace_iff] at hx
    rw [LinearMap.coe_toAffineMap, mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc,
      nonsing_inv_mul C hC, Matrix.mul_one, hx]
  · rw [mem_solAffineSubspace_iff, mulVec_mulVec]
    exact hy
  · rw [LinearMap.coe_toAffineMap, mulVecLin_apply, mulVec_mulVec, mul_nonsing_inv C hC,
      one_mulVec]

/-- Applying an invertible `n × n` matrix `C` preserves the affine codimension of any affine
subspace of `n → F`. -/
theorem affineCodim_map_mulVecLin {n F : Type*} [Field F] [Fintype n] [DecidableEq n]
    (K : AffineSubspace F (n → F)) {C : Matrix n n F} (hC : IsUnit C.det) :
    affineCodim (K.map C.mulVecLin.toAffineMap) = affineCodim K := by
  have hbij : Function.Bijective C.mulVecLin :=
    ⟨mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det C).mpr hC),
      fun y ↦ ⟨C⁻¹ *ᵥ y, by rw [mulVecLin_apply, mulVec_mulVec, mul_nonsing_inv C hC, one_mulVec]⟩⟩
  let e : (n → F) ≃ₗ[F] (n → F) := LinearEquiv.ofBijective C.mulVecLin hbij
  have hdir : (K.map C.mulVecLin.toAffineMap).direction = K.direction.map e.toLinearMap := by
    rw [direction_map_linearMap]
    rfl
  rw [affineCodim_def, affineCodim_def, hdir,
    ← (Submodule.equivMapOfInjective e.toLinearMap e.injective K.direction).finrank_eq]

/-- Replacing `A` by `A * C⁻¹` for an invertible `n × n` matrix `C` preserves the codimension of
`solAffineSubspace A b`. -/
theorem affineCodim_solAffineSubspace_mul_inv {m n F : Type*} [Field F] [Fintype n]
    [DecidableEq n] (A : Matrix m n F) (b : m → F) {C : Matrix n n F} (hC : IsUnit C.det) :
    affineCodim (solAffineSubspace (A * C⁻¹) b) = affineCodim (solAffineSubspace A b) := by
  rw [← solAffineSubspace_map_mulVecLin A b hC, affineCodim_map_mulVecLin _ hC]

end LinearChangeOfVariables



section CoordinateProjections

/-- The `f`-projection `π_f : (E₁ → F) →ₗ[F] (E₂ → F)` sending `x` to `fun a ↦ x (f a)`.
When `f` is the subtype inclusion `E' → E` for `E' ⊆ E`, this is the standard coordinate
projection `π_E^{E'}`. -/
def linearCoordProj (F : Type*) {E₁ E₂ : Type*} [Semiring F] (f : E₂ → E₁) :
    (E₁ → F) →ₗ[F] E₂ → F :=
  LinearMap.funLeft F F f

/-- Definitional expansion of `linearCoordProj`. -/
theorem linearCoordProj_def (F : Type*) {E₁ E₂ : Type*} [Semiring F] (f : E₂ → E₁) :
    linearCoordProj F f = LinearMap.funLeft F F f :=
  rfl

/-- Evaluation of `linearCoordProj` at a coordinate `a : E₂`. -/
@[simp, grind =]
theorem linearCoordProj_apply {F : Type*} {E₁ E₂ : Type*} [Semiring F] (f : E₂ → E₁)
    (x : E₁ → F) (a : E₂) : linearCoordProj F f x a = x (f a) :=
  rfl

/-- The coordinate projection along the identity map is the identity linear map. -/
@[simp]
theorem linearCoordProj_id (F : Type*) {E : Type*} [Semiring F] :
    linearCoordProj F (_root_.id : E → E) = LinearMap.id :=
  rfl

/-- Composition law for coordinate projections. -/
theorem linearCoordProj_comp (F : Type*) {E₁ E₂ E₃ : Type*} [Semiring F] (f₁ : E₂ → E₁)
    (f₂ : E₃ → E₂) :
    linearCoordProj F (f₁ ∘ f₂) =
      (linearCoordProj F f₂).comp (linearCoordProj F f₁) :=
  rfl

/-- If `f : E₂ → E₁` is injective, then the coordinate projection `linearCoordProj F f` is
surjective. -/
theorem linearCoordProj_surjective_of_injective {F : Type*} {E₁ E₂ : Type*} [Semiring F]
    {f : E₂ → E₁} (hf : Function.Injective f) :
    Function.Surjective (linearCoordProj F f) :=
  LinearMap.funLeft_surjective_of_injective F F f hf

/-- The standard projection `(E → F) →ₗ[F] (S → F)` onto a subset `S : Set E` is surjective. -/
theorem linearCoordProj_subtype_surjective (F : Type*) {E : Type*} [Semiring F] (S : Set E) :
    Function.Surjective (linearCoordProj F ((↑) : S → E)) :=
  linearCoordProj_surjective_of_injective Subtype.val_injective

/-- For a finite index type `E` over a commutative semiring `F`, the dual basis of
`Pi.basisFun F E` consists of the coordinate projection functionals `LinearMap.proj i`. -/
theorem coe_dualBasis_piBasisFun (F : Type*) {E : Type*} [CommSemiring F] [Finite E]
    [DecidableEq E] :
    ⇑((Pi.basisFun F E).dualBasis) = (LinearMap.proj : E → Module.Dual F (E → F)) := by
  funext i
  refine LinearMap.ext fun v ↦ ?_
  simp only [Module.Basis.coe_dualBasis, Module.Basis.coord_apply, Pi.basisFun_repr,
    LinearMap.proj_apply]

end CoordinateProjections



section CoordinateProjections

/-- The affine `f`-projection `(E₁ → F) →ᵃ[F] (E₂ → F)` induced by `linearCoordProj F f`. -/
def affineCoordProj (F : Type*) {E₁ E₂ : Type*} [Ring F] (f : E₂ → E₁) :
    (E₁ → F) →ᵃ[F] E₂ → F :=
  (linearCoordProj F f).toAffineMap

/-- Definitional expansion of `affineCoordProj`. -/
theorem affineCoordProj_def (F : Type*) {E₁ E₂ : Type*} [Ring F] (f : E₂ → E₁) :
    affineCoordProj F f = (linearCoordProj F f).toAffineMap :=
  rfl

/-- Evaluation of `affineCoordProj` at a coordinate `a : E₂`. -/
@[simp, grind =]
theorem affineCoordProj_apply {F : Type*} {E₁ E₂ : Type*} [Ring F] (f : E₂ → E₁)
    (x : E₁ → F) (a : E₂) : affineCoordProj F f x a = x (f a) :=
  rfl

/-- The linear part of `affineCoordProj F f` is `linearCoordProj F f`. -/
@[simp]
theorem affineCoordProj_linear (F : Type*) {E₁ E₂ : Type*} [Ring F] (f : E₂ → E₁) :
    (affineCoordProj F f).linear = linearCoordProj F f :=
  rfl

/-- If `f : E₂ → E₁` is injective, then `affineCoordProj F f` is surjective. -/
theorem affineCoordProj_surjective_of_injective {F : Type*} {E₁ E₂ : Type*} [Ring F]
    {f : E₂ → E₁} (hf : Function.Injective f) :
    Function.Surjective (affineCoordProj F f) :=
  linearCoordProj_surjective_of_injective hf

end CoordinateProjections


end Papers.arxiv_2512_21098
