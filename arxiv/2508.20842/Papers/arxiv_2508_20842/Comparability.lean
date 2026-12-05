module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Khairnar, Sanjay More, "On Generalized
   Rickart $*$-rings", arXiv:2508.20842 (v1), https://arxiv.org/abs/2508.20842. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.StarAlgebra.FordSqrt
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Star.Rat
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Papers.arxiv_2508_20842.Defs
public import Papers.arxiv_2508_20842.WeaklyGeneralized

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Parallelogram Law, Position $p'$, Very Orthogonality, and Comparability

This module formalizes Section 4 (lines 554–731) of Anil Khairnar and Sanjay More, *"On Generalized
Rickart $*$-rings"* (`arXiv:2508.20842v1`), in Lean under standard Lean axioms: the equivalence
between the parallelogram law and equivalence of projections in position $p'$, index-$1$ lattice
meet and join formulas, properties of very orthogonal projections, matrix witnesses over
$\mathbb{Z}_3$, and counterexamples and sharp repairs for the generalized-projection lattice claims.

## Main declarations

* `Papers.arxiv_2508_20842.HasParallelogramLaw.projEquiv_of_inPositionPPrime`,
  `Papers.arxiv_2508_20842.hasParallelogramLaw_of_inPositionPPrime`,
  `Papers.arxiv_2508_20842.hasParallelogramLaw_iff_inPositionPPrime`: unconditional equivalence
  between the parallelogram law and $e \sim f$ for all projections $e, f$ in position $p'$.
* `Papers.arxiv_2508_20842.isRickartStarRing_iff_isWeaklyRickartStarRing`,
  `Papers.arxiv_2508_20842.isLUB_add_of_isRightProj`,
  `Papers.arxiv_2508_20842.isGLB_sub_of_isLeftProj`,
  `Papers.arxiv_2508_20842.hasParallelogramLaw_of_isRickartStarRing`,
  `Papers.arxiv_2508_20842.inPositionPPrime_of_isGenLeftProj_isGenRightProj`,
  `Papers.arxiv_2508_20842.inPositionPPrime_iff_isLeftProj_isRightProj`,
  `Papers.arxiv_2508_20842.inPositionPPrime_iff_of_isIdempotentCentral`,
  `Papers.arxiv_2508_20842.hasPartialComparability_of_isRickartStarRing`,
  `Papers.arxiv_2508_20842.hasPartialComparability_of_isIdempotentCentral`: index-$1$ lattice
  join/meet formulas, unconditional converse from generalized projections of $e f$ to position
  $p'$, and sharp repaired comparability theorems for Rickart and abelian $*$-rings.
* `Papers.arxiv_2508_20842.AreVeryOrthogonal.orthogonal_and_genProj_and_corner_zero`,
  `Papers.arxiv_2508_20842.areVeryOrthogonal_of_orthogonal_of_isIdempotentCentral`,
  `Papers.arxiv_2508_20842.zmod12_two_six_no_central_proj`: consequences of very orthogonality,
  automatic very orthogonality in abelian/commutative $*$-rings, and the $\mathbb{Z}_{12}$ analysis.
* `Papers.arxiv_2508_20842.zmod3MatE`, `Papers.arxiv_2508_20842.zmod3MatF`,
  `Papers.arxiv_2508_20842.isWeaklyRickartStarRing_zmod3Matrix`,
  `Papers.arxiv_2508_20842.zmod3Matrix_orthogonal_not_veryOrthogonal`,
  `Papers.arxiv_2508_20842.zmod3Matrix_not_projEquiv_e_f`,
  `Papers.arxiv_2508_20842.zmod3Matrix_inPositionPPrime_e_f`,
  `Papers.arxiv_2508_20842.zmod3Matrix_not_hasParallelogramLaw`,
  `Papers.arxiv_2508_20842.zmod3Matrix_not_hasGenComparability`,
  `Papers.arxiv_2508_20842.zmod3Matrix_not_hasPartialComparability`: $M_2(\mathbb{Z}_3)$ with
  transpose involution and its projection incomparability and non-equivalence witnesses.
* `Papers.arxiv_2508_20842.R6Subalgebra`,
  `Papers.arxiv_2508_20842.instIsGenRickartStarRingR6Subalgebra`,
  `Papers.arxiv_2508_20842.not_isRickartStarRing_r6Subalgebra`,
  `Papers.arxiv_2508_20842.r6Subalgebra_genLeftProj_equiv_genRightProj`,
  `Papers.arxiv_2508_20842.counterexample_parallelogramLaw_genRickart`,
  `Papers.arxiv_2508_20842.counterexample_inPositionPPrime_genProj_genRickart`,
  `Papers.arxiv_2508_20842.counterexample_partialComparability_genRickart`: the $6$-dimensional
  $\mathbb{Q}$-$*$-subalgebra of $M_2(\mathbb{Q}[\varepsilon])$ separating generalized Rickart
  $*$-rings with $\mathrm{GLP}(x) \sim \mathrm{GRP}(x)$ from the parallelogram law, the forward
  direction of the position-$p'$ characterization, and partial comparability.

## Source correspondence

* `OnGeneralizedRickartrings.tex` (`arXiv:2508.20842v1`):
  * Section 4, Proposition 4.1 (lines 558–564): repaired in
    `hasParallelogramLaw_of_isRickartStarRing` (and `hasParallelogramLaw_of_isIdempotentCentral`),
    with counterexample `counterexample_parallelogramLaw_genRickart`.
  * Section 4, Proposition 4.2, `\label{s3pr5}` (lines 568–584): unconditional `(2) => (1)` in
    `inPositionPPrime_of_isGenLeftProj_isGenRightProj`, repaired equivalence in
    `inPositionPPrime_iff_isLeftProj_isRightProj` and `inPositionPPrime_iff_of_isIdempotentCentral`,
    with `(1) => (2)` counterexample `counterexample_inPositionPPrime_genProj_genRickart`.
  * Section 4, Proposition 4.3 (lines 586–613): `hasParallelogramLaw_iff_inPositionPPrime`.
  * Section 4, Proposition 4.4 (lines 618–626):
    `AreVeryOrthogonal.orthogonal_and_genProj_and_corner_zero`.
  * Section 4, Example 4.5 (lines 628–633): `isCentralProjection_zmod12_iff`,
    `zmod12_two_six_no_central_proj`, `areVeryOrthogonal_of_orthogonal_of_commRing`, and genuine
    projection witness `zmod3Matrix_orthogonal_not_veryOrthogonal`.
  * Section 4, Proposition 4.6 (lines 638–650): repaired in
    `hasPartialComparability_of_isRickartStarRing` and
    `hasPartialComparability_of_isIdempotentCentral`, with counterexample
    `counterexample_partialComparability_genRickart`.
  * Section 4, Example 4.7 (lines 652–692): `zmod3Matrix_not_projEquiv_e_f`.
  * Section 4, Example 4.8 (lines 694–730): `zmod3Matrix_pairwise_incomparable`,
    `zmod3Matrix_inPositionPPrime_e_f`, `zmod3Matrix_not_hasParallelogramLaw`,
    `zmod3Matrix_not_hasGenComparability`, `zmod3Matrix_not_hasPartialComparability`.

## Formalization Notes

1. **Section 4, Propositions 4.1, 4.2, and 4.6 (`arXiv:2508.20842v1`, lines
   558–584 and 638–650)**: The proofs in `arXiv:2508.20842v1` replace the classical Rickart
   index-$1$ identities $e \vee f = f + \mathrm{RP}(e(1 - f))$ and
   $e \wedge f = e - \mathrm{LP}(e(1 - f))$ with $\mathrm{GRP}$ and $\mathrm{GLP}$, and in
   Proposition 4.6 treat $x = e a f \neq 0$ as forcing $\mathrm{GRP}(x) \neq 0$. When $e(1 - f)$ or
   $e a f$ is nonzero nilpotent, $\mathrm{GRP}$ and $\mathrm{GLP}$ vanish at exponent $n = 2$:
   `R6Subalgebra` is a generalized Rickart $*$-ring with $\mathrm{GLP}(x) \sim \mathrm{GRP}(x)$ for
   all $x$ that fails the parallelogram law, `(1) => (2)` of Proposition 4.2, and partial
   comparability. Proposition 4.3 and `(2) => (1)` of Proposition 4.2 hold unconditionally, while
   Propositions 4.1, 4.2, and 4.6 hold for Rickart $*$-rings and abelian $*$-rings.
2. **Section 4, Example 4.5 (`arXiv:2508.20842v1`, lines 628–633)**: In $\mathbb{Z}_{12}$, $2$ and
   $6$ satisfy $2 \cdot 6 = 0$ and admit no separating central projection, but neither is idempotent
   ($2^2 = 4$, $6^2 = 0$), and in every abelian unital $*$-ring orthogonal projections are very
   orthogonal (`h = e`). A genuine projection witness is $e = E_{11}$ and $1 - e = E_{22}$ in
   $M_2(\mathbb{Z}_3)$ (`zmod3Matrix_orthogonal_not_veryOrthogonal`).
-/

public section

namespace Papers.arxiv_2508_20842

/-! ### 1. Unconditional Equivalence of the Parallelogram Law and Position $p'$ -/

section ParallelogramAndPositionPPrime
variable {R : Type*} [Ring R] [StarRing R]

/-- If a unital $*$-ring $R$ satisfies the parallelogram law, then any two bundled $*$-projections
$e, f$ in position $p'$ are Murray–von Neumann $*$-equivalent ($e \sim f$). -/
theorem HasParallelogramLaw.projEquiv_of_inPositionPPrime (h : HasParallelogramLaw R)
    {e f : StarProjection R} (hef : InPositionPPrime e f) : ProjEquiv (e : R) (f : R) := by
  rw [hasParallelogramLaw_def] at h
  obtain ⟨hm, hj⟩ := inPositionPPrime_iff.mp hef
  simpa only [StarProjection.coe_bot, sub_zero, StarProjection.coe_top,
    StarProjection.coe_compl, sub_sub_cancel] using h e f.compl ⊥ ⊤ hm hj

/-- If every pair of bundled $*$-projections in position $p'$ in a unital $*$-ring $R$ is
$*$-equivalent, then $R$ satisfies the parallelogram law. -/
theorem hasParallelogramLaw_of_inPositionPPrime
    (hPos : ∀ e f : StarProjection R, InPositionPPrime e f → ProjEquiv (e : R) (f : R)) :
    HasParallelogramLaw R := by
  rw [hasParallelogramLaw_def]
  intro e f m j hm hj
  have hm_b := hm.1
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq] at hm_b
  obtain ⟨hme, hmf⟩ := hm_b
  have hj_b := hj.1
  simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq] at hj_b
  obtain ⟨hej, hfj⟩ := hj_b
  let E : StarProjection R := StarProjection.subOfLE hme
  let F : StarProjection R := StarProjection.subOfLE hfj
  have hEe : E ≤ e := by
    rw [StarProjection.le_def, StarProjection.coe_subOfLE, sub_mul, e.mul_self,
      ← StarProjection.le_def.mp hme]
  have hEm : (E : R) * (m : R) = 0 := by
    rw [StarProjection.coe_subOfLE, sub_mul, ← StarProjection.le_iff_mul_left.mp hme,
      m.mul_self, sub_self]
  have hfFc : f ≤ F.compl := by
    rw [StarProjection.le_def, StarProjection.coe_compl, StarProjection.coe_subOfLE,
      mul_sub, mul_one, mul_sub, ← StarProjection.le_def.mp hfj, f.mul_self, sub_self, sub_zero]
  have hP : InPositionPPrime E F := by
    rw [inPositionPPrime_iff]
    refine ⟨⟨fun _ _ ↦ bot_le, fun g hg ↦ ?_⟩, ⟨fun _ _ ↦ le_top, fun u hu ↦ ?_⟩⟩
    · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq] at hg
      obtain ⟨hgE, hgFc⟩ := hg
      have hge : g ≤ e := hgE.trans hEe
      have hgj : g ≤ j := hge.trans hej
      have hgf : g ≤ f := by
        rw [StarProjection.le_def]
        have h1 : (g : R) = (g : R) * (1 - ((j : R) - (f : R))) := hgFc
        rwa [mul_sub, mul_one, mul_sub, ← StarProjection.le_def.mp hgj, sub_sub_cancel] at h1
      have hgm : g ≤ m := hm.2 (by
        simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
          forall_eq]; exact ⟨hge, hgf⟩)
      have hg0 : (g : R) = 0 := by
        calc (g : R) = (g : R) * (m : R) := hgm
          _ = ((g : R) * (E : R)) * (m : R) := by rw [← StarProjection.le_def.mp hgE]
          _ = (g : R) * ((E : R) * (m : R)) := mul_assoc _ _ _
          _ = 0 := by rw [hEm, mul_zero]
      exact le_of_eq (StarProjection.ext hg0)
    · simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq] at hu
      obtain ⟨hEu, hFcu⟩ := hu
      have hfu : f ≤ u := hfFc.trans hFcu
      have hmu : m ≤ u := hmf.trans hfu
      have heu : e ≤ u := by
        rw [StarProjection.le_def]
        have h1 : (e : R) - (m : R) = ((e : R) - (m : R)) * (u : R) := hEu
        rw [sub_mul, ← StarProjection.le_def.mp hmu] at h1
        exact sub_left_injective h1
      have hju : j ≤ u := hj.2 (by
        simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
          forall_eq]; exact ⟨heu, hfu⟩)
      have hu1 : (u : R) = 1 := by
        have h1 : 1 - ((j : R) - (f : R)) = (1 - ((j : R) - (f : R))) * (u : R) := hFcu
        rw [sub_mul, one_mul, sub_mul, ← StarProjection.le_def.mp hju,
          ← StarProjection.le_def.mp hfu] at h1
        exact (sub_left_injective h1).symm
      exact le_of_eq (StarProjection.ext hu1).symm
  simpa only [E, F, StarProjection.coe_subOfLE] using hPos E F hP

/-- Unconditional characterization of the parallelogram law in any unital $*$-ring $R$: $R$
satisfies the parallelogram law if and only if every pair of projections in position $p'$ is
Murray–von Neumann $*$-equivalent. -/
theorem hasParallelogramLaw_iff_inPositionPPrime :
    HasParallelogramLaw R ↔
      ∀ e f : StarProjection R, InPositionPPrime e f → ProjEquiv (e : R) (f : R) :=
  ⟨fun h _ _ hef ↦ h.projEquiv_of_inPositionPPrime hef, hasParallelogramLaw_of_inPositionPPrime⟩

end ParallelogramAndPositionPPrime

/-! ### 2. Index-$1$ Lattice Formulas and Sharp Repaired Propositions 4.1, 4.2, and 4.6 -/

section IndexOneRepairs
variable {R : Type*} [Ring R] [StarRing R]

/-- Every unital Rickart $*$-ring is a weakly Rickart $*$-ring: if $r(x) = g R$ for a
$*$-projection $g$, then $1 - g$ is the index-$1$ right projection $\mathrm{RP}(x)$. -/
theorem isWeaklyRickartStarRing_of_isRickartStarRing [IsRickartStarRing R] :
    IsWeaklyRickartStarRing R where
  exists_isRightProj x := by
    obtain ⟨g, hg, hEq⟩ := IsRickartStarRing.exists_rightAnnElem_eq x
    refine ⟨1 - g, isRightProj_iff.mpr ⟨hg.one_sub, ?_, fun y hy ↦ ?_⟩⟩
    · have hg_mem : g ∈ rightAnnElem x := by rw [hEq]; exact ⟨1, mul_one g⟩
      rw [mem_rightAnnElem_iff] at hg_mem
      rw [mul_sub, mul_one, hg_mem, sub_zero]
    · have hy_mem : y ∈ Set.range (g * ·) := by rw [← hEq, mem_rightAnnElem_iff]; exact hy
      rcases hy_mem with ⟨z, rfl⟩
      rw [← mul_assoc, sub_mul, one_mul, hg.isIdempotentElem.eq, sub_self, zero_mul]

/-- Every unital weakly Rickart $*$-ring is a Rickart $*$-ring: if $e = \mathrm{RP}(x)$, then
$r(x) = (1 - e) R$. -/
theorem isRickartStarRing_of_isWeaklyRickartStarRing [IsWeaklyRickartStarRing R] :
    IsRickartStarRing R where
  exists_rightAnnElem_eq x := by
    obtain ⟨e, he⟩ := IsWeaklyRickartStarRing.exists_isRightProj x
    refine ⟨1 - e, he.isStarProjection.one_sub, ?_⟩
    have h1 : rightAnnElem x = rightAnnElem e := by
      simpa only [Semigroup.ppow_one] using he.rightAnnElem_eq
    rw [h1, rightAnnElem_eq_range_one_sub_mul he.isStarProjection.isIdempotentElem]

/-- In a unital $*$-ring, the Rickart and weakly Rickart conditions coincide. -/
theorem isRickartStarRing_iff_isWeaklyRickartStarRing :
    IsRickartStarRing R ↔ IsWeaklyRickartStarRing R :=
  ⟨fun _ ↦ isWeaklyRickartStarRing_of_isRickartStarRing,
    fun _ ↦ isRickartStarRing_of_isWeaklyRickartStarRing⟩

/-- Classical Rickart join formula: if $r$ is the index-$1$ right projection of $e(1 - f)$, then
$f + r$ is a $*$-projection and is the least upper bound $e \vee f$ in `StarProjection R`. -/
theorem isLUB_add_of_isRightProj {e f : StarProjection R} {r : R}
    (hr : IsRightProj ((e : R) * (1 - (f : R))) r) :
    ∃ hfr : IsStarProjection ((f : R) + r), IsLUB {e, f} ⟨(f : R) + r, hfr⟩ := by
  obtain ⟨hr_proj, hxr, hann⟩ := isRightProj_iff.mp hr
  have hrf : r * (f : R) = 0 := hann (f : R) <| by
    rw [mul_assoc, sub_mul, one_mul, f.mul_self, sub_self, mul_zero]
  have hfr0 : (f : R) * r = 0 := by
    simpa only [star_mul, hr_proj.isSelfAdjoint.star_eq, f.star_coe, star_zero] using
      congrArg star hrf
  refine ⟨f.isStarProjection.add hr_proj hfr0, ⟨?_, fun u hu ↦ ?_⟩⟩
  · simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, StarProjection.le_def]
    have her : (e : R) * r = (e : R) - (e : R) * (f : R) := by
      rwa [mul_sub, mul_one, sub_mul, mul_assoc, hfr0, mul_zero, sub_zero] at hxr
    exact ⟨by rw [StarProjection.coe_mk, mul_add, her, add_sub_cancel],
      by rw [StarProjection.coe_mk, mul_add, f.mul_self, hfr0, add_zero]⟩
  · simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, StarProjection.le_def] at hu ⊢
    obtain ⟨heu, hfu⟩ := hu
    have hru : r * (1 - (u : R)) = 0 := hann (1 - (u : R)) <| by
      have h1 : (e : R) * (1 - (f : R)) * (1 - (u : R)) =
          ((e : R) - (e : R) * (f : R)) - ((e : R) * (u : R) - (e : R) * ((f : R) * (u : R))) := by
        rw [mul_sub, mul_one, mul_sub, mul_one, sub_mul, mul_assoc]
      rw [h1, ← heu, ← hfu, sub_self]
    rw [mul_sub, mul_one, sub_eq_zero] at hru
    rw [StarProjection.coe_mk, add_mul, ← hfu, ← hru]

/-- Under `IsRightProj (e * (1 - f)) r`, any least upper bound $j = e \vee f$ satisfies
$j - f = r$. -/
theorem sub_eq_of_isLUB_of_isRightProj {e f j : StarProjection R} {r : R}
    (hj : IsLUB {e, f} j) (hr : IsRightProj ((e : R) * (1 - (f : R))) r) :
    (j : R) - (f : R) = r := by
  obtain ⟨_, hlub⟩ := isLUB_add_of_isRightProj hr
  rw [congrArg StarProjection.val (hj.unique hlub), add_sub_cancel_left]

/-- Classical Rickart meet formula: if $l$ is the index-$1$ left projection of $e(1 - f)$, then
$e - l$ is a $*$-projection and is the greatest lower bound $e \wedge f$ in `StarProjection R`. -/
theorem isGLB_sub_of_isLeftProj {e f : StarProjection R} {l : R}
    (hl : IsLeftProj ((e : R) * (1 - (f : R))) l) :
    ∃ hel : IsStarProjection ((e : R) - l), IsGLB {e, f} ⟨(e : R) - l, hel⟩ := by
  obtain ⟨hl_proj, hlx, hann⟩ := isLeftProj_iff.mp hl
  have hle_left : l = (e : R) * l := by
    have h0 : (1 - (e : R)) * l = 0 := hann (1 - (e : R)) <| by
      rw [← mul_assoc, sub_mul, one_mul, e.mul_self, sub_self, zero_mul]
    rwa [sub_mul, one_mul, sub_eq_zero] at h0
  have hle : (⟨l, hl_proj⟩ : StarProjection R) ≤ e :=
    StarProjection.le_iff_mul_left.mpr hle_left
  refine ⟨StarProjection.sub_isStarProjection_of_le hle, ⟨?_, fun k hk ↦ ?_⟩⟩
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, StarProjection.le_def]
    refine ⟨by rw [StarProjection.coe_mk, sub_mul, e.mul_self, ← StarProjection.le_def.mp hle], ?_⟩
    rw [← mul_assoc, ← StarProjection.le_def.mp hle, mul_sub, mul_one, mul_sub, mul_one] at hlx
    rw [StarProjection.coe_mk, sub_mul]
    exact sub_eq_sub_iff_sub_eq_sub.mp hlx.symm
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, StarProjection.le_def] at hk ⊢
    obtain ⟨hke, hkf⟩ := hk
    have hkl : (k : R) * l = 0 := hann (k : R) <| by
      rw [← mul_assoc, ← hke, mul_sub, mul_one, ← hkf, sub_self]
    rw [StarProjection.coe_mk, mul_sub, ← hke, hkl, sub_zero]

/-- Under `IsLeftProj (e * (1 - f)) l`, any greatest lower bound $m = e \wedge f$ satisfies
$e - m = l$. -/
theorem sub_eq_of_isGLB_of_isLeftProj {e f m : StarProjection R} {l : R}
    (hm : IsGLB {e, f} m) (hl : IsLeftProj ((e : R) * (1 - (f : R))) l) :
    (e : R) - (m : R) = l := by
  obtain ⟨_, hglb⟩ := isGLB_sub_of_isLeftProj hl
  rw [congrArg StarProjection.val (hm.unique hglb), sub_sub_cancel]

/-- Sharp repaired parallelogram-law criterion: in a unital Rickart $*$-ring $R$, if
$\mathrm{LP}(x) \sim \mathrm{RP}(x)$ for every $x \in R$, then $R$ satisfies the parallelogram
law. -/
theorem hasParallelogramLaw_of_isRickartStarRing [IsRickartStarRing R]
    (hEquiv : ∀ x l r : R, IsLeftProj x l → IsRightProj x r → ProjEquiv l r) :
    HasParallelogramLaw R := by
  let _ : IsWeaklyRickartStarRing R := isWeaklyRickartStarRing_of_isRickartStarRing
  rw [hasParallelogramLaw_def]
  intro e f m j hm hj
  obtain ⟨r, hr⟩ := IsWeaklyRickartStarRing.exists_isRightProj ((e : R) * (1 - (f : R)))
  obtain ⟨l, hl⟩ := IsWeaklyRickartStarRing.exists_isLeftProj ((e : R) * (1 - (f : R)))
  rw [sub_eq_of_isGLB_of_isLeftProj hm hl, sub_eq_of_isLUB_of_isRightProj hj hr]
  exact hEquiv _ l r hl hr

/-- Specialization of `hasParallelogramLaw_of_isRickartStarRing` when generalized left and right
projections of every element are Murray–von Neumann $*$-equivalent. -/
theorem hasParallelogramLaw_of_isRickartStarRing_of_genProj [IsRickartStarRing R]
    (hEquiv : ∀ x l r : R, IsGenLeftProj x l → IsGenRightProj x r → ProjEquiv l r) :
    HasParallelogramLaw R :=
  hasParallelogramLaw_of_isRickartStarRing fun x l r hl hr ↦
    hEquiv x l r hl.isGenLeftProj hr.isGenRightProj

/-- Unconditional sufficiency for position $p'$: in any unital $*$-ring $R$, if $e$ is a
generalized left projection of $e f$ and $f$ is a generalized right projection of $e f$, then
$e$ and $f$ are in position $p'$. -/
theorem inPositionPPrime_of_isGenLeftProj_isGenRightProj {e f : StarProjection R}
    (hl : IsGenLeftProj ((e : R) * (f : R)) (e : R))
    (hr : IsGenRightProj ((e : R) * (f : R)) (f : R)) : InPositionPPrime e f := by
  obtain ⟨n₁, hl₁⟩ := hl; obtain ⟨n₂, hr₂⟩ := hr
  rw [inPositionPPrime_iff]
  refine ⟨⟨fun _ _ ↦ bot_le, fun g hg ↦ ?_⟩, ⟨fun _ _ ↦ le_top, fun u hu ↦ ?_⟩⟩
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, StarProjection.le_def, StarProjection.coe_compl] at hg
    obtain ⟨hge, hgfc⟩ := hg
    have hgf : (g : R) * (f : R) = 0 := by
      have h1 : (g : R) * (1 - (f : R)) * (f : R) = (g : R) * (f : R) := by rw [← hgfc]
      rw [mul_assoc, sub_mul, one_mul, f.mul_self, sub_self, mul_zero] at h1
      exact h1.symm
    have hg_prod : (g : R) * ((e : R) * (f : R)) = 0 := by rw [← mul_assoc, ← hge, hgf]
    have hg_pow : (g : R) * Semigroup.ppow ((e : R) * (f : R)) n₁ = 0 := by
      rw [← mem_leftAnnElem_iff]
      refine leftAnnElem_ppow_mono one_le ?_
      simpa only [mem_leftAnnElem_iff, Semigroup.ppow_one] using hg_prod
    exact le_of_eq (StarProjection.ext (hge.trans (hl₁.mul_eq_zero_of_mul_ppow hg_pow)))
  · simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq] at hu
    obtain ⟨heu, hfcu⟩ := hu
    have he_c : (e : R) * (u.compl : R) = 0 := by
      rw [StarProjection.coe_compl, mul_sub, mul_one, ← StarProjection.le_def.mp heu, sub_self]
    have hf_c : (f : R) * (u.compl : R) = (u.compl : R) := by
      have huc : u.compl ≤ f := by
        simpa only [StarProjection.compl_compl] using StarProjection.compl_le_compl_iff.mpr hfcu
      exact (StarProjection.le_iff_mul_left.mp huc).symm
    have hprod : ((e : R) * (f : R)) * (u.compl : R) = 0 := by rw [mul_assoc, hf_c, he_c]
    have hpow : Semigroup.ppow ((e : R) * (f : R)) n₂ * (u.compl : R) = 0 := by
      rw [← mem_rightAnnElem_iff]
      refine rightAnnElem_ppow_mono one_le ?_
      simpa only [mem_rightAnnElem_iff, Semigroup.ppow_one] using hprod
    have hu1 : (u : R) = 1 :=
      (sub_eq_zero.mp (hf_c.symm.trans (hr₂.mul_eq_zero_of_ppow_mul hpow))).symm
    exact le_of_eq (StarProjection.ext hu1).symm

/-- Index-$1$ specialization of `inPositionPPrime_of_isGenLeftProj_isGenRightProj`. -/
theorem inPositionPPrime_of_isLeftProj_isRightProj {e f : StarProjection R}
    (hl : IsLeftProj ((e : R) * (f : R)) (e : R))
    (hr : IsRightProj ((e : R) * (f : R)) (f : R)) : InPositionPPrime e f :=
  inPositionPPrime_of_isGenLeftProj_isGenRightProj hl.isGenLeftProj hr.isGenRightProj

/-- Sharp repaired position-$p'$ characterization in a unital Rickart $*$-ring $R$: $e$ and $f$
are in position $p'$ if and only if $\mathrm{LP}(e f) = e$ and $\mathrm{RP}(e f) = f$. -/
theorem inPositionPPrime_iff_isLeftProj_isRightProj [IsRickartStarRing R]
    {e f : StarProjection R} :
    InPositionPPrime e f ↔
      IsLeftProj ((e : R) * (f : R)) (e : R) ∧ IsRightProj ((e : R) * (f : R)) (f : R) := by
  refine ⟨fun hef ↦ ?_, fun ⟨hl, hr⟩ ↦ inPositionPPrime_of_isLeftProj_isRightProj hl hr⟩
  let _ : IsWeaklyRickartStarRing R := isWeaklyRickartStarRing_of_isRickartStarRing
  obtain ⟨hm, hj⟩ := inPositionPPrime_iff.mp hef
  have hx : (e : R) * (1 - (f.compl : R)) = (e : R) * (f : R) := by
    rw [StarProjection.coe_compl, sub_sub_cancel]
  obtain ⟨l, hl⟩ := IsWeaklyRickartStarRing.exists_isLeftProj ((e : R) * (1 - (f.compl : R)))
  obtain ⟨r, hr⟩ := IsWeaklyRickartStarRing.exists_isRightProj ((e : R) * (1 - (f.compl : R)))
  have hl_eq : (e : R) = l := by
    simpa only [StarProjection.coe_bot, sub_zero] using sub_eq_of_isGLB_of_isLeftProj hm hl
  have hr_eq : (f : R) = r := by
    simpa only [StarProjection.coe_top, StarProjection.coe_compl, sub_sub_cancel] using
      sub_eq_of_isLUB_of_isRightProj hj hr
  rw [← hx]; exact ⟨hl_eq ▸ hl, hr_eq ▸ hr⟩

/-- In an abelian unital $*$-ring (`Ring.IsIdempotentCentral`), projections $e, f$ are in position
$p'$ if and only if $\mathrm{GLP}(e f) = e$ and $\mathrm{GRP}(e f) = f$ (both equivalent to
$e = f$). -/
theorem inPositionPPrime_iff_of_isIdempotentCentral [Ring.IsIdempotentCentral R]
    {e f : StarProjection R} :
    InPositionPPrime e f ↔
      IsGenLeftProj ((e : R) * (f : R)) (e : R) ∧ IsGenRightProj ((e : R) * (f : R)) (f : R) := by
  refine ⟨fun hef ↦ ?_, fun ⟨hl, hr⟩ ↦ inPositionPPrime_of_isGenLeftProj_isGenRightProj hl hr⟩
  obtain ⟨hm, hj⟩ := inPositionPPrime_iff.mp hef
  have hcomm : Commute (e : R) (f.compl : R) :=
    Ring.IsIdempotentCentral.commute_of_isIdempotentElem e.isStarProjection.isIdempotentElem _
  have hm0 : (e : R) * (1 - (f : R)) = 0 := by
    simpa only [StarProjection.coe_bot, StarProjection.coe_mk, StarProjection.coe_compl] using
      (congrArg StarProjection.val (hm.unique (StarProjection.isGLB_of_commute hcomm))).symm
  have hj1 : (e : R) + (1 - (f : R)) - (e : R) * (1 - (f : R)) = 1 := by
    simpa only [StarProjection.coe_top, StarProjection.coe_mk, StarProjection.coe_compl] using
      (congrArg StarProjection.val (hj.unique (StarProjection.isLUB_of_commute hcomm))).symm
  rw [hm0, sub_zero] at hj1
  have hef_eq : (e : R) = (f : R) := sub_eq_zero.mp <| add_left_cancel (a := (1 : R)) <| by
    calc 1 + ((e : R) - (f : R)) = (e : R) + (1 - (f : R)) := by abel
      _ = 1 + 0 := by rw [hj1, add_zero]
  rw [← hef_eq, e.mul_self]
  exact ⟨(IsStarProjection.isGenLeftProj_iff e.isStarProjection).mpr rfl,
    (IsStarProjection.isGenRightProj_iff e.isStarProjection).mpr rfl⟩

/-- Sharp repaired partial-comparability criterion: in a unital Rickart $*$-ring $R$, if
$\mathrm{RP}(x) \sim \mathrm{LP}(x)$ for all $x \in R$, then $R$ has partial comparability
($\mathrm{PC}$). -/
theorem hasPartialComparability_of_isRickartStarRing [IsRickartStarRing R]
    (hEquiv : ∀ x r l : R, IsRightProj x r → IsLeftProj x l → ProjEquiv r l) :
    HasPartialComparability R := by
  let _ : IsWeaklyRickartStarRing R := isWeaklyRickartStarRing_of_isRickartStarRing
  rw [hasPartialComparability_def]
  intro e f he hf ⟨a, ha⟩
  set x : R := e * a * f
  obtain ⟨f₀, hf₀⟩ := IsWeaklyRickartStarRing.exists_isRightProj x
  obtain ⟨e₀, he₀⟩ := IsWeaklyRickartStarRing.exists_isLeftProj x
  have hxf : x * f = x := by
    change e * a * f * f = e * a * f; rw [mul_assoc, hf.isIdempotentElem.eq]
  have hex : e * x = x := by
    change e * (e * a * f) = e * a * f; rw [← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq]
  have hf₀_le : f₀ = f₀ * f := (StarProjection.mk_le_mk hf₀.isStarProjection hf).mp <|
    hf₀.le_of_ppow_mul_eq hf le_rfl (by simpa only [Semigroup.ppow_one] using hxf)
  have he₀_le : e₀ = e₀ * e := (StarProjection.mk_le_mk he₀.isStarProjection he).mp <|
    he₀.le_of_mul_ppow_eq he le_rfl (by simpa only [Semigroup.ppow_one] using hex)
  have he₀_ne : e₀ ≠ 0 := by
    rintro rfl; have h1 := (isLeftProj_iff.mp he₀).2.1; rw [zero_mul] at h1; exact ha h1.symm
  have hf₀_ne : f₀ ≠ 0 := by
    rintro rfl; have h1 := (isRightProj_iff.mp hf₀).2.1; rw [mul_zero] at h1; exact ha h1.symm
  exact arePartiallyComparable_iff.mpr ⟨he, hf, e₀, f₀, he₀.isStarProjection,
    hf₀.isStarProjection, he₀_ne, hf₀_ne, he₀_le, hf₀_le, (hEquiv x f₀ e₀ hf₀ he₀).symm⟩

/-- Every abelian unital $*$-ring (`Ring.IsIdempotentCentral`) satisfies partial comparability
($\mathrm{PC}$). -/
theorem hasPartialComparability_of_isIdempotentCentral [Ring.IsIdempotentCentral R] :
    HasPartialComparability R := by
  rw [hasPartialComparability_def]
  intro e f he hf ⟨a, ha⟩
  have hcomm_fa : Commute f a :=
    Ring.IsIdempotentCentral.commute_of_isIdempotentElem hf.isIdempotentElem a
  have hcomm_ef : Commute e f :=
    Ring.IsIdempotentCentral.commute_of_isIdempotentElem he.isIdempotentElem f
  have hef_ne : e * f ≠ 0 := fun hef0 ↦
    ha (by rw [mul_assoc, ← hcomm_fa.eq, ← mul_assoc, hef0, zero_mul])
  have hp : IsStarProjection (e * f) := he.mul hf hcomm_ef
  refine arePartiallyComparable_iff.mpr ⟨he, hf, e * f, e * f, hp, hp, hef_ne, hef_ne, ?_, ?_,
    ProjEquiv.refl hp⟩
  · rw [mul_assoc, ← hcomm_ef.eq, ← mul_assoc, he.isIdempotentElem.eq]
  · rw [mul_assoc, hf.isIdempotentElem.eq]

end IndexOneRepairs

/-! ### 3. Very Orthogonal Projections and the $\mathbb{Z}_{12}$ Analysis -/

section VeryOrthogonal
variable {R : Type*} [Ring R] [StarRing R]

/-- Very orthogonal $*$-projections $e, f \in R$ are orthogonal ($e f = 0$). -/
theorem AreVeryOrthogonal.mul_eq_zero {e f : R} (hef : AreVeryOrthogonal e f) : e * f = 0 := by
  obtain ⟨_, _, h, hh, hhe, hhf⟩ := areVeryOrthogonal_iff.mp hef
  calc e * f = (h * e) * f := by rw [hhe]
    _ = e * (h * f) := by rw [hh.mul_comm e, mul_assoc]
    _ = 0 := by rw [hhf, mul_zero]

/-- If $e$ and $f$ are very orthogonal $*$-projections, then any generalized right projection of $e$
and any generalized left projection of $f$ multiply to $0$. -/
theorem AreVeryOrthogonal.genRightProj_mul_genLeftProj_eq_zero {e f e' f' : R}
    (hef : AreVeryOrthogonal e f) (he' : IsGenRightProj e e') (hf' : IsGenLeftProj f f') :
    e' * f' = 0 := by
  obtain ⟨he, hf, _⟩ := areVeryOrthogonal_iff.mp hef
  rw [(IsStarProjection.isGenRightProj_iff he).mp he',
    (IsStarProjection.isGenLeftProj_iff hf).mp hf']
  exact hef.mul_eq_zero

/-- If $e$ and $f$ are very orthogonal $*$-projections in $R$, then $e R f = 0$, i.e.,
$e a f = 0$ for every $a \in R$. -/
theorem AreVeryOrthogonal.mul_mid_eq_zero {e f : R} (hef : AreVeryOrthogonal e f) (a : R) :
    e * a * f = 0 := by
  obtain ⟨_, _, h, hh, hhe, hhf⟩ := areVeryOrthogonal_iff.mp hef
  calc e * a * f = (h * e) * a * f := by rw [hhe]
    _ = e * (h * a) * f := by rw [hh.mul_comm e]; simp only [mul_assoc]
    _ = e * a * (h * f) := by rw [hh.mul_comm a]; simp only [mul_assoc]
    _ = 0 := by rw [hhf, mul_zero]

/-- Combined consequences of very orthogonality for $*$-projections $e, f \in R$: $e f = 0$,
$\mathrm{GRP}(e) \mathrm{GLP}(f) = 0$, and $e R f = 0$. -/
theorem AreVeryOrthogonal.orthogonal_and_genProj_and_corner_zero {e f : R}
    (hef : AreVeryOrthogonal e f) :
    e * f = 0 ∧ (∀ e' f' : R, IsGenRightProj e e' → IsGenLeftProj f f' → e' * f' = 0) ∧
      ∀ a : R, e * a * f = 0 :=
  ⟨hef.mul_eq_zero, fun _ _ he' hf' ↦ hef.genRightProj_mul_genLeftProj_eq_zero he' hf',
    hef.mul_mid_eq_zero⟩

/-- In any abelian unital $*$-ring (`Ring.IsIdempotentCentral`), every pair of orthogonal
$*$-projections is very orthogonal (witnessed by the central projection $h = e$). -/
theorem areVeryOrthogonal_of_orthogonal_of_isIdempotentCentral [Ring.IsIdempotentCentral R]
    {e f : R} (he : IsStarProjection e) (hf : IsStarProjection f) (horth : e * f = 0) :
    AreVeryOrthogonal e f :=
  areVeryOrthogonal_iff.mpr ⟨he, hf, e, isCentralProjection_iff.mpr ⟨he,
    Semigroup.mem_center_iff.mpr fun x ↦
      (Ring.IsIdempotentCentral.commute_of_isIdempotentElem he.isIdempotentElem x).symm.eq⟩,
    he.isIdempotentElem.eq, horth⟩

/-- In any commutative unital $*$-ring, every pair of orthogonal $*$-projections is very
orthogonal. -/
theorem areVeryOrthogonal_of_orthogonal_of_commRing {C : Type*} [CommRing C] [StarRing C]
    {e f : C} (he : IsStarProjection e) (hf : IsStarProjection f) (horth : e * f = 0) :
    AreVeryOrthogonal e f :=
  areVeryOrthogonal_of_orthogonal_of_isIdempotentCentral he hf horth

/-- In $\mathbb{Z}_{12}$ with the identity involution, the central projections are precisely
$0, 1, 4, 9$. -/
theorem isCentralProjection_zmod12_iff (x : ZMod 12) :
    IsCentralProjection x ↔ x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 9 := by
  rw [isCentralProjection_iff, Semigroup.mem_center_iff]
  refine ⟨fun ⟨hx, _⟩ ↦ (isStarProjection_zmod_twelve_iff x).mp hx, fun hx ↦
    ⟨(isStarProjection_zmod_twelve_iff x).mpr hx, fun z ↦ mul_comm z x⟩⟩

/-- In $\mathbb{Z}_{12}$, $2 \cdot 6 = 0$, yet neither $2$ nor $6$ is a $*$-projection, and no
central projection $h \in \mathbb{Z}_{12}$ satisfies both $h \cdot 2 = 2$ and $h \cdot 6 = 0$. -/
theorem zmod12_two_six_no_central_proj :
    (2 : ZMod 12) * 6 = 0 ∧
      ¬ IsStarProjection (2 : ZMod 12) ∧
      ¬ IsStarProjection (6 : ZMod 12) ∧
      ¬ ∃ h : ZMod 12, IsCentralProjection h ∧ h * 2 = 2 ∧ h * 6 = 0 := by
  refine ⟨by decide, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
  · have h' := (isStarProjection_zmod_twelve_iff 2).mp h; revert h'; decide
  · have h' := (isStarProjection_zmod_twelve_iff 6).mp h; revert h'; decide
  · rintro ⟨h, hh, h2, h6⟩
    rcases (isCentralProjection_zmod12_iff h).mp hh with rfl | rfl | rfl | rfl <;>
      revert h2 h6 <;> decide

end VeryOrthogonal

/-! ### 4. Projection Non-Equivalence and Comparability Failures in $M_2(\mathbb{Z}_3)$ -/

section ZMod3MatrixExamples

/-- The matrix $e = \begin{bsmallmatrix} 1 & 0 \\ 0 & 0 \end{bsmallmatrix}$ in
$M_2(\mathbb{Z}_3)$. -/
def zmod3MatE : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Definitional unfolding of `zmod3MatE`. -/
theorem zmod3MatE_def :
    zmod3MatE = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ZMod 3) else 0 := by
  rfl

/-- The matrix $f = \begin{bsmallmatrix} 2 & 2 \\ 2 & 2 \end{bsmallmatrix}$ in
$M_2(\mathbb{Z}_3)$. -/
def zmod3MatF : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of fun _ _ ↦ 2

/-- Definitional unfolding of `zmod3MatF`. -/
theorem zmod3MatF_def : zmod3MatF = Matrix.of fun _ _ : Fin 2 ↦ (2 : ZMod 3) := by rfl

private theorem zmod3_sq_add_sq_eq_zero {u v : ZMod 3} (h : u * u + v * v = 0) :
    u = 0 ∧ v = 0 :=
  (by decide : ∀ x y : ZMod 3, x * x + y * y = 0 → x = 0 ∧ y = 0) u v h

private theorem zmod3_sq_ne_two (a : ZMod 3) : a * a ≠ 2 :=
  (by decide : ∀ x : ZMod 3, x * x ≠ 2) a

private theorem zmod3Matrix_ext_iff {A B : Matrix (Fin 2) (Fin 2) (ZMod 3)} :
    A = B ↔ A 0 0 = B 0 0 ∧ A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 ∧ A 1 1 = B 1 1 := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl, rfl⟩, fun ⟨h00, h01, h10, h11⟩ ↦ ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- Transpose involution on $M_2(\mathbb{Z}_3)$ is a proper involution (`star A * A = 0 → A = 0`),
because $-1$ is a non-square in $\mathbb{Z}_3$. -/
theorem isProperStar_zmod3Matrix :
    IsProperStar (Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
  have hstar : ∀ z : ZMod 3, star z = z := fun _ ↦ rfl
  refine ⟨fun {A} hA ↦ ?_⟩
  have h00 : A 0 0 * A 0 0 + A 1 0 * A 1 0 = 0 := by
    have h := congrFun (congrFun hA 0) 0
    simpa only [Matrix.mul_apply, Matrix.star_apply, hstar, Fin.sum_univ_two,
      Matrix.zero_apply] using h
  have h11 : A 0 1 * A 0 1 + A 1 1 * A 1 1 = 0 := by
    have h := congrFun (congrFun hA 1) 1
    simpa only [Matrix.mul_apply, Matrix.star_apply, hstar, Fin.sum_univ_two,
      Matrix.zero_apply] using h
  exact zmod3Matrix_ext_iff.mpr ⟨(zmod3_sq_add_sq_eq_zero h00).1, (zmod3_sq_add_sq_eq_zero h11).1,
    (zmod3_sq_add_sq_eq_zero h00).2, (zmod3_sq_add_sq_eq_zero h11).2⟩

/-- `zmod3MatE` is a $*$-projection in $M_2(\mathbb{Z}_3)$. -/
theorem zmod3Matrix_isStarProjection_e : IsStarProjection zmod3MatE := by
  rw [isStarProjection_iff', zmod3Matrix_ext_iff, zmod3Matrix_ext_iff]
  simp only [zmod3MatE_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
    and_self, ↓reduceIte, Nat.succ_succ_ne_one, and_false,
    Fin.one_eq_zero_iff, false_and, Matrix.star_apply]
  decide

/-- `zmod3MatF` is a $*$-projection in $M_2(\mathbb{Z}_3)$. -/
theorem zmod3Matrix_isStarProjection_f : IsStarProjection zmod3MatF := by
  rw [isStarProjection_iff', zmod3Matrix_ext_iff, zmod3Matrix_ext_iff]
  simp only [zmod3MatF_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.star_apply]
  decide

/-- Complete classification of $*$-projections in $M_2(\mathbb{Z}_3)$ with transpose involution:
there are exactly six $*$-projections, namely $0, 1, e, 1 - e, f, 1 - f$. -/
theorem isStarProjection_zmod3Matrix_iff (P : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    IsStarProjection P ↔
      P = 0 ∨ P = 1 ∨ P = zmod3MatE ∨ P = 1 - zmod3MatE ∨ P = zmod3MatF ∨ P = 1 - zmod3MatF := by
  have hstar : ∀ z : ZMod 3, star z = z := fun _ ↦ rfl
  refine ⟨fun hP ↦ ?_, ?_⟩
  · obtain ⟨hidem, hsym⟩ := isStarProjection_iff'.mp hP
    have h10 : P 1 0 = P 0 1 := by
      have h := (congrFun (congrFun hsym 1) 0).symm
      simpa only [Matrix.star_apply, hstar] using h
    have h00 : P 0 0 * P 0 0 + P 0 1 * P 0 1 = P 0 0 := by
      simpa only [Matrix.mul_apply, Fin.sum_univ_two, h10] using congrFun (congrFun hidem 0) 0
    have h01 : P 0 0 * P 0 1 + P 0 1 * P 1 1 = P 0 1 := by
      simpa only [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hidem 0) 1
    have h11 : P 0 1 * P 0 1 + P 1 1 * P 1 1 = P 1 1 := by
      simpa only [Matrix.mul_apply, Fin.sum_univ_two, h10] using congrFun (congrFun hidem 1) 1
    have hcases : (P 0 0 = 0 ∧ P 0 1 = 0 ∧ P 1 1 = 0) ∨
        (P 0 0 = 1 ∧ P 0 1 = 0 ∧ P 1 1 = 1) ∨
        (P 0 0 = 1 ∧ P 0 1 = 0 ∧ P 1 1 = 0) ∨
        (P 0 0 = 0 ∧ P 0 1 = 0 ∧ P 1 1 = 1) ∨
        (P 0 0 = 2 ∧ P 0 1 = 2 ∧ P 1 1 = 2) ∨
        (P 0 0 = 2 ∧ P 0 1 = 1 ∧ P 1 1 = 2) :=
      (by decide : ∀ a b c : ZMod 3,
        a * a + b * b = a → a * b + b * c = b → b * b + c * c = c →
          (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨
          (a = 0 ∧ b = 0 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 2))
        (P 0 0) (P 0 1) (P 1 1) h00 h01 h11
    simp only [zmod3Matrix_ext_iff, zmod3MatE_def, zmod3MatF_def, Matrix.zero_apply,
      Matrix.one_apply, Matrix.sub_apply, Matrix.of_apply, Fin.isValue, and_self, ↓reduceIte,
      Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one, false_and, and_false, h10]
    rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ |
        ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;>
      simp only [ha, hb, hc] <;> decide
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact .zero _
    · exact .one _
    · exact zmod3Matrix_isStarProjection_e
    · exact zmod3Matrix_isStarProjection_e.one_sub
    · exact zmod3Matrix_isStarProjection_f
    · exact zmod3Matrix_isStarProjection_f.one_sub

/-- $M_2(\mathbb{Z}_3)$ with transpose involution is a weakly Rickart $*$-ring (derived from
`isRickartStarRing_matrix_fin_two_zmod_three`). -/
theorem isWeaklyRickartStarRing_zmod3Matrix :
    IsWeaklyRickartStarRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
  let _ : IsRickartStarRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
    isRickartStarRing_matrix_fin_two_zmod_three
  isWeaklyRickartStarRing_of_isRickartStarRing

/-- In $M_2(\mathbb{Z}_3)$ with transpose involution, the only central projections are $0$ and
$1$. -/
theorem isCentralProjection_zmod3Matrix_iff (h : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    IsCentralProjection h ↔ h = 0 ∨ h = 1 := by
  refine ⟨fun hh ↦ ?_, by rintro (rfl | rfl); exacts [isCentralProjection_zero,
    isCentralProjection_one]⟩
  obtain ⟨hp, hcent⟩ := isCentralProjection_iff.mp hh
  have hcommE := congrFun (congrFun (Semigroup.mem_center_iff.mp hcent zmod3MatE) 0) 1
  have hcommF := congrFun (congrFun (Semigroup.mem_center_iff.mp hcent zmod3MatF) 0) 1
  rcases (isStarProjection_zmod3Matrix_iff h).mp hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  all_goals
    exfalso
    simp only [zmod3MatE_def, zmod3MatF_def, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, and_self, ↓reduceIte, Fin.zero_eq_one_iff,
      Nat.succ_succ_ne_one, and_false, Fin.one_eq_zero_iff] at hcommE hcommF
    revert hcommE hcommF; decide

/-- Genuine non-commutative witness that orthogonal $*$-projections need not be very orthogonal:
in $M_2(\mathbb{Z}_3)$, $e$ and $1 - e$ are orthogonal $*$-projections that are not very
orthogonal. -/
theorem zmod3Matrix_orthogonal_not_veryOrthogonal :
    IsStarProjection zmod3MatE ∧ IsStarProjection (1 - zmod3MatE) ∧
      zmod3MatE * (1 - zmod3MatE) = 0 ∧ ¬ AreVeryOrthogonal zmod3MatE (1 - zmod3MatE) := by
  have he := zmod3Matrix_isStarProjection_e
  refine ⟨he, he.one_sub, he.isIdempotentElem.mul_one_sub_self, ?_⟩
  rintro ⟨_, _, h, hh, hhe, hhf⟩
  rcases (isCentralProjection_zmod3Matrix_iff h).mp hh with rfl | rfl
  · rw [zero_mul] at hhe; have h0 := congrFun (congrFun hhe 0) 0
    simp only [zmod3MatE_def, Matrix.zero_apply, Matrix.of_apply, and_self, ↓reduceIte] at h0
    revert h0; decide
  · rw [one_mul] at hhf; have h1 := congrFun (congrFun hhf 1) 1
    simp only [zmod3MatE_def, Matrix.zero_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one, and_self, ↓reduceIte,
      sub_zero] at h1
    revert h1; decide

/-- In $M_2(\mathbb{Z}_3)$ with transpose involution, the rank-$1$ projections $e = E_{11}$ and
$f = \begin{bsmallmatrix} 2 & 2 \\ 2 & 2 \end{bsmallmatrix}$ are not Murray–von Neumann
$*$-equivalent (`¬ ProjEquiv zmod3MatE zmod3MatF`). -/
theorem zmod3Matrix_not_projEquiv_e_f : ¬ ProjEquiv zmod3MatE zmod3MatF := by
  have hstar : ∀ z : ZMod 3, star z = z := fun _ ↦ rfl
  rintro ⟨_, _, A, h1, h2⟩
  have hb0 : A 0 1 * A 0 1 + A 1 1 * A 1 1 = 0 := by
    simpa only [Matrix.mul_apply, Matrix.star_apply, hstar, Fin.sum_univ_two, zmod3MatE_def,
      Matrix.of_apply, Fin.one_eq_zero_iff, Nat.succ_succ_ne_one, and_self, ↓reduceIte] using
      congrFun (congrFun h1 1) 1
  have ha2 : A 0 0 * A 0 0 + A 0 1 * A 0 1 = 2 := by
    simpa only [Matrix.mul_apply, Matrix.star_apply, hstar, Fin.sum_univ_two, zmod3MatF_def,
      Matrix.of_apply] using congrFun (congrFun h2 0) 0
  rw [(zmod3_sq_add_sq_eq_zero hb0).1, mul_zero, add_zero] at ha2
  exact zmod3_sq_ne_two (A 0 0) ha2

/-- The four nontrivial $*$-projections $e, f, 1 - e, 1 - f$ in $M_2(\mathbb{Z}_3)$ are pairwise
incomparable in the projection order. -/
theorem zmod3Matrix_pairwise_incomparable :
    ∀ p ∈ ({zmod3MatE, zmod3MatF, 1 - zmod3MatE, 1 - zmod3MatF} : Set _),
      ∀ q ∈ ({zmod3MatE, zmod3MatF, 1 - zmod3MatE, 1 - zmod3MatF} : Set _),
        p ≠ q → ¬ ProjLE p q := by
  intro p hp q hq hpq hle
  obtain ⟨_, _, heq⟩ := projLE_iff.mp hle
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
  all_goals try exact hpq rfl
  all_goals
    rw [zmod3Matrix_ext_iff] at heq
    simp only [zmod3MatE_def, zmod3MatF_def, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, and_self, ↓reduceIte, Fin.zero_eq_one_iff,
      Nat.succ_succ_ne_one, and_false, Fin.one_eq_zero_iff, false_and] at heq
    revert heq; decide

private theorem zmod3Matrix_subproj_eq_zero_or_self {p g : Matrix (Fin 2) (Fin 2) (ZMod 3)}
    (hp : p ∈ ({zmod3MatE, zmod3MatF, 1 - zmod3MatE, 1 - zmod3MatF} : Set _)) :
    IsStarProjection g → g = g * p → g = 0 ∨ g = p := by
  intro hg hgp
  have hp_proj : IsStarProjection p := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    exacts [zmod3Matrix_isStarProjection_e, zmod3Matrix_isStarProjection_f,
      zmod3Matrix_isStarProjection_e.one_sub, zmod3Matrix_isStarProjection_f.one_sub]
  rcases (isStarProjection_zmod3Matrix_iff g).mp hg with rfl | rfl | hmem
  · exact Or.inl rfl
  · exfalso; rw [one_mul, zmod3Matrix_ext_iff] at hgp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      (simp only [zmod3MatE_def, zmod3MatF_def, Matrix.one_apply, Matrix.sub_apply, Matrix.of_apply,
        Fin.isValue, and_self, ↓reduceIte, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one, and_false,
        Fin.one_eq_zero_iff, false_and] at hgp; revert hgp; decide)
  · by_cases hEq : g = p
    · exact Or.inr hEq
    · have hg_set : g ∈ ({zmod3MatE, zmod3MatF, 1 - zmod3MatE, 1 - zmod3MatF} : Set _) := by
        rcases hmem with rfl | rfl | rfl | rfl <;> simp
      exact False.elim (zmod3Matrix_pairwise_incomparable g hg_set p hp hEq ⟨hg, hp_proj, hgp⟩)

/-- In $M_2(\mathbb{Z}_3)$, the projections $e$ and $f$ are in position $p'$ ($e \wedge (1 - f) = 0$
and $e \vee (1 - f) = 1$). -/
theorem zmod3Matrix_inPositionPPrime_e_f :
    InPositionPPrime ⟨zmod3MatE, zmod3Matrix_isStarProjection_e⟩
      ⟨zmod3MatF, zmod3Matrix_isStarProjection_f⟩ := by
  set eP : StarProjection (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
    ⟨zmod3MatE, zmod3Matrix_isStarProjection_e⟩
  set fP : StarProjection (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
    ⟨zmod3MatF, zmod3Matrix_isStarProjection_f⟩
  have hef_ne : zmod3MatE ≠ 1 - zmod3MatF := by
    intro h; rw [zmod3Matrix_ext_iff] at h
    simp only [zmod3MatE_def, zmod3MatF_def, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      Fin.isValue, and_self, ↓reduceIte, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one, and_false,
      Fin.one_eq_zero_iff, false_and] at h
    revert h; decide
  have hec_ne_f : 1 - zmod3MatE ≠ zmod3MatF := by
    intro h; rw [zmod3Matrix_ext_iff] at h
    simp only [zmod3MatE_def, zmod3MatF_def, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      Fin.isValue, and_self, ↓reduceIte, Fin.zero_eq_one_iff, Nat.succ_succ_ne_one, and_false,
      Fin.one_eq_zero_iff, false_and] at h
    revert h; decide
  rw [inPositionPPrime_iff]
  refine ⟨⟨fun _ _ ↦ bot_le, fun g hg ↦ ?_⟩, ⟨fun _ _ ↦ le_top, fun u hu ↦ ?_⟩⟩
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, StarProjection.le_def] at hg
    rcases zmod3Matrix_subproj_eq_zero_or_self (p := zmod3MatE) (by simp) g.isStarProjection hg.1
      with hg0 | hge_eq
    · exact le_of_eq (StarProjection.ext hg0)
    · rcases zmod3Matrix_subproj_eq_zero_or_self (p := 1 - zmod3MatF) (by simp)
        g.isStarProjection hg.2 with hg0 | hgfc_eq
      · exact le_of_eq (StarProjection.ext hg0)
      · exact False.elim (hef_ne (hge_eq.symm.trans hgfc_eq))
  · simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq] at hu
    have huc_e : u.compl ≤ eP.compl := StarProjection.compl_le_compl_iff.mpr hu.1
    have huc_fc : u.compl ≤ fP := by
      simpa only [StarProjection.compl_compl] using StarProjection.compl_le_compl_iff.mpr hu.2
    rcases zmod3Matrix_subproj_eq_zero_or_self (p := 1 - zmod3MatE) (by simp)
      u.compl.isStarProjection huc_e with huc0 | huc1
    · exact le_of_eq (StarProjection.ext (sub_eq_zero.mp huc0).symm).symm
    · rcases zmod3Matrix_subproj_eq_zero_or_self (p := zmod3MatF) (by simp)
        u.compl.isStarProjection huc_fc with huc0 | huc2
      · exact le_of_eq (StarProjection.ext (sub_eq_zero.mp huc0).symm).symm
      · exact False.elim (hec_ne_f (huc1.symm.trans huc2))

/-- $M_2(\mathbb{Z}_3)$ with transpose involution does not satisfy the parallelogram law. -/
theorem zmod3Matrix_not_hasParallelogramLaw :
    ¬ HasParallelogramLaw (Matrix (Fin 2) (Fin 2) (ZMod 3)) := fun hP ↦
  zmod3Matrix_not_projEquiv_e_f
    (hP.projEquiv_of_inPositionPPrime zmod3Matrix_inPositionPPrime_e_f)

/-- In $M_2(\mathbb{Z}_3)$, neither $e \lesssim f$ nor $f \lesssim e$ holds. -/
theorem zmod3Matrix_not_projDominated_e_f_and_f_e :
    ¬ ProjDominated zmod3MatE zmod3MatF ∧ ¬ ProjDominated zmod3MatF zmod3MatE := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg, heg, hgf⟩
    rcases zmod3Matrix_subproj_eq_zero_or_self (p := zmod3MatF) (by simp) hg hgf with rfl | rfl
    · have he0 := heg.eq_zero_of_right; rw [zmod3Matrix_ext_iff] at he0
      simp only [zmod3MatE_def, Matrix.of_apply, and_self, ↓reduceIte, Matrix.zero_apply] at he0
      revert he0; decide
    · exact zmod3Matrix_not_projEquiv_e_f heg
  · rintro ⟨g, hg, hfg, hge⟩
    rcases zmod3Matrix_subproj_eq_zero_or_self (p := zmod3MatE) (by simp) hg hge with rfl | rfl
    · have hf0 := hfg.eq_zero_of_right; rw [zmod3Matrix_ext_iff] at hf0
      simp only [zmod3MatF_def, Matrix.of_apply, Matrix.zero_apply] at hf0; revert hf0; decide
    · exact zmod3Matrix_not_projEquiv_e_f hfg.symm

/-- In $M_2(\mathbb{Z}_3)$, $e$ and $f$ are not generalized comparable, hence $M_2(\mathbb{Z}_3)$
does not have generalized comparability ($\mathrm{GC}$). -/
theorem zmod3Matrix_not_hasGenComparability :
    ¬ AreGenComparable zmod3MatE zmod3MatF ∧
      ¬ HasGenComparability (Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
  have hnot : ¬ AreGenComparable zmod3MatE zmod3MatF := by
    rintro ⟨_, _, h, hh, h1, h2⟩
    rcases (isCentralProjection_zmod3Matrix_iff h).mp hh with rfl | rfl
    · rw [sub_zero, one_mul, one_mul] at h2; exact zmod3Matrix_not_projDominated_e_f_and_f_e.2 h2
    · rw [one_mul, one_mul] at h1; exact zmod3Matrix_not_projDominated_e_f_and_f_e.1 h1
  refine ⟨hnot, fun hGC ↦ hnot ?_⟩
  rw [hasGenComparability_def] at hGC
  exact hGC zmod3MatE zmod3MatF zmod3Matrix_isStarProjection_e zmod3Matrix_isStarProjection_f

/-- In $M_2(\mathbb{Z}_3)$, $e M_2(\mathbb{Z}_3) f \neq 0$, yet $e$ and $f$ are not partially
comparable, hence $M_2(\mathbb{Z}_3)$ does not have partial comparability ($\mathrm{PC}$). -/
theorem zmod3Matrix_not_hasPartialComparability :
    (∃ a : Matrix (Fin 2) (Fin 2) (ZMod 3), zmod3MatE * a * zmod3MatF ≠ 0) ∧
      ¬ ArePartiallyComparable zmod3MatE zmod3MatF ∧
      ¬ HasPartialComparability (Matrix (Fin 2) (Fin 2) (ZMod 3)) := by
  have hex : ∃ a : Matrix (Fin 2) (Fin 2) (ZMod 3), zmod3MatE * a * zmod3MatF ≠ 0 := by
    refine ⟨1, fun h ↦ ?_⟩
    have h00 := congrFun (congrFun h 0) 0
    simp only [mul_one, Fin.isValue, Matrix.zero_apply, zmod3MatE_def, zmod3MatF_def,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, and_self, ↓reduceIte] at h00
    revert h00; decide
  have hnot : ¬ ArePartiallyComparable zmod3MatE zmod3MatF := by
    rintro ⟨_, _, e₀, f₀, he₀, hf₀, he0, hf0, hle1, hle2, heq⟩
    rcases zmod3Matrix_subproj_eq_zero_or_self (p := zmod3MatE) (by simp) he₀ hle1 with rfl | rfl
    · exact he0 rfl
    · rcases zmod3Matrix_subproj_eq_zero_or_self (p := zmod3MatF) (by simp) hf₀ hle2
        with rfl | rfl
      · exact hf0 rfl
      · exact zmod3Matrix_not_projEquiv_e_f heq
  refine ⟨hex, hnot, fun hPC ↦ hnot ?_⟩
  rw [hasPartialComparability_def] at hPC
  exact hPC zmod3MatE zmod3MatF zmod3Matrix_isStarProjection_e zmod3Matrix_isStarProjection_f hex

end ZMod3MatrixExamples

/-! ### 5. The $6$-Dimensional Dual-Number Subalgebra Counterexamples -/

section R6Counterexamples

/-- The $6$-dimensional unital $\mathbb{Q}$-$*$-subalgebra of $M_2(\mathbb{Q}[\varepsilon])$
($\varepsilon^2 = 0$, transpose involution) consisting of matrices whose off-diagonal entries have
zero rational real part:
$\begin{bsmallmatrix} a_0 + \varepsilon a_1 & \varepsilon b \\
\varepsilon c & d_0 + \varepsilon d_1 \end{bsmallmatrix}$. -/
def R6Subalgebra : StarSubalgebra ℚ (Matrix (Fin 2) (Fin 2) (DualNumber ℚ)) where
  carrier := {M | (M 0 1).fst = 0 ∧ (M 1 0).fst = 0}
  mul_mem' {A B} hA hB := by
    change ((A * B) 0 1).fst = 0 ∧ ((A * B) 1 0).fst = 0
    change (A 0 1).fst = 0 ∧ (A 1 0).fst = 0 at hA
    change (B 0 1).fst = 0 ∧ (B 1 0).fst = 0 at hB
    simp only [Matrix.mul_apply, Fin.sum_univ_two, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul,
      hA.1, hA.2, hB.1, hB.2, mul_zero, zero_mul, add_zero, and_self]
  add_mem' {A B} hA hB := ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
  algebraMap_mem' r := by simp [Algebra.algebraMap_eq_smul_one]
  star_mem' {A} hA := by
    change ((star A) 0 1).fst = 0 ∧ ((star A) 1 0).fst = 0
    simp only [Matrix.star_apply, TrivSqZeroExt.fst_star, star_trivial]
    exact ⟨hA.2, hA.1⟩

/-- Definitional carrier characterization of `R6Subalgebra`. -/
@[simp, grind =] theorem mem_r6Subalgebra_iff {M : Matrix (Fin 2) (Fin 2) (DualNumber ℚ)} :
    M ∈ R6Subalgebra ↔ (M 0 1).fst = 0 ∧ (M 1 0).fst = 0 := Iff.rfl

/-- Explicit $6$-parameter constructor
$\begin{bsmallmatrix} a_0 + \varepsilon a_1 & \varepsilon b \\
\varepsilon c & d_0 + \varepsilon d_1 \end{bsmallmatrix} \in \mathrm{R6Subalgebra}$. -/
def r6Mk (a₀ a₁ b c d₀ d₁ : ℚ) : R6Subalgebra :=
  ⟨Matrix.of fun i j : Fin 2 ↦
    if i = 0 then
      if j = 0 then TrivSqZeroExt.inl a₀ + TrivSqZeroExt.inr a₁ else TrivSqZeroExt.inr b
    else
      if j = 0 then TrivSqZeroExt.inr c else TrivSqZeroExt.inl d₀ + TrivSqZeroExt.inr d₁,
    by simp⟩

/-- Definitional unfolding of the ambient matrix of `r6Mk`. -/
theorem coe_r6Mk (a₀ a₁ b c d₀ d₁ : ℚ) :
    ((r6Mk a₀ a₁ b c d₀ d₁ : R6Subalgebra) : Matrix (Fin 2) (Fin 2) (DualNumber ℚ)) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then
          if j = 0 then TrivSqZeroExt.inl a₀ + TrivSqZeroExt.inr a₁ else TrivSqZeroExt.inr b
        else
          if j = 0 then TrivSqZeroExt.inr c else TrivSqZeroExt.inl d₀ + TrivSqZeroExt.inr d₁ := by
  rfl

/-- Rank-$1$ upper-type projection
$P_b = \begin{bsmallmatrix} 1 & \varepsilon b \\ \varepsilon b & 0 \end{bsmallmatrix}$ in
`R6Subalgebra`. -/
def r6P (b : ℚ) : R6Subalgebra := r6Mk 1 0 b b 0 0

/-- Definitional unfolding of `r6P`. -/
theorem r6P_def (b : ℚ) : r6P b = r6Mk 1 0 b b 0 0 := by rfl

/-- Rank-$1$ lower-type projection
$Q_b = \begin{bsmallmatrix} 0 & \varepsilon b \\ \varepsilon b & 1 \end{bsmallmatrix}$ in
`R6Subalgebra`. -/
def r6Q (b : ℚ) : R6Subalgebra := r6Mk 0 0 b b 1 0

/-- Definitional unfolding of `r6Q`. -/
theorem r6Q_def (b : ℚ) : r6Q b = r6Mk 0 0 b b 1 0 := by rfl

private theorem r6_ext {A B : R6Subalgebra}
    (h : ∀ i j : Fin 2, (A.1 i j).fst = (B.1 i j).fst ∧ (A.1 i j).snd = (B.1 i j).snd) :
    A = B :=
  Subtype.ext <| Matrix.ext fun i j ↦ TrivSqZeroExt.ext (h i j).1 (h i j).2

private theorem r6_eta (X : R6Subalgebra) :
    X = r6Mk (X.1 0 0).fst (X.1 0 0).snd (X.1 0 1).snd (X.1 1 0).snd
      (X.1 1 1).fst (X.1 1 1).snd := by
  obtain ⟨h01, h10⟩ := X.2
  refine r6_ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [coe_r6Mk, h01, h10]

private theorem r6Mk_inj {a₀ a₁ b c d₀ d₁ a₀' a₁' b' c' d₀' d₁' : ℚ} :
    r6Mk a₀ a₁ b c d₀ d₁ = r6Mk a₀' a₁' b' c' d₀' d₁' ↔
      a₀ = a₀' ∧ a₁ = a₁' ∧ b = b' ∧ c = c' ∧ d₀ = d₀' ∧ d₁ = d₁' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl⟩
  have hm := congrArg Subtype.val h
  exact ⟨by simpa [coe_r6Mk] using congrArg TrivSqZeroExt.fst (congrFun (congrFun hm 0) 0),
    by simpa [coe_r6Mk] using congrArg TrivSqZeroExt.snd (congrFun (congrFun hm 0) 0),
    by simpa [coe_r6Mk] using congrArg TrivSqZeroExt.snd (congrFun (congrFun hm 0) 1),
    by simpa [coe_r6Mk] using congrArg TrivSqZeroExt.snd (congrFun (congrFun hm 1) 0),
    by simpa [coe_r6Mk] using congrArg TrivSqZeroExt.fst (congrFun (congrFun hm 1) 1),
    by simpa [coe_r6Mk] using congrArg TrivSqZeroExt.snd (congrFun (congrFun hm 1) 1)⟩

private theorem r6_zero : (0 : R6Subalgebra) = r6Mk 0 0 0 0 0 0 :=
  r6_ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [coe_r6Mk]

private theorem r6_one : (1 : R6Subalgebra) = r6Mk 1 0 0 0 1 0 :=
  r6_ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [coe_r6Mk]

private theorem r6Mk_star (a₀ a₁ b c d₀ d₁ : ℚ) :
    star (r6Mk a₀ a₁ b c d₀ d₁) = r6Mk a₀ a₁ c b d₀ d₁ :=
  r6_ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [coe_r6Mk]

private theorem r6Mk_sub (a₀ a₁ b c d₀ d₁ x₀ x₁ y z w₀ w₁ : ℚ) :
    r6Mk a₀ a₁ b c d₀ d₁ - r6Mk x₀ x₁ y z w₀ w₁ =
      r6Mk (a₀ - x₀) (a₁ - x₁) (b - y) (c - z) (d₀ - w₀) (d₁ - w₁) :=
  r6_ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [coe_r6Mk]

private theorem r6Mk_mul (a₀ a₁ b c d₀ d₁ x₀ x₁ y z w₀ w₁ : ℚ) :
    r6Mk a₀ a₁ b c d₀ d₁ * r6Mk x₀ x₁ y z w₀ w₁ =
      r6Mk (a₀ * x₀) (a₀ * x₁ + a₁ * x₀) (a₀ * y + b * w₀) (c * x₀ + d₀ * z)
        (d₀ * w₀) (d₀ * w₁ + d₁ * w₀) :=
  r6_ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [coe_r6Mk, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul] <;> ring

private def r6Diag0Hom : R6Subalgebra →+* ℚ where
  toFun X := (X.1 0 0).fst
  map_one' := by simp
  map_mul' X Y := by
    have hmul : (X * Y : R6Subalgebra).1 = (X.1 : Matrix (Fin 2) (Fin 2) (DualNumber ℚ)) * Y.1 :=
      rfl
    rw [hmul, Matrix.mul_apply, Fin.sum_univ_two, TrivSqZeroExt.fst_add,
      TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_mul, X.2.1, Y.2.2, mul_zero, add_zero]
  map_zero' := by simp
  map_add' _ _ := by simp

private theorem r6Diag0Hom_mk (a₀ a₁ b c d₀ d₁ : ℚ) :
    r6Diag0Hom (r6Mk a₀ a₁ b c d₀ d₁) = a₀ := by
  change ((r6Mk a₀ a₁ b c d₀ d₁ : R6Subalgebra).1 0 0).fst = a₀; simp [coe_r6Mk]

private theorem r6Diag0Hom_ppow (X : R6Subalgebra) (n : ℕ+) :
    r6Diag0Hom (Semigroup.ppow X n) = r6Diag0Hom X ^ (n : ℕ) := by
  induction n using PNat.recOn with
  | one => simp
  | succ k ih => rw [Semigroup.ppow_succ, map_mul, ih, PNat.add_coe, PNat.val_ofNat, pow_succ]

private def r6SwapFun (X : R6Subalgebra) : R6Subalgebra :=
  r6Mk (X.1 1 1).fst (X.1 1 1).snd (X.1 1 0).snd (X.1 0 1).snd (X.1 0 0).fst (X.1 0 0).snd

private theorem r6SwapFun_mk (a₀ a₁ b c d₀ d₁ : ℚ) :
    r6SwapFun (r6Mk a₀ a₁ b c d₀ d₁) = r6Mk d₀ d₁ c b a₀ a₁ := by simp [r6SwapFun, coe_r6Mk]

private def r6Swap : R6Subalgebra ≃⋆+* R6Subalgebra where
  toFun := r6SwapFun
  invFun := r6SwapFun
  left_inv X := by rw [r6_eta X, r6SwapFun_mk, r6SwapFun_mk, ← r6_eta X]
  right_inv X := by rw [r6_eta X, r6SwapFun_mk, r6SwapFun_mk, ← r6_eta X]
  map_mul' X Y := by
    rw [r6_eta X, r6_eta Y, r6SwapFun_mk, r6SwapFun_mk, r6Mk_mul, r6Mk_mul, r6SwapFun_mk,
      r6Mk_inj]
    refine ⟨rfl, rfl, ?_, ?_, rfl, rfl⟩ <;> ring
  map_add' X Y := r6_ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [r6SwapFun, coe_r6Mk]
  map_star' X := by rw [r6_eta X, r6SwapFun_mk, r6Mk_star, r6Mk_star, r6SwapFun_mk]

private theorem r6Swap_mk (a₀ a₁ b c d₀ d₁ : ℚ) :
    r6Swap (r6Mk a₀ a₁ b c d₀ d₁) = r6Mk d₀ d₁ c b a₀ a₁ := r6SwapFun_mk _ _ _ _ _ _

private theorem r6Swap_r6Swap (X : R6Subalgebra) : r6Swap (r6Swap X) = X :=
  r6Swap.symm_apply_apply X

private theorem r6Swap_ppow (X : R6Subalgebra) (n : ℕ+) :
    r6Swap (Semigroup.ppow X n) = Semigroup.ppow (r6Swap X) n :=
  Semigroup.map_ppow r6Swap.toMulHom X n

private theorem isGenRightProj_r6Swap_iff {X e : R6Subalgebra} :
    IsGenRightProj (r6Swap X) (r6Swap e) ↔ IsGenRightProj X e := by
  have hfwd : ∀ {A B : R6Subalgebra}, IsGenRightProj A B →
      IsGenRightProj (r6Swap A) (r6Swap B) := by
    rintro A B ⟨n, hB, hmul, hann⟩
    refine ⟨n, ?_, ?_, fun y hy ↦ ?_⟩
    · rw [isStarProjection_iff'] at hB ⊢
      exact ⟨by rw [← map_mul, hB.1], by rw [← map_star, hB.2]⟩
    · rw [← r6Swap_ppow, ← map_mul, hmul]
    · have hy'' : Semigroup.ppow A n * r6Swap.symm y = 0 := by
        apply r6Swap.injective
        calc r6Swap (Semigroup.ppow A n * r6Swap.symm y)
            = r6Swap (Semigroup.ppow A n) * r6Swap (r6Swap.symm y) := map_mul _ _ _
          _ = Semigroup.ppow (r6Swap A) n * y := by rw [r6Swap_ppow, r6Swap.apply_symm_apply]
          _ = 0 := hy
          _ = r6Swap 0 := (map_zero _).symm
      have hann_y := congrArg r6Swap (hann _ hy'')
      rw [map_mul, r6Swap.apply_symm_apply, map_zero] at hann_y; exact hann_y
  refine ⟨fun h ↦ ?_, hfwd⟩
  have h' := hfwd h
  rwa [r6Swap_r6Swap, r6Swap_r6Swap] at h'

/-- Every $P_b$ ($b \in \mathbb{Q}$) is a $*$-projection in `R6Subalgebra`. -/
theorem isStarProjection_r6P (b : ℚ) : IsStarProjection (r6P b) := by
  rw [isStarProjection_iff', r6P_def, r6Mk_mul, r6Mk_star, r6Mk_inj]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;> ring

/-- Every $Q_b$ ($b \in \mathbb{Q}$) is a $*$-projection in `R6Subalgebra`. -/
theorem isStarProjection_r6Q (b : ℚ) : IsStarProjection (r6Q b) := by
  rw [isStarProjection_iff', r6Q_def, r6Mk_mul, r6Mk_star, r6Mk_inj]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;> ring

/-- Classification of all $*$-projections in `R6Subalgebra`: $0$, $1$, $P_b$, and $Q_b$
($b \in \mathbb{Q}$). -/
theorem isStarProjection_r6Subalgebra_iff (E : R6Subalgebra) :
    IsStarProjection E ↔
      E = 0 ∨ E = 1 ∨ (∃ b : ℚ, E = r6P b) ∨ (∃ b : ℚ, E = r6Q b) := by
  refine ⟨fun hE ↦ ?_, ?_⟩
  · rw [r6_eta E] at hE ⊢
    set a₀ := (E.1 0 0).fst; set a₁ := (E.1 0 0).snd
    set b := (E.1 0 1).snd; set c := (E.1 1 0).snd
    set d₀ := (E.1 1 1).fst; set d₁ := (E.1 1 1).snd
    obtain ⟨hidem, hsym⟩ := isStarProjection_iff'.mp hE
    rw [r6Mk_star, r6Mk_inj] at hsym; have hcb : c = b := hsym.2.2.1
    rw [hcb, r6Mk_mul, r6Mk_inj] at hidem; obtain ⟨ha0, ha1, hb_eq, _, hd0, hd1⟩ := hidem
    have ha0_cases : a₀ = 0 ∨ a₀ = 1 :=
      (mul_eq_zero.mp (by linear_combination ha0 : a₀ * (a₀ - 1) = 0)).imp id sub_eq_zero.mp
    have hd0_cases : d₀ = 0 ∨ d₀ = 1 :=
      (mul_eq_zero.mp (by linear_combination hd0 : d₀ * (d₀ - 1) = 0)).imp id sub_eq_zero.mp
    rcases ha0_cases with ha0_eq | ha0_eq <;> rcases hd0_cases with hd0_eq | hd0_eq
    · have ha1_0 : a₁ = 0 := by linear_combination -ha1 + 2 * a₁ * ha0_eq
      have hd1_0 : d₁ = 0 := by linear_combination -hd1 + 2 * d₁ * hd0_eq
      have hb_0 : b = 0 := by linear_combination -hb_eq + b * ha0_eq + b * hd0_eq
      rw [hcb, ha0_eq, ha1_0, hb_0, hd0_eq, hd1_0, ← r6_zero]; exact Or.inl rfl
    · have ha1_0 : a₁ = 0 := by linear_combination -ha1 + 2 * a₁ * ha0_eq
      have hd1_0 : d₁ = 0 := by linear_combination hd1 - 2 * d₁ * hd0_eq
      rw [hcb, ha0_eq, ha1_0, hd0_eq, hd1_0]; exact Or.inr (Or.inr (Or.inr ⟨b, rfl⟩))
    · have ha1_0 : a₁ = 0 := by linear_combination ha1 - 2 * a₁ * ha0_eq
      have hd1_0 : d₁ = 0 := by linear_combination -hd1 + 2 * d₁ * hd0_eq
      rw [hcb, ha0_eq, ha1_0, hd0_eq, hd1_0]; exact Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))
    · have ha1_0 : a₁ = 0 := by linear_combination ha1 - 2 * a₁ * ha0_eq
      have hd1_0 : d₁ = 0 := by linear_combination hd1 - 2 * d₁ * hd0_eq
      have hb_0 : b = 0 := by linear_combination hb_eq - b * ha0_eq - b * hd0_eq
      rw [hcb, ha0_eq, ha1_0, hb_0, hd0_eq, hd1_0, ← r6_one]; exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩)
    exacts [.zero _, .one _, isStarProjection_r6P b, isStarProjection_r6Q b]

private theorem r6_subproj_atom {G E : R6Subalgebra} (hG : IsStarProjection G)
    (hE : (∃ b, E = r6P b) ∨ (∃ b, E = r6Q b)) (hle : G = G * E) : G = 0 ∨ G = E := by
  rcases (isStarProjection_r6Subalgebra_iff G).mp hG with rfl | rfl | ⟨b₁, rfl⟩ | ⟨b₁, rfl⟩
  · exact Or.inl rfl
  · exfalso; rw [one_mul] at hle
    rcases hE with ⟨b₂, rfl⟩ | ⟨b₂, rfl⟩
    · rw [r6_one, r6P_def, r6Mk_inj] at hle; norm_num at hle
    · rw [r6_one, r6Q_def, r6Mk_inj] at hle; norm_num at hle
  · rcases hE with ⟨b₂, rfl⟩ | ⟨b₂, rfl⟩
    · rw [r6P_def, r6P_def, r6Mk_mul, r6Mk_inj] at hle
      exact Or.inr (congrArg r6P (by linear_combination hle.2.2.1))
    · exfalso; rw [r6P_def, r6Q_def, r6Mk_mul, r6Mk_inj] at hle; norm_num at hle
  · rcases hE with ⟨b₂, rfl⟩ | ⟨b₂, rfl⟩
    · exfalso; rw [r6Q_def, r6P_def, r6Mk_mul, r6Mk_inj] at hle; norm_num at hle
    · rw [r6Q_def, r6Q_def, r6Mk_mul, r6Mk_inj] at hle
      exact Or.inr (congrArg r6Q (by linear_combination hle.2.2.2.1))

private theorem r6_supproj_coatom {E U : R6Subalgebra} (hU : IsStarProjection U)
    (hE : (∃ b, E = r6P b) ∨ (∃ b, E = r6Q b)) (hle : E = E * U) : U = E ∨ U = 1 := by
  rcases (isStarProjection_r6Subalgebra_iff U).mp hU with rfl | rfl | ⟨b₁, rfl⟩ | ⟨b₁, rfl⟩
  · exfalso; rw [mul_zero] at hle
    rcases hE with ⟨b₂, rfl⟩ | ⟨b₂, rfl⟩
    · rw [r6P_def, r6_zero, r6Mk_inj] at hle; norm_num at hle
    · rw [r6Q_def, r6_zero, r6Mk_inj] at hle; norm_num at hle
  · exact Or.inr rfl
  · rcases hE with ⟨b₂, rfl⟩ | ⟨b₂, rfl⟩
    · rw [r6P_def, r6P_def, r6Mk_mul, r6Mk_inj] at hle
      exact Or.inl (congrArg r6P (by linear_combination -hle.2.2.1))
    · exfalso; rw [r6Q_def, r6P_def, r6Mk_mul, r6Mk_inj] at hle; norm_num at hle
  · rcases hE with ⟨b₂, rfl⟩ | ⟨b₂, rfl⟩
    · exfalso; rw [r6P_def, r6Q_def, r6Mk_mul, r6Mk_inj] at hle; norm_num at hle
    · rw [r6Q_def, r6Q_def, r6Mk_mul, r6Mk_inj] at hle
      exact Or.inl (congrArg r6Q (by linear_combination -hle.2.2.2.1))

private theorem projEquiv_r6P (b₁ b₂ : ℚ) : ProjEquiv (r6P b₁) (r6P b₂) := by
  refine ⟨isStarProjection_r6P b₁, isStarProjection_r6P b₂, r6Mk 1 0 b₁ b₂ 0 0, ?_, ?_⟩ <;>
    (rw [r6Mk_star, r6Mk_mul, r6P_def, r6Mk_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring)

private theorem projEquiv_r6Q (b₁ b₂ : ℚ) : ProjEquiv (r6Q b₁) (r6Q b₂) := by
  refine ⟨isStarProjection_r6Q b₁, isStarProjection_r6Q b₂, r6Mk 0 0 b₂ b₁ 1 0, ?_, ?_⟩ <;>
    (rw [r6Mk_star, r6Mk_mul, r6Q_def, r6Mk_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring)

private theorem not_projEquiv_r6P_r6Q (b₁ b₂ : ℚ) : ¬ ProjEquiv (r6P b₁) (r6Q b₂) := by
  rintro ⟨_, _, w, hw1, hw2⟩
  have hstar : r6Diag0Hom (star w) = r6Diag0Hom w := by
    change ((star w).1 0 0).fst = (w.1 0 0).fst; simp
  have h1 : r6Diag0Hom (star w * w) = 1 := by rw [hw1, r6P_def, r6Diag0Hom_mk]
  have h2 : r6Diag0Hom (w * star w) = 0 := by rw [hw2, r6Q_def, r6Diag0Hom_mk]
  rw [map_mul, hstar] at h1 h2; linarith

private theorem isUnit_r6Mk_of_ne_zero {a₀ a₁ b c d₀ d₁ : ℚ} (ha₀ : a₀ ≠ 0) (hd₀ : d₀ ≠ 0) :
    IsUnit (r6Mk a₀ a₁ b c d₀ d₁) := by
  refine isUnit_iff_exists.mpr ⟨r6Mk a₀⁻¹ (-a₁ / (a₀ * a₀)) (-b / (a₀ * d₀)) (-c / (a₀ * d₀))
    d₀⁻¹ (-d₁ / (d₀ * d₀)), ?_, ?_⟩
  · rw [r6Mk_mul, r6_one, r6Mk_inj]
    refine ⟨mul_inv_cancel₀ ha₀, ?_, ?_, ?_, mul_inv_cancel₀ hd₀, ?_⟩ <;> field_simp <;> ring
  · rw [r6Mk_mul, r6_one, r6Mk_inj]
    refine ⟨inv_mul_cancel₀ ha₀, ?_, ?_, ?_, inv_mul_cancel₀ hd₀, ?_⟩ <;> field_simp <;> ring

private theorem units_ppow (u : R6Subalgebraˣ) (n : ℕ+) :
    Semigroup.ppow (u : R6Subalgebra) n = ((u ^ (n : ℕ) : R6Subalgebraˣ) : R6Subalgebra) := by
  induction n using PNat.recOn with
  | one => simp
  | succ k ih => rw [Semigroup.ppow_succ, ih, PNat.add_coe, PNat.val_ofNat, pow_succ, Units.val_mul]

private theorem isGenRightProjAt_two_r6_case00 (a₁ b c d₁ : ℚ) :
    IsGenRightProjAt (r6Mk 0 a₁ b c 0 d₁) 2 0 := by
  have hsq : Semigroup.ppow (r6Mk 0 a₁ b c 0 d₁) 2 = 0 := by
    change r6Mk 0 a₁ b c 0 d₁ * r6Mk 0 a₁ b c 0 d₁ = 0
    rw [r6Mk_mul, r6_zero, r6Mk_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  exact ⟨.zero _, by rw [hsq, mul_zero], fun y _ ↦ zero_mul y⟩

private theorem not_isRightProj_r6_case00 {a₁ b c d₁ : ℚ} {e : R6Subalgebra}
    (hX : r6Mk 0 a₁ b c 0 d₁ ≠ 0) : ¬ IsRightProj (r6Mk 0 a₁ b c 0 d₁) e := by
  intro hr; obtain ⟨he, hxe, hann⟩ := isRightProj_iff.mp hr
  have heZ : e * r6Mk 0 1 0 0 0 1 = 0 := hann (r6Mk 0 1 0 0 0 1) <| by
    rw [r6Mk_mul, r6_zero, r6Mk_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  rcases (isStarProjection_r6Subalgebra_iff e).mp he with rfl | rfl | ⟨β, rfl⟩ | ⟨β, rfl⟩
  · rw [mul_zero] at hxe; exact hX hxe.symm
  · rw [one_mul, r6_zero, r6Mk_inj] at heZ; norm_num at heZ
  · rw [r6P_def, r6Mk_mul, r6_zero, r6Mk_inj] at heZ; norm_num at heZ
  · rw [r6Q_def, r6Mk_mul, r6_zero, r6Mk_inj] at heZ; norm_num at heZ

private theorem isGenRightProj_r6_case00_iff (a₁ b c d₁ : ℚ) (e : R6Subalgebra) :
    IsGenRightProj (r6Mk 0 a₁ b c 0 d₁) e ↔ e = 0 := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, by rintro rfl; exact ⟨2, isGenRightProjAt_two_r6_case00 a₁ b c d₁⟩⟩
  by_cases hX : r6Mk 0 a₁ b c 0 d₁ = 0
  · rw [hX] at hn; exact isGenRightProj_zero_iff.mp ⟨n, hn⟩
  · rcases eq_or_lt_of_le (one_le : (1 : ℕ+) ≤ n) with rfl | hlt
    · exact False.elim (not_isRightProj_r6_case00 hX hn)
    · have he0 : e = e * 0 := (isGenRightProjAt_two_r6_case00 a₁ b c d₁).antitone hn hlt
      rwa [mul_zero] at he0

private theorem isGenRightProjAt_two_r6_caseP {a₀ a₁ b c d₁ : ℚ} (ha₀ : a₀ ≠ 0) :
    IsGenRightProjAt (r6Mk a₀ a₁ b c 0 d₁) 2 (r6P (b / a₀)) := by
  have hsq : Semigroup.ppow (r6Mk a₀ a₁ b c 0 d₁) 2 =
      r6Mk (a₀ * a₀) (2 * a₀ * a₁) (a₀ * b) (a₀ * c) 0 0 := by
    change r6Mk a₀ a₁ b c 0 d₁ * r6Mk a₀ a₁ b c 0 d₁ = _
    rw [r6Mk_mul, r6Mk_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  refine ⟨isStarProjection_r6P (b / a₀), ?_, fun Y hY ↦ ?_⟩
  · rw [hsq, r6P_def, r6Mk_mul, r6Mk_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  · rw [r6_eta Y] at hY ⊢
    set x₀ := (Y.1 0 0).fst; set x₁ := (Y.1 0 0).snd
    set y := (Y.1 0 1).snd; set w₀ := (Y.1 1 1).fst
    rw [hsq, r6Mk_mul, r6_zero, r6Mk_inj] at hY; obtain ⟨hx0, hx1, hyw, _, _, _⟩ := hY
    have hx0' : x₀ = 0 := (mul_eq_zero.mp hx0).resolve_left (mul_ne_zero ha₀ ha₀)
    have hx1' : x₁ = 0 := by
      rw [hx0', mul_zero, add_zero] at hx1
      exact (mul_eq_zero.mp hx1).resolve_left (mul_ne_zero ha₀ ha₀)
    have hyw' : y + b / a₀ * w₀ = 0 := by
      have h2 : a₀ * y + b * w₀ = 0 :=
        (mul_eq_zero.mp (by linear_combination hyw : a₀ * (a₀ * y + b * w₀) = 0)).resolve_left ha₀
      field_simp; linear_combination h2
    rw [r6P_def, hx0', hx1', r6Mk_mul, r6_zero, r6Mk_inj]
    exact ⟨by ring, by ring, by linear_combination hyw', by ring, by ring, by ring⟩

private theorem isGenRightProj_r6_caseP_iff {a₀ a₁ b c d₁ : ℚ} (ha₀ : a₀ ≠ 0) (e : R6Subalgebra) :
    IsGenRightProj (r6Mk a₀ a₁ b c 0 d₁) e ↔ e = r6P (b / a₀) := by
  have h2 := isGenRightProjAt_two_r6_caseP (a₁ := a₁) (b := b) (c := c) (d₁ := d₁) ha₀
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, by rintro rfl; exact ⟨2, h2⟩⟩
  rcases le_or_gt n 2 with hn2 | h2n
  · rcases eq_or_lt_of_le (one_le : (1 : ℕ+) ≤ n) with rfl | h1n
    · have hle : r6P (b / a₀) = r6P (b / a₀) * e := hn.antitone h2 (by decide)
      rcases r6_supproj_coatom hn.isStarProjection (Or.inl ⟨b / a₀, rfl⟩) hle with rfl | rfl
      · rfl
      · exfalso
        have h1W : (1 : R6Subalgebra) * r6Mk 0 0 0 0 0 1 = 0 := hn.mul_eq_zero_of_ppow_mul <| by
          rw [Semigroup.ppow_one, r6Mk_mul, r6_zero, r6Mk_inj]
          exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
        rw [one_mul, r6_zero, r6Mk_inj] at h1W; norm_num at h1W
    · rw [le_antisymm hn2 h1n] at hn; exact hn.unique h2
  · have hle : e = e * r6P (b / a₀) := h2.antitone hn h2n.le
    rcases r6_subproj_atom hn.isStarProjection (Or.inl ⟨b / a₀, rfl⟩) hle with rfl | rfl
    · exfalso
      have hpow0 : Semigroup.ppow (r6Mk a₀ a₁ b c 0 d₁) n = 0 := by
        have h := hn.ppow_mul; rw [mul_zero] at h; exact h.symm
      have hd : r6Diag0Hom (Semigroup.ppow (r6Mk a₀ a₁ b c 0 d₁) n) = 0 := by rw [hpow0, map_zero]
      rw [r6Diag0Hom_ppow, r6Diag0Hom_mk] at hd; exact pow_ne_zero (n : ℕ) ha₀ hd
    · rfl

private theorem isGenRightProj_r6_caseQ_iff {a₁ b c d₀ d₁ : ℚ} (hd₀ : d₀ ≠ 0) (e : R6Subalgebra) :
    IsGenRightProj (r6Mk 0 a₁ b c d₀ d₁) e ↔ e = r6Q (c / d₀) := by
  rw [← isGenRightProj_r6Swap_iff, r6Swap_mk, isGenRightProj_r6_caseP_iff hd₀]
  refine ⟨fun h ↦ ?_, by rintro rfl; rw [r6Q_def, r6P_def, r6Swap_mk]⟩
  have h1 : r6Swap (r6Swap e) = r6Swap (r6P (c / d₀)) := congrArg r6Swap h
  rw [r6Swap_r6Swap, r6P_def, r6Swap_mk] at h1; exact h1.trans (r6Q_def _).symm

private theorem isGenRightProj_r6_caseUnit_iff {a₀ a₁ b c d₀ d₁ : ℚ} (ha₀ : a₀ ≠ 0) (hd₀ : d₀ ≠ 0)
    (e : R6Subalgebra) : IsGenRightProj (r6Mk a₀ a₁ b c d₀ d₁) e ↔ e = 1 := by
  obtain ⟨u, hu⟩ := isUnit_r6Mk_of_ne_zero (a₁ := a₁) (b := b) (c := c) (d₁ := d₁) ha₀ hd₀
  have h1 : IsGenRightProjAt (r6Mk a₀ a₁ b c d₀ d₁) 1 1 := ⟨.one _, mul_one _, fun y hy ↦ by
    rw [Semigroup.ppow_one, ← hu] at hy
    calc (1 : R6Subalgebra) * y = ↑u⁻¹ * (↑u * y) := by simp
      _ = 0 := by rw [hy, mul_zero]⟩
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, by rintro rfl; exact ⟨1, h1⟩⟩
  have hm := hn.ppow_mul; rw [← hu, units_ppow] at hm
  exact (Units.mul_right_inj (u ^ (n : ℕ))).mp (hm.trans (mul_one _).symm)

/-- `R6Subalgebra` is a generalized weakly Rickart $*$-ring (with stabilization index $n \le 2$). -/
instance instIsGenWeaklyRickartStarRingR6Subalgebra :
    IsGenWeaklyRickartStarRing R6Subalgebra where
  exists_isGenRightProj X := by
    rw [r6_eta X]
    by_cases ha₀ : (X.1 0 0).fst = 0 <;> by_cases hd₀ : (X.1 1 1).fst = 0
    · rw [ha₀, hd₀]; exact ⟨0, (isGenRightProj_r6_case00_iff _ _ _ _ 0).mpr rfl⟩
    · rw [ha₀]; exact ⟨_, (isGenRightProj_r6_caseQ_iff hd₀ _).mpr rfl⟩
    · rw [hd₀]; exact ⟨_, (isGenRightProj_r6_caseP_iff ha₀ _).mpr rfl⟩
    · exact ⟨1, (isGenRightProj_r6_caseUnit_iff ha₀ hd₀ 1).mpr rfl⟩

/-- `R6Subalgebra` is a generalized Rickart $*$-ring. -/
instance instIsGenRickartStarRingR6Subalgebra : IsGenRickartStarRing R6Subalgebra where
  exists_ppow_rightAnnElem_eq X := by
    obtain ⟨e, n, hn⟩ := IsGenWeaklyRickartStarRing.exists_isGenRightProj X
    refine ⟨n, 1 - e, hn.isStarProjection.one_sub, ?_⟩
    rw [hn.rightAnnElem_eq, rightAnnElem_eq_range_one_sub_mul hn.isStarProjection.isIdempotentElem]

/-- `R6Subalgebra` is strictly generalized Rickart: it is *not* a Rickart $*$-ring. -/
theorem not_isRickartStarRing_r6Subalgebra : ¬ IsRickartStarRing R6Subalgebra := by
  intro hR
  let _ : IsRickartStarRing R6Subalgebra := hR
  let _ : IsWeaklyRickartStarRing R6Subalgebra := isWeaklyRickartStarRing_of_isRickartStarRing
  obtain ⟨e, he⟩ := IsWeaklyRickartStarRing.exists_isRightProj (r6Mk 0 1 0 0 0 0)
  exact not_isRightProj_r6_case00 (by rw [r6_zero, Ne, r6Mk_inj]; norm_num) he

/-- Every element $x \in \mathrm{R6Subalgebra}$ satisfies $\mathrm{GLP}(x) \sim \mathrm{GRP}(x)$
across all generalized left and right projections of $x$. -/
theorem r6Subalgebra_genLeftProj_equiv_genRightProj (x l r : R6Subalgebra)
    (hl : IsGenLeftProj x l) (hr : IsGenRightProj x r) : ProjEquiv l r := by
  rw [r6_eta x] at hl hr
  set a₀ := (x.1 0 0).fst; set a₁ := (x.1 0 0).snd
  set b := (x.1 0 1).snd; set c := (x.1 1 0).snd
  set d₀ := (x.1 1 1).fst; set d₁ := (x.1 1 1).snd
  rw [isGenLeftProj_iff_isGenRightProj_star, r6Mk_star] at hl
  by_cases ha₀ : a₀ = 0 <;> by_cases hd₀ : d₀ = 0
  · rw [ha₀, hd₀] at hl hr
    rw [(isGenRightProj_r6_case00_iff a₁ c b d₁ l).mp hl,
      (isGenRightProj_r6_case00_iff a₁ b c d₁ r).mp hr]
    exact ProjEquiv.refl (.zero _)
  · rw [ha₀] at hl hr
    rw [(isGenRightProj_r6_caseQ_iff hd₀ l).mp hl, (isGenRightProj_r6_caseQ_iff hd₀ r).mp hr]
    exact projEquiv_r6Q _ _
  · rw [hd₀] at hl hr
    rw [(isGenRightProj_r6_caseP_iff ha₀ l).mp hl, (isGenRightProj_r6_caseP_iff ha₀ r).mp hr]
    exact projEquiv_r6P _ _
  · rw [(isGenRightProj_r6_caseUnit_iff ha₀ hd₀ l).mp hl,
      (isGenRightProj_r6_caseUnit_iff ha₀ hd₀ r).mp hr]
    exact ProjEquiv.refl (.one _)

/-- Existential form of $\mathrm{GLP}(x) \sim \mathrm{GRP}(x)$ in `R6Subalgebra`: every element
possesses generalized left and right projections, and they are Murray–von Neumann $*$-equivalent. -/
theorem r6Subalgebra_exists_genProj_equiv (x : R6Subalgebra) :
    ∃ l r : R6Subalgebra, IsGenLeftProj x l ∧ IsGenRightProj x r ∧ ProjEquiv l r := by
  obtain ⟨r, hr⟩ := IsGenWeaklyRickartStarRing.exists_isGenRightProj x
  obtain ⟨l, hl⟩ := IsGenWeaklyRickartStarRing.exists_isGenLeftProj x
  exact ⟨l, r, hl, hr, r6Subalgebra_genLeftProj_equiv_genRightProj x l r hl hr⟩

private theorem r6_isGLB_isLUB_of_ne {E F : StarProjection R6Subalgebra}
    (hE : (∃ b, (E : R6Subalgebra) = r6P b) ∨ (∃ b, (E : R6Subalgebra) = r6Q b))
    (hF : (∃ b, (F : R6Subalgebra) = r6P b) ∨ (∃ b, (F : R6Subalgebra) = r6Q b))
    (hne : (E : R6Subalgebra) ≠ (F : R6Subalgebra)) :
    IsGLB {E, F} ⊥ ∧ IsLUB {E, F} ⊤ := by
  refine ⟨⟨fun _ _ ↦ bot_le, fun G hG ↦ ?_⟩, ⟨fun _ _ ↦ le_top, fun U hU ↦ ?_⟩⟩
  · simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, StarProjection.le_def] at hG
    rcases r6_subproj_atom G.isStarProjection hE hG.1 with h0 | hGE
    · exact le_of_eq (StarProjection.ext h0)
    · rcases r6_subproj_atom G.isStarProjection hF hG.2 with h0 | hGF
      · exact le_of_eq (StarProjection.ext h0)
      · exact False.elim (hne (hGE.symm.trans hGF))
  · simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, StarProjection.le_def] at hU
    rcases r6_supproj_coatom U.isStarProjection hE hU.1 with hUE | h1
    · rcases r6_supproj_coatom U.isStarProjection hF hU.2 with hUF | h1
      · exact False.elim (hne (hUE.symm.trans hUF))
      · exact le_of_eq (StarProjection.ext h1).symm
    · exact le_of_eq (StarProjection.ext h1).symm

/-- `R6Subalgebra` does *not* satisfy the parallelogram law: $P_0 \wedge P_1 = 0$ and
$P_0 \vee P_1 = 1$, yet $P_0 - 0 = P_0 \not\sim Q_{-1} = 1 - P_1$. -/
theorem r6Subalgebra_not_hasParallelogramLaw : ¬ HasParallelogramLaw R6Subalgebra := by
  intro hP; rw [hasParallelogramLaw_def] at hP
  let e : StarProjection R6Subalgebra := ⟨r6P 0, isStarProjection_r6P 0⟩
  let f : StarProjection R6Subalgebra := ⟨r6P 1, isStarProjection_r6P 1⟩
  have hne : (e : R6Subalgebra) ≠ (f : R6Subalgebra) := by
    change r6P 0 ≠ r6P 1; rw [r6P_def, r6P_def, Ne, r6Mk_inj]; norm_num
  obtain ⟨hm, hj⟩ := r6_isGLB_isLUB_of_ne (Or.inl ⟨0, rfl⟩) (Or.inl ⟨1, rfl⟩) hne
  have hsub : (1 : R6Subalgebra) - r6P 1 = r6Q (-1) := by
    rw [r6_one, r6P_def, r6Q_def, r6Mk_sub, r6Mk_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  exact not_projEquiv_r6P_r6Q 0 (-1) <| by
    simpa only [e, f, StarProjection.coe_mk, StarProjection.coe_bot, sub_zero,
      StarProjection.coe_top, hsub] using hP e f ⊥ ⊤ hm hj

/-- Counterexample showing that a generalized Rickart $*$-ring in which
$\mathrm{GLP}(x) \sim \mathrm{GRP}(x)$ holds for every element need not satisfy the parallelogram
law. -/
theorem counterexample_parallelogramLaw_genRickart :
    IsGenRickartStarRing R6Subalgebra ∧
      (∀ x : R6Subalgebra, ∃ l r : R6Subalgebra,
        IsGenLeftProj x l ∧ IsGenRightProj x r ∧ ProjEquiv l r) ∧
      (∀ x l r : R6Subalgebra, IsGenLeftProj x l → IsGenRightProj x r → ProjEquiv l r) ∧
      ¬ HasParallelogramLaw R6Subalgebra :=
  ⟨inferInstance, r6Subalgebra_exists_genProj_equiv, r6Subalgebra_genLeftProj_equiv_genRightProj,
    r6Subalgebra_not_hasParallelogramLaw⟩

/-- In `R6Subalgebra`, the projections $e = Q_0$ and $f = P_1$ are in position $p'$, yet
$(e f)^2 = 0$ so the unique generalized left and right projections of $e f$ are $0 \neq e$ and
$0 \neq f$. -/
theorem r6Subalgebra_inPositionPPrime_not_genProj :
    let e : StarProjection R6Subalgebra := ⟨r6Q 0, isStarProjection_r6Q 0⟩
    let f : StarProjection R6Subalgebra := ⟨r6P 1, isStarProjection_r6P 1⟩
    InPositionPPrime e f ∧
      ¬ IsGenLeftProj ((e : R6Subalgebra) * (f : R6Subalgebra)) (e : R6Subalgebra) ∧
      ¬ IsGenRightProj ((e : R6Subalgebra) * (f : R6Subalgebra)) (f : R6Subalgebra) := by
  let e : StarProjection R6Subalgebra := ⟨r6Q 0, isStarProjection_r6Q 0⟩
  let f : StarProjection R6Subalgebra := ⟨r6P 1, isStarProjection_r6P 1⟩
  have hfc : (f.compl : R6Subalgebra) = r6Q (-1) := by
    change (1 : R6Subalgebra) - r6P 1 = r6Q (-1)
    rw [r6_one, r6P_def, r6Q_def, r6Mk_sub, r6Mk_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have hne : (e : R6Subalgebra) ≠ (f.compl : R6Subalgebra) := by
    rw [hfc]; change r6Q 0 ≠ r6Q (-1); rw [r6Q_def, r6Q_def, Ne, r6Mk_inj]; norm_num
  have hprod : (e : R6Subalgebra) * (f : R6Subalgebra) = r6Mk 0 0 0 1 0 0 := by
    change r6Q 0 * r6P 1 = r6Mk 0 0 0 1 0 0
    rw [r6Q_def, r6P_def, r6Mk_mul, r6Mk_inj]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  refine ⟨inPositionPPrime_iff.mpr (r6_isGLB_isLUB_of_ne (Or.inr ⟨0, rfl⟩) (Or.inr ⟨-1, hfc⟩) hne),
    fun hl ↦ ?_, fun hr ↦ ?_⟩
  · rw [hprod, isGenLeftProj_iff_isGenRightProj_star, r6Mk_star] at hl
    have he0 : r6Q 0 = 0 := (isGenRightProj_r6_case00_iff 0 1 0 0 _).mp hl
    rw [r6Q_def, r6_zero, r6Mk_inj] at he0; norm_num at he0
  · rw [hprod] at hr
    have hf0 : r6P 1 = 0 := (isGenRightProj_r6_case00_iff 0 0 1 0 _).mp hr
    rw [r6P_def, r6_zero, r6Mk_inj] at hf0; norm_num at hf0

/-- Counterexample showing that in a generalized Rickart $*$-ring, position $p'$ of projections
$e, f$ does *not* imply $\mathrm{GLP}(e f) = e$ or $\mathrm{GRP}(e f) = f$. -/
theorem counterexample_inPositionPPrime_genProj_genRickart :
    IsGenRickartStarRing R6Subalgebra ∧
      ∃ e f : StarProjection R6Subalgebra,
        InPositionPPrime e f ∧
          ¬ IsGenLeftProj ((e : R6Subalgebra) * (f : R6Subalgebra)) (e : R6Subalgebra) ∧
          ¬ IsGenRightProj ((e : R6Subalgebra) * (f : R6Subalgebra)) (f : R6Subalgebra) :=
  ⟨inferInstance, ⟨r6Q 0, isStarProjection_r6Q 0⟩, ⟨r6P 1, isStarProjection_r6P 1⟩,
    r6Subalgebra_inPositionPPrime_not_genProj⟩

/-- `R6Subalgebra` does *not* satisfy partial comparability ($\mathrm{PC}$): for $e = P_0$ and
$f = Q_0$, the corner element $e \cdot \begin{bsmallmatrix} 0 & \varepsilon \\ 0 & 0
\end{bsmallmatrix} \cdot f$ is nonzero, yet $P_0$ and $Q_0$ are not partially comparable. -/
theorem r6Subalgebra_not_hasPartialComparability : ¬ HasPartialComparability R6Subalgebra := by
  intro hPC; rw [hasPartialComparability_def] at hPC
  have hex : ∃ a : R6Subalgebra, r6P 0 * a * r6Q 0 ≠ 0 := ⟨r6Mk 0 0 1 0 0 0, by
    rw [r6P_def, r6Q_def, r6Mk_mul, r6Mk_mul, r6_zero, Ne, r6Mk_inj]; norm_num⟩
  obtain ⟨_, _, e₀, f₀, he₀, hf₀, he0, hf0, hle1, hle2, heq⟩ :=
    arePartiallyComparable_iff.mp (hPC _ _ (isStarProjection_r6P 0) (isStarProjection_r6Q 0) hex)
  rcases r6_subproj_atom he₀ (Or.inl ⟨0, rfl⟩) hle1 with rfl | rfl
  · exact he0 rfl
  · rcases r6_subproj_atom hf₀ (Or.inr ⟨0, rfl⟩) hle2 with rfl | rfl
    · exact hf0 rfl
    · exact not_projEquiv_r6P_r6Q 0 0 heq

/-- Counterexample showing that a generalized Rickart $*$-ring in which
$\mathrm{GRP}(x) \sim \mathrm{GLP}(x)$ holds for every element need not have partial comparability
($\mathrm{PC}$). -/
theorem counterexample_partialComparability_genRickart :
    IsGenRickartStarRing R6Subalgebra ∧
      (∀ x : R6Subalgebra, ∃ r l : R6Subalgebra,
        IsGenRightProj x r ∧ IsGenLeftProj x l ∧ ProjEquiv r l) ∧
      (∀ x r l : R6Subalgebra, IsGenRightProj x r → IsGenLeftProj x l → ProjEquiv r l) ∧
      ¬ HasPartialComparability R6Subalgebra :=
  ⟨inferInstance,
    fun x ↦ let ⟨l, r, hl, hr, heq⟩ := r6Subalgebra_exists_genProj_equiv x
      ⟨r, l, hr, hl, heq.symm⟩,
    fun x r l hr hl ↦ (r6Subalgebra_genLeftProj_equiv_genRightProj x l r hl hr).symm,
    r6Subalgebra_not_hasPartialComparability⟩

end R6Counterexamples

end Papers.arxiv_2508_20842
