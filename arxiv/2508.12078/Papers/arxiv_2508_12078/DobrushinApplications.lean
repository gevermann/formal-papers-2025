module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Philipp Neumann, "A Multi-Body
   Dobrushin-Sokal Criterion -- Part I", arXiv:2508.12078 (v1),
   https://arxiv.org/abs/2508.12078v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.ENNReal.Inv
public import Papers.arxiv_2508_12078.DobrushinZeroFreeness

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Basic.ENNReal.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Applications and Derived Forms of the Multi-Body Dobrushin--Sokal Criterion

This module formalizes Section 2.2 (lines 144–166) and Section 2.3 (lines 168–208) of Jan Philipp
Neumann, *A Multi-Body Dobrushin--Sokal Criterion -- Part I* (`arXiv:2508.12078v1`), together with
a concrete non-vacuity witness on a genuine 3-body interaction over `Fin 3`.

## Main declarations

- `IsPairInteraction`, `IsRepulsivePairInteraction`, `dobrushinFactor_repulsivePair`,
  `dobrushinProd_repulsivePair`, `dobrushinSokalCriterion_iff_repulsivePair`,
  `dobrushinSokalCriterion_of_repulsivePair`: reduction of the multi-body criterion to the
  classical Dobrushin--Sokal pair-repulsion inequality.
- `dobrushinSokalCriterion_implies_local_stability`, `exp_neg_potential_le`, `expNegPotential`,
  `exp_neg_potential_withTop_le`, `ursell_singleton_insert_norm_le`,
  `ursell_norm_le_monomialWeight`, `sum_ursell_norm_le_monomialWeight`: local stability
  implication and summand-wise configuration weight bounds.
- `ennrealExp`, `maxAlphaWeight`, `KoteckyPreissLikeCriterion`,
  `dobrushinSokalCriterion_of_koteckyPreissLike`,
  `koteckyPreissLikeCriterion_iff_of_pairInteraction`: Kotecký--Preiss-like criterion and its
  pair-interaction specialization.
- `interactionVariation`, `supInteractionVariation`, `koteckyPreiss_without_alpha`,
  `uniform_koteckyPreiss_criterion`: uniform parameter-free Kotecký--Preiss criterion.
- `potentialDegree`, `one_add_norm_cexp_sub_one_le`, `dobrushinSokalCriterion_of_potential_bound`:
  zero-freeness criterion for pointwise absolutely summable multi-body potentials $V$.
- `dobrushinSokalCriterion_nonvacuous`: genuine 3-body non-vacuity witness on `Fin 3`.

## Source correspondence

- `multibody-dobrushin-i-arxiv.tex` (`arXiv:2508.12078v1`):
  - Section 2.2 (`subsec:results-pf-non-zero`, lines 144–166): `IsRepulsivePairInteraction`,
    `dobrushinFactor_repulsivePair`, `dobrushinProd_repulsivePair`,
    `dobrushinSokalCriterion_of_repulsivePair`, `dobrushinSokalCriterion_implies_local_stability`,
    `exp_neg_potential_le`, `exp_neg_potential_withTop_le`, `ursell_singleton_insert_norm_le`,
    `ursell_norm_le_monomialWeight`, `sum_ursell_norm_le_monomialWeight`.
  - Section 2.3 (lines 168–208): `KoteckyPreissLikeCriterion`,
    `dobrushinSokalCriterion_of_koteckyPreissLike`,
    `koteckyPreissLikeCriterion_iff_of_pairInteraction`, `interactionVariation`,
    `supInteractionVariation`, `koteckyPreiss_without_alpha` and
    `uniform_koteckyPreiss_criterion`,
    `potentialDegree`, `one_add_norm_cexp_sub_one_le`,
    `dobrushinSokalCriterion_of_potential_bound`.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2508_12078

/-! ### Splitting `{S // x ∈ S}` into `{x}` and `{S // {x} ⊂ S}` and pair reductions -/

section SsubsetSplit

variable {𝕏 : Type*}

/-- Strict-superset factorization of `dobrushinProd`: for $\alpha \ge 0$,
$$\prod_{X \in \mathbf{F}(x)} \mathrm{factor}(W, \alpha, x, X) = \|W(\{x\})\|
\prod_{\{x\} \subsetneq X} \mathrm{factor}(W, \alpha, x, X).$$ -/
theorem dobrushinProd_eq_mul_ssubset (W : Finset 𝕏 → ℂ) {α : 𝕏 → ℝ}
    (hα : ∀ y, 0 ≤ α y) (x : 𝕏) :
    dobrushinProd W α x =
      ENNReal.ofReal ‖W {x}‖ *
        ∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (dobrushinFactor W α x X.1) := by
  let x0 : {S : Finset 𝕏 // x ∈ S} := ⟨{x}, Finset.mem_singleton_self x⟩
  have hf1 : ∀ X : {S : Finset 𝕏 // x ∈ S}, X ≠ x0 →
      1 ≤ ENNReal.ofReal (dobrushinFactor W α x X.1) := fun X hX ↦ by
    have hne : X.1 ≠ {x} := fun hEq ↦ hX (Subtype.ext hEq)
    simpa using ENNReal.ofReal_le_ofReal (one_le_dobrushinFactor_of_ne_singleton W hα hne)
  rw [dobrushinProd_def, ennreal_tprod_split_isolated x0 hf1]
  have hx0 : ENNReal.ofReal (dobrushinFactor W α x x0.1) = ENNReal.ofReal ‖W {x}‖ := by
    simp [x0, dobrushinFactor_singleton]
  rw [hx0]
  congr 1
  have hg1 : ∀ X : {S : Finset 𝕏 // {x} ⊂ S},
      1 ≤ ENNReal.ofReal (dobrushinFactor W α x X.1) := fun X ↦ by
    have hxX : x ∈ X.1 := X.2.1 (Finset.mem_singleton_self x)
    have hne : X.1 ≠ {x} := X.2.ne'
    simpa using ENNReal.ofReal_le_ofReal
      (one_le_dobrushinFactor_of_ne_singleton W hα (X := ⟨X.1, hxX⟩) hne)
  refine le_antisymm ?_ ?_
  · refine ennreal_tprod_le_tprod_of_one_le (fun j ↦ hf1 j.1 j.2) hg1 fun s ↦ ?_
    let e1 : {X : {S : Finset 𝕏 // x ∈ S} // X ≠ x0} ↪ {S : Finset 𝕏 // {x} ⊂ S} :=
      ⟨fun j ↦ ⟨j.1.1, Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr j.1.2, fun hEq ↦ j.2 (Subtype.ext hEq.symm)⟩⟩,
        fun a b h ↦ by
          have hval : a.1.1 = b.1.1 := congrArg (fun X : {S : Finset 𝕏 // {x} ⊂ S} ↦ X.1) h
          exact Subtype.ext (Subtype.ext hval)⟩
    refine ⟨s.map e1, ?_⟩
    rw [Finset.prod_map]
    rfl
  · refine ennreal_tprod_le_tprod_of_one_le hg1 (fun j ↦ hf1 j.1 j.2) fun t ↦ ?_
    let e2 : {S : Finset 𝕏 // {x} ⊂ S} ↪ {X : {S : Finset 𝕏 // x ∈ S} // X ≠ x0} :=
      ⟨fun X ↦ ⟨⟨X.1, X.2.1 (Finset.mem_singleton_self x)⟩,
        fun hEq ↦ X.2.ne' (congrArg Subtype.val hEq)⟩,
        fun a b h ↦ Subtype.ext (congrArg (fun j ↦ j.1.1) h)⟩
    refine ⟨t.map e2, ?_⟩
    rw [Finset.prod_map]
    rfl

/-- Submultiplicativity of `ENNReal` infinite products for families bounded below by `1`. -/
private lemma ennreal_tprod_mul_le {ι : Type*} {f g : ι → ENNReal}
    (hf1 : ∀ i, 1 ≤ f i) (hg1 : ∀ i, 1 ≤ g i) :
    ∏' i, (f i * g i) ≤ (∏' i, f i) * ∏' i, g i := by
  have hfg1 : ∀ i, 1 ≤ f i * g i := fun i ↦ one_mul (1 : ENNReal) ▸ mul_le_mul' (hf1 i) (hg1 i)
  rw [ennreal_tprod_eq_iSup_of_one_le hfg1]
  refine iSup_le fun s ↦ ?_
  rw [Finset.prod_mul_distrib]
  exact mul_le_mul' (ennreal_finset_prod_le_tprod hf1 s) (ennreal_finset_prod_le_tprod hg1 s)

/-- Strict superset `{x} ⊂ {x, y}` whenever `y ≠ x`. -/
private lemma singleton_ssubset_pair [DecidableEq 𝕏] {x y : 𝕏} (hy : y ≠ x) :
    ({x} : Finset 𝕏) ⊂ {x, y} := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x {y}), fun hEq ↦ ?_⟩
  have hymem : y ∈ ({x} : Finset 𝕏) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  exact hy (Finset.mem_singleton.mp hymem)

/-- Two distinct elements of a 2-element finset determine it completely. -/
private lemma pair_eq_of_mem_of_card_two [DecidableEq 𝕏] {x y : 𝕏} {S : Finset 𝕏}
    (hx : x ∈ S) (hy : y ∈ S) (hyx : y ≠ x) (hcard : #S = 2) :
    ({x, y} : Finset 𝕏) = S := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hx
    · exact Finset.mem_singleton.mp hu' ▸ hy
  · rw [Finset.card_pair hyx.symm, hcard]

/-- Embedding `{y // y ≠ x} ↪ {S // {x} ⊂ S}` sending `y` to `{x, y}`. -/
private def pairOfEmbedding [DecidableEq 𝕏] (x : 𝕏) :
    {y : 𝕏 // y ≠ x} ↪ {S : Finset 𝕏 // {x} ⊂ S} :=
  ⟨fun x' ↦ ⟨{x, x'.1}, singleton_ssubset_pair x'.2⟩, fun a b h ↦ by
    have hval : ({x, a.1} : Finset 𝕏) = {x, b.1} := congrArg Subtype.val h
    have hamem : a.1 ∈ ({x, b.1} : Finset 𝕏) :=
      hval ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a.1)
    rcases Finset.mem_insert.mp hamem with hax | hab
    · exact (a.2 hax).elim
    · exact Subtype.ext (Finset.mem_singleton.mp hab)⟩

/-- Bijection between 2-element supersets in `s` and the partners obtained by erasing `x`. -/
private lemma map_pairOfEmbedding_eq_filter [DecidableEq 𝕏] (x : 𝕏)
    (s : Finset {S : Finset 𝕏 // {x} ⊂ S}) :
    (((s.filter fun X ↦ #X.1 = 2).biUnion fun X ↦ X.1.erase x).subtype
      fun y ↦ y ≠ x).map (pairOfEmbedding x) = s.filter fun X ↦ #X.1 = 2 := by
  ext X
  simp only [Finset.mem_map, Finset.mem_subtype, Finset.mem_biUnion, Finset.mem_filter]
  constructor
  · rintro ⟨x', ⟨Y, ⟨hYs, hYcard⟩, hx'Y⟩, rfl⟩
    have hxY : x ∈ Y.1 := Y.2.1 (Finset.mem_singleton_self x)
    have hEq : ({x, x'.1} : Finset 𝕏) = Y.1 :=
      pair_eq_of_mem_of_card_two hxY (Finset.mem_of_mem_erase hx'Y) x'.2 hYcard
    have hsubEq : pairOfEmbedding x x' = Y := Subtype.ext hEq
    exact hsubEq ▸ ⟨hYs, hYcard⟩
  · rintro ⟨hXs, hXcard⟩
    have hxX : x ∈ X.1 := X.2.1 (Finset.mem_singleton_self x)
    have herase_card : #(X.1.erase x) = 1 := by
      have := Finset.card_erase_add_one hxX
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < #(X.1.erase x))
    have hyx : y ≠ x := Finset.ne_of_mem_erase hy
    refine ⟨⟨y, hyx⟩, ⟨X, ⟨hXs, hXcard⟩, hy⟩, ?_⟩
    exact Subtype.ext (pair_eq_of_mem_of_card_two hxX (Finset.mem_of_mem_erase hy) hyx hXcard)

/-- Reduction of an `ENNReal` infinite product over `{S // {x} ⊂ S}` to pairs `{x, x'}` when all
non-pair factors equal `1`. -/
private lemma ennreal_tprod_ssubset_eq_pair [DecidableEq 𝕏] (x : 𝕏) (f : Finset 𝕏 → ENNReal)
    (hf1 : ∀ S, {x} ⊂ S → 1 ≤ f S) (hcard : ∀ S, {x} ⊂ S → #S ≠ 2 → f S = 1) :
    (∏' X : {S : Finset 𝕏 // {x} ⊂ S}, f X.1) = ∏' x' : {y : 𝕏 // y ≠ x}, f {x, x'.1} := by
  have hg1 : ∀ x' : {y : 𝕏 // y ≠ x}, 1 ≤ f {x, x'.1} := fun x' ↦
    hf1 {x, x'.1} (singleton_ssubset_pair x'.2)
  refine le_antisymm ?_ ?_
  · refine ennreal_tprod_le_tprod_of_one_le (fun X ↦ hf1 X.1 X.2) hg1 fun s ↦ ?_
    let t : Finset {y : 𝕏 // y ≠ x} :=
      ((s.filter fun X ↦ #X.1 = 2).biUnion fun X ↦ X.1.erase x).subtype fun y ↦ y ≠ x
    refine ⟨t, le_of_eq ?_⟩
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun X ↦ #X.1 = 2)]
    have hrest : (∏ X ∈ s with ¬ #X.1 = 2, f X.1) = 1 :=
      Finset.prod_eq_one fun X hX ↦ hcard X.1 X.2 (Finset.mem_filter.mp hX).2
    rw [hrest, mul_one, ← map_pairOfEmbedding_eq_filter x s, Finset.prod_map]
    rfl
  · refine ennreal_tprod_le_tprod_of_one_le hg1 (fun X ↦ hf1 X.1 X.2) fun t ↦ ?_
    refine ⟨t.map (pairOfEmbedding x), le_of_eq ?_⟩
    rw [Finset.prod_map]
    rfl

/-- Reduction of an `ENNReal` infinite sum over `{S // {x} ⊂ S}` to pairs `{x, x'}` when all
non-pair summands vanish. -/
private lemma ennreal_tsum_ssubset_eq_pair [DecidableEq 𝕏] (x : 𝕏) (f : Finset 𝕏 → ENNReal)
    (hcard : ∀ S, {x} ⊂ S → #S ≠ 2 → f S = 0) :
    (∑' X : {S : Finset 𝕏 // {x} ⊂ S}, f X.1) = ∑' x' : {y : 𝕏 // y ≠ x}, f {x, x'.1} := by
  rw [tsum_eq_iSup_sum, tsum_eq_iSup_sum]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun s ↦ ?_
    let t : Finset {y : 𝕏 // y ≠ x} :=
      ((s.filter fun X ↦ #X.1 = 2).biUnion fun X ↦ X.1.erase x).subtype fun y ↦ y ≠ x
    refine le_iSup_of_le t (le_of_eq ?_)
    rw [← Finset.sum_filter_add_sum_filter_not s (fun X ↦ #X.1 = 2)]
    have hrest : (∑ X ∈ s with ¬ #X.1 = 2, f X.1) = 0 :=
      Finset.sum_eq_zero fun X hX ↦ hcard X.1 X.2 (Finset.mem_filter.mp hX).2
    rw [hrest, add_zero, ← map_pairOfEmbedding_eq_filter x s, Finset.sum_map]
    rfl
  · refine iSup_le fun t ↦ le_iSup_of_le (t.map (pairOfEmbedding x)) (le_of_eq ?_)
    rw [Finset.sum_map]
    rfl

end SsubsetSplit

/-! ### Section 2.2: Repulsive pair interaction reduction (lines 144–148) -/

section RepulsivePair

variable {𝕏 : Type*}

/-- Pair interaction predicate: $W(X) = 1$ for every finite configuration $X \Subset \mathbb{X}$
with $|X| \neq 2$. -/
def IsPairInteraction (W : Finset 𝕏 → ℂ) : Prop :=
  ∀ X : Finset 𝕏, #X ≠ 2 → W X = 1

/-- Definitional unfolding of `IsPairInteraction`. -/
lemma isPairInteraction_def (W : Finset 𝕏 → ℂ) :
    IsPairInteraction W ↔ ∀ X : Finset 𝕏, #X ≠ 2 → W X = 1 :=
  Iff.rfl

/-- Standard real repulsive pair interaction: $W(X) = 1$ whenever $|X| \neq 2$, and
$W(X) \in [0, 1]$ (viewed in $\mathbb{C}$) whenever $|X| = 2$. -/
def IsRepulsivePairInteraction (W : Finset 𝕏 → ℂ) : Prop :=
  ∀ X : Finset 𝕏,
    (#X ≠ 2 → W X = 1) ∧ (#X = 2 → ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ W X = (w : ℂ))

/-- Definitional unfolding of `IsRepulsivePairInteraction`. -/
lemma isRepulsivePairInteraction_def (W : Finset 𝕏 → ℂ) :
    IsRepulsivePairInteraction W ↔
      ∀ X : Finset 𝕏,
        (#X ≠ 2 → W X = 1) ∧ (#X = 2 → ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ W X = (w : ℂ)) :=
  Iff.rfl

/-- Every repulsive pair interaction is a pair interaction. -/
theorem IsRepulsivePairInteraction.isPairInteraction {W : Finset 𝕏 → ℂ}
    (hW : IsRepulsivePairInteraction W) : IsPairInteraction W :=
  fun X hcard ↦ (hW X).1 hcard

/-- For a repulsive pair interaction and a 2-body bond $\{x, x'\}$ ($x' \neq x$) with
$0 \le r(x') < 1$, the Dobrushin--Sokal factor reduces to
$\frac{1 - \mathrm{Re}(W(\{x, x'\}))\,r(x')}{1 - r(x')}$. -/
theorem dobrushinFactor_repulsivePair [DecidableEq 𝕏] {W : Finset 𝕏 → ℂ} {r : 𝕏 → ℝ}
    (hW : IsRepulsivePairInteraction W) {x x' : 𝕏} (hx' : x' ≠ x)
    (hr0 : 0 ≤ r x') (hr1 : r x' < 1) :
    dobrushinFactor W (alphaOfRadius r) x {x, x'} =
      (1 - (W {x, x'}).re * r x') / (1 - r x') := by
  have hcard : #({x, x'} : Finset 𝕏) = 2 := Finset.card_pair hx'.symm
  obtain ⟨w, hw0, hw1, hwEq⟩ := (hW {x, x'}).2 hcard
  have herase : @Finset.erase 𝕏 (Classical.decEq 𝕏) {x, x'} x = {x'} := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hyx, rfl | rfl⟩
      · exact (hyx rfl).elim
      · rfl
    · rintro rfl
      exact ⟨hx', Or.inr rfl⟩
  have hre : (W {x, x'}).re = w := by simp [hwEq]
  have hnormW : ‖W {x, x'}‖ = w := by
    rw [hwEq, Complex.norm_real, Real.norm_of_nonneg hw0]
  have hnormSub : ‖W {x, x'} - 1‖ = 1 - w := by
    have hsub : W {x, x'} - 1 = ((w - 1 : ℝ) : ℂ) := by simp [hwEq]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hpos : 0 < 1 - r x' := sub_pos.mpr hr1
  have hα0 : 0 ≤ alphaOfRadius r x' := alphaOfRadius_nonneg hr0 hr1
  have halg : 1 + (1 - w) * alphaOfRadius r x' = (1 - w * r x') / (1 - r x') := by
    rw [alphaOfRadius_def]
    field_simp [hpos.ne']
    ring
  rw [dobrushinFactor_def, herase, hre]
  refine le_antisymm ?_ ?_
  · rw [dobrushinFactorOn_le_iff]
    refine ⟨?_, fun S hS hSne ↦ ?_⟩
    · calc ‖W {x, x'}‖ = w := hnormW
        _ ≤ 1 := hw1
        _ ≤ 1 + (1 - w) * alphaOfRadius r x' :=
            le_add_of_nonneg_right (mul_nonneg (by linarith) hα0)
        _ = (1 - w * r x') / (1 - r x') := halg
    · have hS_eq : S = {x'} := by
        rcases Finset.subset_singleton_iff.mp hS with rfl | hEq
        · exact (Finset.not_nonempty_empty hSne).elim
        · exact hEq
      rw [hS_eq, monomialWeight_singleton, hnormSub, halg]
  · have hle := one_add_norm_sub_one_mul_le_dobrushinFactorOn W (alphaOfRadius r) {x, x'} {x'}
      (Subset.refl {x'}) (Finset.singleton_nonempty x')
    rwa [monomialWeight_singleton, hnormSub, halg] at hle

/-- Under `IsRepulsivePairInteraction W` and $0 \le r < 1$, `dobrushinProd` equals the pairwise
product $\prod'_{x' \neq x} \frac{1 - \mathrm{Re}(W(\{x, x'\}))\,r(x')}{1 - r(x')}$. -/
theorem dobrushinProd_repulsivePair [DecidableEq 𝕏] {W : Finset 𝕏 → ℂ} {r : 𝕏 → ℝ}
    (hW : IsRepulsivePairInteraction W) (hr : ∀ y, 0 ≤ r y ∧ r y < 1) (x : 𝕏) :
    dobrushinProd W (alphaOfRadius r) x =
      ∏' x' : {y : 𝕏 // y ≠ x},
        ENNReal.ofReal ((1 - (W {x, x'.1}).re * r x'.1) / (1 - r x'.1)) := by
  have hα : ∀ y, 0 ≤ alphaOfRadius r y := fun y ↦ alphaOfRadius_nonneg (hr y).1 (hr y).2
  have hWx : W {x} = 1 := (hW {x}).1 (by simp)
  rw [dobrushinProd_eq_mul_ssubset W hα x, hWx, norm_one, ENNReal.ofReal_one, one_mul]
  rw [ennreal_tprod_ssubset_eq_pair x
    (fun S ↦ ENNReal.ofReal (dobrushinFactor W (alphaOfRadius r) x S))]
  · refine tprod_congr fun x' ↦ ?_
    rw [dobrushinFactor_repulsivePair hW x'.2 (hr x'.1).1 (hr x'.1).2]
  · intro S hS
    have hxS : x ∈ S := hS.1 (Finset.mem_singleton_self x)
    simpa using ENNReal.ofReal_le_ofReal
      (one_le_dobrushinFactor_of_ne_singleton W hα (X := ⟨S, hxS⟩) hS.ne')
  · intro S _ hcard
    have hWS : W S = 1 := (hW S).1 hcard
    simp [dobrushinFactor_def, dobrushinFactorOn_of_eq_one hWS]

/-- Equivalence between the multi-body Dobrushin--Sokal criterion and the classical pairwise
Dobrushin--Sokal inequality for a real repulsive pair interaction. -/
theorem dobrushinSokalCriterion_iff_repulsivePair [DecidableEq 𝕏] {z : 𝕏 → ℂ}
    {W : Finset 𝕏 → ℂ} {r : 𝕏 → ℝ} (hW : IsRepulsivePairInteraction W) :
    DobrushinSokalCriterion z W r ↔
      (∀ y, 0 ≤ r y ∧ r y < 1) ∧
        ∀ x, ENNReal.ofReal ‖z x‖ *
            ∏' x' : {y : 𝕏 // y ≠ x},
              ENNReal.ofReal ((1 - (W {x, x'.1}).re * r x'.1) / (1 - r x'.1)) ≤
          ENNReal.ofReal (r x) := by
  rw [dobrushinSokalCriterion_def]
  refine and_congr_right fun hr ↦ forall_congr' fun x ↦ ?_
  rw [dobrushinProd_repulsivePair hW hr x]

/-- Sufficiency of the classical pairwise Dobrushin--Sokal inequality for a real repulsive pair
interaction (Section 2.2, lines 144–148). -/
theorem dobrushinSokalCriterion_of_repulsivePair [DecidableEq 𝕏] {z : 𝕏 → ℂ}
    {W : Finset 𝕏 → ℂ} {r : 𝕏 → ℝ} (hW : IsRepulsivePairInteraction W)
    (hr : ∀ y, 0 ≤ r y ∧ r y < 1)
    (hbound : ∀ x, ENNReal.ofReal ‖z x‖ *
      ∏' x' : {y : 𝕏 // y ≠ x},
        ENNReal.ofReal ((1 - (W {x, x'.1}).re * r x'.1) / (1 - r x'.1)) ≤
      ENNReal.ofReal (r x)) :
    DobrushinSokalCriterion z W r :=
  (dobrushinSokalCriterion_iff_repulsivePair hW).mpr ⟨hr, hbound⟩

end RepulsivePair

/-! ### Section 2.2: Local stability and summand-wise weight bounds (lines 150–166) -/

section LocalStability

variable {𝕏 : Type*}

/-- For every strict superset `{x} ⊂ X` and nonnegative `α`,
`max ‖W X‖ 1 ≤ dobrushinFactor W α x X`. -/
theorem max_norm_one_le_dobrushinFactor (W : Finset 𝕏 → ℂ) {α : 𝕏 → ℝ}
    (hα : ∀ y, 0 ≤ α y) {x : 𝕏} {X : Finset 𝕏} (hX : {x} ⊂ X) :
    max ‖W X‖ 1 ≤ dobrushinFactor W α x X := by
  refine max_le ?_ ?_
  · rw [dobrushinFactor_def]
    exact norm_le_dobrushinFactorOn W α X _
  · exact one_le_dobrushinFactor_of_ne_singleton W hα
      (X := ⟨X, hX.1 (Finset.mem_singleton_self x)⟩) hX.ne'

/-- **Local stability implication** (Section 2.2, lines 150–153): `DobrushinSokalCriterion z W r`
implies the local stability inequality
$$|z(x) W(x)| \prod_{\{x\} \subsetneq X} \max\{|W(X)|, 1\} \le r(x)$$
for every site $x \in \mathbb{X}$. -/
theorem dobrushinSokalCriterion_implies_local_stability {z : 𝕏 → ℂ} {W : Finset 𝕏 → ℂ}
    {r : 𝕏 → ℝ} (hcrit : DobrushinSokalCriterion z W r) (x : 𝕏) :
    ENNReal.ofReal ‖z x * W {x}‖ *
        ∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1) ≤
      ENNReal.ofReal (r x) := by
  rw [dobrushinSokalCriterion_def] at hcrit
  obtain ⟨hr, hbound⟩ := hcrit
  have hα : ∀ y, 0 ≤ alphaOfRadius r y := fun y ↦ alphaOfRadius_nonneg (hr y).1 (hr y).2
  have hprod_le :
      (∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1)) ≤
        ∏' X : {S : Finset 𝕏 // {x} ⊂ S},
          ENNReal.ofReal (dobrushinFactor W (alphaOfRadius r) x X.1) := by
    refine ennreal_tprod_le_tprod_of_one_le
      (fun X ↦ by simp)
      (fun X ↦ by
        simpa using ENNReal.ofReal_le_ofReal
          (one_le_dobrushinFactor_of_ne_singleton W hα
            (X := ⟨X.1, X.2.1 (Finset.mem_singleton_self x)⟩) X.2.ne'))
      fun s ↦ ⟨s, Finset.prod_le_prod fun X _ ↦
        ENNReal.ofReal_le_ofReal (max_norm_one_le_dobrushinFactor W hα X.2)⟩
  calc ENNReal.ofReal ‖z x * W {x}‖ *
        ∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1)
      = ENNReal.ofReal ‖z x‖ * (ENNReal.ofReal ‖W {x}‖ *
          ∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1)) := by
        rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _), mul_assoc]
    _ ≤ ENNReal.ofReal ‖z x‖ * (ENNReal.ofReal ‖W {x}‖ *
          ∏' X : {S : Finset 𝕏 // {x} ⊂ S},
            ENNReal.ofReal (dobrushinFactor W (alphaOfRadius r) x X.1)) :=
        mul_le_mul_right (mul_le_mul_right hprod_le _) _
    _ = ENNReal.ofReal ‖z x‖ * dobrushinProd W (alphaOfRadius r) x := by
        rw [dobrushinProd_eq_mul_ssubset W hα x]
    _ ≤ ENNReal.ofReal (r x) := hbound x

/-- Real potential stability identity and bound (Section 2.2, lines 154–158):
$$\max\{\exp(-v), 1\} = \exp(\max\{-v, 0\}) \le \exp(|v|).$$ -/
theorem exp_neg_potential_le (v : ℝ) :
    max (Real.exp (-v)) 1 = Real.exp (max (-v) 0) ∧ Real.exp (max (-v) 0) ≤ Real.exp |v| := by
  constructor
  · rw [← Real.exp_zero]
    exact (Real.exp_strictMono.monotone.map_max).symm
  · exact Real.exp_le_exp.mpr (max_le (neg_le_abs v) (abs_nonneg v))

/-- Boltzmann factor $\exp(-v)$ for an extended real potential $v \in \mathbb{R} \cup \{+\infty\}$
with the hard-core convention $\exp(-\infty) = 0$. -/
noncomputable def expNegPotential (v : WithTop ℝ) : ℝ :=
  match v with
  | ⊤ => 0
  | (r : ℝ) => Real.exp (-r)

/-- Definitional unfolding of `expNegPotential`. -/
lemma expNegPotential_def (v : WithTop ℝ) :
    expNegPotential v = match v with | ⊤ => 0 | (r : ℝ) => Real.exp (-r) := by
  unfold expNegPotential
  rfl

/-- Hard-core evaluation `expNegPotential ⊤ = 0`. -/
@[simp]
theorem expNegPotential_top : expNegPotential ⊤ = 0 := by
  unfold expNegPotential
  rfl

/-- Finite-potential evaluation `expNegPotential (r : WithTop ℝ) = Real.exp (-r)`. -/
@[simp]
theorem expNegPotential_coe (r : ℝ) : expNegPotential (r : WithTop ℝ) = Real.exp (-r) := by
  unfold expNegPotential
  rfl

/-- Extended-real potential stability identity and bound for $v \in \mathbb{R} \cup \{+\infty\}$
(Section 2.2, lines 154–158), encompassing the hard-core case $v = +\infty$ where
$\exp(-\infty) = 0$ and $\max\{0, 1\} = \exp(0) = 1 \le +\infty$. -/
theorem exp_neg_potential_withTop_le (v : WithTop ℝ) :
    ENNReal.ofReal (max (expNegPotential v) 1) =
        ENNReal.ofReal (Real.exp (match v with | ⊤ => 0 | (r : ℝ) => max (-r) 0)) ∧
      ENNReal.ofReal (max (expNegPotential v) 1) ≤
        match v with | ⊤ => ⊤ | (r : ℝ) => ENNReal.ofReal (Real.exp |r|) := by
  cases v with
  | top =>
    simp
  | coe r =>
    obtain ⟨heq, hle⟩ := exp_neg_potential_le r
    exact ⟨by simp [heq], by simpa [heq] using ENNReal.ofReal_le_ofReal hle⟩

/-- **Single-site configuration weight bound** (Section 2.2, lines 158–162): under
`DobrushinSokalCriterion z W r`, for all $x \in \mathbb{X}$ and $Y \Subset \mathbb{X} \setminus
\{x\}$, $|z^{\{x\} \cup Y} \kappa(\{x\} \cup Y)| \le r(x)\,|z^Y \kappa(Y)|$. -/
theorem ursell_singleton_insert_norm_le [DecidableEq 𝕏] {z : 𝕏 → ℂ} {W : Finset 𝕏 → ℂ}
    {r : 𝕏 → ℝ} (hcrit : DobrushinSokalCriterion z W r) {x : 𝕏} {Y : Finset 𝕏}
    (hx : x ∉ Y) :
    ‖monomialWeight z (insert x Y) * boltzmannFactor W (insert x Y)‖ ≤
      r x * ‖monomialWeight z Y * boltzmannFactor W Y‖ := by
  have hr0 : 0 ≤ r x := (((dobrushinSokalCriterion_def z W r).mp hcrit).1 x).1
  have hfactor :
      monomialWeight z (insert x Y) * boltzmannFactor W (insert x Y) =
        (z x * W {x} * ∏ C ∈ Y.powerset.erase ∅, W (insert x C)) *
          (monomialWeight z Y * boltzmannFactor W Y) := by
    have hdisj : Disjoint ({x} : Finset 𝕏) Y := Finset.disjoint_singleton_left.mpr hx
    rw [monomialWeight_insert z hx, ← Finset.singleton_union, boltzmannFactor_union W hdisj,
      condBoltzmannFactor_singleton, condInteraction_singleton_of_notMem W hx]
    rw [← Finset.mul_prod_erase Y.powerset (fun C ↦ W (insert x C)) (Finset.empty_mem_powerset Y)]
    have hsing : insert x (∅ : Finset 𝕏) = {x} := rfl
    rw [hsing]
    ring
  rw [hfactor, norm_mul, norm_mul, norm_prod]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hmax_le :
      ‖z x * W {x}‖ * ∏ C ∈ Y.powerset.erase ∅, ‖W (insert x C)‖ ≤
        ‖z x * W {x}‖ * ∏ C ∈ Y.powerset.erase ∅, max ‖W (insert x C)‖ 1 := by
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun C _ ↦ le_max_left _ _
  refine hmax_le.trans ?_
  have hstab := dobrushinSokalCriterion_implies_local_stability hcrit x
  have hsub :
      ENNReal.ofReal (‖z x * W {x}‖ * ∏ C ∈ Y.powerset.erase ∅, max ‖W (insert x C)‖ 1) ≤
        ENNReal.ofReal (r x) := by
    rw [ENNReal.ofReal_mul (norm_nonneg _),
      ENNReal.ofReal_prod_of_nonneg fun C _ ↦ le_trans zero_le_one (le_max_right _ _)]
    let emb : {C : Finset 𝕏 // C ∈ Y.powerset.erase ∅} ↪ {S : Finset 𝕏 // {x} ⊂ S} :=
      ⟨fun C ↦ ⟨insert x C.1, by
          have hCmem := Finset.mem_erase.mp C.2
          have hCY : C.1 ⊆ Y := Finset.mem_powerset.mp hCmem.2
          obtain ⟨y, hyC⟩ := Finset.nonempty_iff_ne_empty.mpr hCmem.1
          have hyx : y ≠ x := fun hEq ↦ hx (hCY (hEq ▸ hyC))
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x C.1), fun hEq ↦ ?_⟩
          have hymem : y ∈ ({x} : Finset 𝕏) := hEq ▸ Finset.mem_insert_of_mem hyC
          exact hyx (Finset.mem_singleton.mp hymem)⟩,
        fun a b h ↦ by
          have hval : insert x a.1 = insert x b.1 := congrArg Subtype.val h
          have haY : a.1 ⊆ Y := Finset.mem_powerset.mp (Finset.mem_erase.mp a.2).2
          have hbY : b.1 ⊆ Y := Finset.mem_powerset.mp (Finset.mem_erase.mp b.2).2
          have hax : x ∉ a.1 := fun hmem ↦ hx (haY hmem)
          have hbx : x ∉ b.1 := fun hmem ↦ hx (hbY hmem)
          exact Subtype.ext (by rw [← Finset.erase_insert hax, hval, Finset.erase_insert hbx])⟩
    have hprod_eq :
        (∏ C ∈ Y.powerset.erase ∅, ENNReal.ofReal (max ‖W (insert x C)‖ 1)) =
          ∏ X ∈ (Y.powerset.erase ∅).attach.map emb, ENNReal.ofReal (max ‖W X.1‖ 1) := by
      rw [Finset.prod_map, ← Finset.prod_attach (Y.powerset.erase ∅)
        (fun C ↦ ENNReal.ofReal (max ‖W (insert x C)‖ 1))]
      rfl
    have hprod_le :
        (∏ C ∈ Y.powerset.erase ∅, ENNReal.ofReal (max ‖W (insert x C)‖ 1)) ≤
          ∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1) := by
      rw [hprod_eq]
      exact ennreal_finset_prod_le_tprod (fun _ ↦ by simp) _
    exact (mul_le_mul_right hprod_le _).trans hstab
  exact (ENNReal.ofReal_le_ofReal_iff hr0).mp hsub

/-- **Inductive configuration weight bound** (Section 2.2, lines 162–165): under
`DobrushinSokalCriterion z W r`, for every $X \Subset \mathbb{X}$,
$|z^X \kappa(X)| \le r^X$. -/
theorem ursell_norm_le_monomialWeight {z : 𝕏 → ℂ} {W : Finset 𝕏 → ℂ} {r : 𝕏 → ℝ}
    (hcrit : DobrushinSokalCriterion z W r) (X : Finset 𝕏) :
    ‖monomialWeight z X * boltzmannFactor W X‖ ≤ monomialWeight r X := by
  classical
  have hr : ∀ y, 0 ≤ r y ∧ r y < 1 := ((dobrushinSokalCriterion_def z W r).mp hcrit).1
  induction X using Finset.induction_on with
  | empty =>
    simp
  | @insert x Y hx ih =>
    calc ‖monomialWeight z (insert x Y) * boltzmannFactor W (insert x Y)‖
        ≤ r x * ‖monomialWeight z Y * boltzmannFactor W Y‖ :=
          ursell_singleton_insert_norm_le hcrit hx
      _ ≤ r x * monomialWeight r Y := mul_le_mul_of_nonneg_left ih (hr x).1
      _ = monomialWeight r (insert x Y) := (monomialWeight_insert r hx).symm

/-- **Summand-wise partition-function upper bound** (Section 2.2, lines 162–166): under
`DobrushinSokalCriterion z W r`, for every $\Lambda \Subset \mathbb{X}$,
$$|Z(\Lambda)| \le \sum_{X \subseteq \Lambda} |z^X \kappa(X)| \le
\sum_{X \subseteq \Lambda} r^X = (1 + r)^\Lambda.$$ -/
theorem sum_ursell_norm_le_monomialWeight {z : 𝕏 → ℂ} {W : Finset 𝕏 → ℂ} {r : 𝕏 → ℝ}
    (hcrit : DobrushinSokalCriterion z W r) (Λ : Finset 𝕏) :
    ‖partitionFunction z W Λ‖ ≤
        ∑ X ∈ Λ.powerset, ‖monomialWeight z X * boltzmannFactor W X‖ ∧
      ∑ X ∈ Λ.powerset, ‖monomialWeight z X * boltzmannFactor W X‖ ≤
        ∑ X ∈ Λ.powerset, monomialWeight r X ∧
      ∑ X ∈ Λ.powerset, monomialWeight r X = monomialWeight (fun x ↦ 1 + r x) Λ := by
  refine ⟨?_, ?_, sum_powerset_monomialWeight r Λ⟩
  · rw [partitionFunction_def]
    exact norm_sum_le _ _
  · exact Finset.sum_le_sum fun X _ ↦ ursell_norm_le_monomialWeight hcrit X

end LocalStability

/-! ### Section 2.3: Kotecký--Preiss-like criterion (lines 168–180) -/

section KoteckyPreiss

variable {𝕏 : Type*}

/-- Exponential map on `ENNReal`: $\exp(\infty) = \infty$ and $\exp(a) = \mathrm{e}^{a}$ for
finite $a \in [0, \infty)$. -/
noncomputable def ennrealExp (a : ENNReal) : ENNReal :=
  if a = ⊤ then ⊤ else ENNReal.ofReal (Real.exp a.toReal)

/-- Definitional unfolding of `ennrealExp`. -/
lemma ennrealExp_def (a : ENNReal) :
    ennrealExp a = if a = ⊤ then ⊤ else ENNReal.ofReal (Real.exp a.toReal) := by
  unfold ennrealExp
  rfl

/-- `ennrealExp ⊤ = ⊤`. -/
@[simp]
theorem ennrealExp_top : ennrealExp ⊤ = ⊤ := by
  simp [ennrealExp_def]

/-- `ennrealExp 0 = 1`. -/
@[simp]
theorem ennrealExp_zero : ennrealExp 0 = 1 := by
  simp [ennrealExp_def]

/-- `ennrealExp (ENNReal.ofReal x) = ENNReal.ofReal (Real.exp x)` for `0 ≤ x`. -/
@[simp]
theorem ennrealExp_ofReal {x : ℝ} (hx : 0 ≤ x) :
    ennrealExp (ENNReal.ofReal x) = ENNReal.ofReal (Real.exp x) := by
  simp [ennrealExp_def, ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hx]

/-- Lower bound `1 ≤ ennrealExp a` for all `a : ENNReal`. -/
theorem one_le_ennrealExp (a : ENNReal) : 1 ≤ ennrealExp a := by
  rw [ennrealExp_def]
  split_ifs with h
  · exact le_top
  · simp

/-- `ennrealExp a ≠ 0` for all `a : ENNReal`. -/
theorem ennrealExp_ne_zero (a : ENNReal) : ennrealExp a ≠ 0 :=
  (zero_lt_one.trans_le (one_le_ennrealExp a)).ne'

/-- Multiplicativity of `ennrealExp`: `ennrealExp (a + b) = ennrealExp a * ennrealExp b`. -/
theorem ennrealExp_add (a b : ENNReal) : ennrealExp (a + b) = ennrealExp a * ennrealExp b := by
  by_cases ha : a = ⊤
  · subst ha
    rw [top_add, ennrealExp_top, ENNReal.top_mul (ennrealExp_ne_zero b)]
  · by_cases hb : b = ⊤
    · subst hb
      rw [add_top, ennrealExp_top, ENNReal.mul_top (ennrealExp_ne_zero a)]
    · have hab : a + b ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ha, hb⟩
      simp only [ennrealExp_def, hab, ha, hb, ↓reduceIte]
      rw [ENNReal.toReal_add ha hb, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

/-- Monotonicity of `ennrealExp`. -/
theorem ennrealExp_mono {a b : ENNReal} (h : a ≤ b) : ennrealExp a ≤ ennrealExp b := by
  by_cases hb : b = ⊤
  · rw [hb, ennrealExp_top]
    exact le_top
  · have ha : a ≠ ⊤ := ne_top_of_le_ne_top hb h
    simp only [ennrealExp_def, ha, hb, ↓reduceIte]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (ENNReal.toReal_mono hb h))

/-- Finite-sum multiplicativity `ennrealExp (∑ i ∈ s, f i) = ∏ i ∈ s, ennrealExp (f i)`. -/
theorem ennrealExp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ENNReal) :
    ennrealExp (∑ i ∈ s, f i) = ∏ i ∈ s, ennrealExp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ennrealExp_add, ih]

/-- Elementary inequality `1 + a ≤ ennrealExp a` in `ENNReal`. -/
theorem one_add_le_ennrealExp (a : ENNReal) : 1 + a ≤ ennrealExp a := by
  by_cases ha : a = ⊤
  · rw [ha, ennrealExp_top]
    exact le_top
  · simp only [ennrealExp_def, ha, ↓reduceIte]
    have h1 : (1 : ENNReal) + a = ENNReal.ofReal (1 + a.toReal) := by
      rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one,
        ENNReal.ofReal_toReal ha]
    rw [h1]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp a.toReal])

/-- Infinite-sum multiplicativity `ennrealExp (∑' i, f i) = ∏' i, ennrealExp (f i)` in `ENNReal`.
-/
theorem ennrealExp_tsum {ι : Type*} (f : ι → ENNReal) :
    ennrealExp (∑' i, f i) = ∏' i, ennrealExp (f i) := by
  rw [ennreal_tprod_eq_iSup_of_one_le (fun i ↦ one_le_ennrealExp (f i))]
  have hrhs : (⨆ s : Finset ι, ∏ i ∈ s, ennrealExp (f i)) =
      ⨆ s : Finset ι, ennrealExp (∑ i ∈ s, f i) :=
    iSup_congr fun s ↦ (ennrealExp_finset_sum s f).symm
  rw [hrhs]
  refine le_antisymm ?_ (iSup_le fun s ↦ ennrealExp_mono (sum_le_tsum s))
  set A : ENNReal := ∑' i, f i
  set B : ENNReal := ⨆ s : Finset ι, ennrealExp (∑ i ∈ s, f i)
  by_cases hA : A = ⊤
  · rw [hA, ennrealExp_top]
    have htop : (⊤ : ENNReal) = ⨆ s : Finset ι, ∑ i ∈ s, f i := by
      rw [← tsum_eq_iSup_sum, ← hA]
    rw [htop]
    refine iSup_le fun s ↦ le_iSup_of_le s ?_
    exact (le_add_left le_rfl).trans (one_add_le_ennrealExp _)
  · by_cases hB : B = ⊤
    · rw [hB]
      exact le_top
    · have hB1 : 1 ≤ B := le_iSup_of_le (∅ : Finset ι) (by simp)
      have hB1real : 1 ≤ B.toReal := by
        simpa using ENNReal.toReal_mono hB hB1
      have hBpos : 0 < B.toReal := zero_lt_one.trans_le hB1real
      have hlog0 : 0 ≤ Real.log B.toReal := Real.log_nonneg hB1real
      have hA_le : A ≤ ENNReal.ofReal (Real.log B.toReal) := by
        rw [show A = ⨆ s : Finset ι, ∑ i ∈ s, f i from tsum_eq_iSup_sum]
        refine iSup_le fun s ↦ ?_
        have hs_ne : ∑ i ∈ s, f i ≠ ⊤ := ne_top_of_le_ne_top hA (sum_le_tsum s)
        have hsexp : ENNReal.ofReal (Real.exp (∑ i ∈ s, f i).toReal) ≤ B := by
          have hle : ennrealExp (∑ i ∈ s, f i) ≤ B :=
            le_iSup (fun t : Finset ι ↦ ennrealExp (∑ i ∈ t, f i)) s
          have heq :
              ennrealExp (∑ i ∈ s, f i) = ENNReal.ofReal (Real.exp (∑ i ∈ s, f i).toReal) := by
            simp only [ennrealExp_def, hs_ne, ↓reduceIte]
          exact heq ▸ hle
        have hsum_real : (∑ i ∈ s, f i).toReal ≤ Real.log B.toReal := by
          rw [Real.le_log_iff_exp_le hBpos]
          exact (ENNReal.ofReal_le_iff_le_toReal hB).mp hsexp
        rw [← ENNReal.ofReal_toReal hs_ne]
        exact ENNReal.ofReal_le_ofReal hsum_real
      have hAreal : A.toReal ≤ Real.log B.toReal := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hA_le
        rwa [ENNReal.toReal_ofReal hlog0] at this
      have hexpA : Real.exp A.toReal ≤ B.toReal :=
        (Real.exp_le_exp.mpr hAreal).trans (le_of_eq (Real.exp_log hBpos))
      simp only [ennrealExp_def, hA, ↓reduceIte]
      exact (ENNReal.ofReal_le_iff_le_toReal hB).mpr hexpA

/-- Maximum monomial weight $\max\{\alpha^S \mid \varnothing \neq S \subseteq X \setminus \{x\}\}$
over nonempty subsets of $X \setminus \{x\}$ (defaulting to `0` when $X \setminus \{x\} =
\varnothing$). -/
noncomputable def maxAlphaWeight (α : 𝕏 → ℝ) (x : 𝕏) (X : Finset 𝕏) : ℝ := by
  classical
  exact ((X.erase x).powerset.filter Finset.Nonempty).fold max 0 (monomialWeight α)

/-- Definitional unfolding of `maxAlphaWeight`. -/
lemma maxAlphaWeight_def (α : 𝕏 → ℝ) (x : 𝕏) (X : Finset 𝕏) :
    maxAlphaWeight α x X =
      ((@Finset.erase 𝕏 (Classical.decEq 𝕏) X x).powerset.filter Finset.Nonempty).fold
        max 0 (monomialWeight α) := by
  unfold maxAlphaWeight
  convert rfl

/-- Nonnegativity of `maxAlphaWeight`. -/
theorem maxAlphaWeight_nonneg (α : 𝕏 → ℝ) (x : 𝕏) (X : Finset 𝕏) :
    0 ≤ maxAlphaWeight α x X := by
  classical
  rw [maxAlphaWeight_def]
  have hfold : ∀ (s : Finset (Finset 𝕏)), (0 : ℝ) ≤ s.fold max 0 (monomialWeight α) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact ih.trans (le_max_right _ _)
  exact hfold _

/-- Lower bound `monomialWeight α S ≤ maxAlphaWeight α x X` for every nonempty $S \subseteq X$
with $x \notin S$. -/
theorem monomialWeight_le_maxAlphaWeight (α : 𝕏 → ℝ) {x : 𝕏} {X S : Finset 𝕏}
    (hS : S ⊆ X) (hxS : x ∉ S) (hSne : S.Nonempty) :
    monomialWeight α S ≤ maxAlphaWeight α x X := by
  classical
  rw [maxAlphaWeight_def]
  have hmem : S ∈ (@Finset.erase 𝕏 (Classical.decEq 𝕏) X x).powerset.filter Finset.Nonempty := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun y hy ↦ ?_, hSne⟩
    exact (@Finset.mem_erase 𝕏 (Classical.decEq 𝕏) y x X).mpr
      ⟨fun hEq ↦ hxS (hEq ▸ hy), hS hy⟩
  have hfold : ∀ (s : Finset (Finset 𝕏)), S ∈ s →
      monomialWeight α S ≤ s.fold max 0 (monomialWeight α) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact (Finset.notMem_empty S hs).elim
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rcases Finset.mem_insert.mp hs with rfl | hmem'
      · exact le_max_left _ _
      · exact (ih hmem').trans (le_max_right _ _)
  exact hfold _ hmem

/-- Upper-bound characterization of `maxAlphaWeight α x X`. -/
theorem maxAlphaWeight_le_iff {α : 𝕏 → ℝ} {x : 𝕏} {X : Finset 𝕏} {m : ℝ} :
    maxAlphaWeight α x X ≤ m ↔
      0 ≤ m ∧ ∀ S ⊆ X, x ∉ S → S.Nonempty → monomialWeight α S ≤ m := by
  constructor
  · intro hm
    exact ⟨(maxAlphaWeight_nonneg α x X).trans hm, fun S hS hxS hSne ↦
      (monomialWeight_le_maxAlphaWeight α hS hxS hSne).trans hm⟩
  · rintro ⟨hm0, hmS⟩
    classical
    rw [maxAlphaWeight_def, Finset.fold_max_le]
    refine ⟨hm0, fun S hS ↦ ?_⟩
    have hmem := Finset.mem_filter.mp hS
    have hsub := Finset.mem_powerset.mp hmem.1
    refine hmS S (fun y hy ↦ (@Finset.mem_erase 𝕏 (Classical.decEq 𝕏) y x X).mp (hsub hy) |>.2)
      (fun hxS ↦ ((@Finset.mem_erase 𝕏 (Classical.decEq 𝕏) x x X).mp (hsub hxS)).1 rfl) hmem.2

/-- For a pair `{x, x'}` ($x' \neq x$) and `0 ≤ α x'`, `maxAlphaWeight α x {x, x'} = α x'`. -/
theorem maxAlphaWeight_pair [DecidableEq 𝕏] {α : 𝕏 → ℝ} {x x' : 𝕏}
    (hx' : x' ≠ x) (hα : 0 ≤ α x') :
    maxAlphaWeight α x {x, x'} = α x' := by
  refine le_antisymm ?_ ?_
  · rw [maxAlphaWeight_le_iff]
    refine ⟨hα, fun S hS hxS hSne ↦ ?_⟩
    have hSsub : S ⊆ {x'} := by
      intro y hy
      rcases Finset.mem_insert.mp (hS hy) with rfl | hy'
      · exact (hxS hy).elim
      · exact hy'
    have hSeq : S = {x'} := by
      rcases Finset.subset_singleton_iff.mp hSsub with rfl | hEq
      · exact (Finset.not_nonempty_empty hSne).elim
      · exact hEq
    rw [hSeq, monomialWeight_singleton]
  · have hle := monomialWeight_le_maxAlphaWeight α (x := x) (X := {x, x'}) (S := {x'})
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self x')))
      (fun hmem ↦ hx' (Finset.mem_singleton.mp hmem).symm)
      (Finset.singleton_nonempty x')
    rwa [monomialWeight_singleton] at hle

/-- For a constant weight $a \in [0, 1]$, `maxAlphaWeight (fun _ ↦ a) x X ≤ a`. -/
theorem maxAlphaWeight_const_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (x : 𝕏) (X : Finset 𝕏) :
    maxAlphaWeight (fun _ ↦ a) x X ≤ a := by
  rw [maxAlphaWeight_le_iff]
  refine ⟨ha0, fun S _ _ hSne ↦ ?_⟩
  rw [monomialWeight_const]
  simpa using pow_le_pow_of_le_one ha0 ha1 (Finset.card_pos.mpr hSne)

/-- **Kotecký--Preiss-like multi-body criterion** (`\label{eq:kotecky-preiss-like-criterion}`,
Section 2.3, lines 170–175): $\alpha : \mathbb{X} \to [0, \infty)$ and for every
$x \in \mathbb{X}$,
$$|z(x) W(x)| \prod_{\{x\} \subsetneq X} \max\{|W(X)|, 1\}
\exp\Bigl(\alpha(x) + \sum_{\{x\} \subsetneq X} |W(X) - 1|
\max_{\varnothing \neq S \subseteq X \setminus \{x\}} \alpha^S\Bigr) \le \alpha(x).$$ -/
def KoteckyPreissLikeCriterion (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (α : 𝕏 → ℝ) : Prop :=
  (∀ x, 0 ≤ α x) ∧
    ∀ x,
      ENNReal.ofReal ‖z x * W {x}‖ *
          (∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1)) *
          ennrealExp (ENNReal.ofReal (α x) +
            ∑' X : {S : Finset 𝕏 // {x} ⊂ S},
              ENNReal.ofReal (‖W X.1 - 1‖ * maxAlphaWeight α x X.1)) ≤
        ENNReal.ofReal (α x)

/-- Definitional unfolding of `KoteckyPreissLikeCriterion`. -/
lemma koteckyPreissLikeCriterion_def (z : 𝕏 → ℂ) (W : Finset 𝕏 → ℂ) (α : 𝕏 → ℝ) :
    KoteckyPreissLikeCriterion z W α ↔
      (∀ x, 0 ≤ α x) ∧
        ∀ x,
          ENNReal.ofReal ‖z x * W {x}‖ *
              (∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1)) *
              ennrealExp (ENNReal.ofReal (α x) +
                ∑' X : {S : Finset 𝕏 // {x} ⊂ S},
                  ENNReal.ofReal (‖W X.1 - 1‖ * maxAlphaWeight α x X.1)) ≤
            ENNReal.ofReal (α x) :=
  Iff.rfl

/-- **Kotecký--Preiss-like criterion implies the Dobrushin--Sokal criterion**
(`\label{eq:kotecky-preiss-like-criterion}`, Section 2.3, lines 170–175): if
`KoteckyPreissLikeCriterion z W α`, then `DobrushinSokalCriterion z W (fun x ↦ α x / (1 + α x))`.
-/
theorem dobrushinSokalCriterion_of_koteckyPreissLike {z : 𝕏 → ℂ} {W : Finset 𝕏 → ℂ}
    {α : 𝕏 → ℝ} (hkp : KoteckyPreissLikeCriterion z W α) :
    DobrushinSokalCriterion z W (fun x ↦ α x / (1 + α x)) := by
  rw [koteckyPreissLikeCriterion_def] at hkp
  obtain ⟨hα, hbound⟩ := hkp
  let r : 𝕏 → ℝ := fun x ↦ α x / (1 + α x)
  have hr : ∀ x, 0 ≤ r x ∧ r x < 1 := fun x ↦ by
    have hpos : 0 < 1 + α x := by linarith [hα x]
    exact ⟨div_nonneg (hα x) hpos.le, (div_lt_one hpos).mpr (by linarith)⟩
  have hαr : alphaOfRadius r = α := by
    funext x
    have hpos : 0 < 1 + α x := by linarith [hα x]
    rw [alphaOfRadius_def]
    dsimp only [r]
    field_simp [hpos.ne']
    ring
  rw [dobrushinSokalCriterion_def]
  refine ⟨hr, fun x ↦ ?_⟩
  rw [hαr]
  have hpos : 0 < 1 + α x := by linarith [hα x]
  have h1α_ne0 : ENNReal.ofReal (1 + α x) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  have h1α_netop : ENNReal.ofReal (1 + α x) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr_eq : ENNReal.ofReal (r x) = ENNReal.ofReal (α x) / ENNReal.ofReal (1 + α x) :=
    ENNReal.ofReal_div_of_pos hpos
  rw [hr_eq, ENNReal.le_div_iff_mul_le (Or.inl h1α_ne0) (Or.inl h1α_netop)]
  have hfac_bound : ∀ X : {S : Finset 𝕏 // {x} ⊂ S},
      ENNReal.ofReal (dobrushinFactor W α x X.1) ≤
        ENNReal.ofReal (max ‖W X.1‖ 1) *
          ennrealExp (ENNReal.ofReal (‖W X.1 - 1‖ * maxAlphaWeight α x X.1)) := by
    intro X
    have hmul_nonneg : 0 ≤ ‖W X.1 - 1‖ * maxAlphaWeight α x X.1 :=
      mul_nonneg (norm_nonneg _) (maxAlphaWeight_nonneg α x X.1)
    rw [ennrealExp_ofReal hmul_nonneg,
      ← ENNReal.ofReal_mul (le_trans zero_le_one (le_max_right _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dobrushinFactor_le_iff]
    refine ⟨?_, fun S hS hSne ↦ ?_⟩
    · calc ‖W X.1‖ ≤ max ‖W X.1‖ 1 := le_max_left _ _
        _ = max ‖W X.1‖ 1 * 1 := (mul_one _).symm
        _ ≤ max ‖W X.1‖ 1 * Real.exp (‖W X.1 - 1‖ * maxAlphaWeight α x X.1) :=
          mul_le_mul_of_nonneg_left (Real.one_le_exp hmul_nonneg)
            (le_trans zero_le_one (le_max_right _ _))
    · have hSX : S ⊆ X.1 := fun y hy ↦
        (@Finset.mem_erase 𝕏 (Classical.decEq 𝕏) y x X.1).mp (hS hy) |>.2
      have hxS : x ∉ S := fun hxmem ↦
        ((@Finset.mem_erase 𝕏 (Classical.decEq 𝕏) x x X.1).mp (hS hxmem)).1 rfl
      have hS_le : monomialWeight α S ≤ maxAlphaWeight α x X.1 :=
        monomialWeight_le_maxAlphaWeight α hSX hxS hSne
      calc 1 + ‖W X.1 - 1‖ * monomialWeight α S
          ≤ 1 + ‖W X.1 - 1‖ * maxAlphaWeight α x X.1 := by gcongr
        _ ≤ Real.exp (‖W X.1 - 1‖ * maxAlphaWeight α x X.1) := by
          linarith [Real.add_one_le_exp (‖W X.1 - 1‖ * maxAlphaWeight α x X.1)]
        _ = 1 * Real.exp (‖W X.1 - 1‖ * maxAlphaWeight α x X.1) := (one_mul _).symm
        _ ≤ max ‖W X.1‖ 1 * Real.exp (‖W X.1 - 1‖ * maxAlphaWeight α x X.1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  have hprod_le :
      (∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (dobrushinFactor W α x X.1)) ≤
        (∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1)) *
          ennrealExp (∑' X : {S : Finset 𝕏 // {x} ⊂ S},
            ENNReal.ofReal (‖W X.1 - 1‖ * maxAlphaWeight α x X.1)) := by
    have h1_left : ∀ X : {S : Finset 𝕏 // {x} ⊂ S},
        1 ≤ ENNReal.ofReal (dobrushinFactor W α x X.1) := fun X ↦ by
      simpa using ENNReal.ofReal_le_ofReal
        (one_le_dobrushinFactor_of_ne_singleton W hα
          (X := ⟨X.1, X.2.1 (Finset.mem_singleton_self x)⟩) X.2.ne')
    have h1_max : ∀ X : {S : Finset 𝕏 // {x} ⊂ S}, 1 ≤ ENNReal.ofReal (max ‖W X.1‖ 1) :=
      fun _ ↦ by simp
    have h1_exp : ∀ X : {S : Finset 𝕏 // {x} ⊂ S},
        1 ≤ ennrealExp (ENNReal.ofReal (‖W X.1 - 1‖ * maxAlphaWeight α x X.1)) :=
      fun _ ↦ one_le_ennrealExp _
    have hstep1 :
        (∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (dobrushinFactor W α x X.1)) ≤
          ∏' X : {S : Finset 𝕏 // {x} ⊂ S},
            (ENNReal.ofReal (max ‖W X.1‖ 1) *
              ennrealExp (ENNReal.ofReal (‖W X.1 - 1‖ * maxAlphaWeight α x X.1))) :=
      ennreal_tprod_le_tprod_of_one_le h1_left
        (fun X ↦ one_mul (1 : ENNReal) ▸ mul_le_mul' (h1_max X) (h1_exp X))
        fun s ↦ ⟨s, Finset.prod_le_prod fun X _ ↦ hfac_bound X⟩
    calc (∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (dobrushinFactor W α x X.1))
        ≤ ∏' X : {S : Finset 𝕏 // {x} ⊂ S},
            (ENNReal.ofReal (max ‖W X.1‖ 1) *
              ennrealExp (ENNReal.ofReal (‖W X.1 - 1‖ * maxAlphaWeight α x X.1))) := hstep1
      _ ≤ (∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1)) *
            ∏' X : {S : Finset 𝕏 // {x} ⊂ S},
              ennrealExp (ENNReal.ofReal (‖W X.1 - 1‖ * maxAlphaWeight α x X.1)) :=
          ennreal_tprod_mul_le h1_max h1_exp
      _ = (∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1)) *
            ennrealExp (∑' X : {S : Finset 𝕏 // {x} ⊂ S},
              ENNReal.ofReal (‖W X.1 - 1‖ * maxAlphaWeight α x X.1)) := by
          rw [ennrealExp_tsum]
  have h1α_exp : ENNReal.ofReal (1 + α x) ≤ ennrealExp (ENNReal.ofReal (α x)) := by
    rw [ENNReal.ofReal_add zero_le_one (hα x), ENNReal.ofReal_one]
    exact one_add_le_ennrealExp _
  calc ENNReal.ofReal ‖z x‖ * dobrushinProd W α x * ENNReal.ofReal (1 + α x)
      = ENNReal.ofReal ‖z x * W {x}‖ *
          (∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (dobrushinFactor W α x X.1)) *
          ENNReal.ofReal (1 + α x) := by
        rw [dobrushinProd_eq_mul_ssubset W hα x, norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]
        ring
    _ ≤ ENNReal.ofReal ‖z x * W {x}‖ *
          ((∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1)) *
            ennrealExp (∑' X : {S : Finset 𝕏 // {x} ⊂ S},
              ENNReal.ofReal (‖W X.1 - 1‖ * maxAlphaWeight α x X.1))) *
          ennrealExp (ENNReal.ofReal (α x)) :=
        mul_le_mul' (mul_le_mul_right hprod_le _) h1α_exp
    _ = ENNReal.ofReal ‖z x * W {x}‖ *
          (∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1)) *
          ennrealExp (ENNReal.ofReal (α x) +
            ∑' X : {S : Finset 𝕏 // {x} ⊂ S},
              ENNReal.ofReal (‖W X.1 - 1‖ * maxAlphaWeight α x X.1)) := by
        rw [ennrealExp_add]
        ring
    _ ≤ ENNReal.ofReal (α x) := hbound x

/-- Pair-interaction specialization of the Kotecký--Preiss-like criterion (Section 2.3, lines
175–180). -/
theorem koteckyPreissLikeCriterion_iff_of_pairInteraction [DecidableEq 𝕏] {z : 𝕏 → ℂ}
    {W : Finset 𝕏 → ℂ} {α : 𝕏 → ℝ} (hW : IsPairInteraction W) :
    KoteckyPreissLikeCriterion z W α ↔
      (∀ x, 0 ≤ α x) ∧
        ∀ x,
          ENNReal.ofReal ‖z x‖ *
              (∏' x' : {y : 𝕏 // y ≠ x}, ENNReal.ofReal (max ‖W {x, x'.1}‖ 1)) *
              ennrealExp (ENNReal.ofReal (α x) +
                ∑' x' : {y : 𝕏 // y ≠ x}, ENNReal.ofReal (‖W {x, x'.1} - 1‖ * α x'.1)) ≤
            ENNReal.ofReal (α x) := by
  rw [koteckyPreissLikeCriterion_def]
  refine and_congr_right fun hα ↦ forall_congr' fun x ↦ ?_
  have hWx : W {x} = 1 := hW {x} (by simp)
  have hprod :
      (∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1)) =
        ∏' x' : {y : 𝕏 // y ≠ x}, ENNReal.ofReal (max ‖W {x, x'.1}‖ 1) :=
    ennreal_tprod_ssubset_eq_pair x (fun S ↦ ENNReal.ofReal (max ‖W S‖ 1))
      (fun _ _ ↦ by simp) (fun S _ hcard ↦ by simp [hW S hcard])
  have hsum :
      (∑' X : {S : Finset 𝕏 // {x} ⊂ S},
          ENNReal.ofReal (‖W X.1 - 1‖ * maxAlphaWeight α x X.1)) =
        ∑' x' : {y : 𝕏 // y ≠ x}, ENNReal.ofReal (‖W {x, x'.1} - 1‖ * α x'.1) := by
    rw [ennreal_tsum_ssubset_eq_pair x
      (fun S ↦ ENNReal.ofReal (‖W S - 1‖ * maxAlphaWeight α x S))
      (fun S _ hcard ↦ by simp [hW S hcard])]
    refine tsum_congr fun x' ↦ ?_
    rw [maxAlphaWeight_pair x'.2 (hα x'.1)]
  rw [hWx, mul_one, hprod, hsum]

end KoteckyPreiss

/-! ### Section 2.3: Uniform parameter-free Kotecký--Preiss criterion (lines 183–195) -/

section UniformKoteckyPreiss

variable {𝕏 : Type*}

/-- Site interaction variation $C_W(x) := 1 + \sum_{\{x\} \subsetneq X} |W(X) - 1|$ in `ENNReal`.
-/
noncomputable def interactionVariation (W : Finset 𝕏 → ℂ) (x : 𝕏) : ENNReal :=
  1 + ∑' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal ‖W X.1 - 1‖

/-- Definitional unfolding of `interactionVariation`. -/
lemma interactionVariation_def (W : Finset 𝕏 → ℂ) (x : 𝕏) :
    interactionVariation W x =
      1 + ∑' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal ‖W X.1 - 1‖ := by
  unfold interactionVariation
  rfl

/-- Lower bound `1 ≤ interactionVariation W x`. -/
theorem one_le_interactionVariation (W : Finset 𝕏 → ℂ) (x : 𝕏) :
    1 ≤ interactionVariation W x := by
  rw [interactionVariation_def]
  exact le_self_add

/-- Uniform supremum interaction variation $\overline{C}_W := \sup_{y \in \mathbb{X}} C_W(y)$ in
`ENNReal`. -/
noncomputable def supInteractionVariation (W : Finset 𝕏 → ℂ) : ENNReal :=
  ⨆ y : 𝕏, interactionVariation W y

/-- Definitional unfolding of `supInteractionVariation`. -/
lemma supInteractionVariation_def (W : Finset 𝕏 → ℂ) :
    supInteractionVariation W = ⨆ y : 𝕏, interactionVariation W y := by
  unfold supInteractionVariation
  rfl

/-- Site-wise upper bound `interactionVariation W x ≤ supInteractionVariation W`. -/
theorem interactionVariation_le_supInteractionVariation (W : Finset 𝕏 → ℂ) (x : 𝕏) :
    interactionVariation W x ≤ supInteractionVariation W := by
  rw [supInteractionVariation_def]
  exact le_iSup (interactionVariation W) x

/-- Lower bound `1 ≤ supInteractionVariation W` whenever the lattice contains a site `x`. -/
theorem one_le_supInteractionVariation (W : Finset 𝕏 → ℂ) (x : 𝕏) :
    1 ≤ supInteractionVariation W :=
  (one_le_interactionVariation W x).trans (interactionVariation_le_supInteractionVariation W x)

/-- **Uniform parameter-free Kotecký--Preiss criterion**
(`\label{cor:kotecky-preiss-without-alpha}`, Section 2.3, lines 189–195): if
$$|z(x) W(x)| \prod_{\{x\} \subsetneq X} \max\{|W(X)|, 1\} \le
\frac{1}{\overline{C}_W\,\mathrm{e}}$$
for all $x \in \mathbb{X}$, then the hypotheses of `thm:dobrushin-Z-non-zero-finite` hold with
constant $\alpha = \overline{C}_W^{-1} \in [0, 1]$ and $r = \alpha / (1 + \alpha) \le 1/2$. -/
theorem koteckyPreiss_without_alpha {z : 𝕏 → ℂ} {W : Finset 𝕏 → ℂ}
    (h : ∀ x,
      ENNReal.ofReal ‖z x * W {x}‖ *
          ∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1) ≤
        (supInteractionVariation W * ENNReal.ofReal (Real.exp 1))⁻¹) :
    let α : ℝ := (supInteractionVariation W)⁻¹.toReal
    0 ≤ α ∧ α ≤ 1 ∧ α / (1 + α) ≤ 1 / 2 ∧
      DobrushinSokalCriterion z W (fun _ ↦ α / (1 + α)) := by
  intro α
  set C : ENNReal := supInteractionVariation W
  have hα_eq : α = C⁻¹.toReal := rfl
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  have hα1 : α ≤ 1 := by
    by_cases hC0 : C = 0
    · rw [hα_eq, hC0]
      simp
    · by_cases hCtop : C = ⊤
      · rw [hα_eq, hCtop]
        simp
      · by_cases hne : Nonempty 𝕏
        · obtain ⟨x₀⟩ := hne
          have hCinv1 : C⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (one_le_supInteractionVariation W x₀)
          simpa [hα_eq] using ENNReal.toReal_mono ENNReal.one_ne_top hCinv1
        · have hCzero : C = 0 := by
            rw [show C = ⨆ y : 𝕏, interactionVariation W y from supInteractionVariation_def W]
            exact iSup_eq_bot.mpr fun y ↦ (hne ⟨y⟩).elim
          exact (hC0 hCzero).elim
  have hr_half : α / (1 + α) ≤ 1 / 2 := by
    have hpos : 0 < 1 + α := by linarith
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  refine ⟨hα0, hα1, hr_half, ?_⟩
  refine dobrushinSokalCriterion_of_koteckyPreissLike (α := fun _ ↦ α) ?_
  rw [koteckyPreissLikeCriterion_def]
  refine ⟨fun _ ↦ hα0, fun x ↦ ?_⟩
  have hCge1 : 1 ≤ C := one_le_supInteractionVariation W x
  have hC0 : C ≠ 0 := (zero_lt_one.trans_le hCge1).ne'
  have hexp0 : ENNReal.ofReal (Real.exp 1) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos 1)).ne'
  by_cases hCtop : C = ⊤
  · have hrhs0 : (C * ENNReal.ofReal (Real.exp 1))⁻¹ = 0 := by
      rw [hCtop, ENNReal.top_mul hexp0, ENNReal.inv_top]
    have hxle0 :
        ENNReal.ofReal ‖z x * W {x}‖ *
            ∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1) ≤ 0 :=
      (h x).trans (le_of_eq hrhs0)
    have hprod1 : 1 ≤ ∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1) := by
      rw [ennreal_tprod_eq_iSup_of_one_le (fun _ ↦ by simp)]
      exact le_iSup_of_le (∅ : Finset {S : Finset 𝕏 // {x} ⊂ S}) (by simp)
    have hzW0 : ENNReal.ofReal ‖z x * W {x}‖ = 0 :=
      le_antisymm ((le_mul_of_one_le_right zero_le hprod1).trans hxle0) zero_le
    rw [hzW0, zero_mul, zero_mul]
    exact zero_le
  · have hCinv_netop : C⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hC0
    have hα_ofReal : ENNReal.ofReal α = C⁻¹ := ENNReal.ofReal_toReal hCinv_netop
    have hexp_arg :
        ENNReal.ofReal α +
            ∑' X : {S : Finset 𝕏 // {x} ⊂ S},
              ENNReal.ofReal (‖W X.1 - 1‖ * maxAlphaWeight (fun _ ↦ α) x X.1) ≤ 1 := by
      have hsum_le :
          (∑' X : {S : Finset 𝕏 // {x} ⊂ S},
              ENNReal.ofReal (‖W X.1 - 1‖ * maxAlphaWeight (fun _ ↦ α) x X.1)) ≤
            (∑' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal ‖W X.1 - 1‖) * C⁻¹ := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun X ↦ ?_
        rw [← hα_ofReal, ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (maxAlphaWeight_const_le hα0 hα1 x X.1) (norm_nonneg _))
      calc ENNReal.ofReal α +
            ∑' X : {S : Finset 𝕏 // {x} ⊂ S},
              ENNReal.ofReal (‖W X.1 - 1‖ * maxAlphaWeight (fun _ ↦ α) x X.1)
          ≤ 1 * C⁻¹ +
              (∑' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal ‖W X.1 - 1‖) * C⁻¹ := by
            rw [one_mul, hα_ofReal]
            exact add_le_add_right hsum_le _
        _ = interactionVariation W x * C⁻¹ := by
            rw [← add_mul, interactionVariation_def]
        _ ≤ C * C⁻¹ := mul_le_mul_left (interactionVariation_le_supInteractionVariation W x) _
        _ = 1 := ENNReal.mul_inv_cancel hC0 hCtop
    have hexp_le :
        ennrealExp (ENNReal.ofReal α +
            ∑' X : {S : Finset 𝕏 // {x} ⊂ S},
              ENNReal.ofReal (‖W X.1 - 1‖ * maxAlphaWeight (fun _ ↦ α) x X.1)) ≤
          ENNReal.ofReal (Real.exp 1) := by
      calc ennrealExp _ ≤ ennrealExp 1 := ennrealExp_mono hexp_arg
        _ = ENNReal.ofReal (Real.exp 1) := by
            rw [← ENNReal.ofReal_one, ennrealExp_ofReal zero_le_one]
    calc ENNReal.ofReal ‖z x * W {x}‖ *
          (∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1)) *
          ennrealExp (ENNReal.ofReal α +
            ∑' X : {S : Finset 𝕏 // {x} ⊂ S},
              ENNReal.ofReal (‖W X.1 - 1‖ * maxAlphaWeight (fun _ ↦ α) x X.1))
        ≤ (C * ENNReal.ofReal (Real.exp 1))⁻¹ * ENNReal.ofReal (Real.exp 1) :=
          mul_le_mul' (h x) hexp_le
      _ = C⁻¹ * (ENNReal.ofReal (Real.exp 1))⁻¹ * ENNReal.ofReal (Real.exp 1) := by
          rw [ENNReal.mul_inv (Or.inl hC0) (Or.inl hCtop)]
      _ = C⁻¹ := by
          rw [mul_assoc, ENNReal.inv_mul_cancel hexp0 ENNReal.ofReal_ne_top, mul_one]
      _ = ENNReal.ofReal α := hα_ofReal.symm

/-- Partition-function zero-freeness and two-sided exponential bounds under the uniform
parameter-free Kotecký--Preiss criterion. -/
theorem uniform_koteckyPreiss_criterion {z : 𝕏 → ℂ} {W : Finset 𝕏 → ℂ}
    (h : ∀ x,
      ENNReal.ofReal ‖z x * W {x}‖ *
          ∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (max ‖W X.1‖ 1) ≤
        (supInteractionVariation W * ENNReal.ofReal (Real.exp 1))⁻¹)
    (Λ : Finset 𝕏) :
    let r : ℝ := (supInteractionVariation W)⁻¹.toReal / (1 + (supInteractionVariation W)⁻¹.toReal)
    partitionFunction z W Λ ≠ 0 ∧
      0 < (1 - r) ^ #Λ ∧ (1 - r) ^ #Λ ≤ ‖partitionFunction z W Λ‖ ∧
      ‖partitionFunction z W Λ‖ ≤ (1 + r) ^ #Λ := by
  intro r
  have hcrit : DobrushinSokalCriterion z W (fun _ ↦ r) := (koteckyPreiss_without_alpha h).2.2.2
  have hlow := partitionFunction_lower_bound hcrit Λ
  have hup := partitionFunction_upper_bound hcrit Λ
  rw [monomialWeight_const] at hlow hup
  exact ⟨partitionFunction_ne_zero hcrit Λ, hlow.1, hlow.2, hup⟩

end UniformKoteckyPreiss

/-! ### Section 2.3: Pointwise absolutely summable potential criterion (lines 199–207) -/

section PotentialBound

variable {𝕏 : Type*}

/-- Pointwise absolute potential degree $D_V(x) := \sum_{\{x\} \subsetneq X} |V(X)|$ in `ENNReal`.
-/
noncomputable def potentialDegree (V : Finset 𝕏 → ℂ) (x : 𝕏) : ENNReal :=
  ∑' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal ‖V X.1‖

/-- Definitional unfolding of `potentialDegree`. -/
lemma potentialDegree_def (V : Finset 𝕏 → ℂ) (x : 𝕏) :
    potentialDegree V x = ∑' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal ‖V X.1‖ := by
  unfold potentialDegree
  rfl

/-- Elementary complex exponential inequality $1 + |\mathrm{e}^\zeta - 1| \le \mathrm{e}^{|\zeta|}$
for all $\zeta \in \mathbb{C}$ (Section 2.3, line 203). -/
theorem one_add_norm_cexp_sub_one_le (ζ : ℂ) :
    1 + ‖Complex.exp ζ - 1‖ ≤ Real.exp ‖ζ‖ := by
  have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum ζ 1
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
  linarith

/-- Pointwise Dobrushin--Sokal factor bound at $\alpha \equiv 1$ for $W(X) = \exp(-V(X))$:
`dobrushinFactor (fun S ↦ Complex.exp (-V S)) (fun _ ↦ 1) x X ≤ Real.exp ‖V X‖`. -/
theorem dobrushinFactor_cexp_neg_le (V : Finset 𝕏 → ℂ) (x : 𝕏) (X : Finset 𝕏) :
    dobrushinFactor (fun S ↦ Complex.exp (-V S)) (fun _ ↦ 1) x X ≤ Real.exp ‖V X‖ := by
  rw [dobrushinFactor_le_iff]
  refine ⟨?_, fun S _ _ ↦ ?_⟩
  · rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hre : (-V X).re ≤ |(-V X).re| := le_abs_self _
    have habs : |(-V X).re| ≤ ‖-V X‖ := Complex.abs_re_le_norm (-V X)
    simpa [norm_neg] using hre.trans habs
  · rw [monomialWeight_one, mul_one]
    simpa [norm_neg] using one_add_norm_cexp_sub_one_le (-V X)

/-- `ENNReal`-valued criterion for complex multi-body potentials $W = \exp(-V)$ without requiring
finiteness of $D_V(x)$ when $z(x) W(x) = 0$. -/
theorem dobrushinSokalCriterion_of_potential_bound_ennreal {z : 𝕏 → ℂ} {V : Finset 𝕏 → ℂ}
    (h : ∀ x,
      2 * ENNReal.ofReal ‖z x * Complex.exp (-V {x})‖ * ennrealExp (potentialDegree V x) ≤ 1) :
    DobrushinSokalCriterion z (fun X ↦ Complex.exp (-V X)) (fun _ ↦ 1 / 2) := by
  let W : Finset 𝕏 → ℂ := fun X ↦ Complex.exp (-V X)
  have hr : ∀ _ : 𝕏, (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) < 1 := fun _ ↦ by norm_num
  have hαr : alphaOfRadius (fun _ : 𝕏 ↦ (1 / 2 : ℝ)) = fun _ ↦ 1 := by
    funext _
    rw [alphaOfRadius_def]
    norm_num
  rw [dobrushinSokalCriterion_def]
  refine ⟨hr, fun x ↦ ?_⟩
  rw [hαr]
  have hprod_le :
      (∏' X : {S : Finset 𝕏 // {x} ⊂ S}, ENNReal.ofReal (dobrushinFactor W (fun _ ↦ 1) x X.1)) ≤
        ennrealExp (potentialDegree V x) := by
    rw [potentialDegree_def, ennrealExp_tsum]
    refine ennreal_tprod_le_tprod_of_one_le
      (fun X ↦ by
        simpa using ENNReal.ofReal_le_ofReal
          (one_le_dobrushinFactor_of_ne_singleton W (fun _ ↦ zero_le_one)
            (X := ⟨X.1, X.2.1 (Finset.mem_singleton_self x)⟩) X.2.ne'))
      (fun _ ↦ one_le_ennrealExp _)
      fun s ↦ ⟨s, Finset.prod_le_prod fun X _ ↦ ?_⟩
    rw [ennrealExp_ofReal (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (dobrushinFactor_cexp_neg_le V x X.1)
  have hmul :
      ENNReal.ofReal ‖z x‖ * dobrushinProd W (fun _ ↦ 1) x ≤
        ENNReal.ofReal ‖z x * W {x}‖ * ennrealExp (potentialDegree V x) := by
    rw [dobrushinProd_eq_mul_ssubset W (fun _ ↦ zero_le_one) x, ← mul_assoc,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul]
    exact mul_le_mul_right hprod_le _
  have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 : ENNReal) / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  refine hmul.trans ?_
  rw [hhalf, ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  have hx := h x
  have heq :
      ENNReal.ofReal ‖z x * W {x}‖ * ennrealExp (potentialDegree V x) * 2 =
        2 * ENNReal.ofReal ‖z x * Complex.exp (-V {x})‖ * ennrealExp (potentialDegree V x) := by
    dsimp only [W]
    ring
  rwa [heq]

/-- **Criterion for pointwise absolutely summable multi-body potentials** (Section 2.3, lines
199–207): for $W = \exp(-V)$ with $D_V(x) < \infty$ and
$2 |z(x) W(x)| \exp(D_V(x)) \le 1$ for all $x \in \mathbb{X}$, the Dobrushin--Sokal criterion
holds with constant radius $r \equiv 1/2$ ($\alpha \equiv 1$). -/
theorem dobrushinSokalCriterion_of_potential_bound {z : 𝕏 → ℂ} {V : Finset 𝕏 → ℂ}
    (hfin : ∀ x, potentialDegree V x < ⊤)
    (h : ∀ x, 2 * ‖z x * Complex.exp (-V {x})‖ * Real.exp (potentialDegree V x).toReal ≤ 1) :
    DobrushinSokalCriterion z (fun X ↦ Complex.exp (-V X)) (fun _ ↦ 1 / 2) := by
  refine dobrushinSokalCriterion_of_potential_bound_ennreal fun x ↦ ?_
  have hne : potentialDegree V x ≠ ⊤ := (hfin x).ne
  simp only [ennrealExp_def, hne, ↓reduceIte]
  have h2 : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
  rw [h2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _))]
  simpa using ENNReal.ofReal_le_ofReal (h x)

end PotentialBound

/-! ### Non-vacuity witness on a genuine 3-body interaction -/

section NonVacuity

/-- **Non-vacuity witness**: there exist a non-zero complex activity `z : Fin 3 → ℂ`, a genuine
3-body (non-pair) interaction `W : Finset (Fin 3) → ℂ` with `W {0, 1, 2} ≠ 1`, and a radius
`r : Fin 3 → ℝ` satisfying `DobrushinSokalCriterion z W r`, yielding a non-vanishing grand
partition function `partitionFunction z W Finset.univ ≠ 0`. -/
theorem dobrushinSokalCriterion_nonvacuous :
    ∃ (z : Fin 3 → ℂ) (W : Finset (Fin 3) → ℂ) (r : Fin 3 → ℝ),
      (∀ x, z x ≠ 0) ∧
      W {0, 1, 2} ≠ 1 ∧
      ¬ IsPairInteraction W ∧
      DobrushinSokalCriterion z W r ∧
      partitionFunction z W Finset.univ ≠ 0 := by
  let z : Fin 3 → ℂ := fun _ ↦ (1 / 10 : ℂ)
  let W : Finset (Fin 3) → ℂ := fun X ↦
    if X = ({0, 1, 2} : Finset (Fin 3)) then (1 / 2 : ℂ)
    else if X = ({0, 1} : Finset (Fin 3)) then (3 / 4 : ℂ)
    else 1
  let r : Fin 3 → ℝ := fun _ ↦ (1 / 4 : ℝ)
  have hz_ne : ∀ x : Fin 3, z x ≠ 0 := fun _ ↦ by norm_num [z]
  have hW012 : W {0, 1, 2} ≠ 1 := by
    simp only [W, ↓reduceIte]
    norm_num
  have hnot_pair : ¬ IsPairInteraction W := fun hpair ↦
    hW012 (hpair {0, 1, 2} (by decide))
  have hr : ∀ x : Fin 3, 0 ≤ r x ∧ r x < 1 := fun _ ↦ by norm_num [r]
  have hα : alphaOfRadius r = fun _ ↦ (1 / 3 : ℝ) := by
    funext _
    rw [alphaOfRadius_def]
    dsimp only [r]
    norm_num
  have hW_sing : ∀ x : Fin 3, W {x} = 1 := fun x ↦ by
    have h1 : ({x} : Finset (Fin 3)) ≠ {0, 1, 2} := fun hEq ↦ by
      have := congrArg Finset.card hEq
      have h3 : #({0, 1, 2} : Finset (Fin 3)) = 3 := by decide
      simp only [Finset.card_singleton] at this
      omega
    have h2 : ({x} : Finset (Fin 3)) ≠ {0, 1} := fun hEq ↦ by
      have := congrArg Finset.card hEq
      have h2c : #({0, 1} : Finset (Fin 3)) = 2 := by decide
      simp only [Finset.card_singleton] at this
      omega
    simp [W, h1, h2]
  have hcrit : DobrushinSokalCriterion z W r := by
    rw [dobrushinSokalCriterion_def]
    refine ⟨hr, fun x ↦ ?_⟩
    rw [hα]
    have hfac_ge1 : ∀ X : {S : Finset (Fin 3) // x ∈ S},
        1 ≤ ENNReal.ofReal (dobrushinFactor W (fun _ ↦ 1 / 3) x X.1) := by
      intro X
      by_cases hsing : X.1 = {x}
      · simp [hsing, dobrushinFactor_singleton, hW_sing x]
      · simpa using ENNReal.ofReal_le_ofReal
          (one_le_dobrushinFactor_of_ne_singleton W (fun _ ↦ by norm_num) hsing)
    have hfac_le : ∀ X : {S : Finset (Fin 3) // x ∈ S},
        dobrushinFactor W (fun _ ↦ 1 / 3) x X.1 ≤ 3 / 2 := by
      intro X
      rw [dobrushinFactor_le_iff]
      have hnormW : ‖W X.1‖ ≤ 1 := by
        dsimp only [W]
        split_ifs <;> norm_num
      have hnormSub : ‖W X.1 - 1‖ ≤ 1 / 2 := by
        dsimp only [W]
        split_ifs
        · have : ((1 / 2 : ℂ) - 1) = ((-1 / 2 : ℝ) : ℂ) := by norm_num
          rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
        · have : ((3 / 4 : ℂ) - 1) = ((-1 / 4 : ℝ) : ℂ) := by norm_num
          rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
        · norm_num
      refine ⟨by linarith, fun S _ _ ↦ ?_⟩
      have hmono : monomialWeight (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) S ≤ 1 := by
        rw [monomialWeight_const]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      have hmul : ‖W X.1 - 1‖ * monomialWeight (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) S ≤ 1 / 2 := by
        calc ‖W X.1 - 1‖ * monomialWeight (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) S
            ≤ (1 / 2) * 1 := mul_le_mul hnormSub hmono
              (monomialWeight_nonneg fun _ _ ↦ by norm_num) (by norm_num)
          _ = 1 / 2 := mul_one _
      linarith
    have hprod_le : dobrushinProd W (fun _ ↦ 1 / 3) x ≤ ENNReal.ofReal (9 / 4 : ℝ) := by
      rw [dobrushinProd_def, ennreal_tprod_eq_iSup_of_one_le hfac_ge1]
      refine iSup_le fun s ↦ ?_
      let p : {S : Finset (Fin 3) // x ∈ S} → Prop := fun X ↦
        X.1 = {0, 1, 2} ∨ X.1 = {0, 1}
      rw [← Finset.prod_filter_mul_prod_filter_not s p]
      have hrest :
          (∏ X ∈ s with ¬ p X, ENNReal.ofReal (dobrushinFactor W (fun _ ↦ 1 / 3) x X.1)) = 1 := by
        refine Finset.prod_eq_one fun X hX ↦ ?_
        have hnp : ¬ p X := (Finset.mem_filter.mp hX).2
        have h1 : X.1 ≠ {0, 1, 2} := fun h ↦ hnp (Or.inl h)
        have h2 : X.1 ≠ {0, 1} := fun h ↦ hnp (Or.inr h)
        have hWX : W X.1 = 1 := by simp [W, h1, h2]
        simp [dobrushinFactor_def, dobrushinFactorOn_of_eq_one hWX]
      rw [hrest, mul_one]
      have hcard_le : #(s.filter p) ≤ 2 := by
        have hsub : (s.filter p).image Subtype.val ⊆
            ({{0, 1, 2}, {0, 1}} : Finset (Finset (Fin 3))) := by
          intro S hS
          obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hS
          rcases (Finset.mem_filter.mp hX).2 with h | h <;> simp [h]
        calc #(s.filter p) = #((s.filter p).image Subtype.val) :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ #({{0, 1, 2}, {0, 1}} : Finset (Finset (Fin 3))) := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      calc (∏ X ∈ s with p X, ENNReal.ofReal (dobrushinFactor W (fun _ ↦ 1 / 3) x X.1))
          ≤ ∏ X ∈ s with p X, ENNReal.ofReal (3 / 2 : ℝ) :=
            Finset.prod_le_prod fun X _ ↦ ENNReal.ofReal_le_ofReal (hfac_le X)
        _ = (ENNReal.ofReal (3 / 2 : ℝ)) ^ #(s.filter p) := by simp
        _ ≤ (ENNReal.ofReal (3 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_right₀
              (by simpa using ENNReal.ofReal_le_ofReal (by norm_num : (1 : ℝ) ≤ 3 / 2)) hcard_le
        _ = ENNReal.ofReal (9 / 4 : ℝ) := by
            rw [sq, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)]
            norm_num
    have hz_norm : ‖z x‖ = 1 / 10 := by
      have : z x = ((1 / 10 : ℝ) : ℂ) := by norm_num [z]
      rw [this, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    calc ENNReal.ofReal ‖z x‖ * dobrushinProd W (fun _ ↦ 1 / 3) x
        ≤ ENNReal.ofReal (1 / 10 : ℝ) * ENNReal.ofReal (9 / 4 : ℝ) := by
          rw [hz_norm]
          exact mul_le_mul_right hprod_le _
      _ = ENNReal.ofReal (9 / 40 : ℝ) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 10)]
          norm_num
      _ ≤ ENNReal.ofReal (r x) := ENNReal.ofReal_le_ofReal (by norm_num [r])
  exact ⟨z, W, r, hz_ne, hW012, hnot_pair, hcrit, partitionFunction_ne_zero hcrit Finset.univ⟩

end NonVacuity

end Papers.arxiv_2508_12078
