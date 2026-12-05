module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kariane Calta, Sarah Covey, Timothy E.
   Goldberg, Lauren L. Rose, Daniel Rose-Levine, "Affine Equivalence of Subsets of
   $\mathbb{F}_2^n$ via Venn Diagrams and Applications to Sidon Sets", arXiv:2509.00556 (v1),
   https://arxiv.org/abs/2509.00556. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00556.ZeroSumSubspace

/-!
# Concrete Venn Region and Affine Equivalence Examples in $\mathbb{F}_2^9$

Concrete computations on 13-element subsets of $\mathbb{F}_2^9$ of affine dimension $9$: the
fundamental basis $\mathscr{X} = \{X_1, X_2, X_3\}$ of $E(S)$ for `runningExampleSet`, all eight
values of $\varphi : \mathcal{P}(D) \to E(S)$ and $z_{\mathscr{X}}, v_{\mathscr{X}}$ on
$\mathbb{F}_2^3$, dot-product union/intersection identities, the second basis $\mathscr{Y}$ and its
$(M^T)^{-1}$ Venn coordinate transformation, and three 13-element sets $S_1, S_2, S_3 \subseteq
\mathbb{F}_2^9$ sharing Venn cardinality multiset $\{0, 1, 1, 1, 1, 3, 3, 3\}$ with $S_1 \sim S_2$
and $S_1, S_2 \not\sim S_3$.

## Main declarations
* `runningExampleDepEquiv`, `runningBasisX`, `finrank_evenZeroSumSubmodule_runningExampleSet`,
  `sumsetMap_runningExample_eq_zeroSumCoord`, `image_ofBoolRing_sumsetMap_runningExample`,
  `image_ofBoolRing_zeroSumCoord_runningBasisX_table`,
  `image_carrier_vennCoord_runningBasisX_table`, `ncard_vennCoord_runningBasisX_table`,
  `ofBoolRing_zeroSumCoord_runningBasisX_101_eq_union`,
  `carrier_vennCoord_runningBasisX_101_eq_inter`.
* `runningChangeMatrix`, `runningChangeMatrixInv`, `runningVennTransformMatrix`, `runningBasisY`,
  `vennCoord_runningBasisX_eq_runningBasisY`, `vennCoord_runningBasisX_111_eq_runningBasisY_001`,
  `carrier_vennCoord_runningBasisX_001_and_runningBasisY_111_ne_a4`,
  `vennCoord_runningBasisX_pairs`.
* `vennCountExampleS1`, `vennCountExampleX`, `vennCountExampleS2`, `vennCountExampleY`,
  `vennCountExampleS3`, `vennCountBasis1`, `vennCountBasis2`, `vennCountBasis3`,
  `vennCountExample_ncard_table`, `vennCardMultiset_vennCountExampleS1`,
  `vennCardMultiset_vennCountExampleS2`, `vennCardMultiset_vennCountExampleS3`,
  `vennCountEquivMatrix`, `ncard_vennCoord_vennCountBasis1_eq_mulVec`,
  `affinelyEquivalent_vennCountExampleS1_vennCountExampleS2`,
  `not_affinelyEquivalent_vennCountExampleS1_vennCountExampleS3`,
  `not_affinelyEquivalent_vennCountExampleS2_vennCountExampleS3`.

## Source correspondence
Sections 3 and 5 examples of `arXiv:2509.00556v1`:
* `\label{running-example-3}`: `runningBasisX`, `runningBasisY`, `runningBasisY_values`,
  `runningExampleX1_symmDiff_runningExampleX2_ne_runningExampleX3`, `runningExample_symmDiff_sets`,
  `vennCoord_runningBasisX_pairs`.
* `\label{running-example-4}`, Table `\label{running-bitstring-table}`:
  `image_ofBoolRing_zeroSumCoord_runningBasisX_table`,
  `image_carrier_vennCoord_runningBasisX_table`, `ncard_vennCoord_runningBasisX_table`,
  `dotProduct_101_eq_one_iff`, `ofBoolRing_zeroSumCoord_runningBasisX_eq_biUnion`,
  `ofBoolRing_zeroSumCoord_runningBasisX_101_eq_union`,
  `carrier_vennCoord_runningBasisX_101_eq_inter`.
* `\label{running-example-5}`: `runningChangeMatrix`, `runningChangeMatrixInv`,
  `runningVennTransformMatrix`, `transpose_inv_runningChangeMatrix`,
  `vennCoord_runningBasisX_eq_runningBasisY`, `vennCoord_runningBasisX_111_eq_runningBasisY_001`,
  `carrier_vennCoord_runningBasisX_001_and_runningBasisY_111_ne_a4`,
  `vennCoord_runningBasisX_pairs`.
* `\label{running-example-2}`: `runningExampleDepEquiv`, `runningBasisX`,
  `finrank_evenZeroSumSubmodule_runningExampleSet`, `image_ofBoolRing_runningBasisX`,
  `sumsetMap_runningExample_eq_zeroSumCoord`, `image_ofBoolRing_sumsetMap_runningExample`.
* `\label{ex:venn-count-example}`, Table `\label{tab:venn-count-example}`: `vennCountExampleS1`,
  `vennCountExampleS2`, `vennCountExampleS3`, `isAffineBasis_vennCountExampleS2`,
  `isAffineBasis_vennCountExampleS3`, `vennCountBasis1`, `vennCountBasis2`, `vennCountBasis3`,
  `vennCountExample_ncard_table`, `vennCardMultiset_vennCountExampleS1`,
  `vennCardMultiset_vennCountExampleS2`, `vennCardMultiset_vennCountExampleS3`,
  `vennCountEquivMatrix`, `ncard_vennCoord_vennCountBasis1_eq_mulVec`,
  `affinelyEquivalent_vennCountExampleS1_vennCountExampleS2`,
  `not_affinelyEquivalent_vennCountExampleS1_vennCountExampleS3`,
  `not_affinelyEquivalent_vennCountExampleS2_vennCountExampleS3`.

## Formalization Notes
* On line 1299 of `\label{running-example-5}` in `arXiv:2509.00556v1`,
  $v_{\mathscr{X}}(111) = v_{\mathscr{Y}}(001) = \{\vv{a}_4\}$ from line 870 of
  `\label{running-example-3}` is printed as $v_{\mathscr{X}}(001) = v_{\mathscr{Y}}(111) =
  \{\vv{a}_4\}$; see `vennCoord_runningBasisX_111_eq_runningBasisY_001`,
  `image_carrier_vennCoord_runningBasisX_111`, and
  `carrier_vennCoord_runningBasisX_001_and_runningBasisY_111_ne_a4`.
-/

public section

namespace Papers.arxiv_2509_00556

open scoped BigOperators symmDiff Affine Papers.arxiv_2509_00556

section SupportInfrastructure
private lemma injective_runningExampleA : Function.Injective runningExampleA := by
  intro i₁ i₂ h; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hj := congr_fun h ⟨i₁, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i₂.isLt)⟩
    simp [Nat.ne_of_gt hlt] at hj
  · have hj := congr_fun h ⟨i₂, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ i₁.isLt)⟩
    simp [Nat.ne_of_gt hlt] at hj
private lemma affineSpan_runningExampleBasis_eq_top :
    affineSpan (ZMod 2) runningExampleBasis = ⊤ := by
  have hne : runningExampleSet.Nonempty := ⟨runningExampleA 0, by
    rw [runningExampleSet_def, runningExampleBasis_def]; exact Set.mem_union_left _ ⟨0, rfl⟩⟩
  have hcard := ncard_coe_affineSpan_zmod_two hne
  rw [affineDim_runningExampleSet, ← isAffineBasis_runningExampleBasis.affineSpan_eq] at hcard
  have huniv : (Set.univ : Set (Fin 9 → ZMod 2)).ncard = 2 ^ 9 := by
    rw [Set.ncard_univ, Nat.card_pi, Nat.card_zmod]; simp
  have heq : (affineSpan (ZMod 2) runningExampleBasis : Set (Fin 9 → ZMod 2)) = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by omega) Set.finite_univ
  ext x; exact ⟨fun _ ↦ AffineSubspace.mem_top _ _ x,
    fun _ ↦ SetLike.mem_coe.mp (heq.symm ▸ Set.mem_univ x)⟩
private lemma isAffineBasis_of_runningExampleBasis_subset {S : Set (Fin 9 → ZMod 2)}
    (hBS : runningExampleBasis ⊆ S) : IsAffineBasis (ZMod 2) runningExampleBasis S :=
  ⟨hBS, isAffineBasis_runningExampleBasis.affineIndependent,
    le_antisymm (affineSpan_mono (ZMod 2) hBS)
      (by rw [affineSpan_runningExampleBasis_eq_top]; exact le_top)⟩
private lemma disjoint_runningExampleBasis_range {w : Fin 3 → (Fin 9 → ZMod 2)}
    (h : ∀ k : Fin 3, ∃ j₁ j₂ : Fin 9, j₁ ≠ j₂ ∧ w k j₁ = 1 ∧ w k j₂ = 1) :
    Disjoint runningExampleBasis (Set.range w) := by
  rw [runningExampleBasis_def, Set.disjoint_iff]; rintro x ⟨⟨i, rfl⟩, ⟨k, hk⟩⟩
  obtain ⟨j₁, j₂, hne, h1, h2⟩ := h k
  rw [hk, runningExampleA_apply, ite_eq_left_iff] at h1 h2
  exact hne (Fin.ext ((by_contra fun hn ↦ zero_ne_one (h1 hn)).symm.trans
    (by_contra fun hn ↦ zero_ne_one (h2 hn))))
private lemma sumElim_injective {w : Fin 3 → (Fin 9 → ZMod 2)} (hinj : Function.Injective w)
    (hdisj : Disjoint runningExampleBasis (Set.range w)) :
    Function.Injective (Sum.elim runningExampleA w) :=
  injective_runningExampleA.sumElim hinj fun j k hjk ↦
    Set.disjoint_left.mp hdisj (by rw [runningExampleBasis_def]; exact ⟨j, rfl⟩) ⟨k, hjk.symm⟩
private lemma dep_mem_sdiff {S : Set (Fin 9 → ZMod 2)} {w : Fin 3 → (Fin 9 → ZMod 2)}
    (hdisj : Disjoint runningExampleBasis (Set.range w))
    (hS : S = runningExampleBasis ∪ Set.range w) (k : Fin 3) : w k ∈ S \ runningExampleBasis :=
  ⟨by rw [hS]; exact Set.mem_union_right _ ⟨k, rfl⟩,
    fun hB ↦ Set.disjoint_left.mp hdisj hB ⟨k, rfl⟩⟩
private lemma dep_bijective {S : Set (Fin 9 → ZMod 2)} {w : Fin 3 → (Fin 9 → ZMod 2)}
    (hinj : Function.Injective w) (hS : S = runningExampleBasis ∪ Set.range w)
    (hmem : ∀ k : Fin 3, w k ∈ S \ runningExampleBasis) :
    Function.Bijective (fun k : Fin 3 ↦ (⟨w k, hmem k⟩ : ↥(S \ runningExampleBasis))) :=
  ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun ⟨x, hxS, hxB⟩ ↦ by
    rw [hS] at hxS
    exact hxS.elim (fun hB ↦ False.elim (hxB hB)) fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩
private def supportVennCoord (I : Fin 3 → Finset (Fin 10)) :
    Fin 10 ⊕ Fin 3 → (Fin 3 → ZMod 2)
  | .inl j => fun i ↦ if j ∈ I i then 1 else 0
  | .inr k => fun i ↦ if i = k then 1 else 0
private lemma basisOddSupport_eq_image_runningExampleA {S : Set (Fin 9 → ZMod 2)}
    (hB : IsAffineBasis (ZMod 2) runningExampleBasis S)
    {u : ↥(S \ runningExampleBasis)} {J : Finset (Fin 10)} (hodd : Odd J.card)
    (hsum : ∑ j ∈ J, runningExampleA j = (u : Fin 9 → ZMod 2)) :
    basisOddSupport hB u = J.image runningExampleA := by
  apply basisOddSupport_eq_of_odd_sum hB u
  · rw [Finset.coe_image, runningExampleBasis_def]; exact Set.image_subset_range _ _
  · rwa [Finset.card_image_of_injective J injective_runningExampleA]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ injective_runningExampleA h), hsum]
section EnumCoords
variable {S : Set (Fin 9 → ZMod 2)} {w : Fin 3 → (Fin 9 → ZMod 2)} {I : Fin 3 → Finset (Fin 10)}
  {hB : IsAffineBasis (ZMod 2) runningExampleBasis S} {e : Fin 3 ≃ ↥(S \ runningExampleBasis)}
private def isSupportBasis (S : Set (Fin 9 → ZMod 2)) (w : Fin 3 → (Fin 9 → ZMod 2))
    (I : Fin 3 → Finset (Fin 10)) (e : Fin 3 ≃ ↥(S \ runningExampleBasis)) : Prop :=
  Function.Injective w ∧ Disjoint runningExampleBasis (Set.range w) ∧
    S = runningExampleBasis ∪ Set.range w ∧
    (∀ k : Fin 3, ((e k : ↥(S \ runningExampleBasis)) : Fin 9 → ZMod 2) = w k) ∧
    (∀ k : Fin 3, Odd (I k).card) ∧ ∀ k : Fin 3, ∑ j ∈ I k, runningExampleA j = w k
private def enumPt (hS : S = runningExampleBasis ∪ Set.range w) : Fin 10 ⊕ Fin 3 → ↥S
  | .inl j => ⟨runningExampleA j,
      by rw [hS, runningExampleBasis_def]; exact Set.mem_union_left _ ⟨j, rfl⟩⟩
  | .inr k => ⟨w k, by rw [hS]; exact Set.mem_union_right _ ⟨k, rfl⟩⟩
private lemma coe_enumPt (hS : S = runningExampleBasis ∪ Set.range w) (p : Fin 10 ⊕ Fin 3) :
    ((enumPt hS p : ↥S) : Fin 9 → ZMod 2) = Sum.elim runningExampleA w p := by cases p <;> rfl
private lemma enumPt_surjective (hS : S = runningExampleBasis ∪ Set.range w) :
    Function.Surjective (enumPt hS) := by
  rintro ⟨x, hxS⟩; rw [hS, runningExampleBasis_def] at hxS
  exact hxS.elim (fun ⟨j, hj⟩ ↦ ⟨.inl j, Subtype.ext hj⟩) fun ⟨k, hk⟩ ↦ ⟨.inr k, Subtype.ext hk⟩
private lemma vennRegionOf_enumPt_eq_vennCoord (h : isSupportBasis S w I e) (p : Fin 10 ⊕ Fin 3) :
    vennRegionOf (evenZeroSumSubmodule S) (enumPt h.2.2.1 p) =
      vennCoord (dependentZeroSumFinBasis hB e) (supportVennCoord I p) := by
  apply (vennCoord (dependentZeroSumFinBasis hB e)).symm.injective
  rw [LinearEquiv.symm_apply_apply]; cases p with
  | inl j =>
    have hjB : runningExampleA j ∈ runningExampleBasis := by
      rw [runningExampleBasis_def]; exact ⟨j, rfl⟩
    rw [show enumPt h.2.2.1 (.inl j) = ⟨runningExampleA j, hB.subset hjB⟩ from rfl]
    ext i; classical
    rw [vennCoord_symm_vennRegionOf_basis_apply hB e hjB i,
      basisOddSupport_eq_image_runningExampleA hB (h.2.2.2.2.1 i)
        ((h.2.2.2.2.2 i).trans (h.2.2.2.1 i).symm)]
    simp only [injective_runningExampleA.mem_finset_image, supportVennCoord]
  | inr k =>
    rw [show enumPt h.2.2.1 (.inr k) = ⟨(e k).1, (e k).2.1⟩ from Subtype.ext (h.2.2.2.1 k).symm,
      vennCoord_symm_vennRegionOf_dependent]
    ext i; simp [supportVennCoord, Pi.single_apply, eq_comm]
private lemma image_carrier_vennCoord_eq_filter (h : isSupportBasis S w I e) (c : Fin 3 → ZMod 2) :
    Subtype.val '' (vennCoord (dependentZeroSumFinBasis hB e) c).carrier =
      Sum.elim runningExampleA w ''
        (↑(Finset.univ.filter fun p : Fin 10 ⊕ Fin 3 ↦ supportVennCoord I p = c) : Set _) := by
  ext v; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    VennRegion.mem_carrier_iff]
  refine ⟨fun ⟨x, hx, hv⟩ ↦ ?_,
    fun ⟨p, hp, hv⟩ ↦ ⟨enumPt h.2.2.1 p, ?_, (coe_enumPt h.2.2.1 p).trans hv⟩⟩
  · obtain ⟨p, rfl⟩ := enumPt_surjective h.2.2.1 x
    refine ⟨p, (vennCoord (dependentZeroSumFinBasis hB e)).injective ?_,
      (coe_enumPt h.2.2.1 p).symm.trans hv⟩
    rw [← vennRegionOf_enumPt_eq_vennCoord (hB := hB) h, hx]
  · rw [vennRegionOf_enumPt_eq_vennCoord (hB := hB) h, hp]
private lemma ncard_vennCoord_eq_card_filter (h : isSupportBasis S w I e) (c : Fin 3 → ZMod 2) :
    (vennCoord (dependentZeroSumFinBasis hB e) c).ncard =
      (Finset.univ.filter fun p : Fin 10 ⊕ Fin 3 ↦ supportVennCoord I p = c).card := by
  rw [VennRegion.ncard_def, ← Set.ncard_image_of_injective _ Subtype.val_injective,
    image_carrier_vennCoord_eq_filter (hB := hB) h,
    Set.ncard_image_of_injective _ (sumElim_injective h.1 h.2.1), Set.ncard_coe_finset]
private lemma image_ofBoolRing_zeroSumCoord_eq_filter (h : isSupportBasis S w I e)
    (c : Fin 3 → ZMod 2) : Subtype.val ''
        ofBoolRing (zeroSumCoord (dependentZeroSumFinBasis hB e) c : AsBoolRing (Set ↥S)) =
      Sum.elim runningExampleA w '' (↑(Finset.univ.filter fun p : Fin 10 ⊕ Fin 3 ↦
        dotProduct (supportVennCoord I p) c = 1) : Set _) := by
  let b := dependentZeroSumFinBasis hB e; ext v
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨x, hx, hv⟩ ↦ ?_,
    fun ⟨p, hp, hv⟩ ↦ ⟨enumPt h.2.2.1 p, ?_, (coe_enumPt h.2.2.1 p).trans hv⟩⟩
  · obtain ⟨p, rfl⟩ := enumPt_surjective h.2.2.1 x
    have hx1 :=
      (toDual_vennRegionOf_eq_one_iff (evenZeroSumSubmodule S) _ (zeroSumCoord b c)).mpr hx
    rw [vennRegionOf_enumPt_eq_vennCoord (hB := hB) h, toDual_vennCoord_zeroSumCoord] at hx1
    exact ⟨p, hx1, (coe_enumPt h.2.2.1 p).symm.trans hv⟩
  · rw [← toDual_vennRegionOf_eq_one_iff (evenZeroSumSubmodule S) _ (zeroSumCoord b c),
      vennRegionOf_enumPt_eq_vennCoord (hB := hB) h, toDual_vennCoord_zeroSumCoord, hp]
end EnumCoords
end SupportInfrastructure

section RunningBasisX
private def runningSupport : Fin 3 → Finset (Fin 10)
  | 0 => {0, 1, 2, 3, 4, 5, 6} | 1 => {3, 4, 5, 6, 7, 8, 9} | 2 => {2, 3, 7}
private lemma injective_runningExampleW : Function.Injective runningExampleW :=
  fun _ _ heq ↦ (by decide : ∀ k₁ k₂ : Fin 3,
    (∀ j : Fin 9, runningExampleW k₁ j = runningExampleW k₂ j) → k₁ = k₂) _ _ (congr_fun heq)
private lemma odd_runningSupport (k : Fin 3) : Odd (runningSupport k).card := by
  fin_cases k <;> decide
private lemma sum_runningSupport (k : Fin 3) :
    ∑ j ∈ runningSupport k, runningExampleA j = runningExampleW k := by
  ext r; fin_cases k <;> fin_cases r <;> decide
private lemma runningExampleSet_eq_union_range :
    runningExampleSet = runningExampleBasis ∪ Set.range runningExampleW := by
  rw [runningExampleSet_def, runningExampleDep_def]
private lemma disjoint_runningExampleBasis_range_w :
    Disjoint runningExampleBasis (Set.range runningExampleW) :=
  runningExampleDep_def ▸ disjoint_runningExampleBasis_runningExampleDep
/-- Enumeration `Fin 3 ≃ ↥(runningExampleSet \ runningExampleBasis)` via `runningExampleW`. -/
noncomputable def runningExampleDepEquiv : Fin 3 ≃ ↥(runningExampleSet \ runningExampleBasis) :=
  Equiv.ofBijective
    (fun k ↦ ⟨runningExampleW k, by
      exact dep_mem_sdiff disjoint_runningExampleBasis_range_w runningExampleSet_eq_union_range k⟩)
    (by exact dep_bijective injective_runningExampleW runningExampleSet_eq_union_range _)
/-- Coercion of `runningExampleDepEquiv k` to `Fin 9 → ZMod 2`. -/
@[simp, grind =] theorem coe_runningExampleDepEquiv (k : Fin 3) :
    ((runningExampleDepEquiv k : ↥(runningExampleSet \ runningExampleBasis)) : Fin 9 → ZMod 2) =
      runningExampleW k := by rw [runningExampleDepEquiv, Equiv.ofBijective_apply]
/-- Ordered $\mathbb{F}_2$-basis $\mathscr{X} = (X_1, X_2, X_3)$ of
`evenZeroSumSubmodule runningExampleSet`. -/
noncomputable def runningBasisX :
    Module.Basis (Fin 3) (ZMod 2) (evenZeroSumSubmodule runningExampleSet) :=
  dependentZeroSumFinBasis isAffineBasis_runningExampleBasis runningExampleDepEquiv
/-- Definitional equality for `runningBasisX`. -/
theorem runningBasisX_def : runningBasisX =
    dependentZeroSumFinBasis isAffineBasis_runningExampleBasis runningExampleDepEquiv := by rfl
/-- The $\mathbb{F}_2$-subspace `evenZeroSumSubmodule runningExampleSet` has dimension `3`. -/
theorem finrank_evenZeroSumSubmodule_runningExampleSet :
    Module.finrank (ZMod 2) (evenZeroSumSubmodule runningExampleSet) = 3 := by
  rw [Module.finrank_eq_card_basis runningBasisX, Fintype.card_fin]
private lemma isSupportBasis_running :
    isSupportBasis runningExampleSet runningExampleW runningSupport runningExampleDepEquiv :=
  ⟨injective_runningExampleW, disjoint_runningExampleBasis_range_w,
    runningExampleSet_eq_union_range, coe_runningExampleDepEquiv, odd_runningSupport,
    sum_runningSupport⟩
private lemma image_carrier_vennCoord_runningBasisX (c : Fin 3 → ZMod 2) :
    Subtype.val '' (vennCoord runningBasisX c).carrier = Sum.elim runningExampleA runningExampleW ''
      (↑(Finset.univ.filter fun p : Fin 10 ⊕ Fin 3 ↦ supportVennCoord runningSupport p = c) :
        Set _) :=
  runningBasisX_def ▸ image_carrier_vennCoord_eq_filter
    (hB := isAffineBasis_runningExampleBasis) isSupportBasis_running c
private lemma ncard_vennCoord_runningBasisX_eq_filter (c : Fin 3 → ZMod 2) :
    (vennCoord runningBasisX c).ncard =
      (Finset.univ.filter fun p : Fin 10 ⊕ Fin 3 ↦ supportVennCoord runningSupport p = c).card :=
  runningBasisX_def ▸ ncard_vennCoord_eq_card_filter
    (hB := isAffineBasis_runningExampleBasis) isSupportBasis_running c
private lemma image_ofBoolRing_zeroSumCoord_runningBasisX (c : Fin 3 → ZMod 2) :
    Subtype.val ''
        ofBoolRing (zeroSumCoord runningBasisX c : AsBoolRing (Set ↥runningExampleSet)) =
      Sum.elim runningExampleA runningExampleW '' (↑(Finset.univ.filter fun p : Fin 10 ⊕ Fin 3 ↦
        dotProduct (supportVennCoord runningSupport p) c = 1) : Set _) :=
  runningBasisX_def ▸ image_ofBoolRing_zeroSumCoord_eq_filter
    (hB := isAffineBasis_runningExampleBasis) isSupportBasis_running c
private lemma image_ofBoolRing_runningBasisX_eq (k : Fin 3) :
    Subtype.val '' ofBoolRing (runningBasisX k : AsBoolRing (Set ↥runningExampleSet)) =
      insert (runningExampleW k) (↑((runningSupport k).image runningExampleA) : Set _) := by
  rw [runningBasisX_def, dependentZeroSumFinBasis_apply, image_ofBoolRing_dependentZeroSumSet,
    basisOddSupport_eq_image_runningExampleA isAffineBasis_runningExampleBasis
      (odd_runningSupport k) ((sum_runningSupport k).trans (coe_runningExampleDepEquiv k).symm),
    coe_runningExampleDepEquiv]
/-- `runningBasisX` represents `(runningExampleX1, runningExampleX2, runningExampleX3)`. -/
theorem image_ofBoolRing_runningBasisX :
    Subtype.val '' ofBoolRing (runningBasisX 0 : AsBoolRing (Set ↥runningExampleSet)) =
        runningExampleX1 ∧
      Subtype.val '' ofBoolRing (runningBasisX 1 : AsBoolRing (Set ↥runningExampleSet)) =
        runningExampleX2 ∧
      Subtype.val '' ofBoolRing (runningBasisX 2 : AsBoolRing (Set ↥runningExampleSet)) =
        runningExampleX3 := by
  simp only [image_ofBoolRing_runningBasisX_eq, runningExampleX1_def, runningExampleX2_def,
    runningExampleX3_def, runningSupport]; simp
/-- Evaluation of `zeroSumCoord runningBasisX` across all eight bitstrings in $\mathbb{F}_2^3$. -/
theorem image_ofBoolRing_zeroSumCoord_runningBasisX_table :
    let z := fun c : Fin 3 → ZMod 2 ↦ Subtype.val ''
      ofBoolRing (zeroSumCoord runningBasisX c : AsBoolRing (Set ↥runningExampleSet))
    z ![0, 0, 0] = ∅ ∧ z ![1, 0, 0] = runningExampleX1 ∧ z ![0, 1, 0] = runningExampleX2 ∧
      z ![0, 0, 1] = runningExampleX3 ∧ z ![1, 1, 0] = runningExampleX1 ∆ runningExampleX2 ∧
      z ![1, 0, 1] = runningExampleX1 ∆ runningExampleX3 ∧
      z ![0, 1, 1] = runningExampleX2 ∆ runningExampleX3 ∧
      z ![1, 1, 1] = (runningExampleX1 ∆ runningExampleX2) ∆ runningExampleX3 := by
  intro z; obtain ⟨h0, h1, h2⟩ := image_ofBoolRing_runningBasisX
  have h0l (s : Set (Fin 9 → ZMod 2)) : ∅ ∆ s = s := bot_symmDiff s
  have h0r (s : Set (Fin 9 → ZMod 2)) : s ∆ ∅ = s := symmDiff_bot s
  simp [z, zeroSumCoord_eq_sum, Fin.sum_univ_three, Set.image_symmDiff Subtype.val_injective,
    h0, h1, h2, symmDiff_assoc, h0l, h0r]
private lemma image_zeroSumCoord_eq_finset (c : Fin 3 → ZMod 2) (J : Finset (Fin 10 ⊕ Fin 3))
    (hJ : (Finset.univ.filter fun p : Fin 10 ⊕ Fin 3 ↦
      dotProduct (supportVennCoord runningSupport p) c = 1) = J) :
    Subtype.val ''
        ofBoolRing (zeroSumCoord runningBasisX c : AsBoolRing (Set ↥runningExampleSet)) =
      Sum.elim runningExampleA runningExampleW '' (↑J : Set _) := by
  rw [image_ofBoolRing_zeroSumCoord_runningBasisX, hJ]
/-- Explicit rosters of all four non-basis symmetric differences of `X_1, X_2, X_3`. -/
theorem runningExample_symmDiff_sets :
    runningExampleX1 ∆ runningExampleX2 =
        {runningExampleW 0, runningExampleW 1, runningExampleA 0, runningExampleA 1,
          runningExampleA 2, runningExampleA 7, runningExampleA 8, runningExampleA 9} ∧
      runningExampleX1 ∆ runningExampleX3 =
        {runningExampleW 0, runningExampleW 2, runningExampleA 0, runningExampleA 1,
          runningExampleA 4, runningExampleA 5, runningExampleA 6, runningExampleA 7} ∧
      runningExampleX2 ∆ runningExampleX3 =
        {runningExampleW 1, runningExampleW 2, runningExampleA 2, runningExampleA 4,
          runningExampleA 5, runningExampleA 6, runningExampleA 8, runningExampleA 9} ∧
      (runningExampleX1 ∆ runningExampleX2) ∆ runningExampleX3 =
        {runningExampleW 0, runningExampleW 1, runningExampleW 2, runningExampleA 0,
          runningExampleA 1, runningExampleA 3, runningExampleA 8, runningExampleA 9} := by
  have htab := image_ofBoolRing_zeroSumCoord_runningBasisX_table; dsimp only at htab
  refine ⟨htab.2.2.2.2.1.symm.trans ?_, htab.2.2.2.2.2.1.symm.trans ?_,
    htab.2.2.2.2.2.2.1.symm.trans ?_, htab.2.2.2.2.2.2.2.symm.trans ?_⟩
  · simpa using image_zeroSumCoord_eq_finset ![1, 1, 0]
      {.inr 0, .inr 1, .inl 0, .inl 1, .inl 2, .inl 7, .inl 8, .inl 9} (by decide)
  · simpa using image_zeroSumCoord_eq_finset ![1, 0, 1]
      {.inr 0, .inr 2, .inl 0, .inl 1, .inl 4, .inl 5, .inl 6, .inl 7} (by decide)
  · simpa using image_zeroSumCoord_eq_finset ![0, 1, 1]
      {.inr 1, .inr 2, .inl 2, .inl 4, .inl 5, .inl 6, .inl 8, .inl 9} (by decide)
  · simpa using image_zeroSumCoord_eq_finset ![1, 1, 1]
      {.inr 0, .inr 1, .inr 2, .inl 0, .inl 1, .inl 3, .inl 8, .inl 9} (by decide)
/-- `runningExampleX1 ∆ runningExampleX2 ≠ runningExampleX3`. -/
theorem runningExampleX1_symmDiff_runningExampleX2_ne_runningExampleX3 :
    runningExampleX1 ∆ runningExampleX2 ≠ runningExampleX3 := by
  intro heq
  rw [← image_ofBoolRing_zeroSumCoord_runningBasisX_table.2.2.2.2.1,
    ← image_ofBoolRing_zeroSumCoord_runningBasisX_table.2.2.2.1] at heq
  exact zero_ne_one (congr_fun ((zeroSumCoord runningBasisX).injective <| Subtype.ext <|
    ofBoolRing.injective <| (Set.image_injective.mpr Subtype.val_injective) heq) 2)
/-- Under `sumsetMap`, `{runningExampleDepEquiv i | c i = 1}` maps to
`zeroSumCoord runningBasisX c`. -/
theorem sumsetMap_runningExample_eq_zeroSumCoord (c : Fin 3 → ZMod 2) :
    sumsetMap isAffineBasis_runningExampleBasis
        (toBoolRing (runningExampleDepEquiv '' {i : Fin 3 | c i = 1})) =
      zeroSumCoord runningBasisX c := by
  let F : Finset (Fin 3) := Finset.univ.filter fun i ↦ c i = 1
  have himg : runningExampleDepEquiv '' {i : Fin 3 | c i = 1} =
      (↑(F.map runningExampleDepEquiv.toEmbedding) : Set _) := by ext w; simp [F]
  rw [himg, sumsetMap_finset, Finset.sum_map, zeroSumCoord_eq_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [runningBasisX_def, dependentZeroSumFinBasis_apply, Function.Embedding.coeFn_mk]
  match c i with | 0 => simp | 1 => simp
private lemma sumsetMap_eq_zeroSumCoord_of_mem {s : Set ↥(runningExampleSet \ runningExampleBasis)}
    {c : Fin 3 → ZMod 2} (hs : ∀ k : Fin 3, runningExampleDepEquiv k ∈ s ↔ c k = 1) :
    Subtype.val '' ofBoolRing (sumsetMap isAffineBasis_runningExampleBasis (toBoolRing s) :
        AsBoolRing (Set ↥runningExampleSet)) =
      Subtype.val '' ofBoolRing (zeroSumCoord runningBasisX c :
        AsBoolRing (Set ↥runningExampleSet)) := by
  have h : s = runningExampleDepEquiv '' {k : Fin 3 | c k = 1} := by
    ext u; obtain ⟨k, rfl⟩ := runningExampleDepEquiv.surjective u; simp [hs k]
  rw [h, sumsetMap_runningExample_eq_zeroSumCoord]
/-- Explicit values of `sumsetMap` on all eight subsets of `{w_1, w_2, w_3}`. -/
theorem image_ofBoolRing_sumsetMap_runningExample :
    let φ := fun s : Set ↥(runningExampleSet \ runningExampleBasis) ↦ Subtype.val '' ofBoolRing
      (sumsetMap isAffineBasis_runningExampleBasis (toBoolRing s) :
        AsBoolRing (Set ↥runningExampleSet))
    let w := runningExampleDepEquiv
    φ ∅ = ∅ ∧ φ {w 0} = runningExampleX1 ∧ φ {w 1} = runningExampleX2 ∧
      φ {w 2} = runningExampleX3 ∧ φ {w 0, w 1} = runningExampleX1 ∆ runningExampleX2 ∧
      φ {w 0, w 2} = runningExampleX1 ∆ runningExampleX3 ∧
      φ {w 1, w 2} = runningExampleX2 ∆ runningExampleX3 ∧
      φ {w 0, w 1, w 2} = (runningExampleX1 ∆ runningExampleX2) ∆ runningExampleX3 := by
  intro φ w; dsimp only [φ, w]
  have htab := image_ofBoolRing_zeroSumCoord_runningBasisX_table; dsimp only at htab
  exact ⟨(sumsetMap_eq_zeroSumCoord_of_mem fun k ↦ by fin_cases k <;> simp).trans htab.1,
    (sumsetMap_eq_zeroSumCoord_of_mem fun k ↦ by fin_cases k <;> simp).trans htab.2.1,
    (sumsetMap_eq_zeroSumCoord_of_mem fun k ↦ by fin_cases k <;> simp).trans htab.2.2.1,
    (sumsetMap_eq_zeroSumCoord_of_mem fun k ↦ by fin_cases k <;> simp).trans htab.2.2.2.1,
    (sumsetMap_eq_zeroSumCoord_of_mem fun k ↦ by fin_cases k <;> simp).trans htab.2.2.2.2.1,
    (sumsetMap_eq_zeroSumCoord_of_mem fun k ↦ by fin_cases k <;> simp).trans htab.2.2.2.2.2.1,
    (sumsetMap_eq_zeroSumCoord_of_mem fun k ↦ by fin_cases k <;> simp).trans htab.2.2.2.2.2.2.1,
    (sumsetMap_eq_zeroSumCoord_of_mem fun k ↦ by fin_cases k <;> simp).trans htab.2.2.2.2.2.2.2⟩
private lemma image_vennCoord_eq_finset (c : Fin 3 → ZMod 2) (J : Finset (Fin 10 ⊕ Fin 3))
    (hJ : (Finset.univ.filter fun p : Fin 10 ⊕ Fin 3 ↦ supportVennCoord runningSupport p = c) = J) :
    Subtype.val '' (vennCoord runningBasisX c).carrier =
      Sum.elim runningExampleA runningExampleW '' (↑J : Set _) := by
  rw [image_carrier_vennCoord_runningBasisX, hJ]
/-- Carrier of `vennCoord runningBasisX ![1, 1, 1]`, equal to `{a_4}`. -/
@[simp] theorem image_carrier_vennCoord_runningBasisX_111 :
    Subtype.val '' (vennCoord runningBasisX ![1, 1, 1]).carrier = {runningExampleA 3} := by
  simpa using image_vennCoord_eq_finset ![1, 1, 1] {.inl 3} (by decide)
/-- Evaluation of `(vennCoord runningBasisX c).carrier` across all eight bitstrings in
$\mathbb{F}_2^3$. -/
theorem image_carrier_vennCoord_runningBasisX_table :
    let v := fun c : Fin 3 → ZMod 2 ↦ Subtype.val '' (vennCoord runningBasisX c).carrier
    v ![0, 0, 0] = ∅ ∧ v ![1, 0, 0] = {runningExampleW 0, runningExampleA 0, runningExampleA 1} ∧
      v ![0, 1, 0] = {runningExampleW 1, runningExampleA 8, runningExampleA 9} ∧
      v ![0, 0, 1] = {runningExampleW 2} ∧
      v ![1, 1, 0] = {runningExampleA 4, runningExampleA 5, runningExampleA 6} ∧
      v ![1, 0, 1] = {runningExampleA 2} ∧ v ![0, 1, 1] = {runningExampleA 7} ∧
      v ![1, 1, 1] = {runningExampleA 3} := by
  intro v; dsimp only [v]
  exact ⟨by simpa using image_vennCoord_eq_finset ![0, 0, 0] ∅ (by decide),
    by simpa using image_vennCoord_eq_finset ![1, 0, 0] {.inr 0, .inl 0, .inl 1} (by decide),
    by simpa using image_vennCoord_eq_finset ![0, 1, 0] {.inr 1, .inl 8, .inl 9} (by decide),
    by simpa using image_vennCoord_eq_finset ![0, 0, 1] {.inr 2} (by decide),
    by simpa using image_vennCoord_eq_finset ![1, 1, 0] {.inl 4, .inl 5, .inl 6} (by decide),
    by simpa using image_vennCoord_eq_finset ![1, 0, 1] {.inl 2} (by decide),
    by simpa using image_vennCoord_eq_finset ![0, 1, 1] {.inl 7} (by decide),
    image_carrier_vennCoord_runningBasisX_111⟩
/-- Cardinalities `(vennCoord runningBasisX c).ncard` across all eight bitstrings. -/
theorem ncard_vennCoord_runningBasisX_table :
    let n := fun c : Fin 3 → ZMod 2 ↦ (vennCoord runningBasisX c).ncard
    n ![0, 0, 0] = 0 ∧ n ![1, 0, 0] = 3 ∧ n ![0, 1, 0] = 3 ∧ n ![0, 0, 1] = 1 ∧
      n ![1, 1, 0] = 3 ∧ n ![1, 0, 1] = 1 ∧ n ![0, 1, 1] = 1 ∧ n ![1, 1, 1] = 1 := by
  intro n; dsimp only [n]; simp only [ncard_vennCoord_runningBasisX_eq_filter]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
/-- Solutions in $\mathbb{F}_2^3$ to `dotProduct ![1, 0, 1] b = 1`. -/
theorem dotProduct_101_eq_one_iff (b : Fin 3 → ZMod 2) :
    dotProduct ![1, 0, 1] b = 1 ↔
      b ∈ ({![1, 0, 0], ![1, 1, 0], ![0, 0, 1], ![0, 1, 1]} : Set (Fin 3 → ZMod 2)) := by
  have hfin : (Finset.univ.filter fun x : Fin 3 → ZMod 2 ↦ dotProduct ![1, 0, 1] x = 1) =
      {![1, 0, 0], ![1, 1, 0], ![0, 0, 1], ![0, 1, 1]} := by decide
  simpa [Finset.mem_filter] using Finset.ext_iff.mp hfin b
/-- Every `zeroSumCoord runningBasisX a` is the union of `(vennCoord runningBasisX b).carrier`
over `{b | dotProduct a b = 1}`. -/
theorem ofBoolRing_zeroSumCoord_runningBasisX_eq_biUnion (a : Fin 3 → ZMod 2) :
    ofBoolRing (zeroSumCoord runningBasisX a : AsBoolRing (Set ↥runningExampleSet)) =
      ⋃ b ∈ {b : Fin 3 → ZMod 2 | dotProduct a b = 1}, (vennCoord runningBasisX b).carrier := by
  rw [VennRegion.ofBoolRing_eq_biUnion_carrier]; ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun ⟨R, hR, hx⟩ ↦ ⟨(vennCoord runningBasisX).symm R, ?_, ?_⟩,
    fun ⟨b, hb, hx⟩ ↦ ⟨vennCoord runningBasisX b, ?_, hx⟩⟩
  · rw [dotProduct_comm, ← toDual_vennCoord_zeroSumCoord runningBasisX,
      LinearEquiv.apply_symm_apply, hR]
  · rwa [LinearEquiv.apply_symm_apply]
  · rwa [toDual_vennCoord_zeroSumCoord, dotProduct_comm]
/-- Decomposition of `zeroSumCoord runningBasisX ![1, 0, 1]` as the union of four Venn regions. -/
theorem ofBoolRing_zeroSumCoord_runningBasisX_101_eq_union :
    ofBoolRing (zeroSumCoord runningBasisX ![1, 0, 1] : AsBoolRing (Set ↥runningExampleSet)) =
      (vennCoord runningBasisX ![1, 0, 0]).carrier ∪
        (vennCoord runningBasisX ![1, 1, 0]).carrier ∪
        (vennCoord runningBasisX ![0, 0, 1]).carrier ∪
        (vennCoord runningBasisX ![0, 1, 1]).carrier := by
  rw [ofBoolRing_zeroSumCoord_runningBasisX_eq_biUnion]; ext x
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, dotProduct_101_eq_one_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_union]; aesop
/-- `(vennCoord runningBasisX ![1, 0, 1]).carrier` as the intersection of four `zeroSumCoord`s. -/
theorem carrier_vennCoord_runningBasisX_101_eq_inter :
    (vennCoord runningBasisX ![1, 0, 1]).carrier =
      ofBoolRing (zeroSumCoord runningBasisX ![1, 0, 0] : AsBoolRing (Set ↥runningExampleSet)) ∩
        ofBoolRing (zeroSumCoord runningBasisX ![1, 1, 0] : AsBoolRing (Set ↥runningExampleSet)) ∩
        ofBoolRing (zeroSumCoord runningBasisX ![0, 0, 1] : AsBoolRing (Set ↥runningExampleSet)) ∩
        ofBoolRing (zeroSumCoord runningBasisX ![0, 1, 1] :
          AsBoolRing (Set ↥runningExampleSet)) := by
  apply Set.image_injective.mpr Subtype.val_injective
  have hinjSum := sumElim_injective injective_runningExampleW disjoint_runningExampleBasis_range_w
  simp only [Set.image_inter Subtype.val_injective, image_carrier_vennCoord_runningBasisX,
    image_ofBoolRing_zeroSumCoord_runningBasisX, ← Set.image_inter hinjSum, ← Finset.coe_inter]
  congr 2
end RunningBasisX

section RunningBasisY
/-- Change-of-basis matrix $M$ from `runningBasisX` to `runningBasisY`. -/
def runningChangeMatrix : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![![0, 1, 1], ![1, 1, 0], ![1, 1, 1]]
/-- Definitional equality for `runningChangeMatrix`. -/
theorem runningChangeMatrix_def :
    runningChangeMatrix = Matrix.of ![![0, 1, 1], ![1, 1, 0], ![1, 1, 1]] := by rfl
/-- Inverse change-of-basis matrix $M^{-1}$ from `runningBasisY` to `runningBasisX`. -/
def runningChangeMatrixInv : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 0, 1], ![1, 1, 1], ![0, 1, 1]]
/-- Definitional equality for `runningChangeMatrixInv`. -/
theorem runningChangeMatrixInv_def :
    runningChangeMatrixInv = Matrix.of ![![1, 0, 1], ![1, 1, 1], ![0, 1, 1]] := by rfl
/-- Venn coordinate transformation matrix $(M^T)^{-1}$ from `runningBasisX` to `runningBasisY`. -/
def runningVennTransformMatrix : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 1, 1]]
/-- Definitional equality for `runningVennTransformMatrix`. -/
theorem runningVennTransformMatrix_def :
    runningVennTransformMatrix = Matrix.of ![![1, 1, 0], ![0, 1, 1], ![1, 1, 1]] := by rfl
/-- Right-inverse identity `runningChangeMatrix * runningChangeMatrixInv = 1`. -/
@[simp] theorem runningChangeMatrix_mul_inv :
    runningChangeMatrix * runningChangeMatrixInv = 1 := by decide
/-- Left-inverse identity `runningChangeMatrixInv * runningChangeMatrix = 1`. -/
@[simp] theorem runningChangeMatrixInv_mul_self :
    runningChangeMatrixInv * runningChangeMatrix = 1 := by decide
/-- Explicit inverse of `runningChangeMatrix`. -/
@[simp] theorem inv_runningChangeMatrix : runningChangeMatrix⁻¹ = runningChangeMatrixInv :=
  Matrix.inv_eq_right_inv runningChangeMatrix_mul_inv
/-- `(runningChangeMatrix.transpose)⁻¹` equals `runningVennTransformMatrix`. -/
@[simp] theorem transpose_inv_runningChangeMatrix :
    (runningChangeMatrix.transpose)⁻¹ = runningVennTransformMatrix := by
  exact Matrix.inv_eq_right_inv (by decide)
/-- Linear automorphism of `Fin 3 → ZMod 2` given by `runningChangeMatrixInv.mulVec`. -/
def runningChangeLinearEquiv : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toLinearMap := runningChangeMatrixInv.mulVecLin
  invFun := runningChangeMatrix.mulVec
  left_inv v := by simp [Matrix.mulVec_mulVec, runningChangeMatrix_mul_inv]
  right_inv v := by simp [Matrix.mulVec_mulVec, runningChangeMatrixInv_mul_self]
/-- Second ordered $\mathbb{F}_2$-basis $\mathscr{Y} = (X_1 + X_2, X_2 + X_3, X_1 + X_2 + X_3)$ of
`evenZeroSumSubmodule runningExampleSet`. -/
noncomputable def runningBasisY :
    Module.Basis (Fin 3) (ZMod 2) (evenZeroSumSubmodule runningExampleSet) :=
  (Pi.basisFun (ZMod 2) (Fin 3)).map
    (runningChangeLinearEquiv.trans (zeroSumCoord runningBasisX))
/-- Definitional equality for `runningBasisY`. -/
theorem runningBasisY_def : runningBasisY = (Pi.basisFun (ZMod 2) (Fin 3)).map
    (runningChangeLinearEquiv.trans (zeroSumCoord runningBasisX)) := by rfl
/-- Expressions of `runningBasisY 0, 1, 2` in terms of `runningBasisX`. -/
theorem runningBasisY_values :
    runningBasisY 0 = runningBasisX 0 + runningBasisX 1 ∧
      runningBasisY 1 = runningBasisX 1 + runningBasisX 2 ∧
      runningBasisY 2 = runningBasisX 0 + runningBasisX 1 + runningBasisX 2 := by
  have heq : ∀ i : Fin 3, runningBasisY i =
      zeroSumCoord runningBasisX (runningChangeMatrixInv.mulVec (Pi.single i 1)) := fun i ↦ by
    rw [runningBasisY_def, Module.Basis.map_apply, LinearEquiv.trans_apply, Pi.basisFun_apply]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [heq, show runningChangeMatrixInv.mulVec (Pi.single 0 1) = ![1, 1, 0] by decide,
      zeroSumCoord_eq_sum, Fin.sum_univ_three]; simp
  · rw [heq, show runningChangeMatrixInv.mulVec (Pi.single 1 1) = ![0, 1, 1] by decide,
      zeroSumCoord_eq_sum, Fin.sum_univ_three]; simp
  · rw [heq, show runningChangeMatrixInv.mulVec (Pi.single 2 1) = ![1, 1, 1] by decide,
      zeroSumCoord_eq_sum, Fin.sum_univ_three]; simp [add_assoc]
private lemma zeroSumCoord_runningBasisX_eq_mulVec (v : Fin 3 → ZMod 2) :
    zeroSumCoord runningBasisX v = zeroSumCoord runningBasisY (runningChangeMatrix.mulVec v) := by
  have hY : ∀ w : Fin 3 → ZMod 2, zeroSumCoord runningBasisY w =
      zeroSumCoord runningBasisX (runningChangeMatrixInv.mulVec w) := fun w ↦ by
    rw [zeroSumCoord_eq_sum]
    change ∑ i, w i • runningBasisY i =
      (runningChangeLinearEquiv.trans (zeroSumCoord runningBasisX)) w
    conv_rhs => rw [← (Pi.basisFun (ZMod 2) (Fin 3)).sum_repr w]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, Pi.basisFun_repr, runningBasisY_def, Module.Basis.map_apply]
  rw [hY, Matrix.mulVec_mulVec, runningChangeMatrixInv_mul_self, Matrix.one_mulVec]
/-- Venn coordinates transform between `runningBasisX` and `runningBasisY` via `(M^T)⁻¹`. -/
theorem vennCoord_runningBasisX_eq_runningBasisY (a : Fin 3 → ZMod 2) :
    vennCoord runningBasisX a = vennCoord runningBasisY (runningVennTransformMatrix.mulVec a) := by
  rw [← transpose_inv_runningChangeMatrix]
  exact vennCoord_eq_vennCoord_transpose_inv_mulVec runningBasisX runningBasisY
    runningChangeMatrix zeroSumCoord_runningBasisX_eq_mulVec a
/-- `vennCoord runningBasisX ![1, 1, 1]` equals `vennCoord runningBasisY ![0, 0, 1]`. -/
theorem vennCoord_runningBasisX_111_eq_runningBasisY_001 :
    vennCoord runningBasisX ![1, 1, 1] = vennCoord runningBasisY ![0, 0, 1] := by
  rw [vennCoord_runningBasisX_eq_runningBasisY]; congr 1; decide
/-- Neither `vennCoord runningBasisX ![0, 0, 1]` nor `vennCoord runningBasisY ![1, 1, 1]` has
carrier `{runningExampleA 3}`. -/
theorem carrier_vennCoord_runningBasisX_001_and_runningBasisY_111_ne_a4 :
    Subtype.val '' (vennCoord runningBasisX ![0, 0, 1]).carrier ≠ {runningExampleA 3} ∧
      Subtype.val '' (vennCoord runningBasisY ![1, 1, 1]).carrier ≠ {runningExampleA 3} := by
  have huniq : ∀ R : VennRegion (evenZeroSumSubmodule runningExampleSet),
      Subtype.val '' R.carrier = {runningExampleA 3} →
        R = vennCoord runningBasisX ![1, 1, 1] := fun R hR ↦ by
    obtain ⟨x, hxR, hx⟩ := hR.symm ▸ Set.mem_singleton (runningExampleA 3)
    obtain ⟨y, hyX, hy⟩ :=
      image_carrier_vennCoord_runningBasisX_111.symm ▸ Set.mem_singleton (runningExampleA 3)
    have hxy : x = y := Subtype.val_injective (hx.trans hy.symm)
    exact (VennRegion.mem_carrier_iff.mp hxR).symm.trans
      (hxy ▸ VennRegion.mem_carrier_iff.mp hyX)
  refine ⟨fun hX ↦ (by decide : (![0, 0, 1] : Fin 3 → ZMod 2) ≠ ![1, 1, 1])
    ((vennCoord runningBasisX).injective (huniq _ hX)), fun hY ↦ ?_⟩
  exact (by decide : (![1, 1, 1] : Fin 3 → ZMod 2) ≠ ![0, 0, 1])
    ((vennCoord runningBasisY).injective
      ((huniq _ hY).trans vennCoord_runningBasisX_111_eq_runningBasisY_001))
/-- All eight explicit Venn coordinate correspondences between `runningBasisX` and
`runningBasisY`. -/
theorem vennCoord_runningBasisX_pairs :
    vennCoord runningBasisX ![0, 0, 0] = vennCoord runningBasisY ![0, 0, 0] ∧
      vennCoord runningBasisX ![1, 0, 0] = vennCoord runningBasisY ![1, 0, 1] ∧
      vennCoord runningBasisX ![0, 1, 0] = vennCoord runningBasisY ![1, 1, 1] ∧
      vennCoord runningBasisX ![0, 0, 1] = vennCoord runningBasisY ![0, 1, 1] ∧
      vennCoord runningBasisX ![1, 1, 0] = vennCoord runningBasisY ![0, 1, 0] ∧
      vennCoord runningBasisX ![1, 0, 1] = vennCoord runningBasisY ![1, 1, 0] ∧
      vennCoord runningBasisX ![0, 1, 1] = vennCoord runningBasisY ![1, 0, 0] ∧
      vennCoord runningBasisX ![1, 1, 1] = vennCoord runningBasisY ![0, 0, 1] := by
  simp only [vennCoord_runningBasisX_eq_runningBasisY]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (congr 1; decide)
end RunningBasisY

section VennCountExample
/-- First 13-element subset $S_1 = B \sqcup D_1 \subseteq \mathbb{F}_2^9$ (`runningExampleSet`). -/
@[expose] def vennCountExampleS1 : Set (Fin 9 → ZMod 2) := runningExampleSet
/-- Definitional equality for `vennCountExampleS1`. -/
theorem vennCountExampleS1_def : vennCountExampleS1 = runningExampleSet := by rfl
private def vennCountSupport2 : Fin 3 → Finset (Fin 10)
  | 0 => {0, 1, 2, 6, 7, 8, 9} | 1 => {2, 3, 4, 5, 6, 8, 9} | 2 => {0, 1, 3, 6, 7, 8, 9}
/-- Dependent vectors $x_1, x_2, x_3 \in \mathbb{F}_2^9$ defining $D_2$ for `vennCountExampleS2`. -/
def vennCountExampleX : Fin 3 → (Fin 9 → ZMod 2)
  | 0 => ∑ i ∈ ({0, 1, 2, 6, 7, 8, 9} : Finset (Fin 10)), runningExampleA i
  | 1 => ∑ i ∈ ({2, 3, 4, 5, 6, 8, 9} : Finset (Fin 10)), runningExampleA i
  | 2 => ∑ i ∈ ({0, 1, 3, 6, 7, 8, 9} : Finset (Fin 10)), runningExampleA i
/-- Second 13-element subset $S_2 = B \cup \{x_1, x_2, x_3\} \subseteq \mathbb{F}_2^9$. -/
def vennCountExampleS2 : Set (Fin 9 → ZMod 2) :=
  runningExampleBasis ∪ Set.range vennCountExampleX
/-- Definitional equality for `vennCountExampleS2`. -/
theorem vennCountExampleS2_def :
    vennCountExampleS2 = runningExampleBasis ∪ Set.range vennCountExampleX := by rfl
private def vennCountSupport3 : Fin 3 → Finset (Fin 10)
  | 0 => {0, 1, 2, 3, 4} | 1 => {3, 4, 7, 8, 9} | 2 => {2, 3, 5, 6, 7}
/-- Dependent vectors $y_1, y_2, y_3 \in \mathbb{F}_2^9$ defining $D_3$ for `vennCountExampleS3`. -/
def vennCountExampleY : Fin 3 → (Fin 9 → ZMod 2)
  | 0 => ∑ i ∈ ({0, 1, 2, 3, 4} : Finset (Fin 10)), runningExampleA i
  | 1 => ∑ i ∈ ({3, 4, 7, 8, 9} : Finset (Fin 10)), runningExampleA i
  | 2 => ∑ i ∈ ({2, 3, 5, 6, 7} : Finset (Fin 10)), runningExampleA i
/-- Third 13-element subset $S_3 = B \cup \{y_1, y_2, y_3\} \subseteq \mathbb{F}_2^9$. -/
def vennCountExampleS3 : Set (Fin 9 → ZMod 2) :=
  runningExampleBasis ∪ Set.range vennCountExampleY
/-- Definitional equality for `vennCountExampleS3`. -/
theorem vennCountExampleS3_def :
    vennCountExampleS3 = runningExampleBasis ∪ Set.range vennCountExampleY := by rfl
private lemma injective_vennCountExampleX : Function.Injective vennCountExampleX :=
  fun _ _ heq ↦ (by decide : ∀ k₁ k₂ : Fin 3,
    (∀ j : Fin 9, vennCountExampleX k₁ j = vennCountExampleX k₂ j) → k₁ = k₂) _ _ (congr_fun heq)
private lemma injective_vennCountExampleY : Function.Injective vennCountExampleY :=
  fun _ _ heq ↦ (by decide : ∀ k₁ k₂ : Fin 3,
    (∀ j : Fin 9, vennCountExampleY k₁ j = vennCountExampleY k₂ j) → k₁ = k₂) _ _ (congr_fun heq)
private lemma odd_vennCountSupport2 (k : Fin 3) : Odd (vennCountSupport2 k).card := by
  fin_cases k <;> decide
private lemma sum_vennCountSupport2 (k : Fin 3) :
    ∑ j ∈ vennCountSupport2 k, runningExampleA j = vennCountExampleX k := by fin_cases k <;> rfl
private lemma odd_vennCountSupport3 (k : Fin 3) : Odd (vennCountSupport3 k).card := by
  fin_cases k <;> decide
private lemma sum_vennCountSupport3 (k : Fin 3) :
    ∑ j ∈ vennCountSupport3 k, runningExampleA j = vennCountExampleY k := by fin_cases k <;> rfl
private lemma disjoint_dep2 : Disjoint runningExampleBasis (Set.range vennCountExampleX) :=
  disjoint_runningExampleBasis_range (fun k ↦ by fin_cases k <;> decide)
private lemma disjoint_dep3 : Disjoint runningExampleBasis (Set.range vennCountExampleY) :=
  disjoint_runningExampleBasis_range (fun k ↦ by fin_cases k <;> decide)
/-- `runningExampleBasis` is an affine basis of `vennCountExampleS2` over `ZMod 2`. -/
theorem isAffineBasis_vennCountExampleS2 :
    IsAffineBasis (ZMod 2) runningExampleBasis vennCountExampleS2 := by
  rw [vennCountExampleS2_def]
  exact isAffineBasis_of_runningExampleBasis_subset Set.subset_union_left
/-- `runningExampleBasis` is an affine basis of `vennCountExampleS3` over `ZMod 2`. -/
theorem isAffineBasis_vennCountExampleS3 :
    IsAffineBasis (ZMod 2) runningExampleBasis vennCountExampleS3 := by
  rw [vennCountExampleS3_def]
  exact isAffineBasis_of_runningExampleBasis_subset Set.subset_union_left
/-- Enumeration `Fin 3 ≃ ↥(vennCountExampleS2 \ runningExampleBasis)` via `vennCountExampleX`. -/
noncomputable def vennCountDep2Equiv : Fin 3 ≃ ↥(vennCountExampleS2 \ runningExampleBasis) :=
  Equiv.ofBijective
    (fun k ↦ ⟨vennCountExampleX k, by exact dep_mem_sdiff disjoint_dep2 vennCountExampleS2_def k⟩)
    (by exact dep_bijective injective_vennCountExampleX vennCountExampleS2_def _)
/-- Coercion of `vennCountDep2Equiv k` to `Fin 9 → ZMod 2`. -/
@[simp, grind =] theorem coe_vennCountDep2Equiv (k : Fin 3) :
    ((vennCountDep2Equiv k : ↥(vennCountExampleS2 \ runningExampleBasis)) : Fin 9 → ZMod 2) =
      vennCountExampleX k := by rw [vennCountDep2Equiv, Equiv.ofBijective_apply]
/-- Enumeration `Fin 3 ≃ ↥(vennCountExampleS3 \ runningExampleBasis)` via `vennCountExampleY`. -/
noncomputable def vennCountDep3Equiv : Fin 3 ≃ ↥(vennCountExampleS3 \ runningExampleBasis) :=
  Equiv.ofBijective
    (fun k ↦ ⟨vennCountExampleY k, by exact dep_mem_sdiff disjoint_dep3 vennCountExampleS3_def k⟩)
    (by exact dep_bijective injective_vennCountExampleY vennCountExampleS3_def _)
/-- Coercion of `vennCountDep3Equiv k` to `Fin 9 → ZMod 2`. -/
@[simp, grind =] theorem coe_vennCountDep3Equiv (k : Fin 3) :
    ((vennCountDep3Equiv k : ↥(vennCountExampleS3 \ runningExampleBasis)) : Fin 9 → ZMod 2) =
      vennCountExampleY k := by rw [vennCountDep3Equiv, Equiv.ofBijective_apply]
/-- Ordered $\mathbb{F}_2$-basis of `evenZeroSumSubmodule vennCountExampleS1` induced by $D_1$. -/
noncomputable def vennCountBasis1 :
    Module.Basis (Fin 3) (ZMod 2) (evenZeroSumSubmodule vennCountExampleS1) := runningBasisX
/-- Definitional equality for `vennCountBasis1`. -/
theorem vennCountBasis1_def : vennCountBasis1 = runningBasisX := by rfl
/-- Ordered $\mathbb{F}_2$-basis of `evenZeroSumSubmodule vennCountExampleS2` induced by $D_2$. -/
noncomputable def vennCountBasis2 :
    Module.Basis (Fin 3) (ZMod 2) (evenZeroSumSubmodule vennCountExampleS2) :=
  dependentZeroSumFinBasis isAffineBasis_vennCountExampleS2 vennCountDep2Equiv
/-- Definitional equality for `vennCountBasis2`. -/
theorem vennCountBasis2_def : vennCountBasis2 =
    dependentZeroSumFinBasis isAffineBasis_vennCountExampleS2 vennCountDep2Equiv := by rfl
/-- Ordered $\mathbb{F}_2$-basis of `evenZeroSumSubmodule vennCountExampleS3` induced by $D_3$. -/
noncomputable def vennCountBasis3 :
    Module.Basis (Fin 3) (ZMod 2) (evenZeroSumSubmodule vennCountExampleS3) :=
  dependentZeroSumFinBasis isAffineBasis_vennCountExampleS3 vennCountDep3Equiv
/-- Definitional equality for `vennCountBasis3`. -/
theorem vennCountBasis3_def : vennCountBasis3 =
    dependentZeroSumFinBasis isAffineBasis_vennCountExampleS3 vennCountDep3Equiv := by rfl
private lemma ncard_vennCoord_vennCountBasis1_eq_filter (c : Fin 3 → ZMod 2) :
    (vennCoord vennCountBasis1 c).ncard =
      (Finset.univ.filter fun p : Fin 10 ⊕ Fin 3 ↦ supportVennCoord runningSupport p = c).card :=
  ncard_vennCoord_runningBasisX_eq_filter c
private lemma ncard_vennCoord_vennCountBasis2_eq_filter (c : Fin 3 → ZMod 2) :
    (vennCoord vennCountBasis2 c).ncard =
      (Finset.univ.filter fun p : Fin 10 ⊕ Fin 3 ↦
        supportVennCoord vennCountSupport2 p = c).card :=
  vennCountBasis2_def ▸ ncard_vennCoord_eq_card_filter (hB := isAffineBasis_vennCountExampleS2)
    ⟨injective_vennCountExampleX, disjoint_dep2, vennCountExampleS2_def, coe_vennCountDep2Equiv,
      odd_vennCountSupport2, sum_vennCountSupport2⟩ c
private lemma ncard_vennCoord_vennCountBasis3_eq_filter (c : Fin 3 → ZMod 2) :
    (vennCoord vennCountBasis3 c).ncard =
      (Finset.univ.filter fun p : Fin 10 ⊕ Fin 3 ↦
        supportVennCoord vennCountSupport3 p = c).card :=
  vennCountBasis3_def ▸ ncard_vennCoord_eq_card_filter (hB := isAffineBasis_vennCountExampleS3)
    ⟨injective_vennCountExampleY, disjoint_dep3, vennCountExampleS3_def, coe_vennCountDep3Equiv,
      odd_vennCountSupport3, sum_vennCountSupport3⟩ c
/-- Cardinality table of `vennCoord` across all eight bitstrings for $S_1, S_2, S_3$. -/
theorem vennCountExample_ncard_table :
    let t := fun a : Fin 3 → ZMod 2 ↦
      ((vennCoord vennCountBasis1 a).ncard, (vennCoord vennCountBasis2 a).ncard,
        (vennCoord vennCountBasis3 a).ncard)
    t ![0, 0, 0] = (0, 0, 0) ∧ t ![1, 0, 0] = (3, 1, 3) ∧ t ![0, 1, 0] = (3, 3, 3) ∧
      t ![0, 0, 1] = (1, 1, 3) ∧ t ![1, 1, 0] = (3, 1, 1) ∧ t ![1, 0, 1] = (1, 3, 1) ∧
      t ![0, 1, 1] = (1, 1, 1) ∧ t ![1, 1, 1] = (1, 3, 1) := by
  intro t; dsimp only [t]
  simp only [ncard_vennCoord_vennCountBasis1_eq_filter, ncard_vennCoord_vennCountBasis2_eq_filter,
    ncard_vennCoord_vennCountBasis3_eq_filter]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
/-- `vennCountExampleS1` has Venn cardinality multiset `[0, 1, 1, 1, 1, 3, 3, 3]`. -/
theorem vennCardMultiset_vennCountExampleS1 :
    vennCardMultiset (evenZeroSumSubmodule vennCountExampleS1) =
      ([0, 1, 1, 1, 1, 3, 3, 3] : Multiset ℕ) := by
  rw [vennCardMultiset_eq_map_vennCoord vennCountBasis1]
  simp only [ncard_vennCoord_vennCountBasis1_eq_filter]; decide
/-- `vennCountExampleS2` has Venn cardinality multiset `[0, 1, 1, 1, 1, 3, 3, 3]`. -/
theorem vennCardMultiset_vennCountExampleS2 :
    vennCardMultiset (evenZeroSumSubmodule vennCountExampleS2) =
      ([0, 1, 1, 1, 1, 3, 3, 3] : Multiset ℕ) := by
  rw [vennCardMultiset_eq_map_vennCoord vennCountBasis2]
  simp only [ncard_vennCoord_vennCountBasis2_eq_filter]; decide
/-- `vennCountExampleS3` has Venn cardinality multiset `[0, 1, 1, 1, 1, 3, 3, 3]`. -/
theorem vennCardMultiset_vennCountExampleS3 :
    vennCardMultiset (evenZeroSumSubmodule vennCountExampleS3) =
      ([0, 1, 1, 1, 1, 3, 3, 3] : Multiset ℕ) := by
  rw [vennCardMultiset_eq_map_vennCoord vennCountBasis3]
  simp only [ncard_vennCoord_vennCountBasis3_eq_filter]; decide
/-- Invertible $3 \times 3$ matrix aligning Venn region cardinalities of $S_1$ and $S_2$. -/
def vennCountEquivMatrix : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]]
/-- Definitional equality for `vennCountEquivMatrix`. -/
theorem vennCountEquivMatrix_def :
    vennCountEquivMatrix = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![1, 0, 1]] := by rfl
/-- Involution identity `vennCountEquivMatrix * vennCountEquivMatrix = 1`. -/
@[simp] theorem vennCountEquivMatrix_mul_self :
    vennCountEquivMatrix * vennCountEquivMatrix = 1 := by decide
/-- Multiplication by `vennCountEquivMatrix` preserves Venn region cardinalities from $S_1$ to
$S_2$. -/
theorem ncard_vennCoord_vennCountBasis1_eq_mulVec (a : Fin 3 → ZMod 2) :
    (vennCoord vennCountBasis1 a).ncard =
      (vennCoord vennCountBasis2 (vennCountEquivMatrix.mulVec a)).ncard := by
  rw [ncard_vennCoord_vennCountBasis1_eq_filter, ncard_vennCoord_vennCountBasis2_eq_filter]
  revert a; decide
/-- `vennCountExampleS1` and `vennCountExampleS2` are affinely equivalent over `ZMod 2`. -/
theorem affinelyEquivalent_vennCountExampleS1_vennCountExampleS2 :
    AffinelyEquivalent (ZMod 2) vennCountExampleS1 vennCountExampleS2 := by
  rw [affinelyEquivalent_iff_exists_linearEquiv_vennCoord_ncard vennCountBasis1 vennCountBasis2]
  refine ⟨{
    toLinearMap := vennCountEquivMatrix.mulVecLin
    invFun := vennCountEquivMatrix.mulVec
    left_inv := fun v ↦ by simp [Matrix.mulVec_mulVec, vennCountEquivMatrix_mul_self]
    right_inv := fun v ↦ by simp [Matrix.mulVec_mulVec, vennCountEquivMatrix_mul_self] },
    fun a ↦ (ncard_vennCoord_vennCountBasis1_eq_mulVec a).symm⟩
/-- `vennCountExampleS1` and `vennCountExampleS3` are not affinely equivalent over `ZMod 2`. -/
theorem not_affinelyEquivalent_vennCountExampleS1_vennCountExampleS3 :
    ¬ AffinelyEquivalent (ZMod 2) vennCountExampleS1 vennCountExampleS3 := by
  rw [affinelyEquivalent_iff_exists_linearEquiv_vennCoord_ncard vennCountBasis1 vennCountBasis3]
  rintro ⟨e, he⟩
  have h100 := (he ![1, 0, 0]).trans (congrArg Prod.fst vennCountExample_ncard_table.2.1)
  have h010 := (he ![0, 1, 0]).trans (congrArg Prod.fst vennCountExample_ncard_table.2.2.1)
  have h110 := (he ![1, 1, 0]).trans (congrArg Prod.fst vennCountExample_ncard_table.2.2.2.2.1)
  have hadd : e ![1, 0, 0] + e ![0, 1, 0] = e ![1, 1, 0] := by rw [← map_add]; congr 1; decide
  have hne : e ![1, 0, 0] ≠ e ![0, 1, 0] := fun h ↦
    (by decide : (![1, 0, 0] : Fin 3 → ZMod 2) ≠ ![0, 1, 0]) (e.injective h)
  rw [← hadd] at h110
  rw [ncard_vennCoord_vennCountBasis3_eq_filter] at h100 h010 h110
  exact (by decide : ∀ u v : Fin 3 → ZMod 2, u ≠ v →
    (Finset.univ.filter fun p ↦ supportVennCoord vennCountSupport3 p = u).card = 3 →
    (Finset.univ.filter fun p ↦ supportVennCoord vennCountSupport3 p = v).card = 3 →
    (Finset.univ.filter fun p ↦ supportVennCoord vennCountSupport3 p = u + v).card ≠ 3)
      (e ![1, 0, 0]) (e ![0, 1, 0]) hne h100 h010 h110
/-- `vennCountExampleS2` and `vennCountExampleS3` are not affinely equivalent over `ZMod 2`. -/
theorem not_affinelyEquivalent_vennCountExampleS2_vennCountExampleS3 :
    ¬ AffinelyEquivalent (ZMod 2) vennCountExampleS2 vennCountExampleS3 :=
  fun h23 ↦ not_affinelyEquivalent_vennCountExampleS1_vennCountExampleS3
    (affinelyEquivalent_vennCountExampleS1_vennCountExampleS2.trans h23)
end VennCountExample

end Papers.arxiv_2509_00556

end
