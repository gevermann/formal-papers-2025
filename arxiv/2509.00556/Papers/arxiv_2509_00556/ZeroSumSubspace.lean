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

public import Papers.arxiv_2509_00556.AffineZeroSum
public import Papers.arxiv_2509_00556.VennMaps

/-!
# The Subspace of Even Zero-Sum Subsets and Affine Equivalence via Venn Regions

Formalizes the $\mathbb{F}_2$-linear subspace $E(S) \le \mathcal{P}(S)$ of even zero-sum subsets of
$S \subseteq \mathbb{F}_2^n$, the sumset map $\varphi : \mathcal{P}(D) \to E(S)$ and basis
$\{X_w : w \in D\}$ induced by an affine basis $B$ of $S$ ($D = S \setminus B$), Venn coordinate
formulas on $B \sqcup D$, $\dim_{\mathbb{F}_2} E(S) = |S| - (\dim(S) + 1)$, characterizations of
affine equivalence via $(E(S), E(T))$-isomorphisms and cardinality-preserving $\mathbb{F}_2$-linear
bijections $\mathrm{Venn}(S, E(S)) \to \mathrm{Venn}(T, E(T))$, and the Venn cap criterion.

## Main declarations
* `IsEvenZeroSumSet.symmDiff`, `evenZeroSumSubmodule`,
  `image_ofBoolRing_evenZeroSumSubmodule`, `ncard_ofBoolRing_mem_evenZeroSumSubmodule`.
* `basisOddSupport`, `dependentZeroSumSet`, `sumsetMap`, `diff_inter_sumsetMap`,
  `sumsetMap_union_of_disjoint`, `sumsetLinearEquiv`, `sumsetMap_bijective_and_linear`.
* `dependentZeroSumBasis`, `dependentZeroSumFinBasis`, `vennRegionOf_dependent_eq_vennCoord_single`,
  `vennCoord_symm_vennRegionOf_basis`, `finrank_evenZeroSumSubmodule_eq_sub`,
  `finrank_evenZeroSumSubmodule`, `dependentZeroSumSet_linearIndependent_span_finrank`.
* `affinelyEquivalent_iff_exists_isSubspaceIso_evenZeroSumSubmodule`,
  `affinelyEquivalent_iff_exists_isCardPreserving_vennLinearEquiv`,
  `affinelyEquivalent_iff_exists_cardPreserving_vennLinearEquiv`,
  `affinelyEquivalent_iff_exists_linearEquiv_vennCoord_ncard`,
  `AffinelyEquivalent.vennCardMultiset_eq`, `AffinelyEquivalent.ncard_isolatedPoints_eq`.
* `ncard_ofBoolRing_eq_sum_vennRegion_ncard`, `ncard_ofBoolRing_zeroSumCoord_eq_sum_vennCoord`,
  `even_sum_vennCoord_ncard_of_dotProduct_eq_one`, `isQuadCap_iff_forall_ne_zero_six_le_ncard`,
  `isQuadCap_iff_forall_ne_zero_six_le_sum_vennCoord`.

## Source correspondence
Section 5 and Venn cap criterion of `arXiv:2509.00556v1`:
* `\label{prop:even-is-subspace}`: `IsEvenZeroSumSet.symmDiff`, `evenZeroSumSubmodule`.
* `\label{def:dependent-to-zero-sums}`: `basisOddSupport`, `dependentZeroSumSet`, `sumsetMap`.
* `\label{lem:generating}`: `diff_inter_sumsetMap`, `sumsetMap_union_of_disjoint`,
  `sumsetLinearEquiv`, `sumsetMap_bijective_and_linear`.
* `\label{prop:zero-sum-basis}`: `dependentZeroSumBasis`, `dependentZeroSumFinBasis`,
  `vennRegionOf_dependent_eq_vennCoord_single`, `vennCoord_symm_vennRegionOf_basis`,
  `finrank_evenZeroSumSubmodule`, `dependentZeroSumSet_linearIndependent_span_finrank`.
* `\label{key_thm}`: `affinelyEquivalent_iff_exists_isSubspaceIso_evenZeroSumSubmodule`.
* `\label{real_big_theorem}`: `affinelyEquivalent_iff_exists_cardPreserving_vennLinearEquiv`,
  `affinelyEquivalent_iff_exists_isCardPreserving_vennLinearEquiv`,
  `affinelyEquivalent_iff_exists_linearEquiv_vennCoord_ncard`,
  `AffinelyEquivalent.vennCardMultiset_eq`, `AffinelyEquivalent.ncard_isolatedPoints_eq`.
* `\label{diff2-cap-lem}` (Venn hyperplane-sum criterion):
  `ncard_ofBoolRing_eq_sum_vennRegion_ncard`, `isQuadCap_iff_forall_ne_zero_six_le_ncard`,
  `isQuadCap_iff_forall_ne_zero_six_le_sum_vennCoord`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2509_00556

open scoped BigOperators symmDiff Affine Papers.arxiv_2509_00556

private lemma zmod_two_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
  rw [← one_smul (ZMod 2) x, ← add_smul, h11, zero_smul]
private lemma zmod_two_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 :=
  match c with | 0 => Or.inl rfl | 1 => Or.inr rfl
private lemma module_finite_of_finite {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Finite M] : Module.Finite (ZMod 2) M := by
  cases nonempty_fintype M; exact ⟨⟨Finset.univ, by rw [Finset.coe_univ, Submodule.span_univ]⟩⟩

/-! ### Even Zero-Sum Subsets as an $\mathbb{F}_2$-Subspace of $\mathcal{P}(S)$ -/

section EvenZeroSumSubmodule
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Over `ZMod 2`, the symmetric difference `X ∆ Y` of two even zero-sum subsets of `V` is an even
zero-sum subset of `V`. -/
theorem IsEvenZeroSumSet.symmDiff {X Y : Set V} (hX : IsEvenZeroSumSet X)
    (hY : IsEvenZeroSumSet Y) : IsEvenZeroSumSet (X ∆ Y) := by
  rw [isEvenZeroSumSet_iff] at hX hY ⊢
  rcases hX with ⟨hXf, hXev, hXs⟩; rcases hY with ⟨hYf, hYev, hYs⟩
  let A : Set V := X \ Y; let B : Set V := Y \ X; let C : Set V := X ∩ Y
  have hAf : A.Finite := hXf.sdiff; have hBf : B.Finite := hYf.sdiff
  have hCf : C.Finite := hXf.inter_of_left Y
  have hAB : Disjoint A B := disjoint_sdiff_sdiff
  have hAC : Disjoint A C := Set.disjoint_left.mpr fun _ hxA hxC ↦ hxA.2 hxC.2
  have hBC : Disjoint B C := Set.disjoint_left.mpr fun _ hxB hxC ↦ hxB.2 hxC.1
  have hXeq : A ∪ C = X := Set.sdiff_union_inter X Y
  have hYeq : B ∪ C = Y := by
    rw [show C = Y ∩ X from Set.inter_comm X Y]; exact Set.sdiff_union_inter Y X
  have hsym : X ∆ Y = A ∪ B := Set.symmDiff_def X Y
  refine ⟨hsym ▸ hAf.union hBf, ?_, ?_⟩
  · have hcX : X.ncard = A.ncard + C.ncard := by rw [← hXeq, Set.ncard_union_eq hAC hAf hCf]
    have hcY : Y.ncard = B.ncard + C.ncard := by rw [← hYeq, Set.ncard_union_eq hBC hBf hCf]
    rw [hsym, Set.ncard_union_eq hAB hAf hBf]
    obtain ⟨m₁, hm₁⟩ := hXev; obtain ⟨m₂, hm₂⟩ := hYev; exact ⟨m₁ + m₂ - C.ncard, by omega⟩
  · rw [hsym, finsum_mem_union hAB hAf hBf]
    calc (∑ᶠ x ∈ A, x) + (∑ᶠ x ∈ B, x)
        = (∑ᶠ x ∈ A, x) + (∑ᶠ x ∈ B, x) + ((∑ᶠ x ∈ C, x) + (∑ᶠ x ∈ C, x)) := by
          rw [zmod_two_add_self, add_zero]
      _ = ((∑ᶠ x ∈ A, x) + (∑ᶠ x ∈ C, x)) + ((∑ᶠ x ∈ B, x) + (∑ᶠ x ∈ C, x)) := by abel
      _ = (∑ᶠ x ∈ X, x) + (∑ᶠ x ∈ Y, x) := by
          rw [← finsum_mem_union hAC hAf hCf, hXeq, ← finsum_mem_union hBC hBf hCf, hYeq]
      _ = 0 := by rw [hXs, hYs, add_zero]
/-- The $\mathbb{F}_2$-linear subspace $E(S) \le \mathcal{P}(S)$ of even zero-sum subsets of
`S ⊆ V`, modeled inside `AsBoolRing (Set ↥S)`. -/
def evenZeroSumSubmodule (S : Set V) : Submodule (ZMod 2) (AsBoolRing (Set ↥S)) where
  carrier := {a : AsBoolRing (Set ↥S) | IsEvenZeroSumSet (Subtype.val '' ofBoolRing a)}
  zero_mem' := by
    change IsEvenZeroSumSet (Subtype.val '' ofBoolRing (0 : AsBoolRing (Set ↥S)))
    rw [ofBoolRing_zero, Set.bot_eq_empty, Set.image_empty]; exact isEvenZeroSumSet_empty
  add_mem' {a b} ha hb := by
    change IsEvenZeroSumSet (Subtype.val '' ofBoolRing (a + b))
    rw [ofBoolRing_add, Set.image_symmDiff Subtype.val_injective]; exact ha.symmDiff hb
  smul_mem' c {a} ha := by
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul]
      change IsEvenZeroSumSet (Subtype.val '' ofBoolRing (0 : AsBoolRing (Set ↥S)))
      rw [ofBoolRing_zero, Set.bot_eq_empty, Set.image_empty]; exact isEvenZeroSumSet_empty
    · rw [one_smul]; exact ha
/-- Definitional equality for the carrier of `evenZeroSumSubmodule`. -/
theorem evenZeroSumSubmodule_def (S : Set V) :
    (evenZeroSumSubmodule S : Set (AsBoolRing (Set ↥S))) =
      {a : AsBoolRing (Set ↥S) | IsEvenZeroSumSet (Subtype.val '' ofBoolRing a)} := rfl
/-- Membership characterization for `evenZeroSumSubmodule`. -/
@[simp, grind =] theorem mem_evenZeroSumSubmodule_iff {S : Set V} {a : AsBoolRing (Set ↥S)} :
    a ∈ evenZeroSumSubmodule S ↔ IsEvenZeroSumSet (Subtype.val '' ofBoolRing a) := Iff.rfl
/-- Finite-dimensionality of `evenZeroSumSubmodule S` over `ZMod 2` when `S` is finite. -/
scoped instance instModuleFiniteEvenZeroSumSubmodule (S : Set V) [Finite ↥S] :
    Module.Finite (ZMod 2) (evenZeroSumSubmodule S) := module_finite_of_finite
/-- Pushing `evenZeroSumSubmodule S` forward to `Set V` along `Subtype.val` recovers
`evenZeroSumSets S`. -/
theorem image_ofBoolRing_evenZeroSumSubmodule (S : Set V) :
    (Set.image Subtype.val) ''
      (ofBoolRing '' (evenZeroSumSubmodule S : Set (AsBoolRing (Set ↥S)))) =
      evenZeroSumSets S := by
  ext X
  simp only [Set.mem_image, SetLike.mem_coe, mem_evenZeroSumSubmodule_iff, mem_evenZeroSumSets_iff]
  refine ⟨?_, fun ⟨hXS, hXev⟩ ↦ ?_⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨(Set.image_subset_range _ _).trans_eq Subtype.range_coe, ha⟩
  · have himg : Subtype.val '' (Subtype.val ⁻¹' X : Set ↥S) = X :=
      Subtype.image_preimage_coe S X |>.trans (Set.inter_eq_self_of_subset_right hXS)
    exact ⟨Subtype.val ⁻¹' X, ⟨toBoolRing (Subtype.val ⁻¹' X),
      by rw [ofBoolRing_toBoolRing, himg]; exact hXev, rfl⟩, himg⟩
/-- Every element `X : evenZeroSumSubmodule S` has underlying subset of even cardinality. -/
theorem even_ncard_ofBoolRing_evenZeroSumSubmodule {S : Set V} (X : evenZeroSumSubmodule S) :
    Even (ofBoolRing (X : AsBoolRing (Set ↥S))).ncard :=
  Set.ncard_image_of_injective (ofBoolRing (X : AsBoolRing (Set ↥S))) Subtype.val_injective ▸
    (isEvenZeroSumSet_iff.mp X.2).2.1
/-- Every nonzero element `X : evenZeroSumSubmodule S` has even cardinality at least `4`. -/
theorem ncard_ofBoolRing_mem_evenZeroSumSubmodule {S : Set V} {X : evenZeroSumSubmodule S}
    (hX : X ≠ 0) : Even (ofBoolRing (X : AsBoolRing (Set ↥S))).ncard ∧
      4 ≤ (ofBoolRing (X : AsBoolRing (Set ↥S))).ncard := by
  refine ⟨even_ncard_ofBoolRing_evenZeroSumSubmodule X, ?_⟩
  have hne := (ne_zero_iff_ofBoolRing_nonempty X).mp hX
  rw [← Set.ncard_image_of_injective (ofBoolRing (X : AsBoolRing (Set ↥S))) Subtype.val_injective]
  exact four_le_ncard_of_nonempty_isEvenZeroSumSet X.2 (hne.image Subtype.val)
end EvenZeroSumSubmodule

/-! ### Fundamental Even Zero-Sum Sets $X_w$ and the Sumset Map $\varphi$ -/
section DependentZeroSumSet
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {B S : Set V}
/-- Every element `x ∈ S` admits a unique expression as the sum of an odd-cardinality `Finset` in
any affine basis `B` of `S` over `ZMod 2`. -/
theorem IsAffineBasis.existsUnique_odd_sum (hB : IsAffineBasis (ZMod 2) B S) {x : V}
    (hx : x ∈ S) : ∃! T : Finset V, (↑T : Set V) ⊆ B ∧ Odd T.card ∧ ∑ b ∈ T, b = x :=
  affineIndependent_existsUnique_odd_sum_of_mem_affineSpan hB.affineIndependent
    (hB.affineSpan_eq.symm ▸ mem_affineSpan (ZMod 2) hx)
/-- The unique odd-cardinality `Finset` of elements of an affine basis `B` of `S` over `ZMod 2`
whose sum equals a dependent element `w : ↥(S \ B)`. -/
noncomputable def basisOddSupport (hB : IsAffineBasis (ZMod 2) B S) (w : ↥(S \ B)) :
    Finset V := (hB.existsUnique_odd_sum w.2.1).exists.choose
/-- `basisOddSupport hB w` is contained in the affine basis `B`. -/
theorem basisOddSupport_subset (hB : IsAffineBasis (ZMod 2) B S) (w : ↥(S \ B)) :
    (↑(basisOddSupport hB w) : Set V) ⊆ B := (hB.existsUnique_odd_sum w.2.1).exists.choose_spec.1
/-- `basisOddSupport hB w` has odd cardinality. -/
theorem odd_card_basisOddSupport (hB : IsAffineBasis (ZMod 2) B S) (w : ↥(S \ B)) :
    Odd (basisOddSupport hB w).card := (hB.existsUnique_odd_sum w.2.1).exists.choose_spec.2.1
/-- The elements of `basisOddSupport hB w` sum to `(w : V)`. -/
@[simp] theorem sum_basisOddSupport (hB : IsAffineBasis (ZMod 2) B S) (w : ↥(S \ B)) :
    ∑ b ∈ basisOddSupport hB w, b = (w : V) :=
  (hB.existsUnique_odd_sum w.2.1).exists.choose_spec.2.2
/-- Uniqueness of `basisOddSupport hB w`: any odd-cardinality `Finset` in `B` summing to `(w : V)`
coincides with `basisOddSupport hB w`. -/
theorem basisOddSupport_eq_of_odd_sum (hB : IsAffineBasis (ZMod 2) B S) (w : ↥(S \ B))
    {T : Finset V} (hTB : (↑T : Set V) ⊆ B) (hodd : Odd T.card) (hsum : ∑ b ∈ T, b = (w : V)) :
    basisOddSupport hB w = T :=
  ((hB.existsUnique_odd_sum w.2.1).unique ⟨hTB, hodd, hsum⟩
    (hB.existsUnique_odd_sum w.2.1).exists.choose_spec).symm
/-- A dependent element `w : ↥(S \ B)` never belongs to `basisOddSupport hB w`. -/
theorem notMem_basisOddSupport (hB : IsAffineBasis (ZMod 2) B S) (w : ↥(S \ B)) :
    (w : V) ∉ basisOddSupport hB w := fun hw ↦ w.2.2 (basisOddSupport_subset hB w hw)
private lemma insert_basisOddSupport_subset (hB : IsAffineBasis (ZMod 2) B S) (w : ↥(S \ B)) :
    insert (w : V) (↑(basisOddSupport hB w) : Set V) ⊆ S :=
  Set.insert_subset w.2.1 ((basisOddSupport_subset hB w).trans hB.subset)
private lemma isEvenZeroSumSet_insert_basisOddSupport (hB : IsAffineBasis (ZMod 2) B S)
    (w : ↥(S \ B)) : IsEvenZeroSumSet (insert (w : V) (↑(basisOddSupport hB w) : Set V)) := by
  classical
  let F : Finset V := insert (w : V) (basisOddSupport hB w)
  have hF : (↑F : Set V) = insert (w : V) (↑(basisOddSupport hB w) : Set V) :=
    Finset.coe_insert (w : V) (basisOddSupport hB w)
  have hwF : (w : V) ∉ basisOddSupport hB w := notMem_basisOddSupport hB w
  rw [← hF, isEvenZeroSumSet_iff, Set.ncard_coe_finset, finsum_mem_coe_finset]
  exact ⟨F.finite_toSet, Finset.card_insert_of_notMem hwF ▸
    (odd_card_basisOddSupport hB w).add_odd odd_one,
    by rw [Finset.sum_insert hwF, sum_basisOddSupport, zmod_two_add_self]⟩

/-- The fundamental even zero-sum subset $X_w = \{w\} \cup \mathrm{basisOddSupport}(w) \in E(S)$
associated to a dependent element `w : ↥(S \ B)` with respect to an affine basis `B` of `S`. -/
noncomputable def dependentZeroSumSet (hB : IsAffineBasis (ZMod 2) B S) (w : ↥(S \ B)) :
    evenZeroSumSubmodule S :=
  ⟨toBoolRing (Subtype.val ⁻¹' insert (w : V) (↑(basisOddSupport hB w) : Set V)), by
    rw [mem_evenZeroSumSubmodule_iff, ofBoolRing_toBoolRing, Subtype.image_preimage_coe,
      Set.inter_eq_self_of_subset_right (insert_basisOddSupport_subset hB w)]
    exact isEvenZeroSumSet_insert_basisOddSupport hB w⟩
/-- Definitional coercion of `dependentZeroSumSet hB w` to `AsBoolRing (Set ↥S)`. -/
theorem dependentZeroSumSet_def (hB : IsAffineBasis (ZMod 2) B S) (w : ↥(S \ B)) :
    (dependentZeroSumSet hB w : AsBoolRing (Set ↥S)) =
      toBoolRing (Subtype.val ⁻¹' insert (w : V) (↑(basisOddSupport hB w) : Set V)) := rfl
/-- Underlying subset of `↥S` represented by `dependentZeroSumSet hB w`. -/
theorem ofBoolRing_dependentZeroSumSet (hB : IsAffineBasis (ZMod 2) B S) (w : ↥(S \ B)) :
    ofBoolRing (dependentZeroSumSet hB w : AsBoolRing (Set ↥S)) =
      Subtype.val ⁻¹' insert (w : V) (↑(basisOddSupport hB w) : Set V) := rfl
/-- Membership of `x : ↥S` in `ofBoolRing (dependentZeroSumSet hB w)`. -/
@[grind =] theorem mem_ofBoolRing_dependentZeroSumSet_iff (hB : IsAffineBasis (ZMod 2) B S)
    (w : ↥(S \ B)) (x : ↥S) : x ∈ ofBoolRing (dependentZeroSumSet hB w : AsBoolRing (Set ↥S)) ↔
      (x : V) = w ∨ (x : V) ∈ basisOddSupport hB w := by
  rw [ofBoolRing_dependentZeroSumSet, Set.mem_preimage, Set.mem_insert_iff, Finset.mem_coe]
/-- Pushing `dependentZeroSumSet hB w` forward to `Set V` yields
`insert (w : V) (basisOddSupport hB w)`. -/
@[simp] theorem image_ofBoolRing_dependentZeroSumSet (hB : IsAffineBasis (ZMod 2) B S)
    (w : ↥(S \ B)) :
    Subtype.val '' ofBoolRing (dependentZeroSumSet hB w : AsBoolRing (Set ↥S)) =
      insert (w : V) (↑(basisOddSupport hB w) : Set V) := by
  rw [ofBoolRing_dependentZeroSumSet, Subtype.image_preimage_coe,
    Set.inter_eq_self_of_subset_right (insert_basisOddSupport_subset hB w)]
/-- A dependent element `u : ↥(S \ B)` belongs to `dependentZeroSumSet hB w` iff `u = w`. -/
@[simp] theorem diff_mem_ofBoolRing_dependentZeroSumSet_iff (hB : IsAffineBasis (ZMod 2) B S)
    (u w : ↥(S \ B)) :
    (⟨u.1, u.2.1⟩ : ↥S) ∈ ofBoolRing (dependentZeroSumSet hB w : AsBoolRing (Set ↥S)) ↔ u = w := by
  rw [mem_ofBoolRing_dependentZeroSumSet_iff, Subtype.ext_iff]
  exact or_iff_left fun hu ↦ u.2.2 (basisOddSupport_subset hB w hu)
/-- A basis element `b ∈ B` belongs to `dependentZeroSumSet hB w` iff `b ∈ basisOddSupport hB w`. -/
@[simp] theorem basis_mem_ofBoolRing_dependentZeroSumSet_iff (hB : IsAffineBasis (ZMod 2) B S)
    {b : V} (hb : b ∈ B) (w : ↥(S \ B)) :
    (⟨b, hB.subset hb⟩ : ↥S) ∈ ofBoolRing (dependentZeroSumSet hB w : AsBoolRing (Set ↥S)) ↔
      b ∈ basisOddSupport hB w := by
  rw [mem_ofBoolRing_dependentZeroSumSet_iff]; exact or_iff_right fun hbw ↦ w.2.2 (hbw ▸ hb)
/-- Intersecting `dependentZeroSumSet hB w` with `S \ B` isolates the singleton `{(w : V)}`. -/
theorem diff_inter_dependentZeroSumSet (hB : IsAffineBasis (ZMod 2) B S) (w : ↥(S \ B)) :
    (S \ B) ∩ Subtype.val '' ofBoolRing (dependentZeroSumSet hB w : AsBoolRing (Set ↥S)) =
      {(w : V)} := by
  rw [image_ofBoolRing_dependentZeroSumSet]; ext x
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_insert_iff, Finset.mem_coe,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨⟨_, hxB⟩, hxw⟩ ↦ hxw.elim id fun h ↦
    False.elim (hxB (basisOddSupport_subset hB w h)), ?_⟩
  rintro rfl; exact ⟨w.2, Or.inl rfl⟩
/-- The sumset map $\varphi : \mathcal{P}(S \setminus B) \to E(S)$ induced by an affine basis `B`
of a finite subset `S ⊆ V`, sending `D'` to $\sum_{w \in D'} X_w$ in `evenZeroSumSubmodule S`. -/
noncomputable def sumsetMap [Finite ↥S] (hB : IsAffineBasis (ZMod 2) B S)
    (D' : AsBoolRing (Set ↥(S \ B))) : evenZeroSumSubmodule S :=
  let _ : Fintype ↥(S \ B) := (Set.toFinite S).sdiff.fintype
  ∑ w ∈ (Set.toFinite (ofBoolRing D')).toFinset, dependentZeroSumSet hB w
/-- Definitional equality for `sumsetMap`. -/
theorem sumsetMap_def [Finite ↥S] (hB : IsAffineBasis (ZMod 2) B S)
    (D' : AsBoolRing (Set ↥(S \ B))) : sumsetMap hB D' =
      (let _ : Fintype ↥(S \ B) := (Set.toFinite S).sdiff.fintype
       ∑ w ∈ (Set.toFinite (ofBoolRing D')).toFinset, dependentZeroSumSet hB w) := rfl
/-- Expression of `sumsetMap hB D'` as a `finsum` over `ofBoolRing D'`. -/
theorem sumsetMap_eq_finsum [Finite ↥S] (hB : IsAffineBasis (ZMod 2) B S)
    (D' : AsBoolRing (Set ↥(S \ B))) :
    sumsetMap hB D' = ∑ᶠ w ∈ ofBoolRing D', dependentZeroSumSet hB w := by
  let _ : Fintype ↥(S \ B) := (Set.toFinite S).sdiff.fintype
  rw [sumsetMap_def, ← finsum_mem_coe_finset, Set.Finite.coe_toFinset]
/-- `sumsetMap hB` maps `0` (`∅`) to `0`. -/
@[simp] theorem sumsetMap_zero [Finite ↥S] (hB : IsAffineBasis (ZMod 2) B S) :
    sumsetMap hB 0 = 0 := by
  rw [sumsetMap_eq_finsum, ofBoolRing_zero, Set.bot_eq_empty, finsum_mem_empty]
/-- `sumsetMap hB` maps a singleton `{w}` to `dependentZeroSumSet hB w`. -/
@[simp] theorem sumsetMap_singleton [Finite ↥S] (hB : IsAffineBasis (ZMod 2) B S)
    (w : ↥(S \ B)) : sumsetMap hB (toBoolRing {w}) = dependentZeroSumSet hB w := by
  rw [sumsetMap_eq_finsum, ofBoolRing_toBoolRing, finsum_mem_singleton]
/-- On a `Finset` `F` of dependent elements, `sumsetMap` agrees with the `Finset.sum` of
`dependentZeroSumSet hB w`. -/
theorem sumsetMap_finset [Finite ↥S] (hB : IsAffineBasis (ZMod 2) B S) (F : Finset ↥(S \ B)) :
    sumsetMap hB (toBoolRing (↑F : Set ↥(S \ B))) = ∑ w ∈ F, dependentZeroSumSet hB w := by
  rw [sumsetMap_eq_finsum, ofBoolRing_toBoolRing, finsum_mem_coe_finset]
end DependentZeroSumSet

/-! ### Generating Properties of the Sumset Map and $\mathcal{P}(D) \simeq_{\mathbb{F}_2} E(S)$ -/
section SumsetLinearEquiv
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {B S : Set V} [Finite ↥S]
/-- A dependent element `w : ↥(S \ B)` lies in `sumsetMap hB D'` if and only if `w` lies in `D'`. -/
@[simp] theorem diff_mem_ofBoolRing_sumsetMap_iff (hB : IsAffineBasis (ZMod 2) B S)
    (D' : AsBoolRing (Set ↥(S \ B))) (w : ↥(S \ B)) :
    (⟨w.1, w.2.1⟩ : ↥S) ∈ ofBoolRing (sumsetMap hB D' : AsBoolRing (Set ↥S)) ↔
      w ∈ ofBoolRing D' := by
  classical
  let _ : Fintype ↥(S \ B) := (Set.toFinite S).sdiff.fintype
  let F : Finset ↥(S \ B) := (Set.toFinite (ofBoolRing D')).toFinset
  have hDF : D' = toBoolRing (↑F : Set ↥(S \ B)) :=
    ofBoolRing.injective (by rw [ofBoolRing_toBoolRing, Set.Finite.coe_toFinset])
  rw [hDF, sumsetMap_finset, Submodule.coe_sum, mem_ofBoolRing_sum_iff_odd, ofBoolRing_toBoolRing,
    Finset.mem_coe]
  have hfilt :
      {u ∈ F | (⟨w.1, w.2.1⟩ : ↥S) ∈ ofBoolRing (dependentZeroSumSet hB u : AsBoolRing (Set ↥S))} =
        {u ∈ F | u = w} := by
    ext u; simp only [Finset.mem_filter, diff_mem_ofBoolRing_dependentZeroSumSet_iff, eq_comm]
  rw [hfilt]
  by_cases hw : w ∈ F
  · have heq : {u ∈ F | u = w} = {w} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hw, h⟩⟩
    rw [heq, Finset.card_singleton]; exact ⟨fun _ ↦ hw, fun _ ↦ odd_one⟩
  · have heq : {u ∈ F | u = w} = ∅ := by
      ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      rintro hu rfl; exact hw hu
    rw [heq, Finset.card_empty]
    exact ⟨fun h0 ↦ False.elim (Nat.not_odd_zero h0), fun h ↦ False.elim (hw h)⟩
/-- Intersecting `sumsetMap hB D'` with `S \ B` in `V` recovers `D'`. -/
@[simp] theorem diff_inter_sumsetMap (hB : IsAffineBasis (ZMod 2) B S)
    (D' : AsBoolRing (Set ↥(S \ B))) :
    (S \ B) ∩ Subtype.val '' ofBoolRing (sumsetMap hB D' : AsBoolRing (Set ↥S)) =
      Subtype.val '' ofBoolRing D' := by
  ext v; exact ⟨fun ⟨hv, x, hx, hxv⟩ ↦ hxv ▸
    ⟨⟨x.1, hxv.symm ▸ hv⟩, (diff_mem_ofBoolRing_sumsetMap_iff hB D' ⟨x.1, hxv.symm ▸ hv⟩).mp hx,
      rfl⟩,
    fun ⟨w, hw, hwv⟩ ↦ hwv ▸ ⟨w.2, ⟨w.1, w.2.1⟩,
      (diff_mem_ofBoolRing_sumsetMap_iff hB D' w).mpr hw, rfl⟩⟩
/-- On disjoint subsets `D₁, D₂ ⊆ ↥(S \ B)`, `sumsetMap hB` sends `D₁ ∪ D₂` to the sum (symmetric
difference) `sumsetMap hB D₁ + sumsetMap hB D₂`. -/
theorem sumsetMap_union_of_disjoint (hB : IsAffineBasis (ZMod 2) B S)
    {D₁ D₂ : Set ↥(S \ B)} (hdisj : Disjoint D₁ D₂) :
    sumsetMap hB (toBoolRing (D₁ ∪ D₂)) =
      sumsetMap hB (toBoolRing D₁) + sumsetMap hB (toBoolRing D₂) := by
  let _ : Fintype ↥(S \ B) := (Set.toFinite S).sdiff.fintype
  rw [sumsetMap_eq_finsum, sumsetMap_eq_finsum, sumsetMap_eq_finsum, ofBoolRing_toBoolRing,
    ofBoolRing_toBoolRing, ofBoolRing_toBoolRing,
    finsum_mem_union hdisj (Set.toFinite D₁) (Set.toFinite D₂)]
/-- `sumsetMap hB` preserves addition (symmetric difference) on `AsBoolRing (Set ↥(S \ B))`. -/
theorem sumsetMap_add (hB : IsAffineBasis (ZMod 2) B S) (A₁ A₂ : AsBoolRing (Set ↥(S \ B))) :
    sumsetMap hB (A₁ + A₂) = sumsetMap hB A₁ + sumsetMap hB A₂ := by
  let D₁ : Set ↥(S \ B) := ofBoolRing A₁; let D₂ : Set ↥(S \ B) := ofBoolRing A₂
  have hA₁ : A₁ = toBoolRing (D₁ \ D₂ ∪ (D₁ ∩ D₂)) :=
    ofBoolRing.injective (by rw [ofBoolRing_toBoolRing, Set.sdiff_union_inter])
  have hA₂ : A₂ = toBoolRing (D₂ \ D₁ ∪ (D₁ ∩ D₂)) := ofBoolRing.injective
    (by rw [ofBoolRing_toBoolRing, Set.inter_comm D₁ D₂, Set.sdiff_union_inter])
  have hA₁₂ : A₁ + A₂ = toBoolRing (D₁ \ D₂ ∪ D₂ \ D₁) :=
    ofBoolRing.injective (by rw [ofBoolRing_add, ofBoolRing_toBoolRing]; exact Set.symmDiff_def _ _)
  have hd₁ : Disjoint (D₁ \ D₂) (D₁ ∩ D₂) := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.2
  have hd₂ : Disjoint (D₂ \ D₁) (D₁ ∩ D₂) := Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2 hx₂.1
  conv_rhs => rw [hA₁, hA₂]
  rw [hA₁₂, sumsetMap_union_of_disjoint hB disjoint_sdiff_sdiff,
    sumsetMap_union_of_disjoint hB hd₁, sumsetMap_union_of_disjoint hB hd₂]
  set x₁ := sumsetMap hB (toBoolRing (D₁ \ D₂)); set x₂ := sumsetMap hB (toBoolRing (D₂ \ D₁))
  set x₃ := sumsetMap hB (toBoolRing (D₁ ∩ D₂))
  calc x₁ + x₂ = x₁ + x₂ + (x₃ + x₃) := by rw [zmod_two_add_self, add_zero]
    _ = (x₁ + x₃) + (x₂ + x₃) := by abel
/-- `sumsetMap hB` commutes with `ZMod 2`-scalar multiplication. -/
theorem sumsetMap_smul (hB : IsAffineBasis (ZMod 2) B S) (c : ZMod 2)
    (A : AsBoolRing (Set ↥(S \ B))) : sumsetMap hB (c • A) = c • sumsetMap hB A := by
  rcases zmod_two_eq_zero_or_one c with rfl | rfl
  · rw [zero_smul, zero_smul, sumsetMap_zero]
  · rw [one_smul, one_smul]
/-- Bundled $\mathbb{F}_2$-linear equivalence $\mathcal{P}(S \setminus B) \simeq_{\mathbb{F}_2}
E(S)$ induced by an affine basis `B` of a finite subset `S ⊆ V`. -/
noncomputable def sumsetLinearEquiv (hB : IsAffineBasis (ZMod 2) B S) :
    AsBoolRing (Set ↥(S \ B)) ≃ₗ[ZMod 2] evenZeroSumSubmodule S where
  toFun := sumsetMap hB
  map_add' := sumsetMap_add hB
  map_smul' := sumsetMap_smul hB
  invFun Z := toBoolRing {w : ↥(S \ B) | (⟨w.1, w.2.1⟩ : ↥S) ∈ ofBoolRing (Z : AsBoolRing (Set ↥S))}
  left_inv D' := by
    apply ofBoolRing.injective; ext w
    rw [ofBoolRing_toBoolRing, Set.mem_ofPred_eq, diff_mem_ofBoolRing_sumsetMap_iff]
  right_inv Z := by
    let D' : AsBoolRing (Set ↥(S \ B)) :=
      toBoolRing {w : ↥(S \ B) | (⟨w.1, w.2.1⟩ : ↥S) ∈ ofBoolRing (Z : AsBoolRing (Set ↥S))}
    change sumsetMap hB D' = Z
    let W : evenZeroSumSubmodule S := Z + sumsetMap hB D'
    have hWB : Subtype.val '' ofBoolRing (W : AsBoolRing (Set ↥S)) ⊆ B := by
      rintro _ ⟨x, hxW, rfl⟩; by_contra hxB
      let w : ↥(S \ B) := ⟨x.1, x.2, hxB⟩
      have hxw : x = ⟨w.1, w.2.1⟩ := rfl
      rw [Submodule.coe_add, ofBoolRing_add, Set.mem_symmDiff, hxw,
        diff_mem_ofBoolRing_sumsetMap_iff] at hxW
      have hwD : w ∈ ofBoolRing D' ↔
          (⟨w.1, w.2.1⟩ : ↥S) ∈ ofBoolRing (Z : AsBoolRing (Set ↥S)) := Iff.rfl
      rw [hwD] at hxW; exact hxW.elim (fun h ↦ h.2 h.1) (fun h ↦ h.2 h.1)
    have hWmem : Subtype.val '' ofBoolRing (W : AsBoolRing (Set ↥S)) ∈ evenZeroSumSets B :=
      ⟨hWB, W.2⟩
    rw [affineIndependent_iff_evenZeroSumSets_eq_singleton_empty.mp hB.affineIndependent,
      Set.mem_singleton_iff, Set.image_eq_empty] at hWmem
    have hW0 : W = 0 := Subtype.ext <| ofBoolRing.injective <| by
      rw [hWmem, Submodule.coe_zero, ofBoolRing_zero, Set.bot_eq_empty]
    calc sumsetMap hB D' = (Z + Z) + sumsetMap hB D' := by rw [zmod_two_add_self, zero_add]
      _ = Z + W := by rw [add_assoc]
      _ = Z := by rw [hW0, add_zero]
/-- Definitional equality between `sumsetLinearEquiv hB` and `sumsetMap hB`. -/
theorem sumsetLinearEquiv_def (hB : IsAffineBasis (ZMod 2) B S)
    (D' : AsBoolRing (Set ↥(S \ B))) : sumsetLinearEquiv hB D' = sumsetMap hB D' := rfl
/-- Evaluation of `sumsetLinearEquiv hB` as `sumsetMap hB`. -/
@[simp, grind =] theorem sumsetLinearEquiv_apply (hB : IsAffineBasis (ZMod 2) B S)
    (D' : AsBoolRing (Set ↥(S \ B))) : sumsetLinearEquiv hB D' = sumsetMap hB D' := rfl
/-- Inverse of `sumsetLinearEquiv hB`, intersecting `Z` with `S \ B`. -/
@[simp, grind =] theorem sumsetLinearEquiv_symm_apply (hB : IsAffineBasis (ZMod 2) B S)
    (Z : evenZeroSumSubmodule S) : (sumsetLinearEquiv hB).symm Z =
      toBoolRing {w : ↥(S \ B) | (⟨w.1, w.2.1⟩ : ↥S) ∈ ofBoolRing (Z : AsBoolRing (Set ↥S))} := rfl
/-- The sumset map `sumsetMap hB` is both bijective and `ZMod 2`-linear. -/
theorem sumsetMap_bijective_and_linear (hB : IsAffineBasis (ZMod 2) B S) :
    Function.Bijective (sumsetMap hB) ∧ IsLinearMap (ZMod 2) (sumsetMap hB) :=
  ⟨(sumsetLinearEquiv hB).bijective, ⟨sumsetMap_add hB, sumsetMap_smul hB⟩⟩
end SumsetLinearEquiv

/-! ### Fundamental Basis of $E(S)$, Venn Coordinates on $B \sqcup D$, and Dimension -/
section ZeroSumBasis
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {B S : Set V}
/-- The $\mathbb{F}_2$-basis $\{X_w : w \in S \setminus B\}$ of `evenZeroSumSubmodule S` induced by
an affine basis `B` of a finite subset `S ⊆ V`. -/
noncomputable def dependentZeroSumBasis [Finite ↥S] (hB : IsAffineBasis (ZMod 2) B S) :
    Module.Basis ↥(S \ B) (ZMod 2) (evenZeroSumSubmodule S) :=
  let _ : Fintype ↥(S \ B) := (Set.toFinite S).sdiff.fintype
  (BoolSet.singletonBasis ↥(S \ B)).map (sumsetLinearEquiv hB)
/-- Definitional equality for `dependentZeroSumBasis`. -/
theorem dependentZeroSumBasis_def [Finite ↥S] (hB : IsAffineBasis (ZMod 2) B S) :
    dependentZeroSumBasis hB = (let _ : Fintype ↥(S \ B) := (Set.toFinite S).sdiff.fintype
      (BoolSet.singletonBasis ↥(S \ B)).map (sumsetLinearEquiv hB)) := rfl
/-- Evaluation of `dependentZeroSumBasis hB` at `w : ↥(S \ B)`. -/
@[simp, grind =] theorem dependentZeroSumBasis_apply [Finite ↥S]
    (hB : IsAffineBasis (ZMod 2) B S) (w : ↥(S \ B)) :
    dependentZeroSumBasis hB w = dependentZeroSumSet hB w := by
  let _ : Fintype ↥(S \ B) := (Set.toFinite S).sdiff.fintype
  change (BoolSet.singletonBasis ↥(S \ B)).map (sumsetLinearEquiv hB) w = _
  rw [Module.Basis.map_apply, BoolSet.singletonBasis_apply, sumsetLinearEquiv_apply,
    sumsetMap_singleton]
/-- Ordered $\mathbb{F}_2$-basis of `evenZeroSumSubmodule S` indexed by `Fin r` via an enumeration
`e : Fin r ≃ ↥(S \ B)` of the dependent elements. -/
noncomputable def dependentZeroSumFinBasis [Finite ↥S] (hB : IsAffineBasis (ZMod 2) B S)
    {r : ℕ} (e : Fin r ≃ ↥(S \ B)) : Module.Basis (Fin r) (ZMod 2) (evenZeroSumSubmodule S) :=
  (dependentZeroSumBasis hB).reindex e.symm
/-- Definitional equality for `dependentZeroSumFinBasis`. -/
theorem dependentZeroSumFinBasis_def [Finite ↥S] (hB : IsAffineBasis (ZMod 2) B S) {r : ℕ}
    (e : Fin r ≃ ↥(S \ B)) :
    dependentZeroSumFinBasis hB e = (dependentZeroSumBasis hB).reindex e.symm := rfl
/-- Evaluation of `dependentZeroSumFinBasis hB e` at `i : Fin r`. -/
@[simp, grind =] theorem dependentZeroSumFinBasis_apply [Finite ↥S]
    (hB : IsAffineBasis (ZMod 2) B S) {r : ℕ} (e : Fin r ≃ ↥(S \ B)) (i : Fin r) :
    dependentZeroSumFinBasis hB e i = dependentZeroSumSet hB (e i) := by
  rw [dependentZeroSumFinBasis_def, Module.Basis.reindex_apply, Equiv.symm_symm,
    dependentZeroSumBasis_apply]
/-- With respect to `dependentZeroSumFinBasis hB e`, the `j`-th dependent element `e j` has Venn
coordinate vector `Pi.single j 1`. -/
@[simp] theorem vennCoord_symm_vennRegionOf_dependent [Finite ↥S]
    (hB : IsAffineBasis (ZMod 2) B S) {r : ℕ} (e : Fin r ≃ ↥(S \ B)) (j : Fin r) :
    (vennCoord (dependentZeroSumFinBasis hB e)).symm
      (vennRegionOf (evenZeroSumSubmodule S) ⟨(e j).1, (e j).2.1⟩) = Pi.single j 1 := by
  ext i; rw [vennCoord_symm_apply, dependentZeroSumFinBasis_apply]
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same, toDual_vennRegionOf_eq_one_iff,
      diff_mem_ofBoolRing_dependentZeroSumSet_iff]
  · rw [Pi.single_eq_of_ne hij, toDual_vennRegionOf_eq_zero_iff,
      diff_mem_ofBoolRing_dependentZeroSumSet_iff]
    exact fun heq ↦ hij (e.injective heq.symm)
/-- With respect to `dependentZeroSumFinBasis hB e`, the formal Venn region containing `e j` is
`vennCoord (dependentZeroSumFinBasis hB e) (Pi.single j 1)`. -/
theorem vennRegionOf_dependent_eq_vennCoord_single [Finite ↥S]
    (hB : IsAffineBasis (ZMod 2) B S) {r : ℕ} (e : Fin r ≃ ↥(S \ B)) (j : Fin r) :
    vennRegionOf (evenZeroSumSubmodule S) ⟨(e j).1, (e j).2.1⟩ =
      vennCoord (dependentZeroSumFinBasis hB e) (Pi.single j 1) := by
  apply (vennCoord (dependentZeroSumFinBasis hB e)).symm.injective
  rw [LinearEquiv.symm_apply_apply, vennCoord_symm_vennRegionOf_dependent]
/-- Pointwise evaluation of the Venn coordinates of an affine basis element `b ∈ B` with respect to
`dependentZeroSumFinBasis hB e`. -/
theorem vennCoord_symm_vennRegionOf_basis_apply [Finite ↥S]
    (hB : IsAffineBasis (ZMod 2) B S) {r : ℕ} (e : Fin r ≃ ↥(S \ B))
    {b : V} (hb : b ∈ B) (i : Fin r) [Decidable (b ∈ basisOddSupport hB (e i))] :
    (vennCoord (dependentZeroSumFinBasis hB e)).symm
      (vennRegionOf (evenZeroSumSubmodule S) ⟨b, hB.subset hb⟩) i =
      if b ∈ basisOddSupport hB (e i) then 1 else 0 := by
  rw [vennCoord_symm_apply, dependentZeroSumFinBasis_apply]; split_ifs with hmem
  · exact (toDual_vennRegionOf_eq_one_iff _ _ _).mpr
      ((basis_mem_ofBoolRing_dependentZeroSumSet_iff hB hb (e i)).mpr hmem)
  · exact (toDual_vennRegionOf_eq_zero_iff _ _ _).mpr
      (mt (basis_mem_ofBoolRing_dependentZeroSumSet_iff hB hb (e i)).mp hmem)
/-- With respect to `dependentZeroSumFinBasis hB e`, the Venn coordinate vector of an affine basis
element `b ∈ B` records whether `b ∈ basisOddSupport hB (e i)` in each coordinate `i : Fin r`. -/
theorem vennCoord_symm_vennRegionOf_basis [Finite ↥S]
    (hB : IsAffineBasis (ZMod 2) B S) {r : ℕ} (e : Fin r ≃ ↥(S \ B)) {b : V} (hb : b ∈ B) :
    (vennCoord (dependentZeroSumFinBasis hB e)).symm
      (vennRegionOf (evenZeroSumSubmodule S) ⟨b, hB.subset hb⟩) =
      fun i : Fin r ↦ by classical exact if b ∈ basisOddSupport hB (e i) then 1 else 0 := by
  ext i; classical exact vennCoord_symm_vennRegionOf_basis_apply hB e hb i
/-- Formal Venn region of an affine basis element `b ∈ B` expressed via `vennCoord` with respect to
`dependentZeroSumFinBasis hB e`. -/
theorem vennRegionOf_basis_eq_vennCoord [Finite ↥S]
    (hB : IsAffineBasis (ZMod 2) B S) {r : ℕ} (e : Fin r ≃ ↥(S \ B)) {b : V} (hb : b ∈ B) :
    vennRegionOf (evenZeroSumSubmodule S) ⟨b, hB.subset hb⟩ =
      vennCoord (dependentZeroSumFinBasis hB e)
        (fun i : Fin r ↦ by classical exact if b ∈ basisOddSupport hB (e i) then 1 else 0) := by
  apply (vennCoord (dependentZeroSumFinBasis hB e)).symm.injective
  rw [LinearEquiv.symm_apply_apply, vennCoord_symm_vennRegionOf_basis hB e hb]
/-- For any affine basis `B` of a finite subset `S ⊆ V` over `ZMod 2`,
`Module.finrank (ZMod 2) (evenZeroSumSubmodule S) = S.ncard - B.ncard`. -/
theorem finrank_evenZeroSumSubmodule_eq_sub [Finite ↥S] (hB : IsAffineBasis (ZMod 2) B S) :
    Module.finrank (ZMod 2) (evenZeroSumSubmodule S) = S.ncard - B.ncard := by
  have hSfin : S.Finite := Set.toFinite S
  have hadd := Set.ncard_sdiff_add_ncard_of_subset hB.subset hSfin
  have hfr : Module.finrank (ZMod 2) (evenZeroSumSubmodule S) = (S \ B).ncard := by
    let _ : Fintype ↥(S \ B) := hSfin.sdiff.fintype
    rw [← (sumsetLinearEquiv hB).finrank_eq, BoolSet.finrank_set_eq_natCard, Nat.card_coe_set_eq]
  omega
end ZeroSumBasis

section ZeroSumDimensionFin
variable {n : ℕ}
/-- Every nonempty subset `S ⊆ Fin n → ZMod 2` has cardinality at least `affineDim (ZMod 2) S + 1`.
-/
theorem affineDim_add_one_le_ncard {S : Set (Fin n → ZMod 2)} (hS : S.Nonempty) :
    affineDim (ZMod 2) S + 1 ≤ S.ncard := by
  obtain ⟨B, hB⟩ := exists_isAffineBasis (ZMod 2) S
  rw [← hB.ncard_eq_affineDim_zmod_two_add_one hS]; exact Set.ncard_le_ncard hB.subset S.toFinite
/-- For any nonempty subset `S ⊆ Fin n → ZMod 2`, the `ZMod 2`-dimension of
`evenZeroSumSubmodule S` equals `S.ncard - (affineDim (ZMod 2) S + 1)`. -/
theorem finrank_evenZeroSumSubmodule (S : Set (Fin n → ZMod 2)) (hS : S.Nonempty) :
    Module.finrank (ZMod 2) (evenZeroSumSubmodule S) = S.ncard - (affineDim (ZMod 2) S + 1) := by
  obtain ⟨B, hB⟩ := exists_isAffineBasis (ZMod 2) S
  rw [finrank_evenZeroSumSubmodule_eq_sub hB, hB.ncard_eq_affineDim_zmod_two_add_one hS]
/-- For a nonempty subset `S ⊆ Fin n → ZMod 2` of cardinality `k` and affine dimension `d` with
affine basis `B`, the family `dependentZeroSumSet hB` indexed by `D = S \ B` is linearly
independent and spans `evenZeroSumSubmodule S`, with `d + 1 ≤ k` and
`Module.finrank (ZMod 2) (evenZeroSumSubmodule S) = k - (d + 1)`. -/
theorem dependentZeroSumSet_linearIndependent_span_finrank
    {B S : Set (Fin n → ZMod 2)} (hB : IsAffineBasis (ZMod 2) B S) (hS : S.Nonempty)
    {k d : ℕ} (hk : S.ncard = k) (hd : affineDim (ZMod 2) S = d) :
    d + 1 ≤ k ∧ LinearIndependent (ZMod 2) (dependentZeroSumSet hB) ∧
      Submodule.span (ZMod 2) (Set.range (dependentZeroSumSet hB)) = ⊤ ∧
      Module.finrank (ZMod 2) (evenZeroSumSubmodule S) = k - (d + 1) := by
  have hfn : dependentZeroSumSet hB = ⇑(dependentZeroSumBasis hB) :=
    funext fun w ↦ (dependentZeroSumBasis_apply hB w).symm
  exact ⟨hk ▸ hd ▸ affineDim_add_one_le_ncard hS,
    hfn ▸ (dependentZeroSumBasis hB).linearIndependent,
    hfn ▸ (dependentZeroSumBasis hB).span_eq,
    by rw [finrank_evenZeroSumSubmodule S hS, hk, hd]⟩
end ZeroSumDimensionFin

/-! ### Characterizations of Affine Equivalence via $(E(S), E(T))$-Isomorphisms and Venn Regions -/
section AffineEquivVenn
/-- Two subsets `S, T ⊆ Fin n → ZMod 2` are affinely equivalent if and only if there exists an
`(evenZeroSumSubmodule S, evenZeroSumSubmodule T)`-isomorphism `g : ↥S → ↥T`. -/
theorem affinelyEquivalent_iff_exists_isSubspaceIso_evenZeroSumSubmodule
    {n : ℕ} {S T : Set (Fin n → ZMod 2)} :
    AffinelyEquivalent (ZMod 2) S T ↔
      ∃ g : ↥S → ↥T, IsSubspaceIso (evenZeroSumSubmodule S) (evenZeroSumSubmodule T) g := by
  rw [affinelyEquivalent_iff_exists_equiv_evenZeroSumSets]
  have hbij_iff : ∀ e : ↥S ≃ ↥T,
      Set.BijOn (fun X : Set (Fin n → ZMod 2) ↦ Subtype.val '' (e '' (Subtype.val ⁻¹' X)))
        (evenZeroSumSets S) (evenZeroSumSets T) ↔
      (Set.image (⇑e)) '' (ofBoolRing '' (evenZeroSumSubmodule S : Set (AsBoolRing (Set ↥S)))) =
        ofBoolRing '' (evenZeroSumSubmodule T : Set (AsBoolRing (Set ↥T))) := fun e ↦ by
    let Φ : Set (Fin n → ZMod 2) → Set (Fin n → ZMod 2) :=
      fun X ↦ Subtype.val '' (e '' (Subtype.val ⁻¹' X))
    have hinjΦ : Set.InjOn Φ (evenZeroSumSets S) := fun X₁ hX₁ X₂ hX₂ hEq ↦ by
      have hX₁S : X₁ ⊆ S := (mem_evenZeroSumSets_iff.mp hX₁).1
      have hX₂S : X₂ ⊆ S := (mem_evenZeroSumSets_iff.mp hX₂).1
      have himg := congrArg (Set.image (Subtype.val : ↥S → _))
        (Set.image_injective.mpr e.injective (Set.image_injective.mpr Subtype.val_injective hEq))
      rwa [Subtype.image_preimage_coe, Set.inter_eq_self_of_subset_right hX₁S,
        Subtype.image_preimage_coe, Set.inter_eq_self_of_subset_right hX₂S] at himg
    have hbij_eq : Set.BijOn Φ (evenZeroSumSets S) (evenZeroSumSets T) ↔
        Φ '' (evenZeroSumSets S) = evenZeroSumSets T :=
      ⟨fun h ↦ h.image_eq, fun himg ↦
        ⟨fun X hX ↦ himg ▸ Set.mem_image_of_mem Φ hX, hinjΦ, fun _ hY ↦ himg ▸ hY⟩⟩
    have himgΦ : Φ '' (evenZeroSumSets S) = (Set.image Subtype.val) '' ((Set.image (⇑e)) ''
        (ofBoolRing '' (evenZeroSumSubmodule S : Set (AsBoolRing (Set ↥S))))) := by
      rw [← image_ofBoolRing_evenZeroSumSubmodule S]; ext Y
      simp only [Set.mem_image]; refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; refine ⟨e '' A, ⟨A, hA, rfl⟩, ?_⟩
        dsimp only [Φ]; rw [Set.preimage_image_eq A Subtype.val_injective]
      · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; refine ⟨Subtype.val '' A, ⟨A, hA, rfl⟩, ?_⟩
        dsimp only [Φ]; rw [Set.preimage_image_eq A Subtype.val_injective]
    rw [hbij_eq, himgΦ, ← image_ofBoolRing_evenZeroSumSubmodule T,
      (Set.image_injective.mpr (Set.image_injective.mpr Subtype.val_injective)).eq_iff]
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e, e.bijective, (hbij_iff e).mp he⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  let e : ↥S ≃ ↥T := Equiv.ofBijective g hg.bijective
  exact ⟨e, (hbij_iff e).mpr (funext (Equiv.ofBijective_apply g hg.bijective) ▸ hg.image_eq)⟩
/-- Subsets `S, T ⊆ Fin n → ZMod 2` are affinely equivalent iff some $\mathbb{F}_2$-linear
equivalence between `VennRegion` spaces is `VennRegion.IsCardPreserving`. -/
theorem affinelyEquivalent_iff_exists_isCardPreserving_vennLinearEquiv
    {n : ℕ} {S T : Set (Fin n → ZMod 2)} :
    AffinelyEquivalent (ZMod 2) S T ↔
      ∃ h : VennRegion (evenZeroSumSubmodule S) ≃ₗ[ZMod 2] VennRegion (evenZeroSumSubmodule T),
        VennRegion.IsCardPreserving h :=
  affinelyEquivalent_iff_exists_isSubspaceIso_evenZeroSumSubmodule.trans
    (exists_isSubspaceIso_iff_exists_isCardPreserving_linearEquiv
      (evenZeroSumSubmodule S) (evenZeroSumSubmodule T))
/-- Subsets `S, T ⊆ Fin n → ZMod 2` are affinely equivalent iff some $\mathbb{F}_2$-linear
equivalence `VennRegion (evenZeroSumSubmodule S) ≃ₗ[ZMod 2] VennRegion (evenZeroSumSubmodule T)`
preserves `VennRegion.ncard` on every formal Venn region. -/
theorem affinelyEquivalent_iff_exists_cardPreserving_vennLinearEquiv
    {n : ℕ} {S T : Set (Fin n → ZMod 2)} :
    AffinelyEquivalent (ZMod 2) S T ↔
      ∃ h : VennRegion (evenZeroSumSubmodule S) ≃ₗ[ZMod 2] VennRegion (evenZeroSumSubmodule T),
        ∀ R : VennRegion (evenZeroSumSubmodule S), (h R).ncard = R.ncard :=
  affinelyEquivalent_iff_exists_isSubspaceIso_evenZeroSumSubmodule.trans
    (exists_isSubspaceIso_iff_exists_cardPreserving_linearEquiv
      (evenZeroSumSubmodule S) (evenZeroSumSubmodule T))
/-- Coordinate characterization of affine equivalence for ordered bases `bS` and `bT` of rank `r`:
`S` and `T` are affinely equivalent iff some linear automorphism `e` of `Fin r → ZMod 2` satisfies
`(vennCoord bT (e a)).ncard = (vennCoord bS a).ncard` for all `a`. -/
theorem affinelyEquivalent_iff_exists_linearEquiv_vennCoord_ncard {n r : ℕ}
    {S T : Set (Fin n → ZMod 2)} (bS : Module.Basis (Fin r) (ZMod 2) (evenZeroSumSubmodule S))
    (bT : Module.Basis (Fin r) (ZMod 2) (evenZeroSumSubmodule T)) :
    AffinelyEquivalent (ZMod 2) S T ↔ ∃ e : (Fin r → ZMod 2) ≃ₗ[ZMod 2] (Fin r → ZMod 2),
      ∀ a : Fin r → ZMod 2, (vennCoord bT (e a)).ncard = (vennCoord bS a).ncard :=
  affinelyEquivalent_iff_exists_cardPreserving_vennLinearEquiv.trans
    (exists_cardPreserving_linearEquiv_iff_of_bases bS bT)
/-- Affinely equivalent subsets of `Fin n → ZMod 2` have equal Venn cardinality multisets. -/
theorem AffinelyEquivalent.vennCardMultiset_eq {n : ℕ} {S T : Set (Fin n → ZMod 2)}
    (h : AffinelyEquivalent (ZMod 2) S T) :
    vennCardMultiset (evenZeroSumSubmodule S) = vennCardMultiset (evenZeroSumSubmodule T) :=
  let ⟨_, hg⟩ := affinelyEquivalent_iff_exists_isSubspaceIso_evenZeroSumSubmodule.mp h
  hg.vennCardMultiset_eq
/-- Affinely equivalent subsets of `Fin n → ZMod 2` have equal numbers of isolated points. -/
theorem AffinelyEquivalent.ncard_isolatedPoints_eq {n : ℕ} {S T : Set (Fin n → ZMod 2)}
    (h : AffinelyEquivalent (ZMod 2) S T) : (0 : VennRegion (evenZeroSumSubmodule S)).ncard =
      (0 : VennRegion (evenZeroSumSubmodule T)).ncard := by
  obtain ⟨e, he⟩ := affinelyEquivalent_iff_exists_cardPreserving_vennLinearEquiv.mp h
  rw [← he 0, map_zero]
end AffineEquivVenn

/-! ### Venn Hyperplane-Sum Criterion for Quad Caps -/
section CapVennCriterion
/-- For any $\mathbb{F}_2$-subspace `W` of `AsBoolRing (Set α)` on a finite type `α`, the
cardinality of `ofBoolRing X` (`X : W`) equals the sum of `R.ncard` over all formal Venn regions
`R` with `R.toDual X = 1`. -/
theorem ncard_ofBoolRing_eq_sum_vennRegion_ncard {α : Type*} [Finite α]
    {W : Submodule (ZMod 2) (AsBoolRing (Set α))} [Fintype (VennRegion W)] (X : W) :
    (ofBoolRing (X : AsBoolRing (Set α))).ncard =
      ∑ R ∈ Finset.univ.filter (fun R : VennRegion W ↦ R.toDual X = 1), R.ncard := by
  classical
  cases nonempty_fintype α
  let s : Finset α := (Set.toFinite (ofBoolRing (X : AsBoolRing (Set α)))).toFinset
  have hs : (↑s : Set α) = ofBoolRing (X : AsBoolRing (Set α)) := Set.Finite.coe_toFinset _
  let F : Finset (VennRegion W) := Finset.univ.filter (fun R : VennRegion W ↦ R.toDual X = 1)
  have hmaps : ∀ x ∈ s, vennRegionOf W x ∈ F := fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (toDual_vennRegionOf_eq_one_iff W x X).mpr (hs ▸ hx)⟩
  rw [← hs, Set.ncard_coe_finset, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  have hR1 : R.toDual X = 1 := (Finset.mem_filter.mp hR).2
  rw [VennRegion.ncard_def, ← Set.ncard_coe_finset]; congr 1; ext x
  simp only [Finset.mem_coe, Finset.mem_filter, VennRegion.mem_carrier_iff]
  exact ⟨fun h ↦ h.2, fun hxR ↦
    ⟨by rw [← Finset.mem_coe, hs, ← toDual_vennRegionOf_eq_one_iff W x X, hxR]; exact hR1, hxR⟩⟩
/-- With respect to an ordered basis `b : Module.Basis (Fin r) (ZMod 2) W` on a finite type `α`,
`(ofBoolRing (zeroSumCoord b c)).ncard` equals the sum of `(vennCoord b a).ncard` over the affine
hyperplane `{a | dotProduct a c = 1}`. -/
theorem ncard_ofBoolRing_zeroSumCoord_eq_sum_vennCoord {α : Type*} [Finite α]
    {W : Submodule (ZMod 2) (AsBoolRing (Set α))} {r : ℕ}
    (b : Module.Basis (Fin r) (ZMod 2) W) (c : Fin r → ZMod 2) :
    (ofBoolRing (zeroSumCoord b c : AsBoolRing (Set α))).ncard =
      ∑ a ∈ Finset.univ.filter (fun a : Fin r → ZMod 2 ↦ dotProduct a c = 1),
        (vennCoord b a).ncard := by
  let _ : Fintype (VennRegion W) := Fintype.ofFinite (VennRegion W)
  rw [ncard_ofBoolRing_eq_sum_vennRegion_ncard (zeroSumCoord b c)]
  have hmap : Finset.univ.filter (fun R : VennRegion W ↦ R.toDual (zeroSumCoord b c) = 1) =
      (Finset.univ.filter (fun a : Fin r → ZMod 2 ↦ dotProduct a c = 1)).map
        (vennCoord b).toEquiv.toEmbedding := by
    ext R; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, LinearEquiv.coe_toEquiv]
    refine ⟨fun hR ↦ ⟨(vennCoord b).symm R, ?_, (vennCoord b).apply_symm_apply R⟩, ?_⟩
    · rw [← toDual_vennCoord_zeroSumCoord b, (vennCoord b).apply_symm_apply]; exact hR
    · rintro ⟨a, ha, rfl⟩; rwa [toDual_vennCoord_zeroSumCoord]
  rw [hmap, Finset.sum_map]; rfl
/-- For any ordered basis `b` of `evenZeroSumSubmodule S` on a finite subset `S ⊆ V` and any
`c : Fin r → ZMod 2`, the sum of `(vennCoord b a).ncard` over `{a | dotProduct a c = 1}` is even. -/
theorem even_sum_vennCoord_ncard_of_dotProduct_eq_one
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {S : Set V} [Finite ↥S] {r : ℕ}
    (b : Module.Basis (Fin r) (ZMod 2) (evenZeroSumSubmodule S)) (c : Fin r → ZMod 2) :
    Even (∑ a ∈ Finset.univ.filter (fun a : Fin r → ZMod 2 ↦ dotProduct a c = 1),
      (vennCoord b a).ncard) := by
  rw [← ncard_ofBoolRing_zeroSumCoord_eq_sum_vennCoord]
  exact even_ncard_ofBoolRing_evenZeroSumSubmodule (zeroSumCoord b c)
/-- For any ordered basis `b` of `evenZeroSumSubmodule S` on a finite subset `S ⊆ V` and any
nonzero `c : Fin r → ZMod 2`, the sum of `(vennCoord b a).ncard` over `{a | dotProduct a c = 1}`
is at least `4`. -/
theorem four_le_sum_vennCoord_ncard_of_ne_zero
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {S : Set V} [Finite ↥S] {r : ℕ}
    (b : Module.Basis (Fin r) (ZMod 2) (evenZeroSumSubmodule S)) {c : Fin r → ZMod 2} (hc : c ≠ 0) :
    4 ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin r → ZMod 2 ↦ dotProduct a c = 1),
      (vennCoord b a).ncard := by
  rw [← ncard_ofBoolRing_zeroSumCoord_eq_sum_vennCoord]
  have hne : zeroSumCoord b c ≠ 0 :=
    fun h0 ↦ hc ((zeroSumCoord b).injective (h0.trans (map_zero (zeroSumCoord b)).symm))
  exact (ncard_ofBoolRing_mem_evenZeroSumSubmodule hne).2

/-- Over `ZMod 2`, `S ⊆ V` is a quad cap if and only if every nonzero element of
`evenZeroSumSubmodule S` has cardinality at least `6`. -/
theorem isQuadCap_iff_forall_ne_zero_six_le_ncard
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {S : Set V} :
    IsQuadCap S ↔ ∀ X : evenZeroSumSubmodule S, X ≠ 0 →
      6 ≤ (ofBoolRing (X : AsBoolRing (Set ↥S))).ncard := by
  rw [isQuadCap_iff]; refine ⟨fun hCap X hX ↦ ?_, fun h6 Q hQS hQe hc4 ↦ ?_⟩
  · obtain ⟨⟨m, hm⟩, h4⟩ := ncard_ofBoolRing_mem_evenZeroSumSubmodule hX
    let Q : Set V := Subtype.val '' ofBoolRing (X : AsBoolRing (Set ↥S))
    have hQS : Q ⊆ S := (Set.image_subset_range _ _).trans_eq Subtype.range_coe
    have hne4 : (ofBoolRing (X : AsBoolRing (Set ↥S))).ncard ≠ 4 := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]; exact hCap Q hQS X.2
    omega
  · have himg : Subtype.val '' (Subtype.val ⁻¹' Q : Set ↥S) = Q :=
      Subtype.image_preimage_coe S Q |>.trans (Set.inter_eq_self_of_subset_right hQS)
    let X : evenZeroSumSubmodule S := ⟨toBoolRing (Subtype.val ⁻¹' Q), by
      rw [mem_evenZeroSumSubmodule_iff, ofBoolRing_toBoolRing, himg]; exact hQe⟩
    have hXcard : (ofBoolRing (X : AsBoolRing (Set ↥S))).ncard = 4 := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      change (Subtype.val '' (Subtype.val ⁻¹' Q : Set ↥S)).ncard = 4; rw [himg, hc4]
    have hXne : X ≠ 0 := fun h0 ↦ by
      rw [h0, Submodule.coe_zero, ofBoolRing_zero, Set.bot_eq_empty, Set.ncard_empty] at hXcard
      omega
    have h6le := h6 X hXne; omega
/-- Venn hyperplane-sum criterion for quad caps: for an ordered basis `b` of
`evenZeroSumSubmodule S` on finite `S ⊆ V`, `IsQuadCap S` holds iff every nonzero `c` has
hyperplane sum at least `6`. -/
theorem isQuadCap_iff_forall_ne_zero_six_le_sum_vennCoord
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {S : Set V} [Finite ↥S] {r : ℕ}
    (b : Module.Basis (Fin r) (ZMod 2) (evenZeroSumSubmodule S)) :
    IsQuadCap S ↔ ∀ c : Fin r → ZMod 2, c ≠ 0 →
      6 ≤ ∑ a ∈ Finset.univ.filter (fun a ↦ dotProduct a c = 1), (vennCoord b a).ncard := by
  rw [isQuadCap_iff_forall_ne_zero_six_le_ncard]; refine ⟨fun h6 c hc ↦ ?_, fun h6 X hX ↦ ?_⟩
  · rw [← ncard_ofBoolRing_zeroSumCoord_eq_sum_vennCoord]
    exact h6 _ fun h0 ↦ hc ((zeroSumCoord b).injective (h0.trans (map_zero _).symm))
  · obtain ⟨c, rfl⟩ := (zeroSumCoord b).surjective X
    rw [ncard_ofBoolRing_zeroSumCoord_eq_sum_vennCoord]
    exact h6 c fun hc0 ↦ hX (by rw [hc0, map_zero])
end CapVennCriterion

end Papers.arxiv_2509_00556

end
