module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Chen, Xuanrui Hu, "Spectra and
   eigenspaces of non-normal Cayley graphs", arXiv:2504.04134 (v1),
   https://arxiv.org/abs/2504.04134, DOI: https://doi.org/10.1016/j.disc.2025.114666. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.GroupTheory.Factorization.ZappaSzep
public import PaperLib.GroupTheory.FiniteSimpleGroup.JordanHolder
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Papers.arxiv_2504_04134.CosetBlock

/-!
# Zappa–Szép Products, Composition Series, and Non-Normal Cayley Graph Constructions

Formalizes Remark 3.5 (`\label{rem35}`, `lines 193–195`) of Yang Chen and Xuanrui Hu, *Spectra and
eigenspaces of non-normal Cayley graphs* (`main.tex`,
`arXiv:2504.04134v1`), covering internal Zappa–Szép factorizations $G = HK$ with $H \cap K = \{e\}$,
direct and semidirect specializations, coset-block decompositions, non-normal Cayley graph
constructions on Zappa–Szép products (with a non-semidirect witness on $S_4$), and non-normal Cayley
graph constructions from composition series (on $S_3$ and a length-$4$ series of $S_4$).

## Main declarations

- **Zappa–Szép characterization and specializations (`line 194`)**:
  `coe_inter_eq_singleton_one_iff_inf_eq_bot`, `mul_eq_univ_and_inf_eq_bot_iff_isComplement'`,
  `mul_eq_univ_and_inter_eq_singleton_one_iff_isComplement'`, `zappaSzep_internal_tfae`,
  `exists_matchedPair_zappaSzepMulEquiv_of_mul_eq_univ_of_inter_eq_one`,
  `matchedPair_eq_trivial_iff_normal_and_normal`, `zappaSzepMulEquivProdOfNormal`,
  `exists_matchedPair_eq_ofSemidirect_iff_normal_left`, `zappaSzepMulEquivSemidirectOfEq`,
  `not_normal_and_not_normal_iff_proper_zappaSzep`.
- **Coset-block decomposition and Zappa–Szép non-normal Cayley graphs (`line 194`)**:
  `ColorGraph.adjMatrix_cayley_reindex_isComplement'`, `ColorGraph.zappaSzepBlockWeight`,
  `ColorGraph.adjMatrix_cayley_zappaSzepProduct_reindex`, `subgroupConnSet`,
  `zappaSzepUnionConnSet`, `exists_mem_right_conj_notMem_of_isComplement'_of_not_normal`,
  `zappaSzepUnionConnSet_cayley_iff_normal`, `zappaSzep_non_normal_cayley_of_not_normal`,
  `perm_fin_four_zappaSzep_non_normal_cayley_witness`.
- **Composition series non-normal Cayley graphs (`line 195`)**:
  `length_ge_three_of_isCompositionSeries_of_not_normal`,
  `exists_normal_term_ge_of_isCompositionSeries_of_not_normal`,
  `compositionSeries_non_normal_cayley_of_not_normal_term`,
  `compositionSeries_non_normal_cayley_of_normal_term_coset`,
  `perm_fin_three_compositionSeries_non_normal_cayley_witness`, `permFinFourDoubleSwapSubgroup`,
  `permFinFourKleinSubgroup`, `finFourCompositionSeries`,
  `isCompositionSeries_finFourCompositionSeries`, `not_normal_finFourCompositionSeries_one`,
  `perm_fin_four_compositionSeries_non_normal_cayley_witness`.

## Source correspondence

- `main.tex` (`arXiv:2504.04134v1`), Remark 3.5 (`\label{rem35}`):
  - `lines 193–194`: `zappaSzep_internal_tfae`, `matchedPair_eq_trivial_iff_normal_and_normal`,
    `exists_matchedPair_eq_ofSemidirect_iff_normal_left`, `zappaSzepUnionConnSet_cayley_iff_normal`,
    `zappaSzep_non_normal_cayley_of_not_normal`,
    `perm_fin_four_zappaSzep_non_normal_cayley_witness`.
  - `line 195`: `compositionSeries_non_normal_cayley_of_not_normal_term`,
    `compositionSeries_non_normal_cayley_of_normal_term_coset`,
    `perm_fin_three_compositionSeries_non_normal_cayley_witness`, `finFourCompositionSeries`,
    `perm_fin_four_compositionSeries_non_normal_cayley_witness`.
-/

public section

namespace Papers.arxiv_2504_04134

open scoped Matrix Pointwise

/-! ### 1. Internal Zappa–Szép Products and Direct/Semidirect Specializations -/

section ZappaSzepStructure
variable {G : Type*} [Group G]

/-- Set-theoretic trivial intersection `(H : Set G) ∩ (K : Set G) = {1}` is equivalent to
`H ⊓ K = ⊥`. -/
theorem coe_inter_eq_singleton_one_iff_inf_eq_bot (H K : Subgroup G) :
    ((H : Set G) ∩ (K : Set G) = {(1 : G)}) ↔ H ⊓ K = ⊥ := by
  rw [← Subgroup.coe_inf, ← Subgroup.coe_bot, SetLike.coe_set_eq]
/-- **Internal Zappa–Szép criterion (`\label{rem35}`, `line 194`)**: `(H : Set G) * (K : Set G) =
Set.univ ∧ H ⊓ K = ⊥` holds iff `H.IsComplement' K`. -/
theorem mul_eq_univ_and_inf_eq_bot_iff_isComplement' (H K : Subgroup G) :
    ((H : Set G) * (K : Set G) = Set.univ ∧ H ⊓ K = ⊥) ↔ H.IsComplement' K := by
  rw [Subgroup.isComplement'_iff_isFactorization_and_disjoint, Subgroup.isFactorization_iff,
    disjoint_iff]
/-- **Internal Zappa–Szép criterion (`\label{rem35}`, `line 194`)**: the paper's defining condition
$G = HK$ and $H \cap K = \{e\}$ holds iff `H.IsComplement' K`. -/
theorem mul_eq_univ_and_inter_eq_singleton_one_iff_isComplement' (H K : Subgroup G) :
    ((H : Set G) * (K : Set G) = Set.univ ∧ (H : Set G) ∩ (K : Set G) = {(1 : G)}) ↔
      H.IsComplement' K := by
  rw [coe_inter_eq_singleton_one_iff_inf_eq_bot, mul_eq_univ_and_inf_eq_bot_iff_isComplement']
/-- Five-way equivalence connecting $G = HK, H \cap K = \{e\}$ (`line 194`) with
`Subgroup.IsFactorization`, `Subgroup.IsComplement`, and `Subgroup.IsComplement'`. -/
theorem zappaSzep_internal_tfae (H K : Subgroup G) :
    List.TFAE [(H : Set G) * (K : Set G) = Set.univ ∧ (H : Set G) ∩ (K : Set G) = {(1 : G)},
      (H : Set G) * (K : Set G) = Set.univ ∧ H ⊓ K = ⊥, H.IsFactorization K ∧ Disjoint H K,
      Subgroup.IsComplement (H : Set G) (K : Set G), H.IsComplement' K] := by
  tfae_have 1 ↔ 2 := and_congr_right' (coe_inter_eq_singleton_one_iff_inf_eq_bot H K)
  tfae_have 2 ↔ 5 := mul_eq_univ_and_inf_eq_bot_iff_isComplement' H K
  tfae_have 3 ↔ 5 := Subgroup.isComplement'_iff_isFactorization_and_disjoint.symm
  tfae_have 4 ↔ 5 := Iff.rfl
  tfae_finish

/-- Under $G = HK$ and $H \cap K = \{e\}$, `G` is canonically isomorphic to `ZappaSzepProduct M`
via `hHK.zappaSzepMulEquiv`. -/
theorem exists_matchedPair_zappaSzepMulEquiv_of_mul_eq_univ_of_inter_eq_one {H K : Subgroup G}
    (hmul : (H : Set G) * (K : Set G) = Set.univ)
    (hinter : (H : Set G) ∩ (K : Set G) = {(1 : G)}) :
    ∃ (M : MatchedPair H K) (e : ZappaSzepProduct M ≃* G),
      (∀ h : H, e (ZappaSzepProduct.inl M h) = h) ∧ (∀ k : K, e (ZappaSzepProduct.inr M k) = k) ∧
        ∀ (h : H) (k : K), e ⟨h, k⟩ = (h : G) * k := by
  have hHK := (mul_eq_univ_and_inter_eq_singleton_one_iff_isComplement' H K).mp ⟨hmul, hinter⟩
  exact ⟨hHK.matchedPair, hHK.zappaSzepMulEquiv, hHK.zappaSzepMulEquiv_inl,
    hHK.zappaSzepMulEquiv_inr, fun h k ↦ hHK.zappaSzepMulEquiv_apply ⟨h, k⟩⟩

private def zappaSzepProductCongr {H K : Type*} [Group H] [Group K] {M₁ M₂ : MatchedPair H K}
    (h : M₁ = M₂) : ZappaSzepProduct M₁ ≃* ZappaSzepProduct M₂ :=
  ⟨⟨fun x ↦ ⟨x.fst, x.snd⟩, fun x ↦ ⟨x.fst, x.snd⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun _ _ ↦ by subst h; rfl⟩

/-- **Internal direct-product specialization (`line 194`)**: in `hHK : H.IsComplement' K`, both `H`
and `K` are normal in `G` iff `hHK.matchedPair = MatchedPair.trivial H K`. -/
theorem matchedPair_eq_trivial_iff_normal_and_normal {H K : Subgroup G} (hHK : H.IsComplement' K) :
    (H.Normal ∧ K.Normal) ↔ hHK.matchedPair = MatchedPair.trivial H K := by
  rw [← hHK.normal_range_inl_matchedPair_iff, ← hHK.normal_range_inr_matchedPair_iff,
    ZappaSzepProduct.normal_range_inl_and_inr_iff_eq_trivial]
/-- Canonical multiplicative isomorphism `H × K ≃* G` when both `H` and `K` are normal in `G`. -/
noncomputable def zappaSzepMulEquivProdOfNormal {H K : Subgroup G} (hHK : H.IsComplement' K)
    (hH : H.Normal) (hK : K.Normal) : H × K ≃* G :=
  let hc := zappaSzepProductCongr ((matchedPair_eq_trivial_iff_normal_and_normal hHK).mp ⟨hH, hK⟩)
  (ZappaSzepProduct.mulEquivProd H K).symm.trans (hc.symm.trans hHK.zappaSzepMulEquiv)
@[simp] theorem zappaSzepMulEquivProdOfNormal_apply {H K : Subgroup G} (hHK : H.IsComplement' K)
    (hH : H.Normal) (hK : K.Normal) (p : H × K) :
    zappaSzepMulEquivProdOfNormal hHK hH hK p = (p.1 : G) * p.2 := by
  simp [zappaSzepMulEquivProdOfNormal, zappaSzepProductCongr]

/-- **Internal semidirect-product specialization (`line 194`)**: in `hHK : H.IsComplement' K`, `H`
is normal in `G` iff `hHK.matchedPair = MatchedPair.ofSemidirect φ` for some `φ : K →* MulAut H`. -/
theorem exists_matchedPair_eq_ofSemidirect_iff_normal_left {H K : Subgroup G}
    (hHK : H.IsComplement' K) :
    H.Normal ↔ ∃ φ : K →* MulAut H, hHK.matchedPair = MatchedPair.ofSemidirect φ := by
  rw [← hHK.normal_range_inl_matchedPair_iff, ZappaSzepProduct.normal_range_inl_iff,
    ← MatchedPair.exists_eq_ofSemidirect_iff]
/-- Canonical multiplicative isomorphism `H ⋊[φ] K ≃* G` when
`hHK.matchedPair = MatchedPair.ofSemidirect φ`. -/
noncomputable def zappaSzepMulEquivSemidirectOfEq {H K : Subgroup G} {φ : K →* MulAut H}
    (hHK : H.IsComplement' K) (hφ : hHK.matchedPair = MatchedPair.ofSemidirect φ) :
    H ⋊[φ] K ≃* G :=
  (ZappaSzepProduct.mulEquivSemidirectProduct φ).symm.trans
    ((zappaSzepProductCongr hφ).symm.trans hHK.zappaSzepMulEquiv)
@[simp] theorem zappaSzepMulEquivSemidirectOfEq_apply {H K : Subgroup G} {φ : K →* MulAut H}
    (hHK : H.IsComplement' K) (hφ : hHK.matchedPair = MatchedPair.ofSemidirect φ)
    (x : H ⋊[φ] K) : zappaSzepMulEquivSemidirectOfEq hHK hφ x = (x.left : G) * x.right := by
  simp [zappaSzepMulEquivSemidirectOfEq, zappaSzepProductCongr]

/-- Proper non-semidirect Zappa–Szép characterization: neither `H` nor `K` is normal in `G` iff
`hHK.matchedPair` arises from no `φ : K →* MulAut H` and has a nontrivial left action. -/
theorem not_normal_and_not_normal_iff_proper_zappaSzep {H K : Subgroup G}
    (hHK : H.IsComplement' K) :
    (¬ H.Normal ∧ ¬ K.Normal) ↔
      (∀ φ : K →* MulAut H, hHK.matchedPair ≠ MatchedPair.ofSemidirect φ) ∧
        ∃ (k : K) (h : H), hHK.matchedPair.actLeft k h ≠ h := by
  rw [exists_matchedPair_eq_ofSemidirect_iff_normal_left hHK,
    ← hHK.normal_range_inr_matchedPair_iff, ZappaSzepProduct.normal_range_inr_iff]
  push Not; rfl
end ZappaSzepStructure

/-! ### 2. Coset-Block Decompositions and Non-Normal Cayley Graphs on Zappa–Szép Products -/

namespace ColorGraph

/-- **Internal Zappa–Szép coset-block decomposition**: reindexing `(cayley G α).adjMatrix` along
`hHK.equiv : G ≃ H × K` gives the `H × H` block matrix of `K`-Cayley color blocks. -/
theorem adjMatrix_cayley_reindex_isComplement' {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H.IsComplement' K) (α : G → ℂ) :
    Matrix.reindex hHK.equiv hHK.equiv (cayley G α).adjMatrix =
      Matrix.comp H H K K ℂ
        (Matrix.of fun h₁ h₂ : H ↦ (cayley K (cosetBlockWeight K α h₁ h₂)).adjMatrix) :=
  adjMatrix_cayley_reindex_isComplement hHK α

/-- Block color weight on `K` for a Cayley color graph on `ZappaSzepProduct M`. -/
def zappaSzepBlockWeight {H K : Type*} [Group H] [Group K] (M : MatchedPair H K)
    (α : ZappaSzepProduct M → ℂ) (h₁ h₂ : H) (k : K) : ℂ :=
  α (ZappaSzepProduct.inl M h₂ * ZappaSzepProduct.inr M k * (ZappaSzepProduct.inl M h₁)⁻¹)
/-- Definitional unfolding of `ColorGraph.zappaSzepBlockWeight`. -/
theorem zappaSzepBlockWeight_def {H K : Type*} [Group H] [Group K] (M : MatchedPair H K)
    (α : ZappaSzepProduct M → ℂ) (h₁ h₂ : H) : zappaSzepBlockWeight M α h₁ h₂ = fun k : K ↦
      α (ZappaSzepProduct.inl M h₂ * ZappaSzepProduct.inr M k * (ZappaSzepProduct.inl M h₁)⁻¹) :=
  (rfl)
@[simp, grind =] theorem zappaSzepBlockWeight_apply {H K : Type*} [Group H] [Group K]
    (M : MatchedPair H K) (α : ZappaSzepProduct M → ℂ) (h₁ h₂ : H) (k : K) :
    zappaSzepBlockWeight M α h₁ h₂ k =
      α (ZappaSzepProduct.inl M h₂ * ZappaSzepProduct.inr M k * (ZappaSzepProduct.inl M h₁)⁻¹) :=
  (rfl)

/-- **External Zappa–Szép coset-block decomposition**: reindexing `(cayley (ZappaSzepProduct M) α)`
along `ZappaSzepProduct.equivProd M` yields the `H × H` block matrix of `K`-Cayley color blocks. -/
theorem adjMatrix_cayley_zappaSzepProduct_reindex {H K : Type*} [Group H] [Group K]
    (M : MatchedPair H K) (α : ZappaSzepProduct M → ℂ) :
    Matrix.reindex (ZappaSzepProduct.equivProd M) (ZappaSzepProduct.equivProd M)
        (cayley (ZappaSzepProduct M) α).adjMatrix =
      Matrix.comp H H K K ℂ
        (Matrix.of fun h₁ h₂ : H ↦ (cayley K (zappaSzepBlockWeight M α h₁ h₂)).adjMatrix) := by
  ext ⟨h₁, k₁⟩ ⟨h₂, k₂⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, ZappaSzepProduct.equivProd_symm_apply,
    adjMatrix_apply, cayley_color, Matrix.comp_apply, Matrix.of_apply, zappaSzepBlockWeight_apply]
  congr 1
  rw [← ZappaSzepProduct.inl_mul_inr M h₁ k₁, ← ZappaSzepProduct.inl_mul_inr M h₂ k₂, mul_inv_rev,
    ← map_inv (ZappaSzepProduct.inr M), mul_assoc, mul_assoc,
    ← mul_assoc (ZappaSzepProduct.inr M _), ← map_mul (ZappaSzepProduct.inr M)]

end ColorGraph

section ZappaSzepCayley
variable {G : Type*} [Group G]

private lemma inv_diff_singleton_one (H : Subgroup G) :
    ((H : Set G) \ {(1 : G)})⁻¹ = (H : Set G) \ {(1 : G)} := by ext x; simp [Set.mem_sdiff]
private lemma closure_diff_singleton_one (H : Subgroup G) :
    Subgroup.closure ((H : Set G) \ {(1 : G)}) = H := by
  refine le_antisymm ((Subgroup.closure_le H).mpr Set.sdiff_subset) fun h hh ↦ ?_
  by_cases h1 : h = 1; · rw [h1]; exact Subgroup.one_mem _
  · exact Subgroup.subset_closure ⟨hh, h1⟩
private lemma pair_inv_self (t : G) : ({t, t⁻¹} : Set G)⁻¹ = {t, t⁻¹} := by
  ext x
  simp only [Set.mem_inv, Set.mem_insert_iff, Set.mem_singleton_iff, inv_eq_iff_eq_inv, inv_inv]
  exact or_comm

/-- Punctured-subgroup connection set `((H : Set G) \ {1}) ∪ T`. -/
def subgroupConnSet (H : Subgroup G) (T : Set G) : Set G := ((H : Set G) \ {(1 : G)}) ∪ T
/-- Definitional unfolding of `subgroupConnSet`. -/
theorem subgroupConnSet_def (H : Subgroup G) (T : Set G) :
    subgroupConnSet H T = ((H : Set G) \ {(1 : G)}) ∪ T := (rfl)
@[simp, grind =] theorem mem_subgroupConnSet_iff {H : Subgroup G} {T : Set G} {x : G} :
    x ∈ subgroupConnSet H T ↔ (x ∈ H ∧ x ≠ 1) ∨ x ∈ T := Iff.rfl
/-- `subgroupConnSet H T` is inverse-closed whenever `T` is inverse-closed. -/
theorem subgroupConnSet_inv {H : Subgroup G} {T : Set G} (hTsym : T⁻¹ = T) :
    (subgroupConnSet H T)⁻¹ = subgroupConnSet H T := by
  rw [subgroupConnSet_def, Set.union_inv, inv_diff_singleton_one, hTsym]
/-- `subgroupConnSet H T` is loopless whenever `1 ∉ T`. -/
theorem one_notMem_subgroupConnSet {H : Subgroup G} {T : Set G} (hT1 : (1 : G) ∉ T) :
    (1 : G) ∉ subgroupConnSet H T := by simp [hT1]
/-- The subgroup generated by `subgroupConnSet H T` equals `H ⊔ Subgroup.closure T`. -/
theorem closure_subgroupConnSet (H : Subgroup G) (T : Set G) :
    Subgroup.closure (subgroupConnSet H T) = H ⊔ Subgroup.closure T := by
  rw [subgroupConnSet_def, Subgroup.closure_union, closure_diff_singleton_one]
/-- Connectivity criterion for `SimpleGraph.rightCayley (subgroupConnSet H T)`. -/
theorem connected_rightCayley_subgroupConnSet_iff (H : Subgroup G) (T : Set G) :
    (SimpleGraph.rightCayley (subgroupConnSet H T)).Connected ↔ H ⊔ Subgroup.closure T = ⊤ := by
  rw [connected_rightCayley_iff, closure_subgroupConnSet]
/-- Non-normality criterion for `subgroupConnSet H T` when some `h ∈ H` has a conjugate outside
both `H` and `T`. -/
theorem not_mem_classFunction_indicator_subgroupConnSet {H : Subgroup G} {T : Set G} {g h : G}
    (hh : h ∈ H) (hnotH : g * h * g⁻¹ ∉ H) (hnotT : g * h * g⁻¹ ∉ T) :
    (subgroupConnSet H T).indicator (1 : G → ℂ) ∉ TauCeti.ClassFunction ℂ G := by
  rw [ColorGraph.indicator_one_mem_classFunction_iff]; intro hconj
  have hh1 : h ≠ 1 := by rintro rfl; exact hnotH (by simp)
  exact (hconj g h (Or.inl ⟨hh, hh1⟩)).elim (fun hH ↦ hnotH hH.1) hnotT

/-- Canonical factor-union connection set `((H : Set G) \ {1}) ∪ ((K : Set G) \ {1})`. -/
def zappaSzepUnionConnSet (H K : Subgroup G) : Set G := subgroupConnSet H ((K : Set G) \ {(1 : G)})
/-- Definitional unfolding of `zappaSzepUnionConnSet`. -/
theorem zappaSzepUnionConnSet_def (H K : Subgroup G) :
    zappaSzepUnionConnSet H K = ((H : Set G) \ {(1 : G)}) ∪ ((K : Set G) \ {(1 : G)}) := (rfl)
@[simp, grind =] theorem mem_zappaSzepUnionConnSet_iff {H K : Subgroup G} {x : G} :
    x ∈ zappaSzepUnionConnSet H K ↔ (x ∈ H ∧ x ≠ 1) ∨ (x ∈ K ∧ x ≠ 1) := Iff.rfl

private lemma subgroup_le_or_le_of_coe_subset_union {L H K : Subgroup G}
    (hsub : (L : Set G) ⊆ (H : Set G) ∪ (K : Set G)) : L ≤ H ∨ L ≤ K := by
  by_contra! hnot
  obtain ⟨a, haL, haH⟩ := Set.not_subset.mp hnot.1
  obtain ⟨b, hbL, hbK⟩ := Set.not_subset.mp hnot.2
  rcases hsub (L.mul_mem haL hbL) with habH | habK
  · exact haH (by simpa using H.mul_mem habH (H.inv_mem ((hsub hbL).resolve_right hbK)))
  · exact hbK (by simpa using K.mul_mem (K.inv_mem ((hsub haL).resolve_left haH)) habK)

/-- In `hHK : H.IsComplement' K`, failure of `H.Normal` is witnessed by conjugating an element of
`H \ {1}` by an element of `K`. -/
theorem exists_mem_right_conj_notMem_of_isComplement'_of_not_normal {H K : Subgroup G}
    (hHK : H.IsComplement' K) (hH : ¬ H.Normal) :
    ∃ k ∈ K, ∃ h ∈ H, h ≠ 1 ∧ k * h * k⁻¹ ∉ H := by
  have hnot : ¬ ∀ n ∈ H, ∀ g : G, g * n * g⁻¹ ∈ H := fun hall ↦ hH ⟨hall⟩
  push Not at hnot; obtain ⟨h₀, hh₀, g, hg⟩ := hnot
  obtain ⟨k, hk, h₁, hh₁, rfl⟩ := hHK.symm.isFactorization.exists_mul_eq g
  have hcalc : (k * h₁) * h₀ * (k * h₁)⁻¹ = k * (h₁ * h₀ * h₁⁻¹) * k⁻¹ := by group
  refine ⟨k, hk, h₁ * h₀ * h₁⁻¹, H.mul_mem (H.mul_mem hh₁ hh₀) (H.inv_mem hh₁),
    fun heq ↦ hg (by rw [hcalc, heq]; simp), fun hmem ↦ hg (hcalc ▸ hmem)⟩

private lemma normal_left_of_zappaSzepUnionConnSet_conj {H K : Subgroup G}
    (hHK : H.IsComplement' K)
    (hconj : ∀ g x : G, x ∈ zappaSzepUnionConnSet H K → g * x * g⁻¹ ∈ zappaSzepUnionConnSet H K) :
    H.Normal := by
  by_contra hnotN
  obtain ⟨k, hkK, h₀, hh₀H, _, hnotH⟩ :=
    exists_mem_right_conj_notMem_of_isComplement'_of_not_normal hHK hnotN
  let L : Subgroup G := H.map (MulAut.conj k).toMonoidHom
  have hLsub : (L : Set G) ⊆ (H : Set G) ∪ (K : Set G) := by
    rintro _ ⟨x, hxH, rfl⟩; by_cases hx1 : x = 1
    · exact Or.inl (by simp [hx1])
    · exact (hconj k x (Or.inl ⟨hxH, hx1⟩)).imp And.left And.left
  rcases subgroup_le_or_le_of_coe_subset_union hLsub with hLH | hLK
  · exact hnotH (hLH ⟨h₀, hh₀H, rfl⟩)
  · have hh₀K : h₀ ∈ K := by
      simpa [mul_assoc] using K.mul_mem (K.mul_mem (K.inv_mem hkK) (hLK ⟨h₀, hh₀H, rfl⟩)) hkK
    exact hnotH (by simp [Subgroup.mem_bot.mp (hHK.disjoint.le_bot ⟨hh₀H, hh₀K⟩)])

/-- **Canonical Zappa–Szép Cayley graph theorem (`\label{rem35}`, `line 194`)**: for any
`hHK : H.IsComplement' K`, `S := zappaSzepUnionConnSet H K` defines a connected loopless undirected
Cayley graph which is normal iff `H.Normal ∧ K.Normal` (so every non-direct Zappa–Szép product
yields a connected non-normal Cayley graph). -/
theorem zappaSzepUnionConnSet_cayley_iff_normal {H K : Subgroup G} (hHK : H.IsComplement' K) :
    let S := zappaSzepUnionConnSet H K
    S⁻¹ = S ∧ (1 : G) ∉ S ∧ (SimpleGraph.rightCayley S).Connected ∧
      ColorGraph.ofSimpleGraph (SimpleGraph.rightCayley S) =
        ColorGraph.cayley G (S.indicator (1 : G → ℂ)) ∧
      (S.indicator (1 : G → ℂ) ∈ TauCeti.ClassFunction ℂ G ↔ H.Normal ∧ K.Normal) := by
  intro S
  have hsym : S⁻¹ = S := subgroupConnSet_inv (inv_diff_singleton_one K)
  have h1 : (1 : G) ∉ S := one_notMem_subgroupConnSet (by simp)
  have hconn : (SimpleGraph.rightCayley S).Connected := by
    dsimp only [S, zappaSzepUnionConnSet]
    rw [connected_rightCayley_subgroupConnSet_iff, closure_diff_singleton_one]
    exact hHK.isFactorization.sup_eq_top
  refine ⟨hsym, h1, hconn, ColorGraph.ofSimpleGraph_rightCayley hsym h1, ?_⟩
  rw [ColorGraph.indicator_one_mem_classFunction_iff]
  refine ⟨fun hconj ↦ ⟨normal_left_of_zappaSzepUnionConnSet_conj hHK hconj, ?_⟩, ?_⟩
  · have hswap : zappaSzepUnionConnSet K H = S := by ext x; simp [S, or_comm]
    exact normal_left_of_zappaSzepUnionConnSet_conj hHK.symm (hswap ▸ hconj)
  · rintro ⟨hHN, hKN⟩ g x hx
    have hgx1 : ∀ hne : x ≠ 1, g * x * g⁻¹ ≠ 1 := fun hne heq ↦
      hne (by simpa [mul_assoc] using congrArg (fun y ↦ g⁻¹ * y * g) heq)
    exact hx.imp (fun h ↦ ⟨hHN.conj_mem x h.1 g, hgx1 h.2⟩)
      (fun h ↦ ⟨hKN.conj_mem x h.1 g, hgx1 h.2⟩)

/-- **General Zappa–Szép generator-set non-normal Cayley criterion (`line 194`)**: if
`hHK : H.IsComplement' K`, `T` is symmetric, loopless, and satisfies `K ≤ Subgroup.closure T`, and
`k : K`, `h : H` satisfy `(k : G) * h * (k : G)⁻¹ ∉ H` and `(k : G) * h * (k : G)⁻¹ ∉ T`, then
`subgroupConnSet H T` yields a connected undirected non-normal Cayley graph on `G`. -/
theorem zappaSzep_non_normal_cayley_of_not_normal {H K : Subgroup G} (hHK : H.IsComplement' K)
    {T : Set G} (hTsym : T⁻¹ = T) (hT1 : (1 : G) ∉ T) (hKT : K ≤ Subgroup.closure T)
    (k : K) (h : H) (hnotH : (k : G) * h * (k : G)⁻¹ ∉ H)
    (hnotT : (k : G) * h * (k : G)⁻¹ ∉ T) :
    let S := subgroupConnSet H T
    S⁻¹ = S ∧ (1 : G) ∉ S ∧ (SimpleGraph.rightCayley S).Connected ∧
      ColorGraph.ofSimpleGraph (SimpleGraph.rightCayley S) =
        ColorGraph.cayley G (S.indicator (1 : G → ℂ)) ∧
      S.indicator (1 : G → ℂ) ∉ TauCeti.ClassFunction ℂ G := by
  intro S
  have hsym : S⁻¹ = S := subgroupConnSet_inv hTsym
  have h1 : (1 : G) ∉ S := one_notMem_subgroupConnSet hT1
  have hconn : (SimpleGraph.rightCayley S).Connected :=
    (connected_rightCayley_subgroupConnSet_iff H T).mpr
      (top_unique (hHK.isFactorization.sup_eq_top ▸ sup_le_sup_left hKT H))
  exact ⟨hsym, h1, hconn, ColorGraph.ofSimpleGraph_rightCayley hsym h1,
    not_mem_classFunction_indicator_subgroupConnSet h.2 hnotH hnotT⟩

end ZappaSzepCayley

section PermFinFourZappaSzepWitness

/-- **Concrete non-semidirect Zappa–Szép non-normal Cayley graph witness on $S_4$ (`line 194`)**:
`stabThree` and `cycleFourSubgroup` satisfy $G = HK$, $H \cap K = \{1\}$, `¬ H.Normal`, and
`¬ K.Normal`, and `S := (stabThree \ {1}) ∪ {permFinFourCycle, permFinFourCycle⁻¹}` defines a
connected undirected non-normal Cayley graph on `Equiv.Perm (Fin 4)`. -/
theorem perm_fin_four_zappaSzep_non_normal_cayley_witness :
    let H := ZappaSzepProduct.stabThree
    let K := ZappaSzepProduct.cycleFourSubgroup
    let c := ZappaSzepProduct.permFinFourCycle
    let S := subgroupConnSet H {c, c⁻¹}
    (H : Set (Equiv.Perm (Fin 4))) * (K : Set (Equiv.Perm (Fin 4))) = Set.univ ∧
      (H : Set (Equiv.Perm (Fin 4))) ∩ (K : Set (Equiv.Perm (Fin 4))) = {1} ∧
      ¬ H.Normal ∧ ¬ K.Normal ∧ S⁻¹ = S ∧ (1 : Equiv.Perm (Fin 4)) ∉ S ∧
      ((SimpleGraph.rightCayley S).Connected ∧
        ColorGraph.ofSimpleGraph (SimpleGraph.rightCayley S) =
          ColorGraph.cayley _ (S.indicator (1 : Equiv.Perm (Fin 4) → ℂ)) ∧
        S.indicator (1 : Equiv.Perm (Fin 4) → ℂ) ∉
          TauCeti.ClassFunction ℂ (Equiv.Perm (Fin 4))) := by
  intro H K c S
  have hHK : H.IsComplement' K := ZappaSzepProduct.isComplement'_stabThree_cycleFourSubgroup
  obtain ⟨hmul, hinter⟩ := (mul_eq_univ_and_inter_eq_singleton_one_iff_isComplement' H K).mpr hHK
  have hT1 : (1 : Equiv.Perm (Fin 4)) ∉ ({c, c⁻¹} : Set (Equiv.Perm (Fin 4))) := by
    rintro (h | h) <;> exact absurd (congrArg (· 0) h) (by simp [c])
  have hKT : K ≤ Subgroup.closure {c, c⁻¹} := by
    dsimp only [K]; rw [ZappaSzepProduct.cycleFourSubgroup_def, Subgroup.zpowers_le]
    exact Subgroup.subset_closure (Or.inl rfl)
  let k : K := ⟨c, ZappaSzepProduct.mem_cycleFourSubgroup_iff.mpr (Subgroup.mem_zpowers c)⟩
  let h : H := ⟨Equiv.swap (1 : Fin 4) 2, by rw [ZappaSzepProduct.mem_stabThree_iff]; decide⟩
  have hnotH : (k : Equiv.Perm (Fin 4)) * h * (k : Equiv.Perm (Fin 4))⁻¹ ∉ H := by
    rw [ZappaSzepProduct.mem_stabThree_iff]; simp [k, h, c]
  have h0 : ((k : Equiv.Perm (Fin 4)) * h * (k : Equiv.Perm (Fin 4))⁻¹) 0 = 0 := by
    simp only [k, h, c, Equiv.Perm.coe_mul, Equiv.Perm.coe_inv, Function.comp_apply,
      ZappaSzepProduct.permFinFourCycle_apply, ZappaSzepProduct.permFinFourCycle_symm_apply]
    decide
  have hnotT : (k : Equiv.Perm (Fin 4)) * h * (k : Equiv.Perm (Fin 4))⁻¹ ∉ ({c, c⁻¹} : Set _) := by
    rintro (heq | heq)
    · exact absurd (h0.symm.trans (congrArg (· 0) heq)) (by simp [c])
    · exact absurd (h0.symm.trans (congrArg (· 0) (Set.mem_singleton_iff.mp heq))) (by simp [c])
  obtain ⟨hSinv, h1S, hconn, hcolor, hnotClass⟩ :=
    zappaSzep_non_normal_cayley_of_not_normal hHK (pair_inv_self c) hT1 hKT k h hnotH hnotT
  exact ⟨hmul, hinter, ZappaSzepProduct.not_normal_stabThree,
    ZappaSzepProduct.not_normal_cycleFourSubgroup, hSinv, h1S, hconn, hcolor, hnotClass⟩

end PermFinFourZappaSzepWitness

/-! ### 3. Composition Series Constructions of Non-Normal Cayley Graphs -/

section CompositionSeriesCayley

variable {G : Type*} [Group G]

private lemma top_step_normal {s : CompositionSeries (Subgroup G)}
    (hs : Subgroup.IsCompositionSeries s) {j : Fin s.length} (hj : j.succ = Fin.last s.length) :
    (s j.castSucc).Normal ∧ s j.castSucc < ⊤ := by
  have hlast : s (Fin.last s.length) = ⊤ := hs.last_eq_top
  have hcs := s.isCompositionStep j; rw [hj, hlast] at hcs
  exact ⟨Subgroup.isNormalStep_top_iff.mp hcs.isNormalStep, hcs.lt⟩

/-- Any composition series `s` of `G` with a non-normal term `¬ (s i).Normal` has length `≥ 3`. -/
theorem length_ge_three_of_isCompositionSeries_of_not_normal {s : CompositionSeries (Subgroup G)}
    (hs : Subgroup.IsCompositionSeries s) {i : Fin (s.length + 1)} (hi : ¬ (s i).Normal) :
    3 ≤ s.length := by
  by_contra hlt
  have h0 : s 0 = ⊥ := hs.head_eq_bot
  have hlast : s (Fin.last s.length) = ⊤ := hs.last_eq_top
  have hi0 : i.val ≠ 0 := fun h ↦ hi (by rw [show i = 0 from Fin.ext h, h0]; exact inferInstance)
  have hilast : i.val ≠ s.length := fun h ↦
    hi (by rw [show i = Fin.last s.length from Fin.ext h, hlast]; exact inferInstance)
  have hbound : i.val ≤ s.length := Fin.is_le i
  have hlen2 : s.length = 2 ∧ i.val = 1 := by omega
  let j : Fin s.length := ⟨1, by omega⟩
  have hN := (top_step_normal hs (j := j) (Fin.ext (by simp [j, hlen2.1]))).1
  have hij : j.castSucc = i := Fin.ext hlen2.2.symm
  exact hi (hij ▸ hN)

/-- In any composition series `s` of `G` with `¬ (s i).Normal`, the penultimate term of `s` is a
proper normal subgroup of `G` containing `s i`. -/
theorem exists_normal_term_ge_of_isCompositionSeries_of_not_normal
    {s : CompositionSeries (Subgroup G)} (hs : Subgroup.IsCompositionSeries s)
    {i : Fin (s.length + 1)} (hi : ¬ (s i).Normal) :
    ∃ k : Fin (s.length + 1), i ≤ k ∧ (s k).Normal ∧ s k < ⊤ := by
  have hlen : 3 ≤ s.length := length_ge_three_of_isCompositionSeries_of_not_normal hs hi
  have hlast : s (Fin.last s.length) = ⊤ := hs.last_eq_top
  let j : Fin s.length := ⟨s.length - 1, by omega⟩
  obtain ⟨hN, hlt⟩ := top_step_normal hs (j := j) (Fin.ext (by simp [j]; omega))
  have hilast : i.val ≠ s.length := fun h ↦
    hi (by rw [show i = Fin.last s.length from Fin.ext h, hlast]; exact inferInstance)
  exact ⟨j.castSucc, Fin.le_def.mpr (by have := Fin.is_le i; simp [j]; omega), hN, hlt⟩

/-- **Composition-series non-normal Cayley construction I (`\label{rem35}`, `line 195`)**: given a
composition series `s` of `G` (`hs : Subgroup.IsCompositionSeries s`), a subnormal non-normal term
`¬ (s i).Normal`, the top step `j.succ = Fin.last s.length`, and a symmetric set `T` disjoint from
`s j.castSucc` with `s i ⊔ Subgroup.closure T = s.last`, `subgroupConnSet (s i) T` defines a
connected loopless undirected non-normal Cayley graph on `G`. -/
theorem compositionSeries_non_normal_cayley_of_not_normal_term {s : CompositionSeries (Subgroup G)}
    (hs : Subgroup.IsCompositionSeries s) {i : Fin (s.length + 1)} (hi : ¬ (s i).Normal)
    {j : Fin s.length} (hj : j.succ = Fin.last s.length) {T : Set G} (hTsym : T⁻¹ = T)
    (hTdisj : Disjoint T (s j.castSucc : Set G)) (hTgen : s i ⊔ Subgroup.closure T = s.last) :
    let S := subgroupConnSet (s i) T
    S⁻¹ = S ∧ (1 : G) ∉ S ∧ (SimpleGraph.rightCayley S).Connected ∧
      ColorGraph.ofSimpleGraph (SimpleGraph.rightCayley S) =
        ColorGraph.cayley G (S.indicator (1 : G → ℂ)) ∧
      S.indicator (1 : G → ℂ) ∉ TauCeti.ClassFunction ℂ G := by
  intro S
  have hlast : s (Fin.last s.length) = ⊤ := hs.last_eq_top
  have hk : (s j.castSucc).Normal := (top_step_normal hs hj).1
  have hilast : i.val ≠ s.length := fun h ↦
    hi (by rw [show i = Fin.last s.length from Fin.ext h, hlast]; exact inferInstance)
  have hjval : j.val + 1 = s.length := congrArg Fin.val hj
  have hik : i ≤ j.castSucc := Fin.le_def.mpr (by have := Fin.is_le i; simp; omega)
  have hsym : S⁻¹ = S := subgroupConnSet_inv hTsym
  have h1 : (1 : G) ∉ S :=
    one_notMem_subgroupConnSet (fun h1 ↦ Set.disjoint_left.mp hTdisj h1 (s j.castSucc).one_mem)
  have hconn : (SimpleGraph.rightCayley S).Connected :=
    (connected_rightCayley_subgroupConnSet_iff (s i) T).mpr (hTgen.trans hs.last_eq_top)
  have hnot : ¬ ∀ n ∈ s i, ∀ g : G, g * n * g⁻¹ ∈ s i := fun hall ↦ hi ⟨hall⟩
  push Not at hnot; obtain ⟨h, hh, g, hnotSi⟩ := hnot
  have hnotT : g * h * g⁻¹ ∉ T :=
    Set.disjoint_right.mp hTdisj (hk.conj_mem h (s.strictMono.monotone hik hh) g)
  exact ⟨hsym, h1, hconn, ColorGraph.ofSimpleGraph_rightCayley hsym h1,
    not_mem_classFunction_indicator_subgroupConnSet hh hnotSi hnotT⟩

/-- **Composition-series non-normal Cayley construction II (`\label{rem35}`, `line 195`)**: given a
composition series `s` of `G` (`hs : Subgroup.IsCompositionSeries s`), its top step
`j.succ = Fin.last s.length`, and a step element `t ∉ s j.castSucc` with
`s j.castSucc ⊔ Subgroup.zpowers t = s.last` and a conjugate outside `{t, t⁻¹}`,
`subgroupConnSet (s j.castSucc) {t, t⁻¹}` defines a connected undirected non-normal Cayley graph. -/
theorem compositionSeries_non_normal_cayley_of_normal_term_coset
    {s : CompositionSeries (Subgroup G)} (hs : Subgroup.IsCompositionSeries s)
    {j : Fin s.length} (hj : j.succ = Fin.last s.length) {t : G} (ht_notMem : t ∉ s j.castSucc)
    (ht_gen : s j.castSucc ⊔ Subgroup.zpowers t = s.last)
    (ht_conj : ∃ g : G, g * t * g⁻¹ ≠ t ∧ g * t * g⁻¹ ≠ t⁻¹) :
    let S := subgroupConnSet (s j.castSucc) {t, t⁻¹}
    S⁻¹ = S ∧ (1 : G) ∉ S ∧ (SimpleGraph.rightCayley S).Connected ∧
      ColorGraph.ofSimpleGraph (SimpleGraph.rightCayley S) =
        ColorGraph.cayley G (S.indicator (1 : G → ℂ)) ∧
      S.indicator (1 : G → ℂ) ∉ TauCeti.ClassFunction ℂ G := by
  intro S
  have hjN : (s j.castSucc).Normal := (top_step_normal hs hj).1
  have ht1 : t ≠ 1 := fun heq ↦ ht_notMem (heq ▸ (s j.castSucc).one_mem)
  have hclT : Subgroup.closure ({t, t⁻¹} : Set G) = Subgroup.zpowers t := by
    refine le_antisymm ((Subgroup.closure_le _).mpr ?_)
      (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Or.inl rfl)))
    rintro x (hx | hx) <;> rw [hx]
    exacts [Subgroup.mem_zpowers t, (Subgroup.zpowers t).inv_mem (Subgroup.mem_zpowers t)]
  have hsym : S⁻¹ = S := subgroupConnSet_inv (pair_inv_self t)
  have h1 : (1 : G) ∉ S := one_notMem_subgroupConnSet (by simp [eq_comm, ht1])
  have hconn : (SimpleGraph.rightCayley S).Connected := by
    rw [connected_rightCayley_subgroupConnSet_iff, hclT]; exact ht_gen.trans hs.last_eq_top
  refine ⟨hsym, h1, hconn, ColorGraph.ofSimpleGraph_rightCayley hsym h1, ?_⟩
  rw [ColorGraph.indicator_one_mem_classFunction_iff]
  obtain ⟨g, hne1, hne2⟩ := ht_conj; intro hall
  rcases hall g t (Or.inr (Or.inl rfl)) with ⟨hSj, _⟩ | (heq | heq)
  · exact ht_notMem (by simpa [mul_assoc] using hjN.conj_mem _ hSj g⁻¹)
  · exact hne1 heq
  · exact hne2 heq

private lemma isCompositionStep_of_prime_index [Finite G] {H K : Subgroup G}
    (hHK : H.IsNormalStep K) {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card K = p * Nat.card H) : H.IsCompositionStep K := by
  have := hHK.normal_subgroupOf; have : Fact p.Prime := ⟨hp⟩
  have hsub : Nat.card ↥(H.subgroupOf K) = Nat.card H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK.le).toEquiv
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (H.subgroupOf K)
  rw [hsub, hcard] at hlag
  exact ⟨hHK, isSimpleGroup_of_prime_card (Nat.mul_right_cancel Nat.card_pos hlag.symm)⟩

end CompositionSeriesCayley

section ConcreteCompositionSeries

/-- **Composition-series non-normal Cayley witness on $S_3$ (`line 195`)**: instantiating
`compositionSeries_non_normal_cayley_of_normal_term_coset` on
`Equiv.Perm.finThreeCompositionSeries` yields a connected non-normal Cayley graph on $S_3$. -/
theorem perm_fin_three_compositionSeries_non_normal_cayley_witness :
    let s := Equiv.Perm.finThreeCompositionSeries
    let t : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let S := subgroupConnSet (s ⟨1, by decide⟩) {t, t⁻¹}
    S⁻¹ = S ∧ (1 : Equiv.Perm (Fin 3)) ∉ S ∧ (SimpleGraph.rightCayley S).Connected ∧
      ColorGraph.ofSimpleGraph (SimpleGraph.rightCayley S) =
        ColorGraph.cayley _ (S.indicator (1 : Equiv.Perm (Fin 3) → ℂ)) ∧
      S.indicator (1 : Equiv.Perm (Fin 3) → ℂ) ∉ TauCeti.ClassFunction ℂ (Equiv.Perm (Fin 3)) := by
  intro s t S
  let j : Fin s.length := ⟨1, by decide⟩
  have ht_notMem : t ∉ s j.castSucc := by
    change t ∉ alternatingGroup (Fin 3); rw [Equiv.Perm.mem_alternatingGroup]; decide
  have ht_gen : s j.castSucc ⊔ Subgroup.zpowers t = s.last := by
    change alternatingGroup (Fin 3) ⊔ Subgroup.zpowers t = ⊤
    refine eq_top_iff.mpr fun σ _ ↦ ?_
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos | hneg
    · exact Subgroup.mem_sup_left (Equiv.Perm.mem_alternatingGroup.mpr hpos)
    · have heven : σ * t ∈ alternatingGroup (Fin 3) := by
        rw [Equiv.Perm.mem_alternatingGroup, map_mul, hneg, show Equiv.Perm.sign t = -1 by decide]
        decide
      simpa using (alternatingGroup (Fin 3) ⊔ Subgroup.zpowers t).mul_mem
        (Subgroup.mem_sup_left heven)
        (Subgroup.mem_sup_right ((Subgroup.zpowers t).inv_mem (Subgroup.mem_zpowers t)))
  have ht_conj : ∃ g : Equiv.Perm (Fin 3), g * t * g⁻¹ ≠ t ∧ g * t * g⁻¹ ≠ t⁻¹ :=
    ⟨Equiv.swap 1 2, fun h ↦ absurd (congrArg (· 1) h) (by decide),
      fun h ↦ absurd (congrArg (· 1) h) (by decide)⟩
  exact compositionSeries_non_normal_cayley_of_normal_term_coset
    Equiv.Perm.isCompositionSeries_finThreeCompositionSeries (j := j) rfl ht_notMem ht_gen ht_conj

/-- Order-$2$ subgroup $\langle (0\;1)(2\;3) \rangle \le \mathrm{Equiv.Perm}(\mathrm{Fin}\;4)$. -/
def permFinFourDoubleSwapSubgroup : Subgroup (Equiv.Perm (Fin 4)) :=
  Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3)
/-- Definitional unfolding of `permFinFourDoubleSwapSubgroup`. -/
theorem permFinFourDoubleSwapSubgroup_def : permFinFourDoubleSwapSubgroup =
    Subgroup.zpowers (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) := (rfl)

/-- Canonical Klein four subgroup $V_4 \le \mathrm{Equiv.Perm}(\mathrm{Fin}\;4)$, realized as the
ambient image of `alternatingGroup.kleinFour (Fin 4)`. -/
def permFinFourKleinSubgroup : Subgroup (Equiv.Perm (Fin 4)) :=
  (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype
/-- Definitional unfolding of `permFinFourKleinSubgroup`. -/
theorem permFinFourKleinSubgroup_def : permFinFourKleinSubgroup =
    (alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype := (rfl)

private lemma natCard_permFinFourDoubleSwapSubgroup :
    Nat.card permFinFourDoubleSwapSubgroup = 2 := by
  let d : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hord : orderOf d = 2 := (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm0 hm2 ↦ by
    interval_cases m; exact fun h1 ↦ absurd (congrArg (· 0) h1) (by decide)⟩
  rw [permFinFourDoubleSwapSubgroup_def, Nat.card_zpowers, hord]
private lemma natCard_permFinFourKleinSubgroup : Nat.card permFinFourKleinSubgroup = 4 := by
  rw [permFinFourKleinSubgroup_def,
    Nat.card_congr (Subgroup.equivMapOfInjective _ _ Subtype.coe_injective).toEquiv.symm]
  exact alternatingGroup.kleinFour_card_of_card_eq_four (by simp)
private lemma isCompositionStep_finFour_zero :
    (⊥ : Subgroup (Equiv.Perm (Fin 4))).IsCompositionStep permFinFourDoubleSwapSubgroup :=
  isCompositionStep_of_prime_index (Subgroup.isNormalStep_bot _) Nat.prime_two
    (by rw [natCard_permFinFourDoubleSwapSubgroup, Subgroup.card_bot])
private lemma isCompositionStep_finFour_one :
    permFinFourDoubleSwapSubgroup.IsCompositionStep permFinFourKleinSubgroup := by
  have h4 : Nat.card (Fin 4) = 4 := by simp
  have : IsKleinFour (alternatingGroup.kleinFour (Fin 4)) :=
    alternatingGroup.kleinFour_isKleinFour h4
  have hcomm := IsKleinFour.isMulCommutative (G := alternatingGroup.kleinFour (Fin 4))
  have hle : permFinFourDoubleSwapSubgroup ≤ permFinFourKleinSubgroup := by
    rw [permFinFourDoubleSwapSubgroup_def, Subgroup.zpowers_le]
    let d : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
    have hdA : d ∈ alternatingGroup (Fin 4) := Equiv.Perm.mem_alternatingGroup.mpr (by decide)
    have hmem : (⟨d, hdA⟩ : alternatingGroup (Fin 4)) ∈
        (alternatingGroup.kleinFour (Fin 4) : Set (alternatingGroup (Fin 4))) := by
      rw [alternatingGroup.coe_kleinFour_of_card_eq_four h4]
      exact Or.inr (Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide))
    exact ⟨⟨d, hdA⟩, hmem, rfl⟩
  have hnorm : permFinFourDoubleSwapSubgroup.IsNormalStep permFinFourKleinSubgroup := by
    rw [Subgroup.isNormalStep_iff_forall_conj_mem]; refine ⟨hle, fun h hh k hk ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := hle hh; obtain ⟨b, hb, rfl⟩ := hk
    have hcoe : (b : Equiv.Perm (Fin 4)) * (a : Equiv.Perm (Fin 4)) =
        (a : Equiv.Perm (Fin 4)) * (b : Equiv.Perm (Fin 4)) :=
      congrArg (fun x : alternatingGroup.kleinFour (Fin 4) ↦ (x.1 : Equiv.Perm (Fin 4)))
        (hcomm.is_comm.comm ⟨b, hb⟩ ⟨a, ha⟩)
    change (b : Equiv.Perm (Fin 4)) * (a : Equiv.Perm (Fin 4)) * (b : Equiv.Perm (Fin 4))⁻¹ ∈ _
    rwa [hcoe, mul_inv_cancel_right]
  refine isCompositionStep_of_prime_index hnorm Nat.prime_two ?_
  rw [natCard_permFinFourKleinSubgroup, natCard_permFinFourDoubleSwapSubgroup]
private lemma isCompositionStep_finFour_two :
    permFinFourKleinSubgroup.IsCompositionStep (alternatingGroup (Fin 4)) := by
  have h4 : Nat.card (Fin 4) = 4 := by simp
  have hnorm : permFinFourKleinSubgroup.IsNormalStep (alternatingGroup (Fin 4)) := by
    rw [Subgroup.isNormalStep_iff, permFinFourKleinSubgroup_def]
    refine ⟨Subgroup.map_subtype_le _, ?_⟩
    change ((alternatingGroup.kleinFour (Fin 4)).map (alternatingGroup (Fin 4)).subtype).comap
      (alternatingGroup (Fin 4)).subtype |>.Normal
    rw [Subgroup.comap_map_eq_self_of_injective Subtype.coe_injective]
    exact alternatingGroup.normal_kleinFour h4
  refine isCompositionStep_of_prime_index hnorm Nat.prime_three ?_
  rw [alternatingGroup.card_of_card_eq_four h4, natCard_permFinFourKleinSubgroup]
private lemma isCompositionStep_finFour_three :
    (alternatingGroup (Fin 4)).IsCompositionStep ⊤ := by
  have h4 : Nat.card (Fin 4) = 4 := by simp
  refine isCompositionStep_of_prime_index (Subgroup.isNormalStep_top_iff.mpr inferInstance)
    Nat.prime_two ?_
  rw [alternatingGroup.card_of_card_eq_four h4, Subgroup.card_top, Nat.card_perm, h4]; decide

/-- Explicit length-$4$ composition series $\bot \triangleleft \langle(0\;1)(2\;3)\rangle
\triangleleft V_4 \triangleleft A_4 \triangleleft \top$ of `Equiv.Perm (Fin 4)`. -/
def finFourCompositionSeries : CompositionSeries (Subgroup (Equiv.Perm (Fin 4))) :=
  ⟨4, ![⊥, permFinFourDoubleSwapSubgroup, permFinFourKleinSubgroup, alternatingGroup (Fin 4), ⊤],
    fun i ↦ by
      fin_cases i
      exacts [isCompositionStep_finFour_zero, isCompositionStep_finFour_one,
        isCompositionStep_finFour_two, isCompositionStep_finFour_three]⟩
@[simp, grind =] theorem finFourCompositionSeries_length :
    finFourCompositionSeries.length = 4 := (rfl)
/-- `finFourCompositionSeries` is a full-group composition series of `Equiv.Perm (Fin 4)`. -/
theorem isCompositionSeries_finFourCompositionSeries :
    Subgroup.IsCompositionSeries finFourCompositionSeries := ⟨rfl, rfl⟩
/-- The subnormal term `finFourCompositionSeries 1 = ⟨(0 1)(2 3)⟩` is not normal in $S_4$. -/
theorem not_normal_finFourCompositionSeries_one :
    ¬ (finFourCompositionSeries ⟨1, by decide⟩).Normal := by
  change ¬ permFinFourDoubleSwapSubgroup.Normal; rw [permFinFourDoubleSwapSubgroup_def]; intro hN
  let d : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp
    (hN.conj_mem d (Subgroup.mem_zpowers d) (Equiv.swap 1 2))
  have hd2 : d ^ (2 : ℤ) = 1 := by decide
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hpow : d ^ (m + m) = 1 := by rw [← two_mul, zpow_mul, hd2, one_zpow]
    exact absurd (congrArg (· 0) (hpow ▸ hn)) (by decide)
  · have hpow : d ^ (2 * m + 1) = d := by rw [zpow_add, zpow_mul, hd2, one_zpow, one_mul, zpow_one]
    exact absurd (congrArg (· 0) (hpow ▸ hn)) (by decide)

/-- **Composition-series non-normal Cayley witness on $S_4$ (`line 195`)**: instantiating
`compositionSeries_non_normal_cayley_of_not_normal_term` on `finFourCompositionSeries` yields a
connected undirected cubic non-normal Cayley graph on `Equiv.Perm (Fin 4)`. -/
theorem perm_fin_four_compositionSeries_non_normal_cayley_witness :
    let s := finFourCompositionSeries
    let S := subgroupConnSet (s ⟨1, by decide⟩) {Equiv.swap 0 1, Equiv.swap 1 2}
    Subgroup.IsCompositionSeries s ∧ ¬ (s ⟨1, by decide⟩).Normal ∧
      S⁻¹ = S ∧ (1 : Equiv.Perm (Fin 4)) ∉ S ∧ (SimpleGraph.rightCayley S).Connected ∧
      ColorGraph.ofSimpleGraph (SimpleGraph.rightCayley S) =
        ColorGraph.cayley _ (S.indicator (1 : Equiv.Perm (Fin 4) → ℂ)) ∧
      S.indicator (1 : Equiv.Perm (Fin 4) → ℂ) ∉
        TauCeti.ClassFunction ℂ (Equiv.Perm (Fin 4)) := by
  intro s S
  let i : Fin (s.length + 1) := ⟨1, by decide⟩
  let j : Fin s.length := ⟨3, by decide⟩
  let T : Set (Equiv.Perm (Fin 4)) := {Equiv.swap 0 1, Equiv.swap 1 2}
  have hTsym : T⁻¹ = T := by ext x; simp [T, Equiv.swap_inv]
  have hTdisj : Disjoint T (s j.castSucc : Set (Equiv.Perm (Fin 4))) := by
    change Disjoint T (alternatingGroup (Fin 4) : Set (Equiv.Perm (Fin 4)))
    rw [Set.disjoint_left]
    rintro x (rfl | rfl) hx <;>
      (rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup] at hx; exact absurd hx (by decide))
  have hTgen : s i ⊔ Subgroup.closure T = s.last := by
    let M := s i ⊔ Subgroup.closure T
    have hs01 : Equiv.swap (0 : Fin 4) 1 ∈ M :=
      Subgroup.mem_sup_right (Subgroup.subset_closure (Or.inl rfl))
    have hs12 : Equiv.swap (1 : Fin 4) 2 ∈ M :=
      Subgroup.mem_sup_right (Subgroup.subset_closure (Or.inr rfl))
    have hs23 : Equiv.swap (2 : Fin 4) 3 ∈ M := by
      have hd : Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3 ∈ M :=
        Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
      have hmul : (Equiv.swap (0 : Fin 4) 1)⁻¹ *
          (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3) = Equiv.swap (2 : Fin 4) 3 := by
        decide
      exact hmul ▸ M.mul_mem (M.inv_mem hs01) hd
    have hc : ZappaSzepProduct.permFinFourCycle ∈ M := by
      have hc_eq : Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 2 * Equiv.swap (2 : Fin 4) 3 =
          ZappaSzepProduct.permFinFourCycle := by
        ext x; fin_cases x <;>
          (simp only [Equiv.Perm.coe_mul, Function.comp_apply,
            ZappaSzepProduct.permFinFourCycle_apply]; decide)
      exact hc_eq ▸ M.mul_mem (M.mul_mem hs01 hs12) hs23
    have hK : ZappaSzepProduct.cycleFourSubgroup ≤ M := by
      rw [ZappaSzepProduct.cycleFourSubgroup_def, Subgroup.zpowers_le]; exact hc
    have hH : ZappaSzepProduct.stabThree ≤ M := by
      intro σ hσ; rw [ZappaSzepProduct.mem_stabThree_iff] at hσ
      have hs02 : Equiv.swap (0 : Fin 4) 2 ∈ M := by
        have heq : Equiv.swap (1 : Fin 4) 2 * Equiv.swap (0 : Fin 4) 1 *
            (Equiv.swap (1 : Fin 4) 2)⁻¹ = Equiv.swap (0 : Fin 4) 2 := by decide
        exact heq ▸ M.mul_mem (M.mul_mem hs12 hs01) (M.inv_mem hs12)
      have hcases : σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 2 ∨
          σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
        revert σ hσ; decide
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
      exacts [M.one_mem, hs01, hs12, hs02, M.mul_mem hs01 hs12, M.mul_mem hs12 hs01]
    have hsup :=
      ZappaSzepProduct.isComplement'_stabThree_cycleFourSubgroup.isFactorization.sup_eq_top
    exact top_unique (hsup ▸ sup_le hH hK)
  obtain ⟨hSinv, h1S, hconn, hcolor, hnotClass⟩ :=
    compositionSeries_non_normal_cayley_of_not_normal_term
      isCompositionSeries_finFourCompositionSeries not_normal_finFourCompositionSeries_one
      (j := j) rfl hTsym hTdisj hTgen
  exact ⟨isCompositionSeries_finFourCompositionSeries, not_normal_finFourCompositionSeries_one,
    hSinv, h1S, hconn, hcolor, hnotClass⟩

end ConcreteCompositionSeries

end Papers.arxiv_2504_04134

end
