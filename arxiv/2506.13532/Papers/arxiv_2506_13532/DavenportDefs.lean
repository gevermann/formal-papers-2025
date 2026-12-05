module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Kettinger, "A Generalized Davenport
   Constant of the Second Kind", arXiv:2506.13532, https://arxiv.org/abs/2506.13532. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteAbelian.Davenport
public import PaperLib.RingTheory.DedekindDomain.DavenportConstant
public import PaperLib.RingTheory.DedekindDomain.HalfFactorial
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Davenport Constants, Elasticity, and Generalized Davenport Constants

Foundational definitions and introductory identities for Jared Kettinger, *A Generalized Davenport
Constant of the Second Kind* (`arXiv:2506.13532v4`, Section 1):

1. Equivalence between the maximal minimal zero-sum sequence length `davenportConst` and the
   zero-sum-free threshold `davenportConstant` (Definitions 1.1 and 1.2).
2. Subgroup Davenport constants `addSubgroupDavenportConstant` and `mulSubgroupDavenportConstant`,
   with quotient symmetry $D_H(G) = D(G / H)$ (Section 1 group remark).
3. Exact-product characterizations of `factorizationLengths`, `elementElasticity`, and
   `monoidElasticity` (Definition 1.3).
4. `IsIrreducibleProd`, `IsSubsetProd`, `HasSubsetSubprod`, `HasUnitSubsetSubprod`,
   `generalizedDavenportConstant` $D_{\mathcal{O}}(R)$, and `closureDavenportConstant` $\bar{D}(A)$
   for atomic/commutative monoids (`v4` wording) and domains, with ring-isomorphism invariance
   (Definitions 1.6 and 1.7).

## Main declarations

* `davenportConst_eq_davenportConstant`, `davenportConst_additive_eq_davenportConstant`.
* `IsAddSubgroupSeq`, `HasAddSubgroupSubseq`, `addSubgroupDavenportConstant`,
  `addSubgroupDavenportConstant_eq_quotient`.
* `IsMulSubgroupSeq`, `HasMulSubgroupSubseq`, `mulSubgroupDavenportConstant`,
  `mulSubgroupDavenportConstant_eq_quotient`.
* `mem_factorizationLengths_iff_exists_prod_irreducible`,
  `elementElasticity_eq_iSup_prod_irreducible`, `monoidElasticity_eq_iSup_prod_irreducible`.
* `IsIrreducibleProd`, `IsSubsetProd`, `HasSubsetSubprod`, `HasUnitSubsetSubprod`,
  `generalizedDavenportConstant`, `closureDavenportConstant`,
  `ringEquiv_closureDavenportConstant_congr`.

## Source correspondence

* `arXiv:2506.13532v4`, Section 1, Definitions 1.1 & 1.2 (`main.tex` lines 486–494):
  `davenportConst_eq_davenportConstant`, `davenportConst_additive_eq_davenportConstant`.
* `arXiv:2506.13532v4`, Section 1, group remark (`main.tex` line 562):
  `IsAddSubgroupSeq`, `HasAddSubgroupSubseq`, `addSubgroupDavenportConstant`,
  `addSubgroupDavenportConstant_eq_quotient`, `IsMulSubgroupSeq`, `HasMulSubgroupSubseq`,
  `mulSubgroupDavenportConstant`, `mulSubgroupDavenportConstant_eq_quotient`.
* `arXiv:2506.13532v4`, Section 1, Definition 1.3 (`main.tex` lines 499–512):
  `mem_factorizationLengths_iff_exists_prod_irreducible`,
  `elementElasticity_eq_iSup_prod_irreducible`, `monoidElasticity_eq_iSup_prod_irreducible`.
* `arXiv:2506.13532v4`, Section 1, Definitions 1.6 & 1.7 (`main.tex` lines 545–558,
  atomic/commutative monoids in `v4` wording):
  `IsIrreducibleProd`, `IsSubsetProd`, `HasSubsetSubprod`, `HasUnitSubsetSubprod`,
  `generalizedDavenportConstant`, `closureDavenportConstant`,
  `ringEquiv_closureDavenportConstant_congr`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_13532

open scoped ENNReal

/-! ### 1. Equivalence of maximal minimal zero-sum length and zero-sum-free threshold -/

/-- In any finite additive abelian group `G`, the maximal length `davenportConst G` of a minimal
zero-sum sequence equals the least length `AddCommGroup.davenportConstant G` forcing a nonempty
zero-sum subsequence. -/
theorem davenportConst_eq_davenportConstant (G : Type*) [AddCommGroup G] [Finite G] :
    davenportConst G = AddCommGroup.davenportConstant G := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha⟩ := exists_isMinimalZeroSumSeq_davenportConst G
    have hpos : 1 ≤ davenportConst G := davenportConst_pos G
    let f : Fin (davenportConst G - 1) ↪ Fin (davenportConst G) :=
      ⟨fun i ↦ ⟨i.1, by omega⟩, fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)⟩
    have hfree : AddCommMonoid.IsZeroSumFree (a ∘ f) := by
      rw [AddCommMonoid.isZeroSumFree_iff]
      intro S hSne hSsum
      have huniv : S.map f = Finset.univ :=
        (isMinimalZeroSumSeq_iff_forall_nonempty_sum_eq_zero.mp ha).2
          (S.map f) (Finset.map_nonempty.mpr hSne) (by simpa [Finset.sum_map] using hSsum)
      have hmem : (⟨davenportConst G - 1, by omega⟩ : Fin (davenportConst G)) ∈ S.map f := by
        rw [huniv]; exact Finset.mem_univ _
      rcases Finset.mem_map.mp hmem with ⟨i, -, hi⟩
      have hval : i.1 = davenportConst G - 1 := congrArg Fin.val hi
      omega
    have := AddCommGroup.lt_davenportConstant_iff.mpr ⟨a ∘ f, hfree⟩; omega
  · rw [AddCommGroup.davenportConstant_le_iff (davenportConst_pos G)]
    intro g; rw [AddCommMonoid.not_isZeroSumFree_iff]
    exact hasZeroSumSubseq_of_davenportConst_le le_rfl g

/-- In any finite multiplicative abelian group `G`, `davenportConst (Additive G)` equals
`CommGroup.davenportConstant G`. -/
theorem davenportConst_additive_eq_davenportConstant (G : Type*) [CommGroup G] [Finite G] :
    davenportConst (Additive G) = CommGroup.davenportConstant G := by
  rw [CommGroup.davenportConstant_def]
  exact davenportConst_eq_davenportConstant (Additive G)

/-! ### 2. Subgroup Davenport constants and quotient symmetry -/

section AddSubgroupDavenportDefs

variable {G : Type*} [AddCommGroup G]

/-- A sequence `g : Fin n → G` is an `H`-sequence for `H : AddSubgroup G` if `∑ i, g i ∈ H`. -/
def IsAddSubgroupSeq (H : AddSubgroup G) {n : ℕ} (g : Fin n → G) : Prop := ∑ i, g i ∈ H

/-- Definitional unfolding of `IsAddSubgroupSeq`. -/
theorem isAddSubgroupSeq_def (H : AddSubgroup G) {n : ℕ} (g : Fin n → G) :
    IsAddSubgroupSeq H g = (∑ i, g i ∈ H) := by rfl

/-- Characterization of `IsAddSubgroupSeq`. -/
@[grind =] theorem isAddSubgroupSeq_iff {H : AddSubgroup G} {n : ℕ} {g : Fin n → G} :
    IsAddSubgroupSeq H g ↔ ∑ i, g i ∈ H := Iff.rfl

/-- A sequence `g : Fin n → G` has an `H`-subsequence if some nonempty `S` has
`∑ i ∈ S, g i ∈ H`. -/
def HasAddSubgroupSubseq (H : AddSubgroup G) {n : ℕ} (g : Fin n → G) : Prop :=
  ∃ S : Finset (Fin n), S.Nonempty ∧ ∑ i ∈ S, g i ∈ H

/-- Definitional unfolding of `HasAddSubgroupSubseq`. -/
theorem hasAddSubgroupSubseq_def (H : AddSubgroup G) {n : ℕ} (g : Fin n → G) :
    HasAddSubgroupSubseq H g = ∃ S : Finset (Fin n), S.Nonempty ∧ ∑ i ∈ S, g i ∈ H := by rfl

/-- Characterization of `HasAddSubgroupSubseq`. -/
@[grind =] theorem hasAddSubgroupSubseq_iff {H : AddSubgroup G} {n : ℕ} {g : Fin n → G} :
    HasAddSubgroupSubseq H g ↔ ∃ S : Finset (Fin n), S.Nonempty ∧ ∑ i ∈ S, g i ∈ H := Iff.rfl

/-- A sequence `g : Fin n → G` has an `H`-subsequence iff its quotient projection fails to be
zero-sum-free. -/
theorem hasAddSubgroupSubseq_iff_not_isZeroSumFree_quotient {H : AddSubgroup G} {n : ℕ}
    {g : Fin n → G} :
    HasAddSubgroupSubseq H g ↔
      ¬ AddCommMonoid.IsZeroSumFree (fun i ↦ QuotientAddGroup.mk' H (g i)) := by
  rw [hasAddSubgroupSubseq_iff, AddCommMonoid.not_isZeroSumFree_iff]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
  rw [← map_sum, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]

/-- The subgroup Davenport constant $D_H(G)$ of an additive subgroup `H ≤ G`: the least positive
integer `d` such that every sequence `g : Fin d → G` admits a nonempty `H`-subsequence. -/
noncomputable def addSubgroupDavenportConstant (H : AddSubgroup G) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∀ g : Fin d → G, HasAddSubgroupSubseq H g}

/-- Definitional unfolding of `addSubgroupDavenportConstant`. -/
theorem addSubgroupDavenportConstant_def (H : AddSubgroup G) :
    addSubgroupDavenportConstant H =
      sInf {d : ℕ | 0 < d ∧ ∀ g : Fin d → G, HasAddSubgroupSubseq H g} := by rfl

end AddSubgroupDavenportDefs

section AddSubgroupDavenportFinite

variable {G : Type*} [AddCommGroup G] [Finite G]

private lemma addSubgroupDavenportSet_nonempty (H : AddSubgroup G) :
    {d : ℕ | 0 < d ∧ ∀ g : Fin d → G, HasAddSubgroupSubseq H g}.Nonempty :=
  ⟨AddCommGroup.davenportConstant (G ⧸ H), AddCommGroup.davenportConstant_pos (G ⧸ H), fun _ ↦
    hasAddSubgroupSubseq_iff_not_isZeroSumFree_quotient.mpr
      (AddCommGroup.not_isZeroSumFree_of_davenportConstant_le le_rfl _)⟩

/-- The subgroup Davenport constant of an additive subgroup of a finite abelian group is
positive. -/
theorem addSubgroupDavenportConstant_pos (H : AddSubgroup G) :
    0 < addSubgroupDavenportConstant H :=
  (Nat.sInf_mem (addSubgroupDavenportSet_nonempty H)).1

/-- For `0 < d`, `addSubgroupDavenportConstant H ≤ d` iff every length-`d` sequence has a
nonempty `H`-subsequence. -/
theorem addSubgroupDavenportConstant_le_iff {H : AddSubgroup G} {d : ℕ} (hd : 0 < d) :
    addSubgroupDavenportConstant H ≤ d ↔ ∀ g : Fin d → G, HasAddSubgroupSubseq H g := by
  refine ⟨fun hle g ↦ ?_, fun h ↦ Nat.sInf_le ⟨hd, h⟩⟩
  have hmem : ∀ g' : Fin (addSubgroupDavenportConstant H) → G, HasAddSubgroupSubseq H g' :=
    (Nat.sInf_mem (addSubgroupDavenportSet_nonempty H)).2
  obtain ⟨S, hSne, hSmem⟩ := hmem (g ∘ Fin.castLE hle)
  refine ⟨S.map ⟨Fin.castLE hle, Fin.castLE_injective hle⟩, Finset.map_nonempty.mpr hSne, ?_⟩
  rw [Finset.sum_map]; exact hSmem

/-- Strict lower-bound characterization: `n < addSubgroupDavenportConstant H` iff some length-`n`
sequence in `G` has no nonempty `H`-subsequence. -/
theorem lt_addSubgroupDavenportConstant_iff {H : AddSubgroup G} {n : ℕ} :
    n < addSubgroupDavenportConstant H ↔ ∃ g : Fin n → G, ¬ HasAddSubgroupSubseq H g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ ↦ ⟨Fin.elim0, fun ⟨_, ⟨i, _⟩, _⟩ ↦ i.elim0⟩,
      fun _ ↦ addSubgroupDavenportConstant_pos H⟩
  · rw [← not_le, addSubgroupDavenportConstant_le_iff hn]; push Not; rfl

/-- Quotient symmetry for finite additive abelian groups: `D_H(G) = D(G / H)`. -/
theorem addSubgroupDavenportConstant_eq_quotient (H : AddSubgroup G) :
    addSubgroupDavenportConstant H = AddCommGroup.davenportConstant (G ⧸ H) := by
  refine le_antisymm ?_ ?_
  · rw [addSubgroupDavenportConstant_le_iff (AddCommGroup.davenportConstant_pos (G ⧸ H))]
    intro g; rw [hasAddSubgroupSubseq_iff_not_isZeroSumFree_quotient]
    exact AddCommGroup.not_isZeroSumFree_of_davenportConstant_le le_rfl _
  · rw [AddCommGroup.davenportConstant_le_iff (addSubgroupDavenportConstant_pos H)]
    intro q; choose g hg using fun i ↦ QuotientAddGroup.mk'_surjective H (q i)
    have hsub :=
      (addSubgroupDavenportConstant_le_iff (addSubgroupDavenportConstant_pos H)).mp le_rfl g
    rw [hasAddSubgroupSubseq_iff_not_isZeroSumFree_quotient] at hsub; simpa only [hg] using hsub

end AddSubgroupDavenportFinite

section MulSubgroupDavenportDefs

variable {G : Type*} [CommGroup G]

/-- A sequence `g : Fin n → G` is an `H`-sequence for `H : Subgroup G` if `∏ i, g i ∈ H`. -/
def IsMulSubgroupSeq (H : Subgroup G) {n : ℕ} (g : Fin n → G) : Prop := ∏ i, g i ∈ H

/-- Definitional unfolding of `IsMulSubgroupSeq`. -/
theorem isMulSubgroupSeq_def (H : Subgroup G) {n : ℕ} (g : Fin n → G) :
    IsMulSubgroupSeq H g = (∏ i, g i ∈ H) := by rfl

/-- Characterization of `IsMulSubgroupSeq`. -/
@[grind =] theorem isMulSubgroupSeq_iff {H : Subgroup G} {n : ℕ} {g : Fin n → G} :
    IsMulSubgroupSeq H g ↔ ∏ i, g i ∈ H := Iff.rfl

/-- A sequence `g : Fin n → G` has an `H`-subsequence if some nonempty `S` has
`∏ i ∈ S, g i ∈ H`. -/
def HasMulSubgroupSubseq (H : Subgroup G) {n : ℕ} (g : Fin n → G) : Prop :=
  ∃ S : Finset (Fin n), S.Nonempty ∧ ∏ i ∈ S, g i ∈ H

/-- Definitional unfolding of `HasMulSubgroupSubseq`. -/
theorem hasMulSubgroupSubseq_def (H : Subgroup G) {n : ℕ} (g : Fin n → G) :
    HasMulSubgroupSubseq H g = ∃ S : Finset (Fin n), S.Nonempty ∧ ∏ i ∈ S, g i ∈ H := by rfl

/-- Characterization of `HasMulSubgroupSubseq`. -/
@[grind =] theorem hasMulSubgroupSubseq_iff {H : Subgroup G} {n : ℕ} {g : Fin n → G} :
    HasMulSubgroupSubseq H g ↔ ∃ S : Finset (Fin n), S.Nonempty ∧ ∏ i ∈ S, g i ∈ H := Iff.rfl

/-- A sequence `g : Fin n → G` has an `H`-subsequence iff its quotient projection fails to be
one-product-free. -/
theorem hasMulSubgroupSubseq_iff_not_isOneProdFree_quotient {H : Subgroup G} {n : ℕ}
    {g : Fin n → G} :
    HasMulSubgroupSubseq H g ↔
      ¬ CommMonoid.IsOneProdFree (fun i ↦ QuotientGroup.mk' H (g i)) := by
  rw [hasMulSubgroupSubseq_iff, CommMonoid.not_isOneProdFree_iff]
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
  rw [← map_prod, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

/-- The subgroup Davenport constant $D_H(G)$ of a subgroup `H ≤ G`: the least positive integer
`d` such that every sequence `g : Fin d → G` admits a nonempty `H`-subsequence. -/
noncomputable def mulSubgroupDavenportConstant (H : Subgroup G) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∀ g : Fin d → G, HasMulSubgroupSubseq H g}

/-- Definitional unfolding of `mulSubgroupDavenportConstant`. -/
theorem mulSubgroupDavenportConstant_def (H : Subgroup G) :
    mulSubgroupDavenportConstant H =
      sInf {d : ℕ | 0 < d ∧ ∀ g : Fin d → G, HasMulSubgroupSubseq H g} := by rfl

end MulSubgroupDavenportDefs

section MulSubgroupDavenportFinite

variable {G : Type*} [CommGroup G] [Finite G]

private lemma mulSubgroupDavenportSet_nonempty (H : Subgroup G) :
    {d : ℕ | 0 < d ∧ ∀ g : Fin d → G, HasMulSubgroupSubseq H g}.Nonempty :=
  ⟨CommGroup.davenportConstant (G ⧸ H), CommGroup.davenportConstant_pos (G ⧸ H), fun _ ↦
    hasMulSubgroupSubseq_iff_not_isOneProdFree_quotient.mpr
      (CommGroup.not_isOneProdFree_of_davenportConstant_le le_rfl _)⟩

/-- The subgroup Davenport constant of a subgroup of a finite multiplicative abelian group is
positive. -/
theorem mulSubgroupDavenportConstant_pos (H : Subgroup G) :
    0 < mulSubgroupDavenportConstant H :=
  (Nat.sInf_mem (mulSubgroupDavenportSet_nonempty H)).1

/-- For `0 < d`, `mulSubgroupDavenportConstant H ≤ d` iff every length-`d` sequence has a
nonempty `H`-subsequence. -/
theorem mulSubgroupDavenportConstant_le_iff {H : Subgroup G} {d : ℕ} (hd : 0 < d) :
    mulSubgroupDavenportConstant H ≤ d ↔ ∀ g : Fin d → G, HasMulSubgroupSubseq H g := by
  refine ⟨fun hle g ↦ ?_, fun h ↦ Nat.sInf_le ⟨hd, h⟩⟩
  have hmem : ∀ g' : Fin (mulSubgroupDavenportConstant H) → G, HasMulSubgroupSubseq H g' :=
    (Nat.sInf_mem (mulSubgroupDavenportSet_nonempty H)).2
  obtain ⟨S, hSne, hSmem⟩ := hmem (g ∘ Fin.castLE hle)
  refine ⟨S.map ⟨Fin.castLE hle, Fin.castLE_injective hle⟩, Finset.map_nonempty.mpr hSne, ?_⟩
  rw [Finset.prod_map]; exact hSmem

/-- Strict lower-bound characterization: `n < mulSubgroupDavenportConstant H` iff some length-`n`
sequence in `G` has no nonempty `H`-subsequence. -/
theorem lt_mulSubgroupDavenportConstant_iff {H : Subgroup G} {n : ℕ} :
    n < mulSubgroupDavenportConstant H ↔ ∃ g : Fin n → G, ¬ HasMulSubgroupSubseq H g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ ↦ ⟨Fin.elim0, fun ⟨_, ⟨i, _⟩, _⟩ ↦ i.elim0⟩,
      fun _ ↦ mulSubgroupDavenportConstant_pos H⟩
  · rw [← not_le, mulSubgroupDavenportConstant_le_iff hn]; push Not; rfl

/-- Quotient symmetry for finite multiplicative abelian groups: `D_H(G) = D(G / H)`. -/
theorem mulSubgroupDavenportConstant_eq_quotient (H : Subgroup G) :
    mulSubgroupDavenportConstant H = CommGroup.davenportConstant (G ⧸ H) := by
  refine le_antisymm ?_ ?_
  · rw [mulSubgroupDavenportConstant_le_iff (CommGroup.davenportConstant_pos (G ⧸ H))]
    intro g; rw [hasMulSubgroupSubseq_iff_not_isOneProdFree_quotient]
    exact CommGroup.not_isOneProdFree_of_davenportConstant_le le_rfl _
  · rw [CommGroup.davenportConstant_le_iff (mulSubgroupDavenportConstant_pos H)]
    intro q; choose g hg using fun i ↦ QuotientGroup.mk'_surjective H (q i)
    have hsub :=
      (mulSubgroupDavenportConstant_le_iff (mulSubgroupDavenportConstant_pos H)).mp le_rfl g
    rw [hasMulSubgroupSubseq_iff_not_isOneProdFree_quotient] at hsub; simpa only [hg] using hsub

end MulSubgroupDavenportFinite

/-! ### 3. Exact-product characterizations of factorization lengths and elasticity -/

section ExactProductElasticity

/-- For any nonunit `r` in a commutative monoid `R`, `n ∈ factorizationLengths r` if and only if
`r` equals an exact product `∏ i : Fin n, α i` of `n` irreducible elements of `R`. -/
theorem mem_factorizationLengths_iff_exists_prod_irreducible {R : Type*} [CommMonoid R] {r : R}
    (hr : ¬ IsUnit r) {n : ℕ} :
    n ∈ factorizationLengths r ↔
      ∃ α : Fin n → R, (∀ i, Irreducible (α i)) ∧ ∏ i, α i = r := by
  rw [mem_factorizationLengths_iff]
  refine ⟨?_, fun ⟨α, hα, hprod⟩ ↦ ⟨(Finset.univ : Finset (Fin n)).val.map α, ⟨fun x hx ↦ ?_, ?_⟩,
    by simp⟩⟩
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (hL.ne_zero_of_not_isUnit hr)
    obtain ⟨L', rfl⟩ := Multiset.exists_cons_of_mem ha
    obtain ⟨u, hu⟩ := hL.2
    let l : List R := L'.toList
    let e : Fin (a ::ₘ L').card ≃ Fin (l.length + 1) := finCongr (by simp [l])
    let α' : Fin (l.length + 1) → R := Fin.cons (a * (u : R)) (fun i : Fin l.length ↦ l.get i)
    refine ⟨α' ∘ e, fun i ↦ ?_, ?_⟩
    · dsimp only [Function.comp_apply]
      refine Fin.cases ?_ (fun j ↦ ?_) (e i)
      · exact (associated_mul_unit_left a u u.isUnit).symm.irreducible
          (hL.1 a (Multiset.mem_cons_self a L'))
      · exact hL.1 (l.get j)
          (Multiset.mem_cons_of_mem (Multiset.mem_toList.mp (List.get_mem l j)))
    · have hprod1 : ∏ i, α' (e i) = ∏ j, α' j := Fintype.prod_equiv e _ _ (fun _ ↦ rfl)
      have hprod_l : ∏ j : Fin l.length, l.get j = L'.prod := by
        have hlist : (Finset.univ : Finset (Fin l.length)).val.map l.get = (l : Multiset R) := by
          change (↑(List.finRange l.length) : Multiset _).map l.get = (l : Multiset R)
          rw [Multiset.map_coe, List.map_get_finRange]
        change ((Finset.univ : Finset (Fin l.length)).val.map l.get).prod = L'.prod
        rw [hlist, Multiset.coe_toList]
      rw [Function.comp_def, hprod1, Fin.prod_univ_succ]
      simp only [α', Fin.cons_zero, Fin.cons_succ, hprod_l]
      rw [mul_right_comm, ← Multiset.prod_cons, hu]
  · rcases Multiset.mem_map.mp hx with ⟨i, -, rfl⟩; exact hα i
  · change Associated (∏ i, α i) r; rw [hprod]

/-- For any nonunit `r` in a commutative monoid `R`, `elementElasticity r` is the supremum of
ratios `n / m` over all pairs of exact irreducible factorizations of `r`. -/
theorem elementElasticity_eq_iSup_prod_irreducible {R : Type*} [CommMonoid R] {r : R}
    (hr : ¬ IsUnit r) :
    elementElasticity r =
      ⨆ (n : ℕ) (m : ℕ)
        (_ : ∃ (α : Fin n → R) (β : Fin m → R),
          (∀ i, Irreducible (α i)) ∧ (∀ j, Irreducible (β j)) ∧
            ∏ i, α i = r ∧ ∏ j, β j = r),
        (n : ℝ≥0∞) / (m : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · rw [elementElasticity_le_iff]; intro n hn m hm
    obtain ⟨α, hα, hαp⟩ := (mem_factorizationLengths_iff_exists_prod_irreducible hr).mp hn
    obtain ⟨β, hβ, hβp⟩ := (mem_factorizationLengths_iff_exists_prod_irreducible hr).mp hm
    exact le_iSup_of_le n <| le_iSup_of_le m <| le_iSup_of_le ⟨α, β, hα, hβ, hαp, hβp⟩ le_rfl
  · refine iSup_le fun n ↦ iSup_le fun m ↦ iSup_le fun ⟨α, β, hα, hβ, hαp, hβp⟩ ↦
      div_le_elementElasticity
        ((mem_factorizationLengths_iff_exists_prod_irreducible hr).mpr ⟨α, hα, hαp⟩)
        ((mem_factorizationLengths_iff_exists_prod_irreducible hr).mpr ⟨β, hβ, hβp⟩)

/-- In any nontrivial zero-divisor-free commutative monoid with zero `R`, `monoidElasticity R`
equals the supremum of ratios `n / m` over all equal nonempty products of `n` and `m` irreducibles
in `R`. -/
theorem monoidElasticity_eq_iSup_prod_irreducible {R : Type*} [CommMonoidWithZero R]
    [NoZeroDivisors R] [Nontrivial R] :
    monoidElasticity R =
      ⨆ (n : ℕ) (m : ℕ)
        (_ : ∃ (α : Fin n → R) (β : Fin m → R),
          0 < n ∧ 0 < m ∧ (∀ i, Irreducible (α i)) ∧ (∀ j, Irreducible (β j)) ∧
            ∏ i, α i = ∏ j, β j),
        (n : ℝ≥0∞) / (m : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · rw [monoidElasticity_le_iff]; intro x _ hxu
    rw [elementElasticity_le_iff]; intro n hn m hm
    obtain ⟨α, hα, hαp⟩ := (mem_factorizationLengths_iff_exists_prod_irreducible hxu).mp hn
    obtain ⟨β, hβ, hβp⟩ := (mem_factorizationLengths_iff_exists_prod_irreducible hxu).mp hm
    exact le_iSup_of_le n <| le_iSup_of_le m <| le_iSup_of_le ⟨α, β,
      pos_of_mem_factorizationLengths hxu hn, pos_of_mem_factorizationLengths hxu hm,
      hα, hβ, hαp.trans hβp.symm⟩ le_rfl
  · refine iSup_le fun n ↦ iSup_le fun m ↦ iSup_le fun ⟨α, β, hn_pos, _, hα, hβ, heq⟩ ↦ ?_
    set x : R := ∏ i, α i
    have hx0 : x ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hα i).ne_zero
    have hxu : ¬ IsUnit x := fun hu ↦
      (hα ⟨0, hn_pos⟩).not_isUnit
        (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem α (Finset.mem_univ _)) hu)
    exact (div_le_elementElasticity
      ((mem_factorizationLengths_iff_exists_prod_irreducible hxu).mpr ⟨α, hα, rfl⟩)
      ((mem_factorizationLengths_iff_exists_prod_irreducible hxu).mpr ⟨β, hβ, heq.symm⟩)).trans
        (elementElasticity_le_monoidElasticity hx0 hxu)

end ExactProductElasticity

/-! ### 4. Generalized Davenport constant $D_{\mathcal{O}}(R)$ and $\bar{D}(A)$ -/

section GeneralizedDavenport

/-- A finite tuple `π : Fin n → R` is an *`R`-product* if every entry `π i` is irreducible. -/
def IsIrreducibleProd {R : Type*} [Monoid R] {n : ℕ} (π : Fin n → R) : Prop :=
  ∀ i, Irreducible (π i)

/-- Definitional unfolding of `IsIrreducibleProd`. -/
theorem isIrreducibleProd_def {R : Type*} [Monoid R] {n : ℕ} (π : Fin n → R) :
    IsIrreducibleProd π = ∀ i, Irreducible (π i) := by rfl

/-- Characterization of `IsIrreducibleProd`. -/
@[grind =] theorem isIrreducibleProd_iff {R : Type*} [Monoid R] {n : ℕ} {π : Fin n → R} :
    IsIrreducibleProd π ↔ ∀ i, Irreducible (π i) := Iff.rfl

/-- Precomposing an irreducible product with any index map preserves `IsIrreducibleProd`. -/
theorem IsIrreducibleProd.comp {R : Type*} [Monoid R] {m n : ℕ} {π : Fin n → R}
    (hπ : IsIrreducibleProd π) (f : Fin m → Fin n) : IsIrreducibleProd (π ∘ f) :=
  fun i ↦ hπ (f i)

/-- Multiplicative equivalences preserve and reflect `IsIrreducibleProd`. -/
@[simp] theorem mulEquiv_isIrreducibleProd_comp_iff {R S : Type*} [Monoid R] [Monoid S]
    (e : R ≃* S) {n : ℕ} {π : Fin n → R} : IsIrreducibleProd (e ∘ π) ↔ IsIrreducibleProd π := by
  simp only [isIrreducibleProd_iff, Function.comp_apply, MulEquiv.irreducible_iff]

/-- A finite tuple `π : Fin n → R` is an *`O`-product* if `IsIrreducibleProd π` and
`∏ i, π i ∈ O`. -/
def IsSubsetProd {R : Type*} [CommMonoid R] (O : Set R) {n : ℕ} (π : Fin n → R) : Prop :=
  IsIrreducibleProd π ∧ ∏ i, π i ∈ O

/-- Definitional unfolding of `IsSubsetProd`. -/
theorem isSubsetProd_def {R : Type*} [CommMonoid R] (O : Set R) {n : ℕ} (π : Fin n → R) :
    IsSubsetProd O π = (IsIrreducibleProd π ∧ ∏ i, π i ∈ O) := by rfl

/-- Characterization of `IsSubsetProd`. -/
@[grind =] theorem isSubsetProd_iff {R : Type*} [CommMonoid R] {O : Set R} {n : ℕ}
    {π : Fin n → R} : IsSubsetProd O π ↔ IsIrreducibleProd π ∧ ∏ i, π i ∈ O := Iff.rfl

/-- Multiplicative equivalences preserve and reflect `IsSubsetProd` along `e '' O`. -/
@[simp] theorem mulEquiv_isSubsetProd_image_comp_iff {R S : Type*} [CommMonoid R] [CommMonoid S]
    (e : R ≃* S) {O : Set R} {n : ℕ} {π : Fin n → R} :
    IsSubsetProd (e '' O) (e ∘ π) ↔ IsSubsetProd O π := by
  simp only [isSubsetProd_iff, mulEquiv_isIrreducibleProd_comp_iff, Function.comp_apply,
    ← map_prod, Set.mem_image, e.injective.eq_iff, exists_eq_right]

/-- A finite tuple `π : Fin n → R` has an *`O`-subproduct* if some nonempty `S` satisfies
`∏ i ∈ S, π i ∈ O`. -/
def HasSubsetSubprod {R : Type*} [CommMonoid R] (O : Set R) {n : ℕ} (π : Fin n → R) : Prop :=
  ∃ S : Finset (Fin n), S.Nonempty ∧ ∏ i ∈ S, π i ∈ O

/-- Definitional unfolding of `HasSubsetSubprod`. -/
theorem hasSubsetSubprod_def {R : Type*} [CommMonoid R] (O : Set R) {n : ℕ} (π : Fin n → R) :
    HasSubsetSubprod O π = ∃ S : Finset (Fin n), S.Nonempty ∧ ∏ i ∈ S, π i ∈ O := by rfl

/-- Characterization of `HasSubsetSubprod`. -/
@[grind =] theorem hasSubsetSubprod_iff {R : Type*} [CommMonoid R] {O : Set R} {n : ℕ}
    {π : Fin n → R} :
    HasSubsetSubprod O π ↔ ∃ S : Finset (Fin n), S.Nonempty ∧ ∏ i ∈ S, π i ∈ O := Iff.rfl

/-- The empty tuple `Fin 0 → R` has no nonempty `O`-subproduct. -/
@[simp] theorem not_hasSubsetSubprod_zero {R : Type*} [CommMonoid R] (O : Set R) (π : Fin 0 → R) :
    ¬ HasSubsetSubprod O π := fun ⟨_, ⟨i, _⟩, _⟩ ↦ i.elim0

/-- Lifting an `O`-subproduct along an injective index map. -/
theorem HasSubsetSubprod.of_comp_injective {R : Type*} [CommMonoid R] {O : Set R} {m n : ℕ}
    {π : Fin n → R} {f : Fin m → Fin n} (hf : Function.Injective f)
    (h : HasSubsetSubprod O (π ∘ f)) : HasSubsetSubprod O π := by
  rcases h with ⟨S, hSne, hSmem⟩
  refine ⟨S.map ⟨f, hf⟩, Finset.map_nonempty.mpr hSne, ?_⟩
  rw [Finset.prod_map]; exact hSmem

/-- Monotonicity of `HasSubsetSubprod` in the target subset `O`. -/
theorem HasSubsetSubprod.mono {R : Type*} [CommMonoid R] {O₁ O₂ : Set R} (hO : O₁ ⊆ O₂)
    {n : ℕ} {π : Fin n → R} (h : HasSubsetSubprod O₁ π) : HasSubsetSubprod O₂ π :=
  let ⟨S, hSne, hSmem⟩ := h; ⟨S, hSne, hO hSmem⟩

/-- Multiplicative equivalences preserve and reflect `HasSubsetSubprod` along `e '' O`. -/
@[simp] theorem mulEquiv_hasSubsetSubprod_image_comp_iff {R S : Type*} [CommMonoid R]
    [CommMonoid S] (e : R ≃* S) {O : Set R} {n : ℕ} {π : Fin n → R} :
    HasSubsetSubprod (e '' O) (e ∘ π) ↔ HasSubsetSubprod O π := by
  simp only [hasSubsetSubprod_iff, Function.comp_apply, ← map_prod, Set.mem_image,
    e.injective.eq_iff, exists_eq_right]

/-- A finite tuple `π : Fin n → R` has an *`O`-subproduct up to units* if there exist a unit
`u : Rˣ` and a nonempty `S ⊆ Fin n` with `(u : R) * ∏ i ∈ S, π i ∈ O`. -/
def HasUnitSubsetSubprod {R : Type*} [CommMonoid R] (O : Set R) {n : ℕ} (π : Fin n → R) : Prop :=
  ∃ (u : Rˣ) (S : Finset (Fin n)), S.Nonempty ∧ (u : R) * ∏ i ∈ S, π i ∈ O

/-- Definitional unfolding of `HasUnitSubsetSubprod`. -/
theorem hasUnitSubsetSubprod_def {R : Type*} [CommMonoid R] (O : Set R) {n : ℕ} (π : Fin n → R) :
    HasUnitSubsetSubprod O π =
      ∃ (u : Rˣ) (S : Finset (Fin n)), S.Nonempty ∧ (u : R) * ∏ i ∈ S, π i ∈ O := by rfl

/-- Characterization of `HasUnitSubsetSubprod`. -/
@[grind =] theorem hasUnitSubsetSubprod_iff {R : Type*} [CommMonoid R] {O : Set R} {n : ℕ}
    {π : Fin n → R} :
    HasUnitSubsetSubprod O π ↔
      ∃ (u : Rˣ) (S : Finset (Fin n)), S.Nonempty ∧ (u : R) * ∏ i ∈ S, π i ∈ O := Iff.rfl

/-- Every `O`-subproduct is an `O`-subproduct up to units (taking `u = 1`). -/
theorem HasSubsetSubprod.hasUnitSubsetSubprod {R : Type*} [CommMonoid R] {O : Set R} {n : ℕ}
    {π : Fin n → R} (h : HasSubsetSubprod O π) : HasUnitSubsetSubprod O π :=
  let ⟨S, hSne, hSmem⟩ := h; ⟨1, S, hSne, by simpa using hSmem⟩

/-- Lifting an `O`-subproduct up to units along an injective index map. -/
theorem HasUnitSubsetSubprod.of_comp_injective {R : Type*} [CommMonoid R] {O : Set R} {m n : ℕ}
    {π : Fin n → R} {f : Fin m → Fin n} (hf : Function.Injective f)
    (h : HasUnitSubsetSubprod O (π ∘ f)) : HasUnitSubsetSubprod O π := by
  rcases h with ⟨u, S, hSne, hSmem⟩
  refine ⟨u, S.map ⟨f, hf⟩, Finset.map_nonempty.mpr hSne, ?_⟩
  rw [Finset.prod_map]; exact hSmem

/-- Multiplicative equivalences preserve and reflect `HasUnitSubsetSubprod` along `e '' O`. -/
@[simp] theorem mulEquiv_hasUnitSubsetSubprod_image_comp_iff {R S : Type*} [CommMonoid R]
    [CommMonoid S] (e : R ≃* S) {O : Set R} {n : ℕ} {π : Fin n → R} :
    HasUnitSubsetSubprod (e '' O) (e ∘ π) ↔ HasUnitSubsetSubprod O π := by
  simp only [hasUnitSubsetSubprod_iff, Function.comp_apply]
  refine ⟨fun ⟨v, T, hTne, x, hxO, hx⟩ ↦ ⟨Units.map e.symm.toMonoidHom v, T, hTne, ?_⟩,
    fun ⟨u, T, hTne, hTmem⟩ ↦ ⟨Units.map e.toMonoidHom u, T, hTne, (u : R) * ∏ i ∈ T, π i, hTmem,
      by simp [map_mul, map_prod]⟩⟩
  have h1 := congrArg e.symm hx
  simp only [MulEquiv.symm_apply_apply, map_mul, map_prod] at h1
  change e.symm (v : S) * ∏ i ∈ T, π i ∈ O; exact h1 ▸ hxO

/-- The *generalized Davenport constant* $D_{\mathcal{O}}(R) \in \mathbb{N} \cup \{\infty\}$ of a
commutative monoid `R` over `O ⊆ R`: the least `n` forcing every length-`n` irreducible product
in `R` to have a nonempty `O`-subproduct. -/
noncomputable def generalizedDavenportConstant {R : Type*} [CommMonoid R] (O : Set R) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ n : ℕ, d = n ∧ ∀ π : Fin n → R, IsIrreducibleProd π → HasSubsetSubprod O π}

/-- Definitional unfolding of `generalizedDavenportConstant`. -/
theorem generalizedDavenportConstant_def {R : Type*} [CommMonoid R] (O : Set R) :
    generalizedDavenportConstant O =
      sInf {d : ℕ∞ | ∃ n : ℕ, d = n ∧
        ∀ π : Fin n → R, IsIrreducibleProd π → HasSubsetSubprod O π} := by rfl

/-- Every subset `O` of a commutative monoid `R` satisfies `1 ≤ generalizedDavenportConstant O`. -/
theorem one_le_generalizedDavenportConstant {R : Type*} [CommMonoid R] (O : Set R) :
    1 ≤ generalizedDavenportConstant O := by
  rw [generalizedDavenportConstant_def]
  refine le_sInf fun d ⟨n, hd, hn⟩ ↦ ?_
  subst hd
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact (not_hasSubsetSubprod_zero O Fin.elim0 (hn Fin.elim0 fun i ↦ i.elim0)).elim
  · exact_mod_cast hpos

private lemma enat_sInf_mem_of_le_natCast {P : ℕ → Prop} {n : ℕ}
    (hle : sInf {d : ℕ∞ | ∃ m : ℕ, d = m ∧ P m} ≤ n) : ∃ m ≤ n, P m := by
  set S : Set ℕ∞ := {d : ℕ∞ | ∃ m : ℕ, d = m ∧ P m}
  have hSne : S.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact (ENat.natCast_lt_top n).not_ge ((by rw [hemp, sInf_empty] : sInf S = ⊤) ▸ hle)
  obtain ⟨m, hm_eq, hm⟩ := csInf_mem hSne
  exact ⟨m, by exact_mod_cast (hm_eq ▸ hle : (m : ℕ∞) ≤ n), hm⟩

/-- Upper-bound characterization: `generalizedDavenportConstant O ≤ n` iff every length-`n`
irreducible product in `R` admits a nonempty `O`-subproduct. -/
theorem generalizedDavenportConstant_le_natCast_iff {R : Type*} [CommMonoid R] {O : Set R}
    {n : ℕ} :
    generalizedDavenportConstant O ≤ n ↔
      ∀ π : Fin n → R, IsIrreducibleProd π → HasSubsetSubprod O π := by
  refine ⟨fun hle π hπ ↦ ?_, fun h ↦ sInf_le ⟨n, rfl, h⟩⟩
  obtain ⟨m, hmn, hm⟩ := enat_sInf_mem_of_le_natCast hle
  exact (hm (π ∘ Fin.castLE hmn) (hπ.comp _)).of_comp_injective (Fin.castLE_injective hmn)

/-- Strict lower-bound characterization: `(n : ℕ∞) < generalizedDavenportConstant O` iff some
length-`n` irreducible product in `R` has no nonempty `O`-subproduct. -/
theorem natCast_lt_generalizedDavenportConstant_iff {R : Type*} [CommMonoid R] {O : Set R}
    {n : ℕ} :
    (n : ℕ∞) < generalizedDavenportConstant O ↔
      ∃ π : Fin n → R, IsIrreducibleProd π ∧ ¬ HasSubsetSubprod O π := by
  rw [← not_le, generalizedDavenportConstant_le_natCast_iff]; push Not; rfl

/-- Infinitude characterization: `generalizedDavenportConstant O = ⊤` iff for every `n : ℕ` some
length-`n` irreducible product in `R` has no nonempty `O`-subproduct. -/
theorem generalizedDavenportConstant_eq_top_iff {R : Type*} [CommMonoid R] {O : Set R} :
    generalizedDavenportConstant O = ⊤ ↔
      ∀ n : ℕ, ∃ π : Fin n → R, IsIrreducibleProd π ∧ ¬ HasSubsetSubprod O π := by
  refine ⟨fun h n ↦ natCast_lt_generalizedDavenportConstant_iff.mp (h ▸ ENat.natCast_lt_top n),
    fun h ↦ eq_top_iff.mpr <| le_of_forall_lt fun x hx ↦ ?_⟩
  lift x to ℕ using hx.ne_top
  exact natCast_lt_generalizedDavenportConstant_iff.mpr (h x)

/-- Antitonicity of `generalizedDavenportConstant` in the subset `O`. -/
theorem generalizedDavenportConstant_antitone {R : Type*} [CommMonoid R] {O₁ O₂ : Set R}
    (hO : O₁ ⊆ O₂) : generalizedDavenportConstant O₂ ≤ generalizedDavenportConstant O₁ := by
  rw [generalizedDavenportConstant_def, generalizedDavenportConstant_def]
  exact sInf_le_sInf fun d ⟨n, hd, hn⟩ ↦ ⟨n, hd, fun π hπ ↦ (hn π hπ).mono hO⟩

/-- Multiplicative equivalences preserve `generalizedDavenportConstant` along subset images. -/
theorem mulEquiv_generalizedDavenportConstant_image {R S : Type*} [CommMonoid R] [CommMonoid S]
    (e : R ≃* S) (O : Set R) :
    generalizedDavenportConstant (e '' O) = generalizedDavenportConstant O := by
  rw [generalizedDavenportConstant_def, generalizedDavenportConstant_def]
  congr 1; ext d
  refine exists_congr fun n ↦ and_congr_right fun _ ↦ ⟨fun h π hπ ↦ ?_, fun h σ hσ ↦ ?_⟩
  · exact (mulEquiv_hasSubsetSubprod_image_comp_iff e).mp
      (h (e ∘ π) ((mulEquiv_isIrreducibleProd_comp_iff e).mpr hπ))
  · have h1 := h (e.symm ∘ σ) ((mulEquiv_isIrreducibleProd_comp_iff e.symm).mpr hσ)
    have hcomp : e ∘ (e.symm ∘ σ) = σ := funext fun i ↦ e.apply_symm_apply (σ i)
    rw [← hcomp]; exact (mulEquiv_hasSubsetSubprod_image_comp_iff e).mpr h1

/-- The *closure Davenport constant* $\bar{D}(A) := D_A(\bar{A}) \in \mathbb{N} \cup \{\infty\}$
of a commutative ring `A` inside its integral closure `integralClosure A (FractionRing A)`. -/
noncomputable def closureDavenportConstant (A : Type*) [CommRing A] : ℕ∞ :=
  generalizedDavenportConstant (Set.range (algebraMap A (integralClosure A (FractionRing A))))

/-- Definitional unfolding of `closureDavenportConstant`. -/
theorem closureDavenportConstant_def (A : Type*) [CommRing A] :
    closureDavenportConstant A =
      generalizedDavenportConstant
        (Set.range (algebraMap A (integralClosure A (FractionRing A)))) := by rfl

private lemma isIntegral_map_ringEquiv {A B K L : Type*} [CommRing A] [CommRing B]
    [CommRing K] [CommRing L] [Algebra A K] [Algebra B L] (h : A ≃+* B) (e : K ≃+* L)
    (hcomm : ∀ a : A, e (algebraMap A K a) = algebraMap B L (h a)) {x : K}
    (hx : IsIntegral A x) : IsIntegral B (e x) := by
  rcases hx with ⟨p, hpmonic, hpeval⟩
  refine ⟨p.map (h : A →+* B), hpmonic.map (h : A →+* B), ?_⟩
  have h1 := congrArg (e : K →+* L) hpeval
  rw [map_zero, Polynomial.hom_eval₂] at h1
  rw [Polynomial.eval₂_map]
  have hring : (e : K →+* L).comp (algebraMap A K) = (algebraMap B L).comp (h : A →+* B) := by
    ext a; exact hcomm a
  rwa [hring] at h1

/-- Ring isomorphisms between commutative rings preserve `closureDavenportConstant`. -/
theorem ringEquiv_closureDavenportConstant_congr {A B : Type*} [CommRing A]
    [CommRing B] (e : A ≃+* B) :
    closureDavenportConstant A = closureDavenportConstant B := by
  let eF : FractionRing A ≃+* FractionRing B := IsFractionRing.ringEquivOfRingEquiv e
  have hcomm : ∀ a : A, eF (algebraMap A (FractionRing A) a) =
      algebraMap B (FractionRing B) (e a) :=
    fun a ↦ IsFractionRing.ringEquivOfRingEquiv_algebraMap e a
  have hcomm_symm : ∀ b : B, eF.symm (algebraMap B (FractionRing B) b) =
      algebraMap A (FractionRing A) (e.symm b) := fun b ↦ by
    apply eF.injective; rw [RingEquiv.apply_symm_apply, hcomm, RingEquiv.apply_symm_apply]
  let eC : integralClosure A (FractionRing A) ≃+* integralClosure B (FractionRing B) :=
    { toFun := fun x ↦ ⟨eF x.1, isIntegral_map_ringEquiv e eF hcomm x.2⟩
      invFun := fun y ↦ ⟨eF.symm y.1, isIntegral_map_ringEquiv e.symm eF.symm hcomm_symm y.2⟩
      left_inv := fun x ↦ Subtype.ext (eF.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (eF.apply_symm_apply y.1)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul eF _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add eF _ _) }
  have himg : eC.toMulEquiv '' Set.range (algebraMap A (integralClosure A (FractionRing A))) =
      Set.range (algebraMap B (integralClosure B (FractionRing B))) := by
    ext y; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨e a, Subtype.ext ?_⟩, fun ⟨b, hb⟩ ↦ ⟨e.symm b, Subtype.ext ?_⟩⟩
    · simpa [eC, hcomm a] using congrArg Subtype.val ha
    · simpa [eC, hcomm (e.symm b)] using congrArg Subtype.val hb
  rw [closureDavenportConstant_def, closureDavenportConstant_def, ← himg,
    mulEquiv_generalizedDavenportConstant_image eC.toMulEquiv]

end GeneralizedDavenport

end Papers.arxiv_2506_13532
