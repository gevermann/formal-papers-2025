module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein, "$G$-systems and 4E Cognitive Science", arXiv:2501.04125 (2025-01-07, v1),
https://arxiv.org/abs/2501.04125. Original paper copyright (c) 2025 Vadim K. Weinstein, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
constructions, and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Logic.Equiv.Set
public import Papers.arxiv_2501_04125.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs

/-!
# Algebraic Laws and Closure of Coupled $G$-Systems

This module formalizes the algebraic laws of coupling and the closure theorem for restricted
coupled $G$-systems from Vadim K. Weinstein, *$G$-systems and 4E Cognitive Science*
(`arXiv:2501.04125v1`, `Coupling.tex`, Section 2 and Box 2):

1. **Commutativity and associativity of coupling** (Section 2, lines 438–439):
   `coupleCover_comm`, `coupleSet_comm`, `coupleCover_assoc`, and `coupleSet_assoc` (together with
   their additive counterparts via `@[to_additive]`).
2. **Pointwise interchange law** (Section 2, Lemma 1, lines 444–452):
   `coupleSet_mul_coupleSet` and `coupleCover_mul_coupleCover` (and additive forms).
3. **Pushout gluing equivalence** (Section 2, Box 2, lines 519–537):
   `gluingPushoutUnionEquiv` and `coupleGlue_reindex_unionEquiv`, identifying pushout coupling
   along the canonical overlap `X ∩ Y` with `coupleSet`.
4. **Closure of coupled invariant subsets** (Section 2, Lemma 2, lines 478–508):
   - `isClosedUnder_addCoupleSet_of_image_shift` / `isClosedUnder_addCoupleCover_of_image_shift`:
     general `[AddZeroClass G]` image-shift closure conditions without commutativity.
   - `isClosedUnder_addCoupleSet_of_cond1` / `isClosedUnder_addCoupleCover_of_cond1`:
     repaired Condition 1 (`h' ↦ h' + α(h)|_Y`) over `[AddCommMonoid G]`.
   - `isClosedUnder_addCoupleSet_of_cond2` / `isClosedUnder_addCoupleCover_of_cond2`:
     Condition 2 (closure under translation actions of $G^{X \cap Y}$).
   - `SubGSystem.addCoupleSetOfImageShift`, `SubGSystem.addCoupleSetOfCond1`,
     `SubGSystem.addCoupleSetOfCond2`, `SubGSystem.addCoupleCoverOfImageShift`,
     `SubGSystem.addCoupleCoverOfCond1`, `SubGSystem.addCoupleCoverOfCond2`.
   - `lemma2_literal_cond1_counterexample`: compiling counterexample showing the printed
     Condition 1 formula $\beta(\mathbf{h})\restriction_Y$ (line 487 of `Coupling.tex`) fails
     closure even on `Fin 1` over `ℤ`; see `README.md#formalization-notes`.
   - Concrete overlapping examples (`lemma2_cond1_witness`, `coupling_nontrivial_joint_witness`).

## Main declarations

* `Papers.arxiv_2501_04125.coupleCover_comm`, `Papers.arxiv_2501_04125.addCoupleCover_comm`,
  `Papers.arxiv_2501_04125.coupleSet_comm`, `Papers.arxiv_2501_04125.addCoupleSet_comm`
* `Papers.arxiv_2501_04125.coupleCover_assoc`, `Papers.arxiv_2501_04125.addCoupleCover_assoc`,
  `Papers.arxiv_2501_04125.coupleSet_assoc`, `Papers.arxiv_2501_04125.addCoupleSet_assoc`
* `Papers.arxiv_2501_04125.coupleSet_mul_coupleSet`,
  `Papers.arxiv_2501_04125.addCoupleSet_add_addCoupleSet`,
  `Papers.arxiv_2501_04125.coupleCover_mul_coupleCover`,
  `Papers.arxiv_2501_04125.addCoupleCover_add_addCoupleCover`
* `Papers.arxiv_2501_04125.gluingPushoutUnionEquiv`,
  `Papers.arxiv_2501_04125.coupleGlue_reindex_unionEquiv`
* `Papers.arxiv_2501_04125.isClosedUnder_addCoupleSet_of_cond1`,
  `Papers.arxiv_2501_04125.isClosedUnder_addCoupleSet_of_cond2`,
  `Papers.arxiv_2501_04125.isClosedUnder_addCoupleCover_of_cond1`,
  `Papers.arxiv_2501_04125.isClosedUnder_addCoupleCover_of_cond2`
* `Papers.arxiv_2501_04125.lemma2_literal_cond1_counterexample`,
  `Papers.arxiv_2501_04125.lemma2_cond1_witness`

## Source correspondence

* `Coupling.tex` (`arXiv:2501.04125v1`):
  - Section 2 (lines 438–439): `coupleCover_comm`, `coupleSet_comm`, `coupleCover_assoc`,
    `coupleSet_assoc`.
  - Section 2, Lemma 1 (lines 444–452): `coupleSet_mul_coupleSet`, `coupleCover_mul_coupleCover`.
  - Section 2, Lemma 2 (Closure Lemma, lines 478–508):
    `isClosedUnder_addCoupleSet_of_cond1`, `isClosedUnder_addCoupleSet_of_cond2`,
    `isClosedUnder_addCoupleCover_of_cond1`, `isClosedUnder_addCoupleCover_of_cond2`,
    `SubGSystem.addCoupleSetOfCond1`, `SubGSystem.addCoupleSetOfCond2`,
    `lemma2_literal_cond1_counterexample`, `lemma2_cond1_witness`.
  - Section 2, Box 2 (lines 519–537):
    `gluingPushoutUnionEquiv`, `coupleGlue_reindex_unionEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2501_04125

/-! ### 1. Commutativity and Associativity of Coupling -/

section AlgebraicLaws

variable {Z G : Type*}

/-- Coupling over a two-set cover is commutative when the underlying magma is commutative. -/
@[to_additive addCoupleCover_comm
/-- Additive coupling over a two-set cover is commutative when the underlying additive magma is
commutative. -/]
theorem coupleCover_comm [CommMagma G] (X Y : Set Z) (hcov : X ∪ Y = Set.univ)
    (hcov' : Y ∪ X = Set.univ) (α : GSystem G X) (β : GSystem G Y) :
    coupleCover X Y hcov α β = coupleCover Y X hcov' β α := by
  apply GSystem.ext_apply
  intro g z
  have hz : z ∈ X ∪ Y := by
    rw [hcov]
    exact Set.mem_univ z
  rcases hz with hx | hy
  · by_cases hy : z ∈ Y
    · have hxy : z ∈ X ∩ Y := ⟨hx, hy⟩
      have hyx : z ∈ Y ∩ X := ⟨hy, hx⟩
      rw [coupleCover_apply_of_mem_inter X Y hcov α β g hxy,
        coupleCover_apply_of_mem_inter Y X hcov' β α g hyx, mul_comm]
    · have hxy : z ∈ X \ Y := ⟨hx, hy⟩
      rw [coupleCover_apply_of_mem_sdiff X Y hcov α β g hxy,
        coupleCover_apply_of_mem_sdiff_right Y X hcov' β α g hxy]
  · by_cases hx : z ∈ X
    · have hxy : z ∈ X ∩ Y := ⟨hx, hy⟩
      have hyx : z ∈ Y ∩ X := ⟨hy, hx⟩
      rw [coupleCover_apply_of_mem_inter X Y hcov α β g hxy,
        coupleCover_apply_of_mem_inter Y X hcov' β α g hyx, mul_comm]
    · have hyx : z ∈ Y \ X := ⟨hy, hx⟩
      rw [coupleCover_apply_of_mem_sdiff_right X Y hcov α β g hyx,
        coupleCover_apply_of_mem_sdiff Y X hcov' β α g hyx]

/-- Coupling on `X ∪ Y` is commutative up to reindexing along `X ∪ Y = Y ∪ X` when `G` is
commutative. -/
@[to_additive addCoupleSet_comm
/-- Additive coupling on `X ∪ Y` is commutative up to reindexing along `X ∪ Y = Y ∪ X` when `G`
is commutative. -/]
theorem coupleSet_comm [CommMagma G] (X Y : Set Z) (α : GSystem G X) (β : GSystem G Y) :
    (coupleSet X Y α β).reindex (Set.equivOfEq (Set.union_comm X Y)) = coupleSet Y X β α := by
  apply GSystem.ext_apply
  intro g z
  rw [GSystem.reindex_step_apply]
  have hcompL : restrictLeft X Y (g ∘ ⇑(Set.equivOfEq (Set.union_comm X Y))) =
      restrictRight Y X g := rfl
  have hcompR : restrictRight X Y (g ∘ ⇑(Set.equivOfEq (Set.union_comm X Y))) =
      restrictLeft Y X g := rfl
  rcases z.2 with hy | hx
  · by_cases hx : z.1 ∈ X
    · have hxy : z.1 ∈ X ∩ Y := ⟨hx, hy⟩
      have hyx : z.1 ∈ Y ∩ X := ⟨hy, hx⟩
      have hz' : ((Set.equivOfEq (Set.union_comm X Y)).symm z).1 ∈ X ∩ Y := hxy
      rw [coupleSet_apply_of_mem_inter X Y α β _ hz',
        coupleSet_apply_of_mem_inter Y X β α g hyx, hcompL, hcompR, mul_comm]
      rfl
    · have hyx : z.1 ∈ Y \ X := ⟨hy, hx⟩
      have hz' : ((Set.equivOfEq (Set.union_comm X Y)).symm z).1 ∈ Y \ X := hyx
      rw [coupleSet_apply_of_mem_sdiff_right X Y α β _ hz',
        coupleSet_apply_of_mem_sdiff Y X β α g hyx, hcompR]
      rfl
  · by_cases hy : z.1 ∈ Y
    · have hxy : z.1 ∈ X ∩ Y := ⟨hx, hy⟩
      have hyx : z.1 ∈ Y ∩ X := ⟨hy, hx⟩
      have hz' : ((Set.equivOfEq (Set.union_comm X Y)).symm z).1 ∈ X ∩ Y := hxy
      rw [coupleSet_apply_of_mem_inter X Y α β _ hz',
        coupleSet_apply_of_mem_inter Y X β α g hyx, hcompL, hcompR, mul_comm]
      rfl
    · have hxy : z.1 ∈ X \ Y := ⟨hx, hy⟩
      have hz' : ((Set.equivOfEq (Set.union_comm X Y)).symm z).1 ∈ X \ Y := hxy
      rw [coupleSet_apply_of_mem_sdiff X Y α β _ hz',
        coupleSet_apply_of_mem_sdiff_right Y X β α g hxy, hcompL]
      rfl

@[to_additive addCoupleSet_assoc_pointwise]
private theorem coupleSet_assoc_pointwise [Semigroup G] (X Y W : Set Z)
    (α : GSystem G X) (β : GSystem G Y) (γ : GSystem G W)
    (gXYW : ↥((X ∪ Y) ∪ W) → G) (gX_YW : ↥(X ∪ (Y ∪ W)) → G)
    (hgX : restrictLeft X (Y ∪ W) gX_YW =
      restrictLeft X Y (restrictLeft (X ∪ Y) W gXYW))
    (hgY : restrictLeft Y W (restrictRight X (Y ∪ W) gX_YW) =
      restrictRight X Y (restrictLeft (X ∪ Y) W gXYW))
    (hgW : restrictRight Y W (restrictRight X (Y ∪ W) gX_YW) =
      restrictRight (X ∪ Y) W gXYW)
    {zL : ↥((X ∪ Y) ∪ W)} {zR : ↥(X ∪ (Y ∪ W))} (hz : zL.1 = zR.1) :
    (coupleSet (X ∪ Y) W (coupleSet X Y α β) γ).step gXYW zL =
      (coupleSet X (Y ∪ W) α (coupleSet Y W β γ)).step gX_YW zR := by
  by_cases hx : zR.1 ∈ X
  · have hxL : zL.1 ∈ X := hz ▸ hx
    have hxyL : zL.1 ∈ X ∪ Y := Or.inl hxL
    by_cases hy : zR.1 ∈ Y
    · have hyL : zL.1 ∈ Y := hz ▸ hy
      by_cases hw : zR.1 ∈ W
      · have hwL : zL.1 ∈ W := hz ▸ hw
        rw [coupleSet_apply_of_mem_inter (X ∪ Y) W _ _ gXYW ⟨hxyL, hwL⟩,
          coupleSet_apply_of_mem_inter X Y α β _ ⟨hxL, hyL⟩,
          coupleSet_apply_of_mem_inter X (Y ∪ W) _ _ gX_YW ⟨hx, Or.inl hy⟩,
          coupleSet_apply_of_mem_inter Y W β γ _ ⟨hy, hw⟩,
          mul_assoc, hgX, hgY, hgW]
        simp only [hz]
      · have hwL : zL.1 ∉ W := fun h ↦ hw (hz ▸ h)
        rw [coupleSet_apply_of_mem_sdiff (X ∪ Y) W _ _ gXYW ⟨hxyL, hwL⟩,
          coupleSet_apply_of_mem_inter X Y α β _ ⟨hxL, hyL⟩,
          coupleSet_apply_of_mem_inter X (Y ∪ W) _ _ gX_YW ⟨hx, Or.inl hy⟩,
          coupleSet_apply_of_mem_sdiff Y W β γ _ ⟨hy, hw⟩,
          hgX, hgY]
        simp only [hz]
    · have hyL : zL.1 ∉ Y := fun h ↦ hy (hz ▸ h)
      by_cases hw : zR.1 ∈ W
      · have hwL : zL.1 ∈ W := hz ▸ hw
        rw [coupleSet_apply_of_mem_inter (X ∪ Y) W _ _ gXYW ⟨hxyL, hwL⟩,
          coupleSet_apply_of_mem_sdiff X Y α β _ ⟨hxL, hyL⟩,
          coupleSet_apply_of_mem_inter X (Y ∪ W) _ _ gX_YW ⟨hx, Or.inr hw⟩,
          coupleSet_apply_of_mem_sdiff_right Y W β γ _ ⟨hw, hy⟩,
          hgX, hgW]
        simp only [hz]
      · have hwL : zL.1 ∉ W := fun h ↦ hw (hz ▸ h)
        have hyw : zR.1 ∉ Y ∪ W := fun h ↦ h.elim hy hw
        rw [coupleSet_apply_of_mem_sdiff (X ∪ Y) W _ _ gXYW ⟨hxyL, hwL⟩,
          coupleSet_apply_of_mem_sdiff X Y α β _ ⟨hxL, hyL⟩,
          coupleSet_apply_of_mem_sdiff X (Y ∪ W) _ _ gX_YW ⟨hx, hyw⟩,
          hgX]
        simp only [hz]
  · have hxL : zL.1 ∉ X := fun h ↦ hx (hz ▸ h)
    rcases zR.2 with hImpossible | hyw
    · exact False.elim (hx hImpossible)
    · rcases hyw with hy | hw
      · have hyL : zL.1 ∈ Y := hz ▸ hy
        have hxyL : zL.1 ∈ X ∪ Y := Or.inr hyL
        by_cases hw : zR.1 ∈ W
        · have hwL : zL.1 ∈ W := hz ▸ hw
          rw [coupleSet_apply_of_mem_inter (X ∪ Y) W _ _ gXYW ⟨hxyL, hwL⟩,
            coupleSet_apply_of_mem_sdiff_right X Y α β _ ⟨hyL, hxL⟩,
            coupleSet_apply_of_mem_sdiff_right X (Y ∪ W) _ _ gX_YW ⟨Or.inl hy, hx⟩,
            coupleSet_apply_of_mem_inter Y W β γ _ ⟨hy, hw⟩,
            hgY, hgW]
          simp only [hz]
        · have hwL : zL.1 ∉ W := fun h ↦ hw (hz ▸ h)
          rw [coupleSet_apply_of_mem_sdiff (X ∪ Y) W _ _ gXYW ⟨hxyL, hwL⟩,
            coupleSet_apply_of_mem_sdiff_right X Y α β _ ⟨hyL, hxL⟩,
            coupleSet_apply_of_mem_sdiff_right X (Y ∪ W) _ _ gX_YW ⟨Or.inl hy, hx⟩,
            coupleSet_apply_of_mem_sdiff Y W β γ _ ⟨hy, hw⟩,
            hgY]
          simp only [hz]
      · have hwL : zL.1 ∈ W := hz ▸ hw
        by_cases hy : zR.1 ∈ Y
        · have hyL : zL.1 ∈ Y := hz ▸ hy
          have hxyL : zL.1 ∈ X ∪ Y := Or.inr hyL
          rw [coupleSet_apply_of_mem_inter (X ∪ Y) W _ _ gXYW ⟨hxyL, hwL⟩,
            coupleSet_apply_of_mem_sdiff_right X Y α β _ ⟨hyL, hxL⟩,
            coupleSet_apply_of_mem_sdiff_right X (Y ∪ W) _ _ gX_YW ⟨Or.inl hy, hx⟩,
            coupleSet_apply_of_mem_inter Y W β γ _ ⟨hy, hw⟩,
            hgY, hgW]
          simp only [hz]
        · have hyL : zL.1 ∉ Y := fun h ↦ hy (hz ▸ h)
          have hxyL : zL.1 ∉ X ∪ Y := fun h ↦ h.elim hxL hyL
          rw [coupleSet_apply_of_mem_sdiff_right (X ∪ Y) W _ _ gXYW ⟨hwL, hxyL⟩,
            coupleSet_apply_of_mem_sdiff_right X (Y ∪ W) _ _ gX_YW ⟨Or.inr hw, hx⟩,
            coupleSet_apply_of_mem_sdiff_right Y W β γ _ ⟨hw, hy⟩,
            hgW]
          simp only [hz]

/-- Coupling on subsets is associative up to reindexing along `(X ∪ Y) ∪ W = X ∪ (Y ∪ W)` when
`G` is a semigroup. -/
@[to_additive addCoupleSet_assoc
/-- Additive coupling on subsets is associative up to reindexing along
`(X ∪ Y) ∪ W = X ∪ (Y ∪ W)` when `G` is an additive semigroup. -/]
theorem coupleSet_assoc [Semigroup G] (X Y W : Set Z) (α : GSystem G X) (β : GSystem G Y)
    (γ : GSystem G W) :
    (coupleSet (X ∪ Y) W (coupleSet X Y α β) γ).reindex
      (Set.equivOfEq (Set.union_assoc X Y W)) =
        coupleSet X (Y ∪ W) α (coupleSet Y W β γ) := by
  apply GSystem.ext_apply
  intro g z
  rw [GSystem.reindex_step_apply]
  exact coupleSet_assoc_pointwise X Y W α β γ
    (g ∘ ⇑(Set.equivOfEq (Set.union_assoc X Y W))) g rfl rfl rfl
    (by rfl : ((Set.equivOfEq (Set.union_assoc X Y W)).symm z).1 = z.1)

/-- Coupling over three-set covers is associative when `G` is a semigroup. -/
@[to_additive addCoupleCover_assoc
/-- Additive coupling over three-set covers is associative when `G` is an additive semigroup. -/]
theorem coupleCover_assoc [Semigroup G] (X Y W : Set Z)
    (hcov₁ : (X ∪ Y) ∪ W = Set.univ) (hcov₂ : X ∪ (Y ∪ W) = Set.univ)
    (α : GSystem G X) (β : GSystem G Y) (γ : GSystem G W) :
    coupleCover (X ∪ Y) W hcov₁ (coupleSet X Y α β) γ =
      coupleCover X (Y ∪ W) hcov₂ α (coupleSet Y W β γ) := by
  apply GSystem.ext_apply
  intro g z
  have hzL : z ∈ (X ∪ Y) ∪ W := by
    rw [hcov₁]
    exact Set.mem_univ z
  have hzR : z ∈ X ∪ (Y ∪ W) := by
    rw [hcov₂]
    exact Set.mem_univ z
  have hcoverL : (coupleCover (X ∪ Y) W hcov₁ (coupleSet X Y α β) γ).step g z =
      (coupleSet (X ∪ Y) W (coupleSet X Y α β) γ).step
        (restrictSet ((X ∪ Y) ∪ W) g) ⟨z, hzL⟩ := by
    by_cases hxy : z ∈ X ∪ Y
    · by_cases hw : z ∈ W
      · rw [coupleCover_apply_of_mem_inter (X ∪ Y) W hcov₁ _ _ g ⟨hxy, hw⟩,
          coupleSet_apply_of_mem_inter (X ∪ Y) W _ _ _ ⟨hxy, hw⟩]
        rfl
      · rw [coupleCover_apply_of_mem_sdiff (X ∪ Y) W hcov₁ _ _ g ⟨hxy, hw⟩,
          coupleSet_apply_of_mem_sdiff (X ∪ Y) W _ _ _ ⟨hxy, hw⟩]
        rfl
    · have hw : z ∈ W := hzL.resolve_left hxy
      rw [coupleCover_apply_of_mem_sdiff_right (X ∪ Y) W hcov₁ _ _ g ⟨hw, hxy⟩,
        coupleSet_apply_of_mem_sdiff_right (X ∪ Y) W _ _ _ ⟨hw, hxy⟩]
      rfl
  have hcoverR : (coupleCover X (Y ∪ W) hcov₂ α (coupleSet Y W β γ)).step g z =
      (coupleSet X (Y ∪ W) α (coupleSet Y W β γ)).step
        (restrictSet (X ∪ (Y ∪ W)) g) ⟨z, hzR⟩ := by
    by_cases hx : z ∈ X
    · by_cases hyw : z ∈ Y ∪ W
      · rw [coupleCover_apply_of_mem_inter X (Y ∪ W) hcov₂ _ _ g ⟨hx, hyw⟩,
          coupleSet_apply_of_mem_inter X (Y ∪ W) _ _ _ ⟨hx, hyw⟩]
        rfl
      · rw [coupleCover_apply_of_mem_sdiff X (Y ∪ W) hcov₂ _ _ g ⟨hx, hyw⟩,
          coupleSet_apply_of_mem_sdiff X (Y ∪ W) _ _ _ ⟨hx, hyw⟩]
        rfl
    · have hyw : z ∈ Y ∪ W := hzR.resolve_left hx
      rw [coupleCover_apply_of_mem_sdiff_right X (Y ∪ W) hcov₂ _ _ g ⟨hyw, hx⟩,
        coupleSet_apply_of_mem_sdiff_right X (Y ∪ W) _ _ _ ⟨hyw, hx⟩]
      rfl
  rw [hcoverL, hcoverR]
  exact coupleSet_assoc_pointwise X Y W α β γ
    (restrictSet ((X ∪ Y) ∪ W) g) (restrictSet (X ∪ (Y ∪ W)) g) rfl rfl rfl rfl

end AlgebraicLaws

/-! ### 2. Pointwise Interchange Law -/

section Interchange

variable {Z G : Type*}

/-- Pointwise multiplication and coupling on `X ∪ Y` satisfy the interchange law
`(α * α') * (β * β') = (α * β) * (α' * β')` when `G` is a commutative semigroup. -/
@[to_additive addCoupleSet_add_addCoupleSet
/-- Pointwise addition and additive coupling on `X ∪ Y` satisfy the interchange law
`(α + α') * (β + β') = (α * β) + (α' * β')` when `G` is a commutative additive semigroup. -/]
theorem coupleSet_mul_coupleSet [CommSemigroup G] (X Y : Set Z) (α α' : GSystem G X)
    (β β' : GSystem G Y) :
    coupleSet X Y (α * α') (β * β') = coupleSet X Y α β * coupleSet X Y α' β' := by
  apply GSystem.ext_apply
  intro g z
  rw [GSystem.mul_step_apply]
  rcases z.2 with hx | hy
  · by_cases hy : z.1 ∈ Y
    · have hxy : z.1 ∈ X ∩ Y := ⟨hx, hy⟩
      simp only [coupleSet_apply_of_mem_inter _ _ _ _ _ hxy, GSystem.mul_step_apply]
      exact mul_mul_mul_comm _ _ _ _
    · have hxy : z.1 ∈ X \ Y := ⟨hx, hy⟩
      simp only [coupleSet_apply_of_mem_sdiff _ _ _ _ _ hxy, GSystem.mul_step_apply]
  · by_cases hx : z.1 ∈ X
    · have hxy : z.1 ∈ X ∩ Y := ⟨hx, hy⟩
      simp only [coupleSet_apply_of_mem_inter _ _ _ _ _ hxy, GSystem.mul_step_apply]
      exact mul_mul_mul_comm _ _ _ _
    · have hyx : z.1 ∈ Y \ X := ⟨hy, hx⟩
      simp only [coupleSet_apply_of_mem_sdiff_right _ _ _ _ _ hyx, GSystem.mul_step_apply]

/-- Pointwise multiplication and coupling over a cover `{X, Y}` satisfy the interchange law
`(α * α') * (β * β') = (α * β) * (α' * β')` when `G` is a commutative semigroup. -/
@[to_additive addCoupleCover_add_addCoupleCover
/-- Pointwise addition and additive coupling over a cover `{X, Y}` satisfy the interchange law
`(α + α') * (β + β') = (α * β) + (α' * β')` when `G` is a commutative additive semigroup. -/]
theorem coupleCover_mul_coupleCover [CommSemigroup G] (X Y : Set Z) (hcov : X ∪ Y = Set.univ)
    (α α' : GSystem G X) (β β' : GSystem G Y) :
    coupleCover X Y hcov (α * α') (β * β') =
      coupleCover X Y hcov α β * coupleCover X Y hcov α' β' := by
  apply GSystem.ext_apply
  intro g z
  rw [GSystem.mul_step_apply]
  have hz : z ∈ X ∪ Y := by
    rw [hcov]
    exact Set.mem_univ z
  rcases hz with hx | hy
  · by_cases hy : z ∈ Y
    · have hxy : z ∈ X ∩ Y := ⟨hx, hy⟩
      simp only [coupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy, GSystem.mul_step_apply]
      exact mul_mul_mul_comm _ _ _ _
    · have hxy : z ∈ X \ Y := ⟨hx, hy⟩
      simp only [coupleCover_apply_of_mem_sdiff _ _ _ _ _ _ hxy, GSystem.mul_step_apply]
  · by_cases hx : z ∈ X
    · have hxy : z ∈ X ∩ Y := ⟨hx, hy⟩
      simp only [coupleCover_apply_of_mem_inter _ _ _ _ _ _ hxy, GSystem.mul_step_apply]
      exact mul_mul_mul_comm _ _ _ _
    · have hyx : z ∈ Y \ X := ⟨hy, hx⟩
      simp only [coupleCover_apply_of_mem_sdiff_right _ _ _ _ _ _ hyx, GSystem.mul_step_apply]

end Interchange

/-! ### 3. Pushout Gluing Correspondence -/

section PushoutCorrespondence

variable {Z G : Type*}

/-- Subset of `X` consisting of elements also belonging to `Y`. -/
def overlapLeft (X Y : Set Z) : Set X :=
  {x : X | x.1 ∈ Y}

/-- Subset of `Y` consisting of elements also belonging to `X`. -/
def overlapRight (X Y : Set Z) : Set Y :=
  {y : Y | y.1 ∈ X}

/-- Canonical overlap gluing bijection between `overlapLeft X Y` and `overlapRight X Y`. -/
def interGlueEquiv (X Y : Set Z) :
    overlapLeft X Y ≃ overlapRight X Y where
  toFun x := ⟨⟨x.1.1, x.2⟩, x.1.2⟩
  invFun y := ⟨⟨y.1.1, y.2⟩, y.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem interGlueEquiv_apply (X Y : Set Z) (x : overlapLeft X Y) :
    (interGlueEquiv X Y x).1.1 = x.1.1 :=
  rfl

@[simp]
theorem interGlueEquiv_symm_apply (X Y : Set Z) (y : overlapRight X Y) :
    ((interGlueEquiv X Y).symm y).1.1 = y.1.1 :=
  rfl

/-- Forward map from the overlap pushout `X ∪_ζ Y` to `↥(X ∪ Y)`. -/
def gluingToUnion (X Y : Set Z) :
    GluingPushout (overlapLeft X Y) (overlapRight X Y) (interGlueEquiv X Y) → ↥(X ∪ Y) :=
  GluingPushout.lift (fun x ↦ ⟨x.1, Or.inl x.2⟩) (fun y ↦ ⟨y.1, Or.inr y.2⟩) (fun _ ↦ rfl)

@[simp]
theorem gluingToUnion_inl (X Y : Set Z) (x : X) :
    gluingToUnion X Y (GluingPushout.inl x) = ⟨x.1, Or.inl x.2⟩ :=
  rfl

@[simp]
theorem gluingToUnion_inr (X Y : Set Z) (y : Y) :
    gluingToUnion X Y (GluingPushout.inr y) = ⟨y.1, Or.inr y.2⟩ :=
  rfl

/-- Inverse map from `↥(X ∪ Y)` to the overlap pushout `X ∪_ζ Y`. -/
noncomputable def unionToGluing (X Y : Set Z) (z : ↥(X ∪ Y)) :
    GluingPushout (overlapLeft X Y) (overlapRight X Y) (interGlueEquiv X Y) := by
  classical
  exact if hx : z.1 ∈ X then GluingPushout.inl (⟨z.1, hx⟩ : X)
    else GluingPushout.inr (⟨z.1, z.2.resolve_left hx⟩ : Y)

@[simp]
theorem unionToGluing_of_mem {X Y : Set Z} {z : ↥(X ∪ Y)} (hx : z.1 ∈ X) :
    unionToGluing X Y z =
      (GluingPushout.inl (⟨z.1, hx⟩ : X) :
        GluingPushout (overlapLeft X Y) (overlapRight X Y) (interGlueEquiv X Y)) := by
  classical
  change (if h : z.1 ∈ X then GluingPushout.inl (⟨z.1, h⟩ : X)
    else GluingPushout.inr (⟨z.1, z.2.resolve_left h⟩ : Y)) =
      GluingPushout.inl (⟨z.1, hx⟩ : X)
  exact dite_eq_left_of_eq_true (eq_true hx)

@[simp]
theorem unionToGluing_of_notMem {X Y : Set Z} {z : ↥(X ∪ Y)} (hx : z.1 ∉ X) :
    unionToGluing X Y z =
      (GluingPushout.inr (⟨z.1, z.2.resolve_left hx⟩ : Y) :
        GluingPushout (overlapLeft X Y) (overlapRight X Y) (interGlueEquiv X Y)) := by
  classical
  change (if h : z.1 ∈ X then GluingPushout.inl (⟨z.1, h⟩ : X)
    else GluingPushout.inr (⟨z.1, z.2.resolve_left h⟩ : Y)) =
      GluingPushout.inr (⟨z.1, z.2.resolve_left hx⟩ : Y)
  exact dite_eq_right_of_eq_false (eq_false hx)

/-- Canonical equivalence between the overlap pushout `X ∪_ζ Y` and the union `↥(X ∪ Y)`. -/
noncomputable def gluingPushoutUnionEquiv (X Y : Set Z) :
    GluingPushout (overlapLeft X Y) (overlapRight X Y) (interGlueEquiv X Y) ≃ ↥(X ∪ Y) where
  toFun := gluingToUnion X Y
  invFun := unionToGluing X Y
  left_inv q := by
    refine Quot.inductionOn q ?_
    rintro (x | y)
    · change unionToGluing X Y (gluingToUnion X Y (GluingPushout.inl x)) = GluingPushout.inl x
      rw [gluingToUnion_inl, unionToGluing_of_mem x.2]
    · change unionToGluing X Y (gluingToUnion X Y (GluingPushout.inr y)) = GluingPushout.inr y
      rw [gluingToUnion_inr]
      by_cases hx : y.1 ∈ X
      · rw [unionToGluing_of_mem hx]
        exact GluingPushout.glue (ζ := interGlueEquiv X Y) ⟨⟨y.1, hx⟩, y.2⟩
      · rw [unionToGluing_of_notMem hx]
  right_inv z := by
    by_cases hx : z.1 ∈ X
    · rw [unionToGluing_of_mem hx, gluingToUnion_inl]
    · rw [unionToGluing_of_notMem hx, gluingToUnion_inr]

@[simp]
theorem gluingPushoutUnionEquiv_inl (X Y : Set Z) (x : X) :
    gluingPushoutUnionEquiv X Y (GluingPushout.inl x) = ⟨x.1, Or.inl x.2⟩ :=
  rfl

@[simp]
theorem gluingPushoutUnionEquiv_inr (X Y : Set Z) (y : Y) :
    gluingPushoutUnionEquiv X Y (GluingPushout.inr y) = ⟨y.1, Or.inr y.2⟩ :=
  rfl

@[simp]
theorem gluingPushoutUnionEquiv_symm_of_mem {X Y : Set Z} {z : ↥(X ∪ Y)} (hx : z.1 ∈ X) :
    (gluingPushoutUnionEquiv X Y).symm z =
      (GluingPushout.inl (⟨z.1, hx⟩ : X) :
        GluingPushout (overlapLeft X Y) (overlapRight X Y) (interGlueEquiv X Y)) :=
  unionToGluing_of_mem hx

@[simp]
theorem gluingPushoutUnionEquiv_symm_of_notMem {X Y : Set Z} {z : ↥(X ∪ Y)} (hx : z.1 ∉ X) :
    (gluingPushoutUnionEquiv X Y).symm z =
      (GluingPushout.inr (⟨z.1, z.2.resolve_left hx⟩ : Y) :
        GluingPushout (overlapLeft X Y) (overlapRight X Y) (interGlueEquiv X Y)) :=
  unionToGluing_of_notMem hx

/-- Pushout coupling along the canonical overlap equivalence `interGlueEquiv X Y` reindexes to
`coupleSet X Y α β`. -/
@[to_additive addCoupleGlue_reindex_unionEquiv
/-- Additive pushout coupling along the canonical overlap equivalence `interGlueEquiv X Y`
reindexes to `addCoupleSet X Y α β`. -/]
theorem coupleGlue_reindex_unionEquiv [Mul G] (X Y : Set Z)
    (α : GSystem G X) (β : GSystem G Y) :
    (α.coupleGlue β (interGlueEquiv X Y)).reindex (gluingPushoutUnionEquiv X Y) =
      coupleSet X Y α β := by
  apply GSystem.ext_apply
  intro g z
  rw [GSystem.reindex_step_apply]
  have hgX : (fun x : X ↦ (g ∘ ⇑(gluingPushoutUnionEquiv X Y)) (GluingPushout.inl x)) =
      restrictLeft X Y g := by
    funext x
    simp only [Function.comp_apply, gluingPushoutUnionEquiv_inl, restrictLeft_apply]
  have hgY : (fun y : Y ↦ (g ∘ ⇑(gluingPushoutUnionEquiv X Y)) (GluingPushout.inr y)) =
      restrictRight X Y g := by
    funext y
    simp only [Function.comp_apply, gluingPushoutUnionEquiv_inr, restrictRight_apply]
  rcases z.2 with hx | hy
  · rw [gluingPushoutUnionEquiv_symm_of_mem hx]
    by_cases hy : z.1 ∈ Y
    · have hmem : (⟨z.1, hx⟩ : X) ∈ overlapLeft X Y := hy
      rw [GSystem.coupleGlue_apply_inl_of_mem _ _ _ _ hmem,
        coupleSet_apply_of_mem_inter X Y α β g ⟨hx, hy⟩, hgX, hgY]
      rfl
    · have hnot : (⟨z.1, hx⟩ : X) ∉ overlapLeft X Y := hy
      rw [GSystem.coupleGlue_apply_inl_of_notMem _ _ _ _ hnot,
        coupleSet_apply_of_mem_sdiff X Y α β g ⟨hx, hy⟩, hgX]
  · by_cases hx : z.1 ∈ X
    · rw [gluingPushoutUnionEquiv_symm_of_mem hx]
      have hmem : (⟨z.1, hx⟩ : X) ∈ overlapLeft X Y := hy
      rw [GSystem.coupleGlue_apply_inl_of_mem _ _ _ _ hmem,
        coupleSet_apply_of_mem_inter X Y α β g ⟨hx, hy⟩, hgX, hgY]
      rfl
    · rw [gluingPushoutUnionEquiv_symm_of_notMem hx]
      have hnot : (⟨z.1, hy⟩ : Y) ∉ overlapRight X Y := hx
      rw [GSystem.coupleGlue_apply_inr_of_notMem _ _ _ _ hnot,
        coupleSet_apply_of_mem_sdiff_right X Y α β g ⟨hy, hx⟩, hgY]

end PushoutCorrespondence

/-! ### 4. Closure of Coupled Subsets -/

section ClosureTheorem

variable {Z G : Type*}

/-- Image-shift closure for `addCoupleSet`: if `α.step h + extendZero X (β.step h') ∈ H₀` and
`extendZero Y (α.step h) + β.step h' ∈ H₁` for all `h ∈ H₀, h' ∈ H₁`, then `H₀ * H₁` is closed
under `addCoupleSet X Y α β` over any `AddZeroClass G` (without requiring commutativity). -/
theorem isClosedUnder_addCoupleSet_of_image_shift [AddZeroClass G]
    (X Y : Set Z) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hshift₀ : ∀ h ∈ H₀, ∀ h' ∈ H₁, α.step h + extendZero X (β.step h') ∈ H₀)
    (hshift₁ : ∀ h ∈ H₀, ∀ h' ∈ H₁, extendZero Y (α.step h) + β.step h' ∈ H₁) :
    IsClosedUnder (addCoupleSet X Y α β).step (coupleSetMem X Y H₀ H₁) := by
  rw [isClosedUnder_iff_forall]
  intro h hh
  rw [mem_coupleSetMem_iff] at hh ⊢
  rcases hh with ⟨hh₀, hh₁⟩
  have hstep : (addCoupleSet X Y α β).step h =
      extendZero (X ∪ Y) (α.step (restrictLeft X Y h)) +
        extendZero (X ∪ Y) (β.step (restrictRight X Y h)) :=
    addCoupleSet_step_eq_extendZero X Y α β h
  have hL : restrictLeft X Y ((addCoupleSet X Y α β).step h) =
      α.step (restrictLeft X Y h) + extendZero X (β.step (restrictRight X Y h)) := by
    rw [hstep, restrictLeft_add, restrictLeft_extendZero_left, restrictLeft_extendZero_right]
  have hR : restrictRight X Y ((addCoupleSet X Y α β).step h) =
      extendZero Y (α.step (restrictLeft X Y h)) + β.step (restrictRight X Y h) := by
    rw [hstep, restrictRight_add, restrictRight_extendZero_left, restrictRight_extendZero_right]
  exact ⟨hL ▸ hshift₀ _ hh₀ _ hh₁, hR ▸ hshift₁ _ hh₀ _ hh₁⟩

/-- Image-shift closure for `addCoupleCover` over any `AddZeroClass G`. -/
theorem isClosedUnder_addCoupleCover_of_image_shift [AddZeroClass G]
    (X Y : Set Z) (hcov : X ∪ Y = Set.univ) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hshift₀ : ∀ h ∈ H₀, ∀ h' ∈ H₁, α.step h + extendZero X (β.step h') ∈ H₀)
    (hshift₁ : ∀ h ∈ H₀, ∀ h' ∈ H₁, extendZero Y (α.step h) + β.step h' ∈ H₁) :
    IsClosedUnder (addCoupleCover X Y hcov α β).step (coupleCoverMem X Y H₀ H₁) := by
  rw [isClosedUnder_iff_forall]
  intro h hh
  rw [mem_coupleCoverMem_iff] at hh ⊢
  rcases hh with ⟨hh₀, hh₁⟩
  have hstep : (addCoupleCover X Y hcov α β).step h =
      extendZeroUniv (α.step (restrictSet X h)) + extendZeroUniv (β.step (restrictSet Y h)) :=
    addCoupleCover_step_eq_extendZeroUniv X Y hcov α β h
  have hL : restrictSet X ((addCoupleCover X Y hcov α β).step h) =
      α.step (restrictSet X h) + extendZero X (β.step (restrictSet Y h)) := by
    rw [hstep, restrictSet_add, restrictSet_extendZeroUniv,
      restrictSet_extendZeroUniv_eq_extendZero]
  have hR : restrictSet Y ((addCoupleCover X Y hcov α β).step h) =
      extendZero Y (α.step (restrictSet X h)) + β.step (restrictSet Y h) := by
    rw [hstep, restrictSet_add, restrictSet_extendZeroUniv_eq_extendZero,
      restrictSet_extendZeroUniv]
  exact ⟨hL ▸ hshift₀ _ hh₀ _ hh₁, hR ▸ hshift₁ _ hh₀ _ hh₁⟩

/-- Repaired first closure criterion for `addCoupleSet`: if `H₀` is closed under `α` and under
adding `β(h')|_X`, and `H₁` is closed under `β` and under adding `α(h)|_Y`, then `H₀ * H₁` is
closed under `α * β` over any commutative additive monoid. -/
theorem isClosedUnder_addCoupleSet_of_cond1 [AddCommMonoid G]
    (X Y : Set Z) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hα : IsClosedUnder α.step H₀) (hβ : IsClosedUnder β.step H₁)
    (hshift₀ : ∀ h' ∈ H₁, IsClosedUnder (fun h ↦ h + extendZero X (β.step h')) H₀)
    (hshift₁ : ∀ h ∈ H₀, IsClosedUnder (fun h' ↦ h' + extendZero Y (α.step h)) H₁) :
    IsClosedUnder (addCoupleSet X Y α β).step (coupleSetMem X Y H₀ H₁) := by
  refine isClosedUnder_addCoupleSet_of_image_shift X Y α β ?_ ?_
  · intro h hh h' hh'
    exact (isClosedUnder_iff_forall _ _).mp (hshift₀ h' hh') (α.step h)
      ((isClosedUnder_iff_forall _ _).mp hα h hh)
  · intro h hh h' hh'
    rw [add_comm]
    exact (isClosedUnder_iff_forall _ _).mp (hshift₁ h hh) (β.step h')
      ((isClosedUnder_iff_forall _ _).mp hβ h' hh')

/-- Repaired first closure criterion for `addCoupleCover` over any commutative additive
monoid. -/
theorem isClosedUnder_addCoupleCover_of_cond1 [AddCommMonoid G]
    (X Y : Set Z) (hcov : X ∪ Y = Set.univ) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hα : IsClosedUnder α.step H₀) (hβ : IsClosedUnder β.step H₁)
    (hshift₀ : ∀ h' ∈ H₁, IsClosedUnder (fun h ↦ h + extendZero X (β.step h')) H₀)
    (hshift₁ : ∀ h ∈ H₀, IsClosedUnder (fun h' ↦ h' + extendZero Y (α.step h)) H₁) :
    IsClosedUnder (addCoupleCover X Y hcov α β).step (coupleCoverMem X Y H₀ H₁) := by
  refine isClosedUnder_addCoupleCover_of_image_shift X Y hcov α β ?_ ?_
  · intro h hh h' hh'
    exact (isClosedUnder_iff_forall _ _).mp (hshift₀ h' hh') (α.step h)
      ((isClosedUnder_iff_forall _ _).mp hα h hh)
  · intro h hh h' hh'
    rw [add_comm]
    exact (isClosedUnder_iff_forall _ _).mp (hshift₁ h hh) (β.step h')
      ((isClosedUnder_iff_forall _ _).mp hβ h' hh')

/-- Second closure criterion for `addCoupleSet`: if `H₀` and `H₁` are closed under `α`, `β`,
and the translation actions of `G^(X ∩ Y)` on `G^X` and `G^Y`, then `H₀ * H₁` is closed under
`α * β`. -/
theorem isClosedUnder_addCoupleSet_of_cond2 [AddCommMonoid G]
    (X Y : Set Z) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hα : IsClosedUnder α.step H₀) (hβ : IsClosedUnder β.step H₁)
    (htrans₀ : IsClosedUnder₂ (fun h (g : ↥(X ∩ Y) → G) ↦ translate g h) H₀)
    (htrans₁ : IsClosedUnder₂ (fun h' (g : ↥(X ∩ Y) → G) ↦ translate g h') H₁) :
    IsClosedUnder (addCoupleSet X Y α β).step (coupleSetMem X Y H₀ H₁) := by
  refine isClosedUnder_addCoupleSet_of_cond1 X Y α β hα hβ ?_ ?_
  · intro h' _
    rw [isClosedUnder_iff_forall]
    intro h hh
    rw [add_comm, ← extendZero_restrictInterRight X Y (β.step h'), ← translate_def]
    exact (isClosedUnder₂_iff _ _).mp htrans₀ h hh (restrictInterRight X Y (β.step h'))
  · intro h _
    rw [isClosedUnder_iff_forall]
    intro h' hh'
    rw [add_comm, ← extendZero_restrictInterLeft X Y (α.step h), ← translate_def]
    exact (isClosedUnder₂_iff _ _).mp htrans₁ h' hh' (restrictInterLeft X Y (α.step h))

/-- Second closure criterion for `addCoupleCover` under translation actions of `G^(X ∩ Y)`. -/
theorem isClosedUnder_addCoupleCover_of_cond2 [AddCommMonoid G]
    (X Y : Set Z) (hcov : X ∪ Y = Set.univ) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hα : IsClosedUnder α.step H₀) (hβ : IsClosedUnder β.step H₁)
    (htrans₀ : IsClosedUnder₂ (fun h (g : ↥(X ∩ Y) → G) ↦ translate g h) H₀)
    (htrans₁ : IsClosedUnder₂ (fun h' (g : ↥(X ∩ Y) → G) ↦ translate g h') H₁) :
    IsClosedUnder (addCoupleCover X Y hcov α β).step (coupleCoverMem X Y H₀ H₁) := by
  refine isClosedUnder_addCoupleCover_of_cond1 X Y hcov α β hα hβ ?_ ?_
  · intro h' _
    rw [isClosedUnder_iff_forall]
    intro h hh
    rw [add_comm, ← extendZero_restrictInterRight X Y (β.step h'), ← translate_def]
    exact (isClosedUnder₂_iff _ _).mp htrans₀ h hh (restrictInterRight X Y (β.step h'))
  · intro h _
    rw [isClosedUnder_iff_forall]
    intro h' hh'
    rw [add_comm, ← extendZero_restrictInterLeft X Y (α.step h), ← translate_def]
    exact (isClosedUnder₂_iff _ _).mp htrans₁ h' hh' (restrictInterLeft X Y (α.step h))

/-- Restricted coupled `SubGSystem` on `X ∪ Y` built from the image-shift closure criterion. -/
noncomputable def SubGSystem.addCoupleSetOfImageShift [AddZeroClass G]
    (X Y : Set Z) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hshift₀ : ∀ h ∈ H₀, ∀ h' ∈ H₁, α.step h + extendZero X (β.step h') ∈ H₀)
    (hshift₁ : ∀ h ∈ H₀, ∀ h' ∈ H₁, extendZero Y (α.step h) + β.step h' ∈ H₁) :
    SubGSystem G ↥(X ∪ Y) :=
  SubGSystem.ofClosed (addCoupleSet X Y α β)
    (isClosedUnder_addCoupleSet_of_image_shift X Y α β hshift₀ hshift₁)

@[simp]
theorem SubGSystem.addCoupleSetOfImageShift_carrier [AddZeroClass G]
    (X Y : Set Z) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hshift₀ : ∀ h ∈ H₀, ∀ h' ∈ H₁, α.step h + extendZero X (β.step h') ∈ H₀)
    (hshift₁ : ∀ h ∈ H₀, ∀ h' ∈ H₁, extendZero Y (α.step h) + β.step h' ∈ H₁) :
    (SubGSystem.addCoupleSetOfImageShift X Y α β hshift₀ hshift₁).carrier =
      coupleSetMem X Y H₀ H₁ :=
  rfl

@[simp]
theorem SubGSystem.coe_addCoupleSetOfImageShift_step [AddZeroClass G]
    (X Y : Set Z) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hshift₀ : ∀ h ∈ H₀, ∀ h' ∈ H₁, α.step h + extendZero X (β.step h') ∈ H₀)
    (hshift₁ : ∀ h ∈ H₀, ∀ h' ∈ H₁, extendZero Y (α.step h) + β.step h' ∈ H₁)
    (x : (SubGSystem.addCoupleSetOfImageShift X Y α β hshift₀ hshift₁).carrier) :
    ((SubGSystem.addCoupleSetOfImageShift X Y α β hshift₀ hshift₁).step x : ↥(X ∪ Y) → G) =
      (addCoupleSet X Y α β).step x.1 :=
  rfl

/-- Restricted coupled `SubGSystem` on `X ∪ Y` built from the repaired first closure
criterion. -/
noncomputable def SubGSystem.addCoupleSetOfCond1 [AddCommMonoid G]
    (X Y : Set Z) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hα : IsClosedUnder α.step H₀) (hβ : IsClosedUnder β.step H₁)
    (hshift₀ : ∀ h' ∈ H₁, IsClosedUnder (fun h ↦ h + extendZero X (β.step h')) H₀)
    (hshift₁ : ∀ h ∈ H₀, IsClosedUnder (fun h' ↦ h' + extendZero Y (α.step h)) H₁) :
    SubGSystem G ↥(X ∪ Y) :=
  SubGSystem.ofClosed (addCoupleSet X Y α β)
    (isClosedUnder_addCoupleSet_of_cond1 X Y α β hα hβ hshift₀ hshift₁)

@[simp]
theorem SubGSystem.addCoupleSetOfCond1_carrier [AddCommMonoid G]
    (X Y : Set Z) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hα : IsClosedUnder α.step H₀) (hβ : IsClosedUnder β.step H₁)
    (hshift₀ : ∀ h' ∈ H₁, IsClosedUnder (fun h ↦ h + extendZero X (β.step h')) H₀)
    (hshift₁ : ∀ h ∈ H₀, IsClosedUnder (fun h' ↦ h' + extendZero Y (α.step h)) H₁) :
    (SubGSystem.addCoupleSetOfCond1 X Y α β hα hβ hshift₀ hshift₁).carrier =
      coupleSetMem X Y H₀ H₁ :=
  rfl

@[simp]
theorem SubGSystem.coe_addCoupleSetOfCond1_step [AddCommMonoid G]
    (X Y : Set Z) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hα : IsClosedUnder α.step H₀) (hβ : IsClosedUnder β.step H₁)
    (hshift₀ : ∀ h' ∈ H₁, IsClosedUnder (fun h ↦ h + extendZero X (β.step h')) H₀)
    (hshift₁ : ∀ h ∈ H₀, IsClosedUnder (fun h' ↦ h' + extendZero Y (α.step h)) H₁)
    (x : (SubGSystem.addCoupleSetOfCond1 X Y α β hα hβ hshift₀ hshift₁).carrier) :
    ((SubGSystem.addCoupleSetOfCond1 X Y α β hα hβ hshift₀ hshift₁).step x : ↥(X ∪ Y) → G) =
      (addCoupleSet X Y α β).step x.1 :=
  rfl

/-- Restricted coupled `SubGSystem` on `X ∪ Y` built from the translation closure criterion. -/
noncomputable def SubGSystem.addCoupleSetOfCond2 [AddCommMonoid G]
    (X Y : Set Z) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hα : IsClosedUnder α.step H₀) (hβ : IsClosedUnder β.step H₁)
    (htrans₀ : IsClosedUnder₂ (fun h (g : ↥(X ∩ Y) → G) ↦ translate g h) H₀)
    (htrans₁ : IsClosedUnder₂ (fun h' (g : ↥(X ∩ Y) → G) ↦ translate g h') H₁) :
    SubGSystem G ↥(X ∪ Y) :=
  SubGSystem.ofClosed (addCoupleSet X Y α β)
    (isClosedUnder_addCoupleSet_of_cond2 X Y α β hα hβ htrans₀ htrans₁)

@[simp]
theorem SubGSystem.addCoupleSetOfCond2_carrier [AddCommMonoid G]
    (X Y : Set Z) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hα : IsClosedUnder α.step H₀) (hβ : IsClosedUnder β.step H₁)
    (htrans₀ : IsClosedUnder₂ (fun h (g : ↥(X ∩ Y) → G) ↦ translate g h) H₀)
    (htrans₁ : IsClosedUnder₂ (fun h' (g : ↥(X ∩ Y) → G) ↦ translate g h') H₁) :
    (SubGSystem.addCoupleSetOfCond2 X Y α β hα hβ htrans₀ htrans₁).carrier =
      coupleSetMem X Y H₀ H₁ :=
  rfl

@[simp]
theorem SubGSystem.coe_addCoupleSetOfCond2_step [AddCommMonoid G]
    (X Y : Set Z) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hα : IsClosedUnder α.step H₀) (hβ : IsClosedUnder β.step H₁)
    (htrans₀ : IsClosedUnder₂ (fun h (g : ↥(X ∩ Y) → G) ↦ translate g h) H₀)
    (htrans₁ : IsClosedUnder₂ (fun h' (g : ↥(X ∩ Y) → G) ↦ translate g h') H₁)
    (x : (SubGSystem.addCoupleSetOfCond2 X Y α β hα hβ htrans₀ htrans₁).carrier) :
    ((SubGSystem.addCoupleSetOfCond2 X Y α β hα hβ htrans₀ htrans₁).step x : ↥(X ∪ Y) → G) =
      (addCoupleSet X Y α β).step x.1 :=
  rfl

/-- Restricted coupled `SubGSystem` on `Z` built from the image-shift closure criterion over a
cover `{X, Y}`. -/
noncomputable def SubGSystem.addCoupleCoverOfImageShift [AddZeroClass G]
    (X Y : Set Z) (hcov : X ∪ Y = Set.univ) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hshift₀ : ∀ h ∈ H₀, ∀ h' ∈ H₁, α.step h + extendZero X (β.step h') ∈ H₀)
    (hshift₁ : ∀ h ∈ H₀, ∀ h' ∈ H₁, extendZero Y (α.step h) + β.step h' ∈ H₁) :
    SubGSystem G Z :=
  SubGSystem.ofClosed (addCoupleCover X Y hcov α β)
    (isClosedUnder_addCoupleCover_of_image_shift X Y hcov α β hshift₀ hshift₁)

@[simp]
theorem SubGSystem.addCoupleCoverOfImageShift_carrier [AddZeroClass G]
    (X Y : Set Z) (hcov : X ∪ Y = Set.univ) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hshift₀ : ∀ h ∈ H₀, ∀ h' ∈ H₁, α.step h + extendZero X (β.step h') ∈ H₀)
    (hshift₁ : ∀ h ∈ H₀, ∀ h' ∈ H₁, extendZero Y (α.step h) + β.step h' ∈ H₁) :
    (SubGSystem.addCoupleCoverOfImageShift X Y hcov α β hshift₀ hshift₁).carrier =
      coupleCoverMem X Y H₀ H₁ :=
  rfl

@[simp]
theorem SubGSystem.coe_addCoupleCoverOfImageShift_step [AddZeroClass G]
    (X Y : Set Z) (hcov : X ∪ Y = Set.univ) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hshift₀ : ∀ h ∈ H₀, ∀ h' ∈ H₁, α.step h + extendZero X (β.step h') ∈ H₀)
    (hshift₁ : ∀ h ∈ H₀, ∀ h' ∈ H₁, extendZero Y (α.step h) + β.step h' ∈ H₁)
    (x : (SubGSystem.addCoupleCoverOfImageShift X Y hcov α β hshift₀ hshift₁).carrier) :
    ((SubGSystem.addCoupleCoverOfImageShift X Y hcov α β hshift₀ hshift₁).step x : Z → G) =
      (addCoupleCover X Y hcov α β).step x.1 :=
  rfl

/-- Restricted coupled `SubGSystem` on `Z` built from the repaired first closure criterion over
a cover `{X, Y}`. -/
noncomputable def SubGSystem.addCoupleCoverOfCond1 [AddCommMonoid G]
    (X Y : Set Z) (hcov : X ∪ Y = Set.univ) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hα : IsClosedUnder α.step H₀) (hβ : IsClosedUnder β.step H₁)
    (hshift₀ : ∀ h' ∈ H₁, IsClosedUnder (fun h ↦ h + extendZero X (β.step h')) H₀)
    (hshift₁ : ∀ h ∈ H₀, IsClosedUnder (fun h' ↦ h' + extendZero Y (α.step h)) H₁) :
    SubGSystem G Z :=
  SubGSystem.ofClosed (addCoupleCover X Y hcov α β)
    (isClosedUnder_addCoupleCover_of_cond1 X Y hcov α β hα hβ hshift₀ hshift₁)

@[simp]
theorem SubGSystem.addCoupleCoverOfCond1_carrier [AddCommMonoid G]
    (X Y : Set Z) (hcov : X ∪ Y = Set.univ) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hα : IsClosedUnder α.step H₀) (hβ : IsClosedUnder β.step H₁)
    (hshift₀ : ∀ h' ∈ H₁, IsClosedUnder (fun h ↦ h + extendZero X (β.step h')) H₀)
    (hshift₁ : ∀ h ∈ H₀, IsClosedUnder (fun h' ↦ h' + extendZero Y (α.step h)) H₁) :
    (SubGSystem.addCoupleCoverOfCond1 X Y hcov α β hα hβ hshift₀ hshift₁).carrier =
      coupleCoverMem X Y H₀ H₁ :=
  rfl

@[simp]
theorem SubGSystem.coe_addCoupleCoverOfCond1_step [AddCommMonoid G]
    (X Y : Set Z) (hcov : X ∪ Y = Set.univ) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hα : IsClosedUnder α.step H₀) (hβ : IsClosedUnder β.step H₁)
    (hshift₀ : ∀ h' ∈ H₁, IsClosedUnder (fun h ↦ h + extendZero X (β.step h')) H₀)
    (hshift₁ : ∀ h ∈ H₀, IsClosedUnder (fun h' ↦ h' + extendZero Y (α.step h)) H₁)
    (x : (SubGSystem.addCoupleCoverOfCond1 X Y hcov α β hα hβ hshift₀ hshift₁).carrier) :
    ((SubGSystem.addCoupleCoverOfCond1 X Y hcov α β hα hβ hshift₀ hshift₁).step x : Z → G) =
      (addCoupleCover X Y hcov α β).step x.1 :=
  rfl

/-- Restricted coupled `SubGSystem` on `Z` built from the translation closure criterion over a
cover `{X, Y}`. -/
noncomputable def SubGSystem.addCoupleCoverOfCond2 [AddCommMonoid G]
    (X Y : Set Z) (hcov : X ∪ Y = Set.univ) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hα : IsClosedUnder α.step H₀) (hβ : IsClosedUnder β.step H₁)
    (htrans₀ : IsClosedUnder₂ (fun h (g : ↥(X ∩ Y) → G) ↦ translate g h) H₀)
    (htrans₁ : IsClosedUnder₂ (fun h' (g : ↥(X ∩ Y) → G) ↦ translate g h') H₁) :
    SubGSystem G Z :=
  SubGSystem.ofClosed (addCoupleCover X Y hcov α β)
    (isClosedUnder_addCoupleCover_of_cond2 X Y hcov α β hα hβ htrans₀ htrans₁)

@[simp]
theorem SubGSystem.addCoupleCoverOfCond2_carrier [AddCommMonoid G]
    (X Y : Set Z) (hcov : X ∪ Y = Set.univ) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hα : IsClosedUnder α.step H₀) (hβ : IsClosedUnder β.step H₁)
    (htrans₀ : IsClosedUnder₂ (fun h (g : ↥(X ∩ Y) → G) ↦ translate g h) H₀)
    (htrans₁ : IsClosedUnder₂ (fun h' (g : ↥(X ∩ Y) → G) ↦ translate g h') H₁) :
    (SubGSystem.addCoupleCoverOfCond2 X Y hcov α β hα hβ htrans₀ htrans₁).carrier =
      coupleCoverMem X Y H₀ H₁ :=
  rfl

@[simp]
theorem SubGSystem.coe_addCoupleCoverOfCond2_step [AddCommMonoid G]
    (X Y : Set Z) (hcov : X ∪ Y = Set.univ) (α : GSystem G X) (β : GSystem G Y)
    {H₀ : Set (X → G)} {H₁ : Set (Y → G)}
    (hα : IsClosedUnder α.step H₀) (hβ : IsClosedUnder β.step H₁)
    (htrans₀ : IsClosedUnder₂ (fun h (g : ↥(X ∩ Y) → G) ↦ translate g h) H₀)
    (htrans₁ : IsClosedUnder₂ (fun h' (g : ↥(X ∩ Y) → G) ↦ translate g h') H₁)
    (x : (SubGSystem.addCoupleCoverOfCond2 X Y hcov α β hα hβ htrans₀ htrans₁).carrier) :
    ((SubGSystem.addCoupleCoverOfCond2 X Y hcov α β hα hβ htrans₀ htrans₁).step x : Z → G) =
      (addCoupleCover X Y hcov α β).step x.1 :=
  rfl

end ClosureTheorem

/-! ### 5. Counterexample to Literal Condition 1 and Concrete Overlapping Examples -/

section CounterexamplesAndWitnesses

/-- Counterexample showing that substituting `β(h)|_Y` for `α(h)|_Y` in the second shift-closure
condition (`h' ↦ h' + β(h)|_Y`) fails to force closure of `H₀ * H₁` under `α * β`, even when
`X = Y = univ` over `(ℤ, +)` so that `β(h)` is well-typed. -/
theorem lemma2_literal_cond1_counterexample :
    ∃ (X Y : Set (Fin 1)) (hYX : Y ⊆ X) (α : GSystem ℤ X) (β : GSystem ℤ Y)
      (H₀ : Set (X → ℤ)) (H₁ : Set (Y → ℤ)),
      IsClosedUnder α.step H₀ ∧
      IsClosedUnder β.step H₁ ∧
      (∀ h' ∈ H₁, IsClosedUnder (fun h ↦ h + extendZero X (β.step h')) H₀) ∧
      (∀ h ∈ H₀, IsClosedUnder
        (fun h' ↦ h' + extendZero Y (β.step (restrictSubset hYX h))) H₁) ∧
      ¬ IsClosedUnder (addCoupleSet X Y α β).step (coupleSetMem X Y H₀ H₁) := by
  let X : Set (Fin 1) := Set.univ
  let Y : Set (Fin 1) := Set.univ
  have hYX : Y ⊆ X := Set.Subset.rfl
  let α : GSystem ℤ X := ⟨fun g _ ↦ 2 - g ⟨0, Set.mem_univ _⟩⟩
  let β : GSystem ℤ Y := ⟨fun _ _ ↦ 0⟩
  let H₀ : Set (X → ℤ) := {g | g ⟨0, Set.mem_univ _⟩ = 0 ∨ g ⟨0, Set.mem_univ _⟩ = 2}
  let H₁ : Set (Y → ℤ) := {g | g ⟨0, Set.mem_univ _⟩ = 0}
  refine ⟨X, Y, hYX, α, β, H₀, H₁, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isClosedUnder_iff_forall]
    intro g hg
    change α.step g ⟨0, Set.mem_univ _⟩ = 0 ∨ α.step g ⟨0, Set.mem_univ _⟩ = 2
    rcases hg with h0 | h2
    · right
      change (2 : ℤ) - g ⟨0, Set.mem_univ _⟩ = 2
      omega
    · left
      change (2 : ℤ) - g ⟨0, Set.mem_univ _⟩ = 0
      omega
  · rw [isClosedUnder_iff_forall]
    intro g _
    rfl
  · intro h' _
    rw [isClosedUnder_iff_forall]
    intro h hh
    have hzero : extendZero X (β.step h') = 0 := by
      funext x
      simp [β]
    rw [hzero, add_zero]
    exact hh
  · intro h _
    rw [isClosedUnder_iff_forall]
    intro h' hh'
    have hzero : extendZero Y (β.step (restrictSubset hYX h)) = 0 := by
      funext y
      simp [β]
    rw [hzero, add_zero]
    exact hh'
  · intro hclosed
    have hmem : (0 : ↥(X ∪ Y) → ℤ) ∈ coupleSetMem X Y H₀ H₁ := by
      rw [mem_coupleSetMem_iff]
      exact ⟨Or.inl rfl, rfl⟩
    have hstep_mem := (isClosedUnder_iff_forall _ _).mp hclosed 0 hmem
    rw [mem_coupleSetMem_iff] at hstep_mem
    have hval : restrictRight X Y ((addCoupleSet X Y α β).step 0) ⟨0, Set.mem_univ _⟩ = 0 :=
      hstep_mem.2
    have hcalc : restrictRight X Y ((addCoupleSet X Y α β).step 0) ⟨0, Set.mem_univ _⟩ = 2 := by
      have hinter : (⟨0, Or.inl (Set.mem_univ _)⟩ : ↥(X ∪ Y)).1 ∈ X ∩ Y :=
        ⟨Set.mem_univ _, Set.mem_univ _⟩
      change (addCoupleSet X Y α β).step 0 ⟨0, Or.inl (Set.mem_univ _)⟩ = 2
      rw [addCoupleSet_apply_of_mem_inter X Y α β 0 hinter]
      rfl
    omega

/-- Concrete overlapping witness exercising Condition 1 of Lemma 2
(`isClosedUnder_addCoupleCover_of_cond1`) on `Fin 3` over `ℤ` where Condition 1 holds while
arbitrary translation closure on `X ∩ Y` (Condition 2) fails. -/
theorem lemma2_cond1_witness :
    ∃ (X Y : Set (Fin 3)) (hcov : X ∪ Y = Set.univ)
      (α : GSystem ℤ X) (β : GSystem ℤ Y)
      (H₀ : Set (X → ℤ)) (H₁ : Set (Y → ℤ)),
      X ∩ Y ≠ ∅ ∧
      IsClosedUnder (addCoupleCover X Y hcov α β).step (coupleCoverMem X Y H₀ H₁) ∧
      ¬ IsClosedUnder₂ (fun h (t : ↥(X ∩ Y) → ℤ) ↦ translate t h) H₀ ∧
      (fun z : Fin 3 ↦ if z = 1 then (2 : ℤ) else 1) ∈ coupleCoverMem X Y H₀ H₁ ∧
      (addCoupleCover X Y hcov α β).step
        (fun z : Fin 3 ↦ if z = 1 then (2 : ℤ) else 1) 1 = 8 := by
  let X : Set (Fin 3) := {z | z.val ≤ 1}
  let Y : Set (Fin 3) := {z | 1 ≤ z.val}
  have hcov : X ∪ Y = Set.univ := by
    ext z
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, X, Y]
    omega
  let α : GSystem ℤ X := ⟨fun g x ↦ 2 * g x⟩
  let β : GSystem ℤ Y := ⟨fun g y ↦ 2 * g y⟩
  let H₀ : Set (X → ℤ) := {g | ∃ k : ℤ, g ⟨1, by decide⟩ = 2 * k}
  let H₁ : Set (Y → ℤ) := {g | ∃ k : ℤ, g ⟨1, by decide⟩ = 2 * k}
  refine ⟨X, Y, hcov, α, β, H₀, H₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro hempty
    have h1 : (1 : Fin 3) ∈ X ∩ Y := ⟨by decide, by decide⟩
    rw [hempty] at h1
    exact h1
  · refine isClosedUnder_addCoupleCover_of_cond1 X Y hcov α β ?_ ?_ ?_ ?_
    · rw [isClosedUnder_iff_forall]
      intro g _
      exact ⟨g ⟨1, by decide⟩, rfl⟩
    · rw [isClosedUnder_iff_forall]
      intro g _
      exact ⟨g ⟨1, by decide⟩, rfl⟩
    · intro h' _
      rw [isClosedUnder_iff_forall]
      intro h hh
      rcases hh with ⟨k, hk⟩
      refine ⟨k + h' ⟨1, by decide⟩, ?_⟩
      change h ⟨1, by decide⟩ + extendZero X (β.step h') ⟨1, by decide⟩ =
        2 * (k + h' ⟨1, by decide⟩)
      have h1Y : (⟨1, by decide⟩ : X).1 ∈ Y := by decide
      rw [extendZero_of_mem X (β.step h') h1Y]
      change h ⟨1, by decide⟩ + 2 * h' ⟨1, by decide⟩ = 2 * (k + h' ⟨1, by decide⟩)
      rw [hk]
      omega
    · intro h _
      rw [isClosedUnder_iff_forall]
      intro h' hh'
      rcases hh' with ⟨k, hk⟩
      refine ⟨k + h ⟨1, by decide⟩, ?_⟩
      change h' ⟨1, by decide⟩ + extendZero Y (α.step h) ⟨1, by decide⟩ =
        2 * (k + h ⟨1, by decide⟩)
      have h1X : (⟨1, by decide⟩ : Y).1 ∈ X := by decide
      rw [extendZero_of_mem Y (α.step h) h1X]
      change h' ⟨1, by decide⟩ + 2 * h ⟨1, by decide⟩ = 2 * (k + h ⟨1, by decide⟩)
      rw [hk]
      omega
  · intro htrans
    rw [isClosedUnder₂_iff] at htrans
    have h0 : (0 : X → ℤ) ∈ H₀ := ⟨0, rfl⟩
    have h1 : translate (fun _ : ↥(X ∩ Y) ↦ (1 : ℤ)) (0 : X → ℤ) ∈ H₀ :=
      htrans 0 h0 (fun _ ↦ 1)
    rcases h1 with ⟨k, hk⟩
    have h1XY : (⟨1, by decide⟩ : X).1 ∈ X ∩ Y := ⟨by decide, by decide⟩
    rw [translate_of_mem _ _ h1XY] at hk
    change (1 : ℤ) + 0 = 2 * k at hk
    omega
  · rw [mem_coupleCoverMem_iff]
    exact ⟨⟨1, by change (if (1 : Fin 3) = 1 then (2 : ℤ) else 1) = 2 * 1; decide⟩,
      ⟨1, by change (if (1 : Fin 3) = 1 then (2 : ℤ) else 1) = 2 * 1; decide⟩⟩
  · have h1XY : (1 : Fin 3) ∈ X ∩ Y := ⟨by decide, by decide⟩
    rw [addCoupleCover_apply_of_mem_inter X Y hcov α β _ h1XY]
    change 2 * (if (1 : Fin 3) = 1 then (2 : ℤ) else 1) +
      2 * (if (1 : Fin 3) = 1 then (2 : ℤ) else 1) = 8
    decide

/-- Concrete example on `GSystem ℤ (Fin 3)` showing that pointwise interchange for coupling and
translation-action closure are simultaneously realized on an overlapping cover
`X = {0, 1}`, `Y = {1, 2}` with nontrivial invariant subspaces. -/
theorem coupling_nontrivial_joint_witness :
    ∃ (X Y : Set (Fin 3)) (hcov : X ∪ Y = Set.univ)
      (α α' : GSystem ℤ X) (β β' : GSystem ℤ Y)
      (H₀ : Set (X → ℤ)) (H₁ : Set (Y → ℤ)),
      X ∩ Y ≠ ∅ ∧
      addCoupleCover X Y hcov (α + α') (β + β') =
        addCoupleCover X Y hcov α β + addCoupleCover X Y hcov α' β' ∧
      IsClosedUnder (addCoupleCover X Y hcov α β).step (coupleCoverMem X Y H₀ H₁) ∧
      (coupleCoverMem X Y H₀ H₁).Nonempty ∧
      coupleCoverMem X Y H₀ H₁ ≠ Set.univ := by
  let X : Set (Fin 3) := {z | z.val ≤ 1}
  let Y : Set (Fin 3) := {z | 1 ≤ z.val}
  have hcov : X ∪ Y = Set.univ := by
    ext z
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, X, Y]
    omega
  let α : GSystem ℤ X := ⟨fun g x ↦ if x.1.val = 0 then 2 * g x else g x + 1⟩
  let α' : GSystem ℤ X := ⟨fun g x ↦ g x⟩
  let β : GSystem ℤ Y := ⟨fun g y ↦ if y.1.val = 2 then 2 * g y else g y + 1⟩
  let β' : GSystem ℤ Y := ⟨fun g y ↦ g y⟩
  let H₀ : Set (X → ℤ) := {g | ∃ k : ℤ, g ⟨0, by decide⟩ = 2 * k}
  let H₁ : Set (Y → ℤ) := {g | ∃ k : ℤ, g ⟨2, by decide⟩ = 2 * k}
  refine ⟨X, Y, hcov, α, α', β, β', H₀, H₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro hempty
    have h1 : (1 : Fin 3) ∈ X ∩ Y := ⟨by decide, by decide⟩
    rw [hempty] at h1
    exact h1
  · exact addCoupleCover_add_addCoupleCover X Y hcov α α' β β'
  · refine isClosedUnder_addCoupleCover_of_cond2 X Y hcov α β ?_ ?_ ?_ ?_
    · rw [isClosedUnder_iff_forall]
      intro g _
      exact ⟨g ⟨0, by decide⟩, rfl⟩
    · rw [isClosedUnder_iff_forall]
      intro g _
      exact ⟨g ⟨2, by decide⟩, rfl⟩
    · rw [isClosedUnder₂_iff]
      intro g hg t
      have hnot : (⟨0, by decide⟩ : X).1 ∉ X ∩ Y := by decide
      change ∃ k : ℤ, translate t g ⟨0, by decide⟩ = 2 * k
      rw [translate_of_notMem t g hnot]
      exact hg
    · rw [isClosedUnder₂_iff]
      intro g hg t
      have hnot : (⟨2, by decide⟩ : Y).1 ∉ X ∩ Y := by decide
      change ∃ k : ℤ, translate t g ⟨2, by decide⟩ = 2 * k
      rw [translate_of_notMem t g hnot]
      exact hg
  · refine ⟨0, ?_⟩
    rw [mem_coupleCoverMem_iff]
    exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  · intro huniv
    let odd0 : Fin 3 → ℤ := fun z ↦ if z = 0 then 1 else 0
    have hmem : odd0 ∈ coupleCoverMem X Y H₀ H₁ := by
      rw [huniv]
      trivial
    rw [mem_coupleCoverMem_iff] at hmem
    rcases hmem.1 with ⟨k, hk⟩
    change (1 : ℤ) = 2 * k at hk
    omega

end CounterexamplesAndWitnesses

end Papers.arxiv_2501_04125
