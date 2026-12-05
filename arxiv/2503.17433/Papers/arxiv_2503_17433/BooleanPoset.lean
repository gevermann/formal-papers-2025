module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Congruences
   on posets, relatively pseudocomplemented and Boolean posets", arXiv:2503.17433,
   https://arxiv.org/abs/2503.17433v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17433.Defs
public import Papers.arxiv_2503_17433.PosetCongruence

/-!
# Boolean Posets and Congruences on Boolean Posets

This module formalizes the general theory of Section 5 of Ivan Chajda and Helmut Länger,
*"Congruences on posets, relatively pseudocomplemented and Boolean posets"*
(`arXiv:2503.17433v1`), covering equivalent distributive poset identities, uniqueness of
complementation, involution and De Morgan laws for lower and upper cones, kernel obstructions,
the ternary Pixley operator under chain conditions, and weak congruence regularity.

## Main declarations

- **Distributive poset identities**: `IsDistribD1`, `IsDistribD2`, `IsDistribD3`, `IsDistribD4`,
  `isDistribPoset_iff_isDistribD1`, `isDistribD1_iff_isDistribD2`, `isDistribD3_iff_isDistribD4`,
  `isDistribD1_iff_isDistribD3`, and `isDistribD1_iff_isDistribD4`.
- **Uniqueness of complementation and De Morgan cone laws**: `IsComplementOf`,
  `IsDistribPoset.eq_of_isComplementOf`, `IsDistribPoset.compl_unique`, `compl_compl`, `compl_top`,
  `compl_bot`, `compl_le_compl_iff`, `lowerBounds_compl_pair`, `upperBounds_compl_pair`,
  `maxLowerBounds_compl_pair`, `minUpperBounds_compl_pair`, and basic `BooleanPosetCon` API.
- **Kernel obstructions**: `not_exists_posetCon_ker_eq_Ici_of_maxLowerBounds`,
  `not_exists_booleanPosetCon_ker_eq_Ici_of_maxLowerBounds`, and
  `not_exists_booleanPosetCon_ker_eq_Ici_of_minUpperBounds`.
- **Pixley operator and congruence criterion**: `IsPixleyOp`, `booleanPixleyOp`,
  `isPixleyOp_booleanPixleyOp`, `isCompatibleTernaryOp_booleanPixleyOp`,
  `equivalence_of_compatible_booleanPixleyOp`, `equivalence_of_compatible`, and
  `booleanPosetConOfCompatible`.
- **Kernel characterizations and weak regularity**:
  `BooleanPosetCon.minUpperBounds_compl_inter_ker_nonempty`,
  `BooleanPosetCon.rel_of_le_of_lowerBounds_upperBounds_compl_inter_ker_nonempty`,
  `BooleanPosetCon.rel_iff_mem_ker_of_le_of_isLUB`, and
  `BooleanPosetCon.eq_of_ker_eq_of_lowerBounds_upperBounds_compl`.

## Source correspondence

- Section 5, distributive poset identities `(D1)`–`(D4)`: `IsDistribD1`, `IsDistribD2`,
  `IsDistribD3`, `IsDistribD4`, `isDistribD1_iff_isDistribD2`, `isDistribD1_iff_isDistribD3`,
  `isDistribD1_iff_isDistribD4`.
- Section 5, uniqueness of complementation and Definition 5.1: `IsComplementOf`,
  `IsDistribPoset.compl_unique`, `compl_compl`, `compl_top`, `compl_bot`, `compl_le_compl_iff`,
  `lowerBounds_compl_pair`, `upperBounds_compl_pair`, `maxLowerBounds_compl_pair`,
  `minUpperBounds_compl_pair`, `BooleanPosetCon` API.
- Section 5, Lemma 5.4: `not_exists_posetCon_ker_eq_Ici_of_maxLowerBounds`,
  `not_exists_booleanPosetCon_ker_eq_Ici_of_maxLowerBounds`,
  `not_exists_booleanPosetCon_ker_eq_Ici_of_minUpperBounds`.
- Section 5, Pixley operator and Theorem 5.5: `IsPixleyOp`, `booleanPixleyOp`,
  `isPixleyOp_booleanPixleyOp`, `isCompatibleTernaryOp_booleanPixleyOp`,
  `equivalence_of_compatible_booleanPixleyOp`, `equivalence_of_compatible`,
  `booleanPosetConOfCompatible`.
- Section 5, Theorem 5.7:
  `BooleanPosetCon.minUpperBounds_compl_inter_ker_nonempty`,
  `BooleanPosetCon.rel_of_le_of_lowerBounds_upperBounds_compl_inter_ker_nonempty`,
  `BooleanPosetCon.rel_iff_mem_ker_of_le_of_isLUB`.
- Section 5, Corollary 5.8:
  `BooleanPosetCon.eq_of_ker_eq_of_lowerBounds_upperBounds_compl`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_17433

/-! ### Equivalence of distributive poset identities -/

section Distributivity

private theorem lowerBounds_upperBounds_lowerBounds_eq {P : Type*} [PartialOrder P] (A : Set P) :
    lowerBounds (upperBounds (lowerBounds A)) = lowerBounds A := by
  ext x
  exact ⟨fun hx a ha ↦ hx fun _ hb ↦ hb ha, fun hx _ hb ↦ hb hx⟩

private theorem upperBounds_lowerBounds_upperBounds_eq {P : Type*} [PartialOrder P] (A : Set P) :
    upperBounds (lowerBounds (upperBounds A)) = upperBounds A := by
  ext x
  exact ⟨fun hx a ha ↦ hx fun _ hb ↦ hb ha, fun hx _ hb ↦ hb hx⟩

/-- Cone distributivity identity `L(U(x, y), z) = LU(L(x, z) ∪ L(y, z))`. -/
def IsDistribD1 (P : Type*) [PartialOrder P] : Prop :=
  ∀ x y z : P,
    lowerBounds (insert z (upperBounds {x, y})) =
      lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z}))

/-- Definitional unfolding of `IsDistribD1`. -/
theorem isDistribD1_def (P : Type*) [PartialOrder P] :
    IsDistribD1 P =
      (∀ x y z : P,
        lowerBounds (insert z (upperBounds {x, y})) =
          lowerBounds (upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z}))) :=
  rfl

/-- `IsDistribPoset` is equivalent to `IsDistribD1`. -/
theorem isDistribPoset_iff_isDistribD1 (P : Type*) [PartialOrder P] :
    IsDistribPoset P ↔ IsDistribD1 P :=
  ⟨fun h ↦ h.distrib_d1, fun h ↦ ⟨h⟩⟩

/-- Cone distributivity identity `UL(U(x, y), z) = U(L(x, z) ∪ L(y, z))`. -/
def IsDistribD2 (P : Type*) [PartialOrder P] : Prop :=
  ∀ x y z : P,
    upperBounds (lowerBounds (insert z (upperBounds {x, y}))) =
      upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})

/-- Definitional unfolding of `IsDistribD2`. -/
theorem isDistribD2_def (P : Type*) [PartialOrder P] :
    IsDistribD2 P =
      (∀ x y z : P,
        upperBounds (lowerBounds (insert z (upperBounds {x, y}))) =
          upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z})) :=
  rfl

/-- Cone distributivity identity `U(L(x, y), z) = UL(U(x, z) ∪ U(y, z))`. -/
def IsDistribD3 (P : Type*) [PartialOrder P] : Prop :=
  ∀ x y z : P,
    upperBounds (insert z (lowerBounds {x, y})) =
      upperBounds (lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z}))

/-- Definitional unfolding of `IsDistribD3`. -/
theorem isDistribD3_def (P : Type*) [PartialOrder P] :
    IsDistribD3 P =
      (∀ x y z : P,
        upperBounds (insert z (lowerBounds {x, y})) =
          upperBounds (lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z}))) :=
  rfl

/-- Cone distributivity identity `LU(L(x, y), z) = L(U(x, z) ∪ U(y, z))`. -/
def IsDistribD4 (P : Type*) [PartialOrder P] : Prop :=
  ∀ x y z : P,
    lowerBounds (upperBounds (insert z (lowerBounds {x, y}))) =
      lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z})

/-- Definitional unfolding of `IsDistribD4`. -/
theorem isDistribD4_def (P : Type*) [PartialOrder P] :
    IsDistribD4 P =
      (∀ x y z : P,
        lowerBounds (upperBounds (insert z (lowerBounds {x, y}))) =
          lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z})) :=
  rfl

/-- Equivalence of the first and second cone distributivity identities. -/
theorem isDistribD1_iff_isDistribD2 (P : Type*) [PartialOrder P] :
    IsDistribD1 P ↔ IsDistribD2 P := by
  constructor
  · intro h x y z
    have h1 := congrArg upperBounds (h x y z)
    rwa [upperBounds_lowerBounds_upperBounds_eq] at h1
  · intro h x y z
    have h1 := congrArg lowerBounds (h x y z)
    rwa [lowerBounds_upperBounds_lowerBounds_eq] at h1

/-- Equivalence of the third and fourth cone distributivity identities. -/
theorem isDistribD3_iff_isDistribD4 (P : Type*) [PartialOrder P] :
    IsDistribD3 P ↔ IsDistribD4 P :=
  isDistribD1_iff_isDistribD2 Pᵒᵈ

private theorem isDistribD1_imp_isDistribD4 (P : Type*) [PartialOrder P]
    (hD1 : IsDistribD1 P) : IsDistribD4 P := by
  intro x y z
  apply Set.Subset.antisymm
  · intro u hu v hv
    apply hu
    rcases hv with hv | hv
    · rintro t (rfl | ht)
      · exact hv (Set.mem_insert_of_mem x rfl)
      · exact (ht (Set.mem_insert x {y})).trans (hv (Set.mem_insert x {z}))
    · rintro t (rfl | ht)
      · exact hv (Set.mem_insert_of_mem y rfl)
      · exact (ht (Set.mem_insert_of_mem x rfl)).trans (hv (Set.mem_insert y {z}))
  · intro u hu w hw
    have hzw : z ≤ w := hw (Set.mem_insert z _)
    have hxyw : ∀ t ∈ lowerBounds {x, y}, t ≤ w := fun t ht ↦ hw (Set.mem_insert_of_mem z ht)
    have h_uw : ∀ {a : P}, upperBounds {a, z} ⊆ upperBounds {x, z} ∪ upperBounds {y, z} →
        u ∈ lowerBounds (upperBounds {a, w}) := by
      intro a ha v hv
      apply hu (ha ?_)
      rintro q (hq | hq)
      · exact hq ▸ hv (Set.mem_insert a {w})
      · obtain rfl := Set.mem_singleton_iff.mp hq
        exact hzw.trans (hv (Set.mem_insert_of_mem a rfl))
    have huxw := h_uw Set.subset_union_left
    have huyw := h_uw Set.subset_union_right
    have hxu_w : w ∈ upperBounds (lowerBounds {x, u}) := by
      intro s hs
      have hsx : s ≤ x := hs (Set.mem_insert x {u})
      have hsu : s ≤ u := hs (Set.mem_insert_of_mem x rfl)
      have hs_ins : s ∈ lowerBounds (insert s (upperBounds {y, w})) := by
        rintro v (hv | hv)
        · exact le_of_eq hv.symm
        · exact hsu.trans (huyw hv)
      rw [hD1 y w s] at hs_ins
      apply hs_ins
      rintro t (ht | ht)
      · refine hxyw t ?_
        rintro q (hq | hq)
        · rw [hq]; exact (ht (Set.mem_insert_of_mem y rfl)).trans hsx
        · rw [Set.mem_singleton_iff.mp hq]; exact ht (Set.mem_insert y {s})
      · exact ht (Set.mem_insert w {s})
    have hu_ins : u ∈ lowerBounds (insert u (upperBounds {x, w})) := by
      rintro v (hv | hv)
      · exact le_of_eq hv.symm
      · exact huxw hv
    rw [hD1 x w u] at hu_ins
    apply hu_ins
    rintro s (hs | hs)
    · exact hxu_w hs
    · exact hs (Set.mem_insert w {u})

private theorem isDistribD4_iff_isDistribD2_dual (P : Type*) [PartialOrder P] :
    IsDistribD4 P ↔ IsDistribD2 Pᵒᵈ :=
  Iff.rfl

/-- Equivalence of the first and fourth cone distributivity identities. -/
theorem isDistribD1_iff_isDistribD4 (P : Type*) [PartialOrder P] :
    IsDistribD1 P ↔ IsDistribD4 P := by
  constructor
  · exact isDistribD1_imp_isDistribD4 P
  · intro hD4
    rw [isDistribD4_iff_isDistribD2_dual, ← isDistribD1_iff_isDistribD2] at hD4
    have hD4_dual : IsDistribD4 Pᵒᵈ := isDistribD1_imp_isDistribD4 Pᵒᵈ hD4
    exact (isDistribD3_iff_isDistribD4 Pᵒᵈ).mpr hD4_dual

/-- Equivalence of the first and third cone distributivity identities. -/
theorem isDistribD1_iff_isDistribD3 (P : Type*) [PartialOrder P] :
    IsDistribD1 P ↔ IsDistribD3 P :=
  (isDistribD1_iff_isDistribD4 P).trans (isDistribD3_iff_isDistribD4 P).symm

/-- Second cone distributivity identity in a distributive poset. -/
theorem IsDistribPoset.distrib_d2 {P : Type*} [PartialOrder P] [IsDistribPoset P] (x y z : P) :
    upperBounds (lowerBounds (insert z (upperBounds {x, y}))) =
      upperBounds (lowerBounds {x, z} ∪ lowerBounds {y, z}) :=
  ((isDistribD1_iff_isDistribD2 P).mp IsDistribPoset.distrib_d1) x y z

/-- Third cone distributivity identity in a distributive poset. -/
theorem IsDistribPoset.distrib_d3 {P : Type*} [PartialOrder P] [IsDistribPoset P] (x y z : P) :
    upperBounds (insert z (lowerBounds {x, y})) =
      upperBounds (lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z})) :=
  ((isDistribD1_iff_isDistribD3 P).mp IsDistribPoset.distrib_d1) x y z

/-- Fourth cone distributivity identity in a distributive poset. -/
theorem IsDistribPoset.distrib_d4 {P : Type*} [PartialOrder P] [IsDistribPoset P] (x y z : P) :
    lowerBounds (upperBounds (insert z (lowerBounds {x, y}))) =
      lowerBounds (upperBounds {x, z} ∪ upperBounds {y, z}) :=
  ((isDistribD1_iff_isDistribD4 P).mp IsDistribPoset.distrib_d1) x y z

end Distributivity

/-! ### Uniqueness of complementation, involution, and De Morgan cone laws -/

section Complementation

/-- An element `y` is a complement of `x` in a bounded poset if `U(x, y) = {⊤}` and
`L(x, y) = {⊥}`. -/
def IsComplementOf {P : Type*} [PartialOrder P] [BoundedOrder P] (x y : P) : Prop :=
  upperBounds {x, y} = {⊤} ∧ lowerBounds {x, y} = {⊥}

/-- Definitional unfolding of `IsComplementOf`. -/
theorem isComplementOf_def {P : Type*} [PartialOrder P] [BoundedOrder P] (x y : P) :
    IsComplementOf x y = (upperBounds {x, y} = {⊤} ∧ lowerBounds {x, y} = {⊥}) :=
  rfl

/-- Complementarity is symmetric. -/
theorem isComplementOf_symm {P : Type*} [PartialOrder P] [BoundedOrder P] {x y : P}
    (h : IsComplementOf x y) : IsComplementOf y x := by
  rw [isComplementOf_def, Set.pair_comm]
  exact h

/-- In a distributive bounded poset, any two complements of an element coincide. -/
theorem IsDistribPoset.eq_of_isComplementOf {P : Type*} [PartialOrder P] [BoundedOrder P]
    [IsDistribPoset P] {x y₁ y₂ : P}
    (h₁ : IsComplementOf x y₁) (h₂ : IsComplementOf x y₂) : y₁ = y₂ := by
  have hle : ∀ {a b : P}, IsComplementOf x a → IsComplementOf x b → a ≤ b := by
    intro a b ha hb
    have ha_ins : a ∈ lowerBounds (insert a (upperBounds {x, b})) := by
      rw [hb.1]
      rintro u (rfl | hu)
      · exact le_rfl
      · obtain rfl := hu
        exact le_top
    rw [IsDistribPoset.distrib_d1 x b a] at ha_ins
    apply ha_ins
    rintro w (hw | hw)
    · rw [ha.2, Set.mem_singleton_iff] at hw
      subst hw
      exact bot_le
    · exact hw (Set.mem_insert b {a})
  exact le_antisymm (hle h₁ h₂) (hle h₂ h₁)

/-- A distributive bounded poset admits at most one complementation operation. -/
theorem IsDistribPoset.compl_unique {P : Type*} [PartialOrder P] [BoundedOrder P]
    [IsDistribPoset P] {c₁ c₂ : P → P}
    (hu₁ : ∀ x : P, upperBounds {x, c₁ x} = {⊤})
    (hl₁ : ∀ x : P, lowerBounds {x, c₁ x} = {⊥})
    (hu₂ : ∀ x : P, upperBounds {x, c₂ x} = {⊤})
    (hl₂ : ∀ x : P, lowerBounds {x, c₂ x} = {⊥}) :
    c₁ = c₂ := by
  funext x
  exact IsDistribPoset.eq_of_isComplementOf ⟨hu₁ x, hl₁ x⟩ ⟨hu₂ x, hl₂ x⟩

section BooleanPosetLaws

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P] [IsBooleanPoset P]

/-- Every element and its complement are complementary in a Boolean poset. -/
theorem isComplementOf_compl (x : P) : IsComplementOf x xᶜ :=
  ⟨IsComplementedPoset.upperBounds_compl x, IsComplementedPoset.lowerBounds_compl x⟩

/-- Complementation in a Boolean poset is involutive: `xᶜᶜ = x`. -/
@[simp]
theorem compl_compl (x : P) : xᶜᶜ = x :=
  IsDistribPoset.eq_of_isComplementOf (isComplementOf_compl xᶜ)
    (isComplementOf_symm (isComplementOf_compl x))

/-- The complement of the top element is the bottom element: `⊤ᶜ = ⊥`. -/
@[simp]
theorem compl_top : (⊤ : P)ᶜ = ⊥ := by
  have hmem : (⊤ : P)ᶜ ∈ lowerBounds {(⊤ : P), (⊤ : P)ᶜ} := by
    rintro u (rfl | hu)
    · exact le_top
    · obtain rfl := hu
      exact le_rfl
  rw [IsComplementedPoset.lowerBounds_compl (⊤ : P), Set.mem_singleton_iff] at hmem
  exact hmem

/-- The complement of the bottom element is the top element: `⊥ᶜ = ⊤`. -/
@[simp]
theorem compl_bot : (⊥ : P)ᶜ = ⊤ := by
  have h := congrArg Compl.compl (compl_top (P := P))
  rw [compl_compl] at h
  exact h.symm

/-- Complementation in a Boolean poset is an antitone order-involution: `yᶜ ≤ xᶜ ↔ x ≤ y`. -/
@[simp]
theorem compl_le_compl_iff {x y : P} : yᶜ ≤ xᶜ ↔ x ≤ y := by
  have hant : ∀ {a b : P}, a ≤ b → bᶜ ≤ aᶜ := by
    intro a b hab
    have hub : upperBounds {b, aᶜ} = {⊤} := by
      apply Set.Subset.antisymm
      · intro u hu
        have hu' : u ∈ upperBounds {a, aᶜ} := by
          rintro v (hv | hv)
          · exact hv ▸ hab.trans (hu (Set.mem_insert b {aᶜ}))
          · obtain rfl := Set.mem_singleton_iff.mp hv
            exact hu (Set.mem_insert_of_mem b rfl)
        rwa [IsComplementedPoset.upperBounds_compl a] at hu'
      · rintro u rfl
        rintro v (hv | hv) <;> exact le_top
    have hyc : bᶜ ∈ lowerBounds (insert bᶜ (upperBounds {b, aᶜ})) := by
      rw [hub]
      rintro u (rfl | hu)
      · exact le_rfl
      · obtain rfl := hu
        exact le_top
    rw [IsDistribPoset.distrib_d1 b aᶜ bᶜ] at hyc
    apply hyc
    rintro w (hw | hw)
    · rw [IsComplementedPoset.lowerBounds_compl b, Set.mem_singleton_iff] at hw
      subst hw
      exact bot_le
    · exact hw (Set.mem_insert aᶜ {bᶜ})
  refine ⟨fun h ↦ ?_, hant⟩
  simpa using hant h

/-- Lower cone De Morgan law: `L(xᶜ, yᶜ) = {uᶜ | u ∈ U(x, y)}`. -/
theorem lowerBounds_compl_pair (x y : P) :
    lowerBounds {xᶜ, yᶜ} = compl '' upperBounds {x, y} := by
  ext z
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, Set.mem_image, mem_upperBounds]
  constructor
  · rintro ⟨hzx, hzy⟩
    exact ⟨zᶜ, ⟨compl_le_compl_iff.mp (by simpa using hzx),
      compl_le_compl_iff.mp (by simpa using hzy)⟩, compl_compl z⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨compl_le_compl_iff.mpr hu.1, compl_le_compl_iff.mpr hu.2⟩

/-- Upper cone De Morgan law: `U(xᶜ, yᶜ) = {uᶜ | u ∈ L(x, y)}`. -/
theorem upperBounds_compl_pair (x y : P) :
    upperBounds {xᶜ, yᶜ} = compl '' lowerBounds {x, y} := by
  have h := congrArg (Set.image Compl.compl) (lowerBounds_compl_pair xᶜ yᶜ)
  simpa [Set.image_image, compl_compl] using h.symm

/-- Maximal lower bounds of complements: `Max L(xᶜ, yᶜ) = {uᶜ | u ∈ Min U(x, y)}`. -/
theorem maxLowerBounds_compl_pair (x y : P) :
    maxLowerBounds xᶜ yᶜ = compl '' minUpperBounds x y := by
  ext m
  simp only [mem_maxLowerBounds_iff, Set.mem_image, mem_minUpperBounds_iff]
  constructor
  · rintro ⟨hmx, hmy, hmax⟩
    refine ⟨mᶜ, ⟨compl_le_compl_iff.mp (by simpa using hmx),
      compl_le_compl_iff.mp (by simpa using hmy), ?_⟩, compl_compl m⟩
    intro z hxz hyz hzm
    have hzc : zᶜ = m := hmax zᶜ (compl_le_compl_iff.mpr hxz) (compl_le_compl_iff.mpr hyz)
      (compl_le_compl_iff.mp (by simpa using hzm))
    simpa using congrArg Compl.compl hzc
  · rintro ⟨u, ⟨hxu, hyu, hmin⟩, rfl⟩
    refine ⟨compl_le_compl_iff.mpr hxu, compl_le_compl_iff.mpr hyu, ?_⟩
    intro z hzx hzy huz
    have hzc : zᶜ = u := hmin zᶜ (compl_le_compl_iff.mp (by simpa using hzx))
      (compl_le_compl_iff.mp (by simpa using hzy)) (compl_le_compl_iff.mp (by simpa using huz))
    simpa using congrArg Compl.compl hzc

/-- Minimal upper bounds of complements: `Min U(xᶜ, yᶜ) = {uᶜ | u ∈ Max L(x, y)}`. -/
theorem minUpperBounds_compl_pair (x y : P) :
    minUpperBounds xᶜ yᶜ = compl '' maxLowerBounds x y := by
  have h := congrArg (Set.image Compl.compl) (maxLowerBounds_compl_pair xᶜ yᶜ)
  simpa [Set.image_image, compl_compl] using h.symm

end BooleanPosetLaws

end Complementation

/-! ### Basic API for congruences on Boolean posets -/

namespace BooleanPosetCon

section Basic

variable {P : Type*} [PartialOrder P] [Compl P] (Θ Φ : BooleanPosetCon P)

/-- Reflexivity of a Boolean poset congruence. -/
@[refl]
theorem refl (x : P) : Θ x x :=
  Θ.toPosetCon.refl x

/-- Symmetry of a Boolean poset congruence. -/
@[symm]
theorem symm {x y : P} (h : Θ x y) : Θ y x :=
  Θ.toPosetCon.symm h

/-- Transitivity of a Boolean poset congruence. -/
@[trans]
theorem trans {x y z : P} (h₁ : Θ x y) (h₂ : Θ y z) : Θ x z :=
  Θ.toPosetCon.trans h₁ h₂

/-- The congruence class `[a]Θ := {x : P | Θ a x}`. -/
def eqClass (a : P) : Set P :=
  Θ.toPosetCon.eqClass a

/-- Definitional unfolding of `BooleanPosetCon.eqClass`. -/
theorem eqClass_def (a : P) : Θ.eqClass a = {x : P | Θ a x} :=
  rfl

/-- Membership characterization for `BooleanPosetCon.eqClass`. -/
@[simp, grind =]
theorem mem_eqClass_iff {a x : P} : x ∈ Θ.eqClass a ↔ Θ a x :=
  Iff.rfl

/-- Every element belongs to its own congruence class. -/
theorem mem_eqClass_self (a : P) : a ∈ Θ.eqClass a :=
  Θ.refl a

/-- Two elements have the same congruence class if and only if they are congruent. -/
theorem eqClass_eq_iff {a b : P} : Θ.eqClass a = Θ.eqClass b ↔ Θ a b :=
  Θ.toPosetCon.eqClass_eq_iff

/-- Definitional unfolding of `≤` on `BooleanPosetCon P`. -/
theorem le_def : Θ ≤ Φ ↔ ∀ ⦃x y : P⦄, Θ x y → Φ x y :=
  Iff.rfl

/-- The kernel `[1]Θ` of a Boolean poset congruence when `P` has a top element. -/
def ker [OrderTop P] : Set P :=
  Θ.toPosetCon.ker

/-- Definitional unfolding of `BooleanPosetCon.ker`. -/
theorem ker_def [OrderTop P] : Θ.ker = Θ.eqClass ⊤ :=
  rfl

/-- Membership characterization for `BooleanPosetCon.ker`. -/
@[simp, grind =]
theorem mem_ker_iff [OrderTop P] {x : P} : x ∈ Θ.ker ↔ Θ ⊤ x :=
  Iff.rfl

/-- The top element always belongs to `Θ.ker`. -/
theorem top_mem_ker [OrderTop P] : (⊤ : P) ∈ Θ.ker :=
  Θ.refl ⊤

/-- The diagonal Boolean poset congruence `Δ` when `maxLowerBounds` and `minUpperBounds` are
everywhere nonempty. -/
def diag (hL : ∀ x y : P, (maxLowerBounds x y).Nonempty)
    (hU : ∀ x y : P, (minUpperBounds x y).Nonempty) : BooleanPosetCon P where
  toPosetCon := PosetCon.diag hL hU
  compl := by
    rintro a b rfl
    rfl

/-- The universal Boolean poset congruence `∇` when `maxLowerBounds` and `minUpperBounds` are
everywhere nonempty. -/
def univ (hL : ∀ x y : P, (maxLowerBounds x y).Nonempty)
    (hU : ∀ x y : P, (minUpperBounds x y).Nonempty) : BooleanPosetCon P where
  toPosetCon := PosetCon.univ hL hU
  compl _ := trivial

end Basic

end BooleanPosetCon

/-! ### Kernel obstruction lemma -/

section KernelObstruction

/-- In a poset with top element `⊤`, `⊤` is the least upper bound of `{b, d}` if and only if
`Min U(b, d) = {⊤}`. -/
theorem isLUB_pair_top_iff_minUpperBounds_eq_singleton {P : Type*} [PartialOrder P] [OrderTop P]
    {b d : P} :
    IsLUB {b, d} ⊤ ↔ minUpperBounds b d = {⊤} := by
  constructor
  · exact minUpperBounds_eq_singleton_of_isLUB
  · intro hmin
    refine ⟨?_, ?_⟩
    · rintro x (rfl | hx) <;> exact le_top
    · intro u hu
      have htop : (⊤ : P) ∈ minUpperBounds b d := by simp [hmin]
      rw [mem_minUpperBounds_iff] at htop
      exact le_of_eq (htop.2.2 u (hu (Set.mem_insert b {d}))
        (hu (Set.mem_insert_of_mem b rfl)) le_top).symm

private theorem false_of_posetCon_ker_eq_Ici_of_isLUB_top {P : Type*} [PartialOrder P] [OrderTop P]
    {Θ : PosetCon P} {a x y d : P} (hker : Θ.ker = Set.Ici a)
    (hxy : Θ x y) (hd : d ∈ upperBounds {x} \ Set.Ici a) (hlub : IsLUB {y, d} ⊤) : False := by
  obtain ⟨w₁, hw₁, w₂, hw₂, hw⟩ := Θ.minU hxy (Θ.refl d)
  rw [minUpperBounds_eq_singleton_of_le (hd.1 (Set.mem_singleton x)), Set.mem_singleton_iff] at hw₁
  rw [minUpperBounds_eq_singleton_of_isLUB hlub, Set.mem_singleton_iff] at hw₂
  rw [hw₁, hw₂] at hw
  have hd_ker : d ∈ Θ.ker := Θ.symm hw
  rw [hker] at hd_ker
  exact hd.2 hd_ker

/-- Kernel obstruction (i) in any poset with a top element: if there exists `b` such that for
every `c ∈ Max L(a, b)` there exists `d ∈ U(c) \ [a, 1]` with `b ∨ d = 1`, then `[a, 1]` is not
the kernel of any poset congruence. -/
theorem not_exists_posetCon_ker_eq_Ici_of_maxLowerBounds {P : Type*} [PartialOrder P] [OrderTop P]
    {a : P}
    (h : ∃ b : P, ∀ c ∈ maxLowerBounds a b,
      ∃ d ∈ upperBounds {c} \ Set.Ici a, IsLUB {b, d} ⊤) :
    ¬ ∃ Θ : PosetCon P, Θ.ker = Set.Ici a := by
  rintro ⟨Θ, hker⟩
  obtain ⟨b, hb⟩ := h
  have ha_ker : a ∈ Θ.ker := hker ▸ le_rfl
  obtain ⟨c, hc, u, hu, hcu⟩ := Θ.maxL (Θ.symm ha_ker) (Θ.refl b)
  rw [maxLowerBounds_eq_singleton_of_ge le_top, Set.mem_singleton_iff] at hu
  subst hu
  obtain ⟨d, hd, hlub⟩ := hb c hc
  exact false_of_posetCon_ker_eq_Ici_of_isLUB_top hker hcu hd hlub

/-- Variant of `not_exists_posetCon_ker_eq_Ici_of_maxLowerBounds` formulated via
`Min U(b, d) = {⊤}`. -/
theorem not_exists_posetCon_ker_eq_Ici_of_maxLowerBounds' {P : Type*} [PartialOrder P]
    [OrderTop P] {a : P}
    (h : ∃ b : P, ∀ c ∈ maxLowerBounds a b,
      ∃ d ∈ upperBounds {c} \ Set.Ici a, minUpperBounds b d = {⊤}) :
    ¬ ∃ Θ : PosetCon P, Θ.ker = Set.Ici a := by
  apply not_exists_posetCon_ker_eq_Ici_of_maxLowerBounds
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun c hc ↦ let ⟨d, hd, hmin⟩ := hb c hc;
    ⟨d, hd, (isLUB_pair_top_iff_minUpperBounds_eq_singleton).mpr hmin⟩⟩

/-- Specialization of kernel obstruction (i) to Boolean poset congruences. -/
theorem not_exists_booleanPosetCon_ker_eq_Ici_of_maxLowerBounds {P : Type*} [PartialOrder P]
    [OrderTop P] [Compl P] {a : P}
    (h : ∃ b : P, ∀ c ∈ maxLowerBounds a b,
      ∃ d ∈ upperBounds {c} \ Set.Ici a, IsLUB {b, d} ⊤) :
    ¬ ∃ Θ : BooleanPosetCon P, Θ.ker = Set.Ici a := by
  rintro ⟨Θ, hker⟩
  exact not_exists_posetCon_ker_eq_Ici_of_maxLowerBounds h ⟨Θ.toPosetCon, hker⟩

/-- Variant of `not_exists_booleanPosetCon_ker_eq_Ici_of_maxLowerBounds` formulated via
`Min U(b, d) = {⊤}`. -/
theorem not_exists_booleanPosetCon_ker_eq_Ici_of_maxLowerBounds' {P : Type*} [PartialOrder P]
    [OrderTop P] [Compl P] {a : P}
    (h : ∃ b : P, ∀ c ∈ maxLowerBounds a b,
      ∃ d ∈ upperBounds {c} \ Set.Ici a, minUpperBounds b d = {⊤}) :
    ¬ ∃ Θ : BooleanPosetCon P, Θ.ker = Set.Ici a := by
  rintro ⟨Θ, hker⟩
  exact not_exists_posetCon_ker_eq_Ici_of_maxLowerBounds' h ⟨Θ.toPosetCon, hker⟩

/-- Kernel obstruction (ii) in a Boolean poset: if there exists `b` such that for every
`c ∈ Min U(aᶜ, b)` there exists `d ∈ U(b) \ [a, 1]` with `c ∨ d = 1`, then `[a, 1]` is not the
kernel of any Boolean poset congruence. -/
theorem not_exists_booleanPosetCon_ker_eq_Ici_of_minUpperBounds {P : Type*} [PartialOrder P]
    [BoundedOrder P] [Compl P] [IsBooleanPoset P] {a : P}
    (h : ∃ b : P, ∀ c ∈ minUpperBounds aᶜ b,
      ∃ d ∈ upperBounds {b} \ Set.Ici a, IsLUB {c, d} ⊤) :
    ¬ ∃ Θ : BooleanPosetCon P, Θ.ker = Set.Ici a := by
  rintro ⟨Θ, hker⟩
  obtain ⟨b, hb⟩ := h
  have ha_ker : a ∈ Θ.ker := hker ▸ le_rfl
  have hbot_ac : Θ ⊥ aᶜ := by
    have hcomp := Θ.compl ha_ker
    rwa [compl_top] at hcomp
  obtain ⟨u, hu, c, hc, huc⟩ := Θ.minU hbot_ac (Θ.refl b)
  rw [minUpperBounds_eq_singleton_of_le bot_le, Set.mem_singleton_iff] at hu
  rw [hu] at huc
  obtain ⟨d, hd, hlub⟩ := hb c hc
  exact false_of_posetCon_ker_eq_Ici_of_isLUB_top hker huc hd hlub

/-- Variant of `not_exists_booleanPosetCon_ker_eq_Ici_of_minUpperBounds` formulated via
`Min U(c, d) = {⊤}`. -/
theorem not_exists_booleanPosetCon_ker_eq_Ici_of_minUpperBounds' {P : Type*} [PartialOrder P]
    [BoundedOrder P] [Compl P] [IsBooleanPoset P] {a : P}
    (h : ∃ b : P, ∀ c ∈ minUpperBounds aᶜ b,
      ∃ d ∈ upperBounds {b} \ Set.Ici a, minUpperBounds c d = {⊤}) :
    ¬ ∃ Θ : BooleanPosetCon P, Θ.ker = Set.Ici a := by
  apply not_exists_booleanPosetCon_ker_eq_Ici_of_minUpperBounds
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fun c hc ↦ let ⟨d, hd, hmin⟩ := hb c hc;
    ⟨d, hd, (isLUB_pair_top_iff_minUpperBounds_eq_singleton).mpr hmin⟩⟩

end KernelObstruction

/-! ### Pixley operator and congruence criterion -/

section Pixley

/-- A ternary set-valued operator `T : P → P → P → Set P` is a *Pixley operator* if
`T(x, z, z) = {x}`, `T(x, y, x) = {x}`, and `T(x, x, z) = {z}` for all `x, y, z : P`. -/
def IsPixleyOp {P : Type*} (T : P → P → P → Set P) : Prop :=
  (∀ x z : P, T x z z = {x}) ∧
    (∀ x y : P, T x y x = {x}) ∧
    (∀ x z : P, T x x z = {z})

/-- Definitional unfolding of `IsPixleyOp`. -/
theorem isPixleyOp_def {P : Type*} (T : P → P → P → Set P) :
    IsPixleyOp T =
      ((∀ x z : P, T x z z = {x}) ∧
        (∀ x y : P, T x y x = {x}) ∧
        (∀ x z : P, T x x z = {z})) :=
  rfl

/-- The ternary Pixley operator on a Boolean poset defined by
`T(x, y, z) := Min U(Max L(x, z) ∪ Max L(x, yᶜ) ∪ Max L(xᶜ, yᶜ, z))`. -/
def booleanPixleyOp {P : Type*} [PartialOrder P] [Compl P] (x y z : P) : Set P :=
  minUpperBoundsSet
    (maxLowerBounds x z ∪ maxLowerBounds x yᶜ ∪ maxLowerBoundsTriple xᶜ yᶜ z)

/-- Definitional unfolding of `booleanPixleyOp`. -/
theorem booleanPixleyOp_def {P : Type*} [PartialOrder P] [Compl P] (x y z : P) :
    booleanPixleyOp x y z =
      minUpperBoundsSet
        (maxLowerBounds x z ∪ maxLowerBounds x yᶜ ∪ maxLowerBoundsTriple xᶜ yᶜ z) :=
  rfl

private theorem minimal_mem_Ici {P : Type*} [PartialOrder P] (x : P) :
    {m | Minimal (· ∈ Set.Ici x) m} = {x} := by
  ext m
  simp only [Set.mem_ofPred_eq, minimal_iff, Set.mem_Ici, Set.mem_singleton_iff]
  exact ⟨fun ⟨hxm, hmin⟩ ↦ hmin le_rfl hxm,
    fun hm ↦ hm ▸ ⟨le_rfl, fun _ hxz hzx ↦ le_antisymm hxz hzx⟩⟩

private theorem le_exists_mem_maxLowerBounds {P : Type*} [PartialOrder P] [WellFoundedGT P]
    {a b w : P} (hw : w ∈ lowerBounds {a, b}) :
    ∃ m ∈ maxLowerBounds a b, w ≤ m := by
  have hne : {z ∈ lowerBounds {a, b} | w ≤ z}.Nonempty := ⟨w, hw, le_rfl⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_wellFoundedGT (fun z ↦ z ∈ lowerBounds {a, b} ∧ w ≤ z) hne
  refine ⟨m, ?_, hm.prop.2⟩
  rw [maxLowerBounds_def, Set.mem_ofPred_eq, maximal_iff]
  exact ⟨hm.prop.1, fun z hz hmz ↦ hm.eq_of_le ⟨hz, hm.prop.2.trans hmz⟩ hmz⟩

private theorem le_of_upperBounds_lowerBounds_compl {P : Type*} [PartialOrder P] [BoundedOrder P]
    [Compl P] [IsBooleanPoset P] {a y u : P}
    (hu : u ∈ upperBounds (lowerBounds {a, y} ∪ lowerBounds {aᶜ, y})) : y ≤ u := by
  rw [← IsDistribPoset.distrib_d2 a aᶜ y] at hu
  apply hu
  rw [IsComplementedPoset.upperBounds_compl a]
  rintro v (rfl | hv)
  · exact le_rfl
  · obtain rfl := hv
    exact le_top

private theorem upperBounds_booleanPixley_first {P : Type*} [PartialOrder P] [BoundedOrder P]
    [Compl P] [IsBooleanPoset P] [WellFoundedGT P] (x z : P) :
    upperBounds (maxLowerBounds x z ∪ maxLowerBounds x zᶜ ∪ maxLowerBoundsTriple xᶜ zᶜ z) =
      Set.Ici x := by
  ext u
  simp only [mem_upperBounds, Set.mem_union, Set.mem_Ici]
  constructor
  · intro hu
    refine le_of_upperBounds_lowerBounds_compl (a := z) ?_
    rw [Set.pair_comm z x, Set.pair_comm zᶜ x]
    rintro w (hw | hw)
    · obtain ⟨m, hm, hwm⟩ := le_exists_mem_maxLowerBounds hw
      exact hwm.trans (hu m (Or.inl (Or.inl hm)))
    · obtain ⟨m, hm, hwm⟩ := le_exists_mem_maxLowerBounds hw
      exact hwm.trans (hu m (Or.inl (Or.inr hm)))
  · intro hxu w hw
    rcases hw with (hw | hw) | hw
    · exact ((mem_maxLowerBounds_iff.mp hw).1).trans hxu
    · exact ((mem_maxLowerBounds_iff.mp hw).1).trans hxu
    · obtain ⟨_, hwzc, hwz, _⟩ := mem_maxLowerBoundsTriple_iff.mp hw
      have hwbot : w ∈ lowerBounds {z, zᶜ} := by
        rintro v (rfl | hv)
        · exact hwz
        · obtain rfl := hv
          exact hwzc
      rw [IsComplementedPoset.lowerBounds_compl z, Set.mem_singleton_iff] at hwbot
      subst hwbot
      exact bot_le

private theorem upperBounds_booleanPixley_second {P : Type*} [PartialOrder P] [Compl P]
    (x y : P) :
    upperBounds (maxLowerBounds x x ∪ maxLowerBounds x yᶜ ∪ maxLowerBoundsTriple xᶜ yᶜ x) =
      Set.Ici x := by
  ext u
  simp only [mem_upperBounds, Set.mem_union, Set.mem_Ici]
  exact ⟨fun hu ↦ hu x (Or.inl (Or.inl (by simp))), fun hxu w hw ↦ by
    rcases hw with (hw | hw) | hw
    · rw [maxLowerBounds_self, Set.mem_singleton_iff] at hw; subst hw; exact hxu
    · exact ((mem_maxLowerBounds_iff.mp hw).1).trans hxu
    · exact ((mem_maxLowerBoundsTriple_iff.mp hw).2.2.1).trans hxu⟩

private theorem upperBounds_booleanPixley_third {P : Type*} [PartialOrder P] [BoundedOrder P]
    [Compl P] [IsBooleanPoset P] [WellFoundedGT P] (x z : P) :
    upperBounds (maxLowerBounds x z ∪ maxLowerBounds x xᶜ ∪ maxLowerBoundsTriple xᶜ xᶜ z) =
      Set.Ici z := by
  ext u
  simp only [mem_upperBounds, Set.mem_union, Set.mem_Ici]
  constructor
  · intro hu
    refine le_of_upperBounds_lowerBounds_compl (a := x) ?_
    rintro w (hw | hw)
    · obtain ⟨m, hm, hwm⟩ := le_exists_mem_maxLowerBounds hw
      exact hwm.trans (hu m (Or.inl (Or.inl hm)))
    · obtain ⟨m, hm, hwm⟩ := le_exists_mem_maxLowerBounds hw
      have hm3 : m ∈ maxLowerBoundsTriple xᶜ xᶜ z := by
        rw [mem_maxLowerBoundsTriple_iff]
        rw [mem_maxLowerBounds_iff] at hm
        exact ⟨hm.1, hm.1, hm.2.1, fun q hq _ hqz hmq ↦ hm.2.2 q hq hqz hmq⟩
      exact hwm.trans (hu m (Or.inr hm3))
  · intro hzu w hw
    rcases hw with (hw | hw) | hw
    · exact ((mem_maxLowerBounds_iff.mp hw).2.1).trans hzu
    · have hwbot : w ∈ lowerBounds {x, xᶜ} := maxLowerBounds_subset_lowerBounds x xᶜ hw
      rw [IsComplementedPoset.lowerBounds_compl x, Set.mem_singleton_iff] at hwbot
      subst hwbot
      exact bot_le
    · exact ((mem_maxLowerBoundsTriple_iff.mp hw).2.2.1).trans hzu

/-- On any Boolean poset satisfying the ACC, `booleanPixleyOp` is a Pixley operator. -/
theorem isPixleyOp_booleanPixleyOp {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P]
    [IsBooleanPoset P] [WellFoundedGT P] :
    IsPixleyOp (booleanPixleyOp (P := P)) := by
  refine ⟨fun x z ↦ ?_, fun x y ↦ ?_, fun x z ↦ ?_⟩
  · rw [booleanPixleyOp_def, minUpperBoundsSet_def, upperBounds_booleanPixley_first,
      minimal_mem_Ici]
  · rw [booleanPixleyOp_def, minUpperBoundsSet_def, upperBounds_booleanPixley_second,
      minimal_mem_Ici]
  · rw [booleanPixleyOp_def, minUpperBoundsSet_def, upperBounds_booleanPixley_third,
      minimal_mem_Ici]

/-- Any binary relation compatible with `maxLowerBounds`, `maxLowerBoundsTriple`,
`minUpperBoundsSet` on three-part unions, and `ᶜ` is compatible with `booleanPixleyOp`. -/
theorem isCompatibleTernaryOp_booleanPixleyOp {P : Type*} [PartialOrder P] [Compl P]
    {Θ : P → P → Prop}
    (hMaxL : IsCompatibleBinOp Θ maxLowerBounds)
    (hMaxL3 : IsCompatibleTernaryOp Θ maxLowerBoundsTriple)
    (hMinU3 : ∀ A₁ B₁ A₂ B₂ A₃ B₃ : Set P,
      (∃ u₁ ∈ A₁, ∃ v₁ ∈ B₁, Θ u₁ v₁) →
      (∃ u₂ ∈ A₂, ∃ v₂ ∈ B₂, Θ u₂ v₂) →
      (∃ u₃ ∈ A₃, ∃ v₃ ∈ B₃, Θ u₃ v₃) →
      ∃ u ∈ minUpperBoundsSet (A₁ ∪ A₂ ∪ A₃),
        ∃ v ∈ minUpperBoundsSet (B₁ ∪ B₂ ∪ B₃), Θ u v)
    (hCompl : IsCompatibleUnary Θ Compl.compl) :
    IsCompatibleTernaryOp Θ booleanPixleyOp := by
  intro a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃
  exact hMinU3 _ _ _ _ _ _
    (hMaxL a₁ b₁ a₃ b₃ h₁ h₃)
    (hMaxL a₁ b₁ a₂ᶜ b₂ᶜ h₁ (hCompl a₂ b₂ h₂))
    (hMaxL3 a₁ᶜ b₁ᶜ a₂ᶜ b₂ᶜ a₃ b₃ (hCompl a₁ b₁ h₁) (hCompl a₂ b₂ h₂) h₃)

/-- A reflexive binary relation on a Boolean poset satisfying the ACC that is compatible with
`booleanPixleyOp` is an equivalence relation. -/
theorem equivalence_of_compatible_booleanPixleyOp {P : Type*} [PartialOrder P] [BoundedOrder P]
    [Compl P] [IsBooleanPoset P] [WellFoundedGT P]
    {Θ : P → P → Prop}
    (hRefl : ∀ x : P, Θ x x)
    (hPixley : IsCompatibleTernaryOp Θ booleanPixleyOp) :
    Equivalence Θ where
  refl := hRefl
  symm {a b} hab := by
    obtain ⟨u, hu, v, hv, huv⟩ := hPixley a a a b b b (hRefl a) hab (hRefl b)
    obtain ⟨h1, _, h3⟩ := isPixleyOp_booleanPixleyOp (P := P)
    rw [h3 a b, Set.mem_singleton_iff] at hu
    rw [h1 a b, Set.mem_singleton_iff] at hv
    subst hu hv
    exact huv
  trans {a b c} hab hbc := by
    obtain ⟨u, hu, v, hv, huv⟩ := hPixley a b b b b c hab (hRefl b) hbc
    obtain ⟨h1, _, h3⟩ := isPixleyOp_booleanPixleyOp (P := P)
    rw [h1 a b, Set.mem_singleton_iff] at hu
    rw [h3 b c, Set.mem_singleton_iff] at hv
    subst hu hv
    exact huv

private def isAtomElem {P : Type*} [PartialOrder P] [OrderBot P] (p : P) : Prop :=
  p ≠ ⊥ ∧ ∀ b : P, b < p → b = ⊥

private def atomsBelow {P : Type*} [PartialOrder P] [OrderBot P] (x : P) : Set P :=
  {p : P | isAtomElem p ∧ p ≤ x}

private theorem exists_isAtomElem_le {P : Type*} [PartialOrder P] [OrderBot P] [WellFoundedLT P]
    {x : P} (hx : x ≠ ⊥) : ∃ p : P, isAtomElem p ∧ p ≤ x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases hmin : ∀ b : P, b < x → b = ⊥
    · exact ⟨x, ⟨hx, hmin⟩, le_rfl⟩
    · push Not at hmin
      obtain ⟨b, hbx, hb0⟩ := hmin
      obtain ⟨p, hp, hpb⟩ := ih b hbx hb0
      exact ⟨p, hp, hpb.trans hbx.le⟩

private theorem le_of_lowerBounds_compl_eq_bot {P : Type*} [PartialOrder P] [BoundedOrder P]
    [Compl P] [IsBooleanPoset P] {x y : P} (h : lowerBounds {x, yᶜ} = {⊥}) : x ≤ y := by
  have hd := IsDistribPoset.distrib_d3 x yᶜ y
  have htop : upperBounds ({yᶜ, y} : Set P) = {⊤} := by
    rw [Set.pair_comm]
    exact IsComplementedPoset.upperBounds_compl y
  have hunion : upperBounds ({x, y} : Set P) ∪ {⊤} = upperBounds {x, y} := by
    ext u
    simp only [Set.mem_union, Set.mem_singleton_iff, or_iff_left_iff_imp]
    rintro rfl _ _
    exact le_top
  rw [h, htop, hunion, upperBounds_lowerBounds_upperBounds_eq] at hd
  have hy : y ∈ upperBounds (insert y ({⊥} : Set P)) := by
    rintro v (rfl | hv)
    · exact le_rfl
    · obtain rfl := hv
      exact bot_le
  rw [hd] at hy
  exact hy (Set.mem_insert x {y})

private theorem le_iff_atomsBelow_subset {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P]
    [IsBooleanPoset P] [WellFoundedLT P] {x y : P} :
    x ≤ y ↔ atomsBelow x ⊆ atomsBelow y := by
  refine ⟨fun hxy p hp ↦ ⟨hp.1, hp.2.trans hxy⟩, fun hsub ↦ ?_⟩
  apply le_of_lowerBounds_compl_eq_bot
  ext z
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · by_contra hz0
    obtain ⟨p, hp, hpz⟩ := exists_isAtomElem_le hz0
    have hpx : p ≤ x := hpz.trans (hz (Set.mem_insert x {yᶜ}))
    have hpyc : p ≤ yᶜ := hpz.trans (hz (Set.mem_insert_of_mem x rfl))
    have hpy : p ≤ y := (hsub ⟨hp, hpx⟩).2
    have hpbot : p ∈ lowerBounds ({y, yᶜ} : Set P) := by
      rintro v (rfl | hv)
      · exact hpy
      · obtain rfl := hv
        exact hpyc
    rw [IsComplementedPoset.lowerBounds_compl y, Set.mem_singleton_iff] at hpbot
    exact hp.1 hpbot
  · rintro rfl _ _
    exact bot_le

private theorem mem_atomsBelow_compl {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P]
    [IsBooleanPoset P] {p x : P} (hp : isAtomElem p) :
    p ∈ atomsBelow xᶜ ↔ p ∉ atomsBelow x := by
  simp only [atomsBelow, Set.mem_ofPred_eq, hp, true_and]
  refine ⟨fun hpxc hpx ↦ ?_, fun hnpx ↦ ?_⟩
  · have hpbot : p ∈ lowerBounds ({x, xᶜ} : Set P) := by
      rintro v (rfl | hv)
      · exact hpx
      · obtain rfl := hv
        exact hpxc
    rw [IsComplementedPoset.lowerBounds_compl x, Set.mem_singleton_iff] at hpbot
    exact hp.1 hpbot
  · have hcompl : xᶜᶜ = x := compl_compl x
    have hlb : lowerBounds ({p, xᶜᶜ} : Set P) = {⊥} := by
      rw [hcompl]
      ext z
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hz ↦ ?_, ?_⟩
      · have hzp : z ≤ p := hz (Set.mem_insert p {x})
        have hzx : z ≤ x := hz (Set.mem_insert_of_mem p rfl)
        rcases lt_or_eq_of_le hzp with hlt | rfl
        · exact hp.2 z hlt
        · exact False.elim (hnpx hzx)
      · rintro rfl _ _
        exact bot_le
    exact le_of_lowerBounds_compl_eq_bot hlb

private theorem maxLowerBounds_atom_of_not_le {P : Type*} [PartialOrder P] [OrderBot P]
    {p x : P} (hp : isAtomElem p) (hnpx : ¬ (p ≤ x)) :
    maxLowerBounds x p = {⊥} := by
  ext z
  rw [maxLowerBounds_def, Set.mem_ofPred_eq, maximal_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hz, _⟩ ↦ ?_, ?_⟩
  · have hzp : z ≤ p := hz (Set.mem_insert_of_mem x rfl)
    have hzx : z ≤ x := hz (Set.mem_insert x {p})
    rcases lt_or_eq_of_le hzp with hlt | rfl
    · exact hp.2 z hlt
    · exact False.elim (hnpx hzx)
  · rintro rfl
    refine ⟨fun _ _ ↦ bot_le, fun w hw _ ↦ ?_⟩
    have hwp : w ≤ p := hw (Set.mem_insert_of_mem x rfl)
    have hwx : w ≤ x := hw (Set.mem_insert x {p})
    rcases lt_or_eq_of_le hwp with hlt | rfl
    · exact (hp.2 w hlt).symm
    · exact False.elim (hnpx hwx)

private theorem rel_bot_iff_bot_rel {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P]
    [IsBooleanPoset P] {Θ : P → P → Prop}
    (hRefl : ∀ x : P, Θ x x) (hMaxL : IsCompatibleBinOp Θ maxLowerBounds)
    (hCompl : IsCompatibleUnary Θ Compl.compl) (x : P) :
    Θ x ⊥ ↔ Θ ⊥ x := by
  refine ⟨fun hx0 ↦ ?_, fun h0x ↦ ?_⟩
  · have hx' : Θ xᶜ ⊤ := by
      have h := hCompl x ⊥ hx0
      rwa [compl_bot] at h
    obtain ⟨u, hu, v, hv, huv⟩ := hMaxL xᶜ ⊤ x x hx' (hRefl x)
    have hbot : maxLowerBounds xᶜ x = {⊥} := by
      rw [maxLowerBounds_comm, maxLowerBounds_def]
      ext z
      rw [Set.mem_ofPred_eq, maximal_iff, IsComplementedPoset.lowerBounds_compl x,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ hz ▸ ⟨rfl, fun _ hw _ ↦ (Set.mem_singleton_iff.mp hw).symm⟩⟩
    rw [hbot, Set.mem_singleton_iff] at hu
    rw [maxLowerBounds_comm, maxLowerBounds_eq_singleton_of_le le_top,
      Set.mem_singleton_iff] at hv
    rwa [← hu, ← hv]
  · have hx' : Θ ⊤ xᶜ := by
      have h := hCompl ⊥ x h0x
      rwa [compl_bot] at h
    obtain ⟨u, hu, v, hv, huv⟩ := hMaxL x x ⊤ xᶜ (hRefl x) hx'
    have hbot : maxLowerBounds x xᶜ = {⊥} := by
      rw [maxLowerBounds_def]
      ext z
      rw [Set.mem_ofPred_eq, maximal_iff, IsComplementedPoset.lowerBounds_compl x,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨hz, _⟩ ↦ hz, fun hz ↦ hz ▸ ⟨rfl, fun _ hw _ ↦ (Set.mem_singleton_iff.mp hw).symm⟩⟩
    rw [maxLowerBounds_eq_singleton_of_le le_top, Set.mem_singleton_iff] at hu
    rw [hbot, Set.mem_singleton_iff] at hv
    rwa [← hu, ← hv]

private theorem atomsBelow_sdiff_subset_of_rel {P : Type*} [PartialOrder P] [BoundedOrder P]
    [Compl P] [IsBooleanPoset P] {Θ : P → P → Prop}
    (hRefl : ∀ x : P, Θ x x) (hMaxL : IsCompatibleBinOp Θ maxLowerBounds)
    (hCompl : IsCompatibleUnary Θ Compl.compl) {x y : P} (hxy : Θ x y) :
    atomsBelow x \ atomsBelow y ⊆ {p : P | isAtomElem p ∧ Θ ⊥ p} ∧
    atomsBelow y \ atomsBelow x ⊆ {p : P | isAtomElem p ∧ Θ ⊥ p} := by
  refine ⟨?_, ?_⟩
  · rintro p ⟨⟨hp, hpx⟩, hnpy⟩
    have hnpy' : ¬ (p ≤ y) := fun hpy ↦ hnpy ⟨hp, hpy⟩
    obtain ⟨u, hu, v, hv, huv⟩ := hMaxL x y p p hxy (hRefl p)
    rw [maxLowerBounds_comm, maxLowerBounds_eq_singleton_of_le hpx, Set.mem_singleton_iff] at hu
    rw [maxLowerBounds_atom_of_not_le hp hnpy', Set.mem_singleton_iff] at hv
    rw [hu, hv] at huv
    exact ⟨hp, (rel_bot_iff_bot_rel hRefl hMaxL hCompl p).mp huv⟩
  · rintro p ⟨⟨hp, hpy⟩, hnpx⟩
    have hnpx' : ¬ (p ≤ x) := fun hpx ↦ hnpx ⟨hp, hpx⟩
    obtain ⟨u, hu, v, hv, huv⟩ := hMaxL x y p p hxy (hRefl p)
    rw [maxLowerBounds_atom_of_not_le hp hnpx', Set.mem_singleton_iff] at hu
    rw [maxLowerBounds_comm, maxLowerBounds_eq_singleton_of_le hpy, Set.mem_singleton_iff] at hv
    rw [hu, hv] at huv
    exact ⟨hp, huv⟩

private theorem rel_of_ge_of_atomsBelow_sdiff_subset {P : Type*} [PartialOrder P]
    [BoundedOrder P] [Compl P] [IsBooleanPoset P] [WellFoundedGT P] [WellFoundedLT P]
    {Θ : P → P → Prop}
    (hRefl : ∀ x : P, Θ x x) (hMaxL : IsCompatibleBinOp Θ maxLowerBounds)
    (hMinU : IsCompatibleBinOp Θ minUpperBounds)
    (hCompl : IsCompatibleUnary Θ Compl.compl)
    {u v : P} (hvu : v ≤ u)
    (hK : atomsBelow u \ atomsBelow v ⊆ {p : P | isAtomElem p ∧ Θ ⊥ p}) :
    Θ u v := by
  suffices h : ∀ w : P, v ≤ w → Θ w v →
      atomsBelow u \ atomsBelow w ⊆ {p : P | isAtomElem p ∧ Θ ⊥ p} → Θ u v from
    h v le_rfl (hRefl v) hK
  intro w
  induction w using WellFoundedGT.induction with
  | ind w ih =>
    intro hvw hwv hKw
    by_cases hsub : atomsBelow u ⊆ atomsBelow w
    · have huw : u ≤ w := le_iff_atomsBelow_subset.mpr hsub
      obtain ⟨a, ha, b, hb, hab⟩ := hMaxL w v u u hwv (hRefl u)
      rw [maxLowerBounds_comm, maxLowerBounds_eq_singleton_of_le huw,
        Set.mem_singleton_iff] at ha
      rw [maxLowerBounds_eq_singleton_of_le hvu, Set.mem_singleton_iff] at hb
      rwa [← ha, ← hb]
    · rw [Set.not_subset] at hsub
      obtain ⟨p, hpu, hnpw⟩ := hsub
      have hp0 : Θ p ⊥ :=
        (rel_bot_iff_bot_rel hRefl hMaxL hCompl p).mpr (hKw ⟨hpu, hnpw⟩).2
      obtain ⟨w', hw', z', hz', hwz'⟩ := hMinU w v p ⊥ hwv hp0
      rw [minUpperBounds_eq_singleton_of_ge bot_le, Set.mem_singleton_iff] at hz'
      subst hz'
      have hw_le : w ≤ w' := (mem_minUpperBounds_iff.mp hw').1
      have hp_le : p ≤ w' := (mem_minUpperBounds_iff.mp hw').2.1
      have hlt : w < w' := lt_of_le_of_ne hw_le fun heq ↦
        hnpw ⟨hpu.1, heq ▸ hp_le⟩
      refine ih w' hlt (hvw.trans hw_le) hwz' ?_
      intro q ⟨hqu, hnqw'⟩
      exact hKw ⟨hqu, fun hqw ↦ hnqw' ⟨hqw.1, hqw.2.trans hw_le⟩⟩

private theorem exists_ge_rel_left {P : Type*} [PartialOrder P]
    [BoundedOrder P] [Compl P] [IsBooleanPoset P] [WellFoundedGT P] [WellFoundedLT P]
    {Θ : P → P → Prop}
    (hRefl : ∀ x : P, Θ x x) (hMaxL : IsCompatibleBinOp Θ maxLowerBounds)
    (hMinU : IsCompatibleBinOp Θ minUpperBounds)
    (hCompl : IsCompatibleUnary Θ Compl.compl) (x y : P)
    (hyxK : atomsBelow y \ atomsBelow x ⊆ {p : P | isAtomElem p ∧ Θ ⊥ p}) :
    ∃ w₁ : P, y ≤ w₁ ∧ Θ x w₁ := by
  suffices h : ∀ w : P, Θ x w → ∃ w₁ : P, y ≤ w₁ ∧ Θ x w₁ from
    h x (hRefl x)
  intro w
  induction w using WellFoundedGT.induction with
  | ind w ih =>
    intro hxw
    by_cases hsub : atomsBelow y ⊆ atomsBelow w
    · exact ⟨w, le_iff_atomsBelow_subset.mpr hsub, hxw⟩
    · rw [Set.not_subset] at hsub
      obtain ⟨p, hpy, hnpw⟩ := hsub
      have hpK : p ∈ {p : P | isAtomElem p ∧ Θ ⊥ p} := by
        by_cases hpx : p ∈ atomsBelow x
        · exact (atomsBelow_sdiff_subset_of_rel hRefl hMaxL hCompl hxw).1 ⟨hpx, hnpw⟩
        · exact hyxK ⟨hpy, hpx⟩
      obtain ⟨u, hu, w', hw', huw'⟩ := hMinU x w ⊥ p hxw hpK.2
      rw [minUpperBounds_eq_singleton_of_ge bot_le, Set.mem_singleton_iff] at hu
      subst hu
      have hw_le : w ≤ w' := (mem_minUpperBounds_iff.mp hw').1
      have hp_le : p ≤ w' := (mem_minUpperBounds_iff.mp hw').2.1
      have hlt : w < w' := lt_of_le_of_ne hw_le fun heq ↦
        hnpw ⟨hpy.1, heq ▸ hp_le⟩
      exact ih w' hlt huw'

private theorem rel_iff_atomsBelow_sdiff_subset {P : Type*} [PartialOrder P]
    [BoundedOrder P] [Compl P] [IsBooleanPoset P] [WellFoundedGT P] [WellFoundedLT P]
    {Θ : P → P → Prop}
    (hRefl : ∀ x : P, Θ x x) (hMaxL : IsCompatibleBinOp Θ maxLowerBounds)
    (hMinU : IsCompatibleBinOp Θ minUpperBounds)
    (hCompl : IsCompatibleUnary Θ Compl.compl) (x y : P) :
    Θ x y ↔
      atomsBelow x \ atomsBelow y ⊆ {p : P | isAtomElem p ∧ Θ ⊥ p} ∧
      atomsBelow y \ atomsBelow x ⊆ {p : P | isAtomElem p ∧ Θ ⊥ p} := by
  refine ⟨atomsBelow_sdiff_subset_of_rel hRefl hMaxL hCompl, fun ⟨hxyK, hyxK⟩ ↦ ?_⟩
  obtain ⟨w₁, hyw₁, hxw₁⟩ := exists_ge_rel_left hRefl hMaxL hMinU hCompl x y hyxK
  obtain ⟨z, hz, u, hu, hzu⟩ := hMaxL x w₁ y y hxw₁ (hRefl y)
  rw [maxLowerBounds_comm, maxLowerBounds_eq_singleton_of_le hyw₁, Set.mem_singleton_iff] at hu
  rw [hu] at hzu
  have hzx : z ≤ x := (mem_maxLowerBounds_iff.mp hz).1
  have hzy : z ≤ y := (mem_maxLowerBounds_iff.mp hz).2.1
  have hyzK : atomsBelow y \ atomsBelow z ⊆ {p : P | isAtomElem p ∧ Θ ⊥ p} :=
    (atomsBelow_sdiff_subset_of_rel hRefl hMaxL hCompl hzu).2
  have hxz : Θ x z := by
    refine rel_of_ge_of_atomsBelow_sdiff_subset hRefl hMaxL hMinU hCompl hzx ?_
    intro p ⟨hpx, hnpz⟩
    by_cases hpy : p ∈ atomsBelow y
    · exact hyzK ⟨hpy, hnpz⟩
    · exact hxyK ⟨hpx, hpy⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hMinU x z z y hxz hzu
  rw [minUpperBounds_eq_singleton_of_ge hzx, Set.mem_singleton_iff] at ha
  rw [minUpperBounds_eq_singleton_of_le hzy, Set.mem_singleton_iff] at hb
  rwa [← ha, ← hb]

/-- A reflexive binary relation on a Boolean poset satisfying the ACC and the DCC that is
compatible with `maxLowerBounds`, `minUpperBounds`, and `ᶜ` is an equivalence relation. -/
theorem equivalence_of_compatible {P : Type*} [PartialOrder P]
    [BoundedOrder P] [Compl P] [IsBooleanPoset P] [WellFoundedGT P] [WellFoundedLT P]
    {Θ : P → P → Prop}
    (hRefl : ∀ x : P, Θ x x) (hMaxL : IsCompatibleBinOp Θ maxLowerBounds)
    (hMinU : IsCompatibleBinOp Θ minUpperBounds)
    (hCompl : IsCompatibleUnary Θ Compl.compl) :
    Equivalence Θ where
  refl := hRefl
  symm {x y} hxy := by
    rw [rel_iff_atomsBelow_sdiff_subset hRefl hMaxL hMinU hCompl] at hxy ⊢
    exact ⟨hxy.2, hxy.1⟩
  trans {x y z} hxy hyz := by
    rw [rel_iff_atomsBelow_sdiff_subset hRefl hMaxL hMinU hCompl] at hxy hyz ⊢
    refine ⟨?_, ?_⟩
    · intro p ⟨hpx, hnpz⟩
      by_cases hpy : p ∈ atomsBelow y
      · exact hyz.1 ⟨hpy, hnpz⟩
      · exact hxy.1 ⟨hpx, hpy⟩
    · intro p ⟨hpz, hnpx⟩
      by_cases hpy : p ∈ atomsBelow y
      · exact hxy.2 ⟨hpy, hnpx⟩
      · exact hyz.2 ⟨hpz, hpy⟩

/-- A reflexive binary relation on a Boolean poset satisfying the ACC and the DCC that is
compatible with `maxLowerBounds`, `minUpperBounds`, and `ᶜ` induces a Boolean poset
congruence. -/
def booleanPosetConOfCompatible {P : Type*} [PartialOrder P] [BoundedOrder P]
    [Compl P] [IsBooleanPoset P] [WellFoundedGT P] [WellFoundedLT P]
    {Θ : P → P → Prop}
    (hRefl : ∀ x : P, Θ x x)
    (hMaxL : IsCompatibleBinOp Θ maxLowerBounds)
    (hMinU : IsCompatibleBinOp Θ minUpperBounds)
    (hCompl : IsCompatibleUnary Θ Compl.compl) :
    BooleanPosetCon P where
  r := Θ
  iseqv := equivalence_of_compatible hRefl hMaxL hMinU hCompl
  maxL h₁ h₂ := hMaxL _ _ _ _ h₁ h₂
  minU h₁ h₂ := hMinU _ _ _ _ h₁ h₂
  compl h := hCompl _ _ h

/-- Evaluation of `booleanPosetConOfCompatible`. -/
theorem booleanPosetConOfCompatible_apply {P : Type*} [PartialOrder P] [BoundedOrder P]
    [Compl P] [IsBooleanPoset P] [WellFoundedGT P] [WellFoundedLT P]
    {Θ : P → P → Prop}
    (hRefl : ∀ x : P, Θ x x)
    (hMaxL : IsCompatibleBinOp Θ maxLowerBounds)
    (hMinU : IsCompatibleBinOp Θ minUpperBounds)
    (hCompl : IsCompatibleUnary Θ Compl.compl)
    (x y : P) :
    booleanPosetConOfCompatible hRefl hMaxL hMinU hCompl x y ↔ Θ x y :=
  Iff.rfl

end Pixley

/-! ### Congruence-kernel characterization and weak congruence regularity -/

section KernelAndRegularity

variable {P : Type*} [PartialOrder P] [BoundedOrder P] [Compl P] [IsBooleanPoset P]

/-- If `(a, b) ∈ Θ` for a Boolean poset congruence `Θ`, then `Min U(a, bᶜ) ∩ [1]Θ ≠ ∅`. -/
theorem BooleanPosetCon.minUpperBounds_compl_inter_ker_nonempty (Θ : BooleanPosetCon P)
    {a b : P} (hab : Θ a b) :
    (minUpperBounds a bᶜ ∩ Θ.ker).Nonempty := by
  obtain ⟨c, hc, u, hu, hcu⟩ := Θ.minU hab (Θ.refl bᶜ)
  have htop : minUpperBounds b bᶜ = {⊤} := by
    ext w
    rw [minUpperBounds_def, Set.mem_ofPred_eq, minimal_iff,
      IsComplementedPoset.upperBounds_compl b, Set.mem_singleton_iff]
    exact ⟨fun ⟨hw, _⟩ ↦ hw, fun hw ↦ ⟨hw, fun _ hz _ ↦ hw.trans hz.symm⟩⟩
  rw [htop, Set.mem_singleton_iff] at hu
  subst hu
  exact ⟨c, hc, Θ.symm hcu⟩

/-- If `a ≤ b` and `LU(a, bᶜ) ∩ [1]Θ ≠ ∅` for a Boolean poset congruence `Θ`, then `(a, b) ∈ Θ`. -/
theorem BooleanPosetCon.rel_of_le_of_lowerBounds_upperBounds_compl_inter_ker_nonempty
    (Θ : BooleanPosetCon P) {a b : P} (hab : a ≤ b)
    (hne : (lowerBounds (upperBounds {a, bᶜ}) ∩ Θ.ker).Nonempty) :
    Θ a b := by
  obtain ⟨d, hdLU, hdker⟩ := hne
  obtain ⟨e, heL, he_cls⟩ := Θ.toPosetCon.maxLowerBounds_inter_eqClass_of_mem_ker b hdker
  have heb : e ≤ b := (mem_maxLowerBounds_iff.mp heL).1
  have hed : e ≤ d := (mem_maxLowerBounds_iff.mp heL).2.1
  have hea : e ≤ a := by
    have he_ins : e ∈ lowerBounds (insert b (upperBounds {a, bᶜ})) := by
      rintro v (rfl | hv)
      · exact heb
      · exact hed.trans (hdLU hv)
    rw [IsDistribPoset.distrib_d1 a bᶜ b] at he_ins
    apply he_ins
    rintro w (hw | hw)
    · exact hw (Set.mem_insert a {b})
    · have hw' : w ∈ lowerBounds {b, bᶜ} := by
        rw [Set.pair_comm]
        exact hw
      rw [IsComplementedPoset.lowerBounds_compl b, Set.mem_singleton_iff] at hw'
      subst hw'
      exact bot_le
  have hconv := Θ.toPosetCon.ordConnected_eqClass b
  have ha_cls : a ∈ Θ.toPosetCon.eqClass b :=
    hconv.out he_cls (Θ.toPosetCon.mem_eqClass_self b) ⟨hea, hab⟩
  exact Θ.symm ha_cls

/-- When `a ≤ b` and the join `m = a ∨ bᶜ` exists, `(a, b) ∈ Θ` if and only if `m ∈ [1]Θ`. -/
theorem BooleanPosetCon.rel_iff_mem_ker_of_le_of_isLUB (Θ : BooleanPosetCon P)
    {a b m : P} (hab : a ≤ b) (hm : IsLUB {a, bᶜ} m) :
    Θ a b ↔ m ∈ Θ.ker := by
  constructor
  · intro habΘ
    obtain ⟨c, hc, hcker⟩ := Θ.minUpperBounds_compl_inter_ker_nonempty habΘ
    rw [minUpperBounds_eq_singleton_of_isLUB hm, Set.mem_singleton_iff] at hc
    subst hc
    exact hcker
  · intro hmker
    refine Θ.rel_of_le_of_lowerBounds_upperBounds_compl_inter_ker_nonempty hab ⟨m, ?_, hmker⟩
    intro u hu
    exact hm.2 hu

/-- Weak congruence regularity for Boolean posets: two congruences `Θ` and `Φ` with equal kernels
coincide whenever `LU(x, yᶜ) ∩ [1]Ψ ≠ ∅` for all `Ψ ∈ {Θ, Φ}` and all `(x, y) ∈ Ψ` with
`x ≤ y`. -/
theorem BooleanPosetCon.eq_of_ker_eq_of_lowerBounds_upperBounds_compl
    (Θ Φ : BooleanPosetCon P)
    (hΘ : ∀ x y : P, x ≤ y → Θ x y → (lowerBounds (upperBounds {x, yᶜ}) ∩ Θ.ker).Nonempty)
    (hΦ : ∀ x y : P, x ≤ y → Φ x y → (lowerBounds (upperBounds {x, yᶜ}) ∩ Φ.ker).Nonempty)
    (hker : Θ.ker = Φ.ker) :
    Θ = Φ := by
  have hpos : Θ.toPosetCon = Φ.toPosetCon := by
    rw [Θ.toPosetCon.eq_iff_eq_of_le Φ.toPosetCon]
    intro x y hxy
    constructor
    · intro hΘxy
      have hne := hΘ x y hxy hΘxy
      rw [hker] at hne
      exact Φ.rel_of_le_of_lowerBounds_upperBounds_compl_inter_ker_nonempty hxy hne
    · intro hΦxy
      have hne := hΦ x y hxy hΦxy
      rw [← hker] at hne
      exact Θ.rel_of_le_of_lowerBounds_upperBounds_compl_inter_ker_nonempty hxy hne
  exact BooleanPosetCon.ext (congrArg (fun c : PosetCon P ↦ c.r) hpos)

end KernelAndRegularity

end Papers.arxiv_2503_17433
