module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Abuhlail, A. Alfaraj, "Lower Separation
   Axioms for X-top Lattices", arXiv:2510.22355 (v1, 2025-10-25),
   https://arxiv.org/abs/2510.22355. Original paper copyright (c) 2025 J. Abuhlail, A. Alfaraj,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or licensor is implied.
   See README.md. -/

public import Papers.arxiv_2510_22355.QuarterSeparation

/-!
# Poset Trees, Dual Trees, Forests, Regular-Open Points, and $T_{\frac{3}{4}}$ Separation

This module formalizes poset trees $\mathcal{T}_n$, dual trees $\mathcal{V}_n$, order components,
finite forests, regular-open point characterizations, and the $T_{\frac{3}{4}}$ separation theorems
of Section 3 of J. Abuhlail and A. Alfaraj, *"Lower Separation Axioms for X-top Lattices"*,
`arXiv:2510.22355v1`, under standard Lean axioms:

1. **Poset trees, dual trees, order components, and forests**:
   `IsOrderComponent`, `IsTreePoset`, `IsDualTreePoset`, `IsOrderComponentForest`, duality
   `isDualTreePoset_iff_isTreePoset_dual`, collapse `isTreePoset_one_iff_isDualTreePoset_one`, and
   `OrderIso` invariance.
2. **Regular-open points and $T_{\frac{3}{4}}$ separation**:
   `regularOpenPoints_eq_closure_basicOpen`,
   `regularOpenPoints_eq_isolatedPoints_inter_excludedPoints`, the four-way
   `tThreeQuarterSpace_xTop_tfae`, the tree-forest criteria
   `tThreeQuarterSpace_of_treeForest` and `tThreeQuarterSpace_and_not_t1Space_of_treeForest`, the
   dual-tree obstruction `krullDim_not_dualTree_of_tThreeQuarterSpace`, and the $(\mathcal{T},
   \mathcal{V})$-forest criterion `tHalfSpace_of_treeDualTreeForest`.

## Main declarations

- `Papers.«arxiv-2510.22355».IsOrderComponent`, `Papers.«arxiv-2510.22355».IsTreePoset`,
  `Papers.«arxiv-2510.22355».IsDualTreePoset`, `Papers.«arxiv-2510.22355».IsOrderComponentForest`,
  `Papers.«arxiv-2510.22355».isDualTreePoset_iff_isTreePoset_dual`,
  `Papers.«arxiv-2510.22355».isTreePoset_one_iff_isDualTreePoset_one`.
- `Papers.«arxiv-2510.22355».regularOpenPoints_eq_closure_basicOpen`,
  `Papers.«arxiv-2510.22355».regularOpenPoints_eq_isolatedPoints_inter_excludedPoints`,
  `Papers.«arxiv-2510.22355».tThreeQuarterSpace_xTop_tfae`,
  `Papers.«arxiv-2510.22355».tThreeQuarterSpace_of_treeForest`,
  `Papers.«arxiv-2510.22355».tThreeQuarterSpace_and_not_t1Space_of_treeForest`,
  `Papers.«arxiv-2510.22355».krullDim_not_dualTree_of_tThreeQuarterSpace`,
  `Papers.«arxiv-2510.22355».tHalfSpace_of_treeDualTreeForest`.

## Source correspondence

- `AA1Paper25October2025.tex` (`arXiv:2510.22355v1`, Section 3,
  lines 1962--2152):
  - Trees/dual-trees Punto and Figure `\label{trees-dual}` (lines 1962--1987): `IsOrderComponent`,
    `IsTreePoset`, `IsDualTreePoset`, `IsOrderComponentForest`,
    `isDualTreePoset_iff_isTreePoset_dual`, `isTreePoset_one_iff_isDualTreePoset_one`.
  - Example 3.16 (`\label{TV}`, lines 1992--1999): `tHalfSpace_of_treeDualTreeForest`.
  - Proposition 3.17 (`\label{RO-ISO-D}`, lines 2005--2049):
    `regularOpenPoints_eq_closure_basicOpen`,
    `regularOpenPoints_eq_isolatedPoints_inter_excludedPoints`.
  - Theorem 3.18 (`\label{3/4T}`, lines 2057--2070): `tThreeQuarterSpace_xTop_tfae`.
  - Theorem 3.19 (`\label{t3/4t}`) and Figure `\label{dual-tree}` (lines 2075--2152):
    `tThreeQuarterSpace_of_treeForest`, `tThreeQuarterSpace_and_not_t1Space_of_treeForest`,
    `krullDim_not_dualTree_of_tThreeQuarterSpace`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_22355

open Order Order.XTop Set Topology TopologicalSpace

/-! ### 1. Poset Trees, Dual Trees, Order Components, and Forests -/

section PosetTreesAndComponents

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- A subset `S : Set P` is an *order component* if elements of `S` are incomparable with `Sᶜ`. -/
def IsOrderComponent (S : Set P) : Prop := ∀ s ∈ S, ∀ y : P, y ∉ S → ¬ (s ≤ y ∨ y ≤ s)

theorem isOrderComponent_def (S : Set P) :
    IsOrderComponent S = ∀ s ∈ S, ∀ y : P, y ∉ S → ¬ (s ≤ y ∨ y ≤ s) := by rfl

@[simp, grind =] theorem isOrderComponent_iff {S : Set P} :
    IsOrderComponent S ↔ ∀ s ∈ S, ∀ y : P, y ∉ S → ¬ (s ≤ y ∨ y ≤ s) := by rfl

/-- `Set.univ : Set P` is an order component of `P`. -/
theorem isOrderComponent_univ : IsOrderComponent (Set.univ : Set P) :=
  fun _ _ _ hy ↦ False.elim (hy trivial)

/-- An order component element minimal within `S` is globally minimal (`IsMin`) in `P`. -/
theorem IsOrderComponent.isMin {S : Set P} (hS : IsOrderComponent S) {x : P} (hx : x ∈ S)
    (hmin : ∀ y ∈ S, y ≤ x → x ≤ y) : IsMin x := fun y hyx ↦ by
  by_cases hyS : y ∈ S
  · exact hmin y hyS hyx
  · exact False.elim (hS x hx y hyS (Or.inr hyx))

/-- An order component element maximal within `S` is globally maximal (`IsMax`) in `P`. -/
theorem IsOrderComponent.isMax {S : Set P} (hS : IsOrderComponent S) {x : P} (hx : x ∈ S)
    (hmax : ∀ y ∈ S, x ≤ y → y ≤ x) : IsMax x := fun y hxy ↦ by
  by_cases hyS : y ∈ S
  · exact hmax y hyS hxy
  · exact False.elim (hS x hx y hyS (Or.inl hxy))

/-- An order isomorphism `e : P ≃o Q` preserves `IsOrderComponent`. -/
theorem IsOrderComponent.map_orderIso {S : Set P} (hS : IsOrderComponent S) (e : P ≃o Q) :
    IsOrderComponent (e '' S) := by
  rintro _ ⟨s, hs, rfl⟩ y hy (hle | hge)
  · exact hS s hs (e.symm y) (fun h ↦ hy ⟨e.symm y, h, e.apply_symm_apply y⟩)
      (Or.inl (e.le_symm_apply.mpr hle))
  · exact hS s hs (e.symm y) (fun h ↦ hy ⟨e.symm y, h, e.apply_symm_apply y⟩)
      (Or.inr (e.symm_apply_le.mpr hge))

/-- A subset `S : Set P` forms a *tree poset* $\mathcal{T}_n$ (`1 ≤ n`). -/
def IsTreePoset (n : ℕ) (S : Set P) : Prop :=
  1 ≤ n ∧ ∃ m ∈ S, (∀ x ∈ S, x ≤ m) ∧ Nat.card {x : P // x ∈ S ∧ x ≠ m} = n ∧
    ∀ x ∈ S, x ≠ m → ∀ y ∈ S, y ≠ m → x ≤ y → x = y

theorem isTreePoset_def (n : ℕ) (S : Set P) :
    IsTreePoset n S = (1 ≤ n ∧ ∃ m ∈ S, (∀ x ∈ S, x ≤ m) ∧
      Nat.card {x : P // x ∈ S ∧ x ≠ m} = n ∧
        ∀ x ∈ S, x ≠ m → ∀ y ∈ S, y ≠ m → x ≤ y → x = y) := by rfl

@[simp, grind =] theorem isTreePoset_iff {n : ℕ} {S : Set P} :
    IsTreePoset n S ↔ 1 ≤ n ∧ ∃ m ∈ S, (∀ x ∈ S, x ≤ m) ∧
      Nat.card {x : P // x ∈ S ∧ x ≠ m} = n ∧
        ∀ x ∈ S, x ≠ m → ∀ y ∈ S, y ≠ m → x ≤ y → x = y := by rfl

/-- A subset `S : Set P` forms a *dual tree poset* $\mathcal{V}_n$ (`1 ≤ n`). -/
def IsDualTreePoset (n : ℕ) (S : Set P) : Prop :=
  1 ≤ n ∧ ∃ x ∈ S, (∀ m ∈ S, x ≤ m) ∧ Nat.card {m : P // m ∈ S ∧ m ≠ x} = n ∧
    ∀ m₁ ∈ S, m₁ ≠ x → ∀ m₂ ∈ S, m₂ ≠ x → m₁ ≤ m₂ → m₁ = m₂

theorem isDualTreePoset_def (n : ℕ) (S : Set P) :
    IsDualTreePoset n S = (1 ≤ n ∧ ∃ x ∈ S, (∀ m ∈ S, x ≤ m) ∧
      Nat.card {m : P // m ∈ S ∧ m ≠ x} = n ∧
        ∀ m₁ ∈ S, m₁ ≠ x → ∀ m₂ ∈ S, m₂ ≠ x → m₁ ≤ m₂ → m₁ = m₂) := by rfl

@[simp, grind =] theorem isDualTreePoset_iff {n : ℕ} {S : Set P} :
    IsDualTreePoset n S ↔ 1 ≤ n ∧ ∃ x ∈ S, (∀ m ∈ S, x ≤ m) ∧
      Nat.card {m : P // m ∈ S ∧ m ≠ x} = n ∧
        ∀ m₁ ∈ S, m₁ ≠ x → ∀ m₂ ∈ S, m₂ ≠ x → m₁ ≤ m₂ → m₁ = m₂ := by rfl

/-- Dual trees $\mathcal{V}_n$ in `P` correspond precisely to trees $\mathcal{T}_n$ in `Pᵒᵈ`. -/
theorem isDualTreePoset_iff_isTreePoset_dual {n : ℕ} {S : Set P} :
    IsDualTreePoset n S ↔ IsTreePoset n (OrderDual.ofDual ⁻¹' S) := by
  rw [isDualTreePoset_iff, isTreePoset_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨x, hx, hle, hcard, hincomp⟩ ↦ ?_,
      fun ⟨m, hm, hle, hcard, hincomp⟩ ↦ ?_⟩
  · let e : {y : Pᵒᵈ // y ∈ OrderDual.ofDual ⁻¹' S ∧ y ≠ OrderDual.toDual x} ≃
        {m : P // m ∈ S ∧ m ≠ x} :=
      ⟨fun y ↦ ⟨OrderDual.ofDual y.1, y.2.1, fun h ↦ y.2.2 (congrArg OrderDual.toDual h)⟩,
       fun m ↦ ⟨OrderDual.toDual m.1, m.2.1, fun h ↦ m.2.2 (congrArg OrderDual.ofDual h)⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact ⟨OrderDual.toDual x, hx, fun y hy ↦ hle y hy, (Nat.card_congr e).trans hcard,
      fun a ha hne b hb hnb hba ↦ congrArg OrderDual.toDual (hincomp (OrderDual.ofDual b) hb
        (fun h ↦ hnb (congrArg OrderDual.toDual h)) (OrderDual.ofDual a) ha
        (fun h ↦ hne (congrArg OrderDual.toDual h)) hba).symm⟩
  · let e : {y : P // y ∈ S ∧ y ≠ OrderDual.ofDual m} ≃
        {y : Pᵒᵈ // y ∈ OrderDual.ofDual ⁻¹' S ∧ y ≠ m} :=
      ⟨fun y ↦ ⟨OrderDual.toDual y.1, y.2.1, fun h ↦ y.2.2 (congrArg OrderDual.ofDual h)⟩,
       fun y ↦ ⟨OrderDual.ofDual y.1, y.2.1, fun h ↦ y.2.2 (congrArg OrderDual.toDual h)⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact ⟨OrderDual.ofDual m, hm, fun y hy ↦ hle (OrderDual.toDual y) hy,
      (Nat.card_congr e).trans hcard, fun a ha hne b hb hnb hab ↦ congrArg OrderDual.ofDual
        (hincomp (OrderDual.toDual b) hb (fun h ↦ hnb (congrArg OrderDual.toDual h))
          (OrderDual.toDual a) ha (fun h ↦ hne (congrArg OrderDual.toDual h)) hab).symm⟩

/-- When `n = 1`, tree posets $\mathcal{T}_1$ and dual-tree posets $\mathcal{V}_1$ coincide. -/
theorem isTreePoset_one_iff_isDualTreePoset_one {S : Set P} :
    IsTreePoset 1 S ↔ IsDualTreePoset 1 S := by
  constructor
  · rintro ⟨_, m, hm, hle, hcard, _⟩
    obtain ⟨⟨x₀, hx₀S, hx₀m⟩, huniq⟩ := Nat.card_eq_one_iff_exists.mp hcard
    have hother : ∀ z ∈ S, z ≠ m → z = x₀ := fun z hz hzm ↦
      congrArg Subtype.val (huniq ⟨z, hz, hzm⟩)
    refine ⟨le_rfl, x₀, hx₀S, fun z hz ↦ ?_, ?_, fun a ha hax b hb hbx _ ↦ ?_⟩
    · by_cases hzm : z = m
      · exact hzm ▸ hle x₀ hx₀S
      · exact (hother z hz hzm).symm.le
    · rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨m, hm, hx₀m.symm⟩, fun ⟨z, hzS, hzx⟩ ↦ Subtype.ext (by_contra fun hzm ↦ ?_)⟩
      exact hzx (hother z hzS hzm)
    · have ham : a = m := by_contra fun hne ↦ hax (hother a ha hne)
      have hbm : b = m := by_contra fun hne ↦ hbx (hother b hb hne)
      exact ham.trans hbm.symm
  · rintro ⟨_, x₀, hx₀, hle, hcard, _⟩
    obtain ⟨⟨m, hmS, hmx⟩, huniq⟩ := Nat.card_eq_one_iff_exists.mp hcard
    have hother : ∀ z ∈ S, z ≠ x₀ → z = m := fun z hz hzx ↦
      congrArg Subtype.val (huniq ⟨z, hz, hzx⟩)
    refine ⟨le_rfl, m, hmS, fun z hz ↦ ?_, ?_, fun a ha ham b hb hbm _ ↦ ?_⟩
    · by_cases hzx : z = x₀
      · exact hzx ▸ hle m hmS
      · exact (hother z hz hzx).le
    · rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨x₀, hx₀, hmx.symm⟩, fun ⟨z, hzS, hzm⟩ ↦ Subtype.ext (by_contra fun hzx ↦ ?_)⟩
      exact hzm (hother z hzS hzx)
    · have hax : a = x₀ := by_contra fun hne ↦ ham (hother a ha hne)
      have hbx : b = x₀ := by_contra fun hne ↦ hbm (hother b hb hne)
      exact hax.trans hbx.symm

/-- Every tree poset `S` (`IsTreePoset n S`) is finite. -/
theorem IsTreePoset.finite {n : ℕ} {S : Set P} (h : IsTreePoset n S) : S.Finite := by
  obtain ⟨hn, m, _, _, hcard, _⟩ := h
  have hfin : Finite {x : P // x ∈ S ∧ x ≠ m} :=
    Nat.finite_of_card_ne_zero (hcard ▸ by omega)
  have hSfin : (S \ {m}).Finite := Set.finite_coe_iff.mpr hfin
  refine (hSfin.insert m).subset fun x hx ↦ ?_
  by_cases hxm : x = m
  · subst hxm; exact Set.mem_insert x _
  · exact Set.mem_insert_of_mem m ⟨hx, hxm⟩

/-- Every tree poset `S` (`IsTreePoset n S`) admits a pair `x < m`. -/
theorem IsTreePoset.exists_lt {n : ℕ} {S : Set P} (h : IsTreePoset n S) :
    ∃ x ∈ S, ∃ m ∈ S, x < m := by
  obtain ⟨hn, m, hm, hle, hcard, _⟩ := h
  have hpos : 0 < Nat.card {x : P // x ∈ S ∧ x ≠ m} := hcard ▸ by omega
  obtain ⟨⟨x, hxS, hxm⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨x, hxS, m, hm, lt_of_le_of_ne (hle x hxS) hxm⟩

/-- Every dual-tree poset `S` (`IsDualTreePoset n S`) is finite. -/
theorem IsDualTreePoset.finite {n : ℕ} {S : Set P} (h : IsDualTreePoset n S) : S.Finite :=
  (isDualTreePoset_iff_isTreePoset_dual.mp h).finite.preimage OrderDual.toDual.injective.injOn

/-- Every dual-tree poset `S` (`IsDualTreePoset n S`) admits a pair `x < m`. -/
theorem IsDualTreePoset.exists_lt {n : ℕ} {S : Set P} (h : IsDualTreePoset n S) :
    ∃ x ∈ S, ∃ m ∈ S, x < m := by
  obtain ⟨hn, x, hx, hle, hcard, _⟩ := h
  have hpos : 0 < Nat.card {m : P // m ∈ S ∧ m ≠ x} := hcard ▸ by omega
  obtain ⟨⟨m, hmS, hmx⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨x, hx, m, hmS, lt_of_le_of_ne (hle m hmS) hmx.symm⟩

private lemma isTreePoset_map_orderIso (e : P ≃o Q) {n : ℕ} {S : Set P}
    (h : IsTreePoset n S) : IsTreePoset n (e '' S) := by
  obtain ⟨hn, m, hm, hle, hcard, hincomp⟩ := h
  let eqv : {y : Q // y ∈ e '' S ∧ y ≠ e m} ≃ {x : P // x ∈ S ∧ x ≠ m} :=
    ⟨fun y ↦ ⟨e.symm y.1, by obtain ⟨z, hz, hze⟩ := y.2.1; simpa [← hze] using hz,
       fun h ↦ y.2.2 (by simpa using congrArg e h)⟩,
     fun x ↦ ⟨e x.1, ⟨x.1, x.2.1, rfl⟩, fun h ↦ x.2.2 (e.injective h)⟩,
     fun _ ↦ Subtype.ext (e.apply_symm_apply _), fun _ ↦ Subtype.ext (e.symm_apply_apply _)⟩
  refine ⟨hn, e m, ⟨m, hm, rfl⟩, fun y ⟨x, hx, hx'⟩ ↦ hx' ▸ e.le_iff_le.mpr (hle x hx),
    (Nat.card_congr eqv).trans hcard, fun y₁ ⟨x₁, hx₁, h₁⟩ hy₁ y₂ ⟨x₂, hx₂, h₂⟩ hy₂ h12 ↦ ?_⟩
  subst h₁ h₂
  exact congrArg e (hincomp x₁ hx₁ (fun h ↦ hy₁ (congrArg e h))
    x₂ hx₂ (fun h ↦ hy₂ (congrArg e h)) (e.le_iff_le.mp h12))

/-- An order isomorphism `e : P ≃o Q` preserves and reflects `IsTreePoset`. -/
theorem isTreePoset_orderIso (e : P ≃o Q) {n : ℕ} {S : Set P} :
    IsTreePoset n (e '' S) ↔ IsTreePoset n S :=
  ⟨fun h ↦ by simpa [Set.image_image] using isTreePoset_map_orderIso e.symm h,
    isTreePoset_map_orderIso e⟩

/-- An order isomorphism `e : P ≃o Q` transfers `IsTreePoset n Set.univ`. -/
theorem isTreePoset_univ_orderIso (e : P ≃o Q) {n : ℕ} :
    IsTreePoset n (Set.univ : Set Q) ↔ IsTreePoset n (Set.univ : Set P) := by
  have himg : e '' (Set.univ : Set P) = Set.univ := Set.image_univ_of_surjective e.surjective
  simpa only [himg] using isTreePoset_orderIso e (S := Set.univ)

/-- An order isomorphism `e : P ≃o Q` preserves and reflects `IsDualTreePoset`. -/
theorem isDualTreePoset_orderIso (e : P ≃o Q) {n : ℕ} {S : Set P} :
    IsDualTreePoset n (e '' S) ↔ IsDualTreePoset n S := by
  rw [isDualTreePoset_iff_isTreePoset_dual, isDualTreePoset_iff_isTreePoset_dual]
  have heq : OrderDual.ofDual ⁻¹' (e '' S) = e.dual '' (OrderDual.ofDual ⁻¹' S) := by
    ext y; simp only [Set.mem_preimage, Set.mem_image, OrderDual.exists]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x, hx, congrArg OrderDual.toDual h⟩,
      fun ⟨x, hx, h⟩ ↦ ⟨x, hx, congrArg OrderDual.ofDual h⟩⟩
  rw [heq]
  exact isTreePoset_orderIso e.dual

/-- An order isomorphism `e : P ≃o Q` transfers `IsDualTreePoset n Set.univ`. -/
theorem isDualTreePoset_univ_orderIso (e : P ≃o Q) {n : ℕ} :
    IsDualTreePoset n (Set.univ : Set Q) ↔ IsDualTreePoset n (Set.univ : Set P) := by
  have himg : e '' (Set.univ : Set P) = Set.univ := Set.image_univ_of_surjective e.surjective
  simpa only [himg] using isDualTreePoset_orderIso e (S := Set.univ)

/-- A poset `P` is a finite nonempty forest of order components satisfying `prop`. -/
def IsOrderComponentForest (prop : Set P → Prop) : Prop :=
  ∃ (k : ℕ) (S : Fin (k + 1) → Set P),
    (⋃ i, S i = Set.univ) ∧ (Pairwise fun i j ↦ Disjoint (S i) (S j)) ∧
      ∀ i, IsOrderComponent (S i) ∧ prop (S i)

theorem isOrderComponentForest_def (prop : Set P → Prop) :
    IsOrderComponentForest prop = ∃ (k : ℕ) (S : Fin (k + 1) → Set P),
      (⋃ i, S i = Set.univ) ∧ (Pairwise fun i j ↦ Disjoint (S i) (S j)) ∧
        ∀ i, IsOrderComponent (S i) ∧ prop (S i) := by rfl

@[simp, grind =] theorem isOrderComponentForest_iff {prop : Set P → Prop} :
    IsOrderComponentForest prop ↔ ∃ (k : ℕ) (S : Fin (k + 1) → Set P),
      (⋃ i, S i = Set.univ) ∧ (Pairwise fun i j ↦ Disjoint (S i) (S j)) ∧
        ∀ i, IsOrderComponent (S i) ∧ prop (S i) := by rfl

/-- A single-component poset satisfying `prop Set.univ` is an `IsOrderComponentForest`. -/
theorem isOrderComponentForest_of_univ {prop : Set P → Prop} (h : prop Set.univ) :
    IsOrderComponentForest prop :=
  ⟨0, fun _ ↦ Set.univ, Set.iUnion_const _,
    fun i j hij ↦ absurd (Fin.ext (by omega) : i = j) hij, fun _ ↦ ⟨isOrderComponent_univ, h⟩⟩

/-- Any finite nonempty indexed family of pairwise disjoint order components covering `Set.univ`
and satisfying `prop` yields `IsOrderComponentForest prop`. -/
theorem isOrderComponentForest_of_finite {ι : Type*} [Finite ι] [Nonempty ι] {prop : Set P → Prop}
    (S : ι → Set P) (hcov : ⋃ i, S i = Set.univ)
    (hdisj : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (hprop : ∀ i, IsOrderComponent (S i) ∧ prop (S i)) :
    IsOrderComponentForest prop := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  rcases k with _ | k
  · exact absurd (e (Classical.arbitrary ι)).isLt (by omega)
  · refine ⟨k, S ∘ e.symm, ?_, fun i j hij ↦ hdisj (e.symm.injective.ne hij), fun i ↦ hprop _⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Function.comp_apply]
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)
    exact ⟨e j, by simpa using hj⟩

end PosetTreesAndComponents

/-! ### 2. Regular-Open Points and $T_{\frac{3}{4}}$ Separation -/

section ThreeQuarterTheory

variable {L : Type*} [CompleteLattice L]

/-- In an `X`-top lattice, `regularOpenPoints (Order.XTop X)` equals
`{x : Order.XTop X | closure (Order.XTop.basicOpen X x.val) = {x}ᶜ}`. -/
theorem regularOpenPoints_eq_closure_basicOpen (X : Set L) [IsXTop L X] :
    regularOpenPoints (XTop X) = {x : XTop X | closure (basicOpen X x.val) = {x}ᶜ} := by
  ext x
  rw [mem_regularOpenPoints_iff, Set.mem_ofPred_eq, isRegularOpenPoint_iff, isRegularOpen_iff]
  constructor
  · intro hro
    have hxopen : IsOpen ({x} : Set (XTop X)) := hro ▸ isOpen_interior
    have hsub : closure (basicOpen X x.val) ⊆ {x}ᶜ :=
      closure_minimal (fun y hy hxy ↦
        mem_basicOpen_iff.mp hy ((Set.mem_singleton_iff.mp hxy) ▸ le_rfl))
        hxopen.isClosed_compl
    refine Subset.antisymm hsub fun y hy ↦ mem_closure_iff.mpr fun U hUo hyU ↦ ?_
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hdisj
    have hUsub : U ⊆ closure ({x} : Set (XTop X)) := by
      rw [closure_singleton_eq_variety]
      exact fun z hzU ↦ mem_variety_iff.mpr
        (by_contra fun hnot ↦ Set.disjoint_left.mp hdisj hzU (mem_basicOpen_iff.mpr hnot))
    exact hy (hro ▸ mem_interior.mpr ⟨U, hUsub, hUo, hyU⟩)
  · intro hcl
    have hxopen : IsOpen ({x} : Set (XTop X)) := by
      have hcompl : ({x} : Set (XTop X)) = (closure (basicOpen X x.val))ᶜ := by
        rw [hcl, compl_compl]
      exact hcompl ▸ isClosed_closure.isOpen_compl
    refine Subset.antisymm (fun q hq ↦ ?_) (interior_maximal subset_closure hxopen)
    by_contra hqx
    have hqcl : q ∈ closure (basicOpen X x.val) := by
      rw [hcl]
      exact hqx
    obtain ⟨U, hUsub, hUo, hqU⟩ := mem_interior.mp hq
    obtain ⟨h, hhU, hhbasic⟩ := mem_closure_iff.mp hqcl U hUo hqU
    rw [closure_singleton_eq_variety] at hUsub
    exact (mem_basicOpen_iff.mp hhbasic) (mem_variety_iff.mp (hUsub hhU))

/-- In an `X`-top lattice, `regularOpenPoints (Order.XTop X)` equals
`isolatedPoints (Order.XTop X) ∩ excludedPoints X`. -/
theorem regularOpenPoints_eq_isolatedPoints_inter_excludedPoints (X : Set L) [IsXTop L X] :
    regularOpenPoints (XTop X) = isolatedPoints (XTop X) ∩ excludedPoints X := by
  rw [regularOpenPoints_eq_closure_basicOpen]
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_isolatedPoints_iff,
    TopologicalSpace.isIsolatedPoint_iff, mem_excludedPoints_iff, isExcluded_iff]
  constructor
  · intro hcl
    refine ⟨?_, le_antisymm (excludedInf_le_vanishingInf_basicOpen x) ?_⟩
    · have hcompl : ({x} : Set (XTop X)) = (closure (basicOpen X x.val))ᶜ := by
        rw [hcl, compl_compl]
      exact hcompl ▸ isClosed_closure.isOpen_compl
    · rw [excludedInf_def]
      refine le_sInf fun q hq ↦ ?_
      have hqmem : (⟨q, hq.1⟩ : XTop X) ∈ closure (basicOpen X x.val) := by
        rw [hcl]
        exact fun hEq ↦ hq.2 (congrArg XTop.val hEq)
      rwa [closure_eq_variety_vanishingInf, mem_variety_iff] at hqmem
  · rintro ⟨hxopen, hexcl⟩
    have hsub : closure (basicOpen X x.val) ⊆ {x}ᶜ :=
      closure_minimal (fun y hy hxy ↦
        mem_basicOpen_iff.mp hy ((Set.mem_singleton_iff.mp hxy) ▸ le_rfl))
        hxopen.isClosed_compl
    refine Subset.antisymm hsub fun y hy ↦ ?_
    rw [closure_eq_variety_vanishingInf, mem_variety_iff, ← hexcl, excludedInf_def]
    exact sInf_le ⟨y.mem, fun hval ↦ hy (XTop.ext hval)⟩

/-- **Four-way characterization of $T_{\frac{3}{4}}$ separation on $X$-top lattices**. -/
theorem tThreeQuarterSpace_xTop_tfae (X : Set L) [IsXTop L X] :
    List.TFAE [TThreeQuarterSpace (XTop X),
      (Set.univ : Set (XTop X)) = {x : XTop X | x.val ∈ maxElems X} ∪ regularOpenPoints (XTop X),
      (Set.univ : Set (XTop X)) =
        {x : XTop X | x.val ∈ maxElems X} ∪ (isolatedPoints (XTop X) ∩ excludedPoints X),
      (Set.univ : Set (XTop X)) =
        {x : XTop X | x.val ∈ maxElems X} ∪
          ({x : XTop X | x.val ∈ minElems X ∧ IsCompletelyStronglyIrredIn X x.val} ∩
            excludedPoints X)] := by
  tfae_have 1 ↔ 2 := by
    rw [TopologicalSpace.tThreeQuarterSpace_iff_univ_eq, closedPoints_eq_maxElems]
  tfae_have 2 ↔ 3 := by rw [regularOpenPoints_eq_isolatedPoints_inter_excludedPoints]
  tfae_have 3 ↔ 4 := by rw [isolatedPoints_eq]
  tfae_finish

private lemma isRegularOpenPoint_of_treeComponent {X : Set L} [IsXTop L X]
    (hfin : X.Finite) {n : ℕ} (hn : 2 ≤ n) {S : Set (XTop X)}
    (hcomp : IsOrderComponent S) {x m : XTop X} (hxS : x ∈ S) (hxm : x ≠ m)
    (hle : ∀ y ∈ S, y ≤ m) (hcard : Nat.card {y : XTop X // y ∈ S ∧ y ≠ m} = n)
    (hincomp : ∀ y ∈ S, y ≠ m → ∀ z ∈ S, z ≠ m → y ≤ z → y = z) :
    IsRegularOpenPoint x := by
  have hx_min : x.val ∈ minElems X :=
    isMin_iff_val_mem_minElems.mp (hcomp.isMin hxS fun y hyS hyx ↦ by
      by_cases hym : y = m
      · exact (hxm (le_antisymm (hle x hxS) (hym ▸ hyx))).elim
      · exact (hincomp y hyS hym x hxS hxm hyx).ge)
  have hx_open : IsOpen ({x} : Set (XTop X)) :=
    TopologicalSpace.isIsolatedPoint_iff.mp (isIsolatedPoint_iff.mpr
      ⟨hx_min, IsXTop.isCompletelyStronglyIrredIn_self_of_finite hfin x.mem⟩)
  rw [isRegularOpenPoint_iff, isRegularOpen_iff, closure_singleton_eq_variety]
  have hvar : variety X x.val = {x, m} := by
    ext y
    simp only [mem_variety_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hxy
      have hyS : y ∈ S := by_contra fun hyS ↦ hcomp x hxS y hyS (Or.inl (XTop.le_iff.mpr hxy))
      by_cases hym : y = m
      · exact Or.inr hym
      · exact Or.inl (hincomp x hxS hxm y hyS hym (XTop.le_iff.mpr hxy)).symm
    · rintro (rfl | rfl)
      · exact le_rfl
      · exact XTop.le_iff.mp (hle x hxS)
  rw [hvar]
  refine Subset.antisymm (fun y hy ↦ ?_)
    (interior_maximal (Set.singleton_subset_iff.mpr (Set.mem_insert x _)) hx_open)
  rcases mem_interior.mp hy with ⟨U, hUsub, hUo, hyU⟩
  obtain ⟨z, rfl⟩ := isOpen_iff_exists_basicOpen.mp hUo
  rcases hUsub hyU with hyx | hym
  · exact hyx
  · exfalso
    have hfinS : Finite {w : XTop X // w ∈ S ∧ w ≠ m} :=
      Nat.finite_of_card_ne_zero (hcard ▸ by omega)
    have hnontriv : Nontrivial {w : XTop X // w ∈ S ∧ w ≠ m} := by
      have := Fintype.ofFinite {w : XTop X // w ∈ S ∧ w ≠ m}
      rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, hcard]
      omega
    obtain ⟨w, hwx⟩ := exists_ne (⟨x, hxS, hxm⟩ : {w : XTop X // w ∈ S ∧ w ≠ m})
    have hw_in : w.1 ∈ basicOpen X z := by
      rw [mem_basicOpen_iff]
      intro hzw
      exact mem_basicOpen_iff.mp (hym ▸ hyU) (hzw.trans (XTop.le_iff.mp (hle w.1 w.2.1)))
    rcases hUsub hw_in with hwx' | hwm'
    · exact hwx (Subtype.ext hwx')
    · exact w.2.2 hwm'

/-- **Unconditional tree-forest criterion for $T_{\frac{3}{4}}$ separation**: any (possibly empty)
finite union of disjoint order components $\mathcal{T}_{n_i}$ (`2 ≤ n_i`) is $T_{\frac{3}{4}}$. -/
theorem tThreeQuarterSpace_of_treeForest (X : Set L) [IsXTop L X]
    {k : ℕ} {n : Fin k → ℕ} {S : Fin k → Set (XTop X)}
    (hcov : ⋃ i, S i = Set.univ) (hcomp : ∀ i, IsOrderComponent (S i))
    (htree : ∀ i, IsTreePoset (n i) (S i)) (hn : ∀ i, 2 ≤ n i) :
    TThreeQuarterSpace (XTop X) := by
  have huniv_fin : (Set.univ : Set (XTop X)).Finite :=
    hcov ▸ Set.finite_iUnion fun i ↦ (htree i).finite
  have hfinXTop : Finite (XTop X) := Set.finite_univ_iff.mp huniv_fin
  have hfin : X.Finite :=
    Set.finite_coe_iff.mpr ((orderIsoSubtype X).toEquiv.finite_iff.mp hfinXTop)
  rw [TopologicalSpace.tThreeQuarterSpace_iff]
  intro x
  rcases Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x) with ⟨i, hxS⟩
  obtain ⟨_, m, hmS, hle, hcard, hincomp⟩ := isTreePoset_iff.mp (htree i)
  by_cases hxm : x = m
  · subst hxm
    exact Or.inl (isClosed_singleton_iff_isMax.mpr ((hcomp i).isMax hmS fun y hyS _ ↦ hle y hyS))
  · exact Or.inr (isRegularOpenPoint_of_treeComponent hfin (hn i) (hcomp i)
      hxS hxm hle hcard hincomp)

/-- **Tree-forest criterion for $T_{\frac{3}{4}}$ separation (nonempty forest)**: a finite
nonempty forest of order components $\mathcal{T}_{n_i}$ (`2 ≤ n_i`) is $T_{\frac{3}{4}}$, has
`Order.krullDim (Order.XTop X) = 1`, and is not $T_1$. -/
theorem tThreeQuarterSpace_and_not_t1Space_of_treeForest (X : Set L) [IsXTop L X]
    (hforest : IsOrderComponentForest (fun S : Set (XTop X) ↦ ∃ n ≥ 2, IsTreePoset n S)) :
    TThreeQuarterSpace (XTop X) ∧ Order.krullDim (XTop X) = 1 ∧ ¬ T1Space (XTop X) := by
  obtain ⟨k, S, hcov, _, hcomp⟩ := isOrderComponentForest_iff.mp hforest
  choose n hn htree using fun i ↦ (hcomp i).2
  have ht34 : TThreeQuarterSpace (XTop X) :=
    tThreeQuarterSpace_of_treeForest X hcov (fun i ↦ (hcomp i).1) htree hn
  have hle1 : Order.krullDim (XTop X) ≤ 1 :=
    ((tQuarterSpace_xTop_tfae X).out 1 2 rfl rfl).mp ht34.toTHalfSpace.toTQuarterSpace
  obtain ⟨x, _, m, _, hxm⟩ := (htree 0).exists_lt
  have hdim : Order.krullDim (XTop X) = 1 :=
    le_antisymm hle1 (Order.one_le_krullDim_iff.mpr ⟨x, m, hxm⟩)
  refine ⟨ht34, hdim, fun ht1 ↦ ?_⟩
  have h0 := (t1Space_iff_krullDim_nonpos X).mp ht1
  rw [hdim] at h0
  exact absurd h0 (by decide)

/-- **No-dual-tree obstruction to $T_{\frac{3}{4}}$ separation**: if `X` is finite and
`Order.XTop X` is $T_{\frac{3}{4}}$, then `Order.krullDim (Order.XTop X) ≤ 1` and `Order.XTop X`
contains no order component that is a dual tree $\mathcal{V}_n$ (`1 ≤ n`). -/
theorem krullDim_not_dualTree_of_tThreeQuarterSpace {X : Set L} [IsXTop L X] (hfin : X.Finite)
    (ht34 : TThreeQuarterSpace (XTop X)) :
    Order.krullDim (XTop X) ≤ 1 ∧
      ¬ ∃ (n : ℕ) (S : Set (XTop X)), IsOrderComponent S ∧ IsDualTreePoset n S := by
  refine ⟨((tQuarterSpace_xTop_tfae X).out 1 2 rfl rfl).mp ht34.toTHalfSpace.toTQuarterSpace, ?_⟩
  rintro ⟨n, S, hcomp, hdual⟩
  obtain ⟨hn, x, hxS, hle, hcard, _⟩ := isDualTreePoset_iff.mp hdual
  have hpos : 0 < Nat.card {m : XTop X // m ∈ S ∧ m ≠ x} := hcard ▸ by omega
  obtain ⟨⟨m, hmS, hmx⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  have hx_lt : x < m := lt_of_le_of_ne (hle m hmS) hmx.symm
  have hx_not_cl : ¬ IsClosed ({x} : Set (XTop X)) := fun hcl ↦
    hx_lt.not_ge (isClosed_singleton_iff_isMax.mp hcl hx_lt.le)
  have hvarS : variety X x.val = S := by
    ext y; simp only [mem_variety_iff]
    exact ⟨fun hxy ↦ by_contra fun hyS ↦
        (isOrderComponent_iff.mp hcomp) x hxS y hyS (Or.inl (XTop.le_iff.mpr hxy)),
      fun hyS ↦ XTop.le_iff.mp (hle y hyS)⟩
  let a : L := sInf (XTop.val '' Sᶜ)
  have hbasicS : basicOpen X a = S := by
    ext y; simp only [mem_basicOpen_iff]
    refine ⟨fun hay ↦ by_contra fun hyS ↦ hay (sInf_le ⟨y, hyS, rfl⟩), fun hyS hay ↦ ?_⟩
    have hcfin : (XTop.val '' Sᶜ).Finite := hfin.subset (fun _ ⟨w, _, hw⟩ ↦ hw ▸ w.mem)
    obtain ⟨_, ⟨w, hwS, rfl⟩, hwy⟩ :=
      (IsXTop.isStronglyIrredIn_self y.mem) (XTop.val '' Sᶜ) hcfin
        (fun _ ⟨w, _, hw⟩ ↦ hw ▸ w.mem) hay
    exact (isOrderComponent_iff.mp hcomp) y hyS w hwS (Or.inr (XTop.le_iff.mpr hwy))
  have hSopen : IsOpen S := hbasicS ▸ isOpen_basicOpen a
  have hx_not_ro : ¬ IsRegularOpenPoint x := fun hro ↦ by
    rw [isRegularOpenPoint_iff, isRegularOpen_iff, closure_singleton_eq_variety, hvarS,
      hSopen.interior_eq] at hro
    exact hmx (Set.mem_singleton_iff.mp (hro ▸ hmS))
  exact (TopologicalSpace.tThreeQuarterSpace_iff.mp ht34 x).elim hx_not_cl hx_not_ro

/-- **Finite $(\mathcal{T}, \mathcal{V})$-forests**: any finite nonempty forest of order components
each isomorphic to some $\mathcal{T}_n$ or $\mathcal{V}_k$ has finite `X`,
`Order.krullDim (Order.XTop X) = 1`, is $T_{\frac{1}{2}}$, and is not $T_1$. -/
theorem tHalfSpace_of_treeDualTreeForest (X : Set L) [IsXTop L X]
    (hforest : IsOrderComponentForest
      (fun S : Set (XTop X) ↦ (∃ n, IsTreePoset n S) ∨ (∃ k, IsDualTreePoset k S))) :
    X.Finite ∧ Order.krullDim (XTop X) = 1 ∧ THalfSpace (XTop X) ∧ ¬ T1Space (XTop X) := by
  obtain ⟨k, S, hcov, _, hcomp⟩ := isOrderComponentForest_iff.mp hforest
  have hSfin : ∀ i, (S i).Finite := fun i ↦
    (hcomp i).2.elim (fun ⟨_, ht⟩ ↦ ht.finite) (fun ⟨_, hv⟩ ↦ hv.finite)
  have hfinXTop : Finite (XTop X) := Set.finite_univ_iff.mp (hcov ▸ Set.finite_iUnion hSfin)
  have hfin : X.Finite :=
    Set.finite_coe_iff.mpr ((orderIsoSubtype X).toEquiv.finite_iff.mp hfinXTop)
  have hle1 : Order.krullDim (XTop X) ≤ 1 := by
    rw [Order.krullDim_le_one_iff]
    intro x
    rcases Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x) with ⟨i, hxS⟩
    rcases (hcomp i).2 with ⟨n, ht⟩ | ⟨n, hv⟩
    · obtain ⟨_, m, _, hle, _, hincomp⟩ := isTreePoset_iff.mp ht
      by_cases hxm : x = m
      · exact Or.inr ((hcomp i).1.isMax hxS fun y hyS _ ↦ hxm ▸ hle y hyS)
      · exact Or.inl ((hcomp i).1.isMin hxS fun y hyS hyx ↦ by
          by_cases hym : y = m
          · exact (hxm (le_antisymm (hle x hxS) (hym ▸ hyx))).elim
          · exact (hincomp y hyS hym x hxS hxm hyx).ge)
    · obtain ⟨_, r, _, hle, _, hincomp⟩ := isDualTreePoset_iff.mp hv
      by_cases hxr : x = r
      · exact Or.inl ((hcomp i).1.isMin hxS fun y hyS _ ↦ hxr ▸ hle y hyS)
      · exact Or.inr ((hcomp i).1.isMax hxS fun y hyS hxy ↦ by
          by_cases hyr : y = r
          · exact (hxr (le_antisymm (hyr ▸ hxy) (hle x hxS))).elim
          · exact (hincomp x hxS hxr y hyS hyr hxy).ge)
  have hge1 : (1 : WithBot ℕ∞) ≤ Order.krullDim (XTop X) := by
    rw [Order.one_le_krullDim_iff]
    rcases (hcomp 0).2 with ⟨n, ht⟩ | ⟨n, hv⟩
    · obtain ⟨x, _, m, _, hxm⟩ := ht.exists_lt; exact ⟨x, m, hxm⟩
    · obtain ⟨x, _, m, _, hxm⟩ := hv.exists_lt; exact ⟨x, m, hxm⟩
  have hdim : Order.krullDim (XTop X) = 1 := le_antisymm hle1 hge1
  refine ⟨hfin, hdim, ((tHalfSpace_xTop_tfae_of_finite X hfin).out 2 1 rfl rfl).mp hle1,
    fun ht1 ↦ ?_⟩
  have h0 := (t1Space_iff_krullDim_nonpos X).mp ht1
  rw [hdim] at h0
  exact absurd h0 (by decide)

end ThreeQuarterTheory

end Papers.arxiv_2510_22355
