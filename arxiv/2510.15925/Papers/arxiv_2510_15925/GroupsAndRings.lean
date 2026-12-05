module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kleyn, "Continuous Group of
   Transformations", arXiv:2510.15925 (v1), https://arxiv.org/abs/2510.15925. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Algebra.Module.End
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Groups, Rings, Homomorphisms, and Free Abelian Groups (Chapter 2, §§2.1–2.5)

Formalization of Ch. 2 (§§2.1–2.5) of Aleks Kleyn, *Continuous Group of Transformations*
(`arXiv:2510.15925v1`), pairing multiplicative and additive formulations on canonical `Mathlib`
carriers (`Monoid`, `Group`, `Subgroup`, `QuotientGroup`, `NonUnitalRing`, `Ring`, `IsField`,
`MonoidHom`, `AddMonoid.End`, and `FreeAbelianGroup`).

* §2.1: `mul_unit_unique`, `add_zero_unique`, `mul_inv_unique`, `add_neg_unique`, `leftCoset`,
  `rightCoset`, `addLeftCoset`, `addRightCoset`, `leftCoset_eq_of_nonempty_inter`,
  `addLeftCoset_eq_of_nonempty_inter`, `normal_iff_leftCoset_eq_rightCoset`,
  `addNormal_iff_addLeftCoset_eq_addRightCoset`, `leftCoset_eq_iff_leftRel`,
  `addLeftCoset_eq_iff_leftRel`, `leftCoset_mul_leftCoset`, `addLeftCoset_add_addLeftCoset`,
  `quotientGroup_mk'_coset`, `quotientAddGroup_mk'_coset`.
* §2.2--2.3: `ring_zero_mul`, `ring_mul_zero`, `ring_neg_identities`, `ring_neg_one_mul`,
  `isField_iff_units_eq_compl_zero`, `isField_iff_nonzero_mul_group`, `monoidHom_iff_mul_one`,
  `addMonoidHom_iff_add_zero`, `group_map_one_and_inv`, `addGroup_map_zero_and_neg`,
  `monoidHom_mul_pointwise`, `addMonoidHom_add_pointwise`, `monoidHom_range_subgroup`,
  `addMonoidHom_range_subgroup`, `injective_iff_ker_eq_bot`, `add_injective_iff_ker_eq_bot`,
  `ker_normal_and_cosets`, `addKer_normal_and_cosets`, `exists_monoidHom_ker_eq`,
  `exists_addMonoidHom_ker_eq`.
* §2.4--2.5: `zsmul_rec_laws`, `zpow_rec_laws`, `intEndHom`, `intEndHom_eq_toAddMonoidEnd`,
  `zsmul_laws`, `addMonoidHom_map_zsmul`, `monoidHom_map_zpow`,
  `addSubgroup_closure_eq_finsupp_sum`, `subgroup_closure_eq_finsupp_prod`, `GroupGeneratingSet`,
  `GroupQuasibasis`, `GroupLinearIndependent`, `GroupBasis`,
  `groupQuasibasis_iff_not_mem_closure_sdiff`, `groupBasis_iff_generating_linearIndependent`,
  `MulGroupGeneratingSet`, `MulGroupQuasibasis`, `MulGroupLinearIndependent`, `MulGroupBasis`,
  `mulGroupBasis_iff_generating_linearIndependent`, `freeAbelianEmbedding`,
  `freeAbelianGroup_universal`, `mulFreeAbelianOf`, `mulFreeAbelianEmbedding`,
  `mulFreeAbelianLift`, `mulFreeAbelianGroup_universal`, `IsFreeAbelianGroup`,
  `isFreeAbelianGroup_iff_exists_addEquiv`, `groupBasis_range_of`,
  `exists_addEquiv_freeAbelianGroup_iff_exists_basis`, `isFreeAbelianGroup_iff_exists_basis`,
  `IsFreeMulAbelianGroup`, `isFreeMulAbelianGroup_iff_exists_mulEquiv`,
  `exists_mulEquiv_freeAbelianGroup_iff_exists_basis`, `isFreeMulAbelianGroup_iff_exists_basis`.
-/

@[expose] public section

namespace Papers.arxiv_2510_15925

open Function Set
open scoped Pointwise

universe u v

/-! ### Section 2.1: Monoids, Groups, Cosets, Normal Subgroups, and Factor Groups -/

/-- Uniqueness of the two-sided multiplicative identity element. -/
theorem mul_unit_unique {M : Type*} [Mul M] {e₁ e₂ : M}
    (h₁ : ∀ a : M, e₁ * a = a ∧ a * e₁ = a) (h₂ : ∀ a : M, e₂ * a = a ∧ a * e₂ = a) :
    e₁ = e₂ :=
  calc e₁ = e₁ * e₂ := (h₂ e₁).2.symm
    _ = e₂ := (h₁ e₂).1

/-- Uniqueness of the two-sided additive zero element. -/
theorem add_zero_unique {A : Type*} [Add A] {z₁ z₂ : A}
    (h₁ : ∀ a : A, z₁ + a = a ∧ a + z₁ = a) (h₂ : ∀ a : A, z₂ + a = a ∧ a + z₂ = a) :
    z₁ = z₂ :=
  calc z₁ = z₁ + z₂ := (h₂ z₁).2.symm
    _ = z₂ := (h₁ z₂).1

/-- Uniqueness of two-sided multiplicative inverses in a monoid. -/
theorem mul_inv_unique {M : Type*} [Monoid M] {a y₁ y₂ : M}
    (h₁ : y₁ * a = 1) (h₂ : a * y₂ = 1) : y₁ = y₂ :=
  calc y₁ = y₁ * (a * y₂) := by rw [h₂, mul_one]
    _ = (y₁ * a) * y₂ := (mul_assoc y₁ a y₂).symm
    _ = y₂ := by rw [h₁, one_mul]

/-- Uniqueness of two-sided additive inverses in an additive monoid. -/
theorem add_neg_unique {A : Type*} [AddMonoid A] {a y₁ y₂ : A}
    (h₁ : y₁ + a = 0) (h₂ : a + y₂ = 0) : y₁ = y₂ :=
  calc y₁ = y₁ + (a + y₂) := by rw [h₂, add_zero]
    _ = (y₁ + a) + y₂ := (add_assoc y₁ a y₂).symm
    _ = y₂ := by rw [h₁, zero_add]

/-- Multiplicative left coset `aH = {a * b | b ∈ H}` of a subgroup `H`. -/
def leftCoset {G : Type*} [Group G] (a : G) (H : Subgroup G) : Set G := {x | ∃ b ∈ H, x = a * b}
/-- Multiplicative right coset `Ha = {b * a | b ∈ H}` of a subgroup `H`. -/
def rightCoset {G : Type*} [Group G] (a : G) (H : Subgroup G) : Set G := {x | ∃ b ∈ H, x = b * a}
/-- Additive left coset `a + H = {a + b | b ∈ H}` of an additive subgroup `H`. -/
def addLeftCoset {G : Type*} [AddGroup G] (a : G) (H : AddSubgroup G) : Set G :=
  {x | ∃ b ∈ H, x = a + b}
/-- Additive right coset `H + a = {b + a | b ∈ H}` of an additive subgroup `H`. -/
def addRightCoset {G : Type*} [AddGroup G] (a : G) (H : AddSubgroup G) : Set G :=
  {x | ∃ b ∈ H, x = b + a}

/-- Bridge from `leftCoset` to Mathlib's pointwise coset `a • (H : Set G)`. -/
theorem leftCoset_eq_smul {G : Type*} [Group G] (a : G) (H : Subgroup G) :
    leftCoset a H = a • (H : Set G) :=
  Set.ext fun _ ↦ ⟨fun ⟨b, hb, hx⟩ ↦ ⟨b, hb, hx.symm⟩, fun ⟨b, hb, hx⟩ ↦ ⟨b, hb, hx.symm⟩⟩
/-- Bridge from `rightCoset` to Mathlib's pointwise right coset. -/
theorem rightCoset_eq_op_smul {G : Type*} [Group G] (a : G) (H : Subgroup G) :
    rightCoset a H = MulOpposite.op a • (H : Set G) :=
  Set.ext fun _ ↦ ⟨fun ⟨b, hb, hx⟩ ↦ ⟨b, hb, hx.symm⟩, fun ⟨b, hb, hx⟩ ↦ ⟨b, hb, hx.symm⟩⟩
/-- Bridge from `addLeftCoset` to Mathlib's pointwise left coset `a +ᵥ (H : Set G)`. -/
theorem addLeftCoset_eq_vadd {G : Type*} [AddGroup G] (a : G) (H : AddSubgroup G) :
    addLeftCoset a H = a +ᵥ (H : Set G) :=
  Set.ext fun _ ↦ ⟨fun ⟨b, hb, hx⟩ ↦ ⟨b, hb, hx.symm⟩, fun ⟨b, hb, hx⟩ ↦ ⟨b, hb, hx.symm⟩⟩
/-- Bridge from `addRightCoset` to Mathlib's pointwise additive right coset. -/
theorem addRightCoset_eq_op_vadd {G : Type*} [AddGroup G] (a : G) (H : AddSubgroup G) :
    addRightCoset a H = AddOpposite.op a +ᵥ (H : Set G) :=
  Set.ext fun _ ↦ ⟨fun ⟨b, hb, hx⟩ ↦ ⟨b, hb, hx.symm⟩, fun ⟨b, hb, hx⟩ ↦ ⟨b, hb, hx.symm⟩⟩

@[simp] theorem mem_leftCoset_iff {G : Type*} [Group G] {a x : G} {H : Subgroup G} :
    x ∈ leftCoset a H ↔ a⁻¹ * x ∈ H := by
  rw [leftCoset_eq_smul, _root_.mem_leftCoset_iff, SetLike.mem_coe]
@[simp] theorem mem_rightCoset_iff {G : Type*} [Group G] {a x : G} {H : Subgroup G} :
    x ∈ rightCoset a H ↔ x * a⁻¹ ∈ H := by
  rw [rightCoset_eq_op_smul, _root_.mem_rightCoset_iff, SetLike.mem_coe]
@[simp] theorem mem_addLeftCoset_iff {G : Type*} [AddGroup G] {a x : G} {H : AddSubgroup G} :
    x ∈ addLeftCoset a H ↔ -a + x ∈ H := by
  rw [addLeftCoset_eq_vadd, _root_.mem_leftAddCoset_iff, SetLike.mem_coe]
@[simp] theorem mem_addRightCoset_iff {G : Type*} [AddGroup G] {a x : G} {H : AddSubgroup G} :
    x ∈ addRightCoset a H ↔ x + -a ∈ H := by
  rw [addRightCoset_eq_op_vadd, _root_.mem_rightAddCoset_iff, SetLike.mem_coe]

/-- Overlapping multiplicative left cosets coincide (`aH ∩ bH ≠ ∅ → aH = bH`). -/
theorem leftCoset_eq_of_nonempty_inter {G : Type*} [Group G] {a b : G} {H : Subgroup G}
    (hne : (leftCoset a H ∩ leftCoset b H).Nonempty) : leftCoset a H = leftCoset b H := by
  rcases hne with ⟨_, ⟨c, hc, rfl⟩, ⟨d, hd, hcd⟩⟩
  have hcos : (c * d⁻¹) • (H : Set G) = H :=
    _root_.leftCoset_mem_leftCoset H (H.mul_mem hc (H.inv_mem hd))
  have hb : a * (c * d⁻¹) = b := by rw [← mul_assoc, hcd, mul_assoc, mul_inv_cancel, mul_one]
  rw [leftCoset_eq_smul, ← hcos, leftCoset_assoc, hb, leftCoset_eq_smul]

/-- Overlapping additive left cosets coincide (`(a + H) ∩ (b + H) ≠ ∅ → a + H = b + H`). -/
theorem addLeftCoset_eq_of_nonempty_inter {G : Type*} [AddGroup G] {a b : G} {H : AddSubgroup G}
    (hne : (addLeftCoset a H ∩ addLeftCoset b H).Nonempty) :
    addLeftCoset a H = addLeftCoset b H := by
  rcases hne with ⟨_, ⟨c, hc, rfl⟩, ⟨d, hd, hcd⟩⟩
  have hcos : (c + -d) +ᵥ (H : Set G) = H :=
    _root_.leftAddCoset_mem_leftAddCoset H (H.add_mem hc (H.neg_mem hd))
  have hb : a + (c + -d) = b := by rw [← add_assoc, hcd, add_assoc, add_neg_cancel, add_zero]
  rw [addLeftCoset_eq_vadd, ← hcos, leftAddCoset_assoc, hb, addLeftCoset_eq_vadd]

/-- Characterization of normal subgroups: `H.Normal ↔ ∀ a, leftCoset a H = rightCoset a H`. -/
theorem normal_iff_leftCoset_eq_rightCoset {G : Type*} [Group G] (H : Subgroup G) :
    H.Normal ↔ ∀ a : G, leftCoset a H = rightCoset a H :=
  ⟨fun hN a ↦ by rw [leftCoset_eq_smul, rightCoset_eq_op_smul]; exact eq_cosets_of_normal H hN a,
   fun h ↦ ⟨fun n hn g ↦ by
     simpa [mul_assoc] using mem_rightCoset_iff.mp (h g ▸ by simp [hn] : g * n ∈ rightCoset g H)⟩⟩

/-- Characterization of normal additive subgroups: `H.Normal ↔ ∀ a, a + H = H + a`. -/
theorem addNormal_iff_addLeftCoset_eq_addRightCoset {G : Type*} [AddGroup G] (H : AddSubgroup G) :
    H.Normal ↔ ∀ a : G, addLeftCoset a H = addRightCoset a H :=
  ⟨fun hN a ↦ by rw [addLeftCoset_eq_vadd, addRightCoset_eq_op_vadd]
                 exact eq_addCosets_of_normal H hN a,
   fun h ↦ ⟨fun n hn g ↦ by
     simpa [add_assoc] using
       mem_addRightCoset_iff.mp (h g ▸ by simp [hn] : g + n ∈ addRightCoset g H)⟩⟩

/-- Multiplicative coset equality coincides with `QuotientGroup.leftRel H`. -/
theorem leftCoset_eq_iff_leftRel {G : Type*} [Group G] (H : Subgroup G) (a b : G) :
    leftCoset a H = leftCoset b H ↔ QuotientGroup.leftRel H a b := by
  rw [leftCoset_eq_smul, leftCoset_eq_smul, _root_.leftCoset_eq_iff, QuotientGroup.leftRel_apply]

/-- Additive coset equality coincides with `QuotientAddGroup.leftRel H`. -/
theorem addLeftCoset_eq_iff_leftRel {G : Type*} [AddGroup G] (H : AddSubgroup G) (a b : G) :
    addLeftCoset a H = addLeftCoset b H ↔ QuotientAddGroup.leftRel H a b := by
  rw [addLeftCoset_eq_vadd, addLeftCoset_eq_vadd, _root_.leftAddCoset_eq_iff,
    QuotientAddGroup.leftRel_apply]

/-- For normal `H`, pointwise coset multiplication satisfies `(aH)(bH) = (ab)H`. -/
theorem leftCoset_mul_leftCoset {G : Type*} [Group G] (H : Subgroup G) [hN : H.Normal]
    (a b : G) : leftCoset a H * leftCoset b H = leftCoset (a * b) H := by
  ext x; rw [mem_mul, mem_leftCoset_iff]
  refine ⟨fun ⟨y, hy, z, hz, hx⟩ ↦ ?_, fun hx ↦ ⟨a, by simp [H.one_mem], a⁻¹ * x, ?_, by simp⟩⟩
  · rw [mem_leftCoset_iff] at hy hz
    rw [show (a * b)⁻¹ * x = (b⁻¹ * (a⁻¹ * y) * b) * (b⁻¹ * z) by rw [← hx]; simp [mul_assoc]]
    exact H.mul_mem (hN.conj_mem' _ hy b) hz
  · simpa [mem_leftCoset_iff, mul_assoc] using hx

/-- For normal `H`, additive coset addition satisfies `(a + H) + (b + H) = (a + b) + H`. -/
theorem addLeftCoset_add_addLeftCoset {G : Type*} [AddGroup G] (H : AddSubgroup G) [hN : H.Normal]
    (a b : G) : addLeftCoset a H + addLeftCoset b H = addLeftCoset (a + b) H := by
  ext x; rw [mem_add, mem_addLeftCoset_iff]
  refine ⟨fun ⟨y, hy, z, hz, hx⟩ ↦ ?_, fun hx ↦ ⟨a, by simp [H.zero_mem], -a + x, ?_, by simp⟩⟩
  · rw [mem_addLeftCoset_iff] at hy hz
    rw [show -(a + b) + x = (-b + (-a + y) + -(-b)) + (-b + z) by rw [← hx]; simp [add_assoc]]
    exact H.add_mem (hN.conj_mem _ hy (-b)) hz
  · simpa [mem_addLeftCoset_iff, add_assoc] using hx

/-- `QuotientGroup.mk' H` identifies elements iff their cosets agree, with coset fibers. -/
theorem quotientGroup_mk'_coset {G : Type*} [Group G] (H : Subgroup G) [H.Normal] (a b : G) :
    (QuotientGroup.mk' H a = QuotientGroup.mk' H b ↔ leftCoset a H = leftCoset b H) ∧
      ⇑(QuotientGroup.mk' H) ⁻¹' {QuotientGroup.mk' H a} = leftCoset a H := by
  have hiff (x y : G) : QuotientGroup.mk' H x = QuotientGroup.mk' H y ↔
      leftCoset x H = leftCoset y H := by
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
      ← QuotientGroup.leftRel_apply, leftCoset_eq_iff_leftRel]
  refine ⟨hiff a b, Set.ext fun x ↦ ?_⟩
  rw [mem_preimage, mem_singleton_iff, eq_comm, hiff a x, leftCoset_eq_iff_leftRel,
    QuotientGroup.leftRel_apply, mem_leftCoset_iff]

/-- `QuotientAddGroup.mk' H` identifies elements iff cosets agree, with additive coset fibers. -/
theorem quotientAddGroup_mk'_coset {G : Type*} [AddGroup G] (H : AddSubgroup G) [H.Normal]
    (a b : G) :
    (QuotientAddGroup.mk' H a = QuotientAddGroup.mk' H b ↔ addLeftCoset a H = addLeftCoset b H) ∧
      ⇑(QuotientAddGroup.mk' H) ⁻¹' {QuotientAddGroup.mk' H a} = addLeftCoset a H := by
  have hiff (x y : G) : QuotientAddGroup.mk' H x = QuotientAddGroup.mk' H y ↔
      addLeftCoset x H = addLeftCoset y H := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq,
      ← QuotientAddGroup.leftRel_apply, addLeftCoset_eq_iff_leftRel]
  refine ⟨hiff a b, Set.ext fun x ↦ ?_⟩
  rw [mem_preimage, mem_singleton_iff, eq_comm, hiff a x, addLeftCoset_eq_iff_leftRel,
    QuotientAddGroup.leftRel_apply, mem_addLeftCoset_iff]

/-! ### Section 2.2: Rings and Fields -/

/-- In any non-unital ring, `0 * a = 0`. -/
theorem ring_zero_mul {R : Type*} [NonUnitalRing R] (a : R) : (0 : R) * a = 0 :=
  add_right_cancel (by rw [← right_distrib, zero_add, zero_add] : 0 * a + a * a = 0 + a * a)
/-- In any non-unital ring, `a * 0 = 0`. -/
theorem ring_mul_zero {R : Type*} [NonUnitalRing R] (a : R) : a * (0 : R) = 0 :=
  add_right_cancel (by rw [← left_distrib, zero_add, zero_add] : a * 0 + a * a = 0 + a * a)

/-- Ring sign laws derived from additive group axioms and distributivity. -/
theorem ring_neg_identities {R : Type*} [NonUnitalRing R] (a b : R) :
    (-a) * b = -(a * b) ∧ a * (-b) = -(a * b) ∧ (-a) * (-b) = a * b := by
  have h1 : (-a) * b = -(a * b) :=
    add_neg_unique (by rw [← right_distrib, neg_add_cancel, ring_zero_mul]) (add_neg_cancel _)
  have h2 : a * (-b) = -(a * b) :=
    add_neg_unique (by rw [← left_distrib, neg_add_cancel, ring_mul_zero]) (add_neg_cancel _)
  have hs : (-a) * (-b) + (-a) * b = 0 := by rw [← left_distrib, neg_add_cancel, ring_mul_zero]
  exact ⟨h1, h2, by rw [add_neg_unique hs (add_neg_cancel _), h1, neg_neg]⟩

/-- In a unital ring, `(-1) * a = -a`. -/
theorem ring_neg_one_mul {R : Type*} [Ring R] (a : R) : (-1 : R) * a = -a :=
  add_neg_unique (by rw [← right_distrib, neg_add_cancel, ring_zero_mul] : (-1) * a + 1 * a = 0)
    (by rw [one_mul, add_neg_cancel])

/-- A commutative ring `F` is a field iff `Set.range ((↑) : Fˣ → F) = {x : F | x ≠ 0}`. -/
theorem isField_iff_units_eq_compl_zero {F : Type*} [CommRing F] :
    IsField F ↔ Set.range ((↑) : Fˣ → F) = {x : F | x ≠ 0} := by
  refine ⟨fun hF ↦ ?_, fun hr ↦ ?_⟩
  · have h01 : (1 : F) ≠ 0 :=
      let ⟨x, y, hxy⟩ := hF.exists_pair_ne
      fun h10 ↦ hxy (by rw [← mul_one x, ← mul_one y, h10, mul_zero, mul_zero])
    ext x; simp only [mem_range, mem_ofPred_eq]
    refine ⟨fun ⟨u, hu⟩ hx ↦ h01 (by simpa [hu, hx] using u.mul_inv.symm), fun hx ↦ ?_⟩
    obtain ⟨y, hy⟩ := hF.mul_inv_cancel hx
    exact ⟨⟨x, y, hy, (mul_comm y x).trans hy⟩, rfl⟩
  · have h1 : (1 : F) ∈ {x : F | x ≠ 0} := hr ▸ ⟨1, rfl⟩
    refine ⟨⟨1, 0, h1⟩, mul_comm, fun {a} ha ↦ ?_⟩
    obtain ⟨u, rfl⟩ := show a ∈ Set.range ((↑) : Fˣ → F) from hr.symm ▸ ha
    exact ⟨↑u⁻¹, u.mul_inv⟩

/-- Kleyn's field characterization: `F` is a field iff `F \ {0}` forms a multiplicative group. -/
theorem isField_iff_nonzero_mul_group {F : Type*} [CommRing F] :
    IsField F ↔ (1 : F) ≠ 0 ∧ (∀ a b : F, a ≠ 0 → b ≠ 0 → a * b ≠ 0) ∧
      (∀ a : F, a ≠ 0 → ∃ b : F, b ≠ 0 ∧ a * b = 1 ∧ b * a = 1) := by
  refine ⟨fun hF ↦ ?_, fun ⟨h10, _, hinv⟩ ↦ ⟨⟨1, 0, h10⟩, mul_comm, fun ha ↦ ?_⟩⟩
  · have h10 : (1 : F) ≠ 0 :=
      let ⟨x, y, hxy⟩ := hF.exists_pair_ne
      fun h ↦ hxy (by rw [← mul_one x, ← mul_one y, h, mul_zero, mul_zero])
    refine ⟨h10, fun a b ha hb hab ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨c, hc⟩ := hF.mul_inv_cancel ha
      exact hb (by rw [← one_mul b, ← hc, mul_comm a c, mul_assoc, hab, mul_zero])
    · obtain ⟨b, hab⟩ := hF.mul_inv_cancel ha
      exact ⟨b, fun hb0 ↦ h10 (by rw [← hab, hb0, mul_zero]), hab, (mul_comm b a).trans hab⟩
  · obtain ⟨b, _, hab, _⟩ := hinv _ ha; exact ⟨b, hab⟩

/-! ### Section 2.3: Group Homomorphisms, Kernels, Images, and Quotient Realization -/

/-- A map between monoids is a monoid homomorphism iff it preserves `*` and `1`. -/
theorem monoidHom_iff_mul_one {M N : Type*} [Monoid M] [Monoid N] (f : M → N) :
    (∃ φ : M →* N, ⇑φ = f) ↔ (∀ a b : M, f (a * b) = f a * f b) ∧ f 1 = 1 :=
  ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ ⟨fun a b ↦ φ.map_mul a b, φ.map_one⟩, fun ⟨hm, ho⟩ ↦ ⟨⟨⟨f, ho⟩, hm⟩, rfl⟩⟩

/-- A map between additive monoids is an additive homomorphism iff it preserves `+` and `0`. -/
theorem addMonoidHom_iff_add_zero {M N : Type*} [AddMonoid M] [AddMonoid N] (f : M → N) :
    (∃ φ : M →+ N, ⇑φ = f) ↔ (∀ a b : M, f (a + b) = f a + f b) ∧ f 0 = 0 :=
  ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ ⟨fun a b ↦ φ.map_add a b, φ.map_zero⟩, fun ⟨ha, hz⟩ ↦ ⟨⟨⟨f, hz⟩, ha⟩, rfl⟩⟩

/-- A multiplicative map between groups automatically preserves `1` and inverses. -/
theorem group_map_one_and_inv {G H : Type*} [Group G] [Group H] {f : G → H}
    (hmul : ∀ a b : G, f (a * b) = f a * f b) : f 1 = 1 ∧ ∀ a : G, f a⁻¹ = (f a)⁻¹ := by
  have hone : f 1 = 1 := mul_left_cancel (by rw [← hmul 1 1, mul_one, mul_one])
  exact ⟨hone, fun a ↦ mul_inv_unique
    (by rw [← hmul a⁻¹ a, inv_mul_cancel, hone]) (mul_inv_cancel (f a))⟩

/-- An additive map between groups automatically preserves `0` and negation. -/
theorem addGroup_map_zero_and_neg {G H : Type*} [AddGroup G] [AddGroup H] {f : G → H}
    (hadd : ∀ a b : G, f (a + b) = f a + f b) : f 0 = 0 ∧ ∀ a : G, f (-a) = -f a := by
  have hzero : f 0 = 0 := add_left_cancel (by rw [← hadd 0 0, add_zero, add_zero])
  exact ⟨hzero, fun a ↦ add_neg_unique
    (by rw [← hadd (-a) a, neg_add_cancel, hzero]) (add_neg_cancel (f a))⟩

/-- Pointwise product of monoid homomorphisms into a commutative monoid is a homomorphism. -/
theorem monoidHom_mul_pointwise {A B : Type*} [Monoid A] [CommMonoid B] (f g : A →* B) :
    (∀ x y : A, f (x * y) * g (x * y) = (f x * g x) * (f y * g y)) ∧
      f 1 * g 1 = 1 ∧ ⇑(f * g) = fun x ↦ f x * g x :=
  ⟨fun x y ↦ by rw [f.map_mul, g.map_mul, mul_mul_mul_comm],
    by rw [f.map_one, g.map_one, mul_one], rfl⟩

/-- Pointwise sum of additive homomorphisms into a commutative monoid is a homomorphism. -/
theorem addMonoidHom_add_pointwise {A B : Type*} [AddMonoid A] [AddCommMonoid B] (f g : A →+ B) :
    (∀ x y : A, f (x + y) + g (x + y) = (f x + g x) + (f y + g y)) ∧
      f 0 + g 0 = 0 ∧ ⇑(f + g) = fun x ↦ f x + g x :=
  ⟨fun x y ↦ by rw [f.map_add, g.map_add, add_add_add_comm],
    by rw [f.map_zero, g.map_zero, add_zero], rfl⟩

/-- Image of a multiplicative group homomorphism forms a subgroup (`f.range`). -/
theorem monoidHom_range_subgroup {G H : Type*} [Group G] [Group H] (f : G →* H) :
    (1 : H) ∈ Set.range f ∧ (∀ y₁ ∈ Set.range f, ∀ y₂ ∈ Set.range f, y₁ * y₂ ∈ Set.range f) ∧
      (∀ y ∈ Set.range f, y⁻¹ ∈ Set.range f) ∧ (f.range : Set H) = Set.range f :=
  ⟨⟨1, (group_map_one_and_inv f.map_mul).1⟩,
    fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ ↦ ha ▸ hb ▸ ⟨a * b, f.map_mul a b⟩,
    fun _ ⟨a, ha⟩ ↦ ha ▸ ⟨a⁻¹, (group_map_one_and_inv f.map_mul).2 a⟩, rfl⟩

/-- Image of an additive group homomorphism forms an additive subgroup (`f.range`). -/
theorem addMonoidHom_range_subgroup {G H : Type*} [AddGroup G] [AddGroup H] (f : G →+ H) :
    (0 : H) ∈ Set.range f ∧ (∀ y₁ ∈ Set.range f, ∀ y₂ ∈ Set.range f, y₁ + y₂ ∈ Set.range f) ∧
      (∀ y ∈ Set.range f, -y ∈ Set.range f) ∧ (f.range : Set H) = Set.range f :=
  ⟨⟨0, (addGroup_map_zero_and_neg f.map_add).1⟩,
    fun _ ⟨a, ha⟩ _ ⟨b, hb⟩ ↦ ha ▸ hb ▸ ⟨a + b, f.map_add a b⟩,
    fun _ ⟨a, ha⟩ ↦ ha ▸ ⟨-a, (addGroup_map_zero_and_neg f.map_add).2 a⟩, rfl⟩

/-- A group homomorphism is injective iff its kernel is trivial (`f.ker = ⊥`). -/
theorem injective_iff_ker_eq_bot {G H : Type*} [Group G] [Group H] (f : G →* H) :
    Function.Injective f ↔ f.ker = ⊥ := by
  refine ⟨fun hinj ↦ Subgroup.ext fun x ↦ ?_, fun hker a b hab ↦ ?_⟩
  · exact ⟨fun hx ↦ hinj (hx.trans f.map_one.symm), fun hx ↦ (Subgroup.mem_bot.mp hx) ▸ f.map_one⟩
  · have hmem : a * b⁻¹ ∈ f.ker := by
      rw [MonoidHom.mem_ker, f.map_mul, hab, (group_map_one_and_inv f.map_mul).2, mul_inv_cancel]
    exact mul_inv_unique (by rwa [hker, Subgroup.mem_bot] at hmem) (inv_mul_cancel b)

/-- An additive group homomorphism is injective iff its kernel is trivial (`f.ker = ⊥`). -/
theorem add_injective_iff_ker_eq_bot {G H : Type*} [AddGroup G] [AddGroup H] (f : G →+ H) :
    Function.Injective f ↔ f.ker = ⊥ := by
  refine ⟨fun hinj ↦ AddSubgroup.ext fun x ↦ ?_, fun hker a b hab ↦ ?_⟩
  · exact ⟨fun hx ↦ hinj (hx.trans f.map_zero.symm),
      fun hx ↦ (AddSubgroup.mem_bot.mp hx) ▸ f.map_zero⟩
  · have hmem : a + -b ∈ f.ker := by
      rw [AddMonoidHom.mem_ker, f.map_add, hab, (addGroup_map_zero_and_neg f.map_add).2,
        add_neg_cancel]
    exact add_neg_unique (by rwa [hker, AddSubgroup.mem_bot] at hmem) (neg_add_cancel b)

/-- Left and right cosets of `f.ker` coincide (`a * ker f = ker f * a`), hence `f.ker.Normal`. -/
theorem ker_normal_and_cosets {G H : Type*} [Group G] [Group H] (f : G →* H) :
    (∀ a : G, leftCoset a f.ker = rightCoset a f.ker) ∧ f.ker.Normal := by
  have hcos (a : G) : leftCoset a f.ker = rightCoset a f.ker := by
    ext x; rw [mem_leftCoset_iff, mem_rightCoset_iff, MonoidHom.mem_ker, MonoidHom.mem_ker]
    have hinv : f a⁻¹ = (f a)⁻¹ := (group_map_one_and_inv f.map_mul).2 a
    exact ⟨fun h ↦ by calc f (x * a⁻¹) = f a * f (a⁻¹ * x) * f a⁻¹ := by simp [f.map_mul]
        _ = 1 := by simp [h, hinv],
      fun h ↦ by calc f (a⁻¹ * x) = f a⁻¹ * f (x * a⁻¹) * f a := by simp [f.map_mul, mul_assoc]
        _ = 1 := by simp [h, hinv]⟩
  exact ⟨hcos, (normal_iff_leftCoset_eq_rightCoset f.ker).mpr hcos⟩

/-- Left and right cosets of `f.ker` coincide (`a + ker f = ker f + a`), hence `f.ker.Normal`. -/
theorem addKer_normal_and_cosets {G H : Type*} [AddGroup G] [AddGroup H] (f : G →+ H) :
    (∀ a : G, addLeftCoset a f.ker = addRightCoset a f.ker) ∧ f.ker.Normal := by
  have hcos (a : G) : addLeftCoset a f.ker = addRightCoset a f.ker := by
    ext x; rw [mem_addLeftCoset_iff, mem_addRightCoset_iff, AddMonoidHom.mem_ker,
      AddMonoidHom.mem_ker]
    have hneg : f (-a) = -f a := (addGroup_map_zero_and_neg f.map_add).2 a
    exact ⟨fun h ↦ by calc f (x + -a) = f a + f (-a + x) + f (-a) := by simp [f.map_add]
        _ = 0 := by simp [h, hneg],
      fun h ↦ by calc f (-a + x) = f (-a) + f (x + -a) + f a := by simp [f.map_add, add_assoc]
        _ = 0 := by simp [h, hneg]⟩
  exact ⟨hcos, (addNormal_iff_addLeftCoset_eq_addRightCoset f.ker).mpr hcos⟩

/-- Every normal subgroup `B` of `G` is the kernel of `QuotientGroup.mk' B : G →* G ⧸ B`. -/
theorem exists_monoidHom_ker_eq {G : Type u} [Group G] (B : Subgroup G) [B.Normal] :
    ∃ (C : Type u) (_ : Group C) (f : G →* C), f.ker = B := by
  refine ⟨G ⧸ B, inferInstance, QuotientGroup.mk' B, Subgroup.ext fun x ↦ ?_⟩
  rw [MonoidHom.mem_ker, ← map_one (QuotientGroup.mk' B), (quotientGroup_mk'_coset B x 1).1,
    leftCoset_eq_iff_leftRel, QuotientGroup.leftRel_apply, mul_one]
  exact B.inv_mem_iff

/-- Every normal additive subgroup `B` of `G` is the kernel of `QuotientAddGroup.mk' B`. -/
theorem exists_addMonoidHom_ker_eq {G : Type u} [AddGroup G] (B : AddSubgroup G) [B.Normal] :
    ∃ (C : Type u) (_ : AddGroup C) (f : G →+ C), f.ker = B := by
  refine ⟨G ⧸ B, inferInstance, QuotientAddGroup.mk' B, AddSubgroup.ext fun x ↦ ?_⟩
  rw [AddMonoidHom.mem_ker, ← map_zero (QuotientAddGroup.mk' B),
    (quotientAddGroup_mk'_coset B x 0).1, addLeftCoset_eq_iff_leftRel,
    QuotientAddGroup.leftRel_apply, add_zero]
  exact B.neg_mem_iff

/-! ### Section 2.4: Integer Action, Structure of Abelian Groups, and Bases -/

/-- Recurrence laws for `zsmul` on an additive commutative group (`0 • g = 0`, `(n±1) • g`). -/
theorem zsmul_rec_laws {G : Type*} [AddCommGroup G] (n : ℤ) (g : G) :
    (0 : ℤ) • g = 0 ∧ (n + 1) • g = n • g + g ∧ (n - 1) • g = n • g - g :=
  ⟨zero_zsmul g, by rw [add_zsmul, one_zsmul], by rw [sub_zsmul, one_zsmul, sub_eq_add_neg]⟩

/-- Recurrence laws for `zpow` on a multiplicative commutative group. -/
theorem zpow_rec_laws {G : Type*} [CommGroup G] (n : ℤ) (g : G) :
    g ^ (0 : ℤ) = 1 ∧ g ^ (n + 1) = g ^ n * g ∧ g ^ (n - 1) = g ^ n * g⁻¹ :=
  ⟨zpow_zero g, by rw [zpow_add, zpow_one], by rw [zpow_sub, zpow_one]⟩

/-- The ring representation `ℤ →+* AddMonoid.End G` induced by the `ℤ`-action on `G`. -/
def intEndHom (G : Type*) [AddCommGroup G] : ℤ →+* AddMonoid.End G where
  toFun n := { toFun := (n • ·), map_zero' := zsmul_zero n, map_add' := fun _ _ ↦ smul_add .. }
  map_one' := AddMonoidHom.ext one_zsmul
  map_mul' m n := AddMonoidHom.ext fun a ↦ mul_zsmul a m n
  map_zero' := AddMonoidHom.ext zero_zsmul
  map_add' m n := AddMonoidHom.ext fun a ↦ add_zsmul a m n

@[simp] theorem intEndHom_apply {G : Type*} [AddCommGroup G] (n : ℤ) (a : G) :
    intEndHom G n a = n • a := rfl

/-- Compatibility between `intEndHom` and Mathlib's `Module.toAddMonoidEnd ℤ G`. -/
theorem intEndHom_eq_toAddMonoidEnd (G : Type*) [AddCommGroup G] :
    intEndHom G = Module.toAddMonoidEnd ℤ G :=
  RingHom.ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl

/-- Fundamental identities of the `ℤ`-action (`1•a = a`, `(m*n)•a = m•(n•a)`, etc.). -/
theorem zsmul_laws {G : Type*} [AddCommGroup G] (m n : ℤ) (a b : G) :
    (1 : ℤ) • a = a ∧ (m * n) • a = m • (n • a) ∧ (m + n) • a = m • a + n • a ∧
      (m - n) • a = m • a - n • a ∧ n • (a + b) = n • a + n • b :=
  ⟨one_zsmul a, mul_zsmul a m n, add_zsmul a m n,
    (sub_zsmul a m n).trans (sub_eq_add_neg _ _).symm, smul_add n a b⟩

/-- Additive group homomorphisms preserve integer multiples (`f (n • a) = n • f a`). -/
theorem addMonoidHom_map_zsmul {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (n : ℤ) (a : G) : f (n • a) = n • f a := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_zsmul, one_zsmul, f.map_add, ih, add_zsmul, one_zsmul]
  | pred k ih => rw [sub_zsmul, one_zsmul, f.map_add, f.map_neg, ih, sub_zsmul, one_zsmul]

/-- Multiplicative group homomorphisms preserve integer powers (`f (a ^ n) = f a ^ n`). -/
theorem monoidHom_map_zpow {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (n : ℤ) (a : G) : f (a ^ n) = (f a) ^ n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add, zpow_one, f.map_mul, ih, zpow_add, zpow_one]
  | pred k ih => rw [zpow_sub, zpow_one, f.map_mul, f.map_inv, ih, zpow_sub, zpow_one]

/-- `AddSubgroup.closure S` consists of finite `ℤ`-linear combinations of elements of `S`. -/
theorem addSubgroup_closure_eq_finsupp_sum {G : Type*} [AddCommGroup G] (S : Set G) :
    (AddSubgroup.closure S : Set G) =
      {g : G | ∃ c : S →₀ ℤ, c.sum (fun s k ↦ k • (s : G)) = g} := by
  ext g; simp only [SetLike.mem_coe, mem_ofPred_eq]
  refine ⟨fun hg ↦ ?_,
    fun ⟨c, hc⟩ ↦ hc ▸ sum_mem fun s _ ↦ zsmul_mem (AddSubgroup.subset_closure s.2) _⟩
  induction hg using AddSubgroup.closure_induction with
  | mem s hs => exact ⟨Finsupp.single ⟨s, hs⟩ 1, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨c₁, rfl⟩ := hx; obtain ⟨c₂, rfl⟩ := hy
    exact ⟨c₁ + c₂, Finsupp.sum_add_index' (fun _ ↦ zero_zsmul _) fun _ ↦ add_zsmul _⟩
  | neg _ _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨-c, by rw [Finsupp.sum_neg_index (fun _ ↦ zero_zsmul _)]; simp [Finsupp.sum_neg]⟩

/-- `Subgroup.closure S` consists of finite integer-exponent products of elements of `S`. -/
theorem subgroup_closure_eq_finsupp_prod {G : Type*} [CommGroup G] (S : Set G) :
    (Subgroup.closure S : Set G) = {g : G | ∃ c : S →₀ ℤ, c.prod (fun s k ↦ (s : G) ^ k) = g} := by
  ext g; simp only [SetLike.mem_coe, mem_ofPred_eq]
  refine ⟨fun hg ↦ ?_,
    fun ⟨c, hc⟩ ↦ hc ▸ prod_mem fun s _ ↦ zpow_mem (Subgroup.subset_closure s.2) _⟩
  induction hg using Subgroup.closure_induction with
  | mem s hs => exact ⟨Finsupp.single ⟨s, hs⟩ 1, by simp⟩
  | one => exact ⟨0, by simp⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨c₁, rfl⟩ := hx; obtain ⟨c₂, rfl⟩ := hy
    exact ⟨c₁ + c₂, Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) fun _ ↦ zpow_add _⟩
  | inv _ _ hx =>
    obtain ⟨c, rfl⟩ := hx
    exact ⟨-c, by rw [Finsupp.prod_neg_index (fun _ ↦ zpow_zero _)]; simp [Finsupp.prod_inv]⟩

/-- A generating set of an additive abelian group `G`. -/
def GroupGeneratingSet {G : Type*} [AddCommGroup G] (S : Set G) : Prop :=
  AddSubgroup.closure S = ⊤
@[simp] theorem groupGeneratingSet_iff {G : Type*} [AddCommGroup G] {S : Set G} :
    GroupGeneratingSet S ↔ AddSubgroup.closure S = ⊤ := Iff.rfl
/-- A quasibasis (minimal generating set) of an additive abelian group `G`. -/
def GroupQuasibasis {G : Type*} [AddCommGroup G] (S : Set G) : Prop :=
  GroupGeneratingSet S ∧ ∀ T ⊆ S, GroupGeneratingSet T → T = S
/-- `ℤ`-linear independence of a subset `S` of an additive abelian group `G`. -/
def GroupLinearIndependent {G : Type*} [AddCommGroup G] (S : Set G) : Prop :=
  ∀ c : S →₀ ℤ, c.sum (fun s k ↦ k • (s : G)) = 0 → c = 0
/-- A basis of an additive abelian group `G`: a linearly independent quasibasis. -/
def GroupBasis {G : Type*} [AddCommGroup G] (S : Set G) : Prop :=
  GroupQuasibasis S ∧ GroupLinearIndependent S

/-- Minimal generating sets (`GroupQuasibasis`) coincide with irredundant generating sets. -/
theorem groupQuasibasis_iff_not_mem_closure_sdiff {G : Type*} [AddCommGroup G] (S : Set G) :
    GroupQuasibasis S ↔ GroupGeneratingSet S ∧ ∀ s ∈ S, s ∉ AddSubgroup.closure (S \ {s}) := by
  refine ⟨fun ⟨hgen, hmin⟩ ↦ ⟨hgen, fun s hs hmem ↦ ?_⟩, fun ⟨hgen, hirr⟩ ↦ ?_⟩
  · classical
    have hsub : S ⊆ (AddSubgroup.closure (S \ {s}) : Set G) := fun x hx ↦
      if hxs : x = s then hxs ▸ hmem else AddSubgroup.subset_closure ⟨hx, hxs⟩
    have hgen' : GroupGeneratingSet (S \ {s}) := by
      rw [groupGeneratingSet_iff, ← top_le_iff, ← hgen, AddSubgroup.closure_le]; exact hsub
    exact ((hmin _ Set.sdiff_subset hgen').symm ▸ hs).2 rfl
  · refine ⟨hgen, fun T hTS hT ↦ Subset.antisymm hTS fun s hs ↦ by_contra fun hsT ↦ ?_⟩
    have hcl : AddSubgroup.closure T ≤ AddSubgroup.closure (S \ {s}) :=
      AddSubgroup.closure_mono fun x hx ↦ ⟨hTS hx, fun hxs ↦ hsT (hxs ▸ hx)⟩
    rw [hT, top_le_iff] at hcl; exact hirr s hs (hcl ▸ AddSubgroup.mem_top s)

/-- `S` is a `GroupBasis` iff it is a `ℤ`-linearly independent generating set. -/
theorem groupBasis_iff_generating_linearIndependent {G : Type*} [AddCommGroup G] (S : Set G) :
    GroupBasis S ↔ GroupGeneratingSet S ∧ GroupLinearIndependent S := by
  refine ⟨fun ⟨⟨hgen, _⟩, hli⟩ ↦ ⟨hgen, hli⟩, fun ⟨hgen, hli⟩ ↦ ?_⟩
  refine ⟨(groupQuasibasis_iff_not_mem_closure_sdiff S).mpr ⟨hgen, fun s hs hmem ↦ ?_⟩, hli⟩
  have hmem' : s ∈ (AddSubgroup.closure (S \ {s}) : Set G) := hmem
  rw [addSubgroup_closure_eq_finsupp_sum] at hmem'
  obtain ⟨c, hc⟩ := hmem'
  let emb : ↑(S \ {s}) ↪ S := ⟨fun x ↦ ⟨x.1, x.2.1⟩, fun a b h ↦ by cases a; cases b; cases h; rfl⟩
  let d : S →₀ ℤ := c.embDomain emb - Finsupp.single ⟨s, hs⟩ 1
  have hd_sum : d.sum (fun x k ↦ k • (x : G)) = 0 := by
    rw [Finsupp.sum_sub_index (fun _ k₁ k₂ ↦ (sub_zsmul _ k₁ k₂).trans (sub_eq_add_neg _ _).symm),
      Finsupp.sum_embDomain, Finsupp.sum_single_index (zero_zsmul _), one_zsmul]
    change c.sum (fun x k ↦ k • (x : G)) - s = 0; rw [hc, sub_self]
  have hds : d ⟨s, hs⟩ = 0 := congrArg (fun f : S →₀ ℤ ↦ f ⟨s, hs⟩) (hli d hd_sum)
  have hnot : (⟨s, hs⟩ : S) ∉ Set.range emb :=
    fun ⟨⟨_, _, hne⟩, hx⟩ ↦ hne (congrArg Subtype.val hx)
  rw [Finsupp.sub_apply, Finsupp.embDomain_of_notMem_range emb c ⟨s, hs⟩ hnot,
    Finsupp.single_eq_same, zero_sub] at hds
  exact one_ne_zero (neg_eq_zero.mp hds)

/-- Generating set of a multiplicative abelian group. -/
def MulGroupGeneratingSet {G : Type*} [CommGroup G] (S : Set G) : Prop := Subgroup.closure S = ⊤
/-- Quasibasis (minimal generating set) of a multiplicative abelian group. -/
def MulGroupQuasibasis {G : Type*} [CommGroup G] (S : Set G) : Prop :=
  MulGroupGeneratingSet S ∧ ∀ T ⊆ S, MulGroupGeneratingSet T → T = S
/-- `ℤ`-linear independence of a subset of a multiplicative abelian group. -/
def MulGroupLinearIndependent {G : Type*} [CommGroup G] (S : Set G) : Prop :=
  ∀ c : S →₀ ℤ, c.prod (fun s k ↦ (s : G) ^ k) = 1 → c = 0
/-- Basis of a multiplicative abelian group: a linearly independent quasibasis. -/
def MulGroupBasis {G : Type*} [CommGroup G] (S : Set G) : Prop :=
  MulGroupQuasibasis S ∧ MulGroupLinearIndependent S

private theorem mulGroupGen_iff_add {G : Type*} [CommGroup G] (S : Set G) :
    MulGroupGeneratingSet S ↔ GroupGeneratingSet (Additive.toMul ⁻¹' S : Set (Additive G)) := by
  rw [MulGroupGeneratingSet, groupGeneratingSet_iff, ← Subgroup.toAddSubgroup_closure]
  exact ⟨fun h ↦ by simp [h], fun h ↦ Subgroup.toAddSubgroup.injective (by simpa using h)⟩

private theorem mulGroupLI_iff_add {G : Type*} [CommGroup G] (S : Set G) :
    MulGroupLinearIndependent S ↔
      GroupLinearIndependent (Additive.toMul ⁻¹' S : Set (Additive G)) := by
  let S' : Set (Additive G) := Additive.toMul ⁻¹' S
  let eqv : S ≃ S' := ⟨fun x ↦ ⟨Additive.ofMul x.1, x.2⟩,
    fun y ↦ ⟨Additive.toMul y.1, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hof : ∀ c : S →₀ ℤ, Additive.ofMul (c.prod fun s k ↦ (s : G) ^ k) =
      c.sum fun s k ↦ k • Additive.ofMul (s : G) := fun c ↦ by
    induction c using Finsupp.induction with
    | zero => simp
    | single_add s k c _ _ ih =>
      rw [Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) fun _ ↦ zpow_add _,
        Finsupp.sum_add_index' (fun _ ↦ zero_zsmul _) fun _ ↦ add_zsmul _,
        Finsupp.prod_single_index (zpow_zero _), Finsupp.sum_single_index (zero_zsmul _),
        ofMul_mul, ← ih, ofMul_zpow]
  refine ⟨fun h c hc ↦ Finsupp.embDomain_eq_zero.mp (h (c.embDomain eqv.symm.toEmbedding) ?_),
    fun h c hc ↦ Finsupp.embDomain_eq_zero.mp (h (c.embDomain eqv.toEmbedding) ?_)⟩
  · apply Additive.ofMul.injective; rw [hof, Finsupp.sum_embDomain]; simpa [eqv] using hc
  · rw [Finsupp.sum_embDomain]; simpa [eqv, hof] using congrArg Additive.ofMul hc

private theorem mulGroupBasis_iff_additive {G : Type u} [CommGroup G] (S : Set G) :
    MulGroupBasis S ↔ GroupBasis (Additive.toMul ⁻¹' S : Set (Additive G)) := by
  refine and_congr ⟨fun ⟨hg, hm⟩ ↦ ⟨(mulGroupGen_iff_add S).mp hg, fun T hTS hTg ↦ ?_⟩,
    fun ⟨hg, hm⟩ ↦ ⟨(mulGroupGen_iff_add S).mpr hg, fun T hTS hTg ↦ ?_⟩⟩ (mulGroupLI_iff_add S)
  · have hT := hm (Additive.ofMul ⁻¹' T) (fun _ hx ↦ hTS hx) ((mulGroupGen_iff_add _).mpr hTg)
    simpa [preimage_preimage] using congrArg (Additive.toMul ⁻¹' ·) hT
  · have hT := hm (Additive.toMul ⁻¹' T) (fun _ hx ↦ hTS hx) ((mulGroupGen_iff_add T).mp hTg)
    simpa [preimage_preimage] using congrArg (Additive.ofMul ⁻¹' ·) hT

/-- `S` is a `MulGroupBasis` iff it is a `ℤ`-linearly independent generating set. -/
theorem mulGroupBasis_iff_generating_linearIndependent {G : Type*} [CommGroup G] (S : Set G) :
    MulGroupBasis S ↔ MulGroupGeneratingSet S ∧ MulGroupLinearIndependent S := by
  rw [mulGroupBasis_iff_additive, groupBasis_iff_generating_linearIndependent]
  exact and_congr (mulGroupGen_iff_add S).symm (mulGroupLI_iff_add S).symm

/-! ### Section 2.5: Free Abelian Groups and Basis Characterization -/

/-- Canonical embedding `S ↪ FreeAbelianGroup S`. -/
def freeAbelianEmbedding (S : Type u) : S ↪ FreeAbelianGroup S :=
  ⟨FreeAbelianGroup.of, FreeAbelianGroup.of_injective⟩
@[simp] theorem freeAbelianEmbedding_apply (S : Type u) (s : S) :
    freeAbelianEmbedding S s = FreeAbelianGroup.of s := rfl

/-- The image of `FreeAbelianGroup.of` generates `FreeAbelianGroup S`. -/
theorem freeAbelianGroup_closure_range_of (S : Type u) :
    AddSubgroup.closure (Set.range (FreeAbelianGroup.of : S → FreeAbelianGroup S)) = ⊤ := by
  rw [AddSubgroup.eq_top_iff']; intro x
  induction x using FreeAbelianGroup.induction_on with
  | zero => exact AddSubgroup.zero_mem _
  | of s => exact AddSubgroup.subset_closure ⟨s, rfl⟩
  | neg s _ => exact AddSubgroup.neg_mem _ (AddSubgroup.subset_closure ⟨s, rfl⟩)
  | add _ _ hx hy => exact AddSubgroup.add_mem _ hx hy

/-- Universal repelling property of `FreeAbelianGroup S` in `Ab(S, +)`. -/
theorem freeAbelianGroup_universal (S : Type u) {G : Type v} [AddCommGroup G] (f : S → G) :
    ∃! g : FreeAbelianGroup S →+ G, g ∘ FreeAbelianGroup.of = f := by
  refine ⟨FreeAbelianGroup.lift f, funext (FreeAbelianGroup.lift_apply_of f), fun g hg ↦ ?_⟩
  refine AddMonoidHom.eq_of_eqOn_dense (freeAbelianGroup_closure_range_of S) ?_
  rintro _ ⟨s, rfl⟩; exact (congrFun hg s).trans (FreeAbelianGroup.lift_apply_of f s).symm

/-- Canonical insertion `S → Multiplicative (FreeAbelianGroup S)`. -/
def mulFreeAbelianOf {S : Type u} (s : S) : Multiplicative (FreeAbelianGroup S) :=
  Multiplicative.ofAdd (FreeAbelianGroup.of s)
/-- Canonical embedding `S ↪ Multiplicative (FreeAbelianGroup S)`. -/
def mulFreeAbelianEmbedding (S : Type u) : S ↪ Multiplicative (FreeAbelianGroup S) :=
  ⟨mulFreeAbelianOf, fun _ _ h ↦ FreeAbelianGroup.of_injective (Multiplicative.ofAdd.injective h)⟩
@[simp] theorem mulFreeAbelianEmbedding_apply (S : Type u) (s : S) :
    mulFreeAbelianEmbedding S s = mulFreeAbelianOf s := rfl

/-- The image of `mulFreeAbelianOf` generates `Multiplicative (FreeAbelianGroup S)`. -/
theorem mulFreeAbelianGroup_closure_range (S : Type u) :
    Subgroup.closure (Set.range (mulFreeAbelianOf (S := S))) = ⊤ := by
  rw [← Subgroup.toAddSubgroup'.injective.eq_iff, Subgroup.toAddSubgroup'_closure]
  exact (congrArg AddSubgroup.closure rfl).trans (freeAbelianGroup_closure_range_of S)

/-- Universal lifting equivalence `(S → G) ≃ (Multiplicative (FreeAbelianGroup S) →* G)`. -/
def mulFreeAbelianLift {S : Type u} {G : Type v} [CommGroup G] :
    (S → G) ≃ (Multiplicative (FreeAbelianGroup S) →* G) where
  toFun f := (FreeAbelianGroup.lift (Additive.ofMul ∘ f)).toMultiplicativeLeft
  invFun g s := g (mulFreeAbelianOf s)
  left_inv f := funext fun s ↦ by
    change Additive.toMul (FreeAbelianGroup.lift (Additive.ofMul ∘ f) (FreeAbelianGroup.of s)) = _
    simp
  right_inv g := MonoidHom.ext fun x ↦
    congrArg Additive.toMul (FreeAbelianGroup.lift_unique _ g.toAdditiveRight
      (fun _ ↦ rfl) (x := Multiplicative.toAdd x)).symm

@[simp] theorem mulFreeAbelianLift_apply_of {S : Type u} {G : Type v} [CommGroup G]
    (f : S → G) (s : S) : mulFreeAbelianLift f (mulFreeAbelianOf s) = f s := by
  change Additive.toMul (FreeAbelianGroup.lift (Additive.ofMul ∘ f) (FreeAbelianGroup.of s)) = f s
  simp

/-- Universal repelling property of `Multiplicative (FreeAbelianGroup S)` in `Ab(S, *)`. -/
theorem mulFreeAbelianGroup_universal (S : Type u) {G : Type v} [CommGroup G] (f : S → G) :
    ∃! g : Multiplicative (FreeAbelianGroup S) →* G, g ∘ mulFreeAbelianOf = f := by
  refine ⟨mulFreeAbelianLift f, funext (mulFreeAbelianLift_apply_of f), fun g hg ↦ ?_⟩
  refine MonoidHom.eq_of_eqOn_dense (mulFreeAbelianGroup_closure_range S) ?_
  rintro _ ⟨s, rfl⟩; exact (congrFun hg s).trans (mulFreeAbelianLift_apply_of f s).symm

/-- Predicate asserting that an additive abelian group `G` is initial in `Ab(S, +)`. -/
def IsFreeAbelianGroup (G : Type u) [AddCommGroup G] : Prop :=
  ∃ (S : Type u) (ι : S → G),
    ∀ (H : Type u) [AddCommGroup H] (f : S → H), ∃! g : G →+ H, g ∘ ι = f

/-- `IsFreeAbelianGroup G` holds iff `G ≃+ FreeAbelianGroup S` for some `S : Type u`. -/
theorem isFreeAbelianGroup_iff_exists_addEquiv (G : Type u) [AddCommGroup G] :
    IsFreeAbelianGroup G ↔ ∃ S : Type u, Nonempty (G ≃+ FreeAbelianGroup S) := by
  refine ⟨?_, fun ⟨S, ⟨e⟩⟩ ↦ ⟨S, e.symm ∘ FreeAbelianGroup.of, fun H _ f ↦ ?_⟩⟩
  · rintro ⟨S, ι, hG⟩
    obtain ⟨g, hg, _⟩ := hG (FreeAbelianGroup S) FreeAbelianGroup.of
    let h := FreeAbelianGroup.lift ι
    have hcomp : ∀ s, g (ι s) = FreeAbelianGroup.of s := congrFun hg
    have hc1 : h.comp g = AddMonoidHom.id G := by
      obtain ⟨_, _, hu⟩ := hG G ι
      exact (hu (h.comp g) (funext fun s ↦ by simp [h, hcomp s])).trans (hu (.id G) rfl).symm
    have hc2 : g.comp h = AddMonoidHom.id (FreeAbelianGroup S) := by
      obtain ⟨_, _, hu⟩ := freeAbelianGroup_universal S FreeAbelianGroup.of
      exact (hu (g.comp h) (funext fun s ↦ by simp [h, hcomp s])).trans (hu (.id _) rfl).symm
    exact ⟨S, ⟨⟨⟨g, h, DFunLike.congr_fun hc1, DFunLike.congr_fun hc2⟩, g.map_add⟩⟩⟩
  · refine ⟨(FreeAbelianGroup.lift f).comp e.toAddMonoidHom,
      funext fun _ ↦ by simp, fun g' hg' ↦ ?_⟩
    obtain ⟨_, _, hu⟩ := freeAbelianGroup_universal S f
    have hcomp := (hu (g'.comp e.symm.toAddMonoidHom) hg').trans
      (hu (FreeAbelianGroup.lift f) (funext (FreeAbelianGroup.lift_apply_of f))).symm
    exact AddMonoidHom.ext fun x ↦ by simpa using DFunLike.congr_fun hcomp (e x)

/-- The canonical image `Set.range FreeAbelianGroup.of` is a `GroupBasis`. -/
theorem groupBasis_range_of (S : Type u) :
    GroupBasis (Set.range (FreeAbelianGroup.of : S → FreeAbelianGroup S)) := by
  rw [groupBasis_iff_generating_linearIndependent]
  refine ⟨freeAbelianGroup_closure_range_of S, fun c hc ↦ ?_⟩
  ext ⟨x, s₀, hs₀⟩
  have hval := congrArg (FreeAbelianGroup.coeff s₀) hc
  rw [map_zero, Finsupp.sum, map_sum] at hval
  change (c.sum fun y k ↦ FreeAbelianGroup.coeff s₀ (k • (y : FreeAbelianGroup S))) = 0 at hval
  calc c ⟨x, s₀, hs₀⟩
      = c.sum fun y k ↦ FreeAbelianGroup.coeff s₀ (k • (y : FreeAbelianGroup S)) := by
        symm; rw [Finsupp.sum_eq_single ⟨x, s₀, hs₀⟩]
        · simp [← hs₀]
        · rintro ⟨_, s, rfl⟩ _ hne
          have hsne : s ≠ s₀ := fun h ↦ hne (Subtype.ext (h ▸ hs₀))
          rw [map_zsmul, FreeAbelianGroup.coeff_of_of_ne hsne.symm, smul_zero]
        · intro _; simp
    _ = 0 := hval

/-- Kleyn's theorem ("Abelian group is free", additive): `G ≃+ FreeAbelianGroup S` iff `G` admits
a `GroupBasis`. -/
theorem exists_addEquiv_freeAbelianGroup_iff_exists_basis {G : Type u} [AddCommGroup G] :
    (∃ S : Type u, Nonempty (G ≃+ FreeAbelianGroup S)) ↔ ∃ S : Set G, GroupBasis S := by
  constructor
  · rintro ⟨α, ⟨e⟩⟩
    refine ⟨e.symm '' Set.range (FreeAbelianGroup.of : α → _), ?_⟩
    rw [groupBasis_iff_generating_linearIndependent]
    refine ⟨?_, fun c hc ↦ ?_⟩
    · rw [groupGeneratingSet_iff]
      change AddSubgroup.closure (e.symm.toAddMonoidHom '' _) = ⊤
      rw [← AddMonoidHom.map_closure, freeAbelianGroup_closure_range_of, AddSubgroup.map_top]
      exact AddMonoidHom.range_eq_top_of_surjective _ e.symm.surjective
    · let emb : (e.symm '' Set.range (FreeAbelianGroup.of : α → _)) ↪
          Set.range (FreeAbelianGroup.of : α → FreeAbelianGroup α) :=
        ⟨fun y ↦ ⟨e y.1, by obtain ⟨z, hz, hy⟩ := y.2; exact hy ▸ (e.apply_symm_apply z).symm ▸ hz⟩,
          fun _ _ h ↦ Subtype.ext (e.injective (congrArg Subtype.val h))⟩
      have hcoe : ∀ y, (emb y : FreeAbelianGroup α) = e y.1 := fun _ ↦ rfl
      have h0 : (c.embDomain emb).sum (fun z k ↦ k • (z : FreeAbelianGroup α)) = 0 := by
        rw [Finsupp.sum_embDomain]
        have he0 := congrArg e hc; rw [map_zero, Finsupp.sum, map_sum] at he0
        simpa [Finsupp.sum, hcoe, map_zsmul] using he0
      exact Finsupp.embDomain_eq_zero.mp
        (((groupBasis_iff_generating_linearIndependent _).mp (groupBasis_range_of α)).2 _ h0)
  · rintro ⟨S, hbasis⟩
    obtain ⟨hgen, hli⟩ := (groupBasis_iff_generating_linearIndependent S).mp hbasis
    let φ : FreeAbelianGroup S →+ G := FreeAbelianGroup.lift ((↑) : S → G)
    have hφ : ∀ c : S →₀ ℤ, φ (Finsupp.toFreeAbelianGroup c) = c.sum (fun s k ↦ k • (s : G)) :=
      fun c ↦ by induction c using Finsupp.induction with
        | zero => simp
        | single_add s k c _ _ ih =>
          rw [map_add, map_add, Finsupp.toFreeAbelianGroup_single, map_zsmul,
            FreeAbelianGroup.lift_apply_of, ih, Finsupp.sum_add_index' (fun _ ↦ zero_zsmul _)
              (fun _ ↦ add_zsmul _), Finsupp.sum_single_index (zero_zsmul _)]
    have hsurj : Function.Surjective φ := fun g ↦ by
      have hg : g ∈ (AddSubgroup.closure S : Set G) := by
        rw [groupGeneratingSet_iff.mp hgen]; exact AddSubgroup.mem_top g
      obtain ⟨c, rfl⟩ := (addSubgroup_closure_eq_finsupp_sum S).subset hg
      exact ⟨Finsupp.toFreeAbelianGroup c, hφ c⟩
    have hinj : Function.Injective φ := by
      rw [add_injective_iff_ker_eq_bot, AddSubgroup.eq_bot_iff_forall]; intro x hx
      let c := FreeAbelianGroup.toFinsupp x
      have hx_eq : Finsupp.toFreeAbelianGroup c = x := Finsupp.toFreeAbelianGroup_toFinsupp x
      have hc0 : c = 0 := hli c (by rw [← hφ c, hx_eq, AddMonoidHom.mem_ker.mp hx])
      rw [← hx_eq, hc0, map_zero]
    exact ⟨↥S, ⟨(AddEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm⟩⟩

/-- Kleyn's theorem ("Abelian group is free", additive universal-property form). -/
theorem isFreeAbelianGroup_iff_exists_basis {G : Type u} [AddCommGroup G] :
    IsFreeAbelianGroup G ↔ ∃ S : Set G, GroupBasis S :=
  (isFreeAbelianGroup_iff_exists_addEquiv G).trans exists_addEquiv_freeAbelianGroup_iff_exists_basis

/-- Predicate asserting that a multiplicative abelian group `G` is initial in `Ab(S, *)`. -/
def IsFreeMulAbelianGroup (G : Type u) [CommGroup G] : Prop :=
  ∃ (S : Type u) (ι : S → G),
    ∀ (H : Type u) [CommGroup H] (f : S → H), ∃! g : G →* H, g ∘ ι = f

private theorem isFreeMulAbelianGroup_iff_additive (G : Type u) [CommGroup G] :
    IsFreeMulAbelianGroup G ↔ IsFreeAbelianGroup (Additive G) := by
  refine ⟨fun ⟨S, ι, hG⟩ ↦ ⟨S, Additive.ofMul ∘ ι, fun H _ f ↦ ?_⟩,
    fun ⟨S, ι, hG⟩ ↦ ⟨S, Additive.toMul ∘ ι, fun H _ f ↦ ?_⟩⟩
  · obtain ⟨g, hg, hu⟩ := hG (Multiplicative H) (Multiplicative.ofAdd ∘ f)
    refine ⟨g.toAdditiveLeft, funext fun s ↦ congrArg Multiplicative.toAdd (congrFun hg s),
      fun g' hg' ↦ AddMonoidHom.ext fun x ↦ congrArg (fun φ : G →* Multiplicative H ↦ (φ x).toAdd)
        (hu g'.toMultiplicativeRight
          (funext fun s ↦ congrArg Multiplicative.ofAdd (congrFun hg' s)))⟩
  · obtain ⟨g, hg, hu⟩ := hG (Additive H) (Additive.ofMul ∘ f)
    refine ⟨MonoidHom.toAdditive.symm g, funext fun s ↦ congrArg Additive.toMul (congrFun hg s),
      fun g' hg' ↦ MonoidHom.ext fun x ↦ congrArg Additive.toMul (DFunLike.congr_fun
        (hu g'.toAdditive (funext fun s ↦ congrArg Additive.ofMul (congrFun hg' s))) x)⟩

/-- `IsFreeMulAbelianGroup G` iff `G ≃* Multiplicative (FreeAbelianGroup S)` for some `S`. -/
theorem isFreeMulAbelianGroup_iff_exists_mulEquiv (G : Type u) [CommGroup G] :
    IsFreeMulAbelianGroup G ↔
      ∃ S : Type u, Nonempty (G ≃* Multiplicative (FreeAbelianGroup S)) := by
  rw [isFreeMulAbelianGroup_iff_additive, isFreeAbelianGroup_iff_exists_addEquiv]
  exact exists_congr fun _ ↦
    ⟨fun ⟨e⟩ ↦ ⟨AddEquiv.toMultiplicativeRight e⟩, fun ⟨e⟩ ↦ ⟨MulEquiv.toAdditiveLeft e⟩⟩

/-- Kleyn's theorem ("Abelian group is free", multiplicative): `G` is isomorphic to
`Multiplicative (FreeAbelianGroup S)` iff `G` admits a `MulGroupBasis`. -/
theorem exists_mulEquiv_freeAbelianGroup_iff_exists_basis {G : Type u} [CommGroup G] :
    (∃ S : Type u, Nonempty (G ≃* Multiplicative (FreeAbelianGroup S))) ↔
      ∃ S : Set G, MulGroupBasis S := by
  rw [← isFreeMulAbelianGroup_iff_exists_mulEquiv, isFreeMulAbelianGroup_iff_additive,
    isFreeAbelianGroup_iff_exists_basis]
  refine ⟨fun ⟨T, hT⟩ ↦ ⟨Additive.ofMul ⁻¹' T, ?_⟩,
    fun ⟨S, hS⟩ ↦ ⟨Additive.toMul ⁻¹' S, (mulGroupBasis_iff_additive S).mp hS⟩⟩
  rw [mulGroupBasis_iff_additive]; simpa [preimage_preimage] using hT

/-- Kleyn's theorem ("Abelian group is free", multiplicative universal-property form). -/
theorem isFreeMulAbelianGroup_iff_exists_basis {G : Type u} [CommGroup G] :
    IsFreeMulAbelianGroup G ↔ ∃ S : Set G, MulGroupBasis S :=
  (isFreeMulAbelianGroup_iff_exists_mulEquiv G).trans
    exists_mulEquiv_freeAbelianGroup_iff_exists_basis

end Papers.arxiv_2510_15925
