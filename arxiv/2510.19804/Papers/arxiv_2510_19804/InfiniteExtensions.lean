module

/- Source paper attribution (adapted work):
   Adapted from: Boris Alexeev and Dustin G. Mixon, "Forbidden Sidon subsets of perfect
   difference sets, featuring a human-assisted proof", arXiv:2510.19804 (v2, 2026-01-16),
   https://arxiv.org/abs/2510.19804. Copyright (c) 2025-2026 Boris Alexeev and Dustin G. Mixon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2510_19804.Defs

/-!
# Sidon Consistency Checks, Modular Difference Bridges, and Infinite Extensions

Section 1 concrete Sidon checks, perfect-difference-set symmetries and `Finset.IsDifferenceSet`
bridges, `ℕ ↔ ℤ` equivalence for Erdős #707, Erdős–Turán `limsup ≤ 1` bound for Erdős #329, and
Section 2 finite/infinite extension matrix (`arXiv:2510.19804v2`).

## Main declarations

* `Papers.«arxiv-2510.19804».not_isAddSidon_one_two_three_nat`,
  `Papers.«arxiv-2510.19804».not_isAddSidon_one_two_three`,
  `Papers.«arxiv-2510.19804».image_mianChowlaSeq_range_four`,
  `Papers.«arxiv-2510.19804».image_mianChowlaSeq_range_five`,
  `Papers.«arxiv-2510.19804».image_mianChowlaSeq_range_eleven`,
  `Papers.«arxiv-2510.19804».isAddSidon_one_two_four_eight_nat`,
  `Papers.«arxiv-2510.19804».isAddSidon_one_two_four_eight`,
  `Papers.«arxiv-2510.19804».isAddSidon_one_two_four_eight_thirteen_nat`,
  `Papers.«arxiv-2510.19804».isAddSidon_one_two_four_eight_thirteen`: Section 1 Sidon checks and
  Mian–Chowla sequence prefixes.
* `Papers.«arxiv-2510.19804».isPerfectDifferenceSetMod_fig1`: Figure 1 example
  `{1, 2, 5, 15, 17} mod 21` extending `{1, 5, 15}`.
* `Papers.«arxiv-2510.19804».natErdosProblem707_iff_int`: equivalence of `ℕ` and `ℤ` formulations
  of Erdős Problem 707.
* `Papers.«arxiv-2510.19804».ncard_inter_Icc_lt_erdos_turan`,
  `Papers.«arxiv-2510.19804».limsup_sidonDensityRatio_le_one`: Erdős–Turán upper bound `≤ 1`.
* `Papers.«arxiv-2510.19804».exists_isAddPerfectDifferenceSet_superset`,
  `Papers.«arxiv-2510.19804».exists_isPerfectDifferenceSetMod_zero`,
  `Papers.«arxiv-2510.19804».not_isPerfectDifferenceSetMod_of_infinite`,
  `Papers.«arxiv-2510.19804».not_isAddPerfectDifferenceSet_of_image_two_mul_subset`,
  `Papers.«arxiv-2510.19804».exists_infinite_isAddSidon_not_extendable`: Section 2 finite/infinite
  extension table and Cilleruelo–Nathanson counterexample.
-/

namespace Papers.arxiv_2510_19804

public section

open scoped Finset Pointwise

/-- `{1, 2, 3} : Set ℕ` is not an additive Sidon set (`1 + 3 = 2 + 2`). -/
theorem not_isAddSidon_one_two_three_nat : ¬ Set.IsAddSidon ({1, 2, 3} : Set ℕ) := fun h ↦ by
  have := Set.isAddSidon_iff.mp h (by simp : 1 ∈ ({1, 2, 3} : Set ℕ))
    (by simp : 3 ∈ ({1, 2, 3} : Set ℕ)) (by simp : 2 ∈ ({1, 2, 3} : Set ℕ))
    (by simp : 2 ∈ ({1, 2, 3} : Set ℕ)) rfl; omega
/-- `{1, 2, 3} : Set ℤ` is not an additive Sidon set (`1 + 3 = 2 + 2`). -/
theorem not_isAddSidon_one_two_three : ¬ Set.IsAddSidon ({1, 2, 3} : Set ℤ) := fun h ↦ by
  have := Set.isAddSidon_iff.mp h (by simp : (1 : ℤ) ∈ ({1, 2, 3} : Set ℤ))
    (by simp : (3 : ℤ) ∈ ({1, 2, 3} : Set ℤ)) (by simp : (2 : ℤ) ∈ ({1, 2, 3} : Set ℤ))
    (by simp : (2 : ℤ) ∈ ({1, 2, 3} : Set ℤ)) rfl; omega
/-- Pairwise differences on `({1, 2, 3} : Set ℤ).offDiag` are not injective (`2 - 1 = 3 - 2`). -/
theorem not_injOn_sub_offDiag_one_two_three :
    ¬ ({1, 2, 3} : Set ℤ).offDiag.InjOn (fun p ↦ p.1 - p.2) :=
  mt isAddSidon_iff_injOn_sub_offDiag.mpr not_isAddSidon_one_two_three
/-- The first four terms of `Nat.mianChowlaSeq` form `{1, 2, 4, 8}`. -/
theorem image_mianChowlaSeq_range_four :
    (Finset.range 4).image Nat.mianChowlaSeq = {1, 2, 4, 8} := by
  rw [show Finset.range 4 = {0, 1, 2, 3} by decide]; simp [Nat.mianChowlaSeq_zero,
    Nat.mianChowlaSeq_one, Nat.mianChowlaSeq_two, Nat.mianChowlaSeq_three]
/-- The first five terms of `Nat.mianChowlaSeq` form `{1, 2, 4, 8, 13}`. -/
theorem image_mianChowlaSeq_range_five :
    (Finset.range 5).image Nat.mianChowlaSeq = {1, 2, 4, 8, 13} := by
  rw [show Finset.range 5 = {0, 1, 2, 3, 4} by decide]; simp [Nat.mianChowlaSeq_zero,
    Nat.mianChowlaSeq_one, Nat.mianChowlaSeq_two, Nat.mianChowlaSeq_three, Nat.mianChowlaSeq_four]
/-- First eleven terms of `Nat.mianChowlaSeq` form `{1, 2, 4, 8, 13, 21, 31, 45, 66, 81, 97}`. -/
theorem image_mianChowlaSeq_range_eleven :
    (Finset.range 11).image Nat.mianChowlaSeq = {1, 2, 4, 8, 13, 21, 31, 45, 66, 81, 97} := by
  rw [show Finset.range 11 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]
  simp [Nat.mianChowlaSeq_zero, Nat.mianChowlaSeq_one, Nat.mianChowlaSeq_two,
    Nat.mianChowlaSeq_three, Nat.mianChowlaSeq_four, Nat.mianChowlaSeq_five,
    Nat.mianChowlaSeq_six, Nat.mianChowlaSeq_seven, Nat.mianChowlaSeq_eight,
    Nat.mianChowlaSeq_nine, Nat.mianChowlaSeq_ten]
/-- `{1, 2, 4, 8} : Set ℕ` is an additive Sidon set. -/
theorem isAddSidon_one_two_four_eight_nat : Set.IsAddSidon ({1, 2, 4, 8} : Set ℕ) := by
  simpa [image_mianChowlaSeq_range_four] using
    Nat.isPosSidonSeq_mianChowlaSeq.isAddSidon_image_range 4
/-- `{1, 2, 4, 8} : Set ℤ` is an additive Sidon set. -/
theorem isAddSidon_one_two_four_eight : Set.IsAddSidon ({1, 2, 4, 8} : Set ℤ) := by
  simpa [Set.image_insert_eq] using isAddSidon_image_natCast.mpr isAddSidon_one_two_four_eight_nat
/-- `{1, 2, 4, 8, 13} : Set ℕ` is an additive Sidon set. -/
theorem isAddSidon_one_two_four_eight_thirteen_nat :
    Set.IsAddSidon ({1, 2, 4, 8, 13} : Set ℕ) := by
  simpa [image_mianChowlaSeq_range_five] using
    Nat.isPosSidonSeq_mianChowlaSeq.isAddSidon_image_range 5
/-- `{1, 2, 4, 8, 13} : Set ℤ` is an additive Sidon set. -/
theorem isAddSidon_one_two_four_eight_thirteen : Set.IsAddSidon ({1, 2, 4, 8, 13} : Set ℤ) := by
  simpa [Set.image_insert_eq] using
    isAddSidon_image_natCast.mpr isAddSidon_one_two_four_eight_thirteen_nat

private lemma isAddPerfectDifferenceSet_image_of_sub_equiv {G H : Type*}
    [AddCommGroup G] [AddCommGroup H] {f : G → H} (hf : Function.Injective f) (φ : G ≃+ H)
    (hsub : ∀ x y, f x - f y = φ (x - y)) {B : Set G} (hB : IsAddPerfectDifferenceSet B) :
    IsAddPerfectDifferenceSet (f '' B) := by
  refine ⟨fun ⟨_, _⟩ hxy ↦ sub_ne_zero.mpr hxy.2.2, ?_, ?_⟩
  · rintro ⟨_, _⟩ ⟨⟨a₁, ha₁, rfl⟩, ⟨b₁, hb₁, rfl⟩, hne₁⟩
      ⟨_, _⟩ ⟨⟨a₂, ha₂, rfl⟩, ⟨b₂, hb₂, rfl⟩, hne₂⟩ heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hB.injOn ⟨ha₁, hb₁, fun h ↦ hne₁ (congrArg f h)⟩
      ⟨ha₂, hb₂, fun h ↦ hne₂ (congrArg f h)⟩
      (φ.injective (by dsimp only at heq; rw [← hsub, ← hsub]; exact heq))); rfl
  · intro d hd; obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, hdab⟩ := hB.surjOn (by simpa using hd : φ.symm d ≠ 0)
    exact ⟨(f a, f b), ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, fun h ↦ hab (hf h)⟩,
      by dsimp only at hdab ⊢; rw [hsub, hdab, φ.apply_symm_apply]⟩
/-- Additive perfect difference sets are invariant under additive translation `c +ᵥ B`. -/
theorem IsAddPerfectDifferenceSet.vadd_set {G : Type*} [AddCommGroup G] {B : Set G}
    (hB : IsAddPerfectDifferenceSet B) (c : G) : IsAddPerfectDifferenceSet (c +ᵥ B) :=
  isAddPerfectDifferenceSet_image_of_sub_equiv (add_right_injective c) (AddEquiv.refl G)
    (fun x y ↦ by simp [add_sub_add_left_eq_sub]) hB
/-- Translate `c +ᵥ B` is an additive perfect difference set iff `B` is. -/
theorem isAddPerfectDifferenceSet_vadd_set {G : Type*} [AddCommGroup G] {B : Set G} {c : G} :
    IsAddPerfectDifferenceSet (c +ᵥ B) ↔ IsAddPerfectDifferenceSet B :=
  ⟨fun h ↦ by simpa using h.vadd_set (-c), (·.vadd_set c)⟩
/-- Left translation `(c + ·) '' B` preserves and reflects `IsAddPerfectDifferenceSet`. -/
theorem isAddPerfectDifferenceSet_image_add_left {G : Type*} [AddCommGroup G] {B : Set G} (c : G) :
    IsAddPerfectDifferenceSet ((c + ·) '' B) ↔ IsAddPerfectDifferenceSet B :=
  isAddPerfectDifferenceSet_vadd_set
/-- Right translation `(· + c) '' B` preserves and reflects `IsAddPerfectDifferenceSet`. -/
theorem isAddPerfectDifferenceSet_image_add_right {G : Type*} [AddCommGroup G] {B : Set G}
    (c : G) : IsAddPerfectDifferenceSet ((· + c) '' B) ↔ IsAddPerfectDifferenceSet B := by
  rw [show ((· + c) '' B) = ((c + ·) '' B) by ext; simp [add_comm]]
  exact isAddPerfectDifferenceSet_vadd_set
/-- Transporting `B` across `e : G ≃+ H` preserves and reflects `IsAddPerfectDifferenceSet`. -/
theorem addEquiv_isAddPerfectDifferenceSet_image {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) {B : Set G} :
    IsAddPerfectDifferenceSet (e '' B) ↔ IsAddPerfectDifferenceSet B :=
  ⟨fun h ↦ by
      have h' := isAddPerfectDifferenceSet_image_of_sub_equiv e.symm.injective e.symm
        (fun x y ↦ (map_sub e.symm x y).symm) h
      rwa [← Set.image_comp, e.symm_comp_self, Set.image_id] at h',
    isAddPerfectDifferenceSet_image_of_sub_equiv e.injective e (fun x y ↦ (map_sub e x y).symm)⟩
/-- Additive perfect difference sets are invariant under pointwise negation `-B`. -/
theorem IsAddPerfectDifferenceSet.neg {G : Type*} [AddCommGroup G] {B : Set G}
    (hB : IsAddPerfectDifferenceSet B) : IsAddPerfectDifferenceSet (-B) := by
  rw [show (-B) = (AddEquiv.neg G) '' B by ext; simp]
  exact (addEquiv_isAddPerfectDifferenceSet_image (AddEquiv.neg G)).mpr hB
/-- Pointwise negation `-B` is an additive perfect difference set iff `B` is. -/
theorem isAddPerfectDifferenceSet_neg {G : Type*} [AddCommGroup G] {B : Set G} :
    IsAddPerfectDifferenceSet (-B) ↔ IsAddPerfectDifferenceSet B :=
  ⟨fun h ↦ by simpa using h.neg, (·.neg)⟩
/-- In an infinite additive commutative group, every additive perfect difference set is infinite. -/
theorem IsAddPerfectDifferenceSet.infinite {G : Type*} [AddCommGroup G] [Infinite G] {B : Set G}
    (hB : IsAddPerfectDifferenceSet B) : B.Infinite := fun hfin ↦
  Set.infinite_univ ((show (Set.univ : Set G) = insert (0 : G) {d : G | d ≠ 0} by ext; simp [em]) ▸
    (hB.image_eq ▸ ((hfin.prod hfin).subset (fun (p : G × G) (hp : p ∈ B.offDiag) ↦
      ⟨hp.1, hp.2.1⟩)).image _).insert 0)
/-- Coercing `D : Finset G` yields `IsAddPerfectDifferenceSet` iff `D.IsDifferenceSet`. -/
theorem finset_isAddPerfectDifferenceSet_coe_iff {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {D : Finset G} :
    IsAddPerfectDifferenceSet (D : Set G) ↔ D.IsDifferenceSet (Fintype.card G) #D 1 := by
  rw [isAddPerfectDifferenceSet_iff, Finset.isDifferenceSet_iff]
  refine ⟨fun h ↦ ⟨rfl, rfl, fun d hd ↦ ?_⟩,
    fun ⟨_, _, h⟩ ↦ ⟨fun ⟨_, _⟩ hxy ↦ sub_ne_zero.mpr hxy.2.2, ?_, ?_⟩⟩
  · obtain ⟨⟨a, b⟩, hab, hsub⟩ := h.surjOn hd; dsimp only at hsub; subst hsub
    refine Finset.card_eq_one.mpr ⟨(a, b), ?_⟩; ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton]
    exact ⟨fun ⟨⟨hx, hy⟩, hxy⟩ ↦ h.injOn ⟨hx, hy, fun (h0 : x =
      y) ↦ hd (by simp [← hxy, h0])⟩ hab hxy,
      fun hEq ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact ⟨⟨hab.1, hab.2.1⟩, rfl⟩⟩
  · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    exact Finset.card_le_one.mp (h (x₁ - y₁) (sub_ne_zero.mpr h₁.2.2)).le
      (x₁, y₁) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₁.1, h₁.2.1⟩, rfl⟩)
      (x₂, y₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₂.1, h₂.2.1⟩, heq.symm⟩)
  · intro d hd; obtain ⟨⟨x, y⟩, hmem⟩ := Finset.card_eq_one.mp (h d hd)
    have hxy : (x, y) ∈ (D ×ˢ D).filter fun p ↦ p.1 - p.2 = d := hmem ▸ Finset.mem_singleton_self _
    rw [Finset.mem_filter, Finset.mem_product] at hxy
    exact ⟨(x, y), ⟨hxy.1.1, hxy.1.2, fun h0 ↦ hd (by rw [← hxy.2, h0, sub_self])⟩, hxy.2⟩

/-- Modular perfect difference set characterization via injectivity and `ZMod v` image. -/
theorem isPerfectDifferenceSetMod_iff_injOn_and_image {B : Set ℤ} {v : ℕ} :
    IsPerfectDifferenceSetMod B v ↔
      B.InjOn (Int.cast : ℤ → ZMod v) ∧
        IsAddPerfectDifferenceSet ((Int.cast : ℤ → ZMod v) '' B) := by
  refine ⟨fun hB ↦ ⟨hB.injOn_intCast, fun ⟨_, _⟩ hxy ↦ sub_ne_zero.mpr hxy.2.2, ?_, ?_⟩,
    fun ⟨hinj, himg⟩ ↦ ⟨fun ⟨a, b⟩ ⟨ha, hb, hab⟩ ↦ sub_ne_zero.mpr fun h ↦ hab (hinj ha hb h),
      ?_, ?_⟩⟩
  · rintro ⟨_, _⟩ ⟨⟨a₁, ha₁, rfl⟩, ⟨b₁, hb₁, rfl⟩, hne₁⟩
      ⟨_, _⟩ ⟨⟨a₂, ha₂, rfl⟩, ⟨b₂, hb₂, rfl⟩, hne₂⟩ heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hB.injOn ⟨ha₁, hb₁, fun h ↦ hne₁ (congrArg Int.cast h)⟩
      ⟨ha₂, hb₂, fun h ↦ hne₂ (congrArg Int.cast h)⟩ heq); rfl
  · intro d hd; obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, hsub⟩ := hB.surjOn hd
    exact ⟨(a, b), ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, fun h ↦ hab (hB.injOn_intCast ha hb h)⟩, hsub⟩
  · rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁, hab₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂, hab₂⟩ heq
    obtain ⟨hc₁, hc₂⟩ := Prod.mk.inj (himg.injOn ⟨⟨a₁, ha₁, rfl⟩, ⟨b₁, hb₁, rfl⟩,
      fun h ↦ hab₁ (hinj ha₁ hb₁ h)⟩ ⟨⟨a₂, ha₂, rfl⟩, ⟨b₂, hb₂, rfl⟩,
        fun h ↦ hab₂ (hinj ha₂ hb₂ h)⟩ heq)
    exact Prod.ext (hinj ha₁ ha₂ hc₁) (hinj hb₁ hb₂ hc₂)
  · intro d hd; obtain ⟨⟨_, _⟩, ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hxy⟩, hsub⟩ := himg.surjOn hd
    exact ⟨(a, b), ⟨ha, hb, fun h ↦ hxy (congrArg Int.cast h)⟩, hsub⟩
private lemma isPerfectDifferenceSetMod_image_of_equiv {v : ℕ} (f : ℤ ≃ ℤ) (φ : ZMod v ≃ ZMod v)
    (ψ : ZMod v ≃+ ZMod v) (hsub : ∀ x y, φ x - φ y = ψ (x - y))
    (hcast : ∀ z : ℤ, ((f z : ℤ) : ZMod v) = φ (z : ZMod v)) {B : Set ℤ} :
    IsPerfectDifferenceSetMod (f '' B) v ↔ IsPerfectDifferenceSetMod B v := by
  have himg : ((Int.cast : ℤ → ZMod v) '' (f '' B)) = φ '' ((Int.cast : ℤ → ZMod v) '' B) := by
    ext x; simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨(b : ZMod v), ⟨b, hb, rfl⟩, (hcast b).symm⟩,
      by rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨f b, ⟨b, hb, rfl⟩, hcast b⟩⟩
  rw [isPerfectDifferenceSetMod_iff_injOn_and_image, isPerfectDifferenceSetMod_iff_injOn_and_image,
    himg]
  refine and_congr ?_ ⟨fun h ↦ ?_, isAddPerfectDifferenceSet_image_of_sub_equiv φ.injective ψ hsub⟩
  · exact ⟨fun h a ha b hb hab ↦ f.injective (h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ (by rw [hcast, hcast,
    hab])),
      by rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab; rw [hcast, hcast] at hab
         exact congrArg f (h ha hb (φ.injective hab))⟩
  · have h' := isAddPerfectDifferenceSet_image_of_sub_equiv φ.symm.injective ψ.symm (fun x y ↦ by
      apply ψ.injective; rw [ψ.apply_symm_apply, ← hsub, φ.apply_symm_apply, φ.apply_symm_apply]) h
    rwa [← Set.image_comp, φ.symm_comp_self, Set.image_id] at h'
/-- At modulus `v = 0`, `IsPerfectDifferenceSetMod B 0` is `IsAddPerfectDifferenceSet B`. -/
theorem isPerfectDifferenceSetMod_zero_iff {B : Set ℤ} :
    IsPerfectDifferenceSetMod B 0 ↔ IsAddPerfectDifferenceSet B := by
  let e : ℤ ≃+ ZMod 0 :=
    { toFun := Int.cast
      invFun := ZMod.cast
      left_inv := (fun _ ↦ by simp)
      right_inv := (fun _ ↦ by simp)
      map_add' := Int.cast_add }
  rw [isPerfectDifferenceSetMod_iff_injOn_and_image, show (Int.cast : ℤ → ZMod 0) = e from rfl,
    and_iff_right e.injective.injOn]; exact addEquiv_isAddPerfectDifferenceSet_image e
/-- Translation `c +ᵥ B` preserves and reflects `IsPerfectDifferenceSetMod` modulo `v`. -/
theorem isPerfectDifferenceSetMod_vadd_set {B : Set ℤ} {v : ℕ} {c : ℤ} :
    IsPerfectDifferenceSetMod (c +ᵥ B) v ↔ IsPerfectDifferenceSetMod B v :=
  isPerfectDifferenceSetMod_image_of_equiv (Equiv.addLeft c) (Equiv.addLeft (c : ZMod v))
    (AddEquiv.refl _) (fun x y ↦ by simp [add_sub_add_left_eq_sub]) (fun z ↦ by simp [Int.cast_add])
/-- Left translation `(c + ·) '' B` preserves and reflects `IsPerfectDifferenceSetMod`. -/
theorem isPerfectDifferenceSetMod_image_add_left {B : Set ℤ} {v : ℕ} (c : ℤ) :
    IsPerfectDifferenceSetMod ((c + ·) '' B) v ↔ IsPerfectDifferenceSetMod B v :=
  isPerfectDifferenceSetMod_vadd_set
/-- Right translation `(· + c) '' B` preserves and reflects `IsPerfectDifferenceSetMod`. -/
theorem isPerfectDifferenceSetMod_image_add_right {B : Set ℤ} {v : ℕ} (c : ℤ) :
    IsPerfectDifferenceSetMod ((· + c) '' B) v ↔ IsPerfectDifferenceSetMod B v := by
  rw [show ((· + c) '' B) =
    ((c + ·) '' B) by ext; simp [add_comm]]; exact isPerfectDifferenceSetMod_vadd_set
/-- Pointwise negation `-B` preserves and reflects `IsPerfectDifferenceSetMod`. -/
theorem isPerfectDifferenceSetMod_neg {B : Set ℤ} {v : ℕ} :
    IsPerfectDifferenceSetMod (-B) v ↔ IsPerfectDifferenceSetMod B v := by
  rw [show (-B) = ((Equiv.neg ℤ) '' B) by ext; simp]
  exact isPerfectDifferenceSetMod_image_of_equiv (Equiv.neg ℤ) (Equiv.neg (ZMod v))
    (AddEquiv.neg (ZMod v)) (fun x y ↦ (map_sub (AddEquiv.neg (ZMod v)) x y).symm) (fun z ↦ by simp)
/-- For `[NeZero v]`, `IsPerfectDifferenceSetMod B v` projects to a `ZMod v` difference set. -/
theorem IsPerfectDifferenceSetMod.exists_finset_isDifferenceSet {B : Set ℤ} {v : ℕ} [NeZero v]
    (hB : IsPerfectDifferenceSetMod B v) :
    ∃ D : Finset (ZMod v), (D : Set (ZMod v)) = (Int.cast : ℤ → ZMod v) '' B ∧
      #D = B.ncard ∧ D.IsDifferenceSet v #D 1 := by
  classical
  have hfin : B.Finite := hB.finite (NeZero.pos v)
  let D : Finset (ZMod v) := hfin.toFinset.image (Int.cast : ℤ → ZMod v)
  have hD_coe : (D : Set (ZMod v)) = (Int.cast : ℤ → ZMod v) '' B := by simp [D]
  have hD_ds : D.IsDifferenceSet v #D 1 := by
    have h1 := finset_isAddPerfectDifferenceSet_coe_iff.mp
      (hD_coe ▸ (isPerfectDifferenceSetMod_iff_injOn_and_image.mp hB).2); rwa [ZMod.card v] at h1
  exact ⟨D, hD_coe, (Finset.card_image_of_injOn (by simpa using hB.injOn_intCast)).trans
    (Set.ncard_eq_toFinset_card B hfin).symm, hD_ds⟩
/-- Lifting a `(v, k, 1)`-difference set `D : Finset (ZMod v)` via `x ↦ (x.val : ℤ)`. -/
theorem isDifferenceSet_isPerfectDifferenceSetMod_image_val {v k : ℕ} [NeZero v]
    {D : Finset (ZMod v)} (hD : D.IsDifferenceSet v k 1) :
    IsPerfectDifferenceSetMod ((fun x : ZMod v ↦ (x.val : ℤ)) '' (D : Set (ZMod v))) v ∧
      ((fun x : ZMod v ↦ (x.val : ℤ)) '' (D : Set (ZMod v))).ncard = k := by
  let f : ZMod v → ℤ := fun x ↦ (x.val : ℤ)
  have hf_left : ∀ x : ZMod v, (f x : ZMod v) = x := fun x ↦ by simp [f]
  have himg : (Int.cast : ℤ → ZMod v) '' (f '' (D : Set (ZMod v))) = (D : Set (ZMod v)) := by
    rw [← Set.image_comp, show ((Int.cast : ℤ → ZMod v) ∘ f) = id from funext hf_left, Set.image_id]
  have hinj : (f '' (D : Set (ZMod v))).InjOn (Int.cast : ℤ → ZMod v) := by
    rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hxy; rw [hf_left, hf_left] at hxy; rw [hxy]
  have hpds : IsAddPerfectDifferenceSet (D : Set (ZMod v)) := by
    rw [finset_isAddPerfectDifferenceSet_coe_iff, ZMod.card v, hD.card]; exact hD
  refine ⟨isPerfectDifferenceSetMod_iff_injOn_and_image.mpr ⟨hinj, himg.symm ▸ hpds⟩, ?_⟩
  rw [Set.ncard_image_of_injective _ fun x y hxy ↦ by
    have h := congrArg (Int.cast : ℤ → ZMod v) hxy; rwa [hf_left, hf_left] at h,
    Set.ncard_coe_finset, hD.card]
/-- Counting identity: `v = q ^ 2 + q + 1` and `B.ncard = q + 1` for `0 < v`, `B.Nonempty`. -/
theorem IsPerfectDifferenceSetMod.exists_eq_sq_add_add_one {B : Set ℤ} {v : ℕ}
    (hv : 0 < v) (hBne : B.Nonempty) (hB : IsPerfectDifferenceSetMod B v) :
    ∃ q : ℕ, v = q ^ 2 + q + 1 ∧ B.ncard = q + 1 := by
  have : NeZero v := ⟨hv.ne'⟩; have hpos : 0 < B.ncard := (Set.ncard_pos (hB.finite hv)).mpr hBne
  obtain ⟨D, _, hDcard, hD⟩ := hB.exists_finset_isDifferenceSet
  let q : ℕ := B.ncard - 1; have hncard : B.ncard = q + 1 := by omega
  have hmul := hD.mul_sub_one_eq; rw [hDcard, hncard] at hmul
  have hsq : q ^ 2 = q * q := sq q
  have hprod : (q + 1) * (q + 1 - 1) = q * q + q := by rw [Nat.add_sub_cancel]; ring
  exact ⟨q, by omega, hncard⟩
/-- For `1 < v`, every `B : Set ℤ` with `IsPerfectDifferenceSetMod B v` has `2 ≤ B.ncard`. -/
theorem IsPerfectDifferenceSetMod.two_le_ncard_of_one_lt {B : Set ℤ} {v : ℕ}
    (hv : 1 < v) (hB : IsPerfectDifferenceSetMod B v) : 2 ≤ B.ncard := by
  have hv0 : 0 < v := by omega
  have : Fact (1 < v) := ⟨hv⟩
  obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, _⟩ := hB.surjOn (one_ne_zero : (1 : ZMod v) ≠ 0)
  exact (Set.ncard_pair hab).symm.trans_le
    (Set.ncard_le_ncard (by rintro x (rfl | rfl) <;> assumption) (hB.finite hv0))
/-- Figure 1: `{1, 2, 5, 15, 17}` is a perfect difference set mod `21` extending `{1, 5, 15}`. -/
theorem isPerfectDifferenceSetMod_fig1 :
    IsPerfectDifferenceSetMod ({1, 2, 5, 15, 17} : Set ℤ) 21 ∧
      Set.IsAddSidon ({1, 5, 15} : Set ℤ) ∧ ({1, 5, 15} : Set ℤ) ⊆ {1, 2, 5, 15, 17} := by
  let D : Finset (ZMod 21) := {1, 2, 5, 15, 17}
  have hD : D.IsDifferenceSet 21 5 1 := by rw [Finset.isDifferenceSet_iff, ZMod.card 21]; decide
  have hlift := (isDifferenceSet_isPerfectDifferenceSetMod_image_val hD).1
  rw [show ((fun x : ZMod 21 ↦ (x.val : ℤ)) '' (D : Set (ZMod 21))) =
      ({1, 2, 5, 15, 17} : Set ℤ) by simp [D]; rfl] at hlift
  have hsub : ({1, 5, 15} : Set ℤ) ⊆ {1, 2, 5, 15, 17} := fun x hx ↦ by
    rcases hx with rfl | rfl | rfl <;> simp
  exact ⟨hlift, hlift.isAddSidon.mono hsub, hsub⟩

/-- Equivalence between `NatErdosProblem707` and `ErdosProblem707` via translation invariance. -/
theorem natErdosProblem707_iff_int : NatErdosProblem707 ↔ ErdosProblem707 := by
  refine ⟨fun hNat A hAfin hAsid ↦ ?_, fun hInt A hAfin hAsid ↦ ?_⟩
  · let M : ℤ := ↑((hAfin.toFinset.image Int.natAbs).sup id); let A' : Set ℤ := (M + ·) '' A
    have hA'_nonneg : ∀ z ∈ A', 0 ≤ z := by
      rintro _ ⟨a, ha, rfl⟩
      have : (a.natAbs : ℤ) ≤ M := Int.ofNat_le.mpr <| Finset.le_sup (f := id)
        (Finset.mem_image_of_mem Int.natAbs ((Set.Finite.mem_toFinset hAfin).mpr ha))
      dsimp only; omega
    let ANat : Set ℕ := (Nat.cast : ℕ → ℤ) ⁻¹' A'
    have hcast : (Nat.cast : ℕ → ℤ) '' ANat = A' := by
      ext z; simp only [Set.mem_image, Set.mem_preimage, ANat]
      exact ⟨by rintro ⟨n, hn, rfl⟩; exact hn, fun hz ↦ ⟨z.toNat,
        by rwa [Int.toNat_of_nonneg (hA'_nonneg z hz)], Int.toNat_of_nonneg (hA'_nonneg z hz)⟩⟩
    obtain ⟨B', v, hv, hsub', hB'⟩ := hNat ANat
      (Set.Finite.of_injOn (Set.mapsTo_image _ _) Nat.cast_injective.injOn
        (show ((Nat.cast : ℕ → ℤ) '' ANat).Finite from hcast ▸ hAfin.image _))
      (isAddSidon_image_natCast.mp (hcast.symm ▸ hAsid.vadd_set M))
    rw [hcast] at hsub'
    exact ⟨(-M + ·) '' B', v, Nat.pos_of_ne_zero hv,
      fun a ha ↦ ⟨M + a, hsub' ⟨a, ha, rfl⟩, neg_add_cancel_left M a⟩,
      (isPerfectDifferenceSetMod_image_add_left (-M)).mpr hB'⟩
  · obtain ⟨B, v, hv, hsub, hB⟩ := hInt _ (hAfin.image _) (isAddSidon_image_natCast.mpr hAsid)
    exact ⟨B, v, hv.ne', hsub, hB⟩
/-- Erdős–Turán finite-interval bound on `{1, ..., n}` for additive Sidon sets `A : Set ℕ`. -/
theorem ncard_inter_Icc_lt_erdos_turan {A : Set ℕ} (hA : Set.IsAddSidon A) {n : ℕ} (hn : 1 ≤ n) :
    ((A ∩ Set.Icc 1 n).ncard : ℝ) < Real.sqrt n + (n : ℝ) ^ (1 / 4 : ℝ) + 1 := by
  classical
  let F : Finset ℕ := (Finset.Icc 1 n).filter (· ∈ A); let F' : Finset ℕ := F.image (· - 1)
  have hF_coe : (F : Set ℕ) = A ∩ Set.Icc 1 n := by
    ext x; simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_inter_iff,
      Set.mem_Icc]; tauto
  have hF_inj : (F : Set ℕ).InjOn (· - 1) := fun x hx y hy hxy ↦ by
    dsimp only at hxy; rw [hF_coe] at hx hy; have := hx.2.1; have := hy.2.1; omega
  have hsub : F' ⊆ Finset.range n := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simp only [F, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega
  have hsid : Set.IsAddSidon (F' : Set ℕ) := by
    rw [Set.isAddSidon_iff]; intro a' ha' b' hb' c' hc' d' hd' hsum
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha') with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb') with ⟨b, hb, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hc') with ⟨c, hc, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hd') with ⟨d, hd, rfl⟩
    simp only [F, Finset.mem_filter, Finset.mem_Icc] at ha hb hc hd
    rcases Set.isAddSidon_iff.mp hA ha.2 hb.2 hc.2 hd.2 (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  rw [← hF_coe, Set.ncard_coe_finset, ← Finset.card_image_of_injOn hF_inj]
  exact Finset.card_lt_sqrt_add_rpow_quarter_add_one hn hsub hsid
private lemma rpow_quarter_sq (n : ℕ) : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt n := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
/-- Boundedness guard for `ErdosProblem329`. -/
theorem isBoundedUnder_sidonDensityRatio {A : Set ℕ} (hA : Set.IsAddSidon A) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ ((A ∩ Set.Icc 1 n).ncard : ℝ) / Real.sqrt n) := by
  refine ⟨3, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩; dsimp only [Set.mem_ofPred_eq]
  have hlt := ncard_inter_Icc_lt_erdos_turan hA hn
  let u : ℝ := (n : ℝ) ^ (1 / 4 : ℝ); have hu2 : u ^ 2 = Real.sqrt n := rpow_quarter_sq n
  have hu1 : 1 ≤ u := Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  rw [div_le_iff₀ (by rw [← hu2]; positivity)]; nlinarith
/-- Coboundedness guard for `ErdosProblem329`. -/
theorem isCoboundedUnder_sidonDensityRatio (A : Set ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun n : ℕ ↦ ((A ∩ Set.Icc 1 n).ncard : ℝ) / Real.sqrt n) := by
  refine ⟨0, fun x hx ↦ ?_⟩; obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hx
  exact (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans (hN N le_rfl)
/-- Erdős–Turán asymptotic upper bound `limsup_{n → ∞} |A ∩ {1, ..., n}| / √n ≤ 1`. -/
theorem limsup_sidonDensityRatio_le_one {A : Set ℕ} (hA : Set.IsAddSidon A) :
    Filter.limsup (fun n : ℕ ↦ ((A ∩ Set.Icc 1 n).ncard : ℝ) / Real.sqrt n) Filter.atTop ≤ 1 := by
  refine le_of_forall_pos_le_add fun ε hε ↦
    Filter.limsup_le_of_le (isCoboundedUnder_sidonDensityRatio A)
      (Filter.eventually_atTop.mpr ⟨max 1 ⌈(2 / ε) ^ 4⌉₊, fun n hn ↦ ?_⟩)
  have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn; have hlt := ncard_inter_Icc_lt_erdos_turan hA hn1
  let u : ℝ := (n : ℝ) ^ (1 / 4 : ℝ); have hu2 : u ^ 2 = Real.sqrt n := rpow_quarter_sq n
  have hu1 : 1 ≤ u := Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
  have hu4 : u ^ 4 = (n : ℝ) := by
    rw [← Real.rpow_natCast u 4, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  have hpow4 : (2 / ε) ^ 4 ≤ u ^ 4 :=
    hu4 ▸ (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hn)
  have hu_ge : 2 / ε ≤ u := by
    by_contra! hlt_u; linarith [pow_lt_pow_left₀ hlt_u (by linarith) (by decide : 4 ≠ 0)]
  have h2_le : 2 ≤ ε * u := by linarith [(div_le_iff₀ hε).mp hu_ge]
  rw [div_le_iff₀ (by rw [← hu2]; positivity), ← hu2]; nlinarith

private def extendDiffStep (S : Finset ℤ) (d : ℤ) : Finset ℤ :=
  if ∃ a ∈ S, ∃ b ∈ S, a - b = d then S
  else let x : ℤ := 3 * ↑((S.image Int.natAbs).sup id) + 2 * d + 1; insert x (insert (x + d) S)
private lemma subset_extendDiffStep (S : Finset ℤ) (d : ℤ) : S ⊆ extendDiffStep S d := by
  rw [extendDiffStep]; split_ifs; · exact Finset.Subset.refl S
  exact (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
private lemma exists_sub_eq_extendDiffStep (S : Finset ℤ) (d : ℤ) :
    ∃ a ∈ extendDiffStep S d, ∃ b ∈ extendDiffStep S d, a - b = d := by
  rw [extendDiffStep]; split_ifs with h; · exact h
  let x : ℤ := 3 * ↑((S.image Int.natAbs).sup id) + 2 * d + 1
  exact ⟨x + d, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
    x, Finset.mem_insert_self _ _, by omega⟩
private lemma isAddSidon_extendDiffStep {S : Finset ℤ} {d : ℤ}
    (hS : Set.IsAddSidon (S : Set ℤ)) (hd : 0 < d) :
    Set.IsAddSidon (extendDiffStep S d : Set ℤ) := by
  rw [extendDiffStep]; split_ifs with hex; · exact hS
  set M : ℤ := ↑((S.image Int.natAbs).sup id); set x : ℤ := 3 * M + 2 * d + 1
  have hM0 : 0 ≤ M := Nat.cast_nonneg _; let T : Set ℤ := {x, x + d}
  rw [show ((insert x (insert (x + d) S) : Finset ℤ) : Set ℤ) = T ∪ (S : Set ℤ) by
    ext; simp [T, or_assoc], Set.isAddSidon_iff]
  have hmixed : ∀ t₁ ∈ T, ∀ s₁ ∈ (S : Set ℤ), ∀ t₂ ∈ T, ∀ s₂ ∈ (S : Set ℤ),
      t₁ + s₁ = t₂ + s₂ → t₁ = t₂ ∧ s₁ = s₂ := by
    rintro t₁ (rfl | rfl) s₁ hs₁ t₂ (rfl | rfl) s₂ hs₂ hsum
    · exact ⟨rfl, by omega⟩
    · exact (hex ⟨s₁, Finset.mem_coe.mp hs₁, s₂, Finset.mem_coe.mp hs₂, by omega⟩).elim
    · exact (hex ⟨s₂, Finset.mem_coe.mp hs₂, s₁, Finset.mem_coe.mp hs₁, by omega⟩).elim
    · exact ⟨rfl, by omega⟩
  have hzone : ∀ u ∈ T ∪ (S : Set ℤ),
      (u ∈ T ∧ 3 * M + 2 * d + 1 ≤ u ∧ u ≤ 3 * M + 3 * d + 1) ∨
      (u ∈ (S : Set ℤ) ∧ -M ≤ u ∧ u ≤ M) := by
    rintro u ((rfl | rfl) | huS)
    · exact Or.inl ⟨Or.inl rfl, by omega, by omega⟩
    · exact Or.inl ⟨Or.inr rfl, by omega, by omega⟩
    · have : (u.natAbs : ℤ) ≤ M := Int.ofNat_le.mpr <|
        Finset.le_sup (f := id) (Finset.mem_image_of_mem Int.natAbs (Finset.mem_coe.mp huS))
      exact Or.inr ⟨huS, by omega, by omega⟩
  intro a ha b hb c hc w hw hsum
  rcases hzone a ha with ⟨haT, _, _⟩ | ⟨haS, _, _⟩ <;>
    rcases hzone b hb with ⟨hbT, _, _⟩ | ⟨hbS, _, _⟩ <;>
    rcases hzone c hc with ⟨hcT, _, _⟩ | ⟨hcS, _, _⟩ <;>
    rcases hzone w hw with ⟨hwT, _, _⟩ | ⟨hwS, _, _⟩
  all_goals try omega
  · rcases haT with rfl | rfl <;> rcases hbT with rfl | rfl <;>
      rcases hcT with rfl | rfl <;> rcases hwT with rfl | rfl <;> omega
  · exact Or.inl (hmixed a haT b hbS c hcT w hwS hsum)
  · obtain ⟨rfl, rfl⟩ := hmixed a haT b hbS w hwT c hcS (by omega); exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := hmixed b hbT a haS c hcT w hwS (by omega); exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := hmixed b hbT a haS w hwT c hcS (by omega); exact Or.inl ⟨rfl, rfl⟩
  · exact Set.isAddSidon_iff.mp hS haS hbS hcS hwS hsum
private def extendDiffChain (S₀ : Finset ℤ) : ℕ → Finset ℤ
  | 0 => S₀
  | n + 1 => extendDiffStep (extendDiffChain S₀ n) (n + 1 : ℤ)
private lemma monotone_extendDiffChain (S₀ : Finset ℤ) : Monotone (extendDiffChain S₀) :=
  monotone_nat_of_le_succ fun n ↦ subset_extendDiffStep (extendDiffChain S₀ n) (n + 1 : ℤ)
private lemma isAddSidon_extendDiffChain {S₀ : Finset ℤ} (hS₀ : Set.IsAddSidon (S₀ : Set ℤ)) :
    ∀ n : ℕ, Set.IsAddSidon (extendDiffChain S₀ n : Set ℤ)
  | 0 => hS₀
  | n + 1 => isAddSidon_extendDiffStep (isAddSidon_extendDiffChain hS₀ n) (by positivity)
/-- Every finite additive Sidon subset `A : Set ℤ` extends to an additive perfect difference set. -/
theorem exists_isAddPerfectDifferenceSet_superset {A : Set ℤ} (hfin : A.Finite)
    (hsid : Set.IsAddSidon A) : ∃ B : Set ℤ, A ⊆ B ∧ IsAddPerfectDifferenceSet B := by
  let S₀ : Finset ℤ := hfin.toFinset; have hS₀_coe : (S₀ : Set ℤ) = A := hfin.coe_toFinset
  let B : Set ℤ := ⋃ n : ℕ, (extendDiffChain S₀ n : Set ℤ)
  have hB_sid : Set.IsAddSidon B := by
    rw [Set.isAddSidon_iff]; intro a ha b hb c hc d hd hsum
    rcases Set.mem_iUnion.mp ha with ⟨n₁, hn₁⟩; rcases Set.mem_iUnion.mp hb with ⟨n₂, hn₂⟩
    rcases Set.mem_iUnion.mp hc with ⟨n₃, hn₃⟩; rcases Set.mem_iUnion.mp hd with ⟨n₄, hn₄⟩
    let N : ℕ := max (max n₁ n₂) (max n₃ n₄); have hmono := monotone_extendDiffChain S₀
    exact Set.isAddSidon_iff.mp (isAddSidon_extendDiffChain (hS₀_coe.symm ▸ hsid) N)
      (Finset.coe_subset.mpr (hmono ((le_max_left n₁ n₂).trans (le_max_left _ _))) hn₁)
      (Finset.coe_subset.mpr (hmono ((le_max_right n₁ n₂).trans (le_max_left _ _))) hn₂)
      (Finset.coe_subset.mpr (hmono ((le_max_left n₃ n₄).trans (le_max_right _ _))) hn₃)
      (Finset.coe_subset.mpr (hmono ((le_max_right n₃ n₄).trans (le_max_right _ _))) hn₄) hsum
  have hpos_diff : ∀ d : ℤ, 0 < d → ∃ p ∈ B.offDiag, p.1 - p.2 = d := fun d hd ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ :=
      exists_sub_eq_extendDiffStep (extendDiffChain S₀ (d.natAbs - 1)) ((d.natAbs - 1 : ℕ) + 1 : ℤ)
    exact ⟨(a, b), ⟨Set.mem_iUnion.mpr ⟨(d.natAbs - 1) + 1, Finset.mem_coe.mpr ha⟩,
      Set.mem_iUnion.mpr ⟨(d.natAbs - 1) + 1, Finset.mem_coe.mpr hb⟩, fun _ ↦ by omega⟩, by omega⟩
  refine ⟨B, hS₀_coe ▸ Set.subset_iUnion (fun n ↦ (extendDiffChain S₀ n : Set ℤ)) 0,
    fun ⟨_, _⟩ hab ↦ sub_ne_zero.mpr hab.2.2, isAddSidon_iff_injOn_sub_offDiag.mp hB_sid,
    fun d hd ↦ ?_⟩
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · obtain ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, hsub⟩ := hpos_diff (-d) (neg_pos.mpr hlt)
    dsimp only at hsub; exact ⟨(b, a), ⟨hb, ha, hab.symm⟩, by change b - a = d; omega⟩
  · exact hpos_diff d hgt
/-- Explicit infiniteness form of `\label{claim:v=0}`. -/
theorem exists_infinite_isAddPerfectDifferenceSet_superset {A : Set ℤ} (hfin : A.Finite)
    (hsid : Set.IsAddSidon A) : ∃ B : Set ℤ, B.Infinite ∧ A ⊆ B ∧ IsAddPerfectDifferenceSet B := by
  obtain ⟨B, hAB, hB⟩ := exists_isAddPerfectDifferenceSet_superset hfin hsid
  exact ⟨B, hB.infinite, hAB, hB⟩
/-- Every finite `A : Set ℕ` embeds into a set `B : Set ℤ` with `IsPerfectDifferenceSetMod B 0`. -/
theorem exists_isPerfectDifferenceSetMod_zero {A : Set ℕ} (hfin : A.Finite)
    (hsid : Set.IsAddSidon A) :
    ∃ B : Set ℤ, (Nat.cast '' A) ⊆ B ∧ IsPerfectDifferenceSetMod B 0 := by
  obtain ⟨B, hAB, hB⟩ := exists_isAddPerfectDifferenceSet_superset (hfin.image _)
    (isAddSidon_image_natCast.mpr hsid)
  exact ⟨B, hAB, isPerfectDifferenceSetMod_zero_iff.mpr hB⟩
/-- No infinite `A : Set ℤ` embeds into a perfect difference set modulo any positive `0 < v`. -/
theorem not_isPerfectDifferenceSetMod_of_infinite {A B : Set ℤ} {v : ℕ}
    (hinf : A.Infinite) (hv : 0 < v) (hAB : A ⊆ B) : ¬ IsPerfectDifferenceSetMod B v :=
  fun hB ↦ hinf ((hB.finite hv).subset hAB)
/-- No infinite `A : Set ℕ` embeds via `Nat.cast` into a perfect difference set modulo `0 < v`. -/
theorem not_isPerfectDifferenceSetMod_of_infinite_nat {A : Set ℕ} {B : Set ℤ} {v : ℕ}
    (hinf : A.Infinite) (hv : 0 < v) (hAB : (Nat.cast '' A) ⊆ B) :
    ¬ IsPerfectDifferenceSetMod B v :=
  not_isPerfectDifferenceSetMod_of_infinite (hinf.image Nat.cast_injective.injOn) hv hAB
/-- Doubling an infinite additive perfect difference set `B : Set ℤ` yields an infinite set. -/
theorem infinite_image_two_mul_of_isAddPerfectDifferenceSet {B : Set ℤ}
    (hB : IsAddPerfectDifferenceSet B) : ((fun b : ℤ ↦ 2 * b) '' B).Infinite :=
  hB.infinite.image fun _ _ _ _ h ↦ by omega
/-- Doubling any additive Sidon subset `B : Set ℤ` yields an additive Sidon subset. -/
theorem isAddSidon_image_two_mul {B : Set ℤ} (hB : Set.IsAddSidon B) :
    Set.IsAddSidon ((fun b : ℤ ↦ 2 * b) '' B) := by
  rw [Set.isAddSidon_iff]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hsum; dsimp only at hsum
  rcases Set.isAddSidon_iff.mp hB ha hb hc hd (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
/-- **Cilleruelo–Nathanson theorem**: `{2 * b | b ∈ B}` extends to no perfect difference set `C`. -/
theorem not_isAddPerfectDifferenceSet_of_image_two_mul_subset
    {B C : Set ℤ} (hB : IsAddPerfectDifferenceSet B)
    (hAC : ((fun b : ℤ ↦ 2 * b) '' B) ⊆ C) : ¬ IsAddPerfectDifferenceSet C := by
  intro hC; let A : Set ℤ := (fun b : ℤ ↦ 2 * b) '' B
  have heven : ∀ {u v : ℤ}, u ∈ C → v ∈ C → u ≠ v → 2 ∣ u - v → u ∈ A ∧ v ∈ A := by
    rintro u v hu hv huv ⟨k, hk⟩
    obtain ⟨⟨b₁, b₂⟩, ⟨hb₁, hb₂, _⟩, hsub⟩ := hB.surjOn (by omega : k ≠ 0)
    have ha₁ : 2 * b₁ ∈ A := ⟨b₁, hb₁, rfl⟩; have ha₂ : 2 * b₂ ∈ A := ⟨b₂, hb₂, rfl⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj <|
      hC.injOn ⟨hu, hv, huv⟩ ⟨hAC ha₁, hAC ha₂, by dsimp only at hsub; omega⟩
        (by dsimp only at hsub ⊢; omega)
    exact ⟨ha₁, ha₂⟩
  obtain ⟨b₀, hb₀⟩ := hB.infinite.nonempty; have ha₀ : 2 * b₀ ∈ A := ⟨b₀, hb₀, rfl⟩
  have hodd : ∀ c ∈ C \ A, ¬ 2 ∣ c := fun c ⟨hcC, hcA⟩ h2c ↦ by
    by_cases hceq : c = 2 * b₀
    · exact hcA (hceq ▸ ha₀)
    · exact hcA (heven hcC (hAC ha₀) hceq (dvd_sub h2c (dvd_mul_right 2 b₀))).1
  have hsubsingle : (C \ A).Subsingleton := fun u hu v hv ↦ by_contra fun huv ↦ by
    have := hodd u hu; have := hodd v hv; exact hu.2 (heven hu.1 hv.1 huv (by omega)).1
  obtain ⟨w, hw⟩ : (C \ A).Nonempty := by
    obtain ⟨⟨c₁, c₂⟩, ⟨hc₁, hc₂, _⟩, h1⟩ := hC.surjOn (one_ne_zero : (1 : ℤ) ≠ 0)
    by_cases h₁ : c₁ ∈ A
    · refine ⟨c₂, hc₂, fun ⟨u₂, _, h2⟩ ↦ ?_⟩
      rcases h₁ with ⟨u₁, _, rfl⟩; dsimp only at h1 h2; omega
    · exact ⟨c₁, hc₁, h₁⟩
  have hw_odd : ¬ 2 ∣ w := hodd w hw; let m : ℤ := w / 2; have hw_eq : w = 2 * m + 1 := by omega
  classical
  have hC_mem : ∀ c ∈ C, c ∈ A ∨ c = 2 * m + 1 := fun c hc ↦
    if hcA : c ∈ A then Or.inl hcA else Or.inr ((hsubsingle ⟨hc, hcA⟩ hw).trans hw_eq)
  let f : ℕ → ℤ := fun t ↦ if m - (t : ℤ) ∈ B then m - (t : ℤ) else m + 1 + (t : ℤ)
  have hf_mem : ∀ t : ℕ, f t ∈ B := fun t ↦ by
    dsimp only [f]; split_ifs with h; · exact h
    obtain ⟨⟨c₁, c₂⟩, ⟨hc₁, hc₂, hne⟩, hsub⟩ := hC.surjOn (by omega : (2 * (t : ℤ) + 1) ≠ 0)
    rcases hC_mem c₁ hc₁ with ⟨b₁, hb₁, rfl⟩ | rfl <;>
      rcases hC_mem c₂ hc₂ with ⟨b₂, hb₂, rfl⟩ | rfl <;> dsimp only at hsub
    · omega
    · have : m + 1 + (t : ℤ) = b₁ := by omega
      rwa [this]
    · have : m - (t : ℤ) = b₂ := by omega
      exact (h (this.symm ▸ hb₂)).elim
    · exact (hne rfl).elim
  have hf_inj : Function.Injective f := fun t₁ t₂ heq ↦ by
    dsimp only [f] at heq; split_ifs at heq <;> omega
  let S : Finset ℤ := (Finset.range 5).image f; let U : Finset ℤ := (Finset.Icc (-9 : ℤ) 9).erase 0
  have hmaps : (S.offDiag : Set (ℤ × ℤ)).MapsTo (fun p ↦ p.1 - p.2) (U : Set ℤ) := by
    rintro ⟨x, y⟩ hxy; rw [Finset.mem_coe, Finset.mem_offDiag] at hxy
    rcases Finset.mem_image.mp hxy.1 with ⟨tx, htx, rfl⟩
    rcases Finset.mem_image.mp hxy.2.1 with ⟨ty, hty, rfl⟩
    rw [Finset.mem_range] at htx hty; change f tx - f ty ∈ (U : Set ℤ)
    rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc]
    refine ⟨sub_ne_zero.mpr hxy.2.2, ?_, ?_⟩ <;> dsimp only [f] <;> split_ifs <;> omega
  have hinj_off : (S.offDiag : Set (ℤ × ℤ)).InjOn (fun p ↦ p.1 - p.2) :=
    hB.injOn.mono fun ⟨_, _⟩ hxy ↦ by
      rw [Finset.mem_coe, Finset.mem_offDiag] at hxy
      rcases Finset.mem_image.mp hxy.1 with ⟨tx, _, rfl⟩
      rcases Finset.mem_image.mp hxy.2.1 with ⟨ty, _, rfl⟩
      exact ⟨hf_mem tx, hf_mem ty, hxy.2.2⟩
  have hle : #S.offDiag ≤ #U := Finset.card_le_card_of_injOn _ hmaps hinj_off
  rw [Finset.offDiag_card, Finset.card_image_of_injective _ hf_inj, Finset.card_range] at hle
  have : #U = 18 := by decide
  omega
/-- Existence of an infinite additive Sidon subset of `ℤ` not extendable to a PDS in `ℤ`. -/
theorem exists_infinite_isAddSidon_not_extendable :
    ∃ A : Set ℤ, A.Infinite ∧ Set.IsAddSidon A ∧
      ∀ C : Set ℤ, A ⊆ C → ¬ IsAddPerfectDifferenceSet C := by
  obtain ⟨B, -, hB⟩ :=
    exists_isAddPerfectDifferenceSet_superset Set.finite_empty Set.isAddSidon_empty
  exact ⟨(fun b : ℤ ↦ 2 * b) '' B, infinite_image_two_mul_of_isAddPerfectDifferenceSet hB,
    isAddSidon_image_two_mul hB.isAddSidon,
    fun _ hAC ↦ not_isAddPerfectDifferenceSet_of_image_two_mul_subset hB hAC⟩

end

end Papers.arxiv_2510_19804
