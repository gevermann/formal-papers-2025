module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Schmutz, Michael Tait, "Cardinalities
   of $g$-difference sets", arXiv:2501.11736 (v1), https://arxiv.org/abs/2501.11736v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2501_11736.Basic

import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Bose–Chowla Sidon Sets and Quotient Difference Sets

Section 4.2 of Eric Schmutz and
Michael Tait, *Cardinalities of $g$-difference sets* (`arXiv:2501.11736v1`), proved in Lean with
standard axioms.

## Main declarations

* `boseChowlaSet`, `boseChowlaSet_def`, `mem_boseChowlaSet_iff`, `card_boseChowlaSet`,
  `isAddSidon_boseChowlaSet`, `boseChowlaSet_sub_inter_subgroup_eq_zero`: Bose–Chowla Sidon sets
  over quadratic extensions of finite fields and their difference-subgroup intersection property.
* `boseChowlaSubgroup`, `boseChowlaSubgroup_def`, `mem_boseChowlaSubgroup_iff`,
  `exists_boseChowla_isPrimePow`, `exists_boseChowla_prime`, `boseChowlaPrimePowSet`,
  `card_boseChowlaPrimePowSet`, `isAddSidon_boseChowlaPrimePowSet`,
  `boseChowla_sub_inter_subgroup_eq_zero`: prime-power Bose–Chowla sets and the subgroup
  $H = \langle (q^2 - 1) / g \rangle$.
* `dvd_sq_sub_one_of_modEq`, `boseChowlaQuotientHom`, `boseChowlaQuotientEquiv`,
  `natCard_boseChowlaSubgroup`, `boseChowlaQuotientSet`, `card_boseChowlaQuotientSet`,
  `diffRep_boseChowlaQuotientSet_le`, `boseChowlaIntSet`, `card_boseChowlaIntSet`,
  `isBoundedDiffSet_boseChowlaIntSet`, `le_alphaInt_of_isPrimePow_modEq`: quotient reduction
  modulo $(q^2 - 1)/g$, integer lift into $\{1, \dots, n\}$, and lower bounds on `alphaInt`.

## Source correspondence

* Section 4.2 (`arXiv:2501.11736v1`, lines 673–711): `boseChowlaSet`, `card_boseChowlaSet`,
  `isAddSidon_boseChowlaSet`,
  `boseChowlaSubgroup`, `boseChowlaSet_sub_inter_subgroup_eq_zero`, `boseChowlaPrimePowSet`,
  `boseChowla_sub_inter_subgroup_eq_zero`, `boseChowlaQuotientEquiv`, `boseChowlaQuotientSet`,
  `diffRep_boseChowlaQuotientSet_le`, `boseChowlaIntSet`, `isBoundedDiffSet_boseChowlaIntSet`,
  `le_alphaInt_of_isPrimePow_modEq`.

## Formalization Notes

None. Note quietly that Lemma `\label{bc quotient difference set}` in `arXiv:2501.11736v1`
(lines 684–692) writes `A - A` in place of `B_q - B_q`, whereas its use at line 699 applies it to
`B_q` (formalized here as `boseChowlaSet_sub_inter_subgroup_eq_zero` and
`boseChowla_sub_inter_subgroup_eq_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2501_11736

open Finset
open scoped Pointwise

section BoseChowlaAndQuotient

/-- Bose–Chowla Sidon set `B_q` in `ZMod (Fintype.card F ^ 2 - 1)` associated with a quadratic
extension `E / F` of finite fields and a multiplicative generator `θ` of `Eˣ`. -/
noncomputable def boseChowlaSet (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] (θ : Eˣ) :
    Finset (ZMod (Fintype.card F ^ 2 - 1)) := by
  classical
  have : NeZero (Fintype.card F ^ 2 - 1) :=
    ⟨Nat.sub_ne_zero_of_lt (by nlinarith [Fintype.one_lt_card (α := F)])⟩
  exact Finset.univ.filter fun a ↦ ((θ ^ a.val : Eˣ) : E) - (θ : E) ∈ Set.range (algebraMap F E)

/-- Definitional equality unfolding `boseChowlaSet`. -/
theorem boseChowlaSet_def (F : Type*) [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] (θ : Eˣ) :
    boseChowlaSet F θ = by
      classical
      have : NeZero (Fintype.card F ^ 2 - 1) :=
        ⟨Nat.sub_ne_zero_of_lt (by nlinarith [Fintype.one_lt_card (α := F)])⟩
      exact Finset.univ.filter fun a ↦
        ((θ ^ a.val : Eˣ) : E) - (θ : E) ∈ Set.range (algebraMap F E) := rfl

/-- Membership characterization for `boseChowlaSet`. -/
@[simp, grind =]
theorem mem_boseChowlaSet_iff {F : Type*} [Field F] [Fintype F]
    {E : Type*} [Field E] [Algebra F E] {θ : Eˣ}
    {a : ZMod (Fintype.card F ^ 2 - 1)} :
    a ∈ boseChowlaSet F θ ↔ ((θ ^ a.val : Eˣ) : E) - (θ : E) ∈ Set.range (algebraMap F E) := by
  classical
  have : NeZero (Fintype.card F ^ 2 - 1) :=
    ⟨Nat.sub_ne_zero_of_lt (by nlinarith [Fintype.one_lt_card (α := F)])⟩
  rw [boseChowlaSet_def]; simp

/-- Subgroup `H = ⟨(q ^ 2 - 1) / g⟩` of `ZMod (q ^ 2 - 1)` used in the Bose–Chowla quotient
construction. -/
def boseChowlaSubgroup (q g : ℕ) : AddSubgroup (ZMod (q ^ 2 - 1)) :=
  AddSubgroup.zmultiples (((q ^ 2 - 1) / g : ℕ) : ZMod (q ^ 2 - 1))

/-- Definitional equality unfolding `boseChowlaSubgroup`. -/
theorem boseChowlaSubgroup_def (q g : ℕ) :
    boseChowlaSubgroup q g = AddSubgroup.zmultiples (((q ^ 2 - 1) / g : ℕ) : ZMod (q ^ 2 - 1)) :=
  rfl

/-- Membership characterization for `boseChowlaSubgroup`. -/
@[simp, grind =]
theorem mem_boseChowlaSubgroup_iff {q g : ℕ} {x : ZMod (q ^ 2 - 1)} :
    x ∈ boseChowlaSubgroup q g ↔ ∃ k : ℤ, k • (((q ^ 2 - 1) / g : ℕ) : ZMod (q ^ 2 - 1)) = x :=
  Iff.rfl

private lemma finiteField_pow_card_eq_self {F : Type*} [Field F] [Fintype F] (u : F) :
    u ^ Fintype.card F = u := by
  rcases eq_or_ne u 0 with rfl | hu0
  · exact zero_pow (by have := Fintype.one_lt_card (α := F); omega)
  · have h1 : u ^ (Fintype.card F - 1) = 1 := FiniteField.pow_card_sub_one_eq_one u hu0
    rw [← Nat.sub_add_cancel (Fintype.one_lt_card (α := F)).le, pow_succ, h1, one_mul]

private lemma orderOf_generator_finrank_two {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (hfin : Module.finrank F E = 2)
    {θ : Eˣ} (hθ : ∀ u : Eˣ, u ∈ Subgroup.zpowers θ) :
    orderOf θ = Fintype.card F ^ 2 - 1 := by
  classical
  have : Fintype E := Fintype.ofFinite E
  rw [orderOf_eq_card_of_forall_mem_zpowers hθ, ← Fintype.card_eq_nat_card, Fintype.card_units,
    Module.card_eq_pow_finrank (K := F) (V := E), hfin]

private lemma generator_notMem_range {F E : Type*} [Field F] [Finite F]
    [Field E] [Finite E] [Algebra F E] (hfin : Module.finrank F E = 2)
    {θ : Eˣ} (hθ : ∀ u : Eˣ, u ∈ Subgroup.zpowers θ) :
    (θ : E) ∉ Set.range (algebraMap F E) := by
  have : Fintype F := Fintype.ofFinite F
  rintro ⟨x, hx⟩
  have hx0 : x ≠ 0 := by rintro rfl; rw [map_zero] at hx; exact Units.ne_zero θ hx.symm
  have hθ_pow : θ ^ (Fintype.card F - 1) = 1 := by
    ext; rw [Units.val_pow_eq_pow_val, Units.val_one, ← hx, ← map_pow,
      FiniteField.pow_card_sub_one_eq_one x hx0, map_one]
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hle : orderOf θ ≤ Fintype.card F - 1 :=
    Nat.le_of_dvd (by omega) (orderOf_dvd_iff_pow_eq_one.mpr hθ_pow)
  rw [orderOf_generator_finrank_two hfin hθ] at hle
  have hq2 : 1 ≤ Fintype.card F ^ 2 := by nlinarith
  zify [hq.le, hq2] at hle; nlinarith

private lemma pow_card_eq_self_iff_mem_range {F E : Type*} [Field F] [Fintype F]
    [Field E] [Algebra F E] {c : E} :
    c ^ Fintype.card F = c ↔ c ∈ Set.range (algebraMap F E) := by
  classical
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  constructor
  · intro hc
    let S : Finset E := Finset.univ.image (algebraMap F E)
    let P : Polynomial E := Polynomial.X ^ q - Polynomial.X
    have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq
    have hP_deg : P.natDegree = q := Polynomial.natDegree_X_pow_sub_X hq
    have hS_card : #S = q := by
      rw [Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ]
    have hS_sub : S ⊆ P.roots.toFinset := by
      intro y hy; rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← map_pow, finiteField_pow_card_eq_self u, sub_self]
    have hroots_le : #P.roots.toFinset ≤ q :=
      (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hP_deg.le)
    have heq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hc_mem : c ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      exact sub_eq_zero.mpr hc
    rw [← heq, Finset.mem_image] at hc_mem
    rcases hc_mem with ⟨u, _, hu⟩; exact ⟨u, hu⟩
  · rintro ⟨u, rfl⟩; rw [← map_pow, finiteField_pow_card_eq_self u]

private lemma pow_val_mul_pow_val {E : Type*} [Field E] {θ : Eˣ} {m : ℕ} [NeZero m]
    (hord : orderOf θ = m) (a b : ZMod m) :
    θ ^ a.val * θ ^ b.val = θ ^ (a + b).val := by
  have hθm : θ ^ m = 1 := hord ▸ pow_orderOf_eq_one θ
  rw [← pow_add, ZMod.val_add]
  calc θ ^ (a.val + b.val)
      = θ ^ (m * ((a.val + b.val) / m) + (a.val + b.val) % m) := by
          rw [Nat.div_add_mod (a.val + b.val) m]
    _ = (θ ^ m) ^ ((a.val + b.val) / m) * θ ^ ((a.val + b.val) % m) := by rw [pow_add, pow_mul]
    _ = θ ^ ((a.val + b.val) % m) := by rw [hθm, one_pow, one_mul]

private lemma pow_val_sub_eq {E : Type*} [Field E] {θ : Eˣ} {m : ℕ} [NeZero m]
    (hord : orderOf θ = m) (a b : ZMod m) :
    θ ^ a.val = θ ^ b.val * θ ^ (a - b).val := by
  simpa [add_sub_cancel] using (pow_val_mul_pow_val hord b (a - b)).symm

private lemma pow_val_injective {E : Type*} [Field E] {θ : Eˣ} {m : ℕ} [NeZero m]
    (hord : orderOf θ = m) :
    Function.Injective fun a : ZMod m ↦ ((θ ^ a.val : Eˣ) : E) := by
  intro a b hEq; apply ZMod.val_injective m
  exact pow_injOn_Iio_orderOf (hord ▸ ZMod.val_lt a) (hord ▸ ZMod.val_lt b) (Units.ext hEq)

private lemma exists_zmod_pow_val_eq {E : Type*} [Field E] {θ : Eˣ} {m : ℕ}
    (hm : 0 < m) (hord : orderOf θ = m) (hθ : ∀ u : Eˣ, u ∈ Subgroup.zpowers θ) (u : Eˣ) :
    ∃ a : ZMod m, θ ^ a.val = u := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hθ u)
  let r : ℕ := (k % (m : ℤ)).toNat
  have hr_lt : r < m := by
    have := Int.emod_nonneg k (by positivity : (m : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos k (by positivity : (0 : ℤ) < m); omega
  have hk_eq : k = (m : ℤ) * (k / m) + (r : ℤ) := by
    have := Int.emod_nonneg k (by positivity : (m : ℤ) ≠ 0)
    have := Int.mul_ediv_add_emod k m; omega
  have hθm : θ ^ (m : ℤ) = 1 := by rw [zpow_natCast, ← hord, pow_orderOf_eq_one]
  refine ⟨r, ?_⟩
  rw [ZMod.val_natCast_of_lt hr_lt, ← hk, hk_eq, zpow_add, zpow_mul, hθm, one_zpow, one_mul,
    zpow_natCast]

/-- Cardinality of the Bose–Chowla Sidon set `boseChowlaSet F θ` equals `Fintype.card F`. -/
theorem card_boseChowlaSet {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] (hfin : Module.finrank F E = 2) {θ : Eˣ}
    (hθ : ∀ u : Eˣ, u ∈ Subgroup.zpowers θ) :
    #(boseChowlaSet F θ) = Fintype.card F := by
  classical
  have hm_pos : 0 < Fintype.card F ^ 2 - 1 := by
    have : 4 ≤ Fintype.card F ^ 2 := by nlinarith [Fintype.one_lt_card (α := F)]
    omega
  have : NeZero (Fintype.card F ^ 2 - 1) := ⟨hm_pos.ne'⟩
  have hord := orderOf_generator_finrank_two hfin hθ
  have hθ_not := generator_notMem_range hfin hθ
  let f : ZMod (Fintype.card F ^ 2 - 1) → E := fun a ↦ ((θ ^ a.val : Eˣ) : E) - (θ : E)
  have hinj : Function.Injective f := fun _ _ hEq ↦
    pow_val_injective hord (sub_left_injective hEq)
  have himg : (boseChowlaSet F θ).image f = Finset.univ.image (algebraMap F E) := by
    ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_boseChowlaSet_iff]
    constructor
    · rintro ⟨a, ⟨u, hu⟩, rfl⟩; exact ⟨u, hu⟩
    · rintro ⟨u, rfl⟩
      have hne : (θ : E) + algebraMap F E u ≠ 0 := by
        intro h0; exact hθ_not ⟨-u, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h0).symm⟩
      obtain ⟨a, ha⟩ := exists_zmod_pow_val_eq hm_pos hord hθ (Units.mk0 _ hne)
      have hfa : f a = algebraMap F E u := by
        change ((θ ^ a.val : Eˣ) : E) - (θ : E) = _; rw [ha]; simp
      exact ⟨a, ⟨u, hfa.symm⟩, hfa⟩
  have hcard_img := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ hinj,
    Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ] at hcard_img
  exact hcard_img

/-- **Bose–Chowla's theorem**: `boseChowlaSet F θ` is an additive Sidon set in
`ZMod (Fintype.card F ^ 2 - 1)`. -/
theorem isAddSidon_boseChowlaSet {F E : Type*} [Field F] [Fintype F] [Field E] [Finite E]
    [Algebra F E] (hfin : Module.finrank F E = 2) {θ : Eˣ}
    (hθ : ∀ u : Eˣ, u ∈ Subgroup.zpowers θ) :
    Set.IsAddSidon (boseChowlaSet F θ : Set (ZMod (Fintype.card F ^ 2 - 1))) := by
  have : NeZero (Fintype.card F ^ 2 - 1) :=
    ⟨Nat.sub_ne_zero_of_lt (by nlinarith [Fintype.one_lt_card (α := F)])⟩
  have hord := orderOf_generator_finrank_two hfin hθ
  have hθ_not := generator_notMem_range hfin hθ
  rw [Set.isAddSidon_iff]
  intro a ha b hb c hc d hd habcd
  simp only [Finset.mem_coe, mem_boseChowlaSet_iff] at ha hb hc hd
  rcases ha with ⟨u₁, hu₁⟩; rcases hb with ⟨u₂, hu₂⟩
  rcases hc with ⟨v₁, hv₁⟩; rcases hd with ⟨v₂, hv₂⟩
  have hval : ((θ ^ a.val : Eˣ) : E) * ((θ ^ b.val : Eˣ) : E) =
      ((θ ^ c.val : Eˣ) : E) * ((θ ^ d.val : Eˣ) : E) := by
    exact_mod_cast congrArg Units.val
      (by rw [pow_val_mul_pow_val hord, pow_val_mul_pow_val hord, habcd])
  have ha_eq : ((θ ^ a.val : Eˣ) : E) = (θ : E) + algebraMap F E u₁ := by linear_combination -hu₁
  have hb_eq : ((θ ^ b.val : Eˣ) : E) = (θ : E) + algebraMap F E u₂ := by linear_combination -hu₂
  have hc_eq : ((θ ^ c.val : Eˣ) : E) = (θ : E) + algebraMap F E v₁ := by linear_combination -hv₁
  have hd_eq : ((θ ^ d.val : Eˣ) : E) = (θ : E) + algebraMap F E v₂ := by linear_combination -hv₂
  rw [ha_eq, hb_eq, hc_eq, hd_eq] at hval
  have hlin : algebraMap F E ((u₁ + u₂) - (v₁ + v₂)) * (θ : E) =
      algebraMap F E (v₁ * v₂ - u₁ * u₂) := by
    simp only [map_sub, map_add, map_mul]; linear_combination hval
  have hsum : u₁ + u₂ = v₁ + v₂ := by
    by_contra hne
    have hnz : algebraMap F E ((u₁ + u₂) - (v₁ + v₂)) ≠ 0 :=
      (map_ne_zero (algebraMap F E)).mpr (sub_ne_zero.mpr hne)
    apply hθ_not; refine ⟨(v₁ * v₂ - u₁ * u₂) * ((u₁ + u₂) - (v₁ + v₂))⁻¹, ?_⟩
    rw [map_mul, map_inv₀, mul_comm, ← hlin, inv_mul_cancel_left₀ hnz]
  have hprod : u₁ * u₂ = v₁ * v₂ := (algebraMap F E).injective <| by
    rw [hsum, sub_self, map_zero, zero_mul, map_sub, eq_comm, sub_eq_zero] at hlin; exact hlin.symm
  have hquad : (u₁ - v₁) * (u₁ - v₂) = 0 := by linear_combination u₁ * hsum - hprod
  rcases mul_eq_zero.mp hquad with h1 | h2
  · have huv1 : u₁ = v₁ := sub_eq_zero.mp h1
    have huv2 : u₂ = v₂ := by linear_combination hsum - huv1
    exact Or.inl ⟨pow_val_injective hord (by dsimp only; rw [ha_eq, hc_eq, huv1]),
      pow_val_injective hord (by dsimp only; rw [hb_eq, hd_eq, huv2])⟩
  · have huv1 : u₁ = v₂ := sub_eq_zero.mp h2
    have huv2 : u₂ = v₁ := by linear_combination hsum - huv1
    exact Or.inr ⟨pow_val_injective hord (by dsimp only; rw [ha_eq, hd_eq, huv1]),
      pow_val_injective hord (by dsimp only; rw [hb_eq, hc_eq, huv2])⟩

/-- Difference-subgroup intersection property for `boseChowlaSet F θ`:
`(B_q - B_q) ∩ H = {0}` whenever `1 ≤ g` and `Fintype.card F ≡ 1 [MOD g]`. -/
theorem boseChowlaSet_sub_inter_subgroup_eq_zero {F E : Type*} [Field F] [Fintype F]
    [Field E] [Finite E] [Algebra F E] (hfin : Module.finrank F E = 2) {θ : Eˣ}
    (hθ : ∀ u : Eˣ, u ∈ Subgroup.zpowers θ) {g : ℕ} (hg : 1 ≤ g)
    (hmod : Fintype.card F ≡ 1 [MOD g]) :
    (((boseChowlaSet F θ - boseChowlaSet F θ : Finset (ZMod (Fintype.card F ^ 2 - 1))) :
        Set (ZMod (Fintype.card F ^ 2 - 1))) ∩
      (boseChowlaSubgroup (Fintype.card F) g : Set (ZMod (Fintype.card F ^ 2 - 1)))) = {0} := by
  classical
  let q := Fintype.card F
  have hq_lt : 1 < q := Fintype.one_lt_card
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have : NeZero (q ^ 2 - 1) := ⟨Nat.sub_ne_zero_of_lt (by nlinarith [hq_lt])⟩
  have hord := orderOf_generator_finrank_two hfin hθ
  have hθ_not := generator_notMem_range hfin hθ
  ext z
  simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hzB, hzH⟩
    rw [Finset.mem_sub] at hzB; rcases hzB with ⟨a, ha, b, hb, rfl⟩
    rw [mem_boseChowlaSubgroup_iff] at hzH; rcases hzH with ⟨k, hk⟩
    have hdvdZ : (g : ℤ) ∣ (q : ℤ) - 1 := by
      simpa using Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
    have hdvd_sub : g ∣ q - 1 := Int.natCast_dvd_natCast.mp
      (by rw [Nat.cast_sub hq_lt.le, Nat.cast_one]; exact hdvdZ)
    have hdvd_sq : g ∣ q ^ 2 - 1 := by
      have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by zify [hq_lt.le, hq2]; ring
      rw [hfac]; exact dvd_mul_of_dvd_left hdvd_sub (q + 1)
    have hmul_zero : ((q - 1 : ℕ) : ZMod (q ^ 2 - 1)) * (a - b) = 0 := by
      have hdiv_eq : (q - 1) * ((q ^ 2 - 1) / g) = (q - 1) / g * (q ^ 2 - 1) :=
        Nat.eq_of_mul_eq_mul_right hg <| by
          rw [mul_assoc, Nat.div_mul_cancel hdvd_sq, mul_right_comm, Nat.div_mul_cancel hdvd_sub]
      rw [← hk, zsmul_eq_mul, mul_left_comm, ← Nat.cast_mul, hdiv_eq, Nat.cast_mul,
        ZMod.natCast_self, mul_zero, mul_zero]
    have hdvd_ord : q ^ 2 - 1 ∣ (q - 1) * (a - b).val := by
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; simpa [ZMod.natCast_zmod_val] using hmul_zero
    have hpow_one : (θ ^ (a - b).val) ^ (q - 1) = 1 := by
      rw [← pow_mul, mul_comm]; exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hord]; exact hdvd_ord)
    let c : E := ((θ ^ (a - b).val : Eˣ) : E)
    have hc_pow : c ^ q = c := by
      have hc1 : c ^ (q - 1) = 1 := by dsimp [c]; norm_cast; rw [hpow_one, Units.val_one]
      rw [← Nat.sub_add_cancel hq_lt.le, pow_succ, hc1, one_mul]
    rcases pow_card_eq_self_iff_mem_range.mp hc_pow with ⟨c₀, hc₀⟩
    rw [mem_boseChowlaSet_iff] at ha hb
    rcases ha with ⟨u, hu⟩; rcases hb with ⟨v, hv⟩
    have ha_eq : ((θ ^ a.val : Eˣ) : E) = (θ : E) + algebraMap F E u := by linear_combination -hu
    have hb_eq : ((θ ^ b.val : Eˣ) : E) = (θ : E) + algebraMap F E v := by linear_combination -hv
    have hmul_eq : ((θ ^ a.val : Eˣ) : E) = ((θ ^ b.val : Eˣ) : E) * c := by
      dsimp [c]; exact_mod_cast congrArg Units.val (pow_val_sub_eq hord a b)
    rw [ha_eq, hb_eq, ← hc₀] at hmul_eq
    have hlin : algebraMap F E (1 - c₀) * (θ : E) = algebraMap F E (c₀ * v - u) := by
      simp only [map_sub, map_one, map_mul]; linear_combination hmul_eq
    have hc₀_one : c₀ = 1 := by
      by_contra hne
      have hnz : algebraMap F E (1 - c₀) ≠ 0 :=
        (map_ne_zero (algebraMap F E)).mpr (sub_ne_zero.mpr (Ne.symm hne))
      apply hθ_not; refine ⟨(c₀ * v - u) * (1 - c₀)⁻¹, ?_⟩
      rw [map_mul, map_inv₀, mul_comm, ← hlin, inv_mul_cancel_left₀ hnz]
    have hθ_one : θ ^ (a - b).val = 1 := Units.ext (by change c = 1; rw [← hc₀, hc₀_one, map_one])
    have hval_zero : (a - b).val = 0 := pow_injOn_Iio_orderOf
      (lt_of_lt_of_eq (ZMod.val_lt (a - b)) hord.symm)
      (by rw [hord]; exact Nat.zero_lt_of_ne_zero (NeZero.ne _)) (by simpa using hθ_one)
    exact (ZMod.val_eq_zero (a - b)).mp hval_zero
  · rintro rfl
    have hne : (boseChowlaSet F θ).Nonempty := by
      rw [← Finset.card_pos, card_boseChowlaSet hfin hθ]; omega
    rcases hne with ⟨a, ha⟩
    exact ⟨Finset.mem_sub.mpr ⟨a, ha, a, ha, sub_self a⟩, (boseChowlaSubgroup q g).zero_mem⟩

private def frobeniusFixedSubfield (E : Type*) [Field E] (p m : ℕ) [Fact p.Prime] [CharP E p] :
    Subfield E where
  carrier := {x : E | x ^ (p ^ m) = x}
  zero_mem' := zero_pow (pow_pos (Fact.out : p.Prime).pos m).ne'
  one_mem' := one_pow _
  add_mem' {a b} ha hb := by dsimp at ha hb ⊢; rw [add_pow_char_pow, ha, hb]
  neg_mem' {a} ha := by
    dsimp at ha ⊢
    have h0 : (a + -a) ^ (p ^ m) = 0 := by
      rw [add_neg_cancel, zero_pow (pow_pos (Fact.out : p.Prime).pos m).ne']
    rw [add_pow_char_pow, ha] at h0; exact eq_neg_of_add_eq_zero_right h0
  mul_mem' {a b} ha hb := by dsimp at ha hb ⊢; rw [mul_pow, ha, hb]
  inv_mem' {a} ha := by dsimp at ha ⊢; rw [inv_pow, ha]

private lemma natCard_frobeniusFixedSubfield {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    let _ : Fact p.Prime := ⟨hp⟩
    Nat.card (frobeniusFixedSubfield (GaloisField p (2 * m)) p m) = p ^ m := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let E := GaloisField p (2 * m); have : Fintype E := Fintype.ofFinite E
  let K := frobeniusFixedSubfield E p m
  have : Finite K := Subtype.finite; have : Fintype K := Fintype.ofFinite K
  let q := p ^ m
  have hq : 1 < q := one_lt_pow₀ hp.one_lt hm.ne'
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have hE_card : Fintype.card E = q ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * m) (by omega), mul_comm 2 m, pow_mul]
  rcases IsCyclic.exists_generator (α := Eˣ) with ⟨θ, hθ⟩
  have hord : orderOf θ = (q - 1) * (q + 1) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hθ, ← Fintype.card_eq_nat_card, Fintype.card_units,
      hE_card]
    zify [hq.le, hq2]; ring
  have hpow_mem : ∀ r : ℕ, ((θ ^ r : Eˣ) : E) ∈ K ↔ q + 1 ∣ r := fun r ↦ by
    change ((θ ^ r : Eˣ) : E) ^ q = ((θ ^ r : Eˣ) : E) ↔ q + 1 ∣ r
    rw [← Units.val_pow_eq_pow_val, ← pow_mul]
    have hrq : r * q = r + r * (q - 1) := by zify [hq.le]; ring
    rw [hrq, pow_add, ← Units.ext_iff, mul_eq_left, ← orderOf_dvd_iff_pow_eq_one, hord,
      mul_comm (q - 1) (q + 1)]
    exact mul_dvd_mul_iff_right (by omega : q - 1 ≠ 0)
  let F_K := (Finset.univ : Finset K).erase 0
  have hinj : Function.Injective (fun j : Fin (q - 1) ↦ (⟨((θ ^ (j.1 * (q + 1)) : Eˣ) : E),
      (hpow_mem _).mpr (dvd_mul_left _ _)⟩ : K)) := fun j₁ j₂ hEq ↦ Fin.ext <|
    Nat.eq_of_mul_eq_mul_right (by positivity) <| pow_injOn_Iio_orderOf
      (by rw [hord]; exact Nat.mul_lt_mul_of_pos_right j₁.2 (by positivity))
      (by rw [hord]; exact Nat.mul_lt_mul_of_pos_right j₂.2 (by positivity))
      (Units.ext (congrArg Subtype.val hEq))
  have hbij : F_K = (Finset.univ : Finset (Fin (q - 1))).image
      (fun j : Fin (q - 1) ↦ (⟨((θ ^ (j.1 * (q + 1)) : Eˣ) : E),
        (hpow_mem _).mpr (dvd_mul_left _ _)⟩ : K)) := by
    ext ⟨x, hx⟩
    simp only [F_K, Finset.mem_erase, Finset.mem_univ, Finset.mem_image, Subtype.mk.injEq]
    constructor
    · rintro ⟨hx0, _⟩
      have hxE : x ≠ 0 := fun h ↦ hx0 (Subtype.ext h)
      have hm_pos : 0 < (q - 1) * (q + 1) := Nat.mul_pos (by omega) (by omega)
      have : NeZero ((q - 1) * (q + 1)) := ⟨hm_pos.ne'⟩
      obtain ⟨r, hru⟩ := exists_zmod_pow_val_eq hm_pos hord hθ (Units.mk0 x hxE)
      have hmem' : ((θ ^ r.val : Eˣ) : E) ∈ K := by
        have hval : ((θ ^ r.val : Eˣ) : E) = x := by rw [hru, Units.val_mk0]
        rwa [hval]
      rcases (hpow_mem r.val).mp hmem' with ⟨j, hj⟩
      have hj_lt : j < q - 1 := by
        rw [mul_comm (q + 1) j] at hj; exact Nat.lt_of_mul_lt_mul_right (hj ▸ ZMod.val_lt r)
      refine ⟨⟨j, hj_lt⟩, trivial, ?_⟩
      have he : θ ^ (j * (q + 1)) = θ ^ r.val := by rw [hj, mul_comm j (q + 1)]
      rw [he, hru, Units.val_mk0]
    · rintro ⟨j, _, hj⟩
      refine ⟨fun h0 ↦ ?_, trivial⟩
      exact Units.ne_zero _ (by rw [hj]; exact congrArg Subtype.val h0)
  have hcard_erase : #F_K = q - 1 := by
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have h1 := Finset.card_erase_add_one (Finset.mem_univ (0 : K))
  change #F_K + 1 = Fintype.card K at h1
  change Nat.card K = q; rw [Nat.card_eq_fintype_card]; omega

private lemma transport_boseChowla_of_eq {m n : ℕ} (h : m = n) (B : Finset (ZMod (m ^ 2 - 1)))
    (hcard : #B = m) (hSidon : Set.IsAddSidon (B : Set (ZMod (m ^ 2 - 1))))
    (hinter : ∀ g : ℕ, 1 ≤ g → m ≡ 1 [MOD g] →
      (((B - B : Finset (ZMod (m ^ 2 - 1))) : Set (ZMod (m ^ 2 - 1))) ∩
        (boseChowlaSubgroup m g : Set (ZMod (m ^ 2 - 1)))) = {0}) :
    ∃ B' : Finset (ZMod (n ^ 2 - 1)), #B' = n ∧ Set.IsAddSidon (B' : Set (ZMod (n ^ 2 - 1))) ∧
      ∀ g : ℕ, 1 ≤ g → n ≡ 1 [MOD g] →
        (((B' - B' : Finset (ZMod (n ^ 2 - 1))) : Set (ZMod (n ^ 2 - 1))) ∩
          (boseChowlaSubgroup n g : Set (ZMod (n ^ 2 - 1)))) = {0} := by
  subst h; exact ⟨B, hcard, hSidon, hinter⟩

/-- Existence of a Bose–Chowla Sidon set `B_q ⊆ ZMod (q ^ 2 - 1)` of size `q` satisfying the
difference-subgroup intersection property `(B_q - B_q) ∩ H = {0}` for every prime power `q`. -/
theorem exists_boseChowla_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ B : Finset (ZMod (q ^ 2 - 1)),
      #B = q ∧ Set.IsAddSidon (B : Set (ZMod (q ^ 2 - 1))) ∧
      ∀ g : ℕ, 1 ≤ g → q ≡ 1 [MOD g] →
        (((B - B : Finset (ZMod (q ^ 2 - 1))) : Set (ZMod (q ^ 2 - 1))) ∩
          (boseChowlaSubgroup q g : Set (ZMod (q ^ 2 - 1)))) = {0} := by
  classical
  rcases hq with ⟨p, m, hp_pow, hm_pos, rfl⟩
  have hp : p.Prime := hp_pow.nat_prime
  have : Fact p.Prime := ⟨hp⟩
  let E := GaloisField p (2 * m); have : Fintype E := Fintype.ofFinite E
  let K := frobeniusFixedSubfield E p m
  have : Finite K := Subtype.finite; have : Fintype K := Fintype.ofFinite K
  have hK_card : Fintype.card K = p ^ m :=
    (Fintype.card_eq_nat_card).trans (natCard_frobeniusFixedSubfield hp hm_pos)
  have hE_card : Fintype.card E = (p ^ m) ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p (2 * m) (by omega), mul_comm 2 m, pow_mul]
  have hfin : Module.finrank K E = 2 := by
    have hpow := Module.card_eq_pow_finrank (K := K) (V := E)
    rw [hK_card, hE_card] at hpow
    exact (Nat.pow_right_injective (one_lt_pow₀ hp.one_lt hm_pos.ne') hpow).symm
  rcases IsCyclic.exists_generator (α := Eˣ) with ⟨θ, hθ⟩
  exact transport_boseChowla_of_eq hK_card (boseChowlaSet K θ)
    (card_boseChowlaSet hfin hθ) (isAddSidon_boseChowlaSet hfin hθ)
    (fun g hg hmod ↦ boseChowlaSet_sub_inter_subgroup_eq_zero hfin hθ hg hmod)

/-- Explicit prime specialization: for any prime `q`, `boseChowlaSet (ZMod q) θ` over
`GaloisField q 2` is a `q`-element additive Sidon set satisfying `(B_q - B_q) ∩ H = {0}` for
every `g ≥ 1` dividing `q - 1`. -/
theorem exists_boseChowla_prime (q : ℕ) [Fact q.Prime] :
    ∃ θ : (GaloisField q 2)ˣ,
      #(boseChowlaSet (ZMod q) θ) = q ∧
      Set.IsAddSidon (boseChowlaSet (ZMod q) θ : Set (ZMod (Fintype.card (ZMod q) ^ 2 - 1))) ∧
      ∀ g : ℕ, 1 ≤ g → q ≡ 1 [MOD g] →
        (((boseChowlaSet (ZMod q) θ - boseChowlaSet (ZMod q) θ :
            Finset (ZMod (Fintype.card (ZMod q) ^ 2 - 1))) :
            Set (ZMod (Fintype.card (ZMod q) ^ 2 - 1))) ∩
          (boseChowlaSubgroup (Fintype.card (ZMod q)) g :
            Set (ZMod (Fintype.card (ZMod q) ^ 2 - 1)))) = {0} := by
  have : Fintype (GaloisField q 2) := Fintype.ofFinite (GaloisField q 2)
  rcases IsCyclic.exists_generator (α := (GaloisField q 2)ˣ) with ⟨θ, hθ⟩
  have hfin : Module.finrank (ZMod q) (GaloisField q 2) = 2 := GaloisField.finrank q (by decide)
  refine ⟨θ, ?_, isAddSidon_boseChowlaSet hfin hθ, fun g hg hmod ↦ ?_⟩
  · simpa [ZMod.card] using card_boseChowlaSet hfin hθ
  · have hmod' : Fintype.card (ZMod q) ≡ 1 [MOD g] := by simpa [ZMod.card] using hmod
    exact boseChowlaSet_sub_inter_subgroup_eq_zero hfin hθ hg hmod'

/-- Chosen Bose–Chowla Sidon set `B_q` in `ZMod (q ^ 2 - 1)` for every prime power `q` (and `∅`
otherwise). -/
noncomputable def boseChowlaPrimePowSet (q : ℕ) : Finset (ZMod (q ^ 2 - 1)) := by
  classical exact if hq : IsPrimePow q then (exists_boseChowla_isPrimePow hq).choose else ∅

/-- Definitional equality unfolding `boseChowlaPrimePowSet`. -/
theorem boseChowlaPrimePowSet_def (q : ℕ) :
    boseChowlaPrimePowSet q = by
      classical
      exact if hq : IsPrimePow q then (exists_boseChowla_isPrimePow hq).choose else ∅ := rfl

/-- Cardinality of `boseChowlaPrimePowSet q` for any prime power `q`. -/
@[simp, grind =]
theorem card_boseChowlaPrimePowSet {q : ℕ} (hq : IsPrimePow q) :
    #(boseChowlaPrimePowSet q) = q := by
  classical
  simpa only [boseChowlaPrimePowSet_def, hq, ↓reduceDIte] using
    (exists_boseChowla_isPrimePow hq).choose_spec.1

/-- `boseChowlaPrimePowSet q` is an additive Sidon set for every prime power `q`. -/
theorem isAddSidon_boseChowlaPrimePowSet {q : ℕ} (hq : IsPrimePow q) :
    Set.IsAddSidon (boseChowlaPrimePowSet q : Set (ZMod (q ^ 2 - 1))) := by
  classical
  simpa only [boseChowlaPrimePowSet_def, hq, ↓reduceDIte] using
    (exists_boseChowla_isPrimePow hq).choose_spec.2.1

/-- For any `g ≥ 1` and prime power `q ≡ 1 [MOD g]`, the difference set of
`boseChowlaPrimePowSet q` meets `boseChowlaSubgroup q g` only at `0`. -/
theorem boseChowla_sub_inter_subgroup_eq_zero {g q : ℕ} (hg : 1 ≤ g) (hq : IsPrimePow q)
    (hmod : q ≡ 1 [MOD g]) :
    (((boseChowlaPrimePowSet q - boseChowlaPrimePowSet q : Finset (ZMod (q ^ 2 - 1))) :
        Set (ZMod (q ^ 2 - 1))) ∩ (boseChowlaSubgroup q g : Set (ZMod (q ^ 2 - 1)))) = {0} := by
  classical
  simpa only [boseChowlaPrimePowSet_def, hq, ↓reduceDIte] using
    (exists_boseChowla_isPrimePow hq).choose_spec.2.2 g hg hmod

/-- If `q` is a prime power and `q ≡ 1 [MOD g]`, then `g` divides `q ^ 2 - 1`. -/
theorem dvd_sq_sub_one_of_modEq {g q : ℕ} (hq : IsPrimePow q) (hmod : q ≡ 1 [MOD g]) :
    g ∣ q ^ 2 - 1 := by
  have hq1 : 1 < q := hq.one_lt
  have hq2 : 1 ≤ q ^ 2 := by nlinarith
  have hdvdZ : (g : ℤ) ∣ (q : ℤ) - 1 := by
    simpa using Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
  have hdvd_sub : g ∣ q - 1 := Int.natCast_dvd_natCast.mp
    (by rw [Nat.cast_sub hq1.le, Nat.cast_one]; exact hdvdZ)
  have hfac : q ^ 2 - 1 = (q - 1) * (q + 1) := by zify [hq1.le, hq2]; ring
  rw [hfac]; exact dvd_mul_of_dvd_left hdvd_sub (q + 1)

/-- Canonical additive homomorphism from `ZMod (q ^ 2 - 1)` onto `ZMod ((q ^ 2 - 1) / g)`. -/
noncomputable def boseChowlaQuotientHom {g q : ℕ} (hq : IsPrimePow q) (hmod : q ≡ 1 [MOD g]) :
    ZMod (q ^ 2 - 1) →+ ZMod ((q ^ 2 - 1) / g) :=
  (ZMod.castHom (dvd_of_mul_left_eq g (Nat.mul_div_cancel' (dvd_sq_sub_one_of_modEq hq hmod)))
    (ZMod ((q ^ 2 - 1) / g))).toAddMonoidHom

/-- Definitional equality unfolding `boseChowlaQuotientHom`. -/
theorem boseChowlaQuotientHom_def {g q : ℕ} (hq : IsPrimePow q) (hmod : q ≡ 1 [MOD g]) :
    boseChowlaQuotientHom hq hmod =
      (ZMod.castHom
        (dvd_of_mul_left_eq g (Nat.mul_div_cancel' (dvd_sq_sub_one_of_modEq hq hmod)))
        (ZMod ((q ^ 2 - 1) / g))).toAddMonoidHom :=
  rfl

/-- Evaluation formula for `boseChowlaQuotientHom`. -/
@[simp] theorem boseChowlaQuotientHom_apply {g q : ℕ} (hq : IsPrimePow q) (hmod : q ≡ 1 [MOD g])
    (x : ZMod (q ^ 2 - 1)) :
    boseChowlaQuotientHom hq hmod x = ZMod.cast x :=
  rfl

private lemma neZero_quotient_mod {g q : ℕ} (hg : 1 ≤ g) (hq : IsPrimePow q)
    (hmod : q ≡ 1 [MOD g]) :
    0 < (q ^ 2 - 1) / g := by
  have h4 : 4 ≤ q ^ 2 := by nlinarith [hq.one_lt]
  exact Nat.div_pos (Nat.le_of_dvd (by omega) (dvd_sq_sub_one_of_modEq hq hmod)) hg

/-- `boseChowlaQuotientHom hq hmod` is surjective whenever `1 ≤ g`, `IsPrimePow q`, and
`q ≡ 1 [MOD g]`. -/
theorem boseChowlaQuotientHom_surjective {g q : ℕ} (hg : 1 ≤ g) (hq : IsPrimePow q)
    (hmod : q ≡ 1 [MOD g]) :
    Function.Surjective (boseChowlaQuotientHom hq hmod) := by
  have : NeZero ((q ^ 2 - 1) / g) := ⟨(neZero_quotient_mod hg hq hmod).ne'⟩
  intro y; refine ⟨(y.val : ZMod (q ^ 2 - 1)), ?_⟩
  rw [boseChowlaQuotientHom_def]
  simp

/-- The kernel of `boseChowlaQuotientHom hq hmod` equals `boseChowlaSubgroup q g`. -/
theorem boseChowlaQuotientHom_ker {g q : ℕ} (hg : 1 ≤ g) (hq : IsPrimePow q)
    (hmod : q ≡ 1 [MOD g]) :
    (boseChowlaQuotientHom hq hmod).ker = boseChowlaSubgroup q g := by
  have h4 : 4 ≤ q ^ 2 := by nlinarith [hq.one_lt]
  have : NeZero ((q ^ 2 - 1) / g) := ⟨(neZero_quotient_mod hg hq hmod).ne'⟩
  have : NeZero (q ^ 2 - 1) := ⟨by omega⟩
  ext x; rw [AddMonoidHom.mem_ker, mem_boseChowlaSubgroup_iff]
  constructor
  · intro hx
    have hx_val : ((x.val : ℕ) : ZMod ((q ^ 2 - 1) / g)) = 0 := by
      have hcast : boseChowlaQuotientHom hq hmod (x.val : ZMod (q ^ 2 - 1)) =
          ((x.val : ℕ) : ZMod ((q ^ 2 - 1) / g)) := by
        rw [boseChowlaQuotientHom_def]; simp
      rw [ZMod.natCast_zmod_val, hx] at hcast; exact hcast.symm
    rcases (ZMod.natCast_eq_zero_iff x.val ((q ^ 2 - 1) / g)).mp hx_val with ⟨k, hk⟩
    refine ⟨(k : ℤ), ?_⟩
    rw [zsmul_eq_mul, Int.cast_natCast, mul_comm]
    calc (((q ^ 2 - 1) / g : ℕ) : ZMod (q ^ 2 - 1)) * (k : ZMod (q ^ 2 - 1))
        = (((q ^ 2 - 1) / g * k : ℕ) : ZMod (q ^ 2 - 1)) := by push_cast; rfl
      _ = x := by rw [← hk, ZMod.natCast_zmod_val]
  · rintro ⟨k, rfl⟩
    rw [boseChowlaQuotientHom_def, zsmul_eq_mul]
    change (ZMod.castHom
        (dvd_of_mul_left_eq g (Nat.mul_div_cancel' (dvd_sq_sub_one_of_modEq hq hmod)))
        (ZMod ((q ^ 2 - 1) / g)))
      ((k : ZMod (q ^ 2 - 1)) * (((q ^ 2 - 1) / g : ℕ) : ZMod (q ^ 2 - 1))) = 0
    simp only [map_mul, map_natCast, ZMod.natCast_self, mul_zero]

/-- Quotient group `ZMod (q ^ 2 - 1) ⧸ boseChowlaSubgroup q g` is isomorphic to
`ZMod ((q ^ 2 - 1) / g)`. -/
noncomputable def boseChowlaQuotientEquiv {g q : ℕ} (hg : 1 ≤ g) (hq : IsPrimePow q)
    (hmod : q ≡ 1 [MOD g]) :
    (ZMod (q ^ 2 - 1) ⧸ boseChowlaSubgroup q g) ≃+ ZMod ((q ^ 2 - 1) / g) :=
  (QuotientAddGroup.quotientAddEquivOfEq (boseChowlaQuotientHom_ker hg hq hmod)).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (boseChowlaQuotientHom hq hmod)
      (boseChowlaQuotientHom_surjective hg hq hmod))

/-- Definitional equality unfolding `boseChowlaQuotientEquiv`. -/
theorem boseChowlaQuotientEquiv_def {g q : ℕ} (hg : 1 ≤ g) (hq : IsPrimePow q)
    (hmod : q ≡ 1 [MOD g]) :
    boseChowlaQuotientEquiv hg hq hmod =
      (QuotientAddGroup.quotientAddEquivOfEq (boseChowlaQuotientHom_ker hg hq hmod)).symm.trans
        (QuotientAddGroup.quotientKerEquivOfSurjective (boseChowlaQuotientHom hq hmod)
          (boseChowlaQuotientHom_surjective hg hq hmod)) :=
  rfl

/-- Evaluation formula for `boseChowlaQuotientEquiv` on quotient cosets. -/
@[simp] theorem boseChowlaQuotientEquiv_mk {g q : ℕ} (hg : 1 ≤ g) (hq : IsPrimePow q)
    (hmod : q ≡ 1 [MOD g]) (x : ZMod (q ^ 2 - 1)) :
    boseChowlaQuotientEquiv hg hq hmod (QuotientAddGroup.mk x) = ZMod.cast x := by
  rw [boseChowlaQuotientEquiv_def]; rfl

/-- Inverse evaluation formula for `boseChowlaQuotientEquiv`. -/
@[simp] theorem boseChowlaQuotientEquiv_symm_apply {g q : ℕ} (hg : 1 ≤ g) (hq : IsPrimePow q)
    (hmod : q ≡ 1 [MOD g]) (y : ZMod ((q ^ 2 - 1) / g)) :
    (boseChowlaQuotientEquiv hg hq hmod).symm y =
      QuotientAddGroup.mk (y.val : ZMod (q ^ 2 - 1)) := by
  have : NeZero ((q ^ 2 - 1) / g) := ⟨(neZero_quotient_mod hg hq hmod).ne'⟩
  refine (boseChowlaQuotientEquiv hg hq hmod).injective ?_
  rw [AddEquiv.apply_symm_apply, boseChowlaQuotientEquiv_mk]
  rw [← boseChowlaQuotientHom_apply hq hmod, boseChowlaQuotientHom_def]
  simp

/-- Cardinality of `boseChowlaSubgroup q g` equals `g` whenever `1 ≤ g`, `IsPrimePow q`, and
`q ≡ 1 [MOD g]`. -/
theorem natCard_boseChowlaSubgroup {g q : ℕ} (hg : 1 ≤ g) (hq : IsPrimePow q)
    (hmod : q ≡ 1 [MOD g]) :
    Nat.card (boseChowlaSubgroup q g) = g := by
  have hdvd := dvd_sq_sub_one_of_modEq hq hmod
  have h4 : 4 ≤ q ^ 2 := by nlinarith [hq.one_lt]
  have : NeZero (q ^ 2 - 1) := ⟨by omega⟩
  let N := (q ^ 2 - 1) / g
  have hgN : g * N = q ^ 2 - 1 := Nat.mul_div_cancel' hdvd
  have hN_pos : 0 < N := neZero_quotient_mod hg hq hmod
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hcard_quot : Nat.card (ZMod (q ^ 2 - 1) ⧸ boseChowlaSubgroup q g) = N := by
    rw [Nat.card_congr (boseChowlaQuotientEquiv hg hq hmod).toEquiv, Nat.card_zmod]
  have hmul : Nat.card (boseChowlaSubgroup q g) * N = g * N := by
    have h1 := AddSubgroup.card_mul_index (boseChowlaSubgroup q g)
    change Nat.card (boseChowlaSubgroup q g) *
      Nat.card (ZMod (q ^ 2 - 1) ⧸ boseChowlaSubgroup q g) = Nat.card (ZMod (q ^ 2 - 1)) at h1
    rw [hcard_quot, Nat.card_zmod] at h1; rw [h1, hgN]
  exact Nat.eq_of_mul_eq_mul_right hN_pos hmul

/-- Quotient image of `boseChowlaPrimePowSet q` in `ZMod ((q ^ 2 - 1) / g)`. -/
noncomputable def boseChowlaQuotientSet (q g : ℕ) : Finset (ZMod ((q ^ 2 - 1) / g)) := by
  classical
  exact if h : 1 ≤ g ∧ IsPrimePow q ∧ q ≡ 1 [MOD g] then
    (boseChowlaPrimePowSet q).image (boseChowlaQuotientHom h.2.1 h.2.2)
  else ∅

/-- Definitional equality unfolding `boseChowlaQuotientSet`. -/
theorem boseChowlaQuotientSet_def (q g : ℕ) :
    boseChowlaQuotientSet q g = by
      classical
      exact if h : 1 ≤ g ∧ IsPrimePow q ∧ q ≡ 1 [MOD g] then
        (boseChowlaPrimePowSet q).image (boseChowlaQuotientHom h.2.1 h.2.2)
      else ∅ := rfl

private lemma boseChowlaQuotientHom_injOn {g q : ℕ} (hg : 1 ≤ g) (hq : IsPrimePow q)
    (hmod : q ≡ 1 [MOD g]) :
    Set.InjOn (boseChowlaQuotientHom hq hmod) (boseChowlaPrimePowSet q : Set _) := by
  intro a ha b hb hEq
  have hker : a - b ∈ (boseChowlaQuotientHom hq hmod).ker := by
    rw [AddMonoidHom.mem_ker, map_sub, hEq, sub_self]
  rw [boseChowlaQuotientHom_ker hg hq hmod] at hker
  have hsub : a - b ∈ (boseChowlaPrimePowSet q - boseChowlaPrimePowSet q : Finset _) :=
    Finset.mem_sub.mpr ⟨a, ha, b, hb, rfl⟩
  have h0 : a - b ∈ ({0} : Set (ZMod (q ^ 2 - 1))) := by
    rw [← boseChowla_sub_inter_subgroup_eq_zero hg hq hmod]; exact ⟨hsub, hker⟩
  exact sub_eq_zero.mp h0

/-- Cardinality of `boseChowlaQuotientSet q g` equals `q`. -/
theorem card_boseChowlaQuotientSet {g q : ℕ} (hg : 1 ≤ g) (hq : IsPrimePow q)
    (hmod : q ≡ 1 [MOD g]) :
    #(boseChowlaQuotientSet q g) = q := by
  classical
  have hcond : 1 ≤ g ∧ IsPrimePow q ∧ q ≡ 1 [MOD g] := ⟨hg, hq, hmod⟩
  rw [boseChowlaQuotientSet_def]; split_ifs
  rw [Finset.card_image_of_injOn (boseChowlaQuotientHom_injOn hg hq hmod),
    card_boseChowlaPrimePowSet hq]

/-- Every nonzero element `d : ZMod ((q ^ 2 - 1) / g)` has at most `g` difference
representations in `boseChowlaQuotientSet q g`. -/
theorem diffRep_boseChowlaQuotientSet_le {g q : ℕ} (hg : 1 ≤ g) (hq : IsPrimePow q)
    (hmod : q ≡ 1 [MOD g]) {d : ZMod ((q ^ 2 - 1) / g)} (hd : d ≠ 0) :
    diffRep (boseChowlaQuotientSet q g) d ≤ g := by
  classical
  have hcond : 1 ≤ g ∧ IsPrimePow q ∧ q ≡ 1 [MOD g] := ⟨hg, hq, hmod⟩
  have h4 : 4 ≤ q ^ 2 := by nlinarith [hq.one_lt]
  have : NeZero (q ^ 2 - 1) := ⟨by omega⟩
  let φ := boseChowlaQuotientHom hq hmod; let B := boseChowlaPrimePowSet q
  have hA_eq : boseChowlaQuotientSet q g = B.image φ := by
    rw [boseChowlaQuotientSet_def]; split_ifs; rfl
  have hinj := boseChowlaQuotientHom_injOn hg hq hmod
  rw [diffRep_eq_card_filter, hA_eq]
  have hbij : #(((B.image φ) ×ˢ (B.image φ)).filter fun p ↦ p.1 - p.2 = d) =
      #((B ×ˢ B).filter fun p ↦ φ (p.1 - p.2) = d) := by
    symm
    refine Finset.card_nbij (fun p ↦ (φ p.1, φ p.2)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hab ⊢
      exact ⟨⟨Finset.mem_image_of_mem φ hab.1.1, Finset.mem_image_of_mem φ hab.1.2⟩,
        by rw [← map_sub, hab.2]⟩
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at h₁ h₂
      rcases Prod.mk.inj hEq with ⟨h1, h2⟩
      exact Prod.ext (hinj h₁.1.1 h₂.1.1 h1) (hinj h₁.1.2 h₂.1.2 h2)
    · rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hxy ⊢
      rcases hxy with ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hsub⟩
      exact ⟨(a, b), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mk_mem_product ha hb, by rw [map_sub, hsub]⟩), rfl⟩
  rw [hbij]
  obtain ⟨d₀, hd₀⟩ := boseChowlaQuotientHom_surjective hg hq hmod d
  let H_fin : Finset (ZMod (q ^ 2 - 1)) := Finset.univ.filter (· ∈ boseChowlaSubgroup q g)
  have hH_card : #H_fin = g := by
    have heq : (H_fin : Set (ZMod (q ^ 2 - 1))) = (boseChowlaSubgroup q g : Set _) := by
      ext x; simp [H_fin]
    rw [← Set.ncard_coe_finset, heq, ← Nat.card_coe_set_eq]
    exact natCard_boseChowlaSubgroup hg hq hmod
  have hsub_union : (B ×ˢ B).filter (fun p ↦ φ (p.1 - p.2) = d) ⊆
      H_fin.biUnion fun h ↦ (B ×ˢ B).filter fun p ↦ p.1 - p.2 = d₀ + h := by
    rintro ⟨a, b⟩ hab; rw [Finset.mem_filter] at hab
    have hker : a - b - d₀ ∈ φ.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, hab.2, hd₀, sub_self]
    rw [boseChowlaQuotientHom_ker hg hq hmod] at hker
    exact Finset.mem_biUnion.mpr ⟨a - b - d₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hker⟩,
      Finset.mem_filter.mpr ⟨hab.1, by ring⟩⟩
  have hSidon := (isAddSidon_coe_iff_forall_ne_zero_diffRep_le_one B).mp
    (isAddSidon_boseChowlaPrimePowSet hq)
  calc #((B ×ˢ B).filter fun p ↦ φ (p.1 - p.2) = d)
      ≤ #(H_fin.biUnion fun h ↦ (B ×ˢ B).filter fun p ↦ p.1 - p.2 = d₀ + h) :=
        Finset.card_le_card hsub_union
    _ ≤ ∑ h ∈ H_fin, #((B ×ˢ B).filter fun p ↦ p.1 - p.2 = d₀ + h) := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ H_fin, 1 := Finset.sum_le_sum fun h hh ↦ by
        have hker : h ∈ φ.ker :=
          (boseChowlaQuotientHom_ker hg hq hmod).symm ▸ (Finset.mem_filter.mp hh).2
        have hne0 : d₀ + h ≠ 0 := fun h0 ↦ by
          have : φ (d₀ + h) = 0 := by rw [h0, map_zero]
          rw [map_add, hd₀, AddMonoidHom.mem_ker.mp hker, add_zero] at this; exact hd this
        rw [← diffRep_eq_card_filter]; exact hSidon (d₀ + h) hne0
    _ = g := by simpa using hH_card

/-- Integer lift of `boseChowlaQuotientSet q g` into `{1, ..., (q ^ 2 - 1) / g} ⊆ ℤ`. -/
noncomputable def boseChowlaIntSet (q g : ℕ) : Finset ℤ :=
  (boseChowlaQuotientSet q g).image fun z : ZMod ((q ^ 2 - 1) / g) ↦ (z.val : ℤ) + 1

/-- Definitional equality unfolding `boseChowlaIntSet`. -/
theorem boseChowlaIntSet_def (q g : ℕ) :
    boseChowlaIntSet q g =
      (boseChowlaQuotientSet q g).image fun z : ZMod ((q ^ 2 - 1) / g) ↦ (z.val : ℤ) + 1 := rfl

/-- Cardinality of `boseChowlaIntSet q g` equals `q` whenever `1 ≤ g`, `IsPrimePow q`, and
`q ≡ 1 [MOD g]`. -/
theorem card_boseChowlaIntSet {g q : ℕ} (hg : 1 ≤ g) (hq : IsPrimePow q)
    (hmod : q ≡ 1 [MOD g]) :
    #(boseChowlaIntSet q g) = q := by
  have : NeZero ((q ^ 2 - 1) / g) := ⟨(neZero_quotient_mod hg hq hmod).ne'⟩
  have hinj : Function.Injective fun z : ZMod ((q ^ 2 - 1) / g) ↦ (z.val : ℤ) + 1 :=
    fun _ _ hEq ↦ ZMod.val_injective _ (Int.ofNat.inj (add_right_cancel hEq))
  rw [boseChowlaIntSet_def, Finset.card_image_of_injective _ hinj,
    card_boseChowlaQuotientSet hg hq hmod]

/-- Whenever `1 ≤ g`, `q` is a prime power with `q ≡ 1 [MOD g]`, and `(q ^ 2 - 1) / g ≤ n`,
`boseChowlaIntSet q g` is a `g`-bounded-difference subset of `{1, ..., n}`. -/
theorem isBoundedDiffSet_boseChowlaIntSet {g q n : ℕ} (hg : 1 ≤ g) (hq : IsPrimePow q)
    (hmod : q ≡ 1 [MOD g]) (hn : (q ^ 2 - 1) / g ≤ n) :
    IsBoundedDiffSet g (Set.Icc (1 : ℤ) n) (boseChowlaIntSet q g) := by
  let N := (q ^ 2 - 1) / g
  have hN_pos : 0 < N := neZero_quotient_mod hg hq hmod
  have : NeZero N := ⟨hN_pos.ne'⟩
  rw [isBoundedDiffSet_iff]
  have hsubN : ∀ a ∈ boseChowlaIntSet q g, 1 ≤ a ∧ a ≤ (N : ℤ) := by
    intro a ha; rw [boseChowlaIntSet_def, Finset.mem_image] at ha
    rcases ha with ⟨z, _, rfl⟩; have := ZMod.val_lt z; omega
  have hsub : (boseChowlaIntSet q g : Set ℤ) ⊆ Set.Icc (1 : ℤ) n := fun a ha ↦ by
    have := hsubN a ha; exact ⟨this.1, this.2.trans (by exact_mod_cast hn)⟩
  refine ⟨hsub, fun x hx ↦ ?_⟩
  by_cases hdvd_x : (N : ℤ) ∣ x
  · have hzero : diffRep (boseChowlaIntSet q g) x = 0 := by
      rw [diffRep_eq_zero_iff]; intro a ha b hb hEq
      have haN := hsubN a ha; have hbN := hsubN b hb
      rcases hdvd_x with ⟨k, rfl⟩
      have hk0 : k ≠ 0 := fun hk ↦ hx (by simp [hk])
      rcases lt_or_gt_of_ne hk0 with hneg | hpos
      · have : (N : ℤ) * k ≤ -N := by nlinarith
        omega
      · have : (N : ℤ) ≤ (N : ℤ) * k := by nlinarith
        omega
    rw [hzero]; exact Nat.zero_le g
  · have hx_mod : (x : ZMod N) ≠ 0 := fun h0 ↦
      hdvd_x ((ZMod.intCast_zmod_eq_zero_iff_dvd x N).mp h0)
    rw [diffRep_eq_card_filter]; let B_N := boseChowlaQuotientSet q g
    have hcard_le : #((boseChowlaIntSet q g ×ˢ boseChowlaIntSet q g).filter fun p ↦ p.1 - p.2 = x) ≤
        #((B_N ×ˢ B_N).filter fun p ↦ p.1 - p.2 = (x : ZMod N)) := by
      refine Finset.card_le_card_of_injOn
        (fun p ↦ (((p.1 - 1 : ℤ) : ZMod N), ((p.2 - 1 : ℤ) : ZMod N))) ?_ ?_
      · rintro ⟨a, b⟩ hab
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, boseChowlaIntSet_def,
          Finset.mem_image] at hab ⊢
        rcases hab with ⟨⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, rfl⟩⟩, hdiff⟩
        have hz₁_eq : ((((z₁.val : ℤ) + 1) - 1 : ℤ) : ZMod N) = z₁ := by push_cast; simp
        have hz₂_eq : ((((z₂.val : ℤ) + 1) - 1 : ℤ) : ZMod N) = z₂ := by push_cast; simp
        refine ⟨⟨hz₁_eq.symm ▸ hz₁, hz₂_eq.symm ▸ hz₂⟩, ?_⟩
        rw [hz₁_eq, hz₂_eq, ← hdiff]; push_cast; simp [sub_eq_add_neg]
      · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, boseChowlaIntSet_def,
          Finset.mem_image] at h₁ h₂
        rcases h₁ with ⟨⟨⟨z₁, _, rfl⟩, ⟨w₁, _, rfl⟩⟩, _⟩
        rcases h₂ with ⟨⟨⟨z₂, _, rfl⟩, ⟨w₂, _, rfl⟩⟩, _⟩
        rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        have hz12 : z₁ = z₂ := by
          simpa using (h1 : ((((z₁.val : ℤ) + 1) - 1 : ℤ) : ZMod N) =
            ((((z₂.val : ℤ) + 1) - 1 : ℤ) : ZMod N))
        have hw12 : w₁ = w₂ := by
          simpa using (h2 : ((((w₁.val : ℤ) + 1) - 1 : ℤ) : ZMod N) =
            ((((w₂.val : ℤ) + 1) - 1 : ℤ) : ZMod N))
        rw [hz12, hw12]
    calc #((boseChowlaIntSet q g ×ˢ boseChowlaIntSet q g).filter fun p ↦ p.1 - p.2 = x)
        ≤ #((B_N ×ˢ B_N).filter fun p ↦ p.1 - p.2 = (x : ZMod N)) := hcard_le
      _ = diffRep B_N (x : ZMod N) := (diffRep_eq_card_filter B_N (x : ZMod N)).symm
      _ ≤ g := diffRep_boseChowlaQuotientSet_le hg hq hmod hx_mod

/-- Bose–Chowla lower bound on `alphaInt g n` from any prime power `q ≡ 1 [MOD g]` with
`(q ^ 2 - 1) / g ≤ n`. -/
theorem le_alphaInt_of_isPrimePow_modEq {g q n : ℕ} (hg : 1 ≤ g) (hq : IsPrimePow q)
    (hmod : q ≡ 1 [MOD g]) (hn : (q ^ 2 - 1) / g ≤ n) :
    q ≤ alphaInt g n := by
  calc q = #(boseChowlaIntSet q g) := (card_boseChowlaIntSet hg hq hmod).symm
    _ ≤ alphaInt g n := card_le_alphaInt (isBoundedDiffSet_boseChowlaIntSet hg hq hmod hn)

end BoseChowlaAndQuotient

end Papers.arxiv_2501_11736
