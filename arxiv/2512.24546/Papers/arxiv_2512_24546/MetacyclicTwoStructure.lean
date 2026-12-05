module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuto Nogata, "Non-isomorphic metacyclic
   $p$-groups of split type with the same group zeta function", arXiv:2512.24546,
   https://arxiv.org/abs/2512.24546v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.Semidihedral
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.Metacyclic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import PaperLib.GroupTheory.PGroup.AgemoOhm
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.SpecificGroups.Dihedral
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Berkovich Structure and Subgroup Numbers of Finite Metacyclic 2-Groups

This module formalizes Fact 2.9 (`fac:metacyclic-2-RG-quotient`, Berkovich 2011) of Nogata
(`arXiv:2512.24546`) in full generality for arbitrary finite metacyclic $2$-groups, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2512_24546.omegaTwoSet`: the $2^i$-torsion subset
  $\Omega_i(G) = \{x \in G \mid x^{2^i} = 1\}$.
* `Papers.arxiv_2512_24546.berkovichW`: the invariant
  $w = \max\{i \ge 0 \mid |\Omega_i(G)| = 2^{2i}\}$, with `berkovichW_spec`.
* `Papers.arxiv_2512_24546.berkovichR`, `Papers.arxiv_2512_24546.berkovichRSubgroup`:
  the subset $R = \Omega_w(G)$ and its canonical normal subgroup structure for finite metacyclic
  $2$-groups, with `coe_berkovichRSubgroup`, `berkovichRSubgroup_normal`, and
  `natCard_berkovichRSubgroup`.
* `Papers.arxiv_2512_24546.metacyclic_two_quotient_berkovichR`: Fact 2.9, classifying $G / R$
  as trivial, cyclic $\mathbb{Z}_{2^c}$ ($c \ge 1$), $D_{2^c}$ ($c \ge 3$), $Q_{2^c}$ ($c \ge 3$),
  or $\mathrm{SD}_{2^c}$ ($c \ge 4$).

## Source correspondence

* `main.tex` (`arXiv:2512.24546`):
  * Section 2, Fact 2.9: `omegaTwoSet`, `berkovichW`,
    `berkovichR`, `berkovichRSubgroup`, `metacyclic_two_quotient_berkovichR`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24546

/-! ### 1. The Torsion Sets `omegaTwoSet`, Invariant `berkovichW`, and Basic Counting Lemmas -/

/-- The subset $\Omega_i(G) = \{x \in G \mid x^{2^i} = 1\}$ of elements of order dividing $2^i$. -/
def omegaTwoSet (G : Type*) [Group G] (i : ℕ) : Set G :=
  {x : G | x ^ (2 ^ i) = 1}

/-- Unfolding equation for `omegaTwoSet`. -/
theorem omegaTwoSet_def (G : Type*) [Group G] (i : ℕ) :
    omegaTwoSet G i = {x : G | x ^ (2 ^ i) = 1} := by
  rfl

/-- Membership characterization for `omegaTwoSet`. -/
@[simp]
theorem mem_omegaTwoSet_iff {G : Type*} [Group G] {i : ℕ} {x : G} :
    x ∈ omegaTwoSet G i ↔ x ^ (2 ^ i) = 1 := by
  rfl

private theorem ncard_coe_subgroup {G : Type*} [Group G] (H : Subgroup G) :
    (H : Set G).ncard = Nat.card H := (Nat.card_coe_set_eq (H : Set G)).symm

private theorem pow_natCard_eq_one {G : Type*} [Group G] (x : G) :
    x ^ Nat.card G = 1 := orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard x)

private theorem exists_pow_lt_of_mem_zpowers {G : Type*} [Group G] {a g : G} {N : ℕ}
    (hord : orderOf a = N) (hpos : 0 < N) (hg : g ∈ Subgroup.zpowers a) :
    ∃ x < N, g = a ^ x := by
  obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hN : (0 : ℤ) < N := Nat.cast_pos.mpr hpos
  refine ⟨(r % (N : ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg r hN.ne')).mpr (Int.emod_lt_of_pos r hN), ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg r hN.ne')]
  have := zpow_mod_orderOf a r; rw [hord] at this; exact this.symm

private theorem omegaTwoSet_zero (G : Type*) [Group G] : omegaTwoSet G 0 = {1} := by ext x; simp

private theorem omegaTwoSet_ncard_zero (G : Type*) [Group G] : (omegaTwoSet G 0).ncard = 1 := by
  rw [omegaTwoSet_zero, Set.ncard_singleton]

theorem omegaTwoSet_mono {G : Type*} [Group G] {i j : ℕ} (hij : i ≤ j) :
    omegaTwoSet G i ⊆ omegaTwoSet G j := fun x hx ↦ by
  rw [mem_omegaTwoSet_iff] at hx ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij; rw [pow_add, pow_mul, hx, one_pow]

theorem omegaTwoSet_ncard_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (i : ℕ) : (omegaTwoSet G₁ i).ncard = (omegaTwoSet G₂ i).ncard :=
  Set.ncard_congr (fun x _ ↦ e x)
    (fun _ hx ↦ by rw [mem_omegaTwoSet_iff] at hx ⊢; rw [← map_pow, hx, map_one])
    (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, by rw [mem_omegaTwoSet_iff] at hy ⊢; rw [← map_pow, hy, map_one],
      e.apply_symm_apply y⟩)

private theorem berkovichW_finset_nonempty (G : Type*) [Group G] :
    ({i ∈ Finset.range (Nat.card G + 1) |
      (omegaTwoSet G i).ncard = 2 ^ (2 * i)} : Finset ℕ).Nonempty :=
  ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), by simp [omegaTwoSet_ncard_zero]⟩⟩

/-- The Berkovich invariant $w(G) = \max\{i \ge 0 \mid |\Omega_i(G)| = 2^{2i}\}$ of a finite
group `G`. -/
noncomputable def berkovichW (G : Type*) [Group G] : ℕ := by
  classical
  exact ({i ∈ Finset.range (Nat.card G + 1) |
    (omegaTwoSet G i).ncard = 2 ^ (2 * i)} : Finset ℕ).max' (berkovichW_finset_nonempty G)

/-- Characterization of `berkovichW`: $|\Omega_{w}(G)| = 2^{2w}$ and every $i$ with
$|\Omega_i(G)| = 2^{2i}$ satisfies $i \le w$. -/
theorem berkovichW_spec (G : Type*) [Group G] [Finite G] :
    (omegaTwoSet G (berkovichW G)).ncard = 2 ^ (2 * berkovichW G) ∧
    ∀ i, (omegaTwoSet G i).ncard = 2 ^ (2 * i) → i ≤ berkovichW G := by
  classical
  set S : Finset ℕ :=
    {i ∈ Finset.range (Nat.card G + 1) | (omegaTwoSet G i).ncard = 2 ^ (2 * i)}
  refine ⟨(Finset.mem_filter.mp (Finset.max'_mem S (berkovichW_finset_nonempty G))).2,
    fun i hi ↦ ?_⟩
  have h1 : i < 2 ^ i := Nat.lt_two_pow_self
  have h2 : 2 ^ i ≤ 2 ^ (2 * i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : (omegaTwoSet G i).ncard ≤ Nat.card G := by
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ (omegaTwoSet G i))
  exact Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi⟩)

private theorem berkovichW_congr {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (e : G₁ ≃* G₂) : berkovichW G₁ = berkovichW G₂ :=
  le_antisymm
    ((berkovichW_spec G₂).2 _ (by rw [← omegaTwoSet_ncard_congr e]; exact (berkovichW_spec G₁).1))
    ((berkovichW_spec G₁).2 _ (by rw [omegaTwoSet_ncard_congr e]; exact (berkovichW_spec G₂).1))

private theorem berkovichW_eq_zero_of_forall_pos {G : Type*} [Group G] [Finite G]
    (h : ∀ i ≥ 1, (omegaTwoSet G i).ncard ≠ 2 ^ (2 * i)) : berkovichW G = 0 := by
  by_contra hne; exact h (berkovichW G) (Nat.pos_of_ne_zero hne) (berkovichW_spec G).1

/-- The Berkovich subset $R(G) = \Omega_{w(G)}(G)$ of a finite group `G`. -/
noncomputable def berkovichR (G : Type*) [Group G] : Set G :=
  omegaTwoSet G (berkovichW G)

/-- Unfolding equation for `berkovichR`. -/
theorem berkovichR_def (G : Type*) [Group G] :
    berkovichR G = omegaTwoSet G (berkovichW G) := by
  unfold berkovichR
  rfl

/-- Membership characterization for `berkovichR`. -/
@[simp]
theorem mem_berkovichR_iff {G : Type*} [Group G] {x : G} :
    x ∈ berkovichR G ↔ x ^ (2 ^ berkovichW G) = 1 := Iff.rfl

theorem ncard_preimage_quotient {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (S : Set (G ⧸ N)) :
    ((QuotientGroup.mk' N) ⁻¹' S).ncard = Nat.card N * S.ncard := by
  classical
  have : Fintype G := Fintype.ofFinite G; have : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  have : Fintype N := Fintype.ofFinite N
  let sec := Function.surjInv (QuotientGroup.mk'_surjective N)
  have hsec : ∀ q, QuotientGroup.mk' N (sec q) = q := Function.surjInv_eq _
  have hmk1 : ∀ n : N, QuotientGroup.mk' N n.1 = 1 := fun n ↦ (QuotientGroup.eq_one_iff _).mpr n.2
  let e : {x : G // QuotientGroup.mk' N x ∈ S} ≃ N × {q : G ⧸ N // q ∈ S} :=
    { toFun := fun x ↦ (⟨(sec (QuotientGroup.mk' N x.1))⁻¹ * x.1, by
        rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' N _ = 1
        rw [map_mul, map_inv, hsec, inv_mul_cancel]⟩, ⟨QuotientGroup.mk' N x.1, x.2⟩)
      invFun := fun p ↦ ⟨sec p.2.1 * p.1.1, by rw [map_mul, hsec, hmk1 p.1, mul_one]; exact p.2.2⟩
      left_inv := fun x ↦ Subtype.ext (mul_inv_cancel_left _ _)
      right_inv := fun ⟨n, q⟩ ↦ by
        have hmk : QuotientGroup.mk' N (sec q.1 * n.1) = q.1 := by
          rw [map_mul, hsec, hmk1 n, mul_one]
        exact Prod.ext (Subtype.ext (by simp [hmk])) (Subtype.ext hmk) }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq (s := S), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card (α := N), Nat.card_eq_fintype_card (α := {q : G ⧸ N // q ∈ S})]
  exact (Fintype.card_congr e).trans (Fintype.card_prod _ _)

private theorem exists_subgroup_of_four_involutions {G : Type*} [Group G] {z t : G}
    (_hz : z ^ 2 = 1) (ht : t ^ 2 = 1) (hz1 : z ≠ 1) (ht1 : t ≠ 1) (htz : t ≠ z)
    (hcomm : Commute z t) (heq : omegaTwoSet G 1 = {1, z, t, z * t}) :
    ∃ W : Subgroup G, (W : Set G) = omegaTwoSet G 1 ∧ Nat.card W = 4 := by
  have hcomm_all : ∀ x ∈ omegaTwoSet G 1, ∀ y ∈ omegaTwoSet G 1, Commute x y := by
    intro x hx y hy; rw [heq] at hx hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | hx | hx | hx <;> rcases hy with rfl | hy | hy | hy <;>
      (try simp only [hx]) <;> (try simp only [hy])
    · exact Commute.refl _
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact Commute.refl _
    · exact hcomm
    · exact (Commute.refl z).mul_right hcomm
    · exact Commute.one_right _
    · exact hcomm.symm
    · exact Commute.refl _
    · exact hcomm.symm.mul_right (Commute.refl t)
    · exact Commute.one_right _
    · exact (Commute.refl z).mul_left hcomm.symm
    · exact hcomm.mul_left (Commute.refl t)
    · exact Commute.refl _
  let W : Subgroup G :=
    { carrier := omegaTwoSet G 1, one_mem' := by simp
      mul_mem' := fun {x y} hx hy ↦ by
        have hc := hcomm_all x hx y hy
        rw [mem_omegaTwoSet_iff, pow_one] at hx hy ⊢; rw [hc.mul_pow, hx, hy, one_mul]
      inv_mem' := fun {x} hx ↦ by rw [mem_omegaTwoSet_iff] at hx ⊢; rw [inv_pow, hx, inv_one] }
  refine ⟨W, rfl, ?_⟩
  rw [← ncard_coe_subgroup]; change (omegaTwoSet G 1).ncard = 4; rw [heq]
  have htmul : t * t = 1 := by simpa [sq] using ht
  have h1 : (1 : G) ≠ z * t := fun h ↦ htz (by
    have := congrArg (· * t) h; simp only [one_mul, mul_assoc, htmul, mul_one] at this; exact this)
  have h2 : z ≠ z * t := fun h ↦ ht1 (mul_left_cancel (a := z) (h.symm.trans (mul_one z).symm))
  have h3 : t ≠ z * t := fun h ↦ hz1 (mul_right_cancel (b := t) (h.symm.trans (one_mul t).symm))
  rw [Set.ncard_insert_of_notMem (by simp [hz1.symm, ht1.symm, h1]),
    Set.ncard_insert_of_notMem (by simp [htz.symm, h2]),
    Set.ncard_insert_of_notMem (by simp [h3]), Set.ncard_singleton]

/-! ### 2. Concrete Computations for Cyclic, Dihedral, Quaternion, Semidihedral, and Modular -/

private theorem omegaTwoSet_ncard_zmod (c i : ℕ) :
    (omegaTwoSet (Multiplicative (ZMod (2 ^ c))) i).ncard = 2 ^ min i c := by
  have : NeZero (2 ^ c) := ⟨pow_ne_zero c (by norm_num)⟩
  by_cases hic : i ≤ c
  · rw [min_eq_left hic]
    let f : Fin (2 ^ i) → Multiplicative (ZMod (2 ^ c)) :=
      fun q ↦ Multiplicative.ofAdd ((q.1 * 2 ^ (c - i) : ℕ) : ZMod (2 ^ c))
    have hsplit : 2 ^ i * 2 ^ (c - i) = 2 ^ c := by rw [← pow_add, Nat.add_sub_cancel' hic]
    have hrange : omegaTwoSet (Multiplicative (ZMod (2 ^ c))) i = Set.range f := by
      ext x; simp only [mem_omegaTwoSet_iff, Set.mem_range]
      refine ⟨fun hx ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
      · have hsmul : (2 ^ i : ℕ) • Multiplicative.toAdd x = 0 := by
          simpa [← ofAdd_nsmul] using congrArg Multiplicative.toAdd hx
        have hdvd : 2 ^ c ∣ 2 ^ i * (Multiplicative.toAdd x).val := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
          exact hsmul
        have hdvd2 : 2 ^ i * 2 ^ (c - i) ∣ 2 ^ i * (Multiplicative.toAdd x).val :=
          hsplit.symm ▸ hdvd
        have hdvd' : 2 ^ (c - i) ∣ (Multiplicative.toAdd x).val :=
          (mul_dvd_mul_iff_left (pow_ne_zero i (by norm_num : 2 ≠ 0))).mp hdvd2
        refine ⟨⟨(Multiplicative.toAdd x).val / 2 ^ (c - i), Nat.div_lt_of_lt_mul (by
          rw [mul_comm, hsplit]; exact ZMod.val_lt _)⟩, ?_⟩
        change Multiplicative.ofAdd (((Multiplicative.toAdd x).val / 2 ^ (c - i) *
          2 ^ (c - i) : ℕ) : ZMod (2 ^ c)) = x
        rw [Nat.div_mul_cancel hdvd', ZMod.natCast_zmod_val, ofAdd_toAdd]
      · rw [← hq]; change Multiplicative.ofAdd ((2 ^ i : ℕ) •
          ((q.1 * 2 ^ (c - i) : ℕ) : ZMod (2 ^ c))) = 1
        rw [nsmul_eq_mul, ← Nat.cast_mul, show 2 ^ i * (q.1 * 2 ^ (c - i)) = 2 ^ c * q.1 by
          rw [← hsplit]; ring, Nat.cast_mul, ZMod.natCast_self, zero_mul]; rfl
    have hinj : Function.Injective f := fun p q hpq ↦ Fin.ext <| by
      have hv := congrArg (fun z ↦ (Multiplicative.toAdd z).val) hpq
      have hlt : ∀ r : Fin (2 ^ i), r.1 * 2 ^ (c - i) < 2 ^ c := fun r ↦
        hsplit ▸ Nat.mul_lt_mul_of_pos_right r.2 (pow_pos (by norm_num) _)
      dsimp only [f] at hv; simp only [toAdd_ofAdd, ZMod.val_natCast_of_lt (hlt p),
        ZMod.val_natCast_of_lt (hlt q)] at hv
      exact Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num) _) hv
    rw [hrange, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]
  · have hci : c ≤ i := Nat.le_of_not_le hic
    rw [min_eq_right hci, show omegaTwoSet (Multiplicative (ZMod (2 ^ c))) i = Set.univ from by
      ext x; simp only [mem_omegaTwoSet_iff, Set.mem_univ, iff_true]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hci
      have hcard : Nat.card (Multiplicative (ZMod (2 ^ c))) = 2 ^ c := by
        simp [Nat.card_eq_fintype_card, ZMod.card]
      have hx_pow : x ^ (2 ^ c) = 1 := by
        have := pow_natCard_eq_one x
        rwa [hcard] at this
      rw [pow_add, pow_mul, hx_pow, one_pow],
      Set.ncard_univ, Nat.card_eq_fintype_card]; simp [ZMod.card]

private theorem berkovichW_zmod_eq_zero (c : ℕ) :
    berkovichW (Multiplicative (ZMod (2 ^ c))) = 0 :=
  berkovichW_eq_zero_of_forall_pos fun i hi ↦ by
    rw [omegaTwoSet_ncard_zmod]
    exact (Nat.pow_lt_pow_right (by norm_num) (by omega : min i c < 2 * i)).ne

theorem nonempty_mulEquiv_zmod_of_isCyclic {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {n : ℕ} (hcard : Nat.card G = n) :
    Nonempty (G ≃* Multiplicative (ZMod n)) := by
  have : NeZero n := ⟨by rw [← hcard]; exact Nat.card_pos.ne'⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = n := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  let φ : Multiplicative (ZMod n) →* G :=
    { toFun := fun x ↦ g ^ (Multiplicative.toAdd x).val, map_one' := by simp
      map_mul' := fun x y ↦ by
        change g ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val = _
        rw [ZMod.val_add]
        conv_lhs => arg 2; arg 2; rw [← hord]
        rw [pow_mod_orderOf, pow_add] }
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    have hmod := pow_inj_mod.mp hxy
    rw [hord, Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
    exact Multiplicative.toAdd.injective (ZMod.val_injective n hmod)
  have : Fintype G := Fintype.ofFinite G
  exact ⟨(MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
    rw [Fintype.card_multiplicative, ZMod.card, ← Nat.card_eq_fintype_card, hcard]⟩)).symm⟩

theorem omegaTwoSet_ncard_of_isCyclic_two_pow {G : Type*} [Group G] [Finite G]
    [IsCyclic G] {c : ℕ} (hcard : Nat.card G = 2 ^ c) (i : ℕ) :
    (omegaTwoSet G i).ncard = 2 ^ min i c := by
  obtain ⟨e⟩ := nonempty_mulEquiv_zmod_of_isCyclic hcard
  rw [omegaTwoSet_ncard_congr e, omegaTwoSet_ncard_zmod]


private theorem not_two_pow_add_eq_two_pow_two_mul {m i : ℕ} (hm : 2 ≤ m) (hi : 1 ≤ i) :
    2 ^ m + 2 ^ min i m ≠ 2 ^ (2 * i) := by
  by_cases him : i < m
  · rw [min_eq_left him.le]; intro heq
    rw [show 2 ^ m + 2 ^ i = 2 ^ i * (2 ^ (m - i) + 1) by
      rw [mul_add, mul_one, ← pow_add, Nat.add_sub_cancel' him.le],
      show 2 ^ (2 * i) = 2 ^ i * 2 ^ i by rw [← pow_add, two_mul]] at heq
    have h3 := Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) i) heq
    exact Nat.not_even_iff_odd.mpr
      (h3 ▸ Even.add_one (Even.pow_of_ne_zero even_two (by omega)))
      (Even.pow_of_ne_zero even_two (by omega))
  · rw [min_eq_right (Nat.le_of_not_lt him)]; intro heq
    rw [show 2 ^ m + 2 ^ m = 2 ^ (m + 1) by ring] at heq
    have := Nat.pow_right_injective (by norm_num) heq; omega

private theorem berkovichW_eq_zero_of_cyclic_index_two {G : Type*} [Group G] [Finite G]
    (A : Subgroup G) [IsCyclic A] {m : ℕ} (hm : 2 ≤ m)
    (hA_card : Nat.card A = 2 ^ m) (hA_idx : A.index = 2)
    (h1 : (omegaTwoSet G 1).ncard ≠ 4) (h4 : ∀ g : G, g ∉ A → g ^ 4 = 1) :
    berkovichW G = 0 := berkovichW_eq_zero_of_forall_pos fun i hi ↦ by
  by_cases hi1 : i = 1
  · subst hi1; simpa using h1
  · have hunion : omegaTwoSet G i =
        (Subtype.val '' omegaTwoSet A i) ∪ (Set.univ \ (A : Set G)) := by
      ext g; simp only [mem_omegaTwoSet_iff, Set.mem_union, Set.mem_image, Set.mem_sdiff,
        Set.mem_univ, true_and, SetLike.mem_coe]
      by_cases hg : g ∈ A
      · exact ⟨fun h ↦ Or.inl ⟨⟨g, hg⟩, Subtype.ext h, rfl⟩,
          fun h ↦ h.elim (fun ⟨_, hx, hx'⟩ ↦ hx' ▸ congrArg Subtype.val hx) (absurd hg)⟩
      · simp only [hg, not_false_eq_true, or_true, iff_true]
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
        rw [show 2 ^ (2 + r) = 4 * 2 ^ r by rw [pow_add]; norm_num, pow_mul, h4 g hg, one_pow]
    have hdisj : Disjoint (Subtype.val '' omegaTwoSet A i) (Set.univ \ (A : Set G)) :=
      Set.disjoint_left.mpr fun _ ⟨⟨_, hx⟩, _, rfl⟩ ⟨_, hna⟩ ↦ hna hx
    have hG_card : Nat.card G = 2 * 2 ^ m := by
      have h := A.card_mul_index; rw [hA_card, hA_idx] at h; omega
    have hcomp : (Set.univ \ (A : Set G)).ncard = 2 ^ m := by
      rw [Set.ncard_sdiff (Set.subset_univ _), Set.ncard_univ, ncard_coe_subgroup, hG_card, hA_card]
      omega
    rw [hunion, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Subtype.val_injective,
      omegaTwoSet_ncard_of_isCyclic_two_pow hA_card i, hcomp, add_comm]
    exact not_two_pow_add_eq_two_pow_two_mul hm hi

private theorem berkovichW_dihedral_eq_zero {c : ℕ} (hc : 3 ≤ c) :
    berkovichW (DihedralGroup (2 ^ (c - 1))) = 0 := by
  have hm : 2 ≤ c - 1 := by omega
  have h1 : (omegaTwoSet (DihedralGroup (2 ^ (c - 1))) 1).ncard = 2 ^ (c - 1) + 2 := by
    rw [← Nat.card_coe_set_eq]
    have h := DihedralGroup.natCard_sq_eq_one_even (m := 2 ^ (c - 2)) (by positivity)
    rwa [← show 2 ^ (c - 1) = 2 * 2 ^ (c - 2) by
      rw [show c - 1 = (c - 2) + 1 by omega, pow_succ']] at h
  refine berkovichW_eq_zero_of_cyclic_index_two (TauCeti.dihedralRotations (2 ^ (c - 1))) hm
    (TauCeti.card_dihedralRotations _) (TauCeti.index_dihedralRotations _) ?_ fun g hg ↦ ?_
  · rw [h1]; have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm; norm_num at this; omega
  · cases g with
    | r j => exact absurd (TauCeti.r_mem_dihedralRotations j) hg
    | sr j =>
      have hsq : (DihedralGroup.sr j : DihedralGroup (2 ^ (c - 1))) ^ 2 = 1 := by
        rw [sq]; change DihedralGroup.r (j - j) = DihedralGroup.r 0; rw [sub_self]
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsq, one_pow]

private theorem berkovichW_quaternion_eq_zero {c : ℕ} (hc : 3 ≤ c) :
    berkovichW (QuaternionGroup (2 ^ (c - 2))) = 0 := by
  have h2k : 2 * 2 ^ (c - 2) = 2 ^ (c - 1) := by rw [show c - 1 = (c - 2) + 1 by omega, pow_succ']
  refine berkovichW_eq_zero_of_cyclic_index_two (m := c - 1)
    (TauCeti.quaternionRotations (2 ^ (c - 2))) (by omega)
    (by rw [QuaternionGroup.card_quaternionRotations, h2k])
    (TauCeti.index_quaternionRotations _) ?_ fun g hg ↦ ?_
  · rw [← Nat.card_coe_set_eq]; change Nat.card {g : QuaternionGroup _ // g ^ 2 = 1} ≠ 4
    rw [QuaternionGroup.natCard_sq_eq_one (n := 2 ^ (c - 2)) (by positivity)]; norm_num
  · cases g with
    | a j => exact absurd (TauCeti.a_mem_quaternionRotations j) hg
    | xa j =>
      have hsq : (QuaternionGroup.xa j : QuaternionGroup (2 ^ (c - 2))) ^ 2 =
          QuaternionGroup.a ((2 ^ (c - 2) : ℕ) : ZMod (2 * 2 ^ (c - 2))) := by
        rw [sq]; change QuaternionGroup.a (_ + j - j) = _; simp
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsq, sq]
      change QuaternionGroup.a (((2 ^ (c - 2) : ℕ) : ZMod (2 * 2 ^ (c - 2))) +
        ((2 ^ (c - 2) : ℕ) : ZMod (2 * 2 ^ (c - 2)))) = QuaternionGroup.a 0
      congr 1; rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

private theorem berkovichW_semidihedral_eq_zero (k : ℕ) [Finite (SemidihedralGroup k)] :
    berkovichW (SemidihedralGroup k) = 0 := by
  have : NeZero (2 ^ (k + 3)) := ⟨pow_ne_zero _ (by norm_num)⟩
  let A := SplitMetacyclicGroup.baseSubgroup (2 ^ (k + 3)) 2
    (SemidihedralGroup.scaleUnit k) (SemidihedralGroup.scaleUnit_sq k)
  have hA_card : Nat.card A = 2 ^ (k + 3) := by
    rw [Nat.card_congr (SplitMetacyclicGroup.baseSubgroupMulEquiv _ _ _ _).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  refine berkovichW_eq_zero_of_cyclic_index_two (m := k + 3) A (by omega) hA_card
    (SplitMetacyclicGroup.index_baseSubgroup _ _ _ _) ?_ fun g hg ↦ ?_
  · rw [← Nat.card_coe_set_eq]; change Nat.card {g : SemidihedralGroup k // g ^ 2 = 1} ≠ 4
    rw [SemidihedralGroup.natCard_sq_eq_one k]
    have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ k + 2 by omega)
    norm_num at this; omega
  · rcases g with ⟨x, y⟩
    rcases Multiplicative.eq_one_or_eq_ofAdd_one y with rfl | rfl
    · exact absurd ((SplitMetacyclicGroup.mem_baseSubgroup_iff _).mpr rfl) hg
    · have hsq := SemidihedralGroup.coset_sq k (Multiplicative.toAdd x)
      rw [ofAdd_toAdd] at hsq
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsq, ← map_pow, sq, ← ofAdd_add]
      have hpow : (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) + (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) = 0 := by
        simpa [two_mul, pow_succ'] using (ZMod.natCast_self (2 ^ (k + 3)))
      rw [← add_mul, hpow, zero_mul, ofAdd_zero, map_one]

private theorem exists_omegaTwoOne_subgroup_prod {m : ℕ} (hm : 1 ≤ m) :
    ∃ W : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ m))),
      (W : Set _) = omegaTwoSet (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ m))) 1 ∧
      Nat.card W = 4 := by
  let W : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ m))) :=
    { carrier := omegaTwoSet _ 1, one_mem' := by simp
      mul_mem' := fun hx hy ↦ by rw [mem_omegaTwoSet_iff] at hx hy ⊢; rw [mul_pow, hx, hy, one_mul]
      inv_mem' := fun hx ↦ by rw [mem_omegaTwoSet_iff] at hx ⊢; rw [inv_pow, hx, inv_one] }
  refine ⟨W, rfl, ?_⟩
  rw [← ncard_coe_subgroup]; change (omegaTwoSet _ 1).ncard = 4
  have hprod : omegaTwoSet (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ m))) 1 =
      omegaTwoSet (Multiplicative (ZMod 2)) 1 ×ˢ omegaTwoSet (Multiplicative (ZMod (2 ^ m))) 1 := by
    ext ⟨x, y⟩; simp [Prod.ext_iff]
  rw [hprod, Set.ncard_prod, show (omegaTwoSet (Multiplicative (ZMod 2)) 1).ncard = 2 by
    simpa using omegaTwoSet_ncard_zmod 1 1, omegaTwoSet_ncard_zmod, min_eq_left hm, pow_one]

/-! ### 3. The $\Omega_1$-Step for Modular and General Metacyclic 2-Groups -/

private theorem exists_omegaTwoOne_of_relations {G : Type*} [Group G]
    (K : Subgroup G) [K.Normal] {a b : G} {m n c' u w : ℕ}
    (hm2 : 2 ≤ m) (hn1 : 1 ≤ n) (haK : a ∈ K) (hK_eq : K = Subgroup.zpowers a)
    (hord_a : orderOf a = 2 ^ m)
    (hq_gen : ∀ q : G ⧸ K, q ∈ Subgroup.zpowers (QuotientGroup.mk' K b))
    (hord_bbar : orderOf (QuotientGroup.mk' K b) = 2 ^ n)
    (hb'_sq : (b ^ (2 ^ (n - 1))) ^ 2 = a ^ (2 * c'))
    (hb'_conj : ∀ x : ℕ, b ^ (2 ^ (n - 1)) * a ^ x = a ^ (u * x) * b ^ (2 ^ (n - 1)))
    (hu_odd : Odd u) (hw_odd : Odd w)
    (hw_eq : (1 + (u : ZMod (2 ^ m))) = 2 * (w : ZMod (2 ^ m))) :
    ∃ W : Subgroup G, (W : Set G) = omegaTwoSet G 1 ∧ Nat.card W = 4 := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by norm_num)⟩
  have : NeZero (2 ^ (m - 1)) := ⟨pow_ne_zero _ (by norm_num)⟩
  set b' : G := b ^ (2 ^ (n - 1))
  have hw_cop : Nat.Coprime w (2 ^ (m - 1)) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
      Nat.not_even_iff_odd.mpr hw_odd (even_iff_two_dvd.mpr h)).symm.pow_right (m - 1)
  set x₀ : ℕ :=
    ((-(c' : ZMod (2 ^ (m - 1)))) *
      (((ZMod.unitOfCoprime w hw_cop)⁻¹ : (ZMod (2 ^ (m - 1)))ˣ) : ZMod (2 ^ (m - 1)))).val
  have hx₀_lt : x₀ < 2 ^ (m - 1) := ZMod.val_lt _
  have hx₀_sol : (w * x₀ + c' : ZMod (2 ^ (m - 1))) = 0 := by
    dsimp only [x₀]; rw [ZMod.natCast_zmod_val]
    have hinv := (ZMod.unitOfCoprime w hw_cop).mul_inv
    rw [ZMod.coe_unitOfCoprime] at hinv
    linear_combination -(c' : ZMod (2 ^ (m - 1))) * hinv
  have h2m : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hsol_iff : ∀ x < 2 ^ m, (a ^ x * b') ^ 2 = 1 ↔ x = x₀ ∨ x = x₀ + 2 ^ (m - 1) := by
    intro x hx
    have hpow2 : (a ^ x * b') ^ 2 = a ^ ((1 + u) * x + 2 * c') := by
      calc (a ^ x * b') ^ 2 = a ^ x * (b' * a ^ x) * b' := by rw [sq]; group
        _ = a ^ x * (a ^ (u * x) * b') * b' := by rw [hb'_conj]
        _ = a ^ (x + u * x) * b' ^ 2 := by rw [sq, pow_add]; group
        _ = a ^ ((1 + u) * x + 2 * c') := by rw [hb'_sq, ← pow_add]; congr 1; ring
    rw [hpow2, ← orderOf_dvd_iff_pow_eq_one, hord_a, ← ZMod.natCast_eq_zero_iff]
    have hcast : (((1 + u) * x + 2 * c' : ℕ) : ZMod (2 ^ m)) =
        (((2 * (w * x + c') : ℕ) : ZMod (2 ^ m))) := by push_cast; rw [hw_eq]; ring
    rw [hcast, ZMod.natCast_eq_zero_iff,
      show 2 ^ m = 2 * 2 ^ (m - 1) by omega, mul_dvd_mul_iff_left (by norm_num),
      ← ZMod.natCast_eq_zero_iff]
    have hmod_iff : ((w * x + c' : ℕ) : ZMod (2 ^ (m - 1))) = 0 ↔
        (x : ZMod (2 ^ (m - 1))) = (x₀ : ZMod (2 ^ (m - 1))) := by
      refine ⟨fun h ↦ ?_, fun h ↦ by push_cast at hx₀_sol ⊢; rw [h]; exact hx₀_sol⟩
      have hdiff : (w : ZMod (2 ^ (m - 1))) * ((x : ZMod (2 ^ (m - 1))) - x₀) = 0 := by
        push_cast at h hx₀_sol ⊢; linear_combination h - hx₀_sol
      exact sub_eq_zero.mp
        (((ZMod.isUnit_iff_coprime w (2 ^ (m - 1))).mpr hw_cop).mul_right_eq_zero.mp hdiff)
    rw [hmod_iff, ← ZMod.natCast_mod x, ← ZMod.natCast_mod x₀, Nat.mod_eq_of_lt hx₀_lt]
    have hval_iff : ((x % 2 ^ (m - 1) : ℕ) : ZMod (2 ^ (m - 1))) = (x₀ : ZMod (2 ^ (m - 1))) ↔
        x % 2 ^ (m - 1) = x₀ := by
      refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (pow_pos (by norm_num) _)),
        ZMod.val_natCast_of_lt hx₀_lt] at hv
    rw [hval_iff]
    have hdiv := (Nat.div_add_mod x (2 ^ (m - 1))).symm
    have hq_lt : x / 2 ^ (m - 1) < 2 := Nat.div_lt_of_lt_mul (by linarith)
    generalize x / 2 ^ (m - 1) = q at hdiv hq_lt
    rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
    · rw [mul_zero, zero_add] at hdiv
      exact ⟨fun h ↦ Or.inl (by omega), fun h ↦ by rcases h with rfl | rfl <;> omega⟩
    · rw [mul_one] at hdiv
      exact ⟨fun h ↦ Or.inr (by omega), fun h ↦ by rcases h with rfl | rfl <;> omega⟩
  let z : G := a ^ (2 ^ (m - 1))
  let t : G := a ^ x₀ * b'
  have hz : z ^ 2 = 1 := by
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega), ← hord_a, pow_orderOf_eq_one]
  have ht : t ^ 2 = 1 := (hsol_iff x₀ (by omega)).mpr (Or.inl rfl)
  have hz1 : z ≠ 1 := fun h ↦ by
    have := Nat.le_of_dvd (pow_pos (by norm_num) _) (hord_a ▸ orderOf_dvd_of_pow_eq_one h); omega
  have ht_notMem : t ∉ K := fun hmem ↦ by
    have hmk : QuotientGroup.mk' K t = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
    have ha1 : QuotientGroup.mk' K (a ^ x₀) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (K.pow_mem haK x₀)
    have hb'1 : (QuotientGroup.mk' K b) ^ (2 ^ (n - 1)) = 1 := by
      simpa [t, b', map_mul, map_pow, ha1] using hmk
    have hle :=
      Nat.le_of_dvd (pow_pos (by norm_num) _) (hord_bbar ▸ orderOf_dvd_of_pow_eq_one hb'1)
    have hlt := Nat.pow_lt_pow_right (a := 2) (by norm_num) (show n - 1 < n by omega)
    omega
  have hcomm : Commute z t := by
    change z * t = t * z; obtain ⟨q, hq⟩ := hu_odd
    have hau : a ^ (u * 2 ^ (m - 1)) = z := by
      have hmul : u * 2 ^ (m - 1) = 2 ^ m * q + 2 ^ (m - 1) := by
        rw [hq, add_mul, one_mul, mul_assoc, mul_comm q, ← mul_assoc,
          ← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hmul, pow_add, pow_mul, ← hord_a, pow_orderOf_eq_one, one_pow, one_mul]
    dsimp only [z, t]
    calc a ^ (2 ^ (m - 1)) * (a ^ x₀ * b') = a ^ (x₀ + 2 ^ (m - 1)) * b' := by
          rw [← mul_assoc, ← pow_add, add_comm]
      _ = a ^ x₀ * (a ^ (u * 2 ^ (m - 1)) * b') := by rw [hau, pow_add, mul_assoc]
      _ = a ^ x₀ * b' * a ^ (2 ^ (m - 1)) := by rw [← hb'_conj, mul_assoc]
  have hmem_a : ∀ g ∈ K, ∃ x < 2 ^ m, g = a ^ x := fun g hg ↦ by
    obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hK_eq ▸ hg)
    have hpos : (0 : ℤ) < 2 ^ m := by positivity
    refine ⟨(r % (2 ^ m : ℤ)).toNat,
      (Int.toNat_lt (Int.emod_nonneg r hpos.ne')).mpr (Int.emod_lt_of_pos r hpos), ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg r hpos.ne')]
    have := zpow_mod_orderOf a r; rw [hord_a] at this; exact this.symm
  have heq : omegaTwoSet G 1 = {1, z, t, z * t} := by
    ext g; simp only [mem_omegaTwoSet_iff, pow_one, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hg2 ↦ ?_, ?_⟩
    · obtain ⟨r, hr⟩ := hq_gen (QuotientGroup.mk' K g)
      have hposn : (0 : ℤ) < 2 ^ n := by positivity
      set y : ℕ := (r % (2 ^ n : ℤ)).toNat
      have hy_lt : y < 2 ^ n :=
        (Int.toNat_lt (Int.emod_nonneg r hposn.ne')).mpr (Int.emod_lt_of_pos r hposn)
      have hmk_g : QuotientGroup.mk' K g = (QuotientGroup.mk' K b) ^ y := by
        rw [← hr, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg r hposn.ne')]
        have := zpow_mod_orderOf (QuotientGroup.mk' K b) r
        rw [hord_bbar] at this; exact this.symm
      have hgbK : g * (b ^ y)⁻¹ ∈ K := by
        rw [← QuotientGroup.eq_one_iff]; change QuotientGroup.mk' K (g * (b ^ y)⁻¹) = 1
        rw [map_mul, map_inv, map_pow, hmk_g, mul_inv_cancel]
      obtain ⟨x, hx_lt, hgx⟩ := hmem_a _ hgbK
      have hg_eq : g = a ^ x * b ^ y := by rw [← hgx]; group
      have hy2 : 2 ^ n ∣ 2 * y := hord_bbar ▸ orderOf_dvd_of_pow_eq_one (by
        rw [mul_comm, pow_mul, ← hmk_g, ← map_pow, hg2, map_one])
      have h2n : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
        rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega)]
      have hy_dvd : 2 ^ (n - 1) ∣ y := (mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp (by
        rw [← show 2 ^ n = 2 * 2 ^ (n - 1) by omega]; exact hy2)
      obtain ⟨j, hj⟩ := hy_dvd
      have hj2 : j < 2 := by nlinarith
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · have hy0 : y = 0 := by omega
        rw [hg_eq, hy0, pow_zero, mul_one] at hg2 ⊢
        have hx2 : 2 ^ m ∣ 2 * x := hord_a ▸ orderOf_dvd_of_pow_eq_one (by
          rw [mul_comm, pow_mul]; exact hg2)
        have hx_dvd : 2 ^ (m - 1) ∣ x := (mul_dvd_mul_iff_left (by norm_num : 2 ≠ 0)).mp (by
          rw [← show 2 ^ m = 2 * 2 ^ (m - 1) by omega]; exact hx2)
        obtain ⟨s, hs⟩ := hx_dvd
        have hs2 : s < 2 := by nlinarith
        rcases (show s = 0 ∨ s = 1 by omega) with rfl | rfl
        · left; simp [hs]
        · right; left; simp [z, hs]
      · have hy1 : y = 2 ^ (n - 1) := by omega
        rw [hg_eq, hy1] at hg2 ⊢
        rcases (hsol_iff x hx_lt).mp hg2 with rfl | rfl
        · right; right; left; rfl
        · right; right; right
          change a ^ (x₀ + 2 ^ (m - 1)) * b' = a ^ (2 ^ (m - 1)) * (a ^ x₀ * b')
          rw [add_comm, pow_add, mul_assoc]
    · rintro (rfl | rfl | rfl | rfl)
      · exact one_pow 2
      · exact hz
      · exact ht
      · rw [hcomm.mul_pow, hz, ht, one_mul]
  exact exists_subgroup_of_four_involutions hz ht hz1
    (fun h ↦ ht_notMem (h ▸ K.one_mem)) (fun h ↦ ht_notMem (h ▸ K.pow_mem haK _)) hcomm heq

private theorem exists_omegaTwoOne_subgroup_modular {k : ℕ} (hk : 1 ≤ k) :
    ∃ W : Subgroup (ModularMaximalCyclicGroup 2 k),
      (W : Set _) = omegaTwoSet (ModularMaximalCyclicGroup 2 k) 1 ∧
      Nat.card W = 4 := by
  have : NeZero (2 ^ (k + 2)) := ⟨pow_ne_zero _ (by norm_num)⟩
  let K := SplitMetacyclicGroup.baseSubgroup (2 ^ (k + 2)) 2
    (ModularMaximalCyclicGroup.scaleUnit 2 k) (ModularMaximalCyclicGroup.scaleUnit_pow 2 k)
  let a : ModularMaximalCyclicGroup 2 k := SplitMetacyclicGroup.a _ _ _ _
  let b : ModularMaximalCyclicGroup 2 k := SplitMetacyclicGroup.s _ _ _ _
  have haK : a ∈ K := (SplitMetacyclicGroup.mem_baseSubgroup_iff _).mpr rfl
  have hK_eq : K = Subgroup.zpowers a := by
    dsimp only [K, a]; rw [SplitMetacyclicGroup.baseSubgroup_eq_range_inl]
    ext g; simp only [MonoidHom.mem_range, Subgroup.mem_zpowers_iff]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨(Multiplicative.toAdd x).val, ?_⟩, fun ⟨r, hr⟩ ↦ ?_⟩
    · rw [← hx, zpow_natCast, SplitMetacyclicGroup.a_def, ← map_pow, ← ofAdd_nsmul,
        nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, ofAdd_toAdd]
    · refine ⟨(Multiplicative.ofAdd (1 : ZMod (2 ^ (k + 2)))) ^ r, ?_⟩
      rw [← hr, SplitMetacyclicGroup.a_def, map_zpow]
  have hord_a : orderOf a = 2 ^ (k + 2) := by
    dsimp only [a]
    rw [SplitMetacyclicGroup.a_def, orderOf_injective _ SemidirectProduct.inl_injective]; simp
  let eQ := SplitMetacyclicGroup.quotientBaseMulEquiv (2 ^ (k + 2)) 2
    (ModularMaximalCyclicGroup.scaleUnit 2 k) (ModularMaximalCyclicGroup.scaleUnit_pow 2 k)
  have hq_gen : ∀ q : ModularMaximalCyclicGroup 2 k ⧸ K,
      q ∈ Subgroup.zpowers (QuotientGroup.mk' K b) := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
    rcases Multiplicative.eq_one_or_eq_ofAdd_one g.right with h0 | h1
    · refine ⟨0, ?_⟩; apply eQ.injective; dsimp only [eQ]
      rw [zpow_zero, map_one, QuotientGroup.mk'_apply, SplitMetacyclicGroup.quotientBaseMulEquiv_mk,
        h0]
    · refine ⟨1, ?_⟩; apply eQ.injective; dsimp only [eQ]
      rw [zpow_one, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
        SplitMetacyclicGroup.quotientBaseMulEquiv_mk,
        SplitMetacyclicGroup.quotientBaseMulEquiv_mk, h1]; rfl
  have hord_bbar : orderOf (QuotientGroup.mk' K b) = 2 ^ 1 := by
    rw [← eQ.orderOf_eq, QuotientGroup.mk'_apply, SplitMetacyclicGroup.quotientBaseMulEquiv_mk]
    change orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 ^ 1; simp
  have hb_sq : (b ^ (2 ^ (1 - 1))) ^ 2 = a ^ (2 * 0) := by
    dsimp only [b]
    rw [Nat.sub_self, pow_zero, pow_one, mul_zero, pow_zero, SplitMetacyclicGroup.s_def, sq,
      ← map_mul, ← ofAdd_add, show ((1 : ZMod 2) + 1) = 0 by decide, ofAdd_zero, map_one]
  have hconj : b * a * b⁻¹ = a ^ (1 + 2 ^ (k + 1)) := by
    dsimp only [a, b]
    rw [SplitMetacyclicGroup.a_def, SplitMetacyclicGroup.conj_s_inl,
      ModularMaximalCyclicGroup.val_scaleUnit, mul_one, ← map_pow, ← ofAdd_nsmul,
      nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  have hb_conj : ∀ x : ℕ,
      b ^ (2 ^ (1 - 1)) * a ^ x = a ^ ((1 + 2 ^ (k + 1)) * x) * b ^ (2 ^ (1 - 1)) := by
    intro x; simp only [Nat.sub_self, pow_zero, pow_one]
    have h1 : b * a ^ x * b⁻¹ = a ^ ((1 + 2 ^ (k + 1)) * x) := by
      rw [← conj_pow, hconj, ← pow_mul]
    calc b * a ^ x = (b * a ^ x * b⁻¹) * b := by group
      _ = a ^ ((1 + 2 ^ (k + 1)) * x) * b := by rw [h1]
  have hu_odd : Odd (1 + 2 ^ (k + 1)) := by
    simpa [add_comm] using Even.add_one (Even.pow_of_ne_zero (even_two (α := ℕ)) (by omega))
  have hw_odd : Odd (1 + 2 ^ k) := by
    simpa [add_comm] using Even.add_one (Even.pow_of_ne_zero (even_two (α := ℕ)) (by omega))
  have hw_eq : (1 + ((1 + 2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 2)))) =
      2 * ((1 + 2 ^ k : ℕ) : ZMod (2 ^ (k + 2))) := by
    push_cast; rw [pow_succ']; ring
  exact exists_omegaTwoOne_of_relations K (m := k + 2) (n := 1) (c' := 0) (u := 1 + 2 ^ (k + 1))
    (w := 1 + 2 ^ k) (by omega) le_rfl haK hK_eq hord_a hq_gen hord_bbar hb_sq hb_conj
    hu_odd hw_odd hw_eq

private theorem zmod_one_add_sq_odd_unit {m u : ℕ} (hm : 2 ≤ m)
    (hu_sq : ((u : ZMod (2 ^ m))) ^ 2 = 1) (hu_mod4 : u % 4 = 1) :
    ∃ w : ℕ, Odd w ∧ (1 + (u : ZMod (2 ^ m))) = 2 * (w : ZMod (2 ^ m)) := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by norm_num)⟩
  have hu4 : (u : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, hu_mod4]; rfl
  by_cases hm2 : m = 2
  · subst hm2; refine ⟨1, odd_one, ?_⟩
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num] at hu_sq ⊢; rw [hu4]; ring
  · have hm3 : 3 ≤ m := by omega
    let f : ZMod (2 ^ m) →+* ZMod 4 :=
      ZMod.castHom (show 4 ∣ 2 ^ m by simpa using Nat.pow_dvd_pow 2 hm) (ZMod 4)
    have hfu : f (u : ZMod (2 ^ m)) = 1 := by rw [map_natCast, hu4]
    have hf2 : f ((2 : ZMod (2 ^ m)) ^ (m - 1)) = 0 := by
      rw [map_pow, map_ofNat]
      simpa using (ZMod.natCast_eq_zero_iff (2 ^ (m - 1)) 4).mpr
        (by simpa using Nat.pow_dvd_pow 2 (show 2 ≤ m - 1 by omega))
    rcases (ZMod.sq_eq_one_two_pow_iff hm3 (u : ZMod (2 ^ m))).mp hu_sq with h1 | hm1 | hp1 | hpm1
    · exact ⟨1, odd_one, by rw [h1]; ring⟩
    · exfalso; have h := congrArg f hm1; rw [hfu, map_neg, map_one] at h; exact absurd h (by decide)
    · refine ⟨1 + 2 ^ (m - 2),
        by simpa [add_comm] using Even.add_one (Even.pow_of_ne_zero (even_two (α := ℕ)) (by omega)),
        ?_⟩
      rw [hp1, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
        show (2 : ZMod (2 ^ m)) ^ (m - 1) = 2 * (2 : ZMod (2 ^ m)) ^ (m - 2) by
          rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']]; ring
    · exfalso; have h := congrArg f hpm1; rw [hfu, map_sub, hf2, map_one, zero_sub] at h
      exact absurd h (by decide)

private theorem exists_omegaTwoOne_subgroup_of_no_cyclic_index_le_two {G : Type*} [Group G]
    [Finite G] [Group.IsMetacyclic G] (hG : IsPGroup 2 G)
    (hnc : ¬ IsCyclic G) (hidx2 : ∀ A : Subgroup G, IsCyclic A → A.index ≠ 2) :
    ∃ W : Subgroup G, (W : Set G) = omegaTwoSet G 1 ∧ Nat.card W = 4 := by
  obtain ⟨K, hK_norm, hK_cyc, hQ_cyc⟩ := Group.isMetacyclic_iff.mp ‹Group.IsMetacyclic G›
  obtain ⟨m, hm_card⟩ := (hG.to_subgroup K).exists_card_eq
  obtain ⟨n, hn_card⟩ := (hG.to_quotient K).exists_card_eq
  have hK_idx : K.index = 2 ^ n := by rw [Subgroup.index_eq_card]; exact hn_card
  have hG_card : Nat.card G = 2 ^ (m + n) := by
    have h := K.card_mul_index; rw [hm_card, hK_idx, ← pow_add] at h; exact h.symm
  have hn2 : 2 ≤ n := by
    by_contra hlt; rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · have htop : K = ⊤ := Subgroup.index_eq_one.mp (by simpa using hK_idx)
      exact hnc (Subgroup.topEquiv.isCyclic.mp (htop ▸ hK_cyc))
    · exact hidx2 K hK_cyc (by simpa using hK_idx)
  obtain ⟨⟨a, haK⟩, ha_gen⟩ := IsCyclic.exists_generator (α := K)
  have hK_eq : K = Subgroup.zpowers a := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ Subgroup.zpowers_le.mpr haK hx⟩
    obtain ⟨r, hr⟩ := ha_gen ⟨x, hx⟩; exact ⟨r, congrArg Subtype.val hr⟩
  have hord_a : orderOf a = 2 ^ m := by rw [← Nat.card_zpowers, ← hK_eq, hm_card]
  obtain ⟨q, hq_gen⟩ := IsCyclic.exists_generator (α := G ⧸ K)
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective K q
  have hord_bbar : orderOf (QuotientGroup.mk' K b) = 2 ^ n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hq_gen, hn_card]
  have hbnK : b ^ (2 ^ n) ∈ K := by
    rw [← QuotientGroup.eq_one_iff]; change (QuotientGroup.mk' K b) ^ (2 ^ n) = 1
    rw [← hord_bbar, pow_orderOf_eq_one]
  have hm2 : 2 ≤ m := by
    by_contra hlt; rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · have hbot : K = ⊥ := Subgroup.card_eq_one.mp (by simpa using hm_card)
      exact hnc ((QuotientGroup.quotientMulEquivOfEq hbot |>.trans
        QuotientGroup.quotientBot).isCyclic.mp hQ_cyc)
    · have hbpow : b ^ (2 ^ (n + 1)) = 1 := by
        rw [pow_succ, pow_mul]
        have h2 := pow_natCard_eq_one (⟨b ^ (2 ^ n), hbnK⟩ : K)
        rw [hm_card, pow_one] at h2; simpa using congrArg Subtype.val h2
      obtain ⟨j, hjle, hordb⟩ :=
        (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hbpow)
      have hnj : n ≤ j := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp
        (hordb ▸ hord_bbar ▸ orderOf_map_dvd (QuotientGroup.mk' K) b)
      rcases (show j = n ∨ j = n + 1 by omega) with hj0 | hj1
      · rw [hj0] at hordb
        have hidx : (Subgroup.zpowers b).index = 2 := by
          have h := (Subgroup.zpowers b).card_mul_index
          rw [Nat.card_zpowers, hordb, hG_card, show 1 + n = n + 1 by omega, pow_succ] at h
          exact Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) n) h
        exact hidx2 (Subgroup.zpowers b) inferInstance hidx
      · rw [hj1] at hordb
        have htop : Subgroup.zpowers b = ⊤ := SetLike.coe_injective
          (Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
            rw [Subgroup.coe_top, Set.ncard_univ, ncard_coe_subgroup, Nat.card_zpowers, hordb,
              hG_card, add_comm]))
        exact hnc (Subgroup.topEquiv.isCyclic.mp
          (htop ▸ (inferInstance : IsCyclic (Subgroup.zpowers b))))
  have hmem_a : ∀ g ∈ K, ∃ x < 2 ^ m, g = a ^ x := fun g hg ↦ by
    obtain ⟨r, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hK_eq ▸ hg)
    have hpos : (0 : ℤ) < 2 ^ m := by positivity
    refine ⟨(r % (2 ^ m : ℤ)).toNat,
      (Int.toNat_lt (Int.emod_nonneg r hpos.ne')).mpr (Int.emod_lt_of_pos r hpos), ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg r hpos.ne')]
    have := zpow_mod_orderOf a r; rw [hord_a] at this; exact this.symm
  obtain ⟨c, _, hbn_eq⟩ := hmem_a _ hbnK
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by norm_num)⟩
  have hc_even : Even c := by
    by_contra hne
    have hcop : Nat.Coprime c (2 ^ m) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ hne (even_iff_two_dvd.mpr h)).symm.pow_right m
    set d : ℕ := (((ZMod.unitOfCoprime c hcop)⁻¹ : (ZMod (2 ^ m))ˣ) : ZMod (2 ^ m)).val
    have : Fact (1 < 2 ^ m) := ⟨by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm2; norm_num at this; omega⟩
    have hd : c * d % 2 ^ m = 1 := by
      have h1 : (c * d : ZMod (2 ^ m)) = 1 := by
        have hinv := (ZMod.unitOfCoprime c hcop).mul_inv; rw [ZMod.coe_unitOfCoprime] at hinv
        dsimp only [d]; rw [ZMod.natCast_zmod_val]; exact hinv
      have hv := congrArg ZMod.val (show ((c * d % 2 ^ m : ℕ) : ZMod (2 ^ m)) = 1 by
        rw [ZMod.natCast_mod, Nat.cast_mul]; exact h1)
      rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (pow_pos (by norm_num) m)), ZMod.val_one] at hv
    have ha_in : a ∈ Subgroup.zpowers b := by
      rw [show a = (a ^ c) ^ d by rw [← pow_mul, ← pow_mod_orderOf, hord_a, hd, pow_one], ← hbn_eq]
      exact Subgroup.pow_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers b) _) _
    have htop : Subgroup.zpowers b = ⊤ := eq_top_iff.mpr fun g _ ↦ by
      obtain ⟨r, hr⟩ := hq_gen (QuotientGroup.mk' K g); dsimp only at hr
      have hmemK : g * (b ^ r)⁻¹ ∈ K := (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' K (g * (b ^ r)⁻¹) = 1
        rw [map_mul, map_inv, map_zpow, hr, mul_inv_cancel])
      have hKle : K ≤ Subgroup.zpowers b := hK_eq ▸ Subgroup.zpowers_le.mpr ha_in
      simpa using Subgroup.mul_mem _ (hKle hmemK) (Subgroup.zpow_mem _ (Subgroup.mem_zpowers b) r)
    exact hnc (Subgroup.topEquiv.isCyclic.mp
      (htop ▸ (inferInstance : IsCyclic (Subgroup.zpowers b))))
  obtain ⟨c', hc'⟩ := hc_even
  obtain ⟨k, _, hconj⟩ := hmem_a (b * a * b⁻¹) (hK_norm.conj_mem a haK b)
  have hk_odd : Odd k := by
    have hord_ak : orderOf (a ^ k) = 2 ^ m := by
      rw [← hconj]; simpa [MulAut.conj_apply, hord_a] using (MulAut.conj b).orderOf_eq a
    rw [orderOf_pow, hord_a] at hord_ak
    have hgcd : Nat.gcd (2 ^ m) k = 1 := by
      have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left (2 ^ m) k); rw [hord_ak] at hmul
      exact Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : 0 < 2) m)
        (by rw [mul_one]; exact hmul)
    by_contra hno
    have h2dvd : 2 ∣ Nat.gcd (2 ^ m) k :=
      Nat.dvd_gcd (dvd_pow_self 2 (by omega)) (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hno))
    rw [hgcd] at h2dvd; omega
  have hconj_pow : ∀ r : ℕ, b ^ r * a * (b ^ r)⁻¹ = a ^ (k ^ r) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      calc b ^ (r + 1) * a * (b ^ (r + 1))⁻¹
          = b * (b ^ r * a * (b ^ r)⁻¹) * b⁻¹ := by rw [pow_succ', mul_inv_rev]; group
        _ = (b * a * b⁻¹) ^ (k ^ r) := by rw [ih, conj_pow]
        _ = a ^ (k ^ (r + 1)) := by rw [hconj, ← pow_mul, pow_succ']
  have hk_pow : ((k : ZMod (2 ^ m))) ^ (2 ^ n) = 1 := by
    have haeq : a ^ (k ^ (2 ^ n)) = a ^ 1 := by
      rw [← hconj_pow, hbn_eq, ← pow_succ, pow_succ', mul_inv_cancel_right, pow_one]
    have hmod : k ^ (2 ^ n) % 2 ^ m = 1 % 2 ^ m := by
      have := pow_inj_mod.mp haeq; rwa [hord_a] at this
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, hmod, Nat.mod_eq_of_lt (by
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hm2; norm_num at this; omega)]; simp
  set u : ℕ := k ^ (2 ^ (n - 1))
  have hb'_sq : (b ^ (2 ^ (n - 1))) ^ 2 = a ^ (2 * c') := by
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega), hbn_eq, show c = 2 * c' by omega]
  have hb'_conj : ∀ x : ℕ, b ^ (2 ^ (n - 1)) * a ^ x = a ^ (u * x) * b ^ (2 ^ (n - 1)) := fun x ↦ by
    have h1 : b ^ (2 ^ (n - 1)) * a ^ x * (b ^ (2 ^ (n - 1)))⁻¹ = a ^ (u * x) := by
      rw [← conj_pow, hconj_pow, ← pow_mul]
    calc b ^ (2 ^ (n - 1)) * a ^ x = (b ^ (2 ^ (n - 1)) * a ^ x * (b ^ (2 ^ (n - 1)))⁻¹) *
          b ^ (2 ^ (n - 1)) := by group
      _ = a ^ (u * x) * b ^ (2 ^ (n - 1)) := by rw [h1]
  have hu_sq : ((u : ZMod (2 ^ m))) ^ 2 = 1 := by
    rw [← Nat.cast_pow, ← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega), Nat.cast_pow]
    exact hk_pow
  have hu_mod4 : u % 4 = 1 := by
    have hsplit : 2 ^ (n - 1) = 2 ^ (n - 2) * 2 := by
      rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    obtain ⟨q, hq⟩ := (hk_odd.pow : Odd (k ^ (2 ^ (n - 2))))
    rw [show u = (2 * q + 1) ^ 2 by rw [← hq, ← pow_mul, ← hsplit]]; ring_nf; omega
  obtain ⟨w, hw_odd, hw_eq⟩ := zmod_one_add_sq_odd_unit hm2 hu_sq hu_mod4
  exact exists_omegaTwoOne_of_relations K hm2 (by omega) haK hK_eq hord_a hq_gen hord_bbar
    hb'_sq hb'_conj hk_odd.pow hw_odd hw_eq

/-! ### 4. Quotient Reduction, `berkovichRSubgroup`, and Fact 2.9 -/

private def IsBerkovichQuotient (Q : Type*) [Group Q] : Prop :=
  Nonempty (Q ≃* PUnit.{1}) ∨
  (∃ c ≥ 1, Nonempty (Q ≃* Multiplicative (ZMod (2 ^ c)))) ∨
  (∃ c ≥ 3, Nonempty (Q ≃* DihedralGroup (2 ^ (c - 1)))) ∨
  (∃ c ≥ 3, Nonempty (Q ≃* QuaternionGroup (2 ^ (c - 2)))) ∨
  (∃ c ≥ 4, Nonempty (Q ≃* SemidihedralGroup (c - 4)))

private theorem isBerkovichQuotient_congr {Q₁ Q₂ : Type*} [Group Q₁] [Group Q₂]
    (e : Q₁ ≃* Q₂) (h : IsBerkovichQuotient Q₂) : IsBerkovichQuotient Q₁ := by
  rcases h with h1 | ⟨c, hc, ⟨f⟩⟩ | ⟨c, hc, ⟨f⟩⟩ | ⟨c, hc, ⟨f⟩⟩ | ⟨c, hc, ⟨f⟩⟩
  · obtain ⟨f⟩ := h1; exact Or.inl ⟨e.trans f⟩
  · exact Or.inr (Or.inl ⟨c, hc, ⟨e.trans f⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨c, hc, ⟨e.trans f⟩⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, ⟨e.trans f⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hc, ⟨e.trans f⟩⟩)))

theorem normal_of_coe_eq_omegaTwoSet {G : Type*} [Group G] {i : ℕ}
    (W : Subgroup G) (hW : (W : Set G) = omegaTwoSet G i) : W.Normal where
  conj_mem x hx g := by
    have hx' : x ^ (2 ^ i) = 1 := by have : x ∈ omegaTwoSet G i := hW ▸ hx; exact this
    have hconj : (g * x * g⁻¹) ^ (2 ^ i) = 1 := by rw [conj_pow, hx', mul_one, mul_inv_cancel]
    have : g * x * g⁻¹ ∈ (W : Set G) := hW.symm ▸ hconj
    exact this

theorem omegaTwoSet_succ_eq_preimage {G : Type*} [Group G]
    (W : Subgroup G) [W.Normal] (hW : (W : Set G) = omegaTwoSet G 1) (j : ℕ) :
    omegaTwoSet G (j + 1) = (QuotientGroup.mk' W) ⁻¹' omegaTwoSet (G ⧸ W) j := by
  ext x; simp only [mem_omegaTwoSet_iff, Set.mem_preimage, ← map_pow]
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, ← SetLike.mem_coe, hW,
    mem_omegaTwoSet_iff, pow_one, ← pow_mul, ← pow_succ]

theorem berkovichW_eq_quotient_add_one {G : Type*} [Group G] [Finite G]
    (W : Subgroup G) [W.Normal] (hW : (W : Set G) = omegaTwoSet G 1) (hW4 : Nat.card W = 4) :
    berkovichW G = berkovichW (G ⧸ W) + 1 ∧
    berkovichR G = (QuotientGroup.mk' W) ⁻¹' berkovichR (G ⧸ W) := by
  have hnc : ∀ j : ℕ,
      (omegaTwoSet G (j + 1)).ncard = 4 * (omegaTwoSet (G ⧸ W) j).ncard := fun j ↦ by
    rw [omegaTwoSet_succ_eq_preimage W hW j, ncard_preimage_quotient, hW4]
  have hiff : ∀ j : ℕ, (omegaTwoSet G (j + 1)).ncard = 2 ^ (2 * (j + 1)) ↔
      (omegaTwoSet (G ⧸ W) j).ncard = 2 ^ (2 * j) := fun j ↦ by
    rw [hnc j, show 2 ^ (2 * (j + 1)) = 4 * 2 ^ (2 * j) by rw [mul_add, pow_add]; ring]
    exact Nat.mul_right_inj (by norm_num)
  have hge1 : 1 ≤ berkovichW G := (berkovichW_spec G).2 1 (by
    rw [← hW, ncard_coe_subgroup, hW4]; norm_num)
  have hwG : berkovichW G = berkovichW (G ⧸ W) + 1 := le_antisymm (by
    have hwspec := (berkovichW_spec G).1
    rw [show berkovichW G = (berkovichW G - 1) + 1 by omega] at hwspec ⊢
    have := (berkovichW_spec (G ⧸ W)).2 (berkovichW G - 1) ((hiff _).mp hwspec); omega)
    ((berkovichW_spec G).2 _ ((hiff _).mpr (berkovichW_spec (G ⧸ W)).1))
  exact ⟨hwG, by rw [berkovichR_def, berkovichR_def, hwG, omegaTwoSet_succ_eq_preimage W hW]⟩

private theorem exists_omegaTwoOne_comap {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (h : ∃ W : Subgroup G₂, (W : Set G₂) = omegaTwoSet G₂ 1 ∧ Nat.card W = 4) :
    ∃ W : Subgroup G₁, (W : Set G₁) = omegaTwoSet G₁ 1 ∧ Nat.card W = 4 := by
  obtain ⟨W, hW_coe, hW_card⟩ := h
  refine ⟨W.comap e.toMonoidHom, by
    ext x; change e x ∈ (W : Set G₂) ↔ _; rw [hW_coe]; simp [← map_pow], ?_⟩
  rw [← ncard_coe_subgroup, Subgroup.coe_comap]
  change (e.toEquiv ⁻¹' (W : Set G₂)).ncard = 4
  rw [← e.toEquiv.image_symm_eq_preimage, Set.ncard_image_of_injective _ e.toEquiv.symm.injective,
    ncard_coe_subgroup, hW_card]

private theorem berkovich_step_dichotomy {G : Type*} [Group G] [Finite G]
    [Group.IsMetacyclic G] (hG : IsPGroup 2 G) :
    (∃ W : Subgroup G, (W : Set G) = omegaTwoSet G 1 ∧ Nat.card W = 4) ∨
    (berkovichW G = 0 ∧ IsBerkovichQuotient G) := by
  obtain ⟨c, hcard⟩ := hG.exists_card_eq
  by_cases hcyc : IsCyclic G
  · right
    rcases eq_or_ne c 0 with rfl | hc0
    · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.mp (by simpa using hcard.le)
      refine ⟨berkovichW_eq_zero_of_forall_pos fun i hi ↦ ?_, Or.inl ⟨{
        toFun := fun _ ↦ PUnit.unit, invFun := fun _ ↦ 1,
        left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _,
        map_mul' := fun _ _ ↦ rfl }⟩⟩
      have hle : (omegaTwoSet G i).ncard ≤ 1 := by
        simpa [Set.ncard_univ, hcard] using Set.ncard_le_ncard (Set.subset_univ (omegaTwoSet G i))
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ 2 * i by omega)
      norm_num at this; omega
    · obtain ⟨e⟩ := nonempty_mulEquiv_zmod_of_isCyclic hcard
      exact ⟨(berkovichW_congr e).trans (berkovichW_zmod_eq_zero c),
        Or.inr (Or.inl ⟨c, Nat.pos_of_ne_zero hc0, ⟨e⟩⟩)⟩
  · by_cases hidx : ∃ A : Subgroup G, IsCyclic A ∧ A.index = 2
    · obtain ⟨A, hA_cyc, hA_idx⟩ := hidx
      rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hcard hcyc hA_idx with
        hprod | ⟨hc4, hmod⟩ | ⟨hc3, hdih⟩ | ⟨hc3, hquat⟩ | ⟨hc4, hsd⟩
      · left; obtain ⟨e⟩ := hprod
        have hc2 := IsPGroup.two_le_of_card_two_pow_not_isCyclic hcard hcyc
        exact exists_omegaTwoOne_comap e (exists_omegaTwoOne_subgroup_prod (m := c - 1) (by omega))
      · left; obtain ⟨e⟩ := hmod
        exact exists_omegaTwoOne_comap e
          (exists_omegaTwoOne_subgroup_modular (k := c - 3) (by omega))
      · right; obtain ⟨e⟩ := hdih
        exact ⟨(berkovichW_congr e).trans (berkovichW_dihedral_eq_zero hc3),
          Or.inr (Or.inr (Or.inl ⟨c, hc3, ⟨e⟩⟩))⟩
      · right; obtain ⟨e⟩ := hquat
        exact ⟨(berkovichW_congr e).trans (berkovichW_quaternion_eq_zero hc3),
          Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc3, ⟨e⟩⟩)))⟩
      · right; obtain ⟨e⟩ := hsd
        have : Finite (SemidihedralGroup (c - 4)) := Finite.of_equiv G e.toEquiv
        exact ⟨(berkovichW_congr e).trans (berkovichW_semidihedral_eq_zero (c - 4)),
          Or.inr (Or.inr (Or.inr (Or.inr ⟨c, hc4, ⟨e⟩⟩)))⟩
    · left; push Not at hidx
      exact exists_omegaTwoOne_subgroup_of_no_cyclic_index_le_two hG hcyc hidx

theorem berkovichStepDichotomy {G : Type*} [Group G] [Finite G]
    [Group.IsMetacyclic G] (hG : IsPGroup 2 G) :
    (∃ W : Subgroup G, (W : Set G) = omegaTwoSet G 1 ∧ Nat.card W = 4) ∨
    (berkovichW G = 0 ∧
      (Nonempty (G ≃* PUnit.{1}) ∨
      (∃ c ≥ 1, Nonempty (G ≃* Multiplicative (ZMod (2 ^ c)))) ∨
      (∃ c ≥ 3, Nonempty (G ≃* DihedralGroup (2 ^ (c - 1)))) ∨
      (∃ c ≥ 3, Nonempty (G ≃* QuaternionGroup (2 ^ (c - 2)))) ∨
      (∃ c ≥ 4, Nonempty (G ≃* SemidihedralGroup (c - 4))))) :=
  berkovich_step_dichotomy hG

private theorem berkovichR_isSubgroup_and_quotient :
    ∀ n : ℕ, ∀ (G : Type*) [Group G] [Finite G] [Group.IsMetacyclic G],
      IsPGroup 2 G → Nat.card G = n →
      ∃ (R : Subgroup G) (_ : R.Normal), (R : Set G) = berkovichR G ∧
        IsBerkovichQuotient (G ⧸ R) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ hG hn
    rcases berkovich_step_dichotomy hG with ⟨W, hW_coe, hW4⟩ | ⟨hw0, hcls⟩
    · have hW_norm : W.Normal := normal_of_coe_eq_omegaTwoSet W hW_coe
      have hQ_lt : Nat.card (G ⧸ W) < n := by
        have hmul : Nat.card W * Nat.card (G ⧸ W) = Nat.card G := by
          rw [← Subgroup.index_eq_card]; exact W.card_mul_index
        rw [hW4, hn] at hmul; have : 0 < Nat.card (G ⧸ W) := Nat.card_pos; omega
      obtain ⟨R', hR'_norm, hR'_coe, hQ_cls⟩ :=
        ih (Nat.card (G ⧸ W)) hQ_lt (G ⧸ W) (hG.to_quotient W) rfl
      let R : Subgroup G := R'.comap (QuotientGroup.mk' W)
      have hW_le_R : W ≤ R := fun x hx ↦ by
        change QuotientGroup.mk' W x ∈ R'
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]; exact R'.one_mem
      let eQ : G ⧸ R ≃* (G ⧸ W) ⧸ R' :=
        (QuotientGroup.quotientQuotientEquivQuotient W R hW_le_R).symm.trans
          (QuotientGroup.quotientMulEquivOfEq
            (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective W) R'))
      exact ⟨R, hR'_norm.comap _,
        by rw [Subgroup.coe_comap, hR'_coe, (berkovichW_eq_quotient_add_one W hW_coe hW4).2],
        isBerkovichQuotient_congr eQ hQ_cls⟩
    · exact ⟨⊥, inferInstance, by rw [berkovichR_def, hw0, omegaTwoSet_zero, Subgroup.coe_bot],
        isBerkovichQuotient_congr QuotientGroup.quotientBot hcls⟩

/-- The canonical normal subgroup $R(G) = \Omega_{w(G)}(G)$ of a finite metacyclic $2$-group `G`. -/
noncomputable def berkovichRSubgroup {G : Type*} [Group G] [Finite G] [Group.IsMetacyclic G]
    (hG : IsPGroup 2 G) : Subgroup G where
  carrier := berkovichR G
  one_mem' := by
    obtain ⟨R, _, hR, _⟩ := berkovichR_isSubgroup_and_quotient (Nat.card G) G hG rfl
    exact hR ▸ R.one_mem
  mul_mem' := fun {x y} hx hy ↦ by
    obtain ⟨R, _, hR, _⟩ := berkovichR_isSubgroup_and_quotient (Nat.card G) G hG rfl
    rw [← hR] at hx hy ⊢; exact R.mul_mem hx hy
  inv_mem' := fun {x} hx ↦ by
    obtain ⟨R, _, hR, _⟩ := berkovichR_isSubgroup_and_quotient (Nat.card G) G hG rfl
    rw [← hR] at hx ⊢; exact R.inv_mem hx

/-- The underlying set of `berkovichRSubgroup hG` is `berkovichR G`. -/
theorem coe_berkovichRSubgroup {G : Type*} [Group G] [Finite G] [Group.IsMetacyclic G]
    (hG : IsPGroup 2 G) :
    (berkovichRSubgroup hG : Set G) = berkovichR G := by
  rfl

/-- `berkovichRSubgroup hG` is a normal subgroup of `G`. -/
instance berkovichRSubgroup_normal {G : Type*} [Group G] [Finite G] [Group.IsMetacyclic G]
    (hG : IsPGroup 2 G) : (berkovichRSubgroup hG).Normal :=
  normal_of_coe_eq_omegaTwoSet (berkovichRSubgroup hG) (coe_berkovichRSubgroup hG)

/-- The order of `berkovichRSubgroup hG` is $2^{2w(G)}$. -/
theorem natCard_berkovichRSubgroup {G : Type*} [Group G] [Finite G] [Group.IsMetacyclic G]
    (hG : IsPGroup 2 G) :
    Nat.card (berkovichRSubgroup hG) = 2 ^ (2 * berkovichW G) := by
  rw [← ncard_coe_subgroup, coe_berkovichRSubgroup, berkovichR_def, (berkovichW_spec G).1]

/-- **Fact 2.9** (Berkovich 2011): For any finite metacyclic $2$-group $G$, $|R| = 2^{2w}$ and
$G / R$ is isomorphic to the trivial group, $\mathbb{Z}_{2^c}$ ($c \ge 1$), $D_{2^c}$ ($c \ge 3$),
$Q_{2^c}$ ($c \ge 3$), or $\mathrm{SD}_{2^c}$ ($c \ge 4$). -/
theorem metacyclic_two_quotient_berkovichR {G : Type*} [Group G] [Finite G]
    [Group.IsMetacyclic G] (hG : IsPGroup 2 G) :
    Nat.card (berkovichRSubgroup hG) = 2 ^ (2 * berkovichW G) ∧
    (Nonempty (G ⧸ berkovichRSubgroup hG ≃* PUnit) ∨
     (∃ c ≥ 1, Nonempty (G ⧸ berkovichRSubgroup hG ≃* Multiplicative (ZMod (2 ^ c)))) ∨
     (∃ c ≥ 3, Nonempty (G ⧸ berkovichRSubgroup hG ≃* DihedralGroup (2 ^ (c - 1)))) ∨
     (∃ c ≥ 3, Nonempty (G ⧸ berkovichRSubgroup hG ≃* QuaternionGroup (2 ^ (c - 2)))) ∨
     (∃ c ≥ 4, Nonempty (G ⧸ berkovichRSubgroup hG ≃* SemidihedralGroup (c - 4)))) := by
  refine ⟨natCard_berkovichRSubgroup hG, ?_⟩
  obtain ⟨R, _, hR_coe, hcls⟩ := berkovichR_isSubgroup_and_quotient (Nat.card G) G hG rfl
  let eR : G ⧸ berkovichRSubgroup hG ≃* G ⧸ R :=
    QuotientGroup.quotientMulEquivOfEq
      (SetLike.coe_injective (by rw [coe_berkovichRSubgroup, hR_coe]))
  rcases isBerkovichQuotient_congr eR hcls with h1 | hrest
  · obtain ⟨e⟩ := h1
    exact Or.inl ⟨e.trans {
      toFun := fun _ ↦ PUnit.unit, invFun := fun _ ↦ PUnit.unit,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }⟩
  · exact Or.inr hrest


end Papers.arxiv_2512_24546
