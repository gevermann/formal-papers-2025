module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Chhajer, Sumana Hatui, Palash
   Sharma, "Finite groups with nearly half as many cyclic subgroups as elements",
   arXiv:2506.21163, https://arxiv.org/abs/2506.21163v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.ElementOrderSum.CyclicSubgroupNum
public import PaperLib.GroupTheory.PGroup.CyclicMaximal
public import PaperLib.GroupTheory.PGroup.NormalAbelian
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup

import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.ExponentPrime

/-!
# Structural Classification of Finite $2$-Groups by Involution Count

This module establishes the finite $p$-group and $2$-group structural results used throughout
Section 3 of Chhajer, Hatui, and Sharma (*Finite groups with nearly half as many cyclic
subgroups as elements*, `arXiv:2506.21163v2`):

1. **Subgroups of prescribed prime-power order**: every finite $p$-group of order $p^n$ admits a
   normal subgroup (and hence a subgroup) of order $p^k$ for each $k \le n$.
2. **Involution and cyclic-subgroup monotonicity and canonical counts**: injectivity monotonicity of
   $\mathcal{O}_2$ and $n_d$, exact involution counts for `ModularMaximalCyclicGroup 2 k`
   ($k \ge 1$) and `SemidihedralGroup k`, and the order-partition formula for finite $2$-groups
   without elements of order $16$.
3. **Commutative $2$-groups with at most one involution and Roquette's theorem**: any finite
   commutative $2$-group with $\mathcal{O}_2(G) \le 1$ is cyclic, and any finite $2$-group with
   $\mathcal{O}_2(G) = 1$ is either cyclic $C_{2^k}$ ($k \ge 1$) or generalized quaternion
   $Q_{2^{k-2}}$ ($k \ge 3$).
4. **Recognition of $C_{2^{n-1}} \times C_2$, $C_4 \times C_2$, $C_8 \times C_2$, and $M_{16}$**:
   isomorphism classification of finite groups of order $8$ or $16$ having an element of order
   $4$ or $8$ under commutativity or $\mathcal{O}_2(L) = 3$.

## Main declarations

* `Papers.arxiv_2506_21163.exists_normal_subgroup_natCard_eq_of_isPGroup`,
  `Papers.arxiv_2506_21163.exists_subgroup_natCard_eq_of_isPGroup`
* `Papers.arxiv_2506_21163.numInvolutions_le_of_injective`,
  `Papers.arxiv_2506_21163.numInvolutions_subgroup_le`,
  `Papers.arxiv_2506_21163.cyclicSubgroupCount_le_of_injective`,
  `Papers.arxiv_2506_21163.cyclicSubgroupCount_subgroup_le`
* `Papers.arxiv_2506_21163.numInvolutions_modularMaximalCyclicGroup_two`,
  `Papers.arxiv_2506_21163.numInvolutions_semidihedralGroup`,
  `Papers.arxiv_2506_21163.natCard_two_pow_eq_one_add_numInvolutions_add_four_eight`
* `Papers.arxiv_2506_21163.isCyclic_of_isPGroup_two_of_isMulCommutative_of_numInvolutions_le_one`,
  `Papers.arxiv_2506_21163.isCyclic_or_quaternion_of_isPGroup_two_of_numInvolutions_eq_one`,
  `Papers.arxiv_2506_21163.isCyclic_or_quaternion_of_natCard_eq_two_pow_of_numInvolutions_eq_one`
* `Papers.arxiv_2506_21163.nonempty_mulEquiv_zmod_two_pow_pred_prod_two_of_isMulCommutative`,
  `Papers.arxiv_2506_21163.nonempty_mulEquiv_zmod_four_prod_two_of_card_8`,
  `Papers.arxiv_2506_21163.nonempty_mulEquiv_zmod_four_prod_two_of_card_8_of_numInv_eq_three`,
  `Papers.arxiv_2506_21163.nonempty_mulEquiv_zmod_eight_prod_two_of_card_16`,
  `Papers.arxiv_2506_21163.nonempty_mulEquiv_card_16_of_orderOf_eight_of_numInv_eq_three`

## Source correspondence

Citing `Classification.tex` (`arXiv:2506.21163v2`):
* Section 3.1 (`\label{Lemma2}`, lines 393–417): `exists_subgroup_natCard_eq_of_isPGroup`,
  `isCyclic_or_quaternion_of_isPGroup_two_of_numInvolutions_eq_one`.
* Section 3.2 (`\label{lemma6}`, lines 497–504; `\label{lemma7}`, lines 505–512):
  `nonempty_mulEquiv_zmod_eight_prod_two_of_card_16`,
  `nonempty_mulEquiv_card_16_of_orderOf_eight_of_numInv_eq_three`,
  `nonempty_mulEquiv_zmod_four_prod_two_of_card_8`.
* Section 3.4 (`\label{lemma8}`, lines 599–621; `\label{lemma9}`, lines 623–629):
  `isCyclic_of_isPGroup_two_of_isMulCommutative_of_numInvolutions_le_one`,
  `isCyclic_or_quaternion_of_natCard_eq_two_pow_of_numInvolutions_eq_one`.
-/

public section

namespace Papers.arxiv_2506_21163

open Subgroup

/-! ### 1. Subgroups of Prescribed Prime-Power Order -/

section SubgroupsOfPrimePower

/-- Every finite $p$-group of cardinality $p^n$ admits a normal subgroup of cardinality $p^k$ for
every $k \le n$. -/
theorem exists_normal_subgroup_natCard_eq_of_isPGroup {p : ℕ} [hp : Fact p.Prime] {G : Type*}
    [Group G] (hG : IsPGroup p G) {n k : ℕ} (hcard : Nat.card G = p ^ n) (hk : k ≤ n) :
    ∃ H : Subgroup G, H.Normal ∧ Nat.card H = p ^ k := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero n hp.out.ne_zero)
  obtain ⟨H, hHnorm, -, -, hHcard⟩ := hG.exists_normal_between_card_eq_pow (M := ⊥) (N := ⊤)
    bot_le (a := 0) (b := n) (k := k) (by simp) (by simpa using hcard) (Nat.zero_le k) hk
  exact ⟨H, hHnorm, hHcard⟩

/-- Every finite $p$-group of cardinality $p^n$ admits a subgroup of cardinality $p^k$ for every
$k \le n$. -/
theorem exists_subgroup_natCard_eq_of_isPGroup {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsPGroup p G) {n k : ℕ} (hcard : Nat.card G = p ^ n) (hk : k ≤ n) :
    ∃ H : Subgroup G, Nat.card H = p ^ k := by
  obtain ⟨H, -, hHcard⟩ := exists_normal_subgroup_natCard_eq_of_isPGroup hG hcard hk
  exact ⟨H, hHcard⟩

end SubgroupsOfPrimePower

/-! ### 2. Monotonicity and Canonical Involution Counts -/

section MonotonicityAndCounts

/-- An injective group homomorphism $f : H \to_* G$ into a finite group $G$ satisfies
$\mathcal{O}_2(H) \le \mathcal{O}_2(G)$. -/
theorem numInvolutions_le_of_injective {H G : Type*} [Group H] [Group G] [Finite G]
    (f : H →* G) (hf : Function.Injective f) :
    Group.numInvolutions H ≤ Group.numInvolutions G := by
  classical
  have : Finite {x : G // Group.IsInvolution x} := Subtype.finite
  rw [Group.numInvolutions_def, Group.numInvolutions_def]
  exact Nat.card_le_card_of_injective
    (fun x ↦ ⟨f x.1, x.2.map_of_injective hf⟩)
    fun x y hxy ↦ Subtype.ext (hf (congrArg Subtype.val hxy))

/-- Any subgroup $H \le G$ of a finite group $G$ satisfies $\mathcal{O}_2(H) \le \mathcal{O}_2(G)$.
-/
theorem numInvolutions_subgroup_le {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    Group.numInvolutions H ≤ Group.numInvolutions G :=
  numInvolutions_le_of_injective H.subtype H.subtype_injective

/-- An injective group homomorphism $f : H \to_* G$ into a finite group $G$ satisfies
$n_d(H) \le n_d(G)$ for every $d \in \mathbb{N}$. -/
theorem cyclicSubgroupCount_le_of_injective {H G : Type*} [Group H] [Group G] [Finite G]
    (f : H →* G) (hf : Function.Injective f) (d : ℕ) :
    Group.cyclicSubgroupCount H d ≤ Group.cyclicSubgroupCount G d := by
  classical
  have hfinSub : Finite (Subgroup G) :=
    Finite.of_injective (SetLike.coe : Subgroup G → Set G) SetLike.coe_injective
  have : Finite {K : Subgroup G // IsCyclic K ∧ Nat.card K = d} := Subtype.finite
  rw [Group.cyclicSubgroupCount_def, Group.cyclicSubgroupCount_def]
  refine Nat.card_le_card_of_injective
    (fun K ↦ ⟨K.1.map f,
      isCyclic_of_surjective (hH := K.2.1) _ (Subgroup.equivMapOfInjective K.1 f hf).surjective,
      (Subgroup.card_map_of_injective hf).trans K.2.2⟩)
    fun K L hKL ↦ Subtype.ext (Subgroup.map_injective hf (congrArg Subtype.val hKL))

/-- Any subgroup $H \le G$ of a finite group $G$ satisfies $n_d(H) \le n_d(G)$ for every
$d \in \mathbb{N}$. -/
theorem cyclicSubgroupCount_subgroup_le {G : Type*} [Group G] [Finite G] (H : Subgroup G) (d : ℕ) :
    Group.cyclicSubgroupCount H d ≤ Group.cyclicSubgroupCount G d :=
  cyclicSubgroupCount_le_of_injective H.subtype H.subtype_injective d

private lemma numInvolutions_add_one_eq_natCard_sq_eq_one (G : Type*) [Group G] [Finite G] :
    Group.numInvolutions G + 1 = Nat.card {g : G // g ^ 2 = 1} := by
  classical
  let e : {g : G // g ^ 2 = 1} ≃ {x : G // Group.IsInvolution x} ⊕ Unit :=
    { toFun := fun g ↦
        if h1 : g.1 = 1 then Sum.inr ()
        else Sum.inl ⟨g.1, g.2, h1⟩
      invFun := fun
        | Sum.inl x => ⟨x.1, x.2.sq_eq_one⟩
        | Sum.inr () => ⟨1, one_pow 2⟩
      left_inv := by
        rintro ⟨g, hg⟩
        by_cases h1 : g = 1
        · subst h1; simp
        · simp [h1]
      right_inv := by
        rintro (⟨x, hx⟩ | ⟨⟩)
        · simp [hx.ne_one]
        · simp }
  have : Finite {x : G // Group.IsInvolution x} := Subtype.finite
  have h1 := Nat.card_congr e
  rw [Nat.card_sum, show Nat.card Unit = 1 from Nat.card_unique, ← Group.numInvolutions_def] at h1
  exact h1.symm

private lemma zmod_two_mul_eq_zero_iff (m : ℕ) (i : ZMod (2 * m)) :
    (2 : ZMod (2 * m)) * i = 0 ↔ i = 0 ∨ i = (m : ZMod (2 * m)) := by
  constructor
  · intro hi
    rcases eq_or_ne m 0 with rfl | hm0
    · left
      change (2 : ZMod 0) * i = 0 at hi
      exact (mul_eq_zero.mp hi).resolve_left (by decide)
    · have : NeZero (2 * m) := ⟨Nat.mul_ne_zero two_ne_zero hm0⟩
      have hi_nat : (2 * m) ∣ 2 * i.val := by
        have h0 : ((2 * i.val : ℕ) : ZMod (2 * m)) = 0 := by
          push_cast
          simpa using hi
        exact (ZMod.natCast_eq_zero_iff (2 * i.val) (2 * m)).mp h0
      have hm_dvd : m ∣ i.val := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hi_nat
      obtain ⟨q, hq⟩ := hm_dvd
      have hlt : q * m < 2 * m := by rw [mul_comm q m, ← hq]; exact i.val_lt
      have hq2 : q < 2 := Nat.lt_of_mul_lt_mul_right hlt
      interval_cases q
      · left; exact (ZMod.val_eq_zero i).mp (by simpa using hq)
      · right
        have hval : i.val = m := by simpa using hq
        rw [← ZMod.natCast_zmod_val i, hval]
  · rintro (rfl | rfl)
    · simp
    · change ((2 : ℕ) : ZMod (2 * m)) * (m : ZMod (2 * m)) = 0
      rw [← Nat.cast_mul, ZMod.natCast_self]

/-- For every $k \ge 1$, the modular maximal-cyclic $2$-group `ModularMaximalCyclicGroup 2 k` has
exactly $3$ involutions. -/
theorem numInvolutions_modularMaximalCyclicGroup_two {k : ℕ} (hk : 0 < k) :
    Group.numInvolutions (ModularMaximalCyclicGroup 2 k) = 3 := by
  have hsq_iff : ∀ g : ModularMaximalCyclicGroup 2 k,
      g ^ 2 = 1 ↔
        Multiplicative.toAdd g.left = 0 ∨
          Multiplicative.toAdd g.left = ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 2))) := by
    intro g
    rw [ModularMaximalCyclicGroup.sq_two, ← SemidirectProduct.inl.map_one,
      SemidirectProduct.inl_injective.eq_iff, ← ofAdd_zero,
      Multiplicative.ofAdd.injective.eq_iff]
    obtain ⟨u, hu⟩ := ModularMaximalCyclicGroup.isUnit_one_add_val_mul_two_pow hk
      (Multiplicative.toAdd g.right)
    rw [← hu, Units.mul_left_eq_zero]
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := pow_succ' 2 (k + 1)
    rcases g with ⟨x, y⟩
    change (2 : ZMod (2 ^ (k + 2))) * Multiplicative.toAdd x = 0 ↔
      Multiplicative.toAdd x = 0 ∨
        Multiplicative.toAdd x = ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 2)))
    generalize Multiplicative.toAdd x = i
    have h2 : ((2 : ℕ) : ZMod (2 ^ (k + 2))) = 2 := rfl
    rw [← h2]
    clear x y u hu h2
    revert i
    rw [hpow]
    exact fun i ↦ zmod_two_mul_eq_zero_iff (2 ^ (k + 1)) i
  let z0 : ZMod (2 ^ (k + 2)) := ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 2)))
  have hz0_ne : z0 ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff (2 ^ (k + 1)) (2 ^ (k + 2))).mp h0
    have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd
    omega
  let e : {g : ModularMaximalCyclicGroup 2 k // g ^ 2 = 1} ≃ ZMod 2 × ZMod 2 :=
    { toFun := fun g ↦
        (if Multiplicative.toAdd g.1.left = 0 then 0 else 1, Multiplicative.toAdd g.1.right)
      invFun := fun (i, j) ↦
        ⟨⟨if i = 0 then 1 else Multiplicative.ofAdd z0, Multiplicative.ofAdd j⟩,
          (hsq_iff _).mpr (by split_ifs <;> simp [z0])⟩
      left_inv := by
        rintro ⟨⟨x, y⟩, hg⟩
        rcases (hsq_iff ⟨x, y⟩).mp hg with hx0 | hxz
        · have hx1 : x = 1 := Multiplicative.toAdd.injective hx0
          subst hx1
          simp
        · have hne0 : Multiplicative.toAdd x ≠ 0 := hxz ▸ hz0_ne
          have hx_eq : x = Multiplicative.ofAdd z0 := Multiplicative.toAdd.injective hxz
          simp [hne0, ← hx_eq]
      right_inv := by
        rintro ⟨i, j⟩
        fin_cases i
        · change (if (0 : ZMod (2 ^ (k + 2))) = 0 then (0 : ZMod 2) else 1, j) = (0, j)
          simp
        · change (if z0 = 0 then (0 : ZMod 2) else 1, j) = (1, j)
          simp [hz0_ne] }
  have hcard4 : Nat.card {g : ModularMaximalCyclicGroup 2 k // g ^ 2 = 1} = 4 := by
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]
  have hplus := numInvolutions_add_one_eq_natCard_sq_eq_one (ModularMaximalCyclicGroup 2 k)
  omega

/-- For every $k \in \mathbb{N}$, the semidihedral group `SemidihedralGroup k` has
$2^{k+2} + 1$ involutions. -/
theorem numInvolutions_semidihedralGroup (k : ℕ) :
    Group.numInvolutions (SemidihedralGroup k) = 2 ^ (k + 2) + 1 := by
  have : Finite (SemidihedralGroup k) :=
    Nat.finite_of_card_ne_zero (by rw [SemidihedralGroup.nat_card]; positivity)
  have hplus := numInvolutions_add_one_eq_natCard_sq_eq_one (SemidihedralGroup k)
  rw [SemidihedralGroup.natCard_sq_eq_one] at hplus
  omega

/-- Involution count of `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`:
$\mathcal{O}_2(C_2 \times C_2) = 3$. -/
theorem numInvolutions_zmod_two_prod_two :
    Group.numInvolutions (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) = 3 := by
  rw [Group.numInvolutions_prod, Group.numInvolutions_multiplicative_zmod 2]
  decide

private lemma not_nonempty_mulEquiv_zmod_two_prod_two_of_numInvolutions_le_two
    (G : Type*) [Group G] [Finite G] (hinv : Group.numInvolutions G ≤ 2)
    (H : Subgroup G) :
    ¬ Nonempty (H ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  rintro ⟨e⟩
  have h1 := numInvolutions_subgroup_le H
  rw [e.numInvolutions_eq, numInvolutions_zmod_two_prod_two] at h1
  omega

end MonotonicityAndCounts

/-! ### 3. Commutative $2$-Groups with $\mathcal{O}_2(G) \le 1$ and Roquette's Theorem -/

section UniqueInvolutionClassification

/-- Any finite commutative $2$-group with $\mathcal{O}_2(G) \le 1$ is cyclic. -/
theorem isCyclic_of_isPGroup_two_of_isMulCommutative_of_numInvolutions_le_one
    {G : Type*} [Group G] [Finite G] [hcomm : IsMulCommutative G]
    (hG : IsPGroup 2 G) (hinv : Group.numInvolutions G ≤ 1) : IsCyclic G := by
  have hno := not_nonempty_mulEquiv_zmod_two_prod_two_of_numInvolutions_le_two G (by omega)
  rcases IsPGroup.isCyclic_or_quaternion_of_two_of_no_elemAbelian_sq hG hno with
    hcyc | ⟨k, hk, ⟨e⟩⟩
  · exact hcyc
  · exfalso
    have hQcomm : IsMulCommutative (QuaternionGroup (2 ^ k)) :=
      ⟨⟨fun x y ↦ e.symm.injective (by rw [map_mul, map_mul, hcomm.is_comm.comm])⟩⟩
    have hpow1 : 2 ^ k = 1 := QuaternionGroup.commutative_iff.mp hQcomm
    have hlt : 1 < 2 ^ k := one_lt_pow₀ (by decide : 1 < 2) (by omega)
    omega

/-- **Roquette's Theorem**: any finite $2$-group $G$ with $\mathcal{O}_2(G) = 1$ is isomorphic to
either a nontrivial cyclic $2$-group `Multiplicative (ZMod (2 ^ k))` ($k \ge 1$) or a generalized
quaternion $2$-group `QuaternionGroup (2 ^ (k - 2))` ($k \ge 3$). -/
theorem isCyclic_or_quaternion_of_isPGroup_two_of_numInvolutions_eq_one
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup 2 G)
    (hinv : Group.numInvolutions G = 1) :
    (∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃* Multiplicative (ZMod (2 ^ k)))) ∨
      (∃ k : ℕ, 3 ≤ k ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (k - 2)))) := by
  have hno := not_nonempty_mulEquiv_zmod_two_prod_two_of_numInvolutions_le_two G (by omega)
  rcases IsPGroup.isCyclic_or_quaternion_of_two_of_no_elemAbelian_sq hG hno with
    hcyc | ⟨j, hj, ⟨e⟩⟩
  · left
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨k, hk⟩ := hG.exists_card_eq
    have hk1 : 1 ≤ k := by
      have hpos : 0 < Nat.card {x : G // Group.IsInvolution x} := by
        rw [← Group.numInvolutions_def, hinv]; decide
      obtain ⟨⟨x, hx⟩⟩ := Nat.card_pos_iff.mp hpos
      have : Nontrivial G := ⟨⟨x, 1, hx.ne_one⟩⟩
      have h1lt : 1 < Nat.card G := Finite.one_lt_card
      rw [hk] at h1lt
      by_contra hk0
      rw [show k = 0 by omega, pow_zero] at h1lt
      omega
    exact ⟨k, hk1, ⟨(zmodCyclicMulEquiv hcyc).symm.trans
      (AddEquiv.toMultiplicative (ZMod.ringEquivCongr hk).toAddEquiv)⟩⟩
  · right
    exact ⟨j + 2, by omega, ⟨e⟩⟩

/-- Cardinality-indexed form of Roquette's theorem: if `Nat.card G = 2 ^ n` and
$\mathcal{O}_2(G) = 1$, then either $n \ge 1$ and $G \simeq^* C_{2^n}$, or $n \ge 3$ and
$G \simeq^* Q_{2^{n-2}}$. -/
theorem isCyclic_or_quaternion_of_natCard_eq_two_pow_of_numInvolutions_eq_one
    {G : Type*} [Group G] {n : ℕ} (hcard : Nat.card G = 2 ^ n)
    (hinv : Group.numInvolutions G = 1) :
    (1 ≤ n ∧ Nonempty (G ≃* Multiplicative (ZMod (2 ^ n)))) ∨
      (3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hG : IsPGroup 2 G := IsPGroup.of_card hcard
  rcases isCyclic_or_quaternion_of_isPGroup_two_of_numInvolutions_eq_one hG hinv with
    ⟨k, hk, ⟨e⟩⟩ | ⟨k, hk, ⟨e⟩⟩
  · have hpow : 2 ^ n = 2 ^ k := by
      rw [← hcard, Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    obtain rfl := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
    exact Or.inl ⟨hk, ⟨e⟩⟩
  · have hpow : 2 ^ n = 2 ^ k := by
      rw [← hcard, Nat.card_congr e.toEquiv, QuaternionGroup.nat_card,
        show 4 = 2 ^ 2 by decide, ← pow_add, show 2 + (k - 2) = k by omega]
    obtain rfl := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
    exact Or.inr ⟨hk, ⟨e⟩⟩

end UniqueInvolutionClassification

/-! ### 4. Classification of Order-8 and Order-16 $2$-Groups and Order Upper Bound -/

section OrderEightAndSixteenRecognition

/-- Any commutative group $L$ of order $2^n$ ($n \ge 2$) possessing an element of order $2^{n-1}$
and no element of order $2^n$ is isomorphic to
$\mathrm{Multiplicative}(\mathbb{Z}/2^{n-1}\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
theorem nonempty_mulEquiv_zmod_two_pow_pred_prod_two_of_isMulCommutative
    {L : Type*} [Group L] [hcomm : IsMulCommutative L] {n : ℕ} (hn : 2 ≤ n)
    (hcard : Nat.card L = 2 ^ n) (hord : ∃ x : L, orderOf x = 2 ^ (n - 1))
    (hno : ∀ x : L, orderOf x ≠ 2 ^ n) :
    Nonempty (L ≃* Multiplicative (ZMod (2 ^ (n - 1))) × Multiplicative (ZMod 2)) := by
  have : Finite L := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hnc : ¬ IsCyclic L := fun hcyc ↦ by
    obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := L)
    exact hno x (hx.trans hcard)
  obtain ⟨a, ha⟩ := hord
  let A : Subgroup L := Subgroup.zpowers a
  have hcardA : Nat.card A = 2 ^ (n - 1) := by rw [Nat.card_zpowers, ha]
  have hlt : Nat.card A < Nat.card L := by
    rw [hcardA, hcard]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  obtain ⟨b, hb⟩ : ∃ b : L, b ∉ Subgroup.zpowers a := by
    by_contra hall
    push Not at hall
    have htop : A = ⊤ := eq_top_iff.mpr fun x _ ↦ hall x
    have hcard_eq : Nat.card A = Nat.card L := by rw [htop, Subgroup.card_top]
    omega
  have hidx : A.index = 2 := by
    have hmul := A.card_mul_index
    rw [hcardA, hcard, show 2 ^ n = 2 ^ (n - 1) * 2 by rw [← pow_succ]; congr 1; omega] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  have hb2 : b ^ 2 ∈ Subgroup.zpowers a := by
    have : A.Normal := Subgroup.normal_of_isMulCommutative A
    have hcardQ : Nat.card (L ⧸ A) = 2 := by rw [← Subgroup.index_eq_card, hidx]
    change b ^ 2 ∈ A
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hcardQ, pow_card_eq_one']
  have hgen : Subgroup.closure ({a, b} : Set L) = ⊤ := by
    let K : Subgroup L := Subgroup.closure ({a, b} : Set L)
    have hAK : A < K := lt_of_le_of_ne
      (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (by simp))) fun heq ↦ by
      have hmem : b ∈ K := Subgroup.subset_closure (by simp)
      rw [← heq] at hmem
      exact hb hmem
    have hltK : Nat.card A < Nat.card K :=
      lt_of_le_of_ne (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hAK.le))
        fun heq ↦ hAK.ne (Subgroup.eq_of_le_of_card_ge hAK.le heq.ge)
    have hdvd : Nat.card K ∣ 2 ^ n := hcard ▸ K.card_subgroup_dvd_card
    obtain ⟨m, hm, hmcard⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hmn : m = n := by
      by_contra hne
      have hm_le : m ≤ n - 1 := by omega
      have hleK : Nat.card K ≤ Nat.card A := by
        rw [hmcard, hcardA]
        exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm_le
      omega
    exact Subgroup.eq_top_of_card_eq K (by rw [hmcard, hmn, hcard])
  obtain ⟨e⟩ := IsPGroup.nonempty_mulEquiv_prod_two_pow hn hcard hnc ha hb hb2 hgen
    (hcomm.is_comm.comm b a)
  exact ⟨e.trans MulEquiv.prodComm⟩

/-- Any commutative group $L$ of order $8$ having an element of order $4$ and no element of order
$8$ is isomorphic to
$\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
theorem nonempty_mulEquiv_zmod_four_prod_two_of_card_8
    {L : Type*} [Group L] [IsMulCommutative L] (hcard : Nat.card L = 8)
    (h4 : ∃ x : L, orderOf x = 4) (h8 : ∀ x : L, orderOf x ≠ 8) :
    Nonempty (L ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) :=
  nonempty_mulEquiv_zmod_two_pow_pred_prod_two_of_isMulCommutative (n := 3) (by decide)
    (by simpa using hcard) (by simpa using h4) (by simpa using h8)

/-- Any group $L$ of order $8$ having an element of order $4$ and $\mathcal{O}_2(L) = 3$ is
isomorphic to
$\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$
without requiring commutativity as a hypothesis. -/
theorem nonempty_mulEquiv_zmod_four_prod_two_of_card_8_of_numInv_eq_three
    {L : Type*} [Group L] (hcard : Nat.card L = 8)
    (h4 : ∃ x : L, orderOf x = 4) (hinv : Group.numInvolutions L = 3) :
    Nonempty (L ≃* Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) := by
  have : Finite L := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  have hnc : ¬ IsCyclic L := fun hcyc ↦ by
    have h1 := hcyc.numInvolutions_eq
    rw [hcard, hinv] at h1
    simp at h1
  obtain ⟨a, ha⟩ := h4
  have hidx : (Subgroup.zpowers a).index = 2 := by
    have hmul := (Subgroup.zpowers a).card_mul_index
    rw [Nat.card_zpowers, ha, hcard] at hmul
    omega
  rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two
      (n := 3) (by simpa using hcard) hnc hidx with
    he | ⟨hn4, -⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨hn4, -⟩
  · exact he.map (·.trans MulEquiv.prodComm)
  · omega
  · exfalso
    have h5 := e.numInvolutions_eq
    rw [hinv, DihedralGroup.numInvolutions_eq] at h5
    simp at h5
  · exfalso
    have h1 := e.numInvolutions_eq
    rw [hinv, QuaternionGroup.numInvolutions_eq] at h1
    omega
  · omega

/-- Any commutative group $L$ of order $16$ having an element of order $8$ and no element of order
$16$ is isomorphic to
$\mathrm{Multiplicative}(\mathbb{Z}/8\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
theorem nonempty_mulEquiv_zmod_eight_prod_two_of_card_16
    {L : Type*} [Group L] [IsMulCommutative L] (hcard : Nat.card L = 16)
    (h8 : ∃ x : L, orderOf x = 8) (h16 : ∀ x : L, orderOf x ≠ 16) :
    Nonempty (L ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) :=
  nonempty_mulEquiv_zmod_two_pow_pred_prod_two_of_isMulCommutative (n := 4) (by decide)
    (by simpa using hcard) (by simpa using h8) (by simpa using h16)

/-- Any group $L$ of order $16$ having an element of order $8$ and $\mathcal{O}_2(L) = 3$ is
isomorphic to either
$\mathrm{Multiplicative}(\mathbb{Z}/8\mathbb{Z}) \times
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$
or `ModularMaximalCyclicGroup 2 1` ($M_{16}$). -/
theorem nonempty_mulEquiv_card_16_of_orderOf_eight_of_numInv_eq_three
    {L : Type*} [Group L] (hcard : Nat.card L = 16)
    (h8 : ∃ x : L, orderOf x = 8) (hinv : Group.numInvolutions L = 3) :
    Nonempty (L ≃* Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) ∨
      Nonempty (L ≃* ModularMaximalCyclicGroup 2 1) := by
  have : Finite L := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  have hnc : ¬ IsCyclic L := fun hcyc ↦ by
    have h1 := hcyc.numInvolutions_eq
    rw [hcard, hinv] at h1
    simp at h1
  obtain ⟨a, ha⟩ := h8
  have hidx : (Subgroup.zpowers a).index = 2 := by
    have hmul := (Subgroup.zpowers a).card_mul_index
    rw [Nat.card_zpowers, ha, hcard] at hmul
    omega
  rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two
      (n := 4) (by simpa using hcard) hnc hidx with
    he | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩ | ⟨_, ⟨e⟩⟩
  · exact Or.inl (he.map (·.trans MulEquiv.prodComm))
  · exact Or.inr ⟨e⟩
  · exfalso
    have h9 := e.numInvolutions_eq
    rw [hinv, DihedralGroup.numInvolutions_eq] at h9
    simp at h9
  · exfalso
    have h1 := e.numInvolutions_eq
    rw [hinv, QuaternionGroup.numInvolutions_eq] at h1
    omega
  · exfalso
    have h5 := e.numInvolutions_eq
    rw [hinv, numInvolutions_semidihedralGroup] at h5
    omega

private lemma exists_order_16_of_sixteen_le_orderOf {G : Type*} [Group G] (hG : IsPGroup 2 G)
    {x : G} (hx : 16 ≤ orderOf x) : ∃ y : G, orderOf y = 16 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hG) x
  have hk4 : 4 ≤ k := by
    rw [hk] at hx
    by_contra hlt
    have hle : 2 ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
    omega
  refine ⟨x ^ (2 ^ (k - 4)), ?_⟩
  rw [orderOf_pow' x (by positivity), hk, Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega)),
    Nat.pow_div (by omega) (by decide), show k - (k - 4) = 4 by omega]

private lemma cyclicSubgroupCount_eq_zero_of_not_dvd {G : Type*} [Group G]
    {d : ℕ} (hd : ¬ d ∣ Nat.card G) : Group.cyclicSubgroupCount G d = 0 := by
  rw [Group.cyclicSubgroupCount_def]
  have : IsEmpty {H : Subgroup G // IsCyclic H ∧ Nat.card H = d} :=
    ⟨fun ⟨H, _, hcard⟩ ↦ hd (hcard ▸ H.card_subgroup_dvd_card)⟩
  exact Nat.card_of_isEmpty

private lemma cyclicSubgroupCount_two_pow_eq_zero_of_no_16 {G : Type*} [Group G]
    (hG : IsPGroup 2 G) (h16 : ∀ x : G, orderOf x ≠ 16) {k : ℕ} (hk : 4 ≤ k) :
    Group.cyclicSubgroupCount G (2 ^ k) = 0 := by
  rw [Group.cyclicSubgroupCount_def]
  have : IsEmpty {H : Subgroup G // IsCyclic H ∧ Nat.card H = 2 ^ k} := by
    refine ⟨fun ⟨H, hHcyc, hHcard⟩ ↦ ?_⟩
    have : Finite H := Nat.finite_of_card_ne_zero (by rw [hHcard]; positivity)
    obtain ⟨x, hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
    have hx_ord : orderOf (x : G) = 2 ^ k := (Subgroup.orderOf_coe x).trans (hx.trans hHcard)
    have h16_le : 16 ≤ orderOf (x : G) := by
      rw [hx_ord]
      exact (show 16 = 2 ^ 4 by decide) ▸ Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
    obtain ⟨y, hy⟩ := exists_order_16_of_sixteen_le_orderOf hG h16_le
    exact h16 y hy
  exact Nat.card_of_isEmpty

/-- Order-partition identity for any finite $2$-group $G$ having no element of order $16$:
$|G| = 1 + \mathcal{O}_2(G) + 2 n_4(G) + 4 n_8(G)$. -/
theorem natCard_two_pow_eq_one_add_numInvolutions_add_four_eight
    {G : Type*} [Group G] {a : ℕ} (hcard : Nat.card G = 2 ^ a)
    (h16 : ∀ x : G, orderOf x ≠ 16) :
    Nat.card G = 1 + Group.numInvolutions G +
      2 * Group.cyclicSubgroupCount G 4 + 4 * Group.cyclicSubgroupCount G 8 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hG : IsPGroup 2 G := IsPGroup.of_card hcard
  have hpart := Group.natCard_eq_one_add_numInvolutions_add_sum G
  let S := (Nat.card G).divisors.filter (2 < ·)
  have hS_sub : S ⊆ insert 4 (insert 8 S) :=
    (Finset.subset_insert 8 S).trans (Finset.subset_insert 4 (insert 8 S))
  have hsum1 : ∑ d ∈ S, d.totient * Group.cyclicSubgroupCount G d =
      ∑ d ∈ insert 4 (insert 8 S), d.totient * Group.cyclicSubgroupCount G d := by
    refine Finset.sum_subset hS_sub fun d hd hdn ↦ ?_
    have hd_eq : d = 4 ∨ d = 8 := by
      simp only [Finset.mem_insert] at hd
      rcases hd with rfl | rfl | hdS
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (hdn hdS)
    have hd_ndvd : ¬ d ∣ Nat.card G := fun hdvd ↦ hdn <| by
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, Nat.card_pos.ne'⟩, ?_⟩
      rcases hd_eq with rfl | rfl <;> decide
    rw [cyclicSubgroupCount_eq_zero_of_not_dvd hd_ndvd, mul_zero]
  have hsum2 : ∑ d ∈ ({4, 8} : Finset ℕ), d.totient * Group.cyclicSubgroupCount G d =
      ∑ d ∈ insert 4 (insert 8 S), d.totient * Group.cyclicSubgroupCount G d := by
    refine Finset.sum_subset ?_ fun d hd hdn ↦ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      rcases hd with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have hdS : d ∈ S := by
        simp only [Finset.mem_insert] at hd
        rcases hd with rfl | rfl | hdS
        · exact False.elim (hdn (by simp))
        · exact False.elim (hdn (by simp))
        · exact hdS
      have hne4 : d ≠ 4 := fun h4 ↦ hdn (by simp [h4])
      have hne8 : d ≠ 8 := fun h8 ↦ hdn (by simp [h8])
      have h2lt : 2 < d := (Finset.mem_filter.mp hdS).2
      simp only [S, Finset.mem_filter, Nat.mem_divisors, hcard] at hdS
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdS.1.1 with ⟨k, _, hk_eq⟩
      rw [hk_eq] at hne4 hne8 h2lt
      have hk4 : 4 ≤ k := by
        by_contra hlt
        have hk3 : k ≤ 3 := by omega
        interval_cases k
        · omega
        · omega
        · exact False.elim (hne4 rfl)
        · exact False.elim (hne8 rfl)
      rw [hk_eq, cyclicSubgroupCount_two_pow_eq_zero_of_no_16 hG h16 hk4, mul_zero]
  have h48 : ∑ d ∈ ({4, 8} : Finset ℕ), d.totient * Group.cyclicSubgroupCount G d =
      2 * Group.cyclicSubgroupCount G 4 + 4 * Group.cyclicSubgroupCount G 8 := by
    rw [Finset.sum_pair (by decide : (4 : ℕ) ≠ 8)]
    have hφ4 : Nat.totient 4 = 2 := by decide
    have hφ8 : Nat.totient 8 = 4 := by decide
    rw [hφ4, hφ8]
  rw [hpart, hsum1, ← hsum2, h48, ← add_assoc]

end OrderEightAndSixteenRecognition

end Papers.arxiv_2506_21163

end
