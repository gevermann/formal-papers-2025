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
public import PaperLib.GroupTheory.SpecificGroups.Dihedral
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.GroupTheory.Perm.Fin

import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.Two
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Concrete Group Models and Invariants for arXiv:2506.21163v2

This module constructs explicit Lean 4 models on canonical shared carriers
(`Multiplicative (ZMod n)`, `DihedralGroup n`, `QuaternionGroup n`,
`ModularMaximalCyclicGroup 2 1`, `SplitMetacyclicGroup`, `SemidirectProduct`, and
`Equiv.Perm (Fin 3)`) for concrete finite groups appearing in Chhajer, Hatui, and Sharma,
*Finite groups with nearly half as many cyclic subgroups as elements* (`arXiv:2506.21163v2`), and
computes their exact group orders, total cyclic subgroup counts $|C(G)|$, and involution counts
$\mathcal{O}_2(G)$:

1. **Dicyclic semidirect and split-metacyclic models**:
   - `Z3SemidirectZ4` ($\mathbb{Z}_3 \rtimes \mathbb{Z}_4$, order $12$, $|C| = 7$,
     $\mathcal{O}_2 = 1$) with explicit isomorphism `quaternionGroupThreeMulEquiv` from $Q_{12}$.
   - `Z3SemidirectQ8` ($\mathbb{Z}_3 \rtimes Q_8$, order $24$, $|C| = 12$,
     $\mathcal{O}_2 = 1$) with explicit isomorphism `quaternionGroupSixMulEquiv` from $Q_{24}$.
   - `SmallGroup20_1` ($\mathbb{Z}_5 \rtimes \mathbb{Z}_4$, order $20$, $|C| = 9$,
     $\mathcal{O}_2 = 1$) with explicit isomorphism `quaternionGroupFiveMulEquiv` from $Q_{20}$.
2. **Order-$32$ and order-$48$ semidirect models**:
   - `SmallGroup32_13` ($\mathbb{Z}_8 \rtimes_3 \mathbb{Z}_4$, order $32$, $|C| = 16$,
     $\mathcal{O}_2 = 3$).
   - `SmallGroup32_14` ($\mathbb{Z}_8 \rtimes_7 \mathbb{Z}_4$, order $32$, $|C| = 16$,
     $\mathcal{O}_2 = 3$).
   - `q8SwapAut` and `SmallGroup32_10` ($Q_8 \rtimes \mathbb{Z}_4$, order $32$, $|C| = 16$,
     $\mathcal{O}_2 = 3$).
   - `SmallGroup48_13` ($\mathbb{Z}_{12} \rtimes_{-1} \mathbb{Z}_4$, order $48$, $|C| = 24$,
     $\mathcal{O}_2 = 3$).
   - `q3InvAut` and `SmallGroup48_12` ($Q_{12} \rtimes \mathbb{Z}_4$, order $48$, $|C| = 24$,
     $\mathcal{O}_2 = 3$).
3. **Symmetric group $S_3$ and modular $2$-group $M_{16}$**:
   - `permThreeMulEquivDihedralThree : Equiv.Perm (Fin 3) ≃* DihedralGroup 3`, order $6$,
     $|C(S_3)| = 5$, $\mathcal{O}_2(S_3) = 3$.
   - `ModularMaximalCyclicGroup 2 1` ($M_{16}$), order $16$, $|C(M_{16})| = 8$,
     $\mathcal{O}_2(M_{16}) = 3$.
4. **Direct products**:
   - Exact cardinalities, $|C(G)|$, and $\mathcal{O}_2(G)$ for $C_8 \times C_2$,
     $Q_{16} \times C_2$, $C_{12} \times C_2$, $C_4 \times (\mathbb{Z}_3 \rtimes \mathbb{Z}_4)$,
     $C_2 \times (\mathbb{Z}_3 \rtimes Q_8)$, $C_2 \times C_4$, and $C_2 \times D_8$.
5. **Pairwise non-isomorphism of `SmallGroup48_12`**:
   - Proofs that `SmallGroup48_12` has two distinct cyclic subgroups of order $12$ and is pairwise
     non-isomorphic to $C_{12} \times C_2$, $C_4 \times (\mathbb{Z}_3 \rtimes \mathbb{Z}_4)$,
     `SmallGroup48_13`, and $C_2 \times (\mathbb{Z}_3 \rtimes Q_8)$.

## Main declarations

* `Z3SemidirectZ4`, `Z3SemidirectQ8`, `SmallGroup20_1`, `SmallGroup32_13`, `SmallGroup32_14`,
  `SmallGroup32_10`, `SmallGroup48_13`, `SmallGroup48_12` (with `natCard_*`, `numCyclicSubgroups_*`,
  `numInvolutions_*`).
* `quaternionGroupThreeMulEquiv`, `quaternionGroupSixMulEquiv`, `quaternionGroupFiveMulEquiv`,
  `permThreeMulEquivDihedralThree`.
* `natCard_zmod8_prod_zmod2`..`numInvolutions_zmod2_prod_dihedralFour`,
  `exists_two_cyclicSubgroups_order_twelve_smallGroup48_12`,
  `not_nonempty_mulEquiv_smallGroup48_12_*`.

## Source correspondence

Citing `Classification.tex` (`arXiv:2506.21163v2`):
* `\label{mainresult_2}`, `\label{lemma9}`.
-/

public section

namespace Papers.arxiv_2506_21163

/-! ### 1. Private Element-Order and Semidirect-Product Counting Helpers -/

section PrivateHelpers

private lemma orderOf_eq_of_dvd {G : Type*} [Group G] {x : G} {n : ℕ} (hn : 0 < n)
    (hpow : x ^ n = 1) (hstrict : ∀ d : ℕ, d ∣ n → d < n → x ^ d ≠ 1) : orderOf x = n := by
  have hdvd : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one hpow
  rcases eq_or_lt_of_le (Nat.le_of_dvd hn hdvd) with h | h
  · exact h
  · exact False.elim (hstrict (orderOf x) hdvd h (pow_orderOf_eq_one x))

private lemma orderOf_eq_four {G : Type*} [Group G] {x : G} (h4 : x ^ 4 = 1) (h2 : x ^ 2 ≠ 1) :
    orderOf x = 4 :=
  orderOf_eq_of_dvd (by decide) h4 fun d hd hlt hxd ↦ by
    rcases (by decide : ∀ d ∈ Finset.Ico 1 4, d ∣ 4 → d = 1 ∨ d = 2) d
      (Finset.mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos hd (by decide), hlt⟩) hd with rfl | rfl
    · exact h2 (by rw [pow_one] at hxd; rw [hxd, one_pow])
    · exact h2 hxd

private lemma orderOf_eq_six {G : Type*} [Group G] {x : G}
    (h6 : x ^ 6 = 1) (h2 : x ^ 2 ≠ 1) (h3 : x ^ 3 ≠ 1) : orderOf x = 6 :=
  orderOf_eq_of_dvd (by decide) h6 fun d hd hlt hxd ↦ by
    rcases (by decide : ∀ d ∈ Finset.Ico 1 6, d ∣ 6 → d = 1 ∨ d = 2 ∨ d = 3) d
      (Finset.mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos hd (by decide), hlt⟩) hd with rfl | rfl | rfl
    · exact h2 (by rw [pow_one] at hxd; rw [hxd, one_pow])
    · exact h2 hxd
    · exact h3 hxd

private lemma orderOf_eq_twelve {G : Type*} [Group G] {x : G}
    (h12 : x ^ 12 = 1) (h4 : x ^ 4 ≠ 1) (h6 : x ^ 6 ≠ 1) : orderOf x = 12 :=
  orderOf_eq_of_dvd (by decide) h12 fun d hd hlt hxd ↦ by
    rcases (by decide : ∀ d ∈ Finset.Ico 1 12, d ∣ 12 → d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6) d
      (Finset.mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos hd (by decide), hlt⟩) hd with
      rfl | rfl | rfl | rfl | rfl
    · exact h4 (by rw [pow_one] at hxd; rw [hxd, one_pow])
    · exact h4 (by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hxd, one_pow])
    · exact h6 (by rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hxd, one_pow])
    · exact h4 hxd
    · exact h6 hxd

private def quaternionGroupEquivSum (n : ℕ) : QuaternionGroup n ≃ ZMod (2 * n) ⊕ ZMod (2 * n) where
  toFun | .a i => Sum.inl i | .xa i => Sum.inr i
  invFun | Sum.inl i => .a i | Sum.inr i => .xa i
  left_inv g := by rcases g with i | i <;> rfl
  right_inv x := by rcases x with i | i <;> rfl

private lemma sum_quaternionGroup {n : ℕ} [NeZero n] {M : Type*} [AddCommMonoid M]
    (h : QuaternionGroup n → M) :
    (∑ q : QuaternionGroup n, h q) =
      (∑ i : ZMod (2 * n), h (.a i)) + (∑ i : ZMod (2 * n), h (.xa i)) := by
  rw [Fintype.sum_equiv (quaternionGroupEquivSum n) h
    (fun x ↦ Sum.elim (fun i ↦ h (.a i)) (fun i ↦ h (.xa i)) x)
    (fun q ↦ by rcases q with i | i <;> rfl), Fintype.sum_sum_type]; rfl

private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (g : ZMod 2 → M) :
    (∑ i : ZMod 2, g i) = g 0 + g 1 := by
  rw [Fintype.sum_equiv (ZMod.finEquiv 2).toEquiv.symm g
    (fun i : Fin 2 ↦ g ((ZMod.finEquiv 2) i))
    (fun x ↦ congrArg g ((ZMod.finEquiv 2).apply_symm_apply x).symm), Fin.sum_univ_two]; rfl

private lemma sum_zmod_four {M : Type*} [AddCommMonoid M] (g : ZMod 4 → M) :
    (∑ i : ZMod 4, g i) = g 0 + g 1 + g 2 + g 3 := by
  rw [Fintype.sum_equiv (ZMod.finEquiv 4).toEquiv.symm g
    (fun i : Fin 4 ↦ g ((ZMod.finEquiv 4) i))
    (fun x ↦ congrArg g ((ZMod.finEquiv 4).apply_symm_apply x).symm), Fin.sum_univ_four]; rfl

private lemma sum_zmod_six {M : Type*} [AddCommMonoid M] (g : ZMod 6 → M) :
    (∑ i : ZMod 6, g i) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 := by
  rw [Fintype.sum_equiv (ZMod.finEquiv 6).toEquiv.symm g
    (fun i : Fin 6 ↦ g ((ZMod.finEquiv 6) i))
    (fun x ↦ congrArg g ((ZMod.finEquiv 6).apply_symm_apply x).symm), Fin.sum_univ_six]; rfl

private lemma totient_lcm_two (m : ℕ) : (Nat.lcm m 2).totient = m.totient := by
  by_cases h2 : 2 ∣ m
  · rw [Nat.lcm_eq_left h2]
  · have hcop : Nat.Coprime m 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
    rw [hcop.lcm_eq_mul, Nat.totient_mul hcop, Nat.totient_two, mul_one]

private lemma totient_two_mul_lcm_two (m : ℕ) :
    (2 * Nat.lcm m 2).totient = 2 * m.totient := by
  rw [Nat.totient_two_mul_of_even (even_iff_two_dvd.mpr (Nat.dvd_lcm_right m 2)), totient_lcm_two]

private lemma isInvolution_map {G H : Type*} [Group G] [Group H] (e : G ≃* H) {x : G}
    (hx : Group.IsInvolution x) : Group.IsInvolution (e x) :=
  ⟨by rw [← map_pow, hx.sq_eq_one, map_one],
    fun h ↦ hx.ne_one (e.injective (h.trans (map_one e).symm))⟩

private lemma splitMetacyclic_action_two_eq_one {m : ℕ} {u : (ZMod m)ˣ}
    (hu2 : u ^ 2 = 1) (hu4 : u ^ 4 = 1) :
    SplitMetacyclicGroup.action m 4 u hu4 (Multiplicative.ofAdd 2) = 1 := by
  ext x; obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [SplitMetacyclicGroup.action_ofAdd]
  have hpow : ((u ^ (ZMod.cast (2 : ZMod 4) : ℤ) : (ZMod m)ˣ) : ZMod m) = 1 := by
    have hcast : (ZMod.cast (2 : ZMod 4) : ℤ) = (2 : ℕ) := rfl
    rw [hcast, zpow_natCast, hu2, Units.val_one]
  rw [hpow, one_mul, MulAut.one_apply]

private lemma orderOf_semidirect_zmod4_two {N : Type*} [Group N] [Finite N]
    (φ : Multiplicative (ZMod 4) →* MulAut N)
    (hφ2 : φ (Multiplicative.ofAdd 2) = 1) (n : N) :
    orderOf (⟨n, Multiplicative.ofAdd 2⟩ : N ⋊[φ] Multiplicative (ZMod 4)) =
      Nat.lcm (orderOf n) 2 := by
  have : Finite (N ⋊[φ] Multiplicative (ZMod 4)) :=
    Finite.of_equiv (N × Multiplicative (ZMod 4)) SemidirectProduct.equivProd.symm
  let z : N ⋊[φ] Multiplicative (ZMod 4) := ⟨1, Multiplicative.ofAdd 2⟩
  have hcomm : Commute (⟨n, 1⟩ : N ⋊[φ] Multiplicative (ZMod 4)) z := by ext <;> simp [z, hφ2]
  have hmk : (⟨n, Multiplicative.ofAdd 2⟩ : N ⋊[φ] Multiplicative (ZMod 4)) = ⟨n, 1⟩ * z := by
    ext <;> simp [z]
  have hord_two : orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  refine Nat.dvd_antisymm ?_ ?_
  · rw [orderOf_dvd_iff_pow_eq_one, hmk, hcomm.mul_pow]
    have hn : (⟨n, 1⟩ : N ⋊[φ] Multiplicative (ZMod 4)) ^ Nat.lcm (orderOf n) 2 = 1 := by
      rw [show (⟨n, 1⟩ : N ⋊[φ] Multiplicative (ZMod 4)) = SemidirectProduct.inl n from rfl,
        ← map_pow, orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _), map_one]
    have hz : z ^ Nat.lcm (orderOf n) 2 = 1 := by
      rw [show z = SemidirectProduct.inr (Multiplicative.ofAdd (2 : ZMod 4)) from rfl,
        ← map_pow, ← hord_two, orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _), map_one]
    rw [hn, hz, mul_one]
  · refine Nat.lcm_dvd ?_ ?_
    · rw [orderOf_dvd_iff_pow_eq_one]
      let k := orderOf (⟨n, Multiplicative.ofAdd 2⟩ : N ⋊[φ] Multiplicative (ZMod 4))
      have hpow : (⟨n, Multiplicative.ofAdd 2⟩ : N ⋊[φ] Multiplicative (ZMod 4)) ^ k =
          ⟨n ^ k, Multiplicative.ofAdd (2 : ZMod 4) ^ k⟩ := by
        induction k with
        | zero => simp
        | succ m ih =>
            rw [pow_succ, ih]; apply SemidirectProduct.ext
            · simp only [SemidirectProduct.mul_left, map_pow, hφ2, one_pow, MulAut.one_apply,
                ← pow_succ]
            · simp only [SemidirectProduct.mul_right, ← pow_succ]
      exact congrArg SemidirectProduct.left (hpow.symm.trans (pow_orderOf_eq_one _))
    · rw [← hord_two]
      exact orderOf_map_dvd SemidirectProduct.rightHom
        (⟨n, Multiplicative.ofAdd 2⟩ : N ⋊[φ] Multiplicative (ZMod 4))

private lemma orderOf_semidirect_zmod4_odd {N : Type*} [Group N] [Finite N]
    (φ : Multiplicative (ZMod 4) →* MulAut N)
    (hφ2 : φ (Multiplicative.ofAdd 2) = 1) (n : N) {j : ZMod 4}
    (hj_act : φ (Multiplicative.ofAdd j) = φ (Multiplicative.ofAdd 1))
    (hj_sq : Multiplicative.ofAdd j * Multiplicative.ofAdd j = Multiplicative.ofAdd 2)
    (hj_ord : orderOf (Multiplicative.ofAdd j) = 4) :
    orderOf (⟨n, Multiplicative.ofAdd j⟩ : N ⋊[φ] Multiplicative (ZMod 4)) =
      2 * Nat.lcm (orderOf (n * φ (Multiplicative.ofAdd 1) n)) 2 := by
  let g : N ⋊[φ] Multiplicative (ZMod 4) := ⟨n, Multiplicative.ofAdd j⟩
  have hg2 : g ^ 2 = ⟨n * φ (Multiplicative.ofAdd 1) n, Multiplicative.ofAdd 2⟩ := by
    dsimp only [g]; rw [sq]; apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, hj_act]
    · simp only [SemidirectProduct.mul_right, hj_sq]
  have h2dvd : 2 ∣ orderOf g := by
    have h4 : 4 ∣ orderOf g := by
      simpa [g, hj_ord] using orderOf_map_dvd SemidirectProduct.rightHom g
    exact dvd_trans (by decide : 2 ∣ 4) h4
  have hsq : orderOf (g ^ 2) = orderOf g / 2 := by
    rw [orderOf_pow' g (by decide), Nat.gcd_eq_right h2dvd]
  rw [← Nat.mul_div_cancel' h2dvd, ← hsq, hg2]
  exact congrArg (2 * ·) (orderOf_semidirect_zmod4_two φ hφ2 (n * φ (Multiplicative.ofAdd 1) n))

private theorem cast_numCyclicSubgroups_semidirect_zmod_four
    {N : Type*} [Group N] [Fintype N]
    (φ : Multiplicative (ZMod 4) →* MulAut N)
    (hφ2 : φ (Multiplicative.ofAdd 2) = 1) :
    (Group.numCyclicSubgroups (N ⋊[φ] Multiplicative (ZMod 4)) : ℚ) =
      2 * (Group.numCyclicSubgroups N : ℚ) +
        ∑ n : N, ((orderOf (n * φ (Multiplicative.ofAdd 1) n)).totient : ℚ)⁻¹ := by
  let _ : Fintype (N ⋊[φ] Multiplicative (ZMod 4)) :=
    Fintype.ofEquiv (N × Multiplicative (ZMod 4)) SemidirectProduct.equivProd.symm
  rw [Group.numCyclicSubgroups_eq_sum_totient_inv, Group.numCyclicSubgroups_eq_sum_totient_inv,
    Fintype.sum_equiv SemidirectProduct.equivProd _
      (fun p : N × Multiplicative (ZMod 4) ↦
        ((orderOf (⟨p.1, p.2⟩ : N ⋊[φ] Multiplicative (ZMod 4))).totient : ℚ)⁻¹)
      fun ⟨_, _⟩ ↦ rfl,
    Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hz4 :
      (∑ y : Multiplicative (ZMod 4),
          ((orderOf (⟨n, y⟩ : N ⋊[φ] Multiplicative (ZMod 4))).totient : ℚ)⁻¹) =
        ((orderOf (⟨n, 1⟩ : N ⋊[φ] Multiplicative (ZMod 4))).totient : ℚ)⁻¹ +
          ((orderOf (⟨n, Multiplicative.ofAdd 1⟩ :
            N ⋊[φ] Multiplicative (ZMod 4))).totient : ℚ)⁻¹ +
          ((orderOf (⟨n, Multiplicative.ofAdd 2⟩ :
            N ⋊[φ] Multiplicative (ZMod 4))).totient : ℚ)⁻¹ +
          ((orderOf (⟨n, Multiplicative.ofAdd 3⟩ :
            N ⋊[φ] Multiplicative (ZMod 4))).totient : ℚ)⁻¹ := by
    rw [Fintype.sum_equiv Multiplicative.toAdd
      (fun y : Multiplicative (ZMod 4) ↦
        ((orderOf (⟨n, y⟩ : N ⋊[φ] Multiplicative (ZMod 4))).totient : ℚ)⁻¹)
      (fun j : ZMod 4 ↦
        ((orderOf (⟨n, Multiplicative.ofAdd j⟩ :
          N ⋊[φ] Multiplicative (ZMod 4))).totient : ℚ)⁻¹) fun _ ↦ rfl,
      sum_zmod_four]; rfl
  rw [hz4]
  have h0 : orderOf (⟨n, 1⟩ : N ⋊[φ] Multiplicative (ZMod 4)) = orderOf n :=
    orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective n
  have h2 := orderOf_semidirect_zmod4_two φ hφ2 n
  have h1_sq : Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd 1 =
      Multiplicative.ofAdd 2 := by rw [← ofAdd_add]; decide
  have h1_ord : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 :=
    orderOf_eq_four (by decide) (by decide)
  have h1 := orderOf_semidirect_zmod4_odd φ hφ2 n rfl h1_sq h1_ord
  have h3_act : φ (Multiplicative.ofAdd 3) = φ (Multiplicative.ofAdd 1) := by
    rw [show Multiplicative.ofAdd (3 : ZMod 4) =
      Multiplicative.ofAdd 2 * Multiplicative.ofAdd 1 from by rw [← ofAdd_add]; decide,
      map_mul, hφ2, one_mul]
  have h3_sq : Multiplicative.ofAdd (3 : ZMod 4) * Multiplicative.ofAdd 3 =
      Multiplicative.ofAdd 2 := by rw [← ofAdd_add]; decide
  have h3_ord : orderOf (Multiplicative.ofAdd (3 : ZMod 4)) = 4 :=
    orderOf_eq_four (by decide) (by decide)
  have h3 := orderOf_semidirect_zmod4_odd φ hφ2 n h3_act h3_sq h3_ord
  rw [h0, h1, h2, h3, totient_lcm_two, totient_two_mul_lcm_two, Nat.cast_mul, Nat.cast_ofNat,
    mul_inv]; ring

private theorem numInvolutions_semidirect_zmod_four
    {N : Type*} [Group N] [Finite N]
    (φ : Multiplicative (ZMod 4) →* MulAut N)
    (hφ2 : φ (Multiplicative.ofAdd 2) = 1) :
    Group.numInvolutions (N ⋊[φ] Multiplicative (ZMod 4)) =
      2 * Group.numInvolutions N + 1 := by
  classical
  have h2_ne_one : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1 := by decide
  have h2_sq : Multiplicative.ofAdd (2 : ZMod 4) ^ 2 = 1 := by
    rw [← ofAdd_nsmul, ← ofAdd_zero]; exact congrArg Multiplicative.ofAdd (by decide)
  have hsq_z4 : ∀ y : Multiplicative (ZMod 4),
      y ^ 2 = 1 → y = 1 ∨ y = Multiplicative.ofAdd 2 := by
    intro y hy
    fin_cases y <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; revert hy; decide)
  let e : {x : N ⋊[φ] Multiplicative (ZMod 4) // Group.IsInvolution x} ≃
      {n : N // Group.IsInvolution n} ⊕ {n : N // Group.IsInvolution n} ⊕ Unit :=
    { toFun := fun ⟨⟨n, y⟩, hxy⟩ ↦
        if hy1 : y = 1 then
          Sum.inl ⟨n, ⟨by simpa [hy1, sq] using congrArg SemidirectProduct.left hxy.sq_eq_one,
            fun hn1 ↦ hxy.ne_one (SemidirectProduct.ext hn1 hy1)⟩⟩
        else
          have hy2 : y = Multiplicative.ofAdd 2 :=
            (hsq_z4 y (congrArg SemidirectProduct.right hxy.sq_eq_one)).resolve_left hy1
          if hn1 : n = 1 then Sum.inr (Sum.inr ())
          else Sum.inr (Sum.inl ⟨n,
            ⟨by simpa [hy2, hφ2, sq] using congrArg SemidirectProduct.left hxy.sq_eq_one, hn1⟩⟩)
      invFun := fun
        | Sum.inl ⟨n, hn⟩ =>
            ⟨⟨n, 1⟩, ⟨by rw [sq]; apply SemidirectProduct.ext <;> simp [hn.mul_self],
              fun h1 ↦ hn.ne_one (congrArg SemidirectProduct.left h1)⟩⟩
        | Sum.inr (Sum.inl ⟨n, hn⟩) =>
            ⟨⟨n, Multiplicative.ofAdd 2⟩,
              ⟨by
                rw [sq]; apply SemidirectProduct.ext
                · simp [hφ2, hn.mul_self]
                · simpa [sq] using h2_sq,
               fun h1 ↦ h2_ne_one (congrArg SemidirectProduct.right h1)⟩⟩
        | Sum.inr (Sum.inr ()) =>
            ⟨⟨1, Multiplicative.ofAdd 2⟩,
              ⟨by
                rw [sq]; apply SemidirectProduct.ext
                · simp [hφ2]
                · simpa [sq] using h2_sq,
               fun h1 ↦ h2_ne_one (congrArg SemidirectProduct.right h1)⟩⟩
      left_inv := by
        rintro ⟨⟨n, y⟩, hxy⟩
        by_cases hy1 : y = 1
        · subst hy1; dsimp only; rw [dite_eq_left rfl]
        · have hy2 := (hsq_z4 y (congrArg SemidirectProduct.right hxy.sq_eq_one)).resolve_left hy1
          subst hy2; dsimp only; rw [dite_eq_right h2_ne_one]
          by_cases hn1 : n = 1 <;> [ (subst hn1; rw [dite_eq_left rfl]); rw [dite_eq_right hn1] ]
      right_inv := by
        rintro (⟨n, hn⟩ | ⟨n, hn⟩ | ⟨⟩) <;> dsimp only
        · rw [dite_eq_left rfl]
        · rw [dite_eq_right h2_ne_one, dite_eq_right hn.ne_one]
        · rw [dite_eq_right h2_ne_one, dite_eq_left rfl] }
  have : Finite {n : N // Group.IsInvolution n} := Subtype.finite
  rw [Group.numInvolutions_def, Nat.card_congr e, Nat.card_sum, Nat.card_sum,
    show Nat.card Unit = 1 from Nat.card_unique, ← Group.numInvolutions_def]; omega

private theorem numCyclicSubgroups_splitMetacyclic_zmod4_of_sq_one
    {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) (hu2 : u ^ 2 = 1) (hu4 : u ^ 4 = 1)
    (h2u : (2 : ZMod m) * (1 + (u : ZMod m)) = 0) :
    Group.numCyclicSubgroups (SplitMetacyclicGroup m 4 u hu4) =
      2 * ArithmeticFunction.sigma 0 m + m := by
  have hφ2 := splitMetacyclic_action_two_eq_one hu2 hu4
  apply Nat.cast_injective (R := ℚ)
  rw [cast_numCyclicSubgroups_semidirect_zmod_four _ hφ2,
    Group.numCyclicSubgroups_multiplicative_zmod, ArithmeticFunction.sigma_zero_apply]
  have hterm : ∀ n : Multiplicative (ZMod m),
      ((orderOf (n * SplitMetacyclicGroup.action m 4 u hu4
        (Multiplicative.ofAdd 1) n)).totient : ℚ)⁻¹ = 1 := by
    intro n; obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective n
    rw [SplitMetacyclicGroup.action_ofAdd_one, ← ofAdd_add]
    have hsq : Multiplicative.ofAdd (i + (u : ZMod m) * i) ^ 2 = 1 := by
      rw [← ofAdd_nsmul, ← ofAdd_zero]; congr 1
      calc 2 • (i + (u : ZMod m) * i)
          = (2 : ZMod m) * (1 + (u : ZMod m)) * i := by rw [nsmul_eq_mul]; ring
        _ = 0 := by rw [h2u, zero_mul]
    have hdvd := orderOf_dvd_of_pow_eq_one hsq
    have hpos : 0 < orderOf (Multiplicative.ofAdd (i + (u : ZMod m) * i)) :=
      Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hle : orderOf (Multiplicative.ofAdd (i + (u : ZMod m) * i)) ≤ 2 :=
      Nat.le_of_dvd (by decide) hdvd
    interval_cases h : orderOf (Multiplicative.ofAdd (i + (u : ZMod m) * i)) <;> simp
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_const, Finset.card_univ,
    Fintype.card_multiplicative, ZMod.card, nsmul_eq_mul, mul_one]; push_cast; ring

private noncomputable def quaternionGroupMulEquivOfSplitMetacyclic
    {p : ℕ} [NeZero p] (hp_odd : Odd p) (hp2 : 2 ≤ p)
    (u : (ZMod p)ˣ) (hu2 : u ^ 2 = 1) (hu4 : u ^ 4 = 1)
    (hu_neg : ((u : (ZMod p)ˣ) : ZMod p) = -1) :
    QuaternionGroup p ≃* SplitMetacyclicGroup p 4 u hu4 := by
  let a₀ : SplitMetacyclicGroup p 4 u hu4 := ⟨Multiplicative.ofAdd 1, 1⟩
  let z₀ : SplitMetacyclicGroup p 4 u hu4 := ⟨1, Multiplicative.ofAdd 2⟩
  let x : SplitMetacyclicGroup p 4 u hu4 := ⟨1, Multiplicative.ofAdd 1⟩
  let c : SplitMetacyclicGroup p 4 u hu4 := a₀ * z₀
  have hact2 := splitMetacyclic_action_two_eq_one hu2 hu4
  have hcomm : Commute a₀ z₀ := by ext <;> simp [a₀, z₀, hact2]
  have ha_pow : ∀ k : ℕ, a₀ ^ k = ⟨Multiplicative.ofAdd (k : ZMod p), 1⟩ := fun k ↦ by
    change SemidirectProduct.inl (Multiplicative.ofAdd 1) ^ k =
      SemidirectProduct.inl (Multiplicative.ofAdd (k : ZMod p))
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  have hz_pow : ∀ k : ℕ, z₀ ^ k = ⟨1, Multiplicative.ofAdd (2 * k : ZMod 4)⟩ := fun k ↦ by
    change SemidirectProduct.inr (Multiplicative.ofAdd 2) ^ k =
      SemidirectProduct.inr (Multiplicative.ofAdd (2 * k : ZMod 4))
    rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm (k : ZMod 4) 2]
  have hc_pow : ∀ k : ℕ,
      c ^ k = ⟨Multiplicative.ofAdd (k : ZMod p), Multiplicative.ofAdd (2 * k : ZMod 4)⟩ :=
    fun k ↦ by rw [hcomm.mul_pow, ha_pow k, hz_pow k]; apply SemidirectProduct.ext <;> simp
  have hcop : Nat.Coprime p 2 := Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr
    hp_odd.not_two_dvd_nat)
  have hord : orderOf c = 2 * p := by
    refine Nat.dvd_antisymm ?_ ?_
    · rw [orderOf_dvd_iff_pow_eq_one, hc_pow]; apply SemidirectProduct.ext
      · simp
      · simp only [SemidirectProduct.one_right, ← ofAdd_zero]
        rw [Multiplicative.ofAdd.injective.eq_iff, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc,
          show (2 : ZMod 4) * 2 = 0 by decide, zero_mul]
    · have hc_dvd := pow_orderOf_eq_one c; rw [hc_pow] at hc_dvd
      have hp_dvd : p ∣ orderOf c := by
        simpa [← ofAdd_zero, ZMod.natCast_eq_zero_iff] using congrArg SemidirectProduct.left hc_dvd
      have h2_dvd : 2 ∣ orderOf c := by
        have h1 := congrArg SemidirectProduct.right hc_dvd
        simp only [SemidirectProduct.one_right, ← ofAdd_zero] at h1
        rw [Multiplicative.ofAdd.injective.eq_iff] at h1
        obtain ⟨t, ht⟩ : 4 ∣ 2 * orderOf c := by
          rw [← ZMod.natCast_eq_zero_iff]; simpa [Nat.cast_mul] using h1
        exact ⟨t, by omega⟩
      rw [mul_comm]; exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd h2_dvd
  have hx : x ^ 2 = c ^ p := by
    rw [hc_pow p]; apply SemidirectProduct.ext
    · simp [x, sq]
    · simp only [x, sq, SemidirectProduct.mul_right, ← ofAdd_add]
      rw [Multiplicative.ofAdd.injective.eq_iff]
      obtain ⟨t, rfl⟩ := hp_odd; push_cast
      rw [show (2 : ZMod 4) * (2 * t + 1) = 4 * t + 2 by ring,
        show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]; decide
  have hconj : x * c * x⁻¹ = c⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
    have hxc : x * c = ⟨Multiplicative.ofAdd (-1), Multiplicative.ofAdd 3⟩ := by
      dsimp only [x, c, a₀, z₀]; apply SemidirectProduct.ext
      · simp only [SemidirectProduct.mul_left, one_mul, mul_one, map_one,
          SplitMetacyclicGroup.action_ofAdd_one, hu_neg]
      · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, one_mul, ← ofAdd_add]
        exact congrArg Multiplicative.ofAdd (by decide)
    rw [hxc]; dsimp only [c, a₀, z₀]; apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, one_mul, mul_one, map_one]
      rw [SplitMetacyclicGroup.action_ofAdd, ← ofAdd_add]
      have hcast : (ZMod.cast (2 : ZMod 4) : ℤ) = (2 : ℕ) := rfl
      rw [hcast, zpow_natCast, hu2, Units.val_one, one_mul, add_neg_cancel]; rfl
    · simp only [SemidirectProduct.mul_right]; exact congrArg Multiplicative.ofAdd (by decide)
  have hx_notMem : x ∉ Subgroup.zpowers c := by
    rintro ⟨k, hk⟩
    have hcomm_xc : Commute x c := by rw [← hk]; exact (Commute.refl c).zpow_left k
    have hcc : c = c⁻¹ := by calc c = x * c * x⁻¹ := by rw [hcomm_xc.eq, mul_inv_cancel_right]
      _ = c⁻¹ := hconj
    have hc2 : c ^ 2 = 1 := by rw [sq]; nth_rewrite 2 [hcc]; exact mul_inv_cancel c
    have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hc2)
    omega
  have hgen : Subgroup.closure ({c, x} : Set (SplitMetacyclicGroup p 4 u hu4)) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨a, b⟩ _
    obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective a
    obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective b
    have hcmem : c ∈ Subgroup.closure ({c, x} : Set (SplitMetacyclicGroup p 4 u hu4)) :=
      Subgroup.subset_closure (by simp)
    have hxmem : x ∈ Subgroup.closure ({c, x} : Set (SplitMetacyclicGroup p 4 u hu4)) :=
      Subgroup.subset_closure (by simp)
    have ha0 : a₀ = c ^ (p + 1) := by
      rw [hc_pow (p + 1)]; apply SemidirectProduct.ext
      · simp [a₀]
      · simp only [a₀, ← ofAdd_zero]
        rw [Multiplicative.ofAdd.injective.eq_iff]
        obtain ⟨t, rfl⟩ := hp_odd; push_cast
        rw [show (2 : ZMod 4) * (2 * t + 1 + 1) = 4 * (t + 1) by ring,
          show (4 : ZMod 4) = 0 by decide, zero_mul]
    have hx_pow : ∀ k : ℕ, x ^ k = ⟨1, Multiplicative.ofAdd (k : ZMod 4)⟩ := fun k ↦ by
      change SemidirectProduct.inr (Multiplicative.ofAdd 1) ^ k =
        SemidirectProduct.inr (Multiplicative.ofAdd (k : ZMod 4))
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
    have hab : (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd j⟩ :
        SplitMetacyclicGroup p 4 u hu4) = (c ^ (p + 1)) ^ i.val * x ^ j.val := by
      rw [← ha0, ha_pow i.val, hx_pow j.val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      apply SemidirectProduct.ext <;> simp
    rw [hab]; exact mul_mem (pow_mem (pow_mem hcmem (p + 1)) i.val) (pow_mem hxmem j.val)
  exact QuaternionGroup.liftMulEquiv hord hx hconj hx_notMem hgen

end PrivateHelpers

/-! ### 2. Dicyclic Semidirect and Split-Metacyclic Models -/

section DicyclicModels

/-- Automorphism action of `Multiplicative (ZMod 4)` on `Multiplicative (ZMod 3)` sending
`Multiplicative.ofAdd 1` to inversion `x ↦ x⁻¹`. -/
def z3SemidirectZ4Action :
    Multiplicative (ZMod 4) →* MulAut (Multiplicative (ZMod 3)) :=
  SplitMetacyclicGroup.action 3 4 (-1) (by decide)

/-- Evaluating `z3SemidirectZ4Action` at the generator `Multiplicative.ofAdd 1` inverts elements
of `Multiplicative (ZMod 3)`. -/
@[simp, grind =]
theorem z3SemidirectZ4Action_ofAdd_one (x : Multiplicative (ZMod 3)) :
    z3SemidirectZ4Action (Multiplicative.ofAdd 1) x = x⁻¹ := by
  obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [z3SemidirectZ4Action, SplitMetacyclicGroup.action_ofAdd_one]; simp [← ofAdd_neg]

/-- Concrete model of the dicyclic group $\mathbb{Z}_3 \rtimes \mathbb{Z}_4$ of order $12$. -/
abbrev Z3SemidirectZ4 : Type :=
  Multiplicative (ZMod 3) ⋊[z3SemidirectZ4Action] Multiplicative (ZMod 4)

/-- Cardinality of `Z3SemidirectZ4` is `12`. -/
theorem natCard_z3SemidirectZ4 : Nat.card Z3SemidirectZ4 = 12 := by
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod]

/-- Explicit group isomorphism `QuaternionGroup 3 ≃* Z3SemidirectZ4`. -/
noncomputable def quaternionGroupThreeMulEquiv : QuaternionGroup 3 ≃* Z3SemidirectZ4 :=
  quaternionGroupMulEquivOfSplitMetacyclic ⟨1, rfl⟩ (by decide) (-1) (by decide) (by decide)
    (by decide)

/-- `Z3SemidirectZ4` has `7` cyclic subgroups. -/
theorem numCyclicSubgroups_z3SemidirectZ4 : Group.numCyclicSubgroups Z3SemidirectZ4 = 7 := by
  rw [← quaternionGroupThreeMulEquiv.numCyclicSubgroups_eq, QuaternionGroup.numCyclicSubgroups_eq,
    ArithmeticFunction.sigma_zero_apply]; decide

/-- `Z3SemidirectZ4` has `1` involution. -/
theorem numInvolutions_z3SemidirectZ4 : Group.numInvolutions Z3SemidirectZ4 = 1 := by
  rw [← quaternionGroupThreeMulEquiv.numInvolutions_eq, QuaternionGroup.numInvolutions_eq]

/-- Automorphism action of `QuaternionGroup 2` on `Multiplicative (ZMod 3)` where rotation elements
`a i` act trivially and non-rotation elements `xa i` act by inversion `x ↦ x⁻¹`. -/
@[expose] def z3SemidirectQ8Action :
    QuaternionGroup 2 →* MulAut (Multiplicative (ZMod 3)) where
  toFun
    | .a _ => 1
    | .xa _ => MulEquiv.inv (Multiplicative (ZMod 3))
  map_one' := rfl
  map_mul' := by rintro (i | i) (j | j) <;> first | rfl | (ext x; simp)

/-- Evaluation of `z3SemidirectQ8Action` on a rotation element `a i`. -/
@[simp, grind =]
theorem z3SemidirectQ8Action_a (i : ZMod 4) :
    z3SemidirectQ8Action (QuaternionGroup.a i) = 1 := rfl

/-- Evaluation of `z3SemidirectQ8Action` on a non-rotation element `xa i`. -/
@[simp, grind =]
theorem z3SemidirectQ8Action_xa (i : ZMod 4) :
    z3SemidirectQ8Action (QuaternionGroup.xa i) = MulEquiv.inv (Multiplicative (ZMod 3)) := rfl

/-- Concrete model of the group $\mathbb{Z}_3 \rtimes Q_8$ of order $24$. -/
abbrev Z3SemidirectQ8 : Type :=
  Multiplicative (ZMod 3) ⋊[z3SemidirectQ8Action] QuaternionGroup 2

/-- Cardinality of `Z3SemidirectQ8` is `24`. -/
theorem natCard_z3SemidirectQ8 : Nat.card Z3SemidirectQ8 = 24 := by
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    QuaternionGroup.nat_card]

/-- Explicit group isomorphism `QuaternionGroup 6 ≃* Z3SemidirectQ8`. -/
noncomputable def quaternionGroupSixMulEquiv : QuaternionGroup 6 ≃* Z3SemidirectQ8 := by
  let c : Z3SemidirectQ8 := ⟨Multiplicative.ofAdd 1, QuaternionGroup.a 1⟩
  let x : Z3SemidirectQ8 := ⟨1, QuaternionGroup.xa 0⟩
  have hord : orderOf c = 2 * 6 := orderOf_eq_twelve (by decide) (by decide) (by decide)
  have hx : x ^ 2 = c ^ 6 := by decide
  have hconj : x * c * x⁻¹ = c⁻¹ := by decide
  have hx_notMem : x ∉ Subgroup.zpowers c := by
    rintro ⟨k, hk⟩
    have hright := congrArg SemidirectProduct.rightHom hk; rw [map_zpow] at hright
    change (QuaternionGroup.a 1 : QuaternionGroup 2) ^ k = QuaternionGroup.xa 0 at hright
    have hmem : (QuaternionGroup.a 1 : QuaternionGroup 2) ^ k ∈ TauCeti.quaternionRotations 2 :=
      zpow_mem (TauCeti.a_mem_quaternionRotations 1) k
    rw [hright] at hmem; exact TauCeti.xa_notMem_quaternionRotations 0 hmem
  have hgen : Subgroup.closure ({c, x} : Set Z3SemidirectQ8) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨a, q⟩ _
    obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective a
    have hcmem : c ∈ Subgroup.closure ({c, x} : Set Z3SemidirectQ8) :=
      Subgroup.subset_closure (by simp)
    have hxmem : x ∈ Subgroup.closure ({c, x} : Set Z3SemidirectQ8) :=
      Subgroup.subset_closure (by simp)
    have ha0 : (⟨Multiplicative.ofAdd 1, 1⟩ : Z3SemidirectQ8) = c ^ 4 := by decide
    have hqa : (⟨1, QuaternionGroup.a 1⟩ : Z3SemidirectQ8) = c ^ 9 := by decide
    have hi : (⟨Multiplicative.ofAdd i, 1⟩ : Z3SemidirectQ8) = (c ^ 4) ^ i.val := by
      rw [← ha0]; change SemidirectProduct.inl (Multiplicative.ofAdd i) =
        SemidirectProduct.inl (Multiplicative.ofAdd 1) ^ i.val
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    have ha1_pow : ∀ k : ℕ, (QuaternionGroup.a 1 : QuaternionGroup 2) ^ k =
        QuaternionGroup.a (k : ZMod 4) := fun k ↦ by
      induction k with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_add, Nat.cast_one]
    have hq : (⟨1, q⟩ : Z3SemidirectQ8) ∈ Subgroup.closure ({c, x} : Set Z3SemidirectQ8) := by
      rcases q with j | j
      · have hj : (⟨1, QuaternionGroup.a j⟩ : Z3SemidirectQ8) = (c ^ 9) ^ j.val := by
          rw [← hqa]; change SemidirectProduct.inr (QuaternionGroup.a j) =
            SemidirectProduct.inr (QuaternionGroup.a 1) ^ j.val
          rw [← map_pow, ha1_pow j.val, ZMod.natCast_zmod_val]
        rw [hj]; exact pow_mem (pow_mem hcmem 9) j.val
      · have hj : (⟨1, QuaternionGroup.xa j⟩ : Z3SemidirectQ8) = x * (c ^ 9) ^ j.val := by
          rw [← hqa]; change SemidirectProduct.inr (QuaternionGroup.xa j) =
            SemidirectProduct.inr (QuaternionGroup.xa 0) *
              SemidirectProduct.inr (QuaternionGroup.a 1) ^ j.val
          rw [← map_pow, ← map_mul, ha1_pow j.val, ZMod.natCast_zmod_val,
            QuaternionGroup.xa_mul_a, zero_add]
        rw [hj]; exact mul_mem hxmem (pow_mem (pow_mem hcmem 9) j.val)
    have hmul : (⟨Multiplicative.ofAdd i, q⟩ : Z3SemidirectQ8) =
        ⟨Multiplicative.ofAdd i, 1⟩ * ⟨1, q⟩ := by ext <;> simp
    rw [hmul, hi]; exact mul_mem (pow_mem (pow_mem hcmem 4) i.val) hq
  exact QuaternionGroup.liftMulEquiv hord hx hconj hx_notMem hgen

/-- `Z3SemidirectQ8` has `12` cyclic subgroups. -/
theorem numCyclicSubgroups_z3SemidirectQ8 : Group.numCyclicSubgroups Z3SemidirectQ8 = 12 := by
  rw [← quaternionGroupSixMulEquiv.numCyclicSubgroups_eq, QuaternionGroup.numCyclicSubgroups_eq,
    ArithmeticFunction.sigma_zero_apply]; decide

/-- `Z3SemidirectQ8` has `1` involution. -/
theorem numInvolutions_z3SemidirectQ8 : Group.numInvolutions Z3SemidirectQ8 = 1 := by
  rw [← quaternionGroupSixMulEquiv.numInvolutions_eq, QuaternionGroup.numInvolutions_eq]

/-- Concrete model of the dicyclic group $\mathbb{Z}_5 \rtimes \mathbb{Z}_4$ of order $20$. -/
abbrev SmallGroup20_1 : Type :=
  SplitMetacyclicGroup 5 4 (-1) (by decide)

/-- Cardinality of `SmallGroup20_1` is `20`. -/
theorem natCard_smallGroup20_1 : Nat.card SmallGroup20_1 = 20 := by
  rw [SplitMetacyclicGroup.nat_card]

/-- Explicit group isomorphism `QuaternionGroup 5 ≃* SmallGroup20_1`. -/
noncomputable def quaternionGroupFiveMulEquiv : QuaternionGroup 5 ≃* SmallGroup20_1 :=
  quaternionGroupMulEquivOfSplitMetacyclic ⟨2, rfl⟩ (by decide) (-1) (by decide) (by decide)
    (by decide)

/-- `SmallGroup20_1` has `9` cyclic subgroups. -/
theorem numCyclicSubgroups_smallGroup20_1 : Group.numCyclicSubgroups SmallGroup20_1 = 9 := by
  rw [← quaternionGroupFiveMulEquiv.numCyclicSubgroups_eq, QuaternionGroup.numCyclicSubgroups_eq,
    ArithmeticFunction.sigma_zero_apply]; decide

/-- `SmallGroup20_1` has `1` involution. -/
theorem numInvolutions_smallGroup20_1 : Group.numInvolutions SmallGroup20_1 = 1 := by
  rw [← quaternionGroupFiveMulEquiv.numInvolutions_eq, QuaternionGroup.numInvolutions_eq]

end DicyclicModels

/-! ### 3. Order-32 and Order-48 Semidirect Models -/

section Order32And48Models

/-- Concrete model of the split metacyclic group $\mathbb{Z}_8 \rtimes_3 \mathbb{Z}_4$ of order
$32$. -/
abbrev SmallGroup32_13 : Type :=
  SplitMetacyclicGroup 8 4 (ZMod.unitOfCoprime 3 (by decide)) (by decide)

/-- Cardinality of `SmallGroup32_13` is `32`. -/
theorem natCard_smallGroup32_13 : Nat.card SmallGroup32_13 = 32 := by
  rw [SplitMetacyclicGroup.nat_card]

/-- `SmallGroup32_13` has `16` cyclic subgroups. -/
theorem numCyclicSubgroups_smallGroup32_13 : Group.numCyclicSubgroups SmallGroup32_13 = 16 := by
  rw [numCyclicSubgroups_splitMetacyclic_zmod4_of_sq_one _ (by decide) (by decide) (by decide)]
  decide

/-- `SmallGroup32_13` has `3` involutions. -/
theorem numInvolutions_smallGroup32_13 : Group.numInvolutions SmallGroup32_13 = 3 := by
  rw [numInvolutions_semidirect_zmod_four _ (splitMetacyclic_action_two_eq_one (by decide)
    (by decide)), Group.numInvolutions_multiplicative_zmod]; decide

/-- Concrete model of the split metacyclic group $\mathbb{Z}_8 \rtimes_7 \mathbb{Z}_4$ of order
$32$. -/
abbrev SmallGroup32_14 : Type :=
  SplitMetacyclicGroup 8 4 (ZMod.unitOfCoprime 7 (by decide)) (by decide)

/-- Cardinality of `SmallGroup32_14` is `32`. -/
theorem natCard_smallGroup32_14 : Nat.card SmallGroup32_14 = 32 := by
  rw [SplitMetacyclicGroup.nat_card]

/-- `SmallGroup32_14` has `16` cyclic subgroups. -/
theorem numCyclicSubgroups_smallGroup32_14 : Group.numCyclicSubgroups SmallGroup32_14 = 16 := by
  rw [numCyclicSubgroups_splitMetacyclic_zmod4_of_sq_one _ (by decide) (by decide) (by decide)]
  decide

/-- `SmallGroup32_14` has `3` involutions. -/
theorem numInvolutions_smallGroup32_14 : Group.numInvolutions SmallGroup32_14 = 3 := by
  rw [numInvolutions_semidirect_zmod_four _ (splitMetacyclic_action_two_eq_one (by decide)
    (by decide)), Group.numInvolutions_multiplicative_zmod]; decide

/-- Involutive outer automorphism of `QuaternionGroup 2` swapping `a 1` and `xa 0`. -/
@[expose] def q8SwapAut : MulAut (QuaternionGroup 2) where
  toFun
    | .a ⟨0, _⟩ => .a 0 | .a ⟨1, _⟩ => .xa 0 | .a ⟨2, _⟩ => .a 2 | .a ⟨3, _⟩ => .xa 2
    | .xa ⟨0, _⟩ => .a 1 | .xa ⟨1, _⟩ => .xa 3 | .xa ⟨2, _⟩ => .a 3 | .xa ⟨3, _⟩ => .xa 1
  invFun
    | .a ⟨0, _⟩ => .a 0 | .a ⟨1, _⟩ => .xa 0 | .a ⟨2, _⟩ => .a 2 | .a ⟨3, _⟩ => .xa 2
    | .xa ⟨0, _⟩ => .a 1 | .xa ⟨1, _⟩ => .xa 3 | .xa ⟨2, _⟩ => .a 3 | .xa ⟨3, _⟩ => .xa 1
  left_inv g := by rcases g with i | i <;> fin_cases i <;> rfl
  right_inv g := by rcases g with i | i <;> fin_cases i <;> rfl
  map_mul' g h := by
    rcases g with i | i <;> rcases h with j | j <;> fin_cases i <;> fin_cases j <;> rfl

@[simp, grind =] theorem q8SwapAut_a_zero : q8SwapAut (.a 0) = .a 0 := rfl
@[simp, grind =] theorem q8SwapAut_a_one : q8SwapAut (.a 1) = .xa 0 := rfl
@[simp, grind =] theorem q8SwapAut_a_two : q8SwapAut (.a 2) = .a 2 := rfl
@[simp, grind =] theorem q8SwapAut_a_three : q8SwapAut (.a 3) = .xa 2 := rfl
@[simp, grind =] theorem q8SwapAut_xa_zero : q8SwapAut (.xa 0) = .a 1 := rfl
@[simp, grind =] theorem q8SwapAut_xa_one : q8SwapAut (.xa 1) = .xa 3 := rfl
@[simp, grind =] theorem q8SwapAut_xa_two : q8SwapAut (.xa 2) = .a 3 := rfl
@[simp, grind =] theorem q8SwapAut_xa_three : q8SwapAut (.xa 3) = .xa 1 := rfl

/-- `q8SwapAut` is an involution in `MulAut (QuaternionGroup 2)`. -/
theorem q8SwapAut_sq : q8SwapAut ^ 2 = 1 := by
  ext g; rcases g with i | i <;> fin_cases i <;> rfl

/-- Automorphism action of `Multiplicative (ZMod 4)` on `QuaternionGroup 2` sending
`Multiplicative.ofAdd 1` to `q8SwapAut`. -/
@[expose] def smallGroup32_10Action :
    Multiplicative (ZMod 4) →* MulAut (QuaternionGroup 2) where
  toFun y := if (Multiplicative.toAdd y).val % 2 = 0 then 1 else q8SwapAut
  map_one' := rfl
  map_mul' y₁ y₂ := by
    fin_cases y₁ <;> fin_cases y₂ <;> first | rfl | exact q8SwapAut_sq.symm

@[simp, grind =]
theorem smallGroup32_10Action_ofAdd_one :
    smallGroup32_10Action (Multiplicative.ofAdd 1) = q8SwapAut := rfl

@[simp, grind =]
theorem smallGroup32_10Action_ofAdd_two :
    smallGroup32_10Action (Multiplicative.ofAdd 2) = 1 := rfl

/-- Concrete model of $Q_8 \rtimes \mathbb{Z}_4$ of order $32$. -/
abbrev SmallGroup32_10 : Type :=
  QuaternionGroup 2 ⋊[smallGroup32_10Action] Multiplicative (ZMod 4)

/-- Cardinality of `SmallGroup32_10` is `32`. -/
theorem natCard_smallGroup32_10 : Nat.card SmallGroup32_10 = 32 := by
  rw [SemidirectProduct.card, QuaternionGroup.nat_card, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

/-- `SmallGroup32_10` has `16` cyclic subgroups. -/
theorem numCyclicSubgroups_smallGroup32_10 : Group.numCyclicSubgroups SmallGroup32_10 = 16 := by
  apply Nat.cast_injective (R := ℚ)
  rw [cast_numCyclicSubgroups_semidirect_zmod_four _ smallGroup32_10Action_ofAdd_two,
    QuaternionGroup.numCyclicSubgroups_eq, ArithmeticFunction.sigma_zero_apply,
    show (Nat.divisors 4).card = 3 by decide]
  have hsum : ∑ q : QuaternionGroup 2,
      ((orderOf (q * smallGroup32_10Action (Multiplicative.ofAdd 1) q)).totient : ℚ)⁻¹ = 6 := by
    rw [smallGroup32_10Action_ofAdd_one, sum_quaternionGroup, sum_zmod_four, sum_zmod_four]
    rw [show QuaternionGroup.a 0 * q8SwapAut (.a 0) = 1 by decide,
      show QuaternionGroup.a 1 * q8SwapAut (.a 1) = QuaternionGroup.xa 3 by decide,
      show QuaternionGroup.a 2 * q8SwapAut (.a 2) = 1 by decide,
      show QuaternionGroup.a 3 * q8SwapAut (.a 3) = QuaternionGroup.xa 3 by decide,
      show QuaternionGroup.xa 0 * q8SwapAut (.xa 0) = QuaternionGroup.xa 1 by decide,
      show QuaternionGroup.xa 1 * q8SwapAut (.xa 1) = 1 by decide,
      show QuaternionGroup.xa 2 * q8SwapAut (.xa 2) = QuaternionGroup.xa 1 by decide,
      show QuaternionGroup.xa 3 * q8SwapAut (.xa 3) = 1 by decide]
    norm_num [Nat.totient_one, show Nat.totient 4 = 2 by decide]
  rw [hsum]; norm_num

/-- `SmallGroup32_10` has `3` involutions. -/
theorem numInvolutions_smallGroup32_10 : Group.numInvolutions SmallGroup32_10 = 3 := by
  rw [numInvolutions_semidirect_zmod_four _ smallGroup32_10Action_ofAdd_two,
    QuaternionGroup.numInvolutions_eq]

/-- Concrete model of the split metacyclic group $\mathbb{Z}_{12} \rtimes_{-1} \mathbb{Z}_4$ of
order $48$. -/
abbrev SmallGroup48_13 : Type :=
  SplitMetacyclicGroup 12 4 (-1) (by decide)

/-- Cardinality of `SmallGroup48_13` is `48`. -/
theorem natCard_smallGroup48_13 : Nat.card SmallGroup48_13 = 48 := by
  rw [SplitMetacyclicGroup.nat_card]

/-- `SmallGroup48_13` has `24` cyclic subgroups. -/
theorem numCyclicSubgroups_smallGroup48_13 : Group.numCyclicSubgroups SmallGroup48_13 = 24 := by
  rw [numCyclicSubgroups_splitMetacyclic_zmod4_of_sq_one _ (by decide) (by decide) (by decide)]
  decide

/-- `SmallGroup48_13` has `3` involutions. -/
theorem numInvolutions_smallGroup48_13 : Group.numInvolutions SmallGroup48_13 = 3 := by
  rw [numInvolutions_semidirect_zmod_four _ (splitMetacyclic_action_two_eq_one (by decide)
    (by decide)), Group.numInvolutions_multiplicative_zmod]; decide

/-- Involutive outer automorphism of `QuaternionGroup 3` sending `a i ↦ a (-i)` and
`xa i ↦ xa (3 - i)`. -/
@[expose] def q3InvAut : MulAut (QuaternionGroup 3) where
  toFun | .a i => .a (-i) | .xa i => .xa (3 - i)
  invFun | .a i => .a (-i) | .xa i => .xa (3 - i)
  left_inv g := by rcases g with i | i <;> simp [neg_neg, sub_sub_cancel]
  right_inv g := by rcases g with i | i <;> simp [neg_neg, sub_sub_cancel]
  map_mul' g h := by
    rcases g with i | i <;> rcases h with j | j
    · change QuaternionGroup.a (-(i + j)) = QuaternionGroup.a (-i + -j); rw [neg_add_rev, add_comm]
    · change QuaternionGroup.xa (3 - (j - i)) = QuaternionGroup.xa ((3 - j) - (-i))
      exact congrArg QuaternionGroup.xa (by ring)
    · change QuaternionGroup.xa (3 - (i + j)) = QuaternionGroup.xa ((3 - i) + (-j))
      exact congrArg QuaternionGroup.xa (by ring)
    · change QuaternionGroup.a (-(3 + j - i)) = QuaternionGroup.a (3 + (3 - j) - (3 - i))
      have h3 : -(3 : ZMod 6) = 3 := by decide
      refine congrArg QuaternionGroup.a ?_
      calc -(3 + j - i) = -(3 : ZMod 6) - j + i := by ring
        _ = 3 - j + i := by rw [h3]
        _ = 3 + (3 - j) - (3 - i) := by ring

@[simp, grind =] theorem q3InvAut_a (i : ZMod 6) : q3InvAut (.a i) = .a (-i) := rfl
@[simp, grind =] theorem q3InvAut_xa (i : ZMod 6) : q3InvAut (.xa i) = .xa (3 - i) := rfl

/-- `q3InvAut` is an involution in `MulAut (QuaternionGroup 3)`. -/
theorem q3InvAut_sq : q3InvAut ^ 2 = 1 := by
  ext g; rcases g with i | i <;> simp [sq]

/-- Automorphism action of `Multiplicative (ZMod 4)` on `QuaternionGroup 3` sending
`Multiplicative.ofAdd 1` to `q3InvAut`. -/
@[expose] def smallGroup48_12Action :
    Multiplicative (ZMod 4) →* MulAut (QuaternionGroup 3) where
  toFun y := if (Multiplicative.toAdd y).val % 2 = 0 then 1 else q3InvAut
  map_one' := rfl
  map_mul' y₁ y₂ := by
    fin_cases y₁ <;> fin_cases y₂ <;> first | rfl | exact q3InvAut_sq.symm

@[simp, grind =] theorem smallGroup48_12Action_one : smallGroup48_12Action 1 = 1 := rfl
@[simp, grind =] theorem smallGroup48_12Action_ofAdd_one :
    smallGroup48_12Action (Multiplicative.ofAdd 1) = q3InvAut := rfl
@[simp, grind =] theorem smallGroup48_12Action_ofAdd_two :
    smallGroup48_12Action (Multiplicative.ofAdd 2) = 1 := rfl

private lemma smallGroup48_12Action_ofAdd (j : ZMod 4) (q : QuaternionGroup 3) :
    smallGroup48_12Action (Multiplicative.ofAdd j) q =
      if j.val % 2 = 0 then q else q3InvAut q := by
  change (if j.val % 2 = 0 then (1 : MulAut (QuaternionGroup 3)) else q3InvAut) q = _
  split_ifs <;> rfl

/-- Concrete model of $Q_{12} \rtimes \mathbb{Z}_4 \cong (\mathbb{Z}_3 \rtimes \mathbb{Z}_4)
\rtimes \mathbb{Z}_4$ of order $48$. -/
abbrev SmallGroup48_12 : Type :=
  QuaternionGroup 3 ⋊[smallGroup48_12Action] Multiplicative (ZMod 4)

/-- Cardinality of `SmallGroup48_12` is `48`. -/
theorem natCard_smallGroup48_12 : Nat.card SmallGroup48_12 = 48 := by
  rw [SemidirectProduct.card, QuaternionGroup.nat_card, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

/-- `SmallGroup48_12` has `24` cyclic subgroups. -/
theorem numCyclicSubgroups_smallGroup48_12 : Group.numCyclicSubgroups SmallGroup48_12 = 24 := by
  apply Nat.cast_injective (R := ℚ)
  rw [cast_numCyclicSubgroups_semidirect_zmod_four _ smallGroup48_12Action_ofAdd_two,
    QuaternionGroup.numCyclicSubgroups_eq, ArithmeticFunction.sigma_zero_apply,
    show (Nat.divisors 6).card = 4 by decide]
  have ha_sum :
      (∑ i : ZMod 6, ((orderOf (QuaternionGroup.a i * q3InvAut (.a i))).totient : ℚ)⁻¹) = 6 := by
    have hterm : ∀ i : ZMod 6,
        ((orderOf (QuaternionGroup.a i * q3InvAut (.a i))).totient : ℚ)⁻¹ = 1 := fun i ↦ by
      have h1 : QuaternionGroup.a i * q3InvAut (.a i) = 1 := by
        rw [q3InvAut_a, QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero]
      rw [h1, orderOf_one, Nat.totient_one, Nat.cast_one, inv_one]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ, ZMod.card]
    norm_num
  have hxa_sum :
      (∑ i : ZMod 6, ((orderOf (QuaternionGroup.xa i * q3InvAut (.xa i))).totient : ℚ)⁻¹) = 4 := by
    have hord2 : orderOf (QuaternionGroup.a (2 : ZMod 6) : QuaternionGroup 3) = 3 :=
      orderOf_eq_prime (by decide) (by decide)
    have hord4 : orderOf (QuaternionGroup.a (4 : ZMod 6) : QuaternionGroup 3) = 3 :=
      orderOf_eq_prime (by decide) (by decide)
    rw [sum_zmod_six,
      show QuaternionGroup.xa (0 : ZMod 6) * q3InvAut (.xa 0) = 1 by decide,
      show QuaternionGroup.xa (1 : ZMod 6) * q3InvAut (.xa 1) = QuaternionGroup.a 4 by decide,
      show QuaternionGroup.xa (2 : ZMod 6) * q3InvAut (.xa 2) = QuaternionGroup.a 2 by decide,
      show QuaternionGroup.xa (3 : ZMod 6) * q3InvAut (.xa 3) = 1 by decide,
      show QuaternionGroup.xa (4 : ZMod 6) * q3InvAut (.xa 4) = QuaternionGroup.a 4 by decide,
      show QuaternionGroup.xa (5 : ZMod 6) * q3InvAut (.xa 5) = QuaternionGroup.a 2 by decide,
      orderOf_one, hord2, hord4]
    norm_num [Nat.totient_one, show Nat.totient 3 = 2 by decide]
  have hsum : ∑ q : QuaternionGroup 3,
      ((orderOf (q * smallGroup48_12Action (Multiplicative.ofAdd 1) q)).totient : ℚ)⁻¹ = 10 := by
    rw [smallGroup48_12Action_ofAdd_one, sum_quaternionGroup, ha_sum, hxa_sum]; norm_num
  rw [hsum]; norm_num

/-- `SmallGroup48_12` has `3` involutions. -/
theorem numInvolutions_smallGroup48_12 : Group.numInvolutions SmallGroup48_12 = 3 := by
  rw [numInvolutions_semidirect_zmod_four _ smallGroup48_12Action_ofAdd_two,
    QuaternionGroup.numInvolutions_eq]

end Order32And48Models

/-! ### 4. Symmetric Group $S_3$ and Modular $2$-Group $M_{16}$ -/

section PermThreeAndModularSixteen

/-- Explicit group isomorphism `Equiv.Perm (Fin 3) ≃* DihedralGroup 3` sending adjacent
transpositions to dihedral reflections. -/
noncomputable def permThreeMulEquivDihedralThree : Equiv.Perm (Fin 3) ≃* DihedralGroup 3 := by
  let s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hs : s * s = 1 := Equiv.swap_mul_self 0 1
  have ht : t * t = 1 := Equiv.swap_mul_self 1 2
  have hord : orderOf (s * t) = 3 := orderOf_eq_prime (by decide) (by decide)
  have hinj := TauCeti.dihedralHom_injective hs ht (by decide) (by decide) hord
  have hcard : Fintype.card (DihedralGroup 3) = Fintype.card (Equiv.Perm (Fin 3)) := by
    rw [DihedralGroup.card, Fintype.card_perm, Fintype.card_fin]; decide
  exact (MulEquiv.ofBijective _
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)).symm

/-- Natural-number cardinality of `Equiv.Perm (Fin 3)` is `6`. -/
theorem natCard_perm_fin_three : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide

/-- `Equiv.Perm (Fin 3)` has `5` cyclic subgroups ($1$ trivial, $3$ of order $2$, and $1$ of order
$3$). -/
theorem numCyclicSubgroups_perm_fin_three : Group.numCyclicSubgroups (Equiv.Perm (Fin 3)) = 5 := by
  rw [permThreeMulEquivDihedralThree.numCyclicSubgroups_eq, DihedralGroup.numCyclicSubgroups_eq,
    ArithmeticFunction.sigma_zero_apply]; decide

/-- `Equiv.Perm (Fin 3)` has `3` involutions. -/
theorem numInvolutions_perm_fin_three : Group.numInvolutions (Equiv.Perm (Fin 3)) = 3 := by
  rw [permThreeMulEquivDihedralThree.numInvolutions_eq, DihedralGroup.numInvolutions_eq]; decide

/-- Cardinality of the modular maximal-cyclic group `ModularMaximalCyclicGroup 2 1` ($M_{16}$) is
`16`. -/
theorem natCard_modular_two_one : Nat.card (ModularMaximalCyclicGroup 2 1) = 16 :=
  ModularMaximalCyclicGroup.nat_card_two_one

/-- `ModularMaximalCyclicGroup 2 1` ($M_{16}$) has `8` cyclic subgroups. -/
theorem numCyclicSubgroups_modular_two_one :
    Group.numCyclicSubgroups (ModularMaximalCyclicGroup 2 1) = 8 := by
  let _ : Fintype (ModularMaximalCyclicGroup 2 1) :=
    Fintype.ofEquiv _ SemidirectProduct.equivProd.symm
  let eProd :
      ModularMaximalCyclicGroup 2 1 ≃ Multiplicative (ZMod 8) × Multiplicative (ZMod 2) :=
    SemidirectProduct.equivProd
  apply Nat.cast_injective (R := ℚ)
  rw [Group.numCyclicSubgroups_eq_sum_totient_inv, Fintype.sum_equiv eProd _
      (fun p : Multiplicative (ZMod 8) × Multiplicative (ZMod 2) ↦
        ((orderOf (⟨p.1, p.2⟩ : ModularMaximalCyclicGroup 2 1)).totient : ℚ)⁻¹) fun ⟨_, _⟩ ↦ rfl,
    Fintype.sum_prod_type]
  have hz2 : ∀ n : Multiplicative (ZMod 8),
      (∑ y : Multiplicative (ZMod 2),
          ((orderOf (⟨n, y⟩ : ModularMaximalCyclicGroup 2 1)).totient : ℚ)⁻¹) =
        ((orderOf (⟨n, 1⟩ : ModularMaximalCyclicGroup 2 1)).totient : ℚ)⁻¹ +
          ((orderOf (⟨n, Multiplicative.ofAdd 1⟩ :
            ModularMaximalCyclicGroup 2 1)).totient : ℚ)⁻¹ := fun n ↦ by
    rw [Fintype.sum_equiv Multiplicative.toAdd
      (fun y : Multiplicative (ZMod 2) ↦
        ((orderOf (⟨n, y⟩ : ModularMaximalCyclicGroup 2 1)).totient : ℚ)⁻¹)
      (fun j : ZMod 2 ↦
        ((orderOf (⟨n, Multiplicative.ofAdd j⟩ :
          ModularMaximalCyclicGroup 2 1)).totient : ℚ)⁻¹) fun _ ↦ rfl,
      sum_zmod_two]; rfl
  rw [Finset.sum_congr rfl fun n _ ↦ hz2 n, Finset.sum_add_distrib]
  have hdiv8 : (Nat.divisors 8).card = 4 := by decide
  have h1eq : ∀ n : Multiplicative (ZMod 8),
      (⟨n, 1⟩ : ModularMaximalCyclicGroup 2 1) = SemidirectProduct.inl n := fun _ ↦ rfl
  have h0 : ∑ n : Multiplicative (ZMod 8),
      ((orderOf (⟨n, 1⟩ : ModularMaximalCyclicGroup 2 1)).totient : ℚ)⁻¹ = 4 := by
    rw [Finset.sum_congr rfl fun n _ ↦ by
        rw [h1eq n, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective n],
      ← Group.numCyclicSubgroups_eq_sum_totient_inv, Group.numCyclicSubgroups_multiplicative_zmod,
      ArithmeticFunction.sigma_zero_apply, hdiv8]; norm_num
  have h2 : orderOf (Multiplicative.ofAdd (1 : ZMod (2 ^ 1))) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have hterm : ∀ n : Multiplicative (ZMod 8),
      ((orderOf (⟨n, Multiplicative.ofAdd 1⟩ :
        ModularMaximalCyclicGroup 2 1)).totient : ℚ)⁻¹ = ((orderOf n).totient : ℚ)⁻¹ := by
    intro n; obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective n
    let g : ModularMaximalCyclicGroup 2 1 := ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩
    have hg2 : g ^ 2 = SemidirectProduct.inl (Multiplicative.ofAdd (6 * i : ZMod 8)) := by
      rw [ModularMaximalCyclicGroup.sq_mk_two 1 i 1]; congr 2
      have h6 : (2 : ZMod 8) * (1 + ((1 : ZMod 2).val : ZMod 8) * (2 : ZMod 8) ^ 1) = 6 := by
        decide
      calc 2 * i * (1 + ((1 : ZMod 2).val : ZMod 8) * (2 : ZMod 8) ^ 1)
          = (2 * (1 + ((1 : ZMod 2).val : ZMod 8) * (2 : ZMod 8) ^ 1)) * i := by ring
        _ = 6 * i := by rw [h6]
    have h2dvd : 2 ∣ orderOf g := by
      simpa [g, h2] using orderOf_map_dvd SemidirectProduct.rightHom g
    have hsq : orderOf (g ^ 2) = orderOf g / 2 := by
      rw [orderOf_pow' g (by decide), Nat.gcd_eq_right h2dvd]
    have hord : orderOf g = 2 * orderOf ((Multiplicative.ofAdd i) ^ 6) := by
      rw [← Nat.mul_div_cancel' h2dvd, ← hsq, hg2,
        orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective,
        ← ofAdd_nsmul, nsmul_eq_mul]; rfl
    change ((orderOf g).totient : ℚ)⁻¹ = ((orderOf (Multiplicative.ofAdd i)).totient : ℚ)⁻¹
    rw [hord, orderOf_pow (Multiplicative.ofAdd i)]
    have hdvd : orderOf (Multiplicative.ofAdd i) ∣ 8 := by
      simpa [Fintype.card_multiplicative, ZMod.card] using
        orderOf_dvd_card (x := Multiplicative.ofAdd i)
    have hle : orderOf (Multiplicative.ofAdd i) ≤ 8 := Nat.le_of_dvd (by decide) hdvd
    rcases (by decide : ∀ d ∈ Finset.Ico 1 9, d ∣ 8 → d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8) _
      (Finset.mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos hdvd (by decide), Nat.lt_succ_of_le hle⟩) hdvd
      with h | h | h | h <;> rw [h] <;> norm_num
  have h1 : ∑ n : Multiplicative (ZMod 8),
      ((orderOf (⟨n, Multiplicative.ofAdd 1⟩ :
        ModularMaximalCyclicGroup 2 1)).totient : ℚ)⁻¹ = 4 := by
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n, ← Group.numCyclicSubgroups_eq_sum_totient_inv,
      Group.numCyclicSubgroups_multiplicative_zmod, ArithmeticFunction.sigma_zero_apply, hdiv8]
    norm_num
  rw [h0, h1]; norm_num

/-- `ModularMaximalCyclicGroup 2 1` ($M_{16}$) has `3` involutions. -/
theorem numInvolutions_modular_two_one :
    Group.numInvolutions (ModularMaximalCyclicGroup 2 1) = 3 := by
  have h1_ne_one : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  have hsq_in_z8 : ∀ i : ZMod 8,
      (⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩ : ModularMaximalCyclicGroup 2 1) ^ 2 = 1 ↔
        i = 0 ∨ i = 4 := by
    intro i
    rw [ModularMaximalCyclicGroup.sq_mk_two 1 i 1, ← map_one SemidirectProduct.inl,
      SemidirectProduct.inl_inj, ← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff]
    have h6 : (2 : ZMod 8) * (1 + ((1 : ZMod 2).val : ZMod 8) * (2 : ZMod 8) ^ 1) = 6 := by
      decide
    rw [show 2 * i * (1 + ((1 : ZMod 2).val : ZMod 8) * (2 : ZMod 8) ^ 1) = 6 * i by
      rw [← h6]; ring]
    have h6z8 : ∀ k : ZMod 8, 6 * k = 0 ↔ k = 0 ∨ k = 4 := by decide
    exact h6z8 i
  let e : {x : ModularMaximalCyclicGroup 2 1 // Group.IsInvolution x} ≃
      {n : Multiplicative (ZMod 8) // Group.IsInvolution n} ⊕ Bool :=
    { toFun := fun ⟨⟨n, y⟩, hxy⟩ ↦
        if hy1 : y = 1 then
          Sum.inl ⟨n, ⟨by simpa [hy1, sq] using congrArg SemidirectProduct.left hxy.sq_eq_one,
            fun hn1 ↦ hxy.ne_one (SemidirectProduct.ext hn1 hy1)⟩⟩
        else Sum.inr (decide (Multiplicative.toAdd n = 0))
      invFun := fun
        | Sum.inl ⟨n, hn⟩ => ⟨⟨n, 1⟩, ⟨by rw [sq]; ext <;> simp [hn.mul_self],
            fun h1 ↦ hn.ne_one (congrArg SemidirectProduct.left h1)⟩⟩
        | Sum.inr true => ⟨⟨1, Multiplicative.ofAdd 1⟩, ⟨(hsq_in_z8 0).mpr (Or.inl rfl),
            fun h1 ↦ h1_ne_one (congrArg SemidirectProduct.right h1)⟩⟩
        | Sum.inr false => ⟨⟨Multiplicative.ofAdd 4, Multiplicative.ofAdd 1⟩,
            ⟨(hsq_in_z8 4).mpr (Or.inr rfl),
              fun h1 ↦ h1_ne_one (congrArg SemidirectProduct.right h1)⟩⟩
      left_inv := by
        rintro ⟨⟨n, y⟩, hxy⟩
        obtain ⟨i, rfl⟩ := Multiplicative.ofAdd.surjective n
        obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective y
        fin_cases j <;> dsimp only <;> split_ifs with hy
        · exact Subtype.ext (SemidirectProduct.ext rfl rfl)
        · exact False.elim (hy rfl)
        · exact False.elim (h1_ne_one hy)
        · rcases (hsq_in_z8 i).mp hxy.sq_eq_one with rfl | rfl <;>
            exact Subtype.ext (SemidirectProduct.ext rfl rfl)
      right_inv := by
        rintro (⟨n, hn⟩ | (_ | _)) <;> dsimp only <;>
          first | rw [dite_eq_left rfl] | (rw [dite_eq_right h1_ne_one]; rfl) }
  have : Finite {n : Multiplicative (ZMod 8) // Group.IsInvolution n} := Subtype.finite
  rw [Group.numInvolutions_def, Nat.card_congr e, Nat.card_sum, ← Group.numInvolutions_def,
    Group.numInvolutions_multiplicative_zmod]; simp [Nat.card_eq_fintype_card]

end PermThreeAndModularSixteen

/-! ### 5. Direct Products and Benchmark Group Invariants -/

section DirectProducts

/-- Natural-number cardinality of `Multiplicative (ZMod 8) × Multiplicative (ZMod 2)` is `16`. -/
theorem natCard_zmod8_prod_zmod2 :
    Nat.card (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) = 16 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_multiplicative,
    Fintype.card_multiplicative, ZMod.card, ZMod.card]

/-- `Multiplicative (ZMod 8) × Multiplicative (ZMod 2)` has `8` cyclic subgroups. -/
theorem numCyclicSubgroups_zmod8_prod_zmod2 :
    Group.numCyclicSubgroups (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) = 8 := by
  rw [Group.numCyclicSubgroups_prod_zmod_prime Nat.prime_two (Or.inl rfl),
    Group.numCyclicSubgroups_multiplicative_zmod_eight]

/-- `Multiplicative (ZMod 8) × Multiplicative (ZMod 2)` has `3` involutions. -/
theorem numInvolutions_zmod8_prod_zmod2 :
    Group.numInvolutions (Multiplicative (ZMod 8) × Multiplicative (ZMod 2)) = 3 := by
  rw [Group.numInvolutions_prod, Group.numInvolutions_multiplicative_zmod,
    Group.numInvolutions_multiplicative_zmod]; decide

/-- Natural-number cardinality of `QuaternionGroup 4 × Multiplicative (ZMod 2)` is `32`. -/
theorem natCard_q16_prod_zmod2 :
    Nat.card (QuaternionGroup 4 × Multiplicative (ZMod 2)) = 32 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, QuaternionGroup.card,
    Fintype.card_multiplicative, ZMod.card]

/-- `QuaternionGroup 4 × Multiplicative (ZMod 2)` has `16` cyclic subgroups. -/
theorem numCyclicSubgroups_q16_prod_zmod2 :
    Group.numCyclicSubgroups (QuaternionGroup 4 × Multiplicative (ZMod 2)) = 16 := by
  rw [Group.numCyclicSubgroups_prod_zmod_prime Nat.prime_two (Or.inl rfl),
    Group.numCyclicSubgroups_quaternionGroup_four]

/-- `QuaternionGroup 4 × Multiplicative (ZMod 2)` has `3` involutions. -/
theorem numInvolutions_q16_prod_zmod2 :
    Group.numInvolutions (QuaternionGroup 4 × Multiplicative (ZMod 2)) = 3 := by
  rw [Group.numInvolutions_prod, QuaternionGroup.numInvolutions_eq,
    Group.numInvolutions_multiplicative_zmod]; decide

/-- Natural-number cardinality of `Multiplicative (ZMod 12) × Multiplicative (ZMod 2)` is `24`. -/
theorem natCard_zmod12_prod_zmod2 :
    Nat.card (Multiplicative (ZMod 12) × Multiplicative (ZMod 2)) = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_multiplicative,
    Fintype.card_multiplicative, ZMod.card, ZMod.card]

/-- `Multiplicative (ZMod 12) × Multiplicative (ZMod 2)` has `12` cyclic subgroups. -/
theorem numCyclicSubgroups_zmod12_prod_zmod2 :
    Group.numCyclicSubgroups (Multiplicative (ZMod 12) × Multiplicative (ZMod 2)) = 12 := by
  rw [Group.numCyclicSubgroups_prod_zmod_prime Nat.prime_two (Or.inl rfl),
    Group.numCyclicSubgroups_multiplicative_zmod, ArithmeticFunction.sigma_zero_apply]; decide

/-- `Multiplicative (ZMod 12) × Multiplicative (ZMod 2)` has `3` involutions. -/
theorem numInvolutions_zmod12_prod_zmod2 :
    Group.numInvolutions (Multiplicative (ZMod 12) × Multiplicative (ZMod 2)) = 3 := by
  rw [Group.numInvolutions_prod, Group.numInvolutions_multiplicative_zmod,
    Group.numInvolutions_multiplicative_zmod]; decide

/-- Cardinality of `Multiplicative (ZMod 4) × Z3SemidirectZ4` is `48`. -/
theorem natCard_zmod4_prod_z3SemidirectZ4 :
    Nat.card (Multiplicative (ZMod 4) × Z3SemidirectZ4) = 48 := by
  rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, natCard_z3SemidirectZ4]

/-- `Multiplicative (ZMod 4) × Z3SemidirectZ4` has `24` cyclic subgroups. -/
theorem numCyclicSubgroups_zmod4_prod_z3SemidirectZ4 :
    Group.numCyclicSubgroups (Multiplicative (ZMod 4) × Z3SemidirectZ4) = 24 := by
  have eIso : Multiplicative (ZMod 4) × Z3SemidirectZ4 ≃*
      Multiplicative (ZMod 4) × QuaternionGroup 3 :=
    MulEquiv.prodCongr (MulEquiv.refl _) quaternionGroupThreeMulEquiv.symm
  rw [eIso.numCyclicSubgroups_eq]
  apply Nat.cast_injective (R := ℚ)
  rw [Group.numCyclicSubgroups_eq_sum_totient_inv, Fintype.sum_prod_type_right]
  have hord1 : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 :=
    orderOf_eq_four (by decide) (by decide)
  have hord2 : orderOf (Multiplicative.ofAdd (2 : ZMod 4)) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have hord3 : orderOf (Multiplicative.ofAdd (3 : ZMod 4)) = 4 :=
    orderOf_eq_four (by decide) (by decide)
  let f : ℕ → ℚ := fun d ↦
    (d.totient : ℚ)⁻¹ + ((Nat.lcm 4 d).totient : ℚ)⁻¹ +
      ((Nat.lcm 2 d).totient : ℚ)⁻¹ + ((Nat.lcm 4 d).totient : ℚ)⁻¹
  have ⟨ht1, ht2, ht3, ht4, ht6, ht12⟩ :
      Nat.totient 1 = 1 ∧ Nat.totient 2 = 1 ∧ Nat.totient 3 = 2 ∧
        Nat.totient 4 = 2 ∧ Nat.totient 6 = 2 ∧ Nat.totient 12 = 4 := by decide
  have hf1 : f 1 = 3 := by
    dsimp only [f]; rw [show Nat.lcm 4 1 = 4 by norm_num, show Nat.lcm 2 1 = 2 by norm_num]
    norm_num [ht1, ht4, ht2]
  have hf2 : f 2 = 3 := by
    dsimp only [f]; rw [show Nat.lcm 4 2 = 4 by norm_num, show Nat.lcm 2 2 = 2 by norm_num]
    norm_num [ht2, ht4]
  have hf3 : f 3 = 3 / 2 := by
    dsimp only [f]; rw [show Nat.lcm 4 3 = 12 by norm_num, show Nat.lcm 2 3 = 6 by norm_num]
    norm_num [ht3, ht12, ht6]
  have hf4 : f 4 = 2 := by
    dsimp only [f]; rw [show Nat.lcm 4 4 = 4 by norm_num, show Nat.lcm 2 4 = 4 by norm_num]
    norm_num [ht4]
  have hf6 : f 6 = 3 / 2 := by
    dsimp only [f]; rw [show Nat.lcm 4 6 = 12 by norm_num, show Nat.lcm 2 6 = 6 by norm_num]
    norm_num [ht6, ht12]
  have hfiber : ∀ y : QuaternionGroup 3,
      (∑ x : Multiplicative (ZMod 4), ((orderOf (x, y)).totient : ℚ)⁻¹) = f (orderOf y) := by
    intro y
    rw [Fintype.sum_equiv Multiplicative.toAdd
      (fun x : Multiplicative (ZMod 4) ↦ ((orderOf (x, y)).totient : ℚ)⁻¹)
      (fun j : ZMod 4 ↦ ((orderOf (Multiplicative.ofAdd j, y)).totient : ℚ)⁻¹) fun _ ↦ rfl,
      sum_zmod_four]
    rw [show Multiplicative.ofAdd (0 : ZMod 4) = 1 from rfl, Prod.orderOf, Prod.orderOf,
      Prod.orderOf, Prod.orderOf, orderOf_one, Nat.lcm_one_left, hord1, hord2, hord3]
  rw [Finset.sum_congr rfl fun y _ ↦ hfiber y, sum_quaternionGroup (fun q ↦ f (orderOf q))]
  have ha1 : orderOf (QuaternionGroup.a (1 : ZMod 6) : QuaternionGroup 3) = 6 :=
    orderOf_eq_six (by decide) (by decide) (by decide)
  have ha2 : orderOf (QuaternionGroup.a (2 : ZMod 6) : QuaternionGroup 3) = 3 :=
    orderOf_eq_prime (by decide) (by decide)
  have ha3 : orderOf (QuaternionGroup.a (3 : ZMod 6) : QuaternionGroup 3) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  have ha4 : orderOf (QuaternionGroup.a (4 : ZMod 6) : QuaternionGroup 3) = 3 :=
    orderOf_eq_prime (by decide) (by decide)
  have ha5 : orderOf (QuaternionGroup.a (5 : ZMod 6) : QuaternionGroup 3) = 6 :=
    orderOf_eq_six (by decide) (by decide) (by decide)
  have ha_sum : (∑ i : ZMod 6, f (orderOf (QuaternionGroup.a i : QuaternionGroup 3))) = 12 := by
    rw [sum_zmod_six]
    change f (orderOf (1 : QuaternionGroup 3)) +
      f (orderOf (QuaternionGroup.a 1 : QuaternionGroup 3)) +
      f (orderOf (QuaternionGroup.a 2 : QuaternionGroup 3)) +
      f (orderOf (QuaternionGroup.a 3 : QuaternionGroup 3)) +
      f (orderOf (QuaternionGroup.a 4 : QuaternionGroup 3)) +
      f (orderOf (QuaternionGroup.a 5 : QuaternionGroup 3)) = 12
    rw [orderOf_one, ha1, ha2, ha3, ha4, ha5, hf1, hf2, hf3, hf6]; norm_num
  have hxa_sum :
      (∑ i : ZMod 6, f (orderOf (QuaternionGroup.xa i : QuaternionGroup 3))) = 12 := by
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [QuaternionGroup.orderOf_xa, hf4], Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul]; norm_num
  rw [ha_sum, hxa_sum]; norm_num

/-- `Multiplicative (ZMod 4) × Z3SemidirectZ4` has `3` involutions. -/
theorem numInvolutions_zmod4_prod_z3SemidirectZ4 :
    Group.numInvolutions (Multiplicative (ZMod 4) × Z3SemidirectZ4) = 3 := by
  have : Finite Z3SemidirectZ4 :=
    Nat.finite_of_card_ne_zero (by rw [natCard_z3SemidirectZ4]; decide)
  rw [Group.numInvolutions_prod, Group.numInvolutions_multiplicative_zmod,
    numInvolutions_z3SemidirectZ4]; decide

/-- Cardinality of `Multiplicative (ZMod 2) × Z3SemidirectQ8` is `48`. -/
theorem natCard_zmod2_prod_z3SemidirectQ8 :
    Nat.card (Multiplicative (ZMod 2) × Z3SemidirectQ8) = 48 := by
  rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, natCard_z3SemidirectQ8]

/-- `Multiplicative (ZMod 2) × Z3SemidirectQ8` has `24` cyclic subgroups. -/
theorem numCyclicSubgroups_zmod2_prod_z3SemidirectQ8 :
    Group.numCyclicSubgroups (Multiplicative (ZMod 2) × Z3SemidirectQ8) = 24 := by
  have eIso : Multiplicative (ZMod 2) × Z3SemidirectQ8 ≃*
      QuaternionGroup 6 × Multiplicative (ZMod 2) :=
    MulEquiv.prodComm.trans (MulEquiv.prodCongr quaternionGroupSixMulEquiv.symm (MulEquiv.refl _))
  rw [eIso.numCyclicSubgroups_eq,
    Group.numCyclicSubgroups_prod_zmod_prime Nat.prime_two (Or.inl rfl),
    QuaternionGroup.numCyclicSubgroups_eq, ArithmeticFunction.sigma_zero_apply]; decide

/-- `Multiplicative (ZMod 2) × Z3SemidirectQ8` has `3` involutions. -/
theorem numInvolutions_zmod2_prod_z3SemidirectQ8 :
    Group.numInvolutions (Multiplicative (ZMod 2) × Z3SemidirectQ8) = 3 := by
  have : Finite Z3SemidirectQ8 :=
    Nat.finite_of_card_ne_zero (by rw [natCard_z3SemidirectQ8]; decide)
  rw [Group.numInvolutions_prod, Group.numInvolutions_multiplicative_zmod,
    numInvolutions_z3SemidirectQ8]; decide

/-- Natural-number cardinality of `Multiplicative (ZMod 2) × Multiplicative (ZMod 4)` is `8`. -/
theorem natCard_zmod2_prod_zmod4 :
    Nat.card (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) = 8 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_multiplicative,
    Fintype.card_multiplicative, ZMod.card, ZMod.card]

/-- `Multiplicative (ZMod 2) × Multiplicative (ZMod 4)` has `6` cyclic subgroups. -/
theorem numCyclicSubgroups_zmod2_prod_zmod4 :
    Group.numCyclicSubgroups (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) = 6 := by
  rw [MulEquiv.prodComm.numCyclicSubgroups_eq,
    Group.numCyclicSubgroups_prod_zmod_prime Nat.prime_two (Or.inl rfl),
    Group.numCyclicSubgroups_multiplicative_zmod, ArithmeticFunction.sigma_zero_apply]; decide

/-- `Multiplicative (ZMod 2) × Multiplicative (ZMod 4)` has `3` involutions. -/
theorem numInvolutions_zmod2_prod_zmod4 :
    Group.numInvolutions (Multiplicative (ZMod 2) × Multiplicative (ZMod 4)) = 3 := by
  rw [Group.numInvolutions_prod, Group.numInvolutions_multiplicative_zmod,
    Group.numInvolutions_multiplicative_zmod]; decide

/-- Natural-number cardinality of `Multiplicative (ZMod 2) × DihedralGroup 4` is `16`. -/
theorem natCard_zmod2_prod_dihedralFour :
    Nat.card (Multiplicative (ZMod 2) × DihedralGroup 4) = 16 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_multiplicative, ZMod.card,
    DihedralGroup.card]

/-- `Multiplicative (ZMod 2) × DihedralGroup 4` has `14` cyclic subgroups. -/
theorem numCyclicSubgroups_zmod2_prod_dihedralFour :
    Group.numCyclicSubgroups (Multiplicative (ZMod 2) × DihedralGroup 4) = 14 := by
  rw [MulEquiv.prodComm.numCyclicSubgroups_eq,
    Group.numCyclicSubgroups_prod_zmod_prime Nat.prime_two (Or.inl rfl),
    DihedralGroup.numCyclicSubgroups_eq, ArithmeticFunction.sigma_zero_apply]; decide

/-- `Multiplicative (ZMod 2) × DihedralGroup 4` has `11` involutions. -/
theorem numInvolutions_zmod2_prod_dihedralFour :
    Group.numInvolutions (Multiplicative (ZMod 2) × DihedralGroup 4) = 11 := by
  rw [Group.numInvolutions_prod, Group.numInvolutions_multiplicative_zmod,
    Group.numInvolutions_dihedralGroup_four]; decide

end DirectProducts

/-! ### 6. Pairwise Non-Isomorphism of `SmallGroup48_12` -/

section NonIsomorphism48

/-- `SmallGroup48_12` possesses two distinct cyclic subgroups of order `12` (generated by
`(xa 1, ofAdd 1)` and `(xa 2, ofAdd 1)`). -/
theorem exists_two_cyclicSubgroups_order_twelve_smallGroup48_12 :
    ∃ H₁ H₂ : Subgroup SmallGroup48_12,
      IsCyclic H₁ ∧ IsCyclic H₂ ∧ Nat.card H₁ = 12 ∧ Nat.card H₂ = 12 ∧ H₁ ≠ H₂ := by
  let g₁ : SmallGroup48_12 := ⟨QuaternionGroup.xa 1, Multiplicative.ofAdd 1⟩
  let g₂ : SmallGroup48_12 := ⟨QuaternionGroup.xa 2, Multiplicative.ofAdd 1⟩
  have hg1_ord : orderOf g₁ = 12 := orderOf_eq_twelve (by decide) (by decide) (by decide)
  have hg2_ord : orderOf g₂ = 12 := orderOf_eq_twelve (by decide) (by decide) (by decide)
  refine ⟨Subgroup.zpowers g₁, Subgroup.zpowers g₂, inferInstance, inferInstance,
    by rw [Nat.card_zpowers, hg1_ord], by rw [Nat.card_zpowers, hg2_ord], fun hEq ↦ ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hEq ▸ Subgroup.mem_zpowers g₂ : g₂ ∈ _)
  rw [← zpow_mod_orderOf g₁ k, hg1_ord] at hk
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k (by decide : ((12 : ℕ) : ℤ) ≠ 0))
  have hm_lt : m < 12 := by
    have := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < ((12 : ℕ) : ℤ)); omega
  have hm' : k % ((12 : ℕ) : ℤ) = (m : ℤ) := hm
  rw [hm', zpow_natCast] at hk
  interval_cases m <;> revert hk <;> decide

/-- `SmallGroup48_12` (order `48`) is not isomorphic to
`Multiplicative (ZMod 12) × Multiplicative (ZMod 2)` (order `24`). -/
theorem not_nonempty_mulEquiv_smallGroup48_12_zmod12_prod_zmod2 :
    ¬ Nonempty (SmallGroup48_12 ≃* Multiplicative (ZMod 12) × Multiplicative (ZMod 2)) := by
  rintro ⟨e⟩
  have hcard := Nat.card_congr e.toEquiv
  rw [natCard_smallGroup48_12, natCard_zmod12_prod_zmod2] at hcard; omega

/-- `SmallGroup48_12` is not isomorphic to `Multiplicative (ZMod 4) × Z3SemidirectZ4`: every
central element of `SmallGroup48_12` squares to `1`, whereas `(Multiplicative.ofAdd 1, 1)` is a
central element of order `4` in `Multiplicative (ZMod 4) × Z3SemidirectZ4`. -/
theorem not_nonempty_mulEquiv_smallGroup48_12_zmod4_prod_z3SemidirectZ4 :
    ¬ Nonempty (SmallGroup48_12 ≃* Multiplicative (ZMod 4) × Z3SemidirectZ4) := by
  rintro ⟨e⟩
  have hcenter_sq : ∀ z ∈ Subgroup.center SmallGroup48_12, z ^ 2 = 1 := by
    rintro ⟨q, y⟩ hz
    obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective y
    rw [Subgroup.mem_center_iff] at hz
    have ha1 := hz ⟨QuaternionGroup.a 1, 1⟩
    have hxa0 := hz ⟨QuaternionGroup.xa 0, 1⟩
    rw [← ofAdd_zero] at ha1 hxa0
    simp only [SemidirectProduct.ext_iff, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      smallGroup48_12Action_ofAdd, q3InvAut_a, q3InvAut_xa, ← ofAdd_add, zero_add,
      add_zero] at ha1 hxa0
    rcases q with i | i <;> fin_cases i <;> fin_cases j <;>
      first
      | (rw [sq]; ext
         · simp only [SemidirectProduct.mul_left]; decide
         · simp only [SemidirectProduct.mul_right]; decide)
      | (exfalso; revert ha1; decide)
      | (exfalso; revert hxa0; decide)
  let w : Multiplicative (ZMod 4) × Z3SemidirectZ4 := (Multiplicative.ofAdd 1, 1)
  have hw_mem : w ∈ Subgroup.center (Multiplicative (ZMod 4) × Z3SemidirectZ4) :=
    Subgroup.mem_center_iff.mpr fun ⟨u, _⟩ ↦ Prod.ext (mul_comm u _) (by simp [w])
  have he_mem : e.symm w ∈ Subgroup.center SmallGroup48_12 :=
    Subgroup.mem_center_iff.mpr fun g ↦ e.injective (by
      rw [map_mul, map_mul, e.apply_symm_apply]; exact Subgroup.mem_center_iff.mp hw_mem (e g))
  have hsq1 : w ^ 2 = 1 := by
    simpa [map_pow, map_one] using congrArg e (hcenter_sq (e.symm w) he_mem)
  exact (by decide : w ^ 2 ≠ 1) hsq1

/-- `SmallGroup48_12` is not isomorphic to `SmallGroup48_13`: for every element `z` of
`SmallGroup48_12`, at most `22` elements satisfy `g ^ 2 = z`, whereas `(1, Multiplicative.ofAdd 2)`
in `SmallGroup48_13` has `24` square roots. -/
theorem not_nonempty_mulEquiv_smallGroup48_12_smallGroup48_13 :
    ¬ Nonempty (SmallGroup48_12 ≃* SmallGroup48_13) := by
  rintro ⟨e⟩
  let z₀ : SmallGroup48_13 := ⟨1, Multiplicative.ofAdd 2⟩
  let f13 : ZMod 12 × Bool → {h : SmallGroup48_13 // h ^ 2 = z₀} := fun (i, b) ↦
    ⟨⟨Multiplicative.ofAdd i, Multiplicative.ofAdd (cond b 1 3)⟩, by
      ext
      · cases b <;> simp only [z₀, sq, SemidirectProduct.mul_left,
          SplitMetacyclicGroup.action_ofAdd, Bool.cond_false, Bool.cond_true,
          ← ofAdd_add, ← ofAdd_zero]
        · rw [show ((-1 : (ZMod 12)ˣ) ^ (ZMod.cast (3 : ZMod 4) : ℤ) : (ZMod 12)ˣ) = -1 by decide,
            Units.val_neg, Units.val_one, neg_one_mul, add_neg_cancel]
        · rw [show ((-1 : (ZMod 12)ˣ) ^ (ZMod.cast (1 : ZMod 4) : ℤ) : (ZMod 12)ˣ) = -1 by decide,
            Units.val_neg, Units.val_one, neg_one_mul, add_neg_cancel]
      · cases b <;> simp only [z₀, sq, SemidirectProduct.mul_right, Bool.cond_false,
          Bool.cond_true, ← ofAdd_add] <;> decide⟩
  have hf13_inj : Function.Injective f13 := fun ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h ↦
    Prod.ext (Multiplicative.ofAdd.injective (congrArg (fun x ↦ x.1.left) h)) (by
      have hright := Multiplicative.ofAdd.injective (congrArg (fun x ↦ x.1.right) h)
      cases b₁ <;> cases b₂ <;> first | rfl | (exfalso; revert hright; decide))
  have hcard13 : 24 ≤ Nat.card {h : SmallGroup48_13 // h ^ 2 = z₀} := by
    have : Finite SmallGroup48_13 :=
      Nat.finite_of_card_ne_zero (by rw [natCard_smallGroup48_13]; decide)
    have hle := Nat.card_le_card_of_injective f13 hf13_inj
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_bool] at hle; omega
  let z₁ : SmallGroup48_12 := e.symm z₀
  have hcard12_eq : Nat.card {g : SmallGroup48_12 // g ^ 2 = z₁} =
      Nat.card {h : SmallGroup48_13 // h ^ 2 = z₀} := Nat.card_congr
    { toFun := fun ⟨g, hg⟩ ↦ ⟨e g, by rw [← map_pow, hg, e.apply_symm_apply]⟩
      invFun := fun ⟨h, hh⟩ ↦ ⟨e.symm h, by rw [← map_pow, hh]⟩
      left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (e.symm_apply_apply g)
      right_inv := fun ⟨h, _⟩ ↦ Subtype.ext (e.apply_symm_apply h) }
  have hz4_sq : ∀ r : Multiplicative (ZMod 4),
      Nat.card {j : Multiplicative (ZMod 4) // j * j = r} ≤ 2 := fun r ↦ by
    let injBool : {j : Multiplicative (ZMod 4) // j * j = r} → Bool :=
      fun ⟨j, _⟩ ↦ decide ((Multiplicative.toAdd j).val < 2)
    have hinj : Function.Injective injBool := by
      rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h
      obtain ⟨k₁, rfl⟩ := Multiplicative.ofAdd.surjective j₁
      obtain ⟨k₂, rfl⟩ := Multiplicative.ofAdd.surjective j₂
      have hj12 : k₁ + k₁ = k₂ + k₂ := by simpa [← ofAdd_add] using hj₁.trans hj₂.symm
      change decide (k₁.val < 2) = decide (k₂.val < 2) at h
      exact Subtype.ext (by fin_cases k₁ <;> fin_cases k₂ <;>
        first | rfl | (exfalso; revert h; decide) | (exfalso; revert hj12; decide))
    simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective injBool hinj
  have hsq48 : ∀ (q : QuaternionGroup 3) (j : ZMod 4),
      (⟨q, Multiplicative.ofAdd j⟩ : SmallGroup48_12) ^ 2 =
        ⟨q * smallGroup48_12Action (Multiplicative.ofAdd j) q, Multiplicative.ofAdd (j + j)⟩ :=
    fun q j ↦ by rw [sq]; ext <;> simp [← ofAdd_add]
  have hex_omit : ∃ q₀ : QuaternionGroup 3,
      ∀ g : SmallGroup48_12, g ^ 2 = z₁ → g.left ≠ q₀ := by
    rcases hz1 : z₁ with ⟨qz, yz⟩
    obtain ⟨jz, rfl⟩ := Multiplicative.ofAdd.surjective yz
    have hstep : ∀ {q₀ : QuaternionGroup 3} {j : ZMod 4},
        (⟨q₀, Multiplicative.ofAdd j⟩ : SmallGroup48_12) ^ 2 = ⟨qz, Multiplicative.ofAdd jz⟩ →
        q₀ * (if j.val % 2 = 0 then q₀ else q3InvAut q₀) = qz ∧
          (j.val + j.val) % 4 = jz.val ∧ j.val < 4 := fun {q₀} {j} hg ↦ by
      rw [hsq48] at hg; obtain ⟨hq, hy⟩ := SemidirectProduct.ext_iff.mp hg
      have hyv := congrArg ZMod.val (Multiplicative.ofAdd.injective hy)
      dsimp only at hq hyv; rw [ZMod.val_add] at hyv
      rw [smallGroup48_12Action_ofAdd] at hq; exact ⟨hq, hyv, j.val_lt⟩
    by_cases hjz_odd : jz.val % 2 = 1
    · refine ⟨QuaternionGroup.a 0, fun ⟨q, y⟩ hg _ ↦ ?_⟩
      obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective y; obtain ⟨_, hyv, _⟩ := hstep hg; omega
    · by_cases hjz0 : jz.val = 0
      · by_cases hqz : qz = QuaternionGroup.a 2
        · refine ⟨QuaternionGroup.xa 0, fun ⟨q, y⟩ hg hql ↦ ?_⟩
          dsimp only at hql; subst hql; obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective y
          obtain ⟨hq, hyv, hj_lt⟩ := hstep hg; split_ifs at hq
          · exact absurd (hq.trans hqz) (by decide)
          · omega
        · refine ⟨QuaternionGroup.a 1, fun ⟨q, y⟩ hg hql ↦ ?_⟩
          dsimp only at hql; subst hql; obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective y
          obtain ⟨hq, hyv, hj_lt⟩ := hstep hg; split_ifs at hq
          · exact hqz (hq.symm.trans (by decide))
          · omega
      · have hjz2 : jz.val = 2 := by have := jz.val_lt; omega
        by_cases hqz : qz = QuaternionGroup.a 4
        · refine ⟨QuaternionGroup.a 0, fun ⟨q, y⟩ hg hql ↦ ?_⟩
          dsimp only at hql; subst hql; obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective y
          obtain ⟨hq, hyv, hj_lt⟩ := hstep hg; split_ifs at hq
          · omega
          · rw [q3InvAut_a] at hq; exact absurd (hq.trans hqz) (by decide)
        · refine ⟨QuaternionGroup.xa 1, fun ⟨q, y⟩ hg hql ↦ ?_⟩
          dsimp only at hql; subst hql; obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective y
          obtain ⟨hq, hyv, hj_lt⟩ := hstep hg; split_ifs at hq
          · omega
          · rw [q3InvAut_xa] at hq; exact hqz (hq.symm.trans (by decide))
  obtain ⟨q₀, hq₀⟩ := hex_omit
  let f12 : {g : SmallGroup48_12 // g ^ 2 = z₁} →
      {q : QuaternionGroup 3 // q ≠ q₀} × {j : Multiplicative (ZMod 4) // j * j = z₁.right} :=
    fun ⟨g, hg⟩ ↦
      ⟨⟨g.left, hq₀ g hg⟩, ⟨g.right, by simpa [sq] using congrArg SemidirectProduct.right hg⟩⟩
  have hf12_inj : Function.Injective f12 := fun ⟨g₁, _⟩ ⟨g₂, _⟩ h ↦ Subtype.ext
    (SemidirectProduct.ext (congrArg Subtype.val (congrArg Prod.fst h))
      (congrArg Subtype.val (congrArg Prod.snd h)))
  have hcard_ne : Nat.card {q : QuaternionGroup 3 // q ≠ q₀} = 11 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, QuaternionGroup.card]; simp
  have hcard12_le : Nat.card {g : SmallGroup48_12 // g ^ 2 = z₁} ≤ 22 := by
    have : Finite ({q : QuaternionGroup 3 // q ≠ q₀} ×
        {j : Multiplicative (ZMod 4) // j * j = z₁.right}) := inferInstance
    have hle := Nat.card_le_card_of_injective f12 hf12_inj
    rw [Nat.card_prod, hcard_ne] at hle; have hj := hz4_sq z₁.right; omega
  omega

/-- `SmallGroup48_12` is not isomorphic to `Multiplicative (ZMod 2) × Z3SemidirectQ8`: in
`SmallGroup48_12` two distinct involutions `(a 3, 1)` and `(1, Multiplicative.ofAdd 2)` are
squares, whereas in `Multiplicative (ZMod 2) × Z3SemidirectQ8` at most one involution is a
square. -/
theorem not_nonempty_mulEquiv_smallGroup48_12_zmod2_prod_z3SemidirectQ8 :
    ¬ Nonempty (SmallGroup48_12 ≃* Multiplicative (ZMod 2) × Z3SemidirectQ8) := by
  rintro ⟨e⟩
  obtain ⟨eProd⟩ : Nonempty (SmallGroup48_12 ≃* Multiplicative (ZMod 2) × QuaternionGroup 6) :=
    ⟨e.trans (MulEquiv.prodCongr (MulEquiv.refl _) quaternionGroupSixMulEquiv.symm)⟩
  let g₁ : SmallGroup48_12 := ⟨QuaternionGroup.xa 0, 1⟩
  let g₂ : SmallGroup48_12 := ⟨1, Multiplicative.ofAdd 1⟩
  have hg1_sq : g₁ ^ 2 = ⟨QuaternionGroup.a 3, 1⟩ := by
    rw [sq]; apply SemidirectProduct.ext <;> simp [g₁]
  have hg2_sq : g₂ ^ 2 = ⟨1, Multiplicative.ofAdd 2⟩ := by
    rw [sq]; apply SemidirectProduct.ext
    · simp [g₂]
    · simp only [SemidirectProduct.mul_right, ← ofAdd_add, g₂]; decide
  have hg1_inv : Group.IsInvolution (g₁ ^ 2) := by
    rw [hg1_sq]; refine ⟨?_, fun h ↦ (by decide : (3 : ZMod 6) ≠ 0)
      (QuaternionGroup.a.inj (congrArg SemidirectProduct.left h))⟩
    rw [sq]; apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, smallGroup48_12Action_one, MulAut.one_apply,
        QuaternionGroup.a_mul_a]; decide
    · simp
  have hg2_inv : Group.IsInvolution (g₂ ^ 2) := by
    rw [hg2_sq]; refine ⟨?_, fun h ↦ (by decide : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1)
      (congrArg SemidirectProduct.right h)⟩
    rw [sq]; apply SemidirectProduct.ext
    · simp
    · simp only [SemidirectProduct.mul_right, ← ofAdd_add]; decide
  have hne : g₁ ^ 2 ≠ g₂ ^ 2 := by
    rw [hg1_sq, hg2_sq]; intro h
    exact (by decide : (1 : Multiplicative (ZMod 4)) ≠ Multiplicative.ofAdd 2)
      (congrArg SemidirectProduct.right h)
  have huniq : ∀ x : Multiplicative (ZMod 2) × QuaternionGroup 6,
      Group.IsInvolution (x ^ 2) → x ^ 2 = (1, QuaternionGroup.a 6) := by
    rintro ⟨u, q⟩ huq
    have hu2 : u ^ 2 = 1 := by fin_cases u <;> decide
    have hq_inv : Group.IsInvolution (q ^ 2) :=
      ⟨by simpa [Prod.pow_mk] using congrArg Prod.snd huq.sq_eq_one,
        fun hq1 ↦ huq.ne_one (Prod.ext hu2 hq1)⟩
    exact Prod.ext hu2
      ((QuaternionGroup.orderOf_eq_two_iff (by decide)).mp hq_inv.orderOf_eq_two)
  have h1 := huniq (eProd g₁) (by rw [← map_pow]; exact isInvolution_map eProd hg1_inv)
  have h2 := huniq (eProd g₂) (by rw [← map_pow]; exact isInvolution_map eProd hg2_inv)
  exact hne (eProd.injective (by rw [map_pow, map_pow, h1, h2]))

end NonIsomorphism48

end Papers.arxiv_2506_21163

end
