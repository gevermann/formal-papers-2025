module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangyang Meng, Yuting Yang, "Connectivity
   of $p$-subgroup posets with irreducible characters", arXiv:2512.22410,
   https://arxiv.org/abs/2512.22410. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22410.CharacterTools
public import Mathlib.GroupTheory.Frattini
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import PaperLib.GroupTheory.PGroup.AgemoOhm
import PaperLib.GroupTheory.PGroup.Extraspecial
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.Intertwining

/-!
# $p$-Group Lemmas for Connected Components of $\Gamma_{p,1}(G)$

This module formalizes the $p$-group structure and character-poset connectivity lemmas from
Section 4 of Hangyang Meng and Yuting Yang, *Connectivity of $p$-subgroup posets with irreducible
characters* (`arXiv:2512.22410`), preparing the proof of Theorem C on connected components of
$\Gamma_{p,1}(G)$ for finite $p$-groups.

## Main declarations

* `pGroup_inf_center_ne_bot_of_normal`, `pGroup_center_ne_bot`,
  `pGroup_exists_normal_subgroup_card_eq_pow`,
  `pGroup_isCyclic_or_mulEquiv_prod_of_unique_card_prime_sq`
* `card_piZero_gamma_p1_of_isCyclic_or_prod`
* `exists_irredChar_ind_and_res_of_nonabelian_prime_cube`,
  `existsUnique_irredChar_over_nonprincipal_frattini`
* `card_piZero_gamma_p1_of_card_frattini_eq_prime`
* `posetConnected_gamma_p1_of_semidirect_prime_sq`

## Source correspondence

* Section 4:
  * Lemma 6: `pGroup_inf_center_ne_bot_of_normal`,
    `pGroup_center_ne_bot`, `pGroup_exists_normal_subgroup_card_eq_pow`,
    `pGroup_isCyclic_or_mulEquiv_prod_of_unique_card_prime_sq`.
  * Lemma 7: `card_piZero_gamma_p1_of_isCyclic_or_prod`.
  * Lemma 8:
    `exists_irredChar_ind_and_res_of_nonabelian_prime_cube`,
    `existsUnique_irredChar_over_nonprincipal_frattini`.
  * Lemma 9:
    `card_piZero_gamma_p1_of_card_frattini_eq_prime`.
  * Lemma 10: `posetConnected_gamma_p1_of_semidirect_prime_sq`.

## Implementation notes

The proof of `card_piZero_gamma_p1_of_isCyclic_or_prod` uses `\Gamma_{p,1}(N)` as the codomain,
and the non-abelian case of `card_piZero_gamma_p1_of_card_frattini_eq_prime` connects the
principal fiber via linear character kernels directly. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_22410

/-! ### 1. Basic $p$-Group Structure Lemmas -/

section BasicPGroupLemmas

private theorem subgroup_eq_top_of_natCard_eq {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hcard : Nat.card ↥H = Nat.card G) : H = ⊤ :=
  Subgroup.index_eq_one.mp (Nat.eq_of_mul_eq_mul_right Nat.card_pos
    (by have := H.index_mul_card; rw [hcard] at this; exact this.trans (one_mul _).symm))

private theorem subgroup_eq_bot_of_natCard_eq_one {G : Type*} [Group G]
    {H : Subgroup G} (hcard : Nat.card ↥H = 1) : H = ⊥ := by
  obtain ⟨hsub, _⟩ := Nat.card_eq_one_iff_unique.mp hcard
  ext x; simp only [Subgroup.mem_bot]
  exact ⟨fun hx => congrArg Subtype.val (hsub.elim ⟨x, hx⟩ 1), fun hx => hx ▸ H.one_mem⟩

private theorem subgroup_eq_of_le_of_natCard_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hcard : Nat.card ↥H = Nat.card ↥K) : H = K := by
  have hStop : H.subgroupOf K = ⊤ := subgroup_eq_top_of_natCard_eq
    (by rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, hcard])
  exact le_antisymm hle fun x hx => (hStop.symm ▸ trivial : (⟨x, hx⟩ : K) ∈ H.subgroupOf K)

private theorem subgroup_eq_bot_or_self_of_prime_card {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] {H K : Subgroup G} (hK : Nat.card ↥K = p) (hle : H ≤ K) :
    H = ⊥ ∨ H = K := by
  have hdvd : Nat.card ↥H ∣ p := by
    rw [← hK, ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
    exact Subgroup.card_subgroup_dvd_card (H.subgroupOf K)
  rcases (Nat.dvd_prime hp.out).mp hdvd with h1 | hp'
  · exact Or.inl (subgroup_eq_bot_of_natCard_eq_one h1)
  · exact Or.inr (subgroup_eq_of_le_of_natCard_eq hle (hp'.trans hK.symm))

private theorem isCoatom_of_natCard_eq_prime_pow {G : Type*} [Group G] [Finite G]
    {p k : ℕ} [hp : Fact p.Prime] (hG : Nat.card G = p ^ (k + 1))
    {K : Subgroup G} (hK : Nat.card ↥K = p ^ k) : IsCoatom K := by
  refine ⟨fun htop => ?_, fun L hKL => ?_⟩
  · have h1 : p ^ k = p ^ (k + 1) := by
      rw [← hK, ← hG, htop, Nat.card_congr Subgroup.topEquiv.toEquiv]
    exact (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self k)).ne h1
  · have hlt_card : Nat.card ↥K < Nat.card ↥L := by
      let S : Subgroup L := K.subgroupOf L
      have hScard : Nat.card ↥S = Nat.card ↥K :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKL.le).toEquiv
      have hSne : S ≠ ⊤ := fun htop =>
        hKL.not_ge fun x hx => (htop.symm ▸ trivial : (⟨x, hx⟩ : L) ∈ S)
      have hind : 1 < S.index := by
        have := Subgroup.index_pos (H := S)
        have hne1 : S.index ≠ 1 := fun h1 => hSne (Subgroup.index_eq_one.mp h1)
        omega
      have hmul := S.index_mul_card
      rw [hScard] at hmul
      nlinarith [Nat.card_pos (α := ↥K)]
    obtain ⟨m, hmle, hm⟩ :=
      (Nat.dvd_prime_pow hp.out).mp (hG ▸ Subgroup.card_subgroup_dvd_card L)
    rw [hK, hm] at hlt_card
    have hkm : k < m := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hlt_card
    have hmeq : m = k + 1 := by omega
    exact subgroup_eq_top_of_natCard_eq (by rw [hm, hmeq, hG])

private def mulEquivFinTwoZModProd (p : ℕ) :
    Multiplicative (Fin 2 → ZMod p) ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p) where
  toFun f := (Multiplicative.ofAdd (Multiplicative.toAdd f 0),
    Multiplicative.ofAdd (Multiplicative.toAdd f 1))
  invFun x := Multiplicative.ofAdd (Fin.cases (Multiplicative.toAdd x.1)
    (fun _ => Multiplicative.toAdd x.2))
  left_inv f := Multiplicative.toAdd.injective (by ext i; fin_cases i <;> rfl)
  right_inv x := by rcases x with ⟨a, b⟩; ext <;> rfl
  map_mul' f g := by ext <;> rfl

private theorem quaternionGroup_a_zpow {n : ℕ} (i : ZMod (2 * n)) (m : ℤ) :
    (QuaternionGroup.a i : QuaternionGroup n) ^ m = QuaternionGroup.a ((m : ZMod (2 * n)) * i) := by
  have hnat : ∀ k : ℕ, (QuaternionGroup.a i : QuaternionGroup n) ^ k =
      QuaternionGroup.a ((k : ZMod (2 * n)) * i) := fun k => by
    induction k with
    | zero => rw [pow_zero, Nat.cast_zero, zero_mul, QuaternionGroup.a_zero]
    | succ k ih => rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_succ, add_mul, one_mul]
  have hinv : ∀ j : ZMod (2 * n), (QuaternionGroup.a j : QuaternionGroup n)⁻¹ =
      QuaternionGroup.a (-j) := fun j => inv_eq_of_mul_eq_one_right
    (by rw [QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero])
  cases m with
  | ofNat k => simpa using hnat k
  | negSucc k => rw [zpow_negSucc, hnat (k + 1), hinv]; simp; ring_nf

private theorem exists_two_subgroups_card_four_quaternionGroup {k : ℕ} (hk : 1 ≤ k) :
    ∃ H₁ H₂ : Subgroup (QuaternionGroup (2 ^ k)),
      Nat.card ↥H₁ = 2 ^ 2 ∧ Nat.card ↥H₂ = 2 ^ 2 ∧ H₁ ≠ H₂ := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  let a0 : QuaternionGroup (2 ^ k) := QuaternionGroup.a ((2 ^ (k - 1) : ℕ) : ZMod (2 * 2 ^ k))
  let x0 : QuaternionGroup (2 ^ k) := QuaternionGroup.xa 0
  refine ⟨Subgroup.zpowers a0, Subgroup.zpowers x0, ?_, ?_, ?_⟩
  · rw [Nat.card_zpowers, QuaternionGroup.orderOf_a]
    have hlt : 2 ^ (k - 1) < 2 * 2 ^ k := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.sub_le k 1)
      have := pow_pos (by decide : 0 < 2) k
      omega
    have hmul : 2 * 2 ^ k = 4 * 2 ^ (k - 1) := by
      have hk' : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk', pow_succ]
      ring
    rw [ZMod.val_natCast_of_lt hlt, hmul, Nat.gcd_mul_left_left,
      Nat.mul_div_cancel _ (pow_pos (by decide) (k - 1))]
    norm_num
  · rw [Nat.card_zpowers, QuaternionGroup.orderOf_xa]; norm_num
  · intro heq
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers x0)
    rw [quaternionGroup_a_zpow] at hm
    dsimp only [x0] at hm
    cases hm

/-- Every nontrivial normal subgroup of a finite `p`-group intersects the center nontrivially. -/
theorem pGroup_inf_center_ne_bot_of_normal {G : Type*} [Group G] [Finite G] {p n : ℕ}
    [Fact p.Prime] (hcard : Nat.card G = p ^ n) {H : Subgroup G} [H.Normal] (hH : H ≠ ⊥) :
    H ⊓ Subgroup.center G ≠ ⊥ := by
  obtain ⟨z, hz, hord⟩ := (IsPGroup.of_card hcard).exists_mem_inf_center_orderOf_eq_prime hH
  intro hbot
  rw [hbot, Subgroup.mem_bot] at hz
  rw [hz, orderOf_one] at hord
  exact (Fact.out : p.Prime).ne_one hord.symm

/-- Every nontrivial finite `p`-group has a nontrivial center. -/
theorem pGroup_center_ne_bot {G : Type*} [Group G] [Finite G] {p n : ℕ}
    [hp : Fact p.Prime] (hcard : Nat.card G = p ^ n) (hn : 1 ≤ n) :
    Subgroup.center G ≠ ⊥ := by
  have htop_ne : (⊤ : Subgroup G) ≠ ⊥ := fun hbot => by
    have h1 : Nat.card G = 1 := by
      rw [← Nat.card_congr Subgroup.topEquiv.toEquiv, hbot]; exact Nat.card_unique
    have hgt : 1 < p ^ n := one_lt_pow₀ hp.out.one_lt (by omega)
    omega
  simpa [top_inf_eq] using pGroup_inf_center_ne_bot_of_normal hcard htop_ne

/-- A finite `p`-group of order `p ^ n` has a normal subgroup of order `p ^ i` for each `i ≤ n`. -/
theorem pGroup_exists_normal_subgroup_card_eq_pow {G : Type*} [Group G] [Finite G] {p n : ℕ}
    [Fact p.Prime] (hcard : Nat.card G = p ^ n) {i : ℕ} (hi : i ≤ n) :
    ∃ H : Subgroup G, H.Normal ∧ Nat.card ↥H = p ^ i := by
  obtain ⟨K, hKnorm, -, -, hKcard⟩ := (IsPGroup.of_card hcard).exists_normal_between_card_eq_pow
    (bot_le : (⊥ : Subgroup G) ≤ ⊤) (by simp)
    (by rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]) (Nat.zero_le i) hi
  exact ⟨K, hKnorm, hKcard⟩

private theorem natCard_sup_mul_natCard_inf_pg {G : Type*} [Group G]
    {H K : Subgroup G} [H.Normal] :
    Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) = Nat.card ↥H * Nat.card ↥K := by
  calc Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K)
      = (H.relIndex (H ⊔ K) * Nat.card ↥H) * Nat.card ↥(H ⊓ K) := by
          rw [← Subgroup.relIndex_mul_card H (H ⊔ K), inf_eq_left.mpr le_sup_left]
    _ = (H.relIndex K * Nat.card ↥(H ⊓ K)) * Nat.card ↥H := by
          rw [Subgroup.relIndex_sup_left]; ring
    _ = Nat.card ↥K * Nat.card ↥H := by rw [Subgroup.relIndex_mul_card]
    _ = Nat.card ↥H * Nat.card ↥K := mul_comm _ _

private theorem isCyclic_of_unique_coatom_pGroup {G : Type*} [Group G] [Finite G]
    {p n : ℕ} [hp : Fact p.Prime] (hcard : Nat.card G = p ^ n) (hn : 1 ≤ n)
    (huniq : ∀ M₁ M₂ : Subgroup G, IsCoatom M₁ → IsCoatom M₂ → M₁ = M₂) :
    IsCyclic G := by
  by_contra hcyc
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have hrank_gt : 1 < Group.rank G := by
    rw [Group.isCyclic_iff_rank_le_one] at hcyc; omega
  obtain ⟨eQ⟩ := hG.nonempty_quotient_frattini_mulEquiv
  let π : G →* Multiplicative (Fin (Group.rank G) → ZMod p) :=
    eQ.toMonoidHom.comp (QuotientGroup.mk' (frattini G))
  have hπ_surj : Function.Surjective π :=
    eQ.surjective.comp (QuotientGroup.mk'_surjective (frattini G))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let ev : Fin (Group.rank G) → (G →* Multiplicative (ZMod p)) := fun i =>
    { toFun := fun g => Multiplicative.ofAdd (Multiplicative.toAdd (π g) i)
      map_one' := by
        change Multiplicative.ofAdd (Multiplicative.toAdd (π 1) i) = 1
        rw [map_one, toAdd_one, Pi.zero_apply, ofAdd_zero]
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (Multiplicative.toAdd (π (x * y)) i) =
          Multiplicative.ofAdd (Multiplicative.toAdd (π x) i) *
          Multiplicative.ofAdd (Multiplicative.toAdd (π y) i)
        rw [map_mul, toAdd_mul, Pi.add_apply, ofAdd_add] }
  have hev_surj : ∀ i, Function.Surjective (ev i) := fun i c => by
    obtain ⟨g, hg⟩ := hπ_surj (Multiplicative.ofAdd (fun _ => Multiplicative.toAdd c))
    refine ⟨g, ?_⟩
    change Multiplicative.ofAdd (Multiplicative.toAdd (π g) i) = c
    rw [hg]
    simp
  have hker_coat : ∀ i, IsCoatom (ev i).ker := fun i => by
    have hmul := Subgroup.card_ker_mul_card_of_surjective (hev_surj i)
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, hcard, pow_succ] at hmul
    exact isCoatom_of_natCard_eq_prime_pow hcard
      (Nat.eq_of_mul_eq_mul_right hp.out.pos hmul)
  let i₀ : Fin (Group.rank G) := ⟨0, by omega⟩
  let i₁ : Fin (Group.rank G) := ⟨1, by omega⟩
  have heq : (ev i₀).ker = (ev i₁).ker := huniq _ _ (hker_coat i₀) (hker_coat i₁)
  obtain ⟨g, hg⟩ := hπ_surj (Multiplicative.ofAdd (fun j : Fin (Group.rank G) =>
    if j = i₀ then (0 : ZMod p) else 1))
  have hg0 : g ∈ (ev i₀).ker := by
    rw [MonoidHom.mem_ker]
    change Multiplicative.ofAdd (Multiplicative.toAdd (π g) i₀) = 1
    rw [hg]
    simp
  have hg1 : g ∈ (ev i₁).ker := heq ▸ hg0
  rw [MonoidHom.mem_ker] at hg1
  change Multiplicative.ofAdd (Multiplicative.toAdd (π g) i₁) = 1 at hg1
  rw [hg] at hg1
  have hne : i₁ ≠ i₀ := fun h => by
    have := congrArg Fin.val h; simp [i₀, i₁] at this
  have h10 : (1 : ZMod p) = 0 := by
    have := congrArg Multiplicative.toAdd hg1
    simp [hne] at this
  exact one_ne_zero h10

private theorem mul_pow_of_comm_central {G : Type*} [Group G] {a b c : G}
    (hba : b * a = c * a * b) (hc : ∀ g : G, c * g = g * c) :
    (∀ r : ℕ, b ^ r * a = c ^ r * a * b ^ r) ∧
    (∀ r : ℕ, (a * b) ^ r = a ^ r * b ^ r * c ^ (Nat.choose r 2)) := by
  have hpow_comm : ∀ (k : ℕ) (g : G), c ^ k * g = g * c ^ k := fun k g => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hc, ← mul_assoc, ih, mul_assoc]
  have h1 : ∀ r : ℕ, b ^ r * a = c ^ r * a * b ^ r := fun r => by
    induction r with
    | zero => simp
    | succ r ih =>
      calc b ^ (r + 1) * a
          = b * (b ^ r * a) := by rw [pow_succ', mul_assoc]
        _ = b * (c ^ r * a * b ^ r) := by rw [ih]
        _ = (b * c ^ r) * a * b ^ r := by group
        _ = (c ^ r * b) * a * b ^ r := by rw [← hpow_comm r b]
        _ = c ^ r * (b * a) * b ^ r := by group
        _ = c ^ r * (c * a * b) * b ^ r := by rw [hba]
        _ = (c ^ r * c) * a * (b * b ^ r) := by group
        _ = c ^ (r + 1) * a * b ^ (r + 1) := by rw [← pow_succ, ← pow_succ']
  refine ⟨h1, fun r => ?_⟩
  induction r with
  | zero => simp
  | succ r ih =>
    have hchoose : Nat.choose (r + 1) 2 = Nat.choose r 2 + r := by
      rw [Nat.choose_succ_succ r 1, Nat.choose_one_right, add_comm]
    calc (a * b) ^ (r + 1)
        = (a * b) ^ r * (a * b) := by rw [pow_succ]
      _ = a ^ r * b ^ r * c ^ (Nat.choose r 2) * (a * b) := by rw [ih]
      _ = a ^ r * b ^ r * (c ^ (Nat.choose r 2) * (a * b)) := by group
      _ = a ^ r * b ^ r * ((a * b) * c ^ (Nat.choose r 2)) := by rw [hpow_comm]
      _ = a ^ r * (b ^ r * a) * b * c ^ (Nat.choose r 2) := by group
      _ = a ^ r * (c ^ r * a * b ^ r) * b * c ^ (Nat.choose r 2) := by rw [h1 r]
      _ = (a ^ r * c ^ r) * a * (b ^ r * b) * c ^ (Nat.choose r 2) := by group
      _ = (c ^ r * a ^ r) * a * b ^ (r + 1) * c ^ (Nat.choose r 2) := by
            rw [← hpow_comm r (a ^ r), ← pow_succ]
      _ = c ^ r * (a ^ (r + 1) * b ^ (r + 1)) * c ^ (Nat.choose r 2) := by
            rw [pow_succ]; group
      _ = (a ^ (r + 1) * b ^ (r + 1)) * c ^ r * c ^ (Nat.choose r 2) := by
            rw [hpow_comm r (a ^ (r + 1) * b ^ (r + 1))]
      _ = a ^ (r + 1) * b ^ (r + 1) * (c ^ (Nat.choose r 2) * c ^ r) := by
            rw [mul_assoc, hpow_comm r (c ^ (Nat.choose r 2))]
      _ = a ^ (r + 1) * b ^ (r + 1) * c ^ (Nat.choose (r + 1) 2) := by
            rw [← pow_add, ← hchoose]

private theorem pGroup_isCyclic_of_unique_card_prime_sq_ge_three {G : Type*} [Group G] [Finite G]
    {p n : ℕ} [hp : Fact p.Prime] (hcard : Nat.card G = p ^ n) (hn3 : 3 ≤ n)
    {H : Subgroup G} (hHcard : Nat.card ↥H = p ^ 2)
    (hHuniq : ∀ K : Subgroup G, Nat.card ↥K = p ^ 2 → K = H) : IsCyclic G := by
  induction n generalizing G with
  | zero => omega
  | succ m ih =>
    have hG : IsPGroup p G := IsPGroup.of_card hcard
    have _ : Group.IsNilpotent G := hG.isNilpotent
    by_cases hm2 : m = 2
    · subst hm2
      refine isCyclic_of_unique_coatom_pGroup hcard (by decide) fun M₁ M₂ hM₁ hM₂ => ?_
      have hMcard : ∀ M : Subgroup G, IsCoatom M → Nat.card ↥M = p ^ 2 := fun M hM => by
        have hmul := M.index_mul_card
        rw [(hG.normal_and_index_eq_prime_of_isCoatom hM).2, hcard, pow_succ'] at hmul
        exact Nat.eq_of_mul_eq_mul_left hp.out.pos hmul
      exact (hHuniq M₁ (hMcard M₁ hM₁)).trans (hHuniq M₂ (hMcard M₂ hM₂)).symm
    · have hm3 : 3 ≤ m := by omega
      by_cases hcoat : ∀ M₁ M₂ : Subgroup G, IsCoatom M₁ → IsCoatom M₂ → M₁ = M₂
      · exact isCyclic_of_unique_coatom_pGroup hcard (by omega) hcoat
      · exfalso
        push Not at hcoat
        obtain ⟨M₁, M₂, hM₁coat, hM₂coat, hMne⟩ := hcoat
        have hM₁_ni := hG.normal_and_index_eq_prime_of_isCoatom hM₁coat
        have hM₂_ni := hG.normal_and_index_eq_prime_of_isCoatom hM₂coat
        have _ : M₁.Normal := hM₁_ni.1
        have _ : M₂.Normal := hM₂_ni.1
        have hM₁card : Nat.card ↥M₁ = p ^ m := by
          have hmul := M₁.index_mul_card
          rw [hM₁_ni.2, hcard, pow_succ'] at hmul
          exact Nat.eq_of_mul_eq_mul_left hp.out.pos hmul
        have hM₂card : Nat.card ↥M₂ = p ^ m := by
          have hmul := M₂.index_mul_card
          rw [hM₂_ni.2, hcard, pow_succ'] at hmul
          exact Nat.eq_of_mul_eq_mul_left hp.out.pos hmul
        have hMcyc : ∀ M : Subgroup G, Nat.card ↥M = p ^ m → IsCyclic M ∧ H ≤ M :=
          fun M hMcard => by
          obtain ⟨K₀, -, hK₀card⟩ :=
            pGroup_exists_normal_subgroup_card_eq_pow hMcard (show 2 ≤ m by omega)
          have hK₀map : K₀.map M.subtype = H := hHuniq _ (by
            rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective M), hK₀card])
          have hHM : H ≤ M := by
            rw [← hK₀map]; rintro _ ⟨y, -, rfl⟩; exact y.2
          have hK₀uniq : ∀ K : Subgroup M, Nat.card ↥K = p ^ 2 → K = K₀ := fun K hK =>
            Subgroup.map_injective (Subgroup.subtype_injective M) <|
              (hHuniq _ (by
                rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective M), hK])).trans
                hK₀map.symm
          exact ⟨ih hMcard hm3 hK₀card hK₀uniq, hHM⟩
        obtain ⟨hM₁cyc, hHM₁⟩ := hMcyc M₁ hM₁card
        obtain ⟨hM₂cyc, -⟩ := hMcyc M₂ hM₂card
        have hM₁ab : IsMulCommutative M₁ := IsCyclic.isMulCommutative
        have hM₂ab : IsMulCommutative M₂ := IsCyclic.isMulCommutative
        have hsup_top : M₁ ⊔ M₂ = ⊤ := by
          have hlt : M₁ < M₁ ⊔ M₂ := lt_of_le_of_ne le_sup_left fun heq => by
            have hle : M₂ ≤ M₁ := le_sup_right.trans heq.symm.le
            exact hMne (subgroup_eq_of_le_of_natCard_eq hle (hM₂card.trans hM₁card.symm)).symm
          exact hM₁coat.2 (M₁ ⊔ M₂) hlt
        let N : Subgroup G := M₁ ⊓ M₂
        have hNcard : Nat.card ↥N = p ^ (m - 1) := by
          have hmul : Nat.card ↥(M₁ ⊔ M₂) * Nat.card ↥N = Nat.card ↥M₁ * Nat.card ↥M₂ :=
            natCard_sup_mul_natCard_inf_pg
          rw [hsup_top, Nat.card_congr Subgroup.topEquiv.toEquiv, hcard, hM₁card, hM₂card] at hmul
          have hpow : p ^ m * p ^ m = p ^ (m + 1) * p ^ (m - 1) := by
            rw [← pow_add, ← pow_add]
            congr 1; omega
          rw [hpow] at hmul
          exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos (m + 1)) hmul
        have hNcent : N ≤ Subgroup.center G := by
          intro n hn
          rw [Subgroup.mem_center_iff]
          have hle_cent : M₁ ⊔ M₂ ≤ Subgroup.centralizer ({n} : Set G) := sup_le
            (fun x hx => by
              rw [Subgroup.mem_centralizer_iff]
              intro y hy; rw [Set.mem_singleton_iff.mp hy]
              exact congrArg Subtype.val (hM₁ab.is_comm.comm ⟨n, hn.1⟩ ⟨x, hx⟩))
            (fun x hx => by
              rw [Subgroup.mem_centralizer_iff]
              intro y hy; rw [Set.mem_singleton_iff.mp hy]
              exact congrArg Subtype.val (hM₂ab.is_comm.comm ⟨n, hn.2⟩ ⟨x, hx⟩))
          intro g
          have hg : g ∈ Subgroup.centralizer ({n} : Set G) := hle_cent (hsup_top.symm ▸ trivial)
          exact (Subgroup.mem_centralizer_iff.mp hg n (Set.mem_singleton n)).symm
        obtain ⟨g₁, hg₁⟩ := hM₁cyc
        obtain ⟨g₂, hg₂⟩ := hM₂cyc
        let b₀ : G := g₁.1
        let a : G := g₂.1
        have hpow_M₁ : ∀ g : G, g ^ p ∈ M₁ := fun g => by
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
          have hqcard : Nat.card (G ⧸ M₁) = p := by rw [← Subgroup.index_eq_card, hM₁_ni.2]
          rw [← hqcard]
          exact pow_card_eq_one'
        have hpow_M₂ : ∀ g : G, g ^ p ∈ M₂ := fun g => by
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
          have hqcard : Nat.card (G ⧸ M₂) = p := by rw [← Subgroup.index_eq_card, hM₂_ni.2]
          rw [← hqcard]
          exact pow_card_eq_one'
        have hap_N : a ^ p ∈ N := ⟨hpow_M₁ a, M₂.pow_mem g₂.2 p⟩
        have hb₀p_N : b₀ ^ p ∈ N := ⟨M₁.pow_mem g₁.2 p, hpow_M₂ b₀⟩
        have hord_b₀ : orderOf b₀ = p ^ m := by
          have hord_g₁ : orderOf g₁ = p ^ m := by
            rw [← hM₁card, orderOf_eq_card_of_forall_mem_zpowers hg₁]
          exact (Subgroup.orderOf_coe g₁).trans hord_g₁
        have hord_b₀p : orderOf (b₀ ^ p) = p ^ (m - 1) := by
          rw [orderOf_pow' b₀ hp.out.ne_zero, hord_b₀]
          have hpowm : p ^ m = p ^ (m - 1) * p := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
          rw [hpowm, Nat.gcd_eq_right (dvd_mul_left p (p ^ (m - 1))),
            Nat.mul_div_cancel _ hp.out.pos]
        have hzp_N : Subgroup.zpowers (b₀ ^ p) = N :=
          subgroup_eq_of_le_of_natCard_eq (Subgroup.zpowers_le.mpr hb₀p_N)
            (by rw [Nat.card_zpowers, hord_b₀p, hNcard])
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hzp_N.symm ▸ hap_N)
        let b : G := b₀ ^ (-k)
        have hbM₁ : b ∈ M₁ := M₁.zpow_mem g₁.2 (-k)
        have hbp_eq : b ^ p = (a ^ p)⁻¹ := by
          dsimp only [b]
          rw [← zpow_natCast, ← zpow_mul, mul_comm (-k), zpow_mul, zpow_natCast,
            zpow_neg, hk]
        have hapbp : a ^ p * b ^ p = 1 := by rw [hbp_eq, mul_inv_cancel]
        have hbp_N : b ^ p ∈ N := hbp_eq ▸ N.inv_mem hap_N
        let x : G := a * b
        have hx_not_M₁ : x ∉ M₁ := fun hxM₁ => by
          have haM₁ : a ∈ M₁ := by
            simpa [x, mul_assoc] using M₁.mul_mem hxM₁ (M₁.inv_mem hbM₁)
          have hM₂M₁ : M₂ ≤ M₁ := fun y hy => by
            obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hg₂ ⟨y, hy⟩)
            have hyr : y = a ^ r := by simpa [a] using (congrArg Subtype.val hr).symm
            exact hyr ▸ M₁.zpow_mem haM₁ r
          exact hMne (subgroup_eq_of_le_of_natCard_eq hM₂M₁ (hM₂card.trans hM₁card.symm)).symm
        let c : G := b * a * b⁻¹ * a⁻¹
        have hcN : c ∈ N := by
          refine ⟨?_, ?_⟩
          · have h1 : a * b⁻¹ * a⁻¹ ∈ M₁ := hM₁_ni.1.conj_mem b⁻¹ (M₁.inv_mem hbM₁) a
            simpa [c, mul_assoc] using M₁.mul_mem hbM₁ h1
          · have h2 : b * a * b⁻¹ ∈ M₂ := hM₂_ni.1.conj_mem a g₂.2 b
            exact M₂.mul_mem h2 (M₂.inv_mem g₂.2)
        have hccent : ∀ g : G, c * g = g * c := fun g =>
          (Subgroup.mem_center_iff.mp (hNcent hcN) g).symm
        have hba : b * a = c * a * b := by dsimp only [c]; group
        obtain ⟨hbr, habr⟩ := mul_pow_of_comm_central hba hccent
        have hcp : c ^ p = 1 := by
          have hcomm_bp : b ^ p * a = a * b ^ p :=
            (Subgroup.mem_center_iff.mp (hNcent hbp_N) a).symm
          have h1 : c ^ p * (a * b ^ p) = 1 * (a * b ^ p) := by
            rw [one_mul, ← mul_assoc, ← hbr p, hcomm_bp]
          exact mul_right_cancel h1
        have hxp : x ^ p = c ^ (Nat.choose p 2) := by
          dsimp only [x]
          rw [habr p, hapbp, one_mul]
        have hxp2 : x ^ (p ^ 2) = 1 := by
          rw [sq, pow_mul, hxp, ← pow_mul, mul_comm, pow_mul, hcp, one_pow]
        have hx_ne1 : x ≠ 1 := fun h1 => hx_not_M₁ (h1 ▸ M₁.one_mem)
        obtain ⟨d, hdle, hd⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hxp2)
        have hd0 : d ≠ 0 := fun h0 => hx_ne1 (orderOf_eq_one_iff.mp (by rwa [h0, pow_zero] at hd))
        have hd12 : d = 1 ∨ d = 2 := by omega
        rcases hd12 with rfl | rfl
        · rw [pow_one] at hd
          obtain ⟨Z₀, -, hZ₀card⟩ :=
            pGroup_exists_normal_subgroup_card_eq_pow hNcard (show 1 ≤ m - 1 by omega)
          let Z : Subgroup G := Z₀.map N.subtype
          have hZcard : Nat.card ↥Z = p := by
            rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective N), hZ₀card, pow_one]
          have hZN : Z ≤ N := by rintro _ ⟨y, -, rfl⟩; exact y.2
          have hZM₁ : Z ≤ M₁ := hZN.trans inf_le_left
          have hZcent : Z ≤ Subgroup.center G := hZN.trans hNcent
          let X : Subgroup G := Subgroup.zpowers x
          have hXcard : Nat.card ↥X = p := by rw [Nat.card_zpowers, hd]
          have hXZ_disj : X ⊓ Z = ⊥ := by
            rcases subgroup_eq_bot_or_self_of_prime_card hXcard inf_le_left with hbot | hself
            · exact hbot
            · exact (hx_not_M₁ (hZM₁ ((inf_eq_left.mp hself) (Subgroup.mem_zpowers x)))).elim
          have hXZ_comm : ∀ u ∈ X, ∀ z ∈ Z, Commute u z := fun u _ z hz =>
            Subgroup.mem_center_iff.mp (hZcent hz) u
          have hXZ_eq : X ⊔ Z = H := hHuniq _ (by
            rw [← Nat.card_congr (internalProdMulEquiv hXZ_disj hXZ_comm).toEquiv,
              Nat.card_prod, hXcard, hZcard, sq])
          exact hx_not_M₁ (hHM₁ (hXZ_eq ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers x)))
        · have hX_eq : Subgroup.zpowers x = H := hHuniq _ (by rw [Nat.card_zpowers, hd])
          exact hx_not_M₁ (hHM₁ (hX_eq ▸ Subgroup.mem_zpowers x))

/-- A finite `p`-group with a unique subgroup of order `p ^ 2` is either cyclic or isomorphic to
`C_p × C_p`. -/
theorem pGroup_isCyclic_or_mulEquiv_prod_of_unique_card_prime_sq {G : Type*} [Group G] [Finite G]
    {p n : ℕ} [hp : Fact p.Prime] (hcard : Nat.card G = p ^ n)
    (huniq : ∃! H : Subgroup G, Nat.card ↥H = p ^ 2) :
    IsCyclic G ∨ Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  obtain ⟨H, hHcard, hHuniq⟩ := huniq
  have hn2 : 2 ≤ n := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp
    (by rw [← hHcard, ← hcard]; exact Subgroup.card_subgroup_dvd_card H)
  by_cases hn_eq : n = 2
  · subst hn_eq
    by_cases hcyc : IsCyclic G
    · exact Or.inl hcyc
    · right
      have hrank_le : Group.rank G ≤ 2 := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp
        (by rw [← hG.index_frattini_eq_pow_rank, ← hcard]; exact Subgroup.index_dvd_card _)
      have hrank_gt : 1 < Group.rank G := by
        rw [Group.isCyclic_iff_rank_le_one] at hcyc; omega
      have hrank : Group.rank G = 2 := by omega
      have hfrat_bot : frattini G = ⊥ := subgroup_eq_bot_of_natCard_eq_one (by
        have hmul := (frattini G).index_mul_card
        rw [hG.index_frattini_eq_pow_rank, hrank, hcard] at hmul
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos 2) (hmul.trans (mul_one _).symm))
      obtain ⟨eQ⟩ := hG.nonempty_quotient_frattini_mulEquiv
      have eG : G ≃* G ⧸ frattini G :=
        QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hfrat_bot.symm)
      have eR : Multiplicative (Fin (Group.rank G) → ZMod p) ≃*
          Multiplicative (Fin 2 → ZMod p) :=
        { toFun := fun f => Multiplicative.ofAdd (fun i =>
            Multiplicative.toAdd f (Fin.cast hrank.symm i))
          invFun := fun g => Multiplicative.ofAdd (fun i =>
            Multiplicative.toAdd g (Fin.cast hrank i))
          left_inv := fun _ => by ext; rfl
          right_inv := fun _ => by ext; rfl
          map_mul' := fun _ _ => by ext; rfl }
      exact ⟨(eG.trans eQ).trans (eR.trans (mulEquivFinTwoZModProd p))⟩
  · exact Or.inl (pGroup_isCyclic_of_unique_card_prime_sq_ge_three hcard (by omega) hHcard hHuniq)

end BasicPGroupLemmas

/-! ### 2. Connected Components for Cyclic Groups and `C_p × C_p` -/

section PrimeSqComponents

private theorem card_piZero_gamma_pe_of_card_eq_prime_pow_succ {G : Type*} [Group G] [Finite G]
    {p e : ℕ} [hp : Fact p.Prime] (_hG : IsPGroup p G) [IsMulCommutative G]
    (hcard : Nat.card G = p ^ (e + 1)) :
    Nat.card (PosetPiZero (Gamma_pe G p e)) = p ^ (e + 1) := by
  have hsub_top : ∀ H : S_pe G p e, H.1 = ⊤ := fun H => by
    have hge : p ^ (e + 1) ≤ Nat.card ↥H.1 :=
      Nat.le_of_dvd Nat.card_pos ((prime_pow_lt_card_iff_dvd H.2.1).mp H.2.2)
    have hle : Nat.card ↥H.1 ≤ p ^ (e + 1) :=
      hcard ▸ Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H.1)
    exact subgroup_eq_top_of_natCard_eq (by omega)
  have hdisc : ∀ x y : Gamma_pe G p e, x ≤ y → x = y := fun x y hxy => by
    have hsub : x.subgroup = y.subgroup :=
      Subtype.ext ((hsub_top x.subgroup).trans (hsub_top y.subgroup).symm)
    rcases x with ⟨Hx, φ⟩; rcases y with ⟨Hy, ψ⟩; dsimp only at hsub; subst hsub
    rcases hxy with ⟨hle, hne⟩
    have hres : restrictIrredChar hle ψ = irredCharToClassFun ψ := by
      ext a; rw [restrictIrredChar_apply, irredCharToClassFun_apply]
    classical
    rw [hres, charInnerProd_irred_eq_ite] at hne
    by_cases h : φ = ψ
    · subst h; rfl
    · simp [h] at hne
  let topElem : S_pe G p e := ⟨⊤, IsPGroup.iff_card.mpr
    ⟨e + 1, by rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]⟩, by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]
    exact Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self e)⟩
  let eqv : Gamma_pe G p e ≃ TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup G) :=
    { toFun := fun x => transportIrredChar (MulEquiv.subgroupCongr (hsub_top x.subgroup)) x.char
      invFun := fun φ => ⟨topElem, φ⟩
      left_inv := fun x => Gamma_pe.ext (Subtype.ext (hsub_top x.subgroup).symm) fun a b hab => by
        rw [transportIrredChar_apply]; exact congrArg x.char.1 (Subtype.ext hab)
      right_inv := fun φ => Subtype.ext (by ext a; rw [transportIrredChar_apply]; rfl) }
  rw [card_posetPiZero_of_discrete hdisc, Nat.card_congr eqv,
    card_irreducibleCharacters_of_isMulCommutative (⊤ : Subgroup G),
    Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]

private theorem card_piZero_gamma_p1_of_isCyclic {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (hG : IsPGroup p G) (hcard : p ^ 2 ≤ Nat.card G) [IsCyclic G] :
    Nat.card (PosetPiZero (Gamma_pe G p 1)) = p ^ 2 := by
  have : IsMulCommutative G := IsCyclic.isMulCommutative
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
  have hn2 : 2 ≤ n := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (hn ▸ hcard)
  obtain ⟨N, -, hNcard⟩ := pGroup_exists_normal_subgroup_card_eq_pow hn hn2
  have hNle : ∀ K : S_pe G p 1, N ≤ K.1 := fun K =>
    IsCyclic.subgroup_le_iff_card_dvd.mpr (hNcard ▸ (prime_pow_lt_card_iff_dvd K.2.1).mp K.2.2)
  have hNp : IsPGroup p N := IsPGroup.of_card hNcard
  let topN : S_pe N p 1 := ⟨⊤, IsPGroup.iff_card.mpr
    ⟨2, by rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hNcard]⟩, by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hNcard]
    exact Nat.pow_lt_pow_right hp.out.one_lt (by decide)⟩
  let NElem : S_pe G p 1 := ⟨N, hNp, by
    rw [hNcard]; exact Nat.pow_lt_pow_right hp.out.one_lt (by decide)⟩
  let α : Gamma_pe G p 1 → Gamma_pe N p 1 := fun x =>
    ⟨topN, transportIrredChar Subgroup.topEquiv.symm
      (restrictLinearIrredChar (hNle x.subgroup) x.char)⟩
  have hα_mono : Monotone α := fun x y ⟨hle, hne⟩ => by
    have hchar := (charInnerProd_restrictLinearIrredChar_ne_zero_iff hle x.char y.char).mp hne
    have heq : α x = α y := Gamma_pe.ext rfl fun a b hab => by
      have hab' : a = b := Subtype.ext hab; subst hab'
      dsimp only [α]
      rw [transportIrredChar_apply, transportIrredChar_apply,
        restrictLinearIrredChar_apply, restrictLinearIrredChar_apply, hchar,
        restrictLinearIrredChar_apply]
    rw [heq]
  have hα_surj : Function.Surjective α := fun y => by
    have hy_top : y.subgroup.1 = ⊤ := by
      have hge : p ^ 2 ≤ Nat.card ↥y.subgroup.1 :=
        Nat.le_of_dvd Nat.card_pos ((prime_pow_lt_card_iff_dvd y.subgroup.2.1).mp y.subgroup.2.2)
      have hle : Nat.card ↥y.subgroup.1 ≤ p ^ 2 :=
        hNcard ▸ Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card y.subgroup.1)
      exact subgroup_eq_top_of_natCard_eq (by rw [hNcard]; omega)
    let θ := transportIrredChar ((MulEquiv.subgroupCongr hy_top).trans Subgroup.topEquiv) y.char
    refine ⟨⟨NElem, θ⟩, Gamma_pe.ext (Subtype.ext hy_top.symm) fun a b hab => ?_⟩
    dsimp only [α]
    rw [transportIrredChar_apply, restrictLinearIrredChar_apply, transportIrredChar_apply]
    exact congrArg y.char.1 (Subtype.ext hab)
  have hlb : p ^ 2 ≤ Nat.card (PosetPiZero (Gamma_pe G p 1)) := by
    rw [← card_piZero_gamma_pe_of_card_eq_prime_pow_succ hNp hNcard]
    exact piZero_card_le_of_surjective hα_mono hα_surj
  have hub : Nat.card (PosetPiZero (Gamma_pe G p 1)) ≤ p ^ 2 := by
    rw [← show Nat.card (TauCeti.irreducibleCharacters ℂ N) = p ^ 2 by
      rw [card_irreducibleCharacters_of_isMulCommutative N, hNcard]]
    refine Nat.card_le_card_of_surjective
      (fun θ => (⟦⟨NElem, θ⟩⟧ : PosetPiZero (Gamma_pe G p 1))) fun C => ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep C
    let θ := restrictLinearIrredChar (hNle x.subgroup) x.char
    exact ⟨θ, posetCompRel_iff_quotient_eq.mp (posetCompRel_of_le ⟨hNle x.subgroup,
      (charInnerProd_restrictLinearIrredChar_ne_zero_iff (hNle x.subgroup) θ x.char).mpr rfl⟩)⟩
  exact le_antisymm hub hlb

/-- If `G` is a finite `p`-group of order at least `p ^ 2` that is cyclic or isomorphic to
`C_p × C_p`, then `Γ_{p,1}(G)` has exactly `p ^ 2` connected components. -/
theorem card_piZero_gamma_p1_of_isCyclic_or_prod {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (hG : IsPGroup p G) (hcard : p ^ 2 ≤ Nat.card G)
    (hstruct : IsCyclic G ∨ Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p))) :
    Nat.card (PosetPiZero (Gamma_pe G p 1)) = p ^ 2 := by
  rcases hstruct with hcyc | hne
  · exact card_piZero_gamma_p1_of_isCyclic hG hcard
  · obtain ⟨e⟩ := hne
    have hGcard : Nat.card G = p ^ 2 := by
      rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
        Nat.card_zmod, sq]
    have : IsMulCommutative G := ⟨⟨fun a b => e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
    exact card_piZero_gamma_pe_of_card_eq_prime_pow_succ hG hGcard

end PrimeSqComponents

/-! ### 3. Non-Abelian Groups of Order $p^3$ -/

section NonabelianPrimeCube

private theorem nonabelian_prime_cube_linear_and_degrees {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] (hcard : Nat.card G = p ^ 3) (hnonab : ¬ IsMulCommutative G)
    [Invertible (Nat.card G : ℂ)] :
    (TauCeti.linearDegreeRows ℂ G).card = p ^ 2 ∧
    ∀ i : Fin (Nat.card (ConjClasses G)),
      i ∉ TauCeti.linearDegreeRows ℂ G → TauCeti.characterDegree ℂ i = p := by
  have hextra := (isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hcard).mpr
    hnonab
  obtain ⟨-, -, hCZ, hZcard⟩ := isExtraspecialPGroup_iff.mp hextra
  have hlin_card : (TauCeti.linearDegreeRows ℂ G).card = p ^ 2 := by
    rw [TauCeti.card_linearDegreeRows_eq_index_commutator]
    have hmul := (commutator G).index_mul_card
    have hcomm_card : Nat.card ↥(commutator G) = p := hCZ ▸ hZcard
    rw [hcomm_card, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos (by linarith [show p ^ 3 = p ^ 2 * p by ring])
  refine ⟨hlin_card, fun i hi => ?_⟩
  obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow hp.out).mp
    (hcard ▸ TauCeti.characterDegree_dvd_card ℂ i)
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have h0 : k = 0 := by omega
    rw [h0, pow_zero] at hk
    exact hi (TauCeti.mem_linearDegreeRows_iff.mpr hk)
  have hle_sum : ∑ j ∈ insert i (TauCeti.linearDegreeRows ℂ G),
      TauCeti.characterDegree ℂ j ^ 2 ≤ p ^ 3 := by
    have hsum := TauCeti.sum_characterDegree_sq_eq_card ℂ (G := G)
    rw [hcard] at hsum
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hlin_sum : ∑ j ∈ TauCeti.linearDegreeRows ℂ G, TauCeti.characterDegree ℂ j ^ 2 = p ^ 2 := by
    rw [Finset.sum_congr rfl fun j hj => by rw [TauCeti.mem_linearDegreeRows_iff.mp hj, one_pow],
      Finset.sum_const, smul_eq_mul, mul_one, hlin_card]
  rw [Finset.sum_insert hi, hlin_sum, hk] at hle_sum
  have hk_lt : k < 2 := by
    by_contra hk2
    have hpow : p ^ 4 ≤ (p ^ k) ^ 2 := calc
      p ^ 4 = (p ^ 2) ^ 2 := by ring
      _ ≤ (p ^ k) ^ 2 := Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.out.pos (by omega)) 2
    have hlt4 : p ^ 3 < p ^ 4 := Nat.pow_lt_pow_right hp.out.one_lt (by decide)
    omega
  rw [hk, show k = 1 by omega, pow_one]

/-- For a non-abelian group `G` of order `p ^ 3` with Frattini subgroup `N = Φ(G)` and any
non-principal `θ ∈ Irr(N)`, there exists `χ ∈ Irr(G)` such that `θ^G = p • χ` and `χ|_N = p • θ`.
-/
theorem exists_irredChar_ind_and_res_of_nonabelian_prime_cube {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] (hcard : Nat.card G = p ^ 3) (hnonab : ¬ IsMulCommutative G)
    (θ : TauCeti.irreducibleCharacters ℂ (frattini G))
    (hθ : θ ≠ trivialIrredChar (frattini G)) :
    ∃ χ : TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup G),
      (Subgroup.indClassFunction (frattini G) (irredCharToClassFun θ) =
        (p : ℂ) • TauCeti.ClassFunction.comap Subgroup.topEquiv.symm.toMonoidHom
          (irredCharToClassFun χ)) ∧
      restrictIrredChar (le_top : frattini G ≤ ⊤) χ = (p : ℂ) • irredCharToClassFun θ := by
  classical
  let _ := Fintype.ofFinite G
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  have hextra := (isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hcard).mpr
    hnonab
  obtain ⟨-, hΦC, hCZ, hZcard⟩ := isExtraspecialPGroup_iff.mp hextra
  have hΦZ : frattini G = Subgroup.center G := hΦC.trans hCZ
  have hΦcard : Nat.card ↥(frattini G) = p := hΦZ ▸ hZcard
  have hΦcomm : ∀ z ∈ frattini G, ∀ g ∈ (⊤ : Subgroup G), Commute z g := fun z hz g _ =>
    (Subgroup.mem_center_iff.mp (hΦZ ▸ hz) g).symm
  have : IsMulCommutative ↥(frattini G) :=
    ⟨⟨fun a b => Subtype.ext (hΦcomm a.1 a.2 b.1 trivial).eq⟩⟩
  have hdeg_nonlin := (nonabelian_prime_cube_linear_and_degrees hcard hnonab).2
  obtain ⟨χ, hχθ⟩ := exists_le_irredChar (le_top : frattini G ≤ ⊤) θ
  let χG : TauCeti.irreducibleCharacters ℂ G := transportIrredChar Subgroup.topEquiv χ
  obtain ⟨i₀, hi₀⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ χG.2
  have hi₀_nonlin : i₀ ∉ TauCeti.linearDegreeRows ℂ G := fun hlin => by
    have hres_triv : restrictIrredChar (le_top : frattini G ≤ ⊤) χ =
        (1 : ℂ) • irredCharToClassFun (trivialIrredChar (frattini G)) := by
      ext z
      rw [restrictIrredChar_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, one_mul,
        irredCharToClassFun_apply, trivialIrredChar_apply]
      have h1 : TauCeti.irreducibleCharacter ℂ i₀ z.1 = 1 :=
        (@TauCeti.mem_commutator_iff_forall_linearDegreeRows G _ _ z.1).mp (hΦC ▸ z.2) i₀ hlin
      have h2 : χG.1 z.1 = 1 := (congrFun hi₀ z.1).symm.trans h1
      change χ.1 ⟨z.1, trivial⟩ = 1
      rw [← h2]; dsimp only [χG]; rw [transportIrredChar_apply]; rfl
    exact hθ ((charInnerProd_restrict_eq_iff_of_eq_smul le_top one_ne_zero hres_triv θ).mp hχθ)
  have hdeg_i₀ : TauCeti.characterDegree ℂ i₀ = p := hdeg_nonlin i₀ hi₀_nonlin
  have hχ1 : χ.1 1 = (p : ℂ) := by
    have h1 := congrFun hi₀ 1
    rw [TauCeti.irreducibleCharacter_one, hdeg_i₀] at h1
    have h2 : χG.1 1 = χ.1 1 := by dsimp only [χG]; rw [transportIrredChar_apply, map_one]
    exact h2.symm.trans h1.symm
  have hres : restrictIrredChar (le_top : frattini G ≤ ⊤) χ = (p : ℂ) • irredCharToClassFun θ := by
    have hθ_eq := (centralConstituent_eq_iff (le_top : frattini G ≤ ⊤) hΦcomm χ θ).mpr hχθ
    have hcent := (restrictIrredChar_eq_smul_centralConstituent le_top hΦcomm χ).2.2
    rw [← hθ_eq, hχ1] at hcent; exact hcent
  refine ⟨χ, ?_, hres⟩
  let indθ := Subgroup.indClassFunction (frattini G) (irredCharToClassFun θ)
  let ρ := TauCeti.irreducibleRepresentation ℂ (G := G)
  have hexp : ∑ i, TauCeti.ClassFunction.characterPairing (TauCeti.ClassFunction.ofCharacter (ρ i))
      indθ • TauCeti.ClassFunction.ofCharacter (ρ i) = indθ :=
    TauCeti.ClassFunction.sum_characterPairing_smul_ofCharacter ρ
      (TauCeti.pairwise_isEmpty_equiv_irreducibleRepresentation ℂ (G := G)) (Nat.card_fin _) indθ
  obtain ⟨nθ, σθ, _, hσθ⟩ := TauCeti.mem_irreducibleCharacters_iff.mp θ.2
  have hθ_ofChar : irredCharToClassFun θ = TauCeti.ClassFunction.ofCharacter σθ := by
    ext z; rw [irredCharToClassFun_apply, TauCeti.ClassFunction.ofCharacter_apply]
    exact (congrFun hσθ z).symm
  have hGunit : IsUnit (Nat.card G : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let m : Fin (Nat.card (ConjClasses G)) → ℕ := fun i =>
    Module.finrank ℂ (Representation.IntertwiningMap ((ρ i).comp (frattini G).subtype) σθ)
  have hpair_eq : ∀ i, TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofCharacter (ρ i)) indθ = (m i : ℂ) := fun i => by
    rw [TauCeti.ClassFunction.characterPairing_symm,
      TauCeti.characterPairing_ind hGunit (irredCharToClassFun θ) _]
    have hcomap : TauCeti.ClassFunction.comap (frattini G).subtype
        (TauCeti.ClassFunction.ofCharacter (ρ i)) =
        TauCeti.ClassFunction.ofCharacter ((ρ i).comp (frattini G).subtype) := by
      ext z
      rw [TauCeti.ClassFunction.comap_apply, TauCeti.ClassFunction.ofCharacter_apply,
        TauCeti.ClassFunction.ofCharacter_apply]; rfl
    rw [hθ_ofChar, hcomap]
    convert TauCeti.ClassFunction.characterPairing_ofCharacter_eq_finrank
      (k := ℂ) (G := ↥(frattini G)) σθ ((ρ i).comp (frattini G).subtype)
  have hcomap_i₀ : TauCeti.ClassFunction.ofCharacter (ρ i₀) =
      TauCeti.ClassFunction.comap Subgroup.topEquiv.symm.toMonoidHom (irredCharToClassFun χ) := by
    ext g
    rw [TauCeti.ClassFunction.ofCharacter_apply, TauCeti.character_irreducibleRepresentation,
      TauCeti.ClassFunction.comap_apply, irredCharToClassFun_apply]
    exact (congrFun hi₀ g).trans (transportIrredChar_apply Subgroup.topEquiv χ g)
  have hmi₀ : m i₀ = p := Nat.cast_injective (by
    rw [← hpair_eq i₀, TauCeti.ClassFunction.characterPairing_symm,
      TauCeti.characterPairing_ind hGunit (irredCharToClassFun θ) _]
    have hres_eq : TauCeti.ClassFunction.comap (frattini G).subtype
        (TauCeti.ClassFunction.ofCharacter (ρ i₀)) =
        restrictIrredChar (le_top : frattini G ≤ ⊤) χ := by
      ext z; rw [hcomap_i₀, TauCeti.ClassFunction.comap_apply, TauCeti.ClassFunction.comap_apply,
        irredCharToClassFun_apply, restrictIrredChar_apply]; rfl
    rw [hres_eq, ← charInnerProd_eq_characterPairing, hres, charInnerProd_smul_right,
      charInnerProd_self, mul_one])
  have hind1 : indθ.1 1 = ((p ^ 2 : ℕ) : ℂ) := by
    have hΦunit : IsUnit (Nat.card ↥(frattini G) : ℂ) :=
      isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    rw [show indθ.1 1 = Subgroup.indClassFun (frattini G) (irredCharToClassFun θ).1 1 from
      Subgroup.indClassFunction_apply (frattini G) (irredCharToClassFun θ) 1,
      Subgroup.indClassFun_eq_natCard_inv_mul_sum (frattini G) hΦunit (irredCharToClassFun θ).2 1]
    have hterm : ∀ x : G, (if h : x⁻¹ * 1 * x ∈ frattini G then
        (irredCharToClassFun θ).1 ⟨x⁻¹ * 1 * x, h⟩ else 0) = 1 := fun x => by
      have h1 : x⁻¹ * 1 * x = 1 := by group
      have hmem : x⁻¹ * 1 * x ∈ frattini G := h1.symm ▸ (frattini G).one_mem
      simp only [hmem, ↓reduceDIte]
      rw [show (⟨x⁻¹ * 1 * x, hmem⟩ : frattini G) = 1 from Subtype.ext h1,
        irredCharToClassFun_apply]
      exact irredChar_one_eq_one_of_isMulCommutative θ
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
      hΦcard, hcard]
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    push_cast; field_simp [hp0]
  have hsum_nat : ∑ i, m i * TauCeti.characterDegree ℂ i = p ^ 2 := Nat.cast_injective (R := ℂ) (by
    have hval := congrArg (fun f : TauCeti.ClassFunction ℂ G => f.1 1) hexp
    have hval' : (∑ i, (m i : ℂ) * (TauCeti.characterDegree ℂ i : ℂ)) = ((p ^ 2 : ℕ) : ℂ) := by
      rw [← hind1, ← hval]
      change ∑ i, (m i : ℂ) * (TauCeti.characterDegree ℂ i : ℂ) =
        (∑ i, TauCeti.ClassFunction.characterPairing (TauCeti.ClassFunction.ofCharacter (ρ i))
          indθ • TauCeti.ClassFunction.ofCharacter (ρ i)).1 1
      rw [Submodule.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hpair_eq i,
        TauCeti.ClassFunction.ofCharacter_apply, TauCeti.character_irreducibleRepresentation,
        TauCeti.irreducibleCharacter_one]
    simpa [Nat.cast_sum, Nat.cast_mul] using hval')
  have hzero : ∀ i, i ≠ i₀ → m i = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i => m i * TauCeti.characterDegree ℂ i) (Finset.mem_univ i₀)
    rw [hsum_nat, hmi₀, hdeg_i₀, ← sq] at hsplit
    have hsum0 : ∑ i ∈ Finset.univ.erase i₀, m i * TauCeti.characterDegree ℂ i = 0 := by omega
    intro i hi
    have hterm0 := (Finset.sum_eq_zero_iff.mp hsum0) i
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    exact (Nat.mul_eq_zero.mp hterm0).resolve_right (TauCeti.characterDegree_pos ℂ i).ne'
  calc indθ
      = ∑ i, (m i : ℂ) • TauCeti.ClassFunction.ofCharacter (ρ i) := by
        rw [← hexp]; exact Finset.sum_congr rfl fun i _ => by rw [hpair_eq i]
    _ = (m i₀ : ℂ) • TauCeti.ClassFunction.ofCharacter (ρ i₀) :=
        Finset.sum_eq_single i₀ (fun i _ hi => by rw [hzero i hi, Nat.cast_zero, zero_smul])
          (fun h => (h (Finset.mem_univ i₀)).elim)
    _ = (p : ℂ) • TauCeti.ClassFunction.comap Subgroup.topEquiv.symm.toMonoidHom
          (irredCharToClassFun χ) := by rw [hmi₀, hcomap_i₀]

/-- For a non-abelian group `G` of order `p ^ 3` and any non-principal `θ ∈ Irr(Φ(G))`, there is a
unique irreducible character `χ ∈ Irr(⊤)` lying over `θ`. -/
theorem existsUnique_irredChar_over_nonprincipal_frattini {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] (hcard : Nat.card G = p ^ 3) (hnonab : ¬ IsMulCommutative G)
    (θ : TauCeti.irreducibleCharacters ℂ (frattini G))
    (hθ : θ ≠ trivialIrredChar (frattini G)) :
    ∃! χ : TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup G),
      charInnerProd θ (restrictIrredChar (le_top : frattini G ≤ ⊤) χ) ≠ 0 := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite ↥(⊤ : Subgroup G)
  obtain ⟨χ, hind, hres⟩ := exists_irredChar_ind_and_res_of_nonabelian_prime_cube hcard hnonab θ hθ
  refine ⟨χ, (charInnerProd_restrict_eq_iff_of_eq_smul le_top
    (Nat.cast_ne_zero.mpr hp.out.ne_zero) hres θ).mpr rfl, fun χ' hχ' => ?_⟩
  have hGunit : IsUnit (Nat.card G : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let η : TauCeti.ClassFunction ℂ G :=
    TauCeti.ClassFunction.comap Subgroup.topEquiv.symm.toMonoidHom (irredCharToClassFun χ')
  have hcomap_res : TauCeti.ClassFunction.comap (frattini G).subtype η =
      restrictIrredChar (le_top : frattini G ≤ ⊤) χ' := by
    ext z; rw [TauCeti.ClassFunction.comap_apply, TauCeti.ClassFunction.comap_apply,
      irredCharToClassFun_apply, restrictIrredChar_apply]; rfl
  have hpair : TauCeti.ClassFunction.characterPairing
      (Subgroup.indClassFunction (frattini G) (irredCharToClassFun θ)) η =
      charInnerProd θ (restrictIrredChar (le_top : frattini G ≤ ⊤) χ') := by
    let _ := Fintype.ofFinite ↥(frattini G)
    rw [TauCeti.characterPairing_ind hGunit (irredCharToClassFun θ) η, hcomap_res]
    convert (charInnerProd_eq_characterPairing θ (restrictIrredChar le_top χ')).symm
  rw [hind, LinearMap.map_smul₂, smul_eq_mul] at hpair
  have hpair_top : TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.comap Subgroup.topEquiv.symm.toMonoidHom (irredCharToClassFun χ)) η =
      charInnerProd χ (irredCharToClassFun χ') := by
    rw [TauCeti.ClassFunction.characterPairing_apply, charInnerProd_apply,
      Nat.card_congr Subgroup.topEquiv.toEquiv]
    congr 1
    refine Fintype.sum_equiv Subgroup.topEquiv.symm.toEquiv _ _ fun g => ?_
    dsimp only [η]
    rw [TauCeti.ClassFunction.comap_apply, TauCeti.ClassFunction.comap_apply,
      irredCharToClassFun_apply, irredCharToClassFun_apply, irredCharToClassFun_apply]
    have h1 : Subgroup.topEquiv.symm.toMonoidHom g = Subgroup.topEquiv.symm.toEquiv g := rfl
    have h2 : Subgroup.topEquiv.symm.toMonoidHom g⁻¹ = (Subgroup.topEquiv.symm.toEquiv g)⁻¹ :=
      map_inv Subgroup.topEquiv.symm g
    rw [h1, h2]
  rw [hpair_top] at hpair
  have hinner_ne : charInnerProd χ (irredCharToClassFun χ') ≠ 0 :=
    fun h0 => hχ' (by rw [← hpair, h0, mul_zero])
  rw [charInnerProd_irred_eq_ite] at hinner_ne
  by_contra hne
  have hne' : χ ≠ χ' := fun h => hne h.symm
  simp [hne'] at hinner_ne

end NonabelianPrimeCube

/-! ### 4. Groups of Order $p^3$ with Frattini Subgroup of Order $p$ -/

section FrattiniPrime

private theorem card_piZero_gamma_p1_connected_fiber_abelian {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] [IsMulCommutative G] (hcard : Nat.card G = p ^ 3)
    (hfrat : Nat.card ↥(frattini G) = p)
    (hNcomm : ∀ z ∈ frattini G, ∀ g ∈ (⊤ : Subgroup G), Commute z g)
    (topG : S_pe G p 1) (htopG : topG.1 = ⊤)
    (χ₁ χ₂ : TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup G))
    (hθeq : centralConstituent (le_top : frattini G ≤ ⊤) hNcomm χ₁ =
      centralConstituent (le_top : frattini G ≤ ⊤) hNcomm χ₂) :
    posetCompRel (Gamma_pe G p 1)
      ⟨topG, transportIrredChar (MulEquiv.subgroupCongr htopG.symm) χ₁⟩
      ⟨topG, transportIrredChar (MulEquiv.subgroupCongr htopG.symm) χ₂⟩ := by
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  let N : Subgroup G := frattini G; let Ω : Subgroup G := (⊤ : Subgroup G).ohm p 1
  have hN_agemo : N = (⊤ : Subgroup G).agemo p 1 := hG.frattini_eq_top_agemo_one
  have hΩcard : Nat.card ↥Ω = p ^ 2 := by
    have hmul := Subgroup.natCard_top_ohm_mul_natCard_top_agemo (G := G) p 1
    rw [← hN_agemo, hfrat, hcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos (by linarith [show p ^ 3 = p ^ 2 * p by ring])
  have ha_ex : ∃ a : G, a ∉ Ω := by
    by_contra hall; push Not at hall
    have hΩtop : Ω = ⊤ := by ext g; exact ⟨fun _ => trivial, fun _ => hall g⟩
    have h1 : p ^ 2 = p ^ 3 := by
      rw [← hΩcard, hΩtop, Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]
    exact (Nat.pow_lt_pow_right hp.out.one_lt (by decide : 2 < 3)).ne h1
  obtain ⟨a, haΩ⟩ := ha_ex
  have hap_ne : a ^ p ≠ 1 := fun h1 =>
    haΩ (by rw [Subgroup.mem_top_ohm_iff_pow_eq_one, pow_one]; exact h1)
  have ha_ord : orderOf a = p ^ 2 := by
    obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow hp.out).mp (hcard ▸ orderOf_dvd_natCard a)
    have hk_ne0 : k ≠ 0 := fun h0 =>
      hap_ne (by rw [h0, pow_zero] at hk; rw [orderOf_eq_one_iff.mp hk, one_pow])
    have hk_ne1 : k ≠ 1 := fun h1 =>
      hap_ne (by rw [h1, pow_one] at hk; exact hk ▸ pow_orderOf_eq_one a)
    have hk_ne3 : k ≠ 3 := fun h3 => by
      rw [h3] at hk
      have htop_a : Subgroup.zpowers a = ⊤ :=
        subgroup_eq_top_of_natCard_eq (by rw [Nat.card_zpowers, hk, hcard])
      have hcyc : IsCyclic G := ⟨a, fun g => by
        have hg : g ∈ Subgroup.zpowers a := htop_a.symm ▸ trivial
        exact Subgroup.mem_zpowers_iff.mp hg⟩
      have : Nontrivial G := by
        rw [← Finite.one_lt_card_iff_nontrivial, hcard]
        exact one_lt_pow₀ hp.out.one_lt (by decide)
      have hmul := (frattini G).index_mul_card
      rw [hG.isCyclic_iff_index_frattini_eq_prime.mp hcyc, hfrat, hcard] at hmul
      have hlt : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.out.one_lt (by decide)
      rw [sq] at hlt; omega
    have hk2 : k = 2 := by omega
    rw [hk, hk2]
  let A : Subgroup G := Subgroup.zpowers a
  have hAcard : Nat.card ↥A = p ^ 2 := by rw [Nat.card_zpowers, ha_ord]
  have hNA : N ≤ A := by
    have hap_memN : a ^ p ∈ N := by
      rw [hN_agemo, ← Subgroup.range_powEndHom (G := G) p 1]
      exact ⟨a, by rw [Subgroup.powEndHom_apply, pow_one]⟩
    have hzp_ne : Subgroup.zpowers (a ^ p) ≠ ⊥ := fun hbot =>
      hap_ne (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers (a ^ p)))
    rcases subgroup_eq_bot_or_self_of_prime_card hfrat (Subgroup.zpowers_le.mpr hap_memN) with
      hbot | hself
    · exact (hzp_ne hbot).elim
    · rw [show N = frattini G from rfl, ← hself]
      exact Subgroup.zpowers_le.mpr (A.pow_mem (Subgroup.mem_zpowers a) p)
  have hb_ex : ∃ b ∈ Ω, b ∉ N := by
    by_contra hall; push Not at hall
    have hcard_le := Subgroup.card_le_of_le (hall : Ω ≤ N)
    rw [hΩcard, hfrat] at hcard_le
    have hlt : p < p ^ 2 := by simpa using Nat.pow_lt_pow_right hp.out.one_lt (by decide : 1 < 2)
    omega
  obtain ⟨b, hbΩ, hbN⟩ := hb_ex
  have hbp : b ^ p = 1 := by simpa only [pow_one] using Subgroup.mem_top_ohm_iff_pow_eq_one.mp hbΩ
  have hb_ord : orderOf b = p := orderOf_eq_prime hbp fun h1 => hbN (h1 ▸ N.one_mem)
  let B : Subgroup G := Subgroup.zpowers b
  have hBcard : Nat.card ↥B = p := by rw [Nat.card_zpowers, hb_ord]
  have hAB_disj : A ⊓ B = ⊥ := by
    rcases subgroup_eq_bot_or_self_of_prime_card hBcard inf_le_right with hbot | hself
    · exact hbot
    · exfalso
      have hBA : B ≤ A := inf_eq_right.mp hself
      have hAcyc : IsCyclic A := isCyclic_iff_exists_zpowers_eq_top.mpr
        ⟨⟨a, Subgroup.mem_zpowers a⟩, by
          ext ⟨x, hx⟩; simp only [Subgroup.mem_top, iff_true]
          obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
          exact Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩⟩
      have h1 : B.subgroupOf A = N.subgroupOf A := IsCyclic.subgroup_eq_iff_card_eq.mpr (by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBA).toEquiv,
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNA).toEquiv, hBcard, hfrat])
      have hBeqN : B = N := by
        rw [← Subgroup.map_subgroupOf_eq_of_le hBA, h1, Subgroup.map_subgroupOf_eq_of_le hNA]
      exact hbN (hBeqN ▸ Subgroup.mem_zpowers b)
  have hNB_disj : N ⊓ B = ⊥ := le_bot_iff.mp (hAB_disj ▸ inf_le_inf_right B hNA)
  have hAB_comm : ∀ x ∈ A, ∀ y ∈ B, Commute x y := fun x _ y _ =>
    (‹IsMulCommutative G›).is_comm.comm x y
  have hNB_comm : ∀ x ∈ N, ∀ y ∈ B, Commute x y := fun x _ y _ =>
    (‹IsMulCommutative G›).is_comm.comm x y
  let eAB := internalProdMulEquiv hAB_disj hAB_comm
  let eNB := internalProdMulEquiv hNB_disj hNB_comm
  have hAB_top : A ⊔ B = ⊤ := subgroup_eq_top_of_natCard_eq (by
    rw [← Nat.card_congr eAB.toEquiv, Nat.card_prod, hAcard, hBcard, hcard]; ring)
  have hNB_card : Nat.card ↥(N ⊔ B) = p ^ 2 := by
    rw [← Nat.card_congr eNB.toEquiv, Nat.card_prod, hfrat, hBcard, sq]
  let AElem : S_pe G p 1 := ⟨A, IsPGroup.of_card hAcard, by
    rw [hAcard]; exact Nat.pow_lt_pow_right hp.out.one_lt (by decide)⟩
  let NBElem : S_pe G p 1 := ⟨N ⊔ B, IsPGroup.of_card hNB_card, by
    rw [hNB_card]; exact Nat.pow_lt_pow_right hp.out.one_lt (by decide)⟩
  let θ := centralConstituent (le_top : N ≤ ⊤) hNcomm χ₁
  let ν := internalProdIrredChar hNB_disj hNB_comm θ (trivialIrredChar B)
  have hconnect : ∀ χ : TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup G),
      centralConstituent (le_top : N ≤ ⊤) hNcomm χ = θ →
      posetCompRel (Gamma_pe G p 1)
        ⟨topG, transportIrredChar (MulEquiv.subgroupCongr htopG.symm) χ⟩ ⟨NBElem, ν⟩ := by
    intro χ hχθ
    let ψ := restrictLinearIrredChar (le_top : A ≤ ⊤) χ
    let μ := transportIrredChar (MulEquiv.subgroupCongr hAB_top)
      (internalProdIrredChar hAB_disj hAB_comm ψ (trivialIrredChar B))
    have hχ_top : (⟨AElem, ψ⟩ : Gamma_pe G p 1) ≤
        ⟨topG, transportIrredChar (MulEquiv.subgroupCongr htopG.symm) χ⟩ := by
      have hle : A ≤ topG.1 := htopG.symm ▸ le_top
      refine ⟨hle, (charInnerProd_restrictLinearIrredChar_ne_zero_iff hle ψ _).mpr ?_⟩
      apply Subtype.ext; ext x
      rw [restrictLinearIrredChar_apply, restrictLinearIrredChar_apply]
      dsimp only; rw [transportIrredChar_apply]; rfl
    have hμ_A : (⟨AElem, ψ⟩ : Gamma_pe G p 1) ≤
        ⟨topG, transportIrredChar (MulEquiv.subgroupCongr htopG.symm) μ⟩ := by
      have hle : A ≤ topG.1 := htopG.symm ▸ le_top
      refine ⟨hle, (charInnerProd_restrictLinearIrredChar_ne_zero_iff hle ψ _).mpr ?_⟩
      apply Subtype.ext; ext x
      rw [restrictLinearIrredChar_apply]; dsimp only
      rw [restrictLinearIrredChar_apply, transportIrredChar_apply]; dsimp only [μ]
      rw [transportIrredChar_apply]
      have hx : ((MulEquiv.subgroupCongr hAB_top).symm
          ((MulEquiv.subgroupCongr htopG.symm).symm ⟨x.1, hle x.2⟩)) =
          ⟨x.1 * (1 : B).1, Subgroup.mul_mem_sup x.2 (1 : B).2⟩ := Subtype.ext (mul_one x.1).symm
      rw [hx, internalProdIrredChar_apply_mul, trivialIrredChar_apply, mul_one]
      dsimp only [ψ]; rw [restrictLinearIrredChar_apply]
    have hμ_NB : (⟨NBElem, ν⟩ : Gamma_pe G p 1) ≤
        ⟨topG, transportIrredChar (MulEquiv.subgroupCongr htopG.symm) μ⟩ := by
      have hle : N ⊔ B ≤ topG.1 := htopG.symm ▸ le_top
      refine ⟨hle, (charInnerProd_restrictLinearIrredChar_ne_zero_iff hle ν _).mpr ?_⟩
      apply Subtype.ext; ext x
      obtain ⟨⟨u, v⟩, huv⟩ := eNB.surjective x; rw [← huv]
      have hval : (eNB (u, v) : G) = u.1 * v.1 := internalProdMulEquiv_apply hNB_disj hNB_comm u v
      have h1 : ν.1 (eNB (u, v)) = θ.1 u := by
        rw [show eNB (u, v) = ⟨u.1 * v.1, Subgroup.mul_mem_sup u.2 v.2⟩ from Subtype.ext hval,
          internalProdIrredChar_apply_mul, trivialIrredChar_apply, mul_one]
      have h2 : (restrictLinearIrredChar hle
          (transportIrredChar (MulEquiv.subgroupCongr htopG.symm) μ)).1 (eNB (u, v)) =
          ψ.1 ⟨u.1, hNA u.2⟩ := by
        rw [restrictLinearIrredChar_apply, transportIrredChar_apply]; dsimp only [μ]
        rw [transportIrredChar_apply]
        have hsub : ((MulEquiv.subgroupCongr hAB_top).symm
            ((MulEquiv.subgroupCongr htopG.symm).symm ⟨(eNB (u, v) : G), hle (eNB (u, v)).2⟩)) =
            ⟨(⟨u.1, hNA u.2⟩ : A).1 * v.1, Subgroup.mul_mem_sup (hNA u.2) v.2⟩ := Subtype.ext hval
        rw [hsub, internalProdIrredChar_apply_mul, trivialIrredChar_apply, mul_one]
      rw [h1]; dsimp only; rw [h2]
      have hcent := (restrictIrredChar_eq_smul_centralConstituent (le_top : N ≤ ⊤) hNcomm χ).2.2
      rw [irredChar_one_eq_one_of_isMulCommutative χ, one_smul, hχθ] at hcent
      have hcu := congrArg (fun f : TauCeti.ClassFunction ℂ N => f.1 u) hcent
      rw [restrictIrredChar_apply, irredCharToClassFun_apply] at hcu
      dsimp only [ψ]; rw [restrictLinearIrredChar_apply, ← hcu]
    exact posetCompRel_trans (posetCompRel_symm (posetCompRel_of_le hχ_top))
      (posetCompRel_trans (posetCompRel_of_le hμ_A) (posetCompRel_symm (posetCompRel_of_le hμ_NB)))
  exact posetCompRel_trans (hconnect χ₁ rfl) (posetCompRel_symm (hconnect χ₂ hθeq.symm))

private theorem card_piZero_gamma_p1_connected_principal_nonabelian {G : Type*} [Group G]
    [Finite G] {p : ℕ} [hp : Fact p.Prime] (hcard : Nat.card G = p ^ 3)
    (hnonab : ¬ IsMulCommutative G)
    (hNcomm : ∀ z ∈ frattini G, ∀ g ∈ (⊤ : Subgroup G), Commute z g)
    (topG : S_pe G p 1) (htopG : topG.1 = ⊤)
    (χ : TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup G))
    (hθ : centralConstituent (le_top : frattini G ≤ ⊤) hNcomm χ =
      trivialIrredChar (frattini G)) :
    posetCompRel (Gamma_pe G p 1)
      ⟨topG, transportIrredChar (MulEquiv.subgroupCongr htopG.symm) χ⟩
      ⟨topG, transportIrredChar (MulEquiv.subgroupCongr htopG.symm) (trivialIrredChar ⊤)⟩ := by
  classical
  let _ := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  have hextra := (isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hcard).mpr
    hnonab
  obtain ⟨-, hΦC, hCZ, hZcard⟩ := isExtraspecialPGroup_iff.mp hextra
  have hΦcard : Nat.card ↥(frattini G) = p := (hΦC.trans hCZ) ▸ hZcard
  have : IsMulCommutative ↥(frattini G) :=
    ⟨⟨fun a b => Subtype.ext (hNcomm a.1 a.2 b.1 trivial).eq⟩⟩
  obtain ⟨hlin_card, hdeg_nonlin⟩ := nonabelian_prime_cube_linear_and_degrees hcard hnonab
  let χG : TauCeti.irreducibleCharacters ℂ G := transportIrredChar Subgroup.topEquiv χ
  obtain ⟨iχ, hiχ⟩ := TauCeti.exists_irreducibleCharacter_eq ℂ χG.2
  have hiχ_lin : iχ ∈ TauCeti.linearDegreeRows ℂ G := by
    by_contra hnotlin
    let nonlin := Finset.univ \ TauCeti.linearDegreeRows ℂ G
    have hnonlin_card : nonlin.card = p - 1 := by
      have hsum := TauCeti.sum_characterDegree_sq_eq_card ℂ (G := G)
      rw [hcard, ← Finset.sum_sdiff (Finset.subset_univ (TauCeti.linearDegreeRows ℂ G))] at hsum
      have hsum_lin : ∑ j ∈ TauCeti.linearDegreeRows ℂ G, TauCeti.characterDegree ℂ j ^ 2 =
          p ^ 2 := by
        rw [Finset.sum_congr rfl fun j hj => by
            rw [TauCeti.mem_linearDegreeRows_iff.mp hj, one_pow],
          Finset.sum_const, smul_eq_mul, mul_one, hlin_card]
      have hsum_nonlin : ∑ j ∈ nonlin, TauCeti.characterDegree ℂ j ^ 2 = nonlin.card * p ^ 2 := by
        rw [Finset.sum_congr rfl fun j hj => by rw [hdeg_nonlin j (Finset.mem_sdiff.mp hj).2],
          Finset.sum_const, smul_eq_mul]
      change (∑ x ∈ nonlin, TauCeti.characterDegree ℂ x ^ 2) +
          (∑ x ∈ TauCeti.linearDegreeRows ℂ G, TauCeti.characterDegree ℂ x ^ 2) = p ^ 3 at hsum
      rw [hsum_lin, hsum_nonlin] at hsum
      have hmul : (nonlin.card + 1) * p ^ 2 = p * p ^ 2 := by
        linarith [show p ^ 3 = p * p ^ 2 by ring]
      have hadd := Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos 2) hmul
      omega
    let nonTriv := {η : TauCeti.irreducibleCharacters ℂ (frattini G) //
      η ≠ trivialIrredChar (frattini G)}
    let _ := Fintype.ofFinite nonTriv
    let _ := Fintype.ofFinite (TauCeti.irreducibleCharacters ℂ (frattini G))
    have hnonTriv_card : Fintype.card nonTriv = p - 1 := by
      have hc := Fintype.card_subtype_compl (fun η : TauCeti.irreducibleCharacters ℂ (frattini G) =>
        η = trivialIrredChar (frattini G))
      change Fintype.card nonTriv = Fintype.card ↥(TauCeti.irreducibleCharacters ℂ (frattini G)) -
        Fintype.card {η : TauCeti.irreducibleCharacters ℂ (frattini G) //
          η = trivialIrredChar (frattini G)} at hc
      have hsub1 : Fintype.card {η : TauCeti.irreducibleCharacters ℂ (frattini G) //
          η = trivialIrredChar (frattini G)} = 1 := by
        have : Unique {η : TauCeti.irreducibleCharacters ℂ (frattini G) //
            η = trivialIrredChar (frattini G)} :=
          { default := ⟨trivialIrredChar (frattini G), rfl⟩
            uniq := fun x => Subtype.ext x.2 }
        exact Fintype.card_unique
      have hall : Fintype.card ↥(TauCeti.irreducibleCharacters ℂ (frattini G)) = p := by
        rw [← Nat.card_eq_fintype_card, card_irreducibleCharacters_of_isMulCommutative, hΦcard]
      rw [hc, hsub1, hall]
    let toChar (η : nonTriv) :=
      exists_irredChar_ind_and_res_of_nonabelian_prime_cube hcard hnonab η.1 η.2
    let toNonlin : nonTriv → {j : Fin (Nat.card (ConjClasses G)) // j ∈ nonlin} := fun η =>
      let j := (TauCeti.exists_irreducibleCharacter_eq ℂ
        (transportIrredChar Subgroup.topEquiv (toChar η).choose).2).choose
      ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjlin => by
        have hj_eq := (TauCeti.exists_irreducibleCharacter_eq ℂ
          (transportIrredChar Subgroup.topEquiv (toChar η).choose).2).choose_spec
        have h1 : (toChar η).choose.1 1 = 1 := by
          have hval := congrFun hj_eq 1
          rw [TauCeti.irreducibleCharacter_one, TauCeti.mem_linearDegreeRows_iff.mp hjlin,
            Nat.cast_one, transportIrredChar_apply, map_one] at hval
          exact hval.symm
        have hres1 := congrArg (fun f : TauCeti.ClassFunction ℂ (frattini G) => f.1 1)
          (toChar η).choose_spec.2
        rw [restrictIrredChar_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          irredCharToClassFun_apply, irredChar_one_eq_one_of_isMulCommutative η.1, mul_one] at hres1
        change (toChar η).choose.1 1 = (p : ℂ) at hres1
        rw [h1] at hres1
        exact hp.out.ne_one (Nat.cast_injective (R := ℂ) (by simpa using hres1.symm))⟩⟩
    have hinj : Function.Injective toNonlin := fun η₁ η₂ hjeq => by
      have hχ1_eq := (TauCeti.exists_irreducibleCharacter_eq ℂ
        (transportIrredChar Subgroup.topEquiv (toChar η₁).choose).2).choose_spec
      have hχ2_eq := (TauCeti.exists_irreducibleCharacter_eq ℂ
        (transportIrredChar Subgroup.topEquiv (toChar η₂).choose).2).choose_spec
      change TauCeti.irreducibleCharacter ℂ (toNonlin η₁).1 = _ at hχ1_eq
      change TauCeti.irreducibleCharacter ℂ (toNonlin η₂).1 = _ at hχ2_eq
      rw [congrArg Subtype.val hjeq] at hχ1_eq
      have hχeq : (toChar η₁).choose = (toChar η₂).choose := by
        apply Subtype.ext; ext ⟨g, _⟩
        have hg := congrFun (hχ1_eq.symm.trans hχ2_eq) g
        rw [transportIrredChar_apply, transportIrredChar_apply] at hg; exact hg
      have hsmul := (hχeq ▸ (toChar η₁).choose_spec.2).symm.trans (toChar η₂).choose_spec.2
      apply Subtype.ext; apply Subtype.ext; ext z
      have hz := congrArg (fun f : TauCeti.ClassFunction ℂ (frattini G) => f.1 z) hsmul
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, irredCharToClassFun_apply] at hz
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) hz
    obtain ⟨η, hη⟩ := ((Fintype.bijective_iff_injective_and_card toNonlin).mpr
      ⟨hinj, by rw [hnonTriv_card, Fintype.card_coe, hnonlin_card]⟩).surjective
      ⟨iχ, Finset.mem_sdiff.mpr ⟨Finset.mem_univ iχ, hnotlin⟩⟩
    have hj_eq := (TauCeti.exists_irreducibleCharacter_eq ℂ
      (transportIrredChar Subgroup.topEquiv (toChar η).choose).2).choose_spec
    change TauCeti.irreducibleCharacter ℂ (toNonlin η).1 = _ at hj_eq
    rw [congrArg Subtype.val hη] at hj_eq
    have hχeq : χ = (toChar η).choose := by
      apply Subtype.ext; ext ⟨g, _⟩
      have hg := congrFun (hiχ.symm.trans hj_eq) g
      rw [transportIrredChar_apply, transportIrredChar_apply] at hg; exact hg
    have hresη := (toChar η).choose_spec.2; rw [← hχeq] at hresη
    exact η.2 (((centralConstituent_eq_iff le_top hNcomm χ η.1).mpr
      ((charInnerProd_restrict_eq_iff_of_eq_smul le_top (Nat.cast_ne_zero.mpr hp.out.ne_zero)
        hresη η.1).mpr rfl)).trans hθ)
  by_cases htriv : χ = trivialIrredChar ⊤
  · subst htriv; exact posetCompRel_refl _
  · let linHom : G →* ℂˣ := (TauCeti.linearCharEquivLinearDegreeRows ℂ G).symm ⟨iχ, hiχ_lin⟩
    have hlin_val : ∀ g : G, (linHom g : ℂ) = χ.1 ⟨g, trivial⟩ := fun g => by
      have h2 := (TauCeti.coe_linearCharEquivLinearDegreeRows_symm_apply (k := ℂ) (G := G)
        ⟨iχ, hiχ_lin⟩ g).trans (congrFun hiχ g)
      dsimp only [χG] at h2; rw [transportIrredChar_apply] at h2; exact h2
    let M : Subgroup G := linHom.ker
    have hM_ne_top : M ≠ ⊤ := fun htop => by
      apply htriv; apply Subtype.ext; ext ⟨g, _⟩
      have hg : g ∈ M := htop.symm ▸ trivial
      rw [trivialIrredChar_apply, ← hlin_val g, MonoidHom.mem_ker.mp hg, Units.val_one]
    have hΦM : frattini G ≤ M := fun g hg => by
      have h1 : TauCeti.irreducibleCharacter ℂ iχ g = 1 :=
        (@TauCeti.mem_commutator_iff_forall_linearDegreeRows G _ _ g).mp (hΦC ▸ hg) iχ hiχ_lin
      have h2 : (linHom g : ℂ) = 1 :=
        (TauCeti.coe_linearCharEquivLinearDegreeRows_symm_apply (k := ℂ) (G := G)
          ⟨iχ, hiχ_lin⟩ g).trans h1
      exact MonoidHom.mem_ker.mpr (Units.ext h2)
    have hrange_le : linHom.range ≤ rootsOfUnity p ℂ := by
      rintro u ⟨g, rfl⟩; rw [mem_rootsOfUnity, ← map_pow]
      have hq : (g : G ⧸ frattini G) ^ p = 1 := hG.mk_quotient_frattini_pow_eq_one g
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
      exact MonoidHom.mem_ker.mp (hΦM hq)
    have hMidx_le : M.index ≤ p := by
      rw [Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange linHom).toEquiv]
      exact (Subgroup.card_le_of_le hrange_le).trans (card_rootsOfUnity ℂ p)
    have hMidx_gt : 1 < M.index := by
      have := Subgroup.index_pos (H := M)
      have hne1 : M.index ≠ 1 := fun h1 => hM_ne_top (Subgroup.index_eq_one.mp h1)
      omega
    have hMidx : M.index = p := by
      obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).mp (hcard ▸ Subgroup.index_dvd_card M)
      have h0 : k ≠ 0 := fun h => by rw [h, pow_zero] at hk; omega
      have hle1 : k ≤ 1 := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp
        (by rw [pow_one, ← hk]; exact hMidx_le)
      rw [hk, show k = 1 by omega, pow_one]
    have hMcard : Nat.card ↥M = p ^ 2 := by
      have hmul := M.index_mul_card; rw [hMidx, hcard] at hmul
      exact Nat.eq_of_mul_eq_mul_left hp.out.pos (by linarith [show p ^ 3 = p * p ^ 2 by ring])
    let MElem : S_pe G p 1 := ⟨M, IsPGroup.of_card hMcard, by
      rw [hMcard]; exact Nat.pow_lt_pow_right hp.out.one_lt (by decide)⟩
    have hM_le_top : M ≤ topG.1 := htopG.symm ▸ le_top
    have hle1 : (⟨MElem, trivialIrredChar M⟩ : Gamma_pe G p 1) ≤
        ⟨topG, transportIrredChar (MulEquiv.subgroupCongr htopG.symm) χ⟩ := ⟨hM_le_top, by
      have hres : restrictIrredChar hM_le_top
          (transportIrredChar (MulEquiv.subgroupCongr htopG.symm) χ) =
          (1 : ℂ) • irredCharToClassFun (trivialIrredChar M) := by
        ext m
        rw [restrictIrredChar_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, one_mul,
          irredCharToClassFun_apply, trivialIrredChar_apply, transportIrredChar_apply]
        have hm1 : (⟨m.1, trivial⟩ : (⊤ : Subgroup G)) =
            (MulEquiv.subgroupCongr htopG.symm).symm ⟨m.1, hM_le_top m.2⟩ := Subtype.ext rfl
        rw [← hm1, ← hlin_val m.1, MonoidHom.mem_ker.mp m.2, Units.val_one]
      exact (charInnerProd_restrict_eq_iff_of_eq_smul hM_le_top one_ne_zero hres _).mpr rfl⟩
    have hle2 : (⟨MElem, trivialIrredChar M⟩ : Gamma_pe G p 1) ≤
        ⟨topG, transportIrredChar (MulEquiv.subgroupCongr htopG.symm) (trivialIrredChar ⊤)⟩ :=
      ⟨hM_le_top, (charInnerProd_restrict_eq_iff_of_eq_smul hM_le_top one_ne_zero
        (by ext m; simp) _).mpr rfl⟩
    exact posetCompRel_trans (posetCompRel_symm (posetCompRel_of_le hle1)) (posetCompRel_of_le hle2)

/-- If `G` is a group of order `p ^ 3` whose Frattini subgroup has order `p`, then `Γ_{p,1}(G)`
has exactly `p` connected components. -/
theorem card_piZero_gamma_p1_of_card_frattini_eq_prime {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] (hcard : Nat.card G = p ^ 3)
    (hfrat : Nat.card ↥(frattini G) = p) :
    Nat.card (PosetPiZero (Gamma_pe G p 1)) = p := by
  classical
  have hG : IsPGroup p G := IsPGroup.of_card hcard
  let N : Subgroup G := frattini G
  have hNpow : Nat.card ↥N = p ^ 1 := by simpa [pow_one] using hfrat
  have hNp : IsPGroup p N := IsPGroup.of_card hNpow
  have hNne : N ≠ ⊥ := fun hbot => hp.out.ne_one
    (by have h1 : Nat.card ↥N = 1 := by rw [hbot]; exact Nat.card_unique
        exact hfrat ▸ h1)
  have hNcent : N ≤ Subgroup.center G := by
    have hne := pGroup_inf_center_ne_bot_of_normal hcard hNne
    rcases subgroup_eq_bot_or_self_of_prime_card hfrat inf_le_left with hbot | hself
    · exact (hne hbot).elim
    · exact inf_eq_left.mp hself
  have hNcomm : ∀ z ∈ N, ∀ g ∈ (⊤ : Subgroup G), Commute z g := fun z hz g _ =>
    (Subgroup.mem_center_iff.mp (hNcent hz) g).symm
  have : IsMulCommutative ↥N := ⟨⟨fun a b => Subtype.ext (hNcomm a.1 a.2 b.1 trivial).eq⟩⟩
  have hNle : ∀ K : S_pe G p 1, N ≤ K.1 := fun K => by
    obtain ⟨m, hmle, hm⟩ := (Nat.dvd_prime_pow hp.out).mp
      (hcard ▸ Subgroup.card_subgroup_dvd_card K.1)
    have hm2 : 2 ≤ m := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp
      (hm ▸ (prime_pow_lt_card_iff_dvd K.2.1).mp K.2.2)
    by_cases hm3 : m = 3
    · have hKtop : K.1 = ⊤ := subgroup_eq_top_of_natCard_eq (by rw [hm, hm3, hcard])
      rw [hKtop]; exact le_top
    · exact frattini_le_coatom
        (isCoatom_of_natCard_eq_prime_pow hcard (by rw [hm, show m = 2 by omega]))
  have htopN_all : ∀ u : S_p N p, u.1 = ⊤ := fun u => by
    have hge : p ≤ Nat.card ↥u.1 := by
      simpa using Nat.le_of_dvd Nat.card_pos ((prime_pow_lt_card_iff_dvd u.2.1).mp u.2.2)
    have hle : Nat.card ↥u.1 ≤ Nat.card ↥N :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card u.1)
    rw [hfrat] at hle
    exact subgroup_eq_top_of_natCard_eq (by rw [hfrat]; omega)
  let topN : S_p N p := ⟨⊤, IsPGroup.iff_card.mpr
    ⟨1, by rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hfrat, pow_one]⟩, by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hfrat, pow_zero]; exact hp.out.one_lt⟩
  let topG : S_pe G p 1 := ⟨⊤, IsPGroup.iff_card.mpr
    ⟨3, by rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]⟩, by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]
    exact Nat.pow_lt_pow_right hp.out.one_lt (by decide)⟩
  let f : Gamma_pe G p 1 → Gamma_p N p := fun x =>
    ⟨topN, transportIrredChar Subgroup.topEquiv.symm
      (centralConstituent (hNle x.subgroup) (fun z hz k _ => hNcomm z hz k trivial) x.char)⟩
  have hf_mono : Monotone f := fun x y ⟨hle, hne⟩ => by
    have hcc := centralConstituent_restrict_eq (hNle x.subgroup) hle
      (fun z hz k _ => hNcomm z hz k trivial) hne
    have heq : f x = f y := Gamma_pe.ext rfl fun a b hab => by
      have hab' : a = b := Subtype.ext hab; subst hab'; dsimp only [f]
      rw [transportIrredChar_apply, transportIrredChar_apply, hcc]
    rw [heq]
  have hf_surj : Function.Surjective f := fun y => by
    have hy_top := htopN_all y.subgroup
    let θ := transportIrredChar ((MulEquiv.subgroupCongr hy_top).trans Subgroup.topEquiv) y.char
    obtain ⟨χ, hχθ⟩ := exists_le_irredChar (le_top : N ≤ ⊤) θ
    refine ⟨⟨topG, χ⟩, Gamma_pe.ext (Subtype.ext hy_top.symm) fun a b hab => ?_⟩
    dsimp only [f]
    rw [transportIrredChar_apply, ← (centralConstituent_eq_iff le_top hNcomm χ θ).mpr hχθ]
    dsimp only [θ]; rw [transportIrredChar_apply]; exact congrArg y.char.1 (Subtype.ext hab)
  have hdiscN : ∀ a b : Gamma_p N p, a ≤ b → a = b := fun a b hab => by
    have hsub : a.subgroup = b.subgroup :=
      Subtype.ext ((htopN_all a.subgroup).trans (htopN_all b.subgroup).symm)
    rcases a with ⟨Ha, φ⟩; rcases b with ⟨Hb, ψ⟩; dsimp only at hsub; subst hsub
    rcases hab with ⟨hle, hne⟩
    have hres : restrictIrredChar hle ψ = irredCharToClassFun ψ := by
      ext x; rw [restrictIrredChar_apply, irredCharToClassFun_apply]
    rw [hres, charInnerProd_irred_eq_ite] at hne
    by_cases h : φ = ψ
    · subst h; rfl
    · simp [h] at hne
  have hNpi : Nat.card (PosetPiZero (Gamma_p N p)) = p := by
    simpa [pow_one] using card_piZero_gamma_pe_of_card_eq_prime_pow_succ (e := 0) hNp hNpow
  have : Finite (PosetPiZero (Gamma_p N p)) := Quotient.finite _
  let _ := Fintype.ofFinite (PosetPiZero (Gamma_p N p))
  rw [piZero_card_eq_sum_fiber hf_mono]
  have hfiber_one : ∀ C : PosetPiZero (Gamma_p N p),
      Nat.card (PosetPiZero {x : Gamma_pe G p 1 //
        (⟦f x⟧ : PosetPiZero (Gamma_p N p)) = C}) = 1 := fun C => by
    rw [← posetConnected_def, posetConnected_iff]
    constructor
    · obtain ⟨y, rfl⟩ := Quotient.exists_rep C
      obtain ⟨x, rfl⟩ := hf_surj y; exact ⟨⟨x, rfl⟩⟩
    · intro a b
      rw [posetCompRel_fiber_iff hf_mono C a b]
      have hfab : f a.1 = f b.1 := posetCompRel_ind hdiscN (fun _ => rfl) (fun _ _ ih => ih.symm)
        (fun _ _ _ ih1 ih2 => ih1.trans ih2) (posetCompRel_iff_quotient_eq.mpr (a.2.trans b.2.symm))
      obtain ⟨χ₁, hχ₁⟩ := exists_le_irredChar (le_top : a.1.subgroup.1 ≤ ⊤) a.1.char
      obtain ⟨χ₂, hχ₂⟩ := exists_le_irredChar (le_top : b.1.subgroup.1 ≤ ⊤) b.1.char
      have hθeq : centralConstituent (le_top : N ≤ ⊤) hNcomm χ₁ =
          centralConstituent (le_top : N ≤ ⊤) hNcomm χ₂ := by
        rw [← centralConstituent_restrict_eq (hNle a.1.subgroup) le_top hNcomm hχ₁,
          ← centralConstituent_restrict_eq (hNle b.1.subgroup) le_top hNcomm hχ₂]
        have hchar : (f a.1).char = (f b.1).char := by dsimp only [f] at hfab ⊢; injection hfab
        apply Subtype.ext; ext z
        have h := congrArg (fun c : TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup N) =>
          c.1 (Subgroup.topEquiv.symm z)) hchar
        dsimp only [f] at h; rw [transportIrredChar_apply, transportIrredChar_apply] at h; exact h
      have htop_conn : posetCompRel (Gamma_pe G p 1) ⟨topG, χ₁⟩ ⟨topG, χ₂⟩ := by
        have htr : ∀ χ : TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup G),
            transportIrredChar (MulEquiv.subgroupCongr (rfl : (⊤ : Subgroup G) = topG.1)) χ = χ :=
          fun χ => Subtype.ext (by ext g; rw [transportIrredChar_apply]; rfl)
        by_cases hab : IsMulCommutative G
        · simpa [htr] using card_piZero_gamma_p1_connected_fiber_abelian hcard hfrat hNcomm
            topG rfl χ₁ χ₂ hθeq
        · by_cases hθ : centralConstituent (le_top : N ≤ ⊤) hNcomm χ₁ = trivialIrredChar N
          · have h1 := card_piZero_gamma_p1_connected_principal_nonabelian hcard hab hNcomm
              topG rfl χ₁ hθ
            have h2 := card_piZero_gamma_p1_connected_principal_nonabelian hcard hab hNcomm
              topG rfl χ₂ (hθeq.symm.trans hθ)
            simpa [htr] using posetCompRel_trans h1 (posetCompRel_symm h2)
          · obtain ⟨χ₀, -, huniq⟩ := existsUnique_irredChar_over_nonprincipal_frattini hcard hab
              (centralConstituent (le_top : N ≤ ⊤) hNcomm χ₁) hθ
            rw [huniq χ₁ (centralConstituent_spec le_top hNcomm χ₁),
              huniq χ₂ (hθeq ▸ centralConstituent_spec le_top hNcomm χ₂)]
            exact posetCompRel_refl _
      exact posetCompRel_trans (posetCompRel_of_le ⟨le_top, hχ₁⟩)
        (posetCompRel_trans htop_conn (posetCompRel_symm (posetCompRel_of_le ⟨le_top, hχ₂⟩)))
  simp only [hfiber_one, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, hNpi]

end FrattiniPrime

/-! ### 5. Semidirect Products of Two Subgroups of Order $p^2$ -/

section SemidirectPrimeSq

/-- If `G = H ⋊ K` is a semidirect product of a normal subgroup `H` and complement `K` both of
order `p ^ 2`, then `Γ_{p,1}(G)` is connected. -/
theorem posetConnected_gamma_p1_of_semidirect_prime_sq {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] {H K : Subgroup G} [hH : H.Normal] (hHK : H.IsComplement' K)
    (hHcard : Nat.card ↥H = p ^ 2) (hKcard : Nat.card ↥K = p ^ 2) :
    PosetConnected (Gamma_pe G p 1) := by
  have hGcard : Nat.card G = p ^ 4 := by
    have hmul : Nat.card ↥H * Nat.card ↥K = Nat.card G :=
      (Subgroup.isComplement'_def.mp hHK).card_mul_card
    rw [← hmul, hHcard, hKcard]; ring
  let HElem : S_pe G p 1 := ⟨H, IsPGroup.of_card hHcard, by
    rw [hHcard]; exact Nat.pow_lt_pow_right hp.out.one_lt (by decide)⟩
  let KElem : S_pe G p 1 := ⟨K, IsPGroup.of_card hKcard, by
    rw [hKcard]; exact Nat.pow_lt_pow_right hp.out.one_lt (by decide)⟩
  let topElem : S_pe G p 1 := ⟨⊤, IsPGroup.iff_card.mpr
    ⟨4, by rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hGcard]⟩, by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hGcard]
    exact Nat.pow_lt_pow_right hp.out.one_lt (by decide)⟩
  have htriv_le : ∀ T : S_pe G p 1,
      (⟨T, trivialIrredChar T.1⟩ : Gamma_pe G p 1) ≤ ⟨topElem, trivialIrredChar ⊤⟩ := fun T =>
    ⟨le_top, (charInnerProd_restrict_eq_iff_of_eq_smul le_top one_ne_zero
      (by ext t; simp) _).mpr rfl⟩
  have hK_conn : ∀ φ : TauCeti.irreducibleCharacters ℂ K,
      posetCompRel (Gamma_pe G p 1) ⟨KElem, trivialIrredChar K⟩ ⟨KElem, φ⟩ := fun φ => by
    let φBar := transportIrredChar Subgroup.topEquiv.symm (semidirectLiftIrredChar hH hHK φ)
    exact posetCompRel_trans (posetCompRel_of_le (htriv_le KElem))
      (posetCompRel_trans (posetCompRel_symm (posetCompRel_of_le (htriv_le HElem)))
        (posetCompRel_trans
          (posetCompRel_of_le (⟨le_top, semidirectLiftIrredChar_restrict_left hH hHK φ⟩ :
            (⟨HElem, trivialIrredChar H⟩ : Gamma_pe G p 1) ≤ ⟨topElem, φBar⟩))
          (posetCompRel_symm (posetCompRel_of_le
            (⟨le_top, semidirectLiftIrredChar_restrict_right hH hHK φ⟩ :
              (⟨KElem, φ⟩ : Gamma_pe G p 1) ≤ ⟨topElem, φBar⟩)))))
  have hall_conn : ∀ x : Gamma_pe G p 1,
      posetCompRel (Gamma_pe G p 1) x ⟨KElem, trivialIrredChar K⟩ := fun x => by
    obtain ⟨χ, hχ⟩ := exists_le_irredChar (le_top : x.subgroup.1 ≤ ⊤) x.char
    obtain ⟨φ, hφ⟩ := exists_irredChar_le (le_top : K ≤ ⊤) χ
    exact posetCompRel_trans (posetCompRel_of_le (⟨le_top, hχ⟩ : x ≤ ⟨topElem, χ⟩))
      (posetCompRel_trans (posetCompRel_symm (posetCompRel_of_le
        (⟨le_top, hφ⟩ : (⟨KElem, φ⟩ : Gamma_pe G p 1) ≤ ⟨topElem, χ⟩)))
        (posetCompRel_symm (hK_conn φ)))
  rw [posetConnected_iff]
  exact ⟨⟨⟨KElem, trivialIrredChar K⟩⟩, fun x y =>
    posetCompRel_trans (hall_conn x) (posetCompRel_symm (hall_conn y))⟩

end SemidirectPrimeSq

end Papers.arxiv_2512_22410
