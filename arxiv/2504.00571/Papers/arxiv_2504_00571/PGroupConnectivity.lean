module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ramesh Prasad Panda, "On finite groups whose power graphs satisfy certain connectivity
conditions", arXiv:2504.00571 (v1), https://arxiv.org/abs/2504.00571v1. Original paper copyright
(c) 2025 Ramesh Prasad Panda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See Papers/arxiv_2504_00571/README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CyclicConnectivity
public import PaperLib.Combinatorics.SimpleGraph.VertexCutset
public import PaperLib.GroupTheory.PowerGraph.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
import PaperLib.GroupTheory.FiniteSimpleGroup.ZStarQuaternion
import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

/-!
# Cyclic Separability and Connectivity of Power Graphs of Finite $p$-Groups

This module formalizes the finite $p$-group power-graph characterizations recalled in Section 2
(`thm_p_group` and `mainthm2`) of Ramesh Prasad Panda, *On finite groups whose power graphs
satisfy certain connectivity conditions* (`arXiv:2504.00571v1`), entirely under standard Lean
axioms:

1. **Unique subgroup of prime order in odd $p$-groups**: proves
   `isCyclic_of_isPGroup_odd_of_unique_order_prime`, showing that a finite $p$-group for an odd
   prime $p$ having a unique subgroup of order $p$ is cyclic.
2. **Cyclic separability of $\mathcal{P}(G)$ for finite $p$-groups**: proves
   `isCyclicallySeparable_powerGraph_iff_of_isPGroup`, characterizing when the power graph of a
   finite $p$-group $G$ is cyclically separable according to $p > 3$, $p = 3$, and $p = 2$.
3. **Equality $\kappa(\mathcal{P}(G)) = c\kappa(\mathcal{P}(G))$ for finite $p$-groups**: proves
   `vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_iff_of_isPGroup`, characterizing
   when vertex connectivity equals cyclic vertex connectivity for power graphs of finite
   $p$-groups.
4. **Sharpness and non-vacuity witnesses**: verifies concrete instances on
   $C_5 \times C_5$, $C_4 \times C_4$, and $Q_8$.

## Main declarations

- `isCyclic_of_isPGroup_odd_of_unique_order_prime`
- `isCyclicallySeparable_powerGraph_iff_of_isPGroup`
- `vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_iff_of_isPGroup`
- `isCyclicallySeparable_powerGraph_zmodFive_prod`
- `vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_zmodFive_prod`
- `isCyclicallySeparable_powerGraph_zmodFour_prod`
- `vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_zmodFour_prod`
- `not_isCyclicallySeparable_powerGraph_quaternionGroup_two`
- `vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_quaternionGroup_two`

## Source correspondence

Section 2 (`arXiv:2504.00571v1`, `main.tex` lines 146–161):
- Theorem 2.2 (`\label{thm_p_group}`, lines 146–153):
  `isCyclicallySeparable_powerGraph_iff_of_isPGroup`.
- Theorem 2.3 (`\label{mainthm2}`, lines 155–161):
  `vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_iff_of_isPGroup`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_00571

open Group SimpleGraph

/-! ### 1. Odd-$p$ Unique Subgroup of Order $p$ Lemma -/

section OddPGroupUniqueSubgroup

private lemma orderOf_eq_prime_of_pow_eq_one {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {x : G} (hx1 : x ≠ 1) (hxp : x ^ p = 1) : orderOf x = p := by
  rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hxp) with h1 | hself
  · exact absurd (orderOf_eq_one_iff.mp h1) hx1
  · exact hself

private lemma conj_pow_eq_pow_mul_z {G : Type*} [Group G] {g a z : G}
    (hga : g * a * g⁻¹ = a * z) (hza : Commute z a) (s : ℕ) :
    g * a ^ s * g⁻¹ = a ^ s * z ^ s := by
  calc
    g * a ^ s * g⁻¹ = (g * a * g⁻¹) ^ s := by rw [conj_pow]
    _ = (a * z) ^ s := by rw [hga]
    _ = a ^ s * z ^ s := hza.symm.mul_pow s

/-- A finite $p$-group for an odd prime $p$ in which every two elements of order $p$ generate the
same cyclic subgroup is cyclic. -/
theorem isCyclic_of_isPGroup_odd_of_unique_order_prime
    {p : ℕ} {G : Type*} [Group G] [Finite G] (hp : p.Prime) (hp2 : p ≠ 2) (hG : IsPGroup p G)
    (huniq : ∀ a b : G, orderOf a = p → orderOf b = p →
      Subgroup.zpowers a = Subgroup.zpowers b) :
    IsCyclic G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, hAnorm, hAcomm, hC⟩ := hG.exists_normal_isMulCommutative_centralizer_eq_self
  have hA_p : IsPGroup p ↥A := hG.to_subgroup A
  have hA_cyc : IsCyclic ↥A := by
    refine Group.isCyclic_of_isPGroup_of_isMulCommutative_of_unique_order_prime hp hA_p ?_
    intro x y hx hy
    have hsub : Subgroup.zpowers (x : G) = Subgroup.zpowers (y : G) :=
      huniq x y (by simpa using hx) (by simpa using hy)
    ext u
    simp only [Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨k, hk⟩ : (u : G) ∈ Subgroup.zpowers (y : G) :=
        hsub ▸ ⟨n, by simpa using congrArg Subtype.val hn⟩
      exact ⟨k, Subtype.ext (by simpa using hk)⟩
    · rintro ⟨n, hn⟩
      obtain ⟨k, hk⟩ : (u : G) ∈ Subgroup.zpowers (x : G) :=
        hsub.symm ▸ ⟨n, by simpa using congrArg Subtype.val hn⟩
      exact ⟨k, Subtype.ext (by simpa using hk)⟩
  by_cases hAtop : A = ⊤
  · subst hAtop
    exact isCyclic_of_surjective (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G)
      Subgroup.topEquiv.surjective
  · exfalso
    have hq_nt : Nontrivial (G ⧸ A) := by
      have hex : ∃ x : G, x ∉ A := by
        by_contra! hall
        exact hAtop (eq_top_iff.mpr fun x _ ↦ hall x)
      obtain ⟨x, hx⟩ := hex
      exact ⟨(x : G ⧸ A), 1, by simpa [QuotientGroup.eq_one_iff] using hx⟩
    have hq_p : IsPGroup p (G ⧸ A) := hG.to_quotient A
    obtain ⟨q, -, hq_ord⟩ := hq_p.exists_mem_inf_center_orderOf_eq_prime (N := ⊤) top_ne_bot
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hg_notMem : g ∉ A := fun hgA ↦ by
      have h1 : (g : G ⧸ A) = 1 := (QuotientGroup.eq_one_iff g).mpr hgA
      rw [h1, orderOf_one] at hq_ord
      exact hp.ne_one hq_ord.symm
    have hgp_mem : g ^ p ∈ A := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hq_ord, pow_orderOf_eq_one]
    let φ : MulAut ↥A := Subgroup.quotientConjNormalHom A (g : G ⧸ A)
    have hφ_eq : φ = MulAut.conjNormal (H := A) g := Subgroup.quotientConjNormalHom_mk A g
    have hφ_ord : orderOf φ = p := by
      rw [orderOf_injective (Subgroup.quotientConjNormalHom A)
        (Subgroup.quotientConjNormalHom_injective hC)]
      exact hq_ord
    obtain ⟨a₀, ha₀⟩ := hA_cyc
    obtain ⟨m, hm_card⟩ := (IsPGroup.iff_card (p := p) (G := ↥A)).mp hA_p
    have ha₀_ord : orderOf a₀ = p ^ m := hm_card ▸ orderOf_eq_card_of_forall_mem_zpowers ha₀
    have ha₀_fin : IsOfFinOrder a₀ := isOfFinOrder_of_finite a₀
    obtain ⟨k, hk_pow⟩ : ∃ k : ℕ, a₀ ^ k = φ a₀ := by
      have hmem : φ a₀ ∈ Subgroup.zpowers a₀ := ha₀ (φ a₀)
      rwa [← ha₀_fin.mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hmem
    have hφ_iter : ∀ n : ℕ, (φ ^ n) a₀ = a₀ ^ (k ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', MulAut.mul_apply, ih, map_pow, ← hk_pow, ← pow_mul, pow_succ']
    have hkp_mod : k ^ p ≡ 1 [MOD p ^ m] := by
      rw [← ha₀_ord]
      refine pow_eq_pow_iff_modEq.mp ?_
      rw [pow_one, ← hφ_iter p, ← hφ_ord, pow_orderOf_eq_one, MulAut.one_apply]
    have hkp_zmod : (k : ZMod (p ^ m)) ^ p = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff (k ^ p) 1 (p ^ m)).mpr hkp_mod
    have hm2 : 2 ≤ m := by
      by_contra! hm_lt
      interval_cases m
      · have : Subsingleton ↥A :=
          Finite.card_le_one_iff_subsingleton.mp (by rw [hm_card, pow_zero])
        have hφ1 : φ = 1 := MulEquiv.ext fun _ ↦ Subsingleton.elim _ _
        rw [hφ1, orderOf_one] at hφ_ord
        exact hp.ne_one hφ_ord.symm
      · simp only [pow_one] at hkp_mod ha₀_ord
        have hkp_p : (k : ZMod p) ^ p = 1 := by
          simpa using (ZMod.natCast_eq_natCast_iff (k ^ p) 1 p).mpr hkp_mod
        have hk1 : (k : ZMod p) = 1 := (ZMod.pow_card (k : ZMod p)).symm.trans hkp_p
        have hkmod : k ≡ 1 [MOD orderOf a₀] := by
          rw [ha₀_ord]
          exact (ZMod.natCast_eq_natCast_iff k 1 p).mp (by simpa using hk1)
        have hφa : φ a₀ = a₀ := by
          rw [← hk_pow, pow_eq_pow_iff_modEq.mpr hkmod, pow_one]
        have hφ1 : φ = 1 := MulEquiv.ext fun x ↦ by
          obtain ⟨n, rfl⟩ := ha₀ x
          simp [map_zpow, hφa]
        rw [hφ1, orderOf_one] at hφ_ord
        exact hp.ne_one hφ_ord.symm
    obtain ⟨c, hc⟩ := Group.zmod_pow_prime_eq_one_odd hp hp2 hm2 hkp_zmod
    have hk_mod : k ≡ 1 + c * p ^ (m - 1) [MOD p ^ m] :=
      (ZMod.natCast_eq_natCast_iff k (1 + c * p ^ (m - 1)) (p ^ m)).mp
        (by simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hc)
    set a : G := (a₀ : G)
    have ha_ord : orderOf a = p ^ m := by simpa [a] using ha₀_ord
    set z : G := a ^ (c * p ^ (m - 1))
    have hga : g * a * g⁻¹ = a * z := by
      have h1 : φ a₀ = a₀ ^ (1 + c * p ^ (m - 1)) :=
        hk_pow.symm.trans (pow_eq_pow_iff_modEq.mpr (ha₀_ord.symm ▸ hk_mod))
      have h2 := congrArg Subtype.val h1
      simpa [hφ_eq, a, z, pow_add, pow_one] using h2
    have hz_mem : z ∈ A := Subgroup.pow_mem A a₀.2 _
    have hza : Commute z a := Commute.pow_left (Commute.refl a) _
    have hzp : z ^ p = 1 := by
      dsimp [z]
      rw [← pow_mul, mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m),
        mul_comm, pow_mul, ← ha_ord, pow_orderOf_eq_one, one_pow]
    have hz1 : z ≠ 1 := by
      intro hz_eq
      rw [hz_eq, mul_one] at hga
      have hcomm : Commute a g := by
        unfold Commute SemiconjBy
        calc a * g = (g * a * g⁻¹) * g := by rw [hga]
          _ = g * a := by group
      have hg_cent : g ∈ Subgroup.centralizer (A : Set G) := by
        rw [Subgroup.mem_centralizer_iff]
        intro x hx
        obtain ⟨n, hn⟩ := ha₀ ⟨x, hx⟩
        have hxn : a ^ n = x := by simpa [a] using congrArg Subtype.val hn
        exact hxn ▸ hcomm.zpow_left n
      exact hg_notMem (hC ▸ hg_cent)
    have hz_ord : orderOf z = p := orderOf_eq_prime_of_pow_eq_one hp hz1 hzp
    have hzg : Commute z g := by
      obtain ⟨d, hd⟩ : p ∣ c * p ^ (m - 1) :=
        dvd_mul_of_dvd_right (dvd_pow_self p (by omega : m - 1 ≠ 0)) c
      have hzp_d : z ^ (c * p ^ (m - 1)) = 1 := by rw [hd, pow_mul, hzp, one_pow]
      have hgzg : g * z * g⁻¹ = z := by
        calc
          g * z * g⁻¹ = a ^ (c * p ^ (m - 1)) * z ^ (c * p ^ (m - 1)) :=
            conj_pow_eq_pow_mul_z hga hza _
          _ = z * 1 := by rw [hzp_d]
          _ = z := mul_one z
      unfold Commute SemiconjBy
      calc z * g = (g * z * g⁻¹) * g := by rw [hgzg]
        _ = g * z := by group
    obtain ⟨r, hr⟩ : ∃ r : ℕ, a ^ r = g ^ p := by
      have hmem : (⟨g ^ p, hgp_mem⟩ : ↥A) ∈ Subgroup.zpowers a₀ := ha₀ ⟨g ^ p, hgp_mem⟩
      rw [← ha₀_fin.mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hmem
      obtain ⟨r, hr⟩ := hmem
      exact ⟨r, by simpa [a] using congrArg Subtype.val hr⟩
    have hzr : z ^ r = 1 := by
      have hfix : g * a ^ r * g⁻¹ = a ^ r := by rw [hr]; group
      rw [conj_pow_eq_pow_mul_z hga hza r] at hfix
      exact mul_left_cancel (hfix.trans (mul_one _).symm)
    obtain ⟨t, ht⟩ : p ∣ r := hz_ord ▸ orderOf_dvd_of_pow_eq_one hzr
    set s : ℕ := p ^ m - t % p ^ m
    have hpm_dvd : p ^ m ∣ t + s := by
      have hlt : t % p ^ m < p ^ m := Nat.mod_lt t (pow_pos hp.pos m)
      have hdiv := Nat.div_add_mod t (p ^ m)
      refine ⟨t / p ^ m + 1, ?_⟩
      dsimp [s]
      rw [mul_add, mul_one]
      omega
    have hba : a ^ s * g = (z ^ s)⁻¹ * (g * a ^ s) := by
      have h1 : g * a ^ s = (a ^ s * z ^ s) * g := by
        calc g * a ^ s = (g * a ^ s * g⁻¹) * g := by group
          _ = (a ^ s * z ^ s) * g := by rw [conj_pow_eq_pow_mul_z hga hza s]
      have hcomm_zs : Commute (z ^ s) (a ^ s) := (hza.pow_left s).pow_right s
      calc
        a ^ s * g = (z ^ s)⁻¹ * (z ^ s * (a ^ s * g)) := by group
        _ = (z ^ s)⁻¹ * ((z ^ s * a ^ s) * g) := by rw [mul_assoc]
        _ = (z ^ s)⁻¹ * ((a ^ s * z ^ s) * g) := by rw [hcomm_zs.eq]
        _ = (z ^ s)⁻¹ * (g * a ^ s) := by rw [h1]
    have hcp : ((z ^ s)⁻¹) ^ p = 1 := by
      rw [inv_pow, ← pow_mul, mul_comm s p, pow_mul, hzp, one_pow, inv_one]
    have hp_dvd_tri : p ∣ p * (p - 1) / 2 := by
      obtain ⟨j, hj⟩ : 2 ∣ p - 1 := by
        rcases hp.odd_of_ne_two hp2 with ⟨j, rfl⟩
        exact ⟨j, by omega⟩
      refine ⟨j, ?_⟩
      rw [hj, show p * (2 * j) = 2 * (p * j) by ring, Nat.mul_div_right _ (by norm_num)]
    have hpow_h : (g * a ^ s) ^ p = 1 := by
      rw [Group.mul_pow_of_commutator_central hba (hzg.pow_left s).inv_left
        ((hza.pow_left s).pow_right s).inv_left p]
      obtain ⟨d, hd⟩ := hp_dvd_tri
      rw [hd, pow_mul, hcp, one_pow, one_mul, ← hr, ht, ← pow_mul, ← pow_add]
      obtain ⟨q', hq'⟩ : p ^ m ∣ p * t + s * p := by
        rw [show p * t + s * p = p * (t + s) by ring]
        exact dvd_mul_of_dvd_right hpm_dvd p
      rw [hq', pow_mul, ← ha_ord, pow_orderOf_eq_one, one_pow]
    have hh_notMem : g * a ^ s ∉ A := by
      intro hmem
      have has : a ^ s ∈ A := Subgroup.pow_mem A a₀.2 s
      exact hg_notMem (by simpa [mul_assoc] using Subgroup.mul_mem A hmem (Subgroup.inv_mem A has))
    have hh_ord : orderOf (g * a ^ s) = p :=
      orderOf_eq_prime_of_pow_eq_one hp (fun h1 ↦ hh_notMem (h1 ▸ Subgroup.one_mem A)) hpow_h
    have hzpow_eq : Subgroup.zpowers (g * a ^ s) = Subgroup.zpowers z := huniq _ _ hh_ord hz_ord
    exact hh_notMem ((Subgroup.zpowers_le.mpr hz_mem) (hzpow_eq ▸ Subgroup.mem_zpowers _))

end OddPGroupUniqueSubgroup

/-! ### 2. Structural Lemmas for Power Graphs of Finite $p$-Groups -/

section PGroupPowerGraphStructure

private noncomputable def primeOrderSubgroup {G : Type*} [Group G] (p : ℕ) (x : G) : Subgroup G :=
  Subgroup.zpowers (x ^ (orderOf x / p))

private lemma powerGraph_eq_top_of_isCyclic_of_isPGroup {p : ℕ} [hp : Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) (hcyc : IsCyclic G) :
    Group.powerGraph G = ⊤ := by
  rw [Group.powerGraph_eq_top_iff]
  refine ⟨hcyc, ?_⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hG
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Or.inl (Finite.card_le_one_iff_subsingleton.mp (by rw [hn, pow_zero]))
  · exact Or.inr ⟨p, n, hp.out.prime, Nat.pos_of_ne_zero hn0, hn.symm⟩

private lemma orderOf_div_prime_pow {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {x : G} (hx : x ≠ 1) :
    orderOf (x ^ (orderOf x / p)) = p := by
  have hdvd : p ∣ orderOf x := hG.dvd_orderOf hx
  have hpos : 0 < orderOf x := orderOf_pos x
  have hqpos : 0 < orderOf x / p := Nat.div_pos (Nat.le_of_dvd hpos hdvd) hp.out.pos
  rw [orderOf_pow' x hqpos.ne', Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd),
    Nat.div_div_self hdvd hpos.ne']

private lemma primeOrderSubgroup_le_zpowers {G : Type*} [Group G] (p : ℕ) (x : G) :
    primeOrderSubgroup p x ≤ Subgroup.zpowers x := by
  rw [primeOrderSubgroup, Subgroup.zpowers_le]
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _

private lemma card_primeOrderSubgroup {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) {x : G} (hx : x ≠ 1) :
    Nat.card (primeOrderSubgroup p x) = p := by
  rw [primeOrderSubgroup, Nat.card_zpowers, orderOf_div_prime_pow hG hx]

private lemma primeOrderSubgroup_eq_of_mem_zpowers {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) {x y : G} (hy : y ≠ 1) (hxy : y ∈ Subgroup.zpowers x) :
    primeOrderSubgroup p y = primeOrderSubgroup p x := by
  have hx : x ≠ 1 := by
    rintro rfl
    rw [Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hxy
    exact hy hxy
  have hu : y ^ (orderOf y / p) ∈ Subgroup.zpowers x :=
    (primeOrderSubgroup_le_zpowers p y).trans (Subgroup.zpowers_le.mpr hxy)
      (Subgroup.mem_zpowers _)
  have hv : x ^ (orderOf x / p) ∈ Subgroup.zpowers x :=
    primeOrderSubgroup_le_zpowers p x (Subgroup.mem_zpowers _)
  exact Group.zpowers_eq_of_mem_zpowers_of_orderOf_eq hu hv
    ((orderOf_div_prime_pow hG hy).trans (orderOf_div_prime_pow hG hx).symm)

private lemma primeOrderSubgroup_eq_of_reachable_induce {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) {S : Set G} (h1 : (1 : G) ∈ S) {u v : (Sᶜ : Set G)}
    (hreach : ((Group.powerGraph G).induce Sᶜ).Reachable u v) :
    primeOrderSubgroup p u.1 = primeOrderSubgroup p v.1 := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => rfl
  | @cons a b c hab _ ih =>
    have ha : a.1 ≠ 1 := fun h ↦ a.2 (h ▸ h1)
    have hb : b.1 ≠ 1 := fun h ↦ b.2 (h ▸ h1)
    have hstep : primeOrderSubgroup p a.1 = primeOrderSubgroup p b.1 := by
      rcases (Group.powerGraph_adj.mp hab).2 with h1' | h2'
      · exact primeOrderSubgroup_eq_of_mem_zpowers hG ha h1'
      · exact (primeOrderSubgroup_eq_of_mem_zpowers hG hb h2').symm
    exact hstep.trans ih

private lemma primeOrderSubgroup_eq_zpowers_of_orderOf_eq {p : ℕ} [hp : Fact p.Prime]
    {G : Type*} [Group G] {x : G} (hx : orderOf x = p) :
    primeOrderSubgroup p x = Subgroup.zpowers x := by
  simp [primeOrderSubgroup, hx, Nat.div_self hp.out.pos]

private lemma exists_generator_of_isCyclic {G : Type*} [Group G] {M : Subgroup G}
    (hM : IsCyclic M) : ∃ g : G, Subgroup.zpowers g = M := by
  obtain ⟨m, hm⟩ := hM
  refine ⟨m, ?_⟩
  ext x
  exact ⟨fun hx ↦ (Subgroup.zpowers_le.mpr m.2) hx, fun hx ↦ by
    obtain ⟨n, hn⟩ := hm ⟨x, hx⟩
    exact ⟨n, by simpa using congrArg Subtype.val hn⟩⟩

private lemma isClique_powerGraph_of_isCyclic_of_isPGroup {p : ℕ} [hp : Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) {M : Subgroup G} (hM : IsCyclic M) :
    (Group.powerGraph G).IsClique (M : Set G) := by
  intro x hx y hy hxy
  rw [Group.powerGraph_adj]
  refine ⟨hxy, ?_⟩
  obtain ⟨m, hm⟩ := exists_generator_of_isCyclic hM
  have hx_mem : x ∈ Subgroup.zpowers m := hm.symm ▸ hx
  have hy_mem : y ∈ Subgroup.zpowers m := hm.symm ▸ hy
  obtain ⟨a, ha⟩ := (IsPGroup.iff_orderOf.mp hG) x
  obtain ⟨b, hb⟩ := (IsPGroup.iff_orderOf.mp hG) y
  have hsub_of_le : ∀ {u v : G}, u ∈ Subgroup.zpowers m → v ∈ Subgroup.zpowers m →
      orderOf u ∣ orderOf v → u ∈ Subgroup.zpowers v := by
    intro u v hu hv hdvd
    have hv_pos : 0 < orderOf v := orderOf_pos v
    have hq_pos : 0 < orderOf v / orderOf u :=
      Nat.div_pos (Nat.le_of_dvd hv_pos hdvd) (orderOf_pos u)
    have hord : orderOf (v ^ (orderOf v / orderOf u)) = orderOf u := by
      rw [orderOf_pow' v hq_pos.ne', Nat.gcd_eq_right (Nat.div_dvd_of_dvd hdvd),
        Nat.div_div_self hdvd hv_pos.ne']
    have hzeq := Group.zpowers_eq_of_mem_zpowers_of_orderOf_eq hu
      (Subgroup.pow_mem _ hv _) hord.symm
    have hle : Subgroup.zpowers (v ^ (orderOf v / orderOf u)) ≤ Subgroup.zpowers v :=
      Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers v) _)
    exact hle (hzeq ▸ Subgroup.mem_zpowers u)
  rcases le_total a b with hab | hba
  · exact Or.inl (hsub_of_le hx_mem hy_mem (ha.symm ▸ hb.symm ▸ pow_dvd_pow p hab))
  · exact Or.inr (hsub_of_le hy_mem hx_mem (ha.symm ▸ hb.symm ▸ pow_dvd_pow p hba))

private lemma encard_generators_eq_totient {G : Type*} [Group G] [Finite G]
    {M : Subgroup G} (hM : IsCyclic M) :
    ({x : G | Subgroup.zpowers x = M}).encard = (Nat.totient (Nat.card M) : ℕ∞) := by
  have : Fintype M := Fintype.ofFinite M
  let S : Finset M := Finset.univ.filter fun y : M ↦ orderOf y = Fintype.card M
  have hScard : S.card = Nat.totient (Fintype.card M) :=
    IsCyclic.card_orderOf_eq_totient dvd_rfl
  have hord_coe : ∀ u : M, orderOf (u : G) = orderOf u := fun u ↦
    orderOf_injective M.subtype Subtype.val_injective u
  have himg : Subtype.val '' (S : Set M) = {x : G | Subgroup.zpowers x = M} := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, S]
    constructor
    · rintro ⟨⟨y, hy⟩, hord, rfl⟩
      have hcard : Nat.card (Subgroup.zpowers y) = Nat.card M := by
        rw [Nat.card_zpowers, hord_coe ⟨y, hy⟩, hord, Nat.card_eq_fintype_card]
      exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hy) hcard.ge
    · intro hxeq
      have hxM : x ∈ M := hxeq ▸ Subgroup.mem_zpowers x
      refine ⟨⟨x, hxM⟩, ?_, rfl⟩
      rw [← hord_coe ⟨x, hxM⟩, ← Nat.card_zpowers, hxeq, Nat.card_eq_fintype_card]
  rw [← himg, Subtype.val_injective.encard_image, Set.encard_coe_eq_coe_finsetCard, hScard,
    Nat.card_eq_fintype_card]

private lemma encard_sdiff_one_eq {G : Type*} [Group G] [Finite G] (M : Subgroup G) :
    ((M : Set G) \ {1}).encard = ((Nat.card M - 1 : ℕ) : ℕ∞) := by
  have hsub : ({1} : Set G) ⊆ (M : Set G) := Set.singleton_subset_iff.mpr (Subgroup.one_mem M)
  have hMcard : ((M : Set G)).encard = (Nat.card M : ℕ∞) := by
    rw [← (Set.toFinite (M : Set G)).cast_ncard_eq]
    exact congrArg Nat.cast (Nat.card_coe_set_eq (M : Set G)).symm
  have hsplit : ((M : Set G) \ {1}).encard + 1 = (Nat.card M : ℕ∞) := by
    rw [← Set.encard_singleton (1 : G), ← Set.encard_union_eq disjoint_sdiff_self_left,
      Set.sdiff_union_of_subset hsub, hMcard]
  have hpos : 1 ≤ Nat.card M := Nat.card_pos
  have hcast : ((Nat.card M - 1 : ℕ) : ℕ∞) + 1 = (Nat.card M : ℕ∞) := by
    norm_cast
    omega
  exact (WithTop.add_right_inj (by simp : (1 : ℕ∞) ≠ ⊤)).mp (hsplit.trans hcast.symm)

private lemma inf_zpowers_eq_bot_of_orderOf_eq_prime {p : ℕ} [hp : Fact p.Prime]
    {G : Type*} [Group G] [Finite G] {a b : G} (ha : orderOf a = p) (hb : orderOf b = p)
    (hab : Subgroup.zpowers a ≠ Subgroup.zpowers b) :
    Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
  have hdvd : Nat.card (Subgroup.zpowers a ⊓ Subgroup.zpowers b : Subgroup G) ∣ p := by
    simpa [Nat.card_zpowers, ha] using
      Subgroup.card_dvd_of_le (inf_le_left : Subgroup.zpowers a ⊓ Subgroup.zpowers b ≤ _)
  rcases hp.out.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
  · exact Subgroup.eq_bot_of_card_eq _ h1
  · exfalso
    have hle1 : Subgroup.zpowers a ⊓ Subgroup.zpowers b = Subgroup.zpowers a :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [Nat.card_zpowers, ha, hp_eq])
    exact hab (Subgroup.eq_of_le_of_card_ge (hle1 ▸ inf_le_right)
      (by rw [Nat.card_zpowers, Nat.card_zpowers, ha, hb]))

private lemma primeOrderSubgroup_eq_of_inf_ne_bot {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) {M₁ M₂ : Subgroup G} (hM₁ : IsCyclic M₁) (hM₂ : IsCyclic M₂)
    (hinf : M₁ ⊓ M₂ ≠ ⊥) {x y : G} (hx : x ∈ M₁) (hx1 : x ≠ 1) (hy : y ∈ M₂) (hy1 : y ≠ 1) :
    primeOrderSubgroup p x = primeOrderSubgroup p y := by
  obtain ⟨w, hw_mem, hw1⟩ : ∃ w ∈ M₁ ⊓ M₂, w ≠ 1 := by
    by_contra! hall
    apply hinf
    ext w
    exact ⟨fun hw ↦ Subgroup.mem_bot.mpr (hall w hw),
      fun hw ↦ Subgroup.mem_bot.mp hw ▸ Subgroup.one_mem _⟩
  obtain ⟨g₁, hg₁⟩ := exists_generator_of_isCyclic hM₁
  obtain ⟨g₂, hg₂⟩ := exists_generator_of_isCyclic hM₂
  have h1 := primeOrderSubgroup_eq_of_mem_zpowers hG hx1 (hg₁.symm ▸ hx)
  have h2 := primeOrderSubgroup_eq_of_mem_zpowers hG hw1 (hg₁.symm ▸ hw_mem.1)
  have h3 := primeOrderSubgroup_eq_of_mem_zpowers hG hw1 (hg₂.symm ▸ hw_mem.2)
  have h4 := primeOrderSubgroup_eq_of_mem_zpowers hG hy1 (hg₂.symm ▸ hy)
  exact h1.trans (h2.symm.trans (h3.trans h4.symm))

private lemma primeOrderSubgroup_ne_of_inf_eq_bot {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) {M₁ M₂ : Subgroup G} (hinf : M₁ ⊓ M₂ = ⊥)
    {x y : G} (hx : x ∈ M₁) (hx1 : x ≠ 1) (hy : y ∈ M₂) :
    primeOrderSubgroup p x ≠ primeOrderSubgroup p y := by
  intro heq
  have hmem : x ^ (orderOf x / p) ∈ M₁ ⊓ M₂ :=
    ⟨Subgroup.pow_mem M₁ hx _, (primeOrderSubgroup_le_zpowers p y).trans
      (Subgroup.zpowers_le.mpr hy) (heq ▸ Subgroup.mem_zpowers _)⟩
  rw [hinf, Subgroup.mem_bot] at hmem
  have hord := orderOf_div_prime_pow hG hx1
  rw [hmem, orderOf_one] at hord
  exact (Fact.out : p.Prime).ne_one hord.symm

private lemma isCyclicVertexCutset_singleton_one_of_inf_eq_bot {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) {M₁ M₂ : Subgroup G}
    (hM₁ : IsCyclic M₁) (hM₂ : IsCyclic M₂)
    (hc₁ : 4 ≤ Nat.card M₁) (hc₂ : 4 ≤ Nat.card M₂) (hinf : M₁ ⊓ M₂ = ⊥) :
    (Group.powerGraph G).IsCyclicVertexCutset ({1} : Set G) := by
  obtain ⟨g₁, hg₁⟩ := exists_generator_of_isCyclic hM₁
  obtain ⟨g₂, hg₂⟩ := exists_generator_of_isCyclic hM₂
  have hg₁_mem : g₁ ∈ M₁ := hg₁ ▸ Subgroup.mem_zpowers g₁
  have hg₂_mem : g₂ ∈ M₂ := hg₂ ▸ Subgroup.mem_zpowers g₂
  have hg₁_ne : g₁ ≠ 1 := by
    rintro rfl; rw [Subgroup.zpowers_one_eq_bot] at hg₁
    rw [← hg₁, Subgroup.card_bot] at hc₁; omega
  have hg₂_ne : g₂ ≠ 1 := by
    rintro rfl; rw [Subgroup.zpowers_one_eq_bot] at hg₂
    rw [← hg₂, Subgroup.card_bot] at hc₂; omega
  refine SimpleGraph.isCyclicVertexCutset_of_two_cliques
    ((isClique_powerGraph_of_isCyclic_of_isPGroup hG hM₁).subset Set.sdiff_subset)
    ((isClique_powerGraph_of_isCyclic_of_isPGroup hG hM₂).subset Set.sdiff_subset)
    (by rw [encard_sdiff_one_eq]; exact_mod_cast (by omega : 3 ≤ Nat.card M₁ - 1))
    (by rw [encard_sdiff_one_eq]; exact_mod_cast (by omega : 3 ≤ Nat.card M₂ - 1))
    disjoint_sdiff_self_left disjoint_sdiff_self_left
    (a := ⟨g₁, by simp [hg₁_ne]⟩) (b := ⟨g₂, by simp [hg₂_ne]⟩)
    ⟨hg₁_mem, by simp [hg₁_ne]⟩ ⟨hg₂_mem, by simp [hg₂_ne]⟩ fun hreach ↦ ?_
  exact primeOrderSubgroup_ne_of_inf_eq_bot hG hinf hg₁_mem hg₁_ne hg₂_mem
    (primeOrderSubgroup_eq_of_reachable_induce hG (Set.mem_singleton 1) hreach)

private lemma isCyclicallySeparable_of_ne_maximalCyclic_totient {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) {M₁ M₂ : Subgroup G}
    (hne : M₁ ≠ M₂) (hM₁ : Group.IsMaximalCyclicSubgroup M₁)
    (hM₂ : Group.IsMaximalCyclicSubgroup M₂)
    (ht₁ : 3 ≤ Nat.totient (Nat.card M₁)) (ht₂ : 3 ≤ Nat.totient (Nat.card M₂)) :
    (Group.powerGraph G).IsCyclicallySeparable := by
  let A := {x : G | Subgroup.zpowers x = M₁}
  let B := {x : G | Subgroup.zpowers x = M₂}
  have hnoedge : ∀ a ∈ A, ∀ b ∈ B, ¬ (Group.powerGraph G).Adj a b := by
    intro a ha b hb hadj
    rcases (Group.powerGraph_adj.mp hadj).2 with hab | hba
    · exact hne (hM₁.eq_of_le hM₂.isCyclic (ha ▸ hb ▸ Subgroup.zpowers_le.mpr hab))
    · exact hne (hM₂.eq_of_le hM₁.isCyclic (ha ▸ hb ▸ Subgroup.zpowers_le.mpr hba)).symm
  exact ⟨(A ∪ B)ᶜ, SimpleGraph.isCyclicVertexCutset_compl_union_of_isClique
    ((isClique_powerGraph_of_isCyclic_of_isPGroup hG hM₁.isCyclic).subset
      fun _ hx ↦ hx ▸ Subgroup.mem_zpowers _)
    ((isClique_powerGraph_of_isCyclic_of_isPGroup hG hM₂.isCyclic).subset
      fun _ hx ↦ hx ▸ Subgroup.mem_zpowers _)
    (by rw [encard_generators_eq_totient hM₁.isCyclic]; exact_mod_cast ht₁)
    (by rw [encard_generators_eq_totient hM₂.isCyclic]; exact_mod_cast ht₂)
    hnoedge⟩

private lemma exists_reachable_prime_lt_orderOf_of_isCycle {p : ℕ} [hp : Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) (hp_le : p ≤ 3)
    {S : Set G} (h1 : (1 : G) ∈ S) {w : (Sᶜ : Set G)}
    (hc : ∃ c : ((Group.powerGraph G).induce Sᶜ).Walk w w, c.IsCycle) :
    ∃ x : (Sᶜ : Set G), ((Group.powerGraph G).induce Sᶜ).Reachable w x ∧ p < orderOf x.1 := by
  by_contra! hall
  apply SimpleGraph.not_exists_isCycle_of_encard_le_two _ hc
  have hsub : Subtype.val '' {y : (Sᶜ : Set G) | ((Group.powerGraph G).induce Sᶜ).Reachable w y} ⊆
      ((primeOrderSubgroup p w.1 : Subgroup G) : Set G) \ {1} := by
    rintro _ ⟨y, hy, rfl⟩
    have hy1 : y.1 ≠ 1 := fun h ↦ y.2 (h ▸ h1)
    have hy_ord : orderOf y.1 = p :=
      le_antisymm (hall y hy) (Nat.le_of_dvd (orderOf_pos y.1) (hG.dvd_orderOf hy1))
    have hPeq := (primeOrderSubgroup_eq_of_reachable_induce hG h1 hy).symm
    refine ⟨?_, by simp [hy1]⟩
    rw [← hPeq, primeOrderSubgroup_eq_zpowers_of_orderOf_eq hy_ord]
    exact Subgroup.mem_zpowers y.1
  have hw1 : w.1 ≠ 1 := fun h ↦ w.2 (h ▸ h1)
  calc
    {y : (Sᶜ : Set G) | ((Group.powerGraph G).induce Sᶜ).Reachable w y}.encard
        = (Subtype.val '' {y : (Sᶜ : Set G) |
            ((Group.powerGraph G).induce Sᶜ).Reachable w y}).encard :=
          (Subtype.val_injective.encard_image _).symm
    _ ≤ (((primeOrderSubgroup p w.1 : Subgroup G) : Set G) \ {1}).encard :=
          Set.encard_le_encard hsub
    _ = ((p - 1 : ℕ) : ℕ∞) := by rw [encard_sdiff_one_eq, card_primeOrderSubgroup hG hw1]
    _ ≤ 2 := by exact_mod_cast (by omega : p - 1 ≤ 2)

private lemma exists_reachable_four_lt_orderOf_of_isCycle {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {S : Set G} (h1 : (1 : G) ∈ S) {z : G} (hzS : z ∈ S)
    (hz_ord : orderOf z = 2) (hz_all : ∀ y : G, 2 < orderOf y → z ∈ Subgroup.zpowers y)
    {w : (Sᶜ : Set G)} (hc : ∃ c : ((Group.powerGraph G).induce Sᶜ).Walk w w, c.IsCycle) :
    ∃ x : (Sᶜ : Set G), ((Group.powerGraph G).induce Sᶜ).Reachable w x ∧ 4 < orderOf x.1 := by
  by_contra! hall
  set H := (Group.powerGraph G).induce Sᶜ
  set C : Set (Sᶜ : Set G) := {y | H.Reachable w y}
  have hC_gt2 : ¬ C.encard ≤ 2 := fun hle ↦
    SimpleGraph.not_exists_isCycle_of_encard_le_two hle hc
  have hex_adj : ∀ y ∈ C, ∃ y' ∈ C, H.Adj y y' := by
    intro y hy
    have hnot_sub : ¬ C ⊆ {y} := fun hsub ↦ hC_gt2 <|
      (Set.encard_le_encard hsub).trans (by rw [Set.encard_singleton]; norm_num)
    obtain ⟨a, haC, hay⟩ : ∃ a ∈ C, a ≠ y := by
      by_contra! h
      exact hnot_sub fun a ha ↦ Set.mem_singleton_iff.mpr (h a ha)
    obtain ⟨p⟩ := hy.symm.trans haC
    cases p with
    | nil => exact absurd rfl hay
    | @cons _ b _ hstep _ => exact ⟨b, hy.trans hstep.reachable, hstep⟩
  have hord4 : ∀ y ∈ C, orderOf y.1 = 4 := by
    intro y hy
    have hy1 : y.1 ≠ 1 := fun h ↦ y.2 (h ▸ h1)
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hG) y.1
    have hle4 : orderOf y.1 ≤ 4 := hall y hy
    have hk_pos : 0 < k := by
      by_contra! hk0
      have hk0' : k = 0 := by omega
      rw [hk0', pow_zero, orderOf_eq_one_iff] at hk
      exact hy1 hk
    have hk_le2 : k ≤ 2 := by
      by_contra! hk3
      have h8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
      omega
    have hk_ne1 : k ≠ 1 := by
      intro hk1
      have hy2 : orderOf y.1 = 2 := by rw [hk, hk1, pow_one]
      obtain ⟨y', _, hadj⟩ := hex_adj y hy
      have hy'1 : y'.1 ≠ 1 := fun h ↦ y'.2 (h ▸ h1)
      have hne : y.1 ≠ y'.1 := (Group.powerGraph_adj.mp hadj).1
      have hy_in_y' : y.1 ∈ Subgroup.zpowers y'.1 := by
        rcases (Group.powerGraph_adj.mp hadj).2 with h1' | h2'
        · exact h1'
        · exact absurd (Group.eq_of_mem_zpowers_orderOf_two hy2 h2' hy'1) hne.symm
      have hy'_gt2 : 2 < orderOf y'.1 := by
        have hge2 : 2 ≤ orderOf y'.1 := Nat.le_of_dvd (orderOf_pos _) (hG.dvd_orderOf hy'1)
        by_contra! hle2
        exact hne (Group.eq_of_mem_zpowers_orderOf_two (le_antisymm hle2 hge2) hy_in_y' hy1)
      have hzeq := Group.zpowers_eq_of_mem_zpowers_of_orderOf_eq hy_in_y' (hz_all y'.1 hy'_gt2)
        (hy2.trans hz_ord.symm)
      have hyz := Group.eq_of_mem_zpowers_orderOf_two hz_ord (hzeq ▸ Subgroup.mem_zpowers y.1) hy1
      exact y.2 (hyz ▸ hzS)
    have hk2 : k = 2 := by omega
    rw [hk, hk2]
    norm_num
  have hzpow_walk : ∀ {a b : (Sᶜ : Set G)}, H.Walk a b → a ∈ C →
      Subgroup.zpowers b.1 = Subgroup.zpowers a.1 := by
    intro a b p
    induction p with
    | nil => intro _; rfl
    | @cons a b c hab _ ih =>
      intro haC
      have hbC : b ∈ C := haC.trans hab.reachable
      have hstep : Subgroup.zpowers b.1 = Subgroup.zpowers a.1 := by
        rcases (Group.powerGraph_adj.mp hab).2 with h1' | h2'
        · exact (Group.zpowers_eq_of_mem_zpowers_of_orderOf_eq h1' (Subgroup.mem_zpowers _)
            ((hord4 a haC).trans (hord4 b hbC).symm)).symm
        · exact Group.zpowers_eq_of_mem_zpowers_of_orderOf_eq h2' (Subgroup.mem_zpowers _)
            ((hord4 b hbC).trans (hord4 a haC).symm)
      exact (ih hbC).trans hstep
  have hsub : Subtype.val '' C ⊆ ({w.1, w.1⁻¹} : Set G) := by
    rintro _ ⟨y, hyC, rfl⟩
    have hy_mem : y.1 ∈ Subgroup.zpowers w.1 := by
      obtain ⟨p⟩ := hyC
      rw [← hzpow_walk p .rfl]
      exact Subgroup.mem_zpowers y.1
    have hw4 : orderOf w.1 = 4 := hord4 w .rfl
    have hy4 : orderOf y.1 = 4 := hord4 y hyC
    have hw_fin : IsOfFinOrder w.1 := isOfFinOrder_of_finite w.1
    rw [← hw_fin.mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hy_mem
    obtain ⟨m, hm⟩ := hy_mem
    have hmod : w.1 ^ (m % 4) = y.1 := by rw [← hm, ← hw4, pow_mod_orderOf]
    have hlt : m % 4 < 4 := Nat.mod_lt m (by norm_num)
    interval_cases h : m % 4
    · rw [pow_zero] at hmod; rw [← hmod, orderOf_one] at hy4; omega
    · rw [pow_one] at hmod; exact Or.inl hmod.symm
    · have hsq : y.1 ^ 2 = 1 := by
        rw [← hmod, ← pow_mul, show 2 * 2 = 4 by norm_num, ← hw4, pow_orderOf_eq_one]
      have hdvd : orderOf y.1 ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
      rw [hy4] at hdvd; omega
    · right
      have hmul : y.1 * w.1 = 1 := by
        rw [← hmod, ← pow_succ, show 3 + 1 = 4 by norm_num, ← hw4, pow_orderOf_eq_one]
      exact eq_inv_of_mul_eq_one_left hmul
  apply hC_gt2
  calc
    C.encard = (Subtype.val '' C).encard := (Subtype.val_injective.encard_image _).symm
    _ ≤ ({w.1, w.1⁻¹} : Set G).encard := Set.encard_le_encard hsub
    _ ≤ 2 := (Set.encard_insert_le {w.1⁻¹} w.1).trans (by rw [Set.encard_singleton]; norm_num)

private lemma exists_ne_maximalCyclic_of_not_reachable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup p G) {S : Set G} {u v x₁ x₂ : (Sᶜ : Set G)}
    (hnr : ¬ ((Group.powerGraph G).induce Sᶜ).Reachable u v)
    (hx₁ : ((Group.powerGraph G).induce Sᶜ).Reachable u x₁)
    (hx₂ : ((Group.powerGraph G).induce Sᶜ).Reachable v x₂) {k : ℕ}
    (ho₁ : k < orderOf x₁.1) (ho₂ : k < orderOf x₂.1) :
    ∃ M₁ M₂ : Subgroup G, M₁ ≠ M₂ ∧
      Group.IsMaximalCyclicSubgroup M₁ ∧ Group.IsMaximalCyclicSubgroup M₂ ∧
      k < Nat.card M₁ ∧ k < Nat.card M₂ := by
  obtain ⟨M₁, hM₁_max, hM₁_le⟩ :=
    Group.exists_isMaximalCyclicSubgroup_le (K := Subgroup.zpowers x₁.1) inferInstance
  obtain ⟨M₂, hM₂_max, hM₂_le⟩ :=
    Group.exists_isMaximalCyclicSubgroup_le (K := Subgroup.zpowers x₂.1) inferInstance
  have hM₁_ne : M₁ ≠ M₂ := by
    intro heq
    have hne : x₁.1 ≠ x₂.1 := by
      intro h
      have hx : x₁ = x₂ := Subtype.ext h
      exact hnr ((hx ▸ hx₁).trans hx₂.symm)
    have hadj : (Group.powerGraph G).Adj x₁.1 x₂.1 :=
      isClique_powerGraph_of_isCyclic_of_isPGroup hG hM₁_max.isCyclic
        (hM₁_le (Subgroup.mem_zpowers _)) (heq ▸ hM₂_le (Subgroup.mem_zpowers _)) hne
    exact hnr (hx₁.trans
      ((SimpleGraph.Adj.reachable (G := (Group.powerGraph G).induce Sᶜ) hadj).trans hx₂.symm))
  exact ⟨M₁, M₂, hM₁_ne, hM₁_max, hM₂_max,
    lt_of_lt_of_le ho₁ (by rw [← Nat.card_zpowers]; exact Subgroup.card_le_of_le hM₁_le),
    lt_of_lt_of_le ho₂ (by rw [← Nat.card_zpowers]; exact Subgroup.card_le_of_le hM₂_le)⟩

end PGroupPowerGraphStructure

/-! ### 3. Cyclic Separability of Power Graphs of Finite $p$-Groups -/

section CyclicSeparability

/-- Characterization of finite $p$-groups whose power graph is cyclically separable. -/
theorem isCyclicallySeparable_powerGraph_iff_of_isPGroup
    {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) :
    (Group.powerGraph G).IsCyclicallySeparable ↔
      (3 < p ∧ ¬ IsCyclic G) ∨
      (p = 3 ∧ ∃ M₁ M₂ : Subgroup G, M₁ ≠ M₂ ∧
        Group.IsMaximalCyclicSubgroup M₁ ∧ Group.IsMaximalCyclicSubgroup M₂ ∧
        3 < Nat.card M₁ ∧ 3 < Nat.card M₂) ∨
      (p = 2 ∧
        ((∃ M₁ M₂ : Subgroup G, M₁ ≠ M₂ ∧
            Group.IsMaximalCyclicSubgroup M₁ ∧ Group.IsMaximalCyclicSubgroup M₂ ∧
            4 < Nat.card M₁ ∧ 4 < Nat.card M₂) ∨
         (∃ M₁ M₂ : Subgroup G, M₁ ≠ M₂ ∧
            Group.IsMaximalCyclicSubgroup M₁ ∧ Group.IsMaximalCyclicSubgroup M₂ ∧
            2 < Nat.card M₁ ∧ 2 < Nat.card M₂ ∧ M₁ ⊓ M₂ = ⊥))) := by
  constructor
  · intro hsep
    have hnot_cyc : ¬ IsCyclic G := fun hcyc ↦
      SimpleGraph.not_isCyclicallySeparable_top
        (powerGraph_eq_top_of_isCyclic_of_isPGroup hG hcyc ▸ hsep)
    by_cases hp3 : 3 < p
    · exact Or.inl ⟨hp3, hnot_cyc⟩
    · have hp23 : p = 2 ∨ p = 3 := by have := hp.out.two_le; omega
      obtain ⟨S, hS⟩ := SimpleGraph.isCyclicallySeparable_iff.mp hsep
      have h1S : (1 : G) ∈ S := SimpleGraph.mem_of_isCyclicVertexCutset_of_forall_adj
        (fun _ hv ↦ Group.powerGraph_adj_one_left.mpr hv) hS
      obtain ⟨u, v, c₁, c₂, hc₁', hc₂', hnr⟩ :=
        SimpleGraph.isCyclicVertexCutset_iff_exists_cycles.mp hS
      have hc₁ : ∃ c : ((Group.powerGraph G).induce Sᶜ).Walk u u, c.IsCycle := ⟨c₁, hc₁'⟩
      have hc₂ : ∃ c : ((Group.powerGraph G).induce Sᶜ).Walk v v, c.IsCycle := ⟨c₂, hc₂'⟩
      rcases hp23 with rfl | rfl
      · right; right; refine ⟨rfl, ?_⟩
        by_cases hdisj : ∃ M₁ M₂ : Subgroup G, M₁ ≠ M₂ ∧
            Group.IsMaximalCyclicSubgroup M₁ ∧ Group.IsMaximalCyclicSubgroup M₂ ∧
            2 < Nat.card M₁ ∧ 2 < Nat.card M₂ ∧ M₁ ⊓ M₂ = ⊥
        · exact Or.inr hdisj
        · left
          obtain ⟨x₁, hx₁_reach, hx₁_ord⟩ :=
            exists_reachable_prime_lt_orderOf_of_isCycle hG (by omega) h1S hc₁
          obtain ⟨x₂, hx₂_reach, hx₂_ord⟩ :=
            exists_reachable_prime_lt_orderOf_of_isCycle hG (by omega) h1S hc₂
          have hx₁_ne1 : x₁.1 ≠ 1 := fun h ↦ x₁.2 (h ▸ h1S)
          set z : G := x₁.1 ^ (orderOf x₁.1 / 2)
          have hz_ord : orderOf z = 2 := orderOf_div_prime_pow hG hx₁_ne1
          have hz_all : ∀ y : G, 2 < orderOf y → z ∈ Subgroup.zpowers y := by
            intro y hy_ord
            have hy1 : y ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hy_ord; omega
            obtain ⟨N₁, hN₁_max, hN₁_le⟩ :=
              Group.exists_isMaximalCyclicSubgroup_le (K := Subgroup.zpowers x₁.1) inferInstance
            obtain ⟨N₂, hN₂_max, hN₂_le⟩ :=
              Group.exists_isMaximalCyclicSubgroup_le (K := Subgroup.zpowers y) inferInstance
            have hN₁_card : 2 < Nat.card N₁ := lt_of_lt_of_le hx₁_ord
              (by rw [← Nat.card_zpowers]; exact Subgroup.card_le_of_le hN₁_le)
            have hN₂_card : 2 < Nat.card N₂ := lt_of_lt_of_le hy_ord
              (by rw [← Nat.card_zpowers]; exact Subgroup.card_le_of_le hN₂_le)
            have hinf : N₁ ⊓ N₂ ≠ ⊥ := by
              by_cases hNeq : N₁ = N₂
              · subst hNeq
                rw [inf_idem]
                intro hbot; rw [hbot, Subgroup.card_bot] at hN₁_card; omega
              · exact fun hbot ↦
                  hdisj ⟨N₁, N₂, hNeq, hN₁_max, hN₂_max, hN₁_card, hN₂_card, hbot⟩
            have hPeq := primeOrderSubgroup_eq_of_inf_ne_bot hG hN₁_max.isCyclic hN₂_max.isCyclic
              hinf (hN₁_le (Subgroup.mem_zpowers _)) hx₁_ne1 (hN₂_le (Subgroup.mem_zpowers _)) hy1
            exact primeOrderSubgroup_le_zpowers 2 y (hPeq ▸ Subgroup.mem_zpowers z)
          have hzS : z ∈ S := by
            by_contra hz_notS
            have hadj₁ : (Group.powerGraph G).Adj x₁.1 z := Group.powerGraph_adj.mpr
              ⟨fun h ↦ by rw [h, hz_ord] at hx₁_ord; omega, Or.inr (hz_all x₁.1 hx₁_ord)⟩
            have hadj₂ : (Group.powerGraph G).Adj z x₂.1 := Group.powerGraph_adj.mpr
              ⟨fun h ↦ by rw [← h, hz_ord] at hx₂_ord; omega, Or.inl (hz_all x₂.1 hx₂_ord)⟩
            have hreach : ((Group.powerGraph G).induce Sᶜ).Reachable x₁ x₂ :=
              (SimpleGraph.Adj.reachable (G := (Group.powerGraph G).induce Sᶜ)
                (u := x₁) (v := ⟨z, hz_notS⟩) hadj₁).trans
                (SimpleGraph.Adj.reachable (G := (Group.powerGraph G).induce Sᶜ)
                (u := ⟨z, hz_notS⟩) (v := x₂) hadj₂)
            exact hnr (hx₁_reach.trans (hreach.trans hx₂_reach.symm))
          obtain ⟨y₁, hy₁_reach, hy₁_ord⟩ :=
            exists_reachable_four_lt_orderOf_of_isCycle hG h1S hzS hz_ord hz_all hc₁
          obtain ⟨y₂, hy₂_reach, hy₂_ord⟩ :=
            exists_reachable_four_lt_orderOf_of_isCycle hG h1S hzS hz_ord hz_all hc₂
          exact exists_ne_maximalCyclic_of_not_reachable hG hnr hy₁_reach hy₂_reach hy₁_ord hy₂_ord
      · right; left; refine ⟨rfl, ?_⟩
        obtain ⟨x₁, hx₁_reach, hx₁_ord⟩ :=
          exists_reachable_prime_lt_orderOf_of_isCycle hG (by omega) h1S hc₁
        obtain ⟨x₂, hx₂_reach, hx₂_ord⟩ :=
          exists_reachable_prime_lt_orderOf_of_isCycle hG (by omega) h1S hc₂
        exact exists_ne_maximalCyclic_of_not_reachable hG hnr hx₁_reach hx₂_reach hx₁_ord hx₂_ord
  · rintro (⟨hp3, hnot_cyc⟩ | ⟨rfl, M₁, M₂, hne, hM₁, hM₂, hc₁, hc₂⟩ |
      ⟨rfl, ⟨M₁, M₂, hne, hM₁, hM₂, hc₁, hc₂⟩ | ⟨M₁, M₂, _, hM₁, hM₂, hc₁, hc₂, hinf⟩⟩)
    · have hnot_uniq : ¬ ∀ a b : G, orderOf a = p → orderOf b = p →
          Subgroup.zpowers a = Subgroup.zpowers b := fun huniq ↦
        hnot_cyc (isCyclic_of_isPGroup_odd_of_unique_order_prime hp.out (by omega) hG huniq)
      push Not at hnot_uniq
      obtain ⟨a, b, ha_ord, hb_ord, hab_ne⟩ := hnot_uniq
      exact ⟨{1}, isCyclicVertexCutset_singleton_one_of_inf_eq_bot hG
        (M₁ := Subgroup.zpowers a) (M₂ := Subgroup.zpowers b) inferInstance inferInstance
        (by rw [Nat.card_zpowers, ha_ord]; omega) (by rw [Nat.card_zpowers, hb_ord]; omega)
        (inf_zpowers_eq_bot_of_orderOf_eq_prime ha_ord hb_ord hab_ne)⟩
    · have htot3 : ∀ {M : Subgroup G}, 3 < Nat.card M → 3 ≤ Nat.totient (Nat.card M) := by
        intro M hMcard
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hG.to_subgroup M)
        have hk2 : 2 ≤ k := by
          by_contra! hlt
          interval_cases k <;> rw [hk] at hMcard <;> norm_num at hMcard
        rw [hk, Nat.totient_prime_pow Nat.prime_three (by omega : 0 < k)]
        have h3 : 3 ≤ 3 ^ (k - 1) :=
          (by norm_num : 3 = 3 ^ 1) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact isCyclicallySeparable_of_ne_maximalCyclic_totient hG hne hM₁ hM₂
        (htot3 hc₁) (htot3 hc₂)
    · have htot2 : ∀ {M : Subgroup G}, 4 < Nat.card M → 3 ≤ Nat.totient (Nat.card M) := by
        intro M hMcard
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hG.to_subgroup M)
        have hk3 : 3 ≤ k := by
          by_contra! hlt
          interval_cases k <;> rw [hk] at hMcard <;> norm_num at hMcard
        rw [hk, Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k)]
        have h4 : 4 ≤ 2 ^ (k - 1) :=
          (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact isCyclicallySeparable_of_ne_maximalCyclic_totient hG hne hM₁ hM₂
        (htot2 hc₁) (htot2 hc₂)
    · have h4 : ∀ {M : Subgroup G}, 2 < Nat.card M → 4 ≤ Nat.card M := by
        intro M hMcard
        obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hG.to_subgroup M)
        have hk2 : 2 ≤ k := by
          by_contra! hlt
          interval_cases k <;> rw [hk] at hMcard <;> norm_num at hMcard
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
          _ = Nat.card M := hk.symm
      exact ⟨{1}, isCyclicVertexCutset_singleton_one_of_inf_eq_bot hG hM₁.isCyclic hM₂.isCyclic
        (h4 hc₁) (h4 hc₂) hinf⟩

end CyclicSeparability

/-! ### 4. Equality of Vertex Connectivity and Cyclic Vertex Connectivity -/

section ConnectivityEquality

private lemma not_isCyclicallySeparable_powerGraph_quaternionGroup_two_pow (k : ℕ) :
    ¬ (Group.powerGraph (QuaternionGroup (2 ^ k))).IsCyclicallySeparable := by
  set n : ℕ := 2 ^ k
  have hn_pos : 0 < n := pow_pos (by norm_num) _
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hQ_p : IsPGroup 2 (QuaternionGroup n) :=
    IsPGroup.of_card (QuaternionGroup.nat_card_two_pow k)
  rw [isCyclicallySeparable_powerGraph_iff_of_isPGroup hQ_p]
  rintro (⟨hlt, -⟩ | ⟨heq, -⟩ | ⟨-, ⟨M₁, M₂, hne, hM₁, hM₂, hc₁, hc₂⟩ |
      ⟨M₁, M₂, _, hM₁, hM₂, hc₁, hc₂, hinf⟩⟩)
  · omega
  · omega
  · have heq_rot : ∀ {M : Subgroup (QuaternionGroup n)}, Group.IsMaximalCyclicSubgroup M →
        4 < Nat.card M → M = TauCeti.quaternionRotations n := by
      intro M hM hMc
      obtain ⟨g, hg⟩ := exists_generator_of_isCyclic hM.isCyclic
      have hg_ord : 4 < orderOf g := by rwa [← Nat.card_zpowers, hg]
      have hg_mem : g ∈ TauCeti.quaternionRotations n := by
        cases g with
        | a i => exact TauCeti.a_mem_quaternionRotations i
        | xa i => rw [QuaternionGroup.orderOf_xa] at hg_ord; omega
      exact hM.eq_of_le (TauCeti.isCyclic_quaternionRotations n)
        (hg ▸ Subgroup.zpowers_le.mpr hg_mem)
    exact hne ((heq_rot hM₁ hc₁).trans (heq_rot hM₂ hc₂).symm)
  · have hmem_an : ∀ {M : Subgroup (QuaternionGroup n)}, IsCyclic M → 2 < Nat.card M →
        QuaternionGroup.a (n : ZMod (2 * n)) ∈ M := by
      intro M hM hMc
      obtain ⟨g, hg⟩ := exists_generator_of_isCyclic hM
      have hg1 : g ≠ 1 := by
        rintro rfl; rw [Subgroup.zpowers_one_eq_bot] at hg
        rw [← hg, Subgroup.card_bot] at hMc; omega
      have heq_an := (QuaternionGroup.orderOf_eq_two_iff hn_pos.ne').mp
        (orderOf_div_prime_pow hQ_p hg1)
      rw [← heq_an, ← hg]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers g) _
    have han_mem : QuaternionGroup.a (n : ZMod (2 * n)) ∈ M₁ ⊓ M₂ :=
      ⟨hmem_an hM₁.isCyclic hc₁, hmem_an hM₂.isCyclic hc₂⟩
    rw [hinf, Subgroup.mem_bot] at han_mem
    have hord := (QuaternionGroup.orderOf_eq_two_iff hn_pos.ne').mpr rfl
    rw [han_mem, orderOf_one] at hord
    omega

private lemma isMinimumVertexCutset_singleton_one_of_exists_ne_zpowers
    {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    {a b : G} (ha : orderOf a = p) (hb : orderOf b = p)
    (hab : Subgroup.zpowers a ≠ Subgroup.zpowers b) :
    (Group.powerGraph G).IsMinimumVertexCutset ({1} : Set G) := by
  have ha1 : a ≠ 1 := fun h ↦ by rw [h, orderOf_one] at ha; exact hp.out.ne_one ha.symm
  have hb1 : b ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hb; exact hp.out.ne_one hb.symm
  have hcut : (Group.powerGraph G).IsVertexCutset ({1} : Set G) := by
    rw [SimpleGraph.isVertexCutset_iff_exists_not_reachable]
    refine ⟨⟨a, by simp [ha1]⟩, ⟨b, by simp [hb1]⟩, fun hreach ↦ ?_⟩
    have heq := primeOrderSubgroup_eq_of_reachable_induce hG (Set.mem_singleton 1) hreach
    rw [primeOrderSubgroup_eq_zpowers_of_orderOf_eq ha,
      primeOrderSubgroup_eq_zpowers_of_orderOf_eq hb] at heq
    exact hab heq
  refine (SimpleGraph.isMinimumVertexCutset_iff _ _).mpr ⟨hcut, fun T hT ↦ ?_⟩
  have h1T : (1 : G) ∈ T := SimpleGraph.mem_of_isVertexCutset_of_forall_adj
    (fun _ hv ↦ Group.powerGraph_adj_one_left.mpr hv) hT
  rw [Set.encard_singleton]
  exact Set.one_le_encard_iff_nonempty.mpr ⟨1, h1T⟩

private lemma eq_singleton_one_of_isMinimumVertexCutset {G : Type*} [Group G]
    (h1min : (Group.powerGraph G).IsMinimumVertexCutset ({1} : Set G))
    {S : Set G} (hS : (Group.powerGraph G).IsMinimumVertexCutset S) :
    S = {1} := by
  have h1S : (1 : G) ∈ S := SimpleGraph.mem_of_isVertexCutset_of_forall_adj
    (fun _ hv ↦ Group.powerGraph_adj_one_left.mpr hv) hS.isVertexCutset
  have hle : S.encard ≤ 1 := by
    rw [← Set.encard_singleton (1 : G)]
    exact hS.2 {1} h1min.isVertexCutset
  obtain ⟨x, hx⟩ :=
    (Set.encard_le_one_iff_eq.mp hle).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨1, h1S⟩)
  subst hx
  exact (Set.mem_singleton_iff.mp h1S : (1 : G) = x) ▸ rfl

/-- Characterization of finite $p$-groups whose power graph has equal vertex connectivity and
cyclic vertex connectivity. -/
theorem vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_iff_of_isPGroup
    {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) :
    (Group.powerGraph G).vertexConnectivity =
        (Group.powerGraph G).cyclicVertexConnectivity ↔
      (3 < p ∧ ¬ IsCyclic G) ∨
      ((p = 2 ∨ p = 3) ∧
        ∃ M₁ M₂ : Subgroup G, M₁ ≠ M₂ ∧
          Group.IsMaximalCyclicSubgroup M₁ ∧ Group.IsMaximalCyclicSubgroup M₂ ∧
          p < Nat.card M₁ ∧ p < Nat.card M₂ ∧ M₁ ⊓ M₂ = ⊥) := by
  by_cases huniq : ∀ a b : G, orderOf a = p → orderOf b = p →
      Subgroup.zpowers a = Subgroup.zpowers b
  · have hlhs : ¬ (Group.powerGraph G).IsCyclicallySeparable := by
      by_cases hp2 : p = 2
      · subst hp2
        have huniq2 : ∀ x y : G, orderOf x = 2 → orderOf y = 2 → x = y := fun x y hx hy ↦
          Group.eq_of_mem_zpowers_orderOf_two hy (huniq x y hx hy ▸ Subgroup.mem_zpowers x)
            (fun h ↦ by rw [h, orderOf_one] at hx; omega)
        rcases PraegerSocle.isCyclic_or_quaternion_of_unique_involution hG huniq2 with
            hcyc | ⟨m, hm, ⟨e⟩⟩
        · exact powerGraph_eq_top_of_isCyclic_of_isPGroup hG hcyc ▸
            SimpleGraph.not_isCyclicallySeparable_top
        · rw [e.powerGraphIso.isCyclicallySeparable_iff]
          exact not_isCyclicallySeparable_powerGraph_quaternionGroup_two_pow (m - 1)
      · exact powerGraph_eq_top_of_isCyclic_of_isPGroup hG
          (isCyclic_of_isPGroup_odd_of_unique_order_prime hp.out hp2 hG huniq) ▸
          SimpleGraph.not_isCyclicallySeparable_top
    refine ⟨fun heq ↦ absurd heq
      (SimpleGraph.vertexConnectivity_ne_cyclicVertexConnectivity_of_not_isCyclicallySeparable
        hlhs), fun hrhs ↦ False.elim ?_⟩
    rcases hrhs with ⟨hp3, hnot_cyc⟩ | ⟨_, M₁, M₂, _, hM₁, hM₂, hc₁, hc₂, hinf⟩
    · exact hnot_cyc (isCyclic_of_isPGroup_odd_of_unique_order_prime hp.out (by omega) hG huniq)
    · obtain ⟨g₁, hg₁⟩ := exists_generator_of_isCyclic hM₁.isCyclic
      obtain ⟨g₂, hg₂⟩ := exists_generator_of_isCyclic hM₂.isCyclic
      have hp2 := hp.out.two_le
      have hg₁_ne : g₁ ≠ 1 := by
        rintro rfl; rw [Subgroup.zpowers_one_eq_bot] at hg₁
        rw [← hg₁, Subgroup.card_bot] at hc₁; omega
      have hg₂_ne : g₂ ≠ 1 := by
        rintro rfl; rw [Subgroup.zpowers_one_eq_bot] at hg₂
        rw [← hg₂, Subgroup.card_bot] at hc₂; omega
      exact primeOrderSubgroup_ne_of_inf_eq_bot hG hinf
        (hg₁ ▸ Subgroup.mem_zpowers g₁) hg₁_ne (hg₂ ▸ Subgroup.mem_zpowers g₂)
        (huniq _ _ (orderOf_div_prime_pow hG hg₁_ne) (orderOf_div_prime_pow hG hg₂_ne))
  · push Not at huniq
    obtain ⟨a, b, ha, hb, hab⟩ := huniq
    have hnot_cyc : ¬ IsCyclic G := fun ⟨g, hg⟩ ↦
      hab (Group.zpowers_eq_of_mem_zpowers_of_orderOf_eq (hg a) (hg b) (ha.trans hb.symm))
    have h1min := isMinimumVertexCutset_singleton_one_of_exists_ne_zpowers hG ha hb hab
    rw [SimpleGraph.vertexConnectivity_eq_cyclicVertexConnectivity_iff]
    constructor
    · rintro ⟨S, hSmin, hScyc⟩
      have hS1 : S = {1} := eq_singleton_one_of_isMinimumVertexCutset h1min hSmin
      subst hS1
      by_cases hp3 : 3 < p
      · exact Or.inl ⟨hp3, hnot_cyc⟩
      · right
        have hp23 : p = 2 ∨ p = 3 := by have := hp.out.two_le; omega
        refine ⟨hp23, ?_⟩
        obtain ⟨u, v, c₁, c₂, hc₁', hc₂', hnr⟩ :=
          SimpleGraph.isCyclicVertexCutset_iff_exists_cycles.mp hScyc
        have hc₁ : ∃ c : ((Group.powerGraph G).induce ({1} : Set G)ᶜ).Walk u u, c.IsCycle :=
          ⟨c₁, hc₁'⟩
        have hc₂ : ∃ c : ((Group.powerGraph G).induce ({1} : Set G)ᶜ).Walk v v, c.IsCycle :=
          ⟨c₂, hc₂'⟩
        obtain ⟨x₁, hx₁_reach, hx₁_ord⟩ :=
          exists_reachable_prime_lt_orderOf_of_isCycle hG (by omega) (Set.mem_singleton 1) hc₁
        obtain ⟨x₂, hx₂_reach, hx₂_ord⟩ :=
          exists_reachable_prime_lt_orderOf_of_isCycle hG (by omega) (Set.mem_singleton 1) hc₂
        have hx₁_ne1 : x₁.1 ≠ 1 := fun h ↦ x₁.2 (by simp [h])
        have hx₂_ne1 : x₂.1 ≠ 1 := fun h ↦ x₂.2 (by simp [h])
        have hPne : primeOrderSubgroup p x₁.1 ≠ primeOrderSubgroup p x₂.1 := by
          intro hPeq
          set z : G := x₁.1 ^ (orderOf x₁.1 / p)
          have hz_ord : orderOf z = p := orderOf_div_prime_pow hG hx₁_ne1
          have hz1 : z ≠ 1 := fun h ↦ by
            rw [h, orderOf_one] at hz_ord
            exact hp.out.ne_one hz_ord.symm
          have hadj₁ : (Group.powerGraph G).Adj x₁.1 z := Group.powerGraph_adj.mpr
            ⟨fun h ↦ by rw [h, hz_ord] at hx₁_ord; omega,
              Or.inr (primeOrderSubgroup_le_zpowers p x₁.1 (Subgroup.mem_zpowers z))⟩
          have hadj₂ : (Group.powerGraph G).Adj z x₂.1 := Group.powerGraph_adj.mpr
            ⟨fun h ↦ by rw [← h, hz_ord] at hx₂_ord; omega,
              Or.inl (primeOrderSubgroup_le_zpowers p x₂.1 (hPeq ▸ Subgroup.mem_zpowers z))⟩
          have hreach : ((Group.powerGraph G).induce ({1} : Set G)ᶜ).Reachable x₁ x₂ :=
            (SimpleGraph.Adj.reachable (G := (Group.powerGraph G).induce ({1} : Set G)ᶜ)
              (u := x₁) (v := ⟨z, by simp [hz1]⟩) hadj₁).trans
              (SimpleGraph.Adj.reachable (G := (Group.powerGraph G).induce ({1} : Set G)ᶜ)
              (u := ⟨z, by simp [hz1]⟩) (v := x₂) hadj₂)
          exact hnr (hx₁_reach.trans (hreach.trans hx₂_reach.symm))
        obtain ⟨M₁, hM₁_max, hM₁_le⟩ :=
          Group.exists_isMaximalCyclicSubgroup_le (K := Subgroup.zpowers x₁.1) inferInstance
        obtain ⟨M₂, hM₂_max, hM₂_le⟩ :=
          Group.exists_isMaximalCyclicSubgroup_le (K := Subgroup.zpowers x₂.1) inferInstance
        have hinf : M₁ ⊓ M₂ = ⊥ := by
          by_contra hne_bot
          exact hPne (primeOrderSubgroup_eq_of_inf_ne_bot hG hM₁_max.isCyclic hM₂_max.isCyclic
            hne_bot (hM₁_le (Subgroup.mem_zpowers _)) hx₁_ne1
            (hM₂_le (Subgroup.mem_zpowers _)) hx₂_ne1)
        have hM₂_card : p < Nat.card M₂ :=
          lt_of_lt_of_le hx₂_ord (by rw [← Nat.card_zpowers]; exact Subgroup.card_le_of_le hM₂_le)
        have hMne : M₁ ≠ M₂ := fun heq ↦ by
          rw [heq, inf_idem] at hinf
          rw [hinf, Subgroup.card_bot] at hM₂_card
          have := hp.out.two_le; omega
        exact ⟨M₁, M₂, hMne, hM₁_max, hM₂_max,
          lt_of_lt_of_le hx₁_ord (by rw [← Nat.card_zpowers]; exact Subgroup.card_le_of_le hM₁_le),
          hM₂_card, hinf⟩
    · rintro (⟨hp3, -⟩ | ⟨_, M₁, M₂, _, hM₁, hM₂, hc₁, hc₂, hinf⟩)
      · exact ⟨{1}, h1min, isCyclicVertexCutset_singleton_one_of_inf_eq_bot hG
          (M₁ := Subgroup.zpowers a) (M₂ := Subgroup.zpowers b) inferInstance inferInstance
          (by rw [Nat.card_zpowers, ha]; omega) (by rw [Nat.card_zpowers, hb]; omega)
          (inf_zpowers_eq_bot_of_orderOf_eq_prime ha hb hab)⟩
      · have h4 : ∀ {M : Subgroup G}, p < Nat.card M → 4 ≤ Nat.card M := by
          intro M hMcard
          obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hG.to_subgroup M)
          have hp2 := hp.out.two_le
          have hk2 : 2 ≤ k := by
            by_contra! hlt
            interval_cases k
            · rw [pow_zero] at hk; omega
            · rw [pow_one] at hk; omega
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
            _ ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk2
            _ = Nat.card M := hk.symm
        exact ⟨{1}, h1min, isCyclicVertexCutset_singleton_one_of_inf_eq_bot hG
          hM₁.isCyclic hM₂.isCyclic (h4 hc₁) (h4 hc₂) hinf⟩

end ConnectivityEquality

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma isPGroup_zmodFive_prod :
    IsPGroup 5 (Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) := by
  refine IsPGroup.of_card (n := 2) ?_
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  norm_num

private lemma not_isCyclic_zmodFive_prod :
    ¬ IsCyclic (Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) := by
  intro ⟨g, hg⟩
  have h5 : ∀ x : Multiplicative (ZMod 5) × Multiplicative (ZMod 5), x ^ 5 = 1 := by
    rintro ⟨a, b⟩
    ext <;> simp [show (5 : ZMod 5) = 0 by decide]
  have hord : orderOf g ≤ 5 :=
    Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one (h5 g))
  have hcard : Nat.card (Multiplicative (ZMod 5) × Multiplicative (ZMod 5)) = 25 := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hge := orderOf_eq_card_of_forall_mem_zpowers hg
  omega

/-- The power graph of $C_5 \times C_5$ is cyclically separable. -/
theorem isCyclicallySeparable_powerGraph_zmodFive_prod :
    (Group.powerGraph
      (Multiplicative (ZMod 5) × Multiplicative (ZMod 5))).IsCyclicallySeparable := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [isCyclicallySeparable_powerGraph_iff_of_isPGroup isPGroup_zmodFive_prod]
  exact Or.inl ⟨by norm_num, not_isCyclic_zmodFive_prod⟩

/-- The power graph of $C_5 \times C_5$ has equal vertex connectivity and cyclic vertex
connectivity. -/
theorem vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_zmodFive_prod :
    (Group.powerGraph (Multiplicative (ZMod 5) × Multiplicative (ZMod 5))).vertexConnectivity =
      (Group.powerGraph
        (Multiplicative (ZMod 5) × Multiplicative (ZMod 5))).cyclicVertexConnectivity := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_iff_of_isPGroup
    isPGroup_zmodFive_prod]
  exact Or.inl ⟨by norm_num, not_isCyclic_zmodFive_prod⟩

private lemma isPGroup_zmodFour_prod :
    IsPGroup 2 (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)) := by
  refine IsPGroup.of_card (n := 4) ?_
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  norm_num

private lemma exists_disjoint_maximalCyclic_zmodFour_prod :
    ∃ M₁ M₂ : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)),
      M₁ ≠ M₂ ∧ Group.IsMaximalCyclicSubgroup M₁ ∧ Group.IsMaximalCyclicSubgroup M₂ ∧
      2 < Nat.card M₁ ∧ 2 < Nat.card M₂ ∧ M₁ ⊓ M₂ = ⊥ := by
  let e₁ : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) := (Multiplicative.ofAdd 1, 1)
  let e₂ : Multiplicative (ZMod 4) × Multiplicative (ZMod 4) := (1, Multiplicative.ofAdd 1)
  have hpow4 : ∀ x : Multiplicative (ZMod 4) × Multiplicative (ZMod 4), x ^ 4 = 1 := by
    rintro ⟨a, b⟩
    ext <;> simp [show (4 : ZMod 4) = 0 by decide]
  have hcard_le4 : ∀ K : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 4)),
      IsCyclic K → Nat.card K ≤ 4 := by
    intro K hK
    obtain ⟨g, hg⟩ := exists_generator_of_isCyclic hK
    rw [← hg, Nat.card_zpowers]
    exact Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one (hpow4 g))
  have hord4_of : ∀ {x : Multiplicative (ZMod 4) × Multiplicative (ZMod 4)},
      x ^ 2 ≠ 1 → orderOf x = 4 := by
    intro x hx2
    have hdvd : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one (hpow4 x)
    have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    have hpos : 0 < orderOf x := orderOf_pos x
    interval_cases h : orderOf x
    · have h1 : x = 1 := orderOf_eq_one_iff.mp h
      exact absurd (by rw [h1, one_pow]) hx2
    · exact absurd (h ▸ pow_orderOf_eq_one x) hx2
    · exfalso; omega
    · rfl
  have he₁_ord : orderOf e₁ = 4 := hord4_of (by decide)
  have he₂_ord : orderOf e₂ = 4 := hord4_of (by decide)
  have hM₁ : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers e₁) := by
    rw [Group.isMaximalCyclicSubgroup_iff]
    exact ⟨inferInstance, fun K hK hle ↦ Subgroup.eq_of_le_of_card_ge hle
      ((hcard_le4 K hK).trans_eq (by rw [Nat.card_zpowers, he₁_ord]))⟩
  have hM₂ : Group.IsMaximalCyclicSubgroup (Subgroup.zpowers e₂) := by
    rw [Group.isMaximalCyclicSubgroup_iff]
    exact ⟨inferInstance, fun K hK hle ↦ Subgroup.eq_of_le_of_card_ge hle
      ((hcard_le4 K hK).trans_eq (by rw [Nat.card_zpowers, he₂_ord]))⟩
  have hinf : Subgroup.zpowers e₁ ⊓ Subgroup.zpowers e₂ = ⊥ := by
    ext ⟨x, y⟩
    simp only [Subgroup.mem_inf, Subgroup.mem_zpowers_iff, Subgroup.mem_bot, Prod.ext_iff,
      Prod.fst_one, Prod.snd_one]
    constructor
    · rintro ⟨⟨k, hk1, hk2⟩, ⟨l, hl1, hl2⟩⟩
      exact ⟨hl1.symm.trans (by simp [e₂]), hk2.symm.trans (by simp [e₁])⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have hne : Subgroup.zpowers e₁ ≠ Subgroup.zpowers e₂ := by
    intro heq
    have hmem : e₁ ∈ Subgroup.zpowers e₁ ⊓ Subgroup.zpowers e₂ :=
      ⟨Subgroup.mem_zpowers e₁, heq ▸ Subgroup.mem_zpowers e₁⟩
    rw [hinf, Subgroup.mem_bot] at hmem
    rw [hmem, orderOf_one] at he₁_ord
    omega
  exact ⟨Subgroup.zpowers e₁, Subgroup.zpowers e₂, hne, hM₁, hM₂,
    by rw [Nat.card_zpowers, he₁_ord]; norm_num,
    by rw [Nat.card_zpowers, he₂_ord]; norm_num, hinf⟩

/-- The power graph of $C_4 \times C_4$ is cyclically separable. -/
theorem isCyclicallySeparable_powerGraph_zmodFour_prod :
    (Group.powerGraph
      (Multiplicative (ZMod 4) × Multiplicative (ZMod 4))).IsCyclicallySeparable := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isCyclicallySeparable_powerGraph_iff_of_isPGroup isPGroup_zmodFour_prod]
  exact Or.inr (Or.inr ⟨rfl, Or.inr exists_disjoint_maximalCyclic_zmodFour_prod⟩)

/-- The power graph of $C_4 \times C_4$ has equal vertex connectivity and cyclic vertex
connectivity. -/
theorem vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_zmodFour_prod :
    (Group.powerGraph (Multiplicative (ZMod 4) × Multiplicative (ZMod 4))).vertexConnectivity =
      (Group.powerGraph
        (Multiplicative (ZMod 4) × Multiplicative (ZMod 4))).cyclicVertexConnectivity := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [vertexConnectivity_eq_cyclicVertexConnectivity_powerGraph_iff_of_isPGroup
    isPGroup_zmodFour_prod]
  exact Or.inr ⟨Or.inl rfl, exists_disjoint_maximalCyclic_zmodFour_prod⟩

/-- The power graph of the quaternion group $Q_8$ is not cyclically separable. -/
theorem not_isCyclicallySeparable_powerGraph_quaternionGroup_two :
    ¬ (Group.powerGraph (QuaternionGroup 2)).IsCyclicallySeparable :=
  not_isCyclicallySeparable_powerGraph_quaternionGroup_two_pow 1

/-- The vertex connectivity and cyclic vertex connectivity of the power graph of $Q_8$ are
distinct. -/
theorem vertexConnectivity_ne_cyclicVertexConnectivity_powerGraph_quaternionGroup_two :
    (Group.powerGraph (QuaternionGroup 2)).vertexConnectivity ≠
      (Group.powerGraph (QuaternionGroup 2)).cyclicVertexConnectivity :=
  SimpleGraph.vertexConnectivity_ne_cyclicVertexConnectivity_of_not_isCyclicallySeparable
    not_isCyclicallySeparable_powerGraph_quaternionGroup_two

end Witnesses

end Papers.arxiv_2504_00571
