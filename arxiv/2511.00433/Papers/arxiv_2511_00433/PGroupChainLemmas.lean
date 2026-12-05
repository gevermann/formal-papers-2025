module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Ballal, Tushar Halder, "On Posets of
   Classes of Automorphic Subgroups of Finite Groups", arXiv:2511.00433,
   https://arxiv.org/abs/2511.00433. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00433.Defs
public import PaperLib.GroupTheory.PGroup.NormalAbelian
public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import PaperLib.GroupTheory.SpecificGroups.QuaternionSubgroup
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Tactic.TFAE
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Prerequisite $p$-Group Lemmas for the Chain Characterization of $\mathrm{AutCl}(G)$

This module formalizes the two classical finite $p$-group results used in the characterization of
finite groups whose poset $\mathrm{AutCl}(G)$ of automorphic subgroup classes is a chain:

1. The Burnside–Suzuki equivalence on nontrivial finite $p$-groups between having every abelian
   subgroup cyclic, having a unique subgroup of order $p$, and being either cyclic or isomorphic
   to a generalized quaternion group $Q_{2^{n-2}}$ ($n \ge 3$).
2. Suzuki's quadratic bound $2n \le a(a + 1)$ for a maximal (or maximal-order) normal abelian
   subgroup of order $p^a$ in a finite $p$-group of order $p^n$.

## Source correspondence

* `main.tex` (`arXiv:2511.00433v1`):
  * Section 3, Theorem 3.1: `IsPGroup.tfae_forall_isCyclic_of_isMulCommutative`,
    `IsPGroup.forall_isCyclic_of_isMulCommutative_iff_existsUnique_card`,
    `IsPGroup.existsUnique_card_iff_isCyclic_or_quaternion`.
  * Section 3, Theorem 3.2: `IsPGroup.two_mul_le_mul_succ_of_isMaximal_normal_abelian`,
    `IsPGroup.two_mul_le_mul_succ_of_maxCard_normal_abelian`.

All proofs use only standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2511_00433

/-! ### 1. Unique Subgroup of Order $p$ Characterization on Finite $p$-Groups -/

section UniquePrimeSubgroup

private lemma isMulCommutative_sup_of_le_center {G : Type*} [Group G]
    {H K : Subgroup G} (hH : H ≤ Subgroup.center G) (hK : IsMulCommutative ↥K) :
    IsMulCommutative ↥(H ⊔ K) := by
  have : H.Normal := Subgroup.normal_of_le_center hH
  refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext ?_⟩⟩
  rw [sup_comm] at hx hy
  change x ∈ ((K ⊔ H : Subgroup G) : Set G) at hx
  change y ∈ ((K ⊔ H : Subgroup G) : Set G) at hy
  rw [Subgroup.mul_normal K H] at hx hy
  rcases Set.mem_mul.mp hx with ⟨k₁, hk₁, h₁, hh₁, rfl⟩
  rcases Set.mem_mul.mp hy with ⟨k₂, hk₂, h₂, hh₂, rfl⟩
  have h1c := Subgroup.mem_center_iff.mp (hH hh₁)
  have h2c := Subgroup.mem_center_iff.mp (hH hh₂)
  have hk : k₁ * k₂ = k₂ * k₁ :=
    congrArg Subtype.val (@mul_comm' ↥K _ hK ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩)
  calc k₁ * h₁ * (k₂ * h₂) = k₁ * k₂ * (h₁ * h₂) := by
        rw [mul_assoc, ← mul_assoc h₁, ← h1c k₂, mul_assoc, ← mul_assoc]
    _ = k₂ * k₁ * (h₂ * h₁) := by rw [hk, h1c h₂]
    _ = k₂ * h₂ * (k₁ * h₁) := by
        rw [mul_assoc, ← mul_assoc k₁, h2c k₁, mul_assoc, ← mul_assoc]

private lemma existsUnique_card_eq_prime_of_forall_isMulCommutative_isCyclic
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] [Nontrivial G]
    (hG : IsPGroup p G) (h1 : ∀ A : Subgroup G, IsMulCommutative ↥A → IsCyclic ↥A) :
    ∃! H : Subgroup G, Nat.card ↥H = p := by
  obtain ⟨H₀, hH₀_le, -, hH₀_card⟩ :=
    hG.exists_le_inf_center_card_eq_prime (N := ⊤) top_ne_bot
  refine ⟨H₀, hH₀_card, fun K hK_card ↦ ?_⟩
  have hK_cyc : IsCyclic ↥K := isCyclic_of_prime_card hK_card
  have hA_cyc : IsCyclic ↥(H₀ ⊔ K) :=
    h1 _ (isMulCommutative_sup_of_le_center (hH₀_le.trans inf_le_right) hK_cyc.isMulCommutative)
  have hsub_eq : H₀.subgroupOf (H₀ ⊔ K) = K.subgroupOf (H₀ ⊔ K) :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr <| by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv,
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv, hH₀_card, hK_card]
  ext x
  exact ⟨fun hx ↦ (SetLike.ext_iff.mp hsub_eq ⟨x, Subgroup.mem_sup_right hx⟩).mpr hx,
    fun hx ↦ (SetLike.ext_iff.mp hsub_eq ⟨x, Subgroup.mem_sup_left hx⟩).mp hx⟩

private lemma isCyclic_of_isMulCommutative_of_existsUnique_card
    {p : ℕ} [Fact p.Prime] {Q : Type*} [Group Q] [Finite Q]
    (hQ : IsPGroup p Q) (hQcomm : IsMulCommutative Q)
    (huniq : ∃! H : Subgroup Q, Nat.card ↥H = p) : IsCyclic Q := by
  have hp : p.Prime := Fact.out
  obtain ⟨H₀, hH₀_card, hH₀_uniq⟩ := huniq
  have hH₀_nt : Nontrivial ↥H₀ := Finite.one_lt_card_iff_nontrivial.mp (hH₀_card ▸ hp.one_lt)
  obtain ⟨x₀, hx₀⟩ := exists_ne (1 : ↥H₀)
  have hQ_nt : Nontrivial Q := ⟨⟨x₀.1, 1, fun h ↦ hx₀ (Subtype.ext h)⟩⟩
  obtain ⟨a, ha_max⟩ := Finite.exists_max (fun x : Q ↦ orderOf x)
  obtain ⟨m, ha_ord⟩ := hQ.exists_orderOf_eq_pow a
  have hm_pos : 1 ≤ m := by
    obtain ⟨g, hg⟩ := exists_ne (1 : Q)
    have hp_le := (Nat.le_of_dvd (orderOf_pos g) (hQ.dvd_orderOf hg)).trans (ha_max g)
    by_contra hm0; rw [show m = 0 by omega, pow_zero] at ha_ord
    have := hp.two_le; omega
  have hpow_a : ∀ g : Q, g ^ orderOf a = 1 := fun g ↦ by
    obtain ⟨j, hj⟩ := hQ.exists_orderOf_eq_pow g
    have hjm : j ≤ m := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hj ▸ ha_ord ▸ ha_max g)
    exact orderOf_dvd_iff_pow_eq_one.mp (hj ▸ ha_ord ▸ pow_dvd_pow p hjm)
  have hmem_H₀ : ∀ z : Q, z ^ p = 1 → z ≠ 1 → z ∈ H₀ := fun z hzp hz1 ↦ by
    dsimp only at hH₀_uniq
    have hzp_eq := hH₀_uniq (Subgroup.zpowers z)
      (by rw [Nat.card_zpowers, orderOf_eq_prime_iff.mpr ⟨hzp, hz1⟩])
    exact hzp_eq ▸ Subgroup.mem_zpowers z
  let b : Q := a ^ p ^ (m - 1)
  have hb_pow : b ^ p = 1 := by
    dsimp [b]; rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hm_pos, ← ha_ord, pow_orderOf_eq_one]
  have hb_ne : b ≠ 1 := fun h1 ↦ by
    have hdvd := orderOf_dvd_of_pow_eq_one h1; rw [ha_ord] at hdvd
    have := Nat.le_of_dvd (pow_pos hp.pos _) hdvd
    have := Nat.pow_lt_pow_right hp.one_lt (show m - 1 < m by omega); omega
  have hH₀_le : H₀ ≤ Subgroup.zpowers a := by
    rw [← hH₀_uniq (Subgroup.zpowers b)
      (by dsimp only; rw [Nat.card_zpowers, orderOf_eq_prime_iff.mpr ⟨hb_pow, hb_ne⟩]),
      Subgroup.zpowers_le]
    exact pow_mem (Subgroup.mem_zpowers a) _
  let Z : Subgroup Q := Subgroup.zpowers a
  suffices hZ_top : Z = ⊤ from isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, hZ_top⟩
  by_contra hZ_ne
  have : Z.Normal := ⟨fun n hn g ↦ by simpa [hQcomm.is_comm.comm g n] using hn⟩
  have hQZ_nt : Nontrivial (Q ⧸ Z) := QuotientGroup.nontrivial_iff.mpr hZ_ne
  obtain ⟨q, -, hq_ord⟩ :=
    (hQ.to_quotient Z).exists_mem_inf_center_orderOf_eq_prime (N := ⊤) top_ne_bot
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hx_notMem : x ∉ Z := fun hx ↦ by
    have hq1 : (x : Q ⧸ Z) = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [hq1, orderOf_one] at hq_ord; exact hp.ne_one hq_ord.symm
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp <|
    (QuotientGroup.eq_one_iff (N := Z) (x ^ p)).mp
      (by rw [QuotientGroup.mk_pow, ← hq_ord, pow_orderOf_eq_one])
  have hak_one : a ^ (k * (p ^ (m - 1) : ℕ)) = 1 := by
    calc a ^ (k * (p ^ (m - 1) : ℕ)) = (a ^ k) ^ (p ^ (m - 1)) := by rw [← zpow_natCast, zpow_mul]
      _ = x ^ orderOf a := by rw [hk, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hm_pos, ha_ord]
      _ = 1 := hpow_a x
  have hdvd_k : (p : ℤ) ∣ k := by
    have h1 := orderOf_dvd_iff_zpow_eq_one.mpr hak_one
    rw [ha_ord, show p ^ m = p * p ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel hm_pos],
      Nat.cast_mul] at h1
    exact Int.dvd_of_mul_dvd_mul_right (Int.natCast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)) h1
  obtain ⟨r, rfl⟩ := hdvd_k
  let y : Q := x * a ^ (-r)
  have hy_notMem : y ∉ Z := fun hy ↦ hx_notMem <| by
    simpa [y, mul_assoc, ← zpow_add] using mul_mem hy (Subgroup.zpow_mem_zpowers a r)
  have hy_pow : y ^ p = 1 := by
    rw [show y = x * a ^ (-r) from rfl,
      (show Commute x (a ^ (-r)) from hQcomm.is_comm.comm x (a ^ (-r))).mul_pow,
      ← hk, ← zpow_natCast, ← zpow_mul, ← zpow_add,
      show (p : ℤ) * r + -r * (p : ℤ) = 0 by ring, zpow_zero]
  exact hy_notMem (hH₀_le (hmem_H₀ y hy_pow fun hy1 ↦ hy_notMem (hy1 ▸ Z.one_mem)))

private lemma forall_isMulCommutative_isCyclic_of_existsUnique_card
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    (huniq : ∃! H : Subgroup G, Nat.card ↥H = p) :
    ∀ A : Subgroup G, IsMulCommutative ↥A → IsCyclic ↥A := by
  intro A hA
  rcases subsingleton_or_nontrivial ↥A with _ | _
  · exact isCyclic_of_subsingleton
  · have hA_p := hG.to_subgroup A
    obtain ⟨H₀, -, -, hH₀⟩ := hA_p.exists_le_inf_center_card_eq_prime (N := ⊤) top_ne_bot
    obtain ⟨G₀, -, hG₀_uniq⟩ := huniq
    dsimp only at hG₀_uniq
    refine isCyclic_of_isMulCommutative_of_existsUnique_card hA_p hA ⟨H₀, hH₀, fun K hK ↦ ?_⟩
    have hcard : ∀ L : Subgroup ↥A, Nat.card ↥(L.map A.subtype) = Nat.card ↥L := fun L ↦
      (Nat.card_congr (Subgroup.equivMapOfInjective L A.subtype Subtype.val_injective).toEquiv).symm
    exact Subgroup.map_subtype_inj.mp
      ((hG₀_uniq _ (by rw [hcard, hK])).trans (hG₀_uniq _ (by rw [hcard, hH₀])).symm)

private lemma exists_pow_mul_not_dvd {p : ℕ} (hp : p.Prime) :
    ∀ d : ℕ, 0 < d → ∃ s c : ℕ, ¬ p ∣ c ∧ d = p ^ s * c := fun d ↦ by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    by_cases hpd : p ∣ d
    · obtain ⟨d', rfl⟩ := hpd
      have hd'_pos := Nat.pos_of_mul_pos_left hd
      obtain ⟨s, c, hpc, rfl⟩ := ih d' (lt_mul_of_one_lt_left hd'_pos hp.one_lt) hd'_pos
      exact ⟨s + 1, c, hpc, by rw [pow_succ', mul_assoc]⟩
    · exact ⟨0, d, hpd, by simp⟩

private lemma two_le_of_zmod_pow_eq_one_ne_one {p k : ℕ} [hp : Fact p.Prime]
    {u₀ : ZMod (p ^ k)} (hu_pow : u₀ ^ p = 1) (hu_ne : u₀ ≠ 1) : 2 ≤ k := by
  by_contra hk
  rcases show k = 0 ∨ k = 1 by omega with rfl | rfl
  · have : Subsingleton (ZMod (p ^ 0)) := Finite.card_le_one_iff_subsingleton.mp (by simp)
    exact hu_ne (Subsingleton.elim _ _)
  · have : Fact (Nat.Prime (p ^ 1)) := by simpa using hp
    have hpow1 : u₀ ^ (p ^ 1) = 1 := by simpa only [pow_one] using hu_pow
    exact hu_ne ((ZMod.pow_card u₀).symm.trans hpow1)

private lemma prime_dvd_val_sub_one_of_pow_eq_one {p k : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k)
    {u₀ : ZMod (p ^ k)} (hu_pow : u₀ ^ p = 1) : p ∣ (u₀ - 1).val := by
  let f : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  have hf_eq : f u₀ = 1 := by rw [← ZMod.pow_card (f u₀), ← map_pow, hu_pow, map_one]
  refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
  rw [← map_natCast f, ZMod.natCast_zmod_val, map_sub, map_one, hf_eq, sub_self]

private lemma zmod_odd_prime_pow_sum_eq_prime {p k : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {u₀ e : ZMod (p ^ k)} (hu_pow : u₀ ^ p = 1) (hu_ne : u₀ ≠ 1)
    (he_ann : (u₀ - 1) * e = 0) :
    ∃ j : ZMod (p ^ k), j * (∑ t ∈ Finset.range p, u₀ ^ t) + e = 0 := by
  have hk2 : 2 ≤ k := two_le_of_zmod_pow_eq_one_ne_one hu_pow hu_ne
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  set d : ℕ := (u₀ - 1).val
  have hd_pos : 0 < d := ZMod.val_pos.mpr (sub_ne_zero.mpr hu_ne)
  have hd_lt : d < p ^ k := ZMod.val_lt _
  have hpd : p ∣ d := prime_dvd_val_sub_one_of_pow_eq_one (by omega) hu_pow
  obtain ⟨s, c, hpc, hd_eq⟩ := exists_pow_mul_not_dvd hp.out d hd_pos
  have hs1 : 1 ≤ s := by
    by_contra hs0; rw [show s = 0 by omega, pow_zero, one_mul] at hd_eq; exact hpc (hd_eq ▸ hpd)
  have hs_lt : s < k := by
    have hc_pos : 0 < c := by by_contra hc0; rw [show c = 0 by omega, mul_zero] at hd_eq; omega
    exact (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp
      (lt_of_le_of_lt (hd_eq ▸ Nat.le_mul_of_pos_right _ hc_pos) hd_lt)
  have hnot_fac : ∀ m < p, ¬ p ∣ m.factorial := fun m ↦ by
    induction m with
    | zero => simp [hp.out.ne_one]
    | succ m ih =>
      intro hm h; exact (hp.out.dvd_mul.mp h).elim
        (fun h1 ↦ by have := Nat.le_of_dvd (Nat.succ_pos m) h1; omega) (ih (by omega))
  have hs_ge : k - 1 ≤ s := by
    by_contra hs_not
    have hsk : s + 2 ≤ k := by omega
    have hk_dvd_sub : p ^ k ∣ (1 + d) ^ p - 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow,
        show ((1 + d : ℕ) : ZMod (p ^ k)) = u₀ by push_cast; rw [ZMod.natCast_zmod_val]; ring,
        hu_pow, Nat.cast_one, sub_self]
    have hbinom : (1 + d) ^ p = 1 + p * d + ∑ i ∈ Finset.Ico 2 (p + 1), d ^ i * p.choose i := by
      rw [add_comm 1 d, add_pow, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < p + 1),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < p + 1)]
      simp [add_assoc, mul_comm]
    have hR_dvd : p ^ (s + 2) ∣ ∑ i ∈ Finset.Ico 2 (p + 1), d ^ i * p.choose i := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      have hdi : p ^ (s * i) ∣ d ^ i := by rw [hd_eq, mul_pow, ← pow_mul]; exact dvd_mul_right _ _
      by_cases hip : i = p
      · exact (pow_dvd_pow p (by rw [hip]; nlinarith)).trans (hdi.trans (dvd_mul_right _ _))
      · have hilt : i < p := by omega
        have hch : p ∣ p.choose i := by
          have hpfac : p ∣ p.factorial := Nat.dvd_factorial hp.out.pos le_rfl
          rw [← Nat.choose_mul_factorial_mul_factorial hilt.le] at hpfac
          exact ((hp.out.dvd_mul.mp hpfac).resolve_right (hnot_fac (p - i) (by omega))
            |> hp.out.dvd_mul.mp).resolve_right (hnot_fac i hilt)
        exact (pow_dvd_pow p (by nlinarith)).trans
          ((pow_succ p (s * i)).symm ▸ mul_dvd_mul hdi hch)
    have hpd_dvd : p ^ (s + 2) ∣ p * d := by
      have hsub_eq : (1 + d) ^ p - 1 = p * d + ∑ i ∈ Finset.Ico 2 (p + 1), d ^ i * p.choose i := by
        rw [hbinom]; omega
      exact (Nat.dvd_add_left hR_dvd).mp (hsub_eq ▸ (pow_dvd_pow p hsk).trans hk_dvd_sub)
    have hpd_dvd' : p ^ (s + 1) * p ∣ p ^ (s + 1) * c := by
      calc p ^ (s + 1) * p = p ^ (s + 2) := (pow_succ p (s + 1)).symm
        _ ∣ p * d := hpd_dvd
        _ = p ^ (s + 1) * c := by rw [hd_eq, ← mul_assoc, ← pow_succ']
    exact hpc (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.out.pos _) hpd_dvd')
  have hpk1_dvd_d : p ^ (k - 1) ∣ d := hd_eq ▸ dvd_mul_of_dvd_left (pow_dvd_pow p hs_ge) c
  have hpe : p ∣ e.val := by
    have h0 : ((d * e.val : ℕ) : ZMod (p ^ k)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; exact he_ann
    have hs_eq : s = k - 1 := by omega
    have hdvd' : p ^ (k - 1) * p ∣ p ^ (k - 1) * (c * e.val) := by
      calc p ^ (k - 1) * p = p ^ k := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ∣ d * e.val := (ZMod.natCast_eq_zero_iff _ _).mp h0
        _ = p ^ (k - 1) * (c * e.val) := by rw [hd_eq, hs_eq, mul_assoc]
    exact (hp.out.dvd_mul.mp
      (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.out.pos _) hdvd')).resolve_left hpc
  have hsq0 : (u₀ - 1) ^ 2 = 0 := by
    have h2 : p ^ k ∣ d ^ 2 := (pow_dvd_pow p (by omega : k ≤ 2 * (k - 1))).trans
      (by rw [mul_comm 2 (k - 1), pow_mul]; exact pow_dvd_pow_of_dvd hpk1_dvd_d 2)
    simpa [d, ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff _ _).mpr h2
  have hu_pow_lin : ∀ t : ℕ, u₀ ^ t = 1 + (t : ZMod (p ^ k)) * (u₀ - 1) := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      calc u₀ ^ (t + 1) = u₀ ^ t * (1 + (u₀ - 1)) := by rw [pow_succ]; ring
        _ = 1 + ((t + 1 : ℕ) : ZMod (p ^ k)) * (u₀ - 1) +
            (t : ZMod (p ^ k)) * (u₀ - 1) ^ 2 := by rw [ih]; push_cast; ring
        _ = 1 + ((t + 1 : ℕ) : ZMod (p ^ k)) * (u₀ - 1) := by rw [hsq0, mul_zero, add_zero]
  have hp_dvd_sum : p ∣ ∑ t ∈ Finset.range p, t := by
    have h2sum : p ∣ 2 * ∑ t ∈ Finset.range p, t := by
      rw [mul_comm, Finset.sum_range_id_mul_two p]; exact dvd_mul_right p (p - 1)
    exact (hp.out.dvd_mul.mp h2sum).resolve_left
      fun h2p ↦ by have := Nat.le_of_dvd (by decide) h2p; omega
  obtain ⟨q, hq⟩ := hp_dvd_sum
  have hsum_zero : (∑ t ∈ Finset.range p, (t : ZMod (p ^ k))) * (u₀ - 1) = 0 := by
    have hnat : p ^ k ∣ (∑ t ∈ Finset.range p, t) * d := by
      rw [hq, mul_assoc, show p ^ k = p * p ^ (k - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
      exact mul_dvd_mul_left p (dvd_mul_of_dvd_right hpk1_dvd_d q)
    simpa [d, Nat.cast_sum, ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff _ _).mpr hnat
  have hS : ∑ t ∈ Finset.range p, u₀ ^ t = (p : ZMod (p ^ k)) := by
    simp_rw [hu_pow_lin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, ← Finset.sum_mul, hsum_zero, add_zero]
  obtain ⟨r, hr⟩ := hpe
  exact ⟨-(r : ZMod (p ^ k)), by rw [hS, ← ZMod.natCast_zmod_val e, hr, Nat.cast_mul]; ring⟩

private lemma zmod_two_pow_unit_sq_eq_one {k : ℕ}
    {u₀ e : ZMod (2 ^ k)} (hu_pow : u₀ ^ 2 = 1) (hu_ne : u₀ ≠ 1)
    (he_ann : (u₀ - 1) * e = 0) (h_no : ∀ j : ZMod (2 ^ k), j * (1 + u₀) + e ≠ 0) :
    2 ≤ k ∧ u₀ = -1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk2 : 2 ≤ k := two_le_of_zmod_pow_eq_one_ne_one hu_pow hu_ne
  by_cases hk2_eq : k = 2
  · subst hk2_eq; refine ⟨le_rfl, ?_⟩; clear e he_ann h_no; revert u₀ hu_pow hu_ne; decide
  have hk3 : 3 ≤ k := by omega
  have hk_pow_split : 2 * 2 ^ (k - 2) = 2 ^ (k - 1) := by
    rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
  set d : ℕ := (u₀ - 1).val
  have hd_pos : 0 < d := ZMod.val_pos.mpr (sub_ne_zero.mpr hu_ne)
  have hd_lt : d < 2 ^ k := ZMod.val_lt _
  obtain ⟨m, hm_eq⟩ := prime_dvd_val_sub_one_of_pow_eq_one (by omega) hu_pow
  change d = 2 * m at hm_eq
  have hm_lt : m < 2 ^ (k - 1) := by
    have : 2 * m < 2 * 2 ^ (k - 1) := by
      rw [← hm_eq, ← pow_succ', Nat.sub_add_cancel (by omega)]; exact hd_lt
    omega
  have hd_mul : 2 ^ k ∣ d * (d + 2) := (ZMod.natCast_eq_zero_iff _ _).mp <| by
    push_cast; rw [ZMod.natCast_zmod_val]; linear_combination hu_pow
  have h2k : 2 ^ k = 4 * 2 ^ (k - 2) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk2, pow_add]
    ring
  have hmul_div : 2 ^ (k - 2) ∣ m * (m + 1) := by
    rw [hm_eq, show 2 * m * (2 * m + 2) = 4 * (m * (m + 1)) by ring, h2k] at hd_mul
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) hd_mul
  refine ⟨hk2, ?_⟩
  by_cases hm2 : 2 ∣ m
  · have hm1_odd : ¬ 2 ∣ m + 1 := by omega
    obtain ⟨q, hq⟩ := ((Nat.prime_two.coprime_iff_not_dvd.mpr hm1_odd).pow_left
      (k - 2)).dvd_of_dvd_mul_right hmul_div
    have hm_lt2 : m < 2 * 2 ^ (k - 2) := hk_pow_split.symm ▸ hm_lt
    have hm_pos : 0 < m := by omega
    have hq1 : q = 1 := by nlinarith [pow_pos (by decide : 0 < 2) (k - 2)]
    have hd_val : d = 2 ^ (k - 1) := by rw [hm_eq, hq, hq1, mul_one, hk_pow_split]
    have hu1 : u₀ - 1 = ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) := by
      rw [← ZMod.natCast_zmod_val (u₀ - 1)]; change (d : ZMod (2 ^ k)) = _; rw [hd_val]
    have h2e : 2 ∣ e.val := by
      have h0 : ((2 ^ (k - 1) * e.val : ℕ) : ZMod (2 ^ k)) = 0 := by
        rw [Nat.cast_mul, ← hu1, ZMod.natCast_zmod_val]; exact he_ann
      have hdvd' : 2 ^ (k - 1) * 2 ∣ 2 ^ (k - 1) * e.val := by
        calc 2 ^ (k - 1) * 2 = 2 ^ k := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          _ ∣ 2 ^ (k - 1) * e.val := (ZMod.natCast_eq_zero_iff _ _).mp h0
      exact Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0 < 2) (k - 1)) hdvd'
    obtain ⟨r, hr⟩ := h2e
    let v := ZMod.unitOfCoprime (m + 1)
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hm1_odd).symm.pow_right k)
    have hsum_eq : 1 + u₀ = 2 * (v : ZMod (2 ^ k)) := by
      have h1u : 1 + u₀ = ((2 + d : ℕ) : ZMod (2 ^ k)) := by
        push_cast [d, ZMod.natCast_zmod_val]; ring
      rw [h1u, hm_eq, show 2 + 2 * m = 2 * (m + 1) by ring, Nat.cast_mul, Nat.cast_ofNat,
        ZMod.coe_unitOfCoprime]
    exfalso; apply h_no (-(r : ZMod (2 ^ k)) * ((v⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)))
    rw [hsum_eq, ← ZMod.natCast_zmod_val e, hr, Nat.cast_mul]
    calc -(r : ZMod (2 ^ k)) * ((v⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) *
          (2 * (v : ZMod (2 ^ k))) + (2 : ZMod (2 ^ k)) * (r : ZMod (2 ^ k))
        = -(2 : ZMod (2 ^ k)) * (r : ZMod (2 ^ k)) *
            (((v⁻¹ : (ZMod (2 ^ k))ˣ) : ZMod (2 ^ k)) * (v : ZMod (2 ^ k))) +
          (2 : ZMod (2 ^ k)) * (r : ZMod (2 ^ k)) := by ring
      _ = 0 := by rw [Units.inv_mul v]; ring
  · obtain ⟨q, hq⟩ := ((Nat.prime_two.coprime_iff_not_dvd.mpr hm2).pow_left
      (k - 2)).dvd_of_dvd_mul_left hmul_div
    have hm1_lt2 : m + 1 ≤ 2 * 2 ^ (k - 2) := hk_pow_split ▸ hm_lt
    have hq_pos : 0 < q := by nlinarith
    have hq_le : q ≤ 2 := by nlinarith [pow_pos (by decide : 0 < 2) (k - 2)]
    rcases show q = 1 ∨ q = 2 by omega with rfl | rfl
    · have hd2 : d + 2 = 2 ^ (k - 1) := by
        rw [hm_eq, show 2 * m + 2 = 2 * (m + 1) by ring, hq, mul_one, hk_pow_split]
      have hu_add : 1 + u₀ = ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) := by
        rw [← hd2, Nat.cast_add, Nat.cast_ofNat]; push_cast [d, ZMod.natCast_zmod_val]; ring
      have hu_sub : u₀ - 1 = ((2 * (2 ^ (k - 2) - 1) : ℕ) : ZMod (2 ^ k)) := by
        have h2le : 2 ≤ 2 ^ (k - 1) :=
          (show 2 = 2 ^ 1 from rfl) ▸ Nat.pow_le_pow_right (by decide) (by omega)
        have hnat : 2 * (2 ^ (k - 2) - 1) + 2 = 2 ^ (k - 1) := by
          rw [mul_tsub, mul_one, hk_pow_split]; omega
        calc u₀ - 1 = (1 + u₀) - 2 := by ring
          _ = ((2 * (2 ^ (k - 2) - 1) : ℕ) : ZMod (2 ^ k)) := by
              rw [hu_add, ← hnat, Nat.cast_add, Nat.cast_ofNat]; ring
      have hodd_sub : ¬ 2 ∣ 2 ^ (k - 2) - 1 := by
        have : 2 ∣ 2 ^ (k - 2) := dvd_pow_self 2 (by omega : k - 2 ≠ 0)
        have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by omega); omega
      have hdvd_e : 2 ^ (k - 1) ∣ e.val := by
        have h0 : ((2 * (2 ^ (k - 2) - 1) * e.val : ℕ) : ZMod (2 ^ k)) = 0 := by
          rw [Nat.cast_mul, ← hu_sub, ZMod.natCast_zmod_val]; exact he_ann
        have hdvd' : 2 * 2 ^ (k - 1) ∣ 2 * ((2 ^ (k - 2) - 1) * e.val) := by
          calc 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            _ ∣ 2 * (2 ^ (k - 2) - 1) * e.val := (ZMod.natCast_eq_zero_iff _ _).mp h0
            _ = 2 * ((2 ^ (k - 2) - 1) * e.val) := mul_assoc _ _ _
        exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hodd_sub).pow_left
          (k - 1)).dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd')
      obtain ⟨r, hr⟩ := hdvd_e
      exfalso; apply h_no (-(r : ZMod (2 ^ k)))
      rw [hu_add, ← ZMod.natCast_zmod_val e, hr, Nat.cast_mul]; ring
    · have hd2 : d + 2 = 2 ^ k := by
        rw [hm_eq, show 2 * m + 2 = 2 * (m + 1) by ring, hq, ← mul_assoc,
          show 2 * 2 ^ (k - 2) * 2 = 2 ^ k by
            rw [hk_pow_split, mul_comm, ← pow_succ', Nat.sub_add_cancel (by omega)]]
      have hcast : ((d + 2 : ℕ) : ZMod (2 ^ k)) = 0 := by rw [hd2, ZMod.natCast_self]
      push_cast [d, ZMod.natCast_zmod_val] at hcast
      linear_combination hcast

private theorem existsUnique_subgroup_card_eq_prime_iff
    {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P] [Nontrivial P] (hP : IsPGroup p P) :
    (∃! H : Subgroup P, Nat.card ↥H = p) ↔
      IsCyclic P ∨ (p = 2 ∧ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (P ≃* QuaternionGroup (2 ^ k))) := by
  have hp : p.Prime := Fact.out
  refine ⟨fun huniq ↦ ?_, ?_⟩
  · have hA_cyc_all := forall_isMulCommutative_isCyclic_of_existsUnique_card hP huniq
    obtain ⟨A, hAnorm, hAcomm, hAcent⟩ := hP.exists_normal_isMulCommutative_centralizer_eq_self
    have hA_ne_bot : A ≠ ⊥ := fun hbot ↦ by
      have htop : Subgroup.centralizer (A : Set P) = ⊤ := by simp [hbot]
      rw [hAcent, hbot] at htop; exact top_ne_bot htop.symm
    by_cases hA_top : A = ⊤
    · left; rw [← (Subgroup.topEquiv : (⊤ : Subgroup P) ≃* P).isCyclic, ← hA_top]
      exact hA_cyc_all A hAcomm
    · right
      have hA_nt : Nontrivial ↥A := (Subgroup.nontrivial_iff_ne_bot A).mpr hA_ne_bot
      have hA_cyc : IsCyclic ↥A := hA_cyc_all A hAcomm
      obtain ⟨k, hAk⟩ := (hP.to_subgroup A).exists_card_eq
      have hk1 : 1 ≤ k := by
        by_contra hk0; rw [show k = 0 by omega, pow_zero] at hAk; exact Finite.one_lt_card.ne' hAk
      have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
      obtain ⟨a₀, ha₀_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := ↥A)
      have ha₀_top : Subgroup.zpowers a₀ = ⊤ := Subgroup.eq_of_le_of_card_ge
        (le_top : Subgroup.zpowers a₀ ≤ ⊤) (by rw [Subgroup.card_top, Nat.card_zpowers, ha₀_ord])
      have ha₀_gen : ∀ y : ↥A, y ∈ Subgroup.zpowers a₀ := fun y ↦ ha₀_top ▸ Subgroup.mem_top y
      let a : P := (a₀ : P)
      have ha_ord : orderOf a = p ^ k := (Subgroup.orderOf_coe a₀).trans (ha₀_ord.trans hAk)
      have hA_zp : A = Subgroup.zpowers a := by
        ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ Subgroup.zpowers_le.mpr a₀.2 hx⟩
        obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (ha₀_gen ⟨x, hx⟩)
        exact Subgroup.mem_zpowers_iff.mpr ⟨r, congrArg Subtype.val hr⟩
      let eA : Multiplicative (ZMod (p ^ k)) ≃* ↥A := zmodMulEquivOfGenerator ha₀_gen hAk
      let toUnits : Multiplicative (AddAut (ZMod (p ^ k))) ≃* (ZMod (p ^ k))ˣ :=
        { toFun := fun f ↦ Additive.toMul (ZMod.AddAutEquivUnits (p ^ k) f.toAdd)
          invFun := fun u ↦
            Multiplicative.ofAdd ((ZMod.AddAutEquivUnits (p ^ k)).symm (Additive.ofMul u))
          left_inv := fun _ ↦ by dsimp only; rw [ofMul_toMul, AddEquiv.symm_apply_apply,
            ofAdd_toAdd]
          right_inv := fun _ ↦ by dsimp only; rw [toAdd_ofAdd, AddEquiv.apply_symm_apply,
            toMul_ofMul]
          map_mul' := fun f g ↦ by
            change Additive.toMul (ZMod.AddAutEquivUnits (p ^ k) (f.toAdd + g.toAdd)) = _
            rw [map_add, toMul_add] }
      let autEquiv : MulAut ↥A ≃* (ZMod (p ^ k))ˣ :=
        ((MulAut.congr eA).symm.trans (MulAutMultiplicative (ZMod (p ^ k)))).trans toUnits
      let φ : P ⧸ A →* (ZMod (p ^ k))ˣ :=
        autEquiv.toMonoidHom.comp (Subgroup.quotientConjNormalHom A)
      have hφ_inj : Function.Injective φ :=
        autEquiv.injective.comp (Subgroup.quotientConjNormalHom_injective hAcent)
      have hQ_comm : IsMulCommutative (P ⧸ A) :=
        ⟨⟨fun x y ↦ hφ_inj (by rw [map_mul, map_mul, mul_comm])⟩⟩
      let uCast (q : P ⧸ A) : ℤ := ZMod.cast (φ q : ZMod (p ^ k))
      have ha_zpow_iff : ∀ z₁ z₂ : ℤ,
          a ^ z₁ = a ^ z₂ ↔ (z₁ : ZMod (p ^ k)) = (z₂ : ZMod (p ^ k)) := fun z₁ z₂ ↦ by
        rw [zpow_eq_zpow_iff_modEq, ha_ord, ← ZMod.intCast_eq_intCast_iff]
      have ha_zpow_one : ∀ z : ℤ, a ^ z = 1 ↔ (z : ZMod (p ^ k)) = 0 := fun z ↦ by
        simpa using ha_zpow_iff z 0
      have hconj_a : ∀ g : P, g * a * g⁻¹ = a ^ uCast (g : P ⧸ A) := fun g ↦ by
        let u := φ (g : P ⧸ A)
        have hconj_eq : MulAut.conjNormal (H := A) g = autEquiv.symm u := by
          dsimp [u, φ]; rw [Subgroup.quotientConjNormalHom_mk]
          exact (autEquiv.symm_apply_apply _).symm
        have hval := congrArg (fun f : MulAut ↥A ↦ (f a₀ : P)) hconj_eq
        rw [MulAut.conjNormal_apply] at hval
        have hsymm : autEquiv.symm u a₀ = eA (Multiplicative.ofAdd (u : ZMod (p ^ k))) := by
          dsimp [autEquiv, toUnits]
          rw [MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.trans_apply,
            zmodMulEquivOfGenerator_symm_apply_generator ha₀_gen hAk,
            ZMod.AddAutEquivUnits_symm_apply]
          exact congrArg (fun z ↦ eA (Multiplicative.ofAdd z)) (mul_one (u : ZMod (p ^ k)))
        have hcast : eA (Multiplicative.ofAdd ((uCast (g : P ⧸ A) : ℤ) : ZMod (p ^ k))) =
            a₀ ^ uCast (g : P ⧸ A) := zmodMulEquivOfGenerator_apply_ofAdd_intCast ha₀_gen hAk _
        rw [ZMod.intCast_zmod_cast] at hcast
        exact hval.trans (congrArg Subtype.val (hsymm.trans hcast))
      have hconj_zpow : ∀ (g : P) (z : ℤ), g * a ^ z * g⁻¹ = a ^ (uCast (g : P ⧸ A) * z) :=
        fun g z ↦ by rw [← conj_zpow, hconj_a, ← zpow_mul, mul_comm]
      have hconj_pow_zpow : ∀ (x : P) (t : ℕ) (z : ℤ),
          x ^ t * a ^ z * (x ^ t)⁻¹ = a ^ (uCast (x : P ⧸ A) ^ t * z) := fun x t z ↦ by
        induction t with
        | zero => simp
        | succ t ih =>
          calc _ = x * (x ^ t * a ^ z * (x ^ t)⁻¹) * x⁻¹ := by
                rw [pow_succ', mul_inv_rev]; simp [mul_assoc]
            _ = _ := by rw [ih, hconj_zpow, pow_succ', mul_assoc]
      have hpow_mul_x : ∀ (x : P) (n : ℕ) (j : ℤ),
          (a ^ j * x) ^ n = a ^ (j * ∑ t ∈ Finset.range n, uCast (x : P ⧸ A) ^ t) * x ^ n :=
        fun x n j ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ih, Finset.sum_range_succ, mul_add, zpow_add]
          calc _ = a ^ (j * ∑ t ∈ Finset.range n, uCast (x : P ⧸ A) ^ t) *
                  (x ^ n * a ^ j * (x ^ n)⁻¹) * (x ^ n * x) := by simp [mul_assoc]
            _ = _ := by rw [hconj_pow_zpow, mul_comm (uCast (x : P ⧸ A) ^ n) j, ← pow_succ]
      obtain ⟨H₀, hH₀_card, hH₀_uniq⟩ := huniq
      have hH₀_le_A : H₀ ≤ A := by
        obtain ⟨K₀, -, -, hK₀_card⟩ :=
          (hP.to_subgroup A).exists_le_inf_center_card_eq_prime (N := ⊤) top_ne_bot
        have hK₀_map_card : Nat.card ↥(K₀.map A.subtype) = p := by
          rw [← Nat.card_congr
            (Subgroup.equivMapOfInjective K₀ A.subtype Subtype.val_injective).toEquiv, hK₀_card]
        dsimp only at hH₀_uniq
        exact (hH₀_uniq _ hK₀_map_card) ▸ Subgroup.map_subtype_le K₀
      have hpow_p_mem_A : ∀ y : P, y ^ p = 1 → y ∈ A := fun y hyp ↦ by
        by_cases hy1 : y = 1
        · exact hy1 ▸ A.one_mem
        · dsimp only at hH₀_uniq
          exact hH₀_le_A
            ((hH₀_uniq _ (by rw [Nat.card_zpowers, orderOf_eq_prime_iff.mpr ⟨hyp, hy1⟩])) ▸
              Subgroup.mem_zpowers y)
      have hQ_nt : Nontrivial (P ⧸ A) := QuotientGroup.nontrivial_iff.mpr hA_top
      have h_order_p_prop : ∀ q : P ⧸ A, orderOf q = p →
          p = 2 ∧ 2 ≤ k ∧ (φ q : ZMod (p ^ k)) = -1 := by
        intro q hq_ord
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        let u := φ (x : P ⧸ A)
        let u₀ : ZMod (p ^ k) := (u : ZMod (p ^ k))
        have hq_ne1 : (x : P ⧸ A) ≠ 1 := fun h1 ↦ by
          rw [h1, orderOf_one] at hq_ord; exact hp.ne_one hq_ord.symm
        have hu_pow : u₀ ^ p = 1 := by
          have : u ^ p = 1 := by
            rw [← map_pow, show (x : P ⧸ A) ^ p = 1 by rw [← hq_ord, pow_orderOf_eq_one], map_one]
          simpa [u₀] using congrArg Units.val this
        have hu_ne : u₀ ≠ 1 := fun h1 ↦ hq_ne1 (hφ_inj (by rw [map_one]; exact Units.ext h1))
        have hxp_mem : x ^ p ∈ A := by
          rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hq_ord, pow_orderOf_eq_one]
        obtain ⟨e_int, he_int⟩ := Subgroup.mem_zpowers_iff.mp (hA_zp ▸ hxp_mem)
        let e : ZMod (p ^ k) := (e_int : ZMod (p ^ k))
        have he_ann : (u₀ - 1) * e = 0 := by
          have hcomm_xp : x * a ^ e_int * x⁻¹ = a ^ e_int := by
            rw [he_int, ← pow_succ', pow_succ, mul_inv_cancel_right]
          rw [hconj_zpow, ha_zpow_iff] at hcomm_xp; push_cast at hcomm_xp
          rw [show ((uCast (x : P ⧸ A) : ℤ) : ZMod (p ^ k)) = u₀ from ZMod.intCast_zmod_cast _]
            at hcomm_xp
          linear_combination hcomm_xp
        have h_no : ∀ j : ZMod (p ^ k), j * (∑ t ∈ Finset.range p, u₀ ^ t) + e ≠ 0 :=
          fun j hj0 ↦ by
          let jz : ℤ := ZMod.cast j
          have hy_notMem : a ^ jz * x ∉ A :=
            fun hmem ↦ hq_ne1 <| (QuotientGroup.eq_one_iff x).mpr <| by
              have hx' := mul_mem (inv_mem (hA_zp ▸ Subgroup.zpow_mem_zpowers a jz)) hmem
              rwa [inv_mul_cancel_left] at hx'
          have hyp : (a ^ jz * x) ^ p = 1 := by
            rw [hpow_mul_x x p jz, ← he_int, ← zpow_add, ha_zpow_one]
            push_cast; simp only [jz, uCast, ZMod.intCast_zmod_cast]; exact hj0
          exact hy_notMem (hpow_p_mem_A _ hyp)
        by_cases hp2 : p = 2
        · subst hp2
          have hS2 : ∑ t ∈ Finset.range 2, u₀ ^ t = 1 + u₀ := by simp [Finset.sum_range_succ]
          simp_rw [hS2] at h_no
          obtain ⟨hk2, hu_neg⟩ := zmod_two_pow_unit_sq_eq_one hu_pow hu_ne he_ann h_no
          exact ⟨rfl, hk2, hu_neg⟩
        · exact absurd (zmod_odd_prime_pow_sum_eq_prime hp2 hu_pow hu_ne he_ann).choose_spec
            (h_no _)
      obtain ⟨q₀, -, hq₀_ord⟩ :=
        (hP.to_quotient A).exists_mem_inf_center_orderOf_eq_prime (N := ⊤) top_ne_bot
      obtain ⟨hp2, hk2, hφq₀⟩ := h_order_p_prop q₀ hq₀_ord
      subst hp2
      have hQ_uniq : ∃! H : Subgroup (P ⧸ A), Nat.card ↥H = 2 := by
        refine ⟨Subgroup.zpowers q₀, by dsimp only; rw [Nat.card_zpowers, hq₀_ord], fun K hK ↦ ?_⟩
        have hK_cyc : IsCyclic ↥K := isCyclic_of_prime_card hK
        obtain ⟨⟨q₁, hq₁K⟩, hq₁_gen⟩ := IsCyclic.exists_generator (α := ↥K)
        have hq₁_ord : orderOf q₁ = 2 := by
          change orderOf ((⟨q₁, hq₁K⟩ : ↥K) : P ⧸ A) = 2
          rw [Subgroup.orderOf_coe, ← Nat.card_zpowers, (Subgroup.eq_top_iff' _).mpr hq₁_gen,
            Subgroup.card_top, hK]
        have hq_eq : q₁ = q₀ := hφ_inj (Units.ext ((h_order_p_prop q₁ hq₁_ord).2.2.trans hφq₀.symm))
        have hle : Subgroup.zpowers q₀ ≤ K := by rw [Subgroup.zpowers_le, ← hq_eq]; exact hq₁K
        exact (Subgroup.eq_of_le_of_card_ge hle (by rw [hK, Nat.card_zpowers, hq₀_ord])).symm
      have hQ_cyc : IsCyclic (P ⧸ A) :=
        isCyclic_of_isMulCommutative_of_existsUnique_card (hP.to_quotient A) hQ_comm hQ_uniq
      have hQ_card2 : Nat.card (P ⧸ A) = 2 := by
        obtain ⟨q_gen, hq_gen⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := P ⧸ A)
        obtain ⟨m, hm_card⟩ := (hP.to_quotient A).exists_card_eq
        have hm_pos : 1 ≤ m := by
          by_contra hm0; rw [show m = 0 by omega, pow_zero] at hm_card
          exact Finite.one_lt_card.ne' hm_card
        by_contra hne2
        have hm2 : 2 ≤ m := by
          by_contra hm1; rw [show m = 1 by omega, pow_one] at hm_card; exact hne2 hm_card
        let q₄ : P ⧸ A := q_gen ^ 2 ^ (m - 2)
        have hq₄_ord : orderOf q₄ = 4 := by
          dsimp [q₄]; rw [orderOf_pow, hq_gen, hm_card]
          rw [Nat.gcd_eq_right (pow_dvd_pow 2 (by omega)),
            show 2 ^ m = 2 ^ (m - 2) * 4 by rw [← Nat.sub_add_cancel hm2, pow_add]; norm_num]
          exact Nat.mul_div_cancel_left 4 (pow_pos (by decide : 0 < 2) (m - 2))
        have hφ_sq : (φ q₄ : ZMod (2 ^ k)) ^ 2 = -1 := by
          have h1 := (h_order_p_prop (q₄ ^ 2) (by rw [orderOf_pow, hq₄_ord]; decide)).2.2
          rwa [map_pow, Units.val_pow_eq_pow_val] at h1
        let g4 : ZMod (2 ^ k) →+* ZMod 4 :=
          ZMod.castHom ((show 4 = 2 ^ 2 by decide) ▸ pow_dvd_pow 2 hk2) (ZMod 4)
        exact (by decide : ∀ v : ZMod 4, v ^ 2 ≠ -1) (g4 (φ q₄ : ZMod (2 ^ k)))
          (by rw [← map_pow, hφ_sq, map_neg, map_one])
      obtain ⟨x, hx_mk⟩ := QuotientGroup.mk_surjective q₀
      have hx_notMem : x ∉ A := fun hx ↦ by
        have h1 : q₀ = 1 := by rw [← hx_mk, (QuotientGroup.eq_one_iff x).mpr hx]
        rw [h1, orderOf_one] at hq₀_ord; exact absurd hq₀_ord (by decide)
      have hx_conj : x * a * x⁻¹ = a⁻¹ := by
        rw [hconj_a x, ← zpow_neg_one, ha_zpow_iff, hx_mk]; simp [uCast, hφq₀]
      have hxp_mem : x ^ 2 ∈ A := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hx_mk, ← hq₀_ord, pow_orderOf_eq_one]
      obtain ⟨e_int, he_int⟩ := Subgroup.mem_zpowers_iff.mp (hA_zp ▸ hxp_mem)
      let e : ZMod (2 ^ k) := (e_int : ZMod (2 ^ k))
      have he_ne : e ≠ 0 := fun he0 ↦ hx_notMem <| hpow_p_mem_A x <| by
        rw [← he_int, ha_zpow_one]; exact he0
      have h2e : 2 ^ (k - 1) ∣ e.val := by
        have hcomm_xp : x * a ^ e_int * x⁻¹ = a ^ e_int := by
          rw [he_int, sq, mul_assoc, mul_inv_cancel_right]
        rw [hconj_zpow, ha_zpow_iff, hx_mk] at hcomm_xp
        have h1 : -e = e := by simpa [uCast, hφq₀, e] using hcomm_xp
        have he2 : ((2 * e.val : ℕ) : ZMod (2 ^ k)) = 0 := by
          rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]; linear_combination -h1
        have hdvd' : 2 * 2 ^ (k - 1) ∣ 2 * e.val := by
          calc 2 * 2 ^ (k - 1) = 2 ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            _ ∣ 2 * e.val := (ZMod.natCast_eq_zero_iff _ _).mp he2
        exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdvd'
      obtain ⟨r, hr⟩ := h2e
      have he_pos : 0 < e.val := ZMod.val_pos.mpr he_ne
      have he_lt2 : e.val < 2 * 2 ^ (k - 1) := by
        calc e.val < 2 ^ k := ZMod.val_lt _
          _ = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have hr1 : r = 1 := by nlinarith [pow_pos (by decide : 0 < 2) (k - 1)]
      have hx_sq : x ^ 2 = a ^ 2 ^ (k - 1) := by
        rw [← he_int, ← zpow_natCast, ha_zpow_iff, Int.cast_natCast]
        change e = ((2 ^ (k - 1) : ℕ) : ZMod (2 ^ k))
        rw [← ZMod.natCast_zmod_val e, hr, hr1, mul_one]
      have hord_a2 : orderOf a = 2 * 2 ^ (k - 1) := by
        rw [ha_ord, ← pow_succ', Nat.sub_add_cancel (by omega)]
      have hgen_ax : Subgroup.closure ({a, x} : Set P) = ⊤ := by
        let H := Subgroup.closure ({a, x} : Set P)
        have hA_le : A ≤ H := by
          rw [hA_zp, Subgroup.zpowers_le]; exact Subgroup.subset_closure (by simp)
        have hA_idx : A.index = 2 := by rw [Subgroup.index_eq_card, hQ_card2]
        have hdvd := Subgroup.index_dvd_of_le hA_le
        rw [hA_idx] at hdvd
        rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
        · exact Subgroup.index_eq_one.mp h1
        · exfalso
          have hcard_mul := (Subgroup.card_mul_index H).trans (Subgroup.card_mul_index A).symm
          rw [h2, hA_idx] at hcard_mul
          have hA_eq : A = H := Subgroup.eq_of_le_of_card_ge hA_le
            (Nat.eq_of_mul_eq_mul_right (by decide) hcard_mul).le
          exact hx_notMem (hA_eq ▸ Subgroup.subset_closure (by simp))
      exact ⟨rfl, k - 1, by omega, ⟨(QuaternionGroup.liftMulEquiv hord_a2 hx_sq hx_conj
        (hA_zp ▸ hx_notMem) hgen_ax).symm⟩⟩
  · rintro (hcyc | ⟨rfl, k, hk, ⟨e⟩⟩)
    · obtain ⟨H₀, -, -, hH₀_card⟩ := hP.exists_le_inf_center_card_eq_prime (N := ⊤) top_ne_bot
      exact ⟨H₀, hH₀_card, fun K hK ↦ IsCyclic.subgroup_eq_iff_card_eq.mpr (hK.trans hH₀_card.symm)⟩
    · let n : ℕ := 2 ^ k
      have hn : n ≠ 0 := pow_ne_zero k (by decide)
      let H₀ : Subgroup P :=
        (Subgroup.zpowers (QuaternionGroup.a (n : ZMod (2 * n)))).map e.symm.toMonoidHom
      have hH₀_card : Nat.card ↥H₀ = 2 := by
        dsimp [H₀]
        rw [← Nat.card_congr
          (e.symm.subgroupMap (Subgroup.zpowers (QuaternionGroup.a (n : ZMod (2 * n))))).toEquiv]
        exact (QuaternionGroup.natCard_subgroup_eq_two_iff hn).mpr rfl
      refine ⟨H₀, hH₀_card, fun K hK ↦ ?_⟩
      have hK_map := (QuaternionGroup.natCard_subgroup_eq_two_iff hn).mp
        ((Nat.card_congr (e.subgroupMap K).toEquiv).symm.trans hK)
      have hcomp :
          ((e.symm : QuaternionGroup (2 ^ k) →* P).comp
            (e : P →* QuaternionGroup (2 ^ k))) = MonoidHom.id P := by
        ext y; simp
      calc K = (K.map (e : P →* QuaternionGroup (2 ^ k))).map
              (e.symm : QuaternionGroup (2 ^ k) →* P) := by
            rw [Subgroup.map_map, hcomp, Subgroup.map_id]
        _ = H₀ := by rw [hK_map]; rfl

/-- Equivalence on any nontrivial finite $p$-group $G$ between:
1. every abelian subgroup of $G$ being cyclic,
2. $G$ having a unique subgroup of order $p$, and
3. $G$ being cyclic or isomorphic to a generalized quaternion group $Q_{2^{n-2}}$ ($n \ge 3$). -/
theorem IsPGroup.tfae_forall_isCyclic_of_isMulCommutative
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] [Nontrivial G] (hG : IsPGroup p G) :
    [∀ A : Subgroup G, IsMulCommutative ↥A → IsCyclic ↥A, ∃! H : Subgroup G, Nat.card ↥H = p,
     IsCyclic G ∨
       (p = 2 ∧ ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2))))].TFAE := by
  tfae_have 1 → 2 := existsUnique_card_eq_prime_of_forall_isMulCommutative_isCyclic hG
  tfae_have 2 → 1 := forall_isMulCommutative_isCyclic_of_existsUnique_card hG
  tfae_have 2 ↔ 3 := by
    rw [existsUnique_subgroup_card_eq_prime_iff hG]
    refine or_congr_right (and_congr_right fun _ ↦ ⟨?_, ?_⟩)
    · rintro ⟨k, hk, he⟩; exact ⟨k + 2, by omega, by rw [Nat.add_sub_cancel]; exact he⟩
    · rintro ⟨n, hn, he⟩; exact ⟨n - 2, by omega, he⟩
  tfae_finish

/-- On any nontrivial finite $p$-group $G$, every abelian subgroup is cyclic if and only if $G$
has a unique subgroup of order $p$. -/
theorem IsPGroup.forall_isCyclic_of_isMulCommutative_iff_existsUnique_card
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] [Nontrivial G] (hG : IsPGroup p G) :
    (∀ A : Subgroup G, IsMulCommutative ↥A → IsCyclic ↥A) ↔ ∃! H : Subgroup G, Nat.card ↥H = p :=
  (IsPGroup.tfae_forall_isCyclic_of_isMulCommutative hG).out 1 2

/-- On any nontrivial finite $p$-group $G$, $G$ has a unique subgroup of order $p$ if and only if
$G$ is cyclic or isomorphic to a generalized quaternion group $Q_{2^{n-2}}$ ($n \ge 3$). -/
theorem IsPGroup.existsUnique_card_iff_isCyclic_or_quaternion
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] [Nontrivial G] (hG : IsPGroup p G) :
    (∃! H : Subgroup G, Nat.card ↥H = p) ↔ IsCyclic G ∨
        (p = 2 ∧ ∃ n : ℕ, 3 ≤ n ∧ Nonempty (G ≃* QuaternionGroup (2 ^ (n - 2)))) :=
  (IsPGroup.tfae_forall_isCyclic_of_isMulCommutative hG).out 2 3

end UniquePrimeSubgroup

/-! ### 2. Quadratic Order Bound for Maximal Normal Abelian Subgroups -/

section MaximalNormalAbelianBound

/-- In a finite $p$-group $G$ of order $p^n$, any inclusion-maximal normal abelian subgroup
$A \trianglelefteq G$ of order $p^a$ satisfies $2n \le a(a + 1)$. -/
theorem IsPGroup.two_mul_le_mul_succ_of_isMaximal_normal_abelian
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    {A : Subgroup G} (hmax : Maximal (fun H : Subgroup G ↦ H.Normal ∧ IsMulCommutative ↥H) A)
    {a n : ℕ} (hA : Nat.card A = p ^ a) (hGn : Nat.card G = p ^ n) : 2 * n ≤ a * (a + 1) := by
  have := hmax.prop.1
  exact hG.two_mul_le_mul_succ_of_centralizer_eq_self
    (hG.centralizer_eq_self_of_maximal_normal_abelian hmax) hA hGn

/-- In a finite $p$-group $G$ of order $p^n$, any normal abelian subgroup $A \trianglelefteq G$
of maximal order $p^a$ satisfies $2n \le a(a + 1)$. -/
theorem IsPGroup.two_mul_le_mul_succ_of_maxCard_normal_abelian
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    {A : Subgroup G} (hAnorm : A.Normal) (hAcomm : IsMulCommutative ↥A)
    (hmaxCard : ∀ B : Subgroup G, B.Normal → IsMulCommutative ↥B → Nat.card B ≤ Nat.card A)
    {a n : ℕ} (hA : Nat.card A = p ^ a) (hGn : Nat.card G = p ^ n) : 2 * n ≤ a * (a + 1) :=
  IsPGroup.two_mul_le_mul_succ_of_isMaximal_normal_abelian hG
    ⟨⟨hAnorm, hAcomm⟩, fun B hB hAB ↦ (Subgroup.eq_of_le_of_card_ge hAB (hmaxCard B hB.1 hB.2)).ge⟩
    hA hGn

end MaximalNormalAbelianBound

/-! ### 3. Non-Degenerate Witness -/

/-- Non-degenerate witness: the quaternion group $Q_8$ (`QuaternionGroup 2`) has a unique subgroup
of order $2$ and every abelian subgroup cyclic, while the dihedral group $D_4$ (`DihedralGroup 4`)
of order $2^3$ has a maximal-order normal abelian subgroup of order $2^2$ satisfying
$2 \cdot 3 \le 2 \cdot (2 + 1)$. -/
theorem witness_pgroup_chain_lemmas :
    (∃! H : Subgroup (QuaternionGroup 2), Nat.card ↥H = 2) ∧
    (∀ A : Subgroup (QuaternionGroup 2), IsMulCommutative ↥A → IsCyclic ↥A) ∧
    (∃ A : Subgroup (DihedralGroup 4),
      A.Normal ∧ IsMulCommutative ↥A ∧
      (∀ B : Subgroup (DihedralGroup 4),
        B.Normal → IsMulCommutative ↥B → Nat.card B ≤ Nat.card A) ∧
      Nat.card A = 2 ^ 2 ∧ Nat.card (DihedralGroup 4) = 2 ^ 3 ∧ 2 * 3 ≤ 2 * (2 + 1)) := by
  have hQ8_p : IsPGroup 2 (QuaternionGroup 2) := IsPGroup.of_card
    (by rw [Nat.card_eq_fintype_card, QuaternionGroup.card]; norm_num :
      Nat.card (QuaternionGroup 2) = 2 ^ 3)
  have hQ8_uniq : ∃! H : Subgroup (QuaternionGroup 2), Nat.card ↥H = 2 :=
    ⟨Subgroup.zpowers (QuaternionGroup.a 2),
      (QuaternionGroup.natCard_subgroup_eq_two_iff (by decide : (2 : ℕ) ≠ 0)).mpr rfl,
      fun _ hH ↦ (QuaternionGroup.natCard_subgroup_eq_two_iff (by decide : (2 : ℕ) ≠ 0)).mp hH⟩
  have hD4_card : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]; norm_num
  have hD4_max := IsPGroup.maximal_normal_abelian_dihedralRotations_four
  have hD4_maxCard : ∀ B : Subgroup (DihedralGroup 4),
      B.Normal → IsMulCommutative ↥B → Nat.card B ≤ Nat.card ↥(TauCeti.dihedralRotations 4) := by
    intro B _ hBcomm
    rw [IsPGroup.natCard_dihedralRotations_four]
    have hB_ne_top : B ≠ ⊤ := fun htop ↦ IsPGroup.not_isMulCommutative_dihedralGroup_four
      ⟨⟨fun x y ↦ congrArg Subtype.val (@mul_comm' ↥B _ hBcomm
        ⟨x, htop.symm ▸ Subgroup.mem_top x⟩ ⟨y, htop.symm ▸ Subgroup.mem_top y⟩)⟩⟩
    have hne : Nat.card B ≠ 2 ^ 3 := fun heq ↦
      hB_ne_top (Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hD4_card, heq]))
    obtain ⟨k, hk_le, hcardB⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (hD4_card ▸ Subgroup.card_subgroup_dvd_card B)
    have hk2 : k ≤ 2 := by have : k ≠ 3 := fun hk3 ↦ hne (by rw [hcardB, hk3]); omega
    exact hcardB ▸ Nat.pow_le_pow_right (by decide) hk2
  exact ⟨hQ8_uniq, (IsPGroup.forall_isCyclic_of_isMulCommutative_iff_existsUnique_card hQ8_p).mpr
    hQ8_uniq, TauCeti.dihedralRotations 4, hD4_max.prop.1, hD4_max.prop.2, hD4_maxCard,
    IsPGroup.natCard_dihedralRotations_four, hD4_card,
    IsPGroup.two_mul_le_mul_succ_of_maxCard_normal_abelian
      IsPGroup.isPGroup_two_dihedralGroup_four hD4_max.prop.1 hD4_max.prop.2 hD4_maxCard
      IsPGroup.natCard_dihedralRotations_four hD4_card⟩

end Papers.arxiv_2511_00433
