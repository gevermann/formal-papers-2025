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

public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.Metacyclic
public import Papers.arxiv_2512_24546.GroupZeta
public import Papers.arxiv_2512_24546.KernelCount
public import Papers.arxiv_2512_24546.Presentation

import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Subgroup-Order Count for Quasi-Regular Metacyclic $p$-Groups (Fact 2.7)

This module proves **Fact 2.7** (`fac:準正則な部分群個数`, Berkovich 2011) in full generality for
all finite quasi-regular metacyclic $p$-groups (covering all primes $p$, including $p = 2$, and
both split and non-split extensions) under standard Lean axioms, and deduces **Corollary 2.8**
(`cor:pge3-all-similar`) following the paper's argument via Fact 2.6 and Fact 2.7.

## Main declarations

* `Papers.arxiv_2512_24546.isQuasiRegularMetacyclic_subgroup`,
  `Papers.arxiv_2512_24546.isQuasiRegularMetacyclic_quotient`: closure of
  `IsQuasiRegularMetacyclic p G` under subgroups and quotients.
* `Papers.arxiv_2512_24546.subgroupOrderCount_primePow_of_isQuasiRegularMetacyclic_mul`,
  `Papers.arxiv_2512_24546.subgroupOrderCount_primePow_of_isQuasiRegularMetacyclic`: Fact 2.7
  giving the exact number $a_{p^t}(G)$ of subgroups of order $p^t$ in any finite quasi-regular
  metacyclic $p$-group $G$ of order $p^\ell$ and exponent $p^e < p^\ell$.
* `Papers.arxiv_2512_24546.groupZeta_eq_of_isQuasiRegularMetacyclic`: two finite quasi-regular
  metacyclic $p$-groups with the same order $p^\ell$ and exponent $p^e < p^\ell$ have identical
  group zeta functions.
* `Papers.arxiv_2512_24546.groupZeta_splitMetacyclic_eq_of_odd_prime_via_berkovich`:
  Corollary 2.8 proved via Fact 2.6 and Fact 2.7.

## Source correspondence

* `main.tex` (`arXiv:2512.24546`):
  * Section 2, Fact 2.7 (`\label{fac:準正則な部分群個数}`, citing Berkovich 2011):
    `subgroupOrderCount_primePow_of_isQuasiRegularMetacyclic_mul`,
    `subgroupOrderCount_primePow_of_isQuasiRegularMetacyclic`,
    `groupZeta_eq_of_isQuasiRegularMetacyclic`.
  * Section 2, Corollary 2.8:
    `groupZeta_splitMetacyclic_eq_of_odd_prime_via_berkovich`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24546

/-! ### 1. Closure of Quasi-Regularity under Subgroups and Quotients -/

private lemma isMulCommutative_of_mulEquiv {Q₁ Q₂ : Type*} [Group Q₁] [Group Q₂]
    (e : Q₁ ≃* Q₂) [h : IsMulCommutative Q₁] : IsMulCommutative Q₂ :=
  ⟨⟨fun x y ↦ by
    have h1 := congrArg e (h.is_comm.comm (e.symm x) (e.symm y))
    simpa [map_mul] using h1⟩⟩

private lemma range_pow_eq_agemo_of_mulEquiv {p : ℕ} {Q₁ Q₂ : Type*} [Group Q₁] [Group Q₂]
    (e : Q₁ ≃* Q₂)
    (h : Set.range (fun x : Q₁ ↦ x ^ p) =
      SetLike.coe (Subgroup.agemo p 1 (⊤ : Subgroup Q₁))) :
    Set.range (fun x : Q₂ ↦ x ^ p) =
      SetLike.coe (Subgroup.agemo p 1 (⊤ : Subgroup Q₂)) := by
  have hmap : ((⊤ : Subgroup Q₁).agemo p 1).map e.toMonoidHom =
      (⊤ : Subgroup Q₂).agemo p 1 := by
    rw [Subgroup.map_agemo, Subgroup.map_top_of_surjective _ e.surjective]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have hmem : (e.symm y) ^ p ∈ (⊤ : Subgroup Q₁).agemo p 1 := by
      have : (e.symm y) ^ p ∈ Set.range (fun z : Q₁ ↦ z ^ p) := ⟨e.symm y, rfl⟩
      rwa [h] at this
    rw [← hmap]
    exact ⟨(e.symm y) ^ p, hmem, by simp⟩
  · intro hx
    rw [← hmap] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := show z ∈ Set.range (fun w : Q₁ ↦ w ^ p) by rwa [h]
    exact ⟨e w, by simp⟩

/-- Quasi-regularity is inherited by every subgroup `K ≤ G`. -/
theorem isQuasiRegularMetacyclic_subgroup {p : ℕ} {G : Type*} [Group G]
    (hqr : IsQuasiRegularMetacyclic p G) (K : Subgroup G) :
    IsQuasiRegularMetacyclic p K := by
  refine ⟨fun hp2 H₁ N₁ hN₁ hcard ↦ ?_, fun H₁ N₁ hN₁ ↦ ?_⟩
  · let H : Subgroup G := H₁.map K.subtype
    let eH : H₁ ≃* H := H₁.equivMapOfInjective K.subtype Subtype.val_injective
    let N : Subgroup H := N₁.map eH.toMonoidHom
    have : N.Normal := hN₁.map eH.toMonoidHom eH.surjective
    let eQ : (H₁ ⧸ N₁) ≃* (H ⧸ N) := QuotientGroup.congr N₁ N eH rfl
    have : IsMulCommutative (H ⧸ N) :=
      hqr.1 hp2 H N ((Nat.card_congr eQ.toEquiv).symm.trans hcard)
    exact isMulCommutative_of_mulEquiv eQ.symm
  · let H : Subgroup G := H₁.map K.subtype
    let eH : H₁ ≃* H := H₁.equivMapOfInjective K.subtype Subtype.val_injective
    let N : Subgroup H := N₁.map eH.toMonoidHom
    have : N.Normal := hN₁.map eH.toMonoidHom eH.surjective
    let eQ : (H₁ ⧸ N₁) ≃* (H ⧸ N) := QuotientGroup.congr N₁ N eH rfl
    exact range_pow_eq_agemo_of_mulEquiv eQ.symm (hqr.2 H N)

/-- Quasi-regularity is inherited by every quotient `G ⧸ M`. -/
theorem isQuasiRegularMetacyclic_quotient {p : ℕ} {G : Type*} [Group G]
    (hqr : IsQuasiRegularMetacyclic p G) (M : Subgroup G) [M.Normal] :
    IsQuasiRegularMetacyclic p (G ⧸ M) := by
  let π : G →* G ⧸ M := QuotientGroup.mk' M
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective M
  refine ⟨fun hp2 H₁ N₁ _ hcard ↦ ?_, fun H₁ N₁ _ ↦ ?_⟩
  · let H : Subgroup G := H₁.comap π
    let πH : H →* H₁ :=
      { toFun := fun x ↦ ⟨π x.1, x.2⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun x y ↦ Subtype.ext (map_mul π x.1 y.1) }
    have hπH : Function.Surjective πH := fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, rfl⟩ := hπ y; exact ⟨⟨x, hy⟩, rfl⟩
    let φ : H →* H₁ ⧸ N₁ := (QuotientGroup.mk' N₁).comp πH
    let eQ := QuotientGroup.quotientKerEquivOfSurjective φ
      ((QuotientGroup.mk'_surjective N₁).comp hπH)
    have : IsMulCommutative (H ⧸ φ.ker) :=
      hqr.1 hp2 H φ.ker ((Nat.card_congr eQ.toEquiv).trans hcard)
    exact isMulCommutative_of_mulEquiv eQ
  · let H : Subgroup G := H₁.comap π
    let πH : H →* H₁ :=
      { toFun := fun x ↦ ⟨π x.1, x.2⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun x y ↦ Subtype.ext (map_mul π x.1 y.1) }
    have hπH : Function.Surjective πH := fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, rfl⟩ := hπ y; exact ⟨⟨x, hy⟩, rfl⟩
    let φ : H →* H₁ ⧸ N₁ := (QuotientGroup.mk' N₁).comp πH
    let eQ := QuotientGroup.quotientKerEquivOfSurjective φ
      ((QuotientGroup.mk'_surjective N₁).comp hπH)
    exact range_pow_eq_agemo_of_mulEquiv eQ (hqr.2 H φ.ker)

/-! ### 2. Elementary Group Utilities, Class-2 Commutators, and Agemo Quotient -/

private lemma pow_natCard_eq_one {G : Type*} [Group G] [Finite G] (x : G) :
    x ^ Nat.card G = 1 := by
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_one

private lemma natCard_subgroup_eq_ncard {G : Type*} [Group G] (H : Subgroup G) :
    Nat.card H = (H : Set G).ncard :=
  Nat.card_coe_set_eq (H : Set G)

private lemma subgroup_eq_of_le_of_card_le {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hcard : Nat.card K ≤ Nat.card H) : H = K :=
  SetLike.coe_set_eq.mp (Set.eq_of_subset_of_ncard_le hle
    (by rwa [← natCard_subgroup_eq_ncard, ← natCard_subgroup_eq_ncard]) (Set.toFinite _))

private lemma subgroup_card_lt_of_lt {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hlt : H < K) : Nat.card H < Nat.card K := by
  rw [natCard_subgroup_eq_ncard, natCard_subgroup_eq_ncard]
  exact Set.ncard_lt_ncard hlt (Set.toFinite _)

private lemma zpow_eq_pow_natMod {G : Type*} [Group G] {x : G} {m : ℕ}
    (hm : m ≠ 0) (hx : x ^ m = 1) (r : ℤ) : x ^ r = x ^ (r.natMod m) := by
  conv_lhs =>
    rw [← Int.emod_add_mul_ediv r (m : ℤ), zpow_add, zpow_mul, zpow_natCast, hx, one_zpow, mul_one]
  have hnn : 0 ≤ r % (m : ℤ) := Int.emod_nonneg r (Int.natCast_ne_zero.mpr hm)
  rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
  rfl

private lemma isMulCommutative_of_card_eq_prime_sq {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] (hcard : Nat.card G = p ^ 2) :
    IsMulCommutative G := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq hcard
  exact ⟨⟨mul_comm⟩⟩

private lemma isMulCommutative_of_isCyclic {G : Type*} [Group G] [IsCyclic G] :
    IsMulCommutative G := by
  let _ : CommGroup G := IsCyclic.commGroup
  exact ⟨⟨mul_comm⟩⟩

private lemma mul_pow_of_isMulCommutative {G : Type*} [Group G] [h : IsMulCommutative G]
    (a b : G) (n : ℕ) : (a * b) ^ n = a ^ n * b ^ n :=
  Commute.mul_pow (h.is_comm.comm a b) n

private lemma isMulCommutative_quotient_of_qr1 {G : Type*} [Group G]
    (hqr : IsQuasiRegularMetacyclic 2 G) (N : Subgroup G) [N.Normal]
    (hcard : Nat.card (G ⧸ N) = 8) : IsMulCommutative (G ⧸ N) := by
  let e1 : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
  have hmap : (N.subgroupOf ⊤).map e1.toMonoidHom = N := by
    ext g; simp [e1, Subgroup.mem_subgroupOf]
  let e2 : ((⊤ : Subgroup G) ⧸ N.subgroupOf ⊤) ≃* (G ⧸ N) :=
    QuotientGroup.congr (N.subgroupOf ⊤) N e1 hmap
  have : IsMulCommutative ((⊤ : Subgroup G) ⧸ N.subgroupOf ⊤) :=
    hqr.1 rfl ⊤ (N.subgroupOf ⊤) ((Nat.card_congr e2.toEquiv).trans hcard)
  exact isMulCommutative_of_mulEquiv e2

private def comm {G : Type*} [Group G] (a b : G) : G := a * b * a⁻¹ * b⁻¹

private lemma central_comm_mul_right {G : Type*} [Group G]
    (hZ : ∀ x y : G, comm x y ∈ Subgroup.center G) (a b c : G) :
    comm a (b * c) = comm a b * comm a c := by
  have hac : ∀ g : G, g * comm a c = comm a c * g := fun g ↦
    Subgroup.mem_center_iff.mp (hZ a c) g
  rw [← (hac (comm a b)).symm]
  calc comm a (b * c) = (a * b * a⁻¹) * (a * c * a⁻¹ * c⁻¹) * b⁻¹ := by simp only [comm]; group
    _ = ((a * b * a⁻¹) * comm a c) * b⁻¹ := rfl
    _ = (comm a c * (a * b * a⁻¹)) * b⁻¹ := by rw [hac (a * b * a⁻¹)]
    _ = comm a c * comm a b := by simp only [comm]; group

private lemma central_comm_pow_right {G : Type*} [Group G]
    (hZ : ∀ x y : G, comm x y ∈ Subgroup.center G) (a b : G) (n : ℕ) :
    comm a (b ^ n) = comm a b ^ n := by
  induction n with
  | zero => simp [comm]
  | succ n ih => rw [pow_succ, central_comm_mul_right hZ, ih, pow_succ]

private lemma central_pow_mul_comm {G : Type*} [Group G]
    (hZ : ∀ x y : G, comm x y ∈ Subgroup.center G) (a b : G) (n : ℕ) :
    b ^ n * a = comm b a ^ n * a * b ^ n := by
  have hpow : ∀ k : ℕ, ∀ g : G, g * comm b a ^ k = comm b a ^ k * g := fun k g ↦
    Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (hZ b a) k) g
  induction n with
  | zero => simp
  | succ n ih =>
    calc b ^ (n + 1) * a = b * (b ^ n * a) := by rw [pow_succ', mul_assoc]
      _ = (b * comm b a ^ n) * a * b ^ n := by rw [ih]; group
      _ = comm b a ^ n * (b * a) * b ^ n := by rw [hpow n b]; group
      _ = comm b a ^ n * (comm b a * a * b) * b ^ n := by
            have h1 : b * a = comm b a * a * b := by simp only [comm]; group
            rw [h1]
      _ = comm b a ^ (n + 1) * a * b ^ (n + 1) := by rw [pow_succ, pow_succ']; group

private lemma central_mul_pow {G : Type*} [Group G]
    (hZ : ∀ x y : G, comm x y ∈ Subgroup.center G) (a b : G) (n : ℕ) :
    (a * b) ^ n = a ^ n * b ^ n * comm b a ^ (n.choose 2) := by
  have hpow : ∀ k : ℕ, ∀ g : G, g * comm b a ^ k = comm b a ^ k * g := fun k g ↦
    Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ (hZ b a) k) g
  induction n with
  | zero => simp
  | succ n ih =>
    have hch : (n + 1).choose 2 = n.choose 2 + n := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    calc (a * b) ^ (n + 1) = a ^ n * b ^ n * (comm b a ^ (n.choose 2) * (a * b)) := by
            rw [pow_succ, ih]; group
      _ = a ^ n * (b ^ n * a) * b * comm b a ^ (n.choose 2) := by
            rw [← hpow (n.choose 2) (a * b)]; group
      _ = (a ^ n * comm b a ^ n) * a * (b ^ n * b) * comm b a ^ (n.choose 2) := by
            rw [central_pow_mul_comm hZ a b n]; group
      _ = (comm b a ^ n * ((a ^ n * a) * (b ^ n * b))) * comm b a ^ (n.choose 2) := by
            rw [hpow n (a ^ n)]; group
      _ = (comm b a ^ n * (a ^ (n + 1) * b ^ (n + 1))) * comm b a ^ (n.choose 2) := by
            rw [← pow_succ, ← pow_succ]
      _ = ((a ^ (n + 1) * b ^ (n + 1)) * comm b a ^ n) * comm b a ^ (n.choose 2) := by
            rw [← hpow n (a ^ (n + 1) * b ^ (n + 1))]
      _ = a ^ (n + 1) * b ^ (n + 1) * comm b a ^ ((n + 1).choose 2) := by
            rw [mul_assoc, ← pow_add, add_comm n (n.choose 2), ← hch]

private lemma prime_dvd_choose_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p ∣ p.choose 2 := by
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  obtain ⟨k, hk⟩ : 2 ∣ p - 1 := by omega
  refine ⟨k, ?_⟩
  rw [Nat.choose_two_right, hk, show p * (2 * k) = (p * k) * 2 by ring,
    Nat.mul_div_cancel _ (by decide : 0 < 2)]

private lemma normal_of_index_eq_prime {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    {M : Subgroup G} (hM : M.index = p) : M.Normal := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent G := hG.isNilpotent
  have hco : IsCoatom M := (IsPGroup.isCoatom_iff_index_eq_prime hG).mpr hM
  have hnc := Group.normalizerCondition_of_isNilpotent (G := G)
  exact Subgroup.normalizer_eq_top_iff.mp (hco.2 _ (hnc M (lt_top_iff_ne_top.mpr hco.1)))

private lemma agemo_quotient_card_eq_prime_sq {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] [Group.IsMetacyclic G]
    (hG : IsPGroup p G) (hnc : ¬ IsCyclic G) :
    Nat.card (G ⧸ (⊤ : Subgroup G).agemo p 1) = p ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent G := hG.isNilpotent
  let N : Subgroup G := (⊤ : Subgroup G).agemo p 1
  have hpow : ∀ q : G ⧸ N, q ^ p = 1 := fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    simpa only [pow_one] using Subgroup.mk_quotient_top_agemo_pow (G := G) (p := p) (k := 1) g
  have hdvd_sq : Nat.card (G ⧸ N) ∣ p ^ 2 :=
    Group.IsMetacyclic.natCard_dvd_sq_of_pow_prime_eq_one hp hpow
  obtain ⟨M₁, M₂, hne, hidx₁, hidx₂⟩ :=
    (IsPGroup.not_isCyclic_iff_exists_ne_index_eq_prime hG).mp hnc
  have : M₁.Normal := normal_of_index_eq_prime hp hG hidx₁
  have : M₂.Normal := normal_of_index_eq_prime hp hG hidx₂
  have hN_le : N ≤ M₁ ⊓ M₂ := le_inf
    (Subgroup.top_agemo_le_iff_forall_quotient_pow_eq_one.mpr fun q ↦ by
      rw [pow_one, ← hidx₁, Subgroup.index_eq_card]; exact pow_natCard_eq_one q)
    (Subgroup.top_agemo_le_iff_forall_quotient_pow_eq_one.mpr fun q ↦ by
      rw [pow_one, ← hidx₂, Subgroup.index_eq_card]; exact pow_natCard_eq_one q)
  have hinf_lt : M₁ ⊓ M₂ < M₁ := by
    refine lt_of_le_of_ne inf_le_left fun heq ↦ hne ?_
    have hcard_eq : Nat.card M₁ = Nat.card M₂ := by
      have h1 := M₁.index_mul_card
      have h2 := M₂.index_mul_card
      rw [hidx₁] at h1; rw [hidx₂] at h2
      exact Nat.eq_of_mul_eq_mul_left hp.pos (h1.trans h2.symm)
    exact subgroup_eq_of_le_of_card_le (heq ▸ inf_le_right) hcard_eq.ge
  obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp hG
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hG.to_subgroup M₁)
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp (hG.to_subgroup (M₁ ⊓ M₂))
  have hb_lt_a : b < a := by
    have hlt := subgroup_card_lt_of_lt hinf_lt
    rw [ha, hb] at hlt
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
  have ha_eq : a + 1 = r := by
    have h1 := M₁.index_mul_card
    rw [hidx₁, ha, hr, mul_comm, ← pow_succ] at h1
    exact Nat.pow_right_injective hp.one_lt h1
  have hp2_dvd : p ^ 2 ∣ Nat.card (G ⧸ N) := by
    have hmul := (M₁ ⊓ M₂).index_mul_card
    rw [hb, hr] at hmul
    have hidx_eq : (M₁ ⊓ M₂).index = p ^ (r - b) :=
      Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos b)
        (hmul.trans (by rw [← pow_add, Nat.sub_add_cancel (by omega)]))
    rw [← Subgroup.index_eq_card]
    exact dvd_trans (hidx_eq ▸ pow_dvd_pow p (by omega)) (Subgroup.index_dvd_of_le hN_le)
  exact Nat.dvd_antisymm hdvd_sq hp2_dvd

/-! ### 3. Structure of $\Omega_1(G)$ for Non-Cyclic Quasi-Regular Metacyclic $p$-Groups -/

private lemma exists_maximal_normal_lt {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} (hN : N ≠ ⊥) :
    ∃ N₀ : Subgroup G, N₀.Normal ∧ N₀ < N ∧
      ∀ K : Subgroup G, K.Normal → N₀ < K → K ≤ N → K = N := by
  classical
  have : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let S : Finset (Subgroup G) := Finset.univ.filter fun K : Subgroup G ↦ K.Normal ∧ K < N
  have hbot : (⊥ : Subgroup G) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨inferInstance, bot_lt_iff_ne_bot.mpr hN⟩
  obtain ⟨N₀, hN₀_mem, hN₀_max⟩ := Finset.exists_max_image S (fun K ↦ Nat.card K) ⟨⊥, hbot⟩
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hN₀_mem
  refine ⟨N₀, hN₀_mem.1, hN₀_mem.2, fun K hK_norm hlt hle ↦ ?_⟩
  by_contra hne
  have hK_mem : K ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hK_norm, lt_of_le_of_ne hle hne⟩
  have hle_card : Nat.card K ≤ Nat.card N₀ := hN₀_max K hK_mem
  have hlt_card : Nat.card N₀ < Nat.card K := subgroup_card_lt_of_lt hlt
  omega

private lemma pow_prime_mul_of_gen {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] [Group.IsMetacyclic G]
    (hG : IsPGroup p G) (hqr : IsQuasiRegularMetacyclic p G) (hnc : ¬ IsCyclic G)
    {x y : G} (hx : x ^ p = 1) (hy : y ^ p = 1)
    (hgen : Subgroup.closure ({x, y} : Set G) = ⊤) : (x * y) ^ p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let N : Subgroup G := (⊤ : Subgroup G).agemo p 1
  have hQN_card : Nat.card (G ⧸ N) = p ^ 2 := agemo_quotient_card_eq_prime_sq hp hG hnc
  by_cases hN_bot : N = ⊥
  · have hG_card : Nat.card G = p ^ 2 := by
      have h1 := N.index_mul_card
      rw [Subgroup.index_eq_card, hQN_card, hN_bot, Subgroup.card_bot, mul_one] at h1
      exact h1.symm
    have := isMulCommutative_of_card_eq_prime_sq hp hG_card
    rw [mul_pow_of_isMulCommutative, hx, hy, one_mul]
  · exfalso
    obtain ⟨N₀, hN₀_norm, hN₀_lt, hN₀_max⟩ := exists_maximal_normal_lt hN_bot
    let Q := G ⧸ N₀
    let π : G →* Q := QuotientGroup.mk' N₀
    have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N₀
    have hQ_p : IsPGroup p Q := hG.to_quotient N₀
    have : Group.IsNilpotent Q := hQ_p.isNilpotent
    let K : Subgroup Q := N.map π
    have : K.Normal := (inferInstance : N.Normal).map π hπ
    have hK_ne : K ≠ ⊥ := fun hbot ↦ hN₀_lt.not_ge fun g hg ↦
      (QuotientGroup.eq_one_iff g).mp (by
        have : π g ∈ K := ⟨g, hg, rfl⟩
        rwa [hbot, Subgroup.mem_bot] at this)
    have hK_min : ∀ L : Subgroup Q, L.Normal → L ≤ K → L ≠ ⊥ → L = K := fun L hL hLK hLne ↦ by
      let L' : Subgroup G := L.comap π
      have hL'_norm : L'.Normal := hL.comap π
      have hN₀_le : N₀ ≤ L' := fun g hg ↦ by
        change (QuotientGroup.mk g : Q) ∈ L
        rw [(QuotientGroup.eq_one_iff g).mpr hg]; exact L.one_mem
      have hN₀_lt' : N₀ < L' := lt_of_le_of_ne hN₀_le fun heq ↦ hLne (eq_bot_iff.mpr fun q hq ↦ by
        obtain ⟨g, rfl⟩ := hπ q
        exact (QuotientGroup.eq_one_iff g).mpr (heq ▸ hq))
      have hL'_le : L' ≤ N := fun g hg ↦ by
        obtain ⟨g', hg', hgg'⟩ := hLK hg
        have hdiff : g'⁻¹ * g ∈ N₀ := (QuotientGroup.eq_one_iff _).mp
          (by change π (g'⁻¹ * g) = 1; rw [map_mul, map_inv, hgg', inv_mul_cancel])
        simpa using N.mul_mem hg' (hN₀_lt.le hdiff)
      rw [← Subgroup.map_comap_eq_self_of_surjective hπ L]
      exact congrArg (Subgroup.map π) (hN₀_max L' hL'_norm hN₀_lt' hL'_le)
    have hK_le_Z : K ≤ Subgroup.center Q :=
      hK_min (K ⊓ Subgroup.center Q) inferInstance inf_le_left
        (Group.IsNilpotent.inf_center_ne_bot_of_normal hK_ne) ▸ inf_le_right
    have hp_dvd_K : p ∣ Nat.card K := by
      obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hQ_p.to_subgroup K)
      have hm0 : m ≠ 0 := by
        rintro rfl; rw [pow_zero] at hm; exact hK_ne (Subgroup.card_eq_one.mp hm)
      exact hm.symm ▸ dvd_pow_self p hm0
    obtain ⟨z₀, hz₀⟩ := exists_prime_orderOf_dvd_card' p hp_dvd_K
    have hZp_norm : (Subgroup.zpowers z₀.1).Normal := ⟨fun g hg q ↦ by
      have hcomm := Subgroup.mem_center_iff.mp (hK_le_Z (Subgroup.zpowers_le.mpr z₀.2 hg)) q
      simpa [hcomm] using hg⟩
    have hZp_ne : Subgroup.zpowers z₀.1 ≠ ⊥ := fun hbot ↦ by
      have hz1 : z₀ = 1 := Subtype.ext (by
        have : z₀.1 ∈ Subgroup.zpowers z₀.1 := Subgroup.mem_zpowers z₀.1
        rwa [hbot, Subgroup.mem_bot] at this)
      rw [hz1, orderOf_one] at hz₀; exact hp.ne_one hz₀.symm
    have hK_eq_Zp : Subgroup.zpowers z₀.1 = K :=
      hK_min _ hZp_norm (Subgroup.zpowers_le.mpr z₀.2) hZp_ne
    have hK_card : Nat.card K = p := by
      rw [← hK_eq_Zp, Nat.card_zpowers, Subgroup.orderOf_coe z₀, hz₀]
    have hQK_card : Nat.card (Q ⧸ K) = p ^ 2 := by
      let φ : Q →* G ⧸ N := QuotientGroup.lift N₀ (QuotientGroup.mk' N)
        (fun g hg ↦ (QuotientGroup.eq_one_iff g).mpr (hN₀_lt.le hg))
      have hφ_surj : Function.Surjective φ := fun q ↦ by
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨π g, rfl⟩
      have hφ_ker : φ.ker = K := by
        ext q; obtain ⟨g, rfl⟩ := hπ q
        change (QuotientGroup.mk g : G ⧸ N) = 1 ↔ π g ∈ N.map π
        rw [QuotientGroup.eq_one_iff]
        refine ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨g', hg', hgg'⟩ ↦ ?_⟩
        have hdiff : g'⁻¹ * g ∈ N₀ := (QuotientGroup.eq_one_iff _).mp
          (by change π (g'⁻¹ * g) = 1; rw [map_mul, map_inv, hgg', inv_mul_cancel])
        simpa using N.mul_mem hg' (hN₀_lt.le hdiff)
      let e : (Q ⧸ K) ≃* (G ⧸ N) := (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)
      exact (Nat.card_congr e.toEquiv).trans hQN_card
    have hQ_card : Nat.card Q = p ^ 3 := by
      have h1 := K.index_mul_card
      rw [Subgroup.index_eq_card, hQK_card, hK_card] at h1
      calc Nat.card Q = p ^ 2 * p := h1.symm
        _ = p ^ 3 := by ring
    have hQ_agemo : (⊤ : Subgroup Q).agemo p 1 = K := by
      have hmap := Subgroup.map_agemo (H := (⊤ : Subgroup G)) (p := p) (k := 1) π
      rw [Subgroup.map_top_of_surjective π hπ] at hmap
      exact hmap.symm
    have hQ_not_exp : ¬ ∀ q : Q, q ^ p = 1 := fun hall ↦ hK_ne (le_bot_iff.mp (hQ_agemo ▸
      Subgroup.agemo_le_iff.mpr fun q _ ↦ by rw [pow_one, Subgroup.mem_bot]; exact hall q))
    have hQ_gen : Subgroup.closure ({π x, π y} : Set Q) = ⊤ := eq_top_iff.mpr fun q _ ↦ by
      obtain ⟨g, rfl⟩ := hπ q
      have hsub : (Subgroup.closure ({x, y} : Set G)).map π ≤
          Subgroup.closure ({π x, π y} : Set Q) := by
        rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
        intro w hw
        rcases hw with rfl | rfl
        · exact Subgroup.subset_closure (Set.mem_insert _ _)
        · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      exact hsub ⟨g, hgen ▸ Subgroup.mem_top g, rfl⟩
    have hpow_mul : ∀ u v : Q, (u * v) ^ p = u ^ p * v ^ p := by
      by_cases hp2 : p = 2
      · subst hp2
        have := isMulCommutative_quotient_of_qr1 hqr N₀ (by rw [hQ_card]; decide)
        exact fun u v ↦ mul_pow_of_isMulCommutative u v 2
      · have hQK_comm := isMulCommutative_of_card_eq_prime_sq hp hQK_card
        have hcomm_K : ∀ u v : Q, comm u v ∈ K := fun u v ↦ by
          rw [← QuotientGroup.eq_one_iff]
          change QuotientGroup.mk (u * v * u⁻¹ * v⁻¹) = (1 : Q ⧸ K)
          simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
          rw [hQK_comm.is_comm.comm (QuotientGroup.mk u : Q ⧸ K)]
          group
        have hcomm_Z : ∀ u v : Q, comm u v ∈ Subgroup.center Q := fun u v ↦ hK_le_Z (hcomm_K u v)
        have hcomm_pow : ∀ u v : Q, comm u v ^ p = 1 := fun u v ↦
          congrArg Subtype.val (hK_card ▸ pow_natCard_eq_one (⟨comm u v, hcomm_K u v⟩ : K))
        intro u v
        rw [central_mul_pow hcomm_Z u v p]
        obtain ⟨k, hk⟩ := prime_dvd_choose_two hp hp2
        rw [hk, pow_mul, hcomm_pow v u, one_pow, mul_one]
    have hP_top : Subgroup.closure ({π x, π y} : Set Q) ≤
        { carrier := {q : Q | q ^ p = 1}
          one_mem' := one_pow p
          mul_mem' := fun {a b} ha hb ↦ by
            change (a * b) ^ p = 1; rw [hpow_mul, ha, hb, one_mul]
          inv_mem' := fun {a} ha ↦ by change a⁻¹ ^ p = 1; rw [inv_pow, ha, inv_one] } := by
      rw [Subgroup.closure_le]
      intro w hw
      rcases hw with rfl | rfl
      · change (π x) ^ p = 1; rw [← map_pow, hx, map_one]
      · change (π y) ^ p = 1; rw [← map_pow, hy, map_one]
    rw [hQ_gen] at hP_top
    exact hQ_not_exp fun q ↦ hP_top (Subgroup.mem_top q)

private lemma key_ohm_one_structure.{u} {p : ℕ} (hp : p.Prime) :
    ∀ n : ℕ, ∀ (G : Type u) [Group G] [Finite G] [Group.IsMetacyclic G],
      Nat.card G = n → IsPGroup p G → IsQuasiRegularMetacyclic p G → ¬ IsCyclic G →
      (∀ x y : G, x ^ p = 1 → y ^ p = 1 → (x * y) ^ p = 1) ∧
      {x : G | x ^ p = 1}.ncard = p ^ 2 := by
  have : Fact p.Prime := ⟨hp⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ _ _ hcard hG hqr hnc
    have : Group.IsNilpotent G := hG.isNilpotent
    have hmul : ∀ x y : G, x ^ p = 1 → y ^ p = 1 → (x * y) ^ p = 1 := fun x y hx hy ↦ by
      let H : Subgroup G := Subgroup.closure ({x, y} : Set G)
      by_cases hH_top : H = ⊤
      · exact pow_prime_mul_of_gen hp hG hqr hnc hx hy hH_top
      · have hxH : x ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
        have hyH : y ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        by_cases hH_cyc : IsCyclic H
        · have := isMulCommutative_of_isCyclic (G := H)
          have h1 : (⟨x, hxH⟩ * ⟨y, hyH⟩ : H) ^ p = 1 := by
            rw [mul_pow_of_isMulCommutative (⟨x, hxH⟩ : H) ⟨y, hyH⟩ p]
            ext; simp [hx, hy]
          exact congrArg Subtype.val h1
        · have hH_lt : Nat.card H < n := by
            rw [← hcard, ← Subgroup.card_top (G := G)]
            exact subgroup_card_lt_of_lt (lt_top_iff_ne_top.mpr hH_top)
          have hH_ih := ih (Nat.card H) hH_lt H rfl (hG.to_subgroup H)
            (isQuasiRegularMetacyclic_subgroup hqr H) hH_cyc
          exact congrArg Subtype.val
            (hH_ih.1 ⟨x, hxH⟩ ⟨y, hyH⟩ (Subtype.ext hx) (Subtype.ext hy))
    let W : Subgroup G :=
      { carrier := {x : G | x ^ p = 1}
        one_mem' := one_pow p
        mul_mem' := fun {a b} ha hb ↦ hmul a b ha hb
        inv_mem' := fun {a} ha ↦ by change a⁻¹ ^ p = 1; rw [inv_pow, ha, inv_one] }
    refine ⟨hmul, ?_⟩
    change (W : Set G).ncard = p ^ 2
    rw [← natCard_subgroup_eq_ncard W]
    have hW_dvd : Nat.card W ∣ p ^ 2 :=
      Group.IsMetacyclic.natCard_dvd_sq_of_pow_prime_eq_one hp (fun w ↦ Subtype.ext w.2)
    obtain ⟨ℓ, hℓ⟩ := IsPGroup.iff_card.mp hG
    have hℓ_ge2 : 2 ≤ ℓ := by
      by_contra hlt
      rcases (by omega : ℓ = 0 ∨ ℓ = 1) with rfl | rfl
      · rw [pow_zero] at hℓ
        have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hℓ).1
        exact hnc inferInstance
      · rw [pow_one] at hℓ; exact hnc (isCyclic_of_prime_card hℓ)
    have hp_dvd_W : p ∣ Nat.card W := by
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p (hℓ ▸ dvd_pow_self p (by omega))
      have hg_W : g ∈ W := by change g ^ p = 1; rw [← hg]; exact pow_orderOf_eq_one g
      have hordW : orderOf (⟨g, hg_W⟩ : W) = p := (Subgroup.orderOf_coe ⟨g, hg_W⟩).symm.trans hg
      rw [← hordW]
      exact orderOf_dvd_natCard _
    obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hW_dvd
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_zero : k = 0 := by omega
      rw [hk_zero, pow_zero] at hk_eq
      exact hp.not_dvd_one (hk_eq ▸ hp_dvd_W)
    rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
    · exfalso
      rw [pow_one] at hk_eq
      obtain ⟨M₁, M₂, hne, hidx₁, hidx₂⟩ :=
        (IsPGroup.not_isCyclic_iff_exists_ne_index_eq_prime hG).mp hnc
      have : M₁.Normal := normal_of_index_eq_prime hp hG hidx₁
      have : M₂.Normal := normal_of_index_eq_prime hp hG hidx₂
      have hM_card : ∀ M : Subgroup G, M.index = p → Nat.card M = p ^ (ℓ - 1) := fun M hidx ↦
        Nat.eq_of_mul_eq_mul_left hp.pos (by
          have hmul := M.index_mul_card
          rw [hidx, hℓ, show p ^ ℓ = p * p ^ (ℓ - 1) by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]] at hmul
          exact hmul)
      have hM_cyc : ∀ M : Subgroup G, M.index = p → IsCyclic M := fun M hidx ↦ by
        by_contra hM_nc
        have hM_lt : Nat.card M < n := by
          rw [hM_card M hidx, ← hcard, hℓ]; exact Nat.pow_lt_pow_right hp.one_lt (by omega)
        have hM_ih := ih (Nat.card M) hM_lt M rfl (hG.to_subgroup M)
          (isQuasiRegularMetacyclic_subgroup hqr M) hM_nc
        have hle : p ^ 2 ≤ Nat.card W := by
          rw [natCard_subgroup_eq_ncard, ← hM_ih.2,
            ← Set.ncard_image_of_injective _ Subtype.val_injective]
          exact Set.ncard_le_ncard (fun _ ⟨z, hz, heq⟩ ↦ heq ▸ congrArg Subtype.val hz)
            (Set.toFinite _)
        rw [hk_eq] at hle; nlinarith [hp.one_lt]
      have : IsCyclic M₁ := hM_cyc M₁ hidx₁
      have : IsCyclic M₂ := hM_cyc M₂ hidx₂
      have hM₁_card : Nat.card M₁ = p ^ (ℓ - 1) := hM_card M₁ hidx₁
      have hM₂_card : Nat.card M₂ = p ^ (ℓ - 1) := hM_card M₂ hidx₂
      obtain ⟨x, hx_gen⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq M₁).mp inferInstance
      obtain ⟨y, hy_gen⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq M₂).mp inferInstance
      have hx_ord : orderOf x = p ^ (ℓ - 1) := by rw [← Nat.card_zpowers, hx_gen, hM₁_card]
      have hW_le_M₁ : W ≤ M₁ := by
        obtain ⟨w₀, hw₀⟩ := exists_prime_orderOf_dvd_card' p (hM₁_card ▸ dvd_pow_self p (by omega))
        have hw₀_W : w₀.1 ∈ W := by
          change w₀.1 ^ p = 1; rw [← hw₀, ← Subgroup.orderOf_coe w₀]; exact pow_orderOf_eq_one w₀.1
        have hzp_eq : Subgroup.zpowers w₀.1 = W :=
          subgroup_eq_of_le_of_card_le (Subgroup.zpowers_le.mpr hw₀_W)
            (by rw [Nat.card_zpowers, Subgroup.orderOf_coe w₀, hw₀, hk_eq])
        rw [← hzp_eq, Subgroup.zpowers_le]; exact w₀.2
      have hM₁_coatom : IsCoatom M₁ := (IsPGroup.isCoatom_iff_index_eq_prime hG).mpr hidx₁
      have hsup_top : M₁ ⊔ M₂ = ⊤ := hM₁_coatom.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦
        hne (subgroup_eq_of_le_of_card_le (heq.symm ▸ le_sup_right)
          (by rw [hM₁_card, hM₂_card])).symm)
      have hy_not_M₁ : y ∉ M₁ := fun hyM₁ ↦
        hne (subgroup_eq_of_le_of_card_le (hy_gen ▸ Subgroup.zpowers_le.mpr hyM₁)
          (by rw [hM₁_card, hM₂_card])).symm
      have hinf_card : Nat.card ↥(M₁ ⊓ M₂) = p ^ (ℓ - 2) := by
        let e2 := QuotientGroup.quotientInfEquivProdNormalQuotient M₁ M₂
        let eTop : (M₁ ⊔ M₂ : Subgroup G) ≃* G :=
          (MulEquiv.subgroupCongr hsup_top).trans Subgroup.topEquiv
        have hmap : (M₂.subgroupOf (M₁ ⊔ M₂)).map eTop.toMonoidHom = M₂ := by
          ext g
          refine ⟨by rintro ⟨⟨z, _⟩, hz, rfl⟩; exact hz,
            fun hg ↦ ⟨⟨g, Subgroup.mem_sup_right hg⟩, hg, rfl⟩⟩
        have h1 : Nat.card (M₁ ⧸ M₂.subgroupOf M₁) = p := by
          rw [Nat.card_congr (e2.trans (QuotientGroup.congr _ M₂ eTop hmap)).toEquiv,
            ← Subgroup.index_eq_card, hidx₂]
        have h2 := (M₂.subgroupOf M₁).index_mul_card
        rw [Subgroup.index_eq_card, h1, hM₁_card] at h2
        have hsub : Nat.card ↥(M₂.subgroupOf M₁) = Nat.card ↥(M₁ ⊓ M₂) := Nat.card_congr
          { toFun := fun z ↦ ⟨z.1.1, z.1.2, z.2⟩
            invFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, z.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [hsub, show p ^ (ℓ - 1) = p * p ^ (ℓ - 2) by
          rw [← pow_succ', show ℓ - 2 + 1 = ℓ - 1 by omega]] at h2
        exact Nat.eq_of_mul_eq_mul_left hp.pos h2
      have hxp_mem_inf : x ^ p ∈ M₁ ⊓ M₂ :=
        ⟨M₁.pow_mem (hx_gen ▸ Subgroup.mem_zpowers x) p,
          (QuotientGroup.eq_one_iff _).mp (by
            change (QuotientGroup.mk x : G ⧸ M₂) ^ p = 1
            rw [← hidx₂, Subgroup.index_eq_card]; exact pow_natCard_eq_one _)⟩
      have hyp_mem_inf : y ^ p ∈ M₁ ⊓ M₂ :=
        ⟨(QuotientGroup.eq_one_iff _).mp (by
            change (QuotientGroup.mk y : G ⧸ M₁) ^ p = 1
            rw [← hidx₁, Subgroup.index_eq_card]; exact pow_natCard_eq_one _),
          M₂.pow_mem (hy_gen ▸ Subgroup.mem_zpowers y) p⟩
      have hxp_ord : orderOf (x ^ p) = p ^ (ℓ - 2) := by
        rw [orderOf_pow' x hp.ne_zero, hx_ord,
          Nat.gcd_eq_right (dvd_pow_self p (by omega)),
          show p ^ (ℓ - 1) = p ^ (ℓ - 2) * p by
            rw [← pow_succ, show ℓ - 2 + 1 = ℓ - 1 by omega],
          Nat.mul_div_cancel _ hp.pos]
      have hinf_eq_xp : Subgroup.zpowers (x ^ p) = M₁ ⊓ M₂ :=
        subgroup_eq_of_le_of_card_le (Subgroup.zpowers_le.mpr hxp_mem_inf)
          (by rw [Nat.card_zpowers, hxp_ord, hinf_card])
      have hinf_le_Z : M₁ ⊓ M₂ ≤ Subgroup.center G := fun z hz ↦
        Subgroup.mem_center_iff.mpr fun g ↦ by
          have hc₁ := isMulCommutative_of_isCyclic (G := M₁)
          have hc₂ := isMulCommutative_of_isCyclic (G := M₂)
          have hcent : Subgroup.centralizer ({z} : Set G) = ⊤ := eq_top_iff.mpr (hsup_top ▸ sup_le
            (fun a ha w hw ↦ (Set.mem_singleton_iff.mp hw) ▸
              (congrArg Subtype.val (hc₁.is_comm.comm (⟨a, ha⟩ : M₁) ⟨z, hz.1⟩)).symm)
            (fun a ha w hw ↦ (Set.mem_singleton_iff.mp hw) ▸
              (congrArg Subtype.val (hc₂.is_comm.comm (⟨a, ha⟩ : M₂) ⟨z, hz.2⟩)).symm))
          exact (Subgroup.mem_centralizer_iff.mp (hcent ▸ Subgroup.mem_top g) z rfl).symm
      have hQinf_card : Nat.card (G ⧸ (M₁ ⊓ M₂)) = p ^ 2 :=
        Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) (by
          have hmul := (M₁ ⊓ M₂).index_mul_card
          rw [Subgroup.index_eq_card, hinf_card, hℓ, show p ^ ℓ = p ^ 2 * p ^ (ℓ - 2) by
            rw [← pow_add, show 2 + (ℓ - 2) = ℓ by omega]] at hmul
          exact hmul)
      have hQinf_comm := isMulCommutative_of_card_eq_prime_sq hp hQinf_card
      have hcomm_inf : ∀ a b : G, comm a b ∈ M₁ ⊓ M₂ := fun a b ↦ by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk (a * b * a⁻¹ * b⁻¹) = (1 : G ⧸ (M₁ ⊓ M₂))
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        rw [hQinf_comm.is_comm.comm (QuotientGroup.mk a : G ⧸ (M₁ ⊓ M₂))]; group
      have hcomm_Z : ∀ a b : G, comm a b ∈ Subgroup.center G := fun a b ↦ hinf_le_Z (hcomm_inf a b)
      obtain ⟨r₀, hr₀⟩ := Subgroup.mem_zpowers_iff.mp (hinf_eq_xp ▸ hyp_mem_inf)
      let r : ℕ := r₀.natMod (p ^ (ℓ - 2))
      have hyp_eq : y ^ p = (x ^ p) ^ r := by
        rw [← hr₀]
        exact zpow_eq_pow_natMod (pow_ne_zero _ hp.ne_zero) (hxp_ord ▸ pow_orderOf_eq_one _) r₀
      let u : G := (x ^ r)⁻¹
      have hu_M₁ : u ∈ M₁ := M₁.inv_mem (M₁.pow_mem (hx_gen ▸ Subgroup.mem_zpowers x) r)
      have hup_yp : u ^ p * y ^ p = 1 := by
        dsimp only [u]; rw [inv_pow, ← pow_mul, mul_comm r p, pow_mul, hyp_eq, inv_mul_cancel]
      have hup_Z : u ^ p ∈ Subgroup.center G := hinf_le_Z (by
        dsimp only [u]; rw [inv_pow, ← pow_mul, mul_comm r p, pow_mul]
        exact (M₁ ⊓ M₂).inv_mem ((M₁ ⊓ M₂).pow_mem hxp_mem_inf r))
      have hcomm_yu_pow : comm y u ^ p = 1 := by
        rw [← central_comm_pow_right hcomm_Z y u p]
        simp only [comm]; rw [Subgroup.mem_center_iff.mp hup_Z y]; group
      have huy_not_M₁ : u * y ∉ M₁ := fun hmem ↦
        hy_not_M₁ (by simpa using M₁.mul_mem (M₁.inv_mem hu_M₁) hmem)
      by_cases hp2 : p = 2
      · subst hp2
        rcases (by omega : ℓ = 2 ∨ ℓ = 3 ∨ 4 ≤ ℓ) with rfl | rfl | hℓ4
        · have := isMulCommutative_of_card_eq_prime_sq Nat.prime_two hℓ
          exact huy_not_M₁ (hW_le_M₁ (by
            change (u * y) ^ 2 = 1; rw [mul_pow_of_isMulCommutative, hup_yp]))
        · have : IsMulCommutative G := by
            have := isMulCommutative_quotient_of_qr1 hqr ⊥ (by
              rw [Nat.card_congr QuotientGroup.quotientBot.toEquiv, hℓ]; norm_num)
            exact isMulCommutative_of_mulEquiv QuotientGroup.quotientBot
          exact huy_not_M₁ (hW_le_M₁ (by
            change (u * y) ^ 2 = 1; rw [mul_pow_of_isMulCommutative, hup_yp]))
        · obtain ⟨a₀, ha₀⟩ := Subgroup.mem_zpowers_iff.mp (hinf_eq_xp ▸ hcomm_inf y u)
          let a : ℕ := a₀.natMod (2 ^ (ℓ - 2))
          have hcyu_eq : comm y u = (x ^ 2) ^ a := by
            rw [← ha₀]
            exact zpow_eq_pow_natMod (pow_ne_zero _ (by decide))
              (hxp_ord ▸ pow_orderOf_eq_one _) a₀
          have h2a_dvd : 2 ^ (ℓ - 2) ∣ a * 2 := by
            rw [← hxp_ord, orderOf_dvd_iff_pow_eq_one, pow_mul, ← hcyu_eq]; exact hcomm_yu_pow
          have h2_dvd_a : 2 ∣ a := by
            have h1 : 2 ^ (ℓ - 3) * 2 ∣ a * 2 := by
              rwa [← pow_succ, show ℓ - 3 + 1 = ℓ - 2 by omega]
            exact dvd_trans (dvd_pow_self 2 (by omega : ℓ - 3 ≠ 0))
              (Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2) h1)
          obtain ⟨b, hb⟩ := h2_dvd_a
          let w : G := (x ^ 2) ^ b
          have hw_inf : w ∈ M₁ ⊓ M₂ := (M₁ ⊓ M₂).pow_mem hxp_mem_inf b
          have hw_sq : w ^ 2 = comm y u := by
            dsimp only [w]; rw [← pow_mul, mul_comm b 2, ← hb, hcyu_eq]
          have hwy_sq : (w * (u * y)) ^ 2 = 1 := by
            rw [Commute.mul_pow (Subgroup.mem_center_iff.mp (hinf_le_Z hw_inf) (u * y)).symm,
              hw_sq, central_mul_pow hcomm_Z u y 2, hup_yp, one_mul,
              show Nat.choose 2 2 = 1 by decide, pow_one, ← pow_two, hcomm_yu_pow]
          have hwy_M₁ : w * (u * y) ∈ M₁ := hW_le_M₁ hwy_sq
          exact huy_not_M₁ (by simpa using M₁.mul_mem (M₁.inv_mem hw_inf.1) hwy_M₁)
      · exact huy_not_M₁ (hW_le_M₁ (by
          change (u * y) ^ p = 1
          rw [central_mul_pow hcomm_Z u y p, hup_yp, one_mul]
          obtain ⟨q, hq⟩ := prime_dvd_choose_two hp hp2
          rw [hq, pow_mul, hcomm_yu_pow, one_pow]))
    · exact hk_eq

private lemma ohm_one_mem_iff_and_card {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] [Group.IsMetacyclic G]
    (hG : IsPGroup p G) (hqr : IsQuasiRegularMetacyclic p G) (hnc : ¬ IsCyclic G) :
    (∀ x : G, x ∈ (⊤ : Subgroup G).ohm p 1 ↔ x ^ p = 1) ∧
    Nat.card ↥((⊤ : Subgroup G).ohm p 1) = p ^ 2 := by
  obtain ⟨hmul, hcard⟩ := key_ohm_one_structure hp (Nat.card G) G rfl hG hqr hnc
  let W : Subgroup G :=
    { carrier := {x : G | x ^ p = 1}
      one_mem' := one_pow p
      mul_mem' := fun {a b} ha hb ↦ hmul a b ha hb
      inv_mem' := fun {a} ha ↦ by change a⁻¹ ^ p = 1; rw [inv_pow, ha, inv_one] }
  have hW_eq : (⊤ : Subgroup G).ohm p 1 = W := le_antisymm
    (Subgroup.ohm_le_iff.mpr fun x _ hx ↦ by change x ^ p = 1; simpa only [pow_one] using hx)
    (fun x hx ↦ Subgroup.mem_ohm_of_pow_eq_one trivial (by rw [pow_one]; exact hx))
  refine ⟨fun x ↦ by rw [hW_eq]; rfl, ?_⟩
  rw [hW_eq, natCard_subgroup_eq_ncard]
  exact hcard

/-! ### 4. Cyclic $p$-Groups, Exponents, and $|\Omega_k(G)|$ -/

private lemma exists_orderOf_eq_exponent_of_isPGroup {p e : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] (hG : IsPGroup p G) (hexp : Monoid.exponent G = p ^ e) :
    ∃ g : G, orderOf g = p ^ e := by
  have : Fact p.Prime := ⟨hp⟩
  cases e with
  | zero => exact ⟨1, by simp⟩
  | succ e' =>
    by_contra hnone
    push Not at hnone
    have hall : ∀ g : G, g ^ (p ^ e') = 1 := fun g ↦ by
      obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hG g
      have hkle : k ≤ e' + 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
        (by rw [← hk, ← hexp]; exact Monoid.order_dvd_exponent g)
      have hkne : k ≠ e' + 1 := fun heq ↦ hnone g (hk.trans (congrArg (p ^ ·) heq))
      exact orderOf_dvd_iff_pow_eq_one.mp (hk.symm ▸ pow_dvd_pow p (by omega))
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (hexp ▸ Monoid.exponent_dvd_of_forall_pow_eq_one hall)
    omega

private lemma exponent_le_and_eq_iff_isCyclic {p ℓ e : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G)
    (hcard : Nat.card G = p ^ ℓ) (hexp : Monoid.exponent G = p ^ e) :
    e ≤ ℓ ∧ (e = ℓ ↔ IsCyclic G) := by
  obtain ⟨g, hg⟩ := exists_orderOf_eq_exponent_of_isPGroup hp hG hexp
  have he_le : e ≤ ℓ := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (by rw [← hg, ← hcard]; exact orderOf_dvd_natCard g)
  refine ⟨he_le, ⟨fun heq ↦ isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨g, by rw [hg, hcard, heq]⟩,
    fun hcyc ↦ ?_⟩⟩
  obtain ⟨a, ha⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
  have hℓ_le : ℓ ≤ e := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (by rw [← hcard, ← ha, ← hexp]; exact Monoid.order_dvd_exponent a)
  omega

private lemma card_le_two_mul_exponent_of_isMetacyclic {p ℓ e : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] [Group.IsMetacyclic G]
    (hG : IsPGroup p G) (hcard : Nat.card G = p ^ ℓ) (hexp : Monoid.exponent G = p ^ e) :
    ℓ ≤ 2 * e := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨A, hA_norm, hA_cyc, hQA_cyc⟩ := (Group.isMetacyclic_iff (G := G)).mp inferInstance
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hG.to_subgroup A)
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp (hG.to_quotient A)
  have hsum : a + b = ℓ := by
    have h1 := A.index_mul_card
    rw [Subgroup.index_eq_card, ha, hb, hcard, ← pow_add, add_comm] at h1
    exact Nat.pow_right_injective hp.one_lt h1
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hA_cyc
  have ha_le : a ≤ e := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (by rw [← ha, ← hx, ← Subgroup.orderOf_coe x, ← hexp]; exact Monoid.order_dvd_exponent x.1)
  obtain ⟨q, hq⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hQA_cyc
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  have hb_le : b ≤ e := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (by
      rw [← hb, ← hq]
      exact orderOf_dvd_iff_pow_eq_one.mpr (by
        rw [← QuotientGroup.mk_pow, ← hexp, Monoid.pow_exponent_eq_one, QuotientGroup.mk_one]))
  omega

private lemma ncard_pow_primePow_eq_one_of_isCyclic {p e : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] [hcyc : IsCyclic G] (hcard : Nat.card G = p ^ e) (k : ℕ) :
    {x : G | x ^ (p ^ k) = 1}.ncard = p ^ min k e := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
  have hg_ord : orderOf g = p ^ e := hg.trans hcard
  let m : ℕ := min k e
  let d : ℕ := p ^ (e - m)
  have hdm : d * p ^ m = p ^ e := by rw [← pow_add, Nat.sub_add_cancel (Nat.min_le_right k e)]
  have hbij : Set.ncard {x : G | x ^ (p ^ k) = 1} = (Finset.range (p ^ m)).card := by
    rw [← Set.ncard_coe_finset]
    refine (Set.ncard_congr (fun (j : ℕ) _ ↦ g ^ (j * d)) ?_ ?_ ?_).symm
    · intro j _
      change (g ^ (j * d)) ^ (p ^ k) = 1
      obtain ⟨q, hq⟩ : p ^ e ∣ d * p ^ k := by
        dsimp only [d]; rw [← pow_add]; exact pow_dvd_pow p (by omega)
      rw [← pow_mul, mul_assoc, hq, ← mul_assoc, mul_comm j (p ^ e), mul_assoc, pow_mul,
        ← hg_ord, pow_orderOf_eq_one, one_pow]
    · intro j₁ j₂ hj₁ hj₂ heq
      rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
      have hmod := pow_eq_pow_iff_modEq.mp heq
      rw [hg_ord] at hmod
      have hlt₁ : j₁ * d < p ^ e := by
        rw [← hdm, mul_comm d]; exact Nat.mul_lt_mul_of_pos_right hj₁ (pow_pos hp.pos _)
      have hlt₂ : j₂ * d < p ^ e := by
        rw [← hdm, mul_comm d]; exact Nat.mul_lt_mul_of_pos_right hj₂ (pow_pos hp.pos _)
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hmod
    · intro x hx
      have htop : Subgroup.zpowers g = ⊤ :=
        subgroup_eq_of_le_of_card_le le_top (by rw [Nat.card_zpowers, Subgroup.card_top, hg])
      obtain ⟨r₀, hr₀⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top x)
      let r : ℕ := r₀.natMod (p ^ e)
      have hx_eq : x = g ^ r := hr₀.symm.trans
        (zpow_eq_pow_natMod (pow_ne_zero _ hp.ne_zero) (hg_ord ▸ pow_orderOf_eq_one g) r₀)
      have hr_lt : r < p ^ e := Int.natMod_lt (pow_ne_zero e hp.ne_zero)
      have hr_dvd : p ^ e ∣ r * p ^ k := by
        rw [← hg_ord, orderOf_dvd_iff_pow_eq_one, pow_mul, ← hx_eq]; exact hx
      have hd_dvd : d ∣ r := by
        dsimp only [d]
        rcases le_total k e with hke | hek
        · have hm_k : m = k := min_eq_left hke
          have h1 : p ^ (e - m) * p ^ k ∣ r * p ^ k := by
            have hpow : p ^ (e - m) * p ^ k = p ^ e := by
              rw [← hm_k, ← pow_add, Nat.sub_add_cancel (Nat.min_le_right k e)]
            rwa [hpow]
          exact Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.pos k) h1
        · have hm_e : m = e := min_eq_right hek
          rw [hm_e, Nat.sub_self, pow_zero]
          exact one_dvd r
      obtain ⟨j, hj_eq⟩ := hd_dvd
      have hj_lt : j < p ^ m := Nat.lt_of_mul_lt_mul_left (hdm.symm ▸ (hj_eq ▸ hr_lt))
      exact ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr hj_lt), by rw [mul_comm, ← hj_eq, ← hx_eq]⟩
  rw [hbij, Finset.card_range]

private lemma subgroupOrderCount_primePow_of_isCyclic {p e t : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] [hcyc : IsCyclic G]
    (hcard : Nat.card G = p ^ e) (ht : t ≤ e) :
    subgroupOrderCount G (p ^ t) = 1 := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hcyc
  have hg_ord : orderOf g = p ^ e := hg.trans hcard
  let H₀ : Subgroup G := Subgroup.zpowers (g ^ (p ^ (e - t)))
  have hH₀_card : Nat.card H₀ = p ^ t := by
    rw [Nat.card_zpowers, orderOf_pow' g (pow_ne_zero _ hp.ne_zero), hg_ord,
      Nat.gcd_eq_right (pow_dvd_pow p (Nat.sub_le e t)),
      show p ^ e = p ^ t * p ^ (e - t) by rw [← pow_add, Nat.add_sub_of_le ht],
      Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  have hOm_card : {x : G | x ^ (p ^ t) = 1}.ncard = p ^ t := by
    rw [ncard_pow_primePow_eq_one_of_isCyclic hp hcard t, min_eq_left ht]
  have hsing : {H : Subgroup G | Nat.card H = p ^ t} = {H₀} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hH ↦ ?_, fun heq ↦ heq ▸ hH₀_card⟩
    have hEq : ∀ K : Subgroup G, Nat.card K = p ^ t → (K : Set G) = {x : G | x ^ (p ^ t) = 1} :=
      fun K hK ↦ Set.eq_of_subset_of_ncard_le
        (fun x hx ↦ congrArg Subtype.val (hK ▸ pow_natCard_eq_one (⟨x, hx⟩ : K)))
        (by rw [hOm_card, ← natCard_subgroup_eq_ncard, hK]) (Set.toFinite _)
    exact SetLike.coe_set_eq.mp ((hEq H hH).trans (hEq H₀ hH₀_card).symm)
  rw [subgroupOrderCount_def, hsing, Set.ncard_singleton]

private lemma ncard_preimage_quotientGroup_mk {G : Type*} [Group G] [Finite G]
    (W : Subgroup G) [W.Normal] (S : Set (G ⧸ W)) :
    (QuotientGroup.mk ⁻¹' S).ncard = Nat.card W * S.ncard := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (G ⧸ W) := Fintype.ofFinite (G ⧸ W)
  rw [Set.ncard_eq_toFinset_card' (QuotientGroup.mk ⁻¹' S), Set.ncard_eq_toFinset_card' S]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := (QuotientGroup.mk : G → G ⧸ W))
    (s := (QuotientGroup.mk ⁻¹' S).toFinset) (t := S.toFinset)
    (fun g hg ↦ by simpa using hg)
  rw [hfib]
  have hconst : ∀ q ∈ S.toFinset,
      ((QuotientGroup.mk ⁻¹' S).toFinset.filter fun g ↦
        (QuotientGroup.mk g : G ⧸ W) = q).card = Nat.card W := by
    intro q hq
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← Set.ncard_coe_finset, natCard_subgroup_eq_ncard]
    refine Set.ncard_congr (fun (g : G) _ ↦ g₀⁻¹ * g) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
    · intro g hg
      simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset, Set.mem_preimage] at hg
      rw [SetLike.mem_coe, ← QuotientGroup.eq_one_iff]
      simp [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hg.2]
    · intro w hw
      refine ⟨g₀ * w, ?_, by simp⟩
      have hmk : (QuotientGroup.mk (g₀ * w) : G ⧸ W) = QuotientGroup.mk g₀ := by
        rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff w).mpr hw, mul_one]
      simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset, Set.mem_preimage]
      exact ⟨hmk ▸ Set.mem_toFinset.mp hq, hmk⟩
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma quotient_ohm_one_card_and_exponent {p ℓ e : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] [Group.IsMetacyclic G]
    (hG : IsPGroup p G) (hqr : IsQuasiRegularMetacyclic p G)
    (hcard : Nat.card G = p ^ ℓ) (hexp : Monoid.exponent G = p ^ e) (hlt : e < ℓ) :
    let W := (⊤ : Subgroup G).ohm p 1
    Nat.card (G ⧸ W) = p ^ (ℓ - 2) ∧ Monoid.exponent (G ⧸ W) = p ^ (e - 1) ∧
      1 ≤ e ∧ 2 ≤ ℓ := by
  intro W
  have hnc : ¬ IsCyclic G := fun hcyc ↦ by
    have := (exponent_le_and_eq_iff_isCyclic hp hG hcard hexp).2.mpr hcyc; omega
  have he_pos : 1 ≤ e := by
    by_contra he0
    have he_zero : e = 0 := by omega
    rw [he_zero, pow_zero] at hexp
    have htriv : ∀ g : G, g = 1 := fun g ↦ by simpa [hexp] using Monoid.pow_exponent_eq_one g
    have : Subsingleton G := ⟨fun a b ↦ by rw [htriv a, htriv b]⟩
    exact hnc inferInstance
  have hℓ_ge2 : 2 ≤ ℓ := by omega
  obtain ⟨hW_mem, hW_card⟩ := ohm_one_mem_iff_and_card hp hG hqr hnc
  have hQW_card : Nat.card (G ⧸ W) = p ^ (ℓ - 2) :=
    Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (by
      have h1 := W.index_mul_card
      rw [Subgroup.index_eq_card, hcard] at h1
      dsimp only [W] at h1
      rw [hW_card] at h1
      exact h1.trans (by rw [← pow_add, Nat.sub_add_cancel hℓ_ge2]))
  have hpow_iff : ∀ k : ℕ, 1 ≤ k →
      ((∀ x : G, x ^ (p ^ k) = 1) ↔ (∀ q : G ⧸ W, q ^ (p ^ (k - 1)) = 1)) := fun k hk ↦
    ⟨fun hall q ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hW_mem, ← pow_mul, ← pow_succ,
        Nat.sub_add_cancel hk]
      exact hall x,
     fun hall x ↦ by
      have h1 : (QuotientGroup.mk x : G ⧸ W) ^ (p ^ (k - 1)) = 1 := hall _
      rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hW_mem, ← pow_mul, ← pow_succ,
        Nat.sub_add_cancel hk] at h1⟩
  have hQW_exp_dvd : Monoid.exponent (G ⧸ W) ∣ p ^ (e - 1) :=
    Monoid.exponent_dvd_of_forall_pow_eq_one
      ((hpow_iff e he_pos).mp fun x ↦ hexp ▸ Monoid.pow_exponent_eq_one x)
  obtain ⟨e', he'_le, he'_eq⟩ := (Nat.dvd_prime_pow hp).mp hQW_exp_dvd
  have he_le_succ : e ≤ e' + 1 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    (hexp ▸ Monoid.exponent_dvd_of_forall_pow_eq_one
      ((hpow_iff (e' + 1) (by omega)).mpr fun q ↦ by
        simpa only [Nat.add_sub_cancel, ← he'_eq] using Monoid.pow_exponent_eq_one q))
  exact ⟨hQW_card, (show e' = e - 1 by omega) ▸ he'_eq, he_pos, hℓ_ge2⟩

private lemma ncard_pow_primePow_eq_one_of_isQuasiRegularMetacyclic.{u} {p : ℕ} (hp : p.Prime) :
    ∀ ℓ : ℕ, ∀ (e k : ℕ) (G : Type u) [Group G] [Finite G] [Group.IsMetacyclic G],
      IsPGroup p G → IsQuasiRegularMetacyclic p G →
      Nat.card G = p ^ ℓ → Monoid.exponent G = p ^ e →
      {x : G | x ^ (p ^ k) = 1}.ncard = p ^ min (min (2 * k) (k + (ℓ - e))) ℓ := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro e k G _ _ _ hG hqr hcard hexp
    obtain ⟨he_le, he_iff⟩ := exponent_le_and_eq_iff_isCyclic hp hG hcard hexp
    rcases eq_or_lt_of_le he_le with rfl | hlt
    · have : IsCyclic G := he_iff.mp rfl
      rw [ncard_pow_primePow_eq_one_of_isCyclic hp hcard k]
      congr 1; omega
    · cases k with
      | zero =>
        have hsing : {x : G | x ^ (p ^ 0) = 1} = {1} := by ext x; simp
        rw [hsing, Set.ncard_singleton]; simp
      | succ k' =>
        have hnc : ¬ IsCyclic G := fun hcyc ↦ by have := he_iff.mpr hcyc; omega
        let W : Subgroup G := (⊤ : Subgroup G).ohm p 1
        obtain ⟨hW_mem, hW_card⟩ := ohm_one_mem_iff_and_card hp hG hqr hnc
        obtain ⟨hQW_card, hQW_exp, he_pos, hℓ_ge2⟩ :=
          quotient_ohm_one_card_and_exponent hp hG hqr hcard hexp hlt
        have hpre : {x : G | x ^ (p ^ (k' + 1)) = 1} =
            QuotientGroup.mk ⁻¹' {q : G ⧸ W | q ^ (p ^ k') = 1} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, ← QuotientGroup.mk_pow,
            QuotientGroup.eq_one_iff]
          dsimp only [W]
          rw [hW_mem, ← pow_mul, ← pow_succ]
        rw [hpre, ncard_preimage_quotientGroup_mk W, hW_card,
          ih (ℓ - 2) (by omega) (e - 1) k' (G ⧸ W) (hG.to_quotient W)
            (isQuasiRegularMetacyclic_quotient hqr W) hQW_card hQW_exp, ← pow_add]
        congr 1; omega

/-! ### 5. Fact 2.7 and Corollary 2.8 -/

private lemma ncard_cyclic_subgroups_mul {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    {G : Type*} [Group G] [Finite G] (hG : IsPGroup p G) :
    (p - 1) * p ^ (t - 1) * {H : Subgroup G | Nat.card H = p ^ t ∧ IsCyclic H}.ncard +
      {x : G | x ^ (p ^ (t - 1)) = 1}.ncard = {x : G | x ^ (p ^ t) = 1}.ncard := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype G := Fintype.ofFinite G
  have hdisj : Disjoint {x : G | orderOf x = p ^ t} {x : G | x ^ (p ^ (t - 1)) = 1} :=
    Set.disjoint_left.mpr fun x hord hpow ↦ by
      have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
        (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow)
      omega
  have hunion : {x : G | orderOf x = p ^ t} ∪ {x : G | x ^ (p ^ (t - 1)) = 1} =
      {x : G | x ^ (p ^ t) = 1} := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ h.elim (fun hord ↦ hord ▸ pow_orderOf_eq_one x) (fun hpow ↦ by
      rw [show p ^ t = p ^ (t - 1) * p by rw [← pow_succ, Nat.sub_add_cancel ht],
        pow_mul, hpow, one_pow]), fun hpow ↦ ?_⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hG x
    have hkle : k ≤ t := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
      (hk ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow)
    rcases eq_or_lt_of_le hkle with rfl | hklt
    · exact Or.inl hk
    · exact Or.inr (orderOf_dvd_iff_pow_eq_one.mp (hk.symm ▸ pow_dvd_pow p (by omega)))
  have hadd : {x : G | orderOf x = p ^ t}.ncard + {x : G | x ^ (p ^ (t - 1)) = 1}.ncard =
      {x : G | x ^ (p ^ t) = 1}.ncard := by
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]
  have hE_card : ({x : G | orderOf x = p ^ t}).toFinset.card =
      (p - 1) * p ^ (t - 1) *
        ({H : Subgroup G | Nat.card H = p ^ t ∧ IsCyclic H}).toFinset.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun x : G ↦ Subgroup.zpowers x)
      (s := ({x : G | orderOf x = p ^ t}).toFinset)
      (t := ({H : Subgroup G | Nat.card H = p ^ t ∧ IsCyclic H}).toFinset)
      (fun x hx ↦ by
        simp only [Finset.mem_coe, Set.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢
        exact ⟨by rw [Nat.card_zpowers, hx], inferInstance⟩)
    rw [hfib]
    have hconst : ∀ H ∈ ({H : Subgroup G | Nat.card H = p ^ t ∧ IsCyclic H}).toFinset,
        (({x : G | orderOf x = p ^ t}).toFinset.filter fun x ↦ Subgroup.zpowers x = H).card =
        (p - 1) * p ^ (t - 1) := by
      intro H hH
      obtain ⟨hH_card, hH_cyc⟩ := Set.mem_toFinset.mp hH
      have : Fintype H := Fintype.ofFinite H
      have : IsCyclic H := hH_cyc
      have hH_fcard : Fintype.card H = p ^ t := by rw [← Nat.card_eq_fintype_card, hH_card]
      have htot := IsCyclic.card_orderOf_eq_totient (α := H) (d := p ^ t) (by rw [hH_fcard])
      rw [Nat.totient_prime_pow hp (by omega : 0 < t), mul_comm] at htot
      rw [← htot]
      refine Finset.card_bij
        (fun x hx ↦ ⟨x, (Finset.mem_filter.mp hx).2 ▸ Subgroup.mem_zpowers x⟩)
        (fun x hx ↦ by
          obtain ⟨hx1, _⟩ := Finset.mem_filter.mp hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← Subgroup.orderOf_coe]
          exact Set.mem_toFinset.mp hx1)
        (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
        (fun ⟨x, hxH⟩ hx ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hord_x : orderOf x = p ^ t := (Subgroup.orderOf_coe ⟨x, hxH⟩).trans hx
          have hzp_eq : Subgroup.zpowers x = H :=
            subgroup_eq_of_le_of_card_le (Subgroup.zpowers_le.mpr hxH)
              (by rw [Nat.card_zpowers, hord_x, hH_card])
          exact ⟨x, Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hord_x, hzp_eq⟩, rfl⟩)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hadd, Set.ncard_eq_toFinset_card' {x : G | orderOf x = p ^ t},
    Set.ncard_eq_toFinset_card' {H : Subgroup G | Nat.card H = p ^ t ∧ IsCyclic H}, hE_card]

private lemma not_isCyclic_iff_ohm_one_le {p : ℕ} (hp : p.Prime)
    {G : Type*} [Group G] [Finite G] [Group.IsMetacyclic G]
    (hG : IsPGroup p G) (hqr : IsQuasiRegularMetacyclic p G) (hnc : ¬ IsCyclic G)
    (H : Subgroup G) :
    ¬ IsCyclic H ↔ (⊤ : Subgroup G).ohm p 1 ≤ H := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hW_mem, hW_card⟩ := ohm_one_mem_iff_and_card hp hG hqr hnc
  constructor
  · intro hH_nc
    obtain ⟨hHW_mem, hHW_card⟩ :=
      ohm_one_mem_iff_and_card hp (hG.to_subgroup H) (isQuasiRegularMetacyclic_subgroup hqr H) hH_nc
    let WH : Subgroup G := ((⊤ : Subgroup H).ohm p 1).map H.subtype
    have hWH_le : WH ≤ (⊤ : Subgroup G).ohm p 1 := by
      rintro _ ⟨z, hz, rfl⟩
      exact (hW_mem z.1).mpr (congrArg Subtype.val ((hHW_mem z).mp hz))
    have hWH_card : Nat.card WH = p ^ 2 :=
      (Nat.card_congr (((⊤ : Subgroup H).ohm p 1).equivMapOfInjective H.subtype
        Subtype.val_injective).toEquiv).symm.trans hHW_card
    have hWH_eq : WH = (⊤ : Subgroup G).ohm p 1 :=
      subgroup_eq_of_le_of_card_le hWH_le (by rw [hW_card, hWH_card])
    rw [← hWH_eq]
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  · intro hW_le hH_cyc
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hG.to_subgroup H)
    have hsub : ((⊤ : Subgroup G).ohm p 1 : Set G) ⊆ Subtype.val '' {z : H | z ^ (p ^ 1) = 1} :=
      fun x hx ↦ ⟨⟨x, hW_le hx⟩,
        Subtype.ext (by rw [Subgroup.coe_pow, pow_one, Subgroup.coe_one]; exact (hW_mem x).mp hx),
        rfl⟩
    have hle : p ^ 2 ≤ p ^ min 1 m := by
      rw [← hW_card, natCard_subgroup_eq_ncard, ← ncard_pow_primePow_eq_one_of_isCyclic hp hm 1,
        ← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hle' := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
    omega

private lemma ncard_noncyclic_subgroups_eq {p t : ℕ} (hp : p.Prime) (ht : 2 ≤ t)
    {G : Type*} [Group G] [Finite G] [Group.IsMetacyclic G]
    (hG : IsPGroup p G) (hqr : IsQuasiRegularMetacyclic p G) (hnc : ¬ IsCyclic G) :
    {H : Subgroup G | Nat.card H = p ^ t ∧ ¬ IsCyclic H}.ncard =
      subgroupOrderCount (G ⧸ (⊤ : Subgroup G).ohm p 1) (p ^ (t - 2)) := by
  let W : Subgroup G := (⊤ : Subgroup G).ohm p 1
  obtain ⟨_, hW_card⟩ := ohm_one_mem_iff_and_card hp hG hqr hnc
  let π : G →* G ⧸ W := QuotientGroup.mk' W
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective W
  rw [subgroupOrderCount_def]
  have hcard_comap : ∀ K : Subgroup (G ⧸ W), Nat.card (K.comap π) = p ^ 2 * Nat.card K := fun K ↦ by
    rw [natCard_subgroup_eq_ncard, natCard_subgroup_eq_ncard]
    change (QuotientGroup.mk ⁻¹' (K : Set (G ⧸ W))).ncard = _
    rw [ncard_preimage_quotientGroup_mk W (K : Set (G ⧸ W)), hW_card]
  refine (Set.ncard_congr (fun (K : Subgroup (G ⧸ W)) _ ↦ K.comap π) ?_ ?_ ?_).symm
  · intro K hK
    rw [Set.mem_ofPred_eq] at hK ⊢
    refine ⟨by rw [hcard_comap K, hK, ← pow_add, Nat.add_sub_of_le ht],
      (not_isCyclic_iff_ohm_one_le hp hG hqr hnc _).mpr fun x hx ↦ ?_⟩
    change (QuotientGroup.mk x : G ⧸ W) ∈ K
    rw [(QuotientGroup.eq_one_iff x).mpr hx]
    exact K.one_mem
  · intro K₁ _ K₂ _ heq
    have h1 := congrArg (Subgroup.map π) heq
    rwa [Subgroup.map_comap_eq_self_of_surjective hπ,
      Subgroup.map_comap_eq_self_of_surjective hπ] at h1
  · intro H hH
    rw [Set.mem_ofPred_eq] at hH
    have hW_le : W ≤ H := (not_isCyclic_iff_ohm_one_le hp hG hqr hnc H).mp hH.2
    have hcomap : (H.map π).comap π = H :=
      Subgroup.comap_map_eq_self (by rw [QuotientGroup.ker_mk']; exact hW_le)
    refine ⟨H.map π, ?_, hcomap⟩
    rw [Set.mem_ofPred_eq]
    have hmul := hcard_comap (H.map π)
    rw [hcomap, hH.1] at hmul
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
      (hmul.symm.trans (by rw [← pow_add, Nat.add_sub_of_le ht]))

private lemma subgroupOrderCount_primePow_mul_aux.{u} {p : ℕ} (hp : p.Prime) :
    ∀ ℓ : ℕ, ∀ (e t : ℕ) (G : Type u) [Group G] [Finite G] [Group.IsMetacyclic G],
      IsPGroup p G → IsQuasiRegularMetacyclic p G →
      Nat.card G = p ^ ℓ → Monoid.exponent G = p ^ e → e < ℓ → t ≤ ℓ →
      (p - 1) * subgroupOrderCount G (p ^ t) =
        if t ≤ ℓ - e then p ^ (t + 1) - 1
        else if t ≤ e then p ^ (ℓ - e + 1) - 1
        else p ^ (ℓ - t + 1) - 1 := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro e t G _ _ _ hG hqr hcard hexp hlt ht
    have h2e : ℓ ≤ 2 * e := card_le_two_mul_exponent_of_isMetacyclic hp hG hcard hexp
    have hnc : ¬ IsCyclic G := fun hcyc ↦ by
      have := (exponent_le_and_eq_iff_isCyclic hp hG hcard hexp).2.mpr hcyc; omega
    let W : Subgroup G := (⊤ : Subgroup G).ohm p 1
    obtain ⟨hQW_card, hQW_exp, he_pos, hℓ_ge2⟩ :=
      quotient_ohm_one_card_and_exponent hp hG hqr hcard hexp hlt
    cases t with
    | zero =>
      simp only [pow_zero, subgroupOrderCount_one, mul_one, Nat.zero_le, ↓reduceIte, zero_add,
        pow_one]
    | succ t' =>
      set t := t' + 1
      have ht1 : 1 ≤ t := by omega
      have hsplit : subgroupOrderCount G (p ^ t) =
          {H : Subgroup G | Nat.card H = p ^ t ∧ IsCyclic H}.ncard +
          {H : Subgroup G | Nat.card H = p ^ t ∧ ¬ IsCyclic H}.ncard := by
        have hdisj : Disjoint {H : Subgroup G | Nat.card H = p ^ t ∧ IsCyclic H}
            {H : Subgroup G | Nat.card H = p ^ t ∧ ¬ IsCyclic H} :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
        rw [subgroupOrderCount_def, ← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
        congr 1; ext H; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
      have hcyc_eq : (p - 1) * {H : Subgroup G | Nat.card H = p ^ t ∧ IsCyclic H}.ncard =
          if t ≤ ℓ - e then p ^ (t + 1) - p ^ (t - 1)
          else if t ≤ e then p ^ (ℓ - e + 1) - p ^ (ℓ - e)
          else 0 := by
        have hmul := ncard_cyclic_subgroups_mul hp ht1 hG
        rw [ncard_pow_primePow_eq_one_of_isQuasiRegularMetacyclic hp ℓ e t G hG hqr hcard hexp,
          ncard_pow_primePow_eq_one_of_isQuasiRegularMetacyclic hp ℓ e (t - 1) G hG hqr hcard hexp]
          at hmul
        have hfac : ∀ A B : ℕ, (p - 1) * p ^ (t - 1) * A + p ^ (t - 1) * B =
            p ^ (t - 1) * ((p - 1) * A + B) := fun _ _ ↦ by ring
        split_ifs with h1 h2
        · rw [show min (min (2 * t) (t + (ℓ - e))) ℓ = 2 * t by omega,
            show min (min (2 * (t - 1)) ((t - 1) + (ℓ - e))) ℓ = 2 * (t - 1) by omega,
            show p ^ (2 * t) = p ^ (t - 1) * p ^ (t + 1) by rw [← pow_add]; congr 1; omega,
            show p ^ (2 * (t - 1)) = p ^ (t - 1) * p ^ (t - 1) by rw [← pow_add]; congr 1; omega,
            hfac] at hmul
          have := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hmul; omega
        · rw [show min (min (2 * t) (t + (ℓ - e))) ℓ = t + (ℓ - e) by omega,
            show min (min (2 * (t - 1)) ((t - 1) + (ℓ - e))) ℓ = (t - 1) + (ℓ - e) by omega,
            show p ^ (t + (ℓ - e)) = p ^ (t - 1) * p ^ (ℓ - e + 1) by
              rw [← pow_add]; congr 1; omega,
            show p ^ ((t - 1) + (ℓ - e)) = p ^ (t - 1) * p ^ (ℓ - e) by rw [← pow_add],
            hfac] at hmul
          have := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hmul; omega
        · rw [show min (min (2 * t) (t + (ℓ - e))) ℓ = ℓ by omega,
            show min (min (2 * (t - 1)) ((t - 1) + (ℓ - e))) ℓ = ℓ by omega] at hmul
          have hzero : p ^ (t - 1) *
              ((p - 1) * {H : Subgroup G | Nat.card H = p ^ t ∧ IsCyclic H}.ncard) = 0 := by
            linarith
          exact (Nat.mul_eq_zero.mp hzero).resolve_left (pow_pos hp.pos _).ne'
      rw [hsplit, mul_add, hcyc_eq]
      rcases eq_or_lt_of_le ht1 with ht_eq1 | ht_gt1
      · have hnc_empty : {H : Subgroup G | Nat.card H = p ^ t ∧ ¬ IsCyclic H} = ∅ := by
          ext H
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
          intro hH
          rw [← ht_eq1, pow_one] at hH
          have : Fact p.Prime := ⟨hp⟩
          exact isCyclic_of_prime_card hH
        rw [hnc_empty, Set.ncard_empty, mul_zero, add_zero]
        have h1f : t ≤ ℓ - e := by omega
        simp only [h1f, ↓reduceIte]
        rw [← ht_eq1, Nat.sub_self, pow_zero]
      · rw [ncard_noncyclic_subgroups_eq hp (by omega) hG hqr hnc]
        rcases (by omega : ℓ - e = 1 ∨ 2 ≤ ℓ - e) with hf1 | hf2
        · have : IsCyclic (G ⧸ W) :=
            (exponent_le_and_eq_iff_isCyclic hp (hG.to_quotient W) hQW_card hQW_exp).2.mp (by omega)
          rw [subgroupOrderCount_primePow_of_isCyclic hp hQW_card (by omega), mul_one]
          have hnot1 : ¬ t ≤ ℓ - e := by omega
          simp only [hnot1, ↓reduceIte]
          split_ifs with hte
          · rw [hf1, pow_one]
            have hle1 : 1 ≤ p := hp.one_lt.le
            have hle2 : p ≤ p ^ (1 + 1) := by rw [pow_succ, pow_one]; nlinarith [hp.one_lt]
            omega
          · rw [show ℓ - t + 1 = 1 by omega, pow_one, zero_add]
        · rw [ih (ℓ - 2) (by omega) (e - 1) (t - 2) (G ⧸ W) (hG.to_quotient W)
            (isQuasiRegularMetacyclic_quotient hqr W) hQW_card hQW_exp (by omega) (by omega)]
          split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
          · rw [show t - 2 + 1 = t - 1 by omega]
            have := Nat.one_le_pow (t - 1) p hp.pos
            have := Nat.pow_le_pow_right hp.pos (show t - 1 ≤ t + 1 by omega)
            omega
          · omega
          · omega
          · rw [show t - 2 + 1 = ℓ - e by omega]
            have := Nat.one_le_pow (ℓ - e) p hp.pos
            have := Nat.pow_le_pow_right hp.pos (show ℓ - e ≤ ℓ - e + 1 by omega)
            omega
          · rw [show ℓ - 2 - (e - 1) + 1 = ℓ - e by omega]
            have := Nat.one_le_pow (ℓ - e) p hp.pos
            have := Nat.pow_le_pow_right hp.pos (show ℓ - e ≤ ℓ - e + 1 by omega)
            omega
          · omega
          · rw [zero_add, show t - 2 + 1 = ℓ - t + 1 by omega]
          · rw [zero_add, show ℓ - 2 - (e - 1) + 1 = ℓ - t + 1 by omega]
          · rw [zero_add, show ℓ - 2 - (t - 2) + 1 = ℓ - t + 1 by omega]

/-- **Fact 2.7** (`arXiv:2512.24546`, Section 2, `fac:準正則な部分群個数`, citing Berkovich 2011),
cleared-denominator form: for any finite quasi-regular metacyclic $p$-group $G$ of order $p^\ell$
and exponent $p^e < p^\ell$, and every $0 \le t \le \ell$, setting $f := \ell - e \ge 1$,
$$(p - 1)\, a_{p^t}(G) = \begin{cases}
  p^{t+1} - 1 & \text{if } t \le f,\\
  p^{f+1} - 1 & \text{if } f < t \le e,\\
  p^{\ell - t + 1} - 1 & \text{if } t > e.
\end{cases}$$ -/
theorem subgroupOrderCount_primePow_of_isQuasiRegularMetacyclic_mul
    {p ℓ e t : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    [Group.IsMetacyclic G] (hG : IsPGroup p G)
    (hqr : IsQuasiRegularMetacyclic p G)
    (hcard : Nat.card G = p ^ ℓ) (hexp : Monoid.exponent G = p ^ e)
    (hlt : e < ℓ) (ht : t ≤ ℓ) :
    (p - 1) * subgroupOrderCount G (p ^ t) =
      if t ≤ ℓ - e then p ^ (t + 1) - 1
      else if t ≤ e then p ^ (ℓ - e + 1) - 1
      else p ^ (ℓ - t + 1) - 1 :=
  subgroupOrderCount_primePow_mul_aux hp ℓ e t G hG hqr hcard hexp hlt ht

/-- **Fact 2.7** (`arXiv:2512.24546`, Section 2, `fac:準正則な部分群個数`, citing Berkovich 2011):
for any finite quasi-regular metacyclic $p$-group $G$ of order $p^\ell$ and exponent
$p^e < p^\ell$, and every $0 \le t \le \ell$, setting $f := \ell - e \ge 1$,
$$a_{p^t}(G) = \begin{cases}
  \dfrac{p^{t+1} - 1}{p - 1} & \text{if } t \le f,\\
  \dfrac{p^{f+1} - 1}{p - 1} & \text{if } f < t \le e,\\
  \dfrac{p^{\ell - t + 1} - 1}{p - 1} & \text{if } t > e.
\end{cases}$$ -/
theorem subgroupOrderCount_primePow_of_isQuasiRegularMetacyclic
    {p ℓ e t : ℕ} (hp : p.Prime) {G : Type*} [Group G] [Finite G]
    [Group.IsMetacyclic G] (hG : IsPGroup p G)
    (hqr : IsQuasiRegularMetacyclic p G)
    (hcard : Nat.card G = p ^ ℓ) (hexp : Monoid.exponent G = p ^ e)
    (hlt : e < ℓ) (ht : t ≤ ℓ) :
    subgroupOrderCount G (p ^ t) =
      if t ≤ ℓ - e then (p ^ (t + 1) - 1) / (p - 1)
      else if t ≤ e then (p ^ (ℓ - e + 1) - 1) / (p - 1)
      else (p ^ (ℓ - t + 1) - 1) / (p - 1) := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  have hmul := subgroupOrderCount_primePow_of_isQuasiRegularMetacyclic_mul hp hG hqr hcard hexp
    hlt ht
  rw [← Nat.mul_div_cancel_left (subgroupOrderCount G (p ^ t)) hp1, hmul]
  split_ifs <;> rfl

/-- Any two finite quasi-regular metacyclic $p$-groups of the same order $p^\ell$ and exponent
$p^e < p^\ell$ have identical group zeta functions. -/
theorem groupZeta_eq_of_isQuasiRegularMetacyclic
    {p ℓ e : ℕ} (hp : p.Prime)
    {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group.IsMetacyclic G₁]
    [Group G₂] [Finite G₂] [Group.IsMetacyclic G₂]
    (hG₁ : IsPGroup p G₁) (hG₂ : IsPGroup p G₂)
    (hqr₁ : IsQuasiRegularMetacyclic p G₁) (hqr₂ : IsQuasiRegularMetacyclic p G₂)
    (hcard₁ : Nat.card G₁ = p ^ ℓ) (hcard₂ : Nat.card G₂ = p ^ ℓ)
    (hexp₁ : Monoid.exponent G₁ = p ^ e) (hexp₂ : Monoid.exponent G₂ = p ^ e)
    (hlt : e < ℓ) :
    groupZeta G₁ = groupZeta G₂ := by
  rw [groupZeta_pgroup_eq_iff hp hcard₁ hcard₂]
  intro t ht
  rw [subgroupOrderCount_primePow_of_isQuasiRegularMetacyclic hp hG₁ hqr₁ hcard₁ hexp₁ hlt ht,
    subgroupOrderCount_primePow_of_isQuasiRegularMetacyclic hp hG₂ hqr₂ hcard₂ hexp₂ hlt ht]

/-- **Corollary 2.8** (`arXiv:2512.24546`, Section 2, `cor:pge3-all-similar`), proved following the
paper's argument via Fact 2.6 (`isQuasiRegularMetacyclic_of_odd_prime`) and Fact 2.7
(`groupZeta_eq_of_isQuasiRegularMetacyclic`). -/
theorem groupZeta_splitMetacyclic_eq_of_odd_prime_via_berkovich
    {p m n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : 1 ≤ m) (hn : 1 ≤ n) {k₁ k₂ : ℤ}
    (hk₁ : (k₁ : ZMod (p ^ m)) ^ (p ^ n) = 1)
    (hk₂ : (k₂ : ZMod (p ^ m)) ^ (p ^ n) = 1) :
    groupZeta (SplitMetacyclicPresentation p m n k₁) =
      groupZeta (SplitMetacyclicPresentation p m n k₂) := by
  have : Finite (SplitMetacyclicPresentation p m n k₁) :=
    finite_splitMetacyclicPresentation hp hn hk₁
  have : Finite (SplitMetacyclicPresentation p m n k₂) :=
    finite_splitMetacyclicPresentation hp hn hk₂
  have : Group.IsMetacyclic (SplitMetacyclicPresentation p m n k₁) :=
    isMetacyclic_splitMetacyclicPresentation hp hn hk₁
  have : Group.IsMetacyclic (SplitMetacyclicPresentation p m n k₂) :=
    isMetacyclic_splitMetacyclicPresentation hp hn hk₂
  have hP₁ : IsPGroup p (SplitMetacyclicPresentation p m n k₁) :=
    isPGroup_splitMetacyclicPresentation hp hn hk₁
  have hP₂ : IsPGroup p (SplitMetacyclicPresentation p m n k₂) :=
    isPGroup_splitMetacyclicPresentation hp hn hk₂
  have hqr₁ : IsQuasiRegularMetacyclic p (SplitMetacyclicPresentation p m n k₁) :=
    isQuasiRegularMetacyclic_of_odd_prime hp hp2 _ hP₁
  have hqr₂ : IsQuasiRegularMetacyclic p (SplitMetacyclicPresentation p m n k₂) :=
    isQuasiRegularMetacyclic_of_odd_prime hp hp2 _ hP₂
  have hcard₁ : Nat.card (SplitMetacyclicPresentation p m n k₁) = p ^ (m + n) :=
    natCard_splitMetacyclicPresentation hp hn hk₁
  have hcard₂ : Nat.card (SplitMetacyclicPresentation p m n k₂) = p ^ (m + n) :=
    natCard_splitMetacyclicPresentation hp hn hk₂
  have hexp₁ : Monoid.exponent (SplitMetacyclicPresentation p m n k₁) = p ^ max m n :=
    exponent_splitMetacyclicPresentation hp hm hn hk₁
  have hexp₂ : Monoid.exponent (SplitMetacyclicPresentation p m n k₂) = p ^ max m n :=
    exponent_splitMetacyclicPresentation hp hm hn hk₂
  exact groupZeta_eq_of_isQuasiRegularMetacyclic hp hP₁ hP₂ hqr₁ hqr₂ hcard₁ hcard₂ hexp₁ hexp₂
    (by omega)

end Papers.arxiv_2512_24546

end
