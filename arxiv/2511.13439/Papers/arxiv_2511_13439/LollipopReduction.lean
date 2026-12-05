module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Klanderman, Chloe Lewis, Harlea
   Monson, Koki Shibata, Danika Van Niel, "Characterizing Transfer Systems for Non-Abelian
   Groups", arXiv:2511.13439 (v2), https://arxiv.org/abs/2511.13439v2. Original paper copyright
   (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2511_13439.DihedralWidth

import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.SpecificGroups.TwoGroupCommutativity
import Mathlib.GroupTheory.Sylow
import TauCeti.GroupTheory.PGroup
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Bottom-Vertex Width Reduction and Width of Generalized Quaternion Groups

Lollipop reduction formula for the transfer width of finite groups with meet-irreducible trivial
subgroup and transfer width of generalized quaternion groups, verified under standard Lean axioms:

1. **Burnside classification for meet-irreducible `⊥`**: a finite group with `⊥` meet-irreducible
   is a nontrivial $p$-group with a unique subgroup of order $p$, hence cyclic or isomorphic to
   `QuaternionGroup (2 ^ m)` (`1 ≤ m`).
2. **Subgroup-lattice recognition of `DihedralGroup (2 ^ m)`**: a finite group with subgroup
   lattice isomorphic to `Subgroup (DihedralGroup 2)` has order `4` with all subgroups normal, and
   for `2 ≤ m` a lattice isomorphism with `Subgroup (DihedralGroup (2 ^ m))` lifts to group
   isomorphism.
3. **Lollipop width formula and generalized quaternion width**: `w(G) = w(G') + 1` when
   `⊥ : Subgroup G` is meet-irreducible and `{H : Subgroup G // H ≠ ⊥} ≃o Subgroup G'`, giving
   `w(Q_{2^{m+2}}) = 2m + 2`.

## Main declarations

- `isPGroup_and_unique_prime_order_of_infIrred_bot`, `isCyclic_or_quaternionGroup_of_infIrred_bot`
- `infIrred_ne_bot_iff_of_orderIso`, `transferWidth_eq_add_one_of_infIrred_bot_orderIso`,
  `transferWidth_eq_add_one_of_isMeetIrreducible_bot_orderIso`
- `quaternionTwoPowNeBotOrderIso` (`_apply`, `_symm_apply`),
  `infIrred_bot_quaternionGroup_two_pow`, `isMeetIrreducible_bot_quaternionGroup_two_pow`,
  `transferWidth_quaternionGroup_two_pow_eq_dihedral_add_one`,
  `transferWidth_quaternionGroup_two_pow`, `transferWidth_quaternionGroup_two`

## Source correspondence & errata

`Characterizing_Transfer_Systems_for_Non_Abelian_Groups.tex`
(arXiv:2511.13439v2): `\label{prop: width formula for lolipops}` (lines 633–639) and
`\label{cor: quaterion width}` (lines 846–874). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2511_13439

open Subgroup MulAction ConjAct
open scoped Pointwise

/-! ### 1. Meet-Irreducibility of `⊥` and Burnside Classification -/

private lemma isPGroup_of_forall_prime_orderOf_eq {M : Type*} [Group M] [Finite M] {p : ℕ} (hp :
    p.Prime) (hall : ∀ {y : M} {q : ℕ}, q.Prime → orderOf y = q → q = p) : IsPGroup p M := by
  have _ : Fact p.Prime := ⟨hp⟩; rw [IsPGroup.iff_card]; have hu : ordCompl[p] (Nat.card M) = 1 :=
    (by
    by_contra hne; set u := ordCompl[p] (Nat.card M); have hq : u.minFac.Prime := Nat.minFac_prime
      hne; have _ : Fact u.minFac.Prime := ⟨hq⟩; obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card'
      (G := M) u.minFac (u.minFac_dvd.trans (Nat.ordCompl_dvd _ p)); exact hp.ne_one
      ((Nat.coprime_ordCompl hp Nat.card_pos.ne').eq_one_of_dvd (hall hq hy ▸ u.minFac_dvd)))
  have hm := Nat.ordProj_mul_ordCompl_eq_self (Nat.card M) p; rw [hu, mul_one] at hm; exact
    ⟨(Nat.card M).factorization p, hm.symm⟩

/-- If `⊥ : Subgroup G` is meet-irreducible in a finite group `G`, then `G` is a nontrivial
`p`-group for `p = (Nat.card G).minFac` and has a unique subgroup of order `p`. -/
theorem isPGroup_and_unique_prime_order_of_infIrred_bot {G : Type*} [Group G] [Finite G] (hbot :
    InfIrred (⊥ : Subgroup G)) : Nontrivial G ∧ (Nat.card G).minFac.Prime ∧ IsPGroup (Nat.card
    G).minFac G ∧ ∀ a b : G, orderOf a = (Nat.card G).minFac → orderOf b = (Nat.card G).minFac →
    zpowers a = zpowers b := by
  have hnt : Nontrivial G := not_subsingleton_iff_nontrivial.mp fun _ ↦ hbot.1 (Subsingleton.elim
    (⊥ : Subgroup G) ⊤ ▸ isMax_top); set p := (Nat.card G).minFac; have hp : p.Prime :=
    Nat.minFac_prime Finite.one_lt_card.ne'; have hmp : ∀ {x y : G} {q r : ℕ}, q.Prime → r.Prime →
    orderOf x = q → orderOf y = r → zpowers x = zpowers y := fun {x y q r} hq hr hx hy ↦ (by
    let M := zpowers x ⊓ zpowers y; have hM_ne : M ≠ ⊥ := fun h0 ↦ (hbot.2 h0).elim (fun h ↦
      hq.ne_one (hx ▸ by rw [← Nat.card_zpowers, h, card_bot])) (fun h ↦ hr.ne_one (hy ▸ by rw [←
      Nat.card_zpowers, h, card_bot])); have heq : ∀ {z : G} {s : ℕ}, s.Prime → orderOf z = s → M
      ≤ zpowers z → M = zpowers z := fun {z s} hs hz hle ↦ eq_of_le_of_card_ge hle <| (by
        rw [Nat.card_zpowers, hz]; exact (((Nat.dvd_prime hs).mp (hz ▸ Nat.card_zpowers z ▸
          card_dvd_of_le hle)).resolve_left (mt (eq_bot_of_card_eq M) hM_ne)).ge); exact (heq hq
      hx inf_le_left).symm.trans (heq hr hy inf_le_right)); have _ : Fact p.Prime := ⟨hp⟩; obtain
    ⟨x₀, hx₀⟩ := exists_prime_orderOf_dvd_card' (G := G) p (Nat.minFac_dvd _); refine ⟨hnt, hp,
    isPGroup_of_forall_prime_orderOf_eq hp fun {y q} hq hy ↦ ?_, fun a b ↦ hmp hp hp⟩; have hz :=
    congrArg (fun H : Subgroup G ↦ Nat.card H) (hmp hq hp hy hx₀); rwa [Nat.card_zpowers,
    Nat.card_zpowers, hy, hx₀] at hz
private lemma exists_zmod_pow_of_mem_zpowers {G : Type*} [Group G] {c x : G} {N : ℕ} [NeZero N]
    (hc : orderOf c = N) (hx : x ∈ zpowers c) : ∃ u : ZMod N, x = c ^ u.val := by
  obtain ⟨z, rfl⟩ := mem_zpowers_iff.mp hx; let u : ZMod N := z; have hmod : (u.val : ℤ) ≡ z [ZMOD
    (N : ℤ)] := (by rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val])
  have hz : c ^ (u.val : ℤ) = c ^ z := zpow_eq_zpow_iff_modEq.mpr (hc ▸ hmod); rw [zpow_natCast]
    at hz; exact ⟨u, hz.symm⟩
private lemma subgroup_unique_order_prime {G : Type*} [Group G] {p : ℕ} (huniq : ∀ a b : G,
    orderOf a = p → orderOf b = p → zpowers a = zpowers b) (H : Subgroup G) (x y : H) (hx :
    orderOf x = p) (hy : orderOf y = p) : zpowers x = zpowers y := by
  have hle : ∀ {u v : H}, zpowers u.1 ≤ zpowers v.1 → zpowers u ≤ zpowers v := fun h ↦
    zpowers_le.mpr <| let ⟨m, hm⟩ := mem_zpowers_iff.mp (h (mem_zpowers _)); mem_zpowers_iff.mpr
      ⟨m, Subtype.ext hm⟩
  have hz := huniq x.1 y.1 (by rwa [orderOf_coe]) (by rwa [orderOf_coe])
  exact le_antisymm (hle hz.le) (hle hz.ge)
private lemma mem_of_centralizer_eq_self_of_conj {G : Type*} [Group G] {A : Subgroup G} (hcent :
    centralizer (A : Set G) = A) {a b : G} (hA : A = zpowers a) (hba : b * a * b⁻¹ = a) : b ∈ A :=
    by
  rw [← hcent, mem_centralizer_iff]; intro x hx; obtain ⟨z, rfl⟩ := mem_zpowers_iff.mp (hA ▸ hx)
  exact (mul_inv_eq_iff_eq_mul.mp (by rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply, hba] :
    b * a ^ z * b⁻¹ = a ^ z)).symm
private lemma exists_normal_cyclic_self_centralizing {G : Type*} [Group G] [Finite G] {p : ℕ} (hp
    : p.Prime) (hG : IsPGroup p G) (hnc : ¬ IsCyclic G) (huniq : ∀ a b : G, orderOf a = p →
    orderOf b = p → zpowers a = zpowers b) : ∃ (A : Subgroup G) (a₀ : A) (r : ℕ), A.Normal ∧
    IsCyclic A ∧ centralizer (A : Set G) = A ∧ Nat.card A = p ^ r ∧ zpowers a₀ = ⊤ ∧ orderOf a₀ =
    p ^ r ∧ orderOf a₀.1 = p ^ r ∧ A = zpowers a₀.1 ∧ 2 ≤ r ∧ Nontrivial (G ⧸ A) := by
  have _ : Fact p.Prime := ⟨hp⟩; obtain ⟨A, hA_norm, _, hA_cent⟩ :=
    hG.exists_normal_isMulCommutative_centralizer_eq_self; have hA_cyc : IsCyclic A :=
    Group.isCyclic_of_isPGroup_of_isMulCommutative_of_unique_order_prime hp (hG.to_subgroup A)
    (subgroup_unique_order_prime huniq A); obtain ⟨r, hA_card⟩ := IsPGroup.iff_card.mp
    (hG.to_subgroup A); obtain ⟨a₀, ha₀⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := A); have
    ha₀_ord : orderOf a₀ = p ^ r := ha₀.trans hA_card; have ha₀_top : zpowers a₀ = ⊤ :=
    eq_top_of_card_eq _ (by rw [Nat.card_zpowers, ha₀]); have ha_ord : orderOf a₀.1 = p ^ r :=
    (orderOf_coe a₀).trans ha₀_ord; have hA_eq : A = zpowers a₀.1 := (eq_of_le_of_card_ge
    (zpowers_le.mpr a₀.2) (by rw [Nat.card_zpowers, ha_ord, hA_card])).symm; have hA_top : A ≠ ⊤
    := fun htop ↦ hnc (isCyclic_of_orderOf_eq_card a₀.1
    (by rw [← Nat.card_zpowers, ← hA_eq, htop, card_top])); have hr2 : 2 ≤ r := (by
    by_contra hlt; refine hA_top (eq_top_iff.mpr fun g _ ↦ mem_of_centralizer_eq_self_of_conj
      hA_cent hA_eq ?_)
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · rw [orderOf_eq_one_iff.mp (by simpa using ha_ord : orderOf a₀.1 = 1)]; group
    · exact mul_inv_eq_iff_eq_mul.mpr (Group.commute_of_conj_mem_zpowers_prime hp hG
        (by simpa using ha_ord) (hA_eq ▸ hA_norm.conj_mem a₀.1 a₀.2 g)).eq); exact ⟨A, a₀, r,
    hA_norm, hA_cyc, hA_cent, hA_card, ha₀_top, ha₀_ord, ha_ord, hA_eq, hr2,
    not_subsingleton_iff_nontrivial.mp fun _ ↦ hA_top (eq_top_iff.mpr fun x _ ↦
    (QuotientGroup.eq_one_iff x).mp (Subsingleton.elim _ _))⟩
private lemma isCyclic_of_isPGroup_odd_unique_order_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hG : IsPGroup p G) (huniq : ∀ a b : G, orderOf a = p → orderOf b
    = p → zpowers a = zpowers b) : IsCyclic G := by
  by_contra hnc; have _ : Fact p.Prime := ⟨hp⟩; obtain ⟨A, a₀, r, hA_norm, hA_cyc, hA_cent, _,
    ha₀_top, ha₀_ord, ha_ord, hA_eq, hr2, hQ_nt⟩ := exists_normal_cyclic_self_centralizing hp hG
    hnc huniq; have _ : A.Normal := hA_norm; have _ : IsCyclic A := hA_cyc; have _ : Nontrivial (G
    ⧸ A) := hQ_nt; have _ : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩; let a : G := a₀.1;
    change orderOf a = p ^ r at ha_ord; change A = zpowers a at hA_eq; obtain ⟨q, -, hq_ord⟩ :=
    (hG.to_quotient A).exists_mem_center_orderOf_eq_prime; obtain ⟨b, rfl⟩ :=
    QuotientGroup.mk_surjective q; have hb_notA : b ∉ A := fun hm ↦ hp.ne_one (hq_ord.symm.trans
    ((QuotientGroup.eq_one_iff b).mpr hm ▸ orderOf_one)); have hbp_mem : b ^ p ∈ A :=
    (QuotientGroup.eq_one_iff _).mp (by rw [QuotientGroup.mk_pow, ← hq_ord, pow_orderOf_eq_one])
  let φ := quotientConjNormalHom A; obtain ⟨u, hu₀⟩ := exists_zmod_pow_of_mem_zpowers ha₀_ord
    (ha₀_top ▸ mem_top ((φ (QuotientGroup.mk b)) a₀)); have hu : b * a * b⁻¹ = a ^ u.val :=
    (by simpa [φ, quotientConjNormalHom_mk] using congrArg Subtype.val hu₀); have hiter : ∀ n : ℕ,
    (φ (QuotientGroup.mk b) ^ n) a₀ = a₀ ^ (u.val ^ n) := fun n ↦ (by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', MulAut.mul_apply, ih, map_pow, hu₀, ← pow_mul, ← pow_succ'])
  have hu_pow : u ^ p = 1 := (by
    have h1 : a₀ ^ (u.val ^ p) = a₀ ^ 1 := (by
      rw [← hiter p, ← map_pow, ← hq_ord, pow_orderOf_eq_one, map_one, MulAut.one_apply,
      pow_one]); have hmod := pow_eq_pow_iff_modEq.mp h1; rw [ha₀_ord] at hmod; simpa
      [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod); obtain ⟨d, hd⟩
    := Group.zmod_pow_prime_eq_one_odd hp hp2 hr2 hu_pow; have hba_conj : b * a * b⁻¹ = a ^ (1 + d
    * p ^ (r - 1)) := (by
    rw [hu, hd, show (1 : ZMod (p ^ r)) + (d : ZMod (p ^ r)) * (p : ZMod (p ^ r)) ^ (r - 1) = ((1
      + d * p ^ (r - 1) : ℕ) : ZMod (p ^ r)) by push_cast; rfl, ZMod.val_natCast, ← ha_ord,
      pow_mod_orderOf]); let c₀ : G := a ^ (d * p ^ (r - 1)); have hc₀_pow : c₀ ^ p = 1 := (by
    dsimp only [c₀]; rw [← pow_mul, show d * p ^ (r - 1) * p = p ^ r * d by
      rw [mul_assoc, ← pow_succ, show r - 1 + 1 = r by omega, mul_comm],
      pow_mul, ← ha_ord, pow_orderOf_eq_one, one_pow]); have hc₀_a : Commute c₀ a :=
    Commute.pow_left (Commute.refl a) _; have hba1 : b * a * b⁻¹ = c₀ * a :=
    (by rw [hba_conj, pow_add, pow_one, hc₀_a.symm.eq]); have hc₀_ne : c₀ ≠ 1 := fun h1 ↦ hb_notA
    (mem_of_centralizer_eq_self_of_conj hA_cent hA_eq (by rw [hba1, h1, one_mul])); have hc₀_ord :
    orderOf c₀ = p := ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hc₀_pow)).resolve_left (mt
    orderOf_eq_one_iff.mp hc₀_ne)
  have hc₀_b : Commute c₀ b := (Group.commute_of_conj_mem_zpowers_prime hp hG hc₀_ord (by
    have h1 := map_pow (MulAut.conj b) a (d * p ^ (r - 1))
    simp only [MulAut.conj_apply, hba_conj, ← pow_mul] at h1; change b * c₀ * b⁻¹ = _ at h1
    have hkill : a ^ (d ^ 2 * p ^ (2 * (r - 1))) = 1 := orderOf_dvd_iff_pow_eq_one.mp
      (by rw [ha_ord]; exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow p (by omega)) _)
    rw [show (1 + d * p ^ (r - 1)) * (d * p ^ (r - 1)) =
      d * p ^ (r - 1) + d ^ 2 * p ^ (2 * (r - 1)) by ring, pow_add, hkill, mul_one] at h1
    exact h1 ▸ mem_zpowers c₀)).symm
  obtain ⟨s_z, hbp_eq⟩ := exists_zmod_pow_of_mem_zpowers ha_ord (hA_eq ▸ hbp_mem); have hcs1 : c₀
    ^ s_z.val = 1 := (by
    have hm := map_pow (MulAut.conj b) a s_z.val; simp only [MulAut.conj_apply, hba1,
      hc₀_a.mul_pow] at hm; exact mul_right_cancel (hm.symm.trans
      (by rw [← hbp_eq]; group : b * a ^ s_z.val * b⁻¹ = _))); obtain ⟨m, hs_eq⟩ := hc₀_ord ▸
    orderOf_dvd_of_pow_eq_one hcs1; rw [hs_eq] at hbp_eq; let P1 := p ^ (r - 1); let k := P1 - m %
    P1; let a' : G := a ^ k; let c' : G := c₀ ^ k; have hkm : k + m = P1 + P1 * (m / P1) := (by
    have hlt : m % P1 < P1 := Nat.mod_lt m (pow_pos hp.pos (r - 1)); have hdiv := Nat.div_add_mod
      m P1; dsimp only [k]; omega); have hk_mul : k * p + p * m = p ^ r * (1 + m / P1) := (by
    rw [mul_comm p m, ← add_mul, hkm, show P1 + P1 * (m / P1) = P1 * (1 + m / P1) by ring,
      mul_right_comm, show P1 * p = p ^ r by rw [← pow_succ, show r - 1 + 1 = r by omega]]); have
    hba_m : b * a' = c' * (a' * b) := (by
      have h := map_pow (MulAut.conj b) a k; simp only [MulAut.conj_apply, hba1, hc₀_a.mul_pow]
        at h; exact (mul_inv_eq_iff_eq_mul.mp h).trans (mul_assoc _ _ _)); have hpow_p :=
    Group.mul_pow_of_commutator_central hba_m ((hc₀_a.pow_left k).pow_right k) (hc₀_b.pow_left k)
    p; have hc'_tri : c' ^ (p * (p - 1) / 2) = 1 := (by
    rw [Nat.mul_div_assoc p (Nat.Odd.sub_odd (hp.odd_of_ne_two hp2) odd_one).two_dvd, pow_mul,
      show c' ^ p = 1 by dsimp only [c']; rw [← pow_mul, mul_comm k p, pow_mul, hc₀_pow, one_pow],
      one_pow]); have hab_pow : (a' * b) ^ p = 1 := (by
    rw [hpow_p, hc'_tri, one_mul, ← pow_mul a k p, hbp_eq, ← pow_add, hk_mul, pow_mul, ← ha_ord,
      pow_orderOf_eq_one, one_pow]); have hab_notA : a' * b ∉ A := fun hm ↦ hb_notA
    (inv_mul_cancel_left a' b ▸ mul_mem (inv_mem (pow_mem a₀.2 k)) hm); have hab_ord : orderOf (a'
    * b) = p := ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hab_pow)).resolve_left fun h1 ↦
    hab_notA (orderOf_eq_one_iff.mp h1 ▸ A.one_mem); exact hab_notA (((huniq (a' * b) c₀ hab_ord
    hc₀_ord).trans_le (zpowers_le.mpr (pow_mem a₀.2 _))) (mem_zpowers _))
private lemma orderOf_eq_two_of_sq_eq_one {G : Type*} [Group G] {g : G} (hsq : g ^ 2 = 1) (hne : g
  ≠ 1) : orderOf g = 2 := ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one
  hsq)).resolve_left (mt orderOf_eq_one_iff.mp hne)
private lemma two_pow_pred_zmod_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) ≠ 0 := fun h0 ↦ by
  have hv := congrArg ZMod.val h0
  rw [ZMod.val_natCast_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)), ZMod.val_zero] at hv
  exact pow_ne_zero (m - 1) (by decide) hv
private lemma two_pow_pred_zmod_add_self {m : ℕ} (hm : 1 ≤ m) : ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m))
    + ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) = 0 := by
  rw [← Nat.cast_add, ← two_mul, ← pow_succ', show m - 1 + 1 = m by omega, ZMod.natCast_self]
private lemma orderOf_map_eq_two {K : Type*} [Group K] {m : ℕ} (hm : 1 ≤ m) (ι : Multiplicative
  (ZMod (2 ^ m)) →* K) (hι : Function.Injective ι) : orderOf (ι (.ofAdd ((2 ^ (m - 1) : ℕ) : ZMod
  (2 ^ m)))) = 2 := orderOf_eq_two_of_sq_eq_one
  (by rw [← map_pow, sq, ← ofAdd_add, two_pow_pred_zmod_add_self hm, ofAdd_zero, map_one]) (fun h
  ↦ two_pow_pred_zmod_ne_zero hm
  (by simpa using congrArg Multiplicative.toAdd (hι (h.trans ι.map_one.symm))))
private lemma not_unique_order_two_of_mulEquiv {G K : Type*} [Group G] [Group K] (huniq : ∀ a b :
    G, orderOf a = 2 → orderOf b = 2 → zpowers a = zpowers b) (he : Nonempty (G ≃* K)) {x y : K}
    (hx : orderOf x = 2) (hy : orderOf y = 2) (hxy : x ≠ y) : False := by
  obtain ⟨e⟩ := he; have hx' := (e.symm.orderOf_eq x).trans hx; have hy' := (e.symm.orderOf_eq
    y).trans hy; exact hxy <| e.symm.injective.eq_iff.mp (Group.eq_of_mem_zpowers_orderOf_two hx'
    ((huniq _ _ hx' hy').symm ▸ mem_zpowers _) (fun h1 ↦ absurd ((h1 ▸ orderOf_one).symm.trans
    hy') (by decide))).symm
private lemma quaternion_of_card_two_pow_index_two {G : Type*} [Group G] {n : ℕ} (hcard : Nat.card
    G = 2 ^ n) (hnc : ¬ IsCyclic G) (huniq : ∀ a b : G, orderOf a = 2 → orderOf b = 2 → zpowers a
    = zpowers b) {A : Subgroup G} [IsCyclic A] (hA : A.index = 2) : 3 ≤ n ∧ Nonempty (G ≃*
    QuaternionGroup (2 ^ (n - 2))) := by
  have hn2 : 2 ≤ n := IsPGroup.two_le_of_card_two_pow_not_isCyclic hcard hnc
  rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two hcard hnc hA with
    he | ⟨hn4, he⟩ | ⟨hn3, he⟩ | hquat | ⟨hn4, he⟩
  · exact (not_unique_order_two_of_mulEquiv huniq he
      (orderOf_map_eq_two (m := 1) le_rfl (MonoidHom.inl _ _) fun _ _ h ↦ congrArg Prod.fst h)
      (orderOf_map_eq_two (m := n - 1) (by omega) (MonoidHom.inr _ _) fun _ _ h ↦
        congrArg Prod.snd h)
      (fun h ↦ by have h0 := congrArg (Multiplicative.toAdd ∘ Prod.fst) h; simp at h0)).elim
  · exact (not_unique_order_two_of_mulEquiv huniq he
      (orderOf_map_eq_two (m := 1) le_rfl SemidirectProduct.inr fun _ _ h ↦
        congrArg SemidirectProduct.right h)
      (orderOf_map_eq_two (m := n - 3 + 2) (by omega) SemidirectProduct.inl fun _ _ h ↦
        congrArg SemidirectProduct.left h)
      (fun h ↦ absurd (congrArg SemidirectProduct.right h) (by simp))).elim
  · have _ : Nontrivial (ZMod (2 ^ (n - 1))) := ZMod.nontrivial_iff.mpr
      (one_lt_pow₀ (by decide) (by omega)).ne'
    exact (not_unique_order_two_of_mulEquiv huniq he (DihedralGroup.orderOf_sr 0)
      (DihedralGroup.orderOf_sr 1) (zero_ne_one ∘ DihedralGroup.sr.inj)).elim
  · exact hquat
  · have _ : Nontrivial (ZMod (2 ^ (n - 4 + 2))) := ZMod.nontrivial_iff.mpr
      (one_lt_pow₀ (by decide) (by omega)).ne'
    exact (not_unique_order_two_of_mulEquiv huniq he
      (SemidihedralGroup.orderOf_cosetInvolution (n - 4) 0)
      (SemidihedralGroup.orderOf_cosetInvolution (n - 4) 1)
      (fun h ↦ zero_ne_one (SemidihedralGroup.cosetInvolution_injective (n - 4) h))).elim
private lemma isCyclic_or_quaternion_of_isPGroup_two_unique_order_two {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup 2 G) (huniq : ∀ a b : G, orderOf a = 2 → orderOf b = 2 → zpowers a =
    zpowers b) : IsCyclic G ∨ ∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃* QuaternionGroup (2 ^ m)) := by
  by_cases hcyc : IsCyclic G; · exact Or.inl hcyc
  right; have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; obtain ⟨k, hcard⟩ := IsPGroup.iff_card.mp
    hG; obtain ⟨A, a₀, r, hA_norm, hA_cyc, hA_cent, hA_card, ha₀_top, ha₀_ord, ha_ord, hA_eq, hr2,
    hQ_nt⟩ := exists_normal_cyclic_self_centralizing Nat.prime_two hG hcyc huniq; have _ : A.Normal
    := hA_norm; have _ : IsCyclic A := hA_cyc; have _ : NeZero (2 ^ r) := ⟨pow_ne_zero r
    (by decide)⟩; let a : G := a₀.1; change orderOf a = 2 ^ r at ha_ord
  change A = zpowers a at hA_eq; let φ := quotientConjNormalHom A
  have hφ_inj : Function.Injective φ := quotientConjNormalHom_injective hA_cent
  have _ : IsMulCommutative (G ⧸ A) := ⟨⟨fun x y ↦ hφ_inj <| by
    rw [map_mul, map_mul]; obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (ha₀_top ▸ mem_top ((φ x) a₀))
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp (ha₀_top ▸ mem_top ((φ y) a₀))
    have hg : (φ x) ((φ y) a₀) = (φ y) ((φ x) a₀) := by
      rw [← hj, map_zpow, ← hi, ← zpow_mul, mul_comm i j, zpow_mul, hj, ← map_zpow, hi]
    refine MulEquiv.ext fun w ↦ ?_; obtain ⟨m, rfl⟩ := mem_zpowers_iff.mp (ha₀_top ▸ mem_top w)
    simp only [MulAut.mul_apply, map_zpow, hg]⟩⟩
  have hinv_on_ord2 : ∀ q : G ⧸ A, orderOf q = 2 → (φ q) a₀ = a₀⁻¹ := fun q hq ↦ (by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q; have hb_notA : b ∉ A := fun hm ↦ absurd
      (((QuotientGroup.eq_one_iff b).mpr hm ▸ orderOf_one).symm.trans hq) (by decide); let K :
      Subgroup (G ⧸ A) := zpowers (QuotientGroup.mk b); let H : Subgroup G := K.comap
      (QuotientGroup.mk' A); have hAH : A ≤ H := fun u hu ↦ show (QuotientGroup.mk u : G ⧸ A) ∈ K
      from (QuotientGroup.eq_one_iff u).mpr hu ▸ one_mem _; have haH : a ∈ H := hAH a₀.2; have hbH
      : b ∈ H := mem_zpowers (QuotientGroup.mk b : G ⧸ A); let B : Subgroup H := A.subgroupOf H;
      have _ : B.Normal := normal_subgroupOf; have _ : IsCyclic B := isCyclic_of_surjective _
      (subgroupOfEquivOfLe hAH).symm.surjective; let ψ : H →* K := ((QuotientGroup.mk' A).comp
      H.subtype).codRestrict K fun x ↦ x.2; have hψ_surj : Function.Surjective ψ := fun ⟨_, hk⟩ ↦
      let ⟨z, hz⟩ := mem_zpowers_iff.mp hk; ⟨⟨b ^ z, zpow_mem hbH z⟩, Subtype.ext ((map_zpow
      (QuotientGroup.mk' A) b z).trans hz)⟩; have hB_idx : B.index = 2 := (by
      rw [index_eq_card, ← show ψ.ker = B from ext fun x ↦ Subtype.ext_iff.trans
        (QuotientGroup.eq_one_iff x.1), Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
        ψ hψ_surj).toEquiv, Nat.card_zpowers, hq]); have hH_card : Nat.card H = 2 ^ (r + 1) := (by
      rw [← B.card_mul_index, hB_idx, Nat.card_congr (subgroupOfEquivOfLe hAH).toEquiv, hA_card,
        pow_succ]); have hH_nc : ¬ IsCyclic H := fun _ ↦ hb_notA <| (by
      have hc : IsMulCommutative H := inferInstance; rw [← hA_cent, mem_centralizer_iff]; exact
        fun x hx ↦ congrArg Subtype.val (hc.is_comm.comm ⟨x, hAH hx⟩ ⟨b, hbH⟩))
    obtain ⟨_, ⟨eH⟩⟩ := quaternion_of_card_two_pow_index_two hH_card hH_nc
      (subgroup_unique_order_prime huniq H) hB_idx
    rw [show r + 1 - 2 = r - 1 by omega] at eH; have hba_inv : b * a * b⁻¹ = a⁻¹ := (by
      rcases eq_or_lt_of_le hr2 with rfl | hr3
      · exact (Group.conj_eq_self_or_inv_of_orderOf_four ha_ord
          (hA_eq ▸ hA_norm.conj_mem a a₀.2 b)).resolve_left
          (mt (mem_of_centralizer_eq_self_of_conj hA_cent hA_eq) hb_notA)
      · have _ : NeZero (2 ^ (r - 1)) := ⟨pow_ne_zero _ (by decide)⟩; let a' := eH ⟨a, haH⟩; let
          b' := eH ⟨b, hbH⟩; have ha'_ord : orderOf a' = 2 ^ r := (eH.orderOf_eq _).trans
          ((orderOf_coe ⟨a, haH⟩).symm.trans ha_ord); have ha'_rot : a' ∈
          TauCeti.quaternionRotations (2 ^ (r - 1)) := (by
          rcases ha'_eq : a' with i | i
          · exact TauCeti.a_mem_quaternionRotations i
          · have := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hr3); have
              := ha'_eq ▸ QuaternionGroup.orderOf_xa i; omega); have hb'_nrot : b' ∉
          TauCeti.quaternionRotations (2 ^ (r - 1)) := fun hmem ↦ hb_notA <| (by
          have hc : IsMulCommutative (TauCeti.quaternionRotations (2 ^ (r - 1))) := inferInstance
          have hcomm : b' * a' = a' * b' := congrArg Subtype.val (hc.is_comm.comm ⟨b', hmem⟩ ⟨a',
            ha'_rot⟩); exact mem_of_centralizer_eq_self_of_conj hA_cent hA_eq
            (mul_inv_eq_iff_eq_mul.mpr (congrArg Subtype.val (eH.injective
            (by simpa only [map_mul, a', b'] using hcomm) : (⟨b, hbH⟩ : H) * ⟨a, haH⟩ = ⟨a, haH⟩ *
            ⟨b, hbH⟩))))
        exact congrArg Subtype.val (eH.injective (by simpa only [map_mul, map_inv, a', b'] using
          TauCeti.conj_eq_inv_of_notMem_quaternionRotations hb'_nrot ha'_rot) :
          (⟨b, hbH⟩ : H) * ⟨a, haH⟩ * (⟨b, hbH⟩)⁻¹ = (⟨a, haH⟩)⁻¹)); exact Subtype.ext
      (by rw [quotientConjNormalHom_mk]; exact hba_inv)); have _ : IsCyclic (G ⧸ A) :=
    Group.isCyclic_of_isPGroup_of_isMulCommutative_of_unique_order_prime Nat.prime_two
    (hG.to_quotient A) fun q₁ q₂ h1 h2 ↦ (by
        suffices q₁ = q₂ by rw [this]
        refine hφ_inj (MulEquiv.ext fun x ↦ ?_); obtain ⟨z, rfl⟩ := mem_zpowers_iff.mp (ha₀_top ▸
          mem_top x); rw [map_zpow, map_zpow, hinv_on_ord2 q₁ h1, hinv_on_ord2 q₂ h2]); obtain ⟨s,
    hQ_card⟩ := IsPGroup.iff_card.mp (hG.to_quotient A); have hs1 : s = 1 := (by
    have hs_pos : 1 ≤ s := (by
      by_contra hs0; rw [show s = 0 by omega, pow_zero] at hQ_card; exact
        not_nontrivial_iff_subsingleton.mpr (Finite.card_le_one_iff_subsingleton.mp hQ_card.le)
        hQ_nt); by_contra hs_ne; obtain ⟨q₀, hq₀_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α :=
      G ⧸ A); let q₁ : G ⧸ A := q₀ ^ (2 ^ (s - 2)); have hq₁_sq : orderOf (q₁ ^ 2) = 2 := (by
      dsimp only [q₁]; rw [← pow_mul, orderOf_pow' q₀ (by positivity), hq₀_ord, hQ_card,
        show 2 ^ (s - 2) * 2 = 2 ^ (s - 1) by rw [← pow_succ]; congr 1; omega, Nat.gcd_eq_right
        (Nat.pow_dvd_pow 2 (by omega)),
        show 2 ^ s = 2 ^ (s - 1) * 2 by rw [← pow_succ]; congr 1; omega, Nat.mul_div_cancel_left _
        (by positivity)]); obtain ⟨u, hu⟩ := exists_zmod_pow_of_mem_zpowers ha₀_ord (ha₀_top ▸
      mem_top ((φ q₁) a₀)); have hsq : a₀ ^ (u.val * u.val + 1) = 1 := (by
      rw [pow_add, pow_mul, ← hu, ← map_pow, ← hu, ← MulAut.mul_apply, ← map_mul, ← sq,
        hinv_on_ord2 _ hq₁_sq, pow_one, inv_mul_cancel]); obtain ⟨c, hc⟩ := (Nat.pow_dvd_pow 2
      hr2).trans (ha₀_ord ▸ orderOf_dvd_of_pow_eq_one hsq); set t := u.val; set q := t / 2; have
      hdiv := Nat.div_add_mod t 2
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · rw [show t = 2 * q by omega,
        show 2 * q * (2 * q) + 1 = 4 * (q * q) + 1 by ring] at hc; omega
    · rw [show t = 2 * q + 1 by omega,
        show (2 * q + 1) * (2 * q + 1) + 1 = 4 * (q * q + q) + 2 by ring] at hc; omega); obtain
    ⟨hk3, hquat⟩ := quaternion_of_card_two_pow_index_two hcard hcyc huniq
    (by rw [index_eq_card, hQ_card, hs1, pow_one] : A.index = 2); exact ⟨k - 2, by omega, hquat⟩

/-- **Burnside classification for meet-irreducible `⊥`**: if `⊥ : Subgroup G` is meet-irreducible
in a finite group `G`, then `G` is either cyclic or isomorphic to a generalized quaternion group
`QuaternionGroup (2 ^ m)` with `1 ≤ m`. -/
theorem isCyclic_or_quaternionGroup_of_infIrred_bot {G : Type*} [Group G] [Finite G] (hbot :
    InfIrred (⊥ : Subgroup G)) : IsCyclic G ∨ ∃ m : ℕ, 1 ≤ m ∧ Nonempty (G ≃* QuaternionGroup (2 ^
    m)) := by
  obtain ⟨_, hp, hP, huniq⟩ := isPGroup_and_unique_prime_order_of_infIrred_bot hbot
  by_cases hp2 : (Nat.card G).minFac = 2
  · exact isCyclic_or_quaternion_of_isPGroup_two_unique_order_two (hp2 ▸ hP) (hp2 ▸ huniq)
  · exact Or.inl (isCyclic_of_isPGroup_odd_unique_order_prime hp hp2 hP huniq)

/-! ### 2. Subgroup-Lattice Recognition of `DihedralGroup (2 ^ m)` -/

private lemma card_prime_of_atom {K : Type*} [Group K] [Finite K] {X : Subgroup K} (hX : X ≠ ⊥)
    (hmin : ∀ Z : Subgroup K, Z < X → Z = ⊥) : (Nat.card X).Prime := by
  obtain ⟨x, hxX, hx1⟩ : ∃ x ∈ X, x ≠ 1 :=
    (by by_contra hall; push Not at hall; exact hX (eq_bot_iff.mpr hall)); have hgt1 :=
    Nat.lt_of_le_of_ne (orderOf_pos x) (mt orderOf_eq_one_iff.mp hx1 ∘ Eq.symm); set p := (orderOf
    x).minFac; have hp : p.Prime := Nat.minFac_prime hgt1.ne'; let y := x ^ (orderOf x / p); have
    hy_ord : orderOf y = p := (by
    dsimp only [y]; rw [orderOf_pow, Nat.gcd_eq_right (Nat.div_dvd_of_dvd (Nat.minFac_dvd _)),
      Nat.div_div_self (Nat.minFac_dvd _) (orderOf_pos x).ne']); have hz_eq : zpowers y = X := (by
    by_contra hne; have hbot := hmin _ (lt_of_le_of_ne (zpowers_le.mpr (pow_mem hxX _)) hne)
    exact hp.ne_one (hy_ord ▸ by rw [← Nat.card_zpowers, hbot, card_bot])); rwa [← hz_eq,
    Nat.card_zpowers, hy_ord]
open DihedralGroup in
private lemma normal_and_card_eq_four_of_orderIso_dihedral_two {K : Type*} [Group K] [Finite K] (φ
    : Subgroup (DihedralGroup 2) ≃o Subgroup K) : Nat.card K = 4 ∧ (∀ H : Subgroup K, H.Normal) ∧
    ∀ H : Subgroup K, H ≠ ⊥ → H ≠ ⊤ → Nat.card H = 2 := by
  have hfin : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := fun j ↦ (by fin_cases j <;> simp); let gen :
    Fin 3 → DihedralGroup 2 | 0 => r 1 | 1 => sr 0 | 2 => sr 1; have hord : ∀ i, orderOf (gen i) =
    2 := fun i ↦ (by
    rcases hfin i with rfl | rfl | rfl <;> dsimp only [gen]
    exacts [orderOf_eq_two_of_sq_eq_one (by rw [sq, r_mul_r]; rfl) (fun h ↦ by nomatch r.inj h),
      orderOf_sr 0, orderOf_sr 1]); let d2Sub : Fin 3 → Subgroup (DihedralGroup 2) := fun i ↦
    zpowers (gen i); have hd2_card : ∀ i, Nat.card (d2Sub i) = 2 := fun i ↦ (Nat.card_zpowers
    _).trans (hord i); have hExD2 : ∀ X : Subgroup (DihedralGroup 2), X = ⊥ ∨ X = ⊤ ∨ ∃ i, X =
    d2Sub i := fun X ↦ (by
      by_cases hb : X = ⊥; · exact Or.inl hb
      by_cases ht : X = ⊤; · exact Or.inr (Or.inl ht)
      have hdvd : Nat.card X ∣ 4 := (by simpa [nat_card] using card_subgroup_dvd_card X); have hc1
        := mt (eq_bot_of_card_eq X) hb; have hc4 := mt (fun h ↦ eq_top_of_card_eq X
        (by simpa [nat_card] using h)) ht; have hcX : Nat.card X = 2 := (by
        have := Nat.le_of_dvd (by decide) hdvd; have : 0 < Nat.card X := Nat.card_pos; exact (show
          Nat.card X = 2 ∨ Nat.card X = 3 by omega).resolve_right fun h3 ↦ absurd (h3 ▸ hdvd)
          (by decide)); obtain ⟨x, hxX, hx1⟩ : ∃ x ∈ X, x ≠ 1 :=
        (by by_contra hall; push Not at hall; exact hb (eq_bot_iff.mpr hall)); have heq_sub : ∀ i, x
        = gen i → X = d2Sub i := fun i hx ↦ (eq_of_le_of_card_ge (zpowers_le.mpr (hx ▸ hxX))
        (hcX.trans_le (hd2_card i).ge)).symm
      rcases x with j | j <;> fin_cases j
      exacts [(hx1 rfl).elim, Or.inr (Or.inr ⟨0, heq_sub 0 rfl⟩), Or.inr (Or.inr ⟨1, heq_sub 1
        rfl⟩), Or.inr (Or.inr ⟨2, heq_sub 2 rfl⟩)]); have hd2_nle : ∀ i j : Fin 3, i ≠ j → ¬ d2Sub i
    ≤ d2Sub j := fun i j hij hle ↦ (by
    have heq := Group.eq_of_mem_zpowers_orderOf_two (hord j) (hle (mem_zpowers _)) fun h1 ↦ absurd
      ((h1 ▸ orderOf_one).symm.trans (hord i)) (by decide)
    rcases hfin i with rfl | rfl | rfl <;> rcases hfin j with rfl | rfl | rfl <;>
      simp [gen] at hij heq); let kSub : Fin 3 → Subgroup K := fun i ↦ φ (d2Sub i); have hExK : ∀
    Y : Subgroup K, Y = ⊥ ∨ Y = ⊤ ∨ ∃ i, Y = kSub i := fun Y ↦ (by
    rcases hExD2 (φ.symm Y) with h | h | ⟨i, h⟩; exacts [Or.inl
      (by rw [← φ.apply_symm_apply Y, h, φ.map_bot]), Or.inr (Or.inl
      (by rw [← φ.apply_symm_apply Y, h, φ.map_top])), Or.inr (Or.inr ⟨i, by rw [←
      φ.apply_symm_apply Y, h]⟩)]); have hk_nle : ∀ i j, i ≠ j → ¬ kSub i ≤ kSub j := fun i j hne
    hle ↦ hd2_nle i j hne (φ.le_iff_le.mp hle); have hsucc_ne : ∀ i : Fin 3, i + 1 ≠ i :=
    (by intro i; fin_cases i <;> decide); have hk_bot : ∀ i, kSub i ≠ ⊥ := fun i h ↦ hk_nle i (i +
    1) (hsucc_ne i).symm (h ▸ bot_le); have hk_top : ∀ i, kSub i ≠ ⊤ := fun i h ↦ hk_nle (i + 1) i
    (hsucc_ne i) (h ▸ le_top); have hk_atom : ∀ i Z, Z < kSub i → Z = ⊥ := fun i Z hZ ↦ (by
    rcases hExK Z with rfl | rfl | ⟨j, rfl⟩; exacts [rfl, (hk_top i (top_le_iff.mp hZ.le)).elim,
      (if hij : j = i then hZ.ne (congrArg kSub hij) else hk_nle j i hij hZ.le).elim]); have
    hk_coatom : ∀ i Z, kSub i < Z → Z = ⊤ := fun i Z hZ ↦ (by
    rcases hExK Z with rfl | rfl | ⟨j, rfl⟩; exacts [(hk_bot i (le_bot_iff.mp hZ.le)).elim, rfl,
      (if hij : i = j then hZ.ne (congrArg kSub hij) else hk_nle i j hij hZ.le).elim]); have
    hk_inf : ∀ i j, i ≠ j → kSub i ⊓ kSub j = ⊥ := fun i j hne ↦ hk_atom i _ (lt_of_le_of_ne
    inf_le_left fun h ↦ hk_nle i j hne (inf_eq_left.mp h)); have hk_sup : ∀ i j, i ≠ j → kSub i ⊔
    kSub j = ⊤ := fun i j hne ↦ hk_coatom i _ (lt_of_le_of_ne le_sup_left fun h ↦ hk_nle j i
    hne.symm (sup_eq_left.mp h.symm)); have hpk : ∀ i, (Nat.card (kSub i)).Prime := fun i ↦
    card_prime_of_atom (hk_bot i) (hk_atom i); have hnc : ¬ IsCyclic K := fun _ ↦ (by
    have hc : IsMulCommutative K := inferInstance; have hN : ∀ i, (kSub i).Normal := fun i ↦ ⟨fun
      n hn g ↦ by rw [hc.is_comm.comm g n, mul_inv_cancel_right]; exact hn⟩; have hmul : ∀ i j, i
      ≠ j → Nat.card K = Nat.card (kSub i) * Nat.card (kSub j) := fun i j hne ↦ (by
        have h := Group.card_sup_mul_card_inf_of_normal (kSub i) (kSub j); rwa [hk_sup i j hne,
          hk_inf i j hne, card_top, card_bot, mul_one] at h); have hp01 := mul_right_cancel₀ (hpk
      2).ne_zero ((hmul 0 2 (by decide)).symm.trans (hmul 1 2 (by decide))); have hK_sq : Nat.card
      K = Nat.card (kSub 0) ^ 2 := (by rw [hmul 0 1 (by decide), ← hp01, sq]); rcases
      TauCeti.subgroup_eq_bot_or_eq_or_eq_top_of_card_eq_prime_sq (hpk 0) hK_sq (kSub 0) rfl (kSub
      1) with h | h | h; exacts [hk_bot 1 h, hk_nle 1 0 (by decide) h.le, hk_top 1 h]); have hsum
    : Nat.card K + 2 = Nat.card (kSub 0) + Nat.card (kSub 1) + Nat.card (kSub 2) := (by
    have huniv : ((kSub 0 : Set K) ∪ kSub 1) ∪ kSub 2 = Set.univ := Set.eq_univ_iff_forall.mpr fun
      g ↦ (by
        rcases hExK (zpowers g) with h | h | ⟨i, h⟩
        · exact (mem_bot.mp (h ▸ mem_zpowers g)) ▸ Or.inl (Or.inl (kSub 0).one_mem)
        · exact (hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, h⟩)).elim
        · have hm : g ∈ kSub i := h ▸ mem_zpowers g; rcases hfin i with rfl | rfl | rfl
          exacts [Or.inl (Or.inl hm), Or.inl (Or.inr hm), Or.inr hm]); have hi1 : (kSub 0 : Set K)
      ∩ kSub 1 = {1} := Set.Subset.antisymm (fun _ hx ↦ mem_bot.mp (hk_inf 0 1 (by decide) ▸ hx))
      (Set.singleton_subset_iff.mpr ⟨(kSub 0).one_mem, (kSub 1).one_mem⟩); have hi2 : ((kSub 0 :
      Set K) ∪ kSub 1) ∩ kSub 2 = {1} := Set.Subset.antisymm (fun _ ⟨h01, h2⟩ ↦ h01.elim (fun h0 ↦
      mem_bot.mp (hk_inf 0 2 (by decide) ▸ ⟨h0, h2⟩)) (fun h1 ↦ mem_bot.mp (hk_inf 1 2 (by decide)
      ▸ ⟨h1, h2⟩))) (Set.singleton_subset_iff.mpr ⟨Or.inl (kSub 0).one_mem, (kSub 2).one_mem⟩)
    have hc1 := Set.ncard_union_add_ncard_inter (kSub 0 : Set K) (kSub 1); have hc2 :=
      Set.ncard_union_add_ncard_inter ((kSub 0 : Set K) ∪ kSub 1) (kSub 2); have hnc_eq : ∀ H :
      Subgroup K, (H : Set K).ncard = Nat.card H := fun H ↦ (Nat.card_coe_set_eq (H : Set
      K)).symm; rw [hi1, Set.ncard_singleton, hnc_eq, hnc_eq] at hc1; rw [huniv, hi2,
      Set.ncard_singleton, Set.ncard_univ, hnc_eq] at hc2; omega); obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 3,
    (kSub i).index = 2 := (by
    by_contra hall; push Not at hall; have h3 : ∀ i, Nat.card (kSub i) * 3 ≤ Nat.card K := fun i ↦
      (by
      have := index_ne_zero_of_finite (H := kSub i); have := mt index_eq_one.mp (hk_top i); have
        := hall i; exact (kSub i).card_mul_index ▸ Nat.mul_le_mul_left _ (by omega)); have := h3
      0; have := h3 1; have := h3 2; omega); have hK_mul : Nat.card (kSub i₀) * 2 = Nat.card K :=
    (by rw [← hi₀, (kSub i₀).card_mul_index]); have hother2 : ∀ j, j ≠ i₀ → Nat.card (kSub j) = 2
    := fun j hj ↦ (by
    have _ : (kSub i₀).Normal := normal_of_index_eq_two hi₀; have hm :=
      Group.card_sup_mul_card_inf_of_normal (kSub i₀) (kSub j); rw [hk_sup i₀ j hj.symm, hk_inf i₀
      j hj.symm, card_top, card_bot, mul_one] at hm; exact mul_left_cancel₀ (hpk i₀).ne_zero
      (hm.symm.trans hK_mul.symm)); have ho0 := hother2 0; have ho1 := hother2 1; have ho2 :=
    hother2 2; have hcards : Nat.card K = 4 ∧ ∀ i, Nat.card (kSub i) = 2 := (by
    rcases hfin i₀ with rfl | rfl | rfl <;> simp at ho0 ho1 ho2 <;>
      exact ⟨by omega, fun i ↦ by rcases hfin i with rfl | rfl | rfl <;> omega⟩)
  refine ⟨hcards.1, fun H ↦ ?_, fun H hbot htop ↦ ?_⟩
  · rcases hExK H with rfl | rfl | ⟨i, rfl⟩; exacts [inferInstance, inferInstance,
      normal_of_index_eq_two
      (by have hm := (kSub i).card_mul_index; rw [hcards.2 i, hcards.1] at hm; omega)]
  · rcases hExK H with rfl | rfl | ⟨i, rfl⟩; exacts [(hbot rfl).elim, (htop rfl).elim, hcards.2 i]
open DihedralGroup in
private lemma nonempty_mulEquiv_dihedral_two_pow_of_orderIso {G' : Type*} [Group G'] [Finite G']
    {m : ℕ} (hm : 2 ≤ m) (f : Subgroup (DihedralGroup (2 ^ m)) ≃o Subgroup G') : Nonempty (G' ≃*
    DihedralGroup (2 ^ m)) := by
  have _ : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩; let half : ZMod (2 ^ m) := (2 ^ (m - 1)
    : ℕ); have hhalf_ne : half ≠ 0 := two_pow_pred_zmod_ne_zero (by omega); have hr_half_ord :
    orderOf (r half) = 2 := orderOf_eq_two_of_sq_eq_one
    (by rw [sq, r_mul_r, two_pow_pred_zmod_add_self (by omega), r_zero]) (hhalf_ne ∘ r.inj); have
    hcard_in_L : ∀ (j : ZMod (2 ^ m)) (H : Subgroup (DihedralGroup (2 ^ m))), H ≠ ⊥ → H < closure
    {sr j, sr (j + half)} → Nat.card ↥(f H) = 2 := fun j H hH_bot hHL ↦ (by
    let L := closure ({sr j, sr (j + half)} : Set (DihedralGroup (2 ^ m))); let s' : L := ⟨sr j,
      subset_closure (by simp)⟩; let t' : L := ⟨sr (j + half), subset_closure (by simp)⟩; have
      hst_ord : orderOf (s' * t') = 2 := (by
      rw [← orderOf_coe, coe_mul]; dsimp only [s', t']; rwa [sr_mul_sr, add_sub_cancel_left])
    have hgenL : closure ({s', t'} : Set L) = ⊤ := eq_top_iff.mpr fun x _ ↦ (by
      obtain ⟨y, hy, hyx⟩ := ((closure_le (K := (closure ({s', t'} : Set L)).map L.subtype)).mpr
        (by rintro _ (rfl | rfl); exacts [⟨s', subset_closure (by simp), rfl⟩,
          ⟨t', subset_closure (by simp), rfl⟩])) x.2
      exact Subtype.coe_injective hyx ▸ hy); let eL : DihedralGroup 2 ≃* L :=
      TauCeti.dihedralGroupMulEquiv (Subtype.ext
      (by dsimp only [s', coe_mul]; rw [sr_mul_sr, sub_self]; rfl)) (Subtype.ext
      (by dsimp only [t', coe_mul]; rw [sr_mul_sr, sub_self]; rfl)) (TauCeti.dihedralSr_ne_one j ∘
      congrArg Subtype.val) (TauCeti.dihedralSr_ne_one (j + half) ∘ congrArg Subtype.val) hst_ord
      hgenL; let mL := MapSubtype.orderIso (f L); let fIic : Set.Iic L ≃o Set.Iic (f L) := ⟨⟨fun X
      ↦ ⟨f X.1, f.le_iff_le.mpr X.2⟩, fun Y ↦ ⟨f.symm Y.1, f.symm_apply_le.mpr Y.2⟩, fun X ↦
      Subtype.ext (f.symm_apply_apply X.1), fun Y ↦ Subtype.ext (f.apply_symm_apply Y.1)⟩,
      f.map_rel_iff'⟩; let iso := (MulEquiv.mapSubgroup eL).trans ((MapSubtype.orderIso L).trans
      (fIic.trans mL.symm)); let U : Subgroup ↥(f L) := mL.symm ⟨f H, f.le_iff_le.mpr hHL.le⟩
    have hU_map : U.map (f L).subtype = f H := congrArg Subtype.val (mL.apply_symm_apply _); rw [←
      hU_map, ← Nat.card_congr (U.equivMapOfInjective _ (f L).subtype_injective).toEquiv]; exact
      (normal_and_card_eq_four_of_orderIso_dihedral_two iso).2.2 U (fun h ↦ hH_bot (f.injective
      (by rw [← hU_map, h, Subgroup.map_bot, f.map_bot]))) (fun h ↦ hHL.not_ge (f.le_iff_le.mp fun
      x hx ↦ hU_map ▸ ⟨⟨x, hx⟩, h.symm ▸ mem_top _, rfl⟩)))
  have hcard_sr : ∀ j : ZMod (2 ^ m), Nat.card ↥(f (zpowers (sr j))) = 2 := fun j ↦ hcard_in_L j _
    (fun h ↦ TauCeti.dihedralSr_ne_one j (mem_bot.mp (h ▸ mem_zpowers _)))
    (lt_of_le_of_ne (zpowers_le.mpr (subset_closure (by simp))) fun h ↦ by
      rcases TauCeti.mem_zpowers_dihedralSr_iff.mp
        (h ▸ subset_closure (by simp) : sr (j + half) ∈ zpowers (sr j)) with h1 | h1
      · exact TauCeti.dihedralSr_ne_one _ h1
      · have hsub := congrArg (· - j) (sr.inj h1)
        simp only [add_sub_cancel_left, sub_self] at hsub; exact hhalf_ne hsub)
  have hcard_zhalf : Nat.card ↥(f (zpowers (r half))) = 2 := hcard_in_L 0 _
    (fun h ↦ absurd ((mem_bot.mp (h ▸ mem_zpowers _) ▸ orderOf_one).symm.trans hr_half_ord)
      (by decide))
    (lt_of_le_of_ne (zpowers_le.mpr (by
      rw [show r half = sr 0 * sr (0 + half) by rw [sr_mul_sr, zero_add, sub_zero]]
      exact mul_mem (subset_closure (by simp)) (subset_closure (by simp))))
      fun h ↦ TauCeti.sr_notMem_dihedralRotations 0 (zpowers_le.mpr
        (TauCeti.r_mem_dihedralRotations half) (h ▸ subset_closure (by simp))))
  have hex_inv : ∀ {M : Subgroup G'}, Nat.card M = 2 → ∃ x : G', x * x = 1 ∧ x ≠ 1 ∧ M = zpowers x
    := fun {M} hM ↦ (by
    have _ : IsCyclic M := isCyclic_of_prime_card hM; obtain ⟨x₀, hx₀⟩ :=
      IsCyclic.exists_ofOrder_eq_natCard (α := M); have hord : orderOf x₀.1 = 2 := (orderOf_coe
      x₀).trans (hx₀.trans hM)
    exact ⟨x₀.1, by rw [← sq, ← hord, pow_orderOf_eq_one],
      fun h1 ↦ absurd ((h1 ▸ orderOf_one).symm.trans hord) (by decide),
      (eq_of_le_of_card_ge (zpowers_le.mpr x₀.2) (by rw [Nat.card_zpowers, hord, hM])).symm⟩)
  obtain ⟨s₀, hs₀_sq, hs₀_ne, hS₀⟩ := hex_inv (hcard_sr 0); obtain ⟨s₁, hs₁_sq, hs₁_ne, hS₁⟩ :=
    hex_inv (hcard_sr 1); have hsup_top_D : zpowers (sr (0 : ZMod (2 ^ m))) ⊔ zpowers (sr (1 :
    ZMod (2 ^ m))) = ⊤ := eq_top_iff.mpr fun g _ ↦ (by
      let W := zpowers (sr (0 : ZMod (2 ^ m))) ⊔ zpowers (sr (1 : ZMod (2 ^ m))); have h0W : sr 0
        ∈ W := (le_sup_left : _ ≤ W) (mem_zpowers _)
      have hr1W : r 1 ∈ W := (show (r 1 : DihedralGroup (2 ^ m)) = sr 0 * sr 1 by
        rw [sr_mul_sr, sub_zero]) ▸ mul_mem h0W ((le_sup_right : _ ≤ W) (mem_zpowers _))
      rcases g with i | i
      · rw [← ZMod.natCast_zmod_val i, ← r_one_pow]; exact pow_mem hr1W i.val
      · rw [show sr i = sr 0 * r i by rw [sr_mul_r, zero_add], ← ZMod.natCast_zmod_val i,
          ← r_one_pow]; exact mul_mem h0W (pow_mem hr1W i.val)); have hgen_G' : closure ({s₀, s₁}
    : Set G') = ⊤ := eq_top_iff.mpr <| (by
    rw [← f.map_top, ← hsup_top_D, f.map_sup, hS₀, hS₁]; exact sup_le (zpowers_le.mpr
      (subset_closure (by simp))) (zpowers_le.mpr (subset_closure (by simp)))); set n' := orderOf
    (s₀ * s₁); let e_dih : DihedralGroup n' ≃* G' := TauCeti.dihedralGroupMulEquiv hs₀_sq hs₁_sq
    hs₀_ne hs₁_ne rfl hgen_G'; have hPG' : IsPGroup 2 G' := isPGroup_of_forall_prime_orderOf_eq
    Nat.prime_two fun {y q} hq hy ↦ (by
      by_contra hq_ne2; let Q := zpowers y; have hQ_card : Nat.card Q = q := (Nat.card_zpowers
        y).trans hy; let P := f.symm Q; have hQP : Q = f P := (f.apply_symm_apply Q).symm; have
        hP_bot : P ≠ ⊥ := fun h ↦ hq.ne_one (by rw [← hQ_card, hQP, h, f.map_bot, card_bot]); have
        hP_atom : ∀ X < P, X = ⊥ := fun X hX ↦ f.injective <| (eq_bot_of_card_eq (f X) <|
        ((Nat.dvd_prime hq).mp (hQ_card ▸ card_dvd_of_le (f.lt_symm_apply.mp
        hX).le)).resolve_right (hQ_card ▸ (Group.card_lt_of_lt (f.lt_symm_apply.mp hX)).ne)).trans
        f.map_bot.symm; have hpP : (Nat.card P).Prime := card_prime_of_atom hP_bot hP_atom; have
        hP2 : Nat.card P = 2 := (Nat.prime_dvd_prime_iff_eq hpP Nat.prime_two).mp <|
        hpP.dvd_of_dvd_pow (n := m + 1)
        (by rw [pow_succ', ← nat_card]; exact card_subgroup_dvd_card P)
      by_cases hrot : P ≤ TauCeti.dihedralRotations (2 ^ m)
      · have hP_eq := (subgroup_eq_zpowers_r_of_le_rotations (pow_pos (by decide) m) hrot).2
        rw [hP2, show 2 ^ m / 2 = 2 ^ (m - 1) by
          rw [show 2 ^ m = 2 ^ (m - 1) * 2 by rw [← pow_succ]; congr 1; omega,
            Nat.mul_div_cancel _ (by decide)]] at hP_eq
        exact hq_ne2 (by rw [← hQ_card, hQP, hP_eq, hcard_zhalf])
      · obtain ⟨w, hwP, hwn⟩ : ∃ w ∈ P, w ∉ TauCeti.dihedralRotations (2 ^ m) := by
          by_contra hall; push Not at hall; exact hrot hall
        rcases w with i | j
        · exact (hwn (TauCeti.r_mem_dihedralRotations i)).elim
        · have hP_eq : zpowers (sr j) = P := by
            by_contra hne; have hb := hP_atom _ (lt_of_le_of_ne (zpowers_le.mpr hwP) hne)
            exact TauCeti.dihedralSr_ne_one j (mem_bot.mp (hb ▸ mem_zpowers _))
          exact hq_ne2 (by rw [← hQ_card, hQP, ← hP_eq, hcard_sr j])); have _ : Fact (Nat.Prime 2)
    := ⟨Nat.prime_two⟩; obtain ⟨s, hcardG'⟩ := IsPGroup.iff_card.mp hPG'; have h2n' : 2 * n' = 2 ^
    s := (by rw [← nat_card (n := n'), Nat.card_congr e_dih.toEquiv, hcardG']); have hn'pos : 0 <
    n' := orderOf_pos _; have hs1 : 1 ≤ s :=
    (by by_contra hs0; rw [show s = 0 by omega, pow_zero] at h2n'; omega); set m' := s - 1; have
    hn'_eq : n' = 2 ^ m' := (by
    have : 2 * n' = 2 * 2 ^ m' := (by rw [h2n', show s = m' + 1 by omega, pow_succ']); omega); let
    e_dih' := (show DihedralGroup (2 ^ m') ≃* DihedralGroup n' by rw [hn'_eq]).trans e_dih; have
    hcnt : ∀ k : ℕ, Nat.card (Subgroup (DihedralGroup (2 ^ k))) = 2 ^ (k + 1) + k := fun k ↦ (by
    have := QuaternionGroup.card_subgroups_two_pow k; have :=
      QuaternionGroup.card_subgroups_two_pow_eq_succ_dihedral k; omega); have heq : 2 ^ (m + 1) +
    m = 2 ^ (m' + 1) + m' := (by
    rw [← hcnt m, ← hcnt m', Nat.card_congr f.toEquiv, Nat.card_congr (MulEquiv.mapSubgroup
      e_dih').symm.toEquiv]); have hm_eq : m = m' := (by
    rcases lt_trichotomy m m' with h | rfl | h
    · have := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.add_lt_add_right h 1); omega
    · rfl
    · have := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.add_lt_add_right h 1); omega); subst
    hm_eq; exact ⟨e_dih'.symm⟩

/-! ### 3. Punctured Subgroup Lattice and Lollipop Width Formula -/
private lemma infIrred_map_of_orderIso {α β : Type*} [SemilatticeInf α] [SemilatticeInf β]
    (f : α ≃o β) {x : α} (hx : InfIrred x) : InfIrred (f x) :=
  ⟨fun hm ↦ hx.1 fun y hxy ↦ f.le_iff_le.mp (hm (f.le_iff_le.mpr hxy)), fun a b hab ↦
    (hx.2 (f.injective (a₁ := f.symm a ⊓ f.symm b) (a₂ := x)
      (by rw [f.map_inf, f.apply_symm_apply, f.apply_symm_apply, hab]))).imp
      (fun h ↦ by rw [← h, f.apply_symm_apply]) (fun h ↦ by rw [← h, f.apply_symm_apply])⟩

/-- Under an order isomorphism `e : {H : Subgroup G // H ≠ ⊥} ≃o Subgroup G'` when `⊥ : Subgroup
G` is meet-irreducible, a nontrivial subgroup `H ≠ ⊥` is meet-irreducible in `Subgroup G` if and
only if `e H` is meet-irreducible in `Subgroup G'`. -/
theorem infIrred_ne_bot_iff_of_orderIso {G G' : Type*} [Group G] [Group G'] (hbot : InfIrred (⊥ :
    Subgroup G)) (e : {H : Subgroup G // H ≠ ⊥} ≃o Subgroup G') (H : {H : Subgroup G // H ≠ ⊥}) :
    InfIrred (H : Subgroup G) ↔ InfIrred (e H) := by
  have hmap_inf : ∀ (A B : {X : Subgroup G // X ≠ ⊥}) (h : A.1 ⊓ B.1 ≠ ⊥), e ⟨A.1 ⊓ B.1, h⟩ = e A
    ⊓ e B := fun A B h ↦ le_antisymm (le_inf (e.le_iff_le.mpr (inf_le_left : A.1 ⊓ B.1 ≤ A.1))
    (e.le_iff_le.mpr (inf_le_right : A.1 ⊓ B.1 ≤ B.1))) (e.symm_apply_le.mp (le_inf
    (e.symm_apply_le.mpr inf_le_left) (e.symm_apply_le.mpr inf_le_right) : (e.symm (e A ⊓ e B)).1
    ≤ A.1 ⊓ B.1))
  refine ⟨fun ⟨hmax, hirr⟩ ↦ ⟨fun hm ↦ hmax fun K hHK ↦ e.le_iff_le.mp (hm (e.le_iff_le.mpr hHK :
      e H ≤ e ⟨K, fun h0 ↦ H.2 (le_bot_iff.mp (h0 ▸ hHK))⟩)), fun A B hAB ↦ ?_⟩,
    fun ⟨hmax, hirr⟩ ↦ ⟨fun hm ↦ hmax fun Y hHY ↦ by
      rw [← e.apply_symm_apply Y]; exact e.le_iff_le.mpr (hm (e.le_symm_apply.mpr hHY)),
    fun K L hKL ↦ ?_⟩⟩
  · let A₀ := e.symm A; let B₀ := e.symm B; have hne0 : A₀.1 ⊓ B₀.1 ≠ ⊥ := fun h0 ↦ (hbot.2
      h0).elim A₀.2 B₀.2; have heM : e ⟨A₀.1 ⊓ B₀.1, hne0⟩ = A ⊓ B :=
      (by rw [hmap_inf, e.apply_symm_apply, e.apply_symm_apply])
    exact (hirr (congrArg Subtype.val (e.injective (heM.trans hAB)))).imp
      (fun h ↦ by rw [← e.apply_symm_apply A]; exact congrArg e (Subtype.ext h))
      (fun h ↦ by rw [← e.apply_symm_apply B]; exact congrArg e (Subtype.ext h))
  · have hK : K ≠ ⊥ := fun h0 ↦ H.2 (le_bot_iff.mp (hKL ▸ h0 ▸ inf_le_left))
    have hL : L ≠ ⊥ := fun h0 ↦ H.2 (le_bot_iff.mp (hKL ▸ h0 ▸ inf_le_right))
    have heKL : e ⟨K, hK⟩ ⊓ e ⟨L, hL⟩ = e H := by
      rw [← hmap_inf ⟨K, hK⟩ ⟨L, hL⟩ (hKL.symm ▸ H.2)]
      exact congrArg e (Subtype.ext hKL)
    exact (hirr heKL).imp (fun h ↦ congrArg Subtype.val (e.injective h))
      (fun h ↦ congrArg Subtype.val (e.injective h))

open QuaternionGroup in
/-- Order isomorphism between the non-bottom subgroups of `QuaternionGroup (2 ^ m)` and the
subgroup lattice of `DihedralGroup (2 ^ m)` induced by `QuaternionGroup.toDihedralHom`. -/
def quaternionTwoPowNeBotOrderIso (m : ℕ) :
    {H : Subgroup (QuaternionGroup (2 ^ m)) // H ≠ ⊥} ≃o Subgroup (DihedralGroup (2 ^ m)) where
  toFun H := H.1.map (toDihedralHom (2 ^ m))
  invFun K := ⟨K.comap (toDihedralHom (2 ^ m)), fun hbot ↦ by
    have ha := hbot ▸ ker_le_comap (toDihedralHom (2 ^ m)) K (ker_toDihedralHom (2 ^ m) ▸
      mem_zpowers (a ((2 ^ m : ℕ) : ZMod (2 * 2 ^ m))))
    have hord : orderOf (a ((2 ^ m : ℕ) : ZMod (2 * 2 ^ m)) : QuaternionGroup (2 ^ m)) = 2 :=
      (orderOf_eq_two_iff (pow_ne_zero m (by decide))).mpr rfl
    rw [mem_bot.mp ha, orderOf_one] at hord; nomatch hord⟩
  left_inv H := Subtype.ext <| comap_map_eq_self ((ker_toDihedralHom _).trans_le
    (zpowers_a_le_of_ne_bot H.2))
  right_inv K := map_comap_eq_self_of_surjective (toDihedralHom_surjective _) K
  map_rel_iff' {H₁ H₂} := ⟨fun h ↦ by
    have hc : (H₁.1.map (toDihedralHom (2 ^ m))).comap (toDihedralHom (2 ^ m)) ≤
      (H₂.1.map (toDihedralHom (2 ^ m))).comap (toDihedralHom (2 ^ m)) := comap_mono h
    rwa [comap_map_eq_self ((ker_toDihedralHom _).trans_le (zpowers_a_le_of_ne_bot H₁.2)),
      comap_map_eq_self ((ker_toDihedralHom _).trans_le (zpowers_a_le_of_ne_bot H₂.2))] at hc,
    fun h ↦ map_mono h⟩

/-- Evaluation of `quaternionTwoPowNeBotOrderIso` on a non-bottom subgroup. -/
@[simp, grind =]
theorem quaternionTwoPowNeBotOrderIso_apply (m : ℕ)
    (H : {H : Subgroup (QuaternionGroup (2 ^ m)) // H ≠ ⊥}) :
    quaternionTwoPowNeBotOrderIso m H = H.1.map (QuaternionGroup.toDihedralHom (2 ^ m)) := by rfl

/-- Evaluation of `(quaternionTwoPowNeBotOrderIso m).symm` on a subgroup of `DihedralGroup (2 ^
m)`. -/
@[simp, grind =]
theorem quaternionTwoPowNeBotOrderIso_symm_apply (m : ℕ) (K : Subgroup (DihedralGroup (2 ^ m))) :
    ((quaternionTwoPowNeBotOrderIso m).symm K : Subgroup (QuaternionGroup (2 ^ m))) =
      K.comap (QuaternionGroup.toDihedralHom (2 ^ m)) := by rfl

/-- For `1 ≤ m`, the trivial subgroup `⊥ : Subgroup (QuaternionGroup (2 ^ m))` is
meet-irreducible, with unique cover `Subgroup.center (QuaternionGroup (2 ^ m))`. -/
theorem infIrred_bot_quaternionGroup_two_pow {m : ℕ} (hm : 1 ≤ m) : InfIrred (⊥ : Subgroup
    (QuaternionGroup (2 ^ m))) := by
  have h2m : 2 ≤ 2 ^ m := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hm)
  refine infIrred_of_lt_of_forall_gt_le (bot_lt_iff_ne_bot.mpr fun h ↦ ?_) fun H hH ↦
    QuaternionGroup.center_le_of_ne_bot hm hH.ne'; have hc := QuaternionGroup.natCard_center h2m;
    rw [h, card_bot] at hc; nomatch hc

/-- `IsMeetIrreducible` form of `infIrred_bot_quaternionGroup_two_pow`. -/
theorem isMeetIrreducible_bot_quaternionGroup_two_pow {m : ℕ} (hm : 1 ≤ m) : IsMeetIrreducible (⊥
  : Subgroup (QuaternionGroup (2 ^ m))) := isMeetIrreducible_iff_infIrred.mpr
  (infIrred_bot_quaternionGroup_two_pow hm)
private lemma mem_orbit_iff_eq_of_le_total {M : Type*} [Group M] [Finite M] (htot : ∀ A B :
  Subgroup M, A ≤ B ∨ B ≤ A) (U V : Subgroup M) : U ∈ orbit (ConjAct M) V ↔ U = V := ⟨fun ⟨g, hg⟩
  ↦ hg.symm.trans <| (htot (g • V) V).elim (fun h ↦ eq_of_le_of_card_ge h
  (Group.natCard_eq_of_mem_orbit ⟨g, rfl⟩).ge) (fun h ↦ (eq_of_le_of_card_ge h
  (Group.natCard_eq_of_mem_orbit ⟨g, rfl⟩).le).symm), fun h ↦ h ▸ ⟨1, one_smul _ _⟩⟩
private lemma transferWidth_eq_card_infIrred_of_forall_conjAct {M : Type*} [Group M] [Finite M]
    (htriv : ∀ (g : ConjAct M) (H : Subgroup M), g • H = H) : transferWidth M = Nat.card {H :
    Subgroup M // InfIrred H} := by
  rw [transferWidth_eq_card_infIrred_conjClasses]; refine (Nat.card_congr (Equiv.ofBijective
    Quotient.mk'' ⟨fun a b h ↦ ?_, Quotient.mk''_surjective⟩)).symm; obtain ⟨g, hg⟩ :=
    mem_orbit_iff.mp (Quotient.eq''.mp h); exact Subtype.ext ((htriv g b.1).symm.trans (congrArg
    Subtype.val hg)).symm
private lemma transferWidth_eq_succ_of_orbit_iff {M N : Type*} [Group M] [Finite M] [Group N]
    [Finite N] (hbot : InfIrred (⊥ : Subgroup M)) (e₀ : {H : Subgroup M // H ≠ ⊥} ≃o Subgroup N)
    (horb : ∀ A B : {H : Subgroup M // H ≠ ⊥}, A.1 ∈ orbit (ConjAct M) B.1 ↔ e₀ A ∈ orbit (ConjAct
    N) (e₀ B)) : transferWidth M = transferWidth N + 1 := by
  rw [transferWidth_eq_card_infIrred_conjClasses, transferWidth_eq_card_infIrred_conjClasses]
  let fwd : orbitRel.Quotient (ConjAct N) {K : Subgroup N // InfIrred K} ⊕ Unit →
      orbitRel.Quotient (ConjAct M) {H : Subgroup M // InfIrred H}
    | Sum.inr () => Quotient.mk'' ⟨⊥, hbot⟩
    | Sum.inl c => Quotient.liftOn' c (fun K ↦ Quotient.mk'' ⟨(e₀.symm K.1).1,
        (infIrred_ne_bot_iff_of_orderIso hbot e₀ (e₀.symm K.1)).mpr (by simpa using K.2)⟩)
        (fun K₁ K₂ hab ↦ by
          obtain ⟨d, hd⟩ := mem_orbit_iff.mp hab
          obtain ⟨g, hg⟩ := mem_orbit_iff.mp <|
            (horb (e₀.symm K₁.1) (e₀.symm K₂.1)).mpr ⟨d, by
              rw [e₀.apply_symm_apply, e₀.apply_symm_apply]
              exact congrArg Subtype.val hd⟩
          exact Quotient.eq''.mpr (mem_orbit_iff.mpr ⟨g, Subtype.ext hg⟩))
  have hne_inr : ∀ c, fwd (Sum.inl c) ≠ fwd (Sum.inr ()) := fun c h ↦ (by
    obtain ⟨K, rfl⟩ := Quotient.exists_rep c; obtain ⟨g, hg⟩ := mem_orbit_iff.mp (Quotient.eq''.mp
      h); exact (e₀.symm K.1).2 (((inferInstance : (⊥ : Subgroup M).Normal).conjAct g).symm.trans
      (congrArg Subtype.val hg)).symm)
  have hbij : Function.Bijective fwd := ⟨?_, ?_⟩
  · rw [← Nat.card_congr (Equiv.ofBijective fwd hbij), Nat.card_sum, Nat.card_unique (α := Unit)]
  · rintro (c₁ | ⟨⟩) (c₂ | ⟨⟩) h
    · obtain ⟨K₁, rfl⟩ := Quotient.exists_rep c₁; obtain ⟨K₂, rfl⟩ := Quotient.exists_rep c₂
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp (Quotient.eq''.mp h); obtain ⟨d, hd⟩ := mem_orbit_iff.mp
        <| (horb (e₀.symm K₁.1) (e₀.symm K₂.1)).mp ⟨g, congrArg Subtype.val hg⟩; rw
        [e₀.apply_symm_apply, e₀.apply_symm_apply] at hd; exact congrArg Sum.inl
        (Quotient.eq''.mpr (mem_orbit_iff.mpr ⟨d, Subtype.ext hd⟩))
    · exact (hne_inr c₁ h).elim
    · exact (hne_inr c₂ h.symm).elim
    · rfl
  · intro c; obtain ⟨⟨H, hH⟩, rfl⟩ := Quotient.exists_rep c; by_cases h0 : H = ⊥
    · subst h0; exact ⟨Sum.inr (), rfl⟩
    · refine ⟨Sum.inl (Quotient.mk'' ⟨e₀ ⟨H, h0⟩, (infIrred_ne_bot_iff_of_orderIso hbot e₀
        ⟨H, h0⟩).mp hH⟩), Quotient.eq''.mpr (mem_orbit_iff.mpr ⟨1, Subtype.ext ?_⟩)⟩
      dsimp only [val_conjAct_smul_infIrred]; rw [one_smul]
      exact (congrArg Subtype.val (e₀.symm_apply_apply ⟨H, h0⟩)).symm

/-- **Lollipop width reduction (`InfIrred` form)**: if `⊥ : Subgroup G` is meet-irreducible and
`{H : Subgroup G // H ≠ ⊥} ≃o Subgroup G'` for finite groups `G` and `G'`, then `transferWidth G =
transferWidth G' + 1`. -/
theorem transferWidth_eq_add_one_of_infIrred_bot_orderIso {G G' : Type*} [Group G] [Finite G]
    [Group G'] [Finite G'] (hbot : InfIrred (⊥ : Subgroup G)) (e : {H : Subgroup G // H ≠ ⊥} ≃o
    Subgroup G') : transferWidth G = transferWidth G' + 1 := by
  rcases isCyclic_or_quaternionGroup_of_infIrred_bot hbot with hcyc | ⟨m, hm, ⟨eG⟩⟩
  · obtain ⟨_, hp, hP, _⟩ := isPGroup_and_unique_prime_order_of_infIrred_bot hbot; have _ : Fact
      (Nat.card G).minFac.Prime := ⟨hp⟩; have htotG : ∀ A B : Subgroup G, A ≤ B ∨ B ≤ A :=
      hP.le_total_of_isCyclic; have htotG' : ∀ A B : Subgroup G', A ≤ B ∨ B ≤ A := fun A B ↦
      (htotG (e.symm A).1 (e.symm B).1).imp (fun h ↦ by simpa using e.le_iff_le.mpr h) (fun h ↦ by
      simpa using e.le_iff_le.mpr h); refine transferWidth_eq_succ_of_orbit_iff hbot e fun A B ↦
      ?_; rw [mem_orbit_iff_eq_of_le_total htotG, mem_orbit_iff_eq_of_le_total htotG',
      e.injective.eq_iff, Subtype.ext_iff]
  · let q := QuaternionGroup.toDihedralHom (2 ^ m); let e₀ := quaternionTwoPowNeBotOrderIso m
    have hmap_smul : ∀ (g : QuaternionGroup (2 ^ m)) (H : Subgroup (QuaternionGroup (2 ^ m))),
      (toConjAct g • H).map q = toConjAct (q g) • H.map q := fun g H ↦ (by
      ext x; simp only [mem_map, mem_smul_pointwise_iff_exists, toConjAct_smul]; exact ⟨fun ⟨_,
        ⟨z, hz, rfl⟩, hxy⟩ ↦ ⟨q z, ⟨z, hz, rfl⟩, by simpa [map_mul, map_inv] using hxy⟩, fun ⟨_,
        ⟨z, hz, rfl⟩, hzx⟩ ↦ ⟨g * z * g⁻¹, ⟨z, hz, rfl⟩, by simpa [map_mul, map_inv] using hzx⟩⟩)
    have hwQ : transferWidth (QuaternionGroup (2 ^ m)) = transferWidth (DihedralGroup (2 ^ m)) + 1
      := transferWidth_eq_succ_of_orbit_iff (infIrred_bot_quaternionGroup_two_pow hm) e₀ fun A B ↦
        ⟨fun ⟨g, hg⟩ ↦ ⟨toConjAct (q g.ofConjAct), by
          change toConjAct (q g.ofConjAct) • B.1.map q = A.1.map q
          rw [← hmap_smul, toConjAct_ofConjAct]; exact congrArg (map q) hg⟩,
        fun ⟨d, hd⟩ ↦ by
          obtain ⟨g, hg⟩ := QuaternionGroup.toDihedralHom_surjective _ d.ofConjAct
          have hB' : toConjAct g • B.1 ≠ ⊥ := fun h0 ↦ B.2 <| by
            have := congrArg ((toConjAct g)⁻¹ • ·) h0
            rwa [inv_smul_smul, (inferInstance : (⊥ : Subgroup _).Normal).conjAct] at this
          refine ⟨toConjAct g, congrArg Subtype.val (e₀.injective (a₁ := ⟨_, hB'⟩) ?_)⟩
          rw [quaternionTwoPowNeBotOrderIso_apply, hmap_smul, hg, toConjAct_ofConjAct]; exact hd⟩
    let me := MulEquiv.mapSubgroup eG; let eG_ne : {H : Subgroup G // H ≠ ⊥} ≃o
      {H : Subgroup (QuaternionGroup (2 ^ m)) // H ≠ ⊥} := ⟨⟨fun H ↦ ⟨me H.1, fun h0 ↦ H.2
      (me.injective (h0.trans me.map_bot.symm))⟩, fun K ↦ ⟨me.symm K.1, fun h0 ↦ K.2
      (me.symm.injective (h0.trans me.symm.map_bot.symm))⟩, fun H ↦ Subtype.ext
      (me.symm_apply_apply H.1), fun K ↦ Subtype.ext (me.apply_symm_apply K.1)⟩, me.map_rel_iff'⟩
    let f : Subgroup (DihedralGroup (2 ^ m)) ≃o Subgroup G' := e₀.symm.trans (eG_ne.symm.trans e)
    have hwG' : transferWidth G' = transferWidth (DihedralGroup (2 ^ m)) := (by
      rcases eq_or_lt_of_le hm with rfl | hm2
      · rw [pow_one] at f ⊢; have hN_G' := (normal_and_card_eq_four_of_orderIso_dihedral_two
          f).2.1; have hN_D2 := (normal_and_card_eq_four_of_orderIso_dihedral_two (OrderIso.refl
          _)).2.1; rw [transferWidth_eq_card_infIrred_of_forall_conjAct (fun g H ↦ (hN_G'
          H).conjAct g), transferWidth_eq_card_infIrred_of_forall_conjAct (fun g H ↦ (hN_D2
          H).conjAct g)]; exact (Nat.card_congr ⟨fun K ↦ ⟨f K.1, infIrred_map_of_orderIso f K.2⟩,
          fun K' ↦ ⟨f.symm K'.1, infIrred_map_of_orderIso f.symm K'.2⟩, fun K ↦ Subtype.ext
          (f.symm_apply_apply K.1), fun K' ↦ Subtype.ext (f.apply_symm_apply K'.1)⟩).symm
      · obtain ⟨eG'⟩ := nonempty_mulEquiv_dihedral_two_pow_of_orderIso hm2 f; exact
          transferWidth_congr eG'); rw [transferWidth_congr eG, hwQ, hwG']

/-- **Lollipop width reduction (`IsMeetIrreducible` form)**: if `⊥ : Subgroup G` is
meet-irreducible and `{H : Subgroup G // H ≠ ⊥} ≃o Subgroup G'` for finite groups `G` and `G'`,
then `transferWidth G = transferWidth G' + 1`. -/
theorem transferWidth_eq_add_one_of_isMeetIrreducible_bot_orderIso {G G' : Type*} [Group G]
  [Finite G] [Group G'] [Finite G'] (hbot : IsMeetIrreducible (⊥ : Subgroup G)) (e : {H : Subgroup
  G // H ≠ ⊥} ≃o Subgroup G') : transferWidth G = transferWidth G' + 1 :=
  transferWidth_eq_add_one_of_infIrred_bot_orderIso (isMeetIrreducible_iff_infIrred.mp hbot) e

/-! ### 4. Transfer Width of Generalized Quaternion Groups -/
/-- For `1 ≤ m`, `transferWidth (QuaternionGroup (2 ^ m))` exceeds `transferWidth (DihedralGroup
(2 ^ m))` by `1`. -/
theorem transferWidth_quaternionGroup_two_pow_eq_dihedral_add_one {m : ℕ} (hm : 1 ≤ m) :
  transferWidth (QuaternionGroup (2 ^ m)) = transferWidth (DihedralGroup (2 ^ m)) + 1 :=
  transferWidth_eq_add_one_of_infIrred_bot_orderIso (infIrred_bot_quaternionGroup_two_pow hm)
  (quaternionTwoPowNeBotOrderIso m)

/-- **Transfer width of generalized quaternion groups**: for `1 ≤ m`, `transferWidth
(QuaternionGroup (2 ^ m)) = 2 * m + 2`. -/
theorem transferWidth_quaternionGroup_two_pow {m : ℕ} (hm : 1 ≤ m) : transferWidth
    (QuaternionGroup (2 ^ m)) = 2 * m + 2 := by
  have hn : 1 < 2 ^ m := one_lt_pow₀ (by decide) (by omega); have hd : transferWidth
    (DihedralGroup (2 ^ m)) = 2 * m + 1 := (by
    simpa using transferWidth_dihedralGroup_of_eq_two_pow_mul_prod (n := 2 ^ m) (m := m) (k := 0)
      (p := Fin.elim0) (i := Fin.elim0) hn (fun x ↦ Fin.elim0 x) (fun x ↦ Fin.elim0 x) (by simp))
  rw [transferWidth_quaternionGroup_two_pow_eq_dihedral_add_one hm, hd]

/-- The transfer width of the quaternion group `QuaternionGroup 2` ($Q_8$) equals `4`. -/
theorem transferWidth_quaternionGroup_two : transferWidth (QuaternionGroup 2) = 4 := by
  simpa using transferWidth_quaternionGroup_two_pow (m := 1) le_rfl

end Papers.arxiv_2511_13439
