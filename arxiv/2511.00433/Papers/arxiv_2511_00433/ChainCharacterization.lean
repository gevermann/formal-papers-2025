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
public import Papers.arxiv_2511_00433.GeneralPoset
public import Papers.arxiv_2511_00433.PGroupChainLemmas
public import Papers.arxiv_2511_00433.OpenProblems
public import PaperLib.GroupTheory.PGroup.ElemAbelian
public import PaperLib.GroupTheory.PGroup.NormalAbelian
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

/-!
# Chain Characterization of $\mathrm{AutCl}(G)$

This module proves Section 3, Theorem 3.3 of `arXiv:2511.00433`, characterizing finite groups
$G$ whose poset $\mathrm{AutCl}(G)$ of automorphic subgroup classes is a chain (linear order):
$G$ must be a cyclic $p$-group, an elementary abelian $p$-group, or isomorphic to $Q_8$.

## Main declarations

* `Papers.arxiv_2511_00433.AutCl.linearOrderOfTotal`: equips $\mathrm{AutCl}(G)$ with a
  `LinearOrder` whenever `≤` is total.
* `Papers.arxiv_2511_00433.AutCl.isLinearOrder_iff`: Section 3, Theorem 3.3 characterizing
  finite groups $G$ with totally ordered $\mathrm{AutCl}(G)$.
* `Papers.arxiv_2511_00433.AutCl.nonempty_linearOrder_iff`: `Nonempty (LinearOrder (AutCl G))`
  formulation extending `AutCl.instPartialOrder`.
* `Papers.arxiv_2511_00433.witness_chainCharacterization`: unconditional non-degenerate
  witnesses for all three chain families ($\mathbb{Z}_4$, $\mathbb{Z}_2 \times \mathbb{Z}_2$,
  $Q_8$) and the non-chain $p$-group $\mathrm{Heis}(\mathbb{Z}_3)$.

## Source correspondence

* `main.tex` (`arXiv:2511.00433`):
  * Section 3, Theorem 3.3: `AutCl.linearOrderOfTotal`, `AutCl.isLinearOrder_iff`,
    `AutCl.nonempty_linearOrder_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2511_00433

open scoped commutatorElement

/-! ### 1. Chain Characterization Helpers and Theorem 3.3 -/

section ChainCharacterization

private lemma card_sup_eq_mul_of_normal_of_disjoint {G : Type*} [Group G]
    {H K : Subgroup G} [H.Normal] (hdisj : H ⊓ K = ⊥) :
    Nat.card ↥(H ⊔ K) = Nat.card ↥H * Nat.card ↥K := by
  have hrel1 := Subgroup.relIndex_mul_card (H := H) (K := K ⊔ H)
  rw [inf_of_le_left le_sup_right] at hrel1
  have hrel2 := Subgroup.relIndex_mul_card (H := H) (K := K)
  rw [hdisj, Subgroup.card_bot, mul_one] at hrel2
  have hrel_eq : H.relIndex (K ⊔ H) = H.relIndex K := by
    rw [Subgroup.relIndex, Subgroup.relIndex, Subgroup.index_eq_card, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient K H).toEquiv.symm]
  rw [sup_comm, ← hrel1, hrel_eq, hrel2, mul_comm]

private lemma quaternion_a_inv {k : ℕ} (i : ZMod (2 * k)) :
    (QuaternionGroup.a i : QuaternionGroup k)⁻¹ = QuaternionGroup.a (-i) :=
  inv_eq_of_mul_eq_one_right (by
    rw [QuaternionGroup.a_mul_a, add_neg_cancel, QuaternionGroup.a_zero, QuaternionGroup.one_def])

private lemma quaternion_a_one_pow {k : ℕ} (m : ℕ) :
    (QuaternionGroup.a (1 : ZMod (2 * k))) ^ m = QuaternionGroup.a (m : ZMod (2 * k)) := by
  induction m with
  | zero => rw [pow_zero, Nat.cast_zero, QuaternionGroup.a_zero, QuaternionGroup.one_def]
  | succ m ih => rw [pow_succ, ih, QuaternionGroup.a_mul_a, Nat.cast_add, Nat.cast_one]

private lemma quaternion_a_one_zpow {k : ℕ} (t : ℤ) :
    (QuaternionGroup.a (1 : ZMod (2 * k))) ^ t = QuaternionGroup.a (t : ZMod (2 * k)) := by
  cases t with
  | ofNat m => exact (zpow_natCast _ m).trans ((quaternion_a_one_pow m).trans (by simp))
  | negSucc m =>
    rw [zpow_negSucc, quaternion_a_one_pow, quaternion_a_inv]; congr 1; push_cast; ring

private lemma orderOf_quaternion_a_one {k : ℕ} (hk : k ≠ 0) :
    orderOf (QuaternionGroup.a 1 : QuaternionGroup k) = 2 * k := by
  have : NeZero (2 * k) := ⟨by omega⟩; rw [orderOf_eq_iff (by omega)]
  refine ⟨?_, fun m hm_lt hm_pos hpow ↦ ?_⟩
  · rw [quaternion_a_one_pow, ZMod.natCast_self, QuaternionGroup.a_zero, QuaternionGroup.one_def]
  · rw [quaternion_a_one_pow, QuaternionGroup.one_def, QuaternionGroup.a.injEq] at hpow
    exact absurd (Nat.le_of_dvd hm_pos ((ZMod.natCast_eq_zero_iff m (2 * k)).mp hpow))
      (not_le.mpr hm_lt)

private lemma quaternion_xa_conj_a_one (k : ℕ) (i : ZMod (2 * k)) :
    (QuaternionGroup.xa i : QuaternionGroup k) * QuaternionGroup.a 1 *
      (QuaternionGroup.xa i)⁻¹ = (QuaternionGroup.a 1)⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, QuaternionGroup.xa_mul_a, quaternion_a_inv, QuaternionGroup.a_mul_xa,
    sub_neg_eq_add]

/-- Equip $\mathrm{AutCl}(G)$ with a linear order structure whenever its partial order is total. -/
@[instance_reducible] noncomputable def AutCl.linearOrderOfTotal {G : Type*} [Group G] [Finite G]
    (htot : Std.Total (· ≤ · : AutCl G → AutCl G → Prop)) : LinearOrder (AutCl G) := by
  classical
  exact { AutCl.instPartialOrder with le_total := htot.total, toDecidableLE := Classical.decRel _ }

private lemma not_total_le_of_not_autRel_of_natCard_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hcard : Nat.card ↥H = Nat.card ↥K) (hnrel : ¬ AutRel H K) :
    ¬ Std.Total (· ≤ · : AutCl G → AutCl G → Prop) := by
  intro htot; rcases htot.total (AutCl.mk H) (AutCl.mk K) with hle | hle
  · exact hnrel (AutCl.mk_eq_mk_iff.mp (AutCl.eq_of_le_of_natCard_eq hle hcard))
  · exact hnrel (autRel_symm (AutCl.mk_eq_mk_iff.mp (AutCl.eq_of_le_of_natCard_eq hle hcard.symm)))

private lemma not_total_le_quaternion_of_four_le {n : ℕ} (hn4 : 4 ≤ n) :
    ¬ Std.Total (· ≤ · : AutCl (QuaternionGroup (2 ^ (n - 2))) →
        AutCl (QuaternionGroup (2 ^ (n - 2))) → Prop) := by
  let k : ℕ := 2 ^ (n - 2); let m' : ℕ := 2 ^ (n - 3)
  have hk_ne : k ≠ 0 := pow_ne_zero _ (by decide)
  have hk_eq : k = 2 * m' := by dsimp [k, m']; rw [← pow_succ']; congr 1; omega
  have h2k_ge8 : 8 ≤ 2 * k := Nat.le_trans (by decide : 8 ≤ 2 ^ 3)
    (by rw [show 2 * k = 2 ^ (n - 1) by dsimp [k]; rw [← pow_succ']; congr 1; omega]
        exact Nat.pow_le_pow_right (by decide) (by omega))
  let H₁ : Subgroup (QuaternionGroup k) := Subgroup.zpowers (QuaternionGroup.a 1)
  have hH₁_card : Nat.card ↥H₁ = 2 * k := by rw [Nat.card_zpowers, orderOf_quaternion_a_one hk_ne]
  let c : QuaternionGroup k := QuaternionGroup.a 2
  let x : QuaternionGroup k := QuaternionGroup.xa 0
  have hc_eq : c = (QuaternionGroup.a 1 : QuaternionGroup k) ^ 2 := by
    dsimp [c]; rw [sq, QuaternionGroup.a_mul_a, one_add_one_eq_two]
  have hc_ord : orderOf c = 2 * m' := by
    rw [hc_eq, orderOf_pow, orderOf_quaternion_a_one hk_ne, hk_eq,
      Nat.gcd_eq_right (dvd_mul_of_dvd_right (dvd_mul_right 2 m') 2),
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hx_sq : x ^ 2 = c ^ m' := by
    rw [QuaternionGroup.xa_sq, hc_eq, ← pow_mul, ← hk_eq, quaternion_a_one_pow]
  have hconj : x * c * x⁻¹ = c⁻¹ := by
    rw [hc_eq, sq, show x * (QuaternionGroup.a 1 * QuaternionGroup.a 1) * x⁻¹ =
        (x * QuaternionGroup.a 1 * x⁻¹) * (x * QuaternionGroup.a 1 * x⁻¹) by group,
      quaternion_xa_conj_a_one k 0, mul_inv_rev]
  have hx_not : x ∉ Subgroup.zpowers c := fun hmem ↦ by
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hrot : c ^ t ∈ Subgroup.zpowers (QuaternionGroup.a 1 : QuaternionGroup k) := by
      rw [hc_eq, ← zpow_natCast, ← zpow_mul]; exact Subgroup.zpow_mem_zpowers _ _
    obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp (ht ▸ hrot)
    rw [quaternion_a_one_zpow] at hs; nomatch hs
  let φ := QuaternionGroup.liftHom (hc_ord ▸ pow_orderOf_eq_one c) hx_sq hconj
  let H₂ : Subgroup (QuaternionGroup k) := φ.range; have hH₂_card : Nat.card ↥H₂ = 2 * k := by
    change Nat.card ↥(Set.range φ) = 2 * k; rw [Nat.card_congr (Equiv.ofInjective φ
      (QuaternionGroup.liftHom_injective hc_ord hx_sq hconj hx_not)).symm,
      QuaternionGroup.nat_card, hk_eq]; ring
  have hH₂_nc : ¬ IsMulCommutative ↥H₂ := fun hcomm ↦ by
    have hcx : c * x = x * c := congrArg Subtype.val
      (@mul_comm' ↥H₂ _ hcomm ⟨c, ⟨QuaternionGroup.a 1, QuaternionGroup.liftHom_a_one _ _ _⟩⟩
        ⟨x, ⟨QuaternionGroup.xa 0, QuaternionGroup.liftHom_xa_zero _ _ _⟩⟩)
    simp only [c, x, QuaternionGroup.a_mul_xa, QuaternionGroup.xa_mul_a, zero_add,
      QuaternionGroup.xa.injEq] at hcx
    have h4 : (4 : ZMod (2 * k)) = 0 := by linear_combination -hcx
    have := Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 4 (2 * k)).mp (by push_cast; exact h4))
    omega
  refine not_total_le_of_not_autRel_of_natCard_eq (hH₁_card.trans hH₂_card.symm) ?_
  rintro ⟨f, hf⟩; apply hH₂_nc; have he : ↥H₁ ≃* ↥H₂ := hf ▸ f.subgroupMap H₁
  exact ⟨⟨fun a b ↦ he.symm.injective (by
    rw [map_mul, map_mul]; exact @mul_comm' ↥H₁ _ inferInstance (he.symm a) (he.symm b))⟩⟩

private def heisU (p : ℕ) : TauCeti.HeisenbergGroup (ZMod p) := ⟨0, 1, 0⟩
private def heisV (p : ℕ) : TauCeti.HeisenbergGroup (ZMod p) := ⟨1, 0, 0⟩
private def heisW (p : ℕ) : TauCeti.HeisenbergGroup (ZMod p) := ⟨0, 0, 1⟩

private lemma heisU_pow (p : ℕ) : (heisU p) ^ p = 1 := by
  rw [heisU, TauCeti.HeisenbergGroup.pow_eq]; ext <;> simp

private lemma heisW_pow (p : ℕ) : (heisW p) ^ p = 1 := by
  rw [heisW, TauCeti.HeisenbergGroup.pow_eq]; ext <;> simp

private lemma heisV_mul_heisU (p : ℕ) :
    heisV p * heisU p = heisU p * heisV p * heisW p := by
  ext <;> simp [heisU, heisV, heisW]

private lemma pow_mod_eq_pow {G : Type*} [Group G] {g : G} {p : ℕ}
    (hg : g ^ p = 1) (m : ℕ) : g ^ (m % p) = g ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m p, pow_add, pow_mul, hg, one_pow, one_mul]

private lemma mul_pow_comm_rel {G : Type*} [Group G] {u v w : G}
    (hwu : w * u = u * w) (hvu : v * u = u * v * w) (n : ℕ) :
    v * u ^ n = u ^ n * v * w ^ n := by
  have hcw : Commute w u := hwu
  induction n with
  | zero => simp
  | succ n ih =>
    calc v * u ^ (n + 1) = (v * u ^ n) * u := by rw [pow_succ, mul_assoc]
      _ = (u ^ n * v * w ^ n) * u := by rw [ih]
      _ = u ^ n * v * (w ^ n * u) := by simp only [mul_assoc]
      _ = u ^ n * v * (u * w ^ n) := by rw [(hcw.pow_left n).eq]
      _ = u ^ n * (v * u) * w ^ n := by simp only [mul_assoc]
      _ = u ^ n * (u * v * w) * w ^ n := by rw [hvu]
      _ = u ^ (n + 1) * v * w ^ (n + 1) := by
        rw [pow_succ, pow_succ']; simp only [mul_assoc]

private lemma pow_mul_pow_comm_rel {G : Type*} [Group G] {u v w : G}
    (hwu : w * u = u * w) (hwv : w * v = v * w) (hvu : v * u = u * v * w) (m n : ℕ) :
    v ^ m * u ^ n = u ^ n * v ^ m * w ^ (m * n) := by
  have hcwv : Commute w v := hwv
  induction m with
  | zero => simp
  | succ m ih =>
    calc v ^ (m + 1) * u ^ n = v * (v ^ m * u ^ n) := by rw [pow_succ', mul_assoc]
      _ = v * (u ^ n * v ^ m * w ^ (m * n)) := by rw [ih]
      _ = (v * u ^ n) * v ^ m * w ^ (m * n) := by simp only [mul_assoc]
      _ = (u ^ n * v * w ^ n) * v ^ m * w ^ (m * n) := by
        rw [mul_pow_comm_rel hwu hvu n]
      _ = u ^ n * v * (w ^ n * v ^ m) * w ^ (m * n) := by simp only [mul_assoc]
      _ = u ^ n * v * (v ^ m * w ^ n) * w ^ (m * n) := by
        rw [(hcwv.pow_pow n m).eq]
      _ = u ^ n * (v * v ^ m) * (w ^ n * w ^ (m * n)) := by simp only [mul_assoc]
      _ = u ^ n * v ^ (m + 1) * w ^ ((m + 1) * n) := by
        rw [← pow_succ', ← pow_add, Nat.succ_mul, Nat.add_comm (m * n) n]

private def heisLiftHomZMod (p : ℕ) [NeZero p] {G : Type*} [Group G] (u v w : G)
    (hu : u ^ p = 1) (hv : v ^ p = 1) (hw : w ^ p = 1)
    (hwu : w * u = u * w) (hwv : w * v = v * w) (hvu : v * u = u * v * w) :
    TauCeti.HeisenbergGroup (ZMod p) →* G where
  toFun a := u ^ a.y.val * v ^ a.x.val * w ^ a.z.val
  map_one' := by simp
  map_mul' a b := by
    have hcw : Commute w u := hwu
    have hcv : Commute w v := hwv
    have hw_rot : w ^ a.z.val * w ^ b.z.val * w ^ (a.x.val * b.y.val) =
        w ^ (a.x.val * b.y.val) * w ^ a.z.val * w ^ b.z.val := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, add_comm (a.z.val + b.z.val), add_assoc]
    have hvw_comm : v ^ b.x.val * w ^ (a.x.val * b.y.val) =
        w ^ (a.x.val * b.y.val) * v ^ b.x.val :=
      (hcv.pow_pow (a.x.val * b.y.val) b.x.val).symm.eq
    have hwu_comm : w ^ a.z.val * u ^ b.y.val = u ^ b.y.val * w ^ a.z.val :=
      (hcw.pow_pow a.z.val b.y.val).eq
    have hwv_comm : w ^ a.z.val * v ^ b.x.val = v ^ b.x.val * w ^ a.z.val :=
      (hcv.pow_pow a.z.val b.x.val).eq
    simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
      TauCeti.HeisenbergGroup.mul_z, ZMod.val_add, ZMod.val_mul]
    rw [pow_mod_eq_pow hu, pow_mod_eq_pow hv, pow_mod_eq_pow hw, pow_add, pow_add, pow_add,
      pow_mod_eq_pow hw, pow_mod_eq_pow hw, pow_add]
    calc u ^ a.y.val * u ^ b.y.val * (v ^ a.x.val * v ^ b.x.val) *
          (w ^ a.z.val * w ^ b.z.val * w ^ (a.x.val * b.y.val))
        = u ^ a.y.val * u ^ b.y.val * (v ^ a.x.val * v ^ b.x.val) *
          (w ^ (a.x.val * b.y.val) * w ^ a.z.val * w ^ b.z.val) := by rw [hw_rot]
      _ = u ^ a.y.val * u ^ b.y.val * v ^ a.x.val * (v ^ b.x.val * w ^ (a.x.val * b.y.val)) *
          w ^ a.z.val * w ^ b.z.val := by simp only [mul_assoc]
      _ = u ^ a.y.val * (u ^ b.y.val * v ^ a.x.val * w ^ (a.x.val * b.y.val)) *
          v ^ b.x.val * w ^ a.z.val * w ^ b.z.val := by
          rw [hvw_comm]; simp only [mul_assoc]
      _ = u ^ a.y.val * (v ^ a.x.val * u ^ b.y.val) * (v ^ b.x.val * w ^ a.z.val) *
          w ^ b.z.val := by
          rw [← pow_mul_pow_comm_rel hwu hwv hvu]; simp only [mul_assoc]
      _ = u ^ a.y.val * v ^ a.x.val * (u ^ b.y.val * w ^ a.z.val) *
          v ^ b.x.val * w ^ b.z.val := by
          rw [← hwv_comm]; simp only [mul_assoc]
      _ = (u ^ a.y.val * v ^ a.x.val * w ^ a.z.val) *
          (u ^ b.y.val * v ^ b.x.val * w ^ b.z.val) := by
          rw [← hwu_comm]; simp only [mul_assoc]

private lemma heisLiftHomZMod_heisU (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] (u v w : G)
    (hu : u ^ p = 1) (hv : v ^ p = 1) (hw : w ^ p = 1)
    (hwu : w * u = u * w) (hwv : w * v = v * w) (hvu : v * u = u * v * w) :
    heisLiftHomZMod p u v w hu hv hw hwu hwv hvu (heisU p) = u := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  simp [heisLiftHomZMod, heisU, ZMod.val_one]

private lemma heisLiftHomZMod_heisV (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] (u v w : G)
    (hu : u ^ p = 1) (hv : v ^ p = 1) (hw : w ^ p = 1)
    (hwu : w * u = u * w) (hwv : w * v = v * w) (hvu : v * u = u * v * w) :
    heisLiftHomZMod p u v w hu hv hw hwu hwv hvu (heisV p) = v := by
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  simp [heisLiftHomZMod, heisV, ZMod.val_one]

private lemma heisLiftHomZMod_injective (p : ℕ) [Fact p.Prime] {G : Type*} [Group G] (u v w : G)
    (hu : u ^ p = 1) (hv : v ^ p = 1) (hw : w ^ p = 1)
    (hwu : w * u = u * w) (hwv : w * v = v * w) (hvu : v * u = u * v * w) (hw1 : w ≠ 1) :
    Function.Injective (heisLiftHomZMod p u v w hu hv hw hwu hwv hvu) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  change u ^ a.y.val * v ^ a.x.val * w ^ a.z.val = 1 at ha
  have hord : orderOf w = p := orderOf_eq_prime hw hw1
  have hcw_u : Commute w u := hwu
  have hcw_v : Commute w v := hwv
  have hz_of_pow : ∀ m : ℕ, m < p → w ^ m = 1 → m = 0 := fun m hm hwm ↦
    Nat.eq_zero_of_dvd_of_lt (hord ▸ orderOf_dvd_of_pow_eq_one hwm) hm
  have hxj : w ^ a.x.val = 1 := by
    have hmul : u * w ^ a.x.val = u * 1 := by
      calc u * w ^ a.x.val
          = u * (u ^ a.y.val * v ^ a.x.val * w ^ a.z.val) * w ^ a.x.val := by rw [ha, mul_one]
        _ = (u * u ^ a.y.val) * v ^ a.x.val * (w ^ a.z.val * w ^ a.x.val) := by
            simp only [mul_assoc]
        _ = u ^ a.y.val * u * v ^ a.x.val * (w ^ a.x.val * w ^ a.z.val) := by
            rw [← pow_succ', pow_succ, ← pow_add, ← pow_add, add_comm a.z.val a.x.val]
        _ = u ^ a.y.val * (u * v ^ a.x.val * w ^ a.x.val) * w ^ a.z.val := by
            simp only [mul_assoc]
        _ = u ^ a.y.val * (v ^ a.x.val * u) * w ^ a.z.val := by
            have h := pow_mul_pow_comm_rel hwu hwv hvu a.x.val 1
            rw [pow_one, mul_one] at h; rw [← h]
        _ = u ^ a.y.val * v ^ a.x.val * (u * w ^ a.z.val) := by simp only [mul_assoc]
        _ = u ^ a.y.val * v ^ a.x.val * (w ^ a.z.val * u) := by
            rw [(hcw_u.pow_left a.z.val).symm.eq]
        _ = (u ^ a.y.val * v ^ a.x.val * w ^ a.z.val) * u := by simp only [mul_assoc]
        _ = u * 1 := by rw [ha, one_mul, mul_one]
    exact mul_left_cancel hmul
  have hx0 : a.x.val = 0 := hz_of_pow a.x.val a.x.val_lt hxj
  have hyi : w ^ a.y.val = 1 := by
    have hmul : v * w ^ a.y.val = v * 1 := by
      calc v * w ^ a.y.val
          = (u ^ a.y.val * v ^ a.x.val * w ^ a.z.val) * v * w ^ a.y.val := by rw [ha, one_mul]
        _ = u ^ a.y.val * v ^ a.x.val * (w ^ a.z.val * v) * w ^ a.y.val := by
            simp only [mul_assoc]
        _ = u ^ a.y.val * (v ^ a.x.val * v) * (w ^ a.z.val * w ^ a.y.val) := by
            rw [(hcw_v.pow_left a.z.val).eq]; simp only [mul_assoc]
        _ = u ^ a.y.val * (v * v ^ a.x.val) * (w ^ a.y.val * w ^ a.z.val) := by
            rw [← pow_succ, pow_succ', ← pow_add, ← pow_add, add_comm a.z.val a.y.val]
        _ = u ^ a.y.val * v * (v ^ a.x.val * w ^ a.y.val) * w ^ a.z.val := by
            simp only [mul_assoc]
        _ = (u ^ a.y.val * v * w ^ a.y.val) * v ^ a.x.val * w ^ a.z.val := by
            rw [(hcw_v.pow_pow a.y.val a.x.val).symm.eq]; simp only [mul_assoc]
        _ = (v * u ^ a.y.val) * v ^ a.x.val * w ^ a.z.val := by
            rw [← mul_pow_comm_rel hwu hvu a.y.val]
        _ = v * (u ^ a.y.val * v ^ a.x.val * w ^ a.z.val) := by simp only [mul_assoc]
        _ = v * 1 := by rw [ha]
    exact mul_left_cancel hmul
  have hy0 : a.y.val = 0 := hz_of_pow a.y.val a.y.val_lt hyi
  have hzk : w ^ a.z.val = 1 := by simpa [hx0, hy0] using ha
  have hz0 : a.z.val = 0 := hz_of_pow a.z.val a.z.val_lt hzk
  ext
  · exact (ZMod.val_eq_zero _).mp hx0
  · exact (ZMod.val_eq_zero _).mp hy0
  · exact (ZMod.val_eq_zero _).mp hz0

private lemma not_total_le_heisenberg_zmod {p : ℕ} [Fact p.Prime] :
    ¬ Std.Total (· ≤ · : AutCl (TauCeti.HeisenbergGroup (ZMod p)) →
        AutCl (TauCeti.HeisenbergGroup (ZMod p)) → Prop) := by
  have hp : p.Prime := Fact.out
  let u := heisU p; let v := heisV p; let w := heisW p
  let U : Subgroup (TauCeti.HeisenbergGroup (ZMod p)) := Subgroup.zpowers u
  let W : Subgroup (TauCeti.HeisenbergGroup (ZMod p)) := Subgroup.zpowers w
  have hu_ord : orderOf u = p := orderOf_eq_prime (heisU_pow p) fun h1 ↦
    one_ne_zero (congrArg TauCeti.HeisenbergGroup.y h1)
  have hw_ord : orderOf w = p := orderOf_eq_prime (heisW_pow p) fun h1 ↦
    one_ne_zero (congrArg TauCeti.HeisenbergGroup.z h1)
  have hw_cent : w ∈ Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)) :=
    Subgroup.mem_center_iff.mpr fun g ↦ by ext <;> simp [w, heisW, add_comm]
  have hW_norm : W.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hw_cent)
  have hU_not_norm : ¬ U.Normal := by
    intro hUnorm; obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp
      (hUnorm.conj_mem u (Subgroup.mem_zpowers u) v⁻¹); rw [inv_inv] at ht
    have hmod_nonneg : 0 ≤ t % (p : ℤ) := Int.emod_nonneg t (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hmod_lt : t % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos t (Nat.cast_pos.mpr hp.pos)
    let k : ℕ := (t % (p : ℤ)).toNat; have hk_lt : k < p := by dsimp [k]; omega
    have hk_eq : u ^ k = v⁻¹ * u * v := by
      dsimp [k]; rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nonneg]
      have ht' := ht; rw [← zpow_mod_orderOf, hu_ord] at ht'; exact ht'
    rcases eq_or_ne k 0 with hk0 | hk0
    · rw [hk0, pow_zero] at hk_eq
      exact one_ne_zero (congrArg TauCeti.HeisenbergGroup.y (show u = 1 by
        calc u = v * (v⁻¹ * u * v) * v⁻¹ := by group
          _ = 1 := by rw [← hk_eq]; group))
    rcases eq_or_ne k 1 with hk1 | hk1
    · rw [hk1, pow_one] at hk_eq
      have hvu : v * u = u * v := by calc v * u = v * (v⁻¹ * u * v) := by rw [← hk_eq]
          _ = u * v := by group
      rw [heisV_mul_heisU p] at hvu
      have hw1 : w = 1 := mul_left_cancel (a := u * v) <| by
        calc (u * v) * w = u * v * w := rfl
          _ = u * v * 1 := by rw [hvu, mul_one]
      exact one_ne_zero (congrArg TauCeti.HeisenbergGroup.z hw1)
    have hconj_u : v⁻¹ * u * v = u * w⁻¹ := by
      have hvu := heisV_mul_heisU p
      calc v⁻¹ * u * v = v⁻¹ * (u * v * w) * w⁻¹ := by group
        _ = v⁻¹ * (v * u) * w⁻¹ := by rw [hvu]
        _ = u * w⁻¹ := by group
    have hwinv_eq : w⁻¹ = u ^ (k - 1) := mul_left_cancel (a := u) <| by
      rw [← pow_succ', show k - 1 + 1 = k by omega, hk_eq, hconj_u]
    have hcomm_uk : v⁻¹ * u ^ (k - 1) * v = u ^ (k - 1) := by
      rw [← hwinv_eq, Subgroup.mem_center_iff.mp ((Subgroup.center _).inv_mem hw_cent) v⁻¹]; group
    have hpow_eq : u ^ (k * (k - 1)) = u ^ (k - 1) := by
      rw [pow_mul, hk_eq]; nth_rw 2 [← inv_inv v]; rw [conj_pow, inv_inv]; exact hcomm_uk
    have hsq_one : u ^ ((k - 1) ^ 2) = 1 := mul_right_cancel (b := u ^ (k - 1)) <| by
      rw [← pow_add, show (k - 1) ^ 2 + (k - 1) = k * (k - 1) by
        zify [show 1 ≤ k by omega]; ring, hpow_eq, one_mul]
    have hdvd : p ∣ k - 1 := hp.dvd_of_dvd_pow (hu_ord ▸ orderOf_dvd_of_pow_eq_one hsq_one)
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hcardUW : Nat.card ↥U = Nat.card ↥W := by
    dsimp only [U, W]; rw [Nat.card_zpowers, Nat.card_zpowers, hu_ord, hw_ord]
  refine not_total_le_of_not_autRel_of_natCard_eq hcardUW ?_; rintro ⟨f, hf⟩; apply hU_not_norm
  rw [← (hf ▸ Subgroup.comap_map_eq_self_of_injective f.injective U : W.comap f.toMonoidHom = U)]
  exact hW_norm.comap f.toMonoidHom

private lemma total_le_of_isPGroup_of_isCyclic {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] [IsCyclic G] (hG : IsPGroup p G) :
    Std.Total (· ≤ · : AutCl G → AutCl G → Prop) := by
  have hp : p.Prime := Fact.out; obtain ⟨n, hcard⟩ := IsPGroup.iff_card.mp hG
  have hle_of_dvd : ∀ H K : Subgroup G, Nat.card ↥H ∣ Nat.card ↥K → AutCl.mk H ≤ AutCl.mk K := by
    intro H K hdvd
    obtain ⟨k, hk⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := ↥K); rw [← hk] at hdvd
    let L : Subgroup G := (Subgroup.zpowers (k ^ (orderOf k / Nat.card ↥H))).map K.subtype
    have hL_card : Nat.card ↥L = Nat.card ↥H := by
      rw [Nat.card_congr (Subgroup.equivMapOfInjective _ K.subtype
        K.subtype_injective).toEquiv.symm, Nat.card_zpowers,
        orderOf_pow_orderOf_div (orderOf_pos k).ne' hdvd]
    refine ⟨1, ?_⟩; change H.map (MonoidHom.id G) ≤ K
    rw [Subgroup.map_id, IsCyclic.subgroup_eq_iff_card_eq.mpr hL_card.symm]
    rintro _ ⟨w, _, rfl⟩; exact w.2
  refine ⟨fun x y ↦ Quotient.inductionOn₂ x y fun H K ↦ ?_⟩
  obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ Subgroup.card_subgroup_dvd_card H)
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ Subgroup.card_subgroup_dvd_card K)
  rcases le_or_gt a b with hab | hba
  · exact Or.inl (hle_of_dvd H K (by rw [ha, hb]; exact pow_dvd_pow p hab))
  · exact Or.inr (hle_of_dvd K H (by rw [ha, hb]; exact pow_dvd_pow p (le_of_lt hba)))

private def elemAbelianSubmodule (p : ℕ) [Fact p.Prime] {G : Type*} [CommGroup G]
    [Module (ZMod p) (Additive G)] (H : Subgroup G) : Submodule (ZMod p) (Additive G) where
  carrier := Additive.ofMul '' (H : Set G)
  add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a * b, H.mul_mem ha hb, rfl⟩
  zero_mem' := ⟨1, H.one_mem, rfl⟩; smul_mem' := by
    rintro c _ ⟨a, ha, rfl⟩; refine ⟨a ^ c.val, H.pow_mem ha c.val, ?_⟩
    rw [ofMul_pow]; conv_rhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]

private lemma total_le_of_commGroup_zmodModule (p : ℕ) [Fact p.Prime]
    {G : Type*} [CommGroup G] [Finite G] [Module (ZMod p) (Additive G)] :
    Std.Total (· ≤ · : AutCl G → AutCl G → Prop) := by
  have : Finite (Additive G) := ‹Finite G›; have hmem_iff : ∀ (H : Subgroup G) (x : Additive G),
      x ∈ elemAbelianSubmodule p H ↔ Additive.toMul x ∈ H := fun H x ↦
    ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ha, fun hx ↦ ⟨Additive.toMul x, hx, rfl⟩⟩
  have hle_of_finrank : ∀ H K : Subgroup G, Module.finrank (ZMod p) ↥(elemAbelianSubmodule p H) ≤
        Module.finrank (ZMod p) ↥(elemAbelianSubmodule p K) → AutCl.mk H ≤ AutCl.mk K := by
    intro H K hd; let MH := elemAbelianSubmodule p H; let MK := elemAbelianSubmodule p K
    set dH := Module.finrank (ZMod p) ↥MH; set dK := Module.finrank (ZMod p) ↥MK
    let eMH := LinearEquiv.ofFinrankEq ↥MH (Fin dH → ZMod p) (Module.finrank_fin_fun (ZMod p)).symm
    let eMK := LinearEquiv.ofFinrankEq (Fin dK → ZMod p) ↥MK (Module.finrank_fin_fun (ZMod p))
    let emb : (Fin dH → ZMod p) →ₗ[ZMod p] (Fin dK → ZMod p) :=
      { toFun := fun v j ↦ if h : j.1 < dH then v ⟨j.1, h⟩ else 0
        map_add' := fun u v ↦ funext fun j ↦ by
          change (if h : j.1 < dH then (u + v) ⟨j.1, h⟩ else 0) =
            (if h : j.1 < dH then u ⟨j.1, h⟩ else 0) + (if h : j.1 < dH then v ⟨j.1, h⟩ else 0)
          split_ifs <;> simp
        map_smul' := fun c v ↦ funext fun j ↦ by
          change (if h : j.1 < dH then (c • v) ⟨j.1, h⟩ else 0) =
            c • (if h : j.1 < dH then v ⟨j.1, h⟩ else 0)
          split_ifs <;> simp }
    have hemb_inj : Function.Injective emb := fun u v huv ↦ funext fun i ↦ by
      have h := congrFun huv ⟨i.1, Nat.lt_of_lt_of_le i.2 hd⟩; simpa [emb, i.2] using h
    let ι : ↥MH →ₗ[ZMod p] ↥MK := (eMK.toLinearMap.comp emb).comp eMH.toLinearMap
    let M' : Submodule (ZMod p) (Additive G) := (LinearMap.range ι).map MK.subtype
    have hM'_le : M' ≤ MK := by rintro _ ⟨y, -, rfl⟩; exact y.2
    let eMH_M' : ↥MH ≃ₗ[ZMod p] ↥M' :=
      (LinearEquiv.ofInjective ι (eMK.injective.comp (hemb_inj.comp eMH.injective))).trans
        (Submodule.equivMapOfInjective MK.subtype MK.subtype_injective (LinearMap.range ι))
    obtain ⟨CH, hCH⟩ := Submodule.exists_isCompl MH
    obtain ⟨CK', hCK'⟩ := Submodule.exists_isCompl M'
    have hfin_C : Module.finrank (ZMod p) ↥CH = Module.finrank (ZMod p) ↥CK' := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq MH CH
      have h2 := Submodule.finrank_sup_add_finrank_inf_eq M' CK'
      rw [hCH.sup_eq_top, hCH.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
      rw [hCK'.sup_eq_top, hCK'.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h2
      have hfr := eMH_M'.finrank_eq; omega
    let eLin : Additive G ≃ₗ[ZMod p] Additive G :=
      (Submodule.prodEquivOfIsCompl MH CH hCH).symm.trans
        ((eMH_M'.prodCongr (LinearEquiv.ofFinrankEq ↥CH ↥CK' hfin_C)).trans
          (Submodule.prodEquivOfIsCompl M' CK' hCK'))
    refine ⟨{ toFun := fun g ↦ Additive.toMul (eLin (Additive.ofMul g)),
              invFun := fun g ↦ Additive.toMul (eLin.symm (Additive.ofMul g)),
              left_inv := fun g ↦ by simp, right_inv := fun g ↦ by simp,
              map_mul' := fun a b ↦ by simp }, ?_⟩
    rintro _ ⟨g, hg, rfl⟩; refine (hmem_iff K _).mp ?_
    have hsymm : (MH.prodEquivOfIsCompl CH hCH).symm (Additive.ofMul g) =
        (⟨Additive.ofMul g, (hmem_iff H _).mpr hg⟩, 0) :=
      (MH.prodEquivOfIsCompl CH hCH).symm_apply_eq.mpr (add_zero _).symm
    have heq : eLin (Additive.ofMul g) =
        ((eMH_M' ⟨Additive.ofMul g, (hmem_iff H _).mpr hg⟩ : ↥M') : Additive G) := by
      simp only [eLin, LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, hsymm, map_zero]
      exact add_zero _
    rw [heq]; exact hM'_le (eMH_M' ⟨Additive.ofMul g, (hmem_iff H _).mpr hg⟩).2
  refine ⟨fun x y ↦ Quotient.inductionOn₂ x y fun H K ↦ ?_⟩
  exact (le_total (Module.finrank (ZMod p) ↥(elemAbelianSubmodule p H))
    (Module.finrank (ZMod p) ↥(elemAbelianSubmodule p K))).imp
    (hle_of_finrank H K) (hle_of_finrank K H)

private lemma total_le_of_isElemAbelian_top {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hE : (⊤ : Subgroup G).IsElemAbelian p) :
    Std.Total (· ≤ · : AutCl G → AutCl G → Prop) := by
  let instCG : CommGroup G := { ‹Group G› with
      mul_comm := fun a b ↦ Subtype.ext_iff.mp
        (@mul_comm' ↥(⊤ : Subgroup G) _ hE.1 ⟨a, trivial⟩ ⟨b, trivial⟩) }
  let instMod : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule fun x ↦ by
      rw [← ofMul_toMul x, ← ofMul_pow, hE.2 _ trivial, ofMul_one]
  exact @total_le_of_commGroup_zmodModule p _ G instCG ‹Finite G› instMod

/-- **Theorem 3.3**: For a finite group $G$, the poset $\mathrm{AutCl}(G)$ is a chain if and only
if there exists a prime $p$ such that $G$ is a cyclic $p$-group, an elementary abelian $p$-group,
or isomorphic to the quaternion group $Q_8$. -/
theorem AutCl.isLinearOrder_iff {G : Type*} [Group G] [Finite G] :
    Std.Total (· ≤ · : AutCl G → AutCl G → Prop) ↔ ∃ (p : ℕ) (_ : Fact p.Prime),
        (IsPGroup p G ∧ IsCyclic G) ∨ (⊤ : Subgroup G).IsElemAbelian p ∨
        (p = 2 ∧ Nonempty (G ≃* QuaternionGroup 2)) := by
  constructor
  · intro htot; by_cases hsub : Subsingleton G
    · exact ⟨2, ⟨Nat.prime_two⟩, Or.inl ⟨@IsPGroup.of_subsingleton 2 G _ _, inferInstance⟩⟩
    · rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨p, hp, hp_dvd⟩ := @Nat.exists_prime_and_dvd (Nat.card G) (Finite.one_lt_card.ne')
      have : Fact p.Prime := ⟨hp⟩; have hG : IsPGroup p G := by
        rw [IsPGroup.iff_card]; have hpf : (Nat.card G).primeFactors ⊆ {p} := by
          intro q hq; rw [Finset.mem_singleton]; by_contra hqp
          have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
          obtain ⟨x, hx⟩ := @exists_prime_orderOf_dvd_card' G _ _ p _ hp_dvd; obtain ⟨y, hy⟩ :=
            @exists_prime_orderOf_dvd_card' G _ _ q ⟨hq_prime⟩ (Nat.dvd_of_mem_primeFactors hq)
          have hdvd_ord : ∀ (a b : ℕ) {u v : G}, orderOf u = a → orderOf v = b →
              AutCl.mk (Subgroup.zpowers u) ≤ AutCl.mk (Subgroup.zpowers v) → a ∣ b := by
            rintro a b u v ha hb ⟨f, hf⟩
            have h1 : Nat.card ↥((Subgroup.zpowers u).map f.toMonoidHom) ∣ b := by
              have h0 := Subgroup.card_dvd_of_le hf; rwa [Nat.card_zpowers, hb] at h0
            rwa [Nat.card_congr (Subgroup.equivMapOfInjective (Subgroup.zpowers u)
              f.toMonoidHom f.injective).toEquiv.symm, Nat.card_zpowers, ha] at h1
          rcases htot.total (AutCl.mk (Subgroup.zpowers x)) (AutCl.mk (Subgroup.zpowers y)) with
            hle | hle
          · exact hqp ((hq_prime.dvd_iff_eq hp.ne_one).mp (hdvd_ord p q hx hy hle))
          · exact hqp ((hp.dvd_iff_eq hq_prime.ne_one).mp (hdvd_ord q p hy hx hle)).symm
        have hprod := Nat.prod_factorization_pow_eq_self (Nat.card_pos (α := G)).ne'
        rw [Finsupp.prod_of_support_subset _ hpf _ (fun _ _ ↦ pow_zero _),
          Finset.prod_singleton] at hprod; exact ⟨(Nat.card G).factorization p, hprod.symm⟩
      obtain ⟨n, hcard⟩ := IsPGroup.iff_card.mp hG
      obtain ⟨H, hH_le, hH_norm, hH_card⟩ := hG.exists_le_inf_center_card_eq_prime top_ne_bot
      by_cases huniq : ∃! L : Subgroup G, Nat.card ↥L = p
      · rcases (IsPGroup.existsUnique_card_iff_isCyclic_or_quaternion hG).mp huniq with
          hcyc | ⟨rfl, m, hm3, ⟨e⟩⟩
        · exact ⟨p, inferInstance, Or.inl ⟨hG, hcyc⟩⟩
        · rcases eq_or_lt_of_le hm3 with rfl | hm4
          · exact ⟨2, inferInstance, Or.inr (Or.inr ⟨rfl, ⟨e⟩⟩)⟩
          · exfalso; refine not_total_le_quaternion_of_four_le hm4 ⟨fun a b ↦ ?_⟩
            let iso := AutCl.orderIsoOfMulEquiv e
            exact (htot.total (iso.symm a) (iso.symm b)).imp
              (fun h ↦ by simpa using iso.monotone h) (fun h ↦ by simpa using iso.monotone h)
      · obtain ⟨K, hK_card, hKH⟩ : ∃ K : Subgroup G, Nat.card ↥K = p ∧ K ≠ H := by
          by_contra hall; push Not at hall; exact huniq ⟨H, hH_card, fun L hL ↦ hall L hL⟩
        have hdisj : H ⊓ K = ⊥ := by
          rcases hp.eq_one_or_self_of_dvd _ (hH_card ▸ Subgroup.card_dvd_of_le inf_le_left) with
            h1 | hp'
          · exact Subgroup.card_eq_one.mp h1
          · exfalso; exact hKH (((Subgroup.eq_of_le_of_card_ge (inf_le_left : H ⊓ K ≤ H)
              (by rw [hp', hH_card])).symm.trans (Subgroup.eq_of_le_of_card_ge
              (inf_le_right : H ⊓ K ≤ K) (by rw [hp', hK_card]))).symm)
        have hHK_card : Nat.card ↥(H ⊔ K) = p ^ 2 := by
          rw [card_sup_eq_mul_of_normal_of_disjoint hdisj, hH_card, hK_card, sq]
        have hHK_not_cyc : ¬ IsCyclic ↥(H ⊔ K) := fun hcyc ↦ by
          have hsub_eq : H.subgroupOf (H ⊔ K) = K.subgroupOf (H ⊔ K) :=
            IsCyclic.subgroup_eq_iff_card_eq.mpr <| by
              rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv,
                Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv,
                hH_card, hK_card]
          apply hKH; ext x
          exact ⟨fun hx ↦ (SetLike.ext_iff.mp hsub_eq ⟨x, Subgroup.mem_sup_right hx⟩).mpr hx,
            fun hx ↦ (SetLike.ext_iff.mp hsub_eq ⟨x, Subgroup.mem_sup_left hx⟩).mp hx⟩
        have hexp : ∀ g : G, g ^ p = 1 := by
          intro g; by_contra hgp
          obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).mp (hcard ▸ orderOf_dvd_natCard g)
          have hm2 : 2 ≤ m := by
            rcases m with _ | _ | m
            · rw [pow_zero, orderOf_eq_one_iff] at hm; rw [hm, one_pow] at hgp; contradiction
            · rw [pow_one] at hm; exact absurd (hm ▸ pow_orderOf_eq_one g) hgp
            · omega
          let g₁ : G := g ^ (p ^ (m - 2)); have hg₁_ord : orderOf g₁ = p ^ 2 := by
            dsimp [g₁]; rw [orderOf_pow, hm, Nat.gcd_eq_right (pow_dvd_pow p (by omega)),
              show p ^ m = p ^ (m - 2) * p ^ 2 by rw [← pow_add]; congr 1; omega,
              Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
          refine not_total_le_of_not_autRel_of_natCard_eq (H := Subgroup.zpowers g₁) (K := H ⊔ K)
            (by rw [Nat.card_zpowers, hg₁_ord, hHK_card]) ?_ htot
          rintro ⟨f, hf⟩; apply hHK_not_cyc
          let he : ↥(Subgroup.zpowers g₁) ≃* ↥(H ⊔ K) :=
            (f.subgroupMap (Subgroup.zpowers g₁)).trans (MulEquiv.subgroupCongr hf)
          exact isCyclic_of_surjective he.toMonoidHom he.surjective
        by_cases hcomm : IsMulCommutative G
        · exact ⟨p, inferInstance, Or.inr (Or.inl ⟨inferInstance, fun x _ ↦ hexp x⟩)⟩
        · exfalso
          obtain ⟨A, hA_mem, hA_max⟩ :=
            (Set.toFinite {L : Subgroup G | L.Normal ∧ IsMulCommutative ↥L}).exists_maximal
              ⟨⊥, inferInstance, inferInstance⟩
          have hmax : Maximal (fun L : Subgroup G ↦ L.Normal ∧ IsMulCommutative ↥L) A :=
            ⟨hA_mem, fun _ hL hAL ↦ hA_max hL hAL⟩
          have : A.Normal := hA_mem.1; have hA_comm : IsMulCommutative ↥A := hA_mem.2
          obtain ⟨a, _, hA_card⟩ :=
            (Nat.dvd_prime_pow hp).mp (hcard ▸ Subgroup.card_subgroup_dvd_card A)
          have hZ_lt : Subgroup.center G < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
            hcomm ⟨⟨fun a b ↦ (Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top a) b).symm⟩⟩
          obtain ⟨K₀, _, hZK₀, -, hK₀_card, hK₀_step⟩ :=
            hG.exists_normal_step_of_lt (M := Subgroup.center G) (N := ⊤) hZ_lt
          have hZK₀_lt : Subgroup.center G < K₀ := lt_of_le_of_ne hZK₀ fun heq ↦ by
            rw [← heq] at hK₀_card; have := Nat.card_pos (α := ↥(Subgroup.center G))
            nlinarith [hp.one_lt]
          obtain ⟨x, hxK₀, hx_notZ⟩ : ∃ x ∈ K₀, x ∉ Subgroup.center G := by
            by_contra hall; push Not at hall; exact hZK₀_lt.ne (le_antisymm hZK₀ hall)
          obtain ⟨y, hyx⟩ : ∃ y : G, y * x ≠ x * y := by
            by_contra hall; push Not at hall; exact hx_notZ (Subgroup.mem_center_iff.mpr hall)
          let w : G := y * x * y⁻¹ * x⁻¹; have hw_cent : w ∈ Subgroup.center G := by
            rw [show w = ⁅x, y⁆⁻¹ by rw [commutatorElement_inv, commutatorElement_def]]
            exact (Subgroup.center G).inv_mem
              ((Subgroup.le_upperCentralSeriesStep_iff_commutator_top_le.mp hK₀_step)
                (Subgroup.commutator_mem_commutator hxK₀ trivial))
          have hwyx : y * x = w * (x * y) := by dsimp [w]; group
          have hw1 : w ≠ 1 := fun h1 ↦ hyx (by rw [hwyx, h1, one_mul])
          have hvu : y * x = x * y * w := hwyx.trans (Subgroup.mem_center_iff.mp hw_cent _).symm
          let φN := heisLiftHomZMod p x y w (hexp x) (hexp y) (hexp w)
            (Subgroup.mem_center_iff.mp hw_cent x).symm
            (Subgroup.mem_center_iff.mp hw_cent y).symm hvu
          have hφN_inj := heisLiftHomZMod_injective p x y w (hexp x) (hexp y)
            (hexp w) (Subgroup.mem_center_iff.mp hw_cent x).symm
            (Subgroup.mem_center_iff.mp hw_cent y).symm hvu hw1
          let N : Subgroup G := φN.range; have hN_card : Nat.card ↥N = p ^ 3 := by
            change Nat.card ↥(Set.range φN) = p ^ 3
            rw [Nat.card_congr (Equiv.ofInjective φN hφN_inj).symm, TauCeti.HeisenbergGroup.card_eq,
              Nat.card_zmod]
          have hN_nc : ¬ IsMulCommutative ↥N := fun hNc ↦ by
            have hxN : x ∈ N := ⟨_, heisLiftHomZMod_heisU _ _ _ _ _ _ _ _ _ _⟩
            have hyN : y ∈ N := ⟨_, heisLiftHomZMod_heisV _ _ _ _ _ _ _ _ _ _⟩
            exact hyx (congrArg Subtype.val (@mul_comm' ↥N _ hNc ⟨y, hyN⟩ ⟨x, hxN⟩))
          have ha_le2 : a ≤ 2 := by
            by_contra ha3; obtain ⟨A₁, -, -, hA₁_le, hA₁_card⟩ :=
              hG.exists_normal_between_card_eq_pow (M := ⊥) (N := A) (k := 3)
                bot_le (by simp : Nat.card ↥(⊥ : Subgroup G) = p ^ 0) hA_card (by omega) (by omega)
            refine not_total_le_of_not_autRel_of_natCard_eq (hA₁_card.trans hN_card.symm) ?_ htot
            rintro ⟨f, hf⟩; apply hN_nc; have hA₁_comm : IsMulCommutative ↥A₁ :=
              ⟨⟨fun u v ↦ Subtype.ext (congrArg (Subtype.val : ↥A → G)
                (@mul_comm' ↥A _ hA_comm ⟨u.1, hA₁_le u.2⟩ ⟨v.1, hA₁_le v.2⟩))⟩⟩
            let he : ↥A₁ ≃* ↥N := (f.subgroupMap A₁).trans (MulEquiv.subgroupCongr hf)
            exact ⟨⟨fun u v ↦ he.symm.injective (by
              rw [map_mul, map_mul]; exact @mul_comm' ↥A₁ _ hA₁_comm (he.symm u) (he.symm v))⟩⟩
          have h2n := IsPGroup.two_mul_le_mul_succ_of_isMaximal_normal_abelian hG hmax hA_card hcard
          have h3_le_n : 3 ≤ n := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hN_card ▸ hcard ▸
              (by rw [← Subgroup.card_top (G := G)]; exact Subgroup.card_le_of_le (le_top : N ≤ ⊤)))
          have hn3 : n = 3 := by nlinarith
          have hφN_bij : Function.Bijective φN :=
            (Nat.bijective_iff_injective_and_card φN).mpr ⟨hφN_inj, by
              rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod, hcard, hn3]⟩
          let e : G ≃* TauCeti.HeisenbergGroup (ZMod p) :=
            (MulEquiv.ofBijective φN hφN_bij).symm
          refine not_total_le_heisenberg_zmod (p := p) ⟨fun u v ↦ ?_⟩
          let iso := AutCl.orderIsoOfMulEquiv e
          exact (htot.total (iso.symm u) (iso.symm v)).imp
            (fun h ↦ by simpa using iso.monotone h) (fun h ↦ by simpa using iso.monotone h)
  · rintro ⟨p, hp, ⟨hG, hcyc⟩ | hE | ⟨rfl, ⟨e⟩⟩⟩
    · exact total_le_of_isPGroup_of_isCyclic hG
    · exact total_le_of_isElemAbelian_top hE
    · refine ⟨fun x y ↦ ?_⟩
      let iso := (AutCl.orderIsoOfMulEquiv e).trans AutCl.quaternionEightOrderIsoFinFour
      exact (le_total (iso x) (iso y)).imp (iso.map_rel_iff.mp) (iso.map_rel_iff.mp)

/-- For a finite group $G$, $\mathrm{AutCl}(G)$ admits a `LinearOrder` extending
`AutCl.instPartialOrder` if and only if $G$ is a cyclic $p$-group, an elementary abelian
$p$-group, or isomorphic to $Q_8$. -/
theorem AutCl.nonempty_linearOrder_iff {G : Type*} [Group G] [Finite G] :
    (∃ L : LinearOrder (AutCl G), L.toPartialOrder = AutCl.instPartialOrder) ↔
      ∃ (p : ℕ) (_ : Fact p.Prime),
        (IsPGroup p G ∧ IsCyclic G) ∨ (⊤ : Subgroup G).IsElemAbelian p ∨
        (p = 2 ∧ Nonempty (G ≃* QuaternionGroup 2)) := by
  constructor
  · rintro ⟨L, hL⟩
    exact AutCl.isLinearOrder_iff.mp ⟨fun a b ↦ by
      have h : @LE.le (AutCl G) L.toPartialOrder.toLE a b ∨
          @LE.le (AutCl G) L.toPartialOrder.toLE b a := L.le_total a b
      rwa [hL] at h⟩
  · intro h
    exact ⟨AutCl.linearOrderOfTotal (AutCl.isLinearOrder_iff.mpr h), rfl⟩

end ChainCharacterization

/-! ### 2. Unconditional Non-Degenerate Witnesses -/

/-- Unconditional non-degenerate witnesses covering all three chain families ($\mathbb{Z}_4$,
$\mathbb{Z}_2 \times \mathbb{Z}_2$, and $Q_8$) and the non-chain $p$-group
$\mathrm{Heis}(\mathbb{Z}_3)$. -/
theorem witness_chainCharacterization :
    Std.Total (· ≤ · : AutCl (Multiplicative (ZMod 4)) →
      AutCl (Multiplicative (ZMod 4)) → Prop) ∧
    Std.Total (· ≤ · : AutCl (Multiplicative (ZMod 2 × ZMod 2)) →
      AutCl (Multiplicative (ZMod 2 × ZMod 2)) → Prop) ∧
    Std.Total (· ≤ · : AutCl (QuaternionGroup 2) → AutCl (QuaternionGroup 2) → Prop) ∧
    ¬ Std.Total (· ≤ · : AutCl (TauCeti.HeisenbergGroup (ZMod 3)) →
      AutCl (TauCeti.HeisenbergGroup (ZMod 3)) → Prop) := by
  refine ⟨AutCl.isLinearOrder_iff.mpr ⟨2, ⟨Nat.prime_two⟩, Or.inl ⟨?_, inferInstance⟩⟩,
    AutCl.isLinearOrder_iff.mpr ⟨2, ⟨Nat.prime_two⟩, Or.inr (Or.inl ?_)⟩,
    AutCl.isLinearOrder_iff.mpr ⟨2, ⟨Nat.prime_two⟩, Or.inr (Or.inr ⟨rfl, ⟨MulEquiv.refl _⟩⟩)⟩,
    not_total_le_heisenberg_zmod (p := 3)⟩
  · exact IsPGroup.of_card (n := 2) (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]; decide)
  · exact Subgroup.isElemAbelian_top_multiplicative 2 (ZMod 2 × ZMod 2)

end Papers.arxiv_2511_00433
