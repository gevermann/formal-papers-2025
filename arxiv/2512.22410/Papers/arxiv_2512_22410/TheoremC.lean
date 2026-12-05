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

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2512_22410.PGroupLemmas
public import Papers.arxiv_2512_22410.TheoremAB

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian

/-!
# Theorem C: Connected Components of $\Gamma_{p,1}(G)$ for Finite $p$-Groups

This module formalizes Theorem C and the Section 5 remark on the reverse direction of Question 2
from Hangyang Meng and Yuting Yang, *Connectivity of $p$-subgroup posets with irreducible
characters* (`arXiv:2512.22410`), together with concrete witnesses for the connected and
disconnected regimes, under standard Lean axioms.

## Main declarations

* `orderPowSubgroupInf`, `orderSqSubgroupInf`, `orderPowSubgroupInf_def`,
  `mem_orderPowSubgroupInf_iff`, `orderPowSubgroupInf_le`, `orderPowSubgroupInf_normal`,
  `orderPowSubgroupInf_le_of_le_card`: the intersection $I$ of all $p$-subgroups of order $p^k$
  (and $p^2$ in particular) and its basic normality and containment properties.
* `card_piZero_gamma_pe_ge_prime_of_inf_ne_bot`, `disconnected_gamma_pe_of_inf_ne_bot`:
  if the intersection of all subgroups of order $p^{e+1}$ in a finite $p$-group $G$ of order at
  least $p^{e+1}$ is nontrivial, then $|\pi_0 \Gamma_{p,e}(G)| \ge p$ and $\Gamma_{p,e}(G)$ is
  disconnected.
* `theoremC_card_piZero_eq_card_inf`, `theoremC_disconnected_iff`: Theorem C, showing that for a
  finite $p$-group $G$ with $|G| \ge p^2$, $|\pi_0 \Gamma_{p,1}(G)| = |I|$ and $\Gamma_{p,1}(G)$
  is disconnected if and only if $I \neq 1$.
* `theoremC_witness_dihedralGroup_four`, `theoremC_witness_elemAbelian_two_three`: concrete
  non-vacuity witnesses on $D_8$ (disconnected, $|I| = 2$) and $C_2^3$ (connected, $I = 1$).

## Source correspondence

* Section 1 & Section 4, Theorem C: `orderPowSubgroupInf`, `orderSqSubgroupInf`,
  `theoremC_card_piZero_eq_card_inf`, `theoremC_disconnected_iff`.
* Section 5, remark following Question 2:
  `card_piZero_gamma_pe_ge_prime_of_inf_ne_bot`, `disconnected_gamma_pe_of_inf_ne_bot`.

## Implementation notes

* In the proof of Theorem C (case $I = 1$, subcase $H \cap K \neq 1$ for all
  $K \in \mathscr{X}$), we use the semidirect-product inflation of $\varphi_{H_1}$ along
  $K_2 \trianglelefteq K_2 H_1$, which restricts to $1_{K_2}$ on $K_2$ and to
  $1_{H_2} \times \varphi_{H_1}$ on $H = H_2 \times H_1$, establishing $(H, \varphi) \sim (H, 1_H)$
  in $\Gamma_{p,1}(G)$ and yielding connectivity of $\Gamma_{p,1}(G)$ via Lemma 4.
* For the Section 5 remark following Question 2, the surjective monotone map
  $\Gamma_{p,e}(G) \to \Gamma_p(Z)$ yields the lower bound $|\pi_0 \Gamma_{p,e}(G)| \ge p$.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_22410

/-! ### 1. Intersection of `p`-Subgroups of Fixed Prime-Power Order -/

section OrderPowSubgroupInf

/-- Intersection of all `p`-subgroups of `G` of cardinality `p ^ k`. -/
def orderPowSubgroupInf (G : Type*) [Group G] (p k : ℕ) : Subgroup G :=
  ⨅ (H : Subgroup G) (_ : IsPGroup p H ∧ Nat.card ↥H = p ^ k), H

/-- Intersection of all `p`-subgroups of `G` of cardinality `p ^ 2`. -/
abbrev orderSqSubgroupInf (G : Type*) [Group G] (p : ℕ) : Subgroup G :=
  orderPowSubgroupInf G p 2

theorem orderPowSubgroupInf_def (G : Type*) [Group G] (p k : ℕ) :
    orderPowSubgroupInf G p k =
      ⨅ (H : Subgroup G) (_ : IsPGroup p H ∧ Nat.card ↥H = p ^ k), H := by
  rfl

@[simp]
theorem mem_orderPowSubgroupInf_iff {G : Type*} [Group G] {p k : ℕ} {x : G} :
    x ∈ orderPowSubgroupInf G p k ↔
      ∀ H : Subgroup G, IsPGroup p H → Nat.card ↥H = p ^ k → x ∈ H := by
  simp only [orderPowSubgroupInf, Subgroup.mem_iInf]
  exact ⟨fun h H hp hc => h H ⟨hp, hc⟩, fun h H ⟨hp, hc⟩ => h H hp hc⟩

/-- The intersection of all `p`-subgroups of order `p ^ k` is contained in each such subgroup. -/
theorem orderPowSubgroupInf_le {G : Type*} [Group G] {p k : ℕ} {H : Subgroup G}
    (hHp : IsPGroup p H) (hHcard : Nat.card ↥H = p ^ k) :
    orderPowSubgroupInf G p k ≤ H :=
  fun _ hx => (mem_orderPowSubgroupInf_iff.mp hx) H hHp hHcard

/-- The intersection of all `p`-subgroups of order `p ^ k` is normal in `G`. -/
theorem orderPowSubgroupInf_normal (G : Type*) [Group G] (p k : ℕ) :
    (orderPowSubgroupInf G p k).Normal := by
  constructor
  intro x hx g
  rw [mem_orderPowSubgroupInf_iff] at hx ⊢
  intro H hHp hHcard
  have hmem : x ∈ conjSubgroup H g :=
    hx (conjSubgroup H g) (isPGroup_conjSubgroup hHp g) (by rw [natCard_conjSubgroup, hHcard])
  exact mem_conjSubgroup.mp hmem

/-- In a finite `p`-group `G`, every subgroup `H` of cardinality at least `p ^ k` contains
`orderPowSubgroupInf G p k`. -/
theorem orderPowSubgroupInf_le_of_le_card {G : Type*} [Group G] [Finite G] {p k : ℕ}
    [hp : Fact p.Prime] (hG : IsPGroup p G) {H : Subgroup G} (hH : p ^ k ≤ Nat.card ↥H) :
    orderPowSubgroupInf G p k ≤ H := by
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hG.to_subgroup H)
  have hkm : k ≤ m := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (hm ▸ hH)
  obtain ⟨K, -, hKcard⟩ := pGroup_exists_normal_subgroup_card_eq_pow hm hkm
  let K' : Subgroup G := K.map H.subtype
  have hK'card : Nat.card ↥K' = p ^ k := by
    rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective H), hKcard]
  have hK'le : K' ≤ H := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  exact (orderPowSubgroupInf_le (hG.to_subgroup K') hK'card).trans hK'le

end OrderPowSubgroupInf

/-! ### 2. Private Group-Theoretic Utilities -/

section Helpers

private theorem subgroup_eq_top_of_natCard_eq {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (hcard : Nat.card ↥H = Nat.card G) : H = ⊤ :=
  Subgroup.index_eq_one.mp (Nat.eq_of_mul_eq_mul_right Nat.card_pos
    (by have := H.index_mul_card; rw [hcard] at this; exact this.trans (one_mul _).symm))

private theorem subgroup_eq_bot_of_natCard_eq_one {G : Type*} [Group G]
    {H : Subgroup G} (hcard : Nat.card ↥H = 1) : H = ⊥ := by
  obtain ⟨hsub, _⟩ := Nat.card_eq_one_iff_unique.mp hcard
  ext x; simp only [Subgroup.mem_bot]
  exact ⟨fun hx => congrArg Subtype.val (hsub.elim ⟨x, hx⟩ 1), fun hx => hx ▸ H.one_mem⟩

private theorem natCard_subgroupOf {G : Type*} [Group G] {H K : Subgroup G} (hle : H ≤ K) :
    Nat.card ↥(H.subgroupOf K) = Nat.card ↥H :=
  Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv

private theorem natCard_dvd_of_le {G : Type*} [Group G] {H K : Subgroup G}
    (hle : H ≤ K) : Nat.card ↥H ∣ Nat.card ↥K :=
  natCard_subgroupOf hle ▸ Subgroup.card_subgroup_dvd_card (H.subgroupOf K)

private theorem subgroup_eq_of_le_of_natCard_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hcard : Nat.card ↥H = Nat.card ↥K) : H = K := by
  have htop : H.subgroupOf K = ⊤ :=
    subgroup_eq_top_of_natCard_eq ((natCard_subgroupOf hle).trans hcard)
  exact le_antisymm hle fun x hx => (htop.symm ▸ trivial : (⟨x, hx⟩ : K) ∈ H.subgroupOf K)

private theorem subgroup_eq_bot_or_self_of_prime_card {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] {H K : Subgroup G} (hK : Nat.card ↥K = p) (hle : H ≤ K) :
    H = ⊥ ∨ H = K := by
  rcases (Nat.dvd_prime hp.out).mp (hK ▸ natCard_dvd_of_le hle) with h1 | hp'
  · exact Or.inl (subgroup_eq_bot_of_natCard_eq_one h1)
  · exact Or.inr (subgroup_eq_of_le_of_natCard_eq hle (hp'.trans hK.symm))

private theorem natCard_sup_mul_natCard_inf {G : Type*} [Group G]
    {H K : Subgroup G} [H.Normal] :
    Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) = Nat.card ↥H * Nat.card ↥K := by
  calc Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K)
      = (H.relIndex (H ⊔ K) * Nat.card ↥H) * Nat.card ↥(H ⊓ K) := by
          rw [← Subgroup.relIndex_mul_card H (H ⊔ K), inf_eq_left.mpr le_sup_left]
    _ = (H.relIndex K * Nat.card ↥(H ⊓ K)) * Nat.card ↥H := by
          rw [Subgroup.relIndex_sup_left]; ring
    _ = Nat.card ↥K * Nat.card ↥H := by rw [Subgroup.relIndex_mul_card]
    _ = Nat.card ↥H * Nat.card ↥K := mul_comm _ _

private theorem isCoatom_of_natCard_eq_prime_pow {G : Type*} [Group G] [Finite G]
    {p k : ℕ} [hp : Fact p.Prime] (hG : Nat.card G = p ^ (k + 1))
    {K : Subgroup G} (hK : Nat.card ↥K = p ^ k) : IsCoatom K := by
  refine ⟨fun htop => ?_, fun L hKL => ?_⟩
  · have h1 : p ^ k = p ^ (k + 1) := by
      rw [← hK, ← hG, htop, Nat.card_congr Subgroup.topEquiv.toEquiv]
    exact (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self k)).ne h1
  · have hlt : Nat.card ↥K < Nat.card ↥L := Nat.lt_of_le_of_ne (Subgroup.card_le_of_le hKL.le)
      (fun h => hKL.ne (subgroup_eq_of_le_of_natCard_eq hKL.le h))
    obtain ⟨m, hmle, hm⟩ :=
      (Nat.dvd_prime_pow hp.out).mp (hG ▸ Subgroup.card_subgroup_dvd_card L)
    rw [hK, hm] at hlt
    have hkm : k < m := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hlt
    exact subgroup_eq_top_of_natCard_eq (by rw [hm, show m = k + 1 by omega, hG])

private def coordHyperplane (p : ℕ) (i : Fin 3) : Subgroup (Multiplicative (Fin 3 → ZMod p)) where
  carrier := {v | Multiplicative.toAdd v i = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change Multiplicative.toAdd a i + Multiplicative.toAdd b i = 0; rw [ha, hb, add_zero]
  inv_mem' {a} ha := by
    change -(Multiplicative.toAdd a i) = 0; rw [ha, neg_zero]

private theorem natCard_coordHyperplane (p : ℕ) [hp : Fact p.Prime] (i : Fin 3) :
    Nat.card ↥(coordHyperplane p i) = p ^ 2 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let ev : Multiplicative (Fin 3 → ZMod p) →* Multiplicative (ZMod p) :=
    { toFun := fun v => Multiplicative.ofAdd (Multiplicative.toAdd v i)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hsurj : Function.Surjective ev := fun c =>
    ⟨Multiplicative.ofAdd (fun _ => Multiplicative.toAdd c), rfl⟩
  have hker : ev.ker = coordHyperplane p i := by
    ext v
    exact ⟨fun h => congrArg Multiplicative.toAdd h, fun h => congrArg Multiplicative.ofAdd h⟩
  have hmul := Subgroup.card_ker_mul_card_of_surjective hsurj
  rw [hker, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    Nat.card_fun, Nat.card_zmod, Nat.card_fin] at hmul
  exact Nat.eq_of_mul_eq_mul_right hp.out.pos (hmul.trans (by ring))

private theorem orderSqSubgroupInf_elemAbelian_three (p : ℕ) [hp : Fact p.Prime] :
    orderSqSubgroupInf (Multiplicative (Fin 3 → ZMod p)) p = ⊥ := by
  ext v; simp only [Subgroup.mem_bot, mem_orderPowSubgroupInf_iff]
  refine ⟨fun hv => Multiplicative.toAdd.injective (funext fun i => ?_),
    fun hv => hv ▸ fun H _ _ => H.one_mem⟩
  have hcard := natCard_coordHyperplane p i
  exact hv (coordHyperplane p i) (IsPGroup.of_card hcard) hcard

end Helpers

/-! ### 3. Disconnectedness from Nontrivial Prime-Power Intersection -/

section CentralLowerBound

private theorem s_p_eq_top_of_card_eq_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] {Z : Subgroup G} (hZcard : Nat.card ↥Z = p) (u : S_p Z p) : u.1 = ⊤ := by
  have hge : p ≤ Nat.card ↥u.1 := by
    simpa using Nat.le_of_dvd Nat.card_pos ((prime_pow_lt_card_iff_dvd u.2.1).mp u.2.2)
  have hle : Nat.card ↥u.1 ≤ Nat.card ↥Z :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card u.1)
  exact subgroup_eq_top_of_natCard_eq (by omega)

private theorem card_piZero_gamma_p_of_card_eq_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] {Z : Subgroup G} (hZcard : Nat.card ↥Z = p)
    (hZcomm : IsMulCommutative ↥Z) :
    Nat.card (PosetPiZero (Gamma_p Z p)) = p := by
  have hsub_top := s_p_eq_top_of_card_eq_prime hZcard
  have hdisc : ∀ a b : Gamma_p Z p, a ≤ b → a = b := fun a b hab => by
    have hsub : a.subgroup = b.subgroup :=
      Subtype.ext ((hsub_top a.subgroup).trans (hsub_top b.subgroup).symm)
    rcases a with ⟨Ha, φ⟩; rcases b with ⟨Hb, ψ⟩; dsimp only at hsub; subst hsub
    rcases hab with ⟨hle, hne⟩
    have hres : restrictIrredChar hle ψ = irredCharToClassFun ψ := by
      ext x; rw [restrictIrredChar_apply, irredCharToClassFun_apply]
    classical
    rw [hres, charInnerProd_irred_eq_ite] at hne
    by_cases h : φ = ψ
    · subst h; rfl
    · simp [h] at hne
  let topZ : S_p Z p := ⟨⊤, IsPGroup.iff_card.mpr
    ⟨1, by rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hZcard, pow_one]⟩, by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hZcard, pow_zero]; exact hp.out.one_lt⟩
  let eqv : Gamma_p Z p ≃ TauCeti.irreducibleCharacters ℂ (⊤ : Subgroup Z) :=
    { toFun := fun x => transportIrredChar (MulEquiv.subgroupCongr (hsub_top x.subgroup)) x.char
      invFun := fun φ => ⟨topZ, φ⟩
      left_inv := fun x => Gamma_pe.ext (Subtype.ext (hsub_top x.subgroup).symm) fun a b hab => by
        rw [transportIrredChar_apply]; exact congrArg x.char.1 (Subtype.ext hab)
      right_inv := fun φ => Subtype.ext (by ext a; rw [transportIrredChar_apply]; rfl) }
  have : IsMulCommutative ↥(⊤ : Subgroup Z) :=
    ⟨⟨fun a b => Subtype.ext (hZcomm.is_comm.comm a.1 b.1)⟩⟩
  rw [card_posetPiZero_of_discrete hdisc, Nat.card_congr eqv,
    card_irreducibleCharacters_of_isMulCommutative (⊤ : Subgroup Z),
    Nat.card_congr Subgroup.topEquiv.toEquiv, hZcard]

/-- In a finite `p`-group `G` with `|G| ≥ p ^ (e + 1)`, if the intersection of all `p`-subgroups of
order `p ^ (e + 1)` is nontrivial, then `Γ_{p,e}(G)` has at least `p` connected components. -/
theorem card_piZero_gamma_pe_ge_prime_of_inf_ne_bot {G : Type*} [Group G] [Finite G]
    {p e : ℕ} [hp : Fact p.Prime] (hG : IsPGroup p G) (hcard : p ^ (e + 1) ≤ Nat.card G)
    (hI : orderPowSubgroupInf G p (e + 1) ≠ ⊥) :
    p ≤ Nat.card (PosetPiZero (Gamma_pe G p e)) := by
  have _ := orderPowSubgroupInf_normal G p (e + 1)
  obtain ⟨Z, hZle_inf, -, hZcard⟩ := hG.exists_le_inf_center_card_eq_prime hI
  have hZI : Z ≤ orderPowSubgroupInf G p (e + 1) := hZle_inf.trans inf_le_left
  have hZcent : Z ≤ Subgroup.center G := hZle_inf.trans inf_le_right
  have hZcomm : ∀ z ∈ Z, ∀ g : G, Commute z g := fun z hz g =>
    (Subgroup.mem_center_iff.mp (hZcent hz) g).symm
  have hZmulComm : IsMulCommutative ↥Z := ⟨⟨fun a b => Subtype.ext (hZcomm a.1 a.2 b.1).eq⟩⟩
  have hZle : ∀ H : S_pe G p e, Z ≤ H.1 := fun H =>
    hZI.trans (orderPowSubgroupInf_le_of_le_card hG
      (Nat.le_of_dvd Nat.card_pos ((prime_pow_lt_card_iff_dvd H.2.1).mp H.2.2)))
  let topZ : S_p Z p := ⟨⊤, IsPGroup.iff_card.mpr
    ⟨1, by rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hZcard, pow_one]⟩, by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hZcard, pow_zero]; exact hp.out.one_lt⟩
  let topG : S_pe G p e := ⟨⊤, hG.to_subgroup ⊤, by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv]
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self e)) hcard⟩
  let α : Gamma_pe G p e → Gamma_p Z p := fun x =>
    ⟨topZ, transportIrredChar Subgroup.topEquiv.symm
      (centralConstituent (hZle x.subgroup) (fun z hz k _ => hZcomm z hz k) x.char)⟩
  have hα_mono : Monotone α := fun x y ⟨hle, hne⟩ => by
    have hcc := centralConstituent_restrict_eq (hZle x.subgroup) hle
      (fun z hz k _ => hZcomm z hz k) hne
    have heq : α x = α y := Gamma_pe.ext rfl fun a b hab => by
      have hab' : a = b := Subtype.ext hab; subst hab'; dsimp only [α]
      rw [transportIrredChar_apply, transportIrredChar_apply, hcc]
    rw [heq]
  have hα_surj : Function.Surjective α := fun y => by
    have hy_top : y.subgroup.1 = ⊤ := s_p_eq_top_of_card_eq_prime hZcard y.subgroup
    let θ := transportIrredChar ((MulEquiv.subgroupCongr hy_top).trans Subgroup.topEquiv) y.char
    obtain ⟨χ, hχθ⟩ := exists_le_irredChar (le_top : Z ≤ ⊤) θ
    refine ⟨⟨topG, χ⟩, Gamma_pe.ext (Subtype.ext hy_top.symm) fun a b hab => ?_⟩
    dsimp only [α]
    rw [transportIrredChar_apply,
      ← (centralConstituent_eq_iff le_top (fun z hz k _ => hZcomm z hz k) χ θ).mpr hχθ]
    dsimp only [θ]; rw [transportIrredChar_apply]
    exact congrArg y.char.1 (Subtype.ext hab)
  calc p = Nat.card (PosetPiZero (Gamma_p Z p)) :=
        (card_piZero_gamma_p_of_card_eq_prime hZcard hZmulComm).symm
    _ ≤ Nat.card (PosetPiZero (Gamma_pe G p e)) := piZero_card_le_of_surjective hα_mono hα_surj

/-- In a finite `p`-group `G` with `|G| ≥ p ^ (e + 1)`, if the intersection of all `p`-subgroups of
order `p ^ (e + 1)` is nontrivial, then `Γ_{p,e}(G)` is disconnected. -/
theorem disconnected_gamma_pe_of_inf_ne_bot {G : Type*} [Group G] [Finite G]
    {p e : ℕ} [hp : Fact p.Prime] (hG : IsPGroup p G) (hcard : p ^ (e + 1) ≤ Nat.card G)
    (hI : orderPowSubgroupInf G p (e + 1) ≠ ⊥) :
    PosetDisconnected (Gamma_pe G p e) := by
  rw [posetDisconnected_def]
  exact lt_of_lt_of_le hp.out.one_lt (card_piZero_gamma_pe_ge_prime_of_inf_ne_bot hG hcard hI)

end CentralLowerBound

/-! ### 4. Proof of Theorem C -/

section TheoremC

private theorem natCard_inf_eq_prime_of_ne_bot_of_not_le {G : Type*} [Group G] [Finite G]
    {p : ℕ} [hp : Fact p.Prime] {H K : Subgroup G} (hHcard : Nat.card ↥H = p ^ 2)
    (hne_bot : H ⊓ K ≠ ⊥) (hnot_le : ¬ H ≤ K) :
    Nat.card ↥(H ⊓ K) = p := by
  obtain ⟨a, hale, ha⟩ := (Nat.dvd_prime_pow hp.out).mp (hHcard ▸ natCard_dvd_of_le inf_le_left)
  have ha0 : a ≠ 0 := fun h0 =>
    hne_bot (subgroup_eq_bot_of_natCard_eq_one (by rw [ha, h0, pow_zero]))
  have ha2 : a ≠ 2 := fun h2 => by
    have heq : H ⊓ K = H := subgroup_eq_of_le_of_natCard_eq inf_le_left (by rw [ha, h2, hHcard])
    exact hnot_le (inf_eq_left.mp heq)
  rw [ha, show a = 1 by omega, pow_one]

private theorem theoremC_case2b_connect {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (hG : IsPGroup p G) {H Z K₁ K₂ : Subgroup G}
    (hHnorm : H.Normal) (hHcard : Nat.card ↥H = p ^ 2)
    (hZH : Z ≤ H) (hZcent : Z ≤ Subgroup.center G) (hZcard : Nat.card ↥Z = p)
    (hK₁card : Nat.card ↥K₁ = p ^ 2) (hK₂card : Nat.card ↥K₂ = p ^ 2)
    (hH₁card : Nat.card ↥(H ⊓ K₁) = p) (hH₂card : Nat.card ↥(H ⊓ K₂) = p)
    (hdisj : (H ⊓ K₁) ⊓ (H ⊓ K₂) = ⊥) (hZdisj : Z ⊓ (H ⊓ K₁) = ⊥) :
    PosetConnected (Gamma_pe G p 1) := by
  have _ := hHnorm
  let H₁ : Subgroup G := H ⊓ K₁
  let H₂ : Subgroup G := H ⊓ K₂
  have hH₁H : H₁ ≤ H := inf_le_left
  have hH₂H : H₂ ≤ H := inf_le_left
  have hH₁K₁ : H₁ ≤ K₁ := inf_le_right
  have hH₂K₂ : H₂ ≤ K₂ := inf_le_right
  have hHab : IsMulCommutative ↥H := IsPGroup.isMulCommutative_of_card_eq_prime_sq hHcard
  have hK₁ab : IsMulCommutative ↥K₁ := IsPGroup.isMulCommutative_of_card_eq_prime_sq hK₁card
  have hH₂H₁_disj : H₂ ⊓ H₁ = ⊥ := by rw [inf_comm]; exact hdisj
  have hH₂H₁_comm : ∀ a ∈ H₂, ∀ b ∈ H₁, Commute a b := fun a ha b hb =>
    congrArg Subtype.val (hHab.is_comm.comm ⟨a, hH₂H ha⟩ ⟨b, hH₁H hb⟩)
  have hH₂H₁_sup : H₂ ⊔ H₁ = H := subgroup_eq_of_le_of_natCard_eq (sup_le hH₂H hH₁H) (by
    rw [← Nat.card_congr (internalProdMulEquiv hH₂H₁_disj hH₂H₁_comm).toEquiv,
      Nat.card_prod, hH₂card, hH₁card, hHcard, sq])
  have hZH₁_comm : ∀ z ∈ Z, ∀ a ∈ H₁, Commute z a := fun z hz a _ =>
    (Subgroup.mem_center_iff.mp (hZcent hz) a).symm
  have hZH₁_sup : Z ⊔ H₁ = H := subgroup_eq_of_le_of_natCard_eq (sup_le hZH hH₁H) (by
    rw [← Nat.card_congr (internalProdMulEquiv hZdisj hZH₁_comm).toEquiv,
      Nat.card_prod, hZcard, hH₁card, hHcard, sq])
  have hK₂H₁_eq : K₂ ⊔ H₁ = H ⊔ K₂ := le_antisymm
    (sup_le le_sup_right (le_sup_of_le_left hH₁H))
    (sup_le (hH₂H₁_sup ▸ sup_le (le_sup_of_le_left hH₂K₂) le_sup_right) le_sup_left)
  have hT₁card : Nat.card ↥(K₂ ⊔ H₁) = p ^ 3 := by
    have hmul : Nat.card ↥(H ⊔ K₂) * Nat.card ↥(H ⊓ K₂) = Nat.card ↥H * Nat.card ↥K₂ :=
      natCard_sup_mul_natCard_inf
    rw [← hK₂H₁_eq, hH₂card, hHcard, hK₂card] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos (hmul.trans (by ring))
  have hK₂H₁_disj : K₂ ⊓ H₁ = ⊥ := le_bot_iff.mp <| by
    rw [← hH₂H₁_disj]
    exact fun x ⟨hxK₂, hxH₁⟩ => ⟨⟨hH₁H hxH₁, hxK₂⟩, hxH₁⟩
  have hK₂_norm : ∀ h₁ ∈ H₁, ∀ k₂ ∈ K₂, h₁ * k₂ * h₁⁻¹ ∈ K₂ := by
    let T₁ : Subgroup G := K₂ ⊔ H₁
    have hK₂T₁ : K₂ ≤ T₁ := le_sup_left
    have hH₁T₁ : H₁ ≤ T₁ := le_sup_right
    let K₂' : Subgroup T₁ := K₂.subgroupOf T₁
    have hK₂'card : Nat.card ↥K₂' = p ^ 2 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK₂T₁).toEquiv, hK₂card]
    have hT₁p : IsPGroup p T₁ := IsPGroup.of_card hT₁card
    have _ : Group.IsNilpotent T₁ := hT₁p.isNilpotent
    have hK₂'norm : K₂'.Normal :=
      (hT₁p.normal_and_index_eq_prime_of_isCoatom
        (isCoatom_of_natCard_eq_prime_pow hT₁card hK₂'card)).1
    intro h₁ hh₁ k₂ hk₂
    exact hK₂'norm.conj_mem ⟨k₂, hK₂T₁ hk₂⟩ hk₂ ⟨h₁, hH₁T₁ hh₁⟩
  have hH_le_T₁ : H ≤ K₂ ⊔ H₁ := hK₂H₁_eq.symm ▸ le_sup_left
  have hZK₁_disj : Z ⊓ K₁ = ⊥ := le_bot_iff.mp <| by
    rw [← hZdisj]
    exact fun x ⟨hxZ, hxK₁⟩ => ⟨hxZ, ⟨hZH hxZ, hxK₁⟩⟩
  have hZK₁_comm : ∀ z ∈ Z, ∀ k₁ ∈ K₁, Commute z k₁ := fun z hz k₁ _ =>
    (Subgroup.mem_center_iff.mp (hZcent hz) k₁).symm
  have hH_le_T₂ : H ≤ Z ⊔ K₁ := hZH₁_sup ▸ sup_le le_sup_left (le_sup_of_le_right hH₁K₁)
  have hT₂card : Nat.card ↥(Z ⊔ K₁) = p ^ 3 := by
    rw [← Nat.card_congr (internalProdMulEquiv hZK₁_disj hZK₁_comm).toEquiv,
      Nat.card_prod, hZcard, hK₁card]; ring
  have hp2_lt : p ^ 1 < p ^ 2 := Nat.pow_lt_pow_right hp.out.one_lt (by decide)
  have hp3_lt : p ^ 1 < p ^ 3 := Nat.pow_lt_pow_right hp.out.one_lt (by decide)
  let H_s : S_pe G p 1 := ⟨H, hG.to_subgroup H, hHcard.symm ▸ hp2_lt⟩
  let K₁_s : S_pe G p 1 := ⟨K₁, hG.to_subgroup K₁, hK₁card.symm ▸ hp2_lt⟩
  let K₂_s : S_pe G p 1 := ⟨K₂, hG.to_subgroup K₂, hK₂card.symm ▸ hp2_lt⟩
  let T₁_s : S_pe G p 1 := ⟨K₂ ⊔ H₁, hG.to_subgroup _, hT₁card.symm ▸ hp3_lt⟩
  let T₂_s : S_pe G p 1 := ⟨Z ⊔ K₁, hG.to_subgroup _, hT₂card.symm ▸ hp3_lt⟩
  have hH_conn : ∀ φ : TauCeti.irreducibleCharacters ℂ H,
      posetCompRel (Gamma_pe G p 1) ⟨H_s, trivialIrredChar H⟩ ⟨H_s, φ⟩ := fun φ => by
    let φ₁ : TauCeti.irreducibleCharacters ℂ H₁ := restrictLinearIrredChar hH₁H φ
    let χ : TauCeti.irreducibleCharacters ℂ H :=
      transportIrredChar (MulEquiv.subgroupCongr hH₂H₁_sup)
        (internalProdIrredChar hH₂H₁_disj hH₂H₁_comm (trivialIrredChar H₂) φ₁)
    have hχ_mul : ∀ (h₂ : H₂) (h₁ : H₁),
        χ.1 ⟨h₂.1 * h₁.1, H.mul_mem (hH₂H h₂.2) (hH₁H h₁.2)⟩ = φ₁.1 h₁ := fun h₂ h₁ => by
      dsimp only [χ]; rw [transportIrredChar_apply]
      have harg : (MulEquiv.subgroupCongr hH₂H₁_sup).symm
          ⟨h₂.1 * h₁.1, H.mul_mem (hH₂H h₂.2) (hH₁H h₁.2)⟩ =
          ⟨h₂.1 * h₁.1, Subgroup.mul_mem_sup h₂.2 h₁.2⟩ := Subtype.ext rfl
      rw [harg, internalProdIrredChar_apply_mul, trivialIrredChar_apply, one_mul]
    let φ₁Bar : TauCeti.irreducibleCharacters ℂ ↥(K₂ ⊔ H₁) :=
      semidirectSubgroupLiftIrredChar hK₂H₁_disj hK₂_norm φ₁
    have hle1 : (⟨H_s, trivialIrredChar H⟩ : Gamma_pe G p 1) ≤
        ⟨T₁_s, trivialIrredChar (K₂ ⊔ H₁)⟩ :=
      ⟨hH_le_T₁, (charInnerProd_restrict_eq_iff_of_eq_smul hH_le_T₁ one_ne_zero
        (by ext h; simp) _).mpr rfl⟩
    have hle2 : (⟨K₂_s, trivialIrredChar K₂⟩ : Gamma_pe G p 1) ≤
        ⟨T₁_s, trivialIrredChar (K₂ ⊔ H₁)⟩ :=
      ⟨le_sup_left, (charInnerProd_restrict_eq_iff_of_eq_smul le_sup_left one_ne_zero
        (by ext k; simp) _).mpr rfl⟩
    have hle3 : (⟨K₂_s, trivialIrredChar K₂⟩ : Gamma_pe G p 1) ≤ ⟨T₁_s, φ₁Bar⟩ :=
      ⟨le_sup_left, semidirectSubgroupLiftIrredChar_restrict_left hK₂H₁_disj hK₂_norm φ₁⟩
    have hle4 : (⟨H_s, χ⟩ : Gamma_pe G p 1) ≤ ⟨T₁_s, φ₁Bar⟩ := by
      refine ⟨hH_le_T₁, (charInnerProd_restrict_eq_iff_of_eq_smul hH_le_T₁ one_ne_zero ?_ χ).mpr
        rfl⟩
      ext h
      let eH := (internalProdMulEquiv hH₂H₁_disj hH₂H₁_comm).trans
        (MulEquiv.subgroupCongr hH₂H₁_sup)
      obtain ⟨⟨h₂, h₁⟩, hh⟩ := eH.surjective h
      have hEq : h = ⟨h₂.1 * h₁.1, H.mul_mem (hH₂H h₂.2) (hH₁H h₁.2)⟩ := Subtype.ext <| by
        rw [← hh]
        exact internalProdMulEquiv_apply hH₂H₁_disj hH₂H₁_comm h₂ h₁
      rw [hEq, restrictIrredChar_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, one_mul,
        irredCharToClassFun_apply, hχ_mul h₂ h₁]
      let k₂ : K₂ := ⟨h₂.1, hH₂K₂ h₂.2⟩
      have harg : (⟨h₂.1 * h₁.1, hH_le_T₁ (H.mul_mem (hH₂H h₂.2) (hH₁H h₁.2))⟩ : ↥(K₂ ⊔ H₁)) =
          ⟨k₂.1 * h₁.1, Subgroup.mul_mem_sup k₂.2 h₁.2⟩ := Subtype.ext rfl
      rw [harg, semidirectSubgroupLiftIrredChar_apply_mul]
    have hchain1 : posetCompRel (Gamma_pe G p 1) ⟨H_s, trivialIrredChar H⟩ ⟨H_s, χ⟩ :=
      posetCompRel_trans (posetCompRel_of_le hle1)
        (posetCompRel_trans (posetCompRel_symm (posetCompRel_of_le hle2))
          (posetCompRel_trans (posetCompRel_of_le hle3)
            (posetCompRel_symm (posetCompRel_of_le hle4))))
    obtain ⟨ψ, hψ⟩ := exists_le_irredChar hH₁K₁ φ₁
    have hψ_res : ∀ h₁ : H₁, ψ.1 ⟨h₁.1, hH₁K₁ h₁.2⟩ = φ₁.1 h₁ := fun h₁ => by
      have heq := (charInnerProd_restrictLinearIrredChar_ne_zero_iff hH₁K₁ φ₁ ψ).mp hψ
      rw [← restrictLinearIrredChar_apply hH₁K₁ ψ h₁, ← heq]
    have hconnect_K₁ : ∀ μ : TauCeti.irreducibleCharacters ℂ H,
        (∀ h₁ : H₁, μ.1 ⟨h₁.1, hH₁H h₁.2⟩ = φ₁.1 h₁) →
        posetCompRel (Gamma_pe G p 1) ⟨H_s, μ⟩ ⟨K₁_s, ψ⟩ := fun μ hμ => by
      let η : TauCeti.irreducibleCharacters ℂ ↥(Z ⊔ K₁) :=
        internalProdIrredChar hZK₁_disj hZK₁_comm (restrictLinearIrredChar hZH μ) ψ
      have hle_H : (⟨H_s, μ⟩ : Gamma_pe G p 1) ≤ ⟨T₂_s, η⟩ := by
        refine ⟨hH_le_T₂, (charInnerProd_restrict_eq_iff_of_eq_smul hH_le_T₂ one_ne_zero ?_ μ).mpr
          rfl⟩
        ext h
        let eH := (internalProdMulEquiv hZdisj hZH₁_comm).trans (MulEquiv.subgroupCongr hZH₁_sup)
        obtain ⟨⟨z, h₁⟩, hh⟩ := eH.surjective h
        have hEq : h = ⟨z.1, hZH z.2⟩ * ⟨h₁.1, hH₁H h₁.2⟩ := Subtype.ext <| by
          rw [← hh]
          exact internalProdMulEquiv_apply hZdisj hZH₁_comm z h₁
        rw [hEq, restrictIrredChar_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, one_mul,
          irredCharToClassFun_apply, irredChar_mul_of_isMulCommutative μ]
        let k₁ : K₁ := ⟨h₁.1, hH₁K₁ h₁.2⟩
        have harg : (⟨(⟨z.1, hZH z.2⟩ * ⟨h₁.1, hH₁H h₁.2⟩ : H).1,
            hH_le_T₂ (⟨z.1, hZH z.2⟩ * ⟨h₁.1, hH₁H h₁.2⟩ : H).2⟩ : ↥(Z ⊔ K₁)) =
            ⟨z.1 * k₁.1, Subgroup.mul_mem_sup z.2 k₁.2⟩ := Subtype.ext rfl
        rw [harg, internalProdIrredChar_apply_mul, restrictLinearIrredChar_apply,
          hψ_res h₁, hμ h₁]
      have hle_K₁ : (⟨K₁_s, ψ⟩ : Gamma_pe G p 1) ≤ ⟨T₂_s, η⟩ :=
        ⟨le_sup_right, charInnerProd_internalProdIrredChar_right_ne_zero hZK₁_disj hZK₁_comm _ ψ⟩
      exact posetCompRel_trans (posetCompRel_of_le hle_H)
        (posetCompRel_symm (posetCompRel_of_le hle_K₁))
    have hχ_on_H₁ : ∀ h₁ : H₁, χ.1 ⟨h₁.1, hH₁H h₁.2⟩ = φ₁.1 h₁ := fun h₁ => by
      have h1 : (⟨h₁.1, hH₁H h₁.2⟩ : H) =
          ⟨(1 : H₂).1 * h₁.1, H.mul_mem (hH₂H (1 : H₂).2) (hH₁H h₁.2)⟩ :=
        Subtype.ext (one_mul h₁.1).symm
      rw [h1, hχ_mul 1 h₁]
    have hchain2 : posetCompRel (Gamma_pe G p 1) ⟨H_s, χ⟩ ⟨H_s, φ⟩ :=
      posetCompRel_trans (hconnect_K₁ χ hχ_on_H₁)
        (posetCompRel_symm (hconnect_K₁ φ fun h₁ => (restrictLinearIrredChar_apply hH₁H φ h₁).symm))
    exact posetCompRel_trans hchain1 hchain2
  have hall : ∀ x : Gamma_pe G p 1,
      posetCompRel (Gamma_pe G p 1) x ⟨H_s, trivialIrredChar H⟩ := fun x => by
    obtain ⟨_, φ, hq⟩ := gamma_pe_piZero_eq_range_of_subgroup hG (le_of_eq hHcard.symm) ⟦x⟧
    exact posetCompRel_trans (posetCompRel_iff_quotient_eq.mpr hq) (posetCompRel_symm (hH_conn φ))
  rw [posetConnected_iff]
  exact ⟨⟨⟨H_s, trivialIrredChar H⟩⟩, fun x y =>
    posetCompRel_trans (hall x) (posetCompRel_symm (hall y))⟩

private theorem theoremC_case2 {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (hG : IsPGroup p G) {H : Subgroup G}
    (hHnorm : H.Normal) (hHcard : Nat.card ↥H = p ^ 2)
    (hIbot : orderSqSubgroupInf G p = ⊥) :
    PosetConnected (Gamma_pe G p 1) := by
  have _ := hHnorm
  have hHne : H ≠ ⊥ := fun hbot => by
    have h1 : p ^ 2 = 1 := by rw [← hHcard, hbot]; exact Nat.card_unique
    exact (one_lt_pow₀ hp.out.one_lt (by decide : 2 ≠ 0)).ne' h1
  obtain ⟨Z, hZle, -, hZcard⟩ := hG.exists_le_inf_center_card_eq_prime hHne
  have hZH : Z ≤ H := hZle.trans inf_le_left
  have hZcent : Z ≤ Subgroup.center G := hZle.trans inf_le_right
  by_cases hex : ∃ K : Subgroup G, Nat.card ↥K = p ^ 2 ∧ H ⊓ K = ⊥
  · obtain ⟨K, hKcard, hHK_disj⟩ := hex
    let S : Subgroup G := H ⊔ K
    let H' : Subgroup S := H.subgroupOf S
    let K' : Subgroup S := K.subgroupOf S
    have hH'norm : H'.Normal := ⟨fun x hx g => hHnorm.conj_mem x.1 hx g.1⟩
    have _ := hH'norm
    have hH'card : Nat.card ↥H' = p ^ 2 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : H ≤ S)).toEquiv, hHcard]
    have hK'card : Nat.card ↥K' = p ^ 2 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : K ≤ S)).toEquiv, hKcard]
    have hScard : Nat.card ↥S = p ^ 2 * p ^ 2 := by
      have hmul : Nat.card ↥S * Nat.card ↥(H ⊓ K) = Nat.card ↥H * Nat.card ↥K :=
        natCard_sup_mul_natCard_inf
      have hbot1 : Nat.card ↥(H ⊓ K) = 1 := by rw [hHK_disj]; exact Nat.card_unique
      rw [hbot1, mul_one, hHcard, hKcard] at hmul
      exact hmul
    have hHK_comp : H'.IsComplement' K' := by
      rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
      let _ := Fintype.ofFinite (↥H' × ↥K')
      let _ := Fintype.ofFinite ↥S
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
      · rintro ⟨⟨⟨h₁, _⟩, hh₁⟩, ⟨⟨k₁, _⟩, hk₁⟩⟩ ⟨⟨⟨h₂, _⟩, hh₂⟩, ⟨⟨k₂, _⟩, hk₂⟩⟩ hmul
        have hval : h₁ * k₁ = h₂ * k₂ := congrArg Subtype.val hmul
        have heq : h₂⁻¹ * h₁ = k₂ * k₁⁻¹ := by
          calc h₂⁻¹ * h₁ = h₂⁻¹ * (h₁ * k₁) * k₁⁻¹ := by group
            _ = h₂⁻¹ * (h₂ * k₂) * k₁⁻¹ := by rw [hval]
            _ = k₂ * k₁⁻¹ := by group
        have hmem : h₂⁻¹ * h₁ ∈ H ⊓ K :=
          ⟨H.mul_mem (H.inv_mem hh₂) hh₁, heq ▸ K.mul_mem hk₂ (K.inv_mem hk₁)⟩
        rw [hHK_disj, Subgroup.mem_bot] at hmem
        exact Prod.ext (Subtype.ext (Subtype.ext (inv_mul_eq_one.mp hmem).symm))
          (Subtype.ext (Subtype.ext (mul_inv_eq_one.mp (heq.symm.trans hmem)).symm))
      · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod,
          hH'card, hK'card, hScard]
    have hSconn : PosetConnected (Gamma_pe S p 1) :=
      posetConnected_gamma_p1_of_semidirect_prime_sq hHK_comp hH'card hK'card
    have hSle : p ^ 2 ≤ Nat.card ↥S := by
      rw [hScard]; exact Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos 2)
    exact posetConnected_gamma_pe_of_subgroup_connected hG hSle hSconn
  · push Not at hex
    have hnot_le_I : ¬ H ≤ orderSqSubgroupInf G p := fun hle =>
      hHne (le_bot_iff.mp (hIbot ▸ hle))
    have hex1 : ∃ K₁ : Subgroup G, Nat.card ↥K₁ = p ^ 2 ∧ ¬ H ≤ K₁ := by
      by_contra hall
      push Not at hall
      exact hnot_le_I fun x hx => mem_orderPowSubgroupInf_iff.mpr fun K _ hK => hall K hK hx
    obtain ⟨K₁, hK₁card, hnot_le₁⟩ := hex1
    let H₁ : Subgroup G := H ⊓ K₁
    have hH₁card : Nat.card ↥H₁ = p :=
      natCard_inf_eq_prime_of_ne_bot_of_not_le hHcard (hex K₁ hK₁card) hnot_le₁
    have hH₁ne : H₁ ≠ ⊥ := fun hbot =>
      hp.out.ne_one (by rw [← hH₁card, hbot]; exact Nat.card_unique)
    have hex2 : ∃ K₂ : Subgroup G, Nat.card ↥K₂ = p ^ 2 ∧ ¬ H₁ ≤ K₂ := by
      by_contra hall
      push Not at hall
      have hle : H₁ ≤ orderSqSubgroupInf G p := fun x hx =>
        mem_orderPowSubgroupInf_iff.mpr fun K _ hK => hall K hK hx
      exact hH₁ne (le_bot_iff.mp (hIbot ▸ hle))
    obtain ⟨K₂, hK₂card, hnot_le₂⟩ := hex2
    have hnot_H_K₂ : ¬ H ≤ K₂ := fun hle => hnot_le₂ (inf_le_left.trans hle)
    let H₂ : Subgroup G := H ⊓ K₂
    have hH₂card : Nat.card ↥H₂ = p :=
      natCard_inf_eq_prime_of_ne_bot_of_not_le hHcard (hex K₂ hK₂card) hnot_H_K₂
    have hH₁H₂_disj : H₁ ⊓ H₂ = ⊥ := by
      rcases subgroup_eq_bot_or_self_of_prime_card hH₁card inf_le_left with hbot | hself
      · exact hbot
      · exact (hnot_le₂ ((inf_eq_left.mp hself).trans inf_le_right)).elim
    rcases subgroup_eq_bot_or_self_of_prime_card hZcard (inf_le_left : Z ⊓ H₁ ≤ Z) with
      hZ1 | hZ1_self
    · exact theoremC_case2b_connect hG hHnorm hHcard hZH hZcent hZcard hK₁card hK₂card
        hH₁card hH₂card hH₁H₂_disj hZ1
    · have hZ2 : Z ⊓ H₂ = ⊥ := by
        rcases subgroup_eq_bot_or_self_of_prime_card hZcard (inf_le_left : Z ⊓ H₂ ≤ Z) with
          hbot | hZ2_self
        · exact hbot
        · exfalso
          have hZbot : Z ≤ ⊥ := hH₁H₂_disj ▸ le_inf (inf_eq_left.mp hZ1_self)
            (inf_eq_left.mp hZ2_self)
          exact hp.out.ne_one (by rw [← hZcard, le_bot_iff.mp hZbot]; exact Nat.card_unique)
      exact theoremC_case2b_connect hG hHnorm hHcard hZH hZcent hZcard hK₂card hK₁card
        hH₂card hH₁card (by rw [inf_comm]; exact hH₁H₂_disj) hZ2

private theorem theoremC_case3 {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (hG : IsPGroup p G) (hcard : p ^ 2 ≤ Nat.card G)
    {H : Subgroup G} (hHnorm : H.Normal) (hHcard : Nat.card ↥H = p ^ 2)
    (hIcard : Nat.card ↥(orderSqSubgroupInf G p) = p) :
    Nat.card (PosetPiZero (Gamma_pe G p 1)) = p := by
  have _ := hHnorm
  let I : Subgroup G := orderSqSubgroupInf G p
  have hIne : I ≠ ⊥ := fun hbot => by
    have h1 : Nat.card ↥I = 1 := by rw [hbot]; exact Nat.card_unique
    exact hp.out.ne_one (hIcard.symm.trans h1)
  have hlb : p ≤ Nat.card (PosetPiZero (Gamma_pe G p 1)) :=
    card_piZero_gamma_pe_ge_prime_of_inf_ne_bot (e := 1) hG hcard hIne
  have hnot_H_I : ¬ H ≤ I := fun hle => by
    have hle_card := Subgroup.card_le_of_le hle
    rw [hHcard, show Nat.card ↥I = p from hIcard] at hle_card
    have hlt : p < p ^ 2 := by simpa using Nat.pow_lt_pow_right hp.out.one_lt (by decide : 1 < 2)
    omega
  have hexK : ∃ K : Subgroup G, Nat.card ↥K = p ^ 2 ∧ ¬ H ≤ K := by
    by_contra hall
    push Not at hall
    exact hnot_H_I fun x hx => mem_orderPowSubgroupInf_iff.mpr fun K _ hK => hall K hK hx
  obtain ⟨K, hKcard, hnot_HK⟩ := hexK
  have hIH : I ≤ H := orderPowSubgroupInf_le (hG.to_subgroup H) hHcard
  have hIK : I ≤ K := orderPowSubgroupInf_le (hG.to_subgroup K) hKcard
  have hI_inf : I ≤ H ⊓ K := le_inf hIH hIK
  have hHK_ne : H ⊓ K ≠ ⊥ := fun hbot => hIne (le_bot_iff.mp (hbot ▸ hI_inf))
  have hHK_card : Nat.card ↥(H ⊓ K) = p :=
    natCard_inf_eq_prime_of_ne_bot_of_not_le hHcard hHK_ne hnot_HK
  have hHK_eq_I : H ⊓ K = I :=
    (subgroup_eq_of_le_of_natCard_eq hI_inf (hIcard.trans hHK_card.symm)).symm
  let T : Subgroup G := H ⊔ K
  have hTcard : Nat.card ↥T = p ^ 3 := by
    have hmul : Nat.card ↥T * Nat.card ↥(H ⊓ K) = Nat.card ↥H * Nat.card ↥K :=
      natCard_sup_mul_natCard_inf
    rw [hHK_card, hHcard, hKcard] at hmul
    exact Nat.eq_of_mul_eq_mul_right hp.out.pos (hmul.trans (by ring))
  let H' : Subgroup T := H.subgroupOf T
  let K' : Subgroup T := K.subgroupOf T
  let I' : Subgroup T := I.subgroupOf T
  have hH'card : Nat.card ↥H' = p ^ 2 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : H ≤ T)).toEquiv, hHcard]
  have hK'card : Nat.card ↥K' = p ^ 2 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : K ≤ T)).toEquiv, hKcard]
  have hIT : I ≤ T := hIH.trans le_sup_left
  have hI'card : Nat.card ↥I' = p := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hIT).toEquiv, hIcard]
  have hfrat_le : frattini T ≤ I' := by
    have h1 : frattini T ≤ H' :=
      frattini_le_coatom (isCoatom_of_natCard_eq_prime_pow hTcard hH'card)
    have h2 : frattini T ≤ K' :=
      frattini_le_coatom (isCoatom_of_natCard_eq_prime_pow hTcard hK'card)
    intro x hx
    change x.1 ∈ I
    rw [← hHK_eq_I]
    exact ⟨h1 hx, h2 hx⟩
  have hfrat_ne_bot : frattini T ≠ ⊥ := fun hbot => by
    have hTp : IsPGroup p T := IsPGroup.of_card hTcard
    have hrank : Group.rank T = 3 := Nat.pow_right_injective hp.out.one_lt <| by
      dsimp only
      rw [← hTp.index_frattini_eq_pow_rank, hbot, Subgroup.index_bot, hTcard]
    obtain ⟨eQ⟩ := hTp.nonempty_quotient_frattini_mulEquiv
    have eG : T ≃* T ⧸ frattini T :=
      QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hbot.symm)
    have eR : Multiplicative (Fin (Group.rank T) → ZMod p) ≃* Multiplicative (Fin 3 → ZMod p) :=
      { toFun := fun f => Multiplicative.ofAdd (fun i =>
          Multiplicative.toAdd f (Fin.cast hrank.symm i))
        invFun := fun g => Multiplicative.ofAdd (fun i =>
          Multiplicative.toAdd g (Fin.cast hrank i))
        left_inv := fun _ => by ext; rfl
        right_inv := fun _ => by ext; rfl
        map_mul' := fun _ _ => by ext; rfl }
    let eT : T ≃* Multiplicative (Fin 3 → ZMod p) := (eG.trans eQ).trans eR
    have hIbot : I = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro x hxI
      have heT1 : eT ⟨x, hIT hxI⟩ = 1 := by
        apply Multiplicative.toAdd.injective
        ext i
        let emb : Multiplicative (Fin 3 → ZMod p) →* G := T.subtype.comp eT.symm.toMonoidHom
        have hemb_inj : Function.Injective emb :=
          (Subgroup.subtype_injective T).comp eT.symm.injective
        let V : Subgroup G := (coordHyperplane p i).map emb
        have hVcard : Nat.card ↥V = p ^ 2 := by
          rw [Subgroup.card_map_of_injective hemb_inj, natCard_coordHyperplane p i]
        have hxV : x ∈ V := orderPowSubgroupInf_le (hG.to_subgroup V) hVcard hxI
        rcases hxV with ⟨v, hv, hvx⟩
        have hveq : v = eT ⟨x, hIT hxI⟩ := by
          apply eT.symm.injective
          apply Subtype.ext
          simpa [emb] using hvx
        exact hveq ▸ hv
      exact congrArg Subtype.val (eT.injective (heT1.trans (map_one eT).symm))
    exact hIne hIbot
  have hfrat_eq : frattini T = I' :=
    (subgroup_eq_bot_or_self_of_prime_card hI'card hfrat_le).resolve_left hfrat_ne_bot
  have hfrat_card : Nat.card ↥(frattini T) = p := hfrat_eq ▸ hI'card
  have hTpi : Nat.card (PosetPiZero (Gamma_pe T p 1)) = p :=
    card_piZero_gamma_p1_of_card_frattini_eq_prime hTcard hfrat_card
  have hub : Nat.card (PosetPiZero (Gamma_pe G p 1)) ≤ p :=
    calc Nat.card (PosetPiZero (Gamma_pe G p 1))
        ≤ Nat.card (PosetPiZero (Gamma_pe T p 1)) :=
          card_piZero_gamma_pe_le_of_subgroup hG
            (by rw [hTcard]; exact Nat.pow_le_pow_right hp.out.pos (by decide))
      _ = p := hTpi
  exact le_antisymm hub hlb

/-- For a finite `p`-group `G` with `|G| ≥ p ^ 2`, the number of connected components of
`Γ_{p,1}(G)` equals the cardinality of the intersection of all `p`-subgroups of order `p ^ 2`. -/
theorem theoremC_card_piZero_eq_card_inf {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (hG : IsPGroup p G) (hcard : p ^ 2 ≤ Nat.card G) :
    Nat.card (PosetPiZero (Gamma_pe G p 1)) = Nat.card ↥(orderSqSubgroupInf G p) := by
  obtain ⟨n, hGn⟩ := IsPGroup.iff_card.mp hG
  have hn2 : 2 ≤ n := (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (hGn ▸ hcard)
  obtain ⟨H, hHnorm, hHcard⟩ := pGroup_exists_normal_subgroup_card_eq_pow hGn hn2
  have hIH : orderSqSubgroupInf G p ≤ H := orderPowSubgroupInf_le (hG.to_subgroup H) hHcard
  obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow hp.out).mp (hHcard ▸ natCard_dvd_of_le hIH)
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · rw [pow_zero] at hk
    have hIbot : orderSqSubgroupInf G p = ⊥ := subgroup_eq_bot_of_natCard_eq_one hk
    rw [hk]
    exact (posetConnected_def _).mp (theoremC_case2 hG hHnorm hHcard hIbot)
  · rw [pow_one] at hk
    rw [hk]
    exact theoremC_case3 hG hcard hHnorm hHcard hk
  · have huniq : ∃! K : Subgroup G, Nat.card ↥K = p ^ 2 :=
      ⟨orderSqSubgroupInf G p, hk, fun K hKcard =>
        (subgroup_eq_of_le_of_natCard_eq
          (orderPowSubgroupInf_le (hG.to_subgroup K) hKcard) (hk.trans hKcard.symm)).symm⟩
    rw [hk]
    exact card_piZero_gamma_p1_of_isCyclic_or_prod hG hcard
      (pGroup_isCyclic_or_mulEquiv_prod_of_unique_card_prime_sq hGn huniq)

/-- For a finite `p`-group `G` with `|G| ≥ p ^ 2`, `Γ_{p,1}(G)` is disconnected if and only if the
intersection of all `p`-subgroups of order `p ^ 2` is nontrivial. -/
theorem theoremC_disconnected_iff {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hG : IsPGroup p G) (hcard : p ^ 2 ≤ Nat.card G) :
    PosetDisconnected (Gamma_pe G p 1) ↔ orderSqSubgroupInf G p ≠ ⊥ := by
  rw [posetDisconnected_def, theoremC_card_piZero_eq_card_inf hG hcard]
  constructor
  · intro hlt hbot
    rw [hbot] at hlt
    have h1 : Nat.card ↥(⊥ : Subgroup G) = 1 := Nat.card_unique
    omega
  · intro hne
    rw [Finite.one_lt_card_iff_nontrivial]
    have hex : ∃ x ∈ orderSqSubgroupInf G p, x ≠ 1 := by
      by_contra hall
      push Not at hall
      exact hne (Subgroup.eq_bot_iff_forall _ |>.mpr hall)
    obtain ⟨x, hx, hx1⟩ := hex
    exact ⟨⟨⟨x, hx⟩, 1, fun h => hx1 (congrArg Subtype.val h)⟩⟩

end TheoremC

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete disconnected witness on `DihedralGroup 4`: the intersection of subgroups of order `4`
has order `2`, and `Γ_{2,1}(D_8)` has `2` connected components. -/
theorem theoremC_witness_dihedralGroup_four :
    Nat.card ↥(orderSqSubgroupInf (DihedralGroup 4) 2) = 2 ∧
    Nat.card (PosetPiZero (Gamma_pe (DihedralGroup 4) 2 1)) = 2 ∧
    PosetDisconnected (Gamma_pe (DihedralGroup 4) 2 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hG : IsPGroup 2 (DihedralGroup 4) := IsPGroup.isPGroup_two_dihedralGroup_four
  have _ : Group.IsNilpotent (DihedralGroup 4) := hG.isNilpotent
  have hcard8 : Nat.card (DihedralGroup 4) = 2 ^ 3 := by
    rw [DihedralGroup.nat_card]; norm_num
  have hfrat_le : frattini (DihedralGroup 4) ≤ orderSqSubgroupInf (DihedralGroup 4) 2 := by
    intro x hx
    rw [mem_orderPowSubgroupInf_iff]
    intro H _ hHcard
    exact frattini_le_coatom (isCoatom_of_natCard_eq_prime_pow hcard8 hHcard) hx
  have hcoatom_nontriv : Nontrivial {M : Subgroup (DihedralGroup 4) | IsCoatom M} := by
    rw [← Finite.one_lt_card_iff_nontrivial, natCard_isCoatom_dihedralGroup_four]
    decide
  obtain ⟨⟨M₁, hM₁⟩, ⟨M₂, hM₂⟩, hne⟩ := hcoatom_nontriv
  have hMcard : ∀ M : Subgroup (DihedralGroup 4), IsCoatom M → Nat.card ↥M = 2 ^ 2 := fun M hM => by
    have hmul := M.index_mul_card
    rw [(hG.normal_and_index_eq_prime_of_isCoatom hM).2, hcard8] at hmul
    omega
  have hI_le₁ : orderSqSubgroupInf (DihedralGroup 4) 2 ≤ M₁ :=
    orderPowSubgroupInf_le (hG.to_subgroup M₁) (hMcard M₁ hM₁)
  have hI_le₂ : orderSqSubgroupInf (DihedralGroup 4) 2 ≤ M₂ :=
    orderPowSubgroupInf_le (hG.to_subgroup M₂) (hMcard M₂ hM₂)
  have hI_ne₁ : orderSqSubgroupInf (DihedralGroup 4) 2 ≠ M₁ := fun heq => by
    have hle : M₁ ≤ M₂ := heq ▸ hI_le₂
    exact hne (Subtype.ext (subgroup_eq_of_le_of_natCard_eq hle
      ((hMcard M₁ hM₁).trans (hMcard M₂ hM₂).symm)))
  have hIcard : Nat.card ↥(orderSqSubgroupInf (DihedralGroup 4) 2) = 2 := by
    have hge : 2 ≤ Nat.card ↥(orderSqSubgroupInf (DihedralGroup 4) 2) :=
      calc 2 = Nat.card ↥(frattini (DihedralGroup 4)) := natCard_frattini_dihedralGroup_four.symm
        _ ≤ Nat.card ↥(orderSqSubgroupInf (DihedralGroup 4) 2) := Subgroup.card_le_of_le hfrat_le
    obtain ⟨k, hkle, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      ((hMcard M₁ hM₁) ▸ natCard_dvd_of_le hI_le₁)
    have hk_ne2 : k ≠ 2 := fun h2 =>
      hI_ne₁ (subgroup_eq_of_le_of_natCard_eq hI_le₁ (by rw [hk, h2, hMcard M₁ hM₁]))
    have hk_ne0 : k ≠ 0 := fun h0 => by rw [hk, h0, pow_zero] at hge; omega
    rw [hk, show k = 1 by omega, pow_one]
  have hcard4 : 2 ^ 2 ≤ Nat.card (DihedralGroup 4) := by rw [hcard8]; norm_num
  have hpi : Nat.card (PosetPiZero (Gamma_pe (DihedralGroup 4) 2 1)) = 2 := by
    rw [theoremC_card_piZero_eq_card_inf hG hcard4, hIcard]
  have hdisc : PosetDisconnected (Gamma_pe (DihedralGroup 4) 2 1) := by
    rw [theoremC_disconnected_iff hG hcard4]
    intro hbot
    have h1 : Nat.card ↥(orderSqSubgroupInf (DihedralGroup 4) 2) = 1 := by
      rw [hbot]; exact Nat.card_unique
    omega
  exact ⟨hIcard, hpi, hdisc⟩

/-- Concrete connected witness on `C_2^3`: the intersection of subgroups of order `4` is trivial,
and `Γ_{2,1}(C_2^3)` is connected. -/
theorem theoremC_witness_elemAbelian_two_three :
    orderSqSubgroupInf (Multiplicative (Fin 3 → ZMod 2)) 2 = ⊥ ∧
    PosetConnected (Gamma_pe (Multiplicative (Fin 3 → ZMod 2)) 2 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbot : orderSqSubgroupInf (Multiplicative (Fin 3 → ZMod 2)) 2 = ⊥ :=
    orderSqSubgroupInf_elemAbelian_three 2
  have hcard8 : Nat.card (Multiplicative (Fin 3 → ZMod 2)) = 2 ^ 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hG : IsPGroup 2 (Multiplicative (Fin 3 → ZMod 2)) := IsPGroup.of_card hcard8
  have hconn : PosetConnected (Gamma_pe (Multiplicative (Fin 3 → ZMod 2)) 2 1) := by
    rw [posetConnected_def, theoremC_card_piZero_eq_card_inf hG (by rw [hcard8]; norm_num), hbot]
    exact Nat.card_unique
  exact ⟨hbot, hconn⟩

end Witnesses

end Papers.arxiv_2512_22410
