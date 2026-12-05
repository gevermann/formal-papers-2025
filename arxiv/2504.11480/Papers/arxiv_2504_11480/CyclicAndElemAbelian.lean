module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Lucchini, "Finite groups with
   regular subgroup graph", arXiv:2504.11480, https://arxiv.org/abs/2504.11480. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Galois.FrattiniExtension
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2504_11480.SubgroupGraph

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.SpecificGroups.CyclicSubgroupLattice
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Cyclic Squarefree Groups, Elementary Abelian Counting, and Witnesses

This module proves the reverse direction of Lucchini's characterization of finite groups with
regular subgroup graph (cyclic groups of squarefree order), develops minimal/maximal subgroup
counting for elementary abelian `p`-groups and finite abelian groups whose Sylow subgroups are
elementary abelian, and establishes concrete positive and negative regularity witnesses.

## Main declarations

- `Papers.arxiv_2504_11480.delta₁_eq_primeFactors_card_of_isCyclic_of_squarefree`,
  `Papers.arxiv_2504_11480.delta₂_eq_sdiff_primeFactors_card_of_isCyclic_of_squarefree`,
  `Papers.arxiv_2504_11480.delta_eq_primeFactors_card_of_isCyclic_of_squarefree`,
  `Papers.arxiv_2504_11480.isRegularSubgroupGraph_of_isCyclic_of_squarefree`,
  `Papers.arxiv_2504_11480.isRegularOfDegree_subgroupGraph_of_isCyclic_of_squarefree`:
  regularity of $\Gamma(G)$ for finite cyclic groups of squarefree order.
- `Papers.arxiv_2504_11480.mul_alphaP_add_one_eq_natCard_of_isElementaryAbelian`,
  `Papers.arxiv_2504_11480.alpha_eq_alphaP_of_isElementaryAbelian`,
  `Papers.arxiv_2504_11480.delta₁_top_eq_alpha_of_isElementaryAbelian`,
  `Papers.arxiv_2504_11480.isElementaryAbelianPGroup_subgroup`,
  `Papers.arxiv_2504_11480.delta₁_top_eq_alpha_of_isMulCommutative_of_sylow_isElemAbelian`:
  counting minimal and maximal subgroups in elementary abelian $p$-groups and finite abelian
  groups with elementary abelian Sylow subgroups.
- `Papers.arxiv_2504_11480.isRegularSubgroupGraph_punit`,
  `Papers.arxiv_2504_11480.isRegularSubgroupGraph_zmod_six`,
  `Papers.arxiv_2504_11480.not_isRegularSubgroupGraph_zmod_four`,
  `Papers.arxiv_2504_11480.not_isRegularSubgroupGraph_zmod_two_prod`,
  `Papers.arxiv_2504_11480.not_isRegularSubgroupGraph_perm_fin_three`:
  positive and negative concrete regularity witnesses.

## Source correspondence

`main.tex` (`arXiv:2504.11480`):
- `main.tex:143`: sufficiency of cyclic squarefree order for regularity of $\Gamma(G)$.
- `main.tex:179`: equality of numbers of maximal and minimal subgroups for a direct product of
  elementary abelian $p$-groups (used in Claim 3, Claim 4, and Claim 6).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11480

open Subgroup

/-! ### 1. Reverse Direction: Finite Cyclic Groups of Squarefree Order -/

section CyclicSquarefree

private lemma isCyclic_covBy_iff_le_and_prime_div {G : Type*} [Group G] [IsCyclic G] [Finite G]
    {K H : Subgroup G} :
    K ⋖ H ↔ K ≤ H ∧ (Nat.card H / Nat.card K).Prime := by
  constructor
  · intro hKH
    have hle : K ≤ H := hKH.le
    have hdvd : Nat.card K ∣ Nat.card H := Subgroup.card_dvd_of_le hle
    have hKpos : 0 < Nat.card K := Nat.card_pos
    have hHpos : 0 < Nat.card H := Nat.card_pos
    have hne : Nat.card K ≠ Nat.card H := fun heq ↦
      hKH.ne (Subgroup.eq_of_le_of_card_ge hle heq.ge)
    let m := Nat.card H / Nat.card K
    have hKm : Nat.card K * m = Nat.card H := Nat.mul_div_cancel' hdvd
    have hm1 : 1 < m := by
      rcases Nat.lt_trichotomy m 1 with hm0 | hm1 | hm1
      · have : m = 0 := Nat.lt_one_iff.mp hm0
        rw [this, mul_zero] at hKm
        exact absurd hKm.symm hHpos.ne'
      · rw [hm1, mul_one] at hKm
        exact absurd hKm hne
      · exact hm1
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm1.ne'
    have hpm : p ∣ m := Nat.minFac_dvd m
    let d := Nat.card K * (m / p)
    have hdp : d * p = Nat.card H := by
      dsimp [d]
      rw [mul_assoc, Nat.div_mul_cancel hpm, hKm]
    have hdH : d ∣ Nat.card H := ⟨p, hdp.symm⟩
    have hdG : d ∣ Nat.card G := hdH.trans H.card_subgroup_dvd_card
    let L := IsCyclic.subgroupOfDvdNatCard hdG
    have hKL : K ≤ L := by
      rw [IsCyclic.subgroup_le_iff_natCard_dvd, IsCyclic.natCard_subgroupOfDvdNatCard]
      exact ⟨m / p, rfl⟩
    have hLH : L ≤ H := by
      rw [IsCyclic.subgroup_le_iff_natCard_dvd, IsCyclic.natCard_subgroupOfDvdNatCard]
      exact hdH
    refine ⟨hle, ?_⟩
    rcases (covBy_iff_lt_and_eq_or_eq.mp hKH).2 L hKL hLH with hLK | hLH
    · have hmp1 : m / p = 1 := by
        have hcard_eq : d = Nat.card K := by
          rw [← hLK]
          exact (IsCyclic.natCard_subgroupOfDvdNatCard hdG).symm
        exact Nat.eq_of_mul_eq_mul_left hKpos (by simpa [d] using hcard_eq)
      have hm_eq : m = p := by
        rw [← Nat.div_mul_cancel hpm, hmp1, one_mul]
      simpa [m, hm_eq] using hp
    · have hdpos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
        rw [hd0, zero_mul] at hdp
        exact hHpos.ne' hdp.symm
      have hp1 : p = 1 := Nat.eq_of_mul_eq_mul_left hdpos (by
        have hLHcard : d = Nat.card H := by
          rw [← hLH]
          exact (IsCyclic.natCard_subgroupOfDvdNatCard hdG).symm
        calc d * p = Nat.card H := hdp
          _ = d * 1 := by rw [mul_one, hLHcard])
      exact absurd hp1 hp.ne_one
  · rintro ⟨hle, hp⟩
    let p := Nat.card H / Nat.card K
    have hp' : p.Prime := hp
    have hdvd : Nat.card K ∣ Nat.card H := Subgroup.card_dvd_of_le hle
    have hKpos : 0 < Nat.card K := Nat.card_pos
    have hKp : Nat.card K * p = Nat.card H := Nat.mul_div_cancel' hdvd
    have hlt_card : Nat.card K < Nat.card H := by
      rw [← hKp]
      exact lt_mul_of_one_lt_right hKpos hp'.one_lt
    have hlt : K < H := lt_of_le_of_ne hle fun h ↦ by subst h; exact lt_irrefl _ hlt_card
    refine covBy_iff_lt_and_eq_or_eq.mpr ⟨hlt, fun L hKL hLH ↦ ?_⟩
    have hKL_dvd : Nat.card K ∣ Nat.card L := Subgroup.card_dvd_of_le hKL
    have hLH_dvd : Nat.card L ∣ Nat.card H := Subgroup.card_dvd_of_le hLH
    let r := Nat.card L / Nat.card K
    have hKr : Nat.card K * r = Nat.card L := Nat.mul_div_cancel' hKL_dvd
    have hrp : r ∣ p := Nat.dvd_of_mul_dvd_mul_left hKpos (by rw [hKr, hKp]; exact hLH_dvd)
    rcases hp'.eq_one_or_self_of_dvd r hrp with hr1 | hrp_eq
    · left
      have hcard : Nat.card L = Nat.card K := by rw [← hKr, hr1, mul_one]
      exact (Subgroup.eq_of_le_of_card_ge hKL hcard.le).symm
    · right
      have hcard : Nat.card L = Nat.card H := by rw [← hKr, hrp_eq, hKp]
      exact Subgroup.eq_of_le_of_card_ge hLH hcard.ge

/-- For a finite cyclic group $G$ and any subgroup $H \le G$, $\delta_1(G, H)$ equals the number
of prime divisors of $|H|$. -/
theorem delta₁_eq_primeFactors_card_of_isCyclic {G : Type*} [Group G] [Finite G]
    (hcyc : IsCyclic G) (H : Subgroup G) :
    delta₁ G H = (Nat.card H).primeFactors.card := by
  have : IsCyclic G := hcyc
  let e : {K : Subgroup G // K ⋖ H} ≃ (Nat.card H).primeFactors :=
    { toFun := fun ⟨K, hKH⟩ ↦ ⟨Nat.card H / Nat.card K, by
        have h := isCyclic_covBy_iff_le_and_prime_div.mp hKH
        have hdvd : Nat.card K ∣ Nat.card H := Subgroup.card_dvd_of_le h.1
        refine Nat.mem_primeFactors.mpr ⟨h.2, ?_, Nat.card_pos.ne'⟩
        exact ⟨Nat.card K, by rw [mul_comm, Nat.mul_div_cancel' hdvd]⟩⟩
      invFun := fun ⟨p, hp⟩ ↦
        let hp_mem := Nat.mem_primeFactors.mp hp
        have hp_prime : p.Prime := hp_mem.1
        have hp_dvd : p ∣ Nat.card H := hp_mem.2.1
        have hdG : Nat.card H / p ∣ Nat.card G :=
          (Nat.div_dvd_of_dvd hp_dvd).trans H.card_subgroup_dvd_card
        ⟨IsCyclic.subgroupOfDvdNatCard hdG, by
          rw [isCyclic_covBy_iff_le_and_prime_div, IsCyclic.subgroup_le_iff_natCard_dvd,
            IsCyclic.natCard_subgroupOfDvdNatCard]
          exact ⟨Nat.div_dvd_of_dvd hp_dvd,
            (Nat.div_div_self hp_dvd hp_mem.2.2).symm ▸ hp_prime⟩⟩
      left_inv := fun ⟨K, hKH⟩ ↦ by
        ext1
        have hdvd : Nat.card K ∣ Nat.card H := Subgroup.card_dvd_of_le hKH.le
        exact ((IsCyclic.eq_subgroupOfDvdNatCard_iff _).mpr
          (Nat.div_div_self hdvd Nat.card_pos.ne').symm).symm
      right_inv := fun ⟨p, hp⟩ ↦ by
        ext1
        dsimp only
        have hp_mem := Nat.mem_primeFactors.mp hp
        rw [IsCyclic.natCard_subgroupOfDvdNatCard]
        exact Nat.div_div_self hp_mem.2.1 hp_mem.2.2 }
  rw [delta₁_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma delta₂_eq_primeFactors_div_card_of_isCyclic {G : Type*} [Group G] [IsCyclic G]
    [Finite G] (H : Subgroup G) :
    delta₂ G H = (Nat.card G / Nat.card H).primeFactors.card := by
  let e : {K : Subgroup G // H ⋖ K} ≃ (Nat.card G / Nat.card H).primeFactors :=
    { toFun := fun ⟨K, hHK⟩ ↦ ⟨Nat.card K / Nat.card H, by
        have h := isCyclic_covBy_iff_le_and_prime_div.mp hHK
        have hHK_dvd : Nat.card H ∣ Nat.card K := Subgroup.card_dvd_of_le h.1
        have hKG_dvd : Nat.card K ∣ Nat.card G := K.card_subgroup_dvd_card
        have hHG_dvd : Nat.card H ∣ Nat.card G := H.card_subgroup_dvd_card
        have hmul_dvd : Nat.card H * (Nat.card K / Nat.card H) ∣
            Nat.card H * (Nat.card G / Nat.card H) := by
          rw [Nat.mul_div_cancel' hHK_dvd, Nat.mul_div_cancel' hHG_dvd]
          exact hKG_dvd
        have hdiv_ne : Nat.card G / Nat.card H ≠ 0 :=
          (Nat.div_pos (Nat.le_of_dvd Nat.card_pos hHG_dvd) Nat.card_pos).ne'
        exact Nat.mem_primeFactors.mpr ⟨h.2, Nat.dvd_of_mul_dvd_mul_left Nat.card_pos hmul_dvd,
          hdiv_ne⟩⟩
      invFun := fun ⟨p, hp⟩ ↦
        let hp_mem := Nat.mem_primeFactors.mp hp
        have hp_prime : p.Prime := hp_mem.1
        have hp_dvd : p ∣ Nat.card G / Nat.card H := hp_mem.2.1
        have hdG : Nat.card H * p ∣ Nat.card G := by
          calc Nat.card H * p ∣ Nat.card H * (Nat.card G / Nat.card H) :=
              Nat.mul_dvd_mul_left _ hp_dvd
            _ = Nat.card G := Nat.mul_div_cancel' H.card_subgroup_dvd_card
        ⟨IsCyclic.subgroupOfDvdNatCard hdG, by
          rw [isCyclic_covBy_iff_le_and_prime_div, IsCyclic.subgroup_le_iff_natCard_dvd,
            IsCyclic.natCard_subgroupOfDvdNatCard]
          exact ⟨dvd_mul_right _ _, by rw [Nat.mul_div_cancel_left p Nat.card_pos]; exact hp_prime⟩⟩
      left_inv := fun ⟨K, hHK⟩ ↦ by
        ext1
        have hdvd : Nat.card H ∣ Nat.card K := Subgroup.card_dvd_of_le hHK.le
        exact ((IsCyclic.eq_subgroupOfDvdNatCard_iff _).mpr
          (Nat.mul_div_cancel' hdvd).symm).symm
      right_inv := fun ⟨p, _⟩ ↦ by
        ext1
        dsimp only
        rw [IsCyclic.natCard_subgroupOfDvdNatCard, Nat.mul_div_cancel_left p Nat.card_pos] }
  rw [delta₂_def, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- For a finite cyclic group $G$ of squarefree order and any subgroup $H \le G$,
$\delta_2(G, H) = |\mathrm{primeFactors}(|G|) \setminus \mathrm{primeFactors}(|H|)|$. -/
theorem delta₂_eq_sdiff_primeFactors_card_of_isCyclic_of_squarefree {G : Type*} [Group G]
    [Finite G] (hcyc : IsCyclic G) (hsq : Squarefree (Nat.card G)) (H : Subgroup G) :
    delta₂ G H = ((Nat.card G).primeFactors \ (Nat.card H).primeFactors).card := by
  have : IsCyclic G := hcyc
  rw [delta₂_eq_primeFactors_div_card_of_isCyclic]
  have hmul : Nat.card H * (Nat.card G / Nat.card H) = Nat.card G :=
    Nat.mul_div_cancel' H.card_subgroup_dvd_card
  have hsq_mul : Squarefree (Nat.card H * (Nat.card G / Nat.card H)) := by
    rw [hmul]; exact hsq
  have hcop : Nat.Coprime (Nat.card H) (Nat.card G / Nat.card H) :=
    Nat.coprime_of_squarefree_mul hsq_mul
  have hdisj : Disjoint (Nat.card H).primeFactors (Nat.card G / Nat.card H).primeFactors :=
    hcop.disjoint_primeFactors
  have hdiv_ne : Nat.card G / Nat.card H ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd Nat.card_pos H.card_subgroup_dvd_card) Nat.card_pos).ne'
  have hunion : (Nat.card G).primeFactors =
      (Nat.card H).primeFactors ∪ (Nat.card G / Nat.card H).primeFactors := by
    conv_lhs => rw [← hmul]
    exact Nat.primeFactors_mul Nat.card_pos.ne' hdiv_ne
  rw [hunion, Finset.union_sdiff_cancel_left hdisj]

/-- In a finite cyclic group $G$ of squarefree order, every subgroup $H \le G$ has degree
$\delta(H) = |\mathrm{primeFactors}(|G|)|$ in $\Gamma(G)$. -/
theorem delta_eq_primeFactors_card_of_isCyclic_of_squarefree {G : Type*} [Group G] [Finite G]
    (hcyc : IsCyclic G) (hsq : Squarefree (Nat.card G)) (H : Subgroup G) :
    delta G H = (Nat.card G).primeFactors.card := by
  rw [delta_eq_delta₁_add_delta₂,
    delta₁_eq_primeFactors_card_of_isCyclic hcyc H,
    delta₂_eq_sdiff_primeFactors_card_of_isCyclic_of_squarefree hcyc hsq H]
  have hsub : (Nat.card H).primeFactors ⊆ (Nat.card G).primeFactors :=
    Nat.primeFactors_mono H.card_subgroup_dvd_card Nat.card_pos.ne'
  rw [add_comm, Finset.card_sdiff_add_card_eq_card hsub]

/-- Every finite cyclic group of squarefree order has a regular subgroup graph. -/
theorem isRegularSubgroupGraph_of_isCyclic_of_squarefree {G : Type*} [Group G] [Finite G]
    (hcyc : IsCyclic G) (hsq : Squarefree (Nat.card G)) :
    IsRegularSubgroupGraph G :=
  isRegularSubgroupGraph_iff.mpr
    ⟨(Nat.card G).primeFactors.card, delta_eq_primeFactors_card_of_isCyclic_of_squarefree hcyc hsq⟩

/-- The subgroup graph $\Gamma(G)$ of a finite cyclic group $G$ of squarefree order is regular
of degree $|\mathrm{primeFactors}(|G|)|$. -/
theorem isRegularOfDegree_subgroupGraph_of_isCyclic_of_squarefree {G : Type*} [Group G] [Finite G]
    [(SimpleGraph.hasse (Subgroup G)).LocallyFinite]
    (hcyc : IsCyclic G) (hsq : Squarefree (Nat.card G)) :
    (SimpleGraph.hasse (Subgroup G)).IsRegularOfDegree (Nat.card G).primeFactors.card := by
  intro H
  rw [← delta_eq_degree]
  exact delta_eq_primeFactors_card_of_isCyclic_of_squarefree hcyc hsq H

end CyclicSquarefree

/-! ### 2. Elementary Abelian and Finite Abelian Counting -/

section ElemAbelianAndAbelian

open scoped IsMulCommutative

private lemma natCard_subtype_ne_add_one {α : Type*} [Finite α] (a : α) :
    Nat.card {x : α // x ≠ a} + 1 = Nat.card α := by
  let _ := Fintype.ofFinite α
  classical
  simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using
    Fintype.card_congr (Equiv.optionSubtypeNe a)

/-- For a finite elementary abelian $p$-group $A$ ($p$ prime),
$(p - 1) \alpha_p(A) + 1 = |A|$. -/
theorem mul_alphaP_add_one_eq_natCard_of_isElementaryAbelian {A : Type*} [Group A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hA : Group.IsElementaryAbelianPGroup p A) :
    (p - 1) * alphaP A p + 1 = Nat.card A := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite (Subgroup A)
  have hord : ∀ a : A, a ≠ 1 → orderOf a = p := fun a ha ↦ by
    have hdvd : orderOf a ∣ p := orderOf_dvd_of_pow_eq_one (hA.2 a)
    exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (orderOf_eq_one_iff.not.mpr ha)
  let f : {a : A // a ≠ 1} → {B : Subgroup A // Nat.card B = p} := fun ⟨a, ha⟩ ↦
    ⟨Subgroup.zpowers a, (Nat.card_zpowers a).trans (hord a ha)⟩
  have hfib : ∀ B : {B : Subgroup A // Nat.card B = p},
      Fintype.card {a : {x : A // x ≠ 1} // f a = B} = p - 1 := by
    intro ⟨B, hB⟩
    let e : {a : {x : A // x ≠ 1} // f a = ⟨B, hB⟩} ≃ {x : B // x ≠ 1} :=
      { toFun := fun ⟨⟨a, ha⟩, hfa⟩ ↦
          have hB_eq : Subgroup.zpowers a = B := congrArg Subtype.val hfa
          ⟨⟨a, hB_eq ▸ Subgroup.mem_zpowers a⟩, fun hx ↦ ha (congrArg Subtype.val hx)⟩
        invFun := fun ⟨⟨x, hxB⟩, hx1⟩ ↦
          have hxne : x ≠ 1 := fun hx' ↦ hx1 (Subtype.ext hx')
          ⟨⟨x, hxne⟩, Subtype.ext (by
            refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxB) ?_
            rw [Nat.card_zpowers, hord x hxne, hB])⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hcard := natCard_subtype_ne_add_one (1 : B)
    rw [hB, Nat.card_eq_fintype_card] at hcard
    rw [Fintype.card_congr e]
    omega
  have hsum : Fintype.card {a : A // a ≠ 1} = alphaP A p * (p - 1) := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma,
      alphaP_def, Nat.card_eq_fintype_card]
    simp [hfib]
  have htot := natCard_subtype_ne_add_one (1 : A)
  rw [Nat.card_eq_fintype_card, hsum, mul_comm] at htot
  exact htot

/-- In a finite elementary abelian $p$-group $A$ ($p$ prime), $\alpha(A) = \alpha_p(A)$. -/
theorem alpha_eq_alphaP_of_isElementaryAbelian {A : Type*} [Group A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hA : Group.IsElementaryAbelianPGroup p A) :
    alpha A = alphaP A p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hA.isPGroup
  let e : {B : Subgroup A // IsAtom B} ≃ {B : Subgroup A // Nat.card B = p} :=
    Equiv.subtypeEquivRight fun B ↦ by
      rw [isAtom_iff_prime_natCard]
      refine ⟨fun hq ↦ ?_, fun hBp ↦ hBp ▸ hp⟩
      have hdvd : Nat.card B ∣ p ^ n := hn ▸ B.card_subgroup_dvd_card
      exact (hp.eq_one_or_self_of_dvd _ (hq.dvd_of_dvd_pow hdvd)).resolve_left hq.ne_one
  rw [alpha_def, alphaP_def, Nat.card_congr e]

/-- In a finite elementary abelian $p$-group $A$ ($p$ prime), $\delta_1(A, A) = \alpha(A)$. -/
theorem delta₁_top_eq_alpha_of_isElementaryAbelian {A : Type*} [Group A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hA : Group.IsElementaryAbelianPGroup p A) :
    delta₁ A ⊤ = alpha A := by
  have : Fact p.Prime := ⟨hp⟩
  have hcov : delta₁ A ⊤ = Nat.card {M : Subgroup A | IsCoatom M} := by
    rw [delta₁_def]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ covBy_top_iff)
  have h1 := hA.isPGroup.pred_prime_mul_natCard_isCoatom_add_one
  rw [← hA.card_eq_pow_rank] at h1
  have h2 := mul_alphaP_add_one_eq_natCard_of_isElementaryAbelian hp hA
  have heq : (p - 1) * Nat.card {M : Subgroup A | IsCoatom M} = (p - 1) * alphaP A p :=
    Nat.add_right_cancel (h1.trans h2.symm)
  rw [hcov, alpha_eq_alphaP_of_isElementaryAbelian hp hA]
  exact Nat.mul_left_cancel (Nat.sub_pos_of_lt hp.one_lt) heq

/-- Any subgroup of an elementary abelian $p$-group contained in an elementary abelian $p$-group
is itself elementary abelian. -/
theorem isElementaryAbelianPGroup_subgroup {G : Type*} [Group G] {p : ℕ} {H K : Subgroup G}
    (hle : H ≤ K) (hK : Group.IsElementaryAbelianPGroup p K) :
    Group.IsElementaryAbelianPGroup p H := by
  have := hK.1
  refine ⟨⟨⟨fun a b ↦ Subgroup.inclusion_injective hle ?_⟩⟩, fun g ↦
    Subgroup.inclusion_injective hle ?_⟩
  · simp only [map_mul]
    exact mul_comm' _ _
  · simp only [map_pow, map_one]
    exact hK.2 _

private lemma normal_of_isMulCommutative {N : Type*} [Group N] [IsMulCommutative N]
    (K : Subgroup N) : K.Normal :=
  ⟨fun _ hn g ↦ by rw [mul_comm' g, mul_inv_cancel_right]; exact hn⟩

private def primeCoprimeSubgroup {N : Type*} [Group N] [IsMulCommutative N] (p : ℕ) :
    Subgroup N where
  carrier := {x : N | Nat.Coprime p (orderOf x)}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    have hdvd : orderOf (x * y) ∣ orderOf x * orderOf y :=
      (Commute.all x y).orderOf_mul_dvd_mul_orderOf
    exact (hx.mul_right hy).coprime_dvd_right hdvd
  inv_mem' {x} hx := by simpa [orderOf_inv] using hx

private lemma sylow_sup_primeCoprimeSubgroup_eq_top {N : Type*} [Group N] [Finite N]
    [IsMulCommutative N] {p : ℕ} [Fact p.Prime] (hpN : p ∣ Nat.card N) (P : Sylow p N) :
    (P : Subgroup N) ⊔ primeCoprimeSubgroup p = ⊤ := by
  have : Unique (Sylow p N) := Sylow.unique_of_normal P (normal_of_isMulCommutative _)
  have hpP : p ∣ Nat.card P := P.dvd_card_of_dvd_card hpN
  have hpm : Nat.Coprime p P.index := P.card_coprime_index.coprime_dvd_left hpP
  refine eq_top_iff.mpr fun g _ ↦ ?_
  let k := Nat.card P
  let m := P.index
  have hkm : k * m = Nat.card N := P.card_mul_index
  have hbez : (1 : ℤ) = k * Nat.gcdA k m + m * Nat.gcdB k m := by
    have hgcd := Nat.gcd_eq_gcd_ab k m
    rw [P.card_coprime_index] at hgcd
    simpa using hgcd
  let v : N := (g ^ (k : ℤ)) ^ Nat.gcdA k m
  let u : N := (g ^ (m : ℤ)) ^ Nat.gcdB k m
  have hguv : g = v * u := by
    calc g = g ^ (1 : ℤ) := (zpow_one g).symm
      _ = g ^ (k * Nat.gcdA k m + m * Nat.gcdB k m) := by rw [← hbez]
      _ = g ^ ((k : ℤ) * Nat.gcdA k m) * g ^ ((m : ℤ) * Nat.gcdB k m) := zpow_add g _ _
      _ = v * u := by simp only [v, u, zpow_mul]
  have hv : v ∈ primeCoprimeSubgroup p := by
    have hvm : v ^ m = 1 := by
      have : (v : N) ^ (m : ℤ) = 1 := by
        calc (v : N) ^ (m : ℤ)
            = g ^ ((k : ℤ) * Nat.gcdA k m * (m : ℤ)) := by simp only [v, ← zpow_mul]
          _ = g ^ (((k * m : ℕ) : ℤ) * Nat.gcdA k m) := by congr 1; push_cast; ring
          _ = (g ^ (Nat.card N : ℕ)) ^ Nat.gcdA k m := by rw [hkm, zpow_mul, zpow_natCast]
          _ = (1 : N) ^ Nat.gcdA k m := by rw [pow_card_eq_one']
          _ = 1 := one_zpow _
      simpa [zpow_natCast] using this
    exact hpm.coprime_dvd_right (orderOf_dvd_of_pow_eq_one hvm)
  have hu : u ∈ (P : Subgroup N) := by
    have huk : u ^ k = 1 := by
      have : (u : N) ^ (k : ℤ) = 1 := by
        calc (u : N) ^ (k : ℤ)
            = g ^ ((m : ℤ) * Nat.gcdB k m * (k : ℤ)) := by simp only [u, ← zpow_mul]
          _ = g ^ (((k * m : ℕ) : ℤ) * Nat.gcdB k m) := by congr 1; push_cast; ring
          _ = (g ^ (Nat.card N : ℕ)) ^ Nat.gcdB k m := by rw [hkm, zpow_mul, zpow_natCast]
          _ = (1 : N) ^ Nat.gcdB k m := by rw [pow_card_eq_one']
          _ = 1 := one_zpow _
      simpa [zpow_natCast] using this
    obtain ⟨r, hr⟩ := IsPGroup.iff_card.mp P.isPGroup
    have hord_dvd : orderOf u ∣ p ^ r := hr ▸ orderOf_dvd_of_pow_eq_one huk
    have hzu : IsPGroup p (Subgroup.zpowers u) := by
      rw [IsPGroup.iff_card, Nat.card_zpowers]
      obtain ⟨s, -, hs_eq⟩ := (Nat.dvd_prime_pow Fact.out).mp hord_dvd
      exact ⟨s, hs_eq⟩
    obtain ⟨Q, hQ⟩ := hzu.exists_le_sylow
    rw [Subsingleton.elim Q P] at hQ
    exact hQ (Subgroup.mem_zpowers u)
  rw [hguv]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hv) (Subgroup.mem_sup_left hu)

private lemma sylow_inf_primeCoprimeSubgroup_eq_bot {N : Type*} [Group N] [IsMulCommutative N]
    {p : ℕ} (P : Sylow p N) :
    (P : Subgroup N) ⊓ primeCoprimeSubgroup p = ⊥ := by
  refine eq_bot_iff.mpr fun x ⟨hxP, hxC⟩ ↦ ?_
  obtain ⟨k, hk⟩ := P.isPGroup ⟨x, hxP⟩
  have hxp : x ^ (p ^ k) = 1 := congrArg Subtype.val hk
  have hdvd : orderOf x ∣ p ^ k := orderOf_dvd_of_pow_eq_one hxp
  have hcop : Nat.Coprime (p ^ k) (orderOf x) := hxC.pow_left k
  have h1 : orderOf x = 1 :=
    Nat.dvd_one.mp (hcop.symm.dvd_of_dvd_mul_left (hdvd.trans (dvd_mul_right _ _)))
  exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp h1)

private def isCoatomIndexEquivSylowCoatom {N : Type*} [Group N] [Finite N] [IsMulCommutative N]
    {p : ℕ} [Fact p.Prime] (hpN : p ∣ Nat.card N) (P : Sylow p N) :
    {M : Subgroup N // IsCoatom M ∧ M.index = p} ≃ {K : Subgroup P // IsCoatom K} where
  toFun := fun ⟨M, hM, hMidx⟩ ↦ ⟨M.subgroupOf (P : Subgroup N), by
    have hnot : ¬ (P : Subgroup N) ≤ M := fun hPM ↦ by
      have hdvd : M.index ∣ (P : Subgroup N).index := Subgroup.index_dvd_of_le hPM
      rw [hMidx] at hdvd
      exact P.not_dvd_index hdvd
    have hsup : M ⊔ (P : Subgroup N) = ⊤ :=
      hM.2 _ (lt_of_le_of_ne le_sup_left fun heq ↦ hnot (le_sup_right.trans heq.symm.le))
    have : M.Normal := normal_of_isMulCommutative M
    have hidx : (M.subgroupOf (P : Subgroup N)).index = p := by
      change M.relIndex (P : Subgroup N) = p
      rw [← Subgroup.relIndex_sup_left, hsup, Subgroup.relIndex_top_right, hMidx]
    exact Subgroup.isCoatom_of_index_prime (by rw [hidx]; exact Fact.out)⟩
  invFun := fun ⟨K, hK⟩ ↦
    let M := K.map (P : Subgroup N).subtype ⊔ primeCoprimeSubgroup p
    have hsub : M.subgroupOf (P : Subgroup N) = K := by
      ext ⟨x, hxP⟩
      rw [Subgroup.mem_subgroupOf]
      refine ⟨fun hxM ↦ ?_, fun hxK ↦ Subgroup.mem_sup_left ⟨⟨x, hxP⟩, hxK, rfl⟩⟩
      change x ∈ K.map (P : Subgroup N).subtype ⊔ primeCoprimeSubgroup p at hxM
      obtain ⟨y, hy, z, hz, hyzx⟩ :=
        (@Subgroup.mem_sup_of_normal_right _ _ _ _ (normal_of_isMulCommutative _)).mp hxM
      have hzP : z ∈ (P : Subgroup N) := by
        have hyP : y ∈ (P : Subgroup N) := Subgroup.map_subtype_le K hy
        have hzeq : z = y⁻¹ * x := eq_inv_mul_of_mul_eq hyzx
        rw [hzeq]
        exact P.mul_mem (P.inv_mem hyP) hxP
      have hz1 : z = 1 := Subgroup.mem_bot.mp
        (sylow_inf_primeCoprimeSubgroup_eq_bot P ▸ ⟨hzP, hz⟩)
      subst hz1
      rw [mul_one] at hyzx
      subst hyzx
      obtain ⟨⟨w, hw⟩, hwK, rfl⟩ := hy
      exact hwK
    have hsup : M ⊔ (P : Subgroup N) = ⊤ := by
      have hle : (P : Subgroup N) ⊔ primeCoprimeSubgroup p ≤ M ⊔ (P : Subgroup N) :=
        sup_le le_sup_right (le_sup_of_le_left le_sup_right)
      exact top_unique ((sylow_sup_primeCoprimeSubgroup_eq_top hpN P).symm.le.trans hle)
    have hKidx : K.index = p := P.isPGroup.isCoatom_iff_index_eq_prime.mp hK
    have hMidx : M.index = p := by
      have : M.Normal := normal_of_isMulCommutative M
      rw [← Subgroup.relIndex_top_right, ← hsup, Subgroup.relIndex_sup_left]
      change (M.subgroupOf (P : Subgroup N)).index = p
      rw [hsub, hKidx]
    ⟨M, Subgroup.isCoatom_of_index_prime (by rw [hMidx]; exact Fact.out), hMidx⟩
  left_inv := fun ⟨M, _, hMidx⟩ ↦ by
    ext1
    have hC_le : primeCoprimeSubgroup p ≤ M := fun x hxC ↦ by
      have hcard : Nat.card (N ⧸ M) = p := M.index_eq_card.symm.trans hMidx
      have hq_p : (x : N ⧸ M) ^ p = 1 := hcard ▸ pow_card_eq_one'
      have hq_ord : (x : N ⧸ M) ^ orderOf x = 1 := by
        rw [← QuotientGroup.mk_pow, pow_orderOf_eq_one, QuotientGroup.mk_one]
      have hdvd : orderOf (x : N ⧸ M) ∣ Nat.gcd p (orderOf x) :=
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hq_p) (orderOf_dvd_of_pow_eq_one hq_ord)
      rw [hxC.gcd_eq_one, Nat.dvd_one, orderOf_eq_one_iff] at hdvd
      exact (QuotientGroup.eq_one_iff x).mp hdvd
    refine le_antisymm (sup_le (Subgroup.map_comap_le _ _) hC_le) fun g hgM ↦ ?_
    have hg_sup : g ∈ (P : Subgroup N) ⊔ primeCoprimeSubgroup p :=
      (sylow_sup_primeCoprimeSubgroup_eq_top hpN P).symm ▸ Subgroup.mem_top g
    obtain ⟨u, huP, v, hvC, rfl⟩ :=
      (@Subgroup.mem_sup_of_normal_left _ _ _ _ (normal_of_isMulCommutative _)).mp hg_sup
    have huM : u ∈ M := by
      have hvM : v ∈ M := hC_le hvC
      simpa using M.mul_mem hgM (M.inv_mem hvM)
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨⟨u, huP⟩, huM, rfl⟩)
      (Subgroup.mem_sup_right hvC)
  right_inv := fun ⟨K, _⟩ ↦ by
    ext ⟨x, hxP⟩
    dsimp only
    rw [Subgroup.mem_subgroupOf]
    change x ∈ K.map (P : Subgroup N).subtype ⊔ primeCoprimeSubgroup p ↔ ⟨x, hxP⟩ ∈ K
    refine ⟨fun hxM ↦ ?_, fun hxK ↦ Subgroup.mem_sup_left ⟨⟨x, hxP⟩, hxK, rfl⟩⟩
    obtain ⟨y, hy, z, hz, hyzx⟩ :=
      (@Subgroup.mem_sup_of_normal_right _ _ _ _ (normal_of_isMulCommutative _)).mp hxM
    have hzP : z ∈ (P : Subgroup N) := by
      have hyP : y ∈ (P : Subgroup N) := Subgroup.map_subtype_le K hy
      rw [eq_inv_mul_of_mul_eq hyzx]
      exact P.mul_mem (P.inv_mem hyP) hxP
    have hz1 : z = 1 := Subgroup.mem_bot.mp
      (sylow_inf_primeCoprimeSubgroup_eq_bot P ▸ ⟨hzP, hz⟩)
    subst hz1
    rw [mul_one] at hyzx
    subst hyzx
    obtain ⟨⟨w, hw⟩, hwK, rfl⟩ := hy
    exact hwK

private lemma alphaP_eq_sylow_alphaP {N : Type*} [Group N] [Finite N] [IsMulCommutative N]
    {p : ℕ} [Fact p.Prime] (P : Sylow p N) :
    alphaP N p = alphaP P p := by
  have : Unique (Sylow p N) := Sylow.unique_of_normal P (normal_of_isMulCommutative _)
  let e : {A : Subgroup N // Nat.card A = p} ≃ {B : Subgroup P // Nat.card B = p} :=
    { toFun := fun ⟨A, hA⟩ ↦
        have hAP : A ≤ P := by
          have hAp : IsPGroup p A := by
            rw [IsPGroup.iff_card, hA]
            exact ⟨1, (pow_one p).symm⟩
          obtain ⟨Q, hAQ⟩ := hAp.exists_le_sylow
          rwa [Subsingleton.elim Q P] at hAQ
        ⟨A.subgroupOf (P : Subgroup N),
          (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAP).toEquiv).trans hA⟩
      invFun := fun ⟨B, hB⟩ ↦ ⟨B.map (P : Subgroup N).subtype,
        (Nat.card_congr (Subgroup.equivMapOfInjective B _
          (P : Subgroup N).subtype_injective).symm.toEquiv).trans hB⟩
      left_inv := fun ⟨A, hA⟩ ↦ by
        ext x
        have hAP : A ≤ P := by
          have hAp : IsPGroup p A := by
            rw [IsPGroup.iff_card, hA]
            exact ⟨1, (pow_one p).symm⟩
          obtain ⟨Q, hAQ⟩ := hAp.exists_le_sylow
          rwa [Subsingleton.elim Q P] at hAQ
        simp only [Subgroup.mem_map, Subgroup.coe_subtype, Subgroup.mem_subgroupOf,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hxA⟩ ↦ hxA, fun hxA ↦ ⟨hAP hxA, hxA⟩⟩
      right_inv := fun ⟨B, _⟩ ↦ by
        ext ⟨x, hxP⟩
        simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype, Subtype.exists]
        exact ⟨fun ⟨_, _, hyB, hyx⟩ ↦ by subst hyx; exact hyB, fun hxB ↦ ⟨x, hxP, hxB, rfl⟩⟩ }
  rw [alphaP_def, alphaP_def, Nat.card_congr e]

/-- In a finite abelian group $N$ all of whose Sylow subgroups are elementary abelian, the number
of maximal subgroups equals the number of minimal subgroups: $\delta_1(N, N) = \alpha(N)$. -/
theorem delta₁_top_eq_alpha_of_isMulCommutative_of_sylow_isElemAbelian
    {N : Type*} [Group N] [Finite N] [IsMulCommutative N]
    (hsy : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p N), Group.IsElementaryAbelianPGroup p P) :
    delta₁ N ⊤ = alpha N := by
  classical
  let _ : CommGroup N := { (inferInstance : Group N) with mul_comm := mul_comm' }
  let _ := Fintype.ofFinite (Subgroup N)
  have hpart : (Finset.univ.filter fun M : Subgroup N ↦ IsCoatom M) =
      (Nat.card N).primeFactors.biUnion
        (fun p ↦ Finset.univ.filter fun M : Subgroup N ↦ IsCoatom M ∧ M.index = p) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Nat.mem_primeFactors, ne_eq]
    refine ⟨fun hM ↦ ⟨M.index, ⟨(Subgroup.isCoatom_iff_index_prime M).mp hM,
      M.index_dvd_card, Nat.card_pos.ne'⟩, hM, rfl⟩, ?_⟩
    rintro ⟨_, _, hM, _⟩
    exact hM
  have hdisj : Set.PairwiseDisjoint (↑(Nat.card N).primeFactors : Set ℕ)
      (fun p ↦ Finset.univ.filter fun M : Subgroup N ↦ IsCoatom M ∧ M.index = p) := by
    intro p _ q _ hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro M hMp hMq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hMp hMq
    exact hpq (hMp.2.symm.trans hMq.2)
  have hdelta1 : delta₁ N ⊤ = Nat.card {M : Subgroup N | IsCoatom M} := by
    rw [delta₁_def]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ covBy_top_iff)
  rw [hdelta1, Nat.card_eq_fintype_card]
  simp only [Fintype.card_subtype, Set.mem_ofPred_eq, hpart]
  rw [Finset.card_biUnion hdisj, alpha_eq_sum_alphaP]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_mem := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hp_mem.1⟩
  let P : Sylow p N := default
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_congr (isCoatomIndexEquivSylowCoatom hp_mem.2.1 P),
    alphaP_eq_sylow_alphaP P]
  have hcov : Nat.card {K : Subgroup P // IsCoatom K} = delta₁ P ⊤ := by
    rw [delta₁_def]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ covBy_top_iff).symm
  rw [hcov, delta₁_top_eq_alpha_of_isElementaryAbelian hp_mem.1 (hsy p P),
    alpha_eq_alphaP_of_isElementaryAbelian hp_mem.1 (hsy p P)]

end ElemAbelianAndAbelian

/-! ### 3. Concrete Positive and Negative Witnesses -/

section ConcreteWitnesses

/-- The trivial group `PUnit.{1}` has a regular subgroup graph of degree `0`. -/
theorem isRegularSubgroupGraph_punit :
    IsRegularSubgroupGraph PUnit.{1} ∧ ∀ H : Subgroup PUnit.{1}, delta PUnit.{1} H = 0 := by
  have hcyc : IsCyclic PUnit.{1} := isCyclic_of_subsingleton
  have hcard : Nat.card PUnit.{1} = 1 := Nat.card_unique
  have hsq : Squarefree (Nat.card PUnit.{1}) := hcard ▸ squarefree_one
  refine ⟨isRegularSubgroupGraph_of_isCyclic_of_squarefree hcyc hsq, fun H ↦ ?_⟩
  rw [delta_eq_primeFactors_card_of_isCyclic_of_squarefree hcyc hsq H, hcard,
    Nat.primeFactors_one, Finset.card_empty]

/-- The cyclic group `Multiplicative (ZMod 6)` has a regular subgroup graph of degree `2`. -/
theorem isRegularSubgroupGraph_zmod_six :
    IsRegularSubgroupGraph (Multiplicative (ZMod 6)) ∧
      ∀ H : Subgroup (Multiplicative (ZMod 6)), delta (Multiplicative (ZMod 6)) H = 2 := by
  have hcyc : IsCyclic (Multiplicative (ZMod 6)) := inferInstance
  have hcard : Nat.card (Multiplicative (ZMod 6)) = 6 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hsq : Squarefree (Nat.card (Multiplicative (ZMod 6))) := by
    rw [hcard]
    intro d hd
    have hd6 : d * d ∣ 6 := hd
    have hle : d ≤ 6 := Nat.le_of_dvd (by decide) (dvd_trans (dvd_mul_right d d) hd6)
    interval_cases d <;> simp_all
  refine ⟨isRegularSubgroupGraph_of_isCyclic_of_squarefree hcyc hsq, fun H ↦ ?_⟩
  have hpf : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.Prime.primeFactors Nat.prime_two, Nat.Prime.primeFactors Nat.prime_three]
    rfl
  rw [delta_eq_primeFactors_card_of_isCyclic_of_squarefree hcyc hsq H, hcard, hpf]
  decide

/-- The cyclic group `Multiplicative (ZMod 4)` does not have a regular subgroup graph. -/
theorem not_isRegularSubgroupGraph_zmod_four :
    ¬ IsRegularSubgroupGraph (Multiplicative (ZMod 4)) := by
  intro hreg
  obtain ⟨d, hd⟩ := isRegularSubgroupGraph_iff.mp hreg
  have htop : delta (Multiplicative (ZMod 4)) ⊤ = 1 := by
    rw [delta_eq_delta₁_add_delta₂, delta₂_top, add_zero, delta₁_def]
    have hcov : Nat.card {K : Subgroup (Multiplicative (ZMod 4)) // K ⋖ ⊤} =
        Nat.card {M : Subgroup (Multiplicative (ZMod 4)) | IsCoatom M} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ covBy_top_iff)
    rw [hcov, natCard_isCoatom_multiplicative_zmod_four]
  let x : Multiplicative (ZMod 4) := Multiplicative.ofAdd (2 : ZMod 4)
  let H : Subgroup (Multiplicative (ZMod 4)) := Subgroup.zpowers x
  have hx_ord : orderOf x = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · apply Multiplicative.toAdd.injective
      simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, x]
      decide
    · intro hx1
      have h0 : (2 : ZMod 4) = 0 := by
        simpa only [toAdd_ofAdd, toAdd_one, x] using congrArg Multiplicative.toAdd hx1
      revert h0; decide
  have hH_card : Nat.card H = 2 := (Nat.card_zpowers x).trans hx_ord
  have hH_atom : IsAtom H := isAtom_iff_prime_natCard.mpr (by rw [hH_card]; exact Nat.prime_two)
  have hG_card : Nat.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hH_idx : H.index = 2 := by
    have hmul := H.card_mul_index
    rw [hH_card, hG_card] at hmul
    omega
  have hH_coatom : IsCoatom H :=
    Subgroup.isCoatom_of_index_prime (by rw [hH_idx]; exact Nat.prime_two)
  have hbot_mem : (⊥ : Subgroup (Multiplicative (ZMod 4))) ∈
      (SimpleGraph.hasse (Subgroup (Multiplicative (ZMod 4)))).neighborSet H :=
    (SimpleGraph.hasse_adj).mpr (Or.inr (bot_covBy_iff.mpr hH_atom))
  have htop_mem : (⊤ : Subgroup (Multiplicative (ZMod 4))) ∈
      (SimpleGraph.hasse (Subgroup (Multiplicative (ZMod 4)))).neighborSet H :=
    (SimpleGraph.hasse_adj).mpr (Or.inl (covBy_top_iff.mpr hH_coatom))
  have hne : (⊥ : Subgroup (Multiplicative (ZMod 4))) ≠ ⊤ := by
    intro h
    have h1 := Subgroup.mem_bot.mp (h.symm ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod 4)))
    have h2 := congrArg Multiplicative.toAdd h1
    revert h2; decide
  classical
  let _ := Fintype.ofFinite ((SimpleGraph.hasse (Subgroup (Multiplicative (ZMod 4)))).neighborSet H)
  let f : Bool → (SimpleGraph.hasse (Subgroup (Multiplicative (ZMod 4)))).neighborSet H :=
    fun b ↦ if b then ⟨⊥, hbot_mem⟩ else ⟨⊤, htop_mem⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟩ ⟨⟩ hab
    · rfl
    · exact absurd (congrArg Subtype.val hab).symm hne
    · exact absurd (congrArg Subtype.val hab) hne
    · rfl
  have hle : 2 ≤ delta (Multiplicative (ZMod 4)) H := by
    rw [delta_def, Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_injective f hinj
  have heq : delta (Multiplicative (ZMod 4)) H = delta (Multiplicative (ZMod 4)) ⊤ :=
    (hd H).trans (hd ⊤).symm
  omega

private lemma delta_le_two_of_isAtom_of_isCoatom {G : Type*} [Group G] [Finite G]
    {H : Subgroup G} (ha : IsAtom H) (hc : IsCoatom H) :
    delta G H ≤ 2 := by
  have h1 : delta₁ G H ≤ 1 := by
    rw [delta₁_def]
    have hle : ∀ K : {K : Subgroup G // K ⋖ H}, K = ⟨⊥, bot_covBy_iff.mpr ha⟩ := fun ⟨K, hK⟩ ↦
      Subtype.ext (ha.le_iff.mp hK.le |>.resolve_right hK.ne)
    have : Subsingleton {K : Subgroup G // K ⋖ H} := ⟨fun a b ↦ (hle a).trans (hle b).symm⟩
    let _ := Fintype.ofFinite {K : Subgroup G // K ⋖ H}
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr this
  have h2 : delta₂ G H ≤ 1 := by
    rw [delta₂_def]
    have hle : ∀ K : {K : Subgroup G // H ⋖ K}, K = ⟨⊤, covBy_top_iff.mpr hc⟩ := fun ⟨K, hK⟩ ↦
      Subtype.ext (hc.le_iff.mp hK.le |>.resolve_right hK.ne.symm)
    have : Subsingleton {K : Subgroup G // H ⋖ K} := ⟨fun a b ↦ (hle a).trans (hle b).symm⟩
    let _ := Fintype.ofFinite {K : Subgroup G // H ⋖ K}
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr this
  rw [delta_eq_delta₁_add_delta₂]
  omega

/-- The Klein four-group `Multiplicative (ZMod 2 × ZMod 2)` does not have a regular subgroup
graph. -/
theorem not_isRegularSubgroupGraph_zmod_two_prod :
    ¬ IsRegularSubgroupGraph (Multiplicative (ZMod 2 × ZMod 2)) := by
  intro hreg
  obtain ⟨d, hd⟩ := isRegularSubgroupGraph_iff.mp hreg
  have htop : delta (Multiplicative (ZMod 2 × ZMod 2)) ⊤ = 3 := by
    rw [delta_eq_delta₁_add_delta₂, delta₂_top, add_zero, delta₁_def]
    have hcov : Nat.card {K : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) // K ⋖ ⊤} =
        Nat.card {M : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) | IsCoatom M} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ covBy_top_iff)
    rw [hcov, natCard_isCoatom_multiplicative_zmod_two_prod]
  let x : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))
  let H : Subgroup (Multiplicative (ZMod 2 × ZMod 2)) := Subgroup.zpowers x
  have hx_ord : orderOf x = 2 := by
    refine orderOf_eq_prime ?_ ?_
    · apply Multiplicative.toAdd.injective
      simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, x]
      decide
    · intro hx1
      have h0 : ((1 : ZMod 2), (0 : ZMod 2)) = 0 := by
        simpa only [toAdd_ofAdd, toAdd_one, x] using congrArg Multiplicative.toAdd hx1
      revert h0; decide
  have hH_card : Nat.card H = 2 := (Nat.card_zpowers x).trans hx_ord
  have hH_atom : IsAtom H := isAtom_iff_prime_natCard.mpr (by rw [hH_card]; exact Nat.prime_two)
  have hG_card : Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  have hH_idx : H.index = 2 := by
    have hmul := H.card_mul_index
    rw [hH_card, hG_card] at hmul
    omega
  have hH_coatom : IsCoatom H :=
    Subgroup.isCoatom_of_index_prime (by rw [hH_idx]; exact Nat.prime_two)
  have hH_le : delta (Multiplicative (ZMod 2 × ZMod 2)) H ≤ 2 :=
    delta_le_two_of_isAtom_of_isCoatom hH_atom hH_coatom
  have heq : delta (Multiplicative (ZMod 2 × ZMod 2)) H =
      delta (Multiplicative (ZMod 2 × ZMod 2)) ⊤ := (hd H).trans (hd ⊤).symm
  omega

/-- The symmetric group `Equiv.Perm (Fin 3)` does not have a regular subgroup graph. -/
theorem not_isRegularSubgroupGraph_perm_fin_three :
    ¬ IsRegularSubgroupGraph (Equiv.Perm (Fin 3)) := by
  intro hreg
  obtain ⟨d, hd⟩ := isRegularSubgroupGraph_iff.mp hreg
  have : Nontrivial (Fin 3) := ⟨⟨0, 1, by decide⟩⟩
  let A : Subgroup (Equiv.Perm (Fin 3)) := alternatingGroup (Fin 3)
  have hA_card : Nat.card A = 3 := by
    rw [nat_card_alternatingGroup, Nat.card_fin]
    decide
  have hA_atom : IsAtom A := isAtom_iff_prime_natCard.mpr (by rw [hA_card]; exact Nat.prime_three)
  have hA_coatom : IsCoatom A :=
    Subgroup.isCoatom_of_index_prime (by rw [alternatingGroup.index_eq_two]; exact Nat.prime_two)
  have hA_le : delta (Equiv.Perm (Fin 3)) A ≤ 2 :=
    delta_le_two_of_isAtom_of_isCoatom hA_atom hA_coatom
  let s₁ := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  let s₂ := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 2)
  let s₃ := Subgroup.zpowers (Equiv.swap (1 : Fin 3) 2)
  have hord_swap : ∀ {i j : Fin 3}, i ≠ j → orderOf (Equiv.swap i j) = 2 := by
    intro i j hij
    refine orderOf_eq_prime ?_ ?_
    · rw [sq, Equiv.swap_mul_self]
    · intro h1
      have := Equiv.ext_iff.mp h1 i
      rw [Equiv.Perm.one_apply, Equiv.swap_apply_left] at this
      exact hij this.symm
  have hs₁_atom : IsAtom s₁ := isAtom_iff_prime_natCard.mpr
    (by rw [Nat.card_zpowers, hord_swap (by decide : (0 : Fin 3) ≠ 1)]; exact Nat.prime_two)
  have hs₂_atom : IsAtom s₂ := isAtom_iff_prime_natCard.mpr
    (by rw [Nat.card_zpowers, hord_swap (by decide : (0 : Fin 3) ≠ 2)]; exact Nat.prime_two)
  have hs₃_atom : IsAtom s₃ := isAtom_iff_prime_natCard.mpr
    (by rw [Nat.card_zpowers, hord_swap (by decide : (1 : Fin 3) ≠ 2)]; exact Nat.prime_two)
  have hfix : ∀ (g : Equiv.Perm (Fin 3)) (k : Fin 3), g k = k →
      ∀ h ∈ Subgroup.zpowers g, h k = k := by
    intro g k hgk h hh
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    have hpow : ∀ m : ℤ, (g ^ m) k = k := fun m ↦ by
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hgk, ih]
      | pred m ih =>
        have hginv : g⁻¹ k = k := by
          calc g⁻¹ k = g⁻¹ (g k) := by rw [hgk]
            _ = (g⁻¹ * g) k := rfl
            _ = k := by simp
        rw [zpow_sub_one, Equiv.Perm.mul_apply, hginv, ih]
    exact hpow n
  have hs₁₂ : s₁ ≠ s₂ := fun heq ↦ by
    have hmem : Equiv.swap (0 : Fin 3) 1 ∈ s₂ := heq ▸ Subgroup.mem_zpowers _
    have := hfix (Equiv.swap (0 : Fin 3) 2) 1 (by decide) _ hmem
    revert this; decide
  have hs₁₃ : s₁ ≠ s₃ := fun heq ↦ by
    have hmem : Equiv.swap (0 : Fin 3) 1 ∈ s₃ := heq ▸ Subgroup.mem_zpowers _
    have := hfix (Equiv.swap (1 : Fin 3) 2) 0 (by decide) _ hmem
    revert this; decide
  have hs₂₃ : s₂ ≠ s₃ := fun heq ↦ by
    have hmem : Equiv.swap (0 : Fin 3) 2 ∈ s₃ := heq ▸ Subgroup.mem_zpowers _
    have := hfix (Equiv.swap (1 : Fin 3) 2) 0 (by decide) _ hmem
    revert this; decide
  have hmem₁ : s₁ ∈ (SimpleGraph.hasse (Subgroup (Equiv.Perm (Fin 3)))).neighborSet ⊥ :=
    (SimpleGraph.hasse_adj).mpr (Or.inl (bot_covBy_iff.mpr hs₁_atom))
  have hmem₂ : s₂ ∈ (SimpleGraph.hasse (Subgroup (Equiv.Perm (Fin 3)))).neighborSet ⊥ :=
    (SimpleGraph.hasse_adj).mpr (Or.inl (bot_covBy_iff.mpr hs₂_atom))
  have hmem₃ : s₃ ∈ (SimpleGraph.hasse (Subgroup (Equiv.Perm (Fin 3)))).neighborSet ⊥ :=
    (SimpleGraph.hasse_adj).mpr (Or.inl (bot_covBy_iff.mpr hs₃_atom))
  classical
  let _ := Fintype.ofFinite ((SimpleGraph.hasse (Subgroup (Equiv.Perm (Fin 3)))).neighborSet ⊥)
  let f : Fin 3 → (SimpleGraph.hasse (Subgroup (Equiv.Perm (Fin 3)))).neighborSet ⊥ := fun i ↦
    match i with
    | 0 => ⟨s₁, hmem₁⟩
    | 1 => ⟨s₂, hmem₂⟩
    | 2 => ⟨s₃, hmem₃⟩
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij
    · rfl
    · exact absurd (congrArg Subtype.val hij) hs₁₂
    · exact absurd (congrArg Subtype.val hij) hs₁₃
    · exact absurd (congrArg Subtype.val hij).symm hs₁₂
    · rfl
    · exact absurd (congrArg Subtype.val hij) hs₂₃
    · exact absurd (congrArg Subtype.val hij).symm hs₁₃
    · exact absurd (congrArg Subtype.val hij).symm hs₂₃
    · rfl
  have hbot_ge : 3 ≤ delta (Equiv.Perm (Fin 3)) ⊥ := by
    rw [delta_def, Nat.card_eq_fintype_card]
    simpa using Fintype.card_le_of_injective f hinj
  have heq : delta (Equiv.Perm (Fin 3)) ⊥ = delta (Equiv.Perm (Fin 3)) A :=
    (hd ⊥).trans (hd A).symm
  omega

end ConcreteWitnesses

end Papers.arxiv_2504_11480
