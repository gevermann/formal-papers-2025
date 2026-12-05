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
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2504_11480.CyclicAndElemAbelian
public import Papers.arxiv_2504_11480.OddMinimalClaim
public import Papers.arxiv_2504_11480.SubgroupGraph

import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Quotient 2-Group and Elementary Abelian Sylow 2-Subgroup (Claims 3 and 4)

This module formalizes Claims 3 and 4 of Andrea Lucchini's
proof:

1. **Claim 3**: For $N = \mathrm{oddMinimalClosure}(G)$, we have
   $\delta_1(G, N) = \alpha(N)$, $\alpha(G) = \alpha(N) + \alpha_2(G)$, and hence
   $\delta_2(G, N) = \alpha_2(G)$. Since $A \mapsto N \sqcup A$ injects subgroups of order $2$ into
   upper covers $N \lessdot H$, every upper cover of $N$ has index $2$ over $N$, and consequently
   $G / N$ is a $2$-group.
2. **Claim 4**: Every Sylow $2$-subgroup $Q$ of $G$ satisfies $N \sqcup Q = G$
   and $N \cap Q = \{1\}$. Letting $F = \Phi(Q)$ be the Frattini subgroup of $Q$, the
   $t = \delta_1(Q)$ minimal subgroups of $Q / F$ lift to $t$ upper covers of $F$ inside $Q$, while
   each of the $u = \delta_2(Q)$ upper covers $H_i$ of $Q$ yields a minimal $Q$-normalized subgroup
   $M_i = H_i \cap N$ and a minimal $F$-normalized subgroup $T_i \le M_i$ giving $u$ distinct upper
   covers $F T_i \not\le Q$ of $F$. Regularity $\delta(Q) = \delta(F)$ forces $\delta_1(F) = 0$,
   so $F = \{1\}$ and $Q$ is an elementary abelian $2$-group.

## Main declarations

- `Papers.arxiv_2504_11480.delta₁_oddMinimalClosure_eq`,
  `Papers.arxiv_2504_11480.alpha_eq_alpha_oddMinimalClosure_add_alphaP_two`,
  `Papers.arxiv_2504_11480.delta₂_oddMinimalClosure_eq_alphaP_two`,
  `Papers.arxiv_2504_11480.index_subgroupOf_eq_two_of_covBy_oddMinimalClosure`,
  `Papers.arxiv_2504_11480.quotient_oddMinimalClosure_isPGroup_two`: Claim 3.
- `Papers.arxiv_2504_11480.oddMinimalClosure_sup_sylow_two_eq_top`,
  `Papers.arxiv_2504_11480.oddMinimalClosure_inf_sylow_two_eq_bot`,
  `Papers.arxiv_2504_11480.delta₁_sylow_two_eq_alpha_quotient_frattini`,
  `Papers.arxiv_2504_11480.sylow_two_isElementaryAbelian`: Claim 4.

## Source correspondence

`main.tex` (`arXiv:2504.11480`):
- `main.tex:174-181`: Claim 3: $G / N$ is a $2$-group.
- `main.tex:183-189`: Claim 4: a Sylow $2$-subgroup $Q$ of $G$ is elementary
  abelian (note `main.tex:188` prints $\delta_1(F) = 1$ as a minor typographical slip for
  $\delta_1(F) = 0$, while the deduction $F = \{1\}$ is exact).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_11480

open Subgroup

/-! ### 1. Lattice and Normalizer Helpers -/

section Helpers

private lemma mem_sup_of_le_normalizer {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H ≤ Subgroup.normalizer (K : Set G)) {x : G} :
    x ∈ H ⊔ K ↔ ∃ h ∈ H, ∃ k ∈ K, h * k = x := by
  let S : Subgroup G :=
    { carrier := {y : G | ∃ h ∈ H, ∃ k ∈ K, h * k = y}
      one_mem' := ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨h₁, hh₁, k₁, hk₁, rfl⟩ ⟨h₂, hh₂, k₂, hk₂, rfl⟩
        have hk₁' : h₂⁻¹ * k₁ * h₂ ∈ K := by
          have hmem := hHK (H.inv_mem hh₂)
          have hconj := (Subgroup.mem_normalizer_iff.mp hmem k₁).mp hk₁
          simpa [inv_inv] using hconj
        refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, (h₂⁻¹ * k₁ * h₂) * k₂, K.mul_mem hk₁' hk₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨h, hh, k, hk, rfl⟩
        have hk' : h * k⁻¹ * h⁻¹ ∈ K :=
          (Subgroup.mem_normalizer_iff.mp (hHK hh) k⁻¹).mp (K.inv_mem hk)
        refine ⟨h⁻¹, H.inv_mem hh, h * k⁻¹ * h⁻¹, hk', ?_⟩
        group }
  have hle : H ⊔ K ≤ S := sup_le
    (fun h hh ↦ ⟨h, hh, 1, K.one_mem, mul_one h⟩)
    (fun k hk ↦ ⟨1, H.one_mem, k, hk, one_mul k⟩)
  refine ⟨fun hx ↦ hle hx, ?_⟩
  rintro ⟨h, hh, k, hk, rfl⟩
  exact (H ⊔ K).mul_mem (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hk)

private lemma comap_mk'_covBy_iff {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {K₁ K₂ : Subgroup (G ⧸ N)} :
    K₁ ⋖ K₂ ↔
      K₁.comap (QuotientGroup.mk' N) ⋖ K₂.comap (QuotientGroup.mk' N) := by
  rw [covBy_iff_lt_and_eq_or_eq, covBy_iff_lt_and_eq_or_eq]
  have hsurj : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective N
  have hmono : ∀ {A B : Subgroup (G ⧸ N)},
      A.comap (QuotientGroup.mk' N) ≤ B.comap (QuotientGroup.mk' N) ↔ A ≤ B :=
    fun {A B} ↦ Subgroup.comap_le_comap_of_surjective hsurj (K := A) (L := B)
  have hlt_iff : K₁ < K₂ ↔
      K₁.comap (QuotientGroup.mk' N) < K₂.comap (QuotientGroup.mk' N) := by
    simp only [lt_iff_le_not_ge, hmono]
  refine and_congr hlt_iff ⟨fun h C hC₁ hC₂ ↦ ?_, fun h L hL₁ hL₂ ↦ ?_⟩
  · have hNC : N ≤ C := (QuotientGroup.le_comap_mk' N K₁).trans hC₁
    have hL₁ : K₁ ≤ C.map (QuotientGroup.mk' N) := by
      have hmap := Subgroup.map_mono (f := QuotientGroup.mk' N) hC₁
      rwa [Subgroup.map_comap_eq_self_of_surjective hsurj] at hmap
    have hL₂ : C.map (QuotientGroup.mk' N) ≤ K₂ := by
      have hmap := Subgroup.map_mono (f := QuotientGroup.mk' N) hC₂
      rwa [Subgroup.map_comap_eq_self_of_surjective hsurj] at hmap
    rcases h (C.map (QuotientGroup.mk' N)) hL₁ hL₂ with hEq | hEq
    · left
      have hc := congrArg (Subgroup.comap (QuotientGroup.mk' N)) hEq
      rwa [QuotientGroup.comap_map_mk', sup_eq_right.mpr hNC] at hc
    · right
      have hc := congrArg (Subgroup.comap (QuotientGroup.mk' N)) hEq
      rwa [QuotientGroup.comap_map_mk', sup_eq_right.mpr hNC] at hc
  · rcases h (L.comap (QuotientGroup.mk' N)) (Subgroup.comap_mono hL₁)
        (Subgroup.comap_mono hL₂) with hEq | hEq
    · left
      have hm := congrArg (Subgroup.map (QuotientGroup.mk' N)) hEq
      rwa [Subgroup.map_comap_eq_self_of_surjective hsurj,
        Subgroup.map_comap_eq_self_of_surjective hsurj] at hm
    · right
      have hm := congrArg (Subgroup.map (QuotientGroup.mk' N)) hEq
      rwa [Subgroup.map_comap_eq_self_of_surjective hsurj,
        Subgroup.map_comap_eq_self_of_surjective hsurj] at hm

private lemma map_subtype_covBy_iff {G : Type*} [Group G] {H : Subgroup G} {K₁ K₂ : Subgroup H} :
    K₁ ⋖ K₂ ↔ K₁.map H.subtype ⋖ K₂.map H.subtype := by
  rw [covBy_iff_lt_and_eq_or_eq, covBy_iff_lt_and_eq_or_eq]
  have hmono : ∀ {A B : Subgroup H}, A.map H.subtype ≤ B.map H.subtype ↔ A ≤ B :=
    fun {A B} ↦ Subgroup.map_le_map_iff_of_injective H.subtype_injective
  have hlt_iff : K₁ < K₂ ↔ K₁.map H.subtype < K₂.map H.subtype := by
    simp only [lt_iff_le_not_ge, hmono]
  refine and_congr hlt_iff ⟨fun h C hC₁ hC₂ ↦ ?_, fun h L hL₁ hL₂ ↦ ?_⟩
  · have hCH : C ≤ H := hC₂.trans (Subgroup.map_subtype_le K₂)
    have hL₁ : K₁ ≤ C.subgroupOf H := by
      intro x hx
      exact Subgroup.mem_subgroupOf.mpr (hC₁ ⟨x, hx, rfl⟩)
    have hL₂ : C.subgroupOf H ≤ K₂ := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := hC₂ (Subgroup.mem_subgroupOf.mp hx)
      have heq : y = x := H.subtype_injective hyx
      exact heq ▸ hy
    rcases h (C.subgroupOf H) hL₁ hL₂ with hEq | hEq
    · left
      have hm := congrArg (Subgroup.map H.subtype) hEq
      rwa [Subgroup.map_subgroupOf_eq_of_le hCH] at hm
    · right
      have hm := congrArg (Subgroup.map H.subtype) hEq
      rwa [Subgroup.map_subgroupOf_eq_of_le hCH] at hm
  · rcases h (L.map H.subtype) (Subgroup.map_mono hL₁) (Subgroup.map_mono hL₂) with hEq | hEq
    · left
      exact Subgroup.map_injective H.subtype_injective hEq
    · right
      exact Subgroup.map_injective H.subtype_injective hEq

end Helpers

/-! ### 2. Claim 3: $G / N$ is a $2$-Group -/

section ClaimThree

/-- When $\Gamma(G)$ is regular, $\delta_1(G, N) = \alpha(N)$ for
$N = \mathrm{oddMinimalClosure}(G)$. -/
theorem delta₁_oddMinimalClosure_eq {G : Type*} [Group G] [Finite G]
    (hreg : IsRegularSubgroupGraph G) :
    delta₁ G (oddMinimalClosure G) = alpha (oddMinimalClosure G) := by
  have : IsMulCommutative (oddMinimalClosure G) := oddMinimalClosure_isMulCommutative hreg
  have hsy : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p (oddMinimalClosure G)),
      Group.IsElementaryAbelianPGroup p P :=
    fun p _ P ↦ oddMinimalClosure_sylow_isElementaryAbelian hreg P
  have h1 : delta₁ G (oddMinimalClosure G) =
      Nat.card {M : Subgroup (oddMinimalClosure G) | IsCoatom M} :=
    delta₁_eq_natCard_isCoatom (oddMinimalClosure G)
  have h2 : Nat.card {M : Subgroup (oddMinimalClosure G) | IsCoatom M} =
      delta₁ (oddMinimalClosure G) ⊤ := by
    rw [delta₁_def]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ covBy_top_iff).symm
  rw [h1, h2]
  exact delta₁_top_eq_alpha_of_isMulCommutative_of_sylow_isElemAbelian hsy

/-- When $\Gamma(G)$ is regular, $\alpha(G) = \alpha(N) + \alpha_2(G)$ for
$N = \mathrm{oddMinimalClosure}(G)$. -/
theorem alpha_eq_alpha_oddMinimalClosure_add_alphaP_two {G : Type*} [Group G] [Finite G]
    (hreg : IsRegularSubgroupGraph G) :
    alpha G = alpha (oddMinimalClosure G) + alphaP G 2 := by
  let N := oddMinimalClosure G
  have hN_odd : Odd (Nat.card N) := odd_natCard_oddMinimalClosure hreg
  have hsub_atom : ∀ {A : Subgroup G}, IsAtom A → (hle : A ≤ N) →
      IsAtom (A.subgroupOf N) := by
    intro A hA hle
    have hp : (Nat.card A).Prime := isAtom_iff_prime_natCard.mp hA
    rw [isAtom_iff_prime_natCard,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
    exact hp
  have hmap_atom : ∀ {B : Subgroup N}, IsAtom B → IsAtom (B.map N.subtype) := by
    intro B hB
    have hp : (Nat.card B).Prime := isAtom_iff_prime_natCard.mp hB
    rw [isAtom_iff_prime_natCard,
      Nat.card_congr (Subgroup.equivMapOfInjective B N.subtype
        N.subtype_injective).symm.toEquiv]
    exact hp
  have hmap_ne2 : ∀ {B : Subgroup N}, IsAtom B → Nat.card (B.map N.subtype) ≠ 2 := by
    intro B _ h2
    have hdvd : Nat.card (B.map N.subtype) ∣ Nat.card N :=
      Subgroup.card_dvd_of_le (Subgroup.map_subtype_le B)
    rw [h2] at hdvd
    exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd)) hN_odd
  let e : {A : Subgroup G // IsAtom A} ≃
      {B : Subgroup N // IsAtom B} ⊕ {A : Subgroup G // Nat.card A = 2} :=
    { toFun := fun ⟨A, hA⟩ ↦
        if h2 : Nat.card A = 2 then Sum.inr ⟨A, h2⟩
        else Sum.inl ⟨A.subgroupOf N, by
          have hp : (Nat.card A).Prime := isAtom_iff_prime_natCard.mp hA
          have hodd : Odd (Nat.card A) := hp.odd_of_ne_two h2
          exact hsub_atom hA (le_oddMinimalClosure hA hodd)⟩
      invFun := Sum.elim
        (fun ⟨B, hB⟩ ↦ ⟨B.map N.subtype, hmap_atom hB⟩)
        (fun ⟨A, h2⟩ ↦ ⟨A, isAtom_iff_prime_natCard.mpr (h2 ▸ Nat.prime_two)⟩)
      left_inv := fun ⟨A, hA⟩ ↦ by
        dsimp only
        split_ifs with h2
        · rfl
        · ext1
          have hp : (Nat.card A).Prime := isAtom_iff_prime_natCard.mp hA
          have hle : A ≤ N := le_oddMinimalClosure hA (hp.odd_of_ne_two h2)
          exact Subgroup.map_subgroupOf_eq_of_le hle
      right_inv := by
        rintro (⟨B, hB⟩ | ⟨A, h2⟩)
        · have hne : Nat.card (B.map N.subtype) ≠ 2 := hmap_ne2 hB
          simp only [Sum.elim_inl, hne, ↓reduceDIte]
          congr 1
          ext ⟨x, hxN⟩
          simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subgroup.coe_subtype,
            Subtype.exists]
          exact ⟨fun ⟨_, _, hyB, hyx⟩ ↦ by subst hyx; exact hyB,
            fun hxB ↦ ⟨x, hxN, hxB, rfl⟩⟩
        · simp only [Sum.elim_inr, h2, ↓reduceDIte] }
  rw [alpha_def, alpha_def, alphaP_def, Nat.card_congr e, Nat.card_sum]

/-- When $\Gamma(G)$ is regular, $\delta_2(G, N) = \alpha_2(G)$ for
$N = \mathrm{oddMinimalClosure}(G)$. -/
theorem delta₂_oddMinimalClosure_eq_alphaP_two {G : Type*} [Group G] [Finite G]
    (hreg : IsRegularSubgroupGraph G) :
    delta₂ G (oddMinimalClosure G) = alphaP G 2 := by
  have hregN : delta G (oddMinimalClosure G) = alpha G :=
    isRegularSubgroupGraph_iff_forall_delta_eq_alpha.mp hreg (oddMinimalClosure G)
  rw [delta_eq_delta₁_add_delta₂, delta₁_oddMinimalClosure_eq hreg,
    alpha_eq_alpha_oddMinimalClosure_add_alphaP_two hreg] at hregN
  omega

/-- Every upper cover $H$ of $N = \mathrm{oddMinimalClosure}(G)$ has index $[H : N] = 2$. -/
theorem index_subgroupOf_eq_two_of_covBy_oddMinimalClosure {G : Type*} [Group G] [Finite G]
    (hreg : IsRegularSubgroupGraph G) {H : Subgroup G} (hNH : oddMinimalClosure G ⋖ H) :
    ((oddMinimalClosure G).subgroupOf H).index = 2 := by
  let N := oddMinimalClosure G
  have hN_norm : N.Normal := oddMinimalClosure_normal
  have hN_odd : Odd (Nat.card N) := odd_natCard_oddMinimalClosure hreg
  have hidx_sup : ∀ A : Subgroup G, Nat.card A = 2 →
      (N.subgroupOf (N ⊔ A)).index = 2 ∧ N ⋖ N ⊔ A := by
    intro A hA
    have hdisj : N ⊓ A = ⊥ := by
      refine eq_bot_iff.mpr fun x ⟨hxN, hxA⟩ ↦ ?_
      have hx_ord_odd : Odd (orderOf x) := hN_odd.of_dvd_nat (Subgroup.orderOf_dvd_natCard N hxN)
      have hx_ord_dvd : orderOf x ∣ 2 := hA ▸ Subgroup.orderOf_dvd_natCard A hxA
      rcases Nat.prime_two.eq_one_or_self_of_dvd (orderOf x) hx_ord_dvd with h1 | h2
      · exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp h1)
      · exact False.elim ((h2 ▸ Nat.not_odd_iff_even.mpr even_two) hx_ord_odd)
    have hsub_bot : N.subgroupOf A = ⊥ := by
      ext ⟨a, ha⟩
      simp only [Subgroup.mem_subgroupOf, Subgroup.mem_bot]
      refine ⟨fun haN ↦ Subtype.ext (Subgroup.mem_bot.mp (hdisj ▸ ⟨haN, ha⟩)), fun ha1 ↦ ?_⟩
      have ha_eq : a = 1 := congrArg Subtype.val ha1
      exact ha_eq ▸ N.one_mem
    have hidxA : (N.subgroupOf (A ⊔ N)).index = 2 := by
      rw [Subgroup.index_eq_card,
        Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalQuotient A N).symm.toEquiv,
        ← Subgroup.index_eq_card]
      have hcard_sub : Nat.card (N.subgroupOf A) = 1 := by rw [hsub_bot, Subgroup.card_bot]
      have hmul := (N.subgroupOf A).card_mul_index
      rw [hcard_sub, one_mul, hA] at hmul
      exact hmul
    have hcovAN : N ⋖ A ⊔ N :=
      covBy_of_le_of_prime_index_subgroupOf le_sup_right (by rw [hidxA]; exact Nat.prime_two)
    rw [sup_comm A N] at hidxA hcovAN
    exact ⟨hidxA, hcovAN⟩
  let f : {A : Subgroup G // Nat.card A = 2} → {K : Subgroup G // N ⋖ K} := fun ⟨A, hA⟩ ↦
    ⟨N ⊔ A, (hidx_sup A hA).2⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ hEq
    have hsup_eq : N ⊔ A₁ = N ⊔ A₂ := congrArg Subtype.val hEq
    have hle₁₂ : A₁ ≤ A₂ := by
      intro a₁ ha₁
      have ha₁_mem : a₁ ∈ N ⊔ A₂ := hsup_eq ▸ Subgroup.mem_sup_right ha₁
      obtain ⟨n, hn, a₂, ha₂, hna⟩ :=
        (@Subgroup.mem_sup_of_normal_left _ _ N A₂ hN_norm a₁).mp ha₁_mem
      have hcent : N ≤ Subgroup.centralizer (A₂ : Set G) :=
        oddMinimalClosure_le_centralizer_of_natCard_eq_two hreg hA₂
      have hcomm : Commute n a₂ := (Subgroup.mem_centralizer_iff.mp (hcent hn) a₂ ha₂).symm
      have ha₁_sq : a₁ ^ 2 = 1 := by
        have hpow : (⟨a₁, ha₁⟩ : A₁) ^ 2 = 1 := hA₁ ▸ pow_card_eq_one'
        simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hpow
      have ha₂_sq : a₂ ^ 2 = 1 := by
        have hpow : (⟨a₂, ha₂⟩ : A₂) ^ 2 = 1 := hA₂ ▸ pow_card_eq_one'
        simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hpow
      have hn_sq : n ^ 2 = 1 := by
        calc n ^ 2 = n ^ 2 * a₂ ^ 2 := by rw [ha₂_sq, mul_one]
          _ = (n * a₂) ^ 2 := (hcomm.mul_pow 2).symm
          _ = a₁ ^ 2 := by rw [hna]
          _ = 1 := ha₁_sq
      have hn_ord_dvd : orderOf n ∣ 2 := orderOf_dvd_of_pow_eq_one hn_sq
      have hn_ord_odd : Odd (orderOf n) := hN_odd.of_dvd_nat (Subgroup.orderOf_dvd_natCard N hn)
      have hn1 : n = 1 := by
        rcases Nat.prime_two.eq_one_or_self_of_dvd (orderOf n) hn_ord_dvd with h1 | h2
        · exact orderOf_eq_one_iff.mp h1
        · exact False.elim ((h2 ▸ Nat.not_odd_iff_even.mpr even_two) hn_ord_odd)
      rw [← hna, hn1, one_mul]
      exact ha₂
    have hcard_eq : Nat.card A₁ = Nat.card A₂ := hA₁.trans hA₂.symm
    exact Subtype.ext (Subgroup.eq_of_le_of_card_ge hle₁₂ hcard_eq.ge)
  let _ := Fintype.ofFinite {A : Subgroup G // Nat.card A = 2}
  let _ := Fintype.ofFinite {K : Subgroup G // N ⋖ K}
  have hcard_eq : Fintype.card {A : Subgroup G // Nat.card A = 2} =
      Fintype.card {K : Subgroup G // N ⋖ K} := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← alphaP_def, ← delta₂_def]
    exact (delta₂_oddMinimalClosure_eq_alphaP_two hreg).symm
  have hf_surj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩).2
  obtain ⟨⟨A, hA⟩, hHA⟩ := hf_surj ⟨H, hNH⟩
  have hHeq : N ⊔ A = H := congrArg Subtype.val hHA
  rw [← hHeq]
  exact (hidx_sup A hA).1

/-- **Claim 3**: if $\Gamma(G)$ is regular, then $G / \mathrm{oddMinimalClosure}(G)$
is a $2$-group. -/
theorem quotient_oddMinimalClosure_isPGroup_two {G : Type*} [Group G] [Finite G]
    (hreg : IsRegularSubgroupGraph G) :
    IsPGroup 2 (G ⧸ oddMinimalClosure G) := by
  let N := oddMinimalClosure G
  have hN_norm : N.Normal := oddMinimalClosure_normal
  by_contra hnot
  rw [isPGroup_iff_primeFactors_card_subset (by decide : (2 : ℕ) ≠ 0), Nat.prime_two.primeFactors,
    Finset.subset_singleton_iff'] at hnot
  push Not at hnot
  rcases hnot with ⟨p, hp_mem, hp2⟩
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card' p (Nat.dvd_of_mem_primeFactors hp_mem)
  let K : Subgroup (G ⧸ N) := Subgroup.zpowers y
  have hK_card : Nat.card K = p := by rw [Nat.card_zpowers, hy_ord]
  have hK_atom : IsAtom K := isAtom_iff_prime_natCard.mpr (hK_card ▸ hp)
  let H : Subgroup G := K.comap (QuotientGroup.mk' N)
  have hN_cov_H : N ⋖ H := by
    have hbot : (⊥ : Subgroup (G ⧸ N)).comap (QuotientGroup.mk' N) = N := by
      ext g
      simp only [Subgroup.mem_comap, Subgroup.mem_bot, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
    rw [← hbot]
    exact (comap_mk'_covBy_iff N).mp (bot_covBy_iff.mpr hK_atom)
  let φ : H →* K :=
    { toFun := fun ⟨h, hh⟩ ↦ ⟨QuotientGroup.mk' N h, hh⟩
      map_one' := Subtype.ext (map_one (QuotientGroup.mk' N))
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul (QuotientGroup.mk' N) _ _) }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨k, hk⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N k
    exact ⟨⟨g, hk⟩, rfl⟩
  have hφ_ker : φ.ker = N.subgroupOf H := by
    ext ⟨h, hh⟩
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    change (⟨QuotientGroup.mk' N h, hh⟩ : K) = 1 ↔ h ∈ N
    rw [Subtype.ext_iff, OneMemClass.coe_one]
    dsimp only
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have hidx_eq : (N.subgroupOf H).index = p := by
    rw [← hφ_ker, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv, hK_card]
  exact hp2 (hidx_eq.symm.trans (index_subgroupOf_eq_two_of_covBy_oddMinimalClosure hreg hN_cov_H))

end ClaimThree

/-! ### 3. Claim 4: Sylow $2$-Subgroups are Elementary Abelian -/

section ClaimFour

/-- When $\Gamma(G)$ is regular and $Q$ is a Sylow $2$-subgroup of $G$,
$\mathrm{oddMinimalClosure}(G) \sqcup Q = \top$. -/
theorem oddMinimalClosure_sup_sylow_two_eq_top {G : Type*} [Group G] [Finite G]
    (hreg : IsRegularSubgroupGraph G) (Q : Sylow 2 G) :
    oddMinimalClosure G ⊔ (Q : Subgroup G) = ⊤ := by
  let N := oddMinimalClosure G
  have hN_norm : N.Normal := oddMinimalClosure_normal
  have h2_quot : IsPGroup 2 (G ⧸ N) := quotient_oddMinimalClosure_isPGroup_two hreg
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := h2_quot.exists_card_eq
  have hidx_dvd_pow : (N ⊔ (Q : Subgroup G)).index ∣ 2 ^ k := by
    have hdvd := Subgroup.index_dvd_of_le (le_sup_left : N ≤ N ⊔ (Q : Subgroup G))
    rwa [N.index_eq_card, hk] at hdvd
  have hidx_dvd_Q : (N ⊔ (Q : Subgroup G)).index ∣ (Q : Subgroup G).index :=
    Subgroup.index_dvd_of_le (le_sup_right : (Q : Subgroup G) ≤ N ⊔ (Q : Subgroup G))
  have hnot2 : ¬ 2 ∣ (N ⊔ (Q : Subgroup G)).index := fun h2 ↦
    Q.not_dvd_index (h2.trans hidx_dvd_Q)
  have hidx_one : (N ⊔ (Q : Subgroup G)).index = 1 := by
    obtain ⟨r, -, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hidx_dvd_pow
    rcases r with _ | r
    · exact hr_eq.trans (pow_zero 2)
    · exfalso
      apply hnot2
      rw [hr_eq]
      exact dvd_pow_self 2 (Nat.succ_ne_zero r)
  exact Subgroup.index_eq_one.mp hidx_one

/-- When $\Gamma(G)$ is regular and $Q$ is a Sylow $2$-subgroup of $G$,
$\mathrm{oddMinimalClosure}(G) \sqcap Q = \bot$. -/
theorem oddMinimalClosure_inf_sylow_two_eq_bot {G : Type*} [Group G] [Finite G]
    (hreg : IsRegularSubgroupGraph G) (Q : Sylow 2 G) :
    oddMinimalClosure G ⊓ (Q : Subgroup G) = ⊥ := by
  have hN_odd : Odd (Nat.card (oddMinimalClosure G)) := odd_natCard_oddMinimalClosure hreg
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := Q.isPGroup.exists_card_eq
  have hdvd_N : Nat.card (oddMinimalClosure G ⊓ (Q : Subgroup G) : Subgroup G) ∣
      Nat.card (oddMinimalClosure G) := Subgroup.card_dvd_of_le inf_le_left
  have hdvd_Q : Nat.card (oddMinimalClosure G ⊓ (Q : Subgroup G) : Subgroup G) ∣ 2 ^ k :=
    hk ▸ Subgroup.card_dvd_of_le inf_le_right
  obtain ⟨r, -, hr_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_Q
  rcases r with _ | r
  · exact Subgroup.card_eq_one.mp (hr_eq.trans (pow_zero 2))
  · exfalso
    have h2 : 2 ∣ Nat.card (oddMinimalClosure G) :=
      (dvd_pow_self 2 (Nat.succ_ne_zero r)).trans (hr_eq.symm ▸ hdvd_N)
    exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2)) hN_odd

/-- For any finite $2$-group $Q \le G$, $\delta_1(G, Q) = \alpha(Q / \Phi(Q))$ and equals the
number of subgroups $K \le Q$ covering $\Phi(Q)$. -/
theorem delta₁_sylow_two_eq_alpha_quotient_frattini {G : Type*} [Group G] [Finite G]
    (Q : Sylow 2 G) :
    delta₁ G (Q : Subgroup G) = alpha (Q ⧸ frattini Q) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hElem : Group.IsElementaryAbelianPGroup 2 (Q ⧸ frattini Q) :=
    Q.isPGroup.isElementaryAbelianPGroup_quotient_frattini
  have h1 : delta₁ G (Q : Subgroup G) = Nat.card {M : Subgroup Q // IsCoatom M} := by
    rw [delta₁_eq_natCard_isCoatom (Q : Subgroup G)]
    rfl
  have hsurj : Function.Surjective (QuotientGroup.mk' (frattini Q)) :=
    QuotientGroup.mk'_surjective (frattini Q)
  let e : {M : Subgroup Q // IsCoatom M} ≃
      {K : Subgroup (Q ⧸ frattini Q) // IsCoatom K} :=
    { toFun := fun ⟨M, hM⟩ ↦ ⟨M.map (QuotientGroup.mk' (frattini Q)), by
        rw [← covBy_top_iff]
        have htop : (⊤ : Subgroup (Q ⧸ frattini Q)).comap (QuotientGroup.mk' (frattini Q)) =
            ⊤ := by
          ext x; simp
        have hcomap : (M.map (QuotientGroup.mk' (frattini Q))).comap
            (QuotientGroup.mk' (frattini Q)) = M := by
          rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr (frattini_le_coatom hM)]
        rw [comap_mk'_covBy_iff (frattini Q), hcomap, htop, covBy_top_iff]
        exact hM⟩
      invFun := fun ⟨K, hK⟩ ↦ ⟨K.comap (QuotientGroup.mk' (frattini Q)), by
        rw [← covBy_top_iff]
        have htop : (⊤ : Subgroup (Q ⧸ frattini Q)).comap (QuotientGroup.mk' (frattini Q)) =
            ⊤ := by
          ext x; simp
        rw [← htop, ← comap_mk'_covBy_iff (frattini Q), covBy_top_iff]
        exact hK⟩
      left_inv := fun ⟨M, hM⟩ ↦ Subtype.ext <| by
        dsimp only
        rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr (frattini_le_coatom hM)]
      right_inv := fun ⟨K, _⟩ ↦ Subtype.ext <| by
        dsimp only
        exact Subgroup.map_comap_eq_self_of_surjective hsurj K }
  have h2 : Nat.card {K : Subgroup (Q ⧸ frattini Q) // IsCoatom K} =
      delta₁ (Q ⧸ frattini Q) ⊤ := by
    rw [delta₁_def]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ covBy_top_iff).symm
  rw [h1, Nat.card_congr e, h2]
  exact delta₁_top_eq_alpha_of_isElementaryAbelian Nat.prime_two hElem

private lemma isMinimal_inf_oddMinimalClosure_of_sylow_covBy {G : Type*} [Group G] [Finite G]
    (hreg : IsRegularSubgroupGraph G) (Q : Sylow 2 G) {H : Subgroup G}
    (hQH : (Q : Subgroup G) ⋖ H) :
    (Q : Subgroup G) ⊔ (H ⊓ oddMinimalClosure G) = H ∧
      ⊥ < H ⊓ oddMinimalClosure G ∧
      (Q : Subgroup G) ≤ Subgroup.normalizer ((H ⊓ oddMinimalClosure G : Subgroup G) : Set G) ∧
      ∀ M' : Subgroup G, ⊥ < M' → M' ≤ H ⊓ oddMinimalClosure G →
        (Q : Subgroup G) ≤ Subgroup.normalizer (M' : Set G) → M' = H ⊓ oddMinimalClosure G := by
  let N := oddMinimalClosure G
  let M := H ⊓ N
  have hN_norm : N.Normal := oddMinimalClosure_normal
  have hsup_top : N ⊔ (Q : Subgroup G) = ⊤ := oddMinimalClosure_sup_sylow_two_eq_top hreg Q
  have hinf_bot : N ⊓ (Q : Subgroup G) = ⊥ := oddMinimalClosure_inf_sylow_two_eq_bot hreg Q
  have hH_eq : (Q : Subgroup G) ⊔ M = H := by
    refine le_antisymm (sup_le hQH.le inf_le_left) fun h hh ↦ ?_
    have hmem : h ∈ (Q : Subgroup G) ⊔ N := by
      rw [sup_comm, hsup_top]
      exact Subgroup.mem_top h
    obtain ⟨q, hq, n, hn, rfl⟩ :=
      (@Subgroup.mem_sup_of_normal_right _ _ (Q : Subgroup G) N hN_norm _).mp hmem
    have hnH : n ∈ H := by
      have hqH : q ∈ H := hQH.le hq
      simpa using H.mul_mem (H.inv_mem hqH) hh
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hq) (Subgroup.mem_sup_right ⟨hnH, hn⟩)
  have hM_pos : ⊥ < M := by
    refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
    have hQH_eq : (Q : Subgroup G) = H := by
      rw [← hH_eq, ← hbot, sup_bot_eq]
    exact hQH.ne hQH_eq
  have hQ_norm : (Q : Subgroup G) ≤ Subgroup.normalizer (M : Set G) := by
    intro q hq
    rw [Subgroup.mem_normalizer_iff]
    intro m
    constructor
    · rintro ⟨hmH, hmN⟩
      exact ⟨H.mul_mem (H.mul_mem (hQH.le hq) hmH) (H.inv_mem (hQH.le hq)),
        hN_norm.conj_mem m hmN q⟩
    · rintro ⟨hmH, hmN⟩
      have hm_eq : m = q⁻¹ * (q * m * q⁻¹) * q := by group
      rw [hm_eq]
      refine ⟨H.mul_mem (H.mul_mem (H.inv_mem (hQH.le hq)) hmH) (hQH.le hq), ?_⟩
      have hc := hN_norm.conj_mem (q * m * q⁻¹) hmN q⁻¹
      rwa [inv_inv] at hc
  refine ⟨hH_eq, hM_pos, hQ_norm, fun M' hM'_pos hM'_le hQ_norm' ↦ ?_⟩
  have hQM'_le : (Q : Subgroup G) ⊔ M' ≤ H :=
    sup_le hQH.le (hM'_le.trans inf_le_left)
  rcases hQH.eq_or_eq le_sup_left hQM'_le with hEq | hEq
  · exfalso
    have hM'_le_Q : M' ≤ (Q : Subgroup G) := le_sup_right.trans hEq.le
    have hM'_bot : M' ≤ ⊥ :=
      hinf_bot ▸ le_inf (hM'_le.trans inf_le_right) hM'_le_Q
    exact hM'_pos.ne' (le_antisymm hM'_bot bot_le)
  · refine le_antisymm hM'_le fun m hmM ↦ ?_
    have hm_sup : m ∈ (Q : Subgroup G) ⊔ M' := by
      rw [hEq, ← hH_eq]
      exact Subgroup.mem_sup_right hmM
    obtain ⟨q, hq, m', hm', hqm⟩ := (mem_sup_of_le_normalizer hQ_norm').mp hm_sup
    have hqN : q ∈ N := by
      have hmN : m ∈ N := hmM.2
      have hm'N : m' ∈ N := (hM'_le hm').2
      have hq_eq : q = m * m'⁻¹ := eq_mul_inv_of_mul_eq hqm
      rw [hq_eq]
      exact N.mul_mem hmN (N.inv_mem hm'N)
    have hq1 : q = 1 := Subgroup.mem_bot.mp (hinf_bot ▸ Subgroup.mem_inf.mpr ⟨hqN, hq⟩)
    rw [← hqm, hq1, one_mul]
    exact hm'

private lemma exists_minimal_covBy_sup_of_sylow_covBy {G : Type*} [Group G] [Finite G]
    (hreg : IsRegularSubgroupGraph G) (Q : Sylow 2 G) {H : Subgroup G}
    (hQH : (Q : Subgroup G) ⋖ H) :
    ∃ T : Subgroup G, ⊥ < T ∧ T ≤ H ⊓ oddMinimalClosure G ∧
      (frattini Q).map (Q : Subgroup G).subtype ≤ Subgroup.normalizer (T : Set G) ∧
      (frattini Q).map (Q : Subgroup G).subtype ⋖
        (frattini Q).map (Q : Subgroup G).subtype ⊔ T := by
  classical
  let _ := Fintype.ofFinite (Subgroup G)
  let N := oddMinimalClosure G
  let F := (frattini Q).map (Q : Subgroup G).subtype
  have hFQ : F ≤ (Q : Subgroup G) := Subgroup.map_subtype_le (frattini Q)
  have hinf_bot : N ⊓ (Q : Subgroup G) = ⊥ := oddMinimalClosure_inf_sylow_two_eq_bot hreg Q
  obtain ⟨_, hM_pos, hQ_norm, _⟩ := isMinimal_inf_oddMinimalClosure_of_sylow_covBy hreg Q hQH
  have hF_norm_M : F ≤ Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G) :=
    hFQ.trans hQ_norm
  let ℱ : Finset (Subgroup G) := Finset.univ.filter fun T : Subgroup G ↦
    ⊥ < T ∧ T ≤ H ⊓ N ∧ F ≤ Subgroup.normalizer (T : Set G)
  have hM_mem : H ⊓ N ∈ ℱ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM_pos, le_rfl, hF_norm_M⟩
  obtain ⟨T, hT_mem, hT_min⟩ :=
    ℱ.exists_min_image (fun T : Subgroup G ↦ Nat.card T) ⟨H ⊓ N, hM_mem⟩
  obtain ⟨hT_pos, hT_le, hF_norm_T⟩ := (Finset.mem_filter.mp hT_mem).2
  refine ⟨T, hT_pos, hT_le, hF_norm_T, ?_⟩
  have hT_not_le_F : ¬ T ≤ F := fun hTF ↦ by
    have hbot : T ≤ ⊥ := hinf_bot ▸ le_inf (hT_le.trans inf_le_right) (hTF.trans hFQ)
    exact hT_pos.ne' (le_antisymm hbot bot_le)
  have hF_lt : F < F ⊔ T := lt_of_le_of_ne le_sup_left fun hEq ↦
    hT_not_le_F (le_sup_right.trans hEq.symm.le)
  refine covBy_iff_lt_and_eq_or_eq.mpr ⟨hF_lt, fun L hFL hLFT ↦ ?_⟩
  rcases eq_or_ne L F with rfl | hLF
  · exact Or.inl rfl
  · right
    let T' := L ⊓ T
    have hL_eq : L = F ⊔ T' := by
      refine le_antisymm ?_ (sup_le hFL inf_le_left)
      intro x hxL
      obtain ⟨f, hf, t, ht, hft⟩ := (mem_sup_of_le_normalizer hF_norm_T).mp (hLFT hxL)
      have htL : t ∈ L := by
        have hfL : f ∈ L := hFL hf
        simpa [← hft] using L.mul_mem (L.inv_mem hfL) hxL
      rw [← hft]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hf) (Subgroup.mem_sup_right ⟨htL, ht⟩)
    have hT'_pos : ⊥ < T' := by
      refine lt_of_le_of_ne bot_le fun hbot ↦ ?_
      apply hLF
      rw [hL_eq, ← hbot, sup_bot_eq]
    have hF_norm_T' : F ≤ Subgroup.normalizer (T' : Set G) := by
      intro f hf
      rw [Subgroup.mem_normalizer_iff]
      intro t
      constructor
      · rintro ⟨htL, htT⟩
        exact ⟨L.mul_mem (L.mul_mem (hFL hf) htL) (L.inv_mem (hFL hf)),
          (Subgroup.mem_normalizer_iff.mp (hF_norm_T hf) t).mp htT⟩
      · rintro ⟨htL, htT⟩
        have ht_eq : t = f⁻¹ * (f * t * f⁻¹) * f := by group
        rw [ht_eq]
        have htT' :=
          (Subgroup.mem_normalizer_iff.mp (hF_norm_T (F.inv_mem hf)) (f * t * f⁻¹)).mp htT
        rw [inv_inv] at htT'
        exact ⟨L.mul_mem (L.mul_mem (L.inv_mem (hFL hf)) htL) (hFL hf), htT'⟩
    have hT'_mem : T' ∈ ℱ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'_pos, inf_le_right.trans hT_le, hF_norm_T'⟩
    have hcard_le : Nat.card T ≤ Nat.card T' := hT_min T' hT'_mem
    have hT'_eq : T' = T := Subgroup.eq_of_le_of_card_ge inf_le_right hcard_le
    rw [hL_eq, hT'_eq]

/-- **Claim 4**: if $\Gamma(G)$ is regular, then every Sylow $2$-subgroup $Q$
of $G$ is elementary abelian. -/
theorem sylow_two_isElementaryAbelian {G : Type*} [Group G] [Finite G]
    (hreg : IsRegularSubgroupGraph G) (Q : Sylow 2 G) :
    Group.IsElementaryAbelianPGroup 2 Q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := oddMinimalClosure G
  let F : Subgroup G := (frattini Q).map (Q : Subgroup G).subtype
  have hFQ : F ≤ (Q : Subgroup G) := Subgroup.map_subtype_le (frattini Q)
  have hinf_bot : N ⊓ (Q : Subgroup G) = ⊥ := oddMinimalClosure_inf_sylow_two_eq_bot hreg Q
  let S₁ := {K₀ : Subgroup Q // frattini Q ⋖ K₀}
  let S₂ := {H : Subgroup G // (Q : Subgroup G) ⋖ H}
  have hS₁_card : Nat.card S₁ = delta₁ G (Q : Subgroup G) := by
    let e : S₁ ≃ {A : Subgroup (Q ⧸ frattini Q) // IsAtom A} :=
      { toFun := fun ⟨K₀, hK₀⟩ ↦ ⟨K₀.map (QuotientGroup.mk' (frattini Q)), by
          rw [← bot_covBy_iff]
          have hbot : (⊥ : Subgroup (Q ⧸ frattini Q)).comap (QuotientGroup.mk' (frattini Q)) =
              frattini Q := by
            ext x
            simp only [Subgroup.mem_comap, Subgroup.mem_bot, QuotientGroup.mk'_apply,
              QuotientGroup.eq_one_iff]
          have hcomap : (K₀.map (QuotientGroup.mk' (frattini Q))).comap
              (QuotientGroup.mk' (frattini Q)) = K₀ := by
            rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hK₀.le]
          rwa [comap_mk'_covBy_iff (frattini Q), hbot, hcomap]⟩
        invFun := fun ⟨A, hA⟩ ↦ ⟨A.comap (QuotientGroup.mk' (frattini Q)), by
          have hbot : (⊥ : Subgroup (Q ⧸ frattini Q)).comap (QuotientGroup.mk' (frattini Q)) =
              frattini Q := by
            ext x
            simp only [Subgroup.mem_comap, Subgroup.mem_bot, QuotientGroup.mk'_apply,
              QuotientGroup.eq_one_iff]
          have hcov := (comap_mk'_covBy_iff (frattini Q)).mp (bot_covBy_iff.mpr hA)
          rwa [hbot] at hcov⟩
        left_inv := fun ⟨K₀, hK₀⟩ ↦ Subtype.ext <| by
          dsimp only
          rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hK₀.le]
        right_inv := fun ⟨A, _⟩ ↦ Subtype.ext <| by
          dsimp only
          exact Subgroup.map_comap_eq_self_of_surjective
            (QuotientGroup.mk'_surjective (frattini Q)) A }
    rw [delta₁_sylow_two_eq_alpha_quotient_frattini Q, alpha_def, Nat.card_congr e]
  have hT_ex : ∀ H : S₂, ∃ T : Subgroup G,
      ⊥ < T ∧ T ≤ H.1 ⊓ N ∧ F ≤ Subgroup.normalizer (T : Set G) ∧ F ⋖ F ⊔ T :=
    fun ⟨H, hQH⟩ ↦ exists_minimal_covBy_sup_of_sylow_covBy hreg Q hQH
  let T_of : S₂ → Subgroup G := fun H ↦ Classical.choose (hT_ex H)
  have hT_pos : ∀ H : S₂, ⊥ < T_of H := fun H ↦ (Classical.choose_spec (hT_ex H)).1
  have hT_le : ∀ H : S₂, T_of H ≤ H.1 ⊓ N := fun H ↦ (Classical.choose_spec (hT_ex H)).2.1
  have hT_norm : ∀ H : S₂, F ≤ Subgroup.normalizer (T_of H : Set G) :=
    fun H ↦ (Classical.choose_spec (hT_ex H)).2.2.1
  have hT_cov : ∀ H : S₂, F ⋖ F ⊔ T_of H := fun H ↦ (Classical.choose_spec (hT_ex H)).2.2.2
  have hM_disj : ∀ H₁ H₂ : S₂, H₁ ≠ H₂ → (H₁.1 ⊓ N) ⊓ (H₂.1 ⊓ N) = ⊥ := by
    rintro ⟨H₁, hQH₁⟩ ⟨H₂, hQH₂⟩ hne
    by_contra hbot
    have hpos : ⊥ < (H₁ ⊓ N) ⊓ (H₂ ⊓ N) := lt_of_le_of_ne bot_le (Ne.symm hbot)
    obtain ⟨hH₁_eq, _, hQ_norm₁, hmin₁⟩ :=
      isMinimal_inf_oddMinimalClosure_of_sylow_covBy hreg Q hQH₁
    obtain ⟨hH₂_eq, _, hQ_norm₂, hmin₂⟩ :=
      isMinimal_inf_oddMinimalClosure_of_sylow_covBy hreg Q hQH₂
    have hQ_norm_inf : (Q : Subgroup G) ≤
        Subgroup.normalizer (((H₁ ⊓ N) ⊓ (H₂ ⊓ N) : Subgroup G) : Set G) := by
      intro q hq
      rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · rintro ⟨hx₁, hx₂⟩
        exact ⟨(Subgroup.mem_normalizer_iff.mp (hQ_norm₁ hq) x).mp hx₁,
          (Subgroup.mem_normalizer_iff.mp (hQ_norm₂ hq) x).mp hx₂⟩
      · rintro ⟨hx₁, hx₂⟩
        exact ⟨(Subgroup.mem_normalizer_iff.mp (hQ_norm₁ hq) x).mpr hx₁,
          (Subgroup.mem_normalizer_iff.mp (hQ_norm₂ hq) x).mpr hx₂⟩
    have h1 := hmin₁ ((H₁ ⊓ N) ⊓ (H₂ ⊓ N)) hpos inf_le_left hQ_norm_inf
    have h2 := hmin₂ ((H₁ ⊓ N) ⊓ (H₂ ⊓ N)) hpos inf_le_right hQ_norm_inf
    have hM_eq : H₁ ⊓ N = H₂ ⊓ N := h1.symm.trans h2
    exact hne (Subtype.ext (by dsimp only; rw [← hH₁_eq, ← hH₂_eq, hM_eq]))
  let ψ : S₁ ⊕ S₂ → {K : Subgroup G // F ⋖ K} := Sum.elim
    (fun ⟨K₀, hK₀⟩ ↦ ⟨K₀.map (Q : Subgroup G).subtype, map_subtype_covBy_iff.mp hK₀⟩)
    (fun H ↦ ⟨F ⊔ T_of H, hT_cov H⟩)
  have hψ_inj : Function.Injective ψ := by
    rintro (⟨K₁, hK₁⟩ | H₁) (⟨K₂, hK₂⟩ | H₂) hEq
    · have hmap : K₁.map (Q : Subgroup G).subtype = K₂.map (Q : Subgroup G).subtype :=
        congrArg Subtype.val hEq
      exact congrArg Sum.inl
        (Subtype.ext (Subgroup.map_injective (Q : Subgroup G).subtype_injective hmap))
    · exfalso
      have hsup : K₁.map (Q : Subgroup G).subtype = F ⊔ T_of H₂ := congrArg Subtype.val hEq
      have hT_le_Q : T_of H₂ ≤ (Q : Subgroup G) :=
        le_sup_right.trans (hsup.symm.le.trans (Subgroup.map_subtype_le K₁))
      have hbot : T_of H₂ ≤ ⊥ :=
        hinf_bot ▸ le_inf ((hT_le H₂).trans inf_le_right) hT_le_Q
      exact (hT_pos H₂).ne' (le_antisymm hbot bot_le)
    · exfalso
      have hsup : F ⊔ T_of H₁ = K₂.map (Q : Subgroup G).subtype := congrArg Subtype.val hEq
      have hT_le_Q : T_of H₁ ≤ (Q : Subgroup G) :=
        le_sup_right.trans (hsup.le.trans (Subgroup.map_subtype_le K₂))
      have hbot : T_of H₁ ≤ ⊥ :=
        hinf_bot ▸ le_inf ((hT_le H₁).trans inf_le_right) hT_le_Q
      exact (hT_pos H₁).ne' (le_antisymm hbot bot_le)
    · by_contra hne
      have hne' : H₁ ≠ H₂ := fun h ↦ hne (congrArg Sum.inr h)
      have hsup : F ⊔ T_of H₁ = F ⊔ T_of H₂ := congrArg Subtype.val hEq
      obtain ⟨t₁, ht₁_mem, ht₁_ne⟩ : ∃ t₁ ∈ T_of H₁, t₁ ≠ (1 : G) := by
        by_contra hall
        push Not at hall
        apply (hT_pos H₁).ne'
        ext x
        exact ⟨fun hx ↦ Subgroup.mem_bot.mpr (hall x hx),
          fun hx ↦ (Subgroup.mem_bot.mp hx) ▸ (T_of H₁).one_mem⟩
      have ht₁_sup : t₁ ∈ F ⊔ T_of H₂ := hsup ▸ Subgroup.mem_sup_right ht₁_mem
      obtain ⟨f, hf, t₂, ht₂, hft⟩ := (mem_sup_of_le_normalizer (hT_norm H₂)).mp ht₁_sup
      have hfN : f ∈ N := by
        have ht₁N : t₁ ∈ N := ((hT_le H₁) ht₁_mem).2
        have ht₂N : t₂ ∈ N := ((hT_le H₂) ht₂).2
        have hf_eq : f = t₁ * t₂⁻¹ := eq_mul_inv_of_mul_eq hft
        rw [hf_eq]
        exact N.mul_mem ht₁N (N.inv_mem ht₂N)
      have hf1 : f = 1 := Subgroup.mem_bot.mp (hinf_bot ▸ Subgroup.mem_inf.mpr ⟨hfN, hFQ hf⟩)
      have ht₁_eq_t₂ : t₁ = t₂ := by rw [← hft, hf1, one_mul]
      have ht₁_inf : t₁ ∈ (H₁.1 ⊓ N) ⊓ (H₂.1 ⊓ N) :=
        ⟨(hT_le H₁) ht₁_mem, ht₁_eq_t₂ ▸ (hT_le H₂) ht₂⟩
      rw [hM_disj H₁ H₂ hne', Subgroup.mem_bot] at ht₁_inf
      exact ht₁_ne ht₁_inf
  let _ := Fintype.ofFinite (S₁ ⊕ S₂)
  let _ := Fintype.ofFinite {K : Subgroup G // F ⋖ K}
  have hle_card : Nat.card (S₁ ⊕ S₂) ≤ Nat.card {K : Subgroup G // F ⋖ K} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective ψ hψ_inj
  rw [Nat.card_sum, hS₁_card, ← delta₂_def, ← delta₂_def] at hle_card
  have hregQ : delta G (Q : Subgroup G) = delta G F :=
    (isRegularSubgroupGraph_iff_forall_delta_eq_alpha.mp hreg (Q : Subgroup G)).trans
      (isRegularSubgroupGraph_iff_forall_delta_eq_alpha.mp hreg F).symm
  rw [delta_eq_delta₁_add_delta₂, delta_eq_delta₁_add_delta₂] at hregQ
  have hF_delta1 : delta₁ G F = 0 := by omega
  have hF_bot : F = ⊥ := eq_bot_of_delta₁_eq_zero hF_delta1
  have hfrat_bot : frattini Q = ⊥ := by
    have hmap : (frattini Q).map (Q : Subgroup G).subtype =
        (⊥ : Subgroup Q).map (Q : Subgroup G).subtype := by
      rw [Subgroup.map_bot]
      exact hF_bot
    exact Subgroup.map_injective (Q : Subgroup G).subtype_injective hmap
  exact Q.isPGroup.frattini_eq_bot_iff_isElementaryAbelianPGroup.mp hfrat_bot

end ClaimFour

end Papers.arxiv_2504_11480
