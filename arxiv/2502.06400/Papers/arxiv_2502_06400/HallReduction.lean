module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangtao Shi, Wenjing Liu, "A note on
   Frobenius quotient for prime-power divisor of the exponent of finite groups",
   arXiv:2502.06400, https://arxiv.org/abs/2502.06400. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06400.Defs
public import Papers.arxiv_2502_06400.DyadicThreeMetacyclic
public import Papers.arxiv_2502_06400.SylowBound

import PaperLib.GroupTheory.ElementOrderSum.Basic
import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup
import Mathlib.GroupTheory.SpecificGroups.ZGroup

/-!
# Hall Subgroup Reductions and Non-Normal $2$-$3$ Structure

This module establishes the Case 2 Hall-subgroup and Sylow structural reductions for Shi and Liu
(`main.tex`, `arXiv:2502.06400`):

1. **Exponent-type upper bounds and large-prime Sylow cyclicity/normality**: deriving
   $e_G(n) \le q n$ from $\mathrm{mf}_{pp}(G) \le q$, and deducing cyclicity and normality for
   every Sylow $p$-subgroup with $p > q$.
2. **Normal cyclic Hall $\pi$-subgroup construction**: assembling the join of normal cyclic Sylow
   $p$-subgroups ($p \in \pi$) and proving cyclicity via `IsZGroup`.
3. **Non-normal Sylow $2$-subgroup $2$-$3$ structure**: when $Q \in \mathrm{Syl}_2(G)$ is cyclic,
   non-normal, and $\mathrm{mf}_{pp}(G) \le 2$, proving $G \simeq^* (C_3 \rtimes C_{2^m}) \times
   C_t$ with $m \ge 1$, $t \ge 1$, and $\gcd(t, 6) = 1$.

## Main declarations

* `Papers.arxiv_2502_06400.exponentType_le_mul_of_maxPrimePower_le`,
  `Papers.arxiv_2502_06400.sylow_isCyclic_and_normal_of_lt`.
* `Papers.arxiv_2502_06400.exists_normal_hall_piSubgroup_of_forall_sylow_normal`,
  `Papers.arxiv_2502_06400.card_mul_card_hall_eq`,
  `Papers.arxiv_2502_06400.coprime_of_not_mem_prime`.
* `Papers.arxiv_2502_06400.nonNormal_sylow_two_three_structure`.

## Source correspondence

Citing `main.tex` (`arXiv:2502.06400`):

* `\label{s3}` (Section 3, Case 2 and subcase (ii)): cyclic normal $q'$-Hall subgroup assembly
  and identification of $Q \ltimes Q_2 \simeq^* C_3 \rtimes C_{2^m}$ inside $G$.

## Formalization Notes

See `Papers/arxiv_2502_06400/Errata.lean` and `README.md#formalization-notes` for a proof-step
note on index-$3$ maximal subgroups of $Q Q_2$ in Section 3, Case 2(ii); here
`nonNormal_sylow_two_three_structure` uses `N_H(Q)` directly and requires no index-$3$ assumption on
arbitrary maximal subgroups.
-/

public section

namespace Papers.arxiv_2502_06400

open scoped commutatorElement Pointwise

/-- Bound `Monoid.exponentType G n ≤ q * n` from `maxPrimePowerFrobeniusQuotient G ≤ q` for a
prime-power (or unit) divisor `n` of `Monoid.exponent G`. -/
theorem exponentType_le_mul_of_maxPrimePower_le {G : Type*} [Group G] [Finite G]
    {q n : ℕ} (hn_pp : n = 1 ∨ IsPrimePow n) (hn_dvd : n ∣ Monoid.exponent G)
    (hle : maxPrimePowerFrobeniusQuotient G ≤ q) :
    Monoid.exponentType G n ≤ q * n := by
  have hq_exp : frobeniusQuotient G n * n ≤ q * n :=
    Nat.mul_le_mul_right n
      ((frobeniusQuotient_le_maxPrimePowerFrobeniusQuotient hn_pp hn_dvd).trans hle)
  have hdvd : n ∣ Nat.card G := hn_dvd.trans Group.exponent_dvd_nat_card
  rwa [frobeniusQuotient_mul_eq_exponentType hdvd] at hq_exp

/-- Under `maxPrimePowerFrobeniusQuotient G ≤ q`, every Sylow $p$-subgroup with $p > q$ is cyclic
and normal in $G$. -/
theorem sylow_isCyclic_and_normal_of_lt {G : Type*} [Group G] [Finite G] {q p : ℕ}
    (hp : p.Prime) (hp_dvd : p ∣ Nat.card G) (hqp : q < p)
    (hle : maxPrimePowerFrobeniusQuotient G ≤ q) (P : Sylow p G) :
    IsCyclic P ∧ (P : Subgroup G).Normal := by
  obtain ⟨hP_pp, hP_dvd⟩ := sylow_isPrimePow_exponent_and_dvd hp hp_dvd P
  have hle_exp : Monoid.exponentType G (Monoid.exponent P) ≤ q * Monoid.exponent P :=
    exponentType_le_mul_of_maxPrimePower_le (Or.inr hP_pp) hP_dvd hle
  have hP_cyc : IsCyclic P := sylow_isCyclic_of_exponentType_le hp hqp P hle_exp
  have hP_card_eq : Nat.card P = Monoid.exponent P := IsCyclic.exponent_eq_card.symm
  have hP_norm : (P : Subgroup G).Normal :=
    sylow_normal_of_isCyclic_of_exponentType_le hp hp_dvd hqp P (hP_card_eq ▸ hle_exp)
  exact ⟨hP_cyc, hP_norm⟩

/-- If every Sylow $p$-subgroup with $p \in \pi$ is cyclic and normal in a finite group $G$, then
their join $M$ is a cyclic normal $\pi$-Hall subgroup of $G$. -/
theorem exists_normal_hall_piSubgroup_of_forall_sylow_normal {G : Type*} [Group G]
    [Finite G] (π : Set ℕ)
    (hnorm : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∈ π → ∀ P : Sylow p G, (P : Subgroup G).Normal)
    (hcyc : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → p ∈ π → ∀ P : Sylow p G, IsCyclic P) :
    ∃ M : Subgroup G, M.Normal ∧ IsCyclic M ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card M → p ∈ π) ∧
      (∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), p ∈ π → (P : Subgroup G) ≤ M) ∧
      (∀ p : ℕ, p ∈ π → (Nat.card M).factorization p = (Nat.card G).factorization p) ∧
      (∀ p : ℕ, p ∉ π → (Nat.card M).factorization p = 0) := by
  classical
  let _ := Fintype.ofFinite G
  let S : Finset (Subgroup G) :=
    ((Nat.card G).primeFactors.filter (· ∈ π)).biUnion fun s ↦
      if hs : s.Prime then
        have : Fact s.Prime := ⟨hs⟩
        Finset.univ.image fun R : Sylow s G ↦ (R : Subgroup G)
      else ∅
  have hS_prop : ∀ N ∈ S, N.Normal ∧ ∀ p : ℕ, p.Prime → p ∣ Nat.card N → p ∈ π := by
    intro N hN
    simp only [S, Finset.mem_biUnion, Finset.mem_filter] at hN
    rcases hN with ⟨s, ⟨hs_pf, hs_pi⟩, hN'⟩
    have hsp : s.Prime := Nat.prime_of_mem_primeFactors hs_pf
    have hs_dvd : s ∣ Nat.card G := Nat.dvd_of_mem_primeFactors hs_pf
    have : Fact s.Prime := ⟨hsp⟩
    simp only [hsp, ↓reduceDIte] at hN'
    rcases Finset.mem_image.mp hN' with ⟨R, _, rfl⟩
    refine ⟨hnorm s hsp hs_dvd hs_pi R, fun p hp hp_dvd ↦ ?_⟩
    obtain ⟨k, hk⟩ := R.isPGroup.exists_card_eq
    rw [hk] at hp_dvd
    have hps : p = s := (Nat.prime_dvd_prime_iff_eq hp hsp).mp (hp.dvd_of_dvd_pow hp_dvd)
    exact hps ▸ hs_pi
  let M : Subgroup G := ⨆ N ∈ S, N
  have hjoin : ∀ T : Finset (Subgroup G),
      (∀ N ∈ T, N.Normal ∧ ∀ p : ℕ, p.Prime → p ∣ Nat.card N → p ∈ π) →
      (⨆ N ∈ T, N).Normal ∧
        ∀ p : ℕ, p.Prime → p ∣ Nat.card (⨆ N ∈ T, N : Subgroup G) → p ∈ π := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.notMem_empty, iSup_false, iSup_bot, Subgroup.normal_bot,
        Subgroup.card_bot, true_and]
      intro p hp hp1
      exact absurd hp1 hp.not_dvd_one
    | @insert A U _ ih =>
      intro hAU
      have hA := hAU A (Finset.mem_insert_self A U)
      have hU := ih fun N hN ↦ hAU N (Finset.mem_insert_of_mem hN)
      have hAn : A.Normal := hA.1
      have hUn : (⨆ N ∈ U, N).Normal := hU.1
      have hsup_eq : (⨆ N ∈ insert A U, N) = A ⊔ (⨆ N ∈ U, N) := by
        simp [iSup_or, iSup_sup_eq]
      rw [hsup_eq]
      refine ⟨Subgroup.sup_normal A _, fun p hp hpdvd ↦ ?_⟩
      have hdvd : Nat.card (A ⊔ ⨆ N ∈ U, N : Subgroup G) ∣
          Nat.card A * Nat.card (⨆ N ∈ U, N : Subgroup G) :=
        ⟨Nat.card (A ⊓ ⨆ N ∈ U, N : Subgroup G),
          (Group.card_sup_mul_card_inf_of_normal A (⨆ N ∈ U, N)).symm⟩
      rcases hp.dvd_mul.mp (hpdvd.trans hdvd) with hpA | hpU
      · exact hA.2 p hp hpA
      · exact hU.2 p hp hpU
  have hM_norm : M.Normal := (hjoin S hS_prop).1
  have hM_pi : ∀ p : ℕ, p.Prime → p ∣ Nat.card M → p ∈ π := (hjoin S hS_prop).2
  have hP_le_M : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), p ∈ π → (P : Subgroup G) ≤ M := by
    intro p hp P hp_pi
    by_cases hp_pf : p ∈ (Nat.card G).primeFactors
    · have hP_mem : (P : Subgroup G) ∈ S := by
        simp only [S, Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨p, ⟨hp_pf, hp_pi⟩, ?_⟩
        simp only [hp.out, ↓reduceDIte]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ P)
      exact le_biSup (fun N : Subgroup G ↦ N) hP_mem
    · have h0 : (Nat.card G).factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      have hP_bot : (P : Subgroup G) = ⊥ :=
        (Subgroup.eq_bot_iff_card _).mpr (by rw [P.card_eq_multiplicity, h0, pow_zero])
      rw [hP_bot]
      exact bot_le
  have hfac_in : ∀ p : ℕ, p ∈ π →
      (Nat.card M).factorization p = (Nat.card G).factorization p := by
    intro p hp_pi
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      obtain P : Sylow p G := Classical.arbitrary ..
      have hP_le := hP_le_M p P hp_pi
      have hdvd₁ : p ^ (Nat.card G).factorization p ∣ Nat.card M := by
        rw [← P.card_eq_multiplicity]
        exact Subgroup.card_dvd_of_le hP_le
      have hdvd₂ : Nat.card M ∣ Nat.card G := Subgroup.card_subgroup_dvd_card M
      have hle₁ : (Nat.card G).factorization p ≤ (Nat.card M).factorization p :=
        (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hdvd₁
      have hle₂ : (Nat.card M).factorization p ≤ (Nat.card G).factorization p :=
        (Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne').mpr hdvd₂ p
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime (Nat.card M) hp,
        Nat.factorization_eq_zero_of_not_prime (Nat.card G) hp]
  have hfac_out : ∀ p : ℕ, p ∉ π → (Nat.card M).factorization p = 0 := by
    intro p hp_pi
    by_cases hp : p.Prime
    · by_contra hne0
      have hpos : 1 ≤ (Nat.card M).factorization p := Nat.pos_of_ne_zero hne0
      have hp_dvd : p ∣ Nat.card M :=
        (dvd_pow_self p (by decide : 1 ≠ 0)).trans
          ((hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr hpos)
      exact hp_pi (hM_pi p hp hp_dvd)
    · exact Nat.factorization_eq_zero_of_not_prime (Nat.card M) hp
  have hM_syl : ∀ (p : ℕ) [Fact p.Prime] (R : Sylow p M),
      IsCyclic R ∧ (R : Subgroup M).Normal := by
    intro p hp R
    by_cases hp_dvdM : p ∣ Nat.card M
    · have hp_pi : p ∈ π := hM_pi p hp.out hp_dvdM
      have hp_dvdG : p ∣ Nat.card G := hp_dvdM.trans (Subgroup.card_subgroup_dvd_card M)
      have hRp : IsPGroup p ((R : Subgroup M).map M.subtype) := R.isPGroup.map M.subtype
      obtain ⟨P, hR_le_P⟩ := hRp.exists_le_sylow
      have hP_cyc : IsCyclic P := hcyc p hp.out hp_dvdG hp_pi P
      have hP_norm : (P : Subgroup G).Normal := hnorm p hp.out hp_dvdG hp_pi P
      have hR_card : Nat.card R = Nat.card P := by
        rw [R.card_eq_multiplicity, P.card_eq_multiplicity, hfac_in p hp_pi]
      have hmap_card : Nat.card ((R : Subgroup M).map M.subtype) = Nat.card P := by
        rw [Nat.card_congr (Subgroup.equivMapOfInjective (R : Subgroup M) M.subtype
          M.subtype_injective).symm.toEquiv, hR_card]
      have hmap_eq : (R : Subgroup M).map M.subtype = (P : Subgroup G) :=
        Subgroup.eq_of_le_of_card_ge hR_le_P hmap_card.ge
      have hR_cyc : IsCyclic R := by
        let e : R ≃* P :=
          (Subgroup.equivMapOfInjective (R : Subgroup M) M.subtype M.subtype_injective).trans
            (MulEquiv.subgroupCongr hmap_eq)
        exact isCyclic_of_surjective e.symm e.symm.surjective
      have hR_norm : (R : Subgroup M).Normal := ⟨fun x hx m ↦ by
        have hxP : (x : G) ∈ (P : Subgroup G) := hmap_eq ▸ ⟨x, hx, rfl⟩
        have hmxP : (m : G) * (x : G) * (m : G)⁻¹ ∈ (P : Subgroup G) :=
          hP_norm.conj_mem (x : G) hxP (m : G)
        rw [← hmap_eq] at hmxP
        rcases hmxP with ⟨y, hyR, hy_eq⟩
        have heq : y = m * x * m⁻¹ := Subtype.ext hy_eq
        exact heq ▸ hyR⟩
      exact ⟨hR_cyc, hR_norm⟩
    · have hfac0 : (Nat.card M).factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hp_dvdM
      have hR1 : Nat.card R = 1 := by rw [R.card_eq_multiplicity, hfac0, pow_zero]
      have : Subsingleton R := (Nat.card_eq_one_iff_unique.mp hR1).1
      have hR_bot : (R : Subgroup M) = ⊥ :=
        (Subgroup.eq_bot_iff_card _).mpr hR1
      exact ⟨inferInstance, hR_bot ▸ Subgroup.normal_bot⟩
  have hM_z : IsZGroup M := ⟨fun {p} hp R ↦
    let _ : Fact p.Prime := ⟨hp⟩
    (hM_syl p R).1⟩
  have hM_nil : Group.IsNilpotent M :=
    ((Group.isNilpotent_of_finite_tfae (G := M)).out 1 4 rfl rfl).mpr fun p _ R ↦
      (hM_syl p R).2
  have hM_cyc : IsCyclic M := inferInstance
  exact ⟨M, hM_norm, hM_cyc, hM_pi, hP_le_M, hfac_in, hfac_out⟩

/-- Product of cardinalities of a Sylow $q$-subgroup $Q$ and a $q'$-Hall subgroup $R$ equals $|G|$.
-/
theorem card_mul_card_hall_eq {G : Type*} [Group G] [Finite G] {q : ℕ} (hq : q.Prime)
    (Q : Sylow q G) {R : Subgroup G}
    (hfac_in : ∀ p : ℕ, p ≠ q → (Nat.card R).factorization p = (Nat.card G).factorization p)
    (hfac_out : (Nat.card R).factorization q = 0) :
    Nat.card Q * Nat.card R = Nat.card G := by
  have : Fact q.Prime := ⟨hq⟩
  refine Nat.eq_of_factorization_eq (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
    Nat.card_pos.ne' fun p ↦ ?_
  rw [Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply,
    Q.card_eq_multiplicity, hq.factorization_pow]
  by_cases hpq : p = q
  · subst hpq
    simp [hfac_out]
  · simp [Ne.symm hpq, hfac_in p hpq]

/-- Any subgroup whose prime divisors exclude prime `q` has cardinality coprime to `q`. -/
theorem coprime_of_not_mem_prime {G : Type*} [Group G] {A : Subgroup G} {q : ℕ}
    (hq : q.Prime) (hpi : ∀ p : ℕ, p.Prime → p ∣ Nat.card A → p ≠ q) :
    Nat.Coprime (Nat.card A) q :=
  (hq.coprime_iff_not_dvd.mpr fun hdvd ↦ hpi q hq hdvd rfl).symm

private lemma mem_normalizer_subgroupOf_iff {G : Type*} [Group G] {H Q : Subgroup G}
    (hQH : Q ≤ H) {h : H} :
    h ∈ Subgroup.normalizer ((Q.subgroupOf H : Subgroup H) : Set H) ↔
      (h : G) ∈ Subgroup.normalizer (Q : Set G) := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro hh g
    constructor
    · intro hg
      exact (hh ⟨g, hQH hg⟩).mp hg
    · intro hg
      have hconj : (h : G) * g * (h : G)⁻¹ ∈ H := hQH hg
      have hgH : g ∈ H := by
        have h1 := H.mul_mem (H.mul_mem (H.inv_mem h.2) hconj) h.2
        simpa [mul_assoc] using h1
      exact (hh ⟨g, hgH⟩).mpr hg
  · intro hh ⟨g, hgH⟩
    exact hh g

private lemma commute_of_zpowers_eq {G : Type*} [Group G] {A B : Subgroup G} {a b : G}
    (hA : Subgroup.zpowers a = A) (hB : Subgroup.zpowers b = B) (hab : Commute a b) :
    ∀ x ∈ A, ∀ y ∈ B, Commute x y := by
  intro x hx y hy
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hA.symm ▸ hx)
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hB.symm ▸ hy)
  exact hab.zpow_zpow i j

/-- **Case 2(ii) structure**: if $G$ is finite with smallest prime divisor $2$, has a cyclic
non-normal Sylow $2$-subgroup $Q$, and satisfies `maxPrimePowerFrobeniusQuotient G ≤ 2`, then
$G \simeq^* (C_3 \rtimes C_{2^m}) \times C_t$ for some $m \ge 1$ and $t \ge 1$ with
$\gcd(t, 6) = 1$. -/
theorem nonNormal_sylow_two_three_structure {G : Type*} [Group G] [Finite G]
    (hq_min : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → 2 ≤ p)
    (Q : Sylow 2 G) [IsCyclic Q] (hnn : ¬ (Q : Subgroup G).Normal)
    (hle : maxPrimePowerFrobeniusQuotient G ≤ 2) :
    ∃ (m : ℕ) (hm : 1 ≤ m) (t : ℕ), 1 ≤ t ∧ Nat.Coprime t 6 ∧
      Nonempty (G ≃* dyadicThreeMetacyclic m hm × Multiplicative (ZMod t)) := by
  have h2_dvd : 2 ∣ Nat.card G := by
    have hQ1 : Nat.card Q ≠ 1 := fun h1 ↦ by
      have : (Q : Subgroup G) = ⊥ := (Subgroup.eq_bot_iff_card _).mpr h1
      exact hnn (this ▸ Subgroup.normal_bot)
    have hcardQ : Nat.card Q = 2 ^ (Nat.card G).factorization 2 := Q.card_eq_multiplicity
    have hpos : 0 < (Nat.card G).factorization 2 := by
      by_contra h0
      have he0 : (Nat.card G).factorization 2 = 0 := by omega
      rw [he0, pow_zero] at hcardQ
      exact hQ1 hcardQ
    exact dvd_trans (by rw [pow_one])
      ((Nat.prime_two.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr hpos)
  have hm : 1 ≤ (Nat.card G).factorization 2 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two Nat.card_pos.ne' h2_dvd
  set m : ℕ := (Nat.card G).factorization 2
  have hQ_card : Nat.card Q = 2 ^ m := Q.card_eq_multiplicity
  have hQ_dvd_exp : Nat.card Q ∣ Monoid.exponent G := by
    have hexpQ : Monoid.exponent Q = Nat.card Q := IsCyclic.exponent_eq_card
    rw [← hexpQ]
    exact Monoid.exponent_dvd_of_monoidHom Q.toSubgroup.subtype Q.toSubgroup.subtype_injective
  have hle_Q : Monoid.exponentType G (Nat.card Q) ≤ 2 * Nat.card Q :=
    exponentType_le_mul_of_maxPrimePower_le
      (Or.inr (by rw [hQ_card]; exact Nat.prime_two.isPrimePow.pow (by omega))) hQ_dvd_exp hle
  obtain ⟨_, ht3, h3_dvd⟩ :=
    sylow_eq_two_and_card_sylow_eq_three_of_not_normal Nat.prime_two h2_dvd hq_min Q hnn hle_Q
  have h_all_gt : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → 2 < p →
      ∀ P : Sylow p G, IsCyclic P ∧ (P : Subgroup G).Normal :=
    fun p hp hp_dvd h2p P ↦ sylow_isCyclic_and_normal_of_lt hp hp_dvd h2p hle P
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain Q₂ : Sylow 3 G := Classical.arbitrary ..
  obtain ⟨hQ₂_cyc, hQ₂_norm⟩ := h_all_gt 3 Nat.prime_three h3_dvd (by decide) Q₂
  have hm₂ : 1 ≤ (Nat.card G).factorization 3 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_three Nat.card_pos.ne' h3_dvd
  set m₂ : ℕ := (Nat.card G).factorization 3
  have hQ₂_card : Nat.card Q₂ = 3 ^ m₂ := Q₂.card_eq_multiplicity
  obtain ⟨T, hT_norm, hT_cyc, hT_pi, _, hT_fac_in, hT_fac_out⟩ :=
    exists_normal_hall_piSubgroup_of_forall_sylow_normal {p : ℕ | p ≠ 2 ∧ p ≠ 3}
      (fun p hp hp_dvd ⟨hp2, _⟩ P ↦
        (h_all_gt p hp hp_dvd (Nat.lt_of_le_of_ne hp.two_le hp2.symm) P).2)
      (fun p hp hp_dvd ⟨hp2, _⟩ P ↦
        (h_all_gt p hp hp_dvd (Nat.lt_of_le_of_ne hp.two_le hp2.symm) P).1)
  have hT_cop6 : Nat.Coprime (Nat.card T) 6 := by
    have h2 : ¬ 2 ∣ Nat.card T := fun hd ↦ (hT_pi 2 Nat.prime_two hd).1 rfl
    have h3 : ¬ 3 ∣ Nat.card T := fun hd ↦ (hT_pi 3 Nat.prime_three hd).2 rfl
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hT_le_normQ : T ≤ Subgroup.normalizer ((Q : Subgroup G) : Set G) := by
    let φ : T →* Equiv.Perm (Sylow 2 G) :=
      (MulAction.toPermHom G (Sylow 2 G)).comp T.subtype
    have hrange_dvd_T : Nat.card φ.range ∣ Nat.card T := Subgroup.card_range_dvd φ
    have hrange_dvd_perm : Nat.card φ.range ∣ 6 := by
      have hd := Subgroup.card_subgroup_dvd_card φ.range
      have hcard_perm : Nat.card (Equiv.Perm (Sylow 2 G)) = 6 := by
        rw [Nat.card_perm, ht3]
        decide
      rwa [hcard_perm] at hd
    have hrange_one : Nat.card φ.range = 1 :=
      Nat.eq_one_of_dvd_coprimes hT_cop6 hrange_dvd_T hrange_dvd_perm
    have hrange_bot : φ.range = ⊥ := (Subgroup.eq_bot_iff_card _).mpr hrange_one
    intro t ht
    have hmem : φ ⟨t, ht⟩ = 1 :=
      Subgroup.mem_bot.mp (hrange_bot ▸ ⟨⟨t, ht⟩, rfl⟩)
    have hsmul : t • Q = Q := by
      have happ := congrArg (fun σ : Equiv.Perm (Sylow 2 G) ↦ σ Q) hmem
      simpa only [φ, MonoidHom.comp_apply, Subgroup.coe_subtype, MulAction.toPermHom_apply,
        MulAction.toPerm_apply, Equiv.Perm.one_apply] using happ
    exact Sylow.smul_eq_iff_mem_normalizer.mp hsmul
  have hT_comm_Q : ∀ t ∈ T, ∀ x ∈ (Q : Subgroup G), Commute t x := by
    intro t ht x hx
    have h1 : ⁅t, x⁆ ∈ (Q : Subgroup G) := by
      have hmem := (Subgroup.mem_normalizer_iff.mp (hT_le_normQ ht) x).mp hx
      rw [commutatorElement_def]
      exact (Q : Subgroup G).mul_mem hmem ((Q : Subgroup G).inv_mem hx)
    have h2 : ⁅t, x⁆ ∈ T := by
      have heq : ⁅t, x⁆ = t * (x * t⁻¹ * x⁻¹) := by rw [commutatorElement_def]; group
      rw [heq]
      exact T.mul_mem ht (hT_norm.conj_mem t⁻¹ (T.inv_mem ht) x)
    have hTQ_inf : T ⊓ (Q : Subgroup G) = ⊥ := by
      refine (Subgroup.eq_bot_iff_card _).mpr ?_
      have hcopTQ : Nat.Coprime (Nat.card T) (Nat.card Q) := by
        rw [hQ_card]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦
          (hT_pi 2 Nat.prime_two hd).1 rfl).symm.pow_right m
      exact Nat.eq_one_of_dvd_coprimes hcopTQ (Subgroup.card_dvd_of_le inf_le_left)
        (Subgroup.card_dvd_of_le inf_le_right)
    exact commutatorElement_eq_one_iff_commute.mp (Subgroup.mem_bot.mp (hTQ_inf ▸ ⟨h2, h1⟩))
  have hT_comm_Q₂ : ∀ t ∈ T, ∀ y ∈ (Q₂ : Subgroup G), Commute t y := by
    intro t ht y hy
    have hTQ₂_inf : T ⊓ (Q₂ : Subgroup G) = ⊥ := by
      refine (Subgroup.eq_bot_iff_card _).mpr ?_
      have hcopTQ₂ : Nat.Coprime (Nat.card T) (Nat.card Q₂) := by
        rw [hQ₂_card]
        exact (Nat.prime_three.coprime_iff_not_dvd.mpr fun hd ↦
          (hT_pi 3 Nat.prime_three hd).2 rfl).symm.pow_right m₂
      exact Nat.eq_one_of_dvd_coprimes hcopTQ₂ (Subgroup.card_dvd_of_le inf_le_left)
        (Subgroup.card_dvd_of_le inf_le_right)
    exact Subgroup.commute_of_normal_of_disjoint T (Q₂ : Subgroup G) hT_norm hQ₂_norm
      (disjoint_iff.mpr hTQ₂_inf) t y ht hy
  let H : Subgroup G := (Q : Subgroup G) ⊔ (Q₂ : Subgroup G)
  have hH_le_cent : H ≤ Subgroup.centralizer (T : Set G) := by
    refine sup_le ?_ ?_
    · intro x hx t ht
      exact (hT_comm_Q t ht x hx).eq
    · intro y hy t ht
      exact (hT_comm_Q₂ t ht y hy).eq
  have hQQ₂_inf : (Q₂ : Subgroup G) ⊓ (Q : Subgroup G) = ⊥ := by
    refine (Subgroup.eq_bot_iff_card _).mpr ?_
    have hcop : Nat.Coprime (Nat.card Q₂) (Nat.card Q) := by
      rw [hQ₂_card, hQ_card]
      exact (by decide : Nat.Coprime 3 2).pow m₂ m
    exact Nat.eq_one_of_dvd_coprimes hcop (Subgroup.card_dvd_of_le inf_le_left)
      (Subgroup.card_dvd_of_le inf_le_right)
  have hH_card : Nat.card H = 2 ^ m * 3 ^ m₂ := by
    have h1 := Group.card_sup_mul_card_inf_of_normal (Q₂ : Subgroup G) (Q : Subgroup G)
    rw [sup_comm, hQQ₂_inf, Subgroup.card_bot, mul_one, hQ₂_card, hQ_card] at h1
    exact h1.trans (mul_comm _ _)
  have hH_cop_T : Nat.Coprime (Nat.card H) (Nat.card T) := by
    rw [hH_card]
    have h2 : Nat.Coprime 2 (Nat.card T) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦ (hT_pi 2 Nat.prime_two hd).1 rfl
    have h3 : Nat.Coprime 3 (Nat.card T) :=
      Nat.prime_three.coprime_iff_not_dvd.mpr fun hd ↦ (hT_pi 3 Nat.prime_three hd).2 rfl
    exact (h2.pow_left m).mul_left (h3.pow_left m₂)
  have hHT_card : Nat.card H * Nat.card T = Nat.card G := by
    refine Nat.eq_of_factorization_eq (mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')
      Nat.card_pos.ne' fun p ↦ ?_
    rw [Nat.factorization_mul Nat.card_pos.ne' Nat.card_pos.ne', Finsupp.add_apply, hH_card,
      Nat.factorization_mul (pow_ne_zero m two_ne_zero) (pow_ne_zero m₂ (by decide)),
      Finsupp.add_apply, Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
    by_cases hp2 : p = 2
    · subst hp2
      simp [hT_fac_out]
      rfl
    · by_cases hp3 : p = 3
      · subst hp3
        simp [hT_fac_out]
        rfl
      · simp [Ne.symm hp2, Ne.symm hp3, hT_fac_in p ⟨hp2, hp3⟩]
  have hHT_compl : H.IsComplement' T := Subgroup.isComplement'_of_coprime hHT_card hH_cop_T
  have hHT_sup : H ⊔ T = ⊤ := hHT_compl.sup_eq_top
  have hH_norm : H.Normal := ⟨fun x hx g ↦ by
    have hg : g ∈ (H : Set G) * (T : Set G) := by
      rw [← Subgroup.mul_normal H T, hHT_sup]
      exact Subgroup.mem_top g
    rcases Set.mem_mul.mp hg with ⟨h₁, hh₁, t₁, ht₁, rfl⟩
    have hcomm : t₁ * x * t₁⁻¹ = x := by
      have hc := hH_le_cent hx t₁ ht₁
      rw [hc, mul_inv_cancel_right]
    have heq : h₁ * t₁ * x * (h₁ * t₁)⁻¹ = h₁ * x * h₁⁻¹ := by
      calc h₁ * t₁ * x * (h₁ * t₁)⁻¹ = h₁ * (t₁ * x * t₁⁻¹) * h₁⁻¹ := by group
        _ = h₁ * x * h₁⁻¹ := by rw [hcomm]
    rw [heq]
    exact H.mul_mem (H.mul_mem hh₁ hx) (H.inv_mem hh₁)⟩
  have hG_equiv : G ≃* H × T := (Subgroup.mulEquivProdOfNormalIsComplement hHT_compl).symm
  let Q_H : Subgroup H := (Q : Subgroup G).subgroupOf H
  let Q₂_H : Subgroup H := (Q₂ : Subgroup G).subgroupOf H
  have hQ_le_H : (Q : Subgroup G) ≤ H := le_sup_left
  have hQ₂_le_H : (Q₂ : Subgroup G) ≤ H := le_sup_right
  have hQ₂_H_norm : Q₂_H.Normal := Subgroup.normal_subgroupOf
  have hQ_H_not_norm : ¬ Q_H.Normal := fun hQn ↦ hnn ⟨fun x hx g ↦ by
    have hg : g ∈ (H : Set G) * (T : Set G) := by
      rw [← Subgroup.mul_normal H T, hHT_sup]
      exact Subgroup.mem_top g
    rcases Set.mem_mul.mp hg with ⟨h₁, hh₁, t₁, ht₁, rfl⟩
    have htx : t₁ * x * t₁⁻¹ = x := by
      have hc := (hT_comm_Q t₁ ht₁ x hx).eq
      rw [hc, mul_inv_cancel_right]
    have hconj_h : ⟨h₁, hh₁⟩ * ⟨x, hQ_le_H hx⟩ * ⟨h₁, hh₁⟩⁻¹ ∈ Q_H :=
      hQn.conj_mem ⟨x, hQ_le_H hx⟩ hx ⟨h₁, hh₁⟩
    have heq : h₁ * t₁ * x * (h₁ * t₁)⁻¹ = h₁ * x * h₁⁻¹ := by
      calc h₁ * t₁ * x * (h₁ * t₁)⁻¹ = h₁ * (t₁ * x * t₁⁻¹) * h₁⁻¹ := by group
        _ = h₁ * x * h₁⁻¹ := by rw [htx]
    rw [heq]
    exact hconj_h⟩
  let N_H : Subgroup H := Subgroup.normalizer (Q_H : Set H)
  have hNH_idx_eq_3 : N_H.index = 3 := by
    have hNH_dvd : N_H.index ∣ 3 ^ m₂ := by
      have hQ_H_card : Nat.card Q_H = 2 ^ m :=
        (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ_le_H).toEquiv).trans hQ_card
      have hQ_H_idx : Q_H.index = 3 ^ m₂ := by
        have hm1 := Q_H.card_mul_index
        rw [hQ_H_card, hH_card] at hm1
        exact Nat.mul_left_cancel (pow_pos two_pos m) hm1
      rw [← hQ_H_idx]
      exact Subgroup.index_dvd_of_le Subgroup.le_normalizer
    have hNH_ne_1 : N_H.index ≠ 1 := fun h1 ↦
      hQ_H_not_norm (Subgroup.normalizer_eq_top_iff.mp (Subgroup.index_eq_one.mp h1))
    have hNH_le_3 : N_H.index ≤ 3 := by
      let f : H ⧸ N_H → Sylow 2 G := Quotient.lift (fun h : H ↦ (h : G) • Q) fun h₁ h₂ hrel ↦ by
        have hrel' : h₁⁻¹ * h₂ ∈ N_H := QuotientGroup.leftRel_apply.mp hrel
        have hmem_G : (h₁⁻¹ * h₂ : G) ∈ Subgroup.normalizer ((Q : Subgroup G) : Set G) :=
          (mem_normalizer_subgroupOf_iff hQ_le_H).mp hrel'
        have hsm : ((h₁⁻¹ * h₂ : H) : G) • Q = Q := Sylow.smul_eq_iff_mem_normalizer.mpr hmem_G
        rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul] at hsm
        exact (inv_smul_eq_iff.mp hsm).symm
      have hf_inj : Function.Injective f := by
        intro q₁ q₂ hq
        induction q₁ using Quotient.inductionOn with | h h₁ =>
        induction q₂ using Quotient.inductionOn with | h h₂ =>
        rw [QuotientGroup.eq, mem_normalizer_subgroupOf_iff hQ_le_H]
        refine Sylow.smul_eq_iff_mem_normalizer.mp ?_
        change ((h₁⁻¹ * h₂ : H) : G) • Q = Q
        rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul]
        exact inv_smul_eq_iff.mpr hq.symm
      rw [Subgroup.index_eq_card, ← ht3]
      exact Nat.card_le_card_of_injective f hf_inj
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hNH_dvd
    have hk_ne0 : k ≠ 0 := fun h0 ↦ hNH_ne_1 (by rw [hk, h0, pow_zero])
    have hk_le1 : k ≤ 1 := by
      rw [hk, show (3 : ℕ) = 3 ^ 1 by rw [pow_one]] at hNH_le_3
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hNH_le_3
    rw [hk, show k = 1 by omega, pow_one]
  have hNH_card : Nat.card N_H = 2 ^ m * 3 ^ (m₂ - 1) := by
    have hmul := N_H.card_mul_index
    rw [hNH_idx_eq_3, hH_card,
      show 2 ^ m * 3 ^ m₂ = (2 ^ m * 3 ^ (m₂ - 1)) * 3 by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm₂]] at hmul
    exact Nat.mul_right_cancel (by decide : 0 < 3) hmul
  have hQ₂_H_card : Nat.card Q₂_H = 3 ^ m₂ :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQ₂_le_H).toEquiv).trans hQ₂_card
  have hQ₂_NH_sup : Q₂_H ⊔ N_H = ⊤ := by
    refine Subgroup.eq_top_of_card_eq _ (Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _) ?_)
    have hd2 : 2 ^ m ∣ Nat.card (Q₂_H ⊔ N_H : Subgroup H) :=
      (show 2 ^ m ∣ Nat.card N_H from hNH_card ▸ dvd_mul_right _ _).trans
        (Subgroup.card_dvd_of_le le_sup_right)
    have hd3 : 3 ^ m₂ ∣ Nat.card (Q₂_H ⊔ N_H : Subgroup H) :=
      (show 3 ^ m₂ ∣ Nat.card Q₂_H from hQ₂_H_card ▸ dvd_rfl).trans
        (Subgroup.card_dvd_of_le le_sup_left)
    have hcop23 : Nat.Coprime (2 ^ m) (3 ^ m₂) := (by decide : Nat.Coprime 2 3).pow m m₂
    rw [hH_card]
    exact hcop23.mul_dvd_of_dvd_of_dvd hd2 hd3
  have hQ₂_NH_inf_card : Nat.card (Q₂_H ⊓ N_H : Subgroup H) = 3 ^ (m₂ - 1) := by
    have h1 := Group.card_sup_mul_card_inf_of_normal Q₂_H N_H
    rw [hQ₂_NH_sup, Subgroup.card_top, hH_card, hQ₂_H_card, hNH_card] at h1
    have heq : (2 ^ m * 3 ^ m₂) * Nat.card (Q₂_H ⊓ N_H : Subgroup H) =
        (2 ^ m * 3 ^ m₂) * 3 ^ (m₂ - 1) := h1.trans (by ring)
    exact Nat.mul_left_cancel (mul_pos (pow_pos two_pos m) (pow_pos (by decide : 0 < 3) m₂)) heq
  obtain ⟨a, ha_zpow⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq (Q : Subgroup G)).mp inferInstance
  obtain ⟨b, hb_zpow⟩ :=
    (Subgroup.isCyclic_iff_exists_zpowers_eq (Q₂ : Subgroup G)).mp inferInstance
  have ha_ord : orderOf a = 2 ^ m := by rw [← Nat.card_zpowers, ha_zpow, hQ_card]
  have hb_ord : orderOf b = 3 ^ m₂ := by rw [← Nat.card_zpowers, hb_zpow, hQ₂_card]
  have ha_mem_Q : a ∈ (Q : Subgroup G) := ha_zpow ▸ Subgroup.mem_zpowers a
  have hb_mem_Q₂ : b ∈ (Q₂ : Subgroup G) := hb_zpow ▸ Subgroup.mem_zpowers b
  let b_H : H := ⟨b, hQ₂_le_H hb_mem_Q₂⟩
  have hb3_mem_Q₂_H : b_H ^ 3 ∈ Q₂_H := Subgroup.pow_mem Q₂_H hb_mem_Q₂ 3
  have hb3_ord_H : orderOf (b_H ^ 3) = 3 ^ (m₂ - 1) := by
    have hord_bH : orderOf b_H = 3 ^ m₂ :=
      (Subgroup.orderOf_mk b (hQ₂_le_H hb_mem_Q₂)).trans hb_ord
    rw [orderOf_pow' b_H (by decide), hord_bH,
      Nat.gcd_eq_right (dvd_pow_self 3 (by omega : m₂ ≠ 0)), Nat.pow_div hm₂ (by decide)]
  have hQ₂_H_cyc : IsCyclic Q₂_H := by
    let e : Q₂ ≃* Q₂_H := (Subgroup.subgroupOfEquivOfLe hQ₂_le_H).symm
    exact isCyclic_of_surjective e e.surjective
  have hb3_le_inf : Subgroup.zpowers (b_H ^ 3) ≤ Q₂_H ⊓ N_H := by
    have hsub_le :
        (Subgroup.zpowers (b_H ^ 3)).subgroupOf Q₂_H ≤ (Q₂_H ⊓ N_H).subgroupOf Q₂_H := by
      rw [IsCyclic.subgroup_le_iff_card_dvd]
      have hc1 : Nat.card ((Subgroup.zpowers (b_H ^ 3)).subgroupOf Q₂_H) = 3 ^ (m₂ - 1) := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe
          (Subgroup.zpowers_le.mpr hb3_mem_Q₂_H)).toEquiv, Nat.card_zpowers, hb3_ord_H]
      have hc2 : Nat.card ((Q₂_H ⊓ N_H).subgroupOf Q₂_H) = 3 ^ (m₂ - 1) := by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv, hQ₂_NH_inf_card]
      rw [hc1, hc2]
    intro x hx
    exact hsub_le (show (⟨x, Subgroup.zpowers_le.mpr hb3_mem_Q₂_H hx⟩ : Q₂_H) ∈
      (Subgroup.zpowers (b_H ^ 3)).subgroupOf Q₂_H from hx)
  have hb3_mem_normQ : b ^ 3 ∈ Subgroup.normalizer ((Q : Subgroup G) : Set G) := by
    have hb3_mem_NH : b_H ^ 3 ∈ N_H := (hb3_le_inf (Subgroup.mem_zpowers (b_H ^ 3))).2
    exact (mem_normalizer_subgroupOf_iff hQ_le_H).mp hb3_mem_NH
  have hb3_comm_a : Commute (b ^ 3) a := by
    have h1 : ⁅b ^ 3, a⁆ ∈ (Q : Subgroup G) := by
      have hmem := (Subgroup.mem_normalizer_iff.mp hb3_mem_normQ a).mp ha_mem_Q
      rw [commutatorElement_def]
      exact (Q : Subgroup G).mul_mem hmem ((Q : Subgroup G).inv_mem ha_mem_Q)
    have h2 : ⁅b ^ 3, a⁆ ∈ Subgroup.zpowers (b ^ 3) := by
      have hconj_inv : a * (b ^ 3)⁻¹ * a⁻¹ ∈ (Q₂ : Subgroup G) :=
        hQ₂_norm.conj_mem (b ^ 3)⁻¹ (inv_mem (pow_mem hb_mem_Q₂ 3)) a
      have heq : Subgroup.zpowers (a * (b ^ 3)⁻¹ * a⁻¹) = Subgroup.zpowers (b ^ 3) := by
        refine Group.zpowers_eq_of_mem_zpowers_of_orderOf_eq
          (hb_zpow.symm ▸ hconj_inv) (hb_zpow.symm ▸ pow_mem hb_mem_Q₂ 3) ?_
        rw [← MulAut.conj_apply a, (MulAut.conj a).orderOf_eq, orderOf_inv]
      have hmem_c : a * (b ^ 3)⁻¹ * a⁻¹ ∈ Subgroup.zpowers (b ^ 3) :=
        heq ▸ Subgroup.mem_zpowers (a * (b ^ 3)⁻¹ * a⁻¹)
      have heq_c : ⁅b ^ 3, a⁆ = b ^ 3 * (a * (b ^ 3)⁻¹ * a⁻¹) := by
        rw [commutatorElement_def]; group
      rw [heq_c]
      exact (Subgroup.zpowers (b ^ 3)).mul_mem (Subgroup.mem_zpowers (b ^ 3)) hmem_c
    have hinf_bot : Subgroup.zpowers (b ^ 3) ⊓ (Q : Subgroup G) = ⊥ := by
      refine (Subgroup.eq_bot_iff_card _).mpr ?_
      have hb3_ord : orderOf (b ^ 3) = 3 ^ (m₂ - 1) := by
        rw [orderOf_pow' b (by decide), hb_ord,
          Nat.gcd_eq_right (dvd_pow_self 3 (by omega : m₂ ≠ 0)), Nat.pow_div hm₂ (by decide)]
      have hcop : Nat.Coprime (Nat.card (Subgroup.zpowers (b ^ 3))) (Nat.card Q) := by
        rw [Nat.card_zpowers, hb3_ord, hQ_card]
        exact (by decide : Nat.Coprime 3 2).pow (m₂ - 1) m
      exact Nat.eq_one_of_dvd_coprimes hcop (Subgroup.card_dvd_of_le inf_le_left)
        (Subgroup.card_dvd_of_le inf_le_right)
    exact commutatorElement_eq_one_iff_commute.mp (Subgroup.mem_bot.mp (hinf_bot ▸ ⟨h2, h1⟩))
  obtain ⟨Q₀, hQ₀_le, hQ₀_card, hQ₀_norm, hQ₀_max⟩ :=
    sylow_exists_unique_maximal_normal_of_card_sylow_eq_three Q hQ_card hm ht3 (hQ_card ▸ hle_Q)
  have ha2_mem_Q₀ : a ^ 2 ∈ Q₀ := by
    have ha2_lt : Subgroup.zpowers (a ^ 2) < (Q : Subgroup G) := by
      refine lt_of_le_of_ne (Subgroup.zpowers_le.mpr (pow_mem ha_mem_Q 2)) fun heq ↦ ?_
      have hcard_lt : Nat.card (Subgroup.zpowers (a ^ 2)) < Nat.card Q := by
        rw [Nat.card_zpowers, orderOf_pow' a (by decide), ha_ord,
          Nat.gcd_eq_right (dvd_pow_self 2 (by omega : m ≠ 0)),
          Nat.pow_div hm (by decide), hQ_card]
        exact Nat.pow_lt_pow_right one_lt_two (by omega)
      rw [heq] at hcard_lt
      exact hcard_lt.ne rfl
    exact hQ₀_max (Subgroup.zpowers (a ^ 2)) ha2_lt (Subgroup.mem_zpowers (a ^ 2))
  have ha2_comm_b : Commute (a ^ 2) b := by
    have hQ₀Q₂_inf : Q₀ ⊓ (Q₂ : Subgroup G) = ⊥ := by
      refine (Subgroup.eq_bot_iff_card _).mpr ?_
      have hcop : Nat.Coprime (Nat.card Q₀) (Nat.card Q₂) := by
        rw [hQ₀_card, hQ₂_card]
        exact (by decide : Nat.Coprime 2 3).pow (m - 1) m₂
      exact Nat.eq_one_of_dvd_coprimes hcop (Subgroup.card_dvd_of_le inf_le_left)
        (Subgroup.card_dvd_of_le inf_le_right)
    exact Subgroup.commute_of_normal_of_disjoint Q₀ (Q₂ : Subgroup G) hQ₀_norm hQ₂_norm
      (disjoint_iff.mpr hQ₀Q₂_inf) (a ^ 2) b ha2_mem_Q₀ hb_mem_Q₂
  have hconj_b_mem : a⁻¹ * b * a ∈ (Q₂ : Subgroup G) := by
    simpa only [inv_inv] using hQ₂_norm.conj_mem b hb_mem_Q₂ a⁻¹
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp (hb_zpow ▸ hconj_b_mem)
  have hconj_r : a⁻¹ * b * a = b ^ r := hr.symm
  have hdvd_3r : ((3 ^ m₂ : ℕ) : ℤ) ∣ 3 * (r - 1) := by
    have hpow3 : b ^ (3 * r) = b ^ (3 : ℤ) := by
      calc b ^ (3 * r) = b ^ (r * 3) := by rw [mul_comm]
        _ = (b ^ r) ^ (3 : ℤ) := zpow_mul b r 3
        _ = (b ^ r) ^ (3 : ℕ) := zpow_natCast (b ^ r) 3
        _ = (a⁻¹ * b * a) ^ (3 : ℕ) := by rw [hconj_r]
        _ = a⁻¹ * b ^ 3 * a := by
              simpa only [MulAut.conj_apply, inv_inv] using (map_pow (MulAut.conj a⁻¹) b 3).symm
        _ = a⁻¹ * (b ^ 3 * a) := by rw [mul_assoc]
        _ = a⁻¹ * (a * b ^ 3) := by rw [hb3_comm_a.eq]
        _ = b ^ 3 := inv_mul_cancel_left a (b ^ 3)
        _ = b ^ (3 : ℤ) := (zpow_natCast b 3).symm
    have hmod := zpow_eq_zpow_iff_modEq.mp hpow3
    rw [hb_ord, Int.modEq_iff_dvd] at hmod
    have hsub : (3 : ℤ) - 3 * r = -(3 * (r - 1)) := by ring
    rw [hsub] at hmod
    exact Int.dvd_neg.mp hmod
  have hdvd_sq : ((3 ^ m₂ : ℕ) : ℤ) ∣ (r - 1) * (r + 1) := by
    have hpow_sq : b ^ (r * r) = b ^ (1 : ℤ) := by
      calc b ^ (r * r) = (b ^ r) ^ r := zpow_mul b r r
        _ = (a⁻¹ * b * a) ^ r := by rw [hconj_r]
        _ = a⁻¹ * (b ^ r) * a := by
              simpa only [MulAut.conj_apply, inv_inv] using
                (map_zpow (MulAut.conj a⁻¹) b r).symm
        _ = a⁻¹ * (a⁻¹ * b * a) * a := by rw [hconj_r]
        _ = (a ^ 2)⁻¹ * (b * a ^ 2) := by rw [sq]; group
        _ = (a ^ 2)⁻¹ * (a ^ 2 * b) := by rw [ha2_comm_b.eq]
        _ = b := inv_mul_cancel_left (a ^ 2) b
        _ = b ^ (1 : ℤ) := (zpow_one b).symm
    have hmod := zpow_eq_zpow_iff_modEq.mp hpow_sq
    rw [hb_ord, Int.modEq_iff_dvd] at hmod
    have hsub : (1 : ℤ) - r * r = -((r - 1) * (r + 1)) := by ring
    rw [hsub] at hmod
    exact Int.dvd_neg.mp hmod
  have hnot_dvd : ¬ ((3 ^ m₂ : ℕ) : ℤ) ∣ r - 1 := by
    intro hd
    have hb_eq : b ^ r = b := by
      have hmod : r ≡ (1 : ℤ) [ZMOD ((3 ^ m₂ : ℕ) : ℤ)] :=
        Int.modEq_iff_dvd.mpr (by simpa only [neg_sub] using Int.dvd_neg.mpr hd)
      have hpow_one : b ^ r = b ^ (1 : ℤ) := zpow_eq_zpow_iff_modEq.mpr (hb_ord ▸ hmod)
      simpa only [zpow_one] using hpow_one
    have hab_comm : Commute a b := by
      rw [Commute, SemiconjBy]
      calc a * b = a * (a⁻¹ * b * a) := by rw [hconj_r, hb_eq]
        _ = b * a := by group
    have hcomm_QQ₂ := commute_of_zpowers_eq ha_zpow hb_zpow hab_comm
    have hQ₂_le_norm : (Q₂ : Subgroup G) ≤ Subgroup.normalizer ((Q : Subgroup G) : Set G) := by
      intro y hy
      rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        rw [(hcomm_QQ₂ x hx y hy).symm.eq, mul_inv_cancel_right]
        exact hx
      · intro hx
        have hc : Commute (y * x * y⁻¹) y := hcomm_QQ₂ (y * x * y⁻¹) hx y hy
        have heq : x = y * x * y⁻¹ := by
          calc x = y⁻¹ * (y * x * y⁻¹) * y := by group
            _ = y⁻¹ * ((y * x * y⁻¹) * y) := by rw [mul_assoc]
            _ = y⁻¹ * (y * (y * x * y⁻¹)) := by rw [hc.eq]
            _ = y * x * y⁻¹ := by group
        exact heq ▸ hx
    have hH_le_norm : H ≤ Subgroup.normalizer ((Q : Subgroup G) : Set G) :=
      sup_le Subgroup.le_normalizer hQ₂_le_norm
    have hNH_top : N_H = ⊤ := by
      refine eq_top_iff.mpr fun h _ ↦ ?_
      exact (mem_normalizer_subgroupOf_iff hQ_le_H).mpr (hH_le_norm h.2)
    exact hQ_H_not_norm (Subgroup.normalizer_eq_top_iff.mp hNH_top)
  have hm₂_eq_1 : m₂ = 1 := by
    by_contra hm₂_ne
    have hm₂_ge2 : 2 ≤ m₂ := by omega
    have hdvd_pred : ((3 ^ (m₂ - 1) : ℕ) : ℤ) ∣ r - 1 := by
      have hpow : (3 ^ m₂ : ℕ) = 3 * 3 ^ (m₂ - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm₂]
      rw [hpow, Nat.cast_mul, Nat.cast_ofNat] at hdvd_3r
      exact (mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)).mp hdvd_3r
    have h3_dvd_sub : (3 : ℤ) ∣ r - 1 :=
      dvd_trans (by exact_mod_cast dvd_pow_self 3 (by omega : m₂ - 1 ≠ 0)) hdvd_pred
    have h3_not_add : ¬ (3 : ℤ) ∣ r + 1 := fun h3a ↦ by
      have h2 : (3 : ℤ) ∣ (r + 1) - (r - 1) := dvd_sub h3a h3_dvd_sub
      rw [show (r + 1) - (r - 1) = (2 : ℤ) by ring] at h2
      omega
    have h3_not_add_nat : ¬ 3 ∣ (r + 1).natAbs := fun h ↦ h3_not_add (Int.natCast_dvd.mpr h)
    have hcop_pow : Nat.Coprime (3 ^ m₂) (r + 1).natAbs :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3_not_add_nat).pow_left m₂
    have hdvd_nat : 3 ^ m₂ ∣ (r - 1).natAbs * (r + 1).natAbs := by
      rw [← Int.natAbs_mul, ← Int.natCast_dvd]
      exact hdvd_sq
    exact hnot_dvd (Int.natCast_dvd.mpr (hcop_pow.dvd_of_dvd_mul_right hdvd_nat))
  have hconj : a⁻¹ * b * a = b⁻¹ := by
    rw [hm₂_eq_1, pow_one] at hdvd_sq hnot_dvd hb_ord
    have h3_dvd_add : (3 : ℤ) ∣ r + 1 := by
      rcases Int.prime_three.dvd_mul.mp (by simpa using hdvd_sq) with h1 | h2
      · exact absurd (by simpa using h1) hnot_dvd
      · exact h2
    have hmod : r ≡ (-1 : ℤ) [ZMOD ((3 : ℕ) : ℤ)] := by
      rw [Int.modEq_iff_dvd, show (-1 : ℤ) - r = -(r + 1) by ring]
      exact Int.dvd_neg.mpr h3_dvd_add
    rw [hconj_r]
    have hpow_neg : b ^ r = b ^ (-1 : ℤ) := zpow_eq_zpow_iff_modEq.mpr (hb_ord ▸ hmod)
    simpa only [zpow_neg_one] using hpow_neg
  let a_H : H := ⟨a, hQ_le_H ha_mem_Q⟩
  have ha_H_ord : orderOf a_H = 2 ^ m := (Subgroup.orderOf_mk a (hQ_le_H ha_mem_Q)).trans ha_ord
  have hb_H_ord : orderOf b_H = 3 := by
    rw [Subgroup.orderOf_mk b (hQ₂_le_H hb_mem_Q₂), hb_ord, hm₂_eq_1, pow_one]
  have hconj_H : a_H⁻¹ * b_H * a_H = b_H⁻¹ := Subtype.ext hconj
  have hH_card3 : Nat.card H = 3 * 2 ^ m := by
    rw [hH_card, hm₂_eq_1, pow_one, mul_comm]
  obtain ⟨eH⟩ := dyadicThreeMetacyclic_nonempty_mulEquiv hm ha_H_ord hb_H_ord hconj_H hH_card3
  have ht1 : 1 ≤ Nat.card T := Nat.card_pos
  have : NeZero (Nat.card T) := ⟨Nat.card_pos.ne'⟩
  let eT : T ≃* Multiplicative (ZMod (Nat.card T)) :=
    (zmodCyclicMulEquiv hT_cyc).symm.trans
      (mulEquivOfCyclicCardEq (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]))
  exact ⟨m, hm, Nat.card T, ht1, hT_cop6, ⟨hG_equiv.trans (eH.prodCongr eT)⟩⟩

end Papers.arxiv_2502_06400

end
