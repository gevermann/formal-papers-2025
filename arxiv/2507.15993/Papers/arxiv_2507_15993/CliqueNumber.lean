module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ravi Ranjan and Shubh N. Singh,
"On prime coprime graphs of certain finite groups", arXiv:2507.15993 (v1),
https://arxiv.org/abs/2507.15993v1 (DOI: 10.22049/cco.2026.30921.2661).
Original paper copyright (c) 2025 Ravi Ranjan and Shubh N. Singh, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2507_15993/README.md.
-/

import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Papers.arxiv_2507_15993.Preliminaries

/-!
# Clique Numbers of Prime Coprime Graphs of Cyclic, Dihedral, and Generalized Quaternion Groups

This module formalizes Section 5 (*Clique Number*) of Ravi Ranjan and Shubh N. Singh,
*"On prime coprime graphs of certain finite groups"*, `arXiv:2507.15993v1`, determining exact
closed-form formulas and structural identities for the clique numbers of the prime coprime graphs
`Group.primeCoprimeGraph (Multiplicative (ZMod n))`, `Group.primeCoprimeGraph G` for arbitrary
finite cyclic groups `G`, `Group.primeCoprimeGraph (DihedralGroup n)`, and
`Group.primeCoprimeGraph (QuaternionGroup n)`:

1. **Clique number of `Group.primeCoprimeGraph (Multiplicative (ZMod n))` and cyclic groups**:
   - Intrinsic `n.primeFactors` formula (`cliqueNum_primeCoprimeGraph_zmod`): for every `n : ℕ`
     with `[NeZero n]`, `(Group.primeCoprimeGraph (Multiplicative (ZMod n))).cliqueNum` equals
     `1 + (∑ p ∈ n.primeFactors, (p - 1)) + {p ∈ n.primeFactors | p ^ 2 ∣ n}.card +
     n.primeFactors.card * (n.primeFactors.card - 1) / 2`.
   - General finite cyclic group transfer (`cliqueNum_primeCoprimeGraph_of_isCyclic`).
   - Canonical prime-power factorization formula
     (`cliqueNum_primeCoprimeGraph_zmod_of_factorization`) over an indexed family
     `n = ∏ i : Fin k, p i ^ r i` of distinct primes with positive exponents.
2. **Clique number of `Group.primeCoprimeGraph (DihedralGroup n)`**:
   - Using the complete-join isomorphism `DihedralGroup.primeCoprimeGraphJoinIso` from
     `Preliminaries.lean`, `cliqueNum_primeCoprimeGraph_dihedral` proves that
     `(Group.primeCoprimeGraph (DihedralGroup n)).cliqueNum` equals
     `n + (Group.primeCoprimeGraph (Multiplicative (ZMod n))).cliqueNum`.
3. **Clique number of `Group.primeCoprimeGraph (QuaternionGroup n)`**:
   - Odd case (`cliqueNum_primeCoprimeGraph_quaternion_of_odd`):
     `1 + (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).cliqueNum`.
   - Even case (`cliqueNum_primeCoprimeGraph_quaternion_of_even`):
     `(Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).cliqueNum`.
   - Combined parity formula (`cliqueNum_primeCoprimeGraph_quaternion`).

## Main declarations

- `cliqueNum_primeCoprimeGraph_zmod`, `cliqueNum_primeCoprimeGraph_of_isCyclic`,
  `cliqueNum_primeCoprimeGraph_zmod_of_factorization`.
- `cliqueNum_primeCoprimeGraph_dihedral`.
- `cliqueNum_primeCoprimeGraph_quaternion_of_odd`,
  `cliqueNum_primeCoprimeGraph_quaternion_of_even`,
  `cliqueNum_primeCoprimeGraph_quaternion`.

## Source correspondence

Corresponds to Section 5 (`Clique Number`, lines 852–959) of
`arxiv-version-21july2025.tex` (`arXiv:2507.15993v1`):
- `\label{clique_Theta_mZn}`: `cliqueNum_primeCoprimeGraph_zmod`,
  `cliqueNum_primeCoprimeGraph_of_isCyclic`,
  `cliqueNum_primeCoprimeGraph_zmod_of_factorization`.
- `\label{le_join-for-Dn}`: `DihedralGroup.primeCoprimeGraphJoinIso`,
  `DihedralGroup.nonempty_primeCoprimeGraph_join_iso`
  (established in `Papers.arxiv_2507_15993.Preliminaries`).
- Clique number of `Group.primeCoprimeGraph (DihedralGroup n)` (lines 924–931):
  `cliqueNum_primeCoprimeGraph_dihedral`.
- Clique number of `Group.primeCoprimeGraph (QuaternionGroup n)` (lines 939–958):
  `cliqueNum_primeCoprimeGraph_quaternion_of_odd`,
  `cliqueNum_primeCoprimeGraph_quaternion_of_even`,
  `cliqueNum_primeCoprimeGraph_quaternion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_15993

/-! ### 1. Semiprime Divisors and General Clique-Number Upper Bound -/

/-- Semiprime divisors of `m`: squares `p ^ 2` of prime factors `p` of `m` with `p ^ 2 ∣ m`,
together with products `q₁ * q₂` of distinct prime factors `q₁ < q₂` of `m`. -/
private def semiprimeDivisors (m : ℕ) : Finset ℕ :=
  (m.primeFactors.filter (fun p ↦ p ^ 2 ∣ m)).image (· ^ 2) ∪
    ((m.primeFactors ×ˢ m.primeFactors).filter (fun pq ↦ pq.1 < pq.2)).image
      (fun pq ↦ pq.1 * pq.2)

private lemma mem_semiprimeDivisors_iff {m s : ℕ} :
    s ∈ semiprimeDivisors m ↔
      (∃ p ∈ m.primeFactors, p ^ 2 ∣ m ∧ p ^ 2 = s) ∨
        (∃ q₁ ∈ m.primeFactors, ∃ q₂ ∈ m.primeFactors, q₁ < q₂ ∧ q₁ * q₂ = s) := by
  simp only [semiprimeDivisors, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Prod.exists]
  constructor
  · rintro (⟨p, ⟨hp, hdvd⟩, hsq⟩ | ⟨q₁, q₂, ⟨⟨hq₁, hq₂⟩, hlt⟩, hmul⟩)
    · exact Or.inl ⟨p, hp, hdvd, hsq⟩
    · exact Or.inr ⟨q₁, hq₁, q₂, hq₂, hlt, hmul⟩
  · rintro (⟨p, hp, hdvd, hsq⟩ | ⟨q₁, hq₁, q₂, hq₂, hlt, hmul⟩)
    · exact Or.inl ⟨p, ⟨hp, hdvd⟩, hsq⟩
    · exact Or.inr ⟨q₁, q₂, ⟨⟨hq₁, hq₂⟩, hlt⟩, hmul⟩

private lemma prime_sq_ne_mul_primes_of_lt {p q₁ q₂ : ℕ}
    (hp : p.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hlt : q₁ < q₂) :
    p ^ 2 ≠ q₁ * q₂ := by
  intro heq
  have hdvd₁ : q₁ ∣ p ^ 2 := heq ▸ dvd_mul_right q₁ q₂
  have hdvd₂ : q₂ ∣ p ^ 2 := heq ▸ dvd_mul_left q₂ q₁
  have hpq₁ : q₁ = p := (Nat.prime_dvd_prime_iff_eq hq₁ hp).mp (hq₁.dvd_of_dvd_pow hdvd₁)
  have hpq₂ : q₂ = p := (Nat.prime_dvd_prime_iff_eq hq₂ hp).mp (hq₂.dvd_of_dvd_pow hdvd₂)
  omega

private lemma mul_primes_inj_of_lt {q₁ q₂ r₁ r₂ : ℕ}
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime)
    (hq : q₁ < q₂) (hr : r₁ < r₂) (heq : q₁ * q₂ = r₁ * r₂) :
    q₁ = r₁ ∧ q₂ = r₂ := by
  have hdvd₁ : q₁ ∣ r₁ * r₂ := heq ▸ dvd_mul_right q₁ q₂
  rcases hq₁.dvd_mul.mp hdvd₁ with h₁ | h₂
  · have hqr₁ : q₁ = r₁ := (Nat.prime_dvd_prime_iff_eq hq₁ hr₁).mp h₁
    subst hqr₁
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hq₁.pos heq⟩
  · have hqr₂ : q₁ = r₂ := (Nat.prime_dvd_prime_iff_eq hq₁ hr₂).mp h₂
    have hdvd₂ : r₁ ∣ q₁ * q₂ := heq.symm ▸ dvd_mul_right r₁ r₂
    rcases hr₁.dvd_mul.mp hdvd₂ with h₃ | h₄
    · have hrq₁ : r₁ = q₁ := (Nat.prime_dvd_prime_iff_eq hr₁ hq₁).mp h₃
      omega
    · have hrq₂ : r₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hr₁ hq₂).mp h₄
      omega

private lemma card_lt_pairs_eq_choose_two (P : Finset ℕ) :
    ((P ×ˢ P).filter (fun pq ↦ pq.1 < pq.2)).card = P.card * (P.card - 1) / 2 := by
  rw [← Nat.choose_two_right, ← Finset.card_powersetCard 2 P]
  refine Finset.card_bij (fun (pq : ℕ × ℕ) _ ↦ ({pq.1, pq.2} : Finset ℕ)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_product] at hab
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.insert_subset hab.1.1 (Finset.singleton_subset_iff.mpr hab.1.2),
      Finset.card_pair hab.2.ne⟩
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [Finset.mem_filter, Finset.mem_product] at h₁ h₂
    have ha₁ : a₁ ∈ ({a₂, b₂} : Finset ℕ) := heq ▸ Finset.mem_insert_self a₁ {b₁}
    have hb₁ : b₁ ∈ ({a₂, b₂} : Finset ℕ) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₁)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
    ext <;> omega
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
    have haP : a ∈ P := hs.1 (Finset.mem_insert_self a {b})
    have hbP : b ∈ P := hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haP, hbP⟩, hlt⟩, rfl⟩
    · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbP, haP⟩, hgt⟩, ?_⟩
      exact Finset.pair_comm b a

private lemma card_semiprimeDivisors (m : ℕ) :
    (semiprimeDivisors m).card =
      {p ∈ m.primeFactors | p ^ 2 ∣ m}.card +
        m.primeFactors.card * (m.primeFactors.card - 1) / 2 := by
  have hdisj : Disjoint
      ((m.primeFactors.filter (fun p ↦ p ^ 2 ∣ m)).image (· ^ 2))
      (((m.primeFactors ×ˢ m.primeFactors).filter (fun pq ↦ pq.1 < pq.2)).image
        (fun pq ↦ pq.1 * pq.2)) := by
    refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists] at hs₁ hs₂
    obtain ⟨p, ⟨hp, _⟩, rfl⟩ := hs₁
    obtain ⟨q₁, q₂, ⟨⟨hq₁, hq₂⟩, hlt⟩, heq⟩ := hs₂
    exact prime_sq_ne_mul_primes_of_lt (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq₁) (Nat.prime_of_mem_primeFactors hq₂) hlt heq.symm
  have hinj₁ : Set.InjOn (· ^ 2) ((m.primeFactors.filter (fun p ↦ p ^ 2 ∣ m) : Finset ℕ) : Set ℕ) :=
    fun _ _ _ _ heq ↦ Nat.pow_left_injective (by decide : 2 ≠ 0) heq
  have hinj₂ : Set.InjOn (fun pq : ℕ × ℕ ↦ pq.1 * pq.2)
      (((m.primeFactors ×ˢ m.primeFactors).filter (fun pq ↦ pq.1 < pq.2) :
          Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨q₁, q₂⟩ hq ⟨r₁, r₂⟩ hr heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq hr
    obtain ⟨rfl, rfl⟩ := mul_primes_inj_of_lt
      (Nat.prime_of_mem_primeFactors hq.1.1) (Nat.prime_of_mem_primeFactors hq.1.2)
      (Nat.prime_of_mem_primeFactors hr.1.1) (Nat.prime_of_mem_primeFactors hr.1.2)
      hq.2 hr.2 heq
    rfl
  rw [semiprimeDivisors, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injOn hinj₁, Finset.card_image_of_injOn hinj₂,
    card_lt_pairs_eq_choose_two]

private lemma semiprimeDivisors_spec {m s : ℕ} (hs : s ∈ semiprimeDivisors m) :
    s ∣ m ∧ 1 < s ∧ ¬ s.Prime := by
  rcases mem_semiprimeDivisors_iff.mp hs with ⟨p, hp, hdvd, rfl⟩ | ⟨q₁, hq₁, q₂, hq₂, hlt, rfl⟩
  · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    refine ⟨hdvd, ?_, ?_⟩
    · have hp2 : 2 ≤ p := hp_prime.two_le
      nlinarith
    · rw [sq]
      exact Nat.not_prime_mul hp_prime.ne_one hp_prime.ne_one
  · have hq₁_prime : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁
    have hq₂_prime : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂
    have hcop : q₁.Coprime q₂ := (Nat.coprime_primes hq₁_prime hq₂_prime).mpr hlt.ne
    have hdvd : q₁ * q₂ ∣ m :=
      hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq₁)
        (Nat.dvd_of_mem_primeFactors hq₂)
    refine ⟨hdvd, ?_, Nat.not_prime_mul hq₁_prime.ne_one hq₂_prime.ne_one⟩
    have := hq₁_prime.two_le
    have := hq₂_prime.two_le
    nlinarith

private lemma proper_dvd_semiprime_eq_one_or_prime {m s g : ℕ}
    (hs : s ∈ semiprimeDivisors m) (hg : g ∣ s) (hne : g ≠ s) :
    g = 1 ∨ g.Prime := by
  rcases mem_semiprimeDivisors_iff.mp hs with ⟨p, hp, _, rfl⟩ | ⟨q₁, hq₁, q₂, hq₂, hlt, rfl⟩
  · have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp_prime).mp hg
    interval_cases k
    · exact Or.inl rfl
    · rw [pow_one]
      exact Or.inr hp_prime
    · exact False.elim (hne rfl)
  · have hq₁_prime : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁
    have hq₂_prime : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂
    obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hg
    rcases (Nat.dvd_prime hq₁_prime).mp hd₁ with rfl | rfl <;>
      rcases (Nat.dvd_prime hq₂_prime).mp hd₂ with rfl | rfl
    · exact Or.inl rfl
    · rw [one_mul]
      exact Or.inr hq₂_prime
    · rw [mul_one]
      exact Or.inr hq₁_prime
    · exact False.elim (hne rfl)

private lemma eq_of_mem_semiprimeDivisors_of_dvd {m s₁ s₂ : ℕ}
    (hs₁ : s₁ ∈ semiprimeDivisors m) (hs₂ : s₂ ∈ semiprimeDivisors m) (hdvd : s₁ ∣ s₂) :
    s₁ = s₂ := by
  by_contra hne
  obtain ⟨_, hs₁_gt, hs₁_nprime⟩ := semiprimeDivisors_spec hs₁
  rcases proper_dvd_semiprime_eq_one_or_prime hs₂ hdvd hne with h1 | hp
  · omega
  · exact hs₁_nprime hp

private lemma exists_mem_semiprimeDivisors_dvd {m d : ℕ} (hm : m ≠ 0)
    (hd_dvd : d ∣ m) (hd_ne_one : d ≠ 1) (hd_nprime : ¬ d.Prime) :
    ∃ s ∈ semiprimeDivisors m, s ∣ d := by
  set p := d.minFac
  have hp_prime : p.Prime := Nat.minFac_prime hd_ne_one
  have hp_dvd : p ∣ d := Nat.minFac_dvd d
  have hdiv_ne_one : d / p ≠ 1 := by
    intro h1
    have hdp : d = p := by
      have hmul := Nat.mul_div_cancel' hp_dvd
      rw [h1, mul_one] at hmul
      exact hmul.symm
    exact hd_nprime (hdp ▸ hp_prime)
  set q := (d / p).minFac
  have hq_prime : q.Prime := Nat.minFac_prime hdiv_ne_one
  have hq_dvd : q ∣ d / p := Nat.minFac_dvd (d / p)
  have hpq_dvd_d : p * q ∣ d := by
    obtain ⟨c, hc⟩ := hq_dvd
    refine ⟨c, ?_⟩
    calc
      d = p * (d / p) := (Nat.mul_div_cancel' hp_dvd).symm
      _ = p * (q * c) := by rw [hc]
      _ = p * q * c := (mul_assoc p q c).symm
  have hpq_dvd_m : p * q ∣ m := hpq_dvd_d.trans hd_dvd
  have hp_mem : p ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, (dvd_mul_right p q).trans hpq_dvd_m, hm⟩
  have hq_mem : q ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq_prime, (dvd_mul_left q p).trans hpq_dvd_m, hm⟩
  rcases eq_or_ne p q with heq | hne
  · refine ⟨p ^ 2, mem_semiprimeDivisors_iff.mpr (Or.inl ⟨p, hp_mem, ?_, rfl⟩), ?_⟩
    · simpa only [sq, ← heq] using hpq_dvd_m
    · simpa only [sq, ← heq] using hpq_dvd_d
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨p * q,
        mem_semiprimeDivisors_iff.mpr (Or.inr ⟨p, hp_mem, q, hq_mem, hlt, rfl⟩), hpq_dvd_d⟩
    · refine ⟨q * p,
        mem_semiprimeDivisors_iff.mpr (Or.inr ⟨q, hq_mem, p, hp_mem, hgt, rfl⟩), ?_⟩
      rwa [mul_comm]

private lemma cliqueNum_primeCoprimeGraph_le_add_semiprimeDivisors
    {G : Type*} [_root_.Group G] [Finite G] {m : ℕ} (hm : m ≠ 0)
    (hdvd : ∀ g : G, g ∉ Group.primeCoprimeDomSet G → orderOf g ∣ m) :
    (Group.primeCoprimeGraph G).cliqueNum ≤
      (Group.primeCoprimeDomSet G).ncard + (semiprimeDivisors m).card := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨W, hW⟩ := (Group.primeCoprimeGraph G).exists_isNClique_cliqueNum
  rw [← hW.card_eq]
  let S : Finset G := (Group.primeCoprimeDomSet G).toFinset
  have hsplit : W.card ≤ S.card + (W \ S).card := by
    calc
      W.card = (W ∩ S).card + (W \ S).card := (Finset.card_inter_add_card_sdiff W S).symm
      _ ≤ S.card + (W \ S).card :=
        Nat.add_le_add_right (Finset.card_le_card Finset.inter_subset_right) _
  have hS_card : S.card = (Group.primeCoprimeDomSet G).ncard :=
    (Set.ncard_eq_toFinset_card' _).symm
  have hslot : ∀ g ∈ W \ S, ∃ s ∈ semiprimeDivisors m, s ∣ orderOf g := by
    intro g hg
    have hg_notMem : g ∉ Group.primeCoprimeDomSet G := by
      simpa [S] using (Finset.mem_sdiff.mp hg).2
    have hnot : ¬ (orderOf g = 1 ∨ (orderOf g).Prime) := by
      rwa [Group.mem_primeCoprimeDomSet_iff] at hg_notMem
    exact exists_mem_semiprimeDivisors_dvd hm (hdvd g hg_notMem)
      (fun h1 ↦ hnot (Or.inl h1)) (fun hp ↦ hnot (Or.inr hp))
  let f : G → ℕ := fun g ↦
    if hg : g ∈ W \ S then (hslot g hg).choose else 0
  have hf_maps : Set.MapsTo f ↑(W \ S) ↑(semiprimeDivisors m) := by
    intro g hg
    rw [Finset.mem_coe] at hg ⊢
    simp only [f, hg, ↓reduceDIte]
    exact (hslot g hg).choose_spec.1
  have hf_inj : Set.InjOn f ↑(W \ S) := by
    intro u hu v hv heq
    rw [Finset.mem_coe] at hu hv
    by_contra huv
    have huW : u ∈ W := (Finset.mem_sdiff.mp hu).1
    have hvW : v ∈ W := (Finset.mem_sdiff.mp hv).1
    have hadj : (Group.primeCoprimeGraph G).Adj u v := hW.isClique huW hvW huv
    simp only [f, hu, hv, ↓reduceDIte] at heq
    set s := (hslot u hu).choose
    have hs_mem : s ∈ semiprimeDivisors m := (hslot u hu).choose_spec.1
    have hs_u : s ∣ orderOf u := (hslot u hu).choose_spec.2
    have hs_v : s ∣ orderOf v := heq ▸ (hslot v hv).choose_spec.2
    have hs_gcd : s ∣ Nat.gcd (orderOf u) (orderOf v) := Nat.dvd_gcd hs_u hs_v
    obtain ⟨_, hs_gt, hs_nprime⟩ := semiprimeDivisors_spec hs_mem
    rcases (Group.primeCoprimeGraph_adj.mp hadj).2 with h1 | hp
    · rw [h1] at hs_gcd
      have : s ≤ 1 := Nat.le_of_dvd Nat.one_pos hs_gcd
      omega
    · rcases (Nat.dvd_prime hp).mp hs_gcd with hs1 | hseq
      · omega
      · exact hs_nprime (hseq ▸ hp)
  have hsdiff_le : (W \ S).card ≤ (semiprimeDivisors m).card :=
    Finset.card_le_card_of_injOn f hf_maps hf_inj
  omega

/-! ### 2. Clique Number of `Group.primeCoprimeGraph (Multiplicative (ZMod n))` and Cyclic Groups -/

private lemma orderOf_semiprimeRep_zmod {n s : ℕ} [NeZero n] (hs : s ∣ n) (hs_gt : 1 < s) :
    orderOf (Multiplicative.ofAdd ((n / s : ℕ) : ZMod n)) = s := by
  have hn_pos : 0 < n := NeZero.pos n
  have hlt : n / s < n := Nat.div_lt_self hn_pos hs_gt
  rw [Group.orderOf_multiplicative_ofAdd_zmod, ZMod.val_natCast_of_lt hlt,
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd hs), Nat.div_div_self hs hn_pos.ne']

private lemma le_cliqueNum_primeCoprimeGraph_zmod (n : ℕ) [NeZero n] :
    1 + (∑ p ∈ n.primeFactors, (p - 1)) +
        {p ∈ n.primeFactors | p ^ 2 ∣ n}.card +
        n.primeFactors.card * (n.primeFactors.card - 1) / 2 ≤
      (Group.primeCoprimeGraph (Multiplicative (ZMod n))).cliqueNum := by
  classical
  let G := Group.primeCoprimeGraph (Multiplicative (ZMod n))
  let S : Finset (Multiplicative (ZMod n)) :=
    (Group.primeCoprimeDomSet (Multiplicative (ZMod n))).toFinset
  let rep : ℕ → Multiplicative (ZMod n) := fun s ↦ Multiplicative.ofAdd ((n / s : ℕ) : ZMod n)
  let T : Finset (Multiplicative (ZMod n)) := (semiprimeDivisors n).image rep
  have hord : ∀ {s : ℕ}, s ∈ semiprimeDivisors n → orderOf (rep s) = s := by
    intro s hs
    obtain ⟨hdvd, hgt, _⟩ := semiprimeDivisors_spec hs
    exact orderOf_semiprimeRep_zmod hdvd hgt
  have hdisj : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun g hgS hgT ↦ ?_
    rw [Set.mem_toFinset, Group.mem_primeCoprimeDomSet_iff] at hgS
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hgT
    obtain ⟨_, hgt, hnprime⟩ := semiprimeDivisors_spec hs
    rw [hord hs] at hgS
    rcases hgS with h1 | hp
    · omega
    · exact hnprime hp
  have hinj : Set.InjOn rep ↑(semiprimeDivisors n) := by
    intro s₁ hs₁ s₂ hs₂ heq
    rw [Finset.mem_coe] at hs₁ hs₂
    calc
      s₁ = orderOf (rep s₁) := (hord hs₁).symm
      _ = orderOf (rep s₂) := congrArg orderOf heq
      _ = s₂ := hord hs₂
  have hT_clique : G.IsClique ↑T := by
    intro u hu v hv huv
    rw [Finset.mem_coe] at hu hv
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s₂, hs₂, rfl⟩ := Finset.mem_image.mp hv
    have hs_ne : s₁ ≠ s₂ := fun h ↦ huv (congrArg rep h)
    rw [Group.primeCoprimeGraph_adj, hord hs₁, hord hs₂]
    refine ⟨huv, ?_⟩
    have hg_ne : Nat.gcd s₁ s₂ ≠ s₁ := by
      intro hg_eq
      have hdvd : s₁ ∣ s₂ := hg_eq ▸ Nat.gcd_dvd_right s₁ s₂
      exact hs_ne (eq_of_mem_semiprimeDivisors_of_dvd hs₁ hs₂ hdvd)
    exact proper_dvd_semiprime_eq_one_or_prime hs₁ (Nat.gcd_dvd_left s₁ s₂) hg_ne
  have hW_clique : G.IsClique ↑(S ∪ T) := by
    intro u hu v hv huv
    rw [Finset.coe_union, Set.mem_union] at hu hv
    rcases hu with huS | huT
    · have hu_dom : u ∈ Group.primeCoprimeDomSet (Multiplicative (ZMod n)) := by
        simpa [S] using huS
      exact (Group.isUniversal_primeCoprimeGraph_iff u).mpr hu_dom huv
    · rcases hv with hvS | hvT
      · have hv_dom : v ∈ Group.primeCoprimeDomSet (Multiplicative (ZMod n)) := by
          simpa [S] using hvS
        exact ((Group.isUniversal_primeCoprimeGraph_iff v).mpr hv_dom huv.symm).symm
      · exact hT_clique huT hvT huv
  have hle : (S ∪ T).card ≤ G.cliqueNum := hW_clique.card_le_cliqueNum
  have hS_card : S.card = 1 + ∑ p ∈ n.primeFactors, (p - 1) := by
    rw [← Set.ncard_eq_toFinset_card', Group.ncard_primeCoprimeDomSet_multiplicative_zmod]
  have hT_card : T.card =
      {p ∈ n.primeFactors | p ^ 2 ∣ n}.card +
        n.primeFactors.card * (n.primeFactors.card - 1) / 2 := by
    rw [Finset.card_image_of_injOn hinj, card_semiprimeDivisors]
  rw [Finset.card_union_of_disjoint hdisj, hS_card, hT_card, ← add_assoc] at hle
  exact hle

/-- Closed-form clique number of `Group.primeCoprimeGraph (Multiplicative (ZMod n))` for every
`n : ℕ` with `[NeZero n]`: `(Group.primeCoprimeGraph (Multiplicative (ZMod n))).cliqueNum` equals
`1 + (∑ p ∈ n.primeFactors, (p - 1)) + {p ∈ n.primeFactors | p ^ 2 ∣ n}.card +
n.primeFactors.card * (n.primeFactors.card - 1) / 2`
(holding both for `1 < n` and trivially at `n = 1`, where both sides equal `1`). -/
theorem cliqueNum_primeCoprimeGraph_zmod (n : ℕ) [NeZero n] :
    (Group.primeCoprimeGraph (Multiplicative (ZMod n))).cliqueNum =
      1 + (∑ p ∈ n.primeFactors, (p - 1)) +
        {p ∈ n.primeFactors | p ^ 2 ∣ n}.card +
        n.primeFactors.card * (n.primeFactors.card - 1) / 2 := by
  refine le_antisymm ?_ (le_cliqueNum_primeCoprimeGraph_zmod n)
  have hle := cliqueNum_primeCoprimeGraph_le_add_semiprimeDivisors
    (G := Multiplicative (ZMod n)) (NeZero.ne n)
    (fun g _ ↦ Group.orderOf_multiplicative_zmod_dvd g)
  rw [Group.ncard_primeCoprimeDomSet_multiplicative_zmod, card_semiprimeDivisors, ← add_assoc]
    at hle
  exact hle

/-- Closed-form clique number of `Group.primeCoprimeGraph G` for any finite cyclic group `G` in
terms of `(Nat.card G).primeFactors`. -/
theorem cliqueNum_primeCoprimeGraph_of_isCyclic {G : Type*} [_root_.Group G] [IsCyclic G]
    [Finite G] :
    (Group.primeCoprimeGraph G).cliqueNum =
      1 + (∑ p ∈ (Nat.card G).primeFactors, (p - 1)) +
        {p ∈ (Nat.card G).primeFactors | p ^ 2 ∣ Nat.card G}.card +
        (Nat.card G).primeFactors.card * ((Nat.card G).primeFactors.card - 1) / 2 := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨gen, hgen⟩ := IsCyclic.exists_generator (α := G)
  let e : G ≃* Multiplicative (ZMod (Nat.card G)) :=
    (zmodMulEquivOfGenerator hgen rfl).symm
  rw [_root_.SimpleGraph.cliqueNum_congr (MulEquiv.primeCoprimeGraphIso e),
    cliqueNum_primeCoprimeGraph_zmod]

private lemma prime_dvd_finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℕ} {q : ℕ}
    (hq : q.Prime) (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact False.elim (hq.not_dvd_one hdvd)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hq.dvd_mul.mp hdvd with hfa | hs
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨i, hi, hfi⟩ := ih hs
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

private lemma primeFactors_eq_image_of_factorization {k n : ℕ} {p r : Fin k → ℕ}
    (hp : ∀ i, (p i).Prime) (hr : ∀ i, 0 < r i) (hfac : n = ∏ i, p i ^ r i) :
    n.primeFactors = Finset.univ.image p := by
  subst hfac
  have hne : ∏ i : Fin k, p i ^ r i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (r i) (hp i).ne_zero
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hq_prime, hq_dvd, _⟩
    obtain ⟨i, _, hi⟩ := prime_dvd_finset_prod Finset.univ hq_prime hq_dvd
    exact ⟨i, ((Nat.prime_dvd_prime_iff_eq hq_prime (hp i)).mp (hq_prime.dvd_of_dvd_pow hi)).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨hp i, ?_, hne⟩
    exact dvd_trans (dvd_pow_self (p i) (hr i).ne')
      (Finset.dvd_prod_of_mem (fun j ↦ p j ^ r j) (Finset.mem_univ i))

/-- Canonical prime-power factorization formula for the clique number of
`Group.primeCoprimeGraph (Multiplicative (ZMod n))`: if `1 < n` has canonical factorization
`n = ∏ i : Fin k, p i ^ r i` into pairwise distinct primes `p i` with positive exponents
`0 < r i`, then `(Group.primeCoprimeGraph (Multiplicative (ZMod n))).cliqueNum` equals
`1 + (∑ i : Fin k, (p i - 1)) + (Finset.univ.filter fun i : Fin k ↦ p i ^ 2 ∣ n).card +
k * (k - 1) / 2`. -/
theorem cliqueNum_primeCoprimeGraph_zmod_of_factorization {k n : ℕ} {p r : Fin k → ℕ}
    (hn : 1 < n) (hp_inj : Function.Injective p) (hp : ∀ i, (p i).Prime)
    (hr : ∀ i, 0 < r i) (hfac : n = ∏ i, p i ^ r i) :
    (Group.primeCoprimeGraph (Multiplicative (ZMod n))).cliqueNum =
      1 + (∑ i : Fin k, (p i - 1)) +
        (Finset.univ.filter fun i : Fin k ↦ p i ^ 2 ∣ n).card +
        k * (k - 1) / 2 := by
  have : NeZero n := ⟨by omega⟩
  have hpf : n.primeFactors = Finset.univ.image p :=
    primeFactors_eq_image_of_factorization hp hr hfac
  have hsum : ∑ q ∈ n.primeFactors, (q - 1) = ∑ i : Fin k, (p i - 1) := by
    rw [hpf, Finset.sum_image (fun i _ j _ hij ↦ hp_inj hij)]
  have hsq : {q ∈ n.primeFactors | q ^ 2 ∣ n}.card =
      (Finset.univ.filter fun i : Fin k ↦ p i ^ 2 ∣ n).card := by
    have himg : {q ∈ n.primeFactors | q ^ 2 ∣ n} =
        (Finset.univ.filter fun i : Fin k ↦ p i ^ 2 ∣ n).image p := by
      ext q
      simp only [hpf, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, hdvd⟩
        exact ⟨i, hdvd, rfl⟩
      · rintro ⟨i, hdvd, rfl⟩
        exact ⟨⟨i, rfl⟩, hdvd⟩
    rw [himg, Finset.card_image_of_injective _ hp_inj]
  have hcard : n.primeFactors.card = k := by
    rw [hpf, Finset.card_image_of_injective _ hp_inj, Finset.card_fin]
  rw [cliqueNum_primeCoprimeGraph_zmod, hsum, hsq, hcard]

/-! ### 3. Clique Number of `Group.primeCoprimeGraph (DihedralGroup n)` -/

/-- For every `n : ℕ` with `[NeZero n]`, the clique number of
`Group.primeCoprimeGraph (DihedralGroup n)` equals
`n + (Group.primeCoprimeGraph (Multiplicative (ZMod n))).cliqueNum`. -/
theorem cliqueNum_primeCoprimeGraph_dihedral (n : ℕ) [NeZero n] :
    (Group.primeCoprimeGraph (_root_.DihedralGroup n)).cliqueNum =
      n + (Group.primeCoprimeGraph (Multiplicative (ZMod n))).cliqueNum := by
  rw [_root_.SimpleGraph.cliqueNum_congr (DihedralGroup.primeCoprimeGraphJoinIso n),
    _root_.SimpleGraph.cliqueNum_join_top_right, add_comm]

/-! ### 4. Clique Number of `Group.primeCoprimeGraph (QuaternionGroup n)` -/

/-- When `n` is odd, the clique number of `Group.primeCoprimeGraph (QuaternionGroup n)` equals
`1 + (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).cliqueNum`. -/
theorem cliqueNum_primeCoprimeGraph_quaternion_of_odd {n : ℕ} (hn : Odd n) :
    (Group.primeCoprimeGraph (_root_.QuaternionGroup n)).cliqueNum =
      1 + (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).cliqueNum := by
  have h2n_pos : 0 < 2 * n := Nat.mul_pos (by decide) hn.pos
  have : NeZero (2 * n) := ⟨h2n_pos.ne'⟩
  have : Nonempty (Fin (2 * n)) := Fin.pos_iff_nonempty.mp h2n_pos
  rw [_root_.SimpleGraph.cliqueNum_congr (QuaternionGroup.primeCoprimeGraphJoinIsoOfOdd hn),
    _root_.SimpleGraph.cliqueNum_join_bot_right, add_comm]

/-- When `n ≠ 0` is even, the clique number of `Group.primeCoprimeGraph (QuaternionGroup n)`
equals `(Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).cliqueNum`. -/
theorem cliqueNum_primeCoprimeGraph_quaternion_of_even {n : ℕ} [NeZero n] (hn : Even n) :
    (Group.primeCoprimeGraph (_root_.QuaternionGroup n)).cliqueNum =
      (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).cliqueNum := by
  have h2n_ne : 2 * n ≠ 0 := mul_ne_zero two_ne_zero (NeZero.ne n)
  have : NeZero (2 * n) := ⟨h2n_ne⟩
  refine le_antisymm ?_ ?_
  · have h4_dvd : 4 ∣ 2 * n := by
      rcases hn with ⟨k, rfl⟩
      exact ⟨k, by ring⟩
    have hdvd : ∀ g : _root_.QuaternionGroup n,
        g ∉ Group.primeCoprimeDomSet (_root_.QuaternionGroup n) →
        orderOf g ∣ 2 * n := by
      rintro (i | i) _
      · rw [QuaternionGroup.orderOf_a_eq]
        exact Group.orderOf_multiplicative_zmod_dvd (Multiplicative.ofAdd i)
      · rw [_root_.QuaternionGroup.orderOf_xa]
        exact h4_dvd
    have hle := cliqueNum_primeCoprimeGraph_le_add_semiprimeDivisors h2n_ne hdvd
    rw [QuaternionGroup.ncard_primeCoprimeDomSet, card_semiprimeDivisors, ← add_assoc,
      ← cliqueNum_primeCoprimeGraph_zmod (2 * n)] at hle
    exact hle
  · calc
      (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).cliqueNum =
          ((Group.primeCoprimeGraph (_root_.QuaternionGroup n)).induce
            (Set.range (_root_.QuaternionGroup.a (n := n)))).cliqueNum :=
        (_root_.SimpleGraph.cliqueNum_congr (QuaternionGroup.primeCoprimeGraphInduceRangeA n)).symm
      _ ≤ (Group.primeCoprimeGraph (_root_.QuaternionGroup n)).cliqueNum :=
        _root_.SimpleGraph.cliqueNum_induce_le _

/-- Parity-split formula for the clique number of `Group.primeCoprimeGraph (QuaternionGroup n)`
for every `n : ℕ` with `[NeZero n]`: equal to
`(Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).cliqueNum` when `Even n`, and
`1 + (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).cliqueNum` otherwise. -/
theorem cliqueNum_primeCoprimeGraph_quaternion (n : ℕ) [NeZero n] :
    (Group.primeCoprimeGraph (_root_.QuaternionGroup n)).cliqueNum =
      if Even n then
        (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).cliqueNum
      else
        1 + (Group.primeCoprimeGraph (Multiplicative (ZMod (2 * n)))).cliqueNum := by
  split_ifs with hn
  · exact cliqueNum_primeCoprimeGraph_quaternion_of_even hn
  · exact cliqueNum_primeCoprimeGraph_quaternion_of_odd (Nat.not_even_iff_odd.mp hn)

end Papers.arxiv_2507_15993
