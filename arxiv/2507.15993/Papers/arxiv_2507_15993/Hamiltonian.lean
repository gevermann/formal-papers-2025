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

public import PaperLib.Combinatorics.SimpleGraph.Toughness
public import Papers.arxiv_2507_15993.Preliminaries

/-!
# Hamiltonian Prime Coprime Graphs of Cyclic, Dihedral, and Generalized Quaternion Groups

This module formalizes Section 4 (*Hamiltonian Graphs*) of Ravi Ranjan and Shubh N. Singh,
*"On prime coprime graphs of certain finite groups"*, `arXiv:2507.15993v1`, together with the
elementary Euler totient inequality comparing `1 + ∑ p ∈ n.primeFactors, (p - 1)` against
`n.totient`:

1. **Ranjan–Singh Euler totient inequality**:
   - For every `n : ℕ` outside `{0, 1, 2, 4}` and not of the form `p` or `2 * p` for an odd prime
     `p`, we have `1 + ∑ p ∈ n.primeFactors, (p - 1) ≤ n.totient`, with strict inequality whenever
     `n ≠ 12` and `n ≠ 30`.
2. **Hamiltonicity of `Group.primeCoprimeGraph (Multiplicative (ZMod n))` and cyclic groups**:
   - A cyclic prime coprime graph admits a Hamiltonian cycle if and only if its order belongs to
     `{4, p, 2 * p}` for an odd prime `p`.
   - Under Mathlib's `SimpleGraph.IsHamiltonian` convention (where singletons are Hamiltonian),
     `Group.primeCoprimeGraph (Multiplicative (ZMod n))` (`n ≠ 0`) is Hamiltonian if and only if
     `n = 1 ∨ n = 4 ∨ ∃ p, p.Prime ∧ Odd p ∧ (n = p ∨ n = 2 * p)`.
3. **Hamiltonicity of `Group.primeCoprimeGraph (DihedralGroup n)`**:
   - For every `2 ≤ n`, `Group.primeCoprimeGraph (DihedralGroup n)` is Hamiltonian by Dirac's
     criterion, and `Group.primeCoprimeGraph (DihedralGroup n)` admits a Hamiltonian cycle if and
     only if `2 ≤ n`.
4. **Hamiltonicity of `Group.primeCoprimeGraph (QuaternionGroup n)`**:
   - For every `n ≠ 0`, `Group.primeCoprimeGraph (QuaternionGroup n)` is Hamiltonian if and only if
     `Odd n`, and `Group.primeCoprimeGraph (QuaternionGroup n)` admits a Hamiltonian cycle if and
     only if `Odd n`.

## Main declarations

- `Nat.one_add_sum_primeFactors_le_totient`, `Nat.one_add_sum_primeFactors_lt_totient`.
- `Group.exists_isHamiltonianCycle_primeCoprimeGraph_zmod_iff`,
  `Group.isHamiltonian_primeCoprimeGraph_zmod_iff_of_two_le`,
  `Group.isHamiltonian_primeCoprimeGraph_zmod_iff`,
  `Group.exists_isHamiltonianCycle_primeCoprimeGraph_iff_of_isCyclic`.
- `DihedralGroup.isHamiltonian_primeCoprimeGraph`,
  `DihedralGroup.exists_isHamiltonianCycle_primeCoprimeGraph_iff`.
- `QuaternionGroup.isHamiltonian_primeCoprimeGraph_iff`,
  `QuaternionGroup.exists_isHamiltonianCycle_primeCoprimeGraph_iff`.

## Source correspondence

Corresponds to Section 4 (`Hamiltonian Graphs`) of
`arxiv-version-21july2025.tex` (`arXiv:2507.15993v1`):
- `\label{pr_necessary-for-Hamiltonian}`:
  `SimpleGraph.IsHamiltonian.card_connectedComponent_induce_compl_le`,
  `SimpleGraph.not_exists_isHamiltonianCycle_of_ncard_lt_card_connectedComponent`
  (established in `PaperLib.Combinatorics.SimpleGraph.Toughness`).
- `\label{dirak_theorem}`: `SimpleGraph.isHamiltonian_of_dirac`
  (established in `PaperLib.Combinatorics.SimpleGraph.Hamiltonian`).
- Totient inequality used in the non-Hamiltonian branches of the cyclic and dicyclic proofs:
  `Nat.one_add_sum_primeFactors_le_totient`, `Nat.one_add_sum_primeFactors_lt_totient`.
- Characterization of Hamiltonicity for finite cyclic groups:
  `Group.exists_isHamiltonianCycle_primeCoprimeGraph_zmod_iff`,
  `Group.isHamiltonian_primeCoprimeGraph_zmod_iff_of_two_le`,
  `Group.isHamiltonian_primeCoprimeGraph_zmod_iff`,
  `Group.exists_isHamiltonianCycle_primeCoprimeGraph_iff_of_isCyclic`.
- Hamiltonicity of dihedral groups (generalized to `2 ≤ n`):
  `DihedralGroup.isHamiltonian_primeCoprimeGraph`,
  `DihedralGroup.exists_isHamiltonianCycle_primeCoprimeGraph_iff`.
- Characterization of Hamiltonicity for generalized quaternion (dicyclic) groups (generalized to
  all `n ≠ 0` / all `n : ℕ`):
  `QuaternionGroup.isHamiltonian_primeCoprimeGraph_iff`,
  `QuaternionGroup.exists_isHamiltonianCycle_primeCoprimeGraph_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_15993

/-! ### 1. Ranjan–Singh Euler Totient Inequality -/

namespace Nat

private lemma three_primes_ineq {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) :
    1 + (p - 1 + (q - 1 + (r - 1))) ≤ (p - 1) * ((q - 1) * (r - 1)) ∧
      8 ≤ (p - 1) * ((q - 1) * (r - 1)) ∧
      ((p, q, r) ≠ (2, 3, 5) →
        1 + (p - 1 + (q - 1 + (r - 1))) < (p - 1) * ((q - 1) * (r - 1))) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hq3 : 3 ≤ q := by omega
  have hr4 : 4 ≤ r := by omega
  have hr5 : 5 ≤ r := by
    by_contra h
    have hr4eq : r = 4 := by omega
    rw [hr4eq] at hr
    exact absurd hr (by decide)
  rcases eq_or_lt_of_le hp2 with rfl | hp3
  · rcases eq_or_lt_of_le hq3 with rfl | hq4
    · rcases eq_or_lt_of_le hr5 with rfl | hr6
      · refine ⟨by omega, by omega, fun h ↦ absurd rfl h⟩
      · refine ⟨by omega, by omega, fun _ ↦ by omega⟩
    · have hq5 : 5 ≤ q := by
        by_contra h
        have hq4eq : q = 4 := by omega
        rw [hq4eq] at hq
        exact absurd hq (by decide)
      have hr7 : 7 ≤ r := by
        by_contra h
        have hr6eq : r = 6 := by omega
        rw [hr6eq] at hr
        exact absurd hr (by decide)
      set b := q - 1
      set c := r - 1
      have hqb : 4 ≤ b := by omega
      have hrc : 6 ≤ c := by omega
      refine ⟨by nlinarith, by nlinarith, fun _ ↦ by nlinarith⟩
  · set a := p - 1
    set b := q - 1
    set c := r - 1
    have hpa : 2 ≤ a := by omega
    have hqb : 3 ≤ b := by omega
    have hrc : 4 ≤ c := by omega
    have h1 : 1 + (a + (b + c)) < a * (b * c) := by
      have hbc : 12 ≤ b * c := by nlinarith
      nlinarith
    refine ⟨h1.le, by nlinarith, fun _ ↦ h1⟩

private lemma one_add_sum_le_prod_of_three_le :
    ∀ k : ℕ, 3 ≤ k → ∀ S : Finset ℕ, S.card = k → (∀ p ∈ S, p.Prime) →
      1 + (∑ p ∈ S, (p - 1)) ≤ ∏ p ∈ S, (p - 1) ∧
        8 ≤ ∏ p ∈ S, (p - 1) ∧
        (4 ≤ k ∨ S ≠ {2, 3, 5} → 1 + (∑ p ∈ S, (p - 1)) < ∏ p ∈ S, (p - 1)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro S hS hprime
    let p := S.min' (Finset.card_pos.mp (by omega))
    have hpS : p ∈ S := Finset.min'_mem _ _
    let S1 := S.erase p
    have hS1_card : S1.card = 2 := by rw [Finset.card_erase_of_mem hpS, hS]
    let q := S1.min' (Finset.card_pos.mp (by omega))
    have hqS1 : q ∈ S1 := Finset.min'_mem _ _
    have hqS : q ∈ S := Finset.mem_of_mem_erase hqS1
    have hpq : p < q := lt_of_le_of_ne (Finset.min'_le S q hqS)
      (Finset.ne_of_mem_erase hqS1).symm
    let S2 := S1.erase q
    have hS2_card : S2.card = 1 := by rw [Finset.card_erase_of_mem hqS1, hS1_card]
    obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hS2_card
    have hrS2 : r ∈ S2 := hr_eq ▸ Finset.mem_singleton_self r
    have hrS1 : r ∈ S1 := Finset.mem_of_mem_erase hrS2
    have hrS : r ∈ S := Finset.mem_of_mem_erase hrS1
    have hqr : q < r := lt_of_le_of_ne (Finset.min'_le S1 r hrS1)
      (Finset.ne_of_mem_erase hrS2).symm
    have hS_eq : S = {p, q, r} := by
      have h1 : insert q {r} = S1 := by rw [← hr_eq, Finset.insert_erase hqS1]
      rw [h1, Finset.insert_erase hpS]
    have hp_not : p ∉ ({q, r} : Finset ℕ) := by simp [hpq.ne, (hpq.trans hqr).ne]
    have hq_not : q ∉ ({r} : Finset ℕ) := by simp [hqr.ne]
    have hineq := three_primes_ineq (hprime p hpS) (hprime q hqS) (hprime r hrS) hpq hqr
    rw [hS_eq, Finset.sum_insert hp_not, Finset.sum_insert hq_not, Finset.sum_singleton,
      Finset.prod_insert hp_not, Finset.prod_insert hq_not, Finset.prod_singleton]
    refine ⟨hineq.1, hineq.2.1, fun h ↦ ?_⟩
    rcases h with h4 | hne
    · omega
    · refine hineq.2.2 fun heq ↦ hne ?_
      have hpeq : p = 2 := by simpa using congrArg (fun t : ℕ × ℕ × ℕ ↦ t.1) heq
      have hqeq : q = 3 := by simpa using congrArg (fun t : ℕ × ℕ × ℕ ↦ t.2.1) heq
      have hreq : r = 5 := by simpa using congrArg (fun t : ℕ × ℕ × ℕ ↦ t.2.2) heq
      rw [hpeq, hqeq, hreq]
  | succ k hk ih =>
    intro S hS hprime
    let q := S.max' (Finset.card_pos.mp (by omega))
    have hqS : q ∈ S := Finset.max'_mem _ _
    let T := S.erase q
    have hT_card : T.card = k := by rw [Finset.card_erase_of_mem hqS, hS]; omega
    have hT_prime : ∀ p ∈ T, p.Prime := fun p hp ↦ hprime p (Finset.mem_of_mem_erase hp)
    have hih := ih T hT_card hT_prime
    have hq_gt : ∀ p ∈ T, p < q := fun p hp ↦
      lt_of_le_of_ne (Finset.le_max' S p (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp)
    have hq7 : 7 ≤ q := by
      by_contra hlt
      have hT_sub : T ⊆ {2, 3, 5} := by
        intro p hp
        have hp_lt : p < q := hq_gt p hp
        have hp_pr : p.Prime := hT_prime p hp
        have hp2 : 2 ≤ p := hp_pr.two_le
        have hp5 : p ≤ 5 := by omega
        interval_cases p
        · simp
        · simp
        · exact absurd hp_pr (by decide)
        · simp
      have hT_le : T.card ≤ 3 := (Finset.card_le_card hT_sub).trans (by decide)
      by_cases hk3 : k = 3
      · have h235 : ({2, 3, 5} : Finset ℕ).card ≤ T.card := by
          have : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
          omega
        have hT_eq : T = {2, 3, 5} := Finset.eq_of_subset_of_card_le hT_sub h235
        have h5T : 5 ∈ T := by rw [hT_eq]; simp
        have h5q : 5 < q := hq_gt 5 h5T
        have hq6 : q = 6 := by omega
        exact absurd (hq6 ▸ hprime q hqS) (by decide)
      · omega
    have hS_ins : insert q T = S := Finset.insert_erase hqS
    have hq_not : q ∉ T := Finset.notMem_erase q S
    rw [← hS_ins, Finset.sum_insert hq_not, Finset.prod_insert hq_not]
    set Q := q - 1
    set P := ∏ p ∈ T, (p - 1)
    set L := ∑ p ∈ T, (p - 1)
    have hQ6 : 6 ≤ Q := by omega
    have h1 : 1 + L ≤ P := hih.1
    have h2 : 8 ≤ P := hih.2.1
    have hlt_main : 1 + (Q + L) < Q * P := by nlinarith
    refine ⟨hlt_main.le, by nlinarith, fun _ ↦ hlt_main⟩

private lemma prod_primeFactors_sub_one_le_totient (n : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (p - 1) ≤ n.totient := by
  rw [Nat.totient_eq_prod_primeFactors_pow_sub hn]
  refine Finset.prod_le_prod fun p hp ↦ ?_
  have hk_pos : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  have hp_pos : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
  calc
    p - 1 = 1 * (p - 1) := (one_mul _).symm
    _ ≤ p ^ (n.factorization p - 1) * (p - 1) :=
      Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
    _ = p ^ n.factorization p - p ^ (n.factorization p - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_succ, Nat.sub_add_cancel hk_pos]

/-- Strict Ranjan–Singh Euler totient inequality: if `n ∉ {0, 1, 2, 4}` is neither an odd prime
nor twice an odd prime, and `n ≠ 12` and `n ≠ 30`, then
`1 + ∑ p ∈ n.primeFactors, (p - 1) < n.totient`. -/
theorem one_add_sum_primeFactors_lt_totient {n : ℕ}
    (hn : n ∉ ({0, 1, 2, 4} : Set ℕ))
    (hp : ¬ ∃ p : ℕ, p.Prime ∧ Odd p ∧ (n = p ∨ n = 2 * p))
    (hn12 : n ≠ 12) (hn30 : n ≠ 30) :
    1 + ∑ p ∈ n.primeFactors, (p - 1) < n.totient := by
  have hn0 : n ≠ 0 := fun h ↦ hn (by simp [h])
  have hn1 : n ≠ 1 := fun h ↦ hn (by simp [h])
  have hn2 : n ≠ 2 := fun h ↦ hn (by simp [h])
  have hn4 : n ≠ 4 := fun h ↦ hn (by simp [h])
  rcases lt_trichotomy n.primeFactors.card 2 with hk_lt | hk2 | hk_ge
  · have hk01 : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 := by omega
    rcases hk01 with hk0 | hk1
    · rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at hk0
      rcases hk0 with rfl | rfl <;> contradiction
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hk1
      have hpS : p ∈ n.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hpS
      have ha_pos : 1 ≤ n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hpS))
      have hn_eq : n = p ^ n.factorization p := by
        nth_rw 1 [← Nat.prod_factorization_pow_eq_self hn0]
        rw [Finsupp.prod, Nat.support_factorization, hp_eq, Finset.prod_singleton]
      have ha2 : 2 ≤ n.factorization p := by
        by_contra hlt
        have ha1 : n.factorization p = 1 := by omega
        rw [ha1, pow_one] at hn_eq
        rcases hp_pr.eq_two_or_odd with rfl | hodd
        · exact hn2 hn_eq
        · exact hp ⟨p, hp_pr, Nat.odd_iff.mpr hodd, Or.inl hn_eq⟩
      rw [Nat.totient_eq_prod_primeFactors_pow_sub hn0, hp_eq, Finset.sum_singleton,
        Finset.prod_singleton]
      have hsum : 1 + (p - 1) = p := by have := hp_pr.one_lt; omega
      rw [hsum]
      have hfac : p ^ n.factorization p - p ^ (n.factorization p - 1) =
          p ^ (n.factorization p - 1) * (p - 1) := by
        rw [Nat.mul_sub, mul_one, ← pow_succ, Nat.sub_add_cancel ha_pos]
      rw [hfac]
      rcases hp_pr.eq_two_or_odd with rfl | hodd
      · have ha3 : 3 ≤ n.factorization 2 := by
          by_contra hlt
          have ha2' : n.factorization 2 = 2 := by omega
          rw [ha2'] at hn_eq
          exact hn4 hn_eq
        have hpow : 4 ≤ 2 ^ (n.factorization 2 - 1) := by
          calc
            4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (n.factorization 2 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
        have hpow : p ≤ p ^ (n.factorization p - 1) := by
          simpa using Nat.pow_le_pow_right hp_pr.pos (by omega : 1 ≤ n.factorization p - 1)
        nlinarith
  · obtain ⟨x, y, hxy, hpf_eq⟩ := Finset.card_eq_two.mp hk2
    obtain ⟨p, q, hpq, hpqf⟩ : ∃ p q : ℕ, p < q ∧ n.primeFactors = {p, q} := by
      rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨x, y, h, hpf_eq⟩
      · exact ⟨y, x, h, by rw [Finset.pair_comm]; exact hpf_eq⟩
    have hpS : p ∈ n.primeFactors := hpqf ▸ Finset.mem_insert_self p {q}
    have hqS : q ∈ n.primeFactors := hpqf ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqS
    have ha_pos : 1 ≤ n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hpS))
    have hb_pos : 1 ≤ n.factorization q :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hqS))
    have hn_eq : n = p ^ n.factorization p * q ^ n.factorization q := by
      nth_rw 1 [← Nat.prod_factorization_pow_eq_self hn0]
      rw [Finsupp.prod, Nat.support_factorization, hpqf,
        Finset.prod_pair hpq.ne]
    rw [Nat.totient_eq_prod_primeFactors_pow_sub hn0, hpqf,
      Finset.sum_pair hpq.ne, Finset.prod_pair hpq.ne]
    have hfacp : p ^ n.factorization p - p ^ (n.factorization p - 1) =
        p ^ (n.factorization p - 1) * (p - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_succ, Nat.sub_add_cancel ha_pos]
    have hfacq : q ^ n.factorization q - q ^ (n.factorization q - 1) =
        q ^ (n.factorization q - 1) * (q - 1) := by
      rw [Nat.mul_sub, mul_one, ← pow_succ, Nat.sub_add_cancel hb_pos]
    rw [hfacp, hfacq]
    have hp2 : 2 ≤ p := hp_pr.two_le
    rcases eq_or_lt_of_le hp2 with rfl | hp3
    · have hq3 : 3 ≤ q := by omega
      have hq_odd : Odd q := hq_pr.odd_of_ne_two (by omega)
      have ha1_le : 1 ≤ 2 ^ (n.factorization 2 - 1) := Nat.one_le_pow _ _ (by omega)
      have hb1_le : 1 ≤ q ^ (n.factorization q - 1) := Nat.one_le_pow _ _ hq_pr.pos
      rcases eq_or_lt_of_le hb_pos with hb1 | hb2
      · have ha2 : 2 ≤ n.factorization 2 := by
          by_contra hlt
          have ha1 : n.factorization 2 = 1 := by omega
          rw [ha1, ← hb1, pow_one, pow_one] at hn_eq
          exact hp ⟨q, hq_pr, hq_odd, Or.inr hn_eq⟩
        rcases eq_or_lt_of_le ha2 with ha2_eq | ha3
        · have hq5 : 5 ≤ q := by
            by_contra hlt
            have hq34 : q = 3 ∨ q = 4 := by omega
            rcases hq34 with rfl | rfl
            · rw [← ha2_eq, ← hb1] at hn_eq
              exact hn12 (by simpa using hn_eq)
            · exact absurd hq_pr (by decide)
          have hpow2 : 2 ^ (n.factorization 2 - 1) = 2 := by
            rw [← ha2_eq]
            norm_num
          rw [hpow2]
          have hqb : 1 * (q - 1) ≤ q ^ (n.factorization q - 1) * (q - 1) :=
            Nat.mul_le_mul_right _ hb1_le
          omega
        · have hpow4 : 4 ≤ 2 ^ (n.factorization 2 - 1) := by
            calc
              4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ (n.factorization 2 - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have h1 : 4 * (q - 1) ≤ 2 ^ (n.factorization 2 - 1) * (2 - 1) *
              (q ^ (n.factorization q - 1) * (q - 1)) := by
            have hqb : 1 * (q - 1) ≤ q ^ (n.factorization q - 1) * (q - 1) :=
              Nat.mul_le_mul_right _ hb1_le
            have h21 : 4 ≤ 2 ^ (n.factorization 2 - 1) * (2 - 1) := by omega
            calc
              4 * (q - 1) = 4 * (1 * (q - 1)) := by ring
              _ ≤ 2 ^ (n.factorization 2 - 1) * (2 - 1) *
                  (q ^ (n.factorization q - 1) * (q - 1)) := Nat.mul_le_mul h21 hqb
          omega
      · have hpowq : q ≤ q ^ (n.factorization q - 1) := by
          simpa using Nat.pow_le_pow_right hq_pr.pos (by omega : 1 ≤ n.factorization q - 1)
        have h1 : q * (q - 1) ≤ 2 ^ (n.factorization 2 - 1) * (2 - 1) *
            (q ^ (n.factorization q - 1) * (q - 1)) := by
          have hqb : q * (q - 1) ≤ q ^ (n.factorization q - 1) * (q - 1) :=
            Nat.mul_le_mul_right _ hpowq
          have h21 : 1 ≤ 2 ^ (n.factorization 2 - 1) * (2 - 1) := by omega
          calc
            q * (q - 1) = 1 * (q * (q - 1)) := (one_mul _).symm
            _ ≤ 2 ^ (n.factorization 2 - 1) * (2 - 1) *
                (q ^ (n.factorization q - 1) * (q - 1)) := Nat.mul_le_mul h21 hqb
        set Q := q - 1
        have hQ2 : 2 ≤ Q := by omega
        have hqQ : q = Q + 1 := by omega
        rw [hqQ] at h1
        nlinarith
    · have hq5 : 5 ≤ q := by
        by_contra hlt
        have hq4 : q = 4 := by omega
        exact absurd (hq4 ▸ hq_pr) (by decide)
      have ha1_le : 1 ≤ p ^ (n.factorization p - 1) := Nat.one_le_pow _ _ hp_pr.pos
      have hb1_le : 1 ≤ q ^ (n.factorization q - 1) := Nat.one_le_pow _ _ hq_pr.pos
      have hmul : (p - 1) * (q - 1) ≤ p ^ (n.factorization p - 1) * (p - 1) *
          (q ^ (n.factorization q - 1) * (q - 1)) :=
        Nat.mul_le_mul (Nat.le_mul_of_pos_left _ ha1_le) (Nat.le_mul_of_pos_left _ hb1_le)
      set P := p - 1
      set Q := q - 1
      have hP2 : 2 ≤ P := by omega
      have hQ4 : 4 ≤ Q := by omega
      nlinarith
  · have hprime : ∀ p ∈ n.primeFactors, p.Prime := fun _ ↦ Nat.prime_of_mem_primeFactors
    have hineq := one_add_sum_le_prod_of_three_le n.primeFactors.card (by omega)
      n.primeFactors rfl hprime
    have hprod_le := prod_primeFactors_sub_one_le_totient n hn0
    by_cases hpf : n.primeFactors.card = 3 ∧ n.primeFactors = {2, 3, 5}
    · have hex_sq : ∃ p ∈ n.primeFactors, 2 ≤ n.factorization p := by
        by_contra hall
        push Not at hall
        have hprod_eq : n = ∏ p ∈ n.primeFactors, p := by
          nth_rw 1 [← Nat.prod_factorization_pow_eq_self hn0]
          rw [Finsupp.prod, Nat.support_factorization]
          refine Finset.prod_congr rfl fun p hp ↦ ?_
          have hp1 : 1 ≤ n.factorization p :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
          have hp2 : n.factorization p < 2 := hall p hp
          have hpeq : n.factorization p = 1 := by omega
          rw [hpeq, pow_one]
        rw [hpf.2] at hprod_eq
        norm_num at hprod_eq
        exact hn30 hprod_eq
      obtain ⟨p₀, hp₀, hp₀_ge⟩ := hex_sq
      have htot_ge : 2 * ∏ p ∈ n.primeFactors, (p - 1) ≤ n.totient := by
        rw [Nat.totient_eq_prod_primeFactors_pow_sub hn0,
          ← Finset.mul_prod_erase n.primeFactors (fun p ↦ p - 1) hp₀,
          ← Finset.mul_prod_erase n.primeFactors
            (fun p ↦ p ^ n.factorization p - p ^ (n.factorization p - 1)) hp₀]
        have hrest : ∏ p ∈ n.primeFactors.erase p₀, (p - 1) ≤
            ∏ p ∈ n.primeFactors.erase p₀,
              (p ^ n.factorization p - p ^ (n.factorization p - 1)) := by
          refine Finset.prod_le_prod fun p hp ↦ ?_
          have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
          have hk_pos : 1 ≤ n.factorization p :=
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp_mem))
          have h1 : 1 ≤ p ^ (n.factorization p - 1) :=
            Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp_mem).pos
          have hfac : p ^ n.factorization p - p ^ (n.factorization p - 1) =
              p ^ (n.factorization p - 1) * (p - 1) := by
            rw [Nat.mul_sub, mul_one, ← pow_succ, Nat.sub_add_cancel hk_pos]
          rw [hfac]
          exact Nat.le_mul_of_pos_left _ h1
        have hp₀_pr : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀
        have hp₀_fac : p₀ ^ n.factorization p₀ - p₀ ^ (n.factorization p₀ - 1) =
            p₀ ^ (n.factorization p₀ - 1) * (p₀ - 1) := by
          rw [Nat.mul_sub, mul_one, ← pow_succ, Nat.sub_add_cancel (by omega)]
        have hp₀_pow : 2 ≤ p₀ ^ (n.factorization p₀ - 1) := by
          calc
            2 ≤ p₀ := hp₀_pr.two_le
            _ = p₀ ^ 1 := (pow_one p₀).symm
            _ ≤ p₀ ^ (n.factorization p₀ - 1) := Nat.pow_le_pow_right hp₀_pr.pos (by omega)
        have hfront : 2 * (p₀ - 1) ≤ p₀ ^ n.factorization p₀ - p₀ ^ (n.factorization p₀ - 1) := by
          rw [hp₀_fac]
          exact Nat.mul_le_mul_right _ hp₀_pow
        rw [← mul_assoc]
        exact Nat.mul_le_mul hfront hrest
      have h8 : 8 ≤ ∏ p ∈ n.primeFactors, (p - 1) := hineq.2.1
      have h1 : 1 + ∑ p ∈ n.primeFactors, (p - 1) ≤ ∏ p ∈ n.primeFactors, (p - 1) := hineq.1
      omega
    · have hne : 4 ≤ n.primeFactors.card ∨ n.primeFactors ≠ {2, 3, 5} := by
        by_contra h
        push Not at h
        exact hpf ⟨by omega, h.2⟩
      exact (hineq.2.2 hne).trans_le hprod_le

/-- Ranjan–Singh Euler totient inequality: for every `n ∉ {0, 1, 2, 4}` that is neither an odd
prime nor twice an odd prime, `1 + ∑ p ∈ n.primeFactors, (p - 1) ≤ n.totient`. -/
theorem one_add_sum_primeFactors_le_totient {n : ℕ}
    (hn : n ∉ ({0, 1, 2, 4} : Set ℕ))
    (hp : ¬ ∃ p : ℕ, p.Prime ∧ Odd p ∧ (n = p ∨ n = 2 * p)) :
    1 + ∑ p ∈ n.primeFactors, (p - 1) ≤ n.totient := by
  by_cases hn12 : n = 12
  · subst hn12
    have hpf12 : (12 : ℕ).primeFactors = {2, 3} := by
      rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
        Nat.primeFactors_mul (by decide) (by decide),
        Nat.primeFactors_prime_pow (by decide) Nat.prime_two, Nat.prime_three.primeFactors]
      rfl
    have htot12 : (12 : ℕ).totient = 4 := by decide
    rw [hpf12, htot12, Finset.sum_pair (by decide)]
    decide
  · by_cases hn30 : n = 30
    · subst hn30
      have hpf30 : (30 : ℕ).primeFactors = {2, 3, 5} := by
        rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num,
          Nat.primeFactors_mul (by decide) (by decide),
          Nat.primeFactors_mul (by decide) (by decide),
          Nat.prime_two.primeFactors, Nat.prime_three.primeFactors,
          (by decide : Nat.Prime 5).primeFactors]
        rfl
      have htot30 : (30 : ℕ).totient = 8 := by decide
      rw [hpf30, htot30, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      decide
    · exact (one_add_sum_primeFactors_lt_totient hn hp hn12 hn30).le

end Nat

/-! ### 2. Transport and Dirac Helpers -/

namespace SimpleGraph
open _root_.SimpleGraph

private lemma exists_isHamiltonianCycle_of_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (∃ a, ∃ p : G.Walk a a, p.IsHamiltonianCycle) ↔
      (∃ b, ∃ q : H.Walk b b, q.IsHamiltonianCycle) :=
  ⟨fun ⟨a, p, hp⟩ ↦ ⟨e a, p.map e.toHom, hp.map e.bijective⟩,
    fun ⟨b, q, hq⟩ ↦ ⟨e.symm b, q.map e.symm.toHom, hq.map e.symm.bijective⟩⟩

end SimpleGraph

namespace Group
open Papers.arxiv_2507_15993.Group

private lemma isHamiltonian_primeCoprimeGraph_of_dirac_domSet
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (hcard : 3 ≤ Fintype.card G)
    (hdom : Fintype.card G ≤ 2 * (primeCoprimeDomSet G).ncard) :
    (primeCoprimeGraph G).IsHamiltonian := by
  classical
  refine _root_.SimpleGraph.isHamiltonian_of_dirac hcard fun v ↦ ?_
  by_cases hv : v ∈ primeCoprimeDomSet G
  · have huniv : (primeCoprimeGraph G).IsUniversal v :=
      (isUniversal_primeCoprimeGraph_iff v).mpr hv
    have hnb : (primeCoprimeGraph G).neighborFinset v = Finset.univ.erase v := by
      ext w
      rw [_root_.SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      exact ⟨fun hadj ↦ ⟨hadj.ne.symm, Finset.mem_univ w⟩, fun ⟨hw, _⟩ ↦ huniv hw.symm⟩
    have hdeg : (primeCoprimeGraph G).degree v = Fintype.card G - 1 := by
      rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree, hnb,
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    omega
  · have hsub : primeCoprimeDomSet G ⊆ (primeCoprimeGraph G).neighborSet v := by
      intro w hw
      have hne : w ≠ v := fun h ↦ hv (h ▸ hw)
      exact ((isUniversal_primeCoprimeGraph_iff w).mpr hw hne).symm
    have hle := Set.ncard_le_ncard hsub
    rw [_root_.SimpleGraph.ncard_neighborSet] at hle
    omega

/-! ### 3. Hamiltonicity of Prime Coprime Graphs of Finite Cyclic Groups -/

/-- A prime coprime graph `Group.primeCoprimeGraph (Multiplicative (ZMod n))` admits a Hamiltonian
cycle if and only if `n = 4` or `n = p` or `n = 2 * p` for an odd prime `p`. -/
theorem exists_isHamiltonianCycle_primeCoprimeGraph_zmod_iff (n : ℕ) :
    (∃ a, ∃ p : (primeCoprimeGraph (Multiplicative (ZMod n))).Walk a a, p.IsHamiltonianCycle) ↔
      n = 4 ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ (n = p ∨ n = 2 * p) := by
  constructor
  · rintro ⟨a, p, hp⟩
    by_contra hnot
    rcases eq_or_ne n 0 with rfl | hn0
    · exact absurd hp _root_.SimpleGraph.Walk.not_isHamiltonianCycle_of_infinite
    · have : NeZero n := ⟨hn0⟩
      have hcard : Fintype.card (Multiplicative (ZMod n)) = n := by
        rw [Fintype.card_congr
          (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n), ZMod.card]
      have h3 : 3 ≤ n := by
        have hlen := hp.length_eq
        have h3l := hp.three_le_length
        omega
      have hn0124 : n ∉ ({0, 1, 2, 4} : Set ℕ) := by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨hn0, by omega, by omega, fun h4 ↦ hnot (Or.inl h4)⟩
      have hnot_odd : ¬ ∃ q : ℕ, q.Prime ∧ Odd q ∧ (n = q ∨ n = 2 * q) :=
        fun h ↦ hnot (Or.inr h)
      let G := Multiplicative (ZMod n)
      let S := primeCoprimeDomSet G
      let I : Set G := {g : G | orderOf g = n}
      have hS_ne : S.Nonempty := ⟨1, one_mem_primeCoprimeDomSet G⟩
      have hnot_prime : ¬ n.Prime := by
        intro hnp
        rcases hnp.eq_two_or_odd with rfl | hodd
        · omega
        · exact hnot_odd ⟨n, hnp, Nat.odd_iff.mpr hodd, Or.inl rfl⟩
      have hI_indep : (primeCoprimeGraph G).IsIndepSet I :=
        isIndepSet_primeCoprimeGraph_orderSlice (by
          rintro (rfl | hp')
          · omega
          · exact hnot_prime hp')
      have hISc : I ⊆ Sᶜ := by
        intro g hg hgS
        rw [mem_primeCoprimeDomSet_iff] at hgS
        change orderOf g = n at hg
        rw [hg] at hgS
        rcases hgS with h1 | hp'
        · omega
        · exact hnot_prime hp'
      have hanti : (primeCoprimeGraph G).IsAntiCompleteBetween I (Sᶜ \ I) := by
        intro g hg h hh hadj
        change orderOf g = n at hg
        have hh_nondom : h ∈ primeCoprimeNonDomSet G := hh.1
        rw [mem_primeCoprimeNonDomSet_iff] at hh_nondom
        have hdvd : orderOf h ∣ n := orderOf_multiplicative_zmod_dvd h
        rw [primeCoprimeGraph_adj, hg, Nat.gcd_eq_right hdvd] at hadj
        rcases hadj.2 with h1 | hp'
        · exact hh_nondom.1 h1
        · exact hh_nondom.2 hp'
      have hI_card : I.ncard = n.totient :=
        ncard_orderSlice_multiplicative_zmod (Nat.pos_of_ne_zero hn0) dvd_rfl
      have hS_card : S.ncard = 1 + ∑ p ∈ n.primeFactors, (p - 1) :=
        ncard_primeCoprimeDomSet_multiplicative_zmod n
      have hI_ne : I.Nonempty := by
        rw [← Set.ncard_pos, hI_card, Nat.totient_pos]
        exact Nat.pos_of_ne_zero hn0
      have hSc_ne : Sᶜ.Nonempty := hI_ne.mono hISc
      by_cases h1230 : n = 12 ∨ n = 30
      · have hle : S.ncard ≤ I.ncard := by
          rw [hS_card, hI_card]
          exact Nat.one_add_sum_primeFactors_le_totient hn0124 hnot_odd
        have hdiff_ne : (Sᶜ \ I).Nonempty := by
          rcases h1230 with rfl | rfl
          · refine ⟨Multiplicative.ofAdd (2 : ZMod 12), ?_, ?_⟩
            · simp only [S, Set.mem_compl_iff, mem_primeCoprimeDomSet_iff]
              rw [orderOf_multiplicative_ofAdd_zmod]
              decide
            · change orderOf (Multiplicative.ofAdd (2 : ZMod 12)) ≠ 12
              rw [orderOf_multiplicative_ofAdd_zmod]
              decide
          · refine ⟨Multiplicative.ofAdd (5 : ZMod 30), ?_, ?_⟩
            · simp only [S, Set.mem_compl_iff, mem_primeCoprimeDomSet_iff]
              rw [orderOf_multiplicative_ofAdd_zmod]
              decide
            · change orderOf (Multiplicative.ofAdd (5 : ZMod 30)) ≠ 30
              rw [orderOf_multiplicative_ofAdd_zmod]
              decide
        have hlt_comp : S.ncard <
            Nat.card ((primeCoprimeGraph G).induce Sᶜ).ConnectedComponent := by
          have h1 :=
            PaperLib.SimpleGraph.IsIndepSet.ncard_add_one_le_card_connectedComponent_induce
              hI_indep hISc hanti hdiff_ne
          omega
        exact PaperLib.SimpleGraph.not_exists_isHamiltonianCycle_of_ncard_lt_card_connectedComponent
          hS_ne hSc_ne hlt_comp ⟨a, p, hp⟩
      · push Not at h1230
        have hlt : S.ncard < I.ncard := by
          rw [hS_card, hI_card]
          exact Nat.one_add_sum_primeFactors_lt_totient hn0124 hnot_odd h1230.1 h1230.2
        have hlt_comp : S.ncard <
            Nat.card ((primeCoprimeGraph G).induce Sᶜ).ConnectedComponent := by
          have h1 := PaperLib.SimpleGraph.IsIndepSet.ncard_le_card_connectedComponent_induce
            hI_indep hISc hanti
          omega
        exact PaperLib.SimpleGraph.not_exists_isHamiltonianCycle_of_ncard_lt_card_connectedComponent
          hS_ne hSc_ne hlt_comp ⟨a, p, hp⟩
  · rintro (rfl | ⟨p, hp_pr, hp_odd, hn_eq | hn_eq⟩)
    · have hcard : Fintype.card (Multiplicative (ZMod 4)) = 4 := by
        rw [Fintype.card_congr
          (Multiplicative.toAdd : Multiplicative (ZMod 4) ≃ ZMod 4), ZMod.card]
      have hham : (primeCoprimeGraph (Multiplicative (ZMod 4))).IsHamiltonian := by
        refine isHamiltonian_primeCoprimeGraph_of_dirac_domSet (by omega) ?_
        rw [hcard, ncard_primeCoprimeDomSet_multiplicative_zmod]
        have hpf4 : (4 : ℕ).primeFactors = {2} := by
          have h := @Nat.primeFactors_prime_pow 2 2 (by decide) Nat.prime_two
          simpa using h
        rw [hpf4, Finset.sum_singleton]
      exact hham (by omega)
    · subst hn_eq
      have : NeZero n := ⟨hp_pr.ne_zero⟩
      have hcard : Fintype.card (Multiplicative (ZMod n)) = n := by
        rw [Fintype.card_congr
          (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n), ZMod.card]
      have hp3 : 3 ≤ n := by
        have := hp_pr.two_le
        rcases hp_odd with ⟨k, rfl⟩
        omega
      have htop : primeCoprimeGraph (Multiplicative (ZMod n)) = ⊤ :=
        primeCoprimeGraph_eq_top_iff_isEPOGroup.mpr
          ((isEPOGroup_multiplicative_zmod_iff n).mpr (Or.inr hp_pr))
      have hham : (primeCoprimeGraph (Multiplicative (ZMod n))).IsHamiltonian := by
        rw [htop]
        exact _root_.SimpleGraph.isHamiltonian_top (by omega)
      exact hham (by omega)
    · subst hn_eq
      have : NeZero (2 * p) := ⟨mul_ne_zero two_ne_zero hp_pr.ne_zero⟩
      have hcard : Fintype.card (Multiplicative (ZMod (2 * p))) = 2 * p := by
        rw [Fintype.card_congr
          (Multiplicative.toAdd : Multiplicative (ZMod (2 * p)) ≃ ZMod (2 * p)), ZMod.card]
      have hp3 : 3 ≤ p := by
        have := hp_pr.two_le
        rcases hp_odd with ⟨k, rfl⟩
        omega
      have hpf : (2 * p).primeFactors = {2, p} := by
        rw [Nat.primeFactors_mul (by decide) hp_pr.ne_zero, Nat.prime_two.primeFactors,
          hp_pr.primeFactors]
        ext q
        simp
      have hham : (primeCoprimeGraph (Multiplicative (ZMod (2 * p)))).IsHamiltonian := by
        refine isHamiltonian_primeCoprimeGraph_of_dirac_domSet (by omega) ?_
        rw [hcard, ncard_primeCoprimeDomSet_multiplicative_zmod, hpf,
          Finset.sum_pair (by omega)]
        omega
      exact hham (by omega)

/-- For `2 ≤ n`, `Group.primeCoprimeGraph (Multiplicative (ZMod n))` is Hamiltonian (in the sense
of `SimpleGraph.IsHamiltonian`) if and only if `n = 4` or `n = p` or `n = 2 * p` for an odd prime
`p`. -/
theorem isHamiltonian_primeCoprimeGraph_zmod_iff_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (primeCoprimeGraph (Multiplicative (ZMod n))).IsHamiltonian ↔
      n = 4 ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ (n = p ∨ n = 2 * p) := by
  have hcard : Fintype.card (Multiplicative (ZMod n)) ≠ 1 := by
    rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n),
      ZMod.card]
    omega
  rw [← exists_isHamiltonianCycle_primeCoprimeGraph_zmod_iff n]
  exact ⟨fun h ↦ h hcard, fun ⟨_, _, hp⟩ _ ↦ ⟨_, _, hp⟩⟩

/-- For `n ≠ 0`, `Group.primeCoprimeGraph (Multiplicative (ZMod n))` is Hamiltonian (in the sense
of `SimpleGraph.IsHamiltonian`) if and only if `n = 1`, `n = 4`, or `n ∈ {p, 2 * p}` for an odd
prime `p`. -/
theorem isHamiltonian_primeCoprimeGraph_zmod_iff (n : ℕ) [NeZero n] :
    (primeCoprimeGraph (Multiplicative (ZMod n))).IsHamiltonian ↔
      n = 1 ∨ n = 4 ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ (n = p ∨ n = 2 * p) := by
  rcases eq_or_ne n 1 with rfl | hn1
  · have hcard : Fintype.card (Multiplicative (ZMod 1)) = 1 := by
      rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative (ZMod 1) ≃ ZMod 1),
        ZMod.card]
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ _root_.SimpleGraph.IsHamiltonian.of_card_eq_one hcard⟩
  · have hn2 : 2 ≤ n := by
      have := NeZero.pos n
      omega
    rw [isHamiltonian_primeCoprimeGraph_zmod_iff_of_two_le hn2]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left hn1⟩

/-- A cyclic group `G` (finite or infinite) has a Hamiltonian cycle in `Group.primeCoprimeGraph G`
if and only if `Nat.card G = 4` or `Nat.card G = p` or `Nat.card G = 2 * p` for an odd prime `p`. -/
theorem exists_isHamiltonianCycle_primeCoprimeGraph_iff_of_isCyclic
    {G : Type*} [Group G] [IsCyclic G] [DecidableEq G] :
    (∃ a, ∃ p : (primeCoprimeGraph G).Walk a a, p.IsHamiltonianCycle) ↔
      Nat.card G = 4 ∨ ∃ p : ℕ, p.Prime ∧ Odd p ∧ (Nat.card G = p ∨ Nat.card G = 2 * p) := by
  by_cases hfin : Finite G
  · obtain ⟨gen, hgen⟩ := _root_.IsCyclic.exists_generator (α := G)
    let e : G ≃* Multiplicative (ZMod (Nat.card G)) :=
      (zmodMulEquivOfGenerator hgen rfl).symm
    rw [SimpleGraph.exists_isHamiltonianCycle_of_iso (MulEquiv.primeCoprimeGraphIso e)]
    exact exists_isHamiltonianCycle_primeCoprimeGraph_zmod_iff (Nat.card G)
  · have : Infinite G := not_finite_iff_infinite.mp hfin
    have hcard0 : Nat.card G = 0 := Nat.card_eq_zero_of_infinite
    rw [hcard0]
    constructor
    · rintro ⟨_, _, hp⟩
      exact absurd hp _root_.SimpleGraph.Walk.not_isHamiltonianCycle_of_infinite
    · rintro (h4 | ⟨p, hp, _, h0 | h0⟩)
      · omega
      · exact absurd h0 hp.ne_zero.symm
      · have := hp.ne_zero
        omega

end Group

/-! ### 4. Hamiltonicity of Prime Coprime Graphs of Dihedral Groups -/

namespace DihedralGroup
open _root_.DihedralGroup

/-- For every `2 ≤ n`, `Group.primeCoprimeGraph (DihedralGroup n)` is Hamiltonian (established via
Dirac's theorem). -/
theorem isHamiltonian_primeCoprimeGraph {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (Group.primeCoprimeGraph (DihedralGroup n)).IsHamiltonian := by
  refine Group.isHamiltonian_primeCoprimeGraph_of_dirac_domSet ?_ ?_
  · rw [_root_.DihedralGroup.card]
    omega
  · rw [_root_.DihedralGroup.card, ncard_primeCoprimeDomSet]
    omega

/-- `Group.primeCoprimeGraph (DihedralGroup n)` admits a Hamiltonian cycle if and only if
`2 ≤ n`. -/
theorem exists_isHamiltonianCycle_primeCoprimeGraph_iff (n : ℕ) :
    (∃ a, ∃ p : (Group.primeCoprimeGraph (DihedralGroup n)).Walk a a,
      p.IsHamiltonianCycle) ↔ 2 ≤ n := by
  constructor
  · rintro ⟨a, p, hp⟩
    by_contra! hlt
    have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · exact absurd hp _root_.SimpleGraph.Walk.not_isHamiltonianCycle_of_infinite
    · have h3 := hp.three_le_length
      have hlen := hp.length_eq
      rw [_root_.DihedralGroup.card] at hlen
      omega
  · intro hn
    have : NeZero n := ⟨by omega⟩
    have hcard : Fintype.card (DihedralGroup n) ≠ 1 := by
      rw [_root_.DihedralGroup.card]
      omega
    exact (isHamiltonian_primeCoprimeGraph hn) hcard

end DihedralGroup

/-! ### 5. Hamiltonicity of Prime Coprime Graphs of Generalized Quaternion Groups -/

namespace QuaternionGroup
open _root_.QuaternionGroup

private lemma not_isHamiltonian_primeCoprimeGraph_of_even {n : ℕ} [NeZero n] (heven : Even n) :
    ¬ (Group.primeCoprimeGraph (QuaternionGroup n)).IsHamiltonian := by
  let G := Group.primeCoprimeGraph (QuaternionGroup n)
  let S := Group.primeCoprimeDomSet (QuaternionGroup n)
  have hS_ne : S.Nonempty := ⟨1, Group.one_mem_primeCoprimeDomSet _⟩
  by_cases hn2 : n = 2
  · subst hn2
    have hI : G.IsIndepSet Sᶜ := by
      have hind : G.IsIndepSet {q : QuaternionGroup 2 | orderOf q = 4} :=
        Group.isIndepSet_primeCoprimeGraph_orderSlice (by decide)
      refine hind.mono fun q hq ↦ ?_
      change orderOf q = 4
      rcases q with i | i
      · rw [Set.mem_compl_iff, Group.mem_primeCoprimeDomSet_iff] at hq
        rw [orderOf_a] at hq ⊢
        fin_cases i <;> first | exact absurd (by decide) hq | decide
      · exact orderOf_xa i
    have hS_card : S.ncard = 2 := by
      rw [ncard_primeCoprimeDomSet]
      have hpf4 : (2 * 2 : ℕ).primeFactors = {2} := by
        have h := @Nat.primeFactors_prime_pow 2 2 (by decide) Nat.prime_two
        simpa using h
      rw [hpf4, Finset.sum_singleton]
    have hSc_card : Sᶜ.ncard = 6 := by
      have hsum := Set.ncard_add_ncard_compl S
      rw [Nat.card_eq_fintype_card, _root_.QuaternionGroup.card, hS_card] at hsum
      omega
    have hSc_ne : Sᶜ.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    have hcomp := PaperLib.SimpleGraph.IsIndepSet.ncard_le_card_connectedComponent_induce
      hI Set.Subset.rfl (by simp)
    rw [hSc_card] at hcomp
    have hlt : S.ncard < Nat.card (G.induce Sᶜ).ConnectedComponent := by
      rw [hS_card]
      omega
    exact PaperLib.SimpleGraph.not_isHamiltonian_of_ncard_lt_card_connectedComponent
      hS_ne hSc_ne hlt
  · have hn0 : n ≠ 0 := NeZero.ne n
    have hn4 : 4 ≤ n := by
      rcases heven with ⟨k, rfl⟩
      omega
    have hne2n : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero hn0⟩
    let I : Set (QuaternionGroup n) := {q : QuaternionGroup n | orderOf q = 2 * n}
    have h2n_not : ¬ (2 * n = 1 ∨ (2 * n).Prime) := by
      rintro (h1 | hp)
      · omega
      · exact absurd (hp.eq_two_or_odd) (by
          rintro (h | hodd)
          · omega
          · omega)
    have hI_indep : G.IsIndepSet I :=
      Group.isIndepSet_primeCoprimeGraph_orderSlice h2n_not
    have hISc : I ⊆ Sᶜ := by
      intro q hq hqS
      rw [Group.mem_primeCoprimeDomSet_iff] at hqS
      change orderOf q = 2 * n at hq
      rw [hq] at hqS
      exact h2n_not hqS
    have h4dvd : 4 ∣ 2 * n := by
      rcases heven with ⟨k, rfl⟩
      exact ⟨k, by ring⟩
    have hanti : G.IsAntiCompleteBetween I (Sᶜ \ I) := by
      intro q hq r hr hadj
      change orderOf q = 2 * n at hq
      have hr_nondom : r ∈ Group.primeCoprimeNonDomSet (QuaternionGroup n) := hr.1
      rw [Group.mem_primeCoprimeNonDomSet_iff] at hr_nondom
      have hdvd : orderOf r ∣ 2 * n := by
        rcases r with i | i
        · rw [orderOf_a_eq]
          exact Group.orderOf_multiplicative_zmod_dvd (Multiplicative.ofAdd i)
        · rw [orderOf_xa]
          exact h4dvd
      rw [Group.primeCoprimeGraph_adj, hq, Nat.gcd_eq_right hdvd] at hadj
      rcases hadj.2 with h1 | hp'
      · exact hr_nondom.1 h1
      · exact hr_nondom.2 hp'
    have hdiff_ne : (Sᶜ \ I).Nonempty := by
      refine ⟨xa 0, ?_, ?_⟩
      · exact xa_notMem_primeCoprimeDomSet n 0
      · change orderOf (xa (0 : ZMod (2 * n))) ≠ 2 * n
        rw [orderOf_xa]
        omega
    have hSc_ne : Sᶜ.Nonempty := ⟨xa 0, xa_notMem_primeCoprimeDomSet n 0⟩
    have hI_eq : I = rotHom n '' {x : Multiplicative (ZMod (2 * n)) | orderOf x = 2 * n} := by
      ext q
      rcases q with i | i
      · simp only [I, Set.mem_ofPred_eq, orderOf_a_eq, Set.mem_image]
        refine ⟨fun hi ↦ ⟨Multiplicative.ofAdd i, hi, rfl⟩, ?_⟩
        rintro ⟨x, hx, heq⟩
        obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective x
        cases a.inj heq
        exact hx
      · simp only [I, Set.mem_ofPred_eq, orderOf_xa, Set.mem_image]
        refine ⟨fun h4 ↦ absurd h4 (by omega), ?_⟩
        rintro ⟨x, _, heq⟩
        obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective x
        rw [rotHom_ofAdd] at heq
        cases heq
    have hI_card : I.ncard = (2 * n).totient := by
      rw [hI_eq, Set.ncard_image_of_injective _ (rotHom_injective n)]
      exact Group.ncard_orderSlice_multiplicative_zmod (by omega) dvd_rfl
    have hS_le_I : S.ncard ≤ I.ncard := by
      rw [ncard_primeCoprimeDomSet, hI_card]
      refine Nat.one_add_sum_primeFactors_le_totient ?_ ?_
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        omega
      · rintro ⟨p, hp, hodd, h2n | h2n⟩
        · rcases hodd with ⟨k, rfl⟩
          omega
        · have hnp : n = p := by omega
          subst hnp
          exact (Nat.not_odd_iff_even.mpr heven) hodd
    have hlt_comp : S.ncard < Nat.card (G.induce Sᶜ).ConnectedComponent := by
      have h1 := PaperLib.SimpleGraph.IsIndepSet.ncard_add_one_le_card_connectedComponent_induce
        hI_indep hISc hanti hdiff_ne
      omega
    exact PaperLib.SimpleGraph.not_isHamiltonian_of_ncard_lt_card_connectedComponent
      hS_ne hSc_ne hlt_comp

/-- For every `n ≠ 0`, `Group.primeCoprimeGraph (QuaternionGroup n)` is Hamiltonian (in the sense
of `SimpleGraph.IsHamiltonian`) if and only if `Odd n`. -/
theorem isHamiltonian_primeCoprimeGraph_iff (n : ℕ) [NeZero n] :
    (Group.primeCoprimeGraph (QuaternionGroup n)).IsHamiltonian ↔ Odd n := by
  constructor
  · intro hham
    by_contra hn_not_odd
    exact not_isHamiltonian_primeCoprimeGraph_of_even (Nat.not_odd_iff_even.mp hn_not_odd) hham
  · intro hn_odd
    have hcard : 3 ≤ Fintype.card (QuaternionGroup n) := by
      rw [_root_.QuaternionGroup.card]
      have := NeZero.pos n
      omega
    refine _root_.SimpleGraph.isHamiltonian_of_dirac hcard fun v ↦ ?_
    rw [_root_.QuaternionGroup.card]
    let e := primeCoprimeGraphJoinIsoOfOdd hn_odd
    rcases v with i | i
    · have hsub : Set.range (xa (n := n)) ⊆
          (Group.primeCoprimeGraph (QuaternionGroup n)).neighborSet (a i) := by
        rintro _ ⟨j, rfl⟩
        exact e.map_adj_iff.mp (_root_.SimpleGraph.join_adj_inl_inr _ _)
      have hle := Set.ncard_le_ncard hsub
      rw [_root_.SimpleGraph.ncard_neighborSet,
        Set.ncard_range_of_injective (fun _ _ h ↦ xa.inj h), Nat.card_zmod] at hle
      omega
    · have hsub : Set.range (a (n := n)) ⊆
          (Group.primeCoprimeGraph (QuaternionGroup n)).neighborSet (xa i) := by
        rintro _ ⟨j, rfl⟩
        exact e.map_adj_iff.mp (_root_.SimpleGraph.join_adj_inr_inl _ _)
      have hle := Set.ncard_le_ncard hsub
      rw [_root_.SimpleGraph.ncard_neighborSet,
        Set.ncard_range_of_injective (fun _ _ h ↦ a.inj h), Nat.card_zmod] at hle
      omega

/-- `Group.primeCoprimeGraph (QuaternionGroup n)` admits a Hamiltonian cycle if and only if
`Odd n`. -/
theorem exists_isHamiltonianCycle_primeCoprimeGraph_iff (n : ℕ) :
    (∃ a, ∃ p : (Group.primeCoprimeGraph (QuaternionGroup n)).Walk a a,
      p.IsHamiltonianCycle) ↔ Odd n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hinf : Infinite (QuaternionGroup 0) :=
      Infinite.of_injective (fun z : ℤ ↦ (a (z : ZMod (2 * 0)) : QuaternionGroup 0))
        (fun _ _ h ↦ a.inj h)
    constructor
    · rintro ⟨_, _, hp⟩
      exact absurd hp (@_root_.SimpleGraph.Walk.not_isHamiltonianCycle_of_infinite _ _ _ _ _ hinf)
    · intro h
      exact absurd h (by decide)
  · have : NeZero n := ⟨hn0⟩
    have hcard : Fintype.card (QuaternionGroup n) ≠ 1 := by
      rw [_root_.QuaternionGroup.card]
      have := NeZero.pos n
      omega
    rw [← isHamiltonian_primeCoprimeGraph_iff n]
    exact ⟨fun ⟨_, _, hp⟩ ↦ hp.isHamiltonian, fun h ↦ h hcard⟩

end QuaternionGroup

end Papers.arxiv_2507_15993
