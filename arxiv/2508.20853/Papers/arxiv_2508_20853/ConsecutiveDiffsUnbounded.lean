module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Ingrid Vukusic, "Bounds for
   sets of remainders", arXiv:2508.20853 (v1), https://arxiv.org/abs/2508.20853v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2508_20853.ConsecutiveDiffs
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Positivity

/-!
# Unbounded Downward Jumps in Consecutive Remainder Counts (`arXiv:2508.20853`)

Formalization of Proposition 4 from Section 4 and Theorem 2 of Omkar Baraskar and Ingrid
Vukusic, *Bounds for sets of remainders*
(`arXiv:2508.20853v1`, `main.tex`), under standard Lean axioms.

## Main declarations

- **Unbounded downward jumps (Proposition 4)**:
  - `Papers.arxiv_2508_20853.diffs_unbounded_shift_counterexample`
  - `Papers.arxiv_2508_20853.exists_prime_card_nonTransferredSet_ge`
  - `Papers.arxiv_2508_20853.frequently_remainderCount_succ_sub_le`
  - `Papers.arxiv_2508_20853.liminf_remainderCount_succ_sub_eq_bot`
- **Main theorem on consecutive remainder-count differences (Theorem 2)**:
  - `Papers.arxiv_2508_20853.remainderCount_consecutive_diffs`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.20853v1`):
- Section 4 (`\label{sec:diffs}`, lines 755–819): Proposition 4
  (`diffs_unbounded_shift_counterexample`, `exists_prime_card_nonTransferredSet_ge`,
  `frequently_remainderCount_succ_sub_le`, `liminf_remainderCount_succ_sub_eq_bot`).
- Section 2 (`\label{thm:diffs}`, lines 216–227): Theorem 2 (`remainderCount_consecutive_diffs`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_20853

/-! ### Unbounded downward jumps -/

private lemma mem_nonTransferredSet_iff_exists_prime {n r : ℕ} :
    r ∈ nonTransferredSet n ↔
      ∃ p : ℕ, p.Prime ∧ n - r = (r + 1) * p ∧ 1 ≤ n - r ∧
        ∀ q : ℕ, q.Prime → q ∣ r + 1 → p ≤ q := by
  rw [mem_nonTransferredSet_iff_isGreatest_properDivisors]
  constructor
  · intro h
    have hn_r : 1 ≤ n - r := by
      obtain ⟨_, hlt⟩ := Nat.mem_properDivisors.mp h.1
      omega
    obtain ⟨p, hp, hmul, hmin⟩ :=
      (isGreatest_properDivisors_iff hn_r (Nat.succ_pos r)).mp h
    exact ⟨p, hp, hmul, hn_r, hmin⟩
  · rintro ⟨p, hp, hmul, hn_r, hmin⟩
    exact (isGreatest_properDivisors_iff hn_r (Nat.succ_pos r)).mpr ⟨p, hp, hmul, hmin⟩

/-- Counterexample illustrating the shift formula in the unbounded-drop construction:
`(10 - 1) * 17 + 2 = 155` does not divide `2244`, whereas `(10 + 1) * 17 = 187` does, and
`154 ∉ nonTransferredSet 2243` while `10 ∈ nonTransferredSet 131` and
`186 ∈ nonTransferredSet 2243`. -/
theorem diffs_unbounded_shift_counterexample :
    ¬ ((10 - 1) * 17 + 1 + 1 ∣ 2244) ∧ ((10 + 1) * 17 - 1 + 1 ∣ 2244) ∧
      10 ∈ nonTransferredSet 131 ∧ (10 + 1) * 17 - 1 ∈ nonTransferredSet 2243 ∧
      (10 - 1) * 17 + 1 ∉ nonTransferredSet 2243 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · refine mem_nonTransferredSet_iff_exists_prime.mpr ⟨11, by decide, by norm_num, by norm_num, ?_⟩
    intro q hq hqd
    have hq11 : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hqd
    omega
  · refine mem_nonTransferredSet_iff_exists_prime.mpr ⟨11, by decide, by norm_num, by norm_num, ?_⟩
    intro q hq hqd
    have hq_mul : q ∣ 11 * 17 := by simpa using hqd
    rcases hq.dvd_mul.mp hq_mul with hq11 | hq17
    · have : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hq11
      omega
    · have : q = 17 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp hq17
      omega
  · intro hmem
    have hprop := (mem_nonTransferredSet_iff_isGreatest_properDivisors 2243 154).mp hmem
    have hdvd : 155 ∣ 2089 := (Nat.mem_properDivisors.mp hprop.1).1
    norm_num at hdvd

private lemma prime_dvd_finset_prod_iff {q : ℕ} (hq : q.Prime) (s : Finset ℕ) (f : ℕ → ℕ) :
    q ∣ ∏ i ∈ s, f i ↔ ∃ i ∈ s, q ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hq.not_dvd_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hq.dvd_mul, ih]
    simp [or_and_right, exists_or]

private lemma exists_prime_step_crt {m : ℕ} (hm_prime : m.Prime) (hm3 : m % 3 = 2) (hm11 : 11 ≤ m) :
    ∃ n' Q : ℕ, n'.Prime ∧ n' % 3 = 2 ∧ 11 ≤ n' ∧ 2 ≤ Q ∧ m < Q ∧
      n' + 1 = (m + 1) * Q ∧ ∀ q : ℕ, q.Prime → q ∣ Q → m < q := by
  let S : Finset ℕ := Nat.primesBelow (m + 1)
  let a : ℕ → ℕ := fun p ↦ if p = m then 2 else 1
  have hs : ∀ p ∈ S, id p ≠ 0 := fun p hp ↦ (Nat.prime_of_mem_primesBelow hp).ne_zero
  have hpp : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (Nat.prime_of_mem_primesBelow hp)
      (Nat.prime_of_mem_primesBelow hq)).mpr hpq
  let y_sub := Nat.chineseRemainderOfFinset a id S hs hpp
  let y : ℕ := y_sub.1
  let P : ℕ := ∏ p ∈ S, p
  have hy_mod : ∀ p ∈ S, y ≡ a p [MOD p] := y_sub.2
  have hy_lt : y < P := by
    simpa [y_sub, P] using Nat.chineseRemainderOfFinset_lt_prod a id hs hpp
  have hP_pos : 0 < P := Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primesBelow hp).pos
  have h2_mem : 2 ∈ S := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
  have hy_pos : 1 ≤ y := by
    have hy2 : y ≡ 1 [MOD 2] := by simpa [a, show (2 : ℕ) ≠ m by omega] using hy_mod 2 h2_mem
    by_contra hy0
    have hyz : y = 0 := by omega
    rw [hyz] at hy2
    exact absurd hy2 (by decide)
  let c : ℕ := y * (m + 1) - 1
  let q_step : ℕ := P * (m + 1)
  have hc_add : c + 1 = y * (m + 1) := by
    have : 1 ≤ y * (m + 1) := by nlinarith
    omega
  have hq_step_ne : q_step ≠ 0 := Nat.mul_ne_zero hP_pos.ne' (Nat.succ_ne_zero m)
  have hc_cop : c.Coprime q_step := by
    refine Nat.Coprime.mul_right ?_ ?_
    · by_contra hnot
      let d := c.gcd P
      have hd1 : d ≠ 1 := hnot
      let p := d.minFac
      have hp_prime : p.Prime := Nat.minFac_prime hd1
      have hp_dvd_d : p ∣ d := Nat.minFac_dvd d
      have hp_c : p ∣ c := dvd_trans hp_dvd_d (Nat.gcd_dvd_left c P)
      have hp_P : p ∣ P := dvd_trans hp_dvd_d (Nat.gcd_dvd_right c P)
      obtain ⟨q, hqS, hpq⟩ := (prime_dvd_finset_prod_iff hp_prime _ _).mp hp_P
      have hq_prime := Nat.prime_of_mem_primesBelow hqS
      have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpq
      have hpS : p ∈ S := hpq_eq ▸ hqS
      have hy_p := hy_mod p hpS
      have hmod1 : (y * (m + 1)) % p = 1 := by
        rw [← hc_add]
        obtain ⟨t, ht⟩ := hp_c
        rw [ht, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hp_prime.one_lt]
      rcases eq_or_ne p m with hpm_eq | hpm
      · rw [hpm_eq] at hy_p
        have hy_m : y % m = 2 := by
          simpa [a, Nat.ModEq, Nat.mod_eq_of_lt (by omega : 2 < m)] using hy_p
        have hm1 : (m + 1) % m = 1 := by
          rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (by omega : 1 < m)]
        have hmul_mod : (y * (m + 1)) % m = 2 := by
          rw [Nat.mul_mod, hy_m, hm1, mul_one, Nat.mod_eq_of_lt (by omega : 2 < m)]
        rw [hpm_eq] at hmod1
        omega
      · have hy_p1 : y % p = 1 := by
          simpa [a, hpm, Nat.ModEq, Nat.mod_eq_of_lt hp_prime.one_lt] using hy_p
        have hmul_mod : (y * (m + 1)) % p = (m + 1) % p := by
          rw [Nat.mul_mod, hy_p1, one_mul, Nat.mod_mod]
        have hm1_mod : (m + 1) % p = 1 := by omega
        have hp_dvd_m : p ∣ m := by
          rw [Nat.dvd_iff_mod_eq_zero]
          have : (m + 1) % p = (m % p + 1 % p) % p := Nat.add_mod m 1 p
          rw [Nat.mod_eq_of_lt hp_prime.one_lt] at this
          by_contra hm_mod
          have hlt : m % p < p := Nat.mod_lt m hp_prime.pos
          rcases lt_or_ge (m % p + 1) p with hlt1 | hge1
          · rw [Nat.mod_eq_of_lt hlt1] at this
            omega
          · have hmp1 : m % p + 1 = p := by omega
            rw [hmp1, Nat.mod_self] at this
            omega
        have : p = m := (Nat.prime_dvd_prime_iff_eq hp_prime hm_prime).mp hp_dvd_m
        exact hpm this
    · refine Nat.coprime_iff_gcd_eq_one.mpr ?_
      have hd1 : c.gcd (m + 1) ∣ y * (m + 1) :=
        dvd_mul_of_dvd_right (Nat.gcd_dvd_right c (m + 1)) y
      have hd2 : c.gcd (m + 1) ∣ c := Nat.gcd_dvd_left c (m + 1)
      have hd_one : c.gcd (m + 1) ∣ 1 := by
        have hsub_dvd : c.gcd (m + 1) ∣ y * (m + 1) - c := Nat.dvd_sub hd1 hd2
        rwa [show y * (m + 1) - c = 1 by omega] at hsub_dvd
      exact Nat.eq_one_of_dvd_one hd_one
  obtain ⟨n', hn'_gt, hn'_prime, hn'_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq q_step hq_step_ne hc_cop
  have hc_lt : c < q_step := by
    have hyP : y + 1 ≤ P := hy_lt
    have hmul : (y + 1) * (m + 1) ≤ P * (m + 1) := Nat.mul_le_mul_right (m + 1) hyP
    have hadd : (y + 1) * (m + 1) = y * (m + 1) + (m + 1) := by ring
    dsimp [q_step]
    omega
  have hn'_rem : n' % q_step = c := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hc_lt] using hn'_mod
  let x : ℕ := n' / q_step
  have hx_pos : 1 ≤ x := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hq_step_ne)).mpr (by omega)
  have hn'_eq : n' = x * q_step + c := by
    rw [← hn'_rem, Nat.div_add_mod']
  let Q : ℕ := x * P + y
  have hn'1_eq : n' + 1 = (m + 1) * Q := by
    calc
      n' + 1 = x * (P * (m + 1)) + (c + 1) := by rw [hn'_eq]; ring
      _ = x * (P * (m + 1)) + y * (m + 1) := by rw [hc_add]
      _ = (m + 1) * (x * P + y) := by ring
  have hQ_prime_gt : ∀ q : ℕ, q.Prime → q ∣ Q → m < q := by
    intro q hq hqd
    by_contra hqm
    have hq_mem : q ∈ S := Nat.mem_primesBelow.mpr ⟨by omega, hq⟩
    have hq_P : q ∣ P := Finset.dvd_prod_of_mem _ hq_mem
    have hq_y : q ∣ y := (Nat.dvd_add_right (dvd_mul_of_dvd_right hq_P x)).mp hqd
    have hy_q := hy_mod q hq_mem
    rcases eq_or_ne q m with hqm_eq | hqm_ne
    · subst hqm_eq
      have hy_m : y % q = 2 := by
        simpa [a, Nat.ModEq, Nat.mod_eq_of_lt (by omega : 2 < q)] using hy_q
      rw [Nat.dvd_iff_mod_eq_zero] at hq_y
      omega
    · have hy_q1 : y % q = 1 := by
        simpa [a, hqm_ne, Nat.ModEq, Nat.mod_eq_of_lt hq.one_lt] using hy_q
      rw [Nat.dvd_iff_mod_eq_zero] at hq_y
      omega
  have hQ_ge2 : 2 ≤ Q := by
    have : 1 ≤ P := hP_pos
    dsimp [Q]
    nlinarith
  have hm_lt_Q : m < Q := by
    have hmin_p : Q.minFac.Prime := Nat.minFac_prime (by omega)
    have hmin_d : Q.minFac ∣ Q := Nat.minFac_dvd Q
    exact lt_of_lt_of_le (hQ_prime_gt Q.minFac hmin_p hmin_d) (Nat.le_of_dvd (by omega) hmin_d)
  have hn'3 : n' % 3 = 2 := by
    have h3_dvd : 3 ∣ m + 1 := by omega
    have h3_dvd' : 3 ∣ n' + 1 := by rw [hn'1_eq]; exact dvd_mul_of_dvd_left h3_dvd Q
    omega
  have hn'11 : 11 ≤ n' := by
    have : 12 * 12 ≤ (m + 1) * Q := by nlinarith
    omega
  exact ⟨n', Q, hn'_prime, hn'3, hn'11, hQ_ge2, hm_lt_Q, hn'1_eq, hQ_prime_gt⟩

private lemma exists_prime_mod3_card_nonTransferredSet_sdiff_ge (j : ℕ) :
    ∃ n : ℕ, n.Prime ∧ n % 3 = 2 ∧ 11 ≤ n ∧
      j ≤ (nonTransferredSet n \ {0, (n - 2) / 3}).card := by
  induction j with
  | zero =>
    exact ⟨11, by decide, by norm_num, le_rfl, Nat.zero_le _⟩
  | succ j ih =>
    obtain ⟨m, hm_prime, hm3, hm11, hj⟩ := ih
    obtain ⟨n', Q, hn'_prime, hn'3, hn'11, hQ_ge2, hm_lt_Q, hn'1_eq, hQ_prime_gt⟩ :=
      exists_prime_step_crt hm_prime hm3 hm11
    let Am : Finset ℕ := nonTransferredSet m \ {0, (m - 2) / 3}
    let An' : Finset ℕ := nonTransferredSet n' \ {0, (n' - 2) / 3}
    let φ : ℕ → ℕ := fun r ↦ (r + 1) * Q - 1
    have hφ_inj : Function.Injective φ := by
      intro r₁ r₂ h
      dsimp only [φ] at h
      have h1 : 1 ≤ (r₁ + 1) * Q := by nlinarith
      have h2 : 1 ≤ (r₂ + 1) * Q := by nlinarith
      have heq : (r₁ + 1) * Q = (r₂ + 1) * Q := by omega
      exact Nat.succ.inj (Nat.mul_right_cancel (by omega) heq)
    have hφ_mem : ∀ r ∈ Am, φ r ∈ An' := by
      intro r hr
      obtain ⟨hrNT, hrnot⟩ := Finset.mem_sdiff.mp hr
      have hr0 : r ≠ 0 := fun h ↦ hrnot (by simp [h])
      have hr_div : r ≠ (m - 2) / 3 := fun h ↦ hrnot (by simp [h])
      have hr3_le : 3 * r + 2 ≤ m :=
        three_mul_add_two_le_of_mem_remainderSet (nonTransferredSet_subset_remainderSet m hrNT)
      have hr3 : 3 * r + 2 < m := lt_of_le_of_ne hr3_le (fun h ↦ hr_div (by omega))
      obtain ⟨p, hp, hmul_p, _, hmin⟩ := mem_nonTransferredSet_iff_exists_prime.mp hrNT
      have hr_lt_m : r < m := by omega
      have hmr_eq : m = (r + 1) * p + r := by omega
      have hm1_eq : m + 1 = (r + 1) * (p + 1) := by
        calc
          m + 1 = (r + 1) * p + r + 1 := by rw [hmr_eq]
          _ = (r + 1) * (p + 1) := by ring
      have hp3 : 3 ≤ p := by
        have : 3 * (r + 1) < (r + 1) * (p + 1) := by omega
        nlinarith
      have hp_le_m : p ≤ m := by
        have : p + 1 ≤ (r + 1) * (p + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos r)
        omega
      let r' := φ r
      have hr'1_eq : r' + 1 = (r + 1) * Q := by
        have : 1 ≤ (r + 1) * Q := by nlinarith
        dsimp [r', φ]
        omega
      have hn'1_split : n' + 1 = (r' + 1) * (p + 1) := by
        rw [hn'1_eq, hm1_eq, hr'1_eq]
        ring
      have hn'1_expand : n' + 1 = (r' + 1) * p + r' + 1 := by
        calc
          n' + 1 = (r' + 1) * (p + 1) := hn'1_split
          _ = (r' + 1) * p + r' + 1 := by ring
      have hr'_lt : r' < n' := by
        have : r' + 1 < (r' + 1) * (p + 1) := by nlinarith
        omega
      have hr'NT : r' ∈ nonTransferredSet n' := by
        refine mem_nonTransferredSet_iff_exists_prime.mpr ⟨p, hp, by omega, by omega, ?_⟩
        intro q hq hqd
        rw [hr'1_eq] at hqd
        rcases hq.dvd_mul.mp hqd with hqr | hqQ
        · exact hmin q hq hqr
        · exact le_trans hp_le_m (le_of_lt (hQ_prime_gt q hq hqQ))
      have hr'0 : r' ≠ 0 := by
        have : 2 * 2 ≤ (r + 1) * Q := by nlinarith
        omega
      have hr'_div : r' ≠ (n' - 2) / 3 := by
        have : 3 * (r' + 1) < (r' + 1) * (p + 1) := by nlinarith
        omega
      exact Finset.mem_sdiff.mpr ⟨hr'NT, fun h ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h <;> contradiction⟩
    have hQ_mem : Q - 1 ∈ An' := by
      have hr'1_eq : (Q - 1) + 1 = Q := by omega
      have hn'1_expand : n' + 1 = Q * m + Q := by
        calc
          n' + 1 = (m + 1) * Q := hn'1_eq
          _ = Q * m + Q := by ring
      have hm_lt_n' : Q < n' + 1 := by
        rw [hn'1_eq]
        nlinarith
      have hmul_sub : n' - (Q - 1) = (Q - 1 + 1) * m := by
        rw [hr'1_eq]
        omega
      have hr'NT : Q - 1 ∈ nonTransferredSet n' := by
        refine mem_nonTransferredSet_iff_exists_prime.mpr
          ⟨m, hm_prime, hmul_sub, by omega, ?_⟩
        intro q hq hqd
        rw [hr'1_eq] at hqd
        exact le_of_lt (hQ_prime_gt q hq hqd)
      have hQ1_ne0 : Q - 1 ≠ 0 := by omega
      have hQ1_ne_div : Q - 1 ≠ (n' - 2) / 3 := by
        have : 3 * Q < (m + 1) * Q := by nlinarith
        omega
      exact Finset.mem_sdiff.mpr ⟨hr'NT, fun h ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h <;> contradiction⟩
    have hQ_not_img : Q - 1 ∉ Am.image φ := by
      intro hmem
      obtain ⟨r, hr, hr_eq⟩ := Finset.mem_image.mp hmem
      have hr0 : r ≠ 0 := fun h ↦ (Finset.mem_sdiff.mp hr).2 (by simp [h])
      have hge : 2 * Q - 1 ≤ φ r := by
        have : 2 * Q ≤ (r + 1) * Q := Nat.mul_le_mul_right Q (by omega)
        dsimp [φ]
        omega
      omega
    have hsub : insert (Q - 1) (Am.image φ) ⊆ An' := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr_img
      · exact hQ_mem
      · obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hr_img
        exact hφ_mem r₀ hr₀
    have hcard_le : j + 1 ≤ An'.card := by
      calc
        j + 1 ≤ Am.card + 1 := Nat.succ_le_succ hj
        _ = (Am.image φ).card + 1 := by rw [Finset.card_image_of_injective Am hφ_inj]
        _ = (insert (Q - 1) (Am.image φ)).card := (Finset.card_insert_of_notMem hQ_not_img).symm
        _ ≤ An'.card := Finset.card_le_card hsub
    exact ⟨n', hn'_prime, hn'3, hn'11, hcard_le⟩

/-- For every `j : ℕ`, there exists a prime `n` with `j + 1 ≤ (nonTransferredSet n).card`. -/
theorem exists_prime_card_nonTransferredSet_ge (j : ℕ) :
    ∃ n : ℕ, n.Prime ∧ j + 1 ≤ (nonTransferredSet n).card := by
  obtain ⟨n, hn_prime, _, _, hj⟩ := exists_prime_mod3_card_nonTransferredSet_sdiff_ge j
  have h0_mem : 0 ∈ nonTransferredSet n := (zero_mem_nonTransferredSet_iff n).mpr hn_prime
  have h0_not : 0 ∉ nonTransferredSet n \ {0, (n - 2) / 3} := by simp
  have hsub : insert 0 (nonTransferredSet n \ {0, (n - 2) / 3}) ⊆ nonTransferredSet n := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr'
    · exact h0_mem
    · exact (Finset.mem_sdiff.mp hr').1
  refine ⟨n, hn_prime, ?_⟩
  calc
    j + 1 ≤ (nonTransferredSet n \ {0, (n - 2) / 3}).card + 1 := Nat.succ_le_succ hj
    _ = (insert 0 (nonTransferredSet n \ {0, (n - 2) / 3})).card :=
      (Finset.card_insert_of_notMem h0_not).symm
    _ ≤ (nonTransferredSet n).card := Finset.card_le_card hsub

/-- For every integer `M`, `remainderCount (n + 1) - remainderCount n ≤ M` holds for infinitely
many `n`. -/
theorem frequently_remainderCount_succ_sub_le (M : ℤ) :
    ∃ᶠ n in Filter.atTop, (remainderCount (n + 1) : ℤ) - (remainderCount n : ℤ) ≤ M := by
  rw [Filter.frequently_atTop]
  intro N
  let j : ℕ := 2 * N + M.natAbs + 2
  obtain ⟨n, hn_prime, hj⟩ := exists_prime_card_nonTransferredSet_ge j
  have hcard_half : (nonTransferredSet n).card ≤ n / 2 := by
    refine le_trans (Finset.card_le_card (nonTransferredSet_subset_remainderSet n)) ?_
    rw [card_remainderSet]
    exact remainderCount_le_half n
  have hNn : N ≤ n := by omega
  have heq := intCast_remainderCount_succ_eq (hn_prime.one_lt.le)
  have hj_int : (j : ℤ) ≤ ((nonTransferredSet n).card : ℤ) := by
    exact_mod_cast (le_trans (Nat.le_succ j) hj)
  refine ⟨n, hNn, ?_⟩
  omega

/-- The limit inferior of `remainderCount (n + 1) - remainderCount n` in `EReal` is `⊥`. -/
theorem liminf_remainderCount_succ_sub_eq_bot :
    Filter.liminf
      (fun n : ℕ ↦
        ((((remainderCount (n + 1) : ℤ) - (remainderCount n : ℤ) : ℤ) : ℝ) : EReal))
      Filter.atTop = ⊥ := by
  rw [← le_bot_iff]
  refine Filter.liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
  induction b with
  | bot => exact le_rfl
  | coe x =>
    exfalso
    let M : ℤ := Int.floor x - 1
    have hMx : (M : ℝ) < x := by
      have hx : (Int.floor x : ℝ) ≤ x := Int.floor_le x
      dsimp [M]
      push_cast
      linarith
    have hfreq : ∃ᶠ n in Filter.atTop,
        ((((remainderCount (n + 1) : ℤ) - (remainderCount n : ℤ) : ℤ) : ℝ) : EReal) <
          (x : EReal) := by
      refine (frequently_remainderCount_succ_sub_le M).mono fun n hn ↦ ?_
      have hreal : (((remainderCount (n + 1) : ℤ) - (remainderCount n : ℤ) : ℤ) : ℝ) < x := by
        have hle : (((remainderCount (n + 1) : ℤ) - (remainderCount n : ℤ) : ℤ) : ℝ) ≤ (M : ℝ) := by
          exact_mod_cast hn
        exact lt_of_le_of_lt hle hMx
      exact EReal.coe_lt_coe_iff.mpr hreal
    obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hb).exists
    exact hn1.not_ge hn2
  | top =>
    exfalso
    have hfreq : ∃ᶠ n in Filter.atTop,
        ((((remainderCount (n + 1) : ℤ) - (remainderCount n : ℤ) : ℤ) : ℝ) : EReal) <
          (⊤ : EReal) :=
      (frequently_remainderCount_succ_sub_le 0).mono fun n _ ↦ EReal.coe_lt_top _
    obtain ⟨n, hn1, hn2⟩ := (hfreq.and_eventually hb).exists
    exact hn1.not_ge hn2

/-! ### Main theorem on consecutive remainder-count differences -/

/-- Bounds and unboundedness of downward jumps for consecutive differences of `remainderCount`. -/
theorem remainderCount_consecutive_diffs :
    (∀ n : ℕ, 1 ≤ n → remainderCount (n + 1) ≤ remainderCount n + 1) ∧
    ((fun n : ℕ ↦ (remainderCount n : ℝ) - (remainderCount (n + 1) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)))) ∧
    Filter.liminf
      (fun n : ℕ ↦
        ((((remainderCount (n + 1) : ℤ) - (remainderCount n : ℤ) : ℤ) : ℝ) : EReal))
      Filter.atTop = ⊥ :=
  ⟨fun n _ ↦ remainderCount_succ_le n, remainderCount_sub_succ_isBigO,
    liminf_remainderCount_succ_sub_eq_bot⟩

end Papers.arxiv_2508_20853
