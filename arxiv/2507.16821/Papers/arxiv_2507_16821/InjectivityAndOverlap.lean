module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "Imbalance Prime
   Sieving: Every Prime Gap Is a Result of a Möbius Imbalance Obstruction", arXiv:2507.16821
   (v1), https://arxiv.org/abs/2507.16821v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16821.Defs

import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Projective Injectivity and Möbius Conjugate Overlap (`arXiv:2507.16821v1`)

Formalization of Theorem 2 (projective ratio characterization of equal imbalances), Proposition 2
($\mathcal{I} \cap \mu(\mathcal{I}) = \{2/5, 3/7\}$), and Corollary 1 from Section 2 of
Bilokon (2025).

## Main declarations

- `Papers.arxiv_2507_16821.imbalanceNat_eq_iff_of_le`: for nonnegative integers $y \le x$
  with $0 < x$ and $v \le u$ with $0 < u$, $\delta(x, y) = \delta(u, v)$ iff
  $(x, y) = \alpha (u, v)$ for some $\alpha \in \mathbb{Q}_{>0}$.
- `Papers.arxiv_2507_16821.imbalanceNat_eq_iff`: unordered projective equivalence for all
  nonzero pairs $(x, y), (u, v) \in \mathbb{Z}_{\ge 0}^2$ ($0 < x + y$ and $0 < u + v$):
  $\delta(x, y) = \delta(u, v)$ iff $(x, y) = \alpha (u, v)$ or $(x, y) = \alpha (v, u)$ for
  some $\alpha \in \mathbb{Q}_{>0}$.
- `Papers.arxiv_2507_16821.primeImbalanceSet_inter_mobiusConj`: complete proof that
  $\mathcal{I} \cap \mu(\mathcal{I}) = \{2/5, 3/7\}$ across all primes.
- `Papers.arxiv_2507_16821.not_both_prime_of_mobiusConj_mem_diff`: Corollary 1 showing that if
  $\mu(\delta(p, q)) \in \mathcal{I} \setminus \{2/5, 3/7\}$, then $p$ and $q$ are not both prime.

## Source correspondence

- Theorem 2 (`main.tex:119-163`): `imbalanceNat_eq_iff_of_le`, `imbalanceNat_eq_iff`.
- Proposition 2 (`main.tex:165-213`): `primeImbalanceSet_inter_mobiusConj`.
- Corollary 1 (`main.tex:215-217`): `not_both_prime_of_mobiusConj_mem_diff`.

## Formalization Notes

- Theorem 2 (`main.tex:120`) states `(x, y) = (u, v)` on the LHS (a typographical slip for
  $\delta(x, y) = \delta(u, v)$) and restricts the scaling factor to $\alpha \in \mathbb{Z}_{\ge 0}$
  without accounting for rational ratios $\alpha \in \mathbb{Q}_{>0}$, swap symmetry
  $\delta(x, y) = \delta(y, x)$, or the indeterminate point $(0, 0)$ (and $\alpha = 0$ failing the
  converse). We formalize the exact rational projective equivalence on all nonzero pairs
  $0 < x + y$ and $0 < u + v$; see `Papers/arxiv_2507_16821/Errata.lean` and
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2507_16821

public section

/-! ### Theorem 2: Projective ratio characterization of equal imbalances -/

/-- Ordered projective characterization of equal imbalances (`Theorem 2`, repaired): for
nonnegative integers $y \le x$ with $0 < x$ and $v \le u$ with $0 < u$,
$\delta(x, y) = \delta(u, v)$ iff there exists $\alpha \in \mathbb{Q}_{>0}$ with
$(x, y) = \alpha (u, v)$. -/
theorem imbalanceNat_eq_iff_of_le {x y u v : ℕ} (hx : 0 < x) (hyx : y ≤ x)
    (hu : 0 < u) (hvu : v ≤ u) :
    imbalanceNat x y = imbalanceNat u v ↔
      ∃ α : ℚ, 0 < α ∧ (x : ℚ) = α * (u : ℚ) ∧ (y : ℚ) = α * (v : ℚ) := by
  have hx_pos : (0 : ℚ) < (x : ℚ) := Nat.cast_pos.mpr hx
  have hu_pos : (0 : ℚ) < (u : ℚ) := Nat.cast_pos.mpr hu
  have hxy_pos : (0 : ℚ) < (x : ℚ) + (y : ℚ) := by
    have : (0 : ℚ) ≤ (y : ℚ) := Nat.cast_nonneg y
    linarith
  have huv_pos : (0 : ℚ) < (u : ℚ) + (v : ℚ) := by
    have : (0 : ℚ) ≤ (v : ℚ) := Nat.cast_nonneg v
    linarith
  constructor
  · intro h
    rw [imbalanceNat_of_le hyx, imbalanceNat_of_le hvu,
      div_eq_div_iff hxy_pos.ne' huv_pos.ne'] at h
    have hcross : (x : ℚ) * (v : ℚ) = (y : ℚ) * (u : ℚ) := by linarith
    refine ⟨(x : ℚ) / (u : ℚ), div_pos hx_pos hu_pos, ?_, ?_⟩
    · field_simp [hu_pos.ne']
    · rw [div_mul_eq_mul_div, hcross, mul_div_cancel_right₀ _ hu_pos.ne']
  · rintro ⟨α, hα, hxα, hyα⟩
    rw [imbalanceNat_of_le hyx, imbalanceNat_of_le hvu, hxα, hyα]
    have h1 : α * (u : ℚ) + α * (v : ℚ) ≠ 0 := by
      have hsum : α * (u : ℚ) + α * (v : ℚ) = α * ((u : ℚ) + (v : ℚ)) := by ring
      rw [hsum]
      exact mul_ne_zero hα.ne' huv_pos.ne'
    rw [div_eq_div_iff h1 huv_pos.ne']
    ring

/-- Unordered projective characterization of equal imbalances (`Theorem 2`, repaired): for all
nonzero pairs $(x, y), (u, v) \in \mathbb{Z}_{\ge 0}^2$ ($0 < x + y$ and $0 < u + v$),
$\delta(x, y) = \delta(u, v)$ iff $(x, y) = \alpha (u, v)$ or $(x, y) = \alpha (v, u)$ for some
$\alpha \in \mathbb{Q}_{>0}$. -/
theorem imbalanceNat_eq_iff {x y u v : ℕ} (hxy : 0 < x + y) (huv : 0 < u + v) :
    imbalanceNat x y = imbalanceNat u v ↔
      (∃ α : ℚ, 0 < α ∧ (x : ℚ) = α * (u : ℚ) ∧ (y : ℚ) = α * (v : ℚ)) ∨
        (∃ α : ℚ, 0 < α ∧ (x : ℚ) = α * (v : ℚ) ∧ (y : ℚ) = α * (u : ℚ)) := by
  rcases le_total y x with hyx | hxy_le <;> rcases le_total v u with hvu | huv_le
  · have hx : 0 < x := by omega
    have hu : 0 < u := by omega
    constructor
    · intro h
      exact Or.inl ((imbalanceNat_eq_iff_of_le hx hyx hu hvu).mp h)
    · rintro (h | ⟨α, hα, hxα, hyα⟩)
      · exact (imbalanceNat_eq_iff_of_le hx hyx hu hvu).mpr h
      · have hyx_q : (y : ℚ) ≤ (x : ℚ) := Nat.cast_le.mpr hyx
        have huv_q : (u : ℚ) ≤ (v : ℚ) := by
          have : α * (u : ℚ) ≤ α * (v : ℚ) := by linarith
          exact le_of_mul_le_mul_left this hα
        have huv_nat : u = v := Nat.le_antisymm (Nat.cast_le.mp huv_q) hvu
        subst huv_nat
        exact (imbalanceNat_eq_iff_of_le hx hyx hu le_rfl).mpr ⟨α, hα, hxα, hyα⟩
  · have hx : 0 < x := by omega
    have hv : 0 < v := by omega
    constructor
    · intro h
      rw [imbalanceNat_comm u v] at h
      exact Or.inr ((imbalanceNat_eq_iff_of_le hx hyx hv huv_le).mp h)
    · rintro (⟨α, hα, hxα, hyα⟩ | h)
      · have hyx_q : (y : ℚ) ≤ (x : ℚ) := Nat.cast_le.mpr hyx
        have hvu_q : (v : ℚ) ≤ (u : ℚ) := by
          have : α * (v : ℚ) ≤ α * (u : ℚ) := by linarith
          exact le_of_mul_le_mul_left this hα
        have huv_nat : u = v := Nat.le_antisymm huv_le (Nat.cast_le.mp hvu_q)
        subst huv_nat
        exact (imbalanceNat_eq_iff_of_le hx hyx hv le_rfl).mpr ⟨α, hα, hxα, hyα⟩
      · rw [imbalanceNat_comm u v]
        exact (imbalanceNat_eq_iff_of_le hx hyx hv huv_le).mpr h
  · have hy : 0 < y := by omega
    have hu : 0 < u := by omega
    constructor
    · intro h
      rw [imbalanceNat_comm x y] at h
      obtain ⟨α, hα, hyα, hxα⟩ := (imbalanceNat_eq_iff_of_le hy hxy_le hu hvu).mp h
      exact Or.inr ⟨α, hα, hxα, hyα⟩
    · rintro (⟨α, hα, hxα, hyα⟩ | ⟨α, hα, hxα, hyα⟩)
      · have hxy_q : (x : ℚ) ≤ (y : ℚ) := Nat.cast_le.mpr hxy_le
        have huv_q : (u : ℚ) ≤ (v : ℚ) := by
          have : α * (u : ℚ) ≤ α * (v : ℚ) := by linarith
          exact le_of_mul_le_mul_left this hα
        have huv_nat : u = v := Nat.le_antisymm (Nat.cast_le.mp huv_q) hvu
        subst huv_nat
        rw [imbalanceNat_comm x y]
        exact (imbalanceNat_eq_iff_of_le hy hxy_le hu le_rfl).mpr ⟨α, hα, hyα, hxα⟩
      · rw [imbalanceNat_comm x y]
        exact (imbalanceNat_eq_iff_of_le hy hxy_le hu hvu).mpr ⟨α, hα, hyα, hxα⟩
  · have hy : 0 < y := by omega
    have hv : 0 < v := by omega
    constructor
    · intro h
      rw [imbalanceNat_comm x y, imbalanceNat_comm u v] at h
      obtain ⟨α, hα, hyα, hxα⟩ := (imbalanceNat_eq_iff_of_le hy hxy_le hv huv_le).mp h
      exact Or.inl ⟨α, hα, hxα, hyα⟩
    · rintro (⟨α, hα, hxα, hyα⟩ | ⟨α, hα, hxα, hyα⟩)
      · rw [imbalanceNat_comm x y, imbalanceNat_comm u v]
        exact (imbalanceNat_eq_iff_of_le hy hxy_le hv huv_le).mpr ⟨α, hα, hyα, hxα⟩
      · have hxy_q : (x : ℚ) ≤ (y : ℚ) := Nat.cast_le.mpr hxy_le
        have hvu_q : (v : ℚ) ≤ (u : ℚ) := by
          have : α * (v : ℚ) ≤ α * (u : ℚ) := by linarith
          exact le_of_mul_le_mul_left this hα
        have huv_nat : u = v := Nat.le_antisymm huv_le (Nat.cast_le.mp hvu_q)
        subst huv_nat
        rw [imbalanceNat_comm x y]
        exact (imbalanceNat_eq_iff_of_le hy hxy_le hv le_rfl).mpr ⟨α, hα, hyα, hxα⟩

/-! ### Proposition 2: Exact characterization of $\mathcal{I} \cap \mu(\mathcal{I})$ -/

private lemma two_fifths_mem_primeImbalanceSet : (2 / 5 : ℚ) ∈ primeImbalanceSet := by
  let p7 : Nat.Primes := ⟨7, by decide⟩
  let p3 : Nat.Primes := ⟨3, by decide⟩
  have h : imbalancePrime p7 p3 = 2 / 5 := by
    rw [imbalancePrime_def, imbalanceNat_of_le (by decide)]
    norm_num
  exact h ▸ imbalancePrime_mem_primeImbalanceSet p7 p3

private lemma three_sevenths_mem_primeImbalanceSet : (3 / 7 : ℚ) ∈ primeImbalanceSet := by
  let p5 : Nat.Primes := ⟨5, by decide⟩
  let p2 : Nat.Primes := ⟨2, by decide⟩
  have h : imbalancePrime p5 p2 = 3 / 7 := by
    rw [imbalancePrime_def, imbalanceNat_of_le (by decide)]
    norm_num
  exact h ▸ imbalancePrime_mem_primeImbalanceSet p5 p2

private lemma two_fifths_mem_inter :
    (2 / 5 : ℚ) ∈ primeImbalanceSet ∩ (mobiusConjRat '' primeImbalanceSet) := by
  refine ⟨two_fifths_mem_primeImbalanceSet, 3 / 7, three_sevenths_mem_primeImbalanceSet, ?_⟩
  rw [mobiusConjRat_def]
  norm_num

private lemma three_sevenths_mem_inter :
    (3 / 7 : ℚ) ∈ primeImbalanceSet ∩ (mobiusConjRat '' primeImbalanceSet) := by
  refine ⟨three_sevenths_mem_primeImbalanceSet, 2 / 5, two_fifths_mem_primeImbalanceSet, ?_⟩
  rw [mobiusConjRat_def]
  norm_num

private lemma coprime_sub_two_add_two_of_odd {r : ℕ} (hr : r % 2 = 1) (hr2 : 2 ≤ r) :
    Nat.Coprime (r - 2) (r + 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd (r - 2) (r + 2)
  have hg1 : g ∣ r - 2 := Nat.gcd_dvd_left _ _
  have hg2 : g ∣ r + 2 := Nat.gcd_dvd_right _ _
  have hg4 : g ∣ 4 := by
    have hdiff : (r + 2) - (r - 2) = 4 := by omega
    rw [← hdiff]
    exact Nat.dvd_sub hg2 hg1
  have hg_odd : ¬ 2 ∣ g := by
    intro h2
    have : 2 ∣ r - 2 := dvd_trans h2 hg1
    omega
  have hg_le : g ≤ 4 := Nat.le_of_dvd (by decide) hg4
  have hg_cases : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 := by omega
  rcases hg_cases with h | h | h | h | h
  · rw [h] at hg4
    exact absurd hg4 (by decide)
  · exact h
  · rw [h] at hg_odd
    exact absurd (dvd_refl 2) hg_odd
  · rw [h] at hg4
    exact absurd hg4 (by decide)
  · rw [h] at hg_odd
    exact absurd (by decide : 2 ∣ 4) hg_odd

private lemma prime_triplet_step_two {a b c : ℕ} (ha : Nat.Prime a) (hb : Nat.Prime b)
    (hc : Nat.Prime c) (hab : b = a + 2) (hbc : c = b + 2) :
    a = 3 ∧ b = 5 ∧ c = 7 := by
  have hmod : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have ha3 : a = 3 :=
      ((ha.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by decide)).symm
    exact ⟨ha3, by omega, by omega⟩
  · have hb_dvd : 3 ∣ b := by
      have : b % 3 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero this
    have hb3 : b = 3 :=
      ((hb.eq_one_or_self_of_dvd 3 hb_dvd).resolve_left (by decide)).symm
    have ha1 : a = 1 := by omega
    exact absurd ha1 ha.ne_one
  · have hc_dvd : 3 ∣ c := by
      have : c % 3 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero this
    have hc3 : c = 3 :=
      ((hc.eq_one_or_self_of_dvd 3 hc_dvd).resolve_left (by decide)).symm
    have ha1 : a = 1 := by omega
    exact absurd ha1 ha.ne_one

private lemma ordered_prime_overlap_mem {p q r s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hr : Nat.Prime r) (hs : Nat.Prime s) (hqp : q ≤ p) (hsr : s ≤ r)
    (heq : imbalanceNat r s = mobiusConjRat (imbalanceNat p q)) :
    imbalanceNat r s = 2 / 5 ∨ imbalanceNat r s = 3 / 7 := by
  rw [mobiusConjRat_imbalanceNat_of_le hp.pos hqp] at heq
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq.pos
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr hp.pos
  have hsr_lt : s < r := by
    rcases eq_or_lt_of_le hsr with rfl | hlt
    · simp only [imbalanceNat_self] at heq
      have : (0 : ℚ) < (q : ℚ) / (p : ℚ) := div_pos hq_pos hp_pos
      linarith
    · exact hlt
  have hqp_lt : q < p := by
    rcases eq_or_lt_of_le hqp with rfl | hlt
    · rw [div_self hp_pos.ne'] at heq
      have hlt1 := imbalanceNat_lt_one hr.pos hs.pos
      linarith
    · exact hlt
  rw [imbalanceNat_of_le hsr] at heq
  have hrs_pos : (0 : ℚ) < (r : ℚ) + (s : ℚ) := by
    have : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr.pos
    have : (0 : ℚ) < (s : ℚ) := Nat.cast_pos.mpr hs.pos
    linarith
  rw [div_eq_div_iff hrs_pos.ne' hp_pos.ne'] at heq
  have hnat_q : ((r - s : ℕ) : ℚ) * (p : ℚ) = (q : ℚ) * ((r + s : ℕ) : ℚ) := by
    rw [Nat.cast_sub hsr, Nat.cast_add]
    exact heq
  have hnat : (r - s) * p = q * (r + s) := by exact_mod_cast hnat_q
  have hcop_pq : Nat.Coprime q p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq.pos hqp_lt)).symm
  by_cases hs2 : s = 2
  · subst hs2
    have hr_odd : r % 2 = 1 := by
      have h2 := hr.eq_two_or_odd
      omega
    have hcop_r : Nat.Coprime (r - 2) (r + 2) := coprime_sub_two_add_two_of_odd hr_odd hr.two_le
    have hq_dvd : q ∣ r - 2 := hcop_pq.dvd_of_dvd_mul_right ⟨r + 2, by linarith⟩
    have hr_dvd_q : r - 2 ∣ q := hcop_r.dvd_of_dvd_mul_right ⟨p, by linarith⟩
    have hq_eq : q = r - 2 := Nat.dvd_antisymm hq_dvd hr_dvd_q
    have hp_eq : p = r + 2 := by
      have hmul : (r - 2) * p = (r - 2) * (r + 2) := by
        calc
          (r - 2) * p = q * (r + 2) := hnat
          _ = (r - 2) * (r + 2) := by rw [hq_eq]
      exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
    obtain ⟨_, hr5, _⟩ := prime_triplet_step_two hq hr hp (by omega) (by omega)
    right
    subst hr5
    rw [imbalanceNat_of_le (by decide)]
    norm_num
  · have hs_gt2 : 2 < s := lt_of_le_of_ne hs.two_le (Ne.symm hs2)
    have hr_gt2 : 2 < r := lt_trans hs_gt2 hsr_lt
    have hs_odd : s % 2 = 1 := (hs.eq_two_or_odd).resolve_left (by omega)
    have hr_odd : r % 2 = 1 := (hr.eq_two_or_odd).resolve_left (by omega)
    set a := (r - s) / 2
    set b := (r + s) / 2
    have ha_eq : r - s = 2 * a := by omega
    have hb_eq : r + s = 2 * b := by omega
    have hab_pq : a * p = q * b := by
      have h2 : 2 * (a * p) = 2 * (q * b) := by
        calc
          2 * (a * p) = (2 * a) * p := by ring
          _ = (r - s) * p := by rw [← ha_eq]
          _ = q * (r + s) := hnat
          _ = q * (2 * b) := by rw [hb_eq]
          _ = 2 * (q * b) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
    have hcop_rs : Nat.Coprime r s :=
      hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hs.pos hsr_lt)
    have hcop_ab : Nat.Coprime a b := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd a b
      have hg_a : g ∣ a := Nat.gcd_dvd_left a b
      have hg_b : g ∣ b := Nat.gcd_dvd_right a b
      have hr_sum : r = b + a := by omega
      have hs_diff : s = b - a := by omega
      have hg_r : g ∣ r := hr_sum ▸ Nat.dvd_add hg_b hg_a
      have hg_s : g ∣ s := hs_diff ▸ Nat.dvd_sub hg_b hg_a
      have hg_gcd : g ∣ r.gcd s := Nat.dvd_gcd hg_r hg_s
      rw [Nat.coprime_iff_gcd_eq_one.mp hcop_rs] at hg_gcd
      exact Nat.dvd_one.mp hg_gcd
    have hq_dvd_a : q ∣ a := hcop_pq.dvd_of_dvd_mul_right ⟨b, by linarith⟩
    have ha_dvd_q : a ∣ q := hcop_ab.dvd_of_dvd_mul_right ⟨p, by linarith⟩
    have ha_q : a = q := Nat.dvd_antisymm ha_dvd_q hq_dvd_a
    have hb_p : b = p := by
      have hmul : q * b = q * p := by
        calc
          q * b = a * p := hab_pq.symm
          _ = q * p := by rw [ha_q]
      exact Nat.eq_of_mul_eq_mul_left hq.pos hmul
    have hr_pq : r = p + q := by omega
    have hs_pq : s = p - q := by omega
    by_cases hq2 : q = 2
    · subst hq2
      obtain ⟨hs3, hp5, _⟩ := prime_triplet_step_two hs hp hr (by omega) (by omega)
      left
      have hr7 : r = 7 := by omega
      subst hr7 hs3
      rw [imbalanceNat_of_le (by decide)]
      norm_num
    · have hq_gt2 : 2 < q := lt_of_le_of_ne hq.two_le (Ne.symm hq2)
      have hp_gt2 : 2 < p := lt_trans hq_gt2 hqp_lt
      have hq_odd : q % 2 = 1 := (hq.eq_two_or_odd).resolve_left (by omega)
      have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
      have hr_even : 2 ∣ r := by
        have : r % 2 = 0 := by omega
        exact Nat.dvd_of_mod_eq_zero this
      have hr_ne2 : r ≠ 2 := by omega
      have hr2 : 2 = r := (hr.eq_one_or_self_of_dvd 2 hr_even).resolve_left (by decide)
      exact absurd hr2.symm hr_ne2

/-- Proposition 2 (`main.tex:165-213`): the intersection of the prime imbalance set
$\mathcal{I} = \{\delta_{\mathbb{P}}(p, q) \mid p, q \in \mathbb{P}\}$ with its Möbius conjugate
image $\mu(\mathcal{I})$ equals $\{2/5, 3/7\}$. -/
theorem primeImbalanceSet_inter_mobiusConj :
    primeImbalanceSet ∩ (mobiusConjRat '' primeImbalanceSet) = ({2 / 5, 3 / 7} : Set ℚ) := by
  ext δ
  constructor
  · rintro ⟨hmem1, _, hmem2, hconj⟩
    obtain ⟨r₀, s₀, rfl⟩ := mem_primeImbalanceSet_iff.mp hmem1
    obtain ⟨p₀, q₀, rfl⟩ := mem_primeImbalanceSet_iff.mp hmem2
    let r : Nat.Primes := if s₀.1 ≤ r₀.1 then r₀ else s₀
    let s : Nat.Primes := if s₀.1 ≤ r₀.1 then s₀ else r₀
    let p : Nat.Primes := if q₀.1 ≤ p₀.1 then p₀ else q₀
    let q : Nat.Primes := if q₀.1 ≤ p₀.1 then q₀ else p₀
    have hrs_eq : imbalanceNat r.1 s.1 = imbalancePrime r₀ s₀ := by
      by_cases h : s₀.1 ≤ r₀.1
      · simp [r, s, h, imbalancePrime_def]
      · simp [r, s, h, imbalancePrime_def, imbalanceNat_comm]
    have hpq_eq : imbalanceNat p.1 q.1 = imbalancePrime p₀ q₀ := by
      by_cases h : q₀.1 ≤ p₀.1
      · simp [p, q, h, imbalancePrime_def]
      · simp [p, q, h, imbalancePrime_def, imbalanceNat_comm]
    have hsr : s.1 ≤ r.1 := by
      by_cases h : s₀.1 ≤ r₀.1
      · simp [r, s, h]
      · simp [r, s, h]; omega
    have hqp : q.1 ≤ p.1 := by
      by_cases h : q₀.1 ≤ p₀.1
      · simp [p, q, h]
      · simp [p, q, h]; omega
    have heq : imbalanceNat r.1 s.1 = mobiusConjRat (imbalanceNat p.1 q.1) := by
      rw [hrs_eq, hpq_eq, hconj]
    rcases ordered_prime_overlap_mem p.2 q.2 r.2 s.2 hqp hsr heq with h25 | h37
    · exact Or.inl (hrs_eq.symm.trans h25)
    · exact Or.inr (hrs_eq.symm.trans h37)
  · rintro (rfl | rfl)
    · exact two_fifths_mem_inter
    · exact three_sevenths_mem_inter

/-! ### Corollary 1: Non-primality criterion from conjugate overlap -/

/-- Corollary 1 (`main.tex:215-217`): for positive integers $p, q$, if
$\mu(\delta(p, q)) \in \mathcal{I} \setminus \{2/5, 3/7\}$, then at least one of $p, q$ is not
prime. -/
theorem not_both_prime_of_mobiusConj_mem_diff {p q : ℕ}
    (h : mobiusConjRat (imbalanceNat p q) ∈ primeImbalanceSet \ ({2 / 5, 3 / 7} : Set ℚ)) :
    ¬ (Nat.Prime p ∧ Nat.Prime q) := by
  rintro ⟨hp, hq⟩
  let pp : Nat.Primes := ⟨p, hp⟩
  let qq : Nat.Primes := ⟨q, hq⟩
  have hmem_I : imbalanceNat p q ∈ primeImbalanceSet := by
    have heq : imbalancePrime pp qq = imbalanceNat p q := imbalancePrime_def pp qq
    exact heq ▸ imbalancePrime_mem_primeImbalanceSet pp qq
  have hmem_inter :
      mobiusConjRat (imbalanceNat p q) ∈
        primeImbalanceSet ∩ (mobiusConjRat '' primeImbalanceSet) :=
    ⟨h.1, imbalanceNat p q, hmem_I, rfl⟩
  rw [primeImbalanceSet_inter_mobiusConj] at hmem_inter
  exact h.2 hmem_inter

end

end Papers.arxiv_2507_16821
