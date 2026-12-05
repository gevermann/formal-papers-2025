module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed L. Nadji, Moussa Ahmia, "On the
   arithmetic properties of partitions into parts simultaneously $4$-regular and $9$-distinct",
   arXiv:2506.07704, https://arxiv.org/abs/2506.07704. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07704.ThetaSeries

/-!
# Lemmas 2.3–2.5: Cui--Gu Prime $p$-Dissections and Prime-Power Congruences

Formalizes Lemmas 2.3, 2.4, and 2.5 (`\label{psidissectionlemma}`, equations
`\eqref{psidissection}`, `\eqref{fdissection}`, and
`\eqref{binomiallemma}`, lines 164–193) of Nadji and Ahmia, *On the arithmetic properties of
partitions into parts simultaneously $4$-regular and $9$-distinct* (`arXiv:2506.07704`):
* `Papers.arxiv_2506_07704.tri_not_modEq_prime` and
  `Papers.arxiv_2506_07704.ramanujanPsi_prime_dissection` (Lemma 2.3): Cui--Gu prime
  $p$-dissection of $\psi(q)$.
* `Papers.arxiv_2506_07704.pmPrimeShift`,
  `Papers.arxiv_2506_07704.pentagonalSeries_prime_dissection` (Lemma 2.4): Cui--Gu prime
  $p$-dissection of $f_1$ for $p \ge 5$.
* `Papers.arxiv_2506_07704.eulerProd_prime_pow_modEq` and
  `Papers.arxiv_2506_07704.eulerProd_prime_pow_zmod` (Lemma 2.5): prime-power Frobenius
  congruence $f_{pm}^{p^{k-1}} \equiv f_m^{p^k} \pmod{p^k}$.
-/

@[expose] public section

namespace Papers.arxiv_2506_07704

open Finset PowerSeries QAnalogue

/-! ### Lemma 2.3: Cui--Gu Prime $p$-Dissection of $\psi(q)$ -/

section Lemma2_3

/-- **Lemma 2.3 (second assertion)** (`\label{psidissectionlemma}`, line 170):
for any odd prime $p$ and $0 \le m \le (p - 3) / 2$,
$\frac{m^2 + m}{2} \not\equiv \frac{p^2 - 1}{8} \pmod{p}$. -/
theorem tri_not_modEq_prime {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {m : ℕ}
    (hm : m ≤ (p - 3) / 2) :
    ¬ ((m * (m + 1) / 2 : ℤ) ≡ (((p : ℤ) ^ 2 - 1) / 8) [ZMOD p]) := by
  intro hmod
  obtain ⟨r, rfl⟩ := hp_odd
  have hr1 : 1 ≤ r := by have := hp.two_le; omega
  have h8m : (8 : ℤ) * ((m : ℤ) * ((m : ℤ) + 1) / 2) = (2 * (m : ℤ) + 1) ^ 2 - 1 := by
    have := int_two_mul_tri (m : ℤ)
    linarith
  have h8p : (8 : ℤ) * ((((2 * r + 1 : ℕ) : ℤ) ^ 2 - 1) / 8) =
      ((2 * r + 1 : ℕ) : ℤ) ^ 2 - 1 := by
    have htr : (2 : ℤ) * ((r * (r + 1) / 2 : ℕ) : ℤ) = (r : ℤ) * (r + 1) := by
      exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))
    have hdiv : (8 : ℤ) ∣ ((2 * r + 1 : ℕ) : ℤ) ^ 2 - 1 := by
      refine ⟨((r * (r + 1) / 2 : ℕ) : ℤ), ?_⟩
      push_cast
      calc
        (2 * (r : ℤ) + 1) ^ 2 - 1 = 4 * ((r : ℤ) * (r + 1)) := by ring
        _ = 4 * (2 * ((r * (r + 1) / 2 : ℕ) : ℤ)) := by rw [← htr]
        _ = 8 * ((r * (r + 1) / 2 : ℕ) : ℤ) := by ring
    exact Int.mul_ediv_cancel' hdiv
  have hmul8 := hmod.mul_left 8
  rw [h8m, h8p] at hmul8
  have hdvd : ((2 * r + 1 : ℕ) : ℤ) ∣ (2 * (m : ℤ) + 1) ^ 2 := by
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmul8.symm
    refine ⟨t + (2 * (r : ℤ) + 1), ?_⟩
    push_cast at ht ⊢
    linear_combination ht
  have hdvd_nat : (2 * r + 1) ∣ (2 * m + 1) ^ 2 := by exact_mod_cast hdvd
  have hdvd_lin : (2 * r + 1) ∣ (2 * m + 1) := hp.dvd_of_dvd_pow hdvd_nat
  have hle : 2 * m + 1 < 2 * r + 1 := by omega
  exact absurd (Nat.le_of_dvd (by omega) hdvd_lin) (by omega)

private lemma ramanujanPsi_quad_identity (r k : ℕ) (m : ℤ) :
    (((2 * r + 1) ^ 2 + (2 * k + 1) * (2 * r + 1)) / 2 : ℤ) * (m * (m + 1) / 2) +
      (((2 * r + 1) ^ 2 - (2 * k + 1) * (2 * r + 1)) / 2 : ℤ) * (m * (m - 1) / 2) =
    (((2 * r + 1) : ℤ) * m + k) * (((2 * r + 1) : ℤ) * m + k + 1) / 2 -
      (k * (k + 1) / 2 : ℕ) := by
  have h1 : (2 : ℤ) * (((2 * r + 1) ^ 2 + (2 * k + 1) * (2 * r + 1)) / 2) =
      (2 * r + 1) ^ 2 + (2 * k + 1) * (2 * r + 1) :=
    Int.mul_ediv_cancel' ⟨(2 * r + 1) * (r + k + 1), by ring⟩
  have h2 : (2 : ℤ) * (((2 * r + 1) ^ 2 - (2 * k + 1) * (2 * r + 1)) / 2) =
      (2 * r + 1) ^ 2 - (2 * k + 1) * (2 * r + 1) :=
    Int.mul_ediv_cancel' ⟨(2 * r + 1) * (r - k), by ring⟩
  have h3 := int_two_mul_tri m
  have h4 := int_two_mul_tri_pred m
  have h5 := int_two_mul_tri (((2 * r + 1) : ℤ) * m + k)
  have h6 : (2 : ℤ) * ((k * (k + 1) / 2 : ℕ) : ℤ) = (k : ℤ) * (k + 1) := by
    exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
  suffices h4x :
      4 * ((((2 * r + 1) ^ 2 + (2 * k + 1) * (2 * r + 1)) / 2 : ℤ) * (m * (m + 1) / 2) +
        (((2 * r + 1) ^ 2 - (2 * k + 1) * (2 * r + 1)) / 2 : ℤ) * (m * (m - 1) / 2)) =
      4 * ((((2 * r + 1) : ℤ) * m + k) * (((2 * r + 1) : ℤ) * m + k + 1) / 2 -
        (k * (k + 1) / 2 : ℕ)) by omega
  calc
    4 * ((((2 * r + 1) ^ 2 + (2 * k + 1) * (2 * r + 1)) / 2 : ℤ) * (m * (m + 1) / 2) +
          (((2 * r + 1) ^ 2 - (2 * k + 1) * (2 * r + 1)) / 2 : ℤ) * (m * (m - 1) / 2))
      = (2 * (((2 * r + 1) ^ 2 + (2 * k + 1) * (2 * r + 1)) / 2 : ℤ)) *
          (2 * (m * (m + 1) / 2)) +
        (2 * (((2 * r + 1) ^ 2 - (2 * k + 1) * (2 * r + 1)) / 2 : ℤ)) *
          (2 * (m * (m - 1) / 2)) := by ring
    _ = ((2 * r + 1) ^ 2 + (2 * k + 1) * (2 * r + 1)) * (m * (m + 1)) +
        ((2 * r + 1) ^ 2 - (2 * k + 1) * (2 * r + 1)) * (m * (m - 1)) := by
        rw [h1, h2, h3, h4]
    _ = 2 * ((((2 * r + 1) : ℤ) * m + k) * (((2 * r + 1) : ℤ) * m + k + 1)) -
        2 * ((k : ℤ) * (k + 1)) := by ring
    _ = 2 * (2 * ((((2 * r + 1) : ℤ) * m + k) * (((2 * r + 1) : ℤ) * m + k + 1) / 2)) -
        2 * (2 * ((k * (k + 1) / 2 : ℕ) : ℤ)) := by rw [h5, h6]
    _ = 4 * ((((2 * r + 1) : ℤ) * m + k) * (((2 * r + 1) : ℤ) * m + k + 1) / 2 -
        (k * (k + 1) / 2 : ℕ)) := by ring

private lemma ramanujanPsi_mid_exp (r q : ℕ) :
    ((2 * r + 1) ^ 2 - 1) / 8 + (2 * r + 1) ^ 2 * (q * (q + 1) / 2) =
      ((2 * r + 1) * q + r) * ((2 * r + 1) * q + r + 1) / 2 := by
  have hr := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))
  have h1 : 8 * (((2 * r + 1) ^ 2 - 1) / 8) = (2 * r + 1) ^ 2 - 1 := by
    have : (2 * r + 1) ^ 2 - 1 = 8 * (r * (r + 1) / 2) := by
      zify [show 1 ≤ (2 * r + 1) ^ 2 by nlinarith] at hr ⊢; linarith
    omega
  have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self q))
  have h3 := Nat.mul_div_cancel'
    (even_iff_two_dvd.mp (Nat.even_mul_succ_self ((2 * r + 1) * q + r)))
  zify [show 1 ≤ (2 * r + 1) ^ 2 by nlinarith] at h1 h2 h3 ⊢
  nlinarith

private lemma ramanujanPsi_prime_dissection_term_k (R : Type*) [CommRing R] {r k : ℕ}
    (hk : k < r) (N : ℕ) :
    coeff N ((X : R⟦X⟧) ^ (k * (k + 1) / 2) *
      ramanujanF ((X : R⟦X⟧) ^ (((2 * r + 1) ^ 2 + (2 * k + 1) * (2 * r + 1)) / 2))
        ((X : R⟦X⟧) ^ (((2 * r + 1) ^ 2 - (2 * k + 1) * (2 * r + 1)) / 2))) =
    (((Finset.filter (fun n ↦ n % (2 * r + 1) = k ∨ n % (2 * r + 1) = 2 * r - k)
      (Finset.range (N + 1))).filter
      (fun n ↦ n * (n + 1) / 2 = N)).card : R) := by
  rw [coeff_X_pow_mul']
  split_ifs with hle
  · rw [ramanujanF_def, coeff_mk, map_sum]
    set a := ((2 * r + 1) ^ 2 + (2 * k + 1) * (2 * r + 1)) / 2
    set b := ((2 * r + 1) ^ 2 - (2 * k + 1) * (2 * r + 1)) / 2
    have ha_pos : 0 < a := by
      have : 2 ≤ (2 * r + 1) ^ 2 + (2 * k + 1) * (2 * r + 1) := by nlinarith
      dsimp only [a]; omega
    have hb_pos : 0 < b := by
      have : 2 ≤ (2 * r + 1) ^ 2 - (2 * k + 1) * (2 * r + 1) := by
        have : (2 * k + 1) * (2 * r + 1) + 2 ≤ (2 * r + 1) ^ 2 := by nlinarith
        omega
      dsimp only [b]; omega
    have ha_cast : (a : ℤ) = (((2 * r + 1 : ℤ) ^ 2 + (2 * k + 1) * (2 * r + 1)) / 2) := by
      have h1 : 2 * a = (2 * r + 1) ^ 2 + (2 * k + 1) * (2 * r + 1) :=
        Nat.mul_div_cancel' ⟨(2 * r + 1) * (r + k + 1), by ring⟩
      zify at h1; omega
    have hb_cast : (b : ℤ) = (((2 * r + 1 : ℤ) ^ 2 - (2 * k + 1) * (2 * r + 1)) / 2) := by
      have h1 : 2 * b = (2 * r + 1) ^ 2 - (2 * k + 1) * (2 * r + 1) :=
        Nat.mul_div_cancel' ⟨(2 * r + 1) * (r - k), by
          zify [show (2 * k + 1) * (2 * r + 1) ≤ (2 * r + 1) ^ 2 by nlinarith,
            show k ≤ r by omega]; ring⟩
      zify [show (2 * k + 1) * (2 * r + 1) ≤ (2 * r + 1) ^ 2 by nlinarith] at h1
      omega
    have hjterm : ∀ m : ℤ,
        coeff (N - k * (k + 1) / 2) (jacobiTerm ((X : R⟦X⟧) ^ a) ((X : R⟦X⟧) ^ b) m) =
        if (((2 * r + 1 : ℤ) * m + k) * ((2 * r + 1 : ℤ) * m + k + 1) / 2 = (N : ℤ)) then
          1 else 0 := by
      intro m
      have hq := ramanujanPsi_quad_identity r k m
      cases m with
      | ofNat j =>
        simp only [Int.ofNat_eq_natCast] at hq ⊢
        simp only [jacobiTerm_natCast, ← pow_mul, ← pow_add, coeff_X_pow]
        have h1 : ((a * (j * (j + 1) / 2) + b * (j * (j - 1) / 2) : ℕ) : ℤ) =
            ((a : ℤ) * ((j : ℤ) * (j + 1) / 2) + (b : ℤ) * ((j : ℤ) * (j - 1) / 2)) := by
          have := int_two_mul_tri (j : ℤ); have := int_two_mul_tri_pred (j : ℤ)
          have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self j))
          have hnat : 2 * (j * (j - 1) / 2) = j * (j - 1) := by
            cases j with
            | zero => rfl
            | succ u =>
              rw [Nat.add_sub_cancel, Nat.mul_comm (u + 1) u]
              exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self u))
          zify at hnat; cases j <;> simp at hnat ⊢
        have h1_iff : N - k * (k + 1) / 2 = a * (j * (j + 1) / 2) + b * (j * (j - 1) / 2) ↔
            (((2 * r + 1 : ℤ) * j + k) * ((2 * r + 1 : ℤ) * j + k + 1) / 2 = (N : ℤ)) := by
          rw [← Int.ofNat_inj, Nat.cast_sub hle, h1, ha_cast, hb_cast]
          omega
        split_ifs with h1' h2' h2'
        · rfl
        · exact absurd (h1_iff.mp h1') h2'
        · exact absurd (h1_iff.mpr h2') h1'
        · rfl
      | negSucc j =>
        simp only [jacobiTerm_negSucc, ← pow_mul, ← pow_add, coeff_X_pow]
        have ht1 := int_two_mul_tri (Int.negSucc j)
        have ht2 := int_two_mul_tri_pred (Int.negSucc j)
        have ht3 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self j))
        have ht4 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (j + 1)))
        have htri1 : ((j * (j + 1) / 2 : ℕ) : ℤ) =
            (Int.negSucc j) * (Int.negSucc j + 1) / 2 := by
          rw [Int.negSucc_eq] at ht1 ⊢; zify at ht3; push_cast at ht1 ht3 ⊢
          have hring : -(↑j + 1 : ℤ) * (-(↑j + 1) + 1) = (j : ℤ) * (j + 1) := by ring
          linarith
        have htri2 : (((j + 1) * (j + 2) / 2 : ℕ) : ℤ) =
            (Int.negSucc j) * (Int.negSucc j - 1) / 2 := by
          rw [Int.negSucc_eq] at ht2 ⊢; zify at ht4; push_cast at ht2 ht4 ⊢
          have hring : -(↑j + 1 : ℤ) * (-(↑j + 1) - 1) = ((j : ℤ) + 1) * (j + 2) := by ring
          rw [show (j : ℤ) + 1 + 1 = j + 2 by ring] at ht4; linarith
        have h1 : ((a * (j * (j + 1) / 2) + b * ((j + 1) * (j + 2) / 2) : ℕ) : ℤ) =
            ((a : ℤ) * ((Int.negSucc j) * (Int.negSucc j + 1) / 2) +
              (b : ℤ) * ((Int.negSucc j) * (Int.negSucc j - 1) / 2)) := by
          rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, htri1, htri2]
        have h1_iff : N - k * (k + 1) / 2 =
            a * (j * (j + 1) / 2) + b * ((j + 1) * (j + 2) / 2) ↔
            (((2 * r + 1 : ℤ) * (Int.negSucc j) + k) *
              ((2 * r + 1 : ℤ) * (Int.negSucc j) + k + 1) / 2 = (N : ℤ)) := by
          rw [← Int.ofNat_inj, Nat.cast_sub hle, h1, ha_cast, hb_cast]
          omega
        split_ifs with h1' h2' h2'
        · rfl
        · exact absurd (h1_iff.mp h1') h2'
        · exact absurd (h1_iff.mpr h2') h1'
        · rfl
    simp_rw [hjterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_nbij'
      (fun m : ℤ ↦ if 0 ≤ m then (2 * r + 1) * m.toNat + k
        else (2 * r + 1) * (-m - 1).toNat + (2 * r - k))
      (fun n : ℕ ↦ if n % (2 * r + 1) = k then ((n / (2 * r + 1) : ℕ) : ℤ)
        else -((n / (2 * r + 1) : ℕ) : ℤ) - 1) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      split_ifs with hm0
      · set j := m.toNat
        have hj : m = (j : ℤ) := (Int.toNat_of_nonneg hm0).symm
        rw [hj] at hm
        have htri : ((2 * r + 1) * j + k) * ((2 * r + 1) * j + k + 1) / 2 = N := by
          have := Nat.mul_div_cancel'
            (even_iff_two_dvd.mp (Nat.even_mul_succ_self ((2 * r + 1) * j + k)))
          have := int_two_mul_tri (((2 * r + 1 : ℤ) * j + k))
          zify at this ⊢; omega
        have hleN : (2 * r + 1) * j + k ≤ N := by
          set w := (2 * r + 1) * j + k
          have hw := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self w))
          nlinarith
        have hmodk : ((2 * r + 1) * j + k) % (2 * r + 1) = k := by
          rw [Nat.mul_comm (2 * r + 1) j]; exact Nat.mul_add_mod_of_lt (by omega)
        simp only [Finset.mem_range]
        exact ⟨⟨by omega, Or.inl hmodk⟩, htri⟩
      · set j := (-m - 1).toNat
        have hj : m = Int.negSucc j := by rw [Int.negSucc_eq]; omega
        rw [hj] at hm
        have htri_eq : ((2 * r + 1 : ℤ) * (Int.negSucc j) + k) *
            ((2 * r + 1 : ℤ) * (Int.negSucc j) + k + 1) =
            (((2 * r + 1) * j + (2 * r - k) : ℕ) : ℤ) *
            (((2 * r + 1) * j + (2 * r - k) : ℕ) + 1) := by
          rw [Int.negSucc_eq]; push_cast [Nat.cast_sub (by omega : k ≤ 2 * r)]; ring
        have htri : ((2 * r + 1) * j + (2 * r - k)) *
            ((2 * r + 1) * j + (2 * r - k) + 1) / 2 = N := by
          have hnat_tri := Nat.mul_div_cancel'
            (even_iff_two_dvd.mp (Nat.even_mul_succ_self ((2 * r + 1) * j + (2 * r - k))))
          have hint_tri := int_two_mul_tri (((2 * r + 1 : ℤ) * (Int.negSucc j) + k))
          rw [htri_eq] at hint_tri hm
          have hnat_triZ : (2 : ℤ) * ((((2 * r + 1) * j + (2 * r - k)) *
              ((2 * r + 1) * j + (2 * r - k) + 1) / 2 : ℕ) : ℤ) =
              (((2 * r + 1) * j + (2 * r - k) : ℕ) : ℤ) *
              (((2 * r + 1) * j + (2 * r - k) : ℕ) + 1) := by exact_mod_cast hnat_tri
          have hresZ : ((((2 * r + 1) * j + (2 * r - k)) *
              ((2 * r + 1) * j + (2 * r - k) + 1) / 2 : ℕ) : ℤ) = (N : ℤ) := by
            linarith [hm.2]
          exact_mod_cast hresZ
        have hleN : (2 * r + 1) * j + (2 * r - k) ≤ N := by
          set w := (2 * r + 1) * j + (2 * r - k)
          have hw := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self w))
          nlinarith
        have hmodrk : ((2 * r + 1) * j + (2 * r - k)) % (2 * r + 1) = 2 * r - k := by
          rw [Nat.mul_comm (2 * r + 1) j]; exact Nat.mul_add_mod_of_lt (by omega)
        simp only [Finset.mem_range]
        exact ⟨⟨by omega, Or.inr hmodrk⟩, htri⟩
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn ⊢
      have htri : (n : ℤ) * ((n : ℤ) + 1) / 2 = (N : ℤ) := by
        have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
        have h2 := int_two_mul_tri (n : ℤ)
        have h1Z : (2 : ℤ) * (N : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
          rw [← hn.2]; exact_mod_cast h1
        linarith
      have hnn : (0 : ℤ) ≤ ((n / (2 * r + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
      have hM_nn : (0 : ℤ) ≤ ((N - k * (k + 1) / 2 : ℕ) : ℤ) := Nat.cast_nonneg _
      split_ifs with hmod
      · have hn_eq : (2 * r + 1) * (n / (2 * r + 1)) + k = n := by
          have := Nat.div_add_mod n (2 * r + 1); omega
        have hq_le : n / (2 * r + 1) ≤ N - k * (k + 1) / 2 := by
          have hk2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
          have hn2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
          have hn_ge : 3 * (n / (2 * r + 1)) + k ≤ n := by
            have := Nat.mul_le_mul_right (n / (2 * r + 1)) (by omega : 3 ≤ 2 * r + 1)
            omega
          have hq_add : n / (2 * r + 1) + k * (k + 1) / 2 ≤ N := by nlinarith
          omega
        refine ⟨Finset.mem_Icc.mpr ⟨by omega, by exact_mod_cast hq_le⟩, ?_⟩
        have : (2 * r + 1 : ℤ) * ((n / (2 * r + 1) : ℕ) : ℤ) + k = (n : ℤ) := by
          exact_mod_cast hn_eq
        rw [this]; exact htri
      · have hmod' : n % (2 * r + 1) = 2 * r - k := hn.1.2.resolve_left hmod
        have hn_eq : (2 * r + 1) * (n / (2 * r + 1)) + (2 * r - k) = n := by
          have := Nat.div_add_mod n (2 * r + 1); omega
        have hq_le : n / (2 * r + 1) + 1 ≤ N - k * (k + 1) / 2 := by
          have hk2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
          have hn2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
          have hn_ge : 3 * (n / (2 * r + 1)) + k + 2 ≤ n := by
            have := Nat.mul_le_mul_right (n / (2 * r + 1)) (by omega : 3 ≤ 2 * r + 1)
            omega
          have hq_add : n / (2 * r + 1) + 1 + k * (k + 1) / 2 ≤ N := by nlinarith
          omega
        refine ⟨Finset.mem_Icc.mpr ⟨by zify [hle] at hq_le ⊢; omega, by omega⟩, ?_⟩
        have hlin : (2 * r + 1 : ℤ) * (-((n / (2 * r + 1) : ℕ) : ℤ) - 1) + k = -(n : ℤ) - 1 := by
          have : (2 * r + 1 : ℤ) * ((n / (2 * r + 1) : ℕ) : ℤ) + ((2 * r - k : ℕ) : ℤ) =
              (n : ℤ) := by exact_mod_cast hn_eq
          push_cast [Nat.cast_sub (by omega : k ≤ 2 * r)] at this ⊢; linarith
        rw [hlin, show (-(n : ℤ) - 1) * (-(n : ℤ) - 1 + 1) = (n : ℤ) * ((n : ℤ) + 1) by ring]
        exact htri
    · intro m _
      dsimp only
      split_ifs with hm0 hmod
      · have hdivk : ((2 * r + 1) * m.toNat + k) / (2 * r + 1) = m.toNat := by
          rw [Nat.mul_add_div (by omega : 0 < 2 * r + 1),
            Nat.div_eq_of_lt (by omega : k < 2 * r + 1), add_zero]
        rw [hdivk]; exact Int.toNat_of_nonneg hm0
      · exfalso; apply hmod
        rw [Nat.mul_comm (2 * r + 1) m.toNat]; exact Nat.mul_add_mod_of_lt (by omega)
      · exfalso
        have hmodrk : ((2 * r + 1) * (-m - 1).toNat + (2 * r - k)) % (2 * r + 1) = 2 * r - k := by
          rw [Nat.mul_comm (2 * r + 1) (-m - 1).toNat]; exact Nat.mul_add_mod_of_lt (by omega)
        omega
      · have hdivrk : ((2 * r + 1) * (-m - 1).toNat + (2 * r - k)) / (2 * r + 1) =
            (-m - 1).toNat := by
          rw [Nat.mul_add_div (by omega : 0 < 2 * r + 1),
            Nat.div_eq_of_lt (by omega : 2 * r - k < 2 * r + 1), add_zero]
        rw [hdivrk]; omega
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter] at hn
      dsimp only
      split_ifs with hmod hm0 hm0
      · simp only [Int.toNat_natCast]; have := Nat.div_add_mod n (2 * r + 1); omega
      · exact absurd (Nat.cast_nonneg _) hm0
      · have : (0 : ℤ) ≤ ((n / (2 * r + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
        omega
      · have hmod' : n % (2 * r + 1) = 2 * r - k := hn.1.2.resolve_left hmod
        have htoNat : (-(-((n / (2 * r + 1) : ℕ) : ℤ) - 1) - 1).toNat = n / (2 * r + 1) := by
          ring_nf; exact Int.toNat_natCast _
        rw [htoNat]; have := Nat.div_add_mod n (2 * r + 1); omega
  · symm
    have hempty : (Finset.filter (fun n ↦ n % (2 * r + 1) = k ∨ n % (2 * r + 1) = 2 * r - k)
        (Finset.range (N + 1))).filter (fun n ↦ n * (n + 1) / 2 = N) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn htri
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      rcases hn.2 with hmod | hmod
      · have hle_n : k ≤ n := by have := Nat.mod_le n (2 * r + 1); omega
        have : k * (k + 1) ≤ n * (n + 1) := Nat.mul_le_mul hle_n (by omega)
        have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
        have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
        omega
      · have hle_n : k ≤ n := by have := Nat.mod_le n (2 * r + 1); omega
        have : k * (k + 1) ≤ n * (n + 1) := Nat.mul_le_mul hle_n (by omega)
        have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
        have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
        omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]

private lemma ramanujanPsi_prime_dissection_term_mid (R : Type*) [CommRing R] {r : ℕ}
    (hr1 : 1 ≤ r) (N : ℕ) :
    coeff N ((X : R⟦X⟧) ^ (((2 * r + 1) ^ 2 - 1) / 8) *
      expand ((2 * r + 1) ^ 2) (by positivity) (ramanujanPsi R)) =
    (((Finset.filter (fun n ↦ n % (2 * r + 1) = r) (Finset.range (N + 1))).filter
      (fun n ↦ n * (n + 1) / 2 = N)).card : R) := by
  rw [coeff_X_pow_mul']
  split_ifs with hle
  · by_cases hd : (2 * r + 1) ^ 2 ∣ N - ((2 * r + 1) ^ 2 - 1) / 8
    · obtain ⟨q, hq⟩ := hd
      rw [hq, coeff_expand_mul, coeff_ramanujanPsi]
      dsimp only
      set m := (Nat.sqrt (8 * q + 1) - 1) / 2
      by_cases hm : m * (m + 1) / 2 = q
      · simp only [hm, ↓reduceIte]
        symm
        have htri_eq : ((2 * r + 1) * m + r) * ((2 * r + 1) * m + r + 1) / 2 = N := by
          have := ramanujanPsi_mid_exp r m; rw [hm] at this; omega
        have hleN : (2 * r + 1) * m + r ≤ N := by
          set w := (2 * r + 1) * m + r
          have hw := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self w))
          nlinarith
        have hset : (Finset.filter (fun n ↦ n % (2 * r + 1) = r) (Finset.range (N + 1))).filter
            (fun n ↦ n * (n + 1) / 2 = N) = {(2 * r + 1) * m + r} := by
          ext n
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
          refine ⟨fun ⟨⟨_, hmod⟩, htri⟩ ↦ ?_, fun hn ↦ ?_⟩
          · have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
            have h2 := Nat.mul_div_cancel'
              (even_iff_two_dvd.mp (Nat.even_mul_succ_self ((2 * r + 1) * m + r)))
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hstep : n + 1 ≤ (2 * r + 1) * m + r := by omega
              have hmul : (n + 1) * (n + 2) ≤
                  ((2 * r + 1) * m + r) * ((2 * r + 1) * m + r + 1) :=
                Nat.mul_le_mul hstep (by omega)
              nlinarith
            · have hstep : (2 * r + 1) * m + r + 1 ≤ n := by omega
              have hmul : ((2 * r + 1) * m + r + 1) * ((2 * r + 1) * m + r + 2) ≤
                  n * (n + 1) :=
                Nat.mul_le_mul hstep (by omega)
              nlinarith
          · subst hn
            have hmodr : ((2 * r + 1) * m + r) % (2 * r + 1) = r := by
              rw [Nat.mul_comm (2 * r + 1) m]; exact Nat.mul_add_mod_of_lt (by omega)
            exact ⟨⟨by omega, hmodr⟩, htri_eq⟩
        rw [hset, Finset.card_singleton, Nat.cast_one]
      · simp only [hm, ↓reduceIte]
        symm
        have hempty : (Finset.filter (fun n ↦ n % (2 * r + 1) = r)
            (Finset.range (N + 1))).filter (fun n ↦ n * (n + 1) / 2 = N) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro n hn htri
          simp only [Finset.mem_filter, Finset.mem_range] at hn
          set u := n / (2 * r + 1)
          have hu : n = (2 * r + 1) * u + r := by
            have hdm := Nat.div_add_mod n (2 * r + 1); dsimp only [u]; omega
          have hq_eq : u * (u + 1) / 2 = q := by
            have := ramanujanPsi_mid_exp r u; rw [← hu, htri] at this
            zify [hle] at hq; zify at this
            generalize ((u * (u + 1) / 2 : ℕ) : ℤ) = c at this
            nlinarith [pow_pos (show 0 < (2 * r + 1 : ℤ) by omega) 2]
          have hm_eq : m = u := by
            dsimp only [m]
            have hu2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self u))
            have he : 8 * (u * (u + 1) / 2) + 1 = (2 * u + 1) * (2 * u + 1) := by linarith
            rw [← hq_eq, he, Nat.sqrt_eq]; omega
          exact hm (hm_eq ▸ hq_eq)
        rw [hempty, Finset.card_empty, Nat.cast_zero]
    · rw [coeff_expand_of_not_dvd _ _ _ hd]
      symm
      have hempty : (Finset.filter (fun n ↦ n % (2 * r + 1) = r)
          (Finset.range (N + 1))).filter (fun n ↦ n * (n + 1) / 2 = N) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn htri
        simp only [Finset.mem_filter, Finset.mem_range] at hn
        set u := n / (2 * r + 1)
        have hu : n = (2 * r + 1) * u + r := by
          have hdm := Nat.div_add_mod n (2 * r + 1); dsimp only [u]; omega
        have := ramanujanPsi_mid_exp r u; rw [← hu, htri] at this
        generalize u * (u + 1) / 2 = c at this
        exact hd ⟨c, by omega⟩
      rw [hempty, Finset.card_empty, Nat.cast_zero]
  · symm
    have hempty : (Finset.filter (fun n ↦ n % (2 * r + 1) = r)
        (Finset.range (N + 1))).filter (fun n ↦ n * (n + 1) / 2 = N) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn htri
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      have hle_n : r ≤ n := by have := Nat.mod_le n (2 * r + 1); omega
      have hr := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self r))
      have h1 : 8 * (((2 * r + 1) ^ 2 - 1) / 8) = (2 * r + 1) ^ 2 - 1 := by
        have : (2 * r + 1) ^ 2 - 1 = 8 * (r * (r + 1) / 2) := by
          zify [show 1 ≤ (2 * r + 1) ^ 2 by nlinarith] at hr ⊢; linarith
        omega
      have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
      have hnn : r * (r + 1) ≤ n * (n + 1) := Nat.mul_le_mul hle_n (by omega)
      zify [show 1 ≤ (2 * r + 1) ^ 2 by nlinarith] at h1 h2 htri hnn hle
      nlinarith
    rw [hempty, Finset.card_empty, Nat.cast_zero]

private lemma coeff_ramanujanPsi_eq_card (R : Type*) [CommRing R] (N : ℕ) :
    coeff N (ramanujanPsi R) =
      (((Finset.range (N + 1)).filter fun n ↦ n * (n + 1) / 2 = N).card : R) := by
  rw [coeff_ramanujanPsi]; dsimp only
  set m := (Nat.sqrt (8 * N + 1) - 1) / 2
  by_cases hm : m * (m + 1) / 2 = N
  · simp only [hm, ↓reduceIte]
    have hmle : m ≤ N := by
      have hm2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
      nlinarith
    have hset : (Finset.range (N + 1)).filter (fun n ↦ n * (n + 1) / 2 = N) = {m} := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      refine ⟨fun ⟨_, htri⟩ ↦ ?_, fun hn ↦ ?_⟩
      · have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
        have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      · subst hn; exact ⟨by omega, hm⟩
    rw [hset, Finset.card_singleton, Nat.cast_one]
  · simp only [hm, ↓reduceIte]
    have hset : (Finset.range (N + 1)).filter (fun n ↦ n * (n + 1) / 2 = N) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro n _ htri
      have hm_eq : m = n := by
        dsimp only [m]
        have he : 8 * (n * (n + 1) / 2) + 1 = (2 * n + 1) * (2 * n + 1) := by
          have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n)); linarith
        rw [← htri, he, Nat.sqrt_eq]; omega
      exact hm (hm_eq ▸ htri)
    rw [hset, Finset.card_empty, Nat.cast_zero]

/-- **Lemma 2.3** (`\label{psidissectionlemma}`, `\eqref{psidissection}`, lines 165–169):
for any odd prime $p$,
$\psi(q) = \sum_{k=0}^{(p-3)/2} q^{k(k+1)/2} f\left(q^{\frac{p^2 + (2k+1)p}{2}},
q^{\frac{p^2 - (2k+1)p}{2}}\right) + q^{\frac{p^2 - 1}{8}} \psi(q^{p^2})$. -/
theorem ramanujanPsi_prime_dissection (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) :
    ramanujanPsi R =
      (∑ k ∈ Finset.range ((p - 1) / 2),
        (X : R⟦X⟧) ^ (k * (k + 1) / 2) *
          ramanujanF ((X : R⟦X⟧) ^ ((p ^ 2 + (2 * k + 1) * p) / 2))
            ((X : R⟦X⟧) ^ ((p ^ 2 - (2 * k + 1) * p) / 2))) +
        (X : R⟦X⟧) ^ ((p ^ 2 - 1) / 8) *
          expand (p ^ 2) (pow_ne_zero 2 hp.ne_zero) (ramanujanPsi R) := by
  obtain ⟨r, rfl⟩ := hp_odd
  have hr1 : 1 ≤ r := by have := hp.two_le; omega
  have hrange : (2 * r + 1 - 1) / 2 = r := by omega
  rw [hrange]
  ext N
  rw [map_add, map_sum, coeff_ramanujanPsi_eq_card R N,
    Finset.sum_congr rfl (fun k hk ↦
      ramanujanPsi_prime_dissection_term_k R (Finset.mem_range.mp hk) N),
    ramanujanPsi_prime_dissection_term_mid R hr1 N,
    ← Nat.cast_sum, ← Nat.cast_add, ← Finset.card_biUnion, ← Finset.card_union_of_disjoint]
  · congr 2
    ext n
    rw [Finset.mem_union, Finset.mem_biUnion]
    simp only [Finset.mem_range, Finset.mem_filter]
    refine ⟨fun ⟨hn, htri⟩ ↦ ?_, ?_⟩
    · have hmod := Nat.mod_lt n (show 0 < 2 * r + 1 by omega)
      by_cases hlt : n % (2 * r + 1) < r
      · exact Or.inl ⟨n % (2 * r + 1), hlt, ⟨hn, Or.inl rfl⟩, htri⟩
      · by_cases heq : n % (2 * r + 1) = r
        · exact Or.inr ⟨⟨hn, heq⟩, htri⟩
        · exact Or.inl ⟨2 * r - n % (2 * r + 1), by omega, ⟨hn, Or.inr (by omega)⟩, htri⟩
    · rintro (⟨k, _, ⟨hn, _⟩, htri⟩ | ⟨⟨hn, _⟩, htri⟩) <;> exact ⟨hn, htri⟩
  · rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_biUnion] at hn1
    simp only [Finset.mem_range, Finset.mem_filter] at hn1 hn2
    obtain ⟨k, hk, ⟨_, hmod⟩, _⟩ := hn1
    omega
  · intro k₁ hk₁ k₂ hk₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter] at hk₁ hk₂ hn1 hn2
    omega

end Lemma2_3

/-! ### Lemma 2.4: Cui--Gu Prime $p$-Dissection of $f_1$ for $p \ge 5$ -/

section Lemma2_4

private lemma coeff_pentagonalSeries_eq_sum {R : Type*} [CommRing R] {B : ℤ} {N : ℕ}
    (hB : (N : ℤ) ≤ B) :
    coeff N (pentagonalSeries R) =
      ∑ n ∈ (Finset.Icc (-B - 1) B).filter (fun n : ℤ ↦ (pentagonal (-n) : ℤ) = (N : ℤ)),
        (n.negOnePow : R) := by
  by_cases hr : ∃ k : ℤ, pentagonal k = N
  · obtain ⟨k, rfl⟩ := hr
    rw [coeff_pentagonalSeries_pentagonal]
    have hset : (Finset.Icc (-B - 1) B).filter
        (fun n : ℤ ↦ (pentagonal (-n) : ℤ) = (pentagonal k : ℤ)) = {-k} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, Nat.cast_inj]
      refine ⟨fun ⟨_, h⟩ ↦ neg_eq_iff_eq_neg.mp (pentagonal_injective h), fun hn ↦ ?_⟩
      subst hn
      rw [neg_neg]
      have hp := two_mul_natCast_pentagonal_neg (-k)
      rw [neg_neg] at hp
      have hsq : (-k) ^ 2 ≤ 2 * (pentagonal k : ℤ) := by nlinarith
      rcases eq_or_ne (pentagonal k) 0 with h0 | hpos
      · rw [h0] at hsq hB
        have : -k = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg (-k)))
        omega
      · have h1 : (1 : ℤ) ≤ (pentagonal k : ℤ) := by omega
        exact ⟨⟨by nlinarith, by nlinarith⟩, rfl⟩
    rw [hset, Finset.sum_singleton, Int.negOnePow_neg]
  · rw [coeff_pentagonalSeries_eq_zero R hr]
    symm
    rw [Finset.sum_eq_zero]
    intro n hn
    simp only [Finset.mem_filter, Nat.cast_inj] at hn
    exact absurd ⟨-n, hn.2⟩ hr

/-- The special index $(\pm p - 1) / 6 \in \mathbb{Z}$ from Lemma 2.4 (line 180):
$(p - 1) / 6$ if $p \equiv 1 \pmod 6$, and $(-p - 1) / 6$ if $p \equiv -1 \pmod 6$. -/
def pmPrimeShift (p : ℕ) : ℤ :=
  if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6

lemma pmPrimeShift_def (p : ℕ) :
    pmPrimeShift p = if p % 6 = 1 then ((p : ℤ) - 1) / 6 else (-(p : ℤ) - 1) / 6 :=
  rfl

lemma six_mul_pmPrimeShift_add_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    6 * pmPrimeShift p + 1 = if p % 6 = 1 then (p : ℤ) else -(p : ℤ) := by
  have hmod : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : ¬ (2 ∣ p) := fun h ↦ by have := hp.eq_two_or_odd.resolve_left (by omega); omega
    have h3 : ¬ (3 ∣ p) := fun h ↦ by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega
    omega
  dsimp only [pmPrimeShift]
  split_ifs with h1 <;> omega

lemma pentagonal_neg_pmPrimeShift {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    pentagonal (-pmPrimeShift p) = (p ^ 2 - 1) / 24 := by
  have h6 := six_mul_pmPrimeShift_add_one hp hp5
  have h24 : (24 : ℤ) * (pentagonal (-pmPrimeShift p) : ℤ) + 1 =
      (6 * pmPrimeShift p + 1) ^ 2 := by
    have := two_mul_natCast_pentagonal_neg (pmPrimeShift p)
    linarith
  have hsq : (6 * pmPrimeShift p + 1) ^ 2 = (p : ℤ) ^ 2 := by
    split_ifs at h6 <;> rw [h6]; ring
  rw [hsq] at h24
  have hnat : 24 * pentagonal (-pmPrimeShift p) = p ^ 2 - 1 := by
    zify [show 1 ≤ p ^ 2 by nlinarith]; linarith
  rw [← hnat, Nat.mul_div_cancel_left _ (by decide)]

private lemma int_mem_Icc_of_sq_le {m : ℤ} {N : ℕ} (hsq : m ^ 2 ≤ 2 * (N : ℤ)) :
    m ∈ Finset.Icc (-(N : ℤ) - 1) N := by
  rw [Finset.mem_Icc]
  rcases eq_or_ne N 0 with rfl | hN
  · have hm0 : m = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg m))
    rw [hm0]; simp
  · have hN1 : (1 : ℤ) ≤ N := by omega
    constructor <;> nlinarith

private lemma pentagonal_quad_identity (r : ℕ) (k m : ℤ) :
    (((3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 + (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ)) / 2) *
      (m * (m + 1) / 2) +
     ((3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 - (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ)) / 2) *
      (m * (m - 1) / 2)) + (pentagonal (-k) : ℤ) =
    (pentagonal (-(((2 * r + 1 : ℕ) : ℤ) * m + k)) : ℤ) := by
  have h1 : (2 : ℤ) * ((3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 +
      (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ)) / 2) =
      3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 + (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ) :=
    Int.mul_ediv_cancel' ⟨((2 * r + 1 : ℕ) : ℤ) * (3 * r + 3 * k + 2), by push_cast; ring⟩
  have h2 : (2 : ℤ) * ((3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 -
      (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ)) / 2) =
      3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 - (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ) :=
    Int.mul_ediv_cancel' ⟨((2 * r + 1 : ℕ) : ℤ) * (3 * r - 3 * k + 1), by push_cast; ring⟩
  have h3 := int_two_mul_tri m
  have h4 := int_two_mul_tri_pred m
  have h5 := two_mul_natCast_pentagonal_neg k
  have h6 := two_mul_natCast_pentagonal_neg (((2 * r + 1 : ℕ) : ℤ) * m + k)
  push_cast at h1 h2 h5 h6 ⊢
  suffices h4x :
      4 * (((3 * (2 * (r : ℤ) + 1) ^ 2 + (6 * k + 1) * (2 * (r : ℤ) + 1)) / 2) *
            (m * (m + 1) / 2) +
           ((3 * (2 * (r : ℤ) + 1) ^ 2 - (6 * k + 1) * (2 * (r : ℤ) + 1)) / 2) *
            (m * (m - 1) / 2) + (pentagonal (-k) : ℤ)) =
      4 * (pentagonal (-((2 * (r : ℤ) + 1) * m + k)) : ℤ) by omega
  calc
    4 * (((3 * (2 * (r : ℤ) + 1) ^ 2 + (6 * k + 1) * (2 * (r : ℤ) + 1)) / 2) *
          (m * (m + 1) / 2) +
         ((3 * (2 * (r : ℤ) + 1) ^ 2 - (6 * k + 1) * (2 * (r : ℤ) + 1)) / 2) *
          (m * (m - 1) / 2) + (pentagonal (-k) : ℤ))
      = (2 * ((3 * (2 * (r : ℤ) + 1) ^ 2 + (6 * k + 1) * (2 * (r : ℤ) + 1)) / 2)) *
          (2 * (m * (m + 1) / 2)) +
        (2 * ((3 * (2 * (r : ℤ) + 1) ^ 2 - (6 * k + 1) * (2 * (r : ℤ) + 1)) / 2)) *
          (2 * (m * (m - 1) / 2)) +
        2 * (2 * (pentagonal (-k) : ℤ)) := by ring
    _ = (3 * (2 * (r : ℤ) + 1) ^ 2 + (6 * k + 1) * (2 * (r : ℤ) + 1)) * (m * (m + 1)) +
        (3 * (2 * (r : ℤ) + 1) ^ 2 - (6 * k + 1) * (2 * (r : ℤ) + 1)) * (m * (m - 1)) +
        2 * (k * (3 * k + 1)) := by rw [h1, h2, h3, h4, h5]
    _ = 2 * (((2 * (r : ℤ) + 1) * m + k) * (3 * ((2 * (r : ℤ) + 1) * m + k) + 1)) := by ring
    _ = 4 * (pentagonal (-((2 * (r : ℤ) + 1) * m + k)) : ℤ) := by rw [← h6]; ring

private lemma pentagonal_mid_exp {r : ℕ} (hp : (2 * r + 1).Prime) (hp5 : 5 ≤ 2 * r + 1) (m : ℤ) :
    let σ : ℤ := if (2 * r + 1) % 6 = 1 then 1 else -1
    ((((2 * r + 1) ^ 2 - 1) / 24 : ℕ) : ℤ) +
      ((2 * r + 1 : ℕ) : ℤ) ^ 2 * (pentagonal (-m) : ℤ) =
    (pentagonal (-(((2 * r + 1 : ℕ) : ℤ) * (σ * m) + pmPrimeShift (2 * r + 1))) : ℤ) := by
  intro σ
  have h6 := six_mul_pmPrimeShift_add_one hp hp5
  have hp_shift := pentagonal_neg_pmPrimeShift hp hp5
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have h6σ : 6 * pmPrimeShift (2 * r + 1) + 1 = σ * ((2 * r + 1 : ℕ) : ℤ) := by
    dsimp only [σ]; split_ifs at h6 ⊢ <;> (rw [h6]; ring)
  have h1 := two_mul_natCast_pentagonal_neg m
  have h2 := two_mul_natCast_pentagonal_neg
    (((2 * r + 1 : ℕ) : ℤ) * (σ * m) + pmPrimeShift (2 * r + 1))
  have h3 := two_mul_natCast_pentagonal_neg (pmPrimeShift (2 * r + 1))
  rw [hp_shift] at h3
  set s := pmPrimeShift (2 * r + 1)
  set pZ : ℤ := ((2 * r + 1 : ℕ) : ℤ)
  have hσσ : σ * σ = 1 := by simpa [sq] using hσ_sq
  suffices h24x :
      24 * (((((2 * r + 1) ^ 2 - 1) / 24 : ℕ) : ℤ) + pZ ^ 2 * (pentagonal (-m) : ℤ)) =
      24 * (pentagonal (-(pZ * (σ * m) + s)) : ℤ) by omega
  calc
    24 * (((((2 * r + 1) ^ 2 - 1) / 24 : ℕ) : ℤ) + pZ ^ 2 * (pentagonal (-m) : ℤ))
      = 12 * (2 * ((((2 * r + 1) ^ 2 - 1) / 24 : ℕ) : ℤ)) +
        12 * pZ ^ 2 * (2 * (pentagonal (-m) : ℤ)) := by ring
    _ = 12 * (s * (3 * s + 1)) + 12 * pZ ^ 2 * (m * (3 * m + 1)) := by rw [h3, h1]
    _ = 12 * (s * (3 * s + 1) + pZ ^ 2 * (3 * m ^ 2 + m) * (σ * σ)) := by rw [hσσ]; ring
    _ = 12 * (s * (3 * s + 1) + 3 * pZ ^ 2 * σ ^ 2 * m ^ 2 +
        pZ * σ * (σ * pZ) * m) := by ring
    _ = 12 * (s * (3 * s + 1) + 3 * pZ ^ 2 * σ ^ 2 * m ^ 2 +
        pZ * σ * (6 * s + 1) * m) := by rw [← h6σ]
    _ = 12 * ((pZ * (σ * m) + s) * (3 * (pZ * (σ * m) + s) + 1)) := by ring
    _ = 24 * (pentagonal (-(pZ * (σ * m) + s)) : ℤ) := by rw [← h2]; ring

private lemma pentagonalSeries_prime_dissection_term_k (R : Type*) [CommRing R] {r : ℕ}
    (hr2 : 2 ≤ r) (N : ℕ) {k : ℤ} (hk_mem : k ∈ Finset.Icc (-(r : ℤ)) (r : ℤ)) :
    coeff N (k.negOnePow • ((X : R⟦X⟧) ^ (pentagonal (-k)) *
      ramanujanF
        (-(X : R⟦X⟧) ^ (((3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 +
          (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ)) / 2).toNat))
        (-(X : R⟦X⟧) ^ (((3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 -
          (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ)) / 2).toNat)))) =
    ∑ n ∈ (Finset.Icc (-(N : ℤ) - 1) N).filter
        (fun n : ℤ ↦
          n - ((2 * r + 1 : ℕ) : ℤ) * ((n + (r : ℤ)) / ((2 * r + 1 : ℕ) : ℤ)) = k ∧
            (pentagonal (-n) : ℤ) = (N : ℤ)),
      (n.negOnePow : R) := by
  have hexp_pos :
      0 < (3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 + (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ)) / 2 ∧
      0 < (3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 - (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ)) / 2 := by
    rw [Finset.mem_Icc] at hk_mem; push_cast
    have h1 : 2 ≤ 3 * (2 * (r : ℤ) + 1) ^ 2 + (6 * k + 1) * (2 * (r : ℤ) + 1) := by nlinarith
    have h2 : 2 ≤ 3 * (2 * (r : ℤ) + 1) ^ 2 - (6 * k + 1) * (2 * (r : ℤ) + 1) := by nlinarith
    exact ⟨by omega, by omega⟩
  rw [Units.smul_def, map_zsmul, coeff_X_pow_mul']
  split_ifs with hle
  · rw [ramanujanF_def, coeff_mk, map_sum]
    set a := ((3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 + (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ)) / 2).toNat
    set b := ((3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 - (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ)) / 2).toNat
    have ha_eq : (a : ℤ) =
        (3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 + (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ)) / 2 :=
      Int.toNat_of_nonneg hexp_pos.1.le
    have hb_eq : (b : ℤ) =
        (3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 - (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ)) / 2 :=
      Int.toNat_of_nonneg hexp_pos.2.le
    have hjterm : ∀ m : ℤ,
        (k.negOnePow : ℤ) • coeff (N - pentagonal (-k))
          (jacobiTerm (-(X : R⟦X⟧) ^ a) (-(X : R⟦X⟧) ^ b) m) =
        if (pentagonal (-(((2 * r + 1 : ℕ) : ℤ) * m + k)) : ℤ) = (N : ℤ) then
          ((((2 * r + 1 : ℕ) : ℤ) * m + k).negOnePow : R) else 0 := by
      intro m
      have hmap := congrArg (PowerSeries.map (Int.castRingHom R))
        (jacobiTerm_X_pow_neg_one a b m)
      rw [map_jacobiTerm, map_neg, map_pow, map_X, map_neg, map_pow, map_X,
        Units.smul_def, map_zsmul, map_pow, map_X] at hmap
      rw [hmap, map_zsmul, coeff_X_pow, zsmul_eq_mul, zsmul_eq_mul]
      have hq := pentagonal_quad_identity r k m
      rw [← ha_eq, ← hb_eq] at hq
      have h1_iff : N - pentagonal (-k) =
          ((a : ℤ) * (m * (m + 1) / 2) + (b : ℤ) * (m * (m - 1) / 2)).toNat ↔
          (pentagonal (-(((2 * r + 1 : ℕ) : ℤ) * m + k)) : ℤ) = (N : ℤ) := by
        have hnonneg : 0 ≤ (a : ℤ) * (m * (m + 1) / 2) + (b : ℤ) * (m * (m - 1) / 2) := by
          have := int_tri_nonneg m; have := int_tri_pred_nonneg m; positivity
        constructor
        · intro h1'
          zify [hle] at h1'
          rw [Int.toNat_of_nonneg hnonneg] at h1'
          linarith
        · intro h2'
          have h1z : ((N - pentagonal (-k) : ℕ) : ℤ) =
              (((a : ℤ) * (m * (m + 1) / 2) + (b : ℤ) * (m * (m - 1) / 2)).toNat : ℤ) := by
            zify [hle]
            rw [Int.toNat_of_nonneg hnonneg]
            linarith
          exact_mod_cast h1z
      split_ifs with h1' h2' h2'
      · have hsign : (k.negOnePow : R) * (m.negOnePow : R) =
            ((((2 * r + 1 : ℕ) : ℤ) * m + k).negOnePow : R) := by
          rw [← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
          congr 2
          rw [Int.negOnePow_eq_iff]
          exact ⟨-(r : ℤ) * m, by push_cast; ring⟩
        rw [mul_one, hsign]
      · exact absurd (h1_iff.mp h1') h2'
      · exact absurd (h1_iff.mpr h2') h1'
      · simp only [mul_zero]
    rw [Finset.smul_sum]
    simp_rw [hjterm, ← Finset.sum_filter]
    refine Finset.sum_bij (fun (m : ℤ) _ ↦ ((2 * r + 1 : ℕ) : ℤ) * m + k) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      set n := ((2 * r + 1 : ℕ) : ℤ) * m + k
      have hdiv : (n + (r : ℤ)) / ((2 * r + 1 : ℕ) : ℤ) = m := by
        have hnr : n + (r : ℤ) = ((2 * r + 1 : ℕ) : ℤ) * m + (k + (r : ℤ)) := by
          dsimp only [n]; ring
        rw [hnr, Int.add_ediv_of_dvd_left (dvd_mul_right _ _),
          Int.mul_ediv_cancel_left _ (by positivity)]
        have hk0 : (k + (r : ℤ)) / ((2 * r + 1 : ℕ) : ℤ) = 0 := by
          rcases Finset.mem_Icc.mp hk_mem with ⟨hlo, hhi⟩
          exact Int.ediv_eq_zero_of_lt (by linarith) (by push_cast; linarith)
        omega
      have hrem : n - ((2 * r + 1 : ℕ) : ℤ) * ((n + (r : ℤ)) / ((2 * r + 1 : ℕ) : ℤ)) = k := by
        rw [hdiv]; dsimp only [n]; ring
      have hpent := two_mul_natCast_pentagonal_neg n
      have hsq : n ^ 2 ≤ 2 * (N : ℤ) := by nlinarith
      exact ⟨Finset.mem_Icc.mp (int_mem_Icc_of_sq_le hsq), ⟨hrem, hm.2⟩⟩
    · intro m₁ _ m₂ _ h
      exact mul_left_cancel₀ (by positivity : ((2 * r + 1 : ℕ) : ℤ) ≠ 0) (by linarith)
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      set m := (n + (r : ℤ)) / ((2 * r + 1 : ℕ) : ℤ)
      have hn_eq : ((2 * r + 1 : ℕ) : ℤ) * m + k = n := by
        have := hn.2.1; dsimp only [m]; linarith
      have hm_bounds : -((N - pentagonal (-k) : ℕ) : ℤ) ≤ m ∧
          m ≤ ((N - pentagonal (-k) : ℕ) : ℤ) := by
        have hm_sq : m ^ 2 ≤ ((N - pentagonal (-k) : ℕ) : ℤ) := by
          have hq := pentagonal_quad_identity r k m
          rw [hn_eq, hn.2.2] at hq
          have ht1 := int_two_mul_tri m
          have ht2 := int_two_mul_tri_pred m
          have hmul1 : 1 * (m * (m + 1) / 2) ≤
              ((3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 + (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ)) / 2) *
                (m * (m + 1) / 2) :=
            mul_le_mul_of_nonneg_right (by have := hexp_pos.1; omega) (int_tri_nonneg m)
          have hmul2 : 1 * (m * (m - 1) / 2) ≤
              ((3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 - (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ)) / 2) *
                (m * (m - 1) / 2) :=
            mul_le_mul_of_nonneg_right (by have := hexp_pos.2; omega) (int_tri_pred_nonneg m)
          zify [hle]; linarith
        exact ⟨by nlinarith, by nlinarith⟩
      refine ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hm_bounds,
        by rw [hn_eq]; exact hn.2.2⟩, hn_eq⟩
    · intro _ _; rfl
  · simp only [smul_zero]
    symm
    apply Finset.sum_eq_zero
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    set m := (n + (r : ℤ)) / ((2 * r + 1 : ℕ) : ℤ)
    have hn_eq : ((2 * r + 1 : ℕ) : ℤ) * m + k = n := by
      have := hn.2.1; dsimp only [m]; linarith
    have hq := pentagonal_quad_identity r k m
    have hnonneg : 0 ≤ (((3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 +
        (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ)) / 2) * (m * (m + 1) / 2) +
        ((3 * ((2 * r + 1 : ℕ) : ℤ) ^ 2 - (6 * k + 1) * ((2 * r + 1 : ℕ) : ℤ)) / 2) *
        (m * (m - 1) / 2)) := by
      have := hexp_pos.1; have := hexp_pos.2
      have := int_tri_nonneg m; have := int_tri_pred_nonneg m; positivity
    rw [hn_eq] at hq
    omega

private lemma pentagonalSeries_prime_dissection_term_mid (R : Type*) [CommRing R] {r : ℕ}
    (hp : (2 * r + 1).Prime) (hp5 : 5 ≤ 2 * r + 1) (N : ℕ) :
    coeff N ((pmPrimeShift (2 * r + 1)).negOnePow •
      ((X : R⟦X⟧) ^ (((2 * r + 1) ^ 2 - 1) / 24) *
        eulerProd R ((2 * r + 1) ^ 2) (pow_ne_zero 2 hp.ne_zero))) =
    ∑ n ∈ (Finset.Icc (-(N : ℤ) - 1) N).filter
        (fun n : ℤ ↦
          n - ((2 * r + 1 : ℕ) : ℤ) * ((n + (r : ℤ)) / ((2 * r + 1 : ℕ) : ℤ)) =
            pmPrimeShift (2 * r + 1) ∧ (pentagonal (-n) : ℤ) = (N : ℤ)),
      (n.negOnePow : R) := by
  have h6 := six_mul_pmPrimeShift_add_one hp hp5
  have hpm_mem : pmPrimeShift (2 * r + 1) ∈ Finset.Icc (-(r : ℤ)) (r : ℤ) := by
    rw [Finset.mem_Icc]
    split_ifs at h6 <;> push_cast at h6 <;> constructor <;> omega
  set σ : ℤ := if (2 * r + 1) % 6 = 1 then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by dsimp only [σ]; split_ifs <;> norm_num
  have hexp_m : ∀ m : ℤ,
      ((((2 * r + 1) ^ 2 - 1) / 24 : ℕ) : ℤ) +
        ((2 * r + 1 : ℕ) : ℤ) ^ 2 * (pentagonal (-m) : ℤ) =
      (pentagonal (-(((2 * r + 1 : ℕ) : ℤ) * (σ * m) + pmPrimeShift (2 * r + 1))) : ℤ) :=
    pentagonal_mid_exp hp hp5
  rw [Units.smul_def, map_zsmul, coeff_X_pow_mul']
  split_ifs with hle
  · by_cases hd : (2 * r + 1) ^ 2 ∣ N - ((2 * r + 1) ^ 2 - 1) / 24
    · obtain ⟨q, hq⟩ := hd
      have hq_le : (q : ℤ) ≤ N := by
        have hsq1 : 1 ≤ (2 * r + 1) ^ 2 := by nlinarith
        have hsub : N - ((2 * r + 1) ^ 2 - 1) / 24 ≤ N := Nat.sub_le _ _
        have : q ≤ N := by nlinarith
        exact_mod_cast this
      rw [hq, eulerProd_def, coeff_expand_mul,
        coeff_pentagonalSeries_eq_sum hq_le, Finset.smul_sum]
      refine Finset.sum_bij
        (fun (m : ℤ) _ ↦ ((2 * r + 1 : ℕ) : ℤ) * (σ * m) + pmPrimeShift (2 * r + 1))
        ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        have heqN :
            (pentagonal (-(((2 * r + 1 : ℕ) : ℤ) * (σ * m) + pmPrimeShift (2 * r + 1))) : ℤ) =
              (N : ℤ) := by
          have := hexp_m m; rw [hm.2] at this
          zify [hle] at hq
          push_cast at this hq ⊢
          omega
        set n := ((2 * r + 1 : ℕ) : ℤ) * (σ * m) + pmPrimeShift (2 * r + 1)
        have hdiv : (n + (r : ℤ)) / ((2 * r + 1 : ℕ) : ℤ) = σ * m := by
          have hnr : n + (r : ℤ) =
              ((2 * r + 1 : ℕ) : ℤ) * (σ * m) + (pmPrimeShift (2 * r + 1) + (r : ℤ)) := by
            dsimp only [n]; ring
          rw [hnr, Int.add_ediv_of_dvd_left (dvd_mul_right _ _),
            Int.mul_ediv_cancel_left _ (by positivity)]
          have hk0 : (pmPrimeShift (2 * r + 1) + (r : ℤ)) / ((2 * r + 1 : ℕ) : ℤ) = 0 := by
            rcases Finset.mem_Icc.mp hpm_mem with ⟨hlo, hhi⟩
            exact Int.ediv_eq_zero_of_lt (by linarith) (by push_cast; linarith)
          omega
        have hrem : n - ((2 * r + 1 : ℕ) : ℤ) * ((n + (r : ℤ)) / ((2 * r + 1 : ℕ) : ℤ)) =
            pmPrimeShift (2 * r + 1) := by
          rw [hdiv]; dsimp only [n]; ring
        have hpent := two_mul_natCast_pentagonal_neg n
        have hsq : n ^ 2 ≤ 2 * (N : ℤ) := by nlinarith
        exact ⟨Finset.mem_Icc.mp (int_mem_Icc_of_sq_le hsq), ⟨hrem, heqN⟩⟩
      · intro m₁ _ m₂ _ h
        have hmul : σ * m₁ = σ * m₂ :=
          mul_left_cancel₀ (by positivity : ((2 * r + 1 : ℕ) : ℤ) ≠ 0) (by linarith)
        calc
          m₁ = σ ^ 2 * m₁ := by rw [hσ_sq, one_mul]
          _ = σ * (σ * m₁) := by ring
          _ = σ * (σ * m₂) := by rw [hmul]
          _ = σ ^ 2 * m₂ := by ring
          _ = m₂ := by rw [hσ_sq, one_mul]
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        set u := (n + (r : ℤ)) / ((2 * r + 1 : ℕ) : ℤ)
        set m := σ * u
        have hu_eq : ((2 * r + 1 : ℕ) : ℤ) * u + pmPrimeShift (2 * r + 1) = n := by
          have := hn.2.1; dsimp only [u]; linarith
        have hm_eq : ((2 * r + 1 : ℕ) : ℤ) * (σ * m) + pmPrimeShift (2 * r + 1) = n := by
          have hσm : σ * m = u := by dsimp only [m]; rw [← mul_assoc, ← sq, hσ_sq, one_mul]
          rw [hσm]; exact hu_eq
        have hq_m : (pentagonal (-m) : ℤ) = (q : ℤ) := by
          have := hexp_m m; rw [hm_eq, hn.2.2] at this
          have hqZ : (N : ℤ) - (((2 * r + 1) ^ 2 - 1) / 24 : ℕ) =
              ((2 * r + 1 : ℕ) : ℤ) ^ 2 * (q : ℤ) := by
            zify [hle] at hq; exact hq
          have hP : 0 < ((2 * r + 1 : ℕ) : ℤ) ^ 2 := by positivity
          generalize ((2 * r + 1 : ℕ) : ℤ) ^ 2 = P at this hqZ hP
          nlinarith
        have hpent_m := two_mul_natCast_pentagonal_neg m
        have hsqN : m ^ 2 ≤ 2 * (N : ℤ) := by nlinarith
        exact ⟨m, Finset.mem_filter.mpr ⟨int_mem_Icc_of_sq_le hsqN, hq_m⟩, hm_eq⟩
      · intro m _
        rw [zsmul_eq_mul, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
        congr 2
        rw [Int.negOnePow_eq_iff]
        dsimp only [σ]
        split_ifs
        · exact ⟨-(r : ℤ) * m, by push_cast; ring⟩
        · exact ⟨((r : ℤ) + 1) * m, by push_cast; ring⟩
    · rw [eulerProd_def, coeff_expand_of_not_dvd _ _ _ hd, smul_zero]
      symm
      apply Finset.sum_eq_zero
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      set u := (n + (r : ℤ)) / ((2 * r + 1 : ℕ) : ℤ)
      set m := σ * u
      have hu_eq : ((2 * r + 1 : ℕ) : ℤ) * u + pmPrimeShift (2 * r + 1) = n := by
        have := hn.2.1; dsimp only [u]; linarith
      have hm_eq : ((2 * r + 1 : ℕ) : ℤ) * (σ * m) + pmPrimeShift (2 * r + 1) = n := by
        have hσm : σ * m = u := by dsimp only [m]; rw [← mul_assoc, ← sq, hσ_sq, one_mul]
        rw [hσm]; exact hu_eq
      have heq := hexp_m m; rw [hm_eq, hn.2.2] at heq
      have heq_nat : ((2 * r + 1) ^ 2 - 1) / 24 + (2 * r + 1) ^ 2 * pentagonal (-m) = N := by
        exact_mod_cast heq
      exact absurd ⟨pentagonal (-m), by omega⟩ hd
  · simp only [smul_zero]
    symm
    apply Finset.sum_eq_zero
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    set u := (n + (r : ℤ)) / ((2 * r + 1 : ℕ) : ℤ)
    set m := σ * u
    have hu_eq : ((2 * r + 1 : ℕ) : ℤ) * u + pmPrimeShift (2 * r + 1) = n := by
      have := hn.2.1; dsimp only [u]; linarith
    have hm_eq : ((2 * r + 1 : ℕ) : ℤ) * (σ * m) + pmPrimeShift (2 * r + 1) = n := by
      have hσm : σ * m = u := by dsimp only [m]; rw [← mul_assoc, ← sq, hσ_sq, one_mul]
      rw [hσm]; exact hu_eq
    have heq := hexp_m m; rw [hm_eq, hn.2.2] at heq
    have hnonneg : 0 ≤ ((2 * r + 1 : ℕ) : ℤ) ^ 2 * (pentagonal (-m) : ℤ) := by positivity
    omega

/-- **Lemma 2.4** (`\label{fdissectionlemma}`, `\eqref{fdissection}`, lines 173–185):
for any prime $p \ge 5$,
$f_1 = \sum_{\substack{k = (1-p)/2 \\ k \ne (\pm p - 1)/6}}^{(p-1)/2} (-1)^k q^{k(3k+1)/2}
f\left(-q^{\frac{3p^2 + (6k+1)p}{2}}, -q^{\frac{3p^2 - (6k+1)p}{2}}\right) +
(-1)^{\frac{\pm p - 1}{6}} q^{\frac{p^2 - 1}{24}} f_{p^2}$. -/
theorem pentagonalSeries_prime_dissection (R : Type*) [CommRing R] {p : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) :
    eulerProd R 1 (NeZero.ne 1) =
      (∑ k ∈ (Finset.Icc ((1 - (p : ℤ)) / 2) (((p : ℤ) - 1) / 2)).erase (pmPrimeShift p),
        k.negOnePow • ((X : R⟦X⟧) ^ (pentagonal (-k)) *
          ramanujanF
            (-(X : R⟦X⟧) ^ ((((3 * (p : ℤ) ^ 2 + (6 * k + 1) * (p : ℤ)) / 2).toNat)))
            (-(X : R⟦X⟧) ^ ((((3 * (p : ℤ) ^ 2 - (6 * k + 1) * (p : ℤ)) / 2).toNat))))) +
        (pmPrimeShift p).negOnePow • ((X : R⟦X⟧) ^ ((p ^ 2 - 1) / 24) *
          eulerProd R (p ^ 2) (pow_ne_zero 2 hp.ne_zero)) := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨r, rfl⟩ := hp_odd
  have hr2 : 2 ≤ r := by omega
  have hIcc_lo : (1 - ((2 * r + 1 : ℕ) : ℤ)) / 2 = -(r : ℤ) := by omega
  have hIcc_hi : (((2 * r + 1 : ℕ) : ℤ) - 1) / 2 = (r : ℤ) := by omega
  rw [hIcc_lo, hIcc_hi]
  ext N
  rw [map_add, map_sum, eulerProd_one, coeff_pentagonalSeries_eq_sum (by omega : (N : ℤ) ≤ N)]
  rw [Finset.sum_congr rfl
      (fun k hk ↦ pentagonalSeries_prime_dissection_term_k R hr2 N (Finset.mem_of_mem_erase hk)),
    pentagonalSeries_prime_dissection_term_mid R hp hp5 N,
    ← Finset.sum_biUnion, ← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext n
    rw [Finset.mem_union, Finset.mem_biUnion]
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_filter]
    refine ⟨fun ⟨hn1, hn2⟩ ↦ ?_, ?_⟩
    · set pZ : ℤ := ((2 * r + 1 : ℕ) : ℤ)
      set k := n - pZ * ((n + (r : ℤ)) / pZ)
      have hk_range : -(r : ℤ) ≤ k ∧ k ≤ (r : ℤ) := by
        have hmod_nonneg : 0 ≤ (n + (r : ℤ)) % pZ := Int.emod_nonneg _ (by positivity)
        have hmod_lt : (n + (r : ℤ)) % pZ < pZ := Int.emod_lt_of_pos _ (by positivity)
        have hdiv_mod : pZ * ((n + (r : ℤ)) / pZ) + (n + (r : ℤ)) % pZ = n + (r : ℤ) :=
          Int.mul_ediv_add_emod _ _
        have hpZ : pZ = 2 * (r : ℤ) + 1 := by dsimp only [pZ]; push_cast; ring
        omega
      by_cases hkp : k = pmPrimeShift (2 * r + 1)
      · exact Or.inr ⟨hn1, hkp, hn2⟩
      · exact Or.inl ⟨k, ⟨hkp, hk_range⟩, hn1, rfl, hn2⟩
    · rintro (⟨k, _, hn1, _, hn2⟩ | ⟨hn1, _, hn2⟩) <;> exact ⟨hn1, hn2⟩
  · rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_biUnion] at hn1
    simp only [Finset.mem_erase, Finset.mem_filter] at hn1 hn2
    obtain ⟨k, ⟨hne, _⟩, _, h1, _⟩ := hn1
    exact hne (h1.symm.trans hn2.2.1)
  · intro k₁ hk₁ k₂ hk₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_filter] at hn1 hn2
    exact hne (hn1.2.1.symm.trans hn2.2.1)

end Lemma2_4

/-! ### Lemma 2.5: Prime-Power Congruence $f_{pm}^{p^{k-1}} \equiv f_m^{p^k} \pmod{p^k}$ -/

section Lemma2_5

/-- **Lemma 2.5** (`\label{lemacon}`, `\eqref{binomiallemma}`, lines 189–193):
for every prime $p$ and all $k, m \ge 1$,
$f_{pm}^{p^{k-1}} \equiv f_m^{p^k} \pmod{p^k}$ coefficientwise in
$\mathbb{Z}\llbracket X\rrbracket$. -/
theorem eulerProd_prime_pow_modEq {p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hm : 1 ≤ m) (n : ℕ) :
    coeff n (eulerProd ℤ (p * m) (mul_ne_zero hp.ne_zero (Nat.ne_of_gt hm)) ^ (p ^ (k - 1))) ≡
      coeff n (eulerProd ℤ m (Nat.ne_of_gt hm) ^ (p ^ k)) [ZMOD ↑(p ^ k)] := by
  simpa only [eulerProd_def, mul_one] using
    (coeff_expand_pentagonalSeries_pow_prime_pow_modEq hp hk (Nat.ne_of_gt hm) 1 n).symm

/-- `ZMod (p ^ k)` equality form of Lemma 2.5:
$f_{pm}^{p^{k-1}} = f_m^{p^k}$ in $(\mathbb{Z}/p^k\mathbb{Z})\llbracket X\rrbracket$. -/
theorem eulerProd_prime_pow_zmod {p k m : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    eulerProd (ZMod (p ^ k)) (p * m) (mul_ne_zero hp.ne_zero (Nat.ne_of_gt hm)) ^ (p ^ (k - 1)) =
      eulerProd (ZMod (p ^ k)) m (Nat.ne_of_gt hm) ^ (p ^ k) := by
  simpa only [eulerProd_def, mul_one] using
    (expand_pentagonalSeries_pow_prime_pow_zmod hp hk (Nat.ne_of_gt hm) 1).symm

end Lemma2_5

end Papers.arxiv_2506_07704
