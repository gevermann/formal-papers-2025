module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samer Seraj, "Diophantine Analysis of a
   Digital Anomaly", arXiv:2512.06056 (v1), https://arxiv.org/abs/2512.06056v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.PythagoreanTriples
public import Papers.arxiv_2512_06056.Defs

/-!
# Parametrizing Digital Anomalies via Pythagorean Triples

This module formalizes Section 2 of Seraj (`arXiv:2512.06056v1`), reducing the defining equation
of a digital anomaly to the Pythagorean triple $(x + 2 B^k y, 2 B^{2k}, x + 2 B^{2k})$,
developing a parity-agnostic parametrization for Pythagorean triples with even second component,
and establishing the unique $(t, m, n)$ parametrization of all digital anomalies together with the
exponent bounds $B^k < mn/(m-n)^2 \le B^{k+1}$.

## Main declarations

- `Papers.arxiv_2512_06056.eq_iff_pythagoreanTriple`: equivalence between
  $x / y = y + x / B^k$ and `PythagoreanTriple (x + 2 * B ^ k * y) (2 * B ^ (2 * k))
  (x + 2 * B ^ (2 * k))`.
- `Papers.arxiv_2512_06056.classic_pythagorean_param`: unique Euclid parametrization of
  primitive positive Pythagorean triples $(a, b, c)$ with $b$ even.
- `Papers.arxiv_2512_06056.scaled_pythagorean_param_lt_padicValNat`: unique scaled Euclid
  parametrization when $\nu_2(a) < \nu_2(b)$.
- `Papers.arxiv_2512_06056.flipped_pythagorean_param`: unique odd-parameter Euclid
  parametrization when $\nu_2(a) > \nu_2(b) \ge 1$.
- `Papers.arxiv_2512_06056.even_second_pythagorean_param`: unified unique parametrization of
  positive Pythagorean triples $(a, b, c)$ with $b$ even.
- `Papers.arxiv_2512_06056.IsAnomalyParam`,
  `Papers.arxiv_2512_06056.IsDigitalAnomaly.existsUnique_param`,
  `Papers.arxiv_2512_06056.isDigitalAnomaly_of_param`: unique $(t, m, n)$ parametrization of
  all digital anomalies $(x, y, B, k)$.
- `Papers.arxiv_2512_06056.base_pow_bounds_of_param`,
  `Papers.arxiv_2512_06056.k_eq_ceil_logb_sub_one`: double inequality
  $B^k < mn/(m-n)^2 \le B^{k+1}$ and ceiling formula for $k$.

## Source correspondence

- `2.5.tex`:
  `eq_iff_pythagoreanTriple`.
- `2.5.tex`: `classic_pythagorean_param`,
  `scaled_pythagorean_param_lt_padicValNat`.
- `2.5.tex`:
  `flipped_pythagorean_param`.
- `2.5.tex`:
  `even_second_pythagorean_param`.
- `2.5.tex`: `IsAnomalyParam`,
  `IsDigitalAnomaly.existsUnique_param`, `isDigitalAnomaly_of_param`.
- `2.5.tex`: `base_pow_bounds_of_param`,
  `k_eq_ceil_logb_sub_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06056

/-! ### Pythagorean Equivalence -/

/-- Equivalence between `x / y = y + x / B ^ k` and the Pythagorean triple
`(x + 2 * B ^ k * y, 2 * B ^ (2 * k), x + 2 * B ^ (2 * k))` for positive `y` and `B`. -/
theorem eq_iff_pythagoreanTriple {x y B k : ℕ} (hy : 0 < y) (hB : 0 < B) :
    (x : ℝ) / (y : ℝ) = (y : ℝ) + (x : ℝ) / ((B : ℝ) ^ k) ↔
      PythagoreanTriple ((x : ℤ) + 2 * (B : ℤ) ^ k * (y : ℤ))
        (2 * (B : ℤ) ^ (2 * k)) ((x : ℤ) + 2 * (B : ℤ) ^ (2 * k)) := by
  have hyR : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy.ne'
  have hBR : ((B : ℝ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hB.ne')
  have hBkZ : (B : ℤ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hB.ne')
  have hpow2 : (B : ℤ) ^ (2 * k) = ((B : ℤ) ^ k) ^ 2 := by
    rw [mul_comm 2 k, pow_mul]
  have hreal_iff :
      (x : ℝ) / (y : ℝ) = (y : ℝ) + (x : ℝ) / ((B : ℝ) ^ k) ↔
        (x : ℤ) * (B : ℤ) ^ k = (y : ℤ) ^ 2 * (B : ℤ) ^ k + (x : ℤ) * (y : ℤ) := by
    constructor
    · intro heq
      have h1 : (x : ℝ) * (B : ℝ) ^ k = (y : ℝ) ^ 2 * (B : ℝ) ^ k + (x : ℝ) * (y : ℝ) := by
        have hmul := congrArg (fun z : ℝ ↦ z * (y : ℝ) * ((B : ℝ) ^ k)) heq
        calc (x : ℝ) * (B : ℝ) ^ k
          _ = ((x : ℝ) / (y : ℝ)) * (y : ℝ) * ((B : ℝ) ^ k) := by
              rw [div_mul_cancel₀ _ hyR]
          _ = ((y : ℝ) + (x : ℝ) / ((B : ℝ) ^ k)) * (y : ℝ) * ((B : ℝ) ^ k) := hmul
          _ = (y : ℝ) ^ 2 * (B : ℝ) ^ k +
                (((x : ℝ) / ((B : ℝ) ^ k)) * ((B : ℝ) ^ k)) * (y : ℝ) := by ring
          _ = (y : ℝ) ^ 2 * (B : ℝ) ^ k + (x : ℝ) * (y : ℝ) := by
              rw [div_mul_cancel₀ _ hBR]
      exact Int.cast_injective (α := ℝ) (by exact_mod_cast h1)
    · intro hint
      have hreal : (x : ℝ) * (B : ℝ) ^ k = (y : ℝ) ^ 2 * (B : ℝ) ^ k + (x : ℝ) * (y : ℝ) := by
        exact_mod_cast hint
      have h1 : ((y : ℝ) + (x : ℝ) / ((B : ℝ) ^ k)) * (y : ℝ) * ((B : ℝ) ^ k) =
          (x : ℝ) * (B : ℝ) ^ k := by
        calc ((y : ℝ) + (x : ℝ) / ((B : ℝ) ^ k)) * (y : ℝ) * ((B : ℝ) ^ k)
          _ = (y : ℝ) ^ 2 * (B : ℝ) ^ k +
                (((x : ℝ) / ((B : ℝ) ^ k)) * ((B : ℝ) ^ k)) * (y : ℝ) := by ring
          _ = (y : ℝ) ^ 2 * (B : ℝ) ^ k + (x : ℝ) * (y : ℝ) := by rw [div_mul_cancel₀ _ hBR]
          _ = (x : ℝ) * (B : ℝ) ^ k := hreal.symm
      have h2 : ((x : ℝ) / (y : ℝ)) * (y : ℝ) * ((B : ℝ) ^ k) =
          ((y : ℝ) + (x : ℝ) / ((B : ℝ) ^ k)) * (y : ℝ) * ((B : ℝ) ^ k) := by
        rw [div_mul_cancel₀ _ hyR, h1]
      exact mul_right_cancel₀ hyR (mul_right_cancel₀ hBR h2)
  rw [hreal_iff]
  unfold PythagoreanTriple
  rw [hpow2]
  constructor
  · intro h
    have h1 : (x : ℤ) * (y : ℤ) + (B : ℤ) ^ k * (y : ℤ) ^ 2 - (B : ℤ) ^ k * (x : ℤ) = 0 := by
      linarith
    calc ((x : ℤ) + 2 * (B : ℤ) ^ k * (y : ℤ)) * ((x : ℤ) + 2 * (B : ℤ) ^ k * (y : ℤ)) +
          (2 * ((B : ℤ) ^ k) ^ 2) * (2 * ((B : ℤ) ^ k) ^ 2)
      _ = ((x : ℤ) + 2 * ((B : ℤ) ^ k) ^ 2) * ((x : ℤ) + 2 * ((B : ℤ) ^ k) ^ 2) +
            4 * (B : ℤ) ^ k *
              ((x : ℤ) * (y : ℤ) + (B : ℤ) ^ k * (y : ℤ) ^ 2 - (B : ℤ) ^ k * (x : ℤ)) := by
          ring
      _ = ((x : ℤ) + 2 * ((B : ℤ) ^ k) ^ 2) * ((x : ℤ) + 2 * ((B : ℤ) ^ k) ^ 2) := by
          rw [h1, mul_zero, add_zero]
  · intro hpt
    have hzero :
        4 * (B : ℤ) ^ k *
          ((x : ℤ) * (y : ℤ) + (B : ℤ) ^ k * (y : ℤ) ^ 2 - (B : ℤ) ^ k * (x : ℤ)) = 0 := by
      linarith [show ((x : ℤ) + 2 * (B : ℤ) ^ k * (y : ℤ)) *
            ((x : ℤ) + 2 * (B : ℤ) ^ k * (y : ℤ)) +
          (2 * ((B : ℤ) ^ k) ^ 2) * (2 * ((B : ℤ) ^ k) ^ 2) =
        ((x : ℤ) + 2 * ((B : ℤ) ^ k) ^ 2) * ((x : ℤ) + 2 * ((B : ℤ) ^ k) ^ 2) +
          4 * (B : ℤ) ^ k *
            ((x : ℤ) * (y : ℤ) + (B : ℤ) ^ k * (y : ℤ) ^ 2 - (B : ℤ) ^ k * (x : ℤ)) by ring]
    have h4Bk : (4 : ℤ) * (B : ℤ) ^ k ≠ 0 := mul_ne_zero (by norm_num) hBkZ
    have hlin := (mul_eq_zero.mp hzero).resolve_left h4Bk
    linarith

/-! ### Pythagorean Triple Parametrizations -/

section PythagoreanHelpers

private lemma euclid_triple_uniqueness {ℓ₁ m₁ n₁ ℓ₂ m₂ n₂ : ℕ}
    (hℓ₁ : 0 < ℓ₁) (hm₁ : 0 < m₁) (hmn₁ : n₁ < m₁) (hcop₁ : Nat.Coprime m₁ n₁)
    (hℓ₂ : 0 < ℓ₂) (hm₂ : 0 < m₂) (hmn₂ : n₂ < m₂) (hcop₂ : Nat.Coprime m₂ n₂)
    (ha : ℓ₁ * (m₁ ^ 2 - n₁ ^ 2) = ℓ₂ * (m₂ ^ 2 - n₂ ^ 2))
    (hc : ℓ₁ * (m₁ ^ 2 + n₁ ^ 2) = ℓ₂ * (m₂ ^ 2 + n₂ ^ 2)) :
    ℓ₁ = ℓ₂ ∧ m₁ = m₂ ∧ n₁ = n₂ := by
  have hsq₁ : n₁ ^ 2 ≤ m₁ ^ 2 := Nat.pow_le_pow_left hmn₁.le 2
  have hsq₂ : n₂ ^ 2 ≤ m₂ ^ 2 := Nat.pow_le_pow_left hmn₂.le 2
  have haZ : (ℓ₁ : ℤ) * ((m₁ : ℤ) ^ 2 - (n₁ : ℤ) ^ 2) =
      (ℓ₂ : ℤ) * ((m₂ : ℤ) ^ 2 - (n₂ : ℤ) ^ 2) := by
    have := congrArg (fun z : ℕ ↦ (z : ℤ)) ha
    simpa [Nat.cast_sub hsq₁, Nat.cast_sub hsq₂] using this
  have hcZ : (ℓ₁ : ℤ) * ((m₁ : ℤ) ^ 2 + (n₁ : ℤ) ^ 2) =
      (ℓ₂ : ℤ) * ((m₂ : ℤ) ^ 2 + (n₂ : ℤ) ^ 2) := by
    exact_mod_cast hc
  have hmZ : (ℓ₁ : ℤ) * (m₁ : ℤ) ^ 2 = (ℓ₂ : ℤ) * (m₂ : ℤ) ^ 2 := by linarith
  have hnZ : (ℓ₁ : ℤ) * (n₁ : ℤ) ^ 2 = (ℓ₂ : ℤ) * (n₂ : ℤ) ^ 2 := by linarith
  have hcrossZ : (m₁ : ℤ) ^ 2 * (n₂ : ℤ) ^ 2 = (m₂ : ℤ) ^ 2 * (n₁ : ℤ) ^ 2 := by
    have hℓ12 : (ℓ₁ : ℤ) * (ℓ₂ : ℤ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hℓ₁.ne') (Nat.cast_ne_zero.mpr hℓ₂.ne')
    calc (m₁ : ℤ) ^ 2 * (n₂ : ℤ) ^ 2
      _ = ((m₁ : ℤ) ^ 2 * (n₂ : ℤ) ^ 2 * ((ℓ₁ : ℤ) * (ℓ₂ : ℤ))) / ((ℓ₁ : ℤ) * (ℓ₂ : ℤ)) :=
          (mul_div_cancel_right₀ _ hℓ12).symm
      _ = ((ℓ₁ : ℤ) * (m₁ : ℤ) ^ 2) * ((ℓ₂ : ℤ) * (n₂ : ℤ) ^ 2) / ((ℓ₁ : ℤ) * (ℓ₂ : ℤ)) := by
          congr 1; ring
      _ = ((ℓ₂ : ℤ) * (m₂ : ℤ) ^ 2) * ((ℓ₁ : ℤ) * (n₁ : ℤ) ^ 2) / ((ℓ₁ : ℤ) * (ℓ₂ : ℤ)) := by
          conv_lhs => rw [hmZ, ← hnZ]
      _ = (m₂ : ℤ) ^ 2 * (n₁ : ℤ) ^ 2 * ((ℓ₁ : ℤ) * (ℓ₂ : ℤ)) / ((ℓ₁ : ℤ) * (ℓ₂ : ℤ)) := by
          congr 1; ring
      _ = (m₂ : ℤ) ^ 2 * (n₁ : ℤ) ^ 2 := mul_div_cancel_right₀ _ hℓ12
  have hcross : (m₁ * n₂) ^ 2 = (m₂ * n₁) ^ 2 := by
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [mul_pow, mul_pow]
    exact hcrossZ
  have hmn_eq : m₁ * n₂ = m₂ * n₁ := Nat.pow_left_injective (by norm_num : 2 ≠ 0) hcross
  have hm_eq : m₁ = m₂ := by
    apply Nat.dvd_antisymm
    · exact hcop₁.dvd_of_dvd_mul_right ⟨n₂, by linarith⟩
    · exact hcop₂.dvd_of_dvd_mul_right ⟨n₁, by linarith⟩
  have hn_eq : n₁ = n₂ := by
    subst hm_eq
    exact (Nat.eq_of_mul_eq_mul_left hm₁ hmn_eq).symm
  subst hm_eq hn_eq
  have hm2_pos : 0 < (m₁ : ℤ) ^ 2 := by positivity
  have hℓ_eqZ : (ℓ₁ : ℤ) = (ℓ₂ : ℤ) := mul_right_cancel₀ hm2_pos.ne' hmZ
  exact ⟨Int.ofNat.inj hℓ_eqZ, rfl, rfl⟩

private lemma euclid_triple_of_params {ℓ m n : ℕ} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (hmn : n < m) :
    0 < ℓ * (m ^ 2 - n ^ 2) ∧ 0 < ℓ * (2 * m * n) ∧ 0 < ℓ * (m ^ 2 + n ^ 2) ∧
      PythagoreanTriple ((ℓ * (m ^ 2 - n ^ 2) : ℕ) : ℤ) ((ℓ * (2 * m * n) : ℕ) : ℤ)
        ((ℓ * (m ^ 2 + n ^ 2) : ℕ) : ℤ) := by
  have hsq : n ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hmn (by norm_num)
  refine ⟨Nat.mul_pos hℓ (Nat.sub_pos_of_lt hsq),
    Nat.mul_pos hℓ (Nat.mul_pos (Nat.mul_pos (by norm_num) hm) hn),
    Nat.mul_pos hℓ (by positivity), ?_⟩
  unfold PythagoreanTriple
  push_cast [Nat.cast_sub hsq.le]
  ring

private lemma coprime_euclid_of_opposite_parity {m n : ℕ} (hmn : n < m) (hcop : Nat.Coprime m n)
    (hpar : (Even m ∧ Odd n) ∨ (Odd m ∧ Even n)) :
    Nat.Coprime (m ^ 2 - n ^ 2) (2 * m * n) := by
  have hsq : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hmn.le 2
  have hodd_sub : Odd (m ^ 2 - n ^ 2) := by
    rcases hpar with ⟨hm, hn⟩ | ⟨hm, hn⟩
    · have hm2 : Even (m ^ 2) := by rw [sq]; exact hm.mul_right m
      have hn2 : Odd (n ^ 2) := Odd.pow hn
      rcases Nat.even_or_odd (m ^ 2 - n ^ 2) with he | ho
      · exfalso
        have := he.add_odd hn2
        rw [Nat.sub_add_cancel hsq] at this
        exact (Nat.not_odd_iff_even.mpr hm2) this
      · exact ho
    · have hm2 : Odd (m ^ 2) := Odd.pow hm
      have hn2 : Even (n ^ 2) := by rw [sq]; exact hn.mul_right n
      rcases Nat.even_or_odd (m ^ 2 - n ^ 2) with he | ho
      · exfalso
        have := he.add hn2
        rw [Nat.sub_add_cancel hsq] at this
        exact (Nat.not_odd_iff_even.mpr this) hm2
      · exact ho
  have hcop2 : Nat.Coprime (m ^ 2 - n ^ 2) 2 := by
    rw [Nat.coprime_two_right]
    exact hodd_sub
  have hcop_m : Nat.Coprime (m ^ 2 - n ^ 2) m := by
    rw [Nat.coprime_comm]
    have hcop_m_n2 : Nat.Coprime m (n ^ 2) := hcop.pow_right 2
    rw [Nat.coprime_iff_gcd_eq_one] at hcop_m_n2 ⊢
    by_contra hne
    obtain ⟨p, hp, hpm, hpsub⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
    have hpm2 : p ∣ m ^ 2 := dvd_pow hpm (by norm_num)
    have hpn2 : p ∣ n ^ 2 := by
      rw [← Nat.sub_sub_self hsq]
      exact Nat.dvd_sub hpm2 hpsub
    exact hp.not_dvd_one (hcop_m_n2 ▸ Nat.dvd_gcd hpm hpn2)
  have hcop_n : Nat.Coprime (m ^ 2 - n ^ 2) n := by
    rw [Nat.coprime_comm]
    have hcop_n_m2 : Nat.Coprime n (m ^ 2) := hcop.symm.pow_right 2
    rw [Nat.coprime_iff_gcd_eq_one] at hcop_n_m2 ⊢
    by_contra hne
    obtain ⟨p, hp, hpn, hpsub⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
    have hpn2 : p ∣ n ^ 2 := dvd_pow hpn (by norm_num)
    have hpm2 : p ∣ m ^ 2 := by
      have := dvd_add hpsub hpn2
      rwa [Nat.sub_add_cancel hsq] at this
    exact hp.not_dvd_one (hcop_n_m2 ▸ Nat.dvd_gcd hpn hpm2)
  rw [mul_assoc]
  exact hcop2.mul_right (hcop_m.mul_right hcop_n)

end PythagoreanHelpers

/-- **Lemma 2.3 (Classic Pythagorean parametrization)**: if `(a, b, c)` is a primitive positive
Pythagorean triple with `b` even, there exist unique positive integers `(m, n)` with `n < m`,
`Nat.Coprime m n`, and opposite parities such that `(a, b, c) = (m ^ 2 - n ^ 2, 2 * m * n,
m ^ 2 + n ^ 2)`. Conversely, any such `(m, n)` produces a primitive positive Pythagorean triple
with `b` even. -/
theorem classic_pythagorean_param {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hpt : PythagoreanTriple (a : ℤ) (b : ℤ) (c : ℤ))
    (hprim : Nat.Coprime a b) (heven : Even b) :
    ∃! p : ℕ × ℕ,
      0 < p.1 ∧ 0 < p.2 ∧ p.2 < p.1 ∧ Nat.Coprime p.1 p.2 ∧
        ((Even p.1 ∧ Odd p.2) ∨ (Odd p.1 ∧ Even p.2)) ∧
        a = p.1 ^ 2 - p.2 ^ 2 ∧ b = 2 * p.1 * p.2 ∧ c = p.1 ^ 2 + p.2 ^ 2 := by
  have hodd_a : Odd a := by
    rcases Nat.even_or_odd a with hea | hoa
    · exfalso
      exact Nat.not_coprime_of_dvd_of_dvd (by norm_num) (even_iff_two_dvd.mp hea)
        (even_iff_two_dvd.mp heven) hprim
    · exact hoa
  have ha_mod : (a : ℤ) % 2 = 1 := by
    rcases hodd_a with ⟨k, rfl⟩
    omega
  have hcopZ : Int.gcd (a : ℤ) (b : ℤ) = 1 := by
    simpa [Int.gcd] using hprim
  obtain ⟨mZ, nZ, haZ, hbZ, hcZ, hcopmnZ, hparZ, hm0⟩ :=
    PythagoreanTriple.coprime_classification' hpt hcopZ ha_mod (by exact_mod_cast hc)
  have hmZ_pos : 0 < mZ := by
    by_contra hle
    have : mZ = 0 := by omega
    subst this
    simp at hbZ
    omega
  have hnZ_pos : 0 < nZ := by
    by_contra hle
    have hb_le : 2 * mZ * nZ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
    omega
  let m : ℕ := mZ.toNat
  let n : ℕ := nZ.toNat
  have hm_cast : (m : ℤ) = mZ := Int.toNat_of_nonneg hmZ_pos.le
  have hn_cast : (n : ℤ) = nZ := Int.toNat_of_nonneg hnZ_pos.le
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := by omega
  have hmn : n < m := by
    have : (n : ℤ) ^ 2 < (m : ℤ) ^ 2 := by
      rw [hm_cast, hn_cast]
      linarith [show (0 : ℤ) < (a : ℤ) by exact_mod_cast ha]
    nlinarith
  have hsq : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hmn.le 2
  have ha_eq : a = m ^ 2 - n ^ 2 := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_sub hsq]
    push_cast
    rw [hm_cast, hn_cast, haZ]
  have hb_eq : b = 2 * m * n := by
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [hm_cast, hn_cast, hbZ]
  have hc_eq : c = m ^ 2 + n ^ 2 := by
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [hm_cast, hn_cast, hcZ]
  have hcop_mn : Nat.Coprime m n := by
    have : Int.gcd (m : ℤ) (n : ℤ) = 1 := by rwa [hm_cast, hn_cast]
    simpa [Int.gcd] using this
  have hpar_mn : (Even m ∧ Odd n) ∨ (Odd m ∧ Even n) := by
    rw [← hm_cast, ← hn_cast] at hparZ
    rcases hparZ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨even_iff_two_dvd.mpr (by omega), ?_⟩
      exact Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd]; omega)
    · right
      refine ⟨Nat.not_even_iff_odd.mp (by rw [even_iff_two_dvd]; omega), ?_⟩
      exact even_iff_two_dvd.mpr (by omega)
  refine ⟨(m, n), ⟨hm_pos, hn_pos, hmn, hcop_mn, hpar_mn, ha_eq, hb_eq, hc_eq⟩, ?_⟩
  rintro ⟨m₁, n₁⟩ ⟨hm₁, -, hmn₁, hcop₁, -, ha₁, -, hc₁⟩
  have huniq := euclid_triple_uniqueness one_pos hm_pos hmn hcop_mn
    one_pos hm₁ hmn₁ hcop₁
    (by simpa [one_mul] using ha_eq.symm.trans ha₁)
    (by simpa [one_mul] using hc_eq.symm.trans hc₁)
  exact Prod.ext huniq.2.1.symm huniq.2.2.symm

/-- Converse of Lemma 2.3: coprime positive integers `m > n` of opposite parities yield a
primitive positive Pythagorean triple `(m ^ 2 - n ^ 2, 2 * m * n, m ^ 2 + n ^ 2)` with even
second entry. -/
theorem classic_pythagorean_converse {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : n < m)
    (hcop : Nat.Coprime m n) (hpar : (Even m ∧ Odd n) ∨ (Odd m ∧ Even n)) :
    0 < m ^ 2 - n ^ 2 ∧ 0 < 2 * m * n ∧ 0 < m ^ 2 + n ^ 2 ∧
      PythagoreanTriple ((m ^ 2 - n ^ 2 : ℕ) : ℤ) ((2 * m * n : ℕ) : ℤ)
        ((m ^ 2 + n ^ 2 : ℕ) : ℤ) ∧
      Nat.Coprime (m ^ 2 - n ^ 2) (2 * m * n) ∧ Even (2 * m * n) := by
  have h := euclid_triple_of_params one_pos hm hn hmn
  simp only [one_mul] at h
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, coprime_euclid_of_opposite_parity hmn hcop hpar, ?_⟩
  exact ⟨m * n, by ring⟩

/-- **Scaled Pythagorean parametrization for `ν₂(a) < ν₂(b)`**: every positive Pythagorean triple
`(a, b, c)` with `padicValNat 2 a < padicValNat 2 b` has a unique representation
`(a, b, c) = (ℓ * (m ^ 2 - n ^ 2), ℓ * (2 * m * n), ℓ * (m ^ 2 + n ^ 2))` with positive
`(ℓ, m, n)`, `n < m`, `Nat.Coprime m n`, and opposite parities. -/
theorem scaled_pythagorean_param_lt_padicValNat {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hpt : PythagoreanTriple (a : ℤ) (b : ℤ) (c : ℤ))
    (hval : padicValNat 2 a < padicValNat 2 b) :
    ∃! p : ℕ × ℕ × ℕ,
      0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1 ∧ Nat.Coprime p.2.1 p.2.2 ∧
        ((Even p.2.1 ∧ Odd p.2.2) ∨ (Odd p.2.1 ∧ Even p.2.2)) ∧
        a = p.1 * (p.2.1 ^ 2 - p.2.2 ^ 2) ∧
        b = p.1 * (2 * p.2.1 * p.2.2) ∧
        c = p.1 * (p.2.1 ^ 2 + p.2.2 ^ 2) := by
  let g : ℕ := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b ha
  obtain ⟨a₀, ha₀_eq⟩ := Nat.gcd_dvd_left a b
  obtain ⟨b₀, hb₀_eq⟩ := Nat.gcd_dvd_right a b
  have hg_dvd_c : g ∣ c := by
    have hZ : (Int.gcd (a : ℤ) (b : ℤ) : ℤ) ∣ (c : ℤ) := hpt.gcd_dvd
    have hgZ : (g : ℤ) ∣ (c : ℤ) := by simpa [g, Int.gcd] using hZ
    exact Int.natCast_dvd_natCast.mp hgZ
  obtain ⟨c₀, hc₀_eq⟩ := hg_dvd_c
  have ha₀_pos : 0 < a₀ := Nat.pos_of_mul_pos_left (ha₀_eq ▸ ha)
  have hb₀_pos : 0 < b₀ := Nat.pos_of_mul_pos_left (hb₀_eq ▸ hb)
  have hc₀_pos : 0 < c₀ := Nat.pos_of_mul_pos_left (hc₀_eq ▸ hc)
  have hcop₀ : Nat.Coprime a₀ b₀ := Nat.coprime_iff_gcd_eq_one.mpr (by
    have h1 : Nat.gcd (g * a₀) (g * b₀) = g * Nat.gcd a₀ b₀ := Nat.gcd_mul_left g a₀ b₀
    rw [← ha₀_eq, ← hb₀_eq] at h1
    exact Nat.eq_of_mul_eq_mul_left hg_pos (h1.symm.trans (mul_one g).symm))
  have hpt₀ : PythagoreanTriple (a₀ : ℤ) (b₀ : ℤ) (c₀ : ℤ) := by
    have hpt_g : PythagoreanTriple ((g * a₀ : ℕ) : ℤ) ((g * b₀ : ℕ) : ℤ) ((g * c₀ : ℕ) : ℤ) := by
      rwa [← ha₀_eq, ← hb₀_eq, ← hc₀_eq]
    push_cast at hpt_g
    exact (PythagoreanTriple.mul_iff (g : ℤ) (Nat.cast_ne_zero.mpr hg_pos.ne')).mp hpt_g
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval₀ : padicValNat 2 a₀ < padicValNat 2 b₀ := by
    have hva : padicValNat 2 a = padicValNat 2 g + padicValNat 2 a₀ := by
      simp only [Nat.padicValNat_def]
      rw [ha₀_eq, Nat.multiplicity_mul hg_pos.ne' ha₀_pos.ne']
    have hvb : padicValNat 2 b = padicValNat 2 g + padicValNat 2 b₀ := by
      simp only [Nat.padicValNat_def]
      rw [hb₀_eq, Nat.multiplicity_mul hg_pos.ne' hb₀_pos.ne']
    omega
  have heven_b₀ : Even b₀ := by
    have hb_ne0 : padicValNat 2 b₀ ≠ 0 := by omega
    have hpow_dvd : 2 ^ padicValNat 2 b₀ ∣ b₀ := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd 2 b₀
    have hdvd2 : 2 ^ 1 ∣ b₀ := (Nat.pow_dvd_pow 2 (by omega)).trans hpow_dvd
    exact even_iff_two_dvd.mpr (by simpa using hdvd2)
  obtain ⟨⟨m, n⟩, ⟨hm, hn, hmn, hcop_mn, hpar, ha₀_p, hb₀_p, hc₀_p⟩, _⟩ :=
    classic_pythagorean_param ha₀_pos hb₀_pos hc₀_pos hpt₀ hcop₀ heven_b₀
  refine ⟨(g, m, n), ⟨hg_pos, hm, hn, hmn, hcop_mn, hpar,
    by rw [ha₀_eq, ha₀_p], by rw [hb₀_eq, hb₀_p], by rw [hc₀_eq, hc₀_p]⟩, ?_⟩
  rintro ⟨ℓ₁, m₁, n₁⟩ ⟨hℓ₁, hm₁, -, hmn₁, hcop₁, -, ha₁, -, hc₁⟩
  have huniq := euclid_triple_uniqueness hg_pos hm hmn hcop_mn hℓ₁ hm₁ hmn₁ hcop₁
    ((by rw [ha₀_eq, ha₀_p] : a = g * (m ^ 2 - n ^ 2)).symm.trans ha₁)
    ((by rw [hc₀_eq, hc₀_p] : c = g * (m ^ 2 + n ^ 2)).symm.trans hc₁)
  exact Prod.ext huniq.1.symm (Prod.ext huniq.2.1.symm huniq.2.2.symm)

/-- **Lemma 2.5 (Flipped Pythagorean parametrization for `ν₂(a) > ν₂(b) ≥ 1`)**: if `(a, b, c)` is
a positive Pythagorean triple with `1 ≤ padicValNat 2 b` and `padicValNat 2 b < padicValNat 2 a`,
there exist unique positive integers `(ℓ, m, n)` with `n < m`, `Odd m`, `Odd n`, and
`Nat.Coprime m n` such that `(a, b, c) = (ℓ * (m ^ 2 - n ^ 2), ℓ * (2 * m * n),
ℓ * (m ^ 2 + n ^ 2))`. Conversely, any such `(ℓ, m, n)` yields a positive Pythagorean triple with
`1 ≤ padicValNat 2 b < padicValNat 2 a`. -/
theorem flipped_pythagorean_param {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hpt : PythagoreanTriple (a : ℤ) (b : ℤ) (c : ℤ))
    (hb1 : 1 ≤ padicValNat 2 b) (hba : padicValNat 2 b < padicValNat 2 a) :
    ∃! p : ℕ × ℕ × ℕ,
      0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1 ∧ Odd p.2.1 ∧ Odd p.2.2 ∧
        Nat.Coprime p.2.1 p.2.2 ∧
        a = p.1 * (p.2.1 ^ 2 - p.2.2 ^ 2) ∧
        b = p.1 * (2 * p.2.1 * p.2.2) ∧
        c = p.1 * (p.2.1 ^ 2 + p.2.2 ^ 2) := by
  obtain ⟨⟨ℓ₀, m₀, n₀⟩, ⟨hℓ₀, hm₀, hn₀, hmn₀, hcop₀, hpar₀, hb_eq, ha_eq, hc_eq⟩, _⟩ :=
    scaled_pythagorean_param_lt_padicValNat hb ha hc (pythagoreanTriple_comm.mp hpt) hba
  dsimp only at hℓ₀ hm₀ hn₀ hmn₀ hcop₀ hpar₀ hb_eq ha_eq hc_eq
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2b : 2 ∣ b := by
    have hpow_dvd : 2 ^ padicValNat 2 b ∣ b := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd 2 b
    have : 2 ^ 1 ∣ b := (Nat.pow_dvd_pow 2 hb1).trans hpow_dvd
    simpa using this
  have hodd_diff : Odd (m₀ ^ 2 - n₀ ^ 2) := by
    have hcop_diff := coprime_euclid_of_opposite_parity hmn₀ hcop₀ hpar₀
    rw [mul_assoc] at hcop_diff
    exact Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp hcop_diff).1
  have h2ℓ₀ : 2 ∣ ℓ₀ := by
    rw [hb_eq] at h2b
    rcases Nat.prime_two.dvd_mul.mp h2b with h1 | h2
    · exact h1
    · exfalso
      have heven_diff : Even (m₀ ^ 2 - n₀ ^ 2) := even_iff_two_dvd.mpr h2
      exact (Nat.not_odd_iff_even.mpr heven_diff) hodd_diff
  obtain ⟨ℓ, rfl⟩ := h2ℓ₀
  have hℓ : 0 < ℓ := Nat.pos_of_mul_pos_left hℓ₀
  let m : ℕ := m₀ + n₀
  let n : ℕ := m₀ - n₀
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  have hmn : n < m := by omega
  have hodd_m : Odd m := by
    rcases hpar₀ with ⟨he, ho⟩ | ⟨ho, he⟩
    · exact he.add_odd ho
    · exact ho.add_even he
  have hodd_n : Odd n := by
    have : Even (2 * n₀) := ⟨n₀, by ring⟩
    have hm_eq : m = n + 2 * n₀ := by omega
    rcases Nat.even_or_odd n with hen | hon
    · exfalso
      have := hen.add this
      rw [← hm_eq] at this
      exact (Nat.not_odd_iff_even.mpr this) hodd_m
    · exact hon
  have hcop_mn : Nat.Coprime m n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpm, hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
    have hp2 : p ≠ 2 := by
      rintro rfl
      have : Even m := even_iff_two_dvd.mpr hpm
      exact (Nat.not_odd_iff_even.mpr this) hodd_m
    have hp_2m₀ : p ∣ 2 * m₀ := by
      have : 2 * m₀ = m + n := by omega
      rw [this]
      exact dvd_add hpm hpn
    have hp_m₀ : p ∣ m₀ := (hp.dvd_mul.mp hp_2m₀).resolve_left (by
      intro h2p
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2p))
    have hp_n₀ : p ∣ n₀ := by
      have : n₀ = m - m₀ := by omega
      rw [this]
      exact Nat.dvd_sub hpm hp_m₀
    exact hp.not_dvd_one (hcop₀ ▸ Nat.dvd_gcd hp_m₀ hp_n₀)
  have hsq₀ : n₀ ^ 2 ≤ m₀ ^ 2 := Nat.pow_le_pow_left hmn₀.le 2
  have hsq : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hmn.le 2
  have ha_new : a = ℓ * (m ^ 2 - n ^ 2) := by
    apply Nat.cast_injective (R := ℤ)
    rw [ha_eq]
    push_cast [Nat.cast_sub hsq]
    dsimp only [m, n]
    rw [Nat.cast_sub hmn₀.le]
    push_cast
    ring
  have hb_new : b = ℓ * (2 * m * n) := by
    apply Nat.cast_injective (R := ℤ)
    rw [hb_eq]
    push_cast [Nat.cast_sub hsq₀]
    dsimp only [m, n]
    rw [Nat.cast_sub hmn₀.le]
    push_cast
    ring
  have hc_new : c = ℓ * (m ^ 2 + n ^ 2) := by
    apply Nat.cast_injective (R := ℤ)
    rw [hc_eq]
    push_cast
    dsimp only [m, n]
    rw [Nat.cast_sub hmn₀.le]
    push_cast
    ring
  refine ⟨(ℓ, m, n), ⟨hℓ, hm, hn, hmn, hodd_m, hodd_n, hcop_mn, ha_new, hb_new, hc_new⟩, ?_⟩
  rintro ⟨ℓ₁, m₁, n₁⟩ ⟨hℓ₁, hm₁, -, hmn₁, -, -, hcop₁, ha₁, -, hc₁⟩
  have huniq := euclid_triple_uniqueness hℓ hm hmn hcop_mn hℓ₁ hm₁ hmn₁ hcop₁
    (ha_new.symm.trans ha₁) (hc_new.symm.trans hc₁)
  exact Prod.ext huniq.1.symm (Prod.ext huniq.2.1.symm huniq.2.2.symm)

/-- Converse of Lemma 2.5: positive integers `(ℓ, m, n)` with `n < m`, `Odd m`, `Odd n`, and
`Nat.Coprime m n` produce a positive Pythagorean triple `(a, b, c)` with
`1 ≤ padicValNat 2 b < padicValNat 2 a`. -/
theorem flipped_pythagorean_converse {ℓ m n : ℕ} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (hmn : n < m) (hodd_m : Odd m) (hodd_n : Odd n) :
    let a := ℓ * (m ^ 2 - n ^ 2)
    let b := ℓ * (2 * m * n)
    let c := ℓ * (m ^ 2 + n ^ 2)
    0 < a ∧ 0 < b ∧ 0 < c ∧ PythagoreanTriple (a : ℤ) (b : ℤ) (c : ℤ) ∧
      1 ≤ padicValNat 2 b ∧ padicValNat 2 b < padicValNat 2 a := by
  dsimp only
  have h := euclid_triple_of_params hℓ hm hn hmn
  have hself : multiplicity 2 2 = 1 := Nat.multiplicity_self (by norm_num : 1 < 2)
  have hprime_pow : multiplicity 2 (2 ^ 2) = 2 := by
    rw [sq, Nat.multiplicity_mul (by norm_num) (by norm_num), hself]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ?_, ?_⟩
  · simp only [Nat.padicValNat_def]
    rw [show ℓ * (2 * m * n) = 2 * (ℓ * (m * n)) by ring,
      Nat.multiplicity_mul (by norm_num) (by positivity), hself]
    omega
  · simp only [Nat.padicValNat_def]
    have hmn_odd : Odd (m * n) := hodd_m.mul hodd_n
    have hval_mn : multiplicity 2 (m * n) = 0 :=
      multiplicity_eq_zero_of_not_dvd (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])
    have hval_b : multiplicity 2 (ℓ * (2 * m * n)) = multiplicity 2 ℓ + 1 := by
      rw [show ℓ * (2 * m * n) = ℓ * (2 * (m * n)) by ring,
        Nat.multiplicity_mul hℓ.ne' (by positivity),
        Nat.multiplicity_mul (by norm_num) (by positivity),
        hself, hval_mn]
    have h2sub : 2 ∣ m - n := by
      rcases hodd_m with ⟨k₁, rfl⟩
      rcases hodd_n with ⟨k₂, rfl⟩
      exact ⟨k₁ - k₂, by omega⟩
    have h2add : 2 ∣ m + n := by
      rcases hodd_m with ⟨k₁, rfl⟩
      rcases hodd_n with ⟨k₂, rfl⟩
      exact ⟨k₁ + k₂ + 1, by omega⟩
    have h4dvd : 4 ∣ m ^ 2 - n ^ 2 := by
      rw [Nat.sq_sub_sq m n]
      exact mul_dvd_mul h2add h2sub
    obtain ⟨q, hq⟩ := h4dvd
    have hsq : n ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hmn (by norm_num)
    have hq_pos : 0 < q := by
      have : 0 < m ^ 2 - n ^ 2 := Nat.sub_pos_of_lt hsq
      omega
    have hval_a :
        multiplicity 2 (ℓ * (m ^ 2 - n ^ 2)) = multiplicity 2 ℓ + 2 + multiplicity 2 q := by
      rw [Nat.multiplicity_mul hℓ.ne' (Nat.sub_pos_of_lt hsq).ne', hq,
        show (4 : ℕ) = 2 ^ 2 by norm_num,
        Nat.multiplicity_mul (by norm_num) hq_pos.ne', hprime_pow]
      omega
    omega

/-- **Lemma 2.6 (Parity-agnostic parametrization for Pythagorean triples with `b` even)**: every
positive Pythagorean triple `(a, b, c)` with `Even b` has a unique representation
`(a, b, c) = (ℓ * (m ^ 2 - n ^ 2), ℓ * (2 * m * n), ℓ * (m ^ 2 + n ^ 2))` with positive
`(ℓ, m, n)`, `n < m`, and `Nat.Coprime m n`. Conversely, any such `(ℓ, m, n)` yields a positive
Pythagorean triple with `Even b`. -/
theorem even_second_pythagorean_param {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hpt : PythagoreanTriple (a : ℤ) (b : ℤ) (c : ℤ)) (heven : Even b) :
    ∃! p : ℕ × ℕ × ℕ,
      0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1 ∧ Nat.Coprime p.2.1 p.2.2 ∧
        a = p.1 * (p.2.1 ^ 2 - p.2.2 ^ 2) ∧
        b = p.1 * (2 * p.2.1 * p.2.2) ∧
        c = p.1 * (p.2.1 ^ 2 + p.2.2 ^ 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2b : 2 ∣ b := even_iff_two_dvd.mp heven
  have hb1 : 1 ≤ padicValNat 2 b := by
    rw [Nat.padicValNat_def]
    exact (multiplicity_dvd_iff_le hb.ne').mp (by simpa using h2b)
  have hne : padicValNat 2 a ≠ padicValNat 2 b := by
    intro heq
    set v := padicValNat 2 a
    have hv_a : 2 ^ v ∣ a := by
      dsimp [v]
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd 2 a
    have hv_b : 2 ^ v ∣ b := by
      rw [heq, Nat.padicValNat_def]
      exact pow_multiplicity_dvd 2 b
    rcases hv_a with ⟨a₁, ha₁_eq⟩
    rcases hv_b with ⟨b₁, hb₁_eq⟩
    have h2v_pos : 0 < 2 ^ v := Nat.pow_pos (by norm_num)
    have ha₁_pos : 0 < a₁ := Nat.pos_of_mul_pos_left (ha₁_eq ▸ ha)
    have hb₁_pos : 0 < b₁ := Nat.pos_of_mul_pos_left (hb₁_eq ▸ hb)
    have hodd_a₁ : Odd a₁ := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2a₁
      have hpow : 2 ^ (v + 1) ∣ a := by
        rw [ha₁_eq, pow_succ]
        exact mul_dvd_mul_left (2 ^ v) h2a₁
      have hle : v + 1 ≤ multiplicity 2 a :=
        (multiplicity_dvd_iff_le ha.ne').mp hpow
      have hv_def : v = multiplicity 2 a := Nat.padicValNat_def
      omega
    have hodd_b₁ : Odd b₁ := by
      rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
      intro h2b₁
      have hpow : 2 ^ (v + 1) ∣ b := by
        rw [hb₁_eq, pow_succ]
        exact mul_dvd_mul_left (2 ^ v) h2b₁
      have hle : v + 1 ≤ multiplicity 2 b :=
        (multiplicity_dvd_iff_le hb.ne').mp hpow
      have hv_def : v = multiplicity 2 b := by
        rw [heq, Nat.padicValNat_def]
      omega
    have h2v_dvd_c : 2 ^ v ∣ c := by
      have hsq : (2 ^ v) ^ 2 ∣ c ^ 2 := by
        refine ⟨a₁ ^ 2 + b₁ ^ 2, ?_⟩
        exact Nat.cast_injective (R := ℤ) (by
          unfold PythagoreanTriple at hpt
          rw [ha₁_eq, hb₁_eq] at hpt
          push_cast at hpt ⊢
          linarith)
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hsq
    rcases h2v_dvd_c with ⟨c₁, hc₁_eq⟩
    have hpt₁ : PythagoreanTriple (a₁ : ℤ) (b₁ : ℤ) (c₁ : ℤ) := by
      rw [← PythagoreanTriple.mul_iff ((2 ^ v : ℕ) : ℤ)
        (Nat.cast_ne_zero.mpr h2v_pos.ne')]
      have hpt_rew : PythagoreanTriple ((2 ^ v * a₁ : ℕ) : ℤ) ((2 ^ v * b₁ : ℕ) : ℤ)
          ((2 ^ v * c₁ : ℕ) : ℤ) := by
        rwa [← ha₁_eq, ← hb₁_eq, ← hc₁_eq]
      push_cast at hpt_rew
      exact hpt_rew
    have hmod4 : ((a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2) % 4 = 2 := by
      rcases hodd_a₁ with ⟨ka, rfl⟩
      rcases hodd_b₁ with ⟨kb, rfl⟩
      push_cast
      have : ((2 * (ka : ℤ) + 1) ^ 2 + (2 * (kb : ℤ) + 1) ^ 2) =
          4 * ((ka : ℤ) ^ 2 + (ka : ℤ) + (kb : ℤ) ^ 2 + (kb : ℤ)) + 2 := by ring
      rw [this]
      omega
    have hsq_mod := Int.sq_ne_two_mod_four (c₁ : ℤ)
    rw [sq, sq] at hmod4
    unfold PythagoreanTriple at hpt₁
    omega
  have hex : ∃ p : ℕ × ℕ × ℕ,
      0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 < p.2.1 ∧ Nat.Coprime p.2.1 p.2.2 ∧
        a = p.1 * (p.2.1 ^ 2 - p.2.2 ^ 2) ∧
        b = p.1 * (2 * p.2.1 * p.2.2) ∧
        c = p.1 * (p.2.1 ^ 2 + p.2.2 ^ 2) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨p, hp, -⟩ := scaled_pythagorean_param_lt_padicValNat ha hb hc hpt hlt
      exact ⟨p, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩
    · obtain ⟨p, hp, -⟩ := flipped_pythagorean_param ha hb hc hpt hb1 hgt
      exact ⟨p, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2.2.1,
        hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2⟩
  obtain ⟨⟨ℓ, m, n⟩, hℓ, hm, hn, hmn, hcop, ha_eq, hb_eq, hc_eq⟩ := hex
  refine ⟨(ℓ, m, n), ⟨hℓ, hm, hn, hmn, hcop, ha_eq, hb_eq, hc_eq⟩, ?_⟩
  rintro ⟨ℓ₁, m₁, n₁⟩ ⟨hℓ₁, hm₁, -, hmn₁, hcop₁, ha₁, -, hc₁⟩
  have huniq := euclid_triple_uniqueness hℓ hm hmn hcop hℓ₁ hm₁ hmn₁ hcop₁
    (ha_eq.symm.trans ha₁) (hc_eq.symm.trans hc₁)
  exact Prod.ext huniq.1.symm (Prod.ext huniq.2.1.symm huniq.2.2.symm)

/-- Converse of Lemma 2.6: any triple of positive integers `(ℓ, m, n)` with `n < m` and
`Nat.Coprime m n` produces a positive Pythagorean triple with even second coordinate. -/
theorem even_second_pythagorean_converse {ℓ m n : ℕ} (hℓ : 0 < ℓ) (hm : 0 < m) (hn : 0 < n)
    (hmn : n < m) :
    0 < ℓ * (m ^ 2 - n ^ 2) ∧ 0 < ℓ * (2 * m * n) ∧ 0 < ℓ * (m ^ 2 + n ^ 2) ∧
      PythagoreanTriple ((ℓ * (m ^ 2 - n ^ 2) : ℕ) : ℤ) ((ℓ * (2 * m * n) : ℕ) : ℤ)
        ((ℓ * (m ^ 2 + n ^ 2) : ℕ) : ℤ) ∧
      Even (ℓ * (2 * m * n)) := by
  have h := euclid_triple_of_params hℓ hm hn hmn
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ⟨ℓ * m * n, by ring⟩⟩

/-! ### Unique Parametrization of Digital Anomalies -/

/-- Parameter relation `(2.7)`–`(2.9)` of Theorem 2.7 relating a digital anomaly `(x, y, B, k)` to
a triple of positive integers `(t, m, n)` with `n < m` and `Nat.Coprime m n`. -/
def IsAnomalyParam (x y B k t m n : ℕ) : Prop :=
  0 < t ∧ 0 < m ∧ 0 < n ∧ n < m ∧ Nat.Coprime m n ∧
    x = t * m * (m - n) ^ 2 ∧
    (y : ℝ) = Real.sqrt ((t * n : ℕ) : ℝ) * ((m - n : ℕ) : ℝ) ∧
    ((B ^ k : ℕ) : ℝ) = (m : ℝ) * Real.sqrt ((t * n : ℕ) : ℝ) ∧
    t * (m - n) ^ 4 < n ∧
    n ^ (k - 1) ≤ m ^ 2 * t ^ (k + 1) * (m - n) ^ (4 * k)

/-- Equivalence between `IsAnomalyParam x y B k t m n` and the rational-free integer-square
parametrization `r ^ 2 = t * n`, `y = r * (m - n)`, `B ^ k = m * r`. -/
theorem isAnomalyParam_iff_exists_sq (x y B k t m n : ℕ) :
    IsAnomalyParam x y B k t m n ↔
      0 < t ∧ 0 < m ∧ 0 < n ∧ n < m ∧ Nat.Coprime m n ∧
        (∃ r : ℕ, 0 < r ∧ r ^ 2 = t * n ∧
          x = t * m * (m - n) ^ 2 ∧ y = r * (m - n) ∧ B ^ k = m * r) ∧
        t * (m - n) ^ 4 < n ∧
        n ^ (k - 1) ≤ m ^ 2 * t ^ (k + 1) * (m - n) ^ (4 * k) := by
  unfold IsAnomalyParam
  refine and_congr_right fun ht ↦ and_congr_right fun hm ↦
    and_congr_right fun hn ↦ and_congr_right fun hmn ↦ and_congr_right fun hcop ↦ ?_
  constructor
  · rintro ⟨hx, hy, hBk, hlow, hhigh⟩
    have hmn_pos : 0 < m - n := Nat.sub_pos_of_lt hmn
    have hmnR : ((m - n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmn_pos.ne'
    have hsqrt_eq : Real.sqrt ((t * n : ℕ) : ℝ) = (y : ℝ) / ((m - n : ℕ) : ℝ) := by
      rw [eq_div_iff hmnR]
      exact hy.symm
    have htn_sq : ((t * n : ℕ) : ℝ) = ((y : ℝ) / ((m - n : ℕ) : ℝ)) ^ 2 := by
      rw [← hsqrt_eq, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hy_div_nat : (t * n) * (m - n) ^ 2 = y ^ 2 := by
      apply Nat.cast_injective (R := ℝ)
      have htn_sq' : (t : ℝ) * (n : ℝ) = ((y : ℝ) / ((m - n : ℕ) : ℝ)) ^ 2 := by
        simpa using htn_sq
      push_cast
      rw [htn_sq']
      field_simp [hmnR]
    have hdvd_y : m - n ∣ y := by
      have hdvd_sq : (m - n) ^ 2 ∣ y ^ 2 := ⟨t * n, by linarith⟩
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hdvd_sq
    obtain ⟨r, rfl⟩ := hdvd_y
    have hr_sq : r ^ 2 = t * n := by
      have h1 : (t * n) * (m - n) ^ 2 = r ^ 2 * (m - n) ^ 2 := by
        calc (t * n) * (m - n) ^ 2 = ((m - n) * r) ^ 2 := hy_div_nat
          _ = r ^ 2 * (m - n) ^ 2 := by ring
      exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hmn_pos) h1.symm
    have hr_pos : 0 < r := by
      have : 0 < r ^ 2 := hr_sq ▸ Nat.mul_pos ht hn
      exact Nat.pos_of_mul_pos_left this
    have hsqrt_r : Real.sqrt ((t * n : ℕ) : ℝ) = (r : ℝ) := by
      rw [← hr_sq]
      push_cast
      exact Real.sqrt_sq (Nat.cast_nonneg r)
    have hBk_eq : B ^ k = m * r := by
      apply Nat.cast_injective (R := ℝ)
      have hBk' : (B : ℝ) ^ k = (m : ℝ) * Real.sqrt ((t * n : ℕ) : ℝ) := by
        simpa using hBk
      push_cast
      rw [hBk', hsqrt_r]
    exact ⟨⟨r, hr_pos, hr_sq, hx, mul_comm (m - n) r, hBk_eq⟩, hlow, hhigh⟩
  · rintro ⟨⟨r, _, hr_sq, hx, hy, hBk⟩, hlow, hhigh⟩
    have hsqrt_r : Real.sqrt ((t * n : ℕ) : ℝ) = (r : ℝ) := by
      rw [← hr_sq]
      push_cast
      exact Real.sqrt_sq (Nat.cast_nonneg r)
    refine ⟨hx, ?_, ?_, hlow, hhigh⟩
    · rw [hy, hsqrt_r]
      push_cast
      rfl
    · rw [hBk, hsqrt_r]
      push_cast
      rfl

/-- **Theorem 2.7 (Unique parametrization of digital anomalies)**: every digital anomaly
`(x, y, B, k)` is uniquely parametrized by a triple `(t, m, n)` of positive integers with
`n < m` and `Nat.Coprime m n` satisfying `IsAnomalyParam x y B k t m n`. -/
theorem IsDigitalAnomaly.existsUnique_param {x y B k : ℕ} (h : IsDigitalAnomaly x y B k) :
    ∃! p : ℕ × ℕ × ℕ, IsAnomalyParam x y B k p.1 p.2.1 p.2.2 := by
  have hB := h.two_le_base
  have hB0 : 0 < B := by omega
  have hpt := (eq_iff_pythagoreanTriple h.pos_y hB0).mp h.eq_real
  let a : ℕ := x + 2 * B ^ k * y
  let b : ℕ := 2 * B ^ (2 * k)
  let c : ℕ := x + 2 * B ^ (2 * k)
  have ha : 0 < a := Nat.add_pos_left h.pos_x _
  have hb : 0 < b := Nat.mul_pos (by norm_num) (Nat.pow_pos hB0)
  have hc : 0 < c := Nat.add_pos_left h.pos_x _
  have hptN : PythagoreanTriple (a : ℤ) (b : ℤ) (c : ℤ) := by
    simpa [a, b, c] using hpt
  have heven_b : Even b := ⟨B ^ (2 * k), by ring⟩
  obtain ⟨⟨ℓ, m, n⟩, ⟨hℓ, hm, hn, hmn, hcop, ha_eq, hb_eq, hc_eq⟩, huniq_lmn⟩ :=
    even_second_pythagorean_param ha hb hc hptN heven_b
  dsimp only at hℓ hm hn hmn hcop ha_eq hb_eq hc_eq
  have hBk_sq : B ^ (2 * k) = ℓ * (m * n) := by
    have : 2 * B ^ (2 * k) = 2 * (ℓ * (m * n)) := by
      calc 2 * B ^ (2 * k) = b := rfl
        _ = ℓ * (2 * m * n) := hb_eq
        _ = 2 * (ℓ * (m * n)) := by ring
    omega
  have hx_eq : x = ℓ * (m - n) ^ 2 := by
    have hsum : x + 2 * B ^ (2 * k) = ℓ * (m ^ 2 + n ^ 2) := hc_eq
    have hdiff : (m ^ 2 + n ^ 2) - 2 * m * n = (m - n) ^ 2 := by
      apply Nat.cast_injective (R := ℤ)
      have hle : 2 * m * n ≤ m ^ 2 + n ^ 2 := by
        nlinarith [sq_nonneg ((m : ℤ) - (n : ℤ))]
      push_cast [Nat.cast_sub hle, Nat.cast_sub hmn.le]
      ring
    calc x = (x + 2 * B ^ (2 * k)) - 2 * B ^ (2 * k) := by omega
      _ = ℓ * (m ^ 2 + n ^ 2) - ℓ * (2 * m * n) := by rw [hsum, ← hb_eq]
      _ = ℓ * ((m ^ 2 + n ^ 2) - 2 * m * n) := (Nat.mul_sub_left_distrib _ _ _).symm
      _ = ℓ * (m - n) ^ 2 := by rw [hdiff]
  have h2Bky : 2 * B ^ k * y = ℓ * (2 * n * (m - n)) := by
    have hsum : x + 2 * B ^ k * y = ℓ * (m ^ 2 - n ^ 2) := ha_eq
    have hsq : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hmn.le 2
    have hdiff : (m ^ 2 - n ^ 2) - (m - n) ^ 2 = 2 * n * (m - n) := by
      apply Nat.cast_injective (R := ℤ)
      have hle : (m - n) ^ 2 ≤ m ^ 2 - n ^ 2 := by
        have h1 : (m - n) ^ 2 + n ^ 2 ≤ m ^ 2 := by
          apply Nat.cast_le (α := ℤ).mp
          push_cast [Nat.cast_sub hmn.le]
          nlinarith
        omega
      push_cast [Nat.cast_sub hle, Nat.cast_sub hsq, Nat.cast_sub hmn.le]
      ring
    calc 2 * B ^ k * y = (x + 2 * B ^ k * y) - x := by omega
      _ = ℓ * (m ^ 2 - n ^ 2) - ℓ * (m - n) ^ 2 := by rw [hsum, hx_eq]
      _ = ℓ * ((m ^ 2 - n ^ 2) - (m - n) ^ 2) := (Nat.mul_sub_left_distrib _ _ _).symm
      _ = ℓ * (2 * n * (m - n)) := by rw [hdiff]
  have hm_dvd_ℓ : m ∣ ℓ := by
    have hBky : B ^ k * y = ℓ * n * (m - n) := by linarith
    have hsq_eq : ℓ * (m * (n * y ^ 2)) = ℓ * (n * (ℓ * n * (m - n) ^ 2)) := by
      calc ℓ * (m * (n * y ^ 2)) = (ℓ * (m * n)) * y ^ 2 := by ring
        _ = B ^ (2 * k) * y ^ 2 := by rw [hBk_sq]
        _ = (B ^ k * y) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm k 2]
        _ = (ℓ * n * (m - n)) ^ 2 := by rw [hBky]
        _ = ℓ * (n * (ℓ * n * (m - n) ^ 2)) := by ring
    have hcancel1 : m * (n * y ^ 2) = n * (ℓ * n * (m - n) ^ 2) :=
      Nat.eq_of_mul_eq_mul_left hℓ hsq_eq
    have hcancel2 : m * y ^ 2 = ℓ * n * (m - n) ^ 2 :=
      Nat.eq_of_mul_eq_mul_left hn (by simpa [mul_left_comm] using hcancel1)
    have hm_dvd_prod : m ∣ ℓ * (n * (m - n) ^ 2) := ⟨y ^ 2, by linarith⟩
    have hcop_sub : Nat.Coprime m (m - n) := by
      have hcop_n_sub : Nat.Coprime n (m - n) :=
        Nat.coprime_self_add_right.mp (by rw [Nat.add_sub_of_le hmn.le]; exact hcop.symm)
      conv_lhs => rw [← Nat.add_sub_of_le hmn.le]
      exact Nat.coprime_add_self_left.mpr hcop_n_sub
    exact (hcop.mul_right (hcop_sub.pow_right 2)).dvd_of_dvd_mul_right hm_dvd_prod
  obtain ⟨t, rfl⟩ := hm_dvd_ℓ
  have ht : 0 < t := Nat.pos_of_mul_pos_left hℓ
  have hr2_eq : ∃ r : ℕ, 0 < r ∧ r ^ 2 = t * n ∧ B ^ k = m * r ∧ y = r * (m - n) := by
    have hm_dvd_Bk : m ∣ B ^ k := by
      have hdvd_sq : m ^ 2 ∣ (B ^ k) ^ 2 := by
        rw [← pow_mul, mul_comm k 2, hBk_sq]
        exact ⟨t * n, by ring⟩
      exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hdvd_sq
    obtain ⟨r, hr⟩ := hm_dvd_Bk
    have hr_pos : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ Nat.pow_pos hB0)
    have hr2 : r ^ 2 = t * n := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hm)
      calc m ^ 2 * r ^ 2 = (m * r) ^ 2 := by ring
        _ = (B ^ k) ^ 2 := by rw [← hr]
        _ = B ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
        _ = (m * t) * (m * n) := hBk_sq
        _ = m ^ 2 * (t * n) := by ring
    have hy_eq : y = r * (m - n) := by
      have hBky : B ^ k * y = (m * t) * n * (m - n) := by linarith
      apply Nat.eq_of_mul_eq_mul_left hm
      calc m * y = (m * r) * y / r := by
            rw [mul_assoc, mul_comm r y, ← mul_assoc, Nat.mul_div_cancel _ hr_pos]
        _ = B ^ k * y / r := by rw [← hr]
        _ = (m * (t * n * (m - n))) / r := by rw [hBky]; ring_nf
        _ = (m * (r ^ 2 * (m - n))) / r := by rw [← hr2]
        _ = (r * (m * (r * (m - n)))) / r := by ring_nf
        _ = m * (r * (m - n)) := Nat.mul_div_cancel_left _ hr_pos
    exact ⟨r, hr_pos, hr2, hr, hy_eq⟩
  obtain ⟨r, hr_pos, hr2, hBk_eq, hy_eq⟩ := hr2_eq
  have hx_final : x = t * m * (m - n) ^ 2 := by
    rw [hx_eq]
    ring
  have hlow : t * (m - n) ^ 4 < n := by
    have hlt : x < B ^ k := h.upper_bound
    rw [hx_final, hBk_eq] at hlt
    have h1 : t * (m - n) ^ 2 < r :=
      Nat.lt_of_mul_lt_mul_left (by nlinarith : m * (t * (m - n) ^ 2) < m * r)
    have h2 : (t * (m - n) ^ 2) ^ 2 < r ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
    rw [hr2] at h2
    have h3 : t * (t * (m - n) ^ 4) < t * n := by
      linarith [show (t * (m - n) ^ 2) ^ 2 = t * (t * (m - n) ^ 4) by ring]
    exact Nat.lt_of_mul_lt_mul_left h3
  have hhigh : n ^ (k - 1) ≤ m ^ 2 * t ^ (k + 1) * (m - n) ^ (4 * k) := by
    have hle : B ^ (k - 1) ≤ x := h.lower_bound
    have hpow1 : (B ^ (k - 1)) ^ (2 * k) ≤ x ^ (2 * k) := Nat.pow_le_pow_left hle (2 * k)
    have hlhs : (B ^ (k - 1)) ^ (2 * k) = ((B ^ k) ^ 2) ^ (k - 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [hlhs, hBk_eq, hx_final] at hpow1
    have hBk2 : (m * r) ^ 2 = m ^ 2 * (t * n) := by
      calc (m * r) ^ 2 = m ^ 2 * r ^ 2 := by ring
        _ = m ^ 2 * (t * n) := by rw [hr2]
    rw [hBk2] at hpow1
    have hL : (m ^ 2 * (t * n)) ^ (k - 1) =
        (m ^ (2 * (k - 1)) * t ^ (k - 1)) * n ^ (k - 1) := by
      rw [mul_pow, mul_pow, ← pow_mul]
      ring
    have hk1 : 1 ≤ k := h.pos_k
    have hm_exp : 2 * k = 2 * (k - 1) + 2 := by omega
    have ht_exp : 2 * k = (k - 1) + (k + 1) := by omega
    have hm_pow : m ^ (2 * k) = m ^ (2 * (k - 1)) * m ^ 2 := by
      rw [hm_exp, pow_add]
    have ht_pow : t ^ (2 * k) = t ^ (k - 1) * t ^ (k + 1) := by
      rw [ht_exp, pow_add]
    have hR : (t * m * (m - n) ^ 2) ^ (2 * k) =
        (m ^ (2 * (k - 1)) * t ^ (k - 1)) * (m ^ 2 * t ^ (k + 1) * (m - n) ^ (4 * k)) := by
      calc (t * m * (m - n) ^ 2) ^ (2 * k)
        _ = t ^ (2 * k) * m ^ (2 * k) * (m - n) ^ (4 * k) := by
            rw [mul_pow, mul_pow, ← pow_mul, show 2 * (2 * k) = 4 * k by ring]
        _ = (t ^ (k - 1) * t ^ (k + 1)) * (m ^ (2 * (k - 1)) * m ^ 2) * (m - n) ^ (4 * k) := by
            rw [ht_pow, hm_pow]
        _ = (m ^ (2 * (k - 1)) * t ^ (k - 1)) * (m ^ 2 * t ^ (k + 1) * (m - n) ^ (4 * k)) := by
            ring
    rw [hL, hR] at hpow1
    have hfac_pos : 0 < m ^ (2 * (k - 1)) * t ^ (k - 1) :=
      Nat.mul_pos (Nat.pow_pos hm) (Nat.pow_pos ht)
    exact Nat.le_of_mul_le_mul_left hpow1 hfac_pos
  have hp : IsAnomalyParam x y B k t m n :=
    (isAnomalyParam_iff_exists_sq x y B k t m n).mpr
      ⟨ht, hm, hn, hmn, hcop, ⟨r, hr_pos, hr2, hx_final, hy_eq, hBk_eq⟩, hlow, hhigh⟩
  refine ⟨(t, m, n), hp, ?_⟩
  rintro ⟨t₁, m₁, n₁⟩ hp₁
  obtain ⟨ht₁, hm₁, hn₁, hmn₁, hcop₁, ⟨r₁, _, hr₁_sq, hx₁, hy₁, hBk₁⟩, -, -⟩ :=
    (isAnomalyParam_iff_exists_sq x y B k t₁ m₁ n₁).mp hp₁
  have hℓ₁_pos : 0 < m₁ * t₁ := Nat.mul_pos hm₁ ht₁
  have hr₁_sqZ : (r₁ : ℤ) ^ 2 = (t₁ : ℤ) * (n₁ : ℤ) := by exact_mod_cast hr₁_sq
  have ha₁ : a = (m₁ * t₁) * (m₁ ^ 2 - n₁ ^ 2) := by
    apply Nat.cast_injective (R := ℤ)
    have hsq₁ : n₁ ^ 2 ≤ m₁ ^ 2 := Nat.pow_le_pow_left hmn₁.le 2
    dsimp only [a]
    rw [hx₁, hy₁, hBk₁]
    push_cast [Nat.cast_sub hsq₁, Nat.cast_sub hmn₁.le]
    calc (t₁ : ℤ) * (m₁ : ℤ) * ((m₁ : ℤ) - (n₁ : ℤ)) ^ 2 +
          2 * ((m₁ : ℤ) * (r₁ : ℤ)) * ((r₁ : ℤ) * ((m₁ : ℤ) - (n₁ : ℤ)))
      _ = (t₁ : ℤ) * (m₁ : ℤ) * ((m₁ : ℤ) - (n₁ : ℤ)) ^ 2 +
            2 * (m₁ : ℤ) * ((r₁ : ℤ) ^ 2) * ((m₁ : ℤ) - (n₁ : ℤ)) := by ring
      _ = (t₁ : ℤ) * (m₁ : ℤ) * ((m₁ : ℤ) - (n₁ : ℤ)) ^ 2 +
            2 * (m₁ : ℤ) * ((t₁ : ℤ) * (n₁ : ℤ)) * ((m₁ : ℤ) - (n₁ : ℤ)) := by rw [hr₁_sqZ]
      _ = (m₁ : ℤ) * (t₁ : ℤ) * ((m₁ : ℤ) ^ 2 - (n₁ : ℤ) ^ 2) := by ring
  have hb₁ : b = (m₁ * t₁) * (2 * m₁ * n₁) := by
    have hb_rew : b = 2 * ((B ^ k) ^ 2) := by
      dsimp only [b]
      rw [← pow_mul, mul_comm 2 k, pow_mul]
    rw [hb_rew, hBk₁]
    calc 2 * ((m₁ * r₁) ^ 2) = 2 * (m₁ ^ 2 * r₁ ^ 2) := by ring
      _ = 2 * (m₁ ^ 2 * (t₁ * n₁)) := by rw [hr₁_sq]
      _ = (m₁ * t₁) * (2 * m₁ * n₁) := by ring
  have hc₁ : c = (m₁ * t₁) * (m₁ ^ 2 + n₁ ^ 2) := by
    apply Nat.cast_injective (R := ℤ)
    have hc_rew : c = x + 2 * ((B ^ k) ^ 2) := by
      dsimp only [c]
      rw [← pow_mul, mul_comm 2 k, pow_mul]
    rw [hc_rew, hx₁, hBk₁]
    have hBk1_sq : (m₁ * r₁) ^ 2 = m₁ ^ 2 * (t₁ * n₁) := by
      calc (m₁ * r₁) ^ 2 = m₁ ^ 2 * r₁ ^ 2 := by ring
        _ = m₁ ^ 2 * (t₁ * n₁) := by rw [hr₁_sq]
    rw [hBk1_sq]
    push_cast [Nat.cast_sub hmn₁.le]
    ring
  have huniq := huniq_lmn (m₁ * t₁, m₁, n₁)
    ⟨hℓ₁_pos, hm₁, hn₁, hmn₁, hcop₁, ha₁, hb₁, hc₁⟩
  have hm_eq : m₁ = m := congrArg (fun q : ℕ × ℕ × ℕ ↦ q.2.1) huniq
  have hn_eq : n₁ = n := congrArg (fun q : ℕ × ℕ × ℕ ↦ q.2.2) huniq
  have hmt_eq : m₁ * t₁ = m * t := congrArg (fun q : ℕ × ℕ × ℕ ↦ q.1) huniq
  rw [hm_eq] at hmt_eq
  have ht_eq : t₁ = t := Nat.eq_of_mul_eq_mul_left hm hmt_eq
  exact Prod.ext ht_eq (Prod.ext hm_eq hn_eq)

/-- Converse of Theorem 2.7: any positive integers `(x, y, B, k)` satisfying `IsAnomalyParam`
for some `(t, m, n)` form a digital anomaly. -/
theorem isDigitalAnomaly_of_param {x y B k t m n : ℕ} (hx : 0 < x) (hy : 0 < y) (hB0 : 0 < B)
    (hk : 0 < k) (hp : IsAnomalyParam x y B k t m n) :
    IsDigitalAnomaly x y B k := by
  obtain ⟨ht, hm, hn, hmn, _, ⟨r, hr_pos, hr2, hx_eq, hy_eq, hBk_eq⟩, hlow, hhigh⟩ :=
    (isAnomalyParam_iff_exists_sq x y B k t m n).mp hp
  have h2m : 2 ≤ m := by omega
  have hBk_gt1 : 1 < B ^ k := by
    rw [hBk_eq]
    nlinarith
  have hB : 2 ≤ B := by
    by_contra hlt
    have hB1 : B = 1 := by omega
    subst hB1
    simp at hBk_gt1
  have heq_nat : x * B ^ k = y ^ 2 * B ^ k + x * y := by
    apply Nat.cast_injective (R := ℤ)
    rw [hx_eq, hy_eq, hBk_eq]
    push_cast [Nat.cast_sub hmn.le]
    have hr2Z : (r : ℤ) ^ 2 = (t : ℤ) * (n : ℤ) := by exact_mod_cast hr2
    calc (t : ℤ) * (m : ℤ) * ((m : ℤ) - (n : ℤ)) ^ 2 * ((m : ℤ) * (r : ℤ))
      _ = (m : ℤ) * (r : ℤ) * ((m : ℤ) - (n : ℤ)) ^ 2 *
            ((t : ℤ) * (n : ℤ) + (t : ℤ) * ((m : ℤ) - (n : ℤ))) := by ring
      _ = (m : ℤ) * (r : ℤ) * ((m : ℤ) - (n : ℤ)) ^ 2 *
            ((r : ℤ) ^ 2 + (t : ℤ) * ((m : ℤ) - (n : ℤ))) := by rw [hr2Z]
      _ = ((r : ℤ) * ((m : ℤ) - (n : ℤ))) ^ 2 * ((m : ℤ) * (r : ℤ)) +
            (t : ℤ) * (m : ℤ) * ((m : ℤ) - (n : ℤ)) ^ 2 *
              ((r : ℤ) * ((m : ℤ) - (n : ℤ))) := by ring
  have hupper : x < B ^ k := by
    rw [hx_eq, hBk_eq]
    have h1 : t * (m - n) ^ 2 < r := by
      have hsq : (t * (m - n) ^ 2) ^ 2 < r ^ 2 := by
        rw [hr2]
        calc (t * (m - n) ^ 2) ^ 2 = t * (t * (m - n) ^ 4) := by ring
          _ < t * n := Nat.mul_lt_mul_of_pos_left hlow ht
      nlinarith
    calc t * m * (m - n) ^ 2 = m * (t * (m - n) ^ 2) := by ring
      _ < m * r := Nat.mul_lt_mul_of_pos_left h1 hm
  have hlower : B ^ (k - 1) ≤ x := by
    have hfac_pos : 0 < m ^ (2 * (k - 1)) * t ^ (k - 1) :=
      Nat.mul_pos (Nat.pow_pos hm) (Nat.pow_pos ht)
    have hmul : (m ^ (2 * (k - 1)) * t ^ (k - 1)) * n ^ (k - 1) ≤
        (m ^ (2 * (k - 1)) * t ^ (k - 1)) * (m ^ 2 * t ^ (k + 1) * (m - n) ^ (4 * k)) :=
      Nat.mul_le_mul_left _ hhigh
    have hL : (m ^ (2 * (k - 1)) * t ^ (k - 1)) * n ^ (k - 1) = (B ^ (k - 1)) ^ (2 * k) := by
      calc (m ^ (2 * (k - 1)) * t ^ (k - 1)) * n ^ (k - 1)
        _ = (m ^ 2 * (t * n)) ^ (k - 1) := by rw [mul_pow, mul_pow, ← pow_mul]; ring
        _ = ((m * r) ^ 2) ^ (k - 1) := by rw [← hr2]; ring_nf
        _ = ((B ^ k) ^ 2) ^ (k - 1) := by rw [hBk_eq]
        _ = B ^ (k * (2 * (k - 1))) := by rw [← pow_mul, ← pow_mul]
        _ = B ^ ((k - 1) * (2 * k)) := by congr 1; ring
        _ = (B ^ (k - 1)) ^ (2 * k) := pow_mul B (k - 1) (2 * k)
    have hR : (m ^ (2 * (k - 1)) * t ^ (k - 1)) * (m ^ 2 * t ^ (k + 1) * (m - n) ^ (4 * k)) =
        x ^ (2 * k) := by
      have hm_exp : 2 * (k - 1) + 2 = 2 * k := by omega
      have ht_exp : (k - 1) + (k + 1) = 2 * k := by omega
      rw [hx_eq, mul_pow, mul_pow, ← pow_mul]
      calc m ^ (2 * (k - 1)) * t ^ (k - 1) * (m ^ 2 * t ^ (k + 1) * (m - n) ^ (4 * k))
        _ = t ^ ((k - 1) + (k + 1)) * m ^ (2 * (k - 1) + 2) * (m - n) ^ (4 * k) := by
            rw [pow_add t, pow_add m]
            ring
        _ = t ^ (2 * k) * m ^ (2 * k) * (m - n) ^ (2 * (2 * k)) := by
            rw [ht_exp, hm_exp, show 4 * k = 2 * (2 * k) by ring]
    rw [hL, hR] at hmul
    exact (Nat.pow_le_pow_iff_left (by omega : 2 * k ≠ 0)).mp hmul
  exact (isDigitalAnomaly_iff_nat x y B k).mpr ⟨hx, hy, hB, hk, heq_nat, hlower, hupper⟩

/-! ### Exponent Bounds and Ceiling Formula -/

/-- **Corollary 2.8 (Base-power bounds)**: for any digital anomaly `(x, y, B, k)` with
parameters `(t, m, n)`, `B ^ k < m * n / (m - n) ^ 2 ≤ B ^ (k + 1)`. -/
theorem base_pow_bounds_of_param {x y B k t m n : ℕ} (h : IsDigitalAnomaly x y B k)
    (hp : IsAnomalyParam x y B k t m n) :
    ((B ^ k : ℕ) : ℝ) < ((m * n : ℕ) : ℝ) / (((m - n : ℕ) : ℝ) ^ 2) ∧
      ((m * n : ℕ) : ℝ) / (((m - n : ℕ) : ℝ) ^ 2) ≤ ((B ^ (k + 1) : ℕ) : ℝ) := by
  obtain ⟨ht, hm, hn, hmn, _, ⟨r, hr_pos, hr2, _, _, hBk_eq⟩, hlow, hhigh⟩ :=
    (isAnomalyParam_iff_exists_sq x y B k t m n).mp hp
  have hmn_pos : 0 < m - n := Nat.sub_pos_of_lt hmn
  have hmnR_pos : (0 : ℝ) < (((m - n : ℕ) : ℝ) ^ 2) := by positivity
  constructor
  · rw [lt_div_iff₀ hmnR_pos]
    have hnat : B ^ k * (m - n) ^ 2 < m * n := by
      rw [hBk_eq]
      have h1 : r * (m - n) ^ 2 < n := by
        have hsq : (r * (m - n) ^ 2) ^ 2 < n ^ 2 := by
          calc (r * (m - n) ^ 2) ^ 2 = r ^ 2 * (m - n) ^ 4 := by ring
            _ = t * n * (m - n) ^ 4 := by rw [hr2]
            _ = n * (t * (m - n) ^ 4) := by ring
            _ < n * n := Nat.mul_lt_mul_of_pos_left hlow hn
            _ = n ^ 2 := (sq n).symm
        nlinarith
      calc m * r * (m - n) ^ 2 = m * (r * (m - n) ^ 2) := by ring
        _ < m * n := Nat.mul_lt_mul_of_pos_left h1 hm
    exact_mod_cast hnat
  · rw [div_le_iff₀ hmnR_pos]
    have hnat : m * n ≤ B ^ (k + 1) * (m - n) ^ 2 := by
      have hpow : (m * n) ^ (2 * k) ≤ (B ^ (k + 1) * (m - n) ^ 2) ^ (2 * k) := by
        have hL : (m * n) ^ (2 * k) =
            (m ^ (2 * k) * n ^ (k + 1)) * n ^ (k - 1) := by
          have hk1 : 1 ≤ k := h.pos_k
          have hexp : 2 * k = (k + 1) + (k - 1) := by omega
          calc (m * n) ^ (2 * k) = m ^ (2 * k) * n ^ (2 * k) := mul_pow m n (2 * k)
            _ = m ^ (2 * k) * (n ^ (k + 1) * n ^ (k - 1)) := by rw [hexp, pow_add n]
            _ = (m ^ (2 * k) * n ^ (k + 1)) * n ^ (k - 1) := by ring
        have hR : (B ^ (k + 1) * (m - n) ^ 2) ^ (2 * k) =
            (m ^ (2 * k) * n ^ (k + 1)) *
              (m ^ 2 * t ^ (k + 1) * (m - n) ^ (4 * k)) := by
          have hBk2 : (B ^ k) ^ 2 = m ^ 2 * (t * n) := by
            rw [hBk_eq]
            calc (m * r) ^ 2 = m ^ 2 * r ^ 2 := by ring
              _ = m ^ 2 * (t * n) := by rw [hr2]
          calc (B ^ (k + 1) * (m - n) ^ 2) ^ (2 * k)
            _ = (B ^ ((k + 1) * (2 * k))) * (m - n) ^ (4 * k) := by
                rw [mul_pow, ← pow_mul, ← pow_mul]
                ring
            _ = ((B ^ k) ^ 2) ^ (k + 1) * (m - n) ^ (4 * k) := by
                rw [← pow_mul, ← pow_mul]
                congr 2
                ring
            _ = (m ^ 2 * (t * n)) ^ (k + 1) * (m - n) ^ (4 * k) := by rw [hBk2]
            _ = (m ^ 2) ^ (k + 1) * t ^ (k + 1) * n ^ (k + 1) * (m - n) ^ (4 * k) := by
                rw [mul_pow, mul_pow]
                ring
            _ = (m ^ (2 * k) * n ^ (k + 1)) *
                  (m ^ 2 * t ^ (k + 1) * (m - n) ^ (4 * k)) := by
                rw [← pow_mul, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add m]
                ring
        rw [hL, hR]
        exact Nat.mul_le_mul_left _ hhigh
      exact (Nat.pow_le_pow_iff_left (by have := h.pos_k; omega : 2 * k ≠ 0)).mp hpow
    exact_mod_cast hnat

/-- **Corollary 2.8 (Ceiling formula for `k`)**: for any digital anomaly `(x, y, B, k)` with
parameters `(t, m, n)`, `k = ⌈log_B (m * n / (m - n) ^ 2)⌉ - 1`. -/
theorem k_eq_ceil_logb_sub_one {x y B k t m n : ℕ} (h : IsDigitalAnomaly x y B k)
    (hp : IsAnomalyParam x y B k t m n) :
    (k : ℤ) = Int.ceil (Real.logb (B : ℝ) (((m * n : ℕ) : ℝ) / (((m - n : ℕ) : ℝ) ^ 2))) - 1 := by
  have hB := h.two_le_base
  obtain ⟨hlow, hhigh⟩ := base_pow_bounds_of_param h hp
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 1 < B)
  have hBk_pos : (0 : ℝ) < ((B ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  set q : ℝ := ((m * n : ℕ) : ℝ) / (((m - n : ℕ) : ℝ) ^ 2)
  have hq_pos : 0 < q := hBk_pos.trans hlow
  have hlog_low : (k : ℝ) < Real.logb (B : ℝ) q := by
    have h1 := Real.logb_lt_logb hB1 hBk_pos hlow
    have hBk_real : ((B ^ k : ℕ) : ℝ) = (B : ℝ) ^ (k : ℝ) := by
      rw [Nat.cast_pow, Real.rpow_natCast]
    rwa [hBk_real, Real.logb_rpow (by linarith) hB1.ne'] at h1
  have hlog_high : Real.logb (B : ℝ) q ≤ ((k + 1 : ℕ) : ℝ) := by
    have h1 := (Real.logb_le_logb hB1 hq_pos (hq_pos.trans_le hhigh)).mpr hhigh
    have hBk1_real : ((B ^ (k + 1) : ℕ) : ℝ) = (B : ℝ) ^ ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.rpow_natCast]
    rwa [hBk1_real, Real.logb_rpow (by linarith) hB1.ne'] at h1
  have hceil : Int.ceil (Real.logb (B : ℝ) q) = (k + 1 : ℤ) := by
    rw [Int.ceil_eq_iff]
    push_cast at hlog_high ⊢
    exact ⟨by linarith, hlog_high⟩
  omega

end Papers.arxiv_2512_06056
