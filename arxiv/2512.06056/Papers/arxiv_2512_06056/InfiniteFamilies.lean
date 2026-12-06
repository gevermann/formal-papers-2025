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

public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2512_06056.Parametrization

/-!
# Infinite Families of Coprime and Non-Coprime Digital Anomalies

This module formalizes Section 3 of Seraj (`arXiv:2512.06056v1`), completely classifying all
digital anomalies $(x, y, B, k)$ with $\gcd(x, y) = 1$ as $(s^2 + 1, s, (s^2 + 1)s, 1)$ for
$s \ge 2$, and constructing an infinite family of digital anomalies with $\gcd(x, y) = d$ for
every integer $d > 1$.

## Main declarations

- `Papers.arxiv_2512_06056.coprime_digitalAnomaly_iff`: complete classification of digital
  anomalies $(x, y, B, k)$ with `Nat.Coprime x y`.
- `Papers.arxiv_2512_06056.coprime_digitalAnomaly_injective`: injectivity of the coprime
  parametrization $s \mapsto (s^2 + 1, s, (s^2 + 1)s, 1)$.
- `Papers.arxiv_2512_06056.example_coprime_s_two`,
  `Papers.arxiv_2512_06056.example_coprime_s_three`: the first two coprime digital anomalies
  $(5, 2, 10, 1)$ and $(10, 3, 30, 1)$.
- `Papers.arxiv_2512_06056.gcd_family_isDigitalAnomaly`,
  `Papers.arxiv_2512_06056.gcd_family_gcd_eq`,
  `Papers.arxiv_2512_06056.gcd_family_injective`,
  `Papers.arxiv_2512_06056.gcd_family_infinite`: construction and infinitude of digital
  anomalies $((s^2 + d)d^2, sd, (s^2 + d)s, 1)$ with $\gcd(x, y) = d$ for every $d > 1$.
- `Papers.arxiv_2512_06056.example_gcd_two`: the smallest non-coprime family member
  $(108, 10, 135, 1)$ at $d = 2, s = 5$.

## Source correspondence

- `2.5.tex` (`\label{eqn:coprime-anomaly-param}`, Theorem 3.1): `coprime_digitalAnomaly_iff`,
  `coprime_digitalAnomaly_injective`.
- `2.5.tex` (Example 3.2): `example_coprime_s_two`, `example_coprime_s_three`.
- `2.5.tex` (`\label{thm:gcd-above-1-family}`, Theorem 3.3):
  `gcd_family_isDigitalAnomaly`, `gcd_family_gcd_eq`, `gcd_family_injective`,
  `gcd_family_infinite`.
- `2.5.tex` (Example 3.4): `example_gcd_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06056

section CoprimeHelpers

private lemma add_two_le_succ_pow {a k : ℕ} (ha : 1 ≤ a) (hk : 2 ≤ k) :
    a ^ k + 2 ≤ (a + 1) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    nlinarith
  | succ m hm ih =>
    have ha_pow : 1 ≤ a ^ m := Nat.one_le_pow m a ha
    calc a ^ (m + 1) + 2
      _ = a ^ m * a + 2 := by rw [pow_succ]
      _ ≤ (a ^ m + 2) * (a + 1) := by nlinarith
      _ ≤ (a + 1) ^ m * (a + 1) := Nat.mul_le_mul_right (a + 1) ih
      _ = (a + 1) ^ (m + 1) := (pow_succ (a + 1) m).symm

private lemma exists_pow_of_mul_eq_pow_of_coprime {a b B k : ℕ} (hk : 0 < k)
    (hcop : Nat.Coprime a b) (hmul : a * b = B ^ k) :
    ∃ u : ℕ, u ^ k = a := by
  by_cases ha0 : a = 0
  · subst ha0
    exact ⟨0, zero_pow hk.ne'⟩
  by_cases ha1 : a = 1
  · subst ha1
    exact ⟨1, one_pow k⟩
  have hB0 : B ≠ 0 := by
    rintro rfl
    rw [zero_pow hk.ne', mul_eq_zero] at hmul
    rcases hmul with rfl | rfl
    · exact ha0 rfl
    · exact ha1 ((Nat.coprime_zero_right a).mp hcop)
  have hmult_pow : ∀ (p m : ℕ), [Fact p.Prime] → multiplicity p (B ^ m) = m * multiplicity p B := by
    intro p m _
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.multiplicity_mul (pow_ne_zero m hB0) hB0, ih]
      ring
  have hdvd_val : ∀ p : ℕ, p.Prime → k ∣ padicValNat p a := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    simp only [Nat.padicValNat_def]
    by_cases hpa : p ∣ a
    · have hpb : ¬ p ∣ b := fun hpb ↦ hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hpa hpb)
      have hb0 : b ≠ 0 := fun hb0 ↦ hpb (hb0 ▸ dvd_zero p)
      have hval_b : multiplicity p b = 0 := multiplicity_eq_zero_of_not_dvd hpb
      have hval_eq : multiplicity p a = k * multiplicity p B := by
        have h1 : multiplicity p (a * b) = multiplicity p (B ^ k) :=
          congrArg (multiplicity p) hmul
        rw [Nat.multiplicity_mul ha0 hb0, hval_b, add_zero, hmult_pow p k] at h1
        exact h1
      exact ⟨multiplicity p B, hval_eq⟩
    · rw [multiplicity_eq_zero_of_not_dvd hpa]
      exact dvd_zero k
  refine ⟨∏ p ∈ a.primeFactors, p ^ (padicValNat p a / k), ?_⟩
  rw [← Finset.prod_pow]
  have hcongr : ∀ p ∈ a.primeFactors, (p ^ (padicValNat p a / k)) ^ k = p ^ padicValNat p a := by
    intro p hp
    rw [← pow_mul, Nat.div_mul_cancel (hdvd_val p (Nat.prime_of_mem_primeFactors hp))]
  rw [Finset.prod_congr rfl hcongr]
  have hprod_ne : (∏ p ∈ a.primeFactors, p ^ padicValNat p a) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hcongr_fac :
      (∏ p ∈ a.primeFactors, p ^ padicValNat p a) =
        a.factorization.prod (fun p e ↦ p ^ e) := by
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)]
  refine Nat.eq_of_factorization_eq hprod_ne ha0 fun p ↦ ?_
  rw [hcongr_fac, Nat.factorization_prod_pow_eq_self
    (fun q hq ↦ Nat.prime_of_mem_primeFactors (Nat.support_factorization a ▸ hq))]

end CoprimeHelpers

/-! ### Complete Classification of Coprime Digital Anomalies -/

/-- **Theorem 3.1 (Complete classification of coprime digital anomalies)**: a quadruple
`(x, y, B, k)` is a digital anomaly with `Nat.Coprime x y` if and only if
`(x, y, B, k) = (s ^ 2 + 1, s, (s ^ 2 + 1) * s, 1)` for some integer `s ≥ 2`. -/
theorem coprime_digitalAnomaly_iff (x y B k : ℕ) :
    (IsDigitalAnomaly x y B k ∧ Nat.Coprime x y) ↔
      ∃ s : ℕ, 2 ≤ s ∧ x = s ^ 2 + 1 ∧ y = s ∧ B = (s ^ 2 + 1) * s ∧ k = 1 := by
  constructor
  · rintro ⟨h, hcop⟩
    obtain ⟨⟨t, m, n⟩, hp, -⟩ := h.existsUnique_param
    obtain ⟨ht, hm, hn, hmn, hcop_mn, ⟨r, hr_pos, hr2, hx_eq, hy_eq, hBk_eq⟩, -, -⟩ :=
      (isAnomalyParam_iff_exists_sq x y B k t m n).mp hp
    have hcop_y2 : Nat.Coprime x (y ^ 2) := hcop.pow_right 2
    have hy2_eq : y ^ 2 = (t * (m - n) ^ 2) * n := by
      calc y ^ 2 = (r * (m - n)) ^ 2 := by rw [hy_eq]
        _ = r ^ 2 * (m - n) ^ 2 := by ring
        _ = (t * n) * (m - n) ^ 2 := by rw [hr2]
        _ = (t * (m - n) ^ 2) * n := by ring
    have hx_eq' : x = (t * (m - n) ^ 2) * m := by
      rw [hx_eq]
      ring
    have hdvd1 : t * (m - n) ^ 2 ∣ 1 := by
      rw [← hcop_y2.gcd_eq_one]
      exact Nat.dvd_gcd ⟨m, hx_eq'⟩ ⟨n, hy2_eq⟩
    have h1 : t * (m - n) ^ 2 = 1 := Nat.dvd_one.mp hdvd1
    have ht1 : t = 1 := Nat.eq_one_of_mul_eq_one_right h1
    have hmn_sq1 : (m - n) ^ 2 = 1 := Nat.eq_one_of_mul_eq_one_left h1
    have hmn1 : m - n = 1 := Nat.pow_eq_one.mp hmn_sq1 |> fun hc ↦ hc.resolve_right (by norm_num)
    have hm_eq : m = n + 1 := by omega
    have hy_r : y = r := by
      rw [hy_eq, hmn1, mul_one]
    have hn_y2 : n = y ^ 2 := by
      calc n = 1 * n := (one_mul n).symm
        _ = t * n := by rw [ht1]
        _ = r ^ 2 := hr2.symm
        _ = y ^ 2 := by rw [← hy_r]
    have hx_final : x = y ^ 2 + 1 := by
      calc x = t * m * (m - n) ^ 2 := hx_eq
        _ = 1 * (y ^ 2 + 1) * 1 ^ 2 := by rw [ht1, hm_eq, hn_y2, Nat.add_sub_cancel_left]
        _ = y ^ 2 + 1 := by ring
    have hBk_final : B ^ k = (y ^ 2 + 1) * y := by
      calc B ^ k = m * r := hBk_eq
        _ = (y ^ 2 + 1) * y := by rw [hm_eq, hn_y2, ← hy_r]
    have hy2 : 2 ≤ y := h.two_le_y
    have hcop_y : Nat.Coprime y (y ^ 2 + 1) := by
      have : Nat.Coprime (y ^ 2 + 1) y := by rwa [← hx_final]
      exact this.symm
    have hBk_comm : y * (y ^ 2 + 1) = B ^ k := by linarith
    have hk1 : k = 1 := by
      by_contra hkne
      have hk2 : 2 ≤ k := by have := h.pos_k; omega
      obtain ⟨u, hu⟩ := exists_pow_of_mul_eq_pow_of_coprime h.pos_k hcop_y hBk_comm
      obtain ⟨v, hv⟩ := exists_pow_of_mul_eq_pow_of_coprime h.pos_k hcop_y.symm
        (mul_comm y (y ^ 2 + 1) ▸ hBk_comm)
      have hu_pos : 0 < u := by
        by_contra h0
        push Not at h0
        interval_cases u
        rw [zero_pow h.pos_k.ne'] at hu
        omega
      have hu2_pos : 1 ≤ u ^ 2 := Nat.one_le_pow 2 u hu_pos
      have huv : u ^ 2 < v := by
        have hpow_lt : (u ^ 2) ^ k < v ^ k := by
          calc (u ^ 2) ^ k = (u ^ k) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm 2 k]
            _ = y ^ 2 := by rw [hu]
            _ < y ^ 2 + 1 := Nat.lt_succ_self _
            _ = v ^ k := hv.symm
        by_contra hle
        push Not at hle
        exact absurd (Nat.pow_le_pow_left hle k) hpow_lt.not_ge
      have hv_ge : u ^ 2 + 1 ≤ v := huv
      have hgap : y ^ 2 + 2 ≤ y ^ 2 + 1 := by
        calc y ^ 2 + 2 = (u ^ k) ^ 2 + 2 := by rw [hu]
          _ = (u ^ 2) ^ k + 2 := by rw [← pow_mul, ← pow_mul, mul_comm k 2]
          _ ≤ (u ^ 2 + 1) ^ k := add_two_le_succ_pow hu2_pos hk2
          _ ≤ v ^ k := Nat.pow_le_pow_left hv_ge k
          _ = y ^ 2 + 1 := hv
      omega
    have hB_final : B = (y ^ 2 + 1) * y := by
      simpa [hk1] using hBk_final
    exact ⟨y, hy2, hx_final, rfl, hB_final, hk1⟩
  · rintro ⟨s, hs, hx_eq, hy_eq, hB_eq, hk_eq⟩
    rw [hx_eq, hy_eq, hB_eq, hk_eq]
    have hcop_s : Nat.Coprime (s ^ 2 + 1) s := by
      have h1 : Nat.Coprime 1 s := Nat.coprime_one_left s
      have h2 := (Nat.coprime_add_mul_left_left 1 s s).mpr h1
      simp [sq]
    have hp :
        IsAnomalyParam ((s ^ 2 + 1) * 1 * 1) (s * 1) ((s ^ 2 + 1) * s) 1 1 (s ^ 2 + 1) (s ^ 2) := by
      rw [isAnomalyParam_iff_exists_sq]
      refine ⟨one_pos, by positivity, by positivity, Nat.lt_succ_self _, hcop_s.pow_right 2,
        ⟨s, by positivity, by ring, ?_, ?_, by ring⟩, ?_, ?_⟩
      · rw [Nat.add_sub_cancel_left]
        ring
      · rw [Nat.add_sub_cancel_left]
      · simp only [Nat.add_sub_cancel_left, one_pow, mul_one]
        nlinarith
      · simp only [Nat.sub_self, pow_zero, one_pow, mul_one, Nat.add_sub_cancel_left]
        exact Nat.one_le_pow 2 (s ^ 2 + 1) (by positivity)
    have hp' : IsAnomalyParam (s ^ 2 + 1) s ((s ^ 2 + 1) * s) 1 1 (s ^ 2 + 1) (s ^ 2) := by
      simpa only [mul_one] using hp
    have hda :=
      isDigitalAnomaly_of_param (by positivity) (by positivity) (by positivity) one_pos hp'
    exact ⟨hda, hcop_s⟩

/-- Injectivity of the coprime digital anomaly parametrization `s ↦ (s^2 + 1, s, (s^2 + 1)*s, 1)`.
-/
theorem coprime_digitalAnomaly_injective :
    Function.Injective (fun s : ℕ ↦ (s ^ 2 + 1, s, (s ^ 2 + 1) * s, 1)) := by
  intro s₁ s₂ h
  exact congrArg (fun q : ℕ × ℕ × ℕ × ℕ ↦ q.2.1) h

/-- First coprime digital anomaly `(5, 2, 10, 1)` corresponding to `s = 2`. -/
theorem example_coprime_s_two : IsDigitalAnomaly 5 2 10 1 ∧ Nat.Coprime 5 2 :=
  (coprime_digitalAnomaly_iff 5 2 10 1).mpr ⟨2, le_rfl, by norm_num, rfl, by norm_num, rfl⟩

/-- Second coprime digital anomaly `(10, 3, 30, 1)` corresponding to `s = 3`. -/
theorem example_coprime_s_three : IsDigitalAnomaly 10 3 30 1 ∧ Nat.Coprime 10 3 :=
  (coprime_digitalAnomaly_iff 10 3 30 1).mpr ⟨3, by norm_num, by norm_num, rfl, by norm_num, rfl⟩

/-! ### Infinite Families with Fixed Greatest Common Divisor `d > 1` -/

/-- **Theorem 3.3 (Digital anomaly membership for `gcd = d`)**: for every `d > 1` and every
`s ≥ d ^ 2 + 1` with `Nat.Coprime s d`, the quadruple
`((s ^ 2 + d) * d ^ 2, s * d, (s ^ 2 + d) * s, 1)` is a digital anomaly. -/
theorem gcd_family_isDigitalAnomaly {d s : ℕ} (hd : 1 < d) (hs : d ^ 2 + 1 ≤ s)
    (hcop : Nat.Coprime s d) :
    IsDigitalAnomaly ((s ^ 2 + d) * d ^ 2) (s * d) ((s ^ 2 + d) * s) 1 := by
  have hs_pos : 0 < s := by omega
  have hcop_mn : Nat.Coprime (s ^ 2 + d) (s ^ 2) := by
    rw [add_comm, Nat.coprime_add_self_left]
    exact hcop.symm.pow_right 2
  have hp :
      IsAnomalyParam ((s ^ 2 + d) * d ^ 2) (s * d) ((s ^ 2 + d) * s) 1 1 (s ^ 2 + d) (s ^ 2) := by
    rw [isAnomalyParam_iff_exists_sq]
    refine ⟨one_pos, by positivity, by positivity, by omega, hcop_mn,
      ⟨s, hs_pos, by ring, ?_, ?_, ?_⟩, ?_, ?_⟩
    · have hsub : (s ^ 2 + d) - s ^ 2 = d := Nat.add_sub_cancel_left (s ^ 2) d
      rw [hsub]
      ring
    · have hsub : (s ^ 2 + d) - s ^ 2 = d := Nat.add_sub_cancel_left (s ^ 2) d
      rw [hsub]
    · ring
    · have hsub : (s ^ 2 + d) - s ^ 2 = d := Nat.add_sub_cancel_left (s ^ 2) d
      rw [hsub, one_mul]
      have hd4 : d ^ 4 < s ^ 2 := by
        calc d ^ 4 = (d ^ 2) ^ 2 := by ring
          _ < s ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
      exact hd4
    · simp only [Nat.sub_self, pow_zero, one_pow, mul_one]
      exact Nat.mul_pos (Nat.one_le_pow 2 _ (by positivity)) (Nat.one_le_pow 4 _ (by omega))
  exact isDigitalAnomaly_of_param (by positivity) (by positivity) (by positivity) one_pos hp

/-- **Theorem 3.3 (Greatest common divisor equals `d`)**: for every `d > 1` and `s` coprime to `d`,
`Nat.gcd ((s ^ 2 + d) * d ^ 2) (s * d) = d`. -/
theorem gcd_family_gcd_eq {d s : ℕ} (hcop : Nat.Coprime s d) :
    Nat.gcd ((s ^ 2 + d) * d ^ 2) (s * d) = d := by
  have hmul : (s ^ 2 + d) * d ^ 2 = ((s ^ 2 + d) * d) * d := by ring
  rw [hmul, Nat.gcd_mul_right]
  have hcop1 : Nat.Coprime ((s ^ 2 + d) * d) s := by
    refine Nat.Coprime.mul_left ?_ hcop.symm
    rw [add_comm, sq, Nat.coprime_add_mul_left_left]
    exact hcop.symm
  rw [hcop1.gcd_eq_one, one_mul]

/-- Injectivity of the family map `s ↦ ((s ^ 2 + d) * d ^ 2, s * d, (s ^ 2 + d) * s, 1)` for
`d > 1`. -/
theorem gcd_family_injective {d : ℕ} (hd : 1 < d) :
    Function.Injective (fun s : ℕ ↦ ((s ^ 2 + d) * d ^ 2, s * d, (s ^ 2 + d) * s, 1)) := by
  intro s₁ s₂ h
  have hy := congrArg (fun q : ℕ × ℕ × ℕ × ℕ ↦ q.2.1) h
  dsimp only at hy
  exact Nat.eq_of_mul_eq_mul_right (by omega) hy

/-- **Theorem 3.3 (Infinitude for every `d > 1`)**: for every integer `d > 1`, there are
infinitely many digital anomalies `(x, y, B, k)` with `Nat.gcd x y = d`. -/
theorem gcd_family_infinite {d : ℕ} (hd : 1 < d) :
    {q : ℕ × ℕ × ℕ × ℕ |
      IsDigitalAnomaly q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ Nat.gcd q.1 q.2.1 = d}.Infinite := by
  let g : ℕ → ℕ := fun n ↦ (n + d) * d + 1
  let f : ℕ → ℕ × ℕ × ℕ × ℕ := fun s ↦ ((s ^ 2 + d) * d ^ 2, s * d, (s ^ 2 + d) * s, 1)
  have hcomp_inj : Function.Injective (f ∘ g) := by
    refine (gcd_family_injective hd).comp ?_
    intro n₁ n₂ h
    dsimp only [g] at h
    have : (n₁ + d) * d = (n₂ + d) * d := by omega
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) this
    omega
  refine Set.infinite_range_of_injective hcomp_inj |>.mono ?_
  rintro _ ⟨n, rfl⟩
  dsimp only [Function.comp_apply, f, g]
  have hs_ge : d ^ 2 + 1 ≤ (n + d) * d + 1 := by
    have : d ^ 2 ≤ (n + d) * d := by nlinarith
    omega
  have hcop : Nat.Coprime ((n + d) * d + 1) d := by
    rw [add_comm, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left d
  exact ⟨gcd_family_isDigitalAnomaly hd hs_ge hcop, gcd_family_gcd_eq hcop⟩

/-- Example 3.4: the smallest member `(108, 10, 135, 1)` of the `d = 2` family (at `s = 5`). -/
theorem example_gcd_two : IsDigitalAnomaly 108 10 135 1 ∧ Nat.gcd 108 10 = 2 := by
  have hcop : Nat.Coprime 5 2 := by decide
  have hda := gcd_family_isDigitalAnomaly (by norm_num : 1 < 2) (by norm_num : 2 ^ 2 + 1 ≤ 5) hcop
  norm_num at hda
  exact ⟨hda, by decide⟩

end Papers.arxiv_2512_06056
