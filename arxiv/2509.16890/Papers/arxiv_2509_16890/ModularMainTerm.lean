module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kavita Dhanda, Alan Haynes, Silmi Prasala,
   "Counting $2\times 2$ matrices with fixed determinant and bounded coefficients",
   arXiv:2509.16890, https://arxiv.org/abs/2509.16890, DOI:
   https://doi.org/10.1017/s0305004126101881. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16890.TruncationError

import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Main Term Divisor Summation and Asymptotic for `S_leq(n, X)`

This module evaluates the divisor-stratified main term `∑_{d ∣ n} M_d` and combines it with the
cumulative truncation error bound to establish the uniform asymptotic formula for `detLeqCount`
in Section 2 of Dhanda, Haynes, and Prasala (`arXiv:2509.16890`).

## Main declarations

* `exists_pos_abs_detLeqCount_sub_le`: for every `ε > 0`, there exists `C > 0` such that for all
  `n > 0` and `X ≥ 1`, the discrepancy
  `|(detLeqCount (n : ℤ) X : ℝ) - 48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (X : ℝ) ^ 2|`
  is at most `C * (σ_0(n) * X * (1 + log X) + n * X ^ ε)`.

## Source correspondence

* `DetsV1.5.tex`:
  * Main term divisor summation `\label{eqn.S_dSum3}` and assembly of `S_{leq}(n, X)`
    (lines 180–202): `exists_pos_abs_detLeqCount_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_16890

section MainTermDivisorSum

private lemma natAbs_le_iff_abs_le (x : ℤ) (m : ℕ) : x.natAbs ≤ m ↔ |x| ≤ (m : ℤ) := by
  rcases Int.eq_nat_or_neg x with ⟨k, rfl | rfl⟩ <;> simp

private lemma sum_Icc_inv_le_one_add_log_nat (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ ≤ 1 + Real.log (max 1 (N : ℝ)) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    rw [max_eq_right hN_real]
    have hset : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hharm : 1 + ∑ k ∈ Finset.Icc 2 N, (k : ℝ)⁻¹ = (harmonic N : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
      rw [hset, Finset.sum_insert (by simp)]
      norm_num
    rw [hset, Finset.sum_insert (by simp)]
    norm_num
    linarith [hharm, harmonic_le_one_add_log N]

private lemma sum_divisors_coprime_Icc_eq {n X e : ℕ} (hn : 0 < n) (he : e ∈ n.divisors)
    (f : ℕ → ℝ) :
    (∑ d ∈ n.divisors.filter (e ∣ ·),
      ∑ m ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)), f ((d / e) * m)) =
    ∑ k ∈ Finset.Icc 1 (X / e), f k := by
  have he_dvd_n : e ∣ n := Nat.dvd_of_mem_divisors he
  have he_pos : 0 < e := Nat.pos_of_mem_divisors he
  let S := (n.divisors.filter (e ∣ ·)).sigma fun d ↦
    (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d))
  have hsigma : (∑ s ∈ S, f ((s.1 / e) * s.2)) =
      ∑ d ∈ n.divisors.filter (e ∣ ·),
        ∑ m ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)), f ((d / e) * m) := by
    simp only [S, Finset.sum_sigma]
  rw [← hsigma]
  refine Finset.sum_bij (fun s _ ↦ (s.1 / e) * s.2) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [S, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at hs
    rcases hs with ⟨⟨⟨hd_dvd_n, _⟩, he_dvd_d⟩, ⟨hm1, hmXd⟩, _⟩
    have hd_pos : 0 < s.1 := Nat.pos_of_dvd_of_pos hd_dvd_n hn
    have hde_pos : 0 < s.1 / e := Nat.div_pos (Nat.le_of_dvd hd_pos he_dvd_d) he_pos
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hde_pos hm1, ?_⟩
    refine (Nat.le_div_iff_mul_le he_pos).mpr ?_
    calc (s.1 / e) * s.2 * e = ((s.1 / e) * e) * s.2 := by ring
      _ = s.1 * s.2 := by rw [Nat.div_mul_cancel he_dvd_d]
      _ ≤ s.1 * (X / s.1) := Nat.mul_le_mul_left _ hmXd
      _ ≤ X := Nat.mul_div_le X s.1
  · intro s₁ hs₁ s₂ hs₂ hEq
    simp only [S, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hs₁ hs₂
    have he_dvd_d₁ : e ∣ s₁.1 := hs₁.1.2
    have he_dvd_d₂ : e ∣ s₂.1 := hs₂.1.2
    have hd₁_dvd_n : s₁.1 ∣ n := hs₁.1.1.1
    have hd₂_dvd_n : s₂.1 ∣ n := hs₂.1.1.1
    have hcop₁ : Nat.Coprime s₁.2 (n / s₁.1) := hs₁.2.2
    have hcop₂ : Nat.Coprime s₂.2 (n / s₂.1) := hs₂.2.2
    have hne_eq₁ : n / e = (s₁.1 / e) * (n / s₁.1) := by
      apply Nat.eq_of_mul_eq_mul_left he_pos
      calc e * (n / e) = n := Nat.mul_div_cancel' he_dvd_n
        _ = s₁.1 * (n / s₁.1) := (Nat.mul_div_cancel' hd₁_dvd_n).symm
        _ = (e * (s₁.1 / e)) * (n / s₁.1) := by rw [Nat.mul_div_cancel' he_dvd_d₁]
        _ = e * ((s₁.1 / e) * (n / s₁.1)) := by ring
    have hne_eq₂ : n / e = (s₂.1 / e) * (n / s₂.1) := by
      apply Nat.eq_of_mul_eq_mul_left he_pos
      calc e * (n / e) = n := Nat.mul_div_cancel' he_dvd_n
        _ = s₂.1 * (n / s₂.1) := (Nat.mul_div_cancel' hd₂_dvd_n).symm
        _ = (e * (s₂.1 / e)) * (n / s₂.1) := by rw [Nat.mul_div_cancel' he_dvd_d₂]
        _ = e * ((s₂.1 / e) * (n / s₂.1)) := by ring
    have hgcd₁ : Nat.gcd ((s₁.1 / e) * s₁.2) (n / e) = s₁.1 / e := by
      rw [hne_eq₁, Nat.gcd_mul_left, hcop₁.gcd_eq_one, mul_one]
    have hgcd₂ : Nat.gcd ((s₂.1 / e) * s₂.2) (n / e) = s₂.1 / e := by
      rw [hne_eq₂, Nat.gcd_mul_left, hcop₂.gcd_eq_one, mul_one]
    have hde_eq : s₁.1 / e = s₂.1 / e := by
      rw [← hgcd₁, hEq, hgcd₂]
    have hd_eq : s₁.1 = s₂.1 := by
      calc s₁.1 = e * (s₁.1 / e) := (Nat.mul_div_cancel' he_dvd_d₁).symm
        _ = e * (s₂.1 / e) := by rw [hde_eq]
        _ = s₂.1 := Nat.mul_div_cancel' he_dvd_d₂
    have hde_pos : 0 < s₁.1 / e := by
      have : 0 < s₁.1 := Nat.pos_of_dvd_of_pos hd₁_dvd_n hn
      exact Nat.div_pos (Nat.le_of_dvd this he_dvd_d₁) he_pos
    have hm_eq : s₁.2 = s₂.2 := by
      rw [← hde_eq] at hEq
      exact Nat.eq_of_mul_eq_mul_left hde_pos hEq
    rcases s₁ with ⟨d₁, m₁⟩
    rcases s₂ with ⟨d₂, m₂⟩
    dsimp only at hd_eq hm_eq
    subst hd_eq hm_eq
    rfl
  · intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkXe⟩
    set g : ℕ := Nat.gcd k (n / e)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hk1
    have hg_dvd_k : g ∣ k := Nat.gcd_dvd_left k (n / e)
    have hg_dvd_ne : g ∣ n / e := Nat.gcd_dvd_right k (n / e)
    set d : ℕ := e * g
    set m : ℕ := k / g
    have hd_dvd_n : d ∣ n := by
      calc d = e * g := rfl
        _ ∣ e * (n / e) := Nat.mul_dvd_mul_left e hg_dvd_ne
        _ = n := Nat.mul_div_cancel' he_dvd_n
    have hde_eq : d / e = g := Nat.mul_div_right g he_pos
    have hnd_eq : n / d = (n / e) / g := (Nat.div_div_eq_div_mul n e g).symm
    have hcop : Nat.Coprime m (n / d) := by
      rw [hnd_eq]
      exact Nat.coprime_div_gcd_div_gcd hg_pos
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hk1 hg_dvd_k) hg_pos
    have hd_pos : 0 < d := Nat.mul_pos he_pos hg_pos
    have hmXd : m ≤ X / d := by
      refine (Nat.le_div_iff_mul_le hd_pos).mpr ?_
      calc m * d = e * (g * m) := by dsimp [d]; ring
        _ = e * k := by rw [Nat.mul_div_cancel' hg_dvd_k]
        _ ≤ e * (X / e) := Nat.mul_le_mul_left e hkXe
        _ ≤ X := Nat.mul_div_le X e
    refine ⟨⟨d, m⟩, ?_, ?_⟩
    · simp only [S, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      exact ⟨⟨⟨hd_dvd_n, hn.ne'⟩, dvd_mul_right e g⟩, ⟨hm1, hmXd⟩, hcop⟩
    · simp only [hde_eq]
      exact Nat.mul_div_cancel' hg_dvd_k
  · intro _ _
    rfl

private lemma abs_sum_innerMain_sub_le {n X : ℕ} (hn : 0 < n) (hX : 1 ≤ X) :
    |(∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
        ∑ a_e ∈ aeFinset X d e q_d, ((innerMainFinset n d e q_d a_e).card : ℝ)) -
      48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (X : ℝ) ^ 2| ≤
    42 * (ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ)) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX_one : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX_nonneg : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_one
  have hinner_qd : ∀ d ∈ n.divisors, ∀ e ∈ d.divisors, ∀ q_d ∈ qdFinset n X d,
      |(∑ a_e ∈ aeFinset X d e q_d, ((innerMainFinset n d e q_d a_e).card : ℝ)) -
        4 * (X : ℝ) * (((d / e) * q_d.natAbs).totient : ℝ) /
          (((d / e) * q_d.natAbs : ℕ) : ℝ)| ≤
      6 * (e : ℝ) * (2 : ℝ) ^ (((d / e) * q_d.natAbs).primeFactors.card) +
        (if q_d.natAbs = 1 ∧ d ≤ X then 3 * (X : ℝ) * (e : ℝ)⁻¹ else 0) := by
    intro d hd e he q_d hqd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have he_pos : 0 < e := Nat.pos_of_mem_divisors he
    have he_real_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
    have hd'_pos : 0 < d / e := Nat.div_pos (Nat.divisor_le he) he_pos
    rw [mem_qdFinset] at hqd
    rcases hqd with ⟨hqd_abs, hqd_ne, hqd_gcd⟩
    set Q : ℕ := q_d.natAbs
    have hQ_pos : 0 < Q := Int.natAbs_pos.mpr hqd_ne
    set m : ℕ := (d / e) * Q
    have hm_pos : 0 < m := Nat.mul_pos hd'_pos hQ_pos
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hae_card : ((aeFinset X d e q_d).card : ℝ) =
        (coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) := by
      rw [aeFinset_def, coprimeIccCount_def]
    have hcop_est := abs_coprimeIccCount_sub_le hm_pos (Nat.cast_nonneg (X / e))
    have htot_le_one : (m.totient : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_real_pos]
      exact_mod_cast Nat.totient_le m
    have hXe_diff : |2 * (e : ℝ) * (2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)) -
        4 * (X : ℝ) * (m.totient : ℝ) / (m : ℝ)| ≤ 4 * (e : ℝ) := by
      have hlo : ((X / e : ℕ) : ℝ) ≤ (X : ℝ) / (e : ℝ) := by
        rw [le_div_iff₀ he_real_pos]
        exact_mod_cast Nat.div_mul_le_self X e
      have hhi : (X : ℝ) / (e : ℝ) ≤ ((X / e : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ he_real_pos]
        have hlt : X < (X / e + 1) * e := by
          linarith [Nat.lt_div_mul_add (a := X) (b := e) he_pos, Nat.add_one_mul (X / e) e]
        have hlt_real : (X : ℝ) ≤ (((X / e + 1) * e : ℕ) : ℝ) := by exact_mod_cast hlt.le
        push_cast at hlt_real
        exact hlt_real
      have he_mul_eq : (e : ℝ) * ((X : ℝ) / (e : ℝ)) = (X : ℝ) :=
        mul_div_cancel₀ _ he_real_pos.ne'
      have hfact : 2 * (e : ℝ) * (2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)) -
          4 * (X : ℝ) * (m.totient : ℝ) / (m : ℝ) =
          -(4 * (e : ℝ) * ((X : ℝ) / (e : ℝ) - ((X / e : ℕ) : ℝ)) *
            ((m.totient : ℝ) / (m : ℝ))) := by
        calc _ = 4 * (e : ℝ) * ((X / e : ℕ) : ℝ) * ((m.totient : ℝ) / (m : ℝ)) -
              4 * ((e : ℝ) * ((X : ℝ) / (e : ℝ))) * ((m.totient : ℝ) / (m : ℝ)) := by
                rw [he_mul_eq]; ring
          _ = -(4 * (e : ℝ) * ((X : ℝ) / (e : ℝ) - ((X / e : ℕ) : ℝ)) *
                ((m.totient : ℝ) / (m : ℝ))) := by ring
      rw [hfact, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by positivity),
        abs_of_nonneg (by linarith), abs_of_nonneg (by positivity)]
      have hdiff1 : (X : ℝ) / (e : ℝ) - ((X / e : ℕ) : ℝ) ≤ 1 := sub_le_iff_le_add'.mpr hhi
      calc 4 * (e : ℝ) * ((X : ℝ) / (e : ℝ) - ((X / e : ℕ) : ℝ)) * ((m.totient : ℝ) / (m : ℝ))
          ≤ (4 * (e : ℝ) * 1) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdiff1 (by positivity))
              htot_le_one (by positivity) (by positivity)
        _ = 4 * (e : ℝ) := by ring
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m.primeFactors.card :=
      one_le_pow₀ (by norm_num)
    by_cases hQ1 : Q = 1
    · have hinner_each : ∀ a_e ∈ aeFinset X d e q_d,
          ((innerMainFinset n d e q_d a_e).card : ℝ) = 2 * (e : ℝ) + 1 := by
        intro a_e _
        exact_mod_cast card_innerMainFinset_eq_two_mul_add_one hQ1
      have hsum_eq : (∑ a_e ∈ aeFinset X d e q_d, ((innerMainFinset n d e q_d a_e).card : ℝ)) =
          2 * (e : ℝ) * (coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) +
            (coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) := by
        rw [Finset.sum_congr rfl hinner_each, Finset.sum_const, nsmul_eq_mul, hae_card]
        ring
      have hdX : d ≤ X := by
        have h1 := (natAbs_le_iff_abs_le q_d (X / d)).mpr hqd_abs
        have h2 : 1 ≤ X / d := by omega
        linarith [(Nat.le_div_iff_mul_le hd_pos).mp h2]
      have heX : e ≤ X := (Nat.divisor_le he).trans hdX
      have hXe1 : 1 ≤ X / e := (Nat.le_div_iff_mul_le he_pos).mpr (by omega)
      have hcop_le : (coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) ≤
          3 * (X : ℝ) * (e : ℝ)⁻¹ := by
        have hsub : aeFinset X d e q_d ⊆
            Finset.Icc (-((X / e : ℕ) : ℤ)) ((X / e : ℕ) : ℤ) := by
          intro a_e hae
          rw [mem_aeFinset] at hae
          exact Finset.mem_Icc.mpr (abs_le.mp hae.1)
        have hcard1 : (aeFinset X d e q_d).card ≤ 2 * (X / e) + 1 := by
          calc (aeFinset X d e q_d).card
              ≤ (Finset.Icc (-((X / e : ℕ) : ℤ)) ((X / e : ℕ) : ℤ)).card :=
                Finset.card_le_card hsub
            _ = 2 * (X / e) + 1 := by rw [Int.card_Icc]; omega
        calc (coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ)
            = ((aeFinset X d e q_d).card : ℝ) := hae_card.symm
          _ ≤ ((2 * (X / e) + 1 : ℕ) : ℝ) := by exact_mod_cast hcard1
          _ ≤ 3 * ((X / e : ℕ) : ℝ) := by
              exact_mod_cast (show 2 * (X / e) + 1 ≤ 3 * (X / e) by omega)
          _ ≤ 3 * (X : ℝ) * (e : ℝ)⁻¹ := by
              have : ((X / e : ℕ) : ℝ) ≤ (X : ℝ) * (e : ℝ)⁻¹ := by
                rw [← div_eq_mul_inv, le_div_iff₀ he_real_pos]
                exact_mod_cast Nat.div_mul_le_self X e
              linarith
      simp only [hQ1, hdX, and_self, ↓reduceIte]
      rw [hsum_eq]
      have hsplit : 2 * (e : ℝ) * (coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) +
          (coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) -
          4 * (X : ℝ) * (m.totient : ℝ) / (m : ℝ) =
          2 * (e : ℝ) * ((coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) -
            2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)) +
          (2 * (e : ℝ) * (2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)) -
            4 * (X : ℝ) * (m.totient : ℝ) / (m : ℝ)) +
          (coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) := by ring
      rw [hsplit]
      have htri : |2 * (e : ℝ) * ((coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) -
          2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)) +
        (2 * (e : ℝ) * (2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)) -
          4 * (X : ℝ) * (m.totient : ℝ) / (m : ℝ)) +
        (coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ)| ≤
        2 * (e : ℝ) * |(coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) -
          2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)| +
        |2 * (e : ℝ) * (2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)) -
          4 * (X : ℝ) * (m.totient : ℝ) / (m : ℝ)| +
        |(coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ)| := by
        have h1 := abs_add_le
          (2 * (e : ℝ) * ((coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) -
            2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)) +
            (2 * (e : ℝ) * (2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)) -
              4 * (X : ℝ) * (m.totient : ℝ) / (m : ℝ)))
          (coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ)
        have h2 := abs_add_le
          (2 * (e : ℝ) * ((coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) -
            2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)))
          (2 * (e : ℝ) * (2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)) -
            4 * (X : ℝ) * (m.totient : ℝ) / (m : ℝ))
        have h2e_nn : (0 : ℝ) ≤ 2 * (e : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg e)
        rw [abs_mul, abs_of_nonneg h2e_nn] at h2
        linarith
      have h1 : 2 * (e : ℝ) * |(coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) -
          2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)| ≤
          2 * (e : ℝ) * (2 : ℝ) ^ m.primeFactors.card :=
        mul_le_mul_of_nonneg_left hcop_est (by positivity)
      have h2 : 4 * (e : ℝ) ≤ 4 * (e : ℝ) * (2 : ℝ) ^ m.primeFactors.card := by nlinarith
      have h3 : |(coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ)| ≤
          3 * (X : ℝ) * (e : ℝ)⁻¹ := by
        rwa [abs_of_nonneg (Nat.cast_nonneg _)]
      linarith
    · have hQ2 : 2 ≤ Q := by omega
      have hinner_each : ∀ a_e ∈ aeFinset X d e q_d,
          ((innerMainFinset n d e q_d a_e).card : ℝ) = 2 * (e : ℝ) := by
        intro a_e hae
        exact_mod_cast card_innerMainFinset_eq_two_mul hQ2 hqd_gcd (mem_aeFinset.mp hae).2
      have hsum_eq : (∑ a_e ∈ aeFinset X d e q_d, ((innerMainFinset n d e q_d a_e).card : ℝ)) =
          2 * (e : ℝ) * (coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) := by
        rw [Finset.sum_congr rfl hinner_each, Finset.sum_const, nsmul_eq_mul, hae_card]
        ring
      simp only [hQ1, false_and, ↓reduceIte, add_zero]
      rw [hsum_eq]
      have hsplit : 2 * (e : ℝ) * (coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) -
          4 * (X : ℝ) * (m.totient : ℝ) / (m : ℝ) =
          2 * (e : ℝ) * ((coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) -
            2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)) +
          (2 * (e : ℝ) * (2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)) -
            4 * (X : ℝ) * (m.totient : ℝ) / (m : ℝ)) := by ring
      rw [hsplit]
      have htri := abs_add_le
        (2 * (e : ℝ) * ((coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) -
          2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)))
        (2 * (e : ℝ) * (2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)) -
          4 * (X : ℝ) * (m.totient : ℝ) / (m : ℝ))
      have h2e_nn : (0 : ℝ) ≤ 2 * (e : ℝ) := mul_nonneg (by norm_num) (Nat.cast_nonneg e)
      rw [abs_mul, abs_of_nonneg h2e_nn] at htri
      have h1 : 2 * (e : ℝ) * |(coprimeIccCount m ((X / e : ℕ) : ℝ) : ℝ) -
          2 * ((X / e : ℕ) : ℝ) * (m.totient : ℝ) / (m : ℝ)| ≤
          2 * (e : ℝ) * (2 : ℝ) ^ m.primeFactors.card :=
        mul_le_mul_of_nonneg_left hcop_est (by positivity)
      have h2 : 4 * (e : ℝ) ≤ 4 * (e : ℝ) * (2 : ℝ) ^ m.primeFactors.card := by nlinarith
      linarith
  have hqd_sum_natAbs : ∀ (d : ℕ) (g : ℕ → ℝ),
      (∑ q_d ∈ qdFinset n X d, g q_d.natAbs) =
        2 * ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)), g r := by
    intro d g
    let posSet := (qdFinset n X d).filter fun q_d : ℤ ↦ 0 < q_d
    let negSet := (qdFinset n X d).filter fun q_d : ℤ ↦ ¬ (0 < q_d)
    have hsplit_qd : (∑ q_d ∈ qdFinset n X d, g q_d.natAbs) =
        (∑ q_d ∈ posSet, g q_d.natAbs) + (∑ q_d ∈ negSet, g q_d.natAbs) :=
      (Finset.sum_filter_add_sum_filter_not (qdFinset n X d) (fun q_d : ℤ ↦ 0 < q_d) _).symm
    have hpos_bij : (∑ q_d ∈ posSet, g q_d.natAbs) =
        ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)), g r := by
      refine Finset.sum_bij (fun q_d _ ↦ q_d.natAbs) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro q_d hq
        simp only [posSet, Finset.mem_filter, mem_qdFinset, Finset.mem_Icc] at hq ⊢
        have hle : q_d.natAbs ≤ X / d := (natAbs_le_iff_abs_le _ _).mpr hq.1.1
        have hgcd := hq.1.2.2
        simp only [Int.gcd, Int.natAbs_natCast, Nat.Coprime] at hgcd ⊢
        exact ⟨⟨Int.natAbs_pos.mpr hq.1.2.1, hle⟩, hgcd⟩
      · intro q₁ hq₁ q₂ hq₂ hEq
        simp only [posSet, Finset.mem_filter] at hq₁ hq₂
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_Icc] at hr
        refine ⟨(r : ℤ), ?_, by simp⟩
        simp only [posSet, Finset.mem_filter, mem_qdFinset]
        have habs_r : |(r : ℤ)| ≤ ((X / d : ℕ) : ℤ) :=
          (natAbs_le_iff_abs_le (r : ℤ) (X / d)).mp (by simpa using hr.1.2)
        have hgcd : Int.gcd (r : ℤ) ((n / d : ℕ) : ℤ) = 1 := by
          simp only [Int.gcd, Int.natAbs_natCast]
          exact hr.2
        exact ⟨⟨habs_r, by omega, hgcd⟩, by omega⟩
    have hneg_bij : (∑ q_d ∈ negSet, g q_d.natAbs) =
        ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)), g r := by
      refine Finset.sum_bij (fun q_d _ ↦ q_d.natAbs) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro q_d hq
        simp only [negSet, Finset.mem_filter, mem_qdFinset, Finset.mem_Icc] at hq ⊢
        have hle : q_d.natAbs ≤ X / d := (natAbs_le_iff_abs_le _ _).mpr hq.1.1
        have hgcd := hq.1.2.2
        simp only [Int.gcd, Int.natAbs_natCast, Nat.Coprime] at hgcd ⊢
        exact ⟨⟨Int.natAbs_pos.mpr hq.1.2.1, hle⟩, hgcd⟩
      · intro q₁ hq₁ q₂ hq₂ hEq
        simp only [negSet, Finset.mem_filter, mem_qdFinset] at hq₁ hq₂
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_Icc] at hr
        refine ⟨-(r : ℤ), ?_, by norm_num⟩
        simp only [negSet, Finset.mem_filter, mem_qdFinset]
        have habs_r : |-(r : ℤ)| ≤ ((X / d : ℕ) : ℤ) :=
          (natAbs_le_iff_abs_le (-(r : ℤ)) (X / d)).mp (by simpa using hr.1.2)
        have hgcd : Int.gcd (-(r : ℤ)) ((n / d : ℕ) : ℤ) = 1 := by
          simp only [Int.gcd, Int.natAbs_neg, Int.natAbs_natCast]
          exact hr.2
        exact ⟨⟨habs_r, by omega, hgcd⟩, by omega⟩
    rw [hsplit_qd, hpos_bij, hneg_bij]
    ring
  have hmain_triple :
      (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
        4 * (X : ℝ) * (((d / e) * q_d.natAbs).totient : ℝ) /
          (((d / e) * q_d.natAbs : ℕ) : ℝ)) =
      8 * (X : ℝ) * ∑ e ∈ n.divisors, totientRatioSum (X / e) := by
    have hfactor : ∀ (d e r : ℕ),
        4 * (X : ℝ) * (((d / e) * r).totient : ℝ) / (((d / e) * r : ℕ) : ℝ) =
        4 * (X : ℝ) * ((((d / e) * r).totient : ℝ) / (((d / e) * r : ℕ) : ℝ)) := fun _ _ _ ↦ by
      ring
    have hqd_step : ∀ d ∈ n.divisors, ∀ e ∈ d.divisors,
        (∑ q_d ∈ qdFinset n X d,
          4 * (X : ℝ) * (((d / e) * q_d.natAbs).totient : ℝ) /
            (((d / e) * q_d.natAbs : ℕ) : ℝ)) =
        2 * (4 * (X : ℝ) * ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
          (((d / e) * r).totient : ℝ) / (((d / e) * r : ℕ) : ℝ)) := by
      intro d _ e _
      rw [hqd_sum_natAbs d (fun r ↦ 4 * (X : ℝ) * (((d / e) * r).totient : ℝ) /
        (((d / e) * r : ℕ) : ℝ))]
      congr 1
      simp_rw [hfactor, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun e he ↦ hqd_step d hd e he]
    have hswap :
        (∑ d ∈ n.divisors, ∑ e ∈ d.divisors,
          2 * (4 * (X : ℝ) * ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
            (((d / e) * r).totient : ℝ) / (((d / e) * r : ℕ) : ℝ))) =
        8 * (X : ℝ) * ∑ e ∈ n.divisors,
          ∑ d ∈ n.divisors.filter (e ∣ ·),
            ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
              (((d / e) * r).totient : ℝ) / (((d / e) * r : ℕ) : ℝ) := by
      have hexpand : ∀ d ∈ n.divisors,
          (∑ e ∈ d.divisors,
            ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
              (((d / e) * r).totient : ℝ) / (((d / e) * r : ℕ) : ℝ)) =
          ∑ e ∈ n.divisors, if e ∣ d then
            ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
              (((d / e) * r).totient : ℝ) / (((d / e) * r : ℕ) : ℝ) else 0 := by
        intro d hd
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext e
        simp only [Nat.mem_divisors, Finset.mem_filter]
        have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        exact ⟨fun ⟨hed, _⟩ ↦ ⟨⟨hed.trans hd_dvd, hn.ne'⟩, hed⟩,
          fun ⟨_, hed⟩ ↦ ⟨hed, hd_pos.ne'⟩⟩
      calc (∑ d ∈ n.divisors, ∑ e ∈ d.divisors,
              2 * (4 * (X : ℝ) * ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
                (((d / e) * r).totient : ℝ) / (((d / e) * r : ℕ) : ℝ)))
          = 8 * (X : ℝ) * ∑ d ∈ n.divisors, ∑ e ∈ d.divisors,
              ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
                (((d / e) * r).totient : ℝ) / (((d / e) * r : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ by ring
        _ = 8 * (X : ℝ) * ∑ d ∈ n.divisors, ∑ e ∈ n.divisors, if e ∣ d then
              ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
                (((d / e) * r).totient : ℝ) / (((d / e) * r : ℕ) : ℝ) else 0 := by
            congr 1
            exact Finset.sum_congr rfl hexpand
        _ = 8 * (X : ℝ) * ∑ e ∈ n.divisors, ∑ d ∈ n.divisors, if e ∣ d then
              ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
                (((d / e) * r).totient : ℝ) / (((d / e) * r : ℕ) : ℝ) else 0 := by
            rw [Finset.sum_comm]
        _ = 8 * (X : ℝ) * ∑ e ∈ n.divisors, ∑ d ∈ n.divisors.filter (e ∣ ·),
              ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
                (((d / e) * r).totient : ℝ) / (((d / e) * r : ℕ) : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [← Finset.sum_filter]
    have htot_eq : ∀ N : ℕ,
        (∑ k ∈ Finset.Icc 1 N, (k.totient : ℝ) / (k : ℝ)) = totientRatioSum N := by
      intro N
      induction N with
      | zero => norm_num
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ih, totientRatioSum_succ]
    rw [hswap]
    congr 1
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [sum_divisors_coprime_Icc_eq hn he (fun k ↦ (k.totient : ℝ) / (k : ℝ)), htot_eq]
  have hmain_asymp :
      |8 * (X : ℝ) * (∑ e ∈ n.divisors, totientRatioSum (X / e)) -
        48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (X : ℝ) ^ 2| ≤
      24 * (ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ)) := by
    have hrec_eq : 48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (X : ℝ) ^ 2 =
        8 * (X : ℝ) * ∑ e ∈ n.divisors, (6 / Real.pi ^ 2 * ((X : ℝ) / (e : ℝ))) := by
      rw [Nat.reciprocalDivisorSum_def, Finset.mul_sum, Finset.sum_div, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      ring
    have hdiff_factor : 8 * (X : ℝ) * (∑ e ∈ n.divisors, totientRatioSum (X / e)) -
        8 * (X : ℝ) * (∑ e ∈ n.divisors, (6 / Real.pi ^ 2 * ((X : ℝ) / (e : ℝ)))) =
        8 * (X : ℝ) * ∑ e ∈ n.divisors,
          (totientRatioSum (X / e) - 6 / Real.pi ^ 2 * ((X : ℝ) / (e : ℝ))) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
    rw [hrec_eq, hdiff_factor, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
    have he_bound : ∀ e ∈ n.divisors,
        |totientRatioSum (X / e) - 6 / Real.pi ^ 2 * ((X : ℝ) / (e : ℝ))| ≤
          3 * (1 + Real.log (X : ℝ)) := by
      intro e he
      have he_pos : 0 < e := Nat.pos_of_mem_divisors he
      have he_real1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_pos
      have he_real_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
      have hfloor_eq : ⌊(X : ℝ) / (e : ℝ)⌋₊ = X / e := by
        rw [Nat.floor_eq_iff (by positivity)]
        constructor
        · rw [le_div_iff₀ he_real_pos]
          exact_mod_cast Nat.div_mul_le_self X e
        · rw [div_lt_iff₀ he_real_pos]
          have hlt : X < (X / e + 1) * e := by
            linarith [Nat.lt_div_mul_add (a := X) (b := e) he_pos, Nat.add_one_mul (X / e) e]
          have hlt_real : (X : ℝ) < (((X / e + 1) * e : ℕ) : ℝ) := by exact_mod_cast hlt
          push_cast at hlt_real
          exact hlt_real
      have hY_nn : 0 ≤ (X : ℝ) / (e : ℝ) := by positivity
      have htot := abs_totientRatioSum_natFloor_sub_le_of_nonneg hY_nn
      rw [hfloor_eq] at htot
      have hmax_le : max 1 ((X : ℝ) / (e : ℝ)) ≤ (X : ℝ) :=
        max_le hX_one (div_le_self hX_pos.le he_real1)
      have hlog_le : Real.log (max 1 ((X : ℝ) / (e : ℝ))) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by positivity) hmax_le
      linarith
    calc 8 * (X : ℝ) * ∑ e ∈ n.divisors,
            |totientRatioSum (X / e) - 6 / Real.pi ^ 2 * ((X : ℝ) / (e : ℝ))|
        ≤ 8 * (X : ℝ) * ∑ _e ∈ n.divisors, (3 * (1 + Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum he_bound) (by positivity)
      _ = 8 * (X : ℝ) * ((ArithmeticFunction.sigma 0 n : ℝ) * (3 * (1 + Real.log (X : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ArithmeticFunction.sigma_zero_apply]
      _ = 24 * (ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ)) := by ring
  have herr_omega :
      (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
        6 * (e : ℝ) * (2 : ℝ) ^ (((d / e) * q_d.natAbs).primeFactors.card)) ≤
      12 * (ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ)) := by
    have hfactor : ∀ (d e r : ℕ),
        6 * (e : ℝ) * (2 : ℝ) ^ (((d / e) * r).primeFactors.card) =
        6 * ((e : ℝ) * (2 : ℝ) ^ (((d / e) * r).primeFactors.card)) := fun _ _ _ ↦ by ring
    have hqd_step : ∀ d ∈ n.divisors, ∀ e ∈ d.divisors,
        (∑ q_d ∈ qdFinset n X d,
          6 * (e : ℝ) * (2 : ℝ) ^ (((d / e) * q_d.natAbs).primeFactors.card)) =
        2 * (6 * ((e : ℝ) * ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
          (2 : ℝ) ^ (((d / e) * r).primeFactors.card))) := by
      intro d _ e _
      rw [hqd_sum_natAbs d (fun r ↦ 6 * (e : ℝ) * (2 : ℝ) ^ (((d / e) * r).primeFactors.card))]
      congr 1
      simp_rw [hfactor, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun e he ↦ hqd_step d hd e he]
    have hswap :
        (∑ d ∈ n.divisors, ∑ e ∈ d.divisors,
          2 * (6 * ((e : ℝ) * ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
            (2 : ℝ) ^ (((d / e) * r).primeFactors.card)))) =
        12 * ∑ e ∈ n.divisors, (e : ℝ) *
          ∑ d ∈ n.divisors.filter (e ∣ ·),
            ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
              (2 : ℝ) ^ (((d / e) * r).primeFactors.card) := by
      have hexpand : ∀ d ∈ n.divisors,
          (∑ e ∈ d.divisors, (e : ℝ) *
            ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
              (2 : ℝ) ^ (((d / e) * r).primeFactors.card)) =
          ∑ e ∈ n.divisors, if e ∣ d then (e : ℝ) *
            ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
              (2 : ℝ) ^ (((d / e) * r).primeFactors.card) else 0 := by
        intro d hd
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext e
        simp only [Nat.mem_divisors, Finset.mem_filter]
        have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        exact ⟨fun ⟨hed, _⟩ ↦ ⟨⟨hed.trans hd_dvd, hn.ne'⟩, hed⟩,
          fun ⟨_, hed⟩ ↦ ⟨hed, hd_pos.ne'⟩⟩
      calc (∑ d ∈ n.divisors, ∑ e ∈ d.divisors,
              2 * (6 * ((e : ℝ) * ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
                (2 : ℝ) ^ (((d / e) * r).primeFactors.card))))
          = 12 * ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, (e : ℝ) *
              ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
                (2 : ℝ) ^ (((d / e) * r).primeFactors.card) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ ↦ by ring
        _ = 12 * ∑ d ∈ n.divisors, ∑ e ∈ n.divisors, if e ∣ d then (e : ℝ) *
              ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
                (2 : ℝ) ^ (((d / e) * r).primeFactors.card) else 0 := by
            congr 1
            exact Finset.sum_congr rfl hexpand
        _ = 12 * ∑ e ∈ n.divisors, ∑ d ∈ n.divisors, if e ∣ d then (e : ℝ) *
              ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
                (2 : ℝ) ^ (((d / e) * r).primeFactors.card) else 0 := by
            rw [Finset.sum_comm]
        _ = 12 * ∑ e ∈ n.divisors, (e : ℝ) *
              ∑ d ∈ n.divisors.filter (e ∣ ·),
                ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
                  (2 : ℝ) ^ (((d / e) * r).primeFactors.card) := by
            congr 1
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [← Finset.sum_filter, Finset.mul_sum]
    rw [hswap]
    have he_bound : ∀ e ∈ n.divisors,
        (e : ℝ) * (∑ d ∈ n.divisors.filter (e ∣ ·),
          ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
            (2 : ℝ) ^ (((d / e) * r).primeFactors.card)) ≤
        (X : ℝ) * (1 + Real.log (X : ℝ)) := by
      intro e he
      have he_pos : 0 < e := Nat.pos_of_mem_divisors he
      have he_real1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_pos
      have he_real_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he_pos
      rw [sum_divisors_coprime_Icc_eq hn he (fun k ↦ (2 : ℝ) ^ k.primeFactors.card)]
      have hfloor_eq : ⌊(X : ℝ) / (e : ℝ)⌋₊ = X / e := by
        rw [Nat.floor_eq_iff (by positivity)]
        constructor
        · rw [le_div_iff₀ he_real_pos]
          exact_mod_cast Nat.div_mul_le_self X e
        · rw [div_lt_iff₀ he_real_pos]
          have hlt : X < (X / e + 1) * e := by
            linarith [Nat.lt_div_mul_add (a := X) (b := e) he_pos, Nat.add_one_mul (X / e) e]
          have hlt_real : (X : ℝ) < (((X / e + 1) * e : ℕ) : ℝ) := by exact_mod_cast hlt
          push_cast at hlt_real
          exact hlt_real
      have hY_nn : 0 ≤ (X : ℝ) / (e : ℝ) := by positivity
      have hsum2 := sum_Icc_natFloor_two_pow_card_primeFactors_le hY_nn
      rw [hfloor_eq] at hsum2
      have hmax_le : max 1 ((X : ℝ) / (e : ℝ)) ≤ (X : ℝ) :=
        max_le hX_one (div_le_self hX_pos.le he_real1)
      have hlog_le : Real.log (max 1 ((X : ℝ) / (e : ℝ))) ≤ Real.log (X : ℝ) :=
        Real.log_le_log (by positivity) hmax_le
      calc (e : ℝ) * ∑ k ∈ Finset.Icc 1 (X / e), (2 : ℝ) ^ k.primeFactors.card
          ≤ (e : ℝ) * (((X : ℝ) / (e : ℝ)) * (1 + Real.log (max 1 ((X : ℝ) / (e : ℝ))))) :=
            mul_le_mul_of_nonneg_left hsum2 (Nat.cast_nonneg e)
        _ = (X : ℝ) * (1 + Real.log (max 1 ((X : ℝ) / (e : ℝ)))) := by
            have he_mul : (e : ℝ) * ((X : ℝ) / (e : ℝ)) = (X : ℝ) :=
              mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr he_pos.ne')
            calc _ = ((e : ℝ) * ((X : ℝ) / (e : ℝ))) *
                  (1 + Real.log (max 1 ((X : ℝ) / (e : ℝ)))) := by ring
              _ = (X : ℝ) * (1 + Real.log (max 1 ((X : ℝ) / (e : ℝ)))) := by rw [he_mul]
        _ ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hX_pos.le
    calc 12 * ∑ e ∈ n.divisors, (e : ℝ) *
            ∑ d ∈ n.divisors.filter (e ∣ ·),
              ∑ r ∈ (Finset.Icc 1 (X / d)).filter (Nat.Coprime · (n / d)),
                (2 : ℝ) ^ (((d / e) * r).primeFactors.card)
        ≤ 12 * ∑ _e ∈ n.divisors, ((X : ℝ) * (1 + Real.log (X : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum he_bound) (by norm_num)
      _ = 12 * ((ArithmeticFunction.sigma 0 n : ℝ) * ((X : ℝ) * (1 + Real.log (X : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ArithmeticFunction.sigma_zero_apply]
      _ = 12 * (ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ)) := by ring
  have herr_q1 :
      (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
        if q_d.natAbs = 1 ∧ d ≤ X then 3 * (X : ℝ) * (e : ℝ)⁻¹ else 0) ≤
      6 * (ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ)) := by
    let q1Set : Finset ℤ := {1, -1}
    have hq1_card : (q1Set.card : ℝ) ≤ 2 := by
      have : q1Set.card ≤ 2 := Finset.card_insert_le _ _
      exact_mod_cast this
    have hqd_le : ∀ d ∈ n.divisors, ∀ e ∈ d.divisors,
        (∑ q_d ∈ qdFinset n X d,
          if q_d.natAbs = 1 ∧ d ≤ X then 3 * (X : ℝ) * (e : ℝ)⁻¹ else 0) ≤
        if d ≤ X then 6 * (X : ℝ) * (e : ℝ)⁻¹ else 0 := by
      intro d _ e _
      calc (∑ q_d ∈ qdFinset n X d,
            if q_d.natAbs = 1 ∧ d ≤ X then 3 * (X : ℝ) * (e : ℝ)⁻¹ else 0)
          ≤ ∑ q_d ∈ q1Set ∪ qdFinset n X d,
              if q_d.natAbs = 1 ∧ d ≤ X then 3 * (X : ℝ) * (e : ℝ)⁻¹ else 0 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ ↦ ?_
            split_ifs <;> positivity
        _ = ∑ _q_d ∈ q1Set,
              if d ≤ X then 3 * (X : ℝ) * (e : ℝ)⁻¹ else 0 := by
            rw [← Finset.sum_subset Finset.subset_union_left]
            · refine Finset.sum_congr rfl fun q_d hq_pair ↦ ?_
              simp only [q1Set, Finset.mem_insert, Finset.mem_singleton] at hq_pair
              have hQ1 : q_d.natAbs = 1 := by
                rcases hq_pair with rfl | rfl <;> simp
              simp [hQ1]
            · intro q_d _ hnot_pair
              split_ifs with hcond
              · exfalso
                apply hnot_pair
                simp only [q1Set, Finset.mem_insert, Finset.mem_singleton]
                exact Int.natAbs_eq_iff.mp hcond.1
              · rfl
        _ ≤ if d ≤ X then 6 * (X : ℝ) * (e : ℝ)⁻¹ else 0 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            split_ifs with hdX
            · nlinarith [hq1_card, show (0 : ℝ) ≤ 3 * (X : ℝ) * (e : ℝ)⁻¹ by positivity]
            · norm_num
    have hd_le : ∀ d ∈ n.divisors,
        (∑ e ∈ d.divisors, if d ≤ X then 6 * (X : ℝ) * (e : ℝ)⁻¹ else 0) ≤
        6 * (X : ℝ) * (1 + Real.log (X : ℝ)) := by
      intro d _
      by_cases hdX : d ≤ X
      · simp only [hdX, ↓reduceIte, ← Finset.mul_sum]
        have hsub : d.divisors ⊆ Finset.Icc 1 X := fun e he ↦
          Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors he, (Nat.divisor_le he).trans hdX⟩
        have hinv := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
          (sum_Icc_inv_le_one_add_log_nat X)
        rw [max_eq_right hX_one] at hinv
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      · simp only [hdX, ↓reduceIte, Finset.sum_const_zero]
        positivity
    calc (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
            if q_d.natAbs = 1 ∧ d ≤ X then 3 * (X : ℝ) * (e : ℝ)⁻¹ else 0)
        ≤ ∑ d ∈ n.divisors, ∑ e ∈ d.divisors,
            if d ≤ X then 6 * (X : ℝ) * (e : ℝ)⁻¹ else 0 :=
          Finset.sum_le_sum fun d hd ↦ Finset.sum_le_sum fun e he ↦ hqd_le d hd e he
      _ ≤ ∑ _d ∈ n.divisors, (6 * (X : ℝ) * (1 + Real.log (X : ℝ))) :=
          Finset.sum_le_sum hd_le
      _ = 6 * (ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ArithmeticFunction.sigma_zero_apply]
          ring
  have hdiff_split :
      (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
        ∑ a_e ∈ aeFinset X d e q_d, ((innerMainFinset n d e q_d a_e).card : ℝ)) -
      48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (X : ℝ) ^ 2 =
      ((∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
          ∑ a_e ∈ aeFinset X d e q_d, ((innerMainFinset n d e q_d a_e).card : ℝ)) -
        (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
          4 * (X : ℝ) * (((d / e) * q_d.natAbs).totient : ℝ) /
            (((d / e) * q_d.natAbs : ℕ) : ℝ))) +
      ((∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
          4 * (X : ℝ) * (((d / e) * q_d.natAbs).totient : ℝ) /
            (((d / e) * q_d.natAbs : ℕ) : ℝ)) -
        48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (X : ℝ) ^ 2) := by ring
  rw [hdiff_split]
  have hfirst_abs :
      |(∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
          ∑ a_e ∈ aeFinset X d e q_d, ((innerMainFinset n d e q_d a_e).card : ℝ)) -
        (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
          4 * (X : ℝ) * (((d / e) * q_d.natAbs).totient : ℝ) /
            (((d / e) * q_d.natAbs : ℕ) : ℝ))| ≤
      18 * (ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ)) := by
    simp_rw [← Finset.sum_sub_distrib]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun d _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun e _ ↦ Finset.abs_sum_le_sum_abs _ _))).trans ?_
    refine (Finset.sum_le_sum fun d hd ↦ Finset.sum_le_sum fun e he ↦
      Finset.sum_le_sum fun q_d hqd ↦ hinner_qd d hd e he q_d hqd).trans ?_
    simp_rw [Finset.sum_add_distrib]
    linarith [herr_omega, herr_q1]
  have hsecond_abs :
      |(∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
          4 * (X : ℝ) * (((d / e) * q_d.natAbs).totient : ℝ) /
            (((d / e) * q_d.natAbs : ℕ) : ℝ)) -
        48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (X : ℝ) ^ 2| ≤
      24 * (ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ)) := by
    rwa [hmain_triple]
  linarith [abs_add_le
    ((∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
        ∑ a_e ∈ aeFinset X d e q_d, ((innerMainFinset n d e q_d a_e).card : ℝ)) -
      (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
        4 * (X : ℝ) * (((d / e) * q_d.natAbs).totient : ℝ) /
          (((d / e) * q_d.natAbs : ℕ) : ℝ)))
    ((∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
        4 * (X : ℝ) * (((d / e) * q_d.natAbs).totient : ℝ) /
          (((d / e) * q_d.natAbs : ℕ) : ℝ)) -
      48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (X : ℝ) ^ 2)]

/-- Uniform asymptotic estimate for `detLeqCount`: for every `ε > 0`, there exists `C > 0` such
that for all positive integers `n > 0` and integer bounds `X ≥ 1`, the discrepancy
`|(detLeqCount (n : ℤ) X : ℝ) - 48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (X : ℝ) ^ 2|`
is at most `C * (σ_0(n) * X * (1 + log X) + n * X ^ ε)`. -/
theorem exists_pos_abs_detLeqCount_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {n X : ℕ}, 0 < n → 1 ≤ X →
      |(detLeqCount (n : ℤ) X : ℝ) -
          48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (X : ℝ) ^ 2| ≤
        C * ((ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ)) +
          (n : ℝ) * (X : ℝ) ^ ε) := by
  obtain ⟨C_err, hC_err_pos, hC_err⟩ := exists_pos_sum_innerErr_le hε
  refine ⟨42 + C_err, by positivity, fun {n X} hn hX ↦ ?_⟩
  have hX_one : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlogX_nonneg : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_one
  have hstrat : (detLeqCount (n : ℤ) X : ℝ) =
      ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
        ∑ a_e ∈ aeFinset X d e q_d, ((innerTruncFinset n X d e q_d a_e).card : ℝ) := by
    rw [detLeqCount_eq_sum_divisors hn X, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [detDivisorCount_eq_sum_innerTrunc X hd]
    push_cast
    rfl
  have htrunc_split : ∀ (d e : ℕ) (q_d a_e : ℤ),
      ((innerTruncFinset n X d e q_d a_e).card : ℝ) =
        ((innerMainFinset n d e q_d a_e).card : ℝ) -
          ((innerErrFinset n X d e q_d a_e).card : ℝ) := by
    intro d e q_d a_e
    have hnat := congr_arg (Nat.cast (R := ℝ))
      (card_innerTruncFinset_add_card_innerErrFinset n X d e q_d a_e)
    push_cast at hnat
    linarith
  rw [hstrat]
  simp_rw [htrunc_split, Finset.sum_sub_distrib]
  set M_tot : ℝ := ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
    ∑ a_e ∈ aeFinset X d e q_d, ((innerMainFinset n d e q_d a_e).card : ℝ)
  set E_tot : ℝ := ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, ∑ q_d ∈ qdFinset n X d,
    ∑ a_e ∈ aeFinset X d e q_d, ((innerErrFinset n X d e q_d a_e).card : ℝ)
  have hE_nonneg : 0 ≤ E_tot := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hM := abs_sum_innerMain_sub_le hn hX
  have hE := hC_err hn hX
  have hsplit : M_tot - E_tot - 48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (X : ℝ) ^ 2 =
      (M_tot - 48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (X : ℝ) ^ 2) + (-E_tot) := by ring
  rw [hsplit]
  have htri : |M_tot - 48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (X : ℝ) ^ 2 + (-E_tot)| ≤
      |M_tot - 48 * Nat.reciprocalDivisorSum n / Real.pi ^ 2 * (X : ℝ) ^ 2| + E_tot := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_of_nonneg hE_nonneg]
  have hterm1 : (ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ)) ≤
      (ArithmeticFunction.sigma 0 n : ℝ) * (X : ℝ) * (1 + Real.log (X : ℝ)) +
        (n : ℝ) * (X : ℝ) ^ ε := by
    linarith [show (0 : ℝ) ≤ (n : ℝ) * (X : ℝ) ^ ε by positivity]
  nlinarith

end MainTermDivisorSum

end Papers.arxiv_2509_16890
