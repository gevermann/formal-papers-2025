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

public import Papers.arxiv_2512_06056.BakerBounds
public import Papers.arxiv_2512_06056.Parametrization
public import TauCeti.NumberTheory.AbcConjecture

/-!
# Finiteness Theorems for Fixed Base and Fixed Digit Count

This module formalizes Section 4 of Seraj (`arXiv:2512.06056v1`), proving unconditionally that each
base `B ≥ 2` admits only finitely many digital anomalies `(x, y, B, k)` (using the prime-logarithm
Baker–Wüstholz lower bound from `Papers.arxiv_2512_06056.BakerBounds`) and proving conditionally
under the `abc` conjecture (`TauCeti.AbcConjecture`) that each fixed digit count `k ≥ 3` admits
only finitely many digital anomalies. It also records formal counterexamples for the two arithmetic
proof discrepancies in Section 4 (`erratum_even_base_log_half_zero` for Theorem 4.3 and
`erratum_mn_not_dvd_base_pow` for Theorem 4.5).

## Main declarations

- `Papers.arxiv_2512_06056.finite_digitalAnomalies_of_base`: Theorem 4.3, proving that for every
  base `B ≥ 2` there are only finitely many digital anomalies `(x, y, B, k)`.
- `Papers.arxiv_2512_06056.erratum_even_base_log_half_zero`: formal verification that for an
  even base such as `B = 10` with smallest prime factor `p = 2`, `log(p / 2) = 0` in the final
  case of Section 4's fixed-base argument, motivating the repaired bound `(C - 1) log 2` used in
  `finite_digitalAnomalies_of_base`.
- `Papers.arxiv_2512_06056.finite_digitalAnomalies_of_k_ge_three_of_abc`: Theorem 4.5, proving
  that under `TauCeti.AbcConjecture`, for every `k ≥ 3` there are only finitely many digital
  anomalies `(x, y, B, k)`.
- `Papers.arxiv_2512_06056.erratum_mn_not_dvd_base_pow`: formal counterexample showing that the
  claim `m * n ∣ B ^ k` in the proof of Theorem 4.5 (`2.5.tex:530`) is false for `(5, 2, 10, 1)`
  with `(t, m, n) = (1, 5, 4)` (`20 ∤ 10`) and for `(B, k, t, m, n) = (10, 3, 1, 125, 64)`
  (`8000 ∤ 1000`), while `m * n ∣ B ^ (2 * k)` holds in both cases.

## Source correspondence

- `2.5.tex` (`\label{lem:Baker-Wustholz}`, Lemmas 4.1–4.2):
  see `Papers.arxiv_2512_06056.BakerBounds`.
- `2.5.tex` (Theorem 4.3, lines 448–515): `finite_digitalAnomalies_of_base`,
  `erratum_even_base_log_half_zero`.
- `2.5.tex` (Conjecture 4.4 and Theorem 4.5, lines 519–552):
  `finite_digitalAnomalies_of_k_ge_three_of_abc`, `erratum_mn_not_dvd_base_pow`.

## Formalization Notes

- `2.5.tex`, Proof of Theorem 4.3 (lines 507–509): for any even base `B ≥ 2` (including `B = 10`),
  the smallest prime factor of `B` is `p = 2`, so `log(p/2) = log 1 = 0` and the division by
  `3 log(p/2)` is undefined. Replacing the lower bound `C log(p/2)` on `log(p^C / 2)` by
  `(C - 1) log 2` repairs the proof for all `B ≥ 2`; see `README.md#formalization-notes` and
  `erratum_even_base_log_half_zero`.
- `2.5.tex`, Proof of Theorem 4.5 (line 530): `B ^ (2 * k) = m ^ 2 * t * n` does not imply
  `m * n ∣ B ^ k` (though it does imply `m * n ∣ B ^ (2 * k)`, which suffices for the radical
  inclusion `(m * n).primeFactors ⊆ B.primeFactors`); see `erratum_mn_not_dvd_base_pow`.
-/

public section

namespace Papers.arxiv_2512_06056

/-! ### Finiteness for Each Fixed Base `B ≥ 2` (Theorem 4.3) -/

section FixedBaseHelpers

private lemma log_prime_pos {p : ℕ} (hp : p.Prime) : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast hp.one_lt)

private lemma log_one_add_div_lt_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.log (1 + a / b) < a / b := by
  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + a / b)
  have hne : 1 + a / b ≠ 1 := by
    have : 0 < a / b := div_pos ha hb
    linarith
  have hstrict : Real.log (1 + a / b) < (1 + a / b) - 1 := by
    by_contra hge
    have heq : Real.log (1 + a / b) = (1 + a / b) - 1 := le_antisymm h1 (not_lt.mp hge)
    have hexp : Real.exp (Real.log (1 + a / b)) = Real.exp ((1 + a / b) - 1) :=
      congrArg Real.exp heq
    rw [Real.exp_log (by positivity)] at hexp
    have hadd := Real.add_one_le_exp ((1 + a / b) - 1)
    have heq2 : (1 + a / b) - 1 + 1 = Real.exp ((1 + a / b) - 1) := by linarith
    have hx0 : (1 + a / b) - 1 = 0 := by
      by_contra hxne
      have hlt : ((1 + a / b) - 1) + 1 < Real.exp ((1 + a / b) - 1) :=
        Real.add_one_lt_exp hxne
      linarith
    exact hne (by linarith)
  linarith

private lemma nat_eq_prod_primeFactors_of_subset {m : ℕ} (hm : 0 < m) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hsub : m.primeFactors ⊆ P) :
    m = ∏ p ∈ P, p ^ padicValNat p m := by
  have hprod_ne : (∏ p ∈ m.primeFactors, p ^ padicValNat p m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have h1 : m = ∏ p ∈ m.primeFactors, p ^ padicValNat p m := by
    have hcongr_fac :
        (∏ p ∈ m.primeFactors, p ^ padicValNat p m) =
          m.factorization.prod (fun p e ↦ p ^ e) := by
      rw [Finsupp.prod, Nat.support_factorization]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [Nat.padicValNat_def, ← Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp)]
    refine (Nat.eq_of_factorization_eq hprod_ne hm.ne' fun p ↦ ?_).symm
    rw [hcongr_fac, Nat.factorization_prod_pow_eq_self
      (fun q hq ↦ Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ hq))]
  conv_lhs => rw [h1]
  refine Finset.prod_subset hsub fun p hp_mem hp_not ↦ ?_
  have hndvd : ¬ p ∣ m := fun hdvd ↦
    hp_not (Nat.mem_primeFactors.mpr ⟨hP p hp_mem, hdvd, hm.ne'⟩)
  have hval0 : padicValNat p m = 0 := by
    simp [padicValNat, hm.ne', hndvd]
  rw [hval0, pow_zero]

private lemma upper_bound_of_sub_one_mul_log_two_le {K C : ℝ} (hK : 0 < K) (hCe : Real.exp 1 ≤ C)
    (hineq : (C - 1) * Real.log 2 ≤ K * Real.log C) :
    C ≤ 4 * K * Real.log (max 1 (4 * K / Real.log 2)) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := (Real.exp_pos 1).trans_le hCe
  have hC_gt2 : 2 < C := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    linarith
  let A : ℝ := max 1 (4 * K / Real.log 2)
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_pos : 0 < A := zero_lt_one.trans_le hA_ge1
  have hA_ge_frac : 4 * K / Real.log 2 ≤ A := le_max_right _ _
  have hlogC_le : Real.log C ≤ Real.log A + C / A := by
    have hdiv : C = A * (C / A) := (mul_div_cancel₀ C hA_pos.ne').symm
    have h1 := Real.log_le_sub_one_of_pos (div_pos hC_pos hA_pos)
    calc Real.log C = Real.log (A * (C / A)) := by rw [← hdiv]
      _ = Real.log A + Real.log (C / A) := Real.log_mul hA_pos.ne' (div_pos hC_pos hA_pos).ne'
      _ ≤ Real.log A + (C / A - 1) := by linarith
      _ ≤ Real.log A + C / A := by linarith
  have hCA_le : C / A ≤ C * Real.log 2 / (4 * K) := by
    rw [div_le_div_iff₀ hA_pos (by positivity)]
    have hmul : 4 * K ≤ A * Real.log 2 := (div_le_iff₀ hlog2).mp hA_ge_frac
    nlinarith
  have hKlog : K * Real.log C ≤ K * Real.log A + C * Real.log 2 / 4 := by
    have h1 : Real.log C ≤ Real.log A + C * Real.log 2 / (4 * K) := hlogC_le.trans (by linarith)
    calc K * Real.log C ≤ K * (Real.log A + C * Real.log 2 / (4 * K)) :=
          mul_le_mul_of_nonneg_left h1 hK.le
      _ = K * Real.log A + C * Real.log 2 / 4 := by
          field_simp [hK.ne']
  have hC_half : C / 2 ≤ C - 1 := by linarith
  have hC_lhs : C * Real.log 2 / 2 ≤ (C - 1) * Real.log 2 := by
    have := mul_le_mul_of_nonneg_right hC_half hlog2.le
    linarith
  have hC_quarter : C * Real.log 2 / 4 ≤ K * Real.log A := by linarith
  rw [le_div_iff₀ hlog2]
  linarith

end FixedBaseHelpers

/-- **Theorem 4.3 (Finiteness for each fixed base `B ≥ 2`)**: for every integer `B ≥ 2`, there
exist only finitely many digital anomalies `(x, y, B, k)`. -/
theorem finite_digitalAnomalies_of_base {B : ℕ} (hB : 2 ≤ B) :
    {q : ℕ × ℕ × ℕ | IsDigitalAnomaly q.1 q.2.1 B q.2.2}.Finite := by
  have hB0 : 0 < B := by omega
  let P : Finset ℕ := B.primeFactors
  let u : ℕ := P.card
  have hu : 1 ≤ u := by
    have hne : P.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    exact Finset.card_pos.mpr hne
  let e : Fin u ≃ P := P.equivFin.symm
  let p : Fin u → ℕ := fun i ↦ (e i : ℕ)
  have hp : ∀ i : Fin u, (p i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (e i).2
  have hinj : Function.Injective p := fun i j h ↦ e.injective (Subtype.ext h)
  let D_B : ℝ := 2 * (16 * (u : ℝ)) ^ (2 * (u + 2)) * (∏ i : Fin u, Real.log (p i : ℝ))
  have hDB_pos : 0 < D_B := by
    have hprod_pos : 0 < ∏ i : Fin u, Real.log (p i : ℝ) :=
      Finset.prod_pos fun i _ ↦ log_prime_pos (hp i)
    have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
    positivity
  let K : ℝ := (4 / 3 : ℝ) * D_B
  have hK_pos : 0 < K := by positivity
  let A : ℝ := max 1 (4 * K / Real.log 2)
  let C_max : ℝ := max (Real.exp 1) (4 * K * Real.log A / Real.log 2)
  let N_bound : ℕ := Nat.ceil (Real.exp (K * Real.log C_max)) + 1
  have hparam_bound : ∀ {x y k t m n : ℕ},
      IsDigitalAnomaly x y B k → IsAnomalyParam x y B k t m n →
      t ≤ N_bound ∧ m ≤ 2 * N_bound ∧ n ≤ N_bound := by
    intro x y k t m n hda hpar
    obtain ⟨ht, hm, hn, hmn, hcop, ⟨r, hr_pos, hr2, _, _, hBk_eq⟩, hlow, _⟩ :=
      (isAnomalyParam_iff_exists_sq x y B k t m n).mp hpar
    have htn_lt : t < n := by
      have h1 : 1 ≤ (m - n) ^ 4 := Nat.one_le_pow 4 (m - n) (Nat.sub_pos_of_lt hmn)
      nlinarith
    have hmn4_lt : (m - n) ^ 4 < n := by nlinarith
    have hmn_lt_n : m - n < n := by
      have hle : (m - n) ≤ (m - n) ^ 4 := Nat.le_self_pow (by norm_num) (m - n)
      omega
    have hm_lt_2n : m < 2 * n := by omega
    have hP_prime : ∀ q ∈ P, q.Prime := fun q hq ↦ Nat.prime_of_mem_primeFactors hq
    have hm_sub_P : m.primeFactors ⊆ P := by
      intro q hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd_m : q ∣ m := Nat.dvd_of_mem_primeFactors hq
      have hq_dvd_Bk : q ∣ B ^ k := hBk_eq ▸ dvd_mul_of_dvd_left hq_dvd_m r
      exact Nat.mem_primeFactors.mpr ⟨hq_prime, hq_prime.dvd_of_dvd_pow hq_dvd_Bk, hB0.ne'⟩
    have hn_sub_P : n.primeFactors ⊆ P := by
      intro q hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd_n : q ∣ n := Nat.dvd_of_mem_primeFactors hq
      have hq_dvd_r2 : q ∣ r ^ 2 := hr2 ▸ dvd_mul_of_dvd_right hq_dvd_n t
      have hq_dvd_r : q ∣ r := hq_prime.dvd_of_dvd_pow hq_dvd_r2
      have hq_dvd_Bk : q ∣ B ^ k := hBk_eq ▸ dvd_mul_of_dvd_right hq_dvd_r m
      exact Nat.mem_primeFactors.mpr ⟨hq_prime, hq_prime.dvd_of_dvd_pow hq_dvd_Bk, hB0.ne'⟩
    let c : Fin u → ℤ := fun i ↦ (padicValNat (p i) m : ℤ) - (padicValNat (p i) n : ℤ)
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hm_eq_prod := nat_eq_prod_primeFactors_of_subset hm hP_prime hm_sub_P
      have hn_eq_prod := nat_eq_prod_primeFactors_of_subset hn hP_prime hn_sub_P
      have hval_eq : ∀ q ∈ P, padicValNat q m = padicValNat q n := by
        intro q hq
        let i : Fin u := e.symm ⟨q, hq⟩
        have hpi_q : p i = q := by simp [p, i]
        have hci0 : c i = 0 := congrFun hc0 i
        dsimp only [c] at hci0
        rw [hpi_q] at hci0
        omega
      have hmn_eq : m = n := by
        rw [hm_eq_prod, hn_eq_prod]
        refine Finset.prod_congr rfl fun q hq ↦ ?_
        rw [hval_eq q hq]
      omega
    have hΛ_eq :
        (∑ i : Fin u, (c i : ℝ) * Real.log (p i : ℝ)) = Real.log ((m : ℝ) / (n : ℝ)) := by
      have hm_eq := nat_eq_prod_primeFactors_of_subset hm hP_prime hm_sub_P
      have hn_eq := nat_eq_prod_primeFactors_of_subset hn hP_prime hn_sub_P
      have hlog_m :
          Real.log (m : ℝ) = ∑ i : Fin u, (padicValNat (p i) m : ℝ) * Real.log (p i : ℝ) := by
        conv_lhs => rw [hm_eq]
        rw [Nat.cast_prod, Real.log_prod]
        · rw [← Finset.sum_coe_sort P, ← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Nat.cast_pow, Real.log_pow]
        · intro q hq
          exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
      have hlog_n :
          Real.log (n : ℝ) = ∑ i : Fin u, (padicValNat (p i) n : ℝ) * Real.log (p i : ℝ) := by
        conv_lhs => rw [hn_eq]
        rw [Nat.cast_prod, Real.log_prod]
        · rw [← Finset.sum_coe_sort P, ← Equiv.sum_comp e]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Nat.cast_pow, Real.log_pow]
        · intro q hq
          exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
      rw [Real.log_div (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hn.ne'), hlog_m, hlog_n,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [c]
      push_cast
      ring
    let C : ℝ := max (Real.exp 1) ((Finset.univ.sup fun i : Fin u ↦ (c i).natAbs : ℕ) : ℝ)
    have hCe : Real.exp 1 ≤ C := le_max_left _ _
    have hC_bound : ∀ i : Fin u, |(c i : ℝ)| ≤ C := by
      intro i
      refine le_trans ?_ (le_max_right _ _)
      rw [← Int.cast_abs, ← Nat.cast_natAbs]
      exact_mod_cast Finset.le_sup (f := fun j : Fin u ↦ (c j).natAbs) (Finset.mem_univ i)
    have hlower := special_baker_lower_bound hu p hp hinj c hc_ne hCe hC_bound
    rw [hΛ_eq] at hlower
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hmn_pos : 0 < m - n := Nat.sub_pos_of_lt hmn
    have hmnR_pos : (0 : ℝ) < ((m - n : ℕ) : ℝ) := Nat.cast_pos.mpr hmn_pos
    have hdiv_eq : (m : ℝ) / (n : ℝ) = 1 + ((m - n : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hmn.le]
      field_simp [hnR_pos.ne']
      ring
    have hlog_pos : 0 < Real.log ((m : ℝ) / (n : ℝ)) := by
      rw [hdiv_eq]
      exact Real.log_pos (by linarith [div_pos hmnR_pos hnR_pos])
    have hlog_lt1 : Real.log ((m : ℝ) / (n : ℝ)) < ((m - n : ℕ) : ℝ) / (n : ℝ) := by
      rw [hdiv_eq]
      exact log_one_add_div_lt_of_pos hmnR_pos hnR_pos
    have hmn4R : ((m - n : ℕ) : ℝ) ^ 4 < (n : ℝ) := by exact_mod_cast hmn4_lt
    have hlog_lt2 :
        Real.log |Real.log ((m : ℝ) / (n : ℝ))| < -(3 / 4 : ℝ) * Real.log (n : ℝ) := by
      rw [abs_of_pos hlog_pos]
      have h1 : Real.log (Real.log ((m : ℝ) / (n : ℝ))) <
          Real.log (((m - n : ℕ) : ℝ) / (n : ℝ)) :=
        Real.log_lt_log hlog_pos hlog_lt1
      have h2 : 4 * Real.log (((m - n : ℕ) : ℝ) / (n : ℝ)) < -3 * Real.log (n : ℝ) := by
        rw [Real.log_div hmnR_pos.ne' hnR_pos.ne']
        have h3 : 4 * Real.log ((m - n : ℕ) : ℝ) < Real.log (n : ℝ) := by
          have := Real.log_lt_log (by positivity : (0 : ℝ) < ((m - n : ℕ) : ℝ) ^ 4) hmn4R
          rwa [Real.log_pow, Nat.cast_ofNat] at this
        linarith
      linarith
    have hlogn_lt : Real.log (n : ℝ) < K * Real.log C := by
      have : -(D_B * Real.log C) < -(3 / 4 : ℝ) * Real.log (n : ℝ) := hlower.trans hlog_lt2
      dsimp only [K]
      linarith
    have hne_fin : Nonempty (Fin u) := Fin.pos_iff_nonempty.mp (by omega)
    have hC_le_Cmax : C ≤ C_max := by
      by_cases hC_eq_e : C = Real.exp 1
      · rw [hC_eq_e]
        exact le_max_left _ _
      · have hsup_eq : ((Finset.univ.sup fun i : Fin u ↦ (c i).natAbs : ℕ) : ℝ) = C := by
          have hge : Real.exp 1 ≤ ((Finset.univ.sup fun i : Fin u ↦ (c i).natAbs : ℕ) : ℝ) := by
            by_contra hlt
            push Not at hlt
            exact hC_eq_e (max_eq_left hlt.le)
          exact (max_eq_right hge).symm
        obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun i : Fin u ↦ (c i).natAbs)
        have hc_i₀ : ((c i₀).natAbs : ℝ) = C := by
          rw [← hi₀]
          exact hsup_eq
        have hpi₀ := hp i₀
        have : Fact (p i₀).Prime := ⟨hpi₀⟩
        have hcop_val : padicValNat (p i₀) m = 0 ∨ padicValNat (p i₀) n = 0 := by
          by_contra hboth
          push Not at hboth
          have hpow_m : p i₀ ^ padicValNat (p i₀) m ∣ m := by
            rw [Nat.padicValNat_def]
            exact pow_multiplicity_dvd (p i₀) m
          have hpow_n : p i₀ ^ padicValNat (p i₀) n ∣ n := by
            rw [Nat.padicValNat_def]
            exact pow_multiplicity_dvd (p i₀) n
          have hm_dvd : p i₀ ∣ m := by
            have := (Nat.pow_dvd_pow (p i₀) (by omega : 1 ≤ padicValNat (p i₀) m)).trans hpow_m
            simpa using this
          have hn_dvd : p i₀ ∣ n := by
            have := (Nat.pow_dvd_pow (p i₀) (by omega : 1 ≤ padicValNat (p i₀) n)).trans hpow_n
            simpa using this
          exact hpi₀.not_dvd_one (hcop ▸ Nat.dvd_gcd hm_dvd hn_dvd)
        have hsub_mul : (C - 1) * Real.log 2 ≤ Real.log (n : ℝ) := by
          rcases hcop_val with hm0 | hn0
          · have hnatAbs_n : (c i₀).natAbs = padicValNat (p i₀) n := by
              dsimp only [c]
              rw [hm0]
              omega
            have hpow_n : p i₀ ^ padicValNat (p i₀) n ∣ n := by
              rw [Nat.padicValNat_def]
              exact pow_multiplicity_dvd (p i₀) n
            have hpow_le_n : 2 ^ (c i₀).natAbs ≤ n := by
              rw [hnatAbs_n]
              calc 2 ^ padicValNat (p i₀) n ≤ (p i₀) ^ padicValNat (p i₀) n :=
                    Nat.pow_le_pow_left hpi₀.two_le _
                _ ≤ n := Nat.le_of_dvd hn hpow_n
            have hlog_pow : C * Real.log 2 ≤ Real.log (n : ℝ) := by
              have h1 : Real.log ((2 : ℝ) ^ (c i₀).natAbs) ≤ Real.log (n : ℝ) :=
                Real.log_le_log (by positivity) (by exact_mod_cast hpow_le_n)
              rwa [Real.log_pow, hc_i₀] at h1
            have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            linarith
          · have hnatAbs_m : (c i₀).natAbs = padicValNat (p i₀) m := by
              dsimp only [c]
              rw [hn0]
              omega
            have hpow_m : p i₀ ^ padicValNat (p i₀) m ∣ m := by
              rw [Nat.padicValNat_def]
              exact pow_multiplicity_dvd (p i₀) m
            have hpow_le_m : 2 ^ (c i₀).natAbs ≤ 2 * n := by
              rw [hnatAbs_m]
              calc 2 ^ padicValNat (p i₀) m ≤ (p i₀) ^ padicValNat (p i₀) m :=
                    Nat.pow_le_pow_left hpi₀.two_le _
                _ ≤ m := Nat.le_of_dvd hm hpow_m
                _ ≤ 2 * n := hm_lt_2n.le
            have hlog_pow : C * Real.log 2 ≤ Real.log 2 + Real.log (n : ℝ) := by
              have h1 : Real.log ((2 : ℝ) ^ (c i₀).natAbs) ≤ Real.log ((2 : ℝ) * (n : ℝ)) :=
                Real.log_le_log (by positivity) (by exact_mod_cast hpow_le_m)
              rw [Real.log_pow, hc_i₀, Real.log_mul (by norm_num) hnR_pos.ne'] at h1
              exact h1
            linarith
        exact (upper_bound_of_sub_one_mul_log_two_le hK_pos hCe
          (hsub_mul.trans hlogn_lt.le)).trans (le_max_right _ _)
    have hn_le_exp : (n : ℝ) ≤ Real.exp (K * Real.log C_max) := by
      have hC_pos : 0 < C := (Real.exp_pos 1).trans_le hCe
      have hlogC_le : Real.log C ≤ Real.log C_max := Real.log_le_log hC_pos hC_le_Cmax
      have h1 : Real.log (n : ℝ) ≤ K * Real.log C_max :=
        hlogn_lt.le.trans (mul_le_mul_of_nonneg_left hlogC_le hK_pos.le)
      have h2 := Real.exp_le_exp.mpr h1
      rwa [Real.exp_log hnR_pos] at h2
    have hn_le : n ≤ N_bound := by
      have hceil : n ≤ Nat.ceil (Real.exp (K * Real.log C_max)) := by
        by_contra hlt
        push Not at hlt
        have h1 : (Nat.ceil (Real.exp (K * Real.log C_max)) : ℝ) < (n : ℝ) := by
          exact_mod_cast hlt
        linarith [Nat.le_ceil (Real.exp (K * Real.log C_max))]
      omega
    exact ⟨by omega, by omega, hn_le⟩
  let S_tmn : Finset (ℕ × ℕ × ℕ) :=
    (Finset.Iic N_bound) ×ˢ ((Finset.Iic (2 * N_bound)) ×ˢ (Finset.Iic N_bound))
  let φ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun p ↦
    let t := p.1
    let m := p.2.1
    let n := p.2.2
    let r := Nat.sqrt (t * n)
    (t * m * (m - n) ^ 2, r * (m - n), Nat.log B (m * r))
  refine (S_tmn.image φ).finite_toSet.subset ?_
  rintro ⟨x, y, k⟩ hda
  obtain ⟨⟨t, m, n⟩, hpar, -⟩ := hda.existsUnique_param
  obtain ⟨ht_le, hm_le, hn_le⟩ := hparam_bound hda hpar
  obtain ⟨_, hm, _, _, _, ⟨r, _, hr2, hx_eq, hy_eq, hBk_eq⟩, -, -⟩ :=
    (isAnomalyParam_iff_exists_sq x y B k t m n).mp hpar
  rw [Finset.coe_image]
  refine ⟨(t, m, n), ?_, ?_⟩
  · simp only [S_tmn, Finset.mem_coe, Finset.mem_product, Finset.mem_Iic]
    exact ⟨ht_le, hm_le, hn_le⟩
  · dsimp only [φ]
    have hr_sqrt : Nat.sqrt (t * n) = r := by
      rw [← hr2, sq]
      exact Nat.sqrt_eq r
    have hk_log : Nat.log B (m * r) = k := by
      rw [← hBk_eq]
      exact Nat.log_pow (by omega : 1 < B) k
    rw [hr_sqrt, hk_log, hx_eq, hy_eq]

/-- Verification of the even-base proof discrepancy in `arXiv:2512.06056v1` (lines 507–509):
for `B = 10`, the smallest prime factor is `p = 2`, so `Real.log ((p : ℝ) / 2) = 0`. -/
theorem erratum_even_base_log_half_zero :
    let B : ℕ := 10
    let p : ℕ := 2
    p ∈ B.primeFactors ∧ (∀ q ∈ B.primeFactors, p ≤ q) ∧ Real.log ((p : ℝ) / 2) = 0 := by
  refine ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by norm_num, by norm_num⟩,
    fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).two_le, ?_⟩
  norm_num

/-! ### Conditional Finiteness for Fixed `k ≥ 3` under the `abc` Conjecture (Theorem 4.5) -/

section AbcHelpers

private lemma radical_dvd_of_primeFactors_subset {a B : ℕ}
    (hsub : a.primeFactors ⊆ B.primeFactors) :
    UniqueFactorizationMonoid.radical a ∣ UniqueFactorizationMonoid.radical B := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors]
  exact Finset.prod_dvd_prod_of_subset _ _ id hsub

private lemma radical_mul_dvd_mul_radical (a b : ℕ) :
    UniqueFactorizationMonoid.radical (a * b) ∣
      UniqueFactorizationMonoid.radical a * UniqueFactorizationMonoid.radical b := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors,
    Nat.radical_eq_prod_primeFactors, Nat.primeFactors_mul ha hb]
  calc ∏ p ∈ a.primeFactors ∪ b.primeFactors, p
    _ ∣ (∏ p ∈ a.primeFactors ∪ b.primeFactors, p) *
          (∏ p ∈ a.primeFactors ∩ b.primeFactors, p) := dvd_mul_right _ _
    _ = (∏ p ∈ a.primeFactors, p) * (∏ p ∈ b.primeFactors, p) :=
          Finset.prod_union_inter

end AbcHelpers

/-- **Theorem 4.5 (Conditional finiteness for each fixed `k ≥ 3` under the `abc` conjecture)**:
assuming `TauCeti.AbcConjecture`, for every integer `k ≥ 3` there exist only finitely many digital
anomalies `(x, y, B, k)`. -/
theorem finite_digitalAnomalies_of_k_ge_three_of_abc (habc : TauCeti.AbcConjecture)
    {k : ℕ} (hk : 3 ≤ k) :
    {q : ℕ × ℕ × ℕ | IsDigitalAnomaly q.1 q.2.1 q.2.2 k}.Finite := by
  have hfin_abc :=
    (TauCeti.abcConjecture_iff_forall_finite.mp habc) (1 / 11 : ℝ) (by norm_num)
  let E : Set (ℕ × ℕ × ℕ) :=
    {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
      ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c ∧
      ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + (1 / 11 : ℝ)) < (c : ℝ)}
  have hE_fin : E.Finite := hfin_abc
  let proj : ℕ × ℕ × ℕ → ℕ × ℕ := fun abc ↦ (abc.2.2, abc.2.1)
  have hMN_fin : (proj '' E).Finite := hE_fin.image proj
  -- Map each digital anomaly `(x, y, B, k)` to `(m, n) ∈ proj '' E`.
  have hmem_proj : ∀ {x y B t m n : ℕ},
      IsDigitalAnomaly x y B k → IsAnomalyParam x y B k t m n → (m, n) ∈ proj '' E := by
    intro x y B t m n hda hpar
    obtain ⟨ht, hm, hn, hmn, hcop, ⟨r, hr_pos, hr2, _, _, hBk_eq⟩, hlow, _⟩ :=
      (isAnomalyParam_iff_exists_sq x y B k t m n).mp hpar
    have hB0 : 0 < B := by have := hda.two_le_base; omega
    have hmn_pos : 0 < m - n := Nat.sub_pos_of_lt hmn
    have hcop_sub_n : Nat.Coprime (m - n) n := by
      have h1 : Nat.Coprime ((m - n) + n) n := by rwa [Nat.sub_add_cancel hmn.le]
      exact Nat.coprime_add_self_left.mp h1
    have hcop_sub_m : Nat.Coprime (m - n) m := by
      conv_rhs => rw [← Nat.sub_add_cancel hmn.le]
      exact Nat.coprime_self_add_right.mpr hcop_sub_n
    have hpair : ({m - n, n, m} : Set ℕ).Pairwise Nat.Coprime := by
      intro u hu v hv hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      all_goals
        first
        | exact (hne rfl).elim
        | exact hcop_sub_n
        | exact hcop_sub_n.symm
        | exact hcop_sub_m
        | exact hcop_sub_m.symm
        | exact hcop.symm
        | exact hcop
    have hmn_sub_B : (m * n).primeFactors ⊆ B.primeFactors := by
      intro q hq
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd_mn : q ∣ m * n := Nat.dvd_of_mem_primeFactors hq
      have hq_dvd_Bk2 : q ∣ (B ^ k) ^ 2 := by
        rw [hBk_eq]
        have : (m * r) ^ 2 = (m * n) * (m * t) := by
          calc (m * r) ^ 2 = m ^ 2 * r ^ 2 := by ring
            _ = m ^ 2 * (t * n) := by rw [hr2]
            _ = (m * n) * (m * t) := by ring
        rw [this]
        exact dvd_mul_of_dvd_left hq_dvd_mn _
      have hq_dvd_B : q ∣ B := hq_prime.dvd_of_dvd_pow (hq_prime.dvd_of_dvd_pow hq_dvd_Bk2)
      exact Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_B, hB0.ne'⟩
    have hrad_le : UniqueFactorizationMonoid.radical ((m - n) * n * m) ≤ (m - n) * B := by
      have h1 : UniqueFactorizationMonoid.radical ((m - n) * (n * m)) ≤
          UniqueFactorizationMonoid.radical (m - n) * UniqueFactorizationMonoid.radical (n * m) :=
        Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) (Nat.radical_pos _))
          (radical_mul_dvd_mul_radical (m - n) (n * m))
      have h2 : UniqueFactorizationMonoid.radical (m - n) ≤ m - n :=
        Nat.radical_le_self_iff.mpr hmn_pos.ne'
      have h3 : UniqueFactorizationMonoid.radical (n * m) ≤ B := by
        rw [mul_comm n m]
        have hdvd1 := radical_dvd_of_primeFactors_subset hmn_sub_B
        have hdvd2 : UniqueFactorizationMonoid.radical B ∣ B :=
          UniqueFactorizationMonoid.radical_dvd_self
        exact Nat.le_of_dvd hB0 (hdvd1.trans hdvd2)
      calc UniqueFactorizationMonoid.radical ((m - n) * n * m)
        _ = UniqueFactorizationMonoid.radical ((m - n) * (n * m)) := by ring_nf
        _ ≤ UniqueFactorizationMonoid.radical (m - n) *
              UniqueFactorizationMonoid.radical (n * m) := h1
        _ ≤ (m - n) * B := Nat.mul_le_mul h2 h3
    obtain ⟨hpow_low, _⟩ := base_pow_bounds_of_param hda hpar
    have hBk_lt_m2 : B ^ k < m ^ 2 := by
      have hmn_posR : (0 : ℝ) < (((m - n : ℕ) : ℝ) ^ 2) := by positivity
      have h1 : B ^ k * (m - n) ^ 2 < m * n := by
        exact_mod_cast ((lt_div_iff₀ hmn_posR).mp hpow_low)
      have h2 : 1 ≤ (m - n) ^ 2 := Nat.one_le_pow 2 (m - n) hmn_pos
      nlinarith
    have hB3_lt_m2 : B ^ 3 < m ^ 2 := by
      have hpow1 : (B ^ 3) ^ k < (m ^ 2) ^ k := by
        calc (B ^ 3) ^ k = (B ^ k) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm 3 k]
          _ < (m ^ 2) ^ 3 := Nat.pow_lt_pow_left hBk_lt_m2 (by norm_num)
          _ ≤ (m ^ 2) ^ k := Nat.pow_le_pow_right (by nlinarith) hk
      by_contra hle
      push Not at hle
      exact absurd (Nat.pow_le_pow_left hle k) hpow1.not_ge
    have hmn4_lt_m : (m - n) ^ 4 < m := by
      have h1 : (m - n) ^ 4 < n := by
        have ht1 : 1 ≤ t := ht
        nlinarith
      omega
    have hprod12_lt_m11 : ((m - n) * B) ^ 12 < m ^ 11 := by
      calc ((m - n) * B) ^ 12
        _ = ((m - n) ^ 4) ^ 3 * (B ^ 3) ^ 4 := by ring
        _ < m ^ 3 * (m ^ 2) ^ 4 :=
            Nat.mul_lt_mul'' (Nat.pow_lt_pow_left hmn4_lt_m (by norm_num))
              (Nat.pow_lt_pow_left hB3_lt_m2 (by norm_num))
        _ = m ^ 11 := by ring
    have hrad12_lt :
        ((UniqueFactorizationMonoid.radical ((m - n) * n * m) : ℕ) : ℝ) ^ (12 : ℝ) <
          (m : ℝ) ^ (11 : ℝ) := by
      have hnat : (UniqueFactorizationMonoid.radical ((m - n) * n * m)) ^ 12 < m ^ 11 :=
        (Nat.pow_le_pow_left hrad_le 12).trans_lt hprod12_lt_m11
      exact_mod_cast hnat
    have hrad_rpow :
        ((UniqueFactorizationMonoid.radical ((m - n) * n * m) : ℕ) : ℝ) ^ (1 + (1 / 11 : ℝ)) <
          (m : ℝ) := by
      have h1 := Real.rpow_lt_rpow (by positivity) hrad12_lt (by norm_num : (0 : ℝ) < 1 / 11)
      rw [← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
      have h12 : (12 : ℝ) * (1 / 11 : ℝ) = 1 + (1 / 11 : ℝ) := by norm_num
      have h11 : (11 : ℝ) * (1 / 11 : ℝ) = 1 := by norm_num
      rw [h12, h11, Real.rpow_one] at h1
      exact h1
    refine ⟨(m - n, n, m), ⟨hmn_pos, hn, hm, hpair, Nat.sub_add_cancel hmn.le, hrad_rpow⟩, rfl⟩
  let S_mn : Finset (ℕ × ℕ) := hMN_fin.toFinset
  let M_max : ℕ := S_mn.sup (fun p ↦ p.1)
  let S_tmnB : Finset (ℕ × (ℕ × ℕ) × ℕ) :=
    (Finset.Iic M_max) ×ˢ (S_mn ×ˢ Finset.Iic (M_max * (M_max * M_max)))
  let ψ : ℕ × (ℕ × ℕ) × ℕ → ℕ × ℕ × ℕ := fun p ↦
    let t := p.1
    let m := p.2.1.1
    let n := p.2.1.2
    let B := p.2.2
    let r := Nat.sqrt (t * n)
    (t * m * (m - n) ^ 2, r * (m - n), B)
  refine (S_tmnB.image ψ).finite_toSet.subset ?_
  rintro ⟨x, y, B⟩ hda
  obtain ⟨⟨t, m, n⟩, hpar, -⟩ := hda.existsUnique_param
  obtain ⟨ht, hm, hn, hmn, _, ⟨r, hr_pos, hr2, hx_eq, hy_eq, hBk_eq⟩, hlow, _⟩ :=
    (isAnomalyParam_iff_exists_sq x y B k t m n).mp hpar
  have hmn_mem : (m, n) ∈ S_mn := hMN_fin.mem_toFinset.mpr (hmem_proj hda hpar)
  have hm_le : m ≤ M_max := Finset.le_sup (f := fun q : ℕ × ℕ ↦ q.1) hmn_mem
  have hn_le : n ≤ M_max := by omega
  have ht_le : t ≤ M_max := by
    have ht_lt : t < n := by
      have h1 : 1 ≤ (m - n) ^ 4 := Nat.one_le_pow 4 (m - n) (Nat.sub_pos_of_lt hmn)
      nlinarith
    omega
  have hr_le : r ≤ M_max * M_max := by
    have hr_le_r2 : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
    have hr2_le : r ^ 2 ≤ M_max * M_max := by
      rw [hr2]
      exact Nat.mul_le_mul ht_le hn_le
    omega
  have hB_le : B ≤ M_max * (M_max * M_max) := by
    have hB_le_Bk : B ≤ B ^ k := Nat.le_self_pow (by omega) B
    have hBk_le : B ^ k ≤ M_max * (M_max * M_max) := by
      rw [hBk_eq]
      exact Nat.mul_le_mul hm_le hr_le
    omega
  rw [Finset.coe_image]
  refine ⟨(t, (m, n), B), ?_, ?_⟩
  · simp only [S_tmnB, Finset.mem_coe, Finset.mem_product, Finset.mem_Iic]
    exact ⟨ht_le, hmn_mem, hB_le⟩
  · dsimp only [ψ]
    have hr_sqrt : Nat.sqrt (t * n) = r := by
      rw [← hr2, sq]
      exact Nat.sqrt_eq r
    rw [hr_sqrt, hx_eq, hy_eq]

/-- Verification of the divisibility slip in the proof of Theorem 4.5
(`arXiv:2512.06056v1`, `2.5.tex:530`), where `B ^ (2 * k) = m ^ 2 * t * n` is claimed to
imply `m * n ∣ B ^ k`: this fails for the motivating digital anomaly `(5, 2, 10, 1)` with
unique parameters `(t, m, n) = (1, 5, 4)` (`20 ∤ 10`) and for the `k = 3` arithmetic witness
`(B, k, t, m, n) = (10, 3, 1, 125, 64)` (`8000 ∤ 1000`), while `m * n ∣ B ^ (2 * k)` holds
in both cases. -/
theorem erratum_mn_not_dvd_base_pow :
    (IsDigitalAnomaly 5 2 10 1 ∧ IsAnomalyParam 5 2 10 1 1 5 4 ∧
      ¬ (5 * 4 ∣ 10 ^ 1) ∧ (5 * 4 ∣ 10 ^ (2 * 1))) ∧
    (3 ≤ (3 : ℕ) ∧ 0 < (1 : ℕ) ∧ 0 < (125 : ℕ) ∧ 0 < (64 : ℕ) ∧ 64 < 125 ∧
      Nat.Coprime 125 64 ∧ 10 ^ (2 * 3) = 125 ^ 2 * 1 * 64 ∧
      ¬ (125 * 64 ∣ 10 ^ 3) ∧ (125 * 64 ∣ 10 ^ (2 * 3))) := by
  refine ⟨⟨example_five_two_ten, ?_, ?_, ?_⟩, ?_⟩
  · rw [isAnomalyParam_iff_exists_sq]
    refine ⟨by omega, by omega, by omega, by omega, by decide,
      ⟨2, by omega, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩
    · norm_num
    · norm_num
  · decide
  · decide
  · decide

end Papers.arxiv_2512_06056
