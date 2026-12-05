module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Galanis, Leslie Ann Goldberg,
   Xusheng Zhang, "One-Shot Learning for k-SAT", arXiv:2502.07135,
   https://arxiv.org/abs/2502.07135, DOI: https://doi.org/10.1016/j.ic.2025.105385. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07135.GadgetConstruction
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Impossibility of One-Shot Learning at Large $|\beta^*|$ (`thm:impossible2`)

Formalization of `thm:impossible2` and the `thm:impossible2` half of the `Remark` on hypothesis
testing and multi-sample indistinguishability (`arXiv:2502.07135`, §1.1, §4), under standard Lean
axioms:

1. **Single-assignment concentration** (`psi0_gibbsProb_allTrue_ge`,
   `psi1_gibbsProb_allFalse_ge`): for $k \ge 4$ even, $n \ge k$ a multiple of $k/2$, and
   $|\beta^*| \ge k \ln 2$, the Gibbs measure on $\Psi_0$ (resp. $\Psi_1$) places mass at least
   $(1 + 2^{-n})^{-1} \ge 1 - 2^{-n}$ on $\sigma^+$ (resp. $\sigma^-$).
2. **Total variation, non-identifiability, and hypothesis testing** (`thm_impossible2_tv_le`,
   `thm_impossible2`, `thm_impossible2_multiSample_tv_le`,
   `remark_thm_impossible2_hypothesis_testing`, `thm_impossible2_nonvacuous`): for any
   $\beta_1, \beta_2$ with $|\beta_1|, |\beta_2| \ge k \ln 2$ and $\beta_1 \beta_2 \ge 0$, there
   is a satisfiable formula $\Phi \in \Phi_{n,k,d}$ ($d \ge k^2/2$) whose $M$-sample product
   distributions at $\beta_1$ and $\beta_2$ have $L^1$ distance at most $M \cdot 2^{1-n}$, ruling
   out both consistent one-shot estimation and consistent hypothesis testing.

## Source correspondence

- `arxiv_sub3.tex`: `thm:impossible2` (`194–200`, `536–550`) and
  `Remark` (`207–216`). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2502_07135

open Finset Filter

/-! ### 1. Single-Assignment Concentration for $\Psi_0$ and $\Psi_1$ -/

private lemma two_mul_div_mul_eq {n k : ℕ} (hk4 : 4 ≤ k) (hke : Even k) (hdvd : (k / 2) ∣ n) :
    k * (2 * n / k) = 2 * n ∧ 2 * n / k ≤ n := by
  rcases hke with ⟨m, rfl⟩
  have hm : 2 ≤ m := by omega
  have hd : m ∣ n := by simpa [show (m + m) / 2 = m by omega] using hdvd
  rcases hd with ⟨r, rfl⟩
  have hq : 2 * (m * r) / (m + m) = r := by
    rw [show 2 * (m * r) = (m + m) * r by ring]
    exact Nat.mul_div_right r (by omega)
  refine ⟨by rw [hq]; ring, ?_⟩
  rw [hq]
  exact Nat.le_mul_of_pos_left r (by omega)

private lemma two_pow_mul_exp_neg_le {n k : ℕ} (hk4 : 4 ≤ k) (hke : Even k)
    (hdvd : (k / 2) ∣ n) {c : ℝ} (hc : (k : ℝ) * Real.log 2 ≤ c) :
    (2 : ℝ) ^ n * Real.exp (-c * ((2 * n / k : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
  obtain ⟨hmul, _⟩ := two_mul_div_mul_eq hk4 hke hdvd
  have hmul_r : (k : ℝ) * ((2 * n / k : ℕ) : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hmul
  have hlog : 2 * (n : ℝ) * Real.log 2 ≤ c * ((2 * n / k : ℕ) : ℝ) := by
    calc 2 * (n : ℝ) * Real.log 2
      _ = ((k : ℝ) * Real.log 2) * ((2 * n / k : ℕ) : ℝ) := by rw [← hmul_r]; ring
      _ ≤ c * ((2 * n / k : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
  have hexp : Real.exp (-c * ((2 * n / k : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ (2 * n))⁻¹ := by
    calc Real.exp (-c * ((2 * n / k : ℕ) : ℝ))
      _ ≤ Real.exp (-(2 * (n : ℝ) * Real.log 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (((2 * n : ℕ) : ℝ) * Real.log 2))⁻¹ := by
          rw [Real.exp_neg]; push_cast; rfl
      _ = ((Real.exp (Real.log 2)) ^ (2 * n))⁻¹ := by rw [Real.exp_nat_mul]
      _ = ((2 : ℝ) ^ (2 * n))⁻¹ := by rw [Real.exp_log (by norm_num)]
  calc (2 : ℝ) ^ n * Real.exp (-c * ((2 * n / k : ℕ) : ℝ))
    _ ≤ (2 : ℝ) ^ n * ((2 : ℝ) ^ (2 * n))⁻¹ := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (2 : ℝ) ^ (-(n : ℤ)) := by
        rw [zpow_neg, zpow_natCast, show 2 * n = n + n by ring, pow_add]
        have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [h2n]

private lemma one_sub_le_one_div_one_add {x : ℝ} (hx : 0 ≤ x) : 1 - x ≤ 1 / (1 + x) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg x]

/-- Under $\beta^* \ge k \ln 2$, $\Pr_{\Psi_0, \beta^*}[\sigma^+] \ge (1 + 2^{-n})^{-1}$
(`arxiv_sub3.tex:542–548`). -/
theorem psi0_gibbsProb_allTrue_ge {n k : ℕ} (hk4 : 4 ≤ k) (hke : Even k) (hkn : k ≤ n)
    (hdvd : (k / 2) ∣ n) {βstar : ℝ} (hβ : (k : ℝ) * Real.log 2 ≤ βstar) :
    1 / (1 + (2 : ℝ) ^ (-(n : ℤ))) ≤
      gibbsProb (psi0 n k hk4 hke hkn) βstar (allTrue n) := by
  let Ψ₀ := psi0 n k hk4 hke hkn
  have hsat0 : Ψ₀.Satisfies (allTrue n) := by
    change (psi0 n k hk4 hke hkn).Satisfies (allTrue n)
    rw [psi0_def]; exact allTrue_satisfies_psi0Perm 1 k hk4 hke hkn
  have hSat : Ψ₀.IsSatisfiable := KSATFormula.isSatisfiable_iff.mpr ⟨allTrue n, hsat0⟩
  have hZ_pos : 0 < gibbsPartition Ψ₀ βstar := gibbsPartition_pos_of_isSatisfiable hSat βstar
  have hβ0 : 0 ≤ βstar := le_trans
    (mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by norm_num))) hβ
  have hq_le : 2 * n / k ≤ n := (two_mul_div_mul_eq hk4 hke hdvd).2
  have hterm_le : ∀ σ ∈ Finset.univ.erase (allTrue n),
      (if Ψ₀.Satisfies σ then gibbsWeight βstar σ else 0) ≤
        Real.exp (βstar * ((n - 2 * n / k : ℕ) : ℝ)) := by
    intro σ hσ
    have hne : σ ≠ allTrue n := (Finset.mem_erase.mp hσ).1
    by_cases hs : Ψ₀.Satisfies σ
    · have hs' : (psi0Perm (1 : Equiv.Perm (Fin n)) k hk4 hke hkn).Satisfies σ := by
        simpa only [Ψ₀, psi0_def] using hs
      have hgap := psi0Perm_satisfies_gap 1 k hk4 hke hkn hdvd hs'
      have hfc : 2 * n / k ≤ falseCount σ := by
        rcases hgap with ht | hf
        · exact absurd (trueCount_eq_iff_allTrue.mp ht) hne
        · exact hf
      have htc : trueCount σ ≤ n - 2 * n / k := by
        have := trueCount_add_falseCount σ; omega
      rw [gibbsWeight_def]
      split_ifs
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast htc) hβ0)
    · split_ifs
      exact (Real.exp_pos _).le
  have hcard_le : ((Finset.univ.erase (allTrue n)).card : ℝ) ≤ (2 : ℝ) ^ n := by
    have hle : (Finset.univ.erase (allTrue n)).card ≤ Fintype.card (Fin n → Bool) :=
      (Finset.card_le_univ _).trans_eq rfl
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
    exact_mod_cast hle
  have hexp_split : Real.exp (βstar * ((n - 2 * n / k : ℕ) : ℝ)) =
      Real.exp (βstar * (n : ℝ)) * Real.exp (-βstar * ((2 * n / k : ℕ) : ℝ)) := by
    rw [Nat.cast_sub hq_le, ← Real.exp_add]
    congr 1; ring
  have hZ_le : gibbsPartition Ψ₀ βstar ≤
      Real.exp (βstar * (n : ℝ)) * (1 + (2 : ℝ) ^ (-(n : ℤ))) := by
    rw [gibbsPartition_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (allTrue n))]
    have hsat_term : (if Ψ₀.Satisfies (allTrue n) then gibbsWeight βstar (allTrue n) else 0) =
        Real.exp (βstar * (n : ℝ)) := by
      split_ifs
      rw [gibbsWeight_def, trueCount_allTrue]
    rw [hsat_term]
    have hsum_le := Finset.sum_le_sum hterm_le
    rw [Finset.sum_const, nsmul_eq_mul, hexp_split] at hsum_le
    have h2 : ((Finset.univ.erase (allTrue n)).card : ℝ) *
        (Real.exp (βstar * (n : ℝ)) * Real.exp (-βstar * ((2 * n / k : ℕ) : ℝ))) ≤
        Real.exp (βstar * (n : ℝ)) * (2 : ℝ) ^ (-(n : ℤ)) := by
      calc ((Finset.univ.erase (allTrue n)).card : ℝ) *
            (Real.exp (βstar * (n : ℝ)) * Real.exp (-βstar * ((2 * n / k : ℕ) : ℝ)))
        _ ≤ (2 : ℝ) ^ n *
            (Real.exp (βstar * (n : ℝ)) * Real.exp (-βstar * ((2 * n / k : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = Real.exp (βstar * (n : ℝ)) *
            ((2 : ℝ) ^ n * Real.exp (-βstar * ((2 * n / k : ℕ) : ℝ))) := by ring
        _ ≤ Real.exp (βstar * (n : ℝ)) * (2 : ℝ) ^ (-(n : ℤ)) :=
            mul_le_mul_of_nonneg_left (two_pow_mul_exp_neg_le hk4 hke hdvd hβ) (Real.exp_pos _).le
    linarith
  rw [gibbsProb_of_satisfies hsat0, gibbsWeight_def, trueCount_allTrue]
  have hden_pos : 0 < 1 + (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  rw [div_le_div_iff₀ hden_pos hZ_pos, one_mul]
  exact hZ_le

/-- Exponential concentration $\Pr_{\Psi_0, \beta^*}[\sigma^+] \ge 1 - 2^{-n}$ for
$\beta^* \ge k \ln 2$. -/
theorem psi0_gibbsProb_allTrue_ge_one_sub {n k : ℕ} (hk4 : 4 ≤ k) (hke : Even k) (hkn : k ≤ n)
    (hdvd : (k / 2) ∣ n) {βstar : ℝ} (hβ : (k : ℝ) * Real.log 2 ≤ βstar) :
    1 - (2 : ℝ) ^ (-(n : ℤ)) ≤ gibbsProb (psi0 n k hk4 hke hkn) βstar (allTrue n) :=
  (one_sub_le_one_div_one_add (by positivity)).trans
    (psi0_gibbsProb_allTrue_ge hk4 hke hkn hdvd hβ)

/-- Under $\beta^* \le -k \ln 2$, $\Pr_{\Psi_1, \beta^*}[\sigma^-] \ge (1 + 2^{-n})^{-1}$
(`arxiv_sub3.tex:541–548`). -/
theorem psi1_gibbsProb_allFalse_ge {n k : ℕ} (hk4 : 4 ≤ k) (hke : Even k) (hkn : k ≤ n)
    (hdvd : (k / 2) ∣ n) {βstar : ℝ} (hβ : βstar ≤ -((k : ℝ) * Real.log 2)) :
    1 / (1 + (2 : ℝ) ^ (-(n : ℤ))) ≤
      gibbsProb (psi1 n k hk4 hke hkn) βstar (allFalse n) := by
  let Ψ₁ := psi1 n k hk4 hke hkn
  have hsat1 : Ψ₁.Satisfies (allFalse n) := by
    change (psi1 n k hk4 hke hkn).Satisfies (allFalse n)
    rw [psi1_def]; exact allFalse_satisfies_psi1Perm 1 k hk4 hke hkn
  have hSat : Ψ₁.IsSatisfiable := KSATFormula.isSatisfiable_iff.mpr ⟨allFalse n, hsat1⟩
  have hZ_pos : 0 < gibbsPartition Ψ₁ βstar := gibbsPartition_pos_of_isSatisfiable hSat βstar
  have hnegβ : (k : ℝ) * Real.log 2 ≤ -βstar := by linarith
  have hβ0 : βstar ≤ 0 := by
    have hkl : 0 ≤ (k : ℝ) * Real.log 2 :=
      mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg (by norm_num))
    linarith
  have hterm_le : ∀ σ ∈ Finset.univ.erase (allFalse n),
      (if Ψ₁.Satisfies σ then gibbsWeight βstar σ else 0) ≤
        Real.exp (-(-βstar) * ((2 * n / k : ℕ) : ℝ)) := by
    intro σ hσ
    have hne : σ ≠ allFalse n := (Finset.mem_erase.mp hσ).1
    by_cases hs : Ψ₁.Satisfies σ
    · have hs' : (psi1Perm (1 : Equiv.Perm (Fin n)) k hk4 hke hkn).Satisfies σ := by
        simpa only [Ψ₁, psi1_def] using hs
      have hgap := psi1Perm_satisfies_gap 1 k hk4 hke hkn hdvd hs'
      have htc : 2 * n / k ≤ trueCount σ := by
        rcases hgap with hf | ht
        · exact absurd (falseCount_eq_iff_allFalse.mp hf) hne
        · exact ht
      rw [gibbsWeight_def]
      split_ifs
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left (by exact_mod_cast htc :
        ((2 * n / k : ℕ) : ℝ) ≤ (trueCount σ : ℝ)) (neg_nonneg.mpr hβ0)
      linarith
    · split_ifs
      exact (Real.exp_pos _).le
  have hcard_le : ((Finset.univ.erase (allFalse n)).card : ℝ) ≤ (2 : ℝ) ^ n := by
    have hle : (Finset.univ.erase (allFalse n)).card ≤ Fintype.card (Fin n → Bool) :=
      (Finset.card_le_univ _).trans_eq rfl
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
    exact_mod_cast hle
  have hZ_le : gibbsPartition Ψ₁ βstar ≤ 1 + (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [gibbsPartition_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (allFalse n))]
    have hsat_term : (if Ψ₁.Satisfies (allFalse n) then gibbsWeight βstar (allFalse n) else 0) =
        1 := by
      split_ifs
      rw [gibbsWeight_def, trueCount_allFalse, Nat.cast_zero, mul_zero, Real.exp_zero]
    rw [hsat_term]
    have hsum_le := Finset.sum_le_sum hterm_le
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    have h2 : ((Finset.univ.erase (allFalse n)).card : ℝ) *
        Real.exp (-(-βstar) * ((2 * n / k : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-(n : ℤ)) :=
      (mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le).trans
        (two_pow_mul_exp_neg_le hk4 hke hdvd hnegβ)
    linarith
  rw [gibbsProb_of_satisfies hsat1, gibbsWeight_def, trueCount_allFalse, Nat.cast_zero,
    mul_zero, Real.exp_zero]
  have hden_pos : 0 < 1 + (2 : ℝ) ^ (-(n : ℤ)) := by positivity
  rw [div_le_div_iff₀ hden_pos hZ_pos, one_mul, one_mul]
  exact hZ_le

/-- Exponential concentration $\Pr_{\Psi_1, \beta^*}[\sigma^-] \ge 1 - 2^{-n}$ for
$\beta^* \le -k \ln 2$. -/
theorem psi1_gibbsProb_allFalse_ge_one_sub {n k : ℕ} (hk4 : 4 ≤ k) (hke : Even k) (hkn : k ≤ n)
    (hdvd : (k / 2) ∣ n) {βstar : ℝ} (hβ : βstar ≤ -((k : ℝ) * Real.log 2)) :
    1 - (2 : ℝ) ^ (-(n : ℤ)) ≤ gibbsProb (psi1 n k hk4 hke hkn) βstar (allFalse n) :=
  (one_sub_le_one_div_one_add (by positivity)).trans
    (psi1_gibbsProb_allFalse_ge hk4 hke hkn hdvd hβ)

/-! ### 2. Total Variation, Non-Identifiability, and Hypothesis Testing (`thm:impossible2`) -/

private lemma exists_gadget_concentration {n k d : ℕ} (hk4 : 4 ≤ k) (hke : Even k) (hkn : k ≤ n)
    (hdvd : (k / 2) ∣ n) (hd : k ^ 2 / 2 ≤ d) {β₁ β₂ : ℝ}
    (hβ₁ : (k : ℝ) * Real.log 2 ≤ |β₁|) (hβ₂ : (k : ℝ) * Real.log 2 ≤ |β₂|)
    (hsign : 0 ≤ β₁ * β₂) :
    ∃ (Φ : KSATFormula n k) (σ₀ : Fin n → Bool),
      Φ.InClass d ∧ Φ.IsSatisfiable ∧
        1 - (2 : ℝ) ^ (-(n : ℤ)) ≤ gibbsProb Φ β₁ σ₀ ∧
        1 - (2 : ℝ) ^ (-(n : ℤ)) ≤ gibbsProb Φ β₂ σ₀ := by
  have hkl_pos : 0 < (k : ℝ) * Real.log 2 :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by norm_num))
  have hnz₁ : β₁ ≠ 0 := fun h ↦ by simp [h] at hβ₁; linarith
  have hnz₂ : β₂ ≠ 0 := fun h ↦ by simp [h] at hβ₂; linarith
  rcases lt_or_gt_of_ne hnz₁ with h1 | h1
  · have h2 : β₂ < 0 := by
      by_contra h2'
      have h2_pos : 0 < β₂ := lt_of_le_of_ne (not_lt.mp h2') hnz₂.symm
      nlinarith
    have hb₁ : β₁ ≤ -((k : ℝ) * Real.log 2) := by rw [abs_of_neg h1] at hβ₁; linarith
    have hb₂ : β₂ ≤ -((k : ℝ) * Real.log 2) := by rw [abs_of_neg h2] at hβ₂; linarith
    refine ⟨psi1 n k hk4 hke hkn, allFalse n,
      by rw [psi1_def]; exact psi1Perm_inClass 1 k hk4 hke hkn hd,
      KSATFormula.isSatisfiable_iff.mpr ⟨allFalse n,
        by rw [psi1_def]; exact allFalse_satisfies_psi1Perm 1 k hk4 hke hkn⟩,
      psi1_gibbsProb_allFalse_ge_one_sub hk4 hke hkn hdvd hb₁,
      psi1_gibbsProb_allFalse_ge_one_sub hk4 hke hkn hdvd hb₂⟩
  · have h2 : 0 < β₂ := by
      by_contra h2'
      have h2_neg : β₂ < 0 := lt_of_le_of_ne (not_lt.mp h2') hnz₂
      nlinarith
    have hb₁ : (k : ℝ) * Real.log 2 ≤ β₁ := by rwa [abs_of_pos h1] at hβ₁
    have hb₂ : (k : ℝ) * Real.log 2 ≤ β₂ := by rwa [abs_of_pos h2] at hβ₂
    refine ⟨psi0 n k hk4 hke hkn, allTrue n,
      by rw [psi0_def]; exact psi0Perm_inClass 1 k hk4 hke hkn hd,
      KSATFormula.isSatisfiable_iff.mpr ⟨allTrue n,
        by rw [psi0_def]; exact allTrue_satisfies_psi0Perm 1 k hk4 hke hkn⟩,
      psi0_gibbsProb_allTrue_ge_one_sub hk4 hke hkn hdvd hb₁,
      psi0_gibbsProb_allTrue_ge_one_sub hk4 hke hkn hdvd hb₂⟩

private lemma sum_abs_sub_le_of_one_sub_le {n k : ℕ} {Φ : KSATFormula n k}
    (hSat : Φ.IsSatisfiable) {β₁ β₂ : ℝ} {σ₀ : Fin n → Bool} {ε : ℝ}
    (h1 : 1 - ε ≤ gibbsProb Φ β₁ σ₀) (h2 : 1 - ε ≤ gibbsProb Φ β₂ σ₀) :
    ∑ σ : Fin n → Bool, |gibbsProb Φ β₁ σ - gibbsProb Φ β₂ σ| ≤ 2 * ε := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ₀)]
  have htail : ∑ σ ∈ Finset.univ.erase σ₀, |gibbsProb Φ β₁ σ - gibbsProb Φ β₂ σ| ≤
      (1 - gibbsProb Φ β₁ σ₀) + (1 - gibbsProb Φ β₂ σ₀) := by
    have hpt : ∀ σ ∈ Finset.univ.erase σ₀,
        |gibbsProb Φ β₁ σ - gibbsProb Φ β₂ σ| ≤ gibbsProb Φ β₁ σ + gibbsProb Φ β₂ σ := by
      intro σ _
      have ha := gibbsProb_nonneg Φ β₁ σ
      have hb := gibbsProb_nonneg Φ β₂ σ
      rcases le_total (gibbsProb Φ β₁ σ) (gibbsProb Φ β₂ σ) with hab | hab
      · rw [abs_of_nonpos (sub_nonpos.mpr hab)]; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hab)]; linarith
    refine (Finset.sum_le_sum hpt).trans_eq ?_
    rw [Finset.sum_add_distrib]
    have hs1 := sum_gibbsProb_eq_one hSat β₁
    have hs2 := sum_gibbsProb_eq_one hSat β₂
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ σ₀)] at hs1 hs2
    linarith
  rcases le_total (gibbsProb Φ β₁ σ₀) (gibbsProb Φ β₂ σ₀) with hle | hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith

/-- $L^1$ (twice total variation) indistinguishability bound `≤ 2 * 2^(-n)` between
$\Pr_{\Phi, \beta_1}$ and $\Pr_{\Phi, \beta_2}$ (`arxiv_sub3.tex:194–200, 542–548`). -/
theorem thm_impossible2_tv_le {n k d : ℕ} (hk4 : 4 ≤ k) (hke : Even k) (hkn : k ≤ n)
    (hdvd : (k / 2) ∣ n) (hd : k ^ 2 / 2 ≤ d) {β₁ β₂ : ℝ}
    (hβ₁ : (k : ℝ) * Real.log 2 ≤ |β₁|) (hβ₂ : (k : ℝ) * Real.log 2 ≤ |β₂|)
    (hsign : 0 ≤ β₁ * β₂) :
    ∃ Φ : KSATFormula n k, Φ.InClass d ∧ Φ.IsSatisfiable ∧
      ∑ σ : Fin n → Bool, |gibbsProb Φ β₁ σ - gibbsProb Φ β₂ σ| ≤
        2 * (2 : ℝ) ^ (-(n : ℤ)) := by
  obtain ⟨Φ, σ₀, hIn, hSat, h1, h2⟩ :=
    exists_gadget_concentration hk4 hke hkn hdvd hd hβ₁ hβ₂ hsign
  exact ⟨Φ, hIn, hSat, sum_abs_sub_le_of_one_sub_le hSat h1 h2⟩

/-- Theorem `thm:impossible2` (`arxiv_sub3.tex:194–200`): non-identifiability of $\beta^*$ from a
single sample in $\Phi_{n,k,d}$ for $d \ge k^2 / 2$ and $|\beta^*| \ge k \ln 2$. -/
theorem thm_impossible2 {n k d : ℕ} (hk4 : 4 ≤ k) (hke : Even k) (hkn : k ≤ n)
    (hdvd : (k / 2) ∣ n) (hd : k ^ 2 / 2 ≤ d) {β₁ β₂ : ℝ} (hne : β₁ ≠ β₂)
    (hβ₁ : (k : ℝ) * Real.log 2 ≤ |β₁|) (hβ₂ : (k : ℝ) * Real.log 2 ≤ |β₂|)
    (hsign : 0 ≤ β₁ * β₂) :
    ∃ Φ : KSATFormula n k, Φ.InClass d ∧ Φ.IsSatisfiable ∧ 0 < |β₁ - β₂| / 2 ∧
      ∀ est : (∀ m, (Fin m → Bool) → ℝ),
        gibbsEventProb Φ β₁ {σ | |est n σ - β₁| < |β₁ - β₂| / 2} +
            gibbsEventProb Φ β₂ {σ | |est n σ - β₂| < |β₁ - β₂| / 2} ≤
          1 + 2 * (2 : ℝ) ^ (-(n : ℤ)) ∧
        1 - (2 : ℝ) ^ (-(n : ℤ)) ≤
          max (gibbsEventProb Φ β₁ {σ | |β₁ - β₂| / 2 ≤ |est n σ - β₁|})
            (gibbsEventProb Φ β₂ {σ | |β₁ - β₂| / 2 ≤ |est n σ - β₂|}) := by
  obtain ⟨Φ, σ₀, hIn, hSat, h1, h2⟩ :=
    exists_gadget_concentration hk4 hke hkn hdvd hd hβ₁ hβ₂ hsign
  refine ⟨Φ, hIn, hSat, half_pos (abs_sub_pos.mpr hne), fun est ↦ ?_⟩
  have htri : |β₁ - β₂| / 2 ≤ |est n σ₀ - β₁| ∨ |β₁ - β₂| / 2 ≤ |est n σ₀ - β₂| := by
    by_contra hnot
    push Not at hnot
    have hdiff : |β₁ - β₂| ≤ |est n σ₀ - β₁| + |est n σ₀ - β₂| := by
      calc |β₁ - β₂|
        _ = |(est n σ₀ - β₂) - (est n σ₀ - β₁)| := by ring_nf
        _ ≤ |est n σ₀ - β₂| + |est n σ₀ - β₁| := abs_sub _ _
        _ = |est n σ₀ - β₁| + |est n σ₀ - β₂| := add_comm _ _
    linarith
  have hmax : 1 - (2 : ℝ) ^ (-(n : ℤ)) ≤
      max (gibbsEventProb Φ β₁ {σ | |β₁ - β₂| / 2 ≤ |est n σ - β₁|})
        (gibbsEventProb Φ β₂ {σ | |β₁ - β₂| / 2 ≤ |est n σ - β₂|}) := by
    rcases htri with htri₁ | htri₂
    · have hsub : ({σ₀} : Set (Fin n → Bool)) ⊆ {σ | |β₁ - β₂| / 2 ≤ |est n σ - β₁|} :=
        fun τ hτ ↦ by rcases Set.mem_singleton_iff.mp hτ; exact htri₁
      exact le_max_of_le_left
        (h1.trans ((gibbsEventProb_singleton Φ β₁ σ₀).symm.trans_le (gibbsEventProb_mono hsub)))
    · have hsub : ({σ₀} : Set (Fin n → Bool)) ⊆ {σ | |β₁ - β₂| / 2 ≤ |est n σ - β₂|} :=
        fun τ hτ ↦ by rcases Set.mem_singleton_iff.mp hτ; exact htri₂
      exact le_max_of_le_right
        (h2.trans ((gibbsEventProb_singleton Φ β₂ σ₀).symm.trans_le (gibbsEventProb_mono hsub)))
  have hsum : gibbsEventProb Φ β₁ {σ | |est n σ - β₁| < |β₁ - β₂| / 2} +
      gibbsEventProb Φ β₂ {σ | |est n σ - β₂| < |β₁ - β₂| / 2} ≤
      1 + 2 * (2 : ℝ) ^ (-(n : ℤ)) := by
    have hcomp₁ : ({σ | |est n σ - β₁| < |β₁ - β₂| / 2} : Set (Fin n → Bool)) =
        {σ | |β₁ - β₂| / 2 ≤ |est n σ - β₁|}ᶜ := by
      ext σ; simp [not_le]
    have hcomp₂ : ({σ | |est n σ - β₂| < |β₁ - β₂| / 2} : Set (Fin n → Bool)) =
        {σ | |β₁ - β₂| / 2 ≤ |est n σ - β₂|}ᶜ := by
      ext σ; simp [not_le]
    rw [hcomp₁, hcomp₂, gibbsEventProb_compl hSat β₁, gibbsEventProb_compl hSat β₂]
    have h0 : 0 ≤ (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    have hb₁ := gibbsEventProb_nonneg Φ β₁ {σ | |β₁ - β₂| / 2 ≤ |est n σ - β₁|}
    have hb₂ := gibbsEventProb_nonneg Φ β₂ {σ | |β₁ - β₂| / 2 ≤ |est n σ - β₂|}
    rcases le_max_iff.mp hmax with hleft | hright <;> linarith
  exact ⟨hsum, hmax⟩

private lemma prod_l1_dist_le {α : Type*} [Fintype α] (M : ℕ) (p q : α → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x) (hp1 : ∑ x : α, p x = 1)
    (hq1 : ∑ x : α, q x = 1) :
    ∑ τ : Fin M → α, |∏ i : Fin M, p (τ i) - ∏ i : Fin M, q (τ i)| ≤
      (M : ℝ) * ∑ x : α, |p x - q x| := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hsplit : ∑ τ : Fin (M + 1) → α,
        |∏ i : Fin (M + 1), p (τ i) - ∏ i : Fin (M + 1), q (τ i)| =
        ∑ p' : α × (Fin M → α),
          |p p'.1 * ∏ i : Fin M, p (p'.2 i) - q p'.1 * ∏ i : Fin M, q (p'.2 i)| := by
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ ↦ α)).symm _ _ fun τ ↦ ?_
      change _ = |p (τ 0) * ∏ i : Fin M, p (Fin.tail τ i) -
          q (τ 0) * ∏ i : Fin M, q (Fin.tail τ i)|
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      rfl
    rw [hsplit, Fintype.sum_prod_type]
    have hpt (x : α) (τ : Fin M → α) :
        |p x * ∏ i : Fin M, p (τ i) - q x * ∏ i : Fin M, q (τ i)| ≤
          p x * |∏ i : Fin M, p (τ i) - ∏ i : Fin M, q (τ i)| +
            |p x - q x| * ∏ i : Fin M, q (τ i) := by
      have h1 : p x * ∏ i : Fin M, p (τ i) - q x * ∏ i : Fin M, q (τ i) =
          p x * (∏ i : Fin M, p (τ i) - ∏ i : Fin M, q (τ i)) +
            (p x - q x) * ∏ i : Fin M, q (τ i) := by ring
      rw [h1]
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hp0 x),
        abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hq0 (τ i))]
    have hsum_q : ∑ τ : Fin M → α, ∏ i : Fin M, q (τ i) = 1 := by
      rw [← Fintype.prod_sum fun (_ : Fin M) (x : α) ↦ q x]
      simp [hq1]
    calc ∑ x : α, ∑ τ : Fin M → α,
          |p x * ∏ i : Fin M, p (τ i) - q x * ∏ i : Fin M, q (τ i)|
      _ ≤ ∑ x : α, ∑ τ : Fin M → α,
            (p x * |∏ i : Fin M, p (τ i) - ∏ i : Fin M, q (τ i)| +
              |p x - q x| * ∏ i : Fin M, q (τ i)) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun τ _ ↦ hpt x τ
      _ = (∑ x : α, p x) * ∑ τ : Fin M → α, |∏ i : Fin M, p (τ i) - ∏ i : Fin M, q (τ i)| +
            (∑ x : α, |p x - q x|) * ∑ τ : Fin M → α, ∏ i : Fin M, q (τ i) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ 1 * ((M : ℝ) * ∑ x : α, |p x - q x|) + (∑ x : α, |p x - q x|) * 1 := by
          rw [hp1, hsum_q]
          gcongr
      _ = ((M + 1 : ℕ) : ℝ) * ∑ x : α, |p x - q x| := by push_cast; ring

/-- Multi-sample $L^1$ bound `≤ M * 2 * 2^(-n)` for `M` independent samples
(`arxiv_sub3.tex:207–211`). -/
theorem thm_impossible2_multiSample_tv_le {n k d : ℕ} (hk4 : 4 ≤ k) (hke : Even k)
    (hkn : k ≤ n) (hdvd : (k / 2) ∣ n) (hd : k ^ 2 / 2 ≤ d) {β₁ β₂ : ℝ}
    (hβ₁ : (k : ℝ) * Real.log 2 ≤ |β₁|) (hβ₂ : (k : ℝ) * Real.log 2 ≤ |β₂|)
    (hsign : 0 ≤ β₁ * β₂) :
    ∃ Φ : KSATFormula n k, Φ.InClass d ∧ Φ.IsSatisfiable ∧
      ∀ M : ℕ,
        ∑ τ : Fin M → (Fin n → Bool),
          |∏ i : Fin M, gibbsProb Φ β₁ (τ i) - ∏ i : Fin M, gibbsProb Φ β₂ (τ i)| ≤
            (M : ℝ) * (2 * (2 : ℝ) ^ (-(n : ℤ))) := by
  obtain ⟨Φ, hIn, hSat, htv⟩ :=
    thm_impossible2_tv_le hk4 hke hkn hdvd hd hβ₁ hβ₂ hsign
  refine ⟨Φ, hIn, hSat, fun M ↦ ?_⟩
  have hprod := prod_l1_dist_le M (gibbsProb Φ β₁) (gibbsProb Φ β₂)
    (gibbsProb_nonneg Φ β₁) (gibbsProb_nonneg Φ β₂)
    (sum_gibbsProb_eq_one hSat β₁) (sum_gibbsProb_eq_one hSat β₂)
  exact hprod.trans (mul_le_mul_of_nonneg_left htv (Nat.cast_nonneg M))

/-- Remark on `thm:impossible2` (`arxiv_sub3.tex:207–216`), randomized `[0, 1]`-valued tests:
no sequence of tests can distinguish $\beta_1$ from $\beta_2$. -/
theorem remark_thm_impossible2_hypothesis_testing_real {k d : ℕ} (hk4 : 4 ≤ k) (hke : Even k)
    (hd : k ^ 2 / 2 ≤ d) {β₁ β₂ : ℝ} (hβ₂ : (k : ℝ) * Real.log 2 ≤ |β₂|)
    (hgt : |β₂| < |β₁|) (hsign : 0 ≤ β₁ * β₂) :
    ∃ Φ : ∀ t : ℕ, KSATFormula ((t + 2) * (k / 2)) k,
      (∀ t : ℕ, (Φ t).InClass d ∧ (Φ t).IsSatisfiable) ∧
      ∀ φ : (∀ t : ℕ, (Fin ((t + 2) * (k / 2)) → Bool) → ℝ),
        (∀ t σ, φ t σ ∈ Set.Icc (0 : ℝ) 1) →
        ¬ (Tendsto (fun t ↦ gibbsExpectation (Φ t) β₁ (φ t)) atTop (nhds 0) ∧
           Tendsto (fun t ↦ gibbsExpectation (Φ t) β₂ (φ t)) atTop (nhds 1)) := by
  have hβ₁ : (k : ℝ) * Real.log 2 ≤ |β₁| := hβ₂.trans hgt.le
  have hchoice (t : ℕ) : ∃ Ψ : KSATFormula ((t + 2) * (k / 2)) k,
      Ψ.InClass d ∧ Ψ.IsSatisfiable ∧
      ∑ σ : Fin ((t + 2) * (k / 2)) → Bool,
        |gibbsProb Ψ β₁ σ - gibbsProb Ψ β₂ σ| ≤ 2 * (2 : ℝ) ^ (-(((t + 2) * (k / 2) : ℕ) : ℤ)) := by
    have hkn : k ≤ (t + 2) * (k / 2) := by
      rcases hke with ⟨m, rfl⟩
      rw [show (m + m) / 2 = m by omega]
      nlinarith
    exact thm_impossible2_tv_le hk4 hke hkn (dvd_mul_left (k / 2) (t + 2)) hd hβ₁ hβ₂ hsign
  choose Φ hΦ using hchoice
  refine ⟨Φ, fun t ↦ ⟨(hΦ t).1, (hΦ t).2.1⟩, fun φ hφ ⟨ht0, ht1⟩ ↦ ?_⟩
  have hdiff_tend : Tendsto (fun t ↦ |gibbsExpectation (Φ t) β₁ (φ t) -
      gibbsExpectation (Φ t) β₂ (φ t)|) atTop (nhds 1) := by
    simpa [abs_neg] using (ht0.sub ht1).abs
  have hbound_le (t : ℕ) : |gibbsExpectation (Φ t) β₁ (φ t) -
      gibbsExpectation (Φ t) β₂ (φ t)| ≤ 2 * (1 / 2 : ℝ) ^ t := by
    have heq : gibbsExpectation (Φ t) β₁ (φ t) - gibbsExpectation (Φ t) β₂ (φ t) =
        ∑ σ : Fin ((t + 2) * (k / 2)) → Bool,
          (gibbsProb (Φ t) β₁ σ - gibbsProb (Φ t) β₂ σ) * φ t σ := by
      simp only [gibbsExpectation_def, ← Finset.sum_sub_distrib, sub_mul]
    rw [heq]
    have hle_sum : |∑ σ, (gibbsProb (Φ t) β₁ σ - gibbsProb (Φ t) β₂ σ) * φ t σ| ≤
        ∑ σ, |gibbsProb (Φ t) β₁ σ - gibbsProb (Φ t) β₂ σ| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
      rw [abs_mul]
      have hφ_abs : |φ t σ| ≤ 1 := by
        rw [abs_of_nonneg (hφ t σ).1]
        exact (hφ t σ).2
      exact mul_le_of_le_one_right (abs_nonneg _) hφ_abs
    have hpow_le : (2 : ℝ) ^ (-(((t + 2) * (k / 2) : ℕ) : ℤ)) ≤ (1 / 2 : ℝ) ^ t := by
      have hnt : t ≤ (t + 2) * (k / 2) := by
        have hk2 : 1 ≤ k / 2 := by omega
        nlinarith
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hnt)
    exact hle_sum.trans ((hΦ t).2.2.trans (mul_le_mul_of_nonneg_left hpow_le (by norm_num)))
  have hpow_tend : Tendsto (fun t : ℕ ↦ 2 * (1 / 2 : ℝ) ^ t) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  have hle_lim : (1 : ℝ) ≤ 0 := le_of_tendsto_of_tendsto hdiff_tend hpow_tend
    (Filter.Eventually.of_forall hbound_le)
  norm_num at hle_lim

/-- Remark on `thm:impossible2` (`arxiv_sub3.tex:207–216`): no sequence of Boolean test
functions $\phi_t$ satisfies both $\E_{\beta_1}[\phi_t] \to 0$ and
$\E_{\beta_2}[\phi_t] \to 1$. -/
theorem remark_thm_impossible2_hypothesis_testing {k d : ℕ} (hk4 : 4 ≤ k) (hke : Even k)
    (hd : k ^ 2 / 2 ≤ d) {β₁ β₂ : ℝ} (hβ₂ : (k : ℝ) * Real.log 2 ≤ |β₂|)
    (hgt : |β₂| < |β₁|) (hsign : 0 ≤ β₁ * β₂) :
    ∃ Φ : ∀ t : ℕ, KSATFormula ((t + 2) * (k / 2)) k,
      (∀ t : ℕ, (Φ t).InClass d ∧ (Φ t).IsSatisfiable) ∧
      ∀ φ : (∀ t : ℕ, (Fin ((t + 2) * (k / 2)) → Bool) → Bool),
        ¬ (Tendsto (fun t ↦ gibbsExpectation (Φ t) β₁ (fun σ ↦ if φ t σ then 1 else 0))
              atTop (nhds 0) ∧
           Tendsto (fun t ↦ gibbsExpectation (Φ t) β₂ (fun σ ↦ if φ t σ then 1 else 0))
              atTop (nhds 1)) := by
  obtain ⟨Φ, hΦ, hno⟩ := remark_thm_impossible2_hypothesis_testing_real hk4 hke hd hβ₂ hgt hsign
  refine ⟨Φ, hΦ, fun φ hboth ↦ hno (fun t σ ↦ if φ t σ then (1 : ℝ) else 0) (fun t σ ↦ ?_) hboth⟩
  cases φ t σ <;> simp

/-- Non-vacuity witness for `thm_impossible2` at `k = 4, d = 8, n = 4, β* = 4 * Real.log 2`. -/
theorem thm_impossible2_nonvacuous :
    4 ≤ (4 : ℕ) ∧ Even (4 : ℕ) ∧ (4 : ℕ) ≤ 4 ∧ (4 / 2 : ℕ) ∣ 4 ∧ (4 : ℕ) ^ 2 / 2 ≤ 8 ∧
      (4 : ℝ) * Real.log 2 ≤ |(4 : ℝ) * Real.log 2| ∧
      (4 : ℝ) * Real.log 2 ≤ |(8 : ℝ) * Real.log 2| ∧
      (4 : ℝ) * Real.log 2 ≠ (8 : ℝ) * Real.log 2 ∧
      0 ≤ ((4 : ℝ) * Real.log 2) * ((8 : ℝ) * Real.log 2) ∧
      ∃ Φ : KSATFormula 4 4, Φ.InClass 8 ∧ Φ.IsSatisfiable ∧
        1 - (2 : ℝ) ^ (-(4 : ℤ)) ≤ gibbsProb Φ (4 * Real.log 2) (allTrue 4) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨le_rfl, ⟨2, rfl⟩, le_rfl, ⟨2, rfl⟩, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
  · rw [abs_of_nonneg (by positivity)]; linarith
  · intro heq; linarith
  · positivity
  · have hk4 : (4 : ℕ) ≤ 4 := le_rfl
    have hke : Even (4 : ℕ) := ⟨2, rfl⟩
    have hkn : (4 : ℕ) ≤ 4 := le_rfl
    refine ⟨psi0 4 4 hk4 hke hkn, ?_, ?_,
      psi0_gibbsProb_allTrue_ge_one_sub hk4 hke hkn ⟨2, rfl⟩ le_rfl⟩
    · rw [psi0_def]; exact psi0Perm_inClass 1 4 hk4 hke hkn (by norm_num)
    · refine KSATFormula.isSatisfiable_iff.mpr ⟨allTrue 4, ?_⟩
      rw [psi0_def]; exact allTrue_satisfies_psi0Perm 1 4 hk4 hke hkn

end Papers.arxiv_2502_07135
