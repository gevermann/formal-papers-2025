module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Clarkson, Konstantin Avrachenkov,
   Eitan Altman, "Queues with inspection cost: To see or not to see?", arXiv:2503.13232 (v1),
   https://arxiv.org/abs/2503.13232, DOI: https://doi.org/10.1007/s11134-025-09940-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13232.MonotonicityAndEquilibrium

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reward Scenarios and No-Inspection Equilibrium Boundaries

Formalizes the three reward scenarios of Section 4 (`sec:find_eq`), Lemma 5 (`lem:Scen1_prop`),
Proposition 6 (`lem:Scen3_prop`), the Section 4.1 unobservable equilibrium probability
`\tilde{P}_J`, and the no-inspection boundary curves `C_{I,0}^1(R)`, `C_{I,0}^{2,3}(R)`, and
`C_{I,0}(R)` together with their continuity, piecewise differentiability, monotonicity,
positivity, and `R → ∞` limit (Table 1 `tab:HR_no_custs`, Proposition 7 `thm:no_toll`, and
Appendix A `append:proofs_no_custs`).

## Main declarations

- `Scenario1`, `Scenario2`, `Scenario3`, `scenario_trichotomy`: the three reward regimes
  partitioning `R > c_w / μ`.
- `lemma5_scenario1_iff`: Lemma 5 (`lem:Scen1_prop`), characterizing Scenario 1 via
  `∀ P_I P_J, U_J(P_I, P_J) > 0`.
- `proposition6_scenario3_iff`: Proposition 6 (`lem:Scen3_prop`), characterizing Scenario 3 via
  `U_J(1, 0) ≤ 0` and proving `n_e = 1`.
- `blindJoinEquilNoInspect` (`\tilde{P}_J`): Section 4.1 equilibrium blindly-joining probability
  when `P_I = 0` in Scenarios 2 and 3.
- `costNoInspect1` (`C_{I,0}^1`), `costNoInspect23` (`C_{I,0}^{2,3}`), `costNoInspect` (`C_{I,0}`),
  and their analytic properties from Section 4.1, Proposition 7, and Appendix A.

## Source correspondence

- `PriceofInfo.tex`, Section 4 (`sec:find_eq`), Lemma 5
  (`lem:Scen1_prop`), Proposition 6 (`lem:Scen3_prop`), Section 4.1 (`sec:no_custs`), Table 1
  (`tab:HR_no_custs`), Proposition 7 (`thm:no_toll`), and Appendix A (`append:proofs_no_custs`).

## Formalization Notes

- None in this module.
-/

public section

namespace Papers.arxiv_2503_13232

noncomputable section

/-- Scenario 1 (`sec:find_eq`): `R > c_w / (μ - λ)`. -/
def Scenario1 (lam mu R c_w : ℝ) : Prop :=
  c_w / (mu - lam) < R

lemma scenario1_def (lam mu R c_w : ℝ) :
    Scenario1 lam mu R c_w = (c_w / (mu - lam) < R) := by
  dsimp only [Scenario1]

@[simp]
lemma scenario1_iff {lam mu R c_w : ℝ} :
    Scenario1 lam mu R c_w ↔ c_w / (mu - lam) < R := by
  rw [scenario1_def]

/-- Scenario 2 (`sec:find_eq`): `c_w * (2 / μ - 1 / (μ + λ)) < R ≤ c_w / (μ - λ)`. -/
def Scenario2 (lam mu R c_w : ℝ) : Prop :=
  c_w * (2 / mu - 1 / (mu + lam)) < R ∧ R ≤ c_w / (mu - lam)

lemma scenario2_def (lam mu R c_w : ℝ) :
    Scenario2 lam mu R c_w =
      (c_w * (2 / mu - 1 / (mu + lam)) < R ∧ R ≤ c_w / (mu - lam)) := by
  dsimp only [Scenario2]

@[simp]
lemma scenario2_iff {lam mu R c_w : ℝ} :
    Scenario2 lam mu R c_w ↔ c_w * (2 / mu - 1 / (mu + lam)) < R ∧ R ≤ c_w / (mu - lam) := by
  rw [scenario2_def]

/-- Scenario 3 (`sec:find_eq`): `c_w / μ < R ≤ c_w * (2 / μ - 1 / (μ + λ))`. -/
def Scenario3 (lam mu R c_w : ℝ) : Prop :=
  c_w / mu < R ∧ R ≤ c_w * (2 / mu - 1 / (mu + lam))

lemma scenario3_def (lam mu R c_w : ℝ) :
    Scenario3 lam mu R c_w =
      (c_w / mu < R ∧ R ≤ c_w * (2 / mu - 1 / (mu + lam))) := by
  dsimp only [Scenario3]

@[simp]
lemma scenario3_iff {lam mu R c_w : ℝ} :
    Scenario3 lam mu R c_w ↔ c_w / mu < R ∧ R ≤ c_w * (2 / mu - 1 / (mu + lam)) := by
  rw [scenario3_def]

/-- Ordering among the scenario boundary thresholds under `0 < λ < μ` and `c_w > 0`. -/
lemma scenario_thresholds_lt {lam mu R c_w : ℝ} (hp : IsValidBaseParams lam mu R c_w) :
    c_w / mu < c_w * (2 / mu - 1 / (mu + lam)) ∧
      c_w * (2 / mu - 1 / (mu + lam)) < 2 * c_w / mu ∧
      c_w * (2 / mu - 1 / (mu + lam)) < c_w / (mu - lam) := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hlam : 0 < lam := hp_raw.1
  have hlmu : lam < mu := hp_raw.2.1
  have hcw : 0 < c_w := hp_raw.2.2.1
  have hmu : 0 < mu := hp.mu_pos
  have hml : 0 < mu - lam := sub_pos.mpr hlmu
  have hmplus : 0 < mu + lam := add_pos hmu hlam
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 1 / mu < 2 / mu - 1 / (mu + lam) := by
      have hdiff : (2 / mu - 1 / (mu + lam)) - 1 / mu = lam / (mu * (mu + lam)) := by
        field_simp
        ring
      linarith [div_pos hlam (mul_pos hmu hmplus)]
    have hmul := mul_lt_mul_of_pos_left h1 hcw
    rwa [mul_one_div] at hmul
  · have hpos : 0 < 1 / (mu + lam) := one_div_pos.mpr hmplus
    have hmul := mul_lt_mul_of_pos_left (sub_lt_self (2 / mu) hpos) hcw
    have hrhs : c_w * (2 / mu) = 2 * c_w / mu := by ring
    linarith
  · have h1 : 2 / mu - 1 / (mu + lam) < 1 / (mu - lam) := by
      have hdiff : 1 / (mu - lam) - (2 / mu - 1 / (mu + lam)) =
          2 * lam ^ 2 / (mu * (mu - lam) * (mu + lam)) := by
        field_simp
        ring
      have hnum : 0 < 2 * lam ^ 2 := by positivity
      have hden : 0 < mu * (mu - lam) * (mu + lam) := mul_pos (mul_pos hmu hml) hmplus
      linarith [div_pos hnum hden]
    have hmul := mul_lt_mul_of_pos_left h1 hcw
    rwa [mul_one_div] at hmul

/-- Every valid parameter tuple falls into Scenario 1, Scenario 2, or Scenario 3. -/
lemma scenario_trichotomy {lam mu R c_w : ℝ} (hp : IsValidBaseParams lam mu R c_w) :
    Scenario1 lam mu R c_w ∨ Scenario2 lam mu R c_w ∨ Scenario3 lam mu R c_w := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hR_gt : c_w / mu < R := (div_lt_iff₀ hp.mu_pos).2 hp_raw.2.2.2
  by_cases h1 : c_w / (mu - lam) < R
  · exact Or.inl (scenario1_iff.mpr h1)
  · by_cases h2 : c_w * (2 / mu - 1 / (mu + lam)) < R
    · exact Or.inr (Or.inl (scenario2_iff.mpr ⟨h2, not_lt.mp h1⟩))
    · exact Or.inr (Or.inr (scenario3_iff.mpr ⟨hR_gt, not_lt.mp h2⟩))

/-- Lemma 5 (`lem:Scen1_prop`): `U_J(P_I, P_J) > 0` for all valid strategies `(P_I, P_J)` if and
only if the reward `R` lies in Scenario 1 (`R > c_w / (μ - λ)`). -/
theorem lemma5_scenario1_iff {lam mu R c_w : ℝ} (hp : IsValidBaseParams lam mu R c_w) :
    (∀ P_I P_J, IsValidStrategy P_I P_J → 0 < utilityJoin lam mu R c_w P_I P_J) ↔
      Scenario1 lam mu R c_w := by
  have hs01 : IsValidStrategy 0 1 := isValidStrategy_iff.mpr ⟨le_rfl, zero_le_one, by norm_num⟩
  have hUJ01 : utilityJoin lam mu R c_w 0 1 = R - c_w / (mu - lam) := by
    rw [utilityJoin_zero_left hp zero_le_one le_rfl, mul_one]
  rw [scenario1_iff]
  constructor
  · intro h
    have h01 := h 0 1 hs01
    rw [hUJ01] at h01
    linarith
  · intro hS1 P_I P_J hs
    have hs_raw := isValidStrategy_iff.mp hs
    have h1 : utilityJoin lam mu R c_w (1 - P_J) P_J ≤ utilityJoin lam mu R c_w P_I P_J := by
      set d := 1 - P_J - P_I
      have hd_nonneg : 0 ≤ d := by linarith [hs_raw.2.2]
      by_cases hd0 : d = 0
      · have heq : 1 - P_J = P_I := by linarith
        rw [heq]
      · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
        have hs_mid : IsValidStrategy (P_I + d) P_J := by
          rw [isValidStrategy_iff]
          exact ⟨by linarith [hs_raw.1], hs_raw.2.1, by linarith⟩
        have hm := (lemma2_utilityJoin_mono hp hs hd_pos).2.1 hs_mid
        rw [show P_I + d = 1 - P_J by ring] at hm
        exact hm.le
    have h2 : utilityJoin lam mu R c_w 0 1 ≤ utilityJoin lam mu R c_w (1 - P_J) P_J := by
      have hs_mid : IsValidStrategy (1 - P_J) P_J := by
        rw [isValidStrategy_iff]
        exact ⟨by linarith [hs_raw.1, hs_raw.2.2], hs_raw.2.1, by linarith⟩
      set d := 1 - P_J
      have hd_nonneg : 0 ≤ d := by linarith [hs_raw.1, hs_raw.2.2]
      by_cases hd0 : d = 0
      · have hPJ1 : P_J = 1 := by linarith
        rw [hd0, hPJ1]
      · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
        have hs01' : IsValidStrategy (1 - P_J - d) (P_J + d) := by
          convert hs01 using 1 <;> ring
        have hm := (lemma2_utilityJoin_mono hp hs_mid hd_pos).2.2 hs01'
        rw [show 1 - P_J - d = 0 by ring, show P_J + d = 1 by ring] at hm
        exact hm.le
    have hpos : 0 < utilityJoin lam mu R c_w 0 1 := by rw [hUJ01]; linarith
    linarith

/-- Any Nash equilibrium in Scenario 1 satisfies `P_B = 0`, i.e., `P_I + P_J = 1`. -/
lemma scenario1_eq_noBalk {lam mu R c_w C_I P_I P_J : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hS1 : Scenario1 lam mu R c_w)
    (heq : IsNashEquilibrium lam mu R c_w C_I P_I P_J) :
    balkProb P_I P_J = 0 ∧ P_I + P_J = 1 := by
  rw [isNashEquilibrium_def] at heq
  rcases heq with ⟨hs, _, _, hB⟩
  have hs_raw := isValidStrategy_iff.mp hs
  have hpos := (lemma5_scenario1_iff hp).2 hS1 P_I P_J hs
  have hnot : ¬ 0 < balkProb P_I P_J := fun hb ↦ by linarith [(hB hb).2]
  have hb0 : balkProb P_I P_J = 0 := by
    rw [balkProb_apply] at hnot ⊢
    linarith [hs_raw.2.2]
  refine ⟨hb0, ?_⟩
  rw [balkProb_apply] at hb0
  linarith

/-- Proposition 6 (`lem:Scen3_prop`): `U_J(1, 0) ≤ 0` if and only if `R` lies in Scenario 3,
and both imply `naorThreshold mu R c_w = 1`. -/
theorem proposition6_scenario3_iff {lam mu R c_w : ℝ} (hp : IsValidBaseParams lam mu R c_w) :
    (utilityJoin lam mu R c_w 1 0 ≤ 0 ↔ Scenario3 lam mu R c_w) ∧
      (Scenario3 lam mu R c_w → naorThreshold mu R c_w = 1) := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hlam : 0 < lam := hp_raw.1
  have hlmu : lam < mu := hp_raw.2.1
  have hcw : 0 < c_w := hp_raw.2.2.1
  have hR_gt : c_w / mu < R := (div_lt_iff₀ hp.mu_pos).2 hp_raw.2.2.2
  have hmu : 0 < mu := hp.mu_pos
  have hmplus : 0 < mu + lam := add_pos hmu hlam
  have hml : 0 < mu - lam := sub_pos.mpr hlmu
  have hS3_ne1 : Scenario3 lam mu R c_w → naorThreshold mu R c_w = 1 := by
    intro hS3
    rw [scenario3_iff] at hS3
    have hlt2 := (scenario_thresholds_lt hp).2.1
    rw [naorThreshold_eq_iff hcw le_rfl]
    refine ⟨?_, ?_⟩
    · simp only [Nat.cast_one, one_mul]
      exact hp_raw.2.2.2
    · have hcast : ((1 + 1 : ℕ) : ℝ) * c_w = 2 * c_w := by push_cast; ring
      rw [hcast]
      exact (le_div_iff₀ hmu).1 (by linarith)
  refine ⟨?_, hS3_ne1⟩
  have hUJ10 : utilityJoin lam mu R c_w 1 0 ≤ 0 ↔
      R ≤ c_w * (1 - (lam / mu) ^ (naorThreshold mu R c_w + 1) -
        (1 - lam / mu) * ((naorThreshold mu R c_w : ℝ) + 1) *
          (lam / mu) ^ (naorThreshold mu R c_w + 1)) /
        ((mu - lam) * (1 - (lam / mu) ^ (naorThreshold mu R c_w + 1))) := by
    rw [utilityJoin_one_zero hp, trafficIntensity_apply, sub_nonpos]
  by_cases hne : naorThreshold mu R c_w = 1
  · have hsimp :
        c_w * (1 - (lam / mu) ^ (1 + 1) - (1 - lam / mu) * ((1 : ℝ) + 1) *
          (lam / mu) ^ (1 + 1)) /
          ((mu - lam) * (1 - (lam / mu) ^ (1 + 1))) =
        c_w * (2 / mu - 1 / (mu + lam)) := by
      have h1r : 1 - (lam / mu) ^ 2 ≠ 0 := by
        have hr0 : 0 ≤ lam / mu := div_nonneg hlam.le hmu.le
        have hr1 : lam / mu < 1 := (div_lt_one hmu).2 hlmu
        have hsq : (lam / mu) ^ 2 < 1 := pow_lt_one₀ hr0 hr1 (by decide)
        linarith
      have hden_ne : (mu - lam) * (1 - (lam / mu) ^ 2) ≠ 0 := mul_ne_zero hml.ne' h1r
      rw [show (1 + 1 : ℕ) = 2 by decide]
      rw [div_eq_iff hden_ne]
      field_simp [hmu.ne', hmplus.ne']
      ring
    constructor
    · intro hUJ
      rw [hUJ10, hne] at hUJ
      push_cast at hUJ
      rw [hsimp] at hUJ
      exact scenario3_iff.mpr ⟨hR_gt, hUJ⟩
    · intro hS3
      rw [hUJ10, hne]
      push_cast
      rw [hsimp]
      exact (scenario3_iff.mp hS3).2
  · have hn1 := one_le_naorThreshold hcw hp_raw.2.2.2
    have hgt1 : 1 < naorThreshold mu R c_w := by omega
    have hS3_false : ¬ Scenario3 lam mu R c_w := fun h ↦ hne (hS3_ne1 h)
    have hUJ_gt0 : 0 < utilityJoin lam mu R c_w 1 0 := by
      set n := naorThreshold mu R c_w
      set r := lam / mu
      have hr_pos : 0 < r := div_pos hlam hmu
      have hr_lt1 : r < 1 := (div_lt_one hmu).2 hlmu
      have hn_mul : (n : ℝ) * c_w / mu < R :=
        (div_lt_iff₀ hmu).2 (naorThreshold_mul_lt hcw hp_raw.2.2.2)
      have h1r : 1 - r ≠ 0 := by linarith
      have hden_pos : 0 < ∑ i ∈ Finset.range (n + 1), r ^ i :=
        Finset.sum_pos (fun i _ ↦ pow_pos hr_pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      have hsum_neg : ∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1 - (n : ℝ)) * r ^ i < 0 := by
        have hsplit : ∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1 - (n : ℝ)) * r ^ i =
            ((∑ i ∈ Finset.range n, ((i : ℝ) + 1 - (n : ℝ)) * r ^ i) + r ^ n) := by
          rw [Finset.sum_range_succ]
          ring
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt1
        have h0 : 1 - (n : ℝ) + r ^ n < 0 := by
          have hpow : r ^ n < 1 := pow_lt_one₀ hr_pos.le hr_lt1 (by omega)
          linarith
        have hrest : ∑ i ∈ Finset.range n, ((i : ℝ) + 1 - (n : ℝ)) * r ^ i ≤
            (1 - (n : ℝ)) * r ^ 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < n))]
          have hzero_term : ((0 : ℕ) + 1 - (n : ℝ)) * r ^ 0 = (1 - (n : ℝ)) * r ^ 0 := by
            push_cast; ring
          rw [hzero_term]
          have hle0 : ∑ i ∈ (Finset.range n).erase 0, ((i : ℝ) + 1 - (n : ℝ)) * r ^ i ≤ 0 := by
            refine Finset.sum_nonpos fun i hi ↦ ?_
            have him : i < n := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
            have hcoef : (i : ℝ) + 1 - (n : ℝ) ≤ 0 := by
              have : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr him
              push_cast at this
              linarith
            exact mul_nonpos_of_nonpos_of_nonneg hcoef (pow_nonneg hr_pos.le _)
          linarith
        simp only [pow_zero, mul_one] at hrest
        linarith
      have hgeom : (1 - r ^ (n + 1)) = (1 - r) * ∑ i ∈ Finset.range (n + 1), r ^ i := by
        have h := geom_sum_mul r (n + 1)
        linarith
      have harith : (∑ i ∈ Finset.range (n + 1), r ^ i) - ((n : ℝ) + 1) * r ^ (n + 1) =
          (1 - r) * ∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) * r ^ i := by
        clear hsum_neg hn_mul hS3_false hUJ10 hS3_ne1 hgt1 hn1 hne hden_pos hgeom
        induction n with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ (fun i ↦ r ^ i) (k + 1),
            Finset.sum_range_succ (fun i ↦ ((i : ℝ) + 1) * r ^ i) (k + 1), mul_add,
            sub_eq_iff_eq_add.mp ih]
          push_cast
          ring
      have hident :
          (1 - r ^ (n + 1) - (1 - r) * ((n : ℝ) + 1) * r ^ (n + 1)) /
            ((mu - lam) * (1 - r ^ (n + 1))) - (n : ℝ) / mu =
          (∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1 - (n : ℝ)) * r ^ i) /
            (mu * ∑ i ∈ Finset.range (n + 1), r ^ i) := by
        have h1rn : 1 - r ^ (n + 1) ≠ 0 :=
          (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr_lt1 (Nat.succ_ne_zero _))).ne'
        have hsplit_num :
            (∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1 - (n : ℝ)) * r ^ i) =
            (∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) * r ^ i) -
              (n : ℝ) * ∑ i ∈ Finset.range (n + 1), r ^ i := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsplit_num]
        have harith' : (∑ i ∈ Finset.range (n + 1), ((i : ℝ) + 1) * r ^ i) =
            ((∑ i ∈ Finset.range (n + 1), r ^ i) - ((n : ℝ) + 1) * r ^ (n + 1)) / (1 - r) := by
          rw [eq_div_iff h1r, mul_comm]; exact harith.symm
        rw [harith']
        have hmu_r : mu - lam = mu * (1 - r) := by
          change mu - lam = mu * (1 - lam / mu)
          field_simp [hmu.ne']
        rw [hmu_r]
        generalize hS_eq : ∑ i ∈ Finset.range (n + 1), r ^ i = S at hgeom hden_pos ⊢
        rw [hgeom] at h1rn ⊢
        have hS_ne : S ≠ 0 := hden_pos.ne'
        have hmu_ne : mu ≠ 0 := hmu.ne'
        field_simp [hmu_ne, h1r, hS_ne, h1rn]
      have hfrac_neg :
          c_w * (1 - r ^ (n + 1) - (1 - r) * ((n : ℝ) + 1) * r ^ (n + 1)) /
            ((mu - lam) * (1 - r ^ (n + 1))) <
          (n : ℝ) * c_w / mu := by
        have hlt := div_neg_of_neg_of_pos hsum_neg (mul_pos hmu hden_pos)
        rw [← hident] at hlt
        have hcw_lt := mul_lt_mul_of_pos_left (sub_lt_zero.mp hlt) hcw
        have hlhs : c_w * ((1 - r ^ (n + 1) - (1 - r) * ((n : ℝ) + 1) * r ^ (n + 1)) /
            ((mu - lam) * (1 - r ^ (n + 1)))) =
            c_w * (1 - r ^ (n + 1) - (1 - r) * ((n : ℝ) + 1) * r ^ (n + 1)) /
            ((mu - lam) * (1 - r ^ (n + 1))) := by ring
        have hrhs : c_w * ((n : ℝ) / mu) = (n : ℝ) * c_w / mu := by ring
        linarith
      rw [utilityJoin_one_zero hp]
      change 0 < R - c_w * (1 - (trafficIntensity lam mu) ^ (n + 1) -
        (1 - trafficIntensity lam mu) * ((n : ℝ) + 1) * (trafficIntensity lam mu) ^ (n + 1)) /
        ((mu - lam) * (1 - (trafficIntensity lam mu) ^ (n + 1)))
      rw [trafficIntensity_apply]
      change 0 < R - c_w * (1 - r ^ (n + 1) - (1 - r) * ((n : ℝ) + 1) * r ^ (n + 1)) /
        ((mu - lam) * (1 - r ^ (n + 1)))
      linarith
    exact ⟨fun hle ↦ False.elim (not_lt.mpr hle hUJ_gt0), fun hS3 ↦ False.elim (hS3_false hS3)⟩

/-- Equilibrium blindly-joining probability `\tilde{P}_J = (R μ - c_w) / (R λ)` when `P_I = 0`
in Scenarios 2 and 3 (Section 4.1). -/
def blindJoinEquilNoInspect (lam mu R c_w : ℝ) : ℝ :=
  (R * mu - c_w) / (R * lam)

lemma blindJoinEquilNoInspect_def (lam mu R c_w : ℝ) :
    blindJoinEquilNoInspect lam mu R c_w = (R * mu - c_w) / (R * lam) := by
  dsimp only [blindJoinEquilNoInspect]

@[simp]
lemma blindJoinEquilNoInspect_apply (lam mu R c_w : ℝ) :
    blindJoinEquilNoInspect lam mu R c_w = (R * mu - c_w) / (R * lam) := by
  rw [blindJoinEquilNoInspect_def]

/-- Properties of `\tilde{P}_J`: `0 < \tilde{P}_J`, `\tilde{P}_J ≤ 1` iff `R ≤ c_w / (μ - λ)`,
`\tilde{P}_J = 1` at `R = c_w / (μ - λ)`, and `U_J(0, \tilde{P}_J) = 0` when `\tilde{P}_J ≤ 1`. -/
lemma blindJoinEquilNoInspect_props {lam mu R c_w : ℝ} (hp : IsValidBaseParams lam mu R c_w) :
    0 < blindJoinEquilNoInspect lam mu R c_w ∧
      (blindJoinEquilNoInspect lam mu R c_w ≤ 1 ↔ R ≤ c_w / (mu - lam)) ∧
      (blindJoinEquilNoInspect lam mu R c_w ≤ 1 →
        utilityJoin lam mu R c_w 0 (blindJoinEquilNoInspect lam mu R c_w) = 0) := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hlam : 0 < lam := hp_raw.1
  have hlmu : lam < mu := hp_raw.2.1
  have hcw : 0 < c_w := hp_raw.2.2.1
  have hR : 0 < R := hp.reward_pos
  have hml : 0 < mu - lam := sub_pos.mpr hlmu
  have hRlam : 0 < R * lam := mul_pos hR hlam
  rw [blindJoinEquilNoInspect_apply]
  refine ⟨div_pos (sub_pos.mpr hp_raw.2.2.2) hRlam, ?_, fun hle ↦ ?_⟩
  · rw [div_le_one hRlam, le_div_iff₀ hml]
    constructor <;> intro h <;> nlinarith
  · rw [utilityJoin_zero_left hp (div_pos (sub_pos.mpr hp_raw.2.2.2) hRlam).le hle]
    have hsimp : mu - lam * ((R * mu - c_w) / (R * lam)) = c_w / R := by
      field_simp [hR.ne', hlam.ne']
      ring
    rw [hsimp, div_div_eq_mul_div, mul_div_cancel_left₀ _ hcw.ne', sub_self]

/-- Boundary curve `C_{I,0}^1(R)` (Table 1, `tab:HR_no_custs`) for `P_I = 0` in Scenario 1. -/
def costNoInspect1 (lam mu R c_w : ℝ) : ℝ :=
  let n := naorThreshold mu R c_w
  let r := trafficIntensity lam mu
  r ^ n * (c_w * (n : ℝ) / mu + c_w / (mu - lam) - R)

lemma costNoInspect1_def (lam mu R c_w : ℝ) :
    costNoInspect1 lam mu R c_w =
      trafficIntensity lam mu ^ naorThreshold mu R c_w *
        (c_w * (naorThreshold mu R c_w : ℝ) / mu + c_w / (mu - lam) - R) := by
  dsimp only [costNoInspect1]

/-- Boundary curve `C_{I,0}^{2,3}(R)` (Table 1, `tab:HR_no_custs`) for `P_I = 0` in Scenarios 2
and 3. -/
def costNoInspect23 (mu R c_w : ℝ) : ℝ :=
  let n := naorThreshold mu R c_w
  (n : ℝ) * c_w / mu * (1 - c_w / (R * mu)) ^ n

lemma costNoInspect23_def (mu R c_w : ℝ) :
    costNoInspect23 mu R c_w =
      (naorThreshold mu R c_w : ℝ) * c_w / mu * (1 - c_w / (R * mu)) ^ naorThreshold mu R c_w := by
  dsimp only [costNoInspect23]

/-- Piecewise boundary curve `C_{I,0}(R)` (Proposition 7, `thm:no_toll`). -/
def costNoInspect (lam mu R c_w : ℝ) : ℝ :=
  if R ≤ c_w / (mu - lam) then
    costNoInspect23 mu R c_w
  else
    costNoInspect1 lam mu R c_w

lemma costNoInspect_def (lam mu R c_w : ℝ) :
    costNoInspect lam mu R c_w =
      if R ≤ c_w / (mu - lam) then
        costNoInspect23 mu R c_w
      else
        costNoInspect1 lam mu R c_w := by
  dsimp only [costNoInspect]

/-- Across all valid parameters, `C_{I,0}^1(R) ≤ C_I ↔ U_I(0, 1) ≤ U_J(0, 1)`. -/
lemma costNoInspect1_le_iff_utilityInspect_le_utilityJoin {lam mu R c_w C_I : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) :
    costNoInspect1 lam mu R c_w ≤ C_I ↔
      utilityInspect lam mu R c_w C_I 0 1 ≤ utilityJoin lam mu R c_w 0 1 := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hml : mu - lam ≠ 0 := (sub_pos.mpr hp_raw.2.1).ne'
  rw [costNoInspect1_def, utilityInspect_zero_left hp zero_le_one le_rfl,
    utilityJoin_zero_left hp zero_le_one le_rfl]
  change (trafficIntensity lam mu) ^ _ * _ ≤ C_I ↔ _
  simp only [trafficIntensity_apply, mul_one]
  set n := naorThreshold mu R c_w
  set r := lam / mu
  have hmu_r : mu - lam = mu * (1 - r) := by
    change mu - lam = mu * (1 - lam / mu)
    field_simp [hp.mu_pos.ne']
  have hident :
      (R * (1 - r ^ n) - c_w * (1 + (n : ℝ) * r ^ (n + 1) - ((n : ℝ) + 1) * r ^ n) /
        (mu - lam)) - (R - c_w / (mu - lam)) =
      r ^ n * (c_w * (n : ℝ) / mu + c_w / (mu - lam) - R) := by
    rw [hmu_r]
    have hp1 : r ^ (n + 1) = r ^ n * r := pow_succ r n
    have h1r : 1 - r ≠ 0 := by
      have : r < 1 := (div_lt_one hp.mu_pos).2 hp_raw.2.1
      linarith
    have hmu_ne : mu ≠ 0 := hp.mu_pos.ne'
    rw [hp1]
    field_simp [hmu_ne, h1r]
    ring
  rw [sub_eq_iff_eq_add.mp hident]
  constructor <;> intro h <;> linarith

/-- When `R ≤ c_w / (μ - λ)`, `C_{I,0}^{2,3}(R) ≤ C_I ↔ U_I(0, \tilde{P}_J) ≤ 0`. -/
lemma costNoInspect23_le_iff_utilityInspect_le_zero {lam mu R c_w C_I : ℝ}
    (hp : IsValidBaseParams lam mu R c_w) (hR : R ≤ c_w / (mu - lam)) :
    costNoInspect23 mu R c_w ≤ C_I ↔
      utilityInspect lam mu R c_w C_I 0 (blindJoinEquilNoInspect lam mu R c_w) ≤ 0 := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hlam : 0 < lam := hp_raw.1
  have hcw : 0 < c_w := hp_raw.2.2.1
  have hmu : 0 < mu := hp.mu_pos
  have hR_pos : 0 < R := hp.reward_pos
  obtain ⟨hPJ_pos, hPJ_le_iff, _⟩ := blindJoinEquilNoInspect_props hp
  have hPJ_le1 : blindJoinEquilNoInspect lam mu R c_w ≤ 1 := hPJ_le_iff.2 hR
  rw [costNoInspect23_def, utilityInspect_zero_left hp hPJ_pos.le hPJ_le1]
  change _ ≤ C_I ↔ _ - C_I ≤ 0
  rw [blindJoinEquilNoInspect_apply, trafficIntensity_apply]
  set n := naorThreshold mu R c_w
  have hrp : lam / mu * ((R * mu - c_w) / (R * lam)) = 1 - c_w / (R * mu) := by
    field_simp [hmu.ne', hlam.ne', hR_pos.ne']
  have hden : mu - lam * ((R * mu - c_w) / (R * lam)) = c_w / R := by
    field_simp [hlam.ne', hR_pos.ne']
    ring
  rw [hrp, hden]
  set p := 1 - c_w / (R * mu)
  have hp1 : p ^ (n + 1) = p ^ n * p := pow_succ p n
  have hident :
      R * (1 - p ^ n) - c_w * (1 + (n : ℝ) * p ^ (n + 1) - ((n : ℝ) + 1) * p ^ n) / (c_w / R) =
      (n : ℝ) * c_w / mu * p ^ n := by
    rw [hp1]
    have hp_val : p = 1 - c_w / (R * mu) := rfl
    field_simp [hcw.ne', hR_pos.ne', hmu.ne']
    rw [hp_val]
    field_simp [hcw.ne', hR_pos.ne', hmu.ne']
    ring
  rw [hident]
  constructor <;> intro h <;> linarith

/-- `C_{I,0}^1` and `C_{I,0}^{2,3}` coincide at `R = c_w / (μ - λ)` (Section 4.1). -/
lemma costNoInspect1_eq_costNoInspect23_at_boundary {lam mu c_w : ℝ}
    (hlam : 0 < lam) (hlmu : lam < mu) (hcw : 0 < c_w) :
    costNoInspect1 lam mu (c_w / (mu - lam)) c_w =
      costNoInspect23 mu (c_w / (mu - lam)) c_w := by
  have hmu : 0 < mu := lt_trans hlam hlmu
  have hml : 0 < mu - lam := sub_pos.mpr hlmu
  rw [costNoInspect1_def, costNoInspect23_def, trafficIntensity_apply]
  set n := naorThreshold mu (c_w / (mu - lam)) c_w
  have harg : 1 - c_w / (c_w / (mu - lam) * mu) = lam / mu := by
    field_simp [hcw.ne', hmu.ne', hml.ne']
    ring
  have hlin : c_w * (n : ℝ) / mu + c_w / (mu - lam) - c_w / (mu - lam) = (n : ℝ) * c_w / mu := by
    ring
  rw [harg, hlin]
  ring

/-- Positivity of `C_{I,0}^1`, `C_{I,0}^{2,3}`, and `C_{I,0}` for all valid parameters
(Appendix A). -/
lemma costNoInspect_pos {lam mu R c_w : ℝ} (hp : IsValidBaseParams lam mu R c_w) :
    0 < costNoInspect1 lam mu R c_w ∧
      0 < costNoInspect23 mu R c_w ∧
      0 < costNoInspect lam mu R c_w := by
  have hp_raw := isValidBaseParams_iff.mp hp
  have hlam : 0 < lam := hp_raw.1
  have hlmu : lam < mu := hp_raw.2.1
  have hcw : 0 < c_w := hp_raw.2.2.1
  have hmu : 0 < mu := hp.mu_pos
  have hml : 0 < mu - lam := sub_pos.mpr hlmu
  have hR_pos : 0 < R := hp.reward_pos
  have hn1 := one_le_naorThreshold hcw hp_raw.2.2.2
  have hle := le_naorThreshold_add_one_mul hcw hp_raw.2.2.2
  push_cast at hle
  have h1 : 0 < costNoInspect1 lam mu R c_w := by
    rw [costNoInspect1_def, trafficIntensity_apply]
    have hr_pos : 0 < lam / mu := div_pos hlam hmu
    have hdiff : 0 < c_w / (mu - lam) - c_w / mu := by
      have hid : c_w / (mu - lam) - c_w / mu = lam * c_w / (mu * (mu - lam)) := by
        field_simp [hmu.ne', hml.ne']; ring
      linarith [div_pos (mul_pos hlam hcw) (mul_pos hmu hml)]
    have hR_le : R ≤ ((naorThreshold mu R c_w : ℝ) + 1) * c_w / mu := (le_div_iff₀ hmu).2 hle
    have hbr : 0 < c_w * (naorThreshold mu R c_w : ℝ) / mu + c_w / (mu - lam) - R := by
      linarith [show ((naorThreshold mu R c_w : ℝ) + 1) * c_w / mu =
        c_w * (naorThreshold mu R c_w : ℝ) / mu + c_w / mu by ring]
    exact mul_pos (pow_pos hr_pos _) hbr
  have h2 : 0 < costNoInspect23 mu R c_w := by
    rw [costNoInspect23_def]
    have hn_pos : 0 < (naorThreshold mu R c_w : ℝ) := by
      exact_mod_cast (by omega : 0 < naorThreshold mu R c_w)
    have hp_pos : 0 < 1 - c_w / (R * mu) := by
      rw [sub_pos, div_lt_one (mul_pos hR_pos hmu)]
      exact hp_raw.2.2.2
    exact mul_pos (div_pos (mul_pos hn_pos hcw) hmu) (pow_pos hp_pos _)
  refine ⟨h1, h2, ?_⟩
  rw [costNoInspect_def]
  split_ifs
  · exact h2
  · exact h1

end

end Papers.arxiv_2503_13232
