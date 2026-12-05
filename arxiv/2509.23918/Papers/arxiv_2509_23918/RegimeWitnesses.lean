module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, Lei Ying, "Zero-Waiting Load
   Balancing with Heterogeneous Servers in Heavy Traffic", arXiv:2509.23918,
   https://arxiv.org/abs/2509.23918. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2509_23918.ZeroDelaySuper
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Heterogeneous Non-Vacuity Witnesses (`arXiv:2509.23918v1`, Section 2)

Explicit strictly heterogeneous three-tier service-rate constructions proving joint satisfiability
of `SubHWAssumptionsRepaired` (and hence `SubHWAssumptions`) in the Sub-Halfin–Whitt regime and
`SuperHWAssumptions` in the Super-Halfin–Whitt regime, together with concrete instantiations of
`Theorem \ref{thm:main}` and `Theorem \ref{thm:zerodelay}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_23918

open MeasureTheory ProbabilityTheory

/-! ### 1. Three-step piecewise service-rate profiles and `Fin N` sum formulas -/

section PiecewiseRates

/-- Piecewise constant service-rate profile on `Fin N` taking value `c₁` on `n < K₁`, `c₂` on
`K₁ ≤ n < K₂`, and `c₃` on `K₂ ≤ n`. -/
def threeStepRate {N : ℕ} (K₁ K₂ : ℕ) (c₁ c₂ c₃ : ℝ) (n : Fin N) : ℝ :=
  if n.val < K₁ then c₁ else if n.val < K₂ then c₂ else c₃

theorem threeStepRate_def {N : ℕ} (K₁ K₂ : ℕ) (c₁ c₂ c₃ : ℝ) (n : Fin N) :
    threeStepRate K₁ K₂ c₁ c₂ c₃ n =
      if n.val < K₁ then c₁ else if n.val < K₂ then c₂ else c₃ := by
  dsimp only [threeStepRate]

@[simp] theorem threeStepRate_const {N K₁ K₂ : ℕ} (c : ℝ) (n : Fin N) :
    threeStepRate K₁ K₂ c c c n = c := by
  dsimp only [threeStepRate]
  split_ifs <;> rfl

@[simp] theorem threeStepRate_of_lt {N : ℕ} {K₁ K₂ : ℕ} {c₁ c₂ c₃ : ℝ} {n : Fin N}
    (h : n.val < K₁) : threeStepRate K₁ K₂ c₁ c₂ c₃ n = c₁ := by
  simp [threeStepRate, h]

@[simp] theorem threeStepRate_of_mid {N : ℕ} {K₁ K₂ : ℕ} {c₁ c₂ c₃ : ℝ} {n : Fin N}
    (h1 : K₁ ≤ n.val) (h2 : n.val < K₂) : threeStepRate K₁ K₂ c₁ c₂ c₃ n = c₂ := by
  simp [threeStepRate, Nat.not_lt.mpr h1, h2]

@[simp] theorem threeStepRate_of_ge {N : ℕ} {K₁ K₂ : ℕ} {c₁ c₂ c₃ : ℝ} {n : Fin N}
    (h1 : K₁ ≤ n.val) (h2 : K₂ ≤ n.val) : threeStepRate K₁ K₂ c₁ c₂ c₃ n = c₃ := by
  simp [threeStepRate, Nat.not_lt.mpr h1, Nat.not_lt.mpr h2]

theorem threeStepRate_antitone {N K₁ K₂ : ℕ} {c₁ c₂ c₃ : ℝ}
    (hc₁₂ : c₂ ≤ c₁) (hc₂₃ : c₃ ≤ c₂) :
    Antitone (threeStepRate (N := N) K₁ K₂ c₁ c₂ c₃) := by
  intro i j hij
  have hval : i.val ≤ j.val := hij
  by_cases hi1 : i.val < K₁
  · rw [threeStepRate_of_lt hi1]
    by_cases hj1 : j.val < K₁
    · rw [threeStepRate_of_lt hj1]
    · by_cases hj2 : j.val < K₂
      · rw [threeStepRate_of_mid (Nat.not_lt.mp hj1) hj2]
        exact hc₁₂
      · rw [threeStepRate_of_ge (Nat.not_lt.mp hj1) (Nat.not_lt.mp hj2)]
        exact hc₂₃.trans hc₁₂
  · have hj1 : K₁ ≤ j.val := le_trans (Nat.not_lt.mp hi1) hval
    by_cases hi2 : i.val < K₂
    · rw [threeStepRate_of_mid (Nat.not_lt.mp hi1) hi2]
      by_cases hj2 : j.val < K₂
      · rw [threeStepRate_of_mid hj1 hj2]
      · rw [threeStepRate_of_ge hj1 (Nat.not_lt.mp hj2)]
        exact hc₂₃
    · have hj2 : K₂ ≤ j.val := le_trans (Nat.not_lt.mp hi2) hval
      rw [threeStepRate_of_ge (Nat.not_lt.mp hi1) (Nat.not_lt.mp hi2),
        threeStepRate_of_ge hj1 hj2]

theorem threeStepRate_lower {N K₁ K₂ : ℕ} {c₁ c₂ c₃ ε : ℝ}
    (h1 : ε ≤ c₁) (h2 : ε ≤ c₂) (h3 : ε ≤ c₃) (n : Fin N) :
    ε ≤ threeStepRate K₁ K₂ c₁ c₂ c₃ n := by
  dsimp only [threeStepRate]
  split_ifs <;> assumption

theorem threeStepRate_pos {N K₁ K₂ : ℕ} {c₁ c₂ c₃ : ℝ}
    (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃) (n : Fin N) :
    0 < threeStepRate K₁ K₂ c₁ c₂ c₃ n := by
  dsimp only [threeStepRate]
  split_ifs <;> assumption

private lemma card_fin_lt_eq {N K : ℕ} (hK : K ≤ N) :
    (Finset.univ.filter (fun n : Fin N ↦ n.val < K)).card = K := by
  refine Eq.trans ?_ (Finset.card_range K)
  exact Finset.card_bij (fun a _ ↦ a.val)
    (fun a ha ↦ Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hK⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)

theorem sum_threeStepRate_lt_le {N K K₁ K₂ : ℕ} (hK : K ≤ K₁) (hKN : K ≤ N)
    (c₁ c₂ c₃ : ℝ) :
    ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < K),
      threeStepRate K₁ K₂ c₁ c₂ c₃ n = (K : ℝ) * c₁ := by
  have hcongr : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < K),
      threeStepRate K₁ K₂ c₁ c₂ c₃ n =
      ∑ _n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < K), c₁ := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    exact threeStepRate_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hn).2 hK)
  rw [hcongr, Finset.sum_const, card_fin_lt_eq hKN, nsmul_eq_mul]

theorem sum_threeStepRate_lt_snd {N K₁ K₂ : ℕ} (hK₁₂ : K₁ ≤ K₂) (hK₂ : K₂ ≤ N)
    (c₁ c₂ c₃ : ℝ) :
    ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < K₂),
      threeStepRate K₁ K₂ c₁ c₂ c₃ n =
      (K₁ : ℝ) * c₁ + ((K₂ : ℝ) - (K₁ : ℝ)) * c₂ := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun n : Fin N ↦ n.val < K₂))
    (fun n : Fin N ↦ n.val < K₁) (threeStepRate K₁ K₂ c₁ c₂ c₃)
  simp_rw [Finset.filter_filter] at hsplit
  have hc1 : (Finset.univ.filter (fun n : Fin N ↦ n.val < K₂ ∧ n.val < K₁)) =
      Finset.univ.filter (fun n : Fin N ↦ n.val < K₁) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le h hK₁₂, h⟩⟩
  have hfst : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < K₂ ∧ n.val < K₁),
      threeStepRate K₁ K₂ c₁ c₂ c₃ n = (K₁ : ℝ) * c₁ := by
    rw [hc1]
    exact sum_threeStepRate_lt_le le_rfl (hK₁₂.trans hK₂) c₁ c₂ c₃
  have hcard_mid :
      (Finset.univ.filter (fun n : Fin N ↦ n.val < K₂ ∧ ¬ n.val < K₁)).card = K₂ - K₁ := by
    have hs := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun n : Fin N ↦ n.val < K₂))
      (fun n : Fin N ↦ n.val < K₁) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_filter] at hs
    rw [hc1, card_fin_lt_eq (hK₁₂.trans hK₂), card_fin_lt_eq hK₂] at hs
    omega
  have hsnd : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < K₂ ∧ ¬ n.val < K₁),
      threeStepRate K₁ K₂ c₁ c₂ c₃ n = ((K₂ : ℝ) - (K₁ : ℝ)) * c₂ := by
    have hcongr :
        ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < K₂ ∧ ¬ n.val < K₁),
          threeStepRate K₁ K₂ c₁ c₂ c₃ n =
        ∑ _n ∈ Finset.univ.filter (fun n : Fin N ↦ n.val < K₂ ∧ ¬ n.val < K₁), c₂ := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn' := (Finset.mem_filter.mp hn).2
      exact threeStepRate_of_mid (Nat.not_lt.mp hn'.2) hn'.1
    rw [hcongr, Finset.sum_const, hcard_mid, nsmul_eq_mul, Nat.cast_sub hK₁₂]
  linarith

theorem sum_threeStepRate_univ {N K₁ K₂ : ℕ} (hK₁₂ : K₁ ≤ K₂) (hK₂ : K₂ ≤ N)
    (c₁ c₂ c₃ : ℝ) :
    ∑ n : Fin N, threeStepRate K₁ K₂ c₁ c₂ c₃ n =
      (K₁ : ℝ) * c₁ + ((K₂ : ℝ) - (K₁ : ℝ)) * c₂ + ((N : ℝ) - (K₂ : ℝ)) * c₃ := by
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun n : Fin N ↦ n.val < K₂) (threeStepRate K₁ K₂ c₁ c₂ c₃)
  have hcard_tail :
      (Finset.univ.filter (fun n : Fin N ↦ ¬ n.val < K₂)).card = N - K₂ := by
    have hs := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin N)) (fun n : Fin N ↦ n.val < K₂) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hs
    rw [card_fin_lt_eq hK₂, Finset.card_univ, Fintype.card_fin] at hs
    omega
  have htail : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ ¬ n.val < K₂),
      threeStepRate K₁ K₂ c₁ c₂ c₃ n = ((N : ℝ) - (K₂ : ℝ)) * c₃ := by
    have hcongr : ∑ n ∈ Finset.univ.filter (fun n : Fin N ↦ ¬ n.val < K₂),
        threeStepRate K₁ K₂ c₁ c₂ c₃ n =
        ∑ _n ∈ Finset.univ.filter (fun n : Fin N ↦ ¬ n.val < K₂), c₃ := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn2 : K₂ ≤ n.val := Nat.not_lt.mp (Finset.mem_filter.mp hn).2
      exact threeStepRate_of_ge (hK₁₂.trans hn2) hn2
    rw [hcongr, Finset.sum_const, hcard_tail, nsmul_eq_mul, Nat.cast_sub hK₂]
  rw [← hsplit, sum_threeStepRate_lt_snd hK₁₂ hK₂, htail]

end PiecewiseRates

section RpowLogHelpers

private lemma rpow_two_pow_pos_rat (m a b : ℕ) (hb : 0 < b) (hdiv : b ∣ m) :
    (((2 ^ m : ℕ) : ℝ)) ^ ((a : ℝ) / (b : ℝ)) = ((2 ^ (m / b * a) : ℕ) : ℝ) := by
  have hmul : m = (m / b) * b := (Nat.div_mul_cancel hdiv).symm
  have heq : ((2 ^ m : ℕ) : ℝ) = (((2 ^ (m / b) : ℕ) : ℝ)) ^ b := by
    conv_lhs => rw [hmul, pow_mul]
    push_cast
    rfl
  rw [heq, ← Real.rpow_natCast (((2 ^ (m / b) : ℕ) : ℝ)) b,
    ← Real.rpow_mul (Nat.cast_nonneg _), mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne'),
    Real.rpow_natCast]
  push_cast
  rw [← pow_mul]

private lemma rpow_two_pow_neg_inv (m b : ℕ) (hb : 0 < b) (hdiv : b ∣ m) :
    (((2 ^ m : ℕ) : ℝ)) ^ (-((1 : ℝ) / (b : ℝ))) = 1 / ((2 ^ (m / b) : ℕ) : ℝ) := by
  have h := rpow_two_pow_pos_rat m 1 b hb hdiv
  simp only [Nat.cast_one, Nat.mul_one] at h
  rw [Real.rpow_neg (Nat.cast_nonneg _), h, one_div]

private lemma log_two_pow_bounds {m : ℕ} (hm : 0 < m) :
    (m : ℝ) * (69 / 100 : ℝ) < Real.log ((2 ^ m : ℕ) : ℝ) ∧
      Real.log ((2 ^ m : ℕ) : ℝ) < (m : ℝ) * (7 / 10 : ℝ) := by
  have h1 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2 : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hlog : Real.log ((2 ^ m : ℕ) : ℝ) = (m : ℝ) * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
  rw [hlog]
  exact ⟨mul_lt_mul_of_pos_left h1 hm_pos, mul_lt_mul_of_pos_left h2 hm_pos⟩

end RpowLogHelpers

/-! ### 2. Sub-Halfin–Whitt heterogeneous witness (`N = 2^160`, `α = 1/4`) -/

section SubHWWitness

/-- Intermediate service rate for servers `2^158 ≤ n < 2^160 - 2 * 2^120` in the Sub-Halfin–Whitt
heterogeneous witness. -/
def subHWWitnessMid : ℝ :=
  ((2 ^ 159 : ℝ) - (2 ^ 120 : ℝ)) / (3 * (2 ^ 158 : ℝ) - 2 * (2 ^ 120 : ℝ))

theorem subHWWitnessMid_def :
    subHWWitnessMid =
      ((2 ^ 159 : ℝ) - (2 ^ 120 : ℝ)) / (3 * (2 ^ 158 : ℝ) - 2 * (2 ^ 120 : ℝ)) := by
  dsimp only [subHWWitnessMid]

/-- Three-tier strictly heterogeneous service-rate vector on `N = 2^160` servers for the
Sub-Halfin–Whitt witness (fastest rate `2`, slowest rate `1/2`, with 0-indexed `μ ⟨N₂, _⟩ = 1/2`,
i.e., 1-based `μ_{N₂ + 1} = 1/2`). -/
def subHWWitnessRates : Fin (2 ^ 160) → ℝ :=
  threeStepRate (2 ^ 158) (2 ^ 160 - 2 * 2 ^ 120) 2 subHWWitnessMid (1 / 2)

theorem subHWWitnessRates_def (n : Fin (2 ^ 160)) :
    subHWWitnessRates n =
      threeStepRate (2 ^ 158) (2 ^ 160 - 2 * 2 ^ 120) 2 subHWWitnessMid (1 / 2) n := by
  dsimp only [subHWWitnessRates]

private lemma subHWWitnessMid_bounds :
    (1 / 2 : ℝ) ≤ subHWWitnessMid ∧ subHWWitnessMid ≤ 2 := by
  rw [subHWWitnessMid_def]
  constructor <;> norm_num

/-- Non-vacuity witness showing `SubHWAssumptionsRepaired` (and hence `SubHWAssumptions`) holds
on the strictly heterogeneous system `subHWWitnessRates` (`N = 2^160`, `b = 5`, `r = 1`, `α = 1/4`,
`ε = δ = 1/2`). -/
theorem witness_subHW_assumptions :
    SubHWAssumptionsRepaired (2 ^ 160) 5 1 (2 ^ 158) (2 ^ 160 - 2 * 2 ^ 120)
      (1 - 1 / ((2 ^ 40 : ℕ) : ℝ)) (1 / 4) (1 / 2) (1 / 2) subHWWitnessRates := by
  have hK12 : (2 ^ 158 : ℕ) ≤ 2 ^ 160 - 2 * 2 ^ 120 := by norm_num
  have hK2N : 2 ^ 160 - 2 * 2 ^ 120 ≤ 2 ^ 160 := Nat.sub_le _ _
  have hlog := log_two_pow_bounds (by norm_num : 0 < 160)
  have hlog_lo : (110 : ℝ) < Real.log ((2 ^ 160 : ℕ) : ℝ) := lt_trans (by norm_num) hlog.1
  have hlog_hi : Real.log ((2 ^ 160 : ℕ) : ℝ) < 112 := lt_of_lt_of_le hlog.2 (by norm_num)
  have hlog_pos : 0 < Real.log ((2 ^ 160 : ℕ) : ℝ) := by linarith [hlog_lo]
  have hrpow14 : (((2 ^ 160 : ℕ) : ℝ)) ^ (1 / 4 : ℝ) = ((2 ^ 40 : ℕ) : ℝ) := by
    simpa using rpow_two_pow_pos_rat 160 1 4 (by norm_num) (by norm_num)
  have hrpow34 : (((2 ^ 160 : ℕ) : ℝ)) ^ (1 - (1 / 4 : ℝ)) = ((2 ^ 120 : ℕ) : ℝ) := by
    rw [show (1 : ℝ) - 1 / 4 = (3 : ℝ) / 4 by norm_num]
    simpa using rpow_two_pow_pos_rat 160 3 4 (by norm_num) (by norm_num)
  have hrpow18 : (((2 ^ 160 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4 - (1 / 4 : ℝ) / 2) =
      ((2 ^ 20 : ℕ) : ℝ) := by
    rw [show (1 : ℝ) / 4 - (1 / 4 : ℝ) / 2 = (1 : ℝ) / 8 by norm_num]
    simpa using rpow_two_pow_pos_rat 160 1 8 (by norm_num) (by norm_num)
  have hrpow_neg : (((2 ^ 160 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) = 1 / ((2 ^ 40 : ℕ) : ℝ) := by
    simpa using rpow_two_pow_neg_inv 160 4 (by norm_num) (by norm_num)
  have hmid := subHWWitnessMid_bounds
  refine
    { hN := by norm_num
      hb := le_rfl
      hr := le_rfl
      hα_pos := by norm_num
      hα_lt := by norm_num
      hε_pos := by norm_num
      hε_le := le_rfl
      hanti := ?_
      hμ_pos := ?_
      hμ_lower := ?_
      hμ_sum := ?_
      hlam := by rw [hrpow_neg]
      hN₁_le := hK12
      hN₂_le := hK2N
      hδ_pos := by norm_num
      hδ_le := le_rfl
      hN₁_sum := ?_
      hN₂_sum := ?_
      hε_log := ?_
      hε_pow := ?_
      hμ₁_bound := ?_
      hδ_lower := ?_
      hδ_log_rep := ?_
      hε_lower := ?_
      hdrift_rep := ?_ }
  · intro i j hij
    rw [subHWWitnessRates_def, subHWWitnessRates_def]
    exact threeStepRate_antitone hmid.2 hmid.1 hij
  · intro n
    rw [subHWWitnessRates_def]
    exact threeStepRate_pos (by norm_num) (by linarith [hmid.1]) (by norm_num) n
  · intro n
    rw [subHWWitnessRates_def]
    exact threeStepRate_lower (by norm_num) hmid.1 le_rfl n
  · simp_rw [subHWWitnessRates_def]
    rw [sum_threeStepRate_univ hK12 hK2N, subHWWitnessMid_def]
    norm_num
  · simp_rw [subHWWitnessRates_def]
    rw [sum_threeStepRate_lt_le le_rfl (hK12.trans hK2N)]
    norm_num
  · simp_rw [subHWWitnessRates_def]
    rw [sum_threeStepRate_lt_snd hK12 hK2N, subHWWitnessMid_def]
    norm_num
  · rw [div_le_iff₀ hlog_pos]; norm_num; linarith
  · rw [hrpow18, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith [hlog_hi]
  · have hμ0 : subHWWitnessRates ⟨0, by norm_num⟩ = 2 := by
      rw [subHWWitnessRates_def, threeStepRate_of_lt (by norm_num)]
    rw [hμ0, hrpow34]
    have hden_le : 64 * ((5 : ℕ) : ℝ) * (2 * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2 + 3) ≤
        64 * 5 * (2 * 112 ^ 2 + 3) := by
      have hsq : Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2 ≤ 112 ^ 2 := by
        nlinarith [hlog_pos, hlog_hi]
      norm_num at hsq ⊢
      linarith
    have hnum_ge : (2 / (1 / 2 : ℝ) ^ 2) * (64 * 5 * (2 * 112 ^ 2 + 3)) ≤
        ((2 ^ 120 : ℕ) : ℝ) := by
      norm_num
    rw [le_div_iff₀ (by positivity)]
    push_cast at hden_le ⊢
    nlinarith
  · rw [hrpow14, div_le_iff₀ (by positivity)]; norm_num
  · rw [div_le_iff₀ hlog_pos]; norm_num; linarith
  · rw [hrpow14, div_le_iff₀ (by positivity)]; norm_num
  · have hN₂_lt : 2 ^ 160 - 2 * 2 ^ 120 < 2 ^ 160 := by norm_num
    have hN₁_lt : 2 ^ 158 < 2 ^ 160 := by norm_num
    have hμ0 : subHWWitnessRates ⟨0, by norm_num⟩ = 2 := by
      rw [subHWWitnessRates_def, threeStepRate_of_lt (by norm_num)]
    have hμN1 : rateAt (by norm_num : 1 ≤ 2 ^ 160) subHWWitnessRates (2 ^ 158) =
        subHWWitnessMid := by
      rw [rateAt_of_lt _ _ hN₁_lt, subHWWitnessRates_def]
      exact threeStepRate_of_mid (by norm_num) (by norm_num)
    have hμN2 : rateAt (by norm_num : 1 ≤ 2 ^ 160) subHWWitnessRates (2 ^ 160 - 2 * 2 ^ 120) =
        1 / 2 := by
      rw [rateAt_of_lt _ _ hN₂_lt, subHWWitnessRates_def]
      exact threeStepRate_of_ge (by norm_num) (by norm_num)
    have hsqrt : Real.sqrt ((2 ^ 160 : ℕ) : ℝ) = ((2 ^ 80 : ℕ) : ℝ) := by
      have hsq : ((2 ^ 160 : ℕ) : ℝ) = ((2 ^ 80 : ℕ) : ℝ) * ((2 ^ 80 : ℕ) : ℝ) := by
        push_cast; norm_num
      rw [hsq, Real.sqrt_mul_self (Nat.cast_nonneg _)]
    have hk_eq : kSub 5 (1 / 2 : ℝ) (1 / 2 : ℝ) = 128 := by
      dsimp only [kSub]; norm_num
    rw [hμ0, hμN1, hμN2, hsqrt, hrpow34, hk_eq]
    have hlog_sq : Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2 ≤ 112 ^ 2 := by
      nlinarith [hlog_pos, hlog_hi]
    have h1 : subHWWitnessMid * 5 * ((2 ^ 80 : ℕ) : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ≤
        2 * 5 * ((2 ^ 80 : ℕ) : ℝ) * 112 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmid.2 (by positivity))
        (by positivity)) hlog_hi.le hlog_pos.le (by positivity)
    have hterm : (1 / 2 : ℝ) + 2 * (1 + 8 * Real.log ((2 ^ 160 : ℕ) : ℝ) ^ 2) +
        subHWWitnessMid * 5 * ((2 ^ 80 : ℕ) : ℝ) * Real.log ((2 ^ 160 : ℕ) : ℝ) ≤
        1 / 2 + 2 * (1 + 8 * 112 ^ 2) + 2 * 5 * ((2 ^ 80 : ℕ) : ℝ) * 112 :=
      add_le_add (by norm_num at hlog_sq ⊢; linarith) h1
    have hnum : 128 * (1 / 2 + 2 * (1 + 8 * 112 ^ 2) + 2 * 5 * ((2 ^ 80 : ℕ) : ℝ) * 112) ≤
        (1 / 2) * ((2 ^ 120 : ℕ) : ℝ) := by
      norm_num
    nlinarith

/-- Strict heterogeneity of `subHWWitnessRates`: fastest rate `2`, slowest rate `1/2`. -/
theorem witness_subHW_heterogeneous :
    subHWWitnessRates ⟨0, by norm_num⟩ = 2 ∧
      subHWWitnessRates ⟨2 ^ 160 - 1, by norm_num⟩ = 1 / 2 ∧
      ¬ ∀ i j : Fin (2 ^ 160), subHWWitnessRates i = subHWWitnessRates j := by
  have h0 : subHWWitnessRates ⟨0, by norm_num⟩ = 2 := by
    rw [subHWWitnessRates_def, threeStepRate_of_lt (by norm_num)]
  have hlast : subHWWitnessRates ⟨2 ^ 160 - 1, by norm_num⟩ = 1 / 2 := by
    rw [subHWWitnessRates_def]
    exact threeStepRate_of_ge (by norm_num) (by norm_num)
  refine ⟨h0, hlast, fun hall ↦ ?_⟩
  have heq := hall ⟨0, by norm_num⟩ ⟨2 ^ 160 - 1, by norm_num⟩
  rw [h0, hlast] at heq
  norm_num at heq

/-- The four non-asymptotic bounds certified simultaneously on the strictly heterogeneous
Sub-Halfin–Whitt witness `subHWWitnessRates`. -/
abbrev subHWZeroDelayWitnessBounds
    {prob : QueueState (2 ^ 160) 5 → Fin (2 ^ 160) → ℝ}
    (hprob : IsJFSQRouting subHWWitnessRates prob) : Prop :=
  let hsub := witness_subHW_assumptions
  let k := kSub 5
    (rateAt (Nat.le_of_lt hsub.hN) subHWWitnessRates (2 ^ 160 - 2 * 2 ^ 120)) (1 / 2)
  let π := jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob
  avgQueueLen π ≤ 1 ∧
    blockingProb π ≤ 17 * (2 * k / ((2 ^ 160 : ℕ) : ℝ) ^ (1 - (1 / 4 : ℝ))) ∧
    expectedWaitingTime (1 - 1 / ((2 ^ 40 : ℕ) : ℝ)) π ≤
      91 * (1 / ((2 ^ 160 : ℕ) : ℝ) ^ (1 / 4 : ℝ) +
        k / ((2 ^ 160 : ℕ) : ℝ) ^ (1 - (1 / 4 : ℝ))) ∧
    waitingProb π ≤
      114 * (1 / ((2 ^ 160 : ℕ) : ℝ) ^ (1 / 4 : ℝ) +
        k / ((2 ^ 160 : ℕ) : ℝ) ^ (1 - (1 / 4 : ℝ)))

/-- Joint non-vacuous instantiation of `Theorem \ref{thm:main}` (1) and
`Theorem \ref{thm:zerodelay}` (1) on the strictly heterogeneous Sub-Halfin–Whitt system
`subHWWitnessRates` under arbitrary valid JFSQ routing `prob` (by strict rate gaps at `N₁` and
`N₂`). -/
theorem witness_subHW_zero_delay_bounds
    {prob : QueueState (2 ^ 160) 5 → Fin (2 ^ 160) → ℝ}
    (hprob : IsJFSQRouting subHWWitnessRates prob) :
    subHWZeroDelayWitnessBounds hprob := by
  dsimp only [subHWZeroDelayWitnessBounds]
  let hsub := witness_subHW_assumptions
  let k := kSub 5
    (rateAt (Nat.le_of_lt hsub.hN) subHWWitnessRates (2 ^ 160 - 2 * 2 ^ 120)) (1 / 2)
  let π := jfsqStationary hsub.hlam_pos hsub.hμ_pos hprob
  have hmid_gt : (1 / 2 : ℝ) < subHWWitnessMid := by rw [subHWWitnessMid_def]; norm_num
  have hmid_lt : subHWWitnessMid < 2 := by rw [subHWWitnessMid_def]; norm_num
  have hroute₁ : ∀ q : QueueState (2 ^ 160) 5,
      (∃ m : Fin (2 ^ 160), m.val < 2 ^ 158 ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter
        (fun n : Fin (2 ^ 160) ↦ n.val < 2 ^ 158 ∧ (q n : ℕ) = 0), prob q n = 1 := by
    intro q hidle
    refine hprob.prefix_idle_eq_one_of_strict_gap hidle fun n hn m hm ↦ ?_
    rw [subHWWitnessRates_def, subHWWitnessRates_def, threeStepRate_of_lt hm]
    by_cases hn2 : n.val < 2 ^ 160 - 2 * 2 ^ 120
    · rw [threeStepRate_of_mid hn hn2]; exact hmid_lt
    · rw [threeStepRate_of_ge hn (Nat.not_lt.mp hn2)]; norm_num
  have hroute₂ : ∀ q : QueueState (2 ^ 160) 5,
      (∃ m : Fin (2 ^ 160), m.val < 2 ^ 160 - 2 * 2 ^ 120 ∧ (q m : ℕ) = 0) →
      ∑ n ∈ Finset.univ.filter
        (fun n : Fin (2 ^ 160) ↦ n.val < 2 ^ 160 - 2 * 2 ^ 120 ∧ (q n : ℕ) = 0),
        prob q n = 1 := by
    intro q hidle
    refine hprob.prefix_idle_eq_one_of_strict_gap hidle fun n hn m hm ↦ ?_
    have hm1 : 2 ^ 158 ≤ 2 ^ 160 - 2 * 2 ^ 120 := by norm_num
    rw [subHWWitnessRates_def, subHWWitnessRates_def, threeStepRate_of_ge (hm1.trans hn) hn]
    by_cases hm_lt : m.val < 2 ^ 158
    · rw [threeStepRate_of_lt hm_lt]; norm_num
    · rw [threeStepRate_of_mid (Nat.not_lt.mp hm_lt) hm]; exact hmid_gt
  have havg := thm_main_sub_first_moment hsub hprob hroute₁ hroute₂
  have hbp := thm_zerodelay_sub_blockingProb hsub hprob hroute₁ hroute₂
  have hew := thm_zerodelay_sub_expectedWaitingTime hsub hprob hroute₁ hroute₂
  have hwp := thm_zerodelay_sub_waitingProb hsub hprob hroute₁ hroute₂
  have hμ0 : subHWWitnessRates ⟨0, by norm_num⟩ = 2 := by
    rw [subHWWitnessRates_def, threeStepRate_of_lt (by norm_num)]
  have hN₂_lt : 2 ^ 160 - 2 * 2 ^ 120 < 2 ^ 160 := by norm_num
  have hμN2 : rateAt (Nat.le_of_lt hsub.hN) subHWWitnessRates (2 ^ 160 - 2 * 2 ^ 120) =
      1 / 2 := by
    rw [rateAt_of_lt _ _ hN₂_lt, subHWWitnessRates_def]
    exact threeStepRate_of_ge (by norm_num) (by norm_num)
  have hk_eq : k = 128 := by dsimp only [k, kSub]; rw [hμN2]; norm_num
  have hrpow34 : (((2 ^ 160 : ℕ) : ℝ)) ^ (1 - (1 / 4 : ℝ)) = ((2 ^ 120 : ℕ) : ℝ) := by
    rw [show (1 : ℝ) - 1 / 4 = (3 : ℝ) / 4 by norm_num]
    simpa using rpow_two_pow_pos_rat 160 3 4 (by norm_num) (by norm_num)
  have hrpow_neg : (((2 ^ 160 : ℕ) : ℝ)) ^ (-(1 / 4 : ℝ)) = 1 / ((2 ^ 40 : ℕ) : ℝ) := by
    simpa using rpow_two_pow_neg_inv 160 4 (by norm_num) (by norm_num)
  have havg1 : avgQueueLen π ≤ 1 := by
    have hbound : ((2 ^ 160 - 2 * 2 ^ 120 : ℕ) : ℝ) / ((2 ^ 160 : ℕ) : ℝ) +
        (1 - 4 / (k * (1 / 2))) * ((2 ^ 160 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) +
        34 * k / ((2 ^ 160 : ℕ) : ℝ) ^ (1 - (1 / 4 : ℝ)) ≤ 1 := by
      rw [Nat.cast_sub (by norm_num : 2 * 2 ^ 120 ≤ 2 ^ 160), hk_eq, hrpow34, hrpow_neg]
      norm_num
    exact havg.trans hbound
  refine ⟨havg1, ?_, hew, ?_⟩
  · simpa only [pow_one, Nat.cast_one, mul_one] using hbp.2
  · calc waitingProb π
        ≤ 57 * subHWWitnessRates ⟨0, by norm_num⟩ *
            (1 / ((2 ^ 160 : ℕ) : ℝ) ^ (1 / 4 : ℝ) +
              k / ((2 ^ 160 : ℕ) : ℝ) ^ (1 - (1 / 4 : ℝ))) := hwp
      _ = 114 * (1 / ((2 ^ 160 : ℕ) : ℝ) ^ (1 / 4 : ℝ) +
            k / ((2 ^ 160 : ℕ) : ℝ) ^ (1 - (1 / 4 : ℝ))) := by rw [hμ0]; ring

/-- Instantiation of `witness_subHW_zero_delay_bounds` for priority JFSQ (`jfsqPriorityProb`). -/
theorem witness_subHW_zero_delay_bounds_priority :
    subHWZeroDelayWitnessBounds
      (isJFSQRouting_jfsqPriorityProb (b := 5) (Nat.zero_lt_of_lt witness_subHW_assumptions.hN)
        witness_subHW_assumptions.hμ_pos) :=
  witness_subHW_zero_delay_bounds
    (isJFSQRouting_jfsqPriorityProb (b := 5) (Nat.zero_lt_of_lt witness_subHW_assumptions.hN)
      witness_subHW_assumptions.hμ_pos)

/-- Instantiation of `witness_subHW_zero_delay_bounds` for uniform JFSQ (`jfsqUniformProb`) on
the strictly rate-gapped profile `subHWWitnessRates`. -/
theorem witness_subHW_zero_delay_bounds_uniform :
    subHWZeroDelayWitnessBounds
      (isJFSQRouting_jfsqUniformProb (b := 5) (Nat.zero_lt_of_lt witness_subHW_assumptions.hN)
        witness_subHW_assumptions.hμ_pos) :=
  witness_subHW_zero_delay_bounds
    (isJFSQRouting_jfsqUniformProb (b := 5) (Nat.zero_lt_of_lt witness_subHW_assumptions.hN)
      witness_subHW_assumptions.hμ_pos)

end SubHWWitness

/-! ### 3. Super-Halfin–Whitt heterogeneous witness (`N = 2^40`, `α = 1/2`) -/

section SuperHWWitness

/-- Intermediate service rate for servers `2^38 ≤ n < 2^40 - 2 * 2^20` in the Super-Halfin–Whitt
heterogeneous witness. -/
def superHWWitnessMid : ℝ :=
  ((2 ^ 39 : ℝ) - (2 ^ 20 : ℝ)) / (3 * (2 ^ 38 : ℝ) - 2 * (2 ^ 20 : ℝ))

theorem superHWWitnessMid_def :
    superHWWitnessMid =
      ((2 ^ 39 : ℝ) - (2 ^ 20 : ℝ)) / (3 * (2 ^ 38 : ℝ) - 2 * (2 ^ 20 : ℝ)) := by
  dsimp only [superHWWitnessMid]

/-- Three-tier strictly heterogeneous service-rate vector on `N = 2^40` servers for the
Super-Halfin–Whitt witness (fastest rate `2`, slowest rate `1/2`, with 0-indexed `μ ⟨N₂, _⟩ = 1/2`,
i.e., 1-based `μ_{N₂ + 1} = 1/2`). -/
def superHWWitnessRates : Fin (2 ^ 40) → ℝ :=
  threeStepRate (2 ^ 38) (2 ^ 40 - 2 * 2 ^ 20) 2 superHWWitnessMid (1 / 2)

theorem superHWWitnessRates_def (n : Fin (2 ^ 40)) :
    superHWWitnessRates n =
      threeStepRate (2 ^ 38) (2 ^ 40 - 2 * 2 ^ 20) 2 superHWWitnessMid (1 / 2) n := by
  dsimp only [superHWWitnessRates]

private lemma superHWWitnessMid_bounds :
    (1 / 2 : ℝ) ≤ superHWWitnessMid ∧ superHWWitnessMid ≤ 2 := by
  rw [superHWWitnessMid_def]
  constructor <;> norm_num

/-- Non-vacuity witness showing `SuperHWAssumptions` holds on the strictly heterogeneous system
`superHWWitnessRates` (`N = 2^40`, `b = 5`, `r = 1`, `α = 1/2`, `ε = 1/2`). -/
theorem witness_superHW_assumptions :
    SuperHWAssumptions (2 ^ 40) 5 1 (2 ^ 40 - 2 * 2 ^ 20)
      (1 - 1 / ((2 ^ 20 : ℕ) : ℝ)) (1 / 2) (1 / 2) superHWWitnessRates := by
  have hK12 : (2 ^ 38 : ℕ) ≤ 2 ^ 40 - 2 * 2 ^ 20 := by norm_num
  have hK2N : 2 ^ 40 - 2 * 2 ^ 20 ≤ 2 ^ 40 := Nat.sub_le _ _
  have hlog := log_two_pow_bounds (by norm_num : 0 < 40)
  have hlog_pos : 0 < Real.log ((2 ^ 40 : ℕ) : ℝ) := lt_trans (by norm_num) hlog.1
  have hlog_hi : Real.log ((2 ^ 40 : ℕ) : ℝ) < 28 := lt_of_lt_of_le hlog.2 (by norm_num)
  have hrpow12 : (((2 ^ 40 : ℕ) : ℝ)) ^ (1 - (1 / 2 : ℝ)) = ((2 ^ 20 : ℕ) : ℝ) := by
    rw [show (1 : ℝ) - 1 / 2 = (1 : ℝ) / 2 by norm_num]
    simpa using rpow_two_pow_pos_rat 40 1 2 (by norm_num) (by norm_num)
  have hrpow_neg : (((2 ^ 40 : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)) = 1 / ((2 ^ 20 : ℕ) : ℝ) := by
    simpa using rpow_two_pow_neg_inv 40 2 (by norm_num) (by norm_num)
  have hmid := superHWWitnessMid_bounds
  refine
    { hN := by norm_num
      hb := le_rfl
      hr := le_rfl
      hα_ge := le_rfl
      hα_lt := by norm_num
      hε_pos := by norm_num
      hanti := ?_
      hμ_pos := ?_
      hμ_lower := ?_
      hμ_sum := ?_
      hlam := by rw [hrpow_neg]
      hN₂_le := hK2N
      hN₂_sum := ?_
      hμ₁_bound := ?_ }
  · intro i j hij
    rw [superHWWitnessRates_def, superHWWitnessRates_def]
    exact threeStepRate_antitone hmid.2 hmid.1 hij
  · intro n
    rw [superHWWitnessRates_def]
    exact threeStepRate_pos (by norm_num) (by linarith [hmid.1]) (by norm_num) n
  · intro n
    rw [superHWWitnessRates_def]
    exact threeStepRate_lower (by norm_num) hmid.1 le_rfl n
  · simp_rw [superHWWitnessRates_def]
    rw [sum_threeStepRate_univ hK12 hK2N, superHWWitnessMid_def]
    norm_num
  · simp_rw [superHWWitnessRates_def]
    rw [sum_threeStepRate_lt_snd hK12 hK2N, superHWWitnessMid_def]
    norm_num
  · have hμ0 : superHWWitnessRates ⟨0, by norm_num⟩ = 2 := by
      rw [superHWWitnessRates_def, threeStepRate_of_lt (by norm_num)]
    rw [hμ0, hrpow12]
    have hden_le : 24 * ((1 : ℕ) : ℝ) * ((5 : ℕ) : ℝ) * Real.log ((2 ^ 40 : ℕ) : ℝ) ^ 2 ≤
        24 * 1 * 5 * 28 ^ 2 := by
      have hsq : Real.log ((2 ^ 40 : ℕ) : ℝ) ^ 2 ≤ 28 ^ 2 := by
        nlinarith [hlog_pos, hlog_hi]
      norm_num at hsq ⊢
      linarith
    have hnum_ge : (2 / (1 / 2 : ℝ)) * (24 * 1 * 5 * 28 ^ 2) ≤ ((2 ^ 20 : ℕ) : ℝ) := by
      norm_num
    rw [le_div_iff₀ (by positivity)]
    push_cast at hden_le ⊢
    nlinarith

/-- Strict heterogeneity of `superHWWitnessRates`: fastest rate `2`, slowest rate `1/2`. -/
theorem witness_superHW_heterogeneous :
    superHWWitnessRates ⟨0, by norm_num⟩ = 2 ∧
      superHWWitnessRates ⟨2 ^ 40 - 1, by norm_num⟩ = 1 / 2 ∧
      ¬ ∀ i j : Fin (2 ^ 40), superHWWitnessRates i = superHWWitnessRates j := by
  have h0 : superHWWitnessRates ⟨0, by norm_num⟩ = 2 := by
    rw [superHWWitnessRates_def, threeStepRate_of_lt (by norm_num)]
  have hlast : superHWWitnessRates ⟨2 ^ 40 - 1, by norm_num⟩ = 1 / 2 := by
    rw [superHWWitnessRates_def]
    exact threeStepRate_of_ge (by norm_num) (by norm_num)
  refine ⟨h0, hlast, fun hall ↦ ?_⟩
  have heq := hall ⟨0, by norm_num⟩ ⟨2 ^ 40 - 1, by norm_num⟩
  rw [h0, hlast] at heq
  norm_num at heq

/-- Joint non-vacuous instantiation of `Theorem \ref{thm:main}` (2) and
`Theorem \ref{thm:zerodelay}` (2) on the strictly heterogeneous Super-Halfin–Whitt system
`superHWWitnessRates` under arbitrary valid JFSQ routing `prob`. -/
theorem witness_superHW_zero_delay_bounds
    {prob : QueueState (2 ^ 40) 5 → Fin (2 ^ 40) → ℝ}
    (hprob : IsJFSQRouting superHWWitnessRates prob) :
    let hsup := witness_superHW_assumptions
    let μ₁ := superHWWitnessRates ⟨0, lt_trans zero_lt_one hsup.hN⟩
    let k := kSuper 1 5 μ₁ (1 / 2)
    let π := jfsqStationary hsup.hlam_pos hsup.hμ_pos hprob
    avgQueueLen π ≤ 2 ∧
      blockingProb π ≤
        20 / (7 / 2 * ((2 ^ 40 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ))) ∧
      expectedWaitingTime (1 - 1 / ((2 ^ 20 : ℕ) : ℝ)) π ≤
        6 * (k * Real.log ((2 ^ 40 : ℕ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) +
          Real.log ((2 ^ 40 : ℕ) : ℝ) / Real.sqrt ((2 ^ 40 : ℕ) : ℝ)) ∧
      waitingProb π ≤
        6 * (k * Real.log ((2 ^ 40 : ℕ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
  intro hsup μ₁ k π
  have havg := thm_main_super_first_moment hsup hprob
  have hbp := (thm_zerodelay_super_blockingProb hsup hprob).1
  have hew := (thm_zerodelay_super_expectedWaitingTime hsup hprob).1
  have hwp := (thm_zerodelay_super_waitingProb hsup hprob).1
  have hμ0 : μ₁ = 2 := by
    dsimp only [μ₁]
    rw [superHWWitnessRates_def, threeStepRate_of_lt (by norm_num)]
  have hk_eq : k = 384 := by dsimp only [k, kSuper]; rw [hμ0]; norm_num
  have hlog := log_two_pow_bounds (by norm_num : 0 < 40)
  have hlog_pos : 0 < Real.log ((2 ^ 40 : ℕ) : ℝ) := lt_trans (by norm_num) hlog.1
  have hlog_hi : Real.log ((2 ^ 40 : ℕ) : ℝ) < 28 := lt_of_lt_of_le hlog.2 (by norm_num)
  have hrpow12 : (((2 ^ 40 : ℕ) : ℝ)) ^ (1 - (1 / 2 : ℝ)) = ((2 ^ 20 : ℕ) : ℝ) := by
    rw [show (1 : ℝ) - 1 / 2 = (1 : ℝ) / 2 by norm_num]
    simpa using rpow_two_pow_pos_rat 40 1 2 (by norm_num) (by norm_num)
  have havg_le : avgQueueLen π ≤ 2 := by
    have h1 : 384 * Real.log ((2 ^ 40 : ℕ) : ℝ) + 20 ≤ 384 * 28 + 20 := by
      linarith [hlog_hi]
    have h2 : 384 * 28 + 20 ≤ ((2 ^ 20 : ℕ) : ℝ) := by norm_num
    have hfrac : (384 * Real.log ((2 ^ 40 : ℕ) : ℝ) + 20) / ((2 ^ 20 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hbound : 1 + k * Real.log ((2 ^ 40 : ℕ) : ℝ) /
        ((2 ^ 40 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) +
        20 / ((2 ^ 40 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) ≤ 2 := by
      rw [hk_eq, hrpow12, add_assoc, ← add_div]
      linarith
    exact havg.trans hbound
  have hbp_le : blockingProb π ≤
      20 / (7 / 2 * ((2 ^ 40 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
    have hη_le : 1 + k * Real.log ((2 ^ 40 : ℕ) : ℝ) /
        ((2 ^ 40 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) ≤ 3 / 2 := by
      rw [hk_eq, hrpow12, add_div', div_le_iff₀ (by positivity)]
      · norm_num; linarith [hlog_hi]
      · positivity
    have hbη : (7 / 2 : ℝ) ≤ ((5 : ℕ) : ℝ) - (1 + k * Real.log ((2 ^ 40 : ℕ) : ℝ) /
        ((2 ^ 40 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
      push_cast; linarith
    have hpow_pos : 0 < ((2 ^ 40 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hmul : (7 / 2 : ℝ) * ((2 ^ 40 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) ≤
        (((5 : ℕ) : ℝ) - (1 + k * Real.log ((2 ^ 40 : ℕ) : ℝ) /
          ((2 ^ 40 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)))) *
          ((2 ^ 40 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hbη hpow_pos.le
    have h1 : 10 * (2 * ((1 : ℕ) : ℝ) / ((((5 : ℕ) : ℝ) - (1 + k * Real.log ((2 ^ 40 : ℕ) : ℝ) /
          ((2 ^ 40 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)))) *
          ((2 ^ 40 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)))) ^ 1 =
        20 / ((((5 : ℕ) : ℝ) - (1 + k * Real.log ((2 ^ 40 : ℕ) : ℝ) /
          ((2 ^ 40 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ)))) *
          ((2 ^ 40 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ))) := by
      simp only [pow_one, Nat.cast_one, mul_one]; ring
    rw [h1] at hbp
    exact hbp.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hmul)
  refine ⟨havg_le, hbp_le, hew, ?_⟩
  have hwp' : waitingProb π ≤
      3 * μ₁ * (k * Real.log ((2 ^ 40 : ℕ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) ^ (1 - (1 / 2 : ℝ))) := hwp
  simpa only [hμ0, show (3 : ℝ) * 2 = 6 by norm_num] using hwp'

end SuperHWWitness

end Papers.arxiv_2509_23918

end
