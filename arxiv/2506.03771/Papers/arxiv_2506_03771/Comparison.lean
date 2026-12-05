module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatpong Katanyukul, "Toward Entailment
   Checking: Explore Eigenmarking Search", arXiv:2506.03771, https://arxiv.org/abs/2506.03771.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03771.Eigenmarking
public import Papers.arxiv_2506_03771.NullMarking
public import Papers.arxiv_2506_03771.SubtleMarking
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scheme Comparison, Distinguishability, and End-to-End Witnesses (Sections 5–6)

Formalization of the comparative distinguishability and winning-margin results in Section 5
(*Methodology*, `main.tex:737-799`) and Section 6 (*Conclusion and discussion*,
`main.tex:800-832`) of Tatpong Katanyukul, *"Toward Entailment Checking: Explore Eigenmarking
Search"* (`arXiv:2506.03771`).

## Main definitions

- `schemeWorstDist`: exact theoretical worst-case distinguishability `D = min_{i > 0} min(M_i) - M₀`
  across all `2^n` positive-winner scenarios `i ∈ {1, …, 2^n}` (`main.tex:750`).

## Main results

- `eigenmarkWorstDist_eq`, `nullmarkWorstDist_eq`, `subtlemarkWorstDist_eq`: exact rational
  closed forms for `D` of all three schemes for every `n ≥ 1`.
- `worstDist_ordering`: `0 < D_eigen < D_null < D_subtle` for every `n ≥ 1`, formally
  explaining the absolute worst-case distinguishability ranking of Table 3 (`main.tex:776-794`).
- `eigenmark_unique_universal_global_margin`: Eigenmarking is the unique scheme among the three
  with strictly positive global winning margin across all nontrivial winning sets
  (`main.tex:808-809`).
- `table3_eigen_avg_dist_k4` and `table3_eigen_avg_dist_k3_counterexample`: verification of
  Table 3's average-case distinguishability using `K = 4` positive-winner scenarios versus the
  literal `K = N - 1 = 3` at `main.tex:762`.
- `entailment_end_to_end_witness`: joint non-degenerate two-qubit witness demonstrating all
  three schemes on an entailed pair and a non-entailed pair.
-/

public section

namespace Papers.arxiv_2506_03771

open Finset Real Cslib.Logic.PL

/-! ### Exact Scenario Minimums and Worst-Case Distinguishability (`main.tex:747-753`) -/

/-- Existence of an `n`-bit Boolean oracle with exactly `m` winners (`0 ≤ m ≤ 2^n`). -/
theorem exists_oracle_winCount {n m : ℕ} (hm : m ≤ 2 ^ n) :
    ∃ f : (Fin n → Bool) → Bool, winCount f = m := by
  have hcard : #(Finset.univ : Finset (Fin n → Bool)) = 2 ^ n := by
    simp [Fintype.card_fin, Fintype.card_bool]
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n → Bool))) (n := m) (by rw [hcard]; exact hm)
  refine ⟨fun x => decide (x ∈ S), ?_⟩
  have hfilt : (Finset.univ.filter fun x : Fin n → Bool => decide (x ∈ S) = true) = S := by
    ext x
    simp
  rw [winCount_eq, hfilt, hScard]

/-- Existence of an `n`-bit Boolean oracle with exactly `m` winners (`m < 2^n`) that does not
mark `allOnes n`. -/
theorem exists_oracle_winCount_not_allOnes {n m : ℕ} (hm : m < 2 ^ n) :
    ∃ f : (Fin n → Bool) → Bool, winCount f = m ∧ f (allOnes n) = false := by
  have hcard : #(Finset.univ.erase (allOnes n)) = 2 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp [Fintype.card_fin, Fintype.card_bool]
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.erase (allOnes n)) (n := m) (by rw [hcard]; omega)
  have hnotmem : allOnes n ∉ S := fun h => (Finset.mem_erase.mp (hSsub h)).1 rfl
  refine ⟨fun x => decide (x ∈ S), ?_, ?_⟩
  · have hfilt : (Finset.univ.filter fun x : Fin n → Bool => decide (x ∈ S) = true) = S := by
      ext x
      simp
    rw [winCount_eq, hfilt, hScard]
  · simp [hnotmem]

/-- Minimum marking factor over all `n`-bit oracles with exactly `m` winners (`m ≤ 2^n`). -/
noncomputable def minFactorOfCount {n : ℕ} (M : ((Fin n → Bool) → Bool) → ℝ)
    (m : ℕ) (hm : m ≤ 2 ^ n) : ℝ :=
  (Finset.univ.filter fun f : (Fin n → Bool) → Bool => winCount f = m).inf'
    (Finset.filter_nonempty_iff.mpr
      (let ⟨f, hf⟩ := exists_oracle_winCount (n := n) hm; ⟨f, Finset.mem_univ f, hf⟩))
    M

/-- Exact theoretical worst-case distinguishability `D = min_{1 ≤ i ≤ 2^n} min(M_i) - M_0`
(`main.tex:750`) for a marking-factor functional `M` on `n` qubits. -/
noncomputable def schemeWorstDist (n : ℕ) (M : ((Fin n → Bool) → Bool) → ℝ) : ℝ :=
  worstCaseDistinguishability (Nat.pos_of_ne_zero (by positivity : (2 ^ n : ℕ) ≠ 0))
    (fun i : Fin (2 ^ n) => minFactorOfCount M (i.1 + 1) (Nat.succ_le_of_lt i.2))
    (M (fun _ => false))

/-- Monotonicity of `λ ↦ (3 - 2λ) / (10 - 4λ + 2λ²)` on `[0, 1]`. -/
private theorem eigenmarkFactor_ratio_antitone {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb1 : b ≤ 1) :
    (3 - 2 * b) / (10 - 4 * b + 2 * b ^ 2) ≤ (3 - 2 * a) / (10 - 4 * a + 2 * a ^ 2) := by
  have hda : 0 < 10 - 4 * a + 2 * a ^ 2 := by nlinarith [sq_nonneg (a - 1)]
  have hdb : 0 < 10 - 4 * b + 2 * b ^ 2 := by nlinarith [sq_nonneg (b - 1)]
  rw [div_le_div_iff₀ hdb hda]
  have hdiff : (3 - 2 * a) * (10 - 4 * b + 2 * b ^ 2) -
      (3 - 2 * b) * (10 - 4 * a + 2 * a ^ 2) =
      (b - a) * (8 + 6 * a + 6 * b - 4 * a * b) := by ring
  have hfac : 0 ≤ (b - a) * (8 + 6 * a + 6 * b - 4 * a * b) := by
    apply mul_nonneg (by linarith)
    nlinarith
  linarith

/-- **Exact worst-case distinguishability of Eigenmarking** (`main.tex:750, 776`):
for every `n ≥ 1`, `D_eigen(n) = (N² + 2N) / (8N² + 2)` where `N = 2^n`
(yielding `12 / 65 ≈ 0.1846` at `n = 2`). -/
theorem eigenmarkWorstDist_eq {n : ℕ} (hn : 1 ≤ n) :
    schemeWorstDist n eigenmarkFactor =
      (((2 ^ n : ℝ) ^ 2 + 2 * (2 ^ n : ℝ)) / (8 * (2 ^ n : ℝ) ^ 2 + 2)) := by
  have hNge2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hNpos : (0 : ℝ) < 2 ^ n := by positivity
  have hN2 : (2 : ℝ) ≤ 2 ^ n := by exact_mod_cast hNge2
  set N : ℝ := (2 ^ n : ℝ)
  set target : ℝ := (N ^ 2 + 2 * N) / (8 * N ^ 2 + 2)
  have htarget_eq : target =
      (3 - 2 * ((N - 1) / N)) / (10 - 4 * ((N - 1) / N) + 2 * ((N - 1) / N) ^ 2) := by
    have hden1 : 8 * N ^ 2 + 2 ≠ 0 := by positivity
    have hden2 : 10 - 4 * ((N - 1) / N) + 2 * ((N - 1) / N) ^ 2 ≠ 0 := by
      nlinarith [sq_nonneg ((N - 1) / N - 1)]
    simp only [target]
    rw [div_eq_div_iff hden1 hden2]
    field_simp [hNpos.ne']
    ring
  rw [schemeWorstDist, worstCaseDistinguishability_eq, eigenmarkFactor_no_winner (fun _ => rfl),
    sub_zero]
  apply le_antisymm
  · let idx : Fin (2 ^ n) := ⟨2 ^ n - 2, by omega⟩
    have hidx : idx.1 + 1 = 2 ^ n - 1 := by simp [idx]; omega
    have hstep := Finset.inf'_le
      (fun i : Fin (2 ^ n) => minFactorOfCount eigenmarkFactor (i.1 + 1) (Nat.succ_le_of_lt i.2))
      (Finset.mem_univ idx)
    refine hstep.trans ?_
    obtain ⟨f₀, hf₀⟩ := exists_oracle_winCount (n := n) (m := idx.1 + 1) (Nat.succ_le_of_lt idx.2)
    have hmem : f₀ ∈ Finset.univ.filter (fun f : (Fin n → Bool) → Bool => winCount f = idx.1 + 1) :=
      by simp [hf₀]
    refine (Finset.inf'_le eigenmarkFactor hmem).trans ?_
    have hW : ∃ x, f₀ x = true := (winCount_pos_iff f₀).mp (by omega)
    have hNW : ∃ x, f₀ x = false := (winCount_lt_pow_iff f₀).mp (by omega)
    rw [eigenmarkFactor_some_winner hW hNW, htarget_eq]
    have hlam : winFrac f₀ = (N - 1) / N := by
      rw [winFrac_eq, hf₀, hidx, Nat.cast_sub (by omega : 1 ≤ 2 ^ n), Nat.cast_one]
      push_cast [N]
      rfl
    rw [hlam]
  · rw [Finset.le_inf'_iff]
    intro i _
    unfold minFactorOfCount
    rw [Finset.le_inf'_iff]
    intro f hf
    have hcnt : winCount f = i.1 + 1 := (Finset.mem_filter.mp hf).2
    have hW : ∃ x, f x = true := (winCount_pos_iff f).mp (by omega)
    by_cases hNW : ∃ x, f x = false
    · rw [eigenmarkFactor_some_winner hW hNW, htarget_eq]
      have hlt : winCount f < 2 ^ n := (winCount_lt_pow_iff f).mpr hNW
      have hlam_le : winFrac f ≤ (N - 1) / N := by
        rw [winFrac_eq]
        push_cast
        apply div_le_div_of_nonneg_right _ hNpos.le
        have hle : (winCount f : ℝ) + 1 ≤ (2 ^ n : ℝ) := by exact_mod_cast hlt
        linarith
      exact eigenmarkFactor_ratio_antitone (winFrac_nonneg f) hlam_le (by
        rw [div_le_one hNpos]; linarith)
    · push Not at hNW
      have hAll : ∀ x, f x = true := fun x => Bool.eq_true_of_not_eq_false (hNW x)
      rw [eigenmarkFactor_all_winner hAll]
      simp only [target]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

/-- **Exact worst-case distinguishability of Null marking** (`main.tex:750, 777`):
for every `n ≥ 1`, `D_null(n) = (4N² - N) / (10N² - 5N + 1)` where `N = 2^n`
(yielding `20 / 47 ≈ 0.4255` at `n = 2`). -/
theorem nullmarkWorstDist_eq {n : ℕ} (hn : 1 ≤ n) :
    schemeWorstDist n nullmarkFactor =
      (4 * (2 ^ n : ℝ) ^ 2 - (2 ^ n : ℝ)) /
        (10 * (2 ^ n : ℝ) ^ 2 - 5 * (2 ^ n : ℝ) + 1) := by
  have hNge2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  rw [schemeWorstDist, worstCaseDistinguishability_eq, nullmarkFactor_no_winner (fun _ => rfl)]
  have hinf : (Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp
        (Nat.pos_of_ne_zero (by positivity : (2 ^ n : ℕ) ≠ 0))))
      (fun i : Fin (2 ^ n) =>
        minFactorOfCount nullmarkFactor (i.1 + 1) (Nat.succ_le_of_lt i.2))) = 0 := by
    apply le_antisymm
    · let idx : Fin (2 ^ n) := ⟨0, by omega⟩
      refine (Finset.inf'_le _ (Finset.mem_univ idx)).trans ?_
      obtain ⟨f₀, hf₀c, hf₀1⟩ := exists_oracle_winCount_not_allOnes (n := n) (m := 1) (by omega)
      have hmem : f₀ ∈ Finset.univ.filter (fun f : (Fin n → Bool) → Bool => winCount f = 1) := by
        simp [hf₀c]
      refine (Finset.inf'_le nullmarkFactor hmem).trans ?_
      rw [nullmarkFactor_of_has_winner_not_allOnes ((winCount_pos_iff f₀).mp (by omega)) hf₀1]
    · rw [Finset.le_inf'_iff]
      intro i _
      unfold minFactorOfCount
      rw [Finset.le_inf'_iff]
      intro f hf
      have hcnt : winCount f = i.1 + 1 := (Finset.mem_filter.mp hf).2
      exact nullmarkFactor_nonneg_of_has_winner ((winCount_pos_iff f).mp (by omega))
  rw [hinf]
  ring

/-- **Exact worst-case distinguishability of Subtle marking** (`main.tex:750, 778`):
for every `n ≥ 1`, `D_subtle(n) = (2N² - N) / (3N² - 3N + 1)` where `N = 2^n`
(yielding `28 / 37 ≈ 0.7568` at `n = 2`). -/
theorem subtlemarkWorstDist_eq {n : ℕ} (hn : 1 ≤ n) :
    schemeWorstDist n subtlemarkFactor =
      (2 * (2 ^ n : ℝ) ^ 2 - (2 ^ n : ℝ)) /
        (3 * (2 ^ n : ℝ) ^ 2 - 3 * (2 ^ n : ℝ) + 1) := by
  have hNge2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  rw [schemeWorstDist, worstCaseDistinguishability_eq, subtlemarkFactor_no_winner (fun _ => rfl)]
  have hinf : (Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp
        (Nat.pos_of_ne_zero (by positivity : (2 ^ n : ℕ) ≠ 0))))
      (fun i : Fin (2 ^ n) =>
        minFactorOfCount subtlemarkFactor (i.1 + 1) (Nat.succ_le_of_lt i.2))) = 0 := by
    apply le_antisymm
    · let idx : Fin (2 ^ n) := ⟨0, by omega⟩
      refine (Finset.inf'_le _ (Finset.mem_univ idx)).trans ?_
      obtain ⟨f₀, hf₀c, hf₀1⟩ := exists_oracle_winCount_not_allOnes (n := n) (m := 1) (by omega)
      have hmem : f₀ ∈ Finset.univ.filter (fun f : (Fin n → Bool) → Bool => winCount f = 1) := by
        simp [hf₀c]
      refine (Finset.inf'_le subtlemarkFactor hmem).trans ?_
      rw [subtlemarkFactor_of_has_winner_not_allOnes ((winCount_pos_iff f₀).mp (by omega)) hf₀1]
    · rw [Finset.le_inf'_iff]
      intro i _
      unfold minFactorOfCount
      rw [Finset.le_inf'_iff]
      intro f hf
      have hcnt : winCount f = i.1 + 1 := (Finset.mem_filter.mp hf).2
      exact subtlemarkFactor_nonneg_of_has_winner ((winCount_pos_iff f).mp (by omega))
  rw [hinf]
  ring

/-- **Universal worst-case distinguishability ordering** (`main.tex:776-794`):
for every number of qubits `n ≥ 1`,
`0 < D_eigen(n) < D_null(n) < D_subtle(n)`. -/
theorem worstDist_ordering {n : ℕ} (hn : 1 ≤ n) :
    0 < schemeWorstDist n eigenmarkFactor ∧
    schemeWorstDist n eigenmarkFactor < schemeWorstDist n nullmarkFactor ∧
    schemeWorstDist n nullmarkFactor < schemeWorstDist n subtlemarkFactor := by
  have hNge2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hN2 : (2 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hNge2
  set N : ℝ := (2 ^ n : ℝ)
  rw [eigenmarkWorstDist_eq hn, nullmarkWorstDist_eq hn, subtlemarkWorstDist_eq hn]
  refine ⟨?_, ?_, ?_⟩
  · apply div_pos <;> positivity
  · rw [div_lt_div_iff₀ (by positivity) (by nlinarith)]
    have hpoly : (4 * N ^ 2 - N) * (8 * N ^ 2 + 2) -
        (N ^ 2 + 2 * N) * (10 * N ^ 2 - 5 * N + 1) =
        N * ((22 * N - 23) * N ^ 2 + 17 * N - 4) := by ring
    have hpos : 0 < N * ((22 * N - 23) * N ^ 2 + 17 * N - 4) := by
      apply mul_pos (by linarith)
      nlinarith
    linarith
  · rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    have hpoly : (2 * N ^ 2 - N) * (10 * N ^ 2 - 5 * N + 1) -
        (4 * N ^ 2 - N) * (3 * N ^ 2 - 3 * N + 1) =
        N ^ 3 * (8 * N - 5) := by ring
    have hpos : 0 < N ^ 3 * (8 * N - 5) := by
      apply mul_pos (by positivity) (by linarith)
    linarith

/-! ### Unique Universal Global Winning Margin of Eigenmarking (`main.tex:808-809`) -/

/-- **Eigenmarking is the unique scheme with universally positive global winning margin**
(`main.tex:808-809`): for every `n ≥ 1`,
1. Eigenmarking has `W_global > 0` for every nontrivial oracle (`1 ≤ m < 2^n`).
2. Null marking has `W_global = 0` for every oracle with `≥ 1` winner.
3. Subtle marking has `W_global = 0` for every oracle with a winner other than `1…1`
   (in particular, for every oracle with `≥ 2` winners). -/
theorem eigenmark_unique_universal_global_margin {n : ℕ} :
    (∀ (f : (Fin n → Bool) → Bool) (hW : ∃ x, f x = true) (_hNW : ∃ x, f x = false),
      0 < eigenmarkGlobalMargin f hW) ∧
    (∀ (f : (Fin n → Bool) → Bool) (hW : ∃ x, f x = true),
      nullmarkGlobalMargin f hW = 0) ∧
    (∀ (f : (Fin n → Bool) → Bool) (hW : ∃ x, f x = true),
      (∃ x, x ≠ allOnes n ∧ f x = true) → subtlemarkGlobalMargin f hW = 0) :=
  ⟨fun _ hW hNW => eigenmarkGlobalMargin_pos hW hNW,
   fun _ hW => nullmarkGlobalMargin_eq_zero hW,
   fun _ hW hOther => subtlemarkGlobalMargin_eq_zero_of_exists_other_winner hW hOther⟩

/-! ### Formalization Note on Table 3 and `K = N - 1` (`main.tex:758-783`) -/

/-- Table 1 mean marking factors for Eigenmarking across positive-winner scenarios
`i = 1, 2, 3, 4` (`main.tex:665`): `[0.44, 0.46, 0.45, 0.95]`. -/
def table1EigenPosMeans : Fin 4 → ℝ
  | 0 => 0.44
  | 1 => 0.46
  | 2 => 0.45
  | 3 => 0.95

/-- Verification of Table 3 (`main.tex:776`) with `K = 4 = 2^n` positive-winner scenarios:
from Table 1's Eigenmarking means `(0.01, 0.44, 0.46, 0.45, 0.95)`,
`d = ((0.44 - 0.01)(0.46 - 0.01)(0.45 - 0.01)(0.95 - 0.01))^(1/4)` satisfies
`0.531 < d < 0.533` and `53.1 < d / |0.01| < 53.3` (matching Table 3's `0.532` and `53.188`). -/
theorem table3_eigen_avg_dist_k4 :
    (0.531 : ℝ) < averageCaseDistinguishability table1EigenPosMeans 0.01 ∧
    averageCaseDistinguishability table1EigenPosMeans 0.01 < 0.533 ∧
    (53.1 : ℝ) <
      relDistinguishability (averageCaseDistinguishability table1EigenPosMeans 0.01) 0.01 ∧
    relDistinguishability (averageCaseDistinguishability table1EigenPosMeans 0.01) 0.01 < 53.3 := by
  have hprod : ∏ i : Fin 4, (table1EigenPosMeans i - (0.01 : ℝ)) = 0.0800316 := by
    rw [Fin.prod_univ_four]
    simp [table1EigenPosMeans]
    norm_num
  have hd_eq : averageCaseDistinguishability table1EigenPosMeans 0.01 =
      (0.0800316 : ℝ) ^ ((4 : ℝ)⁻¹) := by
    rw [averageCaseDistinguishability_eq, hprod]
    norm_num
  have hlow : (0.531 : ℝ) < (0.0800316 : ℝ) ^ ((4 : ℝ)⁻¹) := by
    have hpow : (0.531 : ℝ) ^ (4 : ℝ) < 0.0800316 := by norm_num
    have h4 : (0 : ℝ) < 4⁻¹ := by norm_num
    have hlt := Real.rpow_lt_rpow (by positivity) hpow h4
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 0.531), mul_inv_cancel₀ (by norm_num),
      Real.rpow_one] at hlt
  have hhigh : (0.0800316 : ℝ) ^ ((4 : ℝ)⁻¹) < 0.533 := by
    have hpow : (0.0800316 : ℝ) < (0.533 : ℝ) ^ (4 : ℝ) := by norm_num
    have h4 : (0 : ℝ) < 4⁻¹ := by norm_num
    have hlt := Real.rpow_lt_rpow (by positivity) hpow h4
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 0.533), mul_inv_cancel₀ (by norm_num),
      Real.rpow_one] at hlt
  rw [hd_eq, relDistinguishability_eq, abs_of_pos (by norm_num : (0 : ℝ) < 0.01)]
  refine ⟨hlow, hhigh, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    linarith

/-- Discrepancy witness for `K = N - 1` at `main.tex:762`: taking the literal `K = 2^2 - 1 = 3`
(instead of `K = 2^2 = 4` positive-winner scenarios) on Table 1's Eigenmarking product
`0.0800316` yields `(0.0800316)^(1/3) < 0.44`, contradicting Table 3's `0.532`. -/
theorem table3_eigen_avg_dist_k3_counterexample :
    (∏ i : Fin 4, (table1EigenPosMeans i - (0.01 : ℝ))) ^ ((3 : ℝ)⁻¹) < 0.44 := by
  have hprod : ∏ i : Fin 4, (table1EigenPosMeans i - (0.01 : ℝ)) = 0.0800316 := by
    rw [Fin.prod_univ_four]
    simp [table1EigenPosMeans]
    norm_num
  rw [hprod]
  have hpow : (0.0800316 : ℝ) < (0.44 : ℝ) ^ (3 : ℝ) := by norm_num
  have h3 : (0 : ℝ) < 3⁻¹ := by norm_num
  have hlt := Real.rpow_lt_rpow (by positivity) hpow h3
  rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 0.44), mul_inv_cancel₀ (by norm_num),
    Real.rpow_one] at hlt

/-! ### Joint Non-Degenerate End-to-End Entailment Witness -/

/-- End-to-end two-qubit (`n = 2`) non-degenerate witness demonstrating all three eigenmarking
schemes simultaneously on both:
1. An entailed pair `(p₀ ∧ p₁) ⊨ (p₀ ∨ p₁)` (zero winners: `M_eigen = 0`, `M_null = -20/47 < 0`,
   `M_subtle = -28/37 < 0`).
2. A non-entailed pair `(p₀ ∨ p₁) ⊭ (p₀ ∧ p₁)` (two winners `01`, `10`: `M_eigen = 4/17 > 0`,
   `W_global(eigen) > 0`, `M_null = 0`, `M_subtle = 0`, while all three have `W_local > 0`). -/
theorem entailment_end_to_end_witness :
    let α₁ : Proposition (Fin 2) := .and (.atom 0) (.atom 1)
    let β₁ : Proposition (Fin 2) := .or (.atom 0) (.atom 1)
    let f₁ := entailmentViolation α₁ β₁
    let f₂ := entailmentViolation β₁ α₁
    (Entails α₁ β₁ ∧
      eigenmarkFactor f₁ = 0 ∧
      nullmarkFactor f₁ = -(20 / 47 : ℝ) ∧
      subtlemarkFactor f₁ = -(28 / 37 : ℝ)) ∧
    (¬ Entails β₁ α₁ ∧
      eigenmarkFactor f₂ = (4 / 17 : ℝ) ∧
      nullmarkFactor f₂ = 0 ∧
      subtlemarkFactor f₂ = 0 ∧
      (∃ (hW : ∃ x, f₂ x = true) (hNW : ∃ x, f₂ x = false),
        0 < eigenmarkGlobalMargin f₂ hW ∧
        0 < eigenmarkLocalMargin f₂ hW hNW ∧
        nullmarkGlobalMargin f₂ hW = 0 ∧
        0 < nullmarkLocalMargin f₂ hW hNW ∧
        subtlemarkGlobalMargin f₂ hW = 0 ∧
        0 < subtlemarkLocalMargin f₂ hW hNW)) := by
  dsimp only
  set α₁ : Proposition (Fin 2) := .and (.atom 0) (.atom 1)
  set β₁ : Proposition (Fin 2) := .or (.atom 0) (.atom 1)
  set f₁ := entailmentViolation α₁ β₁
  set f₂ := entailmentViolation β₁ α₁
  have hf₁ : f₁ = fun _ => false := by
    funext x
    exact (entails_iff_no_winner α₁ β₁).mp entails_witness_and_or x
  have hx0 : f₂ (fun i => i == 0) = true := by
    simp [f₂, α₁, β₁, entailmentViolation_eq_true_iff]
  have hx1 : f₂ (allOnes 2) = false := by
    cases h : f₂ (allOnes 2)
    · rfl
    · have ht := (entailmentViolation_eq_true_iff β₁ α₁ (allOnes 2)).mp h
      simp [α₁] at ht
  have hW : ∃ x, f₂ x = true := ⟨fun i => i == 0, hx0⟩
  have hNW : ∃ x, f₂ x = false := ⟨allOnes 2, hx1⟩
  have hOther : ∃ x, x ≠ allOnes 2 ∧ f₂ x = true := by
    refine ⟨fun i => i == 0, ?_, hx0⟩
    intro heq
    have h1 := congrFun heq 1
    simp [allOnes_apply] at h1
  have hcnt₂ : winCount f₂ = 2 := by
    have hfun : f₂ = fun x : Fin 2 → Bool => x 0 != x 1 := by
      funext x
      change entailmentViolation β₁ α₁ x = _
      rw [entailmentViolation_eq_evalProp]
      cases h0 : x 0 <;> cases h1 : x 1 <;> simp [α₁, β₁, h0, h1]
    rw [winCount_eq, hfun]
    decide
  have hlam₂ : winFrac f₂ = 1 / 2 := by
    rw [winFrac_eq, hcnt₂]
    norm_num
  refine ⟨⟨entails_witness_and_or, ?_, ?_, ?_⟩, ⟨not_entails_witness_or_and, ?_, ?_, ?_, ?_⟩⟩
  · rw [hf₁]
    exact eigenmarkFactor_no_winner (fun _ => rfl)
  · rw [hf₁]
    exact nullmarkFactor_two_qubit_no_winner
  · rw [hf₁]
    exact subtlemarkFactor_two_qubit_no_winner
  · rw [eigenmarkFactor_some_winner hW hNW, hlam₂]
    norm_num
  · exact nullmarkFactor_of_has_winner_not_allOnes hW hx1
  · exact subtlemarkFactor_of_has_winner_not_allOnes hW hx1
  · exact ⟨hW, hNW, eigenmarkGlobalMargin_pos hW hNW, eigenmarkLocalMargin_pos hW hNW,
      nullmarkGlobalMargin_eq_zero hW, nullmarkLocalMargin_pos hW hNW,
      subtlemarkGlobalMargin_eq_zero_of_exists_other_winner hW hOther,
      subtlemarkLocalMargin_pos (by norm_num) hW hNW⟩

end Papers.arxiv_2506_03771
