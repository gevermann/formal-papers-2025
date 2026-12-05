module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imre Bárány and Jeck Lim, "Balancing games on unbounded sets", arXiv:2512.03273 (2025-12-02),
https://arxiv.org/abs/2512.03273. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_03273.SpecialGamePusher
public import Papers.arxiv_2512_03273.SpecialGameChooser

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Data.Nat.Choose.Central

/-!
# Exact Value of the Special Balancing Game (`arXiv:2512.03273`, Theorem `th:bgame`)

This module combines Pusher's lower bounds (`SpecialGamePusher`) and Chooser's winning translates
(`SpecialGameChooser`) to establish the exact critical threshold theorem of
Imre Bárány and Jeck Lim, *"Balancing games on unbounded sets"* (`arXiv:2512.03273`), both for
`V = specialGameVectors n` and for the full hypercube `cubePmVectors n = {-1, 1}^n`, together
with the asymptotic estimate `M_crit(n) = 2^(n - 2) (1 - O(n^(-1/2)))` (`main.tex:170`).

## Main declarations

- `Papers.arxiv_2512_03273.criticalThreshold`,
  `Papers.arxiv_2512_03273.th_bgame_odd`,
  `Papers.arxiv_2512_03273.th_bgame_even_not_pow2`,
  `Papers.arxiv_2512_03273.th_bgame_pow2`,
  `Papers.arxiv_2512_03273.th_bgame`,
  `Papers.arxiv_2512_03273.th_bgame_pusher`,
  `Papers.arxiv_2512_03273.criticalThreshold_abs_sub_le`,
  `Papers.arxiv_2512_03273.th_bgame_critical_asymptotic`.
- `Papers.arxiv_2512_03273.isVClosed_cubePmVectors_iff`,
  `Papers.arxiv_2512_03273.chooserWins_cubePmVectors_iff`,
  `Papers.arxiv_2512_03273.pusherWins_cubePmVectors_iff`,
  `Papers.arxiv_2512_03273.th_bgame_cubePm`.
- `Papers.arxiv_2512_03273.th_bgame_small_values`.

## Source correspondence

Formalizes Section 1 (`main.tex:152-171`) of
`main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_03273

open Function Set Finset

/-! ### Main balancing game threshold theorem -/

section MainTheorem

/-- The critical threshold `M_crit(n)` from `\label{th:bgame}` (`main.tex:163-168`):
- `2 ^ (n - 2) - choose (n - 1) ((n - 1) / 2) / 2` when `n` is odd;
- `2 ^ (n - 2) - choose (n - 1) (n / 2) / 2` when `n` is even and not a power of `2`;
- `2 ^ (n - 2) - choose (n - 1) (n / 2) / 2 + 1 / 2` when `n` is a power of `2`. -/
noncomputable def criticalThreshold (n : ℕ) : ℝ :=
  if Odd n then
    (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2
  else if ∃ k : Fin (n + 1), n = 2 ^ k.1 then
    (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 + 1 / 2
  else
    (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2

private lemma exists_fin_pow2_iff {n : ℕ} :
    (∃ k : Fin (n + 1), n = 2 ^ k.1) ↔ ∃ k : ℕ, n = 2 ^ k := by
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k.1, hk⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k, Nat.lt_succ_of_lt Nat.lt_two_pow_self⟩, rfl⟩

/-- `criticalThreshold n` in the odd case. -/
theorem criticalThreshold_of_odd {n : ℕ} (hodd : Odd n) :
    criticalThreshold n =
      (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2 := by
  simp [criticalThreshold, hodd]

/-- `criticalThreshold n` in the even non-power-of-two case. -/
theorem criticalThreshold_of_even_not_pow2 {n : ℕ} (he : Even n) (hnpow : ¬ ∃ k : ℕ, n = 2 ^ k) :
    criticalThreshold n =
      (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 := by
  have hnot_odd : ¬ Odd n := Nat.not_odd_iff_even.mpr he
  have hnot_fin : ¬ ∃ k : Fin (n + 1), n = 2 ^ k.1 := by
    rwa [exists_fin_pow2_iff]
  simp [criticalThreshold, hnot_odd, hnot_fin]

/-- `criticalThreshold n` in the power-of-two case (`n = 2 ^ k`, `k ≥ 1`). -/
theorem criticalThreshold_of_pow2 {n k : ℕ} (hn : n = 2 ^ k) (hk : 1 ≤ k) :
    criticalThreshold n =
      (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 + 1 / 2 := by
  have he : Even n := by
    rw [hn]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨k', rfl⟩
    rw [pow_succ']
    exact even_two_mul _
  have hnot_odd : ¬ Odd n := Nat.not_odd_iff_even.mpr he
  have hfin : ∃ m : Fin (n + 1), n = 2 ^ m.1 := exists_fin_pow2_iff.mpr ⟨k, hn⟩
  simp [criticalThreshold, hnot_odd, hfin]

/-- **Theorem `th:bgame` (1), odd `n` (`main.tex:163-164`)**: for odd `n ≥ 2`, Chooser has a
winning strategy in `G(specialGameVectors n, coordUpperSet n M)` if and only if
`M ≥ 2 ^ (n - 2) - (1 / 2) * choose (n - 1) ((n - 1) / 2)`. -/
theorem th_bgame_odd {n : ℕ} (hodd : Odd n) (hn : 2 ≤ n) (M : ℝ) :
    (∃ C : ChooserStrategy (specialGameVectors n : Set (Fin n → ℝ)),
      ChooserWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) C) ↔
      (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2 ≤ M := by
  constructor
  · intro hC
    by_contra hlt
    obtain ⟨P, hP⟩ := pusherWins_specialGame_of_lt_odd hodd hn (not_le.mp hlt)
    exact absurd hC ((determined_iff _ _).mp ⟨P, hP⟩)
  · intro hM
    obtain ⟨m, rfl⟩ := hodd
    exact chooserWins_specialGame_odd ⟨m, rfl⟩ (by omega) hM

/-- **Theorem `th:bgame` (2), even non-power-of-two `n` (`main.tex:165-166`)**: for even `n ≥ 2` not
of the form `2 ^ k`, Chooser has a winning strategy in `G(specialGameVectors n, coordUpperSet n M)`
if and only if `M ≥ 2 ^ (n - 2) - (1 / 2) * choose (n - 1) (n / 2)`. -/
theorem th_bgame_even_not_pow2 {n : ℕ} (he : Even n) (hn : 2 ≤ n)
    (hnpow : ¬ ∃ k : ℕ, n = 2 ^ k) (M : ℝ) :
    (∃ C : ChooserStrategy (specialGameVectors n : Set (Fin n → ℝ)),
      ChooserWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) C) ↔
      (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 ≤ M := by
  constructor
  · intro hC
    by_contra hlt
    obtain ⟨P, hP⟩ := pusherWins_specialGame_of_lt_not_pow2 hn (not_le.mp hlt)
    exact absurd hC ((determined_iff _ _).mp ⟨P, hP⟩)
  · intro hM
    exact chooserWins_specialGame_even_not_pow2 he hn hnpow hM

/-- **Theorem `th:bgame` (3), power-of-two `n` (`main.tex:167-168`)**: for `n = 2 ^ k` with
`1 ≤ k`, Chooser has a winning strategy in `G(specialGameVectors n, coordUpperSet n M)` if and only
if `M ≥ 2 ^ (n - 2) - (1 / 2) * choose (n - 1) (n / 2) + 1 / 2`. -/
theorem th_bgame_pow2 {n k : ℕ} (hn : n = 2 ^ k) (hk : 1 ≤ k) (M : ℝ) :
    (∃ C : ChooserStrategy (specialGameVectors n : Set (Fin n → ℝ)),
      ChooserWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) C) ↔
      (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 + 1 / 2 ≤ M := by
  have hn2 : 2 ≤ n := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  constructor
  · intro hC
    by_contra hlt
    obtain ⟨P, hP⟩ := pusherWins_specialGame_of_lt_pow2 hn2 ⟨k, hn⟩ (not_le.mp hlt)
    exact absurd hC ((determined_iff _ _).mp ⟨P, hP⟩)
  · intro hM
    exact chooserWins_specialGame_pow2 hn hk hM

/-- Unified threshold form of `\label{th:bgame}`: Chooser wins
`G(specialGameVectors n, coordUpperSet n M)` if and only if `criticalThreshold n ≤ M`. -/
theorem chooserWins_specialGame_iff_ge_criticalThreshold {n : ℕ} (hn : 2 ≤ n) (M : ℝ) :
    (∃ C : ChooserStrategy (specialGameVectors n : Set (Fin n → ℝ)),
      ChooserWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) C) ↔
      criticalThreshold n ≤ M := by
  rcases Nat.even_or_odd n with he | hodd
  · by_cases hpow : ∃ k : ℕ, n = 2 ^ k
    · rcases hpow with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by
        rcases k with _ | k
        · simp at hn
        · omega
      rw [criticalThreshold_of_pow2 rfl hk1]
      exact th_bgame_pow2 rfl hk1 M
    · rw [criticalThreshold_of_even_not_pow2 he hpow]
      exact th_bgame_even_not_pow2 he hn hpow M
  · rw [criticalThreshold_of_odd hodd]
    exact th_bgame_odd hodd hn M

/-- **Theorem `th:bgame` (`main.tex:160-170`)**: for every `n ≥ 2` and `M : ℝ`, exact necessary
and sufficient condition for Chooser to win `G(specialGameVectors n, coordUpperSet n M)` across
all three cases (`n` odd, `n` even not a power of `2`, and `n` a power of `2`). -/
theorem th_bgame {n : ℕ} (hn : 2 ≤ n) (M : ℝ) :
    (Odd n →
      ((∃ C : ChooserStrategy (specialGameVectors n : Set (Fin n → ℝ)),
        ChooserWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) C) ↔
        (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2 ≤ M)) ∧
    (Even n → ¬ (∃ k : ℕ, n = 2 ^ k) →
      ((∃ C : ChooserStrategy (specialGameVectors n : Set (Fin n → ℝ)),
        ChooserWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) C) ↔
        (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 ≤ M)) ∧
    ((∃ k : ℕ, n = 2 ^ k) →
      ((∃ C : ChooserStrategy (specialGameVectors n : Set (Fin n → ℝ)),
        ChooserWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) C) ↔
        (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 + 1 / 2 ≤ M)) := by
  refine ⟨fun hodd ↦ th_bgame_odd hodd hn M,
    fun he hnpow ↦ th_bgame_even_not_pow2 he hn hnpow M, ?_⟩
  rintro ⟨k, hk⟩
  have hk1 : 1 ≤ k := by
    rcases k with _ | k
    · simp at hk; omega
    · omega
  exact th_bgame_pow2 hk hk1 M

/-- Pusher characterization corresponding to `\label{th:bgame}`: Pusher wins
`G(specialGameVectors n, coordUpperSet n M)` iff `M` is strictly below the threshold. -/
theorem th_bgame_pusher {n : ℕ} (hn : 2 ≤ n) (M : ℝ) :
    (Odd n →
      ((∃ P : PusherStrategy (specialGameVectors n : Set (Fin n → ℝ)),
        PusherWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) P) ↔
        M < (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2)) ∧
    (Even n → ¬ (∃ k : ℕ, n = 2 ^ k) →
      ((∃ P : PusherStrategy (specialGameVectors n : Set (Fin n → ℝ)),
        PusherWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) P) ↔
        M < (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2)) ∧
    ((∃ k : ℕ, n = 2 ^ k) →
      ((∃ P : PusherStrategy (specialGameVectors n : Set (Fin n → ℝ)),
        PusherWins (specialGameVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) P) ↔
        M < (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 + 1 / 2)) := by
  obtain ⟨h1, h2, h3⟩ := th_bgame hn M
  refine ⟨fun hodd ↦ ?_, fun he hnpow ↦ ?_, fun hpow ↦ ?_⟩
  · rw [determined_iff, h1 hodd, not_le]
  · rw [determined_iff, h2 he hnpow, not_le]
  · rw [determined_iff, h3 hpow, not_le]

/-- Explicit non-asymptotic error bound for `\label{th:bgame}` (`main.tex:170`): for all `n ≥ 2`,
the critical threshold satisfies `|(2 : ℝ) ^ (n - 2) - criticalThreshold n| ≤ 2 ^ (n - 2) / √n`,
using `Nat.choose_middle_mul_sqrt_le_two_pow` and matching `((n - 1) / 2)` for both parities. -/
theorem criticalThreshold_abs_sub_le {n : ℕ} (hn : 2 ≤ n) :
    |(2 : ℝ) ^ (n - 2) - criticalThreshold n| ≤ (2 : ℝ) ^ (n - 2) / Real.sqrt n := by
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast (by omega : n - 1 + 1 = n)
  have hmid : (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) * Real.sqrt n ≤ (2 : ℝ) ^ (n - 1) := by
    have h0 := Nat.choose_middle_mul_sqrt_le_two_pow (n - 1)
    rwa [hcast] at h0
  have hpow : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  have hsqrt_pos : (0 : ℝ) < Real.sqrt n := by positivity
  have hhalf_le : (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2 ≤ (2 : ℝ) ^ (n - 2) / Real.sqrt n := by
    rw [le_div_iff₀ hsqrt_pos]
    nlinarith [hmid, hpow]
  have hchoose_ge : (1 : ℝ) ≤ (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self (n - 1) 2)
  have heven_symm : Even n → Nat.choose (n - 1) (n / 2) = Nat.choose (n - 1) ((n - 1) / 2) := by
    intro he
    rw [Nat.choose_symm_of_eq_add (by omega : n - 1 = n / 2 + (n - 1) / 2)]
  rcases Nat.even_or_odd n with he | hodd
  · by_cases hpow2 : ∃ k : ℕ, n = 2 ^ k
    · rcases hpow2 with ⟨k, rfl⟩
      have hk1 : 1 ≤ k := by
        rcases k with _ | k
        · simp at hn
        · omega
      rw [criticalThreshold_of_pow2 rfl hk1, heven_symm he]
      have hdiff :
          (2 : ℝ) ^ (2 ^ k - 2) -
            ((2 : ℝ) ^ (2 ^ k - 2) - (Nat.choose (2 ^ k - 1) ((2 ^ k - 1) / 2) : ℝ) / 2 +
              1 / 2) =
            (Nat.choose (2 ^ k - 1) ((2 ^ k - 1) / 2) : ℝ) / 2 - 1 / 2 := by ring
      rw [hdiff, abs_of_nonneg (by linarith)]
      linarith
    · rw [criticalThreshold_of_even_not_pow2 he hpow2, heven_symm he]
      have hdiff :
          (2 : ℝ) ^ (n - 2) -
            ((2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2) =
            (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2 := by ring
      rw [hdiff, abs_of_nonneg (by positivity)]
      exact hhalf_le
  · rw [criticalThreshold_of_odd hodd]
    have hdiff :
        (2 : ℝ) ^ (n - 2) -
          ((2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2) =
          (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2 := by ring
    rw [hdiff, abs_of_nonneg (by positivity)]
    exact hhalf_le

/-- **Asymptotic claim in Theorem `th:bgame` (`main.tex:170`)**: in all three parity regimes,
the critical threshold `criticalThreshold n` equals `2 ^ (n - 2) * (1 - O(n ^ (-1 / 2)))`:
`criticalThreshold n ≤ 2 ^ (n - 2)` for `n ≥ 2` and
`(fun n : ℕ ↦ (2 : ℝ) ^ (n - 2) - criticalThreshold n) =O[atTop]
  (fun n : ℕ ↦ (2 : ℝ) ^ (n - 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)))`. -/
theorem th_bgame_critical_asymptotic :
    (∀ n : ℕ, 2 ≤ n → criticalThreshold n ≤ (2 : ℝ) ^ (n - 2)) ∧
    ((fun n : ℕ ↦ (2 : ℝ) ^ (n - 2) - criticalThreshold n) =O[Filter.atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ (n - 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  refine ⟨fun n hn ↦ ?_, Asymptotics.IsBigO.of_bound 1 ?_⟩
  · have hchoose_ge : (1 : ℝ) ≤ (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.div_le_self (n - 1) 2)
    have heven_symm : Even n → Nat.choose (n - 1) (n / 2) = Nat.choose (n - 1) ((n - 1) / 2) := by
      intro he
      rw [Nat.choose_symm_of_eq_add (by omega : n - 1 = n / 2 + (n - 1) / 2)]
    rcases Nat.even_or_odd n with he | hodd
    · by_cases hpow2 : ∃ k : ℕ, n = 2 ^ k
      · rcases hpow2 with ⟨k, rfl⟩
        have hk1 : 1 ≤ k := by
          rcases k with _ | k
          · simp at hn
          · omega
        rw [criticalThreshold_of_pow2 rfl hk1, heven_symm he]
        linarith
      · rw [criticalThreshold_of_even_not_pow2 he hpow2]
        have : 0 ≤ (Nat.choose (n - 1) (n / 2) : ℝ) / 2 := by positivity
        linarith
    · rw [criticalThreshold_of_odd hodd]
      have : 0 ≤ (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2 := by positivity
      linarith
  · rw [Filter.eventually_atTop]
    refine ⟨2, fun n hn ↦ ?_⟩
    have hbd := criticalThreshold_abs_sub_le hn
    have hsqrt_rpow : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (n : ℝ)
    have hrpow_neg : ((n : ℝ) ^ (-(1 / 2 : ℝ))) = (Real.sqrt n)⁻¹ := by
      rw [Real.rpow_neg (Nat.cast_nonneg n), hsqrt_rpow]
    have hrhs_pos : 0 ≤ (2 : ℝ) ^ (n - 2) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    rw [Real.norm_eq_abs, one_mul, Real.norm_of_nonneg hrhs_pos, hrpow_neg, ← div_eq_mul_inv]
    exact hbd

end MainTheorem

/-! ### Equivalence with the full hypercube game `{-1, 1}^n` (`main.tex:152-156`) -/

section HypercubeEquivalence

/-- For `1 ≤ n`, a set `T` is closed under `cubePmVectors n = {-1, 1}^n` if and only if it is
closed under `specialGameVectors n = {v ∈ {-1, 1}^n | v 0 = 1}` (`main.tex:155-156`). -/
theorem isVClosed_cubePmVectors_iff {n : ℕ} (hn : 1 ≤ n) (T : Set (Fin n → ℝ)) :
    IsVClosed (cubePmVectors n : Set (Fin n → ℝ)) T ↔
      IsVClosed (specialGameVectors n : Set (Fin n → ℝ)) T := by
  constructor
  · intro hT
    exact hT.mono (by
      intro v hv
      exact Finset.mem_coe.mpr (specialGameVectors_subset_cubePmVectors n (Finset.mem_coe.mp hv)))
  · intro hT
    rw [isVClosed_iff] at hT ⊢
    intro t ht u hu
    rw [Finset.mem_coe, cubePmVectors_eq_union hn, Finset.mem_union, Finset.mem_image] at hu
    rcases hu with huV | ⟨v, hvV, rfl⟩
    · exact hT t ht u huV
    · rcases hT t ht v hvV with hplus | hminus
      · exact Or.inr (by simpa [sub_neg_eq_add] using hplus)
      · exact Or.inl (by simpa [← sub_eq_add_neg] using hminus)

/-- For `1 ≤ n`, Chooser wins `G({-1, 1}^n, K)` if and only if Chooser wins
`G(specialGameVectors n, K)`. -/
theorem chooserWins_cubePmVectors_iff {n : ℕ} (hn : 1 ≤ n) (K : Set (Fin n → ℝ)) :
    (∃ C : ChooserStrategy (cubePmVectors n : Set (Fin n → ℝ)),
      ChooserWins (cubePmVectors n : Set (Fin n → ℝ)) K C) ↔
    (∃ C : ChooserStrategy (specialGameVectors n : Set (Fin n → ℝ)),
      ChooserWins (specialGameVectors n : Set (Fin n → ℝ)) K C) := by
  simp only [chooserWins_iff_exists_isVClosed, isVClosed_cubePmVectors_iff hn]

/-- For `1 ≤ n`, Pusher wins `G({-1, 1}^n, K)` if and only if Pusher wins
`G(specialGameVectors n, K)`. -/
theorem pusherWins_cubePmVectors_iff {n : ℕ} (hn : 1 ≤ n) (K : Set (Fin n → ℝ)) :
    (∃ P : PusherStrategy (cubePmVectors n : Set (Fin n → ℝ)),
      PusherWins (cubePmVectors n : Set (Fin n → ℝ)) K P) ↔
    (∃ P : PusherStrategy (specialGameVectors n : Set (Fin n → ℝ)),
      PusherWins (specialGameVectors n : Set (Fin n → ℝ)) K P) := by
  simp only [pusherWins_iff_not_exists_isVClosed, isVClosed_cubePmVectors_iff hn]

/-- **Theorem `th:bgame` for the full hypercube `V = {-1, 1}^n` (`main.tex:152-169`)**. -/
theorem th_bgame_cubePm {n : ℕ} (hn : 2 ≤ n) (M : ℝ) :
    (Odd n →
      ((∃ C : ChooserStrategy (cubePmVectors n : Set (Fin n → ℝ)),
        ChooserWins (cubePmVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) C) ↔
        (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) ((n - 1) / 2) : ℝ) / 2 ≤ M)) ∧
    (Even n → ¬ (∃ k : ℕ, n = 2 ^ k) →
      ((∃ C : ChooserStrategy (cubePmVectors n : Set (Fin n → ℝ)),
        ChooserWins (cubePmVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) C) ↔
        (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 ≤ M)) ∧
    ((∃ k : ℕ, n = 2 ^ k) →
      ((∃ C : ChooserStrategy (cubePmVectors n : Set (Fin n → ℝ)),
        ChooserWins (cubePmVectors n : Set (Fin n → ℝ)) (coordUpperSet n M) C) ↔
        (2 : ℝ) ^ (n - 2) - (Nat.choose (n - 1) (n / 2) : ℝ) / 2 + 1 / 2 ≤ M)) := by
  simpa only [chooserWins_cubePmVectors_iff (by omega : 1 ≤ n)] using th_bgame hn M

/-- Non-vacuity small-dimension thresholds from `\label{th:bgame}`: exact critical values
`1` (`n = 2`), `1` (`n = 3`), and `3` (`n = 4`). -/
theorem th_bgame_small_values (M : ℝ) :
    ((∃ C : ChooserStrategy (specialGameVectors 2 : Set (Fin 2 → ℝ)),
      ChooserWins (specialGameVectors 2 : Set (Fin 2 → ℝ)) (coordUpperSet 2 M) C) ↔
        (1 : ℝ) ≤ M) ∧
    ((∃ C : ChooserStrategy (specialGameVectors 3 : Set (Fin 3 → ℝ)),
      ChooserWins (specialGameVectors 3 : Set (Fin 3 → ℝ)) (coordUpperSet 3 M) C) ↔
        (1 : ℝ) ≤ M) ∧
    ((∃ C : ChooserStrategy (specialGameVectors 4 : Set (Fin 4 → ℝ)),
      ChooserWins (specialGameVectors 4 : Set (Fin 4 → ℝ)) (coordUpperSet 4 M) C) ↔
        (3 : ℝ) ≤ M) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := th_bgame_pow2 (n := 2) (k := 1) rfl le_rfl M
    refine h.trans ⟨fun h1 ↦ by norm_num at h1; exact h1, fun h1 ↦ by norm_num; exact h1⟩
  · have h := th_bgame_odd (n := 3) ⟨1, rfl⟩ (by decide) M
    refine h.trans ⟨fun h1 ↦ by norm_num at h1; exact h1, fun h1 ↦ by norm_num; exact h1⟩
  · have h := th_bgame_pow2 (n := 4) (k := 2) rfl (by decide) M
    refine h.trans ⟨fun h1 ↦ by norm_num at h1; exact h1, fun h1 ↦ by norm_num; exact h1⟩

end HypercubeEquivalence

end Papers.arxiv_2512_03273
