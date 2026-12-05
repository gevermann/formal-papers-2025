module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Hai Le, Thanh Phong Pham, Tuan Thanh
   Nguyen, Kui Cai, Kees A. Schouhamer Immink, "From One-Dimensional Codes to Two-Dimensional
   Codes: A Universal Framework for the Bounded-Weight Constraint", arXiv:2509.01240 (v1),
   https://arxiv.org/abs/2509.01240. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01240.MainTheorem
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.InformationTheory.Hamming

/-!
# Remark 1, Concrete Theorem 1 Instantiation, and Errata Counterexamples

This module formalizes Remark 1 (`3.tex`, lines 237–239) and the
$f(n) = n / 2 - \log_2 n$ comparison (`2.tex`, lines 130–152),
provides a concrete non-vacuous polarity-bit instantiation of **Theorem 1**
(`capacity2D_eq_capacity1D_and_capacityApproaching`) for $f(n) = n / 2 - \log_2 n$, and formalizes
concrete finite counterexamples to the simplified row/column-weight assertions in `3.tex` lines
191–202 together with verification that our repaired `encodeRedundancyArray` avoids them.

## Main declarations

* `halfSubLogBound`: the explicit bound $f(n) = n / 2 - \log_2 n$.
* `redundancyRows_half_sub_log_isBigO`: $c(n) = \mathrm{redundancyRows}\, n\, f = O(\log_2 n)$
  (specifically $c(n) \le 11 \log_2 n$ for $n \ge 16$).
* `nguyen_divisibility_lower_bound`, `remark1_half_sub_log_n128_comparison`: Remark 1 / Section
  2.2 contrast showing why $c f(n) / n \in \mathbb{N}$ forces $c \ge n / (2 \log_2 n)$ when
  $n = 2^r$ (and even forces $c \ge 128$ at $n = 128$), whereas `redundancyRows` needs only
  $39 < 128$ rows and `encode2D` remains valid.
* `polarityEncoder1D`, `polarityDecoder1D`, `theorem1_concrete_half_sub_log_example`: concrete
  non-vacuous instantiation of Theorem 1 on $f(n) = n / 2 - \log_2 n$, proving
  $\mathbf{c}_f = 1$, $\mathbf{cap}_f = 1$, and `IsCapacityApproaching2D`.
* `paperRedundancyArrayRow0`, `errata_paper_row_weight_n23`, `errata_paper_row_weight_n64`,
  `errata_paper_col_weight_equality_n64`: concrete finite counterexamples attesting the indexing
  and strict-inequality errata in `3.tex` lines 191–202, contrasted with `encodeRedundancyArray`.

## Source correspondence

* `2.tex` (`\label{sec:prelim}`):
  * Lines 130–152: `halfSubLogBound`, `redundancyRows_half_sub_log_isBigO`,
    `nguyen_divisibility_lower_bound`, `remark1_half_sub_log_n128_comparison`.
* `3.tex` (`\label{mainresult}`):
  * Remark 1 (lines 237–239): `remark1_half_sub_log_n128_comparison`.
  * Theorem 1 (`\label{main-theorem}`, lines 215–229) & `1.tex` line 10 (polarity bit code):
    `polarityEncoder1D`, `theorem1_concrete_half_sub_log_example`.
  * Lines 191–202 (interleaved array $C$ weight inequalities): `paperRedundancyArrayRow0`,
    `errata_paper_row_weight_n23`, `errata_paper_row_weight_n64`,
    `errata_paper_col_weight_equality_n64` (see `README.md#formalization-notes`).
-/

public section

open Filter Topology

namespace Papers.arxiv_2509_01240

section HalfSubLogHelpers

/-- The concrete bounded-weight profile $f(n) = n / 2 - \log_2 n$ analyzed in Section 2.2
(`2.tex`, line 148). -/
noncomputable def halfSubLogBound (n : ℕ) : ℝ :=
  (n : ℝ) / 2 - Real.logb 2 (n : ℝ)

/-- Unfolding lemma for `halfSubLogBound`. -/
theorem halfSubLogBound_def (n : ℕ) :
    halfSubLogBound n = (n : ℝ) / 2 - Real.logb 2 (n : ℝ) := by
  unfold halfSubLogBound
  rfl

private theorem nat_pow_four_le_two_pow {n : ℕ} (hn : 16 ≤ n) : n ^ 4 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
      by_cases hk16 : 16 ≤ k
      · have hih := ih hk16
        have h4 : 16 * k ^ 3 ≤ k ^ 4 := by
          calc
            16 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right _ hk16
            _ = k ^ 4 := by ring
        have h3 : 256 * k ≤ k ^ 3 := by
          calc
            256 * k = (16 * 16) * k := by ring
            _ ≤ (k * k) * k := Nat.mul_le_mul (Nat.mul_le_mul hk16 hk16) le_rfl
            _ = k ^ 3 := by ring
        have h2 : 16 * k ≤ k ^ 2 := by
          calc
            16 * k ≤ k * k := Nat.mul_le_mul_right _ hk16
            _ = k ^ 2 := by ring
        have h6 : 6 * k ^ 2 ≤ k ^ 3 := by
          calc
            6 * k ^ 2 ≤ 16 * k ^ 2 := by omega
            _ ≤ k * k ^ 2 := Nat.mul_le_mul_right _ hk16
            _ = k ^ 3 := by ring
        have hpoly : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
          have hexp : (k + 1) ^ 4 = k ^ 4 + 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 := by ring
          omega
        calc
          (k + 1) ^ 4 ≤ 2 * k ^ 4 := hpoly
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 hih
          _ = 2 ^ (k + 1) := by rw [pow_succ']
      · have hk15 : k = 15 := by omega
        subst hk15
        norm_num

private theorem four_le_logb_two {n : ℕ} (hn : 16 ≤ n) : 4 ≤ Real.logb 2 (n : ℝ) := by
  have hle : (2 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
  simpa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h

private theorem logb_two_le_quarter {n : ℕ} (hn : 16 ≤ n) :
    Real.logb 2 (n : ℝ) ≤ (n : ℝ) / 4 := by
  have hpow : (n : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ (n : ℕ) := by
    exact_mod_cast nat_pow_four_le_two_pow hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ (4 : ℕ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    positivity
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hpow
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    mul_one] at h
  norm_num at h
  linarith

private theorem halfSubLogBound_ge_quarter {n : ℕ} (hn : 16 ≤ n) :
    (n : ℝ) / 4 ≤ halfSubLogBound n := by
  rw [halfSubLogBound_def]
  linarith [logb_two_le_quarter hn]

private theorem halfSubLogBound_pos {n : ℕ} (hn : 16 ≤ n) :
    0 < halfSubLogBound n := by
  have hq := halfSubLogBound_ge_quarter hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  linarith

private theorem tendsto_logb_div_nat :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have hnat : (fun n : ℕ ↦ Real.log (n : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    hnat.tendsto_div_nhds_zero
  have hmul := ht.const_mul (1 / Real.log 2)
  rw [mul_zero] at hmul
  refine hmul.congr fun n ↦ ?_
  rw [Real.logb]
  ring

end HalfSubLogHelpers

section Remark1AndComparison

/-- **Section 2.2 / Remark 1 upper bound**: for $f(n) = n / 2 - \log_2 n$, the framework's
redundancy row count satisfies $c(n) = O(\log_2 n)$ (`2.tex`,
line 152). Specifically, $c(n) \le 11 \log_2 n$ for all $n \ge 16$. -/
theorem redundancyRows_half_sub_log_isBigO :
    IsBigOSeq (fun n ↦ (redundancyRows n halfSubLogBound : ℝ))
      (fun n ↦ Real.logb 2 (n : ℝ)) := by
  rw [isBigOSeq_iff]
  refine ⟨11, by norm_num, 16, fun n hn ↦ ?_⟩
  have hlog4 : 4 ≤ Real.logb 2 (n : ℝ) := four_le_logb_two hn
  have hf_ge : (n : ℝ) / 4 ≤ halfSubLogBound n := halfSubLogBound_ge_quarter hn
  have hf_pos : 0 < halfSubLogBound n := halfSubLogBound_pos hn
  have hdiv_le : (n : ℝ) / halfSubLogBound n ≤ 4 := by
    rw [div_le_iff₀ hf_pos]
    linarith
  have hceil_div : Nat.ceil ((n : ℝ) / halfSubLogBound n) ≤ 4 :=
    Nat.ceil_le.mpr (by exact_mod_cast hdiv_le)
  have hceil_log :
      (Nat.ceil (Real.logb 2 (n : ℝ) + 6) : ℝ) ≤ (11 / 4 : ℝ) * Real.logb 2 (n : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.logb 2 (n : ℝ) + 6)
    linarith
  have hc_def : (redundancyRows n halfSubLogBound : ℝ) =
      (Nat.ceil ((n : ℝ) / halfSubLogBound n) : ℝ) *
        (Nat.ceil (Real.logb 2 (n : ℝ) + 6) : ℝ) := by
    rw [redundancyRows_def]
    push_cast
    rfl
  rw [abs_of_nonneg (Nat.cast_nonneg _), hc_def]
  have hceil_divR : (Nat.ceil ((n : ℝ) / halfSubLogBound n) : ℝ) ≤ 4 := by
    exact_mod_cast hceil_div
  have hmul : (Nat.ceil ((n : ℝ) / halfSubLogBound n) : ℝ) *
      (Nat.ceil (Real.logb 2 (n : ℝ) + 6) : ℝ) ≤
      4 * ((11 / 4 : ℝ) * Real.logb 2 (n : ℝ)) :=
    mul_le_mul hceil_divR hceil_log (Nat.cast_nonneg _) (by norm_num)
  linarith

/-- **Section 2.2 / Remark 1 lower bound** (`2.tex`, lines 148–151): for $n = 2^r$ ($r \ge 3$)
and $f(n) = n / 2 - \log_2 n$, any positive integer $c$ satisfying Nguyen et al.'s divisibility
condition $c f(n) / n \in \mathbb{N}$ automatically satisfies $2 c \log_2 n / n \in \mathbb{N}$
with $2 c \log_2 n / n \ge 1$, forcing $c \ge n / (2 \log_2 n)$. -/
theorem nguyen_divisibility_lower_bound {r c k : ℕ} (hr : 3 ≤ r) (hc : 0 < c)
    (hdiv : (c : ℝ) * halfSubLogBound (2 ^ r) / ((2 ^ r : ℕ) : ℝ) = (k : ℝ)) :
    (∃ m : ℕ, 1 ≤ m ∧ (c : ℝ) * (2 * Real.logb 2 ((2 ^ r : ℕ) : ℝ)) /
        ((2 ^ r : ℕ) : ℝ) = (m : ℝ)) ∧
      ((2 ^ r : ℕ) : ℝ) / (2 * Real.logb 2 ((2 ^ r : ℕ) : ℝ)) ≤ (c : ℝ) := by
  set n : ℕ := 2 ^ r
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog : Real.logb 2 (n : ℝ) = (r : ℝ) := by
    dsimp [n]
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  have hf_eq : halfSubLogBound n = (n : ℝ) / 2 - (r : ℝ) := by
    rw [halfSubLogBound_def, hlog]
  have hf_pos : 0 < halfSubLogBound n := by
    rw [hf_eq]
    have hpow : 2 * r < 2 ^ r := by
      clear hn_pos hlog hdiv hf_eq
      induction r, hr using Nat.le_induction with
      | base => norm_num
      | succ s hs ih =>
          have h2s : 2 ≤ 2 ^ s := le_trans (by omega : 2 ≤ 2 * s) (le_of_lt ih)
          calc
            2 * (s + 1) = 2 * s + 2 := by ring
            _ < 2 ^ s + 2 ^ s := by omega
            _ = 2 ^ (s + 1) := by rw [pow_succ']; ring
    have hpowR : (2 : ℝ) * (r : ℝ) < (n : ℝ) := by
      dsimp [n]
      exact_mod_cast hpow
    linarith
  have hlt_half : (k : ℝ) < (c : ℝ) / 2 := by
    rw [← hdiv]
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    have hf_lt : halfSubLogBound n < (n : ℝ) / 2 := by
      rw [hf_eq]
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
      linarith
    have hmul : (c : ℝ) * halfSubLogBound n < (c : ℝ) * ((n : ℝ) / 2) :=
      mul_lt_mul_of_pos_left hf_lt hc_pos
    have hdiv_lt := div_lt_div_of_pos_right hmul hn_pos
    have hrhs : (c : ℝ) * ((n : ℝ) / 2) / (n : ℝ) = (c : ℝ) / 2 := by
      field_simp [hn_pos.ne']
    linarith
  have h2k_lt_c : 2 * k < c := by
    have hltR : ((2 * k : ℕ) : ℝ) < (c : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hltR
  have hrel : (c : ℝ) * (2 * Real.logb 2 (n : ℝ)) / (n : ℝ) = ((c - 2 * k : ℕ) : ℝ) := by
    have heq : (c : ℝ) * (2 * (n : ℝ) / 2 - 2 * (r : ℝ)) / (n : ℝ) = (2 * k : ℝ) := by
      calc
        (c : ℝ) * (2 * (n : ℝ) / 2 - 2 * (r : ℝ)) / (n : ℝ)
            = 2 * ((c : ℝ) * ((n : ℝ) / 2 - (r : ℝ)) / (n : ℝ)) := by ring
        _ = 2 * ((c : ℝ) * halfSubLogBound n / (n : ℝ)) := by rw [hf_eq]
        _ = 2 * (k : ℝ) := by rw [hdiv]
        _ = (2 * k : ℝ) := rfl
    have hid : (c : ℝ) * (2 * (n : ℝ) / 2 - 2 * (r : ℝ)) / (n : ℝ) =
        (c : ℝ) - (c : ℝ) * (2 * (r : ℝ)) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hid] at heq
    have hsub : ((c - 2 * k : ℕ) : ℝ) = (c : ℝ) - 2 * (k : ℝ) := by
      rw [Nat.cast_sub (le_of_lt h2k_lt_c)]
      push_cast
      rfl
    rw [hlog, hsub]
    linarith
  refine ⟨⟨c - 2 * k, by omega, hrel⟩, ?_⟩
  have hge1 : (1 : ℝ) ≤ (c : ℝ) * (2 * Real.logb 2 (n : ℝ)) / (n : ℝ) := by
    rw [hrel]
    exact_mod_cast (by omega : 1 ≤ c - 2 * k)
  have hlog_pos : 0 < 2 * Real.logb 2 (n : ℝ) := by
    rw [hlog]
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    linarith
  have h1 := (le_div_iff₀ hn_pos).mp hge1
  rw [one_mul] at h1
  exact (div_le_iff₀ hlog_pos).mpr h1

/-- **Remark 1 concrete separation at $n = 128$** (`3.tex`, lines 237–239; `2.tex`, line 148):
for $n = 128$ and $f(n) = n / 2 - \log_2 n$ ($f(128) = 57$), any positive integer $c$ satisfying
$c f(128) / 128 \in \mathbb{N}$ must satisfy $128 \le c$ (leaving zero payload rows), whereas
our framework requires only `redundancyRows 128 halfSubLogBound = 39 < 128` rows and fits
all divide-and-conquer redundancy bits into `slotCapacity`. -/
theorem remark1_half_sub_log_n128_comparison :
    halfSubLogBound 128 = 57 ∧
    redundancyRows 128 halfSubLogBound = 39 ∧
    payloadRows 128 halfSubLogBound = 89 ∧
    dcRedundancyBits 89 128 ≤ slotCapacity 128 halfSubLogBound ∧
    (∀ c k : ℕ, 0 < c →
      (c : ℝ) * halfSubLogBound 128 / (128 : ℝ) = (k : ℝ) → 128 ≤ c) := by
  have hlog : Real.logb 2 ((128 : ℕ) : ℝ) = 7 := by
    have h128 : ((128 : ℕ) : ℝ) = (2 : ℝ) ^ (7 : ℕ) := by norm_num
    rw [h128, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have hf : halfSubLogBound 128 = 57 := by
    rw [halfSubLogBound_def, hlog]
    norm_num
  have hc : redundancyRows 128 halfSubLogBound = 39 := by
    rw [redundancyRows_def, hf, hlog]
    have hc1 : Nat.ceil (((128 : ℕ) : ℝ) / 57) = 3 := by
      refine Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨?_, ?_⟩ <;> norm_num
    have hc2 : Nat.ceil ((7 : ℝ) + 6) = 13 := by
      refine Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨?_, ?_⟩ <;> norm_num
    rw [hc1, hc2]
  have hm : payloadRows 128 halfSubLogBound = 89 := by
    rw [payloadRows_def, hc]
  have hslot : dcRedundancyBits 89 128 ≤ slotCapacity 128 halfSubLogBound := by
    have h := dcRedundancyBits_le_slotCapacity (n := 128) (f := halfSubLogBound)
      (by rw [hf]; norm_num) (by rw [hc]; decide)
    simpa [hm] using h
  refine ⟨hf, hc, hm, hslot, fun c k hc_pos hdiv ↦ ?_⟩
  rw [hf] at hdiv
  have hnat : 57 * c = 128 * k := by
    have hR : ((57 * c : ℕ) : ℝ) = ((128 * k : ℕ) : ℝ) := by
      push_cast
      have h1 := (div_eq_iff (by norm_num : (128 : ℝ) ≠ 0)).mp hdiv
      linarith
    exact Nat.cast_injective hR
  have hdvd : 128 ∣ 57 * c := ⟨k, hnat⟩
  have hcop : Nat.Coprime 128 57 := by decide
  have hc_dvd : 128 ∣ c := hcop.dvd_of_dvd_mul_left hdvd
  exact Nat.le_of_dvd hc_pos hc_dvd

end Remark1AndComparison

section ConcreteTheorem1Example

/-- Explicit polarity-code redundancy length $r(n) = 2 \lceil \log_2 n \rceil + 2$ for
the non-vacuous $f(n) = n / 2 - \log_2 n$ instantiation of Theorem 1. -/
noncomputable def polarityRedundancy (n : ℕ) : ℕ :=
  2 * Nat.ceil (Real.logb 2 (n : ℝ)) + 2

/-- Message length $k(n) = n - r(n)$ (set to $0$ for $n < 16$) of the concrete 1D
polarity-bit code for $f(n) = n / 2 - \log_2 n$. -/
noncomputable def polarityPayloadLen (n : ℕ) : ℕ :=
  if 16 ≤ n then n - polarityRedundancy n else 0

private theorem polarityRedundancy_le {n : ℕ} (hn : 16 ≤ n) :
    polarityRedundancy n + 2 ≤ n := by
  have hlog : Real.logb 2 (n : ℝ) ≤ (n : ℝ) / 4 := logb_two_le_quarter hn
  have hceil : (Nat.ceil (Real.logb 2 (n : ℝ)) : ℝ) < Real.logb 2 (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by linarith [four_le_logb_two hn])
  have hr_lt : (polarityRedundancy n : ℝ) + 2 < (n : ℝ) / 2 + 6 := by
    rw [polarityRedundancy]
    push_cast
    linarith
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlt : ((polarityRedundancy n + 2 : ℕ) : ℝ) < (n : ℝ) := by
    push_cast
    linarith
  have hn_lt : polarityRedundancy n + 2 < n := Nat.cast_lt.mp hlt
  omega

private theorem polarityPayloadLen_add_eq {n : ℕ} (hn : 16 ≤ n) :
    polarityPayloadLen n + polarityRedundancy n = n := by
  have hle := polarityRedundancy_le hn
  simp [polarityPayloadLen, hn]
  omega

/-- Concrete 1D polarity-bit encoder (`1.tex`, line 10) for $f(n) = n / 2 - \log_2 n$
and $n \ge 16$: appends polarity bit `0` and $(r(n) - 1)$ zeros if $\mathrm{wt}(\mathbf{x})
\le k(n) / 2$, or complements $\mathbf{x}$ and appends polarity bit `1` and $(r(n) - 1)$ zeros
otherwise. -/
noncomputable def polarityEncoder1D (n : ℕ) :
    (Fin (polarityPayloadLen n) → ZMod 2) → (Fin n → ZMod 2) :=
  if hn : 16 ≤ n then
    fun x ↦
      let k := polarityPayloadLen n
      let r := polarityRedundancy n
      let p : ZMod 2 := if hammingNorm x ≤ k / 2 then 0 else 1
      let body : Fin k → ZMod 2 := if hammingNorm x ≤ k / 2 then x else bitComplement x
      let tail : Fin r → ZMod 2 := fun j ↦ if j.val = 0 then p else 0
      fun i ↦ seqConcat body tail (Fin.cast (polarityPayloadLen_add_eq hn).symm i)
  else
    fun _ ↦ 0

/-- Deterministic 1D decoder inverting `polarityEncoder1D` for all $n \ge 16$ by inspecting the
polarity bit at coordinate $k(n)$. -/
noncomputable def polarityDecoder1D (n : ℕ) :
    (Fin n → ZMod 2) → (Fin (polarityPayloadLen n) → ZMod 2) :=
  if hn : 16 ≤ n then
    fun y ↦
      let k := polarityPayloadLen n
      let r := polarityRedundancy n
      have hr_pos : 0 < r := by dsimp [r, polarityRedundancy]; omega
      let y' : Fin (k + r) → ZMod 2 := fun idx ↦ y (Fin.cast (polarityPayloadLen_add_eq hn) idx)
      let body : Fin k → ZMod 2 := fun i ↦ y' (Fin.castAdd r i)
      let p : ZMod 2 := y' (Fin.natAdd k ⟨0, hr_pos⟩)
      if p = 0 then body else bitComplement body
  else
    fun _ ↦ 0

private theorem polarityEncoder1D_isBoundedWeight {n : ℕ} (hn : 16 ≤ n) :
    IsBoundedWeightEncoder1D n (polarityPayloadLen n) halfSubLogBound (polarityEncoder1D n) := by
  rw [isBoundedWeightEncoder1D_iff]
  refine ⟨fun x ↦ ?_, polarityDecoder1D n, fun x ↦ ?_⟩
  · rw [isBoundedWeightSeq_iff, polarityEncoder1D, dite_eq_left_of_eq_true (eq_true hn)]
    dsimp only
    let p : ZMod 2 := if hammingNorm x ≤ polarityPayloadLen n / 2 then 0 else 1
    let body : Fin (polarityPayloadLen n) → ZMod 2 :=
      if hammingNorm x ≤ polarityPayloadLen n / 2 then x else bitComplement x
    let tail : Fin (polarityRedundancy n) → ZMod 2 := fun j ↦ if j.val = 0 then p else 0
    have hcomp :
        (fun i ↦ seqConcat body tail (Fin.cast (polarityPayloadLen_add_eq hn).symm i)) =
          seqConcat body tail ∘ finCongr (polarityPayloadLen_add_eq hn).symm := rfl
    have hwt_eq :
        hammingNorm (fun i ↦
          seqConcat body tail (Fin.cast (polarityPayloadLen_add_eq hn).symm i)) =
          hammingNorm body + hammingNorm tail := by
      rw [hcomp, Equiv.hammingNorm_comp (finCongr (polarityPayloadLen_add_eq hn).symm)
        (seqConcat body tail), hammingNorm_seqConcat]
    change (hammingNorm (fun i ↦
      seqConcat body tail (Fin.cast (polarityPayloadLen_add_eq hn).symm i)) : ℝ) ≤
        halfSubLogBound n
    rw [hwt_eq]
    have hwt_le_nat : 2 * (hammingNorm body + hammingNorm tail) ≤ polarityPayloadLen n + 1 := by
      have hx_le : hammingNorm x ≤ polarityPayloadLen n := by
        simpa [hammingNorm] using Finset.card_filter_le
          (Finset.univ : Finset (Fin (polarityPayloadLen n))) (fun i ↦ x i ≠ 0)
      by_cases hle : hammingNorm x ≤ polarityPayloadLen n / 2
      · have hbody : body = x := by simp [body, hle]
        have hp : p = 0 := by simp [p, hle]
        have htail0 : tail = 0 := by ext j; simp [tail, hp]
        rw [hbody, htail0, hammingNorm_zero, Nat.add_zero]
        omega
      · have hbody : body = bitComplement x := by simp [body, hle]
        have hp : p = 1 := by simp [p, hle]
        have hr_pos : 0 < polarityRedundancy n := by dsimp [polarityRedundancy]; omega
        have htail_le : hammingNorm tail ≤ 1 := by
          have hsub :
              Finset.univ.filter (fun j : Fin (polarityRedundancy n) ↦ tail j ≠ 0) ⊆
                {⟨0, hr_pos⟩} := by
            intro j hj
            rw [Finset.mem_filter] at hj
            rw [Finset.mem_singleton]
            have hj0 : j.val = 0 := by
              by_contra hne
              exact hj.2 (by simp [tail, hne])
            exact Fin.ext hj0
          have hcard := Finset.card_le_card hsub
          simpa [hammingNorm] using hcard
        rw [hbody, hammingNorm_bitComplement]
        omega
    have hwt_real : ((hammingNorm body + hammingNorm tail : ℕ) : ℝ) ≤
        ((polarityPayloadLen n : ℝ) + 1) / 2 := by
      have h1 : ((2 * (hammingNorm body + hammingNorm tail) : ℕ) : ℝ) ≤
          ((polarityPayloadLen n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr hwt_le_nat
      push_cast at h1 ⊢
      linarith
    have hk_eq : (polarityPayloadLen n : ℝ) = (n : ℝ) - (polarityRedundancy n : ℝ) := by
      have hkr := polarityPayloadLen_add_eq hn
      have hkrR : (polarityPayloadLen n : ℝ) + (polarityRedundancy n : ℝ) = (n : ℝ) := by
        exact_mod_cast hkr
      linarith
    have hceil_ge : Real.logb 2 (n : ℝ) ≤ (Nat.ceil (Real.logb 2 (n : ℝ)) : ℝ) := Nat.le_ceil _
    have hr_ge : 2 * Real.logb 2 (n : ℝ) + 2 ≤ (polarityRedundancy n : ℝ) := by
      rw [polarityRedundancy]
      push_cast
      linarith
    rw [halfSubLogBound_def]
    linarith
  · rw [polarityEncoder1D, polarityDecoder1D, dite_eq_left_of_eq_true (eq_true hn),
      dite_eq_left_of_eq_true (eq_true hn)]
    dsimp only
    have hr_pos : 0 < polarityRedundancy n := by dsimp [polarityRedundancy]; omega
    let p : ZMod 2 := if hammingNorm x ≤ polarityPayloadLen n / 2 then 0 else 1
    let body : Fin (polarityPayloadLen n) → ZMod 2 :=
      if hammingNorm x ≤ polarityPayloadLen n / 2 then x else bitComplement x
    let tail : Fin (polarityRedundancy n) → ZMod 2 := fun j ↦ if j.val = 0 then p else 0
    have hbody_eq : (fun i : Fin (polarityPayloadLen n) ↦ seqConcat body tail
        (Fin.cast (polarityPayloadLen_add_eq hn).symm
          (Fin.cast (polarityPayloadLen_add_eq hn) (Fin.castAdd (polarityRedundancy n) i)))) =
        body := by
      ext i
      have hcast : Fin.cast (polarityPayloadLen_add_eq hn).symm
          (Fin.cast (polarityPayloadLen_add_eq hn) (Fin.castAdd (polarityRedundancy n) i)) =
          Fin.castAdd (polarityRedundancy n) i := by
        rw [Fin.cast_cast, Fin.cast_refl]; rfl
      rw [hcast, seqConcat_castAdd]
    have hp_eq : seqConcat body tail (Fin.cast (polarityPayloadLen_add_eq hn).symm
        (Fin.cast (polarityPayloadLen_add_eq hn)
          (Fin.natAdd (polarityPayloadLen n) ⟨0, hr_pos⟩))) = p := by
      have hcast : Fin.cast (polarityPayloadLen_add_eq hn).symm
          (Fin.cast (polarityPayloadLen_add_eq hn)
            (Fin.natAdd (polarityPayloadLen n) ⟨0, hr_pos⟩)) =
          Fin.natAdd (polarityPayloadLen n) ⟨0, hr_pos⟩ := by
        rw [Fin.cast_cast, Fin.cast_refl]; rfl
      rw [hcast, seqConcat_natAdd]
      simp [tail]
    change (if seqConcat body tail (Fin.cast (polarityPayloadLen_add_eq hn).symm
        (Fin.cast (polarityPayloadLen_add_eq hn)
          (Fin.natAdd (polarityPayloadLen n) ⟨0, hr_pos⟩))) = 0 then
        fun i ↦ seqConcat body tail (Fin.cast (polarityPayloadLen_add_eq hn).symm
          (Fin.cast (polarityPayloadLen_add_eq hn) (Fin.castAdd (polarityRedundancy n) i)))
      else
        bitComplement (fun i ↦ seqConcat body tail (Fin.cast (polarityPayloadLen_add_eq hn).symm
          (Fin.cast (polarityPayloadLen_add_eq hn)
            (Fin.castAdd (polarityRedundancy n) i))))) = x
    rw [hbody_eq, hp_eq]
    by_cases hle : hammingNorm x ≤ polarityPayloadLen n / 2
    · have hp0 : p = 0 := by simp [p, hle]
      have hbody0 : body = x := by simp [body, hle]
      simp [hp0, hbody0]
    · have hp1 : p = 1 := by simp [p, hle]
      have hp_ne : p ≠ 0 := by rw [hp1]; decide
      have hbody1 : body = bitComplement x := by simp [body, hle]
      simp [hp_ne, hbody1, bitComplement_bitComplement]

private theorem tendsto_polarityPayloadLen_div_atTop :
    Tendsto (fun n : ℕ ↦ (polarityPayloadLen n : ℝ) / (n : ℝ)) atTop (nhds 1) := by
  have hlog : Tendsto (fun n : ℕ ↦ 2 * (Real.logb 2 (n : ℝ) / (n : ℝ)) + 4 * ((1 : ℝ) / (n : ℝ)))
      atTop (nhds (2 * 0 + 4 * 0)) :=
    (tendsto_const_nhds.mul tendsto_logb_div_nat).add
      (tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat)
  simp only [mul_zero, add_zero] at hlog
  have hred_ub : Tendsto (fun n : ℕ ↦ (2 * Real.logb 2 (n : ℝ) + 4) / (n : ℝ)) atTop (nhds 0) :=
    hlog.congr fun n ↦ by ring
  have hred_div : Tendsto (fun n : ℕ ↦ (polarityRedundancy n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        0 ≤ (polarityRedundancy n : ℝ) / (n : ℝ) ∧
        (polarityRedundancy n : ℝ) / (n : ℝ) ≤ (2 * Real.logb 2 (n : ℝ) + 4) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 16] with n hn
      refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
      have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hceil_lt : (Nat.ceil (Real.logb 2 (n : ℝ)) : ℝ) < Real.logb 2 (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by linarith [four_le_logb_two hn])
      have hr_le : (polarityRedundancy n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) + 4 := by
        rw [polarityRedundancy]
        push_cast
        linarith
      exact div_le_div_of_nonneg_right hr_le (le_of_lt hn_posR)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hred_ub
      (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
  have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hred_div
  simp only [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 16] with n hn
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkr : (polarityPayloadLen n : ℝ) + (polarityRedundancy n : ℝ) = (n : ℝ) := by
    exact_mod_cast polarityPayloadLen_add_eq hn
  field_simp [hn_posR.ne']
  linarith

/-- **Non-vacuous concrete instantiation of Theorem 1** on $f(n) = n / 2 - \log_2 n$ using the
concrete 1D polarity-bit encoder `polarityEncoder1D`:
1. $f(n) > 0$ eventually and $f = \omega(\log_2 n)$ (`IsLittleOmegaSeq`);
2. $\mathbf{c}_f = 1$ and $\mathbf{cap}_f = 1$;
3. The 2D code family $\mathcal{C}_n = \mathrm{image}(\mathrm{encode2D}_n)$ satisfies
   `IsCapacityApproaching2D halfSubLogBound C` with rate $\to 1$. -/
theorem theorem1_concrete_half_sub_log_example :
    (∀ᶠ n in atTop, 0 < halfSubLogBound n) ∧
    IsLittleOmegaSeq halfSubLogBound (fun n ↦ Real.logb 2 (n : ℝ)) ∧
    capacity1D halfSubLogBound = 1 ∧
    capacity2D halfSubLogBound = 1 ∧
    (∃ C : ∀ n : ℕ, Finset (Matrix (Fin n) (Fin n) (ZMod 2)),
      (∀ᶠ n in atTop, ∃ (hf_pos_n : 0 < halfSubLogBound n)
          (hc_n : redundancyRows n halfSubLogBound < n)
          (henc_n : IsBoundedWeightEncoder1D n (polarityPayloadLen n)
            halfSubLogBound (polarityEncoder1D n)),
        IsBoundedWeightEncoder2D n (payloadRows n halfSubLogBound * polarityPayloadLen n)
          halfSubLogBound
          (encode2D hf_pos_n hc_n (polarityEncoder1D n)
            ((isBoundedWeightEncoder1D_iff n (polarityPayloadLen n)
              halfSubLogBound (polarityEncoder1D n)).mp henc_n).1) ∧
        C n = Finset.univ.image (encode2D hf_pos_n hc_n (polarityEncoder1D n)
          ((isBoundedWeightEncoder1D_iff n (polarityPayloadLen n)
            halfSubLogBound (polarityEncoder1D n)).mp henc_n).1)) ∧
      IsCapacityApproaching2D halfSubLogBound C) := by
  have hf_pos : ∀ᶠ n in atTop, 0 < halfSubLogBound n :=
    eventually_ge_atTop 16 |>.mono fun _ hn ↦ halfSubLogBound_pos hn
  have hf_omega : IsLittleOmegaSeq halfSubLogBound (fun n ↦ Real.logb 2 (n : ℝ)) := by
    rw [isLittleOmegaSeq_def]
    have h4 : Tendsto (fun n : ℕ ↦ 4 * (Real.logb 2 (n : ℝ) / (n : ℝ))) atTop (nhds (4 * 0)) :=
      tendsto_const_nhds.mul tendsto_logb_div_nat
    simp only [mul_zero] at h4
    have hev : ∀ᶠ n : ℕ in atTop,
        0 ≤ Real.logb 2 (n : ℝ) / halfSubLogBound n ∧
        Real.logb 2 (n : ℝ) / halfSubLogBound n ≤ 4 * (Real.logb 2 (n : ℝ) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 16] with n hn
      have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) := by linarith [four_le_logb_two hn]
      have hf_ge : (n : ℝ) / 4 ≤ halfSubLogBound n := halfSubLogBound_ge_quarter hn
      have hf_pos_n : 0 < halfSubLogBound n := halfSubLogBound_pos hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      refine ⟨div_nonneg hlog_nn (le_of_lt hf_pos_n), ?_⟩
      have h1 : Real.logb 2 (n : ℝ) / halfSubLogBound n ≤ Real.logb 2 (n : ℝ) / ((n : ℝ) / 4) :=
        div_le_div_of_nonneg_left hlog_nn (by positivity) hf_ge
      have h2 : Real.logb 2 (n : ℝ) / ((n : ℝ) / 4) = 4 * (Real.logb 2 (n : ℝ) / (n : ℝ)) := by
        field_simp [hn_pos.ne']
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
      (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
  have henc1D : ∀ᶠ n in atTop,
      IsBoundedWeightEncoder1D n (polarityPayloadLen n) halfSubLogBound (polarityEncoder1D n) :=
    eventually_ge_atTop 16 |>.mono fun _ hn ↦ polarityEncoder1D_isBoundedWeight hn
  have h1D_lim1 : Tendsto
      (fun n ↦ Real.logb 2 ((boundedWeightSeqSet n halfSubLogBound).card : ℝ) / (n : ℝ))
      atTop (nhds 1) := by
    have hev : ∀ᶠ n : ℕ in atTop,
        (polarityPayloadLen n : ℝ) / (n : ℝ) ≤
          Real.logb 2 ((boundedWeightSeqSet n halfSubLogBound).card : ℝ) / (n : ℝ) ∧
        Real.logb 2 ((boundedWeightSeqSet n halfSubLogBound).card : ℝ) / (n : ℝ) ≤ 1 := by
      filter_upwards [eventually_ge_atTop 16] with n hn
      have henc := polarityEncoder1D_isBoundedWeight hn
      obtain ⟨hbd, dec, hinv⟩ :=
        (isBoundedWeightEncoder1D_iff n (polarityPayloadLen n)
          halfSubLogBound (polarityEncoder1D n)).mp henc
      have hinj : Function.Injective (polarityEncoder1D n) := hinv.injective
      have himg_sub : Finset.univ.image (polarityEncoder1D n) ⊆
          boundedWeightSeqSet n halfSubLogBound := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨x, _, rfl⟩
        exact mem_boundedWeightSeqSet.mpr (hbd x)
      have hcard_lb : 2 ^ polarityPayloadLen n ≤ (boundedWeightSeqSet n halfSubLogBound).card := by
        have h1 : (Finset.univ.image (polarityEncoder1D n)).card = 2 ^ polarityPayloadLen n := by
          rw [Finset.card_image_of_injOn (fun a _ b _ h ↦ hinj h)]
          simp
        rw [← h1]
        exact Finset.card_le_card himg_sub
      have hcard_ub : (boundedWeightSeqSet n halfSubLogBound).card ≤ 2 ^ n := by
        have hsub : boundedWeightSeqSet n halfSubLogBound ⊆
            (Finset.univ : Finset (Fin n → ZMod 2)) := Finset.subset_univ _
        have h1 := Finset.card_le_card hsub
        simpa using h1
      have hpos_pow : (0 : ℝ) < ((2 ^ polarityPayloadLen n : ℕ) : ℝ) := by positivity
      have hcard_lbR : ((2 ^ polarityPayloadLen n : ℕ) : ℝ) ≤
          ((boundedWeightSeqSet n halfSubLogBound).card : ℝ) := by exact_mod_cast hcard_lb
      have hcard_ubR : ((boundedWeightSeqSet n halfSubLogBound).card : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
        exact_mod_cast hcard_ub
      have hlog_lb : (polarityPayloadLen n : ℝ) ≤
          Real.logb 2 ((boundedWeightSeqSet n halfSubLogBound).card : ℝ) := by
        have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_pow hcard_lbR
        push_cast at h
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
      have hpos_B : (0 : ℝ) < ((boundedWeightSeqSet n halfSubLogBound).card : ℝ) :=
        lt_of_lt_of_le hpos_pow hcard_lbR
      have hlog_ub : Real.logb 2 ((boundedWeightSeqSet n halfSubLogBound).card : ℝ) ≤ (n : ℝ) := by
        have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos_B hcard_ubR
        push_cast at h
        rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h
      have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      refine ⟨div_le_div_of_nonneg_right hlog_lb (le_of_lt hn_posR), ?_⟩
      exact (div_le_one hn_posR).mpr hlog_ub
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_polarityPayloadLen_div_atTop tendsto_const_nhds
      (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
  have hcap1 : capacity1D halfSubLogBound = 1 := by
    rw [capacity1D_def]
    exact h1D_lim1.limUnder_eq
  have hcap1D_lim : Tendsto
      (fun n ↦ Real.logb 2 ((boundedWeightSeqSet n halfSubLogBound).card : ℝ) / (n : ℝ))
      atTop (nhds (capacity1D halfSubLogBound)) := by
    rw [hcap1]
    exact h1D_lim1
  have h1D_approaching : Tendsto
      (fun n ↦ (polarityPayloadLen n : ℝ) / (n : ℝ))
      atTop (nhds (capacity1D halfSubLogBound)) := by
    rw [hcap1]
    exact tendsto_polarityPayloadLen_div_atTop
  obtain ⟨C, hcode_ev, _, hcap2D_eq, hCA⟩ :=
    capacity2D_eq_capacity1D_and_capacityApproaching polarityEncoder1D hf_pos hf_omega henc1D
      hcap1D_lim h1D_approaching
  refine ⟨hf_pos, hf_omega, hcap1, ?_, C, hcode_ev, hCA⟩
  rw [hcap2D_eq, hcap1]

end ConcreteTheorem1Example

section ErrataCounterexamples

/-- First block's row $0$ under the paper's literal column-wise interleaving formula
(`3.tex`, lines 192–197), which wraps across all $1 \le i \le n$
columns and places bit $x_{(\log n + 6)(j) + 1}$ in row $0$ whenever $j \bmod s = 0$ (where
$s = \lceil n / f(n) \rceil$). -/
noncomputable def paperRedundancyArrayRow0 (n : ℕ) (f : ℕ → ℝ) (bits : Fin n → ZMod 2) :
    Fin n → ZMod 2 :=
  fun j ↦ if j.val % slotPeriod n f = 0 then bits j else 0

/-- **Erratum counterexample ($n = 23, f(23) = 11.5$)**: under `3.tex` lines 192–200,
$s = \lceil 23 / 11.5 \rceil = 2$, and row $0$ of $C$ contains $\lceil 23 / 2 \rceil = 12$
active slots across columns $j \in \{0, 2, \dots, 22\}$. Setting those bits to `1` yields row
weight $12 > 11.5$, violating $f$-boundedness. -/
theorem errata_paper_row_weight_n23 :
    let f : ℕ → ℝ := fun _ ↦ (23 : ℝ) / 2
    slotPeriod 23 f = 2 ∧
    hammingNorm (paperRedundancyArrayRow0 23 f (fun _ ↦ 1)) = 12 ∧
    ¬ IsBoundedWeightSeq f (paperRedundancyArrayRow0 23 f (fun _ ↦ 1)) := by
  intro f
  have hs : slotPeriod 23 f = 2 := by
    rw [slotPeriod_def]
    have hdiv : (((23 : ℕ) : ℝ) / f 23) = 2 := by dsimp [f]; norm_num
    rw [hdiv]
    norm_num
  have hwt : hammingNorm (paperRedundancyArrayRow0 23 f (fun _ ↦ 1)) = 12 := by
    simp only [paperRedundancyArrayRow0, hs, hammingNorm]
    decide
  refine ⟨hs, hwt, ?_⟩
  rw [isBoundedWeightSeq_iff, hwt]
  dsimp [f]
  norm_num

/-- **Erratum counterexample with $\log_2 n \in \mathbb{Z}$ ($n = 64, f(64) = 21.5$)**: even under
the paper's simplifying hypothesis $\log_2 n \in \mathbb{Z}$ ($\log_2 64 = 6$), we have
$s = \lceil 64 / 21.5 \rceil = 3$, $c = 36 < 64$, and row $0$ under `3.tex` lines 192–200
contains $\lceil 64 / 3 \rceil = 22$ active slots (columns $0, 3, \dots, 63$). Setting those bits
to `1` gives row weight $22 > 21.5$, violating $f$-boundedness. By contrast,
`encodeRedundancyArray` restricts slots to the first $s \lfloor n / s \rfloor = 63$ columns,
preserving `IsBoundedWeightSeq f` for all bit vectors while still accommodating
`dcRedundancyBits 28 64 ≤ slotCapacity 64 f`. -/
theorem errata_paper_row_weight_n64 :
    let f : ℕ → ℝ := fun _ ↦ (43 : ℝ) / 2
    Real.logb 2 (64 : ℝ) = 6 ∧
    slotPeriod 64 f = 3 ∧
    redundancyRows 64 f = 36 ∧
    payloadRows 64 f = 28 ∧
    hammingNorm (paperRedundancyArrayRow0 64 f (fun _ ↦ 1)) = 22 ∧
    ¬ IsBoundedWeightSeq f (paperRedundancyArrayRow0 64 f (fun _ ↦ 1)) ∧
    (∃ hlen : dcRedundancyBits 28 64 ≤ slotCapacity 64 f,
      ∀ (bits : Fin (dcRedundancyBits 28 64) → ZMod 2) (i : Fin (redundancyRows 64 f)),
        IsBoundedWeightSeq f
          (encodeRedundancyArray 64 f (dcRedundancyBits 28 64) hlen bits i)) := by
  intro f
  have hlog : Real.logb 2 ((64 : ℕ) : ℝ) = 6 := by
    have h64 : ((64 : ℕ) : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [h64, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have hs : slotPeriod 64 f = 3 := by
    rw [slotPeriod_def]
    refine Nat.ceil_eq_iff (by norm_num) |>.mpr ⟨?_, ?_⟩ <;> dsimp [f] <;> norm_num
  have hc : redundancyRows 64 f = 36 := by
    rw [redundancyRows_eq_period_mul_height, hs, slotBlockHeight_def, hlog]
    have h12 : Nat.ceil ((6 : ℝ) + 6) = 12 := by norm_num
    rw [h12]
  have hm : payloadRows 64 f = 28 := by
    rw [payloadRows_def, hc]
  have hwt : hammingNorm (paperRedundancyArrayRow0 64 f (fun _ ↦ 1)) = 22 := by
    simp only [paperRedundancyArrayRow0, hs, hammingNorm]
    decide
  have hnot : ¬ IsBoundedWeightSeq f (paperRedundancyArrayRow0 64 f (fun _ ↦ 1)) := by
    rw [isBoundedWeightSeq_iff, hwt]
    dsimp [f]
    norm_num
  have hlen : dcRedundancyBits 28 64 ≤ slotCapacity 64 f := by
    have h := dcRedundancyBits_le_slotCapacity (n := 64) (f := f) (by dsimp [f]; norm_num)
      (by rw [hc]; decide)
    simpa [hm] using h
  refine ⟨hlog, hs, hc, hm, hwt, hnot, hlen, fun bits i ↦ ?_⟩
  exact encodeRedundancyArray_row_weight_le (by norm_num) (by dsimp [f]; norm_num) hlen bits i

/-- **Erratum strict-inequality witness ($n = 64, f(64) = 32$)**: `3.tex` line 201 writes that
column weights of $C$ are "less than $\lfloor c f(n) / n \rfloor$", whereas equality can hold
whenever $n / f(n) \in \mathbb{N}$: for $n = 64$, $f(64) = 32$, we have $c = 24$,
$\lfloor c f(n) / n \rfloor = 12$, and column $0$ of `encodeRedundancyArray` on all-`1` bits has
Hamming weight literally equal to $12$. -/
theorem errata_paper_col_weight_equality_n64 :
    let f : ℕ → ℝ := fun _ ↦ 32
    redundancyRows 64 f = 24 ∧
    Int.toNat (Int.floor ((redundancyRows 64 f : ℝ) * f 64 / (64 : ℝ))) = 12 ∧
    ∃ hlen : dcRedundancyBits 40 64 ≤ slotCapacity 64 f,
      hammingNorm (fun i ↦
        encodeRedundancyArray 64 f (dcRedundancyBits 40 64) hlen (fun _ ↦ 1) i 0) = 12 := by
  intro f
  have hlog : Real.logb 2 ((64 : ℕ) : ℝ) = 6 := by
    have h64 : ((64 : ℕ) : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [h64, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    norm_num
  have hs : slotPeriod 64 f = 2 := by
    rw [slotPeriod_def]
    have h2 : ((64 : ℕ) : ℝ) / f 64 = 2 := by dsimp [f]; norm_num
    rw [h2]
    norm_num
  have hL : slotBlockHeight 64 = 12 := by
    rw [slotBlockHeight_def, hlog]
    norm_num
  have hc : redundancyRows 64 f = 24 := by
    rw [redundancyRows_eq_period_mul_height, hs, hL]
  have hm : payloadRows 64 f = 40 := by
    rw [payloadRows_def, hc]
  have hfloor : Int.toNat (Int.floor ((redundancyRows 64 f : ℝ) * f 64 / (64 : ℝ))) = 12 := by
    rw [hc]
    have hval : (((24 : ℕ) : ℝ) * f 64 / (64 : ℝ)) = 12 := by dsimp [f]; norm_num
    rw [hval]
    norm_num
  have hlen : dcRedundancyBits 40 64 ≤ slotCapacity 64 f := by
    have h := dcRedundancyBits_le_slotCapacity (n := 64) (f := f) (by dsimp [f]; norm_num)
      (by rw [hc]; decide)
    simpa [hm] using h
  refine ⟨hc, hfloor, hlen, ?_⟩
  have hsub_le : hammingNorm (fun i ↦
      encodeRedundancyArray 64 f (dcRedundancyBits 40 64) hlen (fun _ ↦ 1) i 0) ≤ 12 := by
    simpa [hfloor] using
      encodeRedundancyArray_col_weight_le (n := 64) (f := f) (by norm_num)
        (by dsimp [f]; norm_num) hlen (fun _ ↦ 1) 0
  have hcap_ge : 12 ≤ dcRedundancyBits 40 64 := by
    have hev := dcRedundancyBits_even 40 31
    have h64 : 2 * (31 + 1) = 64 := by norm_num
    rw [h64] at hev
    have hbw : 10 ≤ bitWidth (40 * (31 + 1) + 1) := by
      rw [bitWidth_def]
      have hclog : 10 ≤ Nat.clog 2 (40 * (31 + 1) + 1) := by decide
      omega
    omega
  have hinj : Finset.image (fun b : Fin 12 ↦ (⟨b.val, by omega⟩ : Fin (redundancyRows 64 f)))
      Finset.univ ⊆ Finset.univ.filter (fun i : Fin (redundancyRows 64 f) ↦
        encodeRedundancyArray 64 f (dcRedundancyBits 40 64) hlen (fun _ ↦ 1) i 0 ≠ 0) := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨b, _, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hb12 : b.val < 12 := b.isLt
    have hdiv0 : b.val / slotBlockHeight 64 = 0 := Nat.div_eq_of_lt (by rw [hL]; exact hb12)
    have hmodb : b.val % slotBlockHeight 64 = b.val := Nat.mod_eq_of_lt (by rw [hL]; exact hb12)
    have hlt_len : b.val < dcRedundancyBits 40 64 := lt_of_lt_of_le hb12 hcap_ge
    have hr_bound : ((b.val / slotBlockHeight 64) % slotPeriod 64 f) * slotBlockHeight 64 +
        b.val % slotBlockHeight 64 < redundancyRows 64 f := by
      rw [hdiv0, hmodb, hc]
      simp
      omega
    have hc_bound : (b.val / (slotBlockHeight 64 * slotPeriod 64 f)) * slotPeriod 64 f +
        (b.val / slotBlockHeight 64) % slotPeriod 64 f < 64 := by
      have hdiv2 : b.val / (slotBlockHeight 64 * slotPeriod 64 f) = 0 :=
        Nat.div_eq_of_lt (by rw [hL, hs]; omega)
      rw [hdiv2, hdiv0]
      simp [hs]
    have hev := encodeRedundancyArray_apply_slot (n := 64) (f := f) (by norm_num)
      (by dsimp [f]; norm_num) hlen (fun _ ↦ 1) ⟨b.val, hlt_len⟩ hr_bound hc_bound
    have hidx_r : ((b.val / slotBlockHeight 64) % slotPeriod 64 f) * slotBlockHeight 64 +
        b.val % slotBlockHeight 64 = b.val := by
      rw [hdiv0, hmodb]
      simp
    have hidx_c : (b.val / (slotBlockHeight 64 * slotPeriod 64 f)) * slotPeriod 64 f +
        (b.val / slotBlockHeight 64) % slotPeriod 64 f = 0 := by
      have hdiv2 : b.val / (slotBlockHeight 64 * slotPeriod 64 f) = 0 :=
        Nat.div_eq_of_lt (by rw [hL, hs]; omega)
      rw [hdiv2, hdiv0]
      simp [hs]
    have hfin_eq : encodeRedundancyArray 64 f (dcRedundancyBits 40 64) hlen (fun _ ↦ 1)
        ⟨b.val, by omega⟩ 0 =
        encodeRedundancyArray 64 f (dcRedundancyBits 40 64) hlen (fun _ ↦ 1)
          ⟨_, hr_bound⟩ ⟨_, hc_bound⟩ := by
      congr 1 <;> apply Fin.ext <;> simp [hidx_r, hidx_c]
    rw [hfin_eq, hev]
    decide
  have hge12 : 12 ≤ hammingNorm (fun i ↦
      encodeRedundancyArray 64 f (dcRedundancyBits 40 64) hlen (fun _ ↦ 1) i 0) := by
    have hcard := Finset.card_le_card hinj
    have himg_card : (Finset.image (fun b : Fin 12 ↦
        (⟨b.val, by omega⟩ : Fin (redundancyRows 64 f))) Finset.univ).card = 12 := by
      rw [Finset.card_image_of_injective _
        (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h))]
      simp
    rw [himg_card] at hcard
    simpa [hammingNorm] using hcard
  omega

end ErrataCounterexamples

end Papers.arxiv_2509_01240
