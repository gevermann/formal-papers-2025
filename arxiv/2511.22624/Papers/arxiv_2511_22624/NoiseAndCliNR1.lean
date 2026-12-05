module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aharon Brodutch, Gregory Baimetov, Edwin
   Tham, Nicolas Delfosse, "Recursive Clifford noise reduction", arXiv:2511.22624,
   https://arxiv.org/abs/2511.22624. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_22624.StabilizerChecks
public import PaperLib.InformationTheory.Coding.StabilizerCode.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Circuit-Level Noise Model and Single-Level CliNR Bounds (Lemma 2)

Formalization of the circuit-level noise functions `g_p(x) = 1 - (1 - p)^x`, the
implementation-dependent gate-count constants `(A_P, A_V, B_V, A_I)`, the `n`-Bell-pair
resource stabilizer state, the stochastic repeat-until-success execution model for
`CliNR_{1, r}(C)`, and Lemma 2 (`lemma:clinr1`, `main.tex:366-416`) of Brodutch, Baimetov,
Tham, and Delfosse, *Recursive Clifford noise reduction* (`arXiv:2511.22624`).

## Main definitions

- `Papers.arxiv_2511_22624.ImplementationConstants`: nonnegative integer gate-count constants
  `(A_P, A_V, B_V, A_I)` for RSP, RSV, and RSI blocks.
- `Papers.arxiv_2511_22624.gp`: the error-rate function `g_p(k) = 1 - (1 - p)^k`.
- `Papers.arxiv_2511_22624.rsvBlockSize`: single RSP+RSV iteration gate count
  `m = A_P n + r (A_V n + B_V)`.
- `Papers.arxiv_2511_22624.clinr1ErrorBound`,
  `Papers.arxiv_2511_22624.clinr1ExpectedGatesBound`,
  `Papers.arxiv_2511_22624.clinr1OverheadBound`: analytical bounds of Lemma 2.
- `Papers.arxiv_2511_22624.CliNR1Execution`: stochastic execution model of `CliNR_{1, r}(C)`
  grounded in `StabilizerCode (Fin (2 * n))` random stabilizer checks and geometric restarts.
- `Papers.arxiv_2511_22624.bellPairsStabilizerCode`: `n`-Bell-pair resource stabilizer state
  on `Fin (2 * n)` witnessing joint non-vacuity for every `n ≥ 1`.

## Main results

- `Papers.arxiv_2511_22624.tsum_geometric_attempts`: exact expected repeat-until-success
  attempt count `∑' k, (k + 1) * p_res^k * (1 - p_res) = (1 - p_res)⁻¹`.
- `Papers.arxiv_2511_22624.sum_rsv_undetected_le`: geometric RSV error bound
  `≤ 2 g_p(A_V n + B_V)`.
- `Papers.arxiv_2511_22624.lemma_clinr1_error`,
  `Papers.arxiv_2511_22624.lemma_clinr1_gateOverhead`,
  `Papers.arxiv_2511_22624.lemma_clinr1_qubits`: Lemma 2 (`lemma:clinr1`).
-/

public section

namespace Papers.arxiv_2511_22624

open InformationTheory.Coding

/-! ### 1. Implementation constants and the error function `g_p(x)` -/

/-- Implementation-dependent nonnegative integer gate-count constants `(A_P, A_V, B_V, A_I)` for
the RSP, RSV, and RSI blocks of `CliNR_1` (`main.tex` §2.2, lines 138–148). -/
@[ext]
structure ImplementationConstants where
  /-- Constant `A_P`: preparing `n` Bell pairs in RSP takes at most `A_P * n` noisy gates. -/
  aP : ℕ
  /-- Linear constant `A_V`: each stabilizer measurement in RSV takes at most `A_V * n + B_V`
  noisy gates. -/
  aV : ℕ
  /-- Additive constant `B_V` in the gate count per stabilizer measurement in RSV. -/
  bV : ℕ
  /-- Constant `A_I`: resource-state injection (RSI) takes at most `A_I * n` noisy gates. -/
  aI : ℕ

/-- The error-rate function `g_p(k) = 1 - (1 - p)^k` (`main.tex` §4.2, line 337), giving the
probability of at least one error among `k` independent operations with physical error rate `p`. -/
@[expose] def gp (p : ℝ) (k : ℕ) : ℝ := 1 - (1 - p) ^ k

theorem gp_eq_one_sub_pow (p : ℝ) (k : ℕ) : gp p k = 1 - (1 - p) ^ k := rfl

@[simp]
theorem gp_zero (p : ℝ) : gp p 0 = 0 := by simp [gp]

@[simp]
theorem gp_one (p : ℝ) : gp p 1 = p := by simp [gp]

theorem one_sub_gp (p : ℝ) (k : ℕ) : 1 - gp p k = (1 - p) ^ k := by
  simp [gp]

theorem gp_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) : 0 ≤ gp p k := by
  unfold gp
  have hpow : (1 - p) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  linarith

theorem gp_le_one {p : ℝ} (hp1 : p ≤ 1) (k : ℕ) : gp p k ≤ 1 := by
  unfold gp
  have hpow : 0 ≤ (1 - p) ^ k := pow_nonneg (by linarith) k
  linarith

theorem gp_lt_one {p : ℝ} (hp1 : p < 1) (k : ℕ) : gp p k < 1 := by
  unfold gp
  have hpow : 0 < (1 - p) ^ k := pow_pos (by linarith) k
  linarith

@[gcongr]
theorem gp_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    gp p k₁ ≤ gp p k₂ := by
  unfold gp
  have hpow : (1 - p) ^ k₂ ≤ (1 - p) ^ k₁ := pow_le_pow_of_le_one (by linarith) (by linarith) hk
  linarith

/-- Bernoulli's inequality in the form `1 - k * p ≤ (1 - p) ^ k` for `0 ≤ p ≤ 1`. -/
theorem one_sub_mul_le_one_sub_pow {p : ℝ} (hp1 : p ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * p ≤ (1 - p) ^ k := by
  have h := one_add_mul_le_pow (a := -p) (by linarith) k
  simpa [sub_eq_add_neg, mul_neg] using h

/-- Linear upper bound `g_p(k) ≤ k * p` (Bernoulli bound). -/
theorem gp_le_mul {p : ℝ} (hp1 : p ≤ 1) (k : ℕ) : gp p k ≤ (k : ℝ) * p := by
  unfold gp
  have h := one_sub_mul_le_one_sub_pow hp1 k
  linarith

/-- For `0 < p ≤ 1 / 11` and `k ≤ 2 / (3 * p) + 1`, we still have `(1 - p) ^ k ≥ 1 / 3`
(and hence `g_p(k) ≤ 2 / 3`), even when `k` exceeds `2 / (3 * p)` by up to `1` due to ceiling
rounding in Algorithm 2. -/
theorem one_third_le_one_sub_pow_of_le_two_thirds_div_add_one {p : ℝ} (hp0 : 0 < p)
    (hp11 : p ≤ 1 / 11) {k : ℕ} (hk : (k : ℝ) ≤ 2 / (3 * p) + 1) :
    (1 : ℝ) / 3 ≤ (1 - p) ^ k := by
  by_cases hkp : (k : ℝ) * p ≤ 2 / 3
  · have hb := one_sub_mul_le_one_sub_pow (by linarith : p ≤ 1) k
    linarith
  · push Not at hkp
    set a : ℕ := k / 2
    set b : ℕ := k - a
    have hab : a + b = k := Nat.add_sub_of_le (Nat.div_le_self k 2)
    have hba : a ≤ b := by omega
    have hba1 : b ≤ a + 1 := by omega
    have hkp_hi : (k : ℝ) * p ≤ 2 / 3 + p := by
      have hmul := mul_le_mul_of_nonneg_right hk (le_of_lt hp0)
      have hsimp : (2 / (3 * p) + 1) * p = 2 / 3 + p := by
        field_simp
      linarith
    have ha_le : (a : ℝ) * p ≤ 1 := by
      have : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.div_le_self k 2
      nlinarith
    have hb_le : (b : ℝ) * p ≤ 1 := by
      have : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k a
      nlinarith
    have hpa : 1 - (a : ℝ) * p ≤ (1 - p) ^ a := one_sub_mul_le_one_sub_pow (by linarith) a
    have hpb : 1 - (b : ℝ) * p ≤ (1 - p) ^ b := one_sub_mul_le_one_sub_pow (by linarith) b
    have hprod : (1 - (a : ℝ) * p) * (1 - (b : ℝ) * p) ≤ (1 - p) ^ k := by
      rw [← hab, pow_add]
      exact mul_le_mul hpa hpb (by linarith) (pow_nonneg (by linarith) a)
    have hab_r : (a : ℝ) + (b : ℝ) = (k : ℝ) := by exact_mod_cast hab
    have hdiff : (b : ℝ) - (a : ℝ) ≤ 1 := by
      have : b ≤ a + 1 := hba1
      have : (b : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hdiff0 : 0 ≤ (b : ℝ) - (a : ℝ) := by
      have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hba
      linarith
    have hsq : 4 * ((a : ℝ) * (b : ℝ)) ≥ (k : ℝ) ^ 2 - 1 := by
      have h1 : ((b : ℝ) - (a : ℝ)) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have habp2 : (a : ℝ) * (b : ℝ) * p ^ 2 ≥ ((k : ℝ) * p) ^ 2 / 4 - p ^ 2 / 4 := by
      have hp2 : 0 ≤ p ^ 2 := sq_nonneg p
      nlinarith
    have hk2 : ((k : ℝ) * p) ^ 2 ≥ 4 / 9 := by nlinarith
    nlinarith

/-- Consequence of `one_third_le_one_sub_pow_of_le_two_thirds_div_add_one`:
`g_p(k) ≤ 2 / 3` whenever `0 < p ≤ 1 / 11` and `k ≤ 2 / (3 * p) + 1`. -/
theorem gp_le_two_thirds_of_le_two_thirds_div_add_one {p : ℝ} (hp0 : 0 < p)
    (hp11 : p ≤ 1 / 11) {k : ℕ} (hk : (k : ℝ) ≤ 2 / (3 * p) + 1) :
    gp p k ≤ 2 / 3 := by
  unfold gp
  have h := one_third_le_one_sub_pow_of_le_two_thirds_div_add_one hp0 hp11 hk
  linarith

/-- Number of noisy non-input gates `m = A_P n + r (A_V n + B_V)` in a single RSP + RSV
iteration (`main.tex` §4.2, line 336). -/
@[expose] def rsvBlockSize (c : ImplementationConstants) (n r : ℕ) : ℕ :=
  c.aP * n + r * (c.aV * n + c.bV)

theorem rsvBlockSize_eq_add (c : ImplementationConstants) (n r : ℕ) :
    rsvBlockSize c n r = c.aP * n + r * (c.aV * n + c.bV) := rfl

@[simp]
theorem rsvBlockSize_zero (c : ImplementationConstants) (n : ℕ) :
    rsvBlockSize c n 0 = c.aP * n := by
  simp [rsvBlockSize]

@[gcongr]
theorem rsvBlockSize_mono (c : ImplementationConstants) (n : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    rsvBlockSize c n r₁ ≤ rsvBlockSize c n r₂ := by
  unfold rsvBlockSize
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _

theorem aP_mul_le_rsvBlockSize (c : ImplementationConstants) (n r : ℕ) :
    c.aP * n ≤ rsvBlockSize c n r :=
  Nat.le_add_right _ _

/-! ### 2. Geometric repeat-until-success expectation and RSV error sum -/

/-- Expected number of RSP + RSV executions in a repeat-until-success loop with restart
probability `pRes ∈ [0, 1)` (`main.tex`, lines 387–390):
`∑' k : ℕ, (k + 1) * pRes ^ k * (1 - pRes) = (1 - pRes)⁻¹`. -/
theorem tsum_geometric_attempts {pRes : ℝ} (h0 : 0 ≤ pRes) (h1 : pRes < 1) :
    (∑' k : ℕ, ((k : ℝ) + 1) * pRes ^ k * (1 - pRes)) = (1 - pRes)⁻¹ := by
  have hnorm : ‖pRes‖ < 1 := by
    rw [Real.norm_of_nonneg h0]
    exact h1
  have hs1 : Summable (fun k : ℕ ↦ (k : ℝ) * pRes ^ k) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have hs2 : Summable (fun k : ℕ ↦ pRes ^ k) :=
    summable_geometric_of_lt_one h0 h1
  have ht1 : (∑' k : ℕ, (k : ℝ) * pRes ^ k) = pRes / (1 - pRes) ^ 2 :=
    tsum_coe_mul_geometric_of_norm_lt_one hnorm
  have ht2 : (∑' k : ℕ, pRes ^ k) = (1 - pRes)⁻¹ :=
    tsum_geometric_of_lt_one h0 h1
  have hrew : (fun k : ℕ ↦ ((k : ℝ) + 1) * pRes ^ k * (1 - pRes)) =
      (fun k : ℕ ↦ ((k : ℝ) * pRes ^ k + pRes ^ k) * (1 - pRes)) := by
    funext k; ring
  rw [hrew, tsum_mul_right, Summable.tsum_add hs1 hs2, ht1, ht2]
  have hne : 1 - pRes ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- Geometric sum bound for undetected RSV stabilizer-measurement faults (`main.tex`,
lines 408–410): `∑_{i=0}^{r-1} q * 2 ^ (-(r - 1 - i)) ≤ 2 * q`. -/
theorem sum_rsv_undetected_le {q : ℝ} (hq : 0 ≤ q) (r : ℕ) :
    (∑ i ∈ Finset.range r, q * (2 : ℝ) ^ (-((r - 1 - i : ℕ) : ℤ))) ≤ 2 * q := by
  rw [← Finset.mul_sum]
  have hsum_le : (∑ i ∈ Finset.range r, (2 : ℝ) ^ (-((r - 1 - i : ℕ) : ℤ))) ≤ 2 := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hrew : (∑ i ∈ Finset.range (r + 1), (2 : ℝ) ^ (-((r + 1 - 1 - i : ℕ) : ℤ))) =
          (∑ j ∈ Finset.range (r + 1), ((1 : ℝ) / 2) ^ j) := by
        rw [← Finset.sum_range_reflect (fun j ↦ ((1 : ℝ) / 2) ^ j) (r + 1)]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hsub : r + 1 - 1 - i = r - i := by omega
        rw [hsub, zpow_neg, zpow_natCast, one_div, inv_pow]
      rw [hrew, geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
      have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (r + 1) := by positivity
      have heq : (((1 : ℝ) / 2) ^ (r + 1) - 1) / ((1 : ℝ) / 2 - 1) =
          2 - 2 * ((1 : ℝ) / 2) ^ (r + 1) := by ring
      linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_le hq
  linarith

/-! ### 3. Analytical single-level bounds and monotonicity -/

/-- Split-parameter single-level `CliNR_1` logical error bound appearing in `eq:clinar1_error`,
`eq:clinarT_error`, and `eq:pbl` (`main.tex`, lines 369, 423, 431), allowing distinct lower
bound `rMin` on the check count in the numerator and upper bound `mMax` on the block size in
the denominator. -/
@[expose] noncomputable def clinr1ErrorBoundSplit (c : ImplementationConstants) (n rMin mMax : ℕ)
    (p qIn : ℝ) : ℝ :=
  ((1 - (1 - p) ^ (c.aP * n) * (1 - qIn)) * (2 : ℝ) ^ (-(rMin : ℤ)) +
      2 * gp p (c.aV * n + c.bV)) /
    ((1 - p) ^ mMax * (1 - qIn)) + gp p (c.aI * n)

/-- Analytical logical error bound for `CliNR_{1, r}(C)` (`eq:clinar1_error`, `main.tex:369`). -/
@[expose] noncomputable def clinr1ErrorBound (c : ImplementationConstants) (n r : ℕ)
    (p qIn : ℝ) : ℝ :=
  clinr1ErrorBoundSplit c n r (rsvBlockSize c n r) p qIn

theorem clinr1ErrorBoundSplit_eq_add (c : ImplementationConstants) (n rMin mMax : ℕ)
    (p qIn : ℝ) :
    clinr1ErrorBoundSplit c n rMin mMax p qIn =
      ((1 - (1 - p) ^ (c.aP * n) * (1 - qIn)) * (2 : ℝ) ^ (-(rMin : ℤ)) +
          2 * gp p (c.aV * n + c.bV)) /
        ((1 - p) ^ mMax * (1 - qIn)) + gp p (c.aI * n) := rfl

theorem clinr1ErrorBound_eq_split (c : ImplementationConstants) (n r : ℕ) (p qIn : ℝ) :
    clinr1ErrorBound c n r p qIn =
      clinr1ErrorBoundSplit c n r (rsvBlockSize c n r) p qIn := rfl

/-- Split-parameter single-level expected gate count bound (`main.tex:393, 466`). -/
@[expose] noncomputable def clinr1ExpectedGatesBoundSplit (c : ImplementationConstants) (n mMax : ℕ)
    (p qIn sHat : ℝ) : ℝ :=
  ((mMax : ℝ) + sHat) / ((1 - p) ^ mMax * (1 - qIn)) + (c.aI * n : ℝ)

theorem clinr1ExpectedGatesBoundSplit_eq_add (c : ImplementationConstants) (n mMax : ℕ)
    (p qIn sHat : ℝ) :
    clinr1ExpectedGatesBoundSplit c n mMax p qIn sHat =
      ((mMax : ℝ) + sHat) / ((1 - p) ^ mMax * (1 - qIn)) + (c.aI * n : ℝ) := rfl

theorem clinr1ExpectedGatesBoundSplit_nonneg (c : ImplementationConstants) (n mMax : ℕ)
    {p qIn sHat : ℝ} (hp1 : p < 1) (hq1 : qIn < 1) (hs0 : 0 ≤ sHat) :
    0 ≤ clinr1ExpectedGatesBoundSplit c n mMax p qIn sHat := by
  unfold clinr1ExpectedGatesBoundSplit
  have hden : 0 < (1 - p) ^ mMax * (1 - qIn) := mul_pos (pow_pos (by linarith) _) (by linarith)
  have hnum : 0 ≤ (mMax : ℝ) + sHat := by linarith [Nat.cast_nonneg (α := ℝ) mMax]
  have hai : 0 ≤ (c.aI * n : ℝ) := by positivity
  linarith [div_nonneg hnum (le_of_lt hden)]

/-- Analytical expected gate count bound for `CliNR_{1, r}(C)` (`main.tex:393`). -/
@[expose] noncomputable def clinr1ExpectedGatesBound (c : ImplementationConstants) (n r : ℕ)
    (p qIn sHat : ℝ) : ℝ :=
  clinr1ExpectedGatesBoundSplit c n (rsvBlockSize c n r) p qIn sHat

theorem clinr1ExpectedGatesBound_eq_split (c : ImplementationConstants) (n r : ℕ)
    (p qIn sHat : ℝ) :
    clinr1ExpectedGatesBound c n r p qIn sHat =
      clinr1ExpectedGatesBoundSplit c n (rsvBlockSize c n r) p qIn sHat := rfl

/-- Analytical gate overhead bound for `CliNR_{1, r}(C)` (`eq:clinr1_gates`, `main.tex:375`). -/
@[expose] noncomputable def clinr1OverheadBound (c : ImplementationConstants) (n r : ℕ)
    (p qIn sHat : ℝ) : ℝ :=
  ((rsvBlockSize c n r : ℝ) + sHat) /
      (sHat * (1 - p) ^ (rsvBlockSize c n r) * (1 - qIn)) + (c.aI * n : ℝ) / sHat

theorem clinr1OverheadBound_eq_add (c : ImplementationConstants) (n r : ℕ) (p qIn sHat : ℝ) :
    clinr1OverheadBound c n r p qIn sHat =
      ((rsvBlockSize c n r : ℝ) + sHat) /
        (sHat * (1 - p) ^ (rsvBlockSize c n r) * (1 - qIn)) + (c.aI * n : ℝ) / sHat := rfl

/-- Number of qubits used by `CliNR_{1, r}(C)` on an `n`-qubit circuit (`main.tex:378`):
`n` input qubits + `2n` resource-state qubits + `1` reused ancilla qubit `= 3n + 1`. -/
def clinr1Qubits (n : ℕ) : ℕ := 3 * n + 1

theorem clinr1ErrorBoundSplit_nonneg (c : ImplementationConstants) (n rMin mMax : ℕ)
    {p qIn : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ qIn) (hq1 : qIn < 1) :
    0 ≤ clinr1ErrorBoundSplit c n rMin mMax p qIn := by
  unfold clinr1ErrorBoundSplit
  have h1 : (1 - p) ^ (c.aP * n) * (1 - qIn) ≤ 1 := by
    have ha : (1 - p) ^ (c.aP * n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hb : 1 - qIn ≤ 1 := by linarith
    have ha0 : 0 ≤ (1 - p) ^ (c.aP * n) := pow_nonneg (by linarith) _
    nlinarith
  have hnum : 0 ≤ (1 - (1 - p) ^ (c.aP * n) * (1 - qIn)) * (2 : ℝ) ^ (-(rMin : ℤ)) +
      2 * gp p (c.aV * n + c.bV) := by
    have h2 : 0 ≤ (2 : ℝ) ^ (-(rMin : ℤ)) := by positivity
    have hgp : 0 ≤ gp p (c.aV * n + c.bV) := gp_nonneg hp0 (le_of_lt hp1) _
    nlinarith
  have hden : 0 < (1 - p) ^ mMax * (1 - qIn) :=
    mul_pos (pow_pos (by linarith) _) (by linarith)
  have hgpI : 0 ≤ gp p (c.aI * n) := gp_nonneg hp0 (le_of_lt hp1) _
  linarith [div_nonneg hnum (le_of_lt hden)]

/-- Monotonicity of `clinr1ErrorBoundSplit`: increasing `qIn` (within `[0, 1)`), decreasing
`rMin`, or increasing `mMax` only increases the bound. -/
theorem clinr1ErrorBoundSplit_mono (c : ImplementationConstants) (n : ℕ)
    {r₁ r₂ m₁ m₂ : ℕ} {p q₁ q₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq1_0 : 0 ≤ q₁) (hq : q₁ ≤ q₂) (hq2_1 : q₂ < 1)
    (hr : r₂ ≤ r₁) (hm : m₁ ≤ m₂) :
    clinr1ErrorBoundSplit c n r₁ m₁ p q₁ ≤ clinr1ErrorBoundSplit c n r₂ m₂ p q₂ := by
  unfold clinr1ErrorBoundSplit
  have hnum1_nonneg : 0 ≤ 1 - (1 - p) ^ (c.aP * n) * (1 - q₁) := by
    have ha : (1 - p) ^ (c.aP * n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have ha0 : 0 ≤ (1 - p) ^ (c.aP * n) := pow_nonneg (by linarith) _
    nlinarith
  have hnum_le :
      (1 - (1 - p) ^ (c.aP * n) * (1 - q₁)) * (2 : ℝ) ^ (-(r₁ : ℤ)) +
          2 * gp p (c.aV * n + c.bV) ≤
        (1 - (1 - p) ^ (c.aP * n) * (1 - q₂)) * (2 : ℝ) ^ (-(r₂ : ℤ)) +
          2 * gp p (c.aV * n + c.bV) := by
    have hpow_le : (2 : ℝ) ^ (-(r₁ : ℤ)) ≤ (2 : ℝ) ^ (-(r₂ : ℤ)) := by
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have h2le : (2 : ℝ) ^ r₂ ≤ (2 : ℝ) ^ r₁ := pow_le_pow_right₀ (by norm_num) hr
      exact inv_anti₀ (by positivity) h2le
    have hq_le : 1 - (1 - p) ^ (c.aP * n) * (1 - q₁) ≤
        1 - (1 - p) ^ (c.aP * n) * (1 - q₂) := by
      have ha0 : 0 ≤ (1 - p) ^ (c.aP * n) := pow_nonneg (by linarith) _
      nlinarith
    have hmul := mul_le_mul hq_le hpow_le (by positivity) (by linarith)
    linarith
  have hnum2_nonneg : 0 ≤ (1 - (1 - p) ^ (c.aP * n) * (1 - q₂)) * (2 : ℝ) ^ (-(r₂ : ℤ)) +
      2 * gp p (c.aV * n + c.bV) := by
    have hgp : 0 ≤ gp p (c.aV * n + c.bV) := gp_nonneg hp0 (le_of_lt hp1) _
    have ha : (1 - p) ^ (c.aP * n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have ha0 : 0 ≤ (1 - p) ^ (c.aP * n) := pow_nonneg (by linarith) _
    have h2 : 0 ≤ (2 : ℝ) ^ (-(r₂ : ℤ)) := by positivity
    have hprod_le : (1 - p) ^ (c.aP * n) * (1 - q₂) ≤ 1 := by nlinarith
    exact add_nonneg (mul_nonneg (by linarith) h2) (by linarith)
  have hden2_pos : 0 < (1 - p) ^ m₂ * (1 - q₂) :=
    mul_pos (pow_pos (by linarith) _) (by linarith)
  have hden_le : (1 - p) ^ m₂ * (1 - q₂) ≤ (1 - p) ^ m₁ * (1 - q₁) := by
    have hpm : (1 - p) ^ m₂ ≤ (1 - p) ^ m₁ :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hm
    exact mul_le_mul hpm (by linarith) (by linarith) (pow_nonneg (by linarith) _)
  exact add_le_add (div_le_div₀ hnum2_nonneg hnum_le hden2_pos hden_le) le_rfl

/-- Monotonicity of `clinr1ExpectedGatesBoundSplit` in `mMax`, `qIn`, and `sHat`. -/
theorem clinr1ExpectedGatesBoundSplit_mono (c : ImplementationConstants) (n : ℕ)
    {m₁ m₂ : ℕ} {p q₁ q₂ s₁ s₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq : q₁ ≤ q₂) (hq2_1 : q₂ < 1)
    (hm : m₁ ≤ m₂) (hs1_0 : 0 ≤ s₁) (hs : s₁ ≤ s₂) :
    clinr1ExpectedGatesBoundSplit c n m₁ p q₁ s₁ ≤
      clinr1ExpectedGatesBoundSplit c n m₂ p q₂ s₂ := by
  unfold clinr1ExpectedGatesBoundSplit
  have hnum_le : (m₁ : ℝ) + s₁ ≤ (m₂ : ℝ) + s₂ := by
    have hm' : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm
    linarith
  have hnum2_nonneg : 0 ≤ (m₂ : ℝ) + s₂ := by
    have hm2 : (0 : ℝ) ≤ (m₂ : ℝ) := Nat.cast_nonneg m₂
    linarith
  have hden2_pos : 0 < (1 - p) ^ m₂ * (1 - q₂) :=
    mul_pos (pow_pos (by linarith) _) (by linarith)
  have hden_le : (1 - p) ^ m₂ * (1 - q₂) ≤ (1 - p) ^ m₁ * (1 - q₁) := by
    have hpm : (1 - p) ^ m₂ ≤ (1 - p) ^ m₁ :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hm
    exact mul_le_mul hpm (by linarith) (by linarith) (pow_nonneg (by linarith) _)
  exact add_le_add (div_le_div₀ hnum2_nonneg hnum_le hden2_pos hden_le) le_rfl

theorem clinr1ExpectedGatesBound_div_eq_overhead (c : ImplementationConstants) (n r : ℕ)
    (p qIn sHat : ℝ) :
    clinr1ExpectedGatesBound c n r p qIn sHat / sHat =
      clinr1OverheadBound c n r p qIn sHat := by
  unfold clinr1ExpectedGatesBound clinr1ExpectedGatesBoundSplit clinr1OverheadBound
  rw [add_div, div_div]
  ring

/-! ### 4. Stochastic `CliNR_{1, r}` execution model and Lemma 2 (`lemma:clinr1`) -/

/-- A stochastic execution of `CliNR_{1, r}(C)` on an `n`-qubit Clifford circuit `C` with input
logical error rate `qIn` and expected gate count `sHat`, under physical error rate `p` and
implementation constants `c` (`main.tex` §2.2 & Lemma 2 proof, lines 381–416).

The RSP and RSV detection bounds are expressed directly in terms of the exact random stabilizer
check commutation probability on `resourceCode : StabilizerCode (Fin (2 * n))` from Lemma 1,
and the repeat-until-success expected gate count uses the exact infinite geometric series over
attempts. -/
structure CliNR1Execution (c : ImplementationConstants) (n r : ℕ) (p qIn sHat : ℝ) where
  /-- The `2n`-qubit resource-state stabilizer code `S(φ)` prepared in RSP. -/
  resourceCode : StabilizerCode (Fin (2 * n))
  /-- Representative logical Pauli error on the `2n`-qubit resource state that does not commute
  with `resourceCode.stabilizer`. -/
  errOp : PauliOp (Fin (2 * n))
  /-- `errOp` anticommutes with at least one stabilizer in `resourceCode.stabilizer`. -/
  errOp_not_commute : ∃ s ∈ resourceCode.stabilizer, ¬ Commute errOp s
  /-- Probability `p_res` of restarting during RSP or RSV. -/
  pRes : ℝ
  /-- Probability `p_RSP` of an undetected logical error originating in RSP. -/
  pRSP : ℝ
  /-- Probability `p_RSV` of an undetected logical error originating in RSV. -/
  pRSV : ℝ
  /-- Probability `p_RSI` of a logical error originating in RSI. -/
  pRSI : ℝ
  /-- Resulting logical error rate `p_log` of `CliNR_{1, r}(C)`. -/
  pLog : ℝ
  /-- Expected total number of gates executed by `CliNR_{1, r}(C)`. -/
  expectedGates : ℝ
  /-- Restart probability is nonnegative. -/
  pRes_nonneg : 0 ≤ pRes
  /-- Restart requires an error during RSP or RSV (`main.tex:384`). -/
  pRes_le : pRes ≤ 1 - (1 - p) ^ rsvBlockSize c n r * (1 - qIn)
  /-- Logical error from RSP survives RSV iff it commutes with all `r` random stabilizers
  (`main.tex:404`). -/
  pRSP_le : pRSP ≤ (1 - (1 - p) ^ (c.aP * n) * (1 - qIn)) *
      ((Nat.card {f : Fin r → resourceCode.stabilizer //
          ∀ i : Fin r, Commute errOp (f i).1} : ℝ) /
        (Nat.card (Fin r → resourceCode.stabilizer) : ℝ))
  /-- Logical error during the `i`-th RSV measurement survives the remaining `r - 1 - i`
  random stabilizer checks (`main.tex:406-409`). -/
  pRSV_le : pRSV ≤ ∑ i ∈ Finset.range r,
      gp p (c.aV * n + c.bV) *
        ((Nat.card {f : Fin (r - 1 - i) → resourceCode.stabilizer //
            ∀ j : Fin (r - 1 - i), Commute errOp (f j).1} : ℝ) /
          (Nat.card (Fin (r - 1 - i) → resourceCode.stabilizer) : ℝ))
  /-- RSI has at most `A_I * n` noisy operations (`main.tex:413`). -/
  pRSI_le : pRSI ≤ gp p (c.aI * n)
  /-- Conditional union bound for the output logical error rate (`eq:sump1p2p3`, `main.tex:399`). -/
  pLog_le : pLog ≤ (pRSP + pRSV) / (1 - pRes) + pRSI
  /-- Expected gate count from geometric restarts plus RSI (`main.tex:387-393`). -/
  expectedGates_le : expectedGates ≤
      (∑' k : ℕ, ((k : ℝ) + 1) * pRes ^ k * (1 - pRes)) *
        ((rsvBlockSize c n r : ℝ) + sHat) + (c.aI * n : ℝ)

/-- **Lemma 2 (`lemma:clinr1`, logical error rate bound `eq:clinar1_error`, `main.tex:368-371`)**:
for any `CliNR_{1, r}` execution with `0 ≤ p < 1` and `0 ≤ qIn < 1`, the output logical error
rate satisfies `pLog ≤ clinr1ErrorBound c n r p qIn`. -/
theorem lemma_clinr1_error {c : ImplementationConstants} {n r : ℕ} {p qIn sHat : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ qIn) (hq1 : qIn < 1)
    (E : CliNR1Execution c n r p qIn sHat) :
    E.pLog ≤ clinr1ErrorBound c n r p qIn := by
  have hRSP : E.pRSP ≤ (1 - (1 - p) ^ (c.aP * n) * (1 - qIn)) * (2 : ℝ) ^ (-(r : ℤ)) := by
    have hchk := lemma_checks_stabilizerCode E.resourceCode E.errOp_not_commute r
    simpa [hchk] using E.pRSP_le
  have hRSV : E.pRSV ≤ 2 * gp p (c.aV * n + c.bV) := by
    have hrew :
        (∑ i ∈ Finset.range r,
            gp p (c.aV * n + c.bV) *
              ((Nat.card {f : Fin (r - 1 - i) → E.resourceCode.stabilizer //
                  ∀ j : Fin (r - 1 - i), Commute E.errOp (f j).1} : ℝ) /
                (Nat.card (Fin (r - 1 - i) → E.resourceCode.stabilizer) : ℝ))) =
          ∑ i ∈ Finset.range r,
            gp p (c.aV * n + c.bV) * (2 : ℝ) ^ (-((r - 1 - i : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [lemma_checks_stabilizerCode E.resourceCode E.errOp_not_commute (r - 1 - i)]
    exact E.pRSV_le.trans (hrew ▸ sum_rsv_undetected_le (gp_nonneg hp0 (le_of_lt hp1) _) r)
  have hden_pos : 0 < (1 - p) ^ rsvBlockSize c n r * (1 - qIn) :=
    mul_pos (pow_pos (by linarith) _) (by linarith)
  have h1mres : (1 - p) ^ rsvBlockSize c n r * (1 - qIn) ≤ 1 - E.pRes := by
    linarith [E.pRes_le]
  have hnum_nonneg :
      0 ≤ (1 - (1 - p) ^ (c.aP * n) * (1 - qIn)) * (2 : ℝ) ^ (-(r : ℤ)) +
        2 * gp p (c.aV * n + c.bV) := by
    have ha : (1 - p) ^ (c.aP * n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have ha0 : 0 ≤ (1 - p) ^ (c.aP * n) := pow_nonneg (by linarith) _
    have h2 : 0 ≤ (2 : ℝ) ^ (-(r : ℤ)) := by positivity
    have hgp : 0 ≤ gp p (c.aV * n + c.bV) := gp_nonneg hp0 (le_of_lt hp1) _
    have hprod_le : (1 - p) ^ (c.aP * n) * (1 - qIn) ≤ 1 := by nlinarith
    exact add_nonneg (mul_nonneg (by linarith) h2) (by linarith)
  have hfrac : (E.pRSP + E.pRSV) / (1 - E.pRes) ≤
      ((1 - (1 - p) ^ (c.aP * n) * (1 - qIn)) * (2 : ℝ) ^ (-(r : ℤ)) +
          2 * gp p (c.aV * n + c.bV)) /
        ((1 - p) ^ rsvBlockSize c n r * (1 - qIn)) :=
    div_le_div₀ hnum_nonneg (add_le_add hRSP hRSV) hden_pos h1mres
  unfold clinr1ErrorBound clinr1ErrorBoundSplit
  linarith [E.pLog_le, E.pRSI_le]

/-- **Lemma 2 (`lemma:clinr1`, expected gate count bound, `main.tex:393`)**:
for any `CliNR_{1, r}` execution with `0 ≤ p < 1`, `qIn < 1`, and `0 ≤ sHat`, the expected gate
count satisfies `expectedGates ≤ clinr1ExpectedGatesBound c n r p qIn sHat`. -/
theorem lemma_clinr1_expectedGates {c : ImplementationConstants} {n r : ℕ} {p qIn sHat : ℝ}
    (hp1 : p < 1) (hq1 : qIn < 1) (hs0 : 0 ≤ sHat)
    (E : CliNR1Execution c n r p qIn sHat) :
    E.expectedGates ≤ clinr1ExpectedGatesBound c n r p qIn sHat := by
  have hden_pos : 0 < (1 - p) ^ rsvBlockSize c n r * (1 - qIn) :=
    mul_pos (pow_pos (by linarith) _) (by linarith)
  have h1mres : (1 - p) ^ rsvBlockSize c n r * (1 - qIn) ≤ 1 - E.pRes := by
    linarith [E.pRes_le]
  have hres_lt : E.pRes < 1 := by linarith
  have hgeom := tsum_geometric_attempts E.pRes_nonneg hres_lt
  have hinv_le : (1 - E.pRes)⁻¹ ≤ ((1 - p) ^ rsvBlockSize c n r * (1 - qIn))⁻¹ :=
    inv_anti₀ hden_pos h1mres
  have hms_nonneg : 0 ≤ (rsvBlockSize c n r : ℝ) + sHat := by positivity
  have hmul : (1 - E.pRes)⁻¹ * ((rsvBlockSize c n r : ℝ) + sHat) ≤
      ((rsvBlockSize c n r : ℝ) + sHat) / ((1 - p) ^ rsvBlockSize c n r * (1 - qIn)) := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hinv_le hms_nonneg
  have hexp := E.expectedGates_le
  rw [hgeom] at hexp
  unfold clinr1ExpectedGatesBound clinr1ExpectedGatesBoundSplit
  linarith

/-- **Lemma 2 (`lemma:clinr1`, gate overhead bound `eq:clinr1_gates`, `main.tex:374-376`)**:
for `sHat > 0`, the gate overhead `expectedGates / sHat` satisfies
`expectedGates / sHat ≤ clinr1OverheadBound c n r p qIn sHat`. -/
theorem lemma_clinr1_gateOverhead {c : ImplementationConstants} {n r : ℕ} {p qIn sHat : ℝ}
    (hp1 : p < 1) (hq1 : qIn < 1) (hs0 : 0 < sHat)
    (E : CliNR1Execution c n r p qIn sHat) :
    E.expectedGates / sHat ≤ clinr1OverheadBound c n r p qIn sHat := by
  rw [← clinr1ExpectedGatesBound_div_eq_overhead]
  exact div_le_div_of_nonneg_right
    (lemma_clinr1_expectedGates hp1 hq1 (le_of_lt hs0) E) (le_of_lt hs0)

/-- **Lemma 2 (`lemma:clinr1`, qubit count, `main.tex:378`)**: `CliNR_{1, r}(C)` on `n` qubits
uses `3n + 1` qubits (`n` input, `2n` resource state, `1` reused stabilizer-check ancilla). -/
theorem lemma_clinr1_qubits (n : ℕ) : clinr1Qubits n = 3 * n + 1 := by
  unfold clinr1Qubits; rfl

/-! ### 5. Canonical `n`-Bell-pair stabilizer state and non-vacuity witness -/

private def bellPairsSymplecticSubspace (n : ℕ) :
    Submodule (ZMod 2) (Fin (2 * n) → ZMod 2 × ZMod 2) where
  carrier := {v | ∀ j : Fin n,
    v ⟨2 * j.1, by omega⟩ = v ⟨2 * j.1 + 1, by omega⟩}
  add_mem' {u v} hu hv j := by
    change u ⟨2 * j.1, by omega⟩ + v ⟨2 * j.1, by omega⟩ =
      u ⟨2 * j.1 + 1, by omega⟩ + v ⟨2 * j.1 + 1, by omega⟩
    rw [Set.mem_ofPred_eq.mp hu j, Set.mem_ofPred_eq.mp hv j]
  zero_mem' _ := rfl
  smul_mem' c {v} hv j := by
    change c • v ⟨2 * j.1, by omega⟩ = c • v ⟨2 * j.1 + 1, by omega⟩
    rw [Set.mem_ofPred_eq.mp hv j]

private theorem bellPairsSymplecticSubspace_isotropic (n : ℕ) :
    ∀ u ∈ bellPairsSymplecticSubspace n, ∀ v ∈ bellPairsSymplecticSubspace n,
      PauliOp.symplecticInner u v = 0 := by
  intro u hu v hv
  rw [PauliOp.symplecticInner_def]
  have hsum :
      (∑ q : Fin (2 * n), ((u q).1 * (v q).2 + (u q).2 * (v q).1)) =
        ∑ j : Fin n,
          (((u ⟨2 * j.1, by omega⟩).1 * (v ⟨2 * j.1, by omega⟩).2 +
            (u ⟨2 * j.1, by omega⟩).2 * (v ⟨2 * j.1, by omega⟩).1) +
           ((u ⟨2 * j.1 + 1, by omega⟩).1 * (v ⟨2 * j.1 + 1, by omega⟩).2 +
            (u ⟨2 * j.1 + 1, by omega⟩).2 * (v ⟨2 * j.1 + 1, by omega⟩).1)) := by
    let e : Fin n × Fin 2 ≃ Fin (2 * n) :=
      { toFun := fun ⟨j, b⟩ ↦ ⟨2 * j.1 + b.1, by omega⟩
        invFun := fun q ↦ ⟨⟨q.1 / 2, by omega⟩, ⟨q.1 % 2, by omega⟩⟩
        left_inv := fun ⟨j, b⟩ ↦ by
          ext <;> simp only <;> omega
        right_inv := fun q ↦ by
          ext; simp only; omega }
    rw [← Fintype.sum_equiv e (fun p : Fin n × Fin 2 ↦
          (u (e p)).1 * (v (e p)).2 + (u (e p)).2 * (v (e p)).1)
        (fun q : Fin (2 * n) ↦ (u q).1 * (v q).2 + (u q).2 * (v q).1)
        (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.sum_univ_two]
    rfl
  rw [hsum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [hu j, hv j]
  have hadd : ∀ a : ZMod 2, a + a = 0 := by
    intro a
    have hlt : a.val < 2 := a.val_lt
    have h01 : a.val = 0 ∨ a.val = 1 := by omega
    rcases h01 with h | h
    · have ha : a = 0 := ZMod.val_injective 2 (by simpa using h)
      subst ha; decide
    · have ha : a = 1 := ZMod.val_injective 2 (by simpa [ZMod.val_one] using h)
      subst ha; decide
  exact hadd _

/-- The `n`-Bell-pair stabilizer state `|Φ⁺⟩^{⊗ n}` on `Fin (2 * n)`, constructed via
`StabilizerCode.ofIsotropicSubspace` (`PaperLib.InformationTheory.Coding.StabilizerCode.Basic`). -/
noncomputable def bellPairsStabilizerCode (n : ℕ) : StabilizerCode (Fin (2 * n)) :=
  StabilizerCode.ofIsotropicSubspace (bellPairsSymplecticSubspace n)
    (bellPairsSymplecticSubspace_isotropic n)

/-- For every `n ≥ 1`, the single-qubit `X_0` error on qubit `0` fails to commute with the
`n`-Bell-pair stabilizer group (it anticommutes with `Z_0 Z_1`). -/
theorem exists_not_commute_bellPairs {n : ℕ} (hn : 1 ≤ n) :
    ∃ E : PauliOp (Fin (2 * n)),
      ∃ s ∈ (bellPairsStabilizerCode n).stabilizer, ¬ Commute E s := by
  let E : PauliOp (Fin (2 * n)) := PauliOp.pauliX (fun q ↦ if q.1 = 0 then 1 else 0)
  let vZ : Fin (2 * n) → ZMod 2 × ZMod 2 :=
    fun q ↦ (0, if q.1 = 0 ∨ q.1 = 1 then 1 else 0)
  have hvZ : vZ ∈ (bellPairsStabilizerCode n).symplecticSubspace := by
    rw [bellPairsStabilizerCode, StabilizerCode.symplecticSubspace_ofIsotropicSubspace]
    intro j
    by_cases hj : j.1 = 0
    · simp [vZ, hj]
    · have h1 : 2 * j.1 ≠ 0 ∧ 2 * j.1 ≠ 1 := by omega
      simp [vZ, h1.1, h1.2]
  rw [StabilizerCode.mem_symplecticSubspace_iff] at hvZ
  obtain ⟨S, hS_mem, hS_symp⟩ := hvZ
  refine ⟨E, S, hS_mem, ?_⟩
  rw [PauliOp.commute_iff_symplecticInner_eq_zero, hS_symp, PauliOp.symplecticInner_def]
  have hsingle :
      (∑ q : Fin (2 * n), ((E.symplecticVec q).1 * (vZ q).2 +
          (E.symplecticVec q).2 * (vZ q).1)) =
        ((E.symplecticVec ⟨0, by omega⟩).1 * (vZ ⟨0, by omega⟩).2 +
          (E.symplecticVec ⟨0, by omega⟩).2 * (vZ ⟨0, by omega⟩).1) := by
    refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * n)) ?_
      (fun h ↦ (h (Finset.mem_univ _)).elim)
    intro q _ hne
    have hq0 : q.1 ≠ 0 := fun h ↦ hne (Fin.ext h)
    simp [E, vZ, PauliOp.symplecticVec_apply, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX, hq0]
  rw [hsingle]
  simp [E, vZ, PauliOp.symplecticVec_apply, PauliOp.xVec_pauliX, PauliOp.zVec_pauliX]

/-- Joint non-vacuity witness for Lemma 2 (`lemma:clinr1`): for every `c`, `n ≥ 1`, `r`,
`0 ≤ p < 1`, `0 ≤ qIn < 1`, and `sHat > 0`, there exists a `CliNR1Execution` realizing the
exact `n`-Bell-pair resource state and attaining the Lemma 2 bounds. -/
noncomputable def canonicalCliNR1Execution (c : ImplementationConstants) {n : ℕ} (hn : 1 ≤ n)
    (r : ℕ) {p qIn sHat : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ qIn) :
    CliNR1Execution c n r p qIn sHat :=
  let hE := exists_not_commute_bellPairs hn
  let E := hE.choose
  have hEnc : ∃ s ∈ (bellPairsStabilizerCode n).stabilizer, ¬ Commute E s := hE.choose_spec
  let m := rsvBlockSize c n r
  let pResVal := 1 - (1 - p) ^ m * (1 - qIn)
  let pRSPVal := (1 - (1 - p) ^ (c.aP * n) * (1 - qIn)) * (2 : ℝ) ^ (-(r : ℤ))
  let pRSVVal := ∑ i ∈ Finset.range r,
      gp p (c.aV * n + c.bV) * (2 : ℝ) ^ (-((r - 1 - i : ℕ) : ℤ))
  let pRSIVal := gp p (c.aI * n)
  { resourceCode := bellPairsStabilizerCode n
    errOp := E
    errOp_not_commute := hEnc
    pRes := pResVal
    pRSP := pRSPVal
    pRSV := pRSVVal
    pRSI := pRSIVal
    pLog := (pRSPVal + pRSVVal) / (1 - pResVal) + pRSIVal
    expectedGates :=
      (∑' k : ℕ, ((k : ℝ) + 1) * pResVal ^ k * (1 - pResVal)) * ((m : ℝ) + sHat) +
        (c.aI * n : ℝ)
    pRes_nonneg := by
      change 0 ≤ 1 - (1 - p) ^ m * (1 - qIn)
      have ha : (1 - p) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have ha0 : 0 ≤ (1 - p) ^ m := pow_nonneg (by linarith) _
      nlinarith
    pRes_le := le_rfl
    pRSP_le := by
      have hchk := lemma_checks_stabilizerCode (bellPairsStabilizerCode n) hEnc r
      simp [pRSPVal, hchk]
    pRSV_le := by
      have hrew : ∀ i ∈ Finset.range r,
          (Nat.card {f : Fin (r - 1 - i) → (bellPairsStabilizerCode n).stabilizer //
              ∀ j : Fin (r - 1 - i), Commute E (f j).1} : ℝ) /
            (Nat.card (Fin (r - 1 - i) → (bellPairsStabilizerCode n).stabilizer) : ℝ) =
            (2 : ℝ) ^ (-((r - 1 - i : ℕ) : ℤ)) :=
        fun i _ ↦ lemma_checks_stabilizerCode (bellPairsStabilizerCode n) hEnc (r - 1 - i)
      refine le_of_eq (Finset.sum_congr rfl fun i hi ↦ ?_)
      rw [hrew i hi]
    pRSI_le := le_rfl
    pLog_le := le_rfl
    expectedGates_le := le_rfl }

/-- `canonicalCliNR1Execution` has nonnegative logical error rate when `0 ≤ p < 1` and
`0 ≤ qIn < 1`. -/
theorem canonicalCliNR1Execution_pLog_nonneg (c : ImplementationConstants) {n : ℕ} (hn : 1 ≤ n)
    (r : ℕ) {p qIn sHat : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ qIn) (hq1 : qIn < 1) :
    0 ≤ (canonicalCliNR1Execution c hn r (sHat := sHat) hp0 hp1 hq0).pLog := by
  dsimp only [canonicalCliNR1Execution]
  have hden : 0 < 1 - (1 - (1 - p) ^ rsvBlockSize c n r * (1 - qIn)) := by
    have : 0 < (1 - p) ^ rsvBlockSize c n r * (1 - qIn) :=
      mul_pos (pow_pos (by linarith) _) (by linarith)
    linarith
  have h1 : 0 ≤ 1 - (1 - p) ^ (c.aP * n) * (1 - qIn) := by
    have ha : (1 - p) ^ (c.aP * n) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have ha0 : 0 ≤ (1 - p) ^ (c.aP * n) := pow_nonneg (by linarith) _
    nlinarith
  have hrsp0 : 0 ≤ (1 - (1 - p) ^ (c.aP * n) * (1 - qIn)) * (2 : ℝ) ^ (-(r : ℤ)) :=
    mul_nonneg h1 (by positivity)
  have hrsv0 : 0 ≤ ∑ j ∈ Finset.range r,
      gp p (c.aV * n + c.bV) * (2 : ℝ) ^ (-((r - 1 - j : ℕ) : ℤ)) :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (gp_nonneg hp0 (le_of_lt hp1) _) (by positivity)
  have hrsi0 : 0 ≤ gp p (c.aI * n) := gp_nonneg hp0 (le_of_lt hp1) _
  linarith [div_nonneg (add_nonneg hrsp0 hrsv0) (le_of_lt hden)]

/-- `canonicalCliNR1Execution` has nonnegative expected gate count when `0 ≤ p < 1`,
`0 ≤ qIn < 1`, and `0 ≤ sHat`. -/
theorem canonicalCliNR1Execution_expectedGates_nonneg (c : ImplementationConstants) {n : ℕ}
    (hn : 1 ≤ n) (r : ℕ) {p qIn sHat : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ qIn)
    (hq1 : qIn < 1) (hs0 : 0 ≤ sHat) :
    0 ≤ (canonicalCliNR1Execution c hn r (sHat := sHat) hp0 hp1 hq0).expectedGates := by
  dsimp only [canonicalCliNR1Execution]
  have hpRes0 : 0 ≤ 1 - (1 - p) ^ rsvBlockSize c n r * (1 - qIn) := by
    have ha : (1 - p) ^ rsvBlockSize c n r ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have ha0 : 0 ≤ (1 - p) ^ rsvBlockSize c n r := pow_nonneg (by linarith) _
    nlinarith
  have hpRes1 : 1 - (1 - p) ^ rsvBlockSize c n r * (1 - qIn) < 1 := by
    have : 0 < (1 - p) ^ rsvBlockSize c n r * (1 - qIn) :=
      mul_pos (pow_pos (by linarith) _) (by linarith)
    linarith
  rw [tsum_geometric_attempts hpRes0 hpRes1]
  have hinv : 0 ≤ (1 - (1 - (1 - p) ^ rsvBlockSize c n r * (1 - qIn)))⁻¹ :=
    inv_nonneg.mpr (by linarith)
  have hms : 0 ≤ (rsvBlockSize c n r : ℝ) + sHat := by
    have : (0 : ℝ) ≤ (rsvBlockSize c n r : ℝ) := Nat.cast_nonneg _
    linarith
  have hai : (0 : ℝ) ≤ (c.aI * n : ℝ) := by positivity
  linarith [mul_nonneg hinv hms]

end Papers.arxiv_2511_22624
