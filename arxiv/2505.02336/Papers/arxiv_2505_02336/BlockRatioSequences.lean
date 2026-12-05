module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Derong Kong, Beibei Sun, Zhiqiang Wang,
   "Open dynamical systems with a moving hole", arXiv:2505.02336,
   https://arxiv.org/abs/2505.02336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Block-Ratio Stretch Sequences for Intermediate Fractal Dimensions

Given target weight parameters `0 ≤ s ≤ t ≤ 1`, this module constructs explicit positive integer
stretch sequences `p, q : ℕ → ℕ` (indexed from `0`, corresponding to `p_{n+1}, q_{n+1}` in 1-based
indexing) whose cumulative block ratios satisfy the three asymptotic identities
* `(∑_{i < n} q_i) / ((∑_{i < n} (p_i + q_i)) + p_n) → s`,
* `(∑_{i < n} q_i) / (∑_{i < n} (p_i + q_i)) → t`, and
* `n / (∑_{i < n} (p_i + q_i)) → 0`
as `n → ∞`, with `p_n → ∞` and `q_n → ∞` whenever `s < t`.

Two explicit regimes are treated:
1. **Equal-parameter regime (`0 ≤ s = t ≤ 1`)**: the linear sequences
   `caseTwoSeqP t n = ⌊(1 - t)(n + 1)⌋₊ + 1` and `caseTwoSeqQ t n = ⌊t(n + 1)⌋₊ + 1`, whose partial
   sums grow quadratically and whose block ratios both converge to `t`.
2. **Strictly separated regime (`0 ≤ s < t ≤ 1`)**: the mutually recursive sequences
   `caseOneSeqP s t` and `caseOneSeqQ s t` driven by truncated target ratios `caseOneRatioT t n`
   and `caseOneRatioS s t n`, which diverge to `∞` and realize distinct lower and upper block-ratio
   limits `s` and `t`.

## Main declarations

* `MovingHole.caseTwoSeqP`, `MovingHole.caseTwoSeqQ`: explicit linear stretch sequences for the
  `s = t` regime, together with positivity (`MovingHole.one_le_caseTwoSeqP`,
  `MovingHole.one_le_caseTwoSeqQ`), quadratic partial-sum lower bound
  (`MovingHole.mul_le_two_mul_sum_caseTwoSeq`), and asymptotic block-ratio limits
  (`MovingHole.tendsto_natCast_div_sum_caseTwoSeq`,
  `MovingHole.tendsto_sum_caseTwoSeqQ_div_sum`,
  `MovingHole.tendsto_sum_caseTwoSeqQ_div_sum_add_caseTwoSeqP`).
* `MovingHole.caseOneRatioT`, `MovingHole.caseOneRatioS`, `MovingHole.caseOneSeqP`,
  `MovingHole.caseOneSeqQ`: truncated ratio schedules and recursive stretch sequences for the
  `0 ≤ s < t ≤ 1` regime, together with positivity (`MovingHole.one_le_caseOneSeqP`,
  `MovingHole.one_le_caseOneSeqQ`), divergence (`MovingHole.tendsto_caseOneSeqP_atTop`,
  `MovingHole.tendsto_caseOneSeqQ_atTop`), and asymptotic block-ratio limits
  (`MovingHole.tendsto_natCast_div_sum_caseOneSeq`,
  `MovingHole.tendsto_sum_caseOneSeqQ_div_sum`,
  `MovingHole.tendsto_sum_caseOneSeqQ_div_sum_add_caseOneSeqP`).
* `MovingHole.exists_tendsto_atTop_seq_block_ratio_limits`,
  `MovingHole.exists_pos_seq_block_ratio_limits`: packaged existence theorems for `0 ≤ s < t ≤ 1`
  (with `p_n → ∞` and `q_n → ∞`) and for general `0 ≤ s ≤ t ≤ 1`.

## Source correspondence

* `Revision-Kong-Sun-Wang-2025.tex`:
  - `\label{eq:limit-s-t}`, `\label{eq:limit-0}` (conditions of `\label{prop:intermediate}`), and
    Proof of `\label{thm:intermediate value}` (Case I and Case II):
    `MovingHole.caseTwoSeqP`, `MovingHole.caseTwoSeqQ`,
    `MovingHole.mul_le_two_mul_sum_caseTwoSeq`,
    `MovingHole.tendsto_natCast_div_sum_caseTwoSeq`,
    `MovingHole.tendsto_sum_caseTwoSeqQ_div_sum`,
    `MovingHole.tendsto_sum_caseTwoSeqQ_div_sum_add_caseTwoSeqP`,
    `MovingHole.caseOneRatioT`, `MovingHole.caseOneRatioS`,
    `MovingHole.caseOneSeqP`, `MovingHole.caseOneSeqQ`,
    `MovingHole.tendsto_caseOneSeqP_atTop`, `MovingHole.tendsto_caseOneSeqQ_atTop`,
    `MovingHole.tendsto_natCast_div_sum_caseOneSeq`,
    `MovingHole.tendsto_sum_caseOneSeqQ_div_sum`,
    `MovingHole.tendsto_sum_caseOneSeqQ_div_sum_add_caseOneSeqP`,
    `MovingHole.exists_tendsto_atTop_seq_block_ratio_limits`,
    `MovingHole.exists_pos_seq_block_ratio_limits`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Topology

namespace MovingHole

/-! ### Internal difference-quotient and floor-ratio helpers -/

private lemma tendsto_div_of_stolz_cesaro {a b : ℕ → ℝ} {l : ℝ}
    (hb_mono : StrictMono b) (hb_top : Tendsto b atTop atTop)
    (hab : Tendsto (fun n ↦ (a (n + 1) - a n) / (b (n + 1) - b n)) atTop (𝓝 l)) :
    Tendsto (fun n ↦ a n / b n) atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hab (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hb_top.eventually_ge_atTop 0)
  let N : ℕ := max N₁ N₀
  have hbN : 0 ≤ b N := hN₀ N (le_max_right N₁ N₀)
  have htel : ∀ d : ℕ,
      |(a (N + d) - a N) - l * (b (N + d) - b N)| ≤ (ε / 2) * (b (N + d) - b N) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      have hpos : 0 < b (N + d + 1) - b (N + d) :=
        sub_pos.mpr (hb_mono (Nat.lt_succ_self (N + d)))
      have hlt : |(a (N + d + 1) - a (N + d)) / (b (N + d + 1) - b (N + d)) - l| < ε / 2 := by
        simpa only [Real.dist_eq] using
          hN₁ (N + d) ((le_max_left N₁ N₀).trans (Nat.le_add_right N d))
      have hstep : |(a (N + d + 1) - a (N + d)) - l * (b (N + d + 1) - b (N + d))| ≤
          (ε / 2) * (b (N + d + 1) - b (N + d)) := by
        have heq : (a (N + d + 1) - a (N + d)) - l * (b (N + d + 1) - b (N + d)) =
            ((a (N + d + 1) - a (N + d)) / (b (N + d + 1) - b (N + d)) - l) *
              (b (N + d + 1) - b (N + d)) := by field_simp [hpos.ne']
        rw [heq, abs_mul, abs_of_pos hpos]
        exact mul_le_mul_of_nonneg_right hlt.le hpos.le
      have hsplit : (a (N + d + 1) - a N) - l * (b (N + d + 1) - b N) =
          ((a (N + d) - a N) - l * (b (N + d) - b N)) +
            ((a (N + d + 1) - a (N + d)) - l * (b (N + d + 1) - b (N + d))) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans ((add_le_add ih hstep).trans_eq (by ring))
  have hrem : Tendsto (fun n : ℕ ↦ |a N - l * b N| * (b n)⁻¹) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply, mul_zero] using hb_top.inv_tendsto_atTop.const_mul |a N - l * b N|
  obtain ⟨M, hM⟩ := eventually_atTop.mp <| (eventually_ge_atTop N).and <|
    (hb_top.eventually_gt_atTop 0).and (hrem.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨M, fun n hn ↦ ?_⟩
  obtain ⟨hnN, hbn_pos, hrem_lt⟩ := hM n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnN
  have hnum : |a (N + d) - l * b (N + d)| ≤ |a N - l * b N| + (ε / 2) * b (N + d) := by
    have hsplit : a (N + d) - l * b (N + d) =
        (a N - l * b N) + ((a (N + d) - a N) - l * (b (N + d) - b N)) := by ring
    have hbd : |(a (N + d) - a N) - l * (b (N + d) - b N)| ≤ (ε / 2) * b (N + d) :=
      (htel d).trans (mul_le_mul_of_nonneg_left (sub_le_self _ hbN) (by positivity))
    rw [hsplit]
    linarith [abs_add_le (a N - l * b N) ((a (N + d) - a N) - l * (b (N + d) - b N))]
  have hquot : a (N + d) / b (N + d) - l = (a (N + d) - l * b (N + d)) * (b (N + d))⁻¹ := by
    field_simp [hbn_pos.ne']
  rw [Real.dist_eq, hquot, abs_mul, abs_of_pos (inv_pos.mpr hbn_pos)]
  calc |a (N + d) - l * b (N + d)| * (b (N + d))⁻¹
      ≤ (|a N - l * b N| + (ε / 2) * b (N + d)) * (b (N + d))⁻¹ :=
        mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hbn_pos.le)
    _ = |a N - l * b N| * (b (N + d))⁻¹ + ε / 2 := by
        rw [add_mul, mul_assoc, mul_inv_cancel₀ hbn_pos.ne', mul_one]
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

private lemma tendsto_inv_natCast_add_const (c : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + c)⁻¹) atTop (𝓝 0) :=
  (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := c))).inv_tendsto_atTop

private lemma strictMono_cast_sum_range {u : ℕ → ℕ} (hu : ∀ n : ℕ, 1 ≤ u n) :
    StrictMono (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, u i : ℕ) : ℝ)) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [Finset.sum_range_succ, Nat.cast_add, lt_add_iff_pos_right]
    exact Nat.cast_pos.mpr (hu n)

private lemma natCast_le_cast_sum_range {u : ℕ → ℕ} (hu : ∀ n : ℕ, 1 ≤ u n) (n : ℕ) :
    (n : ℝ) ≤ ((∑ i ∈ Finset.range n, u i : ℕ) : ℝ) := by
  exact_mod_cast (calc n = ∑ _i ∈ Finset.range n, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range n, u i := Finset.sum_le_sum fun i _ ↦ hu i)

private lemma tendsto_cast_sum_range_atTop {u : ℕ → ℕ} (hu : ∀ n : ℕ, 1 ≤ u n) :
    Tendsto (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, u i : ℕ) : ℝ)) atTop atTop :=
  tendsto_atTop_mono (natCast_le_cast_sum_range hu) tendsto_natCast_atTop_atTop

private lemma tendsto_natCast_div_sum_of_tendsto_atTop {u : ℕ → ℕ} (hu : ∀ n : ℕ, 1 ≤ u n)
    (htop : Tendsto (fun n : ℕ ↦ (u n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((∑ i ∈ Finset.range n, u i : ℕ) : ℝ)) atTop (𝓝 0) :=
  tendsto_div_of_stolz_cesaro (strictMono_cast_sum_range hu) (tendsto_cast_sum_range_atTop hu) <|
    htop.inv_tendsto_atTop.congr fun n ↦ by
      rw [Pi.inv_apply, Finset.sum_range_succ, Nat.cast_add, add_sub_cancel_left, Nat.cast_add,
        Nat.cast_one, add_sub_cancel_left, one_div]

private lemma cast_floor_add_one_le {x : ℝ} (hx : 0 ≤ x) : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ x + 1 := by
  rw [Nat.cast_add, Nat.cast_one]; exact add_le_add_left (Nat.floor_le hx) 1

private lemma lt_cast_floor_add_one (x : ℝ) : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
  rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one x

private lemma div_add_eq_div_mul_inv {Q B p : ℝ} (hB : 0 < B) (hp : 0 ≤ p) :
    Q / (B + p) = (Q / B) * (1 + p / B)⁻¹ := by
  have hBp : B + p ≠ 0 := (add_pos_of_pos_of_nonneg hB hp).ne'
  have h1pB : 1 + p / B ≠ 0 := by positivity
  field_simp [hB.ne', hBp, h1pB]

private lemma tendsto_min_natCast_succ (L : ℝ) :
    Tendsto (fun n : ℕ ↦ min L ((n + 1 : ℕ) : ℝ)) atTop (𝓝 L) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_ge L
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (min_eq_left (hN.trans (Nat.cast_le.mpr (Nat.le_succ_of_le hn)))).symm

private lemma tendsto_cast_floor_add_one_div {r b : ℕ → ℝ} {L : ℝ}
    (hr0 : ∀ n : ℕ, 0 ≤ r n) (hb0 : ∀ n : ℕ, 0 < b n)
    (hb_top : Tendsto b atTop atTop) (hr_lim : Tendsto r atTop (𝓝 L)) :
    Tendsto (fun n : ℕ ↦ ((⌊r n * b n⌋₊ + 1 : ℕ) : ℝ) / b n) atTop (𝓝 L) := by
  have hinv : Tendsto (fun n : ℕ ↦ (b n)⁻¹) atTop (𝓝 0) := hb_top.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hr_lim
    (by simpa only [Pi.inv_apply, add_zero] using hr_lim.add hinv)
    (fun n ↦ ((lt_div_iff₀ (hb0 n)).mpr (lt_cast_floor_add_one _)).le) fun n ↦ ?_
  calc ((⌊r n * b n⌋₊ + 1 : ℕ) : ℝ) / b n
      ≤ (r n * b n + 1) / b n :=
        div_le_div_of_nonneg_right (cast_floor_add_one_le (mul_nonneg (hr0 n) (hb0 n).le))
          (hb0 n).le
    _ = r n + (b n)⁻¹ := by rw [add_div, mul_div_cancel_right₀ _ (hb0 n).ne', one_div]

/-! ### Case II (`0 ≤ s = t ≤ 1`): linear stretch sequences -/

/-- Linear stretch sequence `p_n = ⌊(1 - t)(n + 1)⌋₊ + 1` for the equal-parameter regime
`0 ≤ s = t ≤ 1`. -/
noncomputable def caseTwoSeqP (t : ℝ) (n : ℕ) : ℕ := ⌊(1 - t) * ((n + 1 : ℕ) : ℝ)⌋₊ + 1

/-- Explicit function-level definition of `MovingHole.caseTwoSeqP`. -/
theorem caseTwoSeqP_def (t : ℝ) :
    caseTwoSeqP t = fun n : ℕ ↦ ⌊(1 - t) * ((n + 1 : ℕ) : ℝ)⌋₊ + 1 := rfl

@[simp, grind =] theorem caseTwoSeqP_apply (t : ℝ) (n : ℕ) :
    caseTwoSeqP t n = ⌊(1 - t) * ((n + 1 : ℕ) : ℝ)⌋₊ + 1 := rfl

/-- Linear stretch sequence `q_n = ⌊t(n + 1)⌋₊ + 1` for the equal-parameter regime
`0 ≤ s = t ≤ 1`. -/
noncomputable def caseTwoSeqQ (t : ℝ) (n : ℕ) : ℕ := ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊ + 1

/-- Explicit function-level definition of `MovingHole.caseTwoSeqQ`. -/
theorem caseTwoSeqQ_def (t : ℝ) :
    caseTwoSeqQ t = fun n : ℕ ↦ ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊ + 1 := rfl

@[simp, grind =] theorem caseTwoSeqQ_apply (t : ℝ) (n : ℕ) :
    caseTwoSeqQ t n = ⌊t * ((n + 1 : ℕ) : ℝ)⌋₊ + 1 := rfl

/-- Every term of `MovingHole.caseTwoSeqP t` is at least `1`. -/
theorem one_le_caseTwoSeqP (t : ℝ) (n : ℕ) : 1 ≤ caseTwoSeqP t n := Nat.le_add_left 1 _

/-- Every term of `MovingHole.caseTwoSeqQ t` is at least `1`. -/
theorem one_le_caseTwoSeqQ (t : ℝ) (n : ℕ) : 1 ≤ caseTwoSeqQ t n := Nat.le_add_left 1 _

/-- Pointwise linear lower bound `n + 2 ≤ caseTwoSeqP t n + caseTwoSeqQ t n`, valid for every
`t : ℝ` and `n : ℕ` because `(1 - t)(n + 1) + t(n + 1) = n + 1 < p_n + q_n`. -/
theorem add_two_le_caseTwoSeqP_add_caseTwoSeqQ (t : ℝ) (n : ℕ) :
    n + 2 ≤ caseTwoSeqP t n + caseTwoSeqQ t n := by
  have hp : (1 - t) * ((n + 1 : ℕ) : ℝ) < (caseTwoSeqP t n : ℝ) := lt_cast_floor_add_one _
  have hq : t * ((n + 1 : ℕ) : ℝ) < (caseTwoSeqQ t n : ℝ) := lt_cast_floor_add_one _
  have hsum : ((n + 1 : ℕ) : ℝ) < ((caseTwoSeqP t n + caseTwoSeqQ t n : ℕ) : ℝ) := by
    rw [Nat.cast_add (caseTwoSeqP t n)]; linarith
  exact Nat.succ_le_of_lt (Nat.cast_lt.mp hsum)

/-- Quadratic lower bound `n * (n + 1) ≤ 2 * ∑_{i < n} (caseTwoSeqP t i + caseTwoSeqQ t i)` for
every `t : ℝ` and `n : ℕ`. -/
theorem mul_le_two_mul_sum_caseTwoSeq (t : ℝ) (n : ℕ) :
    n * (n + 1) ≤ 2 * ∑ i ∈ Finset.range n, (caseTwoSeqP t i + caseTwoSeqQ t i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.mul_add]
    have hstep := add_two_le_caseTwoSeqP_add_caseTwoSeqQ t n
    nlinarith

/-- For every `t : ℝ`, the block count `n` is asymptotically negligible relative to the cumulative
stretch length `∑_{i < n} (caseTwoSeqP t i + caseTwoSeqQ t i)`. -/
theorem tendsto_natCast_div_sum_caseTwoSeq (t : ℝ) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) / ((∑ i ∈ Finset.range n, (caseTwoSeqP t i + caseTwoSeqQ t i) : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have htop : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_natCast_add_const 1).const_mul (2 : ℝ)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ htop
  filter_upwards [eventually_ge_atTop 1] with n hn
  set S : ℕ := ∑ i ∈ Finset.range n, (caseTwoSeqP t i + caseTwoSeqQ t i)
  have hquad : (n : ℝ) * ((n : ℝ) + 1) ≤ 2 * (S : ℝ) := by
    exact_mod_cast mul_le_two_mul_sum_caseTwoSeq t n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hS_pos : (0 : ℝ) < (S : ℝ) := by nlinarith
  rw [div_le_iff₀ hS_pos]
  calc (n : ℝ) = ((n : ℝ) * ((n : ℝ) + 1)) * ((n : ℝ) + 1)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    _ ≤ (2 * (S : ℝ)) * ((n : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_right hquad (by positivity)
    _ = 2 * ((n : ℝ) + 1)⁻¹ * (S : ℝ) := by ring

/-- For `0 ≤ t ≤ 1`, the cumulative `q`-fraction
`(∑_{i < n} caseTwoSeqQ t i) / (∑_{i < n} (caseTwoSeqP t i + caseTwoSeqQ t i))` converges to `t`. -/
theorem tendsto_sum_caseTwoSeqQ_div_sum {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, caseTwoSeqQ t i : ℕ) : ℝ) /
      ((∑ i ∈ Finset.range n, (caseTwoSeqP t i + caseTwoSeqQ t i) : ℕ) : ℝ))
      atTop (𝓝 t) := by
  have hu : ∀ n : ℕ, 1 ≤ caseTwoSeqP t n + caseTwoSeqQ t n := fun n ↦
    le_trans (by omega) (add_two_le_caseTwoSeqP_add_caseTwoSeqQ t n)
  refine tendsto_div_of_stolz_cesaro (strictMono_cast_sum_range hu)
    (tendsto_cast_sum_range_atTop hu) ?_
  have hlow_lim : Tendsto (fun n : ℕ ↦ t * (1 - 2 * ((n : ℝ) + 3)⁻¹)) atTop (𝓝 t) := by
    simpa only [mul_zero, sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_inv_natCast_add_const 3).const_mul (2 : ℝ))).const_mul t
  have hhigh_lim : Tendsto (fun n : ℕ ↦ t + ((n : ℝ) + 1)⁻¹) atTop (𝓝 t) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := t)).add (tendsto_inv_natCast_add_const 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hhigh_lim (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add,
      add_sub_cancel_left, add_sub_cancel_left, Nat.cast_add]
    have hp_le : (caseTwoSeqP t n : ℝ) ≤ (1 - t) * ((n + 1 : ℕ) : ℝ) + 1 :=
      cast_floor_add_one_le (mul_nonneg (sub_nonneg.mpr ht1) (Nat.cast_nonneg _))
    have hq_le : (caseTwoSeqQ t n : ℝ) ≤ t * ((n + 1 : ℕ) : ℝ) + 1 :=
      cast_floor_add_one_le (mul_nonneg ht0 (Nat.cast_nonneg _))
    have hq_gt : t * ((n + 1 : ℕ) : ℝ) < (caseTwoSeqQ t n : ℝ) := lt_cast_floor_add_one _
    have hden_pos : (0 : ℝ) < (caseTwoSeqP t n : ℝ) + (caseTwoSeqQ t n : ℝ) := by
      have := one_le_caseTwoSeqP t n; positivity
    have hden_le : (caseTwoSeqP t n : ℝ) + (caseTwoSeqQ t n : ℝ) ≤ (n : ℝ) + 3 := by
      push_cast at hp_le hq_le; linarith
    calc t * (1 - 2 * ((n : ℝ) + 3)⁻¹) = (t * ((n + 1 : ℕ) : ℝ)) / ((n : ℝ) + 3) := by
          push_cast; field_simp; ring
      _ ≤ (t * ((n + 1 : ℕ) : ℝ)) / ((caseTwoSeqP t n : ℝ) + (caseTwoSeqQ t n : ℝ)) :=
          div_le_div_of_nonneg_left (mul_nonneg ht0 (Nat.cast_nonneg _)) hden_pos hden_le
      _ ≤ (caseTwoSeqQ t n : ℝ) / ((caseTwoSeqP t n : ℝ) + (caseTwoSeqQ t n : ℝ)) :=
          div_le_div_of_nonneg_right hq_gt.le hden_pos.le
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add,
      add_sub_cancel_left, add_sub_cancel_left, Nat.cast_add]
    have hq_le : (caseTwoSeqQ t n : ℝ) ≤ t * ((n + 1 : ℕ) : ℝ) + 1 :=
      cast_floor_add_one_le (mul_nonneg ht0 (Nat.cast_nonneg _))
    have hp_gt : (1 - t) * ((n + 1 : ℕ) : ℝ) < (caseTwoSeqP t n : ℝ) := lt_cast_floor_add_one _
    have hq_gt : t * ((n + 1 : ℕ) : ℝ) < (caseTwoSeqQ t n : ℝ) := lt_cast_floor_add_one _
    have hden_gt : (n : ℝ) + 1 < (caseTwoSeqP t n : ℝ) + (caseTwoSeqQ t n : ℝ) := by
      push_cast at hp_gt hq_gt; linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (caseTwoSeqQ t n : ℝ) / ((caseTwoSeqP t n : ℝ) + (caseTwoSeqQ t n : ℝ))
        ≤ (caseTwoSeqQ t n : ℝ) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn1_pos hden_gt.le
      _ ≤ (t * ((n + 1 : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right hq_le hn1_pos.le
      _ = t + ((n : ℝ) + 1)⁻¹ := by push_cast; field_simp

/-- For `0 ≤ t ≤ 1`, the shifted cumulative `q`-fraction
`(∑_{i < n} caseTwoSeqQ t i) / ((∑_{i < n} (caseTwoSeqP t i + caseTwoSeqQ t i)) + caseTwoSeqP t n)`
also converges to `t`. -/
theorem tendsto_sum_caseTwoSeqQ_div_sum_add_caseTwoSeqP {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Tendsto (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, caseTwoSeqQ t i : ℕ) : ℝ) /
      (((∑ i ∈ Finset.range n, (caseTwoSeqP t i + caseTwoSeqQ t i) : ℕ) : ℝ) +
        (caseTwoSeqP t n : ℝ)))
      atTop (𝓝 t) := by
  let B : ℕ → ℝ := fun n ↦ ((∑ i ∈ Finset.range n, (caseTwoSeqP t i + caseTwoSeqQ t i) : ℕ) : ℝ)
  let Q : ℕ → ℝ := fun n ↦ ((∑ i ∈ Finset.range n, caseTwoSeqQ t i : ℕ) : ℝ)
  have hp_div : Tendsto (fun n : ℕ ↦ (caseTwoSeqP t n : ℝ) / B n) atTop (𝓝 0) := by
    have hbound : Tendsto (fun n : ℕ ↦ (3 : ℝ) * ((n : ℝ) / B n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_natCast_div_sum_caseTwoSeq t).const_mul (3 : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hbound
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp_le : (caseTwoSeqP t n : ℝ) ≤ 3 * (n : ℝ) := by
      have h1 := cast_floor_add_one_le (x := (1 - t) * ((n + 1 : ℕ) : ℝ))
        (mul_nonneg (sub_nonneg.mpr ht1) (Nat.cast_nonneg _))
      have h2 : (1 - t) * ((n + 1 : ℕ) : ℝ) ≤ 1 * ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
      change (caseTwoSeqP t n : ℝ) ≤ _ at h1
      push_cast at h1 h2; linarith
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hp_le (Nat.cast_nonneg _)
  have hden : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (caseTwoSeqP t n : ℝ) / B n) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hp_div
  have hquot : Tendsto (fun n : ℕ ↦ (Q n / B n) * (1 + (caseTwoSeqP t n : ℝ) / B n)⁻¹)
      atTop (𝓝 t) := by
    simpa only [inv_one, mul_one] using
      (tendsto_sum_caseTwoSeqQ_div_sum ht0 ht1).mul (hden.inv₀ one_ne_zero)
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hB_pos : 0 < B n := lt_of_lt_of_le (Nat.cast_pos.mpr hn)
    (natCast_le_cast_sum_range (fun k ↦ le_trans (by omega)
      (add_two_le_caseTwoSeqP_add_caseTwoSeqQ t k)) n)
  exact (div_add_eq_div_mul_inv hB_pos (Nat.cast_nonneg _)).symm

/-! ### Case I (`0 ≤ s < t ≤ 1`): recursive truncated-ratio stretch sequences -/

/-- Truncated upper block-ratio schedule `t_n` for Case I: equal to `n + 1` at `t = 1` and
`min (t / (1 - t)) (n + 1)` otherwise. -/
noncomputable def caseOneRatioT (t : ℝ) (n : ℕ) : ℝ :=
  if t = 1 then ((n + 1 : ℕ) : ℝ) else min (t / (1 - t)) ((n + 1 : ℕ) : ℝ)

/-- Explicit formula for `MovingHole.caseOneRatioT`. -/
theorem caseOneRatioT_def (t : ℝ) (n : ℕ) :
    caseOneRatioT t n =
      if t = 1 then ((n + 1 : ℕ) : ℝ) else min (t / (1 - t)) ((n + 1 : ℕ) : ℝ) := rfl

@[simp, grind =] theorem caseOneRatioT_one (n : ℕ) :
    caseOneRatioT 1 n = ((n + 1 : ℕ) : ℝ) := by simp [caseOneRatioT]

@[simp, grind =] theorem caseOneRatioT_of_ne_one {t : ℝ} (ht : t ≠ 1) (n : ℕ) :
    caseOneRatioT t n = min (t / (1 - t)) ((n + 1 : ℕ) : ℝ) := by simp [caseOneRatioT, ht]

/-- Truncated lower block-ratio schedule `s_n` for Case I: equal to `n + 1` at `s = 0` and
`min (t / s - 1) (n + 1)` otherwise. -/
noncomputable def caseOneRatioS (s t : ℝ) (n : ℕ) : ℝ :=
  if s = 0 then ((n + 1 : ℕ) : ℝ) else min (t / s - 1) ((n + 1 : ℕ) : ℝ)

/-- Explicit formula for `MovingHole.caseOneRatioS`. -/
theorem caseOneRatioS_def (s t : ℝ) (n : ℕ) :
    caseOneRatioS s t n =
      if s = 0 then ((n + 1 : ℕ) : ℝ) else min (t / s - 1) ((n + 1 : ℕ) : ℝ) := rfl

@[simp, grind =] theorem caseOneRatioS_zero (t : ℝ) (n : ℕ) :
    caseOneRatioS 0 t n = ((n + 1 : ℕ) : ℝ) := by simp [caseOneRatioS]

@[simp, grind =] theorem caseOneRatioS_of_ne_zero {s : ℝ} (hs : s ≠ 0) (t : ℝ) (n : ℕ) :
    caseOneRatioS s t n = min (t / s - 1) ((n + 1 : ℕ) : ℝ) := by simp [caseOneRatioS, hs]

/-- Recursive `p`-stretch sequence for the strictly separated regime `0 ≤ s < t ≤ 1`, initialized
at `p_0 = 1` and updated via `p_{n+1} = ⌊caseOneRatioS s t n * ∑_{i ≤ n} (p_i + q_i)⌋₊ + 1` with
`q_i = ⌊caseOneRatioT t i * p_i⌋₊ + 1`. -/
noncomputable def caseOneSeqP (s t : ℝ) (n : ℕ) : ℕ :=
  (Nat.rec (motive := fun _ ↦ ℕ × ℕ) (1, 0)
    (fun k st ↦
      let q := ⌊caseOneRatioT t k * (st.1 : ℝ)⌋₊ + 1
      let S := st.2 + (st.1 + q)
      (⌊caseOneRatioS s t k * (S : ℝ)⌋₊ + 1, S)) n).1

/-- Explicit primitive-recursive formula for `MovingHole.caseOneSeqP`. -/
theorem caseOneSeqP_def (s t : ℝ) (n : ℕ) :
    caseOneSeqP s t n =
      (Nat.rec (motive := fun _ ↦ ℕ × ℕ) (1, 0)
        (fun k st ↦
          let q := ⌊caseOneRatioT t k * (st.1 : ℝ)⌋₊ + 1
          let S := st.2 + (st.1 + q)
          (⌊caseOneRatioS s t k * (S : ℝ)⌋₊ + 1, S)) n).1 := rfl

@[simp, grind =] theorem caseOneSeqP_zero (s t : ℝ) : caseOneSeqP s t 0 = 1 := rfl

/-- Associated `q`-stretch sequence `q_n = ⌊caseOneRatioT t n * p_n⌋₊ + 1` for the strictly
separated regime `0 ≤ s < t ≤ 1`. -/
noncomputable def caseOneSeqQ (s t : ℝ) (n : ℕ) : ℕ :=
  ⌊caseOneRatioT t n * (caseOneSeqP s t n : ℝ)⌋₊ + 1

/-- Explicit function-level definition of `MovingHole.caseOneSeqQ`. -/
theorem caseOneSeqQ_def (s t : ℝ) :
    caseOneSeqQ s t = fun n : ℕ ↦ ⌊caseOneRatioT t n * (caseOneSeqP s t n : ℝ)⌋₊ + 1 := rfl

@[simp, grind =] theorem caseOneSeqQ_eq (s t : ℝ) (n : ℕ) :
    caseOneSeqQ s t n = ⌊caseOneRatioT t n * (caseOneSeqP s t n : ℝ)⌋₊ + 1 := rfl

private lemma caseOneState_snd_eq_sum (s t : ℝ) (n : ℕ) :
    (Nat.rec (motive := fun _ ↦ ℕ × ℕ) (1, 0)
      (fun k st ↦
        let q := ⌊caseOneRatioT t k * (st.1 : ℝ)⌋₊ + 1
        let S := st.2 + (st.1 + q)
        (⌊caseOneRatioS s t k * (S : ℝ)⌋₊ + 1, S)) n).2 =
      ∑ i ∈ Finset.range n, (caseOneSeqP s t i + caseOneSeqQ s t i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; rfl

/-- Recursive step equation expressing `caseOneSeqP s t (n + 1)` directly in terms of the
cumulative stretch sum `∑_{i < n + 1} (caseOneSeqP s t i + caseOneSeqQ s t i)`. -/
@[simp, grind =] theorem caseOneSeqP_succ (s t : ℝ) (n : ℕ) :
    caseOneSeqP s t (n + 1) =
      ⌊caseOneRatioS s t n *
        ((∑ i ∈ Finset.range (n + 1), (caseOneSeqP s t i + caseOneSeqQ s t i) : ℕ) : ℝ)⌋₊ + 1 :=
  congrArg (fun S : ℕ ↦ ⌊caseOneRatioS s t n * (S : ℝ)⌋₊ + 1) (caseOneState_snd_eq_sum s t (n + 1))

/-- Every term of `MovingHole.caseOneSeqP s t` is at least `1`. -/
theorem one_le_caseOneSeqP (s t : ℝ) (n : ℕ) : 1 ≤ caseOneSeqP s t n := by
  cases n with
  | zero => simp
  | succ n => rw [caseOneSeqP_succ]; exact Nat.le_add_left 1 _

/-- Every term of `MovingHole.caseOneSeqQ s t` is at least `1`. -/
theorem one_le_caseOneSeqQ (s t : ℝ) (n : ℕ) : 1 ≤ caseOneSeqQ s t n := Nat.le_add_left 1 _

private lemma exists_pos_le_caseOneRatioS {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, c ≤ caseOneRatioS s t n := by
  rcases hs0.eq_or_lt with rfl | hs_pos
  · exact ⟨1, zero_lt_one, fun n ↦ by rw [caseOneRatioS_zero]; exact_mod_cast Nat.succ_pos n⟩
  · refine ⟨min (t / s - 1) 1, lt_min (sub_pos.mpr ((one_lt_div hs_pos).mpr hst)) zero_lt_one,
      fun n ↦ ?_⟩
    rw [caseOneRatioS_of_ne_zero hs_pos.ne']
    exact min_le_min_left _ (by exact_mod_cast Nat.succ_pos n)

private lemma exists_pos_le_caseOneRatioT {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, c ≤ caseOneRatioT t n := by
  rcases ht1.eq_or_lt with rfl | ht_lt
  · exact ⟨1, zero_lt_one, fun n ↦ by rw [caseOneRatioT_one]; exact_mod_cast Nat.succ_pos n⟩
  · refine ⟨min (t / (1 - t)) 1, lt_min (div_pos ht0 (sub_pos.mpr ht_lt)) zero_lt_one, fun n ↦ ?_⟩
    rw [caseOneRatioT_of_ne_one ht_lt.ne]
    exact min_le_min_left _ (by exact_mod_cast Nat.succ_pos n)

private lemma tendsto_nat_of_tendsto_cast_atTop {u : ℕ → ℕ}
    (hu : Tendsto (fun n : ℕ ↦ (u n : ℝ)) atTop atTop) : Tendsto u atTop atTop := by
  rw [tendsto_atTop]
  intro m
  filter_upwards [hu.eventually_ge_atTop (m : ℝ)] with n hn
  exact Nat.cast_le.mp hn

/-- For `0 ≤ s < t`, the sequence `MovingHole.caseOneSeqP s t` diverges to `∞`. -/
theorem tendsto_caseOneSeqP_atTop {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) :
    Tendsto (caseOneSeqP s t) atTop atTop := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_le_caseOneRatioS hs0 hst
  have hcast : Tendsto (fun n : ℕ ↦ (caseOneSeqP s t (n + 1) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_)
      (((tendsto_add_atTop_iff_nat 1).mpr tendsto_natCast_atTop_atTop).const_mul_atTop hc_pos)
    have hsum_ge := natCast_le_cast_sum_range
      (fun i ↦ le_trans (one_le_caseOneSeqP s t i) (Nat.le_add_right _ (caseOneSeqQ s t i)))
      (n + 1)
    have hgt : caseOneRatioS s t n *
        ((∑ i ∈ Finset.range (n + 1), (caseOneSeqP s t i + caseOneSeqQ s t i) : ℕ) : ℝ) <
        (caseOneSeqP s t (n + 1) : ℝ) := by rw [caseOneSeqP_succ]; exact lt_cast_floor_add_one _
    exact (mul_le_mul_of_nonneg_left hsum_ge hc_pos.le).trans
      ((mul_le_mul_of_nonneg_right (hc_le n) (Nat.cast_nonneg _)).trans hgt.le)
  exact (tendsto_add_atTop_iff_nat 1).mp (tendsto_nat_of_tendsto_cast_atTop hcast)

/-- For `0 ≤ s < t ≤ 1`, the sequence `MovingHole.caseOneSeqQ s t` diverges to `∞`. -/
theorem tendsto_caseOneSeqQ_atTop {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (ht1 : t ≤ 1) :
    Tendsto (caseOneSeqQ s t) atTop atTop := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_le_caseOneRatioT (hs0.trans_lt hst) ht1
  have hp_cast : Tendsto (fun n : ℕ ↦ (caseOneSeqP s t n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_caseOneSeqP_atTop hs0 hst)
  refine tendsto_nat_of_tendsto_cast_atTop <|
    tendsto_atTop_mono (fun n ↦ ?_) (hp_cast.const_mul_atTop hc_pos)
  have hgt : caseOneRatioT t n * (caseOneSeqP s t n : ℝ) < (caseOneSeqQ s t n : ℝ) := by
    rw [caseOneSeqQ_eq]; exact lt_cast_floor_add_one _
  exact (mul_le_mul_of_nonneg_right (hc_le n) (Nat.cast_nonneg _)).trans hgt.le

/-- For `0 ≤ s < t`, the block count `n` is asymptotically negligible relative to the cumulative
stretch length `∑_{i < n} (caseOneSeqP s t i + caseOneSeqQ s t i)`. -/
theorem tendsto_natCast_div_sum_caseOneSeq {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) / ((∑ i ∈ Finset.range n, (caseOneSeqP s t i + caseOneSeqQ s t i) : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have hu : ∀ n : ℕ, 1 ≤ caseOneSeqP s t n + caseOneSeqQ s t n := fun n ↦
    le_trans (one_le_caseOneSeqP s t n) (Nat.le_add_right _ _)
  refine tendsto_natCast_div_sum_of_tendsto_atTop hu <|
    tendsto_atTop_mono
      (fun n ↦ Nat.cast_le.mpr (Nat.le_add_right (caseOneSeqP s t n) (caseOneSeqQ s t n)))
      (tendsto_natCast_atTop_atTop.comp (tendsto_caseOneSeqP_atTop hs0 hst))

/-- For `0 ≤ s < t ≤ 1`, the cumulative `q`-fraction
`(∑_{i < n} caseOneSeqQ s t i) / (∑_{i < n} (caseOneSeqP s t i + caseOneSeqQ s t i))` converges to
`t`. -/
theorem tendsto_sum_caseOneSeqQ_div_sum {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (ht1 : t ≤ 1) :
    Tendsto (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, caseOneSeqQ s t i : ℕ) : ℝ) /
      ((∑ i ∈ Finset.range n, (caseOneSeqP s t i + caseOneSeqQ s t i) : ℕ) : ℝ))
      atTop (𝓝 t) := by
  have ht0 : 0 < t := hs0.trans_lt hst
  have hu : ∀ n : ℕ, 1 ≤ caseOneSeqP s t n + caseOneSeqQ s t n := fun n ↦
    le_trans (one_le_caseOneSeqP s t n) (Nat.le_add_right _ _)
  refine tendsto_div_of_stolz_cesaro (strictMono_cast_sum_range hu)
    (tendsto_cast_sum_range_atTop hu) ?_
  let p : ℕ → ℝ := fun n ↦ (caseOneSeqP s t n : ℝ)
  let q : ℕ → ℝ := fun n ↦ (caseOneSeqQ s t n : ℝ)
  have hp_pos : ∀ n : ℕ, 0 < p n := fun n ↦ Nat.cast_pos.mpr (one_le_caseOneSeqP s t n)
  have hid : ∀ n : ℕ,
      (((∑ i ∈ Finset.range (n + 1), caseOneSeqQ s t i : ℕ) : ℝ) -
        ((∑ i ∈ Finset.range n, caseOneSeqQ s t i : ℕ) : ℝ)) /
      (((∑ i ∈ Finset.range (n + 1), (caseOneSeqP s t i + caseOneSeqQ s t i) : ℕ) : ℝ) -
        ((∑ i ∈ Finset.range n, (caseOneSeqP s t i + caseOneSeqQ s t i) : ℕ) : ℝ)) =
      1 - (1 + q n / p n)⁻¹ := fun n ↦ by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_add,
      add_sub_cancel_left, add_sub_cancel_left, Nat.cast_add]
    change q n / (p n + q n) = 1 - (1 + q n / p n)⁻¹
    have hpn : p n ≠ 0 := (hp_pos n).ne'
    have hpqn : p n + q n ≠ 0 := (add_pos_of_pos_of_nonneg (hp_pos n) (Nat.cast_nonneg _)).ne'
    have h1qp : 1 + q n / p n ≠ 0 := by positivity
    field_simp [hpn, hpqn, h1qp]; ring
  simp_rw [hid]
  rcases ht1.eq_or_lt with rfl | ht_lt
  · have htop : Tendsto (fun n : ℕ ↦ 1 + q n / p n) atTop atTop :=
      tendsto_atTop_mono (fun n ↦ by
        have hgt : caseOneRatioT 1 n < q n / p n :=
          (lt_div_iff₀ (hp_pos n)).mpr (lt_cast_floor_add_one _)
        rw [caseOneRatioT_one] at hgt; linarith)
        ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
          ((tendsto_add_atTop_iff_nat 1).mpr tendsto_natCast_atTop_atTop))
    simpa only [Pi.inv_apply, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub htop.inv_tendsto_atTop
  · obtain ⟨_, hc_pos, hc_le⟩ := exists_pos_le_caseOneRatioT ht0 ht_lt.le
    have hτ_lim : Tendsto (caseOneRatioT t) atTop (𝓝 (t / (1 - t))) :=
      (tendsto_min_natCast_succ (t / (1 - t))).congr fun n ↦
        (caseOneRatioT_of_ne_one ht_lt.ne n).symm
    have hqp_lim : Tendsto (fun n : ℕ ↦ q n / p n) atTop (𝓝 (t / (1 - t))) :=
      tendsto_cast_floor_add_one_div (fun n ↦ hc_pos.le.trans (hc_le n)) hp_pos
        (tendsto_natCast_atTop_atTop.comp (tendsto_caseOneSeqP_atTop hs0 hst)) hτ_lim
    have h1_sub : 1 - t ≠ 0 := (sub_pos.mpr ht_lt).ne'
    have h1_add : 1 + t / (1 - t) = (1 - t)⁻¹ := by field_simp [h1_sub]; ring
    have hlim : Tendsto (fun n : ℕ ↦ 1 - (1 + q n / p n)⁻¹) atTop
        (𝓝 (1 - (1 + t / (1 - t))⁻¹)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (((tendsto_const_nhds (x := (1 : ℝ))).add hqp_lim).inv₀
          (by rw [h1_add]; exact inv_ne_zero h1_sub))
    rwa [h1_add, inv_inv, sub_sub_cancel] at hlim

/-- For `0 ≤ s < t ≤ 1`, the shifted cumulative `q`-fraction
`(∑_{i < n} caseOneSeqQ s t i) / ((∑_{i < n} (caseOneSeqP s t i + caseOneSeqQ s t i)) +
caseOneSeqP s t n)` converges to `s`. -/
theorem tendsto_sum_caseOneSeqQ_div_sum_add_caseOneSeqP {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t)
    (ht1 : t ≤ 1) :
    Tendsto (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, caseOneSeqQ s t i : ℕ) : ℝ) /
      (((∑ i ∈ Finset.range n, (caseOneSeqP s t i + caseOneSeqQ s t i) : ℕ) : ℝ) +
        (caseOneSeqP s t n : ℝ)))
      atTop (𝓝 s) := by
  have ht0 : 0 < t := hs0.trans_lt hst
  let B : ℕ → ℝ := fun n ↦
    ((∑ i ∈ Finset.range n, (caseOneSeqP s t i + caseOneSeqQ s t i) : ℕ) : ℝ)
  let Q : ℕ → ℝ := fun n ↦ ((∑ i ∈ Finset.range n, caseOneSeqQ s t i : ℕ) : ℝ)
  let p : ℕ → ℝ := fun n ↦ (caseOneSeqP s t n : ℝ)
  have hu : ∀ n : ℕ, 1 ≤ caseOneSeqP s t n + caseOneSeqQ s t n := fun n ↦
    le_trans (one_le_caseOneSeqP s t n) (Nat.le_add_right _ _)
  have hB_succ_pos : ∀ m : ℕ, 0 < B (m + 1) := fun m ↦
    lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.succ_pos m)) (natCast_le_cast_sum_range hu (m + 1))
  have hQB : Tendsto (fun m : ℕ ↦ Q (m + 1) / B (m + 1)) atTop (𝓝 t) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_sum_caseOneSeqQ_div_sum hs0 hst ht1)
  refine (tendsto_add_atTop_iff_nat 1).mp <| Tendsto.congr
    (fun m ↦ (div_add_eq_div_mul_inv (hB_succ_pos m) (Nat.cast_nonneg _)).symm) ?_
  rcases hs0.eq_or_lt with rfl | hs_pos
  · have htop : Tendsto (fun m : ℕ ↦ 1 + p (m + 1) / B (m + 1)) atTop atTop :=
      tendsto_atTop_mono (fun m ↦ by
        have hgt : caseOneRatioS 0 t m < p (m + 1) / B (m + 1) := by
          rw [lt_div_iff₀ (hB_succ_pos m)]; dsimp only [p, B]
          rw [caseOneSeqP_succ]; exact lt_cast_floor_add_one _
        rw [caseOneRatioS_zero] at hgt; linarith)
        ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop
          ((tendsto_add_atTop_iff_nat 1).mpr tendsto_natCast_atTop_atTop))
    simpa only [Pi.inv_apply, mul_zero] using hQB.mul htop.inv_tendsto_atTop
  · obtain ⟨_, hc_pos, hc_le⟩ := exists_pos_le_caseOneRatioS hs_pos.le hst
    have hσ_lim : Tendsto (caseOneRatioS s t) atTop (𝓝 (t / s - 1)) :=
      (tendsto_min_natCast_succ (t / s - 1)).congr fun m ↦
        (caseOneRatioS_of_ne_zero hs_pos.ne' t m).symm
    have hpB_lim : Tendsto (fun m : ℕ ↦ p (m + 1) / B (m + 1)) atTop (𝓝 (t / s - 1)) :=
      (tendsto_cast_floor_add_one_div (fun m ↦ hc_pos.le.trans (hc_le m)) hB_succ_pos
        ((tendsto_add_atTop_iff_nat 1).mpr (tendsto_cast_sum_range_atTop hu)) hσ_lim).congr
        fun m ↦ by dsimp only [p, B]; rw [caseOneSeqP_succ]
    have hadd : Tendsto (fun m : ℕ ↦ 1 + p (m + 1) / B (m + 1)) atTop (𝓝 (t / s)) := by
      simpa only [add_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).add hpB_lim
    have hprod := hQB.mul (hadd.inv₀ (div_pos ht0 hs_pos).ne')
    have hval : t * (t / s)⁻¹ = s := by field_simp [ht0.ne', hs_pos.ne']
    rwa [hval] at hprod

/-! ### Packaged block-ratio existence theorems -/

/-- For any strictly separated parameters `0 ≤ s < t ≤ 1`, there exist positive integer stretch
sequences `p, q : ℕ → ℕ` diverging to `∞` whose shifted and unshifted cumulative `q`-fractions
converge to `s` and `t`, respectively, and whose cumulative block lengths grow superlinearly. -/
theorem exists_tendsto_atTop_seq_block_ratio_limits {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t)
    (ht1 : t ≤ 1) :
    ∃ p q : ℕ → ℕ, (∀ n : ℕ, 1 ≤ p n) ∧ (∀ n : ℕ, 1 ≤ q n) ∧
      Tendsto p atTop atTop ∧ Tendsto q atTop atTop ∧
      Tendsto (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, q i : ℕ) : ℝ) /
        (((∑ i ∈ Finset.range n, (p i + q i) : ℕ) : ℝ) + (p n : ℝ))) atTop (𝓝 s) ∧
      Tendsto (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, q i : ℕ) : ℝ) /
        ((∑ i ∈ Finset.range n, (p i + q i) : ℕ) : ℝ)) atTop (𝓝 t) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) /
        ((∑ i ∈ Finset.range n, (p i + q i) : ℕ) : ℝ)) atTop (𝓝 0) :=
  ⟨caseOneSeqP s t, caseOneSeqQ s t, one_le_caseOneSeqP s t, one_le_caseOneSeqQ s t,
    tendsto_caseOneSeqP_atTop hs0 hst, tendsto_caseOneSeqQ_atTop hs0 hst ht1,
    tendsto_sum_caseOneSeqQ_div_sum_add_caseOneSeqP hs0 hst ht1,
    tendsto_sum_caseOneSeqQ_div_sum hs0 hst ht1,
    tendsto_natCast_div_sum_caseOneSeq hs0 hst⟩

/-- For any parameters `0 ≤ s ≤ t ≤ 1`, there exist positive integer stretch sequences
`p, q : ℕ → ℕ` whose shifted and unshifted cumulative `q`-fractions converge to `s` and `t`,
respectively, and whose cumulative block lengths grow superlinearly. -/
theorem exists_pos_seq_block_ratio_limits {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    ∃ p q : ℕ → ℕ, (∀ n : ℕ, 1 ≤ p n) ∧ (∀ n : ℕ, 1 ≤ q n) ∧
      Tendsto (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, q i : ℕ) : ℝ) /
        (((∑ i ∈ Finset.range n, (p i + q i) : ℕ) : ℝ) + (p n : ℝ))) atTop (𝓝 s) ∧
      Tendsto (fun n : ℕ ↦ ((∑ i ∈ Finset.range n, q i : ℕ) : ℝ) /
        ((∑ i ∈ Finset.range n, (p i + q i) : ℕ) : ℝ)) atTop (𝓝 t) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) /
        ((∑ i ∈ Finset.range n, (p i + q i) : ℕ) : ℝ)) atTop (𝓝 0) := by
  rcases hst.lt_or_eq with hlt | rfl
  · obtain ⟨p, q, hp, hq, -, -, hs_lim, ht_lim, h0_lim⟩ :=
      exists_tendsto_atTop_seq_block_ratio_limits hs0 hlt ht1
    exact ⟨p, q, hp, hq, hs_lim, ht_lim, h0_lim⟩
  · exact ⟨caseTwoSeqP s, caseTwoSeqQ s, one_le_caseTwoSeqP s, one_le_caseTwoSeqQ s,
      tendsto_sum_caseTwoSeqQ_div_sum_add_caseTwoSeqP hs0 ht1,
      tendsto_sum_caseTwoSeqQ_div_sum hs0 ht1,
      tendsto_natCast_div_sum_caseTwoSeq s⟩

end MovingHole
