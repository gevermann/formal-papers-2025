module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johanna Elena Schmitz, Jens Zentgraf, Sven
   Rahmann, "Blocked Bloom Filters with Choices", arXiv:2501.18977,
   https://arxiv.org/abs/2501.18977, DOI: https://doi.org/10.4230/LIPIcs.SEA.2025.25. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2501_18977.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blocked Bloom Filters with Choices: Insertion Cost Functions

Mathematical properties of the three block-selection cost functions introduced in Section 3.2 and
Appendix A of *Blocked Bloom Filters with Choices* (`arXiv:2501.18977`, `eq:cost:mix`,
`eq:cost:la`, `eq:cost:exp`, `eq:cost:exp:again`):

* Mixed FPR / new-bits cost `mixedCost k σ j a = σ * k * (j / 256)^k + a`;
* Lookahead cost `lookaheadCost k μ j a = k * ((j + μ k) / 256)^k + a`;
* Exponential cost `expCost k β j a = β^(j / 128) + a / k` and golden-ratio instantiation
  `goldenExpCost` with `β = (1 + √5) / 2`.

## Main results

* `mixedCostGen_512_eq_mixedCost`, `mixedCost_at_half_load`: algebraic simplification of Eq. (5)
  (`main.tex:622`) and target-load calibration at `j = 256` (`main.tex:626`).
* `lookaheadCost_explicit`, `mixedCost_one_le_lookaheadCost`,
  `mixedCost_one_lt_lookaheadCost`: Eq. (6) formula and domination over mixed cost
  (`main.tex:632,635`).
* `expCost_at_quarter_load`, `expCost_strictMono_j`, `expCost_strictConvexOn_j`,
  `expCost_marginal_increase`, `expCost_marginal_strictMono`: calibration at load `1/4`
  (`j = 128`), strict monotonicity, strict convexity, and exponentially increasing marginal load
  penalty (`main.tex:332,336,638-644`).
* `goldenExpCost_at_quarter_load`, `goldenExpCost_at_half_load`,
  `goldenRatio_approx`: golden-ratio cost evaluation (`main.tex:416,722-723`).
* `expCost_prefer_dominated_block`: Pareto-dominating block choice guarantee under `blowChocInsert`.
-/

public section

namespace Papers.arxiv_2501_18977

/-! ### Mixed cost function (Appendix A, `eq:cost:mix`, `main.tex:622-626`) -/

/-- For general block size `B > 0`, the ratio `(j / B)^k / (1 / 2)^k` simplifies to
`(2 * j / B)^k`. -/
theorem mixedCostGen_eq_scaled {B : ℕ} (hB : 0 < B) (k : ℕ) (σ j a : ℝ) :
    mixedCostGen B k σ j a = σ * (k : ℝ) * (2 * j / (B : ℝ)) ^ k + a := by
  have hB' : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  rw [mixedCostGen_eq, ← div_pow]
  congr 2
  field_simp [hB']

/-- Algebraic identity in Eq. (5) (`eq:cost:mix`, `main.tex:622`): for 512-bit blocks,
`σ k · (j / 512)^k / (1 / 2)^k + a = σ k · (j / 256)^k + a`. -/
theorem mixedCostGen_512_eq_mixedCost (k : ℕ) (σ j a : ℝ) :
    mixedCostGen 512 k σ j a = mixedCost k σ j a := by
  rw [mixedCostGen_eq_scaled (by norm_num), mixedCost_eq]
  have h256 : (2 * j / (512 : ℕ)) = j / 256 := by norm_num; ring
  rw [h256]

/-- Calibration at target load `1/2` (`j = 256` set bits out of `512`) with `σ = 1`
(`main.tex:626`): the FPR term equals `k`, matching the maximum possible value of `a ≤ k`. -/
theorem mixedCost_at_half_load (k : ℕ) (a : ℝ) :
    mixedCost k 1 256 a = (k : ℝ) + a := by
  rw [mixedCost_eq]
  norm_num

/-- At an empty target block (`j = 0`, `k ≥ 1`), the FPR term vanishes and `mixedCost` equals `a`
(`main.tex:625`). -/
theorem mixedCost_at_zero_load {k : ℕ} (hk : 0 < k) (σ a : ℝ) :
    mixedCost k σ 0 a = a := by
  rw [mixedCost_eq, zero_div, zero_pow hk.ne', mul_zero, zero_add]

/-- Monotonicity of `mixedCost` in `j ≥ 0` and `a` for nonnegative weight `σ ≥ 0`. -/
theorem mixedCost_mono {k : ℕ} {σ j₁ j₂ a₁ a₂ : ℝ} (hσ : 0 ≤ σ) (hj₁ : 0 ≤ j₁) (hj : j₁ ≤ j₂)
    (ha : a₁ ≤ a₂) : mixedCost k σ j₁ a₁ ≤ mixedCost k σ j₂ a₂ := by
  rw [mixedCost_eq, mixedCost_eq]
  have hpow : (j₁ / 256) ^ k ≤ (j₂ / 256) ^ k :=
    pow_le_pow_left₀ (by linarith) (by linarith) k
  have hmul : σ * (k : ℝ) * (j₁ / 256) ^ k ≤ σ * (k : ℝ) * (j₂ / 256) ^ k :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  linarith

/-- Strict monotonicity of `mixedCost` in `j ≥ 0` when `σ > 0` and `k > 0`. -/
theorem mixedCost_strictMono_j {k : ℕ} (hk : 0 < k) {σ j₁ j₂ : ℝ} (hσ : 0 < σ) (hj₁ : 0 ≤ j₁)
    (hj : j₁ < j₂) (a : ℝ) : mixedCost k σ j₁ a < mixedCost k σ j₂ a := by
  rw [mixedCost_eq, mixedCost_eq]
  have hpow : (j₁ / 256) ^ k < (j₂ / 256) ^ k :=
    pow_lt_pow_left₀ (by linarith) (by linarith) hk.ne'
  have hsk : 0 < σ * (k : ℝ) := by positivity
  linarith [mul_lt_mul_of_pos_left hpow hsk]

/-! ### Lookahead cost function (Appendix A, `eq:cost:la`, `main.tex:632-635`) -/

/-- Explicit formula of Eq. (6) (`eq:cost:la`, `main.tex:632`):
`cost^{LA}_μ(j, a) = k · ((j + μ k) / 256)^k + a`. -/
theorem lookaheadCost_explicit (k : ℕ) (μ j a : ℝ) :
    lookaheadCost k μ j a = (k : ℝ) * ((j + μ * (k : ℝ)) / 256) ^ k + a := by
  rw [lookaheadCost_eq, mixedCost_eq, one_mul]

/-- For nonnegative lookahead `μ ≥ 0` and `j ≥ 0`, `lookaheadCost` dominates `mixedCost` at
`σ = 1` (`main.tex:629,635`). -/
theorem mixedCost_one_le_lookaheadCost (k : ℕ) {μ j : ℝ} (hμ : 0 ≤ μ) (hj : 0 ≤ j) (a : ℝ) :
    mixedCost k 1 j a ≤ lookaheadCost k μ j a := by
  rw [lookaheadCost_eq]
  exact mixedCost_mono zero_le_one hj (by nlinarith [Nat.cast_nonneg (α := ℝ) k]) le_rfl

/-- For strictly positive lookahead `μ > 0` and `k ≥ 1`, `lookaheadCost` strictly exceeds
`mixedCost` at `σ = 1` (`main.tex:635`). -/
theorem mixedCost_one_lt_lookaheadCost {k : ℕ} (hk : 0 < k) {μ j : ℝ} (hμ : 0 < μ) (hj : 0 ≤ j)
    (a : ℝ) : mixedCost k 1 j a < lookaheadCost k μ j a := by
  rw [lookaheadCost_eq]
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact mixedCost_strictMono_j hk zero_lt_one hj (by nlinarith) a

/-- Monotonicity of `lookaheadCost` in `j ≥ 0`, `a`, and lookahead `μ ≥ 0`. -/
theorem lookaheadCost_mono {k : ℕ} {μ₁ μ₂ j₁ j₂ a₁ a₂ : ℝ} (hμ₁ : 0 ≤ μ₁) (hμ : μ₁ ≤ μ₂)
    (hj₁ : 0 ≤ j₁) (hj : j₁ ≤ j₂) (ha : a₁ ≤ a₂) :
    lookaheadCost k μ₁ j₁ a₁ ≤ lookaheadCost k μ₂ j₂ a₂ := by
  rw [lookaheadCost_eq, lookaheadCost_eq]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact mixedCost_mono zero_le_one (by nlinarith) (by nlinarith) ha

/-! ### Exponential cost function & golden ratio (Section 3.2 & Appendix A, `eq:cost:exp`) -/

/-- Calibration at load `1/4` (`j = 128` set bits out of `512`; Appendix A, `main.tex:644`):
the load term equals `β` and the new-bits term equals `a / k`. -/
theorem expCost_at_quarter_load (k : ℕ) (β a : ℝ) :
    expCost k β 128 a = β + a / (k : ℝ) := by
  rw [expCost_eq]
  norm_num

/-- At zero set bits (`j = 0`), `expCost` equals `1 + a / k` (`main.tex:333,336`). -/
theorem expCost_at_zero_load (k : ℕ) (β a : ℝ) :
    expCost k β 0 a = 1 + a / (k : ℝ) := by
  rw [expCost_eq, zero_div, Real.rpow_zero]

/-- Strict monotonicity of `expCost` in total bits `j` whenever `β > 1` (`main.tex:638`). -/
theorem expCost_strictMono_j (k : ℕ) {β j₁ j₂ : ℝ} (hβ : 1 < β) (hj : j₁ < j₂) (a : ℝ) :
    expCost k β j₁ a < expCost k β j₂ a := by
  rw [expCost_eq, expCost_eq]
  have hlt : β ^ (j₁ / 128) < β ^ (j₂ / 128) :=
    Real.rpow_lt_rpow_of_exponent_lt hβ (by linarith)
  linarith

/-- Strict monotonicity of `expCost` in newly set bits `a` whenever `k > 0`. -/
theorem expCost_strictMono_a {k : ℕ} (hk : 0 < k) (β j : ℝ) {a₁ a₂ : ℝ} (ha : a₁ < a₂) :
    expCost k β j a₁ < expCost k β j a₂ := by
  rw [expCost_eq, expCost_eq]
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  linarith [div_lt_div_of_pos_right ha hk']

/-- Weak monotonicity of `expCost` in both `j` and `a` whenever `β ≥ 1` and `k > 0`. -/
theorem expCost_mono {k : ℕ} (hk : 0 < k) {β j₁ j₂ a₁ a₂ : ℝ} (hβ : 1 ≤ β) (hj : j₁ ≤ j₂)
    (ha : a₁ ≤ a₂) : expCost k β j₁ a₁ ≤ expCost k β j₂ a₂ := by
  rw [expCost_eq, expCost_eq]
  have hpow : β ^ (j₁ / 128) ≤ β ^ (j₂ / 128) :=
    Real.rpow_le_rpow_of_exponent_le hβ (by linarith)
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  linarith [div_le_div_of_nonneg_right ha hk'.le]

/-- For `β > 1`, `j ↦ expCost k β j a` is strictly convex on `ℝ`, formalizing the increasingly steep
penalty on heavily loaded blocks (Section 3.2, `main.tex:332`; Appendix A, `main.tex:638`). -/
theorem expCost_strictConvexOn_j (k : ℕ) {β : ℝ} (hβ : 1 < β) (a : ℝ) :
    StrictConvexOn ℝ Set.univ (fun j : ℝ => expCost k β j a) := by
  have hβpos : 0 < β := by linarith
  have hlog : 0 < Real.log β := Real.log_pos hβ
  have hc : (0 : ℝ) < Real.log β / 128 := by positivity
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy u v hu hv huv
  simp only [expCost_eq, smul_eq_mul]
  have hexp : StrictConvexOn ℝ Set.univ Real.exp := strictConvexOn_exp
  have hne : x * (Real.log β / 128) ≠ y * (Real.log β / 128) := by
    intro heq
    exact hxy (mul_right_cancel₀ hc.ne' heq)
  have hlt := hexp.2 (Set.mem_univ (x * (Real.log β / 128)))
    (Set.mem_univ (y * (Real.log β / 128))) hne hu hv huv
  simp only [smul_eq_mul] at hlt
  have hrpow : ∀ t : ℝ, β ^ (t / 128) = Real.exp (t * (Real.log β / 128)) := by
    intro t
    rw [Real.rpow_def_of_pos hβpos]
    congr 1
    ring
  rw [hrpow (u * x + v * y), hrpow x, hrpow y]
  have hlin : (u * x + v * y) * (Real.log β / 128) =
      u * (x * (Real.log β / 128)) + v * (y * (Real.log β / 128)) := by ring
  rw [hlin]
  have ha_eq : a / (k : ℝ) = u * (a / (k : ℝ)) + v * (a / (k : ℝ)) := by
    calc a / (k : ℝ) = (u + v) * (a / (k : ℝ)) := by rw [huv, one_mul]
      _ = u * (a / (k : ℝ)) + v * (a / (k : ℝ)) := by ring
  linarith

/-- Exact marginal cost of adding one total set bit to a block under `expCost`:
`expCost k β (j + 1) a - expCost k β j a = β^(j / 128) * (β^(1 / 128) - 1)`. -/
theorem expCost_marginal_increase (k : ℕ) {β : ℝ} (hβ : 0 < β) (j a : ℝ) :
    expCost k β (j + 1) a - expCost k β j a =
      β ^ (j / 128) * (β ^ (1 / 128 : ℝ) - 1) := by
  rw [expCost_eq, expCost_eq]
  have hadd : (j + 1) / 128 = j / 128 + 1 / 128 := by ring
  rw [hadd, Real.rpow_add hβ]
  ring

/-- For `β > 1`, the marginal cost of one additional total bit is strictly positive and strictly
increasing in `j` (`main.tex:332,638`). -/
theorem expCost_marginal_strictMono (k : ℕ) {β j₁ j₂ : ℝ} (hβ : 1 < β) (hj : j₁ < j₂) (a : ℝ) :
    0 < expCost k β (j₁ + 1) a - expCost k β j₁ a ∧
      expCost k β (j₁ + 1) a - expCost k β j₁ a <
        expCost k β (j₂ + 1) a - expCost k β j₂ a := by
  have hβpos : 0 < β := by linarith
  rw [expCost_marginal_increase k hβpos j₁ a, expCost_marginal_increase k hβpos j₂ a]
  have hfactor : 0 < β ^ (1 / 128 : ℝ) - 1 := by
    have hgt : (1 : ℝ) < β ^ (1 / 128 : ℝ) := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt hβ (show (0 : ℝ) < 1 / 128 by norm_num)
    linarith
  have hpowpos : 0 < β ^ (j₁ / 128) := Real.rpow_pos_of_pos hβpos _
  have hpowlt : β ^ (j₁ / 128) < β ^ (j₂ / 128) :=
    Real.rpow_lt_rpow_of_exponent_lt hβ (by linarith)
  exact ⟨mul_pos hpowpos hfactor, mul_lt_mul_of_pos_right hpowlt hfactor⟩

/-- Numerical bracket for the golden ratio base `β = (1 + √5) / 2` cited in Appendix C
(`main.tex:722`: "β ≈ 1.6 or the golden ratio β ≈ (1 + √5)/2"). -/
theorem goldenRatio_approx :
    (1.61 : ℝ) < Real.goldenRatio ∧ Real.goldenRatio < (1.62 : ℝ) := by
  rw [Real.goldenRatio]
  have hlo : (2.22 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hhi : Real.sqrt 5 < (2.24 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

/-- Evaluation of the golden-ratio exponential cost at load `1/4` (`j = 128`). -/
theorem goldenExpCost_at_quarter_load (k : ℕ) (a : ℝ) :
    goldenExpCost k 128 a = Real.goldenRatio + a / (k : ℝ) := by
  rw [goldenExpCost_eq]
  exact expCost_at_quarter_load k Real.goldenRatio a

/-- Evaluation of the golden-ratio exponential cost at target load `1/2` (`j = 256`):
using `φ^2 = φ + 1`, the load penalty equals `φ + 1`. -/
theorem goldenExpCost_at_half_load (k : ℕ) (a : ℝ) :
    goldenExpCost k 256 a = Real.goldenRatio + 1 + a / (k : ℝ) := by
  rw [goldenExpCost_eq, expCost_eq]
  have h256 : (256 : ℝ) / 128 = (2 : ℕ) := by norm_num
  rw [h256, Real.rpow_natCast, Real.goldenRatio_sq]

/-- Pareto dominance for block selection: in a 2-choice BlowChoc filter using `expCost` with
`β > 1` and `k > 0`, if candidate block `0` has at most as many post-insertion bits and at most
as many newly set bits as candidate block `1`, then `chooseMinCostBlock` selects block `0`. -/
theorem expCost_chooseMinCostBlock_zero_of_dominated {U : Type*} {M B k : ℕ}
    (cfg : BlowChocConfig U M B 2) (hk : 0 < k) {β : ℝ} (hβ : 1 ≤ β)
    (st : BlowChocState M B) (x : U)
    (hj : totalBitsAfter (st.blocks (cfg.blockHash 0 x)) (cfg.bitSet x) ≤
      totalBitsAfter (st.blocks (cfg.blockHash 1 x)) (cfg.bitSet x))
    (ha : newBitsCount (st.blocks (cfg.blockHash 0 x)) (cfg.bitSet x) ≤
      newBitsCount (st.blocks (cfg.blockHash 1 x)) (cfg.bitSet x)) :
    chooseMinCostBlock cfg (fun j a => expCost k β (j : ℝ) (a : ℝ)) (by omega) st x = 0 := by
  apply chooseMinCostBlock_eq_zero_of_le
  intro i
  fin_cases i
  · exact le_rfl
  · exact expCost_mono hk hβ (Nat.cast_le.mpr hj) (Nat.cast_le.mpr ha)

end Papers.arxiv_2501_18977
