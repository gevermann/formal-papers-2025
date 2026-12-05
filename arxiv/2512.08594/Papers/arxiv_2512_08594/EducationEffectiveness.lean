module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Verhulst, "A conceptual model for
   growth by Capital-Education investments", arXiv:2512.08594v1 (2025-12-09),
   https://arxiv.org/abs/2512.08594v1. Original paper copyright (c) 2025 Ferdinand Verhulst,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2512_08594.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2512_08594.BasicModel

/-!
# Effectiveness of Education and Benchmark Comparative Statics (`arXiv:2512.08594v1`)

Comparative statics, elasticity derivatives, trajectory monotonicity in `α`, benchmark rational
enclosures, and numerical table verification for the interior equilibrium of Ferdinand Verhulst,
*A conceptual model for growth by Capital-Education investments* (`arXiv:2512.08594v1`,
`Econmodel.tex`, 2025-12-09), formalized under standard Lean axioms.

## Main declarations

1. **Comparative statics in education investment and obsolescence rates**:
   - `Papers.arxiv_2512_08594.equilCapital_strictMono_sR`,
     `Papers.arxiv_2512_08594.equilEducation_strictMono_sR`,
     `Papers.arxiv_2512_08594.equilOutput_strictMono_sR`.
   - `Papers.arxiv_2512_08594.equilCapital_benchmark_sR_chain`,
     `Papers.arxiv_2512_08594.equilEducation_benchmark_sR_chain`,
     `Papers.arxiv_2512_08594.equilOutput_benchmark_sR_chain`.
   - `Papers.arxiv_2512_08594.equilCapital_strictAnti_deltaR`,
     `Papers.arxiv_2512_08594.equilEducation_strictAnti_deltaR`,
     `Papers.arxiv_2512_08594.equilOutput_strictAnti_deltaR`.
2. **Elasticity sensitivity with respect to education exponent `α`**:
   - `Papers.arxiv_2512_08594.hasDerivAt_cobbDouglasOutput_alpha`,
     `Papers.arxiv_2512_08594.deriv_cobbDouglasOutput_alpha_pos_iff`,
     `Papers.arxiv_2512_08594.deriv_cobbDouglasOutput_alpha_neg_iff`.
   - `Papers.arxiv_2512_08594.hasDerivAt_equilOutput_alpha`,
     `Papers.arxiv_2512_08594.deriv_equilOutput_alpha_pos_iff`,
     `Papers.arxiv_2512_08594.deriv_equilOutput_alpha_neg_iff`.
   - `Papers.arxiv_2512_08594.cobbDouglasOutput_lt_of_alpha_lt_along_trajectory`,
     `Papers.arxiv_2512_08594.exists_trajectories_alpha_reversal_of_init_gt_one`.
3. **Benchmark ninth-power identities, equilibrium enclosures, and obsolescence table**:
   - `Papers.arxiv_2512_08594.equilCapital_benchmark_pow_nine`,
     `Papers.arxiv_2512_08594.equilEducation_benchmark_pow_nine`,
     `Papers.arxiv_2512_08594.equilOutput_benchmark_pow_nine`.
   - `Papers.arxiv_2512_08594.equilCapital_benchmark_bounds`,
     `Papers.arxiv_2512_08594.equilEducation_benchmark_bounds`,
     `Papers.arxiv_2512_08594.equilOutput_benchmark_bounds`,
     `Papers.arxiv_2512_08594.benchmark_standing_and_not_isBasicEquilibrium_captionPoint`.
   - `Papers.arxiv_2512_08594.equilOutput_benchmark_deltaR_chain`,
     `Papers.arxiv_2512_08594.equilOutput_benchmark_deltaR_table`.

## Source correspondence

Corresponds to `arXiv:2512.08594v1` (`Econmodel.tex`, 2025-12-09):
* Figure 1 (`\label{fig1}`, lines 205–214): `equilCapital_benchmark_bounds`,
  `equilEducation_benchmark_bounds`, `equilOutput_benchmark_bounds`,
  `benchmark_standing_and_not_isBasicEquilibrium_captionPoint`.
* Figure 2 (`\label{fig2}`, lines 255–269, 316–320): `equilCapital_strictMono_sR`,
  `equilEducation_strictMono_sR`, `equilOutput_strictMono_sR`,
  `equilOutput_benchmark_sR_chain`.
* Subsection 2.1 (`\label{sec4b}`, lines 321–363) and Eq. `(12)` (`\label{effectdr}`,
  lines 358–361): `equilOutput_strictAnti_deltaR`, `hasDerivAt_cobbDouglasOutput_alpha`,
  `deriv_cobbDouglasOutput_alpha_pos_iff`, `deriv_equilOutput_alpha_pos_iff`,
  `cobbDouglasOutput_lt_of_alpha_lt_along_trajectory`,
  `exists_trajectories_alpha_reversal_of_init_gt_one`,
  `equilOutput_benchmark_deltaR_chain`, `equilOutput_benchmark_deltaR_table`.

## Formalization Notes

1. In Figure 1 (`\label{fig1}`, lines 211–212 of `Econmodel.tex`), for the benchmark parameters
   `s_r = 0.1, δ_r = 0.25, s_k = 0.4, δ_k = 0.15, α = 0.2, β = 0.35`, the caption prints the
   equilibrium as `(K, E) = (0.38, 0.57)` with a decimal shift in `K`: the exact equilibrium
   satisfies `K₀ ∈ (3.80, 3.81)` and `E₀ ∈ (0.57, 0.58)` (`equilCapital_benchmark_bounds`,
   `equilEducation_benchmark_bounds`), while `(0.38, 0.57)` is proved not to be an equilibrium in
   `benchmark_standing_and_not_isBasicEquilibrium_captionPoint`.
2. In Subsection 2.1 (`\label{sec4b}`, lines 349–352), the prose states that choosing parameters
   so that initially `dY / dα > 0` (`1 < E(0)`) guarantees growth of `Y(t)` with `α`. Initial
   positivity `1 < E(0)` alone does not prevent `E(t)` from entering `(0, 1)` when `E₀ < 1`
   (`exists_trajectories_alpha_reversal_of_init_gt_one`); maintaining `1 < E(t)` along the lower
   trajectory guarantees `Y_α₁(t) < Y_α₂(t)` for all `t ≥ 0`
   (`cobbDouglasOutput_lt_of_alpha_lt_along_trajectory`), and `1 < E₀` characterizes local
   growth of long-run output `Y₀` with `α` (`deriv_equilOutput_alpha_pos_iff`). See
   `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_08594

/-! ### 1. Closed-form helper and comparative statics in `s_r` and `δ_r` -/

private theorem equilOutput_eq_closedForm {α β sK δK sR δR : ℝ}
    (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) :
    equilOutput α β sK δK sR δR =
      ((sR / δR) ^ α * (sK / δK) ^ β) ^ ((1 - α - β)⁻¹) := by
  have hqR : 0 < sR / δR := div_pos hsR hδR
  have hqK : 0 < sK / δK := div_pos hsK hδK
  set qR := sR / δR
  set qK := sK / δK
  set c := (1 - α - β)⁻¹
  have hE_base : 0 ≤ qR ^ (1 - β) * qK ^ β :=
    mul_nonneg (Real.rpow_nonneg hqR.le _) (Real.rpow_nonneg hqK.le _)
  have hK_base : 0 ≤ qR ^ α * qK ^ (1 - α) :=
    mul_nonneg (Real.rpow_nonneg hqR.le _) (Real.rpow_nonneg hqK.le _)
  rw [equilOutput_def, cobbDouglasOutput_def, equilEducation_def, equilCapital_def]
  rw [← Real.rpow_mul hE_base, ← Real.rpow_mul hK_base]
  rw [Real.mul_rpow (Real.rpow_nonneg hqR.le _) (Real.rpow_nonneg hqK.le _)]
  rw [Real.mul_rpow (Real.rpow_nonneg hqR.le _) (Real.rpow_nonneg hqK.le _)]
  rw [← Real.rpow_mul hqR.le, ← Real.rpow_mul hqK.le,
    ← Real.rpow_mul hqR.le, ← Real.rpow_mul hqK.le]
  have hmul :
      qR ^ ((1 - β) * (c * α)) * qK ^ (β * (c * α)) *
        (qR ^ (α * (c * β)) * qK ^ ((1 - α) * (c * β))) =
      (qR ^ ((1 - β) * (c * α)) * qR ^ (α * (c * β))) *
        (qK ^ (β * (c * α)) * qK ^ ((1 - α) * (c * β))) := by ring
  rw [hmul, ← Real.rpow_add hqR, ← Real.rpow_add hqK]
  have hexp1 : (1 - β) * (c * α) + α * (c * β) = α * c := by ring
  have hexp2 : β * (c * α) + (1 - α) * (c * β) = β * c := by ring
  rw [hexp1, hexp2, Real.rpow_mul hqR.le, Real.rpow_mul hqK.le,
    ← Real.mul_rpow (Real.rpow_nonneg hqR.le _) (Real.rpow_nonneg hqK.le _)]

private theorem rpow_mul_rpow_lt_of_ratio_lt {q₁ q₂ qK p₁ p₂ c : ℝ}
    (hq₁ : 0 < q₁) (hq : q₁ < q₂) (hqK : 0 < qK) (hp₁ : 0 < p₁) (hc : 0 < c) :
    (q₁ ^ p₁ * qK ^ p₂) ^ c < (q₂ ^ p₁ * qK ^ p₂) ^ c := by
  have hpow : q₁ ^ p₁ < q₂ ^ p₁ := Real.rpow_lt_rpow hq₁.le hq hp₁
  have hmul : q₁ ^ p₁ * qK ^ p₂ < q₂ ^ p₁ * qK ^ p₂ :=
    mul_lt_mul_of_pos_right hpow (Real.rpow_pos_of_pos hqK p₂)
  exact Real.rpow_lt_rpow
    (mul_nonneg (Real.rpow_nonneg hq₁.le p₁) (Real.rpow_nonneg hqK.le p₂)) hmul hc

/-- Increasing the education investment fraction `s_r` strictly increases the equilibrium
capital stock `K₀` under diminishing total returns `α + β < 1` and `α > 0`. -/
theorem equilCapital_strictMono_sR {α β sK δK δR sR₁ sR₂ : ℝ}
    (hα : 0 < α) (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR)
    (hsR₁ : 0 < sR₁) (hsR : sR₁ < sR₂) :
    equilCapital α β sK δK sR₁ δR < equilCapital α β sK δK sR₂ δR := by
  rw [equilCapital_def, equilCapital_def]
  exact rpow_mul_rpow_lt_of_ratio_lt (div_pos hsR₁ hδR) (div_lt_div_of_pos_right hsR hδR)
    (div_pos hsK hδK) hα (inv_pos.mpr (by linarith))

/-- Increasing the education investment fraction `s_r` strictly increases the equilibrium
education level `E₀` under diminishing total returns `α + β < 1` and `α > 0`. -/
theorem equilEducation_strictMono_sR {α β sK δK δR sR₁ sR₂ : ℝ}
    (hα : 0 < α) (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK) (hδR : 0 < δR)
    (hsR₁ : 0 < sR₁) (hsR : sR₁ < sR₂) :
    equilEducation α β sK δK sR₁ δR < equilEducation α β sK δK sR₂ δR := by
  rw [equilEducation_def, equilEducation_def]
  exact rpow_mul_rpow_lt_of_ratio_lt (div_pos hsR₁ hδR) (div_lt_div_of_pos_right hsR hδR)
    (div_pos hsK hδK) (by linarith) (inv_pos.mpr (by linarith))

/-- Increasing the education investment fraction `s_r` strictly increases the equilibrium
National Product `Y₀` under positive elasticities `α > 0, β > 0` and `α + β < 1`. -/
theorem equilOutput_strictMono_sR {α β sK δK δR sR₁ sR₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK)
    (hδR : 0 < δR) (hsR₁ : 0 < sR₁) (hsR : sR₁ < sR₂) :
    equilOutput α β sK δK sR₁ δR < equilOutput α β sK δK sR₂ δR := by
  rw [equilOutput_def, equilOutput_def, cobbDouglasOutput_def, cobbDouglasOutput_def]
  have hEpos : 0 < equilEducation α β sK δK sR₁ δR := equilEducation_pos hsK hδK hsR₁ hδR
  have hKpos : 0 < equilCapital α β sK δK sR₁ δR := equilCapital_pos hsK hδK hsR₁ hδR
  have hE := equilEducation_strictMono_sR hα hαβ hsK hδK hδR hsR₁ hsR
  have hK := equilCapital_strictMono_sR hα hαβ hsK hδK hδR hsR₁ hsR
  exact mul_lt_mul'' (Real.rpow_lt_rpow hEpos.le hE hα) (Real.rpow_lt_rpow hKpos.le hK hβ)
    (Real.rpow_nonneg hEpos.le α) (Real.rpow_nonneg hKpos.le β)

private theorem benchmark_pos_aux :
    0 < benchmarkAlpha ∧ 0 < benchmarkBeta ∧ benchmarkAlpha + benchmarkBeta < 1 ∧
      0 < benchmarkSK ∧ 0 < benchmarkDeltaK ∧ 0 < benchmarkSR ∧ 0 < benchmarkDeltaR := by
  rw [benchmarkAlpha_def, benchmarkBeta_def, benchmarkSK_def, benchmarkDeltaK_def,
    benchmarkSR_def, benchmarkDeltaR_def]
  norm_num

/-- Benchmark strict ordering of equilibrium capital `K₀` across education investment ratios
`5 / 100 < 10 / 100 < 15 / 100`. -/
theorem equilCapital_benchmark_sR_chain :
    equilCapital benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        (5 / 100) benchmarkDeltaR <
      equilCapital benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        (10 / 100) benchmarkDeltaR ∧
    equilCapital benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        (10 / 100) benchmarkDeltaR <
      equilCapital benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        (15 / 100) benchmarkDeltaR := by
  obtain ⟨hα, _, hαβ, hsK, hδK, _, hδR⟩ := benchmark_pos_aux
  exact ⟨equilCapital_strictMono_sR hα hαβ hsK hδK hδR (by norm_num) (by norm_num),
    equilCapital_strictMono_sR hα hαβ hsK hδK hδR (by norm_num) (by norm_num)⟩

/-- Benchmark strict ordering of equilibrium education `E₀` across education investment ratios
`5 / 100 < 10 / 100 < 15 / 100`. -/
theorem equilEducation_benchmark_sR_chain :
    equilEducation benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        (5 / 100) benchmarkDeltaR <
      equilEducation benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        (10 / 100) benchmarkDeltaR ∧
    equilEducation benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        (10 / 100) benchmarkDeltaR <
      equilEducation benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        (15 / 100) benchmarkDeltaR := by
  obtain ⟨hα, _, hαβ, hsK, hδK, _, hδR⟩ := benchmark_pos_aux
  exact ⟨equilEducation_strictMono_sR hα hαβ hsK hδK hδR (by norm_num) (by norm_num),
    equilEducation_strictMono_sR hα hαβ hsK hδK hδR (by norm_num) (by norm_num)⟩

/-- Benchmark strict ordering of equilibrium National Product `Y₀` across education investment
ratios `5 / 100 < 10 / 100 < 15 / 100`. -/
theorem equilOutput_benchmark_sR_chain :
    equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        (5 / 100) benchmarkDeltaR <
      equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        (10 / 100) benchmarkDeltaR ∧
    equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        (10 / 100) benchmarkDeltaR <
      equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        (15 / 100) benchmarkDeltaR := by
  obtain ⟨hα, hβ, hαβ, hsK, hδK, _, hδR⟩ := benchmark_pos_aux
  exact ⟨equilOutput_strictMono_sR hα hβ hαβ hsK hδK hδR (by norm_num) (by norm_num),
    equilOutput_strictMono_sR hα hβ hαβ hsK hδK hδR (by norm_num) (by norm_num)⟩

/-- Increasing the education obsolescence rate `δ_r` strictly decreases the equilibrium capital
stock `K₀` under `α > 0` and `α + β < 1`. -/
theorem equilCapital_strictAnti_deltaR {α β sK δK sR δR₁ δR₂ : ℝ}
    (hα : 0 < α) (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR)
    (hδR₁ : 0 < δR₁) (hδR : δR₁ < δR₂) :
    equilCapital α β sK δK sR δR₂ < equilCapital α β sK δK sR δR₁ := by
  rw [equilCapital_def, equilCapital_def]
  exact rpow_mul_rpow_lt_of_ratio_lt (div_pos hsR (hδR₁.trans hδR))
    (div_lt_div_of_pos_left hsR hδR₁ hδR) (div_pos hsK hδK) hα (inv_pos.mpr (by linarith))

/-- Increasing the education obsolescence rate `δ_r` strictly decreases the equilibrium education
level `E₀` under `α > 0` and `α + β < 1`. -/
theorem equilEducation_strictAnti_deltaR {α β sK δK sR δR₁ δR₂ : ℝ}
    (hα : 0 < α) (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR)
    (hδR₁ : 0 < δR₁) (hδR : δR₁ < δR₂) :
    equilEducation α β sK δK sR δR₂ < equilEducation α β sK δK sR δR₁ := by
  rw [equilEducation_def, equilEducation_def]
  exact rpow_mul_rpow_lt_of_ratio_lt (div_pos hsR (hδR₁.trans hδR))
    (div_lt_div_of_pos_left hsR hδR₁ hδR) (div_pos hsK hδK) (by linarith)
    (inv_pos.mpr (by linarith))

/-- Increasing the education obsolescence rate `δ_r` strictly decreases the equilibrium National
Product `Y₀` under `α > 0, β > 0`, and `α + β < 1`. -/
theorem equilOutput_strictAnti_deltaR {α β sK δK sR δR₁ δR₂ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK)
    (hsR : 0 < sR) (hδR₁ : 0 < δR₁) (hδR : δR₁ < δR₂) :
    equilOutput α β sK δK sR δR₂ < equilOutput α β sK δK sR δR₁ := by
  rw [equilOutput_def, equilOutput_def, cobbDouglasOutput_def, cobbDouglasOutput_def]
  have hδR₂ : 0 < δR₂ := hδR₁.trans hδR
  have hEpos : 0 < equilEducation α β sK δK sR δR₂ := equilEducation_pos hsK hδK hsR hδR₂
  have hKpos : 0 < equilCapital α β sK δK sR δR₂ := equilCapital_pos hsK hδK hsR hδR₂
  have hE := equilEducation_strictAnti_deltaR hα hαβ hsK hδK hsR hδR₁ hδR
  have hK := equilCapital_strictAnti_deltaR hα hαβ hsK hδK hsR hδR₁ hδR
  exact mul_lt_mul'' (Real.rpow_lt_rpow hEpos.le hE hα) (Real.rpow_lt_rpow hKpos.le hK hβ)
    (Real.rpow_nonneg hEpos.le α) (Real.rpow_nonneg hKpos.le β)

/-! ### 2. Sensitivity with respect to the education elasticity `α` -/

/-- Derivative of `cobbDouglasOutput α β E K` with respect to the education elasticity `α` for
`E > 0`. -/
theorem hasDerivAt_cobbDouglasOutput_alpha {E : ℝ} (hE : 0 < E) (α β K : ℝ) :
    HasDerivAt (fun a ↦ cobbDouglasOutput a β E K)
      (Real.log E * cobbDouglasOutput α β E K) α := by
  have hfun : (fun a ↦ cobbDouglasOutput a β E K) = fun a ↦ E ^ a * K ^ β :=
    funext fun a ↦ cobbDouglasOutput_def a β E K
  rw [hfun, cobbDouglasOutput_def]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    ((hasDerivAt_id α).const_rpow hE).mul_const (K ^ β)

/-- For `E > 0` and `K > 0`, the derivative `dY / dα` of Cobb–Douglas output is strictly positive
if and only if `1 < E`. -/
theorem deriv_cobbDouglasOutput_alpha_pos_iff {E K : ℝ} (hE : 0 < E) (hK : 0 < K) (α β : ℝ) :
    0 < deriv (fun a ↦ cobbDouglasOutput a β E K) α ↔ 1 < E := by
  rw [(hasDerivAt_cobbDouglasOutput_alpha hE α β K).deriv,
    mul_pos_iff_of_pos_right (cobbDouglasOutput_pos hE hK), Real.log_pos_iff hE.le]

/-- For `E > 0` and `K > 0`, the derivative `dY / dα` of Cobb–Douglas output is strictly negative
if and only if `E < 1`. -/
theorem deriv_cobbDouglasOutput_alpha_neg_iff {E K : ℝ} (hE : 0 < E) (hK : 0 < K) (α β : ℝ) :
    deriv (fun a ↦ cobbDouglasOutput a β E K) α < 0 ↔ E < 1 := by
  have hY : 0 < cobbDouglasOutput α β E K := cobbDouglasOutput_pos hE hK
  rw [(hasDerivAt_cobbDouglasOutput_alpha hE α β K).deriv, ← Real.log_neg_iff hE]
  exact ⟨fun h ↦ neg_of_mul_neg_left h hY.le, fun h ↦ mul_neg_of_neg_of_pos h hY⟩

/-- Derivative of the equilibrium National Product `equilOutput` with respect to the education
elasticity `α` under `α + β < 1` and positive rate parameters:
`dY₀ / dα = (log E₀ / (1 - α - β)) * Y₀`. -/
theorem hasDerivAt_equilOutput_alpha {α β sK δK sR δR : ℝ}
    (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) :
    HasDerivAt (fun a ↦ equilOutput a β sK δK sR δR)
      ((Real.log (equilEducation α β sK δK sR δR) / (1 - α - β)) *
        equilOutput α β sK δK sR δR) α := by
  have hqR : 0 < sR / δR := div_pos hsR hδR
  have hqK : 0 < sK / δK := div_pos hsK hδK
  have hden : 1 - α - β ≠ 0 := by linarith
  have hfun : (fun a ↦ equilOutput a β sK δK sR δR) =
      fun a ↦ Real.exp ((a * Real.log (sR / δR) + β * Real.log (sK / δK)) / (1 - a - β)) := by
    ext a
    rw [equilOutput_eq_closedForm hsK hδK hsR hδR]
    have hbase : 0 < (sR / δR) ^ a * (sK / δK) ^ β :=
      mul_pos (Real.rpow_pos_of_pos hqR a) (Real.rpow_pos_of_pos hqK β)
    rw [Real.rpow_def_of_pos hbase,
      Real.log_mul (Real.rpow_pos_of_pos hqR a).ne' (Real.rpow_pos_of_pos hqK β).ne',
      Real.log_rpow hqR, Real.log_rpow hqK]
    congr 1
  have hnum_deriv :
      HasDerivAt (fun a ↦ a * Real.log (sR / δR) + β * Real.log (sK / δK))
        (Real.log (sR / δR)) α := by
    simpa using ((hasDerivAt_id α).mul_const (Real.log (sR / δR))).add_const
      (β * Real.log (sK / δK))
  have hden_deriv : HasDerivAt (fun a ↦ 1 - a - β) (-1) α := by
    simpa using ((hasDerivAt_const α (1 : ℝ)).sub (hasDerivAt_id α)).sub_const β
  have hquot_deriv := hnum_deriv.div hden_deriv hden
  have hexp_deriv := hquot_deriv.exp
  rw [hfun]
  convert hexp_deriv using 1
  have hY : equilOutput α β sK δK sR δR =
      Real.exp ((α * Real.log (sR / δR) + β * Real.log (sK / δK)) / (1 - α - β)) :=
    congrFun hfun α
  have hlogE : Real.log (equilEducation α β sK δK sR δR) =
      ((1 - β) * Real.log (sR / δR) + β * Real.log (sK / δK)) / (1 - α - β) := by
    rw [equilEducation_def, Real.log_rpow
      (mul_pos (Real.rpow_pos_of_pos hqR (1 - β)) (Real.rpow_pos_of_pos hqK β)),
      Real.log_mul (Real.rpow_pos_of_pos hqR (1 - β)).ne' (Real.rpow_pos_of_pos hqK β).ne',
      Real.log_rpow hqR, Real.log_rpow hqK]
    ring
  simp only [Pi.div_apply]
  rw [hY, hlogE]
  field_simp [hden]
  ring

/-- Under `α + β < 1` and positive rate parameters, equilibrium National Product `Y₀` increases
locally with `α` (`0 < dY₀ / dα`) if and only if `1 < E₀`. -/
theorem deriv_equilOutput_alpha_pos_iff {α β sK δK sR δR : ℝ}
    (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) :
    0 < deriv (fun a ↦ equilOutput a β sK δK sR δR) α ↔
      1 < equilEducation α β sK δK sR δR := by
  have hE : 0 < equilEducation α β sK δK sR δR := equilEducation_pos hsK hδK hsR hδR
  have hY : 0 < equilOutput α β sK δK sR δR := equilOutput_pos hsK hδK hsR hδR
  have hden : 0 < 1 - α - β := by linarith
  rw [(hasDerivAt_equilOutput_alpha hαβ hsK hδK hsR hδR).deriv,
    mul_pos_iff_of_pos_right hY, div_pos_iff_of_pos_right hden, Real.log_pos_iff hE.le]

/-- Under `α + β < 1` and positive rate parameters, equilibrium National Product `Y₀` decreases
locally with `α` (`dY₀ / dα < 0`) if and only if `E₀ < 1`. -/
theorem deriv_equilOutput_alpha_neg_iff {α β sK δK sR δR : ℝ}
    (hαβ : α + β < 1) (hsK : 0 < sK) (hδK : 0 < δK) (hsR : 0 < sR) (hδR : 0 < δR) :
    deriv (fun a ↦ equilOutput a β sK δK sR δR) α < 0 ↔
      equilEducation α β sK δK sR δR < 1 := by
  have hE : 0 < equilEducation α β sK δK sR δR := equilEducation_pos hsK hδK hsR hδR
  have hY : 0 < equilOutput α β sK δK sR δR := equilOutput_pos hsK hδK hsR hδR
  have hden : 0 < 1 - α - β := by linarith
  rw [(hasDerivAt_equilOutput_alpha hαβ hsK hδK hsR hδR).deriv, ← Real.log_neg_iff hE]
  constructor
  · intro h
    have hdiv : Real.log (equilEducation α β sK δK sR δR) / (1 - α - β) < 0 :=
      neg_of_mul_neg_left h hY.le
    exact (div_neg_iff.mp hdiv).elim (fun h1 ↦ by linarith) fun h2 ↦ h2.1
  · intro h
    exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos h hden) hY

private lemma not_deriv_neg_of_neg_on_Ioo {a tstar : ℝ} {f : ℝ → ℝ} {f' : ℝ}
    (hat : a < tstar) (hdf : HasDerivAt f f' tstar) (h0 : f tstar = 0)
    (hneg : ∀ s ∈ Set.Ioo a tstar, f s < 0) (hdec : f' < 0) : False := by
  have hslope : Filter.Tendsto (slope f tstar) (nhdsWithin tstar (Set.Iio tstar)) (nhds f') :=
    (hasDerivAt_iff_tendsto_slope.mp hdf).mono_left
      (nhdsWithin_mono tstar fun _ (hr : _ < tstar) ↦ ne_of_lt hr)
  obtain ⟨s, hs_lt, hs_Ioo⟩ := ((hslope.eventually (Iio_mem_nhds hdec)).and
    (Ioo_mem_nhdsLT hat)).exists
  have hge : 0 ≤ slope f tstar s := slope_def_field f tstar s ▸
    div_nonneg_of_nonpos (by linarith [hneg s hs_Ioo]) (sub_nonpos.mpr hs_Ioo.2.le)
  linarith

/-- **All-time trajectory growth with education elasticity `α`**: if `0 ≤ α₁ < α₂`, `0 ≤ β`,
`0 < s_k, s_r`, and `γ₁, γ₂` are forward positive-quadrant trajectories of `basicField` starting at
the same state `γ₁ 0 = γ₂ 0` such that `1 < (γ₁ t).2` for all `t ≥ 0`, then National Product is
strictly higher under `α₂` than under `α₁` for every `t ≥ 0` (and both capital and education are
strictly higher for every `t > 0`). -/
theorem cobbDouglasOutput_lt_of_alpha_lt_along_trajectory
    {α₁ α₂ β sK δK sR δR : ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hα₀ : 0 ≤ α₁) (hα : α₁ < α₂) (hβ : 0 ≤ β) (hsK : 0 < sK) (hsR : 0 < sR)
    (h0 : γ₁ 0 = γ₂ 0)
    (hγ₁ : ∀ t ∈ Set.Ici (0 : ℝ), γ₁ t ∈ posQuadrant ∧
      HasDerivWithinAt γ₁ (basicField α₁ β sK δK sR δR (γ₁ t)) (Set.Ici 0) t)
    (hγ₂ : ∀ t ∈ Set.Ici (0 : ℝ), γ₂ t ∈ posQuadrant ∧
      HasDerivWithinAt γ₂ (basicField α₂ β sK δK sR δR (γ₂ t)) (Set.Ici 0) t)
    (hE₁ : ∀ t ∈ Set.Ici (0 : ℝ), 1 < (γ₁ t).2) :
    (∀ t > (0 : ℝ), (γ₁ t).1 < (γ₂ t).1 ∧ (γ₁ t).2 < (γ₂ t).2) ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        cobbDouglasOutput α₁ β (γ₁ t).2 (γ₁ t).1 < cobbDouglasOutput α₂ β (γ₂ t).2 (γ₂ t).1 := by
  have hα₂ : 0 ≤ α₂ := hα₀.trans hα.le
  have hy_lt : ∀ {t : ℝ}, 0 ≤ t → (γ₁ t).1 ≤ (γ₂ t).1 → (γ₁ t).2 ≤ (γ₂ t).2 →
      cobbDouglasOutput α₁ β (γ₁ t).2 (γ₁ t).1 < cobbDouglasOutput α₂ β (γ₂ t).2 (γ₂ t).1 := by
    intro t ht hK hE
    rw [cobbDouglasOutput_def, cobbDouglasOutput_def]
    have hK₁ : 0 < (γ₁ t).1 := (mem_posQuadrant_iff.mp (hγ₁ t ht).1).1
    have hE₁t : 1 < (γ₁ t).2 := hE₁ t ht
    exact (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow_of_exponent_lt hE₁t hα)
      (Real.rpow_pos_of_pos hK₁ β)).trans_le
      (mul_le_mul (Real.rpow_le_rpow (zero_lt_one.trans hE₁t).le hE hα₂)
        (Real.rpow_le_rpow hK₁.le hK hβ) (Real.rpow_nonneg hK₁.le β)
        (Real.rpow_nonneg ((zero_lt_one.trans hE₁t).le.trans hE) α₂))
  have hstrict : ∀ t > (0 : ℝ), (γ₁ t).1 < (γ₂ t).1 ∧ (γ₁ t).2 < (γ₂ t).2 := by
    let fK : ℝ → ℝ := fun s ↦ (γ₁ s).1 - (γ₂ s).1
    let fE : ℝ → ℝ := fun s ↦ (γ₁ s).2 - (γ₂ s).2
    have hdfK0 : HasDerivWithinAt fK
        ((basicField α₁ β sK δK sR δR (γ₁ 0)).1 - (basicField α₂ β sK δK sR δR (γ₂ 0)).1)
        (Set.Ici 0) 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 (hγ₁ 0 le_rfl).2).sub
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 (hγ₂ 0 le_rfl).2)
    have hdfE0 : HasDerivWithinAt fE
        ((basicField α₁ β sK δK sR δR (γ₁ 0)).2 - (basicField α₂ β sK δK sR δR (γ₂ 0)).2)
        (Set.Ici 0) 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 (hγ₁ 0 le_rfl).2).sub
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt 0 (hγ₂ 0 le_rfl).2)
    have hY0 : cobbDouglasOutput α₁ β (γ₁ 0).2 (γ₁ 0).1 <
        cobbDouglasOutput α₂ β (γ₂ 0).2 (γ₂ 0).1 :=
      hy_lt le_rfl (congrArg Prod.fst h0).le (congrArg Prod.snd h0).le
    have hdK0_neg : (basicField α₁ β sK δK sR δR (γ₁ 0)).1 -
        (basicField α₂ β sK δK sR δR (γ₂ 0)).1 < 0 := by
      rw [basicField_fst, basicField_fst]
      have hfst0 : (γ₁ 0).1 = (γ₂ 0).1 := congrArg Prod.fst h0
      linarith [mul_lt_mul_of_pos_left hY0 hsK, congrArg (δK * ·) hfst0]
    have hdE0_neg : (basicField α₁ β sK δK sR δR (γ₁ 0)).2 -
        (basicField α₂ β sK δK sR δR (γ₂ 0)).2 < 0 := by
      rw [basicField_snd, basicField_snd]
      have hsnd0 : (γ₁ 0).2 = (γ₂ 0).2 := congrArg Prod.snd h0
      linarith [mul_lt_mul_of_pos_left hY0 hsR, congrArg (δR * ·) hsnd0]
    have h0K : fK 0 = 0 := by simp [fK, h0]
    have h0E : fE 0 = 0 := by simp [fE, h0]
    have hslK : Filter.Tendsto (slope fK 0) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((basicField α₁ β sK δK sR δR (γ₁ 0)).1 -
          (basicField α₂ β sK δK sR δR (γ₂ 0)).1)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hdfK0).mono_left
        (nhdsWithin_mono 0 fun _ (hs : (0 : ℝ) < _) ↦ ⟨hs.le, hs.ne'⟩)
    have hslE : Filter.Tendsto (slope fE 0) (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((basicField α₁ β sK δK sR δR (γ₁ 0)).2 -
          (basicField α₂ β sK δK sR δR (γ₂ 0)).2)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hdfE0).mono_left
        (nhdsWithin_mono 0 fun _ (hs : (0 : ℝ) < _) ↦ ⟨hs.le, hs.ne'⟩)
    obtain ⟨τ, hτ_pos, hτ⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hslK.eventually (Iio_mem_nhds hdK0_neg)).and (hslE.eventually (Iio_mem_nhds hdE0_neg)))
    intro t ht
    by_contra hnot
    let ε : ℝ := min (τ / 2) (t / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hτ_pos) (half_pos ht)
    have hε_lt_t : ε < t := (min_le_right _ _).trans_lt (half_lt_self ht)
    have hε_mem : ε ∈ Metric.ball 0 τ ∩ Set.Ioi 0 := by
      refine ⟨?_, hε_pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hτ_pos)
    obtain ⟨hslK_ε, hslE_ε⟩ := hτ hε_mem
    rw [slope_def_field, h0K, sub_zero, sub_zero, div_neg_iff] at hslK_ε
    rw [slope_def_field, h0E, sub_zero, sub_zero, div_neg_iff] at hslE_ε
    have hfK_ε : fK ε < 0 := hslK_ε.elim (fun h ↦ absurd h.2 (not_lt_of_gt hε_pos)) (fun h ↦ h.1)
    have hfE_ε : fE ε < 0 := hslE_ε.elim (fun h ↦ absurd h.2 (not_lt_of_gt hε_pos)) (fun h ↦ h.1)
    let m : ℝ → ℝ := fun s ↦ fK s ⊔ fE s
    have hc₁ : ContinuousOn γ₁ (Set.Icc ε t) := fun s hs ↦
      ((hγ₁ s (hε_pos.le.trans hs.1)).2).continuousWithinAt.mono
        (fun r hr ↦ hε_pos.le.trans hr.1)
    have hc₂ : ContinuousOn γ₂ (Set.Icc ε t) := fun s hs ↦
      ((hγ₂ s (hε_pos.le.trans hs.1)).2).continuousWithinAt.mono
        (fun r hr ↦ hε_pos.le.trans hr.1)
    have hcm : ContinuousOn m (Set.Icc ε t) :=
      ((continuous_fst.comp_continuousOn hc₁).sub (continuous_fst.comp_continuousOn hc₂)).sup
        ((continuous_snd.comp_continuousOn hc₁).sub (continuous_snd.comp_continuousOn hc₂))
    have hmt : 0 ≤ m t := by
      rcases not_and_or.mp hnot with h1 | h2
      · exact (sub_nonneg.mpr (not_lt.mp h1)).trans (le_max_left _ _)
      · exact (sub_nonneg.mpr (not_lt.mp h2)).trans (le_max_right _ _)
    let tstar : ℝ := sInf {s ∈ Set.Icc ε t | 0 ≤ m s}
    have hmem : tstar ∈ {s ∈ Set.Icc ε t | 0 ≤ m s} :=
      (hcm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
        ⟨t, ⟨hε_lt_t.le, le_rfl⟩, hmt⟩ ⟨ε, fun _ hs ↦ hs.1.1⟩
    have ht_gt_ε : ε < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦
      by linarith [max_lt hfK_ε hfE_ε, show 0 ≤ m ε from h ▸ hmem.2]
    have ht_pos : 0 < tstar := hε_pos.trans ht_gt_ε
    have hneg : ∀ s ∈ Set.Ioo ε tstar, fK s < 0 ∧ fE s < 0 := fun s hs ↦ by
      have hlt : m s < 0 := not_le.mp fun hge ↦
        (not_le_of_gt hs.2) (csInf_le ⟨ε, fun _ hr ↦ hr.1.1⟩
          ⟨⟨hs.1.le, hs.2.le.trans hmem.1.2⟩, hge⟩)
      exact ⟨(le_max_left _ _).trans_lt hlt, (le_max_right _ _).trans_lt hlt⟩
    have htend : Filter.Tendsto m (nhdsWithin tstar (Set.Iio tstar)) (nhds (m tstar)) :=
      (hcm tstar hmem.1).mono_left (nhdsWithin_le_of_mem
        (Filter.mem_of_superset (Ioo_mem_nhdsLT ht_gt_ε) fun s hs ↦
          ⟨hs.1.le, hs.2.le.trans hmem.1.2⟩))
    have hm_eq : m tstar = 0 := le_antisymm (le_of_tendsto htend
      (Filter.mem_of_superset (Ioo_mem_nhdsLT ht_gt_ε) fun s hs ↦
        (max_lt (hneg s hs).1 (hneg s hs).2).le)) hmem.2
    have hfK_le : (γ₁ tstar).1 ≤ (γ₂ tstar).1 :=
      sub_nonpos.mp ((le_max_left _ _).trans hm_eq.le)
    have hfE_le : (γ₁ tstar).2 ≤ (γ₂ tstar).2 :=
      sub_nonpos.mp ((le_max_right _ _).trans hm_eq.le)
    have hY_star := hy_lt ht_pos.le hfK_le hfE_le
    have hd₁ : HasDerivAt γ₁ (basicField α₁ β sK δK sR δR (γ₁ tstar)) tstar :=
      ((hγ₁ tstar ht_pos.le).2).hasDerivAt (Ici_mem_nhds ht_pos)
    have hd₂ : HasDerivAt γ₂ (basicField α₂ β sK δK sR δR (γ₂ tstar)) tstar :=
      ((hγ₂ tstar ht_pos.le).2).hasDerivAt (Ici_mem_nhds ht_pos)
    rcases max_choice (fK tstar) (fE tstar) with hc | hc
    · have hdfK : HasDerivAt fK
          ((basicField α₁ β sK δK sR δR (γ₁ tstar)).1 -
            (basicField α₂ β sK δK sR δR (γ₂ tstar)).1) tstar :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt tstar hd₁).sub
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt tstar hd₂)
      have heqK : (γ₁ tstar).1 = (γ₂ tstar).1 := sub_eq_zero.mp (hc.symm.trans hm_eq)
      exact not_deriv_neg_of_neg_on_Ioo ht_gt_ε hdfK (hc.symm.trans hm_eq)
        (fun s hs ↦ (hneg s hs).1)
        (by rw [basicField_fst, basicField_fst]
            linarith [mul_lt_mul_of_pos_left hY_star hsK, congrArg (δK * ·) heqK])
    · have hdfE : HasDerivAt fE
          ((basicField α₁ β sK δK sR δR (γ₁ tstar)).2 -
            (basicField α₂ β sK δK sR δR (γ₂ tstar)).2) tstar :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt tstar hd₁).sub
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt tstar hd₂)
      have heqE : (γ₁ tstar).2 = (γ₂ tstar).2 := sub_eq_zero.mp (hc.symm.trans hm_eq)
      exact not_deriv_neg_of_neg_on_Ioo ht_gt_ε hdfE (hc.symm.trans hm_eq)
        (fun s hs ↦ (hneg s hs).2)
        (by rw [basicField_snd, basicField_snd]
            linarith [mul_lt_mul_of_pos_left hY_star hsR, congrArg (δR * ·) heqE])
  refine ⟨hstrict, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht_pos
  · exact hy_lt le_rfl (congrArg Prod.fst h0).le (congrArg Prod.snd h0).le
  · exact hy_lt ht_pos.le (hstrict t ht_pos).1.le (hstrict t ht_pos).2.le

/-- Concrete non-vacuity witness instantiating `cobbDouglasOutput_lt_of_alpha_lt_along_trajectory`
at `s_k = 2 / 5, δ_k = 3 / 20, s_r = 2 / 5, δ_r = 3 / 20, β = 7 / 20, α₁ = 1 / 5 < α₂ = 1 / 4`
from initial state `(4, 4) ∈ posQuadrant`: `1 < E₁(t)` holds for all `t ≥ 0` and National Product
satisfies `Y_α₁(t) < Y_α₂(t)` for every `t ≥ 0`. -/
theorem exists_trajectories_output_lt_of_alpha_lt :
    ∃ γ₁ γ₂ : ℝ → ℝ × ℝ,
      γ₁ 0 = (4, 4) ∧ γ₂ 0 = (4, 4) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), γ₁ t ∈ posQuadrant ∧ 1 < (γ₁ t).2 ∧
        HasDerivAt γ₁ (basicField (1 / 5) (7 / 20) (2 / 5) (3 / 20) (2 / 5) (3 / 20) (γ₁ t)) t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), γ₂ t ∈ posQuadrant ∧
        HasDerivAt γ₂ (basicField (1 / 4) (7 / 20) (2 / 5) (3 / 20) (2 / 5) (3 / 20) (γ₂ t)) t) ∧
      ∀ t ∈ Set.Ici (0 : ℝ),
        cobbDouglasOutput (1 / 5) (7 / 20) (γ₁ t).2 (γ₁ t).1 <
          cobbDouglasOutput (1 / 4) (7 / 20) (γ₂ t).2 (γ₂ t).1 := by
  have hp₀ : ((4 : ℝ), (4 : ℝ)) ∈ posQuadrant := by rw [mem_posQuadrant_iff]; norm_num
  obtain ⟨γ₁, hγ₁0, hγ₁, -⟩ := existsUnique_globalForward_basicField
    (α := 1 / 5) (β := 7 / 20) (sK := 2 / 5) (δK := 3 / 20) (sR := 2 / 5) (δR := 3 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hp₀
  obtain ⟨γ₂, hγ₂0, hγ₂, -⟩ := existsUnique_globalForward_basicField
    (α := 1 / 4) (β := 7 / 20) (sK := 2 / 5) (δK := 3 / 20) (sR := 2 / 5) (δR := 3 / 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hp₀
  have hdiag : ∀ t ≥ (0 : ℝ), (γ₁ t).1 = (γ₁ t).2 := fun t ht ↦ by
    have hm := mem_equalDecayManifold_of_hasDerivWithinAt (sK := 2 / 5) (sR := 2 / 5)
      (by norm_num) rfl (fun s hs ↦ (hγ₁ s hs).2.hasDerivWithinAt)
      (by rw [mem_equalDecayManifold_iff, hγ₁0]; norm_num) t ht
    rw [mem_equalDecayManifold_iff] at hm; linarith
  have hgt2 : ∀ t ∈ Set.Ici (0 : ℝ), 2 < (γ₁ t).2 := fun t ht ↦ by
    by_contra! hle2
    let f : ℝ → ℝ := fun s ↦ 2 - (γ₁ s).2
    have hcont : ContinuousOn f (Set.Icc 0 t) := continuousOn_const.sub
      (continuous_snd.comp_continuousOn fun s hs ↦
        (hγ₁ s hs.1).2.continuousAt.continuousWithinAt)
    let tstar : ℝ := sInf {s ∈ Set.Icc 0 t | 0 ≤ f s}
    have hmem : tstar ∈ {s ∈ Set.Icc 0 t | 0 ≤ f s} :=
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
        ⟨t, ⟨ht, le_rfl⟩, sub_nonneg.mpr hle2⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
    have hf0 : f 0 = -2 := by simp [f, hγ₁0]; norm_num
    have ht_pos : 0 < tstar := lt_of_le_of_ne hmem.1.1 fun h ↦
      by linarith [show 0 ≤ f 0 from h ▸ hmem.2]
    have hneg : ∀ s ∈ Set.Ioo 0 tstar, f s < 0 := fun s hs ↦ not_le.mp fun hge ↦
      (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩
        ⟨⟨hs.1.le, hs.2.le.trans hmem.1.2⟩, hge⟩)
    have htend : Filter.Tendsto f (nhdsWithin tstar (Set.Iio tstar)) (nhds (f tstar)) :=
      (hcont tstar hmem.1).mono_left (nhdsWithin_le_of_mem
        (Filter.mem_of_superset (Ioo_mem_nhdsLT ht_pos) fun s hs ↦
          ⟨hs.1.le, hs.2.le.trans hmem.1.2⟩))
    have hf_eq : f tstar = 0 := le_antisymm (le_of_tendsto htend
      (Filter.mem_of_superset (Ioo_mem_nhdsLT ht_pos) fun s hs ↦ (hneg s hs).le)) hmem.2
    have hE_eq : (γ₁ tstar).2 = 2 := by dsimp [f] at hf_eq; linarith
    have hK_eq : (γ₁ tstar).1 = 2 := (hdiag tstar ht_pos.le).trans hE_eq
    have hdf : HasDerivAt f
        (-(basicField (1 / 5) (7 / 20) (2 / 5) (3 / 20) (2 / 5) (3 / 20) (γ₁ tstar)).2) tstar := by
      have hdE := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt tstar
        (hγ₁ tstar ht_pos.le).2
      exact ((hasDerivAt_const tstar (2 : ℝ)).sub hdE).congr_deriv (zero_sub _)
    have hY_gt : 3 / 4 < cobbDouglasOutput (1 / 5) (7 / 20) (γ₁ tstar).2 (γ₁ tstar).1 := by
      rw [cobbDouglasOutput_def, hE_eq, hK_eq, ← Real.rpow_add two_pos]
      have h1 : (1 : ℝ) < (2 : ℝ) ^ ((1 / 5 : ℝ) + 7 / 20) :=
        Real.one_lt_rpow one_lt_two (by norm_num)
      linarith
    exact not_deriv_neg_of_neg_on_Ioo ht_pos hdf hf_eq hneg
      (by rw [basicField_snd]; linarith [hY_gt, hE_eq])
  have hE₁ : ∀ t ∈ Set.Ici (0 : ℝ), 1 < (γ₁ t).2 := fun t ht ↦ by linarith [hgt2 t ht]
  have hout := (cobbDouglasOutput_lt_of_alpha_lt_along_trajectory
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hγ₁0.trans hγ₂0.symm)
    (fun t ht ↦ ⟨(hγ₁ t ht).1, (hγ₁ t ht).2.hasDerivWithinAt⟩)
    (fun t ht ↦ ⟨(hγ₂ t ht).1, (hγ₂ t ht).2.hasDerivWithinAt⟩) hE₁).2
  exact ⟨γ₁, γ₂, hγ₁0, hγ₂0, fun t ht ↦ ⟨(hγ₁ t ht).1, hE₁ t ht, (hγ₁ t ht).2⟩, hγ₂, hout⟩

private theorem rpow_benchmark_pow_nine_aux {q p₁ p₂ : ℝ} (hq : 0 ≤ q) :
    ((q ^ p₁ * ((2 / 5 : ℝ) / (3 / 20)) ^ p₂) ^ ((1 - (1 / 5 : ℝ) - 7 / 20)⁻¹)) ^ 9 =
      q ^ (p₁ * 20) * (8 / 3 : ℝ) ^ (p₂ * 20) := by
  have h1 : (2 / 5 : ℝ) / (3 / 20) = 8 / 3 := by norm_num
  have h2 : (1 - (1 / 5 : ℝ) - 7 / 20)⁻¹ = 20 / 9 := by norm_num
  rw [h1, h2]
  have hbase : 0 ≤ q ^ p₁ * (8 / 3 : ℝ) ^ p₂ :=
    mul_nonneg (Real.rpow_nonneg hq _) (Real.rpow_nonneg (by norm_num) _)
  rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul hbase,
    show (20 / 9 : ℝ) * (9 : ℕ) = 20 by norm_num,
    Real.mul_rpow (Real.rpow_nonneg hq _) (Real.rpow_nonneg (by norm_num) _),
    ← Real.rpow_mul hq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8 / 3)]

/-- **Counterexample to initial-only elasticity positivity**: at the benchmark rate parameters
(`s_k = 2 / 5`, `δ_k = 3 / 20`, `s_r = 1 / 10`, `δ_r = 1 / 4`, `β = 7 / 20`) and initial state
`p₀ = (4, 2) ∈ posQuadrant`, the initial elasticity derivative `dY(0) / dα` at `α = 1 / 5` is
strictly positive (`1 < E(0) = 2`), yet for the unique global forward trajectories `γ₁, γ₂` at
`α₁ = 1 / 5 < α₂ = 1 / 4`, there exists `T ≥ 0` such that `Y_α₂(t) < Y_α₁(t)` for all `t ≥ T`. -/
theorem exists_trajectories_alpha_reversal_of_init_gt_one :
    0 < deriv (fun a ↦ cobbDouglasOutput a benchmarkBeta 2 4) benchmarkAlpha ∧
      ∃ γ₁ γ₂ : ℝ → ℝ × ℝ,
        γ₁ 0 = (4, 2) ∧ γ₂ 0 = (4, 2) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), γ₁ t ∈ posQuadrant ∧
          HasDerivAt γ₁ (basicField (1 / 5) benchmarkBeta benchmarkSK benchmarkDeltaK
            benchmarkSR benchmarkDeltaR (γ₁ t)) t) ∧
        (∀ t ∈ Set.Ici (0 : ℝ), γ₂ t ∈ posQuadrant ∧
          HasDerivAt γ₂ (basicField (1 / 4) benchmarkBeta benchmarkSK benchmarkDeltaK
            benchmarkSR benchmarkDeltaR (γ₂ t)) t) ∧
        ∃ T ≥ (0 : ℝ), ∀ t ≥ T,
          cobbDouglasOutput (1 / 4) benchmarkBeta (γ₂ t).2 (γ₂ t).1 <
            cobbDouglasOutput (1 / 5) benchmarkBeta (γ₁ t).2 (γ₁ t).1 := by
  obtain ⟨_, hβ, _, hsK, hδK, hsR, hδR⟩ := benchmark_pos_aux
  have hp₀ : ((4 : ℝ), (2 : ℝ)) ∈ posQuadrant := by rw [mem_posQuadrant_iff]; norm_num
  have hderiv : 0 < deriv (fun a ↦ cobbDouglasOutput a benchmarkBeta 2 4) benchmarkAlpha :=
    (deriv_cobbDouglasOutput_alpha_pos_iff (by norm_num) (by norm_num) _ _).mpr (by norm_num)
  obtain ⟨γ₁, hγ₁0, hγ₁, -⟩ := existsUnique_globalForward_basicField
    (α := 1 / 5) (β := benchmarkBeta) (by norm_num) hβ
    (by rw [benchmarkBeta_def]; norm_num) hsK hδK hsR hδR hp₀
  obtain ⟨γ₂, hγ₂0, hγ₂, -⟩ := existsUnique_globalForward_basicField
    (α := 1 / 4) (β := benchmarkBeta) (by norm_num) hβ
    (by rw [benchmarkBeta_def]; norm_num) hsK hδK hsR hδR hp₀
  have hlim₁ := tendsto_equilOutput_of_posQuadrant_trajectory
    (α := 1 / 5) (β := benchmarkBeta) (by norm_num) hβ (by rw [benchmarkBeta_def]; norm_num)
    hsK hδK hsR hδR (fun t ht ↦ ⟨(hγ₁ t ht).1, (hγ₁ t ht).2.hasDerivWithinAt⟩)
  have hlim₂ := tendsto_equilOutput_of_posQuadrant_trajectory
    (α := 1 / 4) (β := benchmarkBeta) (by norm_num) hβ (by rw [benchmarkBeta_def]; norm_num)
    hsK hδK hsR hδR (fun t ht ↦ ⟨(hγ₂ t ht).1, (hγ₂ t ht).2.hasDerivWithinAt⟩)
  have hY₂_pow8 : equilOutput (1 / 4) benchmarkBeta benchmarkSK benchmarkDeltaK
      benchmarkSR benchmarkDeltaR ^ 8 = (2 / 5 : ℝ) ^ 5 * (8 / 3 : ℝ) ^ 7 := by
    rw [equilOutput_eq_closedForm hsK hδK hsR hδR, benchmarkBeta_def, benchmarkSK_def,
      benchmarkDeltaK_def, benchmarkSR_def, benchmarkDeltaR_def]
    have hqR : (1 / 10 : ℝ) / (1 / 4) = 2 / 5 := by norm_num
    have hqK : (2 / 5 : ℝ) / (3 / 20) = 8 / 3 := by norm_num
    have hc : (1 - (1 / 4 : ℝ) - 7 / 20)⁻¹ = 5 / 2 := by norm_num
    rw [hqR, hqK, hc]
    have hbase : 0 ≤ (2 / 5 : ℝ) ^ (1 / 4 : ℝ) * (8 / 3 : ℝ) ^ (7 / 20 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
    rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul hbase,
      show (5 / 2 : ℝ) * (8 : ℕ) = 20 by norm_num,
      Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 5),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8 / 3)]
    norm_num
  have hY₂_lt : equilOutput (1 / 4) benchmarkBeta benchmarkSK benchmarkDeltaK
      benchmarkSR benchmarkDeltaR < 7 / 5 := by
    by_contra! hge
    have hpow : (7 / 5 : ℝ) ^ 8 ≤ equilOutput (1 / 4) benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR benchmarkDeltaR ^ 8 := pow_le_pow_left₀ (by norm_num) hge 8
    rw [hY₂_pow8] at hpow
    norm_num at hpow
  have hY₁_pow9 : equilOutput (1 / 5) benchmarkBeta benchmarkSK benchmarkDeltaK
      benchmarkSR benchmarkDeltaR ^ 9 = (2 / 5 : ℝ) ^ 4 * (8 / 3 : ℝ) ^ 7 := by
    rw [equilOutput_eq_closedForm hsK hδK hsR hδR, benchmarkBeta_def, benchmarkSK_def,
      benchmarkDeltaK_def, benchmarkSR_def, benchmarkDeltaR_def,
      rpow_benchmark_pow_nine_aux (by norm_num)]
    norm_num
  have hY₁_gt : 7 / 5 < equilOutput (1 / 5) benchmarkBeta benchmarkSK benchmarkDeltaK
      benchmarkSR benchmarkDeltaR := by
    by_contra! hle
    have hpow : equilOutput (1 / 5) benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR benchmarkDeltaR ^ 9 ≤ (7 / 5 : ℝ) ^ 9 :=
      pow_le_pow_left₀ (equilOutput_pos hsK hδK hsR hδR).le hle 9
    rw [hY₁_pow9] at hpow
    norm_num at hpow
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (hlim₁.eventually (Ioi_mem_nhds hY₁_gt))
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp (hlim₂.eventually (Iio_mem_nhds hY₂_lt))
  refine ⟨hderiv, γ₁, γ₂, hγ₁0, hγ₂0, hγ₁, hγ₂, max 0 (max T₁ T₂), le_max_left _ _,
    fun t ht ↦ ?_⟩
  have ht₁ : T₁ ≤ t := ((le_max_left T₁ T₂).trans (le_max_right 0 _)).trans ht
  have ht₂ : T₂ ≤ t := ((le_max_right T₁ T₂).trans (le_max_right 0 _)).trans ht
  exact (hT₂ t ht₂).trans (hT₁ t ht₁)

/-! ### 3. Benchmark ninth-power identities, equilibrium bounds, and errata counterexample -/

/-- Exact rational ninth-power identity for equilibrium capital at the benchmark parameters
`α = 1 / 5, β = 7 / 20, s_k = 2 / 5, δ_k = 3 / 20` and positive `s_r, δ_r`. -/
theorem equilCapital_benchmark_pow_nine {sR δR : ℝ} (hsR : 0 < sR) (hδR : 0 < δR) :
    equilCapital benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK sR δR ^ 9 =
      (sR / δR) ^ 4 * (8 / 3 : ℝ) ^ 16 := by
  rw [equilCapital_def, benchmarkAlpha_def, benchmarkBeta_def, benchmarkSK_def,
    benchmarkDeltaK_def, rpow_benchmark_pow_nine_aux (div_pos hsR hδR).le]
  norm_num

/-- Exact rational ninth-power identity for equilibrium education at the benchmark parameters
`α = 1 / 5, β = 7 / 20, s_k = 2 / 5, δ_k = 3 / 20` and positive `s_r, δ_r`. -/
theorem equilEducation_benchmark_pow_nine {sR δR : ℝ} (hsR : 0 < sR) (hδR : 0 < δR) :
    equilEducation benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK sR δR ^ 9 =
      (sR / δR) ^ 13 * (8 / 3 : ℝ) ^ 7 := by
  rw [equilEducation_def, benchmarkAlpha_def, benchmarkBeta_def, benchmarkSK_def,
    benchmarkDeltaK_def, rpow_benchmark_pow_nine_aux (div_pos hsR hδR).le]
  norm_num

/-- Exact rational ninth-power identity for equilibrium National Product at the benchmark
parameters `α = 1 / 5, β = 7 / 20, s_k = 2 / 5, δ_k = 3 / 20` and positive `s_r, δ_r`. -/
theorem equilOutput_benchmark_pow_nine {sR δR : ℝ} (hsR : 0 < sR) (hδR : 0 < δR) :
    equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK sR δR ^ 9 =
      (sR / δR) ^ 4 * (8 / 3 : ℝ) ^ 7 := by
  obtain ⟨_, _, _, hsK, hδK, _, _⟩ := benchmark_pos_aux
  rw [equilOutput_eq_closedForm hsK hδK hsR hδR, benchmarkAlpha_def, benchmarkBeta_def,
    benchmarkSK_def, benchmarkDeltaK_def, rpow_benchmark_pow_nine_aux (div_pos hsR hδR).le]
  norm_num

private theorem lt_and_lt_of_pow_nine {x a b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hlo : a ^ 9 < x ^ 9) (hhi : x ^ 9 < b ^ 9) : a < x ∧ x < b := by
  constructor
  · by_contra! hxa
    exact not_le_of_gt hlo (pow_le_pow_left₀ hx hxa 9)
  · by_contra! hbx
    exact not_le_of_gt hhi (pow_le_pow_left₀ hb hbx 9)

/-- Tight two-decimal enclosure `3.80 < K₀ < 3.81` for the benchmark equilibrium capital stock. -/
theorem equilCapital_benchmark_bounds :
    380 / 100 < equilCapital benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR benchmarkDeltaR ∧
      equilCapital benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR benchmarkDeltaR < 381 / 100 := by
  obtain ⟨_, _, _, hsK, hδK, hsR, hδR⟩ := benchmark_pos_aux
  refine lt_and_lt_of_pow_nine (equilCapital_pos hsK hδK hsR hδR).le (by norm_num) ?_ ?_
  · rw [equilCapital_benchmark_pow_nine hsR hδR, benchmarkSR_def, benchmarkDeltaR_def]; norm_num
  · rw [equilCapital_benchmark_pow_nine hsR hδR, benchmarkSR_def, benchmarkDeltaR_def]; norm_num

/-- Tight two-decimal enclosure `0.57 < E₀ < 0.58` for the benchmark equilibrium education
level. -/
theorem equilEducation_benchmark_bounds :
    57 / 100 < equilEducation benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR benchmarkDeltaR ∧
      equilEducation benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR benchmarkDeltaR < 58 / 100 := by
  obtain ⟨_, _, _, hsK, hδK, hsR, hδR⟩ := benchmark_pos_aux
  refine lt_and_lt_of_pow_nine (equilEducation_pos hsK hδK hsR hδR).le (by norm_num) ?_ ?_
  · rw [equilEducation_benchmark_pow_nine hsR hδR, benchmarkSR_def, benchmarkDeltaR_def]; norm_num
  · rw [equilEducation_benchmark_pow_nine hsR hδR, benchmarkSR_def, benchmarkDeltaR_def]; norm_num

/-- Tight two-decimal enclosure `1.42 < Y₀ < 1.43` for the benchmark equilibrium National
Product. -/
theorem equilOutput_benchmark_bounds :
    142 / 100 < equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR benchmarkDeltaR ∧
      equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR benchmarkDeltaR < 143 / 100 := by
  obtain ⟨_, _, _, hsK, hδK, hsR, hδR⟩ := benchmark_pos_aux
  refine lt_and_lt_of_pow_nine (equilOutput_pos hsK hδK hsR hδR).le (by norm_num) ?_ ?_
  · rw [equilOutput_benchmark_pow_nine hsR hδR, benchmarkSR_def, benchmarkDeltaR_def]; norm_num
  · rw [equilOutput_benchmark_pow_nine hsR hδR, benchmarkSR_def, benchmarkDeltaR_def]; norm_num

/-- Verification that all standing benchmark parameter and domain conditions hold jointly while the
decimal-shifted coordinate pair `(38 / 100, 57 / 100)` is not an equilibrium of `basicField`. -/
theorem benchmark_standing_and_not_isBasicEquilibrium_captionPoint :
    0 < benchmarkAlpha ∧ benchmarkAlpha < 1 ∧
      0 < benchmarkBeta ∧ benchmarkBeta < 1 ∧
      benchmarkAlpha + benchmarkBeta < 1 ∧
      0 < benchmarkSK ∧ benchmarkSK ≤ 1 ∧ 0 < benchmarkDeltaK ∧
      0 < benchmarkSR ∧ benchmarkSR ≤ 1 ∧ benchmarkSK + benchmarkSR ≤ 1 ∧
      0 < benchmarkDeltaR ∧ ((38 / 100 : ℝ), (57 / 100 : ℝ)) ∈ posQuadrant ∧
      ¬ IsBasicEquilibrium benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
          benchmarkSR benchmarkDeltaR (38 / 100, 57 / 100) := by
  obtain ⟨hα, hβ, hαβ, hsK, hδK, hsR, hδR⟩ := benchmark_pos_aux
  refine ⟨hα, by linarith, hβ, by linarith, hαβ, hsK,
    by rw [benchmarkSK_def]; norm_num, hδK, hsR,
    by rw [benchmarkSR_def]; norm_num,
    by rw [benchmarkSK_def, benchmarkSR_def]; norm_num,
    hδR, by rw [mem_posQuadrant_iff]; norm_num, ?_⟩
  intro heq
  rw [isBasicEquilibrium_iff, benchmarkSK_def, benchmarkDeltaK_def, benchmarkSR_def,
    benchmarkDeltaR_def] at heq
  linarith [heq.1, heq.2]

/-! ### 4. Obsolescence-rate numerical table and strict ordering chain -/

private theorem equilOutput_benchmark_deltaR_enclosure {δR a b : ℝ} (hδR : 0 < δR)
    (hb : 0 ≤ b)
    (hlo : a ^ 9 < ((1 / 10 : ℝ) / δR) ^ 4 * (8 / 3 : ℝ) ^ 7)
    (hhi : ((1 / 10 : ℝ) / δR) ^ 4 * (8 / 3 : ℝ) ^ 7 < b ^ 9) :
    a < equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK benchmarkSR δR ∧
      equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK benchmarkSR δR < b := by
  obtain ⟨_, _, _, hsK, hδK, hsR, _⟩ := benchmark_pos_aux
  refine lt_and_lt_of_pow_nine (equilOutput_pos hsK hδK hsR hδR).le hb ?_ ?_
  · rw [equilOutput_benchmark_pow_nine hsR hδR, benchmarkSR_def]; exact hlo
  · rw [equilOutput_benchmark_pow_nine hsR hδR, benchmarkSR_def]; exact hhi

/-- Strict growth of benchmark equilibrium National Product `Y₀` across decreasing obsolescence
rates `δ_r ∈ [25/100, 23/100, 21/100, 19/100, 17/100, 15/100]`. -/
theorem equilOutput_benchmark_deltaR_chain :
    equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK benchmarkSR (25 / 100) <
      equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK benchmarkSR (23 / 100) ∧
    equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK benchmarkSR (23 / 100) <
      equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK benchmarkSR (21 / 100) ∧
    equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK benchmarkSR (21 / 100) <
      equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK benchmarkSR (19 / 100) ∧
    equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK benchmarkSR (19 / 100) <
      equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK benchmarkSR (17 / 100) ∧
    equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK benchmarkSR (17 / 100) <
      equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR (15 / 100) := by
  obtain ⟨hα, hβ, hαβ, hsK, hδK, hsR, _⟩ := benchmark_pos_aux
  exact ⟨equilOutput_strictAnti_deltaR hα hβ hαβ hsK hδK hsR (by norm_num) (by norm_num),
    equilOutput_strictAnti_deltaR hα hβ hαβ hsK hδK hsR (by norm_num) (by norm_num),
    equilOutput_strictAnti_deltaR hα hβ hαβ hsK hδK hsR (by norm_num) (by norm_num),
    equilOutput_strictAnti_deltaR hα hβ hαβ hsK hδK hsR (by norm_num) (by norm_num),
    equilOutput_strictAnti_deltaR hα hβ hαβ hsK hδK hsR (by norm_num) (by norm_num)⟩

/-- Tight two-decimal enclosure for each of the six obsolescence rates
`δ_r ∈ {25/100, 23/100, 21/100, 19/100, 17/100, 15/100}` at the benchmark parameters:
`Y₀` lies respectively in `(1.42, 1.43)`, `(1.48, 1.49)`, `(1.54, 1.55)`, `(1.61, 1.62)`,
`(1.69, 1.70)`, and `(1.79, 1.80)`. -/
theorem equilOutput_benchmark_deltaR_table :
    (142 / 100 < equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR (25 / 100) ∧
      equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR (25 / 100) < 143 / 100) ∧
    (148 / 100 < equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR (23 / 100) ∧
      equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR (23 / 100) < 149 / 100) ∧
    (154 / 100 < equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR (21 / 100) ∧
      equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR (21 / 100) < 155 / 100) ∧
    (161 / 100 < equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR (19 / 100) ∧
      equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR (19 / 100) < 162 / 100) ∧
    (169 / 100 < equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR (17 / 100) ∧
      equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR (17 / 100) < 170 / 100) ∧
    (179 / 100 < equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR (15 / 100) ∧
      equilOutput benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK
        benchmarkSR (15 / 100) < 180 / 100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact equilOutput_benchmark_deltaR_enclosure (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact equilOutput_benchmark_deltaR_enclosure (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact equilOutput_benchmark_deltaR_enclosure (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact equilOutput_benchmark_deltaR_enclosure (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact equilOutput_benchmark_deltaR_enclosure (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact equilOutput_benchmark_deltaR_enclosure (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

end Papers.arxiv_2512_08594
