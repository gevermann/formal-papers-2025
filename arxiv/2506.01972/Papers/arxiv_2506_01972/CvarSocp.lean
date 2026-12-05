module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziye Jia, Can Cui, Chao Dong, Qihui Wu,
   Zhuang Ling, Dusit Niyato, Zhu Han, "Distributionally Robust Optimization for Aerial
   Multi-access Edge Computing via Cooperation of UAVs and HAPs", arXiv:2506.01972 (v1),
   https://arxiv.org/abs/2506.01972v1, DOI: https://doi.org/10.1109/TMC.2025.3571023. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Probability.Moments.Cantelli
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2506_01972.DrccCvar

/-!
# Second-Order Cone Duality for Worst-Case CVaR (Lemma 1)

Formalization of **Lemma 1** and the sharp affine CVaR–DRCC equivalence from
Section IV-B of `arXiv:2506.01972v1`:
- Canonical second-order cone formulation of `IsCvarSocpFeasible` using
  `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))` (`cvarSocVector`) and equivalence with
  `ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2))` (`cvarRotSocVector`);
- Moment-Lagrangian dual quadratic majorants (`quadratic_nonneg_iff`, `quadratic_ge_affine_iff`,
  `dualChi1`, `dualChi2`, `dualChi3`, `dualObj_eq`, `hyperbolic_le_iff_socp`) and weak duality;
- Strict objective lower bound `closedForm_lt_cvarSocpObj` and boundary characterization
  `exists_socpFeasible_nonpos_iff_closedForm_lt_zero`;
- Extremal two-point distribution via `ProbabilityTheory.cantelliExtremalUnitProb` proving
  `worstCaseCvar = cvarSocpInf = Θ * μ + θ^0 + √(α / (1 - α)) * |Θ * σ|` (**Lemma 1**),
  together with the sharp affine CVaR–DRCC equivalence `worstCaseCvar_affine_nonpos_iff_drcc`.

## Main declarations

- `Papers.arxiv_2506_01972.cvarSocVector`, `Papers.arxiv_2506_01972.cvarRotSocVector`,
  `Papers.arxiv_2506_01972.IsCvarSocpFeasible`, `Papers.arxiv_2506_01972.cvarSocpObj`,
  `Papers.arxiv_2506_01972.cvarSocpInf`: canonical SOCP cone constraints and objective.
- `Papers.arxiv_2506_01972.rvExpectedShortfall_le_cvarSocpObj`,
  `Papers.arxiv_2506_01972.closedForm_lt_cvarSocpObj`,
  `Papers.arxiv_2506_01972.cvarSocpInf_eq_closedForm`,
  `Papers.arxiv_2506_01972.worstCaseCvar_eq_closedForm`,
  `Papers.arxiv_2506_01972.lemma1_worstCaseCvar_eq_cvarSocpInf`: **Lemma 1**.
- `Papers.arxiv_2506_01972.cvarSocpInf_nonpos_iff_closedForm_nonpos`,
  `Papers.arxiv_2506_01972.exists_socpFeasible_nonpos_iff_closedForm_lt_zero`,
  `Papers.arxiv_2506_01972.worstCaseCvar_affine_nonpos_iff_drcc`: SOCP boundary equivalences
  and sharp affine CVaR–DRCC equivalence.

## Source correspondence

- `final.tex`, Section IV-B, lines 327-348:
  - **Lemma 1**: `IsCvarSocpFeasible`, `cvarSocpObj`, `cvarSocpInf`,
    `cvarSocpInf_eq_closedForm`, `worstCaseCvar_eq_closedForm`,
    `lemma1_worstCaseCvar_eq_cvarSocpInf`.
  - Sharp affine CVaR–DRCC equivalence: `worstCaseCvar_affine_nonpos_iff_drcc`.
- `appendix.tex`, Appendix A, lines 46-111:
  - Lagrangian dual reformulation of Lemma 1 (`quadratic_nonneg_iff`, `quadratic_ge_affine_iff`,
    `dualChi1`–`dualChi3`, `dualObj_eq`, `hyperbolic_le_iff_socp`). Note that `appendix.tex`
    lines 79 and 88 misprint `\Theta` in place of `\theta^0` (consistent with lines 53, 59, 64,
    69, 94, and 103 and `final.tex` lines 338 and 386); the formalization uses `θ0`.

## Formalization Notes

- `final.tex` (Section IV-B, lines 327-328) states an unconditional
  equivalence `\sup_{P ∈ \mathcal{P}} P-CVaR_α(φ(ξ)) ≤ 0 ⇔ \inf_{P ∈ \mathcal{P}} P{φ(ξ) ≤ 0} ≥ α`.
  While the converse fails for general nonlinear losses (see
  `Papers/arxiv_2506_01972/DrccCvar.lean`), `worstCaseCvar_affine_nonpos_iff_drcc` proves the exact
  equivalence for every affine loss `\phi(\xi) = \Theta \xi + \theta^0`.
-/

public section

namespace Papers.arxiv_2506_01972

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### Lemma 1: Quadratic Dual Majorants and Second-Order Cone Programming -/

section Lemma1SecondOrderConeDuality

/-- Quadratic nonnegativity characterization: for `0 < χ₃`, the quadratic `χ₁ + χ₂ ϱ + χ₃ ϱ^2`
is nonnegative for all `ϱ : ℝ` if and only if `0 ≤ χ₁ - χ₂^2 / (4 χ₃)`. -/
theorem quadratic_nonneg_iff {χ₁ χ₂ χ₃ : ℝ} (hχ₃ : 0 < χ₃) :
    (∀ ϱ : ℝ, 0 ≤ χ₁ + χ₂ * ϱ + χ₃ * ϱ ^ 2) ↔ 0 ≤ χ₁ - χ₂ ^ 2 / (4 * χ₃) := by
  have hsq : ∀ ϱ : ℝ, χ₁ + χ₂ * ϱ + χ₃ * ϱ ^ 2 =
      (χ₁ - χ₂ ^ 2 / (4 * χ₃)) + χ₃ * (ϱ + χ₂ / (2 * χ₃)) ^ 2 := fun ϱ ↦ by
    field_simp [hχ₃.ne']
    ring
  constructor
  · intro h
    have hopt := h (-χ₂ / (2 * χ₃))
    rw [hsq] at hopt
    have h0 : -χ₂ / (2 * χ₃) + χ₂ / (2 * χ₃) = 0 := by ring
    rw [h0] at hopt
    simpa using hopt
  · intro h ϱ
    rw [hsq]
    exact add_nonneg h (mul_nonneg hχ₃.le (sq_nonneg _))

/-- Quadratic affine-majorant characterization: for `0 < χ₃`, `χ₁ + χ₂ ϱ + χ₃ ϱ^2` dominates
`θ0 + ϱ - β` for all `ϱ : ℝ` if and only if `0 ≤ χ₁ + β - θ0 - (χ₂ - 1)^2 / (4 χ₃)`. -/
theorem quadratic_ge_affine_iff {χ₁ χ₂ χ₃ θ0 β : ℝ} (hχ₃ : 0 < χ₃) :
    (∀ ϱ : ℝ, θ0 + ϱ - β ≤ χ₁ + χ₂ * ϱ + χ₃ * ϱ ^ 2) ↔
      0 ≤ χ₁ + β - θ0 - (χ₂ - 1) ^ 2 / (4 * χ₃) := by
  have hrew : (∀ ϱ : ℝ, θ0 + ϱ - β ≤ χ₁ + χ₂ * ϱ + χ₃ * ϱ ^ 2) ↔
      (∀ ϱ : ℝ, 0 ≤ (χ₁ + β - θ0) + (χ₂ - 1) * ϱ + χ₃ * ϱ ^ 2) := by
    refine forall_congr' fun ϱ ↦ ?_
    constructor <;> intro h <;> linarith
  rw [hrew, quadratic_nonneg_iff hχ₃]

/-- First Lagrangian dual variable substitution `\chi_1 = e + (q - \Theta \mu)^2 / (4z)`. -/
noncomputable def dualChi1 (e q Θ μ z : ℝ) : ℝ :=
  e + (q - Θ * μ) ^ 2 / (4 * z)

/-- Definitional unfolding of `dualChi1`. -/
theorem dualChi1_def (e q Θ μ z : ℝ) :
    dualChi1 e q Θ μ z = e + (q - Θ * μ) ^ 2 / (4 * z) := by rw [dualChi1]

/-- Second Lagrangian dual variable substitution `\chi_2 = (q - \Theta \mu) / (2z)`. -/
noncomputable def dualChi2 (q Θ μ z : ℝ) : ℝ :=
  (q - Θ * μ) / (2 * z)

/-- Definitional unfolding of `dualChi2`. -/
theorem dualChi2_def (q Θ μ z : ℝ) :
    dualChi2 q Θ μ z = (q - Θ * μ) / (2 * z) := by rw [dualChi2]

/-- Third Lagrangian dual variable substitution `\chi_3 = 1 / (4z)`. -/
noncomputable def dualChi3 (z : ℝ) : ℝ :=
  1 / (4 * z)

/-- Definitional unfolding of `dualChi3`. -/
theorem dualChi3_def (z : ℝ) : dualChi3 z = 1 / (4 * z) := by rw [dualChi3]

/-- Under `z ≠ 0`, `dualChi1 - dualChi2^2 / (4 dualChi3) = e`. -/
theorem dualChi1_sub_sq {e q Θ μ z : ℝ} (hz : z ≠ 0) :
    dualChi1 e q Θ μ z - dualChi2 q Θ μ z ^ 2 / (4 * dualChi3 z) = e := by
  rw [dualChi1_def, dualChi2_def, dualChi3_def]
  field_simp [hz]
  ring

/-- Under `z ≠ 0`, `dualChi1 + β - θ0 - (dualChi2 - 1)^2 / (4 dualChi3) =
e - θ0 + β + q - Θ μ - z`. -/
theorem dualChi1_add_sub_sq {e q Θ μ z β θ0 : ℝ} (hz : z ≠ 0) :
    dualChi1 e q Θ μ z + β - θ0 - (dualChi2 q Θ μ z - 1) ^ 2 / (4 * dualChi3 z) =
      e - θ0 + β + q - Θ * μ - z := by
  rw [dualChi1_def, dualChi2_def, dualChi3_def]
  field_simp [hz]
  ring

/-- Under `z ≠ 0`, the Lagrangian dual objective evaluates to `e + (q^2 + Θ^2 σ^2) / (4z)`. -/
theorem dualObj_eq {e q Θ μ σ z : ℝ} (hz : z ≠ 0) :
    dualChi1 e q Θ μ z + dualChi2 q Θ μ z * (Θ * μ) +
        dualChi3 z * (Θ ^ 2 * μ ^ 2 + Θ ^ 2 * σ ^ 2) =
      e + (q ^ 2 + Θ ^ 2 * σ ^ 2) / (4 * z) := by
  rw [dualChi1_def, dualChi2_def, dualChi3_def]
  field_simp [hz]
  ring

/-- Hyperbolic-to-SOCP equivalence: for `0 < z`, `(q^2 + Θ^2 σ^2) / (4z) ≤ s` holds if and only
if the second-order cone inequality `\sqrt{q^2 + (\Theta \sigma)^2 + (z - s)^2} ≤ z + s` holds. -/
theorem hyperbolic_le_iff_socp {q Θ σ z s : ℝ} (hz : 0 < z) :
    (q ^ 2 + Θ ^ 2 * σ ^ 2) / (4 * z) ≤ s ↔
      Real.sqrt (q ^ 2 + (Θ * σ) ^ 2 + (z - s) ^ 2) ≤ z + s := by
  have h4z : 0 < 4 * z := by linarith
  rw [div_le_iff₀ h4z, Real.sqrt_le_iff]
  constructor
  · intro h
    have hs : 0 ≤ s := by
      have hnn : 0 ≤ q ^ 2 + Θ ^ 2 * σ ^ 2 := add_nonneg (sq_nonneg q) (by positivity)
      exact nonneg_of_mul_nonneg_left (hnn.trans h) h4z
    refine ⟨by linarith, ?_⟩
    linarith
  · rintro ⟨_, h⟩
    linarith

/-- Canonical second-order cone vector `(z + s, !₂[q, Θ * σ, z - s])` inside
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))` representing the Lorentz cone constraint of **Lemma
1**. -/
noncomputable def cvarSocVector (q Θ σ z s : ℝ) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  WithLp.toLp 2 (z + s, !₂[q, Θ * σ, z - s])

/-- Definitional unfolding of `cvarSocVector`. -/
theorem cvarSocVector_def (q Θ σ z s : ℝ) :
    cvarSocVector q Θ σ z s = WithLp.toLp 2 (z + s, !₂[q, Θ * σ, z - s]) := by
  rw [cvarSocVector]

/-- Exact Euclidean norm of `(cvarSocVector q Θ σ z s).snd` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem norm_cvarSocVector_snd (q Θ σ z s : ℝ) :
    ‖(cvarSocVector q Θ σ z s).snd‖ = Real.sqrt (q ^ 2 + (Θ * σ) ^ 2 + (z - s) ^ 2) := by
  rw [cvarSocVector_def]
  change ‖(!₂[q, Θ * σ, z - s] : EuclideanSpace ℝ (Fin 3))‖ =
    Real.sqrt (q ^ 2 + (Θ * σ) ^ 2 + (z - s) ^ 2)
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]

/-- Canonical `ProperCone.secondOrderCone` membership equivalence for `cvarSocVector`. -/
theorem cvarSocVector_mem_secondOrderCone_iff (q Θ σ z s : ℝ) :
    cvarSocVector q Θ σ z s ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) ↔
      Real.sqrt (q ^ 2 + (Θ * σ) ^ 2 + (z - s) ^ 2) ≤ z + s := by
  rw [ProperCone.mem_secondOrderCone_iff, norm_cvarSocVector_snd]
  rfl

/-- Canonical rotated second-order cone vector `((2 * z, s), !₂[q, Θ * σ])` inside
`WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))` representing `q^2 + (Θ * σ)^2 ≤ 4 * z * s`
for `0 < z`. -/
noncomputable def cvarRotSocVector (q Θ σ z s : ℝ) :
    WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 (WithLp.toLp 2 (2 * z, s), !₂[q, Θ * σ])

/-- Definitional unfolding of `cvarRotSocVector`. -/
theorem cvarRotSocVector_def (q Θ σ z s : ℝ) :
    cvarRotSocVector q Θ σ z s = WithLp.toLp 2 (WithLp.toLp 2 (2 * z, s), !₂[q, Θ * σ]) := by
  rw [cvarRotSocVector]

/-- Equivalence between `ProperCone.rotatedSecondOrderCone` membership of `cvarRotSocVector` and
`ProperCone.secondOrderCone` membership of `cvarSocVector` when `0 < z`. -/
theorem cvarRotSocVector_mem_rotatedSecondOrderCone_iff {q Θ σ z s : ℝ} (hz : 0 < z) :
    cvarRotSocVector q Θ σ z s ∈ ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) ↔
      cvarSocVector q Θ σ z s ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) := by
  rw [cvarRotSocVector_def, ProperCone.mem_rotatedSecondOrderCone_iff,
    cvarSocVector_mem_secondOrderCone_iff, ← hyperbolic_le_iff_socp hz]
  have hnorm : ‖(!₂[q, Θ * σ] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = q ^ 2 + Θ ^ 2 * σ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    ring
  change 0 ≤ 2 * z ∧ 0 ≤ s ∧ ‖(!₂[q, Θ * σ] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤
      2 * (2 * z) * s ↔ (q ^ 2 + Θ ^ 2 * σ ^ 2) / (4 * z) ≤ s
  rw [hnorm, div_le_iff₀ (by linarith)]
  constructor
  · rintro ⟨_, _, hle⟩; linarith
  · intro hle
    have hs : 0 ≤ s := nonneg_of_mul_nonneg_left
      ((add_nonneg (sq_nonneg q) (by positivity)).trans hle) (by linarith : 0 < 4 * z)
    exact ⟨by linarith, hs, by linarith⟩

/-- Second-order cone programming (SOCP) feasibility predicate from **Lemma 1**,
stated via `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))`. -/
def IsCvarSocpFeasible (Θ θ0 μ σ β e q z s : ℝ) : Prop :=
  0 < e - θ0 + β + q - Θ * μ - z ∧
  0 ≤ e ∧
  0 < z ∧
  cvarSocVector q Θ σ z s ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3))

/-- Definitional unfolding of `IsCvarSocpFeasible`. -/
theorem isCvarSocpFeasible_def (Θ θ0 μ σ β e q z s : ℝ) :
    IsCvarSocpFeasible Θ θ0 μ σ β e q z s ↔
      0 < e - θ0 + β + q - Θ * μ - z ∧
      0 ≤ e ∧
      0 < z ∧
      cvarSocVector q Θ σ z s ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 3)) := Iff.rfl

@[simp, grind =]
theorem isCvarSocpFeasible_iff {Θ θ0 μ σ β e q z s : ℝ} :
    IsCvarSocpFeasible Θ θ0 μ σ β e q z s ↔
      0 < e - θ0 + β + q - Θ * μ - z ∧
      0 ≤ e ∧
      0 < z ∧
      Real.sqrt (q ^ 2 + (Θ * σ) ^ 2 + (z - s) ^ 2) ≤ z + s := by
  simp only [isCvarSocpFeasible_def, cvarSocVector_mem_secondOrderCone_iff]

/-- Equivalence between `IsCvarSocpFeasible` and the rotated second-order cone form. -/
theorem isCvarSocpFeasible_iff_rotatedSecondOrderCone {Θ θ0 μ σ β e q z s : ℝ} :
    IsCvarSocpFeasible Θ θ0 μ σ β e q z s ↔
      0 < e - θ0 + β + q - Θ * μ - z ∧
      0 ≤ e ∧
      0 < z ∧
      cvarRotSocVector q Θ σ z s ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [isCvarSocpFeasible_def]
  constructor
  · rintro ⟨h1, he, hz, hsoc⟩
    exact ⟨h1, he, hz, (cvarRotSocVector_mem_rotatedSecondOrderCone_iff hz).mpr hsoc⟩
  · rintro ⟨h1, he, hz, hrot⟩
    exact ⟨h1, he, hz, (cvarRotSocVector_mem_rotatedSecondOrderCone_iff hz).mp hrot⟩

/-- Objective function `\beta + \frac{1}{1-\alpha}(e + s)` of the SOCP in **Lemma 1**. -/
noncomputable def cvarSocpObj (α β e s : ℝ) : ℝ :=
  β + 1 / (1 - α) * (e + s)

/-- Definitional unfolding of `cvarSocpObj`. -/
theorem cvarSocpObj_def (α β e s : ℝ) :
    cvarSocpObj α β e s = β + 1 / (1 - α) * (e + s) := by rw [cvarSocpObj]

/-- Optimal value (infimum) of the SOCP in **Lemma 1**. -/
noncomputable def cvarSocpInf (Θ θ0 μ σ α : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ β e q z s : ℝ, IsCvarSocpFeasible Θ θ0 μ σ β e q z s ∧ v = cvarSocpObj α β e s}

/-- Definitional unfolding of `cvarSocpInf`. -/
theorem cvarSocpInf_def (Θ θ0 μ σ α : ℝ) :
    cvarSocpInf Θ θ0 μ σ α =
      sInf {v : ℝ | ∃ β e q z s : ℝ,
        IsCvarSocpFeasible Θ θ0 μ σ β e q z s ∧ v = cvarSocpObj α β e s} := by
  rw [cvarSocpInf]

/-- Pointwise quadratic majorization of `max(Θ ξ + θ^0 - β, 0)` for any SOCP-feasible tuple
`(β, e, q, z, s)`. -/
theorem max_affine_le_dualQuadratic {Θ θ0 μ σ β e q z s : ℝ}
    (h : IsCvarSocpFeasible Θ θ0 μ σ β e q z s) (ξ : ℝ) :
    max (Θ * ξ + θ0 - β) 0 ≤
      dualChi1 e q Θ μ z + dualChi2 q Θ μ z * (Θ * ξ) + dualChi3 z * (Θ * ξ) ^ 2 := by
  rcases isCvarSocpFeasible_iff.mp h with ⟨hlin, he, hz, _⟩
  have hχ₃ : 0 < dualChi3 z := by rw [dualChi3_def]; positivity
  have h0 : 0 ≤ dualChi1 e q Θ μ z + dualChi2 q Θ μ z * (Θ * ξ) + dualChi3 z * (Θ * ξ) ^ 2 :=
    (quadratic_nonneg_iff hχ₃).mpr (by rw [dualChi1_sub_sq hz.ne']; exact he) (Θ * ξ)
  have h1 : Θ * ξ + θ0 - β ≤
      dualChi1 e q Θ μ z + dualChi2 q Θ μ z * (Θ * ξ) + dualChi3 z * (Θ * ξ) ^ 2 := by
    have haff := (quadratic_ge_affine_iff (θ0 := θ0) (β := β) hχ₃).mpr (by
      rw [dualChi1_add_sub_sq hz.ne']
      exact hlin.le) (Θ * ξ)
    linarith
  exact max_le h1 h0

/-- Weak duality for **Lemma 1**: for every `P ∈ momentAmbiguitySet μ σ` and
every SOCP-feasible tuple `(β, e, q, z, s)` (with `0 ≤ α < 1`),
`rvExpectedShortfall P α (fun ξ ↦ Θ * ξ + θ0) ≤ cvarSocpObj α β e s`. -/
theorem rvExpectedShortfall_le_cvarSocpObj {Θ θ0 μ σ α β e q z s : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (h : IsCvarSocpFeasible Θ θ0 μ σ β e q z s)
    {P : Measure ℝ} (hP : P ∈ momentAmbiguitySet μ σ) :
    rvExpectedShortfall P α (fun ξ ↦ Θ * ξ + θ0) ≤ cvarSocpObj α β e s := by
  rcases mem_momentAmbiguitySet_iff.mp hP with ⟨hprob, hLp, hmean, _⟩
  have h1 : 0 < 1 - α := sub_pos.mpr hα1
  have hint_id : Integrable (fun ξ : ℝ ↦ ξ) P := hLp.integrable one_le_two
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) P := hLp.integrable_sq
  have hint_phi : Integrable (fun ξ : ℝ ↦ Θ * ξ + θ0) P :=
    (hint_id.const_mul Θ).add (integrable_const θ0)
  have hint_max : Integrable (fun ξ : ℝ ↦ max (Θ * ξ + θ0 - β) 0) P :=
    (hint_phi.sub (integrable_const β)).sup (integrable_const 0)
  have hint_lin : Integrable (fun ξ : ℝ ↦ dualChi2 q Θ μ z * (Θ * ξ)) P :=
    (hint_id.const_mul Θ).const_mul (dualChi2 q Θ μ z)
  have hq1 : Integrable (fun ξ : ℝ ↦ dualChi1 e q Θ μ z + dualChi2 q Θ μ z * (Θ * ξ)) P :=
    (integrable_const (dualChi1 e q Θ μ z)).add hint_lin
  have hq2 : Integrable (fun ξ : ℝ ↦ dualChi3 z * (Θ * ξ) ^ 2) P := by
    have heq : (fun ξ : ℝ ↦ dualChi3 z * (Θ * ξ) ^ 2) =
        fun ξ : ℝ ↦ (dualChi3 z * Θ ^ 2) * ξ ^ 2 := by ext ξ; ring
    rw [heq]
    exact hint_sq.const_mul _
  have hint_quad : Integrable (fun ξ : ℝ ↦
      dualChi1 e q Θ μ z + dualChi2 q Θ μ z * (Θ * ξ) + dualChi3 z * (Θ * ξ) ^ 2) P :=
    hq1.add hq2
  have hint_le := integral_mono hint_max hint_quad (max_affine_le_dualQuadratic h)
  have h_raw := isCvarSocpFeasible_iff.mp h
  have hquad_int : (∫ ξ : ℝ, (dualChi1 e q Θ μ z + dualChi2 q Θ μ z * (Θ * ξ) +
      dualChi3 z * (Θ * ξ) ^ 2) ∂P) = e + (q ^ 2 + Θ ^ 2 * σ ^ 2) / (4 * z) := by
    rw [integral_add hq1 hq2, integral_add (integrable_const (dualChi1 e q Θ μ z)) hint_lin]
    have hlin_eq : (∫ ξ : ℝ, dualChi2 q Θ μ z * (Θ * ξ) ∂P) =
        dualChi2 q Θ μ z * (Θ * μ) := by
      have heq : (fun ξ : ℝ ↦ dualChi2 q Θ μ z * (Θ * ξ)) =
          fun ξ : ℝ ↦ (dualChi2 q Θ μ z * Θ) * ξ := by ext ξ; ring
      rw [heq, integral_const_mul, hmean]; ring
    have hsq_eq : (∫ ξ : ℝ, dualChi3 z * (Θ * ξ) ^ 2 ∂P) =
        dualChi3 z * (Θ ^ 2 * μ ^ 2 + Θ ^ 2 * σ ^ 2) := by
      rw [integral_const_mul, integral_mul_sq_of_mem_momentAmbiguitySet hP Θ]
    rw [integral_const, probReal_univ, one_smul, hlin_eq, hsq_eq, dualObj_eq h_raw.2.2.1.ne']
  have hs_le : (q ^ 2 + Θ ^ 2 * σ ^ 2) / (4 * z) ≤ s :=
    (hyperbolic_le_iff_socp h_raw.2.2.1).mpr h_raw.2.2.2
  have hexp_le : (∫ ξ : ℝ, max (Θ * ξ + θ0 - β) 0 ∂P) ≤ e + s := by linarith
  have hru := rvExpectedShortfall_le_rockafellarUryasevObj_map hint_phi hα0 hα1 β
  rw [cvarSocpObj_def, one_div]
  have hmul_le := mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr h1.le)
  linarith

/-- Strict lower bound for every SOCP-feasible tuple `(β, e, q, z, s)` (`0 ≤ α < 1`): because of
the strict linear inequality `0 < e - θ0 + β + q - Θ μ - z`, the objective `cvarSocpObj α β e s`
is strictly greater than the closed-form optimal value
`Θ * μ + θ0 + \sqrt{\alpha / (1 - \alpha)} * |Θ * σ|`. -/
theorem closedForm_lt_cvarSocpObj {Θ θ0 μ σ α β e q z s : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (h : IsCvarSocpFeasible Θ θ0 μ σ β e q z s) :
    Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ| < cvarSocpObj α β e s := by
  rcases isCvarSocpFeasible_iff.mp h with ⟨hlin, he, hz, hsocp⟩
  have h1 : 0 < 1 - α := sub_pos.mpr hα1
  have hs : (q ^ 2 + Θ ^ 2 * σ ^ 2) / (4 * z) ≤ s :=
    (hyperbolic_le_iff_socp hz).mpr hsocp
  have h4z : 0 < 4 * (1 - α) * z := by positivity
  let r := Real.sqrt (α * (1 - α))
  have hr2 : r ^ 2 = α * (1 - α) := Real.sq_sqrt (mul_nonneg hα0 h1.le)
  have hratio : Real.sqrt (α / (1 - α)) = r / (1 - α) := by
    rw [show α / (1 - α) = (α * (1 - α)) / (1 - α) ^ 2 by field_simp [h1.ne'],
      Real.sqrt_div (mul_nonneg hα0 h1.le), Real.sqrt_sq h1.le]
  have hsos : 0 ≤ (q - 2 * (1 - α) * z) ^ 2 + (2 * r * z - |Θ * σ|) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hring : (q - 2 * (1 - α) * z) ^ 2 + (2 * r * z - |Θ * σ|) ^ 2 =
      (q ^ 2 + Θ ^ 2 * σ ^ 2) + 4 * (1 - α) * z * (z - q - r / (1 - α) * |Θ * σ|) +
        4 * (r ^ 2 - α * (1 - α)) * z ^ 2 := by
    have habs2 : |Θ * σ| ^ 2 = Θ ^ 2 * σ ^ 2 := by rw [sq_abs]; ring
    field_simp [h1.ne']
    nlinarith [habs2]
  rw [hr2, sub_self, mul_zero, zero_mul, add_zero] at hring
  have hdiv : 0 ≤ (q ^ 2 + Θ ^ 2 * σ ^ 2) / (4 * (1 - α) * z) +
      (z - q - r / (1 - α) * |Θ * σ|) := by
    have hpos := hsos
    rw [hring] at hpos
    have hdiv' := div_nonneg hpos h4z.le
    have hsplit : ((q ^ 2 + Θ ^ 2 * σ ^ 2) +
        4 * (1 - α) * z * (z - q - r / (1 - α) * |Θ * σ|)) / (4 * (1 - α) * z) =
        (q ^ 2 + Θ ^ 2 * σ ^ 2) / (4 * (1 - α) * z) + (z - q - r / (1 - α) * |Θ * σ|) := by
      field_simp [h4z.ne']
    linarith
  have hs' : (q ^ 2 + Θ ^ 2 * σ ^ 2) / (4 * (1 - α) * z) ≤ 1 / (1 - α) * s := by
    have heq : (q ^ 2 + Θ ^ 2 * σ ^ 2) / (4 * (1 - α) * z) =
        1 / (1 - α) * ((q ^ 2 + Θ ^ 2 * σ ^ 2) / (4 * z)) := by
      field_simp [h1.ne', hz.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hs (one_div_pos.mpr h1).le
  have he' : e ≤ 1 / (1 - α) * e := by
    have h1_le : 1 ≤ 1 / (1 - α) := (one_le_div h1).mpr (by linarith)
    nlinarith
  rw [cvarSocpObj_def, hratio]
  linarith

/-- Non-strict lower bound corollary of `closedForm_lt_cvarSocpObj`. -/
theorem closedForm_le_cvarSocpObj {Θ θ0 μ σ α β e q z s : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (h : IsCvarSocpFeasible Θ θ0 μ σ β e q z s) :
    Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ| ≤ cvarSocpObj α β e s :=
  (closedForm_lt_cvarSocpObj hα0 hα1 h).le

/-- For every `ε > 0` and `0 < α < 1`, there exists an SOCP-feasible tuple `(β, e, q, z, s)` whose
objective `cvarSocpObj α β e s` is within `2 * ε` of the closed-form value
`Θ * μ + θ0 + \sqrt{\alpha / (1 - \alpha)} * |Θ * σ|`. -/
theorem exists_isCvarSocpFeasible_approx (Θ θ0 μ σ : ℝ) {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε : 0 < ε) :
    ∃ β e q z s : ℝ, IsCvarSocpFeasible Θ θ0 μ σ β e q z s ∧
      cvarSocpObj α β e s ≤ Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ| + 2 * ε := by
  have h1 : 0 < 1 - α := sub_pos.mpr hα1
  let r := Real.sqrt (α * (1 - α))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos hα0 h1)
  have hr2 : r ^ 2 = α * (1 - α) := Real.sq_sqrt (mul_pos hα0 h1).le
  let z : ℝ := |Θ * σ| / (2 * r) + ε
  have hz : 0 < z := add_pos_of_nonneg_of_pos (div_nonneg (abs_nonneg _) (by positivity)) hε
  let q : ℝ := 2 * (1 - α) * z
  let e : ℝ := 0
  let s : ℝ := (q ^ 2 + Θ ^ 2 * σ ^ 2) / (4 * z)
  let β : ℝ := θ0 + Θ * μ - q + z + ε
  refine ⟨β, e, q, z, s, ?_, ?_⟩
  · rw [isCvarSocpFeasible_iff]
    refine ⟨by dsimp [β, e]; linarith, le_rfl, hz, (hyperbolic_le_iff_socp hz).mp le_rfl⟩
  · rw [cvarSocpObj_def]
    have hratio : Real.sqrt (α / (1 - α)) = r / (1 - α) := by
      rw [show α / (1 - α) = (α * (1 - α)) / (1 - α) ^ 2 by field_simp [h1.ne'],
        Real.sqrt_div (mul_pos hα0 h1).le, Real.sqrt_sq h1.le]
    have habs2 : Θ ^ 2 * σ ^ 2 = |Θ * σ| ^ 2 := by rw [sq_abs]; ring
    have h2rz : |Θ * σ| = 2 * r * (z - ε) := by dsimp [z]; field_simp [hr_pos.ne']; ring
    have hnum : Θ ^ 2 * σ ^ 2 = 4 * α * (1 - α) * (z - ε) ^ 2 := by
      rw [habs2, h2rz]
      linear_combination 4 * (z - ε) ^ 2 * hr2
    have hs_eq : β + 1 / (1 - α) * (e + s) =
        Θ * μ + θ0 + (r / (1 - α)) * |Θ * σ| + ε + α * (ε ^ 2 / z) := by
      have hs_val : s = ((1 - α) ^ 2 * z ^ 2 + α * (1 - α) * (z - ε) ^ 2) / z := by
        dsimp [s, q]; rw [hnum]; field_simp [hz.ne']; ring
      have hβ_val : β = θ0 + Θ * μ - 2 * (1 - α) * z + z + ε := rfl
      have he_val : e = 0 := rfl
      rw [hβ_val, he_val, hs_val, h2rz]
      field_simp [h1.ne', hz.ne']
      rw [hr2]
      ring
    rw [hs_eq, hratio]
    have hεz : ε ^ 2 / z ≤ ε := by
      rw [div_le_iff₀ hz]
      have hle : ε ≤ z := le_add_of_nonneg_left (div_nonneg (abs_nonneg _) (by positivity))
      nlinarith
    nlinarith

/-- Exact closed-form evaluation of the SOCP infimum in **Lemma 1**: for
`0 < α < 1`, `cvarSocpInf Θ θ0 μ σ α = Θ * μ + θ0 + \sqrt{\alpha / (1 - \alpha)} * |Θ * σ|`. -/
theorem cvarSocpInf_eq_closedForm (Θ θ0 μ σ : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    cvarSocpInf Θ θ0 μ σ α = Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ| := by
  rw [cvarSocpInf_def]
  let S := {v : ℝ | ∃ β e q z s : ℝ,
    IsCvarSocpFeasible Θ θ0 μ σ β e q z s ∧ v = cvarSocpObj α β e s}
  let val := Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ|
  have hne : S.Nonempty := by
    obtain ⟨β, e, q, z, s, hf, _⟩ := exists_isCvarSocpFeasible_approx Θ θ0 μ σ hα0 hα1 zero_lt_one
    exact ⟨cvarSocpObj α β e s, β, e, q, z, s, hf, rfl⟩
  have hlb : ∀ v ∈ S, val ≤ v := by
    rintro v ⟨β, e, q, z, s, hf, rfl⟩
    exact closedForm_le_cvarSocpObj hα0.le hα1 hf
  refine le_antisymm ?_ (le_csInf hne hlb)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨β, e, q, z, s, hf, hle⟩ :=
    exists_isCvarSocpFeasible_approx Θ θ0 μ σ hα0 hα1 (half_pos hδ)
  have hcs : sInf S ≤ cvarSocpObj α β e s := csInf_le ⟨val, hlb⟩ ⟨β, e, q, z, s, hf, rfl⟩
  linarith

private theorem bernoulli_extremal_mem_momentAmbiguitySet (Θ μ σ t : ℝ)
    (hσ0 : σ ≠ 0) (ht_pos : 0 < t) :
    bernoulliMeasure (μ + (if 0 ≤ Θ then (1 : ℝ) else -1) * t)
      (μ + (if 0 ≤ Θ then (1 : ℝ) else -1) * (-(|σ| ^ 2 / t)))
      (cantelliExtremalUnitProb |σ| t) ∈ momentAmbiguitySet μ σ := by
  let sgn : ℝ := if 0 ≤ Θ then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hden : |σ| ^ 2 + t ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg |σ|) (sq_pos_of_pos ht_pos)).ne'
  let x₁ : ℝ := μ + sgn * t
  let x₀ : ℝ := μ + sgn * (-(|σ| ^ 2 / t))
  let P : Measure ℝ := bernoulliMeasure x₁ x₀ (cantelliExtremalUnitProb |σ| t)
  have : IsProbabilityMeasure P := inferInstance
  have hP_Lp : MemLp id 2 P :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
      (integrable_bernoulliMeasure x₁ x₀ (cantelliExtremalUnitProb |σ| t) fun x ↦ x ^ 2)
  have hP_mean : (∫ x, x ∂P) = μ := by
    dsimp [P]; rw [integral_bernoulliMeasure]
    simp only [coe_cantelliExtremalUnitProb, smul_eq_mul, cantelliExtremalProb_def]
    dsimp [x₁, x₀]; field_simp [ht_pos.ne', hden]; ring
  have hP_var : variance id P = σ ^ 2 := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    simp only [id_eq, hP_mean]
    dsimp [P]; rw [integral_bernoulliMeasure]
    simp only [coe_cantelliExtremalUnitProb, smul_eq_mul, cantelliExtremalProb_def]
    have hx1 : (x₁ - μ) ^ 2 = t ^ 2 := by dsimp [x₁]; linear_combination t ^ 2 * hsgn_sq
    have hx0 : (x₀ - μ) ^ 2 = (σ ^ 2 / t) ^ 2 := by
      dsimp [x₀]; rw [sq_abs]; linear_combination (σ ^ 2 / t) ^ 2 * hsgn_sq
    have hden' : σ ^ 2 + t ^ 2 ≠ 0 := by rwa [sq_abs] at hden
    rw [hx1, hx0, sq_abs]; field_simp [ht_pos.ne', hden']; ring
  exact mem_momentAmbiguitySet_iff.mpr ⟨inferInstance, hP_Lp, hP_mean, hP_var⟩

/-- Extremal two-point measure on `ℝ` in `momentAmbiguitySet μ σ` attaining the worst-case CVaR
bound for `0 < α < 1`. -/
theorem exists_mem_momentAmbiguitySet_rvExpectedShortfall_ge (Θ θ0 μ σ : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ P ∈ momentAmbiguitySet μ σ,
      Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ| ≤
        rvExpectedShortfall P α (fun ξ ↦ Θ * ξ + θ0) := by
  have h1 : 0 < 1 - α := sub_pos.mpr hα1
  by_cases hσ0 : σ = 0
  · subst hσ0
    refine ⟨Measure.dirac μ, dirac_mem_momentAmbiguitySet μ, ?_⟩
    simp only [mul_zero, abs_zero, add_zero]
    have hphi_int : Integrable (fun ξ : ℝ ↦ Θ * ξ + θ0) (Measure.dirac μ) :=
      integrable_dirac (by simp)
    have hmap_prob : IsProbabilityMeasure ((Measure.dirac μ).map (fun ξ : ℝ ↦ Θ * ξ + θ0)) :=
      (Measure.isProbabilityMeasure_map_iff hphi_int.aemeasurable).mpr inferInstance
    have hmap_int : Integrable id ((Measure.dirac μ).map (fun ξ : ℝ ↦ Θ * ξ + θ0)) :=
      (integrable_map_measure aestronglyMeasurable_id hphi_int.aemeasurable).mpr hphi_int
    rw [rvExpectedShortfall_apply, ← rockafellarUryasevObj_valueAtRisk hmap_int ⟨hα0, hα1⟩,
      rockafellarUryasevObj_map_eq hphi_int, integral_dirac]
    have h1_le : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ h1).mpr (by linarith)
    set β := valueAtRisk ((Measure.dirac μ).map (fun ξ : ℝ ↦ Θ * ξ + θ0)) α
    have hmax1 : Θ * μ + θ0 - β ≤ max (Θ * μ + θ0 - β) 0 := le_max_left _ _
    have hmax0 : 0 ≤ max (Θ * μ + θ0 - β) 0 := le_max_right _ _
    nlinarith
  · let t : ℝ := Real.sqrt (α / (1 - α)) * |σ|
    have ht_pos : 0 < t :=
      mul_pos (Real.sqrt_pos.mpr (div_pos hα0 h1)) (abs_pos.mpr hσ0)
    let sgn : ℝ := if 0 ≤ Θ then 1 else -1
    have hsgn_mul : Θ * sgn = |Θ| := by
      dsimp [sgn]; split_ifs with hΘ
      · rw [abs_of_nonneg hΘ]; ring
      · rw [abs_of_neg (not_le.mp hΘ)]; ring
    let x₁ : ℝ := μ + sgn * t
    let x₀ : ℝ := μ + sgn * (-(|σ| ^ 2 / t))
    let P : Measure ℝ := bernoulliMeasure x₁ x₀ (cantelliExtremalUnitProb |σ| t)
    have hP_mem : P ∈ momentAmbiguitySet μ σ :=
      bernoulli_extremal_mem_momentAmbiguitySet Θ μ σ t hσ0 ht_pos
    rcases mem_momentAmbiguitySet_iff.mp hP_mem with ⟨hP_prob, hP_Lp, _, _⟩
    have hphi_int : Integrable (fun ξ : ℝ ↦ Θ * ξ + θ0) P :=
      ((hP_Lp.integrable one_le_two).const_mul Θ).add (integrable_const θ0)
    have hmap_prob : IsProbabilityMeasure (P.map (fun ξ : ℝ ↦ Θ * ξ + θ0)) :=
      (Measure.isProbabilityMeasure_map_iff hphi_int.aemeasurable).mpr inferInstance
    have hmap_int : Integrable id (P.map (fun ξ : ℝ ↦ Θ * ξ + θ0)) :=
      (integrable_map_measure aestronglyMeasurable_id hphi_int.aemeasurable).mpr hphi_int
    refine ⟨P, hP_mem, ?_⟩
    rw [rvExpectedShortfall_apply, ← rockafellarUryasevObj_valueAtRisk hmap_int ⟨hα0, hα1⟩,
      rockafellarUryasevObj_map_eq hphi_int]
    set β := valueAtRisk (P.map (fun ξ : ℝ ↦ Θ * ξ + θ0)) α
    dsimp [P]
    rw [integral_bernoulliMeasure]
    simp only [coe_cantelliExtremalUnitProb, smul_eq_mul]
    have hp_eq : cantelliExtremalProb |σ| t = 1 - α := by
      rw [cantelliExtremalProb_def]
      dsimp [t]
      rw [mul_pow, Real.sq_sqrt (div_pos hα0 h1).le, sq_abs]
      have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ0
      field_simp [h1.ne', hσ2]; ring
    rw [hp_eq]
    have hY1 : Θ * x₁ + θ0 = Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ| := by
      dsimp [x₁, t]; rw [abs_mul]
      calc
        Θ * (μ + sgn * (Real.sqrt (α / (1 - α)) * |σ|)) + θ0
            = Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * ((Θ * sgn) * |σ|) := by ring
        _ = Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * (|Θ| * |σ|) := by rw [hsgn_mul]
    have hmax1 : (Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ|) - β ≤
        max (Θ * x₁ + θ0 - β) 0 := by rw [← hY1]; exact le_max_left _ _
    have hmax0 : 0 ≤ max (Θ * x₀ + θ0 - β) 0 := le_max_right _ _
    have hsum_ge : (1 - α) * ((Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ|) - β) ≤
        (1 - α) * max (Θ * x₁ + θ0 - β) 0 + (1 - (1 - α)) * max (Θ * x₀ + θ0 - β) 0 := by
      have hα_nn : 0 ≤ 1 - (1 - α) := by linarith
      nlinarith
    have hdiv_ge := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr h1.le)
    have hcancel : (1 - α)⁻¹ *
        ((1 - α) * ((Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ|) - β)) =
        (Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ|) - β := by
      field_simp [h1.ne']
    linarith

/-- Exact closed-form evaluation of the worst-case CVaR over `momentAmbiguitySet μ σ`:
for `0 < α < 1`,
`worstCaseCvar μ σ (fun ξ ↦ Θ * ξ + θ0) α = Θ * μ + θ0 + \sqrt{\alpha / (1 - \alpha)} * |Θ * σ|`.
-/
theorem worstCaseCvar_eq_closedForm (Θ θ0 μ σ : ℝ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    worstCaseCvar μ σ (fun ξ ↦ Θ * ξ + θ0) α =
      Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ| := by
  rw [worstCaseCvar_def]
  let val := Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ|
  obtain ⟨P₀, hP₀, hge⟩ := exists_mem_momentAmbiguitySet_rvExpectedShortfall_ge Θ θ0 μ σ hα0 hα1
  have hub : ∀ v ∈ (fun P ↦ rvExpectedShortfall P α (fun ξ ↦ Θ * ξ + θ0)) ''
      momentAmbiguitySet μ σ, v ≤ val := by
    rintro _ ⟨P, hP, rfl⟩
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨β, e, q, z, s, hf, hle⟩ :=
      exists_isCvarSocpFeasible_approx Θ θ0 μ σ hα0 hα1 (half_pos hδ)
    have h1 := rvExpectedShortfall_le_cvarSocpObj hα0.le hα1 hf hP
    linarith
  refine le_antisymm (csSup_le ⟨_, P₀, hP₀, rfl⟩ hub) ?_
  exact hge.trans (le_csSup ⟨val, hub⟩ ⟨P₀, hP₀, rfl⟩)

/-- **Lemma 1**: for any `\Theta, \theta^0, \mu, \sigma \in \mathbb{R}` and
safety factor `0 < \alpha < 1`, the worst-case CVaR
`\sup_{P \in \mathcal{P}} \mathbb{P}\text{-CVaR}_\alpha(\Theta \xi + \theta^0)` over the
mean-variance moment ambiguity set `\mathcal{P}` equals the infimum of the second-order cone
programming problem `cvarSocpInf Θ θ0 μ σ α`. -/
theorem lemma1_worstCaseCvar_eq_cvarSocpInf (Θ θ0 μ σ : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    worstCaseCvar μ σ (fun ξ ↦ Θ * ξ + θ0) α = cvarSocpInf Θ θ0 μ σ α := by
  rw [worstCaseCvar_eq_closedForm Θ θ0 μ σ hα0 hα1, cvarSocpInf_eq_closedForm Θ θ0 μ σ hα0 hα1]

/-- Boundary equivalence for the SOCP infimum: `cvarSocpInf ≤ 0` if and only if the closed form
`Θ * μ + θ0 + \sqrt{\alpha / (1 - \alpha)} * |Θ * σ| ≤ 0`. -/
theorem cvarSocpInf_nonpos_iff_closedForm_nonpos (Θ θ0 μ σ : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    cvarSocpInf Θ θ0 μ σ α ≤ 0 ↔ Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ| ≤ 0 := by
  rw [cvarSocpInf_eq_closedForm Θ θ0 μ σ hα0 hα1]

/-- Strict boundary equivalence for witnessing a feasible SOCP tuple with `cvarSocpObj ≤ 0`:
because `0 < e - θ0 + β + q - Θ μ - z` is strict, an SOCP-feasible tuple achieving
`cvarSocpObj α β e s ≤ 0` exists if and only if the closed form is strictly negative. -/
theorem exists_socpFeasible_nonpos_iff_closedForm_lt_zero (Θ θ0 μ σ : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    (∃ β e q z s : ℝ, IsCvarSocpFeasible Θ θ0 μ σ β e q z s ∧ cvarSocpObj α β e s ≤ 0) ↔
      Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ| < 0 := by
  constructor
  · rintro ⟨β, e, q, z, s, hf, hobj⟩
    exact (closedForm_lt_cvarSocpObj hα0.le hα1 hf).trans_le hobj
  · intro hlt
    have hε : 0 < -(Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ|) / 4 := by linarith
    obtain ⟨β, e, q, z, s, hf, hle⟩ := exists_isCvarSocpFeasible_approx Θ θ0 μ σ hα0 hα1 hε
    exact ⟨β, e, q, z, s, hf, by linarith⟩

/-- Sharp affine CVaR–DRCC equivalence (repair of `final.tex` lines 327-328 for affine losses):
for any affine loss `\phi(\xi) = \Theta \xi + \theta^0` and safety factor `0 < \alpha < 1`,
`worstCaseCvar μ σ (fun ξ ↦ Θ * ξ + θ0) α ≤ 0` holds if and only if the DRCC
`\inf_{P \in \mathcal{P}} \mathbf{Pr}_P\{\Theta \xi + \theta^0 ≤ 0\} ≥ \alpha` holds. -/
theorem worstCaseCvar_affine_nonpos_iff_drcc (Θ θ0 μ σ : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    worstCaseCvar μ σ (fun ξ ↦ Θ * ξ + θ0) α ≤ 0 ↔
      ∀ P ∈ momentAmbiguitySet μ σ, α ≤ P.real {ξ : ℝ | Θ * ξ + θ0 ≤ 0} := by
  rw [worstCaseCvar_eq_closedForm Θ θ0 μ σ hα0 hα1]
  have h1 : 0 < 1 - α := sub_pos.mpr hα1
  constructor
  · intro hle P hP
    rcases mem_momentAmbiguitySet_iff.mp hP with ⟨hP_prob, hP_Lp, _, _⟩
    have hphi_int : Integrable (fun ξ : ℝ ↦ Θ * ξ + θ0) P :=
      ((hP_Lp.integrable one_le_two).const_mul Θ).add (integrable_const θ0)
    have hprob := prob_le_rvExpectedShortfall_ge hphi_int hα0.le hα1
    have hbdd : BddAbove ((fun Q ↦ rvExpectedShortfall Q α (fun ξ ↦ Θ * ξ + θ0)) ''
        momentAmbiguitySet μ σ) := by
      refine ⟨Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ|, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨β, e, q, z, s, hf, hap⟩ :=
        exists_isCvarSocpFeasible_approx Θ θ0 μ σ hα0 hα1 (half_pos hδ)
      linarith [rvExpectedShortfall_le_cvarSocpObj hα0.le hα1 hf hQ]
    have hwc : worstCaseCvar μ σ (fun ξ ↦ Θ * ξ + θ0) α ≤ 0 := by
      rwa [worstCaseCvar_eq_closedForm Θ θ0 μ σ hα0 hα1]
    rw [worstCaseCvar_def] at hwc
    have hes : rvExpectedShortfall P α (fun ξ ↦ Θ * ξ + θ0) ≤ 0 :=
      (le_csSup hbdd ⟨P, hP, rfl⟩).trans hwc
    have hsub : {ξ : ℝ | Θ * ξ + θ0 ≤ rvExpectedShortfall P α (fun ξ ↦ Θ * ξ + θ0)} ⊆
        {ξ : ℝ | Θ * ξ + θ0 ≤ 0} := fun _ hξ ↦ hξ.trans hes
    exact hprob.trans (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub))
  · intro hdrcc
    by_contra! hpos
    by_cases hσ0 : σ = 0
    · subst hσ0
      have hdirac := hdrcc (Measure.dirac μ) (dirac_mem_momentAmbiguitySet μ)
      have hnot : μ ∉ {ξ : ℝ | Θ * ξ + θ0 ≤ 0} := by
        simp only [Set.mem_ofPred_eq, not_le]
        simpa using hpos
      have hzero : (Measure.dirac μ).real {ξ : ℝ | Θ * ξ + θ0 ≤ 0} = 0 := by
        have hmeas : MeasurableSet {ξ : ℝ | Θ * ξ + θ0 ≤ 0} :=
          measurableSet_le ((measurable_id.const_mul Θ).add measurable_const) measurable_const
        simp [Measure.real, Measure.dirac_apply' _ hmeas, hnot]
      linarith
    · by_cases hΘ0 : Θ = 0
      · subst hΘ0
        have hP := bernoulli_extremal_mem_momentAmbiguitySet 0 μ σ |σ| hσ0 (abs_pos.mpr hσ0)
        have hdr := hdrcc _ hP
        have hset : {ξ : ℝ | 0 * ξ + θ0 ≤ 0} = ∅ := by
          ext ξ; simp only [zero_mul, zero_add, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_le]
          simpa using hpos
        rw [hset, measureReal_empty] at hdr
        linarith
      · let rval := Real.sqrt (α / (1 - α)) * |σ|
        have hrval_pos : 0 < rval := mul_pos (Real.sqrt_pos.mpr (div_pos hα0 h1)) (abs_pos.mpr hσ0)
        let c := Θ * μ + θ0 + Real.sqrt (α / (1 - α)) * |Θ * σ|
        let δ := min (rval / 2) (c / (2 * |Θ|))
        have hδ_pos : 0 < δ := lt_min (half_pos hrval_pos)
          (div_pos hpos (mul_pos zero_lt_two (abs_pos.mpr hΘ0)))
        let t := rval - δ
        have ht_pos : 0 < t := by have : δ ≤ rval / 2 := min_le_left _ _; linarith
        have ht_lt : t < rval := by linarith
        let sgn : ℝ := if 0 ≤ Θ then 1 else -1
        have hsgn_mul : Θ * sgn = |Θ| := by
          dsimp [sgn]; split_ifs with hΘ
          · rw [abs_of_nonneg hΘ]; ring
          · rw [abs_of_neg (not_le.mp hΘ)]; ring
        let x₁ : ℝ := μ + sgn * t
        let x₀ : ℝ := μ + sgn * (-(|σ| ^ 2 / t))
        let P := bernoulliMeasure x₁ x₀ (cantelliExtremalUnitProb |σ| t)
        have hP_mem : P ∈ momentAmbiguitySet μ σ :=
          bernoulli_extremal_mem_momentAmbiguitySet Θ μ σ t hσ0 ht_pos
        have hx₁_pos : 0 < Θ * x₁ + θ0 := by
          have h1' : Θ * x₁ + θ0 = Θ * μ + θ0 + |Θ| * t := by
            dsimp [x₁]; linear_combination t * hsgn_mul
          have h2' : |Θ| * rval = Real.sqrt (α / (1 - α)) * |Θ * σ| := by
            dsimp [rval]; rw [abs_mul]; ring
          have hδ_le : δ ≤ c / (2 * |Θ|) := min_le_right _ _
          have hΘδ : |Θ| * δ ≤ c / 2 := by
            calc |Θ| * δ ≤ |Θ| * (c / (2 * |Θ|)) :=
                  mul_le_mul_of_nonneg_left hδ_le (abs_nonneg _)
              _ = c / 2 := by field_simp [(abs_pos.mpr hΘ0).ne']
          linarith
        have hdr := hdrcc P hP_mem
        let S : Set ℝ := {ξ : ℝ | Θ * ξ + θ0 ≤ 0}
        have hmeas : MeasurableSet S :=
          measurableSet_le ((measurable_id.const_mul Θ).add measurable_const) measurable_const
        have hP_real : P.real S ≤ 1 - cantelliExtremalProb |σ| t := by
          have : IsProbabilityMeasure P := (mem_momentAmbiguitySet_iff.mp hP_mem).1
          have hnot : x₁ ∉ S := fun hx ↦ not_le.mpr hx₁_pos hx
          rw [← integral_indicator_one hmeas]
          dsimp [P]
          rw [integral_bernoulliMeasure]
          simp only [coe_cantelliExtremalUnitProb, smul_eq_mul, indicator_of_notMem hnot,
            mul_zero, zero_add]
          by_cases hx0 : x₀ ∈ S
          · rw [indicator_of_mem hx0, Pi.one_apply, mul_one]
          · rw [indicator_of_notMem hx0, mul_zero]
            have hp_le := cantelliExtremalProb_le_one |σ| t
            linarith
        have hp_gt : 1 - α < cantelliExtremalProb |σ| t := by
          rw [cantelliExtremalProb_def]
          have ht2_lt : t ^ 2 * (1 - α) < α * σ ^ 2 := by
            have hr2 : rval ^ 2 = α / (1 - α) * σ ^ 2 := by
              dsimp [rval]; rw [mul_pow, Real.sq_sqrt (div_pos hα0 h1).le, sq_abs]
            have hsq : t ^ 2 < rval ^ 2 := sq_lt_sq' (by linarith) ht_lt
            have hlt_div : t ^ 2 < α * σ ^ 2 / (1 - α) := by
              calc t ^ 2 < rval ^ 2 := hsq
                _ = α * σ ^ 2 / (1 - α) := by rw [hr2]; ring
            exact (lt_div_iff₀ h1).mp hlt_div
          have hden_pos : 0 < σ ^ 2 + t ^ 2 := by positivity
          rw [lt_div_iff₀ (by rwa [sq_abs] : 0 < |σ| ^ 2 + t ^ 2), sq_abs]
          linarith
        linarith

end Lemma1SecondOrderConeDuality

end Papers.arxiv_2506_01972
