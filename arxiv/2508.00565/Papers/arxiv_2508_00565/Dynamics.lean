module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbe De Prins, Guy Van der Sande, Peter
   Bienstman, Thomas Van Vaerenbergh, "A More Convex Ising Formulation of Max-3-Cut Using
   Higher-Order Spin Interactions", arXiv:2508.00565 (v1), https://arxiv.org/abs/2508.00565v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Sign.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analog Ising Machine Dynamics, Local Fields, and Time-to-Solution (TTS)

Formalizes the continuous-time analog Ising machine equations, spin-sign local field operators,
Euler-Maruyama update step, linear annealing schedule, and time-to-solution (TTS) metric from
Section 4 and Appendix A of Robbe De Prins, Guy Van der Sande, Peter Bienstman, and Thomas Van
Vaerenbergh, "A More Convex Ising Formulation of Max-3-Cut Using Higher-Order Spin Interactions"
(`arXiv:2508.00565v1`).

## Main declarations

- `Papers.arxiv_2508_00565.isingMachineDrift`: Continuous-time analog Ising machine drift
  `ds_i / dt = -s_i + tanh(α s_i + β I_i)` (Eq. 10).
- `Papers.arxiv_2508_00565.isingLocalField` and `Papers.arxiv_2508_00565.hoLocalField`:
  Spin-sign local fields for quadratic and higher-order Ising models (Eq. 11).
- `Papers.arxiv_2508_00565.eulerMaruyamaStep` and
  `Papers.arxiv_2508_00565.linearAnnealing`: Discrete-time Euler-Maruyama update (Eq. 13)
  and linear interaction annealing schedule `β_n = n v_β Δt` (Eq. 14).
- `Papers.arxiv_2508_00565.timeToSolution` and `Papers.arxiv_2508_00565.timeToSolutionReal`:
  Time-to-solution metric `TTS(T, P)` (Eq. 12), with proofs of exact threshold evaluation
  and topological continuity (`ContinuousAt`) at `P = 99 / 100`, and monotonicity in `P`.

## Source correspondence

- `main.tex` (,
  , Eqs. 10–14).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_00565

open Finset

section AnalogDynamics

/-- Continuous-time analog Ising machine drift `ds_i / dt = -s_i + tanh(α s_i + β I_i)`
(Eq. 10). -/
noncomputable def isingMachineDrift {ι : Type*} (α β : ℝ) (I s : ι → ℝ) (i : ι) : ℝ :=
  -s i + Real.tanh (α * s i + β * I i)

lemma isingMachineDrift_def {ι : Type*} (α β : ℝ) (I s : ι → ℝ) (i : ι) :
    isingMachineDrift α β I s i = -s i + Real.tanh (α * s i + β * I i) := by
  unfold isingMachineDrift; rfl

/-- Spin-sign local field `I_i = J_i^{(1)} + ∑_j J_{ij}^{(2)} sgn(s_j)` for the quadratic
Ising formulation (Eq. 11, first case). -/
noncomputable def isingLocalField {ι : Type*} [Fintype ι] (J₁ : ι → ℝ) (J₂ : ι → ι → ℝ)
    (s : ι → ℝ) (i : ι) : ℝ :=
  J₁ i + ∑ j : ι, J₂ i j * (SignType.sign (s j) : ℝ)

/-- Spin-sign local field
`I_i = ∑_j J_{ij}^{(2)} sgn(s_j) + ∑_{j < k < l} J_{ijkl}^{(4)} sgn(s_j s_k s_l)`
for the higher-order Ising formulation (Eq. 11, second case). -/
noncomputable def hoLocalField {ι : Type*} [Fintype ι] [LinearOrder ι]
    (J₂ : ι → ι → ℝ) (J₄ : ι → ι → ι → ι → ℝ) (s : ι → ℝ) (i : ι) : ℝ :=
  (∑ j : ι, J₂ i j * (SignType.sign (s j) : ℝ)) +
    ∑ j : ι, ∑ k ∈ Finset.univ.filter (fun k ↦ j < k),
      ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
        J₄ i j k l * (SignType.sign (s j * s k * s l) : ℝ)

/-- Single Euler-Maruyama discrete-time step
`s_{t+1} = s_t + Δt (-s_t + tanh(α s_t + β_t I_t)) + γ ξ_t` (Eq. 13). -/
noncomputable def eulerMaruyamaStep {ι : Type*} (Δt α β γ : ℝ) (s I ξ : ι → ℝ) (i : ι) : ℝ :=
  s i + Δt * isingMachineDrift α β I s i + γ * ξ i

/-- Linear interaction-strength annealing schedule `β_{t+1} = β_t + v_β Δt` with `β_0 = 0`
(Eq. 14). -/
def linearAnnealing (vβ Δt : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) * vβ * Δt

@[simp]
lemma linearAnnealing_zero (vβ Δt : ℝ) : linearAnnealing vβ Δt 0 = 0 := by
  unfold linearAnnealing; simp

lemma linearAnnealing_succ (vβ Δt : ℝ) (n : ℕ) :
    linearAnnealing vβ Δt (n + 1) = linearAnnealing vβ Δt n + vβ * Δt := by
  unfold linearAnnealing
  push_cast
  ring

/-- The drift `isingMachineDrift` strictly points inward on the open hypercube `(-1, 1)^ι`,
lying strictly between `-s_i - 1` and `-s_i + 1` because `|tanh(x)| < 1` for all `x : ℝ`. -/
theorem isingMachineDrift_mem_Ioo {ι : Type*} (α β : ℝ) (I s : ι → ℝ) (i : ι) :
    isingMachineDrift α β I s i ∈ Set.Ioo (-s i - 1) (-s i + 1) := by
  rw [isingMachineDrift_def, Set.mem_Ioo]
  have h1 : -1 < Real.tanh (α * s i + β * I i) := Real.neg_one_lt_tanh _
  have h2 : Real.tanh (α * s i + β * I i) < 1 := Real.tanh_lt_one _
  constructor <;> linarith

/-- Deterministic forward Euler steps (`γ = 0`) with step size `0 < Δt ≤ 1` map the closed
unit hypercube `[-1, 1]^ι` strictly into the open unit hypercube `(-1, 1)^ι`. -/
theorem deterministic_euler_mem_Ioo {ι : Type*} {Δt : ℝ} (hΔt0 : 0 < Δt) (hΔt1 : Δt ≤ 1)
    (α β : ℝ) {s : ι → ℝ} (hs : ∀ i, s i ∈ Set.Icc (-1 : ℝ) 1) (I ξ : ι → ℝ) (i : ι) :
    eulerMaruyamaStep Δt α β 0 s I ξ i ∈ Set.Ioo (-1 : ℝ) 1 := by
  unfold eulerMaruyamaStep
  have hdr := isingMachineDrift_mem_Ioo α β I s i
  have hsi := hs i
  simp only [zero_mul, add_zero, Set.mem_Ioo]
  constructor <;> nlinarith [hdr.1, hdr.2, hsi.1, hsi.2]

end AnalogDynamics

section TimeToSolution

/-- Real-valued time-to-solution branch for positive success probabilities `P > 0` (Eq. 12). -/
noncomputable def timeToSolutionReal (T P : ℝ) : ℝ :=
  if 99 / 100 < P then T else T * (Real.log (1 / 100) / Real.log (1 - P))

/-- Time-to-solution (TTS) metric needed to reach a ground state with 99% probability (Eq. 12):
- `⊤` (`∞`) when `P ≤ 0` (covering `P = 0`),
- `T` when `P > 99 / 100`,
- `T * (log(1 / 100) / log(1 - P))` when `0 < P ≤ 99 / 100`. -/
noncomputable def timeToSolution (T P : ℝ) : WithTop ℝ :=
  if P ≤ 0 then ⊤
  else (timeToSolutionReal T P : WithTop ℝ)

theorem timeToSolution_eq_coe_timeToSolutionReal {T P : ℝ} (hP : 0 < P) :
    timeToSolution T P = (timeToSolutionReal T P : WithTop ℝ) := by
  unfold timeToSolution
  simp [not_le.mpr hP]

@[simp]
theorem timeToSolution_of_nonpos (T : ℝ) {P : ℝ} (hP : P ≤ 0) :
    timeToSolution T P = ⊤ := by
  unfold timeToSolution
  simp [hP]

theorem timeToSolution_of_gt (T : ℝ) {P : ℝ} (hP : 99 / 100 < P) :
    timeToSolution T P = (T : WithTop ℝ) := by
  unfold timeToSolution timeToSolutionReal
  have hpos : ¬ P ≤ 0 := by linarith
  simp [hpos, hP]

theorem timeToSolution_of_mem_Ioc (T : ℝ) {P : ℝ} (hP0 : 0 < P) (hP99 : P ≤ 99 / 100) :
    timeToSolution T P = ((T * (Real.log (1 / 100) / Real.log (1 - P)) : ℝ) : WithTop ℝ) := by
  unfold timeToSolution timeToSolutionReal
  have hn0 : ¬ P ≤ 0 := not_le.mpr hP0
  have hn99 : ¬ 99 / 100 < P := not_lt.mpr hP99
  simp [hn0, hn99]

/-- Exact threshold evaluation at `P = 99 / 100`: `timeToSolution T (99 / 100) = T` (Eq. 12). -/
@[simp]
theorem timeToSolution_at_threshold (T : ℝ) :
    timeToSolution T (99 / 100) = (T : WithTop ℝ) := by
  rw [timeToSolution_of_mem_Ioc T (by norm_num) (le_refl _)]
  have h1 : (1 : ℝ) - 99 / 100 = 1 / 100 := by norm_num
  have hlog : Real.log (1 / 100) ≠ 0 := by
    apply Real.log_ne_zero_of_pos_of_ne_one <;> norm_num
  rw [h1, div_self hlog, mul_one]

/-- Topological continuity of `timeToSolutionReal T` across the `P = 99 / 100` branch boundary
(Eq. 12). -/
theorem continuousAt_timeToSolutionReal (T : ℝ) :
    ContinuousAt (timeToSolutionReal T) (99 / 100) := by
  have hlog_cont : ContinuousAt (fun P : ℝ ↦ T * (Real.log (1 / 100) / Real.log (1 - P)))
      (99 / 100) := by
    refine continuousAt_const.mul (continuousAt_const.div ?_ ?_)
    · exact (Real.continuousAt_log (by norm_num)).comp
        (continuousAt_const.sub continuousAt_id)
    · apply Real.log_ne_zero_of_pos_of_ne_one <;> norm_num
  have hval : timeToSolutionReal T (99 / 100) = T := by
    simp only [timeToSolutionReal, lt_irrefl, ↓reduceIte]
    have h1 : (1 : ℝ) - 99 / 100 = 1 / 100 := by norm_num
    have hlog : Real.log (1 / 100) ≠ 0 := by
      apply Real.log_ne_zero_of_pos_of_ne_one <;> norm_num
    rw [h1, div_self hlog, mul_one]
  have hval_log : T * (Real.log (1 / 100) / Real.log (1 - 99 / 100)) = T := by
    simpa only [timeToSolutionReal, lt_irrefl, ↓reduceIte] using hval
  rw [Metric.continuousAt_iff] at hlog_cont ⊢
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := hlog_cont ε hε
  refine ⟨δ, hδ, fun {P} hP ↦ ?_⟩
  rw [hval]
  unfold timeToSolutionReal
  split_ifs with hgt
  · simp [hε]
  · have h := hdist hP
    rwa [hval_log] at h

/-- For `T > 0` and `0 < P ≤ 99 / 100`, the logarithmic scaling factor
`log(1 / 100) / log(1 - P)` is at least `1`, so `TTS(T, P) ≥ T > 0`. -/
theorem one_le_log_ratio_of_mem_Ioc {P : ℝ} (hP0 : 0 < P) (hP99 : P ≤ 99 / 100) :
    1 ≤ Real.log (1 / 100) / Real.log (1 - P) := by
  have h1P_pos : 0 < 1 - P := by linarith
  have h1P_le : 1 / 100 ≤ 1 - P := by linarith
  have hlog_neg : Real.log (1 - P) < 0 := Real.log_neg h1P_pos (by linarith)
  have hlog_mono : Real.log (1 / 100) ≤ Real.log (1 - P) :=
    Real.log_le_log (by norm_num) h1P_le
  exact (one_le_div_of_neg hlog_neg).mpr hlog_mono

/-- Monotonicity of time-to-solution in the success probability `P` on `(0, 99 / 100]`:
for `T ≥ 0` and `0 < P₁ ≤ P₂ ≤ 99 / 100`, `timeToSolution T P₂ ≤ timeToSolution T P₁` (Eq. 12). -/
theorem timeToSolution_anti_on_Ioc {T P₁ P₂ : ℝ} (hT : 0 ≤ T) (hP₁ : 0 < P₁)
    (hP₁₂ : P₁ ≤ P₂) (hP₂ : P₂ ≤ 99 / 100) :
    timeToSolution T P₂ ≤ timeToSolution T P₁ := by
  rw [timeToSolution_of_mem_Ioc T hP₁ (hP₁₂.trans hP₂),
    timeToSolution_of_mem_Ioc T (lt_of_lt_of_le hP₁ hP₁₂) hP₂]
  norm_cast
  refine mul_le_mul_of_nonneg_left ?_ hT
  have h1P₂_pos : 0 < 1 - P₂ := by linarith
  have h1P₁_lt1 : 1 - P₁ < 1 := by linarith
  have hlog₁_pos : 0 < -Real.log (1 - P₁) :=
    neg_pos.mpr (Real.log_neg (by linarith) h1P₁_lt1)
  have hlog₂_pos : 0 < -Real.log (1 - P₂) :=
    neg_pos.mpr (Real.log_neg h1P₂_pos (by linarith))
  have hlog_le : -Real.log (1 - P₁) ≤ -Real.log (1 - P₂) :=
    neg_le_neg (Real.log_le_log h1P₂_pos (by linarith))
  have hnum_pos : 0 ≤ -Real.log (1 / 100) :=
    neg_nonneg.mpr (le_of_lt (Real.log_neg (by norm_num) (by norm_num)))
  rw [← neg_div_neg_eq (Real.log (1 / 100)) (Real.log (1 - P₂)),
    ← neg_div_neg_eq (Real.log (1 / 100)) (Real.log (1 - P₁)),
    div_le_div_iff₀ hlog₂_pos hlog₁_pos]
  exact mul_le_mul_of_nonneg_left hlog_le hnum_pos

end TimeToSolution

end Papers.arxiv_2508_00565
