module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilie Huang, "Continuous-Time Reinforcement
   Learning for Asset-Liability Management", arXiv:2509.23280 (v1),
   https://arxiv.org/abs/2509.23280, DOI: https://doi.org/10.1145/3768292.3770337. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2509_23280.Convergence

import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi

/-!
# Section 5.2 Benchmark Schedules and Intended-Domain Non-Vacuity Witness

Formalizes the Section 5.2 benchmark schedule verification and constructs a
concrete, non-degenerate filtered probability space and noisy ALM-RL parameter sequence satisfying
every hypothesis of `thm_convergence` simultaneously:

1. **Benchmark step-size & temperature schedules** (`\label{sec:setup}`, line 624):
   `a_n = (n + 1)^{-3/4}` satisfies `ProbabilityTheory.IsRobbinsMonroStepSize`, and
   `b_n = (n + 1)^{1/4}` satisfies `1 ≤ b_n` and `b_n → +∞`, yielding `γ_n = 1 / b_n → 0`.
2. **Concrete non-degenerate probability-space instantiation**:
   On the Cantor product probability space `Ω = ℕ → Bool` equipped with the infinite-product fair
   Bernoulli measure `paperBenchmarkMeasure` and natural Rademacher filtration
   `paperBenchmarkFiltration`, defines the genuinely random ALM-RL parameter iterates
   `(paperBenchmarkPhi1, paperBenchmarkPhi2)` on the Section 5.2 benchmark parameters
   `A = 0.01`, `B = 0.1`, `C = 0.15`, `D = 0.15`, `U₁ = U₂ = 100`, `ε = 0.01`, `c_γ = 1`, `T = 1`,
   and applies `thm_convergence` to prove almost-sure convergence to
   `(ϕ_1^*, ε) = (-49 / 9, 0.01)`.

## Main declarations

* `Papers.arxiv_2509_23280.paperBenchmarkLearningRate`,
  `Papers.arxiv_2509_23280.paperBenchmarkTempDenom`,
  `Papers.arxiv_2509_23280.paperBenchmark_isRobbinsMonroStepSize`,
  `Papers.arxiv_2509_23280.paperBenchmark_tendsto_criticTemp`,
  `Papers.arxiv_2509_23280.paperBenchmark_joint_hypotheses`,
  `Papers.arxiv_2509_23280.paperBenchmark_nonvacuous_convergence`.

## Source correspondence

* `\label{sec:setup}` (Section 5.2, lines 622–625) and `\label{thm_convergence}` (Theorem 1).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2509_23280

section BenchmarkSchedules

/-- Learning-rate schedule `a_n = (n + 1)^{-3/4}` used in Section 5.2. -/
@[expose] noncomputable def paperBenchmarkLearningRate (n : ℕ) : ℝ :=
  ProbabilityTheory.polyStepSize 1 1 (3 / 4 : ℝ) n

/-- Exploration denominator sequence `b_n = (n + 1)^{1/4}` used in Section 5.2. -/
@[expose] noncomputable def paperBenchmarkTempDenom (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (1 / 4 : ℝ)

/-- Verification that `a_n = (n + 1)^{-3/4}` satisfies the Robbins–Monro step-size conditions
in Equation (17). -/
theorem paperBenchmark_isRobbinsMonroStepSize :
    ProbabilityTheory.IsRobbinsMonroStepSize paperBenchmarkLearningRate := by
  have heq : paperBenchmarkLearningRate = ProbabilityTheory.polyStepSize 1 1 (3 / 4 : ℝ) := rfl
  rw [heq, ProbabilityTheory.isRobbinsMonroStepSize_polyStepSize_iff one_pos one_pos]
  norm_num

/-- Verification that `1 ≤ b_n`, `b_n = (n + 1)^{1/4} → +∞`, and `γ_n = 1 / b_n → 0` in
Section 5.2. -/
theorem paperBenchmark_tendsto_criticTemp :
    (∀ n, 1 ≤ paperBenchmarkTempDenom n) ∧
      Tendsto paperBenchmarkTempDenom atTop atTop ∧
      Tendsto (criticTempSchedule 1 paperBenchmarkTempDenom) atTop (𝓝 0) := by
  have hone : ∀ n : ℕ, 1 ≤ paperBenchmarkTempDenom n := by
    intro n
    dsimp only [paperBenchmarkTempDenom]
    exact Real.one_le_rpow (by linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n])
      (by norm_num)
  have hb : Tendsto paperBenchmarkTempDenom atTop atTop := by
    have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hbase
  exact ⟨hone, hb, tendsto_criticTempSchedule_zero hb⟩

/-- Joint scalar parameter check on the paper's Section 5.2 benchmark parameters
`B = 0.1`, `C = 0.15`, `D = 0.15`, `U₁ = U₂ = 100`, `ε = 0.01`, `c_γ = 1`. -/
theorem paperBenchmark_joint_hypotheses :
    let B : ℝ := 0.1
    let C : ℝ := 0.15
    let D : ℝ := 0.15
    let U₁ : ℝ := 100
    let U₂ : ℝ := 100
    let ε : ℝ := 0.01
    D ≠ 0 ∧ -U₁ ≤ U₁ ∧ -((B + C * D) / D ^ 2) ∈ Set.Icc (-U₁) U₁ ∧
      0 < ε ∧ ε ≤ U₂ ∧
      ProbabilityTheory.IsRobbinsMonroStepSize paperBenchmarkLearningRate ∧
      Tendsto (criticTempSchedule 1 paperBenchmarkTempDenom) atTop (𝓝 0) := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num,
    paperBenchmark_isRobbinsMonroStepSize, paperBenchmark_tendsto_criticTemp.2.2⟩
  constructor <;> norm_num

end BenchmarkSchedules

section IntendedDomainNonVacuity

/-- Fair Bernoulli probability measure on `Bool` (`P({true}) = P({false}) = 1 / 2`). -/
@[expose] noncomputable def paperBenchmarkCoinMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance : IsProbabilityMeasure paperBenchmarkCoinMeasure where
  measure_univ := by
    simp [paperBenchmarkCoinMeasure, ENNReal.inv_two_add_inv_two]

/-- Infinite-product fair-coin probability measure on the Cantor space `Ω = ℕ → Bool`. -/
@[expose] noncomputable def paperBenchmarkMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ paperBenchmarkCoinMeasure)

instance : IsProbabilityMeasure paperBenchmarkMeasure where
  measure_univ := by
    simp [paperBenchmarkMeasure]

/-- Rademacher innovation `η_n(ω) ∈ {-1, +1}` at episode `n`. -/
@[expose] noncomputable def paperBenchmarkRademacher (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω n then 1 else -1

/-- Strong measurability of the Rademacher innovation `η_n`. -/
theorem stronglyMeasurable_paperBenchmarkRademacher (n : ℕ) :
    StronglyMeasurable (paperBenchmarkRademacher n) := by
  have hm : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) := Measurable.of_discrete
  exact (hm.comp (measurable_pi_apply n)).stronglyMeasurable

/-- Natural filtration `𝒢_n = σ(η_0, …, η_n)` on `ℕ → Bool`. -/
@[expose] noncomputable def paperBenchmarkFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) :=
  Filtration.natural paperBenchmarkRademacher stronglyMeasurable_paperBenchmarkRademacher

/-- Coupled stochastic ALM-RL policy iterates `(ϕ_{1, n}, ϕ_{2, n})` on the Section 5.2
benchmark parameters (`B = 0.1`, `C = 0.15`, `D = 0.15`, `U₁ = U₂ = 100`, `ε = 0.01`, `c_γ = 1`,
`T = 1`) driven by `actorMeanDrift`, `actorVarDrift`, and Rademacher policy-gradient noise
`η_{n+1}`. -/
@[expose] noncomputable def paperBenchmarkPolicyIterates : ℕ → (ℕ → Bool) → ℝ × ℝ
  | 0, _ => (0, 1)
  | n + 1, ω =>
      let st := paperBenchmarkPolicyIterates n ω
      let h₁ := actorMeanDrift 0.1 0.15 0.15 st.1 st.2 (fun _ _ ↦ 1) () (fun _ ↦ 1) 1
      let h₂ := actorVarDrift 0.15 st.2 (criticTempSchedule 1 paperBenchmarkTempDenom n)
        (fun _ _ ↦ 1) () 1
      let η := paperBenchmarkRademacher (n + 1) ω
      (projInterval (-100) 100 (by norm_num)
          (st.1 + paperBenchmarkLearningRate n * (h₁ + η)),
        projInterval 0.01 100 (by norm_num)
          (st.2 - paperBenchmarkLearningRate n * (h₂ + η)))

/-- Concrete policy-mean sequence `ϕ_{1, n}` of the Section 5.2 stochastic witness. -/
@[expose] noncomputable def paperBenchmarkPhi1 (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  (paperBenchmarkPolicyIterates n ω).1

/-- Concrete actor-exploration sequence `ϕ_{2, n}` of the Section 5.2 stochastic witness. -/
@[expose] noncomputable def paperBenchmarkPhi2 (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  (paperBenchmarkPolicyIterates n ω).2

/-- Concrete episode policy-gradient signal `Z_{1, n}` for `ϕ_1`. -/
@[expose] noncomputable def paperBenchmarkZ1 (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  actorMeanDrift 0.1 0.15 0.15 (paperBenchmarkPhi1 n ω) (paperBenchmarkPhi2 n ω)
    (fun _ _ ↦ 1) () (fun _ ↦ 1) 1 + paperBenchmarkRademacher (n + 1) ω

/-- Concrete episode policy-gradient signal `Z_{2, n}` for `ϕ_2`. -/
@[expose] noncomputable def paperBenchmarkZ2 (n : ℕ) (ω : ℕ → Bool) : ℝ :=
  actorVarDrift 0.15 (paperBenchmarkPhi2 n ω) (criticTempSchedule 1 paperBenchmarkTempDenom n)
    (fun _ _ ↦ 1) () 1 + paperBenchmarkRademacher (n + 1) ω

private lemma paperBenchmarkRademacher_sq (n : ℕ) (ω : ℕ → Bool) :
    paperBenchmarkRademacher n ω ^ 2 = 1 := by
  dsimp only [paperBenchmarkRademacher]
  cases ω n <;> norm_num

private lemma integral_paperBenchmarkRademacher (n : ℕ) :
    (∫ ω, paperBenchmarkRademacher n ω ∂paperBenchmarkMeasure) = 0 := by
  let g : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hm_eval : Measurable (fun ω : ℕ → Bool ↦ ω n) := measurable_pi_apply n
  have hmap : paperBenchmarkMeasure.map (fun ω : ℕ → Bool ↦ ω n) = paperBenchmarkCoinMeasure :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ paperBenchmarkCoinMeasure) n
  have hint_g : AEStronglyMeasurable g
      (paperBenchmarkMeasure.map (fun ω : ℕ → Bool ↦ ω n)) :=
    Measurable.of_discrete.aestronglyMeasurable
  have hchange := MeasureTheory.integral_map hm_eval.aemeasurable hint_g
  rw [hmap] at hchange
  have heq : (∫ ω, paperBenchmarkRademacher n ω ∂paperBenchmarkMeasure) =
      ∫ b, g b ∂paperBenchmarkCoinMeasure := hchange.symm
  rw [heq, paperBenchmarkCoinMeasure, MeasureTheory.integral_add_measure,
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    MeasureTheory.integral_dirac, MeasureTheory.integral_dirac]
  · simp [g]
  · exact (integrable_dirac (by simp)).smul_measure (by norm_num)
  · exact (integrable_dirac (by simp)).smul_measure (by norm_num)

private lemma condExp_paperBenchmarkRademacher_succ (n : ℕ) :
    paperBenchmarkMeasure[paperBenchmarkRademacher (n + 1) | paperBenchmarkFiltration n] =ᵐ[
      paperBenchmarkMeasure] 0 := by
  have hm_step : ∀ _ : ℕ, Measurable (fun b : Bool ↦ if b then (1 : ℝ) else -1) :=
    fun _ ↦ Measurable.of_discrete
  have hindep : iIndepFun paperBenchmarkRademacher paperBenchmarkMeasure :=
    ProbabilityTheory.iIndepFun_infinitePi hm_step
  have hce := hindep.condExp_natural_ae_eq_of_lt
    stronglyMeasurable_paperBenchmarkRademacher (Nat.lt_succ_self n)
  filter_upwards [hce] with ω hω
  dsimp only [paperBenchmarkFiltration] at hω ⊢
  rw [Nat.succ_eq_add_one] at hω
  rw [hω, integral_paperBenchmarkRademacher (n + 1), Pi.zero_apply]

private lemma paperBenchmark_adapted :
    StronglyAdapted paperBenchmarkFiltration paperBenchmarkPhi1 ∧
      StronglyAdapted paperBenchmarkFiltration paperBenchmarkPhi2 := by
  suffices h : ∀ n, StronglyMeasurable[paperBenchmarkFiltration n] (paperBenchmarkPhi1 n) ∧
      StronglyMeasurable[paperBenchmarkFiltration n] (paperBenchmarkPhi2 n) from
    ⟨fun n ↦ (h n).1, fun n ↦ (h n).2⟩
  intro n
  induction n with
  | zero =>
      exact ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩
  | succ n ih =>
      have hφ₁_le : StronglyMeasurable[paperBenchmarkFiltration (n + 1)]
          (paperBenchmarkPhi1 n) := ih.1.mono (paperBenchmarkFiltration.mono (Nat.le_succ n))
      have hφ₂_le : StronglyMeasurable[paperBenchmarkFiltration (n + 1)]
          (paperBenchmarkPhi2 n) := ih.2.mono (paperBenchmarkFiltration.mono (Nat.le_succ n))
      have hη_le : StronglyMeasurable[paperBenchmarkFiltration (n + 1)]
          (paperBenchmarkRademacher (n + 1)) :=
        Filtration.stronglyAdapted_natural
          stronglyMeasurable_paperBenchmarkRademacher (n + 1)
      have hh₁_sm : StronglyMeasurable[paperBenchmarkFiltration (n + 1)]
          (fun ω ↦ actorMeanDrift 0.1 0.15 0.15
            (paperBenchmarkPhi1 n ω) (paperBenchmarkPhi2 n ω) (fun _ _ ↦ 1) () (fun _ ↦ 1) 1) := by
        have hconst_int : (∫ t in (0 : ℝ)..(1 : ℝ), (1 : ℝ) * 1) = 1 := by
          simp [intervalIntegral.integral_const]
        have heq : (fun ω ↦ actorMeanDrift 0.1 0.15 0.15
            (paperBenchmarkPhi1 n ω) (paperBenchmarkPhi2 n ω) (fun _ _ ↦ 1) () (fun _ ↦ 1) 1) =
            fun ω ↦ -(0.15 ^ 2 * paperBenchmarkPhi2 n ω * 1) *
              (paperBenchmarkPhi1 n ω - (-((0.1 + 0.15 * 0.15) / 0.15 ^ 2))) := by
          ext ω
          rw [actorMeanDrift_def, actorMeanCoercivity_def, hconst_int]
        rw [heq]
        exact ((stronglyMeasurable_const.mul hφ₂_le).mul_const _).neg.mul
          (hφ₁_le.sub stronglyMeasurable_const)
      have hh₂_sm : StronglyMeasurable[paperBenchmarkFiltration (n + 1)]
          (fun ω ↦ actorVarDrift 0.15 (paperBenchmarkPhi2 n ω)
            (criticTempSchedule 1 paperBenchmarkTempDenom n) (fun _ _ ↦ 1) () 1) := by
        have hconst_int : (∫ t in (0 : ℝ)..(1 : ℝ), (1 : ℝ)) = 1 := by
          simp [intervalIntegral.integral_const]
        have heq : (fun ω ↦ actorVarDrift 0.15 (paperBenchmarkPhi2 n ω)
            (criticTempSchedule 1 paperBenchmarkTempDenom n) (fun _ _ ↦ 1) () 1) =
            fun ω ↦ (1 / 2 : ℝ) * paperBenchmarkPhi2 n ω *
              (0.15 ^ 2 * paperBenchmarkPhi2 n ω * 1 -
                criticTempSchedule 1 paperBenchmarkTempDenom n * 1) := by
          ext ω
          rw [actorVarDrift_def, hconst_int]
        rw [heq]
        exact (stronglyMeasurable_const.mul hφ₂_le).mul
          (((stronglyMeasurable_const.mul hφ₂_le).mul_const _).sub stronglyMeasurable_const)
      have hproj1 : Measurable (projInterval (-100 : ℝ) 100 (by norm_num)) :=
        (LipschitzWith.projIcc (by norm_num : (-100 : ℝ) ≤ 100)).continuous.measurable.subtype_val
      have hproj2 : Measurable (projInterval (0.01 : ℝ) 100 (by norm_num)) :=
        (LipschitzWith.projIcc (by norm_num : (0.01 : ℝ) ≤ 100)).continuous.measurable.subtype_val
      refine ⟨?_, ?_⟩
      · change StronglyMeasurable[paperBenchmarkFiltration (n + 1)]
          (fun ω ↦ projInterval (-100) 100 (by norm_num)
            (paperBenchmarkPhi1 n ω + paperBenchmarkLearningRate n *
              (actorMeanDrift 0.1 0.15 0.15 (paperBenchmarkPhi1 n ω) (paperBenchmarkPhi2 n ω)
                (fun _ _ ↦ 1) () (fun _ ↦ 1) 1 + paperBenchmarkRademacher (n + 1) ω)))
        exact (hproj1.comp
          (hφ₁_le.add ((hh₁_sm.add hη_le).const_mul _)).measurable).stronglyMeasurable
      · change StronglyMeasurable[paperBenchmarkFiltration (n + 1)]
          (fun ω ↦ projInterval 0.01 100 (by norm_num)
            (paperBenchmarkPhi2 n ω - paperBenchmarkLearningRate n *
              (actorVarDrift 0.15 (paperBenchmarkPhi2 n ω)
                (criticTempSchedule 1 paperBenchmarkTempDenom n) (fun _ _ ↦ 1) () 1 +
                  paperBenchmarkRademacher (n + 1) ω)))
        exact (hproj2.comp
          (hφ₂_le.sub ((hh₂_sm.add hη_le).const_mul _)).measurable).stronglyMeasurable

/-- **Intended-domain joint non-vacuity theorem**: instantiates `thm_convergence` on the
concrete non-degenerate Cantor product probability space `(ℕ → Bool, paperBenchmarkMeasure,
paperBenchmarkFiltration)` with Section 5.2 benchmark parameters (`B = 0.1`, `C = 0.15`,
`D = 0.15`, `U₁ = U₂ = 100`, `ε = 0.01`, `c_γ = 1`, `T = 1`) and Rademacher policy-gradient
noise, deducing almost-sure convergence of `(paperBenchmarkPhi1, paperBenchmarkPhi2)` to
`(ϕ_1^*, ε) = (-49 / 9, 0.01)`. -/
theorem paperBenchmark_nonvacuous_convergence :
    ∀ᵐ ω ∂paperBenchmarkMeasure,
      Tendsto (fun n ↦ paperBenchmarkPhi1 n ω) atTop
        (𝓝 (-((0.1 + 0.15 * 0.15) / 0.15 ^ 2))) ∧
      Tendsto (fun n ↦ paperBenchmarkPhi2 n ω) atTop (𝓝 0.01) := by
  let h₁_bench : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦
    actorMeanDrift 0.1 0.15 0.15 (paperBenchmarkPhi1 n ω) (paperBenchmarkPhi2 n ω)
      (fun _ _ ↦ 1) () (fun _ ↦ 1) 1
  let h₂_bench : ℕ → (ℕ → Bool) → ℝ := fun n ω ↦
    actorVarDrift 0.15 (paperBenchmarkPhi2 n ω) (criticTempSchedule 1 paperBenchmarkTempDenom n)
      (fun _ _ ↦ 1) () 1
  have hh₁_adp : StronglyAdapted paperBenchmarkFiltration h₁_bench := by
    intro n
    have hconst_int : (∫ t in (0 : ℝ)..(1 : ℝ), (1 : ℝ) * 1) = 1 := by
      simp [intervalIntegral.integral_const]
    have heq : h₁_bench n = fun ω ↦ -(0.15 ^ 2 * paperBenchmarkPhi2 n ω * 1) *
        (paperBenchmarkPhi1 n ω - (-((0.1 + 0.15 * 0.15) / 0.15 ^ 2))) := by
      ext ω
      dsimp only [h₁_bench]
      rw [actorMeanDrift_def, actorMeanCoercivity_def, hconst_int]
    rw [heq]
    exact ((stronglyMeasurable_const.mul (paperBenchmark_adapted.2 n)).mul_const _).neg.mul
      ((paperBenchmark_adapted.1 n).sub stronglyMeasurable_const)
  have hh₂_adp : StronglyAdapted paperBenchmarkFiltration h₂_bench := by
    intro n
    have hconst_int : (∫ t in (0 : ℝ)..(1 : ℝ), (1 : ℝ)) = 1 := by
      simp [intervalIntegral.integral_const]
    have heq : h₂_bench n = fun ω ↦ (1 / 2 : ℝ) * paperBenchmarkPhi2 n ω *
        (0.15 ^ 2 * paperBenchmarkPhi2 n ω * 1 -
          criticTempSchedule 1 paperBenchmarkTempDenom n * 1) := by
      ext ω
      dsimp only [h₂_bench]
      rw [actorVarDrift_def, hconst_int]
    rw [heq]
    exact (stronglyMeasurable_const.mul (paperBenchmark_adapted.2 n)).mul
      (((stronglyMeasurable_const.mul (paperBenchmark_adapted.2 n)).mul_const _).sub
        stronglyMeasurable_const)
  have hφ₁_bdd : ∀ n ω, |paperBenchmarkPhi1 n ω| ≤ 100 := by
    intro n
    induction n with
    | zero => intro _; simp [paperBenchmarkPhi1, paperBenchmarkPolicyIterates]
    | succ n _ =>
        intro ω
        exact abs_le.mpr (projInterval_mem_Icc (by norm_num : (-100 : ℝ) ≤ 100) _)
  have hφ₂_mem : ∀ n ω, paperBenchmarkPhi2 n ω ∈ Set.Icc (0.01 : ℝ) 100 := by
    intro n
    induction n with
    | zero => intro _; constructor <;> norm_num [paperBenchmarkPhi2, paperBenchmarkPolicyIterates]
    | succ n _ =>
        intro ω
        exact projInterval_mem_Icc (by norm_num : (0.01 : ℝ) ≤ 100) _
  have hconst_int1 : (∫ t in (0 : ℝ)..(1 : ℝ), (1 : ℝ) * 1) = 1 := by
    simp [intervalIntegral.integral_const]
  have hconst_int2 : (∫ t in (0 : ℝ)..(1 : ℝ), (1 : ℝ)) = 1 := by
    simp [intervalIntegral.integral_const]
  have hh₁_bdd : ∀ n ω, |h₁_bench n ω| ≤ 0.15 ^ 2 * 100 * (1 * 1 * 1) * (2 * 100) := by
    intro n ω
    refine abs_actorMeanDrift_le (hφ₁_bdd n ω) (by norm_num)
      (le_trans (by norm_num) (hφ₂_mem n ω).1) (hφ₂_mem n ω).2 ?_ ?_
    · rw [hconst_int1]; norm_num
    · rw [hconst_int1]; norm_num
  have hh₂_bdd : ∀ n ω,
      |h₂_bench n ω| ≤ (1 / 2 : ℝ) * 100 * (0.15 ^ 2 * 100 * (1 * 1) + 1 * 1) := by
    intro n ω
    have hb_one := paperBenchmark_tendsto_criticTemp.1 n
    have hb_pos : 0 < paperBenchmarkTempDenom n := lt_of_lt_of_le zero_lt_one hb_one
    refine abs_actorVarDrift_le (le_trans (by norm_num) (hφ₂_mem n ω).1) (hφ₂_mem n ω).2
      zero_le_one (div_nonneg zero_le_one hb_pos.le) ?_ ?_ ?_
    · rw [criticTempSchedule_def, div_le_iff₀ hb_pos]
      nlinarith
    · rw [hconst_int2]; norm_num
    · rw [hconst_int2]; norm_num
  have hη_int : ∀ n, Integrable (paperBenchmarkRademacher (n + 1)) paperBenchmarkMeasure := fun n ↦
    Integrable.of_bound (stronglyMeasurable_paperBenchmarkRademacher (n + 1)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        dsimp only [paperBenchmarkRademacher]
        cases ω (n + 1) <;> norm_num)
  have hh₁_int : ∀ n, Integrable (h₁_bench n) paperBenchmarkMeasure := fun n ↦
    Integrable.of_bound ((hh₁_adp n).mono (paperBenchmarkFiltration.le n)).aestronglyMeasurable _
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hh₁_bdd n ω)
  have hh₂_int : ∀ n, Integrable (h₂_bench n) paperBenchmarkMeasure := fun n ↦
    Integrable.of_bound ((hh₂_adp n).mono (paperBenchmarkFiltration.le n)).aestronglyMeasurable _
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hh₂_bdd n ω)
  have hZ₁_mean : ∀ n,
      paperBenchmarkMeasure[paperBenchmarkZ1 n | paperBenchmarkFiltration n] =ᵐ[
        paperBenchmarkMeasure] h₁_bench n := by
    intro n
    have hadd := MeasureTheory.condExp_add (hh₁_int n) (hη_int n) (paperBenchmarkFiltration n)
    have hself := MeasureTheory.condExp_of_stronglyMeasurable
      (paperBenchmarkFiltration.le n) (hh₁_adp n) (hh₁_int n)
    filter_upwards [hadd, condExp_paperBenchmarkRademacher_succ n] with ω h1 h2
    change paperBenchmarkMeasure[h₁_bench n + paperBenchmarkRademacher (n + 1) |
      paperBenchmarkFiltration n] ω = h₁_bench n ω
    rw [h1, Pi.add_apply, hself, h2, Pi.zero_apply, add_zero]
  have hZ₂_mean : ∀ n,
      paperBenchmarkMeasure[paperBenchmarkZ2 n | paperBenchmarkFiltration n] =ᵐ[
        paperBenchmarkMeasure] h₂_bench n := by
    intro n
    have hadd := MeasureTheory.condExp_add (hh₂_int n) (hη_int n) (paperBenchmarkFiltration n)
    have hself := MeasureTheory.condExp_of_stronglyMeasurable
      (paperBenchmarkFiltration.le n) (hh₂_adp n) (hh₂_int n)
    filter_upwards [hadd, condExp_paperBenchmarkRademacher_succ n] with ω h1 h2
    change paperBenchmarkMeasure[h₂_bench n + paperBenchmarkRademacher (n + 1) |
      paperBenchmarkFiltration n] ω = h₂_bench n ω
    rw [h1, Pi.add_apply, hself, h2, Pi.zero_apply, add_zero]
  have hZ₁_var : ∀ n,
      paperBenchmarkMeasure[fun ω ↦ (paperBenchmarkZ1 n ω - h₁_bench n ω) ^ 2 |
          paperBenchmarkFiltration n] ≤ᵐ[paperBenchmarkMeasure]
        fun ω ↦ (1 : ℝ) * (1 + |paperBenchmarkPhi1 n ω| ^ 8 +
          Real.log (paperBenchmarkPhi2 n ω) ^ 8) *
            Real.exp ((1 : ℝ) * |paperBenchmarkPhi1 n ω| ^ 6) := by
    intro n
    have heq : (fun ω ↦ (paperBenchmarkZ1 n ω - h₁_bench n ω) ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω
      dsimp only [paperBenchmarkZ1, h₁_bench]
      rw [add_sub_cancel_left, paperBenchmarkRademacher_sq]
    rw [heq, MeasureTheory.condExp_const (paperBenchmarkFiltration.le n) (1 : ℝ)]
    refine ae_of_all _ fun ω ↦ ?_
    have h1 : (1 : ℝ) ≤ 1 * (1 + |paperBenchmarkPhi1 n ω| ^ 8 +
        Real.log (paperBenchmarkPhi2 n ω) ^ 8) := by
      nlinarith [pow_nonneg (abs_nonneg (paperBenchmarkPhi1 n ω)) 8,
        show 0 ≤ Real.log (paperBenchmarkPhi2 n ω) ^ 8 by
          rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul]; positivity]
    have h2 : (1 : ℝ) ≤ Real.exp ((1 : ℝ) * |paperBenchmarkPhi1 n ω| ^ 6) :=
      Real.one_le_exp (by positivity)
    nlinarith
  have hZ₂_var : ∀ n,
      paperBenchmarkMeasure[fun ω ↦ (paperBenchmarkZ2 n ω - h₂_bench n ω) ^ 2 |
          paperBenchmarkFiltration n] ≤ᵐ[paperBenchmarkMeasure]
        fun ω ↦ (1 : ℝ) * (1 + |paperBenchmarkPhi1 n ω| ^ 8 +
          Real.log (paperBenchmarkPhi2 n ω) ^ 8) *
            Real.exp ((1 : ℝ) * |paperBenchmarkPhi1 n ω| ^ 6) := by
    intro n
    have heq : (fun ω ↦ (paperBenchmarkZ2 n ω - h₂_bench n ω) ^ 2) = fun _ ↦ (1 : ℝ) := by
      ext ω
      dsimp only [paperBenchmarkZ2, h₂_bench]
      rw [add_sub_cancel_left, paperBenchmarkRademacher_sq]
    rw [heq, MeasureTheory.condExp_const (paperBenchmarkFiltration.le n) (1 : ℝ)]
    refine ae_of_all _ fun ω ↦ ?_
    have h1 : (1 : ℝ) ≤ 1 * (1 + |paperBenchmarkPhi1 n ω| ^ 8 +
        Real.log (paperBenchmarkPhi2 n ω) ^ 8) := by
      nlinarith [pow_nonneg (abs_nonneg (paperBenchmarkPhi1 n ω)) 8,
        show 0 ≤ Real.log (paperBenchmarkPhi2 n ω) ^ 8 by
          rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul]; positivity]
    have h2 : (1 : ℝ) ≤ Real.exp ((1 : ℝ) * |paperBenchmarkPhi1 n ω| ^ 6) :=
      Real.one_le_exp (by positivity)
    nlinarith
  have hint_Z₁ : ∀ n, Integrable (paperBenchmarkZ1 n) paperBenchmarkMeasure := fun n ↦
    (hh₁_int n).add (hη_int n)
  have hint_Z₂ : ∀ n, Integrable (paperBenchmarkZ2 n) paperBenchmarkMeasure := fun n ↦
    (hh₂_int n).add (hη_int n)
  have hint_Z₁sq : ∀ n, Integrable (fun ω ↦ paperBenchmarkZ1 n ω ^ 2) paperBenchmarkMeasure := by
    intro n
    let B₁ : ℝ := 0.15 ^ 2 * 100 * (1 * 1 * 1) * (2 * 100) + 1
    have hB₁ : 0 ≤ B₁ := by positivity
    refine Integrable.of_bound ((hint_Z₁ n).aestronglyMeasurable.pow 2) (B₁ ^ 2)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    have hη_abs : |paperBenchmarkRademacher (n + 1) ω| ≤ 1 := by
      dsimp only [paperBenchmarkRademacher]
      cases ω (n + 1) <;> norm_num
    have hd : |paperBenchmarkZ1 n ω| ≤ B₁ := by
      calc
        |paperBenchmarkZ1 n ω| ≤ |h₁_bench n ω| + |paperBenchmarkRademacher (n + 1) ω| :=
          abs_add_le _ _
        _ ≤ B₁ := add_le_add (hh₁_bdd n ω) hη_abs
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hB₁]; exact hd)
  have hint_Z₂sq : ∀ n, Integrable (fun ω ↦ paperBenchmarkZ2 n ω ^ 2) paperBenchmarkMeasure := by
    intro n
    let B₂ : ℝ := (1 / 2 : ℝ) * 100 * (0.15 ^ 2 * 100 * (1 * 1) + 1 * 1) + 1
    have hB₂ : 0 ≤ B₂ := by positivity
    refine Integrable.of_bound ((hint_Z₂ n).aestronglyMeasurable.pow 2) (B₂ ^ 2)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    have hη_abs : |paperBenchmarkRademacher (n + 1) ω| ≤ 1 := by
      dsimp only [paperBenchmarkRademacher]
      cases ω (n + 1) <;> norm_num
    have hd : |paperBenchmarkZ2 n ω| ≤ B₂ := by
      calc
        |paperBenchmarkZ2 n ω| ≤ |h₂_bench n ω| + |paperBenchmarkRademacher (n + 1) ω| :=
          abs_add_le _ _
        _ ≤ B₂ := add_le_add (hh₂_bdd n ω) hη_abs
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hB₂]; exact hd)
  exact thm_convergence (Θ := Unit)
    (B := 0.1) (C := 0.15) (D := 0.15) (T := 1)
    (U₁ := 100) (ε := 0.01) (U₂ := 100) (cγ := 1) (c' := 1)
    (k₁_min := 1) (k₁_max := 1) (m₂_min := 1) (m₂_max := 1)
    (by norm_num) zero_lt_one (by norm_num) (by constructor <;> norm_num)
    (by norm_num) (by norm_num) zero_lt_one zero_le_one zero_lt_one zero_lt_one
    paperBenchmark_isRobbinsMonroStepSize
    paperBenchmark_tendsto_criticTemp.1 paperBenchmark_tendsto_criticTemp.2.1
    (fun _ _ ↦ intervalIntegrable_const) (fun _ _ ↦ intervalIntegrable_const)
    (fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩)
    (hφ₁_bdd 0) (hφ₂_mem 0)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    paperBenchmark_adapted.1 paperBenchmark_adapted.2
    hh₁_adp hh₂_adp hZ₁_mean hZ₂_mean hZ₁_var hZ₂_var
    hint_Z₁ hint_Z₁sq hint_Z₂ hint_Z₂sq

end IntendedDomainNonVacuity

end Papers.arxiv_2509_23280
