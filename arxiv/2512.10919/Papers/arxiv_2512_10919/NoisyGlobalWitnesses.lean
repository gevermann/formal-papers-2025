module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina, "Global
   stabilization of the planar Ricker system with noisy PBC", arXiv:2512.10919,
   https://arxiv.org/abs/2512.10919. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_10919.Defs
public import Papers.arxiv_2512_10919.InvariantSet
public import Papers.arxiv_2512_10919.Lyapunov
public import Papers.arxiv_2512_10919.NoisyGlobalStability
public import Papers.arxiv_2512_10919.StochasticPreliminaries
public import Papers.arxiv_2512_10919.VariableControlStability
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Rademacher Noise Models, Bounded-`τ` Counterexample, and Joint Witness for `thm_globstabst0`

Concrete Rademacher product and diagonal `NoiseAssumptions2Joint` models, expectation formulas,
an explicit refutation of the uniform bounded-`τ` claim in Theorem `\label{thm:globstabst0}`(a)
and Eq. `\label{def:tau1}`, and a joint non-vacuity witness for `RickerParams.thm_globstabst0_b`
for Braverman and Rodkina, *Global stabilization of the planar Ricker system with noisy PBC*
(`arXiv:2512.10919v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2512_10919.rademacherProd_noiseAssumptions2Joint`,
  `Papers.arxiv_2512_10919.rademacherProd_indepFun`: clamped independent two-coordinate
  Rademacher noise model satisfying `NoiseAssumptions2Joint` and `IndepFun (ξ 0) (χ 0) μ`.
* `Papers.arxiv_2512_10919.integral_rademacherProd_of_continuous`: exact expectation formula
  under independent clamped Rademacher noise.
* `Papers.arxiv_2512_10919.rademacherDiag_noiseAssumptions2Joint`,
  `Papers.arxiv_2512_10919.integral_rademacherDiag`: shared clamped Rademacher noise `χ = ξ`.
* `Papers.arxiv_2512_10919.thm_globstabst0_bounded_tau_counterexample`: refutes any uniform
  deterministic bound `τ ≤ N(δ)` in `\label{thm:globstabst0}`(a) / `\label{def:tau1}` (and
  `⋃_{j=0}^S Ω_j = Ω` on line 1507), with `u₀ = ![1, 1] ∈ D P.tildeAlpha P.tildeBeta` and
  `∀ i, 0 < u₀ i`.
* `Papers.arxiv_2512_10919.exists_thm_globstabst0_witness`: concrete joint non-vacuity witness
  for `RickerParams.thm_globstabst0_b` with independent Rademacher noise and both mean controls
  strictly below `(ρ₁, ρ₂)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Function Matrix NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2512_10919

section RademacherNoiseHelpers

private lemma rademacherProd_support_full :
    let ν_rad : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let ν : Measure (ℝ × ℝ) := ν_rad.prod ν_rad
    MeasurableSet (({(-1 : ℝ), 1} : Set ℝ) ×ˢ ({(-1 : ℝ), 1} : Set ℝ)) ∧
      ν (({(-1 : ℝ), 1} : Set ℝ) ×ˢ ({(-1 : ℝ), 1} : Set ℝ)) = 1 := by
  intro ν_rad ν
  have hpair : ({(-1 : ℝ), 1} : Set ℝ) = {-1} ∪ {1} := Set.insert_eq (-1) {1}
  have hmeas : MeasurableSet (({(-1 : ℝ), 1} : Set ℝ) ×ˢ ({(-1 : ℝ), 1} : Set ℝ)) := by
    rw [hpair]
    exact ((measurableSet_singleton (-1 : ℝ)).union (measurableSet_singleton 1)).prod
      ((measurableSet_singleton (-1 : ℝ)).union (measurableSet_singleton 1))
  refine ⟨hmeas, ?_⟩
  have hneg : ν_rad {(-1 : ℝ)} = 1 / 2 := by
    simp [ν_rad, TauCeti.Probability.rademacherMeasure_singleton]
  have hpos : ν_rad {(1 : ℝ)} = 1 / 2 := by
    simp [ν_rad, TauCeti.Probability.rademacherMeasure_singleton]
  rw [hpair, Measure.prod_prod,
    measure_union (Set.disjoint_singleton.mpr (by norm_num)) (measurableSet_singleton _),
    hneg, hpos]
  rw [one_div, ENNReal.inv_two_add_inv_two, one_mul]

/-- Clamped independent two-coordinate Rademacher noise on `(ℕ → ℝ × ℝ)` satisfies
`NoiseAssumptions2Joint` with respect to `rademacherMeasure.prod rademacherMeasure`. -/
theorem rademacherProd_noiseAssumptions2Joint :
    let ν_rad : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let ν : Measure (ℝ × ℝ) := ν_rad.prod ν_rad
    let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
    let ξ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n).1)
    let χ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n).2)
    NoiseAssumptions2Joint ξ χ ν μ := by
  intro ν_rad ν μ ξ χ
  let clamp : ℝ × ℝ → ℝ × ℝ := fun q ↦ (max (-1) (min 1 q.1), max (-1) (min 1 q.2))
  have hc_meas : Measurable clamp :=
    ((measurable_const.max (measurable_const.min measurable_fst))).prodMk
      ((measurable_const.max (measurable_const.min measurable_snd)))
  obtain ⟨hS_meas, hfull⟩ := rademacherProd_support_full
  have hcmpl : ν (({(-1 : ℝ), 1} : Set ℝ) ×ˢ ({(-1 : ℝ), 1} : Set ℝ))ᶜ = 0 :=
    (prob_compl_eq_zero_iff hS_meas).mpr hfull
  have hmap : ν.map clamp = ν := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hc_meas hs]
    have hae : ∀ᵐ q ∂ν, clamp q = q := by
      rw [ae_iff]
      refine measure_mono_null (fun q hq ↦ ?_) hcmpl
      by_contra hmem
      simp only [Set.mem_compl_iff, not_not, Set.mem_prod, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hmem
      exact hq (by
        rcases hmem.1 with h1 | h1 <;> rcases hmem.2 with h2 | h2 <;>
          ext <;> simp [clamp, h1, h2])
    exact measure_congr (hae.mono fun q hq ↦ by simp [hq])
  have hiid : IsIIDSample (fun n ω ↦ (ξ n ω, χ n ω)) ν μ :=
    hmap ▸ (isIIDSample_eval_infinitePi (ι := ℕ) ν).comp_measurable hc_meas
  have hbd : ∀ (x : ℝ), |max (-1 : ℝ) (min 1 x)| ≤ 1 := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  refine noiseAssumptions2Joint_iff.mpr
    ⟨noiseAssumptions1_iff.mpr ⟨hiid, fun n ω ↦ hbd _, fun n ω ↦ hbd _⟩, fun ε hε ↦ ?_⟩
  have hpos : ν_rad {(1 : ℝ)} = 1 / 2 := by
    simp [ν_rad, TauCeti.Probability.rademacherMeasure_singleton]
  have h11 : ν {((1 : ℝ), (1 : ℝ))} = 1 / 4 := by
    rw [show ({((1 : ℝ), (1 : ℝ))} : Set (ℝ × ℝ)) = {1} ×ˢ {1} by ext ⟨a, b⟩; simp,
      Measure.prod_prod, hpos]
    rw [show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
      show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by push_cast; rfl, ← ENNReal.coe_mul]
    congr 1; norm_num
  exact lt_of_lt_of_le (by rw [h11]; norm_num) (measure_mono fun q hq ↦ by
    rcases hq with rfl; exact ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩)

/-- Independence between the two coordinates `ξ n` and `χ n` in the clamped independent
Rademacher model. -/
theorem rademacherProd_indepFun (n : ℕ) :
    let ν_rad : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let ν : Measure (ℝ × ℝ) := ν_rad.prod ν_rad
    let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
    let ξ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω ↦ max (-1) (min 1 (ω k).1)
    let χ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun k ω ↦ max (-1) (min 1 (ω k).2)
    IndepFun (ξ n) (χ n) μ := by
  intro ν_rad ν μ ξ χ
  have hnoise := rademacherProd_noiseAssumptions2Joint.toNoiseAssumptions1
  have hm := hnoise.measurable_pair n
  have hξm := hnoise.measurable_ξ n
  have hχm := hnoise.measurable_χ n
  rw [indepFun_iff_map_prod_eq_prod_map_map hξm.aemeasurable hχm.aemeasurable]
  have hjoint : μ.map (fun ω ↦ (ξ n ω, χ n ω)) = ν_rad.prod ν_rad :=
    hnoise.isIIDSample.map_eq n
  have hfst : μ.map (ξ n) = ν_rad := by
    rw [show ξ n = Prod.fst ∘ fun ω ↦ (ξ n ω, χ n ω) from rfl,
      ← Measure.map_map measurable_fst hm, hjoint, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hsnd : μ.map (χ n) = ν_rad := by
    rw [show χ n = Prod.snd ∘ fun ω ↦ (ξ n ω, χ n ω) from rfl,
      ← Measure.map_map measurable_snd hm, hjoint, Measure.map_snd_prod,
      measure_univ, one_smul]
  rw [hjoint, hfst, hsnd]

/-- Expectation formula for bounded continuous functionals of `(ξ 0 ω, χ 0 ω)` under independent
clamped Rademacher noise. -/
theorem integral_rademacherProd_of_continuous {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    let ν_rad : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let ν : Measure (ℝ × ℝ) := ν_rad.prod ν_rad
    let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
    let ξ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n).1)
    let χ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n).2)
    ∫ ω, F (ξ 0 ω, χ 0 ω) ∂μ =
      (F (-1, -1) + F (-1, 1) + F (1, -1) + F (1, 1)) / 4 := by
  intro ν_rad ν μ ξ χ
  have hnoise := rademacherProd_noiseAssumptions2Joint
  have hm := hnoise.toNoiseAssumptions1.measurable_pair 0
  have hint : Integrable F ν := by
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn hF.continuousOn
    obtain ⟨hS_meas, hfull⟩ := rademacherProd_support_full
    have hae : ∀ᵐ q ∂ν, ‖F q‖ ≤ C := by
      rw [ae_iff]
      refine measure_mono_null (fun q hq ↦ ?_) ((prob_compl_eq_zero_iff hS_meas).mpr hfull)
      by_contra hmem
      simp only [Set.mem_compl_iff, not_not, Set.mem_prod, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hmem
      apply hq; refine hC q ⟨?_, ?_⟩
      · rcases hmem.1 with h | h <;> rw [h] <;> norm_num
      · rcases hmem.2 with h | h <;> rw [h] <;> norm_num
    exact Integrable.of_bound hF.aestronglyMeasurable C hae
  have hmap_int : ∫ ω, F (ξ 0 ω, χ 0 ω) ∂μ =
      ∫ q, F q ∂(Measure.map (fun ω ↦ (ξ 0 ω, χ 0 ω)) μ) :=
    (integral_map hm.aemeasurable hF.aestronglyMeasurable).symm
  rw [hmap_int, hnoise.toNoiseAssumptions1.isIIDSample.map_eq 0, integral_prod _ hint]
  dsimp only [ν_rad]
  simp only [TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul]
  ring

/-- Equal clamped Rademacher noise `χ = ξ` on `(ℕ → ℝ)` satisfies `NoiseAssumptions2Joint`. -/
theorem rademacherDiag_noiseAssumptions2Joint :
    let ν_rad : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let ν : Measure (ℝ × ℝ) := ν_rad.map (fun x : ℝ ↦ (x, x))
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν_rad)
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n))
    NoiseAssumptions2Joint ξ ξ ν μ := by
  intro ν_rad ν μ ξ
  let clamp : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  have hc_meas : Measurable clamp := measurable_const.max (measurable_const.min measurable_id)
  have hmap : ν_rad.map clamp = ν_rad := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hc_meas hs]
    refine measure_congr ?_
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      Measure.map_id] with x hx
    rcases hx with rfl | rfl <;> simp [clamp]
  have hiid : IsIIDSample ξ ν_rad μ :=
    hmap ▸ (isIIDSample_eval_infinitePi (ι := ℕ) ν_rad).comp_measurable hc_meas
  have hbd : ∀ n ω, |ξ n ω| ≤ 1 := fun n ω ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hpos : ν_rad {(1 : ℝ)} = 1 / 2 := by
    simp [ν_rad, TauCeti.Probability.rademacherMeasure_singleton]
  refine NoiseAssumptions2Joint.of_eq hiid hbd fun ε hε ↦ ?_
  exact lt_of_lt_of_le (by rw [hpos]; norm_num)
    (measure_mono fun x hx ↦ by rcases hx with rfl; exact ⟨by linarith, le_rfl⟩)

/-- Expectation formula for functionals of `ξ 0 ω` under clamped scalar Rademacher noise. -/
theorem integral_rademacherDiag {F : ℝ → ℝ} (hF : Measurable F) :
    let ν_rad : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let μ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν_rad)
    let ξ : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n))
    ∫ ω, F (ξ 0 ω) ∂μ = (F (-1) + F 1) / 2 := by
  intro ν_rad μ ξ
  let clamp : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  have hc_meas : Measurable clamp := measurable_const.max (measurable_const.min measurable_id)
  have hmap : ν_rad.map clamp = ν_rad := by
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hc_meas hs]
    refine measure_congr ?_
    filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      Measure.map_id] with x hx
    rcases hx with rfl | rfl <;> simp [clamp]
  have hiid : IsIIDSample ξ ν_rad μ :=
    hmap ▸ (isIIDSample_eval_infinitePi (ι := ℕ) ν_rad).comp_measurable hc_meas
  have hmap_int : ∫ ω, F (ξ 0 ω) ∂μ = ∫ x, F x ∂(Measure.map (ξ 0) μ) :=
    (integral_map (hiid.measurable 0).aemeasurable hF.aestronglyMeasurable).symm
  rw [hmap_int, hiid.map_eq 0]
  dsimp only [ν_rad]
  rw [TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul, smul_eq_mul]
  ring

end RademacherNoiseHelpers

section BoundedTauCounterexample

private lemma pow_one_add_le_exp {u : ℝ} (hu : 0 ≤ 1 + u) (n : ℕ) :
    (1 + u) ^ n ≤ Real.exp ((n : ℝ) * u) :=
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  (pow_le_pow_left₀ hu h1 n).trans_eq (by rw [← Real.exp_nat_mul])

private lemma exp_one_pow (n : ℕ) : Real.exp 1 ^ n = Real.exp (n : ℝ) := by
  rw [← Real.exp_nat_mul, mul_one]

private lemma exp_neg_inv_le {c : ℝ} (d : ℝ) (hd : 0 < d) (hcd : d ≤ Real.exp c) :
    Real.exp (-c) ≤ 1 / d := by
  have hmul : Real.exp (-c) * Real.exp c = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [le_div_iff₀ hd]
  exact (mul_le_mul_of_nonneg_left hcd (Real.exp_pos _).le).trans_eq hmul

private lemma ricker1D_02_map_interval {x : ℝ}
    (hx : x ∈ Set.Icc (0.7 : ℝ) 3.55 ∪ Set.Icc 3.75 16) :
    x * ((1 - (1 / 5 : ℝ)) * Real.exp (4 - 1.1 * x) + 1 / 5) ∈
      Set.Icc (0.7 : ℝ) 3.55 ∪ Set.Icc 3.75 16 := by
  rcases hx with ⟨hx0, hx1⟩ | ⟨hx0, hx1⟩
  · refine Or.inr ⟨?_, ?_⟩
    · rcases le_or_gt x 1.5 with h1 | h1
      · have h2 : (7.38 : ℝ) ≤ Real.exp 2 := by
          have h1e : (2.718 : ℝ) ^ 2 ≤ Real.exp 2 := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← exp_one_pow 2]
            exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 2
          linarith [show (7.38 : ℝ) ≤ (2.718 : ℝ) ^ 2 by norm_num]
        have hexp := h2.trans (Real.exp_le_exp.mpr (by linarith : (2 : ℝ) ≤ 4 - 1.1 * x))
        nlinarith
      · rcases le_or_gt x 2.1 with h2 | h2
        · have h169 : (4.5 : ℝ) ≤ Real.exp 1.69 := by
            have := pow_one_add_le_exp (by norm_num : (0 : ℝ) ≤ 1 + 0.169) 10
            rw [show ((10 : ℕ) : ℝ) * 0.169 = 1.69 by norm_num] at this
            exact le_trans (by norm_num) this
          have hexp := h169.trans (Real.exp_le_exp.mpr (by linarith : (1.69 : ℝ) ≤ 4 - 1.1 * x))
          nlinarith
        · rcases le_or_gt x 2.7 with h3 | h3
          · have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have hexp := h1.trans (Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ 4 - 1.1 * x))
            nlinarith
          · rcases le_or_gt x 3.1 with h4 | h4
            · have hexp := (Real.add_one_le_exp (0.59 : ℝ)).trans
                (Real.exp_le_exp.mpr (by linarith : (0.59 : ℝ) ≤ 4 - 1.1 * x))
              nlinarith
            · rcases le_or_gt x 3.35 with h5 | h5
              · have hexp := (Real.add_one_le_exp (0.315 : ℝ)).trans
                  (Real.exp_le_exp.mpr (by linarith : (0.315 : ℝ) ≤ 4 - 1.1 * x))
                nlinarith
              · rcases le_or_gt x 3.49 with h6 | h6
                · have hexp := (Real.add_one_le_exp (0.161 : ℝ)).trans
                    (Real.exp_le_exp.mpr (by linarith : (0.161 : ℝ) ≤ 4 - 1.1 * x))
                  nlinarith
                · have h0095 : (1.0984 : ℝ) ≤ Real.exp 0.095 := by
                    have := pow_one_add_le_exp (by norm_num : (0 : ℝ) ≤ 1 + 0.02375) 4
                    rw [show ((4 : ℕ) : ℝ) * 0.02375 = 0.095 by norm_num] at this
                    exact le_trans (by norm_num) this
                  have hexp :=
                    h0095.trans (Real.exp_le_exp.mpr (by linarith : (0.095 : ℝ) ≤ 4 - 1.1 * x))
                  nlinarith
    · have hhump := mul_exp_neg_le_exp_neg_one (1.1 * x)
      have hexp3 : Real.exp 3 < 20.1 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← exp_one_pow 3]
        calc Real.exp 1 ^ 3 ≤ (2.7183 : ℝ) ^ 3 :=
              pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 3
          _ < 20.1 := by norm_num
      have hid : x * Real.exp (4 - 1.1 * x) =
          (Real.exp 4 / 1.1) * ((1.1 * x) * Real.exp (-(1.1 * x))) := by
        rw [show 4 - 1.1 * x = 4 + (-(1.1 * x)) by ring, Real.exp_add]; ring
      have h41 : Real.exp 4 * Real.exp (-1) = Real.exp 3 := by
        rw [← Real.exp_add]; norm_num
      have hprod : x * Real.exp (4 - 1.1 * x) ≤ Real.exp 3 / 1.1 := by
        rw [hid]
        calc (Real.exp 4 / 1.1) * ((1.1 * x) * Real.exp (-(1.1 * x)))
            ≤ (Real.exp 4 / 1.1) * Real.exp (-1) := mul_le_mul_of_nonneg_left hhump (by positivity)
          _ = Real.exp 3 / 1.1 := by rw [← h41]; ring
      have hprod2 : x * Real.exp (4 - 1.1 * x) ≤ (20.1 : ℝ) / 1.1 :=
        hprod.trans (div_le_div_of_nonneg_right hexp3.le (by norm_num))
      have hexp_eq : x * ((1 - (1 / 5 : ℝ)) * Real.exp (4 - 1.1 * x) + 1 / 5) =
          (4 / 5) * (x * Real.exp (4 - 1.1 * x)) + (1 / 5) * x := by ring
      linarith
  · refine Or.inl ⟨by nlinarith [Real.exp_pos (4 - 1.1 * x)], ?_⟩
    rcases le_or_gt x 3.88 with h1 | h1
    · have hexp := (Real.exp_le_exp.mpr (by linarith : 4 - 1.1 * x ≤ -0.125)).trans
        (exp_neg_inv_le 1.125 (by norm_num) (by linarith [Real.add_one_le_exp (0.125 : ℝ)]))
      nlinarith
    · rcases le_or_gt x 4.2 with h2 | h2
      · have hexp := (Real.exp_le_exp.mpr (by linarith : 4 - 1.1 * x ≤ -0.268)).trans
          (exp_neg_inv_le 1.268 (by norm_num) (by linarith [Real.add_one_le_exp (0.268 : ℝ)]))
        nlinarith
      · rcases le_or_gt x 5.0 with h3 | h3
        · have hexp := (Real.exp_le_exp.mpr (by linarith : 4 - 1.1 * x ≤ -0.62)).trans
            (exp_neg_inv_le 1.62 (by norm_num) (by linarith [Real.add_one_le_exp (0.62 : ℝ)]))
          nlinarith
        · rcases le_or_gt x 6.5 with h4 | h4
          · have h15 : (3.57 : ℝ) ≤ Real.exp 1.5 := by
              have := pow_one_add_le_exp (by norm_num : (0 : ℝ) ≤ 1 + 0.375) 4
              rw [show ((4 : ℕ) : ℝ) * 0.375 = 1.5 by norm_num] at this
              exact le_trans (by norm_num) this
            have hexp := (Real.exp_le_exp.mpr (by linarith : 4 - 1.1 * x ≤ -1.5)).trans
              (exp_neg_inv_le 3.57 (by norm_num) h15)
            nlinarith
          · rcases le_or_gt x 9.0 with h5 | h5
            · have h315 : (20 : ℝ) ≤ Real.exp 3.15 := by
                have h3 : (20 : ℝ) ≤ Real.exp 3 := by
                  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← exp_one_pow 3]
                  calc (20 : ℝ) ≤ (2.718 : ℝ) ^ 3 := by norm_num
                    _ ≤ Real.exp 1 ^ 3 :=
                        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
                exact h3.trans (Real.exp_le_exp.mpr (by norm_num))
              have hexp := (Real.exp_le_exp.mpr (by linarith : 4 - 1.1 * x ≤ -3.15)).trans
                (exp_neg_inv_le 20 (by norm_num) h315)
              nlinarith
            · have h59 : (140 : ℝ) ≤ Real.exp 5.9 := by
                have h5 : (140 : ℝ) ≤ Real.exp 5 := by
                  rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, ← exp_one_pow 5]
                  calc (140 : ℝ) ≤ (2.718 : ℝ) ^ 5 := by norm_num
                    _ ≤ Real.exp 1 ^ 5 :=
                        pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
                exact h5.trans (Real.exp_le_exp.mpr (by norm_num))
              have hexp := (Real.exp_le_exp.mpr (by linarith : 4 - 1.1 * x ≤ -5.9)).trans
                (exp_neg_inv_le 140 (by norm_num) h59)
              nlinarith

private noncomputable def counter4Params : RickerParams :=
  { r := 4, s := 4, a := 1 / 10, b := 1 / 10, a_pos := by norm_num, a_lt_one := by norm_num,
    b_pos := by norm_num, b_lt_one := by norm_num, as_lt_r := by norm_num, br_lt_s := by norm_num }

private lemma counter4Params_props :
    counter4Params.tildeAlpha = 0 ∧ counter4Params.tildeBeta = 0 ∧
      counter4Params.rho1 ∈ Set.Ioo (0.76 : ℝ) 0.77 ∧
      counter4Params.rho2 ∈ Set.Ioo (0.76 : ℝ) 0.77 ∧
      counter4Params.p = 40 / 11 ∧ counter4Params.q = 40 / 11 ∧
      (![1, 1] : Fin 2 → ℝ) ∈ counter4Params.D 0 0 := by
  have hP : counter4Params.r = 4 ∧ counter4Params.s = 4 ∧
      counter4Params.a = 1 / 10 ∧ counter4Params.b = 1 / 10 := ⟨rfl, rfl, rfl, rfl⟩
  have hexp3_gt : 20 < Real.exp 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← exp_one_pow 3]
    calc (20 : ℝ) < (2.718 : ℝ) ^ 3 := by norm_num
      _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 3
  have hexp3_lt : Real.exp 3 < 21 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← exp_one_pow 3]
    calc Real.exp 1 ^ 3 ≤ (2.719 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 3
      _ < 21 := by norm_num
  have hexp2_lo : 7.38 < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
  have hexp2_hi : Real.exp 2 < 7.4 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have htA : counter4Params.tildeAlpha = 0 := by
    rw [RickerParams.tildeAlpha_def, hP.1, hP.2.1, hP.2.2.2]
    norm_num; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have htB : counter4Params.tildeBeta = 0 := by
    rw [RickerParams.tildeBeta_def, hP.1, hP.2.1, hP.2.2.1]
    norm_num; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hrho1 : counter4Params.rho1 ∈ Set.Ioo (0.76 : ℝ) 0.77 := by
    rw [RickerParams.rho1_def, hP.1]; norm_num
    exact ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith),
      (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
  have hrho2 : counter4Params.rho2 ∈ Set.Ioo (0.76 : ℝ) 0.77 := by
    rw [RickerParams.rho2_def, hP.2.1]; norm_num
    exact ⟨(lt_div_iff₀ (by positivity)).mpr (by linarith),
      (div_lt_iff₀ (by positivity)).mpr (by linarith)⟩
  have hp : counter4Params.p = 40 / 11 := by
    rw [RickerParams.p_def, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2]; norm_num
  have hq : counter4Params.q = 40 / 11 := by
    rw [RickerParams.q_def, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2]; norm_num
  have hH1 : counter4Params.curlyH1 0 = Real.exp 3 := by
    rw [RickerParams.curlyH1_apply, RickerParams.H1_apply, hP.1]; norm_num; linarith
  have hH2 : counter4Params.curlyH2 0 = Real.exp 3 := by
    rw [RickerParams.curlyH2_apply, RickerParams.H2_apply, hP.2.1]; norm_num; linarith
  have hexp_neg18 : Real.exp (4 - Real.exp 3 - 0.1 * Real.exp 3) < 1 / 21 := by
    have h18 : (22 : ℝ) ≤ Real.exp 18 := by
      have h3 : (20 : ℝ) < Real.exp 3 := hexp3_gt
      have h6 : 400 ≤ Real.exp 6 := by
        rw [show (6 : ℝ) = 3 + 3 by norm_num, Real.exp_add]; nlinarith
      rw [show (18 : ℝ) = 6 + 6 + 6 by norm_num, Real.exp_add, Real.exp_add]; nlinarith
    exact (Real.exp_le_exp.mpr (by linarith)).trans_lt
      ((exp_neg_inv_le 22 (by norm_num) h18).trans_lt (by norm_num))
  have hf_top : counter4Params.f 0 (counter4Params.curlyH1 0) (counter4Params.curlyH2 0) ≤ 1 := by
    rw [RickerParams.f_def, hH1, hH2, hP.1, hP.2.2.1]; norm_num
    rw [show (4 : ℝ) - Real.exp 3 - 1 / 10 * Real.exp 3 = 4 - Real.exp 3 - 0.1 * Real.exp 3 by
      ring]
    nlinarith [Real.exp_pos (4 - Real.exp 3 - 0.1 * Real.exp 3)]
  have hg_top : counter4Params.g 0 (counter4Params.curlyH1 0) (counter4Params.curlyH2 0) ≤ 1 := by
    rw [RickerParams.g_def, hH1, hH2, hP.2.1, hP.2.2.2]; norm_num
    rw [show (4 : ℝ) - 1 / 10 * Real.exp 3 - Real.exp 3 = 4 - Real.exp 3 - 0.1 * Real.exp 3 by
      ring]
    nlinarith [Real.exp_pos (4 - Real.exp 3 - 0.1 * Real.exp 3)]
  have hc1_le : counter4Params.underlineC1 0 0 ≤ 1 := by
    let S := Set.Icc (counter4Params.c1 0) (counter4Params.curlyH1 0) ×ˢ
      Set.Icc 0 (counter4Params.curlyH2 0)
    have hcont : Continuous (fun z : ℝ × ℝ ↦ counter4Params.f 0 z.1 z.2) := by
      simp only [RickerParams.f_def]; fun_prop
    have hbdd : BddBelow ((fun z : ℝ × ℝ ↦ counter4Params.f 0 z.1 z.2) '' S) :=
      ((isCompact_Icc.prod isCompact_Icc).image hcont).bddBelow
    rw [counter4Params.underlineC1_apply 0 0]
    refine (csInf_le hbdd ⟨(counter4Params.curlyH1 0, counter4Params.curlyH2 0),
      ⟨⟨(counter4Params.c1_lt_curlyH1 0 0).le, le_rfl⟩,
        ⟨(counter4Params.curlyH2_pos 0).le, le_rfl⟩⟩, rfl⟩).trans hf_top
  have hc2_le : counter4Params.underlineC2 0 0 ≤ 1 := by
    let S := Set.Icc 0 (counter4Params.curlyH1 0) ×ˢ
      Set.Icc (counter4Params.c2 0) (counter4Params.curlyH2 0)
    have hcont : Continuous (fun z : ℝ × ℝ ↦ counter4Params.g 0 z.1 z.2) := by
      simp only [RickerParams.g_def]; fun_prop
    have hbdd : BddBelow ((fun z : ℝ × ℝ ↦ counter4Params.g 0 z.1 z.2) '' S) :=
      ((isCompact_Icc.prod isCompact_Icc).image hcont).bddBelow
    rw [counter4Params.underlineC2_apply 0 0]
    refine (csInf_le hbdd ⟨(counter4Params.curlyH1 0, counter4Params.curlyH2 0),
      ⟨⟨(counter4Params.curlyH1_pos 0).le, le_rfl⟩,
        ⟨(counter4Params.c2_lt_curlyH2 0 0).le, le_rfl⟩⟩, rfl⟩).trans hg_top
  refine ⟨htA, htB, hrho1, hrho2, hp, hq, ?_⟩
  rw [RickerParams.mem_D_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hH1, hH2]
  exact ⟨⟨hc1_le, by linarith⟩, ⟨hc2_le, by linarith⟩⟩

/-- Explicit counterexample refuting any uniform deterministic bound `τ ≤ N(δ)` on the first
hitting time into `B(K, δ)` under `StochGlobalCondition` and `NoiseAssumptions2Joint`:
for `counter4Params` (`r = s = 4, a = b = 1/10`), `(α, β, l, lbar) = (1/2, 1/2, 3/10, 3/10)`,
independent Rademacher noise, `u₀ = ![1, 1] ∈ D P.tildeAlpha P.tildeBeta`, and `δ = 1 / 12`, for
every `N : ℕ` the trajectory stays at distance `≥ 1 / 12` from `K` through time `N` with
strictly positive probability `(1 / 4) ^ N > 0`. -/
theorem thm_globstabst0_bounded_tau_counterexample :
    ∃ (P : RickerParams) (α β l lbar : ℝ) (Ω : Type) (_ : MeasurableSpace Ω)
      (ξ χ : ℕ → Ω → ℝ) (ν : Measure (ℝ × ℝ)) (μ : Measure Ω) (u₀ : Fin 2 → ℝ) (δ : ℝ),
      P.tildeAlpha < P.rho1 ∧ P.tildeBeta < P.rho2 ∧
      P.StochGlobalCondition α β l lbar ∧
      NoiseAssumptions2Joint ξ χ ν μ ∧ IndepFun (ξ 0) (χ 0) μ ∧
      (∀ i : Fin 2, 0 < u₀ i) ∧ u₀ ∈ P.D P.tildeAlpha P.tildeBeta ∧ 0 < δ ∧
      (∀ N : ℕ, 0 < μ {ω | ∀ k ≤ N,
        δ ≤ ‖P.stochTrajectory α β l lbar ξ χ u₀ ω k - P.equilibrium‖}) ∧
      (∀ N : ℕ, ¬ ∀ᵐ ω ∂μ,
        P.firstHitBall (LinearEquiv.refl ℝ (Fin 2 → ℝ)) α β l lbar ξ χ u₀ δ ω ≤
          (N : WithTop ℕ)) ∧
      (∀ N : ℕ, ¬ ∀ᵐ ω ∂μ, ∃ k ≤ N,
        ‖WithLp.toLp 2 (P.stochTrajectory α β l lbar ξ χ u₀ ω k - P.equilibrium)‖ < δ) := by
  obtain ⟨htA, htB, hrho1, hrho2, hp, hq, hu0D⟩ := counter4Params_props
  let ν_rad : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let ν : Measure (ℝ × ℝ) := ν_rad.prod ν_rad
  let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let ξ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n).1)
  let χ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n).2)
  have hnoise := rademacherProd_noiseAssumptions2Joint
  have hind := rademacherProd_indepFun 0
  have hcond : counter4Params.StochGlobalCondition (1 / 2) (1 / 2) (3 / 10) (3 / 10) := by
    rw [RickerParams.stochGlobalCondition_iff, htA, htB]
    exact ⟨⟨by linarith [hrho1.2], by linarith [hrho1.1]⟩,
      ⟨by linarith [hrho1.2], lt_min (by norm_num) (by norm_num)⟩,
      ⟨by linarith [hrho2.2], by linarith [hrho2.1]⟩,
      ⟨by linarith [hrho2.2], lt_min (by norm_num) (by norm_num)⟩⟩
  let u₀ : Fin 2 → ℝ := ![1, 1]
  have hu₀_pos : ∀ i : Fin 2, 0 < u₀ i := fun i ↦ by fin_cases i <;> norm_num [u₀]
  have hu₀_mem : u₀ ∈ counter4Params.D counter4Params.tildeAlpha counter4Params.tildeBeta := by
    rwa [htA, htB]
  let I : Set ℝ := Set.Icc (0.7 : ℝ) 3.55 ∪ Set.Icc 3.75 16
  have hdist : ∀ x ∈ I, (1 / 12 : ℝ) ≤ |x - 40 / 11| := fun x hx ↦ by
    rcases hx with ⟨_, hx1⟩ | ⟨hx0, _⟩
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  let E (N : ℕ) : Set (ℕ → ℝ × ℝ) :=
    ⋂ k < N, (fun ω ↦ (ξ (k + 1) ω, χ (k + 1) ω)) ⁻¹' {((-1 : ℝ), -1)}
  have hE_meas (N : ℕ) : MeasurableSet (E N) :=
    MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_singleton ((-1 : ℝ), -1)).preimage
        (hnoise.toNoiseAssumptions1.measurable_pair (k + 1))
  have hE_pos (N : ℕ) : 0 < μ (E N) := by
    have hshift : IsIIDSample (fun k ω ↦ (ξ (k + 1) ω, χ (k + 1) ω)) ν μ :=
      hnoise.toNoiseAssumptions1.isIIDSample.comp_injective Nat.succ_injective
    have hμE : μ (E N) = ν {((-1 : ℝ), -1)} ^ N :=
      hshift.measure_iInter_preimage_eq (measurableSet_singleton ((-1 : ℝ), -1)) N
    have hneg : TauCeti.Probability.rademacherMeasure {(-1 : ℝ)} = 1 / 2 := by
      simp [TauCeti.Probability.rademacherMeasure_singleton]
    have h11 : ν {((-1 : ℝ), -1)} = 1 / 4 := by
      rw [show ({((-1 : ℝ), -1)} : Set (ℝ × ℝ)) = {-1} ×ˢ {-1} by ext ⟨a, b⟩; simp,
        Measure.prod_prod]
      dsimp only [ν_rad]
      rw [hneg]
      rw [show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
        show (1 / 4 : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) by push_cast; rfl, ← ENNReal.coe_mul]
      congr 1; norm_num
    rw [hμE, h11]; exact ENNReal.pow_pos (by norm_num) N
  have hE_traj (N : ℕ) {ω : ℕ → ℝ × ℝ} (hω : ω ∈ E N) : ∀ k ≤ N,
      counter4Params.stochTrajectory (1 / 2) (1 / 2) (3 / 10) (3 / 10) ξ χ u₀ ω k 0 =
        counter4Params.stochTrajectory (1 / 2) (1 / 2) (3 / 10) (3 / 10) ξ χ u₀ ω k 1 ∧
      counter4Params.stochTrajectory (1 / 2) (1 / 2) (3 / 10) (3 / 10) ξ χ u₀ ω k 0 ∈ I := by
    intro k hk
    induction k with
    | zero =>
      rw [RickerParams.stochTrajectory_zero]
      exact ⟨rfl, Or.inl ⟨by norm_num [u₀], by norm_num [u₀]⟩⟩
    | succ k ih =>
      obtain ⟨heq_k, hmem_k⟩ := ih (Nat.le_of_succ_le hk)
      have hk_pair := mem_iInter₂.mp hω k hk
      simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq] at hk_pair
      have hα_val : (1 / 2 : ℝ) + 3 / 10 * ξ (k + 1) ω = 1 / 5 := by rw [hk_pair.1]; norm_num
      have hβ_val : (1 / 2 : ℝ) + 3 / 10 * χ (k + 1) ω = 1 / 5 := by rw [hk_pair.2]; norm_num
      have hP : counter4Params.r = 4 ∧ counter4Params.s = 4 ∧
          counter4Params.a = 1 / 10 ∧ counter4Params.b = 1 / 10 := ⟨rfl, rfl, rfl, rfl⟩
      let u := counter4Params.stochTrajectory (1 / 2) (1 / 2) (3 / 10) (3 / 10) ξ χ u₀ ω k
      have hu0 : counter4Params.stochTrajectory (1 / 2) (1 / 2) (3 / 10) (3 / 10) ξ χ u₀ ω
          (k + 1) 0 = u 0 * ((1 - 1 / 5) * Real.exp (4 - 1.1 * u 0) + 1 / 5) := by
        rw [RickerParams.stochTrajectory_succ, RickerParams.pbcMap_zero, RickerParams.f_def,
          hα_val, hP.1, hP.2.2.1]
        dsimp only [u]; rw [← heq_k]; ring_nf
      have hu1 : counter4Params.stochTrajectory (1 / 2) (1 / 2) (3 / 10) (3 / 10) ξ χ u₀ ω
          (k + 1) 1 = u 0 * ((1 - 1 / 5) * Real.exp (4 - 1.1 * u 0) + 1 / 5) := by
        rw [RickerParams.stochTrajectory_succ, RickerParams.pbcMap_one, RickerParams.g_def,
          hβ_val, hP.2.1, hP.2.2.2]
        dsimp only [u]; rw [← heq_k]; ring_nf
      rw [hu0, hu1]; exact ⟨rfl, ricker1D_02_map_interval hmem_k⟩
  have hE_norm (N : ℕ) {ω : ℕ → ℝ × ℝ} (hω : ω ∈ E N) (k : ℕ) (hk : k ≤ N) :
      (1 / 12 : ℝ) ≤
        ‖counter4Params.stochTrajectory (1 / 2) (1 / 2) (3 / 10) (3 / 10) ξ χ u₀ ω k -
          counter4Params.equilibrium‖ := by
    have h0 := hdist _ (hE_traj N hω k hk).2
    have hcoord :
        |(counter4Params.stochTrajectory (1 / 2) (1 / 2) (3 / 10) (3 / 10) ξ χ u₀ ω k -
            counter4Params.equilibrium) 0| ≤
          ‖counter4Params.stochTrajectory (1 / 2) (1 / 2) (3 / 10) (3 / 10) ξ χ u₀ ω k -
            counter4Params.equilibrium‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm
        (counter4Params.stochTrajectory (1 / 2) (1 / 2) (3 / 10) (3 / 10) ξ χ u₀ ω k -
          counter4Params.equilibrium) (0 : Fin 2)
    simp only [Pi.sub_apply, RickerParams.equilibrium_zero, hp] at hcoord
    exact h0.trans hcoord
  refine ⟨counter4Params, 1 / 2, 1 / 2, 3 / 10, 3 / 10, ℕ → ℝ × ℝ, inferInstance, ξ, χ, ν, μ,
    u₀, 1 / 12, by linarith [hrho1.1, htA], by linarith [hrho2.1, htB], hcond, hnoise, hind,
    hu₀_pos, hu₀_mem, by norm_num, fun N ↦ ?_, fun N hae ↦ ?_, fun N hae ↦ ?_⟩
  · exact (hE_pos N).trans_le (measure_mono fun ω hω k hk ↦ hE_norm N hω k hk)
  · have hzero : μ (E N) = 0 := by
      refine measure_mono_null (fun ω hω ↦ show ¬ _ from fun hτ ↦ ?_) (ae_iff.mp hae)
      cases hval : counter4Params.firstHitBall (LinearEquiv.refl ℝ (Fin 2 → ℝ))
          (1 / 2) (1 / 2) (3 / 10) (3 / 10) ξ χ u₀ (1 / 12) ω with
      | top =>
        rw [hval] at hτ
        exact absurd hτ (not_le_of_gt (WithTop.coe_lt_top N))
      | coe k =>
        rw [hval] at hτ
        have hk_le : k ≤ N := WithTop.coe_le_coe.mp hτ
        have hlt := counter4Params.norm_sub_equilibrium_lt_of_firstHitBall_eq_coe
          (LinearEquiv.refl ℝ (Fin 2 → ℝ)) hval
        change ‖counter4Params.stochTrajectory (1 / 2) (1 / 2) (3 / 10) (3 / 10) ξ χ u₀ ω k -
          counter4Params.equilibrium‖ < 1 / 12 at hlt
        linarith [hE_norm N hω k hk_le]
    exact (hE_pos N).ne' hzero
  · have hzero : μ (E N) = 0 := by
      refine measure_mono_null (fun ω hω ↦ show ¬ _ from fun hex ↦ ?_) (ae_iff.mp hae)
      obtain ⟨k, hk_le, hlt⟩ := hex
      have h0 :
          ‖counter4Params.stochTrajectory (1 / 2) (1 / 2) (3 / 10) (3 / 10) ξ χ u₀ ω k -
              counter4Params.equilibrium‖ ≤
            ‖WithLp.toLp 2 (counter4Params.stochTrajectory (1 / 2) (1 / 2) (3 / 10) (3 / 10)
              ξ χ u₀ ω k - counter4Params.equilibrium)‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have hsq :
            ‖(counter4Params.stochTrajectory (1 / 2) (1 / 2) (3 / 10) (3 / 10) ξ χ u₀ ω k -
                counter4Params.equilibrium) i‖ ^ 2 ≤
              ‖(counter4Params.stochTrajectory (1 / 2) (1 / 2) (3 / 10) (3 / 10) ξ χ u₀ ω k -
                counter4Params.equilibrium) 0‖ ^ 2 +
              ‖(counter4Params.stochTrajectory (1 / 2) (1 / 2) (3 / 10) (3 / 10) ξ χ u₀ ω k -
                counter4Params.equilibrium) 1‖ ^ 2 := by
          fin_cases i
          · exact le_add_of_nonneg_right (sq_nonneg _)
          · exact le_add_of_nonneg_left (sq_nonneg _)
        calc ‖_‖ = Real.sqrt (‖_‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hsq
      linarith [hE_norm N hω k hk_le, h0.trans_lt hlt]
    exact (hE_pos N).ne' hzero

/-- Concrete joint non-vacuity witness for `RickerParams.thm_globstabst0_b`: on `counter4Params`,
`(α, β, l, lbar) = (7/10, 7/10, 1/5, 1/5)` satisfies `StochGlobalCondition` (with both mean
controls strictly below `ρ₁, ρ₂`), independent Rademacher noise satisfies `NoiseAssumptions2Joint`,
the expected log `ℓ^∞`-norm of `J_{α + l ξ₀, β + lbar χ₀}` is `(1 / 4) ln (37 / 55) < 0`, and
trajectories starting at `u₀ = ![1, 1] ≠ K` converge to `K` almost surely. -/
theorem exists_thm_globstabst0_witness :
    ∃ (P : RickerParams) (α β l lbar : ℝ) (Ω : Type) (_ : MeasurableSpace Ω)
      (ξ χ : ℕ → Ω → ℝ) (ν : Measure (ℝ × ℝ)) (μ : Measure Ω)
      (e : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (u₀ : Fin 2 → ℝ),
      P.tildeAlpha < P.rho1 ∧ P.tildeBeta < P.rho2 ∧
      P.StochGlobalCondition α β l lbar ∧
      NoiseAssumptions2Joint ξ χ ν μ ∧ IndepFun (ξ 0) (χ 0) μ ∧
      (∫ ω, Real.log ‖RickerParams.conjCLM e
        (P.pbcJacobian (α + l * ξ 0 ω) (β + lbar * χ 0 ω))‖ ∂μ < 0) ∧
      (∀ i : Fin 2, 0 < u₀ i) ∧ u₀ ≠ P.equilibrium ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ P.stochTrajectory α β l lbar ξ χ u₀ ω n)
        atTop (𝓝 P.equilibrium) := by
  obtain ⟨htA, htB, hrho1, hrho2, hp, hq, _⟩ := counter4Params_props
  let ν_rad : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let ν : Measure (ℝ × ℝ) := ν_rad.prod ν_rad
  let μ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let ξ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n).1)
  let χ : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun n ω ↦ max (-1) (min 1 (ω n).2)
  let e := LinearEquiv.refl ℝ (Fin 2 → ℝ)
  have hnoise := rademacherProd_noiseAssumptions2Joint
  have hind := rademacherProd_indepFun 0
  have hα_lt : counter4Params.tildeAlpha < counter4Params.rho1 := by linarith [htA, hrho1.1]
  have hβ_lt : counter4Params.tildeBeta < counter4Params.rho2 := by linarith [htB, hrho2.1]
  have hcond : counter4Params.StochGlobalCondition (7 / 10) (7 / 10) (1 / 5) (1 / 5) := by
    rw [RickerParams.stochGlobalCondition_iff, htA, htB]
    exact ⟨⟨by linarith [hrho1.2], by linarith [hrho1.1]⟩,
      ⟨by linarith [hrho1.2], lt_min (by norm_num) (by norm_num)⟩,
      ⟨by linarith [hrho2.2], by linarith [hrho2.1]⟩,
      ⟨by linarith [hrho2.2], lt_min (by norm_num) (by norm_num)⟩⟩
  let F : ℝ × ℝ → ℝ := fun q ↦
    Real.log ‖RickerParams.conjCLM e (counter4Params.pbcJacobian (7 / 10 + 1 / 5 * q.1)
      (7 / 10 + 1 / 5 * q.2))‖
  have hF_cont : Continuous F :=
    (counter4Params.continuous_log_norm_conjCLM_pbcJacobian e).comp
      (f := fun q : ℝ × ℝ ↦ (7 / 10 + 1 / 5 * q.1, 7 / 10 + 1 / 5 * q.2)) (by fun_prop)
  have hP : counter4Params.a = 1 / 10 ∧ counter4Params.b = 1 / 10 := ⟨rfl, rfl⟩
  have hnorm_half_half :
      ‖RickerParams.conjCLM e (counter4Params.pbcJacobian (7 / 10 + 1 / 5 * (-1))
        (7 / 10 + 1 / 5 * (-1)))‖ = 1 := by
    rw [RickerParams.norm_conjCLM_refl,
      counter4Params.pbcJacobian_linftyOpNorm (by norm_num) (by norm_num),
      RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, hP.1, hP.2]
    norm_num
  have hnorm_half_nine :
      ‖RickerParams.conjCLM e (counter4Params.pbcJacobian (7 / 10 + 1 / 5 * (-1))
        (7 / 10 + 1 / 5 * 1))‖ = 1 := by
    rw [RickerParams.norm_conjCLM_refl,
      counter4Params.pbcJacobian_linftyOpNorm (by norm_num) (by norm_num),
      RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, hP.1, hP.2]
    norm_num
  have hnorm_nine_half :
      ‖RickerParams.conjCLM e (counter4Params.pbcJacobian (7 / 10 + 1 / 5 * 1)
        (7 / 10 + 1 / 5 * (-1)))‖ = 1 := by
    rw [RickerParams.norm_conjCLM_refl,
      counter4Params.pbcJacobian_linftyOpNorm (by norm_num) (by norm_num),
      RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, hP.1, hP.2]
    norm_num
  have hnorm_nine_nine :
      ‖RickerParams.conjCLM e (counter4Params.pbcJacobian (7 / 10 + 1 / 5 * 1)
        (7 / 10 + 1 / 5 * 1))‖ = 37 / 55 := by
    rw [RickerParams.norm_conjCLM_refl,
      counter4Params.pbcJacobian_linftyOpNorm (by norm_num) (by norm_num),
      RickerParams.pAlpha_def, RickerParams.qBeta_def, hp, hq, hP.1, hP.2]
    norm_num
  have hlog :
      ∫ ω, Real.log ‖RickerParams.conjCLM e (counter4Params.pbcJacobian (7 / 10 + 1 / 5 * ξ 0 ω)
        (7 / 10 + 1 / 5 * χ 0 ω))‖ ∂μ < 0 := by
    change ∫ ω, F (ξ 0 ω, χ 0 ω) ∂μ < 0
    rw [integral_rademacherProd_of_continuous hF_cont]
    dsimp [F]
    rw [hnorm_half_half, hnorm_half_nine, hnorm_nine_half, hnorm_nine_nine, Real.log_one]
    have hlog_neg : Real.log (37 / 55) < 0 := Real.log_neg (by norm_num) (by norm_num)
    linarith
  let u₀ : Fin 2 → ℝ := ![1, 1]
  have hu₀_pos : ∀ i : Fin 2, 0 < u₀ i := fun i ↦ by fin_cases i <;> norm_num [u₀]
  have hu₀_ne : u₀ ≠ counter4Params.equilibrium := fun heq ↦ by
    have h0 : u₀ 0 = counter4Params.equilibrium 0 := congrFun heq 0
    rw [RickerParams.equilibrium_zero, hp] at h0; norm_num [u₀] at h0
  exact ⟨counter4Params, 7 / 10, 7 / 10, 1 / 5, 1 / 5, ℕ → ℝ × ℝ, inferInstance, ξ, χ, ν, μ,
    e, u₀, hα_lt, hβ_lt, hcond, hnoise, hind, hlog, hu₀_pos, hu₀_ne,
    counter4Params.thm_globstabst0_b e hα_lt hβ_lt hcond hnoise hlog hu₀_pos⟩

end BoundedTauCounterexample

end Papers.arxiv_2512_10919
