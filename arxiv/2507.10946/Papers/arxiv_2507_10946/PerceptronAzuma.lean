module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alina Ene, Huy Le Nguyen, Ta Duy Nguyen,
   Adrian Vladu, "Solving Linear Programs with Differential Privacy", arXiv:2507.10946,
   https://arxiv.org/abs/2507.10946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_10946.PerceptronPrivacy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Moments.Azuma

/-!
# Perceptron Iterate Concentration and Solution Guarantees (Section 3.3, Part 1)

This module formalizes the Gaussian/Laplace tail helpers and the martingale concentration claims
from Section 3.3 of Alina Ene, Huy Le Nguyen, Ta Duy Nguyen, and Adrian Vladu,
*Solving Linear Programs with Differential Privacy* (`arXiv:2507.10946`):

* Gaussian characteristic function, symmetry (`gaussianNoise_map_neg`), sum law
  (`map_sum_gaussianNoise`), and simplified Laurent–Massart tail (`gaussianNoise_five_d_tail`).
* **Lemma `lem:solution-guarantee`** (`main.tex:569-574, 623-636`): `laplace_solution_guarantee`
  and `aboveThresholdNoise_good_prob`.
* **Claim `claim:solution-length-bound`** (`main.tex:641-726`): `perceptronIterateGen_norm_bound`
  (proved for any measurable `uFn` with `‖uFn x‖ ≤ 1` and `⟪x, uFn x⟫ ≤ 0`, using a repaired
  symmetric two-sided good event `M_t` and Azuma's inequality from TauCeti) and its
  specialization `solution_length_bound` for `uAvg A`.
* **Claim `claim:coefficient-length-bound`** (`main.tex:728-747`): `avg_update_length_bound`
  and `coefficient_length_bound` (`‖∑ λ̄ᵢ āᵢ‖ ≤ 11 / √T` with probability at least `1 - 3 β / τ`).
-/

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory

public section

namespace Papers.arxiv_2507_10946

/-! ### Gaussian Noise Characteristic Function, Symmetry, and Sum Law -/

/-- Characteristic function of isotropic Gaussian noise `gaussianNoise d σ`. -/
theorem charFun_gaussianNoise (d : ℕ) (σ : ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    charFun (gaussianNoise d σ) t = Complex.exp (-((σ * ‖t‖) ^ 2 : ℂ) / 2) := by
  rw [show charFun (gaussianNoise d σ) t =
      charFun ((gaussianNoise d σ).map (fun x ↦ ⟪t, x⟫)) (1 : ℝ) by
    have hcomm : (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪x, t⟫) = fun x ↦ ⟪t, x⟫ := by
      ext x; exact (real_inner_comm x t).symm
    have hid := charFun_map_eq_charFun_map_inner_one (μ := gaussianNoise d σ)
      (Y := id) aemeasurable_id t
    simpa [Measure.map_id, hcomm] using hid]
  rw [map_inner_gaussianNoise σ t, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  congr 1
  push_cast
  ring

/-- `gaussianNoise d 1` equals `stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem gaussianNoise_one_eq_stdGaussian (d : ℕ) :
    gaussianNoise d 1 = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_gaussianNoise, charFun_stdGaussian]
  congr 1
  push_cast
  ring

/-- Isotropic Gaussian noise `gaussianNoise d σ` is invariant under negation `x ↦ -x`. -/
theorem gaussianNoise_map_neg (d : ℕ) (σ : ℝ) :
    (gaussianNoise d σ).map Neg.neg = gaussianNoise d σ := by
  have : IsProbabilityMeasure ((gaussianNoise d σ).map Neg.neg) :=
    (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun ?_
  ext t
  have hneg : (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = ((-1 : ℝ) • ·) := by
    ext x; simp
  rw [hneg, charFun_map_smul, charFun_gaussianNoise, charFun_gaussianNoise]
  congr 1
  simp

/-- The sum of `T` i.i.d. `N(0, σ² I_d)` vectors has law `N(0, T σ² I_d)`. -/
theorem map_sum_gaussianNoise (d T : ℕ) (σ : ℝ) :
    (Measure.pi fun _ : Fin T ↦ gaussianNoise d σ).map (fun η ↦ ∑ t : Fin T, η t) =
      gaussianNoise d (Real.sqrt T * σ) := by
  have hmeas : Measurable (fun η : Fin T → EuclideanSpace ℝ (Fin d) ↦ ∑ t : Fin T, η t) :=
    Finset.measurable_sum Finset.univ fun t _ ↦ measurable_pi_apply t
  have : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin T ↦ gaussianNoise d σ).map (fun η ↦ ∑ t : Fin T, η t)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun ?_
  ext u
  rw [charFun_map_sum_pi_eq_prod (fun _ : Fin T ↦ gaussianNoise d σ), Finset.prod_apply,
      charFun_gaussianNoise]
  simp_rw [charFun_gaussianNoise]
  rw [Finset.prod_const, Finset.card_fin, ← Complex.exp_nat_mul]
  congr 1
  have hsq : (Real.sqrt (T : ℝ)) ^ 2 = (T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg T)
  have hmul : ((Real.sqrt (T : ℝ) * σ : ℝ) : ℂ) ^ 2 = (T : ℂ) * (σ : ℂ) ^ 2 := by
    have hr : (Real.sqrt (T : ℝ) * σ) ^ 2 = (T : ℝ) * σ ^ 2 := by rw [mul_pow, hsq]
    exact_mod_cast hr
  rw [mul_pow, mul_pow, hmul]
  ring

/-- Simplified `5 σ² d a` tail bound for `N(0, σ² I_d)` when `d ≥ 1` and `a ≥ 1`
(Fact `fact`, `main.tex:651, 679`). -/
theorem gaussianNoise_five_d_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d) {X : Ω → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hσ : 0 < σ) (hX : HasLaw X (gaussianNoise d σ) P) {a : ℝ} (ha : 1 ≤ a) :
    P.real {ω | 5 * σ ^ 2 * d * a ≤ ‖X ω‖ ^ 2} ≤ Real.exp (-a) := by
  have hda : (d : ℝ) + 2 * Real.sqrt ((d : ℝ) * a) + 2 * a ≤ 5 * (d : ℝ) * a := by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    have hda1 : (1 : ℝ) ≤ (d : ℝ) * a := by nlinarith
    have hsq : Real.sqrt ((d : ℝ) * a) ≤ (d : ℝ) * a := by
      calc Real.sqrt ((d : ℝ) * a)
          ≤ Real.sqrt (((d : ℝ) * a) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (d : ℝ) * a := Real.sqrt_sq (by linarith)
    nlinarith
  have hsub : {ω | 5 * σ ^ 2 * (d : ℝ) * a ≤ ‖X ω‖ ^ 2} ⊆
      {ω | σ ^ 2 * ((d : ℝ) + 2 * Real.sqrt ((d : ℝ) * a) + 2 * a) ≤ ‖X ω‖ ^ 2} := by
    intro ω hω
    have hmul : σ ^ 2 * ((d : ℝ) + 2 * Real.sqrt ((d : ℝ) * a) + 2 * a) ≤
        5 * σ ^ 2 * (d : ℝ) * a := by
      have := mul_le_mul_of_nonneg_left hda (sq_nonneg σ)
      linarith
    exact hmul.trans hω
  exact (measureReal_mono hsub).trans (gaussianNoise_norm_sq_tail hσ hX (by linarith))

/-! ### Laplace and `AboveThreshold` Tail Bounds (Lemma `lem:solution-guarantee`) -/

/-- Two-sided tail of `Lap(0, b)`: for `b > 0` and `t ≥ 0`, `Pr[|X| > t] ≤ exp (-t / b)`. -/
theorem laplaceMeasure_abs_gt_le {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (laplaceMeasure 0 b).real {x : ℝ | t < |x|} ≤ Real.exp (-t / b) := by
  have : IsProbabilityMeasure (laplaceMeasure 0 b) := isProbabilityMeasure_laplaceMeasure hb 0
  have hsub : {x : ℝ | t < |x|} ⊆ Set.Ioi t ∪ Set.Iic (-t) := by
    intro x (hx : t < |x|)
    rcases lt_abs.mp hx with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (show x ≤ -t by linarith)
  calc (laplaceMeasure 0 b).real {x : ℝ | t < |x|}
      ≤ (laplaceMeasure 0 b).real (Set.Ioi t ∪ Set.Iic (-t)) := measureReal_mono hsub
    _ ≤ (laplaceMeasure 0 b).real (Set.Ioi t) + (laplaceMeasure 0 b).real (Set.Iic (-t)) :=
        measureReal_union_le _ _
    _ = Real.exp (-t / b) / 2 + Real.exp (-t / b) / 2 := by
        rw [laplaceMeasure_zero_Ioi hb ht, laplaceMeasure_zero_Iic_neg hb ht]
    _ = Real.exp (-t / b) := by ring

/-- **Lemma `lem:solution-guarantee`** (`main.tex:569-574, 623-636`): if the true violated count
`m` satisfies `m ≥ ν + shift + (log (1 / β)) / ε`, then the noisy halting test
`m + Lap(1 / ε) - shift ≤ ν` triggers with probability at most `β` (in fact `β / 2`). -/
theorem laplace_solution_guarantee {ε β ν shift m : ℝ}
    (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hm : ν + shift + Real.log (1 / β) / ε ≤ m) :
    (laplaceMeasure 0 (1 / ε)).real {ξ : ℝ | m + ξ - shift ≤ ν} ≤ β := by
  have hb : 0 < 1 / ε := div_pos one_pos hε
  have : IsProbabilityMeasure (laplaceMeasure 0 (1 / ε)) :=
    isProbabilityMeasure_laplaceMeasure hb 0
  set t : ℝ := Real.log (1 / β) / ε
  have ht : 0 ≤ t := by
    refine div_nonneg (Real.log_nonneg ?_) hε.le
    rw [one_le_div hβ0]; exact hβ1
  have hsub : {ξ : ℝ | m + ξ - shift ≤ ν} ⊆ Set.Iic (-t) := by
    intro ξ (hξ : m + ξ - shift ≤ ν)
    change ξ ≤ -t
    linarith
  calc (laplaceMeasure 0 (1 / ε)).real {ξ : ℝ | m + ξ - shift ≤ ν}
      ≤ (laplaceMeasure 0 (1 / ε)).real (Set.Iic (-t)) := measureReal_mono hsub
    _ = Real.exp (-t / (1 / ε)) / 2 := laplaceMeasure_zero_Iic_neg hb ht
    _ = β / 2 := by
        have hexp : -t / (1 / ε) = Real.log β := by
          dsimp only [t]
          rw [Real.log_div one_ne_zero hβ0.ne', Real.log_one]
          have hεne : ε ≠ 0 := hε.ne'
          field_simp; ring
        rw [hexp, Real.exp_log hβ0]
    _ ≤ β := by linarith

/-- High-probability uniform noise bound for `aboveThresholdNoise m ε`: for `m ≥ 1`, `ε > 0`,
`0 < β ≤ 1`, letting `s = (4 / ε) * log (4 m / β)`, the threshold noise satisfies `|ω.1| ≤ s / 2`
and every query noise satisfies `|ω.2 i| ≤ s` simultaneously with probability at least `1 - β`. -/
theorem aboveThresholdNoise_good_prob {m : ℕ} (hm : 0 < m) {ε β : ℝ}
    (hε : 0 < ε) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    let s : ℝ := (4 / ε) * Real.log (4 * (m : ℝ) / β)
    1 - β ≤ (aboveThresholdNoise m ε).real
      {ω : ℝ × (Fin m → ℝ) | |ω.1| ≤ s / 2 ∧ ∀ i : Fin m, |ω.2 i| ≤ s} := by
  dsimp only
  set s : ℝ := (4 / ε) * Real.log (4 * (m : ℝ) / β)
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have harg : (4 : ℝ) ≤ 4 * (m : ℝ) / β := by rw [le_div_iff₀ hβ0]; nlinarith
  have hlog_pos : 0 < Real.log (4 * (m : ℝ) / β) := Real.log_pos (by linarith)
  have hs_pos : 0 < s := by positivity
  have hb1 : 0 < 2 / ε := by positivity
  have hb2 : 0 < 4 / ε := by positivity
  have hprob1 : IsProbabilityMeasure (laplaceMeasure 0 (2 / ε)) :=
    isProbabilityMeasure_laplaceMeasure hb1 0
  have hprob2 : IsProbabilityMeasure (laplaceMeasure 0 (4 / ε)) :=
    isProbabilityMeasure_laplaceMeasure hb2 0
  have hprobP : IsProbabilityMeasure (aboveThresholdNoise m ε) := by
    rw [aboveThresholdNoise_eq_prod]; infer_instance
  let B0 : Set (ℝ × (Fin m → ℝ)) := {ω | s / 2 < |ω.1|}
  let Bi : Fin m → Set (ℝ × (Fin m → ℝ)) := fun i ↦ {ω | s < |ω.2 i|}
  let G : Set (ℝ × (Fin m → ℝ)) :=
    {ω : ℝ × (Fin m → ℝ) | |ω.1| ≤ s / 2 ∧ ∀ i : Fin m, |ω.2 i| ≤ s}
  have hG_meas : MeasurableSet G := by
    have hGeq : G = {ω : ℝ × (Fin m → ℝ) | |ω.1| ≤ s / 2} ∩
        {ω : ℝ × (Fin m → ℝ) | ∀ i : Fin m, |ω.2 i| ≤ s} := rfl
    rw [hGeq]
    have hfst : Measurable (fun ω : ℝ × (Fin m → ℝ) ↦ |ω.1|) :=
      continuous_abs.measurable.comp measurable_fst
    refine MeasurableSet.inter (measurableSet_le hfst measurable_const) ?_
    have heq : {ω : ℝ × (Fin m → ℝ) | ∀ i : Fin m, |ω.2 i| ≤ s} =
        ⋂ i : Fin m, {ω : ℝ × (Fin m → ℝ) | |ω.2 i| ≤ s} := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_le (continuous_abs.measurable.comp
        ((measurable_pi_apply i).comp measurable_snd)) measurable_const
  have hcompl_sub : Gᶜ ⊆ B0 ∪ ⋃ i : Fin m, Bi i := by
    intro ω hω
    by_cases h1 : s / 2 < |ω.1|
    · exact Or.inl h1
    · right
      have h1' : |ω.1| ≤ s / 2 := not_lt.mp h1
      by_contra hall
      simp only [Set.mem_iUnion, Bi, Set.mem_ofPred_eq, not_exists, not_lt] at hall
      exact hω ⟨h1', hall⟩
  have hB0 : (aboveThresholdNoise m ε).real B0 ≤ β / (4 * m) := by
    rw [aboveThresholdNoise_eq_prod]
    have hpre : B0 = {x : ℝ | s / 2 < |x|} ×ˢ Set.univ := by ext ω; simp [B0]
    rw [hpre, measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
    calc (laplaceMeasure 0 (2 / ε)).real {x : ℝ | s / 2 < |x|}
        ≤ Real.exp (-(s / 2) / (2 / ε)) := laplaceMeasure_abs_gt_le hb1 (by positivity)
      _ = β / (4 * m) := by
          have hexp : -(s / 2) / (2 / ε) = -Real.log (4 * (m : ℝ) / β) := by
            dsimp only [s]; field_simp; ring
          rw [hexp, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hBi : ∀ i : Fin m, (aboveThresholdNoise m ε).real (Bi i) ≤ β / (4 * m) := by
    intro i
    rw [aboveThresholdNoise_eq_prod]
    have hpre : Bi i = Set.univ ×ˢ ((Function.eval i) ⁻¹' {x : ℝ | s < |x|}) := by
      ext ω; simp [Bi]
    rw [hpre, measureReal_def, Measure.prod_prod, measure_univ, one_mul]
    have hmp := measurePreserving_eval (fun _ : Fin m ↦ laplaceMeasure 0 (4 / ε)) i
    have hsetm : MeasurableSet {x : ℝ | s < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    rw [hmp.measure_preimage hsetm.nullMeasurableSet, ← measureReal_def]
    calc (laplaceMeasure 0 (4 / ε)).real {x : ℝ | s < |x|}
        ≤ Real.exp (-s / (4 / ε)) := laplaceMeasure_abs_gt_le hb2 hs_pos.le
      _ = β / (4 * m) := by
          have hexp : -s / (4 / ε) = -Real.log (4 * (m : ℝ) / β) := by
            dsimp only [s]; field_simp
          rw [hexp, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have hbad : (aboveThresholdNoise m ε).real Gᶜ ≤ β := by
    have hunion : (aboveThresholdNoise m ε).real (⋃ i : Fin m, Bi i) ≤
        ∑ i : Fin m, (aboveThresholdNoise m ε).real (Bi i) := by
      have hfin : (⋃ i : Fin m, Bi i) = ⋃ i ∈ (Finset.univ : Finset (Fin m)), Bi i := by simp
      rw [hfin]
      exact measureReal_biUnion_finset_le Finset.univ Bi
    calc (aboveThresholdNoise m ε).real Gᶜ
        ≤ (aboveThresholdNoise m ε).real (B0 ∪ ⋃ i : Fin m, Bi i) := measureReal_mono hcompl_sub
      _ ≤ (aboveThresholdNoise m ε).real B0 +
            (aboveThresholdNoise m ε).real (⋃ i : Fin m, Bi i) := measureReal_union_le _ _
      _ ≤ β / (4 * m) + ∑ i : Fin m, (aboveThresholdNoise m ε).real (Bi i) :=
          add_le_add hB0 hunion
      _ ≤ β / (4 * m) + ∑ _i : Fin m, (β / (4 * m)) :=
          add_le_add_right (Finset.sum_le_sum fun i _ ↦ hBi i) _
      _ = β / (4 * m) + β / 4 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          congr 1; field_simp
      _ ≤ β / 4 + β / 4 := by gcongr; nlinarith
      _ ≤ β := by linarith
  have hcompl_eq := probReal_compl_eq_one_sub (μ := aboveThresholdNoise m ε) hG_meas
  linarith

/-! ### Generalized Perceptron Iteration and Measurability -/

/-- Generalized `T`-step noisy Perceptron iterates `x⁽⁰⁾ = 0`, `x⁽ᵗ⁺¹⁾ = x⁽ᵗ⁾ + uFn(x⁽ᵗ⁾) + η⁽ᵗ⁾`
for any update rule `uFn : ℝᵈ → ℝᵈ` and noise sequence `η : Fin T → ℝᵈ`. -/
noncomputable def perceptronIterateGen {d T : ℕ}
    (uFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : Fin T → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 =>
    if h : t < T then
      perceptronIterateGen uFn η t + uFn (perceptronIterateGen uFn η t) + η ⟨t, h⟩
    else
      perceptronIterateGen uFn η t

/-- Algorithm 2 Perceptron iterates (`uFn = uAvg A`). -/
@[expose] noncomputable def perceptronIterate {d T : ℕ} (A : HomogeneousLP d)
    (η : Fin T → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d) :=
  perceptronIterateGen (uAvg A) η

theorem perceptronIterate_eq_gen {d T : ℕ} (A : HomogeneousLP d)
    (η : Fin T → EuclideanSpace ℝ (Fin d)) :
    perceptronIterate A η = perceptronIterateGen (uAvg A) η := by rfl

@[simp]
theorem perceptronIterateGen_zero {d T : ℕ}
    (uFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : Fin T → EuclideanSpace ℝ (Fin d)) :
    perceptronIterateGen uFn η 0 = 0 := by
  rfl

theorem perceptronIterateGen_succ_of_lt {d T : ℕ}
    (uFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : Fin T → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : t < T) :
    perceptronIterateGen uFn η (t + 1) =
      perceptronIterateGen uFn η t + uFn (perceptronIterateGen uFn η t) + η ⟨t, ht⟩ := by
  simp [perceptronIterateGen, ht]

/-- `perceptronIterateGen uFn · t` depends only on coordinates `j < t`. -/
theorem perceptronIterateGen_congr_lt {d T : ℕ}
    (uFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {η₁ η₂ : Fin T → EuclideanSpace ℝ (Fin d)} :
    ∀ t : ℕ, (∀ j : Fin T, j.1 < t → η₁ j = η₂ j) →
      perceptronIterateGen uFn η₁ t = perceptronIterateGen uFn η₂ t
  | 0, _ => rfl
  | t + 1, h => by
    have hprev := perceptronIterateGen_congr_lt uFn t fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    by_cases ht : t < T
    · rw [perceptronIterateGen_succ_of_lt _ _ ht, perceptronIterateGen_succ_of_lt _ _ ht, hprev,
        h ⟨t, ht⟩ (Nat.lt_succ_self t)]
    · simp [perceptronIterateGen, ht, hprev]

/-- Telescoping identity for `perceptronIterateGen`:
`x⁽ᵀ⁾ - ∑_{t : Fin T} η⁽ᵗ⁾ = ∑_{t : Fin T} uFn (x⁽ᵗ⁾)`. -/
theorem perceptronIterateGen_telescope {d T : ℕ}
    (uFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : Fin T → EuclideanSpace ℝ (Fin d)) :
    perceptronIterateGen uFn η T - ∑ t : Fin T, η t =
      ∑ t : Fin T, uFn (perceptronIterateGen uFn η t.1) := by
  have hrec : ∀ k (hk : k ≤ T), perceptronIterateGen uFn η k =
      ∑ t : Fin k, uFn (perceptronIterateGen uFn η t.1) +
        ∑ t : Fin k, η ⟨t.1, lt_of_lt_of_le t.2 hk⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk_lt : k < T := Nat.lt_of_succ_le hk
      rw [perceptronIterateGen_succ_of_lt _ _ hk_lt, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_lt hk_lt)]
      abel
  have hT := hrec T le_rfl
  rw [hT]
  abel

/-- Measurability of `x ↦ (mCount A x : ℝ)`. -/
theorem measurable_mCount {d : ℕ} (A : HomogeneousLP d) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (mCount A x : ℝ)) := by
  classical
  have hL : ∀ L : HomogeneousLP d,
      Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ((L.filter (fun a ↦ decide (⟪normalizeVec a, x⟫ ≤ 0))).length : ℝ)) := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      have hstep : (fun x : EuclideanSpace ℝ (Fin d) ↦
          (((a :: tl).filter (fun b ↦ decide (⟪normalizeVec b, x⟫ ≤ 0))).length : ℝ)) =
          fun x ↦ (if ⟪normalizeVec a, x⟫ ≤ 0 then (1 : ℝ) else 0) +
            ((tl.filter (fun b ↦ decide (⟪normalizeVec b, x⟫ ≤ 0))).length : ℝ) := by
        ext x
        simp only [List.filter_cons]
        by_cases h : ⟪normalizeVec a, x⟫ ≤ 0
        · simp [h]; ring
        · simp [h]
      rw [hstep]
      have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ⟪normalizeVec a, x⟫ ≤ 0} :=
        measurableSet_le (continuous_const.inner continuous_id).measurable measurable_const
      exact (Measurable.ite hset measurable_const measurable_const).add ih
  exact hL A

/-- `uAvg A` is measurable for every homogeneous LP `A`. -/
theorem measurable_uAvg {d : ℕ} (A : HomogeneousLP d) : Measurable (uAvg A) := by
  classical
  have hs_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((perceptronViolatedRows A x).map normalizeVec).sum) := by
    have hL : ∀ L : HomogeneousLP d,
        Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
          ((L.filter (fun a ↦ decide (⟪normalizeVec a, x⟫ ≤ 0))).map normalizeVec).sum) := by
      intro L
      induction L with
      | nil => simp
      | cons a tl ih =>
        have hstep : (fun x : EuclideanSpace ℝ (Fin d) ↦
            (((a :: tl).filter (fun b ↦ decide (⟪normalizeVec b, x⟫ ≤ 0))).map
              normalizeVec).sum) =
            fun x ↦ (if ⟪normalizeVec a, x⟫ ≤ 0 then normalizeVec a else 0) +
              ((tl.filter (fun b ↦ decide (⟪normalizeVec b, x⟫ ≤ 0))).map normalizeVec).sum := by
          ext x
          simp only [List.filter_cons]
          by_cases h : ⟪normalizeVec a, x⟫ ≤ 0 <;> simp [h]
        rw [hstep]
        have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ⟪normalizeVec a, x⟫ ≤ 0} :=
          measurableSet_le (continuous_const.inner continuous_id).measurable measurable_const
        exact (Measurable.ite hset measurable_const measurable_const).add ih
    exact hL A
  exact (measurable_mCount A).inv.smul hs_meas

/-- Measurability of `perceptronIterateGen uFn · t` given `Measurable uFn`. -/
theorem measurable_perceptronIterateGen {d T : ℕ}
    {uFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : Measurable uFn) :
    ∀ t : ℕ, Measurable (fun η : Fin T → EuclideanSpace ℝ (Fin d) ↦
      perceptronIterateGen uFn η t)
  | 0 => measurable_const
  | t + 1 => by
    have ih := measurable_perceptronIterateGen (T := T) hu t
    by_cases ht : t < T
    · simp only [perceptronIterateGen, ht, ↓reduceDIte]
      exact (ih.add (hu.comp ih)).add (measurable_pi_apply (⟨t, ht⟩ : Fin T))
    · simp only [perceptronIterateGen, ht, ↓reduceDIte]
      exact ih

/-! ### Claim `claim:solution-length-bound` (Martingale / Azuma Argument) -/

/-- Sign-flipping a single coordinate `i` preserves the i.i.d. Gaussian product measure. -/
private theorem measurePreserving_update_neg {d n : ℕ} (σ : ℝ) (i : Fin (n + 1)) :
    MeasurePreserving
      (fun η : Fin (n + 1) → EuclideanSpace ℝ (Fin d) ↦ Function.update η i (-η i))
      (Measure.pi fun _ : Fin (n + 1) ↦ gaussianNoise d σ)
      (Measure.pi fun _ : Fin (n + 1) ↦ gaussianNoise d σ) := by
  let ν := fun _ : Fin (n + 1) ↦ gaussianNoise d σ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin d)) i
  have he : MeasurePreserving e (Measure.pi ν)
      ((gaussianNoise d σ).prod (Measure.pi fun _ : Fin n ↦ gaussianNoise d σ)) :=
    measurePreserving_piFinSuccAbove ν i
  have hneg : MeasurePreserving
      (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (gaussianNoise d σ) (gaussianNoise d σ) :=
    ⟨measurable_neg, gaussianNoise_map_neg d σ⟩
  have hmid : MeasurePreserving
      (Prod.map (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) id)
      ((gaussianNoise d σ).prod (Measure.pi fun _ : Fin n ↦ gaussianNoise d σ))
      ((gaussianNoise d σ).prod (Measure.pi fun _ : Fin n ↦ gaussianNoise d σ)) :=
    hneg.prod (MeasurePreserving.id _)
  have hcomp := (he.symm.comp hmid).comp he
  have hfn : ((e.symm ∘ Prod.map Neg.neg id) ∘ e) =
      fun η : Fin (n + 1) → EuclideanSpace ℝ (Fin d) ↦ Function.update η i (-η i) := by
    funext η j
    change Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) i (-η i)
        (fun k ↦ η (i.succAbove k)) j =
      Function.update η i (-η i) j
    refine Fin.succAboveCases i ?_ ?_ j
    · simp [Fin.insertNth_apply_same]
    · intro k
      simp [Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
  rwa [hfn] at hcomp

/-- Coordinate projection `proj k η` onto the first `min (k + 1) T` coordinates. -/
private def coordProj (d T k : ℕ) (η : Fin T → EuclideanSpace ℝ (Fin d)) :
    Fin (min (k + 1) T) → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ η ⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩

/-- Coordinate filtration `ℱ_k = σ(η_0, …, η_k)` on `Fin T → ℝᵈ`. -/
private def coordFiltration (d T : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin T → EuclideanSpace ℝ (Fin d))) where
  seq k := MeasurableSpace.comap (coordProj d T k) inferInstance
  mono' k₁ k₂ hk := by
    dsimp only
    let restrict : (Fin (min (k₂ + 1) T) → EuclideanSpace ℝ (Fin d)) →
        (Fin (min (k₁ + 1) T) → EuclideanSpace ℝ (Fin d)) :=
      fun f j ↦ f ⟨j.1, lt_of_lt_of_le j.2 (min_le_min_right T (Nat.add_le_add_right hk 1))⟩
    have hfac : coordProj d T k₁ = restrict ∘ coordProj d T k₂ := rfl
    rw [hfac, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measurable.of_eval fun j ↦ measurable_pi_apply _).comap_le
  le' k := (Measurable.of_eval fun j ↦ measurable_pi_apply _).comap_le

/-- A function `f` that depends only on coordinates `≤ k` is measurable w.r.t. `coordFiltration`. -/
private theorem stronglyMeasurable_coordFiltration_of_congr {d T : ℕ}
    {f : (Fin T → EuclideanSpace ℝ (Fin d)) → ℝ} (hf : Measurable f) (k : ℕ)
    (hdep : ∀ η₁ η₂, (∀ j : Fin T, j.1 ≤ k → η₁ j = η₂ j) → f η₁ = f η₂) :
    StronglyMeasurable[coordFiltration d T k] f := by
  let ext0 : (Fin (min (k + 1) T) → EuclideanSpace ℝ (Fin d)) →
      (Fin T → EuclideanSpace ℝ (Fin d)) :=
    fun v j ↦ if hj : j.1 < min (k + 1) T then v ⟨j.1, hj⟩ else 0
  have hext_meas : Measurable ext0 := by
    refine Measurable.of_eval fun j ↦ ?_
    by_cases hj : j.1 < min (k + 1) T
    · simp only [ext0, hj, ↓reduceDIte]; exact measurable_pi_apply _
    · simp only [ext0, hj, ↓reduceDIte]; exact measurable_const
  have hfac : f = (f ∘ ext0) ∘ coordProj d T k := by
    ext η
    exact hdep η (ext0 (coordProj d T k η)) fun j hj ↦ by
      have hmin : j.1 < min (k + 1) T := lt_min (Nat.lt_succ_of_le hj) j.2
      simp only [ext0, coordProj, hmin, ↓reduceDIte]
  rw [hfac]
  exact (hf.comp hext_meas).stronglyMeasurable.comp_measurable
    (comap_measurable (coordProj d T k))

/-- Single-step inner-product tail bound via Fubini on `Measure.pi`:
for any measurable `uFn` with `‖uFn x‖ ≤ 1`,
`Pr[σ √(2 L) < |⟪uFn (x⁽ⁱ⁾), η⁽ⁱ⁾⟫|] ≤ 2 exp (-L)`. -/
private theorem inner_tail_step_le {d n : ℕ} {σ L : ℝ} (hσ : 0 < σ) (hL : 0 ≤ L)
    {uFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_meas : Measurable uFn) (hu_norm : ∀ x, ‖uFn x‖ ≤ 1) (i : Fin (n + 1)) :
    (Measure.pi fun _ : Fin (n + 1) ↦ gaussianNoise d σ).real
      {η | σ * Real.sqrt (2 * L) < |⟪uFn (perceptronIterateGen uFn η i.1), η i⟫|} ≤
      2 * Real.exp (-L) := by
  let ν := fun _ : Fin (n + 1) ↦ gaussianNoise d σ
  let μ := Measure.pi ν
  let μ_rest := Measure.pi fun _ : Fin n ↦ gaussianNoise d σ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ EuclideanSpace ℝ (Fin d)) i
  have he : MeasurePreserving e μ ((gaussianNoise d σ).prod μ_rest) :=
    measurePreserving_piFinSuccAbove ν i
  set S : Set (Fin (n + 1) → EuclideanSpace ℝ (Fin d)) :=
    {η | σ * Real.sqrt (2 * L) < |⟪uFn (perceptronIterateGen uFn η i.1), η i⟫|}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp
        (continuous_inner.measurable.comp
          ((hu_meas.comp (measurable_perceptronIterateGen hu_meas i.1)).prodMk
            (measurable_pi_apply i))))
  have hEq : μ S = ((gaussianNoise d σ).prod μ_rest) (e.symm ⁻¹' S) := by
    rw [← he.symm.measure_preimage hS_meas.nullMeasurableSet]
  have hpre_meas : MeasurableSet (e.symm ⁻¹' S) := e.symm.measurable hS_meas
  have hswap : ((gaussianNoise d σ).prod μ_rest) (e.symm ⁻¹' S) =
      ∫⁻ rest, gaussianNoise d σ {v | (v, rest) ∈ e.symm ⁻¹' S} ∂μ_rest :=
    Measure.prod_apply_symm hpre_meas
  have hslice : ∀ rest : Fin n → EuclideanSpace ℝ (Fin d),
      gaussianNoise d σ {v | (v, rest) ∈ e.symm ⁻¹' S} ≤
        ENNReal.ofReal (2 * Real.exp (-L)) := by
    intro rest
    let u : EuclideanSpace ℝ (Fin d) :=
      uFn (perceptronIterateGen uFn (e.symm (0, rest)) i.1)
    have hset : {v : EuclideanSpace ℝ (Fin d) | (v, rest) ∈ e.symm ⁻¹' S} =
        {v | σ * Real.sqrt (2 * L) < |⟪u, v⟫|} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
      have hx_eq : perceptronIterateGen uFn (e.symm (v, rest)) i.1 =
          perceptronIterateGen uFn (e.symm (0, rest)) i.1 := by
        refine perceptronIterateGen_congr_lt uFn i.1 fun j hj ↦ ?_
        have hne : j ≠ i := fun h ↦ by subst h; exact lt_irrefl _ hj
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
        change Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) i v rest (i.succAbove k) =
          Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) i 0 rest (i.succAbove k)
        simp [Fin.insertNth_apply_succAbove]
      have hvi : e.symm (v, rest) i = v := by
        change Fin.insertNth (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) i v rest i = v
        simp [Fin.insertNth_apply_same]
      rw [hx_eq, hvi]
    rw [hset]
    have hlaw : HasLaw (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪u, v⟫)
        (gaussianReal 0 (NNReal.mk ((σ * ‖u‖) ^ 2) (sq_nonneg _))) (gaussianNoise d σ) :=
      hasLaw_inner_gaussianNoise ⟨aemeasurable_id, Measure.map_id⟩ u
    have hsub : {v : EuclideanSpace ℝ (Fin d) | σ * Real.sqrt (2 * L) < |⟪u, v⟫|} ⊆
        {v | (σ * ‖u‖) * Real.sqrt (2 * L) < |⟪u, v⟫|} := by
      intro v hv
      have h1 : (σ * ‖u‖) * Real.sqrt (2 * L) ≤ σ * Real.sqrt (2 * L) := by
        have hnu : σ * ‖u‖ ≤ σ := mul_le_of_le_one_right hσ.le (hu_norm _)
        exact mul_le_mul_of_nonneg_right hnu (Real.sqrt_nonneg _)
      exact lt_of_le_of_lt h1 hv
    have htail := gaussianReal_abs_strict_tail_le (mul_nonneg hσ.le (norm_nonneg u))
      hlaw (Real.sqrt_nonneg (2 * L))
    have hsq : -(Real.sqrt (2 * L) ^ 2) / 2 = -L := by
      rw [Real.sq_sqrt (by linarith)]; ring
    rw [hsq] at htail
    have hreal : (gaussianNoise d σ).real {v | σ * Real.sqrt (2 * L) < |⟪u, v⟫|} ≤
        2 * Real.exp (-L) := (measureReal_mono hsub).trans htail
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hle_enn : μ S ≤ ENNReal.ofReal (2 * Real.exp (-L)) := by
    rw [hEq, hswap]
    calc ∫⁻ rest, gaussianNoise d σ {v | (v, rest) ∈ e.symm ⁻¹' S} ∂μ_rest
        ≤ ∫⁻ _rest, ENNReal.ofReal (2 * Real.exp (-L)) ∂μ_rest := lintegral_mono hslice
      _ = ENNReal.ofReal (2 * Real.exp (-L)) := by simp
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Claim `claim:solution-length-bound`** (generalized for any measurable `uFn` with
`‖uFn x‖ ≤ 1` and `⟪x, uFn x⟫ ≤ 0`, `main.tex:641-726`):
for `d ≥ 1`, `T ≥ 1`, `0 < p ≤ 1`, `0 < σ`, letting `L = log (4 T / p)`, if
`σ √(2 L) ≤ 1/2` and `5 σ² d L ≤ 1 / L`, then under `η ~ N(0, σ² I_d)^T`,
`Pr[∀ t ≤ T, ‖x⁽ᵗ⁾‖ ≤ 10 √t] ≥ 1 - 2 p`. -/
theorem perceptronIterateGen_norm_bound {d T : ℕ} (hd : 0 < d) (hT : 0 < T)
    {p σ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hσ : 0 < σ)
    {uFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_meas : Measurable uFn) (hu_norm : ∀ x, ‖uFn x‖ ≤ 1) (hu_inner : ∀ x, ⟪x, uFn x⟫ ≤ 0)
    (hσ1 : σ * Real.sqrt (2 * Real.log (4 * (T : ℝ) / p)) ≤ 1 / 2)
    (hσ2 : 5 * σ ^ 2 * (d : ℝ) * Real.log (4 * (T : ℝ) / p) ≤
      1 / Real.log (4 * (T : ℝ) / p)) :
    1 - 2 * p ≤ (Measure.pi fun _ : Fin T ↦ gaussianNoise d σ).real
      {η | ∀ t : ℕ, t ≤ T → ‖perceptronIterateGen uFn η t‖ ≤ 10 * Real.sqrt t} := by
  cases T with
  | zero => omega
  | succ n =>
    set T' : ℕ := n + 1
    set μ := Measure.pi fun _ : Fin T' ↦ gaussianNoise d σ
    set L : ℝ := Real.log (4 * (T' : ℝ) / p)
    have hT1 : (1 : ℝ) ≤ T' := Nat.one_le_cast.mpr (Nat.succ_pos n)
    have harg : (4 : ℝ) ≤ 4 * (T' : ℝ) / p := by rw [le_div_iff₀ hp0]; nlinarith
    have hL1 : 1 ≤ L := by
      have h4e : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (4 * (T' : ℝ) / p) := Real.log_le_log (Real.exp_pos 1) (h4e.trans harg)
    have hLpos : 0 < L := by linarith
    have hexpL : Real.exp (-L) = p / (4 * (T' : ℝ)) := by
      dsimp only [L]
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    -- Repaired two-sided per-step good event `M s η`
    let M : Fin T' → (Fin T' → EuclideanSpace ℝ (Fin d)) → Prop := fun s η ↦
      |⟪uFn (perceptronIterateGen uFn η s.1), η s⟫| ≤ σ * Real.sqrt (2 * L) ∧
        ‖η s‖ ^ 2 ≤ 5 * σ ^ 2 * (d : ℝ) * L
    have hM_meas : ∀ s : Fin T', MeasurableSet {η | M s η} := by
      intro s
      have heq : {η | M s η} =
          {η | |⟪uFn (perceptronIterateGen uFn η s.1), η s⟫| ≤ σ * Real.sqrt (2 * L)} ∩
          {η | ‖η s‖ ^ 2 ≤ 5 * σ ^ 2 * (d : ℝ) * L} := rfl
      rw [heq]
      exact MeasurableSet.inter
        (measurableSet_le
          (continuous_abs.measurable.comp
            (continuous_inner.measurable.comp
              ((hu_meas.comp (measurable_perceptronIterateGen hu_meas s.1)).prodMk
                (measurable_pi_apply s))))
          measurable_const)
        (measurableSet_le ((continuous_norm.pow 2).measurable.comp (measurable_pi_apply s))
          measurable_const)
    have hM_bad : ∀ s : Fin T', μ.real {η | ¬ M s η} ≤ 3 * p / (4 * (T' : ℝ)) := by
      intro s
      have hsub : {η | ¬ M s η} ⊆
          {η | σ * Real.sqrt (2 * L) < |⟪uFn (perceptronIterateGen uFn η s.1), η s⟫|} ∪
          {η | 5 * σ ^ 2 * (d : ℝ) * L ≤ ‖η s‖ ^ 2} := by
        intro η hη
        by_cases h1 : |⟪uFn (perceptronIterateGen uFn η s.1), η s⟫| ≤ σ * Real.sqrt (2 * L)
        · right
          have h2 : ¬ ‖η s‖ ^ 2 ≤ 5 * σ ^ 2 * (d : ℝ) * L := fun h2 ↦ hη ⟨h1, h2⟩
          exact (not_le.mp h2).le
        · exact Or.inl (not_le.mp h1)
      have h1 := inner_tail_step_le hσ hLpos.le hu_meas hu_norm s
      have h2 : μ.real {η | 5 * σ ^ 2 * (d : ℝ) * L ≤ ‖η s‖ ^ 2} ≤ Real.exp (-L) := by
        have hmp := measurePreserving_eval (fun _ : Fin T' ↦ gaussianNoise d σ) s
        have hlaw : HasLaw (fun η : Fin T' → EuclideanSpace ℝ (Fin d) ↦ η s)
            (gaussianNoise d σ) μ := ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
        exact gaussianNoise_five_d_tail hd hσ hlaw hL1
      calc μ.real {η | ¬ M s η}
          ≤ μ.real ({η | σ * Real.sqrt (2 * L) <
              |⟪uFn (perceptronIterateGen uFn η s.1), η s⟫|} ∪
              {η | 5 * σ ^ 2 * (d : ℝ) * L ≤ ‖η s‖ ^ 2}) := measureReal_mono hsub
        _ ≤ μ.real {η | σ * Real.sqrt (2 * L) <
              |⟪uFn (perceptronIterateGen uFn η s.1), η s⟫|} +
            μ.real {η | 5 * σ ^ 2 * (d : ℝ) * L ≤ ‖η s‖ ^ 2} := measureReal_union_le _ _
        _ ≤ 2 * Real.exp (-L) + Real.exp (-L) := add_le_add h1 h2
        _ = 3 * p / (4 * (T' : ℝ)) := by rw [hexpL]; ring
    -- Bounded martingale difference sequence `Y`
    let Y : ℕ → (Fin T' → EuclideanSpace ℝ (Fin d)) → ℝ := fun s η ↦
      if hs : s < T' then
        if (∀ j : Fin T', j.1 ≤ s → M j η) ∧
            ‖perceptronIterateGen uFn η s‖ ≤ 10 * Real.sqrt s then
          ⟪perceptronIterateGen uFn η s, η ⟨s, hs⟩⟫
        else 0
      else 0
    have hY_meas : ∀ s : ℕ, Measurable (Y s) := by
      intro s
      by_cases hs : s < T'
      · simp only [Y, hs, ↓reduceDIte]
        have hpred : MeasurableSet {η | (∀ j : Fin T', j.1 ≤ s → M j η) ∧
            ‖perceptronIterateGen uFn η s‖ ≤ 10 * Real.sqrt s} := by
          have hinter : {η | (∀ j : Fin T', j.1 ≤ s → M j η) ∧
              ‖perceptronIterateGen uFn η s‖ ≤ 10 * Real.sqrt s} =
              {η | ∀ j : Fin T', j.1 ≤ s → M j η} ∩
              {η | ‖perceptronIterateGen uFn η s‖ ≤ 10 * Real.sqrt s} := rfl
          rw [hinter]
          refine MeasurableSet.inter ?_
            (measurableSet_le (continuous_norm.measurable.comp
              (measurable_perceptronIterateGen hu_meas s)) measurable_const)
          have heq : {η | ∀ j : Fin T', j.1 ≤ s → M j η} =
              ⋂ j : Fin T', if j.1 ≤ s then {η | M j η} else Set.univ := by
            ext η; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
            exact ⟨fun h j ↦ by
                split_ifs with hj
                · exact h j hj
                · trivial,
              fun h j hj ↦ by simpa [hj] using h j⟩
          rw [heq]
          exact MeasurableSet.iInter fun j ↦ by
            split_ifs
            · exact hM_meas j
            · exact MeasurableSet.univ
        exact Measurable.ite hpred
          (continuous_inner.measurable.comp
            ((measurable_perceptronIterateGen hu_meas s).prodMk
              (measurable_pi_apply (⟨s, hs⟩ : Fin T'))))
          measurable_const
      · simp only [Y, hs, ↓reduceDIte]; exact measurable_const
    let ℱ := coordFiltration d T'
    have hY_adapted : StronglyAdapted ℱ Y := by
      intro k
      refine stronglyMeasurable_coordFiltration_of_congr (hY_meas k) k fun η₁ η₂ hEq ↦ ?_
      by_cases hk : k < T'
      · simp only [Y, hk, ↓reduceDIte]
        have hx : perceptronIterateGen uFn η₁ k = perceptronIterateGen uFn η₂ k :=
          perceptronIterateGen_congr_lt uFn k fun j hj ↦ hEq j (Nat.le_of_lt hj)
        have hM_eq : (∀ j : Fin T', j.1 ≤ k → M j η₁) ↔ (∀ j : Fin T', j.1 ≤ k → M j η₂) := by
          refine forall₂_congr fun j hj ↦ ?_
          have hxj := perceptronIterateGen_congr_lt uFn j.1 fun r hr ↦ hEq r (le_trans hr.le hj)
          have hηj := hEq j hj
          simp [M, hxj, hηj]
        rw [hx, hEq ⟨k, hk⟩ le_rfl]
        simp only [hM_eq]
      · simp [Y, hk]
    let b : ℕ → ℝ≥0 := fun s ↦ ⟨10 * Real.sqrt ((s : ℝ) / L), by positivity⟩
    have hY_bound : ∀ s : ℕ, ∀ η, |Y s η| ≤ (b s : ℝ) := by
      intro s η
      by_cases hs : s < T'
      · simp only [Y, hs, ↓reduceDIte]
        split_ifs with hcond
        · have hMs : M ⟨s, hs⟩ η := hcond.1 ⟨s, hs⟩ le_rfl
          have hη_sq : ‖η ⟨s, hs⟩‖ ^ 2 ≤ 1 / L := hMs.2.trans hσ2
          have hη_le : ‖η ⟨s, hs⟩‖ ≤ Real.sqrt (1 / L) := by
            rw [← Real.sqrt_sq (norm_nonneg _)]
            exact Real.sqrt_le_sqrt hη_sq
          calc |⟪perceptronIterateGen uFn η s, η ⟨s, hs⟩⟫|
              ≤ ‖perceptronIterateGen uFn η s‖ * ‖η ⟨s, hs⟩‖ := abs_real_inner_le_norm _ _
            _ ≤ (10 * Real.sqrt s) * Real.sqrt (1 / L) :=
                mul_le_mul hcond.2 hη_le (norm_nonneg _) (by positivity)
            _ = 10 * Real.sqrt ((s : ℝ) / L) := by
                rw [mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg s), mul_one_div]
        · simp only [abs_zero]; exact (b s).2
      · simp only [Y, hs, ↓reduceDIte, abs_zero]; exact (b s).2
    have hY0 : ∀ η, Y 0 η = 0 := fun η ↦ by simp [Y, perceptronIterateGen_zero]
    have hmean0 : ∫ η, Y 0 η ∂μ = 0 := by simp [hY0]
    have hmean : ∀ i : ℕ, μ[Y (i + 1) | ℱ i] =ᵐ[μ] 0 := by
      intro i
      by_cases hi : i + 1 < T'
      · have hY_int : Integrable (Y (i + 1)) μ := by
          refine (integrable_const (b (i + 1) : ℝ)).mono' (hY_meas (i + 1)).aestronglyMeasurable
            (ae_of_all _ fun η ↦ ?_)
          rw [Real.norm_eq_abs]; exact hY_bound (i + 1) η
        refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i) hY_int
          (fun s _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
          stronglyMeasurable_zero.aestronglyMeasurable).symm
        rw [integral_zero]
        let idx : Fin T' := ⟨i + 1, hi⟩
        let flip : (Fin T' → EuclideanSpace ℝ (Fin d)) → (Fin T' → EuclideanSpace ℝ (Fin d)) :=
          fun η ↦ Function.update η idx (-η idx)
        have hmp : MeasurePreserving flip μ μ := measurePreserving_update_neg σ idx
        have hs_inv : flip ⁻¹' s = s := by
          rcases hs with ⟨S, _, rfl⟩
          ext η
          simp only [Set.mem_preimage]
          have hproj : coordProj d T' i (flip η) = coordProj d T' i η := by
            funext j
            have hne : (⟨j.1, lt_of_lt_of_le j.2 (min_le_right _ _)⟩ : Fin T') ≠ idx := by
              intro heq
              have hval : j.1 = i + 1 := congrArg Fin.val heq
              have hlt : j.1 < i + 1 := lt_of_lt_of_le j.2 (min_le_left _ _)
              omega
            exact Function.update_of_ne hne (-η idx) η
          rw [hproj]
        have hY_neg : ∀ η, Y (i + 1) (flip η) = -Y (i + 1) η := by
          intro η
          simp only [Y, hi, ↓reduceDIte]
          have hx : perceptronIterateGen uFn (flip η) (i + 1) =
              perceptronIterateGen uFn η (i + 1) :=
            perceptronIterateGen_congr_lt uFn (i + 1) fun j hj ↦
              Function.update_of_ne (fun h ↦ by
                have := congrArg Fin.val h; change j.1 = i + 1 at this; omega) _ _
          have hM_flip : (∀ j : Fin T', j.1 ≤ i + 1 → M j (flip η)) ↔
              (∀ j : Fin T', j.1 ≤ i + 1 → M j η) := by
            refine forall₂_congr fun j hj ↦ ?_
            have hxj : perceptronIterateGen uFn (flip η) j.1 =
                perceptronIterateGen uFn η j.1 :=
              perceptronIterateGen_congr_lt uFn j.1 fun r hr ↦
                Function.update_of_ne (fun h ↦ by
                  have := congrArg Fin.val h; change r.1 = i + 1 at this; omega) _ _
            by_cases hjeq : j = idx
            · subst hjeq
              simp only [M, hxj, flip, Function.update_self, inner_neg_right, abs_neg, norm_neg]
            · simp only [M, hxj, flip, Function.update_of_ne hjeq]
          rw [hx]
          simp only [hM_flip]
          split_ifs
          · simp [flip, idx, Function.update_self]
          · simp
        have hself : ∫ η in s, Y (i + 1) η ∂μ = -(∫ η in s, Y (i + 1) η ∂μ) := by
          let flipEquiv : (Fin T' → EuclideanSpace ℝ (Fin d)) ≃ᵐ
              (Fin T' → EuclideanSpace ℝ (Fin d)) :=
            { toFun := flip
              invFun := flip
              left_inv := fun η ↦ by funext j; by_cases h : j = idx <;> simp [flip, h]
              right_inv := fun η ↦ by funext j; by_cases h : j = idx <;> simp [flip, h]
              measurable_toFun := hmp.measurable
              measurable_invFun := hmp.measurable }
          have h1 := hmp.setIntegral_preimage_emb flipEquiv.measurableEmbedding (Y (i + 1)) s
          rw [hs_inv] at h1
          simp_rw [hY_neg] at h1
          rw [integral_neg] at h1
          exact h1.symm
        linarith
      · have h0 : Y (i + 1) = 0 := by ext η; simp [Y, hi]
        rw [h0, condExp_zero]
    -- Azuma bound for every `1 ≤ t ≤ T'`
    have hAzuma : ∀ t : ℕ, 1 ≤ t → t ≤ T' →
        μ.real {η | (40 : ℝ) * t ≤ |∑ s ∈ Finset.range t, Y s η|} ≤ p / (2 * (T' : ℝ)) := by
      intro t ht1 htT
      by_cases ht2 : t = 1
      · subst ht2
        have hempty : {η | (40 : ℝ) * (1 : ℕ) ≤ |∑ s ∈ Finset.range 1, Y s η|} = ∅ := by
          ext η
          simp only [Finset.sum_range_one, hY0, abs_zero, Nat.cast_one, mul_one,
            Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
          norm_num
        rw [hempty, measureReal_empty]
        positivity
      · have haz :=
          TauCeti.Probability.measureReal_abs_sum_range_ge_le_of_bounded_martingale_differences
            (μ := μ) (ℱ := ℱ) (Y := Y) (b := b) hY_adapted t
            (fun i _ ↦ ae_of_all _ fun η ↦ hY_bound i η) hmean0
            (fun i _ ↦ hmean i) (by positivity : (0 : ℝ) ≤ 40 * t)
        have hsum_b : ∑ s ∈ Finset.range t, (b s : ℝ) ^ 2 ≤ 50 * (t : ℝ) ^ 2 / L := by
          have hterm : ∀ s ∈ Finset.range t, (b s : ℝ) ^ 2 = (100 / L) * (s : ℝ) := by
            intro s _
            change (10 * Real.sqrt ((s : ℝ) / L)) ^ 2 = (100 / L) * (s : ℝ)
            rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg s) hLpos.le)]
            ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          have htri : ∑ s ∈ Finset.range t, (s : ℝ) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
            have hnat : 2 * ∑ s ∈ Finset.range t, s = t * (t - 1) := by
              rw [mul_comm]; exact Finset.sum_range_id_mul_two t
            have hcast : (2 : ℝ) * ∑ s ∈ Finset.range t, (s : ℝ) = (t : ℝ) * ((t : ℝ) - 1) := by
              have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by simpa using Nat.cast_sub ht1
              rw [← hsub, ← Nat.cast_mul, ← hnat]
              push_cast; rfl
            linarith
          rw [htri]
          have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
          have hle : (t : ℝ) * ((t : ℝ) - 1) / 2 ≤ (t : ℝ) ^ 2 / 2 := by nlinarith
          calc (100 / L) * ((t : ℝ) * ((t : ℝ) - 1) / 2)
              ≤ (100 / L) * ((t : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_left hle (by positivity)
            _ = 50 * (t : ℝ) ^ 2 / L := by ring
        have hsum_pos : 0 < ∑ s ∈ Finset.range t, (b s : ℝ) ^ 2 := by
          have h1mem : 1 ∈ Finset.range t := Finset.mem_range.mpr (by omega)
          have hb1_pos : 0 < (b 1 : ℝ) ^ 2 := by
            change 0 < (10 * Real.sqrt ((1 : ℕ) / L)) ^ 2
            positivity
          exact lt_of_lt_of_le hb1_pos
            (Finset.single_le_sum (f := fun s ↦ (b s : ℝ) ^ 2) (fun s _ ↦ sq_nonneg _) h1mem)
        have hexp_le : -(40 * (t : ℝ)) ^ 2 / (2 * ∑ s ∈ Finset.range t, (b s : ℝ) ^ 2) ≤ -L := by
          have hden : 2 * ∑ s ∈ Finset.range t, (b s : ℝ) ^ 2 ≤ 100 * (t : ℝ) ^ 2 / L := by
            calc 2 * ∑ s ∈ Finset.range t, (b s : ℝ) ^ 2
                ≤ 2 * (50 * (t : ℝ) ^ 2 / L) := mul_le_mul_of_nonneg_left hsum_b zero_le_two
              _ = 100 * (t : ℝ) ^ 2 / L := by ring
          rw [div_le_iff₀ (by positivity)]
          have h1 : L * (2 * ∑ s ∈ Finset.range t, (b s : ℝ) ^ 2) ≤ 100 * (t : ℝ) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hden hLpos.le
            rwa [mul_div_cancel₀ _ hLpos.ne'] at this
          nlinarith
        calc μ.real {η | (40 : ℝ) * t ≤ |∑ s ∈ Finset.range t, Y s η|}
            ≤ 2 * Real.exp (-(40 * (t : ℝ)) ^ 2 / (2 * ∑ s ∈ Finset.range t, (b s : ℝ) ^ 2)) :=
              haz
          _ ≤ 2 * Real.exp (-L) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) zero_le_two
          _ = p / (2 * (T' : ℝ)) := by rw [hexpL]; ring
    -- Combine bad events by union bound
    let G : Set (Fin T' → EuclideanSpace ℝ (Fin d)) :=
      {η | ∀ t : ℕ, t ≤ T' → ‖perceptronIterateGen uFn η t‖ ≤ 10 * Real.sqrt t}
    have hG_meas : MeasurableSet G := by
      have heq : G = ⋂ t : Fin (T' + 1),
          {η | ‖perceptronIterateGen uFn η t.1‖ ≤ 10 * Real.sqrt t.1} := by
        ext η
        simp only [G, Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h t ↦ h t.1 (Nat.lt_succ_iff.mp t.2), fun h t ht ↦ h ⟨t, Nat.lt_succ_of_le ht⟩⟩
      rw [heq]
      exact MeasurableSet.iInter fun t ↦
        measurableSet_le (continuous_norm.measurable.comp
          (measurable_perceptronIterateGen hu_meas t.1)) measurable_const
    let BadM := ⋃ s : Fin T', {η | ¬ M s η}
    let BadY := ⋃ k : Fin T', {η | (40 : ℝ) * (k.1 + 1 : ℕ) ≤
      |∑ s ∈ Finset.range (k.1 + 1), Y s η|}
    have hdet : ∀ η, (∀ s : Fin T', M s η) →
        (∀ k : Fin T', |∑ s ∈ Finset.range (k.1 + 1), Y s η| < (40 : ℝ) * (k.1 + 1 : ℕ)) →
        η ∈ G := by
      intro η hM_all hY_all t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        intro ht
        cases t with
        | zero => simp
        | succ k =>
          have hkT : k < T' := Nat.lt_of_succ_le ht
          have hstep : ∀ s (hsk : s ≤ k),
              ‖perceptronIterateGen uFn η (s + 1)‖ ^ 2 ≤
                ‖perceptronIterateGen uFn η s‖ ^ 2 +
                  2 * ⟪perceptronIterateGen uFn η s, η ⟨s, lt_of_le_of_lt hsk hkT⟩⟫ + 3 := by
            intro s hsk
            have hsT : s < T' := lt_of_le_of_lt hsk hkT
            set x := perceptronIterateGen uFn η s
            set u := uFn x
            set w := η ⟨s, hsT⟩
            have hMs := hM_all ⟨s, hsT⟩
            have hu1 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [hu_norm x, norm_nonneg u]
            have hxu : ⟪x, u⟫ ≤ 0 := hu_inner x
            have huw : ⟪u, w⟫ ≤ 1 / 2 := (le_abs_self _).trans (hMs.1.trans hσ1)
            have hw2 : ‖w‖ ^ 2 ≤ 1 := by
              have hinv : 1 / L ≤ 1 := by rw [div_le_one hLpos]; exact hL1
              exact hMs.2.trans (hσ2.trans hinv)
            rw [perceptronIterateGen_succ_of_lt uFn η hsT]
            have hexp1 : ‖x + u + w‖ ^ 2 =
                ‖x‖ ^ 2 + ‖u‖ ^ 2 + ‖w‖ ^ 2 + 2 * ⟪x, u⟫ + 2 * ⟪u, w⟫ + 2 * ⟪x, w⟫ := by
              rw [norm_add_sq_real (x + u) w, norm_add_sq_real x u, inner_add_left]
              ring
            rw [hexp1]
            linarith
          have htele : ∀ m ≤ k + 1,
              ‖perceptronIterateGen uFn η m‖ ^ 2 ≤
                2 * (∑ s ∈ Finset.range m, Y s η) + 3 * (m : ℝ) := by
            intro m hm
            induction m with
            | zero => simp
            | succ r ihr =>
              have hrk : r ≤ k := Nat.lt_succ_iff.mp hm
              have hrT : r < T' := by omega
              have hYeq : Y r η = ⟪perceptronIterateGen uFn η r, η ⟨r, hrT⟩⟫ := by
                simp only [Y, hrT, ↓reduceDIte]
                have hxr : ‖perceptronIterateGen uFn η r‖ ≤ 10 * Real.sqrt r :=
                  ih r (by omega) (by omega)
                simp [hM_all, hxr]
              rw [Finset.sum_range_succ, hYeq, Nat.cast_succ]
              have h1 := hstep r hrk
              have h2 := ihr (Nat.le_of_lt hm)
              linarith
          have hsum_le : ∑ s ∈ Finset.range (k + 1), Y s η ≤ 40 * (k + 1 : ℕ) :=
            (le_abs_self _).trans (hY_all ⟨k, hkT⟩).le
          have hsq : ‖perceptronIterateGen uFn η (k + 1)‖ ^ 2 ≤
              (10 * Real.sqrt (k + 1 : ℕ)) ^ 2 := by
            have h1 := htele (k + 1) le_rfl
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
            push_cast at h1 hsum_le ⊢
            linarith
          have hnonneg : 0 ≤ 10 * Real.sqrt (k + 1 : ℕ) := by positivity
          nlinarith [norm_nonneg (perceptronIterateGen uFn η (k + 1))]
    have hcompl_sub : Gᶜ ⊆ BadM ∪ BadY := by
      intro η hη
      by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      have hM_all : ∀ s : Fin T', M s η := by
        intro s; by_contra hms; exact hnot.1 (Set.mem_iUnion.mpr ⟨s, hms⟩)
      have hY_all : ∀ k : Fin T',
          |∑ s ∈ Finset.range (k.1 + 1), Y s η| < (40 : ℝ) * (k.1 + 1 : ℕ) := by
        intro k; by_contra hle; exact hnot.2 (Set.mem_iUnion.mpr ⟨k, not_lt.mp hle⟩)
      exact hη (hdet η hM_all hY_all)
    have hBadM : μ.real BadM ≤ 3 * p / 4 := by
      have hfin : BadM = ⋃ s ∈ (Finset.univ : Finset (Fin T')), {η | ¬ M s η} := by simp [BadM]
      rw [hfin]
      calc μ.real (⋃ s ∈ (Finset.univ : Finset (Fin T')), {η | ¬ M s η})
          ≤ ∑ s : Fin T', μ.real {η | ¬ M s η} := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _s : Fin T', (3 * p / (4 * (T' : ℝ))) := Finset.sum_le_sum fun s _ ↦ hM_bad s
        _ = 3 * p / 4 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            have hTne : (T' : ℝ) ≠ 0 := by positivity
            field_simp
    have hBadY : μ.real BadY ≤ p / 2 := by
      have hfin : BadY = ⋃ k ∈ (Finset.univ : Finset (Fin T')),
          {η | (40 : ℝ) * (k.1 + 1 : ℕ) ≤ |∑ s ∈ Finset.range (k.1 + 1), Y s η|} := by
        simp [BadY]
      rw [hfin]
      calc μ.real _
          ≤ ∑ k : Fin T', μ.real {η | (40 : ℝ) * (k.1 + 1 : ℕ) ≤
              |∑ s ∈ Finset.range (k.1 + 1), Y s η|} := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _k : Fin T', (p / (2 * (T' : ℝ))) :=
            Finset.sum_le_sum fun k _ ↦ hAzuma (k.1 + 1) (Nat.succ_pos _) k.2
        _ = p / 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            have hTne : (T' : ℝ) ≠ 0 := by positivity
            field_simp
    have hbad : μ.real Gᶜ ≤ 2 * p := by
      calc μ.real Gᶜ
          ≤ μ.real (BadM ∪ BadY) := measureReal_mono hcompl_sub
        _ ≤ μ.real BadM + μ.real BadY := measureReal_union_le _ _
        _ ≤ 3 * p / 4 + p / 2 := add_le_add hBadM hBadY
        _ ≤ 2 * p := by linarith
    have hcompl_eq := probReal_compl_eq_one_sub (μ := μ) hG_meas
    linarith

/-- **Claim `claim:solution-length-bound`** (`main.tex:641-643`) specialized to Algorithm 2
(`uFn = uAvg A`, `p = β / τ`, giving probability `≥ 1 - 2 β / τ`). -/
theorem solution_length_bound {d T : ℕ} (hd : 0 < d) (hT : 0 < T)
    (A : HomogeneousLP d) {β τ σ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (hβτ : β / τ ≤ 1) (hσ : 0 < σ)
    (hσ1 : σ * Real.sqrt (2 * Real.log (4 * (T : ℝ) / (β / τ))) ≤ 1 / 2)
    (hσ2 : 5 * σ ^ 2 * (d : ℝ) * Real.log (4 * (T : ℝ) / (β / τ)) ≤
      1 / Real.log (4 * (T : ℝ) / (β / τ))) :
    1 - 2 * β / τ ≤ (Measure.pi fun _ : Fin T ↦ gaussianNoise d σ).real
      {η | ∀ t : ℕ, t ≤ T → ‖perceptronIterate A η t‖ ≤ 10 * Real.sqrt t} := by
  have h := perceptronIterateGen_norm_bound hd hT (div_pos hβ hτ) hβτ hσ
    (measurable_uAvg A) (norm_uAvg_le_one A) (inner_self_uAvg_nonpos A) hσ1 hσ2
  simpa [perceptronIterate, mul_div_assoc] using h

/-! ### Claim `claim:coefficient-length-bound` -/

/-- Weighted row average `∑_{i ∈ A} λ̄ᵢ āᵢ` (the paper's `λ̄ Ā`, `main.tex:730-733`). -/
@[expose] noncomputable def weightedRowSum {d T : ℕ} (A : HomogeneousLP d)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (A.map fun a ↦ rowWeight A xs a • normalizeVec a).sum

/-- Identity `weightedRowSum A xs = (1 / T) ∑_{t : Fin T} uAvg A (xs t)`. -/
theorem weightedRowSum_eq_avg_uAvg {d T : ℕ} (A : HomogeneousLP d)
    (xs : Fin T → EuclideanSpace ℝ (Fin d)) :
    weightedRowSum A xs = (T : ℝ)⁻¹ • ∑ t : Fin T, uAvg A (xs t) := by
  classical
  have hL : ∀ L : HomogeneousLP d,
      (L.map fun a ↦ rowWeight A xs a • normalizeVec a).sum =
        (T : ℝ)⁻¹ • ∑ t : Fin T,
          (mCount A (xs t) : ℝ)⁻¹ •
            ((L.filter (fun a ↦ decide (⟪normalizeVec a, xs t⟫ ≤ 0))).map normalizeVec).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
      rw [rowWeight_eq_avg_sum, mul_smul, Finset.sum_smul, ← smul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases h : ⟪normalizeVec a, xs t⟫ ≤ 0
      · simp [h, smul_add]
      · simp [h]
  exact hL A

/-- **Claim `claim:coefficient-length-bound`** (generalized for any `uFn` and `p ∈ (0, 1]`,
`main.tex:728-747`): with probability at least `1 - 3 p`,
`‖(1 / T) ∑_{t : Fin T} uFn (x⁽ᵗ⁾)‖ ≤ 11 / √T`. -/
theorem avg_update_length_bound {d T : ℕ} (hd : 0 < d) (hT : 0 < T)
    {p σ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hσ : 0 < σ)
    {uFn : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_meas : Measurable uFn) (hu_norm : ∀ x, ‖uFn x‖ ≤ 1) (hu_inner : ∀ x, ⟪x, uFn x⟫ ≤ 0)
    (hσ1 : σ * Real.sqrt (2 * Real.log (4 * (T : ℝ) / p)) ≤ 1 / 2)
    (hσ2 : 5 * σ ^ 2 * (d : ℝ) * Real.log (4 * (T : ℝ) / p) ≤
      1 / Real.log (4 * (T : ℝ) / p)) :
    1 - 3 * p ≤ (Measure.pi fun _ : Fin T ↦ gaussianNoise d σ).real
      {η | ‖(T : ℝ)⁻¹ • ∑ t : Fin T, uFn (perceptronIterateGen uFn η t.1)‖ ≤
        11 / Real.sqrt T} := by
  set μ := Measure.pi fun _ : Fin T ↦ gaussianNoise d σ
  set L : ℝ := Real.log (4 * (T : ℝ) / p)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT1 : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hL1 : 1 ≤ L := by
    have h4e : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have harg : (4 : ℝ) ≤ 4 * (T : ℝ) / p := by rw [le_div_iff₀ hp0]; nlinarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (4 * (T : ℝ) / p) := Real.log_le_log (Real.exp_pos 1) (h4e.trans harg)
  have hLpos : 0 < L := by linarith
  have hexpL : Real.exp (-L) = p / (4 * (T : ℝ)) := by
    dsimp only [L]; rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  let G₁ : Set (Fin T → EuclideanSpace ℝ (Fin d)) :=
    {η | ∀ t : ℕ, t ≤ T → ‖perceptronIterateGen uFn η t‖ ≤ 10 * Real.sqrt t}
  let G₂ : Set (Fin T → EuclideanSpace ℝ (Fin d)) :=
    {η | ‖∑ t : Fin T, η t‖ ≤ Real.sqrt T}
  let G : Set (Fin T → EuclideanSpace ℝ (Fin d)) :=
    {η | ‖(T : ℝ)⁻¹ • ∑ t : Fin T, uFn (perceptronIterateGen uFn η t.1)‖ ≤ 11 / Real.sqrt T}
  have hG₁_meas : MeasurableSet G₁ := by
    have heq : G₁ = ⋂ t : Fin (T + 1),
        {η | ‖perceptronIterateGen uFn η t.1‖ ≤ 10 * Real.sqrt t.1} := by
      ext η; simp only [G₁, Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h t ↦ h t.1 (Nat.lt_succ_iff.mp t.2), fun h t ht ↦ h ⟨t, Nat.lt_succ_of_le ht⟩⟩
    rw [heq]
    exact MeasurableSet.iInter fun t ↦
      measurableSet_le (continuous_norm.measurable.comp
        (measurable_perceptronIterateGen hu_meas t.1)) measurable_const
  have hG₂_meas : MeasurableSet G₂ :=
    measurableSet_le (continuous_norm.measurable.comp
      (Finset.measurable_sum Finset.univ fun t _ ↦ measurable_pi_apply t)) measurable_const
  have hG₁_bad : μ.real G₁ᶜ ≤ 2 * p := by
    have h := perceptronIterateGen_norm_bound hd hT hp0 hp1 hσ hu_meas hu_norm hu_inner hσ1 hσ2
    rw [probReal_compl_eq_one_sub hG₁_meas]; linarith
  have hG₂_bad : μ.real G₂ᶜ ≤ p := by
    have hsum_meas : Measurable (fun η : Fin T → EuclideanSpace ℝ (Fin d) ↦ ∑ t : Fin T, η t) :=
      Finset.measurable_sum Finset.univ fun t _ ↦ measurable_pi_apply t
    have hlaw : HasLaw (fun η : Fin T → EuclideanSpace ℝ (Fin d) ↦ ∑ t : Fin T, η t)
        (gaussianNoise d (Real.sqrt T * σ)) μ :=
      ⟨hsum_meas.aemeasurable, map_sum_gaussianNoise d T σ⟩
    have htail := gaussianNoise_five_d_tail hd (by positivity : 0 < Real.sqrt T * σ) hlaw hL1
    have hsub : G₂ᶜ ⊆ {η | 5 * (Real.sqrt T * σ) ^ 2 * (d : ℝ) * L ≤ ‖∑ t : Fin T, η t‖ ^ 2} := by
      intro η hη
      simp only [G₂, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hη
      have hsq : (T : ℝ) < ‖∑ t : Fin T, η t‖ ^ 2 := by
        calc (T : ℝ) = (Real.sqrt T) ^ 2 := (Real.sq_sqrt hTpos.le).symm
          _ < ‖∑ t : Fin T, η t‖ ^ 2 := by nlinarith [Real.sqrt_nonneg T]
      have hcoef : 5 * (Real.sqrt T * σ) ^ 2 * (d : ℝ) * L ≤ T := by
        rw [mul_pow, Real.sq_sqrt hTpos.le]
        have h1 : 5 * σ ^ 2 * (d : ℝ) * L ≤ 1 :=
          hσ2.trans (by rw [div_le_one hLpos]; exact hL1)
        nlinarith
      exact hcoef.trans hsq.le
    calc μ.real G₂ᶜ
        ≤ μ.real {η | 5 * (Real.sqrt T * σ) ^ 2 * (d : ℝ) * L ≤ ‖∑ t : Fin T, η t‖ ^ 2} :=
          measureReal_mono hsub
      _ ≤ Real.exp (-L) := htail
      _ = p / (4 * (T : ℝ)) := hexpL
      _ ≤ p := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hsubG : G₁ ∩ G₂ ⊆ G := by
    intro η ⟨h1, h2⟩
    simp only [G, Set.mem_ofPred_eq]
    rw [← perceptronIterateGen_telescope uFn η, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hTpos)]
    have htri : ‖perceptronIterateGen uFn η T - ∑ t : Fin T, η t‖ ≤ 11 * Real.sqrt T := by
      calc ‖perceptronIterateGen uFn η T - ∑ t : Fin T, η t‖
          ≤ ‖perceptronIterateGen uFn η T‖ + ‖∑ t : Fin T, η t‖ := norm_sub_le _ _
        _ ≤ 10 * Real.sqrt T + Real.sqrt T := add_le_add (h1 T le_rfl) h2
        _ = 11 * Real.sqrt T := by ring
    calc (T : ℝ)⁻¹ * ‖perceptronIterateGen uFn η T - ∑ t : Fin T, η t‖
        ≤ (T : ℝ)⁻¹ * (11 * Real.sqrt T) :=
          mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hTpos.le)
      _ = 11 / Real.sqrt T := by
          have hsq : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt hTpos.le
          have hrt : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
          rw [inv_mul_eq_div, div_eq_div_iff hTpos.ne' hrt, mul_assoc, hsq, mul_comm]
  have hG12_compl : (G₁ ∩ G₂)ᶜ = G₁ᶜ ∪ G₂ᶜ := Set.compl_inter G₁ G₂
  have hG12 : 1 - 3 * p ≤ μ.real (G₁ ∩ G₂) := by
    have hbad : μ.real (G₁ ∩ G₂)ᶜ ≤ 3 * p := by
      rw [hG12_compl]
      exact (measureReal_union_le _ _).trans (by linarith)
    rw [probReal_compl_eq_one_sub (hG₁_meas.inter hG₂_meas)] at hbad
    linarith
  exact hG12.trans (measureReal_mono hsubG)

/-- **Claim `claim:coefficient-length-bound`** (`main.tex:728-734`):
for Algorithm 2 (`uFn = uAvg A`, `p = β / τ`), with probability at least `1 - 3 β / τ`,
`‖weightedRowSum A (fun t ↦ perceptronIterate A η t.1)‖ ≤ 11 / √T`. -/
theorem coefficient_length_bound {d T : ℕ} (hd : 0 < d) (hT : 0 < T)
    (A : HomogeneousLP d) {β τ σ : ℝ} (hβ : 0 < β) (hτ : 0 < τ) (hβτ : β / τ ≤ 1) (hσ : 0 < σ)
    (hσ1 : σ * Real.sqrt (2 * Real.log (4 * (T : ℝ) / (β / τ))) ≤ 1 / 2)
    (hσ2 : 5 * σ ^ 2 * (d : ℝ) * Real.log (4 * (T : ℝ) / (β / τ)) ≤
      1 / Real.log (4 * (T : ℝ) / (β / τ))) :
    1 - 3 * β / τ ≤ (Measure.pi fun _ : Fin T ↦ gaussianNoise d σ).real
      {η | ‖weightedRowSum A (fun t : Fin T ↦ perceptronIterate A η t.1)‖ ≤
        11 / Real.sqrt T} := by
  have h := avg_update_length_bound hd hT (div_pos hβ hτ) hβτ hσ
    (measurable_uAvg A) (norm_uAvg_le_one A) (inner_self_uAvg_nonpos A) hσ1 hσ2
  have heq : {η : Fin T → EuclideanSpace ℝ (Fin d) |
      ‖(T : ℝ)⁻¹ • ∑ t : Fin T, uAvg A (perceptronIterateGen (uAvg A) η t.1)‖ ≤
        11 / Real.sqrt T} =
      {η : Fin T → EuclideanSpace ℝ (Fin d) |
        ‖weightedRowSum A (fun t : Fin T ↦ perceptronIterate A η t.1)‖ ≤ 11 / Real.sqrt T} := by
    ext η; simp only [Set.mem_ofPred_eq, perceptronIterate, weightedRowSum_eq_avg_uAvg]
  rw [← heq]
  simpa [mul_div_assoc] using h

end Papers.arxiv_2507_10946
