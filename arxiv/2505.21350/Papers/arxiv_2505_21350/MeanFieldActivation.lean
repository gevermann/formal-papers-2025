module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Heidergott, Frank den Hollander, Ines
   Lindner, Azadeh Parvaneh, "Optimal Structure of Signal Networks for Efficient Information
   Aggregation", arXiv:2505.21350, https://arxiv.org/abs/2505.21350. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.RateEvolution

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Mean-Field Activation ODE and Deterministic Trigger Time

Autonomous mean-field activation fraction ODE (`\label{Lem1}`, `\eqref{AP-Ahat}`) and
deterministic network trigger time from Section 3.1 of Heidergott,
den Hollander, Lindner, and Parvaneh (`arXiv:2505.21350`):
1. **Mean-field activation fraction ODE**: autonomous drift `meanFieldDrift`, two-state nonlinear
   Markov simplex realization `twoStateMeanFieldGen` starting from `passiveInitSimplex`, unique
   global solution `activationFraction` in $[0, 1]$, differentiability, continuity, and uniqueness
   theorem `eq_activationFraction_of_hasDerivAt`.
2. **Deterministic mean-field trigger time**: `meanFieldTriggerTime` ($\hat{\tau}^\gamma$),
   monotonicity in $\gamma$, exact attainment `activationFraction_meanFieldTriggerTime`, and finite
   reachability `meanFieldTriggerTime_lt_top_of_antitone_monotone` under antitone $\lambda$,
   monotone $\mu$, and strictly positive drift at $\gamma \in [0, 1)$.

## Main declarations

* `Papers.arxiv_2505_21350.meanFieldDrift`,
  `Papers.arxiv_2505_21350.twoStateMeanFieldGen`,
  `Papers.arxiv_2505_21350.passiveInitSimplex`,
  `Papers.arxiv_2505_21350.activationFraction`,
  `Papers.arxiv_2505_21350.activationFraction_zero`,
  `Papers.arxiv_2505_21350.activationFraction_mem_Icc`,
  `Papers.arxiv_2505_21350.hasDerivAt_activationFraction`,
  `Papers.arxiv_2505_21350.continuousOn_activationFraction`,
  `Papers.arxiv_2505_21350.eq_activationFraction_of_hasDerivAt`.
* `Papers.arxiv_2505_21350.meanFieldTriggerTime`,
  `Papers.arxiv_2505_21350.meanFieldTriggerTime_mono`,
  `Papers.arxiv_2505_21350.meanFieldTriggerTime_nonpos`,
  `Papers.arxiv_2505_21350.activationFraction_meanFieldTriggerTime`,
  `Papers.arxiv_2505_21350.meanFieldTriggerTime_lt_top_of_antitone_monotone`.

## Source correspondence

`Signal_network.tex` (`arXiv:2505.21350`):
* `\label{Lem1}`, `\eqref{AP-Ahat}` (Section 3.1): `meanFieldDrift`, `activationFraction`,
  `activationFraction_zero`, `activationFraction_mem_Icc`, `hasDerivAt_activationFraction`,
  `continuousOn_activationFraction`, `eq_activationFraction_of_hasDerivAt`.
* `\label{taualpha}` (Remark 3.1): `meanFieldTriggerTime`, `meanFieldTriggerTime_mono`,
  `meanFieldTriggerTime_nonpos`, `activationFraction_meanFieldTriggerTime`,
  `meanFieldTriggerTime_lt_top_of_antitone_monotone`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2505_21350

section MeanFieldActivation

/-- Autonomous mean-field drift `(1 - a) * lam a - a * mu a` for the activation fraction. -/
def meanFieldDrift (lam mu : ℝ → ℝ) (a : ℝ) : ℝ := (1 - a) * lam a - a * mu a

/-- Definitional equality for `meanFieldDrift`. -/
theorem meanFieldDrift_def (lam mu : ℝ → ℝ) :
    meanFieldDrift lam mu = fun a ↦ (1 - a) * lam a - a * mu a := rfl

/-- Evaluation formula for `meanFieldDrift`. -/
@[simp, grind =]
theorem meanFieldDrift_apply (lam mu : ℝ → ℝ) (a : ℝ) :
    meanFieldDrift lam mu a = (1 - a) * lam a - a * mu a := rfl

/-- Two-state mean-field generator matrix on `Bool` (`false` = passive, `true` = active)
used to realize the autonomous activation fraction ODE. -/
def twoStateMeanFieldGen (lam mu : ℝ → ℝ) (η : EuclideanSpace ℝ Bool) :
    Matrix Bool Bool ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | false, false => -lam (η true)
    | false, true => lam (η true)
    | true, false => mu (η true)
    | true, true => -mu (η true)

/-- Initial simplex state `(1, 0)` on `Bool` (all nodes initially passive). -/
def passiveInitSimplex : EuclideanSpace ℝ Bool :=
  WithLp.toLp 2 fun b ↦ match b with | false => (1 : ℝ) | true => 0

private lemma passiveInitSimplex_mem :
    (∀ i, 0 ≤ passiveInitSimplex i) ∧ ∑ i, passiveInitSimplex i = 1 :=
  ⟨fun i ↦ by cases i <;> simp [passiveInitSimplex], by simp [passiveInitSimplex]⟩

private lemma twoStateMeanFieldGen_isMarkovGenerator {lam mu : ℝ → ℝ}
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a)
    (η : EuclideanSpace ℝ Bool) (hη : (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1) :
    (twoStateMeanFieldGen lam mu η).IsMarkovGenerator := by
  have hsum : η false + η true = 1 := by
    have hs : η true + η false = 1 := by simpa [Fintype.sum_bool] using hη.2
    linarith
  have hrate := hnonneg (η true) ⟨hη.1 true, by linarith [hη.1 false]⟩
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_,
    fun i ↦ by cases i <;> simp [twoStateMeanFieldGen]⟩
  cases i <;> cases j
  · exact absurd rfl hij
  · exact hrate.1
  · exact hrate.2
  · exact absurd rfl hij

private lemma kolmogorovDrift_twoStateMeanFieldGen {lam mu : ℝ → ℝ}
    (η : EuclideanSpace ℝ Bool) (hsum : η false + η true = 1) :
    Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) η true =
      meanFieldDrift lam mu (η true) := by
  have hf : η false = 1 - η true := by linarith
  simp only [Matrix.kolmogorovDrift_apply, Fintype.sum_bool, twoStateMeanFieldGen, Matrix.of_apply,
    hf, meanFieldDrift_apply]; ring

private lemma lipschitzOn_kolmogorovDrift_twoState {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu))
      {η : EuclideanSpace ℝ Bool | (∀ i, 0 ≤ η i) ∧ ∑ i, η i = 1} := by
  let K : ℝ := |lam 0| + |mu 0| + (L_lam : ℝ) + (L_mu : ℝ)
  have hK : 0 ≤ K := by positivity
  refine ⟨4 * (1 + L_lam + L_mu + Real.toNNReal K),
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hx_sum : x false + x true = 1 := by
    have hs : x true + x false = 1 := by simpa [Fintype.sum_bool] using hx.2
    linarith
  have hy_sum : y false + y true = 1 := by
    have hs : y true + y false = 1 := by simpa [Fintype.sum_bool] using hy.2
    linarith
  have hax : x true ∈ Icc 0 1 := ⟨hx.1 true, by linarith [hx.1 false]⟩
  have hay : y true ∈ Icc 0 1 := ⟨hy.1 true, by linarith [hy.1 false]⟩
  have hbound (f : ℝ → ℝ) (Lf : ℝ≥0) (hf : LipschitzOnWith Lf f (Icc 0 1)) :
      |f (x true)| ≤ |f 0| + (Lf : ℝ) := by
    have hd := hf.dist_le_mul (x true) hax 0 (by simp)
    rw [Real.dist_eq, Real.dist_eq, sub_zero] at hd
    have h1 : |x true| ≤ 1 := by rw [abs_of_nonneg hax.1]; exact hax.2
    calc |f (x true)| = |(f (x true) - f 0) + f 0| := by ring_nf
      _ ≤ |f (x true) - f 0| + |f 0| := abs_add_le _ _
      _ ≤ (Lf : ℝ) * |x true| + |f 0| := by linarith
      _ ≤ (Lf : ℝ) * 1 + |f 0| := by gcongr
      _ = |f 0| + (Lf : ℝ) := by ring
  have hlam_bound := hbound lam L_lam hlam
  have hmu_bound := hbound mu L_mu hmu
  have hlam_diff : |lam (x true) - lam (y true)| ≤ (L_lam : ℝ) * |x true - y true| := by
    simpa [Real.dist_eq] using hlam.dist_le_mul (x true) hax (y true) hay
  have hmu_diff : |mu (x true) - mu (y true)| ≤ (L_mu : ℝ) * |x true - y true| := by
    simpa [Real.dist_eq] using hmu.dist_le_mul (x true) hax (y true) hay
  have hdrift_t :
      |Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) x true -
          Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) y true| ≤
        (1 + (L_lam : ℝ) + (L_mu : ℝ) + K) * |x true - y true| := by
    rw [kolmogorovDrift_twoStateMeanFieldGen x hx_sum,
      kolmogorovDrift_twoStateMeanFieldGen y hy_sum]
    rw [show meanFieldDrift lam mu (x true) - meanFieldDrift lam mu (y true) =
      (1 - y true) * (lam (x true) - lam (y true)) - (x true - y true) * lam (x true) -
        y true * (mu (x true) - mu (y true)) - (x true - y true) * mu (x true) by
      simp only [meanFieldDrift_apply]; ring]
    have h1y : |1 - y true| ≤ 1 := by rw [abs_of_nonneg (by linarith [hay.2])]; linarith [hay.1]
    have hy1 : |y true| ≤ 1 := by rw [abs_of_nonneg hay.1]; exact hay.2
    calc |((1 - y true) * (lam (x true) - lam (y true)) - (x true - y true) * lam (x true) -
          y true * (mu (x true) - mu (y true))) - (x true - y true) * mu (x true)|
      _ ≤ |1 - y true| * |lam (x true) - lam (y true)| + |x true - y true| * |lam (x true)| +
            |y true| * |mu (x true) - mu (y true)| + |x true - y true| * |mu (x true)| := by
          have h1 := abs_sub ((1 - y true) * (lam (x true) - lam (y true)) -
            (x true - y true) * lam (x true) - y true * (mu (x true) - mu (y true)))
            ((x true - y true) * mu (x true))
          have h2 := abs_sub ((1 - y true) * (lam (x true) - lam (y true)) -
            (x true - y true) * lam (x true)) (y true * (mu (x true) - mu (y true)))
          have h3 := abs_sub ((1 - y true) * (lam (x true) - lam (y true)))
            ((x true - y true) * lam (x true))
          simp only [abs_mul] at h1 h2 h3 ⊢; linarith
      _ ≤ 1 * ((L_lam : ℝ) * |x true - y true|) + |x true - y true| * (|lam 0| + L_lam) +
            1 * ((L_mu : ℝ) * |x true - y true|) + |x true - y true| * (|mu 0| + L_mu) := by gcongr
      _ ≤ (1 + (L_lam : ℝ) + (L_mu : ℝ) + K) * |x true - y true| := by
          dsimp only [K]; nlinarith [abs_nonneg (x true - y true)]
  have hdrift_f :
      Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) x false -
          Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) y false =
        -(Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) x true -
          Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) y true) := by
    have hz (z : EuclideanSpace ℝ Bool) :
        Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) z false +
          Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) z true = 0 := by
      simp only [Matrix.kolmogorovDrift_apply, Fintype.sum_bool, twoStateMeanFieldGen,
        Matrix.of_apply]; ring
    linarith [hz x, hz y]
  have hxy_t : |x true - y true| ≤ dist x y := by
    calc |x true - y true| = √((x true - y true) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ √(∑ b : Bool, (x b - y b) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [Fintype.sum_bool]; linarith [sq_nonneg (x false - y false)]
      _ = ‖x - y‖ := by
          have hsq : ∑ b : Bool, (x b - y b) ^ 2 = ‖x - y‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]; rfl
          rw [hsq, Real.sqrt_sq (norm_nonneg _)]
      _ = dist x y := (dist_eq_norm x y).symm
  rw [dist_eq_norm]
  have hnorm_le :
      ‖Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) x -
          Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) y‖ ≤
        2 * |Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) x true -
          Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) y true| := by
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    rw [← sq, ← sq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_bool, PiLp.sub_apply,
      PiLp.sub_apply, hdrift_f, neg_sq, mul_pow, sq_abs]
    linarith [sq_nonneg (Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) x true -
      Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) y true)]
  refine hnorm_le.trans ?_
  calc 2 * |Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) x true -
        Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) y true|
    _ ≤ 2 * ((1 + (L_lam : ℝ) + (L_mu : ℝ) + K) * dist x y) := by
        gcongr; exact hdrift_t.trans (mul_le_mul_of_nonneg_left hxy_t (by positivity))
    _ ≤ ((4 * (1 + L_lam + L_mu + Real.toNNReal K) : ℝ≥0) : ℝ) * dist x y := by
        push_cast; rw [Real.coe_toNNReal K hK]
        nlinarith [dist_nonneg (x := x) (y := y), show 0 ≤ 1 + (L_lam : ℝ) + (L_mu : ℝ) + K by
          positivity]

/-- The mean-field activation fraction `â(t)`, defined as the active coordinate of the two-state
nonlinear Markov simplex flow starting from the all-passive distribution. -/
noncomputable def activationFraction (lam mu : ℝ → ℝ) (t : ℝ) : ℝ :=
  Matrix.nonlinearMarkovFlow (twoStateMeanFieldGen lam mu) passiveInitSimplex t true

/-- Definitional equality for `activationFraction`. -/
theorem activationFraction_def (lam mu : ℝ → ℝ) :
    activationFraction lam mu = fun t ↦
      Matrix.nonlinearMarkovFlow (twoStateMeanFieldGen lam mu) passiveInitSimplex t true := rfl

/-- Evaluation formula for `activationFraction`. -/
@[grind =]
theorem activationFraction_apply (lam mu : ℝ → ℝ) (t : ℝ) :
    activationFraction lam mu t =
      Matrix.nonlinearMarkovFlow (twoStateMeanFieldGen lam mu) passiveInitSimplex t true := rfl

/-- Initially all nodes are passive: `activationFraction lam mu 0 = 0`. -/
@[simp, grind =]
theorem activationFraction_zero (lam mu : ℝ → ℝ) : activationFraction lam mu 0 = 0 := by
  rw [activationFraction_apply, Matrix.nonlinearMarkovFlow_zero]; rfl

/-- Simplex invariance for the mean-field activation fraction:
`activationFraction lam mu t ∈ [0, 1]` for all `t ≥ 0` whenever `lam, mu` are Lipschitz and
nonnegative on `[0, 1]`. -/
theorem activationFraction_mem_Icc {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a) {t : ℝ} (ht : 0 ≤ t) :
    activationFraction lam mu t ∈ Icc 0 1 := by
  obtain ⟨L, hL⟩ := lipschitzOn_kolmogorovDrift_twoState hlam hmu
  have hmem := Matrix.nonlinearMarkovFlow_mem_simplex
    (twoStateMeanFieldGen_isMarkovGenerator hnonneg) hL passiveInitSimplex_mem ht
  have hsum : Matrix.nonlinearMarkovFlow (twoStateMeanFieldGen lam mu) passiveInitSimplex t true +
      Matrix.nonlinearMarkovFlow (twoStateMeanFieldGen lam mu) passiveInitSimplex t false = 1 := by
    simpa [Fintype.sum_bool] using hmem.2
  rw [activationFraction_apply]
  exact ⟨hmem.1 true, by linarith [hmem.1 false]⟩

/-- The mean-field activation fraction satisfies the autonomous ODE
`d/dt â(t) = (1 - â(t)) λ(â(t)) - â(t) μ(â(t))` on `[0, ∞)`. -/
theorem hasDerivAt_activationFraction {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (activationFraction lam mu)
      ((1 - activationFraction lam mu t) * lam (activationFraction lam mu t) -
        activationFraction lam mu t * mu (activationFraction lam mu t)) t := by
  obtain ⟨L, hL⟩ := lipschitzOn_kolmogorovDrift_twoState hlam hmu
  have hmem := Matrix.nonlinearMarkovFlow_mem_simplex
    (twoStateMeanFieldGen_isMarkovGenerator hnonneg) hL passiveInitSimplex_mem ht
  have hsum : Matrix.nonlinearMarkovFlow (twoStateMeanFieldGen lam mu) passiveInitSimplex t false +
      Matrix.nonlinearMarkovFlow (twoStateMeanFieldGen lam mu) passiveInitSimplex t true = 1 := by
    have hs : Matrix.nonlinearMarkovFlow (twoStateMeanFieldGen lam mu) passiveInitSimplex t true +
        Matrix.nonlinearMarkovFlow (twoStateMeanFieldGen lam mu)
          passiveInitSimplex t false = 1 := by
      simpa [Fintype.sum_bool] using hmem.2
    linarith
  have hd : HasDerivAt (fun s ↦
      Matrix.nonlinearMarkovFlow (twoStateMeanFieldGen lam mu) passiveInitSimplex s true)
      (Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu)
        (Matrix.nonlinearMarkovFlow (twoStateMeanFieldGen lam mu) passiveInitSimplex t) true) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) true).hasFDerivAt.comp_hasDerivAt t
      (Matrix.hasDerivAt_nonlinearMarkovFlow
        (twoStateMeanFieldGen_isMarkovGenerator hnonneg) hL passiveInitSimplex_mem ht)
  rw [kolmogorovDrift_twoStateMeanFieldGen _ hsum, meanFieldDrift_apply] at hd
  simpa [activationFraction_def] using hd

/-- Continuity of `activationFraction lam mu` on `[0, ∞)`. -/
theorem continuousOn_activationFraction {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a) :
    ContinuousOn (activationFraction lam mu) (Ici 0) := fun _ ht ↦
  (hasDerivAt_activationFraction hlam hmu hnonneg ht).continuousAt.continuousWithinAt

/-- Uniqueness for the mean-field activation ODE: any `[0, 1]`-valued differentiable curve
starting at `0` with derivative `meanFieldDrift lam mu (u t)` on `[0, ∞)` equals
`activationFraction lam mu` on `[0, ∞)`. -/
theorem eq_activationFraction_of_hasDerivAt {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a)
    {u : ℝ → ℝ} (hu0 : u 0 = 0) (hu_mem : ∀ t, 0 ≤ t → u t ∈ Icc 0 1)
    (hu_deriv : ∀ t, 0 ≤ t → HasDerivAt u (meanFieldDrift lam mu (u t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    u t = activationFraction lam mu t := by
  obtain ⟨L, hL⟩ := lipschitzOn_kolmogorovDrift_twoState hlam hmu
  let ζ : ℝ → EuclideanSpace ℝ Bool := fun s ↦
    WithLp.toLp 2 fun b ↦ match b with | false => 1 - u s | true => u s
  have hζ0 : ζ 0 = passiveInitSimplex := by ext b; cases b <;> simp [ζ, passiveInitSimplex, hu0]
  have hζ_mem : ∀ s, 0 ≤ s → (∀ i, 0 ≤ ζ s i) ∧ ∑ i, ζ s i = 1 := fun s hs ↦
    ⟨fun i ↦ by cases i; · dsimp only [ζ, PiLp.toLp_apply]; linarith [(hu_mem s hs).2]
                · exact (hu_mem s hs).1, by simp [ζ]⟩
  have hζ_deriv : ∀ s, 0 ≤ s →
      HasDerivAt ζ (Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) (ζ s)) s := fun s hs ↦ by
    have hsum : ζ s false + ζ s true = 1 := by simp [ζ]
    have hd_true : HasDerivAt (fun r ↦ ζ r true)
        (Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) (ζ s) true) s := by
      rw [kolmogorovDrift_twoStateMeanFieldGen _ hsum]; exact hu_deriv s hs
    have hd_false : HasDerivAt (fun r ↦ ζ r false)
        (Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) (ζ s) false) s := by
      have hz : Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) (ζ s) false =
          -Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) (ζ s) true := by
        have htot : Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) (ζ s) false +
            Matrix.kolmogorovDrift (twoStateMeanFieldGen lam mu) (ζ s) true = 0 := by
          simp only [Matrix.kolmogorovDrift_apply, Fintype.sum_bool, twoStateMeanFieldGen,
            Matrix.of_apply]; ring
        linarith
      rw [hz, kolmogorovDrift_twoStateMeanFieldGen _ hsum]
      exact ((hasDerivAt_const s (1 : ℝ)).sub (hu_deriv s hs)).congr_deriv (by ring)
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Bool ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_pi.mpr fun b ↦ by cases b <;> assumption)
  have heq := Matrix.eq_nonlinearMarkovFlow_of_hasDerivAt
    (twoStateMeanFieldGen_isMarkovGenerator hnonneg) hL passiveInitSimplex_mem
    hζ0 hζ_mem hζ_deriv ht
  simpa [ζ, activationFraction_apply] using congrArg (fun η : EuclideanSpace ℝ Bool ↦ η true) heq

/-- The deterministic mean-field trigger time `inf {t ≥ 0 | γ ≤ activationFraction lam mu t}`
in `ℝ≥0∞`. -/
noncomputable def meanFieldTriggerTime (lam mu : ℝ → ℝ) (γ : ℝ) : ℝ≥0∞ :=
  ⨅ t : {t : ℝ≥0 | γ ≤ activationFraction lam mu (t : ℝ)}, (t.1 : ℝ≥0∞)

/-- Definitional equality for `meanFieldTriggerTime`. -/
theorem meanFieldTriggerTime_def (lam mu : ℝ → ℝ) (γ : ℝ) :
    meanFieldTriggerTime lam mu γ =
      ⨅ t : {t : ℝ≥0 | γ ≤ activationFraction lam mu (t : ℝ)}, (t.1 : ℝ≥0∞) := rfl

/-- Monotonicity of `meanFieldTriggerTime lam mu` in the threshold `γ`. -/
theorem meanFieldTriggerTime_mono (lam mu : ℝ → ℝ) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    meanFieldTriggerTime lam mu γ₁ ≤ meanFieldTriggerTime lam mu γ₂ :=
  le_iInf fun t ↦ iInf_le (fun s : {s : ℝ≥0 | γ₁ ≤ activationFraction lam mu (s : ℝ)} ↦
    (s.1 : ℝ≥0∞)) ⟨t.1, hγ.trans t.2⟩

/-- For nonpositive threshold `γ ≤ 0`, the deterministic trigger time is `0`. -/
@[simp]
theorem meanFieldTriggerTime_nonpos (lam mu : ℝ → ℝ) {γ : ℝ} (hγ : γ ≤ 0) :
    meanFieldTriggerTime lam mu γ = 0 := by
  refine le_antisymm ?_ bot_le
  have h0 : γ ≤ activationFraction lam mu ((0 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_zero, activationFraction_zero]; exact hγ
  exact (iInf_le (fun s : {s : ℝ≥0 | γ ≤ activationFraction lam mu (s : ℝ)} ↦ (s.1 : ℝ≥0∞))
    ⟨0, h0⟩).trans_eq rfl

/-- Attainment at the deterministic trigger time: whenever `0 ≤ γ` and
`meanFieldTriggerTime lam mu γ < ⊤`, the activation fraction equals `γ` at the trigger time. -/
theorem activationFraction_meanFieldTriggerTime {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hlt : meanFieldTriggerTime lam mu γ < ⊤) :
    activationFraction lam mu (meanFieldTriggerTime lam mu γ).toReal = γ := by
  classical
  let S : Set ℝ≥0 := {t : ℝ≥0 | γ ≤ activationFraction lam mu (t : ℝ)}
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hinf : meanFieldTriggerTime lam mu γ = ⊤ := by
      simp only [meanFieldTriggerTime_def]
      let _ : IsEmpty S := Set.isEmpty_coe_sort.mpr h
      exact (iInf_of_isEmpty (fun t : S ↦ (t.1 : ℝ≥0∞))).trans sInf_empty
    exact hlt.ne hinf
  let S_real : Set ℝ := (Subtype.val : ℝ≥0 → ℝ) '' S
  have hS_real_ne : S_real.Nonempty := hne.image _
  have hS_real_bdd : BddBelow S_real := ⟨0, fun x ⟨t, _, hx⟩ ↦ hx ▸ t.2⟩
  let τ : ℝ≥0 := ⟨sInf S_real, le_csInf hS_real_ne fun x ⟨t, _, hx⟩ ↦ hx ▸ t.2⟩
  have hτ_eq : (τ : ℝ≥0∞) = meanFieldTriggerTime lam mu γ := by
    refine le_antisymm ?_ ?_
    · rw [meanFieldTriggerTime_def, le_iInf_iff]
      intro t
      exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp (csInf_le hS_real_bdd ⟨t.1, t.2, rfl⟩))
    · rw [← ENNReal.toReal_le_toReal hlt.ne ENNReal.coe_ne_top, ENNReal.coe_toReal]
      refine le_csInf hS_real_ne fun x ⟨t, ht, hx⟩ ↦ hx ▸ ?_
      have hle : meanFieldTriggerTime lam mu γ ≤ ENNReal.ofNNReal t := by
        rw [meanFieldTriggerTime_def]; exact iInf_le (fun s : S ↦ (s.1 : ℝ≥0∞)) ⟨t, ht⟩
      exact (ENNReal.toReal_mono ENNReal.coe_ne_top hle).trans_eq (ENNReal.coe_toReal t)
  have hτ_mem : τ ∈ S := by
    have hS_real_closed : IsClosed S_real := by
      have him : S_real = Ici 0 ∩ (activationFraction lam mu) ⁻¹' Ici γ := by
        ext x; exact ⟨fun ⟨t, ht, hx⟩ ↦ hx ▸ ⟨t.2, ht⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h1⟩, h2, rfl⟩⟩
      rw [him]
      exact (continuousOn_activationFraction hlam hmu hnonneg).preimage_isClosed_of_isClosed
        isClosed_Ici isClosed_Ici
    have hmem_real : (τ : ℝ) ∈ S_real := hS_real_closed.csInf_mem hS_real_ne hS_real_bdd
    rcases hmem_real with ⟨t, ht, hteq⟩
    exact (NNReal.coe_injective hteq) ▸ ht
  rw [← hτ_eq, ENNReal.coe_toReal]
  refine le_antisymm ?_ hτ_mem
  by_contra hgt; push Not at hgt
  have hτ_pos : (0 : ℝ≥0) < τ := by
    by_contra h0
    have hτ0 : τ = 0 := le_antisymm (not_lt.mp h0) bot_le
    rw [hτ0, NNReal.coe_zero, activationFraction_zero] at hgt; linarith [hγ0]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (hasDerivAt_activationFraction hlam hmu hnonneg τ.2).continuousAt
    ((activationFraction lam mu τ - γ) / 2) (by linarith)
  let r_val : ℝ := (τ : ℝ) - min ((τ : ℝ) / 2) (δ / 2)
  have hr_nn : 0 ≤ r_val := by
    have hle : min ((τ : ℝ) / 2) (δ / 2) ≤ (τ : ℝ) / 2 := min_le_left _ _
    dsimp only [r_val]; linarith [NNReal.coe_nonneg τ]
  let r : ℝ≥0 := ⟨r_val, hr_nn⟩
  have hmin_pos : 0 < min ((τ : ℝ) / 2) (δ / 2) := lt_min (half_pos hτ_pos) (half_pos hδ_pos)
  have hr_dist : dist (r : ℝ) (τ : ℝ) < δ := by
    change |r_val - (τ : ℝ)| < δ
    rw [show r_val - (τ : ℝ) = -min ((τ : ℝ) / 2) (δ / 2) by dsimp only [r_val]; ring,
      abs_neg, abs_of_pos hmin_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  have hr_mem : r ∈ S := by
    have h1 := hδ hr_dist; rw [Real.dist_eq] at h1
    have h1' : -((activationFraction lam mu (τ : ℝ) - γ) / 2) <
        activationFraction lam mu (r : ℝ) - activationFraction lam mu (τ : ℝ) := (abs_lt.mp h1).1
    have hgt' : γ < activationFraction lam mu (τ : ℝ) := hgt
    have hge : γ < activationFraction lam mu (r : ℝ) := by linarith
    exact hge.le
  have hle_r : (τ : ℝ) ≤ (r : ℝ) := csInf_le hS_real_bdd ⟨r, hr_mem, rfl⟩
  have hr_lt : (r : ℝ) < (τ : ℝ) := by change r_val < (τ : ℝ); dsimp only [r_val]; linarith
  linarith

/-- Finite reachability of the deterministic trigger time under antitone activation rate `lam`,
monotone deactivation rate `mu`, and strictly positive drift at `γ ∈ [0, 1)`. -/
theorem meanFieldTriggerTime_lt_top_of_antitone_monotone {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam_lip : LipschitzOnWith L_lam lam (Icc 0 1))
    (hmu_lip : LipschitzOnWith L_mu mu (Icc 0 1))
    (hlam_anti : AntitoneOn lam (Icc 0 1)) (hmu_mono : MonotoneOn mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hdrift_pos : γ * mu γ < (1 - γ) * lam γ) :
    meanFieldTriggerTime lam mu γ < ⊤ := by
  let δ : ℝ := (1 - γ) * lam γ - γ * mu γ
  have hδ : 0 < δ := sub_pos.mpr hdrift_pos
  let T : ℝ := (γ + 1) / δ
  have hT_pos : 0 < T := div_pos (by linarith) hδ
  by_contra hnot
  have htop : meanFieldTriggerTime lam mu γ = ⊤ := le_antisymm le_top (not_lt.mp hnot)
  have h_lt : ∀ t ≥ 0, activationFraction lam mu t < γ := by
    intro t ht; by_contra hge; push Not at hge
    let t0 : ℝ≥0 := ⟨t, ht⟩
    have hle : meanFieldTriggerTime lam mu γ ≤ (t0 : ℝ≥0∞) :=
      iInf_le (fun s : {s : ℝ≥0 | γ ≤ activationFraction lam mu (s : ℝ)} ↦ (s.1 : ℝ≥0∞))
        ⟨t0, hge⟩
    rw [htop] at hle; exact ENNReal.coe_ne_top (top_le_iff.mp hle)
  let g : ℝ → ℝ := fun t ↦ activationFraction lam mu t - δ * t
  have hg_mono : MonotoneOn g (Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (((continuousOn_activationFraction hlam_lip hmu_lip hnonneg).mono
        Icc_subset_Ici_self).sub (continuousOn_const.mul continuousOn_id)) ?_ ?_
    · intro t ht
      have ht' : t ∈ Icc 0 T := interior_subset ht
      have hd_id : HasDerivAt (fun r : ℝ ↦ δ * r) δ t := by
        simpa using (hasDerivAt_id' t).const_mul δ
      have hd_g : HasDerivAt g
          ((1 - activationFraction lam mu t) * lam (activationFraction lam mu t) -
            activationFraction lam mu t * mu (activationFraction lam mu t) - δ) t :=
        (hasDerivAt_activationFraction hlam_lip hmu_lip hnonneg ht'.1).sub hd_id
      exact hd_g.differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc 0 T := interior_subset ht
      have hd_id : HasDerivAt (fun r : ℝ ↦ δ * r) δ t := by
        simpa using (hasDerivAt_id' t).const_mul δ
      have hd_g : HasDerivAt g
          ((1 - activationFraction lam mu t) * lam (activationFraction lam mu t) -
            activationFraction lam mu t * mu (activationFraction lam mu t) - δ) t :=
        (hasDerivAt_activationFraction hlam_lip hmu_lip hnonneg ht'.1).sub hd_id
      rw [hd_g.deriv]
      have ha_mem := activationFraction_mem_Icc hlam_lip hmu_lip hnonneg ht'.1
      have ha_lt := h_lt t ht'.1
      have hγ_mem : γ ∈ Icc 0 1 := ⟨hγ0, hγ1.le⟩
      have h1 : (1 - γ) * lam γ ≤
          (1 - activationFraction lam mu t) * lam (activationFraction lam mu t) :=
        mul_le_mul (by linarith) (hlam_anti ha_mem hγ_mem ha_lt.le)
          (hnonneg γ hγ_mem).1 (by linarith)
      have h2 : activationFraction lam mu t * mu (activationFraction lam mu t) ≤ γ * mu γ :=
        mul_le_mul ha_lt.le (hmu_mono ha_mem hγ_mem ha_lt.le) (hnonneg _ ha_mem).2 hγ0
      dsimp only [δ]; linarith
  have hgT := hg_mono ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
  have hg0 : g 0 = 0 := by
    change activationFraction lam mu 0 - δ * 0 = 0
    rw [activationFraction_zero, mul_zero, sub_zero]
  have hT_mul : δ * T = γ + 1 := by simp only [T]; field_simp
  linarith [h_lt T hT_pos.le, show γ + 1 ≤ activationFraction lam mu T by
    have : 0 ≤ activationFraction lam mu T - δ * T := by linarith
    linarith]

end MeanFieldActivation

end Papers.arxiv_2505_21350
