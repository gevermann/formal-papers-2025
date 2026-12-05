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

public import Papers.arxiv_2505_21350.MeanFieldActivation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Absorbed Key-Nodes Coupled ODE System and Uniqueness

Time-inhomogeneous absorbed $(k + 1)$-state key-node count generator, marginal evolution
probabilities $p_0(t), \ldots, p_k(t)$, master Kolmogorov differential equations, repaired
boundary differential equations for all $k \ge 1$, and uniqueness on $[0, T]$ from Section 3.2 of
Heidergott, den Hollander, Lindner, and Parvaneh (`arXiv:2505.21350`):
1. **Absorbed generator and marginal probabilities**: `absorbedKeyNodesGen`, regularity
   (`continuous_absorbedKeyNodesGen`, `isMarkovGenerator_absorbedKeyNodesGen`,
   `isLocallyIntegrableGenerator_absorbedKeyNodesGen`), `keyNodesAbsorbedProb`, initial
   conditions, probability conservation `sum_keyNodesAbsorbedProb_eq_one`, interval bounds,
   strict survival positivity `one_sub_keyNodesAbsorbedProb_last_pos`, and continuity.
2. **Coupled ODE system (`\eqref{ODEs}`) and uniqueness**: master forward Kolmogorov equations
   (`hasDerivWithinAt_keyNodesAbsorbedProb_master`, `hasDerivAt_keyNodesAbsorbedProb_master`),
   repaired `j = 0` equation (`hasDerivWithinAt_keyNodesAbsorbedProb_zero` and
   `hasDerivWithinAt_keyNodesAbsorbedProb_zero_of_two_le`), interior `1 ≤ j ≤ k - 2` equations,
   pre-absorbing `j = k - 1` equation, absorbing `j = k` equation, and uniqueness
   `eqOn_keyNodesAbsorbedProb_of_hasDerivAt`.

## Main declarations

* `Papers.arxiv_2505_21350.absorbedKeyNodesGen`,
  `Papers.arxiv_2505_21350.continuous_absorbedKeyNodesGen`,
  `Papers.arxiv_2505_21350.isMarkovGenerator_absorbedKeyNodesGen`,
  `Papers.arxiv_2505_21350.isLocallyIntegrableGenerator_absorbedKeyNodesGen`,
  `Papers.arxiv_2505_21350.keyNodesAbsorbedProb`,
  `Papers.arxiv_2505_21350.keyNodesAbsorbedProb_zero_zero`,
  `Papers.arxiv_2505_21350.keyNodesAbsorbedProb_zero_of_ne`,
  `Papers.arxiv_2505_21350.keyNodesAbsorbedProb_mem_Icc`,
  `Papers.arxiv_2505_21350.sum_keyNodesAbsorbedProb_eq_one`,
  `Papers.arxiv_2505_21350.one_sub_keyNodesAbsorbedProb_last_pos`,
  `Papers.arxiv_2505_21350.continuous_keyNodesAbsorbedProb`.
* `Papers.arxiv_2505_21350.hasDerivWithinAt_keyNodesAbsorbedProb_master`,
  `Papers.arxiv_2505_21350.hasDerivAt_keyNodesAbsorbedProb_master`,
  `Papers.arxiv_2505_21350.hasDerivWithinAt_keyNodesAbsorbedProb_zero`,
  `Papers.arxiv_2505_21350.hasDerivWithinAt_keyNodesAbsorbedProb_zero_of_two_le`,
  `Papers.arxiv_2505_21350.hasDerivWithinAt_keyNodesAbsorbedProb_interior`,
  `Papers.arxiv_2505_21350.hasDerivWithinAt_keyNodesAbsorbedProb_pred_last`,
  `Papers.arxiv_2505_21350.hasDerivWithinAt_keyNodesAbsorbedProb_last`,
  `Papers.arxiv_2505_21350.eqOn_keyNodesAbsorbedProb_of_hasDerivAt`.

## Source correspondence

`Signal_network.tex` (`arXiv:2505.21350`):
* `\label{th:tauk}`, `\eqref{ODEs}` (Section 3.2): `absorbedKeyNodesGen`, `keyNodesAbsorbedProb`,
  `keyNodesAbsorbedProb_zero_zero`, `keyNodesAbsorbedProb_zero_of_ne`,
  `keyNodesAbsorbedProb_mem_Icc`, `sum_keyNodesAbsorbedProb_eq_one`,
  `one_sub_keyNodesAbsorbedProb_last_pos`, `hasDerivWithinAt_keyNodesAbsorbedProb_master`,
  `hasDerivAt_keyNodesAbsorbedProb_master`, `hasDerivWithinAt_keyNodesAbsorbedProb_zero`,
  `hasDerivWithinAt_keyNodesAbsorbedProb_zero_of_two_le`,
  `hasDerivWithinAt_keyNodesAbsorbedProb_interior`,
  `hasDerivWithinAt_keyNodesAbsorbedProb_pred_last`,
  `hasDerivWithinAt_keyNodesAbsorbedProb_last`, `eqOn_keyNodesAbsorbedProb_of_hasDerivAt`.

## Formalization Notes

* `\eqref{ODEs}` in Theorem `\ref{th:tauk}` states `dp₀/dt = p₁(t) μ(â(t)) - p₀(t) k λ(â(t))`
  for `k ≥ 1` without restricting `k > 1`. At `k = 1`, `S₁` is absorbing, so
  `dp₀/dt = -p₀(t) λ(â(t))`. Guarding the `p₁ μ` term by `1 < k`
  (`hasDerivWithinAt_keyNodesAbsorbedProb_zero`) restores exact consistency for all `k ≥ 1`.
-/

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2505_21350

section KeyNodesAbsorbedODE

/-- Time-inhomogeneous `(k + 1) × (k + 1)` generator matrix for the absorbed key-node count
process (`S_k` absorbing), using `max t 0` so the generator is globally continuous on `ℝ`. -/
noncomputable def absorbedKeyNodesGen (k : ℕ) (lam mu : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  let a := activationFraction lam mu (max t 0)
  Matrix.of fun i j ↦
    if i.1 = k then 0
    else if i.1 + 1 = j.1 then ((k - i.1 : ℕ) : ℝ) * lam a
    else if 1 ≤ i.1 ∧ j.1 + 1 = i.1 then (i.1 : ℝ) * mu a
    else if i = j then -(((k - i.1 : ℕ) : ℝ) * lam a + (i.1 : ℝ) * mu a)
    else 0

/-- Definitional equality for `absorbedKeyNodesGen`. -/
theorem absorbedKeyNodesGen_def (k : ℕ) (lam mu : ℝ → ℝ) (t : ℝ) :
    absorbedKeyNodesGen k lam mu t =
      let a := activationFraction lam mu (max t 0)
      Matrix.of fun i j ↦
        if i.1 = k then 0
        else if i.1 + 1 = j.1 then ((k - i.1 : ℕ) : ℝ) * lam a
        else if 1 ≤ i.1 ∧ j.1 + 1 = i.1 then (i.1 : ℝ) * mu a
        else if i = j then -(((k - i.1 : ℕ) : ℝ) * lam a + (i.1 : ℝ) * mu a)
        else 0 := rfl

/-- Global continuity of `absorbedKeyNodesGen k lam mu` on `ℝ`. -/
theorem continuous_absorbedKeyNodesGen {k : ℕ} {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a) :
    Continuous (absorbedKeyNodesGen k lam mu) := by
  have ha_cont : Continuous fun t : ℝ ↦ activationFraction lam mu (max t 0) :=
    (continuousOn_activationFraction hlam hmu hnonneg).comp_continuous
      (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  have hlam_cont := hlam.continuousOn.comp_continuous ha_cont fun t ↦
    activationFraction_mem_Icc hlam hmu hnonneg (le_max_right t 0)
  have hmu_cont := hmu.continuousOn.comp_continuous ha_cont fun t ↦
    activationFraction_mem_Icc hlam hmu hnonneg (le_max_right t 0)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  dsimp only [absorbedKeyNodesGen, Matrix.of_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul hlam_cont
  · exact continuous_const.mul hmu_cont
  · exact ((continuous_const.mul hlam_cont).add (continuous_const.mul hmu_cont)).neg
  · exact continuous_const

private lemma absorbedKeyNodesGen_up {k : ℕ} (lam mu : ℝ → ℝ) (t : ℝ) {i j : Fin (k + 1)}
    (hi : i.1 ≠ k) (hup : i.1 + 1 = j.1) :
    absorbedKeyNodesGen k lam mu t i j =
      ((k - i.1 : ℕ) : ℝ) * lam (activationFraction lam mu (max t 0)) := by
  simp [absorbedKeyNodesGen, hi, hup]

private lemma absorbedKeyNodesGen_dn {k : ℕ} (lam mu : ℝ → ℝ) (t : ℝ) {i j : Fin (k + 1)}
    (hi : i.1 ≠ k) (hdn : 1 ≤ i.1) (hstep : j.1 + 1 = i.1) :
    absorbedKeyNodesGen k lam mu t i j = (i.1 : ℝ) * mu (activationFraction lam mu (max t 0)) := by
  have hup : ¬ (i.1 + 1 = j.1) := by omega
  have hdn' : 1 ≤ i.1 ∧ j.1 + 1 = i.1 := ⟨hdn, hstep⟩
  simp [absorbedKeyNodesGen, hi, hup, hdn']

private lemma absorbedKeyNodesGen_diag {k : ℕ} (lam mu : ℝ → ℝ) (t : ℝ) {i : Fin (k + 1)}
    (hi : i.1 ≠ k) :
    absorbedKeyNodesGen k lam mu t i i =
      -(((k - i.1 : ℕ) : ℝ) * lam (activationFraction lam mu (max t 0)) +
        (i.1 : ℝ) * mu (activationFraction lam mu (max t 0))) := by
  simp [absorbedKeyNodesGen, hi]

private lemma absorbedKeyNodesGen_of_ne {k : ℕ} (lam mu : ℝ → ℝ) (t : ℝ) {i j : Fin (k + 1)}
    (hup : i.1 + 1 ≠ j.1) (hdn : ¬ (1 ≤ i.1 ∧ j.1 + 1 = i.1)) (hij : i ≠ j) :
    absorbedKeyNodesGen k lam mu t i j = 0 := by
  by_cases hi : i.1 = k
  · simp [absorbedKeyNodesGen, hi]
  · simp [absorbedKeyNodesGen, hi, hup, hdn, hij]

private lemma absorbedKeyNodesGen_row_sum_mul {k : ℕ} (lam mu : ℝ → ℝ) (t : ℝ) (v : Fin (k + 1) → ℝ)
    {i : Fin (k + 1)} (hi : i.1 < k) :
    (∑ j : Fin (k + 1), absorbedKeyNodesGen k lam mu t i j * v j) =
      ((k - i.1 : ℕ) : ℝ) * lam (activationFraction lam mu (max t 0)) * v ⟨i.1 + 1, by omega⟩ +
      (if _h : 1 ≤ i.1 then (i.1 : ℝ) * mu (activationFraction lam mu (max t 0)) *
        v ⟨i.1 - 1, by omega⟩ else 0) -
      (((k - i.1 : ℕ) : ℝ) * lam (activationFraction lam mu (max t 0)) +
        (i.1 : ℝ) * mu (activationFraction lam mu (max t 0))) * v i := by
  classical
  have hik : i.1 ≠ k := Nat.ne_of_lt hi
  let jUp : Fin (k + 1) := ⟨i.1 + 1, by omega⟩
  have hterm (j : Fin (k + 1)) :
      absorbedKeyNodesGen k lam mu t i j * v j =
        (if j = jUp then ((k - i.1 : ℕ) : ℝ) * lam (activationFraction lam mu (max t 0)) * v j
          else 0) +
        (if 1 ≤ i.1 ∧ j.1 + 1 = i.1 then
          (i.1 : ℝ) * mu (activationFraction lam mu (max t 0)) * v j else 0) -
        (if j = i then (((k - i.1 : ℕ) : ℝ) * lam (activationFraction lam mu (max t 0)) +
          (i.1 : ℝ) * mu (activationFraction lam mu (max t 0))) * v j else 0) := by
    by_cases hup : j = jUp
    · subst hup
      have h1 : i.1 + 1 = jUp.1 := rfl
      have h2 : ¬ (1 ≤ i.1 ∧ jUp.1 + 1 = i.1) := by dsimp [jUp]; omega
      have h3 : jUp ≠ i := by intro hc; have := congrArg Fin.val hc; dsimp [jUp] at this; omega
      rw [absorbedKeyNodesGen_up lam mu t hik h1]
      simp only [ite_true, h2, h3, ite_false, add_zero, sub_zero]
    · have hup' : i.1 + 1 ≠ j.1 := fun hc ↦ hup (Fin.ext hc.symm)
      by_cases hdn : 1 ≤ i.1 ∧ j.1 + 1 = i.1
      · have h3 : j ≠ i := by intro hc; subst hc; omega
        rw [absorbedKeyNodesGen_dn lam mu t hik hdn.1 hdn.2]
        simp only [hup, ite_false, hdn, and_self, ite_true, h3, zero_add, sub_zero]
      · by_cases heq : j = i
        · subst heq; rw [absorbedKeyNodesGen_diag lam mu t hik]
          simp only [hup, ite_false, hdn, ite_true, zero_add]; ring
        · rw [absorbedKeyNodesGen_of_ne lam mu t hup' hdn (Ne.symm heq)]
          simp only [hup, ite_false, hdn, heq, zero_mul, add_zero, sub_zero]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  congr 1; congr 1
  by_cases hi1 : 1 ≤ i.1
  · rw [dite_eq_left hi1]
    let jDn : Fin (k + 1) := ⟨i.1 - 1, by omega⟩
    rw [Finset.sum_eq_single jDn]
    · have hok : 1 ≤ i.1 ∧ jDn.1 + 1 = i.1 := ⟨hi1, by dsimp [jDn]; omega⟩
      simp only [hok, and_self, ite_true]; rfl
    · intro j _ hj
      have hne : ¬ (1 ≤ i.1 ∧ j.1 + 1 = i.1) := by rintro ⟨_, hc⟩; apply hj; ext; dsimp [jDn]; omega
      simp only [hne, ite_false]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dite_eq_right hi1]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : ¬ (1 ≤ i.1 ∧ j.1 + 1 = i.1) := fun h ↦ hi1 h.1
    simp only [hne, ite_false]

/-- Pointwise Markov generator property of `absorbedKeyNodesGen k lam mu t`. -/
theorem isMarkovGenerator_absorbedKeyNodesGen {k : ℕ} {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a) (t : ℝ) :
    (absorbedKeyNodesGen k lam mu t).IsMarkovGenerator := by
  have hrate := hnonneg _ (activationFraction_mem_Icc hlam hmu hnonneg (le_max_right t 0))
  refine ⟨Matrix.isMetzler_iff.mpr fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · by_cases hi : i.1 = k
    · simp [absorbedKeyNodesGen, hi]
    · by_cases hup : i.1 + 1 = j.1
      · rw [absorbedKeyNodesGen_up lam mu t hi hup]; exact mul_nonneg (Nat.cast_nonneg _) hrate.1
      · by_cases hdn : 1 ≤ i.1 ∧ j.1 + 1 = i.1
        · rw [absorbedKeyNodesGen_dn lam mu t hi hdn.1 hdn.2]
          exact mul_nonneg (Nat.cast_nonneg _) hrate.2
        · rw [absorbedKeyNodesGen_of_ne lam mu t hup hdn hij]
  · by_cases hik : i.1 = k
    · simp [absorbedKeyNodesGen, hik]
    · have hik_lt : i.1 < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hik
      have hsum := absorbedKeyNodesGen_row_sum_mul lam mu t (fun _ ↦ 1) hik_lt
      simp only [mul_one] at hsum; rw [hsum]
      by_cases hi1 : 1 ≤ i.1
      · rw [dite_eq_left hi1]; ring
      · have hi0 : i.1 = 0 := by omega
        rw [dite_eq_right hi1, hi0]; simp

/-- Local integrability of `absorbedKeyNodesGen k lam mu` on `[0, ∞)`. -/
theorem isLocallyIntegrableGenerator_absorbedKeyNodesGen {k : ℕ} {lam mu : ℝ → ℝ}
    {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a) :
    Matrix.IsLocallyIntegrableGenerator (absorbedKeyNodesGen k lam mu) := by
  have hcont := continuous_absorbedKeyNodesGen (k := k) hlam hmu hnonneg
  refine ⟨hcont.measurable, fun t _ ↦ isMarkovGenerator_absorbedKeyNodesGen hlam hmu hnonneg t,
    fun T _ ↦ (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (continuous_apply_apply i j).comp hcont).continuousOn.integrableOn_Icc⟩

/-- Distribution of the absorbed key-node count process at time `t`, starting from `0` active key
nodes at time `0`: `p_j(t) = markovEvolution (absorbedKeyNodesGen k lam mu) 0 t 0 j`. -/
noncomputable def keyNodesAbsorbedProb (k : ℕ) (lam mu : ℝ → ℝ) (t : ℝ) (j : Fin (k + 1)) :
    ℝ :=
  Matrix.markovEvolution (absorbedKeyNodesGen k lam mu) 0 t 0 j

/-- Definitional equality for `keyNodesAbsorbedProb`. -/
theorem keyNodesAbsorbedProb_def (k : ℕ) (lam mu : ℝ → ℝ) (t : ℝ) (j : Fin (k + 1)) :
    keyNodesAbsorbedProb k lam mu t j =
      Matrix.markovEvolution (absorbedKeyNodesGen k lam mu) 0 t 0 j := rfl

/-- Initial condition at `t = 0`, state `0`: `keyNodesAbsorbedProb k lam mu 0 0 = 1`. -/
@[simp, grind =]
theorem keyNodesAbsorbedProb_zero_zero (k : ℕ) (lam mu : ℝ → ℝ) :
    keyNodesAbsorbedProb k lam mu 0 0 = 1 := by
  simp [keyNodesAbsorbedProb_def]

/-- Initial condition at `t = 0`, state `j ≠ 0`: `keyNodesAbsorbedProb k lam mu 0 j = 0`. -/
@[simp, grind =]
theorem keyNodesAbsorbedProb_zero_of_ne (k : ℕ) (lam mu : ℝ → ℝ) {j : Fin (k + 1)} (hj : j ≠ 0) :
    keyNodesAbsorbedProb k lam mu 0 j = 0 := by
  simp [keyNodesAbsorbedProb_def, Matrix.one_apply_ne hj.symm]

/-- Total probability conservation for the absorbed key-node probabilities:
`∑ j, keyNodesAbsorbedProb k lam mu t j = 1` for all `t ≥ 0`. -/
theorem sum_keyNodesAbsorbedProb_eq_one {k : ℕ} {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j : Fin (k + 1), keyNodesAbsorbedProb k lam mu t j = 1 :=
  (Matrix.isStochasticMatrix_markovEvolution
    (isLocallyIntegrableGenerator_absorbedKeyNodesGen (k := k) hlam hmu hnonneg)
    le_rfl ht).row_sum 0

/-- Interval bounds `keyNodesAbsorbedProb k lam mu t j ∈ [0, 1]` for all `t ≥ 0`. -/
theorem keyNodesAbsorbedProb_mem_Icc {k : ℕ} {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a) {t : ℝ} (ht : 0 ≤ t)
    (j : Fin (k + 1)) :
    keyNodesAbsorbedProb k lam mu t j ∈ Icc 0 1 := by
  have hstoc := Matrix.isStochasticMatrix_markovEvolution
    (isLocallyIntegrableGenerator_absorbedKeyNodesGen (k := k) hlam hmu hnonneg) le_rfl ht
  refine ⟨hstoc.nonneg 0 j, ?_⟩
  calc keyNodesAbsorbedProb k lam mu t j
    _ ≤ ∑ i : Fin (k + 1), keyNodesAbsorbedProb k lam mu t i :=
        Finset.single_le_sum (fun i _ ↦ hstoc.nonneg 0 i) (Finset.mem_univ j)
    _ = 1 := hstoc.row_sum 0

/-- Strict pre-absorption survival probability for `k ≥ 1`:
`0 < 1 - keyNodesAbsorbedProb k lam mu t (Fin.last k)` for all `t ≥ 0`. -/
theorem one_sub_keyNodesAbsorbedProb_last_pos {k : ℕ} (hk : 1 ≤ k) {lam mu : ℝ → ℝ}
    {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a) {t : ℝ} (ht : 0 ≤ t) :
    0 < 1 - keyNodesAbsorbedProb k lam mu t (Fin.last k) := by
  have h0_pos : 0 < keyNodesAbsorbedProb k lam mu t 0 := lt_of_lt_of_le (Real.exp_pos _)
    (Matrix.markovEvolution_diag_ge_exp
      (isLocallyIntegrableGenerator_absorbedKeyNodesGen hlam hmu hnonneg) le_rfl ht 0)
  have h0_ne_last : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hsum : keyNodesAbsorbedProb k lam mu t 0 + keyNodesAbsorbedProb k lam mu t (Fin.last k) ≤
      ∑ j : Fin (k + 1), keyNodesAbsorbedProb k lam mu t j := by
    have hs := Finset.add_sum_erase (Finset.univ)
      (fun j ↦ keyNodesAbsorbedProb k lam mu t j) (Finset.mem_univ (0 : Fin (k + 1)))
    have hle := Finset.single_le_sum
      (fun j _ ↦ (keyNodesAbsorbedProb_mem_Icc hlam hmu hnonneg ht j).1)
      (Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ (Fin.last k)⟩)
    linarith
  rw [sum_keyNodesAbsorbedProb_eq_one hlam hmu hnonneg ht] at hsum; linarith

/-- Continuity of `t ↦ keyNodesAbsorbedProb k lam mu t j` on `[0, ∞)`. -/
theorem continuous_keyNodesAbsorbedProb {k : ℕ} {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a) (j : Fin (k + 1)) :
    ContinuousOn (fun t ↦ keyNodesAbsorbedProb k lam mu t j) (Ici 0) := fun t ht ↦ by
  have ht_nn : 0 ≤ t := mem_Ici.mp ht
  have hcont := Matrix.continuousOn_markovEvolution
    (isLocallyIntegrableGenerator_absorbedKeyNodesGen (k := k) hlam hmu hnonneg) le_rfl
    (show (0 : ℝ) ≤ t + 1 by linarith)
  have hnhds : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici 0] t := mem_nhdsWithin.mpr
    ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (by linarith),
      fun _ hx ↦ ⟨mem_Ici.mp hx.2, (mem_Iio.mp hx.1).le⟩⟩
  exact (((continuous_apply_apply (0 : Fin (k + 1)) j).comp_continuousOn hcont)
    t ⟨ht_nn, by linarith⟩).mono_of_mem_nhdsWithin hnhds

/-- Master forward Kolmogorov differential equation on `[0, ∞)` for the absorbed key-node
probabilities (`t ≥ 0`):
`d/dt p_j(t) = ∑ i : Fin k, p_i(t) * Q_{i, j}(t)` within `[0, ∞)`. -/
theorem hasDerivWithinAt_keyNodesAbsorbedProb_master {k : ℕ} {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a)
    {t : ℝ} (ht : 0 ≤ t) (j : Fin (k + 1)) :
    HasDerivWithinAt (fun s ↦ keyNodesAbsorbedProb k lam mu s j)
      (∑ i : Fin k, keyNodesAbsorbedProb k lam mu t i.castSucc *
        absorbedKeyNodesGen k lam mu t i.castSucc j) (Ici 0) t := by
  have hgen := isLocallyIntegrableGenerator_absorbedKeyNodesGen (k := k) hlam hmu hnonneg
  have ht1 : (0 : ℝ) ≤ t + 1 := by linarith
  let g : ℝ → ℝ := fun u ↦ (Matrix.markovEvolution (absorbedKeyNodesGen k lam mu) 0 u *
    absorbedKeyNodesGen k lam mu u) 0 j
  have hg_cont : ContinuousOn g (Icc 0 (t + 1)) :=
    (continuous_apply_apply (0 : Fin (k + 1)) j).comp_continuousOn
      ((Matrix.continuousOn_markovEvolution hgen le_rfl ht1).mul
        (continuous_absorbedKeyNodesGen (k := k) hlam hmu hnonneg).continuousOn)
  have hmem : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici 0] t := mem_nhdsWithin.mpr
    ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (by linarith),
      fun _ hx ↦ ⟨mem_Ici.mp hx.2, (mem_Iio.mp hx.1).le⟩⟩
  have hg_ev : (fun s ↦ keyNodesAbsorbedProb k lam mu s j) =ᶠ[𝓝[Ici 0] t]
      fun s ↦ (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) 0 j + ∫ u in (0 : ℝ)..s, g u := by
    filter_upwards [hmem] with s hs
    exact Matrix.markovEvolution_apply_eq_one_add_integral hgen le_rfl hs.1 0 j
  have hderiv_within : HasDerivWithinAt (fun s ↦ keyNodesAbsorbedProb k lam mu s j) (g t)
      (Ici 0) t := by
    have : Fact (t ∈ Icc 0 (t + 1)) := ⟨⟨ht, by linarith⟩⟩
    have hgt : IntervalIntegrable g volume 0 t := (hg_cont.intervalIntegrable_of_Icc ht1).mono_set
      (by rw [uIcc_of_le ht, uIcc_of_le ht1]; exact Icc_subset_Icc_right (by linarith))
    have hftc := ((intervalIntegral.integral_hasDerivWithinAt_right hgt
      (s := Icc 0 (t + 1)) (t := Icc 0 (t + 1))
      (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
      (hg_cont t ⟨ht, by linarith⟩)).const_add
        ((1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) 0 j)).mono_of_mem_nhdsWithin hmem
    exact hftc.congr_of_eventuallyEq hg_ev
      (Matrix.markovEvolution_apply_eq_one_add_integral hgen le_rfl ht 0 j)
  have hgt_eq : g t = ∑ i : Fin k, keyNodesAbsorbedProb k lam mu t i.castSucc *
      absorbedKeyNodesGen k lam mu t i.castSucc j := by
    dsimp only [g, Matrix.mul_apply, keyNodesAbsorbedProb_def]
    rw [Fin.sum_univ_castSucc]
    have hlast : absorbedKeyNodesGen k lam mu t (Fin.last k) j = 0 := by simp [absorbedKeyNodesGen]
    rw [hlast, mul_zero, add_zero]
  exact hgt_eq ▸ hderiv_within

/-- Master forward Kolmogorov differential equation in `HasDerivAt` form on `(0, ∞)`. -/
theorem hasDerivAt_keyNodesAbsorbedProb_master {k : ℕ} {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a)
    {t : ℝ} (ht : 0 < t) (j : Fin (k + 1)) :
    HasDerivAt (fun s ↦ keyNodesAbsorbedProb k lam mu s j)
      (∑ i : Fin k, keyNodesAbsorbedProb k lam mu t i.castSucc *
        absorbedKeyNodesGen k lam mu t i.castSucc j) t :=
  (hasDerivWithinAt_keyNodesAbsorbedProb_master hlam hmu hnonneg ht.le j).hasDerivAt
    (Ici_mem_nhds ht)

private lemma sum_fin_absorbed_col {k : ℕ} (lam mu : ℝ → ℝ) (t : ℝ) (f : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) :
    (∑ i : Fin k, f i.castSucc * absorbedKeyNodesGen k lam mu t i.castSucc j) =
      (if _h : 0 < j.1 then f ⟨j.1 - 1, by omega⟩ *
          ((k - (j.1 - 1) : ℕ) : ℝ) * lam (activationFraction lam mu (max t 0)) else 0) +
      (if _h : j.1 + 1 < k then f ⟨j.1 + 1, by omega⟩ *
          ((j.1 + 1 : ℕ) : ℝ) * mu (activationFraction lam mu (max t 0)) else 0) -
      (if _h : j.1 < k then f j * (((k - j.1 : ℕ) : ℝ) * lam (activationFraction lam mu (max t 0)) +
          (j.1 : ℝ) * mu (activationFraction lam mu (max t 0))) else 0) := by
  classical
  have hterm (i : Fin k) :
      f i.castSucc * absorbedKeyNodesGen k lam mu t i.castSucc j =
        (if i.1 + 1 = j.1 then f i.castSucc * ((k - i.1 : ℕ) : ℝ) *
            lam (activationFraction lam mu (max t 0)) else 0) +
        (if 1 ≤ i.1 ∧ j.1 + 1 = i.1 then f i.castSucc * (i.1 : ℝ) *
            mu (activationFraction lam mu (max t 0)) else 0) -
        (if i.castSucc = j then f i.castSucc * (((k - i.1 : ℕ) : ℝ) *
            lam (activationFraction lam mu (max t 0)) +
            (i.1 : ℝ) * mu (activationFraction lam mu (max t 0))) else 0) := by
    have hik : i.castSucc.1 ≠ k := Nat.ne_of_lt i.2
    by_cases hup : i.1 + 1 = j.1
    · have h1 : ¬ (1 ≤ i.1 ∧ j.1 + 1 = i.1) := by omega
      have h2 : i.castSucc ≠ j := by
        intro hc; have := congrArg Fin.val hc; rw [Fin.val_castSucc] at this; omega
      rw [absorbedKeyNodesGen_up lam mu t hik hup]
      simp only [hup, ite_true, h1, h2, ite_false, add_zero, sub_zero]; rw [Fin.val_castSucc]; ring
    · by_cases hdn : 1 ≤ i.1 ∧ j.1 + 1 = i.1
      · have h2 : i.castSucc ≠ j := by
          intro hc; have := congrArg Fin.val hc; rw [Fin.val_castSucc] at this; omega
        rw [absorbedKeyNodesGen_dn lam mu t hik hdn.1 hdn.2]
        simp only [hup, ite_false, hdn, and_self, ite_true, h2, zero_add, sub_zero]
        rw [Fin.val_castSucc]; ring
      · by_cases heq : i.castSucc = j
        · rw [heq, absorbedKeyNodesGen_diag lam mu t (heq ▸ hik)]
          simp only [hup, ite_false, hdn, ite_true]
          have hval : j.1 = i.1 := by rw [← heq]; rfl
          rw [hval]; ring
        · rw [absorbedKeyNodesGen_of_ne lam mu t hup hdn heq]
          simp only [hup, ite_false, hdn, heq, mul_zero, add_zero, sub_zero]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · by_cases hj : 0 < j.1
      · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j.1 - 1, by have := j.2; omega⟩]
        · simp only [show (⟨j.1 - 1, by have := j.2; omega⟩ : Fin k).1 + 1 = j.1 by dsimp; omega,
            ite_true]; rfl
        · intro i _ hi
          have hne : ¬ (i.1 + 1 = j.1) := by intro hc; apply hi; ext; dsimp; omega
          simp only [hne, ite_false]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hj]
        exact Finset.sum_eq_zero fun i _ ↦ by simp only [show ¬(i.1 + 1 = j.1) by omega, ite_false]
    · by_cases hj : j.1 + 1 < k
      · rw [dite_eq_left hj]
        let iP : Fin k := ⟨j.1 + 1, hj⟩
        rw [Finset.sum_eq_single iP]
        · have h1 : 1 ≤ iP.1 ∧ j.1 + 1 = iP.1 := ⟨by dsimp [iP]; omega, rfl⟩
          simp only [h1, and_self, ite_true]; rfl
        · intro i _ hi
          have hne : ¬ (1 ≤ i.1 ∧ j.1 + 1 = i.1) := by
            rintro ⟨_, hc⟩; apply hi; ext; dsimp [iP]; omega
          simp only [hne, ite_false]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [dite_eq_right hj]
        exact Finset.sum_eq_zero fun i _ ↦ by
          simp only [show ¬(1 ≤ i.1 ∧ j.1 + 1 = i.1) by rintro ⟨_, hc⟩; have := i.2; omega,
            ite_false]
  · by_cases hj : j.1 < k
    · rw [dite_eq_left hj]
      let i0 : Fin k := ⟨j.1, hj⟩
      rw [Finset.sum_eq_single i0]
      · have h0 : i0.castSucc = j := by ext; rfl
        simp only [h0, ite_true, i0]
      · intro i _ hi
        have hne : i.castSucc ≠ j := by
          intro hc; apply hi; ext; simpa [i0] using congrArg Fin.val hc
        simp only [hne, ite_false]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hj]
      exact Finset.sum_eq_zero fun i _ ↦ by
        simp only [show i.castSucc ≠ j by
          intro hc; have := congrArg Fin.val hc; rw [Fin.val_castSucc] at this; omega, ite_false]

/-- Repaired boundary equation at `j = 0` valid for **all** `k ≥ 1`:
`dp₀/dt = (if 1 < k then p₁(t) μ(â(t)) else 0) - p₀(t) k λ(â(t))` on `[0, ∞)`. -/
theorem hasDerivWithinAt_keyNodesAbsorbedProb_zero {k : ℕ} (hk : 1 ≤ k) {lam mu : ℝ → ℝ}
    {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ keyNodesAbsorbedProb k lam mu s 0)
      ((if _h : 1 < k then keyNodesAbsorbedProb k lam mu t ⟨1, by omega⟩ *
          mu (activationFraction lam mu t) else 0) -
        keyNodesAbsorbedProb k lam mu t 0 * (k : ℝ) * lam (activationFraction lam mu t))
      (Ici 0) t := by
  have hm := hasDerivWithinAt_keyNodesAbsorbedProb_master (k := k) hlam hmu hnonneg ht 0
  rw [sum_fin_absorbed_col, max_eq_left ht] at hm
  refine hm.congr_deriv ?_
  rw [dite_eq_right (by simp : ¬ ((0 : Fin (k + 1)).1 > 0)), zero_add,
    dite_eq_left (by simp; omega : (0 : Fin (k + 1)).1 < k)]
  simp only [Fin.val_zero, zero_add, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero]
  by_cases hk1 : 1 < k
  · rw [dite_eq_left hk1, dite_eq_left hk1]; simp only [Nat.cast_one, mul_one]; ring
  · rw [dite_eq_right hk1, dite_eq_right hk1]; ring

/-- Boundary differential equation at `j = 0` for `k ≥ 2`:
`dp₀/dt = p₁(t) μ(â(t)) - p₀(t) k λ(â(t))` on `[0, ∞)`. -/
theorem hasDerivWithinAt_keyNodesAbsorbedProb_zero_of_two_le {k : ℕ} (hk : 2 ≤ k)
    {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ keyNodesAbsorbedProb k lam mu s 0)
      (keyNodesAbsorbedProb k lam mu t ⟨1, by omega⟩ * mu (activationFraction lam mu t) -
        keyNodesAbsorbedProb k lam mu t 0 * (k : ℝ) * lam (activationFraction lam mu t))
      (Ici 0) t := by
  have hk1 : 1 ≤ k := by omega
  have hk1_lt : 1 < k := by omega
  simpa only [dite_eq_left hk1_lt] using
    hasDerivWithinAt_keyNodesAbsorbedProb_zero hk1 hlam hmu hnonneg ht

/-- Interior differential equation for absorbed key-node probabilities (`1 ≤ j ≤ k - 2`,
`t ≥ 0`). -/
theorem hasDerivWithinAt_keyNodesAbsorbedProb_interior {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j + 2 ≤ k)
    {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ keyNodesAbsorbedProb k lam mu s ⟨j, by omega⟩)
      (keyNodesAbsorbedProb k lam mu t ⟨j - 1, by omega⟩ * ((k - j + 1 : ℕ) : ℝ) *
          lam (activationFraction lam mu t) +
        keyNodesAbsorbedProb k lam mu t ⟨j + 1, by omega⟩ * ((j + 1 : ℕ) : ℝ) *
          mu (activationFraction lam mu t) -
        keyNodesAbsorbedProb k lam mu t ⟨j, by omega⟩ *
          (((k - j : ℕ) : ℝ) * lam (activationFraction lam mu t) +
            (j : ℝ) * mu (activationFraction lam mu t)))
      (Ici 0) t := by
  have hm := hasDerivWithinAt_keyNodesAbsorbedProb_master (k := k) hlam hmu hnonneg ht
    ⟨j, by omega⟩
  rw [sum_fin_absorbed_col, max_eq_left ht] at hm
  refine hm.congr_deriv ?_
  have hj_pos : 0 < (⟨j, by omega⟩ : Fin (k + 1)).1 := hj1
  have hj1_lt : (⟨j, by omega⟩ : Fin (k + 1)).1 + 1 < k := by dsimp; omega
  have hj_lt : (⟨j, by omega⟩ : Fin (k + 1)).1 < k := by dsimp; omega
  rw [dite_eq_left hj_pos, dite_eq_left hj1_lt, dite_eq_left hj_lt]
  simp only [show k - (j - 1) = k - j + 1 by omega]

/-- Pre-absorbing differential equation at `j = k - 1` for `k > 1` (`t ≥ 0`). -/
theorem hasDerivWithinAt_keyNodesAbsorbedProb_pred_last {k : ℕ} (hk : 1 < k) {lam mu : ℝ → ℝ}
    {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ keyNodesAbsorbedProb k lam mu s ⟨k - 1, by omega⟩)
      (keyNodesAbsorbedProb k lam mu t ⟨k - 2, by omega⟩ * 2 * lam (activationFraction lam mu t) -
        keyNodesAbsorbedProb k lam mu t ⟨k - 1, by omega⟩ *
          (lam (activationFraction lam mu t) +
            ((k - 1 : ℕ) : ℝ) * mu (activationFraction lam mu t)))
      (Ici 0) t := by
  have hm := hasDerivWithinAt_keyNodesAbsorbedProb_master (k := k) hlam hmu hnonneg ht
    ⟨k - 1, by omega⟩
  rw [sum_fin_absorbed_col, max_eq_left ht] at hm
  refine hm.congr_deriv ?_
  rw [dite_eq_left (by dsimp; omega : 0 < (⟨k - 1, by omega⟩ : Fin (k + 1)).1),
    dite_eq_right (by dsimp; omega : ¬ ((⟨k - 1, by omega⟩ : Fin (k + 1)).1 + 1 < k)),
    dite_eq_left (by dsimp; omega : (⟨k - 1, by omega⟩ : Fin (k + 1)).1 < k), add_zero]
  simp only [show k - 1 - 1 = k - 2 from rfl, show k - (k - 2) = 2 by omega,
    show k - (k - 1) = 1 by omega, Nat.cast_ofNat, Nat.cast_one, one_mul]

/-- Absorbing-state differential equation at `j = k` for all `k ≥ 1` (`t ≥ 0`):
`dp_k/dt = p_{k-1}(t) λ(â(t))`. -/
theorem hasDerivWithinAt_keyNodesAbsorbedProb_last {k : ℕ} (hk : 1 ≤ k) {lam mu : ℝ → ℝ}
    {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ keyNodesAbsorbedProb k lam mu s (Fin.last k))
      (keyNodesAbsorbedProb k lam mu t ⟨k - 1, by omega⟩ * lam (activationFraction lam mu t))
      (Ici 0) t := by
  have hm := hasDerivWithinAt_keyNodesAbsorbedProb_master (k := k) hlam hmu hnonneg ht
    (Fin.last k)
  rw [sum_fin_absorbed_col, max_eq_left ht] at hm
  refine hm.congr_deriv ?_
  rw [dite_eq_left (by simp; omega : 0 < (Fin.last k).1),
    dite_eq_right (by simp : ¬ ((Fin.last k).1 + 1 < k)),
    dite_eq_right (by simp : ¬ ((Fin.last k).1 < k)), add_zero, sub_zero]
  simp only [show (Fin.last k).1 - 1 = k - 1 from rfl, show k - (k - 1) = 1 by omega,
    Nat.cast_one, mul_one]

/-- Uniqueness on `[0, T]` for continuous solutions to the linear absorbed key-nodes ODE system.
-/
theorem eqOn_keyNodesAbsorbedProb_of_hasDerivAt {k : ℕ} {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a)
    {p : ℝ → Fin (k + 1) → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hp_cont : ∀ j, ContinuousOn (fun t ↦ p t j) (Icc 0 T))
    (hp0_zero : p 0 0 = 1) (hp0_ne : ∀ j, j ≠ 0 → p 0 j = 0)
    (hp_deriv : ∀ t ∈ Ioo 0 T, ∀ j : Fin (k + 1),
      HasDerivAt (fun s ↦ p s j) (∑ i : Fin k, p t i.castSucc *
        absorbedKeyNodesGen k lam mu t i.castSucc j) t) :
    ∀ t ∈ Icc 0 T, ∀ j : Fin (k + 1), p t j = keyNodesAbsorbedProb k lam mu t j := by
  have hgen := isLocallyIntegrableGenerator_absorbedKeyNodesGen (k := k) hlam hmu hnonneg
  let η₀ : EuclideanSpace ℝ (Fin (k + 1)) := WithLp.toLp 2 fun j ↦ if j = 0 then (1 : ℝ) else 0
  let η : ℝ → EuclideanSpace ℝ (Fin (k + 1)) := fun t ↦ WithLp.toLp 2 (p t)
  have hη0 : η 0 = η₀ := by
    ext j; dsimp only [η, η₀, PiLp.toLp_apply]
    split_ifs with hj
    · subst hj; exact hp0_zero
    · exact hp0_ne j hj
  have hη_cont : ContinuousOn η (Icc 0 T) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr hp_cont)
  have hcont_Q := continuous_absorbedKeyNodesGen (k := k) hlam hmu hnonneg
  let F : ℝ → EuclideanSpace ℝ (Fin (k + 1)) := fun t ↦
    WithLp.toLp 2 fun j ↦ ∑ i : Fin (k + 1), η t i * absorbedKeyNodesGen k lam mu t i j
  have hF_cont : ContinuousOn F (Icc 0 T) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun j ↦
      continuousOn_finsetSum _ fun i _ ↦ (hp_cont i).mul
        ((continuous_apply_apply i j).comp hcont_Q).continuousOn)
  have hη_deriv_ioo : ∀ t ∈ Ioo 0 T, HasDerivAt η (F t) t := fun t ht ↦ by
    have hpi : HasDerivAt (fun s j ↦ p s j)
        (fun j ↦ ∑ i : Fin (k + 1), η t i * absorbedKeyNodesGen k lam mu t i j) t := by
      refine hasDerivAt_pi.mpr fun j ↦ (hp_deriv t ht j).congr_deriv ?_
      rw [Fin.sum_univ_castSucc]
      simp only [show absorbedKeyNodesGen k lam mu t (Fin.last k) j = 0 by
        simp [absorbedKeyNodesGen], mul_zero, add_zero]; rfl
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (k + 1) ↦ ℝ)).symm.hasFDerivAt
      |>.comp_hasDerivAt t hpi
  have hη_int_eq : ∀ t ∈ Icc 0 T, η t = η₀ + ∫ u in (0 : ℝ)..t, F u := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hη0]
    · have hcont_sub := hη_cont.mono (Icc_subset_Icc_right ht.2)
      have h0_nhds : Icc 0 t ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin.mpr ⟨Iio t, isOpen_Iio,
        mem_Iio.mpr ht_pos, fun _ hx ↦ ⟨(mem_Ioi.mp hx.2).le, (mem_Iio.mp hx.1).le⟩⟩
      have ht_nhds : Icc 0 t ∈ 𝓝[<] t := mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi,
        mem_Ioi.mpr ht_pos, fun _ hx ↦ ⟨(mem_Ioi.mp hx.1).le, (mem_Iio.mp hx.2).le⟩⟩
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht_pos
        (fun u hu ↦ hη_deriv_ioo u ⟨hu.1, hu.2.trans_le ht.2⟩)
        (hF_cont.mono (Icc_subset_Icc_right ht.2) |>.intervalIntegrable_of_Icc ht.1)
        ((hcont_sub 0 ⟨le_rfl, ht.1⟩).mono_of_mem_nhdsWithin h0_nhds)
        ((hcont_sub t ⟨ht.1, le_rfl⟩).mono_of_mem_nhdsWithin ht_nhds)
      rw [hη0] at hftc; exact (sub_eq_iff_eq_add.mp hftc.symm).trans (add_comm _ _)
  have hη_ac : AbsolutelyContinuousOnInterval η 0 T :=
    (((LipschitzWith.const η₀).lipschitzOnWith.absolutelyContinuousOnInterval).add
      ((hF_cont.intervalIntegrable_of_Icc hT).absolutelyContinuousOnInterval_intervalIntegral'
        left_mem_uIcc)).congr fun t ht ↦ (hη_int_eq t (uIcc_of_le hT ▸ ht)).symm
  have hη_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt η (WithLp.toLp 2 (fun i ↦ ∑ j, η t j * absorbedKeyNodesGen k lam mu t j i))
        t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [show ∀ᵐ t : ℝ, t ≠ 0 by simp [ae_iff, measure_singleton],
      show ∀ᵐ t : ℝ, t ≠ T by simp [ae_iff, measure_singleton]] with t ht0 htT ht
    exact hη_deriv_ioo t ⟨ht.1.lt_of_ne' ht0, ht.2.lt_of_ne htT⟩
  have heq := Matrix.eqOn_markovFlow_of_ac hgen hT hη_ac hη0 hη_ae
  intro t ht j
  have ht_eq := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 1)) ↦ v j) (heq ht)
  change p t j = ∑ i : Fin (k + 1), η₀ i *
      Matrix.markovEvolution (absorbedKeyNodesGen k lam mu) 0 t i j at ht_eq
  rw [Finset.sum_eq_single (0 : Fin (k + 1))] at ht_eq
  · simpa [η₀, keyNodesAbsorbedProb_def] using ht_eq
  · intro i _ hi; simp [η₀, hi]
  · intro h; exact absurd (Finset.mem_univ _) h

end KeyNodesAbsorbedODE

end Papers.arxiv_2505_21350
