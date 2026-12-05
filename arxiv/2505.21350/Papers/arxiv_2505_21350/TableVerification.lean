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

public import Papers.arxiv_2505_21350.RateFamilies
public import Papers.arxiv_2505_21350.StochasticKeyNodes

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# General `k = 1` Absorption Formula, Numerical Table Verification, and Network Witness

Analytical verification of the `k = 1` survival integral, Table 1–3 optimal key-node selections
from Section 4 of Heidergott, den Hollander, Lindner, and Parvaneh (`arXiv:2505.21350`), and a
concrete intended-domain non-vacuity witness on a 5-node star signal network:
1. **General `k = 1` exact survival and expected hitting time**:
   `keyNodesAbsorbedProb_one_zero` ($p_0(t) = \exp(-\int_0^t \lambda(\hat{a}(s))\,\mathrm{d}s)$),
   `integral_one_sub_keyNodesAbsorbedProb_one`, and
   `integral_one_sub_keyNodesAbsorbedProb_constExp_one`
   ($\mathbb{E}[\tau_1] = 1$ for $\lambda(a) = 1, \mu(a) = \mathrm{e}^a$, versus `0.62` in Table 1).
2. **Exact optimal key-node selection for constant rates `(0.45, 0.65)` at `γ = 0.4`**:
   `optimalKeyNodes_const_two_fifths_eq_one` proving $k_c(0.4) = 1$ (since
   $|\frac{\log 45}{1.1} - \frac{20}{9}| < |\frac{\log 45}{1.1} - \frac{400}{81}|$, whereas Table 1
   boldfaces $k = 2$).
3. **Tabulated optimal key-node checks**: `optimalKeyNodes_table_aging` and
`optimalKeyNodes_table_merged_cols`.
4. **Intended-domain non-vacuity witness**: `starGraph5` ($n = 5$ hub-and-spoke graph with $k = 2$
   key nodes) and `signalNetwork_nonvacuity_witness` jointly verifying nonempty neighborhoods,
   Markov generator property, Kemeny--Snell strong lumpability onto `keyNodesGenerator`, finite
   expected hitting time $400/81$, and the hazard-rate limit.

## Main declarations

* `Papers.arxiv_2505_21350.keyNodesAbsorbedProb_one_zero`,
  `Papers.arxiv_2505_21350.integral_one_sub_keyNodesAbsorbedProb_one`,
  `Papers.arxiv_2505_21350.integral_one_sub_keyNodesAbsorbedProb_constExp_one`,
  `Papers.arxiv_2505_21350.optimalKeyNodes_const_two_fifths_eq_one`.
* `Papers.arxiv_2505_21350.optimalKeyNodes_table_aging`,
  `Papers.arxiv_2505_21350.optimalKeyNodes_table_merged_cols`.
* `Papers.arxiv_2505_21350.starGraph5`,
  `Papers.arxiv_2505_21350.signalNetwork_nonvacuity_witness`.

## Source correspondence

`Signal_network.tex` (`arXiv:2505.21350`):
* Section 3.2 (`\label{th:tauk}`, `k = 1` exact solution): `keyNodesAbsorbedProb_one_zero`,
  `integral_one_sub_keyNodesAbsorbedProb_one`.
* Section 4.1: `integral_one_sub_keyNodesAbsorbedProb_constExp_one`,
  `optimalKeyNodes_const_two_fifths_eq_one`, `optimalKeyNodes_table_merged_cols`.
* Section 4.2: `optimalKeyNodes_table_aging`.
* Sections 2.1--3.3 joint witness: `starGraph5`, `signalNetwork_nonvacuity_witness`.

## Formalization Notes

* Table 1 prints `0.62` for $k = 1$ under $\lambda(a) = 1$,
  $\mu(a) = \mathrm{e}^a$, whereas the exact absorbed expectation is
  $\int_0^\infty \mathrm{e}^{-t}\,\mathrm{d}t = 1$
  (`integral_one_sub_keyNodesAbsorbedProb_constExp_one`).
* Table 1 (`\label{tab:merged}`, column 1) boldfaces $k_c(0.4) = 2$ for $(\lambda, \mu) =
  (0.45, 0.65)$, whereas using the exact absorbed $k = 1$ expectation $20/9$ gives
  $|\hat{\tau}^{0.4} - 20/9| < |\hat{\tau}^{0.4} - 400/81|$ and hence $k_c(0.4) = 1$
  (`optimalKeyNodes_const_two_fifths_eq_one`).
-/

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2505_21350

section ExactOneKeyNode

/-- Exact survival formula at `k = 1`: for any Lipschitz nonnegative rate pair `(lam, mu)` on
`[0, 1]` and `t ≥ 0`, `p₀(t) = exp(-∫_0^t λ(â(s)) ds)`. -/
theorem keyNodesAbsorbedProb_one_zero {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a) {t : ℝ} (ht : 0 ≤ t) :
    keyNodesAbsorbedProb 1 lam mu t 0 =
      Real.exp (-∫ s in (0 : ℝ)..t, lam (activationFraction lam mu s)) := by
  let g : ℝ → ℝ := fun s ↦ lam (activationFraction lam mu (max s 0))
  have hg_cont : Continuous g :=
    hlam.continuousOn.comp_continuous
      ((continuousOn_activationFraction hlam hmu hnonneg).comp_continuous
        (continuous_id.max continuous_const) fun s ↦ le_max_right s 0)
      fun s ↦ activationFraction_mem_Icc hlam hmu hnonneg (le_max_right s 0)
  let p : ℝ → Fin 2 → ℝ := fun r j ↦ match j with
    | 0 => Real.exp (-∫ s in (0 : ℝ)..r, g s)
    | 1 => 1 - Real.exp (-∫ s in (0 : ℝ)..r, g s)
  have hp_eq : ∀ r ∈ Icc 0 t, ∀ j : Fin 2, p r j = keyNodesAbsorbedProb 1 lam mu r j := by
    refine eqOn_keyNodesAbsorbedProb_of_hasDerivAt hlam hmu hnonneg ht ?_
      (by simp [p]) (fun j hj ↦ by fin_cases j <;> simp [p] at hj ⊢) ?_
    · intro j
      have hint_cont : Continuous fun r : ℝ ↦ ∫ s in (0 : ℝ)..r, g s :=
        intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0
      fin_cases j
      · exact (Real.continuous_exp.comp hint_cont.neg).continuousOn
      · exact (continuous_const.sub (Real.continuous_exp.comp hint_cont.neg)).continuousOn
    · intro r hr j
      have hint_deriv : HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, g s) (g r) r :=
        intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 r)
          (hg_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hg_cont.continuousAt
      have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-∫ s in (0 : ℝ)..u, g s))
          (-g r * Real.exp (-∫ s in (0 : ℝ)..r, g s)) r := by
        simpa [mul_comm] using hint_deriv.neg.exp
      fin_cases j
      · refine hexp.congr_deriv ?_
        rw [Fin.sum_univ_one]; simp [p, absorbedKeyNodesGen_def, g]; ring
      · refine ((hasDerivAt_const r (1 : ℝ)).sub hexp).congr_deriv ?_
        rw [Fin.sum_univ_one]; simp [p, absorbedKeyNodesGen_def, g]; ring
  have h0 := hp_eq t ⟨ht, le_rfl⟩ 0
  have hcongr : ∫ s in (0 : ℝ)..t, g s = ∫ s in (0 : ℝ)..t, lam (activationFraction lam mu s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht] at hs
    simp [g, max_eq_left hs.1]
  simpa [p, hcongr] using h0.symm

/-- Exact expected hitting time integral at `k = 1`:
`∫_0^∞ (1 - p₁(t)) dt = ∫_0^∞ exp(-∫_0^t λ(â(s)) ds) dt`. -/
theorem integral_one_sub_keyNodesAbsorbedProb_one {lam mu : ℝ → ℝ} {L_lam L_mu : ℝ≥0}
    (hlam : LipschitzOnWith L_lam lam (Icc 0 1)) (hmu : LipschitzOnWith L_mu mu (Icc 0 1))
    (hnonneg : ∀ a ∈ Icc 0 1, 0 ≤ lam a ∧ 0 ≤ mu a) :
    ∫ t in Ioi (0 : ℝ), (1 - keyNodesAbsorbedProb 1 lam mu t (Fin.last 1)) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-∫ s in (0 : ℝ)..t, lam (activationFraction lam mu s)) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have htot := sum_keyNodesAbsorbedProb_eq_one (k := 1) hlam hmu hnonneg ht.le
  rw [Fin.sum_univ_two] at htot
  have hlast : (1 : Fin 2) = Fin.last 1 := rfl
  rw [hlast] at htot
  have h0 := keyNodesAbsorbedProb_one_zero hlam hmu hnonneg ht.le
  linarith

/-- Exact `k = 1` expected hitting time for constant-exponential rates
`λ(a) = 1, μ(a) = exp(a)`: `∫_0^∞ (1 - p₁(t)) dt = 1` (versus `0.62` printed in Table 1). -/
theorem integral_one_sub_keyNodesAbsorbedProb_constExp_one :
    ∫ t in Ioi (0 : ℝ),
      (1 - keyNodesAbsorbedProb 1 constExpLam constExpMu t (Fin.last 1)) = 1 := by
  have hnonneg : ∀ a ∈ Icc (0 : ℝ) 1, 0 ≤ constExpLam a ∧ 0 ≤ constExpMu a := fun a ha ↦
    ⟨(constExpLam_constExpMu_props.2.2.2.2.1 a ha).1.le,
     (constExpLam_constExpMu_props.2.2.2.2.1 a ha).2.le⟩
  rw [integral_one_sub_keyNodesAbsorbedProb_one constExpLam_constExpMu_props.1
    constExpLam_constExpMu_props.2.1 hnonneg]
  have hcongr : EqOn
      (fun t : ℝ ↦ Real.exp (-∫ s in (0 : ℝ)..t, constExpLam (activationFraction constExpLam
        constExpMu s)))
      (fun t : ℝ ↦ Real.exp (-t)) (Ioi 0) := fun t _ ↦ by
    simp [constExpLam_apply]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_exp_neg_Ioi_zero]

end ExactOneKeyNode

section OptimalKeyNodeChecks

/-- Under constant rates `(0.45, 0.65)` and `γ = 0.4`, the exact optimal key-node count over any
network of size `n ≥ 2` with monotone expected key-node hitting times matching `E[τ₁] = 20/9` and
`E[τ₂] = 400/81` is `1` (rather than `2` as boldfaced in Table 1). -/
theorem optimalKeyNodes_const_two_fifths_eq_one {n : ℕ} (hn : 2 ≤ n)
    {expectedKey : ℕ → ℝ} (hmono : MonotoneOn expectedKey (Icc 1 n))
    (hk1 : expectedKey 1 = 20 / 9) (hk2 : expectedKey 2 = 400 / 81) :
    optimalKeyNodes n (meanFieldTriggerTime constLam constMu (2 / 5)).toReal expectedKey = 1 := by
  have htau : (meanFieldTriggerTime constLam constMu (2 / 5)).toReal =
      Real.log 45 / (11 / 10) := by
    rw [meanFieldTriggerTime_const_two_fifths, ENNReal.toReal_ofReal (by positivity)]
  have hlog_gt : (22 / 9 : ℝ) < Real.log 45 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have hexp_lt : Real.exp (22 / 9 : ℝ) ≤ Real.exp (5 / 2 : ℝ) :=
      Real.exp_le_exp.mpr (by norm_num)
    have hsq : (Real.exp (5 / 2 : ℝ)) ^ 2 < (45 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (5 / 2 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num,
        Real.exp_nat_mul]
      calc (Real.exp 1) ^ 5 < (2.7182818286 : ℝ) ^ 5 :=
            pow_lt_pow_left₀ (n := 5) Real.exp_one_lt_d9 (Real.exp_pos 1).le (by decide)
        _ < (45 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.exp_pos (5 / 2 : ℝ)]
  have hlog_lt : Real.log 45 < (319 / 81 : ℝ) := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have hpow : (45 : ℝ) ^ 10 < (Real.exp (319 / 81 : ℝ)) ^ 10 := by
      rw [← Real.exp_nat_mul]
      have h39_lt : (39 : ℝ) ≤ (10 : ℕ) * (319 / 81 : ℝ) := by norm_num
      have hexp39 : (45 : ℝ) ^ 10 < Real.exp 39 := by
        rw [show (39 : ℝ) = ((39 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        calc (45 : ℝ) ^ 10 < (2.7182818283 : ℝ) ^ 39 := by norm_num
          _ < (Real.exp 1) ^ 39 :=
              pow_lt_pow_left₀ (n := 39) Real.exp_one_gt_d9 (by norm_num) (by decide)
      exact hexp39.trans_le (Real.exp_le_exp.mpr h39_lt)
    by_contra hle; push Not at hle
    have hpow5 : (Real.exp (319 / 81 : ℝ)) ^ 5 ≤ (45 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Real.exp_pos _).le hle 5
    have hpow10 : ((Real.exp (319 / 81 : ℝ)) ^ 5) ^ 2 ≤ ((45 : ℝ) ^ 5) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg (Real.exp_pos _).le 5) hpow5 2
    have h45_10 : (45 : ℝ) ^ 10 = ((45 : ℝ) ^ 5) ^ 2 := by ring
    have hexp_10 : (Real.exp (319 / 81 : ℝ)) ^ 10 = ((Real.exp (319 / 81 : ℝ)) ^ 5) ^ 2 := by ring
    linarith
  have htau_gt : (20 / 9 : ℝ) < (meanFieldTriggerTime constLam constMu (2 / 5)).toReal := by
    rw [htau]; linarith
  have htau_lt : (meanFieldTriggerTime constLam constMu (2 / 5)).toReal < (400 / 81 : ℝ) := by
    rw [htau]; linarith
  have hkm : critKeyNodesLower n (meanFieldTriggerTime constLam constMu (2 / 5)).toReal
      expectedKey = 1 := by
    apply le_antisymm
    · rw [critKeyNodesLower_def]
      refine sup_le (Finset.sup_le fun k hk ↦ ?_) le_rfl
      obtain ⟨hk_icc, hk_le⟩ := Finset.mem_filter.mp hk
      rw [Finset.mem_Icc] at hk_icc
      by_contra hgt
      dsimp [id] at hgt
      have hk2_ge : (2 : ℕ) ≤ k := by omega
      have h2le := hmono ⟨by norm_num, hn⟩ ⟨hk_icc.1, hk_icc.2⟩ hk2_ge
      linarith
    · rw [critKeyNodesLower_def]; exact le_sup_right
  have hkp : critKeyNodesUpper n (meanFieldTriggerTime constLam constMu (2 / 5)).toReal
      expectedKey = 2 := by
    rw [critKeyNodesUpper_def]
    have h2mem : 2 ∈ (Finset.Icc 1 n).filter
        (fun k ↦ (meanFieldTriggerTime constLam constMu (2 / 5)).toReal ≤ expectedKey k) := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hn⟩, by linarith⟩
    have hne : ((Finset.Icc 1 n).filter
        (fun k ↦
          (meanFieldTriggerTime constLam constMu (2 / 5)).toReal ≤ expectedKey k)).Nonempty :=
      ⟨2, h2mem⟩
    rw [dite_eq_left hne]
    refine le_antisymm (Finset.min'_le _ 2 h2mem) (Finset.le_min' _ _ _ fun k hk ↦ ?_)
    obtain ⟨hk_icc, hk_ge⟩ := Finset.mem_filter.mp hk
    rw [Finset.mem_Icc] at hk_icc
    by_contra hlt
    have hk_eq1 : k = 1 := by omega
    subst hk_eq1; linarith
  rw [optimalKeyNodes_def]; dsimp only
  rw [hkm, hkp, hk1, hk2, htau,
    abs_of_nonneg (by linarith [htau_gt, htau]),
    abs_of_nonpos (by linarith [htau_lt, htau]),
    ite_eq_left (by linarith)]

/-- Discrete verification of the aging-network optimal key-node counts from Tables 2--3:
$k_c(0.2) = 1$, $k_c(0.3) = 1$, $k_c(0.4) = 2$, $k_c(0.5) = 3$, and $k_c(0.6) = 4$. -/
theorem optimalKeyNodes_table_aging :
    let eKey : ℕ → ℝ := fun k ↦ match k with
      | 1 => 86.94 | 2 => 95.49 | 3 => 97.14 | 4 => 97.62
      | 5 => 97.80 | 6 => 97.89 | _ => 97.93
    optimalKeyNodes 7 81.79 eKey = 1 ∧
    optimalKeyNodes 7 91.19 eKey = 1 ∧
    optimalKeyNodes 7 95.05 eKey = 2 ∧
    optimalKeyNodes 7 96.69 eKey = 3 ∧
    optimalKeyNodes 7 97.40 eKey = 4 := by
  intro eKey
  have hIcc7 : Finset.Icc 1 7 = {1, 2, 3, 4, 5, 6, 7} := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [optimalKeyNodes_def, critKeyNodesLower_def, critKeyNodesUpper_def, eKey, hIcc7,
      Finset.filter_insert, Finset.filter_singleton]
     norm_num)

/-- Discrete verification of Table 1 columns 2--5 optimal key-node selections at $\gamma = 0.4$:
exponential-constant ($k_c = 2$), constant-exponential ($k_c = 2$), power-constant ($k_c = 1$),
and logarithmic ($k_c = 2$). -/
theorem optimalKeyNodes_table_merged_cols :
    let eExpConst : ℕ → ℝ := fun k ↦ match k with
      | 1 => 0.79 | 2 => 3.14 | 3 => 6.19 | 4 => 11.94 | 5 => 23.45 | _ => 47.34
    let eConstExp : ℕ → ℝ := fun k ↦ match k with
      | 1 => 0.62 | 2 => 2.22 | 3 => 4.27 | 4 => 8.12 | 5 => 15.84 | _ => 31.88
    let ePowerConst : ℕ → ℝ := fun k ↦ match k with
      | 1 => 0.78 | 2 => 2.95 | 3 => 5.66 | 4 => 10.61 | 5 => 20.19 | _ => 39.49
    let eLog : ℕ → ℝ := fun k ↦ match k with
      | 1 => 0.72 | 2 => 2.69 | 3 => 5.22 | 4 => 9.97 | 5 => 19.49 | _ => 39.30
    optimalKeyNodes 6 2.79 eExpConst = 2 ∧
    optimalKeyNodes 6 2.00 eConstExp = 2 ∧
    optimalKeyNodes 6 1.61 ePowerConst = 1 ∧
    optimalKeyNodes 6 3.11 eLog = 2 := by
  intro eExpConst eConstExp ePowerConst eLog
  have hIcc6 : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [optimalKeyNodes_def, critKeyNodesLower_def, critKeyNodesUpper_def,
      eExpConst, eConstExp, ePowerConst, eLog, hIcc6,
      Finset.filter_insert, Finset.filter_singleton]
     norm_num)

end OptimalKeyNodeChecks

section NonVacuityWitness

/-- Concrete 5-node hub-and-spoke signal network (`starGraph5`) with hub `0` connected to leaves
`1, 2, 3, 4`. -/
def starGraph5 : SimpleGraph (Fin 5) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

instance instDecidableRelStarGraph5 : DecidableRel starGraph5.Adj := fun i j ↦
  if h : (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0) then isTrue h else isFalse h

/-- **Intended-domain non-vacuity witness**: on the 5-node star graph `starGraph5` with `k = 2`
key nodes and constant rates `(9/20, 13/20)`:
1. Every node has a nonempty neighborhood,
2. `signalNetworkGenerator starGraph5 constLam constMu` is a conservative Markov generator,
3. `signalNetworkGenerator` agrees with `meanFieldNetworkGen 5 (9/20) (13/20)` and is strongly
   lumpable along `keyNodeCount (k := 2)` onto `keyNodesGenerator 2 (9/20) (13/20)`,
4. For `Λ = keyNodesDepartureBound 2 constLam constMu 0 0 > 0`, the canonical hitting time
   `τ₂ = keyNodesChainHittingTime 2 constLam constMu Λ` has finite positive expectation `400 / 81`,
5. The conditional right-hand activation hazard rate at `t = 0` converges to `0`. -/
theorem signalNetwork_nonvacuity_witness :
    let Λ := keyNodesDepartureBound 2 constLam constMu 0 0
    (∀ i : Fin 5, (starGraph5.neighborFinset i).Nonempty) ∧
    (signalNetworkGenerator starGraph5 constLam constMu).IsMarkovGenerator ∧
    IsStronglyLumpable (signalNetworkGenerator starGraph5 constLam constMu)
      (keyNodeCount (n := 5) (k := 2) (by decide)) ∧
    0 < Λ ∧
    (∫⁻ ω, keyNodesChainHittingTime 2 constLam constMu Λ ω ∂jumpChainMeasure Λ).toReal =
      400 / 81 ∧
    Tendsto (fun Δ : ℝ ↦ Δ⁻¹ *
        ((jumpChainMeasure Λ)[{ω | keyNodesChainHittingTime 2 constLam constMu Λ ω ≤
            ENNReal.ofReal Δ} |
          {ω | (0 : ℝ≥0∞) ≤ keyNodesChainHittingTime 2 constLam constMu Λ ω}]).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  intro Λ
  have hN : ∀ i : Fin 5, (starGraph5.neighborFinset i).Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨1, by rw [SimpleGraph.mem_neighborFinset]; decide⟩
    · exact ⟨0, by rw [SimpleGraph.mem_neighborFinset]; decide⟩
    · exact ⟨0, by rw [SimpleGraph.mem_neighborFinset]; decide⟩
    · exact ⟨0, by rw [SimpleGraph.mem_neighborFinset]; decide⟩
    · exact ⟨0, by rw [SimpleGraph.mem_neighborFinset]; decide⟩
  have hnonneg : ∀ a ∈ Icc (0 : ℝ) 1, 0 ≤ constLam a ∧ 0 ≤ constMu a := fun _ _ ↦ by
    norm_num [constLam_apply, constMu_apply]
  have hlam_pos : ∀ a ∈ Icc (0 : ℝ) 1, 0 < constLam a := fun _ _ ↦ by norm_num [constLam_apply]
  have hmu_nn : ∀ a ∈ Icc (0 : ℝ) 1, 0 ≤ constMu a := fun _ _ ↦ by norm_num [constMu_apply]
  have hmg := isMarkovGenerator_signalNetworkGenerator starGraph5 hN hnonneg
  have heq_mf : signalNetworkGenerator starGraph5 constLam constMu =
      meanFieldNetworkGen 5 (9 / 20) (13 / 20) :=
    (meanFieldNetworkGen_eq_signalNetworkGenerator starGraph5 (9 / 20) (13 / 20)).symm
  have hlump : IsStronglyLumpable (signalNetworkGenerator starGraph5 constLam constMu)
      (keyNodeCount (n := 5) (k := 2) (by decide)) := by
    rw [heq_mf]; exact isStronglyLumpable_meanFieldNetworkGen (by decide) (9 / 20) (13 / 20)
  have hΛ : 0 < Λ := keyNodesDepartureBound_pos 2 constLam constMu 0 0
  have hbdd : ∀ t ≥ 0, ∀ i, Matrix.departureRate (keyNodesTimeGen 2 constLam constMu t) i ≤ Λ :=
    fun t ht i ↦ departureRate_keyNodesTimeGen_le constLam_constMu_props.1
      constLam_constMu_props.2.1 hnonneg ht i
  have hmean :
      (∫⁻ ω, keyNodesChainHittingTime 2 constLam constMu Λ ω ∂jumpChainMeasure Λ).toReal =
        400 / 81 := by
    rw [toReal_lintegral_keyNodesChainHittingTime_eq (by decide) constLam_constMu_props.1
      constLam_constMu_props.2.1 hlam_pos hmu_nn hΛ hbdd,
      integral_one_sub_keyNodesAbsorbedProb_const_two]
  have hhaz := tendsto_keyNodesChain_hazard_formula (by decide : 1 ≤ 2)
    constLam_constMu_props.1 constLam_constMu_props.2.1 hnonneg hΛ hbdd le_rfl
  have hp1_0 : keyNodesAbsorbedProb 2 constLam constMu 0 ⟨2 - 1, by omega⟩ = 0 :=
    keyNodesAbsorbedProb_zero_of_ne 2 constLam constMu (by decide)
  rw [hp1_0, zero_div, mul_zero] at hhaz
  have hhaz0 : Tendsto (fun Δ : ℝ ↦ Δ⁻¹ *
      ((jumpChainMeasure Λ)[{ω | keyNodesChainHittingTime 2 constLam constMu Λ ω ≤
          ENNReal.ofReal Δ} |
        {ω | (0 : ℝ≥0∞) ≤ keyNodesChainHittingTime 2 constLam constMu Λ ω}]).toReal)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add, ENNReal.ofReal_zero] using hhaz
  exact ⟨hN, hmg, hlump, hΛ, hmean, hhaz0⟩

end NonVacuityWitness

end Papers.arxiv_2505_21350
