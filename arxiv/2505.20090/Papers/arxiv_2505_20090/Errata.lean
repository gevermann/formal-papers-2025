module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Göbel, Dario Dennstädt, Lukas Lanza,
   Karl Worthmann, Thomas Berger, Tobias Damm, "On Model Predictive Funnel Control with
   Equilibrium Endpoint Constraints", arXiv:2505.20090, https://arxiv.org/abs/2505.20090.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_20090.ErrataCounterexample1
public import Papers.arxiv_2505_20090.ErrataEven
public import Papers.arxiv_2505_20090.ErrataOdd

/-!
# Errata Counterexamples for Theorems 5 and 8

Exports Counterexample 1 (Theorem 5, `lemma:FMPCAlgRecFeasible`, from `ErrataCounterexample1`)
and completes Counterexample 2 (Theorem 8, `thm:TerminalConstraintsConvergence` without local
boundedness of `c ↦ α_c`) under standard Lean axioms:

- `α_unbdd`: admissible family `α_unbdd c : [0, 1) → [2c, ∞)` agreeing with `αEven k` at
  `c = cEven k`, `αOdd k` at `c = cOdd k`, and `2c / (1 - s)` elsewhere, satisfying
  `∀ M : ℝ, ∃ c ∈ Icc 1 2, ∃ s ∈ Ico 0 1, M < α_unbdd c s`.
- `(cStar_ex, fun _ ↦ 2, yPred_ex)`: closed-loop sequence for `negInputSystem` (`f(y, u) = -u`),
  `Q = 1`, `R = 0`, `ψ = none`, `h = 1`, `H = 2`, `y₀ = vec1 (1 / 2)`, and `V_hat_ex = V_2 + 2`
  satisfying `IsMPFCClosedLoop`, yet returning to `‖yPred_ex (2 * k) 0‖ = 1 / 2` at every even
  sampling time and hence failing `Tendsto ... atTop (𝓝 0)`.
-/

namespace Papers.arxiv_2505_20090

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped InnerProductSpace Topology

public section

section Counterexample2Main

/-- Unbounded-in-`c` admissible funnel gain family `α_unbdd : ℝ → ℝ → ℝ`, stitching `αEven k`
at `c = cEven k` and `αOdd k` at `c = cOdd k` with the standard gain `2c / (1 - s)` elsewhere. -/
noncomputable def α_unbdd (c s : ℝ) : ℝ := by
  classical
  exact if hE : ∃ k : ℕ, c = cEven k then αEven (Classical.choose hE) s
    else if hO : ∃ k : ℕ, c = cOdd k then αOdd (Classical.choose hO) s
    else 2 * c / (1 - s)

/-- Evaluation of `α_unbdd` at `cEven k`. -/
theorem α_unbdd_cEven (k : ℕ) : α_unbdd (cEven k) = αEven k := by
  classical
  funext s
  have hE : ∃ j : ℕ, cEven k = cEven j := ⟨k, rfl⟩
  have hcho : Classical.choose hE = k :=
    cEven_strictAnti.injective (Classical.choose_spec hE).symm
  dsimp only [α_unbdd]
  rw [dite_eq_left hE, hcho]

/-- Evaluation of `α_unbdd` at `cOdd k`. -/
theorem α_unbdd_cOdd (k : ℕ) : α_unbdd (cOdd k) = αOdd k := by
  classical
  funext s
  have hE : ¬ ∃ j : ℕ, cOdd k = cEven j := fun ⟨j, hj⟩ ↦ (cOdd_lt_cEven k j).ne hj
  have hO : ∃ j : ℕ, cOdd k = cOdd j := ⟨k, rfl⟩
  have hcho : Classical.choose hO = k :=
    cOdd_strictAnti.injective (Classical.choose_spec hO).symm
  dsimp only [α_unbdd]
  rw [dite_eq_right hE, dite_eq_left hO, hcho]

/-- Every member `α_unbdd c` (`c > 0`) satisfies `IsAdmissibleAlpha c`. -/
theorem isAdmissibleAlpha_unbdd (c : ℝ) (hc : 0 < c) : IsAdmissibleAlpha c (α_unbdd c) := by
  classical
  by_cases hE : ∃ k : ℕ, c = cEven k
  · rcases hE with ⟨k, rfl⟩; rw [α_unbdd_cEven]; exact isAdmissibleAlpha_even k
  · by_cases hO : ∃ k : ℕ, c = cOdd k
    · rcases hO with ⟨k, rfl⟩; rw [α_unbdd_cOdd]; exact isAdmissibleAlpha_odd k
    · have hfun : α_unbdd c = fun s ↦ 2 * c / (1 - s) := by
        funext s; dsimp only [α_unbdd]; rw [dite_eq_right hE, dite_eq_right hO]
      rw [hfun]; exact isAdmissibleAlpha_standard hc

/-- `α_unbdd` is unbounded on `[1, 2] × [0, 1)` (in fact already at `s = 1 / 16`). -/
theorem α_unbdd_unbounded :
    ∀ M : ℝ, ∃ c ∈ Icc (1 : ℝ) 2, ∃ s ∈ Ico (0 : ℝ) 1, M < α_unbdd c s := by
  intro M
  let k : ℕ := Nat.floor (max M 0) + 1
  have hc := cEven_bounds k
  have hk : max M 0 < (k : ℝ) := by dsimp only [k]; push_cast; exact Nat.lt_floor_add_one _
  have hα := αEven_at_one_sixteenth k
  refine ⟨cEven k, ⟨by linarith, by linarith⟩, 1 / 16, ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [α_unbdd_cEven]
  linarith [le_max_left M 0, show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]

/-- Alternating slope sequence `cStar_ex` (`cEven (i / 2)` for even `i`, `cOdd (i / 2)` for odd
`i`). -/
noncomputable def cStar_ex (i : ℕ) : ℝ :=
  if i % 2 = 0 then cEven (i / 2) else cOdd (i / 2)

/-- Alternating predicted trajectory sequence `yPred_ex`. -/
noncomputable def yPred_ex (i : ℕ) (τ : ℝ) : StateVec 1 :=
  if i % 2 = 0 then yEven (i / 2) τ else yOdd (i / 2) τ

/-- Cost upper-bound oracle `V_hat_ex t y = mpfcValueFunction ... t y + 2`. -/
noncomputable def V_hat_ex (t : ℝ) (y : StateVec 1) : ℝ :=
  mpfcValueFunction none 1 0 negInputSystem α_unbdd sawtoothN 2 t y + 2

private lemma cStar_ex_even {i : ℕ} (hi : i % 2 = 0) : cStar_ex i = cEven (i / 2) := by
  dsimp only [cStar_ex]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

private lemma cStar_ex_odd {i : ℕ} (hi : i % 2 = 1) : cStar_ex i = cOdd (i / 2) := by
  dsimp only [cStar_ex]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

private lemma yPred_ex_even {i : ℕ} (hi : i % 2 = 0) : yPred_ex i = yEven (i / 2) := by
  funext τ; dsimp only [yPred_ex]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

private lemma yPred_ex_odd {i : ℕ} (hi : i % 2 = 1) : yPred_ex i = yOdd (i / 2) := by
  funext τ; dsimp only [yPred_ex]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

private lemma V_hat_ex_apply (t : ℝ) (y : StateVec 1) :
    V_hat_ex t y = mpfcValueFunction none 1 0 negInputSystem α_unbdd sawtoothN 2 t y + 2 := by
  rfl

private lemma cost_yEven_lt_two (k : ℕ) :
    mpfcCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (yEven k)
      (fun τ ↦ funnelFeedback sawtoothN (αEven k) (cEven k) 2 τ (yEven k τ)) 2 (cEven k) 2 < 2 := by
  have hle := mpfcCost_yEven_le k
  have hc := (cEven_bounds k).2; have hδ := δE_bounds k; have hη := ηSeq_le k
  have hηsq : (ηSeq k) ^ 2 ≤ ηSeq k := by nlinarith [ηSeq_pos k]
  linarith

private lemma cost_yOdd_lt_two (k : ℕ) :
    mpfcCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (yOdd k)
      (fun τ ↦ funnelFeedback sawtoothN (αOdd k) (cOdd k) 2 τ (yOdd k τ)) 2 (cOdd k) 2 < 2 := by
  have hle := mpfcCost_yOdd_le k
  have hc := (cOdd_bounds k).2; have hδ := δO_bounds k; have hη := ηSeq_le k
  have hηsq : (ηSeq k) ^ 2 ≤ ηSeq k := by nlinarith [ηSeq_pos k]
  linarith

/-- The alternating sequence `(cStar_ex, fun _ ↦ 2, yPred_ex)` satisfies every requirement of
`IsMPFCClosedLoop` for `negInputSystem`, `α_unbdd`, `sawtoothN`, `ψ = none`, `h = 1`, `H = 2`,
`Q = 1`, `R = 0`, `y₀ = vec1 (1 / 2)`, and `V_hat_ex`. -/
theorem isMPFCClosedLoop_unbdd :
    IsMPFCClosedLoop negInputSystem none 1 0 α_unbdd sawtoothN
      1 2 (vec1 (1 / 2)) V_hat_ex cStar_ex (fun _ ↦ 2) yPred_ex := by
  have hQ : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := posDef_one_fin1.posSemidef
  have hR : (0 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef := Matrix.PosSemidef.zero
  rw [isMPFCClosedLoop_iff]
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_⟩
  · rw [yPred_ex_even (by norm_num : (0 : ℕ) % 2 = 0)]; exact yEven_zero 0
  · rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · have h1 : (i + 1) % 2 = 1 := by omega
      have h2 : (i + 1) / 2 = i / 2 := by omega
      rw [yPred_ex_odd h1, yPred_ex_even hi, h2, yOdd_zero, yEven_one]
    · have h1 : (i + 1) % 2 = 0 := by omega
      have h2 : (i + 1) / 2 = i / 2 + 1 := by omega
      rw [yPred_ex_even h1, yPred_ex_odd hi, h2, yEven_zero, yOdd_one]
  · rw [mem_feasibleSet_iff]
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · rw [cStar_ex_even hi, yPred_ex_even hi, yEven_zero, norm_vec1, funnelBoundary_zero]
      have hc := (cEven_bounds (i / 2)).1
      refine ⟨by linarith, by norm_num, le_rfl, ?_, fun _ _ ↦ OuterFunnel.le_none _ _⟩
      norm_num; linarith
    · rw [cStar_ex_odd hi, yPred_ex_odd hi, yOdd_zero, norm_vec1, funnelBoundary_zero]
      have hc := (cOdd_bounds (i / 2)).1
      have hηp := ηSeq_pos (i / 2); have hηl := ηSeq_le (i / 2)
      rw [abs_of_pos (by linarith)]
      refine ⟨by linarith, by norm_num, le_rfl, ?_, fun _ _ ↦ OuterFunnel.le_none _ _⟩
      linarith
  · rcases Nat.mod_two_eq_zero_or_one i with hi | hi
    · rw [cStar_ex_even hi, yPred_ex_even hi, α_unbdd_cEven]; exact isPredictedFunnelSol_even _
    · rw [cStar_ex_odd hi, yPred_ex_odd hi, α_unbdd_cOdd]; exact isPredictedFunnelSol_odd _
  · rw [V_hat_ex_apply]; linarith
  · rw [cStar_ex_even (by norm_num : (0 : ℕ) % 2 = 0),
      yPred_ex_even (by norm_num : (0 : ℕ) % 2 = 0), α_unbdd_cEven, V_hat_ex_apply]
    have hnn := mpfcValueFunction_nonneg (ψ := none) hQ hR negInputSystem α_unbdd sawtoothN
      (by norm_num : (0 : ℝ) ≤ 2) 0 (vec1 (1 / 2))
    linarith [cost_yEven_lt_two 0]
  · have hV : (2 : ℝ) ≤ V_hat_ex (samplingTime 1 (i + 1)) (yPred_ex (i + 1) 0) := by
      rw [V_hat_ex_apply]
      linarith [mpfcValueFunction_nonneg (ψ := none) hQ hR negInputSystem α_unbdd sawtoothN
        (by norm_num : (0 : ℝ) ≤ 2) (samplingTime 1 (i + 1)) (yPred_ex (i + 1) 0)]
    refine le_min ?_ ?_
    · rcases Nat.mod_two_eq_zero_or_one i with hi | hi
      · have h1 : (i + 1) % 2 = 1 := by omega
        have h2 : (i + 1) / 2 = i / 2 := by omega
        rw [cStar_ex_odd h1, yPred_ex_odd h1, cStar_ex_even hi, h2, α_unbdd_cOdd]
        have hcost := mpfcCost_yOdd_le (i / 2)
        have hsh : cEven (i / 2) ≤ mpfcCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
            (fun τ ↦ if τ ≤ 2 - 1 then yPred_ex i (τ + 1) else 0)
            (fun τ ↦ funnelFeedback sawtoothN (α_unbdd (cEven (i / 2))) (cEven (i / 2))
              (2 - 1) τ (if τ ≤ 2 - 1 then yPred_ex i (τ + 1) else 0)) 2 (cEven (i / 2)) (2 - 1) :=
          le_mpfcCost_of_pos hQ hR _ _ (by norm_num) (by norm_num)
        have hgap := cEven_sub_cOdd_add_twelfth (i / 2)
        have hδ := δO_bounds (i / 2); have hηp := ηSeq_pos (i / 2); have hηl := ηSeq_le (i / 2)
        have hηsq : (ηSeq (i / 2)) ^ 2 ≤ ηSeq (i / 2) := by nlinarith
        linarith
      · have h1 : (i + 1) % 2 = 0 := by omega
        have h2 : (i + 1) / 2 = i / 2 + 1 := by omega
        rw [cStar_ex_even h1, yPred_ex_even h1, cStar_ex_odd hi, yPred_ex_odd hi, h2,
          α_unbdd_cEven, α_unbdd_cOdd]
        have hcost := mpfcCost_yEven_le (i / 2 + 1)
        have hsh_eq : mpfcCost (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
            (fun τ ↦ if τ ≤ 2 - 1 then yOdd (i / 2) (τ + 1) else 0)
            (fun τ ↦ funnelFeedback sawtoothN (αOdd (i / 2)) (cOdd (i / 2)) (2 - 1) τ
              (if τ ≤ 2 - 1 then yOdd (i / 2) (τ + 1) else 0)) 2 (cOdd (i / 2)) (2 - 1) =
            cOdd (i / 2) + 1 / 12 := by
          norm_num; exact mpfcCost_yOdd_shift (i / 2)
        have hgap := cOdd_add_twelfth_sub_cEven_succ (i / 2)
        have hδ := δE_bounds (i / 2 + 1)
        have hη_succ : ηSeq (i / 2 + 1) ≤ ηSeq (i / 2) := ηSeq_succ_le (i / 2)
        have hηp := ηSeq_pos (i / 2 + 1); have hηl := ηSeq_le (i / 2 + 1)
        have hηsq : (ηSeq (i / 2 + 1)) ^ 2 ≤ ηSeq (i / 2 + 1) := by nlinarith
        linarith
    · rcases Nat.mod_two_eq_zero_or_one (i + 1) with h1 | h1
      · rw [cStar_ex_even h1, yPred_ex_even h1, α_unbdd_cEven]
        rw [yPred_ex_even h1] at hV
        exact (cost_yEven_lt_two ((i + 1) / 2)).le.trans hV
      · rw [cStar_ex_odd h1, yPred_ex_odd h1, α_unbdd_cOdd]
        rw [yPred_ex_odd h1] at hV
        exact (cost_yOdd_lt_two ((i + 1) / 2)).le.trans hV

/-- **Counterexample 2 (Theorem 8, `thm:TerminalConstraintsConvergence`)**:
Without local boundedness of `c ↦ α_c`, `negInputSystem` (`f(y, u) = -u`, satisfying
`InSystemClassS` and `UniqueZeroContinuation`), `sawtoothN` (`IsAdmissibleNussbaum`), and
`α_unbdd` (admissible for every `c > 0`, unbounded on `[1, 2] × [0, 1)`) admit a valid
`IsMPFCClosedLoop` sequence `(cStar_ex, fun _ ↦ 2, yPred_ex)` whose closed-loop state satisfies
`‖yPred_ex (2 * k) 0‖ = 1 / 2` for every `k : ℕ` and therefore fails to converge to `0`. -/
theorem thm8_counterexample_nonconvergence :
    InSystemClassS negInputSystem ∧
    UniqueZeroContinuation negInputSystem ∧
    IsValidOuterFunnel none ∧
    (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
    (0 : Matrix (Fin 1) (Fin 1) ℝ).PosSemidef ∧
    IsAdmissibleNussbaum sawtoothN ∧
    (∀ c > 0, IsAdmissibleAlpha c (α_unbdd c)) ∧
    (∀ M : ℝ, ∃ c ∈ Icc (1 : ℝ) 2, ∃ s ∈ Ico (0 : ℝ) 1, M < α_unbdd c s) ∧
    IsMPFCClosedLoop negInputSystem none 1 0 α_unbdd sawtoothN
      1 2 (vec1 (1 / 2)) V_hat_ex cStar_ex (fun _ ↦ 2) yPred_ex ∧
    (∀ k : ℕ, ‖yPred_ex (2 * k) 0‖ = 1 / 2) ∧
    ¬ Tendsto (fun t : ℝ ↦ yPred_ex (Nat.floor t) (t - samplingTime 1 (Nat.floor t)))
      atTop (𝓝 0) := by
  have hnorm : ∀ k : ℕ, ‖yPred_ex (2 * k) 0‖ = 1 / 2 := fun k ↦ by
    have hev : (2 * k) % 2 = 0 := by omega
    have hdiv : (2 * k) / 2 = k := by omega
    rw [yPred_ex_even hev, hdiv, yEven_zero, norm_vec1]; norm_num
  have hnot : ¬ Tendsto
      (fun t : ℝ ↦ yPred_ex (Nat.floor t) (t - samplingTime 1 (Nat.floor t))) atTop (𝓝 0) := by
    intro htend
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (1 / 4) (by norm_num)
    let k : ℕ := Nat.ceil (max N 0)
    let t : ℝ := ((2 * k : ℕ) : ℝ)
    have hk_ge : N ≤ (k : ℝ) := (le_max_left N 0).trans (Nat.le_ceil _)
    have ht_ge : N ≤ t := by
      have : (k : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * k)
      exact hk_ge.trans this
    have hdist := hN t ht_ge
    have hfl : Nat.floor t = 2 * k := Nat.floor_natCast (2 * k)
    have hsamp : t - samplingTime 1 (2 * k) = 0 := by
      rw [samplingTime_apply, mul_one]; simp [t]
    rw [hfl, hsamp, dist_zero_right, hnorm k] at hdist
    linarith
  exact ⟨inSystemClassS_negInputSystem, uniqueZeroContinuation_negInputSystem,
    isValidOuterFunnel_none, posDef_one_fin1, Matrix.PosSemidef.zero,
    isAdmissibleNussbaum_sawtoothN, isAdmissibleAlpha_unbdd, α_unbdd_unbounded,
    isMPFCClosedLoop_unbdd, hnorm, hnot⟩

end Counterexample2Main

end

end Papers.arxiv_2505_20090
