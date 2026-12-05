module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifeng Chen, J. W. Sanders, "Consciousness
   As Entropy Reduction (Short Version)", arXiv:2510.06297 (v1),
   https://arxiv.org/abs/2510.06297. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06297.HigherOrder

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Order CER Circularity Counterexamples and Worked Trajectory

Counterexamples refuting the circular simultaneous higher-order readout equation under all standing
noise and parameter hypotheses for both `s2cTiebreakChoice` and `s2cChoice`, together with a
concrete two-channel multi-step worked trajectory on `ExamplePattern` for the CER model of
Yifeng Chen and J. W. Sanders (`arXiv:2510.06297v1`, Subsection 2.8, `main.tex:247-254`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_06297.no_fixedPoint_s2cTiebreakChoice_c2sFeedback`,
  `Papers.arxiv_2510_06297.no_fixedPoint_s2cChoice_c2sFeedback`: refutations showing that the
  simultaneous circular equation $r = \mathit{SC}_{w,\varepsilon,\rho}(\mathit{CS}_\beta(y, p, r))$
  need not admit a fixed point `r` under all standing parameter and noise assumptions.
- `Papers.arxiv_2510_06297.exampleHigherOrderWeights`,
  `Papers.arxiv_2510_06297.exampleExternalStream`,
  `Papers.arxiv_2510_06297.exampleHigherOrderNoise`,
  `Papers.arxiv_2510_06297.exampleHigherOrderNoise_spec`,
  `Papers.arxiv_2510_06297.exampleHigherOrderTrajectory`,
  `Papers.arxiv_2510_06297.exampleHigherOrderTrajectory_invariants`,
  `Papers.arxiv_2510_06297.exampleHigherOrderTrajectory_steps`: concrete two-channel higher-order
  CER trajectory with injective zero-sum everywhere-nonzero noise, structural invariants, and
  explicit evaluation at `t = 0, 1, 2`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2510_06297

open Convexity

/-! ### 1. Circularity counterexamples for simultaneous readout and feedback -/

private lemma pair_shannon_converges {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω]
    {z : StdSimplex ℝ Ω} {ε : Ω → ℝ} {r₁ r₂ : Ω}
    (hne : r₁ ≠ r₂) (hact : activeSupport z = {r₁, r₂})
    (hr₂_ge : 3 / 16 ≤ z.weights r₂) (hr₂_le : z.weights r₂ ≤ 1 / 4)
    (hε_inj : Function.Injective ε)
    (hε_bnd : ∀ u, -1 / 100 ≤ ε u ∧ ε u ≤ 1 / 100) :
    ((∀ k ≥ 1, s2cTiebreakIter shannonWeights ε (-4) z k = StdSimplex.single r₁) ∧
      s2cTiebreakChoice shannonWeights ε (-4) z = r₁) ∧
    ((∀ k ≥ 1, s2cIter shannonWeights ε (-4) z k = StdSimplex.single r₁) ∧
      s2cChoice shannonWeights ε (-4) z = r₁) := by
  have hlog_diff : ∀ {a b : ℝ}, 0 < a → 0 < b →
      Real.logb 2 (1 / b) - Real.logb 2 (1 / a) = Real.logb 2 (a / b) := by
    intro a b ha hb
    rw [Real.logb_div one_ne_zero hb.ne', Real.logb_div one_ne_zero ha.ne',
      Real.logb_div ha.ne' hb.ne', Real.logb_one]
    ring
  have hlog_gt1 : ∀ {a b : ℝ}, 0 < b → 2 * b < a → 1 < Real.logb 2 (a / b) := by
    intro a b hb hab
    have hgt2 : 2 < a / b := (lt_div_iff₀ hb).mpr hab
    rw [← Real.log_div_log, one_lt_div (Real.log_pos one_lt_two)]
    exact Real.log_lt_log zero_lt_two hgt2
  have hsum_z : z.weights r₁ + z.weights r₂ = 1 := by
    have htot := z.total_of_fintype
    rw [← Finset.sum_subset (Finset.subset_univ (activeSupport z))] at htot
    · rwa [hact, Finset.sum_pair hne] at htot
    · intro u _ hu
      rw [mem_activeSupport, not_lt] at hu
      exact le_antisymm hu (z.weights_nonneg u)
  have hr₁_ge : 3 / 4 ≤ z.weights r₁ := by linarith
  have hr₂_pos : 0 < z.weights r₂ := by linarith
  have hr₁_pos : 0 < z.weights r₁ := by linarith
  have hcard : (activeSupport z).card = 2 := by rw [hact]; exact Finset.card_pair hne
  have hg_diff_z : 1 < weightedEntropyGrad shannonWeights z r₂ -
      weightedEntropyGrad shannonWeights z r₁ := by
    rw [weightedEntropyGrad_shannonWeights, weightedEntropyGrad_shannonWeights,
      hlog_diff hr₁_pos hr₂_pos]
    exact hlog_gt1 hr₂_pos (by linarith)
  have hgrad_ne : normalizeOn (weightedEntropyGrad shannonWeights z) (activeSupport z) ≠ 0 := by
    intro hz
    have h0 : normalizeOn (weightedEntropyGrad shannonWeights z) (activeSupport z) r₁ = 0 :=
      congr_fun hz r₁
    rw [normalizeOn_of_mem _ (by simp [hact]), hact, Finset.sum_pair hne] at h0
    rw [Finset.card_pair hne] at h0
    push_cast at h0
    linarith
  have htie : (∀ k ≥ 1, s2cTiebreakIter shannonWeights ε (-4) z k = StdSimplex.single r₁) ∧
      s2cTiebreakChoice shannonWeights ε (-4) z = r₁ := by
    apply s2cTiebreakChoice_of_step_eq_single
    rw [s2cTiebreakStep_of_ne_zero hgrad_ne]
    let dt := (-4 : ℝ) • weightedEntropyGrad shannonWeights z
    exact modifyDist_of_pair_activeSupport (d := dt) hne hact
      (by simp only [dt, Pi.smul_apply, smul_eq_mul]; linarith)
      (by simp only [dt, Pi.smul_apply, smul_eq_mul]; linarith)
  have hnorm_ε1 : normalizeOn ε (activeSupport z) r₁ = (ε r₁ - ε r₂) / 2 := by
    rw [normalizeOn_of_mem ε (by simp [hact]), hact, Finset.sum_pair hne,
      Finset.card_pair hne]
    push_cast
    ring
  have hnorm_ε2 : normalizeOn ε (activeSupport z) r₂ = (ε r₂ - ε r₁) / 2 := by
    rw [normalizeOn_of_mem ε (by simp [hact]), hact, Finset.sum_pair hne,
      Finset.card_pair hne]
    push_cast
    ring
  have hnorm_ε_ne : normalizeOn ε (activeSupport z) ≠ 0 := by
    intro hz
    have h0 : normalizeOn ε (activeSupport z) r₁ = 0 := congr_fun hz r₁
    rw [hnorm_ε1] at h0
    exact hne (hε_inj (by linarith))
  have hb1 := hε_bnd r₁
  have hb2 := hε_bnd r₂
  have hfeas_ε : ∀ u ∈ activeSupport z,
      0 ≤ z.weights u + 1 * normalizeOn ε (activeSupport z) u := by
    intro u hu
    rw [hact] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · rw [one_mul, hnorm_ε1]; linarith
    · rw [one_mul, hnorm_ε2]; linarith
  have hmax_ε : maxStepFraction z ε = 1 :=
    le_antisymm (maxStepFraction_le_one z ε)
      (le_maxStepFraction_of_step_nonneg hnorm_ε_ne le_rfl hfeas_ε)
  let x₀ := modifyDist z ε
  have hx₀_weights : ∀ u, x₀.weights u =
      z.weights u + normalizeOn ε (activeSupport z) u := by
    intro u
    dsimp [x₀]
    rw [modifyDist_of_maxStepFraction_eq_one hnorm_ε_ne hmax_ε, stepSimplex_weights_apply, one_mul]
  have hx₀_r₁_ge : 74 / 100 ≤ x₀.weights r₁ := by rw [hx₀_weights r₁, hnorm_ε1]; linarith
  have hx₀_r₂_pos : 0 < x₀.weights r₂ := by rw [hx₀_weights r₂, hnorm_ε2]; linarith
  have hx₀_r₂_le : x₀.weights r₂ ≤ 26 / 100 := by rw [hx₀_weights r₂, hnorm_ε2]; linarith
  have hact_x₀ : activeSupport x₀ = {r₁, r₂} := by
    ext u
    rw [mem_activeSupport, hx₀_weights]
    by_cases hu : u ∈ activeSupport z
    · rw [hact] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl
      · simp [hnorm_ε1]; linarith
      · simp [hnorm_ε2]; linarith
    · rw [normalizeOn_of_notMem ε hu, add_zero]
      have hz0 : z.weights u = 0 := by
        rw [mem_activeSupport, not_lt] at hu
        exact le_antisymm hu (z.weights_nonneg u)
      have hnot : u ∉ ({r₁, r₂} : Finset Ω) := by rwa [← hact]
      simp [hz0, hnot]
  have hg_diff_x₀ : 1 < Real.logb 2 (1 / x₀.weights r₂) - Real.logb 2 (1 / x₀.weights r₁) := by
    rw [hlog_diff (by linarith) hx₀_r₂_pos]
    exact hlog_gt1 hx₀_r₂_pos (by linarith)
  have hlit : (∀ k ≥ 1, s2cIter shannonWeights ε (-4) z k = StdSimplex.single r₁) ∧
      s2cChoice shannonWeights ε (-4) z = r₁ := by
    apply s2cChoice_of_step1_eq_single
    rw [s2cIter_succ, s2cIter_zero]
    change modifyDist x₀ ((-4 : ℝ) • s2cGrad shannonWeights ε x₀) = StdSimplex.single r₁
    let dl := (-4 : ℝ) • s2cGrad shannonWeights ε x₀
    have hdl_diff : dl r₂ - dl r₁ < -98 / 25 := by
      simp only [dl, Pi.smul_apply, smul_eq_mul, s2cGrad_apply,
        weightedEntropyGrad_shannonWeights]
      linarith
    exact modifyDist_of_pair_activeSupport (d := dl) hne hact_x₀
      (by linarith) (by linarith)
  exact ⟨htie, hlit⟩

private noncomputable def circularityBaseSingle : StdSimplex ℝ ExamplePattern :=
  mkSimplex
    (fun
      | .void => 1 / 4
      | .house => 3 / 4
      | _ => 0)
    (by intro p; cases p <;> norm_num)
    (by
      rw [← examplePatternEquivFin5.symm.sum_comp, Fin.sum_univ_five]
      simp
      norm_num)

private noncomputable def circularityNoise (u : Fin 1 → ExamplePattern) : ℝ :=
  match u 0 with
  | .void => 1 / 1000
  | .house => 2 / 1000
  | .face => 3 / 1000
  | .small => 4 / 1000
  | .big => -10 / 1000

private lemma circularityNoise_props :
    (∑ u : Fin 1 → ExamplePattern, circularityNoise u = 0) ∧
      (∀ u : Fin 1 → ExamplePattern, circularityNoise u ≠ 0) ∧
      Function.Injective circularityNoise ∧
      ∀ u : Fin 1 → ExamplePattern,
        -1 / 100 ≤ circularityNoise u ∧ circularityNoise u ≤ 1 / 100 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← (Equiv.funUnique (Fin 1) ExamplePattern).symm.sum_comp circularityNoise,
      ← examplePatternEquivFin5.symm.sum_comp]
    rw [Fin.sum_univ_five]
    simp [circularityNoise, Equiv.funUnique]
    norm_num
  · intro u
    cases h : u 0 <;> simp [circularityNoise, h]
  · intro a b hab
    funext i
    fin_cases i
    cases ha : a 0 <;> cases hb : b 0 <;> simp [circularityNoise, ha, hb] at hab ⊢ <;>
      norm_num at hab
  · intro u
    cases h : u 0 <;> simp [circularityNoise, h] <;> norm_num

private lemma circularity_all_r_converge_and_ne :
    let y : StdSimplex ℝ (Fin 1 → ExamplePattern) :=
      productDist (fun _ ↦ circularityBaseSingle)
    let p : Fin 1 → ExamplePattern := fun _ ↦ .house
    ∀ r : Fin 1 → ExamplePattern,
      ∃ r₁ : Fin 1 → ExamplePattern, r₁ ≠ r ∧
        ((∀ k ≥ 1, s2cTiebreakIter shannonWeights circularityNoise (-4)
            (c2sFeedback .void (1 / 4) (by norm_num) (by norm_num) y p r) k =
              StdSimplex.single r₁) ∧
          s2cTiebreakChoice shannonWeights circularityNoise (-4)
            (c2sFeedback .void (1 / 4) (by norm_num) (by norm_num) y p r) = r₁) ∧
        ((∀ k ≥ 1, s2cIter shannonWeights circularityNoise (-4)
            (c2sFeedback .void (1 / 4) (by norm_num) (by norm_num) y p r) k =
              StdSimplex.single r₁) ∧
          s2cChoice shannonWeights circularityNoise (-4)
            (c2sFeedback .void (1 / 4) (by norm_num) (by norm_num) y p r) = r₁) := by
  intro y p r
  let sVoid : Fin 1 → ExamplePattern := fun _ ↦ .void
  let sHouse : Fin 1 → ExamplePattern := fun _ ↦ .house
  have hβ0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hβ1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  have hne_vh : sVoid ≠ sHouse := fun h ↦ by have := congr_fun h 0; simp [sVoid, sHouse] at this
  have hnoise := circularityNoise_props
  let z := c2sFeedback .void (1 / 4) hβ0 hβ1 y p r
  have hz_eq : ∀ u : Fin 1 → ExamplePattern,
      z.weights u =
        (channelFeedback ExamplePattern.void (1 / 4) hβ0 hβ1
          circularityBaseSingle .house (r 0)).weights (u 0) := by
    intro u
    simp [z, y, p, c2sFeedback_productDist, productDist_weights_apply]
  have hy0_apply : ∀ pat : ExamplePattern,
      circularityBaseSingle.weights pat =
        if pat = .void then 1 / 4 else if pat = .house then 3 / 4 else 0 := by
    intro pat
    rw [circularityBaseSingle, mkSimplex_weights_apply]
    cases pat <;> simp
  rcases eq_or_ne (r 0) ExamplePattern.house with hr_house | hr_ne_house
  · have hr_eq : r = sHouse := funext fun i ↦ by fin_cases i; exact hr_house
    refine ⟨sVoid, hr_eq ▸ hne_vh, ?_⟩
    have hz_w : ∀ u : Fin 1 → ExamplePattern,
        z.weights u =
          if u = sVoid then 13 / 16 else if u = sHouse then 3 / 16 else 0 := by
      intro u
      rw [hz_eq, hr_house]
      cases hu : u 0 with
      | void =>
        rw [channelFeedback_weights_void_of_eq ExamplePattern.void (1 / 4) hβ0 hβ1 _
          (by decide) rfl, hy0_apply, hy0_apply]
        simp [sVoid, funext_iff, Fin.forall_fin_one, hu]
        norm_num
      | house =>
        rw [channelFeedback_weights_current_of_eq ExamplePattern.void (1 / 4) hβ0 hβ1 _
          (by decide) rfl, hy0_apply]
        simp [sVoid, sHouse, funext_iff, Fin.forall_fin_one, hu]
        norm_num
      | face =>
        rw [channelFeedback_weights_of_ne ExamplePattern.void (1 / 4) hβ0 hβ1 _
          (by decide) (by decide), hy0_apply]
        simp [sVoid, sHouse, funext_iff, Fin.forall_fin_one, hu]
      | small =>
        rw [channelFeedback_weights_of_ne ExamplePattern.void (1 / 4) hβ0 hβ1 _
          (by decide) (by decide), hy0_apply]
        simp [sVoid, sHouse, funext_iff, Fin.forall_fin_one, hu]
      | big =>
        rw [channelFeedback_weights_of_ne ExamplePattern.void (1 / 4) hβ0 hβ1 _
          (by decide) (by decide), hy0_apply]
        simp [sVoid, sHouse, funext_iff, Fin.forall_fin_one, hu]
    have hact : activeSupport z = {sVoid, sHouse} := by
      ext u; rw [mem_activeSupport, hz_w]; split_ifs <;> norm_num <;> simp_all
    exact pair_shannon_converges hne_vh hact
      (by rw [hz_w sHouse]; simp [hne_vh.symm])
      (by rw [hz_w sHouse]; simp [hne_vh.symm]; norm_num)
      hnoise.2.2.1 hnoise.2.2.2
  · have hr_ne_sHouse : sHouse ≠ r := fun h ↦ hr_ne_house (congr_fun h.symm 0)
    refine ⟨sHouse, hr_ne_sHouse, ?_⟩
    rcases eq_or_ne (r 0) ExamplePattern.void with hr_void | hr_ne_void
    · have hr_eq : r = sVoid := funext fun i ↦ by fin_cases i; exact hr_void
      have hz_w : ∀ u : Fin 1 → ExamplePattern,
          z.weights u =
            if u = sHouse then 3 / 4 else if u = sVoid then 1 / 4 else 0 := by
        intro u
        rw [hz_eq, hr_void, channelFeedback_of_eq_void, hy0_apply]
        cases hu : u 0 <;> simp [sVoid, sHouse, funext_iff, Fin.forall_fin_one, hu]
      have hact : activeSupport z = {sHouse, r} := by
        ext u; rw [mem_activeSupport, hz_w, hr_eq]; split_ifs <;> norm_num <;> simp_all
      exact pair_shannon_converges hr_ne_sHouse hact
        (by rw [hz_w r, hr_eq]; simp [hne_vh]; norm_num)
        (by rw [hz_w r, hr_eq]; simp [hne_vh])
        hnoise.2.2.1 hnoise.2.2.2
    · have hz_w : ∀ u : Fin 1 → ExamplePattern,
          z.weights u =
            if u = sHouse then 3 / 4 else if u = r then 1 / 4 else 0 := by
        intro u
        rw [hz_eq]
        rcases eq_or_ne (u 0) ExamplePattern.void with huv | huv
        · have hu_sH : u ≠ sHouse := fun h ↦ by
            have := congr_fun h 0; simp [sHouse, huv] at this
          have hu_r : u ≠ r := fun h ↦ hr_ne_void (huv ▸ congr_fun h.symm 0)
          rw [huv, channelFeedback_weights_void_of_ne ExamplePattern.void (1 / 4) hβ0 hβ1 _
            hr_ne_void hr_ne_house]
          simp [hu_sH, hu_r]
        · rcases eq_or_ne (u 0) (r 0) with hur | hur
          · have hu_eq_r : u = r := funext fun i ↦ by fin_cases i; exact hur
            rw [hur, channelFeedback_weights_current_of_ne ExamplePattern.void (1 / 4) hβ0 hβ1 _
              hr_ne_void hr_ne_house, hy0_apply, hy0_apply]
            simp [hu_eq_r, hr_ne_sHouse.symm, hr_ne_void, hr_ne_house]
          · rw [channelFeedback_weights_of_ne ExamplePattern.void (1 / 4) hβ0 hβ1 _ huv hur,
              hy0_apply]
            have hu_ne_r : u ≠ r := fun h ↦ hur (congr_fun h 0)
            rcases eq_or_ne (u 0) ExamplePattern.house with huh | huh
            · have hu_eq_sH : u = sHouse := funext fun i ↦ by fin_cases i; exact huh
              simp [hu_eq_sH, sHouse]
            · have hu_ne_sH : u ≠ sHouse := fun h ↦ huh (congr_fun h 0)
              simp [huv, huh, hu_ne_sH, hu_ne_r]
      have hact : activeSupport z = {sHouse, r} := by
        ext u; rw [mem_activeSupport, hz_w]; split_ifs <;> norm_num <;> simp_all
      exact pair_shannon_converges hr_ne_sHouse hact
        (by rw [hz_w r]; simp [hr_ne_sHouse.symm]; norm_num)
        (by rw [hz_w r]; simp [hr_ne_sHouse.symm])
        hnoise.2.2.1 hnoise.2.2.2

/-- Counterexample showing that the circular simultaneous equation
$r = \mathit{SC}_{w, \varepsilon, \rho}(\mathit{CS}_\beta(y, p, r))$ for symmetry-breaking S2C
readout `s2cTiebreakChoice` need not admit any solution `r` on `Fin 1 → ExamplePattern`, even under
nonnegative nonzero subset weights `w`, zero-sum everywhere-nonzero injective noise `ε`, `ρ < 0`,
`β ∈ (0, 1)`, unintegrated `y`, and finite-step S2C convergence for every candidate `r`. -/
theorem no_fixedPoint_s2cTiebreakChoice_c2sFeedback :
    ∃ (w : Finset (Fin 1 → ExamplePattern) → ℝ)
      (ε : (Fin 1 → ExamplePattern) → ℝ) (ρ : ℝ)
      (y : StdSimplex ℝ (Fin 1 → ExamplePattern)) (p : Fin 1 → ExamplePattern),
      (∀ S, 0 ≤ w S) ∧ (∃ S, 0 < w S) ∧
      (∑ u, ε u = 0) ∧ (∀ u, ε u ≠ 0) ∧ Function.Injective ε ∧
      ρ < 0 ∧
      (let β : ℝ := 1 / 4
      have hβ0 : 0 ≤ β := by norm_num
      have hβ1 : β ≤ 1 := by norm_num
      0 < β ∧ β < 1 ∧ IsUnintegrated y ∧
      (∀ r : Fin 1 → ExamplePattern, ∃ K : ℕ, ∀ k ≥ K,
        s2cTiebreakIter w ε ρ (c2sFeedback .void β hβ0 hβ1 y p r) k =
          StdSimplex.single
            (s2cTiebreakChoice w ε ρ (c2sFeedback .void β hβ0 hβ1 y p r))) ∧
      ∀ r : Fin 1 → ExamplePattern,
        s2cTiebreakChoice w ε ρ (c2sFeedback .void β hβ0 hβ1 y p r) ≠ r) := by
  obtain ⟨hsum, hne0, hinj, _⟩ := circularityNoise_props
  refine ⟨shannonWeights, circularityNoise, -4,
    productDist (fun _ ↦ circularityBaseSingle), fun _ ↦ .house,
    shannonWeights_nonneg, ⟨{fun _ ↦ .void}, by simp⟩,
    hsum, hne0, hinj, by norm_num, ?_⟩
  let β : ℝ := 1 / 4
  have hβ0 : 0 ≤ β := by norm_num
  have hβ1 : β ≤ 1 := by norm_num
  refine ⟨by norm_num, by norm_num, isUnintegrated_productDist _, ?_, ?_⟩
  · intro r
    obtain ⟨r₁, -, ⟨hiter, hchoice⟩, -⟩ := circularity_all_r_converge_and_ne r
    exact ⟨1, fun k hk ↦ hchoice.symm ▸ hiter k hk⟩
  · intro r
    obtain ⟨r₁, hr₁_ne, ⟨-, hchoice⟩, -⟩ := circularity_all_r_converge_and_ne r
    rwa [hchoice]

/-- Counterexample showing that the circular simultaneous equation
$r = \mathit{SC}_{w, \varepsilon, \rho}(\mathit{CS}_\beta(y, p, r))$ for the literal discrete S2C
readout `s2cChoice` need not admit any solution `r` on `Fin 1 → ExamplePattern`, even under
nonnegative nonzero subset weights `w`, zero-sum everywhere-nonzero injective noise `ε`, `ρ < 0`,
`β ∈ (0, 1)`, unintegrated `y`, and finite-step `s2cIter` convergence for every candidate `r`. -/
theorem no_fixedPoint_s2cChoice_c2sFeedback :
    ∃ (w : Finset (Fin 1 → ExamplePattern) → ℝ)
      (ε : (Fin 1 → ExamplePattern) → ℝ) (ρ : ℝ)
      (y : StdSimplex ℝ (Fin 1 → ExamplePattern)) (p : Fin 1 → ExamplePattern),
      (∀ S, 0 ≤ w S) ∧ (∃ S, 0 < w S) ∧
      (∑ u, ε u = 0) ∧ (∀ u, ε u ≠ 0) ∧ Function.Injective ε ∧
      ρ < 0 ∧
      (let β : ℝ := 1 / 4
      have hβ0 : 0 ≤ β := by norm_num
      have hβ1 : β ≤ 1 := by norm_num
      0 < β ∧ β < 1 ∧ IsUnintegrated y ∧
      (∀ r : Fin 1 → ExamplePattern, ∃ K : ℕ, ∀ k ≥ K,
        s2cIter w ε ρ (c2sFeedback .void β hβ0 hβ1 y p r) k =
          StdSimplex.single
            (s2cChoice w ε ρ (c2sFeedback .void β hβ0 hβ1 y p r))) ∧
      ∀ r : Fin 1 → ExamplePattern,
        s2cChoice w ε ρ (c2sFeedback .void β hβ0 hβ1 y p r) ≠ r) := by
  obtain ⟨hsum, hne0, hinj, _⟩ := circularityNoise_props
  refine ⟨shannonWeights, circularityNoise, -4,
    productDist (fun _ ↦ circularityBaseSingle), fun _ ↦ .house,
    shannonWeights_nonneg, ⟨{fun _ ↦ .void}, by simp⟩,
    hsum, hne0, hinj, by norm_num, ?_⟩
  let β : ℝ := 1 / 4
  have hβ0 : 0 ≤ β := by norm_num
  have hβ1 : β ≤ 1 := by norm_num
  refine ⟨by norm_num, by norm_num, isUnintegrated_productDist _, ?_, ?_⟩
  · intro r
    obtain ⟨r₁, -, -, ⟨hiter, hchoice⟩⟩ := circularity_all_r_converge_and_ne r
    exact ⟨1, fun k hk ↦ hchoice.symm ▸ hiter k hk⟩
  · intro r
    obtain ⟨r₁, hr₁_ne, -, ⟨-, hchoice⟩⟩ := circularity_all_r_converge_and_ne r
    rwa [hchoice]

/-! ### 2. Concrete two-channel worked trajectory with injective zero-sum noise -/

/-- Two-channel subset weight function on `Fin 2 → ExamplePattern` penalizing the uninformative
all-`void` scenario `![.void, .void]` with weight `1`. -/
def exampleHigherOrderWeights (S : Finset (Fin 2 → ExamplePattern)) : ℝ :=
  if S = {![ExamplePattern.void, ExamplePattern.void]} then 1 else 0

/-- Unapplied defining equation for `exampleHigherOrderWeights`. -/
theorem exampleHigherOrderWeights_def :
    exampleHigherOrderWeights =
      fun S : Finset (Fin 2 → ExamplePattern) ↦
        if S = {![ExamplePattern.void, ExamplePattern.void]} then 1 else 0 := by
  rfl

@[simp, grind =]
theorem exampleHigherOrderWeights_apply (S : Finset (Fin 2 → ExamplePattern)) :
    exampleHigherOrderWeights S =
      if S = {![ExamplePattern.void, ExamplePattern.void]} then 1 else 0 := by
  rfl

/-- External two-channel stimulus stream on `Fin 2 → ExamplePattern` presenting `(house, big)` at
`t = 0` and returning to `(void, void)` for `t ≥ 1` to model post-stimulus internal thought. -/
noncomputable def exampleExternalStream : ℕ → StdSimplex ℝ (Fin 2 → ExamplePattern)
  | 0 => productDist ![StdSimplex.single .house, StdSimplex.single .big]
  | _ + 1 => productDist ![StdSimplex.single .void, StdSimplex.single .void]

@[simp, grind =]
theorem exampleExternalStream_zero :
    exampleExternalStream 0 =
      productDist ![StdSimplex.single .house, StdSimplex.single .big] := by
  rfl

@[simp, grind =]
theorem exampleExternalStream_succ (t : ℕ) :
    exampleExternalStream (t + 1) =
      productDist ![StdSimplex.single .void, StdSimplex.single .void] := by
  rfl

/-- Concrete zero-sum, everywhere-nonzero, injective perturbation vector on
`Fin 2 → ExamplePattern` indexed lexicographically via `examplePatternEquivFin5`. -/
noncomputable def exampleHigherOrderNoise (r : Fin 2 → ExamplePattern) : ℝ :=
  let k : ℕ := 5 * (examplePatternEquivFin5 (r 0)).val + (examplePatternEquivFin5 (r 1)).val
  if k < 24 then ((k + 1 : ℕ) : ℝ) / 1000 else -300 / 1000

/-- Unapplied defining equation for `exampleHigherOrderNoise`. -/
theorem exampleHigherOrderNoise_def :
    exampleHigherOrderNoise = fun r : Fin 2 → ExamplePattern ↦
      let k : ℕ := 5 * (examplePatternEquivFin5 (r 0)).val + (examplePatternEquivFin5 (r 1)).val
      if k < 24 then ((k + 1 : ℕ) : ℝ) / 1000 else -300 / 1000 := by
  rfl

@[simp, grind =]
theorem exampleHigherOrderNoise_apply (r : Fin 2 → ExamplePattern) :
    exampleHigherOrderNoise r =
      let k : ℕ := 5 * (examplePatternEquivFin5 (r 0)).val + (examplePatternEquivFin5 (r 1)).val
      if k < 24 then ((k + 1 : ℕ) : ℝ) / 1000 else -300 / 1000 := by
  rfl

/-- `exampleHigherOrderNoise` has zero total sum, is everywhere nonzero, and is injective across
all `25` two-channel scenarios. -/
theorem exampleHigherOrderNoise_spec :
    (∑ r : Fin 2 → ExamplePattern, exampleHigherOrderNoise r = 0) ∧
      (∀ r : Fin 2 → ExamplePattern, exampleHigherOrderNoise r ≠ 0) ∧
      Function.Injective exampleHigherOrderNoise := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← (finTwoArrowEquiv ExamplePattern).symm.sum_comp exampleHigherOrderNoise,
      Fintype.sum_prod_type]
    simp_rw [← examplePatternEquivFin5.symm.sum_comp, Fin.sum_univ_five]
    simp [finTwoArrowEquiv]
    norm_num
  · intro r
    rw [exampleHigherOrderNoise_apply]
    dsimp only
    split_ifs with hk
    · positivity
    · norm_num
  · intro r s hrs
    rw [exampleHigherOrderNoise_apply, exampleHigherOrderNoise_apply] at hrs
    dsimp only at hrs
    let kr : ℕ := 5 * (examplePatternEquivFin5 (r 0)).val + (examplePatternEquivFin5 (r 1)).val
    let ks : ℕ := 5 * (examplePatternEquivFin5 (s 0)).val + (examplePatternEquivFin5 (s 1)).val
    have hr0_lt : (examplePatternEquivFin5 (r 0)).val < 5 := (examplePatternEquivFin5 (r 0)).isLt
    have hr1_lt : (examplePatternEquivFin5 (r 1)).val < 5 := (examplePatternEquivFin5 (r 1)).isLt
    have hs0_lt : (examplePatternEquivFin5 (s 0)).val < 5 := (examplePatternEquivFin5 (s 0)).isLt
    have hs1_lt : (examplePatternEquivFin5 (s 1)).val < 5 := (examplePatternEquivFin5 (s 1)).isLt
    change (if kr < 24 then ((kr + 1 : ℕ) : ℝ) / 1000 else -300 / 1000) =
      (if ks < 24 then ((ks + 1 : ℕ) : ℝ) / 1000 else -300 / 1000) at hrs
    have hk_eq : kr = ks := by
      split_ifs at hrs with hkr hks hks
      · have hreal : ((kr + 1 : ℕ) : ℝ) = ((ks + 1 : ℕ) : ℝ) := by linarith
        have hnat : kr + 1 = ks + 1 := Nat.cast_injective hreal
        omega
      · have hpos : (0 : ℝ) < ((kr + 1 : ℕ) : ℝ) / 1000 := by positivity
        linarith
      · have hpos : (0 : ℝ) < ((ks + 1 : ℕ) : ℝ) / 1000 := by positivity
        linarith
      · dsimp only [kr, ks] at hkr hks ⊢
        omega
    dsimp only [kr, ks] at hk_eq
    have h0_val : (examplePatternEquivFin5 (r 0)).val =
        (examplePatternEquivFin5 (s 0)).val := by omega
    have h1_val : (examplePatternEquivFin5 (r 1)).val =
        (examplePatternEquivFin5 (s 1)).val := by omega
    have hr0 : r 0 = s 0 := examplePatternEquivFin5.injective (Fin.ext h0_val)
    have hr1 : r 1 = s 1 := examplePatternEquivFin5.injective (Fin.ext h1_val)
    funext i
    fin_cases i
    · exact hr0
    · exact hr1

/-- Concrete two-channel higher-order CER trajectory on `Fin 2 → ExamplePattern` initialized at
`(void, void)` with `λ = 1 / 2`, `β = 1 / 2`, `ρ = -2`, and zero-sum injective noise
`exampleHigherOrderNoise`. -/
noncomputable def exampleHigherOrderTrajectory :
    ℕ → StdSimplex ℝ (Fin 2 → ExamplePattern) × (Fin 2 → ExamplePattern) :=
  higherOrderCER .void exampleHigherOrderWeights exampleHigherOrderNoise (-2)
    (1 / 2) (by norm_num) (by norm_num)
    (1 / 2) (by norm_num) (by norm_num)
    (productDist ![StdSimplex.single .void, StdSimplex.single .void])
    ![.void, .void]
    exampleExternalStream

/-- Unapplied defining equation for `exampleHigherOrderTrajectory`. -/
theorem exampleHigherOrderTrajectory_def :
    exampleHigherOrderTrajectory =
      higherOrderCER .void exampleHigherOrderWeights exampleHigherOrderNoise (-2)
        (1 / 2) (by norm_num) (by norm_num)
        (1 / 2) (by norm_num) (by norm_num)
        (productDist ![StdSimplex.single .void, StdSimplex.single .void])
        ![.void, .void]
        exampleExternalStream := by
  rfl

@[simp, grind =]
theorem exampleHigherOrderTrajectory_zero :
    exampleHigherOrderTrajectory 0 =
      (productDist ![StdSimplex.single .void, StdSimplex.single .void], ![.void, .void]) :=
  higherOrderCER_zero .void exampleHigherOrderWeights exampleHigherOrderNoise (-2)
    (1 / 2) (by norm_num) (by norm_num)
    (1 / 2) (by norm_num) (by norm_num)
    (productDist ![StdSimplex.single .void, StdSimplex.single .void])
    ![.void, .void]
    exampleExternalStream

/-- One-step recurrence for `exampleHigherOrderTrajectory`. -/
theorem exampleHigherOrderTrajectory_succ (t : ℕ) :
    exampleHigherOrderTrajectory (t + 1) =
      higherOrderCERStep .void exampleHigherOrderWeights exampleHigherOrderNoise (-2)
        (1 / 2) (by norm_num) (by norm_num)
        (1 / 2) (by norm_num) (by norm_num)
        (exampleHigherOrderTrajectory t)
        (exampleExternalStream t) :=
  higherOrderCER_succ .void exampleHigherOrderWeights exampleHigherOrderNoise (-2)
    (1 / 2) (by norm_num) (by norm_num)
    (1 / 2) (by norm_num) (by norm_num)
    (productDist ![StdSimplex.single .void, StdSimplex.single .void])
    ![.void, .void]
    exampleExternalStream t

/-- Structural invariants of `exampleHigherOrderTrajectory`: nonnegative nonzero subset weights,
zero-sum everywhere-nonzero injective noise, non-unintegratedness of the pre-feedback step-`1`
mixture, all-time unintegratedness of the subconscious trajectory, and finite-step S2C
gradient-descent convergence to the conscious scenario at every time step `t : ℕ`. -/
theorem exampleHigherOrderTrajectory_invariants :
    ((∀ S, 0 ≤ exampleHigherOrderWeights S) ∧
      (∃ S, 0 < exampleHigherOrderWeights S)) ∧
      ((∑ r, exampleHigherOrderNoise r = 0) ∧
        (∀ r, exampleHigherOrderNoise r ≠ 0) ∧
        Function.Injective exampleHigherOrderNoise) ∧
      (∀ t, IsUnintegrated (exampleExternalStream t)) ∧
      ¬ IsUnintegrated
        (trackDist (1 / 2) (by norm_num) (by norm_num)
          (exampleExternalStream 0) (exampleHigherOrderTrajectory 0).1) ∧
      (∀ t : ℕ, IsUnintegrated (exampleHigherOrderTrajectory t).1) ∧
      ∀ t : ℕ, ∃ K : ℕ, ∀ k ≥ K,
        s2cTiebreakIter exampleHigherOrderWeights exampleHigherOrderNoise (-2)
          (trackDist (1 / 2) (by norm_num) (by norm_num)
            (exampleExternalStream t) (exampleHigherOrderTrajectory t).1) k =
          StdSimplex.single (exampleHigherOrderTrajectory (t + 1)).2 := by
  have hw_nonneg : ∀ S, 0 ≤ exampleHigherOrderWeights S := fun S ↦ by
    rw [exampleHigherOrderWeights_apply]
    split_ifs <;> norm_num
  refine ⟨⟨hw_nonneg, ⟨{![.void, .void]}, by simp⟩⟩,
    exampleHigherOrderNoise_spec,
    fun t ↦ by cases t <;> exact isUnintegrated_productDist _,
    ?_,
    isUnintegrated_higherOrderCER .void exampleHigherOrderWeights exampleHigherOrderNoise (-2)
      (1 / 2) (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num)
      (isUnintegrated_productDist _) ![.void, .void] exampleExternalStream,
    fun t ↦ higherOrderCER_s2cTiebreakIter_converges .void hw_nonneg
      exampleHigherOrderNoise_spec.2.2 (by norm_num)
      (1 / 2) (by norm_num) (by norm_num) (1 / 2) (by norm_num) (by norm_num)
      _ _ exampleExternalStream t⟩
  rw [isUnintegrated_iff_eq_productDist_channelMarginal]
  intro heq
  have hval := congr_arg (fun d ↦ d.weights ![ExamplePattern.house, ExamplePattern.big]) heq
  simp only [exampleExternalStream_zero, exampleHigherOrderTrajectory_zero,
    trackDist_weights_apply, productDist_weights_apply, channelMarginal_trackDist,
    channelMarginal_productDist, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    StdSimplex.weights_single] at hval
  have hhv : ExamplePattern.house ≠ ExamplePattern.void := by decide
  have hbv : ExamplePattern.big ≠ ExamplePattern.void := by decide
  simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hhv,
    Finsupp.single_eq_of_ne hbv] at hval
  norm_num at hval

/-- Multi-step concrete evaluation of `exampleHigherOrderTrajectory`:
- At `t = 1`, S2C selects the fresh conscious scenario `![.house, .big]` and C2S feedback purges
  `.void` to probability `0` on both channels, yielding
  `productDist ![single .house, single .big]`.
- At `t = 2`, after external input drops to `(void, void)`, the conscious scenario
  `![.house, .big]` persists internally while repeated-pattern C2S feedback decays `.house` on
  channel `0` and `.big` on channel `1` to probability `1 / 4` (with `.void` at `3 / 4`). -/
theorem exampleHigherOrderTrajectory_steps :
    (exampleHigherOrderTrajectory 1).2 = ![.house, .big] ∧
      (exampleHigherOrderTrajectory 1).1 =
        productDist ![StdSimplex.single .house, StdSimplex.single .big] ∧
      subsetProb (channelMarginal (exampleHigherOrderTrajectory 1).1 0) {.void} = 0 ∧
      subsetProb (channelMarginal (exampleHigherOrderTrajectory 1).1 1) {.void} = 0 ∧
      (exampleHigherOrderTrajectory 2).2 = ![.house, .big] ∧
      (channelMarginal (exampleHigherOrderTrajectory 2).1 0).weights .house = 1 / 4 ∧
      (channelMarginal (exampleHigherOrderTrajectory 2).1 1).weights .big = 1 / 4 ∧
      (channelMarginal (exampleHigherOrderTrajectory 2).1 0).weights .void = 3 / 4 ∧
      (channelMarginal (exampleHigherOrderTrajectory 2).1 1).weights .void = 3 / 4 := by
  let rVoid : Fin 2 → ExamplePattern := ![.void, .void]
  let rHB : Fin 2 → ExamplePattern := ![.house, .big]
  let xVoid : StdSimplex ℝ (Fin 2 → ExamplePattern) :=
    productDist ![StdSimplex.single .void, StdSimplex.single .void]
  let xHB : StdSimplex ℝ (Fin 2 → ExamplePattern) :=
    productDist ![StdSimplex.single .house, StdSimplex.single .big]
  let y1 : StdSimplex ℝ (Fin 2 → ExamplePattern) :=
    trackDist (1 / 2) (by norm_num) (by norm_num) xHB xVoid
  have hne_hb_vv : rHB ≠ rVoid := fun h ↦ by have := congr_fun h 0; simp [rHB, rVoid] at this
  have hxHB_weights : ∀ u : Fin 2 → ExamplePattern,
      xHB.weights u = if u = rHB then 1 else 0 := by
    intro u
    simp only [xHB, productDist_weights_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, StdSimplex.weights_single]
    rcases eq_or_ne (u 0) ExamplePattern.house with h0 | h0
    · rcases eq_or_ne (u 1) ExamplePattern.big with h1 | h1
      · have hu : u = rHB := funext fun i ↦ by fin_cases i <;> simp [rHB, h0, h1]
        simp [hu, rHB]
      · have hu : u ≠ rHB := fun h ↦ h1 (by simpa [rHB] using congr_fun h 1)
        simp [hu, h0, Finsupp.single_eq_of_ne h1]
    · have hu : u ≠ rHB := fun h ↦ h0 (by simpa [rHB] using congr_fun h 0)
      simp [hu, Finsupp.single_eq_of_ne h0]
  have hxVoid_weights : ∀ u : Fin 2 → ExamplePattern,
      xVoid.weights u = if u = rVoid then 1 else 0 := by
    intro u
    simp only [xVoid, productDist_weights_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, StdSimplex.weights_single]
    rcases eq_or_ne (u 0) ExamplePattern.void with h0 | h0
    · rcases eq_or_ne (u 1) ExamplePattern.void with h1 | h1
      · have hu : u = rVoid := funext fun i ↦ by fin_cases i <;> simp [rVoid, h0, h1]
        simp [hu, rVoid]
      · have hu : u ≠ rVoid := fun h ↦ h1 (by simpa [rVoid] using congr_fun h 1)
        simp [hu, h0, Finsupp.single_eq_of_ne h1]
    · have hu : u ≠ rVoid := fun h ↦ h0 (by simpa [rVoid] using congr_fun h 0)
      simp [hu, Finsupp.single_eq_of_ne h0]
  have hy1_weights : ∀ u : Fin 2 → ExamplePattern,
      y1.weights u = if u = rHB then 1 / 2 else if u = rVoid then 1 / 2 else 0 := by
    intro u
    rw [trackDist_weights_apply, hxHB_weights, hxVoid_weights]
    split_ifs with h1 h2
    · exfalso; exact hne_hb_vv (h1.symm.trans h2)
    · norm_num
    · norm_num
    · norm_num
  have hact1 : activeSupport y1 = {rHB, rVoid} := by
    ext u
    rw [mem_activeSupport, hy1_weights]
    split_ifs <;> norm_num <;> simp_all
  have hcard1 : (activeSupport y1).card = 2 := by rw [hact1]; exact Finset.card_pair hne_hb_vv
  have hlog2 : Real.logb 2 (1 / (1 / 2 : ℝ)) = 1 := by
    have h2 : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
    rw [h2, Real.logb_self_eq_one (by norm_num)]
  have hgrad1 : ∀ u, weightedEntropyGrad exampleHigherOrderWeights y1 u =
      if u = rVoid then 1 else 0 := by
    intro u
    rw [weightedEntropyGrad_apply, Finset.sum_filter, Finset.sum_eq_single {rVoid}]
    · simp only [exampleHigherOrderWeights_apply, rVoid, ↓reduceIte, Finset.mem_singleton,
        subsetProb_singleton, hy1_weights rVoid, hne_hb_vv.symm, hlog2]
      split_ifs <;> ring
    · intro S _ hS
      simp [exampleHigherOrderWeights_apply, rVoid, hS]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  have hsum_grad1 : ∑ s ∈ activeSupport y1,
      weightedEntropyGrad exampleHigherOrderWeights y1 s = 1 := by
    rw [hact1, Finset.sum_pair hne_hb_vv, hgrad1, hgrad1]
    simp [hne_hb_vv]
  have hgrad_ne0 :
      normalizeOn (weightedEntropyGrad exampleHigherOrderWeights y1) (activeSupport y1) ≠ 0 := by
    intro hz
    have h0 := congr_fun hz rHB
    rw [normalizeOn_of_mem _ (by simp [hact1]), hsum_grad1, hcard1, hgrad1] at h0
    simp [hne_hb_vv] at h0
  let d1 : (Fin 2 → ExamplePattern) → ℝ :=
    (-2 : ℝ) • weightedEntropyGrad exampleHigherOrderWeights y1
  have hd1_hb : d1 rHB = 0 := by simp [d1, hgrad1, hne_hb_vv]
  have hd1_vv : d1 rVoid = -2 := by simp [d1, hgrad1]
  have hchoice_y1 :
      s2cTiebreakChoice exampleHigherOrderWeights exampleHigherOrderNoise (-2) y1 = rHB := by
    refine (s2cTiebreakChoice_of_step_eq_single ?_).2
    rw [s2cTiebreakStep_of_ne_zero hgrad_ne0]
    exact modifyDist_of_pair_activeSupport (d := d1) hne_hb_vv hact1
      (by rw [hd1_vv, hd1_hb]; norm_num)
      (by rw [hy1_weights rVoid, hd1_vv, hd1_hb]; simp [hne_hb_vv.symm]; norm_num)
  have hr1 : (exampleHigherOrderTrajectory 1).2 = rHB := by
    rw [exampleHigherOrderTrajectory_succ, higherOrderCERStep_snd,
      exampleHigherOrderTrajectory_zero, exampleExternalStream_zero]
    exact hchoice_y1
  have hx1 : (exampleHigherOrderTrajectory 1).1 = xHB := by
    rw [exampleHigherOrderTrajectory_succ, higherOrderCERStep_fst,
      exampleHigherOrderTrajectory_zero, exampleExternalStream_zero]
    change c2sFeedback ExamplePattern.void (1 / 2) (by norm_num) (by norm_num) y1 rVoid
      (s2cTiebreakChoice exampleHigherOrderWeights exampleHigherOrderNoise (-2) y1) = xHB
    rw [hchoice_y1]
    simp only [y1, xHB, xVoid, c2sFeedback_trackDist_productDist]
    congr 1
    funext i
    fin_cases i
    · change channelFeedback ExamplePattern.void (1 / 2) (by norm_num) (by norm_num)
        (trackDist (1 / 2) (by norm_num) (by norm_num)
          (StdSimplex.single ExamplePattern.house) (StdSimplex.single ExamplePattern.void))
        ExamplePattern.void ExamplePattern.house = StdSimplex.single ExamplePattern.house
      ext pat
      rcases eq_or_ne pat ExamplePattern.void with rfl | hpv
      · rw [channelFeedback_weights_void_of_ne ExamplePattern.void (1 / 2) (by norm_num)
          (by norm_num) _ (by decide) (by decide), StdSimplex.weights_single,
          Finsupp.single_eq_of_ne (by decide)]
      · rcases eq_or_ne pat ExamplePattern.house with rfl | hph
        · rw [channelFeedback_weights_current_of_ne ExamplePattern.void (1 / 2) (by norm_num)
            (by norm_num) _ (by decide) (by decide), trackDist_weights_apply,
            trackDist_weights_apply]
          simp [StdSimplex.weights_single,
            Finsupp.single_eq_of_ne (by decide : ExamplePattern.void ≠ .house),
            Finsupp.single_eq_of_ne (by decide : ExamplePattern.house ≠ .void)]
        · rw [channelFeedback_weights_of_ne ExamplePattern.void (1 / 2) (by norm_num)
            (by norm_num) _ hpv hph, trackDist_weights_apply]
          simp [StdSimplex.weights_single, Finsupp.single_eq_of_ne hph,
            Finsupp.single_eq_of_ne hpv]
    · change channelFeedback ExamplePattern.void (1 / 2) (by norm_num) (by norm_num)
        (trackDist (1 / 2) (by norm_num) (by norm_num)
          (StdSimplex.single ExamplePattern.big) (StdSimplex.single ExamplePattern.void))
        ExamplePattern.void ExamplePattern.big = StdSimplex.single ExamplePattern.big
      ext pat
      rcases eq_or_ne pat ExamplePattern.void with rfl | hpv
      · rw [channelFeedback_weights_void_of_ne ExamplePattern.void (1 / 2) (by norm_num)
          (by norm_num) _ (by decide) (by decide), StdSimplex.weights_single,
          Finsupp.single_eq_of_ne (by decide)]
      · rcases eq_or_ne pat ExamplePattern.big with rfl | hpb
        · rw [channelFeedback_weights_current_of_ne ExamplePattern.void (1 / 2) (by norm_num)
            (by norm_num) _ (by decide) (by decide), trackDist_weights_apply,
            trackDist_weights_apply]
          simp [StdSimplex.weights_single,
            Finsupp.single_eq_of_ne (by decide : ExamplePattern.void ≠ .big),
            Finsupp.single_eq_of_ne (by decide : ExamplePattern.big ≠ .void)]
        · rw [channelFeedback_weights_of_ne ExamplePattern.void (1 / 2) (by norm_num)
            (by norm_num) _ hpv hpb, trackDist_weights_apply]
          simp [StdSimplex.weights_single, Finsupp.single_eq_of_ne hpb,
            Finsupp.single_eq_of_ne hpv]
  have hy2_eq_y1 :
      trackDist (1 / 2) (by norm_num) (by norm_num)
        (exampleExternalStream 1) (exampleHigherOrderTrajectory 1).1 = y1 := by
    rw [hx1]
    ext u
    simp only [exampleExternalStream_succ, y1, xVoid, trackDist_weights_apply]
    ring
  have hr2 : (exampleHigherOrderTrajectory 2).2 = rHB := by
    rw [exampleHigherOrderTrajectory_succ 1, higherOrderCERStep_snd, hy2_eq_y1, hchoice_y1]
  have hx2_marg : ∀ i : Fin 2,
      channelMarginal (exampleHigherOrderTrajectory 2).1 i =
        channelFeedback ExamplePattern.void (1 / 2) (by norm_num) (by norm_num)
          (channelMarginal y1 i) (rHB i) (rHB i) := by
    intro i
    rw [exampleHigherOrderTrajectory_succ 1, higherOrderCERStep_fst, hy2_eq_y1, hr1,
      hchoice_y1, channelMarginal_c2sFeedback]
  have hx2_0 : channelMarginal (exampleHigherOrderTrajectory 2).1 0 =
      channelFeedback ExamplePattern.void (1 / 2) (by norm_num) (by norm_num)
        (channelMarginal y1 0) ExamplePattern.house ExamplePattern.house := hx2_marg 0
  have hx2_1 : channelMarginal (exampleHigherOrderTrajectory 2).1 1 =
      channelFeedback ExamplePattern.void (1 / 2) (by norm_num) (by norm_num)
        (channelMarginal y1 1) ExamplePattern.big ExamplePattern.big := hx2_marg 1
  refine ⟨hr1, hx1, ?_, ?_, hr2, ?_, ?_, ?_, ?_⟩
  · rw [hx1, subsetProb_singleton]
    simp [xHB, Finsupp.single_eq_of_ne (by decide : ExamplePattern.void ≠ .house)]
  · rw [hx1, subsetProb_singleton]
    simp [xHB, Finsupp.single_eq_of_ne (by decide : ExamplePattern.void ≠ .big)]
  · rw [hx2_0, channelFeedback_weights_current_of_eq ExamplePattern.void (1 / 2) (by norm_num)
      (by norm_num) _ (by decide) rfl]
    simp [y1, xHB, xVoid, Finsupp.single_eq_of_ne (by decide : ExamplePattern.house ≠ .void)]
    norm_num
  · rw [hx2_1, channelFeedback_weights_current_of_eq ExamplePattern.void (1 / 2) (by norm_num)
      (by norm_num) _ (by decide) rfl]
    simp [y1, xHB, xVoid, Finsupp.single_eq_of_ne (by decide : ExamplePattern.big ≠ .void)]
    norm_num
  · rw [hx2_0, channelFeedback_weights_void_of_eq ExamplePattern.void (1 / 2) (by norm_num)
      (by norm_num) _ (by decide) rfl]
    simp [y1, xHB, xVoid, Finsupp.single_eq_of_ne (by decide : ExamplePattern.void ≠ .house),
      Finsupp.single_eq_of_ne (by decide : ExamplePattern.house ≠ .void)]
    norm_num
  · rw [hx2_1, channelFeedback_weights_void_of_eq ExamplePattern.void (1 / 2) (by norm_num)
      (by norm_num) _ (by decide) rfl]
    simp [y1, xHB, xVoid, Finsupp.single_eq_of_ne (by decide : ExamplePattern.void ≠ .big),
      Finsupp.single_eq_of_ne (by decide : ExamplePattern.big ≠ .void)]
    norm_num

end Papers.arxiv_2510_06297
