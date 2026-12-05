module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Ruderman, Denis Efimov, "Modified global finite-time quasi-continuous second-order
robust feedback control", arXiv:2512.05727 (v1), https://arxiv.org/abs/2512.05727. Original
paper copyright (c) 2025 Michael Ruderman and Denis Efimov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_05727.Unperturbed

/-!
# Statement Discrepancies, Counterexamples, and Repaired Bounds

Formalization of concrete counterexamples on the genuine closed-loop carriers and repaired formulas
for three statement discrepancies in Ruderman and Efimov (`arXiv:2512.05727v1`):

1. **Quadrant-IV convergence-time formula** (`\label{rem:5}`, `\label{eq:3:1:8}`): the printed
   expression `printedConvergenceTimeCa` omits the factor of `2` under the radical in
   `repairedConvergenceTimeCa`. Even at initial states in `regionCa γ` where the printed radicand
   `γ * x₀.1 - x₀.2 ^ 2` is strictly positive (`γ = 2`, `x₀ = (1, -1)`), evaluating `harmonicSolIV`
   at `printedConvergenceTimeCa` misses the origin
   (`erratum_rem5_positive_radicand_counterexample`); moreover, `regionCa γ` contains initial states
   (`γ = 1`, `x₀ = (1, -5 / 4)`) where the printed radicand is strictly negative while
   `repairedConvergenceTimeCa` is strictly positive and reaches the origin
   (`erratum_rem5_nonpos_radicand_counterexample`).
2. **Switching-axis exit direction** (`\label{sec:4}`, lines 348–351): on the punctured `x₁`-axis
   (`x₂ = 0`, `x₁ ≠ 0`), separation of `x'₂` from zero drives trajectories immediately into
   `quadrantC` rather than `interior quadrantU` (`erratum_sec4_axis_entry_counterexample`,
   `erratum_sec4_x1_axis_exit_not_mem_interior_quadrantU`).
3. **Auxiliary parameter range for `η`** (`\label{sec:4}`, line 437): under `\label{eq:gamma_new}`
   and `0 < D`, the identity `min (2 / 3) √(2 (γ - D - η)) = 2 / 3` need not hold on all of
   `Set.Ioo 0 (1 / 3)` (`erratum_sec4_eta_min_counterexample`), whereas restricting `η` to
   `Set.Ioo 0 (5 / 18)` guarantees `2 / 3 < √(2 (γ - D - η))` and restores the minimum identity
   (`repaired_eta_min_eq`).

## Main declarations

- `Papers.«arxiv-2512.05727».printedConvergenceTimeCa`,
  `Papers.«arxiv-2512.05727».printedConvergenceTimeCa_def`,
  `Papers.«arxiv-2512.05727».printedConvergenceTimeCa_zero`: printed quadrant-IV convergence-time
  formula and basic unfolding/origin lemmas.
- `Papers.«arxiv-2512.05727».erratum_rem5_positive_radicand_counterexample`,
  `Papers.«arxiv-2512.05727».erratum_rem5_nonpos_radicand_counterexample`: positive-radicand and
  negative-radicand counterexamples in `regionCa γ` contrasted with `repairedConvergenceTimeCa`.
- `Papers.«arxiv-2512.05727».erratum_sec4_axis_entry_counterexample`,
  `Papers.«arxiv-2512.05727».erratum_sec4_x1_axis_exit_not_mem_interior_quadrantU`: explicit and
  general unperturbed Filippov trajectories from the punctured `x₁`-axis entering `quadrantC`
  outside `interior quadrantU`.
- `Papers.«arxiv-2512.05727».erratum_sec4_eta_min_counterexample`,
  `Papers.«arxiv-2512.05727».repaired_eta_min_eq`: counterexample on `Set.Ioo 0 (1 / 3)` and
  repaired identity on `Set.Ioo 0 (5 / 18)` under the Lyapunov gain bound.

## Source correspondence

- `IFACWC26_paperA_v1.tex` (`arXiv:2512.05727v1`):
  - `\label{rem:5}`, `\label{eq:3:1:6}`, `\label{eq:3:1:8}`: `printedConvergenceTimeCa`,
    `erratum_rem5_positive_radicand_counterexample`, `erratum_rem5_nonpos_radicand_counterexample`.
  - `\label{sec:4}` (lines 348–351) and `\label{rem:4}`: `erratum_sec4_axis_entry_counterexample`,
    `erratum_sec4_x1_axis_exit_not_mem_interior_quadrantU`.
  - `\label{sec:4}` (line 437) and `\label{eq:gamma_new}`: `erratum_sec4_eta_min_counterexample`,
    `repaired_eta_min_eq`.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2512_05727

/-! ## 1. Quadrant-IV Convergence-Time Discrepancy and Repair -/

section Remark5Erratum

/-- Printed quadrant-IV convergence-time expression
$x_1(0)\,\frac{\pi - \arccos(1 - x_2^2(0)/(\gamma x_1(0)))}{\sqrt{\gamma x_1(0) - x_2^2(0)}}$,
whose denominator omits the factor of `2` present in `repairedConvergenceTimeCa`. -/
noncomputable def printedConvergenceTimeCa (γ : ℝ) (x₀ : ℝ × ℝ) : ℝ :=
  x₀.1 * (Real.pi - Real.arccos (1 - x₀.2 ^ 2 / (γ * x₀.1))) /
    Real.sqrt (γ * x₀.1 - x₀.2 ^ 2)

/-- Definitional unfolding of `Papers.«arxiv-2512.05727».printedConvergenceTimeCa`. -/
theorem printedConvergenceTimeCa_def (γ : ℝ) (x₀ : ℝ × ℝ) :
    printedConvergenceTimeCa γ x₀ =
      x₀.1 * (Real.pi - Real.arccos (1 - x₀.2 ^ 2 / (γ * x₀.1))) /
        Real.sqrt (γ * x₀.1 - x₀.2 ^ 2) := rfl

/-- `printedConvergenceTimeCa γ` vanishes at the origin. -/
@[simp, grind =]
theorem printedConvergenceTimeCa_zero (γ : ℝ) : printedConvergenceTimeCa γ 0 = 0 := by
  simp [printedConvergenceTimeCa_def]

/-- Positive-radicand counterexample for `printedConvergenceTimeCa`: at `γ = 2` and
`x₀ = (1, -1) ∈ regionCa 2`, the printed radicand `2 * x₀.1 - x₀.2 ^ 2 = 1` is strictly positive
and `printedConvergenceTimeCa 2 (1, -1) = (2 * π) / 3`, yet `harmonicSolIV 2 (1, -1)` has strictly
positive first coordinate (hence is nonzero) and fails the terminal cosine condition at
`printedConvergenceTimeCa 2 (1, -1)`, whereas `repairedConvergenceTimeCa 2 (1, -1) =
(2 * π) / (3 * √3)` drives `harmonicSolIV 2 (1, -1)` to the origin. -/
theorem erratum_rem5_positive_radicand_counterexample :
    let x₀ : ℝ × ℝ := (1, -1)
    (0 : ℝ) < 2 ∧
      x₀ ∈ regionCa 2 ∧
      0 < 2 * x₀.1 - x₀.2 ^ 2 ∧
      printedConvergenceTimeCa 2 x₀ = (2 * Real.pi) / 3 ∧
      harmonicFreq 2 x₀ = Real.sqrt 3 ∧
      harmonicPhase 2 x₀ = 4 * Real.pi / 3 ∧
      0 < (harmonicSolIV 2 x₀ (printedConvergenceTimeCa 2 x₀)).1 ∧
      harmonicSolIV 2 x₀ (printedConvergenceTimeCa 2 x₀) ≠ 0 ∧
      2 * Real.cos (harmonicFreq 2 x₀ * printedConvergenceTimeCa 2 x₀ + harmonicPhase 2 x₀) ≠ 2 ∧
      repairedConvergenceTimeCa 2 x₀ = (2 * Real.pi) / (3 * Real.sqrt 3) ∧
      harmonicSolIV 2 x₀ (repairedConvergenceTimeCa 2 x₀) = 0 := by
  intro x₀
  have hx₀ : x₀ ∈ regionCa 2 := by
    rw [mem_regionCa_iff, mem_quadrantC_iff]
    norm_num [x₀]
  have harc : Real.arccos (1 / 2) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hB : harmonicOffsetB 2 x₀ = 2 / 3 := by
    rw [harmonicOffsetB_def]
    norm_num [x₀]
  have hω : harmonicFreq 2 x₀ = Real.sqrt 3 := by
    rw [harmonicFreq_def, hB]
    norm_num
  have hφ : harmonicPhase 2 x₀ = 4 * Real.pi / 3 := by
    rw [harmonicPhase_def]
    norm_num [x₀, harc]
    ring
  have hT_print : printedConvergenceTimeCa 2 x₀ = (2 * Real.pi) / 3 := by
    rw [printedConvergenceTimeCa_def]
    norm_num [x₀, harc]
    ring
  have hT_rep : repairedConvergenceTimeCa 2 x₀ = (2 * Real.pi) / (3 * Real.sqrt 3) := by
    rw [repairedConvergenceTimeCa_def]
    norm_num [x₀, harc]
    ring
  have hsqrt3_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let θ := harmonicFreq 2 x₀ * printedConvergenceTimeCa 2 x₀ + harmonicPhase 2 x₀
  let α := (2 * Real.sqrt 3 - 2) * Real.pi / 3
  have hθ : θ = α + 2 * Real.pi := by
    dsimp only [θ, α]
    rw [hω, hT_print, hφ]
    ring
  have hα_pos : 0 < α := by
    dsimp only [α]
    nlinarith [Real.pi_pos, hsqrt3_gt]
  have hα_lt : α < Real.pi := by
    dsimp only [α]
    nlinarith [Real.pi_pos, hsqrt3_lt]
  have hcos_lt : Real.cos θ < 1 := by
    rw [hθ, Real.cos_add_two_pi, ← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hα_pos.le, hα_lt.le⟩ hα_pos
  have hfst_pos : 0 < (harmonicSolIV 2 x₀ (printedConvergenceTimeCa 2 x₀)).1 := by
    rw [harmonicSolIV_def]
    change 0 < -(2 / harmonicFreq 2 x₀ ^ 2) * Real.cos θ + harmonicOffsetB 2 x₀
    rw [hω, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hB]
    linarith
  have hsol_ne : harmonicSolIV 2 x₀ (printedConvergenceTimeCa 2 x₀) ≠ 0 := by
    intro h0
    have h1 := congrArg Prod.fst h0
    simp only [Prod.fst_zero] at h1
    linarith
  refine ⟨by norm_num, hx₀, by norm_num [x₀], hT_print, hω, hφ, hfst_pos, hsol_ne, ?_, hT_rep,
    prop1_harmonicSolIV_terminal hx₀ (by norm_num [x₀])⟩
  change 2 * Real.cos θ ≠ 2
  linarith

/-- Negative-radicand counterexample in `regionCa 1`: at `γ = 1` and `x₀ = (1, -5 / 4)` in
`regionCa 1`, the printed denominator radicand `1 * x₀.1 - x₀.2 ^ 2 = -9 / 16` is strictly negative
(outside the real domain `[0, ∞)` of the square root), whereas the repaired radicand
`2 * 1 * x₀.1 - x₀.2 ^ 2 = 7 / 16` and `repairedConvergenceTimeCa 1 (1, -5 / 4)` are strictly
positive and `harmonicSolIV 1 (1, -5 / 4)` reaches the origin at
`repairedConvergenceTimeCa 1 (1, -5 / 4)`. -/
theorem erratum_rem5_nonpos_radicand_counterexample :
    let x₀ : ℝ × ℝ := (1, -5 / 4)
    (0 : ℝ) < 1 ∧
      x₀ ∈ regionCa 1 ∧
      1 * x₀.1 - x₀.2 ^ 2 < 0 ∧
      0 < 2 * 1 * x₀.1 - x₀.2 ^ 2 ∧
      0 < repairedConvergenceTimeCa 1 x₀ ∧
      harmonicSolIV 1 x₀ (repairedConvergenceTimeCa 1 x₀) = 0 := by
  intro x₀
  have hx₀ : x₀ ∈ regionCa 1 := by
    rw [mem_regionCa_iff, mem_quadrantC_iff]
    norm_num [x₀]
  have hT_pos : 0 < repairedConvergenceTimeCa 1 x₀ := by
    rw [repairedConvergenceTimeCa_def]
    have harc : Real.arccos (1 - x₀.2 ^ 2 / (1 * |x₀.1|)) < Real.pi :=
      Real.arccos_lt_pi.mpr (by norm_num [x₀])
    exact div_pos (mul_pos (by norm_num [x₀]) (sub_pos.mpr harc))
      (Real.sqrt_pos.mpr (by norm_num [x₀]))
  exact ⟨by norm_num, hx₀, by norm_num [x₀], by norm_num [x₀], hT_pos,
    prop1_harmonicSolIV_terminal hx₀ (by norm_num [x₀])⟩

end Remark5Erratum

/-! ## 2. Switching-Axis Exit Direction Discrepancy -/

section AxisEntryErratum

/-- Explicit counterexample to entry into `interior quadrantU` from the `x₁`-axis: for `D = 1`,
`γ = 2` (`0 < D < γ`), zero disturbance `d = 0` (`IsBoundedMeasurableDisturbance 1 0`), and initial
state `x₀ = (1, 0) ∈ switchingAxes \ {0}` with `x₀.2 = 0`, the closed-loop trajectory
`unperturbedSol 2 (1, 0)` solves `IsModifiedQCSol 2 0` from `(1, 0)` and lies in `quadrantC` (hence
outside `interior quadrantU`) for every `t ∈ Set.Ioo 0 (repairedConvergenceTimeCa 2 (1, 0))`. -/
theorem erratum_sec4_axis_entry_counterexample :
    let x₀ : ℝ × ℝ := (1, 0)
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧
      IsBoundedMeasurableDisturbance 1 0 ∧
      x₀ ∈ quadrantU ∧ x₀ ∈ switchingAxes ∧ x₀ ≠ 0 ∧ x₀.2 = 0 ∧
      IsModifiedQCSol 2 0 (unperturbedSol 2 x₀) ∧
      unperturbedSol 2 x₀ 0 = x₀ ∧
      0 < repairedConvergenceTimeCa 2 x₀ ∧
      ∀ t ∈ Set.Ioo 0 (repairedConvergenceTimeCa 2 x₀),
        unperturbedSol 2 x₀ t ∈ quadrantC ∧
          unperturbedSol 2 x₀ t ∉ interior quadrantU := by
  intro x₀
  have hxU : x₀ ∈ quadrantU := by
    rw [mem_quadrantU_iff]
    norm_num [x₀]
  have hxSw : x₀ ∈ switchingAxes := mem_switchingAxes_iff.mpr (Or.inr rfl)
  have hx0 : x₀ ≠ 0 := by simp [x₀]
  have hconv := unperturbed_finite_time_convergence (γ := 2) zero_lt_two (Or.inl hxU)
  have hT_pos : 0 < repairedConvergenceTimeCa 2 x₀ := by
    rw [repairedConvergenceTimeCa_fst_zero zero_lt_two one_ne_zero]
    exact mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num))
  have hTU : transientTimeU 2 x₀ = 0 := by
    rw [transientTimeU_def]
    norm_num [x₀]
  have hTC : unperturbedConvergenceTime 2 x₀ = repairedConvergenceTimeCa 2 x₀ := by
    rw [unperturbedConvergenceTime_def, ite_eq_right hx0, ite_eq_left (mem_quadrantU_iff.mp hxU)]
    dsimp only
    rw [ite_eq_left (by norm_num [x₀] : 0 ≤ x₀.1 ∧ 0 ≤ x₀.2), hTU, zero_add, quadrantISol_zero]
  refine ⟨one_pos, one_lt_two, isBoundedMeasurableDisturbance_zero zero_le_one, hxU, hxSw, hx0, rfl,
    hconv.2.2.1, hconv.2.1, hT_pos, fun t ht ↦ ?_⟩
  have hCa := (unperturbedSol_mem_regionCa_after_transientTime (γ := 2) zero_lt_two hxU hx0).2 t
    (by rwa [hTU, hTC])
  have hC : unperturbedSol 2 x₀ t ∈ quadrantC := regionCa_subset_quadrantC 2 hCa
  exact ⟨hC, fun hint ↦
    disjoint_quadrantU_quadrantC.notMem_of_mem_right hC (interior_subset hint)⟩

/-- General connection with `instantaneous_exit_from_x1_axis`: for any `0 < γ`, every global
unperturbed Filippov solution `x` starting on the punctured `x₁`-axis (`(x 0).1 ≠ 0`, `(x 0).2 = 0`)
starts in `quadrantU ∩ (switchingAxes \ {0})` yet immediately enters `quadrantC` and stays outside
`interior quadrantU` throughout `(0, T)` for some `T > 0`. -/
theorem erratum_sec4_x1_axis_exit_not_mem_interior_quadrantU {γ : ℝ} (hγ : 0 < γ)
    {x : ℝ → ℝ × ℝ} (hx : IsModifiedQCSol γ 0 x) (hx1 : (x 0).1 ≠ 0) (hx2 : (x 0).2 = 0) :
    x 0 ∈ quadrantU ∧ x 0 ∈ switchingAxes ∧ x 0 ≠ 0 ∧
      ∃ T > 0, ∀ t ∈ Set.Ioo 0 T, x t ∈ quadrantC ∧ x t ∉ interior quadrantU := by
  have hU : x 0 ∈ quadrantU := by rw [mem_quadrantU_iff, hx2, mul_zero]
  have hSw : x 0 ∈ switchingAxes := mem_switchingAxes_iff.mpr (Or.inr hx2)
  have hne : x 0 ≠ 0 := fun h0 ↦ hx1 (by simp [h0])
  obtain ⟨T, hT, hC⟩ := instantaneous_exit_from_x1_axis hγ hx hx1 hx2
  refine ⟨hU, hSw, hne, T, hT, fun t ht ↦ ⟨hC t ht, fun hint ↦ ?_⟩⟩
  exact disjoint_quadrantU_quadrantC.notMem_of_mem_right (hC t ht) (interior_subset hint)

end AxisEntryErratum

/-! ## 3. Lyapunov Parameter `η`-Interval Discrepancy and Repair -/

section EtaMinErratum

private lemma sq_two_mul_sqrt_two_mul_rpow_three_halves {D : ℝ} (hD : 0 ≤ D) :
    (2 * Real.sqrt 2 * D ^ (3 / 2 : ℝ)) ^ 2 = 8 * D ^ 3 := by
  have hrpow : (D ^ (3 / 2 : ℝ)) ^ 2 = D ^ 3 := by
    rw [← Real.rpow_natCast (D ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hD,
      show (3 / 2 : ℝ) * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc (2 * Real.sqrt 2 * D ^ (3 / 2 : ℝ)) ^ 2
      = 4 * Real.sqrt 2 ^ 2 * (D ^ (3 / 2 : ℝ)) ^ 2 := by ring
    _ = 4 * 2 * D ^ 3 := by rw [Real.sq_sqrt zero_le_two, hrpow]
    _ = 8 * D ^ 3 := by ring

/-- Counterexample to the identity `min (2 / 3) √(2 (γ - D - η)) = 2 / 3` over `η ∈ (0, 1 / 3)`:
at `D = 1 / 1000`, `γ = 13 / 25`, and `η = 3 / 10`, the parameters satisfy `0 < D`,
`2 * √2 * D ^ (3 / 2) + D + 1 / 2 < γ`, `η ∈ Set.Ioo 0 (1 / 3)`, and `0 < γ - D - η`, yet
`√(2 * (γ - D - η)) < 2 / 3` and `min (2 / 3) √(2 * (γ - D - η)) ≠ 2 / 3`. -/
theorem erratum_sec4_eta_min_counterexample :
    let D : ℝ := 1 / 1000
    let γ : ℝ := 13 / 25
    let η : ℝ := 3 / 10
    0 < D ∧
      2 * Real.sqrt 2 * D ^ (3 / 2 : ℝ) + D + 1 / 2 < γ ∧
      η ∈ Set.Ioo 0 (1 / 3 : ℝ) ∧
      0 < γ - D - η ∧
      Real.sqrt (2 * (γ - D - η)) < 2 / 3 ∧
      min (2 / 3 : ℝ) (Real.sqrt (2 * (γ - D - η))) ≠ 2 / 3 := by
  intro D γ η
  have hD_nn : 0 ≤ D := by norm_num [D]
  have hsq := sq_two_mul_sqrt_two_mul_rpow_three_halves hD_nn
  have hnn : 0 ≤ 2 * Real.sqrt 2 * D ^ (3 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg 2)) (Real.rpow_nonneg hD_nn _)
  have hterm_lt : 2 * Real.sqrt 2 * D ^ (3 / 2 : ℝ) < 19 / 1000 := by
    have hsq_lt : (2 * Real.sqrt 2 * D ^ (3 / 2 : ℝ)) ^ 2 < (19 / 1000 : ℝ) ^ 2 := by
      rw [hsq]
      norm_num [D]
    nlinarith
  have hγ_gt : 2 * Real.sqrt 2 * D ^ (3 / 2 : ℝ) + D + 1 / 2 < γ := by
    dsimp only [D, γ] at hterm_lt ⊢
    linarith
  have hsqrt_lt : Real.sqrt (2 * (γ - D - η)) < 2 / 3 := by
    rw [show (2 / 3 : ℝ) = Real.sqrt ((2 / 3 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num [D, γ, η]) (by norm_num [D, γ, η])
  refine ⟨by norm_num [D], hγ_gt, by norm_num [η], by norm_num [D, γ, η], hsqrt_lt, ?_⟩
  rw [min_eq_right hsqrt_lt.le]
  exact hsqrt_lt.ne

/-- Repaired upper bound on `η`: for every `D ≥ 0`, `γ > 2 * √2 * D ^ (3 / 2) + D + 1 / 2`, and
`η ∈ Set.Ioo 0 (5 / 18)`, one has `2 / 3 < √(2 * (γ - D - η))` and hence
`min (2 / 3) √(2 * (γ - D - η)) = 2 / 3`. -/
theorem repaired_eta_min_eq {D γ η : ℝ} (hD : 0 ≤ D)
    (hγ : 2 * Real.sqrt 2 * D ^ (3 / 2 : ℝ) + D + 1 / 2 < γ)
    (hη : η ∈ Set.Ioo 0 (5 / 18 : ℝ)) :
    2 / 3 < Real.sqrt (2 * (γ - D - η)) ∧
      min (2 / 3 : ℝ) (Real.sqrt (2 * (γ - D - η))) = 2 / 3 := by
  have hterm_nn : 0 ≤ 2 * Real.sqrt 2 * D ^ (3 / 2 : ℝ) :=
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg 2)) (Real.rpow_nonneg hD _)
  have hsq_lt : (2 / 3 : ℝ) ^ 2 < 2 * (γ - D - η) := by
    linarith [hη.2]
  have hlt : 2 / 3 < Real.sqrt (2 * (γ - D - η)) := by
    rw [show (2 / 3 : ℝ) = Real.sqrt ((2 / 3 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by positivity) hsq_lt
  exact ⟨hlt, min_eq_left hlt.le⟩

end EtaMinErratum

end Papers.arxiv_2512_05727
