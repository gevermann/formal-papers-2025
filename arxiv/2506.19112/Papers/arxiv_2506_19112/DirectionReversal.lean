module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rom Levy, Ari Dantus, Zitao Yu, Yizhar Or,
   "Analysis and experiments of the dissipative Twistcar: direction reversal and asymptotic
   approximations", arXiv:2506.19112 (v3), https://arxiv.org/abs/2506.19112. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19112.Defs

/-!
# Direction-Reversal Criterion and Parameter Analysis for the Dissipative Twistcar

This module formalizes the asymptotic steady-state mean velocity `b₁`, the direction-reversal
criterion `ξ` under `β₂ = 1 / 2` (Section IV-A, Eqs. (30)–(31)), the independence of `ξ` from
the viscous rolling dissipation coefficient `c` and rear wheel half-track `d` (matching the
non-dissipative threshold), and the rigorous sign proofs across all simulation (Section III,
Eq. (15) and Fig. 3) and experimental robot configurations (Section V, Table I). All results
are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2506_19112

public section

noncomputable section

/-! ## Steady-State Mean Speed `b₁` and Direction-Reversal Criterion `ξ` (Eqs. (30)–(31)) -/

/-- Second-order steady-state mean nondimensional speed coefficient `b₁` under symmetric steering
input `φ(t) = ε cos(ω t)` (Section IV-A, Eq. (30)). -/
def steadyMeanSpeedCoeff (np : NondimParams) (ω : ℝ) : ℝ :=
  np.α * ω ^ 2 *
    (np.α * np.κ * ((np.β₂ - 2) * np.β₂ + np.η₂) +
      np.κ * (np.α + np.β₂ - 1) + np.α * np.β₁ - np.β₁ ^ 2 - np.η₁) /
    (6 * (np.α + 1) ^ 2)

theorem steadyMeanSpeedCoeff_def (np : NondimParams) (ω : ℝ) :
    steadyMeanSpeedCoeff np ω =
      np.α * ω ^ 2 *
        (np.α * np.κ * ((np.β₂ - 2) * np.β₂ + np.η₂) +
          np.κ * (np.α + np.β₂ - 1) + np.α * np.β₁ - np.β₁ ^ 2 - np.η₁) /
        (6 * (np.α + 1) ^ 2) := by
  unfold steadyMeanSpeedCoeff
  rfl

/-- Leading-order asymptotic steady-state mean nondimensional velocity `v̄ ≈ ε² b₁`
(Section IV-A, Eqs. (29)–(30)). -/
def steadyMeanSpeedApprox (np : NondimParams) (ε ω : ℝ) : ℝ :=
  ε ^ 2 * steadyMeanSpeedCoeff np ω

theorem steadyMeanSpeedApprox_def (np : NondimParams) (ε ω : ℝ) :
    steadyMeanSpeedApprox np ε ω = ε ^ 2 * steadyMeanSpeedCoeff np ω := by
  unfold steadyMeanSpeedApprox
  rfl

/-- Direction-reversal parameter `ξ` under the symmetric link-2 CoM condition `β₂ = 1 / 2`
(Section IV-A, Eq. (31)). -/
def directionReversalParam (np : NondimParams) : ℝ :=
  4 * np.β₁ * (np.α - np.β₁) - 4 * np.η₁ - np.κ * (2 - np.α) + 4 * np.α * np.η₂ * np.κ

theorem directionReversalParam_def (np : NondimParams) :
    directionReversalParam np =
      4 * np.β₁ * (np.α - np.β₁) - 4 * np.η₁ - np.κ * (2 - np.α) + 4 * np.α * np.η₂ * np.κ := by
  unfold directionReversalParam
  rfl

private lemma steadyMeanSpeedCoeff_eq_sq_mul_one (np : NondimParams) (ω : ℝ) :
    steadyMeanSpeedCoeff np ω = ω ^ 2 * steadyMeanSpeedCoeff np 1 := by
  rw [steadyMeanSpeedCoeff_def, steadyMeanSpeedCoeff_def]
  ring

/-- When `β₂ = 1 / 2`, the steady-state mean speed coefficient `b₁` factors as a positive-definite
prefactor times `ξ` (Section IV-A, Eqs. (30)–(31)). -/
theorem steadyMeanSpeedCoeff_eq_of_beta2_half (np : NondimParams) (ω : ℝ)
    (hβ₂ : np.β₂ = 1 / 2) :
    steadyMeanSpeedCoeff np ω =
      np.α * ω ^ 2 / (24 * (np.α + 1) ^ 2) * directionReversalParam np := by
  rw [steadyMeanSpeedCoeff_def, directionReversalParam_def, hβ₂,
    ← mul_div_mul_right _ _ (by norm_num : (4 : ℝ) ≠ 0)]
  have hnum : np.α * ω ^ 2 *
      (np.α * np.κ * ((1 / 2 - 2) * (1 / 2) + np.η₂) +
        np.κ * (np.α + 1 / 2 - 1) + np.α * np.β₁ - np.β₁ ^ 2 - np.η₁) * 4 =
      np.α * ω ^ 2 *
        (4 * np.β₁ * (np.α - np.β₁) - 4 * np.η₁ - np.κ * (2 - np.α) +
          4 * np.α * np.η₂ * np.κ) := by
    ring
  have hden : 6 * (np.α + 1) ^ 2 * 4 = 24 * (np.α + 1) ^ 2 := by ring
  rw [hnum, hden, div_mul_eq_mul_div]

private lemma speed_prefactor_pos {α ω : ℝ} (hα : 0 < α) (hω : ω ≠ 0) :
    0 < α * ω ^ 2 / (24 * (α + 1) ^ 2) := by
  have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  have hden : 0 < 24 * (α + 1) ^ 2 := by positivity
  exact div_pos (mul_pos hα hω2) hden

private lemma mul_neg_iff_right_of_pos {a b : ℝ} (ha : 0 < a) : a * b < 0 ↔ b < 0 := by
  constructor
  · intro hab
    nlinarith
  · intro hb
    nlinarith

/-- Under `0 < α`, `ω ≠ 0`, and `β₂ = 1 / 2`, forward steady-state motion (`0 < b₁`) is equivalent
to `0 < ξ` (Section IV-A, Eq. (31)). -/
theorem steadyMeanSpeedCoeff_pos_iff (np : NondimParams) (ω : ℝ)
    (hα : 0 < np.α) (hω : ω ≠ 0) (hβ₂ : np.β₂ = 1 / 2) :
    0 < steadyMeanSpeedCoeff np ω ↔ 0 < directionReversalParam np := by
  rw [steadyMeanSpeedCoeff_eq_of_beta2_half np ω hβ₂]
  exact mul_pos_iff_of_pos_left (speed_prefactor_pos hα hω)

/-- Under `0 < α`, `ω ≠ 0`, and `β₂ = 1 / 2`, backward steady-state motion (`b₁ < 0`) is
equivalent to `ξ < 0` (Section IV-A, Eq. (31)). -/
theorem steadyMeanSpeedCoeff_neg_iff (np : NondimParams) (ω : ℝ)
    (hα : 0 < np.α) (hω : ω ≠ 0) (hβ₂ : np.β₂ = 1 / 2) :
    steadyMeanSpeedCoeff np ω < 0 ↔ directionReversalParam np < 0 := by
  rw [steadyMeanSpeedCoeff_eq_of_beta2_half np ω hβ₂]
  exact mul_neg_iff_right_of_pos (speed_prefactor_pos hα hω)

/-- Under `0 < α`, `ω ≠ 0`, and `β₂ = 1 / 2`, zero steady-state mean drift (`b₁ = 0`) is
equivalent to the direction-reversal boundary `ξ = 0`. -/
theorem steadyMeanSpeedCoeff_eq_zero_iff (np : NondimParams) (ω : ℝ)
    (hα : 0 < np.α) (hω : ω ≠ 0) (hβ₂ : np.β₂ = 1 / 2) :
    steadyMeanSpeedCoeff np ω = 0 ↔ directionReversalParam np = 0 := by
  rw [steadyMeanSpeedCoeff_eq_of_beta2_half np ω hβ₂, mul_eq_zero]
  exact or_iff_right (ne_of_gt (speed_prefactor_pos hα hω))

/-- Under `0 < α`, `ε ≠ 0`, `ω ≠ 0`, and `β₂ = 1 / 2`, `0 < ε² b₁ ↔ 0 < ξ`. -/
theorem steadyMeanSpeedApprox_pos_iff (np : NondimParams) (ε ω : ℝ)
    (hα : 0 < np.α) (hε : ε ≠ 0) (hω : ω ≠ 0) (hβ₂ : np.β₂ = 1 / 2) :
    0 < steadyMeanSpeedApprox np ε ω ↔ 0 < directionReversalParam np := by
  rw [steadyMeanSpeedApprox_def, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hε)]
  exact steadyMeanSpeedCoeff_pos_iff np ω hα hω hβ₂

/-- Under `0 < α`, `ε ≠ 0`, `ω ≠ 0`, and `β₂ = 1 / 2`, `ε² b₁ < 0 ↔ ξ < 0`. -/
theorem steadyMeanSpeedApprox_neg_iff (np : NondimParams) (ε ω : ℝ)
    (hα : 0 < np.α) (hε : ε ≠ 0) (hω : ω ≠ 0) (hβ₂ : np.β₂ = 1 / 2) :
    steadyMeanSpeedApprox np ε ω < 0 ↔ directionReversalParam np < 0 := by
  rw [steadyMeanSpeedApprox_def, mul_neg_iff_right_of_pos (sq_pos_of_ne_zero hε)]
  exact steadyMeanSpeedCoeff_neg_iff np ω hα hω hβ₂

/-- Simplified direction-reversal parameter `ξ` when link 2 is a slender rod (`η₂ = 1 / 12`). -/
theorem directionReversalParam_slenderLink2 (np : NondimParams) (hη₂ : np.η₂ = 1 / 12) :
    directionReversalParam np =
      4 * np.β₁ * (np.α - np.β₁) - 4 * np.η₁ - 2 * np.κ * (3 - 2 * np.α) / 3 := by
  rw [directionReversalParam_def, hη₂]
  ring

/-- The direction-reversal parameter `ξ` under `toNondimExact` is completely independent of the
viscous rolling dissipation coefficient `c` and rear wheel half-track `d`, so under `β₂ = 1 / 2`
the dissipative Twistcar shares the exact direction-reversal threshold of the non-dissipative
model of Halvani & Or (2022) (Section IV-A, line 339). -/
theorem directionReversalParam_indep_dissipation (p : TwistcarParams) (c' d' : ℝ) :
    directionReversalParam ({ p with c := c', d := d' }.toNondimExact) =
      directionReversalParam p.toNondimExact := by
  simp only [directionReversalParam_def, TwistcarParams.toNondimExact_def,
    TwistcarParams.mergedM1_def, TwistcarParams.mergedB1Exact_def,
    TwistcarParams.mergedJ1Exact_def]

/-- The printed-merge direction-reversal parameter `ξ` is likewise independent of `c` and `d`. -/
theorem directionReversalParam_toNondimPrinted_indep_dissipation
    (p : TwistcarParams) (c' d' : ℝ) :
    directionReversalParam ({ p with c := c', d := d' }.toNondimPrinted) =
      directionReversalParam p.toNondimPrinted := by
  simp only [directionReversalParam_def, TwistcarParams.toNondimPrinted_def,
    TwistcarParams.mergedM1_def, TwistcarParams.mergedJ1Printed_def]

/-- The nondimensional steady-state mean speed coefficient `b₁` is independent of the rear wheel
half-track `d` (equivalently `σ = d / l₁` drops out of `b₁` in Eq. (30)). -/
theorem steadyMeanSpeedCoeff_indep_wheelSpacing (p : TwistcarParams) (d' ω : ℝ) :
    steadyMeanSpeedCoeff ({ p with d := d' }.toNondimExact) ω =
      steadyMeanSpeedCoeff p.toNondimExact ω := by
  simp only [steadyMeanSpeedCoeff_def, TwistcarParams.toNondimExact_def,
    TwistcarParams.mergedM1_def, TwistcarParams.mergedB1Exact_def,
    TwistcarParams.mergedJ1Exact_def]

/-- At fixed dimensional steering frequency `ω_dim`, the nondimensional frequency is
`ω̃ = ω_dim * t_c = ω_dim * (m₁ + m₀) / c` (Section IV, line 294), so changing the viscous
dissipation coefficient from `p.c` to `c'` scales `b₁(ω̃)` by `(p.c / c')²` (while preserving
its sign when `p.c ≠ 0` and `c' ≠ 0`). -/
theorem steadyMeanSpeedCoeff_dissipation_scaling (p : TwistcarParams) (c' ω_dim : ℝ)
    (hc : p.c ≠ 0) (hc' : c' ≠ 0) :
    let p' : TwistcarParams := { p with c := c' }
    steadyMeanSpeedCoeff p'.toNondimExact (ω_dim * p'.charTime) =
      (p.c / c') ^ 2 * steadyMeanSpeedCoeff p.toNondimExact (ω_dim * p.charTime) := by
  dsimp only
  have hnd : ({ p with c := c' } : TwistcarParams).toNondimExact = p.toNondimExact := by
    simp only [TwistcarParams.toNondimExact_def, TwistcarParams.mergedM1_def,
      TwistcarParams.mergedB1Exact_def, TwistcarParams.mergedJ1Exact_def]
  rw [hnd, steadyMeanSpeedCoeff_eq_sq_mul_one p.toNondimExact,
    steadyMeanSpeedCoeff_eq_sq_mul_one p.toNondimExact (ω_dim * p.charTime)]
  simp only [TwistcarParams.charTime_def, TwistcarParams.mergedM1_def]
  field_simp [hc, hc']

/-! ## Direction Reversal via Point-Mass Addition in Simulation (Section III, Eq. (15) & Fig. 3) -/

/-- The baseline simulation parameters in Section III, Eq. (15) satisfy physical admissibility. -/
theorem simParamsBaseline_valid : simParamsBaseline.Valid := by
  rw [TwistcarParams.valid_def, simParamsBaseline_def]
  norm_num

/-- Exact nondimensional parameters for `simParamsBaseline` (Eq. (15)). -/
theorem simParamsBaseline_toNondimExact :
    simParamsBaseline.toNondimExact =
      { α := 1 / 3, σ := 1 / 6, κ := 3 / 10, β₁ := 1 / 2, β₂ := 1 / 2,
        η₁ := 1 / 12, η₂ := 1 / 12 } := by
  rw [TwistcarParams.toNondimExact_def, TwistcarParams.mergedM1_def,
    TwistcarParams.mergedB1Exact_def, TwistcarParams.mergedJ1Exact_def, simParamsBaseline_def]
  congr 1 <;> norm_num

/-- Exact value `ξ = -17 / 15` for the baseline simulation parameters (Eq. (15)). -/
theorem simParamsBaseline_reversal_eq :
    directionReversalParam simParamsBaseline.toNondimExact = -17 / 15 := by
  rw [simParamsBaseline_toNondimExact, directionReversalParam_def]
  norm_num

/-- Backward steady-state motion (`ξ < 0`) for the baseline simulation parameters (Eq. (15)). -/
theorem simParamsBaseline_reversal_neg :
    directionReversalParam simParamsBaseline.toNondimExact < 0 := by
  rw [simParamsBaseline_reversal_eq]
  norm_num

/-- Negative steady-state mean speed coefficient `b₁ < 0` at the nondimensional simulation
frequency `ω̃ = ω_dim * t_c = 15 * 2 = 30` for `simParamsBaseline` (Eqs. (14)–(15), §4). -/
theorem simParamsBaseline_meanSpeed_neg :
    steadyMeanSpeedCoeff simParamsBaseline.toNondimExact
      (simSteeringInput.ω * simParamsBaseline.charTime) < 0 := by
  rw [simParamsBaseline_toNondimExact, steadyMeanSpeedCoeff_def, simSteeringInput_def,
    TwistcarParams.charTime_def, TwistcarParams.mergedM1_def, simParamsBaseline_def]
  norm_num

/-- Physical admissibility of `simParamsWithMass m₀` for any `0 ≤ m₀` (Section III, Fig. 3). -/
theorem simParamsWithMass_valid (m₀ : ℝ) (hm₀ : 0 ≤ m₀) :
    (simParamsWithMass m₀).Valid := by
  rw [TwistcarParams.valid_def, simParamsWithMass_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, hm₀,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Physical admissibility of `simParamsWithMass 0` (`l₂ = 0.2`, `m₀ = 0`). -/
theorem simParamsWithMass_zero_valid : (simParamsWithMass 0).Valid :=
  simParamsWithMass_valid 0 le_rfl

/-- Closed-form expression `ξ(m₀) = (m₀ - 1) / (3 (1 + m₀))` for `simParamsWithMass m₀`
(`0 ≤ m₀`), showing exact direction reversal across the critical point mass `m₀ = 1`
(Section III, Fig. 3). -/
theorem simParamsWithMass_reversal_eq (m₀ : ℝ) (hm₀ : 0 ≤ m₀) :
    directionReversalParam (simParamsWithMass m₀).toNondimExact =
      (m₀ - 1) / (3 * (1 + m₀)) := by
  have h1 : 1 + m₀ ≠ 0 := by linarith
  rw [directionReversalParam_def, TwistcarParams.toNondimExact_def,
    TwistcarParams.mergedM1_def, TwistcarParams.mergedB1Exact_def,
    TwistcarParams.mergedJ1Exact_def, simParamsWithMass_def]
  dsimp
  field_simp [h1]
  ring

/-- Without the added point mass (`m₀ = 0`, `l₂ = 0.2`), `ξ = -1 / 3 < 0` and the simulated
vehicle moves backward (Section III, Fig. 3). -/
theorem simParamsWithMass_zero_reversal_neg :
    directionReversalParam (simParamsWithMass 0).toNondimExact < 0 := by
  rw [simParamsWithMass_reversal_eq 0 le_rfl]
  norm_num

/-- Negative steady-state mean speed coefficient `b₁ < 0` at the nondimensional simulation
frequency `ω̃ = ω_dim * t_c = 15 * 2 = 30` for `simParamsWithMass 0`. -/
theorem simParamsWithMass_zero_meanSpeed_neg :
    steadyMeanSpeedCoeff (simParamsWithMass 0).toNondimExact
      (simSteeringInput.ω * (simParamsWithMass 0).charTime) < 0 := by
  have hα : 0 < (simParamsWithMass 0).toNondimExact.α := by
    rw [TwistcarParams.toNondimExact_def, simParamsWithMass_def]
    norm_num
  have hβ₂ : (simParamsWithMass 0).toNondimExact.β₂ = 1 / 2 := by
    rw [TwistcarParams.toNondimExact_def, simParamsWithMass_def]
    norm_num
  have hω : simSteeringInput.ω * (simParamsWithMass 0).charTime ≠ 0 := by
    rw [simSteeringInput_def, TwistcarParams.charTime_def, TwistcarParams.mergedM1_def,
      simParamsWithMass_def]
    norm_num
  exact (steadyMeanSpeedCoeff_neg_iff _ _ hα hω hβ₂).mpr
    simParamsWithMass_zero_reversal_neg

/-- Exact sign threshold `0 < ξ(m₀) ↔ 1 < m₀` for `simParamsWithMass m₀` (`0 ≤ m₀`). -/
theorem simParamsWithMass_reversal_threshold (m₀ : ℝ) (hm₀ : 0 ≤ m₀) :
    0 < directionReversalParam (simParamsWithMass m₀).toNondimExact ↔ 1 < m₀ := by
  rw [simParamsWithMass_reversal_eq m₀ hm₀]
  have hden : 0 < 3 * (1 + m₀) := by linarith
  rw [div_pos_iff_of_pos_right hden]
  constructor <;> intro h <;> linarith

/-- Backward-motion threshold `ξ(m₀) < 0 ↔ m₀ < 1` for `simParamsWithMass m₀` (`0 ≤ m₀`). -/
theorem simParamsWithMass_reversal_neg_iff (m₀ : ℝ) (hm₀ : 0 ≤ m₀) :
    directionReversalParam (simParamsWithMass m₀).toNondimExact < 0 ↔ m₀ < 1 := by
  rw [simParamsWithMass_reversal_eq m₀ hm₀]
  have hden : 0 < 3 * (1 + m₀) := by linarith
  rw [div_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
  · intro h
    right
    exact ⟨by linarith, hden⟩

/-- For any point mass `1 < m₀` (in particular `m₀ = 2` in Fig. 3), `0 < ξ` and `0 < b₁` at
the nondimensional simulation frequency `ω̃ = ω_dim * t_c = 30 (1 + m₀)`, proving forward
steady-state motion after adding the point mass. -/
theorem simParamsWithMass_reversal_pos_of_gt_one (m₀ : ℝ) (hm₀ : 1 < m₀) :
    0 < directionReversalParam (simParamsWithMass m₀).toNondimExact :=
  (simParamsWithMass_reversal_threshold m₀ (by linarith)).mpr hm₀

/-- Positive steady-state mean speed coefficient `0 < b₁` at the nondimensional simulation
frequency `ω̃ = ω_dim * t_c = 30 (1 + m₀)` for any `1 < m₀`. -/
theorem simParamsWithMass_meanSpeed_pos_of_gt_one (m₀ : ℝ) (hm₀ : 1 < m₀) :
    0 < steadyMeanSpeedCoeff (simParamsWithMass m₀).toNondimExact
      (simSteeringInput.ω * (simParamsWithMass m₀).charTime) := by
  have hα : 0 < (simParamsWithMass m₀).toNondimExact.α := by
    rw [TwistcarParams.toNondimExact_def, simParamsWithMass_def]
    norm_num
  have hβ₂ : (simParamsWithMass m₀).toNondimExact.β₂ = 1 / 2 := by
    rw [TwistcarParams.toNondimExact_def, simParamsWithMass_def]
    norm_num
  have hω : simSteeringInput.ω * (simParamsWithMass m₀).charTime ≠ 0 := by
    rw [simSteeringInput_def, TwistcarParams.charTime_def, TwistcarParams.mergedM1_def,
      simParamsWithMass_def]
    dsimp only
    positivity
  exact (steadyMeanSpeedCoeff_pos_iff _ _ hα hω hβ₂).mpr
    (simParamsWithMass_reversal_pos_of_gt_one m₀ hm₀)

/-- Physical admissibility and positive direction reversal (`ξ = 1 / 9 > 0`, `0 < b₁` at
`ω̃ = 15 * 6 = 90`) for the added point mass `m₀ = 2` plotted in Section III, Fig. 3. -/
theorem simParamsWithMass_two_reversal_pos :
    (simParamsWithMass 2).Valid ∧
      0 < directionReversalParam (simParamsWithMass 2).toNondimExact ∧
      0 < steadyMeanSpeedCoeff (simParamsWithMass 2).toNondimExact
        (simSteeringInput.ω * (simParamsWithMass 2).charTime) :=
  ⟨simParamsWithMass_valid 2 (by norm_num),
    simParamsWithMass_reversal_pos_of_gt_one 2 (by norm_num),
    simParamsWithMass_meanSpeed_pos_of_gt_one 2 (by norm_num)⟩

/-- Under the printed Eq. (24) merge rule (without shifting `b₁` or using the reduced-mass
Steiner term), `simParamsWithMass 2` yields `ξ = -5 / 27 < 0`, falsely predicting backward
motion instead of the forward direction reversal (`ξ = 1 / 9 > 0`) in Fig. 3. -/
theorem simParamsWithMass_two_printed_reversal_neg :
    directionReversalParam (simParamsWithMass 2).toNondimPrinted = -5 / 27 ∧
      directionReversalParam (simParamsWithMass 2).toNondimPrinted < 0 := by
  have hval : directionReversalParam (simParamsWithMass 2).toNondimPrinted = -5 / 27 := by
    simp only [directionReversalParam_def, TwistcarParams.toNondimPrinted_def,
      TwistcarParams.mergedM1_def, TwistcarParams.mergedJ1Printed_def, simParamsWithMass_def]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-! ## Experimental Robot Configurations from Table I (Section V, lines 381–383, 404–464) -/

/-- Physical admissibility of `nominalRobotParams c d` (Table I) for `0 < c` and `0 ≤ d`. -/
theorem nominalRobotParams_valid (c d : ℝ) (hc : 0 < c) (hd : 0 ≤ d) :
    (nominalRobotParams c d).Valid := by
  rw [TwistcarParams.valid_def, nominalRobotParams_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, le_rfl,
    by norm_num, by norm_num, hd, hc⟩

/-- Physical admissibility of `backwardConfigParams c d` (Table I) for `0 < c` and `0 ≤ d`. -/
theorem backwardConfigParams_valid (c d : ℝ) (hc : 0 < c) (hd : 0 ≤ d) :
    (backwardConfigParams c d).Valid := by
  rw [TwistcarParams.valid_def, backwardConfigParams_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, le_rfl,
    by norm_num, by norm_num, hd, hc⟩

/-- Physical admissibility of `forwardConfigParams c d` (Table I) for `0 < c` and `0 ≤ d`. -/
theorem forwardConfigParams_valid (c d : ℝ) (hc : 0 < c) (hd : 0 ≤ d) :
    (forwardConfigParams c d).Valid := by
  rw [TwistcarParams.valid_def, forwardConfigParams_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, le_rfl,
    by norm_num, by norm_num, hd, hc⟩

/-- The `Nominal Robot` configuration (Table I) has `ξ < 0` for all `c, d`, confirming
backward motion (Section V-B). -/
theorem nominalRobot_reversal_neg (c d : ℝ) :
    directionReversalParam (nominalRobotParams c d).toNondimExact < 0 := by
  simp only [directionReversalParam_def, TwistcarParams.toNondimExact_def,
    TwistcarParams.mergedM1_def, TwistcarParams.mergedB1Exact_def,
    TwistcarParams.mergedJ1Exact_def, nominalRobotParams_def]
  norm_num

/-- The `Nominal Robot` configuration (Table I) has negative steady-state mean speed
coefficient `b₁ < 0` for every nonzero oscillation frequency `ω ≠ 0`. -/
theorem nominalRobot_meanSpeed_neg (c d ω : ℝ) (hω : ω ≠ 0) :
    steadyMeanSpeedCoeff (nominalRobotParams c d).toNondimExact ω < 0 := by
  rw [steadyMeanSpeedCoeff_eq_sq_mul_one]
  have h1 : steadyMeanSpeedCoeff (nominalRobotParams c d).toNondimExact 1 < 0 := by
    simp only [steadyMeanSpeedCoeff_def, TwistcarParams.toNondimExact_def,
      TwistcarParams.mergedM1_def, TwistcarParams.mergedB1Exact_def,
      TwistcarParams.mergedJ1Exact_def, nominalRobotParams_def]
    norm_num
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hω) h1

/-- The `Backward Configuration` (Table I) has `ξ < 0` for all `c, d`, confirming backward
motion when link 2 is extended without the added mass block (Section V, line 404). -/
theorem backwardConfig_reversal_neg (c d : ℝ) :
    directionReversalParam (backwardConfigParams c d).toNondimExact < 0 := by
  simp only [directionReversalParam_def, TwistcarParams.toNondimExact_def,
    TwistcarParams.mergedM1_def, TwistcarParams.mergedB1Exact_def,
    TwistcarParams.mergedJ1Exact_def, backwardConfigParams_def]
  norm_num

/-- The `Backward Configuration` (Table I) has negative steady-state mean speed coefficient
`b₁ < 0` for every nonzero oscillation frequency `ω ≠ 0`. -/
theorem backwardConfig_meanSpeed_neg (c d ω : ℝ) (hω : ω ≠ 0) :
    steadyMeanSpeedCoeff (backwardConfigParams c d).toNondimExact ω < 0 := by
  rw [steadyMeanSpeedCoeff_eq_sq_mul_one]
  have h1 : steadyMeanSpeedCoeff (backwardConfigParams c d).toNondimExact 1 < 0 := by
    simp only [steadyMeanSpeedCoeff_def, TwistcarParams.toNondimExact_def,
      TwistcarParams.mergedM1_def, TwistcarParams.mergedB1Exact_def,
      TwistcarParams.mergedJ1Exact_def, backwardConfigParams_def]
    norm_num
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hω) h1

/-- Extending link 2 from `Nominal Robot` to `Backward Configuration` brings `ξ < 0` closer to
zero (`ξ_nominal < ξ_backward < 0`), matching Section V (line 404). -/
theorem backwardConfig_reversal_closer_to_zero (c d : ℝ) :
    directionReversalParam (nominalRobotParams c d).toNondimExact <
      directionReversalParam (backwardConfigParams c d).toNondimExact := by
  simp only [directionReversalParam_def, TwistcarParams.toNondimExact_def,
    TwistcarParams.mergedM1_def, TwistcarParams.mergedB1Exact_def,
    TwistcarParams.mergedJ1Exact_def, nominalRobotParams_def, backwardConfigParams_def]
  norm_num

/-- Adding the mass block on link 1 strictly increases `ξ` from `Backward Configuration` to
`Forward Configuration` (`ξ_backward < ξ_forward`, Table I). -/
theorem forwardConfig_reversal_gt_backward (c d : ℝ) :
    directionReversalParam (backwardConfigParams c d).toNondimExact <
      directionReversalParam (forwardConfigParams c d).toNondimExact := by
  simp only [directionReversalParam_def, TwistcarParams.toNondimExact_def,
    TwistcarParams.mergedM1_def, TwistcarParams.mergedB1Exact_def,
    TwistcarParams.mergedJ1Exact_def, backwardConfigParams_def, forwardConfigParams_def]
  norm_num

/-- Under Table I's verbatim CAD inertia `J₁ = 0.07757` (`η₁ ≈ 2.078`), the small-amplitude
asymptotic criterion `ξ` for `forwardConfigParams` remains negative (`ξ ≈ -5.634 < 0`,
Section V-C; see `forwardConfig_reversal_pos_iff` for the exact `J₁` reversal threshold). -/
theorem forwardConfig_table_printed_reversal_neg (c d : ℝ) :
    directionReversalParam (forwardConfigParams c d).toNondimExact < 0 := by
  simp only [directionReversalParam_def, TwistcarParams.toNondimExact_def,
    TwistcarParams.mergedM1_def, TwistcarParams.mergedB1Exact_def,
    TwistcarParams.mergedJ1Exact_def, forwardConfigParams_def]
  norm_num

/-- Under Table I's verbatim CAD inertia `J₁ = 0.07757`, `b₁ < 0` for all `ω ≠ 0`. -/
theorem forwardConfig_table_printed_meanSpeed_neg (c d ω : ℝ) (hω : ω ≠ 0) :
    steadyMeanSpeedCoeff (forwardConfigParams c d).toNondimExact ω < 0 := by
  rw [steadyMeanSpeedCoeff_eq_sq_mul_one]
  have h1 : steadyMeanSpeedCoeff (forwardConfigParams c d).toNondimExact 1 < 0 := by
    simp only [steadyMeanSpeedCoeff_def, TwistcarParams.toNondimExact_def,
      TwistcarParams.mergedM1_def, TwistcarParams.mergedB1Exact_def,
      TwistcarParams.mergedJ1Exact_def, forwardConfigParams_def]
    norm_num
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hω) h1

/-- Exact `J₁` threshold for positive direction-reversal criterion `0 < ξ` in the `Forward
Configuration` (Table I): `0 < ξ(J₁')` holds if and only if `J₁' < 40619727 / 1625000000`
(`≈ 0.024997`). -/
theorem forwardConfig_reversal_pos_iff (c d J₁' : ℝ) :
    0 < directionReversalParam ({ forwardConfigParams c d with J₁ := J₁' }).toNondimExact ↔
      J₁' < 40619727 / 1625000000 := by
  have hval : directionReversalParam
      ({ forwardConfigParams c d with J₁ := J₁' }).toNondimExact =
      (40619727 - 1625000000 * J₁') / 15163200 := by
    simp only [directionReversalParam_def, TwistcarParams.toNondimExact_def,
      TwistcarParams.mergedM1_def, TwistcarParams.mergedB1Exact_def,
      TwistcarParams.mergedJ1Exact_def, forwardConfigParams_def]
    ring
  rw [hval, div_pos_iff_of_pos_right (by norm_num)]
  constructor <;> intro h <;> linarith

/-- Exact `J₁` threshold for positive steady-state mean speed `0 < b₁` in the `Forward
Configuration` (Table I, with `β₂ = 49 / 104`): for `ω ≠ 0`, `0 < b₁(J₁')` holds if and only if
`J₁' < 81601389 / 3250000000` (`≈ 0.025108`). -/
theorem forwardConfig_meanSpeed_pos_iff (c d ω J₁' : ℝ) (hω : ω ≠ 0) :
    0 < steadyMeanSpeedCoeff ({ forwardConfigParams c d with J₁ := J₁' }).toNondimExact ω ↔
      J₁' < 81601389 / 3250000000 := by
  have hval : steadyMeanSpeedCoeff
      ({ forwardConfigParams c d with J₁ := J₁' }).toNondimExact ω =
      ω ^ 2 * ((81601389 - 3250000000 * J₁') / 3010867200) := by
    simp only [steadyMeanSpeedCoeff_def, TwistcarParams.toNondimExact_def,
      TwistcarParams.mergedM1_def, TwistcarParams.mergedB1Exact_def,
      TwistcarParams.mergedJ1Exact_def, forwardConfigParams_def]
    ring
  rw [hval, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hω),
    div_pos_iff_of_pos_right (by norm_num)]
  constructor <;> intro h <;> linarith

/-- Intended-domain joint non-vacuity witness on `simParamsBaseline` and `simSteeringInput`
(Eqs. (14)–(15)): verifies jointly all admissibility, denominator, nondimensional frequency
`ω̃ = u.ω * p.charTime`, and negative steady-state drift conditions (`p.Valid`, `np.Valid`,
`α + 1 ≠ 0`, `κ + 1 ≠ 0`, `-1 < α`, `-1 < κ`, `β₂ = 1 / 2`, `ε ≠ 0`, `ω̃ ≠ 0`, `b₁ ≠ 0`,
`ξ < 0`, `ε² b₁ < 0`). -/
theorem simParamsBaseline_nondim_joint_witness :
    let p := simParamsBaseline
    let np := p.toNondimExact
    let u := simSteeringInput
    let ωNd := u.ω * p.charTime
    p.Valid ∧ np.Valid ∧ np.α + 1 ≠ 0 ∧ np.κ + 1 ≠ 0 ∧ -1 < np.α ∧ -1 < np.κ ∧
      np.β₂ = 1 / 2 ∧ u.ε ≠ 0 ∧ ωNd ≠ 0 ∧ steadyMeanSpeedCoeff np ωNd ≠ 0 ∧
      directionReversalParam np < 0 ∧ steadyMeanSpeedApprox np u.ε ωNd < 0 := by
  dsimp only
  have hp : simParamsBaseline.Valid := simParamsBaseline_valid
  have hnp : simParamsBaseline.toNondimExact =
      { α := 1 / 3, σ := 1 / 6, κ := 3 / 10, β₁ := 1 / 2, β₂ := 1 / 2,
        η₁ := 1 / 12, η₂ := 1 / 12 } := simParamsBaseline_toNondimExact
  have hb1 : steadyMeanSpeedCoeff simParamsBaseline.toNondimExact
      (simSteeringInput.ω * simParamsBaseline.charTime) < 0 :=
    simParamsBaseline_meanSpeed_neg
  have hξ : directionReversalParam simParamsBaseline.toNondimExact < 0 :=
    simParamsBaseline_reversal_neg
  have hε : simSteeringInput.ε ≠ 0 := by
    rw [simSteeringInput_def]; exact div_ne_zero Real.pi_ne_zero (by norm_num)
  have hω : simSteeringInput.ω * simParamsBaseline.charTime ≠ 0 := by
    rw [simSteeringInput_def, TwistcarParams.charTime_def, TwistcarParams.mergedM1_def,
      simParamsBaseline_def]
    norm_num
  refine ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_, hε, hω, ne_of_lt hb1, hξ, ?_⟩
  · rw [NondimParams.valid_def, hnp]; norm_num
  · rw [hnp]; norm_num
  · rw [hnp]; norm_num
  · rw [hnp]; norm_num
  · rw [hnp]; norm_num
  · rw [hnp]
  · rw [steadyMeanSpeedApprox_def]; exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hε) hb1

end

end

end Papers.arxiv_2506_19112
