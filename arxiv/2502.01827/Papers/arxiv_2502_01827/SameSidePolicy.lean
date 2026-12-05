module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu-Shin Huang, Chao Tian, Krishna Narayanan, and Lizhong Zheng, "Relatively-Secure LLM-Based
Steganography via Constrained Markov Decision Processes", arXiv:2502.01827 (v1),
https://arxiv.org/abs/2502.01827v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2502_01827.DualityCriteria

/-!
# Trajectory-Occupancy Equivalence and Same-Side Optimal Policy (Theorem 2)

Discounted Markov chain flow conservation for stationary randomized policies (`occupancyOfPolicy`),
auxiliary boundary action maps $\eta_0^{\pm}(b)$ and $\eta_1^{\pm}(b)$, and the closed-form
three-regime optimal policy for $p_0, p_1 \ge \frac{1}{2}$ (`arXiv:2502.01827v1`, Section II.C,
Section III.A–B Theorem 2 `\label{thm:p0p1sameside}`, and Appendix B.1).

## Main declarations

* `Papers.arxiv_2502_01827.discountedStateFreq_eq_visitationDist`,
  `Papers.arxiv_2502_01827.occupancyOfPolicy_p1Feasible_iff`,
  `Papers.arxiv_2502_01827.occupancyOfPolicy_dirac`: exact equivalence between discounted
  trajectory occupancy measures `occupancyOfPolicy` and the visitation distributions of
  $\mathbf{P1}$ and $\mathbf{P2}$ (Eqs. (6)–(9), (14)–(22)).
* `Papers.arxiv_2502_01827.eta0Plus`, `Papers.arxiv_2502_01827.eta0Minus`,
  `Papers.arxiv_2502_01827.eta1Plus`, `Papers.arxiv_2502_01827.eta1Minus`: boundary-solving
  action functions $\eta_0^{\pm}(b)$ and $\eta_1^{\pm}(b)$ (Eqs. (30)–(31)).
* `Papers.arxiv_2502_01827.sameSideLowThreshold`,
  `Papers.arxiv_2502_01827.sameSideHighThreshold`,
  `Papers.arxiv_2502_01827.sameSideOptimalAction`: regime thresholds $b_l, b_h$ and
  piecewise-closed-form optimal policy for $p_0, p_1 \ge \frac{1}{2}$ (Eqs. (32)–(36)).
* `Papers.arxiv_2502_01827.sameSideOptimalAction_isP2Optimal`,
  `Papers.arxiv_2502_01827.sameSideOptimalAction_isP1Optimal`,
  `Papers.arxiv_2502_01827.sameSideOptimalAction_unique_of_pos`: global optimality and strict
  uniqueness of `sameSideOptimalAction` across all $b \ge 0$.
* `Papers.arxiv_2502_01827.benchmarkSameSideCMDP_optimal`: explicit instantiation on
  `benchmarkSameSideCMDP` across all three budget regimes.

## Source correspondence

* Section II.C and Section III.A (Eqs. (6)–(9), (14)–(20)):
  `discountedStateFreq_eq_visitationDist`, `occupancyOfPolicy_p1Feasible_iff`,
  `occupancyOfPolicy_dirac`.
* Section III.B, Eqs. (30)–(36) and Theorem 2: `eta0Plus`,
  `eta0Minus`, `eta1Plus`, `eta1Minus`, `sameSideLowThreshold`, `sameSideHighThreshold`,
  `sameSideOptimalAction`, `sameSideOptimalAction_isP2Optimal`,
  `sameSideOptimalAction_unique_of_pos`.
* Section III.B, Figure 4(a): `benchmarkSameSideCMDP_optimal`.

## Formalization Notes

In Eq. (32) (`\label{thm:2-2}`, line 768) and Appendix B.1 (line 1256), the intermediate-regime
formula is printed as
$$a_0 = a_1 = -M\left(\frac{b}{2} - \mathbf{d}_0^\gamma p_0 - \mathbf{d}_1^\gamma p_1\right),$$
omitting $+\gamma p_1$ inside the parentheses (since
$1 - \mathbf{d}_0^\gamma = \mathbf{d}_1^\gamma + \gamma$). `sameSideOptimalAction` uses
the repaired expression
$-M(\frac{b}{2} - \mathbf{d}_0^\gamma p_0 - (\mathbf{d}_1^\gamma + \gamma) p_1)$; see
`README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace Papers.arxiv_2502_01827

/-! ### Trajectory Occupancy Measures and Flow Conservation -/

section TrajectoryOccupancyBridge

private theorem summable_gamma_stateMarginal (cmdp : TwoStateStegaCMDP)
    {π : Fin 2 → Measure ℝ} (hπ : IsStegaPolicy π) (s : Fin 2) :
    Summable (fun t : ℕ ↦ cmdp.γ ^ t * stateMarginal cmdp π t s) := by
  refine Summable.of_nonneg_of_le
    (fun t ↦ mul_nonneg (pow_nonneg cmdp.hγ_nonneg t)
      ((stateMarginal_nonneg_and_sum cmdp hπ t).1 s))
    (fun t ↦ mul_le_of_le_one_right (pow_nonneg cmdp.hγ_nonneg t) ?_)
    (summable_geometric_of_lt_one cmdp.hγ_nonneg cmdp.hγ_lt_one)
  obtain ⟨hnn, hsum⟩ := stateMarginal_nonneg_and_sum cmdp hπ t
  fin_cases s <;> dsimp <;> linarith [hnn 0, hnn 1]

/-- For any stationary randomized policy `π`, the discounted state visitation frequency
`discountedStateFreq cmdp π` equals `visitationDist cmdp (meanAction π)` (Eqs. (6)–(8), (45)). -/
theorem discountedStateFreq_eq_visitationDist (cmdp : TwoStateStegaCMDP)
    {π : Fin 2 → Measure ℝ} (hπ : IsStegaPolicy π) :
    discountedStateFreq cmdp π = visitationDist cmdp (meanAction π) := by
  refine (p2_flow_iff_eq_visitationDist cmdp (meanAction_mem_Icc hπ)).1 ⟨?_, ?_⟩
  · have hs0 := summable_gamma_stateMarginal cmdp hπ 0
    have hs1 := summable_gamma_stateMarginal cmdp hπ 1
    have hsplit : ∑' t : ℕ, cmdp.γ ^ t * stateMarginal cmdp π t 0 =
        cmdp.initProb 0 +
          ∑' t : ℕ, cmdp.γ ^ (t + 1) * stateMarginal cmdp π (t + 1) 0 := by
      simpa [stateMarginal_zero] using hs0.tsum_eq_zero_add
    have hterm : (fun t : ℕ ↦ cmdp.γ ^ (t + 1) * stateMarginal cmdp π (t + 1) 0) =
        fun t : ℕ ↦ (cmdp.γ * meanAction π 0) * (cmdp.γ ^ t * stateMarginal cmdp π t 0) +
          (cmdp.γ * meanAction π 1) * (cmdp.γ ^ t * stateMarginal cmdp π t 1) := by
      ext t
      rw [stateMarginal_succ_zero, pow_succ]
      ring
    have hs0' := hs0.mul_left (cmdp.γ * meanAction π 0)
    have hs1' := hs1.mul_left (cmdp.γ * meanAction π 1)
    rw [hterm, hs0'.tsum_add hs1', hs0.tsum_mul_left, hs1.tsum_mul_left] at hsplit
    have hscaled : (1 - cmdp.γ) * ∑' t : ℕ, cmdp.γ ^ t * stateMarginal cmdp π t 0 =
        (1 - cmdp.γ) * cmdp.initProb 0 +
          cmdp.γ * meanAction π 0 *
            ((1 - cmdp.γ) * ∑' t : ℕ, cmdp.γ ^ t * stateMarginal cmdp π t 0) +
          cmdp.γ * meanAction π 1 *
            ((1 - cmdp.γ) * ∑' t : ℕ, cmdp.γ ^ t * stateMarginal cmdp π t 1) := by
      linear_combination (1 - cmdp.γ) * hsplit
    rw [← discountedStateFreq_def, ← discountedStateFreq_def, ← cmdp.discountedInit_def 0]
      at hscaled
    linarith
  · exact discountedStateFreq_sum_eq_one cmdp hπ

/-- For any stationary randomized policy `π`, `occupancyOfPolicy cmdp π` is a valid finite Borel
occupancy measure supported on `[0, 1]`. -/
theorem occupancyOfPolicy_isOccupancyMeasure (cmdp : TwoStateStegaCMDP)
    {π : Fin 2 → Measure ℝ} (hπ : IsStegaPolicy π) :
    IsOccupancyMeasure (occupancyOfPolicy cmdp π) := by
  intro s
  have hprob : IsProbabilityMeasure (π s) := (hπ s).1
  refine ⟨?_, ?_⟩
  · rw [occupancyOfPolicy_def]
    exact ⟨by simp⟩
  · rw [occupancyOfPolicy_def, smul_apply, (hπ s).2, smul_eq_mul, mul_zero]

/-- A stationary policy `π` induces a $\mathbf{P1}$-feasible occupancy measure
`occupancyOfPolicy cmdp π` if and only if its expected total variation divergence is at most `b`
(Eqs. (14)–(19)). -/
theorem occupancyOfPolicy_p1Feasible_iff (cmdp : TwoStateStegaCMDP) (b : ℝ)
    {π : Fin 2 → Measure ℝ} (hπ : IsStegaPolicy π) :
    P1Feasible cmdp b (occupancyOfPolicy cmdp π) ↔
      (∫ a, stegaTV (cmdp.p 0) a ∂(occupancyOfPolicy cmdp π 0)) +
        (∫ a, stegaTV (cmdp.p 1) a ∂(occupancyOfPolicy cmdp π 1)) ≤ b := by
  have huniv : ∀ s : Fin 2, (occupancyOfPolicy cmdp π s univ).toReal =
      discountedStateFreq cmdp π s := by
    intro s
    have hprob : IsProbabilityMeasure (π s) := (hπ s).1
    rw [occupancyOfPolicy_def, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ENNReal.toReal_ofReal (discountedStateFreq_nonneg cmdp hπ s)]
  have hint : ∀ s : Fin 2, ∫ a, a ∂(occupancyOfPolicy cmdp π s) =
      discountedStateFreq cmdp π s * meanAction π s := by
    intro s
    rw [occupancyOfPolicy_def, integral_smul_measure,
      ENNReal.toReal_ofReal (discountedStateFreq_nonneg cmdp hπ s), smul_eq_mul, meanAction_def]
  have hflow : (occupancyOfPolicy cmdp π 0 univ).toReal -
      cmdp.γ * ((∫ a, a ∂(occupancyOfPolicy cmdp π 0)) +
        (∫ a, a ∂(occupancyOfPolicy cmdp π 1))) = cmdp.discountedInit 0 := by
    rw [huniv 0, hint 0, hint 1, discountedStateFreq_eq_visitationDist cmdp hπ]
    have hvf := visitationDist_flow_eq cmdp (meanAction_mem_Icc hπ)
    linarith
  have hsum : (occupancyOfPolicy cmdp π 0 univ).toReal +
      (occupancyOfPolicy cmdp π 1 univ).toReal = 1 := by
    rw [huniv 0, huniv 1, discountedStateFreq_sum_eq_one cmdp hπ]
  rw [p1Feasible_def]
  exact ⟨fun h ↦ h.2.2.2,
    fun htv ↦ ⟨occupancyOfPolicy_isOccupancyMeasure cmdp hπ, hflow, hsum, htv⟩⟩

/-- Deterministic Dirac policy `s ↦ Measure.dirac (a s)` has `occupancyOfPolicy` equal to
`diracOccupancy (visitationDist cmdp a) a`. -/
theorem occupancyOfPolicy_dirac (cmdp : TwoStateStegaCMDP) {a : Fin 2 → ℝ}
    (ha : ∀ s : Fin 2, a s ∈ Icc (0 : ℝ) 1) :
    occupancyOfPolicy cmdp (fun s ↦ Measure.dirac (a s)) =
      diracOccupancy (visitationDist cmdp a) a := by
  let π : Fin 2 → Measure ℝ := fun s ↦ Measure.dirac (a s)
  have hπ : IsStegaPolicy π := by
    intro s
    refine ⟨Measure.dirac.isProbabilityMeasure, ?_⟩
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp [ha s]
  have hmean : meanAction π = a := by
    ext s
    rw [meanAction_def, integral_dirac]
  have hfreq : discountedStateFreq cmdp π = visitationDist cmdp a := by
    rw [discountedStateFreq_eq_visitationDist cmdp hπ, hmean]
  ext s u hu
  rw [occupancyOfPolicy_def, diracOccupancy_def, hfreq]

/-- $\mathbf{P1}$-feasibility of the deterministic Dirac occupancy measure `occupancyOfPolicy`
coincides with $\mathbf{P2}$-feasibility of `(visitationDist cmdp a, a)`. -/
theorem occupancyOfPolicy_dirac_p1Feasible_iff (cmdp : TwoStateStegaCMDP) (b : ℝ)
    {a : Fin 2 → ℝ} (ha : ∀ s : Fin 2, a s ∈ Icc (0 : ℝ) 1) :
    P1Feasible cmdp b (occupancyOfPolicy cmdp (fun s ↦ Measure.dirac (a s))) ↔
      P2Feasible cmdp b (visitationDist cmdp a) a := by
  rw [occupancyOfPolicy_dirac cmdp ha]
  constructor
  · intro h1
    refine ⟨visitationDist_flow_eq cmdp ha, visitationDist_sum_eq_one cmdp ha, ?_,
      visitationDist_nonneg cmdp ha, ha⟩
    have htv := h1.2.2.2
    have hi : ∀ s : Fin 2, ∫ x, stegaTV (cmdp.p s) x ∂(diracOccupancy (visitationDist cmdp a) a s) =
        visitationDist cmdp a s * stegaTV (cmdp.p s) (a s) := by
      intro s
      rw [diracOccupancy_def, integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (visitationDist_nonneg cmdp ha s), smul_eq_mul]
    rwa [hi 0, hi 1] at htv
  · intro h2
    exact (diracOccupancy_p1Feasible cmdp h2).1

end TrajectoryOccupancyBridge

/-! ### Auxiliary Boundary Action Functions $\eta_0^{\pm}$ and $\eta_1^{\pm}$ -/

section BoundaryActionMaps

/-- Auxiliary boundary action function $\eta_0^+(b)$ (Eq. (30)). -/
def eta0Plus (cmdp : TwoStateStegaCMDP) (b : ℝ) : ℝ :=
  ((b / 2) * (1 + cmdp.γ * cmdp.p 1) +
      cmdp.p 0 * (cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1)) /
    ((cmdp.γ * cmdp.p 1 + cmdp.discountedInit 0) + cmdp.γ * (b / 2))

/-- Definitional unfolding of `eta0Plus`. -/
lemma eta0Plus_def (cmdp : TwoStateStegaCMDP) (b : ℝ) :
    eta0Plus cmdp b =
      ((b / 2) * (1 + cmdp.γ * cmdp.p 1) +
          cmdp.p 0 * (cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1)) /
        ((cmdp.γ * cmdp.p 1 + cmdp.discountedInit 0) + cmdp.γ * (b / 2)) := rfl

/-- Auxiliary boundary action function $\eta_0^-(b)$ (Eq. (30)). -/
def eta0Minus (cmdp : TwoStateStegaCMDP) (b : ℝ) : ℝ :=
  ((b / 2) * (1 + cmdp.γ * cmdp.p 1) -
      cmdp.p 0 * (cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1)) /
    (-(cmdp.γ * cmdp.p 1 + cmdp.discountedInit 0) + cmdp.γ * (b / 2))

/-- Definitional unfolding of `eta0Minus`. -/
lemma eta0Minus_def (cmdp : TwoStateStegaCMDP) (b : ℝ) :
    eta0Minus cmdp b =
      ((b / 2) * (1 + cmdp.γ * cmdp.p 1) -
          cmdp.p 0 * (cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1)) /
        (-(cmdp.γ * cmdp.p 1 + cmdp.discountedInit 0) + cmdp.γ * (b / 2)) := rfl

/-- Auxiliary boundary action function $\eta_1^+(b)$ (Eq. (31)). -/
def eta1Plus (cmdp : TwoStateStegaCMDP) (b : ℝ) : ℝ :=
  ((b / 2) * (1 - cmdp.γ * cmdp.p 0) +
      cmdp.p 1 * (1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0)) /
    ((1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) - cmdp.γ * (b / 2))

/-- Definitional unfolding of `eta1Plus`. -/
lemma eta1Plus_def (cmdp : TwoStateStegaCMDP) (b : ℝ) :
    eta1Plus cmdp b =
      ((b / 2) * (1 - cmdp.γ * cmdp.p 0) +
          cmdp.p 1 * (1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0)) /
        ((1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) - cmdp.γ * (b / 2)) := rfl

/-- Auxiliary boundary action function $\eta_1^-(b)$ (Eq. (31)). -/
def eta1Minus (cmdp : TwoStateStegaCMDP) (b : ℝ) : ℝ :=
  ((b / 2) * (1 - cmdp.γ * cmdp.p 0) -
      cmdp.p 1 * (1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0)) /
    (-(1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) - cmdp.γ * (b / 2))

/-- Definitional unfolding of `eta1Minus`. -/
lemma eta1Minus_def (cmdp : TwoStateStegaCMDP) (b : ℝ) :
    eta1Minus cmdp b =
      ((b / 2) * (1 - cmdp.γ * cmdp.p 0) -
          cmdp.p 1 * (1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0)) /
        (-(1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) - cmdp.γ * (b / 2)) := rfl

/-- Exact budget identity for `(p_0, η_1^-(b))`:
`d_1(p_0, η_1^-(b)) * (p_1 - η_1^-(b)) = b / 2`. -/
theorem visitationDist_one_mul_sub_eta1Minus (cmdp : TwoStateStegaCMDP) (b : ℝ)
    (hden : 1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0 + cmdp.γ * (b / 2) ≠ 0)
    (hvis : 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * eta1Minus cmdp b ≠ 0) :
    visitationDist cmdp ![cmdp.p 0, eta1Minus cmdp b] 1 *
      (cmdp.p 1 - eta1Minus cmdp b) = b / 2 := by
  rw [visitationDist_one]
  dsimp
  rw [div_mul_eq_mul_div, div_eq_iff hvis, eta1Minus_def]
  have hden' : -(1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) - cmdp.γ * (b / 2) ≠ 0 := by
    intro h
    exact hden (by linarith)
  generalize hden_eq :
    -(1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) - cmdp.γ * (b / 2) = den at hden' ⊢
  field_simp [hden']
  subst den
  ring

/-- Exact budget identity for `(η_0^-(b), p_1)`:
`d_0(η_0^-(b), p_1) * (p_0 - η_0^-(b)) = b / 2`. -/
theorem visitationDist_zero_mul_sub_eta0Minus (cmdp : TwoStateStegaCMDP) (b : ℝ)
    (hden : cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1 - cmdp.γ * (b / 2) ≠ 0)
    (hvis : 1 - cmdp.γ * eta0Minus cmdp b + cmdp.γ * cmdp.p 1 ≠ 0) :
    visitationDist cmdp ![eta0Minus cmdp b, cmdp.p 1] 0 *
      (cmdp.p 0 - eta0Minus cmdp b) = b / 2 := by
  rw [visitationDist_zero]
  dsimp
  rw [div_mul_eq_mul_div, div_eq_iff hvis, eta0Minus_def]
  have hden' : -(cmdp.γ * cmdp.p 1 + cmdp.discountedInit 0) + cmdp.γ * (b / 2) ≠ 0 := by
    intro h
    exact hden (by linarith)
  generalize hden_eq :
    -(cmdp.γ * cmdp.p 1 + cmdp.discountedInit 0) + cmdp.γ * (b / 2) = den at hden' ⊢
  field_simp [hden']
  subst den
  ring

/-- Exact budget identity for `(η_0^+(b), p_1)`:
`d_0(η_0^+(b), p_1) * (η_0^+(b) - p_0) = b / 2`. -/
theorem visitationDist_zero_mul_eta0Plus_sub (cmdp : TwoStateStegaCMDP) (b : ℝ)
    (hden : cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1 + cmdp.γ * (b / 2) ≠ 0)
    (hvis : 1 - cmdp.γ * eta0Plus cmdp b + cmdp.γ * cmdp.p 1 ≠ 0) :
    visitationDist cmdp ![eta0Plus cmdp b, cmdp.p 1] 0 * (eta0Plus cmdp b - cmdp.p 0) = b / 2 := by
  rw [visitationDist_zero]
  dsimp
  rw [div_mul_eq_mul_div, div_eq_iff hvis, eta0Plus_def]
  have hden' : (cmdp.γ * cmdp.p 1 + cmdp.discountedInit 0) + cmdp.γ * (b / 2) ≠ 0 := by
    intro h
    exact hden (by linarith)
  generalize hden_eq :
    (cmdp.γ * cmdp.p 1 + cmdp.discountedInit 0) + cmdp.γ * (b / 2) = den at hden' ⊢
  field_simp [hden']
  subst den
  ring

end BoundaryActionMaps

/-! ### Theorem 2: Closed-Form Optimal Policy for $p_0, p_1 \ge \frac{1}{2}$ -/

section SameSideTheorem2

/-- Lower regime threshold $b_l$ in Theorem 2 (Eqs. (33)–(34)). -/
def sameSideLowThreshold (cmdp : TwoStateStegaCMDP) : ℝ :=
  2 * max
    ((1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) * (cmdp.p 1 - cmdp.p 0))
    ((cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1) * (cmdp.p 0 - cmdp.p 1))

/-- Definitional unfolding of `sameSideLowThreshold`. -/
lemma sameSideLowThreshold_def (cmdp : TwoStateStegaCMDP) :
    sameSideLowThreshold cmdp =
      2 * max
        ((1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) * (cmdp.p 1 - cmdp.p 0))
        ((cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1) * (cmdp.p 0 - cmdp.p 1)) := rfl

/-- Upper regime threshold $b_h$ in Theorem 2 (Eq. (35)). -/
def sameSideHighThreshold (cmdp : TwoStateStegaCMDP) : ℝ :=
  (2 * cmdp.discountedInit 0 + cmdp.γ) * (cmdp.p 0 - cmdp.p 1) + 2 * cmdp.p 1 - 1

/-- Definitional unfolding of `sameSideHighThreshold`. -/
lemma sameSideHighThreshold_def (cmdp : TwoStateStegaCMDP) :
    sameSideHighThreshold cmdp =
      (2 * cmdp.discountedInit 0 + cmdp.γ) * (cmdp.p 0 - cmdp.p 1) + 2 * cmdp.p 1 - 1 := rfl

/-- Intermediate-regime scalar action $a_0 = a_1$ in Theorem 2 (repaired Eq. (32)). -/
def sameSideMiddleAction (cmdp : TwoStateStegaCMDP) (b : ℝ) : ℝ :=
  -scaleM cmdp *
    (b / 2 - cmdp.discountedInit 0 * cmdp.p 0 - (cmdp.discountedInit 1 + cmdp.γ) * cmdp.p 1)

/-- Definitional unfolding of `sameSideMiddleAction`. -/
lemma sameSideMiddleAction_def (cmdp : TwoStateStegaCMDP) (b : ℝ) :
    sameSideMiddleAction cmdp b =
      -scaleM cmdp *
        (b / 2 - cmdp.discountedInit 0 * cmdp.p 0 -
          (cmdp.discountedInit 1 + cmdp.γ) * cmdp.p 1) := rfl

/-- Closed-form optimal action pair `(a_0, a_1)` for $p_0, p_1 \ge \frac{1}{2}$ across all three
budget regimes `[0, b_l)`, `[b_l, b_h)`, and `[b_h, ∞)` (Theorem 2, Eqs. (30)–(36), with the
repaired intermediate-regime formula `-M * (b / 2 - d_0^γ p_0 - (d_1^γ + γ) p_1)`). -/
def sameSideOptimalAction (cmdp : TwoStateStegaCMDP) (b : ℝ) : Fin 2 → ℝ :=
  if b < sameSideLowThreshold cmdp then
    if |1 / 2 - cmdp.p 1| ≥ |1 / 2 - cmdp.p 0| then
      ![cmdp.p 0, eta1Minus cmdp b]
    else
      ![eta0Minus cmdp b, cmdp.p 1]
  else if b < sameSideHighThreshold cmdp then
    ![sameSideMiddleAction cmdp b, sameSideMiddleAction cmdp b]
  else
    ![1 / 2, 1 / 2]

/-- Definitional unfolding of `sameSideOptimalAction`. -/
lemma sameSideOptimalAction_def (cmdp : TwoStateStegaCMDP) (b : ℝ) :
    sameSideOptimalAction cmdp b =
      if b < sameSideLowThreshold cmdp then
        if |1 / 2 - cmdp.p 1| ≥ |1 / 2 - cmdp.p 0| then
          ![cmdp.p 0, eta1Minus cmdp b]
        else
          ![eta0Minus cmdp b, cmdp.p 1]
      else if b < sameSideHighThreshold cmdp then
        ![sameSideMiddleAction cmdp b, sameSideMiddleAction cmdp b]
      else
        ![1 / 2, 1 / 2] := rfl

private theorem one_sub_gamma_p0_sub_d0_nonneg (cmdp : TwoStateStegaCMDP) :
    0 ≤ 1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0 := by
  have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
  have h2 : cmdp.discountedInit 0 ≤ 1 - cmdp.γ := cmdp.discountedInit_le_one_sub 0
  linarith

private theorem d0_add_gamma_p1_nonneg (cmdp : TwoStateStegaCMDP) :
    0 ≤ cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1 :=
  add_nonneg (cmdp.discountedInit_nonneg 0) (mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1)

private theorem abs_half_sub_ge_iff_of_half_le {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) :
    |1 / 2 - y| ≥ |1 / 2 - x| ↔ x ≤ y := by
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  constructor <;> intro h <;> linarith

private theorem sameSideLowThreshold_eq_of_le (cmdp : TwoStateStegaCMDP)
    (hle : cmdp.p 0 ≤ cmdp.p 1) :
    sameSideLowThreshold cmdp =
      2 * ((1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) * (cmdp.p 1 - cmdp.p 0)) := by
  rw [sameSideLowThreshold_def]
  have hA := one_sub_gamma_p0_sub_d0_nonneg cmdp
  have hB := d0_add_gamma_p1_nonneg cmdp
  have h1 : 0 ≤ (1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) * (cmdp.p 1 - cmdp.p 0) :=
    mul_nonneg hA (sub_nonneg.2 hle)
  have h2 : (cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1) * (cmdp.p 0 - cmdp.p 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.2 hle)
  rw [max_eq_left (h2.trans h1)]

private theorem sameSideLowThreshold_eq_of_lt (cmdp : TwoStateStegaCMDP)
    (hlt : cmdp.p 1 < cmdp.p 0) :
    sameSideLowThreshold cmdp =
      2 * ((cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1) * (cmdp.p 0 - cmdp.p 1)) := by
  rw [sameSideLowThreshold_def]
  have hA := one_sub_gamma_p0_sub_d0_nonneg cmdp
  have hB := d0_add_gamma_p1_nonneg cmdp
  have h1 : (1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) * (cmdp.p 1 - cmdp.p 0) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hA (sub_nonpos.2 hlt.le)
  have h2 : 0 ≤ (cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1) * (cmdp.p 0 - cmdp.p 1) :=
    mul_nonneg hB (sub_nonneg.2 hlt.le)
  rw [max_eq_right (h1.trans h2)]

/-- `sameSideLowThreshold cmdp` is nonnegative for any `cmdp : TwoStateStegaCMDP`. -/
theorem sameSideLowThreshold_nonneg (cmdp : TwoStateStegaCMDP) :
    0 ≤ sameSideLowThreshold cmdp := by
  rcases le_total (cmdp.p 0) (cmdp.p 1) with hle | hle
  · rw [sameSideLowThreshold_eq_of_le cmdp hle]
    have hA := one_sub_gamma_p0_sub_d0_nonneg cmdp
    exact mul_nonneg (by norm_num) (mul_nonneg hA (sub_nonneg.2 hle))
  · rw [sameSideLowThreshold_def]
    have h2 : 0 ≤ (cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1) * (cmdp.p 0 - cmdp.p 1) :=
      mul_nonneg (d0_add_gamma_p1_nonneg cmdp) (sub_nonneg.2 hle)
    exact mul_nonneg (by norm_num) (le_max_of_le_right h2)

/-- For $p_0, p_1 \ge \frac{1}{2}$, `sameSideLowThreshold cmdp ≤ sameSideHighThreshold cmdp`. -/
theorem sameSideLowThreshold_le_highThreshold (cmdp : TwoStateStegaCMDP)
    (hp0 : 1 / 2 ≤ cmdp.p 0) (hp1 : 1 / 2 ≤ cmdp.p 1) :
    sameSideLowThreshold cmdp ≤ sameSideHighThreshold cmdp := by
  rcases le_or_gt (cmdp.p 0) (cmdp.p 1) with hle | hlt
  · rw [sameSideLowThreshold_eq_of_le cmdp hle, sameSideHighThreshold_def]
    have hdiff :
        ((2 * cmdp.discountedInit 0 + cmdp.γ) * (cmdp.p 0 - cmdp.p 1) + 2 * cmdp.p 1 - 1) -
          2 * ((1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) * (cmdp.p 1 - cmdp.p 0)) =
        (2 * cmdp.p 0 - 1) * (1 + cmdp.γ * (cmdp.p 1 - cmdp.p 0)) := by ring
    have hpos : 0 ≤ (2 * cmdp.p 0 - 1) * (1 + cmdp.γ * (cmdp.p 1 - cmdp.p 0)) :=
      mul_nonneg (by linarith) (by nlinarith [cmdp.hγ_nonneg])
    linarith
  · rw [sameSideLowThreshold_eq_of_lt cmdp hlt, sameSideHighThreshold_def]
    have hdiff :
        ((2 * cmdp.discountedInit 0 + cmdp.γ) * (cmdp.p 0 - cmdp.p 1) + 2 * cmdp.p 1 - 1) -
          2 * ((cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1) * (cmdp.p 0 - cmdp.p 1)) =
        (2 * cmdp.p 1 - 1) * (1 - cmdp.γ * (cmdp.p 0 - cmdp.p 1)) := by ring
    have h1 : cmdp.γ * (cmdp.p 0 - cmdp.p 1) ≤ cmdp.γ := by
      have hpdiff : cmdp.p 0 - cmdp.p 1 ≤ 1 := by linarith [(cmdp.hp 0).2]
      exact mul_le_of_le_one_right cmdp.hγ_nonneg hpdiff
    have hpos : 0 ≤ (2 * cmdp.p 1 - 1) * (1 - cmdp.γ * (cmdp.p 0 - cmdp.p 1)) :=
      mul_nonneg (by linarith) (by linarith [cmdp.hγ_lt_one])
    linarith

private theorem eta1Minus_bounds (cmdp : TwoStateStegaCMDP)
    {b : ℝ} (hb0 : 0 ≤ b) (hbl : b < sameSideLowThreshold cmdp) (hle : cmdp.p 0 ≤ cmdp.p 1) :
    cmdp.p 0 < eta1Minus cmdp b ∧ eta1Minus cmdp b ≤ cmdp.p 1 ∧
      (0 < b → eta1Minus cmdp b < cmdp.p 1) ∧
      0 < 1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0 + cmdp.γ * (b / 2) := by
  have hbl_eq : sameSideLowThreshold cmdp =
      2 * ((1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) * (cmdp.p 1 - cmdp.p 0)) :=
    sameSideLowThreshold_eq_of_le cmdp hle
  rw [hbl_eq] at hbl
  set A := 1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0
  have hA_pos : 0 < A := by
    by_contra hA_le
    have hA0 : A = 0 := le_antisymm (not_lt.1 hA_le) (one_sub_gamma_p0_sub_d0_nonneg cmdp)
    rw [hA0, zero_mul, mul_zero] at hbl
    linarith
  have hden_pos : 0 < A + cmdp.γ * (b / 2) := by
    have : 0 ≤ cmdp.γ * (b / 2) := mul_nonneg cmdp.hγ_nonneg (by linarith)
    linarith
  have heta : eta1Minus cmdp b = (cmdp.p 1 * A - (b / 2) * (1 - cmdp.γ * cmdp.p 0)) /
      (A + cmdp.γ * (b / 2)) := by
    rw [eta1Minus_def]
    have h1 : -(1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) - cmdp.γ * (b / 2) =
        -(A + cmdp.γ * (b / 2)) := by ring
    have h2 : (b / 2) * (1 - cmdp.γ * cmdp.p 0) -
        cmdp.p 1 * (1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) =
        -(cmdp.p 1 * A - (b / 2) * (1 - cmdp.γ * cmdp.p 0)) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [heta]
  refine ⟨?_, ?_, ?_, hden_pos⟩
  · rw [lt_div_iff₀ hden_pos]
    have hmul : cmdp.p 0 * (A + cmdp.γ * (b / 2)) =
        cmdp.p 1 * A - A * (cmdp.p 1 - cmdp.p 0) + cmdp.γ * cmdp.p 0 * (b / 2) := by ring
    have hlt1 : b / 2 < A * (cmdp.p 1 - cmdp.p 0) := by linarith
    have hlt2 : (b / 2) * (1 - cmdp.γ * cmdp.p 0) + cmdp.γ * cmdp.p 0 * (b / 2) = b / 2 := by ring
    nlinarith
  · rw [div_le_iff₀ hden_pos]
    have hdiff : cmdp.p 1 * (A + cmdp.γ * (b / 2)) -
        (cmdp.p 1 * A - (b / 2) * (1 - cmdp.γ * cmdp.p 0)) =
        (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) := by ring
    have hM : 0 < 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by
      have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
      have h2 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1
      linarith [cmdp.hγ_lt_one]
    have hnn : 0 ≤ (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) :=
      mul_nonneg (by linarith) hM.le
    linarith
  · intro hb_pos
    rw [div_lt_iff₀ hden_pos]
    have hdiff : cmdp.p 1 * (A + cmdp.γ * (b / 2)) -
        (cmdp.p 1 * A - (b / 2) * (1 - cmdp.γ * cmdp.p 0)) =
        (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) := by ring
    have hM : 0 < 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by
      have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
      have h2 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1
      linarith [cmdp.hγ_lt_one]
    have hpos : 0 < (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) :=
      mul_pos (by linarith) hM
    linarith

private theorem eta0Minus_bounds (cmdp : TwoStateStegaCMDP) (hp1 : 1 / 2 ≤ cmdp.p 1)
    {b : ℝ} (hb0 : 0 ≤ b) (hbl : b < sameSideLowThreshold cmdp) (hlt : cmdp.p 1 < cmdp.p 0) :
    cmdp.p 1 < eta0Minus cmdp b ∧ eta0Minus cmdp b ≤ cmdp.p 0 ∧
      (0 < b → eta0Minus cmdp b < cmdp.p 0) ∧
      0 < cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1 - cmdp.γ * (b / 2) := by
  have hbl_eq : sameSideLowThreshold cmdp =
      2 * ((cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1) * (cmdp.p 0 - cmdp.p 1)) :=
    sameSideLowThreshold_eq_of_lt cmdp hlt
  rw [hbl_eq] at hbl
  set B := cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1
  have hB_pos : 0 < B := by
    by_contra hB_le
    have hB0 : B = 0 := le_antisymm (not_lt.1 hB_le) (d0_add_gamma_p1_nonneg cmdp)
    rw [hB0, zero_mul, mul_zero] at hbl
    linarith
  have hden_pos : 0 < B - cmdp.γ * (b / 2) := by
    have h1 : cmdp.γ * (b / 2) ≤ cmdp.γ * (B * (cmdp.p 0 - cmdp.p 1)) := by
      have : b / 2 ≤ B * (cmdp.p 0 - cmdp.p 1) := by linarith
      exact mul_le_mul_of_nonneg_left this cmdp.hγ_nonneg
    have h2 : cmdp.γ * (cmdp.p 0 - cmdp.p 1) ≤ 1 / 2 := by
      have hp01 : cmdp.p 0 - cmdp.p 1 ≤ 1 / 2 := by linarith [(cmdp.hp 0).2]
      have hg1 : cmdp.γ ≤ 1 := cmdp.hγ_lt_one.le
      nlinarith [cmdp.hγ_nonneg]
    have h3 : cmdp.γ * (B * (cmdp.p 0 - cmdp.p 1)) = B * (cmdp.γ * (cmdp.p 0 - cmdp.p 1)) := by
      ring
    nlinarith
  have heta : eta0Minus cmdp b = (cmdp.p 0 * B - (b / 2) * (1 + cmdp.γ * cmdp.p 1)) /
      (B - cmdp.γ * (b / 2)) := by
    rw [eta0Minus_def]
    have h1 : -(cmdp.γ * cmdp.p 1 + cmdp.discountedInit 0) + cmdp.γ * (b / 2) =
        -(B - cmdp.γ * (b / 2)) := by ring
    have h2 : (b / 2) * (1 + cmdp.γ * cmdp.p 1) -
        cmdp.p 0 * (cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1) =
        -(cmdp.p 0 * B - (b / 2) * (1 + cmdp.γ * cmdp.p 1)) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [heta]
  refine ⟨?_, ?_, ?_, hden_pos⟩
  · rw [lt_div_iff₀ hden_pos]
    have hmul : cmdp.p 1 * (B - cmdp.γ * (b / 2)) =
        cmdp.p 0 * B - B * (cmdp.p 0 - cmdp.p 1) - cmdp.γ * cmdp.p 1 * (b / 2) := by ring
    have hlt1 : b / 2 < B * (cmdp.p 0 - cmdp.p 1) := by linarith
    have hlt2 : (b / 2) * (1 + cmdp.γ * cmdp.p 1) - cmdp.γ * cmdp.p 1 * (b / 2) = b / 2 := by ring
    nlinarith
  · rw [div_le_iff₀ hden_pos]
    have hdiff : cmdp.p 0 * (B - cmdp.γ * (b / 2)) -
        (cmdp.p 0 * B - (b / 2) * (1 + cmdp.γ * cmdp.p 1)) =
        (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) := by ring
    have hM : 0 < 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by
      have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
      have h2 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1
      linarith [cmdp.hγ_lt_one]
    have hnn : 0 ≤ (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) :=
      mul_nonneg (by linarith) hM.le
    linarith
  · intro hb_pos
    rw [div_lt_iff₀ hden_pos]
    have hdiff : cmdp.p 0 * (B - cmdp.γ * (b / 2)) -
        (cmdp.p 0 * B - (b / 2) * (1 + cmdp.γ * cmdp.p 1)) =
        (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) := by ring
    have hM : 0 < 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by
      have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
      have h2 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1
      linarith [cmdp.hγ_lt_one]
    have hpos : 0 < (b / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) :=
      mul_pos (by linarith) hM
    linarith

private theorem auxZ1_nonneg_of_half_le (cmdp : TwoStateStegaCMDP) {a1 : ℝ}
    (hp0_pos : 0 < cmdp.p 0) (hp0_lt : cmdp.p 0 < 1) (ha1_ge : 1 / 2 ≤ a1) (ha1_lt : a1 < 1) :
    0 ≤ auxZ1 cmdp (cmdp.p 0) a1 := by
  have h1p0 : 0 < 1 - cmdp.p 0 := sub_pos.2 hp0_lt
  have h1a1 : 0 < 1 - a1 := sub_pos.2 ha1_lt
  have ha1_pos : 0 < a1 := by linarith
  have hsplit : auxZ1 cmdp (cmdp.p 0) a1 =
      cmdp.γ * (Real.log 2 - Real.binEntropy (cmdp.p 0)) +
        (1 - cmdp.γ * cmdp.p 0) * Real.log (a1 / (1 - a1)) +
        cmdp.γ * Real.log ((1 / 2) / (1 - a1)) := by
    rw [auxZ1_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
      Real.negMulLog, Real.log_div h1p0.ne' hp0_pos.ne', Real.log_div h1a1.ne' ha1_pos.ne',
      Real.log_div h1p0.ne' h1a1.ne', Real.log_div ha1_pos.ne' h1a1.ne',
      Real.log_div (by norm_num) h1a1.ne', one_div, Real.log_inv]
    ring
  rw [hsplit]
  have hlog1 : 0 ≤ Real.log (a1 / (1 - a1)) :=
    Real.log_nonneg ((one_le_div h1a1).2 (by linarith))
  have hlog2 : 0 ≤ Real.log ((1 / 2) / (1 - a1)) :=
    Real.log_nonneg ((one_le_div h1a1).2 (by linarith))
  have hcoeff : 0 ≤ 1 - cmdp.γ * cmdp.p 0 := by
    have : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg hp0_lt.le
    linarith [cmdp.hγ_lt_one]
  exact add_nonneg
    (add_nonneg (mul_nonneg cmdp.hγ_nonneg (sub_nonneg.2 Real.binEntropy_le_log_two))
      (mul_nonneg hcoeff hlog1))
    (mul_nonneg cmdp.hγ_nonneg hlog2)

private theorem auxZ0_nonneg_of_half_le (cmdp : TwoStateStegaCMDP) {a0 : ℝ}
    (hp1_ge : 1 / 2 ≤ cmdp.p 1) (hp1_le : cmdp.p 1 ≤ a0) (ha0_lt : a0 < 1) :
    0 ≤ auxZ0 cmdp a0 (cmdp.p 1) := by
  have hp1_pos : 0 < cmdp.p 1 := by linarith
  have hp1_lt : cmdp.p 1 < 1 := hp1_le.trans_lt ha0_lt
  have ha0_pos : 0 < a0 := hp1_pos.trans_le hp1_le
  have h1p1 : 0 < 1 - cmdp.p 1 := sub_pos.2 hp1_lt
  have h1a0 : 0 < 1 - a0 := sub_pos.2 ha0_lt
  have hsplit : auxZ0 cmdp a0 (cmdp.p 1) =
      Real.log (cmdp.p 1 / (1 - cmdp.p 1)) +
        (1 + cmdp.γ * cmdp.p 1) * Real.log (a0 / cmdp.p 1) +
        (1 + cmdp.γ * cmdp.p 1 - cmdp.γ) * Real.log ((1 - cmdp.p 1) / (1 - a0)) := by
    rw [auxZ0_def, Real.log_div h1a0.ne' ha0_pos.ne', Real.log_div h1p1.ne' hp1_pos.ne',
      Real.log_div h1a0.ne' h1p1.ne', Real.log_div hp1_pos.ne' h1p1.ne',
      Real.log_div ha0_pos.ne' hp1_pos.ne', Real.log_div h1p1.ne' h1a0.ne']
    ring
  rw [hsplit]
  have hlog0 : 0 ≤ Real.log (cmdp.p 1 / (1 - cmdp.p 1)) :=
    Real.log_nonneg ((one_le_div h1p1).2 (by linarith))
  have hlog1 : 0 ≤ Real.log (a0 / cmdp.p 1) := Real.log_nonneg ((one_le_div hp1_pos).2 hp1_le)
  have hlog2 : 0 ≤ Real.log ((1 - cmdp.p 1) / (1 - a0)) :=
    Real.log_nonneg ((one_le_div h1a0).2 (by linarith))
  have hc1 : 0 ≤ 1 + cmdp.γ * cmdp.p 1 :=
    add_nonneg zero_le_one (mul_nonneg cmdp.hγ_nonneg hp1_pos.le)
  have hc2 : 0 ≤ 1 + cmdp.γ * cmdp.p 1 - cmdp.γ := by
    have : cmdp.γ * (1 - cmdp.p 1) ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (by linarith)
    linarith [cmdp.hγ_lt_one]
  exact add_nonneg (add_nonneg hlog0 (mul_nonneg hc1 hlog1)) (mul_nonneg hc2 hlog2)

private theorem auxZ0_add_auxZ1_nonneg_of_le (cmdp : TwoStateStegaCMDP) {a0 a1 : ℝ}
    (ha0_ge : 1 / 2 ≤ a0) (ha01 : a0 ≤ a1) (ha1_lt : a1 < 1) :
    0 ≤ auxZ0 cmdp a0 a1 + auxZ1 cmdp a0 a1 := by
  have ha0_pos : 0 < a0 := by linarith
  have ha1_pos : 0 < a1 := ha0_pos.trans_le ha01
  have ha0_lt : a0 < 1 := ha01.trans_lt ha1_lt
  have h1a0 : 0 < 1 - a0 := sub_pos.2 ha0_lt
  have h1a1 : 0 < 1 - a1 := sub_pos.2 ha1_lt
  have hsplit : auxZ0 cmdp a0 a1 + auxZ1 cmdp a0 a1 =
      2 * Real.log (a0 / (1 - a0)) +
        (1 - cmdp.γ * cmdp.p 0 - cmdp.γ * cmdp.p 1) * Real.log (a1 / a0) +
        (1 + 2 * cmdp.γ - cmdp.γ * cmdp.p 0 - cmdp.γ * cmdp.p 1) *
          Real.log ((1 - a0) / (1 - a1)) := by
    rw [auxZ0_def, auxZ1_def, Real.log_div h1a0.ne' ha0_pos.ne', Real.log_div h1a1.ne' ha1_pos.ne',
      Real.log_div h1a0.ne' h1a1.ne', Real.log_div ha0_pos.ne' h1a0.ne',
      Real.log_div ha1_pos.ne' ha0_pos.ne']
    ring
  rw [hsplit]
  have hlog0 : 0 ≤ Real.log (a0 / (1 - a0)) := Real.log_nonneg ((one_le_div h1a0).2 (by linarith))
  have hlog1 : 0 ≤ Real.log (a1 / a0) := Real.log_nonneg ((one_le_div ha0_pos).2 ha01)
  have hlog2 : Real.log (a1 / a0) ≤ Real.log ((1 - a0) / (1 - a1)) := by
    refine Real.log_le_log (div_pos ha1_pos ha0_pos) ?_
    rw [div_le_div_iff₀ ha0_pos h1a1]
    nlinarith
  have hlog2_nn : 0 ≤ Real.log ((1 - a0) / (1 - a1)) := hlog1.trans hlog2
  have hc2_pos : 0 ≤ 1 + 2 * cmdp.γ - cmdp.γ * cmdp.p 0 - cmdp.γ * cmdp.p 1 := by
    have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
    have h2 : cmdp.γ * cmdp.p 1 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 1).2
    linarith [cmdp.hγ_nonneg]
  set c1 := 1 - cmdp.γ * cmdp.p 0 - cmdp.γ * cmdp.p 1
  set c2 := 1 + 2 * cmdp.γ - cmdp.γ * cmdp.p 0 - cmdp.γ * cmdp.p 1
  by_cases hc1 : 0 ≤ c1
  · exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) hlog0) (mul_nonneg hc1 hlog1))
      (mul_nonneg hc2_pos hlog2_nn)
  · have hbound : (c1 + c2) * Real.log (a1 / a0) ≤
        c1 * Real.log (a1 / a0) + c2 * Real.log ((1 - a0) / (1 - a1)) := by
      have hmul : c2 * Real.log (a1 / a0) ≤ c2 * Real.log ((1 - a0) / (1 - a1)) :=
        mul_le_mul_of_nonneg_left hlog2 hc2_pos
      linarith
    have hc12 : 0 ≤ c1 + c2 := by
      have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
      have h2 : cmdp.γ * cmdp.p 1 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 1).2
      have hsum : c1 + c2 =
          2 * (1 - cmdp.γ * cmdp.p 0) + 2 * (cmdp.γ - cmdp.γ * cmdp.p 1) := by
        ring
      linarith [cmdp.hγ_lt_one]
    have h12_nn : 0 ≤ (c1 + c2) * Real.log (a1 / a0) := mul_nonneg hc12 hlog1
    linarith

private theorem auxZ0_add_auxZ1_nonneg_of_ge (cmdp : TwoStateStegaCMDP)
    (hp0 : 1 / 2 ≤ cmdp.p 0) (hp1 : 1 / 2 ≤ cmdp.p 1) {a0 a1 : ℝ}
    (ha1_ge : 1 / 2 ≤ a1) (ha10 : a1 ≤ a0) (ha0_lt : a0 < 1) :
    0 ≤ auxZ0 cmdp a0 a1 + auxZ1 cmdp a0 a1 := by
  have ha1_pos : 0 < a1 := by linarith
  have ha0_pos : 0 < a0 := ha1_pos.trans_le ha10
  have ha1_lt : a1 < 1 := ha10.trans_lt ha0_lt
  have h1a0 : 0 < 1 - a0 := sub_pos.2 ha0_lt
  have h1a1 : 0 < 1 - a1 := sub_pos.2 ha1_lt
  have hsplit : auxZ0 cmdp a0 a1 + auxZ1 cmdp a0 a1 =
      2 * Real.log (a1 / (1 - a1)) +
        (1 + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) * Real.log (a0 / a1) +
        (1 - 2 * cmdp.γ + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) *
          Real.log ((1 - a1) / (1 - a0)) := by
    rw [auxZ0_def, auxZ1_def, Real.log_div h1a0.ne' ha0_pos.ne', Real.log_div h1a1.ne' ha1_pos.ne',
      Real.log_div h1a0.ne' h1a1.ne', Real.log_div ha1_pos.ne' h1a1.ne',
      Real.log_div ha0_pos.ne' ha1_pos.ne', Real.log_div h1a1.ne' h1a0.ne']
    ring
  rw [hsplit]
  have hlog0 : 0 ≤ Real.log (a1 / (1 - a1)) := Real.log_nonneg ((one_le_div h1a1).2 (by linarith))
  have hlog1 : 0 ≤ Real.log (a0 / a1) := Real.log_nonneg ((one_le_div ha1_pos).2 ha10)
  have hlog2 : 0 ≤ Real.log ((1 - a1) / (1 - a0)) :=
    Real.log_nonneg ((one_le_div h1a0).2 (by linarith))
  have hc1 : 0 ≤ 1 + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 :=
    add_nonneg (add_nonneg zero_le_one (mul_nonneg cmdp.hγ_nonneg (cmdp.hp 0).1))
      (mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1)
  have hc2 : 0 ≤ 1 - 2 * cmdp.γ + cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by
    have h1 : (1 / 2) * cmdp.γ ≤ cmdp.γ * cmdp.p 0 := by nlinarith [cmdp.hγ_nonneg]
    have h2 : (1 / 2) * cmdp.γ ≤ cmdp.γ * cmdp.p 1 := by nlinarith [cmdp.hγ_nonneg]
    linarith [cmdp.hγ_lt_one]
  exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) hlog0) (mul_nonneg hc1 hlog1))
    (mul_nonneg hc2 hlog2)

private theorem sameSide_regime2_identities (cmdp : TwoStateStegaCMDP) (b : ℝ)
    (hbl : sameSideLowThreshold cmdp ≤ b) (hbh : b < sameSideHighThreshold cmdp) :
    1 / 2 < sameSideMiddleAction cmdp b ∧
      sameSideMiddleAction cmdp b ≤ min (cmdp.p 0) (cmdp.p 1) ∧
      (0 < b → sameSideMiddleAction cmdp b < 1) ∧
      visitationDist cmdp ![sameSideMiddleAction cmdp b, sameSideMiddleAction cmdp b] 0 *
          (cmdp.p 0 - sameSideMiddleAction cmdp b) +
        visitationDist cmdp ![sameSideMiddleAction cmdp b, sameSideMiddleAction cmdp b] 1 *
          (cmdp.p 1 - sameSideMiddleAction cmdp b) = b / 2 := by
  set a := sameSideMiddleAction cmdp b
  have hdenM_pos : 0 < 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by
    have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
    have h2 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1
    linarith [cmdp.hγ_lt_one]
  have hdsum : cmdp.discountedInit 0 + cmdp.discountedInit 1 = 1 - cmdp.γ :=
    cmdp.discountedInit_sum_eq_one_sub
  have hMa : a * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) =
      cmdp.discountedInit 0 * cmdp.p 0 + (cmdp.discountedInit 1 + cmdp.γ) * cmdp.p 1 - b / 2 := by
    dsimp [a]
    rw [sameSideMiddleAction_def, scaleM_def]
    field_simp [hdenM_pos.ne']
    ring
  have ha_gt : 1 / 2 < a := by
    rw [sameSideHighThreshold_def] at hbh
    have hmul : 0 < (a - 1 / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) := by
      have hid : (a - 1 / 2) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) =
          (((2 * cmdp.discountedInit 0 + cmdp.γ) * (cmdp.p 0 - cmdp.p 1) +
            2 * cmdp.p 1 - 1) - b) / 2 := by
        linear_combination hMa + cmdp.p 1 * hdsum
      linarith
    exact (mul_pos_iff_of_pos_right hdenM_pos).1 hmul |> sub_pos.1
  have ha_le : a ≤ min (cmdp.p 0) (cmdp.p 1) := by
    rw [le_min_iff]
    rcases le_or_gt (cmdp.p 0) (cmdp.p 1) with hle | hlt
    · have hbl' := hbl
      rw [sameSideLowThreshold_eq_of_le cmdp hle] at hbl'
      have ha0 : a ≤ cmdp.p 0 := by
        have hmul : 0 ≤ (cmdp.p 0 - a) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) := by
          have hid : (cmdp.p 0 - a) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) =
              (b - 2 * ((1 - cmdp.γ * cmdp.p 0 - cmdp.discountedInit 0) *
                (cmdp.p 1 - cmdp.p 0))) / 2 := by
            linear_combination -hMa - cmdp.p 1 * hdsum
          linarith
        exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_right hdenM_pos).1 hmul)
      exact ⟨ha0, ha0.trans hle⟩
    · have hbl' := hbl
      rw [sameSideLowThreshold_eq_of_lt cmdp hlt] at hbl'
      have ha1 : a ≤ cmdp.p 1 := by
        have hmul : 0 ≤ (cmdp.p 1 - a) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) := by
          have hid : (cmdp.p 1 - a) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) =
              (b - 2 * ((cmdp.discountedInit 0 + cmdp.γ * cmdp.p 1) *
                (cmdp.p 0 - cmdp.p 1))) / 2 := by
            linear_combination -hMa - cmdp.p 1 * hdsum
          linarith
        exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_right hdenM_pos).1 hmul)
      exact ⟨ha1.trans hlt.le, ha1⟩
  refine ⟨ha_gt, ha_le, fun hb_pos ↦ ?_, ?_⟩
  · have hmul : 0 < (1 - a) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) := by
      have hid : (1 - a) * (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) =
          (cmdp.discountedInit 0 + cmdp.γ) * (1 - cmdp.p 0) +
            cmdp.discountedInit 1 * (1 - cmdp.p 1) + b / 2 := by
        linear_combination -hMa - hdsum
      have h1 : 0 ≤ (cmdp.discountedInit 0 + cmdp.γ) * (1 - cmdp.p 0) :=
        mul_nonneg (add_nonneg (cmdp.discountedInit_nonneg 0) cmdp.hγ_nonneg)
          (sub_nonneg.2 (cmdp.hp 0).2)
      have h2 : 0 ≤ cmdp.discountedInit 1 * (1 - cmdp.p 1) :=
        mul_nonneg (cmdp.discountedInit_nonneg 1) (sub_nonneg.2 (cmdp.hp 1).2)
      linarith
    exact sub_pos.1 ((mul_pos_iff_of_pos_right hdenM_pos).1 hmul)
  · rw [visitationDist_zero, visitationDist_one]
    dsimp
    have hden_a : 1 - cmdp.γ * a + cmdp.γ * a = 1 := by ring
    rw [hden_a, div_one, div_one]
    linear_combination -hMa - cmdp.p 1 * hdsum

/-- Membership in `[0, 1]` of `sameSideOptimalAction cmdp b` for all $p_0, p_1 \ge \frac{1}{2}$
and $b \ge 0$. -/
theorem sameSideOptimalAction_mem_Icc (cmdp : TwoStateStegaCMDP)
    (hp0 : 1 / 2 ≤ cmdp.p 0) (hp1 : 1 / 2 ≤ cmdp.p 1) {b : ℝ} (hb : 0 ≤ b) (s : Fin 2) :
    sameSideOptimalAction cmdp b s ∈ Icc (0 : ℝ) 1 := by
  rw [sameSideOptimalAction_def]
  split_ifs with hbl hcase hbh
  · obtain ⟨hgt, hle, _⟩ :=
      eta1Minus_bounds cmdp hb hbl ((abs_half_sub_ge_iff_of_half_le hp0 hp1).1 hcase)
    fin_cases s <;> dsimp
    · exact cmdp.hp 0
    · exact ⟨by linarith, hle.trans (cmdp.hp 1).2⟩
  · have hlt : cmdp.p 1 < cmdp.p 0 :=
      lt_of_not_ge ((abs_half_sub_ge_iff_of_half_le hp0 hp1).not.1 hcase)
    obtain ⟨hgt, hle, _⟩ := eta0Minus_bounds cmdp hp1 hb hbl hlt
    fin_cases s <;> dsimp
    · exact ⟨by linarith, hle.trans (cmdp.hp 0).2⟩
    · exact cmdp.hp 1
  · obtain ⟨hgt, hle, _⟩ :=
      sameSide_regime2_identities cmdp b (not_lt.1 hbl) hbh
    have hmin1 : min (cmdp.p 0) (cmdp.p 1) ≤ 1 := (min_le_left _ _).trans (cmdp.hp 0).2
    fin_cases s <;> dsimp <;> exact ⟨by linarith, hle.trans hmin1⟩
  · fin_cases s <;> norm_num

private theorem sameSideOptimalAction_mem_Ioo_of_pos (cmdp : TwoStateStegaCMDP)
    (hp0 : 1 / 2 ≤ cmdp.p 0) (hp1 : 1 / 2 ≤ cmdp.p 1) {b : ℝ} (hb : 0 < b) (s : Fin 2) :
    sameSideOptimalAction cmdp b s ∈ Ioo (0 : ℝ) 1 := by
  rw [sameSideOptimalAction_def]
  split_ifs with hbl hcase hbh
  · have hle : cmdp.p 0 ≤ cmdp.p 1 := (abs_half_sub_ge_iff_of_half_le hp0 hp1).1 hcase
    obtain ⟨hgt, _, hlt1, _⟩ := eta1Minus_bounds cmdp hb.le hbl hle
    have hp0_lt' : cmdp.p 0 < 1 := lt_of_lt_of_le hgt ((hlt1 hb).le.trans (cmdp.hp 1).2)
    fin_cases s <;> dsimp
    · exact ⟨by linarith, hp0_lt'⟩
    · exact ⟨by linarith, (hlt1 hb).trans_le (cmdp.hp 1).2⟩
  · have hlt : cmdp.p 1 < cmdp.p 0 :=
      lt_of_not_ge ((abs_half_sub_ge_iff_of_half_le hp0 hp1).not.1 hcase)
    obtain ⟨hgt, _, hlt0, _⟩ := eta0Minus_bounds cmdp hp1 hb.le hbl hlt
    have hp1_lt' : cmdp.p 1 < 1 := lt_of_lt_of_le hgt ((hlt0 hb).le.trans (cmdp.hp 0).2)
    fin_cases s <;> dsimp
    · exact ⟨by linarith, (hlt0 hb).trans_le (cmdp.hp 0).2⟩
    · exact ⟨by linarith, hp1_lt'⟩
  · obtain ⟨hgt, _, hlt1, _⟩ :=
      sameSide_regime2_identities cmdp b (not_lt.1 hbl) hbh
    fin_cases s <;> dsimp <;> exact ⟨by linarith, hlt1 hb⟩
  · fin_cases s <;> norm_num

private theorem sameSideOptimalAction_budget_le (cmdp : TwoStateStegaCMDP)
    (hp0 : 1 / 2 ≤ cmdp.p 0) (hp1 : 1 / 2 ≤ cmdp.p 1) {b : ℝ} (hb : 0 ≤ b) :
    visitationDist cmdp (sameSideOptimalAction cmdp b) 0 *
        stegaTV (cmdp.p 0) (sameSideOptimalAction cmdp b 0) +
      visitationDist cmdp (sameSideOptimalAction cmdp b) 1 *
        stegaTV (cmdp.p 1) (sameSideOptimalAction cmdp b 1) ≤ b := by
  rw [sameSideOptimalAction_def]
  split_ifs with hbl hcase hbh
  · have hle : cmdp.p 0 ≤ cmdp.p 1 := (abs_half_sub_ge_iff_of_half_le hp0 hp1).1 hcase
    obtain ⟨hgt, heta_le, _, hden⟩ := eta1Minus_bounds cmdp hb hbl hle
    have hvis : 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * eta1Minus cmdp b ≠ 0 := by
      have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
      have h2 : 0 ≤ cmdp.γ * eta1Minus cmdp b := mul_nonneg cmdp.hγ_nonneg (by linarith)
      linarith [cmdp.hγ_lt_one]
    have hmul := visitationDist_one_mul_sub_eta1Minus cmdp b hden.ne' hvis
    simp only [stegaTV_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sub_self, abs_zero, mul_zero, mul_zero, zero_add, abs_of_nonpos (sub_nonpos.2 heta_le)]
    linarith
  · have hlt : cmdp.p 1 < cmdp.p 0 :=
      lt_of_not_ge ((abs_half_sub_ge_iff_of_half_le hp0 hp1).not.1 hcase)
    obtain ⟨hgt, heta_le, _, hden⟩ := eta0Minus_bounds cmdp hp1 hb hbl hlt
    have hvis : 1 - cmdp.γ * eta0Minus cmdp b + cmdp.γ * cmdp.p 1 ≠ 0 := by
      have h1 : cmdp.γ * eta0Minus cmdp b ≤ cmdp.γ :=
        mul_le_of_le_one_right cmdp.hγ_nonneg (heta_le.trans (cmdp.hp 0).2)
      have h2 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1
      linarith [cmdp.hγ_lt_one]
    have hmul := visitationDist_zero_mul_sub_eta0Minus cmdp b hden.ne' hvis
    simp only [stegaTV_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [sub_self, abs_zero, mul_zero, mul_zero, add_zero, abs_of_nonpos (sub_nonpos.2 heta_le)]
    linarith
  · obtain ⟨_, ha_le, _, hmul⟩ :=
      sameSide_regime2_identities cmdp b (not_lt.1 hbl) hbh
    simp only [stegaTV_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [abs_of_nonpos (sub_nonpos.2 (ha_le.trans (min_le_left _ _))),
      abs_of_nonpos (sub_nonpos.2 (ha_le.trans (min_le_right _ _)))]
    linarith
  · have hbh_le : sameSideHighThreshold cmdp ≤ b := not_lt.1 hbh
    rw [stegaTV_apply, stegaTV_apply, visitationDist_zero, visitationDist_one]
    dsimp
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    have hden_half : (1 : ℝ) - cmdp.γ * (1 / 2) + cmdp.γ * (1 / 2) = 1 := by ring
    rw [hden_half, div_one, div_one]
    rw [sameSideHighThreshold_def] at hbh_le
    linarith

private theorem sameSide_cert_regime1a (cmdp : TwoStateStegaCMDP) (hp0 : 1 / 2 ≤ cmdp.p 0)
    {b : ℝ} (hb : 0 < b) (hbl : b < sameSideLowThreshold cmdp) (hle : cmdp.p 0 ≤ cmdp.p 1) :
    let a1 := eta1Minus cmdp b
    (∀ d' a', P2Feasible cmdp b d' a' →
      p2Objective d' a' ≤ p2Objective (visitationDist cmdp ![cmdp.p 0, a1]) ![cmdp.p 0, a1]) ∧
    (0 < visitationDist cmdp ![cmdp.p 0, a1] 0 →
      0 < visitationDist cmdp ![cmdp.p 0, a1] 1 →
      ∀ d' a', P2Feasible cmdp b d' a' →
        p2Objective d' a' = p2Objective (visitationDist cmdp ![cmdp.p 0, a1]) ![cmdp.p 0, a1] →
        d' = visitationDist cmdp ![cmdp.p 0, a1] ∧ a' = ![cmdp.p 0, a1]) := by
  set a1 := eta1Minus cmdp b
  obtain ⟨hgt, _, hlt1, hden⟩ := eta1Minus_bounds cmdp hb.le hbl hle
  have ha0_pos : 0 < cmdp.p 0 := by linarith
  have ha1_pos : 0 < a1 := by linarith
  have ha1_lt : a1 < 1 := (hlt1 hb).trans_le (cmdp.hp 1).2
  have ha0_lt : cmdp.p 0 < 1 := hgt.trans ha1_lt
  have ha_mem : ∀ s, ![cmdp.p 0, a1] s ∈ Icc (0 : ℝ) 1 := by
    intro s; fin_cases s <;> dsimp <;> exact ⟨by linarith, by linarith⟩
  have hd1 : 0 ≤ visitationDist cmdp ![cmdp.p 0, a1] 1 := visitationDist_nonneg cmdp ha_mem 1
  have hM := scaleM_pos cmdp
  have hz1 : 0 ≤ auxZ1 cmdp (cmdp.p 0) a1 :=
    auxZ1_nonneg_of_half_le cmdp ha0_pos ha0_lt (by linarith) ha1_lt
  have hsum : 0 ≤ auxZ0 cmdp (cmdp.p 0) a1 + auxZ1 cmdp (cmdp.p 0) a1 :=
    auxZ0_add_auxZ1_nonneg_of_le cmdp hp0 hgt.le ha1_lt
  have hdiff : 0 ≤ auxZ1 cmdp (cmdp.p 0) a1 - auxZ0 cmdp (cmdp.p 0) a1 := by
    have hident : auxZ1 cmdp (cmdp.p 0) a1 - auxZ0 cmdp (cmdp.p 0) a1 =
        (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) *
          (Real.log ((1 - cmdp.p 0) / cmdp.p 0) - Real.log ((1 - a1) / a1)) := by
      rw [auxZ0_def, auxZ1_def]; ring
    rw [hident]
    have hMden : 0 < 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by
      have := scaleM_pos cmdp; rw [scaleM_def] at this; exact one_div_pos.1 this
    have hlog : Real.log ((1 - a1) / a1) ≤ Real.log ((1 - cmdp.p 0) / cmdp.p 0) := by
      refine Real.log_le_log (div_pos (sub_pos.2 ha1_lt) ha1_pos) ?_
      rw [div_le_div_iff₀ ha1_pos ha0_pos]
      nlinarith
    exact mul_nonneg hMden.le (sub_nonneg.2 hlog)
  have hmax : max |scaleM cmdp * auxZ0 cmdp (cmdp.p 0) a1|
      |scaleM cmdp * auxZ1 cmdp (cmdp.p 0) a1| = scaleM cmdp * auxZ1 cmdp (cmdp.p 0) a1 := by
    rw [abs_of_nonneg (mul_nonneg hM.le hz1)]
    exact max_eq_right (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  have hvis : 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * a1 ≠ 0 := by
    have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
    have h2 : 0 ≤ cmdp.γ * a1 := mul_nonneg cmdp.hγ_nonneg ha1_pos.le
    linarith [cmdp.hγ_lt_one]
  have hmul := visitationDist_one_mul_sub_eta1Minus cmdp b hden.ne' hvis
  have hbudget : visitationDist cmdp ![cmdp.p 0, a1] 0 * stegaTV (cmdp.p 0) (cmdp.p 0) +
      visitationDist cmdp ![cmdp.p 0, a1] 1 * stegaTV (cmdp.p 1) a1 ≤ b := by
    rw [stegaTV_apply, stegaTV_apply]
    rw [sub_self, abs_zero, mul_zero, mul_zero, zero_add, abs_of_nonpos (by linarith [hlt1 hb])]
    linarith
  have ha0 : -(scaleM cmdp * auxZ0 cmdp (cmdp.p 0) a1) *
      (visitationDist cmdp ![cmdp.p 0, a1] 0 * (cmdp.p 0 - cmdp.p 0)) =
      max |scaleM cmdp * auxZ0 cmdp (cmdp.p 0) a1| |scaleM cmdp * auxZ1 cmdp (cmdp.p 0) a1| *
        |visitationDist cmdp ![cmdp.p 0, a1] 0 * (cmdp.p 0 - cmdp.p 0)| := by simp
  have ha1 : -(scaleM cmdp * auxZ1 cmdp (cmdp.p 0) a1) *
      (visitationDist cmdp ![cmdp.p 0, a1] 1 * (a1 - cmdp.p 1)) =
      max |scaleM cmdp * auxZ0 cmdp (cmdp.p 0) a1| |scaleM cmdp * auxZ1 cmdp (cmdp.p 0) a1| *
        |visitationDist cmdp ![cmdp.p 0, a1] 1 * (a1 - cmdp.p 1)| := by
    rw [hmax, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hd1 (by linarith [hlt1 hb]))]
    ring
  have hsl : max |scaleM cmdp * auxZ0 cmdp (cmdp.p 0) a1|
      |scaleM cmdp * auxZ1 cmdp (cmdp.p 0) a1| *
      (b / 2 - (|visitationDist cmdp ![cmdp.p 0, a1] 0 * (cmdp.p 0 - cmdp.p 0)| +
        |visitationDist cmdp ![cmdp.p 0, a1] 1 * (a1 - cmdp.p 1)|)) = 0 := by
    rw [hmax, sub_self, mul_zero, abs_zero, zero_add,
      abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hd1 (by linarith [hlt1 hb]))]
    have hzero : b / 2 - -(visitationDist cmdp ![cmdp.p 0, a1] 1 * (a1 - cmdp.p 1)) = 0 := by
      linarith
    rw [hzero, mul_zero]
  refine ⟨(p2_isMaxOn_of_dual_certificate cmdp ha0_pos ha0_lt ha1_pos ha1_lt
    hbudget ha0 ha1 hsl).2, fun hd0_pos hd1_pos ↦
    p2_unique_max_of_dual_certificate cmdp ha0_pos ha0_lt ha1_pos ha1_lt
      hd0_pos hd1_pos hbudget ha0 ha1 hsl⟩

private theorem sameSide_cert_regime1b (cmdp : TwoStateStegaCMDP) (hp1 : 1 / 2 ≤ cmdp.p 1)
    {b : ℝ} (hb : 0 < b) (hbl : b < sameSideLowThreshold cmdp) (hlt : cmdp.p 1 < cmdp.p 0) :
    let a0 := eta0Minus cmdp b
    (∀ d' a', P2Feasible cmdp b d' a' →
      p2Objective d' a' ≤ p2Objective (visitationDist cmdp ![a0, cmdp.p 1]) ![a0, cmdp.p 1]) ∧
    (0 < visitationDist cmdp ![a0, cmdp.p 1] 0 →
      0 < visitationDist cmdp ![a0, cmdp.p 1] 1 →
      ∀ d' a', P2Feasible cmdp b d' a' →
        p2Objective d' a' = p2Objective (visitationDist cmdp ![a0, cmdp.p 1]) ![a0, cmdp.p 1] →
        d' = visitationDist cmdp ![a0, cmdp.p 1] ∧ a' = ![a0, cmdp.p 1]) := by
  set a0 := eta0Minus cmdp b
  obtain ⟨hgt, _, hlt0, hden⟩ := eta0Minus_bounds cmdp hp1 hb.le hbl hlt
  have ha1_pos : 0 < cmdp.p 1 := by linarith
  have ha0_pos : 0 < a0 := by linarith
  have ha0_lt : a0 < 1 := (hlt0 hb).trans_le (cmdp.hp 0).2
  have ha1_lt : cmdp.p 1 < 1 := hgt.trans ha0_lt
  have ha_mem : ∀ s, ![a0, cmdp.p 1] s ∈ Icc (0 : ℝ) 1 := by
    intro s; fin_cases s <;> dsimp <;> exact ⟨by linarith, by linarith⟩
  have hd0 : 0 ≤ visitationDist cmdp ![a0, cmdp.p 1] 0 := visitationDist_nonneg cmdp ha_mem 0
  have hM := scaleM_pos cmdp
  have hz0 : 0 ≤ auxZ0 cmdp a0 (cmdp.p 1) :=
    auxZ0_nonneg_of_half_le cmdp hp1 hgt.le ha0_lt
  have hsum : 0 ≤ auxZ0 cmdp a0 (cmdp.p 1) + auxZ1 cmdp a0 (cmdp.p 1) :=
    auxZ0_add_auxZ1_nonneg_of_ge cmdp (by linarith) hp1 hp1 hgt.le ha0_lt
  have hdiff : 0 ≤ auxZ0 cmdp a0 (cmdp.p 1) - auxZ1 cmdp a0 (cmdp.p 1) := by
    have hident : auxZ0 cmdp a0 (cmdp.p 1) - auxZ1 cmdp a0 (cmdp.p 1) =
        (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) *
          (Real.log ((1 - cmdp.p 1) / cmdp.p 1) - Real.log ((1 - a0) / a0)) := by
      rw [auxZ0_def, auxZ1_def]; ring
    rw [hident]
    have hMden : 0 < 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by
      have := scaleM_pos cmdp; rw [scaleM_def] at this; exact one_div_pos.1 this
    have hlog : Real.log ((1 - a0) / a0) ≤ Real.log ((1 - cmdp.p 1) / cmdp.p 1) := by
      refine Real.log_le_log (div_pos (sub_pos.2 ha0_lt) ha0_pos) ?_
      rw [div_le_div_iff₀ ha0_pos ha1_pos]
      nlinarith
    exact mul_nonneg hMden.le (sub_nonneg.2 hlog)
  have hmax : max |scaleM cmdp * auxZ0 cmdp a0 (cmdp.p 1)|
      |scaleM cmdp * auxZ1 cmdp a0 (cmdp.p 1)| = scaleM cmdp * auxZ0 cmdp a0 (cmdp.p 1) := by
    rw [abs_of_nonneg (mul_nonneg hM.le hz0)]
    exact max_eq_left (abs_le.2 ⟨by nlinarith, by nlinarith⟩)
  have hvis : 1 - cmdp.γ * a0 + cmdp.γ * cmdp.p 1 ≠ 0 := by
    have h1 : cmdp.γ * a0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg ha0_lt.le
    have h2 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg ha1_pos.le
    linarith [cmdp.hγ_lt_one]
  have hmul := visitationDist_zero_mul_sub_eta0Minus cmdp b hden.ne' hvis
  have hbudget : visitationDist cmdp ![a0, cmdp.p 1] 0 * stegaTV (cmdp.p 0) a0 +
      visitationDist cmdp ![a0, cmdp.p 1] 1 * stegaTV (cmdp.p 1) (cmdp.p 1) ≤ b := by
    rw [stegaTV_apply, stegaTV_apply]
    rw [sub_self, abs_zero, mul_zero, mul_zero, add_zero, abs_of_nonpos (by linarith [hlt0 hb])]
    linarith
  have ha0 : -(scaleM cmdp * auxZ0 cmdp a0 (cmdp.p 1)) *
      (visitationDist cmdp ![a0, cmdp.p 1] 0 * (a0 - cmdp.p 0)) =
      max |scaleM cmdp * auxZ0 cmdp a0 (cmdp.p 1)| |scaleM cmdp * auxZ1 cmdp a0 (cmdp.p 1)| *
        |visitationDist cmdp ![a0, cmdp.p 1] 0 * (a0 - cmdp.p 0)| := by
    rw [hmax, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hd0 (by linarith [hlt0 hb]))]
    ring
  have ha1 : -(scaleM cmdp * auxZ1 cmdp a0 (cmdp.p 1)) *
      (visitationDist cmdp ![a0, cmdp.p 1] 1 * (cmdp.p 1 - cmdp.p 1)) =
      max |scaleM cmdp * auxZ0 cmdp a0 (cmdp.p 1)| |scaleM cmdp * auxZ1 cmdp a0 (cmdp.p 1)| *
        |visitationDist cmdp ![a0, cmdp.p 1] 1 * (cmdp.p 1 - cmdp.p 1)| := by simp
  have hsl : max |scaleM cmdp * auxZ0 cmdp a0 (cmdp.p 1)|
      |scaleM cmdp * auxZ1 cmdp a0 (cmdp.p 1)| *
      (b / 2 - (|visitationDist cmdp ![a0, cmdp.p 1] 0 * (a0 - cmdp.p 0)| +
        |visitationDist cmdp ![a0, cmdp.p 1] 1 * (cmdp.p 1 - cmdp.p 1)|)) = 0 := by
    rw [hmax, sub_self, mul_zero, abs_zero, add_zero,
      abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hd0 (by linarith [hlt0 hb]))]
    have hzero : b / 2 - -(visitationDist cmdp ![a0, cmdp.p 1] 0 * (a0 - cmdp.p 0)) = 0 := by
      linarith
    rw [hzero, mul_zero]
  refine ⟨(p2_isMaxOn_of_dual_certificate cmdp ha0_pos ha0_lt ha1_pos ha1_lt
    hbudget ha0 ha1 hsl).2, fun hd0_pos hd1_pos ↦
    p2_unique_max_of_dual_certificate cmdp ha0_pos ha0_lt ha1_pos ha1_lt
      hd0_pos hd1_pos hbudget ha0 ha1 hsl⟩

private theorem sameSide_cert_regime2 (cmdp : TwoStateStegaCMDP)
    {b : ℝ} (hb : 0 < b)
    (hbl : sameSideLowThreshold cmdp ≤ b) (hbh : b < sameSideHighThreshold cmdp) :
    let a := sameSideMiddleAction cmdp b
    (∀ d' a', P2Feasible cmdp b d' a' →
      p2Objective d' a' ≤ p2Objective (visitationDist cmdp ![a, a]) ![a, a]) ∧
    (0 < visitationDist cmdp ![a, a] 0 →
      0 < visitationDist cmdp ![a, a] 1 →
      ∀ d' a', P2Feasible cmdp b d' a' →
        p2Objective d' a' = p2Objective (visitationDist cmdp ![a, a]) ![a, a] →
        d' = visitationDist cmdp ![a, a] ∧ a' = ![a, a]) := by
  set a := sameSideMiddleAction cmdp b
  obtain ⟨hgt, hle, hlt1, hmul⟩ := sameSide_regime2_identities cmdp b hbl hbh
  have ha_pos : 0 < a := by linarith
  have ha_lt : a < 1 := hlt1 hb
  have ha_mem : ∀ s, ![a, a] s ∈ Icc (0 : ℝ) 1 := by
    intro s; fin_cases s <;> dsimp <;> exact ⟨by linarith, by linarith⟩
  have hd0 : 0 ≤ visitationDist cmdp ![a, a] 0 := visitationDist_nonneg cmdp ha_mem 0
  have hd1 : 0 ≤ visitationDist cmdp ![a, a] 1 := visitationDist_nonneg cmdp ha_mem 1
  have hM := scaleM_pos cmdp
  have hz0_eq : auxZ0 cmdp a a = -Real.log ((1 - a) / a) := by
    rw [auxZ0_def, div_self (sub_pos.2 ha_lt).ne', Real.log_one]; ring
  have hz1_eq : auxZ1 cmdp a a = -Real.log ((1 - a) / a) := by
    rw [auxZ1_def, div_self (sub_pos.2 ha_lt).ne', Real.log_one]; ring
  have hlog_nn : 0 ≤ -Real.log ((1 - a) / a) := by
    rw [neg_nonneg]
    exact Real.log_nonpos (div_pos (sub_pos.2 ha_lt) ha_pos).le
      ((div_le_one ha_pos).2 (by linarith))
  have hmax : max |scaleM cmdp * auxZ0 cmdp a a| |scaleM cmdp * auxZ1 cmdp a a| =
      scaleM cmdp * (-Real.log ((1 - a) / a)) := by
    rw [hz0_eq, hz1_eq, max_self, abs_of_nonneg (mul_nonneg hM.le hlog_nn)]
  have hbudget : visitationDist cmdp ![a, a] 0 * stegaTV (cmdp.p 0) a +
      visitationDist cmdp ![a, a] 1 * stegaTV (cmdp.p 1) a ≤ b := by
    rw [stegaTV_apply, stegaTV_apply]
    rw [abs_of_nonpos (sub_nonpos.2 (hle.trans (min_le_left _ _))),
      abs_of_nonpos (sub_nonpos.2 (hle.trans (min_le_right _ _)))]
    linarith
  have ha0 : -(scaleM cmdp * auxZ0 cmdp a a) *
      (visitationDist cmdp ![a, a] 0 * (a - cmdp.p 0)) =
      max |scaleM cmdp * auxZ0 cmdp a a| |scaleM cmdp * auxZ1 cmdp a a| *
        |visitationDist cmdp ![a, a] 0 * (a - cmdp.p 0)| := by
    have h0_np : visitationDist cmdp ![a, a] 0 * (a - cmdp.p 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hd0 (by linarith [hle.trans (min_le_left _ _)])
    rw [hmax, hz0_eq, abs_of_nonpos h0_np]
    ring
  have ha1 : -(scaleM cmdp * auxZ1 cmdp a a) *
      (visitationDist cmdp ![a, a] 1 * (a - cmdp.p 1)) =
      max |scaleM cmdp * auxZ0 cmdp a a| |scaleM cmdp * auxZ1 cmdp a a| *
        |visitationDist cmdp ![a, a] 1 * (a - cmdp.p 1)| := by
    have h1_np : visitationDist cmdp ![a, a] 1 * (a - cmdp.p 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hd1 (by linarith [hle.trans (min_le_right _ _)])
    rw [hmax, hz1_eq, abs_of_nonpos h1_np]
    ring
  have hsl : max |scaleM cmdp * auxZ0 cmdp a a| |scaleM cmdp * auxZ1 cmdp a a| *
      (b / 2 - (|visitationDist cmdp ![a, a] 0 * (a - cmdp.p 0)| +
        |visitationDist cmdp ![a, a] 1 * (a - cmdp.p 1)|)) = 0 := by
    rw [hmax]
    have h0_le : visitationDist cmdp ![a, a] 0 * (a - cmdp.p 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hd0 (by linarith [hle.trans (min_le_left _ _)])
    have h1_le : visitationDist cmdp ![a, a] 1 * (a - cmdp.p 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hd1 (by linarith [hle.trans (min_le_right _ _)])
    rw [abs_of_nonpos h0_le, abs_of_nonpos h1_le]
    have hzero : b / 2 - (-(visitationDist cmdp ![a, a] 0 * (a - cmdp.p 0)) +
        -(visitationDist cmdp ![a, a] 1 * (a - cmdp.p 1))) = 0 := by linarith
    rw [hzero, mul_zero]
  refine ⟨(p2_isMaxOn_of_dual_certificate cmdp ha_pos ha_lt ha_pos ha_lt
    hbudget ha0 ha1 hsl).2, fun hd0_pos hd1_pos ↦
    p2_unique_max_of_dual_certificate cmdp ha_pos ha_lt ha_pos ha_lt
      hd0_pos hd1_pos hbudget ha0 ha1 hsl⟩

private theorem sameSide_cert_regime3 (cmdp : TwoStateStegaCMDP)
    (hp0 : 1 / 2 ≤ cmdp.p 0) (hp1 : 1 / 2 ≤ cmdp.p 1)
    {b : ℝ} (hbh : sameSideHighThreshold cmdp ≤ b) :
    (∀ d' a', P2Feasible cmdp b d' a' →
      p2Objective d' a' ≤
        p2Objective (visitationDist cmdp ![1 / 2, 1 / 2]) ![1 / 2, 1 / 2]) ∧
    (0 < visitationDist cmdp ![1 / 2, 1 / 2] 0 →
      0 < visitationDist cmdp ![1 / 2, 1 / 2] 1 →
      ∀ d' a', P2Feasible cmdp b d' a' →
        p2Objective d' a' =
          p2Objective (visitationDist cmdp ![1 / 2, 1 / 2]) ![1 / 2, 1 / 2] →
        d' = visitationDist cmdp ![1 / 2, 1 / 2] ∧ a' = ![1 / 2, 1 / 2]) := by
  have hz0_eq : auxZ0 cmdp (1 / 2) (1 / 2) = 0 := by rw [auxZ0_def]; norm_num
  have hz1_eq : auxZ1 cmdp (1 / 2) (1 / 2) = 0 := by rw [auxZ1_def]; norm_num
  have hbudget : visitationDist cmdp ![1 / 2, 1 / 2] 0 * stegaTV (cmdp.p 0) (1 / 2) +
      visitationDist cmdp ![1 / 2, 1 / 2] 1 * stegaTV (cmdp.p 1) (1 / 2) ≤ b := by
    rw [stegaTV_apply, stegaTV_apply, visitationDist_zero, visitationDist_one]
    dsimp
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    have hden_half : (1 : ℝ) - cmdp.γ * (1 / 2) + cmdp.γ * (1 / 2) = 1 := by ring
    rw [hden_half, div_one, div_one]
    rw [sameSideHighThreshold_def] at hbh
    linarith
  have hmax0 : max |scaleM cmdp * auxZ0 cmdp (1 / 2) (1 / 2)|
      |scaleM cmdp * auxZ1 cmdp (1 / 2) (1 / 2)| = 0 := by
    rw [hz0_eq, hz1_eq]
    simp
  have ha0 : -(scaleM cmdp * auxZ0 cmdp (1 / 2) (1 / 2)) *
      (visitationDist cmdp ![1 / 2, 1 / 2] 0 * (1 / 2 - cmdp.p 0)) =
      max |scaleM cmdp * auxZ0 cmdp (1 / 2) (1 / 2)|
        |scaleM cmdp * auxZ1 cmdp (1 / 2) (1 / 2)| *
        |visitationDist cmdp ![1 / 2, 1 / 2] 0 * (1 / 2 - cmdp.p 0)| := by
    rw [hmax0, hz0_eq]; ring
  have ha1 : -(scaleM cmdp * auxZ1 cmdp (1 / 2) (1 / 2)) *
      (visitationDist cmdp ![1 / 2, 1 / 2] 1 * (1 / 2 - cmdp.p 1)) =
      max |scaleM cmdp * auxZ0 cmdp (1 / 2) (1 / 2)|
        |scaleM cmdp * auxZ1 cmdp (1 / 2) (1 / 2)| *
        |visitationDist cmdp ![1 / 2, 1 / 2] 1 * (1 / 2 - cmdp.p 1)| := by
    rw [hmax0, hz1_eq]; ring
  have hsl : max |scaleM cmdp * auxZ0 cmdp (1 / 2) (1 / 2)|
      |scaleM cmdp * auxZ1 cmdp (1 / 2) (1 / 2)| *
      (b / 2 - (|visitationDist cmdp ![1 / 2, 1 / 2] 0 * (1 / 2 - cmdp.p 0)| +
        |visitationDist cmdp ![1 / 2, 1 / 2] 1 * (1 / 2 - cmdp.p 1)|)) = 0 := by
    rw [hmax0, zero_mul]
  refine ⟨(p2_isMaxOn_of_dual_certificate cmdp (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hbudget ha0 ha1 hsl).2, fun hd0_pos hd1_pos ↦
    p2_unique_max_of_dual_certificate cmdp (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hd0_pos hd1_pos hbudget ha0 ha1 hsl⟩

/-- Primal $\mathbf{P2}$-feasibility of `(visitationDist cmdp a, a)` for
`a = sameSideOptimalAction cmdp b` whenever $p_0, p_1 \ge \frac{1}{2}$ and $b \ge 0$. -/
theorem sameSideOptimalAction_p2Feasible (cmdp : TwoStateStegaCMDP)
    (hp0 : 1 / 2 ≤ cmdp.p 0) (hp1 : 1 / 2 ≤ cmdp.p 1) {b : ℝ} (hb : 0 ≤ b) :
    P2Feasible cmdp b (visitationDist cmdp (sameSideOptimalAction cmdp b))
      (sameSideOptimalAction cmdp b) := by
  have ha_mem := sameSideOptimalAction_mem_Icc cmdp hp0 hp1 hb
  exact ⟨visitationDist_flow_eq cmdp ha_mem, visitationDist_sum_eq_one cmdp ha_mem,
    sameSideOptimalAction_budget_le cmdp hp0 hp1 hb, visitationDist_nonneg cmdp ha_mem, ha_mem⟩

private theorem sameSideOptimalAction_p2Objective_zero (cmdp : TwoStateStegaCMDP)
    (hp0 : 1 / 2 ≤ cmdp.p 0) (hp1 : 1 / 2 ≤ cmdp.p 1) :
    p2Objective (visitationDist cmdp (sameSideOptimalAction cmdp 0))
        (sameSideOptimalAction cmdp 0) =
      p2Objective (visitationDist cmdp cmdp.p) cmdp.p := by
  have hfeas := sameSideOptimalAction_p2Feasible cmdp hp0 hp1 le_rfl
  set d := visitationDist cmdp (sameSideOptimalAction cmdp 0)
  set a := sameSideOptimalAction cmdp 0
  rcases hfeas with ⟨hflow, hsum, _, hd, _⟩
  have htv0 : d 0 * stegaTV (cmdp.p 0) (a 0) = 0 :=
    le_antisymm (by linarith [mul_nonneg (hd 1) (stegaTV_nonneg (cmdp.p 1) (a 1))])
      (mul_nonneg (hd 0) (stegaTV_nonneg (cmdp.p 0) (a 0)))
  have htv1 : d 1 * stegaTV (cmdp.p 1) (a 1) = 0 :=
    le_antisymm (by linarith [mul_nonneg (hd 0) (stegaTV_nonneg (cmdp.p 0) (a 0))])
      (mul_nonneg (hd 1) (stegaTV_nonneg (cmdp.p 1) (a 1)))
  have ha0 : a 0 = cmdp.p 0 ∨ d 0 = 0 := by
    rcases mul_eq_zero.1 htv0 with h | h
    · exact Or.inr h
    · exact Or.inl ((stegaTV_eq_zero_iff (cmdp.p 0) (a 0)).1 h)
  have ha1 : a 1 = cmdp.p 1 ∨ d 1 = 0 := by
    rcases mul_eq_zero.1 htv1 with h | h
    · exact Or.inr h
    · exact Or.inl ((stegaTV_eq_zero_iff (cmdp.p 1) (a 1)).1 h)
  have hda0 : a 0 * d 0 = cmdp.p 0 * d 0 := by rcases ha0 with h | h <;> simp [h]
  have hda1 : a 1 * d 1 = cmdp.p 1 * d 1 := by rcases ha1 with h | h <;> simp [h]
  have hflow_p : (1 - cmdp.γ * cmdp.p 0) * d 0 - cmdp.γ * cmdp.p 1 * d 1 =
      cmdp.discountedInit 0 := by
    linear_combination hflow + cmdp.γ * hda0 + cmdp.γ * hda1
  have hd_eq : d = visitationDist cmdp cmdp.p :=
    (p2_flow_iff_eq_visitationDist cmdp cmdp.hp).1 ⟨hflow_p, hsum⟩
  rw [p2Objective_def, p2Objective_def]
  have he0 : d 0 * Real.binEntropy (a 0) =
      visitationDist cmdp cmdp.p 0 * Real.binEntropy (cmdp.p 0) := by
    rcases ha0 with h | h
    · rw [h, hd_eq]
    · rw [hd_eq] at h; rw [hd_eq, h, zero_mul, zero_mul]
  have he1 : d 1 * Real.binEntropy (a 1) =
      visitationDist cmdp cmdp.p 1 * Real.binEntropy (cmdp.p 1) := by
    rcases ha1 with h | h
    · rw [h, hd_eq]
    · rw [hd_eq] at h; rw [hd_eq, h, zero_mul, zero_mul]
  rw [he0, he1]

/-- **Theorem 2**: when $p_0, p_1 \ge \frac{1}{2}$ and $b \ge 0$, the
closed-form policy `sameSideOptimalAction cmdp b` and its induced visitation distribution are
globally optimal for $\mathbf{P2}$ across all three budget regimes `[0, b_l)`, `[b_l, b_h)`, and
`[b_h, ∞)`. -/
theorem sameSideOptimalAction_isP2Optimal (cmdp : TwoStateStegaCMDP)
    (hp0 : 1 / 2 ≤ cmdp.p 0) (hp1 : 1 / 2 ≤ cmdp.p 1) {b : ℝ} (hb : 0 ≤ b) :
    IsP2Optimal cmdp b (visitationDist cmdp (sameSideOptimalAction cmdp b))
      (sameSideOptimalAction cmdp b) := by
  have hfeas := sameSideOptimalAction_p2Feasible cmdp hp0 hp1 hb
  refine ⟨hfeas, fun d' a' hfeas' ↦ ?_⟩
  rcases hb.eq_or_lt with rfl | hb_pos
  · have hzero := p2_isMaxOn_zero_budget cmdp
    exact (hzero.2 d' a' hfeas').trans_eq (sameSideOptimalAction_p2Objective_zero cmdp hp0 hp1).symm
  · rw [sameSideOptimalAction_def]
    split_ifs with hbl hcase hbh
    · exact (sameSide_cert_regime1a cmdp hp0 hb_pos hbl
        ((abs_half_sub_ge_iff_of_half_le hp0 hp1).1 hcase)).1 d' a' hfeas'
    · exact (sameSide_cert_regime1b cmdp hp1 hb_pos hbl
        (lt_of_not_ge ((abs_half_sub_ge_iff_of_half_le hp0 hp1).not.1 hcase))).1 d' a' hfeas'
    · exact (sameSide_cert_regime2 cmdp hb_pos (not_lt.1 hbl) hbh).1 d' a' hfeas'
    · exact (sameSide_cert_regime3 cmdp hp0 hp1 (not_lt.1 hbh)).1 d' a' hfeas'

/-- **Theorem 2** (`\label{thm:p0p1sameside}`, occupancy-measure form for $\mathbf{P1}$ and
stationary trajectory policy): when $p_0, p_1 \ge \frac{1}{2}$ and $b \ge 0$, the deterministic
stationary policy `fun s ↦ Measure.dirac (sameSideOptimalAction cmdp b s)` induces an optimal
occupancy measure `occupancyOfPolicy` for $\mathbf{P1}$. -/
theorem sameSideOptimalAction_isP1Optimal (cmdp : TwoStateStegaCMDP)
    (hp0 : 1 / 2 ≤ cmdp.p 0) (hp1 : 1 / 2 ≤ cmdp.p 1) {b : ℝ} (hb : 0 ≤ b) :
    IsP1Optimal cmdp b
      (occupancyOfPolicy cmdp (fun s ↦ Measure.dirac (sameSideOptimalAction cmdp b s))) := by
  rw [occupancyOfPolicy_dirac cmdp (sameSideOptimalAction_mem_Icc cmdp hp0 hp1 hb)]
  exact isP1Optimal_diracOccupancy cmdp (sameSideOptimalAction_isP2Optimal cmdp hp0 hp1 hb)

/-- Strict uniqueness of the optimal action pair in Theorem 2 whenever both states have positive
visitation frequency `0 < visitationDist cmdp (sameSideOptimalAction cmdp b) s`. -/
theorem sameSideOptimalAction_unique_of_pos (cmdp : TwoStateStegaCMDP)
    (hp0 : 1 / 2 ≤ cmdp.p 0) (hp1 : 1 / 2 ≤ cmdp.p 1) {b : ℝ} (hb : 0 ≤ b)
    (hd0_pos : 0 < visitationDist cmdp (sameSideOptimalAction cmdp b) 0)
    (hd1_pos : 0 < visitationDist cmdp (sameSideOptimalAction cmdp b) 1)
    {d' a' : Fin 2 → ℝ} (hfeas' : P2Feasible cmdp b d' a')
    (heq' : p2Objective d' a' =
      p2Objective (visitationDist cmdp (sameSideOptimalAction cmdp b))
        (sameSideOptimalAction cmdp b)) :
    d' = visitationDist cmdp (sameSideOptimalAction cmdp b) ∧
      a' = sameSideOptimalAction cmdp b := by
  rcases hb.eq_or_lt with rfl | hb_pos
  · have hfeas := sameSideOptimalAction_p2Feasible cmdp hp0 hp1 le_rfl
    set a := sameSideOptimalAction cmdp 0
    have htv0 : visitationDist cmdp a 0 * stegaTV (cmdp.p 0) (a 0) = 0 :=
      le_antisymm
        (by linarith [mul_nonneg hd1_pos.le (stegaTV_nonneg (cmdp.p 1) (a 1)), hfeas.2.2.1])
        (mul_nonneg hd0_pos.le (stegaTV_nonneg (cmdp.p 0) (a 0)))
    have htv1 : visitationDist cmdp a 1 * stegaTV (cmdp.p 1) (a 1) = 0 :=
      le_antisymm
        (by linarith [mul_nonneg hd0_pos.le (stegaTV_nonneg (cmdp.p 0) (a 0)), hfeas.2.2.1])
        (mul_nonneg hd1_pos.le (stegaTV_nonneg (cmdp.p 1) (a 1)))
    have ha0 : a 0 = cmdp.p 0 :=
      (stegaTV_eq_zero_iff (cmdp.p 0) (a 0)).1 ((mul_eq_zero.1 htv0).resolve_left hd0_pos.ne')
    have ha1 : a 1 = cmdp.p 1 :=
      (stegaTV_eq_zero_iff (cmdp.p 1) (a 1)).1 ((mul_eq_zero.1 htv1).resolve_left hd1_pos.ne')
    have ha_eq : a = cmdp.p := by ext s; fin_cases s <;> simp [ha0, ha1]
    rw [ha_eq] at hd0_pos hd1_pos ⊢
    rcases hfeas' with ⟨hflow', hsum', htv', hd', ha'⟩
    have htv0' : d' 0 * stegaTV (cmdp.p 0) (a' 0) = 0 :=
      le_antisymm (by linarith [mul_nonneg (hd' 1) (stegaTV_nonneg (cmdp.p 1) (a' 1))])
        (mul_nonneg (hd' 0) (stegaTV_nonneg (cmdp.p 0) (a' 0)))
    have htv1' : d' 1 * stegaTV (cmdp.p 1) (a' 1) = 0 :=
      le_antisymm (by linarith [mul_nonneg (hd' 0) (stegaTV_nonneg (cmdp.p 0) (a' 0))])
        (mul_nonneg (hd' 1) (stegaTV_nonneg (cmdp.p 1) (a' 1)))
    have hda0 : a' 0 * d' 0 = cmdp.p 0 * d' 0 := by
      rcases mul_eq_zero.1 htv0' with h | h
      · simp [h]
      · simp [(stegaTV_eq_zero_iff (cmdp.p 0) (a' 0)).1 h]
    have hda1 : a' 1 * d' 1 = cmdp.p 1 * d' 1 := by
      rcases mul_eq_zero.1 htv1' with h | h
      · simp [h]
      · simp [(stegaTV_eq_zero_iff (cmdp.p 1) (a' 1)).1 h]
    have hflow_p : (1 - cmdp.γ * cmdp.p 0) * d' 0 - cmdp.γ * cmdp.p 1 * d' 1 =
        cmdp.discountedInit 0 := by
      linear_combination hflow' + cmdp.γ * hda0 + cmdp.γ * hda1
    have hd_eq : d' = visitationDist cmdp cmdp.p :=
      (p2_flow_iff_eq_visitationDist cmdp cmdp.hp).1 ⟨hflow_p, hsum'⟩
    refine ⟨hd_eq, ?_⟩
    have ha0' : a' 0 = cmdp.p 0 :=
      (stegaTV_eq_zero_iff (cmdp.p 0) (a' 0)).1
        ((mul_eq_zero.1 htv0').resolve_left (hd_eq ▸ hd0_pos).ne')
    have ha1' : a' 1 = cmdp.p 1 :=
      (stegaTV_eq_zero_iff (cmdp.p 1) (a' 1)).1
        ((mul_eq_zero.1 htv1').resolve_left (hd_eq ▸ hd1_pos).ne')
    ext s; fin_cases s <;> simp [ha0', ha1']
  · rw [sameSideOptimalAction_def] at hd0_pos hd1_pos heq' ⊢
    split_ifs at hd0_pos hd1_pos heq' ⊢ with hbl hcase hbh
    · exact (sameSide_cert_regime1a cmdp hp0 hb_pos hbl
        ((abs_half_sub_ge_iff_of_half_le hp0 hp1).1 hcase)).2 hd0_pos hd1_pos d' a' hfeas' heq'
    · exact (sameSide_cert_regime1b cmdp hp1 hb_pos hbl
        (lt_of_not_ge ((abs_half_sub_ge_iff_of_half_le hp0 hp1).not.1 hcase))).2
        hd0_pos hd1_pos d' a' hfeas' heq'
    · exact (sameSide_cert_regime2 cmdp hb_pos (not_lt.1 hbl) hbh).2
        hd0_pos hd1_pos d' a' hfeas' heq'
    · exact (sameSide_cert_regime3 cmdp hp0 hp1 (not_lt.1 hbh)).2
        hd0_pos hd1_pos d' a' hfeas' heq'

/-- Intended-domain instantiation on `benchmarkSameSideCMDP` (`p = (7/10, 9/10)`,
`initDist = (4/5, 1/5)`, `γ = 1/2`): thresholds equal `b_l = 1/10` and `b_h = 27/50`, and
`sameSideOptimalAction` evaluates to `(7/10, 167/210)`, `(67/110, 67/110)`, and `(1/2, 1/2)` in
the three regimes `b = 1/20`, `b = 3/10`, and `b = 3/5`. -/
theorem benchmarkSameSideCMDP_optimal :
    sameSideLowThreshold benchmarkSameSideCMDP = 1 / 10 ∧
      sameSideHighThreshold benchmarkSameSideCMDP = 27 / 50 ∧
      sameSideOptimalAction benchmarkSameSideCMDP (1 / 20) = ![7 / 10, 167 / 210] ∧
      sameSideOptimalAction benchmarkSameSideCMDP (3 / 10) = ![67 / 110, 67 / 110] ∧
      sameSideOptimalAction benchmarkSameSideCMDP (3 / 5) = ![1 / 2, 1 / 2] ∧
      ∀ b ≥ 0, IsP2Optimal benchmarkSameSideCMDP b
        (visitationDist benchmarkSameSideCMDP (sameSideOptimalAction benchmarkSameSideCMDP b))
        (sameSideOptimalAction benchmarkSameSideCMDP b) := by
  have hp0_eq : benchmarkSameSideCMDP.p 0 = 7 / 10 := rfl
  have hp1_eq : benchmarkSameSideCMDP.p 1 = 9 / 10 := rfl
  have hp0 : (1 / 2 : ℝ) ≤ benchmarkSameSideCMDP.p 0 := by rw [hp0_eq]; norm_num
  have hp1 : (1 / 2 : ℝ) ≤ benchmarkSameSideCMDP.p 1 := by rw [hp1_eq]; norm_num
  have hγ_eq : benchmarkSameSideCMDP.γ = 1 / 2 := rfl
  have hinit0 : benchmarkSameSideCMDP.discountedInit 0 = 2 / 5 :=
    benchmarkSameSideCMDP_eq_and_init.1
  have hinit1 : benchmarkSameSideCMDP.discountedInit 1 = 1 / 10 := by
    have := benchmarkSameSideCMDP.discountedInit_sum_eq_one_sub
    linarith
  have hM : scaleM benchmarkSameSideCMDP = 10 / 11 := by
    rw [scaleM_def, hp0_eq, hp1_eq, hγ_eq]
    norm_num
  have hbl : sameSideLowThreshold benchmarkSameSideCMDP = 1 / 10 := by
    rw [sameSideLowThreshold_def, hinit0, hp0_eq, hp1_eq, hγ_eq]
    norm_num
  have hbh : sameSideHighThreshold benchmarkSameSideCMDP = 27 / 50 := by
    rw [sameSideHighThreshold_def, hinit0, hp0_eq, hp1_eq, hγ_eq]
    norm_num
  refine ⟨hbl, hbh, ?_, ?_, ?_, fun b hb ↦ sameSideOptimalAction_isP2Optimal _ hp0 hp1 hb⟩
  · have h1 : (1 / 20 : ℝ) < sameSideLowThreshold benchmarkSameSideCMDP := by rw [hbl]; norm_num
    have h2 : |1 / 2 - benchmarkSameSideCMDP.p 1| ≥ |1 / 2 - benchmarkSameSideCMDP.p 0| := by
      rw [hp0_eq, hp1_eq]; norm_num
    have heta : eta1Minus benchmarkSameSideCMDP (1 / 20) = 167 / 210 := by
      rw [eta1Minus_def, hinit0, hp0_eq, hp1_eq, hγ_eq]
      norm_num
    rw [sameSideOptimalAction_def]
    split_ifs
    rw [hp0_eq, heta]
  · have h1 : ¬((3 / 10 : ℝ) < sameSideLowThreshold benchmarkSameSideCMDP) := by
      rw [hbl]; norm_num
    have h2 : (3 / 10 : ℝ) < sameSideHighThreshold benchmarkSameSideCMDP := by
      rw [hbh]; norm_num
    have hmid : sameSideMiddleAction benchmarkSameSideCMDP (3 / 10) = 67 / 110 := by
      rw [sameSideMiddleAction_def, hM, hinit0, hinit1, hp0_eq, hp1_eq, hγ_eq]
      norm_num
    rw [sameSideOptimalAction_def]
    split_ifs
    simp [hmid]
  · have h1 : ¬((3 / 5 : ℝ) < sameSideLowThreshold benchmarkSameSideCMDP) := by
      rw [hbl]; norm_num
    have h2 : ¬((3 / 5 : ℝ) < sameSideHighThreshold benchmarkSameSideCMDP) := by
      rw [hbh]; norm_num
    rw [sameSideOptimalAction_def]
    split_ifs
    simp

end SameSideTheorem2

end Papers.arxiv_2502_01827
