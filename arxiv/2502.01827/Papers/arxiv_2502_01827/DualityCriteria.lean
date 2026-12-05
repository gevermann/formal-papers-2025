module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yu-Shin Huang, Chao Tian, Krishna Narayanan, and Lizhong Zheng, "Relatively-Secure LLM-Based
Steganography via Constrained Markov Decision Processes", arXiv:2502.01827 (v1),
https://arxiv.org/abs/2502.01827v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2502_01827.Formulation

/-!
# Tangent-Line and KKT Duality Optimality Criteria for Steganography CMDPs

Global tangent-line upper bounds on binary entropy perspective functions, KKT optimality and strict
uniqueness certificates for interior policies, zero-budget uniqueness, and canonical non-degenerate
benchmark CMDP instances (`arXiv:2502.01827v1`, Section III.B and Appendix B).

## Main declarations

* `Papers.arxiv_2502_01827.scaleM`, `Papers.arxiv_2502_01827.auxZ0`,
  `Papers.arxiv_2502_01827.auxZ1`: KKT multiplier building blocks
  $M = 1 / (1 - \gamma p_0 + \gamma p_1)$ and $z_0(a_0, a_1), z_1(a_0, a_1)$ (Eqs. (36), (77),
  and (79)).
* `Papers.arxiv_2502_01827.p2_isMaxOn_of_dual_certificate`: global optimality of an interior
  action pair `(a0, a1) ∈ (0, 1)^2` satisfying primal feasibility and KKT alignment.
* `Papers.arxiv_2502_01827.p2_unique_max_of_dual_certificate`: strict uniqueness of the optimal
  policy when both states have positive visitation frequency.
* `Papers.arxiv_2502_01827.p2_isMaxOn_zero_budget`: global optimality of `a = cmdp.p` at zero
  budget `b = 0`.
* `Papers.arxiv_2502_01827.benchmarkSameSideCMDP`,
  `Papers.arxiv_2502_01827.benchmarkDiffSideCMDP`: canonical non-degenerate two-state
  steganography CMDPs from Figure 4 of `arXiv:2502.01827v1`.

## Source correspondence

* Appendix B (`\label{pf:thm2}`, Eqs. (49)–(80)): `scaleM`, `auxZ0`, `auxZ1`,
  `p2_isMaxOn_of_dual_certificate`, `p2_unique_max_of_dual_certificate`,
  `p2_isMaxOn_zero_budget`.
* Section III.B, Figure 4: `benchmarkSameSideCMDP`,
  `benchmarkDiffSideCMDP`.

## Formalization Notes

None in the dual optimality framework itself; see `README.md#formalization-notes` for
discrepancies in Eq. (32), Appendix B.2, and Appendix C.
-/

@[expose] public section

noncomputable section

open Set

namespace Papers.arxiv_2502_01827

/-! ### Tangent-Line and KKT Duality Optimality Criteria -/

section DualityOptimality

private theorem binEntropy_le_tangent {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.binEntropy a ≤ -a * Real.log u - (1 - a) * Real.log (1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.2 hu1
  rcases ha0.eq_or_lt with rfl | ha0_pos
  · simp only [Real.binEntropy_zero, neg_zero, zero_mul, sub_zero, one_mul, zero_sub,
      Left.nonneg_neg_iff]
    exact Real.log_nonpos h1u.le (by linarith)
  rcases ha1.eq_or_lt with rfl | ha1_lt
  · simp only [Real.binEntropy_one, sub_self, zero_mul, sub_zero, neg_mul, one_mul,
      Left.nonneg_neg_iff]
    exact Real.log_nonpos hu0.le hu1.le
  have h1a : 0 < 1 - a := sub_pos.2 ha1_lt
  have hlog1 : Real.log (u / a) ≤ u / a - 1 := Real.log_le_sub_one_of_pos (div_pos hu0 ha0_pos)
  have hlog2 : Real.log ((1 - u) / (1 - a)) ≤ (1 - u) / (1 - a) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1u h1a)
  have hm1 : a * Real.log u - a * Real.log a ≤ u - a := by
    have h := mul_le_mul_of_nonneg_left hlog1 ha0_pos.le
    rw [Real.log_div hu0.ne' ha0_pos.ne'] at h
    calc
      a * Real.log u - a * Real.log a = a * (Real.log u - Real.log a) := by ring
      _ ≤ a * (u / a - 1) := h
      _ = u - a := by field_simp [ha0_pos.ne']
  have hm2 : (1 - a) * Real.log (1 - u) - (1 - a) * Real.log (1 - a) ≤ (1 - u) - (1 - a) := by
    have h := mul_le_mul_of_nonneg_left hlog2 h1a.le
    rw [Real.log_div h1u.ne' h1a.ne'] at h
    calc
      (1 - a) * Real.log (1 - u) - (1 - a) * Real.log (1 - a)
          = (1 - a) * (Real.log (1 - u) - Real.log (1 - a)) := by ring
      _ ≤ (1 - a) * ((1 - u) / (1 - a) - 1) := h
      _ = (1 - u) - (1 - a) := by field_simp [h1a.ne']
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  linarith

private theorem binEntropy_lt_tangent_of_ne {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hne : a ≠ u) :
    Real.binEntropy a < -a * Real.log u - (1 - a) * Real.log (1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.2 hu1
  rcases ha0.eq_or_lt with rfl | ha0_pos
  · simp only [Real.binEntropy_zero, neg_zero, zero_mul, sub_zero, one_mul, zero_sub]
    exact neg_pos.2 (Real.log_neg h1u (by linarith))
  rcases ha1.eq_or_lt with rfl | ha1_lt
  · simp only [Real.binEntropy_one, sub_self, zero_mul, sub_zero, neg_mul, one_mul]
    exact neg_pos.2 (Real.log_neg hu0 hu1)
  have h1a : 0 < 1 - a := sub_pos.2 ha1_lt
  have hdiv_ne : u / a ≠ 1 := by
    intro heq
    exact hne ((div_eq_one_iff_eq ha0_pos.ne').1 heq).symm
  have hlog1 : Real.log (u / a) < u / a - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hu0 ha0_pos) hdiv_ne
  have hlog2 : Real.log ((1 - u) / (1 - a)) ≤ (1 - u) / (1 - a) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1u h1a)
  have hm1 : a * Real.log u - a * Real.log a < u - a := by
    have h := mul_lt_mul_of_pos_left hlog1 ha0_pos
    rw [Real.log_div hu0.ne' ha0_pos.ne'] at h
    calc
      a * Real.log u - a * Real.log a = a * (Real.log u - Real.log a) := by ring
      _ < a * (u / a - 1) := h
      _ = u - a := by field_simp [ha0_pos.ne']
  have hm2 : (1 - a) * Real.log (1 - u) - (1 - a) * Real.log (1 - a) ≤ (1 - u) - (1 - a) := by
    have h := mul_le_mul_of_nonneg_left hlog2 h1a.le
    rw [Real.log_div h1u.ne' h1a.ne'] at h
    calc
      (1 - a) * Real.log (1 - u) - (1 - a) * Real.log (1 - a)
          = (1 - a) * (Real.log (1 - u) - Real.log (1 - a)) := by ring
      _ ≤ (1 - a) * ((1 - u) / (1 - a) - 1) := h
      _ = (1 - u) - (1 - a) := by field_simp [h1a.ne']
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  linarith

private theorem perspective_binEntropy_le_tangent {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {x d : ℝ} (hd : 0 ≤ d) (hx0 : 0 ≤ x) (hxd : x ≤ d) :
    TauCeti.realPerspective Real.binEntropy (x, d) ≤
      -x * Real.log (u / (1 - u)) - d * Real.log (1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.2 hu1
  rcases hd.eq_or_lt with rfl | hd_pos
  · have hx : x = 0 := le_antisymm hxd hx0
    simp [hx]
  · rw [TauCeti.realPerspective_of_pos _ hd_pos, smul_eq_mul]
    have htan := binEntropy_le_tangent hu0 hu1
      (mul_nonneg (inv_nonneg.2 hd_pos.le) hx0) ((inv_mul_le_one₀ hd_pos).2 hxd)
    have hmul := mul_le_mul_of_nonneg_left htan hd_pos.le
    rw [Real.log_div hu0.ne' h1u.ne']
    calc
      d * Real.binEntropy (d⁻¹ * x)
          ≤ d * (-(d⁻¹ * x) * Real.log u - (1 - d⁻¹ * x) * Real.log (1 - u)) := hmul
      _ = -x * (Real.log u - Real.log (1 - u)) - d * Real.log (1 - u) := by
        field_simp [hd_pos.ne']
        ring

private theorem perspective_binEntropy_lt_tangent_of_ne {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {x d : ℝ} (hd : 0 < d) (hx0 : 0 ≤ x) (hxd : x ≤ d) (hne : x ≠ u * d) :
    TauCeti.realPerspective Real.binEntropy (x, d) <
      -x * Real.log (u / (1 - u)) - d * Real.log (1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.2 hu1
  rw [TauCeti.realPerspective_of_pos _ hd, smul_eq_mul]
  have hne' : d⁻¹ * x ≠ u := by
    intro h
    apply hne
    calc
      x = d * (d⁻¹ * x) := by field_simp [hd.ne']
      _ = u * d := by rw [h, mul_comm]
  have htan := binEntropy_lt_tangent_of_ne hu0 hu1
    (mul_nonneg (inv_nonneg.2 hd.le) hx0) ((inv_mul_le_one₀ hd).2 hxd) hne'
  have hmul := mul_lt_mul_of_pos_left htan hd
  rw [Real.log_div hu0.ne' h1u.ne']
  calc
    d * Real.binEntropy (d⁻¹ * x)
        < d * (-(d⁻¹ * x) * Real.log u - (1 - d⁻¹ * x) * Real.log (1 - u)) := hmul
    _ = -x * (Real.log u - Real.log (1 - u)) - d * Real.log (1 - u) := by
      field_simp [hd.ne']
      ring

private theorem perspective_binEntropy_eq_tangent {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1)
    {d : ℝ} (hd : 0 ≤ d) :
    TauCeti.realPerspective Real.binEntropy (u * d, d) =
      -(u * d) * Real.log (u / (1 - u)) - d * Real.log (1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.2 hu1
  rcases hd.eq_or_lt with rfl | hd_pos
  · simp
  · rw [TauCeti.realPerspective_of_pos _ hd_pos, smul_eq_mul]
    have hud : d⁻¹ * (u * d) = u := by field_simp [hd_pos.ne']
    rw [hud, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      Real.log_div hu0.ne' h1u.ne']
    ring

/-- Common denominator factor `M = 1 / (1 - γ p_0 + γ p_1)` (Eq. (36)). -/
def scaleM (cmdp : TwoStateStegaCMDP) : ℝ :=
  1 / (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1)

/-- Definitional unfolding of `scaleM`. -/
lemma scaleM_def (cmdp : TwoStateStegaCMDP) :
    scaleM cmdp = 1 / (1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1) := rfl

/-- `scaleM cmdp` is strictly positive. -/
theorem scaleM_pos (cmdp : TwoStateStegaCMDP) : 0 < scaleM cmdp := by
  rw [scaleM_def]
  have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
  have h2 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1
  have hden : 0 < 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 := by linarith [cmdp.hγ_lt_one]
  exact one_div_pos.2 hden

/-- Auxiliary log-ratio expression `z_0(a_0, a_1)` (Eq. (77)). -/
def auxZ0 (cmdp : TwoStateStegaCMDP) (a0 a1 : ℝ) : ℝ :=
  (-1 - cmdp.γ * cmdp.p 1) * Real.log ((1 - a0) / a0) +
    cmdp.γ * cmdp.p 1 * Real.log ((1 - a1) / a1) +
    cmdp.γ * Real.log ((1 - a0) / (1 - a1))

/-- Definitional unfolding of `auxZ0`. -/
lemma auxZ0_def (cmdp : TwoStateStegaCMDP) (a0 a1 : ℝ) :
    auxZ0 cmdp a0 a1 =
      (-1 - cmdp.γ * cmdp.p 1) * Real.log ((1 - a0) / a0) +
        cmdp.γ * cmdp.p 1 * Real.log ((1 - a1) / a1) +
        cmdp.γ * Real.log ((1 - a0) / (1 - a1)) := rfl

/-- Auxiliary log-ratio expression `z_1(a_0, a_1)` (Eq. (79)). -/
def auxZ1 (cmdp : TwoStateStegaCMDP) (a0 a1 : ℝ) : ℝ :=
  (-cmdp.γ * cmdp.p 0) * Real.log ((1 - a0) / a0) +
    (-1 + cmdp.γ * cmdp.p 0) * Real.log ((1 - a1) / a1) +
    cmdp.γ * Real.log ((1 - a0) / (1 - a1))

/-- Definitional unfolding of `auxZ1`. -/
lemma auxZ1_def (cmdp : TwoStateStegaCMDP) (a0 a1 : ℝ) :
    auxZ1 cmdp a0 a1 =
      (-cmdp.γ * cmdp.p 0) * Real.log ((1 - a0) / a0) +
        (-1 + cmdp.γ * cmdp.p 0) * Real.log ((1 - a1) / a1) +
        cmdp.γ * Real.log ((1 - a0) / (1 - a1)) := rfl

private theorem p3_tangent_upper_bound (cmdp : TwoStateStegaCMDP) {b a0 a1 : ℝ}
    (ha0_pos : 0 < a0) (ha0_lt : a0 < 1) (ha1_pos : 0 < a1) (ha1_lt : a1 < 1)
    (hbudget : visitationDist cmdp ![a0, a1] 0 * stegaTV (cmdp.p 0) a0 +
      visitationDist cmdp ![a0, a1] 1 * stegaTV (cmdp.p 1) a1 ≤ b)
    (halign0 : -(scaleM cmdp * auxZ0 cmdp a0 a1) *
        (visitationDist cmdp ![a0, a1] 0 * (a0 - cmdp.p 0)) =
      max |scaleM cmdp * auxZ0 cmdp a0 a1| |scaleM cmdp * auxZ1 cmdp a0 a1| *
        |visitationDist cmdp ![a0, a1] 0 * (a0 - cmdp.p 0)|)
    (halign1 : -(scaleM cmdp * auxZ1 cmdp a0 a1) *
        (visitationDist cmdp ![a0, a1] 1 * (a1 - cmdp.p 1)) =
      max |scaleM cmdp * auxZ0 cmdp a0 a1| |scaleM cmdp * auxZ1 cmdp a0 a1| *
        |visitationDist cmdp ![a0, a1] 1 * (a1 - cmdp.p 1)|)
    (hslack : max |scaleM cmdp * auxZ0 cmdp a0 a1| |scaleM cmdp * auxZ1 cmdp a0 a1| *
      (b / 2 - (|visitationDist cmdp ![a0, a1] 0 * (a0 - cmdp.p 0)| +
        |visitationDist cmdp ![a0, a1] 1 * (a1 - cmdp.p 1)|)) = 0) :
    (∀ x' d', P3Feasible cmdp b x' d' →
      p3Objective x' d' ≤ p2Objective (visitationDist cmdp ![a0, a1]) ![a0, a1]) ∧
    (∀ x' d', P3Feasible cmdp b x' d' →
      p3Objective x' d' = p2Objective (visitationDist cmdp ![a0, a1]) ![a0, a1] →
      (0 < d' 0 → x' 0 = a0 * d' 0) ∧ (0 < d' 1 → x' 1 = a1 * d' 1)) := by
  let a : Fin 2 → ℝ := ![a0, a1]
  have ha_mem : ∀ s, a s ∈ Icc (0 : ℝ) 1 := by
    intro s
    fin_cases s
    · exact ⟨ha0_pos.le, ha0_lt.le⟩
    · exact ⟨ha1_pos.le, ha1_lt.le⟩
  let d : Fin 2 → ℝ := visitationDist cmdp a
  have hfeas2 : P2Feasible cmdp b d a :=
    ⟨visitationDist_flow_eq cmdp ha_mem, visitationDist_sum_eq_one cmdp ha_mem,
      hbudget, visitationDist_nonneg cmdp ha_mem, ha_mem⟩
  obtain ⟨hfeas3, heq23⟩ := p2_to_p3 cmdp hfeas2
  have h1a0 : 0 < 1 - a0 := sub_pos.2 ha0_lt
  have h1a1 : 0 < 1 - a1 := sub_pos.2 ha1_lt
  let L0 : ℝ := Real.log (a0 / (1 - a0))
  let L1 : ℝ := Real.log (a1 / (1 - a1))
  let L01 : ℝ := Real.log ((1 - a0) / (1 - a1))
  have hL0 : Real.log ((1 - a0) / a0) = -L0 := by
    change Real.log ((1 - a0) / a0) = -Real.log (a0 / (1 - a0))
    rw [Real.log_div h1a0.ne' ha0_pos.ne', Real.log_div ha0_pos.ne' h1a0.ne']
    ring
  have hL1 : Real.log ((1 - a1) / a1) = -L1 := by
    change Real.log ((1 - a1) / a1) = -Real.log (a1 / (1 - a1))
    rw [Real.log_div h1a1.ne' ha1_pos.ne', Real.log_div ha1_pos.ne' h1a1.ne']
    ring
  have hL01 : L01 = Real.log (1 - a0) - Real.log (1 - a1) :=
    Real.log_div h1a0.ne' h1a1.ne'
  let M : ℝ := scaleM cmdp
  have hdenM : 1 - cmdp.γ * cmdp.p 0 + cmdp.γ * cmdp.p 1 ≠ 0 := by
    have h1 : cmdp.γ * cmdp.p 0 ≤ cmdp.γ := mul_le_of_le_one_right cmdp.hγ_nonneg (cmdp.hp 0).2
    have h2 : 0 ≤ cmdp.γ * cmdp.p 1 := mul_nonneg cmdp.hγ_nonneg (cmdp.hp 1).1
    linarith [cmdp.hγ_lt_one]
  let ω0 : ℝ := M * (cmdp.p 0 * L0 - cmdp.p 1 * L1 + L01)
  let ζ0 : ℝ := M * auxZ0 cmdp a0 a1
  let ζ1 : ℝ := M * auxZ1 cmdp a0 a1
  let ω1 : ℝ := Real.log (1 - a1) + cmdp.p 1 * ζ1
  let lam : ℝ := max |ζ0| |ζ1|
  have hlam_nn : 0 ≤ lam := le_max_of_le_left (abs_nonneg _)
  have hζ0_eq : ζ0 = cmdp.γ * ω0 + L0 := by
    simp only [ζ0, ω0, M, scaleM_def, auxZ0_def, hL0, hL1]
    field_simp [hdenM]
    ring
  have hζ1_eq : ζ1 = cmdp.γ * ω0 + L1 := by
    simp only [ζ1, ω0, M, scaleM_def, auxZ1_def, hL0, hL1]
    field_simp [hdenM]
    ring
  have hω0_eq : -ω0 - ω1 + cmdp.p 0 * ζ0 = -Real.log (1 - a0) := by
    dsimp [ω1]
    rw [hζ0_eq, hζ1_eq]
    simp only [ω0, M, scaleM_def, hL01]
    field_simp [hdenM]
    ring
  have hlinear_id : ∀ u0 u1 v0 v1 : ℝ,
      -u0 * L0 - v0 * Real.log (1 - a0) - u1 * L1 - v1 * Real.log (1 - a1) =
        -ω0 * ((v0 - cmdp.γ * u0) - cmdp.γ * u1 - cmdp.discountedInit 0) -
          ω1 * (v0 + v1 - 1) - ω0 * cmdp.discountedInit 0 - ω1 -
          ζ0 * (u0 - v0 * cmdp.p 0) - ζ1 * (u1 - v1 * cmdp.p 1) := by
    intro u0 u1 v0 v1
    have hc0 : -L0 = cmdp.γ * ω0 - ζ0 := by linarith [hζ0_eq]
    have hc1 : -L1 = cmdp.γ * ω0 - ζ1 := by linarith [hζ1_eq]
    have hd0 : -Real.log (1 - a0) = -ω0 - ω1 + cmdp.p 0 * ζ0 := hω0_eq.symm
    have hd1 : -Real.log (1 - a1) = -ω1 + cmdp.p 1 * ζ1 := by linarith
    calc
      -u0 * L0 - v0 * Real.log (1 - a0) - u1 * L1 - v1 * Real.log (1 - a1)
          = u0 * (-L0) + v0 * (-Real.log (1 - a0)) + u1 * (-L1) + v1 * (-Real.log (1 - a1)) := by
            ring
      _ = u0 * (cmdp.γ * ω0 - ζ0) + v0 * (-ω0 - ω1 + cmdp.p 0 * ζ0) +
            u1 * (cmdp.γ * ω0 - ζ1) + v1 * (-ω1 + cmdp.p 1 * ζ1) := by
          rw [hc0, hc1, hd0, hd1]
      _ = -ω0 * ((v0 - cmdp.γ * u0) - cmdp.γ * u1 - cmdp.discountedInit 0) -
            ω1 * (v0 + v1 - 1) - ω0 * cmdp.discountedInit 0 - ω1 -
            ζ0 * (u0 - v0 * cmdp.p 0) - ζ1 * (u1 - v1 * cmdp.p 1) := by ring
  have hstar_eq : p2Objective d a = -ω0 * cmdp.discountedInit 0 - ω1 + lam * (b / 2) := by
    have heq0 :=
      perspective_binEntropy_eq_tangent ha0_pos ha0_lt (visitationDist_nonneg cmdp ha_mem 0)
    have heq1 :=
      perspective_binEntropy_eq_tangent ha1_pos ha1_lt (visitationDist_nonneg cmdp ha_mem 1)
    have hlin_star := hlinear_id (a 0 * d 0) (a 1 * d 1) (d 0) (d 1)
    have hflow0 : (d 0 - cmdp.γ * (a 0 * d 0)) - cmdp.γ * (a 1 * d 1) - cmdp.discountedInit 0 = 0 :=
      sub_eq_zero.2 hfeas3.1
    have hsum0 : d 0 + d 1 - 1 = 0 := sub_eq_zero.2 hfeas3.2.1
    rw [hflow0, hsum0] at hlin_star
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one] at heq0 heq1 hlin_star
    rw [← heq23, p3Objective_def]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [heq0, heq1, hlin_star, halign0, halign1, hslack]
  have hlin_le : ∀ x' d' : Fin 2 → ℝ, P3Feasible cmdp b x' d' →
      (-x' 0 * L0 - d' 0 * Real.log (1 - a0)) + (-x' 1 * L1 - d' 1 * Real.log (1 - a1)) ≤
        p2Objective d a := by
    intro x' d' ⟨hflow', hsum', htv', hd', hx'⟩
    have hub_lin := hlinear_id (x' 0) (x' 1) (d' 0) (d' 1)
    have hflow0' : (d' 0 - cmdp.γ * x' 0) - cmdp.γ * x' 1 - cmdp.discountedInit 0 = 0 :=
      sub_eq_zero.2 hflow'
    have hsum0' : d' 0 + d' 1 - 1 = 0 := sub_eq_zero.2 hsum'
    rw [hflow0', hsum0'] at hub_lin
    have htv_eq' : 2 * |x' 0 - d' 0 * cmdp.p 0| + 2 * |x' 1 - d' 1 * cmdp.p 1| ≤ b := by
      rw [← realPerspective_stegaTV_eq (hd' 0) (hx' 0).1 (hx' 0).2,
        ← realPerspective_stegaTV_eq (hd' 1) (hx' 1).1 (hx' 1).2]
      exact htv'
    have hbound0 : -ζ0 * (x' 0 - d' 0 * cmdp.p 0) ≤ lam * |x' 0 - d' 0 * cmdp.p 0| :=
      calc
        -ζ0 * (x' 0 - d' 0 * cmdp.p 0) ≤ |-ζ0 * (x' 0 - d' 0 * cmdp.p 0)| := le_abs_self _
        _ = |ζ0| * |x' 0 - d' 0 * cmdp.p 0| := by rw [abs_mul, abs_neg]
        _ ≤ lam * |x' 0 - d' 0 * cmdp.p 0| :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    have hbound1 : -ζ1 * (x' 1 - d' 1 * cmdp.p 1) ≤ lam * |x' 1 - d' 1 * cmdp.p 1| :=
      calc
        -ζ1 * (x' 1 - d' 1 * cmdp.p 1) ≤ |-ζ1 * (x' 1 - d' 1 * cmdp.p 1)| := le_abs_self _
        _ = |ζ1| * |x' 1 - d' 1 * cmdp.p 1| := by rw [abs_mul, abs_neg]
        _ ≤ lam * |x' 1 - d' 1 * cmdp.p 1| :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
    have hbound_b : lam * (|x' 0 - d' 0 * cmdp.p 0| + |x' 1 - d' 1 * cmdp.p 1|) ≤ lam * (b / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hlam_nn
    linarith [hub_lin, hbound0, hbound1, hbound_b, hstar_eq]
  refine ⟨fun x' d' hx'd' ↦ ?_, fun x' d' hx'd' heq' ↦ ⟨fun hd0_pos ↦ ?_, fun hd1_pos ↦ ?_⟩⟩
  · have hub0 :=
      perspective_binEntropy_le_tangent ha0_pos ha0_lt (hx'd'.2.2.2.1 0) (hx'd'.2.2.2.2 0).1
        (hx'd'.2.2.2.2 0).2
    have hub1 :=
      perspective_binEntropy_le_tangent ha1_pos ha1_lt (hx'd'.2.2.2.1 1) (hx'd'.2.2.2.2 1).1
        (hx'd'.2.2.2.2 1).2
    rw [p3Objective_def]
    linarith [hub0, hub1, hlin_le x' d' hx'd']
  · by_contra hne
    have hlt0 :=
      perspective_binEntropy_lt_tangent_of_ne ha0_pos ha0_lt hd0_pos (hx'd'.2.2.2.2 0).1
        (hx'd'.2.2.2.2 0).2 hne
    have hub1 :=
      perspective_binEntropy_le_tangent ha1_pos ha1_lt (hx'd'.2.2.2.1 1) (hx'd'.2.2.2.2 1).1
        (hx'd'.2.2.2.2 1).2
    rw [p3Objective_def] at heq'
    linarith [hlt0, hub1, hlin_le x' d' hx'd']
  · by_contra hne
    have hub0 :=
      perspective_binEntropy_le_tangent ha0_pos ha0_lt (hx'd'.2.2.2.1 0) (hx'd'.2.2.2.2 0).1
        (hx'd'.2.2.2.2 0).2
    have hlt1 :=
      perspective_binEntropy_lt_tangent_of_ne ha1_pos ha1_lt hd1_pos (hx'd'.2.2.2.2 1).1
        (hx'd'.2.2.2.2 1).2 hne
    rw [p3Objective_def] at heq'
    linarith [hub0, hlt1, hlin_le x' d' hx'd']

/-- Universal KKT optimality certificate for interior action pairs `(a0, a1) ∈ (0, 1)^2`:
if `(a0, a1)` satisfies the budget constraint and the sign/complementary slackness alignment with
`ζ_s = scaleM cmdp * auxZ_s cmdp a0 a1`, then `(visitationDist cmdp a, a)` is optimal for
$\mathbf{P2}$ (and hence for $\mathbf{P1}$ and $\mathbf{P3}$). -/
theorem p2_isMaxOn_of_dual_certificate (cmdp : TwoStateStegaCMDP) {b a0 a1 : ℝ}
    (ha0_pos : 0 < a0) (ha0_lt : a0 < 1) (ha1_pos : 0 < a1) (ha1_lt : a1 < 1)
    (hbudget : visitationDist cmdp ![a0, a1] 0 * stegaTV (cmdp.p 0) a0 +
      visitationDist cmdp ![a0, a1] 1 * stegaTV (cmdp.p 1) a1 ≤ b)
    (halign0 : -(scaleM cmdp * auxZ0 cmdp a0 a1) *
        (visitationDist cmdp ![a0, a1] 0 * (a0 - cmdp.p 0)) =
      max |scaleM cmdp * auxZ0 cmdp a0 a1| |scaleM cmdp * auxZ1 cmdp a0 a1| *
        |visitationDist cmdp ![a0, a1] 0 * (a0 - cmdp.p 0)|)
    (halign1 : -(scaleM cmdp * auxZ1 cmdp a0 a1) *
        (visitationDist cmdp ![a0, a1] 1 * (a1 - cmdp.p 1)) =
      max |scaleM cmdp * auxZ0 cmdp a0 a1| |scaleM cmdp * auxZ1 cmdp a0 a1| *
        |visitationDist cmdp ![a0, a1] 1 * (a1 - cmdp.p 1)|)
    (hslack : max |scaleM cmdp * auxZ0 cmdp a0 a1| |scaleM cmdp * auxZ1 cmdp a0 a1| *
      (b / 2 - (|visitationDist cmdp ![a0, a1] 0 * (a0 - cmdp.p 0)| +
        |visitationDist cmdp ![a0, a1] 1 * (a1 - cmdp.p 1)|)) = 0) :
    IsP2Optimal cmdp b (visitationDist cmdp ![a0, a1]) ![a0, a1] := by
  let a : Fin 2 → ℝ := ![a0, a1]
  have ha_mem : ∀ s, a s ∈ Icc (0 : ℝ) 1 := by
    intro s
    fin_cases s <;> simp [a, ha0_pos.le, ha0_lt.le, ha1_pos.le, ha1_lt.le]
  have hfeas2 : P2Feasible cmdp b (visitationDist cmdp a) a :=
    ⟨visitationDist_flow_eq cmdp ha_mem, visitationDist_sum_eq_one cmdp ha_mem,
      hbudget, visitationDist_nonneg cmdp ha_mem, ha_mem⟩
  rw [isP2Optimal_iff_isP3Optimal cmdp hfeas2]
  obtain ⟨hfeas3, heq23⟩ := p2_to_p3 cmdp hfeas2
  have hub := (p3_tangent_upper_bound cmdp ha0_pos ha0_lt ha1_pos ha1_lt
    hbudget halign0 halign1 hslack).1
  refine ⟨hfeas3, fun x' d' hx'd' ↦ ?_⟩
  exact (hub x' d' hx'd').trans_eq heq23.symm

/-- Strict uniqueness of the optimal policy under the interior dual certificate whenever both
states have positive visitation frequency `0 < visitationDist cmdp ![a0, a1] s`. -/
theorem p2_unique_max_of_dual_certificate (cmdp : TwoStateStegaCMDP) {b a0 a1 : ℝ}
    (ha0_pos : 0 < a0) (ha0_lt : a0 < 1) (ha1_pos : 0 < a1) (ha1_lt : a1 < 1)
    (hd0_pos : 0 < visitationDist cmdp ![a0, a1] 0)
    (hd1_pos : 0 < visitationDist cmdp ![a0, a1] 1)
    (hbudget : visitationDist cmdp ![a0, a1] 0 * stegaTV (cmdp.p 0) a0 +
      visitationDist cmdp ![a0, a1] 1 * stegaTV (cmdp.p 1) a1 ≤ b)
    (halign0 : -(scaleM cmdp * auxZ0 cmdp a0 a1) *
        (visitationDist cmdp ![a0, a1] 0 * (a0 - cmdp.p 0)) =
      max |scaleM cmdp * auxZ0 cmdp a0 a1| |scaleM cmdp * auxZ1 cmdp a0 a1| *
        |visitationDist cmdp ![a0, a1] 0 * (a0 - cmdp.p 0)|)
    (halign1 : -(scaleM cmdp * auxZ1 cmdp a0 a1) *
        (visitationDist cmdp ![a0, a1] 1 * (a1 - cmdp.p 1)) =
      max |scaleM cmdp * auxZ0 cmdp a0 a1| |scaleM cmdp * auxZ1 cmdp a0 a1| *
        |visitationDist cmdp ![a0, a1] 1 * (a1 - cmdp.p 1)|)
    (hslack : max |scaleM cmdp * auxZ0 cmdp a0 a1| |scaleM cmdp * auxZ1 cmdp a0 a1| *
      (b / 2 - (|visitationDist cmdp ![a0, a1] 0 * (a0 - cmdp.p 0)| +
        |visitationDist cmdp ![a0, a1] 1 * (a1 - cmdp.p 1)|)) = 0) :
    ∀ d' a', P2Feasible cmdp b d' a' →
      p2Objective d' a' = p2Objective (visitationDist cmdp ![a0, a1]) ![a0, a1] →
      d' = visitationDist cmdp ![a0, a1] ∧ a' = ![a0, a1] := by
  intro d' a' hfeas' heq'
  let a : Fin 2 → ℝ := ![a0, a1]
  have ha_mem : ∀ s, a s ∈ Icc (0 : ℝ) 1 := by
    intro s
    fin_cases s <;> simp [a, ha0_pos.le, ha0_lt.le, ha1_pos.le, ha1_lt.le]
  obtain ⟨hfeas3', heq23'⟩ := p2_to_p3 cmdp hfeas'
  have heq3 : p3Objective (fun s ↦ a' s * d' s) d' = p2Objective (visitationDist cmdp a) a := by
    rw [heq23', heq']
  have huniq := (p3_tangent_upper_bound cmdp ha0_pos ha0_lt ha1_pos ha1_lt
    hbudget halign0 halign1 hslack).2 (fun s ↦ a' s * d' s) d' hfeas3' heq3
  have hflow_a : (1 - cmdp.γ * a 0) * d' 0 - cmdp.γ * a 1 * d' 1 = cmdp.discountedInit 0 := by
    by_cases hd0' : 0 < d' 0 <;> by_cases hd1' : 0 < d' 1
    · have h0 : a' 0 * d' 0 = a 0 * d' 0 := huniq.1 hd0'
      have h1 : a' 1 * d' 1 = a 1 * d' 1 := huniq.2 hd1'
      linear_combination hfeas3'.1 + cmdp.γ * h0 + cmdp.γ * h1
    · have hd1_zero : d' 1 = 0 := le_antisymm (not_lt.1 hd1') (hfeas'.2.2.2.1 1)
      have h0 : a' 0 * d' 0 = a 0 * d' 0 := huniq.1 hd0'
      linear_combination hfeas3'.1 + cmdp.γ * h0 + (cmdp.γ * a' 1 - cmdp.γ * a 1) * hd1_zero
    · have hd0_zero : d' 0 = 0 := le_antisymm (not_lt.1 hd0') (hfeas'.2.2.2.1 0)
      have h1 : a' 1 * d' 1 = a 1 * d' 1 := huniq.2 hd1'
      linear_combination hfeas3'.1 + (cmdp.γ * a' 0 - cmdp.γ * a 0) * hd0_zero + cmdp.γ * h1
    · have hd0_zero : d' 0 = 0 := le_antisymm (not_lt.1 hd0') (hfeas'.2.2.2.1 0)
      have hd1_zero : d' 1 = 0 := le_antisymm (not_lt.1 hd1') (hfeas'.2.2.2.1 1)
      linarith [hfeas'.2.1]
  have hd_eq : d' = visitationDist cmdp a :=
    (p2_flow_iff_eq_visitationDist cmdp ha_mem).1 ⟨hflow_a, hfeas'.2.1⟩
  refine ⟨hd_eq, ?_⟩
  ext s
  fin_cases s
  · have hmul : a' 0 * d' 0 = a0 * d' 0 := huniq.1 (hd_eq ▸ hd0_pos)
    exact mul_right_cancel₀ (hd_eq ▸ hd0_pos).ne' hmul
  · have hmul : a' 1 * d' 1 = a1 * d' 1 := huniq.2 (hd_eq ▸ hd1_pos)
    exact mul_right_cancel₀ (hd_eq ▸ hd1_pos).ne' hmul

/-- Zero-budget optimality lemma (`b = 0`): when `b = 0`, the unique feasible policy is
`a = cmdp.p`, which is therefore optimal for $\mathbf{P2}$. -/
theorem p2_isMaxOn_zero_budget (cmdp : TwoStateStegaCMDP) :
    IsP2Optimal cmdp 0 (visitationDist cmdp cmdp.p) cmdp.p := by
  have hfeas : P2Feasible cmdp 0 (visitationDist cmdp cmdp.p) cmdp.p :=
    ⟨visitationDist_flow_eq cmdp cmdp.hp, visitationDist_sum_eq_one cmdp cmdp.hp,
      by simp, visitationDist_nonneg cmdp cmdp.hp, cmdp.hp⟩
  refine ⟨hfeas, fun d' a' ⟨hflow', hsum', htv', hd', ha'⟩ ↦ ?_⟩
  have htv0 : d' 0 * stegaTV (cmdp.p 0) (a' 0) = 0 :=
    le_antisymm (by linarith [mul_nonneg (hd' 1) (stegaTV_nonneg (cmdp.p 1) (a' 1))])
      (mul_nonneg (hd' 0) (stegaTV_nonneg (cmdp.p 0) (a' 0)))
  have htv1 : d' 1 * stegaTV (cmdp.p 1) (a' 1) = 0 :=
    le_antisymm (by linarith [mul_nonneg (hd' 0) (stegaTV_nonneg (cmdp.p 0) (a' 0))])
      (mul_nonneg (hd' 1) (stegaTV_nonneg (cmdp.p 1) (a' 1)))
  have ha0 : a' 0 = cmdp.p 0 ∨ d' 0 = 0 := by
    rcases mul_eq_zero.1 htv0 with h | h
    · exact Or.inr h
    · exact Or.inl ((stegaTV_eq_zero_iff (cmdp.p 0) (a' 0)).1 h)
  have ha1 : a' 1 = cmdp.p 1 ∨ d' 1 = 0 := by
    rcases mul_eq_zero.1 htv1 with h | h
    · exact Or.inr h
    · exact Or.inl ((stegaTV_eq_zero_iff (cmdp.p 1) (a' 1)).1 h)
  have hda0 : a' 0 * d' 0 = cmdp.p 0 * d' 0 := by
    rcases ha0 with h | h <;> simp [h]
  have hda1 : a' 1 * d' 1 = cmdp.p 1 * d' 1 := by
    rcases ha1 with h | h <;> simp [h]
  have hflow_p : (1 - cmdp.γ * cmdp.p 0) * d' 0 - cmdp.γ * cmdp.p 1 * d' 1 =
      cmdp.discountedInit 0 := by
    linear_combination hflow' + cmdp.γ * hda0 + cmdp.γ * hda1
  have hd_eq : d' = visitationDist cmdp cmdp.p :=
    (p2_flow_iff_eq_visitationDist cmdp cmdp.hp).1 ⟨hflow_p, hsum'⟩
  rw [p2Objective_def, p2Objective_def]
  have he0 : d' 0 * Real.binEntropy (a' 0) =
      visitationDist cmdp cmdp.p 0 * Real.binEntropy (cmdp.p 0) := by
    rcases ha0 with h | h
    · rw [h, hd_eq]
    · rw [hd_eq] at h; rw [hd_eq, h, zero_mul, zero_mul]
  have he1 : d' 1 * Real.binEntropy (a' 1) =
      visitationDist cmdp cmdp.p 1 * Real.binEntropy (cmdp.p 1) := by
    rcases ha1 with h | h
    · rw [h, hd_eq]
    · rw [hd_eq] at h; rw [hd_eq, h, zero_mul, zero_mul]
  rw [he0, he1]

end DualityOptimality

/-! ### Canonical Non-Degenerate Intended-Domain Witnesses -/

section BenchmarkWitnesses

/-- Canonical non-degenerate two-state steganography CMDP with `p = (7/10, 9/10)`,
`initDist = (4/5, 1/5)`, and `γ = 1/2` (matching Figure 4(a) of `arXiv:2502.01827v1`). -/
def benchmarkSameSideCMDP : TwoStateStegaCMDP where
  p := ![7 / 10, 9 / 10]
  hp := fun s ↦ by fin_cases s <;> norm_num
  initDist := twoStatePMF (4 / 5) (by norm_num)
  γ := 1 / 2
  hγ_nonneg := by norm_num
  hγ_lt_one := by norm_num

/-- Canonical non-degenerate two-state steganography CMDP with `p = (3/10, 9/10)`,
`initDist = (4/5, 1/5)`, and `γ = 1/2` (matching Figure 4(b) of `arXiv:2502.01827v1`). -/
def benchmarkDiffSideCMDP : TwoStateStegaCMDP where
  p := ![3 / 10, 9 / 10]
  hp := fun s ↦ by fin_cases s <;> norm_num
  initDist := twoStatePMF (4 / 5) (by norm_num)
  γ := 1 / 2
  hγ_nonneg := by norm_num
  hγ_lt_one := by norm_num

/-- Sanity check on `benchmarkSameSideCMDP`: `(P1) = (P2) = (P3)` holds and `discountedInit 0`
equals `2/5`. -/
theorem benchmarkSameSideCMDP_eq_and_init :
    benchmarkSameSideCMDP.discountedInit 0 = 2 / 5 ∧
      ∀ b, p1OptVal benchmarkSameSideCMDP b = p3OptVal benchmarkSameSideCMDP b := by
  refine ⟨?_, fun b ↦ (p1_eq_p2_optVal benchmarkSameSideCMDP b).trans
    (p2_eq_p3_optVal benchmarkSameSideCMDP b)⟩
  simp [benchmarkSameSideCMDP, TwoStateStegaCMDP.discountedInit_def, TwoStateStegaCMDP.initProb_def]
  norm_num

end BenchmarkWitnesses

end Papers.arxiv_2502_01827
