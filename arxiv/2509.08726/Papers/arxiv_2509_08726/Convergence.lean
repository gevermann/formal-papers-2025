module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luo Luo, Xue Cui, Tingkai Jia, and Cheng Chen, "Decentralized Stochastic Nonconvex Optimization
under the $(L_0,L_1)$-Smoothness", arXiv:2509.08726, https://arxiv.org/abs/2509.08726,
DOI: 10.1145/3770855.3817843. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2509_08726.TrajectoryExpectation

/-!
# Lyapunov Decrease, Stationarity Guarantees, and Complexity Bounds (Theorem 1 & Corollary 1)

Formalization of the Lyapunov potential function, one-step expected decrease, Theorem 1,
and Corollary 1 from Luo Luo, Xue Cui, Tingkai Jia, and Cheng Chen, *Decentralized Stochastic
Nonconvex Optimization under the $(L_0,L_1)$-Smoothness* (`arXiv:2509.08726`,
`sample-sigconf.tex`):

- **Step size and Lyapunov potential**: `Papers.arxiv_2509_08726.dnsgdStepSize`,
  `Papers.arxiv_2509_08726.lyapunovM0`, `Papers.arxiv_2509_08726.lyapunovM1`,
  `Papers.arxiv_2509_08726.dnsgdLyapunov`, and `Papers.arxiv_2509_08726.dnsgdLyapunovGap`.
- **One-step Lyapunov decrease**:
  `Papers.arxiv_2509_08726.lyapunov_one_step_decrease`.
- **Theorem 1**:
  `Papers.arxiv_2509_08726.thm_main_mean_stationarity`.
- **Corollary 1**:
  `Papers.arxiv_2509_08726.cor_main_initial_lyapunov_bound`,
  `Papers.arxiv_2509_08726.cor_main_local_agent_stationarity`, and
  `Papers.arxiv_2509_08726.cor_main_sample_and_communication_complexity`.
- **Joint non-vacuity witness**: `Papers.arxiv_2509_08726.dnsgd_nonvacuity_witness`.

## Main declarations

- `Papers.arxiv_2509_08726.dnsgdStepSize`
- `Papers.arxiv_2509_08726.lyapunovM0`
- `Papers.arxiv_2509_08726.lyapunovM1`
- `Papers.arxiv_2509_08726.dnsgdLyapunov`
- `Papers.arxiv_2509_08726.dnsgdLyapunovGap`
- `Papers.arxiv_2509_08726.IsAdmissibleGossipContraction`
- `Papers.arxiv_2509_08726.lyapunov_one_step_decrease`
- `Papers.arxiv_2509_08726.thm_main_mean_stationarity`
- `Papers.arxiv_2509_08726.cor_main_initial_lyapunov_bound`
- `Papers.arxiv_2509_08726.cor_main_local_agent_stationarity`
- `Papers.arxiv_2509_08726.cor_main_sample_and_communication_complexity`
- `Papers.arxiv_2509_08726.dnsgd_nonvacuity_witness`

## Source correspondence

`sample-sigconf.tex`:
- Lyapunov potential `\Phi^t` (line 332): `dnsgdLyapunov`.
- `\label{eq:Phi-decease}` (lines 489--492, 1205--1227): `lyapunov_one_step_decrease`.
- `\label{thm:main}` (lines 348--361, 1259--1308): `thm_main_mean_stationarity`.
- `\label{cor:main}` (lines 379--390, 1310--1379): `cor_main_initial_lyapunov_bound`,
  `cor_main_local_agent_stationarity`, and `cor_main_sample_and_communication_complexity`.

## Formalization Notes

None. (In `sample-sigconf.tex` lines 482--484 vs. Appendix E lines 1153--1154 and 1230--1246,
Appendix E uses the factor `3` from `(a + b + c)² ≤ 3 (a² + b² + c²)` in
`M₂ = 3 (ρ + 1) L_f + 3 ρ L_f L₁ η` and `M₃ = 3 ρ L₁ (L₁ η + 1) + 3 L₁`, which are the constants
used in `IsAdmissibleGossipContraction` and `lyapunov_one_step_decrease`.)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2509_08726

section StepSizeAndLyapunov

/-- Step size `\eta = \min\{\epsilon / (4 L_f + 1), 1 / (2 L_1)\}` (with `\epsilon / (4 L_f + 1)`
when `L_1 = 0`) from Theorem 1. -/
noncomputable def dnsgdStepSize (Lf L₁ ε : ℝ) : ℝ :=
  if L₁ = 0 then ε / (4 * Lf + 1) else min (ε / (4 * Lf + 1)) (1 / (2 * L₁))

theorem dnsgdStepSize_pos {Lf L₁ ε : ℝ} (hLf : 0 ≤ Lf) (hL₁ : 0 ≤ L₁) (hε : 0 < ε) :
    0 < dnsgdStepSize Lf L₁ ε := by
  unfold dnsgdStepSize
  split_ifs with h0
  · positivity
  · have hL₁_pos : 0 < L₁ := lt_of_le_of_ne hL₁ (Ne.symm h0)
    exact lt_min (by positivity) (by positivity)

theorem two_mul_mul_dnsgdStepSize_le_one {Lf L₁ ε : ℝ} (hL₁ : 0 ≤ L₁) :
    2 * L₁ * dnsgdStepSize Lf L₁ ε ≤ 1 := by
  unfold dnsgdStepSize
  split_ifs with h0
  · simp [h0]
  · have hL₁_pos : 0 < L₁ := lt_of_le_of_ne hL₁ (Ne.symm h0)
    have hmin : min (ε / (4 * Lf + 1)) (1 / (2 * L₁)) ≤ 1 / (2 * L₁) := min_le_right _ _
    calc 2 * L₁ * min (ε / (4 * Lf + 1)) (1 / (2 * L₁))
        ≤ 2 * L₁ * (1 / (2 * L₁)) := mul_le_mul_of_nonneg_left hmin (by positivity)
      _ = 1 := by field_simp [hL₁_pos.ne']

theorem dnsgdStepSize_le_div {Lf L₁ ε : ℝ} :
    dnsgdStepSize Lf L₁ ε ≤ ε / (4 * Lf + 1) := by
  unfold dnsgdStepSize
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem dnsgdStepSize_le_inv_two_mul {Lf L₁ ε : ℝ} (hL₁ : 0 < L₁) :
    dnsgdStepSize Lf L₁ ε ≤ 1 / (2 * L₁) := by
  unfold dnsgdStepSize
  rw [ite_eq_right_iff.2 fun h ↦ absurd h hL₁.ne']
  exact min_le_right _ _

/-- Coefficient `M₀ = \sqrt{2 (L₀^2 + L₁^2 \zeta^2)}` in the Lyapunov potential (`line 335`). -/
noncomputable def lyapunovM0 (L₀ L₁ ζ : ℝ) : ℝ :=
  Real.sqrt (2 * (L₀ ^ 2 + L₁ ^ 2 * ζ ^ 2))

/-- Coefficient `M₁ = \sqrt{2} L₁` in the Lyapunov potential (`line 335`). -/
noncomputable def lyapunovM1 (L₁ : ℝ) : ℝ :=
  Real.sqrt 2 * L₁

/-- Lyapunov potential function (`line 332`):
`\Phi(X, V) = f(\bar{x}) + (3\eta/\sqrt{m})(M_0 + M_1\|\nabla f(\bar{x})\|)`
`\|X - \mathbf{1}\bar{x}\| + (2 \eta / \sqrt{m}) \|V - \mathbf{1}\bar{v}\|`. -/
noncomputable def dnsgdLyapunov {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : ι → E → ℝ) (L₀ L₁ ζ η : ℝ)
    (X V : PiLp 2 fun _ : ι ↦ E) : ℝ :=
  let xbar := TauCeti.finiteMean ℝ X
  let vbar := TauCeti.finiteMean ℝ V
  globalObj f xbar +
    (3 * η / Real.sqrt (Fintype.card ι)) *
      (lyapunovM0 L₀ L₁ ζ + lyapunovM1 L₁ * ‖gradient (globalObj f) xbar‖) *
      ‖X - WithLp.toLp 2 (fun _ ↦ xbar)‖ +
    (2 * η / Real.sqrt (Fintype.card ι)) *
      ‖V - WithLp.toLp 2 (fun _ ↦ vbar)‖

/-- Initial Lyapunov suboptimality gap (`line 359`):
`\Delta_\Phi = f(x_0) - \inf_x f(x) + (2\eta/\sqrt{m}) \mathbb{E}[\|V^0 - \mathbf{1}\bar{v}^0\|]`.
-/
noncomputable def dnsgdLyapunovGap {Ω ι E : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ι → E → ℝ) (x₀ : E) (η : ℝ) (V₀ : Ω → PiLp 2 fun _ : ι ↦ E) : ℝ :=
  globalObj f x₀ - objInf (globalObj f) +
    (2 * η / Real.sqrt (Fintype.card ι)) *
      (∫ ω, ‖V₀ ω - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ (V₀ ω))‖ ∂P)

theorem dnsgdLyapunov_ge_objInf {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : ι → E → ℝ} (hbdd : IsLowerBounded (globalObj f))
    {L₀ L₁ ζ η : ℝ} (hL₁ : 0 ≤ L₁) (hη : 0 ≤ η)
    (X V : PiLp 2 fun _ : ι ↦ E) :
    objInf (globalObj f) ≤ dnsgdLyapunov f L₀ L₁ ζ η X V := by
  unfold dnsgdLyapunov
  dsimp only
  have h1 : objInf (globalObj f) ≤ globalObj f (TauCeti.finiteMean ℝ X) :=
    @objInf_le E (globalObj f) hbdd (TauCeti.finiteMean ℝ X)
  have h2 : 0 ≤ (3 * η / Real.sqrt (Fintype.card ι)) *
      (lyapunovM0 L₀ L₁ ζ + lyapunovM1 L₁ * ‖gradient (globalObj f) (TauCeti.finiteMean ℝ X)‖) *
      ‖X - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ X)‖ := by
    have : 0 ≤ lyapunovM0 L₀ L₁ ζ := Real.sqrt_nonneg _
    have : 0 ≤ lyapunovM1 L₁ := mul_nonneg (Real.sqrt_nonneg _) hL₁
    positivity
  have h3 : 0 ≤ (2 * η / Real.sqrt (Fintype.card ι)) *
      ‖V - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ V)‖ := by positivity
  linarith

/-- Batch-size noise condition (`line 1238`): when
`b ≥ max { 256 (4 L_f + 1)^2 \sigma^2 / (m L_f^2 \epsilon^2), 1024 L_1^2 \sigma^2 / (m L_f^2) }`
with `0 < L_f`, we have `2 \sigma / \sqrt{m b} ≤ \eta L_f / 8`. -/
theorem batchSize_noise_bound_of_ge {m : ℕ} (hm : 0 < m) {Lf L₁ σ ε : ℝ}
    (hLf : 0 < Lf) (hL₁ : 0 ≤ L₁) (hε : 0 < ε)
    {b : ℕ} (hb : 0 < b)
    (hb1 : 256 * (4 * Lf + 1) ^ 2 * σ ^ 2 / ((m : ℝ) * Lf ^ 2 * ε ^ 2) ≤ (b : ℝ))
    (hb2 : 1024 * L₁ ^ 2 * σ ^ 2 / ((m : ℝ) * Lf ^ 2) ≤ (b : ℝ)) :
    2 * σ / Real.sqrt ((m : ℝ) * (b : ℝ)) ≤ dnsgdStepSize Lf L₁ ε * Lf / 8 := by
  let η := dnsgdStepSize Lf L₁ ε
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hb
  have hη_pos : 0 < η := dnsgdStepSize_pos hLf.le hL₁ hε
  have hsq : 256 * σ ^ 2 ≤ (η * Lf * Real.sqrt ((m : ℝ) * (b : ℝ))) ^ 2 := by
    have hsqrt_sq : Real.sqrt ((m : ℝ) * (b : ℝ)) ^ 2 = (m : ℝ) * (b : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hring : (η * Lf * Real.sqrt ((m : ℝ) * (b : ℝ))) ^ 2 =
        η ^ 2 * Lf ^ 2 * ((m : ℝ) * (b : ℝ)) := by
      calc (η * Lf * Real.sqrt ((m : ℝ) * (b : ℝ))) ^ 2
          = η ^ 2 * Lf ^ 2 * Real.sqrt ((m : ℝ) * (b : ℝ)) ^ 2 := by ring
        _ = η ^ 2 * Lf ^ 2 * ((m : ℝ) * (b : ℝ)) := by rw [hsqrt_sq]
    rw [hring]
    have hbranch : η = ε / (4 * Lf + 1) ∨ (0 < L₁ ∧ η = 1 / (2 * L₁)) := by
      dsimp only [η, dnsgdStepSize]
      split_ifs with h0
      · exact Or.inl rfl
      · have hL₁_pos : 0 < L₁ := lt_of_le_of_ne hL₁ (Ne.symm h0)
        rcases le_total (ε / (4 * Lf + 1)) (1 / (2 * L₁)) with hle | hle
        · exact Or.inl (min_eq_left hle)
        · exact Or.inr ⟨hL₁_pos, min_eq_right hle⟩
    rcases hbranch with hη_eq | ⟨hL₁_pos, hη_eq⟩
    · rw [hη_eq]
      have hden : 0 < (m : ℝ) * Lf ^ 2 * ε ^ 2 := by positivity
      have hmul := (div_le_iff₀ hden).1 hb1
      have h4 : 0 < (4 * Lf + 1) ^ 2 := by positivity
      calc 256 * σ ^ 2
          = (256 * (4 * Lf + 1) ^ 2 * σ ^ 2) / (4 * Lf + 1) ^ 2 := by field_simp [h4.ne']
        _ ≤ ((b : ℝ) * ((m : ℝ) * Lf ^ 2 * ε ^ 2)) / (4 * Lf + 1) ^ 2 :=
            div_le_div_of_nonneg_right hmul h4.le
        _ = (ε / (4 * Lf + 1)) ^ 2 * Lf ^ 2 * ((m : ℝ) * (b : ℝ)) := by
            field_simp [h4.ne']
    · rw [hη_eq]
      have hden : 0 < (m : ℝ) * Lf ^ 2 := by positivity
      have hmul := (div_le_iff₀ hden).1 hb2
      have h4 : 0 < 4 * L₁ ^ 2 := by positivity
      calc 256 * σ ^ 2
          = (1024 * L₁ ^ 2 * σ ^ 2) / (4 * L₁ ^ 2) := by field_simp [h4.ne']; ring
        _ ≤ ((b : ℝ) * ((m : ℝ) * Lf ^ 2)) / (4 * L₁ ^ 2) :=
            div_le_div_of_nonneg_right hmul h4.le
        _ = (1 / (2 * L₁)) ^ 2 * Lf ^ 2 * ((m : ℝ) * (b : ℝ)) := by
            field_simp [h4.ne']; ring
  have hlin : 16 * σ ≤ η * Lf * Real.sqrt ((m : ℝ) * (b : ℝ)) := by
    have : (16 * σ) ^ 2 ≤ (η * Lf * Real.sqrt ((m : ℝ) * (b : ℝ))) ^ 2 := by linarith
    have hprod_nn : 0 ≤ η * Lf * Real.sqrt ((m : ℝ) * (b : ℝ)) := by positivity
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) * (b : ℝ)) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_div_iff₀ hsqrt_pos (by norm_num)]
  linarith

/-- Smallness conditions on the multi-consensus contraction factor `\rho` required for the
one-step Lyapunov decrease (`lines 1230--1246`). -/
structure IsAdmissibleGossipContraction (m : ℕ) (L₀ L₁ ζ σ η : ℝ) (b : ℕ) (ρ : ℝ) : Prop where
  rho_lt_one : ρ < 1
  rho_le_trust_region : ρ ≤ 1 / (1 + (m : ℝ) * η * L₁)
  rho_le_half : ρ ≤ 1 / 2
  coeff_X_const :
    let Lf := L₀ + L₁ * ζ
    let M₀ := lyapunovM0 L₀ L₁ ζ
    let M₁ := lyapunovM1 L₁
    let M₂ := 3 * (ρ + 1) * Lf + 3 * ρ * Lf * L₁ * η
    2 * Real.sqrt 2 * M₀ + ρ * (3 * (M₀ + M₁ * Lf * η) + 2 * M₂) ≤ 3 * M₀
  coeff_X_grad :
    let M₁ := lyapunovM1 L₁
    let M₃ := 3 * ρ * L₁ * (L₁ * η + 1) + 3 * L₁
    2 * Real.sqrt 2 * M₁ + ρ * (3 * M₁ * (1 + L₁ * η) + 2 * M₃) ≤ 3 * M₁
  coeff_grad_descent :
    let M₁ := lyapunovM1 L₁
    let M₃ := 3 * ρ * L₁ * (L₁ * η + 1) + 3 * L₁
    ρ * (3 * Real.sqrt m * η * M₁ * (1 + L₁ * η) + 2 * Real.sqrt m * η * M₃) ≤ 1 / 8
  coeff_noise_bias :
    let Lf := L₀ + L₁ * ζ
    let M₀ := lyapunovM0 L₀ L₁ ζ
    let M₁ := lyapunovM1 L₁
    let M₂ := 3 * (ρ + 1) * Lf + 3 * ρ * Lf * L₁ * η
    ρ * (3 * Real.sqrt m * η ^ 2 * (M₀ + M₁ * Lf * η) + 2 * Real.sqrt m * η ^ 2 * M₂ +
      4 * η * σ / Real.sqrt b) ≤ η ^ 2 * Lf / 8

/-- Explicit Chebyshev-round threshold guaranteeing `IsAdmissibleGossipContraction`
(`line 1255`). -/
theorem exists_chebyshevRounds_admissible {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (m : ℕ) {L₀ L₁ ζ σ η : ℝ} (hL₁ : 0 ≤ L₁)
    (hLf_pos : 0 < L₀ + L₁ * ζ) (hσ : 0 ≤ σ) (hη : 0 < η) (b : ℕ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀,
      IsAdmissibleGossipContraction m L₀ L₁ ζ σ η b (gossipContractionFactor γ K) := by
  let Lf := L₀ + L₁ * ζ
  let M₀ := lyapunovM0 L₀ L₁ ζ
  let M₁ := lyapunovM1 L₁
  have hM₀_pos : 0 < M₀ := by
    dsimp only [M₀, lyapunovM0]
    refine Real.sqrt_pos.2 ?_
    have hsq : Lf ^ 2 ≤ 2 * (L₀ ^ 2 + L₁ ^ 2 * ζ ^ 2) := by
      dsimp only [Lf]; nlinarith [sq_nonneg (L₀ - L₁ * ζ)]
    have : 0 < Lf ^ 2 := sq_pos_of_pos hLf_pos
    linarith
  let M₂_ub := 6 * Lf + 3 * Lf * L₁ * η
  let M₃_ub := 3 * L₁ * (L₁ * η + 1) + 3 * L₁
  let A₁ := 1 + (m : ℝ) * η * L₁
  let A₂ := 2
  let A₃ := (3 * (M₀ + M₁ * Lf * η) + 2 * M₂_ub) / ((3 - 2 * Real.sqrt 2) * M₀)
  let A₄ := if L₁ = 0 then 0 else (3 * M₁ * (1 + L₁ * η) + 2 * M₃_ub) / ((3 - 2 * Real.sqrt 2) * M₁)
  let A₅ := 8 * (3 * Real.sqrt m * η * M₁ * (1 + L₁ * η) + 2 * Real.sqrt m * η * M₃_ub)
  let A₆ := 8 * (3 * Real.sqrt m * η ^ 2 * (M₀ + M₁ * Lf * η) + 2 * Real.sqrt m * η ^ 2 * M₂_ub +
    4 * η * σ / Real.sqrt b) / (η ^ 2 * Lf)
  let A : ℝ := max (max (max A₁ A₂) (max A₃ A₄)) (max A₅ A₆)
  have h3_gt : 0 < 3 - 2 * Real.sqrt 2 := by
    have : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have hM₁_nn : 0 ≤ M₁ := mul_nonneg (Real.sqrt_nonneg _) hL₁
  have hM₂_ub_nn : 0 ≤ M₂_ub := by dsimp only [M₂_ub]; positivity
  have hM₃_ub_nn : 0 ≤ M₃_ub := by dsimp only [M₃_ub]; positivity
  have hA₁_pos : 0 < A₁ := by dsimp only [A₁]; positivity
  have hA_pos : 0 < A := lt_of_lt_of_le hA₁_pos
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hA2_le : A₂ ≤ A := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hA_ge_one : 1 ≤ A := le_trans (by norm_num : (1 : ℝ) ≤ 2) hA2_le
  refine ⟨Nat.ceil ((2 + Real.sqrt 2) / Real.sqrt γ * Real.log (Real.sqrt 14 * A)),
    fun K hK ↦ ?_⟩
  let ρ := gossipContractionFactor γ K
  have hρ_nn : 0 ≤ ρ := gossipContractionFactor_nonneg hγ0.le hγ1 K
  have hρ_lt_inv : ρ < 1 / A := by
    simpa [ρ, one_div] using
      gossipContractionFactor_lt_inv_of_ge hγ0 hγ1 hA_ge_one (Nat.ceil_le.1 hK)
  have hA1_le : A₁ ≤ A := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hA3_le : A₃ ≤ A := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hA4_le : A₄ ≤ A := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hA5_le : A₅ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA6_le : A₆ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hρ_A1 : ρ ≤ 1 / A₁ := hρ_lt_inv.le.trans (one_div_le_one_div_of_le hA₁_pos hA1_le)
  have hρ_half : ρ ≤ 1 / 2 := hρ_lt_inv.le.trans (one_div_le_one_div_of_le (by norm_num) hA2_le)
  have hρ_one : ρ < 1 := lt_of_le_of_lt hρ_half (by norm_num)
  have hM₂_le : 3 * (ρ + 1) * Lf + 3 * ρ * Lf * L₁ * η ≤ M₂_ub := by
    have hm1 : 3 * (ρ + 1) * Lf ≤ 3 * (1 + 1) * Lf := by gcongr
    have hm2 : 3 * ρ * Lf * L₁ * η ≤ 3 * 1 * Lf * L₁ * η := by gcongr
    dsimp only [M₂_ub]; linarith
  have hM₃_le : 3 * ρ * L₁ * (L₁ * η + 1) + 3 * L₁ ≤ M₃_ub := by
    have hm1 : 3 * ρ * L₁ * (L₁ * η + 1) ≤ 3 * 1 * L₁ * (L₁ * η + 1) := by gcongr
    dsimp only [M₃_ub]; linarith
  refine
    { rho_lt_one := hρ_one
      rho_le_trust_region := hρ_A1
      rho_le_half := hρ_half
      coeff_X_const := ?_
      coeff_X_grad := ?_
      coeff_grad_descent := ?_
      coeff_noise_bias := ?_ }
  · dsimp only
    have h1 : ρ * (3 * (M₀ + M₁ * Lf * η) + 2 * (3 * (ρ + 1) * Lf + 3 * ρ * Lf * L₁ * η)) ≤
        ρ * (3 * (M₀ + M₁ * Lf * η) + 2 * M₂_ub) :=
      mul_le_mul_of_nonneg_left (by linarith) hρ_nn
    have h2 : ρ * A ≤ 1 := (le_div_iff₀ hA_pos).1 hρ_lt_inv.le
    have h3 : (3 * (M₀ + M₁ * Lf * η) + 2 * M₂_ub) ≤ A * ((3 - 2 * Real.sqrt 2) * M₀) := by
      have heq : A₃ * ((3 - 2 * Real.sqrt 2) * M₀) = 3 * (M₀ + M₁ * Lf * η) + 2 * M₂_ub := by
        dsimp only [A₃]; field_simp [h3_gt.ne', hM₀_pos.ne']
      have hmul := mul_le_mul_of_nonneg_right hA3_le
        (by positivity : 0 ≤ (3 - 2 * Real.sqrt 2) * M₀)
      linarith
    have h4 : ρ * (3 * (M₀ + M₁ * Lf * η) + 2 * M₂_ub) ≤ (3 - 2 * Real.sqrt 2) * M₀ := by
      calc ρ * (3 * (M₀ + M₁ * Lf * η) + 2 * M₂_ub)
          ≤ ρ * (A * ((3 - 2 * Real.sqrt 2) * M₀)) := mul_le_mul_of_nonneg_left h3 hρ_nn
        _ = (ρ * A) * ((3 - 2 * Real.sqrt 2) * M₀) := by ring
        _ ≤ 1 * ((3 - 2 * Real.sqrt 2) * M₀) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (3 - 2 * Real.sqrt 2) * M₀ := one_mul _
    linarith
  · dsimp only
    by_cases hL₁0 : L₁ = 0
    · simp [lyapunovM1, hL₁0]
    · have hL₁_pos : 0 < L₁ := lt_of_le_of_ne hL₁ (Ne.symm hL₁0)
      have hM₁_pos : 0 < M₁ := mul_pos (Real.sqrt_pos.2 (by norm_num)) hL₁_pos
      have h1 : ρ * (3 * M₁ * (1 + L₁ * η) + 2 * (3 * ρ * L₁ * (L₁ * η + 1) + 3 * L₁)) ≤
          ρ * (3 * M₁ * (1 + L₁ * η) + 2 * M₃_ub) :=
        mul_le_mul_of_nonneg_left (by linarith) hρ_nn
      have h2 : ρ * A ≤ 1 := (le_div_iff₀ hA_pos).1 hρ_lt_inv.le
      have h3 : (3 * M₁ * (1 + L₁ * η) + 2 * M₃_ub) ≤ A * ((3 - 2 * Real.sqrt 2) * M₁) := by
        have heq : A₄ * ((3 - 2 * Real.sqrt 2) * M₁) = 3 * M₁ * (1 + L₁ * η) + 2 * M₃_ub := by
          simp only [A₄, hL₁0, ↓reduceIte]; field_simp [h3_gt.ne', hM₁_pos.ne']
        have hmul := mul_le_mul_of_nonneg_right hA4_le
          (by positivity : 0 ≤ (3 - 2 * Real.sqrt 2) * M₁)
        linarith
      have h4 : ρ * (3 * M₁ * (1 + L₁ * η) + 2 * M₃_ub) ≤ (3 - 2 * Real.sqrt 2) * M₁ := by
        calc ρ * (3 * M₁ * (1 + L₁ * η) + 2 * M₃_ub)
            ≤ ρ * (A * ((3 - 2 * Real.sqrt 2) * M₁)) := mul_le_mul_of_nonneg_left h3 hρ_nn
          _ = (ρ * A) * ((3 - 2 * Real.sqrt 2) * M₁) := by ring
          _ ≤ 1 * ((3 - 2 * Real.sqrt 2) * M₁) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = (3 - 2 * Real.sqrt 2) * M₁ := one_mul _
      linarith
  · dsimp only
    have h1 : ρ * (3 * Real.sqrt m * η * M₁ * (1 + L₁ * η) +
        2 * Real.sqrt m * η * (3 * ρ * L₁ * (L₁ * η + 1) + 3 * L₁)) ≤
        ρ * (3 * Real.sqrt m * η * M₁ * (1 + L₁ * η) + 2 * Real.sqrt m * η * M₃_ub) :=
      mul_le_mul_of_nonneg_left (by gcongr) hρ_nn
    have hB_le : 3 * Real.sqrt m * η * M₁ * (1 + L₁ * η) + 2 * Real.sqrt m * η * M₃_ub ≤ A / 8 := by
      have : 8 * (3 * Real.sqrt m * η * M₁ * (1 + L₁ * η) +
          2 * Real.sqrt m * η * M₃_ub) ≤ A := hA5_le
      linarith
    calc ρ * (3 * Real.sqrt m * η * M₁ * (1 + L₁ * η) +
          2 * Real.sqrt m * η * (3 * ρ * L₁ * (L₁ * η + 1) + 3 * L₁))
        ≤ ρ * (3 * Real.sqrt m * η * M₁ * (1 + L₁ * η) + 2 * Real.sqrt m * η * M₃_ub) := h1
      _ ≤ (1 / A) * (A / 8) := mul_le_mul hρ_lt_inv.le hB_le (by positivity) (by positivity)
      _ = 1 / 8 := by field_simp [hA_pos.ne']
  · dsimp only
    have h1 : ρ * (3 * Real.sqrt m * η ^ 2 * (M₀ + M₁ * Lf * η) +
        2 * Real.sqrt m * η ^ 2 * (3 * (ρ + 1) * Lf + 3 * ρ * Lf * L₁ * η) +
        4 * η * σ / Real.sqrt b) ≤
        ρ * (3 * Real.sqrt m * η ^ 2 * (M₀ + M₁ * Lf * η) + 2 * Real.sqrt m * η ^ 2 * M₂_ub +
          4 * η * σ / Real.sqrt b) :=
      mul_le_mul_of_nonneg_left (by gcongr) hρ_nn
    have h3 : 8 * (3 * Real.sqrt m * η ^ 2 * (M₀ + M₁ * Lf * η) + 2 * Real.sqrt m * η ^ 2 * M₂_ub +
        4 * η * σ / Real.sqrt b) ≤ A * (η ^ 2 * Lf) := by
      have heq : A₆ * (η ^ 2 * Lf) = 8 * (3 * Real.sqrt m * η ^ 2 * (M₀ + M₁ * Lf * η) +
          2 * Real.sqrt m * η ^ 2 * M₂_ub + 4 * η * σ / Real.sqrt b) := by
        dsimp only [A₆]
        field_simp [hη.ne', hLf_pos.ne']
        exact mul_div_cancel_left₀ _ hLf_pos.ne'
      have hmul := mul_le_mul_of_nonneg_right hA6_le (by positivity : 0 ≤ η ^ 2 * Lf)
      linarith
    have hB_nn : 0 ≤ 3 * Real.sqrt m * η ^ 2 * (M₀ + M₁ * Lf * η) +
        2 * Real.sqrt m * η ^ 2 * M₂_ub + 4 * η * σ / Real.sqrt b :=
      add_nonneg (by positivity) (div_nonneg (by positivity) (Real.sqrt_nonneg _))
    calc ρ * (3 * Real.sqrt m * η ^ 2 * (M₀ + M₁ * Lf * η) +
          2 * Real.sqrt m * η ^ 2 * (3 * (ρ + 1) * Lf + 3 * ρ * Lf * L₁ * η) +
          4 * η * σ / Real.sqrt b)
        ≤ ρ * (3 * Real.sqrt m * η ^ 2 * (M₀ + M₁ * Lf * η) + 2 * Real.sqrt m * η ^ 2 * M₂_ub +
            4 * η * σ / Real.sqrt b) := h1
      _ ≤ (1 / A) * (3 * Real.sqrt m * η ^ 2 * (M₀ + M₁ * Lf * η) +
            2 * Real.sqrt m * η ^ 2 * M₂_ub + 4 * η * σ / Real.sqrt b) :=
          mul_le_mul_of_nonneg_right hρ_lt_inv.le hB_nn
      _ ≤ (1 / A) * (A * (η ^ 2 * Lf) / 8) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = η ^ 2 * Lf / 8 := by field_simp [hA_pos.ne']

end StepSizeAndLyapunov

section MainConvergence

variable {Ω ι E Ξ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable [MeasurableSpace Ξ]

/-- **One-step Lyapunov decrease:** under local `(L₀, L₁)`-smoothness,
bounded gradient dissimilarity `\zeta`, SFO variance `\sigma^2`, step size `2 L₁ \eta \le 1`,
admissible gossip contraction `hadm`, and batch-size noise bound
`2 \sigma / \sqrt{mb} \le \eta L_f / 8`:
`\mathbb{E}[\Phi^{t+1}] \le \mathbb{E}[\Phi^t] - \frac{5\eta}{8}\mathbb{E}[\|\nabla f(\bar{x}^t)\|]`
`+ \frac{3\eta^2 L_f}{4}`. -/
theorem lyapunov_one_step_decrease
    {D : ι → Measure Ξ}
    (G : SimpleGraph ι) {W : Matrix ι ι ℝ} [IsNetworkMixingMatrix G W] (hW : W.IsHermitian)
    {L₀ L₁ ζ σ : ℝ} {f : ι → E → ℝ} {gradF : ι → E → Ξ → E}
    (hf : ∀ i, Optimization.IsLocalL0L1Smooth L₀ L₁ (f i))
    [HasBoundedGradDissimilarity f ζ]
    (horacle : IsStochasticGradOracle D f gradF σ)
    {η : ℝ} (hη : 0 ≤ η) (h2L₁η : 2 * L₁ * η ≤ 1)
    (K_hat K : ℕ) {b : ℕ} (hb : 0 < b)
    (hadm : IsAdmissibleGossipContraction (Fintype.card ι) L₀ L₁ ζ σ η b
      (gossipContractionFactor (Matrix.hermitianSpectralGap hW) K))
    (hb_noise : 2 * σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ)) ≤ η * (L₀ + L₁ * ζ) / 8)
    (x₀ : E) {ξ : ℕ → ι → Fin b → Ω → Ξ} (hproc : IsIIDSampleProcess P D b ξ) (t : ℕ) :
    let traj := fun s ω ↦ dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s
    let xbar := fun s ω ↦ TauCeti.finiteMean ℝ (traj s ω).1
    let Lf := L₀ + L₁ * ζ
    (∫ ω, dnsgdLyapunov f L₀ L₁ ζ η (traj (t + 1) ω).1 (traj (t + 1) ω).2.1 ∂P) ≤
      (∫ ω, dnsgdLyapunov f L₀ L₁ ζ η (traj t ω).1 (traj t ω).2.1 ∂P) -
        (5 * η / 8) * (∫ ω, ‖gradient (globalObj f) (xbar t ω)‖ ∂P) +
        3 * η ^ 2 * Lf / 4 := by
  intro traj xbar Lf
  have : Nonempty ι := IsNetworkMixingMatrix.nonempty (G := G) (W := W)
  have hglob := prop_global_l0l1 hf (ζ := ζ)
  have hL₁_nn : 0 ≤ L₁ := hglob.nonneg_right
  have hLf_nn : 0 ≤ Lf := hglob.nonneg_left
  have hL₁η : L₁ * η ≤ 1 := by nlinarith
  let ρ := gossipContractionFactor (Matrix.hermitianSpectralGap hW) K
  let M₀ := lyapunovM0 L₀ L₁ ζ
  let M₁ := lyapunovM1 L₁
  let M₂ := 3 * (ρ + 1) * Lf + 3 * ρ * Lf * L₁ * η
  let M₃ := 3 * ρ * L₁ * (L₁ * η + 1) + 3 * L₁
  have hρ_nn : 0 ≤ ρ := gossipContractionFactor_nonneg
    (spectralGap_pos_of_networkMixing G hW).le (spectralGap_le_one_of_networkMixing G hW) K
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hadm.rho_lt_one
  have hM₀_nn : 0 ≤ M₀ := Real.sqrt_nonneg _
  have hM₁_nn : 0 ≤ M₁ := mul_nonneg (Real.sqrt_nonneg _) hL₁_nn
  have hM₂_nn : 0 ≤ M₂ := by dsimp only [M₂]; positivity
  have hM₃_nn : 0 ≤ M₃ := by dsimp only [M₃]; positivity
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hsqrtm_pos : 0 < Real.sqrt (Fintype.card ι) := Real.sqrt_pos.2 hm_pos
  have int_t := dnsgdTrajectory_integrable_terms G hW hf (ζ := ζ) horacle hη h2L₁η K_hat K hb
    hadm.rho_lt_one hadm.rho_le_trust_region x₀ hproc t
  have int_t1 := dnsgdTrajectory_integrable_terms G hW hf (ζ := ζ) horacle hη h2L₁η K_hat K hb
    hadm.rho_lt_one hadm.rho_le_trust_region x₀ hproc (t + 1)
  let CX := fun s ω ↦ ‖(traj s ω).1 - WithLp.toLp 2 (fun _ ↦ xbar s ω)‖
  let CV := fun s ω ↦ ‖(traj s ω).2.1 - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ (traj s ω).2.1)‖
  let GN := fun s ω ↦ ‖gradient (globalObj f) (xbar s ω)‖
  have hprod_int : ∀ s, Integrable (fun ω ↦ (M₀ + M₁ * GN s ω) * CX s ω) P := fun s ↦ by
    have ints := dnsgdTrajectory_integrable_terms G hW hf (ζ := ζ) horacle hη h2L₁η K_hat K hb
      hadm.rho_lt_one hadm.rho_le_trust_region x₀ hproc s
    let C_x : ℝ := ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)
    have hCx_nn : 0 ≤ C_x := by positivity
    have hdom : Integrable (fun ω ↦ M₀ * C_x + (M₁ * C_x) * GN s ω) P :=
      (integrable_const _).add (ints.2.1.const_mul _)
    refine hdom.mono'
      ((aestronglyMeasurable_const.add
        (ints.2.1.aestronglyMeasurable.const_mul _)).mul ints.2.2.1.aestronglyMeasurable) ?_
    filter_upwards with ω
    have hM_nn : 0 ≤ M₀ + M₁ * GN s ω := add_nonneg hM₀_nn (mul_nonneg hM₁_nn (norm_nonneg _))
    rw [Real.norm_of_nonneg (mul_nonneg hM_nn (norm_nonneg _))]
    have hmul := mul_le_mul_of_nonneg_left
      (norm_dnsgdTrajectory_x_consensus_le G hW gradF x₀ hη K_hat K b hadm.rho_lt_one
        (fun r i k ↦ ξ r i k ω) s) hM_nn
    dsimp only [C_x, CX] at hmul ⊢
    linarith [show (M₀ + M₁ * GN s ω) * (ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)) =
      M₀ * (ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)) +
        (M₁ * (ρ * (Fintype.card ι : ℝ) * η / (1 - ρ))) * GN s ω by ring]
  have hGX_int : Integrable (fun ω ↦ GN t ω * CX t ω) P := by
    let C_x : ℝ := ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)
    have hCx_nn : 0 ≤ C_x := by positivity
    have hdom : Integrable (fun ω ↦ C_x * GN t ω) P := int_t.2.1.const_mul C_x
    refine hdom.mono'
      (int_t.2.1.aestronglyMeasurable.mul int_t.2.2.1.aestronglyMeasurable) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hmul := mul_le_mul_of_nonneg_left
      (norm_dnsgdTrajectory_x_consensus_le G hW gradF x₀ hη K_hat K b hadm.rho_lt_one
        (fun r i k ↦ ξ r i k ω) t) (norm_nonneg (GN t ω))
    rw [norm_norm] at hmul
    dsimp only [C_x, CX] at hmul ⊢
    linarith [show GN t ω * (ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)) =
      (ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)) * GN t ω by ring]
  have hMprod_int : Integrable (fun ω ↦ (M₂ + M₃ * GN t ω) * CX t ω) P := by
    let C_x : ℝ := ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)
    have hCx_nn : 0 ≤ C_x := by positivity
    have hdom : Integrable (fun ω ↦ M₂ * C_x + (M₃ * C_x) * GN t ω) P :=
      (integrable_const _).add (int_t.2.1.const_mul _)
    refine hdom.mono'
      ((aestronglyMeasurable_const.add
        (int_t.2.1.aestronglyMeasurable.const_mul _)).mul int_t.2.2.1.aestronglyMeasurable) ?_
    filter_upwards with ω
    have hM23_nn : 0 ≤ M₂ + M₃ * GN t ω := add_nonneg hM₂_nn (mul_nonneg hM₃_nn (norm_nonneg _))
    rw [Real.norm_of_nonneg (mul_nonneg hM23_nn (norm_nonneg _))]
    have hmul := mul_le_mul_of_nonneg_left
      (norm_dnsgdTrajectory_x_consensus_le G hW gradF x₀ hη K_hat K b hadm.rho_lt_one
        (fun r i k ↦ ξ r i k ω) t) hM23_nn
    dsimp only [C_x, CX] at hmul ⊢
    linarith [show (M₂ + M₃ * GN t ω) * (ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)) =
      M₂ * (ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)) +
        (M₃ * (ρ * (Fintype.card ι : ℝ) * η / (1 - ρ))) * GN t ω by ring]
  have hlyap_form : ∀ s, (fun ω ↦ dnsgdLyapunov f L₀ L₁ ζ η (traj s ω).1 (traj s ω).2.1) =
      fun ω ↦ globalObj f (xbar s ω) +
        (3 * η / Real.sqrt (Fintype.card ι)) * ((M₀ + M₁ * GN s ω) * CX s ω) +
        (2 * η / Real.sqrt (Fintype.card ι)) * CV s ω := fun _ ↦ by
    funext ω; unfold dnsgdLyapunov; dsimp only [xbar, CX, CV, GN, M₀, M₁]; ring
  have hLyap_int : ∀ s, Integrable
      (fun ω ↦ dnsgdLyapunov f L₀ L₁ ζ η (traj s ω).1 (traj s ω).2.1) P := fun s ↦ by
    have ints := dnsgdTrajectory_integrable_terms G hW hf (ζ := ζ) horacle hη h2L₁η K_hat K hb
      hadm.rho_lt_one hadm.rho_le_trust_region x₀ hproc s
    rw [hlyap_form s]
    exact (ints.1.add ((hprod_int s).const_mul _)).add (ints.2.2.2.1.const_mul _)
  have hLyap_eq : ∀ s,
      (∫ ω, dnsgdLyapunov f L₀ L₁ ζ η (traj s ω).1 (traj s ω).2.1 ∂P) =
      (∫ ω, globalObj f (xbar s ω) ∂P) +
        (3 * η / Real.sqrt (Fintype.card ι)) *
          (∫ ω, (M₀ + M₁ * GN s ω) * CX s ω ∂P) +
        (2 * η / Real.sqrt (Fintype.card ι)) * (∫ ω, CV s ω ∂P) := fun s ↦ by
    have ints := dnsgdTrajectory_integrable_terms G hW hf (ζ := ζ) horacle hη h2L₁η K_hat K hb
      hadm.rho_lt_one hadm.rho_le_trust_region x₀ hproc s
    have heq : (fun ω ↦ dnsgdLyapunov f L₀ L₁ ζ η (traj s ω).1 (traj s ω).2.1) =
        fun ω ↦ (globalObj f (xbar s ω) +
          (3 * η / Real.sqrt (Fintype.card ι)) * ((M₀ + M₁ * GN s ω) * CX s ω)) +
          (2 * η / Real.sqrt (Fintype.card ι)) * CV s ω := hlyap_form s
    have h1 : Integrable (fun ω ↦ globalObj f (xbar s ω)) P := ints.1
    have h2 : Integrable
        (fun ω ↦ (3 * η / Real.sqrt (Fintype.card ι)) * ((M₀ + M₁ * GN s ω) * CX s ω)) P :=
      (hprod_int s).const_mul _
    have h12 : Integrable (fun ω ↦ globalObj f (xbar s ω) +
        (3 * η / Real.sqrt (Fintype.card ι)) * ((M₀ + M₁ * GN s ω) * CX s ω)) P := h1.add h2
    have h3 : Integrable (fun ω ↦ (2 * η / Real.sqrt (Fintype.card ι)) * CV s ω) P :=
      ints.2.2.2.1.const_mul _
    rw [heq, integral_add h12 h3, integral_add h1 h2,
      integral_const_mul, integral_const_mul]
  have hprod_split : ∀ s, (∫ ω, (M₀ + M₁ * GN s ω) * CX s ω ∂P) =
      M₀ * (∫ ω, CX s ω ∂P) + M₁ * (∫ ω, GN s ω * CX s ω ∂P) := fun s ↦ by
    have ints := dnsgdTrajectory_integrable_terms G hW hf (ζ := ζ) horacle hη h2L₁η K_hat K hb
      hadm.rho_lt_one hadm.rho_le_trust_region x₀ hproc s
    have hGX_s : Integrable (fun ω ↦ GN s ω * CX s ω) P := by
      let C_x : ℝ := ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)
      have hCx_nn : 0 ≤ C_x := by positivity
      have hdom : Integrable (fun ω ↦ C_x * GN s ω) P := ints.2.1.const_mul C_x
      refine hdom.mono'
        (ints.2.1.aestronglyMeasurable.mul ints.2.2.1.aestronglyMeasurable) ?_
      filter_upwards with ω
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hmul := mul_le_mul_of_nonneg_left
        (norm_dnsgdTrajectory_x_consensus_le G hW gradF x₀ hη K_hat K b hadm.rho_lt_one
          (fun r i k ↦ ξ r i k ω) s) (norm_nonneg (GN s ω))
      rw [norm_norm] at hmul
      dsimp only [C_x, CX] at hmul ⊢
      linarith [show GN s ω * (ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)) =
        (ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)) * GN s ω by ring]
    have heq : (fun ω ↦ (M₀ + M₁ * GN s ω) * CX s ω) =
        fun ω ↦ M₀ * CX s ω + M₁ * (GN s ω * CX s ω) := by funext ω; ring
    rw [heq, integral_add (ints.2.2.1.const_mul _) (hGX_s.const_mul _),
      integral_const_mul, integral_const_mul]
  have hMprod_split : (∫ ω, (M₂ + M₃ * GN t ω) * CX t ω ∂P) =
      M₂ * (∫ ω, CX t ω ∂P) + M₃ * (∫ ω, GN t ω * CX t ω ∂P) := by
    have heq : (fun ω ↦ (M₂ + M₃ * GN t ω) * CX t ω) =
        fun ω ↦ M₂ * CX t ω + M₃ * (GN t ω * CX t ω) := by funext ω; ring
    rw [heq, integral_add (int_t.2.2.1.const_mul _) (hGX_int.const_mul _),
      integral_const_mul, integral_const_mul]
  have hX_term_le : (∫ ω, (M₀ + M₁ * GN (t + 1) ω) * CX (t + 1) ω ∂P) ≤
      ρ * ((M₀ + M₁ * Lf * η) * (∫ ω, CX t ω ∂P) +
        M₁ * (1 + L₁ * η) * (∫ ω, GN t ω * CX t ω ∂P) +
        (M₀ + M₁ * Lf * η) * ((Fintype.card ι : ℝ) * η) +
        M₁ * (1 + L₁ * η) * ((Fintype.card ι : ℝ) * η) * (∫ ω, GN t ω ∂P)) := by
    have hrhs_int : Integrable (fun ω ↦ ρ *
        ((M₀ + M₁ * Lf * η) * CX t ω + M₁ * (1 + L₁ * η) * (GN t ω * CX t ω) +
          (M₀ + M₁ * Lf * η) * ((Fintype.card ι : ℝ) * η) +
          M₁ * (1 + L₁ * η) * ((Fintype.card ι : ℝ) * η) * GN t ω)) P :=
      ((((int_t.2.2.1.const_mul _).add (hGX_int.const_mul _)).add (integrable_const _)).add
        (int_t.2.1.const_mul _)).const_mul ρ
    calc (∫ ω, (M₀ + M₁ * GN (t + 1) ω) * CX (t + 1) ω ∂P)
        ≤ ∫ ω, ρ * ((M₀ + M₁ * Lf * η) * CX t ω + M₁ * (1 + L₁ * η) * (GN t ω * CX t ω) +
            (M₀ + M₁ * Lf * η) * ((Fintype.card ι : ℝ) * η) +
            M₁ * (1 + L₁ * η) * ((Fintype.card ι : ℝ) * η) * GN t ω) ∂P := by
          refine integral_mono (hprod_int (t + 1)) hrhs_int fun ω ↦ ?_
          have hg1 := norm_gradient_dnsgdTrajectory_mean_x_succ_le G hW hf (ζ := ζ)
            gradF x₀ hη hL₁η K_hat K b (fun r i k ↦ ξ r i k ω) t
          have hx1 := norm_dnsgdTrajectory_x_consensus_succ_le G hW gradF x₀ hη K_hat K b
            (fun r i k ↦ ξ r i k ω) t
          have h1 : M₀ + M₁ * GN (t + 1) ω ≤
              (M₀ + M₁ * Lf * η) + M₁ * (1 + L₁ * η) * GN t ω := by
            dsimp only [GN, xbar, traj]
            nlinarith
          have h2 : (M₀ + M₁ * GN (t + 1) ω) * CX (t + 1) ω ≤
              ((M₀ + M₁ * Lf * η) + M₁ * (1 + L₁ * η) * GN t ω) *
                (ρ * (CX t ω + (Fintype.card ι : ℝ) * η)) :=
            mul_le_mul h1 hx1 (norm_nonneg _) (by positivity)
          have hring : ((M₀ + M₁ * Lf * η) + M₁ * (1 + L₁ * η) * GN t ω) *
              (ρ * (CX t ω + (Fintype.card ι : ℝ) * η)) =
              ρ * ((M₀ + M₁ * Lf * η) * CX t ω + M₁ * (1 + L₁ * η) * (GN t ω * CX t ω) +
                (M₀ + M₁ * Lf * η) * ((Fintype.card ι : ℝ) * η) +
                M₁ * (1 + L₁ * η) * ((Fintype.card ι : ℝ) * η) * GN t ω) := by ring
          linarith
      _ = ρ * ((M₀ + M₁ * Lf * η) * (∫ ω, CX t ω ∂P) +
            M₁ * (1 + L₁ * η) * (∫ ω, GN t ω * CX t ω ∂P) +
            (M₀ + M₁ * Lf * η) * ((Fintype.card ι : ℝ) * η) +
            M₁ * (1 + L₁ * η) * ((Fintype.card ι : ℝ) * η) * (∫ ω, GN t ω ∂P)) := by
          have h12 : Integrable (fun ω ↦
              (M₀ + M₁ * Lf * η) * CX t ω + M₁ * (1 + L₁ * η) * (GN t ω * CX t ω)) P :=
            (int_t.2.2.1.const_mul _).add (hGX_int.const_mul _)
          have h123 : Integrable (fun ω ↦
              (M₀ + M₁ * Lf * η) * CX t ω + M₁ * (1 + L₁ * η) * (GN t ω * CX t ω) +
                (M₀ + M₁ * Lf * η) * ((Fintype.card ι : ℝ) * η)) P :=
            h12.add (integrable_const _)
          rw [integral_const_mul,
            integral_add h123 (int_t.2.1.const_mul _),
            integral_add h12 (integrable_const _),
            integral_add (int_t.2.2.1.const_mul _) (hGX_int.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
            integral_const_mul, integral_const, probReal_univ, one_smul]
  have hdesc := lem_descent_mean_2 G hW hf (ζ := ζ) horacle hη h2L₁η K_hat K hb
    hadm.rho_lt_one hadm.rho_le_trust_region x₀ hproc t
  have hrecV := lem_recursion_V G hW hf (ζ := ζ) horacle hη h2L₁η K_hat K hb
    hadm.rho_lt_one hadm.rho_le_trust_region x₀ hproc t
  change (∫ ω, globalObj f (xbar (t + 1) ω) ∂P) ≤
      (∫ ω, globalObj f (xbar t ω) ∂P) - η * (1 - η * L₁ / 2) * (∫ ω, GN t ω ∂P) +
        2 * Real.sqrt 2 * η / Real.sqrt (Fintype.card ι) *
          (∫ ω, (M₀ + M₁ * GN t ω) * CX t ω ∂P) +
        η / Real.sqrt (Fintype.card ι) * (∫ ω, CV t ω ∂P) +
        2 * η * σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ)) +
        η ^ 2 * Lf / 2 at hdesc
  change (∫ ω, CV (t + 1) ω ∂P) ≤
      ρ * ((∫ ω, CV t ω ∂P) +
        (∫ ω, (M₂ + M₃ * GN t ω) * CX t ω ∂P) +
        (M₂ + M₃ * (∫ ω, GN t ω ∂P)) * ((Fintype.card ι : ℝ) * η) +
        2 * Real.sqrt (Fintype.card ι) * σ / Real.sqrt b) at hrecV
  rw [hLyap_eq (t + 1), hLyap_eq t, hprod_split t]
  have hscale_m : (Fintype.card ι : ℝ) / Real.sqrt (Fintype.card ι) =
      Real.sqrt (Fintype.card ι) := by
    rw [div_eq_iff hsqrtm_pos.ne', Real.mul_self_sqrt hm_pos.le]
  have hscale_noise : (2 * η / Real.sqrt (Fintype.card ι)) *
      (2 * Real.sqrt (Fintype.card ι) * σ / Real.sqrt b) =
      4 * η * σ / Real.sqrt b := by
    field_simp [hsqrtm_pos.ne']; ring
  have hcomb :
      (∫ ω, globalObj f (xbar (t + 1) ω) ∂P) +
        (3 * η / Real.sqrt (Fintype.card ι)) *
          (∫ ω, (M₀ + M₁ * GN (t + 1) ω) * CX (t + 1) ω ∂P) +
        (2 * η / Real.sqrt (Fintype.card ι)) * (∫ ω, CV (t + 1) ω ∂P) ≤
      (∫ ω, globalObj f (xbar t ω) ∂P) +
        (η / Real.sqrt (Fintype.card ι)) *
          (2 * Real.sqrt 2 * M₀ + ρ * (3 * (M₀ + M₁ * Lf * η) + 2 * M₂)) *
          (∫ ω, CX t ω ∂P) +
        (η / Real.sqrt (Fintype.card ι)) *
          (2 * Real.sqrt 2 * M₁ + ρ * (3 * M₁ * (1 + L₁ * η) + 2 * M₃)) *
          (∫ ω, GN t ω * CX t ω ∂P) +
        (η / Real.sqrt (Fintype.card ι)) * (1 + 2 * ρ) * (∫ ω, CV t ω ∂P) -
        η * (1 - η * L₁ / 2 -
          ρ * (3 * Real.sqrt (Fintype.card ι) * η * M₁ * (1 + L₁ * η) +
            2 * Real.sqrt (Fintype.card ι) * η * M₃)) *
          (∫ ω, GN t ω ∂P) +
        (2 * η * σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ)) + η ^ 2 * Lf / 2 +
          ρ * (3 * Real.sqrt (Fintype.card ι) * η ^ 2 * (M₀ + M₁ * Lf * η) +
            2 * Real.sqrt (Fintype.card ι) * η ^ 2 * M₂ +
            4 * η * σ / Real.sqrt b)) := by
    have h1 := mul_le_mul_of_nonneg_left hX_term_le
      (by positivity : 0 ≤ 3 * η / Real.sqrt (Fintype.card ι))
    have h2 := mul_le_mul_of_nonneg_left hrecV
      (by positivity : 0 ≤ 2 * η / Real.sqrt (Fintype.card ι))
    rw [hprod_split t] at hdesc
    rw [hMprod_split] at h2
    have hdesc_rew :
        2 * Real.sqrt 2 * η / Real.sqrt (Fintype.card ι) *
            (M₀ * (∫ ω, CX t ω ∂P) + M₁ * (∫ ω, GN t ω * CX t ω ∂P)) =
          (η / Real.sqrt (Fintype.card ι)) * (2 * Real.sqrt 2 * M₀) * (∫ ω, CX t ω ∂P) +
            (η / Real.sqrt (Fintype.card ι)) * (2 * Real.sqrt 2 * M₁) *
              (∫ ω, GN t ω * CX t ω ∂P) := by ring
    have hiden :
        (3 * η / Real.sqrt (Fintype.card ι)) *
            (ρ * ((M₀ + M₁ * Lf * η) * (∫ ω, CX t ω ∂P) +
              M₁ * (1 + L₁ * η) * (∫ ω, GN t ω * CX t ω ∂P) +
              (M₀ + M₁ * Lf * η) * ((Fintype.card ι : ℝ) * η) +
              M₁ * (1 + L₁ * η) * ((Fintype.card ι : ℝ) * η) * (∫ ω, GN t ω ∂P))) +
          (2 * η / Real.sqrt (Fintype.card ι)) *
            (ρ * ((∫ ω, CV t ω ∂P) +
              (M₂ * (∫ ω, CX t ω ∂P) + M₃ * (∫ ω, GN t ω * CX t ω ∂P)) +
              (M₂ + M₃ * (∫ ω, GN t ω ∂P)) * ((Fintype.card ι : ℝ) * η) +
              2 * Real.sqrt (Fintype.card ι) * σ / Real.sqrt b)) =
        (η / Real.sqrt (Fintype.card ι)) *
            (ρ * (3 * (M₀ + M₁ * Lf * η) + 2 * M₂)) * (∫ ω, CX t ω ∂P) +
          (η / Real.sqrt (Fintype.card ι)) *
            (ρ * (3 * M₁ * (1 + L₁ * η) + 2 * M₃)) * (∫ ω, GN t ω * CX t ω ∂P) +
          (η / Real.sqrt (Fintype.card ι)) * (2 * ρ) * (∫ ω, CV t ω ∂P) +
          η * (ρ * (3 * Real.sqrt (Fintype.card ι) * η * M₁ * (1 + L₁ * η) +
            2 * Real.sqrt (Fintype.card ι) * η * M₃)) * (∫ ω, GN t ω ∂P) +
          ρ * (3 * Real.sqrt (Fintype.card ι) * η ^ 2 * (M₀ + M₁ * Lf * η) +
            2 * Real.sqrt (Fintype.card ι) * η ^ 2 * M₂ +
            4 * η * σ / Real.sqrt b) := by
      calc _ = (η / Real.sqrt (Fintype.card ι)) *
              (ρ * (3 * (M₀ + M₁ * Lf * η) + 2 * M₂)) * (∫ ω, CX t ω ∂P) +
            (η / Real.sqrt (Fintype.card ι)) *
              (ρ * (3 * M₁ * (1 + L₁ * η) + 2 * M₃)) * (∫ ω, GN t ω * CX t ω ∂P) +
            (η / Real.sqrt (Fintype.card ι)) * (2 * ρ) * (∫ ω, CV t ω ∂P) +
            ((Fintype.card ι : ℝ) / Real.sqrt (Fintype.card ι)) * η *
              (ρ * (3 * η * M₁ * (1 + L₁ * η) + 2 * η * M₃)) * (∫ ω, GN t ω ∂P) +
            ρ * (((Fintype.card ι : ℝ) / Real.sqrt (Fintype.card ι)) *
              (3 * η ^ 2 * (M₀ + M₁ * Lf * η) + 2 * η ^ 2 * M₂) +
              (2 * η / Real.sqrt (Fintype.card ι)) *
                (2 * Real.sqrt (Fintype.card ι) * σ / Real.sqrt b)) := by ring
        _ = _ := by rw [hscale_m, hscale_noise]; ring
    linarith [hdesc, hdesc_rew, h1, h2, hiden]
  have hCX_nn : 0 ≤ ∫ ω, CX t ω ∂P := integral_nonneg fun _ ↦ norm_nonneg _
  have hGX_nn : 0 ≤ ∫ ω, GN t ω * CX t ω ∂P :=
    integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hCV_nn : 0 ≤ ∫ ω, CV t ω ∂P := integral_nonneg fun _ ↦ norm_nonneg _
  have hGN_nn : 0 ≤ ∫ ω, GN t ω ∂P := integral_nonneg fun _ ↦ norm_nonneg _
  have hc1 : (η / Real.sqrt (Fintype.card ι)) *
      (2 * Real.sqrt 2 * M₀ + ρ * (3 * (M₀ + M₁ * Lf * η) + 2 * M₂)) *
      (∫ ω, CX t ω ∂P) ≤
      (3 * η / Real.sqrt (Fintype.card ι)) * (M₀ * (∫ ω, CX t ω ∂P)) := by
    have hcoeff := hadm.coeff_X_const
    dsimp only at hcoeff
    have hm := mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ η / Real.sqrt (Fintype.card ι))
    have hm2 := mul_le_mul_of_nonneg_right hm hCX_nn
    linarith [show (η / Real.sqrt (Fintype.card ι)) * (3 * M₀) * (∫ ω, CX t ω ∂P) =
      (3 * η / Real.sqrt (Fintype.card ι)) * (M₀ * (∫ ω, CX t ω ∂P)) by ring]
  have hc2 : (η / Real.sqrt (Fintype.card ι)) *
      (2 * Real.sqrt 2 * M₁ + ρ * (3 * M₁ * (1 + L₁ * η) + 2 * M₃)) *
      (∫ ω, GN t ω * CX t ω ∂P) ≤
      (3 * η / Real.sqrt (Fintype.card ι)) * (M₁ * (∫ ω, GN t ω * CX t ω ∂P)) := by
    have hcoeff := hadm.coeff_X_grad
    dsimp only at hcoeff
    have hm := mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ η / Real.sqrt (Fintype.card ι))
    have hm2 := mul_le_mul_of_nonneg_right hm hGX_nn
    linarith [show (η / Real.sqrt (Fintype.card ι)) * (3 * M₁) * (∫ ω, GN t ω * CX t ω ∂P) =
      (3 * η / Real.sqrt (Fintype.card ι)) * (M₁ * (∫ ω, GN t ω * CX t ω ∂P)) by ring]
  have hc3 : (η / Real.sqrt (Fintype.card ι)) * (1 + 2 * ρ) * (∫ ω, CV t ω ∂P) ≤
      (2 * η / Real.sqrt (Fintype.card ι)) * (∫ ω, CV t ω ∂P) := by
    have hcoeff : 1 + 2 * ρ ≤ 2 := by linarith [hadm.rho_le_half]
    have hm := mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ η / Real.sqrt (Fintype.card ι))
    have hm2 := mul_le_mul_of_nonneg_right hm hCV_nn
    linarith [show (η / Real.sqrt (Fintype.card ι)) * 2 * (∫ ω, CV t ω ∂P) =
      (2 * η / Real.sqrt (Fintype.card ι)) * (∫ ω, CV t ω ∂P) by ring]
  have hc4 : (5 * η / 8) * (∫ ω, GN t ω ∂P) ≤
      η * (1 - η * L₁ / 2 -
        ρ * (3 * Real.sqrt (Fintype.card ι) * η * M₁ * (1 + L₁ * η) +
          2 * Real.sqrt (Fintype.card ι) * η * M₃)) *
        (∫ ω, GN t ω ∂P) := by
    have hcoeff := hadm.coeff_grad_descent
    dsimp only at hcoeff
    have h58 : 5 / 8 ≤ 1 - η * L₁ / 2 -
        ρ * (3 * Real.sqrt (Fintype.card ι) * η * M₁ * (1 + L₁ * η) +
          2 * Real.sqrt (Fintype.card ι) * η * M₃) := by linarith
    have hm := mul_le_mul_of_nonneg_left h58 hη
    have hm2 := mul_le_mul_of_nonneg_right hm hGN_nn
    linarith [show η * (5 / 8) * (∫ ω, GN t ω ∂P) = (5 * η / 8) * (∫ ω, GN t ω ∂P) by ring]
  have hc5 : 2 * η * σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ)) + η ^ 2 * Lf / 2 +
      ρ * (3 * Real.sqrt (Fintype.card ι) * η ^ 2 * (M₀ + M₁ * Lf * η) +
        2 * Real.sqrt (Fintype.card ι) * η ^ 2 * M₂ +
        4 * η * σ / Real.sqrt b) ≤
      3 * η ^ 2 * Lf / 4 := by
    have hcoeff := hadm.coeff_noise_bias
    dsimp only at hcoeff
    have h_noise1 : 2 * η * σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ)) ≤ η ^ 2 * Lf / 8 := by
      have hm := mul_le_mul_of_nonneg_left hb_noise hη
      linarith [show η * (2 * σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ))) =
        2 * η * σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ)) by ring,
        show η * (η * Lf / 8) = η ^ 2 * Lf / 8 by ring]
    have h_noise2 : ρ * (3 * Real.sqrt (Fintype.card ι) * η ^ 2 * (M₀ + M₁ * Lf * η) +
        2 * Real.sqrt (Fintype.card ι) * η ^ 2 * M₂ +
        4 * η * σ / Real.sqrt b) ≤ η ^ 2 * Lf / 8 := hcoeff
    linarith
  linarith [hcomb, hc1, hc2, hc3, hc4, hc5]

/-- **Theorem 1:** under Assumptions 1--4 (`IsLowerBounded (globalObj f)`,
local `(L₀, L₁)`-smoothness `hf`, bounded gradient dissimilarity `\zeta`, SFO oracle `horacle`,
and network mixing `W`), running DNSGD (`Algorithm 2`) for `T > 0` rounds with step size
`\eta = \min\{\epsilon/(4L_f + 1), 1/(2L_1)\}`, batch size
`b \ge \max\{256 (4L_f + 1)^2 \sigma^2 / (m L_f^2 \epsilon^2), 1024 L_1^2 \sigma^2 / (m L_f^2)\}`,
horizon `T \ge \max\{8 (4L_f + 1) \Delta_\Phi / \epsilon^2, 16 L_1 \Delta_\Phi / \epsilon\}`,
and admissible Chebyshev rounds `K` guarantees
`(1 / T) \sum_{t=0}^{T-1} \mathbb{E}[\|\nabla f(\bar{x}^t)\|] \le \epsilon / 2`. -/
theorem thm_main_mean_stationarity
    {D : ι → Measure Ξ}
    (G : SimpleGraph ι) {W : Matrix ι ι ℝ} [IsNetworkMixingMatrix G W] (hW : W.IsHermitian)
    {L₀ L₁ ζ σ : ℝ} {f : ι → E → ℝ} {gradF : ι → E → Ξ → E}
    (hbdd : IsLowerBounded (globalObj f))
    (hf : ∀ i, Optimization.IsLocalL0L1Smooth L₀ L₁ (f i))
    [HasBoundedGradDissimilarity f ζ]
    (horacle : IsStochasticGradOracle D f gradF σ)
    (hLf_pos : 0 < L₀ + L₁ * ζ)
    {ε : ℝ} (hε : 0 < ε)
    (K_hat K : ℕ) {b : ℕ} (hb : 0 < b)
    (hb1 : 256 * (4 * (L₀ + L₁ * ζ) + 1) ^ 2 * σ ^ 2 /
      ((Fintype.card ι : ℝ) * (L₀ + L₁ * ζ) ^ 2 * ε ^ 2) ≤ (b : ℝ))
    (hb2 : 1024 * L₁ ^ 2 * σ ^ 2 / ((Fintype.card ι : ℝ) * (L₀ + L₁ * ζ) ^ 2) ≤ (b : ℝ))
    (hadm : IsAdmissibleGossipContraction (Fintype.card ι) L₀ L₁ ζ σ
      (dnsgdStepSize (L₀ + L₁ * ζ) L₁ ε) b
      (gossipContractionFactor (Matrix.hermitianSpectralGap hW) K))
    (x₀ : E) {ξ : ℕ → ι → Fin b → Ω → Ξ} (hproc : IsIIDSampleProcess P D b ξ)
    {T : ℕ} (hT : 0 < T)
    (hT1 : 8 * (4 * (L₀ + L₁ * ζ) + 1) *
      dnsgdLyapunovGap P f x₀ (dnsgdStepSize (L₀ + L₁ * ζ) L₁ ε)
        (fun ω ↦ (dnsgdTrajectory W hW gradF x₀ (dnsgdStepSize (L₀ + L₁ * ζ) L₁ ε)
          K_hat K b (fun r i k ↦ ξ r i k ω) 0).2.1) / ε ^ 2 ≤ (T : ℝ))
    (hT2 : 16 * L₁ *
      dnsgdLyapunovGap P f x₀ (dnsgdStepSize (L₀ + L₁ * ζ) L₁ ε)
        (fun ω ↦ (dnsgdTrajectory W hW gradF x₀ (dnsgdStepSize (L₀ + L₁ * ζ) L₁ ε)
          K_hat K b (fun r i k ↦ ξ r i k ω) 0).2.1) / ε ≤ (T : ℝ)) :
    let η := dnsgdStepSize (L₀ + L₁ * ζ) L₁ ε
    let traj := fun s ω ↦ dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s
    let xbar := fun s ω ↦ TauCeti.finiteMean ℝ (traj s ω).1
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (∫ ω, ‖gradient (globalObj f) (xbar t ω)‖ ∂P) ≤ ε / 2 := by
  intro η traj xbar
  have : Nonempty ι := IsNetworkMixingMatrix.nonempty (G := G) (W := W)
  have hglob := prop_global_l0l1 hf (ζ := ζ)
  have hL₁_nn : 0 ≤ L₁ := hglob.nonneg_right
  let Lf := L₀ + L₁ * ζ
  have hη_pos : 0 < η := dnsgdStepSize_pos hLf_pos.le hL₁_nn hε
  have h2L₁η : 2 * L₁ * η ≤ 1 := two_mul_mul_dnsgdStepSize_le_one hL₁_nn
  have hL₁η : L₁ * η ≤ 1 := by nlinarith
  have hb_noise := batchSize_noise_bound_of_ge Fintype.card_pos hLf_pos hL₁_nn
    hε hb hb1 hb2
  let ΦE : ℕ → ℝ := fun s ↦ ∫ ω, dnsgdLyapunov f L₀ L₁ ζ η (traj s ω).1 (traj s ω).2.1 ∂P
  let GE : ℕ → ℝ := fun s ↦ ∫ ω, ‖gradient (globalObj f) (xbar s ω)‖ ∂P
  have hstep : ∀ t : ℕ, (5 * η / 8) * GE t ≤ ΦE t - ΦE (t + 1) + 3 * η ^ 2 * Lf / 4 := by
    intro t
    have hdec := lyapunov_one_step_decrease G hW hf (ζ := ζ) horacle hη_pos.le h2L₁η
      K_hat K hb hadm hb_noise x₀ hproc t
    dsimp only at hdec
    linarith
  have hsum : (5 * η / 8) * ∑ t ∈ Finset.range T, GE t ≤
      ΦE 0 - ΦE T + (T : ℝ) * (3 * η ^ 2 * Lf / 4) := by
    rw [Finset.mul_sum]
    calc (∑ t ∈ Finset.range T, (5 * η / 8) * GE t)
        ≤ ∑ t ∈ Finset.range T, (ΦE t - ΦE (t + 1) + 3 * η ^ 2 * Lf / 4) :=
          Finset.sum_le_sum fun t _ ↦ hstep t
      _ = (∑ t ∈ Finset.range T, (ΦE t - ΦE (t + 1))) +
            ∑ _t ∈ Finset.range T, (3 * η ^ 2 * Lf / 4) := Finset.sum_add_distrib
      _ = (ΦE 0 - ΦE T) + (T : ℝ) * (3 * η ^ 2 * Lf / 4) := by
          rw [Finset.sum_range_sub' ΦE T, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  let ΔΦ := dnsgdLyapunovGap P f x₀ η (fun ω ↦ (traj 0 ω).2.1)
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hΦ0 : ΦE 0 = globalObj f x₀ +
      (2 * η / Real.sqrt (Fintype.card ι)) *
        (∫ ω, ‖(traj 0 ω).2.1 -
          WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ (traj 0 ω).2.1)‖ ∂P) := by
    dsimp only [ΦE, dnsgdLyapunov]
    have hx0 : ∀ ω, xbar 0 ω = x₀ := fun ω ↦ by
      change TauCeti.finiteMean ℝ (fun _ : ι ↦ x₀) = x₀
      rw [TauCeti.finiteMean_eq_inv_smul_sum (z := fun _ : ι ↦ x₀), Finset.sum_const,
        Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_pos.ne',
        one_smul]
    have hX0_zero : ∀ ω, ‖(traj 0 ω).1 - WithLp.toLp 2 (fun _ ↦ x₀)‖ = 0 := fun ω ↦ by
      have heq : (traj 0 ω).1 = WithLp.toLp 2 (fun _ : ι ↦ x₀) := rfl
      rw [heq, sub_self, norm_zero]
    have hrew : (fun ω ↦ globalObj f (xbar 0 ω) +
        (3 * η / Real.sqrt (Fintype.card ι)) *
          (lyapunovM0 L₀ L₁ ζ + lyapunovM1 L₁ * ‖gradient (globalObj f) (xbar 0 ω)‖) *
          ‖(traj 0 ω).1 - WithLp.toLp 2 (fun _ ↦ xbar 0 ω)‖ +
        (2 * η / Real.sqrt (Fintype.card ι)) *
          ‖(traj 0 ω).2.1 - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ (traj 0 ω).2.1)‖) =
        fun ω ↦ globalObj f x₀ +
          (2 * η / Real.sqrt (Fintype.card ι)) *
            ‖(traj 0 ω).2.1 - WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ (traj 0 ω).2.1)‖ := by
      ext ω; rw [hx0 ω, hX0_zero ω]; ring
    have int0 := dnsgdTrajectory_integrable_terms G hW hf (ζ := ζ) horacle hη_pos.le h2L₁η
      K_hat K hb hadm.rho_lt_one hadm.rho_le_trust_region x₀ hproc 0
    rw [hrew, integral_add (integrable_const _) (int0.2.2.2.1.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  have hΦT : objInf (globalObj f) ≤ ΦE T := by
    dsimp only [ΦE]
    calc objInf (globalObj f)
        = ∫ _ : Ω, objInf (globalObj f) ∂P := by rw [integral_const, probReal_univ, one_smul]
      _ ≤ ∫ ω, dnsgdLyapunov f L₀ L₁ ζ η (traj T ω).1 (traj T ω).2.1 ∂P :=
          integral_mono (integrable_const _)
            (by
              have intT := dnsgdTrajectory_integrable_terms G hW hf (ζ := ζ) horacle hη_pos.le h2L₁η
                K_hat K hb hadm.rho_lt_one hadm.rho_le_trust_region x₀ hproc T
              let ρ := gossipContractionFactor (Matrix.hermitianSpectralGap hW) K
              have h1ρ : 0 < 1 - ρ := sub_pos.2 hadm.rho_lt_one
              have hρ_nn : 0 ≤ ρ := gossipContractionFactor_nonneg
                (spectralGap_pos_of_networkMixing G hW).le
                (spectralGap_le_one_of_networkMixing G hW) K
              let C_x : ℝ := ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)
              have hCx_nn : 0 ≤ C_x := by positivity
              have hp : Integrable (fun ω ↦
                  (lyapunovM0 L₀ L₁ ζ + lyapunovM1 L₁ * ‖gradient (globalObj f) (xbar T ω)‖) *
                    ‖(traj T ω).1 - WithLp.toLp 2 (fun _ ↦ xbar T ω)‖) P := by
                have hM₀_nn : 0 ≤ lyapunovM0 L₀ L₁ ζ := Real.sqrt_nonneg _
                have hM₁_nn : 0 ≤ lyapunovM1 L₁ := mul_nonneg (Real.sqrt_nonneg _) hL₁_nn
                have hdom : Integrable (fun ω ↦
                    lyapunovM0 L₀ L₁ ζ * C_x +
                      (lyapunovM1 L₁ * C_x) * ‖gradient (globalObj f) (xbar T ω)‖) P :=
                  (integrable_const _).add (intT.2.1.const_mul _)
                refine hdom.mono'
                  ((aestronglyMeasurable_const.add
                    (intT.2.1.aestronglyMeasurable.const_mul _)).mul
                    intT.2.2.1.aestronglyMeasurable) ?_
                filter_upwards with ω
                have hM_nonneg : 0 ≤ lyapunovM0 L₀ L₁ ζ +
                    lyapunovM1 L₁ * ‖gradient (globalObj f) (xbar T ω)‖ :=
                  add_nonneg hM₀_nn (mul_nonneg hM₁_nn (norm_nonneg _))
                rw [Real.norm_of_nonneg (mul_nonneg hM_nonneg (norm_nonneg _))]
                have hmul := mul_le_mul_of_nonneg_left
                  (norm_dnsgdTrajectory_x_consensus_le G hW gradF x₀ hη_pos.le K_hat K b
                    hadm.rho_lt_one (fun r i k ↦ ξ r i k ω) T) hM_nonneg
                dsimp only [C_x] at hmul ⊢
                linarith [show (lyapunovM0 L₀ L₁ ζ +
                  lyapunovM1 L₁ * ‖gradient (globalObj f) (xbar T ω)‖) *
                    (ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)) =
                  lyapunovM0 L₀ L₁ ζ * (ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)) +
                    lyapunovM1 L₁ * (ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)) *
                      ‖gradient (globalObj f) (xbar T ω)‖ by ring]
              have hlyapT : (fun ω ↦ dnsgdLyapunov f L₀ L₁ ζ η (traj T ω).1 (traj T ω).2.1) =
                  fun ω ↦ globalObj f (xbar T ω) +
                    (3 * η / Real.sqrt (Fintype.card ι)) *
                      ((lyapunovM0 L₀ L₁ ζ + lyapunovM1 L₁ * ‖gradient (globalObj f) (xbar T ω)‖) *
                        ‖(traj T ω).1 - WithLp.toLp 2 (fun _ ↦ xbar T ω)‖) +
                    (2 * η / Real.sqrt (Fintype.card ι)) *
                      ‖(traj T ω).2.1 -
                        WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ (traj T ω).2.1)‖ := by
                funext ω; unfold dnsgdLyapunov; dsimp only [xbar]; ring
              rw [hlyapT]
              exact (intT.1.add (hp.const_mul _)).add (intT.2.2.2.1.const_mul _))
            fun ω ↦ dnsgdLyapunov_ge_objInf hbdd hL₁_nn hη_pos.le _ _
  have hΔΦ : ΦE 0 - ΦE T ≤ ΔΦ := by
    dsimp only [ΔΦ, dnsgdLyapunovGap]
    linarith [hΦ0, hΦT]
  have hΔΦ_nn : 0 ≤ ΔΦ := by
    dsimp only [ΔΦ, dnsgdLyapunovGap]
    have h1 : objInf (globalObj f) ≤ globalObj f x₀ := @objInf_le E (globalObj f) hbdd x₀
    have h2 : 0 ≤ ∫ ω, ‖(traj 0 ω).2.1 -
        WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ (traj 0 ω).2.1)‖ ∂P :=
      integral_nonneg fun _ ↦ norm_nonneg _
    have h3 : 0 ≤ 2 * η / Real.sqrt (Fintype.card ι) := by positivity
    nlinarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have havg : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, GE t ≤
      8 * ΔΦ / (5 * η * (T : ℝ)) + 6 * η * Lf / 5 := by
    have hmul : (5 * η * (T : ℝ)) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, GE t) ≤
        8 * ΔΦ + (5 * η * (T : ℝ)) * (6 * η * Lf / 5) := by
      have hlhs : (5 * η * (T : ℝ)) * ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, GE t) =
          8 * ((5 * η / 8) * ∑ t ∈ Finset.range T, GE t) := by
        field_simp [hT_pos.ne']
      rw [hlhs]
      linarith [hsum, hΔΦ, show 8 * ((T : ℝ) * (3 * η ^ 2 * Lf / 4)) =
        (5 * η * (T : ℝ)) * (6 * η * Lf / 5) by ring]
    have hden : 0 < 5 * η * (T : ℝ) := by positivity
    rw [div_add', le_div_iff₀ hden]
    · linarith
    · exact hden.ne'
  have hterm1 : 8 * ΔΦ / (5 * η * (T : ℝ)) ≤ ε / 5 := by
    have hden : 0 < 5 * η * (T : ℝ) := by positivity
    rw [div_le_div_iff₀ hden (by norm_num)]
    have hbranch : η = ε / (4 * Lf + 1) ∨ (0 < L₁ ∧ η = 1 / (2 * L₁)) := by
      dsimp only [η, dnsgdStepSize]
      split_ifs with h0
      · exact Or.inl rfl
      · have hL₁_pos : 0 < L₁ := lt_of_le_of_ne hL₁_nn (Ne.symm h0)
        rcases le_total (ε / (4 * Lf + 1)) (1 / (2 * L₁)) with hle | hle
        · exact Or.inl (min_eq_left hle)
        · exact Or.inr ⟨hL₁_pos, min_eq_right hle⟩
    rcases hbranch with hη_eq | ⟨hL₁_pos, hη_eq⟩
    · have hT1' : 8 * (4 * Lf + 1) * ΔΦ ≤ (T : ℝ) * ε ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos hε)).1 hT1
      have hmul_eq : ε * (5 * η * (T : ℝ)) * (4 * Lf + 1) = 5 * ((T : ℝ) * ε ^ 2) := by
        rw [hη_eq]; field_simp [(by positivity : 0 < 4 * Lf + 1).ne']
      have h4 : 0 < 4 * Lf + 1 := by positivity
      nlinarith
    · have hT2' : 16 * L₁ * ΔΦ ≤ (T : ℝ) * ε := (div_le_iff₀ hε).1 hT2
      have hmul_eq : ε * (5 * η * (T : ℝ)) * (2 * L₁) = 5 * ((T : ℝ) * ε) := by
        rw [hη_eq]; field_simp [hL₁_pos.ne']
      nlinarith
  have hterm2 : 6 * η * Lf / 5 ≤ 3 * ε / 10 := by
    have hη_le : η ≤ ε / (4 * Lf + 1) := dnsgdStepSize_le_div
    have h4 : 0 < 4 * Lf + 1 := by positivity
    have hmul : η * (4 * Lf + 1) ≤ ε := (le_div_iff₀ h4).1 hη_le
    nlinarith
  linarith

section FinsetIntegralHelper

omit [IsProbabilityMeasure P] [BorelSpace E] [SecondCountableTopology E] in
private theorem integrable_finset_sum' {α κ F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F]
    (s : Finset κ) {f : κ → α → F} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [IsProbabilityMeasure P] [BorelSpace E] [SecondCountableTopology E] in
private theorem integral_finset_sum' {α κ F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset κ) {f : κ → α → F} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end FinsetIntegralHelper

/-- **Corollary 1, Part 1:** choosing `\hat{K}` large enough so that
`\hat{\rho} \le \sqrt{m} \Delta_f /`
`(2\sqrt{2}\eta\sqrt{m\sigma^2/b + \sum_i \|\nabla f_i(x_0)\|^2})`
guarantees `\Delta_\Phi \le 2 \Delta_f` where `\Delta_f = f(x_0) - \inf_x f(x)`. -/
theorem cor_main_initial_lyapunov_bound
    {D : ι → Measure Ξ}
    (G : SimpleGraph ι) {W : Matrix ι ι ℝ} [IsNetworkMixingMatrix G W] (hW : W.IsHermitian)
    {f : ι → E → ℝ} {gradF : ι → E → Ξ → E} {σ : ℝ}
    (horacle : IsStochasticGradOracle D f gradF σ)
    {η : ℝ} (hη : 0 ≤ η) (K_hat K : ℕ) {b : ℕ} (hb : 0 < b)
    (x₀ : E) {ξ : ℕ → ι → Fin b → Ω → Ξ} (hproc : IsIIDSampleProcess P D b ξ)
    (hρhat : gossipContractionFactor (Matrix.hermitianSpectralGap hW) K_hat *
      (2 * η / Real.sqrt (Fintype.card ι)) *
      Real.sqrt ((Fintype.card ι : ℝ) * σ ^ 2 / (b : ℝ) + ∑ i : ι, ‖gradient (f i) x₀‖ ^ 2) ≤
      globalObj f x₀ - objInf (globalObj f)) :
    dnsgdLyapunovGap P f x₀ η
      (fun ω ↦ (dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) 0).2.1) ≤
      2 * (globalObj f x₀ - objInf (globalObj f)) := by
  have : Nonempty ι := IsNetworkMixingMatrix.nonempty (G := G) (W := W)
  have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hb
  let ρhat := gossipContractionFactor (Matrix.hermitianSpectralGap hW) K_hat
  have hρhat_nn : 0 ≤ ρhat := gossipContractionFactor_nonneg
    (spectralGap_pos_of_networkMixing G hW).le (spectralGap_le_one_of_networkMixing G hW) K_hat
  let G₀ : Ω → PiLp 2 fun _ : ι ↦ E := fun ω ↦ dnsgdInitGrad gradF x₀ b (fun i k ↦ ξ 0 i k ω)
  let X₀ : PiLp 2 fun _ : ι ↦ E := WithLp.toLp 2 fun _ ↦ x₀
  have hind0 : iIndepFun (fun p : ι × Fin b ↦ ξ 0 p.1 p.2) P :=
    hproc.indep.precomp (g := fun p : ι × Fin b ↦ (0, p.1, p.2))
      (fun p₁ p₂ h ↦ by
        have h1 := Prod.mk.inj h
        have h2 := Prod.mk.inj h1.2
        exact Prod.ext h2.1 h2.2)
  obtain ⟨hnoise_sq_int, hnoise_sq_le⟩ := integrable_and_integral_norm_batchGrad_sub_gradVec_sq_le
    horacle hb (fun i k ↦ hproc.meas 0 i k) (fun i k ↦ hproc.law 0 i k) hind0 X₀
  have hG0_meas : AEStronglyMeasurable G₀ P := by
    have hm_coord : ∀ i : ι, Measurable
        (fun ω ↦ TauCeti.finiteMean ℝ (fun k : Fin b ↦ gradF i x₀ (ξ 0 i k ω))) := fun i ↦ by
      have heq : (fun ω ↦ TauCeti.finiteMean ℝ (fun k : Fin b ↦ gradF i x₀ (ξ 0 i k ω))) =
          fun ω ↦ (b : ℝ)⁻¹ • ∑ k : Fin b, gradF i x₀ (ξ 0 i k ω) := by
        ext ω
        exact (TauCeti.finiteMean_eq_inv_smul_sum
          (z := fun k : Fin b ↦ gradF i x₀ (ξ 0 i k ω))).trans (by simp only [Fintype.card_fin])
      rw [heq]
      exact measurable_const.smul
        (Finset.measurable_sum _ fun k _ ↦
          (horacle.measurable_apply i x₀).comp (hproc.meas 0 i k))
    have hm_pi : Measurable (fun ω (i : ι) ↦
        TauCeti.finiteMean ℝ (fun k : Fin b ↦ gradF i x₀ (ξ 0 i k ω))) :=
      Measurable.of_eval hm_coord
    exact (PiLp.continuous_toLp 2 (fun _ : ι ↦ E)).comp_aestronglyMeasurable
      hm_pi.aestronglyMeasurable
  have hG0_int : Integrable G₀ P := by
    have hdom : Integrable (fun ω ↦ ‖G₀ ω - gradVec f X₀‖ + ‖gradVec f X₀‖) P := by
      have hnoise_l1 : Integrable (fun ω ↦ ‖G₀ ω - gradVec f X₀‖) P := by
        have hmeas_norm : AEStronglyMeasurable
            (fun ω ↦ ‖dnsgdBatchGrad gradF X₀ b (fun i k ↦ ξ 0 i k ω) - gradVec f X₀‖) P :=
          (hG0_meas.sub aestronglyMeasurable_const).norm
        refine ((integrable_const (1 : ℝ)).add hnoise_sq_int).mono' hmeas_norm ?_
        filter_upwards with ω
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        simp only [Pi.add_apply]
        have hdef : G₀ ω = dnsgdBatchGrad gradF X₀ b (fun i k ↦ ξ 0 i k ω) := rfl
        rw [hdef]
        nlinarith [sq_nonneg
          (‖dnsgdBatchGrad gradF X₀ b (fun i k ↦ ξ 0 i k ω) - gradVec f X₀‖ - 1)]
      exact hnoise_l1.add (integrable_const _)
    refine hdom.mono' hG0_meas ?_
    filter_upwards with ω
    simpa [sub_add_cancel] using norm_add_le (G₀ ω - gradVec f X₀) (gradVec f X₀)
  have hG0_mean : (∫ ω, G₀ ω ∂P) = gradVec f X₀ := by
    ext i
    have heval : (fun ω ↦ (G₀ ω).ofLp i) =
        fun ω ↦ (b : ℝ)⁻¹ • ∑ k : Fin b, gradF i x₀ (ξ 0 i k ω) := by
      ext ω
      change TauCeti.finiteMean ℝ (fun k : Fin b ↦ gradF i x₀ (ξ 0 i k ω)) = _
      exact (TauCeti.finiteMean_eq_inv_smul_sum
        (z := fun k : Fin b ↦ gradF i x₀ (ξ 0 i k ω))).trans (by simp only [Fintype.card_fin])
    let proj_i : (PiLp 2 fun _ : ι ↦ E) →L[ℝ] E :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ E) i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ E)).toContinuousLinearMap
    have hcomm := proj_i.integral_comp_comm hG0_int
    change (∫ ω, (G₀ ω).ofLp i ∂P) = (∫ ω, G₀ ω ∂P).ofLp i at hcomm
    rw [← hcomm, heval, integral_smul, integral_finset_sum' Finset.univ fun k _ ↦ by
      exact (integrable_map_measure (horacle.measurable_apply i x₀).aestronglyMeasurable
        (hproc.meas 0 i k).aemeasurable).1 (by rw [hproc.law 0 i k]; exact horacle.integrable i x₀)]
    have hk_eq : ∀ k : Fin b, (∫ ω, gradF i x₀ (ξ 0 i k ω) ∂P) = gradient (f i) x₀ := fun k ↦ by
      rw [← integral_map (μ := P) (hproc.meas 0 i k).aemeasurable
        (horacle.measurable_apply i x₀).aestronglyMeasurable,
        hproc.law 0 i k, horacle.unbiased i x₀]
    simp only [hk_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]
    rfl
  have hG0_sq_int : Integrable (fun ω ↦ ‖G₀ ω‖ ^ 2) P := by
    have hdom : Integrable (fun ω ↦ 2 * ‖G₀ ω - gradVec f X₀‖ ^ 2 + 2 * ‖gradVec f X₀‖ ^ 2) P :=
      (hnoise_sq_int.const_mul 2).add (integrable_const _)
    refine hdom.mono' (hG0_meas.norm.pow 2) ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖G₀ ω‖ ^ 2
        ≤ (‖G₀ ω - gradVec f X₀‖ + ‖gradVec f X₀‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [sub_add_cancel] using norm_add_le (G₀ ω - gradVec f X₀) (gradVec f X₀)) 2
      _ ≤ 2 * ‖G₀ ω - gradVec f X₀‖ ^ 2 + 2 * ‖gradVec f X₀‖ ^ 2 := by
          nlinarith [sq_nonneg (‖G₀ ω - gradVec f X₀‖ - ‖gradVec f X₀‖)]
  have hG0_sq_le : (∫ ω, ‖G₀ ω‖ ^ 2 ∂P) ≤
      (Fintype.card ι : ℝ) * σ ^ 2 / (b : ℝ) + ∑ i : ι, ‖gradient (f i) x₀‖ ^ 2 := by
    have hinner_int : Integrable (fun ω ↦ ⟪G₀ ω - gradVec f X₀, gradVec f X₀⟫_ℝ) P := by
      have h1 : Integrable (fun ω ↦ ⟪gradVec f X₀, G₀ ω - gradVec f X₀⟫_ℝ) P :=
        (innerSL ℝ (gradVec f X₀)).integrable_comp (hG0_int.sub (integrable_const (gradVec f X₀)))
      exact h1.congr (Filter.Eventually.of_forall fun ω ↦ real_inner_comm _ _)
    have hinner_zero : (∫ ω, ⟪G₀ ω - gradVec f X₀, gradVec f X₀⟫_ℝ ∂P) = 0 := by
      have hcomm := ContinuousLinearMap.integral_comp_comm (μ := P)
        (innerSL ℝ (gradVec f X₀)) (hG0_int.sub (integrable_const (gradVec f X₀)))
      have heq : (fun ω ↦ ⟪G₀ ω - gradVec f X₀, gradVec f X₀⟫_ℝ) =
          fun ω ↦ innerSL ℝ (gradVec f X₀) (G₀ ω - gradVec f X₀) := by
        funext ω; exact real_inner_comm _ _
      dsimp only [Pi.sub_apply] at hcomm
      rw [heq, hcomm, integral_sub hG0_int (integrable_const (gradVec f X₀)),
        integral_const, probReal_univ, one_smul, hG0_mean, sub_self, map_zero]
    have horth : (∫ ω, ‖G₀ ω‖ ^ 2 ∂P) =
        (∫ ω, ‖G₀ ω - gradVec f X₀‖ ^ 2 ∂P) + ‖gradVec f X₀‖ ^ 2 := by
      have hexp : (fun ω ↦ ‖G₀ ω‖ ^ 2) =
          fun ω ↦ (‖G₀ ω - gradVec f X₀‖ ^ 2 + 2 * ⟪G₀ ω - gradVec f X₀, gradVec f X₀⟫_ℝ) +
            ‖gradVec f X₀‖ ^ 2 := by
        funext ω
        have h1 : ‖G₀ ω‖ ^ 2 = ‖(G₀ ω - gradVec f X₀) + gradVec f X₀‖ ^ 2 := by
          simp [sub_add_cancel]
        rw [h1, norm_add_sq_real]
      have hG0_noise_sq_int : Integrable (fun ω ↦ ‖G₀ ω - gradVec f X₀‖ ^ 2) P := hnoise_sq_int
      have h12 : Integrable
          (fun ω ↦ ‖G₀ ω - gradVec f X₀‖ ^ 2 + 2 * ⟪G₀ ω - gradVec f X₀, gradVec f X₀⟫_ℝ) P :=
        hG0_noise_sq_int.add (hinner_int.const_mul 2)
      rw [hexp,
        integral_add h12 (integrable_const (‖gradVec f X₀‖ ^ 2)),
        integral_add hG0_noise_sq_int (hinner_int.const_mul 2),
        integral_const_mul, integral_const, probReal_univ, one_smul, hinner_zero]
      ring
    have hgrad_sq : ‖gradVec f X₀‖ ^ 2 = ∑ i : ι, ‖gradient (f i) x₀‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; rfl
    have hG0_noise_sq_le : (∫ ω, ‖G₀ ω - gradVec f X₀‖ ^ 2 ∂P) ≤
        (Fintype.card ι : ℝ) * σ ^ 2 / (b : ℝ) := hnoise_sq_le
    linarith [hG0_noise_sq_le, horth, hgrad_sq]
  have hG0_l1 : (∫ ω, ‖G₀ ω‖ ∂P) ≤
      Real.sqrt ((Fintype.card ι : ℝ) * σ ^ 2 / (b : ℝ) + ∑ i : ι, ‖gradient (f i) x₀‖ ^ 2) := by
    have hcs := integral_norm_sq_le_integral_sq G₀ hG0_meas hG0_sq_int
    exact Real.le_sqrt_of_sq_le (hcs.trans hG0_sq_le)
  have hV0_l1 : (∫ ω, ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) 0).2.1 -
      WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
        (dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) 0).2.1)‖ ∂P) ≤
      ρhat * Real.sqrt ((Fintype.card ι : ℝ) * σ ^ 2 / (b : ℝ) +
        ∑ i : ι, ‖gradient (f i) x₀‖ ^ 2) := by
    have hm_V0 : AEStronglyMeasurable (fun ω ↦
        ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) 0).2.1 -
          WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
            (dnsgdTrajectory W hW gradF x₀ η K_hat K b
              (fun r i k ↦ ξ r i k ω) 0).2.1)‖) P := by
      have hm_pi : Measurable (fun ω ↦ (Matrix.accGossip W hW (G₀ ω) K_hat).ofLp) := by
        have hm_G0_pi : Measurable (fun ω ↦ (G₀ ω).ofLp) := by
          refine Measurable.of_eval fun i ↦ ?_
          change Measurable (fun ω ↦ TauCeti.finiteMean ℝ (fun k : Fin b ↦ gradF i x₀ (ξ 0 i k ω)))
          have heq : (fun ω ↦ TauCeti.finiteMean ℝ (fun k : Fin b ↦ gradF i x₀ (ξ 0 i k ω))) =
              fun ω ↦ (b : ℝ)⁻¹ • ∑ k : Fin b, gradF i x₀ (ξ 0 i k ω) := by
            ext ω
            exact (TauCeti.finiteMean_eq_inv_smul_sum
              (z := fun k : Fin b ↦ gradF i x₀ (ξ 0 i k ω))).trans (by simp only [Fintype.card_fin])
          rw [heq]
          exact measurable_const.smul
            (Finset.measurable_sum _ fun k _ ↦
              (horacle.measurable_apply i x₀).comp (hproc.meas 0 i k))
        exact (measurable_accGossip_pi W hW K_hat).comp hm_G0_pi
      have hm_mean : Measurable
          (fun ω ↦ TauCeti.finiteMean ℝ (Matrix.accGossip W hW (G₀ ω) K_hat)) := by
        have heq : (fun ω ↦ TauCeti.finiteMean ℝ (Matrix.accGossip W hW (G₀ ω) K_hat)) =
            fun ω ↦ (Fintype.card ι : ℝ)⁻¹ •
              ∑ i : ι, (Matrix.accGossip W hW (G₀ ω) K_hat).ofLp i := by
          ext ω
          exact TauCeti.finiteMean_eq_inv_smul_sum
            (z := (Matrix.accGossip W hW (G₀ ω) K_hat).ofLp)
        rw [heq]
        exact measurable_const.smul
          (Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).comp hm_pi)
      exact (((continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : ι ↦ E))).measurable).comp
        (hm_pi.sub (Measurable.of_eval fun _ ↦ hm_mean))).aestronglyMeasurable
    calc (∫ ω, ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) 0).2.1 -
            WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
              (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                (fun r i k ↦ ξ r i k ω) 0).2.1)‖ ∂P)
        ≤ ∫ ω, ρhat * ‖G₀ ω‖ ∂P := by
          refine integral_mono ⟨hm_V0, (hG0_int.norm.const_mul ρhat).hasFiniteIntegral.mono'
            (Filter.Eventually.of_forall fun ω ↦ ?_)⟩ (hG0_int.norm.const_mul ρhat) fun ω ↦ ?_
          · rw [Real.norm_of_nonneg (norm_nonneg _)]
            have hmean := finiteMean_accGossip_of_networkMixing G hW (G₀ ω) K_hat
            change ‖Matrix.accGossip W hW (G₀ ω) K_hat -
              WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ (Matrix.accGossip W hW (G₀ ω) K_hat))‖ ≤ _
            rw [hmean]
            exact (norm_accGossip_sub_mean_le_of_networkMixing G hW (G₀ ω) K_hat).trans
              (mul_le_mul_of_nonneg_left (norm_sub_finiteMean_le (G₀ ω)) hρhat_nn)
          · have hmean := finiteMean_accGossip_of_networkMixing G hW (G₀ ω) K_hat
            change ‖Matrix.accGossip W hW (G₀ ω) K_hat -
              WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ (Matrix.accGossip W hW (G₀ ω) K_hat))‖ ≤ _
            rw [hmean]
            exact (norm_accGossip_sub_mean_le_of_networkMixing G hW (G₀ ω) K_hat).trans
              (mul_le_mul_of_nonneg_left (norm_sub_finiteMean_le (G₀ ω)) hρhat_nn)
      _ = ρhat * (∫ ω, ‖G₀ ω‖ ∂P) := integral_const_mul _ _
      _ ≤ ρhat * Real.sqrt ((Fintype.card ι : ℝ) * σ ^ 2 / (b : ℝ) +
            ∑ i : ι, ‖gradient (f i) x₀‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hG0_l1 hρhat_nn
  unfold dnsgdLyapunovGap
  have hmul : (2 * η / Real.sqrt (Fintype.card ι)) *
      (∫ ω, ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) 0).2.1 -
        WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
          (dnsgdTrajectory W hW gradF x₀ η K_hat K b
            (fun r i k ↦ ξ r i k ω) 0).2.1)‖ ∂P) ≤
      globalObj f x₀ - objInf (globalObj f) := by
    calc (2 * η / Real.sqrt (Fintype.card ι)) *
          (∫ ω, ‖(dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) 0).2.1 -
            WithLp.toLp 2 (fun _ ↦ TauCeti.finiteMean ℝ
              (dnsgdTrajectory W hW gradF x₀ η K_hat K b
                (fun r i k ↦ ξ r i k ω) 0).2.1)‖ ∂P)
        ≤ (2 * η / Real.sqrt (Fintype.card ι)) *
            (ρhat * Real.sqrt ((Fintype.card ι : ℝ) * σ ^ 2 / (b : ℝ) +
              ∑ i : ι, ‖gradient (f i) x₀‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hV0_l1 (by positivity)
      _ = ρhat * (2 * η / Real.sqrt (Fintype.card ι)) *
            Real.sqrt ((Fintype.card ι : ℝ) * σ ^ 2 / (b : ℝ) +
              ∑ i : ι, ‖gradient (f i) x₀‖ ^ 2) := by ring
      _ ≤ globalObj f x₀ - objInf (globalObj f) := hρhat
  linarith

/-- **Corollary 1, Part 2 (`lines 1345--1369`):** combining Theorem 1 with
`\rho \le \epsilon / (2 m \eta L_f + (m \eta L_1 + 1) \epsilon)` guarantees that every local agent
`i \in \iota` attains `(1 / T) \sum_{t=0}^{T-1} \mathbb{E}[\|\nabla f(x_i^t)\|] \le \epsilon`. -/
theorem cor_main_local_agent_stationarity
    {D : ι → Measure Ξ}
    (G : SimpleGraph ι) {W : Matrix ι ι ℝ} [IsNetworkMixingMatrix G W] (hW : W.IsHermitian)
    {L₀ L₁ ζ σ : ℝ} {f : ι → E → ℝ} {gradF : ι → E → Ξ → E}
    (hbdd : IsLowerBounded (globalObj f))
    (hf : ∀ i, Optimization.IsLocalL0L1Smooth L₀ L₁ (f i))
    [HasBoundedGradDissimilarity f ζ]
    (horacle : IsStochasticGradOracle D f gradF σ)
    (hLf_pos : 0 < L₀ + L₁ * ζ)
    {ε : ℝ} (hε : 0 < ε)
    (K_hat K : ℕ) {b : ℕ} (hb : 0 < b)
    (hb1 : 256 * (4 * (L₀ + L₁ * ζ) + 1) ^ 2 * σ ^ 2 /
      ((Fintype.card ι : ℝ) * (L₀ + L₁ * ζ) ^ 2 * ε ^ 2) ≤ (b : ℝ))
    (hb2 : 1024 * L₁ ^ 2 * σ ^ 2 / ((Fintype.card ι : ℝ) * (L₀ + L₁ * ζ) ^ 2) ≤ (b : ℝ))
    (hadm : IsAdmissibleGossipContraction (Fintype.card ι) L₀ L₁ ζ σ
      (dnsgdStepSize (L₀ + L₁ * ζ) L₁ ε) b
      (gossipContractionFactor (Matrix.hermitianSpectralGap hW) K))
    (hρ_loc : gossipContractionFactor (Matrix.hermitianSpectralGap hW) K ≤
      ε / (2 * (Fintype.card ι : ℝ) * dnsgdStepSize (L₀ + L₁ * ζ) L₁ ε * (L₀ + L₁ * ζ) +
        ((Fintype.card ι : ℝ) * dnsgdStepSize (L₀ + L₁ * ζ) L₁ ε * L₁ + 1) * ε))
    (x₀ : E) {ξ : ℕ → ι → Fin b → Ω → Ξ} (hproc : IsIIDSampleProcess P D b ξ)
    {T : ℕ} (hT : 0 < T)
    (hT1 : 8 * (4 * (L₀ + L₁ * ζ) + 1) *
      dnsgdLyapunovGap P f x₀ (dnsgdStepSize (L₀ + L₁ * ζ) L₁ ε)
        (fun ω ↦ (dnsgdTrajectory W hW gradF x₀ (dnsgdStepSize (L₀ + L₁ * ζ) L₁ ε)
          K_hat K b (fun r i k ↦ ξ r i k ω) 0).2.1) / ε ^ 2 ≤ (T : ℝ))
    (hT2 : 16 * L₁ *
      dnsgdLyapunovGap P f x₀ (dnsgdStepSize (L₀ + L₁ * ζ) L₁ ε)
        (fun ω ↦ (dnsgdTrajectory W hW gradF x₀ (dnsgdStepSize (L₀ + L₁ * ζ) L₁ ε)
          K_hat K b (fun r i k ↦ ξ r i k ω) 0).2.1) / ε ≤ (T : ℝ))
    (i : ι) :
    let η := dnsgdStepSize (L₀ + L₁ * ζ) L₁ ε
    let traj := fun s ω ↦ dnsgdTrajectory W hW gradF x₀ η K_hat K b (fun r i k ↦ ξ r i k ω) s
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (∫ ω, ‖gradient (globalObj f) ((traj t ω).1 i)‖ ∂P) ≤ ε := by
  intro η traj
  have : Nonempty ι := IsNetworkMixingMatrix.nonempty (G := G) (W := W)
  have hglob := prop_global_l0l1 hf (ζ := ζ)
  have hL₁_nn : 0 ≤ L₁ := hglob.nonneg_right
  let Lf := L₀ + L₁ * ζ
  have hη_pos : 0 < η := dnsgdStepSize_pos hLf_pos.le hL₁_nn hε
  have h2L₁η : 2 * L₁ * η ≤ 1 := two_mul_mul_dnsgdStepSize_le_one hL₁_nn
  have hL₁η : L₁ * η ≤ 1 := by nlinarith
  let ρ := gossipContractionFactor (Matrix.hermitianSpectralGap hW) K
  have hρ_nn : 0 ≤ ρ := gossipContractionFactor_nonneg
    (spectralGap_pos_of_networkMixing G hW).le (spectralGap_le_one_of_networkMixing G hW) K
  have h1ρ : 0 < 1 - ρ := sub_pos.2 hadm.rho_lt_one
  let xbar := fun s ω ↦ TauCeti.finiteMean ℝ (traj s ω).1
  have hmain := thm_main_mean_stationarity G hW hbdd hf (ζ := ζ) horacle hLf_pos hε K_hat K hb
    hb1 hb2 hadm x₀ hproc hT hT1 hT2
  dsimp only at hmain
  let C_x : ℝ := ρ * (Fintype.card ι : ℝ) * η / (1 - ρ)
  have hCx_nn : 0 ≤ C_x := by positivity
  have hterm_t : ∀ t : ℕ,
      (∫ ω, ‖gradient (globalObj f) ((traj t ω).1 i)‖ ∂P) ≤
        C_x * Lf + (1 + C_x * L₁) * (∫ ω, ‖gradient (globalObj f) (xbar t ω)‖ ∂P) := by
    intro t
    have intt := dnsgdTrajectory_integrable_terms G hW hf (ζ := ζ) horacle hη_pos.le h2L₁η
      K_hat K hb hadm.rho_lt_one hadm.rho_le_trust_region x₀ hproc t
    have hm_loc : AEStronglyMeasurable
        (fun ω ↦ ‖gradient (globalObj f) ((traj t ω).1 i)‖) P := by
      have hm_pi : Measurable (fun ω ↦ (traj t ω).1.ofLp) := by
        have heq : (fun ω ↦ (traj t ω).1.ofLp) =
            fun ω ↦ (trajOfPrefix W hW gradF x₀ η K_hat K b t
              (fun r i k ↦ ξ r.1 i k ω)).1.ofLp := by
          ext ω; simp only [traj, dnsgdTrajectory_eq_trajOfPrefix]
        rw [heq]
        exact (measurable_fst.comp (measurable_trajOfPrefix_pi W hW horacle.meas_gradF
          x₀ η K_hat K b t)).comp
          (Measurable.of_eval fun r ↦ Measurable.of_eval fun i ↦
            Measurable.of_eval fun k ↦ hproc.meas r.1 i k)
      exact (((measurable_gradient_local (globalObj f)).comp
        ((measurable_pi_apply i).comp hm_pi)).norm).aestronglyMeasurable
    have hrhs_int : Integrable
        (fun ω ↦ C_x * Lf + (1 + C_x * L₁) * ‖gradient (globalObj f) (xbar t ω)‖) P :=
      (integrable_const _).add (intt.2.1.const_mul _)
    have hpt : ∀ ω, ‖gradient (globalObj f) ((traj t ω).1 i)‖ ≤
        C_x * Lf + (1 + C_x * L₁) * ‖gradient (globalObj f) (xbar t ω)‖ := fun ω ↦ by
      have htri : ‖gradient (globalObj f) ((traj t ω).1 i)‖ ≤
          ‖gradient (globalObj f) ((traj t ω).1 i) - gradient (globalObj f) (xbar t ω)‖ +
            ‖gradient (globalObj f) (xbar t ω)‖ := by
        simpa [sub_add_cancel] using
          norm_add_le (gradient (globalObj f) ((traj t ω).1 i) - gradient (globalObj f) (xbar t ω))
            (gradient (globalObj f) (xbar t ω))
      have hrad : L₁ * ‖xbar t ω - (traj t ω).1 i‖ ≤ 1 := by
        rw [norm_sub_rev]
        exact norm_dnsgdTrajectory_x_coord_sub_mean_le_inv G hW gradF x₀ hη_pos.le hL₁_nn
          K_hat K b hadm.rho_le_trust_region _ t i
      have hlip := hglob.norm_gradient_sub_le hrad
      rw [norm_sub_rev (xbar t ω), norm_sub_rev] at hlip
      have hxi : ‖(traj t ω).1 i - xbar t ω‖ ≤ C_x :=
        (PiLp.norm_apply_le ((traj t ω).1 - WithLp.toLp 2 (fun _ ↦ xbar t ω)) i).trans
          (norm_dnsgdTrajectory_x_consensus_le G hW gradF x₀ hη_pos.le K_hat K b
            hadm.rho_lt_one _ t)
      have hprod := mul_le_mul_of_nonneg_left hxi
        (by positivity : 0 ≤ Lf + L₁ * ‖gradient (globalObj f) (xbar t ω)‖)
      dsimp only [Lf] at hprod
      linarith
    calc (∫ ω, ‖gradient (globalObj f) ((traj t ω).1 i)‖ ∂P)
        ≤ ∫ ω, (C_x * Lf + (1 + C_x * L₁) * ‖gradient (globalObj f) (xbar t ω)‖) ∂P :=
          integral_mono ⟨hm_loc, hrhs_int.hasFiniteIntegral.mono'
            (Filter.Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact hpt ω)⟩ hrhs_int hpt
      _ = C_x * Lf + (1 + C_x * L₁) * (∫ ω, ‖gradient (globalObj f) (xbar t ω)‖ ∂P) := by
          rw [integral_add (integrable_const _) (intt.2.1.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 hT
  have hsum : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      (∫ ω, ‖gradient (globalObj f) ((traj t ω).1 i)‖ ∂P) ≤
      C_x * Lf + (1 + C_x * L₁) * (ε / 2) := by
    calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          (∫ ω, ‖gradient (globalObj f) ((traj t ω).1 i)‖ ∂P)
        ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            (C_x * Lf + (1 + C_x * L₁) * (∫ ω, ‖gradient (globalObj f) (xbar t ω)‖ ∂P)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hterm_t t) (inv_nonneg.2 hT_pos.le)
      _ = C_x * Lf + (1 + C_x * L₁) *
            ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (∫ ω, ‖gradient (globalObj f) (xbar t ω)‖ ∂P)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.mul_sum, mul_add, ← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul]
          ring
      _ ≤ C_x * Lf + (1 + C_x * L₁) * (ε / 2) := by
          gcongr
  have hCx_bound : C_x * (Lf + L₁ * (ε / 2)) ≤ ε / 2 := by
    have hden_pos : 0 < 2 * (Fintype.card ι : ℝ) * η * Lf +
        ((Fintype.card ι : ℝ) * η * L₁ + 1) * ε := by
      have hm_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
      positivity
    have hmul := (le_div_iff₀ hden_pos).1 hρ_loc
    dsimp only [C_x]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h1ρ (by norm_num)]
    nlinarith
  linarith

/-- **Corollary 1, Part 3:** explicit
per-agent sample complexity `T * b` and communication complexity `T * K + \hat{K}` under
`T = \lceil \max\{16 (4 L_f + 1) \Delta_f / \epsilon^2, 32 L_1 \Delta_f / \epsilon\} \rceil`,
`b = \max\{1, \lceil \max\{256 (4 L_f + 1)^2 \sigma^2 / (m L_f^2 \epsilon^2),`
`1024 L_1^2 \sigma^2 / (m L_f^2)\} \rceil\}`,
`K = \lceil \frac{2 + \sqrt{2}}{\sqrt{\gamma}} \log(\sqrt{14} C_K) \rceil`, and
`\hat{K} = \lceil \frac{2 + \sqrt{2}}{\sqrt{\gamma}} \log(\sqrt{14} C_{\hat{K}}) \rceil`:
`T * b \le O(\frac{1}{m}(\frac{L_f \sigma^2 \Delta_f}{\epsilon^4} + \frac{\sigma^2}{\epsilon^2}`
`+ \frac{L_1^3 \sigma^2 \Delta_f}{L_f^2 \epsilon} + \frac{L_1^2 \sigma^2}{L_f^2})`
`+ \frac{L_f \Delta_f}{\epsilon^2} + \frac{L_1 \Delta_f}{\epsilon} + 1)` and
`T * K + \hat{K} \le \tilde{O}(\frac{L_f \Delta_f}{\sqrt{\gamma}\epsilon^2}`
`+ \frac{L_1 \Delta_f}{\sqrt{\gamma}\epsilon})`. -/
theorem cor_main_sample_and_communication_complexity
    {m : ℕ} (hm : 0 < m) {Lf L₁ σ Δf ε γ C_K C_K_hat : ℝ}
    (hLf : 0 < Lf) (hL₁ : 0 ≤ L₁) (hΔf : 0 ≤ Δf) (hε : 0 < ε)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hCK : 1 ≤ C_K) (hCK_hat : 1 ≤ C_K_hat) :
    let T := Nat.ceil (max (16 * (4 * Lf + 1) * Δf / ε ^ 2) (32 * L₁ * Δf / ε))
    let b := max 1 (Nat.ceil (max (256 * (4 * Lf + 1) ^ 2 * σ ^ 2 / ((m : ℝ) * Lf ^ 2 * ε ^ 2))
      (1024 * L₁ ^ 2 * σ ^ 2 / ((m : ℝ) * Lf ^ 2))))
    let K := Nat.ceil (((2 + Real.sqrt 2) / Real.sqrt γ) * Real.log (Real.sqrt 14 * C_K))
    let K_hat := Nat.ceil (((2 + Real.sqrt 2) / Real.sqrt γ) * Real.log (Real.sqrt 14 * C_K_hat))
    gossipContractionFactor γ K ≤ C_K⁻¹ ∧
      gossipContractionFactor γ K_hat ≤ C_K_hat⁻¹ ∧
      (T : ℝ) * (b : ℝ) ≤
        (16 * (4 * Lf + 1) * Δf / ε ^ 2 + 32 * L₁ * Δf / ε + 1) *
          (256 * (4 * Lf + 1) ^ 2 * σ ^ 2 / ((m : ℝ) * Lf ^ 2 * ε ^ 2) +
            1024 * L₁ ^ 2 * σ ^ 2 / ((m : ℝ) * Lf ^ 2) + 1) ∧
      (T : ℝ) * (K : ℝ) + (K_hat : ℝ) ≤
        (16 * (4 * Lf + 1) * Δf / ε ^ 2 + 32 * L₁ * Δf / ε + 1) *
          (((2 + Real.sqrt 2) / Real.sqrt γ) * Real.log (Real.sqrt 14 * C_K) + 1) +
          (((2 + Real.sqrt 2) / Real.sqrt γ) * Real.log (Real.sqrt 14 * C_K_hat) + 1) := by
  intro T b K K_hat
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hT_le : (T : ℝ) ≤ 16 * (4 * Lf + 1) * Δf / ε ^ 2 + 32 * L₁ * Δf / ε + 1 := by
    have hmax_nn : 0 ≤ max (16 * (4 * Lf + 1) * Δf / ε ^ 2) (32 * L₁ * Δf / ε) :=
      le_max_of_le_left (by positivity)
    have hceil := Nat.ceil_lt_add_one hmax_nn
    have hmax_le : max (16 * (4 * Lf + 1) * Δf / ε ^ 2) (32 * L₁ * Δf / ε) ≤
        16 * (4 * Lf + 1) * Δf / ε ^ 2 + 32 * L₁ * Δf / ε :=
      max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
    linarith
  have hb_le : (b : ℝ) ≤ 256 * (4 * Lf + 1) ^ 2 * σ ^ 2 / ((m : ℝ) * Lf ^ 2 * ε ^ 2) +
      1024 * L₁ ^ 2 * σ ^ 2 / ((m : ℝ) * Lf ^ 2) + 1 := by
    have hmax_nn : 0 ≤ max (256 * (4 * Lf + 1) ^ 2 * σ ^ 2 / ((m : ℝ) * Lf ^ 2 * ε ^ 2))
        (1024 * L₁ ^ 2 * σ ^ 2 / ((m : ℝ) * Lf ^ 2)) :=
      le_max_of_le_left (by positivity)
    have hceil := Nat.ceil_lt_add_one hmax_nn
    have hmax_le : max (256 * (4 * Lf + 1) ^ 2 * σ ^ 2 / ((m : ℝ) * Lf ^ 2 * ε ^ 2))
        (1024 * L₁ ^ 2 * σ ^ 2 / ((m : ℝ) * Lf ^ 2)) ≤
        256 * (4 * Lf + 1) ^ 2 * σ ^ 2 / ((m : ℝ) * Lf ^ 2 * ε ^ 2) +
          1024 * L₁ ^ 2 * σ ^ 2 / ((m : ℝ) * Lf ^ 2) :=
      max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
    dsimp only [b]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le (by linarith [show (0 : ℝ) ≤ 256 * (4 * Lf + 1) ^ 2 * σ ^ 2 /
      ((m : ℝ) * Lf ^ 2 * ε ^ 2) + 1024 * L₁ ^ 2 * σ ^ 2 / ((m : ℝ) * Lf ^ 2) by positivity])
      (by linarith)
  have h14_ge : (1 : ℝ) ≤ Real.sqrt 14 := Real.one_le_sqrt.2 (by norm_num)
  have hlog_CK : 0 ≤ Real.log (Real.sqrt 14 * C_K) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le h14_ge hCK)
  have hlog_CK_hat : 0 ≤ Real.log (Real.sqrt 14 * C_K_hat) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le h14_ge hCK_hat)
  have hK_le : (K : ℝ) ≤ ((2 + Real.sqrt 2) / Real.sqrt γ) * Real.log (Real.sqrt 14 * C_K) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hK_hat_le : (K_hat : ℝ) ≤
      ((2 + Real.sqrt 2) / Real.sqrt γ) * Real.log (Real.sqrt 14 * C_K_hat) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨gossipContractionFactor_le_inv_of_ge hγ0 hγ1 (by linarith) (Nat.le_ceil _),
    gossipContractionFactor_le_inv_of_ge hγ0 hγ1 (by linarith) (Nat.le_ceil _),
    mul_le_mul hT_le hb_le (Nat.cast_nonneg _) (by positivity), ?_⟩
  have hTK := mul_le_mul hT_le hK_le (Nat.cast_nonneg _) (by positivity)
  linarith

end MainConvergence

end Papers.arxiv_2509_08726
