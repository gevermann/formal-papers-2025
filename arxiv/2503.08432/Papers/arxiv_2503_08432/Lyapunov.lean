module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nam Van Tran, "A
   forward-reflected-anchored-backward splitting algorithm with double inertial effects for
   solving non-monotone inclusion problems", arXiv:2503.08432, https://arxiv.org/abs/2503.08432.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08432.Algorithm

/-!
# Lyapunov Energy and One-Step Descent Estimates for Double-Inertial FRAB Splitting

Parameter positivity bounds, constant-weight Lyapunov functional `lyapEnergy`, coercivity lower
bounds, and one-step quasi-Fejér / quasi-contractive descent inequalities supporting Lemma 3.4
and Theorem 3.1 of `main.tex` (`arXiv:2503.08432`).

## Main declarations

- `lyapA1`, `lyapA2`, `lyap_param_pos`: positivity of the step-size / inertial discriminant
  constants $a_1, a_2$ under Assumption 3.1(3)–(4).
- `lyapEnergy`, `lyapEnergy_lower_bound`, `lyapEnergy_nonneg`: Lyapunov energy functional and its
  coercivity bound in terms of $\|u_{k+2} - u^*\|^2$ and $\|u_{k+2} - u_{k+1}\|^2$.
- `lyap_step_ineq_bounded`, `lyap_step_ineq`, `exists_lyap_threshold`: eventual one-step
  Lyapunov descent inequalities for boundedness (Lemma 3.4) and strong convergence (Theorem 3.1).

## Source correspondence

Formalizes the Lyapunov estimates in Section 3 (`\label{sec3}`, lines 468–655) of
`main.tex` (`arXiv:2503.08432`).
-/

public section

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2503_08432

section LyapunovAnalysis

/-- First inertial-step discriminant constant $a_1$ from Section 3 of `arXiv:2503.08432`. -/
noncomputable def lyapA1 (L : ℝ≥0) (γ θ₁ θ₂ : ℝ) : ℝ :=
  1 - 3 * θ₁ - 2 * γ * (L : ℝ) - (1 + θ₁) * (|θ₂| - θ₂)

/-- Second inertial-step discriminant constant $a_2$ from Section 3 of `arXiv:2503.08432`. -/
noncomputable def lyapA2 (L : ℝ≥0) (γ θ₁ θ₂ : ℝ) : ℝ :=
  1 - 3 * θ₁ - 2 * γ * (L : ℝ) - 2 * |θ₂| + θ₂ - 2 * θ₁ * |θ₂| + 2 * θ₁ * θ₂

/-- Under Assumption 3.1(3)–(4), the discriminant constants $a_1, a_2$ and the coercivity weights
for $\|u_{k+2} - u^*\|^2$ and $\|u_{k+2} - u_{k+1}\|^2$ are strictly positive. -/
theorem lyap_param_pos {L : ℝ≥0} {γ θ₁ θ₂ : ℝ}
    (hL : 0 < L) (hγ₀ : 0 < γ) (hγ_upper : γ < 1 / (2 * (L : ℝ)))
    (hθ₁₀ : 0 ≤ θ₁) (hθ₁_upper : θ₁ < (1 - 2 * γ * (L : ℝ)) / 3)
    (hθ₂_lower : (3 * θ₁ - 1 + 2 * γ * (L : ℝ)) / (3 + 4 * θ₁) < θ₂)
    (hθ₂₀ : θ₂ ≤ 0) :
    0 < lyapA2 L γ θ₁ θ₂ ∧ lyapA2 L γ θ₁ θ₂ ≤ lyapA1 L γ θ₁ θ₂ ∧
      0 < 1 - 2 * θ₁ - γ * (L : ℝ) ∧
      0 < 1 - |θ₂| - 3 * θ₁ - 2 * γ * (L : ℝ) - lyapA2 L γ θ₁ θ₂ / 4 ∧
      -θ₂ < 1 - 2 * θ₁ - γ * (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr hL
  have h2γL : 2 * γ * (L : ℝ) < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (L : ℝ))).mp hγ_upper
    linarith
  have h3θ₁ : 3 * θ₁ < 1 - 2 * γ * (L : ℝ) := by linarith
  have hθ₂_mul : 3 * θ₁ - 1 + 2 * γ * (L : ℝ) < θ₂ * (3 + 4 * θ₁) :=
    (div_lt_iff₀ (by linarith : (0 : ℝ) < 3 + 4 * θ₁)).mp hθ₂_lower
  have habs : |θ₂| = -θ₂ := abs_of_nonpos hθ₂₀
  have hγL_pos : 0 < γ * (L : ℝ) := mul_pos hγ₀ hL_pos
  have ha2 : 0 < lyapA2 L γ θ₁ θ₂ := by
    dsimp only [lyapA2]
    rw [habs]
    nlinarith
  have ha12 : lyapA2 L γ θ₁ θ₂ ≤ lyapA1 L γ θ₁ θ₂ := by
    dsimp only [lyapA1, lyapA2]
    rw [habs]
    nlinarith
  have hc0 : 0 < 1 - 2 * θ₁ - γ * (L : ℝ) := by linarith
  have hc1 : 0 < 1 - |θ₂| - 3 * θ₁ - 2 * γ * (L : ℝ) - lyapA2 L γ θ₁ θ₂ / 4 := by
    dsimp only [lyapA2]
    rw [habs]
    nlinarith
  have hθ₂_hc0 : -θ₂ < 1 - 2 * θ₁ - γ * (L : ℝ) := by
    have h1 : -1 < 3 * θ₂ := by nlinarith
    linarith
  exact ⟨ha2, ha12, hc0, hc1, hθ₂_hc0⟩

/-- Constant-weight Lyapunov energy functional at step $k$ around $u^* \in \mathrm{zer}(F + G)$. -/
noncomputable def lyapEnergy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : H → H) (μ_F μ_G γ θ₁ θ₂ : ℝ) (L : ℝ≥0) (uStar : H) (u : ℕ → H) (k : ℕ) : ℝ :=
  let c₁ := 1 - |θ₂| - θ₁ - γ * (L : ℝ) - lyapA2 L γ θ₁ θ₂ / 4
  let c₂ := lyapA1 L γ θ₁ θ₂ - (5 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂
  (1 + 2 * γ * μ_F + 2 * γ * μ_G) * ‖u (k + 2) - uStar‖ ^ 2 -
    θ₁ * ‖u (k + 1) - uStar‖ ^ 2 - θ₂ * ‖u k - uStar‖ ^ 2 +
    2 * γ * ⟪G (u (k + 2)) - G (u (k + 1)), uStar - u (k + 2)⟫_ℝ +
    c₁ * ‖u (k + 2) - u (k + 1)‖ ^ 2 + c₂ * ‖u (k + 1) - u k‖ ^ 2

/-- Coercivity lower bound on `lyapEnergy` in terms of $\|u_{k+2} - u^*\|^2$ and
$\|u_{k+2} - u_{k+1}\|^2$. -/
theorem lyapEnergy_lower_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : H → H} {μ_F μ_G γ θ₁ θ₂ : ℝ} {L : ℝ≥0}
    (hG_lip : LipschitzWith L G) (hL : 0 < L)
    (hμ_sum : 0 ≤ μ_F + μ_G)
    (hγ₀ : 0 < γ) (hγ_upper : γ < 1 / (2 * (L : ℝ)))
    (hθ₁₀ : 0 ≤ θ₁) (hθ₁_upper : θ₁ < (1 - 2 * γ * (L : ℝ)) / 3)
    (hθ₂_lower : (3 * θ₁ - 1 + 2 * γ * (L : ℝ)) / (3 + 4 * θ₁) < θ₂)
    (hθ₂₀ : θ₂ ≤ 0) (uStar : H) (u : ℕ → H) (k : ℕ) :
    (1 - 2 * θ₁ - γ * (L : ℝ)) * ‖u (k + 2) - uStar‖ ^ 2 +
      (1 - |θ₂| - 3 * θ₁ - 2 * γ * (L : ℝ) - lyapA2 L γ θ₁ θ₂ / 4) *
        ‖u (k + 2) - u (k + 1)‖ ^ 2 ≤
      lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar u k := by
  obtain ⟨ha2, ha12, _, _⟩ :=
    lyap_param_pos hL hγ₀ hγ_upper hθ₁₀ hθ₁_upper hθ₂_lower hθ₂₀
  have hμ_term : ‖u (k + 2) - uStar‖ ^ 2 ≤
      (1 + 2 * γ * μ_F + 2 * γ * μ_G) * ‖u (k + 2) - uStar‖ ^ 2 := by
    have h1 : 0 ≤ 2 * γ * (μ_F + μ_G) := by positivity
    nlinarith [sq_nonneg ‖u (k + 2) - uStar‖]
  have hθ₂_term : 0 ≤ -θ₂ * ‖u k - uStar‖ ^ 2 := by
    nlinarith [sq_nonneg ‖u k - uStar‖]
  have hc₂_term :
      0 ≤ (lyapA1 L γ θ₁ θ₂ - (5 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂) * ‖u (k + 1) - u k‖ ^ 2 := by
    have : 0 ≤ lyapA1 L γ θ₁ θ₂ - (5 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂ := by linarith
    exact mul_nonneg this (sq_nonneg _)
  have hG_inner : -(γ * (L : ℝ)) * (‖u (k + 2) - u (k + 1)‖ ^ 2 + ‖u (k + 2) - uStar‖ ^ 2) ≤
      2 * γ * ⟪G (u (k + 2)) - G (u (k + 1)), uStar - u (k + 2)⟫_ℝ := by
    have hcs : -⟪G (u (k + 2)) - G (u (k + 1)), uStar - u (k + 2)⟫_ℝ ≤
        ‖G (u (k + 2)) - G (u (k + 1))‖ * ‖uStar - u (k + 2)‖ := by
      rw [← inner_neg_left]
      exact (real_inner_le_norm (-(G (u (k + 2)) - G (u (k + 1)))) (uStar - u (k + 2))).trans_eq
        (by rw [norm_neg])
    have hlip : ‖G (u (k + 2)) - G (u (k + 1))‖ ≤ (L : ℝ) * ‖u (k + 2) - u (k + 1)‖ := by
      simpa only [dist_eq_norm] using hG_lip.dist_le_mul (u (k + 2)) (u (k + 1))
    have hnorm_symm : ‖uStar - u (k + 2)‖ = ‖u (k + 2) - uStar‖ := norm_sub_rev _ _
    have hamgm : 2 * ‖u (k + 2) - u (k + 1)‖ * ‖u (k + 2) - uStar‖ ≤
        ‖u (k + 2) - u (k + 1)‖ ^ 2 + ‖u (k + 2) - uStar‖ ^ 2 :=
      two_mul_le_add_sq _ _
    have h1 : ‖G (u (k + 2)) - G (u (k + 1))‖ * ‖uStar - u (k + 2)‖ ≤
        (L : ℝ) * ‖u (k + 2) - u (k + 1)‖ * ‖u (k + 2) - uStar‖ := by
      rw [hnorm_symm]
      exact mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
    have h2 : (L : ℝ) * (2 * ‖u (k + 2) - u (k + 1)‖ * ‖u (k + 2) - uStar‖) ≤
        (L : ℝ) * (‖u (k + 2) - u (k + 1)‖ ^ 2 + ‖u (k + 2) - uStar‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hamgm (NNReal.coe_nonneg L)
    have h3 : 2 * (-⟪G (u (k + 2)) - G (u (k + 1)), uStar - u (k + 2)⟫_ℝ) ≤
        (L : ℝ) * (‖u (k + 2) - u (k + 1)‖ ^ 2 + ‖u (k + 2) - uStar‖ ^ 2) := by
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hγ₀.le
    linarith
  have htri : ‖u (k + 1) - uStar‖ ^ 2 ≤
      2 * ‖u (k + 2) - u (k + 1)‖ ^ 2 + 2 * ‖u (k + 2) - uStar‖ ^ 2 := by
    have hsub : u (k + 1) - uStar = (u (k + 2) - uStar) - (u (k + 2) - u (k + 1)) := by abel
    have hnorm : ‖u (k + 1) - uStar‖ ≤ ‖u (k + 2) - uStar‖ + ‖u (k + 2) - u (k + 1)‖ := by
      rw [hsub]; exact norm_sub_le _ _
    have hsq : ‖u (k + 1) - uStar‖ ^ 2 ≤
        (‖u (k + 2) - uStar‖ + ‖u (k + 2) - u (k + 1)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith [sq_nonneg (‖u (k + 2) - uStar‖ - ‖u (k + 2) - u (k + 1)‖)]
  dsimp only [lyapEnergy]
  nlinarith

/-- Nonnegativity of `lyapEnergy` under Assumption 3.1. -/
theorem lyapEnergy_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : H → H} {μ_F μ_G γ θ₁ θ₂ : ℝ} {L : ℝ≥0}
    (hG_lip : LipschitzWith L G) (hL : 0 < L)
    (hμ_sum : 0 ≤ μ_F + μ_G)
    (hγ₀ : 0 < γ) (hγ_upper : γ < 1 / (2 * (L : ℝ)))
    (hθ₁₀ : 0 ≤ θ₁) (hθ₁_upper : θ₁ < (1 - 2 * γ * (L : ℝ)) / 3)
    (hθ₂_lower : (3 * θ₁ - 1 + 2 * γ * (L : ℝ)) / (3 + 4 * θ₁) < θ₂)
    (hθ₂₀ : θ₂ ≤ 0) (uStar : H) (u : ℕ → H) (k : ℕ) :
    0 ≤ lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar u k := by
  obtain ⟨_, _, hc0, hc1⟩ :=
    lyap_param_pos hL hγ₀ hγ_upper hθ₁₀ hθ₁_upper hθ₂_lower hθ₂₀
  have hlb := lyapEnergy_lower_bound hG_lip hL hμ_sum hγ₀ hγ_upper hθ₁₀ hθ₁_upper
    hθ₂_lower hθ₂₀ uStar u k
  nlinarith [sq_nonneg ‖u (k + 2) - uStar‖, sq_nonneg ‖u (k + 2) - u (k + 1)‖]

/-- Sharp two-step contraction bound on $\|u_{k+2} - u^*\|^2$ in terms of `lyapEnergy` at step
$k$: with $c := (-\theta_2)/(1 - 2\theta_1 - \gamma L)$, we have $0 \le c < 1$ and
$(-\theta_2)\|u_{k+2} - u^*\|^2 \le c \cdot \mathrm{lyapEnergy}(k)$. -/
theorem norm_next_sub_sq_le_lyapEnergy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {G : H → H} {μ_F μ_G γ θ₁ θ₂ : ℝ} {L : ℝ≥0}
    (hG_lip : LipschitzWith L G) (hL : 0 < L)
    (hμ_sum : 0 ≤ μ_F + μ_G)
    (hγ₀ : 0 < γ) (hγ_upper : γ < 1 / (2 * (L : ℝ)))
    (hθ₁₀ : 0 ≤ θ₁) (hθ₁_upper : θ₁ < (1 - 2 * γ * (L : ℝ)) / 3)
    (hθ₂_lower : (3 * θ₁ - 1 + 2 * γ * (L : ℝ)) / (3 + 4 * θ₁) < θ₂)
    (hθ₂₀ : θ₂ ≤ 0) (uStar : H) (u : ℕ → H) (k : ℕ) :
    let c := (-θ₂) / (1 - 2 * θ₁ - γ * (L : ℝ))
    0 ≤ c ∧ c < 1 ∧
      (-θ₂) * ‖u (k + 2) - uStar‖ ^ 2 ≤ c * lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar u k := by
  obtain ⟨_, _, hc0, hc1, hθ₂_hc0⟩ :=
    lyap_param_pos hL hγ₀ hγ_upper hθ₁₀ hθ₁_upper hθ₂_lower hθ₂₀
  let hc := 1 - 2 * θ₁ - γ * (L : ℝ)
  let c := (-θ₂) / hc
  have hc_nonneg : 0 ≤ c := div_nonneg (neg_nonneg.mpr hθ₂₀) hc0.le
  have hc_lt : c < 1 := (div_lt_one hc0).mpr hθ₂_hc0
  have hlb := lyapEnergy_lower_bound hG_lip hL hμ_sum hγ₀ hγ_upper hθ₁₀ hθ₁_upper
    hθ₂_lower hθ₂₀ uStar u k
  have h2 : 0 ≤ (1 - |θ₂| - 3 * θ₁ - 2 * γ * (L : ℝ) - lyapA2 L γ θ₁ θ₂ / 4) *
      ‖u (k + 2) - u (k + 1)‖ ^ 2 :=
    mul_nonneg hc1.le (sq_nonneg _)
  have hle1 : hc * ‖u (k + 2) - uStar‖ ^ 2 ≤ lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar u k := by
    dsimp only [hc]; linarith
  have hmul := mul_le_mul_of_nonneg_left hle1 hc_nonneg
  have hcancel : c * (hc * ‖u (k + 2) - uStar‖ ^ 2) = (-θ₂) * ‖u (k + 2) - uStar‖ ^ 2 := by
    dsimp only [c]
    rw [← mul_assoc, div_mul_cancel₀ _ hc0.ne']
  exact ⟨hc_nonneg, hc_lt, hcancel ▸ hmul⟩

private lemma norm_sub_inertial_sq_ge {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {θ₁ θ₂ : ℝ} (hθ₁₀ : 0 ≤ θ₁) (hθ₂₀ : θ₂ ≤ 0) (d₃ d₂ d₁ : H) :
    ‖d₃ - (θ₁ • d₂ + θ₂ • d₁)‖ ^ 2 ≥
      (1 - θ₁ - |θ₂|) * ‖d₃‖ ^ 2 +
        (θ₁ ^ 2 - θ₁ - θ₁ * |θ₂|) * ‖d₂‖ ^ 2 +
        (θ₂ ^ 2 - |θ₂| - θ₁ * |θ₂|) * ‖d₁‖ ^ 2 := by
  have hlin : d₃ - (θ₁ • d₂ + θ₂ • d₁) = d₃ + ((-(θ₁ • d₂)) + (-(θ₂ • d₁))) := by abel
  rw [hlin, norm_add_sq_real, norm_add_sq_real, norm_neg, norm_neg, norm_smul, norm_smul,
    Real.norm_of_nonneg hθ₁₀, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    inner_add_right, inner_neg_right, inner_neg_right, inner_neg_left, inner_neg_right, neg_neg,
    inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  have habs : |θ₂| = -θ₂ := abs_of_nonpos hθ₂₀
  have hc1 : -2 * (θ₁ * ⟪d₃, d₂⟫_ℝ) ≥ -θ₁ * (‖d₃‖ ^ 2 + ‖d₂‖ ^ 2) := by
    have hcs := real_inner_le_norm d₃ d₂
    have ham := two_mul_le_add_sq ‖d₃‖ ‖d₂‖
    nlinarith
  have hc2 : -2 * (θ₂ * ⟪d₃, d₁⟫_ℝ) ≥ -|θ₂| * (‖d₃‖ ^ 2 + ‖d₁‖ ^ 2) := by
    have hcs : -⟪d₃, d₁⟫_ℝ ≤ ‖d₃‖ * ‖d₁‖ := by
      rw [← inner_neg_left]
      exact (real_inner_le_norm (-d₃) d₁).trans_eq (by rw [norm_neg])
    have ham := two_mul_le_add_sq ‖d₃‖ ‖d₁‖
    rw [habs]
    nlinarith
  have hc3 : 2 * (θ₁ * (θ₂ * ⟪d₂, d₁⟫_ℝ)) ≥ -θ₁ * |θ₂| * (‖d₂‖ ^ 2 + ‖d₁‖ ^ 2) := by
    have hcs := real_inner_le_norm d₂ d₁
    have ham := two_mul_le_add_sq ‖d₂‖ ‖d₁‖
    rw [habs]
    nlinarith [mul_nonneg hθ₁₀ (neg_nonneg.mpr hθ₂₀)]
  linarith

private lemma lyap_coeff_bounds {L : ℝ≥0} {γ θ₁ θ₂ lk : ℝ}
    (hL : 0 < L) (hγ₀ : 0 < γ) (hγ_upper : γ < 1 / (2 * (L : ℝ)))
    (hθ₁₀ : 0 ≤ θ₁) (hθ₁_upper : θ₁ < (1 - 2 * γ * (L : ℝ)) / 3)
    (hθ₂_lower : (3 * θ₁ - 1 + 2 * γ * (L : ℝ)) / (3 + 4 * θ₁) < θ₂)
    (hθ₂₀ : θ₂ ≤ 0) (hlk_pos : 0 < lk) (hlk_lt : lk < 1)
    (hlk_d32 : lk * (2 * (1 - θ₁ - |θ₂|) - γ * (L : ℝ)) ≤ lyapA2 L γ θ₁ θ₂ / 8)
    (hlk_d21 : lk * (lyapA1 L γ θ₁ θ₂ - (3 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂) ≤
      lyapA2 L γ θ₁ θ₂ / 4) :
    (1 - |θ₂| - θ₁ - γ * (L : ℝ) - lyapA2 L γ θ₁ θ₂ / 4) + lyapA2 L γ θ₁ θ₂ / 8 ≤
      (1 - lk) ^ 2 * (1 - θ₁ - |θ₂|) - (1 - lk) * (γ * (L : ℝ)) ∧
    (1 - lk) * ((1 + θ₁) * (θ₁ - θ₂) + γ * (L : ℝ)) -
      (1 - lk) ^ 2 * (θ₁ ^ 2 - θ₁ - θ₁ * |θ₂|) +
      (lyapA1 L γ θ₁ θ₂ - (5 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂) ≤
    (1 - lk) * (1 - |θ₂| - θ₁ - γ * (L : ℝ) - lyapA2 L γ θ₁ θ₂ / 4) -
      (1 - lk) * (lyapA2 L γ θ₁ θ₂ / 8) ∧
    (1 - lk) * (-θ₂ * (θ₁ - θ₂)) -
      (1 - lk) ^ 2 * (θ₂ ^ 2 - |θ₂| - θ₁ * |θ₂|) ≤
      (1 - lk) * (lyapA1 L γ θ₁ θ₂ - (5 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂) -
        (1 - lk) * (lyapA2 L γ θ₁ θ₂ / 8) := by
  obtain ⟨ha2, _, _, hc1, _⟩ :=
    lyap_param_pos hL hγ₀ hγ_upper hθ₁₀ hθ₁_upper hθ₂_lower hθ₂₀
  have habs : |θ₂| = -θ₂ := abs_of_nonpos hθ₂₀
  have h1lk_nn : 0 ≤ 1 - lk := by linarith
  have hsq_le : (1 - lk) ^ 2 ≤ 1 - lk := by nlinarith
  have hγL_nn : 0 ≤ γ * (L : ℝ) := mul_nonneg hγ₀.le (NNReal.coe_nonneg L)
  have hpos_1 : 0 ≤ 1 - θ₁ - |θ₂| := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hid : ((1 - lk) ^ 2 * (1 - θ₁ - |θ₂|) - (1 - lk) * (γ * (L : ℝ))) -
        ((1 - |θ₂| - θ₁ - γ * (L : ℝ) - lyapA2 L γ θ₁ θ₂ / 4) + lyapA2 L γ θ₁ θ₂ / 8) =
        lk ^ 2 * (1 - θ₁ - |θ₂|) +
          (lyapA2 L γ θ₁ θ₂ / 8 - lk * (2 * (1 - θ₁ - |θ₂|) - γ * (L : ℝ))) := by ring
    have hsq_term : 0 ≤ lk ^ 2 * (1 - θ₁ - |θ₂|) := by positivity
    linarith [hid, hsq_term, hlk_d32]
  · have hθ₁_le1 : θ₁ ≤ 1 := by linarith [abs_nonneg θ₂]
    have hnonpos : θ₁ ^ 2 - θ₁ - θ₁ * |θ₂| ≤ 0 := by
      rw [habs]
      nlinarith [mul_nonneg hθ₁₀ (neg_nonneg.mpr hθ₂₀), mul_nonneg hθ₁₀ (sub_nonneg.mpr hθ₁_le1)]
    have hquad : -(1 - lk) ^ 2 * (θ₁ ^ 2 - θ₁ - θ₁ * |θ₂|) ≤
        -(1 - lk) * (θ₁ ^ 2 - θ₁ - θ₁ * |θ₂|) := by
      nlinarith
    have hid : (1 - |θ₂| - θ₁ - γ * (L : ℝ)) -
        ((1 + θ₁) * (θ₁ - θ₂) - (θ₁ ^ 2 - θ₁ - θ₁ * |θ₂|) + γ * (L : ℝ)) = lyapA1 L γ θ₁ θ₂ := by
      dsimp only [lyapA1]; rw [habs]; ring
    have hdiff : ((1 - lk) * (1 - |θ₂| - θ₁ - γ * (L : ℝ) - lyapA2 L γ θ₁ θ₂ / 4) -
        (1 - lk) * (lyapA2 L γ θ₁ θ₂ / 8)) -
        ((1 - lk) * ((1 + θ₁) * (θ₁ - θ₂) - (θ₁ ^ 2 - θ₁ - θ₁ * |θ₂|) + γ * (L : ℝ)) +
          (lyapA1 L γ θ₁ θ₂ - (5 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂)) =
        lyapA2 L γ θ₁ θ₂ / 4 - lk * (lyapA1 L γ θ₁ θ₂ - (3 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂) := by
      linear_combination (1 - lk) * hid
    linarith [hquad, hdiff, hlk_d21]
  · have habs_le1 : -θ₂ ≤ 1 := by linarith
    have hnonpos : θ₂ ^ 2 - |θ₂| - θ₁ * |θ₂| ≤ 0 := by
      rw [habs]
      nlinarith [mul_nonneg hθ₁₀ (neg_nonneg.mpr hθ₂₀),
        mul_nonneg (neg_nonneg.mpr hθ₂₀) (sub_nonneg.mpr habs_le1)]
    have hquad : -(1 - lk) ^ 2 * (θ₂ ^ 2 - |θ₂| - θ₁ * |θ₂|) ≤
        -(1 - lk) * (θ₂ ^ 2 - |θ₂| - θ₁ * |θ₂|) := by
      nlinarith
    have hid : lyapA1 L γ θ₁ θ₂ - lyapA2 L γ θ₁ θ₂ =
        -θ₂ * (θ₁ - θ₂) - (θ₂ ^ 2 - |θ₂| - θ₁ * |θ₂|) := by
      dsimp only [lyapA1, lyapA2]; rw [habs]; ring
    have hdiff : ((1 - lk) * (lyapA1 L γ θ₁ θ₂ - (5 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂) -
        (1 - lk) * (lyapA2 L γ θ₁ θ₂ / 8)) -
        (1 - lk) * (-θ₂ * (θ₁ - θ₂) - (θ₂ ^ 2 - |θ₂| - θ₁ * |θ₂|)) =
        (1 - lk) * (lyapA2 L γ θ₁ θ₂ / 4) := by
      linear_combination (1 - lk) * hid
    have hnn : 0 ≤ (1 - lk) * (lyapA2 L γ θ₁ θ₂ / 4) :=
      mul_nonneg h1lk_nn (by linarith)
    linarith [hquad, hdiff, hnn]

private lemma lyap_core_ineq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {F : H → Set H} {G : H → H} {μ_F μ_G γ : ℝ} (θ₁ θ₂ : ℝ) {L : ℝ≥0}
    (hF : IsMaximalGenMonotone μ_F F)
    (hG_mono : IsGenMonotone μ_G (ofFun G))
    (hG_lip : LipschitzWith L G)
    (hγ₀ : 0 < γ) (hγμ : 0 < 1 + γ * μ_F)
    {lam : ℕ → ℝ} (hlam₁ : ∀ k, lam k < 1)
    {uStar : H} (huStar : uStar ∈ zeroSet (opAdd F (ofFun G)))
    (wStar u₀ u₁ u₂ : H) (k : ℕ) :
    let u := frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂
    let w := u (k + 2) + θ₁ • (u (k + 2) - u (k + 1)) + θ₂ • (u (k + 1) - u k)
    let lk := lam (k + 2)
    let z := lk • wStar + (1 - lk) • w
    (1 + 2 * γ * μ_F + 2 * γ * μ_G) * ‖u (k + 3) - uStar‖ ^ 2 +
        2 * γ * ⟪G (u (k + 3)) - G (u (k + 2)), uStar - u (k + 3)⟫_ℝ ≤
      (‖z - uStar‖ ^ 2 - ‖u (k + 3) - z‖ ^ 2) +
        2 * γ * (1 - lk) * ⟪G (u (k + 2)) - G (u (k + 1)), uStar - u (k + 2)⟫_ℝ +
        (1 - lk) * (γ * (L : ℝ)) *
          (‖u (k + 2) - u (k + 1)‖ ^ 2 + ‖u (k + 3) - u (k + 2)‖ ^ 2) := by
  intro u w lk z
  let y := z - γ • G (u (k + 2)) - (γ * (1 - lk)) • (G (u (k + 2)) - G (u (k + 1)))
  have hu3 : u (k + 3) = resolvent F γ y := rfl
  have h1lk_pos : 0 < 1 - lk := sub_pos.mpr (hlam₁ (k + 2))
  have hFuStar : -G uStar ∈ F uStar := by
    simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff] at huStar
    obtain ⟨v, hv, _, rfl, heq⟩ := huStar
    have hv_eq : v = -G uStar := eq_neg_of_add_eq_zero_left heq
    rwa [hv_eq] at hv
  have hFu3 : γ⁻¹ • (y - u (k + 3)) ∈ F (u (k + 3)) := by
    rw [hu3]
    exact hF.sub_resolvent_mem hγ₀ hγμ y
  have hmonoF : μ_F * ‖u (k + 3) - uStar‖ ^ 2 ≤
      ⟪u (k + 3) - uStar, γ⁻¹ • (y - u (k + 3)) - (-G uStar)⟫_ℝ :=
    (isGenMonotone_iff.mp hF.isGenMonotone) hFu3 hFuStar
  have hmonoF_scaled : 2 * γ * μ_F * ‖u (k + 3) - uStar‖ ^ 2 ≤
      2 * ⟪u (k + 3) - z, uStar - u (k + 3)⟫_ℝ +
        2 * γ * ⟪G (u (k + 2)) - G uStar, uStar - u (k + 3)⟫_ℝ +
        2 * γ * (1 - lk) * ⟪G (u (k + 2)) - G (u (k + 1)), uStar - u (k + 2)⟫_ℝ +
        2 * γ * (1 - lk) * ⟪G (u (k + 2)) - G (u (k + 1)), u (k + 2) - u (k + 3)⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hmonoF (by positivity : 0 ≤ 2 * γ)
    have hinner_eq : 2 * γ * ⟪u (k + 3) - uStar, γ⁻¹ • (y - u (k + 3)) - (-G uStar)⟫_ℝ =
        2 * ⟪u (k + 3) - z, uStar - u (k + 3)⟫_ℝ +
          2 * γ * ⟪G (u (k + 2)) - G uStar, uStar - u (k + 3)⟫_ℝ +
          2 * γ * (1 - lk) * ⟪G (u (k + 2)) - G (u (k + 1)), uStar - u (k + 2)⟫_ℝ +
          2 * γ * (1 - lk) * ⟪G (u (k + 2)) - G (u (k + 1)), u (k + 2) - u (k + 3)⟫_ℝ := by
      rw [real_inner_comm, sub_eq_add_neg, inner_add_left, real_inner_smul_left]
      have hvec : y - u (k + 3) =
          -((u (k + 3) - z) + γ • (G (u (k + 2)) - G uStar) +
            (γ * (1 - lk)) • (G (u (k + 2)) - G (u (k + 1)))) + (-(γ • G uStar)) := by
        dsimp only [y]
        rw [smul_sub, smul_sub]
        abel
      rw [hvec]
      simp only [inner_add_left, inner_neg_left, real_inner_smul_left]
      have hsplit : uStar - u (k + 3) = (uStar - u (k + 2)) + (u (k + 2) - u (k + 3)) := by abel
      have h1 : ⟪G (u (k + 2)) - G (u (k + 1)), u (k + 3) - uStar⟫_ℝ =
          -(⟪G (u (k + 2)) - G (u (k + 1)), uStar - u (k + 2)⟫_ℝ +
            ⟪G (u (k + 2)) - G (u (k + 1)), u (k + 2) - u (k + 3)⟫_ℝ) := by
        rw [show u (k + 3) - uStar = -(uStar - u (k + 3)) by abel, inner_neg_right, hsplit,
          inner_add_right]
      have h2 : ⟪u (k + 3) - z, u (k + 3) - uStar⟫_ℝ =
          -⟪u (k + 3) - z, uStar - u (k + 3)⟫_ℝ := by
        rw [show u (k + 3) - uStar = -(uStar - u (k + 3)) by abel, inner_neg_right]
      have h3 : ⟪G (u (k + 2)) - G uStar, u (k + 3) - uStar⟫_ℝ =
          -⟪G (u (k + 2)) - G uStar, uStar - u (k + 3)⟫_ℝ := by
        rw [show u (k + 3) - uStar = -(uStar - u (k + 3)) by abel, inner_neg_right]
      rw [h1, h2, h3]
      field_simp [hγ₀.ne']
      ring
    linarith
  have h3pt : 2 * ⟪u (k + 3) - z, uStar - u (k + 3)⟫_ℝ =
      ‖z - uStar‖ ^ 2 - ‖u (k + 3) - uStar‖ ^ 2 - ‖u (k + 3) - z‖ ^ 2 := by
    have h := inner_sub_eq_half_norm_sq (u (k + 3)) uStar z
    rw [norm_sub_rev uStar (u (k + 3))] at h
    linarith
  have hmonoG : ⟪G (u (k + 2)) - G uStar, uStar - u (k + 3)⟫_ℝ ≤
      -⟪G (u (k + 3)) - G (u (k + 2)), uStar - u (k + 3)⟫_ℝ -
        μ_G * ‖u (k + 3) - uStar‖ ^ 2 := by
    have hG1 : μ_G * ‖u (k + 3) - uStar‖ ^ 2 ≤
        ⟪u (k + 3) - uStar, G (u (k + 3)) - G uStar⟫_ℝ :=
      (isGenMonotone_iff.mp hG_mono) rfl rfl
    have hG2 : ⟪G (u (k + 3)) - G uStar, uStar - u (k + 3)⟫_ℝ =
        -⟪u (k + 3) - uStar, G (u (k + 3)) - G uStar⟫_ℝ := by
      rw [show uStar - u (k + 3) = -(u (k + 3) - uStar) by abel, inner_neg_right, real_inner_comm]
    have hdecomp : ⟪G (u (k + 2)) - G uStar, uStar - u (k + 3)⟫_ℝ =
        -⟪G (u (k + 3)) - G (u (k + 2)), uStar - u (k + 3)⟫_ℝ -
          ⟪u (k + 3) - uStar, G (u (k + 3)) - G uStar⟫_ℝ := by
      rw [show G (u (k + 2)) - G uStar =
        (G (u (k + 3)) - G uStar) - (G (u (k + 3)) - G (u (k + 2))) by abel,
        inner_sub_left, hG2]
      ring
    linarith
  have hlipG : 2 * γ * ⟪G (u (k + 2)) - G (u (k + 1)), u (k + 2) - u (k + 3)⟫_ℝ ≤
      γ * (L : ℝ) * (‖u (k + 2) - u (k + 1)‖ ^ 2 + ‖u (k + 3) - u (k + 2)‖ ^ 2) := by
    have hcs : ⟪G (u (k + 2)) - G (u (k + 1)), u (k + 2) - u (k + 3)⟫_ℝ ≤
        ‖G (u (k + 2)) - G (u (k + 1))‖ * ‖u (k + 2) - u (k + 3)‖ :=
      real_inner_le_norm _ _
    have hlip : ‖G (u (k + 2)) - G (u (k + 1))‖ ≤ (L : ℝ) * ‖u (k + 2) - u (k + 1)‖ := by
      simpa only [dist_eq_norm] using hG_lip.dist_le_mul (u (k + 2)) (u (k + 1))
    have hsymm : ‖u (k + 2) - u (k + 3)‖ = ‖u (k + 3) - u (k + 2)‖ := norm_sub_rev _ _
    have hamgm : 2 * ‖u (k + 2) - u (k + 1)‖ * ‖u (k + 3) - u (k + 2)‖ ≤
        ‖u (k + 2) - u (k + 1)‖ ^ 2 + ‖u (k + 3) - u (k + 2)‖ ^ 2 :=
      two_mul_le_add_sq _ _
    have h1 : ‖G (u (k + 2)) - G (u (k + 1))‖ * ‖u (k + 2) - u (k + 3)‖ ≤
        (L : ℝ) * ‖u (k + 2) - u (k + 1)‖ * ‖u (k + 3) - u (k + 2)‖ := by
      rw [hsymm]
      exact mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
    have h2 : (L : ℝ) * (2 * ‖u (k + 2) - u (k + 1)‖ * ‖u (k + 3) - u (k + 2)‖) ≤
        (L : ℝ) * (‖u (k + 2) - u (k + 1)‖ ^ 2 + ‖u (k + 3) - u (k + 2)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hamgm (NNReal.coe_nonneg L)
    have h3 : 2 * ⟪G (u (k + 2)) - G (u (k + 1)), u (k + 2) - u (k + 3)⟫_ℝ ≤
        (L : ℝ) * (‖u (k + 2) - u (k + 1)‖ ^ 2 + ‖u (k + 3) - u (k + 2)‖ ^ 2) := by
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hγ₀.le
    linarith
  have h1 : 2 * γ * ⟪G (u (k + 2)) - G uStar, uStar - u (k + 3)⟫_ℝ ≤
      -(2 * γ * ⟪G (u (k + 3)) - G (u (k + 2)), uStar - u (k + 3)⟫_ℝ) -
        2 * γ * μ_G * ‖u (k + 3) - uStar‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hmonoG (by positivity : 0 ≤ 2 * γ)]
  have h2 : 2 * γ * (1 - lk) * ⟪G (u (k + 2)) - G (u (k + 1)), u (k + 2) - u (k + 3)⟫_ℝ ≤
      (1 - lk) * (γ * (L : ℝ)) *
        (‖u (k + 2) - u (k + 1)‖ ^ 2 + ‖u (k + 3) - u (k + 2)‖ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hlipG h1lk_pos.le
    nlinarith
  linarith [hmonoF_scaled, h3pt, h1, h2]

private lemma lyap_combine_ineq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {F : H → Set H} {G : H → H} {μ_F μ_G γ θ₁ θ₂ : ℝ} {L : ℝ≥0}
    (hF : IsMaximalGenMonotone μ_F F)
    (hG_mono : IsGenMonotone μ_G (ofFun G))
    (hG_lip : LipschitzWith L G) (hL : 0 < L)
    (hμ_sum : 0 ≤ μ_F + μ_G)
    (hγ₀ : 0 < γ) (hγ_upper : γ < 1 / (2 * (L : ℝ)))
    (hθ₁₀ : 0 ≤ θ₁) (hθ₁_upper : θ₁ < (1 - 2 * γ * (L : ℝ)) / 3)
    (hθ₂_lower : (3 * θ₁ - 1 + 2 * γ * (L : ℝ)) / (3 + 4 * θ₁) < θ₂)
    (hθ₂₀ : θ₂ ≤ 0) (hγμ : 0 < 1 + γ * μ_F)
    {lam : ℕ → ℝ} (hlam₀ : ∀ k, 0 < lam k) (hlam₁ : ∀ k, lam k < 1)
    {uStar : H} (huStar : uStar ∈ zeroSet (opAdd F (ofFun G)))
    (wStar u₀ u₁ u₂ : H) (k : ℕ) {extra : ℝ}
    (hlk_d32 : lam (k + 2) * (2 * (1 - θ₁ - |θ₂|) - γ * (L : ℝ)) ≤ lyapA2 L γ θ₁ θ₂ / 8)
    (hlk_d21 : lam (k + 2) * (lyapA1 L γ θ₁ θ₂ - (3 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂) ≤
      lyapA2 L γ θ₁ θ₂ / 4)
    (hz_bound :
      let u := frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂
      let w := u (k + 2) + θ₁ • (u (k + 2) - u (k + 1)) + θ₂ • (u (k + 1) - u k)
      let lk := lam (k + 2)
      let z := lk • wStar + (1 - lk) • w
      ‖z - uStar‖ ^ 2 - ‖u (k + 3) - z‖ ^ 2 ≤
        (1 - lk) * ‖w - uStar‖ ^ 2 - (1 - lk) ^ 2 * ‖u (k + 3) - w‖ ^ 2 + lk * extra) :
    let u := frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂
    lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar u (k + 1) +
        (lyapA2 L γ θ₁ θ₂ / 8) * ‖u (k + 3) - u (k + 2)‖ ^ 2 ≤
      (1 - lam (k + 2)) * lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar u k +
        lam (k + 2) * (extra + (-θ₂) * ‖u (k + 1) - uStar‖ ^ 2) -
        (1 - lam (k + 2)) * (lyapA2 L γ θ₁ θ₂ / 8) *
          (‖u (k + 2) - u (k + 1)‖ ^ 2 + ‖u (k + 1) - u k‖ ^ 2) := by
  intro u
  let w := u (k + 2) + θ₁ • (u (k + 2) - u (k + 1)) + θ₂ • (u (k + 1) - u k)
  let lk := lam (k + 2)
  let z := lk • wStar + (1 - lk) • w
  have hcore := lyap_core_ineq θ₁ θ₂ hF hG_mono hG_lip hγ₀ hγμ hlam₁ huStar wStar u₀ u₁ u₂ k
  dsimp only at hcore hz_bound
  have hlk_pos : 0 < lk := hlam₀ (k + 2)
  have hlk_lt : lk < 1 := hlam₁ (k + 2)
  have h1lk_pos : 0 < 1 - lk := sub_pos.mpr hlk_lt
  have hw_uStar : ‖w - uStar‖ ^ 2 ≤
      (1 + θ₁) * ‖u (k + 2) - uStar‖ ^ 2 - (θ₁ - θ₂) * ‖u (k + 1) - uStar‖ ^ 2 -
        θ₂ * ‖u k - uStar‖ ^ 2 +
        (1 + θ₁) * (θ₁ - θ₂) * ‖u (k + 2) - u (k + 1)‖ ^ 2 -
        θ₂ * (θ₁ - θ₂) * ‖u (k + 1) - u k‖ ^ 2 := by
    have hlin : w - uStar =
        (1 + θ₁) • (u (k + 2) - uStar) - (θ₁ - θ₂) • (u (k + 1) - uStar) -
          θ₂ • (u k - uStar) := by
      dsimp only [w]
      module
    rw [hlin, norm_affine_three_sq]
    simp only [sub_sub_sub_cancel_right]
    have hdrop : θ₂ * (1 + θ₁) * ‖u (k + 2) - u k‖ ^ 2 ≤ 0 := by
      have : θ₂ * (1 + θ₁) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hθ₂₀ (by linarith)
      exact mul_nonpos_of_nonpos_of_nonneg this (sq_nonneg _)
    linarith
  have hu3_w : ‖u (k + 3) - w‖ ^ 2 ≥
      (1 - θ₁ - |θ₂|) * ‖u (k + 3) - u (k + 2)‖ ^ 2 +
        (θ₁ ^ 2 - θ₁ - θ₁ * |θ₂|) * ‖u (k + 2) - u (k + 1)‖ ^ 2 +
        (θ₂ ^ 2 - |θ₂| - θ₁ * |θ₂|) * ‖u (k + 1) - u k‖ ^ 2 := by
    have hlin : u (k + 3) - w =
        (u (k + 3) - u (k + 2)) -
          (θ₁ • (u (k + 2) - u (k + 1)) + θ₂ • (u (k + 1) - u k)) := by
      dsimp only [w]; abel
    rw [hlin]
    exact norm_sub_inertial_sq_ge hθ₁₀ hθ₂₀ _ _ _
  obtain ⟨h_u3u2_coeff, h_u2u1_coeff, h_u1u0_coeff⟩ :=
    lyap_coeff_bounds hL hγ₀ hγ_upper hθ₁₀ hθ₁_upper hθ₂_lower hθ₂₀ hlk_pos hlk_lt
      hlk_d32 hlk_d21
  have h_mu_drop :
      0 ≤ (1 - lk) * (2 * γ * μ_F + 2 * γ * μ_G) * ‖u (k + 2) - uStar‖ ^ 2 := by
    have hsum : 0 ≤ 2 * γ * μ_F + 2 * γ * μ_G := by
      have : 0 ≤ 2 * γ * (μ_F + μ_G) := by positivity
      linarith
    exact mul_nonneg (mul_nonneg h1lk_pos.le hsum) (sq_nonneg _)
  have h_lk_n2_drop : 0 ≤ lk * θ₁ * ‖u (k + 2) - uStar‖ ^ 2 := by positivity
  have h_w_scaled := mul_le_mul_of_nonneg_left hw_uStar h1lk_pos.le
  have h_u3w_scaled := mul_le_mul_of_nonneg_left hu3_w (sq_nonneg (1 - lk))
  have hd32 := mul_le_mul_of_nonneg_right h_u3u2_coeff (sq_nonneg ‖u (k + 3) - u (k + 2)‖)
  have hd21 := mul_le_mul_of_nonneg_right h_u2u1_coeff (sq_nonneg ‖u (k + 2) - u (k + 1)‖)
  have hd10 := mul_le_mul_of_nonneg_right h_u1u0_coeff (sq_nonneg ‖u (k + 1) - u k‖)
  set N3 := ‖u (k + 3) - uStar‖ ^ 2
  set N2 := ‖u (k + 2) - uStar‖ ^ 2
  set N1 := ‖u (k + 1) - uStar‖ ^ 2
  set N0 := ‖u k - uStar‖ ^ 2
  set D32 := ‖u (k + 3) - u (k + 2)‖ ^ 2
  set D21 := ‖u (k + 2) - u (k + 1)‖ ^ 2
  set D10 := ‖u (k + 1) - u k‖ ^ 2
  set G32 := 2 * γ * ⟪G (u (k + 3)) - G (u (k + 2)), uStar - u (k + 3)⟫_ℝ
  set G21 := 2 * γ * ⟪G (u (k + 2)) - G (u (k + 1)), uStar - u (k + 2)⟫_ℝ
  set a2q := lyapA2 L γ θ₁ θ₂ / 4
  set a2e := lyapA2 L γ θ₁ θ₂ / 8
  set c₁ := 1 - |θ₂| - θ₁ - γ * (L : ℝ) - a2q
  set c₂ := lyapA1 L γ θ₁ θ₂ - (5 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂
  set μ := 1 + 2 * γ * μ_F + 2 * γ * μ_G
  have h_comb :
      (μ * N3 + G32) + (-θ₁ * N2 - θ₂ * N1) + (c₁ + a2e) * D32 + c₂ * D21 ≤
      ((1 - lk) * (μ * N2 - θ₁ * N1 - θ₂ * N0 + G21 + c₁ * D21 + c₂ * D10) +
        lk * (extra + (-θ₂) * N1) - (1 - lk) * a2e * (D21 + D10)) -
      (1 - lk) * (2 * γ * μ_F + 2 * γ * μ_G) * N2 -
      lk * θ₁ * N2 -
      ((1 - lk) ^ 2 * (1 - θ₁ - |θ₂|) - (1 - lk) * (γ * (L : ℝ)) - (c₁ + a2e)) * D32 -
      (((1 - lk) * c₁ - (1 - lk) * a2e) -
        ((1 - lk) * ((1 + θ₁) * (θ₁ - θ₂) + γ * (L : ℝ)) -
          (1 - lk) ^ 2 * (θ₁ ^ 2 - θ₁ - θ₁ * |θ₂|) + c₂)) * D21 -
      (((1 - lk) * c₂ - (1 - lk) * a2e) -
        ((1 - lk) * (-θ₂ * (θ₁ - θ₂)) -
          (1 - lk) ^ 2 * (θ₂ ^ 2 - |θ₂| - θ₁ * |θ₂|))) * D10 := by
    have hstep1 :
        μ * N3 + G32 ≤
          (1 - lk) * ((1 + θ₁) * N2 - (θ₁ - θ₂) * N1 - θ₂ * N0 +
            (1 + θ₁) * (θ₁ - θ₂) * D21 - θ₂ * (θ₁ - θ₂) * D10) -
          (1 - lk) ^ 2 * ((1 - θ₁ - |θ₂|) * D32 +
            (θ₁ ^ 2 - θ₁ - θ₁ * |θ₂|) * D21 + (θ₂ ^ 2 - |θ₂| - θ₁ * |θ₂|) * D10) +
          lk * extra + (1 - lk) * G21 + (1 - lk) * (γ * (L : ℝ)) * (D21 + D32) := by
      have h_core' : μ * N3 + G32 ≤
          (1 - lk) * ‖w - uStar‖ ^ 2 - (1 - lk) ^ 2 * ‖u (k + 3) - w‖ ^ 2 +
            lk * extra + (1 - lk) * G21 + (1 - lk) * (γ * (L : ℝ)) * (D21 + D32) := by
        linear_combination hcore + hz_bound
      linarith [h_core', h_w_scaled, h_u3w_scaled]
    have halg :
        ((1 - lk) * (μ * N2 - θ₁ * N1 - θ₂ * N0 + G21 + c₁ * D21 + c₂ * D10) +
          lk * (extra + (-θ₂) * N1) - (1 - lk) * a2e * (D21 + D10)) -
        (1 - lk) * (2 * γ * μ_F + 2 * γ * μ_G) * N2 -
        lk * θ₁ * N2 -
        ((1 - lk) ^ 2 * (1 - θ₁ - |θ₂|) - (1 - lk) * (γ * (L : ℝ)) - (c₁ + a2e)) * D32 -
        (((1 - lk) * c₁ - (1 - lk) * a2e) -
          ((1 - lk) * ((1 + θ₁) * (θ₁ - θ₂) + γ * (L : ℝ)) -
            (1 - lk) ^ 2 * (θ₁ ^ 2 - θ₁ - θ₁ * |θ₂|) + c₂)) * D21 -
        (((1 - lk) * c₂ - (1 - lk) * a2e) -
          ((1 - lk) * (-θ₂ * (θ₁ - θ₂)) -
            (1 - lk) ^ 2 * (θ₂ ^ 2 - |θ₂| - θ₁ * |θ₂|))) * D10 -
        ((1 - lk) * ((1 + θ₁) * N2 - (θ₁ - θ₂) * N1 - θ₂ * N0 +
            (1 + θ₁) * (θ₁ - θ₂) * D21 - θ₂ * (θ₁ - θ₂) * D10) -
          (1 - lk) ^ 2 * ((1 - θ₁ - |θ₂|) * D32 +
            (θ₁ ^ 2 - θ₁ - θ₁ * |θ₂|) * D21 + (θ₂ ^ 2 - |θ₂| - θ₁ * |θ₂|) * D10) +
          lk * extra + (1 - lk) * G21 + (1 - lk) * (γ * (L : ℝ)) * (D21 + D32)) -
        ((-θ₁ * N2 - θ₂ * N1) + (c₁ + a2e) * D32 + c₂ * D21) = 0 := by
      dsimp only [μ]; ring
    linarith [hstep1, halg]
  have hd32' :
      0 ≤ ((1 - lk) ^ 2 * (1 - θ₁ - |θ₂|) - (1 - lk) * (γ * (L : ℝ)) - (c₁ + a2e)) * D32 := by
    have heq : ((1 - lk) ^ 2 * (1 - θ₁ - |θ₂|) - (1 - lk) * (γ * (L : ℝ)) - (c₁ + a2e)) * D32 =
        ((1 - lk) ^ 2 * (1 - θ₁ - |θ₂|) - (1 - lk) * (γ * (L : ℝ))) * D32 -
          (c₁ + a2e) * D32 := by ring
    rw [heq]
    exact sub_nonneg.mpr hd32
  have hd21' :
      0 ≤ (((1 - lk) * c₁ - (1 - lk) * a2e) -
        ((1 - lk) * ((1 + θ₁) * (θ₁ - θ₂) + γ * (L : ℝ)) -
          (1 - lk) ^ 2 * (θ₁ ^ 2 - θ₁ - θ₁ * |θ₂|) + c₂)) * D21 := by
    have heq : (((1 - lk) * c₁ - (1 - lk) * a2e) -
        ((1 - lk) * ((1 + θ₁) * (θ₁ - θ₂) + γ * (L : ℝ)) -
          (1 - lk) ^ 2 * (θ₁ ^ 2 - θ₁ - θ₁ * |θ₂|) + c₂)) * D21 =
        ((1 - lk) * c₁ - (1 - lk) * a2e) * D21 -
        ((1 - lk) * ((1 + θ₁) * (θ₁ - θ₂) + γ * (L : ℝ)) -
          (1 - lk) ^ 2 * (θ₁ ^ 2 - θ₁ - θ₁ * |θ₂|) + c₂) * D21 := by ring
    rw [heq]
    exact sub_nonneg.mpr hd21
  have hd10' :
      0 ≤ (((1 - lk) * c₂ - (1 - lk) * a2e) -
        ((1 - lk) * (-θ₂ * (θ₁ - θ₂)) -
          (1 - lk) ^ 2 * (θ₂ ^ 2 - |θ₂| - θ₁ * |θ₂|))) * D10 := by
    have heq : (((1 - lk) * c₂ - (1 - lk) * a2e) -
        ((1 - lk) * (-θ₂ * (θ₁ - θ₂)) -
          (1 - lk) ^ 2 * (θ₂ ^ 2 - |θ₂| - θ₁ * |θ₂|))) * D10 =
        ((1 - lk) * c₂ - (1 - lk) * a2e) * D10 -
        ((1 - lk) * (-θ₂ * (θ₁ - θ₂)) -
          (1 - lk) ^ 2 * (θ₂ ^ 2 - |θ₂| - θ₁ * |θ₂|)) * D10 := by ring
    rw [heq]
    exact sub_nonneg.mpr hd10
  have hlhs_eq :
      lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar u (k + 1) + a2e * D32 =
        (μ * N3 + G32) + (-θ₁ * N2 - θ₂ * N1) + (c₁ + a2e) * D32 + c₂ * D21 := by
    dsimp only [lyapEnergy, N3, N2, N1, D32, D21, G32, c₁, c₂, a2q, a2e, μ]; ring
  have hrhs_eq :
      (1 - lk) * lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar u k +
        lk * (extra + (-θ₂) * N1) - (1 - lk) * a2e * (D21 + D10) =
      (1 - lk) * (μ * N2 - θ₁ * N1 - θ₂ * N0 + G21 + c₁ * D21 + c₂ * D10) +
        lk * (extra + (-θ₂) * N1) - (1 - lk) * a2e * (D21 + D10) := rfl
  rw [hlhs_eq, hrhs_eq]
  linarith [h_comb, h_mu_drop, h_lk_n2_drop, hd32', hd21', hd10']

/-- Eventual one-step Lyapunov descent inequality for boundedness (Lemma 3.4). -/
theorem lyap_step_ineq_bounded {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {F : H → Set H} {G : H → H} {μ_F μ_G γ θ₁ θ₂ : ℝ} {L : ℝ≥0}
    (hF : IsMaximalGenMonotone μ_F F)
    (hG_mono : IsGenMonotone μ_G (ofFun G))
    (hG_lip : LipschitzWith L G) (hL : 0 < L)
    (hμ_sum : 0 ≤ μ_F + μ_G)
    (hγ₀ : 0 < γ) (hγ_upper : γ < 1 / (2 * (L : ℝ)))
    (hθ₁₀ : 0 ≤ θ₁) (hθ₁_upper : θ₁ < (1 - 2 * γ * (L : ℝ)) / 3)
    (hθ₂_lower : (3 * θ₁ - 1 + 2 * γ * (L : ℝ)) / (3 + 4 * θ₁) < θ₂)
    (hθ₂₀ : θ₂ ≤ 0) (hγμ : 0 < 1 + γ * μ_F)
    {lam : ℕ → ℝ} (hlam₀ : ∀ k, 0 < lam k) (hlam₁ : ∀ k, lam k < 1)
    {uStar : H} (huStar : uStar ∈ zeroSet (opAdd F (ofFun G)))
    (wStar u₀ u₁ u₂ : H) (k : ℕ)
    (hlk_d32 : lam (k + 2) * (2 * (1 - θ₁ - |θ₂|) - γ * (L : ℝ)) ≤ lyapA2 L γ θ₁ θ₂ / 8)
    (hlk_d21 : lam (k + 2) * (lyapA1 L γ θ₁ θ₂ - (3 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂) ≤
      lyapA2 L γ θ₁ θ₂ / 4) :
    let u := frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂
    lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar u (k + 1) +
        (lyapA2 L γ θ₁ θ₂ / 8) * ‖u (k + 3) - u (k + 2)‖ ^ 2 ≤
      (1 - lam (k + 2)) * lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar u k +
        lam (k + 2) * (‖wStar - uStar‖ ^ 2 + (-θ₂) * ‖u (k + 1) - uStar‖ ^ 2) -
        (1 - lam (k + 2)) * (lyapA2 L γ θ₁ θ₂ / 8) *
          (‖u (k + 2) - u (k + 1)‖ ^ 2 + ‖u (k + 1) - u k‖ ^ 2) := by
  refine lyap_combine_ineq hF hG_mono hG_lip hL hμ_sum hγ₀ hγ_upper hθ₁₀ hθ₁_upper hθ₂_lower
    hθ₂₀ hγμ hlam₀ hlam₁ huStar wStar u₀ u₁ u₂ k hlk_d32 hlk_d21 ?_
  intro u w lk z
  have hlk_pos : 0 < lk := hlam₀ (k + 2)
  have h1lk_pos : 0 < 1 - lk := sub_pos.mpr (hlam₁ (k + 2))
  have hzuStar : z - uStar = lk • (wStar - uStar) + (1 - lk) • (w - uStar) := by
    dsimp only [z]; module
  have hzu3 : u (k + 3) - z = lk • (u (k + 3) - wStar) + (1 - lk) • (u (k + 3) - w) := by
    dsimp only [z]; module
  have h1 : ‖z - uStar‖ ^ 2 = lk * ‖wStar - uStar‖ ^ 2 + (1 - lk) * ‖w - uStar‖ ^ 2 -
      lk * (1 - lk) * ‖(wStar - uStar) - (w - uStar)‖ ^ 2 := by
    rw [hzuStar, norm_convex_comb_sq]
  have h2 : ‖u (k + 3) - z‖ ^ 2 =
      lk * ‖u (k + 3) - wStar‖ ^ 2 + (1 - lk) * ‖u (k + 3) - w‖ ^ 2 -
        lk * (1 - lk) * ‖(u (k + 3) - wStar) - (u (k + 3) - w)‖ ^ 2 := by
    rw [hzu3, norm_convex_comb_sq]
  have hdiff1 : (wStar - uStar) - (w - uStar) = wStar - w := by abel
  have hdiff2 : (u (k + 3) - wStar) - (u (k + 3) - w) = -(wStar - w) := by abel
  rw [hdiff1] at h1
  rw [hdiff2, norm_neg] at h2
  have hnn : 0 ≤ lk * ‖u (k + 3) - wStar‖ ^ 2 := mul_nonneg hlk_pos.le (sq_nonneg _)
  have hsq_le : (1 - lk) ^ 2 * ‖u (k + 3) - w‖ ^ 2 ≤ (1 - lk) * ‖u (k + 3) - w‖ ^ 2 := by
    have : (1 - lk) ^ 2 ≤ 1 - lk := by nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  linarith

/-- Eventual one-step Lyapunov descent inequality for strong convergence (Theorem 3.1). -/
theorem lyap_step_ineq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]
    {F : H → Set H} {G : H → H} {μ_F μ_G γ θ₁ θ₂ : ℝ} {L : ℝ≥0}
    (hF : IsMaximalGenMonotone μ_F F)
    (hG_mono : IsGenMonotone μ_G (ofFun G))
    (hG_lip : LipschitzWith L G) (hL : 0 < L)
    (hμ_sum : 0 ≤ μ_F + μ_G)
    (hγ₀ : 0 < γ) (hγ_upper : γ < 1 / (2 * (L : ℝ)))
    (hθ₁₀ : 0 ≤ θ₁) (hθ₁_upper : θ₁ < (1 - 2 * γ * (L : ℝ)) / 3)
    (hθ₂_lower : (3 * θ₁ - 1 + 2 * γ * (L : ℝ)) / (3 + 4 * θ₁) < θ₂)
    (hθ₂₀ : θ₂ ≤ 0) (hγμ : 0 < 1 + γ * μ_F)
    {lam : ℕ → ℝ} (hlam₀ : ∀ k, 0 < lam k) (hlam₁ : ∀ k, lam k < 1)
    {uStar : H} (huStar : uStar ∈ zeroSet (opAdd F (ofFun G)))
    (wStar u₀ u₁ u₂ : H) (k : ℕ)
    (hlk_d32 : lam (k + 2) * (2 * (1 - θ₁ - |θ₂|) - γ * (L : ℝ)) ≤ lyapA2 L γ θ₁ θ₂ / 8)
    (hlk_d21 : lam (k + 2) * (lyapA1 L γ θ₁ θ₂ - (3 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂) ≤
      lyapA2 L γ θ₁ θ₂ / 4) :
    let u := frabIter F G γ θ₁ θ₂ lam wStar u₀ u₁ u₂
    let w := u (k + 2) + θ₁ • (u (k + 2) - u (k + 1)) + θ₂ • (u (k + 1) - u k)
    let aTerm := lam (k + 2) * ‖wStar - uStar‖ ^ 2 +
      2 * (1 - lam (k + 2)) * ⟪wStar - uStar, w - uStar⟫_ℝ +
      2 * (1 - lam (k + 2)) * ‖u (k + 3) - wStar‖ * ‖u (k + 3) - w‖
    lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar u (k + 1) +
        (lyapA2 L γ θ₁ θ₂ / 8) * ‖u (k + 3) - u (k + 2)‖ ^ 2 ≤
      (1 - lam (k + 2)) * lyapEnergy G μ_F μ_G γ θ₁ θ₂ L uStar u k +
        lam (k + 2) * (aTerm + (-θ₂) * ‖u (k + 1) - uStar‖ ^ 2) -
        (1 - lam (k + 2)) * (lyapA2 L γ θ₁ θ₂ / 8) *
          (‖u (k + 2) - u (k + 1)‖ ^ 2 + ‖u (k + 1) - u k‖ ^ 2) := by
  refine lyap_combine_ineq hF hG_mono hG_lip hL hμ_sum hγ₀ hγ_upper hθ₁₀ hθ₁_upper hθ₂_lower
    hθ₂₀ hγμ hlam₀ hlam₁ huStar wStar u₀ u₁ u₂ k hlk_d32 hlk_d21 ?_
  intro u' w' lk z
  have hlk_pos : 0 < lk := hlam₀ (k + 2)
  have h1lk_pos : 0 < 1 - lk := sub_pos.mpr (hlam₁ (k + 2))
  have hzuStar : z - uStar = lk • (wStar - uStar) + (1 - lk) • (w' - uStar) := by
    dsimp only [z]; module
  have hzu3 : u' (k + 3) - z = lk • (u' (k + 3) - wStar) + (1 - lk) • (u' (k + 3) - w') := by
    dsimp only [z]; module
  have hnorm1 : ‖z - uStar‖ ^ 2 =
      lk ^ 2 * ‖wStar - uStar‖ ^ 2 + (1 - lk) ^ 2 * ‖w' - uStar‖ ^ 2 +
        2 * lk * (1 - lk) * ⟪wStar - uStar, w' - uStar⟫_ℝ := by
    rw [hzuStar, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg hlk_pos.le, Real.norm_of_nonneg h1lk_pos.le,
      inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    ring
  have hnorm2 : ‖u' (k + 3) - z‖ ^ 2 ≥
      lk ^ 2 * ‖u' (k + 3) - wStar‖ ^ 2 + (1 - lk) ^ 2 * ‖u' (k + 3) - w'‖ ^ 2 -
        2 * lk * (1 - lk) * ‖u' (k + 3) - wStar‖ * ‖u' (k + 3) - w'‖ := by
    rw [hzu3, norm_add_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg hlk_pos.le, Real.norm_of_nonneg h1lk_pos.le,
      inner_smul_left, inner_smul_right]
    simp only [RCLike.conj_to_real]
    have hneg : -⟪u' (k + 3) - wStar, u' (k + 3) - w'⟫_ℝ ≤
        ‖u' (k + 3) - wStar‖ * ‖u' (k + 3) - w'‖ := by
      rw [← inner_neg_left]
      exact (real_inner_le_norm (-(u' (k + 3) - wStar)) (u' (k + 3) - w')).trans_eq
        (by rw [norm_neg])
    nlinarith [mul_nonneg hlk_pos.le h1lk_pos.le]
  have hsq2 : (1 - lk) ^ 2 * ‖w' - uStar‖ ^ 2 ≤ (1 - lk) * ‖w' - uStar‖ ^ 2 := by
    have : (1 - lk) ^ 2 ≤ 1 - lk := by nlinarith
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  have hsq3 : 0 ≤ lk ^ 2 * ‖u' (k + 3) - wStar‖ ^ 2 := by positivity
  have halg : (1 - lk) * ‖w' - uStar‖ ^ 2 - (1 - lk) ^ 2 * ‖u' (k + 3) - w'‖ ^ 2 +
      lk * (lk * ‖wStar - uStar‖ ^ 2 +
        2 * (1 - lk) * ⟪wStar - uStar, w' - uStar⟫_ℝ +
        2 * (1 - lk) * ‖u' (k + 3) - wStar‖ * ‖u' (k + 3) - w'‖) -
      ((lk ^ 2 * ‖wStar - uStar‖ ^ 2 + (1 - lk) ^ 2 * ‖w' - uStar‖ ^ 2 +
        2 * lk * (1 - lk) * ⟪wStar - uStar, w' - uStar⟫_ℝ) -
       (lk ^ 2 * ‖u' (k + 3) - wStar‖ ^ 2 + (1 - lk) ^ 2 * ‖u' (k + 3) - w'‖ ^ 2 -
        2 * lk * (1 - lk) * ‖u' (k + 3) - wStar‖ * ‖u' (k + 3) - w'‖)) =
      ((1 - lk) * ‖w' - uStar‖ ^ 2 - (1 - lk) ^ 2 * ‖w' - uStar‖ ^ 2) +
        lk ^ 2 * ‖u' (k + 3) - wStar‖ ^ 2 := by ring
  dsimp only [u', w', lk] at halg ⊢
  linarith [hnorm1, hnorm2, hsq2, hsq3, halg]

/-- Existence of a threshold index $k_0$ beyond which $\lambda_{k+2}$ satisfies the smallness
conditions required for one-step Lyapunov descent. -/
theorem exists_lyap_threshold {L : ℝ≥0} {γ θ₁ θ₂ : ℝ}
    (hL : 0 < L) (hγ₀ : 0 < γ) (hγ_upper : γ < 1 / (2 * (L : ℝ)))
    (hθ₁₀ : 0 ≤ θ₁) (hθ₁_upper : θ₁ < (1 - 2 * γ * (L : ℝ)) / 3)
    (hθ₂_lower : (3 * θ₁ - 1 + 2 * γ * (L : ℝ)) / (3 + 4 * θ₁) < θ₂)
    (hθ₂₀ : θ₂ ≤ 0) {lam : ℕ → ℝ} (hlam₀ : ∀ k, 0 < lam k)
    (hlam_zero : Tendsto lam atTop (𝓝 0)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀,
      lam (k + 2) * (2 * (1 - θ₁ - |θ₂|) - γ * (L : ℝ)) ≤ lyapA2 L γ θ₁ θ₂ / 8 ∧
      lam (k + 2) * (lyapA1 L γ θ₁ θ₂ - (3 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂) ≤
        lyapA2 L γ θ₁ θ₂ / 4 := by
  obtain ⟨ha2, _, _, _, _⟩ :=
    lyap_param_pos hL hγ₀ hγ_upper hθ₁₀ hθ₁_upper hθ₂_lower hθ₂₀
  let A : ℝ := max 1 (max (2 * (1 - θ₁ - |θ₂|) - γ * (L : ℝ))
    (lyapA1 L γ θ₁ θ₂ - (3 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂))
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA1 : 2 * (1 - θ₁ - |θ₂|) - γ * (L : ℝ) ≤ A :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hA2 : lyapA1 L γ θ₁ θ₂ - (3 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂ ≤ A :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hlam_zero).2 ((lyapA2 L γ θ₁ θ₂ / 8) / A) (by positivity))
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hlk_pos : 0 ≤ lam (k + 2) := (hlam₀ (k + 2)).le
  have hlk_bd : lam (k + 2) ≤ (lyapA2 L γ θ₁ θ₂ / 8) / A := (hk₀ (k + 2) (by omega)).le
  refine ⟨?_, ?_⟩
  · calc lam (k + 2) * (2 * (1 - θ₁ - |θ₂|) - γ * (L : ℝ))
        ≤ lam (k + 2) * A := mul_le_mul_of_nonneg_left hA1 hlk_pos
      _ ≤ ((lyapA2 L γ θ₁ θ₂ / 8) / A) * A := mul_le_mul_of_nonneg_right hlk_bd hA_pos.le
      _ = lyapA2 L γ θ₁ θ₂ / 8 := div_mul_cancel₀ _ hA_pos.ne'
  · calc lam (k + 2) * (lyapA1 L γ θ₁ θ₂ - (3 / 8 : ℝ) * lyapA2 L γ θ₁ θ₂)
        ≤ lam (k + 2) * A := mul_le_mul_of_nonneg_left hA2 hlk_pos
      _ ≤ ((lyapA2 L γ θ₁ θ₂ / 8) / A) * A := mul_le_mul_of_nonneg_right hlk_bd hA_pos.le
      _ = lyapA2 L γ θ₁ θ₂ / 8 := div_mul_cancel₀ _ hA_pos.ne'
      _ ≤ lyapA2 L γ θ₁ θ₂ / 4 := by linarith

end LyapunovAnalysis

end Papers.arxiv_2503_08432
