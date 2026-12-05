module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zepeng Wang, Juan Peypouquet, "Convergence
   Rate Analysis for Monotone Accelerated Proximal Gradient Method", arXiv:2507.00939 (v3),
   https://arxiv.org/abs/2507.00939. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2507_00939.Algorithm

/-!
# Lyapunov Energy Sequence and Descent Estimates for M-APM

Energy sequence `E_k` and one-step Lyapunov difference bounds along trajectories of the Monotone
Accelerated Proximal-gradient Method (`M-APM`) and related inertial proximal-gradient methods in
Wang and Peypouquet (`arXiv:2507.00939v3`).

## Main declarations

* `Papers.arxiv_2507_00939.mapmXi`, `Papers.arxiv_2507_00939.mapmXi_def`,
  `Papers.arxiv_2507_00939.mapmXi_zero`:
  auxiliary inertial vector sequence `ξ_k = (t_k - 1) • (x_k - y_k) + x_k` with `ξ_0 = x_0`.
* `Papers.arxiv_2507_00939.mapmEnergy`, `Papers.arxiv_2507_00939.mapmEnergy_def`,
  `Papers.arxiv_2507_00939.mapmEnergy_zero`,
  `Papers.arxiv_2507_00939.mapmEnergy_nonneg_of_domain`: Lyapunov energy sequence
  `E_k = ‖ξ_k - xStar‖ ^ 2 / 2 + γ * s * t_k * (t_k - 1) * (F(y_k) - F(xStar))`, its initial
  value `E_0 = ‖x_0 - xStar‖ ^ 2 / 2`, and nonnegativity at a global minimizer.
* `Papers.arxiv_2507_00939.half_norm_sq_mapmXi_succ_sub_of_inertial`,
  `Papers.arxiv_2507_00939.energy_succ_sub_le_of_inertial`: shared inertial proximal-gradient
  squared-norm identity and one-step Lyapunov difference bound for reuse by both `M-APM` and
  `G-APM`.
* `Papers.arxiv_2507_00939.IsMAPMSeq.mapmXi_succ_sub`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.mapmXi_succ_sub_eq_smul_sub`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.half_norm_sq_mapmXi_succ_sub`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.mapmEnergy_nonneg`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.compositeObj_y_succ_sub_y_le`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.compositeObj_y_succ_sub_le`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.energy_succ_sub_le`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.energy_succ_sub_le_of_isMinOn`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.antitone_energy`,
  `Papers.arxiv_2507_00939.IsMAPMSeq.antitone_energy_of_isMinOn`:
  `M-APM` instantiations of the energy identities, one-step descent estimate, and monotonicity for
  `s ∈ (0, 1 / L]` and `γ ∈ (0, 2 - s * L]`.

## Source correspondence

* `main.tex` (`arXiv:2507.00939v3`):
  * Section 2.2 (`\label{E: E_k}`, Proposition 1 `\label{Prop: E_k_diff_bound}`, Remark 3
    `\label{Rem: E_k_decreasing}`):
    `Papers.arxiv_2507_00939.mapmXi`, `Papers.arxiv_2507_00939.mapmEnergy`,
    `Papers.arxiv_2507_00939.mapmEnergy_zero`,
    `Papers.arxiv_2507_00939.half_norm_sq_mapmXi_succ_sub_of_inertial`,
    `Papers.arxiv_2507_00939.energy_succ_sub_le_of_inertial`,
    `Papers.arxiv_2507_00939.IsMAPMSeq.mapmXi_succ_sub`,
    `Papers.arxiv_2507_00939.IsMAPMSeq.half_norm_sq_mapmXi_succ_sub`,
    `Papers.arxiv_2507_00939.IsMAPMSeq.compositeObj_y_succ_sub_y_le`,
    `Papers.arxiv_2507_00939.IsMAPMSeq.compositeObj_y_succ_sub_le`,
    `Papers.arxiv_2507_00939.IsMAPMSeq.energy_succ_sub_le`,
    `Papers.arxiv_2507_00939.IsMAPMSeq.energy_succ_sub_le_of_isMinOn`,
    `Papers.arxiv_2507_00939.IsMAPMSeq.antitone_energy`,
    `Papers.arxiv_2507_00939.IsMAPMSeq.antitone_energy_of_isMinOn`.
  * Section 3:
    `Papers.arxiv_2507_00939.IsMAPMSeq.mapmXi_succ_sub_eq_smul_sub`.

## References

* Z. Wang and J. Peypouquet, *Convergence Rate Analysis for Monotone Accelerated Proximal Gradient
  Method*, `arXiv:2507.00939v3`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_00939

open Set TauCeti
open scoped RealInnerProductSpace

/-! ### Auxiliary inertial sequence `ξ_k` and Lyapunov energy `E_k` -/

section EnergyDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Auxiliary inertial vector sequence `ξ_k = (t_k - 1) • (x_k - y_k) + x_k` appearing in the
Lyapunov energy of `M-APM` and `G-APM`. -/
def mapmXi (x y : ℕ → H) (k : ℕ) : H :=
  (nesterovWeight k - 1) • (x k - y k) + x k

/-- Defining formula for `Papers.arxiv_2507_00939.mapmXi`. -/
theorem mapmXi_def (x y : ℕ → H) (k : ℕ) :
    mapmXi x y k = (nesterovWeight k - 1) • (x k - y k) + x k := by
  rfl

/-- At `k = 0`, `t_0 = 1`, so `mapmXi x y 0 = x 0`. -/
@[simp, grind =]
theorem mapmXi_zero (x y : ℕ → H) : mapmXi x y 0 = x 0 := by
  rw [mapmXi_def, nesterovWeight_zero, sub_self, zero_smul, zero_add]

/-- Lyapunov energy sequence
`E_k(xStar) = (1 / 2) * ‖ξ_k - xStar‖ ^ 2 + γ * s * t_k * (t_k - 1) * (F(y_k) - F(xStar))`. -/
def mapmEnergy (f : H → ℝ) (g : H → EReal) (s γ : ℝ) (x y : ℕ → H) (xStar : H) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ‖mapmXi x y k - xStar‖ ^ 2 +
    γ * s * nesterovWeight k * (nesterovWeight k - 1) *
      (compositeObj f g (y k) - compositeObj f g xStar)

/-- Defining formula for `Papers.arxiv_2507_00939.mapmEnergy`. -/
theorem mapmEnergy_def (f : H → ℝ) (g : H → EReal) (s γ : ℝ) (x y : ℕ → H) (xStar : H)
    (k : ℕ) :
    mapmEnergy f g s γ x y xStar k =
      (1 / 2 : ℝ) * ‖mapmXi x y k - xStar‖ ^ 2 +
        γ * s * nesterovWeight k * (nesterovWeight k - 1) *
          (compositeObj f g (y k) - compositeObj f g xStar) := by
  rfl

/-- At `k = 0`, `t_0 = 1` and `ξ_0 = x_0`, so
`mapmEnergy f g s γ x y xStar 0 = (1 / 2) * ‖x_0 - xStar‖ ^ 2`. -/
@[simp, grind =]
theorem mapmEnergy_zero (f : H → ℝ) (g : H → EReal) (s γ : ℝ) (x y : ℕ → H) (xStar : H) :
    mapmEnergy f g s γ x y xStar 0 = (1 / 2 : ℝ) * ‖x 0 - xStar‖ ^ 2 := by
  rw [mapmEnergy_def, mapmXi_zero, nesterovWeight_zero, sub_self, mul_zero, zero_mul, add_zero]

/-- Nonnegativity `0 ≤ E_k` when `0 ≤ s`, `0 ≤ γ`, every `y (k + 1)` lies in `dom(g)`, `g` is
proper, and `xStar` globally minimizes `erealCompositeObj f g` (including `k = 0` even when
`g (y 0) = ⊤`). -/
theorem mapmEnergy_nonneg_of_domain {f : H → ℝ} {g : H → EReal} {s γ : ℝ} {x y : ℕ → H}
    (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hy : ∀ k : ℕ, g (y (k + 1)) ≠ ⊤) (hg : IsProper g)
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f g) univ xStar) (k : ℕ) :
    0 ≤ mapmEnergy f g s γ x y xStar k := by
  cases k with
  | zero =>
    rw [mapmEnergy_zero]
    positivity
  | succ m =>
    have hsub : 0 ≤ compositeObj f g (y (m + 1)) - compositeObj f g xStar :=
      sub_nonneg.2 (compositeObj_le_of_isMinOn_erealCompositeObj hg hmin (hy m))
    have htm : 0 ≤ nesterovWeight (m + 1) - 1 := sub_nonneg.2 (one_le_nesterovWeight (m + 1))
    have hwt : 0 ≤ nesterovWeight (m + 1) := (nesterovWeight_pos (m + 1)).le
    rw [mapmEnergy_def]
    positivity

end EnergyDefs

/-! ### Shared inertial proximal-gradient descent identities and bounds -/

section SharedInertial

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared-norm difference identity for `ξ_k` from the inertial increment relation
`ξ_{k+1} - ξ_k = -(γ * s * t_k) • G_s(x_k)` when `0 < s`:
`(1 / 2) * ‖ξ_{k+1} - xStar‖ ^ 2 - (1 / 2) * ‖ξ_k - xStar‖ ^ 2 =`
`-γ * t_k * (t_k - 1) * ⟪s • G_s(x_k), x_k - y_k⟫ -`
`γ * t_k * ⟪s • G_s(x_k), x_k - xStar⟫ + (γ ^ 2 * t_k ^ 2 / 2) * ‖s • G_s(x_k)‖ ^ 2`. -/
theorem half_norm_sq_mapmXi_succ_sub_of_inertial {grad_f : H → H} {g : H → EReal}
    {s γ : ℝ} {x y : ℕ → H} (hs : 0 < s) (xStar : H) {k : ℕ}
    (hinert : mapmXi x y (k + 1) - mapmXi x y k =
      -(γ * s * nesterovWeight k) • gradMapping grad_f g (Real.toNNReal s) (x k)) :
    (1 / 2 : ℝ) * ‖mapmXi x y (k + 1) - xStar‖ ^ 2 -
        (1 / 2 : ℝ) * ‖mapmXi x y k - xStar‖ ^ 2 =
      -(γ * nesterovWeight k * (nesterovWeight k - 1)) *
          ⟪s • gradMapping grad_f g (Real.toNNReal s) (x k), x k - y k⟫ -
        (γ * nesterovWeight k) *
          ⟪s • gradMapping grad_f g (Real.toNNReal s) (x k), x k - xStar⟫ +
        (γ ^ 2 * nesterovWeight k ^ 2 / 2) *
          ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 := by
  set tk : ℝ := nesterovWeight k
  set Gk : H := gradMapping grad_f g (Real.toNNReal s) (x k)
  set sg : H := s • Gk
  have hdiff : mapmXi x y (k + 1) - mapmXi x y k = -(γ * tk) • sg := by
    rw [hinert]
    dsimp only [tk, sg]
    module
  have hnorm_sg : ‖sg‖ ^ 2 = s ^ 2 * ‖Gk‖ ^ 2 := by
    rw [show sg = s • Gk from rfl, norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
  have hnorm_diff :
      ‖mapmXi x y (k + 1) - mapmXi x y k‖ ^ 2 = γ ^ 2 * tk ^ 2 * ‖sg‖ ^ 2 := by
    rw [hinert, norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs, hnorm_sg]
    dsimp only [tk, Gk]
    ring
  have hxi_sub : mapmXi x y k - xStar = (tk - 1) • (x k - y k) + (x k - xStar) := by
    rw [mapmXi_def]
    dsimp only [tk]
    abel
  have hinner : ⟪mapmXi x y k - xStar, mapmXi x y (k + 1) - mapmXi x y k⟫ =
      -(γ * tk * (tk - 1)) * ⟪sg, x k - y k⟫ - (γ * tk) * ⟪sg, x k - xStar⟫ := by
    rw [hdiff, hxi_sub, real_inner_smul_right, inner_add_left, real_inner_smul_left,
      real_inner_comm (x k - y k) sg, real_inner_comm (x k - xStar) sg]
    ring
  have hid : (1 / 2 : ℝ) * ‖mapmXi x y (k + 1) - xStar‖ ^ 2 -
      (1 / 2 : ℝ) * ‖mapmXi x y k - xStar‖ ^ 2 =
      ⟪mapmXi x y k - xStar, mapmXi x y (k + 1) - mapmXi x y k⟫ +
        (1 / 2 : ℝ) * ‖mapmXi x y (k + 1) - mapmXi x y k‖ ^ 2 := by
    have hsplit : mapmXi x y (k + 1) - xStar =
        (mapmXi x y k - xStar) + (mapmXi x y (k + 1) - mapmXi x y k) := by abel
    rw [hsplit, norm_add_sq_real]
    ring
  rw [hid, hinner, hnorm_diff]
  dsimp only [tk, sg]
  ring

end InnerProduct

section Complete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Shared one-step Lyapunov energy difference bound for any inertial proximal-gradient sequence
satisfying `F(y_{j+1}) ≤ F(prox_{sg}(x_j - s • ∇f(x_j)))`, `y_{j+1} ∈ dom(g)`, and the inertial
increment `ξ_{k+1} - ξ_k = -(γ * s * t_k) • G_s(x_k)` with `0 < s`, `0 ≤ γ`, and
`g xStar ≠ ⊤`. -/
theorem energy_succ_sub_le_of_inertial {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ s γ : ℝ} {x y : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hs : 0 < s)
    (hγ : 0 ≤ γ) (hy_top : ∀ j : ℕ, g (y (j + 1)) ≠ ⊤)
    (hy_le : ∀ j : ℕ,
      compositeObj f g (y (j + 1)) ≤
        compositeObj f g (proxGradStep grad_f g (Real.toNNReal s) (x j)))
    {xStar : H} (hxStar : g xStar ≠ ⊤) {k : ℕ}
    (hinert : mapmXi x y (k + 1) - mapmXi x y k =
      -(γ * s * nesterovWeight k) • gradMapping grad_f g (Real.toNNReal s) (x k)) :
    mapmEnergy f g s γ x y xStar (k + 1) - mapmEnergy f g s γ x y xStar k ≤
      -(γ * nesterovWeight k ^ 2 * (2 - γ - s * L) / 2) *
          ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 -
        (μ * γ * s * nesterovWeight k * (nesterovWeight k - 1) / 2) * ‖x k - y k‖ ^ 2 -
        (μ * γ * s * nesterovWeight k / 2) * ‖x k - xStar‖ ^ 2 := by
  have hdesc_y :
      γ * s * nesterovWeight k * (nesterovWeight k - 1) *
          (compositeObj f g (y (k + 1)) - compositeObj f g (y k)) ≤
        γ * s * nesterovWeight k * (nesterovWeight k - 1) *
          (⟪gradMapping grad_f g (Real.toNNReal s) (x k), x k - y k⟫ -
            s * (2 - s * L) / 2 * ‖gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 -
            μ / 2 * ‖x k - y k‖ ^ 2) := by
    cases k with
    | zero =>
      simp only [nesterovWeight_zero, sub_self, mul_zero, zero_mul, le_refl]
    | succ m =>
      have hy_step : compositeObj f g (y (m + 2)) - compositeObj f g (y (m + 1)) ≤
          ⟪gradMapping grad_f g (Real.toNNReal s) (x (m + 1)), x (m + 1) - y (m + 1)⟫ -
            s * (2 - s * L) / 2 *
              ‖gradMapping grad_f g (Real.toNNReal s) (x (m + 1))‖ ^ 2 -
            μ / 2 * ‖x (m + 1) - y (m + 1)‖ ^ 2 := by
        have h1 : compositeObj f g (y (m + 2)) ≤
            compositeObj f g (proxGradStep grad_f g (Real.toNNReal s) (x (m + 1))) :=
          hy_le (m + 1)
        have h2 := compositeObj_proxGradStep_le_of_isCompositeObjective hF hs (x (m + 1))
          (hy_top m)
        linarith
      have htk_pos : 0 < nesterovWeight (m + 1) := nesterovWeight_pos (m + 1)
      have htk_sub : 0 ≤ nesterovWeight (m + 1) - 1 :=
        sub_nonneg.2 (one_le_nesterovWeight (m + 1))
      exact mul_le_mul_of_nonneg_left hy_step (by positivity)
  set tk : ℝ := nesterovWeight k
  set tk1 : ℝ := nesterovWeight (k + 1)
  set Gk : H := gradMapping grad_f g (Real.toNNReal s) (x k)
  change γ * s * tk * (tk - 1) * (compositeObj f g (y (k + 1)) - compositeObj f g (y k)) ≤
      γ * s * tk * (tk - 1) *
        (⟪Gk, x k - y k⟫ - s * (2 - s * L) / 2 * ‖Gk‖ ^ 2 - μ / 2 * ‖x k - y k‖ ^ 2) at hdesc_y
  have htk_pos : 0 < tk := nesterovWeight_pos k
  have hsq_sub : tk1 * (tk1 - 1) = tk ^ 2 := by
    calc tk1 * (tk1 - 1) = tk1 ^ 2 - tk1 := by ring
      _ = tk ^ 2 := nesterovWeight_sq_sub k
  have hxi := half_norm_sq_mapmXi_succ_sub_of_inertial hs xStar hinert
  rw [real_inner_smul_left, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hs.le,
    mul_pow] at hxi
  have hdesc_x :
      γ * s * tk * (compositeObj f g (y (k + 1)) - compositeObj f g xStar) ≤
        γ * s * tk *
          (⟪Gk, x k - xStar⟫ - s * (2 - s * L) / 2 * ‖Gk‖ ^ 2 - μ / 2 * ‖x k - xStar‖ ^ 2) := by
    have hx_step : compositeObj f g (y (k + 1)) - compositeObj f g xStar ≤
        ⟪Gk, x k - xStar⟫ - s * (2 - s * L) / 2 * ‖Gk‖ ^ 2 - μ / 2 * ‖x k - xStar‖ ^ 2 := by
      have h1 := hy_le k
      have h2 := compositeObj_proxGradStep_le_of_isCompositeObjective hF hs (x k) hxStar
      linarith
    exact mul_le_mul_of_nonneg_left hx_step (by positivity)
  have hsplit :
      γ * s * tk1 * (tk1 - 1) * (compositeObj f g (y (k + 1)) - compositeObj f g xStar) -
          γ * s * tk * (tk - 1) * (compositeObj f g (y k) - compositeObj f g xStar) =
        γ * s * tk * (tk - 1) * (compositeObj f g (y (k + 1)) - compositeObj f g (y k)) +
          γ * s * tk * (compositeObj f g (y (k + 1)) - compositeObj f g xStar) := by
    rw [mul_assoc (γ * s) tk1 (tk1 - 1), hsq_sub]
    ring
  have hnorm_sg : ‖s • Gk‖ ^ 2 = s ^ 2 * ‖Gk‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
  have hsum := add_le_add (add_le_add hxi.le hdesc_y) hdesc_x
  have halg :
      -(γ * tk * (tk - 1)) * (s * ⟪Gk, x k - y k⟫) -
          (γ * tk) * (s * ⟪Gk, x k - xStar⟫) +
          (γ ^ 2 * tk ^ 2 / 2) * (s ^ 2 * ‖Gk‖ ^ 2) +
          γ * s * tk * (tk - 1) *
            (⟪Gk, x k - y k⟫ - s * (2 - s * L) / 2 * ‖Gk‖ ^ 2 - μ / 2 * ‖x k - y k‖ ^ 2) +
          γ * s * tk *
            (⟪Gk, x k - xStar⟫ - s * (2 - s * L) / 2 * ‖Gk‖ ^ 2 -
              μ / 2 * ‖x k - xStar‖ ^ 2) =
        -(γ * tk ^ 2 * (2 - γ - s * L) / 2) * (s ^ 2 * ‖Gk‖ ^ 2) -
          (μ * γ * s * tk * (tk - 1) / 2) * ‖x k - y k‖ ^ 2 -
          (μ * γ * s * tk / 2) * ‖x k - xStar‖ ^ 2 := by
    have htk_sq : tk ^ 2 = tk * (tk - 1) + tk := by ring
    rw [htk_sq]
    ring
  rw [mapmEnergy_def, mapmEnergy_def]
  calc (1 / 2 : ℝ) * ‖mapmXi x y (k + 1) - xStar‖ ^ 2 +
          γ * s * tk1 * (tk1 - 1) * (compositeObj f g (y (k + 1)) - compositeObj f g xStar) -
          ((1 / 2 : ℝ) * ‖mapmXi x y k - xStar‖ ^ 2 +
            γ * s * tk * (tk - 1) * (compositeObj f g (y k) - compositeObj f g xStar))
      = ((1 / 2 : ℝ) * ‖mapmXi x y (k + 1) - xStar‖ ^ 2 -
            (1 / 2 : ℝ) * ‖mapmXi x y k - xStar‖ ^ 2 +
          γ * s * tk * (tk - 1) * (compositeObj f g (y (k + 1)) - compositeObj f g (y k))) +
          γ * s * tk * (compositeObj f g (y (k + 1)) - compositeObj f g xStar) := by
          rw [add_sub_add_comm, hsplit, ← add_assoc]
    _ ≤ -(γ * tk ^ 2 * (2 - γ - s * L) / 2) * (s ^ 2 * ‖Gk‖ ^ 2) -
          (μ * γ * s * tk * (tk - 1) / 2) * ‖x k - y k‖ ^ 2 -
          (μ * γ * s * tk / 2) * ‖x k - xStar‖ ^ 2 := hsum.trans_eq halg
    _ = -(γ * nesterovWeight k ^ 2 * (2 - γ - s * L) / 2) *
            ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 -
          (μ * γ * s * nesterovWeight k * (nesterovWeight k - 1) / 2) * ‖x k - y k‖ ^ 2 -
          (μ * γ * s * nesterovWeight k / 2) * ‖x k - xStar‖ ^ 2 := by
          rw [← hnorm_sg]

end Complete

end SharedInertial

/-! ### Instantiations for `M-APM` trajectories -/

namespace IsMAPMSeq

section Normed

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Consecutive difference identity `ξ_{k+1} - ξ_k = -(γ * s * t_k) • G_s(x_k)` for `0 < s`
along any `M-APM` sequence. -/
theorem mapmXi_succ_sub {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {s γ : ℝ} {x y z : ℕ → H}
    (h : IsMAPMSeq f grad_f g s γ x y z) (hs : 0 < s) (k : ℕ) :
    mapmXi x y (k + 1) - mapmXi x y k =
      -(γ * s * nesterovWeight k) • gradMapping grad_f g (Real.toNNReal s) (x k) := by
  have hid : mapmXi x y (k + 1) - mapmXi x y k =
      (nesterovWeight (k + 1) - 1) • (x (k + 1) - y (k + 1)) -
        (nesterovWeight k - 1) • (x k - y k) + (x (k + 1) - x k) := by
    rw [mapmXi_def, mapmXi_def]
    abel
  rw [hid]
  exact h.inertial_identity hs k

/-- Consecutive difference identity `ξ_{k+1} - ξ_k = (γ * t_k) • (z_k - x_k)` for `0 < s` along
any `M-APM` sequence. -/
theorem mapmXi_succ_sub_eq_smul_sub {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {s γ : ℝ}
    {x y z : ℕ → H} (h : IsMAPMSeq f grad_f g s γ x y z) (hs : 0 < s) (k : ℕ) :
    mapmXi x y (k + 1) - mapmXi x y k = (γ * nesterovWeight k) • (z k - x k) := by
  rw [h.mapmXi_succ_sub hs k, h.z_eq_sub_smul_gradMapping hs k]
  module

end Normed

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Squared-norm difference identity for `ξ_k` along an `M-APM` sequence with `0 < s`:
`(1 / 2) * ‖ξ_{k+1} - xStar‖ ^ 2 - (1 / 2) * ‖ξ_k - xStar‖ ^ 2 =`
`-γ * t_k * (t_k - 1) * ⟪s • G_s(x_k), x_k - y_k⟫ -`
`γ * t_k * ⟪s • G_s(x_k), x_k - xStar⟫ + (γ ^ 2 * t_k ^ 2 / 2) * ‖s • G_s(x_k)‖ ^ 2`. -/
theorem half_norm_sq_mapmXi_succ_sub {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {s γ : ℝ}
    {x y z : ℕ → H} (h : IsMAPMSeq f grad_f g s γ x y z) (hs : 0 < s) (xStar : H) (k : ℕ) :
    (1 / 2 : ℝ) * ‖mapmXi x y (k + 1) - xStar‖ ^ 2 -
        (1 / 2 : ℝ) * ‖mapmXi x y k - xStar‖ ^ 2 =
      -(γ * nesterovWeight k * (nesterovWeight k - 1)) *
          ⟪s • gradMapping grad_f g (Real.toNNReal s) (x k), x k - y k⟫ -
        (γ * nesterovWeight k) *
          ⟪s • gradMapping grad_f g (Real.toNNReal s) (x k), x k - xStar⟫ +
        (γ ^ 2 * nesterovWeight k ^ 2 / 2) *
          ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 :=
  half_norm_sq_mapmXi_succ_sub_of_inertial hs xStar (h.mapmXi_succ_sub hs k)

end InnerProduct

section Complete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Nonnegativity `0 ≤ E_k` along any `M-APM` sequence with `0 < s`, `0 ≤ γ`, and a global
minimizer `xStar` of `erealCompositeObj f g`. -/
theorem mapmEnergy_nonneg {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ s γ : ℝ}
    {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hs : 0 < s) (hγ : 0 ≤ γ)
    (h : IsMAPMSeq f grad_f g s γ x y z) {xStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar) (k : ℕ) :
    0 ≤ mapmEnergy f g s γ x y xStar k :=
  mapmEnergy_nonneg_of_domain hs.le hγ (h.y_succ_ne_top hF hs) hF.isProper hmin k

/-- Monotone descent bound against `y k` whenever `g (y k) ≠ ⊤` and `0 < s`:
`F(y_{k+1}) - F(y_k) ≤ ⟪G_s(x_k), x_k - y_k⟫ -`
`s * (2 - s * L) / 2 * ‖G_s(x_k)‖ ^ 2 - μ / 2 * ‖x_k - y_k‖ ^ 2`. -/
theorem compositeObj_y_succ_sub_y_le_of_ne_top {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hs : 0 < s)
    (h : IsMAPMSeq f grad_f g s γ x y z) {k : ℕ} (hyk : g (y k) ≠ ⊤) :
    compositeObj f g (y (k + 1)) - compositeObj f g (y k) ≤
      ⟪gradMapping grad_f g (Real.toNNReal s) (x k), x k - y k⟫ -
        s * (2 - s * L) / 2 * ‖gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 -
        μ / 2 * ‖x k - y k‖ ^ 2 := by
  have h1 := h.compositeObj_y_succ_le_z hF hs k
  have h2 := compositeObj_proxGradStep_le_of_isCompositeObjective hF hs (x k) hyk
  rw [← h.z_eq k] at h2
  linarith

/-- Monotone descent bound against `y k` for every `k ≥ 1` and `0 < s`:
`F(y_{k+1}) - F(y_k) ≤ ⟪G_s(x_k), x_k - y_k⟫ -`
`s * (2 - s * L) / 2 * ‖G_s(x_k)‖ ^ 2 - μ / 2 * ‖x_k - y_k‖ ^ 2`. -/
theorem compositeObj_y_succ_sub_y_le {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hs : 0 < s)
    (h : IsMAPMSeq f grad_f g s γ x y z) {k : ℕ} (hk : 1 ≤ k) :
    compositeObj f g (y (k + 1)) - compositeObj f g (y k) ≤
      ⟪gradMapping grad_f g (Real.toNNReal s) (x k), x k - y k⟫ -
        s * (2 - s * L) / 2 * ‖gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 -
        μ / 2 * ‖x k - y k‖ ^ 2 := by
  cases k with
  | zero => omega
  | succ m => exact h.compositeObj_y_succ_sub_y_le_of_ne_top hF hs (h.y_succ_ne_top hF hs m)

/-- Monotone descent bound against any point `xStar` with `g xStar ≠ ⊤` for `0 < s`:
`F(y_{k+1}) - F(xStar) ≤ ⟪G_s(x_k), x_k - xStar⟫ -`
`s * (2 - s * L) / 2 * ‖G_s(x_k)‖ ^ 2 - μ / 2 * ‖x_k - xStar‖ ^ 2`. -/
theorem compositeObj_y_succ_sub_le {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hs : 0 < s)
    (h : IsMAPMSeq f grad_f g s γ x y z) {xStar : H} (hxStar : g xStar ≠ ⊤) (k : ℕ) :
    compositeObj f g (y (k + 1)) - compositeObj f g xStar ≤
      ⟪gradMapping grad_f g (Real.toNNReal s) (x k), x k - xStar⟫ -
        s * (2 - s * L) / 2 * ‖gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 -
        μ / 2 * ‖x k - xStar‖ ^ 2 := by
  have h1 := h.compositeObj_y_succ_le_z hF hs k
  have h2 := compositeObj_proxGradStep_le_of_isCompositeObjective hF hs (x k) hxStar
  rw [← h.z_eq k] at h2
  linarith

/-- One-step Lyapunov energy difference bound along any `M-APM` sequence with `0 < s` and `0 ≤ γ`
under `IsCompositeObjective` relative to any reference point `xStar` with `g xStar ≠ ⊤`:
`E_{k+1} - E_k ≤ -(γ * t_k ^ 2 * (2 - γ - s * L) / 2) * ‖s • G_s(x_k)‖ ^ 2 -`
`(μ * γ * s * t_k * (t_k - 1) / 2) * ‖x_k - y_k‖ ^ 2 -`
`(μ * γ * s * t_k / 2) * ‖x_k - xStar‖ ^ 2`. -/
theorem energy_succ_sub_le {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ s γ : ℝ}
    {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hs : 0 < s) (hγ : 0 ≤ γ)
    (h : IsMAPMSeq f grad_f g s γ x y z) {xStar : H} (hxStar : g xStar ≠ ⊤) (k : ℕ) :
    mapmEnergy f g s γ x y xStar (k + 1) - mapmEnergy f g s γ x y xStar k ≤
      -(γ * nesterovWeight k ^ 2 * (2 - γ - s * L) / 2) *
          ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 -
        (μ * γ * s * nesterovWeight k * (nesterovWeight k - 1) / 2) * ‖x k - y k‖ ^ 2 -
        (μ * γ * s * nesterovWeight k / 2) * ‖x k - xStar‖ ^ 2 :=
  energy_succ_sub_le_of_inertial hF hs hγ (h.y_succ_ne_top hF hs)
    (fun j ↦ (h.compositeObj_y_succ_le_z hF hs j).trans_eq
      (congrArg (compositeObj f g) (h.z_eq j)))
    hxStar (h.mapmXi_succ_sub hs k)

/-- One-step Lyapunov energy difference bound along any `M-APM` sequence with `0 < s` and `0 ≤ γ`
under `IsCompositeObjective` relative to a global minimizer `xStar` of `erealCompositeObj f g`. -/
theorem energy_succ_sub_le_of_isMinOn {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hs : 0 < s)
    (hγ : 0 ≤ γ) (h : IsMAPMSeq f grad_f g s γ x y z) {xStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar) (k : ℕ) :
    mapmEnergy f g s γ x y xStar (k + 1) - mapmEnergy f g s γ x y xStar k ≤
      -(γ * nesterovWeight k ^ 2 * (2 - γ - s * L) / 2) *
          ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 -
        (μ * γ * s * nesterovWeight k * (nesterovWeight k - 1) / 2) * ‖x k - y k‖ ^ 2 -
        (μ * γ * s * nesterovWeight k / 2) * ‖x k - xStar‖ ^ 2 :=
  h.energy_succ_sub_le hF hs hγ (ne_top_of_isMinOn_erealCompositeObj hF.isProper hmin) k

/-- When `0 < s`, `0 ≤ γ`, `γ ≤ 2 - s * L`, and `g xStar ≠ ⊤`, the Lyapunov energy sequence
`(E_k)_{k ≥ 0}` is nonincreasing. -/
theorem antitone_energy {f : H → ℝ} {grad_f : H → H} {g : H → EReal} {L μ s γ : ℝ}
    {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ) (hs : 0 < s) (hγ : 0 ≤ γ)
    (hγ_le : γ ≤ 2 - s * L) (h : IsMAPMSeq f grad_f g s γ x y z) {xStar : H}
    (hxStar : g xStar ≠ ⊤) :
    Antitone (mapmEnergy f g s γ x y xStar) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep := h.energy_succ_sub_le hF hs hγ hxStar k
  rw [neg_mul] at hstep
  have h1 : 0 ≤ γ * nesterovWeight k ^ 2 * (2 - γ - s * L) / 2 *
      ‖s • gradMapping grad_f g (Real.toNNReal s) (x k)‖ ^ 2 := by
    have h2γL : 0 ≤ 2 - γ - s * L := by linarith
    positivity
  have h2 : 0 ≤ μ * γ * s * nesterovWeight k * (nesterovWeight k - 1) / 2 *
      ‖x k - y k‖ ^ 2 := by
    have hμ := hF.nonneg_mu
    have htk := (nesterovWeight_pos k).le
    have htk1 := sub_nonneg.2 (one_le_nesterovWeight k)
    positivity
  have h3 : 0 ≤ μ * γ * s * nesterovWeight k / 2 * ‖x k - xStar‖ ^ 2 := by
    have hμ := hF.nonneg_mu
    have htk := (nesterovWeight_pos k).le
    positivity
  linarith

/-- For `s ∈ Ioc 0 (1 / L)`, `γ ∈ Ioc 0 (2 - s * L)`, and a global minimizer `xStar` of
`erealCompositeObj f g`, the Lyapunov energy sequence `(E_k)_{k ≥ 0}` is nonincreasing. -/
theorem antitone_energy_of_isMinOn {f : H → ℝ} {grad_f : H → H} {g : H → EReal}
    {L μ s γ : ℝ} {x y z : ℕ → H} (hF : IsCompositeObjective f grad_f g L μ)
    (hs : s ∈ Ioc 0 (1 / L)) (hγ : γ ∈ Ioc 0 (2 - s * L))
    (h : IsMAPMSeq f grad_f g s γ x y z) {xStar : H}
    (hmin : IsMinOn (erealCompositeObj f g) univ xStar) :
    Antitone (mapmEnergy f g s γ x y xStar) :=
  h.antitone_energy hF hs.1 hγ.1.le hγ.2 (ne_top_of_isMinOn_erealCompositeObj hF.isProper hmin)

end Complete

end IsMAPMSeq

end Papers.arxiv_2507_00939

end
