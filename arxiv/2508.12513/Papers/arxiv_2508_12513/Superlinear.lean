module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Dallas, "Anderson Acceleration For
   Perturbed Newton Methods", arXiv:2508.12513, https://arxiv.org/abs/2508.12513, DOI:
   https://doi.org/10.3934/acse.2025024. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12513.Algorithms

/-!
# Superlinear Order Preservation under Adaptive $\gamma$-Safeguarding

Formalizes Section 4.2 of Matt Dallas, *Anderson Acceleration For Perturbed Newton Methods*
(`arXiv:2508.12513`), establishing sharp adaptive $\gamma$-safeguarding bounds, preservation of
superlinear convergence order $\mu \in (1, 2]$ (and general $\mu \in (1, p]$ for $p \ge 2$), the
nonisolated solution-set distance estimate $\mathrm{dist}(x_{k+1}^{\gamma AA}, X^*)$, and
counterexamples disproving two unguarded statements in the preprint, all proved under standard
Lean axioms.

## Main declarations

- `erratum2_gammabound_ge_one_counterexample`: explicit 1D counterexample showing that the
  equality $|\lambda_{k+1}\gamma_{k+1}| = \beta_{k+1} / (1 + \mathrm{sign}(\gamma_{k+1})
  \beta_{k+1})$ fails when $\lambda_{k+1} < 1$ includes $\gamma_{k+1} \ge 1$ (since
  $\lambda_{k+1} = 0$).
- `lemma_gammabound`: repaired safeguarding bound $|\lambda_{k+1}\gamma_{k+1}| \le
  \beta_{k+1} / (1 - \beta_{k+1})$ unconditionally and exact equality on the interior branch
  $0 < \lambda_{k+1} < 1$.
- `erratum3_missing_smallness_counterexample`: explicit 1D counterexamples showing that without
  $C \rho^{\mu - 1} < 1$, both $w_1 = 0$ ($g(x) = 3x^2$, $C\rho^{\mu-1} = 3/2$) and failure of
  any uniform constant $\hat{C}$ ($g(x) = 2x^2$, $C\rho^{\mu-1} = 1$) occur on $B_{1/2}(0)$.
- `theorem_generalized_nonsingular_case`: repaired superlinear order preservation
  $\|x_{k+1}^{\gamma AA} - x^*\| \le \hat{C}\|x_k - x^*\|^\mu$ for $\mu \in (1, 2]$ under the
  smallness hypothesis $C \rho^{\mu - 1} < 1$.
- `remark_nonisolated_solution_set`: set-distance order preservation
  $\mathrm{dist}(x_{k+1}^{\gamma AA, p}, X^*) \le \hat{C}\mathrm{dist}(x_k, X^*)^\mu$
  for nonempty solution sets $X^*$ and $p \ge \mu + 1$.
- `corollary_general_power_p`: superlinear order preservation for general safeguarding exponent
  $p \ge 2$ and $\mu \in (1, p]$.
- `superlinear_euclid2_witness`: concrete 2D joint witness exercising interior safeguarding
  $0 < \lambda < 1$ together with `gammaAApNMStep` and `gammaAApNMStepPow 3`.

## Source correspondence

- Lemma (`\label{lem:gammabound}`, lines 294–312; `eq:gammabound1`, `eq:gammabound2`):
  `lemma_gammabound` and `erratum2_gammabound_ge_one_counterexample`.
- Theorem (`\label{thm:generalized_nonsingular_case}`, lines 316–351; `eq:final-bound`):
  `theorem_generalized_nonsingular_case` and `erratum3_missing_smallness_counterexample`.
- Remark on nonisolated solution sets (lines 355–358): `remark_nonisolated_solution_set`.
- Corollary for general $p \ge 2$ (lines 362–368): `corollary_general_power_p`.

## Formalization Notes

- Erratum 2 (`lem:gammabound`, line 311): `eq:gammabound2` was stated for $\lambda_{k+1} < 1$,
  which includes $\gamma_{k+1} \ge 1$ where Algorithm 4 sets $\lambda_{k+1} = 0$; disproved by
  `erratum2_gammabound_ge_one_counterexample` and repaired in `lemma_gammabound` via
  $0 < \lambda_{k+1} < 1$.
- Erratum 3 (`thm:generalized_nonsingular_case`, lines 318, 334–336): the hypothesis
  $C \rho^{\mu - 1} < 1$ was omitted from the theorem statement; disproved by
  `erratum3_missing_smallness_counterexample` and repaired in
  `theorem_generalized_nonsingular_case`.
-/

public section

namespace Papers.arxiv_2508_12513

open FixedPoint

section SafeguardingBounds

private lemma norm_euclid1_single (a : ℝ) :
    ‖(!₂[a] : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs]
  exact Real.sqrt_sq_eq_abs a

/-- Counterexample showing that the equality $|\lambda_{k+1}\gamma_{k+1}| =
\beta_{k+1} / (1 + \mathrm{sign}(\gamma_{k+1})\beta_{k+1})$ fails when
$\lambda_{k+1} < 1$ includes $\gamma_{k+1} \ge 1$ (where $\lambda_{k+1} = 0$). -/
theorem erratum2_gammabound_ge_one_counterexample :
    ∃ (r γ : ℝ) (wCurr wPrev : EuclideanSpace ℝ (Fin 1)),
      0 < r ∧ r < 1 ∧ wPrev ≠ 0 ∧ ‖wCurr‖ / ‖wPrev‖ < 1 ∧
      let η := ‖wCurr‖ / ‖wPrev‖
      let β := min η r * η
      let lam := adaptiveGammaSafeguarding γ wCurr wPrev r
      lam < 1 ∧
      |lam * γ| ≠ β / (1 + (if 0 < γ then (1 : ℝ) else -1) * β) := by
  let wCurr : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ) / 2]
  let wPrev : EuclideanSpace ℝ (Fin 1) := !₂[(1 : ℝ)]
  have hwCurr_norm : ‖wCurr‖ = 1 / 2 := by
    rw [norm_euclid1_single, abs_of_pos (by norm_num)]
  have hwPrev_norm : ‖wPrev‖ = 1 := by
    rw [norm_euclid1_single, abs_of_pos one_pos]
  have hwPrev_ne : wPrev ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hwPrev_norm; norm_num at hwPrev_norm
  have hη : ‖wCurr‖ / ‖wPrev‖ = 1 / 2 := by
    rw [hwCurr_norm, hwPrev_norm, div_one]
  obtain ⟨hlam_lt, hneq⟩ := not_abs_adaptiveGamma_mul_eq_of_ge_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨1 / 2, 2, wCurr, wPrev, by norm_num, by norm_num, hwPrev_ne,
    by rw [hη]; norm_num, ?_⟩
  dsimp only
  rw [adaptiveGammaSafeguarding_def, hη]
  exact ⟨hlam_lt, hneq⟩

/-- For depth-1 Anderson acceleration with $w_{\mathrm{prev}} \ne 0$ and
$\eta = \|w_{\mathrm{curr}}\| / \|w_{\mathrm{prev}}\| < 1$, the unconstrained weight strictly
satisfies $\gamma_{k+1} < 1/2$ (in particular $\gamma_{k+1} \ge 1$ cannot arise for $m = 1$ when
$\eta < 1$). -/
theorem gammaDepthOne_lt_half_of_norm_div_lt_one {n : ℕ}
    {wCurr wPrev : EuclideanSpace ℝ (Fin n)} (hwPrev : wPrev ≠ 0)
    (hη : ‖wCurr‖ / ‖wPrev‖ < 1) :
    gammaDepthOne wCurr wPrev < 1 / 2 := by
  have hwPrev_pos : 0 < ‖wPrev‖ := norm_pos_iff.mpr hwPrev
  have hlt_norm : ‖wCurr‖ < ‖wPrev‖ := (div_lt_one hwPrev_pos).mp hη
  have hne : wCurr - wPrev ≠ 0 := fun h ↦ by
    have h0 : wCurr = wPrev := sub_eq_zero.mp h
    rw [h0] at hlt_norm
    exact lt_irrefl _ hlt_norm
  have hdiff_pos : 0 < ‖wCurr - wPrev‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsq_lt : ‖wCurr‖ ^ 2 < ‖wPrev‖ ^ 2 := by nlinarith [norm_nonneg wCurr]
  have hinner_id : ‖wPrev‖ ^ 2 =
      ‖wCurr‖ ^ 2 - 2 * inner ℝ (wCurr - wPrev) wCurr + ‖wCurr - wPrev‖ ^ 2 := by
    have hwp : wPrev = wCurr - (wCurr - wPrev) := by abel
    conv_lhs => rw [hwp]
    rw [norm_sub_sq_real, real_inner_comm]
  have h2_lt : 2 * inner ℝ (wCurr - wPrev) wCurr < ‖wCurr - wPrev‖ ^ 2 := by linarith
  rw [gammaDepthOne_def, div_lt_div_iff₀ hdiff_pos zero_lt_two]
  linarith

/-- Concrete 2D contraction trajectory realizing the $\gamma_{k+1} = 0$ failure mode of the
unguarded safeguarding equality: on the strict linear contraction
$g(x_1, x_2) = \frac{1}{2}(x_1 + x_2, -x_1 + x_2)$ from $x_0 = (-2, 0)$, the first residuals
satisfy $w_1 = (1, 1)$ and $w_2 = (1, 0)$ with $\eta_2 = 1/\sqrt{2} < 1$, depth-1 Anderson
weight $\gamma_2 = 0$, and adaptive safeguarding factor $\lambda_2 = 0 < 1$, yet
$|\lambda_2 \gamma_2| = 0 \ne \beta_2 / (1 + s\,\beta_2)$ for every $s \in \{-1, 0, 1\}$. -/
theorem erratum2_gammabound_depthOne_zero_counterexample :
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[(x 0 + x 1) / 2, (-x 0 + x 1) / 2]
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[-2, 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := g x₀
    let w₁ : EuclideanSpace ℝ (Fin 2) := x₁ - x₀
    let w₂ : EuclideanSpace ℝ (Fin 2) := g x₁ - x₁
    let r : ℝ := 1 / 2
    let γ₂ := gammaDepthOne w₂ w₁
    let η₂ := ‖w₂‖ / ‖w₁‖
    let β₂ := min η₂ r * η₂
    let lam₂ := adaptiveGammaSafeguarding γ₂ w₂ w₁ r
    g 0 = 0 ∧
    (∀ x, ‖g x‖ ^ 2 = ‖x‖ ^ 2 / 2) ∧
    w₁ ≠ 0 ∧ 0 < η₂ ∧ η₂ < 1 ∧ γ₂ = 0 ∧ lam₂ = 0 ∧ lam₂ < 1 ∧
    ∀ s ∈ ({-1, 0, 1} : Set ℝ), |lam₂ * γ₂| ≠ β₂ / (1 + s * β₂) := by
  intro g x₀ x₁ w₁ w₂ r γ₂ η₂ β₂ lam₂
  have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hg_norm : ∀ x, ‖g x‖ ^ 2 = ‖x‖ ^ 2 / 2 := fun x ↦ by
    rw [hnorm_sq, hnorm_sq]; simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hw1_eq : w₁ = !₂[1, 1] := by
    ext i; fin_cases i
    · simp [w₁, x₁, g, x₀]; norm_num
    · simp [w₁, x₁, g, x₀]
  have hx1_eq : x₁ = !₂[-1, 1] := by
    ext i; fin_cases i <;> simp [x₁, g, x₀]
  have hw2_eq : w₂ = !₂[1, 0] := by
    ext i; fin_cases i <;> simp [w₂, hx1_eq, g]
  have hw1_norm : ‖w₁‖ = Real.sqrt 2 := by
    have hsq : ‖w₁‖ ^ 2 = 2 := by rw [hnorm_sq, hw1_eq]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg w₁), hsq]
  have hw2_norm : ‖w₂‖ = 1 := by
    have hsq : ‖w₂‖ ^ 2 = 1 := by rw [hnorm_sq, hw2_eq]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg w₂), hsq, Real.sqrt_one]
  have hw1_ne : w₁ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hw1_norm
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hη_eq : η₂ = (Real.sqrt 2)⁻¹ := by
    dsimp only [η₂]; rw [hw2_norm, hw1_norm, one_div]
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hη_pos : 0 < η₂ := by rw [hη_eq]; positivity
  have hη_lt : η₂ < 1 := by rw [hη_eq]; exact inv_lt_one_of_one_lt₀ hsqrt2_gt
  have hγ_eq : γ₂ = 0 := by
    dsimp only [γ₂]; rw [gammaDepthOne_def, PiLp.inner_apply, Fin.sum_univ_two, hw2_eq, hw1_eq]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    norm_num
  have hlam_eq : lam₂ = 0 := by
    dsimp only [lam₂]; rw [hγ_eq, adaptiveGammaSafeguarding_zero]
  have hβ_pos : 0 < β₂ := mul_pos (lt_min hη_pos (by norm_num)) hη_pos
  have hβ_le : β₂ ≤ 1 / 2 := by
    have h1 : min η₂ r ≤ 1 / 2 := min_le_right _ _
    dsimp only [β₂]; nlinarith
  refine ⟨by ext i; fin_cases i <;> simp [g], hg_norm, hw1_ne, hη_pos, hη_lt,
    hγ_eq, hlam_eq, by rw [hlam_eq]; exact one_pos, fun s hs heq ↦ ?_⟩
  rw [hlam_eq, zero_mul, abs_zero] at heq
  have hden_pos : 0 < 1 + s * β₂ := by
    rcases hs with rfl | rfl | rfl <;> nlinarith
  exact (div_pos hβ_pos hden_pos).ne heq

/-- Sharp adaptive $\gamma$-safeguarding bounds: for $r > 0$ (in particular $r \in (0, 1)$),
$w_k \ne 0$, $\eta_{k+1} = \|w_{k+1}\| / \|w_k\| < 1$, $r_{k+1} = \min(\eta_{k+1}, r)$, and
$\beta_{k+1} = r_{k+1} \eta_{k+1}$, we have $|\lambda_{k+1}\gamma_{k+1}| \le
\beta_{k+1} / (1 - \beta_{k+1})$ unconditionally, and exact equality
$|\lambda_{k+1}\gamma_{k+1}| = \beta_{k+1} / (1 + \mathrm{sign}(\gamma_{k+1})\beta_{k+1})$
on the active interior safeguarding branch $0 < \lambda_{k+1} < 1$. -/
theorem lemma_gammabound {n : ℕ} {r γ : ℝ} (hr0 : 0 < r)
    {wCurr wPrev : EuclideanSpace ℝ (Fin n)} (hwPrev : wPrev ≠ 0)
    (hη : ‖wCurr‖ / ‖wPrev‖ < 1) :
    let η := ‖wCurr‖ / ‖wPrev‖
    let rNext := min η r
    let β := rNext * η
    let lam := adaptiveGammaSafeguarding γ wCurr wPrev r
    |lam * γ| ≤ β / (1 - β) ∧
      (0 < lam → lam < 1 →
        |lam * γ| = β / (1 + (if 0 < γ then (1 : ℝ) else -1) * β)) := by
  dsimp only
  have hwPrev_pos : 0 < ‖wPrev‖ := norm_pos_iff.mpr hwPrev
  have hη0 : 0 ≤ ‖wCurr‖ / ‖wPrev‖ := div_nonneg (norm_nonneg wCurr) hwPrev_pos.le
  have hβ_eq : min (‖wCurr‖ / ‖wPrev‖) r * (‖wCurr‖ / ‖wPrev‖) ^ ((2 : ℝ) - 1) =
      min (‖wCurr‖ / ‖wPrev‖) r * (‖wCurr‖ / ‖wPrev‖) := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  have hle := abs_adaptiveGammaPow_mul_le (by norm_num : (1 : ℝ) ≤ 2) hr0.le hη0 hη γ
  rw [hβ_eq, ← adaptiveGamma_def, ← adaptiveGammaSafeguarding_def] at hle
  refine ⟨hle, fun hpos hlt ↦ ?_⟩
  rw [adaptiveGammaSafeguarding_def, adaptiveGamma_def] at hpos hlt ⊢
  have heq := abs_adaptiveGammaPow_mul_eq (by norm_num : (1 : ℝ) ≤ 2) hr0.le hη0 hη hpos hlt
  rwa [hβ_eq] at heq

end SafeguardingBounds

section SuperlinearConvergence

private lemma euclid1_inner_eq (a b : ℝ) :
    inner ℝ (!₂[a] : EuclideanSpace ℝ (Fin 1)) (!₂[b] : EuclideanSpace ℝ (Fin 1)) = a * b := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, RCLike.inner_apply, conj_trivial]
  exact mul_comm _ _

private lemma euclid1_sub (a b : ℝ) :
    (!₂[a] : EuclideanSpace ℝ (Fin 1)) - (!₂[b] : EuclideanSpace ℝ (Fin 1)) = !₂[a - b] := by
  ext i; fin_cases i; simp

private lemma euclid1_add (a b : ℝ) :
    (!₂[a] : EuclideanSpace ℝ (Fin 1)) + (!₂[b] : EuclideanSpace ℝ (Fin 1)) = !₂[a + b] := by
  ext i; fin_cases i; simp

private lemma euclid1_smul (c a : ℝ) :
    c • (!₂[a] : EuclideanSpace ℝ (Fin 1)) = !₂[c * a] := by
  ext i; fin_cases i; simp

private lemma gammaAApNMStep_euclid1_of_real (r xCurr xPrev wCurr wPrev : ℝ) :
    gammaAApNMStep r (!₂[xCurr] : EuclideanSpace ℝ (Fin 1)) (!₂[xPrev] : EuclideanSpace ℝ (Fin 1))
        (!₂[wCurr] : EuclideanSpace ℝ (Fin 1)) (!₂[wPrev] : EuclideanSpace ℝ (Fin 1)) =
      !₂[adaptiveGammaStep (innerₗ ℝ) r xCurr xPrev wCurr wPrev] := by
  have hγ : gammaDepthOne (!₂[wCurr] : EuclideanSpace ℝ (Fin 1))
      (!₂[wPrev] : EuclideanSpace ℝ (Fin 1)) =
      andersonOneWeight (innerₗ ℝ) wCurr wPrev := by
    rw [gammaDepthOne_def, andersonOneWeight_def, euclid1_sub, euclid1_inner_eq,
      norm_euclid1_single, sq_abs, formNorm_innerₗ, Real.norm_eq_abs, sq_abs]
    have hinner : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) wCurr (wCurr - wPrev) =
        (wCurr - wPrev) * wCurr := by
      rw [innerₗ, innerₛₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    rw [hinner]
  have hlam : adaptiveGammaSafeguarding
      (gammaDepthOne (!₂[wCurr] : EuclideanSpace ℝ (Fin 1)) (!₂[wPrev] : EuclideanSpace ℝ (Fin 1)))
      (!₂[wCurr] : EuclideanSpace ℝ (Fin 1)) (!₂[wPrev] : EuclideanSpace ℝ (Fin 1)) r =
      adaptiveGammaPow 2 r
        (formNorm (innerₗ ℝ) wCurr / formNorm (innerₗ ℝ) wPrev)
        (andersonOneWeight (innerₗ ℝ) wCurr wPrev) := by
    rw [hγ, adaptiveGammaSafeguarding_def, adaptiveGamma_def, norm_euclid1_single,
      norm_euclid1_single, formNorm_innerₗ, formNorm_innerₗ, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [gammaAApNMStep_def, adaptiveGammaStep_def, adaptiveGammaStepPow_def]
  dsimp only
  rw [hlam, hγ]
  ext i; fin_cases i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change xCurr + wCurr -
      adaptiveGammaPow 2 r (formNorm (innerₗ ℝ) wCurr / formNorm (innerₗ ℝ) wPrev)
          (andersonOneWeight (innerₗ ℝ) wCurr wPrev) *
        andersonOneWeight (innerₗ ℝ) wCurr wPrev * (xCurr - xPrev + wCurr - wPrev) =
    xCurr + wCurr -
      adaptiveGammaPow 2 r (formNorm (innerₗ ℝ) wCurr / formNorm (innerₗ ℝ) wPrev)
          (andersonOneWeight (innerₗ ℝ) wCurr wPrev) *
        andersonOneWeight (innerₗ ℝ) wCurr wPrev * (xCurr - xPrev + (wCurr - wPrev))
  ring

/-- Counterexamples demonstrating the necessity of the smallness condition $C \rho^{\mu - 1} < 1$:
1. For $g_3(x) = 3x^2$ on $\mathbb{R}^1$ with $x^* = 0$, $C = 3$, $\mu = 2$, $\rho = 1/2$, we have
   $C \rho^{\mu - 1} = 3/2 > 1$, and at $x_0 = 1/3 \in B_{1/2}(0)$ we have $g_3(x_0) = x_0$ so
   $w_1 = g_3(x_0) - x_0 = 0$.
2. Even at the threshold $C \rho^{\mu - 1} = 1$, for $g_2(x) = 2x^2$ on $\mathbb{R}^1$ with
   $x^* = 0$, $C = 2$, $\mu = 2$, $\rho = 1/2$, $r = 1/2$, $g_2$ maps $B_{1/2}(0)$ into
   $B_{1/2}(0)$ with $\|g_2(x) - 0\| \le 2 \|x - 0\|^2$, yet no uniform constant $\hat{C}$ bounds
   $\|x_{k+1}^{\gamma AA} - 0\| \le \hat{C}\|x_k - 0\|^2$. -/
theorem erratum3_missing_smallness_counterexample :
    let g₃ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ !₂[3 * x 0 ^ 2]
    let g₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ !₂[2 * x 0 ^ 2]
    (g₃ 0 = 0 ∧
      (∀ x, ‖g₃ x - 0‖ ≤ 3 * ‖x - 0‖ ^ (2 : ℝ)) ∧
      ((3 : ℝ) * (1 / 2 : ℝ) ^ ((2 : ℝ) - 1) = 3 / 2) ∧
      ∃ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
        g₃ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ∧ g₃ x₀ - x₀ = 0) ∧
    (g₂ 0 = 0 ∧
      (∀ x, ‖g₂ x - 0‖ ≤ 2 * ‖x - 0‖ ^ (2 : ℝ)) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
        g₂ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2)) ∧
      (∀ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2),
        Filter.Tendsto (fun k ↦ g₂^[k] x₀) Filter.atTop (nhds 0)) ∧
      ((2 : ℝ) * (1 / 2 : ℝ) ^ ((2 : ℝ) - 1) = 1) ∧
      ∀ C_hat : ℝ, ∃ xCurr xPrev : EuclideanSpace ℝ (Fin 1),
        xCurr ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ∧
        xPrev ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) ∧
        ‖g₂ xCurr - xCurr‖ ≤ (1 / 2 : ℝ) * ‖g₂ xPrev - xPrev‖ ∧
        g₂ xPrev - xPrev ≠ 0 ∧
        C_hat * ‖xCurr - 0‖ ^ (2 : ℝ) <
          ‖gammaAApNMStep (1 / 2) xCurr xPrev (g₂ xCurr - xCurr) (g₂ xPrev - xPrev) - 0‖) := by
  dsimp only
  refine ⟨⟨by ext i; fin_cases i; simp, fun x ↦ ?_, by norm_num,
      !₂[(1 : ℝ) / 3], ?_, ?_, ?_⟩,
    ⟨by ext i; fin_cases i; simp, fun x ↦ ?_, fun x hx ↦ ?_, fun x₀ hx₀ ↦ ?_,
      by norm_num, fun C_hat ↦ ?_⟩⟩
  · have hx0 : |x 0| = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]
      exact (Real.sqrt_sq_eq_abs (x 0)).symm
    rw [sub_zero, sub_zero, Real.rpow_two, norm_euclid1_single, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow, hx0]
  · rw [Metric.mem_ball, dist_zero_right, norm_euclid1_single, abs_of_pos (by norm_num)]
    norm_num
  · rw [Metric.mem_ball, dist_zero_right, norm_euclid1_single]
    simp only [Matrix.cons_val_zero]
    rw [abs_of_pos (by norm_num)]
    norm_num
  · ext i; fin_cases i; simp; norm_num
  · have hx0 : |x 0| = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]
      exact (Real.sqrt_sq_eq_abs (x 0)).symm
    rw [sub_zero, sub_zero, Real.rpow_two, norm_euclid1_single, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow, hx0]
  · rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    have hx0 : |x 0| = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [Real.norm_eq_abs, sq_abs]
      exact (Real.sqrt_sq_eq_abs (x 0)).symm
    rw [norm_euclid1_single, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow, hx0]
    nlinarith [norm_nonneg x]
  · let g₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ !₂[2 * x 0 ^ 2]
    change Filter.Tendsto (fun k ↦ g₂^[k] x₀) Filter.atTop (nhds 0)
    have hg2_norm : ∀ x : EuclideanSpace ℝ (Fin 1), ‖g₂ x‖ = 2 * ‖x‖ ^ 2 := fun x ↦ by
      have hx0 : |x 0| = ‖x‖ := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp only [Real.norm_eq_abs, sq_abs]
        exact (Real.sqrt_sq_eq_abs (x 0)).symm
      rw [norm_euclid1_single, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow, hx0]
    rw [Metric.mem_ball, dist_zero_right] at hx₀
    let q : ℝ := 2 * ‖x₀‖
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := by dsimp [q]; linarith
    have hiter_bd : ∀ k : ℕ, ‖g₂^[k] x₀‖ ≤ q ^ k * ‖x₀‖ ∧ ‖g₂^[k] x₀‖ ≤ ‖x₀‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          rw [Function.iterate_succ_apply', hg2_norm]
          have h1 : 2 * ‖g₂^[k] x₀‖ ^ 2 ≤ q * (q ^ k * ‖x₀‖) := by
            calc 2 * ‖g₂^[k] x₀‖ ^ 2 = (2 * ‖g₂^[k] x₀‖) * ‖g₂^[k] x₀‖ := by ring
              _ ≤ (2 * ‖x₀‖) * (q ^ k * ‖x₀‖) := mul_le_mul (by linarith [ih.2]) ih.1
                  (norm_nonneg _) (by positivity)
              _ = q * (q ^ k * ‖x₀‖) := rfl
          have h1' : ‖(2 : ℝ) * ‖g₂^[k] x₀‖ ^ 2‖ ≤ q ^ (k + 1) * ‖x₀‖ := by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact h1.trans_eq (by ring)
          have h2 : 2 * ‖g₂^[k] x₀‖ ^ 2 ≤ ‖x₀‖ := by
            calc 2 * ‖g₂^[k] x₀‖ ^ 2 ≤ q * (q ^ k * ‖x₀‖) := h1
              _ = q ^ (k + 1) * ‖x₀‖ := by ring
              _ ≤ 1 * ‖x₀‖ := mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1.le) (norm_nonneg _)
              _ = ‖x₀‖ := one_mul _
          exact ⟨by simpa [Real.norm_eq_abs, abs_of_nonneg (by positivity :
            0 ≤ 2 * ‖g₂^[k] x₀‖ ^ 2)] using h1', h2⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ by
      simpa [sub_zero] using (hiter_bd k).1) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖x₀‖
  · obtain ⟨_, _, _, hcounter⟩ := not_uniform_adaptiveGammaStep_sub_le_two_sq
    obtain ⟨xc, xp, hxc, hxp, hrat, hwp_ne, hgt⟩ := hcounter C_hat
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hxc hxp
    have hw_eq : ∀ t : ℝ, (!₂[2 * (!₂[t] : EuclideanSpace ℝ (Fin 1)) 0 ^ 2] :
          EuclideanSpace ℝ (Fin 1)) - (!₂[t] : EuclideanSpace ℝ (Fin 1)) =
        (!₂[andersonResidual (fun u : ℝ ↦ 2 * u ^ 2) t] : EuclideanSpace ℝ (Fin 1)) := fun t ↦ by
      simp only [Matrix.cons_val_zero, euclid1_sub, andersonResidual_apply]
    refine ⟨!₂[xc], !₂[xp], ?_, ?_, ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_euclid1_single]; exact hxc
    · rw [Metric.mem_ball, dist_zero_right, norm_euclid1_single]; exact hxp
    · rw [hw_eq, hw_eq, norm_euclid1_single, norm_euclid1_single]
      simpa only [Real.norm_eq_abs] using hrat
    · intro h0
      apply hwp_ne
      have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0
      rw [hw_eq] at h0'
      simpa only [PiLp.toLp_apply, Matrix.cons_val_zero, PiLp.zero_apply] using h0'
    · rw [hw_eq, hw_eq, gammaAApNMStep_euclid1_of_real, sub_zero, norm_euclid1_single]
      simpa only [sub_zero, Real.norm_eq_abs, norm_euclid1_single, Real.rpow_two, sq_abs] using hgt

/-- Repaired superlinear order-preservation theorem: if $g : \mathbb{R}^n \to \mathbb{R}^n$
satisfies $\|g(x) - x^*\| \le C \|x - x^*\|^\mu$ on $\overline{B}_\rho(x^*)$ where
$\rho > 0$, $C \ge 0$, $\mu \in (1, 2]$, and $C \rho^{\mu - 1} < 1$ (which automatically implies
$g(x^*) = x^*$ at $x = x^*$, without needing $\rho < 1$), and
$x_k, x_{k-1} \in \overline{B}_\rho(x^*)$ satisfy $w_k = g(x_{k-1}) - x_{k-1} \ne 0$ and
$\|w_{k+1}\| \le r \|w_k\|$ for $r \in (0, 1)$, then
$\|x_{k+1}^{\gamma AA} - x^*\| \le \hat{C}\|x_k - x^*\|^\mu$ with
$\hat{C} = C \cdot (1 + 2 C_1^2 / (1 - r^2))$ and
$C_1 = (1 + C \rho^{\mu - 1}) / (1 - C \rho^{\mu - 1})$. -/
theorem theorem_generalized_nonsingular_case {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    {ρ C μ r : ℝ} (hρ0 : 0 < ρ) (hC0 : 0 ≤ C) (hμ1 : 1 < μ) (hμ2 : μ ≤ 2)
    (hCρ : C * ρ ^ (μ - 1) < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hgBound : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖x - xStar‖ ≤ ρ → ‖g x - xStar‖ ≤ C * ‖x - xStar‖ ^ μ)
    {xCurr xPrev : EuclideanSpace ℝ (Fin n)}
    (hxCurr : xCurr ∈ Metric.closedBall xStar ρ)
    (hxPrev : xPrev ∈ Metric.closedBall xStar ρ)
    (hwPrev : g xPrev - xPrev ≠ 0)
    (hwRatio : ‖g xCurr - xCurr‖ ≤ r * ‖g xPrev - xPrev‖) :
    let wCurr := g xCurr - xCurr
    let wPrev := g xPrev - xPrev
    let C₁ := (1 + C * ρ ^ (μ - 1)) / (1 - C * ρ ^ (μ - 1))
    let C_hat := C * (1 + 2 * C₁ ^ 2 / (1 - r ^ 2))
    ‖gammaAApNMStep r xCurr xPrev wCurr wPrev - xStar‖ ≤ C_hat * ‖xCurr - xStar‖ ^ μ := by
  dsimp only
  have hxCurr' : ‖xCurr - xStar‖ ≤ ρ := by
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hxCurr
  have hxPrev' : ‖xPrev - xStar‖ ≤ ρ := by
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hxPrev
  have hfpCurr : ‖xCurr + (g xCurr - xCurr) - xStar‖ ≤ C * ‖xCurr - xStar‖ ^ μ := by
    rw [show xCurr + (g xCurr - xCurr) = g xCurr by abel]
    exact hgBound xCurr hxCurr'
  have hfpPrev : ‖xPrev + (g xPrev - xPrev) - xStar‖ ≤ C * ‖xPrev - xStar‖ ^ μ := by
    rw [show xPrev + (g xPrev - xPrev) = g xPrev by abel]
    exact hgBound xPrev hxPrev'
  rw [gammaAApNMStep_eq_adaptiveGammaStep]
  have hsharp := norm_adaptiveGammaStep_sub_le hμ1 hμ2 hρ0 hC0 hCρ hr0 hr1
    hxCurr' hxPrev' hfpCurr hfpPrev hwRatio hwPrev
  set C₁ : ℝ := (1 + C * ρ ^ (μ - 1)) / (1 - C * ρ ^ (μ - 1))
  have hK1_pos : 0 < 1 - C * ρ ^ (μ - 1) := sub_pos.mpr hCρ
  have hCρ_nn : 0 ≤ C * ρ ^ (μ - 1) := mul_nonneg hC0 (Real.rpow_nonneg hρ0.le _)
  have hC1_ge1 : 1 ≤ C₁ := by
    rw [le_div_iff₀ hK1_pos]
    linarith
  have hC1_pow : C₁ ^ μ ≤ C₁ ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hC1_ge1 hμ2
  have hr_pow : r ^ (2 - μ) ≤ 1 :=
    Real.rpow_le_one hr0.le hr1.le (sub_nonneg.mpr hμ2)
  have h1mr2_pos : 0 < 1 - r ^ 2 := sub_pos.mpr (by nlinarith)
  have hr2_le1 : r ^ 2 ≤ 1 := by nlinarith
  have hC1_sq_ge1 : 1 ≤ C₁ ^ 2 := one_le_pow₀ hC1_ge1
  have hconst : C * ((1 + C₁ ^ μ * r ^ (2 - μ)) / (1 - r ^ (2 : ℝ))) ≤
      C * (1 + 2 * C₁ ^ 2 / (1 - r ^ 2)) := by
    rw [Real.rpow_two r]
    refine mul_le_mul_of_nonneg_left ?_ hC0
    have hnum : 1 + C₁ ^ μ * r ^ (2 - μ) ≤ (1 - r ^ 2) + 2 * C₁ ^ 2 := by
      have h1 : C₁ ^ μ * r ^ (2 - μ) ≤ C₁ ^ 2 * 1 :=
        mul_le_mul hC1_pow hr_pow (Real.rpow_nonneg hr0.le _) (sq_nonneg C₁)
      linarith
    exact (div_le_div_of_nonneg_right hnum h1mr2_pos.le).trans_eq
      (by field_simp [h1mr2_pos.ne'])
  exact hsharp.trans (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg (norm_nonneg _) _))

/-- Nonisolated solution-set order preservation: for a nonempty solution set $X^* \subseteq
\mathbb{R}^n$, $\mu > 1$, $p \ge \mu + 1$, $C \rho^{\mu - 1} < 1$, and $r \in (0, 1)$, the
power-$p$ safeguarded update satisfies $\mathrm{dist}(x_{k+1}^{\gamma AA, p}, X^*) \le
\hat{C}\,\mathrm{dist}(x_k, X^*)^\mu$ with an explicit uniform constant $\hat{C}$. -/
theorem remark_nonisolated_solution_set {n : ℕ} {p μ r C ρ K_w K_d C₀ : ℝ}
    {XStar : Set (EuclideanSpace ℝ (Fin n))} (hX : XStar.Nonempty) (hμ1 : 1 < μ)
    (hμp : μ + 1 ≤ p) (hρ : 0 < ρ) (hC0 : 0 ≤ C) (hCρ : C * ρ ^ (μ - 1) < 1)
    (hr0 : 0 < r) (hr1 : r < 1) (hKw : 0 ≤ K_w) (hKd : 0 ≤ K_d) (hC0' : 0 ≤ C₀)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xCurr xPrev : EuclideanSpace ℝ (Fin n)}
    (hxCurr : Metric.infDist xCurr XStar ≤ ρ) (hxPrev : Metric.infDist xPrev XStar ≤ ρ)
    (hgCurr : Metric.infDist (g xCurr) XStar ≤ C * Metric.infDist xCurr XStar ^ μ)
    (hgPrev : Metric.infDist (g xPrev) XStar ≤ C * Metric.infDist xPrev XStar ^ μ)
    (hwCurr : ‖g xCurr - xCurr‖ ≤ K_w * Metric.infDist xCurr XStar)
    (hGap : ‖g xCurr - g xPrev‖ ≤ K_d * Metric.infDist xPrev XStar)
    (hStep : Metric.infDist xCurr XStar ≤ C₀ * Metric.infDist xPrev XStar ^ μ)
    (hwRatio : ‖g xCurr - xCurr‖ ≤ r * ‖g xPrev - xPrev‖)
    (hwPrev : g xPrev - xPrev ≠ 0) :
    Metric.infDist
        (gammaAApNMStepPow p r xCurr xPrev (g xCurr - xCurr) (g xPrev - xPrev)) XStar ≤
      (C + ((K_w / (1 - C * ρ ^ (μ - 1))) ^ p * K_d / (1 - r ^ p)) *
          ρ ^ ((μ * (p - μ) - (p - 1)) / μ) * C₀ ^ ((p - 1) / μ)) *
        Metric.infDist xCurr XStar ^ μ := by
  rw [gammaAApNMStepPow_eq_adaptiveGammaStepPow]
  refine infDist_adaptiveGammaStepPow_le hX hμ1 hμp hρ hC0 hCρ hr0 hr1 hKw hKd hC0'
    hxCurr hxPrev ?_ ?_ hwCurr ?_ hStep hwRatio hwPrev
  · simpa [show xCurr + (g xCurr - xCurr) = g xCurr by abel] using hgCurr
  · simpa [show xPrev + (g xPrev - xPrev) = g xPrev by abel] using hgPrev
  · simpa [show (xCurr - xPrev) + ((g xCurr - xCurr) - (g xPrev - xPrev)) =
      g xCurr - g xPrev by abel] using hGap

/-- General power-$p$ superlinear order preservation: replacing $\beta_{k+1}$ with
$r_{k+1}(\|w_{k+1}\| / \|w_k\|)^{p - 1}$ preserves convergence order $\mu \in (1, p]$ for any
$p > 1$ (in particular $p \ge 2$) under the smallness hypothesis $C \rho^{\mu - 1} < 1$
(which implies $g(x^*) = x^*$ at $x = x^*$, without needing $\rho < 1$). -/
theorem corollary_general_power_p {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)}
    {p ρ C μ r : ℝ} (hρ0 : 0 < ρ) (hC0 : 0 ≤ C)
    (hμ1 : 1 < μ) (hμp : μ ≤ p) (hCρ : C * ρ ^ (μ - 1) < 1) (hr0 : 0 < r) (hr1 : r < 1)
    (hgBound : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖x - xStar‖ ≤ ρ → ‖g x - xStar‖ ≤ C * ‖x - xStar‖ ^ μ)
    {xCurr xPrev : EuclideanSpace ℝ (Fin n)}
    (hxCurr : xCurr ∈ Metric.closedBall xStar ρ)
    (hxPrev : xPrev ∈ Metric.closedBall xStar ρ)
    (hwPrev : g xPrev - xPrev ≠ 0)
    (hwRatio : ‖g xCurr - xCurr‖ ≤ r * ‖g xPrev - xPrev‖) :
    let wCurr := g xCurr - xCurr
    let wPrev := g xPrev - xPrev
    let C₁ := (1 + C * ρ ^ (μ - 1)) / (1 - C * ρ ^ (μ - 1))
    let C_hat := C * ((1 + C₁ ^ μ * r ^ (p - μ)) / (1 - r ^ p))
    ‖gammaAApNMStepPow p r xCurr xPrev wCurr wPrev - xStar‖ ≤ C_hat * ‖xCurr - xStar‖ ^ μ := by
  dsimp only
  have hxCurr' : ‖xCurr - xStar‖ ≤ ρ := by
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hxCurr
  have hxPrev' : ‖xPrev - xStar‖ ≤ ρ := by
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hxPrev
  have hfpCurr : ‖xCurr + (g xCurr - xCurr) - xStar‖ ≤ C * ‖xCurr - xStar‖ ^ μ := by
    rw [show xCurr + (g xCurr - xCurr) = g xCurr by abel]
    exact hgBound xCurr hxCurr'
  have hfpPrev : ‖xPrev + (g xPrev - xPrev) - xStar‖ ≤ C * ‖xPrev - xStar‖ ^ μ := by
    rw [show xPrev + (g xPrev - xPrev) = g xPrev by abel]
    exact hgBound xPrev hxPrev'
  rw [gammaAApNMStepPow_eq_adaptiveGammaStepPow]
  exact norm_adaptiveGammaStepPow_sub_le hμ1 hμp hρ0 hC0 hCρ hr0 hr1
    hxCurr' hxPrev' hfpCurr hfpPrev hwRatio hwPrev

/-- Concrete 2D joint witness on `EuclideanSpace ℝ (Fin 2)` realizing interior adaptive
$\gamma$-safeguarding ($0 < \lambda < 1$) together with quadratic order preservation for both
`gammaAApNMStep` and `gammaAApNMStepPow 3`. -/
theorem superlinear_euclid2_witness :
    ∃ (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (xStar xCurr xPrev : EuclideanSpace ℝ (Fin 2)),
      let wCurr := g xCurr - xCurr
      let wPrev := g xPrev - xPrev
      let γ := gammaDepthOne wCurr wPrev
      let lam3 := adaptiveGammaSafeguardingPow 3 (1 / 2) wCurr wPrev γ
      let C₁ := (1 + 1 * (1 / 2 : ℝ) ^ ((2 : ℝ) - 1)) /
        (1 - 1 * (1 / 2 : ℝ) ^ ((2 : ℝ) - 1))
      g xStar = xStar ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        ‖x - xStar‖ ≤ 1 / 2 → ‖g x - xStar‖ ≤ 1 * ‖x - xStar‖ ^ (2 : ℝ)) ∧
      xCurr ∈ Metric.closedBall xStar (1 / 2) ∧
      xPrev ∈ Metric.closedBall xStar (1 / 2) ∧
      ‖wCurr‖ ≤ (1 / 2 : ℝ) * ‖wPrev‖ ∧ wPrev ≠ 0 ∧
      0 < lam3 ∧ lam3 < 1 ∧
      ‖gammaAApNMStep (1 / 2) xCurr xPrev wCurr wPrev - xStar‖ ≤
        1 * (1 + 2 * C₁ ^ 2 / (1 - (1 / 2 : ℝ) ^ 2)) * ‖xCurr - xStar‖ ^ (2 : ℝ) ∧
      ‖gammaAApNMStepPow 3 (1 / 2) xCurr xPrev wCurr wPrev - xStar‖ ≤
        1 * ((1 + C₁ ^ (2 : ℝ) * (1 / 2 : ℝ) ^ ((3 : ℝ) - 2)) /
          (1 - (1 / 2 : ℝ) ^ (3 : ℝ))) * ‖xCurr - xStar‖ ^ (2 : ℝ) := by
  obtain ⟨g, xStar, xCurr, xPrev, hgStar, hgBound, hxCurr, hxPrev,
    hwRatio, hwPrev, hlam3_pos, hlam3_lt, _, _, _⟩ := exists_adaptiveGammaStep_euclid2_witness
  have hxCurr_ball : xCurr ∈ Metric.closedBall xStar (1 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hxCurr
  have hxPrev_ball : xPrev ∈ Metric.closedBall xStar (1 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hxPrev
  have hw_eq : ∀ x, andersonResidual g x = g x - x := fun x ↦ andersonResidual_apply g x
  rw [hw_eq, hw_eq] at hwRatio hlam3_pos hlam3_lt
  rw [hw_eq] at hwPrev
  have hlam_eq :
      adaptiveGammaSafeguardingPow 3 (1 / 2) (g xCurr - xCurr) (g xPrev - xPrev)
        (gammaDepthOne (g xCurr - xCurr) (g xPrev - xPrev)) =
      adaptiveGammaPow 3 (1 / 2)
        (formNorm (innerₗ (EuclideanSpace ℝ (Fin 2))) (g xCurr - xCurr) /
          formNorm (innerₗ (EuclideanSpace ℝ (Fin 2))) (g xPrev - xPrev))
        (andersonOneWeight (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (g xCurr - xCurr) (g xPrev - xPrev)) := by
    rw [adaptiveGammaSafeguardingPow_def, gammaDepthOne_eq_andersonOneWeight,
      formNorm_innerₗ, formNorm_innerₗ]
  refine ⟨g, xStar, xCurr, xPrev, hgStar, hgBound, hxCurr_ball, hxPrev_ball,
    hwRatio, hwPrev, hlam_eq ▸ hlam3_pos, hlam_eq ▸ hlam3_lt, ?_, ?_⟩
  · exact theorem_generalized_nonsingular_case (by norm_num) zero_le_one
      (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
      hgBound hxCurr_ball hxPrev_ball hwPrev hwRatio
  · exact corollary_general_power_p (by norm_num) zero_le_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hgBound hxCurr_ball hxPrev_ball hwPrev hwRatio

end SuperlinearConvergence

end Papers.arxiv_2508_12513

end
