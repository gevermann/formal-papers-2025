module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Schaipp, Alexander Hägele, Adrien
   Taylor, Umut Simsekli, Francis Bach, "The Surprising Agreement Between Convex Optimization
   Theory and Learning-Rate Scheduling for Large Model Training", arXiv:2501.18965v2,
   https://arxiv.org/abs/2501.18965v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18965.Schedules

/-!
# Theoretical Suboptimality Bound Functionals, Optimal Base Learning-Rates, and Scaling Laws

This module formalizes the theoretical suboptimality bound functionals $\mathcal{T}_1$,
$\mathcal{T}_2$, $\gamma^\star$, $\Omega_t$, and $\Omega_t^{\mathrm{ablation}}$, their AM-GM
minimization and uniqueness on $(0, \infty)$, the constant-schedule closed forms, Section 5.2
multiplicative $(D, G)$-transfer invariance, and the Appendix B.5 surrogate curve minimizer and
Chinchilla scaling-law inversions from `arXiv:2501.18965v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_18965.termT1`, `Papers.arxiv_2501_18965.termT2`,
  `Papers.arxiv_2501_18965.optimalBaseLR`, `Papers.arxiv_2501_18965.omegaBound`,
  `Papers.arxiv_2501_18965.ablationOmegaBound`,
  `Papers.arxiv_2501_18965.ablationOptimalBaseLR`.
* `Papers.arxiv_2501_18965.isMinOn_omegaBound_optimalBaseLR`,
  `Papers.arxiv_2501_18965.eq_optimalBaseLR_of_isMinOn_omegaBound`,
  `Papers.arxiv_2501_18965.isMinOn_ablationOmegaBound_ablationOptimalBaseLR`,
  `Papers.arxiv_2501_18965.eq_ablationOptimalBaseLR_of_isMinOn_ablationOmegaBound`.
* `Papers.arxiv_2501_18965.termT1_constSchedule`,
  `Papers.arxiv_2501_18965.termT2_constSchedule`,
  `Papers.arxiv_2501_18965.two_mul_sqrt_termT1_termT2_constSchedule`.
* `Papers.arxiv_2501_18965.optimalBaseLR_const_eq_mul_unit`,
  `Papers.arxiv_2501_18965.optimalBaseLR_transfer_ratio_invariant`,
  `Papers.arxiv_2501_18965.log_optimalBaseLR_transfer_ratio_invariant`.
* `Papers.arxiv_2501_18965.surrogateFitCurve`, `Papers.arxiv_2501_18965.surrogateOptimalLR`,
  `Papers.arxiv_2501_18965.isMinOn_surrogateFitCurve_surrogateOptimalLR`,
  `Papers.arxiv_2501_18965.chinchillaLoss`, `Papers.arxiv_2501_18965.chinchillaTargetTokens`,
  `Papers.arxiv_2501_18965.chinchillaTargetParams`.

## Source correspondence

* Section 3 (`paper.tex:240-269`): `\eqref{eqn:def-T-terms}`, Corollary 3.3,
  `\eqref{eqn:convex-lipschitz-bound}`, `\eqref{eqn:def-omega}`.
* Section 3.2 (`paper.tex:316-325`): constant-schedule closed forms.
* Section 5.2 (`paper.tex:542-554`): multiplicative $(D, G)$-transfer invariance.
* Appendix A (`appendix.tex:28-44`): Theorem A.1 and
  `\eqref{eqn:omega-ablation}`.
* Appendix B.5 (`appendix.tex:195-231`): surrogate fitting curve and Chinchilla scaling-law
  inversions.
-/

public section

namespace Papers.arxiv_2501_18965

private lemma sum_Icc_pos_bf {w : ℕ → ℝ} {k T : ℕ} (hk : 1 ≤ k) (hkT : k ≤ T)
    (hw : ∀ t ∈ Finset.Icc 1 T, 0 < w t) : 0 < ∑ t ∈ Finset.Icc k T, w t := by
  refine Finset.sum_pos (fun t ht ↦ hw t ?_) (Finset.nonempty_Icc.mpr hkT)
  simp only [Finset.mem_Icc] at ht ⊢; exact ⟨le_trans hk ht.1, ht.2⟩

/-! ## Theoretical Suboptimality Bound Quantities -/

/-- The initial-distance term $\mathcal{T}_1(\eta_{1:T}, D, T) := \frac{D^2}{2 \sum_{t=1}^T \eta_t}$
in the convex last-iterate suboptimality bound. -/
noncomputable def termT1 (η : ℕ → ℝ) (D : ℝ) (T : ℕ) : ℝ :=
  (1 / (2 * ∑ t ∈ Finset.Icc 1 T, η t)) * D ^ 2
theorem termT1_def (η : ℕ → ℝ) (D : ℝ) (T : ℕ) :
    termT1 η D T = (1 / (2 * ∑ t ∈ Finset.Icc 1 T, η t)) * D ^ 2 := by rfl

/-- The gradient-variance and suffix-deviation term $\mathcal{T}_2(\eta_{1:T}, G_{1:T}, T)$ in the
convex last-iterate suboptimality bound. -/
noncomputable def termT2 (η G : ℕ → ℝ) (T : ℕ) : ℝ :=
  (1 / (2 * ∑ t ∈ Finset.Icc 1 T, η t)) * (∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (G t) ^ 2) +
    (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (T - 1), (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
      ((1 / ∑ t ∈ Finset.Icc k T, η t) * ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (G t) ^ 2)
theorem termT2_def (η G : ℕ → ℝ) (T : ℕ) :
    termT2 η G T =
      (1 / (2 * ∑ t ∈ Finset.Icc 1 T, η t)) * (∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (G t) ^ 2) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (T - 1), (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
          ((1 / ∑ t ∈ Finset.Icc k T, η t) * ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (G t) ^ 2) := by rfl

/-- The theoretically optimal base learning-rate $\gamma^\star = \sqrt{\mathcal{T}_1/\mathcal{T}_2}$
minimizing the last-iterate suboptimality upper bound at horizon $T$. -/
noncomputable def optimalBaseLR (η G : ℕ → ℝ) (D : ℝ) (T : ℕ) : ℝ :=
  Real.sqrt (termT1 η D T / termT2 η G T)
theorem optimalBaseLR_def (η G : ℕ → ℝ) (D : ℝ) (T : ℕ) :
    optimalBaseLR η G D T = Real.sqrt (termT1 η D T / termT2 η G T) := by rfl

/-- The last-iterate theoretical suboptimality upper bound curve
$\Omega_t = \mathcal{T}_1(\eta_{1:t}, D, t)/\gamma + \gamma\mathcal{T}_2(\eta_{1:t}, G_{1:t}, t)$ -/
noncomputable def omegaBound (η G : ℕ → ℝ) (D γ : ℝ) (t : ℕ) : ℝ :=
  termT1 η D t / γ + γ * termT2 η G t
theorem omegaBound_def (η G : ℕ → ℝ) (D γ : ℝ) (t : ℕ) :
    omegaBound η G D γ t = termT1 η D t / γ + γ * termT2 η G t := by rfl

/-- The ablation min-suboptimality upper bound curve $\Omega_t^{\mathrm{ablation}}$
from standard average- or best-iterate subgradient analysis. -/
noncomputable def ablationOmegaBound (η G : ℕ → ℝ) (D γ : ℝ) (t : ℕ) : ℝ :=
  (1 / (2 * γ * ∑ s ∈ Finset.Icc 1 t, η s)) *
    (D ^ 2 + γ ^ 2 * ∑ s ∈ Finset.Icc 1 t, (η s) ^ 2 * (G s) ^ 2)
theorem ablationOmegaBound_def (η G : ℕ → ℝ) (D γ : ℝ) (t : ℕ) :
    ablationOmegaBound η G D γ t =
      (1 / (2 * γ * ∑ s ∈ Finset.Icc 1 t, η s)) *
        (D ^ 2 + γ ^ 2 * ∑ s ∈ Finset.Icc 1 t, (η s) ^ 2 * (G s) ^ 2) := by rfl

/-- The optimal base learning-rate
$\gamma^\star_{\mathrm{ablation}} = D / \sqrt{\sum_{t=1}^T G_t^2 \eta_t^2}$
minimizing the standard minimum-suboptimality upper bound $\Omega_T^{\mathrm{ablation}}$. -/
noncomputable def ablationOptimalBaseLR (η G : ℕ → ℝ) (D : ℝ) (T : ℕ) : ℝ :=
  D / Real.sqrt (∑ t ∈ Finset.Icc 1 T, (G t) ^ 2 * (η t) ^ 2)
theorem ablationOptimalBaseLR_def (η G : ℕ → ℝ) (D : ℝ) (T : ℕ) :
    ablationOptimalBaseLR η G D T =
      D / Real.sqrt (∑ t ∈ Finset.Icc 1 T, (G t) ^ 2 * (η t) ^ 2) := by rfl

theorem termT1_nonneg {η : ℕ → ℝ} (D : ℝ) {T : ℕ}
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 ≤ η t) : 0 ≤ termT1 η D T := by
  rw [termT1_def]; have hsum : 0 ≤ ∑ t ∈ Finset.Icc 1 T, η t := Finset.sum_nonneg hη; positivity

theorem termT1_pos {η : ℕ → ℝ} {D : ℝ} {T : ℕ} (hT : 1 ≤ T) (hD : D ≠ 0)
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) : 0 < termT1 η D T := by
  rw [termT1_def]
  have hsum : 0 < ∑ t ∈ Finset.Icc 1 T, η t := sum_Icc_pos_bf le_rfl hT hη
  have hD2 : 0 < D ^ 2 := sq_pos_of_ne_zero hD; positivity

theorem termT2_nonneg {η G : ℕ → ℝ} {T : ℕ}
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 ≤ η t) : 0 ≤ termT2 η G T := by
  rw [termT2_def]
  have hsum1 : 0 ≤ ∑ t ∈ Finset.Icc 1 T, η t := Finset.sum_nonneg hη
  have hsum_sq1 : 0 ≤ ∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (G t) ^ 2 :=
    Finset.sum_nonneg (fun _ _ ↦ by positivity)
  have hsum2 : 0 ≤ ∑ k ∈ Finset.Icc 1 (T - 1), (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
      ((1 / ∑ t ∈ Finset.Icc k T, η t) * ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (G t) ^ 2) := by
    refine Finset.sum_nonneg (fun k hk ↦ ?_)
    simp only [Finset.mem_Icc] at hk
    have hηk : 0 ≤ η k := hη k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)
    have hSk1 : 0 ≤ ∑ t ∈ Finset.Icc (k + 1) T, η t := Finset.sum_nonneg (fun t ht ↦
      hη t (Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_Icc] at ht; omega,
        (Finset.mem_Icc.mp ht).2⟩))
    have hSk : 0 ≤ ∑ t ∈ Finset.Icc k T, η t := Finset.sum_nonneg (fun t ht ↦
      hη t (Finset.mem_Icc.mpr ⟨by simp only [Finset.mem_Icc] at ht; omega,
        (Finset.mem_Icc.mp ht).2⟩))
    have hSqk : 0 ≤ ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (G t) ^ 2 :=
      Finset.sum_nonneg (fun _ _ ↦ by positivity)
    positivity
  positivity

theorem termT2_pos {η G : ℕ → ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t)
    (hG : ∀ t ∈ Finset.Icc 1 T, 0 < G t) : 0 < termT2 η G T := by
  rw [termT2_def]
  have hsum1 : 0 < ∑ t ∈ Finset.Icc 1 T, η t := sum_Icc_pos_bf le_rfl hT hη
  have hsum_sq1 : 0 < ∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (G t) ^ 2 := by
    refine Finset.sum_pos (fun t ht ↦ ?_) (Finset.nonempty_Icc.mpr hT)
    have h1 := hη t ht; have h2 := hG t ht; positivity
  have hfirst : 0 < (1 / (2 * ∑ t ∈ Finset.Icc 1 T, η t)) *
      (∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (G t) ^ 2) := by positivity
  have hsecond : 0 ≤ (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (T - 1),
      (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
        ((1 / ∑ t ∈ Finset.Icc k T, η t) * ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (G t) ^ 2) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg (fun k hk ↦ ?_))
    simp only [Finset.mem_Icc] at hk
    have hηk : 0 < η k := hη k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)
    have hSk1 : 0 < ∑ t ∈ Finset.Icc (k + 1) T, η t := sum_Icc_pos_bf (by omega) (by omega) hη
    have hSk : 0 < ∑ t ∈ Finset.Icc k T, η t := sum_Icc_pos_bf hk.1 (by omega) hη
    have hSqk : 0 ≤ ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * (G t) ^ 2 :=
      Finset.sum_nonneg (fun _ _ ↦ by positivity)
    positivity
  linarith

theorem optimalBaseLR_pos {η G : ℕ → ℝ} {D : ℝ} {T : ℕ} (hT : 1 ≤ T) (hD : D ≠ 0)
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) (hG : ∀ t ∈ Finset.Icc 1 T, 0 < G t) :
    0 < optimalBaseLR η G D T := by
  rw [optimalBaseLR_def]
  exact Real.sqrt_pos.mpr (div_pos (termT1_pos hT hD hη) (termT2_pos hT hη hG))

private lemma am_gm_inv_linear_at_sqrt {A B : ℝ} (hA : 0 ≤ A) (hB : 0 < B) :
    A / Real.sqrt (A / B) + Real.sqrt (A / B) * B = 2 * Real.sqrt (A * B) := by
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · simp
  · have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
    have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt (le_of_lt hB)
    rw [Real.sqrt_div hA, Real.sqrt_mul hA]
    have hA_ne : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA_pos)
    have hB_ne : Real.sqrt B ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hB)
    field_simp [hA_ne, hB_ne]; nlinarith

private lemma am_gm_inv_linear_le {A B γ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hγ : 0 < γ) :
    2 * Real.sqrt (A * B) ≤ A / γ + γ * B := by
  have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
  have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
  rw [Real.sqrt_mul hA]
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  have hdiff : A / γ + γ * B - 2 * (Real.sqrt A * Real.sqrt B) =
      (Real.sqrt A - γ * Real.sqrt B) ^ 2 / γ := by field_simp [hγ_ne]; nlinarith
  linarith [div_nonneg (sq_nonneg (Real.sqrt A - γ * Real.sqrt B)) (le_of_lt hγ)]

private lemma am_gm_inv_linear_eq_iff {A B γ : ℝ} (hA : 0 < A) (hB : 0 < B) (hγ : 0 < γ) :
    A / γ + γ * B ≤ 2 * Real.sqrt (A * B) → γ = Real.sqrt (A / B) := by
  intro hle
  have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB.le
  have hsq_nonneg : 0 ≤ (Real.sqrt A - γ * Real.sqrt B) ^ 2 := sq_nonneg _
  have hdiff : (Real.sqrt A - γ * Real.sqrt B) ^ 2 / γ =
      A / γ + γ * B - 2 * (Real.sqrt A * Real.sqrt B) := by
    field_simp [hγ.ne']; nlinarith
  rw [Real.sqrt_mul hA.le] at hle
  have hdiv_nonpos : (Real.sqrt A - γ * Real.sqrt B) ^ 2 / γ ≤ 0 := by linarith
  have hsq_nonpos : (Real.sqrt A - γ * Real.sqrt B) ^ 2 ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_right hdiv_nonpos hγ.le
    rwa [div_mul_cancel₀ _ hγ.ne', zero_mul] at hmul
  have heq : Real.sqrt A = γ * Real.sqrt B :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_nonpos hsq_nonneg))
  have hB_ne : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
  rw [Real.sqrt_div hA.le]; exact eq_div_of_mul_eq hB_ne heq.symm

/-- Evaluating the suboptimality upper bound $\Omega_T$ at the optimal base learning-rate
$\gamma^\star = \sqrt{\mathcal{T}_1/\mathcal{T}_2}$ yields $2\sqrt{\mathcal{T}_1\mathcal{T}_2}$. -/
theorem omegaBound_at_optimalBaseLR {η G : ℕ → ℝ} (D : ℝ) {T : ℕ}
    (hT1 : 0 ≤ termT1 η D T) (hT2 : 0 < termT2 η G T) :
    omegaBound η G D (optimalBaseLR η G D T) T =
      2 * Real.sqrt (termT1 η D T * termT2 η G T) := by
  rw [omegaBound_def, optimalBaseLR_def]; exact am_gm_inv_linear_at_sqrt hT1 hT2

/-- For every positive base learning-rate $\gamma > 0$, the suboptimality bound $\Omega_T(\gamma)$
is at least $2 \sqrt{\mathcal{T}_1 \mathcal{T}_2}$, achieved at $\gamma = \gamma^\star$. -/
theorem omegaBound_ge_at_optimalBaseLR {η G : ℕ → ℝ} (D : ℝ) {γ : ℝ} {T : ℕ}
    (hT1 : 0 ≤ termT1 η D T) (hT2 : 0 ≤ termT2 η G T) (hγ : 0 < γ) :
    2 * Real.sqrt (termT1 η D T * termT2 η G T) ≤ omegaBound η G D γ T := by
  rw [omegaBound_def]; exact am_gm_inv_linear_le hT1 hT2 hγ

/-- `optimalBaseLR η G D T` minimizes `γ ↦ omegaBound η G D γ T` over $\gamma \in (0, \infty)$
(`paper.tex:255`). -/
theorem isMinOn_omegaBound_optimalBaseLR {η G : ℕ → ℝ} {D : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hD : D ≠ 0) (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t)
    (hG : ∀ t ∈ Finset.Icc 1 T, 0 < G t) :
    IsMinOn (fun γ ↦ omegaBound η G D γ T) (Set.Ioi 0) (optimalBaseLR η G D T) := by
  intro γ hγ
  have hT1 := termT1_pos hT hD hη; have hT2 := termT2_pos hT hη hG
  change omegaBound η G D (optimalBaseLR η G D T) T ≤ omegaBound η G D γ T
  rw [omegaBound_at_optimalBaseLR D hT1.le hT2]
  exact omegaBound_ge_at_optimalBaseLR D hT1.le hT2.le hγ

/-- Uniqueness of the minimizer `optimalBaseLR` of `omegaBound` on $(0, \infty)$. -/
theorem eq_optimalBaseLR_of_isMinOn_omegaBound {η G : ℕ → ℝ} {D γ : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hD : D ≠ 0) (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t)
    (hG : ∀ t ∈ Finset.Icc 1 T, 0 < G t) (hγ : 0 < γ)
    (hmin : IsMinOn (fun x ↦ omegaBound η G D x T) (Set.Ioi 0) γ) :
    γ = optimalBaseLR η G D T := by
  have hT1 := termT1_pos hT hD hη; have hT2 := termT2_pos hT hη hG
  have hopt_pos := optimalBaseLR_pos hT hD hη hG
  have hle : omegaBound η G D γ T ≤ omegaBound η G D (optimalBaseLR η G D T) T := hmin hopt_pos
  rw [omegaBound_at_optimalBaseLR D hT1.le hT2] at hle
  rw [omegaBound_def] at hle; rw [optimalBaseLR_def]
  exact am_gm_inv_linear_eq_iff hT1 hT2 hγ hle

/-- Monotonicity of `termT1` in the distance bound $0 \le D_1 \le D_2$ under a nonnegative schedule
$\eta$. -/
theorem termT1_mono_dist {η : ℕ → ℝ} {D₁ D₂ : ℝ} {T : ℕ}
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 ≤ η t) (hD₁ : 0 ≤ D₁) (hD : D₁ ≤ D₂) :
    termT1 η D₁ T ≤ termT1 η D₂ T := by
  rw [termT1_def, termT1_def]
  have hS : 0 ≤ ∑ t ∈ Finset.Icc 1 T, η t := Finset.sum_nonneg hη
  exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hD) (by positivity)

/-- Monotonicity of `omegaBound` in the distance bound $0 \le D_1 \le D_2$ for $\gamma > 0$. -/
theorem omegaBound_mono_dist {η : ℕ → ℝ} (G : ℕ → ℝ) {D₁ D₂ γ : ℝ} {T : ℕ}
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 ≤ η t) (hγ : 0 < γ) (hD₁ : 0 ≤ D₁) (hD : D₁ ≤ D₂) :
    omegaBound η G D₁ γ T ≤ omegaBound η G D₂ γ T := by
  rw [omegaBound_def, omegaBound_def]
  exact add_le_add_left (div_le_div_of_nonneg_right (termT1_mono_dist hη hD₁ hD) (le_of_lt hγ)) _

/-- Monotonicity of `ablationOmegaBound` in the distance bound $0 \le D_1 \le D_2$ for $\gamma > 0$
and nonnegative $\eta$. -/
theorem ablationOmegaBound_mono_dist {η : ℕ → ℝ} (G : ℕ → ℝ) {D₁ D₂ γ : ℝ} {T : ℕ}
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 ≤ η t) (hγ : 0 < γ) (hD₁ : 0 ≤ D₁) (hD : D₁ ≤ D₂) :
    ablationOmegaBound η G D₁ γ T ≤ ablationOmegaBound η G D₂ γ T := by
  rw [ablationOmegaBound_def, ablationOmegaBound_def]
  have hS : 0 ≤ ∑ s ∈ Finset.Icc 1 T, η s := Finset.sum_nonneg hη
  exact mul_le_mul_of_nonneg_left (add_le_add_left (sq_le_sq' (by linarith) hD) _) (by positivity)

/-- The ablation min-suboptimality bound $\Omega_t^{\mathrm{ablation}}$ never exceeds the
last-iterate bound $\Omega_t$ when the schedule is positive. -/
theorem ablationOmegaBound_le_omegaBound {η G : ℕ → ℝ} (D : ℝ) {γ : ℝ} {t : ℕ}
    (hT : 1 ≤ t) (hγ : 0 < γ) (hη : ∀ s ∈ Finset.Icc 1 t, 0 < η s) :
    ablationOmegaBound η G D γ t ≤ omegaBound η G D γ t := by
  rw [ablationOmegaBound_def, omegaBound_def, termT1_def, termT2_def]
  have hsum_ne : (∑ s ∈ Finset.Icc 1 t, η s) ≠ 0 := ne_of_gt (sum_Icc_pos_bf le_rfl hT hη)
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  have h_eq : (1 / (2 * γ * ∑ s ∈ Finset.Icc 1 t, η s)) *
      (D ^ 2 + γ ^ 2 * ∑ s ∈ Finset.Icc 1 t, (η s) ^ 2 * (G s) ^ 2) =
    (1 / (2 * ∑ s ∈ Finset.Icc 1 t, η s)) * D ^ 2 / γ +
      γ * ((1 / (2 * ∑ s ∈ Finset.Icc 1 t, η s)) *
        ∑ s ∈ Finset.Icc 1 t, (η s) ^ 2 * (G s) ^ 2) := by field_simp [hsum_ne, hγ_ne]
  rw [h_eq]
  have h_extra : 0 ≤ (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 (t - 1),
      (η k / ∑ s ∈ Finset.Icc (k + 1) t, η s) *
        ((1 / ∑ s ∈ Finset.Icc k t, η s) * ∑ s ∈ Finset.Icc k t, (η s) ^ 2 * (G s) ^ 2) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg (fun k hk ↦ ?_))
    simp only [Finset.mem_Icc] at hk
    have hηk : 0 < η k := hη k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)
    have hSk1 : 0 < ∑ s ∈ Finset.Icc (k + 1) t, η s := sum_Icc_pos_bf (by omega) (by omega) hη
    have hSk : 0 < ∑ s ∈ Finset.Icc k t, η s := sum_Icc_pos_bf hk.1 (by omega) hη
    have hSqk : 0 ≤ ∑ s ∈ Finset.Icc k t, (η s) ^ 2 * (G s) ^ 2 :=
      Finset.sum_nonneg (fun _ _ ↦ by positivity)
    positivity
  linarith [mul_nonneg (le_of_lt hγ) h_extra]

private lemma sum_Icc_G_sq_eta_sq_pos (η G : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T)
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) (hG : ∀ t ∈ Finset.Icc 1 T, 0 < G t) :
    0 < ∑ t ∈ Finset.Icc 1 T, (G t) ^ 2 * (η t) ^ 2 := by
  refine Finset.sum_pos (fun t ht ↦ ?_) (Finset.nonempty_Icc.mpr hT)
  have h1 := hη t ht; have h2 := hG t ht; positivity

private lemma sum_Icc_eta_sq_G_sq_eq (η G : ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * (G t) ^ 2) =
      ∑ t ∈ Finset.Icc 1 T, (G t) ^ 2 * (η t) ^ 2 :=
  Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)

/-- Strict positivity of `ablationOptimalBaseLR` for $T \ge 1$, $D > 0$, $\eta_t > 0$, and
$G_t > 0$. -/
theorem ablationOptimalBaseLR_pos {η G : ℕ → ℝ} {D : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hD : 0 < D)
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) (hG : ∀ t ∈ Finset.Icc 1 T, 0 < G t) :
    0 < ablationOptimalBaseLR η G D T := by
  rw [ablationOptimalBaseLR_def]
  exact div_pos hD (Real.sqrt_pos.mpr (sum_Icc_G_sq_eta_sq_pos η G hT hη hG))

private lemma ablation_at_opt_aux {D S₁ S₂ : ℝ} (hD : D ≠ 0) (hS₁ : S₁ ≠ 0) (hS₂ : 0 < S₂) :
    (1 / (2 * (D / Real.sqrt S₂) * S₁)) * (D ^ 2 + (D / Real.sqrt S₂) ^ 2 * S₂) =
      (D * Real.sqrt S₂) / S₁ := by
  have hsq : Real.sqrt S₂ ^ 2 = S₂ := Real.sq_sqrt hS₂.le
  field_simp [hD, hS₁, (Real.sqrt_pos.mpr hS₂).ne']; nlinarith

private lemma ablation_ge_aux {D γ S₁ S₂ : ℝ} (hγ : 0 < γ) (hS₁ : 0 < S₁) (hS₂ : 0 ≤ S₂) :
    (D * Real.sqrt S₂) / S₁ ≤ (1 / (2 * γ * S₁)) * (D ^ 2 + γ ^ 2 * S₂) := by
  have hsq : Real.sqrt S₂ ^ 2 = S₂ := Real.sq_sqrt hS₂
  have hdiff : (1 / (2 * γ * S₁)) * (D ^ 2 + γ ^ 2 * S₂) - (D * Real.sqrt S₂) / S₁ =
      (D - γ * Real.sqrt S₂) ^ 2 / (2 * γ * S₁) := by
    field_simp [hγ.ne', hS₁.ne']; nlinarith
  linarith [div_nonneg (sq_nonneg (D - γ * Real.sqrt S₂)) (by positivity : 0 ≤ 2 * γ * S₁)]

private lemma ablation_eq_of_le_aux {D γ S₁ S₂ : ℝ} (hγ : 0 < γ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂)
    (hle : (1 / (2 * γ * S₁)) * (D ^ 2 + γ ^ 2 * S₂) ≤ (D * Real.sqrt S₂) / S₁) :
    γ = D / Real.sqrt S₂ := by
  have hsq : Real.sqrt S₂ ^ 2 = S₂ := Real.sq_sqrt hS₂.le
  have hdiff : (D - γ * Real.sqrt S₂) ^ 2 / (2 * γ * S₁) =
      (1 / (2 * γ * S₁)) * (D ^ 2 + γ ^ 2 * S₂) - (D * Real.sqrt S₂) / S₁ := by
    field_simp [hγ.ne', hS₁.ne']; nlinarith
  have hdiv_nonpos : (D - γ * Real.sqrt S₂) ^ 2 / (2 * γ * S₁) ≤ 0 := by linarith
  have hsq_nonpos : (D - γ * Real.sqrt S₂) ^ 2 ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_right hdiv_nonpos (by positivity : 0 ≤ 2 * γ * S₁)
    rwa [div_mul_cancel₀ _ (by positivity), zero_mul] at hmul
  have heq := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_nonpos (sq_nonneg _)))
  exact eq_div_of_mul_eq (Real.sqrt_pos.mpr hS₂).ne' heq.symm

/-- Evaluating the ablation bound $\Omega_T^{\mathrm{ablation}}$ at
$\gamma^\star_{\mathrm{ablation}} = D / \sqrt{\sum_{t=1}^T G_t^2 \eta_t^2}$ yields
$D \sqrt{\sum_{t=1}^T G_t^2 \eta_t^2} / \sum_{t=1}^T \eta_t$. -/
theorem ablationOmegaBound_at_ablationOptimalBaseLR {η G : ℕ → ℝ} {D : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hD : 0 < D)
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) (hG : ∀ t ∈ Finset.Icc 1 T, 0 < G t) :
    ablationOmegaBound η G D (ablationOptimalBaseLR η G D T) T =
      (D * Real.sqrt (∑ t ∈ Finset.Icc 1 T, (G t) ^ 2 * (η t) ^ 2)) /
        (∑ t ∈ Finset.Icc 1 T, η t) := by
  rw [ablationOmegaBound_def, ablationOptimalBaseLR_def, sum_Icc_eta_sq_G_sq_eq η G T]
  exact ablation_at_opt_aux hD.ne' (sum_Icc_pos_bf le_rfl hT hη).ne'
    (sum_Icc_G_sq_eta_sq_pos η G hT hη hG)

/-- For every $\gamma > 0$, the ablation bound $\Omega_T^{\mathrm{ablation}}(\gamma)$ is bounded
below by its value at $\gamma^\star_{\mathrm{ablation}}$. -/
theorem ablationOmegaBound_ge_at_ablationOptimalBaseLR {η G : ℕ → ℝ} {D γ : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hD : 0 < D) (hγ : 0 < γ)
    (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t) (hG : ∀ t ∈ Finset.Icc 1 T, 0 < G t) :
    ablationOmegaBound η G D (ablationOptimalBaseLR η G D T) T ≤
      ablationOmegaBound η G D γ T := by
  rw [ablationOmegaBound_at_ablationOptimalBaseLR hT hD hη hG, ablationOmegaBound_def,
    sum_Icc_eta_sq_G_sq_eq η G T]
  exact ablation_ge_aux hγ (sum_Icc_pos_bf le_rfl hT hη)
    (sum_Icc_G_sq_eta_sq_pos η G hT hη hG).le

/-- `ablationOptimalBaseLR η G D T` minimizes `γ ↦ ablationOmegaBound η G D γ T` over
$\gamma \in (0, \infty)$ (`appendix.tex:34`). -/
theorem isMinOn_ablationOmegaBound_ablationOptimalBaseLR {η G : ℕ → ℝ} {D : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hD : 0 < D) (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t)
    (hG : ∀ t ∈ Finset.Icc 1 T, 0 < G t) :
    IsMinOn (fun γ ↦ ablationOmegaBound η G D γ T) (Set.Ioi 0) (ablationOptimalBaseLR η G D T) :=
  fun _ hγ ↦ ablationOmegaBound_ge_at_ablationOptimalBaseLR hT hD hγ hη hG

/-- Uniqueness of the minimizer `ablationOptimalBaseLR` of `ablationOmegaBound` on $(0, \infty)$. -/
theorem eq_ablationOptimalBaseLR_of_isMinOn_ablationOmegaBound {η G : ℕ → ℝ} {D γ : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hD : 0 < D) (hγ : 0 < γ) (hη : ∀ t ∈ Finset.Icc 1 T, 0 < η t)
    (hG : ∀ t ∈ Finset.Icc 1 T, 0 < G t)
    (hmin : IsMinOn (fun x ↦ ablationOmegaBound η G D x T) (Set.Ioi 0) γ) :
    γ = ablationOptimalBaseLR η G D T := by
  have hle : ablationOmegaBound η G D γ T ≤
      ablationOmegaBound η G D (ablationOptimalBaseLR η G D T) T :=
    hmin (ablationOptimalBaseLR_pos hT hD hη hG)
  rw [ablationOmegaBound_at_ablationOptimalBaseLR hT hD hη hG, ablationOmegaBound_def,
    sum_Icc_eta_sq_G_sq_eq η G T] at hle
  rw [ablationOptimalBaseLR_def]
  exact ablation_eq_of_le_aux hγ (sum_Icc_pos_bf le_rfl hT hη)
    (sum_Icc_G_sq_eta_sq_pos η G hT hη hG) hle

/-! ## Constant-Schedule Closed Forms -/

/-- Exact closed form $\mathcal{T}_1(\eta_{1:T}, D, T) = \frac{D^2}{2 T}$ for the constant schedule
$\eta_t = 1$. -/
theorem termT1_constSchedule {T : ℕ} (hT : 1 ≤ T) (D : ℝ) :
    termT1 constSchedule D T = D ^ 2 / (2 * (T : ℝ)) := by
  rw [termT1_def, sum_Icc_constSchedule (by omega)]; push_cast; ring

private lemma sum_Icc_inv_sub_eq_realHarmonic (T : ℕ) :
    (∑ k ∈ Finset.Icc 1 (T - 1), (1 / ((T : ℝ) - (k : ℝ)))) = realHarmonic (T - 1) := by
  rw [realHarmonic_eq_sum_Icc (T - 1)]
  refine Finset.sum_bij (fun k _ ↦ T - k) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k₁ hk₁ k₂ hk₂ _; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
  · intro s hs; simp only [Finset.mem_Icc] at hs
    exact ⟨T - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk; simp only [Finset.mem_Icc] at hk; rw [Nat.cast_sub (by omega)]

/-- Exact closed form $\mathcal{T}_2(\eta_{1:T}, G, T) = \frac{G^2}{2}(1 + H_{T-1})$ for the
constant schedule $\eta_t = 1$ with constant gradient norm bound $G_t = G$. -/
theorem termT2_constSchedule {T : ℕ} (hT : 1 ≤ T) (G : ℝ) :
    termT2 constSchedule (fun _ ↦ G) T = G ^ 2 / 2 * (1 + realHarmonic (T - 1)) := by
  rw [termT2_def]
  have hsum1 : (∑ t ∈ Finset.Icc 1 T, constSchedule t) = (T : ℝ) := by
    rw [sum_Icc_constSchedule (by omega)]; push_cast; ring
  have hsum_sq1 : (∑ t ∈ Finset.Icc 1 T, (constSchedule t) ^ 2 * G ^ 2) = (T : ℝ) * G ^ 2 := by
    simp only [constSchedule_apply, one_pow, one_mul, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_first : (1 / (2 * ∑ t ∈ Finset.Icc 1 T, constSchedule t)) *
      (∑ t ∈ Finset.Icc 1 T, (constSchedule t) ^ 2 * G ^ 2) = G ^ 2 / 2 := by
    rw [hsum1, hsum_sq1]; field_simp [hT_ne]
  have h_inner : (∑ k ∈ Finset.Icc 1 (T - 1), (constSchedule k / ∑ t ∈ Finset.Icc (k + 1) T,
      constSchedule t) * ((1 / ∑ t ∈ Finset.Icc k T, constSchedule t) *
        ∑ t ∈ Finset.Icc k T, (constSchedule t) ^ 2 * G ^ 2)) = G ^ 2 * realHarmonic (T - 1) := by
    have hcongr : ∀ k ∈ Finset.Icc 1 (T - 1), (constSchedule k / ∑ t ∈ Finset.Icc (k + 1) T,
        constSchedule t) * ((1 / ∑ t ∈ Finset.Icc k T, constSchedule t) *
          ∑ t ∈ Finset.Icc k T, (constSchedule t) ^ 2 * G ^ 2) =
        G ^ 2 * (1 / ((T : ℝ) - (k : ℝ))) := by
      intro k hk; simp only [Finset.mem_Icc] at hk
      have h1 : (∑ t ∈ Finset.Icc (k + 1) T, constSchedule t) = (T : ℝ) - (k : ℝ) := by
        rw [sum_Icc_constSchedule (by omega)]; push_cast; ring
      have h2 : (∑ t ∈ Finset.Icc k T, constSchedule t) = (T : ℝ) + 1 - (k : ℝ) :=
        sum_Icc_constSchedule (by omega)
      have h3 : (∑ t ∈ Finset.Icc k T, (constSchedule t) ^ 2 * G ^ 2) =
          ((T : ℝ) + 1 - (k : ℝ)) * G ^ 2 := by
        have hconst : ∀ t ∈ Finset.Icc k T, (constSchedule t) ^ 2 * G ^ 2 =
            constSchedule t * G ^ 2 := fun _ _ ↦ by simp
        rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, h2]
      rw [h1, h2, h3, constSchedule_apply]
      have hk_le : (k : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr (by omega)
      field_simp [show (T : ℝ) + 1 - (k : ℝ) ≠ 0 by linarith]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sum_Icc_inv_sub_eq_realHarmonic]
  rw [h_first, h_inner]; ring

/-- Exact closed form $2\sqrt{\mathcal{T}_1\mathcal{T}_2} = (D G / \sqrt{T})\sqrt{1 + H_{T-1}}$
for the constant schedule $\eta_t = 1$ with constant gradient bound $G_t = G \ge 0$, $D \ge 0$. -/
theorem two_mul_sqrt_termT1_termT2_constSchedule {T : ℕ} (hT : 1 ≤ T)
    {D G : ℝ} (hD : 0 ≤ D) (hG : 0 ≤ G) :
    2 * Real.sqrt (termT1 constSchedule D T * termT2 constSchedule (fun _ ↦ G) T) =
      D * G / Real.sqrt (T : ℝ) * Real.sqrt (1 + realHarmonic (T - 1)) := by
  rw [termT1_constSchedule hT D, termT2_constSchedule hT G]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_prod : D ^ 2 / (2 * (T : ℝ)) * (G ^ 2 / 2 * (1 + realHarmonic (T - 1))) =
      ((D * G) ^ 2 / (4 * (T : ℝ))) * (1 + realHarmonic (T - 1)) := by ring
  rw [h_prod, Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg (D * G)),
    Real.sqrt_sq (mul_nonneg hD hG), Real.sqrt_mul (by norm_num)]
  have hsqrt4 : Real.sqrt 4 = (2 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]; field_simp [ne_of_gt (Real.sqrt_pos.mpr hT_pos)]

/-! ## Section 5.2 Learning-Rate Transfer Across Schedules -/

/-- Multiplicative scaling of $\mathcal{T}_1$ with respect to the initial distance $D$:
$\mathcal{T}_1(\eta_{1:T}, D, T) = D^2 \mathcal{T}_1(\eta_{1:T}, 1, T)$. -/
theorem termT1_eq_mul_unit (η : ℕ → ℝ) (D : ℝ) (T : ℕ) :
    termT1 η D T = D ^ 2 * termT1 η 1 T := by simp only [termT1_def]; ring

/-- Multiplicative scaling of $\mathcal{T}_2$ with respect to a constant gradient norm bound $G$:
$\mathcal{T}_2(\eta_{1:T}, G, T) = G^2 \mathcal{T}_2(\eta_{1:T}, 1, T)$. -/
theorem termT2_const_eq_mul_unit (η : ℕ → ℝ) (G : ℝ) (T : ℕ) :
    termT2 η (fun _ ↦ G) T = G ^ 2 * termT2 η (fun _ ↦ 1) T := by
  simp only [termT2_def, one_pow, mul_one]
  have h1 : (∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 * G ^ 2) =
      G ^ 2 * ∑ t ∈ Finset.Icc 1 T, (η t) ^ 2 := by rw [← Finset.sum_mul]; ring
  have h2 : (∑ k ∈ Finset.Icc 1 (T - 1), (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
      ((1 / ∑ t ∈ Finset.Icc k T, η t) * ∑ t ∈ Finset.Icc k T, (η t) ^ 2 * G ^ 2)) =
    G ^ 2 * ∑ k ∈ Finset.Icc 1 (T - 1), (η k / ∑ t ∈ Finset.Icc (k + 1) T, η t) *
      ((1 / ∑ t ∈ Finset.Icc k T, η t) * ∑ t ∈ Finset.Icc k T, (η t) ^ 2) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ ↦ ?_); rw [← Finset.sum_mul]; ring
  rw [h1, h2]; ring

/-- When $G_t = G > 0$ is constant and $D \ge 0$, the dependence of the optimal base learning-rate
$\gamma^\star$ on $D$ and $G$ factors out multiplicatively:
$\gamma^\star(\eta, G, D, T) = \frac{D}{G} \gamma^\star(\eta, 1, 1, T)$. -/
theorem optimalBaseLR_const_eq_mul_unit (η : ℕ → ℝ) {D G : ℝ} (hD : 0 ≤ D) (hG : 0 < G) (T : ℕ) :
    optimalBaseLR η (fun _ ↦ G) D T = (D / G) * optimalBaseLR η (fun _ ↦ 1) 1 T := by
  rw [optimalBaseLR_def, optimalBaseLR_def, termT1_eq_mul_unit, termT2_const_eq_mul_unit]
  have h_div : (D ^ 2 * termT1 η 1 T) / (G ^ 2 * termT2 η (fun _ ↦ 1) T) =
      (D / G) ^ 2 * (termT1 η 1 T / termT2 η (fun _ ↦ 1) T) := by ring
  rw [h_div, Real.sqrt_mul (sq_nonneg (D / G)), Real.sqrt_sq (div_nonneg hD (le_of_lt hG))]

/-- Schedule-transfer invariance: the ratio of optimal base learning-rates between any two
schedules $\eta_1$ and $\eta_2$ under constant $G > 0$ and $D > 0$ equals the unit ratio. -/
theorem optimalBaseLR_transfer_ratio_invariant (η₁ η₂ : ℕ → ℝ) {D G : ℝ}
    (hD : 0 < D) (hG : 0 < G) (T : ℕ) :
    optimalBaseLR η₁ (fun _ ↦ G) D T / optimalBaseLR η₂ (fun _ ↦ G) D T =
      optimalBaseLR η₁ (fun _ ↦ 1) 1 T / optimalBaseLR η₂ (fun _ ↦ 1) 1 T := by
  rw [optimalBaseLR_const_eq_mul_unit η₁ (le_of_lt hD) hG T,
    optimalBaseLR_const_eq_mul_unit η₂ (le_of_lt hD) hG T]
  exact mul_div_mul_left _ _ (ne_of_gt (div_pos hD hG))

/-- Logarithmic schedule-transfer invariance: $\ln(\gamma^\star(\eta_1) / \gamma^\star(\eta_2))$
under constant gradient bound $G_t = G > 0$ and distance $D > 0$ is independent of $(D, G)$. -/
theorem log_optimalBaseLR_transfer_ratio_invariant (η₁ η₂ : ℕ → ℝ) {D G : ℝ}
    (hD : 0 < D) (hG : 0 < G) (T : ℕ) :
    Real.log (optimalBaseLR η₁ (fun _ ↦ G) D T / optimalBaseLR η₂ (fun _ ↦ G) D T) =
      Real.log (optimalBaseLR η₁ (fun _ ↦ 1) 1 T / optimalBaseLR η₂ (fun _ ↦ 1) 1 T) := by
  rw [optimalBaseLR_transfer_ratio_invariant η₁ η₂ hD hG T]

/-! ## Appendix B.5 Empirical Fitting Curve & Chinchilla Scaling Law Inversions -/

/-- The parametric surrogate curve $h_c(\gamma) = \frac{A_c}{\gamma} + B_c \gamma + C_c$ used to
fit empirical validation loss as a function of the base learning-rate $\gamma > 0$. -/
noncomputable def surrogateFitCurve (A B C γ : ℝ) : ℝ := A / γ + B * γ + C
theorem surrogateFitCurve_def (A B C γ : ℝ) :
    surrogateFitCurve A B C γ = A / γ + B * γ + C := by rfl

/-- The optimal base learning-rate $\gamma^\star_c = \sqrt{A_c / B_c}$ minimizing the empirical
surrogate curve $h_c(\gamma)$ over $\gamma > 0$. -/
noncomputable def surrogateOptimalLR (A B : ℝ) : ℝ := Real.sqrt (A / B)
theorem surrogateOptimalLR_def (A B : ℝ) : surrogateOptimalLR A B = Real.sqrt (A / B) := by rfl
theorem surrogateOptimalLR_pos {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    0 < surrogateOptimalLR A B := Real.sqrt_pos.mpr (div_pos hA hB)

/-- Evaluating the empirical surrogate curve $h_c$ at $\gamma^\star_c = \sqrt{A / B}$ yields its
minimum value $2 \sqrt{A B} + C$. -/
theorem surrogateFitCurve_at_optimal {A B : ℝ} (C : ℝ) (hA : 0 ≤ A) (hB : 0 < B) :
    surrogateFitCurve A B C (surrogateOptimalLR A B) = 2 * Real.sqrt (A * B) + C := by
  rw [surrogateFitCurve_def, surrogateOptimalLR_def]; linarith [am_gm_inv_linear_at_sqrt hA hB]

/-- For every $\gamma > 0$, the empirical surrogate curve $h_c(\gamma)$ is bounded below by its
value at $\gamma^\star_c = \sqrt{A / B}$. -/
theorem surrogateFitCurve_ge_at_optimal {A B : ℝ} (C : ℝ) {γ : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hγ : 0 < γ) :
    surrogateFitCurve A B C (surrogateOptimalLR A B) ≤ surrogateFitCurve A B C γ := by
  rw [surrogateFitCurve_at_optimal C hA hB, surrogateFitCurve_def]
  linarith [am_gm_inv_linear_le hA (le_of_lt hB) hγ]

/-- `surrogateOptimalLR A B` minimizes `γ ↦ surrogateFitCurve A B C γ` on $(0, \infty)$
(`appendix.tex:197-200`). -/
theorem isMinOn_surrogateFitCurve_surrogateOptimalLR {A B : ℝ} (C : ℝ) (hA : 0 ≤ A) (hB : 0 < B) :
    IsMinOn (fun γ ↦ surrogateFitCurve A B C γ) (Set.Ioi 0) (surrogateOptimalLR A B) :=
  fun _ hγ ↦ surrogateFitCurve_ge_at_optimal C hA hB hγ

/-- Uniqueness of the surrogate minimizer `surrogateOptimalLR A B` when $A, B > 0$. -/
theorem eq_surrogateOptimalLR_of_isMinOn_surrogateFitCurve {A B : ℝ} (C : ℝ) {γ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hγ : 0 < γ)
    (hmin : IsMinOn (fun x ↦ surrogateFitCurve A B C x) (Set.Ioi 0) γ) :
    γ = surrogateOptimalLR A B := by
  have hle : surrogateFitCurve A B C γ ≤ surrogateFitCurve A B C (surrogateOptimalLR A B) :=
    hmin (surrogateOptimalLR_pos hA hB)
  rw [surrogateFitCurve_at_optimal C hA.le hB, surrogateFitCurve_def] at hle
  rw [surrogateOptimalLR_def]
  exact am_gm_inv_linear_eq_iff hA hB hγ (by linarith)

/-- The Chinchilla scaling law $L(N, D) = E + \frac{A}{N^\alpha} + \frac{B}{D^\beta}$ modeling
validation loss as a function of model parameter count $N$ and training tokens $D$. -/
noncomputable def chinchillaLoss (E A B α β N D : ℝ) : ℝ := E + A / (N ^ α) + B / (D ^ β)
theorem chinchillaLoss_def (E A B α β N D : ℝ) :
    chinchillaLoss E A B α β N D = E + A / (N ^ α) + B / (D ^ β) := by rfl

/-- Loss reduction $L(N_1, D_1) - L(N_2, D_2)$ under the Chinchilla scaling law between two
parameter-token budgets $(N_1, D_1)$ and $(N_2, D_2)$. -/
theorem chinchillaLoss_sub (E A B α β N₁ D₁ N₂ D₂ : ℝ) :
    chinchillaLoss E A B α β N₁ D₁ - chinchillaLoss E A B α β N₂ D₂ =
      A * (1 / (N₁ ^ α) - 1 / (N₂ ^ α)) + B * (1 / (D₁ ^ β) - 1 / (D₂ ^ β)) := by
  simp only [chinchillaLoss_def]; ring

/-- Target training token count $D_2 = (1 / D_1^\beta - \delta / B)^{-1/\beta}$
needed to achieve a loss reduction of $\delta$ at fixed model size $N_1 = N_2$. -/
noncomputable def chinchillaTargetTokens (B β D₁ δ : ℝ) : ℝ := (1 / (D₁ ^ β) - δ / B) ^ (-1 / β)
theorem chinchillaTargetTokens_def (B β D₁ δ : ℝ) :
    chinchillaTargetTokens B β D₁ δ = (1 / (D₁ ^ β) - δ / B) ^ (-1 / β) := by rfl

/-- Target model parameter count $N_2 = (1 / N_1^\alpha - \delta / A)^{-1/\alpha}$
needed to achieve a loss reduction of $\delta$ at fixed token budget $D_1 = D_2$. -/
noncomputable def chinchillaTargetParams (A α N₁ δ : ℝ) : ℝ := (1 / (N₁ ^ α) - δ / A) ^ (-1 / α)
theorem chinchillaTargetParams_def (A α N₁ δ : ℝ) :
    chinchillaTargetParams A α N₁ δ = (1 / (N₁ ^ α) - δ / A) ^ (-1 / α) := by rfl

/-- Chinchilla scaling-law inversion (Case 1, fixed parameter count $N_1 = N_2$): training for
$D_2 = (1 / D_1^\beta - \delta / B)^{-1/\beta}$ gives $L(N_1, D_1) - L(N_1, D_2) = \delta$. -/
theorem chinchillaLoss_sub_targetTokens (E A : ℝ) {B : ℝ} (α : ℝ) {β : ℝ} (N₁ D₁ δ : ℝ)
    (hB : B ≠ 0) (hβ : β ≠ 0) (hbase : 0 < 1 / (D₁ ^ β) - δ / B) :
    chinchillaLoss E A B α β N₁ D₁ -
      chinchillaLoss E A B α β N₁ (chinchillaTargetTokens B β D₁ δ) = δ := by
  rw [chinchillaLoss_sub, sub_self, mul_zero, zero_add, chinchillaTargetTokens_def]
  have hrpow : ((1 / (D₁ ^ β) - δ / B) ^ (-1 / β)) ^ β = (1 / (D₁ ^ β) - δ / B) ^ (-1 : ℝ) := by
    rw [← Real.rpow_mul (le_of_lt hbase), div_mul_cancel₀ (-1) hβ]
  rw [hrpow, Real.rpow_neg_one]; simp only [one_div, inv_inv]; field_simp [hB]; ring

/-- Chinchilla scaling-law inversion (Case 2, fixed token budget $D_1 = D_2$): scaling to
$N_2 = (1 / N_1^\alpha - \delta / A)^{-1/\alpha}$ gives $L(N_1, D_1) - L(N_2, D_1) = \delta$. -/
theorem chinchillaLoss_sub_targetParams (E : ℝ) {A : ℝ} (B : ℝ) {α : ℝ} (β N₁ D₁ δ : ℝ)
    (hA : A ≠ 0) (hα : α ≠ 0) (hbase : 0 < 1 / (N₁ ^ α) - δ / A) :
    chinchillaLoss E A B α β N₁ D₁ -
      chinchillaLoss E A B α β (chinchillaTargetParams A α N₁ δ) D₁ = δ := by
  rw [chinchillaLoss_sub, sub_self, mul_zero, add_zero, chinchillaTargetParams_def]
  have hrpow : ((1 / (N₁ ^ α) - δ / A) ^ (-1 / α)) ^ α = (1 / (N₁ ^ α) - δ / A) ^ (-1 : ℝ) := by
    rw [← Real.rpow_mul (le_of_lt hbase), div_mul_cancel₀ (-1) hα]
  rw [hrpow, Real.rpow_neg_one]; simp only [one_div, inv_inv]; field_simp [hA]; ring

end Papers.arxiv_2501_18965
