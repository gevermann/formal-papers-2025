module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anh Duc Nguyen, Ilia Markov, Frank
   Zhengqing Wu, Ali Ramezani-Kebrya, Kimon Antonakopoulos, Dan Alistarh, Volkan Cevher,
   "Layer-wise Quantization for Quantized Optimistic Dual Averaging", arXiv:2505.14371 (v1),
   https://arxiv.org/abs/2505.14371v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14371.SequentialExecution

/-!
# End-to-End Stochastic General Convergence Guarantees and Errata Counterexamples

End-to-end stochastic convergence formalization on `RunHistory` and `NodeBatch` for
`arXiv:2505.14371v1` (*Layer-wise Quantization for Quantized Optimistic Dual Averaging*) without
almost sure dual-vector boundedness: Hilbert-projected $\mathcal{O}(1 / \sqrt{T K})$ convergence
under absolute noise, unconditional $\mathcal{O}(1 / T)$ / $\mathcal{O}(1 / (T K))$ fast
convergence under relative noise and $\beta$-cocoercivity, heterogeneous multi-stage theorems, and
concrete counterexamples on $\mathbb{R}$ and $\mathbb{R}^2$ for the source discrepancies.

## Main declarations

- **Absolute-noise convergence**:
  `Papers.arxiv_2505_14371.proj_oda_template_localized`,
  `Papers.arxiv_2505_14371.them_abs_noise_convergence_general_uncompressed`,
  `Papers.arxiv_2505_14371.them_abs_noise_convergence_general`,
  `Papers.arxiv_2505_14371.them_abs_noise_convergence_general_avgQuantVar`.
- **Relative-noise fast convergence**:
  `Papers.arxiv_2505_14371.them_rel_noise_convergence_general_uncompressed`,
  `Papers.arxiv_2505_14371.them_rel_noise_convergence_general_uncompressed_mem`,
  `Papers.arxiv_2505_14371.them_rel_noise_convergence_general`,
  `Papers.arxiv_2505_14371.them_rel_noise_convergence_general_multistage`.
- **Source discrepancy counterexamples**:
  `Papers.arxiv_2505_14371.errata_abs_noise_zero_numerator_counterexample`,
  `Papers.arxiv_2505_14371.errata_rel_noise_zero_numerator_counterexample`,
  `Papers.arxiv_2505_14371.errata_lipschitz_obs_iterate_excursion_counterexample`,
  `Papers.arxiv_2505_14371.errata_rel_noise_unscaled_stepsize_counterexample`,
  `Papers.arxiv_2505_14371.errata_rel_noise_inv_stepsize_lower_counterexample`,
  `Papers.arxiv_2505_14371.errata_avgSqrtQuantVar_lt_sqrt_avgQuantVar_counterexample`,
  `Papers.arxiv_2505_14371.errata_rel_noise_avgQuantVar_vs_step_sup_counterexample`.

## Source correspondence

- `guarantees.tex`: `\label{sec:algorithm_complexity}`,
  `\label{them:rel_noise_convergence_general}`.
- `appendix.tex`: `\label{sec:abs_noise_gen}`, `\label{eq:Inq2}`.

## Formalization notes

- `arXiv:2505.14371v1`, `guarantees.tex`, `\label{them:abs_noise_convergence_general}` (lines 73-75)
  and `\label{them:rel_noise_convergence_general}` (line 91): displayed $\mathcal{O}$ numerators
  vanish when $\sigma = \widehat{\varepsilon_Q} = 0$ or $\sigma_R = \overline{\varepsilon_Q} = 0$,
  while noiseless QODA at $T = K = 1$ has positive restricted gap.
- `arXiv:2505.14371v1`, `guarantees.tex`, `\label{them:abs_noise_convergence_general}` and
  `appendix.tex`, line 524: the displayed multi-stage bound replaces
  $\sqrt{\overline{\varepsilon_Q}}$ by $\widehat{\varepsilon_Q}$ (`avgSqrtQuantVar`), which is
  strictly smaller on heterogeneous schedules
  (`errata_avgSqrtQuantVar_lt_sqrt_avgQuantVar_counterexample`); Cauchy–Schwarz yields
  $\sqrt{\overline{\varepsilon_Q}}$ (`them_abs_noise_convergence_general_avgQuantVar`).
- `arXiv:2505.14371v1`, `guarantees.tex`, `\label{them:rel_noise_convergence_general}` and
  `appendix.tex`, `\label{sec:rel_gen}` (lines 575, 588): unscaled $\eta_1 = 1$ can violate the
  step-difference bound for large $L$, the feedback sum vanishes at $X_1 = x^\star$ with $U = 0$
  while $1 / \eta_{T+1}^2 = 1$, and step-1 cocoercive absorption requires the per-step envelope
  $\varepsilon_{Q,\sup}$ rather than $\overline{\varepsilon_Q}$ on coarse-first heterogeneous
  schedules (`errata_rel_noise_avgQuantVar_vs_step_sup_counterexample`); scaling
  $0 < \eta_0 \le \frac{\beta}{4(1 + \sigma_{R,\mathrm{eff}} / K)}$ with $\varepsilon_{Q,\sup}$
  repairs absorption unconditionally (`them_rel_noise_convergence_general_multistage`).
- `arXiv:2505.14371v1`, `appendix.tex`, `\label{eq:l_lipschitz_obs}` (lines 484-486):
  unconstrained iterates can exit $\mathcal{X}$ and violate $\|X_{t+1/2} - X_{t-1/2}\|^2 \le D^2$;
  Hilbert projection onto compact convex $\mathcal{X}$ repairs the proof.
-/

public section
noncomputable section

open scoped BigOperators RealInnerProductSpace Topology MeasureTheory Papers.arxiv_2505_14371
open MeasureTheory Filter
open Finset (Icc)
open Real (sqrt)
open GameTheory (hilbertProjection hilbertProjection_mem hilbertProjection_eq_self
  inner_hilbertProjection_le_zero lipschitzWith_one_hilbertProjection)

namespace Papers.arxiv_2505_14371

private lemma iAdd {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
    {f g : α → F} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω + g ω) μ := hf.add hg
private lemma iSub {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}
    {f g : α → F} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun ω ↦ f ω - g ω) μ := hf.sub hg
private lemma sum_Icc_succ_right {M : Type*} [AddCommMonoid M] (a m : ℕ) (hm : a ≤ m + 1)
    (f : ℕ → M) : (∑ t ∈ Icc a (m + 1), f t) = f (m + 1) + ∑ t ∈ Icc a m, f t := by
  rw [show Icc a (m + 1) = insert (m + 1) (Icc a m) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
  exact Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)

private lemma sum_stage_filter_card_mul {R : ℕ} {J : Fin R → ℕ}
    (stage : ℕ → Σ m : Fin R, Fin (J m)) (εQ : ∀ m : Fin R, Fin (J m) → ℝ) (T : ℕ) :
    (∑ m : Fin R, ∑ j : Fin (J m),
      (((Icc 1 T).filter fun t ↦ stage t = ⟨m, j⟩).card : ℝ) * εQ m j) =
      ∑ t ∈ Icc 1 T, εQ (stage t).1 (stage t).2 := by
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Icc 1 T)
    (t := (Finset.univ : Finset (Σ m : Fin R, Fin (J m))))
    (g := stage) (f := fun t ↦ εQ (stage t).1 (stage t).2)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfib, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hcongr : (∑ t ∈ (Icc 1 T).filter (fun t ↦ stage t = ⟨m, j⟩), εQ (stage t).1 (stage t).2) =
      ∑ _ ∈ (Icc 1 T).filter (fun t ↦ stage t = ⟨m, j⟩), εQ m j :=
    Finset.sum_congr rfl fun t ht ↦
      congrArg (fun p : Σ m : Fin R, Fin (J m) ↦ εQ p.1 p.2) (Finset.mem_filter.mp ht).2
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

/-! ### 1. General Convergence Under Absolute Noise via Hilbert Projection -/

section AbsoluteNoiseConvergence
private lemma sum_Icc_succ_sub (f : ℕ → ℝ) :
    ∀ {T : ℕ}, 1 ≤ T → (∑ t ∈ Icc 1 T, (f (t + 1) - f t)) = f (T + 1) - f 1
  | 0, h => by omega
  | n + 1, _ => by
      by_cases hn : 1 ≤ n
      · rw [sum_Icc_succ_right 1 n (Nat.succ_pos n), sum_Icc_succ_sub f hn]; ring
      · obtain rfl : n = 0 := by omega
        simp
private lemma projOdaMidpointX_one_of_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {proj : E → E} {X1 : E} (hfix : proj X1 = X1) (γ η : ℕ → ℝ) {Vhat : ℕ → Fin K → E}
    (h0 : ∀ k, Vhat 0 k = 0) : projOdaMidpointX proj X1 γ η Vhat 1 = X1 := by
  rw [projOdaMidpointX_def, projOdaPrimalX_def, odaDualY_one, smul_zero, add_zero, hfix,
    Nat.sub_self, avgFeedback_eq_zero_of_forall_zero h0, smul_zero, sub_zero, hfix]
private lemma sqrt_mul_sq_div_div {T K W : ℝ} (hT : 0 < T) (hK : 0 < K) (hW : 0 ≤ W) :
    sqrt (T * W ^ 2 / K) / T = W / sqrt (T * K) := by
  rw [div_eq_div_iff hT.ne' (Real.sqrt_pos.mpr (mul_pos hT hK)).ne', Real.sqrt_div (by positivity),
    Real.sqrt_mul hT.le, Real.sqrt_sq hW, Real.sqrt_mul hT.le]
  have h := Real.sq_sqrt hT.le; field_simp [(Real.sqrt_pos.mpr hK).ne']; nlinarith
private lemma min_step_le_telescope_add {a g η0 D : ℝ} (ha : 0 < a) (hg : 0 ≤ g) (hη0 : 0 < η0)
    (hD : 0 ≤ D) : min ((η0 / sqrt a) * g ^ 2) (2 * D * g) ≤
      6 * D * (sqrt (a + g ^ 2) - sqrt a) + (2 * η0 / sqrt (a + g ^ 2)) * g ^ 2 := by
  have hb : 0 < a + g ^ 2 := by positivity
  have hsub : 0 ≤ sqrt (a + g ^ 2) - sqrt a :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith [sq_nonneg g]))
  by_cases hga : g ^ 2 ≤ a
  · refine le_trans (min_le_left _ _) ?_
    have hs : sqrt (a + g ^ 2) ≤ 2 * sqrt a := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * sqrt a)]
      exact Real.sqrt_le_sqrt (by rw [mul_pow, Real.sq_sqrt ha.le]; linarith)
    have hd : η0 / sqrt a ≤ 2 * η0 / sqrt (a + g ^ 2) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg g)]
  · push Not at hga; have hg_pos : 0 < g := by nlinarith
    refine le_trans (min_le_right _ _) ?_
    have h1 : sqrt a ≤ g := by rw [← Real.sqrt_sq hg]; exact Real.sqrt_le_sqrt hga.le
    have h2 : sqrt (a + g ^ 2) ≤ 2 * g := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * g)]; exact Real.sqrt_le_sqrt (by linarith)
    have hp : (sqrt (a + g ^ 2) - sqrt a) * (sqrt (a + g ^ 2) + sqrt a) = g ^ 2 := by
      nlinarith [Real.sq_sqrt hb.le, Real.sq_sqrt ha.le]
    have ht2 : 0 ≤ (2 * η0 / sqrt (a + g ^ 2)) * g ^ 2 := by positivity
    nlinarith [show g ≤ 3 * (sqrt (a + g ^ 2) - sqrt a) by nlinarith]

/-- Localized $T$-step template inequality for Hilbert-projected QODA on a nonempty complete convex
domain $\mathcal{X}$. -/
theorem proj_oda_template_localized {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Xcal : Set E} (hX_ne : Xcal.Nonempty) (hX_comp : IsComplete Xcal) (hX_conv : Convex ℝ Xcal)
    {K : ℕ} {X1 : E} (hX1 : X1 ∈ Xcal) {D η0 : ℝ} (hD_nn : 0 ≤ D)
    (hD : ∀ q ∈ Xcal, ‖X1 - q‖ ≤ D) (hη0 : 0 < η0) (Vhat : ℕ → Fin K → E) {T : ℕ} (hT : 1 ≤ T)
    {p : E} (hp : p ∈ Xcal) :
    let proj := hilbertProjection Xcal hX_ne hX_comp hX_conv
    let η := scaledAvgStepsize η0 Vhat
    let Xt := projOdaPrimalX proj X1 η Vhat
    let Xh := projOdaMidpointX proj X1 η η Vhat
    (∑ t ∈ Icc 1 T, ⟪avgFeedback Vhat t, Xh t - p⟫) ≤
      (D ^ 2 / (2 * η0) + 6 * D + 4 * η0) * (η0 / η (T + 1)) -
        (1 / (4 * η0)) * ∑ t ∈ Icc 1 T, (‖Xt t - Xh t‖ ^ 2 + ‖Xh t - Xt (t + 1)‖ ^ 2) := by
  intro proj η Xt Xh; let f := avgFeedback Vhat
  let S : ℕ → ℝ := fun t ↦ 1 + ∑ s ∈ Icc 1 t, ‖f s - f (s - 1)‖ ^ 2
  have hS_pos : ∀ t, 0 < S t := fun t ↦ by
    dsimp only [S]
    linarith [Finset.sum_nonneg (s := Icc 1 t) fun s _ ↦ sq_nonneg ‖f s - f (s - 1)‖]
  have hη_eq : ∀ t, η t = η0 / sqrt (S (t - 1)) := fun t ↦ by
    dsimp only [η, S, f]; rw [scaledAvgStepsize_def, generalAvgStepsize_eq_one_div_sqrt]; ring
  let Φ : ℕ → E → ℝ := fun t y ↦ -⟪odaDualY Vhat t, y - X1⟫ + ‖y - X1‖ ^ 2 / (2 * η t)
  have hΦ_opt : ∀ (t : ℕ) {y : E}, y ∈ Xcal → Φ t (Xt t) + ‖Xt t - y‖ ^ 2 / (2 * η t) ≤ Φ t y :=
    fun t {y} hy ↦ by
      have hηt : 0 < η t := scaledAvgStepsize_pos hη0 Vhat t
      have hpr := inner_hilbertProjection_le_zero hX_ne hX_comp hX_conv
        (X1 + η t • odaDualY Vhat t) hy
      change ⟪(X1 + η t • odaDualY Vhat t) - Xt t, y - Xt t⟫ ≤ 0 at hpr
      rw [show (X1 + η t • odaDualY Vhat t) - Xt t = η t • odaDualY Vhat t - (Xt t - X1) by abel,
        inner_sub_left, inner_smul_left, RCLike.conj_to_real] at hpr
      have hpol := two_mul_inner_sub_eq_norm_sq y (Xt t) X1
      rw [norm_sub_rev y (Xt t), real_inner_comm (Xt t - X1) (y - Xt t)] at hpol
      have hi : ⟪odaDualY Vhat t, y - X1⟫ - ⟪odaDualY Vhat t, Xt t - X1⟫ =
          ⟪odaDualY Vhat t, y - Xt t⟫ := by rw [← inner_sub_right]; congr 1; abel
      have hmul : 2 * η t * (Φ t y - (Φ t (Xt t) + ‖Xt t - y‖ ^ 2 / (2 * η t))) =
          -2 * (η t * ⟪odaDualY Vhat t, y - Xt t⟫) +
            (‖y - X1‖ ^ 2 - ‖Xt t - y‖ ^ 2 - ‖Xt t - X1‖ ^ 2) := by
        dsimp only [Φ]; field_simp [hηt.ne']; linear_combination -2 * η t * hi
      nlinarith
  have hXt_m : ∀ t, Xt t ∈ Xcal := fun _ ↦ hilbertProjection_mem Xcal hX_ne hX_comp hX_conv _
  have hXh_m : ∀ t, Xh t ∈ Xcal := fun _ ↦ hilbertProjection_mem Xcal hX_ne hX_comp hX_conv _
  have hstep : ∀ t ∈ Icc 1 T, ⟪f t, Xh t - X1⟫ ≤
      (Φ (t + 1) (Xt (t + 1)) - Φ t (Xt t)) +
        (6 * D * (sqrt (S t) - sqrt (S (t - 1))) + 2 * η (t + 1) * ‖f t - f (t - 1)‖ ^ 2) -
        (1 / (4 * η0)) * (‖Xt t - Xh t‖ ^ 2 + ‖Xh t - Xt (t + 1)‖ ^ 2) := fun t ht ↦ by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1; have hηt := scaledAvgStepsize_pos hη0 Vhat t
    have hηt1 := scaledAvgStepsize_pos hη0 Vhat (t + 1)
    have hmono := scaledAvgStepsize_antitone hη0.le Vhat (Nat.le_succ t)
    have h1 := hΦ_opt t (hXt_m (t + 1))
    have hreg : ‖Xt (t + 1) - X1‖ ^ 2 / (2 * η t) ≤ ‖Xt (t + 1) - X1‖ ^ 2 / (2 * η (t + 1)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos zero_lt_two hηt1) (by linarith)
    have hA1 : ⟪f t, Xt (t + 1) - X1⟫ ≤
        Φ (t + 1) (Xt (t + 1)) - Φ t (Xt t) - ‖Xt t - Xt (t + 1)‖ ^ 2 / (2 * η t) := by
      dsimp only [Φ, f] at h1 ⊢; rw [odaDualY_succ Vhat ht1, inner_sub_left]; linarith
    have hpr2 := inner_hilbertProjection_le_zero hX_ne hX_comp hX_conv
      (Xt t - η t • f (t - 1)) (hXt_m (t + 1))
    change ⟪(Xt t - η t • f (t - 1)) - Xh t, Xt (t + 1) - Xh t⟫ ≤ 0 at hpr2
    rw [show (Xt t - η t • f (t - 1)) - Xh t = (Xt t - Xh t) - η t • f (t - 1) by abel,
      show Xt (t + 1) - Xh t = -(Xh t - Xt (t + 1)) by abel,
      inner_neg_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real] at hpr2
    have hpol2 := two_mul_inner_sub_eq_norm_sq (Xt t) (Xh t) (Xt (t + 1))
    have hprev : ⟪f (t - 1), Xh t - Xt (t + 1)⟫ ≤
        (‖Xt t - Xt (t + 1)‖ ^ 2 - ‖Xt t - Xh t‖ ^ 2 - ‖Xh t - Xt (t + 1)‖ ^ 2) / (2 * η t) := by
      rw [le_div_iff₀ (mul_pos zero_lt_two hηt)]; linarith
    let g := ‖f t - f (t - 1)‖; let dt := ‖Xh t - Xt (t + 1)‖
    have hcs := real_inner_le_norm (f t - f (t - 1)) (Xh t - Xt (t + 1))
    have hdt : dt ≤ 2 * D := by
      dsimp only [dt]; rw [show Xh t - Xt (t + 1) = (X1 - Xt (t + 1)) - (X1 - Xh t) by abel]
      linarith [norm_sub_le (X1 - Xt (t + 1)) (X1 - Xh t), hD _ (hXt_m (t + 1)), hD _ (hXh_m t)]
    have hb1 : g * dt - dt ^ 2 / (4 * η t) ≤ η t * g ^ 2 := by
      have hsq : 0 ≤ (2 * η t * g - dt) ^ 2 / (4 * η t) := div_nonneg (sq_nonneg _) (by positivity)
      linarith [show (2 * η t * g - dt) ^ 2 / (4 * η t) =
        η t * g ^ 2 - (g * dt - dt ^ 2 / (4 * η t)) by
          dsimp only [η]; field_simp [hηt.ne']; ring]
    have hb2 : g * dt - dt ^ 2 / (4 * η t) ≤ 2 * D * g := by
      nlinarith [div_nonneg (sq_nonneg dt) (by positivity : 0 ≤ 4 * η t),
        norm_nonneg (f t - f (t - 1))]
    have hSt : S t = S (t - 1) + g ^ 2 := by
      have ht_eq : t = (t - 1) + 1 := by omega
      dsimp only [S, g]; conv_lhs => rw [ht_eq, sum_Icc_succ_right 1 (t - 1) (by omega)]
      rw [← ht_eq]; ring
    have hmin : g * dt - dt ^ 2 / (4 * η t) ≤
        6 * D * (sqrt (S t) - sqrt (S (t - 1))) + 2 * η (t + 1) * g ^ 2 := by
      have hm1 : g * dt - dt ^ 2 / (4 * η t) ≤ min (η0 / sqrt (S (t - 1)) * g ^ 2) (2 * D * g) := by
        rw [← hη_eq t]; exact le_min hb1 hb2
      have hm2 := min_step_le_telescope_add (hS_pos (t - 1)) (norm_nonneg (f t - f (t - 1)))
        hη0 hD_nn
      have hη1 : 2 * η (t + 1) * g ^ 2 = (2 * η0 / sqrt (S (t - 1) + g ^ 2)) * g ^ 2 := by
        rw [hη_eq (t + 1), Nat.add_sub_cancel, ← hSt]; ring
      dsimp only [g] at hm2 ⊢; rw [hSt, hη1]; exact le_trans hm1 hm2
    have hη_le0 := scaledAvgStepsize_le hη0.le Vhat t
    have hk1 : ‖Xt t - Xh t‖ ^ 2 / (4 * η0) ≤ ‖Xt t - Xh t‖ ^ 2 / (2 * η t) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos zero_lt_two hηt) (by linarith)
    have hk2 : dt ^ 2 / (4 * η0) ≤ dt ^ 2 / (4 * η t) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hsp : ⟪f t, Xh t - X1⟫ =
        ⟪f t - f (t - 1), Xh t - Xt (t + 1)⟫ + ⟪f (t - 1), Xh t - Xt (t + 1)⟫ +
          ⟪f t, Xt (t + 1) - X1⟫ := by
      rw [← inner_add_left, sub_add_cancel, ← inner_add_right, sub_add_sub_cancel]
    have hr1 : (1 / (4 * η0)) * (‖Xt t - Xh t‖ ^ 2 + dt ^ 2) =
        ‖Xt t - Xh t‖ ^ 2 / (4 * η0) + dt ^ 2 / (4 * η0) := by ring
    have hr2 : (‖Xt t - Xt (t + 1)‖ ^ 2 - ‖Xt t - Xh t‖ ^ 2 - dt ^ 2) / (2 * η t) =
        ‖Xt t - Xt (t + 1)‖ ^ 2 / (2 * η t) - ‖Xt t - Xh t‖ ^ 2 / (2 * η t) -
          (dt ^ 2 / (4 * η t) + dt ^ 2 / (4 * η t)) := by ring
    dsimp only [g, dt] at hcs hmin hk2 hr1 hr2; linarith
  have hsum := Finset.sum_le_sum hstep
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hteleΦ := sum_Icc_succ_sub (fun t ↦ Φ t (Xt t)) hT
  have hteleS : (∑ t ∈ Icc 1 T, (sqrt (S t) - sqrt (S (t - 1)))) = η0 / η (T + 1) - 1 := by
    have ht := sum_Icc_succ_sub (fun r ↦ sqrt (S (r - 1))) hT
    simp only [Nat.add_sub_cancel, Nat.sub_self] at ht
    linarith [show sqrt (S 0) = 1 by dsimp only [S]; simp,
      (div_scaledAvgStepsize_succ hη0.ne' Vhat T).symm]
  have hΦ1 : Φ 1 (Xt 1) = 0 := by
    have hX1e : Xt 1 = X1 := by
      dsimp only [Xt, proj]; rw [projOdaPrimalX_def, odaDualY_one, smul_zero, add_zero]
      exact hilbertProjection_eq_self hX_ne hX_comp hX_conv hX1
    dsimp only [Φ]; rw [odaDualY_one, hX1e]; simp
  have hΦT : Φ (T + 1) (Xt (T + 1)) + (∑ t ∈ Icc 1 T, ⟪f t, X1 - p⟫) ≤
      (D ^ 2 / (2 * η0)) * (η0 / η (T + 1)) := by
    have hopt := hΦ_opt (T + 1) hp; have hηT := scaledAvgStepsize_pos hη0 Vhat (T + 1)
    have hY : -⟪odaDualY Vhat (T + 1), p - X1⟫ + (∑ t ∈ Icc 1 T, ⟪f t, X1 - p⟫) = 0 := by
      dsimp only [f]; rw [← sum_inner, odaDualY_def, Nat.add_sub_cancel, inner_neg_left,
        show X1 - p = -(p - X1) by abel, inner_neg_right]; ring
    have hdiv : ‖p - X1‖ ^ 2 / (2 * η (T + 1)) ≤ (D ^ 2 / (2 * η0)) * (η0 / η (T + 1)) := by
      rw [show (D ^ 2 / (2 * η0)) * (η0 / η (T + 1)) = D ^ 2 / (2 * η (T + 1)) by
        field_simp [hη0.ne', hηT.ne']]
      exact div_le_div_of_nonneg_right
        (by rw [norm_sub_rev]; exact pow_le_pow_left₀ (norm_nonneg _) (hD p hp) 2) (by positivity)
    dsimp only [Φ] at hopt; linarith [div_nonneg (sq_nonneg ‖Xt (T + 1) - p‖)
      (mul_pos zero_lt_two hηT).le]
  have hds : (∑ t ∈ Icc 1 T, 2 * η (t + 1) * ‖f t - f (t - 1)‖ ^ 2) ≤
      4 * η0 * (η0 / η (T + 1)) := by
    have hr : (∑ t ∈ Icc 1 T, 2 * η (t + 1) * ‖f t - f (t - 1)‖ ^ 2) =
        2 * ∑ t ∈ Icc 1 T, η (t + 1) * ‖f t - f (t - 1)‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [η, f] at hr ⊢; linarith [sum_scaledAvgStepsize_succ_mul_diff_le hη0 Vhat T]
  have htot : (∑ t ∈ Icc 1 T, ⟪f t, Xh t - p⟫) =
      (∑ t ∈ Icc 1 T, ⟪f t, Xh t - X1⟫) + ∑ t ∈ Icc 1 T, ⟪f t, X1 - p⟫ := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [← inner_add_right, sub_add_sub_cancel]
  dsimp only [f] at htot; nlinarith [hD_nn]
private lemma sum_midpoint_diff_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] (Xt Xh : ℕ → E)
    {T : ℕ} (hT : 1 ≤ T) : (∑ t ∈ Icc 2 T, ‖Xh t - Xh (t - 1)‖ ^ 2) ≤
      2 * ∑ t ∈ Icc 1 T, (‖Xt t - Xh t‖ ^ 2 + ‖Xh t - Xt (t + 1)‖ ^ 2) := by
  suffices h : ∀ n, 1 ≤ n → (∑ t ∈ Icc 2 n, ‖Xh t - Xh (t - 1)‖ ^ 2) + 2 * ‖Xh n - Xt (n + 1)‖ ^ 2 ≤
      2 * ∑ t ∈ Icc 1 n, (‖Xt t - Xh t‖ ^ 2 + ‖Xh t - Xt (t + 1)‖ ^ 2) by
    linarith [h T hT, sq_nonneg ‖Xh T - Xt (T + 1)‖]
  intro n hn; induction n, hn using Nat.le_induction with
  | base =>
      rw [show Icc 2 1 = ∅ from rfl, Finset.Icc_self, Finset.sum_empty, Finset.sum_singleton]
      linarith [sq_nonneg ‖Xt 1 - Xh 1‖]
  | succ m hm ih =>
      rw [sum_Icc_succ_right 2 m (by omega), sum_Icc_succ_right 1 m (by omega), Nat.add_sub_cancel]
      have hle := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le (Xh (m + 1) - Xt (m + 1)) (Xt (m + 1) - Xh m)) 2
      rw [show Xh (m + 1) - Xt (m + 1) + (Xt (m + 1) - Xh m) = Xh (m + 1) - Xh m by abel,
        norm_sub_rev (Xh (m + 1)) (Xt (m + 1)), norm_sub_rev (Xt (m + 1)) (Xh m)] at hle
      nlinarith [sq_nonneg (‖Xt (m + 1) - Xh (m + 1)‖ - ‖Xh m - Xt (m + 1)‖)]
private lemma sum_noise_pair_le_eight_mul (u : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) (hu : ∀ t, 0 ≤ u t) :
    2 * u 1 + (∑ t ∈ Icc 2 T, (4 * u t + 4 * u (t - 1))) ≤ 8 * ∑ t ∈ Icc 1 T, u t := by
  suffices h : ∀ n, 1 ≤ n → 2 * u 1 + (∑ t ∈ Icc 2 n, (4 * u t + 4 * u (t - 1))) + 4 * u n ≤
      8 * ∑ t ∈ Icc 1 n, u t by linarith [h T hT, hu T]
  intro n hn; induction n, hn using Nat.le_induction with
  | base =>
      rw [show Icc 2 1 = ∅ from rfl, Finset.Icc_self, Finset.sum_empty, Finset.sum_singleton]
      linarith [hu 1]
  | succ m hm ih =>
      rw [sum_Icc_succ_right 2 m (by omega), sum_Icc_succ_right 1 m (by omega), Nat.add_sub_cancel]
      linarith
private theorem abs_noise_master_convergence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {A : E → E} {Xcal : Set E} {xStar X1 : E} {L D η0 : ℝ} {K T : ℕ} {G : ℕ → E → Ω₀ → E}
    (hX_ne : Xcal.Nonempty) (hX_comp : IsComplete Xcal) (hX_conv : Convex ℝ Xcal)
    (hX1 : X1 ∈ Xcal) (hxStar : xStar ∈ Xcal) (hmono : IsMonotoneOperator A)
    (hL : IsLipschitzOperator L A) (hsol : IsVISolution A xStar) (hD_nn : 0 ≤ D)
    (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D) (hK : 1 ≤ K) (hT : 1 ≤ T) (hη0 : 0 < η0)
    (hreg : IsRegularStageOracle μ₀ A G) (V : ℕ → ℝ)
    (hvar : ∀ t ∈ Icc 1 T, ∀ x ∈ Xcal, (∫ ω₀, ‖G (t - 1) x ω₀ - A x‖ ^ 2 ∂μ₀) ≤ V t) :
    let proj := hilbertProjection Xcal hX_ne hX_comp hX_conv
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ₀ K
    let C0 := D ^ 2 / (2 * η0) + 6 * D + 4 * η0
    let M0 := 1 + 2 * ‖A X1‖ ^ 2 + 16 * L ^ 2 * η0 * C0
    Integrable (fun ω ↦ restrictedGap A Xcal
      (projQodaErgodicMidpoint proj X1 η0 (stageBatchOracle K G) T ω)) (runHistoryMeasure ν T) ∧
    (∫ ω, restrictedGap A Xcal
        (projQodaErgodicMidpoint proj X1 η0 (stageBatchOracle K G) T ω) ∂runHistoryMeasure ν T) ≤
      (C0 * M0) / (T : ℝ) + (3 * C0 + D) * sqrt ((∑ t ∈ Icc 1 T, V t) / (K : ℝ)) / (T : ℝ) := by
  intro proj ν C0 M0
  have hproj := lipschitzWith_one_hilbertProjection Xcal hX_ne hX_comp hX_conv
  have hfix : proj X1 = X1 := hilbertProjection_eq_self hX_ne hX_comp hX_conv hX1
  let μT := runHistoryMeasure ν T
  let vhat := fun ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T ↦
    projQodaFeedback proj X1 η0 (stageBatchOracle K G) ω
  let xhalf := fun ω t ↦ projOdaMidpointX proj X1 (scaledAvgStepsize η0 (vhat ω))
    (scaledAvgStepsize η0 (vhat ω)) (vhat ω) t
  let uStep := fun ω t ↦ avgFeedback (vhat ω) t - A (xhalf ω t)
  let invStep := fun ω ↦ η0 / scaledAvgStepsize η0 (vhat ω) (T + 1)
  rcases projQoda_stage_moment_bounds (c₁ := 0) hproj hfix
      (fun z ↦ hilbertProjection_mem Xcal hX_ne hX_comp hX_conv z) hL hη0 hreg hK T V
      (fun t ht x hx ↦ by simpa only [zero_mul, zero_add] using hvar t ht x hx) with
    ⟨_, _, hu_int, hu_eq, _, _, _, hSU_le0, hzero_in, hinv_int, hinv2_int, h1_le_inv, _⟩
  let dom : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℝ := fun ω ↦
    (1 + 2 * ‖A X1‖ ^ 2) + 16 * L ^ 2 * η0 * C0 * invStep ω -
      16 * L ^ 2 * η0 * (∑ t ∈ Icc 1 T, ⟪xhalf ω t - xStar, uStep ω t⟫) +
      8 * ∑ t ∈ Icc 1 T, ‖uStep ω t‖ ^ 2
  have hdom_i : Integrable dom μT := iAdd (iSub (iAdd (integrable_const _) (hinv_int.const_mul _))
    ((hzero_in xStar).1.const_mul _)) (hu_int.const_mul 8)
  have hZ2_pt : ∀ ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T, invStep ω ^ 2 ≤ dom ω := fun ω ↦ by
    let η := scaledAvgStepsize η0 (vhat ω); let Xt := projOdaPrimalX proj X1 η (vhat ω)
    have hloc := proj_oda_template_localized hX_ne hX_comp hX_conv hX1 hD_nn hD hη0 (vhat ω)
      hT hxStar
    have hxd := sum_midpoint_diff_sq_le_two_mul Xt (xhalf ω) hT
    have hin : (∑ t ∈ Icc 1 T, ⟪xhalf ω t - xStar, uStep ω t⟫) ≤
        ∑ t ∈ Icc 1 T, ⟪avgFeedback (vhat ω) t, xhalf ω t - xStar⟫ :=
      Finset.sum_le_sum fun t _ ↦ by
        have hA_nn := hmono.inner_nonneg_of_isVISolution hsol (xhalf ω t)
        rw [show avgFeedback (vhat ω) t = A (xhalf ω t) + uStep ω t by
          dsimp only [uStep]; abel, inner_add_left,
          real_inner_comm (uStep ω t) (xhalf ω t - xStar)]; linarith
    have hx_le : (∑ t ∈ Icc 2 T, ‖xhalf ω t - xhalf ω (t - 1)‖ ^ 2) ≤
        8 * η0 * C0 * invStep ω -
          8 * η0 * ∑ t ∈ Icc 1 T, ⟪xhalf ω t - xStar, uStep ω t⟫ := by
      have hm := mul_le_mul_of_nonneg_left hloc (by positivity : 0 ≤ 8 * η0)
      have hms : 8 * η0 * ((1 / (4 * η0)) * ∑ t ∈ Icc 1 T,
          (‖Xt t - xhalf ω t‖ ^ 2 + ‖xhalf ω t - Xt (t + 1)‖ ^ 2)) =
          2 * ∑ t ∈ Icc 1 T, (‖Xt t - xhalf ω t‖ ^ 2 + ‖xhalf ω t - Xt (t + 1)‖ ^ 2) := by
        rw [← mul_assoc, show (8 * η0) * (1 / (4 * η0)) = 2 by field_simp [hη0.ne']; ring]
      dsimp only [Xt, η, C0, invStep, xhalf] at hm hms hxd ⊢
      nlinarith [mul_le_mul_of_nonneg_left hin (by positivity : 0 ≤ 8 * η0)]
    have hV0 := fun k ↦ projQodaFeedback_zero_step proj X1 η0 (stageBatchOracle K G) ω k
    have ht1 : ‖avgFeedback (vhat ω) 1 - avgFeedback (vhat ω) 0‖ ^ 2 ≤
        2 * ‖A X1‖ ^ 2 + 2 * ‖uStep ω 1‖ ^ 2 := by
      rw [avgFeedback_eq_zero_of_forall_zero hV0, sub_zero,
        show avgFeedback (vhat ω) 1 = A X1 + uStep ω 1 by
          dsimp only [uStep, xhalf]
          rw [projOdaMidpointX_one_of_zero hfix _ _ hV0]; abel]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A X1) (uStep ω 1)) 2,
        sq_nonneg (‖A X1‖ - ‖uStep ω 1‖)]
    have ht2 : ∀ t ∈ Icc 2 T, ‖avgFeedback (vhat ω) t - avgFeedback (vhat ω) (t - 1)‖ ^ 2 ≤
        2 * L ^ 2 * ‖xhalf ω t - xhalf ω (t - 1)‖ ^ 2 +
          (4 * ‖uStep ω t‖ ^ 2 + 4 * ‖uStep ω (t - 1)‖ ^ 2) := fun t _ ↦ by
      have hv : ∀ s, avgFeedback (vhat ω) s = A (xhalf ω s) + uStep ω s := fun s ↦ by
        dsimp only [uStep]; abel
      rw [hv t, hv (t - 1)]
      nlinarith [feedback_diff_sq_le_of_isLipschitzOperator hL (xhalf ω t) (xhalf ω (t - 1))
          (uStep ω t) (uStep ω (t - 1)),
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (uStep ω t) (uStep ω (t - 1))) 2,
        sq_nonneg (‖uStep ω t‖ - ‖uStep ω (t - 1)‖)]
    have hsp : (∑ t ∈ Icc 1 T, ‖avgFeedback (vhat ω) t - avgFeedback (vhat ω) (t - 1)‖ ^ 2) =
        ‖avgFeedback (vhat ω) 1 - avgFeedback (vhat ω) 0‖ ^ 2 +
          ∑ t ∈ Icc 2 T, ‖avgFeedback (vhat ω) t - avgFeedback (vhat ω) (t - 1)‖ ^ 2 := by
      have hI : Icc 1 T = insert 1 (Icc 2 T) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hsum2 := Finset.sum_le_sum ht2; rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum2
    have hup := sum_noise_pair_le_eight_mul (fun t ↦ ‖uStep ω t‖ ^ 2) hT fun _ ↦ sq_nonneg _
    dsimp only [invStep]; rw [sq_div_scaledAvgStepsize_succ hη0.ne' (vhat ω) T, hsp]
    dsimp only [dom, invStep]
    nlinarith [mul_le_mul_of_nonneg_left hx_le (by positivity : 0 ≤ 2 * L ^ 2)]
  let SU := ∑ t ∈ Icc 1 T, ∫ ω, ‖uStep ω t‖ ^ 2 ∂μT
  have hSU_nn : 0 ≤ SU := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hSU_le : SU ≤ (∑ t ∈ Icc 1 T, V t) / (K : ℝ) := by
    simpa only [zero_div, zero_mul, zero_add] using hSU_le0
  have hZ2_le : (∫ ω, invStep ω ^ 2 ∂μT) ≤ M0 * (∫ ω, invStep ω ∂μT) + 9 * SU := by
    have hm := integral_mono hinv2_int hdom_i hZ2_pt
    have hde : (∫ ω, dom ω ∂μT) =
        (1 + 2 * ‖A X1‖ ^ 2) + 16 * L ^ 2 * η0 * C0 * (∫ ω, invStep ω ∂μT) + 8 * SU := by
      dsimp only [dom, SU]
      rw [integral_add (iSub (iAdd (integrable_const _) (hinv_int.const_mul _))
            ((hzero_in xStar).1.const_mul _)) (hu_int.const_mul 8),
        integral_sub (iAdd (integrable_const _) (hinv_int.const_mul _))
          ((hzero_in xStar).1.const_mul _),
        integral_add (integrable_const _) (hinv_int.const_mul _), integral_const, probReal_univ,
        one_smul, integral_const_mul, integral_const_mul, (hzero_in xStar).2, mul_zero, sub_zero,
        integral_const_mul, hu_eq]
    dsimp only [M0]; nlinarith [h1_le_inv]
  have hEZ : (∫ ω, invStep ω ∂μT) ≤ M0 + 3 * sqrt SU := by
    have hsq := le_trans (sq_integral_le_integral_sq μT hinv_int hinv2_int) hZ2_le
    have hM0_nn : 0 ≤ M0 := by dsimp only [M0, C0]; positivity
    by_contra hlt; push Not at hlt; nlinarith [Real.sqrt_nonneg SU, Real.sq_sqrt hSU_nn]
  have hgap := expected_restrictedGap_projQodaErgodicMidpoint_le hproj hfix hL hη0.le hreg hK hX_ne
    hmono hD_nn hD hT (hinv_int.const_mul C0)
    fun ω p hp ↦ by
      have hl := proj_oda_template_localized hX_ne hX_comp hX_conv hX1 hD_nn hD hη0
        (projQodaFeedback proj X1 η0 (stageBatchOracle K G) ω) hT hp
      have hs : 0 ≤ (1 / (4 * η0)) * ∑ t ∈ Icc 1 T,
          (‖projOdaPrimalX proj X1 (scaledAvgStepsize η0
              (projQodaFeedback proj X1 η0 (stageBatchOracle K G) ω))
              (projQodaFeedback proj X1 η0 (stageBatchOracle K G) ω) t -
            projOdaMidpointX proj X1 (scaledAvgStepsize η0
              (projQodaFeedback proj X1 η0 (stageBatchOracle K G) ω))
              (scaledAvgStepsize η0 (projQodaFeedback proj X1 η0 (stageBatchOracle K G) ω))
              (projQodaFeedback proj X1 η0 (stageBatchOracle K G) ω) t‖ ^ 2
            + ‖projOdaMidpointX proj X1 (scaledAvgStepsize η0
                (projQodaFeedback proj X1 η0 (stageBatchOracle K G) ω))
                (scaledAvgStepsize η0 (projQodaFeedback proj X1 η0 (stageBatchOracle K G) ω))
                (projQodaFeedback proj X1 η0 (stageBatchOracle K G) ω) t -
              projOdaPrimalX proj X1 (scaledAvgStepsize η0
                (projQodaFeedback proj X1 η0 (stageBatchOracle K G) ω))
                (projQodaFeedback proj X1 η0 (stageBatchOracle K G) ω) (t + 1)‖ ^ 2) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _)
          (sq_nonneg _))
      dsimp only [C0, invStep, vhat]; linarith
  refine ⟨hgap.1, le_trans hgap.2 ?_⟩; rw [integral_const_mul]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hC0_nn : 0 ≤ C0 := by dsimp only [C0]; positivity
  calc (1 / (T : ℝ)) * (C0 * (∫ ω, invStep ω ∂μT) + D * sqrt SU)
      ≤ (1 / (T : ℝ)) * (C0 * M0 + (3 * C0 + D) * sqrt ((∑ t ∈ Icc 1 T, V t) / (K : ℝ))) :=
        mul_le_mul_of_nonneg_left (by nlinarith [Real.sqrt_le_sqrt hSU_le]) (by positivity)
    _ = _ := by field_simp [hT_pos.ne']

/-- End-to-end expected restricted-gap bound for uncompressed $K$-node Hilbert-projected QODA under
monotone $L$-Lipschitz operator regularity and absolute noise. -/
theorem them_abs_noise_convergence_general_uncompressed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : E → E} {U : E → Ω → E} {Xcal : Set E} {xStar X1 : E} {L D σ η0 : ℝ} {K T : ℕ}
    (hX_ne : Xcal.Nonempty) (hX_comp : IsCompact Xcal) (hX_conv : Convex ℝ Xcal)
    (hX1 : X1 ∈ Xcal) (hxStar : xStar ∈ Xcal) (hmono : IsMonotoneOperator A)
    (hL : IsLipschitzOperator L A) (hsol : IsVISolution A xStar) (hD_nn : 0 ≤ D)
    (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D) (hσ : 0 ≤ σ) (hU : IsAbsoluteNoise μ U σ)
    (hU_meas : StronglyMeasurableNoise U) (hK : 1 ≤ K) (hT : 1 ≤ T) (hη0 : 0 < η0) :
    let proj := hilbertProjection Xcal hX_ne hX_comp.isComplete hX_conv
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ K
    let C0 := D ^ 2 / (2 * η0) + 6 * D + 4 * η0
    let M0 := 1 + 2 * ‖A X1‖ ^ 2 + 16 * L ^ 2 * η0 * C0
    Integrable (fun ω ↦ restrictedGap A Xcal
      (projQodaErgodicMidpoint proj X1 η0 (uncompressedBatchOracle A U) T ω))
      (runHistoryMeasure ν T) ∧
    (∫ ω, restrictedGap A Xcal
        (projQodaErgodicMidpoint proj X1 η0 (uncompressedBatchOracle A U) T ω)
        ∂runHistoryMeasure ν T) ≤
      (C0 * M0) / (T : ℝ) + (3 * C0 + D) * σ / sqrt ((T : ℝ) * (K : ℝ)) := by
  intro proj ν C0 M0; rw [uncompressedBatchOracle_eq_stageBatchOracle]
  have hm := abs_noise_master_convergence hX_ne hX_comp.isComplete hX_conv hX1 hxStar hmono hL hsol
    hD_nn hD hK hT hη0 (isRegularStageOracle_uncompressed (c₁ := 1) (c₂ := σ ^ 2) hL hU_meas
      zero_le_one (sq_nonneg σ) fun x ↦ ⟨hU.integrable x, hU.mean_zero x, hU.integrable_norm_sq x,
        by simpa only [one_mul] using hU.expected_norm_sq_stochasticDualVector_le A x⟩)
    (fun _ ↦ σ ^ 2) fun _ _ x _ ↦ by
      simpa only [stochasticDualVector_sub_operator] using hU.variance_le x
  refine ⟨hm.1, le_trans hm.2 (le_of_eq ?_)⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [show (∑ _ ∈ Icc 1 T, σ ^ 2) = (T : ℝ) * σ ^ 2 by simp [Nat.card_Icc, nsmul_eq_mul]]
  dsimp only [C0, M0]
  rw [mul_div_assoc (3 * _ + D), sqrt_mul_sq_div_div hT_pos hK_pos hσ, ← mul_div_assoc]

/-- End-to-end expected restricted-gap bound for multi-stage layer-wise quantized $K$-node
Hilbert-projected QODA on `EuclideanSpace ℝ (Fin d)` under absolute noise. -/
theorem them_abs_noise_convergence_general {d M : ℕ} (hd : 0 < d) (S : ℕ → LayerQuantScheme d M)
    {q : ℝ} (hq : 1 ≤ q) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {Xcal : Set (EuclideanSpace ℝ (Fin d))} {xStar X1 : EuclideanSpace ℝ (Fin d)}
    {L D σ η0 εQ_bar : ℝ} {K T : ℕ}
    (hX_ne : Xcal.Nonempty) (hX_comp : IsCompact Xcal) (hX_conv : Convex ℝ Xcal)
    (hX1 : X1 ∈ Xcal) (hxStar : xStar ∈ Xcal) (hmono : IsMonotoneOperator A)
    (hL : IsLipschitzOperator L A) (hsol : IsVISolution A xStar) (hD_nn : 0 ≤ D)
    (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D) (hσ : 0 ≤ σ) (hU : IsAbsoluteNoise μ U σ)
    (hU_meas : StronglyMeasurableNoise U) (hK : 1 ≤ K) (hT : 1 ≤ T) (hη0 : 0 < η0)
    (hεQ_nn : 0 ≤ εQ_bar)
    (hS : (1 / (T : ℝ)) * (∑ t ∈ Icc 1 T, (S (t - 1)).varianceBoundCoeff q) ≤ εQ_bar) :
    let proj := hilbertProjection Xcal hX_ne hX_comp.isComplete hX_conv
    let ν := fun _ : ℕ ↦ nodeBatchMeasure (μ.prod (coinMeasure d)) K
    let C0 := D ^ 2 / (2 * η0) + 6 * D + 4 * η0
    let M0 := 1 + 2 * ‖A X1‖ ^ 2 + 16 * L ^ 2 * η0 * C0
    Integrable (fun ω ↦ restrictedGap A Xcal
      (projQodaErgodicMidpoint proj X1 η0 (quantizedBatchOracle S q A U) T ω))
      (runHistoryMeasure ν T) ∧
    (∫ ω, restrictedGap A Xcal
        (projQodaErgodicMidpoint proj X1 η0 (quantizedBatchOracle S q A U) T ω)
        ∂runHistoryMeasure ν T) ≤
      (C0 * M0) / (T : ℝ) +
        (3 * C0 + D) * (2 * (L * D + ‖A X1‖ + σ) * sqrt εQ_bar + σ) /
          sqrt ((T : ℝ) * (K : ℝ)) := by
  intro proj ν C0 M0; rw [quantizedBatchOracle_eq_stageBatchOracle]
  let B := 2 * L ^ 2 * D ^ 2 + 2 * ‖A X1‖ ^ 2 + σ ^ 2
  have hm := abs_noise_master_convergence hX_ne hX_comp.isComplete hX_conv hX1 hxStar hmono hL hsol
    hD_nn hD hK hT hη0 (isRegularStageOracle_quantized (c₁ := 1) (c₂ := σ ^ 2) S hq hL hU_meas
      zero_le_one (sq_nonneg σ) fun x ↦ ⟨hU.integrable x, hU.mean_zero x, hU.integrable_norm_sq x,
        by simpa only [one_mul] using hU.expected_norm_sq_stochasticDualVector_le A x⟩)
    (fun t ↦ (S (t - 1)).varianceBoundCoeff q * B + σ ^ 2) fun t _ x hx ↦ by
      rw [(quantSample_prod_properties (S (t - 1)) hq A hU_meas x (hU.integrable x)
        (hU.integrable_norm_sq x) (hU.mean_zero x)).2.2.2.2.2]
      exact hU.expected_layerQuantEuclidean_sub_le_of_lipschitz hd (S (t - 1)) hq hL
        (pow_le_pow_left₀ (norm_nonneg _) (hD x hx) 2)
  refine ⟨hm.1, le_trans hm.2 ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hL0 := hL.pos.le; let W := 2 * (L * D + ‖A X1‖ + σ) * sqrt εQ_bar + σ
  have hsum_le : (∑ t ∈ Icc 1 T, ((S (t - 1)).varianceBoundCoeff q * B + σ ^ 2)) ≤
      (T : ℝ) * W ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul]
    have h1 : ∑ t ∈ Icc 1 T, (S (t - 1)).varianceBoundCoeff q ≤ (T : ℝ) * εQ_bar := by
      rw [one_div_mul_eq_div, div_le_iff₀ hT_pos] at hS; linarith
    have hB_le : B ≤ (2 * (L * D + ‖A X1‖ + σ)) ^ 2 := by
      dsimp only [B]; nlinarith [mul_nonneg hL0 hD_nn, mul_nonneg hL0 (norm_nonneg (A X1)),
        mul_nonneg (norm_nonneg (A X1)) hσ, mul_nonneg hD_nn hσ]
    have hmul := mul_le_mul h1 hB_le (by dsimp only [B]; positivity) (mul_nonneg hT_pos.le hεQ_nn)
    have hsq : (2 * (L * D + ‖A X1‖ + σ) * sqrt εQ_bar) ^ 2 =
        εQ_bar * (2 * (L * D + ‖A X1‖ + σ)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hεQ_nn]; ring
    dsimp only [W]; nlinarith [show 0 ≤ 2 * (L * D + ‖A X1‖ + σ) * sqrt εQ_bar * σ by positivity]
  have hm2 := mul_le_mul_of_nonneg_left (le_trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_right hsum_le hK_pos.le)) hT_pos.le)
      (le_of_eq (sqrt_mul_sq_div_div hT_pos hK_pos (by dsimp only [W]; positivity))))
    (by dsimp only [C0]; positivity : 0 ≤ 3 * C0 + D)
  dsimp only [W] at hm2; rw [← mul_div_assoc (3 * C0 + D), ← mul_div_assoc (3 * C0 + D)] at hm2
  exact add_le_add_right hm2 _

/-- Heterogeneous multi-stage specialization of quantized Hilbert-projected QODA convergence under
absolute noise in terms of `sqrt (avgQuantVar J T Tmj εQ)`. -/
theorem them_abs_noise_convergence_general_avgQuantVar {d M R : ℕ} (hd : 0 < d)
    (S : ℕ → LayerQuantScheme d M) {q : ℝ} (hq : 1 ≤ q) {J : Fin R → ℕ}
    (stage : ℕ → Σ m : Fin R, Fin (J m)) (εQ : ∀ m : Fin R, Fin (J m) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {Xcal : Set (EuclideanSpace ℝ (Fin d))} {xStar X1 : EuclideanSpace ℝ (Fin d)}
    {L D σ η0 : ℝ} {K T : ℕ}
    (hX_ne : Xcal.Nonempty) (hX_comp : IsCompact Xcal) (hX_conv : Convex ℝ Xcal)
    (hX1 : X1 ∈ Xcal) (hxStar : xStar ∈ Xcal) (hmono : IsMonotoneOperator A)
    (hL : IsLipschitzOperator L A) (hsol : IsVISolution A xStar) (hD_nn : 0 ≤ D)
    (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D) (hσ : 0 ≤ σ) (hU : IsAbsoluteNoise μ U σ)
    (hU_meas : StronglyMeasurableNoise U) (hK : 1 ≤ K) (hT : 1 ≤ T) (hη0 : 0 < η0)
    (hεQ_nn : ∀ (m : Fin R) (j : Fin (J m)), 0 ≤ εQ m j)
    (hS : ∀ t ∈ Icc 1 T, (S (t - 1)).varianceBoundCoeff q ≤ εQ (stage t).1 (stage t).2) :
    let Tmj : ∀ m : Fin R, Fin (J m) → ℝ :=
      fun m j ↦ (((Icc 1 T).filter fun t ↦ stage t = ⟨m, j⟩).card : ℝ)
    let εQ_bar := avgQuantVar J (T : ℝ) Tmj εQ
    let proj := hilbertProjection Xcal hX_ne hX_comp.isComplete hX_conv
    let ν := fun _ : ℕ ↦ nodeBatchMeasure (μ.prod (coinMeasure d)) K
    let C0 := D ^ 2 / (2 * η0) + 6 * D + 4 * η0
    let M0 := 1 + 2 * ‖A X1‖ ^ 2 + 16 * L ^ 2 * η0 * C0
    Integrable (fun ω ↦ restrictedGap A Xcal
      (projQodaErgodicMidpoint proj X1 η0 (quantizedBatchOracle S q A U) T ω))
      (runHistoryMeasure ν T) ∧
    (∫ ω, restrictedGap A Xcal
        (projQodaErgodicMidpoint proj X1 η0 (quantizedBatchOracle S q A U) T ω)
        ∂runHistoryMeasure ν T) ≤
      (C0 * M0) / (T : ℝ) +
        (3 * C0 + D) * (2 * (L * D + ‖A X1‖ + σ) * sqrt εQ_bar + σ) /
          sqrt ((T : ℝ) * (K : ℝ)) := by
  intro Tmj εQ_bar
  have hεQ_bar_nn : 0 ≤ εQ_bar := by
    dsimp only [εQ_bar]; rw [avgQuantVar_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hεQ_nn m j))
  have hS_bar : (1 / (T : ℝ)) * (∑ t ∈ Icc 1 T, (S (t - 1)).varianceBoundCoeff q) ≤ εQ_bar := by
    dsimp only [εQ_bar]; rw [avgQuantVar_def]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ t ∈ Icc 1 T, (S (t - 1)).varianceBoundCoeff q
        ≤ ∑ t ∈ Icc 1 T, εQ (stage t).1 (stage t).2 := Finset.sum_le_sum hS
      _ = ∑ m : Fin R, ∑ j : Fin (J m), Tmj m j * εQ m j :=
        (sum_stage_filter_card_mul stage εQ T).symm
  exact them_abs_noise_convergence_general hd S hq hX_ne hX_comp hX_conv hX1 hxStar hmono hL hsol
    hD_nn hD hσ hU hU_meas hK hT hη0 hεQ_bar_nn hS_bar
end AbsoluteNoiseConvergence

/-! ### 2. Unconditional Fast Convergence Under Relative Noise and Cocoercivity -/

section RelativeNoiseConvergence
private theorem rel_noise_master_convergence {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {A : E → E} {Xcal : Set E} {xStar X1 : E} {β D σ_eff η0 : ℝ} {K T : ℕ}
    {G : ℕ → E → Ω₀ → E}
    (hX_ne : Xcal.Nonempty) (hβ : IsCocoerciveOperator β A) (hsol : IsVISolution A xStar)
    (hD_nn : 0 ≤ D) (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D) (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hσ_eff : 0 ≤ σ_eff) (hη0_pos : 0 < η0)
    (hη0_le : η0 ≤ β / (4 * (1 + σ_eff / (K : ℝ)))) (hreg : IsRegularStageOracle μ₀ A G)
    (hvar : ∀ t ∈ Icc 1 T, ∀ x : E,
      (∫ ω₀, ‖G (t - 1) x ω₀ - A x‖ ^ 2 ∂μ₀) ≤ σ_eff * ‖A x‖ ^ 2) :
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ₀ K
    let MZ := 1 + 4 * (1 + σ_eff / (K : ℝ)) * ‖X1 - xStar‖ ^ 2 / (β * η0)
    Integrable (fun ω ↦ restrictedGap A Xcal
      (qodaErgodicMidpoint X1 η0 (stageBatchOracle K G) T ω)) (runHistoryMeasure ν T) ∧
    (∫ ω, restrictedGap A Xcal (qodaErgodicMidpoint X1 η0 (stageBatchOracle K G) T ω)
        ∂runHistoryMeasure ν T) ≤
      (1 / (T : ℝ)) * (((D ^ 2 + ‖X1 - xStar‖ ^ 2) / (2 * η0)) * MZ +
        D * sqrt ((σ_eff / (K : ℝ)) * (‖X1 - xStar‖ ^ 2 / (β * η0)) * MZ)) := by
  intro ν MZ
  let μT := runHistoryMeasure ν T; let Λ := 1 + σ_eff / (K : ℝ)
  have hβ_pos := hβ.pos; have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΛ_pos : 0 < Λ := by dsimp only [Λ]; positivity
  let vhat := fun ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T ↦
    projQodaFeedback id X1 η0 (stageBatchOracle K G) ω
  let xhalf := fun ω t ↦ projOdaMidpointX id X1 (scaledAvgStepsize η0 (vhat ω))
    (scaledAvgStepsize η0 (vhat ω)) (vhat ω) t
  let uStep := fun ω t ↦ avgFeedback (vhat ω) t - A (xhalf ω t)
  let invStep := fun ω ↦ η0 / scaledAvgStepsize η0 (vhat ω) (T + 1)
  rcases projQoda_stage_moment_bounds (proj := id) LipschitzWith.id rfl
      (fun _ ↦ Set.mem_univ _) hβ.isLipschitzOperator hη0_pos hreg hK T (fun _ ↦ 0)
      (fun t ht x _ ↦ by simpa only [add_zero] using hvar t ht x) with
    ⟨hA_int, hA_eq, _, _, hV_int, hV_eq, hstep_ev, hSU_le0, hzero_in,
      hinv_int, hinv2_int, h1_le_inv, hinv2_le⟩
  let eA := fun t ↦ ∫ ω, ‖A (xhalf ω t)‖ ^ 2 ∂μT
  let eU := fun t ↦ ∫ ω, ‖uStep ω t‖ ^ 2 ∂μT
  let eV := fun t ↦ ∫ ω, ‖avgFeedback (vhat ω) t‖ ^ 2 ∂μT
  have heU_sum : (∑ t ∈ Icc 1 T, eU t) ≤ (σ_eff / (K : ℝ)) * ∑ t ∈ Icc 1 T, eA t := by
    simpa only [Finset.sum_const_zero, zero_div, add_zero] using hSU_le0
  have heV_sum : (∑ t ∈ Icc 1 T, eV t) ≤ Λ * ∑ t ∈ Icc 1 T, eA t := by
    have heq : (∑ t ∈ Icc 1 T, eV t) = (∑ t ∈ Icc 1 T, eA t) + ∑ t ∈ Icc 1 T, eU t := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t ht ↦ (hstep_ev t ht).1
    dsimp only [Λ]; linarith
  have htempl : ∀ (ω : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T) (p : E),
      (∑ t ∈ Icc 1 T, ⟪avgFeedback (vhat ω) t, xhalf ω t - p⟫) ≤
        (‖X1 - p‖ ^ 2 / (2 * η0)) * invStep ω +
          2 * η0 * ∑ t ∈ Icc 1 T, ‖avgFeedback (vhat ω) t‖ ^ 2 := fun ω p ↦ by
    let η := scaledAvgStepsize η0 (vhat ω)
    have htp := prop_template_B_avgFeedback X1 η η (vhat ω) hT
      (fun t _ ↦ scaledAvgStepsize_pos hη0_pos (vhat ω) (t + 1))
      (fun t _ ↦ scaledAvgStepsize_antitone hη0_pos.le (vhat ω) (Nat.le_succ t)) (fun _ _ ↦ rfl) p
    have hdrop : 0 ≤ ∑ t ∈ Icc 1 T,
        ‖odaPrimalX X1 η (vhat ω) t - odaMidpointX X1 η η (vhat ω) t‖ ^ 2 / (2 * η t) :=
      Finset.sum_nonneg fun t _ ↦ div_nonneg (sq_nonneg _)
        (mul_pos zero_lt_two (scaledAvgStepsize_pos hη0_pos (vhat ω) t)).le
    have hS2 : (∑ t ∈ Icc 1 T,
          (η t / 2) * ‖avgFeedback (vhat ω) t - avgFeedback (vhat ω) (t - 1)‖ ^ 2) ≤
        2 * η0 * ∑ t ∈ Icc 1 T, ‖avgFeedback (vhat ω) t‖ ^ 2 := by
      have h1 : (∑ t ∈ Icc 1 T,
            (η t / 2) * ‖avgFeedback (vhat ω) t - avgFeedback (vhat ω) (t - 1)‖ ^ 2) ≤
          (η0 / 2) * ∑ t ∈ Icc 1 T,
            ‖avgFeedback (vhat ω) t - avgFeedback (vhat ω) (t - 1)‖ ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ ↦
          mul_le_mul_of_nonneg_right (by linarith [scaledAvgStepsize_le hη0_pos.le (vhat ω) t])
            (sq_nonneg _)
      linarith [mul_le_mul_of_nonneg_left (sum_avgFeedback_diff_sq_le_four_mul
        (fun k ↦ projQodaFeedback_zero_step id X1 η0 (stageBatchOracle K G) ω k) T)
        (by positivity : 0 ≤ η0 / 2)]
    have hdiv : ‖X1 - p‖ ^ 2 / (2 * η (T + 1)) = (‖X1 - p‖ ^ 2 / (2 * η0)) * invStep ω := by
      have hηT := scaledAvgStepsize_pos hη0_pos (vhat ω) (T + 1)
      dsimp only [invStep, η]; field_simp [hη0_pos.ne', hηT.ne']
    change (∑ t ∈ Icc 1 T, ⟪avgFeedback (vhat ω) t, odaMidpointX X1 η η (vhat ω) t - p⟫) ≤ _
    linarith
  have hcoco : β * (∑ t ∈ Icc 1 T, eA t) ≤
      (‖X1 - xStar‖ ^ 2 / (2 * η0)) * (∫ ω, invStep ω ∂μT) + 2 * η0 * ∑ t ∈ Icc 1 T, eV t := by
    have hm := integral_mono (iAdd (hA_int.const_mul β) (hzero_in xStar).1)
      (iAdd (hinv_int.const_mul _) (hV_int.const_mul _)) fun ω ↦ le_trans (by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hc := hβ.mul_norm_sq_le_inner_of_isVISolution hsol (xhalf ω t)
        rw [show avgFeedback (vhat ω) t = A (xhalf ω t) + uStep ω t by
          dsimp only [uStep]; abel, inner_add_left,
          real_inner_comm (uStep ω t) (xhalf ω t - xStar)]; linarith) (htempl ω xStar)
    rwa [integral_add (hA_int.const_mul β) (hzero_in xStar).1, integral_const_mul, hA_eq,
      (hzero_in xStar).2, add_zero, integral_add (hinv_int.const_mul _) (hV_int.const_mul _),
      integral_const_mul, integral_const_mul, hV_eq] at hm
  have h2ηΛ : 2 * η0 * Λ ≤ β / 2 := by
    have h := mul_le_mul_of_nonneg_right hη0_le (by positivity : 0 ≤ 4 * Λ)
    have hr : (β / (4 * Λ)) * (4 * Λ) = β := div_mul_cancel₀ β (by positivity)
    dsimp only [Λ] at h ⊢; linarith
  have heA_le : (∑ t ∈ Icc 1 T, eA t) ≤
      (‖X1 - xStar‖ ^ 2 / (β * η0)) * (∫ ω, invStep ω ∂μT) := by
    have heA_nn : 0 ≤ ∑ t ∈ Icc 1 T, eA t :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_left (by
      nlinarith [mul_le_mul_of_nonneg_left heV_sum (by positivity : 0 ≤ 2 * η0),
        mul_le_mul_of_nonneg_right h2ηΛ heA_nn] :
      (β / 2) * (∑ t ∈ Icc 1 T, eA t) ≤
        (‖X1 - xStar‖ ^ 2 / (2 * η0)) * (∫ ω, invStep ω ∂μT)) (by positivity : 0 ≤ 2 / β)
    linarith [show (2 / β) * ((β / 2) * ∑ t ∈ Icc 1 T, eA t) = ∑ t ∈ Icc 1 T, eA t by
        field_simp [hβ_pos.ne'],
      show (2 / β) * ((‖X1 - xStar‖ ^ 2 / (2 * η0)) * (∫ ω, invStep ω ∂μT)) =
        (‖X1 - xStar‖ ^ 2 / (β * η0)) * (∫ ω, invStep ω ∂μT) by
          field_simp [hβ_pos.ne', hη0_pos.ne']]
  have heV_le : (∑ t ∈ Icc 1 T, eV t) ≤
      (Λ * ‖X1 - xStar‖ ^ 2 / (β * η0)) * (∫ ω, invStep ω ∂μT) := by
    linarith [mul_le_mul_of_nonneg_left heA_le hΛ_pos.le,
      show Λ * ((‖X1 - xStar‖ ^ 2 / (β * η0)) * (∫ ω, invStep ω ∂μT)) =
        (Λ * ‖X1 - xStar‖ ^ 2 / (β * η0)) * (∫ ω, invStep ω ∂μT) by ring]
  have hEZ : (∫ ω, invStep ω ∂μT) ≤ MZ := by
    have hself := expected_inv_stepsize_le_of_self_bound μT (c := 1) (M := MZ) zero_lt_one
      hinv_int hinv2_int (lt_of_lt_of_le zero_lt_one h1_le_inv) (by
        rw [one_mul]; dsimp only [MZ]
        have h4 := mul_le_mul_of_nonneg_left heV_le (zero_le_four : (0 : ℝ) ≤ 4)
        dsimp only [Λ] at h4
        have hr : 4 * ((1 + σ_eff / (K : ℝ)) * ‖X1 - xStar‖ ^ 2 / (β * η0) *
            (∫ ω, invStep ω ∂μT)) =
          (4 * (1 + σ_eff / (K : ℝ)) * ‖X1 - xStar‖ ^ 2 / (β * η0)) *
            (∫ ω, invStep ω ∂μT) := by ring
        nlinarith [h1_le_inv, hinv2_le])
    simpa only [div_one] using hself
  let R : RunHistory (fun _ ↦ NodeBatch Ω₀ K) T → ℝ := fun ω ↦ (D ^ 2 / (2 * η0)) * invStep ω +
    2 * η0 * ∑ t ∈ Icc 1 T, ‖avgFeedback (vhat ω) t‖ ^ 2
  have hgap := expected_restrictedGap_projQodaErgodicMidpoint_le (proj := id) LipschitzWith.id rfl
    hβ.isLipschitzOperator hη0_pos.le hreg hK hX_ne hβ.isMonotoneOperator hD_nn hD hT
    (iAdd (hinv_int.const_mul _) (hV_int.const_mul _)) fun ω p hp ↦ by
      have h1 : (‖X1 - p‖ ^ 2 / (2 * η0)) * invStep ω ≤ (D ^ 2 / (2 * η0)) * invStep ω :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (hD p hp) 2) (by positivity)) (div_pos hη0_pos (scaledAvgStepsize_pos hη0_pos
          (vhat ω) (T + 1))).le
      have hpt := htempl ω p
      change _ ≤ (D ^ 2 / (2 * η0)) * invStep ω +
        2 * η0 * ∑ t ∈ Icc 1 T, ‖avgFeedback (vhat ω) t‖ ^ 2; linarith
  refine ⟨hgap.1, le_trans hgap.2 ?_⟩
  have hER : (∫ ω, R ω ∂μT) ≤ ((D ^ 2 + ‖X1 - xStar‖ ^ 2) / (2 * η0)) * MZ := by
    dsimp only [R]; rw [integral_add (hinv_int.const_mul _) (hV_int.const_mul _),
      integral_const_mul, integral_const_mul, hV_eq]
    have h2eV : 2 * η0 * (∑ t ∈ Icc 1 T, eV t) ≤
        (‖X1 - xStar‖ ^ 2 / (2 * η0)) * (∫ ω, invStep ω ∂μT) := by
      have hm := mul_le_mul_of_nonneg_right h2ηΛ
        (div_nonneg (sq_nonneg ‖X1 - xStar‖) (by positivity : 0 ≤ β * η0))
      rw [show (β / 2) * (‖X1 - xStar‖ ^ 2 / (β * η0)) = ‖X1 - xStar‖ ^ 2 / (2 * η0) by
        field_simp [hβ_pos.ne', hη0_pos.ne']] at hm
      have hle1 := mul_le_mul_of_nonneg_left heV_le (by positivity : 0 ≤ 2 * η0)
      have hle2 := mul_le_mul_of_nonneg_right hm
        (by linarith [h1_le_inv] : 0 ≤ ∫ ω, invStep ω ∂μT)
      have hring : 2 * η0 * (Λ * ‖X1 - xStar‖ ^ 2 / (β * η0) * (∫ ω, invStep ω ∂μT)) =
          2 * η0 * Λ * (‖X1 - xStar‖ ^ 2 / (β * η0)) * (∫ ω, invStep ω ∂μT) := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hEZ (by positivity :
        0 ≤ (D ^ 2 + ‖X1 - xStar‖ ^ 2) / (2 * η0)),
      show (D ^ 2 / (2 * η0)) * (∫ ω, invStep ω ∂μT) +
        (‖X1 - xStar‖ ^ 2 / (2 * η0)) * (∫ ω, invStep ω ∂μT) =
        ((D ^ 2 + ‖X1 - xStar‖ ^ 2) / (2 * η0)) * (∫ ω, invStep ω ∂μT) by ring]
  have hEU : sqrt (∑ t ∈ Icc 1 T, eU t) ≤
      sqrt ((σ_eff / (K : ℝ)) * (‖X1 - xStar‖ ^ 2 / (β * η0)) * MZ) :=
    Real.sqrt_le_sqrt (le_trans heU_sum (by
      rw [mul_assoc (σ_eff / (K : ℝ))]
      exact mul_le_mul_of_nonneg_left (le_trans heA_le
        (mul_le_mul_of_nonneg_left hEZ (by positivity))) (by positivity)))
  change (1 / (T : ℝ)) * ((∫ ω, R ω ∂μT) + D * sqrt (∑ t ∈ Icc 1 T, eU t)) ≤ _
  exact mul_le_mul_of_nonneg_left (add_le_add hER (mul_le_mul_of_nonneg_left hEU hD_nn))
    (by positivity)

/-- Unconditional $\mathcal{O}(1 / T)$ expected restricted-gap convergence for uncompressed
$K$-node QODA under $\beta$-cocoercivity and relative noise. -/
theorem them_rel_noise_convergence_general_uncompressed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : E → E} {U : E → Ω → E} {Xcal : Set E} {xStar X1 : E} {β D σR η0 : ℝ} {K T : ℕ}
    (hX_ne : Xcal.Nonempty) (hβ : IsCocoerciveOperator β A) (hsol : IsVISolution A xStar)
    (hD_nn : 0 ≤ D) (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D)
    (hU : IsRelativeNoise μ A U σR) (hU_meas : StronglyMeasurableNoise U)
    (hK : 1 ≤ K) (hT : 1 ≤ T) (hη0_pos : 0 < η0)
    (hη0_le : η0 ≤ β / (4 * (1 + σR / (K : ℝ)))) :
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ K
    let MZ := 1 + 4 * (1 + σR / (K : ℝ)) * ‖X1 - xStar‖ ^ 2 / (β * η0)
    Integrable (fun ω ↦ restrictedGap A Xcal
      (qodaErgodicMidpoint X1 η0 (uncompressedBatchOracle A U) T ω)) (runHistoryMeasure ν T) ∧
    (∫ ω, restrictedGap A Xcal (qodaErgodicMidpoint X1 η0 (uncompressedBatchOracle A U) T ω)
        ∂runHistoryMeasure ν T) ≤
      (1 / (T : ℝ)) * (((D ^ 2 + ‖X1 - xStar‖ ^ 2) / (2 * η0)) * MZ +
        D * sqrt ((σR / (K : ℝ)) * (‖X1 - xStar‖ ^ 2 / (β * η0)) * MZ)) := by
  intro ν MZ; rw [uncompressedBatchOracle_eq_stageBatchOracle]
  exact rel_noise_master_convergence (σ_eff := σR) hX_ne hβ hsol hD_nn hD hK hT hU.nonneg hη0_pos
    hη0_le (isRegularStageOracle_uncompressed (c₁ := 1 + σR) (c₂ := 0) hβ.isLipschitzOperator
      hU_meas (by linarith [hU.nonneg]) le_rfl fun x ↦ ⟨hU.integrable x, hU.mean_zero x,
        hU.integrable_norm_sq x, by simpa only [add_zero] using
          hU.expected_norm_sq_stochasticDualVector_le x⟩)
    fun _ _ x ↦ by simpa only [stochasticDualVector_sub_operator] using hU.variance_le x

/-- Specialization of uncompressed relative-noise QODA convergence when $x^\star \in \mathcal{X}$
and $\eta_0 = \frac{\beta}{4(1 + \sigma_R / K)}$. -/
theorem them_rel_noise_convergence_general_uncompressed_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : E → E} {U : E → Ω → E} {Xcal : Set E} {xStar X1 : E} {β D σR : ℝ} {K T : ℕ}
    (hX_ne : Xcal.Nonempty) (hxStar : xStar ∈ Xcal) (hβ : IsCocoerciveOperator β A)
    (hsol : IsVISolution A xStar) (hD_nn : 0 ≤ D) (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D)
    (hU : IsRelativeNoise μ A U σR) (hU_meas : StronglyMeasurableNoise U)
    (hK : 1 ≤ K) (hT : 1 ≤ T) :
    let Λ := 1 + σR / (K : ℝ)
    let η0 := β / (4 * Λ)
    let ν := fun _ : ℕ ↦ nodeBatchMeasure μ K
    let MZ := 1 + 16 * Λ ^ 2 * D ^ 2 / β ^ 2
    Integrable (fun ω ↦ restrictedGap A Xcal
      (qodaErgodicMidpoint X1 η0 (uncompressedBatchOracle A U) T ω)) (runHistoryMeasure ν T) ∧
    (∫ ω, restrictedGap A Xcal (qodaErgodicMidpoint X1 η0 (uncompressedBatchOracle A U) T ω)
        ∂runHistoryMeasure ν T) ≤
      (1 / (T : ℝ)) * ((4 * Λ * D ^ 2 / β) * MZ +
        D ^ 2 * sqrt ((4 * (σR / (K : ℝ)) * Λ / β ^ 2) * MZ)) := by
  intro Λ η0 ν MZ; have hσR := hU.nonneg; have hβ_pos := hβ.pos
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΛ_pos : 0 < Λ := by dsimp only [Λ]; positivity
  have hη0_pos : 0 < η0 := by dsimp only [η0]; positivity
  have hm := them_rel_noise_convergence_general_uncompressed hX_ne hβ hsol hD_nn hD hU hU_meas hK
    hT hη0_pos le_rfl
  refine ⟨hm.1, le_trans hm.2 ?_⟩
  have hDs : ‖X1 - xStar‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hD xStar hxStar) 2
  have hMZ : 1 + 4 * Λ * ‖X1 - xStar‖ ^ 2 / (β * η0) ≤ MZ := by
    rw [show 4 * Λ * ‖X1 - xStar‖ ^ 2 / (β * η0) = 16 * Λ ^ 2 * ‖X1 - xStar‖ ^ 2 / β ^ 2 by
      dsimp only [η0]; field_simp [hβ_pos.ne', hΛ_pos.ne']; ring]
    dsimp only [MZ]; nlinarith [div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hDs (by positivity : 0 ≤ 16 * Λ ^ 2)) (sq_nonneg β)]
  have hMZ0 : 0 ≤ 1 + 4 * Λ * ‖X1 - xStar‖ ^ 2 / (β * η0) := by positivity
  have ht1 : ((D ^ 2 + ‖X1 - xStar‖ ^ 2) / (2 * η0)) *
      (1 + 4 * Λ * ‖X1 - xStar‖ ^ 2 / (β * η0)) ≤ (4 * Λ * D ^ 2 / β) * MZ :=
    mul_le_mul (by
      rw [show 4 * Λ * D ^ 2 / β = (2 * D ^ 2) / (2 * η0) by
        dsimp only [η0]; field_simp [hβ_pos.ne', hΛ_pos.ne']]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)) hMZ hMZ0 (by positivity)
  have ht2 : D * sqrt ((σR / (K : ℝ)) * (‖X1 - xStar‖ ^ 2 / (β * η0)) *
      (1 + 4 * Λ * ‖X1 - xStar‖ ^ 2 / (β * η0))) ≤
      D ^ 2 * sqrt ((4 * (σR / (K : ℝ)) * Λ / β ^ 2) * MZ) := by
    have h1 : ‖X1 - xStar‖ ^ 2 / (β * η0) ≤ D ^ 2 * (4 * Λ / β ^ 2) := by
      rw [show D ^ 2 * (4 * Λ / β ^ 2) = D ^ 2 / (β * η0) by
        dsimp only [η0]; field_simp [hβ_pos.ne', hΛ_pos.ne']]
      exact div_le_div_of_nonneg_right hDs (by positivity)
    have hs := Real.sqrt_le_sqrt (le_trans (mul_le_mul
        (mul_le_mul_of_nonneg_left h1 (by positivity)) hMZ hMZ0 (by positivity))
        (by ring_nf; exact le_rfl) :
      (σR / (K : ℝ)) * (‖X1 - xStar‖ ^ 2 / (β * η0)) * (1 + 4 * Λ * ‖X1 - xStar‖ ^ 2 / (β * η0)) ≤
        D ^ 2 * ((4 * (σR / (K : ℝ)) * Λ / β ^ 2) * MZ))
    rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD_nn] at hs
    nlinarith [mul_le_mul_of_nonneg_left hs hD_nn]
  exact mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity)

/-- Unconditional $\mathcal{O}(1 / T)$ expected restricted-gap convergence for multi-stage
layer-wise quantized $K$-node QODA on `EuclideanSpace ℝ (Fin d)` under $\beta$-cocoercivity and
relative noise. -/
theorem them_rel_noise_convergence_general {d M : ℕ} (hd : 0 < d) (S : ℕ → LayerQuantScheme d M)
    {q : ℝ} (hq : 1 ≤ q) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {Xcal : Set (EuclideanSpace ℝ (Fin d))} {xStar X1 : EuclideanSpace ℝ (Fin d)}
    {β D σR εQ_sup η0 : ℝ} {K T : ℕ}
    (hX_ne : Xcal.Nonempty) (hβ : IsCocoerciveOperator β A) (hsol : IsVISolution A xStar)
    (hD_nn : 0 ≤ D) (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D)
    (hU : IsRelativeNoise μ A U σR) (hU_meas : StronglyMeasurableNoise U)
    (hK : 1 ≤ K) (hT : 1 ≤ T) (hεQ_nn : 0 ≤ εQ_sup)
    (hS : ∀ t ∈ Icc 1 T, (S (t - 1)).varianceBoundCoeff q ≤ εQ_sup) (hη0_pos : 0 < η0)
    (hη0_le : η0 ≤ β / (4 * (1 + (εQ_sup * σR + εQ_sup + σR) / (K : ℝ)))) :
    let σ_eff := εQ_sup * σR + εQ_sup + σR
    let ν := fun _ : ℕ ↦ nodeBatchMeasure (μ.prod (coinMeasure d)) K
    let MZ := 1 + 4 * (1 + σ_eff / (K : ℝ)) * ‖X1 - xStar‖ ^ 2 / (β * η0)
    Integrable (fun ω ↦ restrictedGap A Xcal
      (qodaErgodicMidpoint X1 η0 (quantizedBatchOracle S q A U) T ω)) (runHistoryMeasure ν T) ∧
    (∫ ω, restrictedGap A Xcal (qodaErgodicMidpoint X1 η0 (quantizedBatchOracle S q A U) T ω)
        ∂runHistoryMeasure ν T) ≤
      (1 / (T : ℝ)) * (((D ^ 2 + ‖X1 - xStar‖ ^ 2) / (2 * η0)) * MZ +
        D * sqrt ((σ_eff / (K : ℝ)) * (‖X1 - xStar‖ ^ 2 / (β * η0)) * MZ)) := by
  intro σ_eff ν MZ; rw [quantizedBatchOracle_eq_stageBatchOracle]; have hσR := hU.nonneg
  exact rel_noise_master_convergence (σ_eff := σ_eff) hX_ne hβ hsol hD_nn hD hK hT
    (by dsimp only [σ_eff]; positivity) hη0_pos hη0_le
    (isRegularStageOracle_quantized (c₁ := 1 + σR) (c₂ := 0) S hq hβ.isLipschitzOperator hU_meas
      (by linarith) le_rfl fun x ↦ ⟨hU.integrable x, hU.mean_zero x, hU.integrable_norm_sq x,
        by simpa only [add_zero] using hU.expected_norm_sq_stochasticDualVector_le x⟩)
    fun t ht x ↦ by
      rw [(quantSample_prod_properties (S (t - 1)) hq A hU_meas x (hU.integrable x)
        (hU.integrable_norm_sq x) (hU.mean_zero x)).2.2.2.2.2]
      exact le_trans (hU.expected_layerQuantEuclidean_sub_operator_le hd (S (t - 1)) hq x)
        (mul_le_mul_of_nonneg_right (by dsimp only [σ_eff]; nlinarith [hS t ht]) (sq_nonneg _))

/-- Heterogeneous multi-stage specialization of quantized QODA fast convergence under relative
noise and $\beta$-cocoercivity, bounding `avgQuantVar` by the per-step envelope `εQ_sup`. -/
theorem them_rel_noise_convergence_general_multistage {d M R : ℕ} (hd : 0 < d)
    (S : ℕ → LayerQuantScheme d M) {q : ℝ} (hq : 1 ≤ q) {J : Fin R → ℕ}
    (stage : ℕ → Σ m : Fin R, Fin (J m)) (εQ : ∀ m : Fin R, Fin (J m) → ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {U : EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)}
    {Xcal : Set (EuclideanSpace ℝ (Fin d))} {xStar X1 : EuclideanSpace ℝ (Fin d)}
    {β D σR η0 : ℝ} {K T : ℕ}
    (hX_ne : Xcal.Nonempty) (hβ : IsCocoerciveOperator β A) (hsol : IsVISolution A xStar)
    (hD_nn : 0 ≤ D) (hD : ∀ p ∈ Xcal, ‖X1 - p‖ ≤ D)
    (hU : IsRelativeNoise μ A U σR) (hU_meas : StronglyMeasurableNoise U)
    (hK : 1 ≤ K) (hT : 1 ≤ T)
    (hεQ_nn : ∀ (m : Fin R) (j : Fin (J m)), 0 ≤ εQ m j)
    (hS : ∀ t ∈ Icc 1 T, (S (t - 1)).varianceBoundCoeff q ≤ εQ (stage t).1 (stage t).2)
    (hη0_pos : 0 < η0)
    (hη0_le : η0 ≤ β / (4 * (1 +
      (((Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩ fun t ↦ εQ (stage t).1 (stage t).2) *
        σR + ((Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
          fun t ↦ εQ (stage t).1 (stage t).2) + σR) / (K : ℝ)))) :
    let Tmj : ∀ m : Fin R, Fin (J m) → ℝ :=
      fun m j ↦ (((Icc 1 T).filter fun t ↦ stage t = ⟨m, j⟩).card : ℝ)
    let εQ_sup := (Icc 1 T).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
      fun t ↦ εQ (stage t).1 (stage t).2
    let σ_eff := εQ_sup * σR + εQ_sup + σR
    let ν := fun _ : ℕ ↦ nodeBatchMeasure (μ.prod (coinMeasure d)) K
    let MZ := 1 + 4 * (1 + σ_eff / (K : ℝ)) * ‖X1 - xStar‖ ^ 2 / (β * η0)
    avgQuantVar J (T : ℝ) Tmj εQ ≤ εQ_sup ∧
    Integrable (fun ω ↦ restrictedGap A Xcal
      (qodaErgodicMidpoint X1 η0 (quantizedBatchOracle S q A U) T ω)) (runHistoryMeasure ν T) ∧
    (∫ ω, restrictedGap A Xcal (qodaErgodicMidpoint X1 η0 (quantizedBatchOracle S q A U) T ω)
        ∂runHistoryMeasure ν T) ≤
      (1 / (T : ℝ)) * (((D ^ 2 + ‖X1 - xStar‖ ^ 2) / (2 * η0)) * MZ +
        D * sqrt ((σ_eff / (K : ℝ)) * (‖X1 - xStar‖ ^ 2 / (β * η0)) * MZ)) := by
  intro Tmj εQ_sup σ_eff ν MZ
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_mem : (1 : ℕ) ∈ Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, hT⟩
  have hεQ_sup_nn : 0 ≤ εQ_sup :=
    le_trans (hεQ_nn (stage 1).1 (stage 1).2)
      (Finset.le_sup' (fun s ↦ εQ (stage s).1 (stage s).2) h1_mem)
  have hS_sup : ∀ t ∈ Icc 1 T, (S (t - 1)).varianceBoundCoeff q ≤ εQ_sup := fun t ht ↦
    le_trans (hS t ht) (Finset.le_sup' (fun s ↦ εQ (stage s).1 (stage s).2) ht)
  have havg_le : avgQuantVar J (T : ℝ) Tmj εQ ≤ εQ_sup := by
    rw [avgQuantVar_def, sum_stage_filter_card_mul]
    have hsum : (∑ t ∈ Icc 1 T, εQ (stage t).1 (stage t).2) ≤ (T : ℝ) * εQ_sup := by
      calc ∑ t ∈ Icc 1 T, εQ (stage t).1 (stage t).2
          ≤ ∑ _ ∈ Icc 1 T, εQ_sup := Finset.sum_le_sum fun t ht ↦
            Finset.le_sup' (fun s ↦ εQ (stage s).1 (stage s).2) ht
        _ = (T : ℝ) * εQ_sup := by simp [Nat.card_Icc, nsmul_eq_mul]
    rw [one_div_mul_eq_div, div_le_iff₀ hT_pos]; linarith
  exact ⟨havg_le, them_rel_noise_convergence_general hd S hq hX_ne hβ hsol hD_nn hD hU
    hU_meas hK hT hεQ_sup_nn hS_sup hη0_pos hη0_le⟩
end RelativeNoiseConvergence

/-! ### 3. Concrete Counterexamples for Source Discrepancies -/

section ErrataCounterexamples
private lemma shift_half_regular :
    let A : ℝ → ℝ := fun x ↦ x - 1 / 2
    IsMonotoneOperator A ∧ IsLipschitzOperator 1 A ∧ IsCocoerciveOperator 1 A ∧
      IsVISolution A (1 / 2) ∧ (1 / 16 : ℝ) ≤ restrictedGap A (Set.Icc (-1 : ℝ) 1) 0 := by
  intro A
  have hcoco : IsCocoerciveOperator 1 A := (isCocoerciveOperator_iff 1 A).mpr ⟨zero_lt_one,
    fun x y ↦ by
      rw [show A x - A y = x - y by dsimp only [A]; ring, one_mul, Real.norm_eq_abs, sq_abs]
      simp only [RCLike.inner_apply, conj_trivial]; nlinarith⟩
  have hlip : IsLipschitzOperator 1 A := by simpa only [one_div_one] using hcoco.isLipschitzOperator
  have hgap : (1 / 16 : ℝ) ≤ restrictedGap A (Set.Icc (-1 : ℝ) 1) 0 := by
    have hle := le_restrictedGap_of_mem (x := (1 / 4 : ℝ))
      (show (1 / 4 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩)
      (bddAbove_restrictedGap_image_of_isCompact (X := Set.Icc (-1 : ℝ) 1) isCompact_Icc
        hlip.continuous.continuousOn 0)
    linarith [show ⟪A (1 / 4), (0 : ℝ) - 1 / 4⟫ = 1 / 16 by
      dsimp only [A]; simp only [RCLike.inner_apply, conj_trivial]; norm_num]
  exact ⟨hcoco.isMonotoneOperator, hlip, hcoco,
    (isVISolution_iff_eq_zero A (1 / 2)).mpr (by dsimp only [A]; ring), hgap⟩
private lemma double_op_regular :
    let A : ℝ → ℝ := fun x ↦ 2 * x
    IsMonotoneOperator A ∧ IsLipschitzOperator 2 A ∧ IsCocoerciveOperator (1 / 2) A ∧
      IsVISolution A 0 := by
  intro A
  have hcoco : IsCocoerciveOperator (1 / 2) A := (isCocoerciveOperator_iff (1 / 2) A).mpr
    ⟨by norm_num, fun x y ↦ by
      rw [show A x - A y = 2 * (x - y) by dsimp only [A]; ring, Real.norm_eq_abs, sq_abs]
      simp only [RCLike.inner_apply, conj_trivial]; nlinarith⟩
  exact ⟨hcoco.isMonotoneOperator, (isLipschitzOperator_iff 2 A).mpr ⟨zero_lt_two, fun x y ↦ by
      rw [show A x - A y = 2 * (x - y) by dsimp only [A]; ring, norm_mul, Real.norm_ofNat]⟩,
    hcoco, (isVISolution_iff_eq_zero A 0).mpr (by dsimp only [A]; ring)⟩

/-- Counterexample on $\mathbb{R}$ showing that when $\sigma = 0$ and $\widehat{\varepsilon_Q} = 0$,
noiseless projected QODA at $T = K = 1$ has strictly positive expected restricted gap while a
purely multiplicative $(\sigma + \widehat{\varepsilon_Q})$ numerator vanishes. -/
theorem errata_abs_noise_zero_numerator_counterexample :
    ∃ (A : ℝ → ℝ) (Xcal : Set ℝ) (xStar : ℝ) (hX_ne : Xcal.Nonempty) (hX_comp : IsCompact Xcal)
      (hX_conv : Convex ℝ Xcal),
      (0 : ℝ) ∈ Xcal ∧ xStar ∈ Xcal ∧ Xcal ∈ 𝓝 xStar ∧
      IsMonotoneOperator A ∧ IsLipschitzOperator 1 A ∧
      IsVISolution A xStar ∧ (∀ p ∈ Xcal, ‖(0 : ℝ) - p‖ ≤ 1) ∧
      IsAbsoluteNoise (Measure.dirac PUnit.unit) (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ)) 0 ∧
      let proj := hilbertProjection Xcal hX_ne hX_comp.isComplete hX_conv
      let ν := fun _ : ℕ ↦ nodeBatchMeasure (Measure.dirac PUnit.unit) 1
      ((1 * 1 + ‖A 0‖ + 0) * 0 + 0) * 1 ^ 2 * 1 ^ 2 / sqrt ((1 : ℝ) * 1) <
        ∫ ω, restrictedGap A Xcal
          (projQodaErgodicMidpoint proj 0 1
            (uncompressedBatchOracle A (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) 1 ω)
          ∂runHistoryMeasure ν 1 := by
  let A : ℝ → ℝ := fun x ↦ x - 1 / 2; let Xcal : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hX_ne : Xcal.Nonempty := ⟨0, by simp [Xcal]⟩; have h0_mem : (0 : ℝ) ∈ Xcal := by simp [Xcal]
  have hreg := shift_half_regular
  refine ⟨A, Xcal, 1 / 2, hX_ne, isCompact_Icc, convex_Icc (-1) 1, h0_mem,
    ⟨by norm_num, by norm_num⟩, Icc_mem_nhds (by norm_num) (by norm_num),
    hreg.1, hreg.2.1, hreg.2.2.2.1, fun p hp ↦ by
      rwa [zero_sub, norm_neg, Real.norm_eq_abs, abs_le],
    ⟨fun _ ↦ integrable_zero _ _ _, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩, ?_⟩
  let proj := hilbertProjection Xcal hX_ne isCompact_Icc.isComplete (convex_Icc (-1) 1)
  have hfix := hilbertProjection_eq_self hX_ne isCompact_Icc.isComplete (convex_Icc (-1) 1) h0_mem
  have hcongr : (fun ω : RunHistory (fun _ ↦ NodeBatch PUnit 1) 1 ↦ restrictedGap A Xcal
      (projQodaErgodicMidpoint proj 0 1 (uncompressedBatchOracle A (fun (_ : ℝ) (_ : PUnit) ↦
        (0 : ℝ))) 1 ω)) = fun _ ↦ restrictedGap A Xcal 0 := funext fun ω ↦ congrArg _ (by
    rw [projQodaErgodicMidpoint_def, ergodicMidpoint_def, Finset.Icc_self, Finset.sum_singleton,
      Nat.cast_one, one_div_one, one_smul]
    exact projOdaMidpointX_one_of_zero hfix _ _ (fun k ↦ projQodaFeedback_zero_step proj 0 1 _ ω k))
  dsimp only; rw [hcongr, integral_const, probReal_univ, one_smul]
  linarith [hreg.2.2.2.2,
    show ((1 * 1 + ‖A 0‖ + 0) * 0 + 0) * 1 ^ 2 * 1 ^ 2 / sqrt ((1 : ℝ) * 1) = 0 by norm_num]

/-- Counterexample on $\mathbb{R}$ showing that when $\sigma_R = 0$ and
$\overline{\varepsilon_Q} = 0$, noiseless QODA at $T = K = 1$ has strictly positive expected
restricted gap while $(\sigma_R \overline{\varepsilon_Q} + \overline{\varepsilon_Q} + \sigma_R)
D^2 / (T K) = 0$. -/
theorem errata_rel_noise_zero_numerator_counterexample {η0 : ℝ} :
    ∃ (A : ℝ → ℝ) (Xcal : Set ℝ) (xStar : ℝ),
      Xcal.Nonempty ∧ IsCompact Xcal ∧ xStar ∈ Xcal ∧ Xcal ∈ 𝓝 xStar ∧
      IsMonotoneOperator A ∧
      IsLipschitzOperator 1 A ∧ IsCocoerciveOperator 1 A ∧ IsVISolution A xStar ∧
      (∀ p ∈ Xcal, ‖(0 : ℝ) - p‖ ≤ 1) ∧
      IsRelativeNoise (Measure.dirac PUnit.unit) A (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ)) 0 ∧
      let ν := fun _ : ℕ ↦ nodeBatchMeasure (Measure.dirac PUnit.unit) 1
      (0 * 0 + 0 + 0) * (1 : ℝ) ^ 2 / ((1 : ℝ) * 1) <
        ∫ ω, restrictedGap A Xcal
          (qodaErgodicMidpoint 0 η0
            (uncompressedBatchOracle A (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ))) 1 ω)
          ∂runHistoryMeasure ν 1 := by
  let A : ℝ → ℝ := fun x ↦ x - 1 / 2; let Xcal : Set ℝ := Set.Icc (-1 : ℝ) 1
  have hreg := shift_half_regular
  refine ⟨A, Xcal, 1 / 2, ⟨0, by simp [Xcal]⟩, isCompact_Icc, ⟨by norm_num, by norm_num⟩,
    Icc_mem_nhds (by norm_num) (by norm_num),
    hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2.1, fun p hp ↦ by
      rwa [zero_sub, norm_neg, Real.norm_eq_abs, abs_le],
    ⟨le_rfl, fun _ ↦ integrable_zero _ _ _, fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩, ?_⟩
  have hcongr : (fun ω : RunHistory (fun _ ↦ NodeBatch PUnit 1) 1 ↦ restrictedGap A Xcal
      (qodaErgodicMidpoint 0 η0 (uncompressedBatchOracle A (fun (_ : ℝ) (_ : PUnit) ↦ (0 : ℝ)))
        1 ω)) = fun _ ↦ restrictedGap A Xcal 0 := funext fun ω ↦ congrArg _ (by
    rw [qodaErgodicMidpoint_def, projQodaErgodicMidpoint_def, ergodicMidpoint_def,
      Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_div_one, one_smul]
    exact projOdaMidpointX_one_of_zero rfl _ _ (fun k ↦ projQodaFeedback_zero_step id 0 η0 _ ω k))
  dsimp only; rw [hcongr, integral_const, probReal_univ, one_smul]; linarith [hreg.2.2.2.2]

/-- Counterexample on $\mathbb{R}$ showing that unconstrained QODA midpoints can exit compact
convex $\mathcal{X} = [-1/2, 1]$ and violate $\|X_{5/2} - X_{3/2}\|^2 \le D^2$ ($D = 3/2$) even
under noiseless feedback. -/
theorem errata_lipschitz_obs_iterate_excursion_counterexample :
    ∃ (A : ℝ → ℝ) (Xcal : Set ℝ) (xStar X1 : ℝ) (Vhat : ℕ → Fin 1 → ℝ),
      IsCompact Xcal ∧ Convex ℝ Xcal ∧ X1 ∈ Xcal ∧ xStar ∈ Xcal ∧ Xcal ∈ 𝓝 xStar ∧
      IsMonotoneOperator A ∧ IsLipschitzOperator 2 A ∧ IsVISolution A xStar ∧
      (∀ p ∈ Xcal, ‖X1 - p‖ ≤ 3 / 2) ∧ (∀ k : Fin 1, Vhat 0 k = 0) ∧
      let η := generalStepsize 1 Vhat
      (∀ k : Fin 1, Vhat 1 k = A (odaMidpointX X1 η η Vhat 1)) ∧
      odaMidpointX X1 η η Vhat 2 ∉ Xcal ∧
      (3 / 2 : ℝ) ^ 2 < ‖odaMidpointX X1 η η Vhat 2 - odaMidpointX X1 η η Vhat 1‖ ^ 2 := by
  let A : ℝ → ℝ := fun x ↦ 2 * x; let Xcal : Set ℝ := Set.Icc (-1 / 2 : ℝ) 1
  let Vhat : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 0 else 2
  let η := generalStepsize 1 Vhat; have hreg := double_op_regular
  have hXh1 : odaMidpointX (1 : ℝ) η η Vhat 1 = 1 := odaMidpointX_one_of_zero 1 η η fun _ ↦ rfl
  refine ⟨A, Xcal, 0, 1, Vhat, isCompact_Icc, convex_Icc (-1 / 2) 1,
    ⟨by norm_num, le_rfl⟩, ⟨by norm_num, zero_le_one⟩,
    Icc_mem_nhds (by norm_num) (by norm_num),
    hreg.1, hreg.2.1, hreg.2.2.2, fun p hp ↦ by
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hp.2], by linarith [hp.1]⟩,
    fun _ ↦ rfl, ?_⟩
  have hinv := one_div_generalStepsize_succ 1 Vhat 1
  rw [Finset.Icc_self, Finset.sum_singleton, Fintype.sum_unique] at hinv
  dsimp only [Vhat] at hinv; norm_num at hinv
  have hη2 : η 2 = 1 / sqrt 5 := by dsimp only [η]; rw [one_div, ← hinv, inv_inv]
  have hY2 : odaDualY Vhat 2 = -2 := by
    rw [odaDualY_def]; change -∑ s ∈ Icc 1 1, avgFeedback Vhat s = -2
    rw [Finset.Icc_self, Finset.sum_singleton, avgFeedback_def, Fintype.sum_unique]
    dsimp only [Vhat]; norm_num
  have hXh2 : odaMidpointX (1 : ℝ) η η Vhat 2 = 1 - 4 / sqrt 5 := by
    rw [odaMidpointX_def, odaPrimalX_def, hY2, hη2]
    change 1 + _ - (1 / sqrt 5) • avgFeedback Vhat 1 = _
    rw [avgFeedback_def, Fintype.sum_unique]; dsimp only [Vhat]; simp [smul_eq_mul]; ring
  refine ⟨fun _ ↦ by rw [hXh1]; dsimp only [Vhat, A]; norm_num, fun hmem ↦ ?_, ?_⟩
  · rw [hXh2] at hmem; have h0 : (-1 / 2 : ℝ) ≤ 1 - 4 / sqrt 5 := hmem.1
    have hs5_pos : 0 < sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have h4 : 4 / sqrt 5 ≤ 3 / 2 := by linarith
    have h8 : 8 ≤ 3 * sqrt 5 := by
      have hm := mul_le_mul_of_nonneg_right h4 hs5_pos.le
      rw [div_mul_cancel₀ _ hs5_pos.ne'] at hm; linarith
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  · rw [hXh2, hXh1, show (1 - 4 / sqrt 5) - 1 = -(4 / sqrt 5) by ring, norm_neg,
      Real.norm_eq_abs, sq_abs, div_pow (4 : ℝ) (sqrt 5) 2, Real.sq_sqrt (by norm_num)]
    norm_num

/-- Counterexample on $\mathbb{R}$ showing that with unscaled $\eta_1 = 1$,
$\sum_{t=1}^1 \eta_t \|\hat{V}_{t+1/2} - \hat{V}_{t-1/2}\|^2$ can strictly exceed
$1 / \eta_2$ under $\beta$-cocoercivity and noiseless feedback. -/
theorem errata_rel_noise_unscaled_stepsize_counterexample :
    ∃ (A : ℝ → ℝ) (xStar X1 : ℝ) (Vhat : ℕ → Fin 1 → ℝ),
      IsMonotoneOperator A ∧ IsCocoerciveOperator (1 / 2) A ∧ IsVISolution A xStar ∧
      (∀ k : Fin 1, Vhat 0 k = 0) ∧
      let η := generalStepsize 1 Vhat
      (∀ k : Fin 1, Vhat 1 k = A (odaMidpointX X1 η η Vhat 1)) ∧
      1 / η (1 + 1) < ∑ t ∈ Icc 1 1,
        (η t / (1 : ℝ) ^ 2) * ∑ k : Fin 1, ‖Vhat t k - Vhat (t - 1) k‖ ^ 2 := by
  let A : ℝ → ℝ := fun x ↦ 2 * x; let Vhat : ℕ → Fin 1 → ℝ := fun t _ ↦ if t = 0 then 0 else 2
  let η := generalStepsize 1 Vhat; have hreg := double_op_regular
  have hXh1 : odaMidpointX (1 : ℝ) η η Vhat 1 = 1 := odaMidpointX_one_of_zero 1 η η fun _ ↦ rfl
  refine ⟨A, 0, 1, Vhat, hreg.1, hreg.2.2.1, hreg.2.2.2, fun _ ↦ rfl,
    fun _ ↦ by rw [hXh1]; dsimp only [Vhat, A]; norm_num, ?_⟩
  rw [Finset.Icc_self, Finset.sum_singleton, Fintype.sum_unique, generalStepsize_one,
    one_div_generalStepsize_succ 1 Vhat 1, Finset.Icc_self, Finset.sum_singleton,
    Fintype.sum_unique]; dsimp only [Vhat]; norm_num
  rw [(Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm]; exact Real.sqrt_lt_sqrt (by norm_num)
    (by norm_num)

/-- Counterexample on $\mathbb{R}$ showing that at $X_1 = x^\star = 0$ with $A(x) = x$ and zero
noise, the feedback sum vanishes identically whereas $1 / \eta_{T+1}^2 = 1 > 0$. -/
theorem errata_rel_noise_inv_stepsize_lower_counterexample {K T : ℕ} (hK : 1 ≤ K) {η0 : ℝ}
    (hη0 : 0 < η0) :
    let A : ℝ → ℝ := id
    let U : ℝ → PUnit → ℝ := fun _ _ ↦ 0
    let ν := fun _ : ℕ ↦ nodeBatchMeasure (Measure.dirac PUnit.unit) K
    IsMonotoneOperator A ∧ IsCocoerciveOperator 1 A ∧ IsVISolution A 0 ∧
      IsRelativeNoise (Measure.dirac PUnit.unit) A U 0 ∧
      (∫ ω, (∑ t ∈ Icc 1 T, ‖avgFeedback
        (qodaFeedback 0 η0 (uncompressedBatchOracle A U) ω) t‖ ^ 2) ∂runHistoryMeasure ν T) <
      ((K : ℝ) / (2 + 2 * 0)) * min 1 (1 ^ 2 / (2 * η0)) *
        ∫ ω, (1 / generalStepsize K (qodaFeedback 0 η0 (uncompressedBatchOracle A U) ω)
          (T + 1) ^ 2) ∂runHistoryMeasure ν T := by
  intro A U ν
  have hcoco : IsCocoerciveOperator 1 A := (isCocoerciveOperator_iff 1 A).mpr ⟨zero_lt_one,
    fun x y ↦ by
      dsimp only [A, id]; rw [one_mul, Real.norm_eq_abs, sq_abs]
      simp only [RCLike.inner_apply, conj_trivial]; linarith⟩
  have hzero_fb : ∀ {n : ℕ} (ω : RunHistory (fun _ ↦ NodeBatch PUnit K) n) (t : ℕ) (k : Fin K),
      qodaFeedback 0 η0 (uncompressedBatchOracle A U) ω t k = 0 := by
    intro n; induction n with
    | zero => intro _ _ _; rfl
    | succ m ih =>
        intro ω t k; rw [qodaFeedback_def, projQodaFeedback_succ]; dsimp only
        split_ifs with h1 h2
        · exact ih ω.1 t k
        · have hm0 : projOdaMidpointX id (0 : ℝ)
              (scaledAvgStepsize η0 (projQodaFeedback id 0 η0 (uncompressedBatchOracle A U) ω.1))
              (scaledAvgStepsize η0 (projQodaFeedback id 0 η0 (uncompressedBatchOracle A U) ω.1))
              (projQodaFeedback id 0 η0 (uncompressedBatchOracle A U) ω.1) (m + 1) = 0 := by
            rw [projOdaMidpointX_id, odaMidpointX_def, odaPrimalX_def, odaDualY_def]
            simp only [qodaFeedback_def] at ih; simp [ih ω.1]
          change uncompressedBatchOracle A U m _ ω.2 k = 0
          rw [hm0, uncompressedBatchOracle_def]; simp [stochasticDualVector_apply, A, U]
        · rfl
  refine ⟨hcoco.isMonotoneOperator, hcoco, (isVISolution_iff_eq_zero A 0).mpr rfl,
    ⟨le_rfl, fun _ ↦ integrable_zero _ _ _, fun _ ↦ by simp [U], fun _ ↦ by simp [U],
      fun _ ↦ by simp [U]⟩, ?_⟩
  have hLHS : (fun ω : RunHistory (fun _ ↦ NodeBatch PUnit K) T ↦ ∑ t ∈ Icc 1 T,
      ‖avgFeedback (qodaFeedback 0 η0 (uncompressedBatchOracle A U) ω) t‖ ^ 2) = fun _ ↦ 0 := by
    ext ω; exact Finset.sum_eq_zero fun t _ ↦ by
      rw [avgFeedback_eq_zero_of_forall_zero (hzero_fb ω t), norm_zero, zero_pow two_ne_zero]
  have hRHS : (fun ω : RunHistory (fun _ ↦ NodeBatch PUnit K) T ↦
      1 / generalStepsize K (qodaFeedback 0 η0 (uncompressedBatchOracle A U) ω) (T + 1) ^ 2) =
      fun _ ↦ 1 := by
    ext ω; rw [← one_div_pow, sq_one_div_generalStepsize_succ]; simp [hzero_fb ω]
  rw [hLHS, hRHS, integral_zero, integral_const, probReal_univ, one_smul, mul_one]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmin : 0 < min (1 : ℝ) (1 ^ 2 / (2 * η0)) := lt_min zero_lt_one (by positivity)
  positivity

private def fineLevelSeq : QuantLevelSeq 1 where
  level := fun i ↦ (i.val : ℝ) / 2
  level_zero := by norm_num
  level_last := by norm_num
  strictMono := fun _ _ hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) zero_lt_two

private def coarseLevelSeq : QuantLevelSeq 0 where
  level := fun i ↦ (i.val : ℝ)
  level_zero := by norm_num
  level_last := by norm_num
  strictMono := fun _ _ hij ↦ Nat.cast_lt.mpr hij

private def fineScheme : LayerQuantScheme 2 1 where
  numLevels := fun _ ↦ 1
  seq := fun _ ↦ fineLevelSeq
  layerOf := fun _ ↦ 0

private def coarseScheme : LayerQuantScheme 2 1 where
  numLevels := fun _ ↦ 0
  seq := fun _ ↦ coarseLevelSeq
  layerOf := fun _ ↦ 0

private lemma fineScheme_varianceBoundCoeff : fineScheme.varianceBoundCoeff 2 = 1 / 4 := by
  have hfirst : fineLevelSeq.firstLevel = 1 / 2 := by
    rw [QuantLevelSeq.firstLevel_eq_level_zero_succ]; dsimp [fineLevelSeq]; norm_num
  have hmax_u : fineLevelSeq.maxUpperRatio = 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · fin_cases j
      · simp
      · rw [fineLevelSeq.upperBinRatio_of_one_le (by decide)]; dsimp [fineLevelSeq]; norm_num
    · have h := fineLevelSeq.upperBinRatio_le_maxUpperRatio (1 : Fin 2)
      rw [fineLevelSeq.upperBinRatio_of_one_le (by decide)] at h
      dsimp [fineLevelSeq] at h; norm_num at h; exact h
  have hmaxRatio : fineScheme.maxLevelRatio = 2 := by
    change (if hM : 0 < 1 then
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM))
        fun m : Fin 1 ↦ (fineScheme.seq m).maxUpperRatio
      else 1) = 2
    split_ifs with hM
    · exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by dsimp [fineScheme]; exact hmax_u.le)
        (le_trans hmax_u.ge (Finset.le_sup'
          (fun m : Fin 1 ↦ (fineScheme.seq m).maxUpperRatio) (Finset.mem_univ 0)))
    · exact absurd Nat.one_pos hM
  have hmaxFirst : fineScheme.maxFirstLevel = 1 / 2 := by
    change (if hM : 0 < 1 then
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM))
        fun m : Fin 1 ↦ (fineScheme.seq m).firstLevel
      else 1) = 1 / 2
    split_ifs with hM
    · exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by dsimp [fineScheme]; exact hfirst.le)
        (le_trans hfirst.ge (Finset.le_sup'
          (fun m : Fin 1 ↦ (fineScheme.seq m).firstLevel) (Finset.mem_univ 0)))
    · exact absurd Nat.one_pos hM
  have hnot : ¬ fineScheme.dimThreshold 2 ≤ ((2 : ℕ) : ℝ) := by
    intro hle
    have h2 := (dimThreshold_le_iff_two_le fineScheme (by decide)
      (by norm_num : (1 : ℝ) ≤ 2)).mp hle
    rw [hmaxFirst, show min (2 : ℝ) 2 = 2 by norm_num, ← Real.sqrt_eq_rpow] at h2
    norm_num at h2
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [LayerQuantScheme.varianceBoundCoeff_def, hmaxRatio, hmaxFirst,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
    show min (2 : ℝ) 2 = 2 by norm_num, div_self two_ne_zero, Real.rpow_one]
  norm_num

private lemma coarseScheme_varianceBoundCoeff : coarseScheme.varianceBoundCoeff 2 = 1 / 2 := by
  have hfirst : coarseLevelSeq.firstLevel = 1 := by
    rw [QuantLevelSeq.firstLevel_eq_level_zero_succ]; dsimp [coarseLevelSeq]; norm_num
  have hmax_u : coarseLevelSeq.maxUpperRatio = 1 :=
    QuantLevelSeq.maxUpperRatio_zero coarseLevelSeq
  have hmaxRatio : coarseScheme.maxLevelRatio = 1 := by
    change (if hM : 0 < 1 then
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM))
        fun m : Fin 1 ↦ (coarseScheme.seq m).maxUpperRatio
      else 1) = 1
    split_ifs with hM
    · exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by dsimp [coarseScheme]; exact hmax_u.le)
        (le_trans hmax_u.ge (Finset.le_sup'
          (fun m : Fin 1 ↦ (coarseScheme.seq m).maxUpperRatio) (Finset.mem_univ 0)))
    · exact absurd Nat.one_pos hM
  have hmaxFirst : coarseScheme.maxFirstLevel = 1 :=
    le_antisymm coarseScheme.maxFirstLevel_le_one
      (by rw [← hfirst]; exact coarseScheme.firstLevel_le_maxFirstLevel 0)
  have hnot : ¬ coarseScheme.dimThreshold 2 ≤ ((2 : ℕ) : ℝ) := by
    intro hle
    have h2 := (dimThreshold_le_iff_two_le coarseScheme (by decide)
      (by norm_num : (1 : ℝ) ≤ 2)).mp hle
    rw [hmaxFirst, show min (2 : ℝ) 2 = 2 by norm_num, ← Real.sqrt_eq_rpow] at h2
    norm_num at h2
  rw [LayerQuantScheme.varianceBoundCoeff_def, hmaxRatio, hmaxFirst,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
    show min (2 : ℝ) 2 = 2 by norm_num, div_self two_ne_zero, Real.rpow_one]
  norm_num

/-- Counterexample on a 2-stage heterogeneous `LayerQuantScheme 2 1` schedule showing that
$\widehat{\varepsilon_Q} < \sqrt{\overline{\varepsilon_Q}}$ (and
$\widehat{\varepsilon_Q} / \sqrt{T} < \sqrt{\overline{\varepsilon_Q}} / \sqrt{T}$), so
heterogeneous absolute-noise bounds require $\sqrt{\overline{\varepsilon_Q}}$ rather than
$\widehat{\varepsilon_Q}$. -/
theorem errata_avgSqrtQuantVar_lt_sqrt_avgQuantVar_counterexample :
    ∃ (S : ℕ → LayerQuantScheme 2 1) (J : Fin 1 → ℕ)
      (stage : ℕ → Σ m : Fin 1, Fin (J m)) (εQ : ∀ m : Fin 1, Fin (J m) → ℝ),
      (∀ m j, 0 ≤ εQ m j) ∧
      (∀ t ∈ Icc 1 2, (S (t - 1)).varianceBoundCoeff 2 = εQ (stage t).1 (stage t).2) ∧
      let Tmj : ∀ m : Fin 1, Fin (J m) → ℝ :=
        fun m j ↦ (((Icc 1 2).filter fun t ↦ stage t = ⟨m, j⟩).card : ℝ)
      avgSqrtQuantVar J 2 Tmj εQ < sqrt (avgQuantVar J 2 Tmj εQ) ∧
      avgSqrtQuantVar J 2 Tmj εQ / sqrt 2 < sqrt (avgQuantVar J 2 Tmj εQ) / sqrt 2 := by
  let S : ℕ → LayerQuantScheme 2 1 := fun t ↦ if t = 0 then fineScheme else coarseScheme
  let J : Fin 1 → ℕ := fun _ ↦ 2
  let stage : ℕ → Σ m : Fin 1, Fin (J m) := fun t ↦ if t ≤ 1 then ⟨0, 0⟩ else ⟨0, 1⟩
  let εQ : ∀ m : Fin 1, Fin (J m) → ℝ := fun _ j ↦ if j = 0 then 1 / 4 else 1 / 2
  refine ⟨S, J, stage, εQ, fun _ j ↦ by fin_cases j <;> norm_num [εQ], fun t ht ↦ ?_, ?_⟩
  · have ht_cases : t = 1 ∨ t = 2 := by
      have := Finset.mem_Icc.mp ht; omega
    rcases ht_cases with rfl | rfl
    · simp [S, stage, εQ, fineScheme_varianceBoundCoeff]
    · simp [S, stage, εQ, coarseScheme_varianceBoundCoeff]
  · intro Tmj
    have hc0 : Tmj 0 0 = 1 := by
      dsimp only [Tmj]
      rw [show (Icc 1 2).filter (fun t ↦ stage t = ⟨0, 0⟩) = {1} by
        ext t; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, stage]
        split_ifs <;> simp <;> omega]
      simp
    have hc1 : Tmj 0 1 = 1 := by
      dsimp only [Tmj]
      rw [show (Icc 1 2).filter (fun t ↦ stage t = ⟨0, 1⟩) = {2} by
        ext t; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, stage]
        split_ifs <;> simp <;> omega]
      simp
    have hhat : avgSqrtQuantVar J 2 Tmj εQ = (1 / 2) * (1 / 2 + sqrt (1 / 2)) := by
      rw [avgSqrtQuantVar_def, Fin.sum_univ_one, Fin.sum_univ_two, hc0, hc1]
      dsimp only [εQ]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [show sqrt (1 / 4) = 1 / 2 by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num]
      ring
    have hbar : avgQuantVar J 2 Tmj εQ = 3 / 8 := by
      rw [avgQuantVar_def, Fin.sum_univ_one, Fin.sum_univ_two, hc0, hc1]
      dsimp only [εQ]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      norm_num
    have hs2 : sqrt (1 / 2) < 3 / 4 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq_lt : avgSqrtQuantVar J 2 Tmj εQ ^ 2 < avgQuantVar J 2 Tmj εQ := by
      rw [hhat, hbar]
      have hsq : ((1 / 2 : ℝ) * (1 / 2 + sqrt (1 / 2))) ^ 2 =
          3 / 16 + sqrt (1 / 2) / 4 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith
    have hlt : avgSqrtQuantVar J 2 Tmj εQ < sqrt (avgQuantVar J 2 Tmj εQ) :=
      Real.lt_sqrt_of_sq_lt hsq_lt
    exact ⟨hlt, div_lt_div_of_pos_right hlt (Real.sqrt_pos.mpr zero_lt_two)⟩

/-- Counterexample on a coarse-first 2-stage heterogeneous `LayerQuantScheme 2 1` schedule with
cocoercive $A(x) = x - x^\star$ showing $\overline{\varepsilon_Q} < \varepsilon_{Q,0}$ and
$\beta / (4 (1 + \varepsilon_{Q,0})) < \beta / (4 (1 + \overline{\varepsilon_Q}))$, so step-1
cocoercive absorption requires the per-step envelope $\varepsilon_{Q,\sup}$ rather than
$\overline{\varepsilon_Q}$. -/
theorem errata_rel_noise_avgQuantVar_vs_step_sup_counterexample
    (xStar : EuclideanSpace ℝ (Fin 2)) :
    ∃ (S : ℕ → LayerQuantScheme 2 1) (J : Fin 1 → ℕ)
      (stage : ℕ → Σ m : Fin 1, Fin (J m)) (εQ : ∀ m : Fin 1, Fin (J m) → ℝ)
      (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (β : ℝ),
      A = (fun x ↦ x - xStar) ∧
      0 < β ∧ IsCocoerciveOperator β A ∧ IsVISolution A xStar ∧
      (∀ m j, 0 ≤ εQ m j) ∧
      (∀ t ∈ Icc 1 2, (S (t - 1)).varianceBoundCoeff 2 = εQ (stage t).1 (stage t).2) ∧
      let Tmj : ∀ m : Fin 1, Fin (J m) → ℝ :=
        fun m j ↦ (((Icc 1 2).filter fun t ↦ stage t = ⟨m, j⟩).card : ℝ)
      avgQuantVar J 2 Tmj εQ < (S 0).varianceBoundCoeff 2 ∧
      β / (4 * (1 + (S 0).varianceBoundCoeff 2)) <
        β / (4 * (1 + avgQuantVar J 2 Tmj εQ)) := by
  let S : ℕ → LayerQuantScheme 2 1 := fun t ↦ if t = 0 then coarseScheme else fineScheme
  let J : Fin 1 → ℕ := fun _ ↦ 2
  let stage : ℕ → Σ m : Fin 1, Fin (J m) := fun t ↦ if t ≤ 1 then ⟨0, 0⟩ else ⟨0, 1⟩
  let εQ : ∀ m : Fin 1, Fin (J m) → ℝ := fun _ j ↦ if j = 0 then 1 / 2 else 1 / 4
  let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x - xStar
  have hcoco : IsCocoerciveOperator 1 A := (isCocoerciveOperator_iff 1 A).mpr ⟨zero_lt_one,
    fun x y ↦ by dsimp only [A]; rw [sub_sub_sub_cancel_right, one_mul, real_inner_self_eq_norm_sq]⟩
  refine ⟨S, J, stage, εQ, A, 1, rfl, zero_lt_one, hcoco,
    (isVISolution_iff_eq_zero A xStar).mpr (sub_self xStar),
    fun _ j ↦ by fin_cases j <;> norm_num [εQ], fun t ht ↦ ?_, ?_⟩
  · have ht_cases : t = 1 ∨ t = 2 := by
      have := Finset.mem_Icc.mp ht; omega
    rcases ht_cases with rfl | rfl
    · simp [S, stage, εQ, coarseScheme_varianceBoundCoeff]
    · simp [S, stage, εQ, fineScheme_varianceBoundCoeff]
  · intro Tmj
    have hc0 : Tmj 0 0 = 1 := by
      dsimp only [Tmj]
      rw [show (Icc 1 2).filter (fun t ↦ stage t = ⟨0, 0⟩) = {1} by
        ext t; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, stage]
        split_ifs <;> simp <;> omega]
      simp
    have hc1 : Tmj 0 1 = 1 := by
      dsimp only [Tmj]
      rw [show (Icc 1 2).filter (fun t ↦ stage t = ⟨0, 1⟩) = {2} by
        ext t; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton, stage]
        split_ifs <;> simp <;> omega]
      simp
    have hbar : avgQuantVar J 2 Tmj εQ = 3 / 8 := by
      rw [avgQuantVar_def, Fin.sum_univ_one, Fin.sum_univ_two, hc0, hc1]
      dsimp only [εQ]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      norm_num
    have hS0 : (S 0).varianceBoundCoeff 2 = 1 / 2 := by
      dsimp only [S]; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, coarseScheme_varianceBoundCoeff]
    rw [hbar, hS0]
    norm_num
end ErrataCounterexamples

end Papers.arxiv_2505_14371
