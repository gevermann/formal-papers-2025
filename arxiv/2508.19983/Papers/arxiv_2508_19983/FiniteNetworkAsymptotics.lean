module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Franco, J. J. L. Velázquez, "Critical
   lack of equilibrium in stochastic kinetic proofreading", arXiv:2508.19983,
   https://arxiv.org/abs/2508.19983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19983.FiniteNetworkMassAsymptotics

/-!
# Rigorous Large-$N$ Response Probability Asymptotics and Strong Discrimination

This module completes Section 6 (`\label{sec:rigorous}`, lines 1836–1866 of `main.tex`) of
E. Franco and J. J. L. Velázquez, *Critical lack of equilibrium in stochastic kinetic
proofreading* (`arXiv:2508.19983`), proving Theorem `thm: rigorous discr` on the exact finite-$N$
ODE response probability `responseProbN` and its logarithmic decay rate
$\frac{1}{N}\log(1/p_{\mathrm{res},N}(\sigma) - 1) \to \lambda_\Delta(\sigma, E) - b$, together
with the Section 6 Remark establishing `HasStrongDiscrimination`, sharp phase transition at
$\sigma_c$, and failure of strong discrimination under detailed balance ($\Delta = 0$).

## Main declarations

- `Papers.arxiv_2508_19983.responseProbN_pos`, `Papers.arxiv_2508_19983.responseProbN_lt_one`,
  `Papers.arxiv_2508_19983.one_div_responseProbN_sub_one`: bounds and exact odds identity.
- `Papers.arxiv_2508_19983.discrConstSubcrit_eq_inv_phiRateTwo`,
  `Papers.arxiv_2508_19983.discrConstSupercrit_eq_div_phiRateTwo`: equivalence with `C₁, C₂`.
- `Papers.arxiv_2508_19983.tendsto_one_div_responseProbN_sub_one_subcrit`,
  `Papers.arxiv_2508_19983.tendsto_responseProbN_div_subcrit`,
  `Papers.arxiv_2508_19983.tendsto_one_div_responseProbN_sub_one_supercrit`,
  `Papers.arxiv_2508_19983.tendsto_responseProbN_div_supercrit`,
  `Papers.arxiv_2508_19983.tendsto_one_div_responseProbN_sub_one_crit`,
  `Papers.arxiv_2508_19983.tendsto_responseProbN_div_crit`,
  `Papers.arxiv_2508_19983.tendsto_log_responseProbN`: Theorem `thm: rigorous discr`.
- `Papers.arxiv_2508_19983.hasStrongDiscrimination_responseProbN`,
  `Papers.arxiv_2508_19983.responseProbN_sharp_transition`,
  `Papers.arxiv_2508_19983.not_hasStrongDiscrimination_of_nonpos_delta`,
  `Papers.arxiv_2508_19983.not_hasStrongDiscrimination_responseProbN_zero_delta`,
  `Papers.arxiv_2508_19983.rigorous_strong_discrimination_witness`,
  `Papers.arxiv_2508_19983.rigorous_detailed_balance_no_discrimination_witness`: Section 6 Remark
  proving `HasStrongDiscrimination`, failure for $\Delta \le 0$ and detailed balance $\Delta = 0$,
  and concrete witnesses.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`):
- Section 6 (`\label{thm: rigorous discr}`, lines 1836–1863): `tendsto_responseProbN_div_subcrit`,
  `tendsto_responseProbN_div_supercrit`, `tendsto_responseProbN_div_crit`,
  `tendsto_log_responseProbN`, `discrConstSupercrit_eq_div_phiRateTwo`.
- Section 6 (Remark, lines 1864–1866): `hasStrongDiscrimination_responseProbN`,
  `responseProbN_sharp_transition`, `not_hasStrongDiscrimination_responseProbN_zero_delta`.
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2508_19983

/-! ### Theorem `thm: rigorous discr`: Rigorous Response-Probability Asymptotics -/

section RigorousDiscrimination

/-- Strict positivity $0 < p_{\mathrm{res}, N}(\sigma)$ for $\alpha > 0, \mu > 0$. -/
theorem responseProbN_pos (N : ℕ) {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    0 < responseProbN N α E Δ σ μ := by
  rw [responseProbN_eq_mul_laplaceZeroC]
  exact mul_pos (mul_pos hα (Real.exp_pos Δ))
    (laplaceZeroC_pos N hα E Δ σ hμ ⟨N, Nat.lt_succ_self N⟩)

/-- Strict upper bound $p_{\mathrm{res}, N}(\sigma) < 1$ for $\alpha > 0, \mu > 0$. -/
theorem responseProbN_lt_one (N : ℕ) {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    responseProbN N α E Δ σ μ < 1 := by
  have hcons := laplaceZeroM_conservation N hα.le E Δ σ hμ
  rw [responseProbN_eq_mul_laplaceZeroC]
  nlinarith [mul_pos hμ (laplaceZeroM_pos N hα E Δ σ hμ)]

/-- Exact conservation identity for the response odds ratio:
$1 / p_{\mathrm{res}, N}(\sigma) - 1 = \frac{\mu}{\alpha e^\Delta (\hat{n}_N(0) / \hat{M}(0))}$.
-/
theorem one_div_responseProbN_sub_one (N : ℕ) {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    1 / responseProbN N α E Δ σ μ - 1 =
      μ / (α * Real.exp Δ *
        (laplaceZeroC N α E Δ σ μ ⟨N, Nat.lt_succ_self N⟩ / laplaceZeroM N α E Δ σ μ)) := by
  have hcons := laplaceZeroM_conservation N hα.le E Δ σ hμ
  have hM := (laplaceZeroM_pos N hα E Δ σ hμ).ne'
  have hC := (laplaceZeroC_pos N hα E Δ σ hμ ⟨N, Nat.lt_succ_self N⟩).ne'
  have hαΔ : α * Real.exp Δ ≠ 0 := (mul_pos hα (Real.exp_pos Δ)).ne'
  rw [responseProbN_eq_mul_laplaceZeroC]
  field_simp [hM, hC, hαΔ]; linarith

/-- Equivalence of $C_1$ (`discrConstSubcrit`) with the Section 6 Proposition denominator using
$1 / \varphi_2 = \varphi(\sigma) e^{-(E + \Delta)}$ (line 1860 of `main.tex`). -/
theorem discrConstSubcrit_eq_inv_phiRateTwo {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    discrConstSubcrit α E Δ σ =
      (α * Real.exp Δ * coeffAZero α E Δ σ * steadySignalFrac E σ *
        (1 - 1 / phiRateTwo α E Δ σ))⁻¹ := by
  rw [discrConstSubcrit_def, one_div, inv_phiRateTwo hα E Δ σ]

/-- Equivalence of $C_2$ (`discrConstSupercrit`) with the Section 6 Proposition denominator using
$\varphi(\sigma) / \varphi_2 = \varphi(\sigma)^2 e^{-(\Delta + E)}$ (line 1860 of `main.tex`).
-/
theorem discrConstSupercrit_eq_div_phiRateTwo {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ) :
    discrConstSupercrit α E Δ σ =
      (steadySignalFrac E σ * α * Real.exp Δ * (coeffGZero α E Δ σ - coeffAZero α E Δ σ) *
        (1 - phiRate α E Δ σ / phiRateTwo α E Δ σ))⁻¹ := by
  rw [discrConstSupercrit_def]
  have hrat : phiRate α E Δ σ / phiRateTwo α E Δ σ =
      phiRate α E Δ σ ^ 2 * Real.exp (-(Δ + E)) := by
    rw [div_eq_mul_inv, inv_phiRateTwo hα E Δ σ, add_comm E Δ]; ring
  rw [hrat]

private lemma tendsto_responseProbN_div_of_odds {α E Δ σ : ℝ} (hα : 0 < α) {μ g : ℕ → ℝ}
    (hμ_pos : ∀ N, 0 < μ N) (hg : ∀ᶠ N in atTop, 0 < g N)
    (hrat : Tendsto (fun N ↦ (1 / responseProbN N α E Δ σ (μ N) - 1) / g N) atTop (𝓝 1)) :
    Tendsto (fun N ↦ responseProbN N α E Δ σ (μ N) / (1 + g N)⁻¹) atTop (𝓝 1) := by
  let f : ℕ → ℝ := fun N ↦ 1 / responseProbN N α E Δ σ (μ N) - 1
  have hf : ∀ N, 0 < f N := fun N ↦ sub_pos.mpr
    ((one_lt_div (responseProbN_pos N hα E Δ σ (hμ_pos N))).mpr
      (responseProbN_lt_one N hα E Δ σ (hμ_pos N)))
  have hgf : Tendsto (fun N ↦ g N / f N) atTop (𝓝 1) := by
    have hinv := hrat.inv₀ one_ne_zero
    simp only [inv_one] at hinv
    exact hinv.congr fun N ↦ inv_div (f N) (g N)
  have hmin : Tendsto (fun N ↦ min (1 : ℝ) (g N / f N)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).min hgf
  have hmax : Tendsto (fun N ↦ max (1 : ℝ) (g N / f N)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).max hgf
  have hsq : Tendsto (fun N ↦ (1 + f N)⁻¹ / (1 + g N)⁻¹) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_
    · filter_upwards [hg] with N hgN
      have hfN := hf N
      have hrew : (1 + f N)⁻¹ / (1 + g N)⁻¹ = (1 + g N) / (1 + f N) := by
        rw [div_eq_mul_inv, inv_inv, mul_comm, div_eq_mul_inv]
      rw [hrew]
      rcases le_total (g N) (f N) with hle | hle
      · refine (min_le_right _ _).trans ?_
        rw [div_le_div_iff₀ hfN (by linarith)]; nlinarith
      · exact (min_le_left _ _).trans ((one_le_div (by linarith)).mpr (by linarith))
    · filter_upwards [hg] with N hgN
      have hfN := hf N
      have hrew : (1 + f N)⁻¹ / (1 + g N)⁻¹ = (1 + g N) / (1 + f N) := by
        rw [div_eq_mul_inv, inv_inv, mul_comm, div_eq_mul_inv]
      rw [hrew]
      rcases le_total (g N) (f N) with hle | hle
      · exact ((div_le_one (by linarith)).mpr (by linarith)).trans (le_max_left _ _)
      · refine le_trans ?_ (le_max_right _ _)
        rw [div_le_div_iff₀ (by linarith) hfN]; nlinarith
  refine hsq.congr fun N ↦ ?_
  have hrew : (1 + f N)⁻¹ = responseProbN N α E Δ σ (μ N) := by
    dsimp [f]; rw [add_sub_cancel, one_div, inv_inv]
  rw [hrew]

private lemma tendsto_of_div_tendsto_one_mul {f g : ℕ → ℝ} {l : ℝ}
    (hrat : Tendsto (fun N ↦ f N / g N) atTop (𝓝 1))
    (hg : Tendsto g atTop (𝓝 l)) (hg_ne : ∀ᶠ N in atTop, g N ≠ 0) :
    Tendsto f atTop (𝓝 l) := by
  have hprod := hrat.mul hg
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [hg_ne] with N hne
  exact div_mul_cancel₀ _ hne

private lemma tendsto_log_rate_of_exp_asymp {f : ℕ → ℝ} {C r : ℝ} (hC : 0 < C)
    (hf_pos : ∀ N, 0 < f N)
    (hasymp : Tendsto (fun N : ℕ ↦ f N / (C * Real.exp ((N : ℝ) * r))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.log (f N)) atTop (𝓝 r) := by
  have hlog_rat : Tendsto (fun N : ℕ ↦ Real.log (f N / (C * Real.exp ((N : ℝ) * r))))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hasymp
  have hinvN : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ ↦
      r + (1 / (N : ℝ)) * Real.log C +
        (1 / (N : ℝ)) * Real.log (f N / (C * Real.exp ((N : ℝ) * r)))) atTop (𝓝 r) := by
    simpa using ((tendsto_const_nhds (x := r)).add (hinvN.mul_const (Real.log C))).add
      (hinvN.mul hlog_rat)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hden : C * Real.exp ((N : ℝ) * r) ≠ 0 := mul_ne_zero hC.ne' (Real.exp_ne_zero _)
  rw [Real.log_div (hf_pos N).ne' hden, Real.log_mul hC.ne' (Real.exp_ne_zero _), Real.log_exp]
  field_simp [hNpos.ne']; ring

private lemma tendsto_log_rate_of_exp_div_nat_asymp {f : ℕ → ℝ} {C r : ℝ} (hC : 0 < C)
    (hf_pos : ∀ N, 0 < f N)
    (hasymp : Tendsto (fun N : ℕ ↦ f N / (C * (Real.exp ((N : ℝ) * r) / (N : ℝ))))
      atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.log (f N)) atTop (𝓝 r) := by
  have hlog_rat : Tendsto (fun N : ℕ ↦
      Real.log (f N / (C * (Real.exp ((N : ℝ) * r) / (N : ℝ))))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hasymp
  have hinvN : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlogN : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.log N) atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    refine (h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    dsimp only [Function.comp_def]
    rw [Real.exp_neg, Real.exp_log (Nat.cast_pos.mpr (by omega))]; ring
  have hlim : Tendsto (fun N : ℕ ↦
      r + (1 / (N : ℝ)) * Real.log C - (1 / (N : ℝ)) * Real.log N +
        (1 / (N : ℝ)) * Real.log (f N / (C * (Real.exp ((N : ℝ) * r) / (N : ℝ)))))
      atTop (𝓝 r) := by
    simpa using (((tendsto_const_nhds (x := r)).add (hinvN.mul_const (Real.log C))).sub hlogN).add
      (hinvN.mul hlog_rat)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hden : C * (Real.exp ((N : ℝ) * r) / (N : ℝ)) ≠ 0 :=
    mul_ne_zero hC.ne' (div_ne_zero (Real.exp_ne_zero _) hNpos.ne')
  rw [Real.log_div (hf_pos N).ne' hden,
    Real.log_mul hC.ne' (div_ne_zero (Real.exp_ne_zero _) hNpos.ne'),
    Real.log_div (Real.exp_ne_zero _) hNpos.ne', Real.log_exp]
  field_simp [hNpos.ne']; ring

/-- Subcritical odds-ratio asymptotic for the true ODE response probability:
$(1 / p_{\mathrm{res}, N}(\sigma) - 1) / (C_1 e^{N(E - b)}) \to 1$. -/
theorem tendsto_one_div_responseProbN_sub_one_subcrit {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ < critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      (1 / responseProbN N α E Δ σ (μ N) - 1) /
        (discrConstSubcrit α E Δ σ * Real.exp ((N : ℝ) * (E - b))))
      atTop (𝓝 1) := by
  have hdiv := hμ_asymp.div (tendsto_laplaceZeroC_last_subcrit hα hE hΔ hb hμ_pos hμ_asymp)
    one_ne_zero
  simp only [Pi.div_def, div_one] at hdiv
  refine hdiv.congr fun N ↦ ?_
  rw [one_div_responseProbN_sub_one N hα E Δ σ (hμ_pos N), discrConstSubcrit_eq_inv_phiRateTwo hα]
  have hM := (laplaceZeroM_pos N hα E Δ σ (hμ_pos N)).ne'
  have hC := (laplaceZeroC_pos N hα E Δ σ (hμ_pos N) ⟨N, Nat.lt_succ_self N⟩).ne'
  have hαΔ : α * Real.exp Δ ≠ 0 := (mul_pos hα (Real.exp_pos Δ)).ne'
  have hA := (coeffAZero_pos_of_lt hα hE hΔ).ne'
  have hnS := (steadySignalFrac_pos hE σ).ne'
  have hφ2_gt1 : 1 < phiRateTwo α E Δ σ :=
    (Real.one_lt_exp_iff.mpr hE).trans (exp_lt_phiRateTwo hα E Δ σ)
  have hfac : 1 - 1 / phiRateTwo α E Δ σ ≠ 0 :=
    (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hφ2_gt1)).mpr hφ2_gt1)).ne'
  have hexp_rel : Real.exp ((N : ℝ) * (E - b)) =
      Real.exp (-b * (N : ℝ)) / Real.exp (-(N : ℝ) * E) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [hexp_rel]
  field_simp [hM, hC, hαΔ, hA, hnS, hfac, Real.exp_ne_zero (-b * (N : ℝ)),
    Real.exp_ne_zero (-(N : ℝ) * E)]

/-- Theorem `thm: rigorous discr` (subcritical case, lines 1840–1844 of `main.tex`):
$p_{\mathrm{res}, N}(\sigma) \sim (1 + C_1 e^{N(E - b)})^{-1}$ as $N \to \infty$. -/
theorem tendsto_responseProbN_div_subcrit {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ < critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      responseProbN N α E Δ σ (μ N) /
        (1 + discrConstSubcrit α E Δ σ * Real.exp ((N : ℝ) * (E - b)))⁻¹)
      atTop (𝓝 1) :=
  tendsto_responseProbN_div_of_odds hα hμ_pos
    (Eventually.of_forall fun _ ↦ mul_pos (discrConstSubcrit_pos hα hE hΔ) (Real.exp_pos _))
    (tendsto_one_div_responseProbN_sub_one_subcrit hα hE hΔ hb hμ_pos hμ_asymp)

/-- Subcritical logarithmic decay rate:
$\frac{1}{N} \log(1 / p_{\mathrm{res}, N}(\sigma) - 1) \to E - b$. -/
theorem tendsto_log_responseProbN_subcrit {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ < critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) * Real.log (1 / responseProbN N α E Δ σ (μ N) - 1))
      atTop (𝓝 (E - b)) :=
  tendsto_log_rate_of_exp_asymp (discrConstSubcrit_pos hα hE hΔ)
    (fun N ↦ sub_pos.mpr ((one_lt_div (responseProbN_pos N hα E Δ σ (hμ_pos N))).mpr
      (responseProbN_lt_one N hα E Δ σ (hμ_pos N))))
    (tendsto_one_div_responseProbN_sub_one_subcrit hα hE hΔ hb hμ_pos hμ_asymp)

/-- Subcritical threshold limits of `responseProbN`: $0$ for $b < E$ and $1$ for $E < b$. -/
theorem tendsto_responseProbN_subcrit_threshold {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ < critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    (b < E → Tendsto (fun N : ℕ ↦ responseProbN N α E Δ σ (μ N)) atTop (𝓝 0)) ∧
      (E < b → Tendsto (fun N : ℕ ↦ responseProbN N α E Δ σ (μ N)) atTop (𝓝 1)) := by
  have hrat := tendsto_responseProbN_div_subcrit hα hE hΔ hb hμ_pos hμ_asymp
  have hfor := tendsto_formalRespProbSubcrit hα hE hΔ (b := b)
  have hne : ∀ᶠ N : ℕ in atTop,
      (1 + discrConstSubcrit α E Δ σ * Real.exp ((N : ℝ) * (E - b)))⁻¹ ≠ 0 :=
    Eventually.of_forall fun _ ↦ (inv_pos.mpr (add_pos zero_lt_one
      (mul_pos (discrConstSubcrit_pos hα hE hΔ) (Real.exp_pos _)))).ne'
  exact ⟨fun hlt ↦ tendsto_of_div_tendsto_one_mul hrat (hfor.1 hlt) hne,
    fun hgt ↦ tendsto_of_div_tendsto_one_mul hrat (hfor.2 hgt) hne⟩

/-- Supercritical odds-ratio asymptotic for the true ODE response probability:
$(1 / p_{\mathrm{res}, N}(\sigma) - 1) / (C_2 e^{N(E - b - \log \varphi(\sigma))}) \to 1$. -/
theorem tendsto_one_div_responseProbN_sub_one_supercrit {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      (1 / responseProbN N α E Δ σ (μ N) - 1) /
        (discrConstSupercrit α E Δ σ *
          Real.exp ((N : ℝ) * (E - b - Real.log (phiRate α E Δ σ)))))
      atTop (𝓝 1) := by
  have hdiv := hμ_asymp.div (tendsto_laplaceZeroC_last_supercrit hα hE hΔ hb hμ_pos hμ_asymp)
    one_ne_zero
  simp only [Pi.div_def, div_one] at hdiv
  refine hdiv.congr fun N ↦ ?_
  rw [one_div_responseProbN_sub_one N hα E Δ σ (hμ_pos N), discrConstSupercrit_eq_div_phiRateTwo hα]
  have hM := (laplaceZeroM_pos N hα E Δ σ (hμ_pos N)).ne'
  have hC := (laplaceZeroC_pos N hα E Δ σ (hμ_pos N) ⟨N, Nat.lt_succ_self N⟩).ne'
  have hαΔ : α * Real.exp Δ ≠ 0 := (mul_pos hα (Real.exp_pos Δ)).ne'
  have hGA := (coeffGZero_sub_coeffAZero_pos_of_gt hα hE hΔ).ne'
  have hnS := (steadySignalFrac_pos hE σ).ne'
  have hφ2_pos : 0 < phiRateTwo α E Δ σ :=
    (phiRate_pos hα E Δ σ).trans (phiRate_lt_phiRateTwo hα E Δ σ)
  have hfac : 1 - phiRate α E Δ σ / phiRateTwo α E Δ σ ≠ 0 :=
    (sub_pos.mpr ((div_lt_one hφ2_pos).mpr (phiRate_lt_phiRateTwo hα E Δ σ))).ne'
  have hexp_rel : Real.exp ((N : ℝ) * (E - b - Real.log (phiRate α E Δ σ))) =
      Real.exp (-b * (N : ℝ)) / Real.exp (-(N : ℝ) * (E - Real.log (phiRate α E Δ σ))) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [hexp_rel]
  field_simp [hM, hC, hαΔ, hGA, hnS, hfac, Real.exp_ne_zero (-b * (N : ℝ)),
    Real.exp_ne_zero (-(N : ℝ) * (E - Real.log (phiRate α E Δ σ)))]

/-- Theorem `thm: rigorous discr` (supercritical case, lines 1845–1853 of `main.tex`):
$p_{\mathrm{res}, N}(\sigma) \sim (1 + C_2 e^{N(E - b - \log \varphi(\sigma))})^{-1}$ as
$N \to \infty$. -/
theorem tendsto_responseProbN_div_supercrit {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      responseProbN N α E Δ σ (μ N) /
        (1 + discrConstSupercrit α E Δ σ *
          Real.exp ((N : ℝ) * (E - b - Real.log (phiRate α E Δ σ))))⁻¹)
      atTop (𝓝 1) :=
  tendsto_responseProbN_div_of_odds hα hμ_pos
    (Eventually.of_forall fun _ ↦ mul_pos (discrConstSupercrit_pos hα hE hΔ) (Real.exp_pos _))
    (tendsto_one_div_responseProbN_sub_one_supercrit hα hE hΔ hb hμ_pos hμ_asymp)

/-- Supercritical logarithmic decay rate:
$\frac{1}{N} \log(1 / p_{\mathrm{res}, N}(\sigma) - 1) \to \psi_\Delta(\sigma, E) - b$. -/
theorem tendsto_log_responseProbN_supercrit {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) * Real.log (1 / responseProbN N α E Δ σ (μ N) - 1))
      atTop (𝓝 (psiExponent α E Δ σ - b)) := by
  have hrew : E - b - Real.log (phiRate α E Δ σ) = psiExponent α E Δ σ - b := by
    rw [psiExponent_def]; ring
  have hasymp := tendsto_one_div_responseProbN_sub_one_supercrit hα hE hΔ hb hμ_pos hμ_asymp
  rw [hrew] at hasymp
  exact tendsto_log_rate_of_exp_asymp (discrConstSupercrit_pos hα hE hΔ)
    (fun N ↦ sub_pos.mpr ((one_lt_div (responseProbN_pos N hα E Δ σ (hμ_pos N))).mpr
      (responseProbN_lt_one N hα E Δ σ (hμ_pos N))))
    hasymp

/-- Supercritical threshold limits of `responseProbN`: $0$ for $b < \psi_\Delta(\sigma, E)$ and
$1$ for $\psi_\Delta(\sigma, E) < b$. -/
theorem tendsto_responseProbN_supercrit_threshold {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    (b < psiExponent α E Δ σ → Tendsto (fun N : ℕ ↦ responseProbN N α E Δ σ (μ N)) atTop (𝓝 0)) ∧
      (psiExponent α E Δ σ < b →
        Tendsto (fun N : ℕ ↦ responseProbN N α E Δ σ (μ N)) atTop (𝓝 1)) := by
  have hrew : E - b - Real.log (phiRate α E Δ σ) = psiExponent α E Δ σ - b := by
    rw [psiExponent_def]; ring
  have hrat := tendsto_responseProbN_div_supercrit hα hE hΔ hb hμ_pos hμ_asymp
  rw [hrew] at hrat
  have hfor := tendsto_formalRespProbSupercrit hα hE hΔ (b := b)
  have hne : ∀ᶠ N : ℕ in atTop,
      (1 + discrConstSupercrit α E Δ σ *
        Real.exp ((N : ℝ) * (psiExponent α E Δ σ - b)))⁻¹ ≠ 0 :=
    Eventually.of_forall fun _ ↦ (inv_pos.mpr (add_pos zero_lt_one
      (mul_pos (discrConstSupercrit_pos hα hE hΔ) (Real.exp_pos _)))).ne'
  exact ⟨fun hlt ↦ tendsto_of_div_tendsto_one_mul hrat (hfor.1 hlt) hne,
    fun hgt ↦ tendsto_of_div_tendsto_one_mul hrat (hfor.2 hgt) hne⟩

/-- Critical odds-ratio asymptotic for the true ODE response probability:
$(1 / p_{\mathrm{res}, N}(\sigma) - 1) / ((e^E / \overline{n}_S) (e^{N(E - b)} / N)) \to 1$. -/
theorem tendsto_one_div_responseProbN_sub_one_crit {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ = critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      (1 / responseProbN N α E Δ σ (μ N) - 1) /
        ((Real.exp E / steadySignalFrac E σ) * (Real.exp ((N : ℝ) * (E - b)) / (N : ℝ))))
      atTop (𝓝 1) := by
  have hdiv := hμ_asymp.div (tendsto_laplaceZeroC_last_crit hα hE hΔ hb hμ_pos hμ_asymp)
    one_ne_zero
  simp only [Pi.div_def, div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [one_div_responseProbN_sub_one N hα E Δ σ (hμ_pos N)]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM := (laplaceZeroM_pos N hα E Δ σ (hμ_pos N)).ne'
  have hC := (laplaceZeroC_pos N hα E Δ σ (hμ_pos N) ⟨N, Nat.lt_succ_self N⟩).ne'
  have hnS := (steadySignalFrac_pos hE σ).ne'
  have hexp_rel : Real.exp ((N : ℝ) * (E - b)) =
      Real.exp (-b * (N : ℝ)) / Real.exp (-(N : ℝ) * E) := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [Real.exp_add E Δ, hexp_rel]
  field_simp [hNne, hM, hC, hα.ne', hnS, Real.exp_ne_zero E, Real.exp_ne_zero Δ,
    Real.exp_ne_zero (-b * (N : ℝ)), Real.exp_ne_zero (-(N : ℝ) * E)]

/-- Critical response-probability asymptotic at $\Delta = \Delta_c(\sigma)$:
$p_{\mathrm{res}, N}(\sigma) \sim (1 + (e^E / \overline{n}_S) (e^{N(E - b)} / N))^{-1}$. -/
theorem tendsto_responseProbN_div_crit {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ = critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      responseProbN N α E Δ σ (μ N) /
        (1 + (Real.exp E / steadySignalFrac E σ) * (Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)))⁻¹)
      atTop (𝓝 1) :=
  tendsto_responseProbN_div_of_odds hα hμ_pos
    ((eventually_ge_atTop 1).mono fun N hN ↦ mul_pos
      (div_pos (Real.exp_pos E) (steadySignalFrac_pos hE σ))
      (div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (by omega))))
    (tendsto_one_div_responseProbN_sub_one_crit hα hE hΔ hb hμ_pos hμ_asymp)

/-- Critical logarithmic decay rate at $\Delta = \Delta_c(\sigma)$:
$\frac{1}{N} \log(1 / p_{\mathrm{res}, N}(\sigma) - 1) \to E - b$. -/
theorem tendsto_log_responseProbN_crit {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ = critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) * Real.log (1 / responseProbN N α E Δ σ (μ N) - 1))
      atTop (𝓝 (E - b)) :=
  tendsto_log_rate_of_exp_div_nat_asymp
    (div_pos (Real.exp_pos E) (steadySignalFrac_pos hE σ))
    (fun N ↦ sub_pos.mpr ((one_lt_div (responseProbN_pos N hα E Δ σ (hμ_pos N))).mpr
      (responseProbN_lt_one N hα E Δ σ (hμ_pos N))))
    (tendsto_one_div_responseProbN_sub_one_crit hα hE hΔ hb hμ_pos hμ_asymp)

/-- Critical threshold limits of `responseProbN`: $0$ for $b < E$ and $1$ for $E \le b$. -/
theorem tendsto_responseProbN_crit_threshold {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ = critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    (b < E → Tendsto (fun N : ℕ ↦ responseProbN N α E Δ σ (μ N)) atTop (𝓝 0)) ∧
      (E ≤ b → Tendsto (fun N : ℕ ↦ responseProbN N α E Δ σ (μ N)) atTop (𝓝 1)) := by
  set C : ℝ := Real.exp E / steadySignalFrac E σ
  have hC : 0 < C := div_pos (Real.exp_pos E) (steadySignalFrac_pos hE σ)
  have hrat := tendsto_responseProbN_div_crit hα hE hΔ hb hμ_pos hμ_asymp
  have hne : ∀ᶠ N : ℕ in atTop,
      (1 + C * (Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)))⁻¹ ≠ 0 :=
    (eventually_ge_atTop 1).mono fun N hN ↦ (inv_pos.mpr (add_pos zero_lt_one
      (mul_pos hC (div_pos (Real.exp_pos _) (Nat.cast_pos.mpr (by omega)))))).ne'
  refine ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩
  · have hr : 0 < E - b := sub_pos.mpr hlt
    have hexp_div : Tendsto (fun N : ℕ ↦ Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.exp x / x) atTop atTop :=
        (Real.tendsto_exp_div_pow_atTop 1).congr fun x ↦ by simp
      have h2 := h1.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hr)
      have hcongr : (fun N : ℕ ↦ Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)) =
          fun N : ℕ ↦ (E - b) * (Real.exp ((N : ℝ) * (E - b)) / ((N : ℝ) * (E - b))) := by
        ext N; field_simp [hr.ne']
      rw [hcongr]; exact h2.const_mul_atTop hr
    exact tendsto_of_div_tendsto_one_mul hrat
      (tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop (hexp_div.const_mul_atTop hC))) hne
  · have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hdiv : Tendsto (fun N : ℕ ↦ Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)) atTop (𝓝 0) := by
      rcases eq_or_lt_of_le hle with hEq | hgt
      · exact hinv.congr' ((eventually_ge_atTop 1).mono fun N _ ↦ by simp [hEq, div_eq_mul_inv])
      · have hexp : Tendsto (fun N : ℕ ↦ Real.exp ((N : ℝ) * (E - b))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (sub_neg.mpr hgt))
        simpa [div_eq_mul_inv] using hexp.mul hinv
    have hg : Tendsto (fun N : ℕ ↦
        (1 + C * (Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)))⁻¹) atTop (𝓝 1) := by
      have h1 : Tendsto (fun N : ℕ ↦ 1 + C * (Real.exp ((N : ℝ) * (E - b)) / (N : ℝ)))
          atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hdiv.const_mul C)
      simpa using h1.inv₀ one_ne_zero
    exact tendsto_of_div_tendsto_one_mul hrat hg hne

/-- Unified logarithmic decay rate for the true finite-$N$ ODE response probability across all
binding energies $\sigma \in \mathbb{R}$:
$\lim_{N \to \infty} \frac{1}{N} \log(1 / p_{\mathrm{res}, N}(\sigma) - 1) =
\lambda_\Delta(\sigma, E) - b$. -/
theorem tendsto_log_responseProbN {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) * Real.log (1 / responseProbN N α E Δ σ (μ N) - 1))
      atTop (𝓝 (lambdaExponent α E Δ σ - b)) := by
  rcases lt_trichotomy Δ (critDelta α E σ) with hlt | heq | hgt
  · rw [lambdaExponent_of_lt hlt]
    exact tendsto_log_responseProbN_subcrit hα hE hlt hb hμ_pos hμ_asymp
  · rw [lambdaExponent_of_not_lt (not_lt_of_ge heq.symm.le), psiExponent_eq_E_of_eq hα hE heq]
    exact tendsto_log_responseProbN_crit hα hE heq hb hμ_pos hμ_asymp
  · rw [lambdaExponent_of_not_lt (not_lt_of_gt hgt)]
    exact tendsto_log_responseProbN_supercrit hα hE hgt hb hμ_pos hμ_asymp

end RigorousDiscrimination

/-! ### Section 6 Remark: Strong Discrimination and Detailed-Balance Failure -/

section StrongDiscriminationRemark

/-- Section 6 Remark (lines 1864–1866 of `main.tex`): the true finite-$N$ ODE kinetic
proofreading network `responseProbN` exhibits strong discrimination (`HasStrongDiscrimination`)
whenever $\alpha > 0, E > 0, \max\{E - \Delta, 0\} < b < E$ and $\mu(N) > 0, \mu(N) \sim e^{-b N}$.
-/
theorem hasStrongDiscrimination_responseProbN {α E Δ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hb_gt : max (E - Δ) 0 < b) (hb_lt : b < E) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    HasStrongDiscrimination b (fun N σ ↦ responseProbN N α E Δ σ (μ N)) := by
  have hb : 0 < b := lt_of_le_of_lt (le_max_right (E - Δ) 0) hb_gt
  rw [hasStrongDiscrimination_iff]
  refine ⟨lambdaExponent α E Δ, fun σ ↦ tendsto_log_responseProbN hα hE hb hμ_pos hμ_asymp, ?_, ?_⟩
  · obtain ⟨σc, ⟨hlam_c, hcrit_c⟩, _⟩ :=
      (existsUnique_critSigma_iff hα hE Δ b).mpr ⟨hb_gt, hb_lt⟩
    refine ⟨σc, σc + 1, ?_⟩
    have hlt : lambdaExponent α E Δ σc < lambdaExponent α E Δ (σc + 1) := by
      rw [hlam_c]
      by_cases hlt2 : Δ < critDelta α E (σc + 1)
      · rw [lambdaExponent_of_lt hlt2]; exact hb_lt
      · rw [lambdaExponent_of_not_lt hlt2]
        have hψc : psiExponent α E Δ σc = b := by
          rwa [lambdaExponent_of_not_lt (not_lt_of_gt hcrit_c)] at hlam_c
        rw [← hψc]; exact strictMono_psiExponent hα E Δ (lt_add_one σc)
    exact hlt.ne
  · obtain ⟨σc, ⟨hlam_c, _⟩, _⟩ :=
      (existsUnique_critSigma_iff hα hE Δ b).mpr ⟨hb_gt, hb_lt⟩
    exact ⟨σc, hlam_c⟩

/-- Sharp response transition around the unique critical binding energy $\sigma_c$:
for every $\sigma < \sigma_c$, $p_{\mathrm{res}, N}(\sigma) \to 1$, and for every
$\sigma > \sigma_c$, $p_{\mathrm{res}, N}(\sigma) \to 0$. -/
theorem responseProbN_sharp_transition {α E Δ b σc : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hb : 0 < b) (hlam_c : lambdaExponent α E Δ σc = b) (hcrit_c : critDelta α E σc < Δ)
    {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    (∀ σ : ℝ, σ < σc → Tendsto (fun N : ℕ ↦ responseProbN N α E Δ σ (μ N)) atTop (𝓝 1)) ∧
      (∀ σ : ℝ, σc < σ → Tendsto (fun N : ℕ ↦ responseProbN N α E Δ σ (μ N)) atTop (𝓝 0)) := by
  have hψc : psiExponent α E Δ σc = b := by
    rwa [lambdaExponent_of_not_lt (not_lt_of_gt hcrit_c)] at hlam_c
  have hb_lt_E : b < E := by
    rw [← hψc]; exact (psiExponent_lt_E_iff hα hE Δ σc).mpr hcrit_c
  have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
  refine ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_⟩
  · have hcrit_lt : critDelta α E σ < Δ := by
      have hmono : critDelta α E σ ≤ critDelta α E σc := by
        rw [critDelta_def, critDelta_def]
        exact Real.log_le_log (by positivity)
          (add_le_add_right (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hσ.le)
            (by positivity)) 1)
      exact hmono.trans_lt hcrit_c
    have hψ_lt : psiExponent α E Δ σ < b := by
      rw [← hψc]; exact strictMono_psiExponent hα E Δ hσ
    exact (tendsto_responseProbN_supercrit_threshold hα hE hcrit_lt hb hμ_pos hμ_asymp).2 hψ_lt
  · rcases lt_trichotomy Δ (critDelta α E σ) with hlt | heq | hgt
    · exact (tendsto_responseProbN_subcrit_threshold hα hE hlt hb hμ_pos hμ_asymp).1 hb_lt_E
    · exact (tendsto_responseProbN_crit_threshold hα hE heq hb hμ_pos hμ_asymp).1 hb_lt_E
    · have hb_lt_ψ : b < psiExponent α E Δ σ := by
        rw [← hψc]; exact strictMono_psiExponent hα E Δ hσ
      exact (tendsto_responseProbN_supercrit_threshold hα hE hgt hb hμ_pos hμ_asymp).1 hb_lt_ψ

/-- Whenever $\Delta \le 0$ (in particular under detailed balance $\Delta = 0$), every binding
energy is strictly subcritical and $\lambda_\Delta(\sigma, E) = E$ is independent of $\sigma$. -/
theorem lambdaExponent_eq_E_of_nonpos {α E Δ : ℝ} (hα : 0 < α) (hE : 0 < E) (hΔ : Δ ≤ 0)
    (σ : ℝ) : lambdaExponent α E Δ σ = E :=
  lambdaExponent_of_lt (hΔ.trans_lt (critDelta_pos hα hE σ))

/-- Failure of strong discrimination for the finite-$N$ ODE network whenever $\Delta \le 0$:
for every $\sigma \in \mathbb{R}$, $\frac{1}{N} \log(1 / p_{\mathrm{res}, N}(\sigma) - 1) \to
E - b$ independently of $\sigma$, so no nonconstant exponent function $\lambda$ can exist. -/
theorem not_hasStrongDiscrimination_of_nonpos_delta {α E Δ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ ≤ 0) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    ¬ HasStrongDiscrimination b (fun N σ ↦ responseProbN N α E Δ σ (μ N)) := by
  refine not_hasStrongDiscrimination_of_tendsto_const (c := E - b) fun σ ↦ ?_
  have hlim := tendsto_log_responseProbN (Δ := Δ) (σ := σ) hα hE hb hμ_pos hμ_asymp
  rwa [lambdaExponent_eq_E_of_nonpos hα hE hΔ σ] at hlim

/-- Failure of strong discrimination for the finite-$N$ ODE network at detailed balance
$\Delta = 0$. -/
theorem not_hasStrongDiscrimination_responseProbN_zero_delta {α E b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    ¬ HasStrongDiscrimination b (fun N σ ↦ responseProbN N α E 0 σ (μ N)) :=
  not_hasStrongDiscrimination_of_nonpos_delta hα hE le_rfl hb hμ_pos hμ_asymp

/-- Local-energy subcritical independence: whenever $\Delta < \Delta_c(\sigma_1)$ and
$\Delta < \Delta_c(\sigma_2)$, the ODE exponential decay rates at $\sigma_1$ and $\sigma_2$ are
identical and equal to $E - b$. -/
theorem tendsto_log_responseProbN_subcrit_indep_sigma {α E Δ σ₁ σ₂ b : ℝ} (hα : 0 < α)
    (hE : 0 < E) (hΔ₁ : Δ < critDelta α E σ₁) (hΔ₂ : Δ < critDelta α E σ₂) (hb : 0 < b)
    {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.log (1 / responseProbN N α E Δ σ₁ (μ N) - 1))
        atTop (𝓝 (E - b)) ∧
      Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.log (1 / responseProbN N α E Δ σ₂ (μ N) - 1))
        atTop (𝓝 (E - b)) :=
  ⟨tendsto_log_responseProbN_subcrit hα hE hΔ₁ hb hμ_pos hμ_asymp,
    tendsto_log_responseProbN_subcrit hα hE hΔ₂ hb hμ_pos hμ_asymp⟩

/-- Local-energy supercritical strict monotonicity: whenever $\Delta > \Delta_c(\sigma_0)$, there
exists an open interval around $\sigma_0$ on which the ODE exponential decay rate
$\sigma \mapsto \psi_\Delta(\sigma, E) - b$ is strictly increasing in $\sigma$. -/
theorem tendsto_log_responseProbN_supercrit_strictMono {α E Δ σ₀ b : ℝ} (hα : 0 < α)
    (hE : 0 < E) (hΔ : critDelta α E σ₀ < Δ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ σ₁ σ₂ : ℝ, σ₁ ∈ Set.Ioo (σ₀ - ε) (σ₀ + ε) →
      σ₂ ∈ Set.Ioo (σ₀ - ε) (σ₀ + ε) → σ₁ < σ₂ →
      lambdaExponent α E Δ σ₁ - b < lambdaExponent α E Δ σ₂ - b ∧
        Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.log (1 / responseProbN N α E Δ σ₁ (μ N) - 1))
          atTop (𝓝 (lambdaExponent α E Δ σ₁ - b)) ∧
        Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.log (1 / responseProbN N α E Δ σ₂ (μ N) - 1))
          atTop (𝓝 (lambdaExponent α E Δ σ₂ - b)) := by
  have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
  have hcont : Continuous (fun σ : ℝ ↦ critDelta α E σ) := by
    simp_rw [critDelta_def]
    refine Continuous.log (continuous_const.add (Real.continuous_exp.div_const _)) fun σ ↦ ?_
    have : 0 < 1 + Real.exp σ / (α * (Real.exp E - 1)) := by positivity
    exact this.ne'
  have hmem : {σ : ℝ | critDelta α E σ < Δ} ∈ 𝓝 σ₀ :=
    (isOpen_lt hcont continuous_const).mem_nhds hΔ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨ε, hε, fun σ₁ σ₂ h1 h2 hlt ↦ ?_⟩
  have hdist1 : σ₁ ∈ Metric.ball σ₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [h1.1, h1.2]
  have hdist2 : σ₂ ∈ Metric.ball σ₀ ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [h2.1, h2.2]
  have hc1 : critDelta α E σ₁ < Δ := hball hdist1
  have hc2 : critDelta α E σ₂ < Δ := hball hdist2
  refine ⟨?_, tendsto_log_responseProbN hα hE hb hμ_pos hμ_asymp,
    tendsto_log_responseProbN hα hE hb hμ_pos hμ_asymp⟩
  rw [lambdaExponent_of_not_lt (not_lt_of_gt hc1), lambdaExponent_of_not_lt (not_lt_of_gt hc2)]
  linarith [strictMono_psiExponent hα E Δ hlt]

/-- Concrete intended-domain joint non-vacuity witness for `hasStrongDiscrimination_responseProbN`
at the Figure-2 parameters $\alpha = 1, E = \log 3, \Delta = 2, b = \log 2, \mu(N) = e^{-N \log 2}$.
-/
theorem rigorous_strong_discrimination_witness :
    HasStrongDiscrimination (Real.log 2)
      (fun N σ ↦ responseProbN N 1 (Real.log 3) 2 σ (Real.exp (-(Real.log 2) * (N : ℝ)))) := by
  have hμ_asymp : Tendsto (fun N : ℕ ↦
      Real.exp (-(Real.log 2) * (N : ℝ)) / Real.exp (-(Real.log 2) * (N : ℝ))) atTop (𝓝 1) := by
    simp
  exact hasStrongDiscrimination_responseProbN zero_lt_one (Real.log_pos (by norm_num))
    supercritical_witness_fig2.2.1 supercritical_witness_fig2.2.2
    (fun _ ↦ Real.exp_pos _) hμ_asymp

/-- Concrete intended-domain joint non-vacuity witness for
`not_hasStrongDiscrimination_responseProbN_zero_delta` at $\alpha = 1, E = \log 3, \Delta = 0,
b = \log 2, \mu(N) = e^{-N \log 2}$. -/
theorem rigorous_detailed_balance_no_discrimination_witness :
    ¬ HasStrongDiscrimination (Real.log 2)
      (fun N σ ↦ responseProbN N 1 (Real.log 3) 0 σ (Real.exp (-(Real.log 2) * (N : ℝ)))) := by
  have hμ_asymp : Tendsto (fun N : ℕ ↦
      Real.exp (-(Real.log 2) * (N : ℝ)) / Real.exp (-(Real.log 2) * (N : ℝ))) atTop (𝓝 1) := by
    simp
  exact not_hasStrongDiscrimination_responseProbN_zero_delta zero_lt_one
    (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num)) (fun _ ↦ Real.exp_pos _) hμ_asymp

end StrongDiscriminationRemark

end Papers.arxiv_2508_19983
