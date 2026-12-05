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

public import Papers.arxiv_2508_19983.FiniteNetworkBoundaryAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Large-$N$ Mass Divergence and $\hat{n}_N(0)$ Asymptotics for Finite Networks

This module establishes the middle part of Section 6 (`\label{sec:rigorous}`, lines 1791–1835 of
`main.tex`) of E. Franco and J. J. L. Velázquez, *Critical lack of equilibrium in stochastic kinetic
proofreading* (`arXiv:2508.19983`): subcritical, critical, and supercritical asymptotics of
$\hat{n}_N(0) / \hat{n}_S(0)$, divergence $\hat{M}(0) \to +\infty$, free-ligand fraction
convergence $\hat{n}_S(0) / \hat{M}(0) \to \overline{n}_S$, the Section 6 Proposition, and the
erratum counterexample for the exponent sign typo in line 1800 of `main.tex`.

## Main declarations

- `Papers.arxiv_2508_19983.tendsto_laplaceZeroC_last_div_laplaceZeroS_subcrit`,
  `Papers.arxiv_2508_19983.tendsto_laplaceZeroC_last_div_laplaceZeroS_supercrit`,
  `Papers.arxiv_2508_19983.tendsto_laplaceZeroC_last_div_laplaceZeroS_crit`,
  `Papers.arxiv_2508_19983.tendsto_laplaceZeroC_last_div_laplaceZeroS_zero`: last-complex
  ratios relative to $\hat{n}_S(0)$ and universal decay $\hat{n}_N(0) / \hat{n}_S(0) \to 0$.
- `Papers.arxiv_2508_19983.tendsto_laplaceZeroM_atTop`,
  `Papers.arxiv_2508_19983.tendsto_laplaceZeroS_div_laplaceZeroM`: unconditional divergence
  $\hat{M}(0) \to +\infty$ and free-ligand fraction $\hat{n}_S(0) / \hat{M}(0) \to \overline{n}_S$.
- `Papers.arxiv_2508_19983.tendsto_laplaceZeroC_last_subcrit`,
  `Papers.arxiv_2508_19983.tendsto_laplaceZeroC_last_supercrit`,
  `Papers.arxiv_2508_19983.tendsto_laplaceZeroC_last_crit`,
  `Papers.arxiv_2508_19983.tendsto_prop_sec6_written_supercrit_atTop`,
  `Papers.arxiv_2508_19983.not_tendsto_prop_sec6_written_supercrit`,
  `Papers.arxiv_2508_19983.prop_sec6_written_supercrit_erratum_witness`: Section 6 Proposition
  and erratum witness for line 1800 of `main.tex`.

## Source correspondence

In `main.tex` (`arXiv:2508.19983`), Section 6 (Proposition,
lines 1791–1835):
- `tendsto_laplaceZeroM_atTop`, `tendsto_laplaceZeroS_div_laplaceZeroM`: total mass and free ligand.
- `tendsto_laplaceZeroC_last_subcrit`, `tendsto_laplaceZeroC_last_supercrit`,
  `tendsto_laplaceZeroC_last_crit`: subcritical, supercritical, and critical $\hat{n}_N(0)$ limits.

## Formalization Notes

In Section 6 (Proposition, line 1800 of `main.tex`), the supercritical asymptotic for $\hat{n}_N(0)$
writes $e^{-N[E + \log(\varphi(\sigma))]}$ instead of $e^{-N[E - \log(\varphi(\sigma))]}$. Because
$\varphi(\sigma) > 1$ whenever $\Delta > \Delta_c(\sigma)$, the ratio against the written
expression diverges to $+\infty$ (`tendsto_prop_sec6_written_supercrit_atTop`,
`prop_sec6_written_supercrit_erratum_witness`).
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2508_19983

private lemma tendsto_exp_neg_mul_nat {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N : ℕ ↦ Real.exp (-(N : ℝ) * r)) atTop (𝓝 0) := by
  have hbot : Tendsto (fun N : ℕ ↦ (-r) * (N : ℝ)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hr) tendsto_natCast_atTop_atTop
  simpa [Function.comp_def, mul_comm] using Real.tendsto_exp_atBot.comp hbot

private lemma tendsto_nat_mul_exp_neg {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.exp (-(N : ℝ) * r)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa [Real.exp_neg] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 := h0.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
  have hcongr : (fun N : ℕ ↦ (N : ℝ) * Real.exp (-(N : ℝ) * r)) =
      fun N : ℕ ↦ r⁻¹ * ((r * (N : ℝ)) * Real.exp (-(r * (N : ℝ)))) := by
    ext N
    have heq : -(r * (N : ℝ)) = -(N : ℝ) * r := by ring
    rw [heq]; field_simp [hr.ne']
  rw [hcongr]
  simpa using h2.const_mul r⁻¹

private lemma tendsto_phiMuOne_comp {b : ℝ} (α E Δ σ : ℝ) (hb : 0 < b) {μ : ℕ → ℝ}
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ phiMuOne α E Δ σ (μ N)) atTop (𝓝 (phiRate α E Δ σ)) :=
  (tendsto_phiMuOne_zero α E Δ σ).comp (tendsto_mu_zero hb hμ_asymp)

private lemma tendsto_phiMuTwo_comp {b : ℝ} (α E Δ σ : ℝ) (hb : 0 < b) {μ : ℕ → ℝ}
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ phiMuTwo α E Δ σ (μ N)) atTop (𝓝 (phiRateTwo α E Δ σ)) :=
  (tendsto_phiMuTwo_zero α E Δ σ).comp (tendsto_mu_zero hb hμ_asymp)

section MassAndLastComplexAsymptotics

private lemma laplaceZeroC_last_div_laplaceZeroS_eq (N : ℕ) {α : ℝ} (hα : 0 < α) (E Δ σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ)
    (hA : μ + Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) ≠ 0) :
    laplaceZeroC N α E Δ σ μ ⟨N, Nat.lt_succ_self N⟩ / laplaceZeroS N α E Δ σ μ =
      Real.exp (-(N : ℝ) * E) *
        ((coeffAMu α E Δ σ μ *
            (phiMuTwo α E Δ σ μ ^ N * (phiMuTwo α E Δ σ μ - 1) -
              phiMuOne α E Δ σ μ ^ N * (phiMuOne α E Δ σ μ - 1)) +
          (finiteGN α E Δ σ μ N - coeffAMu α E Δ σ μ) *
            phiMuOne α E Δ σ μ ^ N * phiMuTwo α E Δ σ μ ^ N *
              (phiMuTwo α E Δ σ μ - phiMuOne α E Δ σ μ)) /
          (phiMuTwo α E Δ σ μ ^ (N + 1) - phiMuOne α E Δ σ μ ^ (N + 1))) := by
  rw [laplaceZeroC_eq_finiteStStSeq N hα E Δ σ hμ hA ⟨N, Nat.lt_succ_self N⟩,
    laplaceZeroC_zero_eq_finiteGN_mul N hα E Δ σ hμ hA,
    finiteStStSeq_last_eq_div hα E Δ σ hμ.le N (laplaceZeroS N α E Δ σ μ)]
  rw [mul_assoc, mul_div_cancel_left₀ _ (laplaceZeroS_pos N hα E Δ σ hμ).ne']

/-- Subcritical last-complex ratio relative to free ligand:
$\hat{n}_N(0) / (\hat{n}_S(0) e^{-N E}) \to A(0)(1 - \varphi_2^{-1})$. -/
theorem tendsto_laplaceZeroC_last_div_laplaceZeroS_subcrit {α E Δ σ b : ℝ} (hα : 0 < α)
    (hE : 0 < E) (hΔ : Δ < critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ /
        (laplaceZeroS N α E Δ σ (μ N) * Real.exp (-(N : ℝ) * E)))
      atTop (𝓝 (coeffAZero α E Δ σ * (1 - 1 / phiRateTwo α E Δ σ))) := by
  have hφ1 := tendsto_phiMuOne_comp α E Δ σ hb hμ_asymp
  have hφ2 := tendsto_phiMuTwo_comp α E Δ σ hb hμ_asymp
  have hA := tendsto_coeffAMu hα hE hΔ.ne hb hμ_asymp
  have hG := tendsto_finiteGN hα hE hΔ.ne hb hμ_pos hμ_asymp
  have hinv := tendsto_inv_phiMuTwo_pow_succ hα hE Δ σ hμ_pos
  have hφ1_pow : Tendsto (fun N : ℕ ↦ phiMuOne α E Δ σ (μ N) ^ N) atTop (𝓝 0) := by
    have hlt : phiRate α E Δ σ < 1 := (phiRate_lt_one_iff hα hE Δ σ).mpr hΔ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (phiRate_pos hα E Δ σ).le hlt)
      (Eventually.of_forall fun N ↦ pow_nonneg (phiMuOne_pos hα E Δ σ (hμ_pos N).le).le N)
      (Eventually.of_forall fun N ↦ pow_le_pow_left₀ (phiMuOne_pos hα E Δ σ (hμ_pos N).le).le
        (phiMuOne_le_phiRate hα E Δ σ (hμ_pos N).le) N)
  have hφ2_pos : 0 < phiRateTwo α E Δ σ :=
    (phiRate_pos hα E Δ σ).trans (phiRate_lt_phiRateTwo hα E Δ σ)
  have hterm1 : Tendsto (fun N : ℕ ↦
      coeffAMu α E Δ σ (μ N) *
        (1 - 1 / phiMuTwo α E Δ σ (μ N) -
          phiMuOne α E Δ σ (μ N) ^ N * (phiMuOne α E Δ σ (μ N) - 1) *
            (phiMuTwo α E Δ σ (μ N))⁻¹ ^ (N + 1)))
      atTop (𝓝 (coeffAZero α E Δ σ * (1 - 1 / phiRateTwo α E Δ σ))) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div hφ2 hφ2_pos.ne')
    have h2 := (hφ1_pow.mul (hφ1.sub_const 1)).mul hinv
    simpa using hA.mul (h1.sub h2)
  have hterm2 : Tendsto (fun N : ℕ ↦
      (finiteGN α E Δ σ (μ N) N - coeffAMu α E Δ σ (μ N)) *
        phiMuOne α E Δ σ (μ N) ^ N *
        (1 - phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N)))
      atTop (𝓝 0) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hφ1.div hφ2 hφ2_pos.ne')
    simpa using ((hG.sub hA).mul hφ1_pow).mul h1
  have hlim : Tendsto (fun N : ℕ ↦
      (coeffAMu α E Δ σ (μ N) *
          (1 - 1 / phiMuTwo α E Δ σ (μ N) -
            phiMuOne α E Δ σ (μ N) ^ N * (phiMuOne α E Δ σ (μ N) - 1) *
              (phiMuTwo α E Δ σ (μ N))⁻¹ ^ (N + 1)) +
        (finiteGN α E Δ σ (μ N) N - coeffAMu α E Δ σ (μ N)) *
          phiMuOne α E Δ σ (μ N) ^ N *
          (1 - phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N))) /
        (1 - (phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N)) ^ (N + 1)))
      atTop (𝓝 (coeffAZero α E Δ σ * (1 - 1 / phiRateTwo α E Δ σ))) := by
    simpa [Pi.div_def] using (hterm1.add hterm2).div
      (tendsto_one_sub_phiMuOne_div_phiMuTwo_pow_succ hα E Δ σ hμ_pos) one_ne_zero
  refine hlim.congr' ?_
  filter_upwards [eventually_denomAMu_ne_zero hα hE Δ σ hb hμ_pos hμ_asymp] with N hAN
  rw [← div_div, laplaceZeroC_last_div_laplaceZeroS_eq N hα E Δ σ (hμ_pos N) hAN,
    mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
  set φ₁ := phiMuOne α E Δ σ (μ N)
  set φ₂ := phiMuTwo α E Δ σ (μ N)
  set A := coeffAMu α E Δ σ (μ N)
  set G := finiteGN α E Δ σ (μ N) N
  have hφ2N_pos : 0 < φ₂ := phiMuTwo_pos hα E Δ σ (hμ_pos N).le
  have hpow2 : φ₂ ^ (N + 1) ≠ 0 := pow_ne_zero _ hφ2N_pos.ne'
  have hden_ne : φ₂ ^ (N + 1) - φ₁ ^ (N + 1) ≠ 0 :=
    (phiMuTwo_pow_sub_phiMuOne_pow_pos hα E Δ σ (hμ_pos N).le N).ne'
  rw [inv_pow, div_pow, pow_succ φ₂ N]
  have hpow2' : φ₂ ^ N * φ₂ ≠ 0 := by rwa [← pow_succ]
  have hden_ne' : φ₂ ^ N * φ₂ - φ₁ ^ (N + 1) ≠ 0 := by rwa [← pow_succ]
  field_simp [hφ2N_pos.ne', hpow2, hpow2', hden_ne, hden_ne']

/-- Supercritical last-complex ratio relative to free ligand:
$\hat{n}_N(0) / (\hat{n}_S(0) e^{-N \psi_\Delta(\sigma, E)}) \to
(G - A(0))(1 - \varphi(\sigma) / \varphi_2(\sigma))$. -/
theorem tendsto_laplaceZeroC_last_div_laplaceZeroS_supercrit {α E Δ σ b : ℝ} (hα : 0 < α)
    (hE : 0 < E) (hΔ : critDelta α E σ < Δ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ /
        (laplaceZeroS N α E Δ σ (μ N) * Real.exp (-(N : ℝ) * psiExponent α E Δ σ)))
      atTop (𝓝 ((coeffGZero α E Δ σ - coeffAZero α E Δ σ) *
        (1 - phiRate α E Δ σ / phiRateTwo α E Δ σ))) := by
  have hφ0_pos : 0 < phiRate α E Δ σ := phiRate_pos hα E Δ σ
  have hφ0_gt1 : 1 < phiRate α E Δ σ := (phiRate_gt_one_iff hα hE Δ σ).mpr hΔ
  have hφ2_pos : 0 < phiRateTwo α E Δ σ := hφ0_pos.trans (phiRate_lt_phiRateTwo hα E Δ σ)
  have hφ1 := tendsto_phiMuOne_comp α E Δ σ hb hμ_asymp
  have hφ2 := tendsto_phiMuTwo_comp α E Δ σ hb hμ_asymp
  have hA := tendsto_coeffAMu hα hE hΔ.ne' hb hμ_asymp
  have hG := tendsto_finiteGN hα hE hΔ.ne' hb hμ_pos hμ_asymp
  have hinv2 := tendsto_inv_phiMuTwo_pow_succ hα hE Δ σ hμ_pos
  have hinv0 : Tendsto (fun N : ℕ ↦ (phiRate α E Δ σ)⁻¹ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hφ0_pos.le)
      (inv_lt_one_of_one_lt₀ hφ0_gt1)
  have hstab := tendsto_pow_phiMuOne_div_phiRate hα E Δ σ hb hμ_pos hμ_asymp
  have hterm1 : Tendsto (fun N : ℕ ↦
      coeffAMu α E Δ σ (μ N) *
        ((phiRate α E Δ σ)⁻¹ ^ N * (1 - 1 / phiMuTwo α E Δ σ (μ N)) -
          (phiMuOne α E Δ σ (μ N) / phiRate α E Δ σ) ^ N *
            (phiMuOne α E Δ σ (μ N) - 1) * (phiMuTwo α E Δ σ (μ N))⁻¹ ^ (N + 1)))
      atTop (𝓝 0) := by
    have h1 := hinv0.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div hφ2 hφ2_pos.ne'))
    have h2 := (hstab.mul (hφ1.sub_const 1)).mul hinv2
    simpa using hA.mul (h1.sub h2)
  have hterm2 : Tendsto (fun N : ℕ ↦
      (finiteGN α E Δ σ (μ N) N - coeffAMu α E Δ σ (μ N)) *
        (phiMuOne α E Δ σ (μ N) / phiRate α E Δ σ) ^ N *
        (1 - phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N)))
      atTop (𝓝 ((coeffGZero α E Δ σ - coeffAZero α E Δ σ) *
        (1 - phiRate α E Δ σ / phiRateTwo α E Δ σ))) := by
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hφ1.div hφ2 hφ2_pos.ne')
    simpa using ((hG.sub hA).mul hstab).mul h1
  have hlim : Tendsto (fun N : ℕ ↦
      (coeffAMu α E Δ σ (μ N) *
          ((phiRate α E Δ σ)⁻¹ ^ N * (1 - 1 / phiMuTwo α E Δ σ (μ N)) -
            (phiMuOne α E Δ σ (μ N) / phiRate α E Δ σ) ^ N *
              (phiMuOne α E Δ σ (μ N) - 1) * (phiMuTwo α E Δ σ (μ N))⁻¹ ^ (N + 1)) +
        (finiteGN α E Δ σ (μ N) N - coeffAMu α E Δ σ (μ N)) *
          (phiMuOne α E Δ σ (μ N) / phiRate α E Δ σ) ^ N *
          (1 - phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N))) /
        (1 - (phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N)) ^ (N + 1)))
      atTop (𝓝 ((coeffGZero α E Δ σ - coeffAZero α E Δ σ) *
        (1 - phiRate α E Δ σ / phiRateTwo α E Δ σ))) := by
    simpa [Pi.div_def] using (hterm1.add hterm2).div
      (tendsto_one_sub_phiMuOne_div_phiMuTwo_pow_succ hα E Δ σ hμ_pos) one_ne_zero
  refine hlim.congr' ?_
  filter_upwards [eventually_denomAMu_ne_zero hα hE Δ σ hb hμ_pos hμ_asymp] with N hAN
  have hpsi : Real.exp (-(N : ℝ) * psiExponent α E Δ σ) =
      Real.exp (-(N : ℝ) * E) * phiRate α E Δ σ ^ N := by
    rw [psiExponent_def]
    have hpow_exp : phiRate α E Δ σ ^ N = Real.exp ((N : ℝ) * Real.log (phiRate α E Δ σ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hφ0_pos, mul_comm]
    rw [hpow_exp, ← Real.exp_add]; congr 1; ring
  rw [hpsi, ← mul_assoc, ← div_div, ← div_div,
    laplaceZeroC_last_div_laplaceZeroS_eq N hα E Δ σ (hμ_pos N) hAN,
    mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
  set φ₀ := phiRate α E Δ σ
  set φ₁ := phiMuOne α E Δ σ (μ N)
  set φ₂ := phiMuTwo α E Δ σ (μ N)
  set A := coeffAMu α E Δ σ (μ N)
  set G := finiteGN α E Δ σ (μ N) N
  have hφ2N_pos : 0 < φ₂ := phiMuTwo_pos hα E Δ σ (hμ_pos N).le
  have hpow0 : φ₀ ^ N ≠ 0 := pow_ne_zero _ hφ0_pos.ne'
  have hden_ne : φ₂ ^ (N + 1) - φ₁ ^ (N + 1) ≠ 0 :=
    (phiMuTwo_pow_sub_phiMuOne_pow_pos hα E Δ σ (hμ_pos N).le N).ne'
  simp only [inv_pow, div_pow, pow_succ]
  have hden_ne' : φ₂ ^ N * φ₂ - φ₁ ^ N * φ₁ ≠ 0 := by
    simpa [pow_succ] using hden_ne
  field_simp [hφ0_pos.ne', hφ2N_pos.ne', hpow0, hden_ne']

private lemma crit_denom_eq {α E Δ σ : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ = critDelta α E σ) :
    Real.exp σ + α * Real.exp Δ - α = α * Real.exp E * (Real.exp Δ - 1) := by
  have hzero : Real.exp σ - α * (Real.exp Δ - 1) * (Real.exp E - 1) = 0 := by
    by_contra hne; exact ((denomAZero_ne_zero_iff hα hE Δ σ).mp hne) hΔ
  linarith

private lemma tendsto_denomFiniteGN_crit {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ = critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      Real.exp σ + α * Real.exp Δ + μ N - α * finitePsiN α E Δ σ (μ N) N)
      atTop (𝓝 (α * Real.exp E * (Real.exp Δ - 1))) := by
  have h1 := ((tendsto_const_nhds (x := Real.exp σ + α * Real.exp Δ)).add
    (tendsto_mu_zero hb hμ_asymp)).sub
    ((tendsto_finitePsiN hα E Δ σ hb hμ_pos hμ_asymp).const_mul α)
  have hlim : Real.exp σ + α * Real.exp Δ + 0 - α * phiRate α E Δ σ =
      α * Real.exp E * (Real.exp Δ - 1) := by
    rw [(phiRate_eq_one_iff hα hE Δ σ).mpr hΔ, mul_one, add_zero, crit_denom_eq hα hE hΔ]
  rwa [hlim] at h1

private lemma tendsto_mu_mul_finiteGN_sub_coeffAMu_crit {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ = critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ μ N * (finiteGN α E Δ σ (μ N) N - coeffAMu α E Δ σ (μ N)))
      atTop (𝓝 (-1)) := by
  have hΔpos : 0 < Δ := hΔ ▸ critDelta_pos hα hE σ
  have hden_pos : 0 < α * Real.exp E * (Real.exp Δ - 1) :=
    mul_pos (mul_pos hα (Real.exp_pos E)) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hΔpos))
  have hnum : Tendsto (fun N : ℕ ↦
      α * ((phiMuOne α E Δ σ (μ N) - phiMuTwo α E Δ σ (μ N)) /
          (phiMuTwo α E Δ σ (μ N) ^ (N + 1) - phiMuOne α E Δ σ (μ N) ^ (N + 1)) -
        Real.exp E * (Real.exp Δ - 1)))
      atTop (𝓝 (-(α * Real.exp E * (Real.exp Δ - 1)))) := by
    have h1 := ((tendsto_phiMuOne_sub_phiMuTwo_div_pow hα hE Δ σ hb hμ_pos hμ_asymp).sub_const
      (Real.exp E * (Real.exp Δ - 1))).const_mul α
    have hlim : α * (0 - Real.exp E * (Real.exp Δ - 1)) = -(α * Real.exp E * (Real.exp Δ - 1)) :=
      by ring
    rwa [hlim] at h1
  have hlim : Tendsto (fun N : ℕ ↦
      (α * ((phiMuOne α E Δ σ (μ N) - phiMuTwo α E Δ σ (μ N)) /
          (phiMuTwo α E Δ σ (μ N) ^ (N + 1) - phiMuOne α E Δ σ (μ N) ^ (N + 1)) -
        Real.exp E * (Real.exp Δ - 1))) /
        (Real.exp σ + α * Real.exp Δ + μ N - α * finitePsiN α E Δ σ (μ N) N))
      atTop (𝓝 (-1)) := by
    have hdiv := hnum.div (tendsto_denomFiniteGN_crit hα hE hΔ hb hμ_pos hμ_asymp) hden_pos.ne'
    rw [neg_div, div_self hden_pos.ne'] at hdiv
    simpa [Pi.div_def] using hdiv
  refine hlim.congr' ?_
  filter_upwards [eventually_denomAMu_ne_zero hα hE Δ σ hb hμ_pos hμ_asymp] with N hAN
  rw [finiteGN_sub_coeffAMu hα E Δ σ (hμ_pos N).le hAN N, coeffAMu_crit hα hE hΔ (μ N)]
  have hμne : μ N ≠ 0 := (hμ_pos N).ne'
  have hDne : Real.exp σ + α * Real.exp Δ + μ N - α * finitePsiN α E Δ σ (μ N) N ≠ 0 :=
    (denomFiniteGN_pos hα E Δ σ (hμ_pos N).le N).ne'
  field_simp [hμne, hDne]

private lemma tendsto_one_sub_phiMuOne_div_mu_crit {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ = critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ (1 - phiMuOne α E Δ σ (μ N)) / μ N)
      atTop (𝓝 ((α * (Real.exp (E + Δ) - 1))⁻¹)) := by
  have hφ1 := tendsto_phiMuOne_comp α E Δ σ hb hμ_asymp
  have hφ1_eq : phiRate α E Δ σ = 1 := (phiRate_eq_one_iff hα hE Δ σ).mpr hΔ
  have hΔpos : 0 < Δ := hΔ ▸ critDelta_pos hα hE σ
  have hden_pos : 0 < α * (Real.exp (E + Δ) - 1) :=
    mul_pos hα (sub_pos.mpr (Real.one_lt_exp_iff.mpr (add_pos hE hΔpos)))
  have hcongr : (fun N : ℕ ↦ (1 - phiMuOne α E Δ σ (μ N)) / μ N) =
      fun N : ℕ ↦ phiMuOne α E Δ σ (μ N) /
        (α * (Real.exp (E + Δ) - phiMuOne α E Δ σ (μ N))) :=
    funext fun N ↦ one_sub_phiMuOne_div_mu_crit hα hE hΔ (hμ_pos N)
  rw [hcongr]
  have hden : Tendsto (fun N : ℕ ↦ α * (Real.exp (E + Δ) - phiMuOne α E Δ σ (μ N)))
      atTop (𝓝 (α * (Real.exp (E + Δ) - 1))) := by
    have h1 := ((tendsto_const_nhds (x := Real.exp (E + Δ))).sub hφ1).const_mul α
    rwa [hφ1_eq] at h1
  have hdiv := hφ1.div hden hden_pos.ne'
  rwa [hφ1_eq, one_div] at hdiv

private lemma tendsto_one_sub_phiMuOne_pow_div_nat_mul_mu_crit {α E Δ σ b : ℝ} (hα : 0 < α)
    (hE : 0 < E) (hΔ : Δ = critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ (1 - phiMuOne α E Δ σ (μ N) ^ N) / ((N : ℝ) * μ N))
      atTop (𝓝 ((α * (Real.exp (E + Δ) - 1))⁻¹)) := by
  have hφ1_eq : phiRate α E Δ σ = 1 := (phiRate_eq_one_iff hα hE Δ σ).mpr hΔ
  have hpow : Tendsto (fun N : ℕ ↦ phiMuOne α E Δ σ (μ N) ^ N) atTop (𝓝 1) := by
    simpa [hφ1_eq] using tendsto_pow_phiMuOne_div_phiRate hα E Δ σ hb hμ_pos hμ_asymp
  have havg : Tendsto (fun N : ℕ ↦
      (∑ j ∈ Finset.range N, phiMuOne α E Δ σ (μ N) ^ j) / (N : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hpow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hx_pos := phiMuOne_pos hα E Δ σ (hμ_pos N).le
      have hx_le : phiMuOne α E Δ σ (μ N) ≤ 1 :=
        hφ1_eq ▸ phiMuOne_le_phiRate hα E Δ σ (hμ_pos N).le
      have hsum_ge : (N : ℝ) * phiMuOne α E Δ σ (μ N) ^ N ≤
          ∑ j ∈ Finset.range N, phiMuOne α E Δ σ (μ N) ^ j := by
        calc
          (N : ℝ) * phiMuOne α E Δ σ (μ N) ^ N
            = ∑ _j ∈ Finset.range N, phiMuOne α E Δ σ (μ N) ^ N := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ _ := Finset.sum_le_sum fun j hj ↦
              pow_le_pow_of_le_one hx_pos.le hx_le (Finset.mem_range.mp hj).le
      exact (le_div_iff₀ hNpos).mpr (by linarith)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hx_pos := phiMuOne_pos hα E Δ σ (hμ_pos N).le
      have hx_le : phiMuOne α E Δ σ (μ N) ≤ 1 :=
        hφ1_eq ▸ phiMuOne_le_phiRate hα E Δ σ (hμ_pos N).le
      have hsum_le : (∑ j ∈ Finset.range N, phiMuOne α E Δ σ (μ N) ^ j) ≤ (N : ℝ) := by
        calc
          _ ≤ ∑ _j ∈ Finset.range N, (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ hx_pos.le hx_le
          _ = (N : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact (div_le_one hNpos).mpr hsum_le
  have hprod : Tendsto (fun N : ℕ ↦ ((1 - phiMuOne α E Δ σ (μ N)) / μ N) *
      ((∑ j ∈ Finset.range N, phiMuOne α E Δ σ (μ N) ^ j) / (N : ℝ)))
      atTop (𝓝 ((α * (Real.exp (E + Δ) - 1))⁻¹)) := by
    simpa using (tendsto_one_sub_phiMuOne_div_mu_crit hα hE hΔ hb hμ_pos hμ_asymp).mul havg
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hμne : μ N ≠ 0 := (hμ_pos N).ne'
  rw [one_sub_phiMuOne_div_mu_crit hα hE hΔ (hμ_pos N),
    show (1 - phiMuOne α E Δ σ (μ N) ^ N) / ((N : ℝ) * μ N) =
      ((1 - phiMuOne α E Δ σ (μ N) ^ N) / μ N) / (N : ℝ) by field_simp [hNne, hμne],
    one_sub_phiMuOne_pow_div_mu_crit hα hE hΔ (hμ_pos N) N]
  ring

private lemma tendsto_crit_bracket_div_nat {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ = critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      (coeffAMu α E Δ σ (μ N) * (phiMuTwo α E Δ σ (μ N) - 1) +
        (finiteGN α E Δ σ (μ N) N - coeffAMu α E Δ σ (μ N)) *
          (phiMuTwo α E Δ σ (μ N) - phiMuOne α E Δ σ (μ N))) / (N : ℝ))
      atTop (𝓝 0) := by
  have hφ1 := tendsto_phiMuOne_comp α E Δ σ hb hμ_asymp
  have hφ2 := tendsto_phiMuTwo_comp α E Δ σ hb hμ_asymp
  have hfac := tendsto_one_sub_phiMuOne_div_mu_crit hα hE hΔ hb hμ_pos hμ_asymp
  have hφ1_eq : phiRate α E Δ σ = 1 := (phiRate_eq_one_iff hα hE Δ σ).mpr hΔ
  have hΔpos : 0 < Δ := hΔ ▸ critDelta_pos hα hE σ
  have hD_pos : 0 < α * Real.exp E * (Real.exp Δ - 1) :=
    mul_pos (mul_pos hα (Real.exp_pos E)) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hΔpos))
  have hNexp : Tendsto (fun N : ℕ ↦
      ((N + 1 : ℕ) : ℝ) * (phiMuTwo α E Δ σ (μ N))⁻¹ ^ (N + 1)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun N : ℕ ↦
        ((N + 1 : ℕ) : ℝ) * Real.exp (-E) ^ (N + 1)) atTop (𝓝 0) := by
      have hcomp := (tendsto_nat_mul_exp_neg hE).comp (tendsto_add_atTop_nat 1)
      refine hcomp.congr fun N ↦ ?_
      dsimp only [Function.comp_def]
      rw [← Real.exp_nat_mul]; congr 2; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun N ↦ mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg (inv_nonneg.mpr (phiMuTwo_pos hα E Δ σ (hμ_pos N).le).le) _))
      (Eventually.of_forall fun N ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine pow_le_pow_left₀ (inv_nonneg.mpr (phiMuTwo_pos hα E Δ σ (hμ_pos N).le).le) ?_ _
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos E) (exp_lt_phiMuTwo hα E Δ σ (hμ_pos N).le).le
  have hsum_bound : Tendsto (fun N : ℕ ↦
      (phiMuTwo α E Δ σ (μ N))⁻¹ ^ (N + 1) *
        (1 + (phiMuTwo α E Δ σ (μ N) - 1) *
          ∑ j ∈ Finset.range (N + 1), phiMuOne α E Δ σ (μ N) ^ j)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun N : ℕ ↦
        (phiMuTwo α E Δ σ (μ N))⁻¹ ^ (N + 1) +
          (phiMuTwo α E Δ σ (μ N) - 1) *
            (((N + 1 : ℕ) : ℝ) * (phiMuTwo α E Δ σ (μ N))⁻¹ ^ (N + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_inv_phiMuTwo_pow_succ hα hE Δ σ hμ_pos).add
        ((hφ2.sub_const 1).mul hNexp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun N ↦ ?_) (Eventually.of_forall fun N ↦ ?_)
    · have h2gt1 : 1 < phiMuTwo α E Δ σ (μ N) :=
        (Real.one_lt_exp_iff.mpr hE).trans (exp_lt_phiMuTwo hα E Δ σ (hμ_pos N).le)
      have h1nn : 0 ≤ ∑ j ∈ Finset.range (N + 1), phiMuOne α E Δ σ (μ N) ^ j :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg (phiMuOne_pos hα E Δ σ (hμ_pos N).le).le _
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans h2gt1).le) _)
        (by nlinarith)
    · have h2gt1 : 1 < phiMuTwo α E Δ σ (μ N) :=
        (Real.one_lt_exp_iff.mpr hE).trans (exp_lt_phiMuTwo hα E Δ σ (hμ_pos N).le)
      have hx_le : phiMuOne α E Δ σ (μ N) ≤ 1 :=
        hφ1_eq ▸ phiMuOne_le_phiRate hα E Δ σ (hμ_pos N).le
      have hsum_le : (∑ j ∈ Finset.range (N + 1), phiMuOne α E Δ σ (μ N) ^ j) ≤
          ((N + 1 : ℕ) : ℝ) := by
        calc
          _ ≤ ∑ _j ∈ Finset.range (N + 1), (1 : ℝ) :=
              Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ (phiMuOne_pos hα E Δ σ (hμ_pos N).le).le hx_le
          _ = ((N + 1 : ℕ) : ℝ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hpow_nn : 0 ≤ (phiMuTwo α E Δ σ (μ N))⁻¹ ^ (N + 1) :=
        pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans h2gt1).le) _
      nlinarith [mul_le_mul_of_nonneg_left hsum_le (sub_pos.mpr h2gt1).le]
  have htail : Tendsto (fun N : ℕ ↦
      (phiMuTwo α E Δ σ (μ N) - phiMuOne α E Δ σ (μ N)) /
          (phiMuTwo α E Δ σ (μ N) ^ (N + 1) - phiMuOne α E Δ σ (μ N) ^ (N + 1)) *
        (1 + (phiMuTwo α E Δ σ (μ N) - 1) *
          ∑ j ∈ Finset.range (N + 1), phiMuOne α E Δ σ (μ N) ^ j)) atTop (𝓝 0) := by
    have hcongr : (fun N : ℕ ↦
        (phiMuTwo α E Δ σ (μ N) - phiMuOne α E Δ σ (μ N)) /
            (phiMuTwo α E Δ σ (μ N) ^ (N + 1) - phiMuOne α E Δ σ (μ N) ^ (N + 1)) *
          (1 + (phiMuTwo α E Δ σ (μ N) - 1) *
            ∑ j ∈ Finset.range (N + 1), phiMuOne α E Δ σ (μ N) ^ j)) =
        fun N : ℕ ↦
          ((phiMuTwo α E Δ σ (μ N) - phiMuOne α E Δ σ (μ N)) *
            ((phiMuTwo α E Δ σ (μ N))⁻¹ ^ (N + 1) *
              (1 + (phiMuTwo α E Δ σ (μ N) - 1) *
                ∑ j ∈ Finset.range (N + 1), phiMuOne α E Δ σ (μ N) ^ j))) /
          (1 - (phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N)) ^ (N + 1)) := by
      ext N
      rw [div_phiMuTwo_pow_sub_phiMuOne_pow hα E Δ σ (hμ_pos N).le N]; ring
    rw [hcongr]
    simpa [Pi.div_def] using ((hφ2.sub hφ1).mul hsum_bound).div
      (tendsto_one_sub_phiMuOne_div_phiMuTwo_pow_succ hα E Δ σ hμ_pos) one_ne_zero
  set L : ℝ := α * (α * (Real.exp (E + Δ) - 1))⁻¹ *
    (phiRateTwo α E Δ σ ^ 2 - phiRateTwo α E Δ σ * (1 + phiRate α E Δ σ) + Real.exp E) /
    (α * Real.exp E * (Real.exp Δ - 1))
  have hB : Tendsto (fun N : ℕ ↦
      coeffAMu α E Δ σ (μ N) * (phiMuTwo α E Δ σ (μ N) - 1) +
        (finiteGN α E Δ σ (μ N) N - coeffAMu α E Δ σ (μ N)) *
          (phiMuTwo α E Δ σ (μ N) - phiMuOne α E Δ σ (μ N))) atTop (𝓝 L) := by
    have hnum : Tendsto (fun N : ℕ ↦
        α * ((1 - phiMuOne α E Δ σ (μ N)) / μ N) *
          (phiMuTwo α E Δ σ (μ N) ^ 2 -
            phiMuTwo α E Δ σ (μ N) * (1 + phiMuOne α E Δ σ (μ N)) + Real.exp E -
            (phiMuTwo α E Δ σ (μ N) - phiMuOne α E Δ σ (μ N)) /
                (phiMuTwo α E Δ σ (μ N) ^ (N + 1) - phiMuOne α E Δ σ (μ N) ^ (N + 1)) *
              (1 + (phiMuTwo α E Δ σ (μ N) - 1) *
                ∑ j ∈ Finset.range (N + 1), phiMuOne α E Δ σ (μ N) ^ j)))
        atTop (𝓝 (α * (α * (Real.exp (E + Δ) - 1))⁻¹ *
          (phiRateTwo α E Δ σ ^ 2 - phiRateTwo α E Δ σ * (1 + phiRate α E Δ σ) + Real.exp E))) := by
      have hpoly := (((hφ2.pow 2).sub (hφ2.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hφ1))).add
        (tendsto_const_nhds (x := Real.exp E))).sub htail
      simpa using (hfac.const_mul α).mul hpoly
    refine (hnum.div (tendsto_denomFiniteGN_crit hα hE hΔ hb hμ_pos hμ_asymp)
      hD_pos.ne').congr' ?_
    filter_upwards [eventually_denomAMu_ne_zero hα hE Δ σ hb hμ_pos hμ_asymp] with N hAN
    have hDne : Real.exp σ + α * Real.exp Δ + μ N - α * finitePsiN α E Δ σ (μ N) N ≠ 0 :=
      (denomFiniteGN_pos hα E Δ σ (hμ_pos N).le N).ne'
    have hcb := critical_bracket_factor hα E Δ σ (hμ_pos N).le hAN N
    have hrew : α * coeffAMu α E Δ σ (μ N) * (1 - phiMuOne α E Δ σ (μ N)) =
        α * ((1 - phiMuOne α E Δ σ (μ N)) / μ N) := by
      rw [coeffAMu_crit hα hE hΔ (μ N)]; ring
    rw [hrew] at hcb
    exact (eq_div_of_mul_eq hDne (by rw [mul_comm]; exact hcb)).symm
  simpa [div_eq_mul_inv] using hB.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

/-- Critical last-complex ratio relative to free ligand (rigorous analog of
`\eqref{asymptotics of n_N crit}`):
$\hat{n}_N(0) / (\hat{n}_S(0) N e^{-N E}) \to (\alpha e^{E + \Delta})^{-1}$. -/
theorem tendsto_laplaceZeroC_last_div_laplaceZeroS_crit {α E Δ σ b : ℝ} (hα : 0 < α)
    (hE : 0 < E) (hΔ : Δ = critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ /
        (laplaceZeroS N α E Δ σ (μ N) * ((N : ℝ) * Real.exp (-(N : ℝ) * E))))
      atTop (𝓝 ((α * Real.exp (E + Δ))⁻¹)) := by
  have hφ1_eq : phiRate α E Δ σ = 1 := (phiRate_eq_one_iff hα hE Δ σ).mpr hΔ
  have hφ2_eq : phiRateTwo α E Δ σ = Real.exp (E + Δ) := by
    have hprod := phiRate_mul_phiRateTwo hα E Δ σ
    rw [hφ1_eq, one_mul, add_comm] at hprod; exact hprod
  have hΔpos : 0 < Δ := hΔ ▸ critDelta_pos hα hE σ
  have hEΔ1 : Real.exp (E + Δ) - 1 ≠ 0 :=
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (add_pos hE hΔpos))).ne'
  have hφ1 := tendsto_phiMuOne_comp α E Δ σ hb hμ_asymp
  have hφ2 := tendsto_phiMuTwo_comp α E Δ σ hb hμ_asymp
  have hpiece2 : Tendsto (fun N : ℕ ↦
      -(μ N * (finiteGN α E Δ σ (μ N) N - coeffAMu α E Δ σ (μ N))) *
        ((1 - phiMuOne α E Δ σ (μ N) ^ N) / ((N : ℝ) * μ N)) *
        (phiMuTwo α E Δ σ (μ N) - phiMuOne α E Δ σ (μ N)))
      atTop (𝓝 α⁻¹) := by
    have h1 := (((tendsto_mu_mul_finiteGN_sub_coeffAMu_crit hα hE hΔ hb hμ_pos hμ_asymp).neg).mul
      (tendsto_one_sub_phiMuOne_pow_div_nat_mul_mu_crit hα hE hΔ hb hμ_pos hμ_asymp)).mul
      (hφ2.sub hφ1)
    have hlim : -(-1 : ℝ) * (α * (Real.exp (E + Δ) - 1))⁻¹ *
        (phiRateTwo α E Δ σ - phiRate α E Δ σ) = α⁻¹ := by
      rw [hφ2_eq, hφ1_eq]; field_simp [hα.ne', hEΔ1]
    rwa [hlim] at h1
  have hpiece3 : Tendsto (fun N : ℕ ↦
      ((1 - phiMuOne α E Δ σ (μ N)) / μ N) *
        (phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N)) ^ N * (N : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_one_sub_phiMuOne_div_mu_crit hα hE hΔ hb hμ_pos hμ_asymp).mul
      (tendsto_phiMuOne_div_phiMuTwo_pow hα E Δ σ hμ_pos)).mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hden : Tendsto (fun N : ℕ ↦
      phiMuTwo α E Δ σ (μ N) *
        (1 - (phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N)) ^ (N + 1)))
      atTop (𝓝 (Real.exp (E + Δ))) := by
    simpa [hφ2_eq] using hφ2.mul (tendsto_one_sub_phiMuOne_div_phiMuTwo_pow_succ hα E Δ σ hμ_pos)
  have hdiv : Tendsto (fun N : ℕ ↦
      ((coeffAMu α E Δ σ (μ N) * (phiMuTwo α E Δ σ (μ N) - 1) +
          (finiteGN α E Δ σ (μ N) N - coeffAMu α E Δ σ (μ N)) *
            (phiMuTwo α E Δ σ (μ N) - phiMuOne α E Δ σ (μ N))) / (N : ℝ) +
        -(μ N * (finiteGN α E Δ σ (μ N) N - coeffAMu α E Δ σ (μ N))) *
          ((1 - phiMuOne α E Δ σ (μ N) ^ N) / ((N : ℝ) * μ N)) *
          (phiMuTwo α E Δ σ (μ N) - phiMuOne α E Δ σ (μ N)) +
        ((1 - phiMuOne α E Δ σ (μ N)) / μ N) *
          (phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N)) ^ N * (N : ℝ)⁻¹) /
        (phiMuTwo α E Δ σ (μ N) *
          (1 - (phiMuOne α E Δ σ (μ N) / phiMuTwo α E Δ σ (μ N)) ^ (N + 1))))
      atTop (𝓝 ((α * Real.exp (E + Δ))⁻¹)) := by
    have h1 := (((tendsto_crit_bracket_div_nat hα hE hΔ hb hμ_pos hμ_asymp).add hpiece2).add
      hpiece3).div hden (Real.exp_ne_zero _)
    have hlim_eq : (0 + α⁻¹ + 0) / Real.exp (E + Δ) = (α * Real.exp (E + Δ))⁻¹ := by
      rw [zero_add, add_zero, div_eq_mul_inv, mul_inv]
    rw [hlim_eq] at h1
    simpa [Pi.div_def] using h1
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    eventually_denomAMu_ne_zero hα hE Δ σ hb hμ_pos hμ_asymp] with N hN hAN
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hμne : μ N ≠ 0 := (hμ_pos N).ne'
  have hrat :
      laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ /
          (laplaceZeroS N α E Δ σ (μ N) * ((N : ℝ) * Real.exp (-(N : ℝ) * E))) =
        (laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ /
            laplaceZeroS N α E Δ σ (μ N)) /
          (N : ℝ) / Real.exp (-(N : ℝ) * E) := by
    rw [div_div, div_div]
  rw [hrat, laplaceZeroC_last_div_laplaceZeroS_eq N hα E Δ σ (hμ_pos N) hAN,
    div_right_comm, mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]
  have hA_crit : coeffAMu α E Δ σ (μ N) = (μ N)⁻¹ := coeffAMu_crit hα hE hΔ (μ N)
  set φ₁ := phiMuOne α E Δ σ (μ N)
  set φ₂ := phiMuTwo α E Δ σ (μ N)
  set G := finiteGN α E Δ σ (μ N) N
  have hφ2N_pos : 0 < φ₂ := phiMuTwo_pos hα E Δ σ (hμ_pos N).le
  have hden_ne : φ₂ ^ (N + 1) - φ₁ ^ (N + 1) ≠ 0 :=
    (phiMuTwo_pow_sub_phiMuOne_pow_pos hα E Δ σ (hμ_pos N).le N).ne'
  rw [hA_crit]
  simp only [div_pow, pow_succ]
  have hden_ne' : φ₂ ^ N * φ₂ - φ₁ ^ N * φ₁ ≠ 0 := by
    simpa [pow_succ] using hden_ne
  field_simp [hNne, hμne, hφ2N_pos.ne', hden_ne']
  ring

/-- Universal exponential decay $\hat{n}_N(0) / \hat{n}_S(0) \to 0$ across all parameter regimes
($\Delta <, =, > \Delta_c(\sigma)$) when $\alpha, E, b > 0$ and $\mu(N) \sim e^{-b N}$. -/
theorem tendsto_laplaceZeroC_last_div_laplaceZeroS_zero {α E b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (Δ σ : ℝ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ / laplaceZeroS N α E Δ σ (μ N))
      atTop (𝓝 0) := by
  rcases lt_trichotomy Δ (critDelta α E σ) with hlt | heq | hgt
  · have hprod := (tendsto_laplaceZeroC_last_div_laplaceZeroS_subcrit hα hE hlt hb hμ_pos
      hμ_asymp).mul (tendsto_exp_neg_mul_nat hE)
    simp only [mul_zero] at hprod
    refine hprod.congr fun N ↦ by rw [← div_div, div_mul_cancel₀ _ (Real.exp_ne_zero _)]
  · have hprod := (tendsto_laplaceZeroC_last_div_laplaceZeroS_crit hα hE heq hb hμ_pos
      hμ_asymp).mul (tendsto_nat_mul_exp_neg hE)
    simp only [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [← div_div, div_mul_cancel₀ _
      (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Real.exp_ne_zero _))]
  · have hprod := (tendsto_laplaceZeroC_last_div_laplaceZeroS_supercrit hα hE hgt hb hμ_pos
      hμ_asymp).mul (tendsto_exp_neg_mul_nat (psiExponent_pos hα E Δ σ))
    simp only [mul_zero] at hprod
    refine hprod.congr fun N ↦ by rw [← div_div, div_mul_cancel₀ _ (Real.exp_ne_zero _)]

/-- Unconditional divergence of total integrated ligand mass $\hat{M}(0) \to +\infty$ across all
regimes ($\Delta <, =, > \Delta_c(\sigma)$ and all $b > 0$, even when $p_{\mathrm{res}, N} \to 1$).
-/
theorem tendsto_laplaceZeroM_atTop {α E b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (Δ σ : ℝ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ laplaceZeroM N α E Δ σ (μ N)) atTop atTop := by
  let r : ℕ → ℝ := fun N ↦ μ N + α * Real.exp Δ *
    (laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ / laplaceZeroS N α E Δ σ (μ N))
  have hr_pos : ∀ N, 0 < r N := fun N ↦ by
    have := hμ_pos N
    have := laplaceZeroC_pos N hα E Δ σ (hμ_pos N) ⟨N, Nat.lt_succ_self N⟩
    have := laplaceZeroS_pos N hα E Δ σ (hμ_pos N)
    dsimp [r]; positivity
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_mu_zero hb hμ_asymp).add
      ((tendsto_laplaceZeroC_last_div_laplaceZeroS_zero hα hE Δ σ hb hμ_pos hμ_asymp).const_mul
        (α * Real.exp Δ))
  have hinv_top : Tendsto (fun N : ℕ ↦ (r N)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_zero
        (Eventually.of_forall hr_pos))
  refine tendsto_atTop_mono (fun N ↦ ?_) hinv_top
  have hcons := laplaceZeroM_conservation N hα.le E Δ σ (hμ_pos N)
  have hS_pos := laplaceZeroS_pos N hα E Δ σ (hμ_pos N)
  have hC_pos := laplaceZeroC_pos N hα E Δ σ (hμ_pos N) ⟨N, Nat.lt_succ_self N⟩
  have hS_le_M : laplaceZeroS N α E Δ σ (μ N) ≤ laplaceZeroM N α E Δ σ (μ N) := by
    rw [laplaceZeroM_def]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦
      (laplaceZeroC_pos N hα E Δ σ (hμ_pos N) k).le]
  have hmul_le : α * Real.exp Δ * laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ ≤
      α * Real.exp Δ *
        (laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ / laplaceZeroS N α E Δ σ (μ N)) *
        laplaceZeroM N α E Δ σ (μ N) := by
    have heq : α * Real.exp Δ * laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ =
        α * Real.exp Δ *
          (laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ / laplaceZeroS N α E Δ σ (μ N)) *
          laplaceZeroS N α E Δ σ (μ N) := by
      field_simp [hS_pos.ne']
    rw [heq]; exact mul_le_mul_of_nonneg_left hS_le_M (by positivity)
  rw [inv_le_iff_one_le_mul₀' (hr_pos N)]
  dsimp [r]; linarith

/-- Universal convergence of the free-ligand mass fraction $\hat{n}_S(0) / \hat{M}(0) \to
\overline{n}_S$ (`steadySignalFrac E σ`) across all parameter regimes (line 1833 of `main.tex`).
-/
theorem tendsto_laplaceZeroS_div_laplaceZeroM {α E b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (Δ σ : ℝ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ laplaceZeroS N α E Δ σ (μ N) / laplaceZeroM N α E Δ σ (μ N))
      atTop (𝓝 (steadySignalFrac E σ)) := by
  have hM_inv : Tendsto (fun N : ℕ ↦ (laplaceZeroM N α E Δ σ (μ N))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_laplaceZeroM_atTop hα hE Δ σ hb hμ_pos hμ_asymp)
  have hE1 : 0 < Real.exp E - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hE)
  have h1S : 1 + (Real.exp E - 1)⁻¹ = Real.exp E / (Real.exp E - 1) := by
    field_simp [hE1.ne']; ring
  have hden_pos : 0 < Real.exp σ + Real.exp E / (Real.exp E - 1) := by positivity
  have hcongr : (fun N : ℕ ↦ laplaceZeroS N α E Δ σ (μ N) / laplaceZeroM N α E Δ σ (μ N)) =
      fun N : ℕ ↦ ((laplaceZeroM N α E Δ σ (μ N))⁻¹ + Real.exp σ) /
        (1 + seriesSN E N + μ N + Real.exp σ) := by
    ext N
    have hEq := laplaceZeroS_eq N hα.le E Δ σ (hμ_pos N)
    have hMpos := laplaceZeroM_pos N hα E Δ σ (hμ_pos N)
    have hDpos : 0 < 1 + seriesSN E N + μ N + Real.exp σ := by
      have := seriesSN_nonneg E N; have := hμ_pos N; positivity
    rw [div_eq_div_iff hMpos.ne' hDpos.ne']
    have h1 : (laplaceZeroM N α E Δ σ (μ N))⁻¹ * laplaceZeroM N α E Δ σ (μ N) = 1 :=
      inv_mul_cancel₀ hMpos.ne'
    linear_combination hEq - h1
  rw [hcongr, steadySignalFrac_def]
  have hnum : Tendsto (fun N : ℕ ↦ (laplaceZeroM N α E Δ σ (μ N))⁻¹ + Real.exp σ)
      atTop (𝓝 (Real.exp σ)) := by
    simpa using hM_inv.add_const (Real.exp σ)
  have hden : Tendsto (fun N : ℕ ↦ 1 + seriesSN E N + μ N + Real.exp σ)
      atTop (𝓝 (Real.exp σ + Real.exp E / (Real.exp E - 1))) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_seriesSN_atTop hE)).add
      (tendsto_mu_zero hb hμ_asymp)).add_const (Real.exp σ)
    have hlim : 1 + (Real.exp E - 1)⁻¹ + 0 + Real.exp σ =
        Real.exp σ + Real.exp E / (Real.exp E - 1) := by rw [h1S]; ring
    rwa [hlim] at h1
  exact hnum.div hden hden_pos.ne'

end MassAndLastComplexAsymptotics

/-! ### Section 6 Proposition: Large-$N$ Asymptotics of $\hat{n}_N(0)$ -/

section Section6Proposition

private lemma tendsto_laplaceZeroC_last_of_div_laplaceZeroS {α E Δ σ b c : ℝ} (hα : 0 < α)
    (hE : 0 < E) (hb : 0 < b) (hc : 0 < c) {μ s : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1))
    (hs_ne : ∀ᶠ N : ℕ in atTop, s N ≠ 0)
    (hlim : Tendsto (fun N : ℕ ↦
      laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ /
        (laplaceZeroS N α E Δ σ (μ N) * s N)) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ ↦
      laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ /
        (steadySignalFrac E σ * laplaceZeroM N α E Δ σ (μ N) * s N * c))
      atTop (𝓝 1) := by
  have hnS_pos : 0 < steadySignalFrac E σ := steadySignalFrac_pos hE σ
  have h1 := hlim.div_const c
  rw [div_self hc.ne'] at h1
  have h2 := (tendsto_laplaceZeroS_div_laplaceZeroM hα hE Δ σ hb hμ_pos hμ_asymp).div_const
    (steadySignalFrac E σ)
  rw [div_self hnS_pos.ne'] at h2
  have hprod := h1.mul h2
  simp only [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hs_ne] with N hsN
  have hS := (laplaceZeroS_pos N hα E Δ σ (hμ_pos N)).ne'
  have hM := (laplaceZeroM_pos N hα E Δ σ (hμ_pos N)).ne'
  field_simp [hS, hM, hsN, hnS_pos.ne', hc.ne']

/-- Section 6 Proposition (subcritical case, lines 1794–1797 of `main.tex`): for
$\Delta < \Delta_c(\sigma)$,
$\hat{n}_N(0) \sim \overline{n}_S \hat{M}(0) e^{-N E} A(0)(1 - 1 / \varphi_2)$ as $N \to \infty$.
-/
theorem tendsto_laplaceZeroC_last_subcrit {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ < critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ /
        (steadySignalFrac E σ * laplaceZeroM N α E Δ σ (μ N) * Real.exp (-(N : ℝ) * E) *
          coeffAZero α E Δ σ * (1 - 1 / phiRateTwo α E Δ σ)))
      atTop (𝓝 1) := by
  have hφ2_gt1 : 1 < phiRateTwo α E Δ σ :=
    (Real.one_lt_exp_iff.mpr hE).trans (exp_lt_phiRateTwo hα E Δ σ)
  have hc : 0 < coeffAZero α E Δ σ * (1 - 1 / phiRateTwo α E Δ σ) :=
    mul_pos (coeffAZero_pos_of_lt hα hE hΔ)
      (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hφ2_gt1)).mpr hφ2_gt1))
  refine (tendsto_laplaceZeroC_last_of_div_laplaceZeroS hα hE hb hc hμ_pos hμ_asymp
    (Eventually.of_forall fun _ ↦ Real.exp_ne_zero _)
    (tendsto_laplaceZeroC_last_div_laplaceZeroS_subcrit hα hE hΔ hb hμ_pos hμ_asymp)).congr
    fun N ↦ by ring

/-- Section 6 Proposition (supercritical case, repairing the exponent sign in line 1800 of
`main.tex`): for $\Delta > \Delta_c(\sigma)$,
$\hat{n}_N(0) \sim \overline{n}_S \hat{M}(0) e^{-N(E - \log \varphi(\sigma))} (G - A(0))
(1 - \varphi(\sigma) / \varphi_2)$ as $N \to \infty$. -/
theorem tendsto_laplaceZeroC_last_supercrit {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ /
        (steadySignalFrac E σ * laplaceZeroM N α E Δ σ (μ N) *
          Real.exp (-(N : ℝ) * (E - Real.log (phiRate α E Δ σ))) *
          (coeffGZero α E Δ σ - coeffAZero α E Δ σ) *
          (1 - phiRate α E Δ σ / phiRateTwo α E Δ σ)))
      atTop (𝓝 1) := by
  have hφ2_pos : 0 < phiRateTwo α E Δ σ :=
    (phiRate_pos hα E Δ σ).trans (phiRate_lt_phiRateTwo hα E Δ σ)
  have hc : 0 < (coeffGZero α E Δ σ - coeffAZero α E Δ σ) *
      (1 - phiRate α E Δ σ / phiRateTwo α E Δ σ) :=
    mul_pos (coeffGZero_sub_coeffAZero_pos_of_gt hα hE hΔ)
      (sub_pos.mpr ((div_lt_one hφ2_pos).mpr (phiRate_lt_phiRateTwo hα E Δ σ)))
  refine (tendsto_laplaceZeroC_last_of_div_laplaceZeroS hα hE hb hc hμ_pos hμ_asymp
    (Eventually.of_forall fun _ ↦ Real.exp_ne_zero _)
    (tendsto_laplaceZeroC_last_div_laplaceZeroS_supercrit hα hE hΔ hb hμ_pos hμ_asymp)).congr
    fun N ↦ by rw [psiExponent_def]; ring

/-- Critical large-$N$ asymptotic of $\hat{n}_N(0)$ for $\Delta = \Delta_c(\sigma)$:
$\hat{n}_N(0) \sim \overline{n}_S \hat{M}(0) N e^{-N E} / (\alpha e^{E + \Delta})$. -/
theorem tendsto_laplaceZeroC_last_crit {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : Δ = critDelta α E σ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ /
        (steadySignalFrac E σ * laplaceZeroM N α E Δ σ (μ N) *
          (N : ℝ) * Real.exp (-(N : ℝ) * E) / (α * Real.exp (E + Δ))))
      atTop (𝓝 1) := by
  have hc : 0 < (α * Real.exp (E + Δ))⁻¹ := inv_pos.mpr (mul_pos hα (Real.exp_pos _))
  refine (tendsto_laplaceZeroC_last_of_div_laplaceZeroS hα hE hb hc hμ_pos hμ_asymp
    ((eventually_ge_atTop 1).mono fun N hN ↦
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Real.exp_ne_zero _))
    (tendsto_laplaceZeroC_last_div_laplaceZeroS_crit hα hE hΔ hb hμ_pos hμ_asymp)).congr
    fun N ↦ by ring

/-- Erratum for Section 6 Proposition (line 1800 of `main.tex`): for every supercritical choice
$\Delta > \Delta_c(\sigma)$, replacing $E - \log \varphi(\sigma)$ by the written
$E + \log \varphi(\sigma)$ causes the asymptotic ratio to diverge to $+\infty$ instead of
converging to $1$. -/
theorem tendsto_prop_sec6_written_supercrit_atTop {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦
      laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ /
        (steadySignalFrac E σ * laplaceZeroM N α E Δ σ (μ N) *
          Real.exp (-(N : ℝ) * (E + Real.log (phiRate α E Δ σ))) *
          (coeffGZero α E Δ σ - coeffAZero α E Δ σ) *
          (1 - phiRate α E Δ σ / phiRateTwo α E Δ σ)))
      atTop atTop := by
  have htrue := tendsto_laplaceZeroC_last_supercrit hα hE hΔ hb hμ_pos hμ_asymp
  have h2log : 0 < 2 * Real.log (phiRate α E Δ σ) :=
    mul_pos two_pos (Real.log_pos ((phiRate_gt_one_iff hα hE Δ σ).mpr hΔ))
  have hgrow : Tendsto (fun N : ℕ ↦ Real.exp ((N : ℝ) * (2 * Real.log (phiRate α E Δ σ))))
      atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const h2log)
  refine (htrue.pos_mul_atTop zero_lt_one hgrow).congr fun N ↦ ?_
  have hexp_ratio :
      Real.exp (-(N : ℝ) * (E - Real.log (phiRate α E Δ σ))) =
        Real.exp (-(N : ℝ) * (E + Real.log (phiRate α E Δ σ))) *
          Real.exp ((N : ℝ) * (2 * Real.log (phiRate α E Δ σ))) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 := Real.exp_ne_zero (-(N : ℝ) * (E + Real.log (phiRate α E Δ σ)))
  have h2 := Real.exp_ne_zero ((N : ℝ) * (2 * Real.log (phiRate α E Δ σ)))
  rw [hexp_ratio]; field_simp [h1, h2]

/-- Direct negation of the written line-1800 asymptotic for all supercritical parameters. -/
theorem not_tendsto_prop_sec6_written_supercrit {α E Δ σ b : ℝ} (hα : 0 < α) (hE : 0 < E)
    (hΔ : critDelta α E σ < Δ) (hb : 0 < b) {μ : ℕ → ℝ} (hμ_pos : ∀ N, 0 < μ N)
    (hμ_asymp : Tendsto (fun N : ℕ ↦ μ N / Real.exp (-b * (N : ℝ))) atTop (𝓝 1)) :
    ¬ Tendsto (fun N : ℕ ↦
      laplaceZeroC N α E Δ σ (μ N) ⟨N, Nat.lt_succ_self N⟩ /
        (steadySignalFrac E σ * laplaceZeroM N α E Δ σ (μ N) *
          Real.exp (-(N : ℝ) * (E + Real.log (phiRate α E Δ σ))) *
          (coeffGZero α E Δ σ - coeffAZero α E Δ σ) *
          (1 - phiRate α E Δ σ / phiRateTwo α E Δ σ)))
      atTop (𝓝 1) :=
  fun h ↦ not_tendsto_atTop_of_tendsto_nhds h
    (tendsto_prop_sec6_written_supercrit_atTop hα hE hΔ hb hμ_pos hμ_asymp)

/-- Concrete Figure-2 supercritical counterexample to the written sign in line 1800 of `main.tex`
at $\alpha = 1, E = \log 3, \Delta = 2, \sigma = 0, b = \log 2, \mu(N) = e^{-N \log 2}$. -/
theorem prop_sec6_written_supercrit_erratum_witness :
    ¬ Tendsto (fun N : ℕ ↦
      laplaceZeroC N 1 (Real.log 3) 2 0 (Real.exp (-(Real.log 2) * (N : ℝ)))
          ⟨N, Nat.lt_succ_self N⟩ /
        (steadySignalFrac (Real.log 3) 0 *
          laplaceZeroM N 1 (Real.log 3) 2 0 (Real.exp (-(Real.log 2) * (N : ℝ))) *
          Real.exp (-(N : ℝ) * (Real.log 3 + Real.log (phiRate 1 (Real.log 3) 2 0))) *
          (coeffGZero 1 (Real.log 3) 2 0 - coeffAZero 1 (Real.log 3) 2 0) *
          (1 - phiRate 1 (Real.log 3) 2 0 / phiRateTwo 1 (Real.log 3) 2 0)))
      atTop (𝓝 1) := by
  have hμ_asymp : Tendsto (fun N : ℕ ↦
      Real.exp (-(Real.log 2) * (N : ℝ)) / Real.exp (-(Real.log 2) * (N : ℝ))) atTop (𝓝 1) := by
    simp
  exact not_tendsto_prop_sec6_written_supercrit zero_lt_one (Real.log_pos (by norm_num))
    supercritical_witness_fig2.1 (Real.log_pos (by norm_num)) (fun _ ↦ Real.exp_pos _) hμ_asymp

end Section6Proposition

end Papers.arxiv_2508_19983
